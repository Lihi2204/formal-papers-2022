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
# Linear-Time Horizontal-vs-Point Visibility Sweep

This module implements and verifies the `O(m)` pure Real-RAM (`Stmt false`) horizontal-vs-point
visibility sweep (`horizPointVisStmt`) used by the pairwise cell-interval visibility lemma
(`main.tex:544-546`) of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.emitPairVal`: canonical emitted pair `(b1 + i, b2 + j)` (or swapped).
* `Papers.arxiv_2206_02396.emitPairStmt`: Real-RAM statement appending one visible index pair.
* `Papers.arxiv_2206_02396.horizPointVisStmt`: `O(m)` two-pass running-minimum-slope sweep
  emitting all horizontal terrain intervals visible to a fixed terrain point `q`.

## Main results

* `Papers.arxiv_2206_02396.exec_emitPairStmt`: exact Hoare rule for `emitPairStmt`.
* `Papers.arxiv_2206_02396.exec_horizPointVisStmt`: exact soundness, completeness, zero
  duplicates, and `≤ 180 * (cnt + T.m + 1) + 90` step bound for `horizPointVisStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Unified Visible-Pair Emitter -/

/-- Index pair encoded by `emitPairStmt`: `(b1 + i, b2 + j)` when `swapEmit = false`, or
`(b1 + j, b2 + i)` when `swapEmit = true`. -/
@[expose] def emitPairVal (swapEmit : Bool) (b1 b2 i j : ℕ) : ℕ × ℕ :=
  if swapEmit then (b1 + j, b2 + i) else (b1 + i, b2 + j)

@[simp] theorem emitPairVal_false (b1 b2 i j : ℕ) :
    emitPairVal false b1 b2 i j = (b1 + i, b2 + j) := rfl

@[simp] theorem emitPairVal_true (b1 b2 i j : ℕ) :
    emitPairVal true b1 b2 i j = (b1 + j, b2 + i) := rfl

theorem emitPairVal_inj (swapEmit : Bool) (b1 b2 i₁ j₁ i₂ j₂ : ℕ)
    (h : emitPairVal swapEmit b1 b2 i₁ j₁ = emitPairVal swapEmit b1 b2 i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  cases swapEmit <;> simp only [emitPairVal, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h <;>
    omega

/-- Pure Real-RAM statement appending `emitPairVal swapEmit b1 b2 i j` where `i = regN iReg` and
`j = jOpt.elim 0 (fun r ↦ regN r)` to `(arrN out1, arrN out2)` at `regN outCntReg`. -/
@[expose] def emitPairStmt (iReg : Fin 32) (jOpt : Option (Fin 32)) (base1Reg base2Reg : Fin 32)
    (swapEmit : Bool) (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  let iE : NExpr := .reg iReg
  let jE : NExpr := match jOpt with | none => .const 0 | some r => .reg r
  if swapEmit then
    seqList [
      .storeN out1 (.reg outCntReg) (.add (.reg base1Reg) jE),
      .storeN out2 (.reg outCntReg) (.add (.reg base2Reg) iE),
      .setN outCntReg (.add (.reg outCntReg) (.const 1))
    ]
  else
    seqList [
      .storeN out1 (.reg outCntReg) (.add (.reg base1Reg) iE),
      .storeN out2 (.reg outCntReg) (.add (.reg base2Reg) jE),
      .setN outCntReg (.add (.reg outCntReg) (.const 1))
    ]

/-- Exact Hoare rule for `emitPairStmt`. -/
theorem exec_emitPairStmt (iReg : Fin 32) (jOpt : Option (Fin 32)) (base1Reg base2Reg : Fin 32)
    (swapEmit : Bool) (out1 out2 : Fin 16) (outCntReg : Fin 32) (σ : RealRAMState) :
    let m := σ.regN outCntReg
    let jVal := match jOpt with | none => 0 | some r => σ.regN r
    let p := emitPairVal swapEmit (σ.regN base1Reg) (σ.regN base2Reg) (σ.regN iReg) jVal
    let σ' := ((σ.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
    ∃ t, Exec (emitPairStmt iReg jOpt base1Reg base2Reg swapEmit out1 out2 outCntReg) σ σ' t ∧
      t ≤ 14 := by
  intro m jVal p σ'
  let jE : NExpr := match jOpt with | none => .const 0 | some r => .reg r
  have hj_eval : ∀ τ : RealRAMState, τ.regN = σ.regN → evalN jE τ = jVal := fun τ h ↦ by
    cases jOpt <;> simp [jE, jVal, evalN, h]
  have hj_cost : costN jE = 1 := by cases jOpt <;> rfl
  cases swapEmit with
  | true =>
    let s1 := σ.writeArrN out1 m p.1
    let s2 := s1.writeArrN out2 m p.2
    have e1 : Exec (b := false) (.storeN out1 (.reg outCntReg) (.add (.reg base1Reg) jE))
        σ s1 (1 + costN (.reg outCntReg) + costN (.add (.reg base1Reg) jE)) := by
      have h1 : evalN (.reg outCntReg) σ = m := rfl
      have h2 : evalN (.add (.reg base1Reg) jE) σ = p.1 := by
        simp [evalN, hj_eval σ rfl, p]
      dsimp only [s1]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have e2 : Exec (b := false) (.storeN out2 (.reg outCntReg) (.add (.reg base2Reg) (.reg iReg)))
        s1 s2 (1 + costN (.reg outCntReg) + costN (.add (.reg base2Reg) (.reg iReg))) := by
      have h1 : evalN (.reg outCntReg) s1 = m := rfl
      have h2 : evalN (.add (.reg base2Reg) (.reg iReg)) s1 = p.2 := rfl
      dsimp only [s2]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have e3 : Exec (b := false) (.setN outCntReg (.add (.reg outCntReg) (.const 1))) s2 σ' 4 := by
      have h1 : evalN (.add (.reg outCntReg) (.const 1)) s2 = m + 1 := rfl
      dsimp only [σ']; rw [← h1]; exact .setN _ _ _
    refine ⟨_, .seq e1 (.seq e2 e3), ?_⟩
    simp only [costN, hj_cost]; omega
  | false =>
    let s1 := σ.writeArrN out1 m p.1
    let s2 := s1.writeArrN out2 m p.2
    have e1 : Exec (b := false) (.storeN out1 (.reg outCntReg) (.add (.reg base1Reg) (.reg iReg)))
        σ s1 (1 + costN (.reg outCntReg) + costN (.add (.reg base1Reg) (.reg iReg))) := by
      have h1 : evalN (.reg outCntReg) σ = m := rfl
      have h2 : evalN (.add (.reg base1Reg) (.reg iReg)) σ = p.1 := rfl
      dsimp only [s1]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have e2 : Exec (b := false) (.storeN out2 (.reg outCntReg) (.add (.reg base2Reg) jE))
        s1 s2 (1 + costN (.reg outCntReg) + costN (.add (.reg base2Reg) jE)) := by
      have h1 : evalN (.reg outCntReg) s1 = m := rfl
      have h2 : evalN (.add (.reg base2Reg) jE) s1 = p.2 := by
        rw [evalN, evalN, hj_eval s1 rfl]; rfl
      dsimp only [s2]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have e3 : Exec (b := false) (.setN outCntReg (.add (.reg outCntReg) (.const 1))) s2 σ' 4 := by
      have h1 : evalN (.add (.reg outCntReg) (.const 1)) s2 = m + 1 := rfl
      dsimp only [σ']; rw [← h1]; exact .setN _ _ _
    refine ⟨_, .seq e1 (.seq e2 e3), ?_⟩
    simp only [costN, hj_cost]; omega

/-! ## Linear-Time Horizontal-vs-Point Visibility Sweep (`horizPointVisStmt`) -/

/-- Pass 1 (left-to-right) of `horizPointVisStmt`: handles overlaps `a_i ≤ qx ≤ b_i` and right
intervals `qx < a_i`. -/
@[expose] def horizPointVisPass1Stmt (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16)
    (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  seqList [
    .setN 16 (.const 0),
    advanceKnotsLeLoop 16 qxReg,
    .setN 17 (.const 0),
    .setR 16 (.const 0),
    .setN 18 (.const 0),
    .whileLoop (.nlt (.reg 18) (.reg cntReg)) (seqList [
      .ite (.band (.rle (.load inL (.reg 18)) (.reg qxReg))
                  (.rle (.reg qxReg) (.load inR (.reg 18))))
        (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
        (Stmt.ifThen (.rlt (.reg qxReg) (.load inL (.reg 18))) (seqList [
          .ite (.rle (.reg qyReg) (.reg yReg))
            (.setR 17 (.load inR (.reg 18)))
            (.setR 17 (.load inL (.reg 18))),
          slopeScanRightLoop 16 17 qxReg qyReg 17 16 18,
          Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                            (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                                        (.sub (.reg 17) (.reg qxReg)))
                                  (.reg 16)))
            (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
        ])),
      .setN 18 (.add (.reg 18) (.const 1))
    ])
  ]

/-- Pass 2 (right-to-left) of `horizPointVisStmt`: handles strictly left intervals `b_i < qx`. -/
@[expose] def horizPointVisPass2Stmt (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16)
    (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  seqList [
    .setN 16 (.add (.reg 0) (.const 1)),
    retreatKnotsGeLoop 16 qxReg,
    .setN 17 (.const 0),
    .setR 16 (.const 0),
    .setN 19 (.reg cntReg),
    .whileLoop (.nlt (.const 0) (.reg 19)) (seqList [
      .setN 18 (.sub (.reg 19) (.const 1)),
      Stmt.ifThen (.rlt (.load inR (.reg 18)) (.reg qxReg)) (seqList [
        .ite (.rle (.reg qyReg) (.reg yReg))
          (.setR 17 (.load inL (.reg 18)))
          (.setR 17 (.load inR (.reg 18))),
        slopeScanLeftLoop 16 17 qxReg qyReg 17 16 18,
        Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                          (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                                      (.sub (.reg qxReg) (.reg 17)))
                                (.reg 16)))
          (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
      ]),
      .setN 19 (.sub (.reg 19) (.const 1))
    ])
  ]

/-- Pure Real-RAM linear-time running-minimum-slope sweep emitting all horizontal intervals
`i < cnt` stored in `(arrR inL, arrR inR)` (at height `y = regR yReg`) visible to the terrain
point `q = (regR qxReg, regR qyReg)`. Calls `advanceKnotsLeLoop`, `retreatKnotsGeLoop`,
`slopeScanRightLoop`, and `slopeScanLeftLoop` from `RealRAMHoare`. Preserves `regN 0..15` except
`outCntReg`, all `regR 0..15`, and all arrays except `(arrN out1, arrN out2)`. -/
@[expose] def horizPointVisStmt (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16)
    (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  .seq (horizPointVisPass1Stmt yReg qxReg qyReg inL inR cntReg base1Reg base2Reg swapEmit
          out1 out2 outCntReg)
       (horizPointVisPass2Stmt yReg qxReg qyReg inL inR cntReg base1Reg base2Reg swapEmit
          out1 out2 outCntReg)

/-- Exact Hoare specification for Pass 1 (`horizPointVisPass1Stmt`). -/
private theorem exec_horizPointVisPass1Stmt (T : Terrain) (yReg qxReg qyReg : Fin 32)
    (inL inR : Fin 16) (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hyR : yReg.val < 16) (hqxR : qxReg.val < 16) (hqyR : qyReg.val < 16)
    (hcntR : cntReg.val < 16) (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC0 : outCntReg ≠ 0)
    (houtC_cnt : outCntReg ≠ cntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hq : mkPt (σ₀.regR qxReg) (σ₀.regR qyReg) ∈ T.region)
    (hvalid : ∀ i < σ₀.regN cntReg,
      σ₀.arrR inL i ≤ σ₀.arrR inR i ∧
      ∀ t ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), mkPt t (σ₀.regR yReg) ∈ T.region)
    (hsep : ∀ i, i + 1 < σ₀.regN cntReg → σ₀.arrR inR i < σ₀.arrR inL (i + 1)) :
    let cnt := σ₀.regN cntReg
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m₀ := σ₀.regN outCntReg
    let y := σ₀.regR yReg
    let q := mkPt (σ₀.regR qxReg) (σ₀.regR qyReg)
    let qx := σ₀.regR qxReg
    ∃ s4 t₁, Exec (horizPointVisPass1Stmt yReg qxReg qyReg inL inR cntReg base1Reg base2Reg
        swapEmit out1 out2 outCntReg) σ₀ s4 t₁ ∧
      m₀ ≤ s4.regN outCntReg ∧
      (∀ r < m₀, s4.arrN out1 r = σ₀.arrN out1 r ∧ s4.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m₀ ≤ r → r < s4.regN outCntReg →
        ∃ j < cnt, qx ≤ σ₀.arrR inR j ∧
          (s4.arrN out1 r, s4.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0 ∧
          ∃ u ∈ Set.Icc (σ₀.arrR inL j) (σ₀.arrR inR j), T.Visible (mkPt u y) q) ∧
      (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < s4.regN outCntReg →
        ∃ j₁ j₂, j₁ < j₂ ∧ j₂ < cnt ∧
          (s4.arrN out1 r₁, s4.arrN out2 r₁) = emitPairVal swapEmit b1 b2 j₁ 0 ∧
          (s4.arrN out1 r₂, s4.arrN out2 r₂) = emitPairVal swapEmit b1 b2 j₂ 0) ∧
      (∀ j < cnt, qx ≤ σ₀.arrR inR j →
        (∃ u ∈ Set.Icc (σ₀.arrR inL j) (σ₀.arrR inR j), T.Visible (mkPt u y) q) →
        ∃ r, m₀ ≤ r ∧ r < s4.regN outCntReg ∧
          (s4.arrN out1 r, s4.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → s4.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → s4.regR r = σ₀.regR r) ∧
      s4.arrR = σ₀.arrR ∧ s4.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        s4.arrN id = σ₀.arrN id ∧ s4.highN id = σ₀.highN id) ∧
      s4.highN out1 ≤ max (σ₀.highN out1) (s4.regN outCntReg) ∧
      s4.highN out2 ≤ max (σ₀.highN out2) (s4.regN outCntReg) ∧
      t₁ ≤ 85 * cnt + 55 * (T.m + 1) + 40 := by
  intro cnt b1 b2 m₀ y q qx
  obtain ⟨hm, hxs, hys⟩ := hT
  let qy := σ₀.regR qyReg
  let aArr := σ₀.arrR inL
  let bArr := σ₀.arrR inR
  have hmono_a : ∀ i j, i < j → j < cnt → aArr i < aArr j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact (hvalid i (by omega)).1.trans_lt (hsep i hj)
      · exact (ih (by omega) (by omega)).trans ((hvalid j (by omega)).1.trans_lt (hsep j hj))
  have hmono_b : ∀ i j, i < j → j < cnt → bArr i < bArr j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact (hsep i hj).trans_le (hvalid (i + 1) hj).1
      · exact (ih (by omega) (by omega)).trans ((hsep j hj).trans_le (hvalid (j + 1) hj).1)
  let Frame : RealRAMState → Prop := fun σ ↦
    (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    (∀ r < m₀, σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
    σ.highN out1 ≤ max (σ₀.highN out1) (σ.regN outCntReg) ∧
    σ.highN out2 ≤ max (σ₀.highN out2) (σ.regN outCntReg)
  have hFrame_T : ∀ σ, Frame σ → TerrainLoaded T σ := fun σ hF ↦
    ⟨by rw [hF.1 0 (by decide) houtC0.symm, hm],
      fun i ↦ by rw [hF.2.2.1]; exact hxs i,
      fun i ↦ by rw [hF.2.2.1]; exact hys i⟩
  -- Phase 1A: `k := 0; advanceKnotsLeLoop 16 qxReg`.
  let s1 := σ₀.writeRegN 16 0
  have he_p1_0 : Exec (b := false) (.setN 16 (.const 0)) σ₀ s1 2 := .setN _ _ _
  have hT1 : TerrainLoaded T s1 := ⟨by simp [s1, hm], hxs, hys⟩
  obtain ⟨s2, t_k1, he_k1, _, hk2_le, hk2_all, hk2_gt, hN2, hR2, hAR2, hHR2, hAN2, hHN2, ht_k1⟩ :=
    exec_advanceKnotsLeLoop T 16 qxReg (by decide) s1 hT1 (by simp [s1])
      (fun _ hk ↦ by simp [s1] at hk)
  simp only [s1, RealRAMState.writeRegN_regR] at hk2_all hk2_gt
  let k0 := s2.regN 16
  have hm2 : s2.regN outCntReg = m₀ := by
    rw [hN2 outCntReg (by omega)]; simp [s1, show outCntReg ≠ 16 by omega, m₀]
  have hF2 : Frame s2 :=
    ⟨fun r hr _ ↦ by rw [hN2 r (by omega)]; simp [s1, show r ≠ 16 by omega],
      fun r _ ↦ by rw [hR2]; rfl, hAR2, hHR2, fun _ _ _ ↦ ⟨hAN2 ▸ rfl, hHN2 ▸ rfl⟩,
      fun _ _ ↦ ⟨hAN2 ▸ rfl, hAN2 ▸ rfl⟩,
      by rw [hHN2, hm2]; exact le_max_left _ _, by rw [hHN2, hm2]; exact le_max_left _ _⟩
  let s3 := ((s2.writeRegN 17 0).writeRegR 16 0).writeRegN 18 0
  have he_p1_h : Exec (b := false) (.setN 17 (.const 0)) s2 (s2.writeRegN 17 0) 2 := .setN _ _ _
  have he_p1_m : Exec (b := false) (.setR 16 (.const 0)) (s2.writeRegN 17 0)
      ((s2.writeRegN 17 0).writeRegR 16 0) 2 := .setR _ _ _
  have he_p1_i0 : Exec (b := false) (.setN 18 (.const 0))
      ((s2.writeRegN 17 0).writeRegR 16 0) s3 2 := .setN _ _ _
  -- Phase 1B: Pass 1 loop (left-to-right over `i = 0..cnt-1`).
  let rightDom : ℕ → ℝ := fun i ↦ if qy ≤ y then bArr i else aArr i
  let P1Inv : RealRAMState → Prop := fun σ ↦
    let idx := σ.regN 18
    let k := σ.regN 16
    let m := σ.regN outCntReg
    idx ≤ cnt ∧ k0 ≤ k ∧ k ≤ T.m + 1 ∧ m₀ ≤ m ∧ m ≤ m₀ + idx ∧
    (k = k0 → σ.regN 17 = 0) ∧
    (k0 < k → σ.regN 17 = 1 ∧
      (∀ r : Fin (T.m + 1), k0 ≤ r.val → r.val < k →
        σ.regR 16 ≤ (T.ys r - qy) / (T.xs r - qx)) ∧
      (∃ r : Fin (T.m + 1), k0 ≤ r.val ∧ r.val < k ∧
        σ.regR 16 = (T.ys r - qy) / (T.xs r - qx))) ∧
    (∀ r : Fin (T.m + 1), k0 ≤ r.val → r.val < k → ∃ j < idx, qx < aArr j ∧ T.xs r < rightDom j) ∧
    (∀ r, m₀ ≤ r → r < m →
      ∃ j < idx, qx ≤ bArr j ∧
        (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0 ∧
        ∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) ∧
    (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m →
      ∃ j₁ j₂, j₁ < j₂ ∧ j₂ < idx ∧
        (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 j₁ 0 ∧
        (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 j₂ 0) ∧
    (∀ j < idx, qx ≤ bArr j →
      (∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) →
      ∃ r, m₀ ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0) ∧
    Frame σ
  have hP1_init : P1Inv s3 :=
    ⟨Nat.zero_le cnt, le_refl k0, hk2_le, by simp [s3, show outCntReg ≠ 18 by omega,
      show outCntReg ≠ 17 by omega, hm2],
      by simp [s3, show outCntReg ≠ 18 by omega, show outCntReg ≠ 17 by omega, hm2],
      fun _ ↦ by simp [s3], fun h ↦ by simp [s3, k0] at h,
      fun _ h1 h2 ↦ by simp [s3] at h2; omega,
      fun _ _ h2 ↦ by
        simp [s3, show outCntReg ≠ 18 by omega, show outCntReg ≠ 17 by omega, hm2] at h2; omega,
      fun _ _ _ _ h3 ↦ by
        simp [s3, show outCntReg ≠ 18 by omega, show outCntReg ≠ 17 by omega, hm2] at h3; omega,
      fun _ h ↦ by simp [s3] at h,
      ⟨fun r hr hne ↦ by simp [s3, show r ≠ 18 by omega, show r ≠ 17 by omega, hF2.1 r hr hne],
        fun r hr ↦ by simp [s3, show r ≠ 16 by omega, hF2.2.1 r hr],
        hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.1, hF2.2.2.2.2.2.1,
        by simp [s3, show outCntReg ≠ 18 by omega, show outCntReg ≠ 17 by omega, hF2.2.2.2.2.2.2.1],
        by simp [s3, show outCntReg ≠ 18 by omega,
          show outCntReg ≠ 17 by omega, hF2.2.2.2.2.2.2.2]⟩⟩
  obtain ⟨s4, t_p1, he_p1_w, hP1_end, hc_p1_f, ht_p1⟩ :=
    exec_while_potential (b := false)
      (c := .nlt (.reg 18) (.reg cntReg))
      (body := seqList [
        .ite (.band (.rle (.load inL (.reg 18)) (.reg qxReg))
                    (.rle (.reg qxReg) (.load inR (.reg 18))))
          (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
          (Stmt.ifThen (.rlt (.reg qxReg) (.load inL (.reg 18))) (seqList [
            .ite (.rle (.reg qyReg) (.reg yReg))
              (.setR 17 (.load inR (.reg 18)))
              (.setR 17 (.load inL (.reg 18))),
            slopeScanRightLoop 16 17 qxReg qyReg 17 16 18,
            Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                              (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                                          (.sub (.reg 17) (.reg qxReg)))
                                    (.reg 16)))
              (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
          ])),
        .setN 18 (.add (.reg 18) (.const 1))
      ])
      P1Inv (fun σ ↦ cnt - σ.regN 18)
      (fun σ ↦ 85 * (cnt - σ.regN 18) + 35 * (T.m + 1 - σ.regN 16))
      (fun σ hI hct ↦ by
        obtain ⟨hidx_le, hk0_le, hk_le, hm0_le, hm_le, hk_zero, hk_pos, hk_lt_prev,
          hemit_s, hemit_ord, hemit_c, hF⟩ := hI
        have hcnt_s : σ.regN cntReg = cnt := hF.1 cntReg hcntR houtC_cnt.symm
        have hidx_lt : σ.regN 18 < cnt := by simpa [evalN, hcnt_s] using hct
        let idx := σ.regN 18
        let m := σ.regN outCntReg
        have hqx_s : σ.regR qxReg = qx := hF.2.1 qxReg hqxR
        have hqy_s : σ.regR qyReg = qy := hF.2.1 qyReg hqyR
        have hy_s : σ.regR yReg = y := hF.2.1 yReg hyR
        have ha_i : σ.arrR inL idx = aArr idx := by rw [hF.2.2.1]
        have hb_i : σ.arrR inR idx = bArr idx := by rw [hF.2.2.1]
        have hb1_s : σ.regN base1Reg = b1 := hF.1 base1Reg hb1R houtC_b1.symm
        have hb2_s : σ.regN base2Reg = b2 := hF.1 base2Reg hb2R houtC_b2.symm
        -- Unified emitter helper for Pass 1:
        have hemit_upd : ∀ (σe : RealRAMState),
            σe.regN 18 = idx → σe.regN outCntReg = m →
            σe.regN base1Reg = b1 → σe.regN base2Reg = b2 →
            σe.arrN = σ.arrN → σe.highN = σ.highN →
            qx ≤ bArr idx →
            (∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q) →
            let p := emitPairVal swapEmit b1 b2 idx 0
            let σw := ((σe.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
            (∃ te, Exec (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
                σe σw te ∧ te ≤ 14) ∧
            (∀ r, m₀ ≤ r → r < m + 1 →
              ∃ j < idx + 1, qx ≤ bArr j ∧
                (σw.arrN out1 r, σw.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0 ∧
                ∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) ∧
            (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m + 1 →
              ∃ j₁ j₂, j₁ < j₂ ∧ j₂ < idx + 1 ∧
                (σw.arrN out1 r₁, σw.arrN out2 r₁) = emitPairVal swapEmit b1 b2 j₁ 0 ∧
                (σw.arrN out1 r₂, σw.arrN out2 r₂) = emitPairVal swapEmit b1 b2 j₂ 0) ∧
            (∀ j < idx + 1, qx ≤ bArr j →
              (∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) →
              ∃ r, m₀ ≤ r ∧ r < m + 1 ∧
                (σw.arrN out1 r, σw.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0) := by
          intro σe h18e hme hb1e hb2e hANe _ hqxb hvis p σw
          have hex : ∃ te,
            Exec (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
              σe σw te ∧ te ≤ 14 := by
            obtain ⟨te, ee, hte⟩ :=
              exec_emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg σe
            rw [hme, hb1e, hb2e, h18e] at ee
            exact ⟨te, ee, hte⟩
          have hget_lt : ∀ r < m, (σw.arrN out1 r, σw.arrN out2 r) =
              (σ.arrN out1 r, σ.arrN out2 r) := fun r hr ↦ by
            have hne : r ≠ m := hr.ne
            simp only [σw, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_ne_id _ hout12,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hne,
              RealRAMState.writeArrN_arrN_ne_id _ hout12.symm, hANe]
          have hget_m : (σw.arrN out1 m, σw.arrN out2 m) = p := by
            simp only [σw, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_ne_id _ hout12, RealRAMState.writeArrN_arrN_self]
          refine ⟨hex, ?_, ?_, ?_⟩
          · intro r hr1 hr2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
            · rw [hget_lt r hlt]
              obtain ⟨j, hj, hqb, heq, hv⟩ := hemit_s r hr1 hlt
              exact ⟨j, Nat.lt_succ_of_lt hj, hqb, heq, hv⟩
            · rw [hget_m]; exact ⟨idx, Nat.lt_succ_self idx, hqxb, rfl, hvis⟩
          · intro r₁ r₂ hr1 h12 hr2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
            · rw [hget_lt r₁ (h12.trans hlt), hget_lt r₂ hlt]
              obtain ⟨j₁, j₂, h1, h2, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hlt
              exact ⟨j₁, j₂, h1, Nat.lt_succ_of_lt h2, e1, e2⟩
            · rw [hget_lt r₁ h12, hget_m]
              obtain ⟨j₁, hj₁, _, e1, _⟩ := hemit_s r₁ hr1 h12
              exact ⟨j₁, idx, hj₁, Nat.lt_succ_self idx, e1, rfl⟩
          · intro j hj hqb hv
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · obtain ⟨r, hr1, hr2, heq⟩ := hemit_c j hlt hqb hv
              exact ⟨r, hr1, Nat.lt_succ_of_lt hr2, by rw [hget_lt r hr2]; exact heq⟩
            · exact ⟨m, hm0_le, Nat.lt_succ_self m, hget_m⟩
        by_cases hov : aArr idx ≤ qx ∧ qx ≤ bArr idx
        · have hc_ov : evalB (.band (.rle (.load inL (.reg 18)) (.reg qxReg))
              (.rle (.reg qxReg) (.load inR (.reg 18)))) σ = true := by
            simp [evalR, evalN, idx, ha_i, hb_i, hqx_s, hov.1, hov.2]
          have hvis_i := horiz_point_visible_of_mem (hvalid idx hidx_lt).2 hq hov.1 hov.2
          obtain ⟨⟨te, he_e, hte⟩, hs_u, ho_u, hc_u⟩ :=
            hemit_upd σ rfl rfl hb1_s hb2_s rfl rfl hov.2 hvis_i
          let p := emitPairVal swapEmit b1 b2 idx 0
          let σw := ((σ.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
          let σn := σw.writeRegN 18 (idx + 1)
          have he_inc : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) σw σn 4 := by
            have hv : evalN (.add (.reg 18) (.const 1)) σw = idx + 1 := by
              simp [evalN, σw, show (18 : Fin 32) ≠ outCntReg by omega, idx]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          refine ⟨σn, _, .seq (.iteTrue hc_ov he_e) he_inc,
            ⟨by simp [σn]; omega,
              by simp [σn, σw, show (16 : Fin 32) ≠ outCntReg by omega, hk0_le],
              by simp [σn, σw, show (16 : Fin 32) ≠ outCntReg by omega, hk_le],
              by simp [σn, σw, show outCntReg ≠ 18 by omega]; omega,
              by simp [σn, σw, show outCntReg ≠ 18 by omega]; omega,
              fun h ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠
                  18 by decide),
                  RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                  RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ 18 by decide),
                  RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ outCntReg by omega),
                  RealRAMState.writeArrN_regN] at h ⊢
                exact hk_zero h,
              fun h ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠
                  18 by decide),
                  RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                  RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ 18 by decide),
                  RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ outCntReg by omega),
                  RealRAMState.writeRegN_regR, RealRAMState.writeArrN_regN,
                  RealRAMState.writeArrN_regR] at h ⊢
                exact hk_pos h,
              fun r hr1 hr2 ↦ by
                obtain ⟨j0, hj0, hqa0, hxr0⟩ := hk_lt_prev r hr1
                  (by simpa [σn, σw, show (16 : Fin 32) ≠ outCntReg by omega] using hr2)
                exact ⟨j0, Nat.lt_succ_of_lt hj0, hqa0, hxr0⟩,
              by simpa [σn, σw, show outCntReg ≠ 18 by omega] using hs_u,
              by simpa [σn, σw, show outCntReg ≠ 18 by omega] using ho_u,
              by simpa [σn, σw, show outCntReg ≠ 18 by omega] using hc_u,
              ⟨fun r hr hne ↦ by simp [σn, σw, show r ≠ 18 by omega, hne, hF.1 r hr hne],
                hF.2.1, hF.2.2.1, hF.2.2.2.1,
                fun id h1 h2 ↦ by
                  refine ⟨funext fun z ↦ ?_, ?_⟩
                  · simp only [σn, σw, RealRAMState.writeRegN_arrN,
                      RealRAMState.writeArrN_arrN_ne_id _ h2,
                        RealRAMState.writeArrN_arrN_ne_id _ h1]
                    exact congrFun (hF.2.2.2.2.1 id h1 h2).1 z
                  · simp only [σn, σw, RealRAMState.writeRegN_highN,
                      RealRAMState.writeArrN_highN_ne _ h2, RealRAMState.writeArrN_highN_ne _ h1]
                    exact (hF.2.2.2.2.1 id h1 h2).2,
                fun r hr ↦ by
                  have hne : r ≠ m := by omega
                  simp only [σn, σw, RealRAMState.writeRegN_arrN,
                    RealRAMState.writeArrN_arrN_ne_id _ hout12,
                    RealRAMState.writeArrN_arrN_ne_idx _ _ hne,
                    RealRAMState.writeArrN_arrN_ne_id _ hout12.symm]
                  exact hF.2.2.2.2.2.1 r hr,
                by simp only [σn, σw, RealRAMState.writeRegN_highN,
                    RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                    RealRAMState.writeRegN_regN_self,
                    RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self]
                   have := hF.2.2.2.2.2.2.1; omega,
                by simp only [σn, σw, RealRAMState.writeRegN_highN,
                    RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                    RealRAMState.writeRegN_regN_self, RealRAMState.writeArrN_highN_self,
                    RealRAMState.writeArrN_highN_ne _ hout12.symm]
                   have := hF.2.2.2.2.2.2.2; omega⟩⟩,
            by simp [σn]; omega, ?_⟩
          · simp only [costB_nlt, costB_band, costB_rle, costR, costN, σn, σw,
            RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide),
              RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
              RealRAMState.writeArrN_regN]
            omega
        · have hc_ov : evalB (.band (.rle (.load inL (.reg 18)) (.reg qxReg))
              (.rle (.reg qxReg) (.load inR (.reg 18)))) σ = false := by
            simp only [evalB_band, evalB_rle, evalR, evalN]
            change (decide (σ.arrR inL idx ≤ σ.regR qxReg) &&
              decide (σ.regR qxReg ≤ σ.arrR inR idx)) = false
            rw [ha_i, hb_i, hqx_s]
            rcases not_and_or.mp hov with h | h <;> simp [h]
          by_cases hright : qx < aArr idx
          · have hc_r : evalB (.rlt (.reg qxReg) (.load inL (.reg 18))) σ = true := by
              simp [evalR, evalN, idx, ha_i, hqx_s, hright]
            let p_i := rightDom idx
            have hp_gt : qx < p_i := by
              dsimp only [p_i, rightDom]; split_ifs
              · exact hright.trans_le (hvalid idx hidx_lt).1
              · exact hright
            let sa := σ.writeRegR 17 p_i
            have he_pi : ∃ t_p, Exec (b := false)
                (.ite (.rle (.reg qyReg) (.reg yReg))
                  (.setR 17 (.load inR (.reg 18)))
                  (.setR 17 (.load inL (.reg 18)))) σ sa t_p ∧ t_p ≤ 8 := by
              by_cases hyq : qy ≤ y
              · have hc : evalB (.rle (.reg qyReg) (.reg yReg)) σ = true := by
                  simp [evalR, hqy_s, hy_s, hyq]
                have hs : Exec (b := false) (.setR 17 (.load inR (.reg 18))) σ sa 3 := by
                  have hv : evalR (.load inR (.reg 18)) σ = p_i := by
                    simp [evalR, evalN, idx, hb_i, p_i, rightDom, hyq]
                  dsimp only [sa]; rw [← hv]; exact .setR _ _ _
                exact ⟨_, .iteTrue hc hs, by simp [costR]⟩
              · have hc : evalB (.rle (.reg qyReg) (.reg yReg)) σ = false := by
                  simp [evalR, hqy_s, hy_s, hyq]
                have hs : Exec (b := false) (.setR 17 (.load inL (.reg 18))) σ sa 3 := by
                  have hv : evalR (.load inL (.reg 18)) σ = p_i := by
                    simp [evalR, evalN, idx, ha_i, p_i, rightDom, hyq]
                  dsimp only [sa]; rw [← hv]; exact .setR _ _ _
                exact ⟨_, .iteFalse hc hs, by simp [costR]⟩
            obtain ⟨t_p, he_pi_p, ht_p⟩ := he_pi
            have hTa : TerrainLoaded T sa := hFrame_T σ hF
            have hqx_a : sa.regR qxReg = qx := by simp [sa, show qxReg ≠ 17 by omega, hqx_s]
            have hqy_a : sa.regR qyReg = qy := by simp [sa, show qyReg ≠ 17 by omega, hqy_s]
            obtain ⟨sb, t_in, he_in, hb_ge, hb_kle, hb_z, hb_pos, hb_lt, hb_ge_tgt,
              hb_N, hb_R, hb_AR, hb_HR, hb_AN, hb_HN, ht_in⟩ :=
              exec_slopeScanRightLoop T 16 17 qxReg qyReg 17 16 18
                (by decide) (by decide) (by decide)
                (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
                k0 sa hTa hk0_le hk_le hk_zero
                (by simpa [sa, hqx_a, hqy_a] using hk_pos)
                (fun r hr1 hr2 ↦ by
                  obtain ⟨j0, hj0, _, hxr0⟩ := hk_lt_prev r hr1 hr2
                  simp only [sa, RealRAMState.writeRegR_regR_self]
                  refine hxr0.trans ?_
                  dsimp only [p_i, rightDom]; split_ifs
                  · exact hmono_b j0 idx hj0 hidx_lt
                  · exact hmono_a j0 idx hj0 hidx_lt)
            simp only [sa, hqx_a, hqy_a, RealRAMState.writeRegR_regR_self,
              RealRAMState.writeRegR_regN] at hb_ge hb_pos hb_lt hb_ge_tgt ht_in
            have hb_18 : sb.regN 18 = idx := hb_N 18 (by decide) (by decide)
            have hb_m : sb.regN outCntReg = m := hb_N outCntReg (by omega) (by omega)
            have hb_pi : sb.regR 17 = p_i := by
              rw [hb_R 17 (by decide) (by decide)]; simp [sa]
            have hFb : Frame sb :=
              ⟨fun r hr hne ↦ by rw [hb_N r (by omega) (by omega)]; exact hF.1 r hr hne,
                fun r hr ↦ by rw [hb_R r (by omega) (by omega)]; simp [sa, show r ≠
                  17 by omega, hF.2.1 r hr],
                hb_AR.trans hF.2.2.1, hb_HR.trans hF.2.2.2.1,
                fun id h1 h2 ↦ by rw [hb_AN, hb_HN]; exact hF.2.2.2.2.1 id h1 h2,
                fun r hr ↦ by rw [hb_AN]; exact hF.2.2.2.2.2.1 r hr,
                by rw [hb_HN, hb_m]; exact hF.2.2.2.2.2.2.1,
                by rw [hb_HN, hb_m]; exact hF.2.2.2.2.2.2.2⟩
            have hknot_iff : ∀ r : Fin (T.m + 1),
                (qx < T.xs r ∧ T.xs r < p_i) ↔ (k0 ≤ r.val ∧ r.val < sb.regN 16) := by
              intro r; constructor
              · rintro ⟨h1, h2⟩
                refine ⟨?_, ?_⟩
                · by_contra hlt; push Not at hlt; linarith [hk2_all r hlt]
                · by_contra hge; push Not at hge; linarith [hb_ge_tgt r hge]
              · rintro ⟨h1, h2⟩; exact ⟨hk2_gt r h1, hb_lt r h1 h2⟩
            have hvis_dom : (∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q) ↔
                T.Visible q (mkPt p_i y) := by
              have hv_sym : T.Visible (mkPt p_i y) q ↔ T.Visible q (mkPt p_i y) := by
                simp only [Terrain.visible_iff_segment_subset, segment_symm]
              rw [← hv_sym]
              dsimp only [p_i, rightDom]; split_ifs with hyq
              · exact horiz_point_visible_left_le (hvalid idx hidx_lt).1 (hvalid idx hidx_lt).2
                  hq hright hyq
              · exact horiz_point_visible_left_gt (hvalid idx hidx_lt).1 (hvalid idx hidx_lt).2
                  hq hright (not_le.mp hyq)
            have hpi_reg : mkPt p_i y ∈ T.region := by
              dsimp only [p_i, rightDom]; split_ifs
              · exact (hvalid idx hidx_lt).2 (bArr idx) ⟨(hvalid idx hidx_lt).1, le_refl _⟩
              · exact (hvalid idx hidx_lt).2 (aArr idx) ⟨le_refl _, (hvalid idx hidx_lt).1⟩
            have hvis_test_iff :
                (sb.regN 17 = 0 ∨ (y - qy) / (p_i - qx) ≤ sb.regR 16) ↔
                (∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q) := by
              rw [hvis_dom, visible_slope_right_iff hq hpi_reg hp_gt]
              constructor
              · intro hor r hr1 hr2
                obtain ⟨h1, h2⟩ := (hknot_iff r).mp ⟨hr1, hr2⟩
                obtain ⟨h17_1, hmin_le, _⟩ := hb_pos (by omega)
                exact (hor.resolve_left (by omega)).trans (hmin_le r h1 h2)
              · intro hall
                by_cases h0 : sb.regN 16 = k0
                · exact Or.inl (hb_z h0)
                · obtain ⟨_, _, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hb_pos (by omega)
                  obtain ⟨h1, h2⟩ := (hknot_iff r0).mpr ⟨hr01, hr02⟩
                  exact Or.inr (by rw [hr0_eq]; exact hall r0 h1 h2)
            let testCond : BExpr :=
              .bor (.neq (.reg 17) (.const 0))
                   (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                               (.sub (.reg 17) (.reg qxReg)))
                         (.reg 16))
            have hqxb : qx ≤ bArr idx := (hright.trans_le (hvalid idx hidx_lt).1).le
            by_cases hpass : sb.regN 17 = 0 ∨ (y - qy) / (p_i - qx) ≤ sb.regR 16
            · have hct_t : evalB testCond sb = true := by
                rcases hpass with h | h <;>
                  simp [testCond, evalN, evalR, hFb.2.1 yReg hyR, hFb.2.1 qyReg hqyR,
                    hFb.2.1 qxReg hqxR, hb_pi, y, qy, qx, h]
              have hvis_i := hvis_test_iff.mp hpass
              obtain ⟨⟨te, he_e, hte⟩, hs_u, ho_u, hc_u⟩ :=
                hemit_upd sb hb_18 hb_m (hFb.1 base1Reg hb1R houtC_b1.symm)
                  (hFb.1 base2Reg hb2R houtC_b2.symm) hb_AN hb_HN hqxb hvis_i
              let p := emitPairVal swapEmit b1 b2 idx 0
              let σw := ((sb.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
              let σn := σw.writeRegN 18 (idx + 1)
              have he_inc : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) σw σn 4 := by
                have hv : evalN (.add (.reg 18) (.const 1)) σw = idx + 1 := by
                  simp [evalN, σw, show (18 : Fin 32) ≠ outCntReg by omega, hb_18]
                dsimp only [σn]; rw [← hv]; exact .setN _ _ _
              have hne16_o : (16 : Fin 32) ≠ outCntReg := by omega
              have hne17_o : (17 : Fin 32) ≠ outCntReg := by omega
              refine ⟨σn, _,
                .seq (.iteFalse hc_ov
                  (.iteTrue hc_r (.seq he_pi_p (.seq he_in (.iteTrue hct_t he_e))))) he_inc,
                ⟨by simp [σn]; omega,
                  by simp [σn, σw, hne16_o]; omega,
                  by simp [σn, σw, hne16_o, hb_kle],
                  by simp [σn, σw, show outCntReg ≠ 18 by omega]; omega,
                  by simp [σn, σw, show outCntReg ≠ 18 by omega]; omega,
                  fun h ↦ by
                    have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                    have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                    rw [h16] at h; rw [h17]; exact hb_z h,
                  fun h ↦ by
                    have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                    have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                    rw [h16] at h ⊢; rw [h17, show σn.regR 16 = sb.regR 16 from rfl]
                    exact hb_pos h,
                  fun r hr1 hr2 ↦ ⟨idx, Nat.lt_succ_self idx, hright,
                    hb_lt r hr1 (by simpa [σn, σw, hne16_o] using hr2)⟩,
                  by simpa [σn, σw, show outCntReg ≠ 18 by omega] using hs_u,
                  by simpa [σn, σw, show outCntReg ≠ 18 by omega] using ho_u,
                  by simpa [σn, σw, show outCntReg ≠ 18 by omega] using hc_u,
                  ⟨fun r hr hne ↦ by simp [σn, σw, show r ≠ 18 by omega, hne, hFb.1 r hr hne],
                    hFb.2.1, hFb.2.2.1, hFb.2.2.2.1,
                    fun id h1 h2 ↦ by
                      refine ⟨funext fun z ↦ ?_, ?_⟩
                      · simp only [σn, σw, RealRAMState.writeRegN_arrN,
                          RealRAMState.writeArrN_arrN_ne_id _ h2,
                            RealRAMState.writeArrN_arrN_ne_id _ h1]
                        exact congrFun (hFb.2.2.2.2.1 id h1 h2).1 z
                      · simp only [σn, σw, RealRAMState.writeRegN_highN,
                          RealRAMState.writeArrN_highN_ne _ h2,
                            RealRAMState.writeArrN_highN_ne _ h1]
                        exact (hFb.2.2.2.2.1 id h1 h2).2,
                    fun r hr ↦ by
                      have hne : r ≠ m := by omega
                      simp only [σn, σw, RealRAMState.writeRegN_arrN,
                        RealRAMState.writeArrN_arrN_ne_id _ hout12,
                        RealRAMState.writeArrN_arrN_ne_idx _ _ hne,
                        RealRAMState.writeArrN_arrN_ne_id _ hout12.symm]
                      exact hFb.2.2.2.2.2.1 r hr,
                    by simp only [σn, σw, RealRAMState.writeRegN_highN,
                        RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                        RealRAMState.writeRegN_regN_self,
                        RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self]
                       have := hFb.2.2.2.2.2.2.1; rw [hb_m] at this; omega,
                    by simp only [σn, σw, RealRAMState.writeRegN_highN,
                        RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                        RealRAMState.writeRegN_regN_self, RealRAMState.writeArrN_highN_self,
                        RealRAMState.writeArrN_highN_ne _ hout12.symm]
                       have := hFb.2.2.2.2.2.2.2; rw [hb_m] at this; omega⟩⟩,
                by simp [σn]; omega, ?_⟩
              · simp only [costB_nlt, costB_band, costB_rle, costB_rlt, costB_bor, costB_neq, costR,
                costN, σn, σw, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide),
                  RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                  RealRAMState.writeArrN_regN]
                omega
            · push Not at hpass
              have hcf_t : evalB testCond sb = false := by
                have h1 : ¬ sb.regN 17 = 0 := hpass.1
                have h2 : ¬ (y - qy) / (p_i - qx) ≤ sb.regR 16 := not_le.mpr hpass.2
                simp [testCond, evalN, evalR, hFb.2.1 yReg hyR, hFb.2.1 qyReg hqyR,
                  hFb.2.1 qxReg hqxR, hb_pi, y, qy, qx, h1, h2]
              have hnvis_i : ¬ ∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q :=
                fun hv ↦ by
                  rcases hvis_test_iff.mpr hv with h1 | h2
                  · exact hpass.1 h1
                  · linarith [hpass.2]
              let σn := sb.writeRegN 18 (idx + 1)
              have he_inc : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) sb σn 4 := by
                have hv : evalN (.add (.reg 18) (.const 1)) sb = idx + 1 := by simp [evalN, hb_18]
                dsimp only [σn]; rw [← hv]; exact .setN _ _ _
              refine ⟨σn, _,
                .seq (.iteFalse hc_ov
                  (.iteTrue hc_r (.seq he_pi_p (.seq he_in (.iteFalse hcf_t (.skip sb)))))) he_inc,
                ⟨by simp [σn]; omega, by simp [σn]; omega, by simp [σn, hb_kle],
                  by simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                    hb_m]; exact hm0_le,
                  by simp [σn, show outCntReg ≠ 18 by omega, hb_m]; omega,
                  by simpa [σn] using hb_z, by simpa [σn] using hb_pos,
                  fun r hr1 hr2 ↦ ⟨idx, Nat.lt_succ_self idx, hright,
                    hb_lt r hr1 (by simpa [σn] using hr2)⟩,
                  fun r hr1 hr2 ↦ by
                    simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                      hb_m, RealRAMState.writeRegN_arrN, hb_AN] at hr2 ⊢
                    obtain ⟨j, hj, hqb, heq, hv⟩ := hemit_s r hr1 hr2
                    exact ⟨j, Nat.lt_succ_of_lt hj, hqb, heq, hv⟩,
                  fun r₁ r₂ hr1 h12 hr2 ↦ by
                    simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                      hb_m, RealRAMState.writeRegN_arrN, hb_AN] at hr2 ⊢
                    obtain ⟨j₁, j₂, h1, h2, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hr2
                    exact ⟨j₁, j₂, h1, Nat.lt_succ_of_lt h2, e1, e2⟩,
                  fun j hj hqb hv ↦ by
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                    · simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠
                      18 by omega),
                        hb_m, RealRAMState.writeRegN_arrN, hb_AN]
                      exact hemit_c j hlt hqb hv
                    · exact (hnvis_i hv).elim,
                  ⟨fun r hr hne ↦ by simp [σn, show r ≠ 18 by omega, hFb.1 r hr hne],
                    hFb.2.1, hFb.2.2.1, hFb.2.2.2.1, hFb.2.2.2.2.1, hFb.2.2.2.2.2.1,
                    by simp [σn, show outCntReg ≠ 18 by omega, hFb.2.2.2.2.2.2.1],
                    by simp [σn, show outCntReg ≠ 18 by omega, hFb.2.2.2.2.2.2.2]⟩⟩,
                by simp [σn]; omega, ?_⟩
              · simp only [costB_nlt, costB_band, costB_rle, costB_rlt, costB_bor, costB_neq, costR,
                costN, σn, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide)]
                omega
          · have hleft : bArr idx < qx := by
              by_contra hge; push Not at hge; exact hov ⟨not_lt.mp hright, hge⟩
            have hc_r : evalB (.rlt (.reg qxReg) (.load inL (.reg 18))) σ = false := by
              simp only [evalB_rlt, evalR, evalN]
              change decide (σ.regR qxReg < σ.arrR inL idx) = false
              rw [ha_i, hqx_s]; simp [hright]
            let σn := σ.writeRegN 18 (idx + 1)
            have he_inc : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) σ σn 4 :=
              .setN _ _ _
            refine ⟨σn, _, .seq (.iteFalse hc_ov (.iteFalse hc_r (.skip σ))) he_inc,
              ⟨by simp [σn]; omega, by simp [σn, hk0_le], by simp [σn, hk_le],
                by simp [σn, show outCntReg ≠ 18 by omega, hm0_le],
                by simp [σn, show outCntReg ≠ 18 by omega]; omega,
                by simpa [σn] using hk_zero, by simpa [σn] using hk_pos,
                fun r hr1 hr2 ↦ by
                  obtain ⟨j0, hj0, hqa0, hxr0⟩ := hk_lt_prev r hr1 (by simpa [σn] using hr2)
                  exact ⟨j0, Nat.lt_succ_of_lt hj0, hqa0, hxr0⟩,
                fun r hr1 hr2 ↦ by
                  simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                    RealRAMState.writeRegN_arrN] at hr2 ⊢
                  obtain ⟨j, hj, hqb, heq, hv⟩ := hemit_s r hr1 hr2
                  exact ⟨j, Nat.lt_succ_of_lt hj, hqb, heq, hv⟩,
                fun r₁ r₂ hr1 h12 hr2 ↦ by
                  simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                    RealRAMState.writeRegN_arrN] at hr2 ⊢
                  obtain ⟨j₁, j₂, h1, h2, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hr2
                  exact ⟨j₁, j₂, h1, Nat.lt_succ_of_lt h2, e1, e2⟩,
                fun j hj hqb hv ↦ by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                      RealRAMState.writeRegN_arrN]
                    exact hemit_c j hlt hqb hv
                  · linarith,
                ⟨fun r hr hne ↦ by simp [σn, show r ≠ 18 by omega, hF.1 r hr hne],
                  hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
                  by simp [σn, show outCntReg ≠ 18 by omega, hF.2.2.2.2.2.2.1],
                  by simp [σn, show outCntReg ≠ 18 by omega, hF.2.2.2.2.2.2.2]⟩⟩,
              by simp [σn]; omega, ?_⟩
            · simp only [costB_nlt, costB_band, costB_rle, costB_rlt, costR, costN, σn,
              RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide)]
              omega)
      s3 hP1_init
  obtain ⟨h4_le, _, _, hm4_ge, _, _, _, _, hemit4_s, hemit4_ord, hemit4_c, hF4⟩ := hP1_end
  have h4_eq : s4.regN 18 = cnt := by
    have hcnt4 : s4.regN cntReg = cnt := hF4.1 cntReg hcntR houtC_cnt.symm
    have hnot : ¬ s4.regN 18 < cnt := by simpa [evalN, hcnt4] using hc_p1_f
    omega
  rw [h4_eq] at hemit4_s hemit4_ord hemit4_c
  refine ⟨s4, _,
    .seq he_p1_0 (.seq he_k1 (.seq he_p1_h (.seq he_p1_m (.seq he_p1_i0 he_p1_w)))),
    hm4_ge, hF4.2.2.2.2.2.1, hemit4_s, hemit4_ord, hemit4_c,
    hF4.1, hF4.2.1, hF4.2.2.1, hF4.2.2.2.1, hF4.2.2.2.2.1,
    hF4.2.2.2.2.2.2.1, hF4.2.2.2.2.2.2.2, ?_⟩
  simp only [costB_nlt, costN, s1, s3, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide),
    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 17 by decide),
    RealRAMState.writeRegR_regN] at ht_k1 ht_p1
  omega

/-- Exact Hoare specification for Pass 2 (`horizPointVisPass2Stmt`). -/
private theorem exec_horizPointVisPass2Stmt (T : Terrain) (yReg qxReg qyReg : Fin 32)
    (inL inR : Fin 16) (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hyR : yReg.val < 16) (hqxR : qxReg.val < 16) (hqyR : qyReg.val < 16)
    (hcntR : cntReg.val < 16) (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC0 : outCntReg ≠ 0)
    (houtC_cnt : outCntReg ≠ cntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (s4 : RealRAMState) (hT : TerrainLoaded T s4)
    (hq : mkPt (s4.regR qxReg) (s4.regR qyReg) ∈ T.region)
    (hvalid : ∀ i < s4.regN cntReg,
      s4.arrR inL i ≤ s4.arrR inR i ∧
      ∀ t ∈ Set.Icc (s4.arrR inL i) (s4.arrR inR i), mkPt t (s4.regR yReg) ∈ T.region)
    (hsep : ∀ i, i + 1 < s4.regN cntReg → s4.arrR inR i < s4.arrR inL (i + 1)) :
    let cnt := s4.regN cntReg
    let b1 := s4.regN base1Reg
    let b2 := s4.regN base2Reg
    let m₁ := s4.regN outCntReg
    let y := s4.regR yReg
    let q := mkPt (s4.regR qxReg) (s4.regR qyReg)
    let qx := s4.regR qxReg
    ∃ s8 t₂, Exec (horizPointVisPass2Stmt yReg qxReg qyReg inL inR cntReg base1Reg base2Reg
        swapEmit out1 out2 outCntReg) s4 s8 t₂ ∧
      m₁ ≤ s8.regN outCntReg ∧
      (∀ r < m₁, s8.arrN out1 r = s4.arrN out1 r ∧ s8.arrN out2 r = s4.arrN out2 r) ∧
      (∀ r, m₁ ≤ r → r < s8.regN outCntReg →
        ∃ j < cnt, s4.arrR inR j < qx ∧
          (s8.arrN out1 r, s8.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0 ∧
          ∃ u ∈ Set.Icc (s4.arrR inL j) (s4.arrR inR j), T.Visible (mkPt u y) q) ∧
      (∀ r₁ r₂, m₁ ≤ r₁ → r₁ < r₂ → r₂ < s8.regN outCntReg →
        ∃ j₁ j₂, j₂ < j₁ ∧ j₁ < cnt ∧
          (s8.arrN out1 r₁, s8.arrN out2 r₁) = emitPairVal swapEmit b1 b2 j₁ 0 ∧
          (s8.arrN out1 r₂, s8.arrN out2 r₂) = emitPairVal swapEmit b1 b2 j₂ 0) ∧
      (∀ j < cnt, s4.arrR inR j < qx →
        (∃ u ∈ Set.Icc (s4.arrR inL j) (s4.arrR inR j), T.Visible (mkPt u y) q) →
        ∃ r, m₁ ≤ r ∧ r < s8.regN outCntReg ∧
          (s8.arrN out1 r, s8.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → s8.regN r = s4.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → s8.regR r = s4.regR r) ∧
      s8.arrR = s4.arrR ∧ s8.highR = s4.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        s8.arrN id = s4.arrN id ∧ s8.highN id = s4.highN id) ∧
      s8.highN out1 ≤ max (s4.highN out1) (s8.regN outCntReg) ∧
      s8.highN out2 ≤ max (s4.highN out2) (s8.regN outCntReg) ∧
      t₂ ≤ 85 * cnt + 60 * (T.m + 1) + 40 := by
  intro cnt b1 b2 m₁ y q qx
  obtain ⟨hm, hxs, hys⟩ := hT
  let qy := s4.regR qyReg
  let aArr := s4.arrR inL
  let bArr := s4.arrR inR
  have hmono_a : ∀ i j, i < j → j < cnt → aArr i < aArr j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact (hvalid i (by omega)).1.trans_lt (hsep i hj)
      · exact (ih (by omega) (by omega)).trans ((hvalid j (by omega)).1.trans_lt (hsep j hj))
  have hmono_b : ∀ i j, i < j → j < cnt → bArr i < bArr j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact (hsep i hj).trans_le (hvalid (i + 1) hj).1
      · exact (ih (by omega) (by omega)).trans ((hsep j hj).trans_le (hvalid (j + 1) hj).1)
  let Frame : RealRAMState → Prop := fun σ ↦
    (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ.regN r = s4.regN r) ∧
    (∀ r : Fin 32, r.val < 16 → σ.regR r = s4.regR r) ∧
    σ.arrR = s4.arrR ∧ σ.highR = s4.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = s4.arrN id ∧ σ.highN id = s4.highN id) ∧
    (∀ r < m₁, σ.arrN out1 r = s4.arrN out1 r ∧ σ.arrN out2 r = s4.arrN out2 r) ∧
    σ.highN out1 ≤ max (s4.highN out1) (σ.regN outCntReg) ∧
    σ.highN out2 ≤ max (s4.highN out2) (σ.regN outCntReg)
  have hFrame_T : ∀ σ, Frame σ → TerrainLoaded T σ := fun σ hF ↦
    ⟨by rw [hF.1 0 (by decide) houtC0.symm, hm],
      fun i ↦ by rw [hF.2.2.1]; exact hxs i,
      fun i ↦ by rw [hF.2.2.1]; exact hys i⟩
  let s5 := s4.writeRegN 16 (T.m + 1)
  have he_p2_0 : Exec (b := false) (.setN 16 (.add (.reg 0) (.const 1))) s4 s5 4 := by
    have hv : evalN (.add (.reg 0) (.const 1)) s4 = T.m + 1 := by simp [evalN, hm]
    dsimp only [s5]; rw [← hv]; exact .setN _ _ _
  have hT5 : TerrainLoaded T s5 := ⟨by simp [s5, hm], hxs, hys⟩
  obtain ⟨s6, t_k2, he_k2, hk6_le, hk6_all, hk6_lt, hN6, hR6, hAR6, hHR6, hAN6, hHN6, ht_k2⟩ :=
    exec_retreatKnotsGeLoop T 16 qxReg s5 hT5 (by simp [s5])
      (fun k hk ↦ by simp [s5] at hk; omega)
  simp only [s5, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_regR]
    at hk6_le hk6_all hk6_lt ht_k2
  let kL0 := s6.regN 16
  have hm6 : s6.regN outCntReg = m₁ := by
    rw [hN6 outCntReg (by omega)]; simp [s5, show outCntReg ≠ 16 by omega, m₁]
  have hF6 : Frame s6 :=
    ⟨fun r hr _ ↦ by rw [hN6 r (by omega)]; simp [s5, show r ≠ 16 by omega],
      fun r _ ↦ by rw [hR6]; rfl, hAR6, hHR6,
      fun _ _ _ ↦ ⟨hAN6 ▸ rfl, hHN6 ▸ rfl⟩,
      fun _ _ ↦ ⟨hAN6 ▸ rfl, hAN6 ▸ rfl⟩,
      by rw [hHN6, hm6]; exact le_max_left _ _, by rw [hHN6, hm6]; exact le_max_left _ _⟩
  let s7 := ((s6.writeRegN 17 0).writeRegR 16 0).writeRegN 19 cnt
  have he_p2_h : Exec (b := false) (.setN 17 (.const 0)) s6 (s6.writeRegN 17 0) 2 := .setN _ _ _
  have he_p2_m : Exec (b := false) (.setR 16 (.const 0)) (s6.writeRegN 17 0)
      ((s6.writeRegN 17 0).writeRegR 16 0) 2 := .setR _ _ _
  have he_p2_rem : Exec (b := false) (.setN 19 (.reg cntReg))
      ((s6.writeRegN 17 0).writeRegR 16 0) s7 2 := by
    have hv : evalN (.reg cntReg) ((s6.writeRegN 17 0).writeRegR 16 0) = cnt := by
      simp [evalN, show cntReg ≠ 17 by omega, hF6.1 cntReg hcntR houtC_cnt.symm, cnt]
    dsimp only [s7]; rw [← hv]; exact .setN _ _ _
  -- Phase 2B: Pass 2 loop (right-to-left over `rem = cnt..1`, `idx = rem - 1`).
  let leftDom : ℕ → ℝ := fun i ↦ if qy ≤ y then aArr i else bArr i
  let P2Inv : RealRAMState → Prop := fun σ ↦
    let rem := σ.regN 19
    let k1 := σ.regN 16
    let m := σ.regN outCntReg
    rem ≤ cnt ∧ k1 ≤ kL0 ∧ m₁ ≤ m ∧
    (k1 = kL0 → σ.regN 17 = 0) ∧
    (k1 < kL0 → σ.regN 17 = 1 ∧
      (∀ r : Fin (T.m + 1), k1 ≤ r.val → r.val < kL0 →
        σ.regR 16 ≤ (T.ys r - qy) / (qx - T.xs r)) ∧
      (∃ r : Fin (T.m + 1), k1 ≤ r.val ∧ r.val < kL0 ∧
        σ.regR 16 = (T.ys r - qy) / (qx - T.xs r))) ∧
    (∀ r : Fin (T.m + 1), k1 ≤ r.val → r.val < kL0 →
      ∃ j, rem ≤ j ∧ j < cnt ∧ bArr j < qx ∧ leftDom j < T.xs r) ∧
    (∀ r < m₁, σ.arrN out1 r = s4.arrN out1 r ∧ σ.arrN out2 r = s4.arrN out2 r) ∧
    (∀ r, m₁ ≤ r → r < m →
      ∃ j, rem ≤ j ∧ j < cnt ∧ bArr j < qx ∧
        (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0 ∧
        ∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) ∧
    (∀ r₁ r₂, m₁ ≤ r₁ → r₁ < r₂ → r₂ < m →
      ∃ j₁ j₂, rem ≤ j₂ ∧ j₂ < j₁ ∧ j₁ < cnt ∧
        (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 j₁ 0 ∧
        (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 j₂ 0) ∧
    (∀ j, rem ≤ j → j < cnt → bArr j < qx →
      (∃ u ∈ Set.Icc (aArr j) (bArr j), T.Visible (mkPt u y) q) →
      ∃ r, m₁ ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 j 0) ∧
    Frame σ
  have hP2_init : P2Inv s7 :=
    ⟨le_refl cnt, le_refl kL0, by simp [s7, show outCntReg ≠ 19 by omega,
      show outCntReg ≠ 17 by omega, hm6],
      fun _ ↦ by simp [s7], fun h ↦ by simp [s7, kL0] at h,
      fun _ h1 h2 ↦ by simp [s7] at h1; omega,
      fun _ _ ↦ by simp [s7, hAN6, s5],
      fun _ _ h2 ↦ by
        simp [s7, show outCntReg ≠ 19 by omega, show outCntReg ≠ 17 by omega, hm6] at h2; omega,
      fun _ _ _ _ h3 ↦ by
        simp [s7, show outCntReg ≠ 19 by omega, show outCntReg ≠ 17 by omega, hm6] at h3; omega,
      fun _ h1 h2 ↦ by simp [s7] at h1; omega,
      ⟨fun r hr hne ↦ by simp [s7, show r ≠ 19 by omega, show r ≠ 17 by omega, hF6.1 r hr hne],
        fun r hr ↦ by simp [s7, show r ≠ 16 by omega, hF6.2.1 r hr],
        hF6.2.2.1, hF6.2.2.2.1, hF6.2.2.2.2.1, hF6.2.2.2.2.2.1,
        by simp [s7, show outCntReg ≠ 19 by omega, show outCntReg ≠ 17 by omega, hF6.2.2.2.2.2.2.1],
        by simp [s7, show outCntReg ≠ 19 by omega, show outCntReg ≠
          17 by omega, hF6.2.2.2.2.2.2.2]⟩⟩
  obtain ⟨s8, t_p2, he_p2_w, hP2_end, hc_p2_f, ht_p2⟩ :=
    exec_while_potential (b := false)
      (c := .nlt (.const 0) (.reg 19))
      (body := seqList [
        .setN 18 (.sub (.reg 19) (.const 1)),
        Stmt.ifThen (.rlt (.load inR (.reg 18)) (.reg qxReg)) (seqList [
          .ite (.rle (.reg qyReg) (.reg yReg))
            (.setR 17 (.load inL (.reg 18)))
            (.setR 17 (.load inR (.reg 18))),
          slopeScanLeftLoop 16 17 qxReg qyReg 17 16 18,
          Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                            (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                                        (.sub (.reg qxReg) (.reg 17)))
                                  (.reg 16)))
            (emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg)
        ]),
        .setN 19 (.sub (.reg 19) (.const 1))
      ])
      P2Inv (fun σ ↦ σ.regN 19)
      (fun σ ↦ 85 * σ.regN 19 + 40 * σ.regN 16)
      (fun σ hI hct ↦ by
        obtain ⟨hrem_le, hk1_le, hm1_le, hk_z, hk_pos, hk_gt_prev,
          hp1_keep, hemit_s, hemit_ord, hemit_c, hF⟩ := hI
        have hrem_pos : 0 < σ.regN 19 := by
          simp only [evalB_nlt, evalN] at hct; exact of_decide_eq_true hct
        let rem := σ.regN 19
        let idx := rem - 1
        let m := σ.regN outCntReg
        let s_i := σ.writeRegN 18 idx
        have he_i : Exec (b := false) (.setN 18 (.sub (.reg 19) (.const 1))) σ s_i 4 := .setN _ _ _
        have hqx_s : s_i.regR qxReg = qx := hF.2.1 qxReg hqxR
        have hqy_s : s_i.regR qyReg = qy := hF.2.1 qyReg hqyR
        have hy_s : s_i.regR yReg = y := hF.2.1 yReg hyR
        have ha_i : s_i.arrR inL idx = aArr idx := by simp [s_i, hF.2.2.1, aArr]
        have hb_i : s_i.arrR inR idx = bArr idx := by simp [s_i, hF.2.2.1, bArr]
        by_cases hleft : bArr idx < qx
        · have hc_l : evalB (.rlt (.load inR (.reg 18)) (.reg qxReg)) s_i = true := by
            simp [evalR, evalN, s_i, hb_i, hqx_s, hleft]
          let p_i := leftDom idx
          have hp_lt : p_i < qx := by
            dsimp only [p_i, leftDom]; split_ifs
            · exact (hvalid idx (by omega)).1.trans_lt hleft
            · exact hleft
          let sa := s_i.writeRegR 17 p_i
          have he_pi : ∃ t_p, Exec (b := false)
              (.ite (.rle (.reg qyReg) (.reg yReg))
                (.setR 17 (.load inL (.reg 18)))
                (.setR 17 (.load inR (.reg 18)))) s_i sa t_p ∧ t_p ≤ 8 := by
            by_cases hyq : qy ≤ y
            · have hc : evalB (.rle (.reg qyReg) (.reg yReg)) s_i = true := by
                simp [evalR, hqy_s, hy_s, hyq]
              have hs : Exec (b := false) (.setR 17 (.load inL (.reg 18))) s_i sa 3 := by
                have hv : evalR (.load inL (.reg 18)) s_i = p_i := by
                  simp [evalR, evalN, s_i, ha_i, p_i, leftDom, hyq]
                dsimp only [sa]; rw [← hv]; exact .setR _ _ _
              exact ⟨_, .iteTrue hc hs, by simp [costR]⟩
            · have hc : evalB (.rle (.reg qyReg) (.reg yReg)) s_i = false := by
                simp [evalR, hqy_s, hy_s, hyq]
              have hs : Exec (b := false) (.setR 17 (.load inR (.reg 18))) s_i sa 3 := by
                have hv : evalR (.load inR (.reg 18)) s_i = p_i := by
                  simp [evalR, evalN, s_i, hb_i, p_i, leftDom, hyq]
                dsimp only [sa]; rw [← hv]; exact .setR _ _ _
              exact ⟨_, .iteFalse hc hs, by simp [costR]⟩
          obtain ⟨t_p, he_pi_p, ht_p⟩ := he_pi
          have hTa : TerrainLoaded T sa := by
            obtain ⟨a1, a2, a3⟩ := hFrame_T σ hF
            exact ⟨by simp [sa, s_i, a1], a2, a3⟩
          have hqx_a : sa.regR qxReg = qx := by simp [sa, show qxReg ≠ 17 by omega, hqx_s]
          have hqy_a : sa.regR qyReg = qy := by simp [sa, show qyReg ≠ 17 by omega, hqy_s]
          obtain ⟨sb, t_in, he_in, hb_le, hb_z, hb_pos, hb_gt, hb_le_tgt,
            hb_N, hb_R, hb_AR, hb_HR, hb_AN, hb_HN, ht_in⟩ :=
            exec_slopeScanLeftLoop T 16 17 qxReg qyReg 17 16 18
              (by decide) (by omega) (by omega) (by omega) (by omega)
              (by decide) (by decide) (by decide)
              kL0 sa hTa (by simp [sa, s_i, hk1_le]) hk6_le
              (by simpa [sa, s_i] using hk_z)
              (by simpa [sa, s_i, hqx_a, hqy_a] using hk_pos)
              (fun r hr1 hr2 ↦ by
                obtain ⟨j0, hj01, hj02, _, hxr0⟩ := hk_gt_prev r (by simpa [sa, s_i] using hr1) hr2
                simp only [sa, RealRAMState.writeRegR_regR_self]
                refine lt_trans ?_ hxr0
                dsimp only [p_i, leftDom]; split_ifs
                · exact hmono_a idx j0 (by omega) hj02
                · exact hmono_b idx j0 (by omega) hj02)
          simp only [sa, s_i, hqx_a, hqy_a, RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide)]
            at hb_le hb_pos hb_gt hb_le_tgt ht_in
          have hb_18 : sb.regN 18 = idx := by rw [hb_N 18 (by decide) (by decide)]; simp [sa, s_i]
          have hb_19 : sb.regN 19 = rem := by
            rw [hb_N 19 (by decide) (by decide)]; simp [sa, s_i, rem]
          have hb_m : sb.regN outCntReg = m := by
            rw [hb_N outCntReg (by omega) (by omega)]; simp [sa, s_i, show outCntReg ≠
              18 by omega, m]
          have hb_pi : sb.regR 17 = p_i := by rw [hb_R 17 (by decide) (by decide)]; simp [sa]
          have hFb : Frame sb :=
            ⟨fun r hr hne ↦ by rw [hb_N r (by omega) (by omega)]; simp [sa, s_i, show r ≠
              18 by omega, hF.1 r hr hne],
              fun r hr ↦ by rw [hb_R r (by omega) (by omega)]; simp [sa, s_i, show r ≠
                17 by omega, hF.2.1 r hr],
              hb_AR.trans hF.2.2.1, hb_HR.trans hF.2.2.2.1,
              fun id h1 h2 ↦ by rw [hb_AN, hb_HN]; exact hF.2.2.2.2.1 id h1 h2,
              fun r hr ↦ by rw [hb_AN]; exact hF.2.2.2.2.2.1 r hr,
              by rw [hb_HN, hb_m]; exact hF.2.2.2.2.2.2.1,
              by rw [hb_HN, hb_m]; exact hF.2.2.2.2.2.2.2⟩
          have hknot_iff : ∀ r : Fin (T.m + 1),
              (p_i < T.xs r ∧ T.xs r < qx) ↔ (sb.regN 16 ≤ r.val ∧ r.val < kL0) := by
            intro r; constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, ?_⟩
              · by_contra hlt; push Not at hlt; linarith [hb_le_tgt r hlt]
              · by_contra hge; push Not at hge; linarith [hk6_all r hge]
            · rintro ⟨h1, h2⟩; exact ⟨hb_gt r h1 h2, hk6_lt r h2⟩
          have hvis_dom : (∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q) ↔
              T.Visible (mkPt p_i y) q := by
            dsimp only [p_i, leftDom]; split_ifs with hyq
            · exact horiz_point_visible_right_le (hvalid idx (by omega)).1
                (hvalid idx (by omega)).2 hq hleft hyq
            · exact horiz_point_visible_right_gt (hvalid idx (by omega)).1
                (hvalid idx (by omega)).2 hq hleft (not_le.mp hyq)
          have hpi_reg : mkPt p_i y ∈ T.region := by
            dsimp only [p_i, leftDom]; split_ifs
            · exact (hvalid idx (by omega)).2 (aArr idx) ⟨le_refl _, (hvalid idx (by omega)).1⟩
            · exact (hvalid idx (by omega)).2 (bArr idx) ⟨(hvalid idx (by omega)).1, le_refl _⟩
          have hvis_test_iff :
              (sb.regN 17 = 0 ∨ (y - qy) / (qx - p_i) ≤ sb.regR 16) ↔
              (∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q) := by
            rw [hvis_dom]
            have hsym : T.Visible (mkPt p_i y) q ↔ T.Visible q (mkPt p_i y) := by
              simp only [Terrain.visible_iff_segment_subset, segment_symm]
            rw [hsym, visible_slope_left_iff hq hpi_reg hp_lt]
            constructor
            · intro hor r hr1 hr2
              obtain ⟨h1, h2⟩ := (hknot_iff r).mp ⟨hr1, hr2⟩
              obtain ⟨h17_1, hmin_le, _⟩ := hb_pos (by omega)
              exact (hor.resolve_left (by omega)).trans (hmin_le r h1 h2)
            · intro hall
              by_cases h0 : sb.regN 16 = kL0
              · exact Or.inl (hb_z h0)
              · obtain ⟨_, _, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hb_pos (by omega)
                obtain ⟨h1, h2⟩ := (hknot_iff r0).mpr ⟨hr01, hr02⟩
                exact Or.inr (by rw [hr0_eq]; exact hall r0 h1 h2)
          let testCond : BExpr :=
            .bor (.neq (.reg 17) (.const 0))
                 (.rle (.div (.sub (.reg yReg) (.reg qyReg))
                             (.sub (.reg qxReg) (.reg 17)))
                       (.reg 16))
          by_cases hpass : sb.regN 17 = 0 ∨ (y - qy) / (qx - p_i) ≤ sb.regR 16
          · have hct_t : evalB testCond sb = true := by
              rcases hpass with h | h <;>
                simp [testCond, evalN, evalR, hFb.2.1 yReg hyR, hFb.2.1 qyReg hqyR,
                  hFb.2.1 qxReg hqxR, hb_pi, y, qy, qx, h]
            have hvis_i := hvis_test_iff.mp hpass
            obtain ⟨te, he_e, hte⟩ :=
              exec_emitPairStmt 18 none base1Reg base2Reg swapEmit out1 out2 outCntReg sb
            rw [hb_m, hFb.1 base1Reg hb1R houtC_b1.symm, hFb.1 base2Reg hb2R houtC_b2.symm,
              hb_18] at he_e
            let p := emitPairVal swapEmit b1 b2 idx 0
            let σw := ((sb.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
            let σn := σw.writeRegN 19 idx
            have he_dec : Exec (b := false) (.setN 19 (.sub (.reg 19) (.const 1))) σw σn 4 := by
              have hv : evalN (.sub (.reg 19) (.const 1)) σw = idx := by
                simp [evalN, σw, show (19 : Fin 32) ≠ outCntReg by omega, hb_19, idx]
              dsimp only [σn]; rw [← hv]; exact .setN _ _ _
            have hget_lt : ∀ r < m, (σn.arrN out1 r, σn.arrN out2 r) =
                (σ.arrN out1 r, σ.arrN out2 r) := fun r hr ↦ by
              have hne : r ≠ m := hr.ne
              simp only [σn, σw, RealRAMState.writeRegN_arrN,
                RealRAMState.writeArrN_arrN_ne_id _ hout12,
                RealRAMState.writeArrN_arrN_ne_id _ hout12.symm,
                RealRAMState.writeArrN_arrN_ne_idx _ _ hne, hb_AN, sa, s_i,
                RealRAMState.writeRegR_arrN]
            have hget_m : (σn.arrN out1 m, σn.arrN out2 m) = p := by
              simp only [σn, σw, RealRAMState.writeRegN_arrN,
                RealRAMState.writeArrN_arrN_ne_id _ hout12, RealRAMState.writeArrN_arrN_self]
            refine ⟨σn, _,
              .seq he_i (.seq (.iteTrue hc_l (.seq he_pi_p (.seq he_in (.iteTrue hct_t he_e))))
                he_dec),
              ⟨by simp [σn, idx]; omega,
                by simp [σn, σw, show (16 : Fin 32) ≠ outCntReg by omega]; omega,
                by simp [σn, σw, show outCntReg ≠ 19 by omega]; omega,
                fun h ↦ by
                  simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠
                    19 by decide),
                    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                    RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ 19 by decide),
                    RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ outCntReg by omega),
                    RealRAMState.writeArrN_regN] at h ⊢
                  exact hb_z h,
                fun h ↦ by
                  simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠
                    19 by decide),
                    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                    RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ 19 by decide),
                    RealRAMState.writeRegN_regN_ne _ (show (17 : Fin 32) ≠ outCntReg by omega),
                    RealRAMState.writeRegN_regR, RealRAMState.writeArrN_regN,
                    RealRAMState.writeArrN_regR] at h ⊢
                  exact hb_pos h,
                fun r hr1 hr2 ↦ ⟨idx, by simp [σn], by omega, hleft,
                  hb_gt r (by simpa [σn, σw, show (16 : Fin 32) ≠
                    outCntReg by omega] using hr1) hr2⟩,
                fun r hr ↦ by
                  have h1 := hget_lt r (hr.trans_le hm1_le)
                  exact ⟨(congrArg Prod.fst h1).trans (hp1_keep r hr).1,
                    (congrArg Prod.snd h1).trans (hp1_keep r hr).2⟩,
                fun r hr1 hr2 ↦ by
                  simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠
                    19 by omega),
                    RealRAMState.writeRegN_regN_self] at hr2 ⊢
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                  · rw [hget_lt r hlt]
                    obtain ⟨j, hj1, hj2, hjb, heq, hv⟩ := hemit_s r hr1 hlt
                    exact ⟨j, by omega, hj2, hjb, heq, hv⟩
                  · rw [hget_m]; exact ⟨idx, le_refl _, by omega, hleft, rfl, hvis_i⟩,
                fun r₁ r₂ hr1 h12 hr2 ↦ by
                  simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠
                    19 by omega),
                    RealRAMState.writeRegN_regN_self] at hr2 ⊢
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                  · rw [hget_lt r₁ (h12.trans hlt), hget_lt r₂ hlt]
                    obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hlt
                    exact ⟨j₁, j₂, by omega, h2, h3, e1, e2⟩
                  · rw [hget_lt r₁ h12, hget_m]
                    obtain ⟨j₁, hj1, hj2, _, e1, _⟩ := hemit_s r₁ hr1 h12
                    exact ⟨j₁, idx, le_refl _, by omega, hj2, e1, rfl⟩,
                fun j hj1 hj2 hjb hv ↦ by
                  simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠
                    19 by omega),
                    RealRAMState.writeRegN_regN_self] at hj1 ⊢
                  by_cases heq_j : j = idx
                  · subst heq_j; exact ⟨m, hm1_le, Nat.lt_succ_self m, hget_m⟩
                  · obtain ⟨r, hr1, hr2, hr_eq⟩ := hemit_c j (by omega) hj2 hjb hv
                    exact ⟨r, hr1, Nat.lt_succ_of_lt hr2, by rw [hget_lt r hr2]; exact hr_eq⟩,
                ⟨fun r hr hne ↦ by simp [σn, σw, show r ≠ 19 by omega, hne, hFb.1 r hr hne],
                  hFb.2.1, hFb.2.2.1, hFb.2.2.2.1,
                  fun id h1 h2 ↦ by
                    refine ⟨funext fun z ↦ ?_, ?_⟩
                    · simp only [σn, σw, RealRAMState.writeRegN_arrN,
                        RealRAMState.writeArrN_arrN_ne_id _ h2,
                          RealRAMState.writeArrN_arrN_ne_id _ h1]
                      exact congrFun (hFb.2.2.2.2.1 id h1 h2).1 z
                    · simp only [σn, σw, RealRAMState.writeRegN_highN,
                        RealRAMState.writeArrN_highN_ne _ h2, RealRAMState.writeArrN_highN_ne _ h1]
                      exact (hFb.2.2.2.2.1 id h1 h2).2,
                  fun r hr ↦ by
                    have h1 := hget_lt r (hr.trans_le hm1_le)
                    exact ⟨(congrArg Prod.fst h1).trans (hF.2.2.2.2.2.1 r hr).1,
                      (congrArg Prod.snd h1).trans (hF.2.2.2.2.2.1 r hr).2⟩,
                  by simp only [σn, σw, RealRAMState.writeRegN_highN,
                      RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                      RealRAMState.writeRegN_regN_self,
                      RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self]
                     have := hFb.2.2.2.2.2.2.1; rw [hb_m] at this; omega,
                  by simp only [σn, σw, RealRAMState.writeRegN_highN,
                      RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                      RealRAMState.writeRegN_regN_self, RealRAMState.writeArrN_highN_self,
                      RealRAMState.writeArrN_highN_ne _ hout12.symm]
                     have := hFb.2.2.2.2.2.2.2; rw [hb_m] at this; omega⟩⟩,
              by simp [σn, idx]; omega, ?_⟩
            · simp only [costB_nlt, costB_rlt, costB_rle, costB_bor, costB_neq, costR, costN, σn,
              σw, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 19 by decide),
                RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ outCntReg by omega),
                RealRAMState.writeArrN_regN]
              omega
          · push Not at hpass
            have hcf_t : evalB testCond sb = false := by
              have h1 : ¬ sb.regN 17 = 0 := hpass.1
              have h2 : ¬ (y - qy) / (qx - p_i) ≤ sb.regR 16 := not_le.mpr hpass.2
              simp [testCond, evalN, evalR, hFb.2.1 yReg hyR, hFb.2.1 qyReg hqyR,
                hFb.2.1 qxReg hqxR, hb_pi, y, qy, qx, h1, h2]
            have hnvis_i : ¬ ∃ u ∈ Set.Icc (aArr idx) (bArr idx), T.Visible (mkPt u y) q :=
              fun hv ↦ by
                rcases hvis_test_iff.mpr hv with h1 | h2
                · exact hpass.1 h1
                · linarith [hpass.2]
            let σn := sb.writeRegN 19 idx
            have he_dec : Exec (b := false) (.setN 19 (.sub (.reg 19) (.const 1))) sb σn 4 := by
              have hv : evalN (.sub (.reg 19) (.const 1)) sb = idx := by simp [evalN, hb_19, idx]
              dsimp only [σn]; rw [← hv]; exact .setN _ _ _
            refine ⟨σn, _,
              .seq he_i (.seq
                (.iteTrue hc_l (.seq he_pi_p (.seq he_in (.iteFalse hcf_t (.skip sb))))) he_dec),
              ⟨by simp [σn, idx]; omega, by simp [σn]; omega,
                by simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                  hb_m]; exact hm1_le,
                by simpa [σn] using hb_z, by simpa [σn] using hb_pos,
                fun r hr1 hr2 ↦ ⟨idx, by simp [σn], by omega, hleft,
                  hb_gt r (by simpa [σn] using hr1) hr2⟩,
                fun r hr ↦ by
                  simp only [σn, RealRAMState.writeRegN_arrN, hb_AN, sa, s_i,
                    RealRAMState.writeRegR_arrN]
                  exact hp1_keep r hr,
                fun r hr1 hr2 ↦ by
                  simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                    RealRAMState.writeRegN_regN_self, hb_m, RealRAMState.writeRegN_arrN, hb_AN,
                    sa, s_i, RealRAMState.writeRegR_arrN] at hr2 ⊢
                  obtain ⟨j, hj1, hj2, hjb, heq, hv⟩ := hemit_s r hr1 hr2
                  exact ⟨j, by omega, hj2, hjb, heq, hv⟩,
                fun r₁ r₂ hr1 h12 hr2 ↦ by
                  simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                    RealRAMState.writeRegN_regN_self, hb_m, RealRAMState.writeRegN_arrN, hb_AN,
                    sa, s_i, RealRAMState.writeRegR_arrN] at hr2 ⊢
                  obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hr2
                  exact ⟨j₁, j₂, by omega, h2, h3, e1, e2⟩,
                fun j hj1 hj2 hjb hv ↦ by
                  simp only [σn, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                    RealRAMState.writeRegN_regN_self, hb_m, RealRAMState.writeRegN_arrN, hb_AN,
                    sa, s_i, RealRAMState.writeRegR_arrN] at hj1 ⊢
                  by_cases heq_j : j = idx
                  · subst heq_j; exact (hnvis_i hv).elim
                  · exact hemit_c j (by omega) hj2 hjb hv,
                ⟨fun r hr hne ↦ by simp [σn, show r ≠ 19 by omega, hFb.1 r hr hne],
                  hFb.2.1, hFb.2.2.1, hFb.2.2.2.1, hFb.2.2.2.2.1, hFb.2.2.2.2.2.1,
                  by simp [σn, show outCntReg ≠ 19 by omega, hFb.2.2.2.2.2.2.1],
                  by simp [σn, show outCntReg ≠ 19 by omega, hFb.2.2.2.2.2.2.2]⟩⟩,
              by simp [σn, idx]; omega, ?_⟩
            · simp only [costB_nlt, costB_rlt, costB_rle, costB_bor, costB_neq, costR, costN, σn,
              RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 19 by decide)]
              omega
        · have hc_l : evalB (.rlt (.load inR (.reg 18)) (.reg qxReg)) s_i = false := by
            simp [evalR, evalN, s_i, hb_i, hqx_s, hleft]
          let σn := s_i.writeRegN 19 idx
          have he_dec : Exec (b := false) (.setN 19 (.sub (.reg 19) (.const 1))) s_i σn 4 := by
            have hv : evalN (.sub (.reg 19) (.const 1)) s_i = idx := by simp [evalN, s_i, rem, idx]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          refine ⟨σn, _, .seq he_i (.seq (.iteFalse hc_l (.skip s_i)) he_dec),
            ⟨by simp [σn, idx]; omega, by simp [σn, s_i, hk1_le],
              by simp [σn, s_i, show outCntReg ≠ 19 by omega, show outCntReg ≠ 18 by omega, hm1_le],
              by simpa [σn, s_i] using hk_z, by simpa [σn, s_i] using hk_pos,
              fun r hr1 hr2 ↦ by
                obtain ⟨j0, hj01, hj02, hjb0, hxr0⟩ :=
                  hk_gt_prev r (by simpa [σn, s_i] using hr1) hr2
                exact ⟨j0, by simp [σn, idx]; omega, hj02, hjb0, hxr0⟩,
              fun r hr ↦ by simp only [σn, s_i, RealRAMState.writeRegN_arrN]; exact hp1_keep r hr,
              fun r hr1 hr2 ↦ by
                simp only [σn, s_i, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                  RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN] at hr2 ⊢
                obtain ⟨j, hj1, hj2, hjb, heq, hv⟩ := hemit_s r hr1 hr2
                exact ⟨j, by omega, hj2, hjb, heq, hv⟩,
              fun r₁ r₂ hr1 h12 hr2 ↦ by
                simp only [σn, s_i, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                  RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN] at hr2 ⊢
                obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hemit_ord r₁ r₂ hr1 h12 hr2
                exact ⟨j₁, j₂, by omega, h2, h3, e1, e2⟩,
              fun j hj1 hj2 hjb hv ↦ by
                simp only [σn, s_i, RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 19 by omega),
                  RealRAMState.writeRegN_regN_ne _ (show outCntReg ≠ 18 by omega),
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN] at hj1 ⊢
                by_cases heq_j : j = idx
                · subst heq_j; exact (hleft hjb).elim
                · exact hemit_c j (by omega) hj2 hjb hv,
              ⟨fun r hr hne ↦ by
                simp [σn, s_i, show r ≠ 19 by omega, show r ≠ 18 by omega, hF.1 r hr hne],
                hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
                by simp [σn, s_i, show outCntReg ≠ 19 by omega, show outCntReg ≠ 18 by omega,
                  hF.2.2.2.2.2.2.1],
                by simp [σn, s_i, show outCntReg ≠ 19 by omega, show outCntReg ≠ 18 by omega,
                  hF.2.2.2.2.2.2.2]⟩⟩,
            by simp [σn, idx]; omega, ?_⟩
          · simp only [costB_nlt, costB_rlt, costR, costN, σn, s_i,
            RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 19 by decide),
              RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 18 by decide)]
            omega)
      s7 hP2_init
  obtain ⟨_, _, hm8_ge, _, _, _, hp1_8, hemit8_s, hemit8_ord, hemit8_c, hF8⟩ := hP2_end
  have hrem8 : s8.regN 19 = 0 := by
    have : ¬ 0 < s8.regN 19 := by
      simp only [evalB_nlt, evalN] at hc_p2_f; exact of_decide_eq_false hc_p2_f
    omega
  refine ⟨s8, _,
    .seq he_p2_0 (.seq he_k2 (.seq he_p2_h (.seq he_p2_m (.seq he_p2_rem he_p2_w)))),
    hm8_ge, hp1_8,
    fun r hr1 hr2 ↦ by
      obtain ⟨j, _, hj, hjb, heq, hv⟩ := hemit8_s r hr1 hr2; exact ⟨j, hj, hjb, heq, hv⟩,
    fun r₁ r₂ hr1 h12 hr2 ↦ by
      obtain ⟨j₁, j₂, _, hlt, hj1, e1, e2⟩ := hemit8_ord r₁ r₂ hr1 h12 hr2
      exact ⟨j₁, j₂, hlt, hj1, e1, e2⟩,
    fun j hj hjb hv ↦ hemit8_c j (by omega) hj hjb hv,
    hF8.1, hF8.2.1, hF8.2.2.1, hF8.2.2.2.1, hF8.2.2.2.2.1,
    hF8.2.2.2.2.2.2.1, hF8.2.2.2.2.2.2.2, ?_⟩
  simp only [costB_nlt, costN, s7, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 17 by decide),
    RealRAMState.writeRegN_regN_ne _ (show (16 : Fin 32) ≠ 19 by decide),
    RealRAMState.writeRegR_regN] at ht_k2 ht_p2
  omega

/-- Exact Hoare specification for `horizPointVisStmt`: appends to `(arrN out1, arrN out2)`
starting at `m₀ = σ₀.regN outCntReg` exactly one entry `emitPairVal swapEmit b1 b2 i 0` for each
`i < cnt` such that horizontal terrain interval `i` at height `y` sees `q = (qx, qy)`, with zero
duplicates, in `≤ 180 * (cnt + T.m + 1) + 90` steps. -/
theorem exec_horizPointVisStmt (T : Terrain) (yReg qxReg qyReg : Fin 32)
    (inL inR : Fin 16) (cntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hyR : yReg.val < 16) (hqxR : qxReg.val < 16) (hqyR : qyReg.val < 16)
    (hcntR : cntReg.val < 16) (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC0 : outCntReg ≠ 0)
    (houtC_cnt : outCntReg ≠ cntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hq : mkPt (σ₀.regR qxReg) (σ₀.regR qyReg) ∈ T.region)
    (hvalid : ∀ i < σ₀.regN cntReg,
      σ₀.arrR inL i ≤ σ₀.arrR inR i ∧
      ∀ t ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), mkPt t (σ₀.regR yReg) ∈ T.region)
    (hsep : ∀ i, i + 1 < σ₀.regN cntReg → σ₀.arrR inR i < σ₀.arrR inL (i + 1)) :
    let cnt := σ₀.regN cntReg
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m₀ := σ₀.regN outCntReg
    let y := σ₀.regR yReg
    let q := mkPt (σ₀.regR qxReg) (σ₀.regR qyReg)
    ∃ σ' t, Exec (horizPointVisStmt yReg qxReg qyReg inL inR cntReg base1Reg base2Reg swapEmit
        out1 out2 outCntReg) σ₀ σ' t ∧
      m₀ ≤ σ'.regN outCntReg ∧
      σ'.regN outCntReg ≤ m₀ + cnt ∧
      (∀ r < m₀, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m₀ ≤ r → r < σ'.regN outCntReg →
        ∃ i < cnt, (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i 0 ∧
          ∃ u ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), T.Visible (mkPt u y) q) ∧
      (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        (σ'.arrN out1 r₁, σ'.arrN out2 r₁) ≠ (σ'.arrN out1 r₂, σ'.arrN out2 r₂)) ∧
      (∀ i < cnt, (∃ u ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), T.Visible (mkPt u y) q) →
        ∃ r, m₀ ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i 0) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (m₀ + cnt) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (m₀ + cnt) ∧
      t ≤ 180 * (cnt + T.m + 1) + 90 := by
  intro cnt b1 b2 m₀ y q
  obtain ⟨s4, t₁, he₁, hm4_ge, hp0_4, hemit4_s, hemit4_ord, hemit4_c,
    hN4, hR4, hAR4, hHR4, hAN4, hH41, hH42, ht₁⟩ :=
    exec_horizPointVisPass1Stmt T yReg qxReg qyReg inL inR cntReg base1Reg base2Reg swapEmit
      out1 out2 outCntReg hyR hqxR hqyR hcntR hb1R hb2R houtCR houtC0 houtC_cnt houtC_b1 houtC_b2
      hout12 σ₀ hT hq hvalid hsep
  have hT4 : TerrainLoaded T s4 :=
    ⟨by rw [hN4 0 (by decide) houtC0.symm]; exact hT.1,
      fun i ↦ by rw [hAR4]; exact hT.2.1 i,
      fun i ↦ by rw [hAR4]; exact hT.2.2 i⟩
  have hcnt4 : s4.regN cntReg = cnt := hN4 cntReg hcntR houtC_cnt.symm
  have hb14 : s4.regN base1Reg = b1 := hN4 base1Reg hb1R houtC_b1.symm
  have hb24 : s4.regN base2Reg = b2 := hN4 base2Reg hb2R houtC_b2.symm
  have hqx4 : s4.regR qxReg = σ₀.regR qxReg := hR4 qxReg hqxR
  have hqy4 : s4.regR qyReg = σ₀.regR qyReg := hR4 qyReg hqyR
  have hy4 : s4.regR yReg = y := hR4 yReg hyR
  obtain ⟨s8, t₂, he₂, hm8_ge, hp1_8, hemit8_s, hemit8_ord, hemit8_c,
    hN8, hR8, hAR8, hHR8, hAN8, hH81, hH82, ht₂⟩ :=
    exec_horizPointVisPass2Stmt T yReg qxReg qyReg inL inR cntReg base1Reg base2Reg swapEmit
      out1 out2 outCntReg hyR hqxR hqyR hcntR hb1R hb2R houtCR houtC0 houtC_cnt houtC_b1 houtC_b2
      hout12 s4 hT4
      (by simpa [hqx4, hqy4] using hq)
      (by simpa [hcnt4, hAR4, hy4] using hvalid)
      (by simpa [hcnt4, hAR4] using hsep)
  simp only [hcnt4, hb14, hb24, hqx4, hqy4, hy4, hAR4] at hemit8_s hemit8_ord hemit8_c ht₂
  let m₁ := s4.regN outCntReg
  have hsound_all : ∀ r, m₀ ≤ r → r < s8.regN outCntReg →
      ∃ i < cnt, (s8.arrN out1 r, s8.arrN out2 r) = emitPairVal swapEmit b1 b2 i 0 ∧
        ∃ u ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), T.Visible (mkPt u y) q := fun r hr1 hr2 ↦ by
    by_cases hr_m1 : r < m₁
    · rw [(hp1_8 r hr_m1).1, (hp1_8 r hr_m1).2]
      obtain ⟨j, hj, _, heq, hv⟩ := hemit4_s r hr1 hr_m1; exact ⟨j, hj, heq, hv⟩
    · obtain ⟨j, hj, _, heq, hv⟩ := hemit8_s r (not_lt.mp hr_m1) hr2; exact ⟨j, hj, heq, hv⟩
  have hnodup_all : ∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < s8.regN outCntReg →
      (s8.arrN out1 r₁, s8.arrN out2 r₁) ≠ (s8.arrN out1 r₂, s8.arrN out2 r₂) :=
    fun r₁ r₂ hr1 h12 hr2 heq ↦ by
    by_cases h2 : r₂ < m₁
    · have h1 : r₁ < m₁ := h12.trans h2
      rw [(hp1_8 r₁ h1).1, (hp1_8 r₁ h1).2, (hp1_8 r₂ h2).1, (hp1_8 r₂ h2).2] at heq
      obtain ⟨j₁, j₂, hlt, _, e1, e2⟩ := hemit4_ord r₁ r₂ hr1 h12 h2
      rw [e1, e2] at heq; have := (emitPairVal_inj swapEmit b1 b2 j₁ 0 j₂ 0 heq).1; omega
    · by_cases h1 : r₁ < m₁
      · rw [(hp1_8 r₁ h1).1, (hp1_8 r₁ h1).2] at heq
        obtain ⟨j₁, _, hqb1, e1, _⟩ := hemit4_s r₁ hr1 h1
        obtain ⟨j₂, _, hjb2, e2, _⟩ := hemit8_s r₂ (not_lt.mp h2) hr2
        rw [e1, e2] at heq; have := (emitPairVal_inj swapEmit b1 b2 j₁ 0 j₂ 0 heq).1
        subst this; linarith
      · obtain ⟨j₁, j₂, hlt, _, e1, e2⟩ := hemit8_ord r₁ r₂ (not_lt.mp h1) h12 hr2
        rw [e1, e2] at heq; have := (emitPairVal_inj swapEmit b1 b2 j₁ 0 j₂ 0 heq).1; omega
  have hcnt_bd : s8.regN outCntReg ≤ m₀ + cnt := by
    let k := s8.regN outCntReg - m₀
    let f : Fin k → Fin cnt := fun r ↦
      ⟨(hsound_all (m₀ + r.val) (Nat.le_add_right _ _) (by omega)).choose,
        (hsound_all (m₀ + r.val) (Nat.le_add_right _ _) (by omega)).choose_spec.1⟩
    have hinj : Function.Injective f := fun r₁ r₂ hEq ↦ by
      have h1 := (hsound_all (m₀ + r₁.val) (Nat.le_add_right _ _) (by omega)).choose_spec.2.1
      have h2 := (hsound_all (m₀ + r₂.val) (Nat.le_add_right _ _) (by omega)).choose_spec.2.1
      have hpair : (s8.arrN out1 (m₀ + r₁.val), s8.arrN out2 (m₀ + r₁.val)) =
          (s8.arrN out1 (m₀ + r₂.val), s8.arrN out2 (m₀ + r₂.val)) := by
        rw [h1, h2]; exact congrArg (fun x ↦ emitPairVal swapEmit b1 b2 x 0) (congrArg Fin.val hEq)
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact hnodup_all _ _ (Nat.le_add_right _ _) (by omega) (by omega) hpair
      · exact hnodup_all _ _ (Nat.le_add_right _ _) (by omega) (by omega) hpair.symm
    have hcard : k ≤ cnt := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    omega
  have hcomp_all : ∀ i < cnt,
      (∃ u ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i), T.Visible (mkPt u y) q) →
      ∃ r, m₀ ≤ r ∧ r < s8.regN outCntReg ∧
        (s8.arrN out1 r, s8.arrN out2 r) = emitPairVal swapEmit b1 b2 i 0 := fun i hi hv ↦ by
    by_cases hqb : σ₀.regR qxReg ≤ σ₀.arrR inR i
    · obtain ⟨r, hr1, hr2, heq⟩ := hemit4_c i hi hqb hv
      exact ⟨r, hr1, hr2.trans_le hm8_ge, by rw [(hp1_8 r hr2).1, (hp1_8 r hr2).2]; exact heq⟩
    · obtain ⟨r, hr1, hr2, heq⟩ := hemit8_c i hi (not_le.mp hqb) hv
      exact ⟨r, hm4_ge.trans hr1, hr2, heq⟩
  refine ⟨s8, t₁ + t₂, .seq he₁ he₂, hm4_ge.trans hm8_ge, hcnt_bd,
    fun r hr ↦ ⟨(hp1_8 r (hr.trans_le hm4_ge)).1.trans (hp0_4 r hr).1,
      (hp1_8 r (hr.trans_le hm4_ge)).2.trans (hp0_4 r hr).2⟩,
    hsound_all, hnodup_all, hcomp_all, fun r hr hne ↦ (hN8 r hr hne).trans (hN4 r hr hne),
    fun r hr ↦ (hR8 r hr).trans (hR4 r hr), hAR8.trans hAR4, hHR8.trans hHR4,
    fun id h1 h2 ↦ ⟨(hAN8 id h1 h2).1.trans (hAN4 id h1 h2).1,
      (hAN8 id h1 h2).2.trans (hAN4 id h1 h2).2⟩, by omega, by omega, by omega⟩

end Papers.arxiv_2206_02396
