module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityPack

/-!
# Phase 1 Verification: Extracting Finer-Cell Maximal Terrain Intervals

This module proves `exec_extractCellIntervalsStmt`, showing that Phase 1 of
`pairCellVisibilityProg` populates `CellIntervalsPacked T c₁ c₂ σ₁` in `O(m)` Real-RAM steps.

## Main results

* `Papers.arxiv_2206_02396.exec_extractCellIntervalsStmt`: exact Hoare specification for
  `extractCellIntervalsStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

private theorem exec_extract_horiz_side (T : Terrain) (yReg loReg hiReg : Fin 32)
    (bufL bufR dstL dstR dstSide : Fin 16) (sideCode : ℕ) (cntReg dstOffReg : Fin 32)
    (hyR : yReg.val < 16) (hhiR : hiReg.val < 16) (hcntR : cntReg.val < 16)
    (hoffR : dstOffReg.val < 16) (hcnt0 : cntReg ≠ 0) (hne_cd : dstOffReg ≠ cntReg)
    (hbufL0 : bufL ≠ 0) (hbufL1 : bufL ≠ 1) (hbufR0 : bufR ≠ 0) (hbufR1 : bufR ≠ 1)
    (hbufLR : bufL ≠ bufR) (hdstLR : dstL ≠ dstR) (hL_sL : dstL ≠ bufL) (hL_sR : dstL ≠ bufR)
    (hR_sL : dstR ≠ bufL) (hR_sR : dstR ≠ bufR) (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) :
    let L := horizMaxIntervals T (σ₀.regR yReg) (σ₀.regR loReg) (σ₀.regR hiReg)
    let off₀ := σ₀.regN dstOffReg
    ∃ σ' t, Exec (.seq (horizIntervalsStmt yReg loReg hiReg bufL bufR cntReg)
        (copyIntervalRangeStmt bufL bufR dstL dstR dstSide sideCode cntReg dstOffReg)) σ₀ σ' t ∧
      σ'.regN cntReg = L.length ∧ σ'.regN dstOffReg = off₀ + L.length ∧
      (∀ i (hiL : i < L.length), σ'.arrR bufL i = (L[i]'hiL).1 ∧ σ'.arrR bufR i = (L[i]'hiL).2) ∧
      (∀ k < off₀, σ'.arrR dstL k = σ₀.arrR dstL k ∧ σ'.arrR dstR k = σ₀.arrR dstR k ∧
        σ'.arrN dstSide k = σ₀.arrN dstSide k) ∧
      (∀ i < L.length, σ'.arrR dstL (off₀ + i) = σ'.arrR bufL i ∧
        σ'.arrR dstR (off₀ + i) = σ'.arrR bufR i ∧ σ'.arrN dstSide (off₀ + i) = sideCode) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ cntReg → r ≠ dstOffReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ bufL → id ≠ bufR → id ≠ dstL → id ≠ dstR →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ dstSide → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR bufL ≤ max (σ₀.highR bufL) L.length ∧
      σ'.highR bufR ≤ max (σ₀.highR bufR) L.length ∧
      σ'.highR dstL ≤ max (σ₀.highR dstL) (off₀ + L.length) ∧
      σ'.highR dstR ≤ max (σ₀.highR dstR) (off₀ + L.length) ∧
      σ'.highN dstSide ≤ max (σ₀.highN dstSide) (off₀ + L.length) ∧
      t ≤ 165 * T.m + 32 * L.length + 80 := by
  intro L off₀
  obtain ⟨s1, t1, he1, hcnt1, hbuf1, hN1, hR1, hAR1, hAN1, hHN1, hHbL, hHbR, ht1⟩ :=
    exec_horizIntervalsStmt T yReg loReg hiReg bufL bufR cntReg hyR hhiR hcntR hcnt0
      hbufL0 hbufL1 hbufR0 hbufR1 hbufLR σ₀ hT
  have hoff1 : s1.regN dstOffReg = off₀ := hN1 dstOffReg hoffR hne_cd
  obtain ⟨s2, t2, he2, hoff2, hkeep2, hcopy2, hN2, hR2, hAR2, hAN2, hHdL, hHdR, hHdS, ht2⟩ :=
    exec_copyIntervalRangeStmt bufL bufR dstL dstR dstSide sideCode cntReg dstOffReg
      hcntR hoffR hne_cd hdstLR hL_sL hL_sR hR_sL hR_sR s1
  rw [hoff1] at hoff2 hkeep2 hcopy2 hHdL hHdR hHdS
  rw [hcnt1] at hoff2 hcopy2 hHdL hHdR hHdS ht2
  have hbL2 : s2.arrR bufL = s1.arrR bufL := (hAR2 bufL hL_sL.symm hR_sL.symm).1
  have hbR2 : s2.arrR bufR = s1.arrR bufR := (hAR2 bufR hL_sR.symm hR_sR.symm).1
  have hdL1 := hAR1 dstL hL_sL hL_sR; have hdR1 := hAR1 dstR hR_sL hR_sR
  refine ⟨s2, t1 + t2, .seq he1 he2, (hN2 cntReg hcntR hne_cd.symm).trans hcnt1, hoff2,
    fun i hi ↦ by rw [hbL2, hbR2]; exact hbuf1 i hi,
    fun k hk ↦ ⟨(hkeep2 k hk).1.trans (congrFun hdL1.1 k),
      (hkeep2 k hk).2.1.trans (congrFun hdR1.1 k),
        (hkeep2 k hk).2.2.trans (congrFun (congrFun hAN1 dstSide) k)⟩,
    fun i hi ↦ ⟨(hcopy2 i hi).1.trans (congrFun hbL2.symm i),
      (hcopy2 i hi).2.1.trans (congrFun hbR2.symm i), (hcopy2 i hi).2.2⟩,
    fun r hr h1 h2 ↦ (hN2 r hr h2).trans (hN1 r hr h1),
    fun r hr ↦ (hR2 r hr).trans (hR1 r hr),
    fun id h1 h2 h3 h4 ↦ ⟨(hAR2 id h3 h4).1.trans (hAR1 id h1 h2).1,
      (hAR2 id h3 h4).2.trans (hAR1 id h1 h2).2⟩,
    fun id h1 ↦ ⟨(hAN2 id h1).1.trans (congrFun hAN1 id),
      (hAN2 id h1).2.trans (congrFun hHN1 id)⟩,
    (hAR2 bufL hL_sL.symm hR_sL.symm).2.trans_le hHbL,
    (hAR2 bufR hL_sR.symm hR_sR.symm).2.trans_le hHbR,
    hdL1.2 ▸ hHdL, hdR1.2 ▸ hHdR, congrFun hHN1 dstSide ▸ hHdS, by dsimp only [L] at ht2 ⊢; omega⟩

private theorem exec_extract_vert_side (T : Terrain) (xReg loReg hiReg vLoReg : Fin 32)
    (dstL dstR dstSide : Fin 16) (sideCode : ℕ) (flagReg dstOffReg : Fin 32)
    (hxR : xReg.val < 16) (hloR : loReg.val < 16) (hhiR : hiReg.val < 16)
    (hvLoR : vLoReg.val < 16) (hfR : flagReg.val < 16) (hoffR : dstOffReg.val < 16)
    (hf0 : flagReg ≠ 0) (hne_fd : dstOffReg ≠ flagReg)
    (hdstLR : dstL ≠ dstR) (hL14 : dstL ≠ 14) (hL15 : dstL ≠ 15)
    (hR14 : dstR ≠ 14) (hR15 : dstR ≠ 15) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hlo_le : σ₀.regR loReg ≤ σ₀.regR hiReg) :
    let s : CellSide := ⟨false, σ₀.regR xReg, σ₀.regR loReg, σ₀.regR hiReg, hlo_le⟩
    let off₀ := σ₀.regN dstOffReg
    ∃ σ' t, Exec (.seq (vertIntervalStmt xReg loReg hiReg 14 15 flagReg)
        (.seq (.setR vLoReg (.load 14 (.const 0)))
          (copyIntervalRangeStmt 14 15 dstL dstR dstSide sideCode flagReg dstOffReg))) σ₀ σ' t ∧
      σ'.regN flagReg ≤ 1 ∧ σ'.regN dstOffReg = off₀ + σ'.regN flagReg ∧
      (σ'.regN flagReg = 1 →
        IsMaximalTerrainInterval T s (σ'.regR vLoReg) (σ'.arrR dstR off₀) ∧
        σ'.arrR dstL off₀ = σ'.regR vLoReg ∧ σ'.arrN dstSide off₀ = sideCode) ∧
      (∀ a b, IsMaximalTerrainInterval T s a b →
        σ'.regN flagReg = 1 ∧ σ'.regR vLoReg = a ∧ σ'.arrR dstR off₀ = b) ∧
      (∀ k < off₀, σ'.arrR dstL k = σ₀.arrR dstL k ∧ σ'.arrR dstR k = σ₀.arrR dstR k ∧
        σ'.arrN dstSide k = σ₀.arrN dstSide k) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ flagReg → r ≠ dstOffReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ vLoReg → σ'.regR r = σ₀.regR r) ∧
      (∀ id : Fin 16, id ≠ 14 → id ≠ 15 → id ≠ dstL → id ≠ dstR →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ dstSide → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR 14 ≤ max (σ₀.highR 14) 1 ∧ σ'.highR 15 ≤ max (σ₀.highR 15) 1 ∧
      σ'.highR dstL ≤ max (σ₀.highR dstL) (off₀ + 1) ∧
      σ'.highR dstR ≤ max (σ₀.highR dstR) (off₀ + 1) ∧
      σ'.highN dstSide ≤ max (σ₀.highN dstSide) (off₀ + 1) ∧
      t ≤ 60 * T.m + 110 := by
  intro s off₀
  obtain ⟨s1, t1, he1, hf1, hv1, hv1_c, hN1, hR1, hAR1, hAN1, hHN1, hH14, hH15, ht1⟩ :=
    exec_vertIntervalStmt T xReg loReg hiReg 14 15 flagReg hxR hloR hhiR hfR hf0 (by decide)
      σ₀ hT hlo_le
  let s2 := s1.writeRegR vLoReg (s1.arrR 14 0)
  have he2 : Exec (b := false) (.setR vLoReg (.load 14 (.const 0))) s1 s2 3 := .setR _ _ _
  have hoff2 : s2.regN dstOffReg = off₀ := hN1 dstOffReg hoffR hne_fd
  have hfl2 : s2.regN flagReg = s1.regN flagReg := rfl
  obtain ⟨s3, t3, he3, hoff3, hkeep3, hcopy3, hN3, hR3, hAR3, hAN3, hHdL, hHdR, hHdS, ht3⟩ :=
    exec_copyIntervalRangeStmt 14 15 dstL dstR dstSide sideCode flagReg dstOffReg
      hfR hoffR hne_fd hdstLR hL14 hL15 hR14 hR15 s2
  rw [hoff2] at hoff3 hkeep3 hcopy3 hHdL hHdR hHdS
  rw [hfl2] at hoff3 hcopy3 ht3
  have hfl3 : s3.regN flagReg = s1.regN flagReg := (hN3 flagReg hfR hne_fd.symm).trans hfl2
  have hvLo3 : s3.regR vLoReg = s1.arrR 14 0 := (hR3 vLoReg hvLoR).trans (by simp [s2])
  have hdL1 := hAR1 dstL hL14 hL15; have hdR1 := hAR1 dstR hR14 hR15
  refine ⟨s3, t1 + (3 + t3), .seq he1 (.seq he2 he3), hfl3 ▸ hf1, hfl3 ▸ hoff3,
    fun h1 ↦ ?_, fun a b hM ↦ ?_,
    fun k hk ↦ ⟨(hkeep3 k hk).1.trans (congrFun hdL1.1 k),
      (hkeep3 k hk).2.1.trans (congrFun hdR1.1 k),
      (hkeep3 k hk).2.2.trans (congrFun (congrFun hAN1 dstSide) k)⟩,
    fun r hr h1 h2 ↦ (hN3 r hr h2).trans (hN1 r hr h1),
    fun r hr h1 ↦ (hR3 r hr).trans ((RealRAMState.writeRegR_regR_ne s1 h1 _).trans (hR1 r hr)),
    fun id h1 h2 h3 h4 ↦ ⟨(hAR3 id h3 h4).1.trans (hAR1 id h1 h2).1,
      (hAR3 id h3 h4).2.trans (hAR1 id h1 h2).2⟩,
    fun id h1 ↦ ⟨(hAN3 id h1).1.trans (congrFun hAN1 id),
      (hAN3 id h1).2.trans (congrFun hHN1 id)⟩,
    (hAR3 14 hL14.symm hR14.symm).2.trans_le (hH14.trans (max_le_max_left _ hf1)),
    (hAR3 15 hL15.symm hR15.symm).2.trans_le (hH15.trans (max_le_max_left _ hf1)),
    hdL1.2 ▸ hHdL.trans (max_le_max_left _ (by omega)),
    hdR1.2 ▸ hHdR.trans (max_le_max_left _ (by omega)),
    congrFun hHN1 dstSide ▸ hHdS.trans (max_le_max_left _ (by omega)), by omega⟩
  · have hpos : 0 < s1.regN flagReg := by omega
    obtain ⟨hc1, hc2, hc3⟩ := hcopy3 0 hpos
    rw [Nat.add_zero] at hc1 hc2 hc3
    exact ⟨by rw [hvLo3, hc2]; exact hv1 0 hpos, hc1.trans hvLo3.symm, hc3⟩
  · obtain ⟨h1, ha, hb⟩ := hv1_c a b hM
    obtain ⟨_, hc2, _⟩ := hcopy3 0 (by omega)
    rw [Nat.add_zero] at hc2
    exact ⟨hfl3.trans h1, hvLo3.trans ha, hc2.trans hb⟩

private theorem fin16_elim {P : Fin 16 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ id : Fin 16, P id := fun id ↦ by
  fin_cases id <;> assumption

private theorem extract_time_bound {m l1 l2 l3 l4 ta1 ta2 ta3 ta4 tb1 tb2 tb3 tb4 : ℕ}
    (hl1 : l1 ≤ m) (hl2 : l2 ≤ m) (hl3 : l3 ≤ m) (hl4 : l4 ≤ m)
    (h1 : ta1 ≤ 165 * m + 32 * l1 + 80) (h2 : ta2 ≤ 165 * m + 32 * l2 + 80)
    (h3 : ta3 ≤ 60 * m + 110) (h4 : ta4 ≤ 60 * m + 110)
    (h5 : tb1 ≤ 165 * m + 32 * l3 + 80) (h6 : tb2 ≤ 165 * m + 32 * l4 + 80)
    (h7 : tb3 ≤ 60 * m + 110) (h8 : tb4 ≤ 60 * m + 110) :
    4 + (4 + (4 + (4 + (3 + (3 + (2 + (2 + (2 +
      (ta1 + (ta2 + (ta3 + (ta4 + (tb1 + (tb2 + (tb3 + tb4))))))))))))))) ≤ 1100 * m + 800 := by
  omega

theorem exec_extractCellIntervalsStmt (T : Terrain) (c₁ c₂ : FinerCell) :
    ∃ σ₁ t, Exec extractCellIntervalsStmt (RealRAMState.ofTerrainTwoCells T c₁ c₂) σ₁ t ∧
      CellIntervalsPacked T c₁ c₂ σ₁ ∧
      σ₁.regN 3 = 0 ∧ σ₁.highN 2 = 0 ∧ σ₁.highN 3 = 0 ∧
      t ≤ 1100 * T.m + 800 := by
  let s0 := RealRAMState.ofTerrainTwoCells T c₁ c₂
  let s1 := s0.writeRegR 6 (c₁.x0 + c₁.side)
  let s2 := s1.writeRegR 7 (c₁.y0 + c₁.side)
  let s3 := s2.writeRegR 8 (c₂.x0 + c₂.side)
  let s4 := s3.writeRegR 9 (c₂.y0 + c₂.side)
  let s5 := s4.writeRegR 14 T.leftX
  let s6 := s5.writeRegR 15 T.rightX
  let s7 := s6.writeRegN 1 0
  let s8 := s7.writeRegN 2 0
  let s9 := s8.writeRegN 3 0
  have he1 : Exec (b := false) (.setR 6 (.add (.reg 0) (.reg 2))) s0 s1 4 := .setR _ _ _
  have he2 : Exec (b := false) (.setR 7 (.add (.reg 1) (.reg 2))) s1 s2 4 := by
    have : evalR (.add (.reg 1) (.reg 2)) s1 = c₁.y0 + c₁.side := by
      simp [evalR, s1, s0]
    dsimp only [s2]; rw [← this]; exact .setR _ _ _
  have he3 : Exec (b := false) (.setR 8 (.add (.reg 3) (.reg 5))) s2 s3 4 := by
    have : evalR (.add (.reg 3) (.reg 5)) s2 = c₂.x0 + c₂.side := by
      simp [evalR, s2, s1, s0]
    dsimp only [s3]; rw [← this]; exact .setR _ _ _
  have he4 : Exec (b := false) (.setR 9 (.add (.reg 4) (.reg 5))) s3 s4 4 := by
    have : evalR (.add (.reg 4) (.reg 5)) s3 = c₂.y0 + c₂.side := by
      simp [evalR, s3, s2, s1, s0]
    dsimp only [s4]; rw [← this]; exact .setR _ _ _
  have he5 : Exec (b := false) (.setR 14 (.load 0 (.const 0))) s4 s5 3 := by
    have : evalR (.load 0 (.const 0)) s4 = T.leftX := by
      simp [evalR, evalN, s4, s3, s2, s1, s0, Terrain.leftX_eq_xs_zero]
    dsimp only [s5]; rw [← this]; exact .setR _ _ _
  have he6 : Exec (b := false) (.setR 15 (.load 0 (.reg 0))) s5 s6 3 := by
    have : evalR (.load 0 (.reg 0)) s5 = T.rightX := by
      simp [evalR, evalN, s5, s4, s3, s2, s1, s0, Terrain.rightX_eq_xs_last,
        Fin.last]
    dsimp only [s6]; rw [← this]; exact .setR _ _ _
  have he7 : Exec (b := false) (.setN 1 (.const 0)) s6 s7 2 := .setN _ _ _
  have he8 : Exec (b := false) (.setN 2 (.const 0)) s7 s8 2 := .setN _ _ _
  have he9 : Exec (b := false) (.setN 3 (.const 0)) s8 s9 2 := .setN _ _ _
  have hT9 : TerrainLoaded T s9 := by
    refine ⟨by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0],
      fun i ↦ (terrainLoaded_ofTerrainTwoCells T c₁ c₂).2.1 i,
      fun i ↦ (terrainLoaded_ofTerrainTwoCells T c₁ c₂).2.2 i⟩
  have hL10_len : (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length ≤ T.m :=
    (horizMaxIntervals_spec T (c₁.sideAt 0) rfl).1
  have hL11_len : (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length ≤ T.m :=
    (horizMaxIntervals_spec T (c₁.sideAt 1) rfl).1
  have hL20_len : (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length ≤ T.m :=
    (horizMaxIntervals_spec T (c₂.sideAt 0) rfl).1
  have hL21_len : (horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side)).length ≤ T.m :=
    (horizMaxIntervals_spec T (c₂.sideAt 1) rfl).1
  -- Extract `c₁` side 0:
  obtain ⟨a1, ta1, hea1, ha1_4, ha1_1, ha1_b, _, ha1_cp, ha1_N, ha1_R, ha1_AR, ha1_AN,
    ha1_H6, ha1_H7, ha1_H2, ha1_H3, ha1_HN0, hta1⟩ :=
    exec_extract_horiz_side T 1 0 6 6 7 2 3 0 0 4 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s9 hT9
  have h9_R : s9.regR 0 = c₁.x0 ∧ s9.regR 1 = c₁.y0 ∧ s9.regR 2 = c₁.side ∧ s9.regR 3 = c₂.x0 ∧
      s9.regR 4 = c₂.y0 ∧ s9.regR 5 = c₂.side ∧ s9.regR 6 = c₁.x0 + c₁.side ∧
      s9.regR 7 = c₁.y0 + c₁.side ∧ s9.regR 8 = c₂.x0 + c₂.side ∧ s9.regR 9 = c₂.y0 + c₂.side ∧
      s9.regR 14 = T.leftX ∧ s9.regR 15 = T.rightX := by
    simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  simp only [h9_R.1, h9_R.2.1, h9_R.2.2.2.2.2.2.1,
    show s9.regN 1 = 0 by simp [s9, s8, s7], Nat.zero_add]
    at ha1_4 ha1_1 ha1_b ha1_cp ha1_H6 ha1_H7 ha1_H2 ha1_H3 ha1_HN0 hta1
  have hTa1 : TerrainLoaded T a1 :=
    ⟨(ha1_N 0 (by decide) (by decide) (by decide)).trans hT9.1,
      fun i ↦ by rw [(ha1_AR 0 (by decide) (by decide) (by decide) (by decide)).1]; exact hT9.2.1 i,
      fun i ↦ by rw [(ha1_AR 1 (by decide) (by decide) (by decide) (by decide)).1]; exact hT9.2.2 i⟩
  -- Extract `c₁` side 1:
  obtain ⟨a2, ta2, hea2, ha2_5, ha2_1, ha2_b, ha2_kp, ha2_cp, ha2_N, ha2_R, ha2_AR, ha2_AN,
    ha2_H8, ha2_H9, ha2_H2, ha2_H3, ha2_HN0, hta2⟩ :=
    exec_extract_horiz_side T 7 0 6 8 9 2 3 0 1 5 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) a1 hTa1
  simp only [ha1_R 7 (by decide), ha1_R 0 (by decide), ha1_R 6 (by decide),
    h9_R.2.2.2.2.2.2.2.1, h9_R.1, h9_R.2.2.2.2.2.2.1, ha1_1]
    at ha2_5 ha2_1 ha2_b ha2_kp ha2_cp ha2_H8 ha2_H9 ha2_H2 ha2_H3 ha2_HN0 hta2
  have hTa2 : TerrainLoaded T a2 :=
    ⟨(ha2_N 0 (by decide) (by decide) (by decide)).trans hTa1.1,
      fun i ↦ by
        rw [(ha2_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa1.2.1 i,
      fun i ↦ by
        rw [(ha2_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa1.2.2 i⟩
  -- Extract `c₁` side 2 (left vertical):
  obtain ⟨a3, ta3, hea3, ha3_8, ha3_1, ha3_v, ha3_vc, ha3_kp, ha3_N, ha3_R, ha3_AR, ha3_AN,
    ha3_H14, ha3_H15, ha3_H2, ha3_H3, ha3_HN0, hta3⟩ :=
    exec_extract_vert_side T 0 1 7 10 2 3 0 2 8 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) a2 hTa2
      (by rw [ha2_R 1 (by decide), ha1_R 1 (by decide), ha2_R 7 (by decide), ha1_R 7 (by decide),
          h9_R.2.1, h9_R.2.2.2.2.2.2.2.1]; linarith [c₁.hside])
  have hTa3 : TerrainLoaded T a3 :=
    ⟨(ha3_N 0 (by decide) (by decide) (by decide)).trans hTa2.1,
      fun i ↦ by
        rw [(ha3_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa2.2.1 i,
      fun i ↦ by
        rw [(ha3_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa2.2.2 i⟩
  -- Extract `c₁` side 3 (right vertical):
  obtain ⟨a4, ta4, hea4, ha4_9, ha4_1, ha4_v, ha4_vc, ha4_kp, ha4_N, ha4_R, ha4_AR, ha4_AN,
    ha4_H14, ha4_H15, ha4_H2, ha4_H3, ha4_HN0, hta4⟩ :=
    exec_extract_vert_side T 6 1 7 11 2 3 0 3 9 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) a3 hTa3
      (by rw [ha3_R 1 (by decide) (by decide), ha2_R 1 (by decide), ha1_R 1 (by decide),
          ha3_R 7 (by decide) (by decide), ha2_R 7 (by decide), ha1_R 7 (by decide),
          h9_R.2.1, h9_R.2.2.2.2.2.2.2.1]; linarith [c₁.hside])
  have hTa4 : TerrainLoaded T a4 :=
    ⟨(ha4_N 0 (by decide) (by decide) (by decide)).trans hTa3.1,
      fun i ↦ by
        rw [(ha4_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa3.2.1 i,
      fun i ↦ by
        rw [(ha4_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa3.2.2 i⟩
  -- Extract `c₂` side 0:
  obtain ⟨b1, tb1, heb1, hb1_6, hb1_2, hb1_b, _, hb1_cp, hb1_N, hb1_R, hb1_AR, hb1_AN,
    hb1_H10, hb1_H11, hb1_H4, hb1_H5, hb1_HN1, htb1⟩ :=
    exec_extract_horiz_side T 4 3 8 10 11 4 5 1 0 6 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a4 hTa4
  have ha4_R_base : ∀ r : Fin 32, r.val < 16 → r ≠ 10 → r ≠ 11 → a4.regR r = s9.regR r :=
    fun r hr h10 h11 ↦ (ha4_R r hr h11).trans ((ha3_R r hr h10).trans
      ((ha2_R r hr).trans (ha1_R r hr)))
  have ha4_N2 : a4.regN 2 = 0 := by
    rw [ha4_N 2 (by decide) (by decide) (by decide), ha3_N 2 (by decide) (by decide) (by decide),
      ha2_N 2 (by decide) (by decide) (by decide), ha1_N 2 (by decide) (by decide) (by decide)]
    simp [s9, s8]
  simp only [ha4_R_base 4 (by decide) (by decide) (by decide),
    ha4_R_base 3 (by decide) (by decide) (by decide),
    ha4_R_base 8 (by decide) (by decide) (by decide),
    h9_R.2.2.2.1, h9_R.2.2.2.2.1, h9_R.2.2.2.2.2.2.2.2.1, ha4_N2, Nat.zero_add]
    at hb1_6 hb1_2 hb1_b hb1_cp hb1_H10 hb1_H11 hb1_H4 hb1_H5 hb1_HN1 htb1
  have hTb1 : TerrainLoaded T b1 :=
    ⟨(hb1_N 0 (by decide) (by decide) (by decide)).trans hTa4.1,
      fun i ↦ by
        rw [(hb1_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa4.2.1 i,
      fun i ↦ by
        rw [(hb1_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTa4.2.2 i⟩
  -- Extract `c₂` side 1:
  obtain ⟨b2, tb2, heb2, hb2_7, hb2_2, hb2_b, hb2_kp, hb2_cp, hb2_N, hb2_R, hb2_AR, hb2_AN,
    hb2_H12, hb2_H13, hb2_H4, hb2_H5, hb2_HN1, htb2⟩ :=
    exec_extract_horiz_side T 9 3 8 12 13 4 5 1 1 7 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b1 hTb1
  simp only [hb1_R 9 (by decide), hb1_R 3 (by decide), hb1_R 8 (by decide),
    ha4_R_base 9 (by decide) (by decide) (by decide),
    ha4_R_base 3 (by decide) (by decide) (by decide),
    ha4_R_base 8 (by decide) (by decide) (by decide),
    h9_R.2.2.2.1, h9_R.2.2.2.2.2.2.2.2.1, h9_R.2.2.2.2.2.2.2.2.2.1, hb1_2]
    at hb2_7 hb2_2 hb2_b hb2_kp hb2_cp hb2_H12 hb2_H13 hb2_H4 hb2_H5 hb2_HN1 htb2
  have hTb2 : TerrainLoaded T b2 :=
    ⟨(hb2_N 0 (by decide) (by decide) (by decide)).trans hTb1.1,
      fun i ↦ by
        rw [(hb2_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb1.2.1 i,
      fun i ↦ by
        rw [(hb2_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb1.2.2 i⟩
  -- Extract `c₂` side 2 (left vertical):
  obtain ⟨b3, tb3, heb3, hb3_10, hb3_2, hb3_v, hb3_vc, hb3_kp, hb3_N, hb3_R, hb3_AR, hb3_AN,
    hb3_H14, hb3_H15, hb3_H4, hb3_H5, hb3_HN1, htb3⟩ :=
    exec_extract_vert_side T 3 4 9 12 4 5 1 2 10 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) b2 hTb2
      (by rw [hb2_R 4 (by decide), hb1_R 4 (by decide),
        ha4_R_base 4 (by decide) (by decide) (by decide),
          hb2_R 9 (by decide), hb1_R 9 (by decide),
            ha4_R_base 9 (by decide) (by decide) (by decide),
          h9_R.2.2.2.2.1, h9_R.2.2.2.2.2.2.2.2.2.1]; linarith [c₂.hside])
  have hTb3 : TerrainLoaded T b3 :=
    ⟨(hb3_N 0 (by decide) (by decide) (by decide)).trans hTb2.1,
      fun i ↦ by
        rw [(hb3_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb2.2.1 i,
      fun i ↦ by
        rw [(hb3_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb2.2.2 i⟩
  -- Extract `c₂` side 3 (right vertical):
  obtain ⟨b4, tb4, heb4, hb4_11, hb4_2, hb4_v, hb4_vc, hb4_kp, hb4_N, hb4_R, hb4_AR, hb4_AN,
    hb4_H14, hb4_H15, hb4_H4, hb4_H5, hb4_HN1, htb4⟩ :=
    exec_extract_vert_side T 8 4 9 13 4 5 1 3 11 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) b3 hTb3
      (by rw [hb3_R 4 (by decide) (by decide), hb2_R 4 (by decide), hb1_R 4 (by decide),
          ha4_R_base 4 (by decide) (by decide) (by decide),
          hb3_R 9 (by decide) (by decide), hb2_R 9 (by decide), hb1_R 9 (by decide),
          ha4_R_base 9 (by decide) (by decide) (by decide),
          h9_R.2.2.2.2.1, h9_R.2.2.2.2.2.2.2.2.2.1]; linarith [c₂.hside])
  have hTb4 : TerrainLoaded T b4 :=
    ⟨(hb4_N 0 (by decide) (by decide) (by decide)).trans hTb3.1,
      fun i ↦ by
        rw [(hb4_AR 0 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb3.2.1 i,
      fun i ↦ by
        rw [(hb4_AR 1 (by decide) (by decide) (by decide) (by decide)).1]
        exact hTb3.2.2 i⟩
  -- Chain register/array equalities back to each producer:
  have hb4_R_a4 : ∀ r : Fin 32, r.val < 16 → r ≠ 12 → r ≠ 13 → b4.regR r = a4.regR r :=
    fun r hr h12 h13 ↦ (hb4_R r hr h13).trans ((hb3_R r hr h12).trans
      ((hb2_R r hr).trans (hb1_R r hr)))
  have hb4_N_a4 : ∀ r : Fin 32, r.val < 16 → r ≠ 2 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 11 →
      b4.regN r = a4.regN r := fun r hr h2 h6 h7 h10 h11 ↦
    (hb4_N r hr h11 h2).trans ((hb3_N r hr h10 h2).trans
      ((hb2_N r hr h7 h2).trans (hb1_N r hr h6 h2)))
  have hb4_AR_a4 : ∀ id : Fin 16, id ≠ 4 → id ≠ 5 → id ≠ 10 → id ≠ 11 → id ≠ 12 → id ≠ 13 →
      id ≠ 14 → id ≠ 15 → b4.arrR id = a4.arrR id ∧ b4.highR id = a4.highR id :=
    fun id h4 h5 h10 h11 h12 h13 h14 h15 ↦
      ⟨(hb4_AR id h14 h15 h4 h5).1.trans ((hb3_AR id h14 h15 h4 h5).1.trans
        ((hb2_AR id h12 h13 h4 h5).1.trans (hb1_AR id h10 h11 h4 h5).1)),
       (hb4_AR id h14 h15 h4 h5).2.trans ((hb3_AR id h14 h15 h4 h5).2.trans
        ((hb2_AR id h12 h13 h4 h5).2.trans (hb1_AR id h10 h11 h4 h5).2))⟩
  have hb4_AN0 : b4.arrN 0 = a4.arrN 0 ∧ b4.highN 0 = a4.highN 0 :=
    ⟨(hb4_AN 0 (by decide)).1.trans ((hb3_AN 0 (by decide)).1.trans
      ((hb2_AN 0 (by decide)).1.trans (hb1_AN 0 (by decide)).1)),
     (hb4_AN 0 (by decide)).2.trans ((hb3_AN 0 (by decide)).2.trans
      ((hb2_AN 0 (by decide)).2.trans (hb1_AN 0 (by decide)).2))⟩
  have hN4 : b4.regN 4 = (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length :=
    (hb4_N_a4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((ha4_N 4 (by decide) (by decide) (by decide)).trans
        ((ha3_N 4 (by decide) (by decide) (by decide)).trans
          ((ha2_N 4 (by decide) (by decide) (by decide)).trans ha1_4)))
  have hN5 : b4.regN 5 = (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0 (c₁.x0 + c₁.side)).length :=
    (hb4_N_a4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((ha4_N 5 (by decide) (by decide) (by decide)).trans
        ((ha3_N 5 (by decide) (by decide) (by decide)).trans ha2_5))
  have hN8 : b4.regN 8 = a3.regN 8 :=
    (hb4_N_a4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha4_N 8 (by decide) (by decide) (by decide))
  have hN9 : b4.regN 9 = a4.regN 9 :=
    hb4_N_a4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hN1 : b4.regN 1 = b4.regN 4 + b4.regN 5 + b4.regN 8 + b4.regN 9 := by
    rw [hb4_N_a4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha4_1, ha3_1, ha2_1, hN4, hN5, hN8, hN9]
  have hN6 : b4.regN 6 = (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length :=
    (hb4_N 6 (by decide) (by decide) (by decide)).trans
      ((hb3_N 6 (by decide) (by decide) (by decide)).trans
        ((hb2_N 6 (by decide) (by decide) (by decide)).trans hb1_6))
  have hN7 : b4.regN 7 = (horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0 (c₂.x0 + c₂.side)).length :=
    (hb4_N 7 (by decide) (by decide) (by decide)).trans
      ((hb3_N 7 (by decide) (by decide) (by decide)).trans hb2_7)
  have hN10 : b4.regN 10 = b3.regN 10 := hb4_N 10 (by decide) (by decide) (by decide)
  have hN2 : b4.regN 2 = b4.regN 6 + b4.regN 7 + b4.regN 10 + b4.regN 11 := by
    rw [hb4_2, hb3_2, hb2_2, hN6, hN7, hN10]
  have hN3 : b4.regN 3 = 0 := by
    rw [hb4_N_a4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha4_N 3 (by decide) (by decide) (by decide), ha3_N 3 (by decide) (by decide) (by decide),
      ha2_N 3 (by decide) (by decide) (by decide), ha1_N 3 (by decide) (by decide) (by decide)]
    simp [s9]
  have hAR6 : b4.arrR 6 = a1.arrR 6 ∧ b4.highR 6 = a1.highR 6 :=
    ⟨(hb4_AR_a4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1.trans
      ((ha4_AR 6 (by decide) (by decide) (by decide) (by decide)).1.trans
        ((ha3_AR 6 (by decide) (by decide) (by decide) (by decide)).1.trans
          (ha2_AR 6 (by decide) (by decide) (by decide) (by decide)).1)),
     (hb4_AR_a4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide)).2.trans
      ((ha4_AR 6 (by decide) (by decide) (by decide) (by decide)).2.trans
        ((ha3_AR 6 (by decide) (by decide) (by decide) (by decide)).2.trans
          (ha2_AR 6 (by decide) (by decide) (by decide) (by decide)).2))⟩
  have hAR7 : b4.arrR 7 = a1.arrR 7 ∧ b4.highR 7 = a1.highR 7 :=
    ⟨(hb4_AR_a4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1.trans
      ((ha4_AR 7 (by decide) (by decide) (by decide) (by decide)).1.trans
        ((ha3_AR 7 (by decide) (by decide) (by decide) (by decide)).1.trans
          (ha2_AR 7 (by decide) (by decide) (by decide) (by decide)).1)),
     (hb4_AR_a4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide)).2.trans
      ((ha4_AR 7 (by decide) (by decide) (by decide) (by decide)).2.trans
        ((ha3_AR 7 (by decide) (by decide) (by decide) (by decide)).2.trans
          (ha2_AR 7 (by decide) (by decide) (by decide) (by decide)).2))⟩
  have hAR8 : b4.arrR 8 = a2.arrR 8 ∧ b4.highR 8 = a2.highR 8 :=
    ⟨(hb4_AR_a4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1.trans
      ((ha4_AR 8 (by decide) (by decide) (by decide) (by decide)).1.trans
        (ha3_AR 8 (by decide) (by decide) (by decide) (by decide)).1),
     (hb4_AR_a4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide)).2.trans
      ((ha4_AR 8 (by decide) (by decide) (by decide) (by decide)).2.trans
        (ha3_AR 8 (by decide) (by decide) (by decide) (by decide)).2)⟩
  have hAR9 : b4.arrR 9 = a2.arrR 9 ∧ b4.highR 9 = a2.highR 9 :=
    ⟨(hb4_AR_a4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1.trans
      ((ha4_AR 9 (by decide) (by decide) (by decide) (by decide)).1.trans
        (ha3_AR 9 (by decide) (by decide) (by decide) (by decide)).1),
     (hb4_AR_a4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide)).2.trans
      ((ha4_AR 9 (by decide) (by decide) (by decide) (by decide)).2.trans
        (ha3_AR 9 (by decide) (by decide) (by decide) (by decide)).2)⟩
  have hAR10 : b4.arrR 10 = b1.arrR 10 ∧ b4.highR 10 = b1.highR 10 :=
    ⟨(hb4_AR 10 (by decide) (by decide) (by decide) (by decide)).1.trans
      ((hb3_AR 10 (by decide) (by decide) (by decide) (by decide)).1.trans
        (hb2_AR 10 (by decide) (by decide) (by decide) (by decide)).1),
     (hb4_AR 10 (by decide) (by decide) (by decide) (by decide)).2.trans
      ((hb3_AR 10 (by decide) (by decide) (by decide) (by decide)).2.trans
        (hb2_AR 10 (by decide) (by decide) (by decide) (by decide)).2)⟩
  have hAR11 : b4.arrR 11 = b1.arrR 11 ∧ b4.highR 11 = b1.highR 11 :=
    ⟨(hb4_AR 11 (by decide) (by decide) (by decide) (by decide)).1.trans
      ((hb3_AR 11 (by decide) (by decide) (by decide) (by decide)).1.trans
        (hb2_AR 11 (by decide) (by decide) (by decide) (by decide)).1),
     (hb4_AR 11 (by decide) (by decide) (by decide) (by decide)).2.trans
      ((hb3_AR 11 (by decide) (by decide) (by decide) (by decide)).2.trans
        (hb2_AR 11 (by decide) (by decide) (by decide) (by decide)).2)⟩
  have hAR12 : b4.arrR 12 = b2.arrR 12 ∧ b4.highR 12 = b2.highR 12 :=
    ⟨(hb4_AR 12 (by decide) (by decide) (by decide) (by decide)).1.trans
      (hb3_AR 12 (by decide) (by decide) (by decide) (by decide)).1,
     (hb4_AR 12 (by decide) (by decide) (by decide) (by decide)).2.trans
      (hb3_AR 12 (by decide) (by decide) (by decide) (by decide)).2⟩
  have hAR13 : b4.arrR 13 = b2.arrR 13 ∧ b4.highR 13 = b2.highR 13 :=
    ⟨(hb4_AR 13 (by decide) (by decide) (by decide) (by decide)).1.trans
      (hb3_AR 13 (by decide) (by decide) (by decide) (by decide)).1,
     (hb4_AR 13 (by decide) (by decide) (by decide) (by decide)).2.trans
      (hb3_AR 13 (by decide) (by decide) (by decide) (by decide)).2⟩
  have hAR2 := hb4_AR_a4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hAR3 := hb4_AR_a4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have h9_H : ∀ id : Fin 16, s9.highR id = if id = 0 ∨ id = 1 then T.m + 1 else 0 := fun _ ↦ rfl
  have h9_HN : ∀ id : Fin 16, s9.highN id = 0 := fun _ ↦ rfl
  have hHN_rest : ∀ id : Fin 16, id ≠ 0 → id ≠ 1 → b4.highN id = 0 := fun id h0 h1 ↦ by
    rw [(hb4_AN id h1).2, (hb3_AN id h1).2, (hb2_AN id h1).2, (hb1_AN id h1).2,
      (ha4_AN id h0).2, (ha3_AN id h0).2, (ha2_AN id h0).2, (ha1_AN id h0).2, h9_HN]
  have hs1L (h : a2.regR 1 ≤ a2.regR 7) :
      (⟨false, a2.regR 0, a2.regR 1, a2.regR 7, h⟩ : CellSide) = c₁.sideAt 2 := by
    simp only [FinerCell.sideAt_two, CellSide.mk.injEq, true_and]
    exact ⟨by rw [ha2_R 0 (by decide), ha1_R 0 (by decide), h9_R.1],
      by rw [ha2_R 1 (by decide), ha1_R 1 (by decide), h9_R.2.1],
      by rw [ha2_R 7 (by decide), ha1_R 7 (by decide), h9_R.2.2.2.2.2.2.2.1]⟩
  have hs1R (h : a3.regR 1 ≤ a3.regR 7) :
      (⟨false, a3.regR 6, a3.regR 1, a3.regR 7, h⟩ : CellSide) = c₁.sideAt 3 := by
    simp only [FinerCell.sideAt_three, CellSide.mk.injEq, true_and]
    exact ⟨by rw [ha3_R 6 (by decide) (by decide), ha2_R 6 (by decide), ha1_R 6 (by decide),
        h9_R.2.2.2.2.2.2.1],
      by rw [ha3_R 1 (by decide) (by decide), ha2_R 1 (by decide), ha1_R 1 (by decide), h9_R.2.1],
      by rw [ha3_R 7 (by decide) (by decide), ha2_R 7 (by decide), ha1_R 7 (by decide),
        h9_R.2.2.2.2.2.2.2.1]⟩
  have hs2L (h : b2.regR 4 ≤ b2.regR 9) :
      (⟨false, b2.regR 3, b2.regR 4, b2.regR 9, h⟩ : CellSide) = c₂.sideAt 2 := by
    simp only [FinerCell.sideAt_two, CellSide.mk.injEq, true_and]
    exact ⟨by rw [hb2_R 3 (by decide), hb1_R 3 (by decide),
      ha4_R_base 3 (by decide) (by decide) (by decide), h9_R.2.2.2.1],
      by rw [hb2_R 4 (by decide), hb1_R 4 (by decide),
        ha4_R_base 4 (by decide) (by decide) (by decide), h9_R.2.2.2.2.1],
      by rw [hb2_R 9 (by decide), hb1_R 9 (by decide),
        ha4_R_base 9 (by decide) (by decide) (by decide), h9_R.2.2.2.2.2.2.2.2.2.1]⟩
  have hs2R (h : b3.regR 4 ≤ b3.regR 9) :
      (⟨false, b3.regR 8, b3.regR 4, b3.regR 9, h⟩ : CellSide) = c₂.sideAt 3 := by
    simp only [FinerCell.sideAt_three, CellSide.mk.injEq, true_and]
    exact ⟨by rw [hb3_R 8 (by decide) (by decide), hb2_R 8 (by decide), hb1_R 8 (by decide),
      ha4_R_base 8 (by decide) (by decide) (by decide), h9_R.2.2.2.2.2.2.2.2.1],
      by rw [hb3_R 4 (by decide) (by decide), hb2_R 4 (by decide), hb1_R 4 (by decide),
        ha4_R_base 4 (by decide) (by decide) (by decide), h9_R.2.2.2.2.1],
      by rw [hb3_R 9 (by decide) (by decide), hb2_R 9 (by decide), hb1_R 9 (by decide),
        ha4_R_base 9 (by decide) (by decide) (by decide), h9_R.2.2.2.2.2.2.2.2.2.1]⟩
  have ha3_R10 : b4.regR 10 = a3.regR 10 :=
    (hb4_R_a4 10 (by decide) (by decide) (by decide)).trans (ha4_R 10 (by decide) (by decide))
  have ha4_R11 : b4.regR 11 = a4.regR 11 := hb4_R_a4 11 (by decide) (by decide) (by decide)
  have hb3_R12 : b4.regR 12 = b3.regR 12 := hb4_R 12 (by decide) (by decide)
  have hP : CellIntervalsPacked T c₁ c₂ b4 :=
    { hT := hTb4
      hR0 := (hb4_R_a4 0 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 0 (by decide) (by decide) (by decide)).trans
            h9_R.1)
      hR1 := (hb4_R_a4 1 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 1 (by decide) (by decide) (by decide)).trans
            h9_R.2.1)
      hR2 := (hb4_R_a4 2 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 2 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.1)
      hR3 := (hb4_R_a4 3 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 3 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.1)
      hR4 := (hb4_R_a4 4 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 4 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.1)
      hR5 := (hb4_R_a4 5 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 5 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.1)
      hR6 := (hb4_R_a4 6 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 6 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.1)
      hR7 := (hb4_R_a4 7 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 7 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.2.1)
      hR8 := (hb4_R_a4 8 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 8 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.2.2.1)
      hR9 := (hb4_R_a4 9 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 9 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.2.2.2.1)
      hR14 := (hb4_R_a4 14 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 14 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.2.2.2.2.1)
      hR15 := (hb4_R_a4 15 (by decide) (by decide)
        (by decide)).trans
          ((ha4_R_base 15 (by decide) (by decide) (by decide)).trans
            h9_R.2.2.2.2.2.2.2.2.2.2.2)
      hn10 := hN4, hn11 := hN5, hn20 := hN6, hn21 := hN7
      hf1L := hN8 ▸ ha3_8, hf1R := hN9 ▸ ha4_9, hf2L := hN10 ▸ hb3_10, hf2R := hb4_11
      hN1 := hN1, hN2 := hN2
      hB10 := by rw [hAR6.1, hAR7.1]; exact ha1_b
      hB11 := by rw [hAR8.1, hAR9.1]; exact ha2_b
      hB20 := by rw [hAR10.1, hAR11.1]; exact hb1_b
      hB21 := by rw [hAR12.1, hAR13.1]; exact hb2_b
      hV1L := fun hf ↦ by
        rw [hN8] at hf; rw [ha3_R10, hAR2.1, hAR3.1, hN4, hN5]
        have hlt : a2.regN 1 < a3.regN 1 := by rw [ha3_1]; omega
        rw [← ha2_1, (ha4_kp _ hlt).1, (ha4_kp _ hlt).2.1]
        exact ⟨(hs1L _) ▸ (ha3_v hf).1, (ha3_v hf).2.1⟩
      hV1L_c := fun a b hM ↦ by
        obtain ⟨hf, ha, hb⟩ := ha3_vc a b ((hs1L _).symm ▸ hM)
        have hlt : a2.regN 1 < a3.regN 1 := by rw [ha3_1]; omega
        rw [hN8, ha3_R10, hAR3.1, hN4, hN5, ← ha2_1, (ha4_kp _ hlt).2.1]
        exact ⟨hf, ha, hb⟩
      hV1R := fun hf ↦ by
        rw [hN9] at hf; rw [ha4_R11, hAR2.1, hAR3.1, hN4, hN5, hN8, ← ha2_1, ← ha3_1]
        exact ⟨(hs1R _) ▸ (ha4_v hf).1, (ha4_v hf).2.1⟩
      hV1R_c := fun a b hM ↦ by
        obtain ⟨hf, ha, hb⟩ := ha4_vc a b ((hs1R _).symm ▸ hM)
        rw [hN9, ha4_R11, hAR3.1, hN4, hN5, hN8, ← ha2_1, ← ha3_1]
        exact ⟨hf, ha, hb⟩
      hV2L := fun hf ↦ by
        rw [hN10] at hf; rw [hb3_R12, hN6, hN7]
        have hlt : b2.regN 2 < b3.regN 2 := by rw [hb3_2]; omega
        rw [← hb2_2, (hb4_kp _ hlt).1, (hb4_kp _ hlt).2.1]
        exact ⟨(hs2L _) ▸ (hb3_v hf).1, (hb3_v hf).2.1⟩
      hV2L_c := fun a b hM ↦ by
        obtain ⟨hf, ha, hb⟩ := hb3_vc a b ((hs2L _).symm ▸ hM)
        have hlt : b2.regN 2 < b3.regN 2 := by rw [hb3_2]; omega
        rw [hN10, hb3_R12, hN6, hN7, ← hb2_2, (hb4_kp _ hlt).2.1]
        exact ⟨hf, ha, hb⟩
      hV2R := fun hf ↦ by
        rw [hN6, hN7, hN10, ← hb2_2, ← hb3_2]
        exact ⟨(hs2R _) ▸ (hb4_v hf).1, (hb4_v hf).2.1⟩
      hV2R_c := fun a b hM ↦ by
        obtain ⟨hf, ha, hb⟩ := hb4_vc a b ((hs2R _).symm ▸ hM)
        rw [hN6, hN7, hN10, ← hb2_2, ← hb3_2]
        exact ⟨hf, ha, hb⟩
      hF1_0 := fun i hi ↦ by
        rw [hN4] at hi
        rw [hb4_AN0.1, hAR2.1, hAR3.1, hAR6.1, hAR7.1]
        have h2 : i < a2.regN 1 := by rw [ha2_1]; omega
        have h3 : i < a3.regN 1 := by rw [ha3_1]; omega
        rw [(ha4_kp i h3).1, (ha4_kp i h3).2.1, (ha4_kp i h3).2.2,
          (ha3_kp i h2).1, (ha3_kp i h2).2.1, (ha3_kp i h2).2.2,
          (ha2_kp i hi).1, (ha2_kp i hi).2.1, (ha2_kp i hi).2.2]
        exact ⟨(ha1_cp i hi).2.2, (ha1_cp i hi).1, (ha1_cp i hi).2.1⟩
      hF1_1 := fun i hi ↦ by
        rw [hN5] at hi
        rw [hb4_AN0.1, hAR2.1, hAR3.1, hAR8.1, hAR9.1, hN4]
        have h2 : (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length + i < a2.regN 1 := by
          rw [ha2_1]; omega
        have h3 : (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length + i < a3.regN 1 := by
          rw [ha3_1]; omega
        rw [(ha4_kp _ h3).1, (ha4_kp _ h3).2.1, (ha4_kp _ h3).2.2,
          (ha3_kp _ h2).1, (ha3_kp _ h2).2.1, (ha3_kp _ h2).2.2]
        exact ⟨(ha2_cp i hi).2.2, (ha2_cp i hi).1, (ha2_cp i hi).2.1⟩
      hF1_2 := fun hf ↦ by
        rw [hN8] at hf; rw [hb4_AN0.1, hN4, hN5, ← ha2_1]
        have hlt : a2.regN 1 < a3.regN 1 := by rw [ha3_1]; omega
        rw [(ha4_kp _ hlt).2.2]; exact (ha3_v hf).2.2
      hF1_3 := fun hf ↦ by
        rw [hN9] at hf; rw [hb4_AN0.1, hN4, hN5, hN8, ← ha2_1, ← ha3_1]
        exact (ha4_v hf).2.2
      hF2_0 := fun i hi ↦ by
        rw [hN6] at hi; rw [hAR10.1, hAR11.1]
        have h2 : i < b2.regN 2 := by rw [hb2_2]; omega
        have h3 : i < b3.regN 2 := by rw [hb3_2]; omega
        rw [(hb4_kp i h3).1, (hb4_kp i h3).2.1, (hb4_kp i h3).2.2,
          (hb3_kp i h2).1, (hb3_kp i h2).2.1, (hb3_kp i h2).2.2,
          (hb2_kp i hi).1, (hb2_kp i hi).2.1, (hb2_kp i hi).2.2]
        exact ⟨(hb1_cp i hi).2.2, (hb1_cp i hi).1, (hb1_cp i hi).2.1⟩
      hF2_1 := fun i hi ↦ by
        rw [hN7] at hi; rw [hAR12.1, hAR13.1, hN6]
        have h2 : (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length + i < b2.regN 2 := by
          rw [hb2_2]; omega
        have h3 : (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length + i < b3.regN 2 := by
          rw [hb3_2]; omega
        rw [(hb4_kp _ h3).1, (hb4_kp _ h3).2.1, (hb4_kp _ h3).2.2,
          (hb3_kp _ h2).1, (hb3_kp _ h2).2.1, (hb3_kp _ h2).2.2]
        exact ⟨(hb2_cp i hi).2.2, (hb2_cp i hi).1, (hb2_cp i hi).2.1⟩
      hF2_2 := fun hf ↦ by
        rw [hN10] at hf; rw [hN6, hN7, ← hb2_2]
        have hlt : b2.regN 2 < b3.regN 2 := by rw [hb3_2]; omega
        rw [(hb4_kp _ hlt).2.2]; exact (hb3_v hf).2.2
      hF2_3 := fun hf ↦ by
        rw [hN6, hN7, hN10, ← hb2_2, ← hb3_2]; exact (hb4_v hf).2.2
      hHR_bd := fun id ↦ by
        have h0_9 := fun i ↦ h9_H i
        have hL10_bd : (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length ≤ 2 * T.m + 2 :=
          hL10_len.trans (by omega)
        have hL11_bd : (horizMaxIntervals T (c₁.y0 + c₁.side) c₁.x0
            (c₁.x0 + c₁.side)).length ≤ 2 * T.m + 2 := hL11_len.trans (by omega)
        have hL20_bd : (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length ≤ 2 * T.m + 2 :=
          hL20_len.trans (by omega)
        have hL21_bd : (horizMaxIntervals T (c₂.y0 + c₂.side) c₂.x0
            (c₂.x0 + c₂.side)).length ≤ 2 * T.m + 2 := hL21_len.trans (by omega)
        have ha2_1_bd : a2.regN 1 + 1 ≤ 2 * T.m + 2 := by rw [ha2_1]; omega
        have ha3_1_bd : a3.regN 1 + 1 ≤ 2 * T.m + 2 := by rw [ha3_1, ha2_1]; omega
        have hb2_2_bd : b2.regN 2 + 1 ≤ 2 * T.m + 2 := by rw [hb2_2]; omega
        have hb3_2_bd : b3.regN 2 + 1 ≤ 2 * T.m + 2 := by rw [hb3_2, hb2_2]; omega
        have h1_bd : 1 ≤ 2 * T.m + 2 := Nat.succ_le_succ (Nat.zero_le _)
        have h0_bd : 0 ≤ 2 * T.m + 2 := Nat.zero_le _
        have hm1_bd : T.m + 1 ≤ 2 * T.m + 2 := by omega
        refine fin16_elim (P := fun id ↦ b4.highR id ≤ 2 * T.m + 2)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ id
        · rw [(hb4_AR_a4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).2,
            (ha4_AR 0 (by decide) (by decide) (by decide) (by decide)).2,
            (ha3_AR 0 (by decide) (by decide) (by decide) (by decide)).2,
            (ha2_AR 0 (by decide) (by decide) (by decide) (by decide)).2,
            (ha1_AR 0 (by decide) (by decide) (by decide) (by decide)).2, h0_9 0]
          simpa using hm1_bd
        · rw [(hb4_AR_a4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).2,
            (ha4_AR 1 (by decide) (by decide) (by decide) (by decide)).2,
            (ha3_AR 1 (by decide) (by decide) (by decide) (by decide)).2,
            (ha2_AR 1 (by decide) (by decide) (by decide) (by decide)).2,
            (ha1_AR 1 (by decide) (by decide) (by decide) (by decide)).2, h0_9 1]
          simpa using hm1_bd
        · rw [hAR2.2]; rw [h0_9 2] at ha1_H2; simp at ha1_H2
          exact ha4_H2.trans (max_le (ha3_H2.trans (max_le (ha2_H2.trans (max_le
            (ha1_H2.trans (max_le h0_bd hL10_bd)) (ha2_1 ▸ Nat.le_of_succ_le ha2_1_bd)))
            ha2_1_bd)) ha3_1_bd)
        · rw [hAR3.2]; rw [h0_9 3] at ha1_H3; simp at ha1_H3
          exact ha4_H3.trans (max_le (ha3_H3.trans (max_le (ha2_H3.trans (max_le
            (ha1_H3.trans (max_le h0_bd hL10_bd)) (ha2_1 ▸ Nat.le_of_succ_le ha2_1_bd)))
            ha2_1_bd)) ha3_1_bd)
        · have h4_a4 : a4.highR 4 = 0 := by
            rw [(ha4_AR 4 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 4 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 4 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 4 (by decide) (by decide) (by decide) (by decide)).2, h0_9 4]; simp
          rw [h4_a4] at hb1_H4
          exact hb4_H4.trans (max_le (hb3_H4.trans (max_le (hb2_H4.trans (max_le
            (hb1_H4.trans (max_le h0_bd hL20_bd)) (hb2_2 ▸ Nat.le_of_succ_le hb2_2_bd)))
            hb2_2_bd)) hb3_2_bd)
        · have h5_a4 : a4.highR 5 = 0 := by
            rw [(ha4_AR 5 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 5 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 5 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 5 (by decide) (by decide) (by decide) (by decide)).2, h0_9 5]; simp
          rw [h5_a4] at hb1_H5
          exact hb4_H5.trans (max_le (hb3_H5.trans (max_le (hb2_H5.trans (max_le
            (hb1_H5.trans (max_le h0_bd hL20_bd)) (hb2_2 ▸ Nat.le_of_succ_le hb2_2_bd)))
            hb2_2_bd)) hb3_2_bd)
        · rw [hAR6.2]; rw [h0_9 6] at ha1_H6; simp at ha1_H6
          exact ha1_H6.trans (max_le h0_bd hL10_bd)
        · rw [hAR7.2]; rw [h0_9 7] at ha1_H7; simp at ha1_H7
          exact ha1_H7.trans (max_le h0_bd hL10_bd)
        · rw [hAR8.2]
          have h0 : a1.highR 8 = 0 := by
            rw [(ha1_AR 8 (by decide) (by decide) (by decide) (by decide)).2, h0_9 8]; simp
          rw [h0] at ha2_H8; exact ha2_H8.trans (max_le h0_bd hL11_bd)
        · rw [hAR9.2]
          have h0 : a1.highR 9 = 0 := by
            rw [(ha1_AR 9 (by decide) (by decide) (by decide) (by decide)).2, h0_9 9]; simp
          rw [h0] at ha2_H9; exact ha2_H9.trans (max_le h0_bd hL11_bd)
        · rw [hAR10.2]
          have h0 : a4.highR 10 = 0 := by
            rw [(ha4_AR 10 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 10 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 10 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 10 (by decide) (by decide) (by decide) (by decide)).2, h0_9 10]; simp
          rw [h0] at hb1_H10; exact hb1_H10.trans (max_le h0_bd hL20_bd)
        · rw [hAR11.2]
          have h0 : a4.highR 11 = 0 := by
            rw [(ha4_AR 11 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 11 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 11 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 11 (by decide) (by decide) (by decide) (by decide)).2, h0_9 11]; simp
          rw [h0] at hb1_H11; exact hb1_H11.trans (max_le h0_bd hL20_bd)
        · rw [hAR12.2]
          have h0 : b1.highR 12 = 0 := by
            rw [(hb1_AR 12 (by decide) (by decide) (by decide) (by decide)).2,
              (ha4_AR 12 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 12 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 12 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 12 (by decide) (by decide) (by decide) (by decide)).2, h0_9 12]; simp
          rw [h0] at hb2_H12; exact hb2_H12.trans (max_le h0_bd hL21_bd)
        · rw [hAR13.2]
          have h0 : b1.highR 13 = 0 := by
            rw [(hb1_AR 13 (by decide) (by decide) (by decide) (by decide)).2,
              (ha4_AR 13 (by decide) (by decide) (by decide) (by decide)).2,
              (ha3_AR 13 (by decide) (by decide) (by decide) (by decide)).2,
              (ha2_AR 13 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 13 (by decide) (by decide) (by decide) (by decide)).2, h0_9 13]; simp
          rw [h0] at hb2_H13; exact hb2_H13.trans (max_le h0_bd hL21_bd)
        · have h14_a2 : a2.highR 14 = 0 := by
            rw [(ha2_AR 14 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 14 (by decide) (by decide) (by decide) (by decide)).2, h0_9 14]; simp
          have h14_b2 : b2.highR 14 = a4.highR 14 :=
            (hb2_AR 14 (by decide) (by decide) (by decide) (by decide)).2.trans
              (hb1_AR 14 (by decide) (by decide) (by decide) (by decide)).2
          rw [h14_a2] at ha3_H14; rw [h14_b2] at hb3_H14
          exact hb4_H14.trans (max_le (hb3_H14.trans (max_le (ha4_H14.trans (max_le
            (ha3_H14.trans (max_le h0_bd h1_bd)) h1_bd)) h1_bd)) h1_bd)
        · have h15_a2 : a2.highR 15 = 0 := by
            rw [(ha2_AR 15 (by decide) (by decide) (by decide) (by decide)).2,
              (ha1_AR 15 (by decide) (by decide) (by decide) (by decide)).2, h0_9 15]; simp
          have h15_b2 : b2.highR 15 = a4.highR 15 :=
            (hb2_AR 15 (by decide) (by decide) (by decide) (by decide)).2.trans
              (hb1_AR 15 (by decide) (by decide) (by decide) (by decide)).2
          rw [h15_a2] at ha3_H15; rw [h15_b2] at hb3_H15
          exact hb4_H15.trans (max_le (hb3_H15.trans (max_le (ha4_H15.trans (max_le
            (ha3_H15.trans (max_le h0_bd h1_bd)) h1_bd)) h1_bd)) h1_bd)
      hHN_01 := by
        have hL10_bd : (horizMaxIntervals T c₁.y0 c₁.x0 (c₁.x0 + c₁.side)).length ≤ 2 * T.m + 2 :=
          hL10_len.trans (by omega)
        have hL20_bd : (horizMaxIntervals T c₂.y0 c₂.x0 (c₂.x0 + c₂.side)).length ≤ 2 * T.m + 2 :=
          hL20_len.trans (by omega)
        have ha2_1_bd : a2.regN 1 + 1 ≤ 2 * T.m + 2 := by rw [ha2_1]; omega
        have ha3_1_bd : a3.regN 1 + 1 ≤ 2 * T.m + 2 := by rw [ha3_1, ha2_1]; omega
        have hb2_2_bd : b2.regN 2 + 1 ≤ 2 * T.m + 2 := by rw [hb2_2]; omega
        have hb3_2_bd : b3.regN 2 + 1 ≤ 2 * T.m + 2 := by rw [hb3_2, hb2_2]; omega
        have h0_bd : 0 ≤ 2 * T.m + 2 := Nat.zero_le _
        constructor
        · rw [hb4_AN0.2]; rw [h9_HN 0] at ha1_HN0
          exact ha4_HN0.trans (max_le (ha3_HN0.trans (max_le (ha2_HN0.trans (max_le
            (ha1_HN0.trans (max_le h0_bd hL10_bd)) (ha2_1 ▸ Nat.le_of_succ_le ha2_1_bd)))
            ha2_1_bd)) ha3_1_bd)
        · have h1_a4 : a4.highN 1 = 0 := by
            rw [(ha4_AN 1 (by decide)).2, (ha3_AN 1 (by decide)).2,
              (ha2_AN 1 (by decide)).2, (ha1_AN 1 (by decide)).2, h9_HN 1]
          rw [h1_a4] at hb1_HN1
          exact hb4_HN1.trans (max_le (hb3_HN1.trans (max_le (hb2_HN1.trans (max_le
            (hb1_HN1.trans (max_le h0_bd hL20_bd)) (hb2_2 ▸ Nat.le_of_succ_le hb2_2_bd)))
            hb2_2_bd)) hb3_2_bd)
      hHN_rest := fun id h0 h1 _ _ ↦ hHN_rest id h0 h1 }
  -- Re-associate `.seq` to match `seqList` (right-associated):
  have he_all : Exec extractCellIntervalsStmt s0 b4
      (4 + (4 + (4 + (4 + (3 + (3 + (2 + (2 + (2 +
        (ta1 + (ta2 + (ta3 + (ta4 + (tb1 + (tb2 + (tb3 + tb4)))))))))))))))) := by
    have hseq : ∀ {sA sB sC : Stmt false} {x y z : RealRAMState} {tA tB : ℕ},
        Exec (.seq sA sB) x y tA → Exec sC y z tB → Exec (.seq sA (.seq sB sC)) x z (tA + tB) :=
      fun hAB hC ↦ by
        cases hAB with
        | seq h1 h2 => exact by rw [Nat.add_assoc]; exact .seq h1 (.seq h2 hC)
    have hseq3 : ∀ {sA sB sC sD : Stmt false} {x y z : RealRAMState} {tA tB : ℕ},
        Exec (.seq sA (.seq sB sC)) x y tA → Exec sD y z tB →
        Exec (.seq sA (.seq sB (.seq sC sD))) x z (tA + tB) := fun hABC hD ↦ by
      cases hABC with
      | seq h1 hBC =>
        cases hBC with
        | seq h2 h3 =>
          rw [Nat.add_assoc, Nat.add_assoc]; exact .seq h1 (.seq h2 (.seq h3 hD))
    exact .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 (.seq he6 (.seq he7 (.seq he8 (.seq he9
      (hseq hea1 (hseq hea2 (hseq3 hea3 (hseq3 hea4
        (hseq heb1 (hseq heb2 (hseq3 heb3 heb4)))))))))))))))
  refine ⟨b4, _, he_all, hP, hN3, hHN_rest 2 (by decide) (by decide),
    hHN_rest 3 (by decide) (by decide),
    extract_time_bound hL10_len hL11_len hL20_len hL21_len hta1 hta2 hta3 hta4
      htb1 htb2 htb3 htb4⟩

end Papers.arxiv_2206_02396
