module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityHorizPassA

/-!
# Verification of the Two-Pass Horizontal–Horizontal Visibility Sweep

This module proves the exact Hoare specifications for `horizHorizPassAStmt`,
`horizHorizPassBStmt`, and their composition `horizHorizVisOrderedStmt` (defined in
`VisibilityHoriz`), yielding an `O(m)` pure Real-RAM (`Stmt false`) routine that emits all
mutually visible pairs of maximal terrain intervals between two horizontal cell sides at heights
`0 ≤ y₁ ≤ y₂` with zero duplicates and linear output size `≤ cnt2`.

## Main results

* `Papers.arxiv_2206_02396.exec_horizHorizVisOrderedStmt`: exact soundness, completeness,
  zero duplicates, linear output bound `≤ m₀ + cnt2`, and `≤ 180 * (cnt1 + cnt2 + supCnt + T.m + 1)
  + 50` step bound for `horizHorizVisOrderedStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Pass B Hoare Rule (`horizHorizPassBStmt`) -/

private theorem exec_horizHorizPassBStmt (T : Terrain) (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt1R : cnt1Reg.val < 16) (hcnt2R : cnt2Reg.val < 16) (hsupCR : supCntReg.val < 16)
    (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16) (houtCR : outCntReg.val < 16)
    (houtC0 : outCntReg ≠ 0) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hy : σ₀.regR y1Reg ≤ σ₀.regR y2Reg)
    (h1_valid : ∀ i < σ₀.regN cnt1Reg, σ₀.arrR in1L i ≤ σ₀.arrR in1R i ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i), mkPt x (σ₀.regR y1Reg) ∈ T.region)
    (h1_sep : ∀ i, i + 1 < σ₀.regN cnt1Reg → σ₀.arrR in1R i < σ₀.arrR in1L (i + 1))
    (h2_valid : ∀ j < σ₀.regN cnt2Reg, σ₀.arrR in2L j ≤ σ₀.arrR in2R j ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j), mkPt x (σ₀.regR y2Reg) ∈ T.region)
    (h2_sep : ∀ j, j + 1 < σ₀.regN cnt2Reg → σ₀.arrR in2R j < σ₀.arrR in2L (j + 1))
    (hsup_bnd : ∀ t < σ₀.regN supCntReg, σ₀.arrR supL t ≤ σ₀.arrR supR t)
    (hsup_sep : ∀ t, t + 1 < σ₀.regN supCntReg → σ₀.arrR supR t < σ₀.arrR supL (t + 1))
    (h1_comp : ∀ i < σ₀.regN cnt1Reg, ∃ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t)
    (h1_uniq : ∀ i₁ i₂, i₁ < σ₀.regN cnt1Reg → i₂ < σ₀.regN cnt1Reg → ∀ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₁ → σ₀.arrR in1R i₁ ≤ σ₀.arrR supR t →
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₂ → σ₀.arrR in1R i₂ ≤ σ₀.arrR supR t → i₁ = i₂)
    (h2_comp : ∀ j < σ₀.regN cnt2Reg, ∃ u < σ₀.regN supCntReg,
      σ₀.arrR supL u ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR u)
    (hvis_comp : ∀ i < σ₀.regN cnt1Reg, ∀ j < σ₀.regN cnt2Reg,
      (∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
       ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
         T.Visible (mkPt t₁ (σ₀.regR y1Reg)) (mkPt t₂ (σ₀.regR y2Reg))) →
      ∃ t < σ₀.regN supCntReg,
        σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t ∧
        σ₀.arrR supL t ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR t) :
    let cnt1 := σ₀.regN cnt1Reg
    let cnt2 := σ₀.regN cnt2Reg
    let supCnt := σ₀.regN supCntReg
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m₀ := σ₀.regN outCntReg
    let y1 := σ₀.regR y1Reg
    let y2 := σ₀.regR y2Reg
    let vis := fun i j ↦
      ∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
      ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
        T.Visible (mkPt t₁ y1) (mkPt t₂ y2)
    ∃ σ' t, Exec (horizHorizPassBStmt y1Reg y2Reg in1L in2L in2R supL
        cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg) σ₀ σ' t ∧
      m₀ ≤ σ'.regN outCntReg ∧
      (∀ r < m₀, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m₀ ≤ r → r < σ'.regN outCntReg →
        ∃ i < cnt1, ∃ j < cnt2, σ₀.arrR in2R j < σ₀.arrR in1L i ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧ vis i j) ∧
      (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        ∃ i₁ i₂ j₁ j₂, i₁ < cnt1 ∧ i₂ < cnt1 ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
          (i₂ < i₁ ∨ (i₁ = i₂ ∧ j₂ < j₁)) ∧
          (σ'.arrN out1 r₁, σ'.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
          (σ'.arrN out1 r₂, σ'.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂) ∧
      (∀ i < cnt1, ∀ j < cnt2, σ₀.arrR in2R j < σ₀.arrR in1L i → vis i j →
        ∃ r, m₀ ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (σ'.regN outCntReg) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (σ'.regN outCntReg) ∧
      t ≤ 90 * cnt1 + 16 * supCnt + 85 * cnt2 + 40 * (T.m + 1) + 20 := by
  intro cnt1 cnt2 supCnt b1 b2 m₀ y1 y2 vis
  let a1 := σ₀.arrR in1L
  let b1A := σ₀.arrR in1R
  let c2 := σ₀.arrR in2L
  let d2 := σ₀.arrR in2R
  let sL := σ₀.arrR supL
  let sR := σ₀.arrR supR
  have h1_lt : ∀ i j, i < j → j < cnt1 → b1A i < a1 j :=
    separated_mono_left (fun i h ↦ (h1_valid i h).1) h1_sep
  have h2_c_mono : ∀ i j, i < j → j < cnt2 → c2 i < c2 j :=
    separated_mono_a (fun i h ↦ (h2_valid i h).1) h2_sep
  have h2_d_mono : ∀ i j, i < j → j < cnt2 → d2 i < d2 j :=
    separated_mono_b (fun i h ↦ (h2_valid i h).1) h2_sep
  have hs_lt : ∀ u v, u < v → v < supCnt → sR u < sL v :=
    separated_mono_left hsup_bnd hsup_sep
  have h1_comp_lt : ∀ i₁ i₂, i₁ < i₂ → i₂ < cnt1 → ∀ t₁ t₂, t₁ < supCnt → t₂ < supCnt →
      sL t₁ ≤ a1 i₁ → b1A i₁ ≤ sR t₁ → sL t₂ ≤ a1 i₂ → b1A i₂ ≤ sR t₂ → t₁ < t₂ := by
    intro i₁ i₂ hlt hi2 t₁ t₂ ht1 ht2 h1L h1R h2L h2R
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq; have := h1_uniq i₁ i₂ (hlt.trans hi2) hi2 t₂ ht1 h1L h1R h2L h2R; omega
    · linarith [hs_lt t₂ t₁ hgt ht1, h1_lt i₁ i₂ hlt hi2, (h1_valid i₁ (hlt.trans hi2)).1,
        (h1_valid i₂ hi2).1]
  let Frame : RealRAMState → Prop := fun σ ↦
    (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r.val < 16 → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    (∀ r < m₀, σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
    σ.highN out1 ≤ max (σ₀.highN out1) (σ.regN outCntReg) ∧
    σ.highN out2 ≤ max (σ₀.highN out2) (σ.regN outCntReg)
  let s0 := (((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt).writeRegN 21 cnt1).writeRegN 22 cnt2
  have he_i1 : Exec (b := false) (.setN 16 (.add (.reg 0) (.const 1))) σ₀
      (σ₀.writeRegN 16 (T.m + 1)) 4 := by
    have hv : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, hT.1]
    rw [← hv]; exact .setN _ _ _
  have he_i2 : Exec (b := false) (.setN 20 (.reg supCntReg)) (σ₀.writeRegN 16 (T.m + 1))
      ((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt) 2 := by
    have hv : evalN (.reg supCntReg) (σ₀.writeRegN 16 (T.m + 1)) = supCnt := by
      simp [evalN, show supCntReg ≠ 16 by omega, supCnt]
    rw [← hv]; exact .setN _ _ _
  have he_i3 : Exec (b := false) (.setN 21 (.reg cnt1Reg))
      ((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt)
      (((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt).writeRegN 21 cnt1) 2 := by
    have hv : evalN (.reg cnt1Reg) ((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt) = cnt1 := by
      simp [evalN, show cnt1Reg ≠ 20 by omega, show cnt1Reg ≠ 16 by omega, cnt1]
    rw [← hv]; exact .setN _ _ _
  have he_i4 : Exec (b := false) (.setN 22 (.reg cnt2Reg))
      (((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt).writeRegN 21 cnt1) s0 2 := by
    have hv : evalN (.reg cnt2Reg)
        (((σ₀.writeRegN 16 (T.m + 1)).writeRegN 20 supCnt).writeRegN 21 cnt1) = cnt2 := by
      simp [evalN, show cnt2Reg ≠ 21 by omega, show cnt2Reg ≠ 20 by omega,
        show cnt2Reg ≠ 16 by omega, cnt2]
    dsimp only [s0]; rw [← hv]; exact .setN _ _ _
  let PBInv : RealRAMState → Prop := fun σ ↦
    let rem := σ.regN 21
    let j1 := σ.regN 22
    let t1 := σ.regN 20
    let k1 := σ.regN 16
    let m := σ.regN outCntReg
    rem ≤ cnt1 ∧ j1 ≤ cnt2 ∧ t1 ≤ supCnt ∧ k1 ≤ T.m + 1 ∧ m₀ ≤ m ∧
    (rem = cnt1 → t1 = supCnt ∧ j1 = cnt2 ∧ k1 = T.m + 1 ∧ m = m₀) ∧
    (rem < cnt1 → t1 < supCnt ∧ sL t1 ≤ a1 rem ∧ b1A rem ≤ sR t1 ∧
      (∀ jj, j1 ≤ jj → jj < cnt2 → sL t1 ≤ c2 jj) ∧ (0 < j1 → c2 (j1 - 1) < sL t1) ∧
      (∀ r : Fin (T.m + 1), k1 ≤ r.val → sL t1 ≤ T.xs r)) ∧
    (∀ r, m₀ ≤ r → r < m →
      ∃ i', rem ≤ i' ∧ i' < cnt1 ∧ ∃ j' < cnt2, d2 j' < a1 i' ∧
        (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j' ∧ vis i' j') ∧
    (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < m →
      ∃ i₁ i₂ j₁ j₂, rem ≤ i₁ ∧ i₁ < cnt1 ∧ rem ≤ i₂ ∧ i₂ < cnt1 ∧ j₁ < cnt2 ∧ j₂ < cnt2 ∧
        (i₂ < i₁ ∨ (i₁ = i₂ ∧ j₂ < j₁)) ∧
        (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i₁ j₁ ∧
        (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i₂ j₂) ∧
    (∀ i', rem ≤ i' → i' < cnt1 → ∀ j' < cnt2, d2 j' < a1 i' → vis i' j' →
      ∃ r, m₀ ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i' j') ∧
    Frame σ
  have hPB_init : PBInv s0 :=
    ⟨le_refl _, le_refl _, le_refl _, le_refl _,
      by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
        show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega, m₀],
      fun _ ↦ ⟨by simp [s0], by simp [s0], by simp [s0],
        by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
          show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega, m₀]⟩,
      fun h ↦ by simp [s0] at h,
      fun _ h1 h2 ↦ by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
        show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega] at h2; omega,
      fun _ _ h1 h12 h2 ↦ by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
        show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega] at h2; omega,
      fun _ h1 h2 ↦ by simp [s0] at h1; omega,
      ⟨fun r hr _ ↦ by simp [s0, show r ≠ 22 by omega, show r ≠ 21 by omega,
          show r ≠ 20 by omega, show r ≠ 16 by omega],
        fun _ _ ↦ rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
          show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega],
        by simp [s0, show outCntReg ≠ 22 by omega, show outCntReg ≠ 21 by omega,
          show outCntReg ≠ 20 by omega, show outCntReg ≠ 16 by omega]⟩⟩
  obtain ⟨sEnd, tW, heW, hPB_end, hcfW, htW⟩ :=
    exec_while_potential (b := false)
      (c := .nlt (.const 0) (.reg 21))
      (body := seqList [
        .setN 18 (.sub (.reg 21) (.const 1)),
        .setR 19 (.load in1L (.reg 18)),
        retreatArrRLtStmt 20 supL 19,
        .setN 20 (.sub (.reg 20) (.const 1)),
        .setR 20 (.load supL (.reg 20)),
        retreatArrRLeStmt 22 in2R 19,
        retreatKnotsGeLoop 16 19,
        .setN 17 (.const 0),
        .setR 16 (.const 0),
        hhLeftScanLoop y1Reg y2Reg in2L base1Reg base2Reg swapEmit out1 out2 outCntReg,
        .setN 21 (.sub (.reg 21) (.const 1))
      ])
      PBInv (fun σ ↦ σ.regN 21)
      (fun σ ↦ 90 * σ.regN 21 + 16 * σ.regN 20 + 85 * σ.regN 22 + 40 * σ.regN 16)
      (fun σ hI hct ↦ by
        obtain ⟨hrem_le, hj1_le, ht1_le, hk1_le, hm_ge, htop, hlt_top, hs_em, hord_em, hcomp_em,
          hF⟩ := hI
        have hrem_pos : 0 < σ.regN 21 := by
          simp only [evalB_nlt, evalN] at hct; exact of_decide_eq_true hct
        let rem := σ.regN 21
        let i := rem - 1
        let j1_0 := σ.regN 22
        let t1_0 := σ.regN 20
        let k1_0 := σ.regN 16
        let m_0 := σ.regN outCntReg
        -- Step 1: `i := rem - 1; ai := a1[i]`.
        let s1 := (σ.writeRegN 18 i).writeRegR 19 (a1 i)
        have he1a : Exec (b := false) (.setN 18 (.sub (.reg 21) (.const 1)))
            σ (σ.writeRegN 18 i) 4 := .setN _ _ _
        have he1b : Exec (b := false) (.setR 19 (.load in1L (.reg 18)))
            (σ.writeRegN 18 i) s1 3 := by
          have hv : evalR (.load in1L (.reg 18)) (σ.writeRegN 18 i) = a1 i := by
            simp [evalR, evalN, hF.2.2.1, a1]
          dsimp only [s1]; rw [← hv]; exact .setR _ _ _
        -- Step 2: retreat `t1` to `ti + 1`.
        obtain ⟨s2, t_t, he_t, ht2_le, ht2_all, ht2_end, hN2, hR2, hAR2, hHR2,
          hAN2, hHN2, ht_t_bd⟩ := exec_retreatArrRLtStmt 20 supL 19 s1
        have hs1_20 : s1.regN 20 = t1_0 := rfl
        have hs1_r19 : s1.regR 19 = a1 i := rfl
        have hs1_ar : s1.arrR = σ₀.arrR := hF.2.2.1
        simp only [hs1_20, hs1_r19, hs1_ar] at ht2_le ht2_all ht2_end ht_t_bd
        obtain ⟨ti, hti_lt, htiL, htiR⟩ := h1_comp i (by omega)
        have hti_lt_t10 : ti < t1_0 := by
          by_cases hr : rem = cnt1
          · dsimp only [t1_0]; rw [(htop hr).1]; exact hti_lt
          · obtain ⟨htp_lt, htpL, htpR, _, _, _⟩ := hlt_top (by omega)
            exact h1_comp_lt i rem (by omega) (by omega) ti t1_0 hti_lt htp_lt htiL htiR htpL htpR
        have ht2_eq : s2.regN 20 = ti + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [ht2_all ti (by omega) hti_lt_t10]
          · have hle_ai := ht2_end (by omega)
            have hlt_s := hs_lt ti (s2.regN 20 - 1) (by omega) (by omega)
            linarith [(h1_valid i (by omega)).1]
        -- Step 3: `t1 := t1 - 1` (`= ti`) and `sl := sL[ti]`.
        let s3 := (s2.writeRegN 20 ti).writeRegR 20 (sL ti)
        have he3a : Exec (b := false) (.setN 20 (.sub (.reg 20) (.const 1)))
            s2 (s2.writeRegN 20 ti) 4 := by
          have hv1 : evalN (.sub (.reg 20) (.const 1)) s2 = ti := by simp [evalN, ht2_eq]
          rw [← hv1]; exact .setN _ _ _
        have he3b : Exec (b := false) (.setR 20 (.load supL (.reg 20)))
            (s2.writeRegN 20 ti) s3 3 := by
          have hv2 : evalR (.load supL (.reg 20)) (s2.writeRegN 20 ti) = sL ti := by
            simp [evalR, evalN, hAR2, hs1_ar, sL]
          dsimp only [s3]; rw [← hv2]; exact .setR _ _ _
        -- Step 4: retreat `j1` while `a1[i] ≤ d2[j1 - 1]`.
        have hs3_22 : s3.regN 22 = j1_0 := by
          simp only [s3, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 20), hN2 22 (by decide)]
          rfl
        have hs3_r19 : s3.regR 19 = a1 i := by
          simp only [s3, RealRAMState.writeRegR_regR_ne _ (by decide : (19 : Fin 32) ≠ 20),
            RealRAMState.writeRegN_regR, hR2, hs1_r19]
        have hs3_ar : s3.arrR = σ₀.arrR := hAR2.trans hs1_ar
        obtain ⟨s4, t_j1, he_j1, hj4_le, hj4_all, hj4_end, hN4, hR4, hAR4, hHR4,
          hAN4, hHN4, ht_j1_bd⟩ := exec_retreatArrRLeStmt 22 in2R 19 s3
        simp only [hs3_22, hs3_r19, hs3_ar] at hj4_le hj4_all hj4_end ht_j1_bd
        -- Step 5: `retreatKnotsGeLoop 16 19`.
        have hs4_16 : s4.regN 16 = k1_0 := by
          rw [hN4 16 (by decide)]
          simp only [s3, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 20), hN2 16 (by decide)]
          rfl
        have hs4_r19 : s4.regR 19 = a1 i := by rw [hR4]; exact hs3_r19
        have hs4_ar : s4.arrR = σ₀.arrR := hAR4.trans hs3_ar
        have hT4 : TerrainLoaded T s4 :=
          ⟨by rw [hN4 0 (by decide)]
              simp only [s3, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 20), hN2 0 (by decide)]
              rw [show s1.regN 0 = σ.regN 0 from rfl, hF.1 0 (by decide) houtC0.symm]; exact hT.1,
            fun r ↦ by rw [hs4_ar]; exact hT.2.1 r, fun r ↦ by rw [hs4_ar]; exact hT.2.2 r⟩
        have hk4_prev : ∀ r : Fin (T.m + 1), s4.regN 16 ≤ r.val → s4.regR 19 ≤ T.xs r := by
          rw [hs4_16, hs4_r19]; intro r hr
          by_cases hr_top : rem = cnt1
          · dsimp only [k1_0] at hr; rw [(htop hr_top).2.2.1] at hr; omega
          · obtain ⟨htp_lt, htpL, htpR, _, _, hkp⟩ := hlt_top (by omega)
            have htlt := h1_comp_lt i rem (by omega) (by omega) ti t1_0 hti_lt htp_lt
              htiL htiR htpL htpR
            linarith [hkp r hr, hs_lt ti t1_0 htlt htp_lt, (h1_valid i (by omega)).1]
        obtain ⟨s5, t_k, he_k, hk5_le, hk5_all, hk5_lt, hN5, hR5, hAR5, hHR5,
          hAN5, hHN5, ht_k_bd⟩ :=
          exec_retreatKnotsGeLoop T 16 19 s4 hT4 (by rw [hs4_16]; exact hk1_le) hk4_prev
        simp only [hs4_16, hs4_r19] at hk5_le hk5_all hk5_lt ht_k_bd
        -- Step 6: `hasMin := 0; minSlope := 0`.
        let s6 := (s5.writeRegN 17 0).writeRegR 16 0
        have he6a : Exec (b := false) (.setN 17 (.const 0)) s5 (s5.writeRegN 17 0) 2 := .setN _ _ _
        have he6b : Exec (b := false) (.setR 16 (.const 0)) (s5.writeRegN 17 0) s6 2 := .setR _ _ _
        -- Step 7: `hhLeftScanLoop`.
        have hs6_ar : s6.arrR = σ₀.arrR := hAR5.trans hs4_ar
        have hT6 : TerrainLoaded T s6 :=
          ⟨by simp only [s6, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 17)]
              rw [hN5 0 (by decide)]; exact hT4.1,
            fun r ↦ by rw [hs6_ar]; exact hT.2.1 r, fun r ↦ by rw [hs6_ar]; exact hT.2.2 r⟩
        have hs6_16 : s6.regN 16 = s5.regN 16 := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 17)]
        have hs6_18 : s6.regN 18 = i := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 17), hN5 18 (by decide),
            hN4 18 (by decide), s3,
            RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 20), hN2 18 (by decide)]
          rfl
        have hs6_22 : s6.regN 22 = s4.regN 22 := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 17), hN5 22 (by decide)]
        have hs6_b1 : s6.regN base1Reg = b1 := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by omega : base1Reg ≠ 17), hN5 base1Reg (by omega),
            hN4 base1Reg (by omega), s3,
            RealRAMState.writeRegN_regN_ne _ (by omega : base1Reg ≠ 20), hN2 base1Reg (by omega),
            s1, RealRAMState.writeRegN_regN_ne _ (by omega : base1Reg ≠ 18)]
          exact hF.1 base1Reg hb1R houtC_b1.symm
        have hs6_b2 : s6.regN base2Reg = b2 := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by omega : base2Reg ≠ 17), hN5 base2Reg (by omega),
            hN4 base2Reg (by omega), s3,
            RealRAMState.writeRegN_regN_ne _ (by omega : base2Reg ≠ 20), hN2 base2Reg (by omega),
            s1, RealRAMState.writeRegN_regN_ne _ (by omega : base2Reg ≠ 18)]
          exact hF.1 base2Reg hb2R houtC_b2.symm
        have hs6_m : s6.regN outCntReg = m_0 := by
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by omega : outCntReg ≠ 17), hN5 outCntReg (by omega),
            hN4 outCntReg (by omega), s3,
            RealRAMState.writeRegN_regN_ne _ (by omega : outCntReg ≠ 20), hN2 outCntReg (by omega),
            s1, RealRAMState.writeRegN_regN_ne _ (by omega : outCntReg ≠ 18)]
          rfl
        have hs6_ai : s6.regR 19 = a1 i := by
          simp only [s6, RealRAMState.writeRegR_regR_ne _ (by decide : (19 : Fin 32) ≠ 16),
            RealRAMState.writeRegN_regR, hR5, hs4_r19]
        have hs6_sl : s6.regR 20 = sL ti := by
          simp only [s6, RealRAMState.writeRegR_regR_ne _ (by decide : (20 : Fin 32) ≠ 16),
            RealRAMState.writeRegN_regR, hR5, hR4, s3, RealRAMState.writeRegR_regR_self]
        have hs6_y1 : s6.regR y1Reg = y1 := by
          simp only [s6, RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 16),
            RealRAMState.writeRegN_regR, hR5, hR4, s3,
            RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 20), hR2, s1,
            RealRAMState.writeRegR_regR_ne _ (by omega : y1Reg ≠ 19),
            RealRAMState.writeRegN_regR, hF.2.1 y1Reg hy1R, y1]
        have hs6_y2 : s6.regR y2Reg = y2 := by
          simp only [s6, RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 16),
            RealRAMState.writeRegN_regR, hR5, hR4, s3,
            RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 20), hR2, s1,
            RealRAMState.writeRegR_regR_ne _ (by omega : y2Reg ≠ 19),
            RealRAMState.writeRegN_regR, hF.2.1 y2Reg hy2R, y2]
        have hd_lt_s6 : ∀ jj < s4.regN 22, d2 jj < a1 i := fun jj hjj ↦ by
          have hpos4 : 0 < s4.regN 22 := by omega
          by_cases heq : jj = s4.regN 22 - 1
          · rw [heq]; exact hj4_end hpos4
          · exact (h2_d_mono jj (s4.regN 22 - 1) (by omega) (by omega)).trans (hj4_end hpos4)
        have hc_lt_s6 : ∀ jj < s6.regN 22, s6.arrR in2L jj < s6.regR 19 := by
          rw [hs6_22, hs6_ai, hs6_ar]
          exact fun jj hjj ↦
            (h2_valid jj (hjj.trans_le (hj4_le.trans hj1_le))).1.trans_lt (hd_lt_s6 jj hjj)
        have hc_reg_s6 : ∀ jj < s6.regN 22, mkPt (s6.arrR in2L jj) (s6.regR y2Reg) ∈ T.region := by
          rw [hs6_22, hs6_ar, hs6_y2]
          intro jj hjj
          have hj_lt := hjj.trans_le (hj4_le.trans hj1_le)
          exact (h2_valid jj hj_lt).2 (c2 jj) ⟨le_refl _, (h2_valid jj hj_lt).1⟩
        have hc_mono_s6 : ∀ j₁ j₂, j₁ < j₂ → j₂ < s6.regN 22 →
            s6.arrR in2L j₁ < s6.arrR in2L j₂ := by
          rw [hs6_22, hs6_ar]
          exact fun j₁ j₂ h12 h2 ↦ h2_c_mono j₁ j₂ h12 (h2.trans_le (hj4_le.trans hj1_le))
        obtain ⟨s7, t_lt, he_lt, hj7_le, hk7_le, hm7_ge, hlt_ge, hlt_end, hxs7_ge,
          hkeep7, hs_em7, hord_em7, hcomp_em7, hN7, hR7, hAR7, hHR7, hAN7, hH71, hH72, ht_lt_bd⟩ :=
          exec_hhLeftScanLoop T y1Reg y2Reg in2L base1Reg base2Reg swapEmit out1 out2 outCntReg
            hy1R hy2R hb1R hb2R houtCR houtC0 houtC_b1 houtC_b2 hout12 s6 hT6
            (by rw [hs6_16]; exact hk5_le.trans hk1_le) (by simp [s6])
            (by rw [hs6_16, hs6_ai]; exact hk5_all) (by rw [hs6_16, hs6_ai]; exact hk5_lt)
            (by rw [hs6_ai, hs6_y1]
                exact (h1_valid i (by omega)).2 (a1 i) ⟨le_refl _, (h1_valid i (by omega)).1⟩)
            hc_lt_s6 hc_reg_s6 hc_mono_s6
        simp only [hs6_18, hs6_22, hs6_16, hs6_b1, hs6_b2, hs6_m, hs6_y1, hs6_y2, hs6_ai, hs6_sl,
          hs6_ar] at hj7_le hk7_le hm7_ge hlt_ge hlt_end hxs7_ge hkeep7 hs_em7 hord_em7 hcomp_em7
        simp only [hs6_22, hs6_16] at ht_lt_bd
        -- Step 8: `rem := rem - 1` (`= i`).
        let s8 := s7.writeRegN 21 i
        have hs7_21 : s7.regN 21 = rem := by
          rw [hN7 21 (by decide) (by decide) (by decide) (by decide) (by omega)]
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (21 : Fin 32) ≠ 17), hN5 21 (by decide),
            hN4 21 (by decide), s3,
            RealRAMState.writeRegN_regN_ne _ (by decide : (21 : Fin 32) ≠ 20), hN2 21 (by decide)]
          rfl
        have he8 : Exec (b := false) (.setN 21 (.sub (.reg 21) (.const 1))) s7 s8 4 := by
          have hv : evalN (.sub (.reg 21) (.const 1)) s7 = i := by simp [evalN, hs7_21, i]
          dsimp only [s8]; rw [← hv]; exact .setN _ _ _
        have hs8_20 : s8.regN 20 = ti := by
          simp only [s8, RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 21)]
          rw [hN7 20 (by decide) (by decide) (by decide) (by decide) (by omega)]
          simp only [s6, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 17), hN5 20 (by decide),
            hN4 20 (by decide), s3, RealRAMState.writeRegN_regN_self]
        have hs8_m : s8.regN outCntReg = s7.regN outCntReg := by
          simp [s8, show outCntReg ≠ 21 by omega]
        have hkeep_s8_m0 : ∀ r < m_0, s8.arrN out1 r = σ.arrN out1 r ∧
            s8.arrN out2 r = σ.arrN out2 r := fun r hr ↦ by
          have h1 := hkeep7 r hr
          simp only [s8, RealRAMState.writeRegN_arrN, s6, RealRAMState.writeRegR_arrN, hAN5, hAN4,
            s3, hAN2, s1] at h1 ⊢
          exact h1
        have hlt_vis_iff : ∀ jj, s7.regN 22 ≤ jj → jj < s4.regN 22 →
            (vis i jj ↔ T.Visible (mkPt (a1 i) y1) (mkPt (c2 jj) y2)) ∧ d2 jj < a1 i := by
          intro jj h1 h2
          have hj_lt : jj < cnt2 := h2.trans_le (hj4_le.trans hj1_le)
          have hda : d2 jj < a1 i := hd_lt_s6 jj h2
          exact ⟨horiz_horiz_visible_left (h1_valid i (by omega)).1 (h2_valid jj hj_lt).1 hy hda
              (h1_valid i (by omega)).2 (h2_valid jj hj_lt).2, hda⟩
        have hs8_21 : s8.regN 21 = i := rfl
        have hs8_22 : s8.regN 22 = s7.regN 22 :=
          RealRAMState.writeRegN_regN_ne s7 (by decide) i
        have hs8_16 : s8.regN 16 = s7.regN 16 :=
          RealRAMState.writeRegN_regN_ne s7 (by decide) i
        have hi_lt_rem : i < rem := Nat.sub_lt hrem_pos Nat.one_pos
        have hi_lt_c1 : i < cnt1 := hi_lt_rem.trans_le hrem_le
        have hj7_le_c2 : s7.regN 22 ≤ cnt2 := hj7_le.trans (hj4_le.trans hj1_le)
        have hk7_le_m : s7.regN 16 ≤ T.m + 1 := hk7_le.trans (hk5_le.trans hk1_le)
        refine ⟨s8, _,
          .seq he1a (.seq he1b (.seq he_t (.seq he3a (.seq he3b (.seq he_j1 (.seq he_k
            (.seq he6a (.seq he6b (.seq he_lt he8))))))))),
          ⟨hs8_21 ▸ hi_lt_c1.le, hs8_22 ▸ hj7_le_c2, hs8_20 ▸ hti_lt.le,
            hs8_16 ▸ hk7_le_m, hs8_m ▸ hm_ge.trans hm7_ge,
            fun h ↦ absurd (hs8_21 ▸ h) hi_lt_c1.ne,
            fun _ ↦ ⟨hs8_20 ▸ hti_lt, hs8_20 ▸ hs8_21 ▸ htiL, hs8_20 ▸ hs8_21 ▸ htiR,
              fun jj hj1 hj2 ↦ by
                rw [hs8_22] at hj1; rw [hs8_20]
                by_cases h1 : jj < s4.regN 22
                · exact hlt_ge jj hj1 h1
                · by_cases h2 : jj < j1_0
                  · have ha_d := hj4_all jj (not_lt.mp h1) h2
                    obtain ⟨u, hu_lt, huL, huR⟩ := h2_comp jj hj2
                    have hti_le_u : ti ≤ u := by
                      by_contra hlt; push Not at hlt; linarith [hs_lt u ti hlt hti_lt]
                    rcases eq_or_lt_of_le hti_le_u with rfl | hlt
                    · exact huL
                    · linarith [hsup_bnd ti hti_lt, hs_lt ti u hlt hu_lt]
                  · by_cases hr_top : rem = cnt1
                    · dsimp only [j1_0] at h2; rw [(htop hr_top).2.1] at h2; exact (h2 hj2).elim
                    · obtain ⟨htp_lt, htpL, htpR, hcp, _, _⟩ :=
                        hlt_top (lt_of_le_of_ne hrem_le hr_top)
                      have htlt := h1_comp_lt i rem hi_lt_rem (lt_of_le_of_ne hrem_le hr_top)
                        ti t1_0 hti_lt htp_lt htiL htiR htpL htpR
                      linarith [hcp jj (not_lt.mp h2) hj2, hs_lt ti t1_0 htlt htp_lt,
                        hsup_bnd ti hti_lt],
              fun hpos7 ↦ by rw [hs8_22] at hpos7 ⊢; rw [hs8_20]; exact hlt_end hpos7,
              fun r hr ↦ by
                rw [hs8_16] at hr; rw [hs8_20]
                exact (le_min htiL (le_refl _)).trans (hxs7_ge r hr)⟩,
            fun r hr1 hr2 ↦ by
              rw [hs8_m] at hr2
              by_cases hlt0 : r < m_0
              · rw [(hkeep_s8_m0 r hlt0).1, (hkeep_s8_m0 r hlt0).2]
                obtain ⟨i', hi1, hi2, j', hj', hda, heq, hv⟩ := hs_em r hr1 hlt0
                exact ⟨i', hi_lt_rem.le.trans hi1, hi2, j', hj', hda, heq, hv⟩
              · obtain ⟨jj, hj1, hj2, heq, hv⟩ := hs_em7 r (not_lt.mp hlt0) hr2
                obtain ⟨hiff, hda⟩ := hlt_vis_iff jj hj1 hj2
                exact ⟨i, le_refl i, hi_lt_c1, jj, hj2.trans_le (hj4_le.trans hj1_le), hda,
                  heq, hiff.mpr hv⟩,
            fun r₁ r₂ hr1 h12 hr2 ↦ by
              rw [hs8_m] at hr2
              by_cases h2_0 : r₂ < m_0
              · have h1_0 : r₁ < m_0 := h12.trans h2_0
                rw [(hkeep_s8_m0 r₁ h1_0).1, (hkeep_s8_m0 r₁ h1_0).2,
                  (hkeep_s8_m0 r₂ h2_0).1, (hkeep_s8_m0 r₂ h2_0).2]
                obtain ⟨i₁, i₂, j₁, j₂, a1', a2', b1', b2', c, d, o, e1, e2⟩ :=
                  hord_em r₁ r₂ hr1 h12 h2_0
                exact ⟨i₁, i₂, j₁, j₂, hi_lt_rem.le.trans a1', a2',
                  hi_lt_rem.le.trans b1', b2', c, d, o, e1, e2⟩
              · by_cases h1_0 : r₁ < m_0
                · rw [(hkeep_s8_m0 r₁ h1_0).1, (hkeep_s8_m0 r₁ h1_0).2]
                  obtain ⟨i₁, hi1, hi2, j₁, hj1, _, e1, _⟩ := hs_em r₁ hr1 h1_0
                  obtain ⟨j₂, _, hj2, e2, _⟩ := hs_em7 r₂ (not_lt.mp h2_0) hr2
                  exact ⟨i₁, i, j₁, j₂, hi_lt_rem.le.trans hi1, hi2, le_refl i, hi_lt_c1,
                    hj1, hj2.trans_le (hj4_le.trans hj1_le), Or.inl (hi_lt_rem.trans_le hi1),
                    e1, e2⟩
                · obtain ⟨j₁, j₂, _, hltj, hj1, e1, e2⟩ := hord_em7 r₁ r₂ (not_lt.mp h1_0) h12 hr2
                  exact ⟨i, i, j₁, j₂, le_refl i, hi_lt_c1, le_refl i, hi_lt_c1,
                    hj1.trans_le (hj4_le.trans hj1_le),
                    hltj.trans (hj1.trans_le (hj4_le.trans hj1_le)),
                    Or.inr ⟨rfl, hltj⟩, e1, e2⟩,
            fun i' hi1 hi2 j' hj' hda hv ↦ by
              rw [hs8_21] at hi1; rw [hs8_m]
              by_cases heq_i : i' = i
              · subst heq_i
                obtain ⟨tc, htc_lt, htc1L, htc1R, htc2L, htc2R⟩ := hvis_comp i hi2 j' hj' hv
                have htc_eq : tc = ti :=
                  sup_comp_unique hsup_bnd hsup_sep htc_lt hti_lt
                    htc1L ((h1_valid i hi2).1.trans htc1R) htiL ((h1_valid i hi2).1.trans htiR)
                rw [htc_eq] at htc2L htc2R
                have hj'_lt4 : j' < s4.regN 22 := by
                  by_contra hge4; push Not at hge4
                  by_cases hlt0 : j' < j1_0
                  · linarith [hj4_all j' hge4 hlt0]
                  · by_cases hr_top : rem = cnt1
                    · dsimp only [j1_0] at hlt0; rw [(htop hr_top).2.1] at hlt0
                      exact (hlt0 hj').elim
                    · obtain ⟨htp_lt, htpL, htpR, hcp, _, _⟩ :=
                        hlt_top (lt_of_le_of_ne hrem_le hr_top)
                      have htlt := h1_comp_lt i rem hi_lt_rem (lt_of_le_of_ne hrem_le hr_top)
                        ti t1_0 hti_lt htp_lt htiL htiR htpL htpR
                      linarith [hcp j' (not_lt.mp hlt0) hj', hs_lt ti t1_0 htlt htp_lt,
                        (h2_valid j' hj').1]
                have hj'_ge7 : s7.regN 22 ≤ j' := by
                  by_contra hlt7; push Not at hlt7
                  have hpos7 : 0 < s7.regN 22 := Nat.zero_lt_of_lt hlt7
                  by_cases heq : j' = s7.regN 22 - 1
                  · rw [heq] at htc2L; linarith [hlt_end hpos7]
                  · linarith [h2_c_mono j' (s7.regN 22 - 1) (by omega)
                      ((Nat.sub_lt hpos7 Nat.one_pos).trans_le hj7_le_c2), hlt_end hpos7]
                obtain ⟨hiff, _⟩ := hlt_vis_iff j' hj'_ge7 hj'_lt4
                obtain ⟨r, hr1, hr2, heq⟩ := hcomp_em7 j' hj'_ge7 hj'_lt4 (hiff.mp hv)
                exact ⟨r, hm_ge.trans hr1, hr2, heq⟩
              · obtain ⟨r, hr1, hr2, heq⟩ :=
                  hcomp_em i' (Nat.le_of_pred_lt (lt_of_le_of_ne hi1 (Ne.symm heq_i))) hi2 j' hj'
                    hda hv
                exact ⟨r, hr1, hr2.trans_le hm7_ge,
                  by rw [(hkeep_s8_m0 r hr2).1, (hkeep_s8_m0 r hr2).2]; exact heq⟩,
            -- Frame at `s8`:
            ⟨fun r hr hne ↦ by
              simp only [s8, RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 21)]
              rw [hN7 r (by omega) (by omega) (by omega) (by omega) hne]
              simp only [s6, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 17), hN5 r (by omega),
                hN4 r (by omega), s3, RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 20),
                hN2 r (by omega), s1, RealRAMState.writeRegN_regN_ne _ (by omega : r ≠ 18)]
              exact hF.1 r hr hne,
              fun r hr ↦ by
                simp only [s8, RealRAMState.writeRegN_regR]
                rw [hR7 r (by omega) (by omega) (by omega)]
                simp only [s6, RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 16),
                  RealRAMState.writeRegN_regR, hR5, hR4, s3,
                  RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 20), hR2, s1,
                  RealRAMState.writeRegR_regR_ne _ (by omega : r ≠ 19), hF.2.1 r hr],
              hAR7.trans hs6_ar, hHR7.trans (hHR5.trans (hHR4.trans (hHR2.trans hF.2.2.2.1))),
              fun id h1 h2 ↦
                ⟨(hAN7 id h1 h2).1.trans (hAN5 ▸ hAN4 ▸ hAN2 ▸ (hF.2.2.2.2.1 id h1 h2).1),
                  (hAN7 id h1 h2).2.trans (hHN5 ▸ hHN4 ▸ hHN2 ▸ (hF.2.2.2.2.1 id h1 h2).2)⟩,
              fun r hr ↦ ⟨(hkeep_s8_m0 r (hr.trans_le hm_ge)).1.trans (hF.2.2.2.2.2.1 r hr).1,
                (hkeep_s8_m0 r (hr.trans_le hm_ge)).2.trans (hF.2.2.2.2.2.1 r hr).2⟩,
              by simp only [s8, RealRAMState.writeRegN_highN, hs8_m]
                 have h1 := hH71; simp only [s6, RealRAMState.writeRegR_highN,
                   RealRAMState.writeRegN_highN, hHN5, hHN4, s3, hHN2, s1] at h1
                 have h2 := hF.2.2.2.2.2.2.1; omega,
              by simp only [s8, RealRAMState.writeRegN_highN, hs8_m]
                 have h1 := hH72; simp only [s6, RealRAMState.writeRegR_highN,
                   RealRAMState.writeRegN_highN, hHN5, hHN4, s3, hHN2, s1] at h1
                 have h2 := hF.2.2.2.2.2.2.2; omega⟩⟩,
          by simp [s8, i]; omega, ?_⟩
        simp only [costB_nlt, costN, s8, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 21),
          RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 21),
          RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 21)]
        rw [show s7.regN 20 = ti from by simpa [s8] using hs8_20]
        rw [ht2_eq] at ht_t_bd ht2_le
        omega)
      s0 hPB_init
  obtain ⟨_, _, _, _, hm_ge, _, _, hs_em, hord_em, hcomp_em, hF⟩ := hPB_end
  have hrem0 : sEnd.regN 21 = 0 := by
    have : ¬ 0 < sEnd.regN 21 := by
      simp only [evalB_nlt, evalN] at hcfW; exact of_decide_eq_false hcfW
    omega
  refine ⟨sEnd, _, .seq he_i1 (.seq he_i2 (.seq he_i3 (.seq he_i4 heW))), hm_ge, hF.2.2.2.2.2.1,
    fun r hr1 hr2 ↦ by
      obtain ⟨i, _, hi, j, hj, hda, heq, hv⟩ := hs_em r hr1 hr2
      exact ⟨i, hi, j, hj, hda, heq, hv⟩,
    fun r₁ r₂ hr1 h12 hr2 ↦ by
      obtain ⟨i₁, i₂, j₁, j₂, _, h1, _, h2, h3, h4, ho, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 hr2
      exact ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ho, e1, e2⟩,
    fun i hi j hj hda hv ↦ hcomp_em i (by omega) hi j hj hda hv,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, ?_⟩
  simp only [costB_nlt, costN, s0, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (21 : Fin 32) ≠ 22),
    RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 22),
    RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 21),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 22),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 21),
    RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 20)] at htW
  omega

/-! ## Combined Exact Specification (`exec_horizHorizVisOrderedStmt`) -/

/-- Exact Hoare specification for `horizHorizVisOrderedStmt`: appends to `(arrN out1, arrN out2)`
starting at `m₀ = σ₀.regN outCntReg` exactly one entry `emitPairVal swapEmit b1 b2 i j` for each
mutually visible pair `(i, j)` between horizontal interval arrays `L₁` (at `y₁`) and `L₂` (at
`y₂ ≥ y₁`), with zero duplicates, at most `cnt2` new entries, and `≤ 180 * (cnt1 + cnt2 + supCnt +
T.m + 1) + 50` steps. -/
theorem exec_horizHorizVisOrderedStmt (T : Terrain) (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt1R : cnt1Reg.val < 16) (hcnt2R : cnt2Reg.val < 16) (hsupCR : supCntReg.val < 16)
    (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16) (houtCR : outCntReg.val < 16)
    (houtC0 : outCntReg ≠ 0) (houtC_c1 : outCntReg ≠ cnt1Reg) (houtC_c2 : outCntReg ≠ cnt2Reg)
    (houtC_sc : outCntReg ≠ supCntReg) (houtC_b1 : outCntReg ≠ base1Reg)
    (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hy : σ₀.regR y1Reg ≤ σ₀.regR y2Reg)
    (h1_valid : ∀ i < σ₀.regN cnt1Reg, σ₀.arrR in1L i ≤ σ₀.arrR in1R i ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i), mkPt x (σ₀.regR y1Reg) ∈ T.region)
    (h1_sep : ∀ i, i + 1 < σ₀.regN cnt1Reg → σ₀.arrR in1R i < σ₀.arrR in1L (i + 1))
    (h2_valid : ∀ j < σ₀.regN cnt2Reg, σ₀.arrR in2L j ≤ σ₀.arrR in2R j ∧
      ∀ x ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j), mkPt x (σ₀.regR y2Reg) ∈ T.region)
    (h2_sep : ∀ j, j + 1 < σ₀.regN cnt2Reg → σ₀.arrR in2R j < σ₀.arrR in2L (j + 1))
    (hsup_bnd : ∀ t < σ₀.regN supCntReg, σ₀.arrR supL t ≤ σ₀.arrR supR t)
    (hsup_sep : ∀ t, t + 1 < σ₀.regN supCntReg → σ₀.arrR supR t < σ₀.arrR supL (t + 1))
    (h1_comp : ∀ i < σ₀.regN cnt1Reg, ∃ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t)
    (h1_uniq : ∀ i₁ i₂, i₁ < σ₀.regN cnt1Reg → i₂ < σ₀.regN cnt1Reg → ∀ t < σ₀.regN supCntReg,
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₁ → σ₀.arrR in1R i₁ ≤ σ₀.arrR supR t →
      σ₀.arrR supL t ≤ σ₀.arrR in1L i₂ → σ₀.arrR in1R i₂ ≤ σ₀.arrR supR t → i₁ = i₂)
    (h2_comp : ∀ j < σ₀.regN cnt2Reg, ∃ u < σ₀.regN supCntReg,
      σ₀.arrR supL u ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR u)
    (hvis_comp : ∀ i < σ₀.regN cnt1Reg, ∀ j < σ₀.regN cnt2Reg,
      (∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
       ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
         T.Visible (mkPt t₁ (σ₀.regR y1Reg)) (mkPt t₂ (σ₀.regR y2Reg))) →
      ∃ t < σ₀.regN supCntReg,
        σ₀.arrR supL t ≤ σ₀.arrR in1L i ∧ σ₀.arrR in1R i ≤ σ₀.arrR supR t ∧
        σ₀.arrR supL t ≤ σ₀.arrR in2L j ∧ σ₀.arrR in2R j ≤ σ₀.arrR supR t) :
    let cnt1 := σ₀.regN cnt1Reg
    let cnt2 := σ₀.regN cnt2Reg
    let supCnt := σ₀.regN supCntReg
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m₀ := σ₀.regN outCntReg
    let y1 := σ₀.regR y1Reg
    let y2 := σ₀.regR y2Reg
    let vis := fun i j ↦
      ∃ t₁ ∈ Set.Icc (σ₀.arrR in1L i) (σ₀.arrR in1R i),
      ∃ t₂ ∈ Set.Icc (σ₀.arrR in2L j) (σ₀.arrR in2R j),
        T.Visible (mkPt t₁ y1) (mkPt t₂ y2)
    ∃ σ' t, Exec (horizHorizVisOrderedStmt y1Reg y2Reg in1L in1R in2L in2R supL supR
        cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg) σ₀ σ' t ∧
      m₀ ≤ σ'.regN outCntReg ∧
      σ'.regN outCntReg ≤ m₀ + cnt2 ∧
      (∀ r < m₀, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m₀ ≤ r → r < σ'.regN outCntReg →
        ∃ i < cnt1, ∃ j < cnt2,
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧ vis i j) ∧
      (∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        (σ'.arrN out1 r₁, σ'.arrN out2 r₁) ≠ (σ'.arrN out1 r₂, σ'.arrN out2 r₂)) ∧
      (∀ i < cnt1, ∀ j < cnt2, vis i j →
        ∃ r, m₀ ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j) ∧
      (∀ r : Fin 32, r.val < 16 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r.val < 16 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (m₀ + cnt2) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (m₀ + cnt2) ∧
      t ≤ 180 * (cnt1 + cnt2 + supCnt + T.m + 1) + 50 := by
  intro cnt1 cnt2 supCnt b1 b2 m₀ y1 y2 vis
  obtain ⟨sA, tA, heA, hmA_ge, hkeepA, hsA, hordA, hcompA,
    hNA, hRA, hARA, hHRA, hANA, hHA1, hHA2, htA⟩ :=
    exec_horizHorizPassAStmt T y1Reg y2Reg in1L in1R in2L in2R supL supR
      cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg
      hy1R hy2R hcnt1R hcnt2R hsupCR hb1R hb2R houtCR houtC0 houtC_c1 houtC_c2 houtC_sc
      houtC_b1 houtC_b2 hout12 σ₀ hT hy h1_valid h1_sep h2_valid h2_sep hsup_bnd hsup_sep
      h1_comp h1_uniq h2_comp hvis_comp
  have hTA : TerrainLoaded T sA :=
    ⟨by rw [hNA 0 (by decide) houtC0.symm]; exact hT.1,
      fun i ↦ by rw [hARA]; exact hT.2.1 i, fun i ↦ by rw [hARA]; exact hT.2.2 i⟩
  have hc1A : sA.regN cnt1Reg = cnt1 := hNA cnt1Reg hcnt1R houtC_c1.symm
  have hc2A : sA.regN cnt2Reg = cnt2 := hNA cnt2Reg hcnt2R houtC_c2.symm
  have hscA : sA.regN supCntReg = supCnt := hNA supCntReg hsupCR houtC_sc.symm
  have hb1A : sA.regN base1Reg = b1 := hNA base1Reg hb1R houtC_b1.symm
  have hb2A : sA.regN base2Reg = b2 := hNA base2Reg hb2R houtC_b2.symm
  have hy1A : sA.regR y1Reg = y1 := hRA y1Reg hy1R
  have hy2A : sA.regR y2Reg = y2 := hRA y2Reg hy2R
  obtain ⟨sB, tB, heB, hmB_ge, hkeepB, hsB, hordB, hcompB,
    hNB, hRB, hARB, hHRB, hANB, hHB1, hHB2, htB⟩ :=
    exec_horizHorizPassBStmt T y1Reg y2Reg in1L in1R in2L in2R supL supR
      cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg
      hy1R hy2R hcnt1R hcnt2R hsupCR hb1R hb2R houtCR houtC0
      houtC_b1 houtC_b2 hout12 sA hTA (by simpa [hy1A, hy2A] using hy)
      (by simpa [hc1A, hARA, hy1A] using h1_valid) (by simpa [hc1A, hARA] using h1_sep)
      (by simpa [hc2A, hARA, hy2A] using h2_valid) (by simpa [hc2A, hARA] using h2_sep)
      (by simpa [hscA, hARA] using hsup_bnd) (by simpa [hscA, hARA] using hsup_sep)
      (by simpa [hc1A, hscA, hARA] using h1_comp) (by simpa [hc1A, hscA, hARA] using h1_uniq)
      (by simpa [hc2A, hscA, hARA] using h2_comp)
      (by simpa [hc1A, hc2A, hscA, hARA, hy1A, hy2A] using hvis_comp)
  simp only [hc1A, hc2A, hscA, hb1A, hb2A, hy1A, hy2A, hARA] at hsB hordB hcompB htB
  let m₁ := sA.regN outCntReg
  have hsound_all : ∀ r, m₀ ≤ r → r < sB.regN outCntReg →
      ∃ i < cnt1, ∃ j < cnt2,
        (sB.arrN out1 r, sB.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧ vis i j := by
    intro r hr1 hr2
    by_cases hlt : r < m₁
    · rw [(hkeepB r hlt).1, (hkeepB r hlt).2]
      obtain ⟨i, hi, j, hj, _, heq, hv⟩ := hsA r hr1 hlt
      exact ⟨i, hi, j, hj, heq, hv⟩
    · obtain ⟨i, hi, j, hj, _, heq, hv⟩ := hsB r (not_lt.mp hlt) hr2
      exact ⟨i, hi, j, hj, heq, hv⟩
  have hnodup_all : ∀ r₁ r₂, m₀ ≤ r₁ → r₁ < r₂ → r₂ < sB.regN outCntReg →
      (sB.arrN out1 r₁, sB.arrN out2 r₁) ≠ (sB.arrN out1 r₂, sB.arrN out2 r₂) := by
    intro r₁ r₂ hr1 h12 hr2 heq
    by_cases h2 : r₂ < m₁
    · have h1 : r₁ < m₁ := h12.trans h2
      rw [(hkeepB r₁ h1).1, (hkeepB r₁ h1).2, (hkeepB r₂ h2).1, (hkeepB r₂ h2).2] at heq
      obtain ⟨i₁, i₂, j₁, j₂, _, _, _, _, ho, e1, e2⟩ := hordA r₁ r₂ hr1 h12 h2
      rw [e1, e2] at heq; obtain ⟨hi, hj⟩ := emitPairVal_inj swapEmit b1 b2 i₁ j₁ i₂ j₂ heq
      rcases ho with h | ⟨_, h⟩ <;> omega
    · by_cases h1 : r₁ < m₁
      · rw [(hkeepB r₁ h1).1, (hkeepB r₁ h1).2] at heq
        obtain ⟨i₁, _, j₁, _, had1, e1, _⟩ := hsA r₁ hr1 h1
        obtain ⟨i₂, _, j₂, _, hda2, e2, _⟩ := hsB r₂ (not_lt.mp h2) hr2
        rw [e1, e2] at heq; obtain ⟨rfl, rfl⟩ := emitPairVal_inj swapEmit b1 b2 i₁ j₁ i₂ j₂ heq
        linarith
      · obtain ⟨i₁, i₂, j₁, j₂, _, _, _, _, ho, e1, e2⟩ := hordB r₁ r₂ (not_lt.mp h1) h12 hr2
        rw [e1, e2] at heq; obtain ⟨hi, hj⟩ := emitPairVal_inj swapEmit b1 b2 i₁ j₁ i₂ j₂ heq
        rcases ho with h | ⟨_, h⟩ <;> omega
  -- Each `j < cnt2` lies in a unique `C[u]`, holding at most one `i < cnt1`, so `≤ cnt2` pairs.
  have hcnt_bd : sB.regN outCntReg ≤ m₀ + cnt2 := by
    let k := sB.regN outCntReg - m₀
    let g : Fin k → Fin cnt2 := fun r ↦
      ⟨(hsound_all (m₀ + r.val) (Nat.le_add_right _ _) (by omega)).choose_spec.2.choose,
        (hsound_all (m₀ + r.val) (Nat.le_add_right _ _) (by omega)).choose_spec.2.choose_spec.1⟩
    have hinj : Function.Injective g := by
      intro r₁ r₂ hEq
      have h1 := (hsound_all (m₀ + r₁.val) (Nat.le_add_right _ _) (by omega)).choose_spec
      have h2 := (hsound_all (m₀ + r₂.val) (Nat.le_add_right _ _) (by omega)).choose_spec
      let i₁ := (hsound_all (m₀ + r₁.val) (Nat.le_add_right _ _) (by omega)).choose
      let j₁ := h1.2.choose
      let i₂ := (hsound_all (m₀ + r₂.val) (Nat.le_add_right _ _) (by omega)).choose
      let j₂ := h2.2.choose
      have hj_eq : j₁ = j₂ := congrArg Fin.val hEq
      obtain ⟨t₁, ht1, h1a, h1b, h1c, h1d⟩ :=
        hvis_comp i₁ h1.1 j₁ h1.2.choose_spec.1 h1.2.choose_spec.2.2
      obtain ⟨t₂, ht2, h2a, h2b, h2c, h2d⟩ :=
        hvis_comp i₂ h2.1 j₂ h2.2.choose_spec.1 h2.2.choose_spec.2.2
      rw [← hj_eq] at h2c h2d
      have ht_eq : t₁ = t₂ :=
        sup_comp_unique hsup_bnd hsup_sep ht1 ht2 h1c ((h2_valid j₁ h1.2.choose_spec.1).1.trans h1d)
          h2c ((h2_valid j₁ h1.2.choose_spec.1).1.trans h2d)
      subst ht_eq
      have hi_eq : i₁ = i₂ := h1_uniq i₁ i₂ h1.1 h2.1 t₁ ht1 h1a h1b h2a h2b
      have hpair : (sB.arrN out1 (m₀ + r₁.val), sB.arrN out2 (m₀ + r₁.val)) =
          (sB.arrN out1 (m₀ + r₂.val), sB.arrN out2 (m₀ + r₂.val)) := by
        rw [h1.2.choose_spec.2.1, h2.2.choose_spec.2.1]
        change emitPairVal swapEmit b1 b2 i₁ j₁ = emitPairVal swapEmit b1 b2 i₂ j₂
        rw [hi_eq, hj_eq]
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact hnodup_all (m₀ + r₁.val) (m₀ + r₂.val) (Nat.le_add_right _ _) (by omega)
          (by omega) hpair
      · exact hnodup_all (m₀ + r₂.val) (m₀ + r₁.val) (Nat.le_add_right _ _) (by omega)
          (by omega) hpair.symm
    have hcard : k ≤ cnt2 := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hinj
    omega
  have hcomp_all : ∀ i < cnt1, ∀ j < cnt2, vis i j →
      ∃ r, m₀ ≤ r ∧ r < sB.regN outCntReg ∧
        (sB.arrN out1 r, sB.arrN out2 r) = emitPairVal swapEmit b1 b2 i j := by
    intro i hi j hj hv
    by_cases had : σ₀.arrR in1L i ≤ σ₀.arrR in2R j
    · obtain ⟨r, hr1, hr2, heq⟩ := hcompA i hi j hj had hv
      exact ⟨r, hr1, hr2.trans_le hmB_ge, by rw [(hkeepB r hr2).1, (hkeepB r hr2).2]; exact heq⟩
    · obtain ⟨r, hr1, hr2, heq⟩ := hcompB i hi j hj (not_le.mp had) hv
      exact ⟨r, hmA_ge.trans hr1, hr2, heq⟩
  refine ⟨sB, tA + tB, .seq heA heB, hmA_ge.trans hmB_ge, hcnt_bd,
    fun r hr ↦ ⟨(hkeepB r (hr.trans_le hmA_ge)).1.trans (hkeepA r hr).1,
      (hkeepB r (hr.trans_le hmA_ge)).2.trans (hkeepA r hr).2⟩,
    hsound_all, hnodup_all, hcomp_all,
    fun r hr hne ↦ (hNB r hr hne).trans (hNA r hr hne),
    fun r hr ↦ (hRB r hr).trans (hRA r hr),
    hARB.trans hARA, hHRB.trans hHRA,
    fun id h1 h2 ↦ ⟨(hANB id h1 h2).1.trans (hANA id h1 h2).1,
      (hANB id h1 h2).2.trans (hANA id h1 h2).2⟩,
    by omega, by omega, by omega⟩

end Papers.arxiv_2206_02396
