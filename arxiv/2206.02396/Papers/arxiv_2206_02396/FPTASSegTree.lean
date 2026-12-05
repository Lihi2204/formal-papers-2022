module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASSegTreeQuery

import Mathlib.Data.Nat.Log

/-!
# Static Lower-Hull Segment Tree Visibility & Pairwise Visibility Queries

This module implements and verifies the `O(log² n)` Real-RAM (`Stmt false`) segment-tree
visibility query (`segTreeVisStmt`) and `O(k² log² n)` pairwise visibility test
(`pairwiseVisStmt`) over the dyadic lower-hull segment tree built by `FPTASSegTreeBuild`.

## Main definitions

* `Papers.arxiv_2206_02396.segTreeVisStmt`,
  `Papers.arxiv_2206_02396.pairwiseVisStmt`.

## Main results

* `Papers.arxiv_2206_02396.exec_segTreeVisStmt`,
  `Papers.arxiv_2206_02396.exec_pairwiseVisStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-- Decide `T.Visible p q` for `p = (regR 10, regR 11) ∈ T.region` and
`q = (regR 12, regR 13) ∈ T.region` into `regN 22` (`1` iff visible, `0` iff blocked) in
`O((clog 2 N + 1)^2)` steps and `0` array writes.
Touches ONLY `regN 18, 19, 22..29` and `regR 15..18`. -/
@[expose] def segTreeVisStmt : Stmt false :=
  seqList [
    .ite (.rle (.reg 10) (.reg 12))
      (seqList [.setR 15 (.reg 10), .setR 16 (.reg 11), .setR 17 (.reg 12), .setR 18 (.reg 13)])
      (seqList [.setR 15 (.reg 12), .setR 16 (.reg 13), .setR 17 (.reg 10), .setR 18 (.reg 11)]),
    .setN 22 (.const 1),
    Stmt.ifThen (.rlt (.reg 15) (.reg 17)) (seqList [
      binSearchXStmt true 15 18,
      binSearchXStmt false 17 19,
      .setN 23 (.const 0),
      .setN 24 (.const 1),
      .whileLoop (.nlt (.reg 18) (.reg 19)) (seqList [
        Stmt.ifThen (.neq (.mod (.reg 18) (.const 2)) (.const 1)) (seqList [
          .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))),
          .setN 26 (.load 5 (.reg 25)),
          queryBlockStmt,
          .setN 18 (.add (.reg 18) (.const 1))
        ]),
        Stmt.ifThen (.neq (.mod (.reg 19) (.const 2)) (.const 1)) (seqList [
          .setN 19 (.sub (.reg 19) (.const 1)),
          .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))),
          .setN 26 (.load 5 (.reg 25)),
          queryBlockStmt
        ]),
        .setN 18 (.div (.reg 18) (.const 2)),
        .setN 19 (.div (.reg 19) (.const 2)),
        .setN 23 (.add (.reg 23) (.const 1)),
        .setN 24 (.mul (.reg 24) (.const 2))
      ])
    ])
  ]

/-- Correctness, frame preservation, and `O((clog 2 N + 1)^2)` step bound of `segTreeVisStmt`. -/
theorem exec_segTreeVisStmt (T : Terrain) (σ₀ : RealRAMState)
    (hST : SegTreeInv T σ₀)
    (hp_reg : mkPt (σ₀.regR 10) (σ₀.regR 11) ∈ T.region)
    (hq_reg : mkPt (σ₀.regR 12) (σ₀.regR 13) ∈ T.region) :
    let p := mkPt (σ₀.regR 10) (σ₀.regR 11)
    let q := mkPt (σ₀.regR 12) (σ₀.regR 13)
    ∃ σ' steps, Exec segTreeVisStmt σ₀ σ' steps ∧
      (σ'.regN 22 = 1 ↔ T.Visible p q) ∧
      (σ'.regN 22 = 0 ∨ σ'.regN 22 = 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r.val < 18 ∨ r = 20 ∨ r = 21 ∨ 30 ≤ r.val → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 500 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 150 := by
  intro p q
  rcases hST with ⟨hT, hN, hL, hblks⟩
  set N := T.m + 1; set L := Nat.clog 2 N
  -- Step 1: orient `(p', q')` with `p' 0 ≤ q' 0` in `regR 15..18`.
  have horient : ∃ s0 s1, Exec (b := false)
      (.ite (.rle (.reg 10) (.reg 12))
          (seqList [.setR 15 (.reg 10), .setR 16 (.reg 11),
            .setR 17 (.reg 12), .setR 18 (.reg 13)])
          (seqList [.setR 15 (.reg 12), .setR 16 (.reg 13),
            .setR 17 (.reg 10), .setR 18 (.reg 11)]))
        σ₀ s0 12 ∧
      Exec (b := false) (.setN 22 (.const 1)) s0 s1 2 ∧
      s1.regN 22 = 1 ∧
      s1.arrR = σ₀.arrR ∧ s1.arrN = σ₀.arrN ∧ s1.highR = σ₀.highR ∧ s1.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → s1.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 22 → s1.regN r = σ₀.regN r) ∧
      s1.regR 15 ≤ s1.regR 17 ∧
      mkPt (s1.regR 15) (s1.regR 16) ∈ T.region ∧
      mkPt (s1.regR 17) (s1.regR 18) ∈ T.region ∧
      (T.Visible (mkPt (s1.regR 15) (s1.regR 16)) (mkPt (s1.regR 17) (s1.regR 18)) ↔
        T.Visible p q) := by
    by_cases hle : σ₀.regR 10 ≤ σ₀.regR 12
    · have hct : evalB (.rle (.reg 10) (.reg 12)) σ₀ = true := by simp [evalR, hle]
      let sa := ((((σ₀.writeRegR 15 (σ₀.regR 10)).writeRegR 16 (σ₀.regR 11)).writeRegR
        17 (σ₀.regR 12)).writeRegR 18 (σ₀.regR 13))
      let s1 := sa.writeRegN 22 1
      have hea : Exec (b := false)
          (seqList [.setR 15 (.reg 10), .setR 16 (.reg 11), .setR 17 (.reg 12),
            .setR 18 (.reg 13)]) σ₀ sa 8 :=
        .seq (.setR _ _ _) (.seq (.setR _ _ _) (.seq (.setR _ _ _) (.setR _ _ _)))
      refine ⟨sa, s1, .iteTrue hct hea, .setN _ _ _, by simp [s1],
        rfl, rfl, rfl, rfl,
        fun r h15 h16 h17 h18 ↦ by simp [s1, sa, h15, h16, h17, h18],
        fun r h22 ↦ by simp [s1, sa, h22], by simp [s1, sa, hle],
        by simpa [s1, sa] using hp_reg, by simpa [s1, sa] using hq_reg, by simp [s1, sa, p, q]⟩
    · have hcf : evalB (.rle (.reg 10) (.reg 12)) σ₀ = false := by simp [evalR, hle]
      let sa := ((((σ₀.writeRegR 15 (σ₀.regR 12)).writeRegR 16 (σ₀.regR 13)).writeRegR
        17 (σ₀.regR 10)).writeRegR 18 (σ₀.regR 11))
      let s1 := sa.writeRegN 22 1
      have hea : Exec (b := false)
          (seqList [.setR 15 (.reg 12), .setR 16 (.reg 13), .setR 17 (.reg 10),
            .setR 18 (.reg 11)]) σ₀ sa 8 :=
        .seq (.setR _ _ _) (.seq (.setR _ _ _) (.seq (.setR _ _ _) (.setR _ _ _)))
      refine ⟨sa, s1, .iteFalse hcf hea, .setN _ _ _, by simp [s1],
        rfl, rfl, rfl, rfl,
        fun r h15 h16 h17 h18 ↦ by simp [s1, sa, h15, h16, h17, h18],
        fun r h22 ↦ by simp [s1, sa, h22], by simp [s1, sa]; linarith,
        by simpa [s1, sa] using hq_reg, by simpa [s1, sa] using hp_reg,
        by simp only [s1, sa, RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 18),
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 17),
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16),
            RealRAMState.writeRegR_regR_ne _ (by decide : (16 : Fin 32) ≠ 18),
            RealRAMState.writeRegR_regR_ne _ (by decide : (16 : Fin 32) ≠ 17),
            RealRAMState.writeRegR_regR_ne _ (by decide : (17 : Fin 32) ≠ 18)]
           exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩⟩
  obtain ⟨s0, s1, he1a, he1b, h22_1, hAR1, hAN1, hHR1, hHN1, hRR1, hRN1, hle1, hp1, hq1,
    Hvis_iff⟩ := horient
  set p' := mkPt (s1.regR 15) (s1.regR 16)
  set q' := mkPt (s1.regR 17) (s1.regR 18)
  by_cases hlt_x : s1.regR 15 < s1.regR 17
  · have hct : evalB (.rlt (.reg 15) (.reg 17)) s1 = true := by simp [evalR, hlt_x]
    have hT1 : TerrainLoaded T s1 := ⟨by rw [hRN1 0 (by decide), hT.1],
      by rw [hAR1]; exact hT.2.1, by rw [hAR1]; exact hT.2.2⟩
    have hN1 : s1.regN 2 = N := by rw [hRN1 2 (by decide), hN]
    obtain ⟨s2, t_bsL, he_bsL, hjL_le, hjL_lt, hjL_ge, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2,
      ht_bsL⟩ := exec_binSearchXStmt T true 15 18 s1 hT1 hN1
    have hT2 : TerrainLoaded T s2 := ⟨by rw [hRN2 0 (by decide) (by decide) (by decide) (by decide),
        hT1.1], by rw [hAR2]; exact hT1.2.1, by rw [hAR2]; exact hT1.2.2⟩
    have hN2 : s2.regN 2 = N := by rw [hRN2 2 (by decide) (by decide) (by decide) (by decide), hN1]
    obtain ⟨s3, t_bsR, he_bsR, hjR_le, hjR_lt, hjR_ge, hAR3, hAN3, hHR3, hHN3, hRR3, hRN3,
      ht_bsR⟩ := exec_binSearchXStmt T false 17 19 s2 hT2 hN2
    set jL := s2.regN 18; set jR := s3.regN 19
    have h18_3 : s3.regN 18 = jL := hRN3 18 (by decide) (by decide) (by decide) (by decide)
    have hRange_iff : ∀ j : Fin N, (p' 0 < T.xs j ∧ T.xs j < q' 0) ↔
        (jL ≤ j.val ∧ j.val < jR) := by
      intro j
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          have := hjL_lt j hlt; simp only [↓reduceIte] at this
          simp only [p', mkPt_zero] at h1; linarith
        · by_contra hge; push Not at hge
          have := hjR_ge j hge; simp only [Bool.false_eq_true, ↓reduceIte, hRR2] at this
          simp only [q', mkPt_zero] at h2; linarith
      · rintro ⟨h1, h2⟩
        have ha := hjL_ge j h1; simp only [↓reduceIte] at ha
        have hb := hjR_lt j h2; simp only [Bool.false_eq_true, ↓reduceIte, hRR2] at hb
        exact ⟨by simpa [p'] using ha, by simpa [q'] using hb⟩
    -- Initialize `lev = 0, step = 1` and run dyadic range loop:
    let s4a := s3.writeRegN 23 0
    let s4 := s4a.writeRegN 24 1
    have he4a : Exec (b := false) (.setN 23 (.const 0)) s3 s4a 2 := .setN _ _ _
    have he4b : Exec (b := false) (.setN 24 (.const 1)) s4a s4 2 := .setN _ _ _
    let LoopInv : RealRAMState → Prop := fun σ ↦
      σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
      σ.regR = s1.regR ∧
      (∀ r : Fin 32, r.val < 18 ∨ r = 20 ∨ r = 21 ∨ 30 ≤ r.val → σ.regN r = σ₀.regN r) ∧
      σ.regN 23 ≤ L + 1 ∧ σ.regN 24 = 2 ^ σ.regN 23 ∧
      σ.regN 18 * σ.regN 24 ≤ N ∧ σ.regN 19 * σ.regN 24 ≤ N + σ.regN 24 - 1 ∧
      jL ≤ σ.regN 18 * σ.regN 24 ∧
      (σ.regN 18 < σ.regN 19 → σ.regN 19 * σ.regN 24 ≤ jR) ∧
      (σ.regN 22 = 0 ∨ σ.regN 22 = 1) ∧
      ((σ.regN 22 = 1 ∧ ∀ j : Fin N,
          σ.regN 18 * σ.regN 24 ≤ j.val → j.val < σ.regN 19 * σ.regN 24 →
          0 ≤ cross2 p' q' (T.upperVertex j)) ↔
        ∀ j : Fin N, jL ≤ j.val → j.val < jR → 0 ≤ cross2 p' q' (T.upperVertex j))
    let Bper : ℕ := 140 * (L + 1) + 315
    have hdyadic := exec_while_potential (b := false) (c := .nlt (.reg 18) (.reg 19))
      (body := seqList [
        Stmt.ifThen (.neq (.mod (.reg 18) (.const 2)) (.const 1)) (seqList [
          .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))),
          .setN 26 (.load 5 (.reg 25)),
          queryBlockStmt,
          .setN 18 (.add (.reg 18) (.const 1))
        ]),
        Stmt.ifThen (.neq (.mod (.reg 19) (.const 2)) (.const 1)) (seqList [
          .setN 19 (.sub (.reg 19) (.const 1)),
          .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))),
          .setN 26 (.load 5 (.reg 25)),
          queryBlockStmt
        ]),
        .setN 18 (.div (.reg 18) (.const 2)),
        .setN 19 (.div (.reg 19) (.const 2)),
        .setN 23 (.add (.reg 23) (.const 1)),
        .setN 24 (.mul (.reg 24) (.const 2))
      ]) LoopInv (fun σ ↦ L + 1 - σ.regN 23) (fun σ ↦ Bper * (L + 1 - σ.regN 23))
      (fun σ hI hg ↦ by
        rcases hI with ⟨hAR, hAN, hHR, hHN, hRR, hRN, hlev_le1, hstep_eq, hlN, hrN, hl_jL, hr_jR,
          h22_01, hiff⟩
        set lev := σ.regN 23; set step := 2 ^ lev
        set l0 := σ.regN 18; set r0 := σ.regN 19
        have hl_lt_r : l0 < r0 := of_decide_eq_true hg
        have hr_jR' : r0 * step ≤ jR := by rw [← hstep_eq]; exact hr_jR hl_lt_r
        have hl_lt_N : l0 * step < N := by
          have h1 : l0 + 1 ≤ r0 := hl_lt_r
          have h2 : l0 * step + step = (l0 + 1) * step := by ring
          have h3 : (l0 + 1) * step ≤ r0 * step := Nat.mul_le_mul_right step h1
          have h4 : 0 < step := Nat.two_pow_pos lev
          omega
        have hN_le_pow : N ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) N
        have hlev_leL : lev ≤ L := by
          by_contra hgt; push Not at hgt
          have heq : lev = L + 1 := by omega
          have hpow_ge : 2 * N ≤ step := by
            dsimp only [step]; rw [heq, pow_succ]; omega
          have h1 : step ≤ r0 * step := Nat.le_mul_of_pos_left step (by omega)
          omega
        have hTσ : TerrainLoaded T σ := ⟨by rw [hRN 0 (by decide), hT.1],
          by rw [hAR]; exact hT.2.1, by rw [hAR]; exact hT.2.2⟩
        have hNσ : σ.regN 2 = N := by rw [hRN 2 (by decide), hN]
        -- Left odd branch:
        have hLeft : ∃ σL tL, Exec (b := false)
            (Stmt.ifThen (.neq (.mod (.reg 18) (.const 2)) (.const 1)) (seqList [
              .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))),
              .setN 26 (.load 5 (.reg 25)),
              queryBlockStmt,
              .setN 18 (.add (.reg 18) (.const 1))
            ])) σ σL tL ∧
            tL ≤ 70 * (L + 1) + 145 ∧
            σL.regN 18 = l0 + l0 % 2 ∧ σL.regN 19 = r0 ∧
            σL.regN 23 = lev ∧ σL.regN 24 = step ∧
            σL.arrR = σ₀.arrR ∧ σL.arrN = σ₀.arrN ∧
            σL.highR = σ₀.highR ∧ σL.highN = σ₀.highN ∧ σL.regR = s1.regR ∧
            (∀ r : Fin 32, r.val < 18 ∨ r = 20 ∨ r = 21 ∨ 30 ≤ r.val → σL.regN r = σ₀.regN r) ∧
            (σL.regN 22 = 0 ∨ σL.regN 22 = 1) ∧
            (σL.regN 22 = 1 ↔ σ.regN 22 = 1 ∧
              ∀ j : Fin N, l0 * step ≤ j.val → j.val < (l0 + l0 % 2) * step →
                0 ≤ cross2 p' q' (T.upperVertex j)) := by
          by_cases hodd : l0 % 2 = 1
          · have hct : evalB (.neq (.mod (.reg 18) (.const 2)) (.const 1)) σ = true := by
              simp [evalN, l0, hodd]
            set base := lev * N + l0 * step
            let σa := σ.writeRegN 25 base
            let σb := σa.writeRegN 26 (σ₀.arrN 5 base)
            have hea : Exec (b := false)
                (.setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24)))) σ σa 8 := by
              have hv : evalN (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))) σ =
                  base := by
                simp [evalN, hNσ, hstep_eq, lev, l0, step, base]
              have h := Exec.setN (b := false) 25
                (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))) σ
              rwa [hv] at h
            have heb : Exec (b := false) (.setN 26 (.load 5 (.reg 25))) σa σb 3 := by
              have hv : evalN (.load 5 (.reg 25)) σa = σ₀.arrN 5 base := by simp [evalN, σa, hAN]
              have h := Exec.setN (b := false) 26 (.load 5 (.reg 25)) σa
              rwa [hv] at h
            have hBlkL : BlockHullInv T σb base (l0 * step) (min N (l0 * step + step)) := by
              have h0 := hblks lev hlev_leL l0 hl_lt_N
              simpa [blockHullInv_iff, σb, σa, hAR, hAN, step, base, N] using h0
            have hTb : TerrainLoaded T σb := ⟨by simp [σb, σa, hTσ.1], hTσ.2.1, hTσ.2.2⟩
            obtain ⟨σc, t_q, he_q, h22c, hARc, hANc, hHRc, hHNc, hRRc, hRNc, ht_q⟩ :=
              exec_queryBlockStmt T σb hTb hBlkL (by simp [σb, σa])
                (by simp [σb, σa, hAN]) (min_le_left _ _) (by simpa [σb, σa, hRR] using hlt_x)
            let σd := σc.writeRegN 18 (l0 + 1)
            have hed : Exec (b := false) (.setN 18 (.add (.reg 18) (.const 1))) σc σd 4 := by
              have hv : evalN (.add (.reg 18) (.const 1)) σc = l0 + 1 := by
                rw [evalN, evalN, evalN, hRNc 18 (by decide) (by decide) (by decide) (by decide)]
                simp [σb, σa, l0]
              have h := Exec.setN (b := false) 18 (.add (.reg 18) (.const 1)) σc
              rwa [hv] at h
            have hlen_leN : σ₀.arrN 5 base ≤ N := by
              have h1 := (hblks lev hlev_leL l0 hl_lt_N).2.1
              have hmin : min N (l0 * step + step) ≤ N := min_le_left _ _
              change σ₀.arrN 5 base ≤ min N (l0 * step + step) - l0 * step at h1
              omega
            have hclog_le : Nat.clog 2 (σ₀.arrN 5 base + 1) ≤ L + 1 := by
              have h1 : σ₀.arrN 5 base + 1 ≤ 2 ^ (L + 1) := by
                rw [pow_succ]; omega
              exact Nat.clog_le_of_le_pow h1
            have hclog_le' : Nat.clog 2 (σb.arrN 5 base + 1) ≤ L + 1 := by
              simpa [σb, σa, hAN] using hclog_le
            have h22_iff : σd.regN 22 = 1 ↔ σ.regN 22 = 1 ∧
                ∀ j : Fin N, l0 * step ≤ j.val → j.val < (l0 + 1) * step →
                  0 ≤ cross2 p' q' (T.upperVertex j) := by
              have heq_range : (∀ j : Fin N, l0 * step ≤ j.val →
                  j.val < min N (l0 * step + step) →
                  0 ≤ cross2 p' q' (T.upperVertex j)) ↔
                  (∀ j : Fin N, l0 * step ≤ j.val → j.val < (l0 + 1) * step →
                    0 ≤ cross2 p' q' (T.upperVertex j)) := by
                constructor <;> intro h j h1 h2
                · exact h j h1 (lt_min j.isLt
                    (by linarith [show (l0 + 1) * step = l0 * step + step by ring]))
                · exact h j h1 (by
                    have := lt_of_lt_of_le h2 (min_le_right _ _)
                    linarith [show (l0 + 1) * step = l0 * step + step by ring])
              have h22d : σd.regN 22 = σc.regN 22 := by simp [σd]
              rw [h22d, h22c]
              simp only [σb, σa, RealRAMState.writeRegN_regR, hRR,
                RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 26),
                RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 25)]
              change (if ∀ j : Fin N, l0 * step ≤ j.val → j.val < min N (l0 * step + step) →
                  0 ≤ cross2 p' q' (T.upperVertex j) then σ.regN 22 else 0) = 1 ↔ _
              split_ifs with hok
              · exact ⟨fun h ↦ ⟨h, heq_range.mp hok⟩, fun h ↦ h.1⟩
              · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hok (heq_range.mpr h.2)).elim⟩
            refine ⟨σd, _, .iteTrue hct (.seq hea (.seq heb (.seq he_q hed))),
              by
                have hc : costB (.neq (.mod (.reg 18) (.const 2)) (.const 1)) = 5 := rfl
                omega,
              by simp [σd, hodd],
              by simp only [σd, RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 18)]
                 rw [hRNc 19 (by decide) (by decide) (by decide) (by decide)]; simp [σb, σa, r0],
              by simp only [σd, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 18)]
                 rw [hRNc 23 (by decide) (by decide) (by decide) (by decide)]; simp [σb, σa, lev],
              by simp only [σd, RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 18)]
                 rw [hRNc 24 (by decide) (by decide) (by decide) (by decide)]
                 simp [σb, σa, hstep_eq, step],
              hARc.trans hAR, hANc.trans hAN, hHRc.trans hHR, hHNc.trans hHN, hRRc.trans hRR,
              fun r hr ↦ by
                have hr18 : r ≠ 18 := by intro h; subst h; omega
                have hr22 : r ≠ 22 := by intro h; subst h; omega
                have hr27 : r ≠ 27 := by intro h; subst h; omega
                have hr28 : r ≠ 28 := by intro h; subst h; omega
                have hr29 : r ≠ 29 := by intro h; subst h; omega
                have hr26 : r ≠ 26 := by intro h; subst h; omega
                have hr25 : r ≠ 25 := by intro h; subst h; omega
                simp only [σd, RealRAMState.writeRegN_regN_ne _ hr18]
                rw [hRNc r hr22 hr27 hr28 hr29]
                simp [σb, σa, hr26, hr25, hRN r hr],
              by
                have h22d : σd.regN 22 = σc.regN 22 := by simp [σd]
                rw [h22d, h22c]
                split_ifs
                · simpa [σb, σa] using h22_01
                · exact Or.inl rfl,
              by simpa [hodd] using h22_iff⟩
          · have hmod0 : l0 % 2 = 0 := by omega
            have hcf : evalB (.neq (.mod (.reg 18) (.const 2)) (.const 1)) σ = false := by
              simp [evalN, l0, hmod0]
            refine ⟨σ, _, .iteFalse hcf (.skip _),
              by have hc : costB (.neq (.mod (.reg 18) (.const 2)) (.const 1)) = 5 := rfl; omega,
              by simp [l0, hmod0], rfl, rfl, hstep_eq, hAR, hAN, hHR, hHN, hRR, hRN, h22_01,
              by simp only [hmod0, add_zero]
                 exact ⟨fun h ↦ ⟨h, fun j h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩⟩
        obtain ⟨σL, tL, heL, htL, h18L, h19L, h23L, h24L, hARL, hANL, hHRL, hHNL, hRRL, hRNL,
          h22L_01, h22L_iff⟩ := hLeft
        -- Right odd branch:
        have hRight : ∃ σR tR, Exec (b := false)
            (Stmt.ifThen (.neq (.mod (.reg 19) (.const 2)) (.const 1)) (seqList [
              .setN 19 (.sub (.reg 19) (.const 1)),
              .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))),
              .setN 26 (.load 5 (.reg 25)),
              queryBlockStmt
            ])) σL σR tR ∧
            tR ≤ 70 * (L + 1) + 145 ∧
            σR.regN 18 = l0 + l0 % 2 ∧ σR.regN 19 = r0 - r0 % 2 ∧
            σR.regN 23 = lev ∧ σR.regN 24 = step ∧
            σR.arrR = σ₀.arrR ∧ σR.arrN = σ₀.arrN ∧
            σR.highR = σ₀.highR ∧ σR.highN = σ₀.highN ∧ σR.regR = s1.regR ∧
            (∀ r : Fin 32, r.val < 18 ∨ r = 20 ∨ r = 21 ∨ 30 ≤ r.val → σR.regN r = σ₀.regN r) ∧
            (σR.regN 22 = 0 ∨ σR.regN 22 = 1) ∧
            (σR.regN 22 = 1 ↔ σL.regN 22 = 1 ∧
              ∀ j : Fin N, (r0 - r0 % 2) * step ≤ j.val → j.val < r0 * step →
                0 ≤ cross2 p' q' (T.upperVertex j)) := by
          by_cases hodd : r0 % 2 = 1
          · have hct : evalB (.neq (.mod (.reg 19) (.const 2)) (.const 1)) σL = true := by
              simp [evalN, h19L, hodd]
            have hr1_lt_N : (r0 - 1) * step < N := by
              have h1 : (r0 - 1) * step + step = r0 * step := by
                have : (r0 - 1) + 1 = r0 := by omega
                calc (r0 - 1) * step + step = ((r0 - 1) + 1) * step := by ring
                  _ = r0 * step := by rw [this]
              have h2 : 0 < step := Nat.two_pow_pos lev
              omega
            set base := lev * N + (r0 - 1) * step
            let σa := σL.writeRegN 19 (r0 - 1)
            let σb := σa.writeRegN 25 base
            let σc := σb.writeRegN 26 (σ₀.arrN 5 base)
            have hea : Exec (b := false) (.setN 19 (.sub (.reg 19) (.const 1))) σL σa 4 := by
              have hv : evalN (.sub (.reg 19) (.const 1)) σL = r0 - 1 := by simp [evalN, h19L]
              have h := Exec.setN (b := false) 19 (.sub (.reg 19) (.const 1)) σL
              rwa [hv] at h
            have heb : Exec (b := false)
                (.setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24)))) σa σb 8 := by
              have hv : evalN (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))) σa =
                  base := by
                have h2a : σa.regN 2 = N := by simp [σa, hRNL 2 (by decide), hN]
                simp only [evalN]; rw [h2a]; simp [σa, h23L, h24L, base]
              have h := Exec.setN (b := false) 25
                (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))) σa
              rwa [hv] at h
            have hec : Exec (b := false) (.setN 26 (.load 5 (.reg 25))) σb σc 3 := by
              have hv : evalN (.load 5 (.reg 25)) σb = σ₀.arrN 5 base := by
                simp [evalN, σb, σa, hANL]
              have h := Exec.setN (b := false) 26 (.load 5 (.reg 25)) σb
              rwa [hv] at h
            have hBlkR : BlockHullInv T σc base ((r0 - 1) * step)
                (min N ((r0 - 1) * step + step)) := by
              have h0 := hblks lev hlev_leL (r0 - 1) hr1_lt_N
              simpa [blockHullInv_iff, σc, σb, σa, hARL, hANL, step, base, N] using h0
            have hTc : TerrainLoaded T σc := ⟨by simp [σc, σb, σa, hRNL 0 (by decide), hT.1],
              by rw [show σc.arrR = σ₀.arrR from hARL]; exact hT.2.1,
              by rw [show σc.arrR = σ₀.arrR from hARL]; exact hT.2.2⟩
            obtain ⟨σd, t_q, he_q, h22d, hARd, hANd, hHRd, hHNd, hRRd, hRNd, ht_q⟩ :=
              exec_queryBlockStmt T σc hTc hBlkR (by simp [σc, σb])
                (by simp [σc, σb, σa, hANL]) (min_le_left _ _)
                (by simpa [σc, σb, σa, hRRL] using hlt_x)
            have hlen_leN : σ₀.arrN 5 base ≤ N := by
              have h1 := (hblks lev hlev_leL (r0 - 1) hr1_lt_N).2.1
              have hmin : min N ((r0 - 1) * step + step) ≤ N := min_le_left _ _
              change σ₀.arrN 5 base ≤
                min N ((r0 - 1) * step + step) - (r0 - 1) * step at h1
              omega
            have hclog_le' : Nat.clog 2 (σc.arrN 5 base + 1) ≤ L + 1 := by
              have h1 : σ₀.arrN 5 base + 1 ≤ 2 ^ (L + 1) := by
                rw [pow_succ]; omega
              simpa [σc, σb, σa, hANL] using Nat.clog_le_of_le_pow h1
            have hr_eq : (r0 - 1) * step + step = r0 * step := by
              have : (r0 - 1) + 1 = r0 := by omega
              calc (r0 - 1) * step + step = ((r0 - 1) + 1) * step := by ring
                _ = r0 * step := by rw [this]
            have h22_iff : σd.regN 22 = 1 ↔ σL.regN 22 = 1 ∧
                ∀ j : Fin N, (r0 - 1) * step ≤ j.val → j.val < r0 * step →
                  0 ≤ cross2 p' q' (T.upperVertex j) := by
              have heq_range : (∀ j : Fin N, (r0 - 1) * step ≤ j.val →
                  j.val < min N ((r0 - 1) * step + step) →
                  0 ≤ cross2 p' q' (T.upperVertex j)) ↔
                  (∀ j : Fin N, (r0 - 1) * step ≤ j.val → j.val < r0 * step →
                    0 ≤ cross2 p' q' (T.upperVertex j)) := by
                constructor <;> intro h j h1 h2
                · exact h j h1 (lt_min j.isLt (by omega))
                · exact h j h1 (by have := lt_of_lt_of_le h2 (min_le_right _ _); omega)
              rw [h22d]
              simp only [σc, σb, σa, RealRAMState.writeRegN_regR, hRRL,
                RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 26),
                RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 25),
                RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 19)]
              change (if ∀ j : Fin N, (r0 - 1) * step ≤ j.val →
                  j.val < min N ((r0 - 1) * step + step) →
                  0 ≤ cross2 p' q' (T.upperVertex j) then σL.regN 22 else 0) = 1 ↔ _
              split_ifs with hok
              · exact ⟨fun h ↦ ⟨h, heq_range.mp hok⟩, fun h ↦ h.1⟩
              · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hok (heq_range.mpr h.2)).elim⟩
            refine ⟨σd, _, .iteTrue hct (.seq hea (.seq heb (.seq hec he_q))),
              by
                have hc : costB (.neq (.mod (.reg 19) (.const 2)) (.const 1)) = 5 := rfl
                omega,
              by rw [hRNd 18 (by decide) (by decide) (by decide) (by decide)]
                 simp [σc, σb, σa, h18L],
              by rw [hRNd 19 (by decide) (by decide) (by decide) (by decide)]
                 simp [σc, σb, σa, hodd],
              by rw [hRNd 23 (by decide) (by decide) (by decide) (by decide)]
                 simp [σc, σb, σa, h23L],
              by rw [hRNd 24 (by decide) (by decide) (by decide) (by decide)]
                 simp [σc, σb, σa, h24L],
              hARd.trans hARL, hANd.trans hANL, hHRd.trans hHRL, hHNd.trans hHNL, hRRd.trans hRRL,
              fun r hr ↦ by
                rw [hRNd r (by intro h; subst h; omega) (by intro h; subst h; omega)
                  (by intro h; subst h; omega) (by intro h; subst h; omega)]
                simp [σc, σb, σa, show r ≠ 26 by intro h; subst h; omega,
                  show r ≠ 25 by intro h; subst h; omega, show r ≠ 19 by intro h; subst h; omega,
                  hRNL r hr],
              by
                rw [h22d]; split_ifs
                · simpa [σc, σb, σa] using h22L_01
                · exact Or.inl rfl,
              by simpa [hodd] using h22_iff⟩
          · have hmod0 : r0 % 2 = 0 := by omega
            have hcf : evalB (.neq (.mod (.reg 19) (.const 2)) (.const 1)) σL = false := by
              simp [evalN, h19L, hmod0]
            refine ⟨σL, _, .iteFalse hcf (.skip _),
              by have hc : costB (.neq (.mod (.reg 19) (.const 2)) (.const 1)) = 5 := rfl; omega,
              h18L, by simp [h19L, hmod0], h23L, h24L, hARL, hANL, hHRL, hHNL, hRRL, hRNL, h22L_01,
              by simp only [hmod0, Nat.sub_zero]
                 exact ⟨fun h ↦ ⟨h, fun j h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩⟩
        obtain ⟨σR, tR, heR, htR, h18R, h19R, h23R, h24R, hARR, hANR, hHRR, hHNR, hRRR, hRNR,
          h22R_01, h22R_iff⟩ := hRight
        -- Shift to next level: `l := l' / 2`, `r := r' / 2`, `lev := lev + 1`, `step := step * 2`.
        set l' := l0 + l0 % 2
        set r' := r0 - r0 % 2
        have hl'_even : 2 * (l' / 2) = l' := by omega
        have hr'_even : 2 * (r' / 2) = r' := by omega
        have hl'_prod : (l' / 2) * (step * 2) = l' * step := by
          calc (l' / 2) * (step * 2) = (2 * (l' / 2)) * step := by ring
            _ = l' * step := by rw [hl'_even]
        have hr'_prod : (r' / 2) * (step * 2) = r' * step := by
          calc (r' / 2) * (step * 2) = (2 * (r' / 2)) * step := by ring
            _ = r' * step := by rw [hr'_even]
        let σ1 := σR.writeRegN 18 (l' / 2)
        let σ2 := σ1.writeRegN 19 (r' / 2)
        let σ3 := σ2.writeRegN 23 (lev + 1)
        let σ4 := σ3.writeRegN 24 (step * 2)
        have he_s1 : Exec (b := false) (.setN 18 (.div (.reg 18) (.const 2))) σR σ1 4 := by
          have v1 : evalN (.div (.reg 18) (.const 2)) σR = l' / 2 := by simp [evalN, h18R, l']
          have h := Exec.setN (b := false) 18 (.div (.reg 18) (.const 2)) σR
          rwa [v1] at h
        have he_s2 : Exec (b := false) (.setN 19 (.div (.reg 19) (.const 2))) σ1 σ2 4 := by
          have v2 : evalN (.div (.reg 19) (.const 2)) σ1 = r' / 2 := by
            simp [evalN, σ1, h19R, r']
          have h := Exec.setN (b := false) 19 (.div (.reg 19) (.const 2)) σ1
          rwa [v2] at h
        have he_s3 : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) σ2 σ3 4 := by
          have v3 : evalN (.add (.reg 23) (.const 1)) σ2 = lev + 1 := by
            simp [evalN, σ2, σ1, h23R]
          have h := Exec.setN (b := false) 23 (.add (.reg 23) (.const 1)) σ2
          rwa [v3] at h
        have he_s4 : Exec (b := false) (.setN 24 (.mul (.reg 24) (.const 2))) σ3 σ4 4 := by
          have v4 : evalN (.mul (.reg 24) (.const 2)) σ3 = step * 2 := by
            simp [evalN, σ3, σ2, σ1, h24R]
          have h := Exec.setN (b := false) 24 (.mul (.reg 24) (.const 2)) σ3
          rwa [v4] at h
        have hbody : Exec (b := false) (seqList [
            Stmt.ifThen (.neq (.mod (.reg 18) (.const 2)) (.const 1)) (seqList [
              .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 18) (.reg 24))),
              .setN 26 (.load 5 (.reg 25)),
              queryBlockStmt,
              .setN 18 (.add (.reg 18) (.const 1))
            ]),
            Stmt.ifThen (.neq (.mod (.reg 19) (.const 2)) (.const 1)) (seqList [
              .setN 19 (.sub (.reg 19) (.const 1)),
              .setN 25 (.add (.mul (.reg 23) (.reg 2)) (.mul (.reg 19) (.reg 24))),
              .setN 26 (.load 5 (.reg 25)),
              queryBlockStmt
            ]),
            .setN 18 (.div (.reg 18) (.const 2)),
            .setN 19 (.div (.reg 19) (.const 2)),
            .setN 23 (.add (.reg 23) (.const 1)),
            .setN 24 (.mul (.reg 24) (.const 2))
          ]) σ σ4 (tL + (tR + (4 + (4 + (4 + 4))))) := by
          simp only [seqList_cons_cons, seqList_singleton]
          exact .seq heL (.seq heR (.seq he_s1 (.seq he_s2 (.seq he_s3 he_s4))))
        refine ⟨σ4, _, hbody, ?_, by simp [σ4, σ3]; omega, ?_⟩
        · refine ⟨hARR, hANR, hHRR, hHNR, hRRR,
            fun r hr ↦ by
              simp [σ4, σ3, σ2, σ1, show r ≠ 24 by intro h; subst h; omega,
                show r ≠ 23 by intro h; subst h; omega, show r ≠ 19 by intro h; subst h; omega,
                show r ≠ 18 by intro h; subst h; omega, hRNR r hr],
            by simp [σ4, σ3]; omega,
            by simp [σ4, σ3, step, pow_succ],
            by
              simp only [σ4, σ3, σ2, σ1, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 24),
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 23),
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 19)]
              rw [hl'_prod]
              have : l' ≤ r0 := by omega
              have := Nat.mul_le_mul_right step this; omega,
            by
              simp only [σ4, σ3, σ2, σ1, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 24),
                RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 23)]
              rw [hr'_prod]
              have : r' ≤ r0 := Nat.sub_le _ _
              have := Nat.mul_le_mul_right step this
              have hstep_pos : 0 < step := Nat.two_pow_pos lev; omega,
            by
              simp only [σ4, σ3, σ2, σ1, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 24),
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 23),
                RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 19)]
              rw [hl'_prod]
              have : l0 ≤ l' := Nat.le_add_right _ _
              have := Nat.mul_le_mul_right step this
              rw [hstep_eq] at hl_jL; exact hl_jL.trans this,
            fun _ ↦ by
              simp only [σ4, σ3, σ2, σ1, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 24),
                RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 23)]
              rw [hr'_prod]
              exact (Nat.mul_le_mul_right step (Nat.sub_le _ _)).trans hr_jR',
            by simpa [σ4, σ3, σ2, σ1] using h22R_01,
            ?_⟩
          simp only [σ4, σ3, σ2, σ1, RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 23),
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 19),
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 18),
            RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 23),
            RealRAMState.writeRegN_regN_ne _ (by decide : (18 : Fin 32) ≠ 19),
            RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_ne _ (by decide : (19 : Fin 32) ≠ 23)]
          rw [hl'_prod, hr'_prod, ← hiff, h22R_iff, h22L_iff, hstep_eq]
          constructor
          · rintro ⟨⟨⟨h22, hL_ok⟩, hR_ok⟩, hMid_ok⟩
            refine ⟨h22, fun j hj1 hj2 ↦ ?_⟩
            by_cases h1 : j.val < l' * step
            · exact hL_ok j hj1 h1
            · by_cases h2 : j.val < r' * step
              · exact hMid_ok j (by omega) h2
              · exact hR_ok j (by omega) hj2
          · rintro ⟨h22, hAll⟩
            have hl_le : l0 * step ≤ l' * step := Nat.mul_le_mul_right step (Nat.le_add_right _ _)
            have hr_le : r' * step ≤ r0 * step := Nat.mul_le_mul_right step (Nat.sub_le _ _)
            have hl_le_r0 : l' * step ≤ r0 * step := Nat.mul_le_mul_right step (by omega)
            have hl0_le_r' : l0 * step ≤ r' * step := Nat.mul_le_mul_right step (by omega)
            exact ⟨⟨⟨h22, fun j hj1 hj2 ↦ hAll j hj1 (hj2.trans_le hl_le_r0)⟩,
              fun j hj1 hj2 ↦ hAll j (hl0_le_r'.trans hj1) hj2⟩,
              fun j hj1 hj2 ↦ hAll j (hl_le.trans hj1) (hj2.trans_le hr_le)⟩
        · have hc : costB (.nlt (.reg 18) (.reg 19)) = 3 := rfl
          simp only [σ4, σ3, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_self]
          have hdiff : L + 1 - lev = (L + 1 - (lev + 1)) + 1 := by omega
          rw [hdiff, mul_add, mul_one]
          dsimp only [Bper]; omega)
      s4 ⟨hAR3.trans (hAR2.trans hAR1), hAN3.trans (hAN2.trans hAN1),
        hHR3.trans (hHR2.trans hHR1), hHN3.trans (hHN2.trans hHN1),
        hRR3.trans hRR2,
        fun r hr ↦ by
          have hr24 : r ≠ 24 := by intro h; subst h; omega
          have hr23 : r ≠ 23 := by intro h; subst h; omega
          have hr19 : r ≠ 19 := by intro h; subst h; omega
          have hr27 : r ≠ 27 := by intro h; subst h; omega
          have hr28 : r ≠ 28 := by intro h; subst h; omega
          have hr29 : r ≠ 29 := by intro h; subst h; omega
          have hr18 : r ≠ 18 := by intro h; subst h; omega
          have hr22 : r ≠ 22 := by intro h; subst h; omega
          simp only [s4, s4a, RealRAMState.writeRegN_regN_ne _ hr24,
            RealRAMState.writeRegN_regN_ne _ hr23]
          rw [hRN3 r hr19 hr27 hr28 hr29, hRN2 r hr18 hr27 hr28 hr29, hRN1 r hr22],
        Nat.zero_le _, by simp [s4, s4a],
        by simpa [s4, s4a, h18_3] using hjL_le,
        by simp [s4, s4a]; omega,
        by simp [s4, s4a, h18_3], fun _ ↦ by simp [s4, s4a, jR],
        Or.inr (by
          simp only [s4, s4a, RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 23)]
          rw [hRN3 22 (by decide) (by decide) (by decide) (by decide),
            hRN2 22 (by decide) (by decide) (by decide) (by decide), h22_1]),
        by
          have h22_4 : s4.regN 22 = 1 := by
            simp only [s4, s4a, RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 24),
              RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 23)]
            rw [hRN3 22 (by decide) (by decide) (by decide) (by decide),
              hRN2 22 (by decide) (by decide) (by decide) (by decide), h22_1]
          rw [h22_4]; simp [s4, s4a, h18_3, jR]⟩
    obtain ⟨s5, t_dy, he_dy, hLI5, hgf_dy, ht_dy⟩ := hdyadic
    rcases hLI5 with ⟨hAR5, hAN5, hHR5, hHN5, hRR5, hRN5, _, _, _, _, _, _, h22_5, hiff5⟩
    have hge_lr : s5.regN 19 ≤ s5.regN 18 := by
      have : ¬ s5.regN 18 < s5.regN 19 := of_decide_eq_false hgf_dy
      omega
    have hvac : ∀ j : Fin N, s5.regN 18 * s5.regN 24 ≤ j.val →
        j.val < s5.regN 19 * s5.regN 24 → 0 ≤ cross2 p' q' (T.upperVertex j) := by
      intro j h1 h2
      have := Nat.mul_le_mul_right (s5.regN 24) hge_lr; omega
    have hvis_eq : s5.regN 22 = 1 ↔ T.Visible p q := by
      rw [← Hvis_iff, visible_iff_vertices_above (by simpa [p', q'] using hlt_x)]
      simp only [hp1, hq1, true_and]
      have h1 : s5.regN 22 = 1 ↔
          ∀ j : Fin N, jL ≤ j.val → j.val < jR → 0 ≤ cross2 p' q' (T.upperVertex j) := by
        rw [← hiff5]; exact ⟨fun h ↦ ⟨h, hvac⟩, fun h ↦ h.1⟩
      rw [h1]
      constructor
      · intro h j hj1 hj2
        have hcr := h j ((hRange_iff j).mp ⟨hj1, hj2⟩).1 ((hRange_iff j).mp ⟨hj1, hj2⟩).2
        have := (cross2_nonneg_iff_lineY_le (p := p') (q := q') (v := T.upperVertex j)
          (by simpa [p', q'] using hlt_x)).mp hcr
        simpa using this
      · intro h j hj1 hj2
        have ⟨h1, h2⟩ := (hRange_iff j).mpr ⟨hj1, hj2⟩
        exact (cross2_nonneg_iff_lineY_le (p := p') (q := q') (v := T.upperVertex j)
          (by simpa [p', q'] using hlt_x)).mpr (by simpa using h j h1 h2)
    have hclog_s : Nat.clog 2 (T.m + 2) ≤ L + 1 := by
      have hN_le_pow : N ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) N
      have h1 : T.m + 2 ≤ 2 ^ (L + 1) := by
        have hN2 : 2 ≤ N := by have := T.hm; omega
        rw [pow_succ]; omega
      exact Nat.clog_le_of_le_pow h1
    refine ⟨s5, _, by
        unfold segTreeVisStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he1a (.seq he1b (.iteTrue hct
          (.seq he_bsL (.seq he_bsR (.seq he4a (.seq he4b he_dy)))))),
      hvis_eq, h22_5, hAR5, hAN5, hHR5, hHN5,
      fun r h15 h16 h17 h18 ↦ by rw [hRR5]; exact hRR1 r h15 h16 h17 h18, hRN5, ?_⟩
    have hc1 : costB (.rlt (.reg 15) (.reg 17)) = 3 := rfl
    have hc2 : costB (.nlt (.reg 18) (.reg 19)) = 3 := rfl
    simp only [s4, s4a, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
      RealRAMState.writeRegN_regN_self, Nat.sub_zero] at ht_dy
    have hdy_exp : Bper * (L + 1) = 140 * (L + 1) ^ 2 + 315 * (L + 1) := by
      dsimp only [Bper]; ring
    rw [hdy_exp] at ht_dy
    have hL_le_sq : L + 1 ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have h400 : 355 * (L + 1) ≤ 355 * (L + 1) ^ 2 := Nat.mul_le_mul_left 355 hL_le_sq
    rw [hc1]; rw [hc2] at ht_dy; omega
  · have hcf : evalB (.rlt (.reg 15) (.reg 17)) s1 = false := by simp [evalR, hlt_x]
    have hxeq : p' 0 = q' 0 := by simp only [p', q', mkPt_zero]; linarith
    have hvis' : T.Visible p q := Hvis_iff.mp (T.visible_of_same_x hp1 hq1 hxeq)
    refine ⟨s1, _, by
        unfold segTreeVisStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he1a (.seq he1b (.iteFalse hcf (Exec.skip s1))),
      by simp [h22_1, hvis'], Or.inr h22_1, hAR1, hAN1, hHR1, hHN1,
      hRR1, fun r hr ↦ hRN1 r (by intro h; subst h; omega), by
        have hc1 : costB (.rlt (.reg 15) (.reg 17)) = 3 := rfl
        rw [hc1]; omega⟩

/-! ## Section 4: `O(k² log² n)` Pairwise Visibility Check on `arrR 2, 3[0..regN 20 - 1]` -/

/-- Check that every point `p_a = (arrR 2[a], arrR 3[a])` (`0 ≤ a < regN 20`) lies in `T.region`
and every pair `(p_a, p_b)` is mutually visible in `T`, setting `regN 22 := 1` iff true else `0`.
Touches ONLY `regN 16..19, 22..30` and `regR 10..13, 15..18` (0 array writes). -/
@[expose] def pairwiseVisStmt : Stmt false :=
  seqList [
    .setN 22 (.const 1),
    Stmt.forRange 16 (.const 0) (.reg 20) (seqList [
      .setR 10 (.load 2 (.reg 16)),
      .setR 11 (.load 3 (.reg 16)),
      pointInTerrainStmt,
      Stmt.ifThen (.neq (.reg 30) (.const 0)) (.setN 22 (.const 0))
    ]),
    Stmt.ifThen (.neq (.reg 22) (.const 1)) (
      Stmt.forRange 16 (.const 0) (.reg 20) (
        Stmt.forRange 17 (.add (.reg 16) (.const 1)) (.reg 20) (
          Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
            .setR 10 (.load 2 (.reg 16)),
            .setR 11 (.load 3 (.reg 16)),
            .setR 12 (.load 2 (.reg 17)),
            .setR 13 (.load 3 (.reg 17)),
            segTreeVisStmt
          ])
        )
      )
    )
  ]

/-- Correctness, frame preservation, and `O((k + 1)² (log n + 1)²)` step bound of
`pairwiseVisStmt`. -/
theorem exec_pairwiseVisStmt (T : Terrain) (σ₀ : RealRAMState)
    (hST : SegTreeInv T σ₀) :
    let m := σ₀.regN 20
    let pts : List Point := List.ofFn fun i : Fin m ↦ mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val)
    ∃ σ' steps, Exec pairwiseVisStmt σ₀ σ' steps ∧
      (σ'.regN 22 = 1 ↔ ∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) ∧
      (σ'.regN 22 = 0 ∨ σ'.regN 22 = 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r.val < 10 ∨ 19 ≤ r.val → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r.val < 16 ∨ r = 20 ∨ r = 21 ∨ r = 31 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 250) * (m + 1) ^ 2 + 50 := by
  intro m pts
  set L := Nat.clog 2 (T.m + 1)
  have hN_le_pow : T.m + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (T.m + 1)
  have hclog_s : Nat.clog 2 (T.m + 2) ≤ L + 1 := by
    have h1 : T.m + 2 ≤ 2 ^ (L + 1) := by
      have hN2 : 2 ≤ T.m + 1 := by have := T.hm; omega
      rw [pow_succ]; omega
    exact Nat.clog_le_of_le_pow h1
  let s1 := σ₀.writeRegN 22 1
  have he1 : Exec (b := false) (.setN 22 (.const 1)) σ₀ s1 2 := .setN _ _ _
  -- Phase 1: check `p_a ∈ T.region` for all `a < m`.
  let Inv1 : ℕ → RealRAMState → Prop := fun a σ ↦
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r.val < 10 ∨ 19 ≤ r.val → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r.val < 16 ∨ r = 20 ∨ r = 21 ∨ r = 31 → σ.regN r = σ₀.regN r) ∧
    (σ.regN 22 = 0 ∨ σ.regN 22 = 1) ∧
    (σ.regN 22 = 1 ↔ ∀ i : Fin m, i.val < a → mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val) ∈ T.region)
  have hL1 := exec_forRange (b := false) (r := 16) (lo := .const 0) (hi := .reg 20)
    (body := seqList [
      .setR 10 (.load 2 (.reg 16)),
      .setR 11 (.load 3 (.reg 16)),
      pointInTerrainStmt,
      Stmt.ifThen (.neq (.reg 30) (.const 0)) (.setN 22 (.const 0))
    ]) Inv1 (20 * (L + 2) + 110) s1 (by simp [evalN, s1]) (by simp [evalN, s1])
    ⟨rfl, rfl, rfl, rfl, fun _ _ ↦ rfl,
      fun r hr ↦ by simp [s1, show r ≠ 16 by intro h; subst h; omega,
        show r ≠ 22 by intro h; subst h; omega],
      Or.inr (by simp [s1]), by simp [s1, evalN]⟩
    (fun a σ _ ha_lt h16 hhi hI ↦ by
      rcases hI with ⟨hAR, hAN, hHR, hHN, hRR, hRN, h22_01, h22_iff⟩
      have ha_m : a < m := by simpa [evalN, s1, m] using ha_lt
      let σa0 := σ.writeRegR 10 (σ₀.arrR 2 a)
      let σa := σa0.writeRegR 11 (σ₀.arrR 3 a)
      have he_a1 : Exec (b := false) (.setR 10 (.load 2 (.reg 16))) σ σa0 3 := by
        have v1 : evalR (.load 2 (.reg 16)) σ = σ₀.arrR 2 a := by simp [evalR, evalN, hAR, h16]
        have h := Exec.setR (b := false) 10 (.load 2 (.reg 16)) σ
        rwa [v1] at h
      have he_a2 : Exec (b := false) (.setR 11 (.load 3 (.reg 16))) σa0 σa 3 := by
        have v2 : evalR (.load 3 (.reg 16)) σa0 = σ₀.arrR 3 a := by
          simp [evalR, evalN, σa0, hAR, h16]
        have h := Exec.setR (b := false) 11 (.load 3 (.reg 16)) σa0
        rwa [v2] at h
      have hTa : TerrainLoaded T σa := ⟨by simp [σa, σa0, hRN 0 (by decide), hST.1.1],
        by rw [show σa.arrR = σ₀.arrR from hAR]; exact hST.1.2.1,
        by rw [show σa.arrR = σ₀.arrR from hAR]; exact hST.1.2.2⟩
      obtain ⟨σb, t_p, he_p, h30_iff, h30_01, hARb, hANb, hHRb, hHNb, hRRb, hRNb, ht_p⟩ :=
        exec_pointInTerrainStmt T σa hTa (by simp [σa, σa0, hRN 2 (by decide), hST.2.1])
      have hp_eq : mkPt (σa.regR 10) (σa.regR 11) = mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a) := by
        simp [σa, σa0]
      rw [hp_eq] at h30_iff
      have hif : ∃ σc t_c, Exec (b := false)
          (Stmt.ifThen (.neq (.reg 30) (.const 0)) (.setN 22 (.const 0))) σb σc t_c ∧
          t_c ≤ 6 ∧
          σc.arrR = σ₀.arrR ∧ σc.arrN = σ₀.arrN ∧ σc.highR = σ₀.highR ∧ σc.highN = σ₀.highN ∧
          σc.regR = σb.regR ∧ (∀ r : Fin 32, r ≠ 22 → σc.regN r = σb.regN r) ∧
          (σc.regN 22 = 0 ∨ σc.regN 22 = 1) ∧
          (σc.regN 22 = 1 ↔ σ.regN 22 = 1 ∧ mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a) ∈ T.region) := by
        rcases h30_01 with h30_0 | h30_1
        · have hct : evalB (.neq (.reg 30) (.const 0)) σb = true := by simp [evalN, h30_0]
          have hnot : mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a) ∉ T.region := fun h ↦ by
            have := h30_iff.mpr h; omega
          refine ⟨σb.writeRegN 22 0, 6, .iteTrue hct (.setN _ _ _), le_refl _,
            hARb.trans hAR, hANb.trans hAN, hHRb.trans hHR, hHNb.trans hHN, rfl,
            fun r h22 ↦ by simp [h22], Or.inl (by simp), by simp [hnot]⟩
        · have hcf : evalB (.neq (.reg 30) (.const 0)) σb = false := by simp [evalN, h30_1]
          have hmem : mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a) ∈ T.region := h30_iff.mp h30_1
          have h22b : σb.regN 22 = σ.regN 22 := by
            rw [hRNb 22 (by decide) (by decide) (by decide) (by decide)]; rfl
          refine ⟨σb, 4, .iteFalse hcf (.skip _), by omega,
            hARb.trans hAR, hANb.trans hAN, hHRb.trans hHR, hHNb.trans hHN, rfl,
            fun _ _ ↦ rfl, h22b ▸ h22_01, by rw [h22b]; simp [hmem]⟩
      obtain ⟨σc, t_c, he_c, ht_c, hARc, hANc, hHRc, hHNc, hRRc, hRNc, h22c_01, h22c_iff⟩ := hif
      have he_body : Exec (b := false) (seqList [
          .setR 10 (.load 2 (.reg 16)), .setR 11 (.load 3 (.reg 16)),
          pointInTerrainStmt,
          Stmt.ifThen (.neq (.reg 30) (.const 0)) (.setN 22 (.const 0))
        ]) σ σc (3 + (3 + (t_p + t_c))) := by
        simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he_a1 (.seq he_a2 (.seq he_p he_c))
      have h16c : σc.regN 16 = a := by
        rw [hRNc 16 (by decide), hRNb 16 (by decide) (by decide) (by decide) (by decide)]; exact h16
      have h20c : σc.regN 20 = m := by
        rw [hRNc 20 (by decide), hRNb 20 (by decide) (by decide) (by decide) (by decide)]
        change σ.regN 20 = m; exact hRN 20 (by decide)
      refine ⟨σc, _, he_body, by omega, h16c,
        by simp [evalN, h20c, s1, m], by simp [evalN, h20c, s1, m],
        ⟨hARc, hANc, hHRc, hHNc,
          fun r hr ↦ by
            change σc.regR r = _
            rw [hRRc, hRRb r (by intro h; subst h; omega)]
            simp [σa, σa0, show r ≠ 11 by intro h; subst h; omega,
              show r ≠ 10 by intro h; subst h; omega, hRR r hr],
          fun r hr ↦ by
            have hr16 : r ≠ 16 := by intro h; subst h; omega
            have hr22 : r ≠ 22 := by intro h; subst h; omega
            have hr27 : r ≠ 27 := by intro h; subst h; omega
            have hr28 : r ≠ 28 := by intro h; subst h; omega
            have hr29 : r ≠ 29 := by intro h; subst h; omega
            have hr30 : r ≠ 30 := by intro h; subst h; omega
            simp only [RealRAMState.writeRegN_regN_ne _ hr16]
            rw [hRNc r hr22, hRNb r hr27 hr28 hr29 hr30]
            exact hRN r hr,
          by simpa using h22c_01,
          by
            simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 16)]
            rw [h22c_iff, h22_iff]
            constructor
            · rintro ⟨hprev, hcur⟩ i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact hprev i hlt
              · simpa [heq] using hcur
            · intro hall
              exact ⟨fun i hi ↦ hall i (by omega), hall ⟨a, ha_m⟩ (by dsimp; omega)⟩⟩⟩)
  obtain ⟨s2, t1, he_L1, hInv1, _, ht1⟩ := hL1
  rcases hInv1 with ⟨hAR2, hAN2, hHR2, hHN2, hRR2, hRN2, h22_2_01, h22_2_iff⟩
  simp only [evalN, s1,
    RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 22)] at h22_2_iff ht1
  -- Phase 2: if all points lie in `T.region` (`s2.regN 22 = 1`), check all pairs `0 ≤ a < b < m`.
  rcases h22_2_01 with h22_0 | h22_1
  · have hcf : evalB (.neq (.reg 22) (.const 1)) s2 = false := by simp [evalN, h22_0]
    have hnot_vis : ¬ ∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q := by
      intro hvis
      have hall : ∀ i : Fin m, i.val < m → mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val) ∈ T.region := by
        intro i _
        have hmem : mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val) ∈ pts :=
          List.mem_ofFn.mpr ⟨i, rfl⟩
        exact hvis _ hmem _ hmem (left_mem_segment ℝ _ _)
      have := h22_2_iff.mpr hall; omega
    refine ⟨s2, _, .seq he1 (.seq he_L1 (.iteFalse hcf (.skip _))),
      by simp [h22_0, hnot_vis], Or.inl h22_0, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2, ?_⟩
    have hc1 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.reg 20) = 1 := rfl
    have hc3 : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
    simp only [hc1, hc2, Nat.sub_zero] at ht1
    change t1 ≤ 1 + 1 + m * (7 + 1 + (20 * (L + 2) + 110)) + (3 + 1) at ht1
    rw [hc3]
    have hL_sq : L + 1 ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have hm_sq : m ≤ (m + 1) ^ 2 := by rw [sq]; exact le_trans (Nat.le_succ m) (Nat.le_mul_self _)
    have hcoeff : 7 + 1 + (20 * (L + 2) + 110) ≤ 510 * (L + 1) ^ 2 + 250 := by omega
    have hmul := Nat.mul_le_mul hm_sq hcoeff
    change 2 + (t1 + (1 + 3 + 0)) ≤ (510 * (L + 1) ^ 2 + 250) * (m + 1) ^ 2 + 50
    have hmul' : m * (7 + 1 + (20 * (L + 2) + 110)) ≤ (510 * (L + 1) ^ 2 + 250) * (m + 1) ^ 2 := by
      rw [mul_comm (510 * (L + 1) ^ 2 + 250)]; exact hmul
    omega
  · have hct : evalB (.neq (.reg 22) (.const 1)) s2 = true := by simp [evalN, h22_1]
    have hall_reg : ∀ i : Fin m, mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val) ∈ T.region :=
      fun i ↦ (h22_2_iff.mp h22_1) i i.isLt
    let Bpair : ℕ := 500 * (L + 1) ^ 2 + 175
    let Bouter : ℕ := m * (8 + Bpair) + 12
    let InvOuter : ℕ → RealRAMState → Prop := fun a σ ↦
      σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
      (∀ r : Fin 32, r.val < 10 ∨ 19 ≤ r.val → σ.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r.val < 16 ∨ r = 20 ∨ r = 21 ∨ r = 31 → σ.regN r = σ₀.regN r) ∧
      (σ.regN 22 = 0 ∨ σ.regN 22 = 1) ∧
      (σ.regN 22 = 1 ↔ ∀ i j : Fin m, i.val < a → i.val < j.val →
        T.Visible (mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val))
          (mkPt (σ₀.arrR 2 j.val) (σ₀.arrR 3 j.val)))
    have hL2 := exec_forRange (b := false) (r := 16) (lo := .const 0) (hi := .reg 20)
      (body := Stmt.forRange 17 (.add (.reg 16) (.const 1)) (.reg 20) (
        Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
          .setR 10 (.load 2 (.reg 16)), .setR 11 (.load 3 (.reg 16)),
          .setR 12 (.load 2 (.reg 17)), .setR 13 (.load 3 (.reg 17)),
          segTreeVisStmt
        ])))
      InvOuter Bouter s2 (by simp [evalN, hRN2 20 (by decide)]) (by simp [evalN])
      ⟨hAR2, hAN2, hHR2, hHN2, hRR2,
        fun r hr ↦ by simp [show r ≠ 16 by intro h; subst h; omega, hRN2 r hr],
        Or.inr (by simp [h22_1]), by simp [h22_1, evalN]⟩
      (fun a σ _ ha_lt h16 hhi hIO ↦ by
        rcases hIO with ⟨hAR, hAN, hHR, hHN, hRR, hRN, h22_01, h22_iff⟩
        have ha_m : a < m := by
          have h20 : s2.regN 20 = m := hRN2 20 (by decide)
          simpa [evalN, h20] using ha_lt
        let InvInner : ℕ → RealRAMState → Prop := fun b τ ↦
          τ.arrR = σ₀.arrR ∧ τ.arrN = σ₀.arrN ∧ τ.highR = σ₀.highR ∧ τ.highN = σ₀.highN ∧
          (∀ r : Fin 32, r.val < 10 ∨ 19 ≤ r.val → τ.regR r = σ₀.regR r) ∧
          (∀ r : Fin 32, r.val < 16 ∨ r = 20 ∨ r = 21 ∨ r = 31 → τ.regN r = σ₀.regN r) ∧
          τ.regN 16 = a ∧
          (τ.regN 22 = 0 ∨ τ.regN 22 = 1) ∧
          (τ.regN 22 = 1 ↔ σ.regN 22 = 1 ∧
            ∀ j : Fin m, a < j.val → j.val < b →
              T.Visible (mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a))
                (mkPt (σ₀.arrR 2 j.val) (σ₀.arrR 3 j.val)))
        have hIn := exec_forRange (b := false) (r := 17) (lo := .add (.reg 16) (.const 1))
          (hi := .reg 20)
          (body := Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
            .setR 10 (.load 2 (.reg 16)), .setR 11 (.load 3 (.reg 16)),
            .setR 12 (.load 2 (.reg 17)), .setR 13 (.load 3 (.reg 17)),
            segTreeVisStmt
          ])) InvInner Bpair σ
          (by simp [evalN, h16, hRN 20 (by decide)]; omega)
          (by simp [evalN])
          ⟨hAR, hAN, hHR, hHN, hRR,
            fun r hr ↦ by simp [show r ≠ 17 by intro h; subst h; omega, hRN r hr],
            by simp [h16], by simpa using h22_01,
            by simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 17),
                evalN, h16]; exact ⟨fun h ↦ ⟨h, fun j h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩⟩
          (fun b τ hge_b hb_lt h17 hhi_in hII ↦ by
            rcases hII with ⟨hARτ, hANτ, hHRτ, hHNτ, hRRτ, hRNτ, h16τ, h22τ_01, h22τ_iff⟩
            have hb_m : b < m := by
              have h20 : σ.regN 20 = m := hRN 20 (by decide)
              simpa [evalN, h20] using hb_lt
            have hab_lt : a < b := by simpa [evalN, h16] using hge_b
            rcases h22τ_01 with h0 | h1
            · have hcf : evalB (.neq (.reg 22) (.const 1)) τ = false := by simp [evalN, h0]
              refine ⟨τ, 4, .iteFalse hcf (.skip _), by dsimp only [Bpair]; omega, h17, hhi_in,
                by simpa [evalN] using hhi_in,
                ⟨hARτ, hANτ, hHRτ, hHNτ, hRRτ,
                  fun r hr ↦ by simp [show r ≠ 17 by intro h; subst h; omega, hRNτ r hr],
                  by simp [h16τ], Or.inl (by simp [h0]), by
                    simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 17),
                      h0, zero_ne_one, false_iff]
                    rintro ⟨hσ1, hall⟩
                    have hcontr := h22τ_iff.mpr ⟨hσ1, fun j h1 h2 ↦ hall j h1 (by omega)⟩
                    omega⟩⟩
            · have hct : evalB (.neq (.reg 22) (.const 1)) τ = true := by simp [evalN, h1]
              let τ1 := τ.writeRegR 10 (σ₀.arrR 2 a)
              let τ2 := τ1.writeRegR 11 (σ₀.arrR 3 a)
              let τ3 := τ2.writeRegR 12 (σ₀.arrR 2 b)
              let τa := τ3.writeRegR 13 (σ₀.arrR 3 b)
              have he_a1 : Exec (b := false) (.setR 10 (.load 2 (.reg 16))) τ τ1 3 := by
                have v1 : evalR (.load 2 (.reg 16)) τ = σ₀.arrR 2 a := by
                  simp [evalR, evalN, hARτ, h16τ]
                have h := Exec.setR (b := false) 10 (.load 2 (.reg 16)) τ
                rwa [v1] at h
              have he_a2 : Exec (b := false) (.setR 11 (.load 3 (.reg 16))) τ1 τ2 3 := by
                have v2 : evalR (.load 3 (.reg 16)) τ1 = σ₀.arrR 3 a := by
                  simp [evalR, evalN, τ1, hARτ, h16τ]
                have h := Exec.setR (b := false) 11 (.load 3 (.reg 16)) τ1
                rwa [v2] at h
              have he_a3 : Exec (b := false) (.setR 12 (.load 2 (.reg 17))) τ2 τ3 3 := by
                have v3 : evalR (.load 2 (.reg 17)) τ2 = σ₀.arrR 2 b := by
                  simp [evalR, evalN, τ2, τ1, hARτ, h17]
                have h := Exec.setR (b := false) 12 (.load 2 (.reg 17)) τ2
                rwa [v3] at h
              have he_a4 : Exec (b := false) (.setR 13 (.load 3 (.reg 17))) τ3 τa 3 := by
                have v4 : evalR (.load 3 (.reg 17)) τ3 = σ₀.arrR 3 b := by
                  simp [evalR, evalN, τ3, τ2, τ1, hARτ, h17]
                have h := Exec.setR (b := false) 13 (.load 3 (.reg 17)) τ3
                rwa [v4] at h
              have hSTa : SegTreeInv T τa := by
                refine ⟨⟨by change τ.regN 0 = _; rw [hRNτ 0 (by decide), hST.1.1],
                    fun i ↦ by change τ.arrR 0 i.val = _; rw [hARτ]; exact hST.1.2.1 i,
                    fun i ↦ by change τ.arrR 1 i.val = _; rw [hARτ]; exact hST.1.2.2 i⟩,
                  by change τ.regN 2 = _; rw [hRNτ 2 (by decide), hST.2.1],
                  by change τ.regN 5 = _; rw [hRNτ 5 (by decide), hST.2.2.1],
                  fun lev hlev bk hbk ↦ by
                    simpa [τa, τ3, τ2, τ1, hARτ, hANτ] using hST.2.2.2 lev hlev bk hbk⟩
              obtain ⟨τb, t_v, he_v, h22b_iff, h22b_01, hARb, hANb, hHRb, hHNb, hRRb, hRNb,
                ht_v⟩ := exec_segTreeVisStmt T τa hSTa
                  (by simpa [τa, τ3, τ2, τ1] using hall_reg ⟨a, ha_m⟩)
                  (by simpa [τa, τ3, τ2, τ1] using hall_reg ⟨b, hb_m⟩)
              have he_body : Exec (b := false) (Stmt.ifThen (.neq (.reg 22) (.const 1))
                  (seqList [.setR 10 (.load 2 (.reg 16)), .setR 11 (.load 3 (.reg 16)),
                    .setR 12 (.load 2 (.reg 17)), .setR 13 (.load 3 (.reg 17)),
                    segTreeVisStmt])) τ τb
                  (1 + costB (.neq (.reg 22) (.const 1)) + (3 + (3 + (3 + (3 + t_v))))) := by
                simp only [seqList_cons_cons, seqList_singleton]
                exact Exec.ifThen_true hct (.seq he_a1 (.seq he_a2 (.seq he_a3 (.seq he_a4 he_v))))
              have h17b : τb.regN 17 = b := by rw [hRNb 17 (by decide)]; exact h17
              have h20b : τb.regN 20 = m := by
                rw [hRNb 20 (by decide)]; change τ.regN 20 = m; exact hRNτ 20 (by decide)
              have hc_if : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
              change t_v ≤ 500 * (L + 1) ^ 2 + 150 at ht_v
              refine ⟨τb, _, he_body, by rw [hc_if]; dsimp only [Bpair]; omega, h17b,
                by simp [evalN, h20b, hRN 20 (by decide), m],
                by simp [evalN, h20b, hRN 20 (by decide), m],
                ⟨hARb.trans hARτ, hANb.trans hANτ, hHRb.trans hHRτ, hHNb.trans hHNτ,
                  fun r hr ↦ by
                    change τb.regR r = _
                    rw [hRRb r (by intro h; subst h; omega) (by intro h; subst h; omega)
                      (by intro h; subst h; omega) (by intro h; subst h; omega)]
                    simp [τa, τ3, τ2, τ1, show r ≠ 13 by intro h; subst h; omega,
                      show r ≠ 12 by intro h; subst h; omega,
                      show r ≠ 11 by intro h; subst h; omega,
                      show r ≠ 10 by intro h; subst h; omega, hRRτ r hr],
                  fun r hr ↦ by
                    have hr17 : r ≠ 17 := by intro h; subst h; omega
                    simp only [RealRAMState.writeRegN_regN_ne _ hr17]
                    rw [hRNb r (by rcases hr with h | h | h | h <;> omega)]; exact hRNτ r hr,
                  by simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 17)]
                     rw [hRNb 16 (by decide)]; exact h16τ,
                  by simpa using h22b_01,
                  by
                    simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 17)]
                    rw [h22b_iff]
                    have ⟨hσ1, hprev⟩ := h22τ_iff.mp h1
                    have hp_eq : mkPt (τa.regR 10) (τa.regR 11) =
                        mkPt (σ₀.arrR 2 a) (σ₀.arrR 3 a) := by simp [τa, τ3, τ2, τ1]
                    have hq_eq : mkPt (τa.regR 12) (τa.regR 13) =
                        mkPt (σ₀.arrR 2 b) (σ₀.arrR 3 b) := by simp [τa, τ3, τ2, τ1]
                    rw [hp_eq, hq_eq]
                    constructor
                    · intro hcur
                      refine ⟨hσ1, fun j hj1 hj2 ↦ ?_⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | heq
                      · exact hprev j hj1 hlt
                      · simpa [heq] using hcur
                    · rintro ⟨_, hall⟩
                      exact hall ⟨b, hb_m⟩ hab_lt (by dsimp; omega)⟩⟩)
        obtain ⟨σf, t_in, he_in, hIIf, _, ht_in⟩ := hIn
        rcases hIIf with ⟨hARf, hANf, hHRf, hHNf, hRRf, hRNf, h16f, h22f_01, h22f_iff⟩
        have h20f : σf.regN 20 = m := hRNf 20 (by decide)
        have h20σ : σ.regN 20 = m := hRN 20 (by decide)
        simp only [evalN, h20σ, h16] at h22f_iff ht_in
        refine ⟨σf, t_in, he_in, ?_, h16f,
          by simp [evalN, h20f, hRN2 20 (by decide), m],
          by simp [evalN, h20f, hRN2 20 (by decide), m],
          ⟨hARf, hANf, hHRf, hHNf, hRRf,
            fun r hr ↦ by simp [show r ≠ 16 by intro h; subst h; omega, hRNf r hr],
            by simpa using h22f_01,
            by
              simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (22 : Fin 32) ≠ 16)]
              rw [h22f_iff, h22_iff]
              constructor
              · rintro ⟨hprev, hcur⟩ i j hi hij
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact hprev i j hlt hij
                · rw [heq] at hij ⊢; exact hcur j hij j.isLt
              · intro hall
                exact ⟨fun i j hi hij ↦ hall i j (by omega) hij,
                  fun j hj _ ↦ hall ⟨a, ha_m⟩ j (by dsimp; omega) hj⟩⟩⟩
        have hc_lo : costN (.add (.reg 16) (.const 1)) = 3 := rfl
        have hc_hi : costN (.reg 20) = 1 := rfl
        have hsub_le : m - (a + 1) ≤ m := Nat.sub_le _ _
        have hmul := Nat.mul_le_mul_right (8 + Bpair) hsub_le
        simp only [hc_lo, hc_hi] at ht_in
        change t_in ≤ 1 + 3 + (m - (a + 1)) * (8 + Bpair) + (3 + 1) at ht_in
        dsimp only [Bouter]; omega)
    obtain ⟨s3, t2, he_L2, hInv2, _, ht2⟩ := hL2
    rcases hInv2 with ⟨hAR3, hAN3, hHR3, hHN3, hRR3, hRN3, h22_3_01, h22_3_iff⟩
    have h20_2 : s2.regN 20 = m := hRN2 20 (by decide)
    simp only [evalN, h20_2] at h22_3_iff ht2
    have hvis_all : s3.regN 22 = 1 ↔ ∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q := by
      rw [h22_3_iff]
      constructor
      · intro h p hp q hq
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact h i j i.isLt hlt
        · rw [heq]; exact T.visible_self (hall_reg j)
        · exact (h j i j.isLt hgt).symm
      · intro h i j _ _
        exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    refine ⟨s3, _, .seq he1 (.seq he_L1 (.iteTrue hct he_L2)), hvis_all, h22_3_01,
      hAR3, hAN3, hHR3, hHN3, hRR3, hRN3, ?_⟩
    have hc_lo : costN (.const 0) = 1 := rfl
    have hc_hi : costN (.reg 20) = 1 := rfl
    have hc_if : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
    simp only [hc_lo, hc_hi, Nat.sub_zero] at ht1 ht2
    change t1 ≤ 1 + 1 + m * (7 + 1 + (20 * (L + 2) + 110)) + (3 + 1) at ht1
    rw [hc_if]
    have hL_sq : L + 1 ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have hm_sq : m * m ≤ (m + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
    have hm_le_sq : m ≤ (m + 1) ^ 2 :=
      le_trans (Nat.le_succ m) (by rw [sq]; exact Nat.le_mul_self _)
    have ht1_exp : t1 ≤ m * (20 * (L + 1) ^ 2 + 138) + 6 := by
      have h1 : 7 + 1 + (20 * (L + 2) + 110) ≤ 20 * (L + 1) ^ 2 + 138 := by omega
      have h2 := Nat.mul_le_mul_left m h1
      omega
    have ht2_exp : t2 ≤ m * m * (8 + Bpair) + 20 * m + 6 := by
      have h1 : m * (7 + 1 + (m * (8 + Bpair) + 12)) = m * m * (8 + Bpair) + 20 * m := by ring
      dsimp only [Bouter] at ht2; omega
    have htot1 : m * (20 * (L + 1) ^ 2 + 138) + 20 * m = m * (20 * (L + 1) ^ 2 + 158) := by ring
    have hm_cross : m ≤ m * m + 1 := by
      cases m with
      | zero => omega
      | succ k => have := Nat.le_mul_self (k + 1); omega
    have hbound : m * m * (8 + Bpair) + m * (20 * (L + 1) ^ 2 + 158) ≤
        (510 * (L + 1) ^ 2 + 250) * (m + 1) ^ 2 := by
      have h1 : m * (20 * (L + 1) ^ 2 + 158) ≤
          (20 * (L + 1) ^ 2 + 158) * (m + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ m)
      have h2 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
      have hB : 8 + Bpair = 500 * (L + 1) ^ 2 + 183 := by dsimp only [Bpair]; omega
      rw [hB, h2]
      have hA : (510 * (L + 1) ^ 2 + 250) * (m * m + 2 * m + 1) =
          m * m * (510 * (L + 1) ^ 2 + 250) + m * (1020 * (L + 1) ^ 2 + 500) +
          (510 * (L + 1) ^ 2 + 250) := by ring
      rw [hA]
      have hC1 : m * m * (500 * (L + 1) ^ 2 + 183) ≤ m * m * (510 * (L + 1) ^ 2 + 250) :=
        Nat.mul_le_mul_left _ (by omega)
      have hC2 : m * (20 * (L + 1) ^ 2 + 158) ≤ m * (1020 * (L + 1) ^ 2 + 500) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    omega

end Papers.arxiv_2206_02396
