module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilityExtract

/-!
# Pairwise Visible Intervals Between Finer Cells (Unnamed Lemma at `main.tex:544-546`)

This module verifies Phase 2 (`pairAllSidesVisStmt`) and the full pure Real-RAM (`Stmt false`)
program `pairCellVisibilityProg`, proving the Unnamed Visibility Lemma at `main.tex:544-546` of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main results

* `Papers.arxiv_2206_02396.lemma_pairwise_visible_intervals`: Unnamed Lemma (`main.tex:544-546`)
  — exact deduplicated computation of all maximal terrain intervals on two finer cells `c₁, c₂`
  and all pairwise visible interval pairs in `O(n log² n)` time (achieved in linear `O(n)` time)
  and `O(n)` space on the pure algebraic Real-RAM (`Stmt false`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

private theorem exec_hhSidePairStmt (T : Terrain) (c₁ c₂ : FinerCell)
    (s₁ s₂ : Fin 4) (hh1 : (c₁.sideAt s₁).isHoriz = true) (hh2 : (c₂.sideAt s₂).isHoriz = true)
    (y1Reg y2Reg : Fin 32) (in1L in1R in2L in2R : Fin 16)
    (cnt1Reg cnt2Reg : Fin 32) (base1Expr base2Expr : NExpr) (done : Fin 4 → Fin 4 → Prop)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt1R : cnt1Reg.val < 12) (hcnt2R : cnt2Reg.val < 12)
    (hcnt1_3 : cnt1Reg ≠ 3) (hcnt2_3 : cnt2Reg ≠ 3)
    (hnot : ¬ done s₁ s₂) (σ₀ : RealRAMState)
    (hP : CellIntervalsPacked T c₁ c₂ σ₀) (hPM : PairsMatchSides T c₁ c₂ σ₀ done)
    (hb1_cost : costN base1Expr ≤ 5) (hb2_cost : costN base2Expr ≤ 5)
    (hb2_w12 : evalN base2Expr (σ₀.writeRegN 12 (evalN base1Expr σ₀)) = evalN base2Expr σ₀)
    (hy1_eq : σ₀.regR y1Reg = (c₁.sideAt s₁).coord)
    (hy2_eq : σ₀.regR y2Reg = (c₂.sideAt s₂).coord)
    (hc1_eq : σ₀.regN cnt1Reg =
      (horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo (c₁.sideAt s₁).hi).length)
    (hc2_eq : σ₀.regN cnt2Reg =
      (horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo (c₂.sideAt s₂).hi).length)
    (hB1 : ∀ i (hi : i < (horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi).length),
      σ₀.arrR in1L i = ((horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi)[i]'hi).1 ∧
      σ₀.arrR in1R i = ((horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi)[i]'hi).2)
    (hB2 : ∀ j (hj : j < (horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi).length),
      σ₀.arrR in2L j = ((horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi)[j]'hj).1 ∧
      σ₀.arrR in2R j = ((horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi)[j]'hj).2)
    (hM1 : ∀ i < σ₀.regN cnt1Reg, evalN base1Expr σ₀ + i < σ₀.regN 1 ∧
      σ₀.arrN 0 (evalN base1Expr σ₀ + i) = s₁.val ∧
      σ₀.arrR 2 (evalN base1Expr σ₀ + i) = σ₀.arrR in1L i ∧
      σ₀.arrR 3 (evalN base1Expr σ₀ + i) = σ₀.arrR in1R i)
    (hM1_inv : ∀ i < σ₀.regN 1, σ₀.arrN 0 i = s₁.val →
      ∃ k < σ₀.regN cnt1Reg, i = evalN base1Expr σ₀ + k)
    (hM2 : ∀ j < σ₀.regN cnt2Reg, evalN base2Expr σ₀ + j < σ₀.regN 2 ∧
      σ₀.arrN 1 (evalN base2Expr σ₀ + j) = s₂.val ∧
      σ₀.arrR 4 (evalN base2Expr σ₀ + j) = σ₀.arrR in2L j ∧
      σ₀.arrR 5 (evalN base2Expr σ₀ + j) = σ₀.arrR in2R j)
    (hM2_inv : ∀ j < σ₀.regN 2, σ₀.arrN 1 j = s₂.val →
      ∃ k < σ₀.regN cnt2Reg, j = evalN base2Expr σ₀ + k)
    (h14_1 : in1L ≠ 14 ∧ in1L ≠ 15 ∧ in1R ≠ 14 ∧ in1R ≠ 15)
    (h14_2 : in2L ≠ 14 ∧ in2L ≠ 15 ∧ in2R ≠ 14 ∧ in2R ≠ 15) :
    ∃ σ' t, Exec (hhSidePairStmt y1Reg y2Reg in1L in1R in2L in2R cnt1Reg cnt2Reg
        base1Expr base2Expr) σ₀ σ' t ∧
      CellIntervalsPacked T c₁ c₂ σ' ∧
      PairsMatchSides T c₁ c₂ σ' (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) ∧
      σ'.regN 3 ≤ σ₀.regN 3 + T.m ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (σ₀.regN 3 + T.m) ∧
      σ'.highN 3 ≤ max (σ₀.highN 3) (σ₀.regN 3 + T.m) ∧
      t ≤ 900 * T.m + 400 := by
  let b1 := evalN base1Expr σ₀
  let b2 := evalN base2Expr σ₀
  have hL1_le : σ₀.regN cnt1Reg ≤ T.m := hc1_eq ▸ (horizMaxIntervals_spec T (c₁.sideAt s₁) hh1).1
  have hL2_le : σ₀.regN cnt2Reg ≤ T.m := hc2_eq ▸ (horizMaxIntervals_spec T (c₂.sideAt s₂) hh2).1
  by_cases hpos : 0 < σ₀.regN cnt1Reg ∧ 0 < σ₀.regN cnt2Reg
  · have hct : evalB (.band (.nlt (.const 0) (.reg cnt1Reg)) (.nlt (.const 0) (.reg cnt2Reg))) σ₀ =
        true := by simp [evalN, hpos.1, hpos.2]
    let s1 := σ₀.writeRegN 12 b1
    let s2 := s1.writeRegN 13 b2
    have he1 : Exec (b := false) (.setN 12 base1Expr) σ₀ s1 (1 + costN base1Expr) := .setN _ _ _
    have he2 : Exec (b := false) (.setN 13 base2Expr) s1 s2 (1 + costN base2Expr) := by
      dsimp only [s2, s1, b1, b2]; rw [← hb2_w12]; exact .setN _ _ _
    have hTs2 : TerrainLoaded T s2 := ⟨by simp [s2, s1, hP.hT.1], hP.hT.2.1, hP.hT.2.2⟩
    have hvis_iff : ∀ a b c d,
        IntervalsVisible T (c₁.sideAt s₁) a b (c₂.sideAt s₂) c d ↔
        ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d,
          T.Visible (mkPt t₁ (c₁.sideAt s₁).coord) (mkPt t₂ (c₂.sideAt s₂).coord) := by
      intro a b c d; simp [intervalsVisible_iff, hh1, hh2]
    by_cases hy : (c₁.sideAt s₁).coord ≤ (c₂.sideAt s₂).coord
    · have hcy : evalB (.rle (.reg y1Reg) (.reg y2Reg)) s2 = true := by
        simp [evalR, s2, s1, hy1_eq, hy2_eq, hy]
      obtain ⟨s3, t3, he3, hsup_cnt, hsup_b, hN3, hR3, hAR3, hAN3, hHN3, hH14, hH15, ht3⟩ :=
        exec_horizIntervalsStmt T y1Reg 14 15 14 15 14 hy1R (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) s2 hTs2
      have hsup_eq : s3.regR y1Reg = (c₁.sideAt s₁).coord ∧ s3.regR 14 = T.leftX ∧
          s3.regR 15 = T.rightX :=
        ⟨(hR3 y1Reg hy1R).trans hy1_eq, (hR3 14 (by decide)).trans hP.hR14,
          (hR3 15 (by decide)).trans hP.hR15⟩
      have hsup_len : (horizMaxIntervals T (c₁.sideAt s₁).coord T.leftX T.rightX).length ≤ T.m :=
        (horizMaxIntervals_spec T (T.globalHorizSide (c₁.sideAt s₁).coord) rfl).1
      simp only [show s2.regR y1Reg = (c₁.sideAt s₁).coord from hy1_eq,
        show s2.regR 14 = T.leftX from hP.hR14, show s2.regR 15 = T.rightX from hP.hR15]
        at hsup_cnt hsup_b hH14 hH15
      have hTs3 : TerrainLoaded T s3 :=
        ⟨(hN3 0 (by decide) (by decide)).trans hTs2.1,
          fun i ↦ by rw [(hAR3 0 (by decide) (by decide)).1]; exact hP.hT.2.1 i,
          fun i ↦ by rw [(hAR3 1 (by decide) (by decide)).1]; exact hP.hT.2.2 i⟩
      have hH_hyps := horiz_pair_superlevel_hyps T hh1 hh2 hy (hc1_eq ▸ hpos.1)
      have hs3_c1 : s3.regN cnt1Reg = σ₀.regN cnt1Reg := by
        rw [hN3 cnt1Reg (by omega) (by omega)]; simp [s2, s1, show cnt1Reg ≠
          13 by omega, show cnt1Reg ≠ 12 by omega]
      have hs3_c2 : s3.regN cnt2Reg = σ₀.regN cnt2Reg := by
        rw [hN3 cnt2Reg (by omega) (by omega)]; simp [s2, s1, show cnt2Reg ≠
          13 by omega, show cnt2Reg ≠ 12 by omega]
      have hs3_b1 : s3.regN 12 = b1 := by rw [hN3 12 (by decide) (by decide)]; simp [s2, s1]
      have hs3_b2 : s3.regN 13 = b2 := by rw [hN3 13 (by decide) (by decide)]; simp [s2]
      have hs3_m0 : s3.regN 3 = σ₀.regN 3 := by rw [hN3 3 (by decide) (by decide)]; simp [s2, s1]
      have hs3_y2 : s3.regR y2Reg = (c₂.sideAt s₂).coord := (hR3 y2Reg hy2R).trans hy2_eq
      have hs3_i1L : s3.arrR in1L = σ₀.arrR in1L := (hAR3 in1L h14_1.1 h14_1.2.1).1
      have hs3_i1R : s3.arrR in1R = σ₀.arrR in1R := (hAR3 in1R h14_1.2.2.1 h14_1.2.2.2).1
      have hs3_i2L : s3.arrR in2L = σ₀.arrR in2L := (hAR3 in2L h14_2.1 h14_2.2.1).1
      have hs3_i2R : s3.arrR in2R = σ₀.arrR in2R := (hAR3 in2R h14_2.2.2.1 h14_2.2.2.2).1
      obtain ⟨s4, t4, he4, hm4_ge, hm4_le, hkeep4, hsound4, hnodup4, hcomp4,
        hN4, hR4, hAR4, hHR4, hAN4, hH42, hH43, ht4⟩ :=
        exec_horizHorizVisOrderedStmt T y1Reg y2Reg in1L in1R in2L in2R 14 15 cnt1Reg cnt2Reg 14
          12 13 false 2 3 3 hy1R hy2R (by omega) (by omega) (by decide) (by decide) (by decide)
          (by decide) (by decide) hcnt1_3.symm hcnt2_3.symm (by decide) (by decide) (by decide)
          (by decide) s3 hTs3 (by rw [hsup_eq.1, hs3_y2]; exact hy)
          (fun i hi ↦ by rw [hs3_c1, hc1_eq] at hi; rw [hs3_i1L, hs3_i1R, hsup_eq.1, (hB1 i hi).1,
            (hB1 i hi).2]; exact hH_hyps.1 i hi)
          (fun i hi ↦ by rw [hs3_c1, hc1_eq] at hi; rw [hs3_i1L, hs3_i1R, (hB1 i (by omega)).2,
            (hB1 (i + 1) hi).1]; exact hH_hyps.2.1 i hi)
          (fun j hj ↦ by rw [hs3_c2, hc2_eq] at hj; rw [hs3_i2L, hs3_i2R, hs3_y2, (hB2 j hj).1,
            (hB2 j hj).2]; exact hH_hyps.2.2.1 j hj)
          (fun j hj ↦ by rw [hs3_c2, hc2_eq] at hj; rw [hs3_i2L, hs3_i2R, (hB2 j (by omega)).2,
            (hB2 (j + 1) hj).1]; exact hH_hyps.2.2.2.1 j hj)
          (fun t ht ↦ by rw [hsup_cnt] at ht; rw [(hsup_b t ht).1,
            (hsup_b t ht).2]; exact hH_hyps.2.2.2.2.1 t ht)
          (fun t ht ↦ by
            rw [hsup_cnt] at ht
            rw [(hsup_b t (by omega)).2, (hsup_b (t + 1) ht).1]
            exact hH_hyps.2.2.2.2.2.1 t ht)
          (fun i hi ↦ by
            rw [hs3_c1, hc1_eq] at hi; obtain ⟨t, ht, ha, hb⟩ := hH_hyps.2.2.2.2.2.2.1 i hi
            exact ⟨t, hsup_cnt ▸ ht, by rw [(hsup_b t ht).1, hs3_i1L, (hB1 i hi).1]; exact ha,
              by rw [(hsup_b t ht).2, hs3_i1R, (hB1 i hi).2]; exact hb⟩)
          (fun i₁ i₂ h1 h2 t ht a b c d ↦ by
            rw [hs3_c1, hc1_eq] at h1 h2; rw [hsup_cnt] at ht
            rw [(hsup_b t ht).1, hs3_i1L, (hB1 i₁ h1).1] at a
            rw [(hsup_b t ht).2, hs3_i1R, (hB1 i₁ h1).2] at b
            rw [(hsup_b t ht).1, hs3_i1L, (hB1 i₂ h2).1] at c
            rw [(hsup_b t ht).2, hs3_i1R, (hB1 i₂ h2).2] at d
            exact hH_hyps.2.2.2.2.2.2.2.1 i₁ i₂ h1 h2 t ht a b c d)
          (fun j hj ↦ by
            rw [hs3_c2, hc2_eq] at hj; obtain ⟨u, hu, ha, hb⟩ := hH_hyps.2.2.2.2.2.2.2.2.1 j hj
            exact ⟨u, hsup_cnt ▸ hu, by rw [(hsup_b u hu).1, hs3_i2L, (hB2 j hj).1]; exact ha,
              by rw [(hsup_b u hu).2, hs3_i2R, (hB2 j hj).2]; exact hb⟩)
          (fun i hi j hj hv ↦ by
            rw [hs3_c1, hc1_eq] at hi; rw [hs3_c2, hc2_eq] at hj
            rw [hs3_i1L, hs3_i1R, hs3_i2L, hs3_i2R, hsup_eq.1, hs3_y2, (hB1 i hi).1, (hB1 i hi).2,
              (hB2 j hj).1, (hB2 j hj).2] at hv
            obtain ⟨t, ht, h1, h2, h3, h4⟩ := hH_hyps.2.2.2.2.2.2.2.2.2 i hi j hj hv
            exact ⟨t, hsup_cnt ▸ ht, by rw [(hsup_b t ht).1, hs3_i1L, (hB1 i hi).1]; exact h1,
              by rw [(hsup_b t ht).2, hs3_i1R, (hB1 i hi).2]; exact h2,
              by rw [(hsup_b t ht).1, hs3_i2L, (hB2 j hj).1]; exact h3,
              by rw [(hsup_b t ht).2, hs3_i2R, (hB2 j hj).2]; exact h4⟩)
      simp only [hs3_c1, hs3_c2, hsup_cnt, hs3_b1, hs3_b2, hs3_m0, hsup_eq.1, hs3_y2,
        hs3_i1L, hs3_i1R, hs3_i2L, hs3_i2R, emitPairVal_false,
        Prod.mk.injEq] at hm4_ge hm4_le hkeep4 hsound4 hnodup4 hcomp4 hH42 hH43 ht4
      have hP4 : CellIntervalsPacked T c₁ c₂ s4 := hP.preserve
        (fun r hr h3 ↦ (hN4 r (by omega) h3).trans ((hN3 r (by omega) (by omega)).trans
          (by simp [s2, s1, show r ≠ 13 by omega, show r ≠ 12 by omega])))
        (fun r hr ↦ (hR4 r hr).trans (hR3 r hr))
        (fun id h14 h15 ↦ ⟨(congrFun hAR4 id).trans (hAR3 id h14 h15).1,
          (congrFun hHR4 id).trans (hAR3 id h14 h15).2⟩)
        (fun id h2 h3 ↦ ⟨(hAN4 id h2 h3).1.trans (congrFun hAN3 id),
          (hAN4 id h2 h3).2.trans (congrFun hHN3 id)⟩)
        (by rw [hHR4]; exact hH14.trans (max_le (hP.hHR_bd 14) (by omega)))
        (by rw [hHR4]; exact hH15.trans (max_le (hP.hHR_bd 15) (by omega)))
      have hPM4 : PairsMatchSides T c₁ c₂ s4 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
        refine pairsMatchSides_append hnot hPM
          ((hN4 1 (by decide)
            (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2, s1])))
          ((hN4 2 (by decide)
            (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1])))
          ((congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1)
          ((congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1)
          ((congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1)
          ((congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1)
          ((hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0))
          ((hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1))
          hm4_ge (fun r hr ↦ ⟨(hkeep4 r hr).1.trans (congrFun (congrFun hAN3 2) r),
            (hkeep4 r hr).2.trans (congrFun (congrFun hAN3 3) r)⟩)
          (fun r hr1 hr2 ↦ ?_) hnodup4 (fun i j hi hj hs1 hs2 hv ↦ ?_)
        · obtain ⟨i, hi, j, hj, ⟨e1, e2⟩, hv⟩ := hsound4 r hr1 hr2
          rw [e1, e2]
          have h1 := hM1 i hi; have h2 := hM2 j hj
          have hN1_eq : s4.regN 1 = σ₀.regN 1 :=
            (hN4 1 (by decide)
              (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hN2_eq : s4.regN 2 = σ₀.regN 2 :=
            (hN4 2 (by decide)
              (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hAN0_eq : s4.arrN 0 = σ₀.arrN 0 :=
            (hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0)
          have hAN1_eq : s4.arrN 1 = σ₀.arrN 1 :=
            (hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1)
          have hAR2_eq : s4.arrR 2 = σ₀.arrR 2 :=
            (congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1
          have hAR3_eq : s4.arrR 3 = σ₀.arrR 3 :=
            (congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1
          have hAR4_eq : s4.arrR 4 = σ₀.arrR 4 :=
            (congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1
          have hAR5_eq : s4.arrR 5 = σ₀.arrR 5 :=
            (congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1
          dsimp only [b1, b2]
          rw [hN1_eq, hN2_eq, hAN0_eq, hAN1_eq, hAR2_eq, hAR3_eq, hAR4_eq, hAR5_eq,
            h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, hvis_iff]
          exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, hv⟩
        · have hN1_eq : s4.regN 1 = σ₀.regN 1 :=
          (hN4 1 (by decide) (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2,
            s1]))
          have hN2_eq : s4.regN 2 = σ₀.regN 2 :=
            (hN4 2 (by decide)
              (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hAN0_eq : s4.arrN 0 = σ₀.arrN 0 :=
            (hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0)
          have hAN1_eq : s4.arrN 1 = σ₀.arrN 1 :=
            (hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1)
          have hAR2_eq : s4.arrR 2 = σ₀.arrR 2 :=
            (congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1
          have hAR3_eq : s4.arrR 3 = σ₀.arrR 3 :=
            (congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1
          have hAR4_eq : s4.arrR 4 = σ₀.arrR 4 :=
            (congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1
          have hAR5_eq : s4.arrR 5 = σ₀.arrR 5 :=
            (congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1
          obtain ⟨k1, hk1, rfl⟩ := hM1_inv i (hN1_eq ▸ hi) (hAN0_eq ▸ hs1)
          obtain ⟨k2, hk2, rfl⟩ := hM2_inv j (hN2_eq ▸ hj) (hAN1_eq ▸ hs2)
          rw [hAR2_eq, hAR3_eq, hAR4_eq, hAR5_eq, (hM1 k1 hk1).2.2.1, (hM1 k1 hk1).2.2.2,
            (hM2 k2 hk2).2.2.1, (hM2 k2 hk2).2.2.2, hvis_iff] at hv
          obtain ⟨r, hr1, hr2, e1, e2⟩ := hcomp4 k1 hk1 k2 hk2 hv
          exact ⟨r, hr1, hr2, e1, e2⟩
      refine ⟨s4, _, .iteTrue hct (.seq he1 (.seq he2 (.iteTrue hcy (.seq he3 he4)))), hP4, hPM4,
        by omega, by rw [congrFun hHN3 2] at hH42; exact hH42.trans (max_le_max_left _ (by omega)),
        by rw [congrFun hHN3 3] at hH43; exact hH43.trans (max_le_max_left _ (by omega)), ?_⟩
      simp only [costB_band, costB_nlt, costB_rle, costN, costR]; omega
    · have hcy : evalB (.rle (.reg y1Reg) (.reg y2Reg)) s2 = false := by
        simp [evalR, s2, s1, hy1_eq, hy2_eq, hy]
      have hy' : (c₂.sideAt s₂).coord ≤ (c₁.sideAt s₁).coord := le_of_not_ge hy
      obtain ⟨s3, t3, he3, hsup_cnt, hsup_b, hN3, hR3, hAR3, hAN3, hHN3, hH14, hH15, ht3⟩ :=
        exec_horizIntervalsStmt T y2Reg 14 15 14 15 14 hy2R (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) s2 hTs2
      have hsup_eq : s3.regR y2Reg = (c₂.sideAt s₂).coord ∧ s3.regR 14 = T.leftX ∧
          s3.regR 15 = T.rightX :=
        ⟨(hR3 y2Reg hy2R).trans hy2_eq, (hR3 14 (by decide)).trans hP.hR14,
          (hR3 15 (by decide)).trans hP.hR15⟩
      have hsup_len : (horizMaxIntervals T (c₂.sideAt s₂).coord T.leftX T.rightX).length ≤ T.m :=
        (horizMaxIntervals_spec T (T.globalHorizSide (c₂.sideAt s₂).coord) rfl).1
      simp only [show s2.regR y2Reg = (c₂.sideAt s₂).coord from hy2_eq,
        show s2.regR 14 = T.leftX from hP.hR14, show s2.regR 15 = T.rightX from hP.hR15]
        at hsup_cnt hsup_b hH14 hH15
      have hTs3 : TerrainLoaded T s3 :=
        ⟨(hN3 0 (by decide) (by decide)).trans hTs2.1,
          fun i ↦ by rw [(hAR3 0 (by decide) (by decide)).1]; exact hP.hT.2.1 i,
          fun i ↦ by rw [(hAR3 1 (by decide) (by decide)).1]; exact hP.hT.2.2 i⟩
      have hH_hyps := horiz_pair_superlevel_hyps T hh2 hh1 hy' (hc2_eq ▸ hpos.2)
      have hs3_c1 : s3.regN cnt1Reg = σ₀.regN cnt1Reg := by
        rw [hN3 cnt1Reg (by omega) (by omega)]; simp [s2, s1, show cnt1Reg ≠
          13 by omega, show cnt1Reg ≠ 12 by omega]
      have hs3_c2 : s3.regN cnt2Reg = σ₀.regN cnt2Reg := by
        rw [hN3 cnt2Reg (by omega) (by omega)]; simp [s2, s1, show cnt2Reg ≠
          13 by omega, show cnt2Reg ≠ 12 by omega]
      have hs3_b1 : s3.regN 12 = b1 := by rw [hN3 12 (by decide) (by decide)]; simp [s2, s1]
      have hs3_b2 : s3.regN 13 = b2 := by rw [hN3 13 (by decide) (by decide)]; simp [s2]
      have hs3_m0 : s3.regN 3 = σ₀.regN 3 := by rw [hN3 3 (by decide) (by decide)]; simp [s2, s1]
      have hs3_y1 : s3.regR y1Reg = (c₁.sideAt s₁).coord := (hR3 y1Reg hy1R).trans hy1_eq
      have hs3_i1L : s3.arrR in1L = σ₀.arrR in1L := (hAR3 in1L h14_1.1 h14_1.2.1).1
      have hs3_i1R : s3.arrR in1R = σ₀.arrR in1R := (hAR3 in1R h14_1.2.2.1 h14_1.2.2.2).1
      have hs3_i2L : s3.arrR in2L = σ₀.arrR in2L := (hAR3 in2L h14_2.1 h14_2.2.1).1
      have hs3_i2R : s3.arrR in2R = σ₀.arrR in2R := (hAR3 in2R h14_2.2.2.1 h14_2.2.2.2).1
      obtain ⟨s4, t4, he4, hm4_ge, hm4_le, hkeep4, hsound4, hnodup4, hcomp4,
        hN4, hR4, hAR4, hHR4, hAN4, hH42, hH43, ht4⟩ :=
        exec_horizHorizVisOrderedStmt T y2Reg y1Reg in2L in2R in1L in1R 14 15 cnt2Reg cnt1Reg 14
          12 13 true 2 3 3 hy2R hy1R (by omega) (by omega) (by decide) (by decide) (by decide)
          (by decide) (by decide) hcnt2_3.symm hcnt1_3.symm (by decide) (by decide) (by decide)
          (by decide) s3 hTs3 (by rw [hsup_eq.1, hs3_y1]; exact hy')
          (fun j hj ↦ by rw [hs3_c2, hc2_eq] at hj; rw [hs3_i2L, hs3_i2R, hsup_eq.1, (hB2 j hj).1,
            (hB2 j hj).2]; exact hH_hyps.1 j hj)
          (fun j hj ↦ by rw [hs3_c2, hc2_eq] at hj; rw [hs3_i2L, hs3_i2R, (hB2 j (by omega)).2,
            (hB2 (j + 1) hj).1]; exact hH_hyps.2.1 j hj)
          (fun i hi ↦ by rw [hs3_c1, hc1_eq] at hi; rw [hs3_i1L, hs3_i1R, hs3_y1, (hB1 i hi).1,
            (hB1 i hi).2]; exact hH_hyps.2.2.1 i hi)
          (fun i hi ↦ by rw [hs3_c1, hc1_eq] at hi; rw [hs3_i1L, hs3_i1R, (hB1 i (by omega)).2,
            (hB1 (i + 1) hi).1]; exact hH_hyps.2.2.2.1 i hi)
          (fun t ht ↦ by rw [hsup_cnt] at ht; rw [(hsup_b t ht).1,
            (hsup_b t ht).2]; exact hH_hyps.2.2.2.2.1 t ht)
          (fun t ht ↦ by
            rw [hsup_cnt] at ht
            rw [(hsup_b t (by omega)).2, (hsup_b (t + 1) ht).1]
            exact hH_hyps.2.2.2.2.2.1 t ht)
          (fun j hj ↦ by
            rw [hs3_c2, hc2_eq] at hj; obtain ⟨t, ht, ha, hb⟩ := hH_hyps.2.2.2.2.2.2.1 j hj
            exact ⟨t, hsup_cnt ▸ ht, by rw [(hsup_b t ht).1, hs3_i2L, (hB2 j hj).1]; exact ha,
              by rw [(hsup_b t ht).2, hs3_i2R, (hB2 j hj).2]; exact hb⟩)
          (fun j₁ j₂ h1 h2 t ht a b c d ↦ by
            rw [hs3_c2, hc2_eq] at h1 h2; rw [hsup_cnt] at ht
            rw [(hsup_b t ht).1, hs3_i2L, (hB2 j₁ h1).1] at a
            rw [(hsup_b t ht).2, hs3_i2R, (hB2 j₁ h1).2] at b
            rw [(hsup_b t ht).1, hs3_i2L, (hB2 j₂ h2).1] at c
            rw [(hsup_b t ht).2, hs3_i2R, (hB2 j₂ h2).2] at d
            exact hH_hyps.2.2.2.2.2.2.2.1 j₁ j₂ h1 h2 t ht a b c d)
          (fun i hi ↦ by
            rw [hs3_c1, hc1_eq] at hi; obtain ⟨u, hu, ha, hb⟩ := hH_hyps.2.2.2.2.2.2.2.2.1 i hi
            exact ⟨u, hsup_cnt ▸ hu, by rw [(hsup_b u hu).1, hs3_i1L, (hB1 i hi).1]; exact ha,
              by rw [(hsup_b u hu).2, hs3_i1R, (hB1 i hi).2]; exact hb⟩)
          (fun j hj i hi hv ↦ by
            rw [hs3_c2, hc2_eq] at hj; rw [hs3_c1, hc1_eq] at hi
            rw [hs3_i2L, hs3_i2R, hs3_i1L, hs3_i1R, hsup_eq.1, hs3_y1, (hB2 j hj).1, (hB2 j hj).2,
              (hB1 i hi).1, (hB1 i hi).2] at hv
            obtain ⟨t, ht, h1, h2, h3, h4⟩ := hH_hyps.2.2.2.2.2.2.2.2.2 j hj i hi hv
            exact ⟨t, hsup_cnt ▸ ht, by rw [(hsup_b t ht).1, hs3_i2L, (hB2 j hj).1]; exact h1,
              by rw [(hsup_b t ht).2, hs3_i2R, (hB2 j hj).2]; exact h2,
              by rw [(hsup_b t ht).1, hs3_i1L, (hB1 i hi).1]; exact h3,
              by rw [(hsup_b t ht).2, hs3_i1R, (hB1 i hi).2]; exact h4⟩)
      simp only [hs3_c1, hs3_c2, hsup_cnt, hs3_b1, hs3_b2, hs3_m0, hsup_eq.1, hs3_y1,
        hs3_i1L, hs3_i1R, hs3_i2L, hs3_i2R, emitPairVal_true, Prod.mk.injEq]
        at hm4_ge hm4_le hkeep4 hsound4 hnodup4 hcomp4 hH42 hH43 ht4
      have hP4 : CellIntervalsPacked T c₁ c₂ s4 := hP.preserve
        (fun r hr h3 ↦ (hN4 r (by omega) h3).trans ((hN3 r (by omega) (by omega)).trans
          (by simp [s2, s1, show r ≠ 13 by omega, show r ≠ 12 by omega])))
        (fun r hr ↦ (hR4 r hr).trans (hR3 r hr))
        (fun id h14 h15 ↦ ⟨(congrFun hAR4 id).trans (hAR3 id h14 h15).1,
          (congrFun hHR4 id).trans (hAR3 id h14 h15).2⟩)
        (fun id h2 h3 ↦ ⟨(hAN4 id h2 h3).1.trans (congrFun hAN3 id),
          (hAN4 id h2 h3).2.trans (congrFun hHN3 id)⟩)
        (by rw [hHR4]; exact hH14.trans (max_le (hP.hHR_bd 14) (by omega)))
        (by rw [hHR4]; exact hH15.trans (max_le (hP.hHR_bd 15) (by omega)))
      have hPM4 : PairsMatchSides T c₁ c₂ s4 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
        refine pairsMatchSides_append hnot hPM
          ((hN4 1 (by decide)
            (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2, s1])))
          ((hN4 2 (by decide)
            (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1])))
          ((congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1)
          ((congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1)
          ((congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1)
          ((congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1)
          ((hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0))
          ((hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1))
          hm4_ge (fun r hr ↦ ⟨(hkeep4 r hr).1.trans (congrFun (congrFun hAN3 2) r),
            (hkeep4 r hr).2.trans (congrFun (congrFun hAN3 3) r)⟩)
          (fun r hr1 hr2 ↦ ?_) hnodup4 (fun i j hi hj hs1 hs2 hv ↦ ?_)
        · obtain ⟨j, hj, i, hi, ⟨e1, e2⟩, ⟨t₂, ht₂, t₁, ht₁, hv⟩⟩ := hsound4 r hr1 hr2
          rw [e1, e2]
          have h1 := hM1 i hi; have h2 := hM2 j hj
          have hN1_eq : s4.regN 1 = σ₀.regN 1 :=
            (hN4 1 (by decide)
              (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hN2_eq : s4.regN 2 = σ₀.regN 2 :=
            (hN4 2 (by decide)
              (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hAN0_eq : s4.arrN 0 = σ₀.arrN 0 :=
            (hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0)
          have hAN1_eq : s4.arrN 1 = σ₀.arrN 1 :=
            (hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1)
          have hAR2_eq : s4.arrR 2 = σ₀.arrR 2 :=
            (congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1
          have hAR3_eq : s4.arrR 3 = σ₀.arrR 3 :=
            (congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1
          have hAR4_eq : s4.arrR 4 = σ₀.arrR 4 :=
            (congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1
          have hAR5_eq : s4.arrR 5 = σ₀.arrR 5 :=
            (congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1
          dsimp only [b1, b2]
          rw [hN1_eq, hN2_eq, hAN0_eq, hAN1_eq, hAR2_eq, hAR3_eq, hAR4_eq, hAR5_eq,
            h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, hvis_iff]
          exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, t₁, ht₁, t₂, ht₂, hv.symm⟩
        · have hN1_eq : s4.regN 1 = σ₀.regN 1 :=
          (hN4 1 (by decide) (by decide)).trans ((hN3 1 (by decide) (by decide)).trans (by simp [s2,
            s1]))
          have hN2_eq : s4.regN 2 = σ₀.regN 2 :=
            (hN4 2 (by decide)
              (by decide)).trans ((hN3 2 (by decide) (by decide)).trans (by simp [s2, s1]))
          have hAN0_eq : s4.arrN 0 = σ₀.arrN 0 :=
            (hAN4 0 (by decide) (by decide)).1.trans (congrFun hAN3 0)
          have hAN1_eq : s4.arrN 1 = σ₀.arrN 1 :=
            (hAN4 1 (by decide) (by decide)).1.trans (congrFun hAN3 1)
          have hAR2_eq : s4.arrR 2 = σ₀.arrR 2 :=
            (congrFun hAR4 2).trans (hAR3 2 (by decide) (by decide)).1
          have hAR3_eq : s4.arrR 3 = σ₀.arrR 3 :=
            (congrFun hAR4 3).trans (hAR3 3 (by decide) (by decide)).1
          have hAR4_eq : s4.arrR 4 = σ₀.arrR 4 :=
            (congrFun hAR4 4).trans (hAR3 4 (by decide) (by decide)).1
          have hAR5_eq : s4.arrR 5 = σ₀.arrR 5 :=
            (congrFun hAR4 5).trans (hAR3 5 (by decide) (by decide)).1
          obtain ⟨k1, hk1, rfl⟩ := hM1_inv i (hN1_eq ▸ hi) (hAN0_eq ▸ hs1)
          obtain ⟨k2, hk2, rfl⟩ := hM2_inv j (hN2_eq ▸ hj) (hAN1_eq ▸ hs2)
          rw [hAR2_eq, hAR3_eq, hAR4_eq, hAR5_eq, (hM1 k1 hk1).2.2.1, (hM1 k1 hk1).2.2.2,
            (hM2 k2 hk2).2.2.1, (hM2 k2 hk2).2.2.2, hvis_iff] at hv
          obtain ⟨t₁, ht₁, t₂, ht₂, hv⟩ := hv
          obtain ⟨r, hr1, hr2, e1, e2⟩ := hcomp4 k2 hk2 k1 hk1 ⟨t₂, ht₂, t₁, ht₁, hv.symm⟩
          exact ⟨r, hr1, hr2, e1, e2⟩
      refine ⟨s4, _, .iteTrue hct (.seq he1 (.seq he2 (.iteFalse hcy (.seq he3 he4)))), hP4, hPM4,
        by omega, by rw [congrFun hHN3 2] at hH42; exact hH42.trans (max_le_max_left _ (by omega)),
        by rw [congrFun hHN3 3] at hH43; exact hH43.trans (max_le_max_left _ (by omega)), ?_⟩
      simp only [costB_band, costB_nlt, costB_rle, costN, costR]; omega
  · have hcf : evalB (.band (.nlt (.const 0) (.reg cnt1Reg)) (.nlt (.const 0) (.reg cnt2Reg))) σ₀ =
        false := by
      simp only [evalB_band, evalB_nlt, evalN]; rcases not_and_or.mp hpos with h | h <;> simp [h]
    have hPM' : PairsMatchSides T c₁ c₂ σ₀ (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) :=
      pairsMatchSides_append hnot hPM rfl rfl rfl rfl rfl rfl rfl rfl (le_refl _)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ h1 h2 ↦ by omega) (fun _ _ _ h12 h2 ↦ by omega)
        (fun i j hi hj hs1 hs2 _ ↦ by
          obtain ⟨k1, hk1, _⟩ := hM1_inv i hi hs1; obtain ⟨k2, hk2, _⟩ := hM2_inv j hj hs2
          exact (hpos ⟨Nat.zero_lt_of_lt hk1, Nat.zero_lt_of_lt hk2⟩).elim)
    refine ⟨σ₀, _, .iteFalse hcf (.skip σ₀), hP, hPM', Nat.le_add_right _ _,
      le_max_left _ _, le_max_left _ _, by simp [costN]⟩

private theorem exec_hvSidePairStmt_c1H (T : Terrain) (c₁ c₂ : FinerCell)
    (s₁ s₂ : Fin 4) (hh1 : (c₁.sideAt s₁).isHoriz = true) (hv2 : (c₂.sideAt s₂).isHoriz = false)
    (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16) (cntReg flagReg : Fin 32)
    (base1Expr base2Expr : NExpr) (done : Fin 4 → Fin 4 → Prop)
    (hyR : yReg.val < 16) (hqxR : qxReg.val < 16) (hqyR : qyReg.val < 16)
    (hcntR : cntReg.val < 12) (hcnt3 : cntReg ≠ 3) (hnot : ¬ done s₁ s₂) (σ₀ : RealRAMState)
    (hP : CellIntervalsPacked T c₁ c₂ σ₀) (hPM : PairsMatchSides T c₁ c₂ σ₀ done)
    (hb1_cost : costN base1Expr ≤ 5) (hb2_cost : costN base2Expr ≤ 5)
    (hb2_w12 : evalN base2Expr (σ₀.writeRegN 12 (evalN base1Expr σ₀)) = evalN base2Expr σ₀)
    (hy_eq : σ₀.regR yReg = (c₁.sideAt s₁).coord)
    (hqx_eq : σ₀.regR qxReg = (c₂.sideAt s₂).coord)
    (hc_eq : σ₀.regN cntReg =
      (horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo (c₁.sideAt s₁).hi).length)
    (hB : ∀ i (hi : i < (horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi).length),
      σ₀.arrR inL i = ((horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi)[i]'hi).1 ∧
      σ₀.arrR inR i = ((horizMaxIntervals T (c₁.sideAt s₁).coord (c₁.sideAt s₁).lo
        (c₁.sideAt s₁).hi)[i]'hi).2)
    (hM1 : ∀ i < σ₀.regN cntReg, evalN base1Expr σ₀ + i < σ₀.regN 1 ∧
      σ₀.arrN 0 (evalN base1Expr σ₀ + i) = s₁.val ∧
      σ₀.arrR 2 (evalN base1Expr σ₀ + i) = σ₀.arrR inL i ∧
      σ₀.arrR 3 (evalN base1Expr σ₀ + i) = σ₀.arrR inR i)
    (hM1_inv : ∀ i < σ₀.regN 1, σ₀.arrN 0 i = s₁.val →
      ∃ k < σ₀.regN cntReg, i = evalN base1Expr σ₀ + k)
    (hV2 : σ₀.regN flagReg = 1 →
      evalN base2Expr σ₀ < σ₀.regN 2 ∧ σ₀.arrN 1 (evalN base2Expr σ₀) = s₂.val ∧
      σ₀.arrR 4 (evalN base2Expr σ₀) = σ₀.regR qyReg ∧
      IsMaximalTerrainInterval T (c₂.sideAt s₂) (σ₀.regR qyReg) (σ₀.arrR 5 (evalN base2Expr σ₀)))
    (hV2_inv : ∀ j < σ₀.regN 2, σ₀.arrN 1 j = s₂.val →
      σ₀.regN flagReg = 1 ∧ j = evalN base2Expr σ₀) :
    ∃ σ' t, Exec (hvSidePairStmt yReg qxReg qyReg inL inR cntReg flagReg base1Expr base2Expr false)
        σ₀ σ' t ∧
      CellIntervalsPacked T c₁ c₂ σ' ∧
      PairsMatchSides T c₁ c₂ σ' (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) ∧
      σ'.regN 3 ≤ σ₀.regN 3 + T.m ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (σ₀.regN 3 + T.m) ∧
      σ'.highN 3 ≤ max (σ₀.highN 3) (σ₀.regN 3 + T.m) ∧
      t ≤ 400 * T.m + 350 := by
  let b1 := evalN base1Expr σ₀; let b2 := evalN base2Expr σ₀
  have hL_le : σ₀.regN cntReg ≤ T.m := hc_eq ▸ (horizMaxIntervals_spec T (c₁.sideAt s₁) hh1).1
  by_cases hfl : σ₀.regN flagReg = 1
  · have hct : evalB (.neq (.reg flagReg) (.const 1)) σ₀ = true := by simp [evalN, hfl]
    obtain ⟨hb2_lt, hb2_s, hb2_a, hM_v⟩ := hV2 hfl
    have hq_mem : mkPt (σ₀.regR qxReg) (σ₀.regR qyReg) ∈ T.region := by
      rw [hqx_eq]
      simpa [hv2] using hM_v.2.2.2.1 (σ₀.regR qyReg) ⟨le_refl _, hM_v.2.1⟩
    let s1 := σ₀.writeRegN 12 b1; let s2 := s1.writeRegN 13 b2
    have he1 : Exec (b := false) (.setN 12 base1Expr) σ₀ s1 (1 + costN base1Expr) := .setN _ _ _
    have he2 : Exec (b := false) (.setN 13 base2Expr) s1 s2 (1 + costN base2Expr) := by
      dsimp only [s2, s1, b1, b2]; rw [← hb2_w12]; exact .setN _ _ _
    have hTs2 : TerrainLoaded T s2 := ⟨by simp [s2, s1, hP.hT.1], hP.hT.2.1, hP.hT.2.2⟩
    have hS1 := horizMaxIntervals_spec T (c₁.sideAt s₁) hh1
    have hvalid1 : ∀ i < s2.regN cntReg, s2.arrR inL i ≤ s2.arrR inR i ∧
        ∀ x ∈ Set.Icc (s2.arrR inL i) (s2.arrR inR i), mkPt x (s2.regR yReg) ∈ T.region := by
      intro i hi
      have hi' : i < σ₀.regN cntReg := by
        simpa [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega] using hi
      have hiL := hc_eq ▸ hi'
      have hm := (hS1.2.2.2 _ _).mp (List.getElem_mem hiL)
      simp only [s2, s1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regR, hy_eq,
        (hB i hiL).1, (hB i hiL).2]
      exact ⟨hm.2.1, fun x hx ↦ by simpa [hh1] using hm.2.2.2.1 x hx⟩
    have hsep1 : ∀ i, i + 1 < s2.regN cntReg → s2.arrR inR i < s2.arrR inL (i + 1) := by
      intro i hi
      have hi' : i + 1 < σ₀.regN cntReg := by
        simpa [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega] using hi
      have hiL := hc_eq ▸ hi'
      simp only [s2, s1, RealRAMState.writeRegN_arrR, (hB i (by omega)).2, (hB (i + 1) hiL).1]
      exact hS1.2.2.1 i hiL
    obtain ⟨s3, t3, he3, hm3_ge, hm3_le, hkeep3, hsound3, hnodup3, hcomp3,
      hN3, hR3, hAR3, hHR3, hAN3, hH32, hH33, ht3⟩ :=
      exec_horizPointVisStmt T yReg qxReg qyReg inL inR cntReg 12 13 false 2 3 3
        hyR hqxR hqyR (by omega) (by decide) (by decide) (by decide) (by decide)
        hcnt3.symm (by decide) (by decide) (by decide) s2 hTs2 hq_mem hvalid1 hsep1
    have hs2_c : s2.regN cntReg = σ₀.regN cntReg := by
      simp [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega]
    have hs2_m0 : s2.regN 3 = σ₀.regN 3 := by simp [s2, s1]
    simp only [hs2_c, hs2_m0, show s2.regN 12 = b1 by simp [s2, s1],
      show s2.regN 13 = b2 by simp [s2], show s2.regR yReg = (c₁.sideAt s₁).coord from hy_eq,
      show s2.regR qxReg = (c₂.sideAt s₂).coord from hqx_eq, emitPairVal_false,
      Nat.add_zero, Prod.mk.injEq]
      at hm3_ge hm3_le hkeep3 hsound3 hnodup3 hcomp3 hH32 hH33 ht3
    have hvis_eq : ∀ i (hi : i < σ₀.regN cntReg),
        IntervalsVisible T (c₁.sideAt s₁) (σ₀.arrR inL i) (σ₀.arrR inR i)
          (c₂.sideAt s₂) (σ₀.regR qyReg) (σ₀.arrR 5 b2) ↔
        ∃ u ∈ Set.Icc (σ₀.arrR inL i) (σ₀.arrR inR i),
          T.Visible (mkPt u (c₁.sideAt s₁).coord) (mkPt (c₂.sideAt s₂).coord (σ₀.regR qyReg)) := by
      intro i hi
      simp only [intervalsVisible_iff, CellSide.point_eq_ite, hh1, hv2, ↓reduceIte,
        Bool.false_eq_true]
      constructor
      · rintro ⟨u, hu, y, hy, hv⟩
        have hu_reg := (hvalid1 i (hs2_c.symm ▸ hi)).2 u hu
        rw [show s2.regR yReg = (c₁.sideAt s₁).coord from hy_eq] at hu_reg
        exact ⟨u, hu, ((vertical_interval_visible_iff hM_v.2.1
          (fun z hz ↦ by simpa [hv2] using hM_v.2.2.2.1 z hz) hu_reg).mp
          ⟨y, hy, hv.symm⟩).symm⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u, hu, σ₀.regR qyReg, ⟨le_refl _, hM_v.2.1⟩, hv⟩
    have hP3 : CellIntervalsPacked T c₁ c₂ s3 := hP.preserve
      (fun r hr h3 ↦ (hN3 r (by omega) h3).trans (by simp [s2, s1, show r ≠ 13 by omega, show r ≠
        12 by omega]))
      hR3 (fun id _ _ ↦ ⟨congrFun hAR3 id, congrFun hHR3 id⟩) hAN3
      (by rw [hHR3]; exact hP.hHR_bd 14) (by rw [hHR3]; exact hP.hHR_bd 15)
    have hN1_eq : s3.regN 1 = σ₀.regN 1 := (hN3 1 (by decide) (by decide)).trans (by simp [s2, s1])
    have hN2_eq : s3.regN 2 = σ₀.regN 2 := (hN3 2 (by decide) (by decide)).trans (by simp [s2, s1])
    have hAN0_eq : s3.arrN 0 = σ₀.arrN 0 := (hAN3 0 (by decide) (by decide)).1
    have hAN1_eq : s3.arrN 1 = σ₀.arrN 1 := (hAN3 1 (by decide) (by decide)).1
    have hPM3 : PairsMatchSides T c₁ c₂ s3 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
      refine pairsMatchSides_append hnot hPM hN1_eq hN2_eq (congrFun hAR3 2) (congrFun hAR3 3)
        (congrFun hAR3 4) (congrFun hAR3 5) hAN0_eq hAN1_eq hm3_ge hkeep3
        (fun r hr1 hr2 ↦ ?_) hnodup3 (fun i j hi hj hs1 hs2 hv ↦ ?_)
      · obtain ⟨i, hi, ⟨e1, e2⟩, hv⟩ := hsound3 r hr1 hr2
        rw [e1, e2, hN1_eq, hN2_eq, hAN0_eq, hAN1_eq, hAR3]
        have h1 := hM1 i hi
        simp only [s2, s1, RealRAMState.writeRegN_arrR]
        dsimp only [b1, b2]
        rw [h1.2.2.1, h1.2.2.2, hb2_a]
        exact ⟨h1.1, hb2_lt, h1.2.1, hb2_s, (hvis_eq i hi).mpr hv⟩
      · obtain ⟨k, hk, rfl⟩ := hM1_inv i (hN1_eq ▸ hi) (hAN0_eq ▸ hs1)
        obtain ⟨_, rfl⟩ := hV2_inv j (hN2_eq ▸ hj) (hAN1_eq ▸ hs2)
        rw [hAR3] at hv
        simp only [s2, s1, RealRAMState.writeRegN_arrR] at hv
        rw [(hM1 k hk).2.2.1, (hM1 k hk).2.2.2, hb2_a] at hv
        have hv' := (hvis_eq k hk).mp hv
        obtain ⟨r, hr1, hr2, e1, e2⟩ := hcomp3 k hk hv'
        exact ⟨r, hr1, hr2, e1, e2⟩
    refine ⟨s3, _, .iteTrue hct (.seq he1 (.seq he2 he3)), hP3, hPM3, by omega,
      hH32.trans (max_le_max_left _ (by omega)), hH33.trans (max_le_max_left _ (by omega)), ?_⟩
    simp only [costB_neq, costN]; omega
  · have hcf : evalB (.neq (.reg flagReg) (.const 1)) σ₀ = false := by simp [evalN, hfl]
    have hPM' : PairsMatchSides T c₁ c₂ σ₀ (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) :=
      pairsMatchSides_append hnot hPM rfl rfl rfl rfl rfl rfl rfl rfl (le_refl _)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ h1 h2 ↦ by omega) (fun _ _ _ h12 h2 ↦ by omega)
        (fun _ j _ hj _ hs2 _ ↦ (hfl (hV2_inv j hj hs2).1).elim)
    refine ⟨σ₀, _, .iteFalse hcf (.skip σ₀), hP, hPM', Nat.le_add_right _ _,
      le_max_left _ _, le_max_left _ _, by simp [costN]⟩

private theorem exec_hvSidePairStmt_c2H (T : Terrain) (c₁ c₂ : FinerCell)
    (s₁ s₂ : Fin 4) (hv1 : (c₁.sideAt s₁).isHoriz = false) (hh2 : (c₂.sideAt s₂).isHoriz = true)
    (yReg qxReg qyReg : Fin 32) (inL inR : Fin 16) (cntReg flagReg : Fin 32)
    (base1Expr base2Expr : NExpr) (done : Fin 4 → Fin 4 → Prop)
    (hyR : yReg.val < 16) (hqxR : qxReg.val < 16) (hqyR : qyReg.val < 16)
    (hcntR : cntReg.val < 12) (hcnt3 : cntReg ≠ 3) (hnot : ¬ done s₁ s₂) (σ₀ : RealRAMState)
    (hP : CellIntervalsPacked T c₁ c₂ σ₀) (hPM : PairsMatchSides T c₁ c₂ σ₀ done)
    (hb1_cost : costN base1Expr ≤ 5) (hb2_cost : costN base2Expr ≤ 5)
    (hb2_w12 : evalN base2Expr (σ₀.writeRegN 12 (evalN base1Expr σ₀)) = evalN base2Expr σ₀)
    (hy_eq : σ₀.regR yReg = (c₂.sideAt s₂).coord)
    (hqx_eq : σ₀.regR qxReg = (c₁.sideAt s₁).coord)
    (hc_eq : σ₀.regN cntReg =
      (horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo (c₂.sideAt s₂).hi).length)
    (hB : ∀ j (hj : j < (horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi).length),
      σ₀.arrR inL j = ((horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi)[j]'hj).1 ∧
      σ₀.arrR inR j = ((horizMaxIntervals T (c₂.sideAt s₂).coord (c₂.sideAt s₂).lo
        (c₂.sideAt s₂).hi)[j]'hj).2)
    (hM2 : ∀ j < σ₀.regN cntReg, evalN base2Expr σ₀ + j < σ₀.regN 2 ∧
      σ₀.arrN 1 (evalN base2Expr σ₀ + j) = s₂.val ∧
      σ₀.arrR 4 (evalN base2Expr σ₀ + j) = σ₀.arrR inL j ∧
      σ₀.arrR 5 (evalN base2Expr σ₀ + j) = σ₀.arrR inR j)
    (hM2_inv : ∀ j < σ₀.regN 2, σ₀.arrN 1 j = s₂.val →
      ∃ k < σ₀.regN cntReg, j = evalN base2Expr σ₀ + k)
    (hV1 : σ₀.regN flagReg = 1 →
      evalN base1Expr σ₀ < σ₀.regN 1 ∧ σ₀.arrN 0 (evalN base1Expr σ₀) = s₁.val ∧
      σ₀.arrR 2 (evalN base1Expr σ₀) = σ₀.regR qyReg ∧
      IsMaximalTerrainInterval T (c₁.sideAt s₁) (σ₀.regR qyReg) (σ₀.arrR 3 (evalN base1Expr σ₀)))
    (hV1_inv : ∀ i < σ₀.regN 1, σ₀.arrN 0 i = s₁.val →
      σ₀.regN flagReg = 1 ∧ i = evalN base1Expr σ₀) :
    ∃ σ' t, Exec (hvSidePairStmt yReg qxReg qyReg inL inR cntReg flagReg base1Expr base2Expr true)
        σ₀ σ' t ∧
      CellIntervalsPacked T c₁ c₂ σ' ∧
      PairsMatchSides T c₁ c₂ σ' (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) ∧
      σ'.regN 3 ≤ σ₀.regN 3 + T.m ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (σ₀.regN 3 + T.m) ∧
      σ'.highN 3 ≤ max (σ₀.highN 3) (σ₀.regN 3 + T.m) ∧
      t ≤ 400 * T.m + 350 := by
  let b1 := evalN base1Expr σ₀; let b2 := evalN base2Expr σ₀
  have hL_le : σ₀.regN cntReg ≤ T.m := hc_eq ▸ (horizMaxIntervals_spec T (c₂.sideAt s₂) hh2).1
  by_cases hfl : σ₀.regN flagReg = 1
  · have hct : evalB (.neq (.reg flagReg) (.const 1)) σ₀ = true := by simp [evalN, hfl]
    obtain ⟨hb1_lt, hb1_s, hb1_a, hM_v⟩ := hV1 hfl
    have hq_mem : mkPt (σ₀.regR qxReg) (σ₀.regR qyReg) ∈ T.region := by
      rw [hqx_eq]
      simpa [hv1] using hM_v.2.2.2.1 (σ₀.regR qyReg) ⟨le_refl _, hM_v.2.1⟩
    let s1 := σ₀.writeRegN 12 b1; let s2 := s1.writeRegN 13 b2
    have he1 : Exec (b := false) (.setN 12 base1Expr) σ₀ s1 (1 + costN base1Expr) := .setN _ _ _
    have he2 : Exec (b := false) (.setN 13 base2Expr) s1 s2 (1 + costN base2Expr) := by
      dsimp only [s2, s1, b1, b2]; rw [← hb2_w12]; exact .setN _ _ _
    have hTs2 : TerrainLoaded T s2 := ⟨by simp [s2, s1, hP.hT.1], hP.hT.2.1, hP.hT.2.2⟩
    have hS2 := horizMaxIntervals_spec T (c₂.sideAt s₂) hh2
    have hvalid2 : ∀ j < s2.regN cntReg, s2.arrR inL j ≤ s2.arrR inR j ∧
        ∀ x ∈ Set.Icc (s2.arrR inL j) (s2.arrR inR j), mkPt x (s2.regR yReg) ∈ T.region := by
      intro j hj
      have hj' : j < σ₀.regN cntReg := by
        simpa [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega] using hj
      have hjL := hc_eq ▸ hj'
      have hm := (hS2.2.2.2 _ _).mp (List.getElem_mem hjL)
      simp only [s2, s1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regR, hy_eq,
        (hB j hjL).1, (hB j hjL).2]
      exact ⟨hm.2.1, fun x hx ↦ by simpa [hh2] using hm.2.2.2.1 x hx⟩
    have hsep2 : ∀ j, j + 1 < s2.regN cntReg → s2.arrR inR j < s2.arrR inL (j + 1) := by
      intro j hj
      have hj' : j + 1 < σ₀.regN cntReg := by
        simpa [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega] using hj
      have hjL := hc_eq ▸ hj'
      simp only [s2, s1, RealRAMState.writeRegN_arrR, (hB j (by omega)).2, (hB (j + 1) hjL).1]
      exact hS2.2.2.1 j hjL
    obtain ⟨s3, t3, he3, hm3_ge, hm3_le, hkeep3, hsound3, hnodup3, hcomp3,
      hN3, hR3, hAR3, hHR3, hAN3, hH32, hH33, ht3⟩ :=
      exec_horizPointVisStmt T yReg qxReg qyReg inL inR cntReg 12 13 true 2 3 3
        hyR hqxR hqyR (by omega) (by decide) (by decide) (by decide) (by decide)
        hcnt3.symm (by decide) (by decide) (by decide) s2 hTs2 hq_mem hvalid2 hsep2
    have hs2_c : s2.regN cntReg = σ₀.regN cntReg := by
      simp [s2, s1, show cntReg ≠ 13 by omega, show cntReg ≠ 12 by omega]
    have hs2_m0 : s2.regN 3 = σ₀.regN 3 := by simp [s2, s1]
    simp only [hs2_c, hs2_m0, show s2.regN 12 = b1 by simp [s2, s1],
      show s2.regN 13 = b2 by simp [s2], show s2.regR yReg = (c₂.sideAt s₂).coord from hy_eq,
      show s2.regR qxReg = (c₁.sideAt s₁).coord from hqx_eq, emitPairVal_true,
      Nat.add_zero, Prod.mk.injEq] at hm3_ge hm3_le hkeep3 hsound3 hnodup3 hcomp3 hH32 hH33 ht3
    have hvis_eq : ∀ j (hj : j < σ₀.regN cntReg),
        IntervalsVisible T (c₁.sideAt s₁) (σ₀.regR qyReg) (σ₀.arrR 3 b1)
          (c₂.sideAt s₂) (σ₀.arrR inL j) (σ₀.arrR inR j) ↔
        ∃ u ∈ Set.Icc (σ₀.arrR inL j) (σ₀.arrR inR j),
          T.Visible (mkPt u (c₂.sideAt s₂).coord) (mkPt (c₁.sideAt s₁).coord (σ₀.regR qyReg)) := by
      intro j hj
      simp only [intervalsVisible_iff, CellSide.point_eq_ite, hv1, hh2, ↓reduceIte,
        Bool.false_eq_true]
      constructor
      · rintro ⟨y, hy, u, hu, hv⟩
        have hu_reg := (hvalid2 j (hs2_c.symm ▸ hj)).2 u hu
        rw [show s2.regR yReg = (c₂.sideAt s₂).coord from hy_eq] at hu_reg
        exact ⟨u, hu, ((vertical_interval_visible_iff hM_v.2.1
          (fun z hz ↦ by simpa [hv1] using hM_v.2.2.2.1 z hz) hu_reg).mp
          ⟨y, hy, hv⟩).symm⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨σ₀.regR qyReg, ⟨le_refl _, hM_v.2.1⟩, u, hu, hv.symm⟩
    have hP3 : CellIntervalsPacked T c₁ c₂ s3 := hP.preserve
      (fun r hr h3 ↦ (hN3 r (by omega) h3).trans (by simp [s2, s1, show r ≠ 13 by omega, show r ≠
        12 by omega]))
      hR3 (fun id _ _ ↦ ⟨congrFun hAR3 id, congrFun hHR3 id⟩) hAN3
      (by rw [hHR3]; exact hP.hHR_bd 14) (by rw [hHR3]; exact hP.hHR_bd 15)
    have hN1_eq : s3.regN 1 = σ₀.regN 1 := (hN3 1 (by decide) (by decide)).trans (by simp [s2, s1])
    have hN2_eq : s3.regN 2 = σ₀.regN 2 := (hN3 2 (by decide) (by decide)).trans (by simp [s2, s1])
    have hAN0_eq : s3.arrN 0 = σ₀.arrN 0 := (hAN3 0 (by decide) (by decide)).1
    have hAN1_eq : s3.arrN 1 = σ₀.arrN 1 := (hAN3 1 (by decide) (by decide)).1
    have hPM3 : PairsMatchSides T c₁ c₂ s3 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
      refine pairsMatchSides_append hnot hPM hN1_eq hN2_eq (congrFun hAR3 2) (congrFun hAR3 3)
        (congrFun hAR3 4) (congrFun hAR3 5) hAN0_eq hAN1_eq hm3_ge hkeep3
        (fun r hr1 hr2 ↦ ?_) hnodup3 (fun i j hi hj hs1 hs2 hv ↦ ?_)
      · obtain ⟨j, hj, ⟨e1, e2⟩, hv⟩ := hsound3 r hr1 hr2
        rw [e1, e2, hN1_eq, hN2_eq, hAN0_eq, hAN1_eq, hAR3]
        have h2 := hM2 j hj
        simp only [s2, s1, RealRAMState.writeRegN_arrR]
        dsimp only [b1, b2]
        rw [hb1_a, h2.2.2.1, h2.2.2.2]
        exact ⟨hb1_lt, h2.1, hb1_s, h2.2.1, (hvis_eq j hj).mpr hv⟩
      · obtain ⟨_, rfl⟩ := hV1_inv i (hN1_eq ▸ hi) (hAN0_eq ▸ hs1)
        obtain ⟨k, hk, rfl⟩ := hM2_inv j (hN2_eq ▸ hj) (hAN1_eq ▸ hs2)
        rw [hAR3] at hv
        simp only [s2, s1, RealRAMState.writeRegN_arrR] at hv
        rw [hb1_a, (hM2 k hk).2.2.1, (hM2 k hk).2.2.2] at hv
        have hv' := (hvis_eq k hk).mp hv
        obtain ⟨r, hr1, hr2, e1, e2⟩ := hcomp3 k hk hv'
        exact ⟨r, hr1, hr2, e1, e2⟩
    refine ⟨s3, _, .iteTrue hct (.seq he1 (.seq he2 he3)), hP3, hPM3, by omega,
      hH32.trans (max_le_max_left _ (by omega)), hH33.trans (max_le_max_left _ (by omega)), ?_⟩
    simp only [costB_neq, costN]; omega
  · have hcf : evalB (.neq (.reg flagReg) (.const 1)) σ₀ = false := by simp [evalN, hfl]
    have hPM' : PairsMatchSides T c₁ c₂ σ₀ (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) :=
      pairsMatchSides_append hnot hPM rfl rfl rfl rfl rfl rfl rfl rfl (le_refl _)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ h1 h2 ↦ by omega) (fun _ _ _ h12 h2 ↦ by omega)
        (fun i _ hi _ hs1 _ _ ↦ (hfl (hV1_inv i hi hs1).1).elim)
    refine ⟨σ₀, _, .iteFalse hcf (.skip σ₀), hP, hPM', Nat.le_add_right _ _,
      le_max_left _ _, le_max_left _ _, by simp [costN]⟩

private theorem exec_vvSidePairStmt (T : Terrain) (c₁ c₂ : FinerCell)
    (s₁ s₂ : Fin 4) (hv1 : (c₁.sideAt s₁).isHoriz = false) (hv2 : (c₂.sideAt s₂).isHoriz = false)
    (f1Reg f2Reg x1Reg y1Reg x2Reg y2Reg : Fin 32) (base1Expr base2Expr : NExpr)
    (done : Fin 4 → Fin 4 → Prop)
    (hx1R : x1Reg.val < 16) (hy1R : y1Reg.val < 16) (hx2R : x2Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hnot : ¬ done s₁ s₂) (σ₀ : RealRAMState)
    (hP : CellIntervalsPacked T c₁ c₂ σ₀) (hPM : PairsMatchSides T c₁ c₂ σ₀ done)
    (hb1_cost : costN base1Expr ≤ 5) (hb2_cost : costN base2Expr ≤ 5)
    (hb1_w15 : ∀ σ, (∀ r : Fin 32, r.val < 12 → σ.regN r = σ₀.regN r) →
      evalN base1Expr σ = evalN base1Expr σ₀)
    (hb2_w15 : ∀ σ, (∀ r : Fin 32, r.val < 12 → σ.regN r = σ₀.regN r) →
      evalN base2Expr σ = evalN base2Expr σ₀)
    (hx1_eq : σ₀.regR x1Reg = (c₁.sideAt s₁).coord)
    (hx2_eq : σ₀.regR x2Reg = (c₂.sideAt s₂).coord)
    (hV1 : σ₀.regN f1Reg = 1 →
      evalN base1Expr σ₀ < σ₀.regN 1 ∧ σ₀.arrN 0 (evalN base1Expr σ₀) = s₁.val ∧
      σ₀.arrR 2 (evalN base1Expr σ₀) = σ₀.regR y1Reg ∧
      IsMaximalTerrainInterval T (c₁.sideAt s₁) (σ₀.regR y1Reg) (σ₀.arrR 3 (evalN base1Expr σ₀)))
    (hV1_inv : ∀ i < σ₀.regN 1, σ₀.arrN 0 i = s₁.val →
      σ₀.regN f1Reg = 1 ∧ i = evalN base1Expr σ₀)
    (hV2 : σ₀.regN f2Reg = 1 →
      evalN base2Expr σ₀ < σ₀.regN 2 ∧ σ₀.arrN 1 (evalN base2Expr σ₀) = s₂.val ∧
      σ₀.arrR 4 (evalN base2Expr σ₀) = σ₀.regR y2Reg ∧
      IsMaximalTerrainInterval T (c₂.sideAt s₂) (σ₀.regR y2Reg) (σ₀.arrR 5 (evalN base2Expr σ₀)))
    (hV2_inv : ∀ j < σ₀.regN 2, σ₀.arrN 1 j = s₂.val →
      σ₀.regN f2Reg = 1 ∧ j = evalN base2Expr σ₀) :
    ∃ σ' t, Exec (vvSidePairStmt f1Reg f2Reg x1Reg y1Reg x2Reg y2Reg base1Expr base2Expr) σ₀ σ' t ∧
      CellIntervalsPacked T c₁ c₂ σ' ∧
      PairsMatchSides T c₁ c₂ σ' (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) ∧
      σ'.regN 3 ≤ σ₀.regN 3 + 1 ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (σ₀.regN 3 + 1) ∧
      σ'.highN 3 ≤ max (σ₀.highN 3) (σ₀.regN 3 + 1) ∧
      t ≤ 45 * T.m + 140 := by
  let b1 := evalN base1Expr σ₀; let b2 := evalN base2Expr σ₀
  by_cases hfl : σ₀.regN f1Reg = 1 ∧ σ₀.regN f2Reg = 1
  · have hct : evalB (.band (.neq (.reg f1Reg) (.const 1)) (.neq (.reg f2Reg) (.const 1))) σ₀ =
        true := by simp [evalN, hfl.1, hfl.2]
    obtain ⟨hb1_lt, hb1_s, hb1_a, hM1⟩ := hV1 hfl.1
    obtain ⟨hb2_lt, hb2_s, hb2_a, hM2⟩ := hV2 hfl.2
    have hp1 : mkPt (σ₀.regR x1Reg) (σ₀.regR y1Reg) ∈ T.region := by
      rw [hx1_eq]; simpa [hv1] using hM1.2.2.2.1 (σ₀.regR y1Reg) ⟨le_refl _,
        hM1.2.1⟩
    have hp2 : mkPt (σ₀.regR x2Reg) (σ₀.regR y2Reg) ∈ T.region := by
      rw [hx2_eq]; simpa [hv2] using hM2.2.2.2.1 (σ₀.regR y2Reg) ⟨le_refl _,
        hM2.2.1⟩
    have hvis_iff : IntervalsVisible T (c₁.sideAt s₁) (σ₀.regR y1Reg) (σ₀.arrR 3 b1)
          (c₂.sideAt s₂) (σ₀.regR y2Reg) (σ₀.arrR 5 b2) ↔
        T.Visible (mkPt (σ₀.regR x1Reg) (σ₀.regR y1Reg)) (mkPt (σ₀.regR x2Reg) (σ₀.regR y2Reg))
          := by
      rw [hx1_eq, hx2_eq]
      simp only [intervalsVisible_iff, CellSide.point_eq_ite, hv1, hv2, Bool.false_eq_true,
        ↓reduceIte]
      have hreg1 : ∀ y ∈ Set.Icc (σ₀.regR y1Reg) (σ₀.arrR 3 b1),
        mkPt (c₁.sideAt s₁).coord y ∈ T.region :=
        fun y hy ↦ by simpa [hv1] using hM1.2.2.2.1 y hy
      have hreg2 : ∀ y ∈ Set.Icc (σ₀.regR y2Reg) (σ₀.arrR 5 b2),
        mkPt (c₂.sideAt s₂).coord y ∈ T.region :=
        fun y hy ↦ by simpa [hv2] using hM2.2.2.2.1 y hy
      constructor
      · rintro ⟨y₁, hy₁, y₂, hy₂, hv⟩
        have h1 : T.Visible (mkPt (c₁.sideAt s₁).coord y₁)
          (mkPt (c₂.sideAt s₂).coord (σ₀.regR y2Reg)) :=
          ((vertical_interval_visible_iff hM2.2.1 hreg2 (hreg1 y₁ hy₁)).mp ⟨y₂, hy₂, hv.symm⟩).symm
        exact (vertical_interval_visible_iff hM1.2.1 hreg1 (hx2_eq ▸ hp2)).mp ⟨y₁, hy₁, h1⟩
      · intro hv; exact ⟨σ₀.regR y1Reg, ⟨le_refl _, hM1.2.1⟩, σ₀.regR y2Reg, ⟨le_refl _, hM2.2.1⟩,
        hv⟩
    obtain ⟨s1, t1, he1, hans, hN1, hR1, hAR1, hHR1, hAN1, hHN1, ht1⟩ :=
      exec_ptVisibleStmt T x1Reg y1Reg x2Reg y2Reg 15 hx1R hy1R hx2R hy2R (by decide) (by decide)
        σ₀ hP.hT hp1 hp2
    by_cases hv : T.Visible (mkPt (σ₀.regR x1Reg) (σ₀.regR y1Reg))
        (mkPt (σ₀.regR x2Reg) (σ₀.regR y2Reg))
    · have h15 : s1.regN 15 = 1 := hans.mpr hv
      have hcv : evalB (.neq (.reg 15) (.const 1)) s1 = true := by simp [evalN, h15]
      have hm0 : s1.regN 3 = σ₀.regN 3 := hN1 3 (by decide) (by decide)
      have heb1 : evalN base1Expr s1 = b1 := hb1_w15 s1 (fun r hr ↦ hN1 r (by omega) (by omega))
      let s2 := s1.writeArrN 2 (σ₀.regN 3) b1
      let s3 := s2.writeArrN 3 (σ₀.regN 3) b2
      let s4 := s3.writeRegN 3 (σ₀.regN 3 + 1)
      have he2 : Exec (b := false) (.storeN 2 (.reg 3) base1Expr) s1 s2
          (1 + costN (.reg 3) + costN base1Expr) := by
        dsimp only [s2]; rw [← hm0, ← heb1]; exact .storeN _ _ _ _
      have heb2 : evalN base2Expr s2 = b2 := hb2_w15 s2 (fun r hr ↦ hN1 r (by omega) (by omega))
      have he3 : Exec (b := false) (.storeN 3 (.reg 3) base2Expr) s2 s3
          (1 + costN (.reg 3) + costN base2Expr) := by
        dsimp only [s3]; rw [← show s2.regN 3 = σ₀.regN 3 from hm0, ← heb2]; exact .storeN _ _ _ _
      have he4 : Exec (b := false) (.setN 3 (.add (.reg 3) (.const 1))) s3 s4 4 := by
        have hv4 : evalN (.add (.reg 3) (.const 1)) s3 = σ₀.regN 3 + 1 := by
          simp [evalN, s3, s2, hm0]
        dsimp only [s4]; rw [← hv4]; exact .setN _ _ _
      have hP4 : CellIntervalsPacked T c₁ c₂ s4 := hP.preserve
        (fun r hr h3 ↦ by simp only [s4, RealRAMState.writeRegN_regN_ne _ h3, s3, s2,
          RealRAMState.writeArrN_regN]; exact hN1 r (by omega) (by omega))
        hR1 (fun id _ _ ↦ ⟨congrFun hAR1 id, congrFun hHR1 id⟩)
        (fun id h2 h3 ↦ ⟨by simp only [s4, s3, s2, RealRAMState.writeRegN_arrN,
            RealRAMState.writeArrN_arrN_ne_id _ h3, RealRAMState.writeArrN_arrN_ne_id _ h2, hAN1],
          by simp only [s4, s3, s2, RealRAMState.writeRegN_highN,
            RealRAMState.writeArrN_highN_ne _ h3, RealRAMState.writeArrN_highN_ne _ h2, hHN1]⟩)
        (by simp only [s4, s3, s2, RealRAMState.writeRegN_highR, RealRAMState.writeArrN_highR,
          hHR1]; exact hP.hHR_bd 14)
        (by simp only [s4, s3, s2, RealRAMState.writeRegN_highR, RealRAMState.writeArrN_highR,
          hHR1]; exact hP.hHR_bd 15)
      have hN1_eq : s4.regN 1 = σ₀.regN 1 := by
        simp only [s4, RealRAMState.writeRegN_regN_ne _ (by decide : (1 : Fin 32) ≠ 3), s3, s2,
          RealRAMState.writeArrN_regN]; exact hN1 1 (by decide) (by decide)
      have hN2_eq : s4.regN 2 = σ₀.regN 2 := by
        simp only [s4, RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 3), s3, s2,
          RealRAMState.writeArrN_regN]; exact hN1 2 (by decide) (by decide)
      have hAN0_eq : s4.arrN 0 = σ₀.arrN 0 := by simp [s4, s3, s2, hAN1]
      have hAN1_eq : s4.arrN 1 = σ₀.arrN 1 := by simp [s4, s3, s2, hAN1]
      have hPM4 : PairsMatchSides T c₁ c₂ s4 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) := by
        refine pairsMatchSides_append hnot hPM hN1_eq hN2_eq (congrFun hAR1 2) (congrFun hAR1 3)
          (congrFun hAR1 4) (congrFun hAR1 5) hAN0_eq hAN1_eq (by simp [s4])
          (fun r hr ↦ by simp [s4, s3, s2, Nat.ne_of_lt hr, hAN1])
          (fun r hr1 hr2 ↦ ?_) (fun r₁ r₂ h1 h12 h2 ↦ by simp [s4] at h2; omega)
          (fun i j hi hj hs1 hs2 _ ↦ ?_)
        · have hr_eq : r = σ₀.regN 3 := by simp [s4] at hr2; omega
          subst hr_eq
          simp only [s4, s3, s2, RealRAMState.writeRegN_arrN, RealRAMState.writeArrN_arrN_ne_id _
            (by decide : (2 : Fin 16) ≠ 3), RealRAMState.writeArrN_arrN_self, hN1_eq, hN2_eq,
            hAN0_eq, hAN1_eq, RealRAMState.writeRegN_arrR, RealRAMState.writeArrN_arrR, hAR1]
          dsimp only [b1, b2]
          rw [hb1_a, hb2_a]
          exact ⟨hb1_lt, hb2_lt, hb1_s, hb2_s, hvis_iff.mpr hv⟩
        · obtain ⟨_, rfl⟩ := hV1_inv i (hN1_eq ▸ hi) (hAN0_eq ▸ hs1)
          obtain ⟨_, rfl⟩ := hV2_inv j (hN2_eq ▸ hj) (hAN1_eq ▸ hs2)
          refine ⟨σ₀.regN 3, le_refl _, by simp [s4], ?_, ?_⟩
          · simp only [s4, s3, s2, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeArrN_arrN_self]; rfl
          · simp only [s4, s3, s2, RealRAMState.writeRegN_arrN,
              RealRAMState.writeArrN_arrN_self]; rfl
      refine ⟨s4, _, .iteTrue hct (.seq he1 (.iteTrue hcv (.seq he2 (.seq he3 he4)))), hP4, hPM4,
        by simp [s4], by simp [s4, s3, s2, hHN1], by simp [s4, s3, s2, hHN1], ?_⟩
      simp only [costB_band, costB_neq, costN]; omega
    · have h15 : s1.regN 15 ≠ 1 := fun h ↦ hv (hans.mp h)
      have hcv : evalB (.neq (.reg 15) (.const 1)) s1 = false := by simp [evalN, h15]
      have hP1 : CellIntervalsPacked T c₁ c₂ s1 := hP.preserve
        (fun r hr _ ↦ hN1 r (by omega) (by omega)) hR1
        (fun id _ _ ↦ ⟨congrFun hAR1 id, congrFun hHR1 id⟩)
        (fun id _ _ ↦ ⟨congrFun hAN1 id, congrFun hHN1 id⟩)
        (by rw [hHR1]; exact hP.hHR_bd 14)
        (by rw [hHR1]; exact hP.hHR_bd 15)
      have hN1_eq : s1.regN 1 = σ₀.regN 1 := hN1 1 (by decide) (by decide)
      have hN2_eq : s1.regN 2 = σ₀.regN 2 := hN1 2 (by decide) (by decide)
      have hN3_eq : s1.regN 3 = σ₀.regN 3 := hN1 3 (by decide) (by decide)
      have hPM1 : PairsMatchSides T c₁ c₂ s1 (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) :=
        pairsMatchSides_append hnot hPM hN1_eq hN2_eq (congrFun hAR1 2) (congrFun hAR1 3)
          (congrFun hAR1 4) (congrFun hAR1 5) (congrFun hAN1 0) (congrFun hAN1 1)
          hN3_eq.ge (fun r _ ↦ by simp [hAN1]) (fun _ h1 h2 ↦ by omega)
          (fun _ _ _ h12 h2 ↦ by omega) (fun i j hi hj hs1 hs2 hv' ↦ by
            obtain ⟨_, rfl⟩ := hV1_inv i (hN1_eq ▸ hi) (congrFun hAN1 0 ▸ hs1)
            obtain ⟨_, rfl⟩ := hV2_inv j (hN2_eq ▸ hj) (congrFun hAN1 1 ▸ hs2)
            rw [hAR1, hb1_a, hb2_a, hvis_iff] at hv'; exact (hv hv').elim)
      refine ⟨s1, _, .iteTrue hct (.seq he1 (.iteFalse hcv (.skip s1))), hP1, hPM1, by omega,
        by rw [hHN1]; exact le_max_left _ _, by rw [hHN1]; exact le_max_left _ _, ?_⟩
      simp only [costB_band, costB_neq, costN]; omega
  · have hcf : evalB (.band (.neq (.reg f1Reg) (.const 1)) (.neq (.reg f2Reg) (.const 1))) σ₀ =
        false := by
      simp only [evalB_band, evalB_neq, evalN]
      rcases not_and_or.mp hfl with h | h <;> simp [h]
    have hPM' : PairsMatchSides T c₁ c₂ σ₀ (fun u v ↦ done u v ∨ (u = s₁ ∧ v = s₂)) :=
      pairsMatchSides_append hnot hPM rfl rfl rfl rfl rfl rfl rfl rfl (le_refl _)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ h1 h2 ↦ by omega) (fun _ _ _ h12 h2 ↦ by omega)
        (fun i j hi hj hs1 hs2 _ ↦
          (hfl ⟨(hV1_inv i hi hs1).1, (hV2_inv j hj hs2).1⟩).elim)
    refine ⟨σ₀, _, .iteFalse hcf (.skip σ₀), hP, hPM', Nat.le_add_right _ _,
      le_max_left _ _, le_max_left _ _, by simp [costN]⟩

/-! ## Phase 2 Composition & Unnamed Visibility Lemma (`main.tex:544-546`) -/

private theorem all16_sides (u v : Fin 4) :
    (((((((((((((((False ∨ (u = 0 ∧ v = 0)) ∨ (u = 0 ∧ v = 1)) ∨ (u = 1 ∧ v = 0)) ∨
      (u = 1 ∧ v = 1)) ∨ (u = 0 ∧ v = 2)) ∨ (u = 0 ∧ v = 3)) ∨ (u = 1 ∧ v = 2)) ∨
      (u = 1 ∧ v = 3)) ∨ (u = 2 ∧ v = 0)) ∨ (u = 2 ∧ v = 1)) ∨ (u = 3 ∧ v = 0)) ∨
      (u = 3 ∧ v = 1)) ∨ (u = 2 ∧ v = 2)) ∨ (u = 2 ∧ v = 3)) ∨ (u = 3 ∧ v = 2)) ∨
      (u = 3 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> decide

private theorem pairAllSides_m_bound {m r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
    : ℕ} (h0 : r0 = 0)
    (h1 : r1 ≤ r0 + m) (h2 : r2 ≤ r1 + m) (h3 : r3 ≤ r2 + m) (h4 : r4 ≤ r3 + m)
    (h5 : r5 ≤ r4 + m) (h6 : r6 ≤ r5 + m) (h7 : r7 ≤ r6 + m) (h8 : r8 ≤ r7 + m)
    (h9 : r9 ≤ r8 + m) (h10 : r10 ≤ r9 + m) (h11 : r11 ≤ r10 + m) (h12 : r12 ≤ r11 + m)
    (h13 : r13 ≤ r12 + 1) (h14 : r14 ≤ r13 + 1) (h15 : r15 ≤ r14 + 1) (h16 : r16 ≤ r15 + 1) :
    r16 ≤ 12 * m + 4 := by omega

private theorem pairAllSides_h_bound {m r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ}
    (hr0 : r0 = 0) (ha0 : a0 = 0)
    (hr1 : r1 ≤ r0 + m) (hr2 : r2 ≤ r1 + m) (hr3 : r3 ≤ r2 + m) (hr4 : r4 ≤ r3 + m)
    (hr5 : r5 ≤ r4 + m) (hr6 : r6 ≤ r5 + m) (hr7 : r7 ≤ r6 + m) (hr8 : r8 ≤ r7 + m)
    (hr9 : r9 ≤ r8 + m) (hr10 : r10 ≤ r9 + m) (hr11 : r11 ≤ r10 + m) (hr12 : r12 ≤ r11 + m)
    (hr13 : r13 ≤ r12 + 1) (hr14 : r14 ≤ r13 + 1) (hr15 : r15 ≤ r14 + 1)
    (ha1 : a1 ≤ max a0 (r0 + m)) (ha2 : a2 ≤ max a1 (r1 + m)) (ha3 : a3 ≤ max a2 (r2 + m))
    (ha4 : a4 ≤ max a3 (r3 + m)) (ha5 : a5 ≤ max a4 (r4 + m)) (ha6 : a6 ≤ max a5 (r5 + m))
    (ha7 : a7 ≤ max a6 (r6 + m)) (ha8 : a8 ≤ max a7 (r7 + m)) (ha9 : a9 ≤ max a8 (r8 + m))
    (ha10 : a10 ≤ max a9 (r9 + m)) (ha11 : a11 ≤ max a10 (r10 + m)) (ha12 : a12 ≤ max a11 (r11 + m))
    (ha13 : a13 ≤ max a12 (r12 + 1)) (ha14 : a14 ≤ max a13 (r13 + 1))
    (ha15 : a15 ≤ max a14 (r14 + 1)) (ha16 : a16 ≤ max a15 (r15 + 1)) :
    a16 ≤ 12 * m + 4 := by
  have b1 : a1 ≤ 12 * m + 4 := ha1.trans (max_le (by omega) (by omega))
  have b2 : a2 ≤ 12 * m + 4 := ha2.trans (max_le b1 (by omega))
  have b3 : a3 ≤ 12 * m + 4 := ha3.trans (max_le b2 (by omega))
  have b4 : a4 ≤ 12 * m + 4 := ha4.trans (max_le b3 (by omega))
  have b5 : a5 ≤ 12 * m + 4 := ha5.trans (max_le b4 (by omega))
  have b6 : a6 ≤ 12 * m + 4 := ha6.trans (max_le b5 (by omega))
  have b7 : a7 ≤ 12 * m + 4 := ha7.trans (max_le b6 (by omega))
  have b8 : a8 ≤ 12 * m + 4 := ha8.trans (max_le b7 (by omega))
  have b9 : a9 ≤ 12 * m + 4 := ha9.trans (max_le b8 (by omega))
  have b10 : a10 ≤ 12 * m + 4 := ha10.trans (max_le b9 (by omega))
  have b11 : a11 ≤ 12 * m + 4 := ha11.trans (max_le b10 (by omega))
  have b12 : a12 ≤ 12 * m + 4 := ha12.trans (max_le b11 (by omega))
  have b13 : a13 ≤ 12 * m + 4 := ha13.trans (max_le b12 (by omega))
  have b14 : a14 ≤ 12 * m + 4 := ha14.trans (max_le b13 (by omega))
  have b15 : a15 ≤ 12 * m + 4 := ha15.trans (max_le b14 (by omega))
  exact ha16.trans (max_le b15 (by omega))

private theorem pairAllSides_t_bound {m t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 : ℕ}
    (h1 : t1 ≤ 900 * m + 400) (h2 : t2 ≤ 900 * m + 400) (h3 : t3 ≤ 900 * m + 400)
    (h4 : t4 ≤ 900 * m + 400) (h5 : t5 ≤ 400 * m + 350) (h6 : t6 ≤ 400 * m + 350)
    (h7 : t7 ≤ 400 * m + 350) (h8 : t8 ≤ 400 * m + 350) (h9 : t9 ≤ 400 * m + 350)
    (h10 : t10 ≤ 400 * m + 350) (h11 : t11 ≤ 400 * m + 350) (h12 : t12 ≤ 400 * m + 350)
    (h13 : t13 ≤ 45 * m + 140) (h14 : t14 ≤ 45 * m + 140) (h15 : t15 ≤ 45 * m + 140)
    (h16 : t16 ≤ 45 * m + 140) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 +
      (t9 + (t10 + (t11 + (t12 + (t13 + (t14 + (t15 + t16)))))))))))))) ≤ 7000 * m + 5000 := by
  omega

private theorem exec_pairAllSidesVisStmt (T : Terrain) (c₁ c₂ : FinerCell) (σ₁ : RealRAMState)
    (hP1 : CellIntervalsPacked T c₁ c₂ σ₁) (hm1 : σ₁.regN 3 = 0)
    (hH2 : σ₁.highN 2 = 0) (hH3 : σ₁.highN 3 = 0) :
    ∃ σ' t, Exec pairAllSidesVisStmt σ₁ σ' t ∧
      CellIntervalsPacked T c₁ c₂ σ' ∧
      PairsMatchSides T c₁ c₂ σ' (fun _ _ ↦ True) ∧
      σ'.regN 3 ≤ 12 * T.m + 4 ∧
      σ'.highN 2 ≤ 12 * T.m + 4 ∧ σ'.highN 3 ≤ 12 * T.m + 4 ∧
      t ≤ 7000 * T.m + 5000 := by
  have hPM0 : PairsMatchSides T c₁ c₂ σ₁ (fun _ _ ↦ False) :=
    ⟨fun _ h ↦ by omega, fun _ _ _ h ↦ by omega, fun _ _ _ _ _ _ hf _ ↦ hf.elim⟩
  -- Helper builders for `c₁` / `c₂` side-0/1/2/3 hypotheses from any `CellIntervalsPacked`:
  have mkC1_0 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (∀ i < σ.regN 4, evalN (.const 0) σ + i < σ.regN 1 ∧
        σ.arrN 0 (evalN (.const 0) σ + i) = (0 : Fin 4).val ∧
        σ.arrR 2 (evalN (.const 0) σ + i) = σ.arrR 6 i ∧
        σ.arrR 3 (evalN (.const 0) σ + i) = σ.arrR 7 i) ∧
      (∀ i < σ.regN 1, σ.arrN 0 i = (0 : Fin 4).val →
        ∃ k < σ.regN 4, i = evalN (.const 0) σ + k) := fun hP ↦
    ⟨fun i hi ↦ by simp only [evalN, Nat.zero_add]; exact ⟨by have := hP.hN1; omega, hP.hF1_0 i hi⟩,
     fun i hi hs ↦ ⟨i, (packed_c1_side_range hP hi).1 hs, by simp [evalN]⟩⟩
  have mkC1_1 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (∀ i < σ.regN 5, evalN (.reg 4) σ + i < σ.regN 1 ∧
        σ.arrN 0 (evalN (.reg 4) σ + i) = (1 : Fin 4).val ∧
        σ.arrR 2 (evalN (.reg 4) σ + i) = σ.arrR 8 i ∧
        σ.arrR 3 (evalN (.reg 4) σ + i) = σ.arrR 9 i) ∧
      (∀ i < σ.regN 1, σ.arrN 0 i = (1 : Fin 4).val →
        ∃ k < σ.regN 5, i = evalN (.reg 4) σ + k) := fun {σ} hP ↦
    ⟨fun i hi ↦ ⟨by have := hP.hN1; simp only [evalN]; omega, hP.hF1_1 i hi⟩,
     fun i hi hs ↦ by
       obtain ⟨h1, h2⟩ := (packed_c1_side_range hP hi).2.1 hs
       exact ⟨i - σ.regN 4, by omega, by simp [evalN]; omega⟩⟩
  have mkC2_0 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (∀ j < σ.regN 6, evalN (.const 0) σ + j < σ.regN 2 ∧
        σ.arrN 1 (evalN (.const 0) σ + j) = (0 : Fin 4).val ∧
        σ.arrR 4 (evalN (.const 0) σ + j) = σ.arrR 10 j ∧
        σ.arrR 5 (evalN (.const 0) σ + j) = σ.arrR 11 j) ∧
      (∀ j < σ.regN 2, σ.arrN 1 j = (0 : Fin 4).val →
        ∃ k < σ.regN 6, j = evalN (.const 0) σ + k) := fun hP ↦
    ⟨fun j hj ↦ by simp only [evalN, Nat.zero_add]; exact ⟨by have := hP.hN2; omega, hP.hF2_0 j hj⟩,
     fun j hj hs ↦ ⟨j, (packed_c2_side_range hP hj).1 hs, by simp [evalN]⟩⟩
  have mkC2_1 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (∀ j < σ.regN 7, evalN (.reg 6) σ + j < σ.regN 2 ∧
        σ.arrN 1 (evalN (.reg 6) σ + j) = (1 : Fin 4).val ∧
        σ.arrR 4 (evalN (.reg 6) σ + j) = σ.arrR 12 j ∧
        σ.arrR 5 (evalN (.reg 6) σ + j) = σ.arrR 13 j) ∧
      (∀ j < σ.regN 2, σ.arrN 1 j = (1 : Fin 4).val →
        ∃ k < σ.regN 7, j = evalN (.reg 6) σ + k) := fun {σ} hP ↦
    ⟨fun j hj ↦ ⟨by have := hP.hN2; simp only [evalN]; omega, hP.hF2_1 j hj⟩,
     fun j hj hs ↦ by
       obtain ⟨h1, h2⟩ := (packed_c2_side_range hP hj).2.1 hs
       exact ⟨j - σ.regN 6, by omega, by simp [evalN]; omega⟩⟩
  have mkV1_2 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (σ.regN 8 = 1 → evalN (.add (.reg 4) (.reg 5)) σ < σ.regN 1 ∧
        σ.arrN 0 (evalN (.add (.reg 4) (.reg 5)) σ) = (2 : Fin 4).val ∧
        σ.arrR 2 (evalN (.add (.reg 4) (.reg 5)) σ) = σ.regR 10 ∧
        IsMaximalTerrainInterval T (c₁.sideAt 2) (σ.regR 10)
          (σ.arrR 3 (evalN (.add (.reg 4) (.reg 5)) σ))) ∧
      (∀ i < σ.regN 1, σ.arrN 0 i = (2 : Fin 4).val →
        σ.regN 8 = 1 ∧ i = evalN (.add (.reg 4) (.reg 5)) σ) := fun hP ↦
    ⟨fun hf ↦ ⟨by have := hP.hN1; simp only [evalN]; omega, hP.hF1_2 hf,
        (hP.hV1L hf).2, (hP.hV1L hf).1⟩,
     fun i hi hs ↦ (packed_c1_side_range hP hi).2.2.1 hs⟩
  have mkV1_3 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (σ.regN 9 = 1 → evalN (.add (.add (.reg 4) (.reg 5)) (.reg 8)) σ < σ.regN 1 ∧
        σ.arrN 0 (evalN (.add (.add (.reg 4) (.reg 5)) (.reg 8)) σ) = (3 : Fin 4).val ∧
        σ.arrR 2 (evalN (.add (.add (.reg 4) (.reg 5)) (.reg 8)) σ) = σ.regR 11 ∧
        IsMaximalTerrainInterval T (c₁.sideAt 3) (σ.regR 11)
          (σ.arrR 3 (evalN (.add (.add (.reg 4) (.reg 5)) (.reg 8)) σ))) ∧
      (∀ i < σ.regN 1, σ.arrN 0 i = (3 : Fin 4).val →
        σ.regN 9 = 1 ∧ i = evalN (.add (.add (.reg 4) (.reg 5)) (.reg 8)) σ) := fun hP ↦
    ⟨fun hf ↦ ⟨by have := hP.hN1; simp only [evalN]; omega, hP.hF1_3 hf,
        (hP.hV1R hf).2, (hP.hV1R hf).1⟩,
     fun i hi hs ↦ (packed_c1_side_range hP hi).2.2.2 hs⟩
  have mkV2_2 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (σ.regN 10 = 1 → evalN (.add (.reg 6) (.reg 7)) σ < σ.regN 2 ∧
        σ.arrN 1 (evalN (.add (.reg 6) (.reg 7)) σ) = (2 : Fin 4).val ∧
        σ.arrR 4 (evalN (.add (.reg 6) (.reg 7)) σ) = σ.regR 12 ∧
        IsMaximalTerrainInterval T (c₂.sideAt 2) (σ.regR 12)
          (σ.arrR 5 (evalN (.add (.reg 6) (.reg 7)) σ))) ∧
      (∀ j < σ.regN 2, σ.arrN 1 j = (2 : Fin 4).val →
        σ.regN 10 = 1 ∧ j = evalN (.add (.reg 6) (.reg 7)) σ) := fun hP ↦
    ⟨fun hf ↦ ⟨by have := hP.hN2; simp only [evalN]; omega, hP.hF2_2 hf,
        (hP.hV2L hf).2, (hP.hV2L hf).1⟩,
     fun j hj hs ↦ (packed_c2_side_range hP hj).2.2.1 hs⟩
  have mkV2_3 : ∀ {σ}, CellIntervalsPacked T c₁ c₂ σ →
      (σ.regN 11 = 1 → evalN (.add (.add (.reg 6) (.reg 7)) (.reg 10)) σ < σ.regN 2 ∧
        σ.arrN 1 (evalN (.add (.add (.reg 6) (.reg 7)) (.reg 10)) σ) = (3 : Fin 4).val ∧
        σ.arrR 4 (evalN (.add (.add (.reg 6) (.reg 7)) (.reg 10)) σ) = σ.regR 13 ∧
        IsMaximalTerrainInterval T (c₂.sideAt 3) (σ.regR 13)
          (σ.arrR 5 (evalN (.add (.add (.reg 6) (.reg 7)) (.reg 10)) σ))) ∧
      (∀ j < σ.regN 2, σ.arrN 1 j = (3 : Fin 4).val →
        σ.regN 11 = 1 ∧ j = evalN (.add (.add (.reg 6) (.reg 7)) (.reg 10)) σ) := fun hP ↦
    ⟨fun hf ↦ ⟨by have := hP.hN2; simp only [evalN]; omega, hP.hF2_3 hf,
        (hP.hV2R hf).2, (hP.hV2R hf).1⟩,
     fun j hj hs ↦ (packed_c2_side_range hP hj).2.2.2 hs⟩
  -- 4 HH steps:
  obtain ⟨q1, t1, e1, P1, M1, m1, h2_1, h3_1, ht1⟩ :=
    exec_hhSidePairStmt T c₁ c₂ 0 0 rfl rfl 1 4 6 7 10 11 4 6 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) σ₁
      hP1 hPM0 (by decide) (by decide) (by simp [evalN]) hP1.hR1 hP1.hR4 hP1.hn10 hP1.hn20
      hP1.hB10 hP1.hB20 (mkC1_0 hP1).1 (mkC1_0 hP1).2 (mkC2_0 hP1).1 (mkC2_0 hP1).2
      (by decide) (by decide)
  obtain ⟨q2, t2, e2, P2, M2, m2, h2_2, h3_2, ht2⟩ :=
    exec_hhSidePairStmt T c₁ c₂ 0 1 rfl rfl 1 9 6 7 12 13 4 7 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q1
      P1 M1 (by decide) (by decide) (by simp [evalN]) P1.hR1 P1.hR9 P1.hn10 P1.hn21
      P1.hB10 P1.hB21 (mkC1_0 P1).1 (mkC1_0 P1).2 (mkC2_1 P1).1 (mkC2_1 P1).2
      (by decide) (by decide)
  obtain ⟨q3, t3, e3, P3, M3, m3, h2_3, h3_3, ht3⟩ :=
    exec_hhSidePairStmt T c₁ c₂ 1 0 rfl rfl 7 4 8 9 10 11 5 6 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q2
      P2 M2 (by decide) (by decide) (by simp [evalN]) P2.hR7 P2.hR4 P2.hn11 P2.hn20
      P2.hB11 P2.hB20 (mkC1_1 P2).1 (mkC1_1 P2).2 (mkC2_0 P2).1 (mkC2_0 P2).2
      (by decide) (by decide)
  obtain ⟨q4, t4, e4, P4, M4, m4, h2_4, h3_4, ht4⟩ :=
    exec_hhSidePairStmt T c₁ c₂ 1 1 rfl rfl 7 9 8 9 12 13 5 7 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q3
      P3 M3 (by decide) (by decide) (by simp [evalN]) P3.hR7 P3.hR9 P3.hn11 P3.hn21
      P3.hB11 P3.hB21 (mkC1_1 P3).1 (mkC1_1 P3).2 (mkC2_1 P3).1 (mkC2_1 P3).2
      (by decide) (by decide)
  -- 4 HV (`c₁` horiz, `c₂` vert) steps:
  obtain ⟨q5, t5, e5, P5, M5, m5, h2_5, h3_5, ht5⟩ :=
    exec_hvSidePairStmt_c1H T c₁ c₂ 0 2 rfl rfl 1 3 12 6 7 4 10 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q4 P4 M4
      (by decide) (by decide) (by simp [evalN]) P4.hR1 P4.hR3 P4.hn10 P4.hB10
      (mkC1_0 P4).1 (mkC1_0 P4).2 (mkV2_2 P4).1 (mkV2_2 P4).2
  obtain ⟨q6, t6, e6, P6, M6, m6, h2_6, h3_6, ht6⟩ :=
    exec_hvSidePairStmt_c1H T c₁ c₂ 0 3 rfl rfl 1 8 13 6 7 4 11 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q5 P5 M5
      (by decide) (by decide) (by simp [evalN]) P5.hR1 P5.hR8 P5.hn10 P5.hB10
      (mkC1_0 P5).1 (mkC1_0 P5).2 (mkV2_3 P5).1 (mkV2_3 P5).2
  obtain ⟨q7, t7, e7, P7, M7, m7, h2_7, h3_7, ht7⟩ :=
    exec_hvSidePairStmt_c1H T c₁ c₂ 1 2 rfl rfl 7 3 12 8 9 5 10 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q6 P6 M6
      (by decide) (by decide) (by simp [evalN]) P6.hR7 P6.hR3 P6.hn11 P6.hB11
      (mkC1_1 P6).1 (mkC1_1 P6).2 (mkV2_2 P6).1 (mkV2_2 P6).2
  obtain ⟨q8, t8, e8, P8, M8, m8, h2_8, h3_8, ht8⟩ :=
    exec_hvSidePairStmt_c1H T c₁ c₂ 1 3 rfl rfl 7 8 13 8 9 5 11 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q7 P7 M7
      (by decide) (by decide) (by simp [evalN]) P7.hR7 P7.hR8 P7.hn11 P7.hB11
      (mkC1_1 P7).1 (mkC1_1 P7).2 (mkV2_3 P7).1 (mkV2_3 P7).2
  -- 4 VH (`c₁` vert, `c₂` horiz) steps:
  obtain ⟨q9, t9, e9, P9, M9, m9, h2_9, h3_9, ht9⟩ :=
    exec_hvSidePairStmt_c2H T c₁ c₂ 2 0 rfl rfl 4 0 10 10 11 6 8 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q8 P8 M8
      (by decide) (by decide) (by simp [evalN]) P8.hR4 P8.hR0 P8.hn20 P8.hB20
      (mkC2_0 P8).1 (mkC2_0 P8).2 (mkV1_2 P8).1 (mkV1_2 P8).2
  obtain ⟨q10, t10, e10, P10, M10, m10, h2_10, h3_10, ht10⟩ :=
    exec_hvSidePairStmt_c2H T c₁ c₂ 2 1 rfl rfl 9 0 10 12 13 7 8 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q9 P9 M9
      (by decide) (by decide) (by simp [evalN]) P9.hR9 P9.hR0 P9.hn21 P9.hB21
      (mkC2_1 P9).1 (mkC2_1 P9).2 (mkV1_2 P9).1 (mkV1_2 P9).2
  obtain ⟨q11, t11, e11, P11, M11, m11, h2_11, h3_11, ht11⟩ :=
    exec_hvSidePairStmt_c2H T c₁ c₂ 3 0 rfl rfl 4 6 11 10 11 6 9 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q10 P10 M10
      (by decide) (by decide) (by simp [evalN]) P10.hR4 P10.hR6 P10.hn20 P10.hB20
      (mkC2_0 P10).1 (mkC2_0 P10).2 (mkV1_3 P10).1 (mkV1_3 P10).2
  obtain ⟨q12, t12, e12, P12, M12, m12, h2_12, h3_12, ht12⟩ :=
    exec_hvSidePairStmt_c2H T c₁ c₂ 3 1 rfl rfl 9 6 11 12 13 7 9 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q11 P11 M11
      (by decide) (by decide) (by simp [evalN]) P11.hR9 P11.hR6 P11.hn21 P11.hB21
      (mkC2_1 P11).1 (mkC2_1 P11).2 (mkV1_3 P11).1 (mkV1_3 P11).2
  -- 4 VV steps:
  obtain ⟨q13, t13, e13, P13, M13, m13, h2_13, h3_13, ht13⟩ :=
    exec_vvSidePairStmt T c₁ c₂ 2 2 rfl rfl 8 10 0 10 3 12 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) q12 P12 M12
      (by decide) (by decide)
      (fun σ h ↦ by simp [evalN, h 4 (by decide), h 5 (by decide)])
      (fun σ h ↦ by simp [evalN, h 6 (by decide), h 7 (by decide)])
      P12.hR0 P12.hR3 (mkV1_2 P12).1 (mkV1_2 P12).2 (mkV2_2 P12).1 (mkV2_2 P12).2
  obtain ⟨q14, t14, e14, P14, M14, m14, h2_14, h3_14, ht14⟩ :=
    exec_vvSidePairStmt T c₁ c₂ 2 3 rfl rfl 8 11 0 10 8 13 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) q13 P13 M13
      (by decide) (by decide)
      (fun σ h ↦ by simp [evalN, h 4 (by decide), h 5 (by decide)])
      (fun σ h ↦ by simp [evalN, h 6 (by decide), h 7 (by decide), h 10 (by decide)])
      P13.hR0 P13.hR8 (mkV1_2 P13).1 (mkV1_2 P13).2 (mkV2_3 P13).1 (mkV2_3 P13).2
  obtain ⟨q15, t15, e15, P15, M15, m15, h2_15, h3_15, ht15⟩ :=
    exec_vvSidePairStmt T c₁ c₂ 3 2 rfl rfl 9 10 6 11 3 12 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) q14 P14 M14
      (by decide) (by decide)
      (fun σ h ↦ by simp [evalN, h 4 (by decide), h 5 (by decide), h 8 (by decide)])
      (fun σ h ↦ by simp [evalN, h 6 (by decide), h 7 (by decide)])
      P14.hR6 P14.hR3 (mkV1_3 P14).1 (mkV1_3 P14).2 (mkV2_2 P14).1 (mkV2_2 P14).2
  obtain ⟨q16, t16, e16, P16, M16, m16, h2_16, h3_16, ht16⟩ :=
    exec_vvSidePairStmt T c₁ c₂ 3 3 rfl rfl 9 11 6 11 8 13 _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) q15 P15 M15
      (by decide) (by decide)
      (fun σ h ↦ by simp [evalN, h 4 (by decide), h 5 (by decide), h 8 (by decide)])
      (fun σ h ↦ by simp [evalN, h 6 (by decide), h 7 (by decide), h 10 (by decide)])
      P15.hR6 P15.hR8 (mkV1_3 P15).1 (mkV1_3 P15).2 (mkV2_3 P15).1 (mkV2_3 P15).2
  have hM_all : PairsMatchSides T c₁ c₂ q16 (fun _ _ ↦ True) := by
    refine ⟨fun r hr ↦ ?_, M16.2.1,
      fun i j hi hj hs1 hs2 _ hvis ↦ M16.2.2 i j hi hj hs1 hs2 ?_ hvis⟩
    · obtain ⟨hi, hj, hs1, hs2, _, hv⟩ := M16.1 r hr
      exact ⟨hi, hj, hs1, hs2, trivial, hv⟩
    · exact all16_sides ⟨q16.arrN 0 i, hs1⟩ ⟨q16.arrN 1 j, hs2⟩
  refine ⟨q16, _,
    .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8
      (.seq e9 (.seq e10 (.seq e11 (.seq e12 (.seq e13 (.seq e14 (.seq e15 e16)))))))))))))),
    P16, hM_all,
    pairAllSides_m_bound hm1 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16,
    pairAllSides_h_bound hm1 hH2 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
      h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 h2_8 h2_9 h2_10 h2_11 h2_12 h2_13 h2_14 h2_15 h2_16,
    pairAllSides_h_bound hm1 hH3 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
      h3_1 h3_2 h3_3 h3_4 h3_5 h3_6 h3_7 h3_8 h3_9 h3_10 h3_11 h3_12 h3_13 h3_14 h3_15 h3_16,
    pairAllSides_t_bound ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14 ht15 ht16⟩

/-- **Unnamed Visibility Lemma (`main.tex:544-546`)**: there exist a pure algebraic Real-RAM
program `prog : Stmt false` and universal constants `C_time, C_space : ℕ` such that for every
1.5D terrain `T` and every pair of finer cells `c₁, c₂`, `prog` runs on
`RealRAMState.ofTerrainTwoCells T c₁ c₂` in `O(n log² n)` time (achieving linear `O(n)` time) and
`O(n)` space, outputting:
1. the exact deduplicated list of maximal terrain intervals on all 4 sides of `c₁` in
   `(arrN 0, arrR 2, arrR 3)` (`0 .. regN 1 - 1`),
2. the exact deduplicated list of maximal terrain intervals on all 4 sides of `c₂` in
   `(arrN 1, arrR 4, arrR 5)` (`0 .. regN 2 - 1`), and
3. the exact deduplicated list of all mutually visible interval pairs `(i, j)` in
   `(arrN 2, arrN 3)` (`0 .. regN 3 - 1`). -/
theorem lemma_pairwise_visible_intervals :
    ∃ (prog : Stmt false) (C_time C_space : ℕ), ∀ (T : Terrain) (c₁ c₂ : FinerCell),
      ∃ σ' steps, Exec prog (RealRAMState.ofTerrainTwoCells T c₁ c₂) σ' steps ∧
        let N₁ := σ'.regN 1
        let N₂ := σ'.regN 2
        let M := σ'.regN 3
        -- Exactness & uniqueness of `c₁` maximal terrain intervals:
        (∀ i < N₁, σ'.arrN 0 i < 4 ∧ ∀ (hs : σ'.arrN 0 i < 4),
          IsMaximalTerrainInterval T (c₁.sideAt ⟨σ'.arrN 0 i, hs⟩) (σ'.arrR 2 i) (σ'.arrR 3 i)) ∧
        (∀ (s : Fin 4) (a b : ℝ), IsMaximalTerrainInterval T (c₁.sideAt s) a b →
          ∃! i, i < N₁ ∧ σ'.arrN 0 i = s.val ∧ σ'.arrR 2 i = a ∧ σ'.arrR 3 i = b) ∧
        -- Exactness & uniqueness of `c₂` maximal terrain intervals:
        (∀ j < N₂, σ'.arrN 1 j < 4 ∧ ∀ (hs : σ'.arrN 1 j < 4),
          IsMaximalTerrainInterval T (c₂.sideAt ⟨σ'.arrN 1 j, hs⟩) (σ'.arrR 4 j) (σ'.arrR 5 j)) ∧
        (∀ (s : Fin 4) (a b : ℝ), IsMaximalTerrainInterval T (c₂.sideAt s) a b →
          ∃! j, j < N₂ ∧ σ'.arrN 1 j = s.val ∧ σ'.arrR 4 j = a ∧ σ'.arrR 5 j = b) ∧
        -- Exactness, zero duplicates, and completeness of visible interval pairs:
        (∀ r < M, let i := σ'.arrN 2 r; let j := σ'.arrN 3 r
          ∃ (_ : i < N₁) (_ : j < N₂) (hs₁ : σ'.arrN 0 i < 4) (hs₂ : σ'.arrN 1 j < 4),
            IntervalsVisible T (c₁.sideAt ⟨σ'.arrN 0 i, hs₁⟩) (σ'.arrR 2 i) (σ'.arrR 3 i)
              (c₂.sideAt ⟨σ'.arrN 1 j, hs₂⟩) (σ'.arrR 4 j) (σ'.arrR 5 j)) ∧
        (∀ r₁ r₂, r₁ < r₂ → r₂ < M →
          (σ'.arrN 2 r₁, σ'.arrN 3 r₁) ≠ (σ'.arrN 2 r₂, σ'.arrN 3 r₂)) ∧
        (∀ i j (_ : i < N₁) (_ : j < N₂) (hs₁ : σ'.arrN 0 i < 4) (hs₂ : σ'.arrN 1 j < 4),
          IntervalsVisible T (c₁.sideAt ⟨σ'.arrN 0 i, hs₁⟩) (σ'.arrR 2 i) (σ'.arrR 3 i)
            (c₂.sideAt ⟨σ'.arrN 1 j, hs₂⟩) (σ'.arrR 4 j) (σ'.arrR 5 j) →
          ∃ r < M, σ'.arrN 2 r = i ∧ σ'.arrN 3 r = j) ∧
        steps ≤ C_time * T.vertexCount * (Nat.clog 2 T.vertexCount + 1) ^ 2 ∧
        σ'.liveSpace ≤ C_space * T.vertexCount := by
  refine ⟨pairCellVisibilityProg, 14000, 280, fun T c₁ c₂ ↦ ?_⟩
  obtain ⟨σ₁, t₁, he₁, hP₁, hm₁, hH2₁, hH3₁, ht₁⟩ := exec_extractCellIntervalsStmt T c₁ c₂
  obtain ⟨σ', t₂, he₂, hP', hPM', _, hH2', hH3', ht₂⟩ :=
    exec_pairAllSidesVisStmt T c₁ c₂ σ₁ hP₁ hm₁ hH2₁ hH3₁
  obtain ⟨hc1_m, hc1_u⟩ := packed_c1_spec hP'
  obtain ⟨hc2_m, hc2_u⟩ := packed_c2_spec hP'
  have hvc := T.vertexCount_bounds
  have hvc3 := T.three_le_vertexCount
  have hsq : 1 ≤ (Nat.clog 2 T.vertexCount + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hlin_le : 14000 * T.vertexCount ≤
    14000 * T.vertexCount * (Nat.clog 2 T.vertexCount + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ hsq
  have hHN_all : ∀ id : Fin 16, σ'.highN id ≤ 12 * T.m + 4 := fun id ↦ by
    by_cases h0 : id = 0
    · subst h0; have := hP'.hHN_01.1; omega
    · by_cases h1 : id = 1
      · subst h1; have := hP'.hHN_01.2; omega
      · by_cases h2 : id = 2
        · subst h2; exact hH2'
        · by_cases h3 : id = 3
          · subst h3; exact hH3'
          · rw [hP'.hHN_rest id h0 h1 h2 h3]; omega
  have hspace : σ'.liveSpace ≤ 280 * T.vertexCount := by
    have h1 := RealRAMState.liveSpace_le_of_uniform_high σ'
      (MR := 2 * T.m + 2) (MN := 12 * T.m + 4) hP'.hHR_bd hHN_all
    omega
  refine ⟨σ', t₁ + t₂, .seq he₁ he₂, hc1_m, hc1_u, hc2_m, hc2_u,
    fun r hr ↦ by obtain ⟨a, b, c, d, _, hv⟩ := hPM'.1 r hr; exact ⟨a, b, c, d, hv⟩,
    hPM'.2.1, fun i j hi hj hs1 hs2 hv ↦ hPM'.2.2 i j hi hj hs1 hs2 trivial hv,
    by omega, hspace⟩

end Papers.arxiv_2206_02396
