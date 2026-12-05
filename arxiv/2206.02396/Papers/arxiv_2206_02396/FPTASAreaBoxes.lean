module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAreaGeom
public import Papers.arxiv_2206_02396.RealRAMHoare

/-!
# Real-RAM Canonical Vertex-Slab Box Subroutines for the Area FPTAS (`thm:areatri`)

This module implements and verifies two Real-RAM (`Stmt false`) building blocks for the Area
FPTAS (`Theorem 4`):

1. `buildAreaPrevNextStmt`: `O(n)` forward and backward monotone-stack passes precomputing
   `prevLowerIdx` and `nextLowerIdx` for every terrain vertex into `arrN 0, 1[0..T.m]`.
2. `computeAreaBoxStmt`: `O(1)` computation of the canonical vertex-slab box
   `(X0, W_B, Y1) = areaCanonBox T i` and grid steps `(W_B / M, Y1 / M)` into `regR 1..5`.

## Main definitions

* `Papers.arxiv_2206_02396.AreaPrevNextInv`,
* `Papers.arxiv_2206_02396.buildAreaPrevNextStmt`,
* `Papers.arxiv_2206_02396.computeAreaBoxStmt`.

## Main results

* `Papers.arxiv_2206_02396.exec_buildAreaPrevNextStmt`,
* `Papers.arxiv_2206_02396.exec_computeAreaBoxStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: `O(n)` Monotone-Stack Precomputation of `prevLowerIdx` / `nextLowerIdx` -/

/-- State invariant that `arrN 0[i]` encodes `prevLowerIdx T i` (`0` for `none`, `j+1` for
`some j`) and `arrN 1[i]` encodes `nextLowerIdx T i` for every vertex `i : Fin (T.m + 1)`. -/
@[expose] def AreaPrevNextInv (T : Terrain) (σ : RealRAMState) : Prop :=
  (∀ i : Fin (T.m + 1),
    σ.arrN 0 i.val = match prevLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
  (∀ i : Fin (T.m + 1),
    σ.arrN 1 i.val = match nextLowerIdx T i with | none => 0 | some j => j.val + 1)

/-- Characterization of `AreaPrevNextInv`. -/
theorem areaPrevNextInv_iff (T : Terrain) (σ : RealRAMState) :
    AreaPrevNextInv T σ ↔
      (∀ i : Fin (T.m + 1),
        σ.arrN 0 i.val = match prevLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
      (∀ i : Fin (T.m + 1),
        σ.arrN 1 i.val = match nextLowerIdx T i with | none => 0 | some j => j.val + 1) :=
  Iff.rfl

/-- Linear-time monotone-stack Real-RAM pass computing `prevLowerIdx T i` into `arrN 0[i]` for
every terrain vertex `i : Fin (T.m + 1)`. -/
@[expose] def buildPrevLowerStmt : Stmt false :=
  seqList [
    .setN 23 (.const 0),
    .setN 24 (.const 0),
    .whileLoop (.nlt (.reg 23) (.reg 2)) (seqList [
      .whileLoop (.band (.nlt (.const 0) (.reg 24))
          (.rle (.load 1 (.reg 23)) (.load 1 (.load 2 (.sub (.reg 24) (.const 1))))))
        (.setN 24 (.sub (.reg 24) (.const 1))),
      .ite (.neq (.reg 24) (.const 0))
        (.storeN 0 (.reg 23) (.const 0))
        (.storeN 0 (.reg 23) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))),
      .storeN 2 (.reg 24) (.reg 23),
      .setN 24 (.add (.reg 24) (.const 1)),
      .setN 23 (.add (.reg 23) (.const 1))
    ])
  ]

/-- Linear-time monotone-stack Real-RAM pass computing `nextLowerIdx T i` into `arrN 1[i]` for
every terrain vertex `i : Fin (T.m + 1)`. -/
@[expose] def buildNextLowerStmt : Stmt false :=
  seqList [
    .setN 23 (.const 0),
    .setN 24 (.const 0),
    .whileLoop (.nlt (.reg 23) (.reg 2)) (seqList [
      .setN 25 (.sub (.sub (.reg 2) (.const 1)) (.reg 23)),
      .whileLoop (.band (.nlt (.const 0) (.reg 24))
          (.rle (.load 1 (.reg 25)) (.load 1 (.load 2 (.sub (.reg 24) (.const 1))))))
        (.setN 24 (.sub (.reg 24) (.const 1))),
      .ite (.neq (.reg 24) (.const 0))
        (.storeN 1 (.reg 25) (.const 0))
        (.storeN 1 (.reg 25) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))),
      .storeN 2 (.reg 24) (.reg 25),
      .setN 24 (.add (.reg 24) (.const 1)),
      .setN 23 (.add (.reg 23) (.const 1))
    ])
  ]

/-- Precompute `prevLowerIdx` into `arrN 0[0..T.m]` and `nextLowerIdx` into `arrN 1[0..T.m]` in
`O(n)` time using `arrN 2` as monotone stack scratch and `regN 23, 24, 25`. -/
@[expose] def buildAreaPrevNextStmt : Stmt false :=
  .seq buildPrevLowerStmt buildNextLowerStmt

/-- Helper characterizing `prevLowerIdx T i = none` when all `k < i` have `T.ys i ≤ T.ys k`. -/
private theorem prevLowerIdx_eq_none_of {T : Terrain} {i : Fin (T.m + 1)}
    (h : ∀ k : Fin (T.m + 1), k.val < i.val → T.ys i ≤ T.ys k) :
    prevLowerIdx T i = none := by
  cases h0 : prevLowerIdx T i with
  | none => rfl
  | some jL =>
    obtain ⟨hlt, hy, _⟩ := prevLowerIdx_spec h0
    linarith [h jL hlt]

/-- Helper characterizing `prevLowerIdx T i = some jL`. -/
private theorem prevLowerIdx_eq_some_of {T : Terrain} {i jL : Fin (T.m + 1)}
    (hlt : jL.val < i.val) (hy : T.ys jL < T.ys i)
    (hmid : ∀ k : Fin (T.m + 1), jL.val < k.val → k.val < i.val → T.ys i ≤ T.ys k) :
    prevLowerIdx T i = some jL := by
  cases h0 : prevLowerIdx T i with
  | none => linarith [prevLowerIdx_none_spec h0 jL hlt.le]
  | some jL' =>
    obtain ⟨hlt', hy', hmid'⟩ := prevLowerIdx_spec h0
    congr 1; apply Fin.ext
    rcases lt_trichotomy jL'.val jL.val with h1 | h1 | h1
    · linarith [hmid' jL h1 hlt.le]
    · exact h1
    · linarith [hmid jL' h1 hlt']

/-- Helper characterizing `nextLowerIdx T i = none` when all `k > i` have `T.ys i ≤ T.ys k`. -/
private theorem nextLowerIdx_eq_none_of {T : Terrain} {i : Fin (T.m + 1)}
    (h : ∀ k : Fin (T.m + 1), i.val < k.val → T.ys i ≤ T.ys k) :
    nextLowerIdx T i = none := by
  cases h0 : nextLowerIdx T i with
  | none => rfl
  | some jR =>
    obtain ⟨hgt, hy, _⟩ := nextLowerIdx_spec h0
    linarith [h jR hgt]

/-- Helper characterizing `nextLowerIdx T i = some jR`. -/
private theorem nextLowerIdx_eq_some_of {T : Terrain} {i jR : Fin (T.m + 1)}
    (hgt : i.val < jR.val) (hy : T.ys jR < T.ys i)
    (hmid : ∀ k : Fin (T.m + 1), i.val < k.val → k.val < jR.val → T.ys i ≤ T.ys k) :
    nextLowerIdx T i = some jR := by
  cases h0 : nextLowerIdx T i with
  | none => linarith [nextLowerIdx_none_spec h0 jR hgt.le]
  | some jR' =>
    obtain ⟨hgt', hy', hmid'⟩ := nextLowerIdx_spec h0
    congr 1; apply Fin.ext
    rcases lt_trichotomy jR'.val jR.val with h1 | h1 | h1
    · linarith [hmid jR' hgt' h1]
    · exact h1
    · linarith [hmid' jR hgt.le h1]

private theorem exec_buildPrevLowerStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hN : σ₀.regN 2 = T.m + 1) :
    ∃ σ' steps, Exec buildPrevLowerStmt σ₀ σ' steps ∧
      (∀ i : Fin (T.m + 1),
        σ'.arrN 0 i.val = match prevLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
      (∀ id : Fin 16, id ≠ 0 → id ≠ 2 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 0 ≤ max (σ₀.highN 0) (T.m + 1) ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (T.m + 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 75 * (T.m + 1) + 20 := by
  set N := T.m + 1
  let s0 := σ₀.writeRegN 23 0
  let s1 := s0.writeRegN 24 0
  have he0 : Exec (b := false) (.setN 23 (.const 0)) σ₀ s0 2 := .setN _ _ _
  have he1 : Exec (b := false) (.setN 24 (.const 0)) s0 s1 2 := .setN _ _ _
  let popC : BExpr := .band (.nlt (.const 0) (.reg 24))
    (.rle (.load 1 (.reg 23)) (.load 1 (.load 2 (.sub (.reg 24) (.const 1)))))
  have hcp : costB popC ≤ 15 := by decide
  let OuterInv : RealRAMState → Prop := fun σ ↦
    σ.regN 23 ≤ N ∧ σ.regN 24 ≤ σ.regN 23 ∧
    (∀ s < σ.regN 24, σ.arrN 2 s < σ.regN 23) ∧
    (∀ s₁ s₂, s₁ < s₂ → s₂ < σ.regN 24 → σ.arrN 2 s₁ < σ.arrN 2 s₂) ∧
    (∀ j : Fin N, j.val < σ.regN 23 →
      (∃ s < σ.regN 24, σ.arrN 2 s = j.val) ∨
      ∃ s < σ.regN 24, j.val < σ.arrN 2 s ∧
        ∃ h : σ.arrN 2 s < N, T.ys ⟨σ.arrN 2 s, h⟩ ≤ T.ys j) ∧
    (∀ i : Fin N, i.val < σ.regN 23 →
      σ.arrN 0 i.val = match prevLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
    (∀ id : Fin 16, id ≠ 0 → id ≠ 2 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 0 ≤ max (σ₀.highN 0) N ∧ σ.highN 2 ≤ max (σ₀.highN 2) N ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
  have hw := exec_while_potential (b := false) (c := .nlt (.reg 23) (.reg 2))
    (body := seqList [
      .whileLoop popC (.setN 24 (.sub (.reg 24) (.const 1))),
      .ite (.neq (.reg 24) (.const 0))
        (.storeN 0 (.reg 23) (.const 0))
        (.storeN 0 (.reg 23) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))),
      .storeN 2 (.reg 24) (.reg 23),
      .setN 24 (.add (.reg 24) (.const 1)),
      .setN 23 (.add (.reg 23) (.const 1))
    ]) OuterInv (fun σ ↦ N - σ.regN 23)
    (fun σ ↦ 75 * (N - σ.regN 23) + 20 * σ.regN 24)
    (fun σ hO hg ↦ by
      rcases hO with ⟨hi_le, hsp_le, hst_lt, hst_mono, hgap, hprev, hAN, hH0, hH2, hAR, hHR, hRR,
        hRN⟩
      set i := σ.regN 23
      set sp0 := σ.regN 24
      have h2_eq : σ.regN 2 = N := by rw [hRN 2 (by decide) (by decide), hN]
      have hi_lt : i < N := by
        have := of_decide_eq_true hg; simp only [evalN] at this; rwa [h2_eq] at this
      let iFin : Fin N := ⟨i, hi_lt⟩
      -- Inner pop loop:
      let PopInv : RealRAMState → Prop := fun τ ↦
        τ.regN 24 ≤ sp0 ∧
        (∀ s, τ.regN 24 ≤ s → s < sp0 →
          ∃ h : σ.arrN 2 s < N, T.ys iFin ≤ T.ys ⟨σ.arrN 2 s, h⟩) ∧
        τ.arrR = σ.arrR ∧ τ.arrN = σ.arrN ∧ τ.highR = σ.highR ∧ τ.highN = σ.highN ∧
        τ.regR = σ.regR ∧ (∀ r : Fin 32, r ≠ 24 → τ.regN r = σ.regN r)
      have hpop := exec_while_potential (b := false) (c := popC)
        (body := .setN 24 (.sub (.reg 24) (.const 1)))
        PopInv (fun τ ↦ τ.regN 24) (fun τ ↦ 20 * τ.regN 24)
        (fun τ hP hgp ↦ by
          rcases hP with ⟨hspτ, hpopped, hARτ, hANτ, hHRτ, hHNτ, hRRτ, hRNτ⟩
          simp only [popC, evalB_band, evalB_nlt, evalB_rle, evalR, evalN, Bool.and_eq_true] at hgp
          have hpos : 0 < τ.regN 24 := of_decide_eq_true hgp.1
          have hle_y : τ.arrR 1 (τ.regN 23) ≤ τ.arrR 1 (τ.arrN 2 (τ.regN 24 - 1)) :=
            of_decide_eq_true hgp.2
          have h23τ : τ.regN 23 = i := hRNτ 23 (by decide)
          have htop_lt : σ.arrN 2 (τ.regN 24 - 1) < N :=
            (hst_lt (τ.regN 24 - 1) (by omega)).trans hi_lt
          have hle_y' : T.ys iFin ≤ T.ys ⟨σ.arrN 2 (τ.regN 24 - 1), htop_lt⟩ := by
            rw [hARτ, hAR, hANτ, h23τ] at hle_y
            rw [hT.2.2 iFin, hT.2.2 ⟨σ.arrN 2 (τ.regN 24 - 1), htop_lt⟩] at hle_y
            exact hle_y
          let τ1 := τ.writeRegN 24 (τ.regN 24 - 1)
          refine ⟨τ1, 4, .setN _ _ _, ⟨by simp [τ1]; omega, fun s hs1 hs2 ↦ ?_,
              hARτ, hANτ, hHRτ, hHNτ, hRRτ, fun r hr ↦ by simp [τ1, hr, hRNτ r hr]⟩,
            by simp [τ1]; omega, by simp [τ1]; omega⟩
          simp only [τ1, RealRAMState.writeRegN_regN_self] at hs1
          rcases eq_or_lt_of_le hs1 with rfl | hgt
          · exact ⟨htop_lt, hle_y'⟩
          · exact hpopped s (by omega) hs2)
        σ ⟨le_refl _, fun s hs1 hs2 ↦ by omega, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
      obtain ⟨σ1, t_p, he_p, hP1, hgp_f, ht_p⟩ := hpop
      rcases hP1 with ⟨hsp1_le, hpopped1, hAR1, hAN1, hHR1, hHN1, hRR1, hRN1⟩
      set sp1 := σ1.regN 24
      have h23_1 : σ1.regN 23 = i := hRN1 23 (by decide)
      -- Exact `prevLowerIdx T iFin` value:
      let ansVal : ℕ := match prevLowerIdx T iFin with | none => 0 | some j => j.val + 1
      have hite : ∃ σ2 t_ite, Exec (b := false)
          (.ite (.neq (.reg 24) (.const 0))
            (.storeN 0 (.reg 23) (.const 0))
            (.storeN 0 (.reg 23) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))))
          σ1 σ2 t_ite ∧
          t_ite ≤ 12 ∧
          σ2 = σ1.writeArrN 0 i ansVal := by
        by_cases hsp0 : sp1 = 0
        · have hct : evalB (.neq (.reg 24) (.const 0)) σ1 = true := by
            simp [evalN, sp1, hsp0]
          have hnone : prevLowerIdx T iFin = none := by
            refine prevLowerIdx_eq_none_of fun k hk ↦ ?_
            rcases hgap k hk with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, _, hlt_s, hys_le⟩
            · obtain ⟨hlt_s, hy_le⟩ := hpopped1 s (by omega) hs_lt
              have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = k := Fin.ext hs_eq
              rwa [hfin] at hy_le
            · obtain ⟨hlt_s', hy_le⟩ := hpopped1 s (by omega) hs_lt
              exact hy_le.trans hys_le
          have hans0 : ansVal = 0 := by simp [ansVal, hnone]
          have he : Exec (b := false) (.storeN 0 (.reg 23) (.const 0)) σ1
              (σ1.writeArrN 0 i ansVal) 3 := by
            have h := Exec.storeN (b := false) 0 (.reg 23) (.const 0) σ1
            have hi : evalN (.reg 23) σ1 = i := h23_1
            have hv : evalN (.const 0) σ1 = ansVal := hans0.symm
            rwa [hi, hv] at h
          refine ⟨σ1.writeArrN 0 i ansVal, _, .iteTrue hct he, ?_, rfl⟩
          have hc : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
          omega
        · have hcf : evalB (.neq (.reg 24) (.const 0)) σ1 = false := by
            simp [evalN, sp1, hsp0]
          have hsp1_pos : 0 < sp1 := by omega
          have htop_lt_i : σ.arrN 2 (sp1 - 1) < i := hst_lt (sp1 - 1) (by omega)
          have htop_lt_N : σ.arrN 2 (sp1 - 1) < N := htop_lt_i.trans hi_lt
          let topFin : Fin N := ⟨σ.arrN 2 (sp1 - 1), htop_lt_N⟩
          have htop_y : T.ys topFin < T.ys iFin := by
            simp only [popC, evalB_band, evalB_nlt, evalB_rle, evalR, evalN,
              Bool.and_eq_false_iff] at hgp_f
            have hnot_le : ¬ σ1.arrR 1 (σ1.regN 23) ≤ σ1.arrR 1 (σ1.arrN 2 (σ1.regN 24 - 1)) := by
              rcases hgp_f with h1 | h2
              · exact absurd hsp1_pos (of_decide_eq_false h1)
              · exact of_decide_eq_false h2
            rw [hAR1, hAR, hAN1, h23_1] at hnot_le
            rw [hT.2.2 iFin, hT.2.2 topFin] at hnot_le
            linarith
          have hsome : prevLowerIdx T iFin = some topFin := by
            refine prevLowerIdx_eq_some_of htop_lt_i htop_y fun k hk1 hk2 ↦ ?_
            dsimp only [topFin] at hk1
            rcases hgap k hk2 with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, hk_s, hlt_s, hys_le⟩
            · have hs_ge : sp1 ≤ s := by
                by_contra hlt; push Not at hlt
                rcases eq_or_lt_of_le (show s ≤ sp1 - 1 by omega) with rfl | hlt'
                · omega
                · have := hst_mono s (sp1 - 1) hlt' (by omega); omega
              obtain ⟨hlt_s, hy_le⟩ := hpopped1 s hs_ge hs_lt
              have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = k := Fin.ext hs_eq
              rwa [hfin] at hy_le
            · have hs_ge : sp1 ≤ s := by
                by_contra hlt; push Not at hlt
                rcases eq_or_lt_of_le (show s ≤ sp1 - 1 by omega) with rfl | hlt'
                · omega
                · have := hst_mono s (sp1 - 1) hlt' (by omega); omega
              obtain ⟨hlt_s', hy_le⟩ := hpopped1 s hs_ge hs_lt
              exact hy_le.trans hys_le
          have hans : ansVal = σ.arrN 2 (sp1 - 1) + 1 := by simp [ansVal, hsome, topFin]
          let valE : NExpr := .add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1)
          have hcv : costN valE = 6 := rfl
          have he : Exec (b := false) (.storeN 0 (.reg 23) valE) σ1
              (σ1.writeArrN 0 i ansVal) (1 + costN (.reg 23) + costN valE) := by
            have h := Exec.storeN (b := false) 0 (.reg 23) valE σ1
            have hi : evalN (.reg 23) σ1 = i := h23_1
            have hv : evalN valE σ1 = ansVal := by
              simp only [valE, evalN, hAN1, sp1, hans]
            rwa [hi, hv] at h
          refine ⟨σ1.writeArrN 0 i ansVal, _, .iteFalse hcf he, ?_, rfl⟩
          have hc : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
          have hcr : costN (.reg 23) = 1 := rfl
          rw [hc, hcr, hcv]
      obtain ⟨σ2, t_ite, he_ite, ht_ite, hσ2_eq⟩ := hite
      let σ3 := σ2.writeArrN 2 sp1 i
      let σ4 := σ3.writeRegN 24 (sp1 + 1)
      let σ5 := σ4.writeRegN 23 (i + 1)
      have he_push : Exec (b := false) (.storeN 2 (.reg 24) (.reg 23)) σ2 σ3 3 := by
        have h := Exec.storeN (b := false) 2 (.reg 24) (.reg 23) σ2
        have h1 : evalN (.reg 24) σ2 = sp1 := by simp [evalN, hσ2_eq, sp1]
        have h2 : evalN (.reg 23) σ2 = i := by simp [evalN, hσ2_eq, h23_1]
        rwa [h1, h2] at h
      have he_inc24 : Exec (b := false) (.setN 24 (.add (.reg 24) (.const 1))) σ3 σ4 4 := by
        have h := Exec.setN (b := false) 24 (.add (.reg 24) (.const 1)) σ3
        have hv : evalN (.add (.reg 24) (.const 1)) σ3 = sp1 + 1 := by
          simp [evalN, σ3, hσ2_eq, sp1]
        rwa [hv] at h
      have he_inc23 : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) σ4 σ5 4 := by
        have h := Exec.setN (b := false) 23 (.add (.reg 23) (.const 1)) σ4
        have hv : evalN (.add (.reg 23) (.const 1)) σ4 = i + 1 := by
          simp [evalN, σ4, σ3, hσ2_eq, h23_1]
        rwa [hv] at h
      have hA2_5 : ∀ s, σ5.arrN 2 s = if s = sp1 then i else σ.arrN 2 s := by
        intro s
        by_cases hs : s = sp1
        · subst hs; simp [σ5, σ4, σ3]
        · simp [hs, σ5, σ4, σ3, hσ2_eq, hAN1]
      refine ⟨σ5, _, .seq he_p (.seq he_ite (.seq he_push (.seq he_inc24 he_inc23))),
        ⟨by simp [σ5]; omega, by simp [σ5, σ4]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by simp [σ5, σ4, σ3, hσ2_eq, hAR1, hAR],
          by simp [σ5, σ4, σ3, hσ2_eq, hHR1, hHR],
          by simp [σ5, σ4, σ3, hσ2_eq, hRR1, hRR],
          fun r hr23 hr24 ↦ by simp [σ5, σ4, σ3, hσ2_eq, hr23, hr24, hRN1 r hr24, hRN r hr23 hr24]⟩,
        by simp [σ5]; omega, ?_⟩
      · intro s hs
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)] at hs ⊢
        rw [hA2_5 s]
        split_ifs with h
        · omega
        · have := hst_lt s (by omega); omega
      · intro s₁ s₂ h12 h2
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23),
          RealRAMState.writeRegN_regN_self] at h2
        rw [hA2_5 s₁, hA2_5 s₂]
        have hs1_ne : s₁ ≠ sp1 := by omega
        simp only [hs1_ne, ↓reduceIte]
        split_ifs with hs2
        · exact hst_lt s₁ (by omega)
        · exact hst_mono s₁ s₂ h12 (by omega)
      · intro j hj
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)] at hj ⊢
        have hsp1_eq : σ5.arrN 2 sp1 = i := by simp [hA2_5]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rcases hgap j hlt with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, hj_s, hlt_s, hys_le⟩
          · by_cases hs1 : s < sp1
            · have hs_eq' : σ5.arrN 2 s = σ.arrN 2 s := by
                rw [hA2_5 s]; simp [show s ≠ sp1 by omega]
              left; refine ⟨s, by omega, ?_⟩
              rw [hs_eq']; exact hs_eq
            · right; refine ⟨sp1, by omega, ?_, ?_⟩
              · rw [hsp1_eq]; exact hlt
              · obtain ⟨hlt_s, hy_le⟩ := hpopped1 s (by omega) hs_lt
                have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = j := Fin.ext hs_eq
                rw [hfin] at hy_le
                refine ⟨by rw [hsp1_eq]; exact hi_lt, ?_⟩
                have hfin2 : (⟨σ5.arrN 2 sp1, by rw [hsp1_eq]; exact hi_lt⟩ : Fin N) = iFin :=
                  Fin.ext hsp1_eq
                rwa [hfin2]
          · by_cases hs1 : s < sp1
            · have hs_eq' : σ5.arrN 2 s = σ.arrN 2 s := by
                rw [hA2_5 s]; simp [show s ≠ sp1 by omega]
              right; refine ⟨s, by omega, ?_, ?_⟩
              · rw [hs_eq']; exact hj_s
              · refine ⟨by rw [hs_eq']; exact hlt_s, ?_⟩
                have hfin : (⟨σ5.arrN 2 s, by rw [hs_eq']; exact hlt_s⟩ : Fin N) =
                    ⟨σ.arrN 2 s, hlt_s⟩ := Fin.ext hs_eq'
                rwa [hfin]
            · right; refine ⟨sp1, by omega, ?_, ?_⟩
              · rw [hsp1_eq]; exact hlt
              · obtain ⟨hlt_s', hy_le⟩ := hpopped1 s (by omega) hs_lt
                refine ⟨by rw [hsp1_eq]; exact hi_lt, ?_⟩
                have hfin2 : (⟨σ5.arrN 2 sp1, by rw [hsp1_eq]; exact hi_lt⟩ : Fin N) = iFin :=
                  Fin.ext hsp1_eq
                rw [hfin2]; exact hy_le.trans hys_le
        · left; refine ⟨sp1, by omega, ?_⟩
          rw [hsp1_eq]; exact heq.symm
      · intro j hj
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self] at hj
        change (σ2.writeArrN 2 sp1 i).arrN 0 j.val = _
        rw [RealRAMState.writeArrN_arrN_ne_id _ (by decide : (0 : Fin 16) ≠ 2), hσ2_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega : j.val ≠ i), hAN1]
          exact hprev j hlt
        · rw [heq, RealRAMState.writeArrN_arrN_self]
          have hfin : j = iFin := Fin.ext heq
          rw [hfin]
      · intro id h0 h2
        simp only [σ5, σ4, σ3, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
          RealRAMState.writeArrN_arrN_ne_id _ h2, RealRAMState.writeArrN_highN_ne _ h2, hσ2_eq,
          RealRAMState.writeArrN_arrN_ne_id _ h0, RealRAMState.writeArrN_highN_ne _ h0, hAN1, hHN1]
        exact hAN id h0 h2
      · simp only [σ5, σ4, σ3, RealRAMState.writeRegN_highN,
          RealRAMState.writeArrN_highN_ne _ (by decide : (0 : Fin 16) ≠ 2), hσ2_eq,
          RealRAMState.writeArrN_highN_self, hHN1]
        exact max_le hH0 (le_max_of_le_right (by omega))
      · simp only [σ5, σ4, σ3, RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self,
          hσ2_eq, RealRAMState.writeArrN_highN_ne _ (by decide : (2 : Fin 16) ≠ 0), hHN1]
        exact max_le hH2 (le_max_of_le_right (by omega))
      · have hcw : costB (.nlt (.reg 23) (.reg 2)) = 3 := rfl
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)]
        rw [hcw]; omega)
    s1 ⟨Nat.zero_le _, le_refl _, fun s hs ↦ by simp [s1] at hs,
      fun _ s₂ _ hs ↦ by simp [s1] at hs, fun j hj ↦ by simp [s1, s0] at hj,
      fun i hi ↦ by simp [s1, s0] at hi, fun _ _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, rfl, rfl, rfl,
      fun r h23 h24 ↦ by simp [s1, s0, h23, h24]⟩
  obtain ⟨s2, t_w, he_w, hO2, hgf, ht_w⟩ := hw
  rcases hO2 with ⟨hi_le, _, _, _, _, hprev2, hAN2, hH0, hH2, hAR2, hHR2, hRR2, hRN2⟩
  have h2_2 : s2.regN 2 = N := by rw [hRN2 2 (by decide) (by decide), hN]
  have hi_eq : s2.regN 23 = N := by
    have hnot : ¬ s2.regN 23 < s2.regN 2 := of_decide_eq_false hgf
    omega
  have hcw : costB (.nlt (.reg 23) (.reg 2)) = 3 := rfl
  refine ⟨s2, _, by unfold buildPrevLowerStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he0 (.seq he1 he_w),
    fun i ↦ hprev2 i (by rw [hi_eq]; exact i.isLt), hAN2, hH0, hH2, hAR2, hHR2, hRR2, hRN2, ?_⟩
  simp only [s1, s0, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24), Nat.sub_zero, mul_zero,
    add_zero] at ht_w
  rw [hcw] at ht_w; omega

private theorem exec_buildNextLowerStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hN : σ₀.regN 2 = T.m + 1) :
    ∃ σ' steps, Exec buildNextLowerStmt σ₀ σ' steps ∧
      (∀ i : Fin (T.m + 1),
        σ'.arrN 1 i.val = match nextLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
      (∀ id : Fin 16, id ≠ 1 → id ≠ 2 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 1 ≤ max (σ₀.highN 1) (T.m + 1) ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (T.m + 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → r ≠ 25 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 80 * (T.m + 1) + 20 := by
  set N := T.m + 1
  let s0 := σ₀.writeRegN 23 0
  let s1 := s0.writeRegN 24 0
  have he0 : Exec (b := false) (.setN 23 (.const 0)) σ₀ s0 2 := .setN _ _ _
  have he1 : Exec (b := false) (.setN 24 (.const 0)) s0 s1 2 := .setN _ _ _
  let popC : BExpr := .band (.nlt (.const 0) (.reg 24))
    (.rle (.load 1 (.reg 25)) (.load 1 (.load 2 (.sub (.reg 24) (.const 1)))))
  have hcp : costB popC ≤ 15 := by decide
  let OuterInv : RealRAMState → Prop := fun σ ↦
    σ.regN 23 ≤ N ∧ σ.regN 24 ≤ σ.regN 23 ∧
    (∀ s < σ.regN 24, N - σ.regN 23 ≤ σ.arrN 2 s ∧ σ.arrN 2 s < N) ∧
    (∀ s₁ s₂, s₁ < s₂ → s₂ < σ.regN 24 → σ.arrN 2 s₂ < σ.arrN 2 s₁) ∧
    (∀ j : Fin N, N - σ.regN 23 ≤ j.val →
      (∃ s < σ.regN 24, σ.arrN 2 s = j.val) ∨
      ∃ s < σ.regN 24, σ.arrN 2 s < j.val ∧
        ∃ h : σ.arrN 2 s < N, T.ys ⟨σ.arrN 2 s, h⟩ ≤ T.ys j) ∧
    (∀ i : Fin N, N - σ.regN 23 ≤ i.val →
      σ.arrN 1 i.val = match nextLowerIdx T i with | none => 0 | some j => j.val + 1) ∧
    (∀ id : Fin 16, id ≠ 1 → id ≠ 2 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 1 ≤ max (σ₀.highN 1) N ∧ σ.highN 2 ≤ max (σ₀.highN 2) N ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → r ≠ 25 → σ.regN r = σ₀.regN r)
  have hw := exec_while_potential (b := false) (c := .nlt (.reg 23) (.reg 2))
    (body := seqList [
      .setN 25 (.sub (.sub (.reg 2) (.const 1)) (.reg 23)),
      .whileLoop popC (.setN 24 (.sub (.reg 24) (.const 1))),
      .ite (.neq (.reg 24) (.const 0))
        (.storeN 1 (.reg 25) (.const 0))
        (.storeN 1 (.reg 25) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))),
      .storeN 2 (.reg 24) (.reg 25),
      .setN 24 (.add (.reg 24) (.const 1)),
      .setN 23 (.add (.reg 23) (.const 1))
    ]) OuterInv (fun σ ↦ N - σ.regN 23)
    (fun σ ↦ 80 * (N - σ.regN 23) + 20 * σ.regN 24)
    (fun σ hO hg ↦ by
      rcases hO with ⟨hk_le, hsp_le, hst_bd, hst_anti, hgap, hnext, hAN, hH1, hH2, hAR, hHR, hRR,
        hRN⟩
      set k := σ.regN 23
      set sp0 := σ.regN 24
      have h2_eq : σ.regN 2 = N := by rw [hRN 2 (by decide) (by decide) (by decide), hN]
      have hk_lt : k < N := by
        have := of_decide_eq_true hg; simp only [evalN] at this; rwa [h2_eq] at this
      set i := N - 1 - k
      have hi_lt : i < N := by omega
      have hi_succ : i + 1 = N - k := by omega
      let iFin : Fin N := ⟨i, hi_lt⟩
      let σ0 := σ.writeRegN 25 i
      have he_i : Exec (b := false) (.setN 25 (.sub (.sub (.reg 2) (.const 1)) (.reg 23)))
          σ σ0 6 := by
        have h := Exec.setN (b := false) 25 (.sub (.sub (.reg 2) (.const 1)) (.reg 23)) σ
        have hv : evalN (.sub (.sub (.reg 2) (.const 1)) (.reg 23)) σ = i := by
          simp [evalN, h2_eq, k, i]
        rwa [hv] at h
      -- Inner pop loop:
      let PopInv : RealRAMState → Prop := fun τ ↦
        τ.regN 24 ≤ sp0 ∧
        (∀ s, τ.regN 24 ≤ s → s < sp0 →
          ∃ h : σ.arrN 2 s < N, T.ys iFin ≤ T.ys ⟨σ.arrN 2 s, h⟩) ∧
        τ.arrR = σ.arrR ∧ τ.arrN = σ.arrN ∧ τ.highR = σ.highR ∧ τ.highN = σ.highN ∧
        τ.regR = σ.regR ∧ (∀ r : Fin 32, r ≠ 24 → τ.regN r = σ0.regN r)
      have hpop := exec_while_potential (b := false) (c := popC)
        (body := .setN 24 (.sub (.reg 24) (.const 1)))
        PopInv (fun τ ↦ τ.regN 24) (fun τ ↦ 20 * τ.regN 24)
        (fun τ hP hgp ↦ by
          rcases hP with ⟨hspτ, hpopped, hARτ, hANτ, hHRτ, hHNτ, hRRτ, hRNτ⟩
          simp only [popC, evalB_band, evalB_nlt, evalB_rle, evalR, evalN, Bool.and_eq_true] at hgp
          have hpos : 0 < τ.regN 24 := of_decide_eq_true hgp.1
          have hle_y : τ.arrR 1 (τ.regN 25) ≤ τ.arrR 1 (τ.arrN 2 (τ.regN 24 - 1)) :=
            of_decide_eq_true hgp.2
          have h25τ : τ.regN 25 = i := by rw [hRNτ 25 (by decide)]; simp [σ0]
          have htop_lt : σ.arrN 2 (τ.regN 24 - 1) < N := (hst_bd (τ.regN 24 - 1) (by omega)).2
          have hle_y' : T.ys iFin ≤ T.ys ⟨σ.arrN 2 (τ.regN 24 - 1), htop_lt⟩ := by
            rw [hARτ, hAR, hANτ, h25τ] at hle_y
            rw [hT.2.2 iFin, hT.2.2 ⟨σ.arrN 2 (τ.regN 24 - 1), htop_lt⟩] at hle_y
            exact hle_y
          let τ1 := τ.writeRegN 24 (τ.regN 24 - 1)
          refine ⟨τ1, 4, .setN _ _ _, ⟨by simp [τ1]; omega, fun s hs1 hs2 ↦ ?_,
              hARτ, hANτ, hHRτ, hHNτ, hRRτ, fun r hr ↦ by simp [τ1, hr, hRNτ r hr]⟩,
            by simp [τ1]; omega, by simp [τ1]; omega⟩
          simp only [τ1, RealRAMState.writeRegN_regN_self] at hs1
          rcases eq_or_lt_of_le hs1 with rfl | hgt
          · exact ⟨htop_lt, hle_y'⟩
          · exact hpopped s (by omega) hs2)
        σ0 ⟨by simp [σ0, sp0], fun s hs1 hs2 ↦ by simp [σ0] at hs1; omega,
          rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
      obtain ⟨σ1, t_p, he_p, hP1, hgp_f, ht_p⟩ := hpop
      rcases hP1 with ⟨hsp1_le, hpopped1, hAR1, hAN1, hHR1, hHN1, hRR1, hRN1⟩
      set sp1 := σ1.regN 24
      have h25_1 : σ1.regN 25 = i := by rw [hRN1 25 (by decide)]; simp [σ0]
      have h23_1 : σ1.regN 23 = k := by rw [hRN1 23 (by decide)]; simp [σ0, k]
      let ansVal : ℕ := match nextLowerIdx T iFin with | none => 0 | some j => j.val + 1
      have hite : ∃ σ2 t_ite, Exec (b := false)
          (.ite (.neq (.reg 24) (.const 0))
            (.storeN 1 (.reg 25) (.const 0))
            (.storeN 1 (.reg 25) (.add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1))))
          σ1 σ2 t_ite ∧
          t_ite ≤ 12 ∧
          σ2 = σ1.writeArrN 1 i ansVal := by
        by_cases hsp0 : sp1 = 0
        · have hct : evalB (.neq (.reg 24) (.const 0)) σ1 = true := by
            simp [evalN, sp1, hsp0]
          have hnone : nextLowerIdx T iFin = none := by
            refine nextLowerIdx_eq_none_of fun j hj ↦ ?_
            dsimp only [iFin] at hj
            rcases hgap j (by omega) with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, _, hlt_s, hys_le⟩
            · obtain ⟨hlt_s, hy_le⟩ := hpopped1 s (by omega) hs_lt
              have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = j := Fin.ext hs_eq
              rwa [hfin] at hy_le
            · obtain ⟨hlt_s', hy_le⟩ := hpopped1 s (by omega) hs_lt
              exact hy_le.trans hys_le
          have hans0 : ansVal = 0 := by simp [ansVal, hnone]
          have he : Exec (b := false) (.storeN 1 (.reg 25) (.const 0)) σ1
              (σ1.writeArrN 1 i ansVal) 3 := by
            have h := Exec.storeN (b := false) 1 (.reg 25) (.const 0) σ1
            have hi : evalN (.reg 25) σ1 = i := h25_1
            have hv : evalN (.const 0) σ1 = ansVal := hans0.symm
            rwa [hi, hv] at h
          refine ⟨σ1.writeArrN 1 i ansVal, _, .iteTrue hct he, ?_, rfl⟩
          have hc : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
          omega
        · have hcf : evalB (.neq (.reg 24) (.const 0)) σ1 = false := by
            simp [evalN, sp1, hsp0]
          have hsp1_pos : 0 < sp1 := by omega
          have htop_bd := hst_bd (sp1 - 1) (by omega)
          have htop_gt_i : i < σ.arrN 2 (sp1 - 1) := by omega
          let topFin : Fin N := ⟨σ.arrN 2 (sp1 - 1), htop_bd.2⟩
          have htop_y : T.ys topFin < T.ys iFin := by
            simp only [popC, evalB_band, evalB_nlt, evalB_rle, evalR, evalN,
              Bool.and_eq_false_iff] at hgp_f
            have hnot_le : ¬ σ1.arrR 1 (σ1.regN 25) ≤ σ1.arrR 1 (σ1.arrN 2 (σ1.regN 24 - 1)) := by
              rcases hgp_f with h1 | h2
              · exact absurd hsp1_pos (of_decide_eq_false h1)
              · exact of_decide_eq_false h2
            rw [hAR1, hAR, hAN1, h25_1] at hnot_le
            rw [hT.2.2 iFin, hT.2.2 topFin] at hnot_le
            linarith
          have hsome : nextLowerIdx T iFin = some topFin := by
            refine nextLowerIdx_eq_some_of htop_gt_i htop_y fun j hj1 hj2 ↦ ?_
            dsimp only [iFin, topFin] at hj1 hj2
            rcases hgap j (by omega) with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, hj_s, hlt_s, hys_le⟩
            · have hs_ge : sp1 ≤ s := by
                by_contra hlt; push Not at hlt
                rcases eq_or_lt_of_le (show s ≤ sp1 - 1 by omega) with rfl | hlt'
                · omega
                · have := hst_anti s (sp1 - 1) hlt' (by omega); omega
              obtain ⟨hlt_s, hy_le⟩ := hpopped1 s hs_ge hs_lt
              have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = j := Fin.ext hs_eq
              rwa [hfin] at hy_le
            · have hs_ge : sp1 ≤ s := by
                by_contra hlt; push Not at hlt
                rcases eq_or_lt_of_le (show s ≤ sp1 - 1 by omega) with rfl | hlt'
                · omega
                · have := hst_anti s (sp1 - 1) hlt' (by omega); omega
              obtain ⟨hlt_s', hy_le⟩ := hpopped1 s hs_ge hs_lt
              exact hy_le.trans hys_le
          have hans : ansVal = σ.arrN 2 (sp1 - 1) + 1 := by simp [ansVal, hsome, topFin]
          let valE : NExpr := .add (.load 2 (.sub (.reg 24) (.const 1))) (.const 1)
          have hcv : costN valE = 6 := rfl
          have he : Exec (b := false) (.storeN 1 (.reg 25) valE) σ1
              (σ1.writeArrN 1 i ansVal) (1 + costN (.reg 25) + costN valE) := by
            have h := Exec.storeN (b := false) 1 (.reg 25) valE σ1
            have hi : evalN (.reg 25) σ1 = i := h25_1
            have hv : evalN valE σ1 = ansVal := by
              simp only [valE, evalN, hAN1, sp1, hans]
            rwa [hi, hv] at h
          refine ⟨σ1.writeArrN 1 i ansVal, _, .iteFalse hcf he, ?_, rfl⟩
          have hc : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
          have hcr : costN (.reg 25) = 1 := rfl
          rw [hc, hcr, hcv]
      obtain ⟨σ2, t_ite, he_ite, ht_ite, hσ2_eq⟩ := hite
      let σ3 := σ2.writeArrN 2 sp1 i
      let σ4 := σ3.writeRegN 24 (sp1 + 1)
      let σ5 := σ4.writeRegN 23 (k + 1)
      have he_push : Exec (b := false) (.storeN 2 (.reg 24) (.reg 25)) σ2 σ3 3 := by
        have h := Exec.storeN (b := false) 2 (.reg 24) (.reg 25) σ2
        have h1 : evalN (.reg 24) σ2 = sp1 := by simp [evalN, hσ2_eq, sp1]
        have h2 : evalN (.reg 25) σ2 = i := by simp [evalN, hσ2_eq, h25_1]
        rwa [h1, h2] at h
      have he_inc24 : Exec (b := false) (.setN 24 (.add (.reg 24) (.const 1))) σ3 σ4 4 := by
        have h := Exec.setN (b := false) 24 (.add (.reg 24) (.const 1)) σ3
        have hv : evalN (.add (.reg 24) (.const 1)) σ3 = sp1 + 1 := by
          simp [evalN, σ3, hσ2_eq, sp1]
        rwa [hv] at h
      have he_inc23 : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) σ4 σ5 4 := by
        have h := Exec.setN (b := false) 23 (.add (.reg 23) (.const 1)) σ4
        have hv : evalN (.add (.reg 23) (.const 1)) σ4 = k + 1 := by
          simp [evalN, σ4, σ3, hσ2_eq, h23_1]
        rwa [hv] at h
      have hA2_5 : ∀ s, σ5.arrN 2 s = if s = sp1 then i else σ.arrN 2 s := by
        intro s
        by_cases hs : s = sp1
        · subst hs; simp [σ5, σ4, σ3]
        · simp [hs, σ5, σ4, σ3, hσ2_eq, hAN1]
      refine ⟨σ5, _, .seq he_i (.seq he_p (.seq he_ite (.seq he_push (.seq he_inc24 he_inc23)))),
        ⟨by simp [σ5]; omega, by simp [σ5, σ4]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by simp [σ5, σ4, σ3, hσ2_eq, hAR1, hAR],
          by simp [σ5, σ4, σ3, hσ2_eq, hHR1, hHR],
          by simp [σ5, σ4, σ3, hσ2_eq, hRR1, hRR],
          fun r hr23 hr24 hr25 ↦ by
            simp [σ5, σ4, σ3, hσ2_eq, hr23, hr24, hRN1 r hr24, σ0, hr25, hRN r hr23 hr24 hr25]⟩,
        by simp [σ5]; omega, ?_⟩
      · intro s hs
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)] at hs ⊢
        rw [hA2_5 s]
        split_ifs with h
        · omega
        · have := hst_bd s (by omega); omega
      · intro s₁ s₂ h12 h2
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23),
          RealRAMState.writeRegN_regN_self] at h2
        rw [hA2_5 s₁, hA2_5 s₂]
        have hs1_ne : s₁ ≠ sp1 := by omega
        simp only [hs1_ne, ↓reduceIte]
        split_ifs with hs2
        · have := (hst_bd s₁ (by omega)).1; omega
        · exact hst_anti s₁ s₂ h12 (by omega)
      · intro j hj
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)] at hj ⊢
        have hsp1_eq : σ5.arrN 2 sp1 = i := by simp [hA2_5]
        by_cases hjeq : j.val = i
        · left; refine ⟨sp1, by omega, ?_⟩
          rw [hsp1_eq]; exact hjeq.symm
        · have hj_gt : N - k ≤ j.val := by omega
          rcases hgap j hj_gt with ⟨s, hs_lt, hs_eq⟩ | ⟨s, hs_lt, hj_s, hlt_s, hys_le⟩
          · by_cases hs1 : s < sp1
            · have hs_eq' : σ5.arrN 2 s = σ.arrN 2 s := by
                rw [hA2_5 s]; simp [show s ≠ sp1 by omega]
              left; refine ⟨s, by omega, ?_⟩
              rw [hs_eq']; exact hs_eq
            · right; refine ⟨sp1, by omega, ?_, ?_⟩
              · rw [hsp1_eq]; omega
              · obtain ⟨hlt_s, hy_le⟩ := hpopped1 s (by omega) hs_lt
                have hfin : (⟨σ.arrN 2 s, hlt_s⟩ : Fin N) = j := Fin.ext hs_eq
                rw [hfin] at hy_le
                refine ⟨by rw [hsp1_eq]; exact hi_lt, ?_⟩
                have hfin2 : (⟨σ5.arrN 2 sp1, by rw [hsp1_eq]; exact hi_lt⟩ : Fin N) = iFin :=
                  Fin.ext hsp1_eq
                rwa [hfin2]
          · by_cases hs1 : s < sp1
            · have hs_eq' : σ5.arrN 2 s = σ.arrN 2 s := by
                rw [hA2_5 s]; simp [show s ≠ sp1 by omega]
              right; refine ⟨s, by omega, ?_, ?_⟩
              · rw [hs_eq']; exact hj_s
              · refine ⟨by rw [hs_eq']; exact hlt_s, ?_⟩
                have hfin : (⟨σ5.arrN 2 s, by rw [hs_eq']; exact hlt_s⟩ : Fin N) =
                    ⟨σ.arrN 2 s, hlt_s⟩ := Fin.ext hs_eq'
                rwa [hfin]
            · right; refine ⟨sp1, by omega, ?_, ?_⟩
              · rw [hsp1_eq]; omega
              · obtain ⟨hlt_s', hy_le⟩ := hpopped1 s (by omega) hs_lt
                refine ⟨by rw [hsp1_eq]; exact hi_lt, ?_⟩
                have hfin2 : (⟨σ5.arrN 2 sp1, by rw [hsp1_eq]; exact hi_lt⟩ : Fin N) = iFin :=
                  Fin.ext hsp1_eq
                rw [hfin2]; exact hy_le.trans hys_le
      · intro j hj
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self] at hj
        change (σ2.writeArrN 2 sp1 i).arrN 1 j.val = _
        rw [RealRAMState.writeArrN_arrN_ne_id _ (by decide : (1 : Fin 16) ≠ 2), hσ2_eq]
        by_cases hjeq : j.val = i
        · rw [hjeq, RealRAMState.writeArrN_arrN_self]
          have hfin : j = iFin := Fin.ext hjeq
          rw [hfin]
        · rw [RealRAMState.writeArrN_arrN_ne_idx _ _ hjeq, hAN1]
          exact hnext j (by omega)
      · intro id h1 h2
        simp only [σ5, σ4, σ3, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
          RealRAMState.writeArrN_arrN_ne_id _ h2, RealRAMState.writeArrN_highN_ne _ h2, hσ2_eq,
          RealRAMState.writeArrN_arrN_ne_id _ h1, RealRAMState.writeArrN_highN_ne _ h1, hAN1, hHN1]
        exact hAN id h1 h2
      · simp only [σ5, σ4, σ3, RealRAMState.writeRegN_highN,
          RealRAMState.writeArrN_highN_ne _ (by decide : (1 : Fin 16) ≠ 2), hσ2_eq,
          RealRAMState.writeArrN_highN_self, hHN1]
        exact max_le hH1 (le_max_of_le_right (by omega))
      · simp only [σ5, σ4, σ3, RealRAMState.writeRegN_highN, RealRAMState.writeArrN_highN_self,
          hσ2_eq, RealRAMState.writeArrN_highN_ne _ (by decide : (2 : Fin 16) ≠ 1), hHN1]
        exact max_le hH2 (le_max_of_le_right (by omega))
      · have hcw : costB (.nlt (.reg 23) (.reg 2)) = 3 := rfl
        simp only [σ5, σ4, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23)]
        rw [hcw]; simp only [σ0, RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 25)]
          at ht_p
        omega)
    s1 ⟨Nat.zero_le _, le_refl _, fun s hs ↦ by simp [s1] at hs,
      fun _ s₂ _ hs ↦ by simp [s1] at hs, fun j hj ↦ by simp [s1, s0] at hj; omega,
      fun i hi ↦ by simp [s1, s0] at hi; omega, fun _ _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, rfl, rfl, rfl,
      fun r h23 h24 _ ↦ by simp [s1, s0, h23, h24]⟩
  obtain ⟨s2, t_w, he_w, hO2, hgf, ht_w⟩ := hw
  rcases hO2 with ⟨hk_le, _, _, _, _, hnext2, hAN2, hH1, hH2, hAR2, hHR2, hRR2, hRN2⟩
  have h2_2 : s2.regN 2 = N := by rw [hRN2 2 (by decide) (by decide) (by decide), hN]
  have hk_eq : s2.regN 23 = N := by
    have hnot : ¬ s2.regN 23 < s2.regN 2 := of_decide_eq_false hgf
    omega
  have hcw : costB (.nlt (.reg 23) (.reg 2)) = 3 := rfl
  refine ⟨s2, _, by unfold buildNextLowerStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he0 (.seq he1 he_w),
    fun i ↦ hnext2 i (by rw [hk_eq]; omega), hAN2, hH1, hH2, hAR2, hHR2, hRR2, hRN2, ?_⟩
  simp only [s1, s0, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24), Nat.sub_zero, mul_zero,
    add_zero] at ht_w
  rw [hcw] at ht_w; omega

/-- Full Hoare rule for `buildAreaPrevNextStmt`: `O(n)` steps and `O(n)` space. -/
theorem exec_buildAreaPrevNextStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hN : σ₀.regN 2 = T.m + 1) :
    ∃ σ' steps, Exec buildAreaPrevNextStmt σ₀ σ' steps ∧
      AreaPrevNextInv T σ' ∧
      (∀ id : Fin 16, id ≠ 0 → id ≠ 1 → id ≠ 2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 0 ≤ max (σ₀.highN 0) (T.m + 1) ∧
      σ'.highN 1 ≤ max (σ₀.highN 1) (T.m + 1) ∧
      σ'.highN 2 ≤ max (σ₀.highN 2) (T.m + 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → r ≠ 25 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 160 * (T.m + 1) + 40 := by
  obtain ⟨s1, t1, he1, hprev, hAN1, hH0_1, hH2_1, hAR1, hHR1, hRR1, hRN1, ht1⟩ :=
    exec_buildPrevLowerStmt T σ₀ hT hN
  have hT1 : TerrainLoaded T s1 := ⟨by rw [hRN1 0 (by decide) (by decide), hT.1],
    by rw [hAR1]; exact hT.2.1, by rw [hAR1]; exact hT.2.2⟩
  have hN1 : s1.regN 2 = T.m + 1 := by rw [hRN1 2 (by decide) (by decide), hN]
  obtain ⟨s2, t2, he2, hnext, hAN2, hH1_2, hH2_2, hAR2, hHR2, hRR2, hRN2, ht2⟩ :=
    exec_buildNextLowerStmt T s1 hT1 hN1
  refine ⟨s2, t1 + t2, .seq he1 he2,
    ⟨fun i ↦ by rw [(hAN2 0 (by decide) (by decide)).1]; exact hprev i, hnext⟩,
    fun id h0 h1 h2 ↦ by
      rw [(hAN2 id h1 h2).1, (hAN2 id h1 h2).2]; exact hAN1 id h0 h2,
    by rw [(hAN2 0 (by decide) (by decide)).2]; exact hH0_1,
    by rw [(hAN1 1 (by decide) (by decide)).2] at hH1_2; exact hH1_2,
    hH2_2.trans (max_le hH2_1 (le_max_right _ _)),
    hAR2.trans hAR1, hHR2.trans hHR1, hRR2.trans hRR1,
    fun r h23 h24 h25 ↦ by rw [hRN2 r h23 h24 h25, hRN1 r h23 h24],
    by omega⟩

/-! ## Section 2: `O(1)` Canonical Vertex-Slab Box Computation (`computeAreaBoxStmt`) -/

/-- Compute `(X0, W_B, Y1) = areaCanonBox T i` (`i = regN 7`) and grid steps `(W_B / M, Y1 / M)`
(`M = regN 4`) into `regR 1..5` in `O(1)` steps and `0` array writes.
Touches ONLY `regR 1..5, 15..27` and `regN 23, 24`. -/
@[expose] def computeAreaBoxStmt : Stmt false :=
  seqList [
    .setN 23 (.load 0 (.reg 7)),
    .ite (.neq (.reg 23) (.const 0))
      (seqList [.setR 15 (.const 0), .setR 16 (.load 0 (.const 0)), .setR 17 (.const 0)])
      (seqList [
        .setN 23 (.sub (.reg 23) (.const 1)),
        .setR 15 (.load 1 (.reg 23)),
        .setR 17 (.div (.sub (.load 0 (.add (.reg 23) (.const 1))) (.load 0 (.reg 23)))
                       (.sub (.load 1 (.add (.reg 23) (.const 1))) (.load 1 (.reg 23)))),
        .setR 16 (.sub (.load 0 (.reg 23)) (.mul (.reg 15) (.reg 17)))
      ]),
    .setN 24 (.load 1 (.reg 7)),
    .ite (.neq (.reg 24) (.const 0))
      (seqList [.setR 18 (.const 0), .setR 19 (.load 0 (.reg 0)), .setR 20 (.const 0)])
      (seqList [
        .setN 24 (.sub (.reg 24) (.const 1)),
        .setR 18 (.load 1 (.reg 24)),
        .setR 20 (.div (.sub (.load 0 (.reg 24)) (.load 0 (.sub (.reg 24) (.const 1))))
                       (.sub (.load 1 (.sub (.reg 24) (.const 1))) (.load 1 (.reg 24)))),
        .setR 19 (.add (.load 0 (.reg 24)) (.mul (.reg 18) (.reg 20)))
      ]),
    .ite (.rle (.reg 15) (.reg 18)) (.setR 21 (.reg 18)) (.setR 21 (.reg 15)),
    .setR 22 (.add (.reg 17) (.reg 20)),
    .setR 23 (.sub (.reg 19) (.reg 16)),
    .ite (.rle (.reg 22) (.const 0))
      (.setR 24 (.load 1 (.reg 7)))
      (seqList [
        .setR 24 (.div (.reg 23) (.mul (.const 2) (.reg 22))),
        Stmt.ifThen (.rlt (.load 1 (.reg 7)) (.reg 24)) (.setR 24 (.load 1 (.reg 7))),
        Stmt.ifThen (.rlt (.reg 24) (.reg 21)) (.setR 24 (.reg 21))
      ]),
    .setR 25 (.add (.reg 16) (.mul (.reg 24) (.reg 17))),
    .setR 26 (.sub (.reg 19) (.mul (.reg 24) (.reg 20))),
    .setR 27 (.sub (.reg 26) (.reg 25)),
    .setR 1 (.sub (.reg 25) (.mul (.const 3) (.reg 27))),
    .setR 2 (.mul (.const 7) (.reg 27)),
    .setR 3 (.mul (.const 4) (.reg 24)),
    .setR 4 (.div (.reg 2) (.ofNat (.reg 4))),
    .setR 5 (.div (.reg 3) (.ofNat (.reg 4)))
  ]

/-- Exact Hoare rule for `computeAreaBoxStmt`. -/
theorem exec_computeAreaBoxStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hPN : AreaPrevNextInv T σ₀)
    {i : Fin (T.m + 1)} (hi : σ₀.regN 7 = i.val) :
    let (X0, W_B, Y1) := areaCanonBox T i
    let M := σ₀.regN 4
    ∃ σ' steps, Exec computeAreaBoxStmt σ₀ σ' steps ∧
      σ'.regR 1 = X0 ∧ σ'.regR 2 = W_B ∧ σ'.regR 3 = Y1 ∧
      σ'.regR 4 = W_B / (M : ℝ) ∧ σ'.regR 5 = Y1 / (M : ℝ) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r = 0 ∨ (6 ≤ r.val ∧ r.val ≤ 14) ∨ 28 ≤ r.val → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 200 := by
  dsimp only
  set M := σ₀.regN 4
  -- Phase L: left wall `(yBotL, xL0, sL)` into `regR 15, 16, 17`.
  let codeL := match prevLowerIdx T i with | none => 0 | some j => j.val + 1
  let s1 := σ₀.writeRegN 23 codeL
  have he1 : Exec (b := false) (.setN 23 (.load 0 (.reg 7))) σ₀ s1 3 := by
    have h := Exec.setN (b := false) 23 (.load 0 (.reg 7)) σ₀
    have hv : evalN (.load 0 (.reg 7)) σ₀ = codeL := by simp [evalN, hi, hPN.1 i, codeL]
    rwa [hv] at h
  have hLeft : ∃ s2 tL, Exec (b := false)
      (.ite (.neq (.reg 23) (.const 0))
        (seqList [.setR 15 (.const 0), .setR 16 (.load 0 (.const 0)), .setR 17 (.const 0)])
        (seqList [
          .setN 23 (.sub (.reg 23) (.const 1)),
          .setR 15 (.load 1 (.reg 23)),
          .setR 17 (.div (.sub (.load 0 (.add (.reg 23) (.const 1))) (.load 0 (.reg 23)))
                         (.sub (.load 1 (.add (.reg 23) (.const 1))) (.load 1 (.reg 23)))),
          .setR 16 (.sub (.load 0 (.reg 23)) (.mul (.reg 15) (.reg 17)))
        ])) s1 s2 tL ∧
      tL ≤ 35 ∧
      s2.regR 15 = slabYBotL T i ∧ s2.regR 16 = slabLeftExt T i 0 ∧ s2.regR 17 = slabSlopeL T i ∧
      s2.arrR = σ₀.arrR ∧ s2.arrN = σ₀.arrN ∧ s2.highR = σ₀.highR ∧ s2.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → r ≠ 17 → s2.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → s2.regN r = σ₀.regN r) := by
    cases hpl : prevLowerIdx T i with
    | none =>
      have hc0 : codeL = 0 := by simp [codeL, hpl]
      have hct : evalB (.neq (.reg 23) (.const 0)) s1 = true := by simp [evalN, s1, hc0]
      let sa := s1.writeRegR 15 0
      let sb := sa.writeRegR 16 T.leftX
      let sc := sb.writeRegR 17 0
      have heb : Exec (b := false) (.setR 16 (.load 0 (.const 0))) sa sb 3 := by
        have h := Exec.setR (b := false) 16 (.load 0 (.const 0)) sa
        have hv : evalR (.load 0 (.const 0)) sa = T.leftX := by
          simp only [evalR, evalN, sa, s1, RealRAMState.writeRegR_arrR, RealRAMState.writeRegN_arrR]
          exact hT.2.1 ⟨0, Nat.succ_pos _⟩
        rwa [hv] at h
      refine ⟨sc, _, .iteTrue hct (.seq (.setR _ _ _) (.seq heb (.setR _ _ _))),
        by have h1 : costB (.neq (.reg 23) (.const 0)) = 3 := rfl
           have h2 : costR (.const 0) = 1 := rfl
           rw [h1, h2]; omega,
        by simp [sc, sb, sa, (slabLeft_of_prev_none hpl).1],
        by simp [sc, sb, (slabLeft_of_prev_none hpl).2.1],
        by simp [sc, (slabLeft_of_prev_none hpl).2.2], rfl, rfl, rfl, rfl,
        fun r h15 h16 h17 ↦ by simp [sc, sb, sa, s1, h15, h16, h17],
        fun r h23 ↦ by simp [sc, sb, sa, s1, h23]⟩
    | some jL =>
      have hc1 : codeL = jL.val + 1 := by simp [codeL, hpl]
      have hcf : evalB (.neq (.reg 23) (.const 0)) s1 = false := by simp [evalN, s1, hc1]
      obtain ⟨hjL_lt, hjL_y, hge⟩ := prevLowerIdx_spec hpl
      have h1 : jL.val + 1 < T.m + 1 := by have := i.isLt; omega
      let j1 : Fin (T.m + 1) := ⟨jL.val + 1, h1⟩
      have hy_diff : T.ys jL < T.ys j1 :=
        lt_of_lt_of_le hjL_y (hge j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega))
      let sL_val := (T.xs j1 - T.xs jL) / (T.ys j1 - T.ys jL)
      let xL0_val := T.xs jL - T.ys jL * sL_val
      let sa := s1.writeRegN 23 jL.val
      let sb := sa.writeRegR 15 (T.ys jL)
      let sc := sb.writeRegR 17 sL_val
      let sd := sc.writeRegR 16 xL0_val
      have hea : Exec (b := false) (.setN 23 (.sub (.reg 23) (.const 1))) s1 sa 4 := by
        have h := Exec.setN (b := false) 23 (.sub (.reg 23) (.const 1)) s1
        have hv : evalN (.sub (.reg 23) (.const 1)) s1 = jL.val := by simp [evalN, s1, hc1]
        rwa [hv] at h
      have heb : Exec (b := false) (.setR 15 (.load 1 (.reg 23))) sa sb 3 := by
        have h := Exec.setR (b := false) 15 (.load 1 (.reg 23)) sa
        have hv : evalR (.load 1 (.reg 23)) sa = T.ys jL := by
          simp only [evalR, evalN, sa, s1, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_self]
          exact hT.2.2 jL
        rwa [hv] at h
      let sExpr : RExpr := .div (.sub (.load 0 (.add (.reg 23) (.const 1))) (.load 0 (.reg 23)))
                                (.sub (.load 1 (.add (.reg 23) (.const 1))) (.load 1 (.reg 23)))
      have hcs : costR sExpr ≤ 15 := by decide
      have hec : Exec (b := false) (.setR 17 sExpr) sb sc (1 + costR sExpr) := by
        have h := Exec.setR (b := false) 17 sExpr sb
        have hv : evalR sExpr sb = sL_val := by
          simp only [sExpr, evalR, evalN, sb, sa, s1, RealRAMState.writeRegR_arrR,
            RealRAMState.writeRegR_regN, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_self, sL_val]
          rw [hT.2.1 j1, hT.2.1 jL, hT.2.2 j1, hT.2.2 jL]
        rwa [hv] at h
      let xExpr : RExpr := .sub (.load 0 (.reg 23)) (.mul (.reg 15) (.reg 17))
      have hcx : costR xExpr ≤ 7 := by decide
      have hed : Exec (b := false) (.setR 16 xExpr) sc sd (1 + costR xExpr) := by
        have h := Exec.setR (b := false) 16 xExpr sc
        have hv : evalR xExpr sc = xL0_val := by
          simp only [xExpr, evalR, evalN, sc, sb, sa, s1, RealRAMState.writeRegR_arrR,
            RealRAMState.writeRegR_regN, RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 17),
            RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self, xL0_val]
          rw [hT.2.1 jL]
        rwa [hv] at h
      have hxL0_eq : xL0_val = slabLeftExt T i 0 := by
        rw [(slabLeft_of_prev_some hpl h1).2.1]
        dsimp only [xL0_val, sL_val, j1]
        field_simp [(sub_pos.mpr hy_diff).ne']; ring
      have hsL_eq : sL_val = slabSlopeL T i := (slabLeft_of_prev_some hpl h1).2.2.symm
      refine ⟨sd, _, .iteFalse hcf (.seq hea (.seq heb (.seq hec hed))),
        by have h1 : costB (.neq (.reg 23) (.const 0)) = 3 := rfl
           rw [h1]; omega,
        by simp [sd, sc, sb, (slabLeft_of_prev_some hpl h1).1],
        by simp [sd, hxL0_eq],
        by simp [sd, sc, hsL_eq], rfl, rfl, rfl, rfl,
        fun r h15 h16 h17 ↦ by simp [sd, sc, sb, sa, s1, h15, h16, h17],
        fun r h23 ↦ by simp [sd, sc, sb, sa, s1, h23]⟩
  obtain ⟨s2, tL, heL, htL, h15_2, h16_2, h17_2, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2⟩ := hLeft
  -- Phase R: right wall `(yBotR, xR0, sR)` into `regR 18, 19, 20`.
  let codeR := match nextLowerIdx T i with | none => 0 | some j => j.val + 1
  let s3 := s2.writeRegN 24 codeR
  have he3 : Exec (b := false) (.setN 24 (.load 1 (.reg 7))) s2 s3 3 := by
    have h := Exec.setN (b := false) 24 (.load 1 (.reg 7)) s2
    have hv : evalN (.load 1 (.reg 7)) s2 = codeR := by
      simp [evalN, hAN2, hRN2 7 (by decide), hi, hPN.2 i, codeR]
    rwa [hv] at h
  have hRight : ∃ s4 tR, Exec (b := false)
      (.ite (.neq (.reg 24) (.const 0))
        (seqList [.setR 18 (.const 0), .setR 19 (.load 0 (.reg 0)), .setR 20 (.const 0)])
        (seqList [
          .setN 24 (.sub (.reg 24) (.const 1)),
          .setR 18 (.load 1 (.reg 24)),
          .setR 20 (.div (.sub (.load 0 (.reg 24)) (.load 0 (.sub (.reg 24) (.const 1))))
                         (.sub (.load 1 (.sub (.reg 24) (.const 1))) (.load 1 (.reg 24)))),
          .setR 19 (.add (.load 0 (.reg 24)) (.mul (.reg 18) (.reg 20)))
        ])) s3 s4 tR ∧
      tR ≤ 35 ∧
      s4.regR 18 = slabYBotR T i ∧ s4.regR 19 = slabRightExt T i 0 ∧ s4.regR 20 = slabSlopeR T i ∧
      s4.arrR = σ₀.arrR ∧ s4.arrN = σ₀.arrN ∧ s4.highR = σ₀.highR ∧ s4.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 18 → r ≠ 19 → r ≠ 20 → s4.regR r = s2.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → s4.regN r = σ₀.regN r) := by
    cases hpr : nextLowerIdx T i with
    | none =>
      have hc0 : codeR = 0 := by simp [codeR, hpr]
      have hct : evalB (.neq (.reg 24) (.const 0)) s3 = true := by simp [evalN, s3, hc0]
      let sa := s3.writeRegR 18 0
      let sb := sa.writeRegR 19 T.rightX
      let sc := sb.writeRegR 20 0
      have heb : Exec (b := false) (.setR 19 (.load 0 (.reg 0))) sa sb 3 := by
        have h := Exec.setR (b := false) 19 (.load 0 (.reg 0)) sa
        have hv : evalR (.load 0 (.reg 0)) sa = T.rightX := by
          simp only [evalR, evalN, sa, s3, RealRAMState.writeRegR_arrR, RealRAMState.writeRegR_regN,
            RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_ne _ (by decide : (0 : Fin 32) ≠ 24),
            hRN2 0 (by decide), hT.1, hAR2]
          exact hT.2.1 ⟨T.m, Nat.lt_succ_self _⟩
        rwa [hv] at h
      refine ⟨sc, _, .iteTrue hct (.seq (.setR _ _ _) (.seq heb (.setR _ _ _))),
        by have h1 : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
           have h2 : costR (.const 0) = 1 := rfl
           rw [h1, h2]; omega,
        by simp [sc, sb, sa, (slabRight_of_next_none hpr).1],
        by simp [sc, sb, (slabRight_of_next_none hpr).2.1],
        by simp [sc, (slabRight_of_next_none hpr).2.2], hAR2, hAN2, hHR2, hHN2,
        fun r h18 h19 h20 ↦ by simp [sc, sb, sa, s3, h18, h19, h20],
        fun r h23 h24 ↦ by simp [sc, sb, sa, s3, h24, hRN2 r h23]⟩
    | some jR =>
      have hc1 : codeR = jR.val + 1 := by simp [codeR, hpr]
      have hcf : evalB (.neq (.reg 24) (.const 0)) s3 = false := by simp [evalN, s3, hc1]
      obtain ⟨hjR_gt, hjR_y, hge⟩ := nextLowerIdx_spec hpr
      have h1 : 0 < jR.val := by omega
      let j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
      have hy_diff : T.ys jR < T.ys j0 :=
        lt_of_lt_of_le hjR_y (hge j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega))
      let sR_val := (T.xs jR - T.xs j0) / (T.ys j0 - T.ys jR)
      let xR0_val := T.xs jR + T.ys jR * sR_val
      let sa := s3.writeRegN 24 jR.val
      let sb := sa.writeRegR 18 (T.ys jR)
      let sc := sb.writeRegR 20 sR_val
      let sd := sc.writeRegR 19 xR0_val
      have hea : Exec (b := false) (.setN 24 (.sub (.reg 24) (.const 1))) s3 sa 4 := by
        have h := Exec.setN (b := false) 24 (.sub (.reg 24) (.const 1)) s3
        have hv : evalN (.sub (.reg 24) (.const 1)) s3 = jR.val := by simp [evalN, s3, hc1]
        rwa [hv] at h
      have heb : Exec (b := false) (.setR 18 (.load 1 (.reg 24))) sa sb 3 := by
        have h := Exec.setR (b := false) 18 (.load 1 (.reg 24)) sa
        have hv : evalR (.load 1 (.reg 24)) sa = T.ys jR := by
          simp only [evalR, evalN, sa, s3, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_self, hAR2]
          exact hT.2.2 jR
        rwa [hv] at h
      let sExpr : RExpr := .div (.sub (.load 0 (.reg 24)) (.load 0 (.sub (.reg 24) (.const 1))))
                                (.sub (.load 1 (.sub (.reg 24) (.const 1))) (.load 1 (.reg 24)))
      have hcs : costR sExpr ≤ 15 := by decide
      have hec : Exec (b := false) (.setR 20 sExpr) sb sc (1 + costR sExpr) := by
        have h := Exec.setR (b := false) 20 sExpr sb
        have hv : evalR sExpr sb = sR_val := by
          simp only [sExpr, evalR, evalN, sb, sa, s3, RealRAMState.writeRegR_arrR,
            RealRAMState.writeRegR_regN, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_self, hAR2, sR_val]
          rw [hT.2.1 jR, hT.2.1 j0, hT.2.2 j0, hT.2.2 jR]
        rwa [hv] at h
      let xExpr : RExpr := .add (.load 0 (.reg 24)) (.mul (.reg 18) (.reg 20))
      have hcx : costR xExpr ≤ 7 := by decide
      have hed : Exec (b := false) (.setR 19 xExpr) sc sd (1 + costR xExpr) := by
        have h := Exec.setR (b := false) 19 xExpr sc
        have hv : evalR xExpr sc = xR0_val := by
          simp only [xExpr, evalR, evalN, sc, sb, sa, s3, RealRAMState.writeRegR_arrR,
            RealRAMState.writeRegR_regN, RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regR_ne _ (by decide : (18 : Fin 32) ≠ 20),
            RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self, hAR2, xR0_val]
          rw [hT.2.1 jR]
        rwa [hv] at h
      have hxR0_eq : xR0_val = slabRightExt T i 0 := by
        rw [(slabRight_of_next_some hpr h1).2.1]
        dsimp only [xR0_val, sR_val, j0]
        field_simp [(sub_pos.mpr hy_diff).ne']; ring
      have hsR_eq : sR_val = slabSlopeR T i := (slabRight_of_next_some hpr h1).2.2.symm
      refine ⟨sd, _, .iteFalse hcf (.seq hea (.seq heb (.seq hec hed))),
        by have h1 : costB (.neq (.reg 24) (.const 0)) = 3 := rfl
           rw [h1]; omega,
        by simp [sd, sc, sb, (slabRight_of_next_some hpr h1).1],
        by simp [sd, hxR0_eq],
        by simp [sd, sc, hsR_eq], hAR2, hAN2, hHR2, hHN2,
        fun r h18 h19 h20 ↦ by simp [sd, sc, sb, sa, s3, h18, h19, h20],
        fun r h23 h24 ↦ by simp [sd, sc, sb, sa, s3, h24, hRN2 r h23]⟩
  obtain ⟨s4, tR, heR, htR, h18_4, h19_4, h20_4, hAR4, hAN4, hHR4, hHN4, hRR4, hRN4⟩ := hRight
  have h15_4 : s4.regR 15 = slabYBotL T i := by
    rw [hRR4 15 (by decide) (by decide) (by decide), h15_2]
  have h16_4 : s4.regR 16 = slabLeftExt T i 0 := by
    rw [hRR4 16 (by decide) (by decide) (by decide), h16_2]
  have h17_4 : s4.regR 17 = slabSlopeL T i := by
    rw [hRR4 17 (by decide) (by decide) (by decide), h17_2]
  -- `regR 21 := max yBotL yBotR = slabYLo T i`
  let s5 := s4.writeRegR 21 (slabYLo T i)
  have he5 : Exec (b := false)
      (.ite (.rle (.reg 15) (.reg 18)) (.setR 21 (.reg 18)) (.setR 21 (.reg 15))) s4 s5 6 := by
    by_cases hle : slabYBotL T i ≤ slabYBotR T i
    · have hct : evalB (.rle (.reg 15) (.reg 18)) s4 = true := by
        simp [evalR, h15_4, h18_4, hle]
      have hm : slabYLo T i = slabYBotR T i := max_eq_right hle
      have h := Exec.setR (b := false) 21 (.reg 18) s4
      have hv : evalR (.reg 18) s4 = slabYLo T i := by simp [evalR, h18_4, hm]
      rw [hv] at h; exact .iteTrue hct h
    · have hcf : evalB (.rle (.reg 15) (.reg 18)) s4 = false := by
        simp [evalR, h15_4, h18_4, hle]
      have hm : slabYLo T i = slabYBotL T i := max_eq_left (le_of_not_ge hle)
      have h := Exec.setR (b := false) 21 (.reg 15) s4
      have hv : evalR (.reg 15) s4 = slabYLo T i := by simp [evalR, h15_4, hm]
      rw [hv] at h; exact .iteFalse hcf h
  -- `regR 22 := beta`, `regR 23 := alpha`
  let s6 := s5.writeRegR 22 (slabBeta T i)
  let s7 := s6.writeRegR 23 (slabAlpha T i)
  have he6 : Exec (b := false) (.setR 22 (.add (.reg 17) (.reg 20))) s5 s6 4 := by
    have h := Exec.setR (b := false) 22 (.add (.reg 17) (.reg 20)) s5
    have hv : evalR (.add (.reg 17) (.reg 20)) s5 = slabBeta T i := by
      simp [evalR, s5, h17_4, h20_4, slabBeta_eq_add]
    rwa [hv] at h
  have he7 : Exec (b := false) (.setR 23 (.sub (.reg 19) (.reg 16))) s6 s7 4 := by
    have h := Exec.setR (b := false) 23 (.sub (.reg 19) (.reg 16)) s6
    have hv : evalR (.sub (.reg 19) (.reg 16)) s6 = slabAlpha T i := by
      simp [evalR, s6, s5, h19_4, h16_4, slabAlpha_eq_width_zero, slabWidth_eq_sub]
    rwa [hv] at h
  -- `regR 24 := slabYStar T i`
  let s8 := s7.writeRegR 24 (slabYStar T i)
  have hYStar : ∃ tY, Exec (b := false)
      (.ite (.rle (.reg 22) (.const 0))
        (.setR 24 (.load 1 (.reg 7)))
        (seqList [
          .setR 24 (.div (.reg 23) (.mul (.const 2) (.reg 22))),
          Stmt.ifThen (.rlt (.load 1 (.reg 7)) (.reg 24)) (.setR 24 (.load 1 (.reg 7))),
          Stmt.ifThen (.rlt (.reg 24) (.reg 21)) (.setR 24 (.reg 21))
        ])) s7 s8 tY ∧ tY ≤ 35 := by
    have hbeta_nn := slabBeta_nonneg T i
    have hload_y : ∀ s : RealRAMState, s.arrR = σ₀.arrR → s.regN 7 = i.val →
        evalR (.load 1 (.reg 7)) s = T.ys i := fun s ha hr ↦ by
      simp only [evalR, evalN, ha, hr]; exact hT.2.2 i
    by_cases hb0 : slabBeta T i = 0
    · have hct : evalB (.rle (.reg 22) (.const 0)) s7 = true := by simp [evalR, s7, s6, hb0]
      have hyS : slabYStar T i = T.ys i := slabYStar_of_beta_zero hb0
      have h := Exec.setR (b := false) 24 (.load 1 (.reg 7)) s7
      have hv : evalR (.load 1 (.reg 7)) s7 = slabYStar T i := by
        rw [hyS]
        exact hload_y s7 hAR4 (by change s4.regN 7 = i.val; rw [hRN4 7 (by decide) (by decide), hi])
      rw [hv] at h
      exact ⟨_, .iteTrue hct h, by
        have h1 : costB (.rle (.reg 22) (.const 0)) = 3 := rfl
        have h2 : costR (.load 1 (.reg 7)) = 2 := rfl
        rw [h1, h2]; omega⟩
    · have hb_pos : 0 < slabBeta T i := lt_of_le_of_ne hbeta_nn (Ne.symm hb0)
      have hcf : evalB (.rle (.reg 22) (.const 0)) s7 = false := by
        simp [evalR, s7, s6, not_le.mpr hb_pos]
      set q := slabAlpha T i / (2 * slabBeta T i)
      let sa := s7.writeRegR 24 q
      let sb := s7.writeRegR 24 (min (T.ys i) q)
      have hea : Exec (b := false) (.setR 24 (.div (.reg 23) (.mul (.const 2) (.reg 22))))
          s7 sa 6 := by
        have h := Exec.setR (b := false) 24 (.div (.reg 23) (.mul (.const 2) (.reg 22))) s7
        have hv : evalR (.div (.reg 23) (.mul (.const 2) (.reg 22))) s7 = q := by
          simp [evalR, s7, s6, q]
        rwa [hv] at h
      have heb : ∃ t1, Exec (b := false)
          (Stmt.ifThen (.rlt (.load 1 (.reg 7)) (.reg 24)) (.setR 24 (.load 1 (.reg 7))))
          sa sb t1 ∧ t1 ≤ 10 := by
        have hly : evalR (.load 1 (.reg 7)) sa = T.ys i :=
          hload_y sa hAR4 (by change s4.regN 7 = i.val; rw [hRN4 7 (by decide) (by decide), hi])
        by_cases hlt : T.ys i < q
        · have ht : evalB (.rlt (.load 1 (.reg 7)) (.reg 24)) sa = true := by
            simp only [evalB_rlt]; rw [hly]
            simp only [evalR, sa, RealRAMState.writeRegR_regR_self]
            exact decide_eq_true hlt
          have h := Exec.setR (b := false) 24 (.load 1 (.reg 7)) sa
          have hst : sa.writeRegR 24 (evalR (.load 1 (.reg 7)) sa) = sb := by
            dsimp only [sa, sb]
            rw [hly, min_eq_left hlt.le, RealRAMState.writeRegR_writeRegR_same]
          rw [hst] at h
          exact ⟨_, .iteTrue ht h, by
            have h1 : costB (.rlt (.load 1 (.reg 7)) (.reg 24)) = 4 := rfl
            have h2 : costR (.load 1 (.reg 7)) = 2 := rfl
            rw [h1, h2]; omega⟩
        · have hf : evalB (.rlt (.load 1 (.reg 7)) (.reg 24)) sa = false := by
            simp only [evalB_rlt]; rw [hly]
            simp only [evalR, sa, RealRAMState.writeRegR_regR_self]
            exact decide_eq_false hlt
          have hst : sa = sb := by dsimp only [sa, sb]; rw [min_eq_right (le_of_not_gt hlt)]
          rw [hst] at hf ⊢
          exact ⟨_, .iteFalse hf (.skip _), by
            have h1 : costB (.rlt (.load 1 (.reg 7)) (.reg 24)) = 4 := rfl
            rw [h1]; omega⟩
      obtain ⟨t1, he_b, ht1⟩ := heb
      have hec : ∃ t2, Exec (b := false)
          (Stmt.ifThen (.rlt (.reg 24) (.reg 21)) (.setR 24 (.reg 21))) sb s8 t2 ∧ t2 ≤ 10 := by
        have hyS : slabYStar T i = max (slabYLo T i) (min (T.ys i) q) :=
          slabYStar_of_beta_ne_zero hb0
        by_cases hlt : min (T.ys i) q < slabYLo T i
        · have ht : evalB (.rlt (.reg 24) (.reg 21)) sb = true := by
            simp [evalR, sb, s7, s6, s5, hlt]
          have h := Exec.setR (b := false) 24 (.reg 21) sb
          have hst : sb.writeRegR 24 (evalR (.reg 21) sb) = s8 := by
            have hv : evalR (.reg 21) sb = slabYStar T i := by
              rw [hyS, max_eq_left hlt.le]; simp [evalR, sb, s7, s6, s5]
            rw [hv]; dsimp only [sb, s8]; rw [RealRAMState.writeRegR_writeRegR_same]
          rw [hst] at h
          exact ⟨_, .iteTrue ht h, by
            have h1 : costB (.rlt (.reg 24) (.reg 21)) = 3 := rfl
            have h2 : costR (.reg 21) = 1 := rfl
            rw [h1, h2]; omega⟩
        · have hf : evalB (.rlt (.reg 24) (.reg 21)) sb = false := by
            simp [evalR, sb, s7, s6, s5, hlt]
          have hst : sb = s8 := by
            dsimp only [sb, s8]; rw [hyS, max_eq_right (le_of_not_gt hlt)]
          rw [hst] at hf ⊢
          exact ⟨_, .iteFalse hf (.skip _), by
            have h1 : costB (.rlt (.reg 24) (.reg 21)) = 3 := rfl
            rw [h1]; omega⟩
      obtain ⟨t2, he_c, ht2⟩ := hec
      exact ⟨_, .iteFalse hcf (.seq hea (.seq he_b he_c)), by
        have h1 : costB (.rle (.reg 22) (.const 0)) = 3 := rfl
        rw [h1]; omega⟩
  obtain ⟨tY, heY, htY⟩ := hYStar
  -- Final 8 straight-line register writes (`regR 25, 26, 27, 1, 2, 3, 4, 5`):
  set yS := slabYStar T i
  set xLS := slabLeftExt T i yS
  set xRS := slabRightExt T i yS
  set wS := slabWidth T i yS
  have hxLS_eq : slabLeftExt T i 0 + yS * slabSlopeL T i = xLS := by
    have h := slabLeftExt_affine T i 0 yS; linarith
  have hxRS_eq : slabRightExt T i 0 - yS * slabSlopeR T i = xRS := by
    have h := slabRightExt_affine T i 0 yS; linarith
  let s9 := s8.writeRegR 25 xLS
  let s10 := s9.writeRegR 26 xRS
  let s11 := s10.writeRegR 27 wS
  let s12 := s11.writeRegR 1 (xLS - 3 * wS)
  let s13 := s12.writeRegR 2 (7 * wS)
  let s14 := s13.writeRegR 3 (4 * yS)
  let s15 := s14.writeRegR 4 ((7 * wS) / (M : ℝ))
  let s16 := s15.writeRegR 5 ((4 * yS) / (M : ℝ))
  have he9 : Exec (b := false) (.setR 25 (.add (.reg 16) (.mul (.reg 24) (.reg 17)))) s8 s9 6 := by
    have h := Exec.setR (b := false) 25 (.add (.reg 16) (.mul (.reg 24) (.reg 17))) s8
    have hv : evalR (.add (.reg 16) (.mul (.reg 24) (.reg 17))) s8 = xLS := by
      simp [evalR, s8, s7, s6, s5, h16_4, h17_4, yS, hxLS_eq]
    rwa [hv] at h
  have he10 : Exec (b := false) (.setR 26 (.sub (.reg 19) (.mul (.reg 24) (.reg 20))))
      s9 s10 6 := by
    have h := Exec.setR (b := false) 26 (.sub (.reg 19) (.mul (.reg 24) (.reg 20))) s9
    have hv : evalR (.sub (.reg 19) (.mul (.reg 24) (.reg 20))) s9 = xRS := by
      simp [evalR, s9, s8, s7, s6, s5, h19_4, h20_4, yS, hxRS_eq]
    rwa [hv] at h
  have he11 : Exec (b := false) (.setR 27 (.sub (.reg 26) (.reg 25))) s10 s11 4 := by
    have h := Exec.setR (b := false) 27 (.sub (.reg 26) (.reg 25)) s10
    have hv : evalR (.sub (.reg 26) (.reg 25)) s10 = wS := by
      simp [evalR, s10, s9, wS, slabWidth_eq_sub, xLS, xRS]
    rwa [hv] at h
  have he12 : Exec (b := false) (.setR 1 (.sub (.reg 25) (.mul (.const 3) (.reg 27))))
      s11 s12 6 := by
    have h := Exec.setR (b := false) 1 (.sub (.reg 25) (.mul (.const 3) (.reg 27))) s11
    have hv : evalR (.sub (.reg 25) (.mul (.const 3) (.reg 27))) s11 = xLS - 3 * wS := by
      simp [evalR, s11, s10, s9]
    rwa [hv] at h
  have he13 : Exec (b := false) (.setR 2 (.mul (.const 7) (.reg 27))) s12 s13 4 := by
    have h := Exec.setR (b := false) 2 (.mul (.const 7) (.reg 27)) s12
    have hv : evalR (.mul (.const 7) (.reg 27)) s12 = 7 * wS := by simp [evalR, s12, s11]
    rwa [hv] at h
  have he14 : Exec (b := false) (.setR 3 (.mul (.const 4) (.reg 24))) s13 s14 4 := by
    have h := Exec.setR (b := false) 3 (.mul (.const 4) (.reg 24)) s13
    have hv : evalR (.mul (.const 4) (.reg 24)) s13 = 4 * yS := by
      simp [evalR, s13, s12, s11, s10, s9, s8, yS]
    rwa [hv] at h
  have he15 : Exec (b := false) (.setR 4 (.div (.reg 2) (.ofNat (.reg 4)))) s14 s15 5 := by
    have h := Exec.setR (b := false) 4 (.div (.reg 2) (.ofNat (.reg 4))) s14
    have hv : evalR (.div (.reg 2) (.ofNat (.reg 4))) s14 = (7 * wS) / (M : ℝ) := by
      simp [evalR, evalN, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
        hRN4 4 (by decide) (by decide), M]
    rwa [hv] at h
  have he16 : Exec (b := false) (.setR 5 (.div (.reg 3) (.ofNat (.reg 4)))) s15 s16 5 := by
    have h := Exec.setR (b := false) 5 (.div (.reg 3) (.ofNat (.reg 4))) s15
    have hv : evalR (.div (.reg 3) (.ofNat (.reg 4))) s15 = (4 * yS) / (M : ℝ) := by
      simp [evalR, evalN, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
        hRN4 4 (by decide) (by decide), M]
    rwa [hv] at h
  refine ⟨s16, _, by
      unfold computeAreaBoxStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he1 (.seq heL (.seq he3 (.seq heR (.seq he5 (.seq he6 (.seq he7
        (.seq heY (.seq he9 (.seq he10 (.seq he11 (.seq he12 (.seq he13 (.seq he14
          (.seq he15 he16)))))))))))))),
    by simp [s16, s15, s14, s13, s12, areaCanonBox_eq, xLS, wS, yS],
    by simp [s16, s15, s14, s13, areaCanonBox_eq, wS, yS],
    by simp [s16, s15, s14, areaCanonBox_eq, yS],
    by simp [s16, s15, areaCanonBox_eq, wS, yS],
    by simp [s16, areaCanonBox_eq, yS],
    hAR4, hAN4, hHR4, hHN4,
    fun r hr ↦ by
      have h5 : r ≠ 5 := by intro h; subst h; omega
      have h4 : r ≠ 4 := by intro h; subst h; omega
      have h3 : r ≠ 3 := by intro h; subst h; omega
      have h2 : r ≠ 2 := by intro h; subst h; omega
      have h1 : r ≠ 1 := by intro h; subst h; omega
      have h27 : r ≠ 27 := by intro h; subst h; omega
      have h26 : r ≠ 26 := by intro h; subst h; omega
      have h25 : r ≠ 25 := by intro h; subst h; omega
      have h24 : r ≠ 24 := by intro h; subst h; omega
      have h23 : r ≠ 23 := by intro h; subst h; omega
      have h22 : r ≠ 22 := by intro h; subst h; omega
      have h21 : r ≠ 21 := by intro h; subst h; omega
      have h20 : r ≠ 20 := by intro h; subst h; omega
      have h19 : r ≠ 19 := by intro h; subst h; omega
      have h18 : r ≠ 18 := by intro h; subst h; omega
      have h17 : r ≠ 17 := by intro h; subst h; omega
      have h16 : r ≠ 16 := by intro h; subst h; omega
      have h15 : r ≠ 15 := by intro h; subst h; omega
      simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
        RealRAMState.writeRegR_regR_ne _ h5, RealRAMState.writeRegR_regR_ne _ h4,
        RealRAMState.writeRegR_regR_ne _ h3, RealRAMState.writeRegR_regR_ne _ h2,
        RealRAMState.writeRegR_regR_ne _ h1, RealRAMState.writeRegR_regR_ne _ h27,
        RealRAMState.writeRegR_regR_ne _ h26, RealRAMState.writeRegR_regR_ne _ h25,
        RealRAMState.writeRegR_regR_ne _ h24, RealRAMState.writeRegR_regR_ne _ h23,
        RealRAMState.writeRegR_regR_ne _ h22, RealRAMState.writeRegR_regR_ne _ h21]
      rw [hRR4 r h18 h19 h20, hRR2 r h15 h16 h17],
    fun r h23 h24 ↦ hRN4 r h23 h24, by omega⟩


end Papers.arxiv_2206_02396
