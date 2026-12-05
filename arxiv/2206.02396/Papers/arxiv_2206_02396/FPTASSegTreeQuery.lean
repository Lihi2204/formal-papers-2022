module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASSegTreeBuild

import Mathlib.Data.Nat.Log

/-!
# Segment-Tree Binary Search, Point-in-Terrain, and Block-Hull Queries

This module implements and verifies the `O(log n)` Real-RAM (`Stmt false`) binary search on
terrain knot abscissas (`binSearchXStmt`), point-in-terrain membership test (`pointInTerrainStmt`),
and unimodal block lower-hull visibility query (`queryBlockStmt`).

## Main definitions

* `Papers.arxiv_2206_02396.binSearchXStmt`,
  `Papers.arxiv_2206_02396.pointInTerrainStmt`,
  `Papers.arxiv_2206_02396.queryBlockStmt`.

## Main results

* `Papers.arxiv_2206_02396.exec_binSearchXStmt`,
  `Papers.arxiv_2206_02396.exec_pointInTerrainStmt`,
  `Papers.arxiv_2206_02396.exec_queryBlockStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 3: `O(log n)` Point-in-Terrain Test & `O(log² n)` Segment-Tree Visibility Query -/

/-- Pure Real-RAM (`Stmt false`) lower-bound binary search on `arrR 0[0..N-1]` (`N = regN 2`):
sets `regN outR` to the smallest `i ≤ N` with `regR xR ≤ arrR 0[i]` (when `strict = false`) or
`regR xR < arrR 0[i]` (when `strict = true`). Touches ONLY `regN outR, 27, 28, 29`. -/
@[expose] def binSearchXStmt (strict : Bool) (xR outR : Fin 32) : Stmt false :=
  let cmp : BExpr :=
    if strict then .rle (.load 0 (.reg 29)) (.reg xR)
    else .rlt (.load 0 (.reg 29)) (.reg xR)
  seqList [
    .setN 27 (.const 0),
    .setN 28 (.reg 2),
    .whileLoop (.nlt (.reg 27) (.reg 28)) (seqList [
      .setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2)),
      .ite cmp
        (.setN 27 (.add (.reg 29) (.const 1)))
        (.setN 28 (.reg 29))
    ]),
    .setN outR (.reg 27)
  ]

/-- Exact Hoare rule for `binSearchXStmt` with complete frame preservation. -/
theorem exec_binSearchXStmt (T : Terrain) (strict : Bool) (xR outR : Fin 32)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) (hN : σ₀.regN 2 = T.m + 1) :
    let x := σ₀.regR xR
    ∃ σ' steps, Exec (binSearchXStmt strict xR outR) σ₀ σ' steps ∧
      σ'.regN outR ≤ T.m + 1 ∧
      (∀ i : Fin (T.m + 1), i.val < σ'.regN outR →
        if strict then T.xs i ≤ x else T.xs i < x) ∧
      (∀ j : Fin (T.m + 1), σ'.regN outR ≤ j.val →
        if strict then x < T.xs j else x ≤ T.xs j) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ outR → r ≠ 27 → r ≠ 28 → r ≠ 29 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 20 * (Nat.clog 2 (T.m + 2) + 1) + 12 := by
  intro x
  set N := T.m + 1
  let cmp : BExpr :=
    if strict then .rle (.load 0 (.reg 29)) (.reg xR)
    else .rlt (.load 0 (.reg 29)) (.reg xR)
  have hcmp_cost : costB cmp = 4 := by cases strict <;> rfl
  let σ₁ := (σ₀.writeRegN 27 0).writeRegN 28 N
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 27 → r ≠ 28 → r ≠ 29 → σ.regN r = σ₀.regN r) ∧
    σ.regN 27 ≤ σ.regN 28 ∧ σ.regN 28 ≤ N ∧
    (∀ i : Fin N, i.val < σ.regN 27 → if strict then T.xs i ≤ x else T.xs i < x) ∧
    (∀ j : Fin N, σ.regN 28 ≤ j.val → if strict then x < T.xs j else x ≤ T.xs j)
  have hw := exec_while_potential (b := false) (c := .nlt (.reg 27) (.reg 28))
    (body := seqList [
      .setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2)),
      .ite cmp (.setN 27 (.add (.reg 29) (.const 1))) (.setN 28 (.reg 29))
    ]) Inv (fun σ ↦ σ.regN 28 - σ.regN 27)
    (fun σ ↦ 20 * Nat.clog 2 (σ.regN 28 - σ.regN 27 + 1)) (fun σ hI hg ↦ by
    rcases hI with ⟨hAR, hAN, hHR, hHN, hRR, hRN, hle, hhiN, hL, hR⟩
    have hlt : σ.regN 27 < σ.regN 28 := of_decide_eq_true hg
    set lo := σ.regN 27; set hi := σ.regN 28; set mid := (lo + hi) / 2
    have hmid_lt : mid < N := by omega
    let σm := σ.writeRegN 29 mid
    have he_m : Exec (b := false)
        (.setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2))) σ σm 6 := by
      have hv : evalN (.div (.add (.reg 27) (.reg 28)) (.const 2)) σ = mid := rfl
      dsimp only [σm]; rw [← hv]; exact .setN _ _ _
    have hlog_drop : ∀ d' : ℕ, 2 * d' ≤ hi - lo →
        Nat.clog 2 (d' + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
      intro d' hd'
      have h1 : d' + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have h2 := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 1 + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by norm_num) (by omega)
      omega
    have hval_mid : σm.arrR 0 mid = T.xs ⟨mid, hmid_lt⟩ := by
      change σ.arrR 0 mid = _; rw [hAR]; exact hT.2.1 ⟨mid, hmid_lt⟩
    cases hst : evalB cmp σm with
    | true =>
      have hcmp_t : if strict then T.xs ⟨mid, hmid_lt⟩ ≤ x else T.xs ⟨mid, hmid_lt⟩ < x := by
        have h29 : σm.regN 29 = mid := by simp [σm]
        have hrx : σm.regR xR = x := by change σ.regR xR = x; rw [hRR]
        cases strict
        · simp only [cmp, Bool.false_eq_true, ↓reduceIte, evalB_rlt, evalN, evalR] at hst
          have hst' := of_decide_eq_true hst
          rw [h29, hval_mid, hrx] at hst'
          simpa only [Bool.false_eq_true, ↓reduceIte] using hst'
        · simp only [cmp, ↓reduceIte, evalB_rle, evalN, evalR] at hst
          have hst' := of_decide_eq_true hst
          rw [h29, hval_mid, hrx] at hst'
          simpa only [↓reduceIte] using hst'
      let σ2 := σm.writeRegN 27 (mid + 1)
      have he_s : Exec (b := false) (.setN 27 (.add (.reg 29) (.const 1))) σm σ2 4 := by
        have hv : evalN (.add (.reg 29) (.const 1)) σm = mid + 1 := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      refine ⟨σ2, 6 + (1 + costB cmp + 4), .seq he_m (.iteTrue hst he_s), ?_,
        by simp [σ2, σm]; omega, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR,
          fun r h27 h28 h29 ↦ by simp [σ2, σm, h27, h29, hRN r h27 h28 h29],
          by simp [σ2, σm]; omega,
          by simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 27),
              RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 29)]
             exact hhiN, ?_, ?_⟩
        · intro i hi_lt
          simp only [σ2, RealRAMState.writeRegN_regN_self] at hi_lt
          have hmono := T.hxs.monotone
            (show i ≤ ⟨mid, hmid_lt⟩ from Fin.le_def.mpr (by dsimp; omega))
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp_t ⊢
          · exact lt_of_le_of_lt hmono hcmp_t
          · exact hmono.trans hcmp_t
        · intro j hj
          simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 27),
            RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 29)] at hj
          exact hR j hj
      · have hc : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
        have hdrop := hlog_drop (hi - (mid + 1)) (by omega)
        have h28_2 : σ2.regN 28 = hi := by simp [σ2, σm, hi]
        have h27_2 : σ2.regN 27 = mid + 1 := by simp [σ2]
        rw [h28_2, h27_2, hc, hcmp_cost]
        have hlo_eq : σ.regN 28 - σ.regN 27 = hi - lo := rfl
        rw [hlo_eq]; omega
    | false =>
      have hcmp_f : if strict then x < T.xs ⟨mid, hmid_lt⟩ else x ≤ T.xs ⟨mid, hmid_lt⟩ := by
        have h29 : σm.regN 29 = mid := by simp [σm]
        have hrx : σm.regR xR = x := by change σ.regR xR = x; rw [hRR]
        cases strict
        · simp only [cmp, Bool.false_eq_true, ↓reduceIte, evalB_rlt, evalN, evalR] at hst
          have hst' := not_lt.mp (of_decide_eq_false hst)
          rw [h29, hval_mid, hrx] at hst'
          simpa only [Bool.false_eq_true, ↓reduceIte] using hst'
        · simp only [cmp, ↓reduceIte, evalB_rle, evalN, evalR] at hst
          have hst' := not_le.mp (of_decide_eq_false hst)
          rw [h29, hval_mid, hrx] at hst'
          simpa only [↓reduceIte] using hst'
      let σ2 := σm.writeRegN 28 mid
      have he_s : Exec (b := false) (.setN 28 (.reg 29)) σm σ2 2 := by
        have hv : evalN (.reg 29) σm = mid := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      refine ⟨σ2, 6 + (1 + costB cmp + 2), .seq he_m (.iteFalse hst he_s), ?_,
        by simp [σ2, σm]; omega, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR,
          fun r h27 h28 h29 ↦ by simp [σ2, σm, h28, h29, hRN r h27 h28 h29],
          by simp [σ2, σm]; omega, by simp [σ2]; omega, ?_, ?_⟩
        · intro i hi_lt
          simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 28),
            RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 29)] at hi_lt
          exact hL i hi_lt
        · intro j hj
          simp only [σ2, RealRAMState.writeRegN_regN_self] at hj
          have hmono := T.hxs.monotone (show ⟨mid, hmid_lt⟩ ≤ j from Fin.le_def.mpr hj)
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp_f ⊢
          · exact hcmp_f.trans hmono
          · exact lt_of_lt_of_le hcmp_f hmono
      · have hc : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
        have hdrop := hlog_drop (mid - lo) (by omega)
        have h28_2 : σ2.regN 28 = mid := by simp [σ2]
        have h27_2 : σ2.regN 27 = lo := by simp [σ2, σm, lo]
        rw [h28_2, h27_2, hc, hcmp_cost]
        have hlo_eq : σ.regN 28 - σ.regN 27 = hi - lo := rfl
        rw [hlo_eq]; omega)
    σ₁ ⟨rfl, rfl, rfl, rfl, rfl, fun r h27 h28 _ ↦ by simp [σ₁, h27, h28],
      by simp [σ₁], by simp [σ₁], fun i hi ↦ by simp [σ₁] at hi,
      fun j hj ↦ by simp [σ₁] at hj; omega⟩
  obtain ⟨σ₂, t_w, he_w, hI₂, hgf, ht_w⟩ := hw
  rcases hI₂ with ⟨hAR, hAN, hHR, hHN, hRR, hRN, hle, hhiN, hL, hR⟩
  have h27_eq : σ₂.regN 27 = σ₂.regN 28 := by
    have : ¬ σ₂.regN 27 < σ₂.regN 28 := of_decide_eq_false hgf
    omega
  let σ₃ := σ₂.writeRegN outR (σ₂.regN 27)
  have he_full : Exec (binSearchXStmt strict xR outR) σ₀ σ₃ (4 + t_w + 2) := by
    unfold binSearchXStmt; simp only [seqList_cons_cons, seqList_singleton]
    have ha : Exec (b := false) (.setN 27 (.const 0)) σ₀ (σ₀.writeRegN 27 0) 2 := .setN _ _ _
    have hb : Exec (b := false) (.setN 28 (.reg 2)) (σ₀.writeRegN 27 0) σ₁ 2 := by
      have hv : evalN (.reg 2) (σ₀.writeRegN 27 0) = N := by simp [evalN, hN, N]
      dsimp only [σ₁]; rw [← hv]; exact .setN _ _ _
    have hc : Exec (b := false) (.setN outR (.reg 27)) σ₂ σ₃ 2 := .setN _ _ _
    have hSeq := Exec.seq ha (Exec.seq hb (Exec.seq he_w hc))
    rwa [show 2 + (2 + (t_w + 2)) = 4 + t_w + 2 by omega] at hSeq
  refine ⟨σ₃, 4 + t_w + 2, he_full, by simp [σ₃]; omega,
    fun i hi ↦ by simp only [σ₃, RealRAMState.writeRegN_regN_self] at hi; exact hL i hi,
    fun j hj ↦ by simp only [σ₃, RealRAMState.writeRegN_regN_self, h27_eq] at hj; exact hR j hj,
    hAR, hAN, hHR, hHN, hRR,
    fun r ho h27 h28 h29 ↦ by simp [σ₃, ho, hRN r h27 h28 h29], ?_⟩
  have hc : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
  simp only [σ₁, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 28), Nat.sub_zero] at ht_w
  have hN1 : N + 1 = T.m + 2 := by omega
  rw [hN1] at ht_w
  omega

/-- Decide `mkPt (regR 10) (regR 11) ∈ T.region` into `regN 30` (`1` if inside, `0` if outside)
in `O(log n)` steps and `0` array writes. Touches ONLY `regN 27..30`, `regR 15`. -/
@[expose] def pointInTerrainStmt : Stmt false :=
  seqList [
    .setN 30 (.const 0),
    Stmt.ifThen
      (.band (.rle (.load 0 (.const 0)) (.reg 10))
        (.band (.rle (.reg 10) (.load 0 (.reg 0))) (.rle (.const 0) (.reg 11))))
      (seqList [
        binSearchXStmt false 10 30,
        .ite (.neq (.reg 30) (.const 0))
          (.setR 15 (.load 1 (.const 0)))
          (.setR 15 (.add (.load 1 (.sub (.reg 30) (.const 1)))
            (.mul (.sub (.load 1 (.reg 30)) (.load 1 (.sub (.reg 30) (.const 1))))
              (.div (.sub (.reg 10) (.load 0 (.sub (.reg 30) (.const 1))))
                (.sub (.load 0 (.reg 30)) (.load 0 (.sub (.reg 30) (.const 1)))))))),
        .ite (.rle (.reg 11) (.reg 15)) (.setN 30 (.const 1)) (.setN 30 (.const 0))
      ])
  ]

/-- Correctness, frame preservation, and `O(log n)` step bound of `pointInTerrainStmt`. -/
theorem exec_pointInTerrainStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) (hN : σ₀.regN 2 = T.m + 1) :
    let p := mkPt (σ₀.regR 10) (σ₀.regR 11)
    ∃ σ' steps, Exec pointInTerrainStmt σ₀ σ' steps ∧
      (σ'.regN 30 = 1 ↔ p ∈ T.region) ∧
      (σ'.regN 30 = 0 ∨ σ'.regN 30 = 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 20 * (Nat.clog 2 (T.m + 2) + 1) + 90 := by
  intro p
  set x := σ₀.regR 10; set y := σ₀.regR 11
  let s1 := σ₀.writeRegN 30 0
  have he1 : Exec (b := false) (.setN 30 (.const 0)) σ₀ s1 2 := .setN _ _ _
  let guardB : BExpr := .band (.rle (.load 0 (.const 0)) (.reg 10))
    (.band (.rle (.reg 10) (.load 0 (.reg 0))) (.rle (.const 0) (.reg 11)))
  have hgc : costB guardB ≤ 20 := by decide
  have hx0 : s1.arrR 0 0 = T.leftX := hT.2.1 0
  have hxm : s1.arrR 0 (s1.regN 0) = T.rightX := by
    change σ₀.arrR 0 (σ₀.regN 0) = _; rw [hT.1]; exact hT.2.1 (Fin.last T.m)
  by_cases hbox : T.leftX ≤ x ∧ x ≤ T.rightX ∧ 0 ≤ y
  · have hgt : evalB guardB s1 = true := by
      simp only [guardB, evalB_band, evalB_rle, evalR, evalN, hx0, hxm, Bool.and_eq_true]
      exact ⟨decide_eq_true hbox.1, decide_eq_true hbox.2.1, decide_eq_true hbox.2.2⟩
    have hT1 : TerrainLoaded T s1 := ⟨by simp [s1, hT.1], hT.2.1, hT.2.2⟩
    obtain ⟨s2, t_bs, he_bs, hi_le, hlt_i, hge_i, hAR2, hAN2, hHR2, hHN2, hRR2, hRN2, ht_bs⟩ :=
      exec_binSearchXStmt T false 10 30 s1 hT1 (by simp [s1, hN])
    set idx := s2.regN 30
    have hidx_le_m : idx ≤ T.m := by
      by_contra hgt_m
      have heq : idx = T.m + 1 := by omega
      have hbad := hlt_i (Fin.last T.m) (by simp [Fin.last]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, s1, RealRAMState.writeRegN_regR] at hbad
      have : T.xs (Fin.last T.m) = T.rightX := rfl
      linarith [hbox.2.1]
    have hyenv : ∃ s3 t3, Exec (b := false)
        (.ite (.neq (.reg 30) (.const 0))
          (.setR 15 (.load 1 (.const 0)))
          (.setR 15 (.add (.load 1 (.sub (.reg 30) (.const 1)))
            (.mul (.sub (.load 1 (.reg 30)) (.load 1 (.sub (.reg 30) (.const 1))))
              (.div (.sub (.reg 10) (.load 0 (.sub (.reg 30) (.const 1))))
                (.sub (.load 0 (.reg 30)) (.load 0 (.sub (.reg 30) (.const 1)))))))))
        s2 s3 t3 ∧ s3 = s2.writeRegR 15 (T.upperEnv x) ∧ t3 ≤ 40 := by
      by_cases hidx0 : idx = 0
      · have hct : evalB (.neq (.reg 30) (.const 0)) s2 = true := by
          simp [evalN, idx, hidx0]
        have hx_le0 : x ≤ T.leftX := by
          have := hge_i 0 (by simp [hidx0])
          simp only [Bool.false_eq_true, ↓reduceIte, s1, RealRAMState.writeRegN_regR] at this
          exact this
        have hxeq : x = T.leftX := le_antisymm hx_le0 hbox.1
        have hval : evalR (.load 1 (.const 0)) s2 = T.upperEnv x := by
          simp only [evalR, evalN, hAR2, s1, RealRAMState.writeRegN_arrR]
          have hy0 : σ₀.arrR 1 0 = T.ys 0 := hT.2.2 0
          rw [hxeq, hy0]
          exact (T.upperEnv_knot 0).symm
        have he_set0 : Exec (b := false) (.setR 15 (.load 1 (.const 0))) s2
            (s2.writeRegR 15 (T.upperEnv x)) 3 := by
          have h := Exec.setR (b := false) 15 (.load 1 (.const 0)) s2
          rwa [hval] at h
        refine ⟨s2.writeRegR 15 (T.upperEnv x), 7, .iteTrue hct he_set0, rfl, by omega⟩
      · have hcf : evalB (.neq (.reg 30) (.const 0)) s2 = false := by
          simp [evalN, idx, hidx0]
        let e : Fin T.m := ⟨idx - 1, by omega⟩
        have he1 : T.xs ⟨e.val, by omega⟩ ≤ x := by
          have := hlt_i ⟨idx - 1, by omega⟩ (by dsimp; omega)
          simp only [Bool.false_eq_true, ↓reduceIte, s1, RealRAMState.writeRegN_regR] at this
          exact this.le
        have he2 : x ≤ T.xs ⟨e.val + 1, by omega⟩ := by
          have := hge_i ⟨idx, by omega⟩ (by dsimp; omega)
          simp only [Bool.false_eq_true, ↓reduceIte, s1, RealRAMState.writeRegN_regR] at this
          have hfin : (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = ⟨idx, by omega⟩ :=
            Fin.ext (by dsimp [e]; omega)
          rwa [hfin]
        have hval : evalR (.add (.load 1 (.sub (.reg 30) (.const 1)))
            (.mul (.sub (.load 1 (.reg 30)) (.load 1 (.sub (.reg 30) (.const 1))))
              (.div (.sub (.reg 10) (.load 0 (.sub (.reg 30) (.const 1))))
                (.sub (.load 0 (.reg 30)) (.load 0 (.sub (.reg 30) (.const 1))))))) s2 =
            T.upperEnv x := by
          rw [T.upperEnv_on_edge e he1 he2]
          simp only [evalR, evalN, hAR2, hRR2, s1, RealRAMState.writeRegN_regR,
            RealRAMState.writeRegN_arrR]
          have hfin : (⟨idx, by omega⟩ : Fin (T.m + 1)) = ⟨e.val + 1, by omega⟩ :=
            Fin.ext (by dsimp [e]; omega)
          have hx_e0 : σ₀.arrR 0 (idx - 1) = T.xs ⟨e.val, by omega⟩ := hT.2.1 ⟨idx - 1, by omega⟩
          have hx_e1 : σ₀.arrR 0 idx = T.xs ⟨e.val + 1, by omega⟩ := by
            rw [← hfin]; exact hT.2.1 ⟨idx, by omega⟩
          have hy_e0 : σ₀.arrR 1 (idx - 1) = T.ys ⟨e.val, by omega⟩ := hT.2.2 ⟨idx - 1, by omega⟩
          have hy_e1 : σ₀.arrR 1 idx = T.ys ⟨e.val + 1, by omega⟩ := by
            rw [← hfin]; exact hT.2.2 ⟨idx, by omega⟩
          rw [hx_e0, hx_e1, hy_e0, hy_e1]
        let yExpr : RExpr := .add (.load 1 (.sub (.reg 30) (.const 1)))
          (.mul (.sub (.load 1 (.reg 30)) (.load 1 (.sub (.reg 30) (.const 1))))
            (.div (.sub (.reg 10) (.load 0 (.sub (.reg 30) (.const 1))))
              (.sub (.load 0 (.reg 30)) (.load 0 (.sub (.reg 30) (.const 1))))))
        have he_set : Exec (b := false) (.setR 15 yExpr)
            s2 (s2.writeRegR 15 (T.upperEnv x)) (1 + costR yExpr) := by
          have h := Exec.setR (b := false) 15 yExpr s2
          dsimp only [yExpr] at h ⊢
          rwa [hval] at h
        refine ⟨s2.writeRegR 15 (T.upperEnv x), _, .iteFalse hcf he_set, rfl, by
          have : costB (.neq (.reg 30) (.const 0)) = 3 := rfl
          have : costR yExpr ≤ 35 := by decide
          omega⟩
    obtain ⟨s3, t3, he3, rfl, ht3⟩ := hyenv
    by_cases hy_ok : y ≤ T.upperEnv x
    · have hct : evalB (.rle (.reg 11) (.reg 15)) (s2.writeRegR 15 (T.upperEnv x)) = true := by
        simp only [evalB_rle, evalR, RealRAMState.writeRegR_regR_self,
          RealRAMState.writeRegR_regR_ne _ (by decide : (11 : Fin 32) ≠ 15), hRR2]
        exact decide_eq_true hy_ok
      let s4 := (s2.writeRegR 15 (T.upperEnv x)).writeRegN 30 1
      have he4 : Exec (b := false)
          (.ite (.rle (.reg 11) (.reg 15)) (.setN 30 (.const 1)) (.setN 30 (.const 0)))
          (s2.writeRegR 15 (T.upperEnv x)) s4 6 := .iteTrue hct (.setN _ _ _)
      refine ⟨s4, _, .seq he1 (.iteTrue hgt (.seq he_bs (.seq he3 he4))),
        by simp only [s4, RealRAMState.writeRegN_regN_self, p, Terrain.mem_region_iff,
            mkPt_zero, mkPt_one]
           exact ⟨fun _ ↦ ⟨hbox.1, hbox.2.1, hbox.2.2, hy_ok⟩, fun _ ↦ trivial⟩,
        Or.inr (by simp [s4]),
        hAR2, hAN2, hHR2, hHN2,
        fun r hr ↦ by simp [s4, hr, hRR2, s1],
        fun r h27 h28 h29 h30 ↦ by simp [s4, h30, hRN2 r h30 h27 h28 h29, s1],
        by dsimp only [guardB] at hgc; omega⟩
    · have hcf : evalB (.rle (.reg 11) (.reg 15)) (s2.writeRegR 15 (T.upperEnv x)) = false := by
        simp only [evalB_rle, evalR, RealRAMState.writeRegR_regR_self,
          RealRAMState.writeRegR_regR_ne _ (by decide : (11 : Fin 32) ≠ 15), hRR2]
        exact decide_eq_false hy_ok
      let s4 := (s2.writeRegR 15 (T.upperEnv x)).writeRegN 30 0
      have he4 : Exec (b := false)
          (.ite (.rle (.reg 11) (.reg 15)) (.setN 30 (.const 1)) (.setN 30 (.const 0)))
          (s2.writeRegR 15 (T.upperEnv x)) s4 6 := .iteFalse hcf (.setN _ _ _)
      refine ⟨s4, _, .seq he1 (.iteTrue hgt (.seq he_bs (.seq he3 he4))),
        by simp only [s4, RealRAMState.writeRegN_regN_self, zero_ne_one, false_iff, p,
            Terrain.mem_region_iff, mkPt_zero, mkPt_one]
           exact fun h ↦ hy_ok h.2.2.2,
        Or.inl (by simp [s4]),
        hAR2, hAN2, hHR2, hHN2,
        fun r hr ↦ by simp [s4, hr, hRR2, s1],
        fun r h27 h28 h29 h30 ↦ by simp [s4, h30, hRN2 r h30 h27 h28 h29, s1],
        by dsimp only [guardB] at hgc; omega⟩
  · have hgf : evalB guardB s1 = false := by
      simp only [guardB, evalB_band, evalB_rle, evalR, evalN, hx0, hxm, Bool.and_eq_false_iff]
      by_cases h1 : T.leftX ≤ x
      · by_cases h2 : x ≤ T.rightX
        · have h3 : ¬ 0 ≤ y := fun hy ↦ hbox ⟨h1, h2, hy⟩
          exact Or.inr (Or.inr (decide_eq_false h3))
        · exact Or.inr (Or.inl (decide_eq_false h2))
      · exact Or.inl (decide_eq_false h1)
    refine ⟨s1, _, .seq he1 (.iteFalse hgf (.skip _)),
      by simp only [s1, RealRAMState.writeRegN_regN_self, zero_ne_one, false_iff, p,
          Terrain.mem_region_iff, mkPt_zero, mkPt_one]; exact fun h ↦ hbox ⟨h.1, h.2.1, h.2.2.1⟩,
      Or.inl (by simp [s1]), rfl, rfl, rfl, rfl, fun _ _ ↦ rfl,
      fun r _ _ _ h30 ↦ by simp [s1, h30], by dsimp only [guardB] at hgc; omega⟩

/-- Unimodal binary search on a single lower-hull block `(base = regN 25, len = regN 26)` for
directed query segment `(regR 15, regR 16) → (regR 17, regR 18)` (`px < qx`):
if the minimum of `cross2 p q (T.upperVertex (H[t]))` is `< 0`, sets `regN 22 := 0`; otherwise
leaves `regN 22` unchanged. Touches ONLY `regN 22, 27, 28, 29` (0 array writes). -/
@[expose] def queryBlockStmt : Stmt false :=
  let fExpr (idxE : NExpr) : RExpr :=
    RExpr.cross2Expr (.reg 15) (.reg 16) (.reg 17) (.reg 18)
      (.load 0 (.load 4 (.add (.reg 25) idxE)))
      (.load 1 (.load 4 (.add (.reg 25) idxE)))
  seqList [
    .setN 27 (.const 0),
    .setN 28 (.sub (.reg 26) (.const 1)),
    .whileLoop (.nlt (.reg 27) (.reg 28)) (seqList [
      .setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2)),
      .ite (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29)))
        (.setN 27 (.add (.reg 29) (.const 1)))
        (.setN 28 (.reg 29))
    ]),
    Stmt.ifThen (.rlt (fExpr (.reg 27)) (.const 0)) (.setN 22 (.const 0))
  ]

/-- Exact Hoare rule for `queryBlockStmt`: clears `regN 22` to `0` iff some vertex in `[a, c)` lies
strictly below the line through `p → q`, in `O(log (len + 1))` steps and `0` array writes. -/
theorem exec_queryBlockStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀)
    {base a c : ℕ} (hBlk : BlockHullInv T σ₀ base a c)
    (hbase : σ₀.regN 25 = base) (hlen : σ₀.regN 26 = σ₀.arrN 5 base)
    (hc_le : c ≤ T.m + 1)
    (hpq : σ₀.regR 15 < σ₀.regR 17) :
    let p := mkPt (σ₀.regR 15) (σ₀.regR 16)
    let q := mkPt (σ₀.regR 17) (σ₀.regR 18)
    let ok := ∀ j : Fin (T.m + 1), a ≤ j.val → j.val < c → 0 ≤ cross2 p q (T.upperVertex j)
    ∃ σ' steps, Exec queryBlockStmt σ₀ σ' steps ∧
      (σ'.regN 22 = if ok then σ₀.regN 22 else 0) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 22 → r ≠ 27 → r ≠ 28 → r ≠ 29 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 70 * (Nat.clog 2 (σ₀.arrN 5 base + 1) + 1) + 50 := by
  intro p q ok
  rcases hBlk with ⟨hlen1, hlen_ca, hbd, hinc, hccw, hcov⟩
  set len := σ₀.arrN 5 base
  let f : ℕ → ℝ := fun t ↦
    let j := σ₀.arrN 4 (base + t)
    cross2 p q (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j))
  -- Monotonicity of discrete differences of `f` on `0..len-1`:
  have hdec_left : ∀ m, m + 1 < len → f (m + 1) < f m →
      ∀ t ≤ m, f (t + 1) < f t := by
    intro m hm hlt t ht
    have hstep : ∀ d : ℕ, t + d = m → f (t + 1) < f t := by
      intro d
      induction d generalizing t with
      | zero => intro h; subst h; exact hlt
      | succ d ih =>
        intro hd
        have hnext : f ((t + 1) + 1) < f (t + 1) := ih (t + 1) (by omega) (by omega)
        have h01 := hinc t (by omega)
        have h12 := hinc (t + 1) (by omega)
        have hlt_c := hccw t (by omega)
        have hbd0 := hbd t (by omega)
        have hbd1 := hbd (t + 1) (by omega)
        have hbd2 := hbd (t + 2) (by omega)
        rw [show base + (t + 1) = base + t + 1 by omega] at hbd1
        rw [show base + (t + 2) = base + t + 2 by omega] at hbd2
        have hab : (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t)))) 0 <
            (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t + 1)))) 0 := by
          simp only [mkPt_zero]
          have h0_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + t)) =
              T.xs ⟨σ₀.arrN 4 (base + t), by omega⟩ := hT.2.1 ⟨σ₀.arrN 4 (base + t), by omega⟩
          have h1_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + t + 1)) =
              T.xs ⟨σ₀.arrN 4 (base + t + 1), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + t + 1), by omega⟩
          rw [h0_eq, h1_eq]; exact T.hxs (Fin.lt_def.mpr h01)
        have hbc : (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t + 1)))) 0 <
            (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t + 2)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t + 2)))) 0 := by
          simp only [mkPt_zero]
          have h1_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + t + 1)) =
              T.xs ⟨σ₀.arrN 4 (base + t + 1), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + t + 1), by omega⟩
          have h2_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + t + 2)) =
              T.xs ⟨σ₀.arrN 4 (base + t + 2), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + t + 2), by omega⟩
          rw [h1_eq, h2_eq]
          have h12' : σ₀.arrN 4 (base + t + 1) < σ₀.arrN 4 (base + t + 2) := by
            simpa [show base + (t + 1) = base + t + 1 by omega,
              show base + (t + 1) + 1 = base + t + 2 by omega] using h12
          exact T.hxs (Fin.lt_def.mpr h12')
        have hcr := (cross2_unimodal_step (p := p) (q := q) (by simpa [p, q] using hpq)
          hab hbc hlt_c).1
        have hnext' : cross2 p q (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t + 2)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t + 2)))) <
            cross2 p q (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + t + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + t + 1)))) := by
          simpa [f, show base + (t + 1 + 1) = base + t + 2 by omega,
            show base + (t + 1) = base + t + 1 by omega] using hnext
        simpa [f, show base + (t + 1) = base + t + 1 by omega] using hcr hnext'
    exact hstep (m - t) (by omega)
  have hinc_right : ∀ m, m + 1 < len → f m ≤ f (m + 1) →
      ∀ t, m ≤ t → t + 1 < len → f t ≤ f (t + 1) := by
    intro m hm hle t hmt ht1
    have hstep : ∀ d : ℕ, m + d = t → f t ≤ f (t + 1) := by
      intro d
      induction d generalizing t with
      | zero => intro h; subst h; exact hle
      | succ d ih =>
        intro hd
        have hprev : f (m + d) ≤ f (m + d + 1) := ih (m + d) (by omega) (by omega) rfl
        have hteq : t = m + d + 1 := by omega
        subst hteq
        set k := m + d
        have h01 := hinc k (by omega)
        have h12 := hinc (k + 1) (by omega)
        have hlt_c := hccw k (by omega)
        have hbd0 := hbd k (by omega)
        have hbd1 := hbd (k + 1) (by omega)
        have hbd2 := hbd (k + 2) (by omega)
        rw [show base + (k + 1) = base + k + 1 by omega] at hbd1
        rw [show base + (k + 2) = base + k + 2 by omega] at hbd2
        have hab : (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k)))) 0 <
            (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k + 1)))) 0 := by
          simp only [mkPt_zero]
          have h0_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + k)) =
              T.xs ⟨σ₀.arrN 4 (base + k), by omega⟩ := hT.2.1 ⟨σ₀.arrN 4 (base + k), by omega⟩
          have h1_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + k + 1)) =
              T.xs ⟨σ₀.arrN 4 (base + k + 1), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + k + 1), by omega⟩
          rw [h0_eq, h1_eq]; exact T.hxs (Fin.lt_def.mpr h01)
        have hbc : (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k + 1)))) 0 <
            (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k + 2)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k + 2)))) 0 := by
          simp only [mkPt_zero]
          have h1_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + k + 1)) =
              T.xs ⟨σ₀.arrN 4 (base + k + 1), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + k + 1), by omega⟩
          have h2_eq : σ₀.arrR 0 (σ₀.arrN 4 (base + k + 2)) =
              T.xs ⟨σ₀.arrN 4 (base + k + 2), by omega⟩ :=
            hT.2.1 ⟨σ₀.arrN 4 (base + k + 2), by omega⟩
          rw [h1_eq, h2_eq]
          have h12' : σ₀.arrN 4 (base + k + 1) < σ₀.arrN 4 (base + k + 2) := by
            simpa [show base + (k + 1) = base + k + 1 by omega,
              show base + (k + 1) + 1 = base + k + 2 by omega] using h12
          exact T.hxs (Fin.lt_def.mpr h12')
        have hcr := (cross2_unimodal_step (p := p) (q := q) (by simpa [p, q] using hpq)
          hab hbc hlt_c).2
        have hprev' : cross2 p q (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k)))) ≤
            cross2 p q (mkPt (σ₀.arrR 0 (σ₀.arrN 4 (base + k + 1)))
            (σ₀.arrR 1 (σ₀.arrN 4 (base + k + 1)))) := by
          simpa [f, show base + (k + 1) = base + k + 1 by omega] using hprev
        simpa [f, show base + (k + 1) = base + k + 1 by omega,
          show base + (k + 1 + 1) = base + k + 2 by omega] using hcr hprev'
    exact hstep (t - m) (by omega)
  let fExpr (idxE : NExpr) : RExpr :=
    RExpr.cross2Expr (.reg 15) (.reg 16) (.reg 17) (.reg 18)
      (.load 0 (.load 4 (.add (.reg 25) idxE)))
      (.load 1 (.load 4 (.add (.reg 25) idxE)))
  have hcost_f0 : costR (fExpr (.reg 27)) = 23 := rfl
  have hcost_f1 : costR (fExpr (.add (.reg 29) (.const 1))) = 27 := rfl
  have hcost_f2 : costR (fExpr (.reg 29)) = 23 := rfl
  let σ₁ := (σ₀.writeRegN 27 0).writeRegN 28 (len - 1)
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 27 → r ≠ 28 → r ≠ 29 → σ.regN r = σ₀.regN r) ∧
    σ.regN 27 ≤ σ.regN 28 ∧ σ.regN 28 ≤ len - 1 ∧
    (∀ t < σ.regN 27, f (t + 1) < f t) ∧
    (∀ t, σ.regN 28 ≤ t → t + 1 < len → f t ≤ f (t + 1))
  have hw := exec_while_potential (b := false) (c := .nlt (.reg 27) (.reg 28))
    (body := seqList [
      .setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2)),
      .ite (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29)))
        (.setN 27 (.add (.reg 29) (.const 1)))
        (.setN 28 (.reg 29))
    ]) Inv (fun σ ↦ σ.regN 28 - σ.regN 27)
    (fun σ ↦ 70 * Nat.clog 2 (σ.regN 28 - σ.regN 27 + 1)) (fun σ hI hg ↦ by
    rcases hI with ⟨hAR, hAN, hHR, hHN, hRR, hRN, hle, hhi, hL, hR⟩
    have hlt : σ.regN 27 < σ.regN 28 := of_decide_eq_true hg
    set lo := σ.regN 27; set hi := σ.regN 28; set mid := (lo + hi) / 2
    let σm := σ.writeRegN 29 mid
    have he_m : Exec (b := false)
        (.setN 29 (.div (.add (.reg 27) (.reg 28)) (.const 2))) σ σm 6 := by
      have hv : evalN (.div (.add (.reg 27) (.reg 28)) (.const 2)) σ = mid := rfl
      dsimp only [σm]; rw [← hv]; exact .setN _ _ _
    have h25m : σm.regN 25 = base := by simp [σm, hRN 25 (by decide) (by decide) (by decide), hbase]
    have hval1 : evalR (fExpr (.add (.reg 29) (.const 1))) σm = f (mid + 1) := by
      simp only [fExpr, evalR_cross2, evalR, evalN]
      rw [h25m, RealRAMState.writeRegN_regN_self]
      change cross2 (mkPt (σ.regR 15) (σ.regR 16)) (mkPt (σ.regR 17) (σ.regR 18))
        (mkPt (σ.arrR 0 (σ.arrN 4 (base + (mid + 1)))) (σ.arrR 1 (σ.arrN 4 (base + (mid + 1))))) = _
      rw [hAR, hAN, hRR]
    have hval2 : evalR (fExpr (.reg 29)) σm = f mid := by
      simp only [fExpr, evalR_cross2, evalR, evalN]
      rw [h25m, RealRAMState.writeRegN_regN_self]
      change cross2 (mkPt (σ.regR 15) (σ.regR 16)) (mkPt (σ.regR 17) (σ.regR 18))
        (mkPt (σ.arrR 0 (σ.arrN 4 (base + mid))) (σ.arrR 1 (σ.arrN 4 (base + mid)))) = _
      rw [hAR, hAN, hRR]
    have hlog_drop : ∀ d' : ℕ, 2 * d' ≤ hi - lo →
        Nat.clog 2 (d' + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
      intro d' hd'
      have h1 : d' + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have h2 := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 1 + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by norm_num) (by omega)
      omega
    by_cases hcmp : f (mid + 1) < f mid
    · have hct : evalB (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29))) σm = true := by
        simp [hval1, hval2, hcmp]
      let σ2 := σm.writeRegN 27 (mid + 1)
      have he_s : Exec (b := false) (.setN 27 (.add (.reg 29) (.const 1))) σm σ2 4 := by
        have hv : evalN (.add (.reg 29) (.const 1)) σm = mid + 1 := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      refine ⟨σ2, _, .seq he_m (.iteTrue hct he_s), ?_, by simp [σ2, σm]; omega, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR,
          fun r h27 h28 h29 ↦ by simp [σ2, σm, h27, h29, hRN r h27 h28 h29],
          by simp [σ2, σm]; omega,
          by simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 27),
              RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 29)]
             exact hhi,
          fun t ht ↦ by
            simp only [σ2, RealRAMState.writeRegN_regN_self] at ht
            exact hdec_left mid (by omega) hcmp t (by omega),
          fun t ht1 ht2 ↦ by
            simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 27),
              RealRAMState.writeRegN_regN_ne _ (by decide : (28 : Fin 32) ≠ 29)] at ht1
            exact hR t ht1 ht2⟩
      · have hc : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
        have hc2 : costB (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29))) = 51 := by
          simp [hcost_f1, hcost_f2]
        have hdrop := hlog_drop (hi - (mid + 1)) (by omega)
        have h28_2 : σ2.regN 28 = hi := by simp [σ2, σm, hi]
        have h27_2 : σ2.regN 27 = mid + 1 := by simp [σ2]
        rw [h28_2, h27_2, hc, hc2]
        have hlo_eq : σ.regN 28 - σ.regN 27 = hi - lo := rfl
        rw [hlo_eq]; omega
    · push Not at hcmp
      have hcf : evalB (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29))) σm = false := by
        simp [hval1, hval2, not_lt.mpr hcmp]
      let σ2 := σm.writeRegN 28 mid
      have he_s : Exec (b := false) (.setN 28 (.reg 29)) σm σ2 2 := by
        have hv : evalN (.reg 29) σm = mid := by simp [evalN, σm]
        dsimp only [σ2]; rw [← hv]; exact .setN _ _ _
      refine ⟨σ2, _, .seq he_m (.iteFalse hcf he_s), ?_, by simp [σ2, σm]; omega, ?_⟩
      · refine ⟨hAR, hAN, hHR, hHN, hRR,
          fun r h27 h28 h29 ↦ by simp [σ2, σm, h28, h29, hRN r h27 h28 h29],
          by simp [σ2, σm]; omega, by simp [σ2]; omega,
          fun t ht ↦ by
            simp only [σ2, σm, RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 28),
              RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 29)] at ht
            exact hL t ht,
          fun t ht1 ht2 ↦ by
            simp only [σ2, RealRAMState.writeRegN_regN_self] at ht1
            exact hinc_right mid (by omega) hcmp t ht1 ht2⟩
      · have hc : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
        have hc2 : costB (.rlt (fExpr (.add (.reg 29) (.const 1))) (fExpr (.reg 29))) = 51 := by
          simp [hcost_f1, hcost_f2]
        have hdrop := hlog_drop (mid - lo) (by omega)
        have h28_2 : σ2.regN 28 = mid := by simp [σ2]
        have h27_2 : σ2.regN 27 = lo := by simp [σ2, σm, lo]
        rw [h28_2, h27_2, hc, hc2]
        have hlo_eq : σ.regN 28 - σ.regN 27 = hi - lo := rfl
        rw [hlo_eq]; omega)
    σ₁ ⟨rfl, rfl, rfl, rfl, rfl, fun r h27 h28 _ ↦ by simp [σ₁, h27, h28],
      by simp [σ₁], by simp [σ₁], fun t ht ↦ by simp [σ₁] at ht,
      fun t ht1 ht2 ↦ by simp [σ₁] at ht1; omega⟩
  obtain ⟨σ₂, t_w, he_w, hI₂, hgf, ht_w⟩ := hw
  rcases hI₂ with ⟨hAR, hAN, hHR, hHN, hRR, hRN, hle, hhi, hL, hR⟩
  have h27_eq : σ₂.regN 27 = σ₂.regN 28 := by
    have : ¬ σ₂.regN 27 < σ₂.regN 28 := of_decide_eq_false hgf
    omega
  set tStar := σ₂.regN 27
  have hf_min : ∀ t < len, f tStar ≤ f t := by
    intro t ht
    rcases le_total t tStar with hle_t | hge_t
    · have hdesc : ∀ d : ℕ, t + d = tStar → f tStar ≤ f t := by
        intro d
        induction d generalizing t with
        | zero => intro h; subst h; exact le_refl _
        | succ d ih =>
          intro hd
          have h1 : f (t + 1) < f t := hL t (by omega)
          have h2 : f tStar ≤ f (t + 1) := ih (t + 1) (by omega) (by omega) (by omega)
          linarith
      exact hdesc (tStar - t) (by omega)
    · have hasc : ∀ d : ℕ, tStar + d = t → f tStar ≤ f t := by
        intro d
        induction d generalizing t with
        | zero => intro h; subst h; exact le_refl _
        | succ d ih =>
          intro hd
          have h1 : f tStar ≤ f (tStar + d) := ih (tStar + d) (by omega) (by omega) rfl
          have h2 : f (tStar + d) ≤ f (tStar + d + 1) := hR (tStar + d) (by omega) (by omega)
          have hteq : tStar + d + 1 = t := by omega
          rw [← hteq]; linarith
      exact hasc (t - tStar) (by omega)
  have hok_iff : ok ↔ 0 ≤ f tStar := by
    constructor
    · intro hok
      have hbd_s := hbd tStar (by omega)
      have hj_ok := hok ⟨σ₀.arrN 4 (base + tStar), by omega⟩ hbd_s.1 hbd_s.2
      dsimp only [f]
      have hx_s : σ₀.arrR 0 (σ₀.arrN 4 (base + tStar)) =
          T.xs ⟨σ₀.arrN 4 (base + tStar), by omega⟩ := hT.2.1 ⟨σ₀.arrN 4 (base + tStar), by omega⟩
      have hy_s : σ₀.arrR 1 (σ₀.arrN 4 (base + tStar)) =
          T.ys ⟨σ₀.arrN 4 (base + tStar), by omega⟩ := hT.2.2 ⟨σ₀.arrN 4 (base + tStar), by omega⟩
      rwa [hx_s, hy_s]
    · intro hnn j hja hjc
      exact hcov p q (by simpa [p, q] using hpq) (fun t ht ↦ hnn.trans (hf_min t ht)) j hja hjc
  have hval_star : evalR (fExpr (.reg 27)) σ₂ = f tStar := by
    have h25_2 : σ₂.regN 25 = base := by rw [hRN 25 (by decide) (by decide) (by decide), hbase]
    simp only [fExpr, evalR_cross2, evalR, evalN]
    rw [h25_2, hAR, hAN, hRR]
  have he_i1 : Exec (b := false) (.setN 27 (.const 0)) σ₀ (σ₀.writeRegN 27 0) 2 := .setN _ _ _
  have he_i2 : Exec (b := false) (.setN 28 (.sub (.reg 26) (.const 1)))
      (σ₀.writeRegN 27 0) σ₁ 4 := by
    have hv : evalN (.sub (.reg 26) (.const 1)) (σ₀.writeRegN 27 0) = len - 1 := by
      simp [evalN, hlen, len]
    dsimp only [σ₁]; rw [← hv]; exact .setN _ _ _
  have hc_end : costB (.rlt (fExpr (.reg 27)) (.const 0)) = 25 := by
    simp [costR, hcost_f0]
  have hc_w : costB (.nlt (.reg 27) (.reg 28)) = 3 := rfl
  have ht_bound : t_w ≤ 70 * Nat.clog 2 (len + 1) + 4 := by
    simp only [σ₁, RealRAMState.writeRegN_regN_self,
      RealRAMState.writeRegN_regN_ne _ (by decide : (27 : Fin 32) ≠ 28), Nat.sub_zero] at ht_w
    have hmono := Nat.clog_mono_right 2 (show len - 1 + 1 ≤ len + 1 by omega)
    omega
  by_cases hneg : f tStar < 0
  · have hct : evalB (.rlt (fExpr (.reg 27)) (.const 0)) σ₂ = true := by
      simp only [evalB_rlt, evalR, hval_star]; exact decide_eq_true hneg
    have hnot_ok : ¬ ok := fun h ↦ by linarith [hok_iff.mp h]
    let σ₃ := σ₂.writeRegN 22 0
    have he_full : Exec queryBlockStmt σ₀ σ₃ (6 + t_w + 28) := by
      unfold queryBlockStmt
      simp only [seqList_cons_cons, seqList_singleton]
      have hS := Exec.seq he_i1 (Exec.seq he_i2 (Exec.seq he_w
        (Exec.ifThen_true hct (Exec.setN 22 (.const 0) σ₂))))
      rwa [show 2 + (4 + (t_w + (1 + costB (.rlt (fExpr (.reg 27)) (.const 0)) +
          (1 + costN (.const 0))))) =
        6 + t_w + 28 by have hc0 : costN (.const 0) = 1 := rfl; rw [hc_end, hc0]; omega] at hS
    refine ⟨σ₃, 6 + t_w + 28, he_full, by simp [σ₃, hnot_ok], hAR, hAN, hHR, hHN, hRR,
      fun r h22 h27 h28 h29 ↦ by simp [σ₃, h22, hRN r h27 h28 h29], by omega⟩
  · push Not at hneg
    have hcf : evalB (.rlt (fExpr (.reg 27)) (.const 0)) σ₂ = false := by
      simp only [evalB_rlt, evalR, hval_star]; exact decide_eq_false (not_lt.mpr hneg)
    have hok' : ok := hok_iff.mpr hneg
    have he_full : Exec queryBlockStmt σ₀ σ₂ (6 + t_w + 26) := by
      unfold queryBlockStmt
      simp only [seqList_cons_cons, seqList_singleton]
      have hS := Exec.seq he_i1 (Exec.seq he_i2 (Exec.seq he_w
        (Exec.ifThen_false (t := .setN 22 (.const 0)) hcf)))
      rwa [show 2 + (4 + (t_w + (1 + costB (.rlt (fExpr (.reg 27)) (.const 0))))) =
        6 + t_w + 26 by rw [hc_end]; omega] at hS
    refine ⟨σ₂, 6 + t_w + 26, he_full,
      by simp only [hok', ↓reduceIte]; exact hRN 22 (by decide) (by decide) (by decide),
      hAR, hAN, hHR, hHN, hRR, fun r _ h27 h28 h29 ↦ hRN r h27 h28 h29, by omega⟩


end Papers.arxiv_2206_02396
