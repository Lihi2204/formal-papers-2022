module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.RealRAMHoare
public import Papers.arxiv_2206_02396.FPTASAndrewHull

/-!
# Real-RAM Lexicographic Sort-Dedup & Andrew Convex-Hull Subroutines

This module implements and verifies the pure algebraic Real-RAM (`Stmt false`) lexicographic
sort-dedup (`lexSortDedupStmt`) and Andrew monotone-chain convex hull (`andrewHullStmt`)
subroutines shared by the Area and Perimeter FPTAS algorithms.

## Main definitions

* `Papers.arxiv_2206_02396.ptLexLtBExpr`,
  `Papers.arxiv_2206_02396.lexSortDedupStmt`,
  `Papers.arxiv_2206_02396.andrewHullStmt`.

## Main results

* `Papers.arxiv_2206_02396.isLexSorted_eq_of_mem_iff`,
  `Papers.arxiv_2206_02396.evalB_ptLexLtBExpr`,
  `Papers.arxiv_2206_02396.exec_lexSortDedupStmt`,
  `Papers.arxiv_2206_02396.exec_andrewHullStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: In-Place `O(k²)` Lexicographic Sort & Dedup (`lexSortDedupStmt`) -/

/-- Two strictly lexicographically sorted lists with identical element sets are equal. -/
theorem isLexSorted_eq_of_mem_iff {l₁ l₂ : List Point}
    (h₁ : IsLexSorted l₁) (h₂ : IsLexSorted l₂) (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Point) := (hmem b).mpr (by simp)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List Point) := (hmem a).mp (by simp)
      simp at this
    | cons b bs =>
      have ⟨ha_lt, has⟩ := List.pairwise_cons.mp h₁
      have ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (by simp)
        have hb_in : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact (ptLexLt_irrefl a (ptLexLt_trans (ha_lt b hb_as) (hb_lt a ha_bs))).elim
      subst hab
      congr 1
      refine ih has hbs fun p ↦ ?_
      have hp := hmem p
      simp only [List.mem_cons] at hp
      constructor
      · intro hpa
        rcases hp.mp (Or.inr hpa) with rfl | hpb
        · exact (ptLexLt_irrefl p (ha_lt p hpa)).elim
        · exact hpb
      · intro hpb
        rcases hp.mpr (Or.inr hpb) with rfl | hpa
        · exact (ptLexLt_irrefl p (hb_lt p hpb)).elim
        · exact hpa

/-- Boolean Real-RAM test for strict lexicographic order `(x₁, y₁) <_{lex} (x₂, y₂)`. -/
@[expose] def ptLexLtBExpr (x₁ y₁ x₂ y₂ : RExpr) : BExpr :=
  .bor (.rlt x₁ x₂) (.band (BExpr.req x₁ x₂) (.rlt y₁ y₂))

theorem evalB_ptLexLtBExpr (x₁ y₁ x₂ y₂ : RExpr) (σ : RealRAMState) :
    evalB (ptLexLtBExpr x₁ y₁ x₂ y₂) σ = true ↔
      ptLexLt (mkPt (evalR x₁ σ) (evalR y₁ σ)) (mkPt (evalR x₂ σ) (evalR y₂ σ)) := by
  simp only [ptLexLtBExpr, evalB_bor, evalB_band, evalB_rlt, evalB_req, ptLexLt_iff, mkPt_zero,
    mkPt_one,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- In-place `O(m²)` deduplicating lexicographic insertion sort on `arrR 2, 3[0..regN 20 - 1]`.
Writes the sorted deduplicated length to `regN 20` and points to `arrR 2, 3[0..outLen - 1]`.
Touches ONLY `arrR 2, 3` (indices `< regN 20`), `regN 20, 23..26`, `regR 15, 16`. -/
@[expose] def lexSortDedupStmt : Stmt false :=
  seqList [
    .setN 23 (.const 0),
    Stmt.forRange 24 (.const 0) (.reg 20) (seqList [
      .setR 15 (.load 2 (.reg 24)),
      .setR 16 (.load 3 (.reg 24)),
      .setN 25 (.const 0),
      .whileLoop (.band (.nlt (.reg 25) (.reg 23))
          (ptLexLtBExpr (.load 2 (.reg 25)) (.load 3 (.reg 25)) (.reg 15) (.reg 16)))
        (.setN 25 (.add (.reg 25) (.const 1))),
      Stmt.ifThen (.bnot (.band (.nlt (.reg 25) (.reg 23))
          (.band (BExpr.req (.load 2 (.reg 25)) (.reg 15))
            (BExpr.req (.load 3 (.reg 25)) (.reg 16))))) (seqList [
        .setN 26 (.reg 23),
        .whileLoop (.nlt (.reg 25) (.reg 26)) (seqList [
          .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
          .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
          .setN 26 (.sub (.reg 26) (.const 1))
        ]),
        .storeR 2 (.reg 25) (.reg 15),
        .storeR 3 (.reg 25) (.reg 16),
        .setN 23 (.add (.reg 23) (.const 1))
      ])
    ]),
    .setN 20 (.reg 23)
  ]

/-- Correctness, frame preservation, and `O((m + 1)²)` step bound of `lexSortDedupStmt`. -/
theorem exec_lexSortDedupStmt (σ₀ : RealRAMState) :
    let m := σ₀.regN 20
    let ps : List Point := List.ofFn fun i : Fin m ↦ mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val)
    ∃ σ' steps, Exec lexSortDedupStmt σ₀ σ' steps ∧
      List.ofFn (fun i : Fin (σ'.regN 20) ↦ mkPt (σ'.arrR 2 i.val) (σ'.arrR 3 i.val)) =
        lexSortDedup ps ∧
      σ'.regN 20 ≤ m ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 2 ≤ max (σ₀.highR 2) m ∧ σ'.highR 3 ≤ max (σ₀.highR 3) m ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 20 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 80 * (m + 1) ^ 2 + 40 := by
  intro m ps
  let readPts : RealRAMState → ℕ → List Point := fun σ len ↦
    List.ofFn fun j : Fin len ↦ mkPt (σ.arrR 2 j.val) (σ.arrR 3 j.val)
  let s1 := σ₀.writeRegN 23 0
  have he1 : Exec (b := false) (.setN 23 (.const 0)) σ₀ s1 2 := .setN _ _ _
  let Inv : ℕ → RealRAMState → Prop := fun i σ ↦
    σ.regN 23 ≤ i ∧
    IsLexSorted (readPts σ (σ.regN 23)) ∧
    (∀ p, p ∈ readPts σ (σ.regN 23) ↔
      ∃ j : Fin m, j.val < i ∧ p = mkPt (σ₀.arrR 2 j.val) (σ₀.arrR 3 j.val)) ∧
    (∀ j, i ≤ j → j < m → σ.arrR 2 j = σ₀.arrR 2 j ∧ σ.arrR 3 j = σ₀.arrR 3 j) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) m ∧ σ.highR 3 ≤ max (σ₀.highR 3) m ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → σ.regN r = σ₀.regN r)
  let Biter : ℕ := 60 * m + 70
  have hloop := exec_forRange (b := false) (r := 24) (lo := .const 0) (hi := .reg 20)
    (body := seqList [
      .setR 15 (.load 2 (.reg 24)),
      .setR 16 (.load 3 (.reg 24)),
      .setN 25 (.const 0),
      .whileLoop (.band (.nlt (.reg 25) (.reg 23))
          (ptLexLtBExpr (.load 2 (.reg 25)) (.load 3 (.reg 25)) (.reg 15) (.reg 16)))
        (.setN 25 (.add (.reg 25) (.const 1))),
      Stmt.ifThen (.bnot (.band (.nlt (.reg 25) (.reg 23))
          (.band (BExpr.req (.load 2 (.reg 25)) (.reg 15))
            (BExpr.req (.load 3 (.reg 25)) (.reg 16))))) (seqList [
        .setN 26 (.reg 23),
        .whileLoop (.nlt (.reg 25) (.reg 26)) (seqList [
          .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
          .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
          .setN 26 (.sub (.reg 26) (.const 1))
        ]),
        .storeR 2 (.reg 25) (.reg 15),
        .storeR 3 (.reg 25) (.reg 16),
        .setN 23 (.add (.reg 23) (.const 1))
      ])
    ]) Inv Biter s1 (by simp [evalN, s1]) (by simp [evalN, s1])
    ⟨by simp [s1], by simp [s1, readPts, isLexSorted_iff_pairwise],
      by intro p; simp [s1, readPts, evalN],
      fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _,
      rfl, rfl, fun _ _ _ ↦ rfl, fun r h23 h24 _ _ ↦ by simp [s1, h23, h24]⟩
    (fun i σ _ hi_lt h24 hhi hI ↦ by
      rcases hI with ⟨hlen_le, hsorted, hmem, htail, hAR_o, hH2, hH3, hAN, hHN, hRR, hRN⟩
      have hi_m : i < m := by simpa [evalN, s1, m] using hi_lt
      set outLen := σ.regN 23
      set px := σ₀.arrR 2 i; set py := σ₀.arrR 3 i
      set curPt := mkPt px py
      let σa := ((σ.writeRegR 15 px).writeRegR 16 py).writeRegN 25 0
      have he_a1 : Exec (b := false) (.setR 15 (.load 2 (.reg 24))) σ (σ.writeRegR 15 px) 3 := by
        have v1 : evalR (.load 2 (.reg 24)) σ = px := by
          simp [evalR, evalN, h24, (htail i (le_refl _) hi_m).1, px]
        rw [← v1]; exact .setR _ _ _
      have he_a2 : Exec (b := false) (.setR 16 (.load 3 (.reg 24)))
          (σ.writeRegR 15 px) ((σ.writeRegR 15 px).writeRegR 16 py) 3 := by
        have v2 : evalR (.load 3 (.reg 24)) (σ.writeRegR 15 px) = py := by
          simp [evalR, evalN, h24, (htail i (le_refl _) hi_m).2, py]
        rw [← v2]; exact .setR _ _ _
      have he_a3 : Exec (b := false) (.setN 25 (.const 0))
          ((σ.writeRegR 15 px).writeRegR 16 py) σa 2 := .setN _ _ _
      -- Scan for insertion index `pos ≤ outLen`:
      let scanC : BExpr := .band (.nlt (.reg 25) (.reg 23))
        (ptLexLtBExpr (.load 2 (.reg 25)) (.load 3 (.reg 25)) (.reg 15) (.reg 16))
      have hsc_cost : costB scanC ≤ 25 := by decide
      let ScanInv : RealRAMState → Prop := fun τ ↦
        τ.arrR = σ.arrR ∧ τ.highR = σ.highR ∧ τ.arrN = σ.arrN ∧ τ.highN = σ.highN ∧
        τ.regR = σa.regR ∧ (∀ r : Fin 32, r ≠ 25 → τ.regN r = σa.regN r) ∧
        τ.regN 25 ≤ outLen ∧
        ∀ j < τ.regN 25, ptLexLt (mkPt (σ.arrR 2 j) (σ.arrR 3 j)) curPt
      have hscan := exec_while_potential (b := false) (c := scanC)
        (body := .setN 25 (.add (.reg 25) (.const 1)))
        ScanInv (fun τ ↦ outLen - τ.regN 25) (fun τ ↦ 30 * (outLen - τ.regN 25))
        (fun τ hS hg ↦ by
          rcases hS with ⟨hARτ, hHRτ, hANτ, hHNτ, hRRτ, hRNτ, hpos_le, hall_lt⟩
          have h23τ : τ.regN 23 = outLen := by
            rw [hRNτ 23 (by decide)]; simp [σa, outLen]
          have hcond : τ.regN 25 < outLen ∧
              ptLexLt (mkPt (σ.arrR 2 (τ.regN 25)) (σ.arrR 3 (τ.regN 25))) curPt := by
            simp only [scanC, evalB_band, evalB_nlt, Bool.and_eq_true] at hg
            refine ⟨by simpa only [evalN, h23τ, decide_eq_true_eq] using hg.1, ?_⟩
            have h2 := (evalB_ptLexLtBExpr _ _ _ _ τ).mp hg.2
            simpa only [evalR, evalN, hARτ, hRRτ, σa,
              RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regR_self,
              RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16)] using h2
          let τ₁ := τ.writeRegN 25 (τ.regN 25 + 1)
          have he1 : Exec (b := false) (.setN 25 (.add (.reg 25) (.const 1))) τ τ₁ 4 := .setN _ _ _
          refine ⟨τ₁, 4, he1, ?_, by simp [τ₁]; omega, by simp [τ₁]; omega⟩
          refine ⟨hARτ, hHRτ, hANτ, hHNτ, hRRτ, fun r hr ↦ by simp [τ₁, hr, hRNτ r hr],
            by simp [τ₁]; omega, fun j hj ↦ ?_⟩
          simp only [τ₁, RealRAMState.writeRegN_regN_self] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hall_lt j hlt
          · exact hcond.2)
        σa ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, Nat.zero_le _, fun j hj ↦ by simp [σa] at hj⟩
      obtain ⟨σb, t_sc, he_sc, hSb, hgf_sc, ht_sc⟩ := hscan
      rcases hSb with ⟨hARb, hHRb, hANb, hHNb, hRRb, hRNb, hpos_le, hlt_before⟩
      set pos := σb.regN 25
      have h23b : σb.regN 23 = outLen := by
        rw [hRNb 23 (by decide)]; simp [σa, outLen]
      have hge_at_pos : pos < outLen → ¬ ptLexLt (mkPt (σ.arrR 2 pos) (σ.arrR 3 pos)) curPt := by
        intro hlt hbad
        have ht : evalB scanC σb = true := by
          simp only [scanC, evalB_band, evalB_nlt, Bool.and_eq_true]
          refine ⟨by simp only [evalN, h23b, decide_eq_true_eq]; exact hlt, ?_⟩
          rw [evalB_ptLexLtBExpr]
          simpa only [evalR, evalN, hARb, hRRb, σa,
            RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16)] using hbad
        rw [ht] at hgf_sc; exact Bool.noConfusion hgf_sc
      let dupC : BExpr := .bnot (.band (.nlt (.reg 25) (.reg 23))
        (.band (BExpr.req (.load 2 (.reg 25)) (.reg 15))
          (BExpr.req (.load 3 (.reg 25)) (.reg 16))))
      have hdup_cost : costB dupC ≤ 25 := by decide
      have hdup_eval : evalB dupC σb = false ↔
          pos < outLen ∧ mkPt (σ.arrR 2 pos) (σ.arrR 3 pos) = curPt := by
        simp only [dupC, evalB_bnot, evalB_band, evalB_nlt, Bool.not_eq_false', Bool.and_eq_true,
          evalN, evalR, evalB_req,
          h23b, hARb, hRRb, σa, RealRAMState.writeRegN_regR,
          RealRAMState.writeRegR_regR_self,
          RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16),
          decide_eq_true_eq, pos, curPt]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, point_ext (by simp [h2]) (by simp [h3])⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by simpa using congrArg (fun q : Point ↦ q 0) h2,
            by simpa using congrArg (fun q : Point ↦ q 1) h2⟩
      have hbranch : ∃ σf t_br, Exec (b := false)
          (Stmt.ifThen dupC (seqList [
            .setN 26 (.reg 23),
            .whileLoop (.nlt (.reg 25) (.reg 26)) (seqList [
              .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
              .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
              .setN 26 (.sub (.reg 26) (.const 1))
            ]),
            .storeR 2 (.reg 25) (.reg 15),
            .storeR 3 (.reg 25) (.reg 16),
            .setN 23 (.add (.reg 23) (.const 1))
          ])) σb σf t_br ∧
          t_br ≤ 30 * (outLen - pos) + 45 ∧
          σf.regN 24 = i ∧ σf.regN 20 = m ∧
          Inv (i + 1) (σf.writeRegN 24 (i + 1)) := by
        by_cases hdup : pos < outLen ∧ mkPt (σ.arrR 2 pos) (σ.arrR 3 pos) = curPt
        · have hcf : evalB dupC σb = false := hdup_eval.mpr hdup
          have hcur_mem : curPt ∈ readPts σ outLen := by
            rw [← hdup.2]; exact List.mem_ofFn.mpr ⟨⟨pos, hdup.1⟩, rfl⟩
          refine ⟨σb, 1 + costB dupC, .iteFalse hcf (.skip _), by omega,
            by rw [hRNb 24 (by decide)]; simp [σa, h24],
            by rw [hRNb 20 (by decide)]; simp [σa, hRN 20 (by decide) (by decide) (by decide)
              (by decide), m], ?_⟩
          refine ⟨by simp [h23b]; omega,
            by simpa [readPts, h23b, hARb] using hsorted,
            fun p ↦ by
              simp only [readPts, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
                h23b, RealRAMState.writeRegN_arrR, hARb]
              rw [show (List.ofFn fun j : Fin outLen ↦ mkPt (σ.arrR 2 j.val) (σ.arrR 3 j.val)) =
                readPts σ outLen from rfl, hmem p]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
              · rintro ⟨j, hj, rfl⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
                · exact ⟨j, hlt, rfl⟩
                · rw [heq]; exact (hmem curPt).mp hcur_mem,
            fun j hj1 hj2 ↦ by
              change σb.arrR 2 j = _ ∧ σb.arrR 3 j = _
              rw [hARb]; exact htail j (by omega) hj2,
            fun id h2 h3 ↦ by
              change σb.arrR id = _ ∧ σb.highR id = _
              rw [hARb, hHRb]; exact hAR_o id h2 h3,
            by change σb.highR 2 ≤ _; rw [hHRb]; exact hH2,
            by change σb.highR 3 ≤ _; rw [hHRb]; exact hH3,
            hANb.trans hAN, hHNb.trans hHN,
            fun r h15 h16 ↦ by change σb.regR r = _; rw [hRRb]; simp [σa, h15, h16, hRR r h15 h16],
            fun r h23 h24 h25 h26 ↦ by
              simp only [RealRAMState.writeRegN_regN_ne _ h24]
              rw [hRNb r h25]; simp [σa, h25, hRN r h23 h24 h25 h26]⟩
        · have hct : evalB dupC σb = true := by
            cases h : evalB dupC σb with
            | true => rfl
            | false => exact (hdup (hdup_eval.mp h)).elim
          have hgt_after : ∀ j, pos ≤ j → j < outLen →
              ptLexLt curPt (mkPt (σ.arrR 2 j) (σ.arrR 3 j)) := by
            intro j hj1 hj2
            have hpw := List.pairwise_iff_get.mp hsorted
            have hpos_gt : ptLexLt curPt (mkPt (σ.arrR 2 pos) (σ.arrR 3 pos)) := by
              rcases ptLexLt_trichotomy (mkPt (σ.arrR 2 pos) (σ.arrR 3 pos)) curPt with h1 | h2 | h3
              · exact (hge_at_pos (by omega) h1).elim
              · exact (hdup ⟨by omega, h2⟩).elim
              · exact h3
            rcases eq_or_lt_of_le hj1 with rfl | hlt
            · exact hpos_gt
            · have hle_j : ptLexLt (mkPt (σ.arrR 2 pos) (σ.arrR 3 pos))
                  (mkPt (σ.arrR 2 j) (σ.arrR 3 j)) := by
                have := hpw ⟨pos, by simp [readPts]; omega⟩ ⟨j, by simp [readPts]; omega⟩
                  (Fin.lt_def.mpr hlt)
                simpa [readPts] using this
              exact ptLexLt_trans hpos_gt hle_j
          -- Shift `arrR 2, 3[pos..outLen-1]` right by 1 slot:
          let σc := σb.writeRegN 26 outLen
          have he_c : Exec (b := false) (.setN 26 (.reg 23)) σb σc 2 := by
            have hv : evalN (.reg 23) σb = outLen := h23b
            dsimp only [σc]; rw [← hv]; exact .setN _ _ _
          let ShInv : RealRAMState → Prop := fun τ ↦
            pos ≤ τ.regN 26 ∧ τ.regN 26 ≤ outLen ∧
            (∀ k < τ.regN 26, τ.arrR 2 k = σ.arrR 2 k ∧ τ.arrR 3 k = σ.arrR 3 k) ∧
            (∀ k, τ.regN 26 < k → k ≤ outLen →
              τ.arrR 2 k = σ.arrR 2 (k - 1) ∧ τ.arrR 3 k = σ.arrR 3 (k - 1)) ∧
            (∀ k, outLen < k → k < m → τ.arrR 2 k = σ.arrR 2 k ∧ τ.arrR 3 k = σ.arrR 3 k) ∧
            (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → τ.arrR id = σ₀.arrR id ∧ τ.highR id = σ₀.highR id) ∧
            τ.highR 2 ≤ max (σ₀.highR 2) m ∧ τ.highR 3 ≤ max (σ₀.highR 3) m ∧
            τ.arrN = σ₀.arrN ∧ τ.highN = σ₀.highN ∧ τ.regR = σa.regR ∧
            (∀ r : Fin 32, r ≠ 26 → τ.regN r = σb.regN r)
          have hsh := exec_while_potential (b := false) (c := .nlt (.reg 25) (.reg 26))
            (body := seqList [
              .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
              .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
              .setN 26 (.sub (.reg 26) (.const 1))
            ]) ShInv (fun τ ↦ τ.regN 26 - pos) (fun τ ↦ 25 * (τ.regN 26 - pos))
            (fun τ hSh hgs ↦ by
              rcases hSh with ⟨hge_p, hle_o, hlo, hhi_s, htail_s, hAR_os, hH2s, hH3s, hANs, hHNs,
                hRRs, hRNs⟩
              have h25τ : τ.regN 25 = pos := hRNs 25 (by decide)
              have hlt_j : pos < τ.regN 26 := by simpa [evalN, h25τ] using hgs
              set j := τ.regN 26
              let τ1 := τ.writeArrR 2 j (σ.arrR 2 (j - 1))
              let τ2 := τ1.writeArrR 3 j (σ.arrR 3 (j - 1))
              let τ3 := τ2.writeRegN 26 (j - 1)
              have he_s1 : Exec (b := false)
                  (.storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1)))) τ τ1 6 := by
                have hv : evalR (.load 2 (.sub (.reg 26) (.const 1))) τ = σ.arrR 2 (j - 1) := by
                  simp [evalR, evalN, (hlo (j - 1) (by omega)).1, j]
                dsimp only [τ1]; rw [← hv]; exact .storeR _ _ _ _
              have he_s2 : Exec (b := false)
                  (.storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1)))) τ1 τ2 6 := by
                have hv : evalR (.load 3 (.sub (.reg 26) (.const 1))) τ1 = σ.arrR 3 (j - 1) := by
                  simp [evalR, evalN, τ1, (hlo (j - 1) (by omega)).2, j]
                dsimp only [τ2]; rw [← hv]; exact .storeR _ _ _ _
              have he_s3 : Exec (b := false) (.setN 26 (.sub (.reg 26) (.const 1))) τ2 τ3 4 := by
                have hv : evalN (.sub (.reg 26) (.const 1)) τ2 = j - 1 := rfl
                dsimp only [τ3]; rw [← hv]; exact .setN _ _ _
              refine ⟨τ3, 16, .seq he_s1 (.seq he_s2 he_s3), ?_, by simp [τ3]; omega, by
                have hc : costB (.nlt (.reg 25) (.reg 26)) = 3 := rfl
                simp only [τ3, RealRAMState.writeRegN_regN_self]; omega⟩
              refine ⟨by simp [τ3]; omega, by simp [τ3]; omega,
                fun k hk ↦ by
                  simp only [τ3, RealRAMState.writeRegN_regN_self] at hk
                  change τ2.arrR 2 k = _ ∧ τ2.arrR 3 k = _
                  simp only [τ2, τ1,
                    RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
                    RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ j)]
                  exact hlo k (by omega),
                fun k hk1 hk2 ↦ by
                  simp only [τ3, RealRAMState.writeRegN_regN_self] at hk1
                  change τ2.arrR 2 k = _ ∧ τ2.arrR 3 k = _
                  by_cases hkj : k = j
                  · subst hkj; simp [τ2, τ1]
                  · simp only [τ2, τ1,
                      RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
                      RealRAMState.writeArrR_arrR_ne_idx _ _ hkj]
                    exact hhi_s k (by omega) hk2,
                fun k hk1 hk2 ↦ by
                  change τ2.arrR 2 k = _ ∧ τ2.arrR 3 k = _
                  simp only [τ2, τ1,
                    RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
                    RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ j)]
                  exact htail_s k hk1 hk2,
                fun id h2 h3 ↦ by
                  change τ2.arrR id = _ ∧ τ2.highR id = _
                  simp only [τ2, τ1, RealRAMState.writeArrR_arrR_ne_id _ h3,
                    RealRAMState.writeArrR_arrR_ne_id _ h2,
                    RealRAMState.writeArrR_highR_ne _ h3, RealRAMState.writeArrR_highR_ne _ h2]
                  exact hAR_os id h2 h3,
                by change τ2.highR 2 ≤ _; simp only [τ2, τ1,
                    RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3),
                    RealRAMState.writeArrR_highR_self]
                   exact max_le hH2s (le_max_of_le_right (by omega)),
                by change τ2.highR 3 ≤ _; simp only [τ2, RealRAMState.writeArrR_highR_self]
                   exact max_le hH3s (le_max_of_le_right (by omega)),
                hANs, hHNs, hRRs, fun r hr ↦ by simp [τ3, τ2, τ1, hr, hRNs r hr]⟩)
            σc ⟨by simp [σc]; omega, by simp [σc],
              fun k _ ↦ by simp [σc, hARb], fun k hk1 hk2 ↦ by simp [σc] at hk1; omega,
              fun k _ _ ↦ by simp [σc, hARb],
              fun id h2 h3 ↦ by simp [σc, hARb, hHRb, hAR_o id h2 h3],
              by simp [σc, hHRb, hH2], by simp [σc, hHRb, hH3],
              hANb.trans hAN, hHNb.trans hHN, hRRb, fun r hr ↦ by simp [σc, hr]⟩
          obtain ⟨σd, t_sh, he_sh, hShd, hgf_sh, ht_sh⟩ := hsh
          rcases hShd with ⟨hge_pd, hle_od, hlo_d, hhi_d, htail_d, hAR_od, hH2d, hH3d, hANd, hHNd,
            hRRd, hRNd⟩
          have h25d : σd.regN 25 = pos := hRNd 25 (by decide)
          have h26_eq : σd.regN 26 = pos := by
            have : ¬ pos < σd.regN 26 := by
              have h0 := of_decide_eq_false hgf_sh
              simpa only [evalN, h25d] using h0
            omega
          let σe1 := σd.writeArrR 2 pos px
          let σe2 := σe1.writeArrR 3 pos py
          let σe := σe2.writeRegN 23 (outLen + 1)
          have he_f1 : Exec (b := false) (.storeR 2 (.reg 25) (.reg 15)) σd σe1 3 := by
            have hi : evalN (.reg 25) σd = pos := h25d
            have v1 : evalR (.reg 15) σd = px := by rw [evalR, hRRd]; simp [σa]
            have h := Exec.storeR (b := false) 2 (.reg 25) (.reg 15) σd
            rwa [hi, v1] at h
          have he_f2 : Exec (b := false) (.storeR 3 (.reg 25) (.reg 16)) σe1 σe2 3 := by
            have hi : evalN (.reg 25) σe1 = pos := h25d
            have v2 : evalR (.reg 16) σe1 = py := by
              rw [evalR]; change σd.regR 16 = py; rw [hRRd]; simp [σa]
            have h := Exec.storeR (b := false) 3 (.reg 25) (.reg 16) σe1
            rwa [hi, v2] at h
          have he_f3 : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) σe2 σe 4 := by
            have v3 : evalN (.add (.reg 23) (.const 1)) σe2 = outLen + 1 := by
              change σd.regN 23 + 1 = outLen + 1; rw [hRNd 23 (by decide), h23b]
            have h := Exec.setN (b := false) 23 (.add (.reg 23) (.const 1)) σe2
            rwa [v3] at h
          have hpt_at : ∀ k < outLen + 1,
              mkPt (σe.arrR 2 k) (σe.arrR 3 k) =
                if k < pos then mkPt (σ.arrR 2 k) (σ.arrR 3 k)
                else if k = pos then curPt
                else mkPt (σ.arrR 2 (k - 1)) (σ.arrR 3 (k - 1)) := by
            intro k hk
            split_ifs with h1 h2
            · have hne : k ≠ pos := by omega
              change mkPt (σe1.arrR 2 k) (σe2.arrR 3 k) = _
              simp only [σe2, σe1, RealRAMState.writeArrR_arrR_ne_idx _ _ hne,
                RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2)]
              rw [(hlo_d k (by omega)).1, (hlo_d k (by omega)).2]
            · subst h2; simp [σe, σe2, σe1, curPt]
            · have hne : k ≠ pos := by omega
              change mkPt (σe1.arrR 2 k) (σe2.arrR 3 k) = _
              simp only [σe2, σe1, RealRAMState.writeArrR_arrR_ne_idx _ _ hne,
                RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2)]
              rw [(hhi_d k (by omega) (by omega)).1, (hhi_d k (by omega) (by omega)).2]
          have he_br : Exec (b := false) (Stmt.ifThen dupC (seqList [
              .setN 26 (.reg 23),
              .whileLoop (.nlt (.reg 25) (.reg 26)) (seqList [
                .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
                .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
                .setN 26 (.sub (.reg 26) (.const 1))
              ]),
              .storeR 2 (.reg 25) (.reg 15),
              .storeR 3 (.reg 25) (.reg 16),
              .setN 23 (.add (.reg 23) (.const 1))
            ])) σb σe (1 + costB dupC + (2 + t_sh + 10)) := by
            simp only [seqList_cons_cons, seqList_singleton]
            have hS := Exec.ifThen_true hct
              (Exec.seq he_c (Exec.seq he_sh (Exec.seq he_f1 (Exec.seq he_f2 he_f3))))
            rwa [show 2 + (t_sh + (3 + (3 + 4))) = 2 + t_sh + 10 by omega] at hS
          have hc_sh : costB (.nlt (.reg 25) (.reg 26)) = 3 := rfl
          simp only [σc, RealRAMState.writeRegN_regN_self] at ht_sh
          refine ⟨σe, _, he_br, by omega,
            by simp only [σe, σe2, σe1,
                RealRAMState.writeRegN_regN_ne _ (by decide : (24 : Fin 32) ≠ 23),
                RealRAMState.writeArrR_regN]
               rw [hRNd 24 (by decide), hRNb 24 (by decide)]; simp [σa, h24],
            by simp only [σe, σe2, σe1,
                RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 23),
                RealRAMState.writeArrR_regN]
               rw [hRNd 20 (by decide), hRNb 20 (by decide)]
               simp [σa, hRN 20 (by decide) (by decide) (by decide) (by decide), m], ?_⟩
          refine ⟨by simp [σe]; omega, ?_, ?_, ?_, ?_, ?_, ?_, hANd, hHNd, ?_, ?_⟩
          · rw [isLexSorted_iff_pairwise, List.pairwise_iff_get]
            intro a b hab
            have hlen_e : (readPts (σe.writeRegN 24 (i + 1))
                ((σe.writeRegN 24 (i + 1)).regN 23)).length = outLen + 1 := by
              simp [readPts, σe]
            have ha_lt : a.val < outLen + 1 := hlen_e ▸ a.isLt
            have hb_lt : b.val < outLen + 1 := hlen_e ▸ b.isLt
            have hab' : a.val < b.val := hab
            have hget_a : (readPts (σe.writeRegN 24 (i + 1))
                ((σe.writeRegN 24 (i + 1)).regN 23)).get a =
                mkPt (σe.arrR 2 a.val) (σe.arrR 3 a.val) := by
              simp only [readPts, List.get_eq_getElem, List.getElem_ofFn]; rfl
            have hget_b : (readPts (σe.writeRegN 24 (i + 1))
                ((σe.writeRegN 24 (i + 1)).regN 23)).get b =
                mkPt (σe.arrR 2 b.val) (σe.arrR 3 b.val) := by
              simp only [readPts, List.get_eq_getElem, List.getElem_ofFn]; rfl
            rw [hget_a, hget_b, hpt_at a.val ha_lt, hpt_at b.val hb_lt]
            have hpw := List.pairwise_iff_get.mp hsorted
            split_ifs with h1 h2 h3 h4 h5 h6
            · simpa [readPts] using hpw ⟨a.val, by simp [readPts]; omega⟩
                ⟨b.val, by simp [readPts]; omega⟩ (Fin.lt_def.mpr hab')
            · exact hlt_before a.val h1
            · simpa [readPts] using hpw ⟨a.val, by simp [readPts]; omega⟩
                ⟨b.val - 1, by simp [readPts]; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
            · omega
            · omega
            · exact hgt_after (b.val - 1) (by omega) (by omega)
            · omega
            · omega
            · simpa [readPts] using hpw ⟨a.val - 1, by simp [readPts]; omega⟩
                ⟨b.val - 1, by simp [readPts]; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          · intro p
            simp only [readPts, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
              σe, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrR, List.mem_ofFn]
            constructor
            · rintro ⟨k, rfl⟩
              have hpk := hpt_at k.val k.isLt
              change mkPt (σe.arrR 2 k.val) (σe.arrR 3 k.val) = _ at hpk
              change ∃ j : Fin m, j.val < i + 1 ∧ mkPt (σe.arrR 2 k.val) (σe.arrR 3 k.val) = _
              rw [hpk]
              split_ifs with h1 h2
              · have := (hmem _).mp (List.mem_ofFn.mpr ⟨⟨k.val, by omega⟩, rfl⟩)
                obtain ⟨j, hj, hjeq⟩ := this; exact ⟨j, by omega, hjeq⟩
              · exact ⟨⟨i, hi_m⟩, by dsimp; omega, rfl⟩
              · have := (hmem _).mp (List.mem_ofFn.mpr ⟨⟨k.val - 1, by omega⟩, rfl⟩)
                obtain ⟨j, hj, hjeq⟩ := this; exact ⟨j, by omega, hjeq⟩
            · rintro ⟨j, hj, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · obtain ⟨k, hk⟩ := List.mem_ofFn.mp ((hmem _).mpr ⟨j, hlt, rfl⟩)
                by_cases hkp : k.val < pos
                · refine ⟨⟨k.val, by omega⟩, ?_⟩
                  have hpk := hpt_at k.val (by omega)
                  simp only [hkp, ↓reduceIte] at hpk; exact hpk.trans hk
                · refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
                  have hpk := hpt_at (k.val + 1) (by omega)
                  have h1 : ¬ k.val + 1 < pos := by omega
                  have h2 : k.val + 1 ≠ pos := by omega
                  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel] at hpk; exact hpk.trans hk
              · refine ⟨⟨pos, by omega⟩, ?_⟩
                have hpk := hpt_at pos (by omega)
                simp only [lt_irrefl, ↓reduceIte] at hpk
                change mkPt (σe.arrR 2 pos) (σe.arrR 3 pos) = _
                rw [hpk, heq]
          · intro j hj1 hj2
            change σe.arrR 2 j = _ ∧ σe.arrR 3 j = _
            have hne : j ≠ pos := by omega
            simp only [σe, σe2, σe1, RealRAMState.writeRegN_arrR,
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2),
              RealRAMState.writeArrR_arrR_ne_idx _ _ hne]
            have ⟨ha, hb⟩ := htail_d j (by omega) hj2
            rw [ha, hb]; exact htail j (by omega) hj2
          · intro id h2 h3
            change σe.arrR id = _ ∧ σe.highR id = _
            simp only [σe, σe2, σe1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_arrR_ne_id _ h3, RealRAMState.writeArrR_arrR_ne_id _ h2,
              RealRAMState.writeArrR_highR_ne _ h3, RealRAMState.writeArrR_highR_ne _ h2]
            exact hAR_od id h2 h3
          · change σe.highR 2 ≤ _
            simp only [σe, σe2, σe1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeArrR_highR_self]
            exact max_le hH2d (le_max_of_le_right (by omega))
          · change σe.highR 3 ≤ _
            simp only [σe, σe2, σe1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_self]
            exact max_le hH3d (le_max_of_le_right (by omega))
          · intro r h15 h16
            change σd.regR r = _; rw [hRRd]; simp [σa, h15, h16, hRR r h15 h16]
          · intro r h23 h24 h25 h26
            simp only [RealRAMState.writeRegN_regN_ne _ h24, σe, σe2, σe1,
              RealRAMState.writeRegN_regN_ne _ h23, RealRAMState.writeArrR_regN]
            rw [hRNd r h26, hRNb r h25]; simp [σa, h25, hRN r h23 h24 h25 h26]
      obtain ⟨σf, t_br, he_br, ht_br, h24f, h20f, hInv_next⟩ := hbranch
      have he_body : Exec (b := false) (seqList [
          .setR 15 (.load 2 (.reg 24)), .setR 16 (.load 3 (.reg 24)), .setN 25 (.const 0),
          .whileLoop scanC (.setN 25 (.add (.reg 25) (.const 1))),
          Stmt.ifThen dupC (seqList [
            .setN 26 (.reg 23),
            .whileLoop (.nlt (.reg 25) (.reg 26)) (seqList [
              .storeR 2 (.reg 26) (.load 2 (.sub (.reg 26) (.const 1))),
              .storeR 3 (.reg 26) (.load 3 (.sub (.reg 26) (.const 1))),
              .setN 26 (.sub (.reg 26) (.const 1))
            ]),
            .storeR 2 (.reg 25) (.reg 15),
            .storeR 3 (.reg 25) (.reg 16),
            .setN 23 (.add (.reg 23) (.const 1))
          ])
        ]) σ σf (8 + t_sc + t_br) := by
        simp only [seqList_cons_cons, seqList_singleton]
        have hS := Exec.seq he_a1 (Exec.seq he_a2 (Exec.seq he_a3 (Exec.seq he_sc he_br)))
        rwa [show 3 + (3 + (2 + (t_sc + t_br))) = 8 + t_sc + t_br by omega] at hS
      simp only [σa, RealRAMState.writeRegN_regN_self, Nat.sub_zero] at ht_sc
      refine ⟨σf, 8 + t_sc + t_br, he_body, by dsimp only [Biter]; omega,
        h24f, by simp [evalN, h20f, s1, m], by simp [evalN, h20f, s1, m], hInv_next⟩)
  obtain ⟨s2, t_lp, he_lp, hI2, _, ht_lp⟩ := hloop
  rcases hI2 with ⟨hlen2, hsorted2, hmem2, _, hAR2, hH2_2, hH3_2, hAN2, hHN2, hRR2, hRN2⟩
  simp only [evalN, s1,
    RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 23)] at hlen2 hmem2 ht_lp
  let s3 := s2.writeRegN 20 (s2.regN 23)
  have he3 : Exec (b := false) (.setN 20 (.reg 23)) s2 s3 2 := .setN _ _ _
  have heq_list : readPts s3 (s3.regN 20) = lexSortDedup ps := by
    apply isLexSorted_eq_of_mem_iff (by simpa [s3, readPts] using hsorted2) (lexSortDedup_sorted ps)
    intro p
    rw [mem_lexSortDedup_iff]
    change p ∈ readPts s2 (s2.regN 23) ↔ p ∈ ps
    rw [hmem2 p]
    simp only [ps, List.mem_ofFn]
    exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj.symm⟩⟩
  refine ⟨s3, 2 + (t_lp + 2), .seq he1 (.seq he_lp he3), heq_list,
    by simp only [s3, RealRAMState.writeRegN_regN_self]; exact hlen2,
    hAR2, hH2_2, hH3_2, hAN2, hHN2, hRR2,
    fun r h20 h23 h24 h25 h26 ↦ by simp [s3, h20, hRN2 r h23 h24 h25 h26], ?_⟩
  have hc0 : costN (.const 0) = 1 := rfl
  have hc1 : costN (.reg 20) = 1 := rfl
  dsimp only [Biter] at ht_lp
  rw [hc0, hc1, Nat.sub_zero] at ht_lp
  have hmul : m * (7 + 1 + (60 * m + 70)) = 60 * (m * m) + 78 * m := by ring
  dsimp only [m] at hmul ⊢
  rw [hmul] at ht_lp
  have hsq : (σ₀.regN 20 + 1) ^ 2 = σ₀.regN 20 * σ₀.regN 20 + 2 * σ₀.regN 20 + 1 := by ring
  rw [hsq]
  omega

/-! ## Section 2: `O(k)` Andrew Monotone-Chain Convex Hull (`andrewHullStmt`) -/

/-- Monotone-chain hull pass (`rev = false` for lower hull `andrewLower`, `rev = true` for upper
hull `andrewUpper`): scans lex-sorted `arrR 2, 3[0..regN 20 - 1]` and writes the resulting chain
into `arrR 6, 7[0..regN 23 - 1]`. -/
@[expose] def andrewChainStmt (rev : Bool) : Stmt false :=
  let idxE : NExpr := if rev then .sub (.sub (.reg 20) (.const 1)) (.reg 24) else .reg 24
  seqList [
    .setN 23 (.const 0),
    Stmt.forRange 24 (.const 0) (.reg 20) (seqList [
      .setR 15 (.load 2 idxE),
      .setR 16 (.load 3 idxE),
      .whileLoop (.band (.nle (.const 2) (.reg 23))
        (.rle (RExpr.cross2Expr
            (.load 6 (.sub (.reg 23) (.const 2))) (.load 7 (.sub (.reg 23) (.const 2)))
            (.load 6 (.sub (.reg 23) (.const 1))) (.load 7 (.sub (.reg 23) (.const 1)))
            (.reg 15) (.reg 16))
          (.const 0)))
        (.setN 23 (.sub (.reg 23) (.const 1))),
      .storeR 6 (.reg 23) (.reg 15),
      .storeR 7 (.reg 23) (.reg 16),
      .setN 23 (.add (.reg 23) (.const 1))
    ])
  ]

/-- Exact simulation and amortized `O(m)` step bound of `andrewChainStmt`. -/
private theorem exec_andrewChainStmt (rev : Bool) (σ₀ : RealRAMState) :
    let m := σ₀.regN 20
    let ps : List Point := List.ofFn fun i : Fin m ↦ mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val)
    let chain := if rev then andrewUpper ps else andrewLower ps
    ∃ σ' steps, Exec (andrewChainStmt rev) σ₀ σ' steps ∧
      List.ofFn (fun i : Fin (σ'.regN 23) ↦ mkPt (σ'.arrR 6 i.val) (σ'.arrR 7 i.val)) = chain ∧
      σ'.regN 23 ≤ m ∧
      (∀ id : Fin 16, id ≠ 6 → id ≠ 7 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) m ∧ σ'.highR 7 ≤ max (σ₀.highR 7) m ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 150 * m + 30 := by
  intro m ps chain
  let idxE : NExpr := if rev then .sub (.sub (.reg 20) (.const 1)) (.reg 24) else .reg 24
  have hcost_idx : costN idxE ≤ 5 := by cases rev <;> decide
  let seqPts : List Point := if rev then ps.reverse else ps
  have hseq_len : seqPts.length = m := by cases rev <;> simp [seqPts, ps]
  have hseq_get : ∀ i (hi : i < m),
      seqPts.get ⟨i, by rw [hseq_len]; exact hi⟩ =
        mkPt (σ₀.arrR 2 (if rev then m - 1 - i else i))
             (σ₀.arrR 3 (if rev then m - 1 - i else i)) := by
    intro i hi
    cases rev with
    | false => simp [seqPts, ps]
    | true =>
      simp only [seqPts, ↓reduceIte, List.get_eq_getElem, List.getElem_reverse]
      simp [ps]
  let popC : BExpr := .band (.nle (.const 2) (.reg 23))
    (.rle (RExpr.cross2Expr
        (.load 6 (.sub (.reg 23) (.const 2))) (.load 7 (.sub (.reg 23) (.const 2)))
        (.load 6 (.sub (.reg 23) (.const 1))) (.load 7 (.sub (.reg 23) (.const 1)))
        (.reg 15) (.reg 16))
      (.const 0))
  have hpop_cost : costB popC = 39 := rfl
  let stkList : RealRAMState → List Point := fun σ ↦
    (List.ofFn fun j : Fin (σ.regN 23) ↦ mkPt (σ.arrR 6 j.val) (σ.arrR 7 j.val)).reverse
  have hstk_cons : ∀ σ (hpos : 0 < σ.regN 23),
      stkList σ = mkPt (σ.arrR 6 (σ.regN 23 - 1)) (σ.arrR 7 (σ.regN 23 - 1)) ::
        stkList (σ.writeRegN 23 (σ.regN 23 - 1)) := by
    intro σ hpos
    set L := σ.regN 23
    have h1 : (List.ofFn fun j : Fin L ↦ mkPt (σ.arrR 6 j.val) (σ.arrR 7 j.val)) =
        (List.ofFn fun j : Fin (L - 1) ↦ mkPt (σ.arrR 6 j.val) (σ.arrR 7 j.val)) ++
          [mkPt (σ.arrR 6 (L - 1)) (σ.arrR 7 (L - 1))] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk1
        by_cases hk : k < L - 1
        · rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
          simp only [List.getElem_ofFn]
        · have hkeq : k = L - 1 := by omega
          rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
          simp [hkeq]
    simp only [stkList, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrR, Fin.val_cast]
    change (List.ofFn fun j : Fin L ↦ _).reverse = _
    rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]
  let s1 := (σ₀.writeRegN 23 0).writeRegN 24 0
  let WInv : RealRAMState → Prop := fun σ ↦
    σ.regN 24 ≤ m ∧ σ.regN 23 ≤ σ.regN 24 ∧
    stkList σ = (seqPts.take (σ.regN 24)).foldl hullPushCCW [] ∧
    (∀ id : Fin 16, id ≠ 6 → id ≠ 7 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 6 ≤ max (σ₀.highR 6) m ∧ σ.highR 7 ≤ max (σ₀.highR 7) m ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
  have hw := exec_while_potential (b := false) (c := .nlt (.reg 24) (.reg 20))
    (body := .seq (seqList [
      .setR 15 (.load 2 idxE),
      .setR 16 (.load 3 idxE),
      .whileLoop popC (.setN 23 (.sub (.reg 23) (.const 1))),
      .storeR 6 (.reg 23) (.reg 15),
      .storeR 7 (.reg 23) (.reg 16),
      .setN 23 (.add (.reg 23) (.const 1))
    ]) (.setN 24 (.add (.reg 24) (.const 1))))
    WInv (fun σ ↦ m - σ.regN 24) (fun σ ↦ 45 * σ.regN 23 + 145 * (m - σ.regN 24))
    (fun σ hW hg ↦ by
      rcases hW with ⟨hi_le, hlen_le, hstk_eq, hAR_o, hH6, hH7, hAN, hHN, hRR, hRN⟩
      have h20 : σ.regN 20 = m := hRN 20 (by decide) (by decide)
      have hi_lt : σ.regN 24 < m := by
        have h0 := of_decide_eq_true hg
        simpa only [evalN, h20] using h0
      set i := σ.regN 24
      set p := seqPts.get ⟨i, by rw [hseq_len]; exact hi_lt⟩
      have hp_eq : p = mkPt (σ₀.arrR 2 (if rev then m - 1 - i else i))
          (σ₀.arrR 3 (if rev then m - 1 - i else i)) := hseq_get i hi_lt
      have heval_idx : evalN idxE σ = if rev then m - 1 - i else i := by
        cases rev <;> simp [idxE, evalN, h20, i]
      let σa := (σ.writeRegR 15 (p 0)).writeRegR 16 (p 1)
      have he_a1 : Exec (b := false) (.setR 15 (.load 2 idxE)) σ (σ.writeRegR 15 (p 0))
          (1 + (1 + costN idxE)) := by
        have v1 : evalR (.load 2 idxE) σ = p 0 := by
          simp [evalR, heval_idx, (hAR_o 2 (by decide) (by decide)).1, hp_eq]
        have h := Exec.setR (b := false) 15 (.load 2 idxE) σ
        rwa [v1] at h
      have he_a2 : Exec (b := false) (.setR 16 (.load 3 idxE)) (σ.writeRegR 15 (p 0)) σa
          (1 + (1 + costN idxE)) := by
        have heval_idx2 : evalN idxE (σ.writeRegR 15 (p 0)) = if rev then m - 1 - i else i := by
          cases rev <;> simp [idxE, evalN, h20, i]
        have v2 : evalR (.load 3 idxE) (σ.writeRegR 15 (p 0)) = p 1 := by
          rw [evalR, heval_idx2]
          change σ.arrR 3 _ = p 1
          rw [(hAR_o 3 (by decide) (by decide)).1, hp_eq]; rfl
        have h := Exec.setR (b := false) 16 (.load 3 idxE) (σ.writeRegR 15 (p 0))
        rwa [v2] at h
      -- Inner pop loop matching `hullPushCCW`:
      let PopInv : RealRAMState → Prop := fun τ ↦
        τ.arrR = σ.arrR ∧ τ.highR = σ.highR ∧ τ.arrN = σ.arrN ∧ τ.highN = σ.highN ∧
        τ.regR = σa.regR ∧ (∀ r : Fin 32, r ≠ 23 → τ.regN r = σ.regN r) ∧
        τ.regN 23 ≤ σ.regN 23 ∧
        hullPushCCW (stkList τ) p = hullPushCCW (stkList σ) p
      have hpop := exec_while_potential (b := false) (c := popC)
        (body := .setN 23 (.sub (.reg 23) (.const 1)))
        PopInv (fun τ ↦ τ.regN 23) (fun τ ↦ 45 * τ.regN 23) (fun τ hP hcg ↦ by
        rcases hP with ⟨hARτ, hHRτ, hANτ, hHNτ, hRRτ, hRNτ, hleτ, hpush_eq⟩
        set L := τ.regN 23
        have hcond : 2 ≤ L ∧
            cross2 (mkPt (σ.arrR 6 (L - 2)) (σ.arrR 7 (L - 2)))
                   (mkPt (σ.arrR 6 (L - 1)) (σ.arrR 7 (L - 1))) p ≤ 0 := by
          simp only [popC, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2, hARτ, hRRτ,
            σa,
            RealRAMState.writeRegR_regR_self,
            RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16),
            Bool.and_eq_true] at hcg
          have hp_mk : mkPt (p 0) (p 1) = p := point_ext (by simp) (by simp)
          have h2 := of_decide_eq_true hcg.2
          rw [hp_mk] at h2
          exact ⟨of_decide_eq_true hcg.1, h2⟩
        let τ1 := τ.writeRegN 23 (L - 1)
        have hstep_stk : stkList τ = mkPt (σ.arrR 6 (L - 1)) (σ.arrR 7 (L - 1)) ::
            mkPt (σ.arrR 6 (L - 2)) (σ.arrR 7 (L - 2)) ::
            stkList (τ1.writeRegN 23 (L - 2)) := by
          have h1 := hstk_cons τ (by omega)
          have h2 := hstk_cons τ1 (by simp [τ1]; omega)
          simp only [τ1, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrR,
            hARτ] at h1 h2 ⊢
          have hsub : L - 1 - 1 = L - 2 := by omega
          rw [h1, h2, hsub]
        have hstk_τ1 : stkList τ1 = mkPt (σ.arrR 6 (L - 2)) (σ.arrR 7 (L - 2)) ::
            stkList (τ1.writeRegN 23 (L - 2)) := by
          have h2 := hstk_cons τ1 (by simp [τ1]; omega)
          simp only [τ1, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrR,
            hARτ] at h2 ⊢
          have hsub : L - 1 - 1 = L - 2 := by omega
          rwa [hsub] at h2
        have hpush_step : hullPushCCW (stkList τ1) p = hullPushCCW (stkList τ) p := by
          rw [hstep_stk, hstk_τ1, hullPushCCW_cons_cons]; simp [hcond.2]
        refine ⟨τ1, 4, .setN _ _ _,
          ⟨hARτ, hHRτ, hANτ, hHNτ, hRRτ, fun r hr ↦ by simp [τ1, hr, hRNτ r hr],
            by simp [τ1]; omega, hpush_step.trans hpush_eq⟩,
          by simp [τ1]; omega, by simp [τ1, hpop_cost]; omega⟩)
        σa ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, le_refl _, rfl⟩
      obtain ⟨σb, t_p, he_p, hPb, hgf_p, ht_p⟩ := hpop
      rcases hPb with ⟨hARb, hHRb, hANb, hHNb, hRRb, hRNb, hle_b, hpush_b⟩
      set L1 := σb.regN 23
      have hpush_done : hullPushCCW (stkList σb) p = p :: stkList σb := by
        cases hL1 : L1 with
        | zero =>
          have : stkList σb = [] := by simp [stkList, L1] at *; simp [hL1]
          rw [this]; rfl
        | succ L1' =>
          cases hL1' : L1' with
          | zero =>
            have h1 := hstk_cons σb (by omega)
            have hnil : stkList (σb.writeRegN 23 (σb.regN 23 - 1)) = [] := by
              simp [stkList, show σb.regN 23 - 1 = 0 by omega]
            rw [h1, hnil]; rfl
          | succ L1'' =>
            have hge2 : 2 ≤ L1 := by omega
            have hnot_le : ¬ cross2 (mkPt (σ.arrR 6 (L1 - 2)) (σ.arrR 7 (L1 - 2)))
                (mkPt (σ.arrR 6 (L1 - 1)) (σ.arrR 7 (L1 - 1))) p ≤ 0 := by
              intro hle_c
              have ht : evalB popC σb = true := by
                simp only [popC, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2, hARb,
                  hRRb, σa,
                  RealRAMState.writeRegR_regR_self,
                  RealRAMState.writeRegR_regR_ne _ (by decide : (15 : Fin 32) ≠ 16),
                  Bool.and_eq_true]
                have hp_mk : mkPt (p 0) (p 1) = p := point_ext (by simp) (by simp)
                exact ⟨decide_eq_true hge2, decide_eq_true (by rwa [hp_mk])⟩
              rw [ht] at hgf_p; exact Bool.noConfusion hgf_p
            have h1 := hstk_cons σb (by omega)
            have h2 := hstk_cons (σb.writeRegN 23 (L1 - 1)) (by simp; omega)
            have hsub : L1 - 1 - 1 = L1 - 2 := by omega
            simp only [RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrR, hARb] at h1 h2
            rw [hsub] at h2
            rw [h1, h2, hullPushCCW_cons_cons]
            dsimp only [L1] at hnot_le ⊢
            simp only [hnot_le, ↓reduceIte]
      let σc1 := σb.writeArrR 6 L1 (p 0)
      let σc2 := σc1.writeArrR 7 L1 (p 1)
      let σc3 := σc2.writeRegN 23 (L1 + 1)
      let σc := σc3.writeRegN 24 (i + 1)
      have he_es1 : Exec (b := false) (.storeR 6 (.reg 23) (.reg 15)) σb σc1 3 := by
        have v1 : evalR (.reg 15) σb = p 0 := by rw [evalR, hRRb]; simp [σa]
        have h := Exec.storeR (b := false) 6 (.reg 23) (.reg 15) σb
        rwa [v1] at h
      have he_es2 : Exec (b := false) (.storeR 7 (.reg 23) (.reg 16)) σc1 σc2 3 := by
        have v2 : evalR (.reg 16) σc1 = p 1 := by
          change σb.regR 16 = p 1; rw [hRRb]; simp [σa]
        have h := Exec.storeR (b := false) 7 (.reg 23) (.reg 16) σc1
        rwa [v2] at h
      have he_es3 : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) σc2 σc3 4 :=
        .setN _ _ _
      have he_ee2 : Exec (b := false) (.setN 24 (.add (.reg 24) (.const 1))) σc3 σc 4 := by
        have v3 : evalN (.add (.reg 24) (.const 1)) σc3 = i + 1 := by
          change σb.regN 24 + 1 = i + 1; rw [hRNb 24 (by decide)]
        have h := Exec.setN (b := false) 24 (.add (.reg 24) (.const 1)) σc3
        rwa [v3] at h
      have hstk_c : stkList σc = p :: stkList σb := by
        have h1 := hstk_cons σc (by simp [σc, σc3])
        have hlast : mkPt (σc.arrR 6 (σc.regN 23 - 1)) (σc.arrR 7 (σc.regN 23 - 1)) = p := by
          simp only [σc, σc3, σc2, σc1,
            RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
            RealRAMState.writeRegN_regN_self, Nat.add_sub_cancel, RealRAMState.writeRegN_arrR,
            RealRAMState.writeArrR_arrR_ne_id _ (by decide : (6 : Fin 16) ≠ 7),
            RealRAMState.writeArrR_arrR_self]
          exact point_ext (by simp) (by simp)
        have hprev : stkList (σc.writeRegN 23 (σc.regN 23 - 1)) = stkList σb := by
          simp only [stkList, σc, σc3, σc2, σc1, RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
            Nat.add_sub_cancel, RealRAMState.writeRegN_arrR, Fin.val_cast]
          congr 1
          apply List.ext_getElem
          · simp only [List.length_ofFn]; rfl
          · intro k hk _
            simp only [List.length_ofFn] at hk
            simp only [List.getElem_ofFn,
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (6 : Fin 16) ≠ 7),
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (7 : Fin 16) ≠ 6),
              RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ L1)]
        rw [h1, hlast, hprev]
      have htake_succ : seqPts.take (i + 1) = seqPts.take i ++ [p] := by
        rw [List.take_succ_eq_append_getElem (by rw [hseq_len]; exact hi_lt)]; rfl
      have hbody : Exec (b := false) (.seq (seqList [
          .setR 15 (.load 2 idxE), .setR 16 (.load 3 idxE),
          .whileLoop popC (.setN 23 (.sub (.reg 23) (.const 1))),
          .storeR 6 (.reg 23) (.reg 15), .storeR 7 (.reg 23) (.reg 16),
          .setN 23 (.add (.reg 23) (.const 1))
        ]) (.setN 24 (.add (.reg 24) (.const 1)))) σ σc
        ((1 + (1 + costN idxE)) + (1 + (1 + costN idxE)) + t_p + 14) := by
        simp only [seqList_cons_cons, seqList_singleton]
        have hS := Exec.seq (Exec.seq he_a1 (Exec.seq he_a2 (Exec.seq he_p
          (Exec.seq he_es1 (Exec.seq he_es2 he_es3))))) he_ee2
        rwa [show ((1 + (1 + costN idxE)) + ((1 + (1 + costN idxE)) +
            (t_p + (3 + (3 + 4))))) + 4 =
          (1 + (1 + costN idxE)) + (1 + (1 + costN idxE)) + t_p + 14 by omega] at hS
      refine ⟨σc, _, hbody, ?_, by simp [σc, σc3]; omega, ?_⟩
      · refine ⟨by simp [σc, σc3]; omega, by simp [σc, σc3]; omega, ?_,
          fun id h6 h7 ↦ by
            simp only [σc, σc3, σc2, σc1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_arrR_ne_id _ h7, RealRAMState.writeArrR_arrR_ne_id _ h6,
              RealRAMState.writeArrR_highR_ne _ h7, RealRAMState.writeArrR_highR_ne _ h6,
              hARb, hHRb]
            exact hAR_o id h6 h7,
          by simp only [σc, σc3, σc2, σc1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ (by decide : (6 : Fin 16) ≠ 7),
              RealRAMState.writeArrR_highR_self, hHRb]
             exact max_le hH6 (le_max_of_le_right (by omega)),
          by simp only [σc, σc3, σc2, σc1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ (by decide : (7 : Fin 16) ≠ 6),
              RealRAMState.writeArrR_highR_self, hHRb]
             exact max_le hH7 (le_max_of_le_right (by omega)),
          hANb.trans hAN, hHNb.trans hHN,
          fun r h15 h16 ↦ by
            change σb.regR r = _; rw [hRRb]; simp [σa, h15, h16, hRR r h15 h16],
          fun r h23 h24 ↦ by
            simp only [σc, σc3, σc2, σc1, RealRAMState.writeRegN_regN_ne _ h24,
              RealRAMState.writeRegN_regN_ne _ h23, RealRAMState.writeArrR_regN]
            rw [hRNb r h23]; exact hRN r h23 h24⟩
        simp only [σc, RealRAMState.writeRegN_regN_self]
        rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hstk_eq,
          ← hpush_b, hpush_done, ← hstk_c]
      · have hc : costB (.nlt (.reg 24) (.reg 20)) = 3 := rfl
        have h23a : σa.regN 23 = σ.regN 23 := rfl
        simp only [σc, σc3, σc2, σc1, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24)]
        have hdiff : m - i = (m - (i + 1)) + 1 := by omega
        rw [hpop_cost, h23a] at ht_p
        omega)
    s1 ⟨Nat.zero_le _, by simp [s1], by simp [s1, stkList],
      fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _, rfl, rfl,
      fun _ _ _ ↦ rfl, fun r h23 h24 ↦ by simp [s1, h23, h24]⟩
  obtain ⟨s2, t_w, he_w, hW2, hgf, ht_w⟩ := hw
  rcases hW2 with ⟨hi_le, hlen_le, hstk_eq, hAR_o, hH6, hH7, hAN, hHN, hRR, hRN⟩
  have h24_eq : s2.regN 24 = m := by
    have h20 : s2.regN 20 = m := hRN 20 (by decide) (by decide)
    have : ¬ s2.regN 24 < m := by simpa [evalN, h20] using hgf
    omega
  have hchain_eq : List.ofFn (fun i : Fin (s2.regN 23) ↦ mkPt (s2.arrR 6 i.val) (s2.arrR 7 i.val)) =
      chain := by
    have hrev := congrArg List.reverse hstk_eq
    simp only [stkList, List.reverse_reverse, h24_eq] at hrev
    rw [hrev, show seqPts.take m = seqPts by rw [← hseq_len]; exact List.take_length]
    cases rev <;> rfl
  have he_full : Exec (andrewChainStmt rev) σ₀ s2 (4 + t_w) := by
    unfold andrewChainStmt
    simp only [seqList_cons_cons, seqList_singleton]
    have e1 : Exec (b := false) (.setN 23 (.const 0)) σ₀ (σ₀.writeRegN 23 0) 2 := .setN _ _ _
    have e2 : Exec (b := false) (.setN 24 (.const 0)) (σ₀.writeRegN 23 0) s1 2 := .setN _ _ _
    have hS := Exec.seq e1 (Exec.forRange_intro e2 he_w)
    rwa [show 2 + (2 + t_w) = 4 + t_w by omega] at hS
  have hc : costB (.nlt (.reg 24) (.reg 20)) = 3 := rfl
  simp only [s1, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24), Nat.sub_zero] at ht_w
  exact ⟨s2, 4 + t_w, he_full, hchain_eq, by omega, hAR_o, hH6, hH7, hAN, hHN, hRR, hRN, by omega⟩

/-- Full `O(k)` Andrew monotone-chain convex hull: given strictly lex-sorted points
`ps = arrR 2, 3[0..regN 20 - 1]`, writes `ws = andrewHull ps` into `arrR 4, 5[0..regN 21 - 1]`.
Touches ONLY `arrR 4..7`, `regN 21, 23..26`, `regR 15, 16`. -/
@[expose] def andrewHullStmt : Stmt false :=
  .ite (.nle (.reg 20) (.const 1))
    (seqList [
      Stmt.forRange 24 (.const 0) (.reg 20) (seqList [
        .storeR 4 (.reg 24) (.load 2 (.reg 24)),
        .storeR 5 (.reg 24) (.load 3 (.reg 24))
      ]),
      .setN 21 (.reg 20)
    ])
    (seqList [
      andrewChainStmt false,
      .setN 25 (.sub (.reg 23) (.const 1)),
      Stmt.forRange 24 (.const 0) (.reg 25) (seqList [
        .storeR 4 (.reg 24) (.load 6 (.reg 24)),
        .storeR 5 (.reg 24) (.load 7 (.reg 24))
      ]),
      .setN 21 (.reg 25),
      andrewChainStmt true,
      .setN 25 (.sub (.reg 23) (.const 1)),
      Stmt.forRange 24 (.const 0) (.reg 25) (seqList [
        .storeR 4 (.add (.reg 21) (.reg 24)) (.load 6 (.reg 24)),
        .storeR 5 (.add (.reg 21) (.reg 24)) (.load 7 (.reg 24))
      ]),
      .setN 21 (.add (.reg 21) (.reg 25))
    ])

/-- Correctness, frame preservation, and `O(m)` step bound of `andrewHullStmt`. -/
theorem exec_andrewHullStmt (σ₀ : RealRAMState)
    (hlex : IsLexSorted (List.ofFn fun i : Fin (σ₀.regN 20) ↦
      mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val))) :
    let m := σ₀.regN 20
    let ps : List Point := List.ofFn fun i : Fin m ↦ mkPt (σ₀.arrR 2 i.val) (σ₀.arrR 3 i.val)
    ∃ σ' steps, Exec andrewHullStmt σ₀ σ' steps ∧
      List.ofFn (fun i : Fin (σ'.regN 21) ↦ mkPt (σ'.arrR 4 i.val) (σ'.arrR 5 i.val)) =
        andrewHull ps ∧
      σ'.regN 21 ≤ m ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 4 ≤ max (σ₀.highR 4) m ∧ σ'.highR 5 ≤ max (σ₀.highR 5) m ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) m ∧ σ'.highR 7 ≤ max (σ₀.highR 7) m ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → r ≠ 16 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 21 → r ≠ 23 → r ≠ 24 → r ≠ 25 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 400 * m + 140 := by
  intro m ps
  by_cases hm1 : m ≤ 1
  · have hct : evalB (.nle (.reg 20) (.const 1)) σ₀ = true := by simp [evalN, hm1, m]
    have hps_eq : andrewHull ps = ps := andrewHull_of_length_le_one (by simpa [ps] using hm1)
    let InvC : ℕ → RealRAMState → Prop := fun j σ ↦
      (∀ k < j, σ.arrR 4 k = σ₀.arrR 2 k ∧ σ.arrR 5 k = σ₀.arrR 3 k) ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
      σ.highR 4 ≤ max (σ₀.highR 4) m ∧ σ.highR 5 ≤ max (σ₀.highR 5) m ∧
      σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧ σ.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 24 → σ.regN r = σ₀.regN r)
    have hcp := exec_forRange (b := false) (r := 24) (lo := .const 0) (hi := .reg 20)
      (body := seqList [.storeR 4 (.reg 24) (.load 2 (.reg 24)),
        .storeR 5 (.reg 24) (.load 3 (.reg 24))])
      InvC 10 σ₀ (by simp [evalN]) (by simp [evalN])
      ⟨fun k hk ↦ by simp [evalN] at hk, fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _,
        rfl, rfl, rfl, fun r hr ↦ by simp [hr]⟩
      (fun j σ _ hj h24 hhi hI ↦ by
        rcases hI with ⟨hprev, hAR_o, hH4, hH5, hAN, hHN, hRR, hRN⟩
        have hj_m : j < m := by simpa [evalN, m] using hj
        let σ1a := σ.writeArrR 4 j (σ₀.arrR 2 j)
        let σ1 := σ1a.writeArrR 5 j (σ₀.arrR 3 j)
        have he1 : Exec (b := false) (seqList [.storeR 4 (.reg 24) (.load 2 (.reg 24)),
            .storeR 5 (.reg 24) (.load 3 (.reg 24))]) σ σ1 8 := by
          have v1 : evalR (.load 2 (.reg 24)) σ = σ₀.arrR 2 j := by
            simp [evalR, evalN, h24, (hAR_o 2 (by decide) (by decide)).1]
          have v2 : evalR (.load 3 (.reg 24)) σ1a = σ₀.arrR 3 j := by
            simp [evalR, evalN, σ1a, h24, (hAR_o 3 (by decide) (by decide)).1]
          have e1 : Exec (b := false) (.storeR 4 (.reg 24) (.load 2 (.reg 24))) σ σ1a 4 := by
            have hi : evalN (.reg 24) σ = j := h24
            have h := Exec.storeR (b := false) 4 (.reg 24) (.load 2 (.reg 24)) σ
            rwa [hi, v1] at h
          have e2 : Exec (b := false) (.storeR 5 (.reg 24) (.load 3 (.reg 24))) σ1a σ1 4 := by
            have hi : evalN (.reg 24) σ1a = j := h24
            have h := Exec.storeR (b := false) 5 (.reg 24) (.load 3 (.reg 24)) σ1a
            rwa [hi, v2] at h
          exact .seq e1 e2
        refine ⟨σ1, 8, he1, by omega, h24, by simp [evalN, σ1, σ1a, hRN 20 (by decide)],
          by simp [evalN, σ1, σ1a, hRN 20 (by decide)],
          ⟨fun k hk ↦ by
              change σ1.arrR 4 k = _ ∧ σ1.arrR 5 k = _
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · simp only [σ1, σ1a,
                  RealRAMState.writeArrR_arrR_ne_id _ (by decide : (4 : Fin 16) ≠ 5),
                  RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ j)]
                exact hprev k hlt
              · simp [σ1, σ1a],
            fun id h4 h5 ↦ by
              change σ1.arrR id = _ ∧ σ1.highR id = _
              simp only [σ1, σ1a, RealRAMState.writeArrR_arrR_ne_id _ h5,
                RealRAMState.writeArrR_arrR_ne_id _ h4, RealRAMState.writeArrR_highR_ne _ h5,
                RealRAMState.writeArrR_highR_ne _ h4]
              exact hAR_o id h4 h5,
            by change σ1.highR 4 ≤ _; simp only [σ1, σ1a,
                RealRAMState.writeArrR_highR_ne _ (by decide : (4 : Fin 16) ≠ 5),
                RealRAMState.writeArrR_highR_self]
               exact max_le hH4 (le_max_of_le_right (by omega)),
            by change σ1.highR 5 ≤ _; simp only [σ1, σ1a, RealRAMState.writeArrR_highR_self]
               exact max_le hH5 (le_max_of_le_right (by omega)),
            hAN, hHN, hRR, fun r hr ↦ by simp [σ1, σ1a, hr, hRN r hr]⟩⟩)
    obtain ⟨s1, t1, he1, hI1, _, ht1⟩ := hcp
    rcases hI1 with ⟨hcp1, hAR1, hH4_1, hH5_1, hAN1, hHN1, hRR1, hRN1⟩
    let s2 := s1.writeRegN 21 m
    have he2 : Exec (b := false) (.setN 21 (.reg 20)) s1 s2 2 := by
      have hv : evalN (.reg 20) s1 = m := hRN1 20 (by decide)
      dsimp only [s2]; rw [← hv]; exact .setN _ _ _
    refine ⟨s2, _, .iteTrue hct (.seq he1 he2), ?_, by simp [s2],
      fun id h4 h5 _ _ ↦ hAR1 id h4 h5, hH4_1, hH5_1,
      (hAR1 6 (by decide) (by decide)).2 ▸ le_max_left _ _,
      (hAR1 7 (by decide) (by decide)).2 ▸ le_max_left _ _,
      hAN1, hHN1, fun r _ _ ↦ by change s1.regR r = _; rw [hRR1],
      fun r h21 _ h24 _ ↦ by simp [s2, h21, hRN1 r h24], ?_⟩
    · rw [hps_eq]
      apply List.ext_getElem
      · simp [s2, ps]
      · intro k hk _
        simp only [s2, ps, RealRAMState.writeRegN_arrR, List.getElem_ofFn]
        have hk' : k < evalN (.reg 20) σ₀ := by simpa [s2, evalN, m] using hk
        rw [(hcp1 k hk').1, (hcp1 k hk').2]
    · have hc : costB (.nle (.reg 20) (.const 1)) = 3 := rfl
      have hc0 : costN (.const 0) = 1 := rfl
      have hc1 : costN (.reg 20) = 1 := rfl
      simp only [evalN, hc0, hc1, Nat.sub_zero] at ht1
      dsimp only [m] at *; omega
  · have hcf : evalB (.nle (.reg 20) (.const 1)) σ₀ = false := by simp [evalN, hm1, m]
    have hdef : andrewHull ps = (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast :=
      andrewHull_of_two_le (by simp [ps]; omega)
    have hlen_hull : (andrewHull ps).length ≤ m := by
      have := andrewHull_length_le hlex; simpa [ps] using this
    -- Step 1: Lower chain into `arrR 6, 7`.
    obtain ⟨s1, t1, he1, hL_eq, hL_le, hAR1, hH6_1, hH7_1, hAN1, hHN1, hRR1, hRN1, ht1⟩ :=
      exec_andrewChainStmt false σ₀
    simp only [Bool.false_eq_true, ↓reduceIte] at hL_eq
    set lenL := s1.regN 23
    have hL_len_eq : lenL = (andrewLower ps).length := by
      have := congrArg List.length hL_eq; simpa using this
    let s2 := s1.writeRegN 25 (lenL - 1)
    have he2 : Exec (b := false) (.setN 25 (.sub (.reg 23) (.const 1))) s1 s2 4 := .setN _ _ _
    -- Step 2: Copy `arrR 6, 7[0..lenL-2]` into `arrR 4, 5[0..lenL-2]`.
    let InvC1 : ℕ → RealRAMState → Prop := fun j σ ↦
      (∀ k < j, σ.arrR 4 k = s1.arrR 6 k ∧ σ.arrR 5 k = s1.arrR 7 k) ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ.arrR id = s1.arrR id ∧ σ.highR id = s1.highR id) ∧
      σ.highR 4 ≤ max (σ₀.highR 4) m ∧ σ.highR 5 ≤ max (σ₀.highR 5) m ∧
      σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧ σ.regR = s1.regR ∧
      (∀ r : Fin 32, r ≠ 24 → σ.regN r = s2.regN r)
    have hcp1 := exec_forRange (b := false) (r := 24) (lo := .const 0) (hi := .reg 25)
      (body := seqList [.storeR 4 (.reg 24) (.load 6 (.reg 24)),
        .storeR 5 (.reg 24) (.load 7 (.reg 24))])
      InvC1 10 s2 (by simp [evalN, s2]) (by simp [evalN, s2])
      ⟨fun k hk ↦ by simp [evalN] at hk, fun _ _ _ ↦ ⟨rfl, rfl⟩,
        (hAR1 4 (by decide) (by decide)).2 ▸ le_max_left _ _,
        (hAR1 5 (by decide) (by decide)).2 ▸ le_max_left _ _,
        hAN1, hHN1, rfl, fun r hr ↦ by simp [hr]⟩
      (fun j σ _ hj h24 _ hI ↦ by
        rcases hI with ⟨hprev, hAR_o, hH4, hH5, hAN, hHN, hRR, hRN⟩
        have hj_lt : j < lenL - 1 := by simpa [evalN, s2] using hj
        let σ1a := σ.writeArrR 4 j (s1.arrR 6 j)
        let σ1 := σ1a.writeArrR 5 j (s1.arrR 7 j)
        have he_s : Exec (b := false) (seqList [.storeR 4 (.reg 24) (.load 6 (.reg 24)),
            .storeR 5 (.reg 24) (.load 7 (.reg 24))]) σ σ1 8 := by
          have v1 : evalR (.load 6 (.reg 24)) σ = s1.arrR 6 j := by
            simp [evalR, evalN, h24, (hAR_o 6 (by decide) (by decide)).1]
          have v2 : evalR (.load 7 (.reg 24)) σ1a = s1.arrR 7 j := by
            simp [evalR, evalN, σ1a, h24, (hAR_o 7 (by decide) (by decide)).1]
          have e1 : Exec (b := false) (.storeR 4 (.reg 24) (.load 6 (.reg 24))) σ σ1a 4 := by
            have hi : evalN (.reg 24) σ = j := h24
            have h := Exec.storeR (b := false) 4 (.reg 24) (.load 6 (.reg 24)) σ
            rwa [hi, v1] at h
          have e2 : Exec (b := false) (.storeR 5 (.reg 24) (.load 7 (.reg 24))) σ1a σ1 4 := by
            have hi : evalN (.reg 24) σ1a = j := h24
            have h := Exec.storeR (b := false) 5 (.reg 24) (.load 7 (.reg 24)) σ1a
            rwa [hi, v2] at h
          exact .seq e1 e2
        refine ⟨σ1, 8, he_s, by omega, h24, by simp [evalN, σ1, σ1a, hRN 25 (by decide)],
          by simp [evalN, σ1, σ1a, hRN 25 (by decide)],
          ⟨fun k hk ↦ by
              change σ1.arrR 4 k = _ ∧ σ1.arrR 5 k = _
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · simp only [σ1, σ1a,
                  RealRAMState.writeArrR_arrR_ne_id _ (by decide : (4 : Fin 16) ≠ 5),
                  RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ j)]
                exact hprev k hlt
              · simp [σ1, σ1a],
            fun id h4 h5 ↦ by
              change σ1.arrR id = _ ∧ σ1.highR id = _
              simp only [σ1, σ1a, RealRAMState.writeArrR_arrR_ne_id _ h5,
                RealRAMState.writeArrR_arrR_ne_id _ h4, RealRAMState.writeArrR_highR_ne _ h5,
                RealRAMState.writeArrR_highR_ne _ h4]
              exact hAR_o id h4 h5,
            by change σ1.highR 4 ≤ _; simp only [σ1, σ1a,
                RealRAMState.writeArrR_highR_ne _ (by decide : (4 : Fin 16) ≠ 5),
                RealRAMState.writeArrR_highR_self]
               exact max_le hH4 (le_max_of_le_right (by omega)),
            by change σ1.highR 5 ≤ _; simp only [σ1, σ1a, RealRAMState.writeArrR_highR_self]
               exact max_le hH5 (le_max_of_le_right (by omega)),
            hAN, hHN, hRR, fun r hr ↦ by simp [σ1, σ1a, hr, hRN r hr]⟩⟩)
    obtain ⟨s3, t3, he3, hI3, _, ht3⟩ := hcp1
    rcases hI3 with ⟨hcp3, hAR3, hH4_3, hH5_3, hAN3, hHN3, hRR3, hRN3⟩
    let s4 := s3.writeRegN 21 (lenL - 1)
    have he4 : Exec (b := false) (.setN 21 (.reg 25)) s3 s4 2 := by
      have hv : evalN (.reg 25) s3 = lenL - 1 := by
        change s3.regN 25 = _; rw [hRN3 25 (by decide)]; simp [s2]
      dsimp only [s4]; rw [← hv]; exact .setN _ _ _
    -- Step 3: Upper chain into `arrR 6, 7`.
    have h20_4 : s4.regN 20 = m := by
      simp only [s4, RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 21)]
      rw [hRN3 20 (by decide)]; simp [s2, hRN1 20 (by decide) (by decide), m]
    have hps_4 : List.ofFn (fun i : Fin (s4.regN 20) ↦ mkPt (s4.arrR 2 i.val) (s4.arrR 3 i.val)) =
        ps := by
      apply List.ext_getElem
      · simp [h20_4, ps]
      · intro k hk _
        simp only [ps, List.getElem_ofFn]
        have h2_eq : s4.arrR 2 = σ₀.arrR 2 := by
          change s3.arrR 2 = _
          rw [(hAR3 2 (by decide) (by decide)).1, (hAR1 2 (by decide) (by decide)).1]
        have h3_eq : s4.arrR 3 = σ₀.arrR 3 := by
          change s3.arrR 3 = _
          rw [(hAR3 3 (by decide) (by decide)).1, (hAR1 3 (by decide) (by decide)).1]
        rw [h2_eq, h3_eq]
    obtain ⟨s5, t5, he5, hU_eq, hU_le, hAR5, hH6_5, hH7_5, hAN5, hHN5, hRR5, hRN5, ht5⟩ :=
      exec_andrewChainStmt true s4
    simp only [↓reduceIte, hps_4] at hU_eq
    rw [h20_4] at hU_le ht5
    set lenU := s5.regN 23
    have hU_len_eq : lenU = (andrewUpper ps).length := by
      have := congrArg List.length hU_eq; simpa using this
    have hsum_le_m : (lenL - 1) + (lenU - 1) ≤ m := by
      rw [hdef, List.length_append, List.length_dropLast, List.length_dropLast] at hlen_hull
      omega
    let s6 := s5.writeRegN 25 (lenU - 1)
    have he6 : Exec (b := false) (.setN 25 (.sub (.reg 23) (.const 1))) s5 s6 4 := .setN _ _ _
    -- Step 4: Copy `arrR 6, 7[0..lenU-2]` into `arrR 4, 5[lenL-1 .. lenL-1+lenU-2]`.
    have h21_6 : s6.regN 21 = lenL - 1 := by
      simp [s6, hRN5 21 (by decide) (by decide), s4]
    let InvC2 : ℕ → RealRAMState → Prop := fun j σ ↦
      (∀ k < lenL - 1, σ.arrR 4 k = s1.arrR 6 k ∧ σ.arrR 5 k = s1.arrR 7 k) ∧
      (∀ k < j, σ.arrR 4 (lenL - 1 + k) = s5.arrR 6 k ∧ σ.arrR 5 (lenL - 1 + k) = s5.arrR 7 k) ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ.arrR id = s5.arrR id ∧ σ.highR id = s5.highR id) ∧
      σ.highR 4 ≤ max (σ₀.highR 4) m ∧ σ.highR 5 ≤ max (σ₀.highR 5) m ∧
      σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧ σ.regR = s5.regR ∧
      (∀ r : Fin 32, r ≠ 24 → σ.regN r = s6.regN r)
    have hcp2 := exec_forRange (b := false) (r := 24) (lo := .const 0) (hi := .reg 25)
      (body := seqList [.storeR 4 (.add (.reg 21) (.reg 24)) (.load 6 (.reg 24)),
        .storeR 5 (.add (.reg 21) (.reg 24)) (.load 7 (.reg 24))])
      InvC2 14 s6 (by simp [evalN, s6]) (by simp [evalN, s6])
      ⟨fun k hk ↦ by
          change s5.arrR 4 k = _ ∧ s5.arrR 5 k = _
          rw [(hAR5 4 (by decide) (by decide)).1, (hAR5 5 (by decide) (by decide)).1]
          exact hcp3 k (by simpa [evalN, s2] using hk),
        fun k hk ↦ by simp [evalN] at hk, fun _ _ _ ↦ ⟨rfl, rfl⟩,
        by change s5.highR 4 ≤ _; rw [(hAR5 4 (by decide) (by decide)).2]; exact hH4_3,
        by change s5.highR 5 ≤ _; rw [(hAR5 5 (by decide) (by decide)).2]; exact hH5_3,
        hAN5.trans hAN3, hHN5.trans hHN3, rfl, fun r hr ↦ by simp [hr]⟩
      (fun j σ _ hj h24 _ hI ↦ by
        rcases hI with ⟨hlo_c, hhi_c, hAR_o, hH4, hH5, hAN, hHN, hRR, hRN⟩
        have hj_lt : j < lenU - 1 := by simpa [evalN, s6] using hj
        have h21σ : σ.regN 21 = lenL - 1 := by rw [hRN 21 (by decide), h21_6]
        let σ1a := σ.writeArrR 4 (lenL - 1 + j) (s5.arrR 6 j)
        let σ1 := σ1a.writeArrR 5 (lenL - 1 + j) (s5.arrR 7 j)
        have he_s : Exec (b := false) (seqList [
            .storeR 4 (.add (.reg 21) (.reg 24)) (.load 6 (.reg 24)),
            .storeR 5 (.add (.reg 21) (.reg 24)) (.load 7 (.reg 24))]) σ σ1 12 := by
          have hi_e : evalN (.add (.reg 21) (.reg 24)) σ = lenL - 1 + j := by
            simp [evalN, h21σ, h24]
          have hi_e2 : evalN (.add (.reg 21) (.reg 24)) σ1a = lenL - 1 + j := by
            simp [evalN, σ1a, h21σ, h24]
          have v1 : evalR (.load 6 (.reg 24)) σ = s5.arrR 6 j := by
            simp [evalR, evalN, h24, (hAR_o 6 (by decide) (by decide)).1]
          have v2 : evalR (.load 7 (.reg 24)) σ1a = s5.arrR 7 j := by
            simp [evalR, evalN, σ1a, h24, (hAR_o 7 (by decide) (by decide)).1]
          have e1 : Exec (b := false) (.storeR 4 (.add (.reg 21) (.reg 24)) (.load 6 (.reg 24)))
              σ σ1a 6 := by
            dsimp only [σ1a]; rw [← hi_e, ← v1]; exact .storeR _ _ _ _
          have e2 : Exec (b := false) (.storeR 5 (.add (.reg 21) (.reg 24)) (.load 7 (.reg 24)))
              σ1a σ1 6 := by
            dsimp only [σ1]; rw [← hi_e2, ← v2]; exact .storeR _ _ _ _
          exact .seq e1 e2
        refine ⟨σ1, 12, he_s, by omega, h24, by simp [evalN, σ1, σ1a, hRN 25 (by decide)],
          by simp [evalN, σ1, σ1a, hRN 25 (by decide)],
          ⟨fun k hk ↦ by
              change σ1.arrR 4 k = _ ∧ σ1.arrR 5 k = _
              simp only [σ1, σ1a,
                RealRAMState.writeArrR_arrR_ne_id _ (by decide : (4 : Fin 16) ≠ 5),
                RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : k ≠ lenL - 1 + j)]
              exact hlo_c k hk,
            fun k hk ↦ by
              change σ1.arrR 4 (lenL - 1 + k) = _ ∧ σ1.arrR 5 (lenL - 1 + k) = _
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · simp only [σ1, σ1a,
                  RealRAMState.writeArrR_arrR_ne_id _ (by decide : (4 : Fin 16) ≠ 5),
                  RealRAMState.writeArrR_arrR_ne_idx _ _ (by omega : lenL - 1 + k ≠ lenL - 1 + j)]
                exact hhi_c k hlt
              · simp [σ1, σ1a],
            fun id h4 h5 ↦ by
              change σ1.arrR id = _ ∧ σ1.highR id = _
              simp only [σ1, σ1a, RealRAMState.writeArrR_arrR_ne_id _ h5,
                RealRAMState.writeArrR_arrR_ne_id _ h4, RealRAMState.writeArrR_highR_ne _ h5,
                RealRAMState.writeArrR_highR_ne _ h4]
              exact hAR_o id h4 h5,
            by change σ1.highR 4 ≤ _; simp only [σ1, σ1a,
                RealRAMState.writeArrR_highR_ne _ (by decide : (4 : Fin 16) ≠ 5),
                RealRAMState.writeArrR_highR_self]
               exact max_le hH4 (le_max_of_le_right (by omega)),
            by change σ1.highR 5 ≤ _; simp only [σ1, σ1a, RealRAMState.writeArrR_highR_self]
               exact max_le hH5 (le_max_of_le_right (by omega)),
            hAN, hHN, hRR, fun r hr ↦ by simp [σ1, σ1a, hr, hRN r hr]⟩⟩)
    obtain ⟨s7, t7, he7, hI7, _, ht7⟩ := hcp2
    rcases hI7 with ⟨hlo7, hhi7, hAR7, hH4_7, hH5_7, hAN7, hHN7, hRR7, hRN7⟩
    let s8 := s7.writeRegN 21 ((lenL - 1) + (lenU - 1))
    have he8 : Exec (b := false) (.setN 21 (.add (.reg 21) (.reg 25))) s7 s8 4 := by
      have hv : evalN (.add (.reg 21) (.reg 25)) s7 = (lenL - 1) + (lenU - 1) := by
        change s7.regN 21 + s7.regN 25 = _
        rw [hRN7 21 (by decide), hRN7 25 (by decide), h21_6]; simp [s6]
      have h := Exec.setN (b := false) 21 (.add (.reg 21) (.reg 25)) s7
      rwa [hv] at h
    have hws_eq : List.ofFn (fun i : Fin (s8.regN 21) ↦ mkPt (s8.arrR 4 i.val) (s8.arrR 5 i.val)) =
        andrewHull ps := by
      rw [hdef]
      apply List.ext_getElem
      · simp [s8, hL_len_eq, hU_len_eq]
      · intro k hk1 hk2
        simp only [s8, RealRAMState.writeRegN_regN_self, List.length_ofFn,
          List.getElem_ofFn, RealRAMState.writeRegN_arrR, Fin.val_cast] at hk1 ⊢
        by_cases hkl : k < lenL - 1
        · have hkl' : k < (andrewLower ps).dropLast.length := by
            rw [List.length_dropLast, ← hL_len_eq]; exact hkl
          rw [List.getElem_append_left hkl', List.getElem_dropLast]
          have hk_s2 : k < evalN (.reg 25) s2 := by
            change k < s2.regN 25; simp only [s2, RealRAMState.writeRegN_regN_self]; exact hkl
          have hpair := hlo7 k hkl
          rw [hpair.1, hpair.2]
          have h1 := congrArg (fun l : List Point ↦ l[k]?) hL_eq
          have hlenL_ofFn :
              (List.ofFn fun i : Fin lenL ↦ mkPt (s1.arrR 6 i.val) (s1.arrR 7 i.val)).length =
                lenL := List.length_ofFn
          rw [List.getElem?_eq_getElem (by rw [hlenL_ofFn]; omega),
            List.getElem?_eq_getElem (by rw [← hL_len_eq]; omega)] at h1
          simp only [Option.some.injEq, List.getElem_ofFn] at h1
          exact h1
        · have hge' : (andrewLower ps).dropLast.length ≤ k := by
            rw [List.length_dropLast, ← hL_len_eq]; omega
          rw [List.getElem_append_right hge', List.getElem_dropLast]
          have hsub : k - (andrewLower ps).dropLast.length = k - (lenL - 1) := by
            rw [List.length_dropLast, ← hL_len_eq]
          simp only [hsub]
          have hidx : lenL - 1 + (k - (lenL - 1)) = k := by omega
          have hlt_u : k - (lenL - 1) < evalN (.reg 25) s6 := by
            change k - (lenL - 1) < s6.regN 25
            simp only [s6, RealRAMState.writeRegN_regN_self]; omega
          have hpair := hhi7 (k - (lenL - 1)) hlt_u
          rw [hidx] at hpair
          rw [hpair.1, hpair.2]
          have h1 := congrArg (fun l : List Point ↦ l[k - (lenL - 1)]?) hU_eq
          have hlenU_ofFn :
              (List.ofFn fun i : Fin lenU ↦ mkPt (s5.arrR 6 i.val) (s5.arrR 7 i.val)).length =
                lenU := List.length_ofFn
          rw [List.getElem?_eq_getElem (by rw [hlenU_ofFn]; omega),
            List.getElem?_eq_getElem (by rw [← hU_len_eq]; omega)] at h1
          simp only [Option.some.injEq, List.getElem_ofFn] at h1
          exact h1
    have he_full : Exec andrewHullStmt σ₀ s8 _ :=
      .iteFalse hcf (.seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 (.seq he6 (.seq he7 he8)))))))
    have hH6_s4 : s4.highR 6 ≤ max (σ₀.highR 6) m := by
      change s3.highR 6 ≤ _; rw [(hAR3 6 (by decide) (by decide)).2]; exact hH6_1
    have hH7_s4 : s4.highR 7 ≤ max (σ₀.highR 7) m := by
      change s3.highR 7 ≤ _; rw [(hAR3 7 (by decide) (by decide)).2]; exact hH7_1
    refine ⟨s8, _, he_full, hws_eq, by simp [s8, hsum_le_m],
      fun id h4 h5 h6 h7 ↦ by
        change s7.arrR id = _ ∧ s7.highR id = _
        rw [(hAR7 id h4 h5).1, (hAR7 id h4 h5).2, (hAR5 id h6 h7).1, (hAR5 id h6 h7).2]
        change s3.arrR id = _ ∧ s3.highR id = _
        rw [(hAR3 id h4 h5).1, (hAR3 id h4 h5).2]; exact hAR1 id h6 h7,
      hH4_7, hH5_7,
      by change s7.highR 6 ≤ _; rw [(hAR7 6 (by decide) (by decide)).2]
         exact hH6_5.trans (max_le hH6_s4 (by rw [h20_4]; exact le_max_of_le_right (le_refl _))),
      by change s7.highR 7 ≤ _; rw [(hAR7 7 (by decide) (by decide)).2]
         exact hH7_5.trans (max_le hH7_s4 (by rw [h20_4]; exact le_max_of_le_right (le_refl _))),
      hAN7, hHN7,
      fun r h15 h16 ↦ by
        change s7.regR r = _; rw [hRR7, hRR5 r h15 h16]; change s3.regR r = _
        rw [hRR3]; exact hRR1 r h15 h16,
      fun r h21 h23 h24 h25 ↦ by
        simp only [s8, RealRAMState.writeRegN_regN_ne _ h21]
        rw [hRN7 r h24]; simp only [s6, RealRAMState.writeRegN_regN_ne _ h25]
        rw [hRN5 r h23 h24]; simp only [s4, RealRAMState.writeRegN_regN_ne _ h21]
        rw [hRN3 r h24]; simp only [s2, RealRAMState.writeRegN_regN_ne _ h25]
        exact hRN1 r h23 h24, ?_⟩
    have hc : costB (.nle (.reg 20) (.const 1)) = 3 := rfl
    have hc0 : costN (.const 0) = 1 := rfl
    have hc1 : costN (.reg 25) = 1 := rfl
    simp only [evalN, s2, s6, RealRAMState.writeRegN_regN_self, hc0, hc1, Nat.sub_zero] at ht3 ht7
    omega


end Papers.arxiv_2206_02396
