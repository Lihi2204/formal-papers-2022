module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAreaBoxes
public import Papers.arxiv_2206_02396.FPTASSegTree
public import Papers.arxiv_2206_02396.FPTASRAM

/-!
# FPTAS for the Largest-Area `k`-gon in a 1.5D Terrain (Theorem 4)

This module completes the formalization of **Theorem 4** (`thm:areatri`, `main.tex:726-729`) of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`): given a 1.5D terrain `T`
of `n` vertices, an integer `k ≥ 2`, and `0 < ε ≤ 1`, one can compute a `(1 - ε)`-approximation of
the largest-area convex polygon of at most `k` vertices inside `T` in deterministic
`O(k^7 ε^{-2k} n log² n)` time and `O(n^2)` space on the pure algebraic Real-RAM
(`fptasAreaStmt : Stmt false`).

## Main definitions

* `Papers.arxiv_2206_02396.BestAreaInv`: incumbent best-area polygon invariant.
* `Papers.arxiv_2206_02396.areaEvalBodyStmt`: `O(r² log² n)` grid-subset candidate evaluator.
* `Papers.arxiv_2206_02396.fptasAreaStmt`: complete pure algebraic Real-RAM Area FPTAS program.

## Main results

* `Papers.arxiv_2206_02396.exec_areaEvalBodyStmt`: Hoare rule for `areaEvalBodyStmt`.
* `Papers.arxiv_2206_02396.exec_fptasAreaStmt`: full correctness, time, and space proof.
* `Papers.arxiv_2206_02396.theorem_fptas_largest_area_kgon`: **Theorem 4** (`thm:areatri`,
  `main.tex:726-729`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Candidate Subset Evaluator (`areaEvalBodyStmt`) -/

/-- State invariant for the incumbent best `k_eff`-gon stored in `arrR 14, 15[0..regN 31 - 1]` with
exact area `regR 31`. -/
@[expose] def BestAreaInv (T : Terrain) (k_eff : ℕ) (σ : RealRAMState) : Prop :=
  let ws := List.ofFn fun i : Fin (σ.regN 31) ↦ mkPt (σ.arrR 14 i.val) (σ.arrR 15 i.val)
  IsConvexPolygonInTerrain T k_eff ws ∧ σ.regR 31 = polyArea ws

/-- Decode strictly increasing indices `arrN 3[0..regN 8 - 1]` in the current canonical box
`(regR 1..5)`, check pairwise visibility via `pairwiseVisStmt`, build `andrewHullStmt`, compute
`polyAreaStmt`, and update `arrR 14, 15`, `regN 31`, `regR 31` if strictly larger. -/
@[expose] def areaEvalBodyStmt : Stmt false :=
  seqList [
    Stmt.forRange 23 (.const 0) (.reg 8) (seqList [
      .setN 24 (.load 3 (.reg 23)),
      .setN 25 (.div (.reg 24) (.add (.reg 4) (.const 1))),
      .setN 26 (.mod (.reg 24) (.add (.reg 4) (.const 1))),
      .storeR 2 (.reg 23) (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))),
      .storeR 3 (.reg 23) (.mul (.ofNat (.reg 26)) (.reg 5))
    ]),
    .setN 20 (.reg 8),
    pairwiseVisStmt,
    Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
      andrewHullStmt,
      polyAreaStmt,
      Stmt.ifThen (.rlt (.reg 31) (.reg 14)) (seqList [
        Stmt.forRange 23 (.const 0) (.reg 21) (seqList [
          .storeR 14 (.reg 23) (.load 4 (.reg 23)),
          .storeR 15 (.reg 23) (.load 5 (.reg 23))
        ]),
        .setN 31 (.reg 21),
        .setR 31 (.reg 14)
      ])
    ])
  ]

/-- Exact Hoare rule for `areaEvalBodyStmt`. -/
theorem exec_areaEvalBodyStmt (T : Terrain) (σ₀ : RealRAMState)
    {k_eff M r : ℕ} {X0 W_B Y1 : ℝ}
    (hST : SegTreeInv T σ₀)
    (hBest : BestAreaInv T k_eff σ₀)
    (hM_eq : σ₀.regN 4 = M) (hM_pos : 0 < M)
    (hr_eq : σ₀.regN 8 = r) (hr_le : r ≤ k_eff)
    (hR1 : σ₀.regR 1 = X0)
    (hR4 : σ₀.regR 4 = W_B / (M : ℝ)) (hR5 : σ₀.regR 5 = Y1 / (M : ℝ))
    (hW_pos : 0 < W_B) (hY_pos : 0 < Y1)
    (hcomb : (List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val).Pairwise (· < ·)) :
    let idxs := List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val
    let ps := idxs.map (decodeBoxGridPt X0 W_B Y1 M)
    ∃ σ' steps, Exec areaEvalBodyStmt σ₀ σ' steps ∧
      BestAreaInv T k_eff σ' ∧
      σ₀.regR 31 ≤ σ'.regR 31 ∧
      ((∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q) → polyArea (andrewHull ps) ≤ σ'.regR 31) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
        id ≠ 14 → id ≠ 15 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 2 ≤ max (σ₀.highR 2) r ∧ σ'.highR 3 ≤ max (σ₀.highR 3) r ∧
      σ'.highR 4 ≤ max (σ₀.highR 4) r ∧ σ'.highR 5 ≤ max (σ₀.highR 5) r ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) r ∧ σ'.highR 7 ≤ max (σ₀.highR 7) r ∧
      σ'.highR 14 ≤ max (σ₀.highR 14) r ∧ σ'.highR 15 ≤ max (σ₀.highR 15) r ∧
      (∀ reg : Fin 32, reg.val < 10 ∨ (19 ≤ reg.val ∧ reg.val ≤ 30) →
        σ'.regR reg = σ₀.regR reg) ∧
      (∀ reg : Fin 32, reg.val < 16 → σ'.regN reg = σ₀.regN reg) ∧
      steps ≤ (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 250) * (r + 1) ^ 2 + 520 * r + 350 := by
  intro idxs ps
  -- Step 1: Decode `arrN 3[0..r-1]` into `arrR 2, 3[0..r-1]`.
  let DecInv : ℕ → RealRAMState → Prop := fun j σ ↦
    (∀ t < j, mkPt (σ.arrR 2 t) (σ.arrR 3 t) = decodeBoxGridPt X0 W_B Y1 M (σ₀.arrN 3 t)) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) r ∧ σ.highR 3 ≤ max (σ₀.highR 3) r ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧ σ.regR = σ₀.regR ∧
    (∀ reg : Fin 32, reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → reg ≠ 26 → σ.regN reg = σ₀.regN reg)
  have hdec := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 8)
    (body := seqList [
      .setN 24 (.load 3 (.reg 23)),
      .setN 25 (.div (.reg 24) (.add (.reg 4) (.const 1))),
      .setN 26 (.mod (.reg 24) (.add (.reg 4) (.const 1))),
      .storeR 2 (.reg 23) (.add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))),
      .storeR 3 (.reg 23) (.mul (.ofNat (.reg 26)) (.reg 5))
    ]) DecInv 35 σ₀ (by simp [evalN]) (by simp [evalN])
    ⟨fun _ ht ↦ by simp [evalN] at ht, fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _,
      rfl, rfl, rfl, fun reg h23 _ _ _ ↦ by simp [h23]⟩
    (fun j σ _ hj h23 _ hDI ↦ by
      rcases hDI with ⟨hpts, hAR, hH2, hH3, hAN, hHN, hRR, hRN⟩
      have hj_r : j < r := by simpa [evalN, hr_eq] using hj
      have h4_eq : σ.regN 4 = M := by
        rw [hRN 4 (by decide) (by decide) (by decide) (by decide), hM_eq]
      have h8_eq : σ.regN 8 = r := by
        rw [hRN 8 (by decide) (by decide) (by decide) (by decide), hr_eq]
      set idx := σ₀.arrN 3 j
      let σ1 := σ.writeRegN 24 idx
      let σ2 := σ1.writeRegN 25 (idx / (M + 1))
      let σ3 := σ2.writeRegN 26 (idx % (M + 1))
      let vx : ℝ := X0 + ((idx / (M + 1) : ℕ) : ℝ) * (W_B / (M : ℝ))
      let vy : ℝ := ((idx % (M + 1) : ℕ) : ℝ) * (Y1 / (M : ℝ))
      let σ4 := σ3.writeArrR 2 j vx
      let σ5 := σ4.writeArrR 3 j vy
      have he1 : Exec (b := false) (.setN 24 (.load 3 (.reg 23))) σ σ1 3 := by
        have h := Exec.setN (b := false) 24 (.load 3 (.reg 23)) σ
        have hv : evalN (.load 3 (.reg 23)) σ = idx := by simp [evalN, hAN, h23, idx]
        rwa [hv] at h
      have he2 : Exec (b := false) (.setN 25 (.div (.reg 24) (.add (.reg 4) (.const 1))))
          σ1 σ2 6 := by
        have h := Exec.setN (b := false) 25 (.div (.reg 24) (.add (.reg 4) (.const 1))) σ1
        have hv : evalN (.div (.reg 24) (.add (.reg 4) (.const 1))) σ1 = idx / (M + 1) := by
          simp [evalN, σ1, h4_eq]
        rwa [hv] at h
      have he3 : Exec (b := false) (.setN 26 (.mod (.reg 24) (.add (.reg 4) (.const 1))))
          σ2 σ3 6 := by
        have h := Exec.setN (b := false) 26 (.mod (.reg 24) (.add (.reg 4) (.const 1))) σ2
        have hv : evalN (.mod (.reg 24) (.add (.reg 4) (.const 1))) σ2 = idx % (M + 1) := by
          simp [evalN, σ2, σ1, h4_eq]
        rwa [hv] at h
      let xE : RExpr := .add (.reg 1) (.mul (.ofNat (.reg 25)) (.reg 4))
      have he4 : Exec (b := false) (.storeR 2 (.reg 23) xE) σ3 σ4 8 := by
        have h := Exec.storeR (b := false) 2 (.reg 23) xE σ3
        have hi : evalN (.reg 23) σ3 = j := by simp [evalN, σ3, σ2, σ1, h23]
        have hv : evalR xE σ3 = vx := by simp [xE, evalR, evalN, σ3, σ2, σ1, hRR, hR1, hR4, vx]
        rwa [hi, hv] at h
      let yE : RExpr := .mul (.ofNat (.reg 26)) (.reg 5)
      have he5 : Exec (b := false) (.storeR 3 (.reg 23) yE) σ4 σ5 6 := by
        have h := Exec.storeR (b := false) 3 (.reg 23) yE σ4
        have hi : evalN (.reg 23) σ4 = j := by simp [evalN, σ4, σ3, σ2, σ1, h23]
        have hv : evalR yE σ4 = vy := by simp [yE, evalR, evalN, σ4, σ3, σ2, σ1, hRR, hR5, vy]
        rwa [hi, hv] at h
      refine ⟨σ5, _, .seq he1 (.seq he2 (.seq he3 (.seq he4 he5))), by omega,
        by simp [σ5, σ4, σ3, σ2, σ1, h23],
        by simp [evalN, σ5, σ4, σ3, σ2, σ1, h8_eq, hr_eq],
        by simp [evalN, σ5, σ4, σ3, σ2, σ1, h8_eq, hr_eq],
        ⟨fun t ht ↦ ?_,
          fun id h2 h3 ↦ by
            simp only [σ5, σ4, σ3, σ2, σ1, RealRAMState.writeArrR_arrR_ne_id _ h3,
              RealRAMState.writeArrR_highR_ne _ h3, RealRAMState.writeArrR_arrR_ne_id _ h2,
              RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeRegN_arrR,
              RealRAMState.writeRegN_highR]
            exact hAR id h2 h3,
          by change max (σ.highR 2) (j + 1) ≤ _; exact max_le hH2 (le_max_of_le_right (by omega)),
          by change max (σ.highR 3) (j + 1) ≤ _; exact max_le hH3 (le_max_of_le_right (by omega)),
          hAN, hHN, hRR,
          fun reg h23 h24 h25 h26 ↦ by
            simp [σ5, σ4, σ3, σ2, σ1, h23, h24, h25, h26, hRN reg h23 h24 h25 h26]⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have hne : t ≠ j := by omega
        simp only [σ5, σ4, σ3, σ2, σ1,
          RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
          RealRAMState.writeArrR_arrR_ne_idx _ _ hne, RealRAMState.writeRegN_arrR]
        exact hpts t hlt
      · exact point_ext (by simp [σ5, σ4, vx, idx]) (by simp [σ5, σ4, vy, idx]))
  obtain ⟨s1, t_dec, he_dec, hD1, _, ht_dec⟩ := hdec
  rcases hD1 with ⟨hpts1, hAR1, hH2_1, hH3_1, hAN1, hHN1, hRR1, hRN1⟩
  simp only [evalN, hr_eq] at hpts1 ht_dec
  let s2 := s1.writeRegN 20 r
  have he_20 : Exec (b := false) (.setN 20 (.reg 8)) s1 s2 2 := by
    have h := Exec.setN (b := false) 20 (.reg 8) s1
    have hv : evalN (.reg 8) s1 = r := by
      rw [evalN, hRN1 8 (by decide) (by decide) (by decide) (by decide), hr_eq]
    rwa [hv] at h
  have hps_eq : List.ofFn (fun i : Fin (s2.regN 20) ↦ mkPt (s2.arrR 2 i.val) (s2.arrR 3 i.val)) =
      ps := by
    apply List.ext_getElem
    · simp [ps, idxs, s2]
    · intro j hj1 hj2
      simp only [s2, RealRAMState.writeRegN_regN_self, List.length_ofFn, List.getElem_ofFn,
        RealRAMState.writeRegN_arrR, Fin.val_cast, ps, idxs, List.getElem_map] at hj1 ⊢
      exact hpts1 j hj1
  have hST2 : SegTreeInv T s2 := by
    refine ⟨⟨by change s1.regN 0 = _; rw [hRN1 0 (by decide) (by decide) (by decide) (by decide),
          hST.1.1],
        fun i ↦ by
          change s1.arrR 0 i.val = _
          rw [(hAR1 0 (by decide) (by decide)).1]; exact hST.1.2.1 i,
        fun i ↦ by
          change s1.arrR 1 i.val = _
          rw [(hAR1 1 (by decide) (by decide)).1]; exact hST.1.2.2 i⟩,
      by change s1.regN 2 = _; rw [hRN1 2 (by decide) (by decide) (by decide) (by decide), hST.2.1],
      by change s1.regN 5 = _
         rw [hRN1 5 (by decide) (by decide) (by decide) (by decide), hST.2.2.1],
      fun lev hlev bk hbk ↦ by
        have h0 := hST.2.2.2 lev hlev bk hbk
        simpa [blockHullInv_iff, s2, (hAR1 0 (by decide) (by decide)).1,
          (hAR1 1 (by decide) (by decide)).1, hAN1] using h0⟩
  -- Step 2: Pairwise visibility check via `pairwiseVisStmt`.
  obtain ⟨s3, t_vis, he_vis, h22_iff, h22_01, hAR3, hAN3, hHR3, hHN3, hRR3, hRN3, ht_vis⟩ :=
    exec_pairwiseVisStmt T s2 hST2
  rw [hps_eq] at h22_iff
  have h20_3 : s3.regN 20 = r := by rw [hRN3 20 (by decide)]; simp [s2]
  have h31_3 : s3.regN 31 = σ₀.regN 31 := by
    rw [hRN3 31 (by decide)]; simp [s2, hRN1 31 (by decide) (by decide) (by decide) (by decide)]
  have hR31_3 : s3.regR 31 = σ₀.regR 31 := by rw [hRR3 31 (by decide)]; simp [s2, hRR1]
  have hBest3 : BestAreaInv T k_eff s3 := by
    have h14 : s3.arrR 14 = σ₀.arrR 14 := by rw [hAR3]; exact (hAR1 14 (by decide) (by decide)).1
    have h15 : s3.arrR 15 = σ₀.arrR 15 := by rw [hAR3]; exact (hAR1 15 (by decide) (by decide)).1
    simpa [BestAreaInv, h31_3, hR31_3, h14, h15] using hBest
  -- Step 3: If all pairs visible, compute hull + area + conditional update.
  have hBranch : ∃ s4 t_br, Exec (b := false)
      (Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
        andrewHullStmt,
        polyAreaStmt,
        Stmt.ifThen (.rlt (.reg 31) (.reg 14)) (seqList [
          Stmt.forRange 23 (.const 0) (.reg 21) (seqList [
            .storeR 14 (.reg 23) (.load 4 (.reg 23)),
            .storeR 15 (.reg 23) (.load 5 (.reg 23))
          ]),
          .setN 31 (.reg 21),
          .setR 31 (.reg 14)
        ])
      ])) s3 s4 t_br ∧
      BestAreaInv T k_eff s4 ∧
      s3.regR 31 ≤ s4.regR 31 ∧
      ((∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q) → polyArea (andrewHull ps) ≤ s4.regR 31) ∧
      s4.arrN = s3.arrN ∧ s4.highN = s3.highN ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 → id ≠ 14 → id ≠ 15 →
        s4.arrR id = s3.arrR id ∧ s4.highR id = s3.highR id) ∧
      s4.highR 4 ≤ max (s3.highR 4) r ∧ s4.highR 5 ≤ max (s3.highR 5) r ∧
      s4.highR 6 ≤ max (s3.highR 6) r ∧ s4.highR 7 ≤ max (s3.highR 7) r ∧
      s4.highR 14 ≤ max (s3.highR 14) r ∧ s4.highR 15 ≤ max (s3.highR 15) r ∧
      (∀ reg : Fin 32, reg.val < 10 ∨ (19 ≤ reg.val ∧ reg.val ≤ 30) →
        s4.regR reg = s3.regR reg) ∧
      (∀ reg : Fin 32, reg.val < 16 → s4.regN reg = s3.regN reg) ∧
      t_br ≤ 470 * r + 240 := by
    rcases h22_01 with h22_0 | h22_1
    · have hcf : evalB (.neq (.reg 22) (.const 1)) s3 = false := by simp [evalN, h22_0]
      refine ⟨s3, _, .iteFalse hcf (.skip _), hBest3, le_refl _,
        fun hvis ↦ by have := h22_iff.mpr hvis; omega,
        rfl, rfl, fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
        le_max_left _ _, le_max_left _ _, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        by have : costB (.neq (.reg 22) (.const 1)) = 3 := rfl; omega⟩
    · have hct : evalB (.neq (.reg 22) (.const 1)) s3 = true := by simp [evalN, h22_1]
      have hvis : ∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q := h22_iff.mp h22_1
      have hps_s3 :
          List.ofFn (fun i : Fin (s3.regN 20) ↦ mkPt (s3.arrR 2 i.val) (s3.arrR 3 i.val)) = ps := by
        rw [← hps_eq]
        apply List.ext_getElem
        · simp [h20_3, s2]
        · intro j hj1 _
          simp only [List.getElem_ofFn, hAR3]
      have hsort_ps : IsLexSorted (List.ofFn fun i : Fin (s3.regN 20) ↦
          mkPt (s3.arrR 2 i.val) (s3.arrR 3 i.val)) := by
        rw [hps_s3]
        exact isLexSorted_map_decodeBoxGridPt hW_pos hY_pos hM_pos hcomb
      obtain ⟨s4, t_h, he_h, hws_eq, hlen_le, hAR4, hH4_4, hH5_4, hH6_4, hH7_4, hAN4, hHN4, hRR4,
        hRN4, ht_h⟩ := exec_andrewHullStmt s3 hsort_ps
      rw [hps_s3] at hws_eq
      rw [h20_3] at hlen_le hH4_4 hH5_4 hH6_4 hH7_4 ht_h
      have hlex_ps : IsLexSorted ps := isLexSorted_map_decodeBoxGridPt hW_pos hY_pos hM_pos hcomb
      have hws_poly : IsConvexPolygonInTerrain T k_eff (andrewHull ps) := by
        refine ⟨(andrewHull_length_le hlex_ps).trans
          (by simp only [ps, idxs, List.length_map, List.length_ofFn]; exact hr_le),
          andrewHull_ccw hlex_ps, ?_⟩
        exact (convexHull_mono fun p hp ↦ andrewHull_subset hlex_ps p hp).trans
          ((convexHull_subset_terrain_iff_pairwise_visible (S := {p | p ∈ ps})).mpr
            fun p hp q hq ↦ hvis p hp q hq)
      obtain ⟨s5, t_a, he_a, harea5, hAR5, hAN5, hHR5, hHN5, hRR5, hRN5, ht_a⟩ :=
        exec_polyAreaStmt s4
      have hws_s4 :
          List.ofFn (fun i : Fin (s4.regN 21) ↦ mkPt (s4.arrR 4 i.val) (s4.arrR 5 i.val)) =
            andrewHull ps := hws_eq
      rw [hws_s4] at harea5
      have hR31_5 : s5.regR 31 = s3.regR 31 := by
        rw [hRR5 31 (by decide) (by decide), hRR4 31 (by decide) (by decide)]
      have hBest5 : BestAreaInv T k_eff s5 := by
        have h31 : s5.regN 31 = s3.regN 31 := by
          rw [hRN5 31 (by decide) (by decide),
            hRN4 31 (by decide) (by decide) (by decide) (by decide)]
        have h14 : s5.arrR 14 = s3.arrR 14 := by
          rw [hAR5]; exact (hAR4 14 (by decide) (by decide) (by decide) (by decide)).1
        have h15 : s5.arrR 15 = s3.arrR 15 := by
          rw [hAR5]; exact (hAR4 15 (by decide) (by decide) (by decide) (by decide)).1
        simpa [BestAreaInv, h31, hR31_5, h14, h15] using hBest3
      -- Conditional copy update:
      by_cases himp : s5.regR 31 < s5.regR 14
      · have hct2 : evalB (.rlt (.reg 31) (.reg 14)) s5 = true := by simp [evalR, himp]
        set wlen := s5.regN 21
        have hwlen_eq : wlen = s4.regN 21 := hRN5 21 (by decide) (by decide)
        have hwlen_le : wlen ≤ r := by rw [hwlen_eq]; exact hlen_le
        let CpInv : ℕ → RealRAMState → Prop := fun j τ ↦
          (∀ t < j, τ.arrR 14 t = s4.arrR 4 t ∧ τ.arrR 15 t = s4.arrR 5 t) ∧
          (∀ id : Fin 16, id ≠ 14 → id ≠ 15 → τ.arrR id = s5.arrR id ∧ τ.highR id = s5.highR id) ∧
          τ.highR 14 ≤ max (s5.highR 14) r ∧ τ.highR 15 ≤ max (s5.highR 15) r ∧
          τ.arrN = s5.arrN ∧ τ.highN = s5.highN ∧ τ.regR = s5.regR ∧
          (∀ reg : Fin 32, reg ≠ 23 → τ.regN reg = s5.regN reg)
        have hcp := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 21)
          (body := seqList [
            .storeR 14 (.reg 23) (.load 4 (.reg 23)),
            .storeR 15 (.reg 23) (.load 5 (.reg 23))
          ]) CpInv 10 s5 (by simp [evalN]) (by simp [evalN])
          ⟨fun _ ht ↦ by simp [evalN] at ht, fun _ _ _ ↦ ⟨rfl, rfl⟩,
            le_max_left _ _, le_max_left _ _, rfl, rfl, rfl, fun reg h23 ↦ by simp [h23]⟩
          (fun j τ _ hj h23 _ hCI ↦ by
            rcases hCI with ⟨hprev, hARτ, hH14, hH15, hANτ, hHNτ, hRRτ, hRNτ⟩
            have hj_w : j < wlen := by simpa [evalN, wlen] using hj
            let τ1 := τ.writeArrR 14 j (s4.arrR 4 j)
            let τ2 := τ1.writeArrR 15 j (s4.arrR 5 j)
            have he_c1 : Exec (b := false) (.storeR 14 (.reg 23) (.load 4 (.reg 23))) τ τ1 4 := by
              have h := Exec.storeR (b := false) 14 (.reg 23) (.load 4 (.reg 23)) τ
              have hv : evalR (.load 4 (.reg 23)) τ = s4.arrR 4 j := by
                simp only [evalR, evalN, h23, (hARτ 4 (by decide) (by decide)).1, hAR5]
              rwa [show evalN (.reg 23) τ = j from h23, hv] at h
            have he_c2 : Exec (b := false) (.storeR 15 (.reg 23) (.load 5 (.reg 23))) τ1 τ2 4 := by
              have h := Exec.storeR (b := false) 15 (.reg 23) (.load 5 (.reg 23)) τ1
              have hv : evalR (.load 5 (.reg 23)) τ1 = s4.arrR 5 j := by
                simp only [evalR, evalN, τ1, RealRAMState.writeArrR_regN, h23,
                  RealRAMState.writeArrR_arrR_ne_id _ (by decide : (5 : Fin 16) ≠ 14),
                  (hARτ 5 (by decide) (by decide)).1, hAR5]
              rwa [show evalN (.reg 23) τ1 = j from h23, hv] at h
            refine ⟨τ2, 8, .seq he_c1 he_c2, by omega, h23,
              by simp [evalN, τ2, τ1, hRNτ 21 (by decide)],
              by simp [evalN, τ2, τ1, hRNτ 21 (by decide)],
              ⟨fun t ht ↦ ?_,
                fun id h14 h15 ↦ by
                  simp only [τ2, τ1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
                    RealRAMState.writeArrR_arrR_ne_id _ h15,
                    RealRAMState.writeArrR_highR_ne _ h15, RealRAMState.writeArrR_arrR_ne_id _ h14,
                    RealRAMState.writeArrR_highR_ne _ h14]
                  exact hARτ id h14 h15,
                by change max (τ.highR 14) (j + 1) ≤ _
                   exact max_le hH14 (le_max_of_le_right (by omega)),
                by change max (τ.highR 15) (j + 1) ≤ _
                   exact max_le hH15 (le_max_of_le_right (by omega)),
                hANτ, hHNτ, hRRτ, fun reg h23 ↦ by simp [τ2, τ1, h23, hRNτ reg h23]⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
            · have hne : t ≠ j := by omega
              simp only [τ2, τ1, RealRAMState.writeRegN_arrR,
                RealRAMState.writeArrR_arrR_ne_id _ (by decide : (14 : Fin 16) ≠ 15),
                RealRAMState.writeArrR_arrR_ne_idx _ _ hne]
              exact hprev t hlt
            · simp [τ2, τ1])
        obtain ⟨s6, t_cp, he_cp, hC6, _, ht_cp⟩ := hcp
        rcases hC6 with ⟨hcopy6, hAR6, hH14_6, hH15_6, hAN6, hHN6, hRR6, hRN6⟩
        simp only [evalN] at hcopy6 ht_cp
        let s7 := s6.writeRegN 31 wlen
        let s8 := s7.writeRegR 31 (s5.regR 14)
        have he_n31 : Exec (b := false) (.setN 31 (.reg 21)) s6 s7 2 := by
          have h := Exec.setN (b := false) 31 (.reg 21) s6
          have hv : evalN (.reg 21) s6 = wlen := by rw [evalN, hRN6 21 (by decide)]
          rwa [hv] at h
        have he_r31 : Exec (b := false) (.setR 31 (.reg 14)) s7 s8 2 := by
          have h := Exec.setR (b := false) 31 (.reg 14) s7
          have hv : evalR (.reg 14) s7 = s5.regR 14 := by simp [evalR, s7, hRR6]
          rwa [hv] at h
        have hws_8 :
            List.ofFn (fun i : Fin (s8.regN 31) ↦ mkPt (s8.arrR 14 i.val) (s8.arrR 15 i.val)) =
              andrewHull ps := by
          rw [← hws_s4]
          apply List.ext_getElem
          · simp [s8, s7, hwlen_eq]
          · intro j hj1 _
            simp only [s8, s7, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
              List.length_ofFn, List.getElem_ofFn, RealRAMState.writeRegR_arrR,
              RealRAMState.writeRegN_arrR, Fin.val_cast] at hj1 ⊢
            have hp := hcopy6 j hj1
            rw [hp.1, hp.2]
        have hBest8 : BestAreaInv T k_eff s8 := by
          refine ⟨by simpa [hws_8] using hws_poly, ?_⟩
          rw [hws_8]; simp [s8, harea5]
        have hc0 : costN (.const 0) = 1 := rfl
        have hc1 : costN (.reg 21) = 1 := rfl
        have hc_if1 : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
        have hc_if2 : costB (.rlt (.reg 31) (.reg 14)) = 3 := rfl
        simp only [hc0, hc1, Nat.sub_zero] at ht_cp
        refine ⟨s8, _, .iteTrue hct (.seq he_h (.seq he_a (.iteTrue hct2
            (.seq he_cp (.seq he_n31 he_r31))))),
          hBest8, by simp [s8]; linarith [himp, hR31_5],
          fun _ ↦ by simp [s8, harea5],
          hAN6.trans (hAN5.trans hAN4), hHN6.trans (hHN5.trans hHN4),
          fun id h4 h5 h6 h7 h14 h15 ↦ by
            change s6.arrR id = _ ∧ s6.highR id = _
            rw [(hAR6 id h14 h15).1, (hAR6 id h14 h15).2, hAR5, hHR5]
            exact hAR4 id h4 h5 h6 h7,
          by change s6.highR 4 ≤ _; rw [(hAR6 4 (by decide) (by decide)).2, hHR5]; exact hH4_4,
          by change s6.highR 5 ≤ _; rw [(hAR6 5 (by decide) (by decide)).2, hHR5]; exact hH5_4,
          by change s6.highR 6 ≤ _; rw [(hAR6 6 (by decide) (by decide)).2, hHR5]; exact hH6_4,
          by change s6.highR 7 ≤ _; rw [(hAR6 7 (by decide) (by decide)).2, hHR5]; exact hH7_4,
          by change s6.highR 14 ≤ _
             rw [hHR5, (hAR4 14 (by decide) (by decide) (by decide) (by decide)).2] at hH14_6
             exact hH14_6,
          by change s6.highR 15 ≤ _
             rw [hHR5, (hAR4 15 (by decide) (by decide) (by decide) (by decide)).2] at hH15_6
             exact hH15_6,
          fun reg hreg ↦ by
            have h31 : reg ≠ 31 := by intro h; subst h; omega
            have h14 : reg ≠ 14 := by intro h; subst h; omega
            have h15 : reg ≠ 15 := by intro h; subst h; omega
            have h16 : reg ≠ 16 := by intro h; subst h; omega
            simp only [s8, s7, RealRAMState.writeRegR_regR_ne _ h31, RealRAMState.writeRegN_regR,
              hRR6, hRR5 reg h14 h15, hRR4 reg h15 h16],
          fun reg hreg ↦ by
            have h31 : reg ≠ 31 := by intro h; subst h; omega
            have h23 : reg ≠ 23 := by intro h; subst h; omega
            have h24 : reg ≠ 24 := by intro h; subst h; omega
            have h25 : reg ≠ 25 := by intro h; subst h; omega
            have h21 : reg ≠ 21 := by intro h; subst h; omega
            simp only [s8, s7, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_ne _ h31]
            rw [hRN6 reg h23, hRN5 reg h23 h24, hRN4 reg h21 h23 h24 h25],
          by rw [hc_if1, hc_if2]; omega⟩
      · have hcf2 : evalB (.rlt (.reg 31) (.reg 14)) s5 = false := by simp [evalR, himp]
        have hc_if1 : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
        have hc_if2 : costB (.rlt (.reg 31) (.reg 14)) = 3 := rfl
        refine ⟨s5, _, .iteTrue hct (.seq he_h (.seq he_a (.iteFalse hcf2 (.skip _)))),
          hBest5, by rw [hR31_5],
          fun _ ↦ by rw [← harea5]; linarith,
          hAN5.trans hAN4, hHN5.trans hHN4,
          fun id h4 h5 h6 h7 _ _ ↦ by rw [hAR5, hHR5]; exact hAR4 id h4 h5 h6 h7,
          by rw [hHR5]; exact hH4_4, by rw [hHR5]; exact hH5_4,
          by rw [hHR5]; exact hH6_4, by rw [hHR5]; exact hH7_4,
          by rw [hHR5, (hAR4 14 (by decide) (by decide) (by decide) (by decide)).2]
             exact le_max_left _ _,
          by rw [hHR5, (hAR4 15 (by decide) (by decide) (by decide) (by decide)).2]
             exact le_max_left _ _,
          fun reg hreg ↦ by
            have h14 : reg ≠ 14 := by intro h; subst h; omega
            have h15 : reg ≠ 15 := by intro h; subst h; omega
            have h16 : reg ≠ 16 := by intro h; subst h; omega
            rw [hRR5 reg h14 h15, hRR4 reg h15 h16],
          fun reg hreg ↦ by
            have h23 : reg ≠ 23 := by intro h; subst h; omega
            have h24 : reg ≠ 24 := by intro h; subst h; omega
            have h25 : reg ≠ 25 := by intro h; subst h; omega
            have h21 : reg ≠ 21 := by intro h; subst h; omega
            rw [hRN5 reg h23 h24, hRN4 reg h21 h23 h24 h25],
          by rw [hc_if1, hc_if2]; omega⟩
  obtain ⟨s4, t_br, he_br, hBest4, hmono4, hdone4, hAN4, hHN4, hAR4, hH4, hH5, hH6, hH7, hH14,
    hH15, hRR4, hRN4, ht_br⟩ := hBranch
  have hc0 : costN (.const 0) = 1 := rfl
  have hc8 : costN (.reg 8) = 1 := rfl
  simp only [hc0, hc8, Nat.sub_zero] at ht_dec
  have h20_s2 : s2.regN 20 = r := by simp [s2]
  rw [h20_s2] at ht_vis
  refine ⟨s4, _, by
      unfold areaEvalBodyStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he_dec (.seq he_20 (.seq he_vis he_br)),
    hBest4, by rw [← hR31_3]; exact hmono4, hdone4,
    hAN4.trans (hAN3.trans hAN1), hHN4.trans (hHN3.trans hHN1),
    fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
      rw [(hAR4 id h4 h5 h6 h7 h14 h15).1, (hAR4 id h4 h5 h6 h7 h14 h15).2, hAR3, hHR3]
      exact hAR1 id h2 h3,
    by rw [(hAR4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2, hHR3]
       exact hH2_1,
    by rw [(hAR4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2, hHR3]
       exact hH3_1,
    by rw [hHR3] at hH4; change s4.highR 4 ≤ max (s1.highR 4) r at hH4
       rw [(hAR1 4 (by decide) (by decide)).2] at hH4; exact hH4,
    by rw [hHR3] at hH5; change s4.highR 5 ≤ max (s1.highR 5) r at hH5
       rw [(hAR1 5 (by decide) (by decide)).2] at hH5; exact hH5,
    by rw [hHR3] at hH6; change s4.highR 6 ≤ max (s1.highR 6) r at hH6
       rw [(hAR1 6 (by decide) (by decide)).2] at hH6; exact hH6,
    by rw [hHR3] at hH7; change s4.highR 7 ≤ max (s1.highR 7) r at hH7
       rw [(hAR1 7 (by decide) (by decide)).2] at hH7; exact hH7,
    by rw [hHR3] at hH14; change s4.highR 14 ≤ max (s1.highR 14) r at hH14
       rw [(hAR1 14 (by decide) (by decide)).2] at hH14; exact hH14,
    by rw [hHR3] at hH15; change s4.highR 15 ≤ max (s1.highR 15) r at hH15
       rw [(hAR1 15 (by decide) (by decide)).2] at hH15; exact hH15,
    fun reg hreg ↦ by
      rw [hRR4 reg hreg, hRR3 reg (by rcases hreg with h | ⟨h1, _⟩ <;> omega)]
      simp [s2, hRR1],
    fun reg hreg ↦ by
      rw [hRN4 reg hreg, hRN3 reg (Or.inl hreg)]
      simp [s2, show reg ≠ 20 by intro h; subst h; omega,
        hRN1 reg (by intro h; subst h; omega) (by intro h; subst h; omega)
          (by intro h; subst h; omega) (by intro h; subst h; omega)],
    by omega⟩

/-! ## Section 2: Complete Area FPTAS Program (`fptasAreaStmt`) and Theorem 4 -/

/-- Complete pure algebraic Real-RAM program (`Stmt false`) computing a `(1 - ε)`-approximation of
the largest-area convex `≤ k`-gon inside a 1.5D terrain `T`.
Input: `RealRAMState.ofTerrainParam T k ε`.
Output: vertices `ws` in `arrR 14, 15[0..regN 31 - 1]` and `polyArea ws` in `regR 31`. -/
@[expose] def fptasAreaStmt : Stmt false :=
  seqList [
    .setN 31 (.const 0),
    .setR 31 (.const 0),
    buildSegTreeStmt,
    buildAreaPrevNextStmt,
    .ite (.nle (.reg 1) (.add (.reg 0) (.const 3)))
      (.setN 3 (.reg 1))
      (.setN 3 (.add (.reg 0) (.const 3))),
    .setN 4 (.ceil (.div (.const 900) (.reg 0))),
    .setN 6 (.mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1))),
    Stmt.forRange 7 (.const 0) (.reg 2) (seqList [
      computeAreaBoxStmt,
      Stmt.ifThen (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) (
        Stmt.forRange 8 (.const 3) (.add (.reg 3) (.const 1))
          (combOdometerLoop areaEvalBodyStmt)
      )
    ])
  ]

/-- Fixed combinatorial constant `A^A` with `A = 902^2` for uniform area-grid counting. -/
def areaCombConst : ℕ := (902 ^ 2) ^ (902 ^ 2)

private theorem one_le_areaCombConst : 1 ≤ areaCombConst :=
  Nat.one_le_pow _ _ (by decide)

private theorem fptasArea_time_bound_aux {m k vc steps S_choose K : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hvc_lo : m + 1 ≤ vc) (hvc3 : 3 ≤ vc)
    (hK : 1 ≤ K) :
    let N := m + 1
    let L := Nat.clog 2 N
    let k_eff := min k (m + 3)
    let B_step := (510 * (L + 1) ^ 2 + 250) * (k_eff + 1) ^ 2 + 565 * k_eff + 405
    let B_rloop := S_choose * B_step + 15 * k_eff + 25
    let B_box := 200 + 8 + (k_eff + 1) * (10 + B_rloop) + 20
    (S_choose : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (K : ℝ) * ε ^ (-(2 * (k : ℤ))) →
    steps ≤ N * (8 + B_box) + 250 * (L + 1) * N + 160 * N + 140 →
    (steps : ℝ) ≤ ((40000 * K : ℕ) : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
      (vc : ℝ) * ((Nat.clog 2 vc + 1 : ℕ) : ℝ) ^ 2 := by
  intro N L k_eff B_step B_rloop B_box hS_le htot_nat
  have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
  set Lvc : ℕ := Nat.clog 2 vc
  have hL_le : L + 1 ≤ Lvc + 1 := Nat.add_le_add_right (Nat.clog_mono_right 2 hvc_lo) 1
  have hL_r : ((L + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hL_le
  have hL_ge1 : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Lvc
  have hN_r : (N : ℝ) ≤ (vc : ℝ) := Nat.cast_le.mpr hvc_lo
  have hvc_ge1 : (1 : ℝ) ≤ (vc : ℝ) := by exact_mod_cast (by omega : 1 ≤ vc)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  have hk_eff_r : ((k_eff + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : ((k_eff + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have heps_ge1 : (1 : ℝ) ≤ ε ^ (-(2 * (k : ℤ))) := by
    rw [zpow_neg]
    refine (one_le_inv₀ (zpow_pos hε _)).mpr ?_
    exact_mod_cast pow_le_one₀ hε.le hε1 (n := 2 * k)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hLsq_ge1 : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hL_ge1
  have hksq_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hKE : (1 : ℝ) ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) :=
    one_le_mul_of_one_le_of_one_le hK_ge1 heps_ge1
  have hKEL : (1 : ℝ) ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hKE hLsq_ge1
  have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
  have hk4_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk_ge1
  have hk7_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 7 := one_le_pow₀ hk_ge1
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk_ge1 (by decide : 1 ≤ 3)
  have hk3_le_k4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk_ge1 (by decide : 3 ≤ 4)
  have hk4_le_k7 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 7 := pow_le_pow_right₀ hk_ge1 (by decide : 4 ≤ 7)
  have hBstep_le : (B_step : ℝ) ≤ 2000 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 := by
    have h1 : (B_step : ℝ) = (510 * ((L + 1 : ℕ) : ℝ) ^ 2 + 250) * ((k_eff + 1 : ℕ) : ℝ) ^ 2 +
        565 * (k_eff : ℝ) + 405 := by dsimp only [B_step]; push_cast; ring
    rw [h1]
    have hLsq : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL_r 2
    have hksq : ((k_eff + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_eff_r 2
    have hke_le : (k_eff : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      have hke : (k_eff : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_eff_le
      have hk_sq : (2 * (k : ℝ)) ≤ (2 * (k : ℝ)) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * (k : ℝ))
          (by decide : 1 ≤ 2)
      linarith
    have hA : 510 * ((L + 1 : ℕ) : ℝ) ^ 2 + 250 ≤ 760 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      linarith [hLsq, hLsq_ge1]
    have hAB := mul_le_mul hA hksq (sq_nonneg _) (by positivity)
    have h1_le_prod : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hLsq_ge1 hksq_ge1
    have hke_prod : (k_eff : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hLsq_ge1 (sq_nonneg (2 * (k : ℝ)))
      linarith
    linarith
  have hbase3_ge_k : (k : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) *
      ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hKEL (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    have heq : (k : ℝ) ^ 3 * ((K : ℝ) * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2) =
        (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by ring
    linarith
  have hBrloop_le : (B_rloop : ℝ) ≤
      16100 * (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (B_rloop : ℝ) = (S_choose : ℝ) * (B_step : ℝ) + 15 * (k_eff : ℝ) + 25 := by
      dsimp only [B_rloop]; push_cast; ring
    rw [h1]
    have hSB : (S_choose : ℝ) * (B_step : ℝ) ≤
        ((2 * (k : ℝ)) * (K : ℝ) * ε ^ (-(2 * (k : ℤ)))) *
          (2000 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) :=
      mul_le_mul (hS_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk1_le (Nat.cast_nonneg _)) (zpow_nonneg hε.le _)))
        hBstep_le (Nat.cast_nonneg _) (by positivity)
    have hprod : ((2 * (k : ℝ)) * (K : ℝ) * ε ^ (-(2 * (k : ℤ)))) *
          (2000 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) =
        16000 * (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) *
          ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hke_k : (k_eff : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_eff_le
    linarith [hSB, hprod, hke_k, hbase3_ge_k, hk_ge2]
  have hBbox_le : (B_box : ℝ) ≤
      34000 * (K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (B_box : ℝ) = 200 + 8 + ((k_eff + 1 : ℕ) : ℝ) * (10 + (B_rloop : ℝ)) + 20 := by
      dsimp only [B_box]; push_cast; ring
    rw [h1]
    have hbase_ge1 : (1 : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) *
        ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by linarith [hbase3_ge_k, hk_ge2]
    have h10 : 10 + (B_rloop : ℝ) ≤
        16200 * (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      linarith [hBrloop_le, hbase_ge1]
    have hmul := mul_le_mul hk_eff_r h10 (by positivity) (by positivity)
    have hmul_eq : (2 * (k : ℝ)) * (16200 * (K : ℝ) * (k : ℝ) ^ 3 *
          ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2) =
        32400 * (K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) *
          ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hk3_k4 : (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 ≤
        (K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      have hfac : 0 ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hk3_le_k4 hfac
      linarith
    linarith [hmul, hmul_eq, hk3_k4, hbase_ge1]
  have htot_r : (steps : ℝ) ≤
      (N : ℝ) * (8 + (B_box : ℝ)) + 250 * ((L + 1 : ℕ) : ℝ) * (N : ℝ) + 160 * (N : ℝ) + 140 := by
    exact_mod_cast htot_nat
  set U : ℝ := (K : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
    (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2
  have hbase4 : (K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) *
      ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (vc : ℝ) ≤ U := by
    have hfac : 0 ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) * (vc : ℝ) *
        ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hk4_le_k7 hfac
    dsimp only [U]; linarith
  have hU_ge_nL2 : (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 ≤ U := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) := by
      have := one_le_mul_of_one_le_of_one_le hKE hk7_ge1
      linarith
    have hfac : 0 ≤ (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h1 hfac
    dsimp only [U]; linarith
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have := one_le_mul_of_one_le_of_one_le hvc_ge1 hLsq_ge1
    linarith [hU_ge_nL2]
  have hN_Bbox : (N : ℝ) * (8 + (B_box : ℝ)) ≤ 34008 * U := by
    have h1_le : (1 : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) *
        ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      have := one_le_mul_of_one_le_of_one_le hKEL hk4_ge1
      linarith
    have h1 : 8 + (B_box : ℝ) ≤
        34008 * ((K : ℝ) * (k : ℝ) ^ 4 * ε ^ (-(2 * (k : ℤ))) *
          ((Lvc + 1 : ℕ) : ℝ) ^ 2) := by linarith [hBbox_le, h1_le]
    have h2 := mul_le_mul hN_r h1 (by positivity) (by positivity)
    linarith [h2, hbase4]
  have hlin1 : 250 * ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ 250 * U := by
    have hLsq : ((L + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      have hpow : ((Lvc + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by decide : 1 ≤ 2)
      linarith
    have h1 := mul_le_mul hLsq hN_r (Nat.cast_nonneg _) (by positivity)
    linarith [h1, hU_ge_nL2]
  have hlin2 : 160 * (N : ℝ) ≤ 160 * U := by
    have h1 := mul_le_mul hN_r hLsq_ge1 (by norm_num) (Nat.cast_nonneg _)
    linarith [h1, hU_ge_nL2]
  have hcast : ((40000 * K : ℕ) : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
      (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 = 40000 * U := by
    dsimp only [U]; push_cast; ring
  rw [hcast]; linarith [htot_r, hN_Bbox, hlin1, hlin2, hU_ge1]

private theorem area_sum_choose_bound {m k : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let k_eff := min k (m + 3)
    let M := Nat.ceil (900 / ε)
    let totalGrid := (M + 1) * (M + 1)
    ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (areaCombConst : ℝ) * ε ^ (-(2 * (k : ℤ))) := by
  intro k_eff M totalGrid
  have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
  have hM_le : (M : ℝ) + 1 ≤ 902 / ε := by
    have h1 : (M : ℝ) < 900 / ε + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) hε.le)
    have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have h3 : 900 / ε + 1 / ε + 1 / ε = 902 / ε := by ring
    linarith
  have hG_le : (totalGrid : ℝ) ≤ ((902 ^ 2 : ℕ) : ℝ) * ε ^ (-2 : ℤ) := by
    have h1 : (totalGrid : ℝ) = ((M : ℝ) + 1) ^ 2 := by
      dsimp only [totalGrid]; push_cast; ring
    rw [h1]
    have h2 : ((M : ℝ) + 1) ^ 2 ≤ (902 / ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_le 2
    have h3 : (902 / ε) ^ 2 = ((902 ^ 2 : ℕ) : ℝ) * ε ^ (-2 : ℤ) := by
      rw [div_pow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_mul_inv]
      push_cast; ring
    exact h2.trans_eq h3
  have h1 := sum_choose_le_uniform (N := totalGrid) (k := k_eff) (A := 902 ^ 2) hε hε1 hG_le
  have hk_cast : ((k_eff + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k_eff + 1 ≤ k + 1)
  have hpow_le : ε ^ (-(2 * (k_eff : ℤ))) ≤ ε ^ (-(2 * (k : ℤ))) := by
    rw [zpow_neg, zpow_neg]
    refine inv_anti₀ (zpow_pos hε _) ?_
    exact_mod_cast pow_le_pow_of_le_one hε.le hε1 (by omega : 2 * k_eff ≤ 2 * k)
  have hK_nn : (0 : ℝ) ≤ (areaCombConst : ℝ) := Nat.cast_nonneg _
  have h1' : ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ) ≤
      ((k_eff + 1 : ℕ) : ℝ) * (areaCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) := h1
  calc ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ)
      ≤ ((k_eff + 1 : ℕ) : ℝ) * (areaCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) := h1'
    _ ≤ ((k + 1 : ℕ) : ℝ) * (areaCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_cast hK_nn)
          (zpow_nonneg hε.le _)
    _ ≤ ((k + 1 : ℕ) : ℝ) * (areaCombConst : ℝ) * ε ^ (-(2 * (k : ℤ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Full Hoare correctness, time, and space verification of `fptasAreaStmt`. -/
theorem exec_fptasAreaStmt (T : Terrain) {k : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ σ' steps, Exec fptasAreaStmt (RealRAMState.ofTerrainParam T k ε) σ' steps ∧
      let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
        mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
      IsConvexPolygonInTerrain T k ws ∧
      (1 - ε) * maxKGonArea T k ≤ polyArea ws ∧
      σ'.regR 31 = polyArea ws ∧
      (steps : ℝ) ≤ ((40000 * areaCombConst : ℕ) : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
        (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 ∧
      σ'.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
  set σ₀ := RealRAMState.ofTerrainParam T k ε
  set N := T.m + 1
  set L := Nat.clog 2 N
  set k_eff := min k (T.m + 3)
  set M := Nat.ceil (900 / ε)
  set totalGrid := (M + 1) * (M + 1)
  have hT0 : TerrainLoaded T σ₀ := by
    refine ⟨by simp [σ₀],
      fun i ↦ by
        simp only [σ₀, RealRAMState.ofTerrainParam_arrR, RealRAMState.ofTerrain_arrR,
          ↓reduceIte, i.isLt, ↓reduceDIte],
      fun i ↦ by
        simp only [σ₀, RealRAMState.ofTerrainParam_arrR, RealRAMState.ofTerrain_arrR,
          show (1 : Fin 16) ≠ 0 by decide, ↓reduceIte, i.isLt, ↓reduceDIte]⟩
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
  have hk_eff_ge2 : 2 ≤ k_eff := by
    have := T.hm; dsimp only [k_eff]; omega
  have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
  have hk_eff_le_m3 : k_eff ≤ T.m + 3 := Nat.min_le_right _ _
  -- Phase 0: Initialize `regN 31 := 0`, `regR 31 := 0`.
  let s0a := σ₀.writeRegN 31 0
  let s0 := s0a.writeRegR 31 0
  have he0a : Exec (b := false) (.setN 31 (.const 0)) σ₀ s0a 2 := .setN _ _ _
  have he0b : Exec (b := false) (.setR 31 (.const 0)) s0a s0 2 := .setR _ _ _
  have hT_s0 : TerrainLoaded T s0 := hT0
  have hBest_s0 : BestAreaInv T k_eff s0 := by
    refine ⟨⟨by simp [s0, s0a], Or.inl (by simp [s0, s0a]), by simp [s0, s0a]⟩, ?_⟩
    simp [s0, s0a]
  -- Phase 1: Build static lower-hull segment tree (`buildSegTreeStmt`).
  obtain ⟨s1, t_st, he_st, hST1, hAN1, hH4_1, hH5_1, hAR1, hHR1, hRR1, hRN_lo1, hRN_hi1, ht_st⟩ :=
    exec_buildSegTreeStmt T s0 hT_s0
  have hBest_s1 : BestAreaInv T k_eff s1 := by
    simpa [BestAreaInv, hRN_hi1 31 (by decide), hRR1, hAR1] using hBest_s0
  -- Phase 2: Precompute `prevLowerIdx` and `nextLowerIdx` (`buildAreaPrevNextStmt`).
  obtain ⟨s2, t_pn, he_pn, hPN2, hAN2, hH0_2, hH1_2, hH2_2, hAR2, hHR2, hRR2, hRN2, ht_pn⟩ :=
    exec_buildAreaPrevNextStmt T s1 hST1.1 hST1.2.1
  have hST2 : SegTreeInv T s2 := by
    refine ⟨⟨by rw [hRN2 0 (by decide) (by decide) (by decide)]; exact hST1.1.1,
        fun i ↦ by rw [hAR2]; exact hST1.1.2.1 i,
        fun i ↦ by rw [hAR2]; exact hST1.1.2.2 i⟩,
      by rw [hRN2 2 (by decide) (by decide) (by decide)]; exact hST1.2.1,
      by rw [hRN2 5 (by decide) (by decide) (by decide)]; exact hST1.2.2.1,
      fun lev hlev bk hbk ↦ by
        have h0 := hST1.2.2.2 lev hlev bk hbk
        have ha4 := (hAN2 4 (by decide) (by decide) (by decide)).1
        have ha5 := (hAN2 5 (by decide) (by decide) (by decide)).1
        simpa [blockHullInv_iff, hAR2, ha4, ha5] using h0⟩
  have hBest_s2 : BestAreaInv T k_eff s2 := by
    simpa [BestAreaInv, hRN2 31 (by decide) (by decide) (by decide), hRR2, hAR2] using hBest_s1
  -- Phase 3: Compute `regN 3 := k_eff`, `regN 4 := M`, `regN 6 := totalGrid`.
  have h1_s2 : s2.regN 1 = k := by
    rw [hRN2 1 (by decide) (by decide) (by decide),
      hRN_lo1 1 (by decide) (by decide) (by decide)]
    simp [s0, s0a, σ₀]
  have hR0_s2 : s2.regR 0 = ε := by
    rw [hRR2, hRR1]; simp [s0, s0a, σ₀]
  let s3 := s2.writeRegN 3 k_eff
  have he_k : ∃ t_k, Exec (b := false)
      (.ite (.nle (.reg 1) (.add (.reg 0) (.const 3)))
        (.setN 3 (.reg 1)) (.setN 3 (.add (.reg 0) (.const 3)))) s2 s3 t_k ∧ t_k ≤ 12 := by
    by_cases hle : k ≤ T.m + 3
    · have hct : evalB (.nle (.reg 1) (.add (.reg 0) (.const 3))) s2 = true := by
        simp [evalN, h1_s2, hST2.1.1, hle]
      have h := Exec.setN (b := false) 3 (.reg 1) s2
      have hv : evalN (.reg 1) s2 = k_eff := by
        dsimp only [k_eff]; rw [evalN, h1_s2, Nat.min_eq_left hle]
      rw [hv] at h
      have hc : costB (.nle (.reg 1) (.add (.reg 0) (.const 3))) = 5 := rfl
      have hcn : costN (.reg 1) = 1 := rfl
      exact ⟨_, .iteTrue hct h, by rw [hc, hcn]; omega⟩
    · have hcf : evalB (.nle (.reg 1) (.add (.reg 0) (.const 3))) s2 = false := by
        simp [evalN, h1_s2, hST2.1.1, hle]
      have h := Exec.setN (b := false) 3 (.add (.reg 0) (.const 3)) s2
      have hv : evalN (.add (.reg 0) (.const 3)) s2 = k_eff := by
        dsimp only [k_eff]; simp [evalN, hST2.1.1, Nat.min_eq_right (by omega : T.m + 3 ≤ k)]
      rw [hv] at h
      have hc : costB (.nle (.reg 1) (.add (.reg 0) (.const 3))) = 5 := rfl
      have hcn : costN (.add (.reg 0) (.const 3)) = 3 := rfl
      exact ⟨_, .iteFalse hcf h, by rw [hc, hcn]; omega⟩
  obtain ⟨t_k, he_keff, ht_k⟩ := he_k
  let s4 := s3.writeRegN 4 M
  let s5 := s4.writeRegN 6 totalGrid
  have he_M : Exec (b := false) (.setN 4 (.ceil (.div (.const 900) (.reg 0)))) s3 s4 5 := by
    have h := Exec.setN (b := false) 4 (.ceil (.div (.const 900) (.reg 0))) s3
    have hv : evalN (.ceil (.div (.const 900) (.reg 0))) s3 = M := by
      simp [evalN, evalR, s3, hR0_s2, M]
    rwa [hv] at h
  have he_G : Exec (b := false)
      (.setN 6 (.mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1)))) s4 s5 8 := by
    have h := Exec.setN (b := false) 6
      (.mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1))) s4
    have hv : evalN (.mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1))) s4 =
        totalGrid := by simp [evalN, s4, totalGrid]
    rwa [hv] at h
  -- Phase 4: Outer loop over canonical vertex-slab boxes `i = 0..N-1`.
  let S_choose : ℕ := ∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r
  let B_step : ℕ := (510 * (L + 1) ^ 2 + 250) * (k_eff + 1) ^ 2 + 565 * k_eff + 405
  let B_rloop : ℕ := S_choose * B_step + 15 * k_eff + 25
  let B_box : ℕ := 200 + 8 + (k_eff + 1) * (10 + B_rloop) + 20
  let BoxDone : Fin N → RealRAMState → Prop := fun i σ ↦
    0 < (areaCanonBox T i).2.1 → 0 < (areaCanonBox T i).2.2 →
    ∀ idxs : List ℕ,
      idxs.Pairwise (· < ·) → 3 ≤ idxs.length → idxs.length ≤ k_eff →
      (∀ idx ∈ idxs, idx < totalGrid) →
      (∀ p ∈ idxs.map (decodeBoxGridPt (areaCanonBox T i).1
          (areaCanonBox T i).2.1 (areaCanonBox T i).2.2 M),
        ∀ q ∈ idxs.map (decodeBoxGridPt (areaCanonBox T i).1
          (areaCanonBox T i).2.1 (areaCanonBox T i).2.2 M), T.Visible p q) →
      polyArea (andrewHull (idxs.map (decodeBoxGridPt (areaCanonBox T i).1
        (areaCanonBox T i).2.1 (areaCanonBox T i).2.2 M))) ≤ σ.regR 31
  let OuterInv : ℕ → RealRAMState → Prop := fun i σ ↦
    SegTreeInv T σ ∧ AreaPrevNextInv T σ ∧ BestAreaInv T k_eff σ ∧
    σ.regN 3 = k_eff ∧ σ.regN 4 = M ∧ σ.regN 6 = totalGrid ∧
    (∀ id : Fin 16, id ≠ 0 → id ≠ 1 → id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 →
      σ.arrN id = s5.arrN id ∧ σ.highN id = s5.highN id) ∧
    (∀ id : Fin 16, id ≠ 3 → σ.arrN id = s5.arrN id ∧ σ.highN id = s5.highN id) ∧
    σ.highN 3 ≤ max (s5.highN 3) k_eff ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
      id ≠ 14 → id ≠ 15 → σ.arrR id = s5.arrR id ∧ σ.highR id = s5.highR id) ∧
    (∀ id : Fin 16, σ.highR id ≤ max (s5.highR id) k_eff) ∧
    ∀ j : Fin N, j.val < i → BoxDone j σ
  have hST5 : SegTreeInv T s5 := by
    refine ⟨⟨by simp [s5, s4, s3, hST2.1.1], hST2.1.2.1, hST2.1.2.2⟩,
      by simp [s5, s4, s3, hST2.2.1], by simp [s5, s4, s3, hST2.2.2.1], hST2.2.2.2⟩
  have hPN5 : AreaPrevNextInv T s5 := hPN2
  have hBest5 : BestAreaInv T k_eff s5 := hBest_s2
  have hOuter := exec_forRange (b := false) (r := 7) (lo := .const 0) (hi := .reg 2)
    (body := seqList [
      computeAreaBoxStmt,
      Stmt.ifThen (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) (
        Stmt.forRange 8 (.const 3) (.add (.reg 3) (.const 1))
          (combOdometerLoop areaEvalBodyStmt)
      )
    ]) OuterInv B_box s5 (by simp [evalN]) (by simp [evalN])
    ⟨hST5, hPN5, hBest5, by simp [s5, s4, s3], by simp [s5, s4], by simp [s5],
      fun _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
      fun _ _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ le_max_left _ _,
      fun j hj ↦ by simp [evalN] at hj⟩
    (fun i σ _ hi_lt h7 _ hOI ↦ by
      rcases hOI with ⟨hSTσ, hPNσ, hBestσ, h3σ, h4σ, h6σ, hAN_o, hAN_3, hH3σ, hAR_o, hHR_all,
        hDone_prev⟩
      have hi_N : i < N := by rw [evalN, hST5.2.1] at hi_lt; exact hi_lt
      let iFin : Fin N := ⟨i, hi_N⟩
      obtain ⟨σ1, t_cb, he_cb, hX0, hWB, hY1, hdx, hdy, hAR1, hAN1, hHR1, hHN1, hRR1, hRN1,
        ht_cb⟩ := exec_computeAreaBoxStmt T (i := iFin) σ hSTσ.1 hPNσ h7
      rw [h4σ] at hdx hdy
      set X0 := (areaCanonBox T iFin).1
      set W_B := (areaCanonBox T iFin).2.1
      set Y1 := (areaCanonBox T iFin).2.2
      have hST1' : SegTreeInv T σ1 := ⟨⟨by rw [hRN1 0 (by decide) (by decide)]; exact hSTσ.1.1,
          fun j ↦ by rw [hAR1]; exact hSTσ.1.2.1 j, fun j ↦ by rw [hAR1]; exact hSTσ.1.2.2 j⟩,
        by rw [hRN1 2 (by decide) (by decide)]; exact hSTσ.2.1,
        by rw [hRN1 5 (by decide) (by decide)]; exact hSTσ.2.2.1,
        fun lev hlev bk hbk ↦ by
          simpa [blockHullInv_iff, hAR1, hAN1] using hSTσ.2.2.2 lev hlev bk hbk⟩
      have hPN1' : AreaPrevNextInv T σ1 := by simpa [areaPrevNextInv_iff, hAN1] using hPNσ
      have hBest1' : BestAreaInv T k_eff σ1 := by
        simpa [BestAreaInv, hRN1 31 (by decide) (by decide), hRR1 31 (by decide), hAR1] using hBestσ
      have h3_1 : σ1.regN 3 = k_eff := by rw [hRN1 3 (by decide) (by decide), h3σ]
      have h4_1 : σ1.regN 4 = M := by rw [hRN1 4 (by decide) (by decide), h4σ]
      have h6_1 : σ1.regN 6 = totalGrid := by rw [hRN1 6 (by decide) (by decide), h6σ]
      have h7_1 : σ1.regN 7 = i := by rw [hRN1 7 (by decide) (by decide), h7]
      have hR31_1 : σ1.regR 31 = σ.regR 31 := hRR1 31 (by decide)
      by_cases hposB : 0 < W_B ∧ 0 < Y1
      · have hctB : evalB (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) σ1 =
            true := by
          simp only [evalB_band, evalB_rlt, evalR, hWB, hY1, Bool.and_eq_true]
          exact ⟨decide_eq_true hposB.1, decide_eq_true hposB.2⟩
        -- Inner `r`-loop: `forRange 8 3 (k_eff + 1) (combOdometerLoop areaEvalBodyStmt)`
        let RInv : ℕ → RealRAMState → Prop := fun r τ ↦
          SegTreeInv T τ ∧ AreaPrevNextInv T τ ∧ BestAreaInv T k_eff τ ∧
          σ.regR 31 ≤ τ.regR 31 ∧
          τ.regN 3 = k_eff ∧ τ.regN 4 = M ∧ τ.regN 6 = totalGrid ∧ τ.regN 7 = i ∧
          τ.regR 1 = X0 ∧ τ.regR 2 = W_B ∧ τ.regR 3 = Y1 ∧
          τ.regR 4 = W_B / (M : ℝ) ∧ τ.regR 5 = Y1 / (M : ℝ) ∧
          (∀ id : Fin 16, id ≠ 3 → τ.arrN id = s5.arrN id ∧ τ.highN id = s5.highN id) ∧
          τ.highN 3 ≤ max (s5.highN 3) k_eff ∧
          (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
            id ≠ 14 → id ≠ 15 → τ.arrR id = s5.arrR id ∧ τ.highR id = s5.highR id) ∧
          (∀ id : Fin 16, τ.highR id ≤ max (s5.highR id) k_eff) ∧
          ∀ idxs : List ℕ, idxs.Pairwise (· < ·) → 3 ≤ idxs.length → idxs.length < r →
            (∀ idx ∈ idxs, idx < totalGrid) →
            let ps := idxs.map (decodeBoxGridPt X0 W_B Y1 M)
            (∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q) →
            polyArea (andrewHull ps) ≤ τ.regR 31
        have hRloop := exec_forRange (b := false) (r := 8) (lo := .const 3)
          (hi := .add (.reg 3) (.const 1)) (body := combOdometerLoop areaEvalBodyStmt)
          RInv B_rloop σ1 (by simp [evalN, h3_1]; omega) (by simp [evalN])
          ⟨⟨⟨by simp [hST1'.1.1], hST1'.1.2.1, hST1'.1.2.2⟩, by simp [hST1'.2.1],
              by simp [hST1'.2.2.1], hST1'.2.2.2⟩,
            hPN1', hBest1', by simp [hR31_1], by simp [h3_1], by simp [h4_1], by simp [h6_1],
            by simp [h7_1],
            by rw [RealRAMState.writeRegN_regR]; exact hX0,
            by rw [RealRAMState.writeRegN_regR]; exact hWB,
            by rw [RealRAMState.writeRegN_regR]; exact hY1,
            by rw [RealRAMState.writeRegN_regR]; exact hdx,
            by rw [RealRAMState.writeRegN_regR]; exact hdy,
            fun id hid ↦ by
              rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN, hAN1, hHN1]
              exact hAN_3 id hid,
            by rw [RealRAMState.writeRegN_highN, hHN1]; exact hH3σ,
            fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
              rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR, hAR1, hHR1]
              exact hAR_o id h2 h3 h4 h5 h6 h7 h14 h15,
            fun id ↦ by rw [RealRAMState.writeRegN_highR, hHR1]; exact hHR_all id,
            fun idxs _ h3 hlt ↦ by simp [evalN] at hlt; omega⟩
          (fun r τ hr_lo hr_hi h8 _ hRI ↦ by
            rcases hRI with ⟨hSTτ, hPNτ, hBestτ, hmonoτ, h3τ, h4τ, h6τ, h7τ, hX0τ, hWBτ, hY1τ,
              hdxτ, hdyτ, hANτ, hH3τ, hARτ, hHRτ, hDone_r⟩
            have hr_ge3 : 3 ≤ r := by simpa [evalN] using hr_lo
            have hr_le_k : r ≤ k_eff := by simp [evalN, h3_1] at hr_hi; omega
            let OdoInv : RealRAMState → Prop := fun ρ ↦
              SegTreeInv T ρ ∧ AreaPrevNextInv T ρ ∧ BestAreaInv T k_eff ρ ∧
              τ.regR 31 ≤ ρ.regR 31 ∧
              ρ.regN 3 = k_eff ∧ ρ.regN 4 = M ∧ ρ.regN 6 = totalGrid ∧ ρ.regN 7 = i ∧
              ρ.regN 8 = r ∧
              ρ.regR 1 = X0 ∧ ρ.regR 2 = W_B ∧ ρ.regR 3 = Y1 ∧
              ρ.regR 4 = W_B / (M : ℝ) ∧ ρ.regR 5 = Y1 / (M : ℝ) ∧
              (∀ id : Fin 16, id ≠ 3 → ρ.arrN id = s5.arrN id ∧ ρ.highN id = s5.highN id) ∧
              ρ.highN 3 ≤ max (s5.highN 3) k_eff ∧
              (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
                id ≠ 14 → id ≠ 15 → ρ.arrR id = s5.arrR id ∧ ρ.highR id = s5.highR id) ∧
              (∀ id : Fin 16, ρ.highR id ≤ max (s5.highR id) k_eff)
            let DoneC : List ℕ → RealRAMState → Prop := fun c ρ ↦
              let ps := c.map (decodeBoxGridPt X0 W_B Y1 M)
              (∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q) → polyArea (andrewHull ps) ≤ ρ.regR 31
            let B_r : ℕ := (510 * (L + 1) ^ 2 + 250) * (r + 1) ^ 2 + 520 * r + 350
            have hodo := exec_combOdometerLoop (body := areaEvalBodyStmt) (N := totalGrid) (r := r)
              (B := B_r) OdoInv DoneC τ h6τ h8
              (fun ρ hANρ hH3ρ hARρ hHRρ hRRρ hRNρ ↦
                ⟨⟨⟨by rw [hRNρ 0 (by decide) (by decide)]; exact hSTτ.1.1,
                    fun j ↦ by rw [hARρ]; exact hSTτ.1.2.1 j,
                    fun j ↦ by rw [hARρ]; exact hSTτ.1.2.2 j⟩,
                  by rw [hRNρ 2 (by decide) (by decide)]; exact hSTτ.2.1,
                  by rw [hRNρ 5 (by decide) (by decide)]; exact hSTτ.2.2.1,
                  fun lev hlev bk hbk ↦ by
                    have h0 := hSTτ.2.2.2 lev hlev bk hbk
                    simpa [blockHullInv_iff, hARρ, (hANρ 4 (by decide)).1,
                      (hANρ 5 (by decide)).1] using h0⟩,
                  ⟨fun j ↦ by rw [(hANρ 0 (by decide)).1]; exact hPNτ.1 j,
                   fun j ↦ by rw [(hANρ 1 (by decide)).1]; exact hPNτ.2 j⟩,
                  by simpa [BestAreaInv, hRNρ 31 (by decide) (by decide), hRRρ, hARρ] using hBestτ,
                  by rw [hRRρ],
                  by rw [hRNρ 3 (by decide) (by decide), h3τ],
                  by rw [hRNρ 4 (by decide) (by decide), h4τ],
                  by rw [hRNρ 6 (by decide) (by decide), h6τ],
                  by rw [hRNρ 7 (by decide) (by decide), h7τ],
                  by rw [hRNρ 8 (by decide) (by decide), h8],
                  by rw [hRRρ, hX0τ], by rw [hRRρ, hWBτ], by rw [hRRρ, hY1τ],
                  by rw [hRRρ, hdxτ], by rw [hRRρ, hdyτ],
                  fun id hid ↦ by rw [(hANρ id hid).1, (hANρ id hid).2]; exact hANτ id hid,
                  hH3ρ.trans (max_le hH3τ (le_max_of_le_right hr_le_k)),
                  fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
                    rw [hARρ, hHRρ]; exact hARτ id h2 h3 h4 h5 h6 h7 h14 h15,
                  fun id ↦ by rw [hHRρ]; exact hHRτ id⟩)
              (fun ρ₁ ρ₂ hI₁ hANρ hH3ρ hARρ hHRρ hRRρ hRNρ ↦ by
                rcases hI₁ with ⟨hST₁, hPN₁, hBest₁, hm₁, h3₁, h4₁, h6₁, h7₁, h8₁, hX₁, hW₁, hY₁,
                  hdx₁, hdy₁, hAN₁, hH3₁, hAR₁, hHR₁⟩
                refine ⟨⟨⟨⟨by rw [hRNρ 0 (by decide) (by decide) (by decide) (by decide)]
                              exact hST₁.1.1,
                      fun j ↦ by rw [hARρ]; exact hST₁.1.2.1 j,
                      fun j ↦ by rw [hARρ]; exact hST₁.1.2.2 j⟩,
                    by rw [hRNρ 2 (by decide) (by decide) (by decide) (by decide)]; exact hST₁.2.1,
                    by rw [hRNρ 5 (by decide) (by decide) (by decide) (by decide)]
                       exact hST₁.2.2.1,
                    fun lev hlev bk hbk ↦ by
                      have h0 := hST₁.2.2.2 lev hlev bk hbk
                      simpa [blockHullInv_iff, hARρ, (hANρ 4 (by decide)).1,
                        (hANρ 5 (by decide)).1] using h0⟩,
                  ⟨fun j ↦ by rw [(hANρ 0 (by decide)).1]; exact hPN₁.1 j,
                   fun j ↦ by rw [(hANρ 1 (by decide)).1]; exact hPN₁.2 j⟩,
                  by simpa [BestAreaInv, hRNρ 31 (by decide) (by decide) (by decide) (by decide),
                      hRRρ, hARρ] using hBest₁,
                  by rw [hRRρ]; exact hm₁,
                  by rw [hRNρ 3 (by decide) (by decide) (by decide) (by decide), h3₁],
                  by rw [hRNρ 4 (by decide) (by decide) (by decide) (by decide), h4₁],
                  by rw [hRNρ 6 (by decide) (by decide) (by decide) (by decide), h6₁],
                  by rw [hRNρ 7 (by decide) (by decide) (by decide) (by decide), h7₁],
                  by rw [hRNρ 8 (by decide) (by decide) (by decide) (by decide), h8₁],
                  by rw [hRRρ, hX₁], by rw [hRRρ, hW₁], by rw [hRRρ, hY₁],
                  by rw [hRRρ, hdx₁], by rw [hRRρ, hdy₁],
                  fun id hid ↦ by rw [(hANρ id hid).1, (hANρ id hid).2]; exact hAN₁ id hid,
                  hH3ρ.trans (max_le hH3₁ (le_max_of_le_right hr_le_k)),
                  fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
                    rw [hARρ, hHRρ]; exact hAR₁ id h2 h3 h4 h5 h6 h7 h14 h15,
                  fun id ↦ by rw [hHRρ]; exact hHR₁ id⟩,
                  fun d hd hvis ↦ by rw [hRRρ]; exact hd hvis⟩)
              (fun ρ hIρ h6ρ h8ρ h9ρ hval ↦ by
                rcases hIρ with ⟨hSTρ, hPNρ, hBestρ, hmρ, h3ρ, h4ρ, _, h7ρ, _, hXρ, hWρ, hYρ,
                  hdxρ, hdyρ, hANρ, hH3ρ, hARρ, hHRρ⟩
                obtain ⟨ρ₁, dt, he_b, hBest₁, hmono_b, hdone_b, hAN_b, hHN_b, hAR_b, hH2_b, hH3_b,
                  hH4_b, hH5_b, hH6_b, hH7_b, hH14_b, hH15_b, hRR_b, hRN_b, hdt_b⟩ :=
                  exec_areaEvalBodyStmt T ρ hSTρ hBestρ h4ρ hM_pos h8ρ hr_le_k hXρ
                    hdxρ hdyρ hposB.1 hposB.2 hval.2.1
                have hHR_all₁ : ∀ id : Fin 16, ρ₁.highR id ≤ max (s5.highR id) k_eff := by
                  intro id
                  by_cases h2 : id = 2
                  · subst h2; exact hH2_b.trans (max_le (hHRρ 2) (le_max_of_le_right hr_le_k))
                  · by_cases h3 : id = 3
                    · subst h3; exact hH3_b.trans (max_le (hHRρ 3) (le_max_of_le_right hr_le_k))
                    · by_cases h4 : id = 4
                      · subst h4; exact hH4_b.trans (max_le (hHRρ 4) (le_max_of_le_right hr_le_k))
                      · by_cases h5 : id = 5
                        · subst h5; exact hH5_b.trans (max_le (hHRρ 5) (le_max_of_le_right hr_le_k))
                        · by_cases h6 : id = 6
                          · subst h6
                            exact hH6_b.trans (max_le (hHRρ 6) (le_max_of_le_right hr_le_k))
                          · by_cases h7 : id = 7
                            · subst h7
                              exact hH7_b.trans (max_le (hHRρ 7) (le_max_of_le_right hr_le_k))
                            · by_cases h14 : id = 14
                              · subst h14
                                exact hH14_b.trans (max_le (hHRρ 14) (le_max_of_le_right hr_le_k))
                              · by_cases h15 : id = 15
                                · subst h15
                                  exact hH15_b.trans (max_le (hHRρ 15) (le_max_of_le_right hr_le_k))
                                · rw [(hAR_b id h2 h3 h4 h5 h6 h7 h14 h15).2]; exact hHRρ id
                refine ⟨ρ₁, dt, he_b, hdt_b,
                  ⟨⟨⟨by rw [hRN_b 0 (by decide)]; exact hSTρ.1.1,
                      fun j ↦ by
                        rw [(hAR_b 0 (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)).1]; exact hSTρ.1.2.1 j,
                      fun j ↦ by
                        rw [(hAR_b 1 (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)).1]; exact hSTρ.1.2.2 j⟩,
                    by rw [hRN_b 2 (by decide)]; exact hSTρ.2.1,
                    by rw [hRN_b 5 (by decide)]; exact hSTρ.2.2.1,
                    fun lev hlev bk hbk ↦ by
                      have h0 := hSTρ.2.2.2 lev hlev bk hbk
                      have ha0 := (hAR_b 0 (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)).1
                      have ha1 := (hAR_b 1 (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)).1
                      simpa [blockHullInv_iff, ha0, ha1, hAN_b] using h0⟩,
                  by simpa [areaPrevNextInv_iff, hAN_b] using hPNρ,
                  hBest₁, hmρ.trans hmono_b,
                  by rw [hRN_b 3 (by decide), h3ρ],
                  by rw [hRN_b 4 (by decide), h4ρ],
                  by rw [hRN_b 6 (by decide), h6ρ],
                  by rw [hRN_b 7 (by decide), h7ρ],
                  by rw [hRN_b 8 (by decide), h8ρ],
                  by rw [hRR_b 1 (by decide), hXρ],
                  by rw [hRR_b 2 (by decide), hWρ],
                  by rw [hRR_b 3 (by decide), hYρ],
                  by rw [hRR_b 4 (by decide), hdxρ],
                  by rw [hRR_b 5 (by decide), hdyρ],
                  fun id hid ↦ by rw [hAN_b, hHN_b]; exact hANρ id hid,
                  by rw [hHN_b]; exact hH3ρ,
                  fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
                    rw [(hAR_b id h2 h3 h4 h5 h6 h7 h14 h15).1,
                      (hAR_b id h2 h3 h4 h5 h6 h7 h14 h15).2]
                    exact hARρ id h2 h3 h4 h5 h6 h7 h14 h15,
                  hHR_all₁⟩,
                  hdone_b, fun d hd hvis ↦ (hd hvis).trans hmono_b,
                  by rw [hRN_b 6 (by decide), h6ρ],
                  by rw [hRN_b 8 (by decide), h8ρ],
                  by rw [hRN_b 9 (by decide), h9ρ],
                  fun j _ ↦ by rw [hAN_b]⟩)
            obtain ⟨τ', t_od, he_od, hOI', hDone_od, ht_od⟩ := hodo
            rcases hOI' with ⟨hST', hPN', hBest', hmono', h3', h4', h6', h7', h8', hX', hW', hY',
              hdx', hdy', hAN', hH3', hAR', hHR'⟩
            have ht_le : t_od ≤ B_rloop := by
              have hch : totalGrid.choose r ≤ S_choose :=
                Finset.single_le_sum (f := fun j ↦ totalGrid.choose j)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
              have hB_le : B_r + 45 * r + 55 ≤ B_step := by
                have hsq : (r + 1) ^ 2 ≤ (k_eff + 1) ^ 2 :=
                  Nat.pow_le_pow_left (by omega) 2
                have hm := Nat.mul_le_mul_left (510 * (L + 1) ^ 2 + 250) hsq
                dsimp only [B_r, B_step]; omega
              have hm := Nat.mul_le_mul hch hB_le
              dsimp only [B_rloop]; omega
            refine ⟨τ', t_od, he_od, ht_le, h8',
              by simp [evalN, h3', h3_1], by simp [evalN, h3', h3_1],
              ⟨⟨⟨by simp [hST'.1.1], hST'.1.2.1, hST'.1.2.2⟩, by simp [hST'.2.1],
                  by simp [hST'.2.2.1], hST'.2.2.2⟩,
                hPN', hBest', hmonoτ.trans hmono',
                by simp [h3'], by simp [h4'], by simp [h6'], by simp [h7'],
                hX', hW', hY', hdx', hdy', hAN', hH3', hAR', hHR',
                fun idxs hpw h3 hlt hbd hvis ↦ by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                  · exact (hDone_r idxs hpw h3 hlt' hbd hvis).trans hmono'
                  · exact hDone_od idxs ⟨heq, hpw, hbd⟩ hvis⟩⟩)
        obtain ⟨σ2, t_rl, he_rl, hR2, _, ht_rl⟩ := hRloop
        rcases hR2 with ⟨hST2', hPN2', hBest2', hmono2, h3_2, h4_2, h6_2, h7_2, _, _, _, _, _,
          hAN2', hH3_2, hAR2', hHR2', hDone2⟩
        simp only [evalN, h3_1] at hDone2 ht_rl
        have hcost_band : costB (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) =
            7 := rfl
        have hc3 : costN (.const 3) = 1 := rfl
        have hc_hi : costN (.add (.reg 3) (.const 1)) = 3 := rfl
        simp only [hc3, hc_hi] at ht_rl
        have hsub_le : k_eff + 1 - 3 ≤ k_eff + 1 := Nat.sub_le _ _
        have hmul_r := Nat.mul_le_mul_right (10 + B_rloop) hsub_le
        refine ⟨σ2, _, .seq he_cb (.iteTrue hctB he_rl), ?_, h7_2,
          by simp [evalN, hST2'.2.1, hST5.2.1], by simp [evalN, hST2'.2.1, hST5.2.1],
          ⟨⟨⟨by simp [hST2'.1.1], hST2'.1.2.1, hST2'.1.2.2⟩, by simp [hST2'.2.1],
              by simp [hST2'.2.2.1], hST2'.2.2.2⟩,
            hPN2', hBest2', by simp [h3_2], by simp [h4_2], by simp [h6_2],
            fun id _ _ _ h3 _ _ ↦ hAN2' id h3, hAN2', hH3_2, hAR2', hHR2',
            fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · intro hW hY idxs hpw h3 hle hbd hvis
                exact (hDone_prev j hlt hW hY idxs hpw h3 hle hbd hvis).trans hmono2
              · have hj_eq : j = iFin := Fin.ext heq
                rw [hj_eq]
                intro _ _ idxs hpw h3 hle hbd hvis
                exact hDone2 idxs hpw h3 (by omega) hbd hvis⟩⟩
        rw [hcost_band]
        change t_rl ≤ 1 + 1 + (k_eff + 1 - 3) * (10 + B_rloop) + (3 + 3) at ht_rl
        dsimp only [B_box]; omega
      · have hcfB : evalB (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) σ1 =
            false := by
          simp only [evalB_band, evalB_rlt, evalR, hWB, hY1, Bool.and_eq_false_iff]
          by_cases h1 : 0 < W_B
          · right; exact decide_eq_false (fun h2 ↦ hposB ⟨h1, h2⟩)
          · left; exact decide_eq_false h1
        have hcost_band : costB (.band (.rlt (.const 0) (.reg 2)) (.rlt (.const 0) (.reg 3))) =
            7 := rfl
        refine ⟨σ1, _, .seq he_cb (.iteFalse hcfB (.skip _)),
          by rw [hcost_band]; dsimp only [B_box]; omega,
          h7_1, by simp [evalN, hST1'.2.1, hST5.2.1], by simp [evalN, hST1'.2.1, hST5.2.1],
          ⟨⟨⟨by simp [hST1'.1.1], hST1'.1.2.1, hST1'.1.2.2⟩, by simp [hST1'.2.1],
              by simp [hST1'.2.2.1], hST1'.2.2.2⟩,
            hPN1', hBest1', by simp [h3_1], by simp [h4_1], by simp [h6_1],
            fun id h0 h1 h2 h3 h4 h5 ↦ by
              rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN, hAN1, hHN1]
              exact hAN_o id h0 h1 h2 h3 h4 h5,
            fun id h3 ↦ by
              rw [RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN, hAN1, hHN1]
              exact hAN_3 id h3,
            by rw [RealRAMState.writeRegN_highN, hHN1]; exact hH3σ,
            fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
              rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR, hAR1, hHR1]
              exact hAR_o id h2 h3 h4 h5 h6 h7 h14 h15,
            fun id ↦ by rw [RealRAMState.writeRegN_highR, hHR1]; exact hHR_all id,
            fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · intro hW hY idxs hpw h3 hle hbd hvis
                simpa [hR31_1] using hDone_prev j hlt hW hY idxs hpw h3 hle hbd hvis
              · have hj_eq : j = iFin := Fin.ext heq
                rw [hj_eq]
                intro hW hY; exact (hposB ⟨hW, hY⟩).elim⟩⟩)
  obtain ⟨s6, t_out, he_out, hO6, _, ht_out⟩ := hOuter
  rcases hO6 with ⟨hST6, hPN6, hBest6, _, _, _, _, hAN6, hH3_6, _, hHR6, hDone6⟩
  simp only [evalN, hST5.2.1] at hDone6 ht_out
  -- Assemble full execution:
  -- 1. Approximation guarantee `(1 - ε) * maxKGonArea T k ≤ polyArea ws`:
  set ws : List Point :=
    List.ofFn fun i : Fin (s6.regN 31) ↦ mkPt (s6.arrR 14 i.val) (s6.arrR 15 i.val)
  have hws_poly : IsConvexPolygonInTerrain T k ws :=
    ⟨hBest6.1.1.trans hk_eff_le, hBest6.1.2⟩
  have hws_area : s6.regR 31 = polyArea ws := hBest6.2
  have happrox : (1 - ε) * maxKGonArea T k ≤ polyArea ws := by
    have hws_nn : 0 ≤ polyArea ws := polyArea_nonneg ws
    by_cases hA0 : maxKGonArea T k ≤ 0
    · nlinarith
    · push Not at hA0
      by_cases hε_lt : ε < 1
      · have hk3 : 3 ≤ k := by
          by_contra hklt
          have hk2 : k ≤ 2 := by omega
          have hzero : maxKGonArea T k ≤ 0 := by
            refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
              by simp⟩ ?_
            rintro A ⟨vs, hvs, rfl⟩
            have hle2 : vs.length ≤ 2 := hvs.1.trans hk2
            rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
            · rw [polyArea_of_length_lt_two h1]
            · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩; rw [polyArea_two]
          linarith
        obtain ⟨i, idxs, hWB, hY1, hpw, hlen, hbd, hvis, _, hge⟩ :=
          exists_area_grid_witness hk3 hε hε1 hA0
        have hlen3 : 3 ≤ idxs.length := by
          by_contra hlt3
          set hull := andrewHull (idxs.map (decodeBoxGridPt (areaCanonBox T i).1
              (areaCanonBox T i).2.1 (areaCanonBox T i).2.2 M))
          have hle2 : hull.length ≤ 2 := by
            have h1 := andrewHull_length_le
              (isLexSorted_map_decodeBoxGridPt (X0 := (areaCanonBox T i).1) hWB hY1 hM_pos hpw)
            simp only [List.length_map] at h1
            dsimp only [hull]
            omega
          have h0 : polyArea hull = 0 := by
            rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
            · exact polyArea_of_length_lt_two h1
            · rcases List.length_eq_two.mp h2 with ⟨a, b, heq⟩; rw [heq, polyArea_two]
          have hge' : (1 - ε) * maxKGonArea T k ≤ polyArea hull := hge
          nlinarith
        have hdone := hDone6 i i.isLt hWB hY1 idxs hpw hlen3 hlen hbd hvis
        have hge' : (1 - ε) * maxKGonArea T k ≤
            polyArea (andrewHull (idxs.map (decodeBoxGridPt (areaCanonBox T i).1
              (areaCanonBox T i).2.1 (areaCanonBox T i).2.2 M))) := hge
        linarith
      · have hε_eq : ε = 1 := le_antisymm hε1 (le_of_not_gt hε_lt)
        rw [hε_eq]; linarith
  -- 2. Space bound `s6.liveSpace ≤ 60 * T.vertexCount ^ 2`:
  have hvc := T.vertexCount_bounds
  have hvc3 := T.three_le_vertexCount
  have hL_le_N : L ≤ N := by
    have hpow : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
    exact Nat.clog_le_of_le_pow hpow
  have hLN_le_sq : (L + 1) * N ≤ 2 * T.vertexCount ^ 2 := by
    have h1 : (L + 1) * N ≤ (N + 1) * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (N + 1) * N ≤ (2 * T.vertexCount) * T.vertexCount :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (2 * T.vertexCount) * T.vertexCount = 2 * T.vertexCount ^ 2 := by ring
    omega
  have hspace : s6.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
    have hHR_s5 : ∀ id : Fin 16, s5.highR id ≤ N := by
      intro id
      change s2.highR id ≤ N
      rw [hHR2, hHR1]
      change σ₀.highR id ≤ N
      simp only [σ₀, RealRAMState.ofTerrainParam_highR, RealRAMState.ofTerrain_highR]
      split_ifs <;> omega
    have h3vc : 3 * T.vertexCount ≤ T.vertexCount ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ hvc3
    have hHR_u : ∀ id : Fin 16, s6.highR id ≤ T.vertexCount ^ 2 := by
      intro id
      have h1 := hHR6 id
      have h2 := hHR_s5 id
      omega
    have hHN_u : ∀ id : Fin 16, s6.highN id ≤ 2 * T.vertexCount ^ 2 := by
      intro id
      by_cases h3 : id = 3
      · subst h3
        have h3_s5 : s5.highN 3 = 0 := by
          change s2.highN 3 = 0
          rw [(hAN2 3 (by decide) (by decide) (by decide)).2,
            (hAN1 3 (by decide) (by decide)).2]
          simp [s0, s0a, σ₀]
        rw [h3_s5, Nat.zero_max] at hH3_6
        omega
      · rw [(hAN6 id h3).2]
        change s2.highN id ≤ _
        by_cases h0 : id = 0
        · subst h0
          have h0_1 : s1.highN 0 = 0 := by
            rw [(hAN1 0 (by decide) (by decide)).2]
            simp [s0, s0a, σ₀]
          rw [h0_1, Nat.zero_max] at hH0_2; omega
        · by_cases h1 : id = 1
          · subst h1
            have h1_1 : s1.highN 1 = 0 := by
              rw [(hAN1 1 (by decide) (by decide)).2]
              simp [s0, s0a, σ₀]
            rw [h1_1, Nat.zero_max] at hH1_2; omega
          · by_cases h2 : id = 2
            · subst h2
              have h2_1 : s1.highN 2 = 0 := by
                rw [(hAN1 2 (by decide) (by decide)).2]
                simp [s0, s0a, σ₀]
              rw [h2_1, Nat.zero_max] at hH2_2; omega
            · by_cases h4 : id = 4
              · subst h4
                rw [(hAN2 4 (by decide) (by decide) (by decide)).2]
                have h4_0 : s0.highN 4 = 0 := by
                  simp [s0, s0a, σ₀]
                rw [h4_0, Nat.zero_max] at hH4_1
                exact hH4_1.trans hLN_le_sq
              · by_cases h5 : id = 5
                · subst h5
                  rw [(hAN2 5 (by decide) (by decide) (by decide)).2]
                  have h5_0 : s0.highN 5 = 0 := by
                    simp [s0, s0a, σ₀]
                  rw [h5_0, Nat.zero_max] at hH5_1
                  exact hH5_1.trans hLN_le_sq
                · rw [(hAN2 id h0 h1 h2).2, (hAN1 id h4 h5).2]
                  simp [s0, s0a, σ₀]
    have hsp := RealRAMState.liveSpace_le_of_uniform_high s6
      (MR := T.vertexCount ^ 2) (MN := 2 * T.vertexCount ^ 2) hHR_u hHN_u
    have h9 : 9 ≤ T.vertexCount ^ 2 := by rw [sq]; exact Nat.mul_le_mul hvc3 hvc3
    omega
  -- 3. Time bound `O(k^7 ε^{-2k} n (clog 2 n + 1)^2)`:
  have htime : ((2 + (2 + (t_st + (t_pn + (t_k + (5 + (8 + t_out)))))) : ℕ) : ℝ) ≤
      ((40000 * areaCombConst : ℕ) : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
        (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 := by
    have hc0 : costN (.const 0) = 1 := rfl
    have hc2 : costN (.reg 2) = 1 := rfl
    have h71 : 7 + 1 + B_box = 8 + B_box := by omega
    simp only [hc0, hc2, Nat.sub_zero, h71] at ht_out
    have htot_nat : 2 + (2 + (t_st + (t_pn + (t_k + (5 + (8 + t_out)))))) ≤
        N * (8 + B_box) + 250 * (L + 1) * N + 160 * N + 140 := by
      dsimp only [N, L] at *
      omega
    exact fptasArea_time_bound_aux (S_choose := S_choose) hk hε hε1 hvc.1 hvc3
      one_le_areaCombConst (area_sum_choose_bound hε hε1) htot_nat
  exact ⟨s6, _, by
      unfold fptasAreaStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he0a (.seq he0b (.seq he_st (.seq he_pn (.seq he_keff
        (.seq he_M (.seq he_G he_out)))))),
    hws_poly, happrox, hws_area, htime, hspace⟩

/-- **Theorem 4 (`thm:areatri`, `main.tex:726-729`)**: one can compute a `(1 - ε)`-approximation
of the largest-area convex `≤ k`-gon in a 1.5D terrain `T` of `n` vertices in deterministic
`O(k^7 ε^{-2k} n log² n)` time and `O(n^2)` space on the pure algebraic Real-RAM
(`fptasAreaStmt : Stmt false`). -/
theorem theorem_fptas_largest_area_kgon :
    ∃ (prog : Stmt false) (C₁ C₂ : ℕ), ∀ (T : Terrain) (k : ℕ) (ε : ℝ),
      2 ≤ k → 0 < ε → ε ≤ 1 →
      ∃ σ' steps, Exec prog (RealRAMState.ofTerrainParam T k ε) σ' steps ∧
        let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
          mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
        IsConvexPolygonInTerrain T k ws ∧
        (1 - ε) * maxKGonArea T k ≤ polyArea ws ∧
        σ'.regR 31 = polyArea ws ∧
        (steps : ℝ) ≤ (C₁ : ℝ) * (k : ℝ) ^ 7 * ε ^ (-(2 * (k : ℤ))) *
          (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 ∧
        σ'.liveSpace ≤ C₂ * T.vertexCount ^ 2 :=
  ⟨fptasAreaStmt, 40000 * areaCombConst, 60, fun T _ _ hk hε hε1 ↦
    exec_fptasAreaStmt T hk hε hε1⟩

end Papers.arxiv_2206_02396
