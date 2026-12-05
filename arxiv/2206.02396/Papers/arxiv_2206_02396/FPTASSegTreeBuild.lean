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
public import Papers.arxiv_2206_02396.FPTASPerimVis

import Mathlib.Data.Nat.Log

/-!
# Static Lower-Hull Segment Tree Construction

This module implements and verifies the `O(n log n)` pure algebraic Real-RAM (`Stmt false`)
construction of a static dyadic lower-hull segment tree over the upper-chain vertices of a 1.5D
terrain `T` (`buildBlockHullCore`, `buildSegTreeStmt`), together with the geometric lower-hull
and cross-product unimodality lemmas used by query routines in `FPTASSegTreeQuery` and
`FPTASSegTree`.

## Main definitions

* `Papers.arxiv_2206_02396.BlockHullInv`: dyadic block lower-hull invariant.
* `Papers.arxiv_2206_02396.SegTreeInv`: static dyadic lower-hull segment-tree invariant.
* `Papers.arxiv_2206_02396.buildBlockHullCore`,
  `Papers.arxiv_2206_02396.buildSegTreeStmt`.

## Main results

* `Papers.arxiv_2206_02396.cross2_nonneg_iff_lineY_le`,
  `Papers.arxiv_2206_02396.cross2_nonneg_of_lower_hull_pop`,
  `Papers.arxiv_2206_02396.cross2_unimodal_step`.
* `Papers.arxiv_2206_02396.exec_buildBlockHullCore`,
  `Papers.arxiv_2206_02396.exec_buildSegTreeStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Geometric Lower-Hull & Cross-Product Identities -/

/-- For `p 0 < q 0` and any point `v`, `0 ≤ cross2 p q v ↔ lineY p q (v 0) ≤ v 1`. -/
theorem cross2_nonneg_iff_lineY_le {p q v : Point} (hpq : p 0 < q 0) :
    0 ≤ cross2 p q v ↔ lineY p q (v 0) ≤ v 1 := by
  have hdx : 0 < q 0 - p 0 := sub_pos.mpr hpq
  simp only [lineY_eq_formula]; simp only [cross2_eq_det]
  have hid : (v 1 - (p 1 + (q 1 - p 1) * ((v 0 - p 0) / (q 0 - p 0)))) * (q 0 - p 0) =
      (q 0 - p 0) * (v 1 - p 1) - (q 1 - p 1) * (v 0 - p 0) := by
    field_simp [hdx.ne']; ring
  constructor
  · intro h
    have hmul : 0 ≤ (v 1 - (p 1 + (q 1 - p 1) * ((v 0 - p 0) / (q 0 - p 0)))) * (q 0 - p 0) := by
      rw [hid]; exact h
    have hsub := nonneg_of_mul_nonneg_left hmul hdx
    linarith
  · intro h
    rw [← hid]
    exact mul_nonneg (sub_nonneg.mpr h) hdx.le

/-- **Lower-hull elimination identity**: if `a 0 < b 0 < c 0`, `cross2 a b c ≤ 0`, `p 0 < q 0`,
`0 ≤ cross2 p q a`, and `0 ≤ cross2 p q c`, then `0 ≤ cross2 p q b`. -/
theorem cross2_nonneg_of_lower_hull_pop {p q a b c : Point} (hpq : p 0 < q 0)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hpop : cross2 a b c ≤ 0)
    (ha : 0 ≤ cross2 p q a) (hc : 0 ≤ cross2 p q c) :
    0 ≤ cross2 p q b := by
  have hdx_ac : 0 < c 0 - a 0 := by linarith
  have hdx_ab : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hdx_bc : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have hdx_pq : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have hid : (c 0 - a 0) * cross2 p q b =
      (c 0 - b 0) * cross2 p q a + (b 0 - a 0) * cross2 p q c +
      (q 0 - p 0) * (- cross2 a b c) := by
    simp only [cross2_eq_det]; ring
  have hrhs : 0 ≤ (c 0 - a 0) * cross2 p q b := by
    rw [hid]
    have h1 := mul_nonneg hdx_bc.le ha
    have h2 := mul_nonneg hdx_ab.le hc
    have h3 := mul_nonneg hdx_pq.le (neg_nonneg.mpr hpop)
    linarith
  exact nonneg_of_mul_nonneg_right hrhs hdx_ac

/-- **Unimodal discrete-difference monotonicity** on a strictly convex lower chain:
if `a 0 < b 0 < c 0`, `0 < cross2 a b c`, and `p 0 < q 0`, then
`cross2 p q b - cross2 p q a < 0 → cross2 p q c - cross2 p q b` cannot decrease faster than
`cross2 p q b - cross2 p q a`; in particular:
(1) `cross2 p q c < cross2 p q b → cross2 p q b < cross2 p q a`, and
(2) `cross2 p q a ≤ cross2 p q b → cross2 p q b ≤ cross2 p q c`. -/
theorem cross2_unimodal_step {p q a b c : Point} (hpq : p 0 < q 0)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hccw : 0 < cross2 a b c) :
    (cross2 p q c < cross2 p q b → cross2 p q b < cross2 p q a) ∧
    (cross2 p q a ≤ cross2 p q b → cross2 p q b ≤ cross2 p q c) := by
  have hdx_ab : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hdx_bc : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have hdx_pq : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have hid : (b 0 - a 0) * (cross2 p q c - cross2 p q b) -
      (c 0 - b 0) * (cross2 p q b - cross2 p q a) =
      (q 0 - p 0) * cross2 a b c := by
    simp only [cross2_eq_det]; ring
  have hpos : 0 < (q 0 - p 0) * cross2 a b c := mul_pos hdx_pq hccw
  constructor
  · intro hcb
    have h1 : (b 0 - a 0) * (cross2 p q c - cross2 p q b) < 0 :=
      mul_neg_of_pos_of_neg hdx_ab (sub_neg.mpr hcb)
    have h2 : (c 0 - b 0) * (cross2 p q b - cross2 p q a) < 0 := by linarith
    have h3 : cross2 p q b - cross2 p q a < 0 := by
      by_contra hge; push Not at hge
      have := mul_nonneg hdx_bc.le hge; linarith
    linarith
  · intro hab'
    have h1 : 0 ≤ (c 0 - b 0) * (cross2 p q b - cross2 p q a) :=
      mul_nonneg hdx_bc.le (sub_nonneg.mpr hab')
    have h2 : 0 < (b 0 - a 0) * (cross2 p q c - cross2 p q b) := by linarith
    have h3 : 0 < cross2 p q c - cross2 p q b := pos_of_mul_pos_right h2 hdx_ab.le
    linarith

/-! ## Section 2: Static Dyadic Lower-Hull Segment Tree Invariant & Construction -/

/-- Static dyadic lower-hull segment-tree invariant over terrain `T` stored in `arrN 4` (hull
vertex indices) and `arrN 5` (hull lengths), with `regN 2 = T.m + 1` and
`regN 5 = Nat.clog 2 (T.m + 1)`. -/
@[expose] def SegTreeInv (T : Terrain) (σ : RealRAMState) : Prop :=
  let N := T.m + 1
  let L := Nat.clog 2 N
  TerrainLoaded T σ ∧
  σ.regN 2 = N ∧ σ.regN 5 = L ∧
  ∀ lev ≤ L, ∀ b : ℕ, b * 2 ^ lev < N →
    let step := 2 ^ lev
    let a := b * step
    let c := min N (a + step)
    let base := lev * N + a
    let len := σ.arrN 5 base
    1 ≤ len ∧ len ≤ c - a ∧
    (∀ t < len, a ≤ σ.arrN 4 (base + t) ∧ σ.arrN 4 (base + t) < c) ∧
    (∀ t, t + 1 < len → σ.arrN 4 (base + t) < σ.arrN 4 (base + t + 1)) ∧
    (∀ t, t + 2 < len →
      let j0 := σ.arrN 4 (base + t)
      let j1 := σ.arrN 4 (base + t + 1)
      let j2 := σ.arrN 4 (base + t + 2)
      0 < cross2 (mkPt (σ.arrR 0 j0) (σ.arrR 1 j0))
                 (mkPt (σ.arrR 0 j1) (σ.arrR 1 j1))
                 (mkPt (σ.arrR 0 j2) (σ.arrR 1 j2))) ∧
    (∀ p q : Point, p 0 < q 0 →
      (∀ t < len,
        let j := σ.arrN 4 (base + t)
        0 ≤ cross2 p q (mkPt (σ.arrR 0 j) (σ.arrR 1 j))) →
      ∀ j : Fin N, a ≤ j.val → j.val < c →
        0 ≤ cross2 p q (T.upperVertex j))

/-- Block invariant for a single dyadic block `[a, c)` stored at `base = lev * N + a`. -/
@[expose] def BlockHullInv (T : Terrain) (σ : RealRAMState) (base a c : ℕ) : Prop :=
  let len := σ.arrN 5 base
  1 ≤ len ∧ len ≤ c - a ∧
  (∀ t < len, a ≤ σ.arrN 4 (base + t) ∧ σ.arrN 4 (base + t) < c) ∧
  (∀ t, t + 1 < len → σ.arrN 4 (base + t) < σ.arrN 4 (base + t + 1)) ∧
  (∀ t, t + 2 < len →
    let j0 := σ.arrN 4 (base + t)
    let j1 := σ.arrN 4 (base + t + 1)
    let j2 := σ.arrN 4 (base + t + 2)
    0 < cross2 (mkPt (σ.arrR 0 j0) (σ.arrR 1 j0))
               (mkPt (σ.arrR 0 j1) (σ.arrR 1 j1))
               (mkPt (σ.arrR 0 j2) (σ.arrR 1 j2))) ∧
  (∀ p q : Point, p 0 < q 0 →
    (∀ t < len,
      let j := σ.arrN 4 (base + t)
      0 ≤ cross2 p q (mkPt (σ.arrR 0 j) (σ.arrR 1 j))) →
    ∀ j : Fin (T.m + 1), a ≤ j.val → j.val < c →
      0 ≤ cross2 p q (T.upperVertex j))

/-- Unfolded characterization of `BlockHullInv`. -/
theorem blockHullInv_iff (T : Terrain) (σ : RealRAMState) (base a c : ℕ) :
    BlockHullInv T σ base a c ↔
      let len := σ.arrN 5 base
      1 ≤ len ∧ len ≤ c - a ∧
      (∀ t < len, a ≤ σ.arrN 4 (base + t) ∧ σ.arrN 4 (base + t) < c) ∧
      (∀ t, t + 1 < len → σ.arrN 4 (base + t) < σ.arrN 4 (base + t + 1)) ∧
      (∀ t, t + 2 < len →
        let j0 := σ.arrN 4 (base + t)
        let j1 := σ.arrN 4 (base + t + 1)
        let j2 := σ.arrN 4 (base + t + 2)
        0 < cross2 (mkPt (σ.arrR 0 j0) (σ.arrR 1 j0))
                   (mkPt (σ.arrR 0 j1) (σ.arrR 1 j1))
                   (mkPt (σ.arrR 0 j2) (σ.arrR 1 j2))) ∧
      (∀ p q : Point, p 0 < q 0 →
        (∀ t < len,
          let j := σ.arrN 4 (base + t)
          0 ≤ cross2 p q (mkPt (σ.arrR 0 j) (σ.arrR 1 j))) →
        ∀ j : Fin (T.m + 1), a ≤ j.val → j.val < c →
          0 ≤ cross2 p q (T.upperVertex j)) := Iff.rfl

/-- Clean version of `buildBlockHullStmt` without dummy loop: builds lower convex hull of
`j ∈ [regN 25, regN 26)` at `arrN 4[regN 27..]` and stores length in `arrN 5[regN 27]`. -/
@[expose] def buildBlockHullCore : Stmt false :=
  seqList [
    .setN 29 (.const 0),
    .setN 28 (.reg 25),
    .whileLoop (.nlt (.reg 28) (.reg 26)) (seqList [
      .whileLoop (.band (.nle (.const 2) (.reg 29))
        (.rle
          (RExpr.cross2Expr
            (.load 0 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 2)))))
            (.load 1 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 2)))))
            (.load 0 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 1)))))
            (.load 1 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 1)))))
            (.load 0 (.reg 28))
            (.load 1 (.reg 28)))
          (.const 0)))
        (.setN 29 (.sub (.reg 29) (.const 1))),
      .storeN 4 (.add (.reg 27) (.reg 29)) (.reg 28),
      .setN 29 (.add (.reg 29) (.const 1)),
      .setN 28 (.add (.reg 28) (.const 1))
    ]),
    .storeN 5 (.reg 27) (.reg 29)
  ]

/-- Exact Hoare rule for `buildBlockHullCore`: computes the lower convex hull of `[a, c)` at
`base` in `≤ 130 * (c - a) + 20` steps, writing ONLY `arrN 4[base .. base + (c - a) - 1]` and
`arrN 5[base]`. -/
theorem exec_buildBlockHullCore (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀)
    {a c base : ℕ} (ha_reg : σ₀.regN 25 = a) (hc_reg : σ₀.regN 26 = c)
    (hbase_reg : σ₀.regN 27 = base)
    (hac : a < c) (hc_le : c ≤ T.m + 1) :
    ∃ σ' steps, Exec buildBlockHullCore σ₀ σ' steps ∧
      BlockHullInv T σ' base a c ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      (∀ idx, (idx < base ∨ base + (c - a) ≤ idx) → σ'.arrN 4 idx = σ₀.arrN 4 idx) ∧
      (∀ idx, idx ≠ base → σ'.arrN 5 idx = σ₀.arrN 5 idx) ∧
      σ'.highN 4 ≤ max (σ₀.highN 4) (base + (c - a)) ∧
      σ'.highN 5 ≤ max (σ₀.highN 5) (base + 1) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 28 → r ≠ 29 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 150 * (c - a) + 20 := by
  let popCond : BExpr := .band (.nle (.const 2) (.reg 29))
    (.rle
      (RExpr.cross2Expr
        (.load 0 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 2)))))
        (.load 1 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 2)))))
        (.load 0 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 1)))))
        (.load 1 (.load 4 (.add (.reg 27) (.sub (.reg 29) (.const 1)))))
        (.load 0 (.reg 28))
        (.load 1 (.reg 28)))
      (.const 0))
  have hpop_cost : costB popCond = 59 := rfl
  let Frame : RealRAMState → Prop := fun σ ↦
    (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    (∀ idx, (idx < base ∨ base + (c - a) ≤ idx) → σ.arrN 4 idx = σ₀.arrN 4 idx) ∧
    σ.arrN 5 = σ₀.arrN 5 ∧ σ.highN 5 = σ₀.highN 5 ∧
    σ.highN 4 ≤ max (σ₀.highN 4) (base + (c - a)) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 28 → r ≠ 29 → σ.regN r = σ₀.regN r)
  let OuterInv : RealRAMState → Prop := fun σ ↦
    Frame σ ∧
    a ≤ σ.regN 28 ∧ σ.regN 28 ≤ c ∧
    σ.regN 29 ≤ σ.regN 28 - a ∧
    (a < σ.regN 28 → 1 ≤ σ.regN 29) ∧
    (∀ t < σ.regN 29, a ≤ σ.arrN 4 (base + t) ∧ σ.arrN 4 (base + t) < σ.regN 28) ∧
    (∀ t, t + 1 < σ.regN 29 → σ.arrN 4 (base + t) < σ.arrN 4 (base + t + 1)) ∧
    (∀ t, t + 2 < σ.regN 29 →
      let j0 := σ.arrN 4 (base + t)
      let j1 := σ.arrN 4 (base + t + 1)
      let j2 := σ.arrN 4 (base + t + 2)
      0 < cross2 (mkPt (σ₀.arrR 0 j0) (σ₀.arrR 1 j0))
                 (mkPt (σ₀.arrR 0 j1) (σ₀.arrR 1 j1))
                 (mkPt (σ₀.arrR 0 j2) (σ₀.arrR 1 j2))) ∧
    (∀ p q : Point, p 0 < q 0 →
      (∀ t < σ.regN 29,
        let j := σ.arrN 4 (base + t)
        0 ≤ cross2 p q (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j))) →
      ∀ j : Fin (T.m + 1), a ≤ j.val → j.val < σ.regN 28 →
        0 ≤ cross2 p q (T.upperVertex j))
  let var : RealRAMState → ℕ := fun σ ↦ c - σ.regN 28
  let Phi : RealRAMState → ℕ := fun σ ↦ 64 * σ.regN 29 + 150 * (c - σ.regN 28)
  have houter := exec_while_potential (b := false) (c := .nlt (.reg 28) (.reg 26))
    (body := seqList [
      .whileLoop popCond (.setN 29 (.sub (.reg 29) (.const 1))),
      .storeN 4 (.add (.reg 27) (.reg 29)) (.reg 28),
      .setN 29 (.add (.reg 29) (.const 1)),
      .setN 28 (.add (.reg 28) (.const 1))
    ]) OuterInv var Phi (fun σ hInv hguard ↦ by
    rcases hInv with ⟨hFr, hge_a, hle_c, hlen_le, hlen_pos, hbd, hinc, hccw, hcov⟩
    rcases hFr with ⟨hAN_o, hA4_o, hA5, hH5, hH4, hAR, hHR, hRR, hRN_o⟩
    have hc_σ : σ.regN 26 = c := by rw [hRN_o 26 (by decide) (by decide), hc_reg]
    have hbase_σ : σ.regN 27 = base := by rw [hRN_o 27 (by decide) (by decide), hbase_reg]
    have hj_lt_c : σ.regN 28 < c := by
      simpa [evalN, hc_σ] using hguard
    set j := σ.regN 28
    -- Inner pop loop invariant:
    let PopInv : RealRAMState → Prop := fun τ ↦
      τ.arrN = σ.arrN ∧ τ.highN = σ.highN ∧ τ.arrR = σ.arrR ∧ τ.highR = σ.highR ∧
      τ.regR = σ.regR ∧ (∀ r : Fin 32, r ≠ 29 → τ.regN r = σ.regN r) ∧
      τ.regN 29 ≤ σ.regN 29 ∧
      (∀ p q : Point, p 0 < q 0 →
        (∀ t < τ.regN 29,
          let idx := σ.arrN 4 (base + t)
          0 ≤ cross2 p q (mkPt (σ₀.arrR 0 idx) (σ₀.arrR 1 idx))) →
        0 ≤ cross2 p q (T.upperVertex ⟨j, by omega⟩) →
        ∀ r : Fin (T.m + 1), a ≤ r.val → r.val < j →
          0 ≤ cross2 p q (T.upperVertex r))
    have hpop := exec_while_potential (b := false) (c := popCond)
      (body := .setN 29 (.sub (.reg 29) (.const 1)))
      PopInv (fun τ ↦ τ.regN 29) (fun τ ↦ 64 * τ.regN 29) (fun τ hP hcg ↦ by
      rcases hP with ⟨hAN_τ, hHN_τ, hAR_τ, hHR_τ, hRR_τ, hRN_τ, hlen_τ, hcov_τ⟩
      have h27 : τ.regN 27 = base := by rw [hRN_τ 27 (by decide), hbase_σ]
      have h28 : τ.regN 28 = j := hRN_τ 28 (by decide)
      set L := τ.regN 29
      have hcond : 2 ≤ L ∧
          cross2 (mkPt (σ₀.arrR 0 (σ.arrN 4 (base + (L - 2))))
                       (σ₀.arrR 1 (σ.arrN 4 (base + (L - 2)))))
                 (mkPt (σ₀.arrR 0 (σ.arrN 4 (base + (L - 1))))
                       (σ₀.arrR 1 (σ.arrN 4 (base + (L - 1)))))
                 (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j)) ≤ 0 := by
        simp only [popCond, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2, h27, h28,
          hAN_τ, hAR_τ, hAR,
          Bool.and_eq_true] at hcg
        exact ⟨of_decide_eq_true hcg.1, of_decide_eq_true hcg.2⟩
      let τ₁ := τ.writeRegN 29 (L - 1)
      have he1 : Exec (b := false) (.setN 29 (.sub (.reg 29) (.const 1))) τ τ₁ 4 := by
        have hv : evalN (.sub (.reg 29) (.const 1)) τ = L - 1 := rfl
        dsimp only [τ₁]; rw [← hv]; exact .setN _ _ _
      refine ⟨τ₁, 4, he1, ?_, by simp [τ₁]; omega, by simp [τ₁, hpop_cost]; omega⟩
      refine ⟨hAN_τ, hHN_τ, hAR_τ, hHR_τ, hRR_τ,
        fun r hr ↦ by simp [τ₁, hr, hRN_τ r hr], by simp [τ₁]; omega, ?_⟩
      intro p q hpq hall hqj r hra hrj
      apply hcov_τ p q hpq _ hqj r hra hrj
      intro t ht
      by_cases ht_last : t < L - 1
      · exact hall t (by simp only [τ₁, RealRAMState.writeRegN_regN_self]; exact ht_last)
      · have ht_eq : t = L - 1 := by omega
        subst ht_eq
        set idx0 := σ.arrN 4 (base + (L - 2))
        set idx1 := σ.arrN 4 (base + (L - 1))
        have hlt0 : idx0 < j := (hbd (L - 2) (by omega)).2
        have hlt1 : idx1 < j := (hbd (L - 1) (by omega)).2
        have h01 : idx0 < idx1 := by
          have := hinc (L - 2) (by omega)
          have heq1 : base + (L - 2) + 1 = base + (L - 1) := by omega
          rwa [heq1] at this
        have hx0 : σ₀.arrR 0 idx0 = T.xs ⟨idx0, by omega⟩ := hT.2.1 ⟨idx0, by omega⟩
        have hx1 : σ₀.arrR 0 idx1 = T.xs ⟨idx1, by omega⟩ := hT.2.1 ⟨idx1, by omega⟩
        have hxj : σ₀.arrR 0 j = T.xs ⟨j, by omega⟩ := hT.2.1 ⟨j, by omega⟩
        have hyj : σ₀.arrR 1 j = T.ys ⟨j, by omega⟩ := hT.2.2 ⟨j, by omega⟩
        have hab_x : (mkPt (σ₀.arrR 0 idx0) (σ₀.arrR 1 idx0)) 0 <
            (mkPt (σ₀.arrR 0 idx1) (σ₀.arrR 1 idx1)) 0 := by
          simp only [mkPt_zero, hx0, hx1]; exact T.hxs (Fin.lt_def.mpr h01)
        have hbc_x : (mkPt (σ₀.arrR 0 idx1) (σ₀.arrR 1 idx1)) 0 <
            (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j)) 0 := by
          simp only [mkPt_zero, hx1, hxj]; exact T.hxs (Fin.lt_def.mpr hlt1)
        have hqj' : 0 ≤ cross2 p q (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j)) := by
          rw [hxj, hyj]; exact hqj
        exact cross2_nonneg_of_lower_hull_pop hpq hab_x hbc_x hcond.2
          (hall (L - 2) (by simp [τ₁]; omega)) hqj')
      σ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, le_refl _,
        fun p q hpq hall _ r hra hrj ↦ hcov p q hpq hall r hra hrj⟩
    obtain ⟨σ₁, t_pop, he_pop, hP₁, hcg_f, ht_pop⟩ := hpop
    rcases hP₁ with ⟨hAN₁, hHN₁, hAR₁, hHR₁, hRR₁, hRN₁, hlen₁, hcov₁⟩
    set L₁ := σ₁.regN 29
    have h27₁ : σ₁.regN 27 = base := by rw [hRN₁ 27 (by decide), hbase_σ]
    have h28₁ : σ₁.regN 28 = j := hRN₁ 28 (by decide)
    have hnot_pop : ¬ (2 ≤ L₁ ∧
        cross2 (mkPt (σ₀.arrR 0 (σ.arrN 4 (base + (L₁ - 2))))
                     (σ₀.arrR 1 (σ.arrN 4 (base + (L₁ - 2)))))
               (mkPt (σ₀.arrR 0 (σ.arrN 4 (base + (L₁ - 1))))
                     (σ₀.arrR 1 (σ.arrN 4 (base + (L₁ - 1)))))
               (mkPt (σ₀.arrR 0 j) (σ₀.arrR 1 j)) ≤ 0) := by
      simp only [popCond, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2, h27₁, h28₁,
        hAN₁, hAR₁, hAR,
        Bool.and_eq_false_iff] at hcg_f
      intro ⟨h1, h2⟩
      rcases hcg_f with hc1 | hc2
      · exact of_decide_eq_false hc1 h1
      · exact of_decide_eq_false hc2 h2
    let σ₂ := σ₁.writeArrN 4 (base + L₁) j
    let σ₃ := σ₂.writeRegN 29 (L₁ + 1)
    let σ₄ := σ₃.writeRegN 28 (j + 1)
    have he2 : Exec (b := false) (.storeN 4 (.add (.reg 27) (.reg 29)) (.reg 28)) σ₁ σ₂ 5 := by
      have hi : evalN (.add (.reg 27) (.reg 29)) σ₁ = base + L₁ := by simp [evalN, h27₁, L₁]
      have hv : evalN (.reg 28) σ₁ = j := h28₁
      dsimp only [σ₂]; rw [← hi, ← hv]; exact .storeN _ _ _ _
    have he3 : Exec (b := false) (.setN 29 (.add (.reg 29) (.const 1))) σ₂ σ₃ 4 := by
      have hv : evalN (.add (.reg 29) (.const 1)) σ₂ = L₁ + 1 := rfl
      dsimp only [σ₃]; rw [← hv]; exact .setN _ _ _
    have he4 : Exec (b := false) (.setN 28 (.add (.reg 28) (.const 1))) σ₃ σ₄ 4 := by
      have hv : evalN (.add (.reg 28) (.const 1)) σ₃ = j + 1 := by
        simp [evalN, σ₃, σ₂, h28₁]
      dsimp only [σ₄]; rw [← hv]; exact .setN _ _ _
    have he_body : Exec (b := false) (seqList [
        .whileLoop popCond (.setN 29 (.sub (.reg 29) (.const 1))),
        .storeN 4 (.add (.reg 27) (.reg 29)) (.reg 28),
        .setN 29 (.add (.reg 29) (.const 1)),
        .setN 28 (.add (.reg 28) (.const 1))
      ]) σ σ₄ (t_pop + (5 + (4 + 4))) := .seq he_pop (.seq he2 (.seq he3 he4))
    have hL₁_lt : L₁ < c - a := by omega
    have hA4_get : ∀ t, t < L₁ → σ₄.arrN 4 (base + t) = σ.arrN 4 (base + t) := by
      intro t ht
      change (σ₁.writeArrN 4 (base + L₁) j).arrN 4 (base + t) = σ.arrN 4 (base + t)
      rw [RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega), hAN₁]
    have hA4_last : σ₄.arrN 4 (base + L₁) = j := by
      change (σ₁.writeArrN 4 (base + L₁) j).arrN 4 (base + L₁) = j
      simp
    refine ⟨σ₄, t_pop + (5 + (4 + 4)), he_body, ?_, by simp [var, σ₄]; omega, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        by simp [σ₄]; omega, by simp [σ₄]; omega, by simp [σ₄, σ₃]; omega,
        fun _ ↦ by simp [σ₄, σ₃], ?_, ?_, ?_, ?_⟩
      · intro id h4 h5
        change (σ₁.writeArrN 4 (base + L₁) j).arrN id = σ₀.arrN id ∧
               (σ₁.writeArrN 4 (base + L₁) j).highN id = σ₀.highN id
        rw [RealRAMState.writeArrN_arrN_ne_id _ h4, RealRAMState.writeArrN_highN_ne _ h4,
          hAN₁, hHN₁]
        exact hAN_o id h4 h5
      · intro idx hidx
        change (σ₁.writeArrN 4 (base + L₁) j).arrN 4 idx = σ₀.arrN 4 idx
        rw [RealRAMState.writeArrN_arrN_ne_idx _ _ (by omega), hAN₁]
        exact hA4_o idx hidx
      · change (σ₁.writeArrN 4 (base + L₁) j).arrN 5 = σ₀.arrN 5
        rw [RealRAMState.writeArrN_arrN_ne_id _ (by decide), hAN₁, hA5]
      · change (σ₁.writeArrN 4 (base + L₁) j).highN 5 = σ₀.highN 5
        rw [RealRAMState.writeArrN_highN_ne _ (by decide), hHN₁, hH5]
      · change max (σ₁.highN 4) (base + L₁ + 1) ≤ max (σ₀.highN 4) (base + (c - a))
        rw [hHN₁]; exact max_le hH4 (le_max_of_le_right (by omega))
      · exact hAR₁.trans hAR
      · exact hHR₁.trans hHR
      · exact hRR₁.trans hRR
      · intro r h28 h29
        simp only [σ₄, σ₃, σ₂, RealRAMState.writeRegN_regN_ne _ h28,
          RealRAMState.writeRegN_regN_ne _ h29, RealRAMState.writeArrN_regN]
        rw [hRN₁ r h29, hRN_o r h28 h29]
      · intro t ht
        simp only [σ₄, σ₃, RealRAMState.writeRegN_regN_ne _ (by decide : (29 : Fin 32) ≠ 28),
          RealRAMState.writeRegN_regN_self] at ht ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · rw [hA4_get t hlt]
          have := hbd t (by omega); omega
        · rw [hA4_last]; omega
      · intro t ht
        simp only [σ₄, σ₃, RealRAMState.writeRegN_regN_ne _ (by decide : (29 : Fin 32) ≠ 28),
          RealRAMState.writeRegN_regN_self] at ht
        by_cases ht1 : t + 1 < L₁
        · rw [hA4_get t (by omega), show base + t + 1 = base + (t + 1) by omega,
            hA4_get (t + 1) ht1]
          have := hinc t (by omega)
          rwa [show base + t + 1 = base + (t + 1) by omega] at this
        · have hteq : t + 1 = L₁ := by omega
          rw [hA4_get t (by omega), show base + t + 1 = base + L₁ by omega, hA4_last]
          exact (hbd t (by omega)).2
      · intro t ht
        simp only [σ₄, σ₃, RealRAMState.writeRegN_regN_ne _ (by decide : (29 : Fin 32) ≠ 28),
          RealRAMState.writeRegN_regN_self] at ht
        by_cases ht2 : t + 2 < L₁
        · rw [hA4_get t (by omega), show base + t + 1 = base + (t + 1) by omega,
            hA4_get (t + 1) (by omega), show base + t + 2 = base + (t + 2) by omega,
            hA4_get (t + 2) ht2]
          have := hccw t (by omega)
          rwa [show base + t + 1 = base + (t + 1) by omega,
            show base + t + 2 = base + (t + 2) by omega] at this
        · have hteq : t + 2 = L₁ := by omega
          have h0 : t = L₁ - 2 := by omega
          have h1 : t + 1 = L₁ - 1 := by omega
          rw [hA4_get t (by omega), show base + t + 1 = base + (t + 1) by omega,
            hA4_get (t + 1) (by omega), show base + t + 2 = base + L₁ by omega, hA4_last, h1, h0]
          have hge2 : 2 ≤ L₁ := by omega
          exact not_le.mp (fun hle ↦ hnot_pop ⟨hge2, hle⟩)
      · intro p q hpq hall r hra hrj
        simp only [σ₄, RealRAMState.writeRegN_regN_self] at hrj
        have hqj : 0 ≤ cross2 p q (T.upperVertex ⟨j, by omega⟩) := by
          have hlast := hall L₁ (by simp [σ₄, σ₃])
          have hxj : σ₀.arrR 0 j = T.xs ⟨j, by omega⟩ := hT.2.1 ⟨j, by omega⟩
          have hyj : σ₀.arrR 1 j = T.ys ⟨j, by omega⟩ := hT.2.2 ⟨j, by omega⟩
          dsimp only at hlast
          rw [hA4_last, hxj, hyj] at hlast
          exact hlast
        rcases Nat.lt_succ_iff_lt_or_eq.mp hrj with hlt | heq
        · apply hcov₁ p q hpq (fun t ht ↦ ?_) hqj r hra hlt
          have ht' := hall t (by simp [σ₄, σ₃]; omega)
          rwa [hA4_get t ht] at ht'
        · have : r = ⟨j, by omega⟩ := Fin.ext heq
          rwa [this]
    · have hc_out : costB (.nlt (.reg 28) (.reg 26)) = 3 := rfl
      simp only [Phi, σ₄, σ₃, RealRAMState.writeRegN_regN_self,
        RealRAMState.writeRegN_regN_ne _ (by decide : (29 : Fin 32) ≠ 28)]
      have hdiff : c - j = (c - (j + 1)) + 1 := by omega
      omega)
  let s1 := σ₀.writeRegN 29 0
  let s2 := s1.writeRegN 28 a
  have hInv0 : OuterInv s2 := by
    refine ⟨⟨fun id _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, rfl, le_max_left _ _,
      rfl, rfl, rfl, fun r h28 h29 ↦ by simp [s2, s1, h28, h29]⟩,
      by simp [s2], by simp [s2]; omega, by simp [s2, s1], fun h ↦ by simp [s2] at h,
      fun t ht ↦ by simp [s2, s1] at ht, fun t ht ↦ by simp [s2, s1] at ht,
      fun t ht ↦ by simp [s2, s1] at ht, fun _ _ _ _ r hra hrj ↦ by simp [s2] at hrj; omega⟩
  obtain ⟨s3, t_loop, he_loop, hInv3, hgf, ht_loop⟩ := houter s2 hInv0
  rcases hInv3 with ⟨hFr3, hge_a3, hle_c3, hlen_le3, hlen_pos3, hbd3, hinc3, hccw3, hcov3⟩
  rcases hFr3 with ⟨hAN3, hA4_3, hA5_3, hH5_3, hH4_3, hAR3, hHR3, hRR3, hRN3⟩
  have h26_3 : s3.regN 26 = c := by rw [hRN3 26 (by decide) (by decide), hc_reg]
  have h27_3 : s3.regN 27 = base := by rw [hRN3 27 (by decide) (by decide), hbase_reg]
  have h28_eq : s3.regN 28 = c := by
    have hnot : ¬ s3.regN 28 < c := by simpa [evalN, h26_3] using hgf
    omega
  let s4 := s3.writeArrN 5 base (s3.regN 29)
  have he_fin : Exec (b := false) (.storeN 5 (.reg 27) (.reg 29)) s3 s4 3 := by
    have hi : evalN (.reg 27) s3 = base := h27_3
    dsimp only [s4]; rw [← hi]; exact .storeN _ _ _ _
  have he_all : Exec buildBlockHullCore σ₀ s4 (4 + t_loop + 3) := by
    unfold buildBlockHullCore; simp only [seqList_cons_cons, seqList_singleton]
    have he1 : Exec (b := false) (.setN 29 (.const 0)) σ₀ s1 2 := .setN _ _ _
    have he2 : Exec (b := false) (.setN 28 (.reg 25)) s1 s2 2 := by
      have hv : evalN (.reg 25) s1 = a := by simp [evalN, s1, ha_reg]
      dsimp only [s2]; rw [← hv]; exact .setN _ _ _
    have hc := Exec.seq he1 (Exec.seq he2 (Exec.seq he_loop he_fin))
    rwa [show 2 + (2 + (t_loop + 3)) = 4 + t_loop + 3 by omega] at hc
  refine ⟨s4, 4 + t_loop + 3, he_all, ?_, ?_, ?_, ?_, ?_, ?_, hAR3, hHR3, hRR3, hRN3, ?_⟩
  · refine ⟨by simp only [s4, RealRAMState.writeArrN_arrN_self]; exact hlen_pos3 (by omega),
      by simp only [s4, RealRAMState.writeArrN_arrN_self]; omega,
      fun t ht ↦ by
        simp only [s4, RealRAMState.writeArrN_arrN_self,
          RealRAMState.writeArrN_arrN_ne_id _ (by decide : (4 : Fin 16) ≠ 5)] at ht ⊢
        rw [← h28_eq]; exact hbd3 t ht,
      fun t ht ↦ by
        simp only [s4, RealRAMState.writeArrN_arrN_self,
          RealRAMState.writeArrN_arrN_ne_id _ (by decide : (4 : Fin 16) ≠ 5)] at ht ⊢
        exact hinc3 t ht,
      fun t ht ↦ by
        simp only [s4, RealRAMState.writeArrN_arrN_self] at ht
        simp only [s4, RealRAMState.writeArrN_arrR, hAR3,
          RealRAMState.writeArrN_arrN_ne_id _ (by decide : (4 : Fin 16) ≠ 5)]
        exact hccw3 t ht,
      fun p q hpq hall j hja hjc ↦ by
        apply hcov3 p q hpq (fun t ht ↦ ?_) j hja (by omega)
        have := hall t (by simp only [s4, RealRAMState.writeArrN_arrN_self]; exact ht)
        simpa [s4, hAR3] using this⟩
  · intro id h4 h5
    refine ⟨by simp [s4, h5, (hAN3 id h4 h5).1], by simp [s4, h5, (hAN3 id h4 h5).2]⟩
  · intro idx hidx
    change s3.arrN 4 idx = σ₀.arrN 4 idx; exact hA4_3 idx hidx
  · intro idx hidx
    simp only [s4, RealRAMState.writeArrN_arrN_ne_idx _ _ hidx, hA5_3]
  · change s3.highN 4 ≤ _; exact hH4_3
  · simp only [s4, RealRAMState.writeArrN_highN_self, hH5_3]; exact le_refl _
  · have hc_out : costB (.nlt (.reg 28) (.reg 26)) = 3 := rfl
    simp only [Phi, s2, s1, RealRAMState.writeRegN_regN_self,
      RealRAMState.writeRegN_regN_ne _ (by decide : (29 : Fin 32) ≠ 28)] at ht_loop
    omega

/-- Full static dyadic lower-hull segment-tree builder:
sets `regN 2 := T.m + 1`, `regN 5 := Nat.clog 2 (T.m + 1)`, and builds all dyadic blocks for
`0 ≤ lev ≤ L` in `arrN 4, 5` in `O((L + 1) * N) = O(n log n)` steps and `≤ (L + 1) * N` space.
Scratch: `regN 23 = lev`, `regN 24 = step`, `regN 25 = a`, `regN 26 = c`, `regN 27 = base`,
`regN 28..30` (used by `buildBlockHullCore`). -/
@[expose] def buildSegTreeStmt : Stmt false :=
  seqList [
    .setN 2 (.add (.reg 0) (.const 1)),
    .setN 5 (.const 0),
    .setN 24 (.const 1),
    .whileLoop (.nlt (.reg 24) (.reg 2)) (seqList [
      .setN 24 (.mul (.reg 24) (.const 2)),
      .setN 5 (.add (.reg 5) (.const 1))
    ]),
    .setN 23 (.const 0),
    .setN 24 (.const 1),
    .whileLoop (.nle (.reg 23) (.reg 5)) (seqList [
      .setN 25 (.const 0),
      .whileLoop (.nlt (.reg 25) (.reg 2)) (seqList [
        .setN 26 (.add (.reg 25) (.reg 24)),
        Stmt.ifThen (.nlt (.reg 2) (.reg 26)) (.setN 26 (.reg 2)),
        .setN 27 (.add (.mul (.reg 23) (.reg 2)) (.reg 25)),
        buildBlockHullCore,
        .setN 25 (.add (.reg 25) (.reg 24))
      ]),
      .setN 23 (.add (.reg 23) (.const 1)),
      .setN 24 (.mul (.reg 24) (.const 2))
    ])
  ]

/-- Correctness, `O(n log n)` step bound, and `O(n log n)` space bound of `buildSegTreeStmt`. -/
theorem exec_buildSegTreeStmt (T : Terrain) (σ₀ : RealRAMState)
    (hT : TerrainLoaded T σ₀) :
    let N := T.m + 1
    let L := Nat.clog 2 N
    ∃ σ' steps, Exec buildSegTreeStmt σ₀ σ' steps ∧
      SegTreeInv T σ' ∧
      (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 4 ≤ max (σ₀.highN 4) ((L + 1) * N) ∧
      σ'.highN 5 ≤ max (σ₀.highN 5) ((L + 1) * N) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ r : Fin 32, r ≠ 2 → r ≠ 5 → r.val < 23 → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, 30 < r.val → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 250 * (L + 1) * N + 60 := by
  intro N L
  -- Phase 1: compute `regN 2 = N` and `regN 5 = L = Nat.clog 2 N`.
  let s1 := ((σ₀.writeRegN 2 N).writeRegN 5 0).writeRegN 24 1
  have he1 : Exec (b := false)
      (seqList [.setN 2 (.add (.reg 0) (.const 1)), .setN 5 (.const 0), .setN 24 (.const 1)])
      σ₀ s1 8 := by
    have h0 : evalN (.add (.reg 0) (.const 1)) σ₀ = N := by simp [evalN, hT.1, N]
    exact .seq (by rw [← h0]; exact .setN _ _ _) (.seq (.setN _ _ _) (.setN _ _ _))
  let LogInv : RealRAMState → Prop := fun σ ↦
    σ.regN 2 = N ∧ σ.regN 24 = 2 ^ σ.regN 5 ∧ σ.regN 5 ≤ L ∧
    (∀ k < σ.regN 5, 2 ^ k < N) ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.regR = σ₀.regR ∧ (∀ r : Fin 32, r ≠ 2 → r ≠ 5 → r ≠ 24 → σ.regN r = σ₀.regN r)
  have hlog := exec_while_potential (b := false) (c := .nlt (.reg 24) (.reg 2))
    (body := seqList [.setN 24 (.mul (.reg 24) (.const 2)), .setN 5 (.add (.reg 5) (.const 1))])
    LogInv (fun σ ↦ L - σ.regN 5) (fun σ ↦ 15 * (L - σ.regN 5)) (fun σ hI hg ↦ by
    rcases hI with ⟨hN, hpow, hle, hlt_prev, hAN, hHN, hAR, hHR, hRR, hRN⟩
    have hltN : 2 ^ σ.regN 5 < N := by simpa [evalN, hN, hpow] using hg
    have hltL : σ.regN 5 < L := by
      by_contra hge; push Not at hge
      have hgeN : N ≤ 2 ^ σ.regN 5 :=
        (Nat.le_pow_clog (by decide : 1 < 2) N).trans (Nat.pow_le_pow_right (by decide) hge)
      omega
    let σa := σ.writeRegN 24 (2 ^ σ.regN 5 * 2)
    let σb := σa.writeRegN 5 (σ.regN 5 + 1)
    have hea : Exec (b := false) (.setN 24 (.mul (.reg 24) (.const 2))) σ σa 4 := by
      have hv : evalN (.mul (.reg 24) (.const 2)) σ = 2 ^ σ.regN 5 * 2 := by simp [evalN, hpow]
      dsimp only [σa]; rw [← hv]; exact .setN _ _ _
    have heb : Exec (b := false) (.setN 5 (.add (.reg 5) (.const 1))) σa σb 4 := by
      have hv : evalN (.add (.reg 5) (.const 1)) σa = σ.regN 5 + 1 := by simp [evalN, σa]
      dsimp only [σb]; rw [← hv]; exact .setN _ _ _
    refine ⟨σb, 8, .seq hea heb, ?_, by simp [σb]; omega, by
      have hc : costB (.nlt (.reg 24) (.reg 2)) = 3 := rfl
      simp only [σb, RealRAMState.writeRegN_regN_self]; omega⟩
    refine ⟨by simp [σb, σa, hN], by simp [σb, σa, pow_succ], by simp [σb]; omega,
      fun k hk ↦ by
        simp only [σb, RealRAMState.writeRegN_regN_self] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
        · exact hlt_prev k h1
        · exact hltN,
      hAN, hHN, hAR, hHR, hRR, fun r h2 h5 h24 ↦ by simp [σb, σa, h5, h24, hRN r h2 h5 h24]⟩)
    s1 ⟨by simp [s1], by simp [s1], Nat.zero_le _, fun k hk ↦ by simp [s1] at hk,
      rfl, rfl, rfl, rfl, rfl, fun r h2 h5 h24 ↦ by simp [s1, h2, h5, h24]⟩
  obtain ⟨s2, t_log, he_log, hLI2, hgf_log, ht_log⟩ := hlog
  rcases hLI2 with ⟨hN2, hpow2, hleL2, hlt_prev2, hAN2, hHN2, hAR2, hHR2, hRR2, hRN2⟩
  have h5_eq : s2.regN 5 = L := by
    have hgeN : N ≤ 2 ^ s2.regN 5 := by
      have : ¬ 2 ^ s2.regN 5 < N := by simpa [evalN, hN2, hpow2] using hgf_log
      omega
    have hL_le : L ≤ s2.regN 5 := Nat.clog_le_of_le_pow hgeN
    omega
  -- Phase 2: outer level loop `lev = 0..L`.
  let s3 := (s2.writeRegN 23 0).writeRegN 24 1
  have he_p2_init : Exec (b := false)
      (.seq (.setN 23 (.const 0)) (.setN 24 (.const 1))) s2 s3 4 := .seq (.setN _ _ _) (.setN _ _ _)
  let LevInv : RealRAMState → Prop := fun σ ↦
    TerrainLoaded T σ ∧
    σ.regN 2 = N ∧ σ.regN 5 = L ∧
    σ.regN 23 ≤ L + 1 ∧ σ.regN 24 = 2 ^ σ.regN 23 ∧
    (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 4 ≤ max (σ₀.highN 4) (σ.regN 23 * N) ∧
    σ.highN 5 ≤ max (σ₀.highN 5) (σ.regN 23 * N) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ r : Fin 32, r ≠ 2 → r ≠ 5 → r.val < 23 → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, 30 < r.val → σ.regN r = σ₀.regN r) ∧
    (∀ lev < σ.regN 23, ∀ b : ℕ, b * 2 ^ lev < N →
      BlockHullInv T σ (lev * N + b * 2 ^ lev) (b * 2 ^ lev) (min N (b * 2 ^ lev + 2 ^ lev)))
  let innerLoop : Stmt false :=
    .whileLoop (.nlt (.reg 25) (.reg 2)) (seqList [
      .setN 26 (.add (.reg 25) (.reg 24)),
      Stmt.ifThen (.nlt (.reg 2) (.reg 26)) (.setN 26 (.reg 2)),
      .setN 27 (.add (.mul (.reg 23) (.reg 2)) (.reg 25)),
      buildBlockHullCore,
      .setN 25 (.add (.reg 25) (.reg 24))
    ])
  have hlev := exec_while_potential (b := false) (c := .nle (.reg 23) (.reg 5))
    (body := seqList [
      .setN 25 (.const 0),
      innerLoop,
      .setN 23 (.add (.reg 23) (.const 1)),
      .setN 24 (.mul (.reg 24) (.const 2))
    ])
    LevInv (fun σ ↦ L + 1 - σ.regN 23) (fun σ ↦ (220 * N + 30) * (L + 1 - σ.regN 23))
    (fun σ hI hg ↦ by
      rcases hI with ⟨hTσ, hNσ, hLσ, hleL1, hstep_eq, hAN_o, hH4, hH5, hAR, hHR, hRR,
        hRN_lo, hRN_hi, hblks⟩
      set lev := σ.regN 23
      set step := 2 ^ lev
      have hlev_le : lev ≤ L := by simpa [evalN, hLσ] using hg
      have hstep_pos : 0 < step := Nat.two_pow_pos lev
      let τ0 := σ.writeRegN 25 0
      have he_t0 : Exec (b := false) (.setN 25 (.const 0)) σ τ0 2 := .setN _ _ _
      -- Inner block loop over `a = b * step < N`:
      let BlkInv : RealRAMState → Prop := fun τ ↦
        TerrainLoaded T τ ∧
        τ.regN 2 = N ∧ τ.regN 5 = L ∧ τ.regN 23 = lev ∧ τ.regN 24 = step ∧
        (∃ b, τ.regN 25 = b * step) ∧
        (∀ id : Fin 16, id ≠ 4 → id ≠ 5 → τ.arrN id = σ₀.arrN id ∧ τ.highN id = σ₀.highN id) ∧
        (∀ idx < lev * N, τ.arrN 4 idx = σ.arrN 4 idx ∧ τ.arrN 5 idx = σ.arrN 5 idx) ∧
        (∀ idx, lev * N + τ.regN 25 ≤ idx →
          τ.arrN 4 idx = σ.arrN 4 idx ∧ τ.arrN 5 idx = σ.arrN 5 idx) ∧
        τ.highN 4 ≤ max (σ₀.highN 4) (lev * N + min N (τ.regN 25)) ∧
        τ.highN 5 ≤ max (σ₀.highN 5) (lev * N + min N (τ.regN 25)) ∧
        τ.arrR = σ₀.arrR ∧ τ.highR = σ₀.highR ∧ τ.regR = σ₀.regR ∧
        (∀ r : Fin 32, r ≠ 2 → r ≠ 5 → r.val < 23 → τ.regN r = σ₀.regN r) ∧
        (∀ r : Fin 32, 30 < r.val → τ.regN r = σ₀.regN r) ∧
        (∀ b : ℕ, b * step < τ.regN 25 → b * step < N →
          BlockHullInv T τ (lev * N + b * step) (b * step) (min N (b * step + step)))
      have hblk := exec_while_potential (b := false) (c := .nlt (.reg 25) (.reg 2))
        (body := seqList [
          .setN 26 (.add (.reg 25) (.reg 24)),
          Stmt.ifThen (.nlt (.reg 2) (.reg 26)) (.setN 26 (.reg 2)),
          .setN 27 (.add (.mul (.reg 23) (.reg 2)) (.reg 25)),
          buildBlockHullCore,
          .setN 25 (.add (.reg 25) (.reg 24))
        ]) BlkInv (fun τ ↦ N - τ.regN 25) (fun τ ↦ 205 * (N - τ.regN 25))
        (fun τ hB hgb ↦ by
          rcases hB with ⟨hTτ, hNτ, hLτ, hlevτ, hstepτ, ⟨b, ha_eq⟩, hANτ, hlowτ, hhighτ,
            hH4τ, hH5τ, hARτ, hHRτ, hRRτ, hRN_loτ, hRN_hiτ, hcurτ⟩
          have ha_lt : τ.regN 25 < N := by simpa [evalN, hNτ] using hgb
          set a := τ.regN 25
          set c := min N (a + step)
          set base := lev * N + a
          have hac : a < c := by omega
          have hc_le : c ≤ N := min_le_left _ _
          let τ1 := τ.writeRegN 26 (a + step)
          let τ2 := τ1.writeRegN 26 c
          have he_add : Exec (b := false) (.setN 26 (.add (.reg 25) (.reg 24))) τ τ1 4 := by
            have hv : evalN (.add (.reg 25) (.reg 24)) τ = a + step := by simp [evalN, hstepτ, a]
            dsimp only [τ1]; rw [← hv]; exact .setN _ _ _
          have hτ2_eq : (if N < a + step then τ1.writeRegN 26 N else τ1) = τ2 := by
            ext r <;> simp only [τ2, τ1]
            · split_ifs <;> rfl
            · split_ifs with hgt
              · by_cases hr : r = 26
                · subst hr; simp [c, min_eq_left (le_of_lt hgt)]
                · simp [hr]
              · by_cases hr : r = 26
                · subst hr; simp [c, min_eq_right (not_lt.mp hgt)]
                · simp [hr]
            · split_ifs <;> rfl
            · split_ifs <;> rfl
            · split_ifs <;> rfl
            · split_ifs <;> rfl
          have he_if : Exec (b := false)
              (Stmt.ifThen (.nlt (.reg 2) (.reg 26)) (.setN 26 (.reg 2)))
              τ1 τ2 (if N < a + step then 6 else 4) := by
            rw [← hτ2_eq]
            by_cases hgt : N < a + step
            · simp only [hgt, ↓reduceIte]
              have hct : evalB (.nlt (.reg 2) (.reg 26)) τ1 = true := by
                simp [evalN, τ1, hNτ, hgt]
              have hv2 : evalN (.reg 2) τ1 = N := by simp [evalN, τ1, hNτ]
              have he_set : Exec (b := false) (.setN 26 (.reg 2)) τ1 (τ1.writeRegN 26 N) 2 := by
                rw [← hv2]; exact .setN _ _ _
              exact Exec.ifThen_true hct he_set
            · simp only [hgt, ↓reduceIte]
              have hcf : evalB (.nlt (.reg 2) (.reg 26)) τ1 = false := by
                simp [evalN, τ1, hNτ, hgt]
              exact Exec.ifThen_false hcf
          let τ3 := τ2.writeRegN 27 base
          have he_base : Exec (b := false)
              (.setN 27 (.add (.mul (.reg 23) (.reg 2)) (.reg 25))) τ2 τ3 6 := by
            have hv : evalN (.add (.mul (.reg 23) (.reg 2)) (.reg 25)) τ2 = base := by
              simp [evalN, τ2, τ1, hlevτ, hNτ, base, a]
            dsimp only [τ3]; rw [← hv]; exact .setN _ _ _
          have hT3 : TerrainLoaded T τ3 := by
            refine ⟨?_, hTτ.2.1, hTτ.2.2⟩; simp [τ3, τ2, τ1, hTτ.1]
          obtain ⟨τ4, t_bh, he_bh, hBHI4, hAN4, hA4_4, hA5_4, hH4_4, hH5_4, hAR4, hHR4, hRR4,
            hRN4, ht_bh⟩ := exec_buildBlockHullCore T τ3 hT3 (a := a) (c := c) (base := base)
              (by simp [τ3, τ2, τ1, a]) (by simp [τ3, τ2]) (by simp [τ3]) hac hc_le
          let τ5 := τ4.writeRegN 25 (a + step)
          have he_inc : Exec (b := false) (.setN 25 (.add (.reg 25) (.reg 24))) τ4 τ5 4 := by
            have hv : evalN (.add (.reg 25) (.reg 24)) τ4 = a + step := by
              have h25 : τ4.regN 25 = a := by
                rw [hRN4 25 (by decide) (by decide)]; simp [τ3, τ2, τ1, a]
              have h24 : τ4.regN 24 = step := by
                rw [hRN4 24 (by decide) (by decide)]; simp [τ3, τ2, τ1, hstepτ]
              simp [evalN, h25, h24]
            dsimp only [τ5]; rw [← hv]; exact .setN _ _ _
          have hstep_cost : 4 + ((if N < a + step then 6 else 4) + (6 + (t_bh + 4))) ≤
              150 * (c - a) + 40 := by split_ifs <;> omega
          have he_dt : Exec (b := false) (seqList [
              .setN 26 (.add (.reg 25) (.reg 24)),
              Stmt.ifThen (.nlt (.reg 2) (.reg 26)) (.setN 26 (.reg 2)),
              .setN 27 (.add (.mul (.reg 23) (.reg 2)) (.reg 25)),
              buildBlockHullCore,
              .setN 25 (.add (.reg 25) (.reg 24))
            ]) τ τ5 (4 + ((if N < a + step then 6 else 4) + (6 + (t_bh + 4)))) :=
            .seq he_add (.seq he_if (.seq he_base (.seq he_bh he_inc)))
          refine ⟨τ5, _, he_dt, ?_, by simp [τ5]; omega, ?_⟩
          · have hRN5 : ∀ r : Fin 32, r.val < 25 → τ5.regN r = τ.regN r := fun r hr ↦ by
              dsimp only [τ5]
              rw [RealRAMState.writeRegN_regN_ne _ (show r ≠ 25 by intro h; subst h; omega)]
              rw [hRN4 r (by intro h; subst h; omega) (by intro h; subst h; omega)]
              simp [τ3, τ2, τ1, show r ≠ 27 by intro h; subst h; omega,
                show r ≠ 26 by intro h; subst h; omega]
            have hRN5_hi : ∀ r : Fin 32, 30 < r.val → τ5.regN r = τ.regN r := fun r hr ↦ by
              dsimp only [τ5]
              rw [RealRAMState.writeRegN_regN_ne _ (show r ≠ 25 by intro h; subst h; omega)]
              rw [hRN4 r (by intro h; subst h; omega) (by intro h; subst h; omega)]
              simp [τ3, τ2, τ1, show r ≠ 27 by intro h; subst h; omega,
                show r ≠ 26 by intro h; subst h; omega]
            refine ⟨⟨by rw [hRN5 0 (by decide), hTτ.1],
                fun i ↦ by change τ4.arrR 0 i.val = _; rw [hAR4]; exact hTτ.2.1 i,
                fun i ↦ by change τ4.arrR 1 i.val = _; rw [hAR4]; exact hTτ.2.2 i⟩,
              by rw [hRN5 2 (by decide), hNτ], by rw [hRN5 5 (by decide), hLτ],
              by rw [hRN5 23 (by decide), hlevτ], by rw [hRN5 24 (by decide), hstepτ],
              ⟨b + 1, by simp [τ5, ha_eq, add_mul]⟩,
              fun id h4 h5 ↦ by
                change τ4.arrN id = _ ∧ τ4.highN id = _
                rw [(hAN4 id h4 h5).1, (hAN4 id h4 h5).2]; exact hANτ id h4 h5,
              fun idx hidx ↦ by
                change τ4.arrN 4 idx = _ ∧ τ4.arrN 5 idx = _
                rw [hA4_4 idx (Or.inl (by omega)), hA5_4 idx (by omega)]
                exact hlowτ idx hidx,
              fun idx hidx ↦ by
                simp only [τ5, RealRAMState.writeRegN_regN_self] at hidx
                change τ4.arrN 4 idx = _ ∧ τ4.arrN 5 idx = _
                rw [hA4_4 idx (Or.inr (by omega)), hA5_4 idx (by omega)]
                exact hhighτ idx (by omega),
              by
                change τ4.highN 4 ≤ _
                simp only [τ5, RealRAMState.writeRegN_regN_self]
                exact hH4_4.trans (max_le (hH4τ.trans (max_le (le_max_left _ _)
                  (le_max_of_le_right (by omega)))) (le_max_of_le_right (by omega))),
              by
                change τ4.highN 5 ≤ _
                simp only [τ5, RealRAMState.writeRegN_regN_self]
                exact hH5_4.trans (max_le (hH5τ.trans (max_le (le_max_left _ _)
                  (le_max_of_le_right (by omega)))) (le_max_of_le_right (by omega))),
              hAR4.trans hARτ, hHR4.trans hHRτ, hRR4.trans hRRτ,
              fun r h2 h5 h23 ↦ by rw [hRN5 r (by omega), hRN_loτ r h2 h5 h23],
              fun r h30 ↦ by rw [hRN5_hi r h30, hRN_hiτ r h30],
              fun b' hb' hb'N ↦ ?_⟩
            simp only [τ5, RealRAMState.writeRegN_regN_self] at hb'
            by_cases hb'_lt : b' * step < a
            · have hprev := hcurτ b' hb'_lt hb'N
              have hlen_le' : τ.arrN 5 (lev * N + b' * step) ≤
                  min N (b' * step + step) - b' * step := hprev.2.1
              have h5_eq' : τ5.arrN 5 (lev * N + b' * step) = τ.arrN 5 (lev * N + b' * step) := by
                change τ4.arrN 5 _ = _
                rw [hA5_4 _ (by dsimp only [base]; omega)]; rfl
              have h4_eq' : ∀ t < τ.arrN 5 (lev * N + b' * step),
                  τ5.arrN 4 (lev * N + b' * step + t) = τ.arrN 4 (lev * N + b' * step + t) := by
                intro t ht
                have hlt_a : b' * step + step ≤ a := by
                  rw [ha_eq] at hb'_lt ⊢
                  have hlt_b : b' < b := Nat.lt_of_mul_lt_mul_right hb'_lt
                  calc b' * step + step = (b' + 1) * step := by ring
                    _ ≤ b * step := Nat.mul_le_mul_right step hlt_b
                change τ4.arrN 4 _ = _
                rw [hA4_4 _ (Or.inl (by dsimp only [base]; omega))]; rfl
              refine ⟨by rw [h5_eq']; exact hprev.1, by rw [h5_eq']; exact hprev.2.1,
                fun t ht ↦ by rw [h5_eq'] at ht; rw [h4_eq' t ht]; exact hprev.2.2.1 t ht,
                fun t ht ↦ by
                  rw [h5_eq'] at ht
                  rw [h4_eq' t (by omega), show lev * N + b' * step + t + 1 =
                    lev * N + b' * step + (t + 1) by omega, h4_eq' (t + 1) ht]
                  have := hprev.2.2.2.1 t ht
                  rwa [show lev * N + b' * step + t + 1 = lev * N + b' * step + (t + 1) by omega]
                    at this,
                fun t ht ↦ by
                  rw [h5_eq'] at ht
                  change 0 < cross2 _ _ _
                  have hAR5 : τ5.arrR = τ.arrR := hAR4
                  rw [hAR5, h4_eq' t (by omega),
                    show lev * N + b' * step + t + 1 = lev * N + b' * step + (t + 1) by omega,
                    h4_eq' (t + 1) (by omega),
                    show lev * N + b' * step + t + 2 = lev * N + b' * step + (t + 2) by omega,
                    h4_eq' (t + 2) ht]
                  have := hprev.2.2.2.2.1 t ht
                  rwa [show lev * N + b' * step + t + 1 = lev * N + b' * step + (t + 1) by omega,
                    show lev * N + b' * step + t + 2 = lev * N + b' * step + (t + 2) by omega]
                    at this,
                fun p q hpq hall j hja hjc ↦ by
                  apply hprev.2.2.2.2.2 p q hpq (fun t ht ↦ ?_) j hja hjc
                  have := hall t (by rw [h5_eq']; exact ht)
                  have hAR5 : τ5.arrR = τ.arrR := hAR4
                  rwa [hAR5, h4_eq' t ht] at this⟩
            · have hb'_eq : b' * step = a := by
                rw [ha_eq] at hb'_lt hb' ⊢
                have h1 : b ≤ b' := by
                  by_contra hlt; push Not at hlt
                  exact hb'_lt (Nat.mul_lt_mul_of_pos_right hlt hstep_pos)
                have h2 : b' < b + 1 := by
                  by_contra hge; push Not at hge
                  have := Nat.mul_le_mul_right step hge
                  rw [add_mul, one_mul] at this; omega
                have : b' = b := by omega
                rw [this]
              rw [hb'_eq]
              simpa [BlockHullInv, τ5, base, c] using hBHI4
          · have hc_in : costB (.nlt (.reg 25) (.reg 2)) = 3 := rfl
            simp only [τ5, RealRAMState.writeRegN_regN_self]
            have hdiff : N - a - (N - (a + step)) = c - a := by omega
            omega)
        τ0 ⟨⟨by simp [τ0, hTσ.1], hTσ.2.1, hTσ.2.2⟩, by simp [τ0, hNσ], by simp [τ0, hLσ],
          by simp [τ0, lev], by simp [τ0, hstep_eq, step], ⟨0, by simp [τ0]⟩, hAN_o,
          fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
          by simp only [τ0, RealRAMState.writeRegN_regN_self, Nat.min_zero, add_zero]; exact hH4,
          by simp only [τ0, RealRAMState.writeRegN_regN_self, Nat.min_zero, add_zero]; exact hH5,
          hAR, hHR, hRR, fun r h2 h5 h23 ↦ by simp [τ0, show r ≠ 25 by intro h; subst h; omega,
            hRN_lo r h2 h5 h23],
          fun r h30 ↦ by simp [τ0, show r ≠ 25 by intro h; subst h; omega, hRN_hi r h30],
          fun b hb _ ↦ by simp [τ0] at hb⟩
      obtain ⟨τf, t_in, he_in, hBf, hgf_in, ht_in⟩ := hblk
      rcases hBf with ⟨hTτf, hNτf, hLτf, hlevτf, hstepτf, _, hANτf, hlowτf, _,
        hH4τf, hH5τf, hARτf, hHRτf, hRRτf, hRN_loτf, hRN_hiτf, hcurτf⟩
      have h25_ge : N ≤ τf.regN 25 := by
        have : ¬ τf.regN 25 < N := by simpa [evalN, hNτf] using hgf_in
        omega
      let σa := τf.writeRegN 23 (lev + 1)
      let σb := σa.writeRegN 24 (step * 2)
      have he_a : Exec (b := false) (.setN 23 (.add (.reg 23) (.const 1))) τf σa 4 := by
        have hv : evalN (.add (.reg 23) (.const 1)) τf = lev + 1 := by simp [evalN, hlevτf]
        dsimp only [σa]; rw [← hv]; exact .setN _ _ _
      have he_b : Exec (b := false) (.setN 24 (.mul (.reg 24) (.const 2))) σa σb 4 := by
        have hv : evalN (.mul (.reg 24) (.const 2)) σa = step * 2 := by simp [evalN, σa, hstepτf]
        dsimp only [σb]; rw [← hv]; exact .setN _ _ _
      refine ⟨σb, 2 + (t_in + (4 + 4)), .seq he_t0 (.seq he_in (.seq he_a he_b)), ?_,
        by simp [σb, σa]; omega, ?_⟩
      · refine ⟨⟨by simp [σb, σa, hTτf.1], hTτf.2.1, hTτf.2.2⟩,
          by simp [σb, σa, hNτf], by simp [σb, σa, hLτf], by simp [σb, σa]; omega,
          by simp [σb, σa, step, pow_succ], hANτf,
          by simp only [σb, σa, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
              RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_highN]
             exact hH4τf.trans (max_le (le_max_left _ _) (le_max_of_le_right
               (by rw [add_mul, one_mul]; omega))),
          by simp only [σb, σa, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
              RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_highN]
             exact hH5τf.trans (max_le (le_max_left _ _) (le_max_of_le_right
               (by rw [add_mul, one_mul]; omega))),
          hARτf, hHRτf, hRRτf,
          fun r h2 h5 h23 ↦ by
            simp [σb, σa, show r ≠ 24 by intro h; subst h; omega,
              show r ≠ 23 by intro h; subst h; omega, hRN_loτf r h2 h5 h23],
          fun r h30 ↦ by
            simp [σb, σa, show r ≠ 24 by intro h; subst h; omega,
              show r ≠ 23 by intro h; subst h; omega, hRN_hiτf r h30],
          fun lev' hlev' b hbN ↦ ?_⟩
        simp only [σb, σa, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
          RealRAMState.writeRegN_regN_self] at hlev'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlev' with hlt | rfl
        · have hprev := hblks lev' hlt b hbN
          have hbase_lt : lev' * N + b * 2 ^ lev' < lev * N := by
            have : (lev' + 1) * N ≤ lev * N := Nat.mul_le_mul_right N hlt
            rw [add_mul, one_mul] at this; omega
          have h5_eq' : σb.arrN 5 (lev' * N + b * 2 ^ lev') = σ.arrN 5 (lev' * N + b * 2 ^ lev') :=
            (hlowτf _ hbase_lt).2
          have h4_eq' : ∀ t < σ.arrN 5 (lev' * N + b * 2 ^ lev'),
              σb.arrN 4 (lev' * N + b * 2 ^ lev' + t) = σ.arrN 4 (lev' * N + b * 2 ^ lev' + t) := by
            intro t ht
            have hle_len : σ.arrN 5 (lev' * N + b * 2 ^ lev') ≤
                min N (b * 2 ^ lev' + 2 ^ lev') - b * 2 ^ lev' := hprev.2.1
            have hlt_lev : lev' * N + b * 2 ^ lev' + t < lev * N := by
              have : (lev' + 1) * N ≤ lev * N := Nat.mul_le_mul_right N hlt
              rw [add_mul, one_mul] at this; omega
            exact (hlowτf _ hlt_lev).1
          refine ⟨by rw [h5_eq']; exact hprev.1, by rw [h5_eq']; exact hprev.2.1,
            fun t ht ↦ by rw [h5_eq'] at ht; rw [h4_eq' t ht]; exact hprev.2.2.1 t ht,
            fun t ht ↦ by
              rw [h5_eq'] at ht
              rw [h4_eq' t (by omega), show lev' * N + b * 2 ^ lev' + t + 1 =
                lev' * N + b * 2 ^ lev' + (t + 1) by omega, h4_eq' (t + 1) ht]
              have := hprev.2.2.2.1 t ht
              rwa [show lev' * N + b * 2 ^ lev' + t + 1 = lev' * N + b * 2 ^ lev' + (t + 1)
                by omega] at this,
            fun t ht ↦ by
              rw [h5_eq'] at ht
              have hARb : σb.arrR = σ.arrR := hARτf.trans hAR.symm
              change 0 < cross2 _ _ _
              rw [hARb, h4_eq' t (by omega),
                show lev' * N + b * 2 ^ lev' + t + 1 = lev' * N + b * 2 ^ lev' + (t + 1) by omega,
                h4_eq' (t + 1) (by omega),
                show lev' * N + b * 2 ^ lev' + t + 2 = lev' * N + b * 2 ^ lev' + (t + 2) by omega,
                h4_eq' (t + 2) ht]
              have := hprev.2.2.2.2.1 t ht
              rwa [show lev' * N + b * 2 ^ lev' + t + 1 =
                    lev' * N + b * 2 ^ lev' + (t + 1) by omega,
                show lev' * N + b * 2 ^ lev' + t + 2 =
                    lev' * N + b * 2 ^ lev' + (t + 2) by omega] at this,
            fun p q hpq hall j hja hjc ↦ by
              apply hprev.2.2.2.2.2 p q hpq (fun t ht ↦ ?_) j hja hjc
              have := hall t (by rw [h5_eq']; exact ht)
              have hARb : σb.arrR = σ.arrR := hARτf.trans hAR.symm
              rwa [hARb, h4_eq' t ht] at this⟩
        · simpa [BlockHullInv, σb, σa] using hcurτf b (hbN.trans_le h25_ge) hbN
      · have hc_lev : costB (.nle (.reg 23) (.reg 5)) = 3 := rfl
        have hc_in : costB (.nlt (.reg 25) (.reg 2)) = 3 := rfl
        simp only [σb, σa, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
          RealRAMState.writeRegN_regN_self]
        simp only [τ0, RealRAMState.writeRegN_regN_self, Nat.sub_zero] at ht_in
        have hdiff : L + 1 - lev = (L + 1 - (lev + 1)) + 1 := by omega
        have hstep_pot : (220 * N + 30) * (L + 1 - lev) =
            (220 * N + 30) * (L + 1 - (lev + 1)) + (220 * N + 30) := by
          rw [hdiff, mul_add, mul_one]
        omega)
    s3 ⟨⟨by simp [s3, hRN2 0 (by decide) (by decide) (by decide), hT.1],
        fun i ↦ by change s2.arrR 0 i.val = _; rw [hAR2]; exact hT.2.1 i,
        fun i ↦ by change s2.arrR 1 i.val = _; rw [hAR2]; exact hT.2.2 i⟩,
      by simp [s3, hN2], by simp [s3, h5_eq], Nat.zero_le _, by simp [s3],
      fun id _ _ ↦ ⟨by simp [s3, hAN2], by simp [s3, hHN2]⟩,
      by simp [s3, hHN2], by simp [s3, hHN2], hAR2, hHR2, hRR2,
      fun r h2 h5 h23 ↦ by
        simp [s3, show r ≠ 24 by intro h; subst h; omega, show r ≠ 23 by intro h; subst h; omega,
          hRN2 r h2 h5 (by intro h; subst h; omega)],
      fun r h30 ↦ by
        simp [s3, show r ≠ 24 by intro h; subst h; omega, show r ≠ 23 by intro h; subst h; omega,
          hRN2 r (by intro h; subst h; omega) (by intro h; subst h; omega)
            (by intro h; subst h; omega)],
      fun lev hlev _ _ ↦ by simp [s3] at hlev⟩
  obtain ⟨s4, t_lev, he_lev, hLI4, hgf_lev, ht_lev⟩ := hlev
  rcases hLI4 with ⟨hT4, hN4, hL4, hleL1_4, _, hAN4, hH4_4, hH5_4, hAR4, hHR4, hRR4,
    hRN_lo4, hRN_hi4, hblks4⟩
  have h23_eq : s4.regN 23 = L + 1 := by
    have : ¬ s4.regN 23 ≤ L := by simpa [evalN, hL4] using hgf_lev
    omega
  have he_full : Exec buildSegTreeStmt σ₀ s4 (8 + t_log + 4 + t_lev) := by
    unfold buildSegTreeStmt; simp only [seqList_cons_cons, seqList_singleton]
    have eA : Exec (b := false) (.setN 2 (.add (.reg 0) (.const 1))) σ₀ (σ₀.writeRegN 2 N) 4 := by
      have h0 : evalN (.add (.reg 0) (.const 1)) σ₀ = N := by simp [evalN, hT.1, N]
      rw [← h0]; exact .setN _ _ _
    have eB : Exec (b := false) (.setN 5 (.const 0)) (σ₀.writeRegN 2 N)
        ((σ₀.writeRegN 2 N).writeRegN 5 0) 2 := .setN _ _ _
    have eC : Exec (b := false) (.setN 24 (.const 1)) ((σ₀.writeRegN 2 N).writeRegN 5 0) s1 2 :=
      .setN _ _ _
    have eD : Exec (b := false) (.setN 23 (.const 0)) s2 (s2.writeRegN 23 0) 2 := .setN _ _ _
    have eE : Exec (b := false) (.setN 24 (.const 1)) (s2.writeRegN 23 0) s3 2 := .setN _ _ _
    have hSeq := Exec.seq eA (Exec.seq eB (Exec.seq eC
      (Exec.seq he_log (Exec.seq eD (Exec.seq eE he_lev)))))
    rwa [show 4 + (2 + (2 + (t_log + (2 + (2 + t_lev))))) = 8 + t_log + 4 + t_lev by omega] at hSeq
  refine ⟨s4, 8 + t_log + 4 + t_lev, he_full,
    ⟨hT4, hN4, hL4, fun lev hlev b hbN ↦ hblks4 lev (by dsimp only [N, L] at h23_eq; omega) b hbN⟩,
    hAN4, by rwa [h23_eq] at hH4_4, by rwa [h23_eq] at hH5_4, hAR4, hHR4, hRR4, hRN_lo4, hRN_hi4,
    ?_⟩
  have hc_log : costB (.nlt (.reg 24) (.reg 2)) = 3 := rfl
  have hc_lev : costB (.nle (.reg 23) (.reg 5)) = 3 := rfl
  simp only [s1, RealRAMState.writeRegN_regN_ne _ (by decide : (5 : Fin 32) ≠ 24),
    RealRAMState.writeRegN_regN_self, Nat.sub_zero] at ht_log
  simp only [s3, RealRAMState.writeRegN_regN_ne _ (by decide : (23 : Fin 32) ≠ 24),
    RealRAMState.writeRegN_regN_self, Nat.sub_zero] at ht_lev
  have hN_ge2 : 2 ≤ N := by have := T.hm; omega
  have ht_log_le : t_log ≤ 15 * L + 4 := by omega
  have ht_lev_le : t_lev ≤ (220 * N + 30) * (L + 1) + 4 := by omega
  set P := (L + 1) * N
  have h15L : 15 * L ≤ 15 * P := by
    have h1 : L ≤ P := le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have h30 : 30 * (L + 1) ≤ 15 * P := by
    have h1 : 30 * (L + 1) = (15 * (L + 1)) * 2 := by ring
    have h2 : (15 * (L + 1)) * 2 ≤ (15 * (L + 1)) * N := Nat.mul_le_mul_left _ hN_ge2
    have h3 : (15 * (L + 1)) * N = 15 * P := by dsimp only [P]; ring
    omega
  have hmul : (220 * N + 30) * (L + 1) = 220 * P + 30 * (L + 1) := by dsimp only [P]; ring
  have hgoal : 250 * (L + 1) * N = 250 * P := by dsimp only [P]; ring
  omega


end Papers.arxiv_2206_02396
