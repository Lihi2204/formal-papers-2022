module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.ExactTriangleCase1Base
public import Papers.arxiv_2206_02396.ExactTriangleCase2Geom
public import Papers.arxiv_2206_02396.RealRAMHoare

/-!
# Deterministic Linear-Time Upper-Hull Cross Optimizer for Theorem 1 Case (ii)

This module implements and verifies the two pure Real-RAM (`Stmt false`) linear-time subroutines
that solve the bivariate fractional cross-optimization problem
`max { 2 * (b_j - a_i) / (1 - u_i * v_j) : i ∈ L_right, j ∈ R_left }` in deterministic
`O(|L_right| + |R_left|)` time and `O(|R_left|)` auxiliary space:

* `buildUpperHullStmt : Stmt false`: Andrew's monotone-chain upper hull of the `R`-chords in
  `ord[lo .. mid - 1]` (already sorted by increasing `v = arrR 7`), producing `H_B` in
  `arrR 8[0..q-1]` (`v_hull`), `arrR 9[0..q-1]` (`b_hull`), `regN 12 = q` in `O(mid - lo)` steps.
* `optCrossLinearStmt : Stmt false`: monotone two-pointer Megiddo/Dinkelbach scan of the
  `L`-chords in `ord[mid .. hi - 1]` (already sorted by increasing `u = arrR 7`) against `H_B`,
  updating `BestTriInv T` in `regR 0..6` in deterministic `O((hi - mid) + q)` steps with zero
  array writes.

## Main definitions

* `Papers.arxiv_2206_02396.UpperHullInv`
* `Papers.arxiv_2206_02396.buildUpperHullStmt`
* `Papers.arxiv_2206_02396.recordCase2TriStmt`
* `Papers.arxiv_2206_02396.optCrossLinearStmt`

## Main results

* `Papers.arxiv_2206_02396.exec_buildUpperHullStmt`
* `Papers.arxiv_2206_02396.exec_optCrossLinearStmt`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Upper-Hull Convexity Lemmas -/

/-- Upper-hull invariant on `(arrR 8 = v_hull, arrR 9 = b_hull, len = q)` with respect to the
`R`-chords (`arrN 1 = 0`) in `ord[lo .. p - 1]`. -/
@[expose] def UpperHullInv (lo p : ℕ) (σ : RealRAMState) : Prop :=
  let q := σ.regN 12
  q ≤ p - lo ∧
  (∀ j, j < q → ∃ r, lo ≤ r ∧ r < p ∧ σ.arrN 1 (σ.arrN 2 r) = 0 ∧
    σ.arrR 8 j = σ.arrR 7 (σ.arrN 2 r) ∧ σ.arrR 9 j = σ.arrR 6 (σ.arrN 2 r)) ∧
  (∀ j, j + 1 < q → σ.arrR 8 j < σ.arrR 8 (j + 1)) ∧
  (∀ j, j + 2 < q →
    cross2 (mkPt (σ.arrR 8 j) (σ.arrR 9 j))
      (mkPt (σ.arrR 8 (j + 1)) (σ.arrR 9 (j + 1)))
      (mkPt (σ.arrR 8 (j + 2)) (σ.arrR 9 (j + 2))) < 0) ∧
  (∀ r, lo ≤ r → r < p → σ.arrN 1 (σ.arrN 2 r) = 0 →
    ∀ s : ℝ, ∃ j, j < q ∧
      σ.arrR 6 (σ.arrN 2 r) + s * σ.arrR 7 (σ.arrN 2 r) ≤
        σ.arrR 9 j + s * σ.arrR 8 j)

/-- Frame-transfer invariance of `UpperHullInv` when registers/arrays it reads agree. -/
theorem upperHullInv_congr {lo p : ℕ} {σ₁ σ₂ : RealRAMState}
    (h12 : σ₂.regN 12 = σ₁.regN 12) (hA1 : σ₂.arrN 1 = σ₁.arrN 1) (hA2 : σ₂.arrN 2 = σ₁.arrN 2)
    (hR6 : σ₂.arrR 6 = σ₁.arrR 6) (hR7 : σ₂.arrR 7 = σ₁.arrR 7) (hR8 : σ₂.arrR 8 = σ₁.arrR 8)
    (hR9 : σ₂.arrR 9 = σ₁.arrR 9) (h : UpperHullInv lo p σ₁) : UpperHullInv lo p σ₂ := by
  simpa [UpperHullInv, h12, hA1, hA2, hR6, hR7, hR8, hR9] using h

/-- Key 5-line domination step for upper-hull popping: if `x₁ < x₂ < x₃` and
`0 ≤ cross2 (x₁, y₁) (x₂, y₂) (x₃, y₃)`, then for every slope `s : ℝ`, the linear functional
`y + s * x` at `(x₂, y₂)` is bounded above by `max (y₁ + s * x₁) (y₃ + s * x₃)`. -/
theorem upperHull_pop_domination {x₁ y₁ x₂ y₂ x₃ y₃ s : ℝ}
    (hx12 : x₁ < x₂) (hx23 : x₂ < x₃)
    (hcr : 0 ≤ cross2 (mkPt x₁ y₁) (mkPt x₂ y₂) (mkPt x₃ y₃)) :
    y₂ + s * x₂ ≤ max (y₁ + s * x₁) (y₃ + s * x₃) := by
  have h13 : 0 < x₃ - x₁ := by linarith
  have h12 : 0 < x₂ - x₁ := sub_pos.mpr hx12
  have h23 : 0 < x₃ - x₂ := sub_pos.mpr hx23
  simp only [cross2_eq_det, mkPt_zero, mkPt_one] at hcr
  have hcomb : (x₃ - x₁) * (y₂ + s * x₂) ≤
      (x₃ - x₂) * (y₁ + s * x₁) + (x₂ - x₁) * (y₃ + s * x₃) := by nlinarith
  have hm : (x₃ - x₂) * (y₁ + s * x₁) + (x₂ - x₁) * (y₃ + s * x₃) ≤
      (x₃ - x₁) * max (y₁ + s * x₁) (y₃ + s * x₃) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (y₁ + s * x₁) (y₃ + s * x₃)) h23.le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (y₁ + s * x₁) (y₃ + s * x₃)) h12.le
    linarith
  nlinarith

/-- On a strictly upper-convex chain `(v_0, b_0), ..., (v_{q-1}, b_{q-1})` with strictly increasing
`v`, consecutive slopes strictly decrease, so `2 * (b_{k+1} - b_k) + s * (v_{k+1} - v_k)` has
monotone sign! -/
theorem upperHull_slope_step_left {v b : ℕ → ℝ} {q : ℕ}
    (hv : ∀ j, j + 1 < q → v j < v (j + 1))
    (hconv : ∀ j, j + 2 < q →
      cross2 (mkPt (v j) (b j)) (mkPt (v (j + 1)) (b (j + 1))) (mkPt (v (j + 2)) (b (j + 2))) < 0)
    {s : ℝ} {j : ℕ} (_hj : j < q)
    (hleft : j = 0 ∨ 0 ≤ 2 * (b j - b (j - 1)) + s * (v j - v (j - 1))) :
    ∀ k, k ≤ j → 2 * b k + s * v k ≤ 2 * b j + s * v j := by
  have hstep : ∀ d, d ≤ j → 2 * b (j - d) + s * v (j - d) ≤ 2 * b j + s * v j := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd
      have hj_pos : 1 ≤ j := by omega
      have hnonneg_top : 0 ≤ 2 * (b j - b (j - 1)) + s * (v j - v (j - 1)) :=
        hleft.resolve_left (by omega)
      -- By concavity, slope at `j - (d' + 1)` is `≥` slope at `j - 1`:
      have hsl : ∀ m, m + 1 ≤ j →
          0 ≤ 2 * (b (m + 1) - b m) + s * (v (m + 1) - v m) := by
        intro m hm
        have hback : ∀ t, m + 1 + t = j →
            0 ≤ 2 * (b (m + 1) - b m) + s * (v (m + 1) - v m) := by
          intro t
          induction t generalizing m with
          | zero =>
            intro heq
            have hm1 : m = j - 1 := by omega
            have hm2 : m + 1 = j := by omega
            rw [hm2, hm1]; exact hnonneg_top
          | succ t' iht =>
            intro heq
            have hnext := iht (m + 1) (by omega) (by omega)
            have hcr := hconv m (by omega)
            simp only [cross2_eq_det, mkPt_zero, mkPt_one] at hcr
            have hdx1 : 0 < v (m + 1) - v m := sub_pos.mpr (hv m (by omega))
            have hdx2 : 0 < v (m + 2) - v (m + 1) := sub_pos.mpr (hv (m + 1) (by omega))
            have h1 : 0 ≤ (v (m + 1) - v m) * (2 * (b (m + 2) - b (m + 1)) +
                s * (v (m + 2) - v (m + 1))) := mul_nonneg hdx1.le hnext
            have h2 : (v (m + 2) - v (m + 1)) * (2 * (b (m + 1) - b m) +
                s * (v (m + 1) - v m)) >
                (v (m + 1) - v m) * (2 * (b (m + 2) - b (m + 1)) +
                s * (v (m + 2) - v (m + 1))) := by nlinarith
            have hprod : 0 < (v (m + 2) - v (m + 1)) *
                (2 * (b (m + 1) - b m) + s * (v (m + 1) - v m)) := lt_of_le_of_lt h1 h2
            exact (pos_of_mul_pos_right hprod hdx2.le).le
        exact hback (j - (m + 1)) (by omega)
      have hcur := hsl (j - (d' + 1)) (by omega)
      have hadd : j - (d' + 1) + 1 = j - d' := by omega
      rw [hadd] at hcur
      have hprev := ih (by omega)
      linarith
  intro k hk
  have hk_eq : j - (j - k) = k := by omega
  rw [← hk_eq]
  exact hstep (j - k) (by omega)

/-- Symmetric right-side monotonicity on a strictly upper-convex chain: if
`2 * (b_{j+1} - b_j) + s * (v_{j+1} - v_j) ≤ 0`, then `2 * b_k + s * v_k ≤ 2 * b_j + s * v_j`
for all `j ≤ k < q`. -/
theorem upperHull_slope_step_right {v b : ℕ → ℝ} {q : ℕ}
    (hv : ∀ j, j + 1 < q → v j < v (j + 1))
    (hconv : ∀ j, j + 2 < q →
      cross2 (mkPt (v j) (b j)) (mkPt (v (j + 1)) (b (j + 1))) (mkPt (v (j + 2)) (b (j + 2))) < 0)
    {s : ℝ} {j : ℕ} (_hj : j < q)
    (hright : j + 1 = q ∨ 2 * (b (j + 1) - b j) + s * (v (j + 1) - v j) ≤ 0) :
    ∀ k, j ≤ k → k < q → 2 * b k + s * v k ≤ 2 * b j + s * v j := by
  have hstep : ∀ d, j + d < q → 2 * b (j + d) + s * v (j + d) ≤ 2 * b j + s * v j := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd
      have hnonpos_bot : 2 * (b (j + 1) - b j) + s * (v (j + 1) - v j) ≤ 0 :=
        hright.resolve_left (by omega)
      have hsl : ∀ t, j + t + 1 < q →
          2 * (b (j + t + 1) - b (j + t)) + s * (v (j + t + 1) - v (j + t)) ≤ 0 := by
        intro t
        induction t with
        | zero => intro _; simpa using hnonpos_bot
        | succ t' iht =>
          intro ht
          have hprev := iht (by omega)
          have hcr := hconv (j + t') (by omega)
          simp only [cross2_eq_det, mkPt_zero, mkPt_one] at hcr
          have hdx1 : 0 < v (j + t' + 1) - v (j + t') := sub_pos.mpr (hv (j + t') (by omega))
          have hdx2 : 0 < v (j + t' + 2) - v (j + t' + 1) :=
            sub_pos.mpr (hv (j + t' + 1) (by omega))
          have h1 : (v (j + t' + 2) - v (j + t' + 1)) *
              (2 * (b (j + t' + 1) - b (j + t')) + s * (v (j + t' + 1) - v (j + t'))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hdx2.le hprev
          have h2 : (v (j + t' + 1) - v (j + t')) *
              (2 * (b (j + t' + 2) - b (j + t' + 1)) +
                s * (v (j + t' + 2) - v (j + t' + 1))) <
              (v (j + t' + 2) - v (j + t' + 1)) *
              (2 * (b (j + t' + 1) - b (j + t')) + s * (v (j + t' + 1) - v (j + t'))) := by
            nlinarith
          have hneg : (v (j + t' + 1) - v (j + t')) *
              (2 * (b (j + t' + 2) - b (j + t' + 1)) +
                s * (v (j + t' + 2) - v (j + t' + 1))) < 0 := lt_of_lt_of_le h2 h1
          have hpos_neg : 0 < (v (j + t' + 1) - v (j + t')) *
              (-(2 * (b (j + t' + 2) - b (j + t' + 1)) +
                s * (v (j + t' + 2) - v (j + t' + 1)))) := by linarith
          have hlt0 := pos_of_mul_pos_right hpos_neg hdx1.le
          have heq1 : j + (t' + 1) = j + t' + 1 := by omega
          have heq2 : j + (t' + 1) + 1 = j + t' + 2 := by omega
          rw [heq2, heq1]; linarith
      have hcur := hsl d' (by omega)
      have hprev := ih (by omega)
      have heq : j + (d' + 1) = j + d' + 1 := by omega
      rw [heq]; linarith
  intro k hjk hkq
  have hk_eq : j + (k - j) = k := by omega
  rw [← hk_eq]
  exact hstep (k - j) (by omega)

/-! ## Subroutine 1: Andrew's Monotone-Chain Upper Hull (`Stmt false`) -/

/-- Pop condition for `buildUpperHullStmt`: `2 ≤ regN 12` and
`0 ≤ cross2(hull[q-2], hull[q-1], (regR 10, regR 11))`. -/
@[expose] def hullPopCond : BExpr :=
  .band (.nle (.const 2) (.reg 12))
    (.rle (.const 0)
      (RExpr.cross2Expr
        (.load 8 (.sub (.reg 12) (.const 2))) (.load 9 (.sub (.reg 12) (.const 2)))
        (.load 8 (.sub (.reg 12) (.const 1))) (.load 9 (.sub (.reg 12) (.const 1)))
        (.reg 10) (.reg 11)))

/-- Andrew's monotone-chain upper hull builder on `ord[lo .. mid - 1]` (`lo = regN 10`,
`mid = regN 11`, `isL = arrN 1`, `ord = arrN 2`, `ab = arrR 6`, `uv = arrR 7`), writing
`(v_hull, b_hull)` into `(arrR 8, arrR 9)` with length `regN 12`. -/
@[expose] def buildUpperHullStmt : Stmt false :=
  seqList [
    .setN 12 (.const 0),
    .setN 13 (.reg 10),
    .whileLoop (.nlt (.reg 13) (.reg 11)) (seqList [
      .setN 14 (.load 2 (.reg 13)),
      Stmt.ifThen (.neq (.load 1 (.reg 14)) (.const 0)) (seqList [
        .setR 10 (.load 7 (.reg 14)),
        .setR 11 (.load 6 (.reg 14)),
        .setN 15 (.const 0),
        Stmt.ifThen (.band (.nle (.const 1) (.reg 12))
            (BExpr.req (.reg 10) (.load 8 (.sub (.reg 12) (.const 1)))))
          (.ite (.rle (.reg 11) (.load 9 (.sub (.reg 12) (.const 1))))
            (.setN 15 (.const 1))
            (.setN 12 (.sub (.reg 12) (.const 1)))),
        Stmt.ifThen (.neq (.reg 15) (.const 0)) (seqList [
          .whileLoop hullPopCond (.setN 12 (.sub (.reg 12) (.const 1))),
          .storeR 8 (.reg 12) (.reg 10),
          .storeR 9 (.reg 12) (.reg 11),
          .setN 12 (.add (.reg 12) (.const 1))
        ])
      ]),
      .setN 13 (.add (.reg 13) (.const 1))
    ])
  ]

/-- Exact Hoare rule for the inner pop loop of `buildUpperHullStmt`. -/
private theorem exec_hullPopLoop {σ₀ : RealRAMState}
    (hv_inc : ∀ j, j + 1 < σ₀.regN 12 → σ₀.arrR 8 j < σ₀.arrR 8 (j + 1))
    (hv_top : ∀ j, j < σ₀.regN 12 → σ₀.arrR 8 j < σ₀.regR 10) :
    ∃ σ' t, Exec (b := false) (.whileLoop hullPopCond (.setN 12 (.sub (.reg 12) (.const 1))))
        σ₀ σ' t ∧
      σ'.regN 12 ≤ σ₀.regN 12 ∧
      (∀ j, j < σ₀.regN 12 → ∀ s : ℝ,
        (∃ k, k < σ'.regN 12 ∧ σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.arrR 9 k + s * σ₀.arrR 8 k) ∨
        σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.regR 11 + s * σ₀.regR 10) ∧
      (2 ≤ σ'.regN 12 →
        cross2 (mkPt (σ₀.arrR 8 (σ'.regN 12 - 2)) (σ₀.arrR 9 (σ'.regN 12 - 2)))
          (mkPt (σ₀.arrR 8 (σ'.regN 12 - 1)) (σ₀.arrR 9 (σ'.regN 12 - 1)))
          (mkPt (σ₀.regR 10) (σ₀.regR 11)) < 0) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 12 → σ'.regN r = σ₀.regN r) ∧
      t ≤ 45 * (σ₀.regN 12 - σ'.regN 12) + 40 := by
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN 12 ≤ σ₀.regN 12 ∧
    (∀ j, j < σ₀.regN 12 → ∀ s : ℝ,
      (∃ k, k < σ.regN 12 ∧ σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.arrR 9 k + s * σ₀.arrR 8 k) ∨
      σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.regR 11 + s * σ₀.regR 10) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧
    σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 12 → σ.regN r = σ₀.regN r)
  let Phi : RealRAMState → ℕ := fun σ ↦ 45 * σ.regN 12
  have hstep : ∀ σ, Inv σ → evalB hullPopCond σ = true →
      ∃ σ' t, Exec (b := false) (.setN 12 (.sub (.reg 12) (.const 1))) σ σ' t ∧
        Inv σ' ∧ σ'.regN 12 < σ.regN 12 ∧
        (1 + costB hullPopCond) + t + Phi σ' ≤ Phi σ := by
    intro σ ⟨hq_le, hdom, hRR, hAR, hAN, hHR, hHN, hRN⟩ hcond
    simp only [hullPopCond, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2,
      Bool.and_eq_true, hRR, hAR] at hcond
    obtain ⟨hq2_b, hcr_b⟩ := hcond
    have hq2 : 2 ≤ σ.regN 12 := of_decide_eq_true hq2_b
    have hcr : 0 ≤ cross2 (mkPt (σ₀.arrR 8 (σ.regN 12 - 2)) (σ₀.arrR 9 (σ.regN 12 - 2)))
        (mkPt (σ₀.arrR 8 (σ.regN 12 - 1)) (σ₀.arrR 9 (σ.regN 12 - 1)))
        (mkPt (σ₀.regR 10) (σ₀.regR 11)) := of_decide_eq_true hcr_b
    let σ' := σ.writeRegN 12 (σ.regN 12 - 1)
    have hex : Exec (b := false) (.setN 12 (.sub (.reg 12) (.const 1))) σ σ' 4 := .setN _ _ _
    have hq_lt : σ'.regN 12 < σ.regN 12 := by simp [σ']; omega
    have hdom' : ∀ j, j < σ₀.regN 12 → ∀ s : ℝ,
        (∃ k, k < σ'.regN 12 ∧ σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.arrR 9 k + s * σ₀.arrR 8 k) ∨
        σ₀.arrR 9 j + s * σ₀.arrR 8 j ≤ σ₀.regR 11 + s * σ₀.regR 10 := by
      intro j hj s
      rcases hdom j hj s with ⟨k, hk, hle⟩ | htop
      · by_cases hk_lt : k < σ.regN 12 - 1
        · exact Or.inl ⟨k, by simpa [σ'] using hk_lt, hle⟩
        · have hk_eq : k = σ.regN 12 - 1 := by omega
          subst hk_eq
          have h12 : σ₀.arrR 8 (σ.regN 12 - 2) < σ₀.arrR 8 (σ.regN 12 - 1) := by
            have := hv_inc (σ.regN 12 - 2) (by omega)
            have e : σ.regN 12 - 2 + 1 = σ.regN 12 - 1 := by omega
            rwa [e] at this
          have h23 : σ₀.arrR 8 (σ.regN 12 - 1) < σ₀.regR 10 := hv_top (σ.regN 12 - 1) (by omega)
          have hpop := upperHull_pop_domination (s := s) h12 h23 hcr
          rcases le_max_iff.mp (hle.trans hpop) with hA | hC
          · exact Or.inl ⟨σ.regN 12 - 2, by simp [σ']; omega, hA⟩
          · exact Or.inr hC
      · exact Or.inr htop
    have hcost_c : 1 + costB hullPopCond ≤ 40 := by decide
    refine ⟨σ', 4, hex, ⟨by simp [σ']; omega, hdom', hRR, hAR, hAN, hHR, hHN,
      fun r hr ↦ by simp [σ', hr, hRN r hr]⟩, hq_lt, ?_⟩
    dsimp only [Phi]; simp only [σ', RealRAMState.writeRegN_regN_self]; omega
  obtain ⟨σ', t, he, ⟨hq_le, hdom, hRR, hAR, hAN, hHR, hHN, hRN⟩, hguard, ht⟩ :=
    exec_while_potential Inv (fun σ ↦ σ.regN 12) Phi hstep σ₀
      ⟨le_refl _, fun j hj _ ↦ Or.inl ⟨j, hj, le_refl _⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
  have hneg : 2 ≤ σ'.regN 12 →
      cross2 (mkPt (σ₀.arrR 8 (σ'.regN 12 - 2)) (σ₀.arrR 9 (σ'.regN 12 - 2)))
        (mkPt (σ₀.arrR 8 (σ'.regN 12 - 1)) (σ₀.arrR 9 (σ'.regN 12 - 1)))
        (mkPt (σ₀.regR 10) (σ₀.regR 11)) < 0 := by
    intro h2
    simp only [hullPopCond, evalB_band, evalB_nle, evalB_rle, evalN, evalR, evalR_cross2,
      Bool.and_eq_false_iff,
      hRR, hAR] at hguard
    rcases hguard with hnot2 | hlt
    · exact (of_decide_eq_false hnot2 h2).elim
    · exact not_le.mp (of_decide_eq_false hlt)
  have hcost_c : 1 + costB hullPopCond ≤ 40 := by decide
  refine ⟨σ', t, he, hq_le, hdom, hneg, hRR, hAR, hAN, hHR, hHN, hRN, ?_⟩
  dsimp only [Phi] at ht; omega

/-- Exact Hoare rule for `buildUpperHullStmt`: computes the upper hull `H_B` of all `R`-chords in
`ord[lo .. mid - 1]` in deterministic `O(mid - lo)` time (`≤ 260 * (mid - lo) + 50`). -/
theorem exec_buildUpperHullStmt {lo mid : ℕ} {σ₀ : RealRAMState}
    (hlo : σ₀.regN 10 = lo) (hmid : σ₀.regN 11 = mid) (hle : lo ≤ mid)
    (hsorted : ∀ p₁ p₂, lo ≤ p₁ → p₁ ≤ p₂ → p₂ < mid →
      σ₀.arrR 7 (σ₀.arrN 2 p₁) ≤ σ₀.arrR 7 (σ₀.arrN 2 p₂)) :
    ∃ σ' t, Exec buildUpperHullStmt σ₀ σ' t ∧
      UpperHullInv lo mid σ' ∧
      (∀ r : Fin 32, r.val < 10 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r.val < 12 → σ'.regN r = σ₀.regN r) ∧
      (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) (mid - lo) ∧
      σ'.highR 9 ≤ max (σ₀.highR 9) (mid - lo) ∧
      t ≤ 260 * (mid - lo) + 50 := by
  let i1 := σ₀.writeRegN 12 0
  let i2 := i1.writeRegN 13 lo
  have hei1 : Exec (b := false) (.setN 12 (.const 0)) σ₀ i1 2 := .setN _ _ _
  have hei2 : Exec (b := false) (.setN 13 (.reg 10)) i1 i2 2 := by
    have hv : evalN (.reg 10) i1 = lo := by simp [evalN, i1, hlo]
    dsimp only [i2]; rw [← hv]; exact .setN _ _ _
  let body : Stmt false := seqList [
    .setN 14 (.load 2 (.reg 13)),
    Stmt.ifThen (.neq (.load 1 (.reg 14)) (.const 0)) (seqList [
      .setR 10 (.load 7 (.reg 14)),
      .setR 11 (.load 6 (.reg 14)),
      .setN 15 (.const 0),
      Stmt.ifThen (.band (.nle (.const 1) (.reg 12))
          (BExpr.req (.reg 10) (.load 8 (.sub (.reg 12) (.const 1)))))
        (.ite (.rle (.reg 11) (.load 9 (.sub (.reg 12) (.const 1))))
          (.setN 15 (.const 1))
          (.setN 12 (.sub (.reg 12) (.const 1)))),
      Stmt.ifThen (.neq (.reg 15) (.const 0)) (seqList [
        .whileLoop hullPopCond (.setN 12 (.sub (.reg 12) (.const 1))),
        .storeR 8 (.reg 12) (.reg 10),
        .storeR 9 (.reg 12) (.reg 11),
        .setN 12 (.add (.reg 12) (.const 1))
      ])
    ]),
    .setN 13 (.add (.reg 13) (.const 1))
  ]
  let Inv : RealRAMState → Prop := fun σ ↦
    lo ≤ σ.regN 13 ∧ σ.regN 13 ≤ mid ∧
    UpperHullInv lo (σ.regN 13) σ ∧
    (∀ r : Fin 32, r.val < 10 → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r.val < 12 → σ.regN r = σ₀.regN r) ∧
    (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    σ.highR 8 ≤ max (σ₀.highR 8) (σ.regN 13 - lo) ∧
    σ.highR 9 ≤ max (σ₀.highR 9) (σ.regN 13 - lo)
  let variant : RealRAMState → ℕ := fun σ ↦ mid - σ.regN 13
  let Phi : RealRAMState → ℕ := fun σ ↦ 260 * (mid - σ.regN 13) + 50 * σ.regN 12
  have hInv_init : Inv i2 := by
    refine ⟨le_refl _, hle, ⟨by simp [i2, i1], fun j hj ↦ by simp [i2, i1] at hj,
      fun j hj ↦ by simp [i2, i1] at hj, fun j hj ↦ by simp [i2, i1] at hj,
      fun r hr1 hr2 ↦ by simp [i2, i1] at hr2; omega⟩,
      fun _ _ ↦ rfl, fun r hr ↦ by
        have h12 : r ≠ 12 := fun h ↦ by subst h; omega
        have h13 : r ≠ 13 := fun h ↦ by subst h; omega
        simp [i2, i1, h12, h13],
      fun _ _ _ ↦ ⟨rfl, rfl⟩, rfl, rfl, le_max_left _ _, le_max_left _ _⟩
  have hstep : ∀ σ, Inv σ → evalB (.nlt (.reg 13) (.reg 11)) σ = true →
      ∃ σ' t, Exec body σ σ' t ∧ Inv σ' ∧ variant σ' < variant σ ∧
        (1 + costB (.nlt (.reg 13) (.reg 11))) + t + Phi σ' ≤ Phi σ := by
    intro σ ⟨hp_lo, hp_le, hUH, hRR, hRN, hAR, hAN, hHN, hH8, hH9⟩ hcond
    have hN10 : σ.regN 10 = lo := (hRN 10 (by decide)).trans hlo
    have hN11 : σ.regN 11 = mid := (hRN 11 (by decide)).trans hmid
    have hp_lt : σ.regN 13 < mid := by simpa [evalN, hN11] using hcond
    set p := σ.regN 13
    set idx := σ.arrN 2 p
    have hA6 : σ.arrR 6 = σ₀.arrR 6 := (hAR 6 (by decide) (by decide)).1
    have hA7 : σ.arrR 7 = σ₀.arrR 7 := (hAR 7 (by decide) (by decide)).1
    let b1 := σ.writeRegN 14 idx
    have eb1 : Exec (b := false) (.setN 14 (.load 2 (.reg 13))) σ b1 3 := .setN _ _ _
    by_cases hisL : σ.arrN 1 idx = 0
    · -- `R`-chord: process `(v, b)`!
      set v := σ.arrR 7 idx
      set b := σ.arrR 6 idx
      have hc_isR : evalB (.neq (.load 1 (.reg 14)) (.const 0)) b1 = true := by
        simp [evalN, b1, hisL]
      let b2 := b1.writeRegR 10 v
      let b3 := b2.writeRegR 11 b
      let b4 := b3.writeRegN 15 0
      have eb2 : Exec (b := false) (.setR 10 (.load 7 (.reg 14))) b1 b2 3 := by
        have hv : evalR (.load 7 (.reg 14)) b1 = v := by simp [evalR, evalN, b1, v]
        dsimp only [b2]; rw [← hv]; exact .setR _ _ _
      have eb3 : Exec (b := false) (.setR 11 (.load 6 (.reg 14))) b2 b3 3 := by
        have hv : evalR (.load 6 (.reg 14)) b2 = b := by simp [evalR, evalN, b2, b1, b]
        dsimp only [b3]; rw [← hv]; exact .setR _ _ _
      have eb4 : Exec (b := false) (.setN 15 (.const 0)) b3 b4 2 := .setN _ _ _
      -- Every existing hull entry `j < q` has `v_hull[j] ≤ v` (since `ord[lo..mid-1]` is sorted!):
      have hv_le_all : ∀ j, j < σ.regN 12 → σ.arrR 8 j ≤ v := by
        intro j hj
        obtain ⟨r, hr1, hr2, _, h8, _⟩ := hUH.2.1 j hj
        rw [h8, hA7, hAN]
        have h := hsorted r p hr1 (by omega) hp_lt
        simpa [v, idx, hA7, hAN] using h
      -- Case split on whether `1 ≤ q ∧ v = v_hull[q - 1]`:
      -- Let's unify the `(skip = 1)` and `(skip = 0)` branches cleanly!
      obtain ⟨b5, tb5, eb5, hskip_cases, htb5⟩ :
          ∃ b5 tb5,
            Exec (Stmt.ifThen (.band (.nle (.const 1) (.reg 12))
                (BExpr.req (.reg 10) (.load 8 (.sub (.reg 12) (.const 1)))))
              (.ite (.rle (.reg 11) (.load 9 (.sub (.reg 12) (.const 1))))
                (.setN 15 (.const 1))
                (.setN 12 (.sub (.reg 12) (.const 1))))) b4 b5 tb5 ∧
            ((b5.regN 15 = 1 ∧ b5.regN 12 = σ.regN 12 ∧ 1 ≤ σ.regN 12 ∧
              v = σ.arrR 8 (σ.regN 12 - 1) ∧ b ≤ σ.arrR 9 (σ.regN 12 - 1) ∧
              b5.regR = b4.regR ∧ b5.arrR = σ.arrR ∧ b5.arrN = σ.arrN ∧
              b5.highR = σ.highR ∧ b5.highN = σ.highN ∧
              (∀ r : Fin 32, r ≠ 15 → b5.regN r = b4.regN r)) ∨
             (b5.regN 15 = 0 ∧ b5.regN 12 ≤ σ.regN 12 ∧
              (∀ j, j < b5.regN 12 → σ.arrR 8 j < v) ∧
              (∀ j, j < σ.regN 12 → ∀ s : ℝ,
                (∃ k, k < b5.regN 12 ∧ σ.arrR 9 j + s * σ.arrR 8 j ≤
                  σ.arrR 9 k + s * σ.arrR 8 k) ∨
                σ.arrR 9 j + s * σ.arrR 8 j ≤ b + s * v) ∧
              b5.regR = b4.regR ∧ b5.arrR = σ.arrR ∧ b5.arrN = σ.arrN ∧
              b5.highR = σ.highR ∧ b5.highN = σ.highN ∧
              (∀ r : Fin 32, r ≠ 12 → b5.regN r = b4.regN r))) ∧
            tb5 ≤ 40 := by
        by_cases hsame : 1 ≤ σ.regN 12 ∧ v = σ.arrR 8 (σ.regN 12 - 1)
        · have hc1 : evalB (.band (.nle (.const 1) (.reg 12))
              (BExpr.req (.reg 10) (.load 8 (.sub (.reg 12) (.const 1))))) b4 = true := by
            simp [evalB_req, evalN, evalR, b4, b3, b2, b1, hsame.1, hsame.2]
          by_cases hble : b ≤ σ.arrR 9 (σ.regN 12 - 1)
          · have hc2 : evalB (.rle (.reg 11) (.load 9 (.sub (.reg 12) (.const 1)))) b4 = true := by
              simp [evalN, evalR, b4, b3, b2, b1, hble]
            refine ⟨b4.writeRegN 15 1, _, .iteTrue hc1 (.iteTrue hc2 (.setN 15 (.const 1) b4)),
              Or.inl ⟨by simp, by simp [b4, b3, b2, b1], hsame.1, hsame.2, hble,
                rfl, rfl, rfl, rfl, rfl, fun r hr ↦ by simp [hr]⟩, by decide⟩
          · push Not at hble
            have hc2 : evalB (.rle (.reg 11) (.load 9 (.sub (.reg 12) (.const 1)))) b4 = false := by
              simp [evalN, evalR, b4, b3, b2, b1, not_le.mpr hble]
            let b5 := b4.writeRegN 12 (σ.regN 12 - 1)
            have heb : Exec (b := false) (.setN 12 (.sub (.reg 12) (.const 1))) b4 b5 4 := by
              have hv : evalN (.sub (.reg 12) (.const 1)) b4 = σ.regN 12 - 1 := by
                simp [evalN, b4, b3, b2, b1]
              dsimp only [b5]; rw [← hv]; exact .setN _ _ _
            refine ⟨b5, _, .iteTrue hc1 (.iteFalse hc2 heb), Or.inr ⟨by simp [b5, b4],
              by simp [b5], ?_, ?_, rfl, rfl, rfl, rfl, rfl,
              fun r hr ↦ by simp [b5, hr]⟩, by decide⟩
            · intro j hj
              have hj' : j < σ.regN 12 - 1 := by simpa [b5] using hj
              have hlt : σ.arrR 8 j < σ.arrR 8 (σ.regN 12 - 1) := by
                have hmon : ∀ d, j + d < σ.regN 12 → d ≥ 1 → σ.arrR 8 j < σ.arrR 8 (j + d) := by
                  intro d; induction d with
                  | zero => intro _ h; omega
                  | succ d' ih =>
                    intro hd _
                    by_cases hd0 : d' = 0
                    · subst hd0; exact hUH.2.2.1 j hd
                    · exact (ih (by omega) (by omega)).trans (hUH.2.2.1 (j + d') hd)
                have h := hmon (σ.regN 12 - 1 - j) (by omega) (by omega)
                have e : j + (σ.regN 12 - 1 - j) = σ.regN 12 - 1 := by omega
                rwa [e] at h
              linarith [hsame.2]
            · intro j hj s
              by_cases hjlt : j < σ.regN 12 - 1
              · exact Or.inl ⟨j, by simpa [b5] using hjlt, le_refl _⟩
              · have hjeq : j = σ.regN 12 - 1 := by omega
                subst hjeq
                exact Or.inr (by rw [← hsame.2]; linarith)
        · have hc1 : evalB (.band (.nle (.const 1) (.reg 12))
              (BExpr.req (.reg 10) (.load 8 (.sub (.reg 12) (.const 1))))) b4 = false := by
            simp only [evalB_band, evalB_nle, evalB_req, evalN, evalR, b4, b3, b2, b1,
              RealRAMState.writeRegN_regN_ne _ (by decide : (12 : Fin 32) ≠ 15),
              RealRAMState.writeRegN_regN_ne _ (by decide : (12 : Fin 32) ≠ 14),
              RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regN,
              RealRAMState.writeRegR_regR_ne _ (by decide : (10 : Fin 32) ≠ 11),
              RealRAMState.writeRegR_regR_self, RealRAMState.writeRegN_arrR,
              RealRAMState.writeRegR_arrR, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases h1 : 1 ≤ σ.regN 12
            · right; exact fun heq ↦ hsame ⟨h1, heq⟩
            · left; exact h1
          refine ⟨b4, _, .iteFalse hc1 (.skip b4), Or.inr ⟨by simp [b4], by simp [b4, b3, b2, b1],
            ?_, fun j hj _ ↦ Or.inl ⟨j, by simpa [b4, b3, b2, b1] using hj, le_refl _⟩,
            rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩, by decide⟩
          intro j hj
          have hj' : j < σ.regN 12 := by simpa [b4, b3, b2, b1] using hj
          refine lt_of_le_of_ne (hv_le_all j hj') (fun heq ↦ hsame ⟨by omega, ?_⟩)
          have hlast_le : σ.arrR 8 j ≤ σ.arrR 8 (σ.regN 12 - 1) := by
            by_cases hjeq : j = σ.regN 12 - 1
            · rw [hjeq]
            · have hmon : ∀ d, j + d < σ.regN 12 → d ≥ 1 → σ.arrR 8 j < σ.arrR 8 (j + d) := by
                intro d; induction d with
                | zero => intro _ h; omega
                | succ d' ih =>
                  intro hd _
                  by_cases hd0 : d' = 0
                  · subst hd0; exact hUH.2.2.1 j hd
                  · exact (ih (by omega) (by omega)).trans (hUH.2.2.1 (j + d') hd)
              have h := hmon (σ.regN 12 - 1 - j) (by omega) (by omega)
              have e : j + (σ.regN 12 - 1 - j) = σ.regN 12 - 1 := by omega
              rw [e] at h; exact h.le
          have htop_le := hv_le_all (σ.regN 12 - 1) (by omega)
          linarith
      rcases hskip_cases with ⟨hsk1, hq_eq, hq1, hv_eq, hb_le, hRR5, hAR5, hAN5, hHR5, hHN5, hRN5⟩ |
        ⟨hsk0, hq5_le, hv5_lt, hdom5, hRR5, hAR5, hAN5, hHR5, hHN5, hRN5⟩
      · -- Skipped push (`b ≤ b_hull[q-1]` with same `v`):
        have hc_sk : evalB (.neq (.reg 15) (.const 0)) b5 = false := by
          simp [evalN, hsk1]
        let b6 := b5.writeRegN 13 (p + 1)
        have eb6 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b5 b6 4 := by
          have hv : evalN (.add (.reg 13) (.const 1)) b5 = p + 1 := by
            simp [evalN, hRN5 13 (by decide), b4, b3, b2, b1, p]
          dsimp only [b6]; rw [← hv]; exact .setN _ _ _
        have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
        have hq_b6 : b6.regN 12 = σ.regN 12 := by simp [b6, hq_eq]
        have hp_b6 : b6.regN 13 = p + 1 := by simp [b6]
        refine ⟨b6, _, .seq eb1 (.seq (.iteTrue hc_isR
            (.seq eb2 (.seq eb3 (.seq eb4 (.seq eb5 (.iteFalse hc_sk (.skip b5))))))) eb6),
          ⟨by omega, by omega, ?_, ?_, ?_, ?_, by rw [← hAN]; exact hAN5,
            by rw [← hHN]; exact hHN5,
            by simpa [b6, hHR5] using hH8.trans (max_le_max_left _ (by omega)),
            by simpa [b6, hHR5] using hH9.trans (max_le_max_left _ (by omega))⟩,
          by dsimp only [variant]; omega, ?_⟩
        · refine ⟨by rw [hq_b6, hp_b6]; have := hUH.1; omega,
            fun j hj ↦ by
              rw [hq_b6] at hj
              obtain ⟨r, hr1, hr2, hrR, h8, h9⟩ := hUH.2.1 j hj
              exact ⟨r, hr1, by rw [hp_b6]; omega, by simpa [b6, hAN5] using hrR,
                by simpa [b6, hAR5, hAN5] using h8, by simpa [b6, hAR5, hAN5] using h9⟩,
            fun j hj ↦ by
              rw [hq_b6] at hj; dsimp only [b6]; rw [RealRAMState.writeRegN_arrR, hAR5]
              exact hUH.2.2.1 j hj,
            fun j hj ↦ by
              rw [hq_b6] at hj; dsimp only [b6]; rw [RealRAMState.writeRegN_arrR, hAR5]
              exact hUH.2.2.2.1 j hj,
            fun r hr1 hr2 hrR s ↦ by
              rw [hp_b6] at hr2
              by_cases hrp : r < p
              · obtain ⟨j, hj, hle⟩ := hUH.2.2.2.2 r hr1 hrp (by simpa [b6, hAN5] using hrR) s
                exact ⟨j, by rwa [hq_b6], by simpa [b6, hAR5, hAN5] using hle⟩
              · have hreq : r = p := by omega
                subst hreq
                refine ⟨σ.regN 12 - 1, by rw [hq_b6]; omega, ?_⟩
                simp only [b6, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_arrN, hAR5, hAN5]
                change b + s * v ≤ σ.arrR 9 (σ.regN 12 - 1) + s * σ.arrR 8 (σ.regN 12 - 1)
                rw [hv_eq]; linarith⟩
        · intro r hr
          have h10 : r ≠ 10 := fun h ↦ by subst h; omega
          have h11 : r ≠ 11 := fun h ↦ by subst h; omega
          simp [b6, hRR5, b4, b3, b2, b1, h10, h11, hRR r hr]
        · intro r hr
          have h13 : r ≠ 13 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          have h15 : r ≠ 15 := fun h ↦ by subst h; omega
          simp [b6, h13, hRN5 r h15, b4, b3, b2, b1, h14, h15, hRN r hr]
        · intro id h8 h9; simp [b6, hAR5, hHR5, hAR id h8 h9]
        · have hc1 : costB (.neq (.load 1 (.reg 14)) (.const 0)) = 4 := rfl
          have hc2 : costB (.neq (.reg 15) (.const 0)) = 3 := rfl
          dsimp only [Phi]; rw [hq_b6, hp_b6]; omega
      · -- Push `(v, b)` after popping via `exec_hullPopLoop`:
        have hc_sk : evalB (.neq (.reg 15) (.const 0)) b5 = true := by
          simp [evalN, hsk0]
        have h10_b5 : b5.regR 10 = v := by simp [hRR5, b4, b3, b2, b1]
        have h11_b5 : b5.regR 11 = b := by simp [hRR5, b4, b3, b2, b1]
        obtain ⟨b6, tb6, eb6, hq6_le, hdom6, hneg6, hRR6, hAR6, hAN6, hHR6, hHN6, hRN6, htb6⟩ :=
          exec_hullPopLoop (σ₀ := b5)
            (fun j hj ↦ by rw [hAR5]; exact hUH.2.2.1 j (by omega))
            (fun j hj ↦ by rw [hAR5, h10_b5]; exact hv5_lt j hj)
        set q6 := b6.regN 12
        let b7 := b6.writeArrR 8 q6 v
        let b8 := b7.writeArrR 9 q6 b
        let b9 := b8.writeRegN 12 (q6 + 1)
        let b10 := b9.writeRegN 13 (p + 1)
        have eb7 : Exec (b := false) (.storeR 8 (.reg 12) (.reg 10)) b6 b7 3 := by
          have hv : evalR (.reg 10) b6 = v := by simp [evalR, hRR6, h10_b5]
          dsimp only [b7]; rw [← hv]; exact .storeR _ _ _ _
        have eb8 : Exec (b := false) (.storeR 9 (.reg 12) (.reg 11)) b7 b8 3 := by
          have hv : evalR (.reg 11) b7 = b := by simp [evalR, b7, hRR6, h11_b5]
          dsimp only [b8]; rw [← hv]; exact .storeR _ _ _ _
        have eb9 : Exec (b := false) (.setN 12 (.add (.reg 12) (.const 1))) b8 b9 4 := by
          have hv : evalN (.add (.reg 12) (.const 1)) b8 = q6 + 1 := by
            simp [evalN, b8, b7, q6]
          dsimp only [b9]; rw [← hv]; exact .setN _ _ _
        have eb10 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b9 b10 4 := by
          have hv : evalN (.add (.reg 13) (.const 1)) b9 = p + 1 := by
            simp [evalN, b9, b8, b7, hRN6 13 (by decide), hRN5 13 (by decide), b4, b3, b2, b1, p]
          dsimp only [b10]; rw [← hv]; exact .setN _ _ _
        have hq6_le_σ : q6 ≤ σ.regN 12 := hq6_le.trans hq5_le
        have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
        have hq_b10 : b10.regN 12 = q6 + 1 := by simp [b10, b9]
        have hp_b10 : b10.regN 13 = p + 1 := by simp [b10]
        have h8_get : ∀ j, j < q6 + 1 →
            b10.arrR 8 j = if j = q6 then v else σ.arrR 8 j := by
          intro j _
          by_cases hjeq : j = q6
          · subst hjeq; simp [b10, b9, b8, b7]
          · simp [b10, b9, b8, b7, hjeq, hAR6, hAR5]
        have h9_get : ∀ j, j < q6 + 1 →
            b10.arrR 9 j = if j = q6 then b else σ.arrR 9 j := by
          intro j _
          by_cases hjeq : j = q6
          · subst hjeq; simp [b10, b9, b8, b7]
          · simp [b10, b9, b8, b7, hjeq, hAR6, hAR5]
        refine ⟨b10, _, .seq eb1 (.seq (.iteTrue hc_isR
            (.seq eb2 (.seq eb3 (.seq eb4 (.seq eb5 (.iteTrue hc_sk
              (.seq eb6 (.seq eb7 (.seq eb8 eb9))))))))) eb10),
          ⟨by omega, by omega, ?_, ?_, ?_, ?_, by rw [← hAN, ← hAN5]; exact hAN6,
            by rw [← hHN, ← hHN5]; exact hHN6, ?_, ?_⟩,
          by dsimp only [variant]; omega, ?_⟩
        · -- `UpperHullInv lo (p + 1) b10`:
          refine ⟨by rw [hq_b10, hp_b10]; have := hUH.1; omega, ?_, ?_, ?_, ?_⟩
          · intro j hj
            rw [hq_b10] at hj
            by_cases hjeq : j = q6
            · subst hjeq
              refine ⟨p, hp_lo, by rw [hp_b10]; omega, by simpa [b10, b9, b8, b7, hAN6,
                hAN5] using hisL,
                by simp [h8_get q6 (Nat.lt_succ_self _), b10, b9, b8, b7, hAR6, hAR5, hAN6, hAN5, v,
                  idx],
                by simp [h9_get q6 (Nat.lt_succ_self _), b10, b9, b8, b7, hAR6, hAR5, hAN6, hAN5, b,
                  idx]⟩
            · have hj_lt : j < σ.regN 12 := by omega
              obtain ⟨r, hr1, hr2, hrR, h8, h9⟩ := hUH.2.1 j hj_lt
              exact ⟨r, hr1, by rw [hp_b10]; omega,
                by simpa [b10, b9, b8, b7, hAN6, hAN5] using hrR,
                by rw [h8_get j hj]; simp [hjeq, b10, b9, b8, b7, hAR6, hAR5, hAN6, hAN5, h8],
                by rw [h9_get j hj]; simp [hjeq, b10, b9, b8, b7, hAR6, hAR5, hAN6, hAN5, h9]⟩
          · intro j hj
            rw [hq_b10] at hj
            rw [h8_get j (by omega), h8_get (j + 1) hj]
            have hj_ne : j ≠ q6 := by omega
            simp only [hj_ne, ↓reduceIte]
            split_ifs with h1
            · exact hv5_lt j (by omega)
            · exact hUH.2.2.1 j (by omega)
          · intro j hj
            rw [hq_b10] at hj
            rw [h8_get j (by omega), h9_get j (by omega),
                h8_get (j + 1) (by omega), h9_get (j + 1) (by omega),
                h8_get (j + 2) hj, h9_get (j + 2) hj]
            have hne0 : j ≠ q6 := by omega
            have hne1 : j + 1 ≠ q6 := by omega
            simp only [hne0, hne1, ↓reduceIte]
            split_ifs with h2
            · have h2le : 2 ≤ b6.regN 12 := by dsimp only [q6] at h2; omega
              have hneg := hneg6 h2le
              have e0 : b6.regN 12 - 2 = j := by dsimp only [q6] at h2; omega
              have e1 : b6.regN 12 - 1 = j + 1 := by dsimp only [q6] at h2; omega
              rw [e0, e1, hAR5, h10_b5, h11_b5] at hneg
              exact hneg
            · exact hUH.2.2.2.1 j (by omega)
          · have h6_b10 : b10.arrR 6 = σ.arrR 6 := by simp [b10, b9, b8, b7, hAR6, hAR5]
            have h7_b10 : b10.arrR 7 = σ.arrR 7 := by simp [b10, b9, b8, b7, hAR6, hAR5]
            have hN_b10 : b10.arrN = σ.arrN := by simp [b10, b9, b8, b7, hAN6, hAN5]
            intro r hr1 hr2 hrR s
            rw [hp_b10] at hr2
            by_cases hrp : r < p
            · obtain ⟨j, hj, hle1⟩ := hUH.2.2.2.2 r hr1 hrp (by rwa [hN_b10] at hrR) s
              rcases hdom5 j hj s with ⟨k5, hk5, hle2⟩ | htop5
              · rcases hdom6 k5 hk5 s with ⟨k6, hk6, hle3⟩ | htop6
                · refine ⟨k6, by rw [hq_b10]; omega, ?_⟩
                  have hne6 : k6 ≠ q6 := by omega
                  rw [h8_get k6 (by omega), h9_get k6 (by omega), h6_b10, h7_b10, hN_b10]
                  simp only [hne6, ↓reduceIte]; rw [hAR5] at hle3; linarith
                · refine ⟨q6, by rw [hq_b10]; omega, ?_⟩
                  rw [h8_get q6 (Nat.lt_succ_self _), h9_get q6 (Nat.lt_succ_self _),
                    h6_b10, h7_b10, hN_b10]
                  simp only [↓reduceIte]; rw [hAR5, h10_b5, h11_b5] at htop6; linarith
              · refine ⟨q6, by rw [hq_b10]; omega, ?_⟩
                rw [h8_get q6 (Nat.lt_succ_self _), h9_get q6 (Nat.lt_succ_self _),
                  h6_b10, h7_b10, hN_b10]
                simp only [↓reduceIte]; linarith
            · have hreq : r = p := by omega
              subst hreq
              refine ⟨q6, by rw [hq_b10]; omega, ?_⟩
              rw [h8_get q6 (Nat.lt_succ_self _), h9_get q6 (Nat.lt_succ_self _),
                h6_b10, h7_b10, hN_b10]
              simp only [↓reduceIte]; exact le_refl _
        · intro r hr
          have h10 : r ≠ 10 := fun h ↦ by subst h; omega
          have h11 : r ≠ 11 := fun h ↦ by subst h; omega
          simp [b10, b9, b8, b7, hRR6, hRR5, b4, b3, b2, b1, h10, h11, hRR r hr]
        · intro r hr
          have h12 : r ≠ 12 := fun h ↦ by subst h; omega
          have h13 : r ≠ 13 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          have h15 : r ≠ 15 := fun h ↦ by subst h; omega
          simp [b10, b9, b8, b7, h12, h13, hRN6 r h12, hRN5 r h12, b4, b3, b2, b1, h14, h15,
            hRN r hr]
        · intro id h8 h9; simp [b10, b9, b8, b7, h8, h9, hAR6, hAR5, hHR6, hHR5, hAR id h8 h9]
        · simp only [b10, b9, b8, b7, RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (8 : Fin 16) ≠ 9),
            RealRAMState.writeArrR_highR_self, hHR6, hHR5, hp_b10]
          have := hUH.1
          exact max_le (hH8.trans (max_le_max_left _ (by omega))) (le_max_of_le_right (by omega))
        · simp only [b10, b9, b8, b7, RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_self,
            RealRAMState.writeArrR_highR_ne _ (by decide : (9 : Fin 16) ≠ 8), hHR6, hHR5, hp_b10]
          have := hUH.1
          exact max_le (hH9.trans (max_le_max_left _ (by omega))) (le_max_of_le_right (by omega))
        · have hc1 : costB (.neq (.load 1 (.reg 14)) (.const 0)) = 4 := rfl
          have hc2 : costB (.neq (.reg 15) (.const 0)) = 3 := rfl
          dsimp only [Phi]; rw [hq_b10, hp_b10]; omega
    · -- `L`-chord: skip!
      have hc_notR : evalB (.neq (.load 1 (.reg 14)) (.const 0)) b1 = false := by
        simp [evalN, b1, hisL]
      let b2 := b1.writeRegN 13 (p + 1)
      have eb2 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b1 b2 4 := by
        have hv : evalN (.add (.reg 13) (.const 1)) b1 = p + 1 := by simp [evalN, b1, p]
        dsimp only [b2]; rw [← hv]; exact .setN _ _ _
      have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
      refine ⟨b2, _, .seq eb1 (.seq (.iteFalse hc_notR (.skip b1)) eb2),
        ⟨by simp [b2]; omega, by simp [b2]; omega, ?_,
          fun r hr ↦ by simp [b2, b1, hRR r hr],
          fun r hr ↦ by
            have h13 : r ≠ 13 := fun h ↦ by subst h; omega
            have h14 : r ≠ 14 := fun h ↦ by subst h; omega
            simp [b2, b1, h13, h14, hRN r hr],
          fun id h8 h9 ↦ by simpa [b2, b1] using hAR id h8 h9, hAN, hHN,
          by simpa [b2, b1] using hH8.trans (max_le_max_left _ (by omega)),
          by simpa [b2, b1] using hH9.trans (max_le_max_left _ (by omega))⟩,
        by dsimp only [variant]; simp [b2]; omega, ?_⟩
      · refine ⟨by simp [b2, b1]; have := hUH.1; omega,
          fun j hj ↦ by
            simp only [b2, b1, RealRAMState.writeRegN_regN_ne _ (by decide : (12 : Fin 32) ≠ 13),
              RealRAMState.writeRegN_regN_ne _ (by decide : (12 : Fin 32) ≠ 14)] at hj
            obtain ⟨r, hr1, hr2, hrR, h8, h9⟩ := hUH.2.1 j hj
            exact ⟨r, hr1, by simp [b2]; omega, hrR, h8, h9⟩,
          by simpa [b2, b1] using hUH.2.2.1,
          by simpa [b2, b1] using hUH.2.2.2.1,
          fun r hr1 hr2 hrR s ↦ by
            simp only [b2, RealRAMState.writeRegN_regN_self] at hr2
            have hrp : r < p := by
              refine lt_of_le_of_ne (by omega) (fun hreq ↦ hisL ?_)
              subst hreq; exact hrR
            simpa [b2, b1] using hUH.2.2.2.2 r hr1 hrp hrR s⟩
      · dsimp only [Phi]; simp [b2, b1, costN]; omega
  obtain ⟨σf, tw, hew, hInvF, hguardF, htw⟩ :=
    exec_while_potential Inv variant Phi hstep i2 hInv_init
  obtain ⟨_, hp_le, hUHf, hRRf, hRNf, hARf, hANf, hHNf, hH8f, hH9f⟩ := hInvF
  have hN11f : σf.regN 11 = mid := (hRNf 11 (by decide)).trans hmid
  have hp_end : σf.regN 13 = mid := by
    have hge : mid ≤ σf.regN 13 := by simpa [evalN, hN11f] using hguardF
    omega
  have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
  refine ⟨σf, _, .seq hei1 (.seq hei2 hew), by rwa [hp_end] at hUHf, hRRf, hRNf, hARf, hANf, hHNf,
    by rwa [hp_end] at hH8f, by rwa [hp_end] at hH9f, ?_⟩
  dsimp only [Phi] at htw
  simp only [i2, i1, RealRAMState.writeRegN_regN_self,
    RealRAMState.writeRegN_regN_ne _ (by decide : (12 : Fin 32) ≠ 13)] at htw
  omega

/-! ## Subroutine 2: Linear-Time Two-Pointer Cross Optimizer (`Stmt false`) -/

/-- Record the exact Case (ii) triangle for `(a = regR 10, u = regR 11)` and
`(v = arrR 8[regN 14], b = arrR 9[regN 14])` directly into `regR 0..6` using only rational
arithmetic (no `sqrt`!). -/
@[expose] def recordCase2TriStmt : Stmt false :=
  seqList [
    .setR 12 (.load 8 (.reg 14)),
    .setR 13 (.load 9 (.reg 14)),
    .setR 0 (.div (.mul (.const 2) (.sub (.reg 13) (.reg 10)))
      (.sub (.const 1) (.mul (.reg 11) (.reg 12)))),
    .setR 14 (.div (.mul (.const 2) (.reg 11)) (.sub (.const 1) (.mul (.reg 11) (.reg 11)))),
    .setR 15 (.div (.mul (.const 2) (.reg 12)) (.sub (.const 1) (.mul (.reg 12) (.reg 12)))),
    .setR 16 (.add (.reg 14) (.reg 15)),
    .setR 1 (.reg 10),
    .setR 2 (.const 0),
    .setR 3 (.reg 13),
    .setR 4 (.const 0),
    .setR 5 (.div (.add (.mul (.reg 14) (.reg 10)) (.mul (.reg 15) (.reg 13))) (.reg 16)),
    .setR 6 (.div (.mul (.mul (.reg 14) (.reg 15)) (.sub (.reg 13) (.reg 10))) (.reg 16))
  ]

private theorem one_sub_halfAngle_mul_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    0 < 1 - halfAngleParam m * halfAngleParam n := by
  have hm1 : halfAngleParam m < 1 := halfAngleParam_lt_one hm
  have hn0 : 0 < halfAngleParam n := halfAngleParam_pos hn
  have hn1 : halfAngleParam n < 1 := halfAngleParam_lt_one hn
  nlinarith

/-- Exact Hoare rule for `recordCase2TriStmt`. -/
theorem exec_recordCase2TriStmt {T : Terrain} {σ : RealRAMState}
    {L : Case2LeftChord T} {R : Case2RightChord T}
    (ha : σ.regR 10 = L.a) (hu : σ.regR 11 = halfAngleParam L.slope)
    (hv : σ.arrR 8 (σ.regN 14) = halfAngleParam R.slope) (hb : σ.arrR 9 (σ.regN 14) = R.b)
    (hx : R.xStart ≤ L.xEnd)
    (hbest_pos : 0 < σ.regR 0)
    (hbeat : σ.regR 0 * (1 - σ.regR 11 * σ.arrR 8 (σ.regN 14)) <
      2 * (σ.arrR 9 (σ.regN 14) - σ.regR 10)) :
    ∃ σ' t, Exec recordCase2TriStmt σ σ' t ∧
      BestTriInv T σ' ∧
      σ'.regR 0 = 2 * (R.b - L.a) / (1 - halfAngleParam L.slope * halfAngleParam R.slope) ∧
      σ.regR 0 < σ'.regR 0 ∧
      σ'.regN = σ.regN ∧ σ'.arrR = σ.arrR ∧ σ'.arrN = σ.arrN ∧
      σ'.highR = σ.highR ∧ σ'.highN = σ.highN ∧
      (∀ r : Fin 32, 7 ≤ r.val → r.val < 12 → σ'.regR r = σ.regR r) ∧
      t ≤ 80 := by
  have hu0 : 0 < halfAngleParam L.slope := halfAngleParam_pos L.slope_pos
  have hu1 : halfAngleParam L.slope < 1 := halfAngleParam_lt_one L.slope_pos
  have hv0 : 0 < halfAngleParam R.slope := halfAngleParam_pos R.slope_pos
  have hv1 : halfAngleParam R.slope < 1 := halfAngleParam_lt_one R.slope_pos
  have hden : 0 < 1 - halfAngleParam L.slope * halfAngleParam R.slope := by nlinarith
  have hab : L.a < R.b :=
    lt_of_halfAngle_beat hbest_pos hu0 hu1 hv1 (by rwa [ha, hu, hv, hb] at hbeat)
  have hm_eq :
      2 * halfAngleParam L.slope / (1 - halfAngleParam L.slope * halfAngleParam L.slope) =
      L.slope := by
    have := slope_eq_of_halfAngleParam L.slope_pos; rw [sq] at this; exact this
  have hn_eq :
      2 * halfAngleParam R.slope / (1 - halfAngleParam R.slope * halfAngleParam R.slope) =
      R.slope := by
    have := slope_eq_of_halfAngleParam R.slope_pos; rw [sq] at this; exact this
  let P := 2 * (R.b - L.a) / (1 - halfAngleParam L.slope * halfAngleParam R.slope)
  let c := case2Apex L.a R.b L.slope R.slope
  let s1 := σ.writeRegR 12 (halfAngleParam R.slope)
  let s2 := s1.writeRegR 13 R.b
  let s3 := s2.writeRegR 0 P
  let s4 := s3.writeRegR 14 L.slope
  let s5 := s4.writeRegR 15 R.slope
  let s6 := s5.writeRegR 16 (L.slope + R.slope)
  let s7 := s6.writeRegR 1 L.a
  let s8 := s7.writeRegR 2 0
  let s9 := s8.writeRegR 3 R.b
  let s10 := s9.writeRegR 4 0
  let s11 := s10.writeRegR 5 (c 0)
  let s12 := s11.writeRegR 6 (c 1)
  have e1 : Exec (b := false) (.setR 12 (.load 8 (.reg 14))) σ s1
      (1 + costR (.load 8 (.reg 14))) := by
    dsimp only [s1]; rw [← hv]; exact .setR _ _ _
  have e2 : Exec (b := false) (.setR 13 (.load 9 (.reg 14))) s1 s2
      (1 + costR (.load 9 (.reg 14))) := by
    have h : evalR (.load 9 (.reg 14)) s1 = R.b := by simp [evalR, evalN, s1, hb]
    dsimp only [s2]; rw [← h]; exact .setR _ _ _
  have e3 : Exec (b := false) (.setR 0 (.div (.mul (.const 2) (.sub (.reg 13) (.reg 10)))
      (.sub (.const 1) (.mul (.reg 11) (.reg 12))))) s2 s3
      (1 + costR (.div (.mul (.const 2) (.sub (.reg 13) (.reg 10)))
        (.sub (.const 1) (.mul (.reg 11) (.reg 12))))) := by
    have h : evalR (.div (.mul (.const 2) (.sub (.reg 13) (.reg 10)))
        (.sub (.const 1) (.mul (.reg 11) (.reg 12)))) s2 = P := by
      simp [evalR, s2, s1, ha, hu, P]
    dsimp only [s3]; rw [← h]; exact .setR _ _ _
  have e4 : Exec (b := false) (.setR 14 (.div (.mul (.const 2) (.reg 11))
      (.sub (.const 1) (.mul (.reg 11) (.reg 11))))) s3 s4
      (1 + costR (.div (.mul (.const 2) (.reg 11))
        (.sub (.const 1) (.mul (.reg 11) (.reg 11))))) := by
    have h : evalR (.div (.mul (.const 2) (.reg 11))
        (.sub (.const 1) (.mul (.reg 11) (.reg 11)))) s3 = L.slope := by
      simp [evalR, s3, s2, s1, hu, hm_eq]
    dsimp only [s4]; rw [← h]; exact .setR _ _ _
  have e5 : Exec (b := false) (.setR 15 (.div (.mul (.const 2) (.reg 12))
      (.sub (.const 1) (.mul (.reg 12) (.reg 12))))) s4 s5
      (1 + costR (.div (.mul (.const 2) (.reg 12))
        (.sub (.const 1) (.mul (.reg 12) (.reg 12))))) := by
    have h : evalR (.div (.mul (.const 2) (.reg 12))
        (.sub (.const 1) (.mul (.reg 12) (.reg 12)))) s4 = R.slope := by
      simp [evalR, s4, s3, s2, s1, hn_eq]
    dsimp only [s5]; rw [← h]; exact .setR _ _ _
  have e6 : Exec (b := false) (.setR 16 (.add (.reg 14) (.reg 15))) s5 s6
      (1 + costR (.add (.reg 14) (.reg 15))) := by
    have h : evalR (.add (.reg 14) (.reg 15)) s5 = L.slope + R.slope := by simp [evalR, s5, s4]
    dsimp only [s6]; rw [← h]; exact .setR _ _ _
  have e7 : Exec (b := false) (.setR 1 (.reg 10)) s6 s7 (1 + costR (.reg 10)) := by
    have h : evalR (.reg 10) s6 = L.a := by simp [evalR, s6, s5, s4, s3, s2, s1, ha]
    dsimp only [s7]; rw [← h]; exact .setR _ _ _
  have e8 : Exec (b := false) (.setR 2 (.const 0)) s7 s8 (1 + costR (.const 0)) := .setR _ _ _
  have e9 : Exec (b := false) (.setR 3 (.reg 13)) s8 s9 (1 + costR (.reg 13)) := by
    have h : evalR (.reg 13) s8 = R.b := by simp [evalR, s8, s7, s6, s5, s4, s3, s2]
    dsimp only [s9]; rw [← h]; exact .setR _ _ _
  have e10 : Exec (b := false) (.setR 4 (.const 0)) s9 s10 (1 + costR (.const 0)) := .setR _ _ _
  have e11 : Exec (b := false) (.setR 5 (.div (.add (.mul (.reg 14) (.reg 10))
      (.mul (.reg 15) (.reg 13))) (.reg 16))) s10 s11
      (1 + costR (.div (.add (.mul (.reg 14) (.reg 10))
        (.mul (.reg 15) (.reg 13))) (.reg 16))) := by
    have h : evalR (.div (.add (.mul (.reg 14) (.reg 10)) (.mul (.reg 15) (.reg 13)))
        (.reg 16)) s10 = c 0 := by
      simp [evalR, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ha, c]
    dsimp only [s11]; rw [← h]; exact .setR _ _ _
  have e12 : Exec (b := false) (.setR 6 (.div (.mul (.mul (.reg 14) (.reg 15))
      (.sub (.reg 13) (.reg 10))) (.reg 16))) s11 s12
      (1 + costR (.div (.mul (.mul (.reg 14) (.reg 15))
        (.sub (.reg 13) (.reg 10))) (.reg 16))) := by
    have h : evalR (.div (.mul (.mul (.reg 14) (.reg 15)) (.sub (.reg 13) (.reg 10)))
        (.reg 16)) s11 = c 1 := by
      simp [evalR, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ha, c]
    dsimp only [s12]; rw [← h]; exact .setR _ _ _
  have htri : TriangleInTerrain T (mkPt L.a 0) (mkPt R.b 0) c :=
    (case2_chords_intersect_sound L R hab hx).2.2
  have hper : trianglePerimeter (mkPt L.a 0) (mkPt R.b 0) c = P :=
    case2_triangle_perimeter_eq hab L.slope_pos R.slope_pos
  have hlt_P : σ.regR 0 < P := by
    rw [lt_div_iff₀ hden]; rwa [ha, hu, hv, hb] at hbeat
  refine ⟨s12, _,
    .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7
      (.seq e8 (.seq e9 (.seq e10 (.seq e11 e12)))))))))),
    ?_, by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, P],
    by simpa [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3] using hlt_P,
    rfl, rfl, rfl, rfl, rfl, ?_, by decide⟩
  · have ha_pt : mkPt (s12.regR 1) (s12.regR 2) = mkPt L.a 0 := by
      simp [s12, s11, s10, s9, s8, s7]
    have hb_pt : mkPt (s12.regR 3) (s12.regR 4) = mkPt R.b 0 := by
      simp [s12, s11, s10, s9]
    have hc_pt : mkPt (s12.regR 5) (s12.regR 6) = c :=
      point_ext (by simp [s12, s11]) (by simp [s12])
    have h0_eq : s12.regR 0 = P := by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
    refine ⟨by rw [ha_pt, hb_pt, hc_pt]; exact htri,
      by rw [ha_pt]; exact L.ha_base, by rw [hb_pt]; exact R.hb_base,
      by rw [ha_pt, hb_pt, hc_pt, h0_eq]; exact hper⟩
  · intro r hr1 hr2
    have h0 : r ≠ 0 := fun h ↦ by subst h; omega
    have h1 : r ≠ 1 := fun h ↦ by subst h; omega
    have h2 : r ≠ 2 := fun h ↦ by subst h; omega
    have h3 : r ≠ 3 := fun h ↦ by subst h; omega
    have h4 : r ≠ 4 := fun h ↦ by subst h; omega
    have h5 : r ≠ 5 := fun h ↦ by subst h; omega
    have h6 : r ≠ 6 := fun h ↦ by subst h; omega
    have h12 : r ≠ 12 := fun h ↦ by subst h; omega
    have h13 : r ≠ 13 := fun h ↦ by subst h; omega
    have h14 : r ≠ 14 := fun h ↦ by subst h; omega
    have h15 : r ≠ 15 := fun h ↦ by subst h; omega
    have h16 : r ≠ 16 := fun h ↦ by subst h; omega
    simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      h0, h1, h2, h3, h4, h5, h6, h12, h13, h14, h15, h16]

/-- Phase A loop condition: `j + 1 < q ∧ 0 ≤ 2 * (b[j+1] - b[j]) + best * u * (v[j+1] - v[j])`. -/
@[expose] def optCrossPhaseACond : BExpr :=
  .band (.nlt (.add (.reg 14) (.const 1)) (.reg 12))
    (.rle (.const 0)
      (.add (.mul (.const 2) (.sub (.load 9 (.add (.reg 14) (.const 1))) (.load 9 (.reg 14))))
        (.mul (.mul (.reg 0) (.reg 11))
          (.sub (.load 8 (.add (.reg 14) (.const 1))) (.load 8 (.reg 14))))))

/-- Phase B loop condition: `j + 1 < q ∧ best * (1 - u * v[j+1]) < 2 * (b[j+1] - a)`. -/
@[expose] def optCrossPhaseBCond : BExpr :=
  .band (.nlt (.add (.reg 14) (.const 1)) (.reg 12))
    (.rlt
      (.mul (.reg 0) (.sub (.const 1) (.mul (.reg 11) (.load 8 (.add (.reg 14) (.const 1))))))
      (.mul (.const 2) (.sub (.load 9 (.add (.reg 14) (.const 1))) (.reg 10))))

/-- Deterministic `O((hi - mid) + q)` two-pointer cross optimizer (`Stmt false`) for Case (ii)
of Theorem 1. Inputs: `regN 10 = mid`, `regN 11 = hi`, `regN 12 = q`, upper hull in
`(arrR 8 = v_hull, arrR 9 = b_hull)`, `uv`-sorted `L`-chords in `ord[mid .. hi - 1]`. -/
@[expose] def optCrossLinearStmt : Stmt false :=
  Stmt.ifThen (.nle (.const 1) (.reg 12)) (seqList [
    .setN 14 (.const 0),
    .setN 13 (.reg 10),
    .whileLoop (.nlt (.reg 13) (.reg 11)) (seqList [
      .setN 15 (.load 2 (.reg 13)),
      Stmt.ifThen (.neq (.load 1 (.reg 15)) (.const 1)) (seqList [
        .setR 10 (.load 6 (.reg 15)),
        .setR 11 (.load 7 (.reg 15)),
        .whileLoop optCrossPhaseACond (.setN 14 (.add (.reg 14) (.const 1))),
        Stmt.ifThen
          (.rlt (.mul (.reg 0) (.sub (.const 1) (.mul (.reg 11) (.load 8 (.reg 14)))))
                (.mul (.const 2) (.sub (.load 9 (.reg 14)) (.reg 10))))
          (seqList [
            recordCase2TriStmt,
            .whileLoop optCrossPhaseBCond (seqList [
              .setN 14 (.add (.reg 14) (.const 1)),
              recordCase2TriStmt
            ])
          ])
      ]),
      .setN 13 (.add (.reg 13) (.const 1))
    ])
  ])

/-- Exact Hoare rule for `optCrossLinearStmt`: improves `BestTriInv T` in `regR 0..6` so that
every cross pair `(i ∈ L_right, j ∈ R_left)` with `xStart_j ≤ xEnd_i` has perimeter
`2 * (b_j - a_i) / (1 - u_i * v_j) ≤ σ'.regR 0`, in deterministic `O((hi - mid) + q)` steps with
zero array writes! -/
theorem exec_optCrossLinearStmt {T : Terrain} {lo mid hi : ℕ} {Xsplit : ℝ} {σ₀ : RealRAMState}
    (hbest : BestTriInv T σ₀) (hbest_pos : 0 < σ₀.regR 0)
    (hmid : σ₀.regN 10 = mid) (hhi : σ₀.regN 11 = hi) (hle_mh : mid ≤ hi)
    (hUH : UpperHullInv lo mid σ₀)
    (hR_sound : ∀ r, lo ≤ r → r < mid → σ₀.arrN 1 (σ₀.arrN 2 r) = 0 →
      ∃ R : Case2RightChord T,
        σ₀.arrR 6 (σ₀.arrN 2 r) = R.b ∧ σ₀.arrR 7 (σ₀.arrN 2 r) = halfAngleParam R.slope ∧
        R.xStart ≤ Xsplit)
    (hL_sound : ∀ r, mid ≤ r → r < hi → σ₀.arrN 1 (σ₀.arrN 2 r) = 1 →
      ∃ L : Case2LeftChord T,
        σ₀.arrR 6 (σ₀.arrN 2 r) = L.a ∧ σ₀.arrR 7 (σ₀.arrN 2 r) = halfAngleParam L.slope ∧
        Xsplit ≤ L.xEnd)
    (hL_sorted : ∀ p₁ p₂, mid ≤ p₁ → p₁ ≤ p₂ → p₂ < hi →
      σ₀.arrR 7 (σ₀.arrN 2 p₁) ≤ σ₀.arrR 7 (σ₀.arrN 2 p₂)) :
    ∃ σ' t, Exec optCrossLinearStmt σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ rL, mid ≤ rL → rL < hi → σ₀.arrN 1 (σ₀.arrN 2 rL) = 1 →
        ∀ rR, lo ≤ rR → rR < mid → σ₀.arrN 1 (σ₀.arrN 2 rR) = 0 →
          2 * (σ₀.arrR 6 (σ₀.arrN 2 rR) - σ₀.arrR 6 (σ₀.arrN 2 rL)) ≤
            σ'.regR 0 * (1 - σ₀.arrR 7 (σ₀.arrN 2 rL) * σ₀.arrR 7 (σ₀.arrN 2 rR))) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r.val < 13 → σ'.regN r = σ₀.regN r) ∧
      t ≤ 220 * (hi - mid) + 120 * σ₀.regN 12 + 40 := by
  set q := σ₀.regN 12
  by_cases hq0 : q = 0
  · -- Empty hull: there are NO `R`-chords in `[lo, mid)`!
    have hcf : evalB (.nle (.const 1) (.reg 12)) σ₀ = false := by
      simp only [evalB_nle, evalN]; change decide (1 ≤ q) = false; simp [hq0]
    refine ⟨σ₀, _, .iteFalse hcf (.skip σ₀), hbest, le_refl _, ?_, rfl, rfl, rfl, rfl,
      fun _ _ ↦ rfl, by simp [costN]⟩
    intro _ _ _ _ rR hr1 hr2 hrR
    obtain ⟨j, hj, _⟩ := hUH.2.2.2.2 rR hr1 hr2 hrR 0
    omega
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hct : evalB (.nle (.const 1) (.reg 12)) σ₀ = true := by
      simp only [evalB_nle, evalN]; change decide (1 ≤ q) = true; simp [hq1]
    -- Every hull point `j < q` is realized by a sound `Case2RightChord T` with `xStart ≤ Xsplit`:
    have hhull_R : ∀ j, j < q → ∃ R : Case2RightChord T,
        σ₀.arrR 9 j = R.b ∧ σ₀.arrR 8 j = halfAngleParam R.slope ∧ R.xStart ≤ Xsplit := by
      intro j hj
      obtain ⟨r, hr1, hr2, hrR, h8, h9⟩ := hUH.2.1 j hj
      obtain ⟨R, hb, hv, hx⟩ := hR_sound r hr1 hr2 hrR
      exact ⟨R, h9.trans hb, h8.trans hv, hx⟩
    let i1 := σ₀.writeRegN 14 0
    let i2 := i1.writeRegN 13 mid
    have hei1 : Exec (b := false) (.setN 14 (.const 0)) σ₀ i1 2 := .setN _ _ _
    have hei2 : Exec (b := false) (.setN 13 (.reg 10)) i1 i2 2 := by
      have hv : evalN (.reg 10) i1 = mid := by simp [evalN, i1, hmid]
      dsimp only [i2]; rw [← hv]; exact .setN _ _ _
    let body : Stmt false := seqList [
      .setN 15 (.load 2 (.reg 13)),
      Stmt.ifThen (.neq (.load 1 (.reg 15)) (.const 1)) (seqList [
        .setR 10 (.load 6 (.reg 15)),
        .setR 11 (.load 7 (.reg 15)),
        .whileLoop optCrossPhaseACond (.setN 14 (.add (.reg 14) (.const 1))),
        Stmt.ifThen
          (.rlt (.mul (.reg 0) (.sub (.const 1) (.mul (.reg 11) (.load 8 (.reg 14)))))
                (.mul (.const 2) (.sub (.load 9 (.reg 14)) (.reg 10))))
          (seqList [
            recordCase2TriStmt,
            .whileLoop optCrossPhaseBCond (seqList [
              .setN 14 (.add (.reg 14) (.const 1)),
              recordCase2TriStmt
            ])
          ])
      ]),
      .setN 13 (.add (.reg 13) (.const 1))
    ]
    let Inv : RealRAMState → Prop := fun σ ↦
      mid ≤ σ.regN 13 ∧ σ.regN 13 ≤ hi ∧ σ.regN 14 < q ∧
      BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
      (σ.regN 14 = 0 ∨ ∀ r, σ.regN 13 ≤ r → r < hi → σ₀.arrN 1 (σ₀.arrN 2 r) = 1 →
        0 ≤ 2 * (σ₀.arrR 9 (σ.regN 14) - σ₀.arrR 9 (σ.regN 14 - 1)) +
          σ.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
            (σ₀.arrR 8 (σ.regN 14) - σ₀.arrR 8 (σ.regN 14 - 1))) ∧
      (∀ rL, mid ≤ rL → rL < σ.regN 13 → σ₀.arrN 1 (σ₀.arrN 2 rL) = 1 →
        ∀ rR, lo ≤ rR → rR < mid → σ₀.arrN 1 (σ₀.arrN 2 rR) = 0 →
          2 * (σ₀.arrR 6 (σ₀.arrN 2 rR) - σ₀.arrR 6 (σ₀.arrN 2 rL)) ≤
            σ.regR 0 * (1 - σ₀.arrR 7 (σ₀.arrN 2 rL) * σ₀.arrR 7 (σ₀.arrN 2 rR))) ∧
      σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧
      σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
      (∀ r : Fin 32, r.val < 13 → σ.regN r = σ₀.regN r)
    let variant : RealRAMState → ℕ := fun σ ↦ hi - σ.regN 13
    let Phi : RealRAMState → ℕ := fun σ ↦ 220 * (hi - σ.regN 13) + 120 * (q - σ.regN 14)
    have hInv_init : Inv i2 :=
      ⟨le_refl _, hle_mh, by simp [i2, i1]; omega, hbest, le_refl _,
        Or.inl (by simp [i2, i1]), fun rL hr1 hr2 ↦ by simp [i2] at hr2; omega,
        rfl, rfl, rfl, rfl, fun r hr ↦ by
          have h13 : r ≠ 13 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          simp [i2, i1, h13, h14]⟩
    have hstep : ∀ σ, Inv σ → evalB (.nlt (.reg 13) (.reg 11)) σ = true →
        ∃ σ' t, Exec body σ σ' t ∧ Inv σ' ∧ variant σ' < variant σ ∧
          (1 + costB (.nlt (.reg 13) (.reg 11))) + t + Phi σ' ≤ Phi σ := by
      intro σ ⟨hp_lo, hp_le, hj_lt, hbest_σ, hbest_ge, hslope_inv, hdone,
        hAR, hAN, hHR, hHN, hRN⟩ hcond
      have hN11 : σ.regN 11 = hi := (hRN 11 (by decide)).trans hhi
      have hN12 : σ.regN 12 = q := hRN 12 (by decide)
      have hp_lt : σ.regN 13 < hi := by simpa [evalN, hN11] using hcond
      set p := σ.regN 13
      set idx := σ₀.arrN 2 p
      let b1 := σ.writeRegN 15 idx
      have eb1 : Exec (b := false) (.setN 15 (.load 2 (.reg 13))) σ b1 3 := by
        have hv : evalN (.load 2 (.reg 13)) σ = idx := by simp [evalN, hAN, idx, p]
        dsimp only [b1]; rw [← hv]; exact .setN _ _ _
      by_cases hisL : σ₀.arrN 1 idx = 1
      · obtain ⟨L, haL, huL, hxL⟩ := hL_sound p hp_lo hp_lt hisL
        have hu_pos : 0 < σ₀.arrR 7 idx := by rw [huL]; exact halfAngleParam_pos L.slope_pos
        have hbest_σ_pos : 0 < σ.regR 0 := lt_of_lt_of_le hbest_pos hbest_ge
        have hc_isL : evalB (.neq (.load 1 (.reg 15)) (.const 1)) b1 = true := by
          simp [evalN, b1, hAN, hisL]
        let b2 := b1.writeRegR 10 (σ₀.arrR 6 idx)
        let b3 := b2.writeRegR 11 (σ₀.arrR 7 idx)
        have eb2 : Exec (b := false) (.setR 10 (.load 6 (.reg 15))) b1 b2 3 := by
          have hv : evalR (.load 6 (.reg 15)) b1 = σ₀.arrR 6 idx := by simp [evalR, evalN, b1, hAR]
          dsimp only [b2]; rw [← hv]; exact .setR _ _ _
        have eb3 : Exec (b := false) (.setR 11 (.load 7 (.reg 15))) b2 b3 3 := by
          have hv : evalR (.load 7 (.reg 15)) b2 = σ₀.arrR 7 idx := by
            simp [evalR, evalN, b2, b1, hAR]
          dsimp only [b3]; rw [← hv]; exact .setR _ _ _
        -- Phase A: advance `j = regN 14` while `optCrossPhaseACond`:
        let InvA : RealRAMState → Prop := fun s ↦
          σ.regN 14 ≤ s.regN 14 ∧ s.regN 14 < q ∧
          (s.regN 14 = 0 ∨ ∀ r, p ≤ r → r < hi → σ₀.arrN 1 (σ₀.arrN 2 r) = 1 →
            0 ≤ 2 * (σ₀.arrR 9 (s.regN 14) - σ₀.arrR 9 (s.regN 14 - 1)) +
              σ.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                (σ₀.arrR 8 (s.regN 14) - σ₀.arrR 8 (s.regN 14 - 1))) ∧
          s.regR = b3.regR ∧ s.arrR = σ₀.arrR ∧ s.arrN = σ₀.arrN ∧
          s.highR = σ₀.highR ∧ s.highN = σ₀.highN ∧
          (∀ r : Fin 32, r ≠ 14 → s.regN r = b3.regN r)
        let PhiA : RealRAMState → ℕ := fun s ↦ 40 * (q - s.regN 14)
        have hstepA : ∀ s, InvA s → evalB optCrossPhaseACond s = true →
            ∃ s' t, Exec (b := false) (.setN 14 (.add (.reg 14) (.const 1))) s s' t ∧
              InvA s' ∧ q - s'.regN 14 < q - s.regN 14 ∧
              (1 + costB optCrossPhaseACond) + t + PhiA s' ≤ PhiA s := by
          intro s ⟨hj_ge, hj_q, _, hRAs, hARs, hANs, hHRs, hHNs, hRNs⟩ hcA
          have h12s : s.regN 12 = q := by rw [hRNs 12 (by decide)]; simpa [b3, b2, b1] using hN12
          have h0s : s.regR 0 = σ.regR 0 := by rw [hRAs]; simp [b3, b2, b1]
          have h11s : s.regR 11 = σ₀.arrR 7 idx := by rw [hRAs]; simp [b3, b2, b1]
          simp only [optCrossPhaseACond, evalB_band, evalB_nlt, evalB_rle, evalN, evalR,
            Bool.and_eq_true,
            h12s, h0s, h11s, hARs] at hcA
          simp only [decide_eq_true_eq] at hcA
          obtain ⟨hj1_lt, hsl_ge⟩ := hcA
          let s' := s.writeRegN 14 (s.regN 14 + 1)
          have hes : Exec (b := false) (.setN 14 (.add (.reg 14) (.const 1))) s s' 4 := .setN _ _ _
          have hcostA : 1 + costB optCrossPhaseACond ≤ 35 := by decide
          refine ⟨s', 4, hes, ⟨by simp [s']; omega, by simp [s']; omega, Or.inr ?_,
            hRAs, hARs, hANs, hHRs, hHNs, fun r hr ↦ by simp [s', hr, hRNs r hr]⟩,
            by simp [s']; omega, by dsimp only [PhiA]; simp [s']; omega⟩
          intro r hr1 hr2 _
          simp only [s', RealRAMState.writeRegN_regN_self, Nat.add_sub_cancel]
          have hu_le : σ₀.arrR 7 idx ≤ σ₀.arrR 7 (σ₀.arrN 2 r) :=
            hL_sorted p r hp_lo hr1 hr2
          have hdv : 0 < σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14) :=
            sub_pos.mpr (hUH.2.2.1 (s.regN 14) hj1_lt)
          have hmul : σ.regR 0 * σ₀.arrR 7 idx *
              (σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14)) ≤
              σ.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                (σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hbest_σ_pos.le) hdv.le
          linarith
        obtain ⟨b4, tA, eb4, ⟨hj4_ge, hj4_lt, hsl4, hRR4, hAR4, hAN4, hHR4, hHN4, hRN4⟩,
            hguardA, htA⟩ :=
          exec_while_potential InvA (fun s ↦ q - s.regN 14) PhiA hstepA b3
            ⟨by simp [b3, b2, b1], by simpa [b3, b2, b1] using hj_lt,
              by simpa [b3, b2, b1] using hslope_inv, rfl, hAR, hAN, hHR, hHN, fun _ _ ↦ rfl⟩
        have hcostA : 1 + costB optCrossPhaseACond ≤ 35 := by decide
        have htA_bd : tA ≤ 40 * (b4.regN 14 - σ.regN 14) + 35 := by
          dsimp only [PhiA] at htA
          have h14_3 : b3.regN 14 = σ.regN 14 := by simp [b3, b2, b1]
          rw [h14_3] at htA; omega
        have h0_4 : b4.regR 0 = σ.regR 0 := by rw [hRR4]; simp [b3, b2, b1]
        have h10_4 : b4.regR 10 = σ₀.arrR 6 idx := by rw [hRR4]; simp [b3, b2, b1]
        have h11_4 : b4.regR 11 = σ₀.arrR 7 idx := by rw [hRR4]; simp [b3, b2, b1]
        have h12_4 : b4.regN 12 = q := by rw [hRN4 12 (by decide)]; simpa [b3, b2, b1] using hN12
        -- Check whether `b4` beats `regR 0` at `j4 = b4.regN 14`:
        let beatCond : BExpr :=
          .rlt (.mul (.reg 0) (.sub (.const 1) (.mul (.reg 11) (.load 8 (.reg 14)))))
            (.mul (.const 2) (.sub (.load 9 (.reg 14)) (.reg 10)))
        -- Helper: if for some `(j, best)` with `best > 0`, both left & right slope conditions hold
        -- and `2 * (b_j - a) ≤ best * (1 - u * v_j)`, then EVERY `R`-chord in `[lo, mid)` is
        -- beaten!
        have hbeat_all_R : ∀ (j : ℕ) (best : ℝ), j < q → 0 < best →
            (j = 0 ∨ 0 ≤ 2 * (σ₀.arrR 9 j - σ₀.arrR 9 (j - 1)) +
              best * σ₀.arrR 7 idx * (σ₀.arrR 8 j - σ₀.arrR 8 (j - 1))) →
            (j + 1 = q ∨ 2 * (σ₀.arrR 9 (j + 1) - σ₀.arrR 9 j) +
              best * σ₀.arrR 7 idx * (σ₀.arrR 8 (j + 1) - σ₀.arrR 8 j) ≤ 0) →
            2 * (σ₀.arrR 9 j - σ₀.arrR 6 idx) ≤ best * (1 - σ₀.arrR 7 idx * σ₀.arrR 8 j) →
            ∀ rR, lo ≤ rR → rR < mid → σ₀.arrN 1 (σ₀.arrN 2 rR) = 0 →
              2 * (σ₀.arrR 6 (σ₀.arrN 2 rR) - σ₀.arrR 6 idx) ≤
                best * (1 - σ₀.arrR 7 idx * σ₀.arrR 7 (σ₀.arrN 2 rR)) := by
          intro j best hjq _ hL_s hR_s hj_le rR hr1 hr2 hrR
          obtain ⟨k, hk, hdom_k⟩ := hUH.2.2.2.2 rR hr1 hr2 hrR (best * σ₀.arrR 7 idx / 2)
          have hk_le : 2 * σ₀.arrR 9 k + (best * σ₀.arrR 7 idx) * σ₀.arrR 8 k ≤
              2 * σ₀.arrR 9 j + (best * σ₀.arrR 7 idx) * σ₀.arrR 8 j := by
            rcases le_or_gt k j with hkj | hjk
            · exact upperHull_slope_step_left hUH.2.2.1 hUH.2.2.2.1 hjq hL_s k hkj
            · exact upperHull_slope_step_right hUH.2.2.1 hUH.2.2.2.1 hjq hR_s k hjk.le hk
          linarith
        by_cases hbeat4 :
            σ.regR 0 * (1 - σ₀.arrR 7 idx * σ₀.arrR 8 (b4.regN 14)) <
              2 * (σ₀.arrR 9 (b4.regN 14) - σ₀.arrR 6 idx)
        · -- Case 2: record at `j4` and run Phase B!
          have hc_bt : evalB beatCond b4 = true := by
            simp [beatCond, evalN, evalR, h0_4, h10_4, h11_4, hAR4, hbeat4]
          obtain ⟨R4, hb4, hv4, hx4⟩ := hhull_R (b4.regN 14) hj4_lt
          obtain ⟨b5, t5, eb5, hbest5, h0_5, hlt_5, hRN5, hAR5, hAN5, hHR5, hHN5, hRR5, ht5⟩ :=
            exec_recordCase2TriStmt (T := T) (σ := b4) (L := L) (R := R4)
              (h10_4.trans haL) (h11_4.trans huL) (by rw [hAR4]; exact hv4)
              (by rw [hAR4]; exact hb4) (hx4.trans hxL) (by rwa [h0_4])
              (by rw [h0_4, h10_4, h11_4, hAR4]; exact hbeat4)
          have hden4 : 0 < 1 - σ₀.arrR 7 idx * σ₀.arrR 8 (b4.regN 14) := by
            rw [huL, hv4]; exact one_sub_halfAngle_mul_pos L.slope_pos R4.slope_pos
          have heq5 : 2 * (σ₀.arrR 9 (b5.regN 14) - σ₀.arrR 6 idx) =
              b5.regR 0 * (1 - σ₀.arrR 7 idx * σ₀.arrR 8 (b5.regN 14)) := by
            rw [hRN5, h0_5, hb4, haL, huL, hv4]
            have hne : 1 - halfAngleParam L.slope * halfAngleParam R4.slope ≠ 0 := by
              rw [← huL, ← hv4]; exact hden4.ne'
            field_simp [hne]
          -- Phase B loop invariant:
          let InvB : RealRAMState → Prop := fun s ↦
            b4.regN 14 ≤ s.regN 14 ∧ s.regN 14 < q ∧
            BestTriInv T s ∧ σ.regR 0 < s.regR 0 ∧
            2 * (σ₀.arrR 9 (s.regN 14) - σ₀.arrR 6 idx) =
              s.regR 0 * (1 - σ₀.arrR 7 idx * σ₀.arrR 8 (s.regN 14)) ∧
            (s.regN 14 = 0 ∨ ∀ r, p ≤ r → r < hi → σ₀.arrN 1 (σ₀.arrN 2 r) = 1 →
              0 ≤ 2 * (σ₀.arrR 9 (s.regN 14) - σ₀.arrR 9 (s.regN 14 - 1)) +
                s.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                  (σ₀.arrR 8 (s.regN 14) - σ₀.arrR 8 (s.regN 14 - 1))) ∧
            s.regR 10 = σ₀.arrR 6 idx ∧ s.regR 11 = σ₀.arrR 7 idx ∧
            s.arrR = σ₀.arrR ∧ s.arrN = σ₀.arrN ∧
            s.highR = σ₀.highR ∧ s.highN = σ₀.highN ∧
            (∀ r : Fin 32, r ≠ 14 → s.regN r = b4.regN r)
          let PhiB : RealRAMState → ℕ := fun s ↦ 120 * (q - s.regN 14)
          have hInvB_init : InvB b5 := by
            refine ⟨by rw [hRN5], by rw [hRN5]; exact hj4_lt, hbest5, by rwa [h0_4] at hlt_5,
              heq5, ?_, by rw [hRR5 10 (by decide) (by decide), h10_4],
              by rw [hRR5 11 (by decide) (by decide), h11_4],
              hAR5.trans hAR4, hAN5.trans hAN4, hHR5.trans hHR4, hHN5.trans hHN4,
              fun r _ ↦ by rw [hRN5]⟩
            by_cases h0 : b4.regN 14 = 0
            · exact Or.inl (by rw [hRN5]; exact h0)
            · right; intro r hr1 hr2 hrL
              rw [hRN5]
              have h1 := (hsl4.resolve_left h0) r hr1 hr2 hrL
              have hdv : 0 < σ₀.arrR 8 (b4.regN 14) - σ₀.arrR 8 (b4.regN 14 - 1) := by
                have h := hUH.2.2.1 (b4.regN 14 - 1) (by omega)
                have e : b4.regN 14 - 1 + 1 = b4.regN 14 := by omega
                rw [e] at h; exact sub_pos.mpr h
              have hur_pos : 0 < σ₀.arrR 7 (σ₀.arrN 2 r) :=
                hu_pos.trans_le (hL_sorted p r hp_lo hr1 hr2)
              have hbest_lt : σ.regR 0 < b5.regR 0 := by rwa [h0_4] at hlt_5
              have hmul : σ.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                  (σ₀.arrR 8 (b4.regN 14) - σ₀.arrR 8 (b4.regN 14 - 1)) ≤
                  b5.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                    (σ₀.arrR 8 (b4.regN 14) - σ₀.arrR 8 (b4.regN 14 - 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbest_lt.le hur_pos.le)
                  hdv.le
              linarith
          have hstepB : ∀ s, InvB s → evalB optCrossPhaseBCond s = true →
              ∃ s' t, Exec (seqList [.setN 14 (.add (.reg 14) (.const 1)), recordCase2TriStmt])
                  s s' t ∧
                InvB s' ∧ q - s'.regN 14 < q - s.regN 14 ∧
                (1 + costB optCrossPhaseBCond) + t + PhiB s' ≤ PhiB s := by
            intro s ⟨hj_ge, hj_q, hbest_s, hgt_s, heq_s, _, h10_s, h11_s, hARs, hANs, hHRs,
              hHNs, hRNs⟩ hcB
            have h12s : s.regN 12 = q := by rw [hRNs 12 (by decide)]; exact h12_4
            simp only [optCrossPhaseBCond, evalB_band, evalB_nlt, evalB_rlt, evalN, evalR,
              Bool.and_eq_true,
              h12s, h10_s, h11_s, hARs] at hcB
            simp only [decide_eq_true_eq] at hcB
            obtain ⟨hj1_lt, hbeat_next⟩ := hcB
            let s1 := s.writeRegN 14 (s.regN 14 + 1)
            have es1 : Exec (b := false) (.setN 14 (.add (.reg 14) (.const 1))) s s1 4 :=
              .setN _ _ _
            obtain ⟨Rn, hbn, hvn, hxn⟩ := hhull_R (s.regN 14 + 1) hj1_lt
            have hs_pos : 0 < s.regR 0 := hbest_σ_pos.trans hgt_s
            obtain ⟨s2, t2, es2, hbest2, h0_2, hlt2, hRN2, hAR2, hAN2, hHR2, hHN2, hRR2, ht2⟩ :=
              exec_recordCase2TriStmt (T := T) (σ := s1) (L := L) (R := Rn)
                (by simp only [s1, RealRAMState.writeRegN_regR, h10_s]; exact haL)
                (by simp only [s1, RealRAMState.writeRegN_regR, h11_s]; exact huL)
                (by simp [s1, hARs, hvn]) (by simp [s1, hARs, hbn]) (hxn.trans hxL)
                (by simpa [s1] using hs_pos) (by simpa [s1, h10_s, h11_s, hARs] using hbeat_next)
            have h14_2 : s2.regN 14 = s.regN 14 + 1 := by rw [hRN2]; simp [s1]
            have hden_n : 0 < 1 - σ₀.arrR 7 idx * σ₀.arrR 8 (s.regN 14 + 1) := by
              rw [huL, hvn]; exact one_sub_halfAngle_mul_pos L.slope_pos Rn.slope_pos
            have heq2 : 2 * (σ₀.arrR 9 (s2.regN 14) - σ₀.arrR 6 idx) =
                s2.regR 0 * (1 - σ₀.arrR 7 idx * σ₀.arrR 8 (s2.regN 14)) := by
              rw [h14_2, h0_2, hbn, haL, huL, hvn]
              have hne : 1 - halfAngleParam L.slope * halfAngleParam Rn.slope ≠ 0 := by
                rw [← huL, ← hvn]; exact hden_n.ne'
              field_simp [hne]
            have hcostB : 1 + costB optCrossPhaseBCond ≤ 30 := by decide
            refine ⟨s2, _, .seq es1 es2,
              ⟨by omega, by omega, hbest2, hgt_s.trans (by simpa [s1] using hlt2), heq2,
                Or.inr ?_, by rw [hRR2 10 (by decide) (by decide)]; simp [s1, h10_s],
                by rw [hRR2 11 (by decide) (by decide)]; simp [s1, h11_s],
                hAR2.trans hARs, hAN2.trans hANs, hHR2.trans hHRs, hHN2.trans hHNs,
                fun r hr ↦ by rw [hRN2]; simp [s1, hr, hRNs r hr]⟩,
              by omega, by dsimp only [PhiB]; omega⟩
            intro r hr1 hr2 _
            rw [h14_2, Nat.add_sub_cancel]
            have hstep_pos : 0 < 2 * (σ₀.arrR 9 (s.regN 14 + 1) - σ₀.arrR 9 (s.regN 14)) +
                s.regR 0 * σ₀.arrR 7 idx *
                  (σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14)) := by linarith
            have hu_le : σ₀.arrR 7 idx ≤ σ₀.arrR 7 (σ₀.arrN 2 r) := hL_sorted p r hp_lo hr1 hr2
            have hdv : 0 < σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14) :=
              sub_pos.mpr (hUH.2.2.1 (s.regN 14) hj1_lt)
            have hlt_s2 : s.regR 0 < s2.regR 0 := by simpa [s1] using hlt2
            have hmul : s.regR 0 * σ₀.arrR 7 idx *
                (σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14)) ≤
                s2.regR 0 * σ₀.arrR 7 (σ₀.arrN 2 r) *
                  (σ₀.arrR 8 (s.regN 14 + 1) - σ₀.arrR 8 (s.regN 14)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlt_s2.le hu_le hu_pos.le (hs_pos.trans hlt_s2).le) hdv.le
            linarith
          obtain ⟨b6, tB, eb6, ⟨hj6_ge, hj6_lt, hbest6, hgt6, heq6, hsl6, h10_6, h11_6,
              hAR6, hAN6, hHR6, hHN6, hRN6⟩, hguardB, htB⟩ :=
            exec_while_potential InvB (fun s ↦ q - s.regN 14) PhiB hstepB b5 hInvB_init
          have hcostB : 1 + costB optCrossPhaseBCond ≤ 30 := by decide
          have htB_bd : tB ≤ 120 * (b6.regN 14 - b4.regN 14) + 30 := by
            dsimp only [PhiB] at htB
            rw [hRN5] at htB; omega
          -- Right-side slope inequality at `b6.regN 14`:
          have hR_slope6 : b6.regN 14 + 1 = q ∨
              2 * (σ₀.arrR 9 (b6.regN 14 + 1) - σ₀.arrR 9 (b6.regN 14)) +
                b6.regR 0 * σ₀.arrR 7 idx *
                  (σ₀.arrR 8 (b6.regN 14 + 1) - σ₀.arrR 8 (b6.regN 14)) ≤ 0 := by
            have h12_6 : b6.regN 12 = q := by rw [hRN6 12 (by decide)]; exact h12_4
            simp only [optCrossPhaseBCond, evalB_band, evalB_nlt, evalB_rlt, evalN, evalR,
              Bool.and_eq_false_iff,
              h12_6, h10_6, h11_6, hAR6] at hguardB
            simp only [decide_eq_false_iff_not] at hguardB
            rcases hguardB with hge_q | hnot_lt
            · left; omega
            · right; have hle_n := not_lt.mp hnot_lt; linarith
          have hL_slope6 : b6.regN 14 = 0 ∨
              0 ≤ 2 * (σ₀.arrR 9 (b6.regN 14) - σ₀.arrR 9 (b6.regN 14 - 1)) +
                b6.regR 0 * σ₀.arrR 7 idx *
                  (σ₀.arrR 8 (b6.regN 14) - σ₀.arrR 8 (b6.regN 14 - 1)) := by
            rcases hsl6 with h0 | hge
            · exact Or.inl h0
            · exact Or.inr (hge p (le_refl p) hp_lt hisL)
          have hbeat_p6 := hbeat_all_R (b6.regN 14) (b6.regR 0) hj6_lt (hbest_σ_pos.trans hgt6)
            hL_slope6 hR_slope6 heq6.le
          let b7 := b6.writeRegN 13 (p + 1)
          have eb7 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b6 b7 4 := by
            have hv : evalN (.add (.reg 13) (.const 1)) b6 = p + 1 := by
              simp [evalN, hRN6 13 (by decide), hRN4 13 (by decide), b3, b2, b1, p]
            dsimp only [b7]; rw [← hv]; exact .setN _ _ _
          have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
          have hcost_bt : 1 + costB beatCond = 16 := rfl
          have h14_7 : b7.regN 14 = b6.regN 14 := by simp [b7]
          have h13_7 : b7.regN 13 = p + 1 := by simp [b7]
          have h0_7 : b7.regR 0 = b6.regR 0 := rfl
          refine ⟨b7, _,
            .seq eb1 (.seq (.iteTrue hc_isL
              (.seq eb2 (.seq eb3 (.seq eb4 (.iteTrue hc_bt (.seq eb5 eb6)))))) eb7),
            ⟨by omega, by omega, by omega, hbest6, hbest_ge.trans hgt6.le, ?_, ?_,
              hAR6, hAN6, hHR6, hHN6, ?_⟩,
            by dsimp only [variant]; omega, ?_⟩
          · rcases hsl6 with h0 | hge
            · exact Or.inl (by omega)
            · exact Or.inr fun r hr1 hr2 hrL ↦ by
                rw [h14_7, h0_7]; exact hge r (by omega) hr2 hrL
          · intro rL hr1 hr2 hrL rR hR1 hR2 hRR_tag
            rw [h0_7]
            by_cases hrp : rL < p
            · have hprev := hdone rL hr1 hrp hrL rR hR1 hR2 hRR_tag
              obtain ⟨L', _, huL', _⟩ := hL_sound rL hr1 (by omega) hrL
              obtain ⟨R', _, hvR', _⟩ := hR_sound rR hR1 hR2 hRR_tag
              have hden' : 0 < 1 - σ₀.arrR 7 (σ₀.arrN 2 rL) * σ₀.arrR 7 (σ₀.arrN 2 rR) := by
                rw [huL', hvR']; exact one_sub_halfAngle_mul_pos L'.slope_pos R'.slope_pos
              have hmul' : σ.regR 0 * (1 - σ₀.arrR 7 (σ₀.arrN 2 rL) * σ₀.arrR 7 (σ₀.arrN 2 rR)) ≤
                  b6.regR 0 * (1 - σ₀.arrR 7 (σ₀.arrN 2 rL) * σ₀.arrR 7 (σ₀.arrN 2 rR)) :=
                mul_le_mul_of_nonneg_right hgt6.le hden'.le
              exact hprev.trans hmul'
            · have hreq : rL = p := by omega
              subst hreq; exact hbeat_p6 rR hR1 hR2 hRR_tag
          · intro r hr
            have h13 : r ≠ 13 := fun h ↦ by subst h; omega
            have h14 : r ≠ 14 := fun h ↦ by subst h; omega
            have h15 : r ≠ 15 := fun h ↦ by subst h; omega
            simp [b7, h13, hRN6 r h14, hRN4 r h14, b3, b2, b1, h15, hRN r hr]
          · have hcL : costB (.neq (.load 1 (.reg 15)) (.const 1)) = 4 := rfl
            dsimp only [beatCond] at hcost_bt
            dsimp only [Phi]; rw [h13_7, h14_7]; omega
        · -- Case 1: `b4` does NOT beat `regR 0` at `j4`; already optimal for `p`!
          push Not at hbeat4
          have hc_bt : evalB beatCond b4 = false := by
            simp [beatCond, evalN, evalR, h0_4, h10_4, h11_4, hAR4, not_lt.mpr hbeat4]
          have hR_slope4 : b4.regN 14 + 1 = q ∨
              2 * (σ₀.arrR 9 (b4.regN 14 + 1) - σ₀.arrR 9 (b4.regN 14)) +
                σ.regR 0 * σ₀.arrR 7 idx *
                  (σ₀.arrR 8 (b4.regN 14 + 1) - σ₀.arrR 8 (b4.regN 14)) ≤ 0 := by
            simp only [optCrossPhaseACond, evalB_band, evalB_nlt, evalB_rle, evalN, evalR,
              Bool.and_eq_false_iff,
              h12_4, h0_4, h11_4, hAR4] at hguardA
            simp only [decide_eq_false_iff_not] at hguardA
            rcases hguardA with hge_q | hlt0
            · left; omega
            · right; exact (not_le.mp hlt0).le
          have hL_slope4 : b4.regN 14 = 0 ∨
              0 ≤ 2 * (σ₀.arrR 9 (b4.regN 14) - σ₀.arrR 9 (b4.regN 14 - 1)) +
                σ.regR 0 * σ₀.arrR 7 idx *
                  (σ₀.arrR 8 (b4.regN 14) - σ₀.arrR 8 (b4.regN 14 - 1)) :=
            hsl4.imp id (fun hge ↦ hge p (le_refl p) hp_lt hisL)
          have hbeat_p4 := hbeat_all_R (b4.regN 14) (σ.regR 0) hj4_lt hbest_σ_pos
            hL_slope4 hR_slope4 hbeat4
          let b5 := b4.writeRegN 13 (p + 1)
          have eb5 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b4 b5 4 := by
            have hv : evalN (.add (.reg 13) (.const 1)) b4 = p + 1 := by
              simp [evalN, hRN4 13 (by decide), b3, b2, b1, p]
            dsimp only [b5]; rw [← hv]; exact .setN _ _ _
          have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
          have hcost_bt : 1 + costB beatCond = 16 := rfl
          have h14_5 : b5.regN 14 = b4.regN 14 := by simp [b5]
          have h13_5 : b5.regN 13 = p + 1 := by simp [b5]
          have hbest5 : BestTriInv T b5 := by
            have h06 : ∀ r : Fin 32, r.val < 7 → b5.regR r = σ.regR r := fun r hr ↦ by
              change b4.regR r = σ.regR r
              rw [hRR4]; simp [b3, b2, b1, show r ≠ 10 by intro h; subst h; omega,
                show r ≠ 11 by intro h; subst h; omega]
            simpa [bestTriInv_iff, h06 0 (by decide), h06 1 (by decide), h06 2 (by decide),
              h06 3 (by decide), h06 4 (by decide), h06 5 (by decide), h06 6 (by decide)]
              using hbest_σ
          refine ⟨b5, _,
            .seq eb1 (.seq (.iteTrue hc_isL
              (.seq eb2 (.seq eb3 (.seq eb4 (.iteFalse hc_bt (.skip b4)))))) eb5),
            ⟨by omega, by omega, by omega, hbest5, by simpa [b5, h0_4] using hbest_ge,
              hsl4.imp (fun h ↦ by omega) (fun hge r hr1 hr2 hrL ↦ by
                simpa [b5, h0_4] using hge r (by omega) hr2 hrL),
              fun rL hr1 hr2 hrL rR hR1 hR2 hRR_tag ↦ by
                simp only [b5, RealRAMState.writeRegN_regR, h0_4]
                by_cases hrp : rL < p
                · exact hdone rL hr1 hrp hrL rR hR1 hR2 hRR_tag
                · exact (show rL = p by omega) ▸ hbeat_p4 rR hR1 hR2 hRR_tag,
              hAR4, hAN4, hHR4, hHN4, fun r hr ↦ by
                simp [b5, (show r ≠ 13 by intro h; subst h; omega),
                  hRN4 r (show r ≠ 14 by intro h; subst h; omega), b3, b2, b1,
                  (show r ≠ 15 by intro h; subst h; omega), hRN r hr]⟩,
            by dsimp only [variant]; omega,
            by have hcL : costB (.neq (.load 1 (.reg 15)) (.const 1)) = 4 := rfl
               dsimp only [beatCond] at hcost_bt
               dsimp only [Phi]; rw [h13_5, h14_5]; omega⟩
      · -- `R`-chord in `[mid, hi)`: skip!
        have hc_notL : evalB (.neq (.load 1 (.reg 15)) (.const 1)) b1 = false := by
          simp [evalN, b1, hAN, hisL]
        let b2 := b1.writeRegN 13 (p + 1)
        have eb2 : Exec (b := false) (.setN 13 (.add (.reg 13) (.const 1))) b1 b2 4 := by
          have hv : evalN (.add (.reg 13) (.const 1)) b1 = p + 1 := by simp [evalN, b1, p]
          dsimp only [b2]; rw [← hv]; exact .setN _ _ _
        have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
        refine ⟨b2, _, .seq eb1 (.seq (.iteFalse hc_notL (.skip b1)) eb2),
          ⟨by simp [b2]; omega, by simp [b2]; omega, by simpa [b2, b1] using hj_lt,
            hbest_σ, hbest_ge, ?_, ?_, hAR, hAN, hHR, hHN, fun r hr ↦ by
              simp [b2, b1, (show r ≠ 13 by intro h; subst h; omega),
                (show r ≠ 15 by intro h; subst h; omega), hRN r hr]⟩,
          by dsimp only [variant]; simp [b2]; omega,
          by dsimp only [Phi]; simp [b2, b1, costN]; omega⟩
        · rcases hslope_inv with h0 | hge
          · exact Or.inl (by simp [b2, b1, h0])
          · exact Or.inr fun r hr1 hr2 hrL ↦ by
              simp only [b2, b1, RealRAMState.writeRegN_regN_ne _ (by decide : (14 : Fin 32) ≠ 13),
                RealRAMState.writeRegN_regN_ne _ (by decide : (14 : Fin 32) ≠ 15),
                RealRAMState.writeRegN_regR]
              exact hge r (by simp [b2] at hr1; omega) hr2 hrL
        · intro rL hr1 hr2 hrL rR hR1 hR2 hRR_tag
          have hrp : rL < p := by
            simp only [b2, RealRAMState.writeRegN_regN_self] at hr2
            exact lt_of_le_of_ne (by omega) fun hreq ↦ hisL (by subst hreq; exact hrL)
          exact hdone rL hr1 hrp hrL rR hR1 hR2 hRR_tag
    obtain ⟨σf, tw, hew, hInvF, hguardF, htw⟩ :=
      exec_while_potential Inv variant Phi hstep i2 hInv_init
    obtain ⟨_, hp_le, _, hbestF, hgeF, _, hdoneF, hARF, hANF, hHRF, hHNF, hRNF⟩ := hInvF
    have hN11F : σf.regN 11 = hi := (hRNF 11 (by decide)).trans hhi
    have hp_end : σf.regN 13 = hi := by
      have hge : hi ≤ σf.regN 13 := by simpa [evalN, hN11F] using hguardF
      omega
    have hcost_g : 1 + costB (.nlt (.reg 13) (.reg 11)) = 4 := rfl
    have hcost_if : 1 + costB (.nle (.const 1) (.reg 12)) = 4 := rfl
    refine ⟨σf, _, .iteTrue hct (.seq hei1 (.seq hei2 hew)), hbestF, hgeF,
      by rwa [hp_end] at hdoneF, hARF, hANF, hHRF, hHNF, hRNF, ?_⟩
    dsimp only [Phi] at htw
    simp only [i2, i1, RealRAMState.writeRegN_regN_self,
      RealRAMState.writeRegN_regN_ne _ (by decide : (14 : Fin 32) ≠ 13), Nat.sub_zero] at htw
    omega

end Papers.arxiv_2206_02396
