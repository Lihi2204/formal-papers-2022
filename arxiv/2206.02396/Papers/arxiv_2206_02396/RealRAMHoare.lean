module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.RealRAMLib

/-!
# Composable Real-RAM Hoare Combinators and Running-Slope Knot Sweeps

This module provides lightweight Real-RAM (`Stmt false`) expression/statement helpers (`BExpr.req`,
`Stmt.setRMax`, `Stmt.setRMin`) together with reusable linear-time terrain knot-cursor and
running-minimum-slope sweep loops (`advanceKnotsLeLoop`, `retreatKnotsGeLoop`, `slopeScanRightLoop`,
`slopeScanLeftLoop`) shared across the visibility and approximation algorithms in this package.

## Main definitions

* `Papers.arxiv_2206_02396.BExpr.req`: exact real equality `a ≤ b ∧ b ≤ a`.
* `Papers.arxiv_2206_02396.Stmt.setRMax`, `Papers.arxiv_2206_02396.Stmt.setRMin`:
  register assignment of `max e₁ e₂` and `min e₁ e₂`.
* `Papers.arxiv_2206_02396.TerrainLoaded`: predicate asserting `T` is loaded in
  `(regN 0, arrR 0, arrR 1)`.
* `Papers.arxiv_2206_02396.advanceKnotsLeLoop`, `Papers.arxiv_2206_02396.retreatKnotsGeLoop`:
  monotone knot-cursor advance/retreat loops.
* `Papers.arxiv_2206_02396.slopeScanRightLoop`, `Papers.arxiv_2206_02396.slopeScanLeftLoop`:
  amortized `O(1)`-per-knot running-minimum-slope sweeps rightward and leftward from a reference
  point `(qx, qy)`.

## Main results

* `Papers.arxiv_2206_02396.exec_setRMax`, `Papers.arxiv_2206_02396.exec_setRMin`: exact
  Hoare rules for register max/min assignments.
* `Papers.arxiv_2206_02396.exec_advanceKnotsLeLoop`,
  `Papers.arxiv_2206_02396.exec_retreatKnotsGeLoop`: exact cursor-positioning Hoare rules.
* `Papers.arxiv_2206_02396.exec_slopeScanRightLoop`,
  `Papers.arxiv_2206_02396.exec_slopeScanLeftLoop`: exact running-minimum-slope invariants and
  telescoping potential step bounds.
-/

public section

namespace Papers.arxiv_2206_02396

/-! ## Expression & Register Helpers -/

/-- Exact real equality `a = b` expressed as `a ≤ b ∧ b ≤ a`. -/
@[expose] def BExpr.req (a b : RExpr) : BExpr :=
  .band (.rle a b) (.rle b a)

@[simp] theorem evalB_req (a b : RExpr) (σ : RealRAMState) :
    evalB (BExpr.req a b) σ = decide (evalR a σ = evalR b σ) := by
  simp only [BExpr.req, evalB_band, evalB_rle]
  by_cases h : evalR a σ = evalR b σ
  · simp [h]
  · simp only [h, decide_false]
    by_cases h1 : evalR a σ ≤ evalR b σ
    · have h2 : ¬ evalR b σ ≤ evalR a σ := fun h2 ↦ h (le_antisymm h1 h2)
      simp [h1, h2]
    · simp [h1]

@[simp] theorem costB_req (a b : RExpr) :
    costB (BExpr.req a b) = 3 + 2 * costR a + 2 * costR b := by
  simp only [BExpr.req, costB_band, costB_rle]
  omega

/-- Assign `regR r := max (evalR e₁) (evalR e₂)`. -/
@[expose] def Stmt.setRMax {b : Bool} (r : Fin 32) (e₁ e₂ : RExpr) : Stmt b :=
  .ite (.rle e₂ e₁) (.setR r e₁) (.setR r e₂)

/-- Assign `regR r := min (evalR e₁) (evalR e₂)`. -/
@[expose] def Stmt.setRMin {b : Bool} (r : Fin 32) (e₁ e₂ : RExpr) : Stmt b :=
  .ite (.rle e₁ e₂) (.setR r e₁) (.setR r e₂)

/-- Exact Hoare rule for `Stmt.setRMax`. -/
theorem exec_setRMax {b : Bool} (r : Fin 32) (e₁ e₂ : RExpr) (σ : RealRAMState) :
    ∃ t, Exec (b := b) (Stmt.setRMax r e₁ e₂) σ (σ.writeRegR r (max (evalR e₁ σ) (evalR e₂ σ))) t ∧
      t ≤ 3 + 2 * max (costR e₁) (costR e₂) + min (costR e₁) (costR e₂) := by
  by_cases h : evalR e₂ σ ≤ evalR e₁ σ
  · have hc : evalB (.rle e₂ e₁) σ = true := by simp [h]
    have hmax : max (evalR e₁ σ) (evalR e₂ σ) = evalR e₁ σ := max_eq_left h
    refine ⟨_, by rw [hmax]; exact .iteTrue hc (.setR r e₁ σ), ?_⟩
    simp only [costB_rle]; omega
  · have hc : evalB (.rle e₂ e₁) σ = false := by simp [h]
    have hmax : max (evalR e₁ σ) (evalR e₂ σ) = evalR e₂ σ := max_eq_right (not_le.mp h).le
    refine ⟨_, by rw [hmax]; exact .iteFalse hc (.setR r e₂ σ), ?_⟩
    simp only [costB_rle]; omega

/-- Exact Hoare rule for `Stmt.setRMin`. -/
theorem exec_setRMin {b : Bool} (r : Fin 32) (e₁ e₂ : RExpr) (σ : RealRAMState) :
    ∃ t, Exec (b := b) (Stmt.setRMin r e₁ e₂) σ (σ.writeRegR r (min (evalR e₁ σ) (evalR e₂ σ))) t ∧
      t ≤ 3 + 2 * max (costR e₁) (costR e₂) + min (costR e₁) (costR e₂) := by
  by_cases h : evalR e₁ σ ≤ evalR e₂ σ
  · have hc : evalB (.rle e₁ e₂) σ = true := by simp [h]
    have hmin : min (evalR e₁ σ) (evalR e₂ σ) = evalR e₁ σ := min_eq_left h
    refine ⟨_, by rw [hmin]; exact .iteTrue hc (.setR r e₁ σ), ?_⟩
    simp only [costB_rle]; omega
  · have hc : evalB (.rle e₁ e₂) σ = false := by simp [h]
    have hmin : min (evalR e₁ σ) (evalR e₂ σ) = evalR e₂ σ := min_eq_right (not_le.mp h).le
    refine ⟨_, by rw [hmin]; exact .iteFalse hc (.setR r e₂ σ), ?_⟩
    simp only [costB_rle]; omega

/-! ## Terrain-Loaded Predicate -/

/-- Predicate asserting that terrain `T` is loaded in `(regN 0, arrR 0, arrR 1)`. -/
@[expose] def TerrainLoaded (T : Terrain) (σ : RealRAMState) : Prop :=
  σ.regN 0 = T.m ∧
  (∀ i : Fin (T.m + 1), σ.arrR 0 i.val = T.xs i) ∧
  (∀ i : Fin (T.m + 1), σ.arrR 1 i.val = T.ys i)

/-! ## Monotone Knot-Cursor Advance and Retreat Loops -/

/-- Advance `regN kReg` while `regN kReg ≤ T.m ∧ T.xs[regN kReg] ≤ regR xReg`. -/
@[expose] def advanceKnotsLeLoop (kReg xReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nle (.reg kReg) (.reg 0)) (.rle (.load 0 (.reg kReg)) (.reg xReg)))
    (.setN kReg (.add (.reg kReg) (.const 1)))

/-- Retreat `regN k1Reg` while `0 < regN k1Reg ∧ regR xReg ≤ T.xs[regN k1Reg - 1]`. -/
@[expose] def retreatKnotsGeLoop (k1Reg xReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.const 0) (.reg k1Reg))
                    (.rle (.reg xReg) (.load 0 (.sub (.reg k1Reg) (.const 1)))))
    (.setN k1Reg (.sub (.reg k1Reg) (.const 1)))

/-- Exact Hoare rule for `advanceKnotsLeLoop`: advances `kReg` to the smallest knot index `≥ k₀`
with `x < T.xs k` (or `T.m + 1`), telescoping against potential `15 * (T.m + 1 - k)`. -/
theorem exec_advanceKnotsLeLoop (T : Terrain) (kReg xReg : Fin 32) (hk0 : kReg ≠ 0)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) (hk_le : σ₀.regN kReg ≤ T.m + 1)
    (hprev : ∀ r : Fin (T.m + 1), r.val < σ₀.regN kReg → T.xs r ≤ σ₀.regR xReg) :
    let x := σ₀.regR xReg
    ∃ σ' t, Exec (advanceKnotsLeLoop kReg xReg) σ₀ σ' t ∧
      σ₀.regN kReg ≤ σ'.regN kReg ∧ σ'.regN kReg ≤ T.m + 1 ∧
      (∀ r : Fin (T.m + 1), r.val < σ'.regN kReg → T.xs r ≤ x) ∧
      (∀ r : Fin (T.m + 1), σ'.regN kReg ≤ r.val → x < T.xs r) ∧
      (∀ r : Fin 32, r ≠ kReg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 15 * (T.m + 1 - σ'.regN kReg) ≤ 15 * (T.m + 1 - σ₀.regN kReg) + 9 := by
  intro x
  obtain ⟨hm, hxs, _⟩ := hT
  let Inv : RealRAMState → Prop := fun σ ↦
    σ₀.regN kReg ≤ σ.regN kReg ∧ σ.regN kReg ≤ T.m + 1 ∧
    (∀ r : Fin (T.m + 1), r.val < σ.regN kReg → T.xs r ≤ x) ∧
    (∀ r : Fin 32, r ≠ kReg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nle (.reg kReg) (.reg 0)) (.rle (.load 0 (.reg kReg)) (.reg xReg)))
      (body := .setN kReg (.add (.reg kReg) (.const 1)))
      Inv (fun σ ↦ T.m + 1 - σ.regN kReg) (fun σ ↦ 15 * (T.m + 1 - σ.regN kReg))
      (fun σ hI hct ↦ by
        obtain ⟨hlo, hhi, hall, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have h0 : σ.regN 0 = T.m := by rw [hregN 0 hk0.symm, hm]
        have hxσ : σ.regR xReg = x := by rw [hregR]
        have hcond : σ.regN kReg ≤ T.m ∧ σ.arrR 0 (σ.regN kReg) ≤ x := by
          simpa [evalN, evalR, h0, hxσ] using hct
        let k := σ.regN kReg
        let kf : Fin (T.m + 1) := ⟨k, by omega⟩
        have hxk : T.xs kf ≤ x := by rw [← hxs kf, ← hAR]; exact hcond.2
        let σ₁ := σ.writeRegN kReg (k + 1)
        refine ⟨σ₁, 4, by dsimp only [σ₁]; exact .setN _ _ _,
          ⟨by simp [σ₁]; omega, by simp [σ₁]; omega, ?_,
            fun r hr ↦ by simp [σ₁, hr, hregN r hr], hregR, hAR, hHR, hAN, hHN⟩,
          by simp [σ₁]; omega, ?_⟩
        · intro r hr
          simp only [σ₁, RealRAMState.writeRegN_regN_self] at hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact hall r hlt
          · have : r = kf := Fin.ext heq
            subst this; exact hxk
        · have hc : costB (.band (.nle (.reg kReg) (.reg 0))
              (.rle (.load 0 (.reg kReg)) (.reg xReg))) = 8 := rfl
          simp only [σ₁, RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hk_le, hprev, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hlo, hhi, hall, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
  have hgt : ∀ r : Fin (T.m + 1), σ'.regN kReg ≤ r.val → x < T.xs r := by
    intro r hr
    have h0 : σ'.regN 0 = T.m := by rw [hregN 0 hk0.symm, hm]
    have hxσ : σ'.regR xReg = x := by rw [hregR]
    have hnot : ¬ (σ'.regN kReg ≤ T.m ∧ σ'.arrR 0 (σ'.regN kReg) ≤ x) := by
      simpa [evalN, evalR, h0, hxσ] using hcf
    have hle_m : σ'.regN kReg ≤ T.m := by omega
    have hgt0 : x < T.xs ⟨σ'.regN kReg, by omega⟩ := by
      have h1 : ¬ σ'.arrR 0 (σ'.regN kReg) ≤ x := fun h ↦ hnot ⟨hle_m, h⟩
      rw [hAR, hxs ⟨σ'.regN kReg, by omega⟩] at h1
      exact not_le.mp h1
    exact hgt0.trans_le (T.hxs.monotone (show (⟨σ'.regN kReg, by omega⟩ : Fin (T.m + 1)) ≤
      r from hr))
  have hc : costB (.band (.nle (.reg kReg) (.reg 0))
      (.rle (.load 0 (.reg kReg)) (.reg xReg))) = 8 := rfl
  exact ⟨σ', t, he, hlo, hhi, hall, hgt, hregN, hregR, hAR, hHR, hAN, hHN, by omega⟩

/-- Exact Hoare rule for `retreatKnotsGeLoop`: retreats `k1Reg` to the largest index `≤ k1₀`
whose predecessor `< x` (or `0`), telescoping against potential `16 * k1`. -/
theorem exec_retreatKnotsGeLoop (T : Terrain) (k1Reg xReg : Fin 32)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀) (hk_le : σ₀.regN k1Reg ≤ T.m + 1)
    (hprev : ∀ r : Fin (T.m + 1), σ₀.regN k1Reg ≤ r.val → σ₀.regR xReg ≤ T.xs r) :
    let x := σ₀.regR xReg
    ∃ σ' t, Exec (retreatKnotsGeLoop k1Reg xReg) σ₀ σ' t ∧
      σ'.regN k1Reg ≤ σ₀.regN k1Reg ∧
      (∀ r : Fin (T.m + 1), σ'.regN k1Reg ≤ r.val → x ≤ T.xs r) ∧
      (∀ r : Fin (T.m + 1), r.val < σ'.regN k1Reg → T.xs r < x) ∧
      (∀ r : Fin 32, r ≠ k1Reg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 16 * σ'.regN k1Reg ≤ 16 * σ₀.regN k1Reg + 11 := by
  intro x
  obtain ⟨_, hxs, _⟩ := hT
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN k1Reg ≤ σ₀.regN k1Reg ∧
    (∀ r : Fin (T.m + 1), σ.regN k1Reg ≤ r.val → x ≤ T.xs r) ∧
    (∀ r : Fin 32, r ≠ k1Reg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.const 0) (.reg k1Reg))
                  (.rle (.reg xReg) (.load 0 (.sub (.reg k1Reg) (.const 1)))))
      (body := .setN k1Reg (.sub (.reg k1Reg) (.const 1)))
      Inv (fun σ ↦ σ.regN k1Reg) (fun σ ↦ 16 * σ.regN k1Reg)
      (fun σ hI hct ↦ by
        obtain ⟨hle, hall, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have hxσ : σ.regR xReg = x := by rw [hregR]
        have hcond : 0 < σ.regN k1Reg ∧ x ≤ σ.arrR 0 (σ.regN k1Reg - 1) := by
          simp only [evalB_band, evalB_nlt, evalB_rle, evalN, evalR, hxσ, Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let k1 := σ.regN k1Reg
        let kf : Fin (T.m + 1) := ⟨k1 - 1, by omega⟩
        have hxk : x ≤ T.xs kf := by rw [← hxs kf, ← hAR]; exact hcond.2
        let σ₁ := σ.writeRegN k1Reg (k1 - 1)
        refine ⟨σ₁, 4, by dsimp only [σ₁]; exact .setN _ _ _,
          ⟨by simp [σ₁]; omega, ?_, fun r hr ↦ by simp [σ₁, hr, hregN r hr],
            hregR, hAR, hHR, hAN, hHN⟩,
          by simp [σ₁]; omega, ?_⟩
        · intro r hr
          simp only [σ₁, RealRAMState.writeRegN_regN_self] at hr
          by_cases heq : r.val = k1 - 1
          · have : r = kf := Fin.ext heq
            subst this; exact hxk
          · exact hall r (by omega)
        · have hc : costB (.band (.nlt (.const 0) (.reg k1Reg))
              (.rle (.reg xReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))) = 10 := rfl
          simp only [σ₁, RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hprev, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hle, hall, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
  have hlt : ∀ r : Fin (T.m + 1), r.val < σ'.regN k1Reg → T.xs r < x := by
    intro r hr
    have hpos : 0 < σ'.regN k1Reg := by omega
    have hxσ : σ'.regR xReg = x := by rw [hregR]
    have hnot : ¬ (0 < σ'.regN k1Reg ∧ x ≤ σ'.arrR 0 (σ'.regN k1Reg - 1)) := by
      intro ⟨h1, h2⟩; simp [evalN, evalR, hxσ, h1, h2] at hcf
    have hlt0 : T.xs ⟨σ'.regN k1Reg - 1, by omega⟩ < x := by
      have h1 : ¬ x ≤ σ'.arrR 0 (σ'.regN k1Reg - 1) := fun h ↦ hnot ⟨hpos, h⟩
      rw [hAR, hxs ⟨σ'.regN k1Reg - 1, by omega⟩] at h1
      exact not_le.mp h1
    exact (T.hxs.monotone (show r ≤ (⟨σ'.regN k1Reg - 1, by omega⟩ : Fin (T.m + 1)) by
      change r.val ≤ σ'.regN k1Reg - 1; omega)).trans_lt hlt0
  have hc : costB (.band (.nlt (.const 0) (.reg k1Reg))
      (.rle (.reg xReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))) = 10 := rfl
  exact ⟨σ', t, he, hle, hall, hlt, hregN, hregR, hAR, hHR, hAN, hHN, by omega⟩

/-! ## Running-Minimum-Slope Knot Sweeps (Rightward and Leftward) -/

/-- Advance knot cursor `kReg` rightward while `kReg ≤ T.m ∧ T.xs[kReg] < regR targetReg`,
updating `(regN hasReg, regR minReg)` with the minimum of `(T.ys r - qy) / (T.xs r - qx)` over
all scanned knots. Uses scratch real register `tmpReg`. -/
@[expose] def slopeScanRightLoop (kReg hasReg : Fin 32)
    (qxReg qyReg targetReg minReg tmpReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nle (.reg kReg) (.reg 0)) (.rlt (.load 0 (.reg kReg)) (.reg targetReg)))
    (seqList [
      .setR tmpReg (.div (.sub (.load 1 (.reg kReg)) (.reg qyReg))
                         (.sub (.load 0 (.reg kReg)) (.reg qxReg))),
      .ite (.neq (.reg hasReg) (.const 0))
        (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
        (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))),
      .setN kReg (.add (.reg kReg) (.const 1))
    ])

/-- Retreat knot cursor `k1Reg` leftward while `0 < k1Reg ∧ regR targetReg < T.xs[k1Reg - 1]`,
updating `(regN hasReg, regR minReg)` with the minimum of `(T.ys r - qy) / (qx - T.xs r)` over
all scanned knots. Uses scratch real register `tmpReg`. -/
@[expose] def slopeScanLeftLoop (k1Reg hasReg : Fin 32)
    (qxReg qyReg targetReg minReg tmpReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.const 0) (.reg k1Reg))
                    (.rlt (.reg targetReg) (.load 0 (.sub (.reg k1Reg) (.const 1)))))
    (seqList [
      .setR tmpReg (.div (.sub (.load 1 (.sub (.reg k1Reg) (.const 1))) (.reg qyReg))
                         (.sub (.reg qxReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))),
      .ite (.neq (.reg hasReg) (.const 0))
        (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
        (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))),
      .setN k1Reg (.sub (.reg k1Reg) (.const 1))
    ])

/-- Exact Hoare rule for `slopeScanRightLoop`: folds all knots `r ∈ [k₀, k')` with
`T.xs r < target` into the running minimum slope `(hasReg, minReg)`, telescoping against
potential `35 * (T.m + 1 - k)`. -/
theorem exec_slopeScanRightLoop (T : Terrain) (kReg hasReg : Fin 32)
    (qxReg qyReg targetReg minReg tmpReg : Fin 32)
    (hk0 : kReg ≠ 0) (hh0 : hasReg ≠ 0) (hkh : kReg ≠ hasReg)
    (hqx_m : qxReg ≠ minReg) (hqx_t : qxReg ≠ tmpReg)
    (hqy_m : qyReg ≠ minReg) (hqy_t : qyReg ≠ tmpReg)
    (htg_m : targetReg ≠ minReg) (htg_t : targetReg ≠ tmpReg)
    (hmt : minReg ≠ tmpReg)
    (kStart : ℕ) (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hk_ge : kStart ≤ σ₀.regN kReg) (hk_le : σ₀.regN kReg ≤ T.m + 1)
    (hz₀ : σ₀.regN kReg = kStart → σ₀.regN hasReg = 0)
    (hp₀ : kStart < σ₀.regN kReg → σ₀.regN hasReg = 1 ∧
      (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ₀.regN kReg →
        σ₀.regR minReg ≤ (T.ys r - σ₀.regR qyReg) / (T.xs r - σ₀.regR qxReg)) ∧
      (∃ r : Fin (T.m + 1), kStart ≤ r.val ∧ r.val < σ₀.regN kReg ∧
        σ₀.regR minReg = (T.ys r - σ₀.regR qyReg) / (T.xs r - σ₀.regR qxReg)))
    (hlt₀ : ∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ₀.regN kReg →
      T.xs r < σ₀.regR targetReg) :
    let qx := σ₀.regR qxReg
    let qy := σ₀.regR qyReg
    let tgt := σ₀.regR targetReg
    ∃ σ' t, Exec (slopeScanRightLoop kReg hasReg qxReg qyReg targetReg minReg tmpReg) σ₀ σ' t ∧
      σ₀.regN kReg ≤ σ'.regN kReg ∧ σ'.regN kReg ≤ T.m + 1 ∧
      (σ'.regN kReg = kStart → σ'.regN hasReg = 0) ∧
      (kStart < σ'.regN kReg → σ'.regN hasReg = 1 ∧
        (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ'.regN kReg →
          σ'.regR minReg ≤ (T.ys r - qy) / (T.xs r - qx)) ∧
        (∃ r : Fin (T.m + 1), kStart ≤ r.val ∧ r.val < σ'.regN kReg ∧
          σ'.regR minReg = (T.ys r - qy) / (T.xs r - qx))) ∧
      (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ'.regN kReg → T.xs r < tgt) ∧
      (∀ r : Fin (T.m + 1), σ'.regN kReg ≤ r.val → tgt ≤ T.xs r) ∧
      (∀ r : Fin 32, r ≠ kReg → r ≠ hasReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 35 * (T.m + 1 - σ'.regN kReg) ≤ 35 * (T.m + 1 - σ₀.regN kReg) + 9 := by
  intro qx qy tgt
  obtain ⟨hm, hxs, hys⟩ := hT
  let Inv : RealRAMState → Prop := fun σ ↦
    σ₀.regN kReg ≤ σ.regN kReg ∧ σ.regN kReg ≤ T.m + 1 ∧
    (σ.regN kReg = kStart → σ.regN hasReg = 0) ∧
    (kStart < σ.regN kReg → σ.regN hasReg = 1 ∧
      (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ.regN kReg →
        σ.regR minReg ≤ (T.ys r - qy) / (T.xs r - qx)) ∧
      (∃ r : Fin (T.m + 1), kStart ≤ r.val ∧ r.val < σ.regN kReg ∧
        σ.regR minReg = (T.ys r - qy) / (T.xs r - qx))) ∧
    (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < σ.regN kReg → T.xs r < tgt) ∧
    (∀ r : Fin 32, r ≠ kReg → r ≠ hasReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential
      (c := .band (.nle (.reg kReg) (.reg 0)) (.rlt (.load 0 (.reg kReg)) (.reg targetReg)))
      (body := seqList [
        .setR tmpReg (.div (.sub (.load 1 (.reg kReg)) (.reg qyReg))
                           (.sub (.load 0 (.reg kReg)) (.reg qxReg))),
        .ite (.neq (.reg hasReg) (.const 0))
          (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
          (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))),
        .setN kReg (.add (.reg kReg) (.const 1))
      ])
      Inv (fun σ ↦ T.m + 1 - σ.regN kReg) (fun σ ↦ 35 * (T.m + 1 - σ.regN kReg))
      (fun σ hI hct ↦ by
        obtain ⟨hlo, hhi, hz, hp, hlt, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have h0 : σ.regN 0 = T.m := by rw [hregN 0 hk0.symm hh0.symm, hm]
        have htg : σ.regR targetReg = tgt := hregR targetReg htg_m htg_t
        have hcond : σ.regN kReg ≤ T.m ∧ σ.arrR 0 (σ.regN kReg) < tgt := by
          simpa [evalN, evalR, h0, htg] using hct
        let k := σ.regN kReg
        let kf : Fin (T.m + 1) := ⟨k, by omega⟩
        have hxk : σ.arrR 0 k = T.xs kf := by rw [hAR]; exact hxs kf
        have hyk : σ.arrR 1 k = T.ys kf := by rw [hAR]; exact hys kf
        have hxk_lt : T.xs kf < tgt := by rw [← hxk]; exact hcond.2
        let sl := (T.ys kf - qy) / (T.xs kf - qx)
        let s1 := σ.writeRegR tmpReg sl
        have e1 : Exec (b := false)
            (.setR tmpReg (.div (.sub (.load 1 (.reg kReg)) (.reg qyReg))
                                (.sub (.load 0 (.reg kReg)) (.reg qxReg)))) σ s1 10 := by
          have hv : evalR (.div (.sub (.load 1 (.reg kReg)) (.reg qyReg))
              (.sub (.load 0 (.reg kReg)) (.reg qxReg))) σ = sl := by
            simp only [evalR, evalN, hregR qxReg hqx_m hqx_t, hregR qyReg hqy_m hqy_t,
              qx, qy, sl]
            rw [← hxk, ← hyk]
          dsimp only [s1]; rw [← hv]; exact .setR _ _ _
        have hupd : ∃ s2 tu,
            Exec (b := false)
              (.ite (.neq (.reg hasReg) (.const 0))
                (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
                (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))))
              s1 s2 tu ∧ tu ≤ 10 ∧
            s2.regN kReg = k ∧ s2.regN hasReg = 1 ∧
            (∀ r : Fin (T.m + 1), kStart ≤ r.val → r.val < k + 1 →
              s2.regR minReg ≤ (T.ys r - qy) / (T.xs r - qx)) ∧
            (∃ r : Fin (T.m + 1), kStart ≤ r.val ∧ r.val < k + 1 ∧
              s2.regR minReg = (T.ys r - qy) / (T.xs r - qx)) ∧
            (∀ r : Fin 32, r ≠ kReg → r ≠ hasReg → s2.regN r = σ₀.regN r) ∧
            (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → s2.regR r = σ₀.regR r) ∧
            s2.arrR = σ₀.arrR ∧ s2.highR = σ₀.highR ∧ s2.arrN = σ₀.arrN ∧ s2.highN = σ₀.highN := by
          by_cases hk_eq : k = kStart
          · have hh : s1.regN hasReg = 0 := hz hk_eq
            have hct_u : evalB (.neq (.reg hasReg) (.const 0)) s1 = true := by
              simp [evalN, hh]
            let s2 := (s1.writeRegR minReg sl).writeRegN hasReg 1
            have ea : Exec (b := false) (.setR minReg (.reg tmpReg)) s1
                (s1.writeRegR minReg sl) 2 := by
              have hv : evalR (.reg tmpReg) s1 = sl := by simp [evalR, s1]
              rw [← hv]; exact .setR _ _ _
            have eb : Exec (b := false) (.setN hasReg (.const 1)) (s1.writeRegR minReg sl) s2 2 :=
              .setN _ _ _
            refine ⟨s2, _, .iteTrue hct_u (.seq ea eb), by simp [costN],
              by simp [s2, s1, hkh, k], by simp [s2], ?_, ?_,
              fun r hr1 hr2 ↦ by simp [s2, s1, hr2, hregN r hr1 hr2],
              fun r hr1 hr2 ↦ by simp [s2, s1, hr1, hr2, hregR r hr1 hr2], hAR, hHR, hAN, hHN⟩
            · intro r hr1 hr2
              have : r = kf := Fin.ext (by change r.val = k; omega)
              subst this; simp [s2, sl]
            · exact ⟨kf, by change kStart ≤ k; omega, Nat.lt_succ_self k, by simp [s2, sl]⟩
          · have hk_gt : kStart < k := by omega
            obtain ⟨hh1, hmin_le, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hp hk_gt
            have hcf_u : evalB (.neq (.reg hasReg) (.const 0)) s1 = false := by
              simp [evalN, s1, hh1]
            by_cases hlt_sl : sl < σ.regR minReg
            · have hct2 : evalB (.rlt (.reg tmpReg) (.reg minReg)) s1 = true := by
                simp [evalR, s1, hmt, hlt_sl]
              let s2 := s1.writeRegR minReg sl
              have ea : Exec (b := false) (.setR minReg (.reg tmpReg)) s1 s2 2 := by
                have hv : evalR (.reg tmpReg) s1 = sl := by simp [evalR, s1]
                dsimp only [s2]; rw [← hv]; exact .setR _ _ _
              refine ⟨s2, _, .iteFalse hcf_u (.iteTrue hct2 ea), by simp [costN, costR],
                by simp [s2, s1, k], by simp [s2, s1, hh1], ?_, ?_,
                hregN, fun r hr1 hr2 ↦ by simp [s2, s1, hr1, hr2, hregR r hr1 hr2],
                hAR, hHR, hAN, hHN⟩
              · intro r hr1 hr2
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt' | heq'
                · simp only [s2, RealRAMState.writeRegR_regR_self]
                  exact hlt_sl.le.trans (hmin_le r hr1 hlt')
                · have : r = kf := Fin.ext heq'
                  subst this; simp [s2, sl]
              · exact ⟨kf, by change kStart ≤ k; omega, Nat.lt_succ_self k, by simp [s2, sl]⟩
            · have hcf2 : evalB (.rlt (.reg tmpReg) (.reg minReg)) s1 = false := by
                simp [evalR, s1, hmt, hlt_sl]
              refine ⟨s1, _, .iteFalse hcf_u (.iteFalse hcf2 (.skip s1)),
                by simp [costN, costR],
                by simp [s1, k], by simp [s1, hh1], ?_, ?_,
                hregN, fun r hr1 hr2 ↦ by simp [s1, hr2, hregR r hr1 hr2], hAR, hHR, hAN, hHN⟩
              · intro r hr1 hr2
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt' | heq'
                · simp only [s1, RealRAMState.writeRegR_regR_ne _ hmt]
                  exact hmin_le r hr1 hlt'
                · have : r = kf := Fin.ext heq'
                  subst this
                  simp only [s1, RealRAMState.writeRegR_regR_ne _ hmt]
                  exact not_lt.mp hlt_sl
              · exact ⟨r0, hr01, Nat.lt_succ_of_lt hr02, by simp [s1, hmt, hr0_eq]⟩
        obtain ⟨s2, tu, eu, htu, hk2, hh2, hmin2, hex2, hN2, hR2, hAR2, hHR2, hAN2, hHN2⟩ := hupd
        let s3 := s2.writeRegN kReg (k + 1)
        have e3 : Exec (b := false) (.setN kReg (.add (.reg kReg) (.const 1))) s2 s3 4 := by
          have hv : evalN (.add (.reg kReg) (.const 1)) s2 = k + 1 := by simp [evalN, hk2]
          dsimp only [s3]; rw [← hv]; exact .setN _ _ _
        refine ⟨s3, _, .seq e1 (.seq eu e3),
          ⟨by simp [s3]; omega, by simp [s3]; omega,
            fun h ↦ by simp [s3] at h; omega,
            fun _ ↦ ⟨by simp [s3, hkh.symm, hh2], by simpa [s3] using hmin2,
              by simpa [s3] using hex2⟩,
            fun r hr1 hr2 ↦ by
              simp only [s3, RealRAMState.writeRegN_regN_self] at hr2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt' | heq'
              · exact hlt r hr1 hlt'
              · have : r = kf := Fin.ext heq'
                subst this; exact hxk_lt,
            fun r hr1 hr2 ↦ by simp [s3, hr1, hN2 r hr1 hr2], hR2, hAR2, hHR2, hAN2, hHN2⟩,
          by simp [s3]; omega, ?_⟩
        have hc : costB (.band (.nle (.reg kReg) (.reg 0))
            (.rlt (.load 0 (.reg kReg)) (.reg targetReg))) = 8 := rfl
        simp only [s3, RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hk_le, hz₀, hp₀, hlt₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        rfl, rfl, rfl, rfl⟩
  obtain ⟨hlo, hhi, hz, hp, hlt, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
  have hge : ∀ r : Fin (T.m + 1), σ'.regN kReg ≤ r.val → tgt ≤ T.xs r := by
    intro r hr
    have h0 : σ'.regN 0 = T.m := by rw [hregN 0 hk0.symm hh0.symm, hm]
    have htg : σ'.regR targetReg = tgt := hregR targetReg htg_m htg_t
    have hnot : ¬ (σ'.regN kReg ≤ T.m ∧ σ'.arrR 0 (σ'.regN kReg) < tgt) := by
      simpa [evalN, evalR, h0, htg] using hcf
    have hle_m : σ'.regN kReg ≤ T.m := by omega
    have hge0 : tgt ≤ T.xs ⟨σ'.regN kReg, by omega⟩ := by
      have h1 : ¬ σ'.arrR 0 (σ'.regN kReg) < tgt := fun h ↦ hnot ⟨hle_m, h⟩
      rw [hAR, hxs ⟨σ'.regN kReg, by omega⟩] at h1
      exact not_lt.mp h1
    exact hge0.trans (T.hxs.monotone (show (⟨σ'.regN kReg, by omega⟩ : Fin (T.m + 1)) ≤ r from hr))
  have hc : costB (.band (.nle (.reg kReg) (.reg 0))
      (.rlt (.load 0 (.reg kReg)) (.reg targetReg))) = 8 := rfl
  exact ⟨σ', t, he, hlo, hhi, hz, hp, hlt, hge, hregN, hregR, hAR, hHR, hAN, hHN, by omega⟩

/-- Exact Hoare rule for `slopeScanLeftLoop`: folds all knots `r ∈ [k1', k1Start)` with
`target < T.xs r` into the running minimum slope `(hasReg, minReg)`, telescoping against
potential `40 * k1`. -/
theorem exec_slopeScanLeftLoop (T : Terrain) (k1Reg hasReg : Fin 32)
    (qxReg qyReg targetReg minReg tmpReg : Fin 32)
    (hkh : k1Reg ≠ hasReg)
    (hqx_m : qxReg ≠ minReg) (hqx_t : qxReg ≠ tmpReg)
    (hqy_m : qyReg ≠ minReg) (hqy_t : qyReg ≠ tmpReg)
    (htg_m : targetReg ≠ minReg) (htg_t : targetReg ≠ tmpReg)
    (hmt : minReg ≠ tmpReg)
    (k1Start : ℕ) (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hk_le_start : σ₀.regN k1Reg ≤ k1Start) (hstart_le : k1Start ≤ T.m + 1)
    (hz₀ : σ₀.regN k1Reg = k1Start → σ₀.regN hasReg = 0)
    (hp₀ : σ₀.regN k1Reg < k1Start → σ₀.regN hasReg = 1 ∧
      (∀ r : Fin (T.m + 1), σ₀.regN k1Reg ≤ r.val → r.val < k1Start →
        σ₀.regR minReg ≤ (T.ys r - σ₀.regR qyReg) / (σ₀.regR qxReg - T.xs r)) ∧
      (∃ r : Fin (T.m + 1), σ₀.regN k1Reg ≤ r.val ∧ r.val < k1Start ∧
        σ₀.regR minReg = (T.ys r - σ₀.regR qyReg) / (σ₀.regR qxReg - T.xs r)))
    (hgt₀ : ∀ r : Fin (T.m + 1), σ₀.regN k1Reg ≤ r.val → r.val < k1Start →
      σ₀.regR targetReg < T.xs r) :
    let qx := σ₀.regR qxReg
    let qy := σ₀.regR qyReg
    let tgt := σ₀.regR targetReg
    ∃ σ' t, Exec (slopeScanLeftLoop k1Reg hasReg qxReg qyReg targetReg minReg tmpReg) σ₀ σ' t ∧
      σ'.regN k1Reg ≤ σ₀.regN k1Reg ∧
      (σ'.regN k1Reg = k1Start → σ'.regN hasReg = 0) ∧
      (σ'.regN k1Reg < k1Start → σ'.regN hasReg = 1 ∧
        (∀ r : Fin (T.m + 1), σ'.regN k1Reg ≤ r.val → r.val < k1Start →
          σ'.regR minReg ≤ (T.ys r - qy) / (qx - T.xs r)) ∧
        (∃ r : Fin (T.m + 1), σ'.regN k1Reg ≤ r.val ∧ r.val < k1Start ∧
          σ'.regR minReg = (T.ys r - qy) / (qx - T.xs r))) ∧
      (∀ r : Fin (T.m + 1), σ'.regN k1Reg ≤ r.val → r.val < k1Start → tgt < T.xs r) ∧
      (∀ r : Fin (T.m + 1), r.val < σ'.regN k1Reg → T.xs r ≤ tgt) ∧
      (∀ r : Fin 32, r ≠ k1Reg → r ≠ hasReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 40 * σ'.regN k1Reg ≤ 40 * σ₀.regN k1Reg + 11 := by
  intro qx qy tgt
  obtain ⟨_, hxs, hys⟩ := hT
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN k1Reg ≤ σ₀.regN k1Reg ∧
    (σ.regN k1Reg = k1Start → σ.regN hasReg = 0) ∧
    (σ.regN k1Reg < k1Start → σ.regN hasReg = 1 ∧
      (∀ r : Fin (T.m + 1), σ.regN k1Reg ≤ r.val → r.val < k1Start →
        σ.regR minReg ≤ (T.ys r - qy) / (qx - T.xs r)) ∧
      (∃ r : Fin (T.m + 1), σ.regN k1Reg ≤ r.val ∧ r.val < k1Start ∧
        σ.regR minReg = (T.ys r - qy) / (qx - T.xs r))) ∧
    (∀ r : Fin (T.m + 1), σ.regN k1Reg ≤ r.val → r.val < k1Start → tgt < T.xs r) ∧
    (∀ r : Fin 32, r ≠ k1Reg → r ≠ hasReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential
      (c := .band (.nlt (.const 0) (.reg k1Reg))
                  (.rlt (.reg targetReg) (.load 0 (.sub (.reg k1Reg) (.const 1)))))
      (body := seqList [
        .setR tmpReg (.div (.sub (.load 1 (.sub (.reg k1Reg) (.const 1))) (.reg qyReg))
                           (.sub (.reg qxReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))),
        .ite (.neq (.reg hasReg) (.const 0))
          (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
          (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))),
        .setN k1Reg (.sub (.reg k1Reg) (.const 1))
      ])
      Inv (fun σ ↦ σ.regN k1Reg) (fun σ ↦ 40 * σ.regN k1Reg)
      (fun σ hI hct ↦ by
        obtain ⟨hle, hz, hp, hgt, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
        have htg : σ.regR targetReg = tgt := hregR targetReg htg_m htg_t
        have hcond : 0 < σ.regN k1Reg ∧ tgt < σ.arrR 0 (σ.regN k1Reg - 1) := by
          simp only [evalB_band, evalB_nlt, evalB_rlt, evalN, evalR, htg, Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let k1 := σ.regN k1Reg
        let kf : Fin (T.m + 1) := ⟨k1 - 1, by omega⟩
        have hxk : σ.arrR 0 (k1 - 1) = T.xs kf := by rw [hAR]; exact hxs kf
        have hyk : σ.arrR 1 (k1 - 1) = T.ys kf := by rw [hAR]; exact hys kf
        have hxk_gt : tgt < T.xs kf := by rw [← hxk]; exact hcond.2
        let sl := (T.ys kf - qy) / (qx - T.xs kf)
        let s1 := σ.writeRegR tmpReg sl
        have e1 : Exec (b := false)
            (.setR tmpReg (.div (.sub (.load 1 (.sub (.reg k1Reg) (.const 1))) (.reg qyReg))
                                (.sub (.reg qxReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))))
            σ s1 14 := by
          have hv : evalR (.div (.sub (.load 1 (.sub (.reg k1Reg) (.const 1))) (.reg qyReg))
              (.sub (.reg qxReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))) σ = sl := by
            simp only [evalR, evalN, hregR qxReg hqx_m hqx_t, hregR qyReg hqy_m hqy_t, qx, qy, sl]
            rw [← hxk, ← hyk]
          dsimp only [s1]; rw [← hv]; exact .setR _ _ _
        have hupd : ∃ s2 tu,
            Exec (b := false)
              (.ite (.neq (.reg hasReg) (.const 0))
                (seqList [.setR minReg (.reg tmpReg), .setN hasReg (.const 1)])
                (Stmt.ifThen (.rlt (.reg tmpReg) (.reg minReg)) (.setR minReg (.reg tmpReg))))
              s1 s2 tu ∧ tu ≤ 10 ∧
            s2.regN k1Reg = k1 ∧ s2.regN hasReg = 1 ∧
            (∀ r : Fin (T.m + 1), k1 - 1 ≤ r.val → r.val < k1Start →
              s2.regR minReg ≤ (T.ys r - qy) / (qx - T.xs r)) ∧
            (∃ r : Fin (T.m + 1), k1 - 1 ≤ r.val ∧ r.val < k1Start ∧
              s2.regR minReg = (T.ys r - qy) / (qx - T.xs r)) ∧
            (∀ r : Fin 32, r ≠ k1Reg → r ≠ hasReg → s2.regN r = σ₀.regN r) ∧
            (∀ r : Fin 32, r ≠ minReg → r ≠ tmpReg → s2.regR r = σ₀.regR r) ∧
            s2.arrR = σ₀.arrR ∧ s2.highR = σ₀.highR ∧ s2.arrN = σ₀.arrN ∧ s2.highN = σ₀.highN := by
          by_cases hk_eq : k1 = k1Start
          · have hh : s1.regN hasReg = 0 := hz hk_eq
            have hct_u : evalB (.neq (.reg hasReg) (.const 0)) s1 = true := by
              simp [evalN, hh]
            let s2 := (s1.writeRegR minReg sl).writeRegN hasReg 1
            have ea : Exec (b := false) (.setR minReg (.reg tmpReg)) s1
                (s1.writeRegR minReg sl) 2 := by
              have hv : evalR (.reg tmpReg) s1 = sl := by simp [evalR, s1]
              rw [← hv]; exact .setR _ _ _
            have eb : Exec (b := false) (.setN hasReg (.const 1)) (s1.writeRegR minReg sl) s2 2 :=
              .setN _ _ _
            refine ⟨s2, _, .iteTrue hct_u (.seq ea eb), by simp [costN],
              by simp [s2, s1, hkh, k1], by simp [s2], ?_, ?_,
              fun r hr1 hr2 ↦ by simp [s2, s1, hr2, hregN r hr1 hr2],
              fun r hr1 hr2 ↦ by simp [s2, s1, hr1, hr2, hregR r hr1 hr2], hAR, hHR, hAN, hHN⟩
            · intro r hr1 hr2
              have : r = kf := Fin.ext (by change r.val = k1 - 1; omega)
              subst this; simp [s2, sl]
            · exact ⟨kf, le_refl _, by change k1 - 1 < k1Start; omega, by simp [s2, sl]⟩
          · have hk_lt : k1 < k1Start := by omega
            obtain ⟨hh1, hmin_le, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hp hk_lt
            have hcf_u : evalB (.neq (.reg hasReg) (.const 0)) s1 = false := by
              simp [evalN, s1, hh1]
            by_cases hlt_sl : sl < σ.regR minReg
            · have hct2 : evalB (.rlt (.reg tmpReg) (.reg minReg)) s1 = true := by
                simp [evalR, s1, hmt, hlt_sl]
              let s2 := s1.writeRegR minReg sl
              have ea : Exec (b := false) (.setR minReg (.reg tmpReg)) s1 s2 2 := by
                have hv : evalR (.reg tmpReg) s1 = sl := by simp [evalR, s1]
                dsimp only [s2]; rw [← hv]; exact .setR _ _ _
              refine ⟨s2, _, .iteFalse hcf_u (.iteTrue hct2 ea), by simp [costN, costR],
                by simp [s2, s1, k1], by simp [s2, s1, hh1], ?_, ?_,
                hregN, fun r hr1 hr2 ↦ by simp [s2, s1, hr1, hr2, hregR r hr1 hr2],
                hAR, hHR, hAN, hHN⟩
              · intro r hr1 hr2
                by_cases heq' : r.val = k1 - 1
                · have : r = kf := Fin.ext heq'
                  subst this; simp [s2, sl]
                · simp only [s2, RealRAMState.writeRegR_regR_self]
                  exact hlt_sl.le.trans (hmin_le r (by omega) hr2)
              · exact ⟨kf, le_refl _, by change k1 - 1 < k1Start; omega, by simp [s2, sl]⟩
            · have hcf2 : evalB (.rlt (.reg tmpReg) (.reg minReg)) s1 = false := by
                simp [evalR, s1, hmt, hlt_sl]
              refine ⟨s1, _, .iteFalse hcf_u (.iteFalse hcf2 (.skip s1)),
                by simp [costN, costR],
                by simp [s1, k1], by simp [s1, hh1], ?_, ?_,
                hregN, fun r hr1 hr2 ↦ by simp [s1, hr2, hregR r hr1 hr2], hAR, hHR, hAN, hHN⟩
              · intro r hr1 hr2
                by_cases heq' : r.val = k1 - 1
                · have : r = kf := Fin.ext heq'
                  subst this
                  simp only [s1, RealRAMState.writeRegR_regR_ne _ hmt]
                  exact not_lt.mp hlt_sl
                · simp only [s1, RealRAMState.writeRegR_regR_ne _ hmt]
                  exact hmin_le r (by omega) hr2
              · exact ⟨r0, by omega, hr02, by simp [s1, hmt, hr0_eq]⟩
        obtain ⟨s2, tu, eu, htu, hk2, hh2, hmin2, hex2, hN2, hR2, hAR2, hHR2, hAN2, hHN2⟩ := hupd
        let s3 := s2.writeRegN k1Reg (k1 - 1)
        have e3 : Exec (b := false) (.setN k1Reg (.sub (.reg k1Reg) (.const 1))) s2 s3 4 := by
          have hv : evalN (.sub (.reg k1Reg) (.const 1)) s2 = k1 - 1 := by simp [evalN, hk2]
          dsimp only [s3]; rw [← hv]; exact .setN _ _ _
        refine ⟨s3, _, .seq e1 (.seq eu e3),
          ⟨by simp [s3]; omega, fun h ↦ by simp [s3] at h; omega,
            fun _ ↦ ⟨by simp [s3, hkh.symm, hh2], by simpa [s3] using hmin2,
              by simpa [s3] using hex2⟩,
            fun r hr1 hr2 ↦ by
              simp only [s3, RealRAMState.writeRegN_regN_self] at hr1
              by_cases heq' : r.val = k1 - 1
              · have : r = kf := Fin.ext heq'
                subst this; exact hxk_gt
              · exact hgt r (by omega) hr2,
            fun r hr1 hr2 ↦ by simp [s3, hr1, hN2 r hr1 hr2], hR2, hAR2, hHR2, hAN2, hHN2⟩,
          by simp [s3]; omega, ?_⟩
        have hc : costB (.band (.nlt (.const 0) (.reg k1Reg))
            (.rlt (.reg targetReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))) = 10 := rfl
        simp only [s3, RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hz₀, hp₀, hgt₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hle, hz, hp, hgt, hregN, hregR, hAR, hHR, hAN, hHN⟩ := hI
  have hle_tgt : ∀ r : Fin (T.m + 1), r.val < σ'.regN k1Reg → T.xs r ≤ tgt := by
    intro r hr
    have hpos : 0 < σ'.regN k1Reg := by omega
    have htg : σ'.regR targetReg = tgt := hregR targetReg htg_m htg_t
    have hnot : ¬ (0 < σ'.regN k1Reg ∧ tgt < σ'.arrR 0 (σ'.regN k1Reg - 1)) := by
      intro ⟨h1, h2⟩; simp [evalN, evalR, htg, h1, h2] at hcf
    have hle0 : T.xs ⟨σ'.regN k1Reg - 1, by omega⟩ ≤ tgt := by
      have h1 : ¬ tgt < σ'.arrR 0 (σ'.regN k1Reg - 1) := fun h ↦ hnot ⟨hpos, h⟩
      rw [hAR, hxs ⟨σ'.regN k1Reg - 1, by omega⟩] at h1
      exact not_lt.mp h1
    exact (T.hxs.monotone (show r ≤ (⟨σ'.regN k1Reg - 1, by omega⟩ : Fin (T.m + 1)) by
      change r.val ≤ σ'.regN k1Reg - 1; omega)).trans hle0
  have hc : costB (.band (.nlt (.const 0) (.reg k1Reg))
      (.rlt (.reg targetReg) (.load 0 (.sub (.reg k1Reg) (.const 1))))) = 10 := rfl
  exact ⟨σ', t, he, hle, hz, hp, hgt, hle_tgt, hregN, hregR, hAR, hHR, hAN, hHN, by omega⟩

end Papers.arxiv_2206_02396
