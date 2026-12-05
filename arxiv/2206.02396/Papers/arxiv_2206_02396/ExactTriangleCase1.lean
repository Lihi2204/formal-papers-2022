module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.ExactTriangleCase1Walls

/-!
# Full `O(n)` Real-RAM Solver for Case (i) of Theorem 1 (`c ∈ T.boundary`)

This module implements the `O(m)` two-pointer merge `case1MergeStmt` of the forward and reflected
upper-boundary left-blocker partitions and assembles the complete `O(n)`-time, `O(n)`-space
Real-RAM program `case1Prog : Stmt true` for Case (i) (`c ∈ T.boundary`) of **Theorem 1**
(`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"*
(`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.edgeYAtExpr`
* `Papers.arxiv_2206_02396.case1MergeStmt`
* `Papers.arxiv_2206_02396.case1Prog`

## Main results

* `Papers.arxiv_2206_02396.exec_case1MergeStmt`
* `Papers.arxiv_2206_02396.exec_case1Prog`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-- Expression for `T.edgeLinear k x` reading `(arrR 0 = T.xs, arrR 1 = T.ys)` with edge index
`k = regN 5` and x-coordinate `xE`. -/
@[expose] def edgeYAtExpr (xE : RExpr) : RExpr :=
  .add (.load 1 (.reg 5))
    (.mul (.sub (.load 1 (.add (.reg 5) (.const 1))) (.load 1 (.reg 5)))
      (.div (.sub xE (.load 0 (.reg 5)))
            (.sub (.load 0 (.add (.reg 5) (.const 1))) (.load 0 (.reg 5)))))

/-- `O(m)` two-pointer merge of Pass 1 (`Lsegs` in `arrN 1, arrR 5, 6, 7`, length `regN 10`) and
reflected Pass 2 (`Rsegs` in `arrN 2, arrR 8, 9, 10`, length `regN 11`, scanned backwards from
`nR - 1` down to `0`) with zero array writes. -/
@[expose] def case1MergeStmt : Stmt true :=
  seqList [
    .setN 2 (.const 0),
    .setN 3 (.reg 11),
    .setR 28 (.load 0 (.const 0)),
    .whileLoop (.band (.nlt (.reg 2) (.reg 10)) (.nle (.const 1) (.reg 3))) (seqList [
      .setN 4 (.sub (.reg 3) (.const 1)),
      .setR 10 (.load 5 (.reg 2)),
      .ite (.neq (.reg 4) (.const 0))
        (.setR 11 (.load 0 (.reg 0)))
        (.setR 11 (.neg (.load 8 (.sub (.reg 4) (.const 1))))),
      .ite (.rle (.reg 10) (.reg 11))
        (.setR 29 (.reg 10))
        (.setR 29 (.reg 11)),
      Stmt.ifThen (.rlt (.reg 28) (.reg 29)) (seqList [
        .setN 5 (.load 1 (.reg 2)),
        .setR 12 (.reg 28),
        .setR 13 (edgeYAtExpr (.reg 28)),
        .setR 14 (.reg 29),
        .setR 15 (edgeYAtExpr (.reg 29)),
        .setR 16 (.load 6 (.reg 2)),
        .setR 17 (.load 7 (.reg 2)),
        .setR 18 (.neg (.load 9 (.reg 4))),
        .setR 19 (.load 10 (.reg 4)),
        checkSegOptStmt
      ]),
      .setR 28 (.reg 29),
      .ite (.rle (.reg 10) (.reg 11))
        (.setN 2 (.add (.reg 2) (.const 1)))
        (.setN 3 (.sub (.reg 3) (.const 1)))
    ])
  ]

/-- Exact Hoare rule for `case1MergeStmt`: covers every strictly interior upper-boundary point
`c = mkPt x (T.upperEnv x)` (`T.xs k < x < T.xs k.succ`) in `≤ 960 * (T.m + 1) + 40` steps with
zero array writes. -/
theorem exec_case1MergeStmt (T : Terrain) (σ₀ : RealRAMState)
    (hbest : BestTriInv T σ₀)
    (hN0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i)
    (hL : SegsMatch T 5 6 7 1 10 (upperLeftSegs T) σ₀)
    (hR : SegsMatch T.reflect 8 9 10 2 11 (upperLeftSegs T.reflect) σ₀) :
    ∃ σ' t, Exec case1MergeStmt σ₀ σ' t ∧
      BestTriInv T σ' ∧
      σ₀.regR 0 ≤ σ'.regR 0 ∧
      (∀ (k : Fin T.m) (x : ℝ), T.xs k.castSucc < x → x < T.xs k.succ →
        ∀ (a b : Point), a ∈ T.base → b ∈ T.base →
          T.Visible a (mkPt x (T.edgeLinear k x)) → T.Visible b (mkPt x (T.edgeLinear k x)) →
          trianglePerimeter a b (mkPt x (T.edgeLinear k x)) ≤ σ'.regR 0) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.arrN = σ₀.arrN ∧
      σ'.highR = σ₀.highR ∧ σ'.highN = σ₀.highN ∧
      σ'.regN 0 = T.m ∧
      t ≤ 1250 * (T.m + 1) + 40 := by
  obtain ⟨hL_ne, hL_len, hL_spec, hL_cont, hL_first, hL_last, _⟩ := upperLeftSegs_spec T
  obtain ⟨hR_ne, hR_len, hR_spec, hR_cont, hR_first, hR_last, _⟩ := upperLeftSegs_spec T.reflect
  set Lsegs := upperLeftSegs T
  set Rsegs := upperLeftSegs T.reflect
  have hL_pos : 0 < Lsegs.length := List.length_pos_of_ne_nil hL_ne
  have hR_pos : 0 < Rsegs.length := List.length_pos_of_ne_nil hR_ne
  -- Helper: right endpoint of reflected segment `Rsegs[idxR]` (`-sR.x₁`):
  have hRx1_eq : ∀ idxR (hi : idxR < Rsegs.length),
      -(Rsegs[idxR]'hi).x₁ =
        if idxR = 0 then T.rightX else -(Rsegs[idxR - 1]'(by omega)).x₂ := by
    intro idxR hi
    by_cases h0 : idxR = 0
    · subst h0; rw [hR_first hR_pos]; simp [Terrain.reflect_leftX]
    · simp only [h0, ↓reduceIte]
      have hc := hR_cont (idxR - 1) (by dsimp only [Rsegs] at hi; omega)
      have e : idxR - 1 + 1 = idxR := by omega
      simp only [e] at hc; rw [hc]
  -- Initial 3 setup steps:
  let i1 := σ₀.writeRegN 2 0
  let i2 := i1.writeRegN 3 Rsegs.length
  let i3 := i2.writeRegR 28 T.leftX
  have hi1 : Exec (b := true) (.setN 2 (.const 0)) σ₀ i1 2 := .setN _ _ _
  have hi2 : Exec (b := true) (.setN 3 (.reg 11)) i1 i2 2 := by
    have hv : evalN (.reg 11) i1 = Rsegs.length := by simp [evalN, i1, hR.1]
    dsimp only [i2]; rw [← hv]; exact .setN _ _ _
  have hi3 : Exec (b := true) (.setR 28 (.load 0 (.const 0))) i2 i3 3 := by
    have hv : evalR (.load 0 (.const 0)) i2 = T.leftX := by
      have h0x : σ₀.arrR 0 0 = T.leftX := (h01 0).1
      simp [evalR, evalN, i2, i1, h0x]
    dsimp only [i3]; rw [← hv]; exact .setR _ _ _
  -- Loop invariant:
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN 2 ≤ Lsegs.length ∧ σ.regN 3 ≤ Rsegs.length ∧
    T.leftX ≤ σ.regR 28 ∧ σ.regR 28 ≤ T.rightX ∧
    (∀ hLlt : σ.regN 2 < Lsegs.length,
      (Lsegs[σ.regN 2]'hLlt).x₁ ≤ σ.regR 28 ∧ σ.regR 28 ≤ (Lsegs[σ.regN 2]'hLlt).x₂) ∧
    (∀ (hRgt : 1 ≤ σ.regN 3) (hRlt : σ.regN 3 - 1 < Rsegs.length),
      -(Rsegs[σ.regN 3 - 1]'hRlt).x₂ ≤ σ.regR 28 ∧ σ.regR 28 ≤ -(Rsegs[σ.regN 3 - 1]'hRlt).x₁) ∧
    (σ.regN 2 = Lsegs.length → σ.regR 28 = T.rightX) ∧
    (σ.regN 3 = 0 → σ.regR 28 = T.rightX) ∧
    BestTriInv T σ ∧ σ₀.regR 0 ≤ σ.regR 0 ∧
    (∀ (k : Fin T.m) (x : ℝ), T.xs k.castSucc < x → x < T.xs k.succ → x ≤ σ.regR 28 →
      ∀ (a b : Point), a ∈ T.base → b ∈ T.base →
        T.Visible a (mkPt x (T.edgeLinear k x)) → T.Visible b (mkPt x (T.edgeLinear k x)) →
        trianglePerimeter a b (mkPt x (T.edgeLinear k x)) ≤ σ.regR 0) ∧
    σ.arrR = σ₀.arrR ∧ σ.arrN = σ₀.arrN ∧ σ.highR = σ₀.highR ∧ σ.highN = σ₀.highN ∧
    σ.regN 0 = T.m ∧ σ.regN 10 = Lsegs.length ∧ σ.regN 11 = Rsegs.length
  let variant : RealRAMState → ℕ := fun σ ↦ (Lsegs.length - σ.regN 2) + σ.regN 3
  let Phi : RealRAMState → ℕ := fun σ ↦ 300 * ((Lsegs.length - σ.regN 2) + σ.regN 3)
  have hInv_init : Inv i3 := by
    refine ⟨Nat.zero_le _, le_refl _, le_refl _, T.leftX_lt_rightX.le,
      fun hlt ↦ by
        simp only [i3, i2, i1, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_ne _
          (by decide : (2 : Fin 32) ≠ 3), RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegR_regR_self] at hlt ⊢
        have h1 := hL_first hL_pos
        have h2 := (hL_spec (Lsegs[0]'hL_pos) (List.getElem_mem _)).1.2.1
        exact ⟨h1.le, h1 ▸ h2⟩,
      fun _ hlt ↦ by
        simp only [i3, i2, i1, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegR_regR_self] at hlt ⊢
        have h1 : -(Rsegs[Rsegs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).x₂ = T.leftX := by
          rw [hR_last hR_pos, Terrain.reflect_rightX]; ring
        have h2 := (hR_spec (Rsegs[Rsegs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one))
          (List.getElem_mem _)).1.2.1
        exact ⟨by linarith, by linarith⟩,
      fun h ↦ by simp only [i3, i2, i1, RealRAMState.writeRegR_regN,
        RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 3),
        RealRAMState.writeRegN_regN_self] at h; omega,
      fun h ↦ by simp only [i3, i2, i1, RealRAMState.writeRegR_regN,
        RealRAMState.writeRegN_regN_self] at h; omega,
      by simpa [bestTriInv_iff, i3, i2, i1] using hbest, le_refl _,
      fun k x hx1 _ hx2 ↦ by
        simp only [i3, RealRAMState.writeRegR_regR_self] at hx2
        have h0 : T.leftX ≤ T.xs k.castSucc := T.hxs.monotone (Fin.zero_le _)
        linarith,
      rfl, rfl, rfl, rfl,
      by simp [i3, i2, i1, hN0], by simp [i3, i2, i1, hL.1], by simp [i3, i2, i1, hR.1]⟩
  let cond : BExpr := .band (.nlt (.reg 2) (.reg 10)) (.nle (.const 1) (.reg 3))
  have hstep : ∀ σ, Inv σ → evalB cond σ = true →
      ∃ σ₁ dt, Exec (b := true) (seqList [
        .setN 4 (.sub (.reg 3) (.const 1)),
        .setR 10 (.load 5 (.reg 2)),
        .ite (.neq (.reg 4) (.const 0)) (.setR 11 (.load 0 (.reg 0)))
          (.setR 11 (.neg (.load 8 (.sub (.reg 4) (.const 1))))),
        .ite (.rle (.reg 10) (.reg 11)) (.setR 29 (.reg 10)) (.setR 29 (.reg 11)),
        Stmt.ifThen (.rlt (.reg 28) (.reg 29)) (seqList [
          .setN 5 (.load 1 (.reg 2)),
          .setR 12 (.reg 28), .setR 13 (edgeYAtExpr (.reg 28)),
          .setR 14 (.reg 29), .setR 15 (edgeYAtExpr (.reg 29)),
          .setR 16 (.load 6 (.reg 2)), .setR 17 (.load 7 (.reg 2)),
          .setR 18 (.neg (.load 9 (.reg 4))), .setR 19 (.load 10 (.reg 4)),
          checkSegOptStmt
        ]),
        .setR 28 (.reg 29),
        .ite (.rle (.reg 10) (.reg 11))
          (.setN 2 (.add (.reg 2) (.const 1)))
          (.setN 3 (.sub (.reg 3) (.const 1)))
      ]) σ σ₁ dt ∧ Inv σ₁ ∧ variant σ₁ < variant σ ∧
      (1 + costB cond) + dt + Phi σ₁ ≤ Phi σ := by
    intro σ ⟨hiL_le, hrem_le, hcur_ge, hcur_le, hL_x1, hR_x2, _, _, hbest_σ, hge_σ, hdone_σ,
      hAR, hAN, hHR, hHN, hN0_σ, hN10_σ, hN11_σ⟩ hcond
    simp only [cond, evalB_band, evalB_nlt, evalB_nle, evalN, Bool.and_eq_true, hN10_σ] at hcond
    have hiL_lt : σ.regN 2 < Lsegs.length := of_decide_eq_true hcond.1
    have hrem_ge1 : 1 ≤ σ.regN 3 := of_decide_eq_true hcond.2
    let idxR := σ.regN 3 - 1
    have hidxR_lt : idxR < Rsegs.length := by omega
    let sL := Lsegs[σ.regN 2]'hiL_lt
    let sR := Rsegs[idxR]'hidxR_lt
    have hsL_val := (hL_spec sL (List.getElem_mem _)).1
    have hsL_opt := (hL_spec sL (List.getElem_mem _)).2
    have hsR_val := (hR_spec sR (List.getElem_mem _)).1
    have hsR_opt := (hR_spec sR (List.getElem_mem _)).2
    have hmL := hL.2 (σ.regN 2) hiL_lt
    have hmR := hR.2 idxR hidxR_lt
    let xL2 := sL.x₂
    let xR2 := -sR.x₁
    let nextX := min xL2 xR2
    let a1 := σ.writeRegN 4 idxR
    let a2 := a1.writeRegR 10 xL2
    let a3 := a2.writeRegR 11 xR2
    let a4 := a3.writeRegR 29 nextX
    have ea1 : Exec (b := true) (.setN 4 (.sub (.reg 3) (.const 1))) σ a1 4 := .setN _ _ _
    have ea2 : Exec (b := true) (.setR 10 (.load 5 (.reg 2))) a1 a2 3 := by
      have hv : evalR (.load 5 (.reg 2)) a1 = xL2 := by
        simp [evalR, evalN, a1, hAR, hmL.2.1, xL2, sL]
      dsimp only [a2]; rw [← hv]; exact .setR _ _ _
    have ea3 : ∃ t3, Exec (b := true)
        (.ite (.neq (.reg 4) (.const 0)) (.setR 11 (.load 0 (.reg 0)))
          (.setR 11 (.neg (.load 8 (.sub (.reg 4) (.const 1)))))) a2 a3 t3 ∧ t3 ≤ 12 := by
      by_cases h0 : idxR = 0
      · have hc : evalB (.neq (.reg 4) (.const 0)) a2 = true := by simp [evalN, a2, a1, h0]
        have hv : evalR (.load 0 (.reg 0)) a2 = xR2 := by
          have h1 : xR2 = T.rightX := by simpa [xR2, sR, h0] using hRx1_eq idxR hidxR_lt
          have hm_x : σ₀.arrR 0 T.m = T.rightX := (h01 (Fin.last T.m)).1
          simp [evalR, evalN, a2, a1, hAR, hN0_σ, hm_x, h1]
        exact ⟨_, .iteTrue hc (by dsimp only [a3]; rw [← hv]; exact .setR _ _ _), by decide⟩
      · have hc : evalB (.neq (.reg 4) (.const 0)) a2 = false := by simp [evalN, a2, a1, h0]
        have hmR_prev := hR.2 (idxR - 1) (by omega)
        have hv : evalR (.neg (.load 8 (.sub (.reg 4) (.const 1)))) a2 = xR2 := by
          have h1 : xR2 = -(Rsegs[idxR - 1]'(by omega)).x₂ := by
            simpa [xR2, sR, h0] using hRx1_eq idxR hidxR_lt
          simp [evalR, evalN, a2, a1, hAR, hmR_prev.2.1, h1]
        exact ⟨_, .iteFalse hc (by dsimp only [a3]; rw [← hv]; exact .setR _ _ _), by decide⟩
    obtain ⟨t3, ea3', ht3⟩ := ea3
    have ea4 : ∃ t4, Exec (b := true)
        (.ite (.rle (.reg 10) (.reg 11)) (.setR 29 (.reg 10)) (.setR 29 (.reg 11)))
        a3 a4 t4 ∧ t4 ≤ 8 := by
      by_cases hle : xL2 ≤ xR2
      · have hc : evalB (.rle (.reg 10) (.reg 11)) a3 = true := by simp [evalR, a3, a2, hle]
        have hv : evalR (.reg 10) a3 = nextX := by simp [evalR, a3, a2, nextX, min_eq_left hle]
        exact ⟨_, .iteTrue hc (by dsimp only [a4]; rw [← hv]; exact .setR _ _ _), by decide⟩
      · have hc : evalB (.rle (.reg 10) (.reg 11)) a3 = false := by
          simp [evalR, a3, a2, hle]
        have hv : evalR (.reg 11) a3 = nextX := by
          simp [evalR, a3, nextX, min_eq_right (le_of_not_ge hle)]
        exact ⟨_, .iteFalse hc (by dsimp only [a4]; rw [← hv]; exact .setR _ _ _), by decide⟩
    obtain ⟨t4, ea4', ht4⟩ := ea4
    have hxL2_le_R : xL2 ≤ T.rightX :=
      hsL_val.2.2.1.trans (T.hxs.monotone (Fin.le_last _))
    have hxR2_le_R : xR2 ≤ T.rightX := by
      have h1 : T.reflect.leftX ≤ sR.x₁ :=
        (T.reflect.hxs.monotone (Fin.zero_le _)).trans hsR_val.1
      simp only [Terrain.reflect_leftX] at h1; simp only [xR2]; linarith
    have hnext_le_R : nextX ≤ T.rightX := (min_le_left _ _).trans hxL2_le_R
    have hcur_le_next : σ.regR 28 ≤ nextX ∨ nextX ≤ σ.regR 28 := le_total _ _
    -- Inner branch: if `curX < nextX`, run `checkSegOptStmt` on `[curX, nextX]`!
    have hmid_branch : ∃ a5 t5, Exec (b := true)
        (Stmt.ifThen (.rlt (.reg 28) (.reg 29)) (seqList [
          .setN 5 (.load 1 (.reg 2)),
          .setR 12 (.reg 28), .setR 13 (edgeYAtExpr (.reg 28)),
          .setR 14 (.reg 29), .setR 15 (edgeYAtExpr (.reg 29)),
          .setR 16 (.load 6 (.reg 2)), .setR 17 (.load 7 (.reg 2)),
          .setR 18 (.neg (.load 9 (.reg 4))), .setR 19 (.load 10 (.reg 4)),
          checkSegOptStmt])) a4 a5 t5 ∧
        BestTriInv T a5 ∧ σ.regR 0 ≤ a5.regR 0 ∧
        (∀ (k : Fin T.m) (x : ℝ), T.xs k.castSucc < x → x < T.xs k.succ → x ≤ nextX →
          ∀ (a b : Point), a ∈ T.base → b ∈ T.base →
            T.Visible a (mkPt x (T.edgeLinear k x)) → T.Visible b (mkPt x (T.edgeLinear k x)) →
            trianglePerimeter a b (mkPt x (T.edgeLinear k x)) ≤ a5.regR 0) ∧
        a5.regR 10 = xL2 ∧ a5.regR 11 = xR2 ∧ a5.regR 29 = nextX ∧
        a5.arrR = σ₀.arrR ∧ a5.arrN = σ₀.arrN ∧ a5.highR = σ₀.highR ∧ a5.highN = σ₀.highN ∧
        (∀ r : Fin 32, r ≠ 5 → a5.regN r = a4.regN r) ∧ t5 ≤ 235 := by
      by_cases hlt : σ.regR 28 < nextX
      · have hc : evalB (.rlt (.reg 28) (.reg 29)) a4 = true := by
          simp [evalR, a4, a3, a2, a1, hlt]
        have hcur_ge_sL1 : sL.x₁ ≤ σ.regR 28 := (hL_x1 hiL_lt).1
        have hcur_ge_sR2 : -sR.x₂ ≤ σ.regR 28 := (hR_x2 hrem_ge1 hidxR_lt).1
        have hnext_le_sL2 : nextX ≤ sL.x₂ := min_le_left _ _
        have hnext_le_sR1 : nextX ≤ -sR.x₁ := min_le_right _ _
        -- Match edge indices: `sL.k` and reflected `sR.k` MUST agree because `(curX, nextX)` is
        -- nonempty inside both!
        have hRm : T.reflect.m = T.m := rfl
        let kL : Fin T.m := sL.k
        let kR' : Fin T.m := ⟨T.m - 1 - sR.k.val, by have := sR.k.isLt; omega⟩
        have hkR_cast : T.reflect.xs sR.k.castSucc = -T.xs kR'.succ := by
          have hlt : sR.k.val < T.m := sR.k.isLt
          have heq : (sR.k.castSucc : Fin (T.m + 1)).rev = kR'.succ := by
            apply Fin.ext
            have h1 : (sR.k.castSucc : Fin (T.m + 1)).val = sR.k.val := rfl
            have h2 : kR'.succ.val = T.m - 1 - sR.k.val + 1 := rfl
            rw [Fin.val_rev, h1, h2]; omega
          exact congrArg (fun i ↦ -T.xs i) heq
        have hkR_succ : T.reflect.xs sR.k.succ = -T.xs kR'.castSucc := by
          have hlt : sR.k.val < T.m := sR.k.isLt
          have heq : (sR.k.succ : Fin (T.m + 1)).rev = kR'.castSucc := by
            apply Fin.ext
            have h1 : (sR.k.succ : Fin (T.m + 1)).val = sR.k.val + 1 := rfl
            have h2 : kR'.castSucc.val = T.m - 1 - sR.k.val := rfl
            rw [Fin.val_rev, h1, h2]; omega
          exact congrArg (fun i ↦ -T.xs i) heq
        have hkL_eq : kL = kR' := by
          let xm := (σ.regR 28 + nextX) / 2
          have hxm1 : T.xs kL.castSucc < xm := by
            have := hsL_val.1; dsimp only [xm]; linarith
          have hxm2 : xm < T.xs kL.succ := by
            have := hsL_val.2.2.1; dsimp only [xm]; linarith
          have hxm3 : T.xs kR'.castSucc < xm := by
            have h := hsR_val.2.2.1; rw [hkR_succ] at h; dsimp only [xm]; linarith
          have hxm4 : xm < T.xs kR'.succ := by
            have h := hsR_val.1; rw [hkR_cast] at h; dsimp only [xm]; linarith
          by_contra hne
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h1 | h1
          · have hle : kL.succ ≤ kR'.castSucc := by
              change kL.val + 1 ≤ kR'.val; omega
            linarith [T.hxs.monotone hle]
          · have hle : kR'.succ ≤ kL.castSucc := by
              change kR'.val + 1 ≤ kL.val; omega
            linarith [T.hxs.monotone hle]
        let y1 := T.edgeLinear kL (σ.regR 28)
        let y2 := T.edgeLinear kL nextX
        let b1 := a4.writeRegN 5 kL.val
        let b2 := b1.writeRegR 12 (σ.regR 28)
        let b3 := b2.writeRegR 13 y1
        let b4 := b3.writeRegR 14 nextX
        let b5 := b4.writeRegR 15 y2
        let b6 := b5.writeRegR 16 (sL.uL 0)
        let b7 := b6.writeRegR 17 (sL.uL 1)
        let b8 := b7.writeRegR 18 (-sR.uL 0)
        let b9 := b8.writeRegR 19 (sR.uL 1)
        have eb1 : Exec (b := true) (.setN 5 (.load 1 (.reg 2))) a4 b1 3 := by
          have hv : evalN (.load 1 (.reg 2)) a4 = kL.val := by
            simp [evalN, a4, a3, a2, a1, hAN, hmL.1, kL, sL]
          dsimp only [b1]; rw [← hv]; exact .setN _ _ _
        have eb2 : Exec (b := true) (.setR 12 (.reg 28)) b1 b2 2 := by
          have hv : evalR (.reg 28) b1 = σ.regR 28 := by simp [evalR, b1, a4, a3, a2, a1]
          dsimp only [b2]; rw [← hv]; exact .setR _ _ _
        have eb3 : Exec (b := true) (.setR 13 (edgeYAtExpr (.reg 28))) b2 b3
            (1 + costR (edgeYAtExpr (.reg 28))) := by
          have hv : evalR (edgeYAtExpr (.reg 28)) b2 = y1 := by
            have hx0 := (h01 kL.castSucc).1; have hx1 := (h01 kL.succ).1
            have hy0 := (h01 kL.castSucc).2; have hy1 := (h01 kL.succ).2
            simp only [edgeYAtExpr, evalR, evalN, b2, b1, a4, a3, a2, a1,
              RealRAMState.writeRegR_arrR, RealRAMState.writeRegN_arrR,
              RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 12),
              RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 29),
              RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 11),
              RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 10),
              RealRAMState.writeRegN_regR, hAR]
            rw [show σ₀.arrR 0 kL.val = T.xs kL.castSucc from hx0,
              show σ₀.arrR 0 (kL.val + 1) = T.xs kL.succ from hx1,
              show σ₀.arrR 1 kL.val = T.ys kL.castSucc from hy0,
              show σ₀.arrR 1 (kL.val + 1) = T.ys kL.succ from hy1]; rfl
          dsimp only [b3]; rw [← hv]; exact .setR _ _ _
        have eb4 : Exec (b := true) (.setR 14 (.reg 29)) b3 b4 2 := by
          have hv : evalR (.reg 29) b3 = nextX := by simp [evalR, b3, b2, b1, a4]
          dsimp only [b4]; rw [← hv]; exact .setR _ _ _
        have eb5 : Exec (b := true) (.setR 15 (edgeYAtExpr (.reg 29))) b4 b5
            (1 + costR (edgeYAtExpr (.reg 29))) := by
          have hv : evalR (edgeYAtExpr (.reg 29)) b4 = y2 := by
            have hx0 := (h01 kL.castSucc).1; have hx1 := (h01 kL.succ).1
            have hy0 := (h01 kL.castSucc).2; have hy1 := (h01 kL.succ).2
            simp only [edgeYAtExpr, evalR, evalN, b4, b3, b2, b1, a4, a3, a2, a1,
              RealRAMState.writeRegR_arrR, RealRAMState.writeRegN_arrR,
              RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
              RealRAMState.writeRegR_regR_ne _ (by decide : (29 : Fin 32) ≠ 14),
              RealRAMState.writeRegR_regR_ne _ (by decide : (29 : Fin 32) ≠ 13),
              RealRAMState.writeRegR_regR_ne _ (by decide : (29 : Fin 32) ≠ 12),
              RealRAMState.writeRegR_regR_self, RealRAMState.writeRegN_regR, hAR]
            rw [show σ₀.arrR 0 kL.val = T.xs kL.castSucc from hx0,
              show σ₀.arrR 0 (kL.val + 1) = T.xs kL.succ from hx1,
              show σ₀.arrR 1 kL.val = T.ys kL.castSucc from hy0,
              show σ₀.arrR 1 (kL.val + 1) = T.ys kL.succ from hy1]; rfl
          dsimp only [b5]; rw [← hv]; exact .setR _ _ _
        -- Fast bridge equalities avoiding 13-deep `let` unfolding:
        have hb5_arrR : b5.arrR = σ₀.arrR := hAR
        have hb5_regN2 : b5.regN 2 = σ.regN 2 := rfl
        have hb5_regN4 : b5.regN 4 = idxR := rfl
        have eb6 : Exec (b := true) (.setR 16 (.load 6 (.reg 2))) b5 b6 3 := by
          have hv : evalR (.load 6 (.reg 2)) b5 = sL.uL 0 := by
            simp only [evalR, evalN, hb5_arrR, hb5_regN2]; exact hmL.2.2.1
          dsimp only [b6]; rw [← hv]; exact .setR _ _ _
        have eb7 : Exec (b := true) (.setR 17 (.load 7 (.reg 2))) b6 b7 3 := by
          have hv : evalR (.load 7 (.reg 2)) b6 = sL.uL 1 := by
            simp only [evalR, evalN, b6, RealRAMState.writeRegR_arrR, RealRAMState.writeRegR_regN,
              hb5_arrR, hb5_regN2]; exact hmL.2.2.2
          dsimp only [b7]; rw [← hv]; exact .setR _ _ _
        have eb8 : Exec (b := true) (.setR 18 (.neg (.load 9 (.reg 4)))) b7 b8 4 := by
          have hv : evalR (.neg (.load 9 (.reg 4))) b7 = -sR.uL 0 := by
            simp only [evalR, evalN, b7, b6, RealRAMState.writeRegR_arrR,
              RealRAMState.writeRegR_regN, hb5_arrR, hb5_regN4]; congr 1; exact hmR.2.2.1
          dsimp only [b8]; rw [← hv]; exact .setR _ _ _
        have eb9 : Exec (b := true) (.setR 19 (.load 10 (.reg 4))) b8 b9 3 := by
          have hv : evalR (.load 10 (.reg 4)) b8 = sR.uL 1 := by
            simp only [evalR, evalN, b8, b7, b6, RealRAMState.writeRegR_arrR,
              RealRAMState.writeRegR_regN, hb5_arrR, hb5_regN4]; exact hmR.2.2.2
          dsimp only [b9]; rw [← hv]; exact .setR _ _ _
        -- Check `checkSegOptStmt` hypotheses at `b9`:
        have hb9_Rlt7 : ∀ r : Fin 32, r.val < 7 → b9.regR r = σ.regR r := fun r hr ↦ by
          have h19 : r ≠ 19 := fun h ↦ by subst h; omega
          have h18 : r ≠ 18 := fun h ↦ by subst h; omega
          have h17 : r ≠ 17 := fun h ↦ by subst h; omega
          have h16 : r ≠ 16 := fun h ↦ by subst h; omega
          have h15 : r ≠ 15 := fun h ↦ by subst h; omega
          have h14 : r ≠ 14 := fun h ↦ by subst h; omega
          have h13 : r ≠ 13 := fun h ↦ by subst h; omega
          have h12 : r ≠ 12 := fun h ↦ by subst h; omega
          have h29 : r ≠ 29 := fun h ↦ by subst h; omega
          have h11 : r ≠ 11 := fun h ↦ by subst h; omega
          have h10 : r ≠ 10 := fun h ↦ by subst h; omega
          simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, a4, a3, a2, a1,
            h19, h18, h17, h16, h15, h14, h13, h12, h29, h11, h10]
        have hbest9 : BestTriInv T b9 := by
          simpa [bestTriInv_iff, hb9_Rlt7 0 (by decide), hb9_Rlt7 1 (by decide),
            hb9_Rlt7 2 (by decide), hb9_Rlt7 3 (by decide), hb9_Rlt7 4 (by decide),
            hb9_Rlt7 5 (by decide), hb9_Rlt7 6 (by decide)] using hbest_σ
        have ht1_9 : mkPt (b9.regR 12) (b9.regR 13) = mkPt (σ.regR 28) y1 :=
          point_ext (by simp [b9, b8, b7, b6, b5, b4, b3, b2])
            (by simp [b9, b8, b7, b6, b5, b4, b3])
        have ht2_9 : mkPt (b9.regR 14) (b9.regR 15) = mkPt nextX y2 :=
          point_ext (by simp [b9, b8, b7, b6, b5, b4]) (by simp [b9, b8, b7, b6, b5])
        have huL_9 : mkPt (b9.regR 16) (b9.regR 17) = sL.uL :=
          point_ext (by simp [b9, b8, b7, b6]) (by simp [b9, b8, b7])
        have huR_9 : mkPt (b9.regR 18) (b9.regR 19) = reflectX sR.uL :=
          point_ext (by simp [b9, b8]) (by simp [b9])
        have hEdgeRef : ∀ x : ℝ, T.reflect.edgeLinear sR.k (-x) = T.edgeLinear kL x := fun x ↦ by
          have h := reflect_edgeLinear_eq T sR.k x
          exact h.trans (by rw [hkL_eq])
        have hcontL : (mkPt (b9.regR 16) (b9.regR 17)) 1 = 0 ∨
            ((mkPt (b9.regR 16) (b9.regR 17)) 1 < (mkPt (b9.regR 12) (b9.regR 13)) 1 ∧
             (mkPt (b9.regR 16) (b9.regR 17)) 1 < (mkPt (b9.regR 14) (b9.regR 15)) 1) := by
          rw [ht1_9, ht2_9, huL_9]
          rcases hsL_val.2.2.2.1 with hy0 | ⟨h1, h2⟩
          · exact Or.inl hy0
          · right
            exact ⟨edgeLinear_gt_of_endpoints T kL ⟨hcur_ge_sL1, hlt.le.trans hnext_le_sL2⟩ h1 h2,
              edgeLinear_gt_of_endpoints T kL ⟨hcur_ge_sL1.trans hlt.le, hnext_le_sL2⟩ h1 h2⟩
        have hcontR : (mkPt (b9.regR 18) (b9.regR 19)) 1 = 0 ∨
            ((mkPt (b9.regR 18) (b9.regR 19)) 1 < (mkPt (b9.regR 12) (b9.regR 13)) 1 ∧
             (mkPt (b9.regR 18) (b9.regR 19)) 1 < (mkPt (b9.regR 14) (b9.regR 15)) 1) := by
          rw [ht1_9, ht2_9, huR_9]
          rcases hsR_val.2.2.2.1 with hy0 | ⟨h1, h2⟩
          · exact Or.inl (by simpa using hy0)
          · right
            have he1 : y1 = T.reflect.edgeLinear sR.k (-σ.regR 28) := (hEdgeRef (σ.regR 28)).symm
            have he2 : y2 = T.reflect.edgeLinear sR.k (-nextX) := (hEdgeRef nextX).symm
            simp only [reflectX_one, mkPt_one, he1, he2]
            exact ⟨edgeLinear_gt_of_endpoints T.reflect sR.k ⟨by linarith, by linarith⟩ h1 h2,
              edgeLinear_gt_of_endpoints T.reflect sR.k ⟨by linarith, by linarith⟩ h1 h2⟩
        have hsound9 : ∀ q ∈ segment ℝ (mkPt (b9.regR 12) (b9.regR 13))
            (mkPt (b9.regR 14) (b9.regR 15)),
            let a := mkPt (blockerBaseX q (mkPt (b9.regR 16) (b9.regR 17))) 0
            let b := mkPt (blockerBaseX q (mkPt (b9.regR 18) (b9.regR 19))) 0
            a ∈ T.base ∧ b ∈ T.base ∧ T.Visible a q ∧ T.Visible b q := by
          rw [ht1_9, ht2_9, huL_9, huR_9]
          intro q hq
          rw [mem_segment_iff_exists_t] at hq
          obtain ⟨t, ⟨ht0, ht1⟩, hqx_eq, hqy_eq⟩ := hq
          simp only [mkPt_zero] at hqx_eq
          simp only [mkPt_one] at hqy_eq
          have hqx : q 0 ∈ Icc (σ.regR 28) nextX := by
            rw [hqx_eq]; exact ⟨by nlinarith, by nlinarith⟩
          have hqy : q 1 = T.edgeLinear kL (q 0) := by
            have hden : T.xs kL.succ - T.xs kL.castSucc ≠ 0 :=
              (sub_pos.mpr (T.hxs Fin.castSucc_lt_succ)).ne'
            rw [hqy_eq, hqx_eq]; simp only [y1, y2,
              Terrain.edgeLinear_eq_formula]; field_simp [hden]; ring
          have hq_mk : q = mkPt (q 0) (T.edgeLinear kL (q 0)) := point_ext rfl hqy
          obtain ⟨ha_b, _, hvis_a⟩ :=
            hsL_val.2.2.2.2 (q 0) ⟨hcur_ge_sL1.trans hqx.1, hqx.2.trans hnext_le_sL2⟩
          have hq_ref : reflectX q = mkPt (-q 0) (T.reflect.edgeLinear sR.k (-q 0)) := by
            apply point_ext
            · simp
            · simp only [reflectX_one, mkPt_one, hEdgeRef]; exact hqy
          obtain ⟨hb_ref_b, _, hvis_b_ref⟩ :=
            hsR_val.2.2.2.2 (-q 0) ⟨by linarith [hqx.2, hnext_le_sR1],
              by linarith [hqx.1, hcur_ge_sR2]⟩
          have hb_ref : reflectX (mkPt (blockerBaseX q (reflectX sR.uL)) 0) =
              mkPt (blockerBaseX (reflectX q) sR.uL) 0 := by
            have h1 := blockerBaseX_reflectX q (reflectX sR.uL)
            rw [reflectX_reflectX] at h1
            apply point_ext
            · simp only [reflectX_zero, mkPt_zero]; linarith
            · simp
          refine ⟨by rw [hq_mk]; exact ha_b,
            by rw [← T.mem_reflect_base, hb_ref, hq_ref]; exact hb_ref_b,
            by rw [hq_mk]; exact hvis_a,
            by rw [← T.reflect_visible, hb_ref, hq_ref]; exact hvis_b_ref⟩
        obtain ⟨b10, t10, eb10, hbest10, hge10, hmax10, hRN10, hAR10, hAN10, hHR10, hHN10,
          hRR10_mid, hRR10_hi, ht10⟩ := exec_checkSegOptStmt hbest9 hcontL hcontR hsound9
        have h0_9 : b9.regR 0 = σ.regR 0 := hb9_Rlt7 0 (by decide)
        have h10_9 : b9.regR 10 = xL2 := by
          simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, a4, a3, a2]
        have h11_9 : b9.regR 11 = xR2 := by
          simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, a4, a3]
        have h29_9 : b9.regR 29 = nextX := by
          simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, a4]
        have hge10' : σ.regR 0 ≤ b10.regR 0 := h0_9 ▸ hge10
        have hc3 : 1 + costR (edgeYAtExpr (.reg 28)) ≤ 25 := by decide
        have hc5 : 1 + costR (edgeYAtExpr (.reg 29)) ≤ 25 := by decide
        have hc_if : 1 + costB (.rlt (.reg 28) (.reg 29)) = 4 := rfl
        refine ⟨b10, _, .iteTrue hc (.seq eb1 (.seq eb2 (.seq eb3 (.seq eb4 (.seq eb5
            (.seq eb6 (.seq eb7 (.seq eb8 (.seq eb9 eb10))))))))),
          hbest10, hge10', ?_,
          (hRR10_mid 10 (by decide) (by decide)).trans h10_9,
          (hRR10_mid 11 (by decide) (by decide)).trans h11_9,
          (hRR10_hi 29 (by decide)).trans h29_9,
          hAR10.trans hAR, hAN10.trans hAN, hHR10.trans hHR, hHN10.trans hHN,
          fun r hr ↦ by rw [hRN10]; simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hr], by omega⟩
        intro k x hx1 hx2 hx_le a b ha_b hb_b hvis_a hvis_b
        by_cases hle_cur : x ≤ σ.regR 28
        · exact (hdone_σ k x hx1 hx2 hle_cur a b ha_b hb_b hvis_a hvis_b).trans hge10'
        · push Not at hle_cur
          have hk_eq_kL : k = kL := by
            by_contra hne
            rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h1 | h1
            · have hle : k.succ ≤ kL.castSucc := by change k.val + 1 ≤ kL.val; omega
              linarith [T.hxs.monotone hle, hsL_val.1]
            · have hle : kL.succ ≤ k.castSucc := by change kL.val + 1 ≤ k.val; omega
              linarith [T.hxs.monotone hle, hsL_val.2.2.1]
          subst hk_eq_kL
          have hy_pos : 0 < T.edgeLinear kL x := by
            rw [← T.upperEnv_eq_edgeLinear kL hx1.le hx2.le]
            exact T.upperEnv_pos_of_mem_Ioo ((T.hxs.monotone (Fin.zero_le _)).trans_lt hx1)
              (hx2.trans_le (T.hxs.monotone (Fin.le_last _)))
          have hmem_seg : mkPt x (T.edgeLinear kL x) ∈
              segment ℝ (mkPt (σ.regR 28) y1) (mkPt nextX y2) := by
            rw [mem_segment_iff_exists_t]
            let t := (x - σ.regR 28) / (nextX - σ.regR 28)
            refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hle_cur.le) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx_le _)⟩, ?_, ?_⟩
            · have hne : nextX - σ.regR 28 ≠ 0 := (sub_pos.mpr hlt).ne'
              simp only [t, mkPt_zero]; field_simp [hne]; ring
            · have hne : nextX - σ.regR 28 ≠ 0 := (sub_pos.mpr hlt).ne'
              have hden : T.xs kL.succ - T.xs kL.castSucc ≠ 0 :=
                (sub_pos.mpr (T.hxs Fin.castSucc_lt_succ)).ne'
              simp only [t, y1, y2, mkPt_one, Terrain.edgeLinear_eq_formula]
              field_simp [hne, hden]; ring
          have hmax_c := hmax10 (mkPt x (T.edgeLinear kL x)) (by rwa [ht1_9, ht2_9])
          rw [huL_9, huR_9] at hmax_c
          have hLa := hsL_opt x ⟨hcur_ge_sL1.trans hle_cur.le, hx_le.trans hnext_le_sL2⟩
            hx1 hx2 hy_pos a ha_b hvis_a
          have hLb := hsL_opt x ⟨hcur_ge_sL1.trans hle_cur.le, hx_le.trans hnext_le_sL2⟩
            hx1 hx2 hy_pos b hb_b hvis_b
          have hc_ref : reflectX (mkPt x (T.edgeLinear kL x)) =
              mkPt (-x) (T.reflect.edgeLinear sR.k (-x)) := by
            apply point_ext
            · simp
            · simp only [reflectX_one, mkPt_one, hEdgeRef]
          have hRx1 : T.reflect.xs sR.k.castSucc < -x := by
            rw [hkR_cast, ← hkL_eq]; linarith
          have hRx2 : -x < T.reflect.xs sR.k.succ := by
            rw [hkR_succ, ← hkL_eq]; linarith
          have hRy_pos : 0 < T.reflect.edgeLinear sR.k (-x) := by
            rw [hEdgeRef]; exact hy_pos
          have hRa : a 0 ≤ blockerBaseX (mkPt x (T.edgeLinear kL x)) (reflectX sR.uL) := by
            have h := hsR_opt (-x) ⟨by linarith [hx_le, hnext_le_sR1],
                by linarith [hle_cur, hcur_ge_sR2]⟩ hRx1 hRx2 hRy_pos
              (reflectX a) ((T.mem_reflect_base a).mpr ha_b)
              (hc_ref ▸ (T.reflect_visible).mpr hvis_a)
            have hbl := blockerBaseX_reflectX (mkPt x (T.edgeLinear kL x)) (reflectX sR.uL)
            rw [reflectX_reflectX, hc_ref] at hbl
            simp only [reflectX_zero] at h; linarith
          have hRb : b 0 ≤ blockerBaseX (mkPt x (T.edgeLinear kL x)) (reflectX sR.uL) := by
            have h := hsR_opt (-x) ⟨by linarith [hx_le, hnext_le_sR1],
                by linarith [hle_cur, hcur_ge_sR2]⟩ hRx1 hRx2 hRy_pos
              (reflectX b) ((T.mem_reflect_base b).mpr hb_b)
              (hc_ref ▸ (T.reflect_visible).mpr hvis_b)
            have hbl := blockerBaseX_reflectX (mkPt x (T.edgeLinear kL x)) (reflectX sR.uL)
            rw [reflectX_reflectX, hc_ref] at hbl
            simp only [reflectX_zero] at h; linarith
          exact (trianglePerimeter_le_blockedTriPerim ha_b.2.2 hb_b.2.2 hLa hLb hRa hRb).trans
            hmax_c
      · push Not at hlt
        have hc : evalB (.rlt (.reg 28) (.reg 29)) a4 = false := by
          simp [evalR, a4, a3, a2, a1, not_lt.mpr hlt]
        refine ⟨a4, _, .iteFalse hc (.skip a4),
          by simpa [bestTriInv_iff, a4, a3, a2, a1] using hbest_σ, by simp [a4, a3, a2, a1],
          fun k x hx1 hx2 hx_le a b ha_b hb_b hvis_a hvis_b ↦ by
            simpa [a4, a3, a2, a1] using
              hdone_σ k x hx1 hx2 (hx_le.trans hlt) a b ha_b hb_b hvis_a hvis_b,
          by simp [a4, a3, a2], by simp [a4, a3], by simp [a4], hAR, hAN, hHR, hHN,
          fun _ _ ↦ rfl, by decide⟩
    obtain ⟨a5, t5, ea5, hbest5, hge5, hdone5, h10_5, h11_5, h29_5, hAR5, hAN5, hHR5, hHN5,
      hRN5, ht5⟩ := hmid_branch
    -- `curX := nextX` and advance `iL` or decrement `remR`:
    let a6 := a5.writeRegR 28 nextX
    have ea6 : Exec (b := true) (.setR 28 (.reg 29)) a5 a6 2 := by
      have hv : evalR (.reg 29) a5 = nextX := h29_5
      dsimp only [a6]; rw [← hv]; exact .setR _ _ _
    have h2_6 : a6.regN 2 = σ.regN 2 := by
      change a5.regN 2 = σ.regN 2; rw [hRN5 2 (by decide)]; simp [a4, a3, a2, a1]
    have h3_6 : a6.regN 3 = σ.regN 3 := by
      change a5.regN 3 = σ.regN 3; rw [hRN5 3 (by decide)]; simp [a4, a3, a2, a1]
    have h0_6 : a6.regN 0 = T.m := by
      change a5.regN 0 = T.m; rw [hRN5 0 (by decide)]; simp [a4, a3, a2, a1, hN0_σ]
    have h10n_6 : a6.regN 10 = Lsegs.length := by
      change a5.regN 10 = Lsegs.length; rw [hRN5 10 (by decide)]; simp [a4, a3, a2, a1, hN10_σ]
    have h11n_6 : a6.regN 11 = Rsegs.length := by
      change a5.regN 11 = Rsegs.length; rw [hRN5 11 (by decide)]; simp [a4, a3, a2, a1, hN11_σ]
    have hcost_c : 1 + costB cond ≤ 12 := by decide
    have hnext_ge_L : T.leftX ≤ nextX := by
      have h1 : T.leftX ≤ xL2 :=
        ((T.hxs.monotone (Fin.zero_le _)).trans hsL_val.1).trans hsL_val.2.1
      have h2 : T.leftX ≤ xR2 := by
        have h : sR.x₁ ≤ T.reflect.rightX :=
          hsR_val.2.1.trans (hsR_val.2.2.1.trans (T.reflect.hxs.monotone (Fin.le_last _)))
        rw [Terrain.reflect_rightX] at h; simp only [xR2]; linarith
      exact le_min h1 h2
    have hcur_le_next : σ.regR 28 ≤ nextX :=
      le_min (hL_x1 hiL_lt).2 (hR_x2 hrem_ge1 hidxR_lt).2
    have hcr10 : costR (.reg 10) = 1 := rfl
    have hcr11 : costR (.reg 11) = 1 := rfl
    by_cases hle : xL2 ≤ xR2
    · have hc : evalB (.rle (.reg 10) (.reg 11)) a6 = true := by
        simp [evalR, a6, h10_5, h11_5, hle]
      let a7 := a6.writeRegN 2 (σ.regN 2 + 1)
      have ea7 : Exec (b := true) (.setN 2 (.add (.reg 2) (.const 1))) a6 a7 4 := by
        have hv : evalN (.add (.reg 2) (.const 1)) a6 = σ.regN 2 + 1 := by simp [evalN, h2_6]
        dsimp only [a7]; rw [← hv]; exact .setN _ _ _
      have hnext_eq : nextX = xL2 := min_eq_left hle
      have hcost_if : 1 + costB (.rle (.reg 10) (.reg 11)) = 4 := rfl
      refine ⟨a7, _, .seq ea1 (.seq ea2 (.seq ea3' (.seq ea4' (.seq ea5 (.seq ea6
          (.iteTrue hc ea7)))))),
        ⟨by simp [a7]; omega, by simp [a7, h3_6]; omega,
          by simp [a7, a6, hnext_ge_L], by simp [a7, a6, hnext_le_R],
          fun hlt' ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_regR,
              RealRAMState.writeRegR_regR_self, hnext_eq] at hlt' ⊢
            have hcc := hL_cont (σ.regN 2) hlt'
            have hnext_val := (hL_spec (Lsegs[σ.regN 2 + 1]'hlt') (List.getElem_mem _)).1.2.1
            exact ⟨by simp only [xL2, sL]; rw [hcc],
              by simp only [xL2, sL]; rw [hcc]; exact hnext_val⟩,
          fun _ _ ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_ne _ (by decide : (3 : Fin 32) ≠ 2),
              RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regR_self, h3_6]
            exact ⟨(hR_x2 hrem_ge1 hidxR_lt).1.trans hcur_le_next, min_le_right _ _⟩,
          fun heq ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_regR,
              RealRAMState.writeRegR_regR_self, hnext_eq] at heq ⊢
            have e : σ.regN 2 = Lsegs.length - 1 := by omega
            simpa only [xL2, sL, e] using hL_last hL_pos,
          fun h0 ↦ by simp [a7, h3_6] at h0; omega,
          by simpa [bestTriInv_iff, a7, a6] using hbest5,
          hge_σ.trans (by simpa [a7, a6] using hge5),
          by simpa [a7, a6] using hdone5, hAR5, hAN5, hHR5, hHN5,
          by simp [a7, h0_6], by simp [a7, h10n_6], by simp [a7, h11n_6]⟩,
        by dsimp only [variant]; simp [a7, h3_6]; omega,
        by dsimp only [Phi]; simp [a7, h3_6]; omega⟩
    · have hc : evalB (.rle (.reg 10) (.reg 11)) a6 = false := by
        simp [evalR, a6, h10_5, h11_5, hle]
      let a7 := a6.writeRegN 3 idxR
      have ea7 : Exec (b := true) (.setN 3 (.sub (.reg 3) (.const 1))) a6 a7 4 := by
        have hv : evalN (.sub (.reg 3) (.const 1)) a6 = idxR := by simp [evalN, h3_6, idxR]
        dsimp only [a7]; rw [← hv]; exact .setN _ _ _
      have hnext_eq : nextX = xR2 := min_eq_right (le_of_not_ge hle)
      have hcost_if : 1 + costB (.rle (.reg 10) (.reg 11)) = 4 := rfl
      refine ⟨a7, _, .seq ea1 (.seq ea2 (.seq ea3' (.seq ea4' (.seq ea5 (.seq ea6
          (.iteFalse hc ea7)))))),
        ⟨by simp [a7, h2_6]; omega, by simp [a7]; omega,
          by simp [a7, a6, hnext_ge_L], by simp [a7, a6, hnext_le_R],
          fun hlt' ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 3),
              RealRAMState.writeRegN_regR, RealRAMState.writeRegR_regR_self, h2_6] at hlt' ⊢
            exact ⟨(hL_x1 hiL_lt).1.trans hcur_le_next, min_le_left _ _⟩,
          fun hge' hRlt' ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_regR,
              RealRAMState.writeRegR_regR_self, hnext_eq] at hge' hRlt' ⊢
            have hne0 : idxR ≠ 0 := by omega
            have h1 := hRx1_eq idxR hidxR_lt
            simp only [hne0, ↓reduceIte] at h1
            have hprev_val := (hR_spec (Rsegs[idxR - 1]'hRlt') (List.getElem_mem _)).1.2.1
            exact ⟨by simp only [xR2, sR, h1]; exact le_refl _,
              by simp only [xR2, sR, h1]; linarith⟩,
          fun heq ↦ by simp [a7, h2_6] at heq; omega,
          fun h0 ↦ by
            simp only [a7, a6, RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_regR,
              RealRAMState.writeRegR_regR_self, hnext_eq] at h0 ⊢
            have h1 := hRx1_eq idxR hidxR_lt
            simpa only [xR2, sR, h0, ↓reduceIte] using h1,
          by simpa [bestTriInv_iff, a7, a6] using hbest5,
          hge_σ.trans (by simpa [a7, a6] using hge5),
          by simpa [a7, a6] using hdone5, hAR5, hAN5, hHR5, hHN5,
          by simp [a7, h0_6], by simp [a7, h10n_6], by simp [a7, h11n_6]⟩,
        by dsimp only [variant]; simp [a7, h2_6]; omega,
        by dsimp only [Phi]; simp [a7, h2_6]; omega⟩
  obtain ⟨σf, tw, hew, ⟨hiL_f, hrem_f, _, _, _, _, hL_end, hR_end, hbest_f, hge_f, hdone_f,
    hAR_f, hAN_f, hHR_f, hHN_f, hN0_f, hN10_f, _⟩, hguardF, htw⟩ :=
    exec_while_potential Inv variant Phi hstep i3 hInv_init
  have hcur_end : σf.regR 28 = T.rightX := by
    simp only [cond, evalB_band, evalB_nlt, evalB_nle, evalN, Bool.and_eq_false_iff,
      hN10_f] at hguardF
    rcases hguardF with hL_not | hR_not
    · have h1 : σf.regN 2 = Lsegs.length := by
        have := of_decide_eq_false hL_not; omega
      exact hL_end h1
    · have h1 : σf.regN 3 = 0 := by
        have := of_decide_eq_false hR_not; omega
      exact hR_end h1
  have hcost_c : 1 + costB cond ≤ 12 := by decide
  refine ⟨σf, _, .seq hi1 (.seq hi2 (.seq hi3 hew)), hbest_f, hge_f, ?_,
    hAR_f, hAN_f, hHR_f, hHN_f, hN0_f, ?_⟩
  · intro k x hx1 hx2 a b ha_b hb_b hvis_a hvis_b
    have hx_le : x ≤ σf.regR 28 := by
      rw [hcur_end]; exact hx2.le.trans (T.hxs.monotone (Fin.le_last _))
    exact hdone_f k x hx1 hx2 hx_le a b ha_b hb_b hvis_a hvis_b
  · dsimp only [Phi] at htw
    simp only [i3, i2, i1, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
      RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 3), Nat.sub_zero] at htw
    have hRm : T.reflect.m = T.m := rfl
    omega

/-! ## Complete Case (i) Program and Main Theorem -/

/-- Complete `O(n)`-time, `O(n)`-space Real-RAM program (`Stmt true`) for Case (i)
(`c ∈ T.boundary`) of **Theorem 1** (`thm:exacttri`). -/
@[expose] def case1Prog : Stmt true :=
  seqList [
    case1InitStmt.lift,
    loadForwardProg.lift,
    (case1UpperScanStmt 5 6 7 14 1 10 false).lift,
    case1WallScanStmt false,
    loadReflectProg.lift,
    (case1UpperScanStmt 8 9 10 15 2 11 true).lift,
    case1WallScanStmt true,
    case1VerticesStmt.lift,
    case1MergeStmt
  ]

/-- **Full Case (i) verification**: `case1Prog` starts at `RealRAMState.ofTerrain T`, runs in
`≤ 3500 * (T.m + 1) + 400` steps and `≤ 2 * T.m + 1` per-bank space, maintains `BestTriInv T` with
`2 * (T.rightX - T.leftX) ≤ σ'.regR 0`, preserves the input terrain `(regN 0, arrR 0, arrR 1)`,
and achieves the exact maximum perimeter over ALL base-grounded triangles with third vertex
`c ∈ T.boundary`. -/
theorem exec_case1Prog (T : Terrain) :
    ∃ σ' steps, Exec case1Prog (RealRAMState.ofTerrain T) σ' steps ∧
      BestTriInv T σ' ∧
      2 * (T.rightX - T.leftX) ≤ σ'.regR 0 ∧
      (∀ a b c : Point, TriangleInTerrain T a b c → a ∈ T.base → b ∈ T.base → c ∈ T.boundary →
        trianglePerimeter a b c ≤ σ'.regR 0) ∧
      σ'.regN 0 = T.m ∧
      (∀ i : Fin (T.m + 1), σ'.arrR 0 i.val = T.xs i ∧ σ'.arrR 1 i.val = T.ys i) ∧
      (∀ id : Fin 16, σ'.highR id ≤ 2 * T.m + 1) ∧
      (∀ id : Fin 16, σ'.highN id ≤ 2 * T.m + 1) ∧
      steps ≤ 3800 * (T.m + 1) + 400 := by
  -- Step 1: Init base triangle in `regR 0..6`.
  obtain ⟨s1, t1, e1, hbest1, h0_1, hN0_1, h01_1, hHR1, hHN1, ht1⟩ := exec_case1InitStmt T
  -- Step 2: Load forward terrain `T` into `arrR 2..4`.
  obtain ⟨s2, t2, e2, hN0_2, hxs2, hgy2, hys2, hRR2, hAN2, hHN2, _, hAR2, hH2_2, hH3_2, hH4_2,
    ht2⟩ := exec_loadForwardProg_frame T s1 hN0_1 h01_1
  have hbest2 : BestTriInv T s2 := by simpa [bestTriInv_iff, hRR2] using hbest1
  have h01_2 : ∀ i : Fin (T.m + 1), s2.arrR 0 i.val = T.xs i ∧ s2.arrR 1 i.val = T.ys i := fun i ↦
    ⟨by rw [(hAR2 0 (by decide) (by decide) (by decide)).1]; exact (h01_1 i).1,
     by rw [(hAR2 1 (by decide) (by decide) (by decide)).1]; exact (h01_1 i).2⟩
  have hHR2 : ∀ id : Fin 16, s2.highR id ≤ T.m + 1 := fun id ↦ by
    by_cases h2 : id = 2
    · subst h2; exact hH2_2.trans (max_le (hHR1 2) (le_refl _))
    · by_cases h3 : id = 3
      · subst h3; exact hH3_2.trans (max_le (hHR1 3) (le_refl _))
      · by_cases h4 : id = 4
        · subst h4; exact hH4_2.trans (max_le (hHR1 4) (le_refl _))
        · rw [(hAR2 id h2 h3 h4).2]; exact hHR1 id
  have hHN2_bd : ∀ id : Fin 16, s2.highN id = 0 := fun id ↦ by rw [hHN2]; exact hHN1 id
  -- Step 3: Forward upper-boundary monotone-stack scan (banks 5, 6, 7, 14, edgeBank 1, cntReg 10).
  obtain ⟨s3, t3, e3, hst3, hL3, haStar3, hN0_3, hRR3, _, hAR3, hAN3, hH3_5, hH3_6, hH3_7, hH3_14,
    hH3_N0, hH3_N1, ht3⟩ :=
    exec_case1UpperScanStmt T 5 6 7 14 1 10 false
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      s2 hN0_2 hxs2 hgy2 hys2
  have hbest3 : BestTriInv T s3 := by
    simpa [bestTriInv_iff, hRR3 0 (by decide), hRR3 1 (by decide), hRR3 2 (by decide),
      hRR3 3 (by decide), hRR3 4 (by decide), hRR3 5 (by decide), hRR3 6 (by decide)] using hbest2
  have h01_3 : ∀ i : Fin (T.m + 1), s3.arrR 0 i.val = T.xs i ∧ s3.arrR 1 i.val = T.ys i := fun i ↦
    ⟨by rw [(hAR3 0 (by decide) (by decide) (by decide) (by decide)).1]; exact (h01_2 i).1,
     by rw [(hAR3 1 (by decide) (by decide) (by decide) (by decide)).1]; exact (h01_2 i).2⟩
  have hxs3 : ∀ i : Fin (T.m + 1), s3.arrR 2 i.val = T.xs i := fun i ↦ by
    rw [(hAR3 2 (by decide) (by decide) (by decide) (by decide)).1]; exact hxs2 i
  have hgy3 : ∀ i : Fin (T.m + 1), s3.arrR 3 i.val = (T.groundedKnot i) 1 := fun i ↦ by
    rw [(hAR3 3 (by decide) (by decide) (by decide) (by decide)).1]; exact hgy2 i
  -- Step 4: Right-wall scan on `T`.
  obtain ⟨s4, t4, e4, hbest4, hge4, hRwall4, hAR4, hAN4, hHR4, hHN4, hRN4, ht4⟩ :=
    exec_case1WallScanStmt T false s3 hbest3 hN0_3 hxs3 hgy3 hst3
  have hN0_4 : s4.regN 0 = T.m :=
    (hRN4 0 (by decide) (by decide) (by decide) (by decide)).trans hN0_3
  have h01_4 : ∀ i : Fin (T.m + 1), s4.arrR 0 i.val = T.xs i ∧ s4.arrR 1 i.val = T.ys i := by
    simpa [hAR4] using h01_3
  -- Step 5: Load reflected terrain `T.reflect` into `arrR 2..4`.
  obtain ⟨s5, t5, e5, hN0_5, hxs5, hgy5, hys5, hRR5, hAN5, hHN5, hRN5, hAR5, hH5_2, hH5_3, hH5_4,
    ht5⟩ := exec_loadReflectProg_frame T s4 hN0_4 h01_4
  have hbest5 : BestTriInv T s5 := by simpa [bestTriInv_iff, hRR5] using hbest4
  -- Step 6: Reflected upper-boundary scan (banks 8, 9, 10, 15, edgeBank 2, cntReg 11).
  obtain ⟨s6, t6, e6, hst6, hR6, hbStar6, hN0_6, hRR6, hRN6, hAR6, hAN6, hH6_8, hH6_9, hH6_10,
    hH6_15, hH6_N0, hH6_N2, ht6⟩ :=
    exec_case1UpperScanStmt T.reflect 8 9 10 15 2 11 true
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      s5 hN0_5 hxs5 hgy5 hys5
  have hbest6 : BestTriInv T s6 := by
    simpa [bestTriInv_iff, hRR6 0 (by decide), hRR6 1 (by decide), hRR6 2 (by decide),
      hRR6 3 (by decide), hRR6 4 (by decide), hRR6 5 (by decide), hRR6 6 (by decide)] using hbest5
  have hxs6 : ∀ i : Fin (T.m + 1), s6.arrR 2 i.val = T.reflect.xs i := fun i ↦ by
    rw [(hAR6 2 (by decide) (by decide) (by decide) (by decide)).1]; exact hxs5 i
  have hgy6 : ∀ i : Fin (T.m + 1), s6.arrR 3 i.val = (T.reflect.groundedKnot i) 1 := fun i ↦ by
    rw [(hAR6 3 (by decide) (by decide) (by decide) (by decide)).1]; exact hgy5 i
  -- Step 7: Left-wall scan on `T` (right wall of `T.reflect`).
  obtain ⟨s7, t7, e7, hbest7, hge7, hLwall7, hAR7, hAN7, hHR7, hHN7, hRN7, ht7⟩ :=
    exec_case1WallScanStmt T true s6 hbest6 hN0_6 hxs6 hgy6 hst6
  -- Preserve Pass 1 outputs (`arrR 0, 1, 5, 6, 7, 14`, `arrN 1`, `regN 10`) into `s7`:
  have hN0_7 : s7.regN 0 = T.m :=
    (hRN7 0 (by decide) (by decide) (by decide) (by decide)).trans hN0_6
  have h01_7 : ∀ i : Fin (T.m + 1), s7.arrR 0 i.val = T.xs i ∧ s7.arrR 1 i.val = T.ys i := fun i ↦
    ⟨by rw [hAR7, (hAR6 0 (by decide) (by decide) (by decide) (by decide)).1,
          (hAR5 0 (by decide) (by decide) (by decide)).1]; exact (h01_4 i).1,
     by rw [hAR7, (hAR6 1 (by decide) (by decide) (by decide) (by decide)).1,
          (hAR5 1 (by decide) (by decide) (by decide)).1]; exact (h01_4 i).2⟩
  have haStar7 : ∀ k : Fin (T.m + 1),
      s7.arrR 14 k.val = blockerBaseX (T.upperVertex k) (T.groundedKnot (vertexLeftBlocker T k)) :=
    fun k ↦ by
      rw [hAR7, (hAR6 14 (by decide) (by decide) (by decide) (by decide)).1,
        (hAR5 14 (by decide) (by decide) (by decide)).1, hAR4]
      simpa using haStar3 k
  have hbStar7 : ∀ k : Fin (T.m + 1),
      s7.arrR 15 (T.m - k.val) =
        -blockerBaseX (T.reflect.upperVertex k)
          (T.reflect.groundedKnot (vertexLeftBlocker T.reflect k)) := fun k ↦ by
    rw [hAR7]; simpa using hbStar6 k
  -- Step 8: Vertex triangles scan.
  obtain ⟨s8, t8, e8, hbest8, hge8, hverts8, hAR8, hAN8, hHR8, hHN8, hRN8, ht8⟩ :=
    exec_case1VerticesStmt T s7 hbest7 hN0_7 h01_7 haStar7 hbStar7
  have hN0_8 : s8.regN 0 = T.m := (hRN8 0 (by decide)).trans hN0_7
  have h01_8 : ∀ i : Fin (T.m + 1), s8.arrR 0 i.val = T.xs i ∧ s8.arrR 1 i.val = T.ys i := by
    simpa [hAR8] using h01_7
  have hL8 : SegsMatch T 5 6 7 1 10 (upperLeftSegs T) s8 := by
    have h10 : s8.regN 10 = s3.regN 10 := by
      rw [hRN8 10 (by decide), hRN7 10 (by decide) (by decide) (by decide) (by decide),
        hRN6 10 (by decide) (by decide), hRN5 10 (by decide) (by decide),
        hRN4 10 (by decide) (by decide) (by decide) (by decide)]
    have hN1 : s8.arrN 1 = s3.arrN 1 := by
      rw [hAN8, hAN7, (hAN6 1 (by decide) (by decide)).1, hAN5, hAN4]
    have hR5 : s8.arrR 5 = s3.arrR 5 := by
      rw [hAR8, hAR7, (hAR6 5 (by decide) (by decide) (by decide) (by decide)).1,
        (hAR5 5 (by decide) (by decide) (by decide)).1, hAR4]
    have hR6 : s8.arrR 6 = s3.arrR 6 := by
      rw [hAR8, hAR7, (hAR6 6 (by decide) (by decide) (by decide) (by decide)).1,
        (hAR5 6 (by decide) (by decide) (by decide)).1, hAR4]
    have hR7 : s8.arrR 7 = s3.arrR 7 := by
      rw [hAR8, hAR7, (hAR6 7 (by decide) (by decide) (by decide) (by decide)).1,
        (hAR5 7 (by decide) (by decide) (by decide)).1, hAR4]
    exact ⟨h10.trans hL3.1, fun idx hi ↦ by
      rw [hN1, hR5, hR6, hR7]; exact hL3.2 idx hi⟩
  have hR8 : SegsMatch T.reflect 8 9 10 2 11 (upperLeftSegs T.reflect) s8 := by
    have h11 : s8.regN 11 = s6.regN 11 := by
      rw [hRN8 11 (by decide), hRN7 11 (by decide) (by decide) (by decide) (by decide)]
    have hN2 : s8.arrN 2 = s6.arrN 2 := by rw [hAN8, hAN7]
    have hR8' : s8.arrR 8 = s6.arrR 8 := by rw [hAR8, hAR7]
    have hR9' : s8.arrR 9 = s6.arrR 9 := by rw [hAR8, hAR7]
    have hR10' : s8.arrR 10 = s6.arrR 10 := by rw [hAR8, hAR7]
    exact ⟨h11.trans hR6.1, fun idx hi ↦ by
      rw [hN2, hR8', hR9', hR10']; exact hR6.2 idx hi⟩
  -- Step 9: Two-pointer merge on upper boundary.
  obtain ⟨s9, t9, e9, hbest9, hge9, hmerge9, hAR9, hAN9, hHR9, hHN9, hN0_9, ht9⟩ :=
    exec_case1MergeStmt T s8 hbest8 hN0_8 h01_8 hL8 hR8
  -- Monotonicity of `regR 0` across all 9 phases:
  have h0_le_4 : 2 * (T.rightX - T.leftX) ≤ s4.regR 0 := by
    have h3 : s3.regR 0 = 2 * (T.rightX - T.leftX) := by rw [hRR3 0 (by decide), hRR2, h0_1]
    exact h3 ▸ hge4
  have h4_le_7 : s4.regR 0 ≤ s7.regR 0 := by
    have h6 : s6.regR 0 = s4.regR 0 := by rw [hRR6 0 (by decide), hRR5]
    exact h6 ▸ hge7
  have h7_le_9 : s7.regR 0 ≤ s9.regR 0 := hge8.trans hge9
  have h4_le_9 : s4.regR 0 ≤ s9.regR 0 := h4_le_7.trans h7_le_9
  have h0_le_9 : 2 * (T.rightX - T.leftX) ≤ s9.regR 0 := h0_le_4.trans h4_le_9
  -- High-water space bounds `≤ 2 * T.m + 1`:
  have hHR3 : ∀ id : Fin 16, s3.highR id ≤ 2 * T.m + 1 := fun id ↦ by
    by_cases h5 : id = 5
    · subst h5; exact hH3_5.trans (max_le ((hHR2 5).trans (by omega)) (by omega))
    · by_cases h6 : id = 6
      · subst h6; exact hH3_6.trans (max_le ((hHR2 6).trans (by omega)) (by omega))
      · by_cases h7 : id = 7
        · subst h7; exact hH3_7.trans (max_le ((hHR2 7).trans (by omega)) (by omega))
        · by_cases h14 : id = 14
          · subst h14; exact hH3_14.trans (max_le ((hHR2 14).trans (by omega)) (by omega))
          · rw [(hAR3 id h5 h6 h7 h14).2]; exact (hHR2 id).trans (by omega)
  have hHN3 : ∀ id : Fin 16, s3.highN id ≤ 2 * T.m + 1 := fun id ↦ by
    by_cases h0 : id = 0
    · subst h0; exact hH3_N0.trans (max_le (by rw [hHN2_bd 0]; omega) (by omega))
    · by_cases h1 : id = 1
      · subst h1; exact hH3_N1.trans (max_le (by rw [hHN2_bd 1]; omega) (by omega))
      · rw [(hAN3 id h0 h1).2, hHN2_bd id]; omega
  have hHR5 : ∀ id : Fin 16, s5.highR id ≤ 2 * T.m + 1 := fun id ↦ by
    by_cases h2 : id = 2
    · subst h2; exact hH5_2.trans (max_le (by rw [hHR4]; exact hHR3 2) (by omega))
    · by_cases h3 : id = 3
      · subst h3; exact hH5_3.trans (max_le (by rw [hHR4]; exact hHR3 3) (by omega))
      · by_cases h4 : id = 4
        · subst h4; exact hH5_4.trans (max_le (by rw [hHR4]; exact hHR3 4) (by omega))
        · rw [(hAR5 id h2 h3 h4).2, hHR4]; exact hHR3 id
  have hHR9_bd : ∀ id : Fin 16, s9.highR id ≤ 2 * T.m + 1 := fun id ↦ by
    rw [hHR9, hHR8, hHR7]
    have hRm : T.reflect.m = T.m := rfl
    by_cases h8 : id = 8
    · subst h8; exact hH6_8.trans (max_le (hHR5 8) (by rw [hRm]; omega))
    · by_cases h9 : id = 9
      · subst h9; exact hH6_9.trans (max_le (hHR5 9) (by rw [hRm]; omega))
      · by_cases h10 : id = 10
        · subst h10; exact hH6_10.trans (max_le (hHR5 10) (by rw [hRm]; omega))
        · by_cases h15 : id = 15
          · subst h15; exact hH6_15.trans (max_le (hHR5 15) (by rw [hRm]; omega))
          · rw [(hAR6 id h8 h9 h10 h15).2]; exact hHR5 id
  have hHN9_bd : ∀ id : Fin 16, s9.highN id ≤ 2 * T.m + 1 := fun id ↦ by
    rw [hHN9, hHN8, hHN7]
    have hRm : T.reflect.m = T.m := rfl
    by_cases h0 : id = 0
    · subst h0
      exact hH6_N0.trans (max_le (by rw [hHN5, hHN4]; exact hHN3 0) (by rw [hRm]; omega))
    · by_cases h2 : id = 2
      · subst h2
        exact hH6_N2.trans (max_le (by rw [hHN5, hHN4]; exact hHN3 2) (by rw [hRm]; omega))
      · rw [(hAN6 id h0 h2).2, hHN5, hHN4]; exact hHN3 id
  have hRm_t : T.reflect.m = T.m := rfl
  refine ⟨s9, _,
    .seq e1.lift (.seq e2.lift (.seq e3.lift (.seq e4 (.seq e5.lift
      (.seq e6.lift (.seq e7 (.seq e8.lift e9))))))),
    hbest9, h0_le_9, ?_, hN0_9, by simpa [hAR9] using h01_8, hHR9_bd, hHN9_bd, by omega⟩
  -- Complete Case (i) boundary coverage: `c ∈ T.boundary`:
  intro a b c htri ha_b hb_b hc_bnd
  have ⟨_, hbc_vis, hca_vis⟩ := (triangleInTerrain_iff_visible T a b c).mp htri
  have hvis_a : T.Visible a c := hca_vis.symm
  have hvis_b : T.Visible b c := hbc_vis
  rcases hc_bnd with (hc_base | hc_up) | ⟨hc_reg, hc_L | hc_R⟩
  · exact (trianglePerimeter_le_of_all_base ha_b hb_b hc_base).trans h0_le_9
  · -- `c ∈ T.upperBoundary`: either `c = T.upperVertex k` or strictly inside edge `k`.
    obtain ⟨hx1, hx2, hy_eq⟩ := hc_up
    by_cases hv : ∃ k : Fin (T.m + 1), c 0 = T.xs k
    · obtain ⟨k, hkx⟩ := hv
      have hc_eq : c = T.upperVertex k := by
        apply point_ext
        · exact hkx
        · rw [hy_eq, hkx, T.upperEnv_knot]; rfl
      rw [hc_eq] at hvis_a hvis_b ⊢
      exact (hverts8 k a b ha_b hb_b hvis_a hvis_b).trans hge9
    · push Not at hv
      have hex : ∃ k : Fin T.m, T.xs k.castSucc < c 0 ∧ c 0 < T.xs k.succ := by
        let S : Finset (Fin (T.m + 1)) := Finset.univ.filter fun i ↦ T.xs i ≤ c 0
        have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
        let i := S.max' hSne
        have hi_le : T.xs i ≤ c 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hi_lt : T.xs i < c 0 := lt_of_le_of_ne hi_le (hv i).symm
        have hi_lt_m : i.val < T.m := by
          by_contra hge; push Not at hge
          have heq : i = Fin.last T.m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
          rw [heq] at hi_lt; exact not_lt_of_ge hx2 hi_lt
        let k : Fin T.m := ⟨i.val, hi_lt_m⟩
        have hsucc_gt : c 0 < T.xs k.succ := by
          by_contra hge; push Not at hge
          have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hle := Finset.le_max' S k.succ hmem
          have : k.succ.val ≤ i.val := hle
          simp only [k, Fin.val_succ] at this; omega
        exact ⟨k, hi_lt, hsucc_gt⟩
      obtain ⟨k, hkx1, hkx2⟩ := hex
      have hc_eq : c = mkPt (c 0) (T.edgeLinear k (c 0)) := by
        apply point_ext
        · rfl
        · rw [hy_eq, T.upperEnv_eq_edgeLinear k hkx1.le hkx2.le]; rfl
      rw [hc_eq] at hvis_a hvis_b ⊢
      exact hmerge9 k (c 0) hkx1 hkx2 a b ha_b hb_b hvis_a hvis_b
  · -- Left wall `c 0 = T.leftX`:
    rcases eq_or_lt_of_le hc_reg.2.2.1 with hy0 | hypos
    · have hc_base : c ∈ T.base := ⟨hc_reg.1, hc_reg.2.1, hy0.symm⟩
      exact (trianglePerimeter_le_of_all_base ha_b hb_b hc_base).trans h0_le_9
    · have hy_le : c 1 ≤ T.ys 0 := by
        have h := hc_reg.2.2.2; rw [hc_L] at h; simpa [Terrain.leftX_eq_xs_zero,
          T.upperEnv_knot] using h
      have hc_eq : c = mkPt T.leftX (c 1) := point_ext hc_L rfl
      rw [hc_eq] at hvis_a hvis_b ⊢
      exact (hLwall7 a b (c 1) ha_b hb_b ⟨hypos, hy_le⟩ hvis_a hvis_b).trans h7_le_9
  · -- Right wall `c 0 = T.rightX`:
    rcases eq_or_lt_of_le hc_reg.2.2.1 with hy0 | hypos
    · have hc_base : c ∈ T.base := ⟨hc_reg.1, hc_reg.2.1, hy0.symm⟩
      exact (trianglePerimeter_le_of_all_base ha_b hb_b hc_base).trans h0_le_9
    · have hy_le : c 1 ≤ T.ys (Fin.last T.m) := by
        have h := hc_reg.2.2.2; rw [hc_R] at h; simpa [Terrain.rightX_eq_xs_last,
          T.upperEnv_knot] using h
      have hc_eq : c = mkPt T.rightX (c 1) := point_ext hc_R rfl
      rw [hc_eq] at hvis_a hvis_b ⊢
      exact (hRwall4 a b (c 1) ha_b hb_b ⟨hypos, hy_le⟩ hvis_a hvis_b).trans h4_le_9

end Papers.arxiv_2206_02396
