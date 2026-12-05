module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.DiameterPass
public import Papers.arxiv_2206_02396.ExactTriangleCase1Upper
public import Papers.arxiv_2206_02396.RealRAMHoare

/-!
# Real-RAM Upper-Boundary Monotone-Stack Scan for Theorem 1 Case (i)

This module implements and verifies the single `O(m)` pure Real-RAM (`Stmt false`) monotone-stack
pass `case1UpperScanStmt` for Case (i) (`c ∈ T.boundary`) of **Theorem 1** (`thm:exacttri`,
`main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):

* Emits the exact `upperLeftSegs` array (`≤ 2 * T'.m` contiguous segments) in `O(m)` time.
* Computes exact vertex left blockers `a*(v_k)` (or reflected `-b*(v_k)`) in `aStarBank`.
* Leaves the final monotone stack `S_fin` in `arrN 0[0 .. regN 1 - 1]` for the wall scan.

## Main definitions

* `Papers.arxiv_2206_02396.edgeHitXExpr`
* `Papers.arxiv_2206_02396.vertexBlockerBaseXStmt`
* `Papers.arxiv_2206_02396.case1PopLoop`
* `Papers.arxiv_2206_02396.case1UpperScanStmt`
* `Papers.arxiv_2206_02396.SegsMatch`

## Main results

* `Papers.arxiv_2206_02396.exec_case1UpperScanStmt`
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Case (i) Single Monotone-Stack Upper-Boundary Scan (`Stmt false`) -/

/-- Expression computing `(rayEdgeHit (Q u) (Q w) v₁ v₂) 0` from active terrain arrays
`(arrR 2 = xs, arrR 3 = gy, arrR 4 = ys)`, with `u = regN 3`, `w = regN 4`, `k - 1 = regN 6`,
`k = regN 2`. -/
@[expose] def edgeHitXExpr : RExpr :=
  let c1 := RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
    (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 6)) (.load 4 (.reg 6))
  let c2 := RExpr.cross2Expr (.load 2 (.reg 3)) (.load 3 (.reg 3))
    (.load 2 (.reg 4)) (.load 3 (.reg 4)) (.load 2 (.reg 2)) (.load 4 (.reg 2))
  .add (.load 2 (.reg 6))
    (.mul (.div c1 (.sub c1 c2)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))

/-- Evaluation formula for `edgeHitXExpr`. -/
theorem evalR_edgeHitXExpr_eq (σ : RealRAMState) :
    let u := mkPt (σ.arrR 2 (σ.regN 3)) (σ.arrR 3 (σ.regN 3))
    let w := mkPt (σ.arrR 2 (σ.regN 4)) (σ.arrR 3 (σ.regN 4))
    let e₁ := mkPt (σ.arrR 2 (σ.regN 6)) (σ.arrR 4 (σ.regN 6))
    let e₂ := mkPt (σ.arrR 2 (σ.regN 2)) (σ.arrR 4 (σ.regN 2))
    evalR edgeHitXExpr σ = (rayEdgeHit u w e₁ e₂) 0 := by
  simp only [edgeHitXExpr, evalR, evalN, evalR_cross2, rayEdgeHit_zero, mkPt_zero]

/-- Compute `blockerBaseX (v_k) (Q uTop)` into `regR 10` (`k = regN 2`, `uTop = regN 3`, active
terrain in `arrR 2, 3, 4`). -/
@[expose] def vertexBlockerBaseXStmt : Stmt false :=
  .ite (BExpr.req (.load 3 (.reg 3)) (.const 0))
    (.setR 10 (.load 2 (.reg 3)))
    (.setR 10 (.sub (.load 2 (.reg 2))
      (.mul (.load 4 (.reg 2))
        (.div (.sub (.load 2 (.reg 2)) (.load 2 (.reg 3)))
              (.sub (.load 4 (.reg 2)) (.load 3 (.reg 3)))))))

/-- Inner pop loop for Case (i) upper-boundary scan: pops stack elements while
`2 ≤ regN 1 ∧ cross2(Q st[top-2], Q st[top-1], Q k) ≤ 0`, emitting every popped segment after
the first pop into `(edgeBank, segX2Bank, segULxBank, segULyBank)` at `regN cntReg`. -/
@[expose] def case1PopLoop (segX2Bank segULxBank segULyBank : Fin 16) (edgeBank : Fin 16)
    (cntReg : Fin 32) : Stmt false :=
  .whileLoop popLoopCond (seqList [
    .setN 3 (.load 0 (.sub (.reg 1) (.const 2))),
    .setN 4 (.load 0 (.sub (.reg 1) (.const 1))),
    Stmt.ifThen (.neq (.reg 7) (.const 1)) (seqList [
      .setR 11 edgeHitXExpr,
      .storeN edgeBank (.reg cntReg) (.reg 6),
      .storeR segX2Bank (.reg cntReg) (.reg 11),
      .storeR segULxBank (.reg cntReg) (.load 2 (.reg 4)),
      .storeR segULyBank (.reg cntReg) (.load 3 (.reg 4)),
      .setN cntReg (.add (.reg cntReg) (.const 1))
    ]),
    .setN 7 (.const 1),
    .setN 1 (.sub (.reg 1) (.const 1))
  ])

/-- Single `O(m)` pure Real-RAM (`Stmt false`) monotone-stack scan on the active terrain `T'`
loaded in `(regN 0 = T'.m, arrR 2 = T'.xs, arrR 3 = Q'.y, arrR 4 = T'.ys)`.
* Emits the exact `upperLeftSegs T'` sequence (`0 .. regN cntReg - 1`) into
  `(edgeBank, segX2Bank, segULxBank, segULyBank)`.
* Stores `a*(v_k)` (when `isReflect = false`) at `aStarBank[k]`, or `-a*(v'_k)` (when
  `isReflect = true`) at `aStarBank[m - k]`.
* Leaves the final monotone stack `S_fin` in `arrN 0[0 .. regN 1 - 1]`. -/
@[expose] def case1UpperScanStmt (segX2Bank segULxBank segULyBank aStarBank : Fin 16)
    (edgeBank : Fin 16) (cntReg : Fin 32) (isReflect : Bool) : Stmt false :=
  seqList [
    .storeN 0 (.const 0) (.const 0),
    .setN 1 (.const 1),
    .setN 2 (.const 1),
    .setN cntReg (.const 0),
    (if isReflect then .storeR aStarBank (.reg 0) (.neg (.load 2 (.const 0)))
     else .storeR aStarBank (.const 0) (.load 2 (.const 0))),
    .whileLoop (.nle (.reg 2) (.reg 0)) (seqList [
      .setN 6 (.sub (.reg 2) (.const 1)),
      .setN 7 (.const 0),
      case1PopLoop segX2Bank segULxBank segULyBank edgeBank cntReg,
      .setN 3 (.load 0 (.sub (.reg 1) (.const 1))),
      vertexBlockerBaseXStmt,
      (if isReflect then
        .storeR aStarBank (.sub (.reg 0) (.reg 2)) (.neg (.reg 10))
       else
        .storeR aStarBank (.reg 2) (.reg 10)),
      .storeN edgeBank (.reg cntReg) (.reg 6),
      .storeR segX2Bank (.reg cntReg) (.load 2 (.reg 2)),
      .ite (.neq (.reg 7) (.const 1))
        (seqList [
          .storeR segULxBank (.reg cntReg) (.load 2 (.reg 3)),
          .storeR segULyBank (.reg cntReg) (.load 3 (.reg 3))
        ])
        (.ite (.neq (.reg 2) (.const 1))
          (seqList [
            .storeR segULxBank (.reg cntReg) (.load 2 (.const 0)),
            .storeR segULyBank (.reg cntReg) (.const 0)
          ])
          (seqList [
            .storeR segULxBank (.reg cntReg)
              (.sub (.load 2 (.reg 6))
                (.div (.mul (.load 4 (.reg 6)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))
                      (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))),
            .storeR segULyBank (.reg cntReg) (.const 0)
          ])),
      .setN cntReg (.add (.reg cntReg) (.const 1)),
      .storeN 0 (.reg 1) (.reg 2),
      .setN 1 (.add (.reg 1) (.const 1)),
      .setN 2 (.add (.reg 2) (.const 1))
    ])
  ]

/-- State predicate asserting that the first `segs.length` entries of
`(edgeBank, segX2Bank, segULxBank, segULyBank)` match `segs : List (LeftBlockerSeg T')`! -/
@[expose] def SegsMatch (T' : Terrain) (segX2Bank segULxBank segULyBank edgeBank : Fin 16)
    (cntReg : Fin 32) (segs : List (LeftBlockerSeg T')) (σ : RealRAMState) : Prop :=
  σ.regN cntReg = segs.length ∧
  ∀ idx (h : idx < segs.length),
    σ.arrN edgeBank idx = (segs[idx]'h).k.val ∧
    σ.arrR segX2Bank idx = (segs[idx]'h).x₂ ∧
    σ.arrR segULxBank idx = (segs[idx]'h).uL 0 ∧
    σ.arrR segULyBank idx = (segs[idx]'h).uL 1

private theorem evalR_edgeHitXExpr {T' : Terrain} {σ : RealRAMState}
    (hxs : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i)
    (hgy : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1)
    (hys : ∀ i : Fin (T'.m + 1), σ.arrR 4 i.val = T'.ys i)
    {u w : Fin (T'.m + 1)} {k : Fin T'.m}
    (hu : σ.regN 3 = u.val) (hw : σ.regN 4 = w.val)
    (hk1 : σ.regN 6 = k.castSucc.val) (hk2 : σ.regN 2 = k.succ.val) :
    evalR edgeHitXExpr σ = (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
      (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0 := by
  have hpt : ∀ i : Fin (T'.m + 1), mkPt (T'.xs i) ((T'.groundedKnot i) 1) = T'.groundedKnot i :=
    fun i ↦ point_ext (by simp [Terrain.groundedKnot_zero_x]) rfl
  have huv : ∀ i : Fin (T'.m + 1), mkPt (T'.xs i) (T'.ys i) = T'.upperVertex i :=
    fun _ ↦ point_ext (by simp) (by simp)
  simp only [edgeHitXExpr, evalR, evalN, hu, hw, hk1, hk2, hxs, hgy, hys, evalR_cross2, hpt, huv,
    rayEdgeHit_zero, Terrain.upperVertex_zero]

private noncomputable def popEmitted (T' : Terrain) (k : Fin T'.m) (flag : Bool) :
    List (Fin (T'.m + 1) × Fin (T'.m + 1)) → List (LeftBlockerSeg T')
  | [] => []
  | (uNext, uCur) :: rest =>
    if flag then
      let xHit := (rayEdgeHit (T'.groundedKnot uNext) (T'.groundedKnot uCur)
        (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
      ⟨k, 0, xHit, T'.groundedKnot uCur⟩ :: popEmitted T' k true rest
    else
      popEmitted T' k true rest

private theorem popEmitted_length_le (T' : Terrain) (k : Fin T'.m) (flag : Bool)
    (l : List (Fin (T'.m + 1) × Fin (T'.m + 1))) :
    (popEmitted T' k flag l).length ≤ l.length := by
  induction l generalizing flag with
  | nil => simp [popEmitted]
  | cons p rest ih =>
    rcases p with ⟨u, w⟩
    cases flag <;> simp only [popEmitted, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · exact (ih true).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih true)

private theorem segsMatch_append_one {T' : Terrain}
    {segX2Bank segULxBank segULyBank edgeBank : Fin 16} {cntReg : Fin 32}
    {segs : List (LeftBlockerSeg T')} {s : LeftBlockerSeg T'} {σ : RealRAMState}
    (hcnt : σ.regN cntReg = segs.length + 1)
    (hold : ∀ idx (h : idx < segs.length),
      σ.arrN edgeBank idx = (segs[idx]'h).k.val ∧
      σ.arrR segX2Bank idx = (segs[idx]'h).x₂ ∧
      σ.arrR segULxBank idx = (segs[idx]'h).uL 0 ∧
      σ.arrR segULyBank idx = (segs[idx]'h).uL 1)
    (hnew : σ.arrN edgeBank segs.length = s.k.val ∧
      σ.arrR segX2Bank segs.length = s.x₂ ∧
      σ.arrR segULxBank segs.length = s.uL 0 ∧
      σ.arrR segULyBank segs.length = s.uL 1) :
    SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg (segs ++ [s]) σ := by
  refine ⟨by simp [hcnt], fun idx hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : idx < segs.length
  · rw [List.getElem_append_left hlt]; exact hold idx hlt
  · have heq : idx = segs.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simpa using hnew

/-- Exact simulation of `case1PopLoop` generalized over `flag : Bool`
(`σ₀.regN 7 = if flag then 1 else 0`). -/
private theorem exec_case1PopLoop_aux (T' : Terrain)
    (segX2Bank segULxBank segULyBank edgeBank : Fin 16) (cntReg : Fin 32)
    (hX2_ge : 5 ≤ segX2Bank.val) (hULx_ge : 5 ≤ segULxBank.val) (hULy_ge : 5 ≤ segULyBank.val)
    (hX2_ULx : segX2Bank ≠ segULxBank) (hX2_ULy : segX2Bank ≠ segULyBank)
    (hULx_ULy : segULxBank ≠ segULyBank) (hedge0 : edgeBank ≠ 0)
    (hcnt_ge : 10 ≤ cntReg.val) (k : Fin T'.m) :
    ∀ (st₀ : List (Fin (T'.m + 1))) (flag : Bool) (pref : List (LeftBlockerSeg T'))
      (σ₀ : RealRAMState),
      (∀ i : Fin (T'.m + 1), σ₀.arrR 2 i.val = T'.xs i) →
      (∀ i : Fin (T'.m + 1), σ₀.arrR 3 i.val = (T'.groundedKnot i) 1) →
      (∀ i : Fin (T'.m + 1), σ₀.arrR 4 i.val = T'.ys i) →
      σ₀.regN 0 = T'.m → σ₀.regN 2 = k.succ.val → σ₀.regN 6 = k.castSucc.val →
      σ₀.regN 7 = (if flag then 1 else 0) →
      StackMatches T' st₀ σ₀ →
      SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg pref σ₀ →
      let pop := popStack T' k.succ st₀
      ∃ σ' t, Exec (case1PopLoop segX2Bank segULxBank segULyBank edgeBank cntReg) σ₀ σ' t ∧
        StackMatches T' pop.1 σ' ∧
        σ'.regN 7 = (if flag || !pop.2.isEmpty then 1 else 0) ∧
        SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
          (pref ++ popEmitted T' k flag pop.2) σ' ∧
        (∀ r : Fin 32, r ≠ 1 → r ≠ 3 → r ≠ 4 → r ≠ 7 → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
        (∀ r : Fin 32, r ≠ 11 → σ'.regR r = σ₀.regR r) ∧
        (∀ id : Fin 16, id ≠ segX2Bank → id ≠ segULxBank → id ≠ segULyBank →
          σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
        (∀ id : Fin 16, id ≠ edgeBank → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
        σ'.highR segX2Bank ≤ max (σ₀.highR segX2Bank) (pref.length + pop.2.length) ∧
        σ'.highR segULxBank ≤ max (σ₀.highR segULxBank) (pref.length + pop.2.length) ∧
        σ'.highR segULyBank ≤ max (σ₀.highR segULyBank) (pref.length + pop.2.length) ∧
        σ'.highN edgeBank ≤ max (σ₀.highN edgeBank) (pref.length + pop.2.length) ∧
        t ≤ 260 * pop.2.length + 50 := by
  intro st₀
  induction st₀ with
  | nil =>
    intro flag pref σ₀ _ _ _ _ _ _ hN7 hst hseg
    have hcf : evalB popLoopCond σ₀ = false := by
      simp [evalB_popLoopCond, hst.1]
    have hcost : 1 + costB popLoopCond ≤ 50 := by decide
    refine ⟨σ₀, 1 + costB popLoopCond, .whileFalse hcf, hst,
      by simp [hN7], by simpa [popEmitted] using hseg,
      fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
        by simp; omega⟩
  | cons w tl ih =>
    cases tl with
    | nil =>
      intro flag pref σ₀ _ _ _ _ _ _ hN7 hst hseg
      have hcf : evalB popLoopCond σ₀ = false := by
        simp [evalB_popLoopCond, hst.1]
      have hcost : 1 + costB popLoopCond ≤ 50 := by decide
      refine ⟨σ₀, 1 + costB popLoopCond, .whileFalse hcf, hst,
        by simp [hN7], by simpa [popEmitted] using hseg,
        fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
          by simp; omega⟩
    | cons u rest =>
      intro flag pref σ₀ hxs hgy hys hN0 hN2 hN6 hN7 hst hseg
      have htop : σ₀.regN 1 = rest.length + 2 := by simpa using hst.1
      have hst_w : σ₀.arrN 0 (rest.length + 1) = w.val := by
        have h := hst.2 (rest.length + 1) (by simp)
        have e : (w :: u :: rest).length - 1 - (rest.length + 1) = 0 := by simp
        simpa [e] using h
      have hst_u : σ₀.arrN 0 rest.length = u.val := by
        have h := hst.2 rest.length (by simp)
        have e : (w :: u :: rest).length - 1 - rest.length = 1 := by simp
        simpa [e] using h
      have hpt : ∀ i : Fin (T'.m + 1), mkPt (T'.xs i) ((T'.groundedKnot i) 1) = T'.groundedKnot i :=
        fun i ↦ point_ext (by simp [Terrain.groundedKnot_zero_x]) rfl
      have hcond_eq : evalB popLoopCond σ₀ =
          decide (cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) ≤ 0) := by
        simp only [evalB_popLoopCond, htop, hN2]
        have h1 : rest.length + 2 - 2 = rest.length := by omega
        have h2 : rest.length + 2 - 1 = rest.length + 1 := by omega
        rw [h1, h2, hst_u, hst_w, hxs u, hgy u, hxs w, hgy w, hxs k.succ, hgy k.succ,
          hpt u, hpt w, hpt k.succ]
        have hge2 : 2 ≤ rest.length + 2 := by omega
        simp [hge2]
      by_cases hcr : cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k.succ) ≤ 0
      · have hct : evalB popLoopCond σ₀ = true := by rw [hcond_eq, decide_eq_true hcr]
        let s1 := σ₀.writeRegN 3 u.val
        let s2 := s1.writeRegN 4 w.val
        have he1 : Exec (b := false) (.setN 3 (.load 0 (.sub (.reg 1) (.const 2)))) σ₀ s1
            (1 + costN (.load 0 (.sub (.reg 1) (.const 2)))) := by
          have hv : evalN (.load 0 (.sub (.reg 1) (.const 2))) σ₀ = u.val := by
            simp [evalN, htop, hst_u]
          dsimp only [s1]; rw [← hv]; exact .setN _ _ _
        have he2 : Exec (b := false) (.setN 4 (.load 0 (.sub (.reg 1) (.const 1)))) s1 s2
            (1 + costN (.load 0 (.sub (.reg 1) (.const 1)))) := by
          have hv : evalN (.load 0 (.sub (.reg 1) (.const 1))) s1 = w.val := by
            simp [evalN, s1, htop, hst_w]
          dsimp only [s2]; rw [← hv]; exact .setN _ _ _
        have h2_2 : ∀ i : Fin (T'.m + 1), s2.arrR 2 i.val = T'.xs i := hxs
        have h2_3 : ∀ i : Fin (T'.m + 1), s2.arrR 3 i.val = (T'.groundedKnot i) 1 := hgy
        have h2_4 : ∀ i : Fin (T'.m + 1), s2.arrR 4 i.val = T'.ys i := hys
        have h3_eq : s2.regN 3 = u.val := by simp [s2, s1]
        have h4_eq : s2.regN 4 = w.val := by simp [s2]
        have h6_eq : s2.regN 6 = k.castSucc.val := by simp [s2, s1, hN6]
        have h2_eq : s2.regN 2 = k.succ.val := by simp [s2, s1, hN2]
        have hcnt_ne1 : cntReg ≠ 1 := fun h ↦ by subst h; omega
        have hcnt_ne3 : cntReg ≠ 3 := fun h ↦ by subst h; omega
        have hcnt_ne4 : cntReg ≠ 4 := fun h ↦ by subst h; omega
        have hcnt_ne7 : cntReg ≠ 7 := fun h ↦ by subst h; omega
        have hX2_ne2 : segX2Bank ≠ 2 := fun h ↦ by subst h; omega
        have hX2_ne3 : segX2Bank ≠ 3 := fun h ↦ by subst h; omega
        have hX2_ne4 : segX2Bank ≠ 4 := fun h ↦ by subst h; omega
        have hULx_ne2 : segULxBank ≠ 2 := fun h ↦ by subst h; omega
        have hULx_ne3 : segULxBank ≠ 3 := fun h ↦ by subst h; omega
        have hULx_ne4 : segULxBank ≠ 4 := fun h ↦ by subst h; omega
        have hULy_ne2 : segULyBank ≠ 2 := fun h ↦ by subst h; omega
        have hULy_ne3 : segULyBank ≠ 3 := fun h ↦ by subst h; omega
        have hULy_ne4 : segULyBank ≠ 4 := fun h ↦ by subst h; omega
        -- Execute the `if regN 7 = 1` emission block:
        let xHit := (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
          (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
        let newSeg : LeftBlockerSeg T' := ⟨k, 0, xHit, T'.groundedKnot w⟩
        let pref' := if flag then pref ++ [newSeg] else pref
        have hbranch : ∃ s3 t3, Exec (b := false)
            (Stmt.ifThen (.neq (.reg 7) (.const 1)) (seqList [
              .setR 11 edgeHitXExpr,
              .storeN edgeBank (.reg cntReg) (.reg 6),
              .storeR segX2Bank (.reg cntReg) (.reg 11),
              .storeR segULxBank (.reg cntReg) (.load 2 (.reg 4)),
              .storeR segULyBank (.reg cntReg) (.load 3 (.reg 4)),
              .setN cntReg (.add (.reg cntReg) (.const 1))
            ])) s2 s3 t3 ∧
            SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg pref' s3 ∧
            (∀ r : Fin 32, r ≠ cntReg → s3.regN r = s2.regN r) ∧
            (∀ r : Fin 32, r ≠ 11 → s3.regR r = s2.regR r) ∧
            (∀ id : Fin 16, id ≠ segX2Bank → id ≠ segULxBank → id ≠ segULyBank →
              s3.arrR id = s2.arrR id ∧ s3.highR id = s2.highR id) ∧
            (∀ id : Fin 16, id ≠ edgeBank → s3.arrN id = s2.arrN id ∧ s3.highN id = s2.highN id) ∧
            s3.highR segX2Bank ≤ max (s2.highR segX2Bank) (pref.length + 1) ∧
            s3.highR segULxBank ≤ max (s2.highR segULxBank) (pref.length + 1) ∧
            s3.highR segULyBank ≤ max (s2.highR segULyBank) (pref.length + 1) ∧
            s3.highN edgeBank ≤ max (s2.highN edgeBank) (pref.length + 1) ∧
            t3 ≤ 180 := by
          cases flag
          · have hcf7 : evalB (.neq (.reg 7) (.const 1)) s2 = false := by
              simp [evalN, s2, s1, hN7]
            refine ⟨s2, _, .iteFalse hcf7 (.skip s2), ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
              fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
              le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, by decide⟩
            simpa [pref', SegsMatch, s2, s1, hcnt_ne4, hcnt_ne3] using hseg
          · have hct7 : evalB (.neq (.reg 7) (.const 1)) s2 = true := by
              simp [evalN, s2, s1, hN7]
            have hcnt_eq : s2.regN cntReg = pref.length := by
              simp [s2, s1, hcnt_ne4, hcnt_ne3, hseg.1]
            let a1 := s2.writeRegR 11 xHit
            let a2 := a1.writeArrN edgeBank pref.length k.castSucc.val
            let a3 := a2.writeArrR segX2Bank pref.length xHit
            let a4 := a3.writeArrR segULxBank pref.length (T'.groundedKnot w 0)
            let a5 := a4.writeArrR segULyBank pref.length (T'.groundedKnot w 1)
            let a6 := a5.writeRegN cntReg (pref.length + 1)
            have ea1 : Exec (b :=
              false) (.setR 11 edgeHitXExpr) s2 a1 (1 + costR edgeHitXExpr) := by
              have hv := evalR_edgeHitXExpr h2_2 h2_3 h2_4 h3_eq h4_eq h6_eq h2_eq
              dsimp only [a1, xHit]; rw [← hv]; exact .setR _ _ _
            have ea2 : Exec (b := false) (.storeN edgeBank (.reg cntReg) (.reg 6)) a1 a2 3 := by
              have h1 : evalN (.reg cntReg) a1 = pref.length := by simp [evalN, a1, hcnt_eq]
              have h2 : evalN (.reg 6) a1 = k.castSucc.val := by simp [evalN, a1, h6_eq]
              dsimp only [a2]; rw [← h1, ← h2]; exact .storeN _ _ _ _
            have ea3 : Exec (b := false) (.storeR segX2Bank (.reg cntReg) (.reg 11)) a2 a3 3 := by
              have h1 : evalN (.reg cntReg) a2 = pref.length := by simp [evalN, a2, a1, hcnt_eq]
              have h2 : evalR (.reg 11) a2 = xHit := by simp [evalR, a2, a1]
              dsimp only [a3]; rw [← h1, ← h2]; exact .storeR _ _ _ _
            have ea4 : Exec (b := false) (.storeR segULxBank (.reg cntReg) (.load 2 (.reg 4)))
                a3 a4 4 := by
              have h1 : evalN (.reg cntReg) a3 = pref.length := by simp [evalN, a3, a2, a1, hcnt_eq]
              have h2 : evalR (.load 2 (.reg 4)) a3 = T'.groundedKnot w 0 := by
                simp only [evalR, evalN, a3, RealRAMState.writeArrR_regN, a2,
                  RealRAMState.writeArrN_regN, a1, RealRAMState.writeRegR_regN, h4_eq,
                  RealRAMState.writeArrR_arrR_ne_id _ hX2_ne2.symm, RealRAMState.writeArrN_arrR,
                  RealRAMState.writeRegR_arrR, h2_2 w, Terrain.groundedKnot_zero_x]
              dsimp only [a4]; rw [← h1, ← h2]; exact .storeR _ _ _ _
            have ea5 : Exec (b := false) (.storeR segULyBank (.reg cntReg) (.load 3 (.reg 4)))
                a4 a5 4 := by
              have h1 : evalN (.reg cntReg) a4 = pref.length := by
                simp [evalN, a4, a3, a2, a1, hcnt_eq]
              have h2 : evalR (.load 3 (.reg 4)) a4 = T'.groundedKnot w 1 := by
                simp only [evalR, evalN, a4, a3, a2, a1, RealRAMState.writeArrR_regN,
                  RealRAMState.writeArrN_regN, RealRAMState.writeRegR_regN, h4_eq,
                  RealRAMState.writeArrR_arrR_ne_id _ hULx_ne3.symm,
                  RealRAMState.writeArrR_arrR_ne_id _ hX2_ne3.symm,
                  RealRAMState.writeArrN_arrR, RealRAMState.writeRegR_arrR, h2_3 w]
              dsimp only [a5]; rw [← h1, ← h2]; exact .storeR _ _ _ _
            have ea6 : Exec (b :=
              false) (.setN cntReg (.add (.reg cntReg) (.const 1))) a5 a6 4 := by
              have h1 : evalN (.add (.reg cntReg) (.const 1)) a5 = pref.length + 1 := by
                simp [evalN, a5, a4, a3, a2, a1, hcnt_eq]
              dsimp only [a6]; rw [← h1]; exact .setN _ _ _
            have hseg' : SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
                (pref ++ [newSeg]) a6 := by
              refine segsMatch_append_one (by simp [a6]) (fun idx hi ↦ ?_) ?_
              · have hne : idx ≠ pref.length := Nat.ne_of_lt hi
                have ho := hseg.2 idx hi
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp [a6, a5, a4, a3, a2, a1, hne, s2, s1, ho.1]
                · simp [a6, a5, a4, a3, a2, a1, hX2_ULy, hX2_ULx, hne, s2, s1, ho.2.1]
                · simp [a6, a5, a4, a3, a2, a1, hULx_ULy, hX2_ULx.symm, hne, s2, s1, ho.2.2.1]
                · simp [a6, a5, a4, a3, a2, a1, hULx_ULy.symm, hX2_ULy.symm, hne, s2, s1, ho.2.2.2]
              · refine ⟨by simp [a6, a5, a4, a3, a2, newSeg],
                  by simp [a6, a5, a4, a3, hX2_ULy, hX2_ULx, newSeg],
                  by simp [a6, a5, a4, hULx_ULy, newSeg],
                  by simp [a6, a5, newSeg]⟩
            refine ⟨a6, _, .iteTrue hct7 (.seq ea1 (.seq ea2 (.seq ea3 (.seq ea4 (.seq ea5 ea6))))),
              by simpa [pref'] using hseg',
              fun r hr ↦ by simp [a6, a5, a4, a3, a2, a1, hr],
              fun r hr ↦ by simp [a6, a5, a4, a3, a2, a1, hr],
              fun id h1 h2 h3 ↦ ⟨by simp [a6, a5, a4, a3, a2, a1, h1, h2, h3],
                by simp [a6, a5, a4, a3, a2, a1, h1, h2, h3]⟩,
              fun id h1 ↦ ⟨by simp [a6, a5, a4, a3, a2, a1, h1],
                by simp [a6, a5, a4, a3, a2, a1, h1]⟩,
              by simp [a6, a5, a4, a3, a2, a1, hX2_ULy, hX2_ULx],
              by simp [a6, a5, a4, a3, a2, a1, hULx_ULy, hX2_ULx.symm],
              by simp [a6, a5, a4, a3, a2, a1, hULx_ULy.symm, hX2_ULy.symm],
              by simp [a6, a5, a4, a3, a2, a1], by decide⟩
        obtain ⟨s3, t3, he3, hseg3, hRN3, hRR3, hAR3, hAN3, hH3_1, hH3_2, hH3_3, hH3_4, ht3⟩ :=
          hbranch
        let s4 := s3.writeRegN 7 1
        let s5 := s4.writeRegN 1 (rest.length + 1)
        have he4 : Exec (b := false) (.setN 7 (.const 1)) s3 s4 2 := .setN _ _ _
        have he5 : Exec (b := false) (.setN 1 (.sub (.reg 1) (.const 1))) s4 s5 4 := by
          have hv : evalN (.sub (.reg 1) (.const 1)) s4 = rest.length + 1 := by
            simp only [evalN, s4, RealRAMState.writeRegN_regN_ne _ (by decide : (1 : Fin 32) ≠ 7),
              hRN3 1 hcnt_ne1.symm, s2, s1, RealRAMState.writeRegN_regN_ne _
                (by decide : (1 : Fin 32) ≠ 4),
              RealRAMState.writeRegN_regN_ne _ (by decide : (1 : Fin 32) ≠ 3), htop]
            omega
          dsimp only [s5]; rw [← hv]; exact .setN _ _ _
        have hst5 : StackMatches T' (u :: rest) s5 := by
          refine ⟨by simp [s5], fun idx hi ↦ ?_⟩
          have h0_eq : s5.arrN 0 = σ₀.arrN 0 := (hAN3 0 hedge0.symm).1
          rw [h0_eq]
          have h := hst.2 idx (by simp at hi ⊢; omega)
          have hhi1 : (w :: u :: rest).length - 1 - idx < (w :: u :: rest).length := by
            simp only [List.length_cons] at hi ⊢; omega
          have hhi2 : (u :: rest).length - 1 - idx < (u :: rest).length := by
            simp only [List.length_cons] at hi ⊢; omega
          have h' : (w :: u :: rest)[(w :: u :: rest).length - 1 - idx]'hhi1 =
              (u :: rest)[(u :: rest).length - 1 - idx]'hhi2 := by
            have hidx : (w :: u :: rest).length - 1 - idx =
                ((u :: rest).length - 1 - idx) + 1 := by simp only [List.length_cons] at hi ⊢; omega
            simp only [hidx, List.getElem_cons_succ]
          rw [h'] at h
          exact h
        have hseg5 : SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg pref' s5 := by
          simpa [SegsMatch, s5, s4, hcnt_ne1, hcnt_ne7] using hseg3
        have h5_2 : ∀ i : Fin (T'.m + 1), s5.arrR 2 i.val = T'.xs i := fun i ↦ by
          rw [show s5.arrR 2 = σ₀.arrR 2 from (hAR3 2 hX2_ne2.symm hULx_ne2.symm hULy_ne2.symm).1]
          exact hxs i
        have h5_3 : ∀ i : Fin (T'.m + 1), s5.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
          rw [show s5.arrR 3 = σ₀.arrR 3 from (hAR3 3 hX2_ne3.symm hULx_ne3.symm hULy_ne3.symm).1]
          exact hgy i
        have h5_4 : ∀ i : Fin (T'.m + 1), s5.arrR 4 i.val = T'.ys i := fun i ↦ by
          rw [show s5.arrR 4 = σ₀.arrR 4 from (hAR3 4 hX2_ne4.symm hULx_ne4.symm hULy_ne4.symm).1]
          exact hys i
        obtain ⟨σ', tr, her, hst', h7', hseg', hRN', hRR', hAR', hAN', hH1', hH2', hH3', hH4',
          htr⟩ := ih true pref' s5 h5_2 h5_3 h5_4
          (by rw [show s5.regN 0 = s3.regN 0 from by simp [s5, s4], hRN3 0 (by omega)]
              simp [s2, s1, hN0])
          (by rw [show s5.regN 2 = s3.regN 2 from by simp [s5, s4], hRN3 2 (by omega)]
              simp [s2, s1, hN2])
          (by rw [show s5.regN 6 = s3.regN 6 from by simp [s5, s4], hRN3 6 (by omega)]
              simp [s2, s1, hN6])
          (by simp [s5, s4]) hst5 hseg5
        have hpop_eq : popStack T' k.succ (w :: u :: rest) =
            ((popStack T' k.succ (u :: rest)).1,
              (u, w) :: (popStack T' k.succ (u :: rest)).2) := by
          rw [popStack_cons_cons]; simp only [hcr, ↓reduceIte]
        have hpref_len : pref'.length ≤ pref.length + 1 := by
          cases flag <;> simp [pref']
        have hseg_final : SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
            (pref ++ popEmitted T' k flag (popStack T' k.succ (w :: u :: rest)).2) σ' := by
          rw [hpop_eq]
          cases flag
          · simpa [pref', popEmitted] using hseg'
          · simpa [pref', popEmitted, List.append_assoc, newSeg, xHit] using hseg'
        have hcost : 1 + costB popLoopCond ≤ 50 := by decide
        refine ⟨σ', _, .whileTrue hct (.seq he1 (.seq he2 (.seq he3 (.seq he4 he5)))) her,
          by rw [hpop_eq]; exact hst',
          by rw [hpop_eq]; simpa using h7',
          hseg_final,
          fun r h1 h3 h4 h7 hc ↦ by
            rw [hRN' r h1 h3 h4 h7 hc]
            simp only [s5, s4, RealRAMState.writeRegN_regN_ne _ h1,
              RealRAMState.writeRegN_regN_ne _ h7, hRN3 r hc, s2, s1,
              RealRAMState.writeRegN_regN_ne _ h4, RealRAMState.writeRegN_regN_ne _ h3],
          fun r hr ↦ (hRR' r hr).trans (by simpa [s5, s4, s2, s1] using hRR3 r hr),
          fun id h1 h2 h3 ↦ ⟨(hAR' id h1 h2 h3).1.trans (hAR3 id h1 h2 h3).1,
            (hAR' id h1 h2 h3).2.trans (hAR3 id h1 h2 h3).2⟩,
          fun id h1 ↦ ⟨(hAN' id h1).1.trans (hAN3 id h1).1, (hAN' id h1).2.trans (hAN3 id h1).2⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpop_eq]; simp only [List.length_cons]
          exact hH1'.trans (max_le (hH3_1.trans (max_le_max_left _ (by omega)))
            (le_max_of_le_right (by omega)))
        · rw [hpop_eq]; simp only [List.length_cons]
          exact hH2'.trans (max_le (hH3_2.trans (max_le_max_left _ (by omega)))
            (le_max_of_le_right (by omega)))
        · rw [hpop_eq]; simp only [List.length_cons]
          exact hH3'.trans (max_le (hH3_3.trans (max_le_max_left _ (by omega)))
            (le_max_of_le_right (by omega)))
        · rw [hpop_eq]; simp only [List.length_cons]
          exact hH4'.trans (max_le (hH3_4.trans (max_le_max_left _ (by omega)))
            (le_max_of_le_right (by omega)))
        · have hc1 : 1 + costN (.load 0 (.sub (.reg 1) (.const 2))) ≤ 10 := by decide
          have hc2 : 1 + costN (.load 0 (.sub (.reg 1) (.const 1))) ≤ 10 := by decide
          rw [hpop_eq]; simp only [List.length_cons]; omega
      · have hcf : evalB popLoopCond σ₀ = false := by rw [hcond_eq, decide_eq_false hcr]
        have hpop_eq : popStack T' k.succ (w :: u :: rest) = (w :: u :: rest, []) := by
          rw [popStack_cons_cons]; simp only [hcr, ↓reduceIte]
        refine ⟨σ₀, 1 + costB popLoopCond, .whileFalse hcf,
          by rw [hpop_eq]; exact hst,
          by rw [hpop_eq]; simpa using hN7,
          by rw [hpop_eq]; simpa [popEmitted] using hseg,
          fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
          le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
          by
            have hcost : 1 + costB popLoopCond ≤ 50 := by decide
            rw [hpop_eq]; simp; omega⟩

/-- Helper relating `popEmitted T' k false pop.2 ++ [finalSeg]` to `edgeLeftSegs T' k` on the
three stored fields `(k, x₂, uL)`. -/
private theorem popEmitted_eq_edgeLeftSegs_fields (T' : Terrain) (k : Fin T'.m) :
    let st := (runMonotoneStack T' (k.val + 1) (by omega)).1
    let pop := popStack T' k.succ st
    have hne_pop : pop.1 ≠ [] := popStack_fst_ne_nil T' k.succ st
      (runMonotoneStack_invariant T' (k.val + 1) (by omega) (Nat.succ_pos _)).1
    let uLFinal : Point :=
      if !pop.2.isEmpty then T'.groundedKnot (pop.1.head hne_pop)
      else if k.val = 0 then T'.leftBase
      else mkPt (rayBaseX (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
    let emitted := popEmitted T' k false pop.2 ++ [⟨k, 0, T'.xs k.succ, uLFinal⟩]
    let spec := edgeLeftSegs T' k
    ∃ hlen : emitted.length = spec.length,
    ∀ idx (hi : idx < spec.length),
      (emitted[idx]'(hlen ▸ hi)).k = (spec[idx]'hi).k ∧
      (emitted[idx]'(hlen ▸ hi)).x₂ = (spec[idx]'hi).x₂ ∧
      (emitted[idx]'(hlen ▸ hi)).uL = (spec[idx]'hi).uL := by
  intro st pop hne_pop uLFinal emitted spec
  have hne_st : st ≠ [] :=
    (runMonotoneStack_invariant T' (k.val + 1) (by omega) (Nat.succ_pos _)).1
  have hdrop := popStack_eq_drop T' k.succ st hne_st
  have hplt := popStack_snd_length_lt T' k.succ st hne_st
  cases hpop2 : pop.2 with
  | nil =>
    have hem : emitted = [⟨k, 0, T'.xs k.succ,
        if k.val = 0 then T'.leftBase
        else mkPt (rayBaseX (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0⟩] := by
      simp [emitted, uLFinal, hpop2, popEmitted]
    have hsp : spec = [⟨k, T'.xs k.castSucc, T'.xs k.succ,
        if k.val = 0 then T'.leftBase
        else mkPt (rayBaseX (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0⟩] :=
      edgeLeftSegs_of_pop_nil T' k hpop2
    refine ⟨by simp [hem, hsp], fun idx hi ↦ ?_⟩
    have h0 : idx = 0 := by simp [hsp] at hi; omega
    subst h0; simp [hem, hsp]
  | cons pair0 rest =>
    have hhead_eq : pop.1.head hne_pop = st[pop.2.length]'hplt := by
      have h1 : pop.1 = st.drop pop.2.length := hdrop.1
      rw [List.head_eq_getElem]
      simp only [h1, List.getElem_drop, Nat.add_zero]
    have haux : ∀ (l : List (Fin (T'.m + 1) × Fin (T'.m + 1))) (curX : ℝ)
        (uStart uEnd : Fin (T'.m + 1)),
        (match l.getLast? with
          | none => uStart = uEnd
          | some p => p.1 = uEnd) →
        let L1 := popEmitted T' k true l ++ [⟨k, 0, T'.xs k.succ, T'.groundedKnot uEnd⟩]
        let L2 := edgeLeftSegsAux T' k curX uStart l
        ∃ hlen : L1.length = L2.length,
        ∀ idx (hi : idx < L2.length),
          (L1[idx]'(hlen ▸ hi)).k = (L2[idx]'hi).k ∧
          (L1[idx]'(hlen ▸ hi)).x₂ = (L2[idx]'hi).x₂ ∧
          (L1[idx]'(hlen ▸ hi)).uL = (L2[idx]'hi).uL := by
      intro l
      induction l with
      | nil =>
        intro curX uStart uEnd hlast
        simp only [List.getLast?_nil] at hlast
        subst hlast
        refine ⟨by simp [popEmitted], fun idx hi ↦ ?_⟩
        have h0 : idx = 0 := by simp at hi; omega
        subst h0; simp [popEmitted]
      | cons hd tl ih =>
        intro curX uStart uEnd hlast
        rcases hd with ⟨uNext, uCur⟩
        have hlast' : match tl.getLast? with | none => uNext = uEnd | some p => p.1 = uEnd := by
          cases tl with
          | nil => simpa using hlast
          | cons a b => simp only [List.getLast?_cons_cons] at hlast ⊢; exact hlast
        let xH := (rayEdgeHit (T'.groundedKnot uNext) (T'.groundedKnot uCur)
          (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
        obtain ⟨hlen, hget⟩ := ih xH uNext uEnd hlast'
        refine ⟨by simp [popEmitted, xH, hlen], fun idx hi ↦ ?_⟩
        cases idx with
        | zero => simp [popEmitted]
        | succ idx' =>
          have hi' : idx' < (edgeLeftSegsAux T' k xH uNext tl).length := by
            simpa [xH] using hi
          simpa [popEmitted, xH] using hget idx' hi'
    have hlast_rest : match rest.getLast? with
        | none => pair0.1 = pop.1.head hne_pop
        | some p => p.1 = pop.1.head hne_pop := by
      rw [hhead_eq]
      cases hrl : rest with
      | nil =>
        have hp1 : pop.2.length = 1 := by simp [hpop2, hrl]
        have h0 := hdrop.2.1 0 (by dsimp only [pop] at hp1; omega)
        simp only [pop, hpop2, List.getElem_cons_zero] at h0
        have h1 : pair0.1 = st[1]'(by dsimp only [pop] at hp1; omega) := congrArg Prod.fst h0
        simpa [hp1] using h1
      | cons a b =>
        have hne_r : (a :: b) ≠ [] := List.cons_ne_nil _ _
        have hgl : (a :: b).getLast? = some ((a :: b).getLast hne_r) :=
          List.getLast?_eq_some_getLast hne_r
        rw [hgl]
        have hidx : (popStack T' k.succ st).2.length - 1 < (popStack T' k.succ st).2.length := by
          dsimp only [pop] at hpop2; simp [hpop2, hrl]
        have h0 := hdrop.2.1 ((popStack T' k.succ st).2.length - 1) hidx
        have hget_last : (popStack T' k.succ st).2[(popStack T' k.succ st).2.length - 1]'hidx =
            (a :: b).getLast hne_r := by
          rw [List.getLast_eq_getElem]
          dsimp only [pop] at hpop2
          simp only [hpop2, hrl, List.length_cons, Nat.add_sub_cancel]
          rfl
        rw [hget_last] at h0
        have h1 := congrArg Prod.fst h0
        have he2 : (popStack T' k.succ st).2.length - 1 + 1 = (popStack T' k.succ st).2.length := by
          dsimp only [pop] at hpop2; simp [hpop2, hrl]
        simpa [pop, he2] using h1
    have hem_eq : emitted = popEmitted T' k true rest ++
        [⟨k, 0, T'.xs k.succ, T'.groundedKnot (pop.1.head hne_pop)⟩] := by
      simp [emitted, uLFinal, hpop2, popEmitted]
    have hsp_eq : spec = edgeLeftSegsAux T' k (T'.xs k.castSucc) pair0.1 rest :=
      edgeLeftSegs_of_pop_cons T' k hpop2
    rw [hem_eq, hsp_eq]
    exact haux rest (T'.xs k.castSucc) pair0.1 (pop.1.head hne_pop) hlast_rest

/-- Exact simulation of `case1UpperScanStmt`: produces `upperLeftSegs T'`, `a*(v_k)` (or `-a*(v'_k)`
stored in reverse order when `isReflect =
  true`), and leaves the final monotone stack in `arrN 0`. -/
theorem exec_case1UpperScanStmt (T' : Terrain)
    (segX2Bank segULxBank segULyBank aStarBank edgeBank : Fin 16) (cntReg : Fin 32)
    (isReflect : Bool)
    (hX2_ge : 5 ≤ segX2Bank.val) (hULx_ge : 5 ≤ segULxBank.val) (hULy_ge : 5 ≤ segULyBank.val)
    (hAS_ge : 5 ≤ aStarBank.val)
    (hX2_ULx : segX2Bank ≠ segULxBank) (hX2_ULy : segX2Bank ≠ segULyBank)
    (hULx_ULy : segULxBank ≠ segULyBank)
    (hAS_X2 : aStarBank ≠ segX2Bank) (hAS_ULx : aStarBank ≠ segULxBank)
    (hAS_ULy : aStarBank ≠ segULyBank)
    (hedge0 : edgeBank ≠ 0) (hcnt_ge : 10 ≤ cntReg.val)
    (σ₀ : RealRAMState)
    (hN0 : σ₀.regN 0 = T'.m)
    (hxs : ∀ i : Fin (T'.m + 1), σ₀.arrR 2 i.val = T'.xs i)
    (hgy : ∀ i : Fin (T'.m + 1), σ₀.arrR 3 i.val = (T'.groundedKnot i) 1)
    (hys : ∀ i : Fin (T'.m + 1), σ₀.arrR 4 i.val = T'.ys i) :
    ∃ σ' t, Exec (case1UpperScanStmt segX2Bank segULxBank segULyBank aStarBank edgeBank cntReg
        isReflect) σ₀ σ' t ∧
      StackMatches T' (runMonotoneStack T' (T'.m + 1) (le_refl _)).1 σ' ∧
      SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg (upperLeftSegs T') σ' ∧
      (∀ k : Fin (T'.m + 1),
        let aVal := blockerBaseX (T'.upperVertex k) (T'.groundedKnot (vertexLeftBlocker T' k))
        if isReflect then σ'.arrR aStarBank (T'.m - k.val) = -aVal
        else σ'.arrR aStarBank k.val = aVal) ∧
      σ'.regN 0 = T'.m ∧
      (∀ r : Fin 32, r.val < 10 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, 10 ≤ r.val → r ≠ cntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ id : Fin 16, id ≠ segX2Bank → id ≠ segULxBank → id ≠ segULyBank → id ≠ aStarBank →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ 0 → id ≠ edgeBank →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highR segX2Bank ≤ max (σ₀.highR segX2Bank) (2 * T'.m) ∧
      σ'.highR segULxBank ≤ max (σ₀.highR segULxBank) (2 * T'.m) ∧
      σ'.highR segULyBank ≤ max (σ₀.highR segULyBank) (2 * T'.m) ∧
      σ'.highR aStarBank ≤ max (σ₀.highR aStarBank) (T'.m + 1) ∧
      σ'.highN 0 ≤ max (σ₀.highN 0) (T'.m + 1) ∧
      σ'.highN edgeBank ≤ max (σ₀.highN edgeBank) (2 * T'.m) ∧
      t ≤ 850 * (T'.m + 1) + 80 := by
  have hcnt_ne0 : cntReg ≠ 0 := fun h ↦ by subst h; omega
  have hcnt_ne1 : cntReg ≠ 1 := fun h ↦ by subst h; omega
  have hcnt_ne2 : cntReg ≠ 2 := fun h ↦ by subst h; omega
  have hcnt_ne3 : cntReg ≠ 3 := fun h ↦ by subst h; omega
  have hcnt_ne4 : cntReg ≠ 4 := fun h ↦ by subst h; omega
  have hcnt_ne6 : cntReg ≠ 6 := fun h ↦ by subst h; omega
  have hcnt_ne7 : cntReg ≠ 7 := fun h ↦ by subst h; omega
  have hX2_ne2 : segX2Bank ≠ 2 := fun h ↦ by subst h; omega
  have hX2_ne3 : segX2Bank ≠ 3 := fun h ↦ by subst h; omega
  have hX2_ne4 : segX2Bank ≠ 4 := fun h ↦ by subst h; omega
  have hULx_ne2 : segULxBank ≠ 2 := fun h ↦ by subst h; omega
  have hULx_ne3 : segULxBank ≠ 3 := fun h ↦ by subst h; omega
  have hULx_ne4 : segULxBank ≠ 4 := fun h ↦ by subst h; omega
  have hULy_ne2 : segULyBank ≠ 2 := fun h ↦ by subst h; omega
  have hULy_ne3 : segULyBank ≠ 3 := fun h ↦ by subst h; omega
  have hULy_ne4 : segULyBank ≠ 4 := fun h ↦ by subst h; omega
  have hAS_ne2 : aStarBank ≠ 2 := fun h ↦ by subst h; omega
  have hAS_ne3 : aStarBank ≠ 3 := fun h ↦ by subst h; omega
  have hAS_ne4 : aStarBank ≠ 4 := fun h ↦ by subst h; omega
  -- Phase 1: Initialization (5 statements)
  let i1 := σ₀.writeArrN 0 0 0
  let i2 := i1.writeRegN 1 1
  let i3 := i2.writeRegN 2 1
  let i4 := i3.writeRegN cntReg 0
  let i5 := if isReflect then i4.writeArrR aStarBank T'.m (-T'.leftX)
            else i4.writeArrR aStarBank 0 T'.leftX
  have he_i1 : Exec (b := false) (.storeN 0 (.const 0) (.const 0)) σ₀ i1 3 := .storeN _ _ _ _
  have he_i2 : Exec (b := false) (.setN 1 (.const 1)) i1 i2 2 := .setN _ _ _
  have he_i3 : Exec (b := false) (.setN 2 (.const 1)) i2 i3 2 := .setN _ _ _
  have he_i4 : Exec (b := false) (.setN cntReg (.const 0)) i3 i4 2 := .setN _ _ _
  have he_i5 : ∃ t5, Exec (b := false)
      (if isReflect then .storeR aStarBank (.reg 0) (.neg (.load 2 (.const 0)))
       else .storeR aStarBank (.const 0) (.load 2 (.const 0))) i4 i5 t5 ∧ t5 ≤ 6 := by
    cases isReflect
    · have hv : evalR (.load 2 (.const 0)) i4 = T'.leftX := by
        simp only [evalR, evalN, i4, i3, i2, i1, RealRAMState.writeRegN_arrR,
          RealRAMState.writeArrN_arrR]; exact hxs 0
      refine ⟨4, ?_, by decide⟩
      simp only [Bool.false_eq_true, ↓reduceIte, i5]
      rw [← hv]; exact .storeR _ _ _ _
    · have h1 : evalN (.reg 0) i4 = T'.m := by
        simp [evalN, i4, i3, i2, i1, hcnt_ne0.symm, hN0]
      have h2 : evalR (.neg (.load 2 (.const 0))) i4 = -T'.leftX := by
        simp only [evalR, evalN, i4, i3, i2, i1, RealRAMState.writeRegN_arrR,
          RealRAMState.writeArrN_arrR]
        have h0 : σ₀.arrR 2 0 = T'.xs 0 := hxs 0
        rw [h0]; rfl
      refine ⟨5, ?_, by decide⟩
      simp only [↓reduceIte, i5]
      rw [← h1, ← h2]; exact .storeR _ _ _ _
  obtain ⟨ti5, hei5, hti5⟩ := he_i5
  -- Phase 2: Outer loop `while regN 2 ≤ regN 0` via `exec_while_potential`!
  let prefSegs : ∀ n : ℕ, n ≤ T'.m + 1 → List (LeftBlockerSeg T') := fun n hn ↦
    (List.finRange (n - 1)).flatMap fun i ↦ edgeLeftSegs T' ⟨i.val, by omega⟩
  have hpref_succ : ∀ (m : ℕ) (hm : m + 2 ≤ T'.m + 1),
      prefSegs (m + 2) hm = prefSegs (m + 1) (by omega) ++ edgeLeftSegs T' ⟨m, by omega⟩ := by
    intro m hm
    change (List.finRange (m + 1)).flatMap (fun i ↦ edgeLeftSegs T' ⟨i.val, by omega⟩) =
      (List.finRange m).flatMap (fun i ↦ edgeLeftSegs T' ⟨i.val, by omega⟩) ++
        edgeLeftSegs T' ⟨m, by omega⟩
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    rfl
  have hpref_len_le : ∀ n (hn : n ≤ T'.m + 1),
      (prefSegs n hn).length + (runMonotoneStack T' n hn).1.length ≤ 2 * (n - 1) + 1 := by
    intro n
    induction n with
    | zero => intro _; simp [prefSegs]
    | succ n' ih =>
      intro hn
      cases n' with
      | zero => simp [prefSegs]
      | succ n'' =>
        have hprev := ih (by omega)
        let k : Fin T'.m := ⟨n'', by omega⟩
        have hp_eq : prefSegs (n'' + 2) hn = prefSegs (n'' + 1) (by omega) ++ edgeLeftSegs T' k :=
          hpref_succ n'' hn
        have hst_prev_ne : (runMonotoneStack T' (n'' + 1) (by omega)).1 ≠ [] :=
          (runMonotoneStack_invariant T' (n'' + 1) (by omega) (Nat.succ_pos _)).1
        have hpop := popStack_eq_drop T' k.succ (runMonotoneStack T' (n'' +
          1) (by omega)).1 hst_prev_ne
        have hplt := popStack_snd_length_lt T' k.succ
          (runMonotoneStack T' (n'' + 1) (by omega)).1 hst_prev_ne
        have hst_len : (runMonotoneStack T' (n'' + 2) hn).1.length +
            (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length =
            (runMonotoneStack T' (n'' + 1) (by omega)).1.length + 1 := by
          simp only [runMonotoneStack_succ_succ, List.length_cons]
          have h1 : (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).1.length =
              (runMonotoneStack T' (n'' + 1) (by omega)).1.length -
                (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length := by
            rw [hpop.1, List.length_drop]
          change (popStack T' k.succ _).1.length + 1 + _ = _
          omega
        rw [hp_eq, List.length_append, edgeLeftSegs_length]
        have hk_val : k.val = n'' := rfl
        have hlen_pop : (popStack T' k.succ
            (runMonotoneStack T' (k.val + 1) (by omega)).1).2.length =
            (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length := rfl
        rw [hlen_pop]
        have hprev' : (prefSegs (n'' + 1) (by omega)).length +
            (runMonotoneStack T' (n'' + 1) (by omega)).1.length ≤ 2 * n'' + 1 := by
          simpa using hprev
        have hst_len' : (runMonotoneStack T' (n'' + 1 + 1) hn).1.length +
            (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length =
            (runMonotoneStack T' (n'' + 1) (by omega)).1.length + 1 := hst_len
        by_cases hp0 :
            (popStack T' k.succ (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length = 0
        · simp only [hp0]; omega
        · have hge1 : 1 ≤ (popStack T' k.succ
              (runMonotoneStack T' (n'' + 1) (by omega)).1).2.length := by omega
          rw [max_eq_right hge1]; omega
  let Inv : RealRAMState → Prop := fun σ ↦
    ∃ hk_le : σ.regN 2 ≤ T'.m + 1,
      1 ≤ σ.regN 2 ∧
      σ.regN 0 = T'.m ∧
      StackMatches T' (runMonotoneStack T' (σ.regN 2) hk_le).1 σ ∧
      SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
        (prefSegs (σ.regN 2) hk_le) σ ∧
      (∀ k : Fin (T'.m + 1), k.val < σ.regN 2 →
        let aVal := blockerBaseX (T'.upperVertex k) (T'.groundedKnot (vertexLeftBlocker T' k))
        if isReflect then σ.arrR aStarBank (T'.m - k.val) = -aVal
        else σ.arrR aStarBank k.val = aVal) ∧
      (∀ r : Fin 32, r.val < 10 → σ.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, 10 ≤ r.val → r ≠ cntReg → σ.regN r = σ₀.regN r) ∧
      (∀ id : Fin 16, id ≠ segX2Bank → id ≠ segULxBank → id ≠ segULyBank → id ≠ aStarBank →
        σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
      (∀ id : Fin 16, id ≠ 0 → id ≠ edgeBank →
        σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
      σ.highR segX2Bank ≤ max (σ₀.highR segX2Bank) (prefSegs (σ.regN 2) hk_le).length ∧
      σ.highR segULxBank ≤ max (σ₀.highR segULxBank) (prefSegs (σ.regN 2) hk_le).length ∧
      σ.highR segULyBank ≤ max (σ₀.highR segULyBank) (prefSegs (σ.regN 2) hk_le).length ∧
      σ.highR aStarBank ≤ max (σ₀.highR aStarBank) (T'.m + 1) ∧
      σ.highN 0 ≤ max (σ₀.highN 0) (σ.regN 2) ∧
      σ.highN edgeBank ≤ max (σ₀.highN edgeBank) (prefSegs (σ.regN 2) hk_le).length
  let variant : RealRAMState → ℕ := fun σ ↦ T'.m + 1 - σ.regN 2
  let Phi : RealRAMState → ℕ := fun σ ↦ 800 * (T'.m + 1 - σ.regN 2) + 270 * σ.regN 1
  have hInv_init : Inv i5 := by
    have h2 : i5.regN 2 = 1 := by cases isReflect <;> simp [i5, i4, i3, i2, i1, hcnt_ne2.symm]
    have h1 : i5.regN 1 = 1 := by cases isReflect <;> simp [i5, i4, i3, i2, i1, hcnt_ne1.symm]
    have h0 : i5.regN 0 = T'.m := by
      cases isReflect <;> simp [i5, i4, i3, i2, i1, hcnt_ne0.symm, hN0]
    refine ⟨by omega, by omega, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [h1, h2], fun idx hi ↦ ?_⟩
      have hlen : (runMonotoneStack T' (i5.regN 2) (by omega)).1.length = 1 := by
        simp [h2]
      have hidx0 : idx = 0 := by omega
      subst hidx0
      have hA0 : i5.arrN 0 0 = 0 := by cases isReflect <;> simp [i5, i4, i3, i2, i1]
      simp [h2, hA0]
    · have hcnt0 : i5.regN cntReg = 0 := by cases isReflect <;> simp [i5, i4]
      refine ⟨by simp [hcnt0, h2, prefSegs], fun idx hi ↦ by simp [h2, prefSegs] at hi⟩
    · intro k hk
      have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hk0
      have ha0 : blockerBaseX (T'.upperVertex 0) (T'.groundedKnot (vertexLeftBlocker T' 0)) =
          T'.leftX := by simp [blockerBaseX_of_y_eq_zero (show T'.leftBase 1 = 0 from rfl)]
      dsimp only; rw [ha0]; cases isReflect <;> simp [i5]
    · intro r _; cases isReflect <;> simp [i5, i4, i3, i2, i1]
    · intro r hr hne; cases isReflect <;> simp [i5, i4, i3, i2, i1, hne, show r ≠ 2 by omega,
        show r ≠ 1 by omega]
    · intro id h1 h2 h3 h4; cases isReflect <;> simp [i5, i4, i3, i2, i1, h4]
    · intro id hid0 _; cases isReflect <;> simp [i5, i4, i3, i2, i1, hid0]
    · cases isReflect <;> simp [i5, i4, i3, i2, i1, hAS_X2.symm]
    · cases isReflect <;> simp [i5, i4, i3, i2, i1, hAS_ULx.symm]
    · cases isReflect <;> simp [i5, i4, i3, i2, i1, hAS_ULy.symm]
    · cases isReflect <;> simp only [i5, i4, i3, i2, i1, Bool.false_eq_true, ↓reduceIte,
          RealRAMState.writeArrR_highR_self, RealRAMState.writeRegN_highR,
          RealRAMState.writeArrN_highR]
      · exact max_le_max_left _ (by omega)
      · exact max_le_max_left _ (by omega)
    · rw [h2]; cases isReflect <;> simp [i5, i4, i3, i2, i1]
    · cases isReflect <;> simp [i5, i4, i3, i2, i1, hedge0]
  -- Step lemma for the outer `while` loop (`exec_while_potential`):
  have hstep : ∀ σ, Inv σ → evalB (.nle (.reg 2) (.reg 0)) σ = true →
      ∃ σ₁ dt, Exec (b := false) (seqList [
        .setN 6 (.sub (.reg 2) (.const 1)),
        .setN 7 (.const 0),
        case1PopLoop segX2Bank segULxBank segULyBank edgeBank cntReg,
        .setN 3 (.load 0 (.sub (.reg 1) (.const 1))),
        vertexBlockerBaseXStmt,
        (if isReflect then .storeR aStarBank (.sub (.reg 0) (.reg 2)) (.neg (.reg 10))
         else .storeR aStarBank (.reg 2) (.reg 10)),
        .storeN edgeBank (.reg cntReg) (.reg 6),
        .storeR segX2Bank (.reg cntReg) (.load 2 (.reg 2)),
        .ite (.neq (.reg 7) (.const 1))
          (seqList [
            .storeR segULxBank (.reg cntReg) (.load 2 (.reg 3)),
            .storeR segULyBank (.reg cntReg) (.load 3 (.reg 3))
          ])
          (.ite (.neq (.reg 2) (.const 1))
            (seqList [
              .storeR segULxBank (.reg cntReg) (.load 2 (.const 0)),
              .storeR segULyBank (.reg cntReg) (.const 0)
            ])
            (seqList [
              .storeR segULxBank (.reg cntReg)
                (.sub (.load 2 (.reg 6))
                  (.div (.mul (.load 4 (.reg 6)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))
                        (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))),
              .storeR segULyBank (.reg cntReg) (.const 0)
            ])),
        .setN cntReg (.add (.reg cntReg) (.const 1)),
        .storeN 0 (.reg 1) (.reg 2),
        .setN 1 (.add (.reg 1) (.const 1)),
        .setN 2 (.add (.reg 2) (.const 1))
      ]) σ σ₁ dt ∧ Inv σ₁ ∧ variant σ₁ < variant σ ∧
      1 + costB (.nle (.reg 2) (.reg 0)) + dt + Phi σ₁ ≤ Phi σ := by
    intro σ hI hguard
    obtain ⟨hk_le, hk_ge1, hN0_σ, hst_σ, hseg_σ, haStar_σ, hRR_σ, hRN_σ, hAR_σ, hAN_σ,
      hHX2, hHULx, hHULy, hHAS, hHN0, hHedge⟩ := hI
    have hk_le_m : σ.regN 2 ≤ T'.m := by simpa [evalN, hN0_σ] using hguard
    let k : Fin T'.m := ⟨σ.regN 2 - 1, by omega⟩
    have hk_succ_eq : k.succ.val = σ.regN 2 := by simp [k]; omega
    have hk_cast_eq : k.castSucc.val = σ.regN 2 - 1 := rfl
    have hxs_σ : ∀ i : Fin (T'.m + 1), σ.arrR 2 i.val = T'.xs i := fun i ↦ by
      rw [(hAR_σ 2 hX2_ne2.symm hULx_ne2.symm hULy_ne2.symm hAS_ne2.symm).1]; exact hxs i
    have hgy_σ : ∀ i : Fin (T'.m + 1), σ.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
      rw [(hAR_σ 3 hX2_ne3.symm hULx_ne3.symm hULy_ne3.symm hAS_ne3.symm).1]; exact hgy i
    have hys_σ : ∀ i : Fin (T'.m + 1), σ.arrR 4 i.val = T'.ys i := fun i ↦ by
      rw [(hAR_σ 4 hX2_ne4.symm hULx_ne4.symm hULy_ne4.symm hAS_ne4.symm).1]; exact hys i
    let stPrev := (runMonotoneStack T' (k.val + 1) (by omega)).1
    have hk_eq_n2 : k.val + 1 = σ.regN 2 := by dsimp only [k]; omega
    have hstPrev_eq : stPrev = (runMonotoneStack T' (σ.regN 2) hk_le).1 := by
      dsimp only [stPrev]; simp only [hk_eq_n2]
    have hpref_eq : prefSegs (σ.regN 2) hk_le = prefSegs (k.val + 1) (by omega) := by
      have hfn : ∀ (n : ℕ) (hn : n ≤ T'.m + 1), n = k.val + 1 →
          prefSegs n hn = prefSegs (k.val + 1) (by omega) := by rintro _ _ rfl; rfl
      exact hfn (σ.regN 2) hk_le hk_eq_n2.symm
    let pref := prefSegs (k.val + 1) (by omega)
    let b1 := σ.writeRegN 6 k.castSucc.val
    let b2 := b1.writeRegN 7 0
    have eb1 : Exec (b := false) (.setN 6 (.sub (.reg 2) (.const 1))) σ b1 4 := by
      have hv : evalN (.sub (.reg 2) (.const 1)) σ = k.castSucc.val := by simp [evalN, k]
      dsimp only [b1]; rw [← hv]; exact .setN _ _ _
    have eb2 : Exec (b := false) (.setN 7 (.const 0)) b1 b2 2 := .setN _ _ _
    obtain ⟨b3, tpop, eb3, hst3, h7_3, hseg3, hRN3, hRR3, hAR3, hAN3, hH3_1, hH3_2, hH3_3, hH3_4,
      htpop⟩ := exec_case1PopLoop_aux T' segX2Bank segULxBank segULyBank edgeBank cntReg
      hX2_ge hULx_ge hULy_ge hX2_ULx hX2_ULy hULx_ULy hedge0 hcnt_ge k stPrev false pref b2
      hxs_σ hgy_σ hys_σ (by simp [b2, b1, hN0_σ]) (by simp [b2, b1, hk_succ_eq.symm])
      (by simp [b2, b1]) (by simp [b2])
      (by rw [hstPrev_eq]; simpa [stackMatches_iff, b2, b1] using hst_σ)
      (by dsimp only [pref]; rw [← hpref_eq]; simpa [SegsMatch, b2, b1, hcnt_ne6, hcnt_ne7]
          using hseg_σ)
    let pop := popStack T' k.succ stPrev
    have hne_stPrev : stPrev ≠ [] :=
      (runMonotoneStack_invariant T' (k.val + 1) (by omega) (Nat.succ_pos _)).1
    have hne_pop : pop.1 ≠ [] := popStack_fst_ne_nil T' k.succ stPrev hne_stPrev
    let uTop := pop.1.head hne_pop
    have hpop_len_pos : 1 ≤ pop.1.length := List.length_pos_of_ne_nil hne_pop
    have h3_N0 : b3.regN 0 = T'.m := by
      rw [hRN3 0 (by decide) (by decide) (by decide) (by decide) hcnt_ne0.symm]; simp [b2, b1,
        hN0_σ]
    have h3_N2 : b3.regN 2 = k.succ.val := by
      rw [hRN3 2 (by decide) (by decide) (by decide) (by decide) hcnt_ne2.symm]
      simp [b2, b1, hk_succ_eq.symm]
    have h3_N6 : b3.regN 6 = k.castSucc.val := by
      rw [hRN3 6 (by decide) (by decide) (by decide) (by decide) hcnt_ne6.symm]; simp [b2, b1]
    have h3_xs : ∀ i : Fin (T'.m + 1), b3.arrR 2 i.val = T'.xs i := fun i ↦ by
      rw [(hAR3 2 hX2_ne2.symm hULx_ne2.symm hULy_ne2.symm).1]; exact hxs_σ i
    have h3_gy : ∀ i : Fin (T'.m + 1), b3.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
      rw [(hAR3 3 hX2_ne3.symm hULx_ne3.symm hULy_ne3.symm).1]; exact hgy_σ i
    have h3_ys : ∀ i : Fin (T'.m + 1), b3.arrR 4 i.val = T'.ys i := fun i ↦ by
      rw [(hAR3 4 hX2_ne4.symm hULx_ne4.symm hULy_ne4.symm).1]; exact hys_σ i
    have h3_st_top : b3.arrN 0 (pop.1.length - 1) = uTop.val := by
      have h := hst3.2 (pop.1.length - 1) (by dsimp only [pop] at hpop_len_pos ⊢; omega)
      have e : (popStack T' k.succ stPrev).1.length - 1 - (pop.1.length - 1) = 0 := by
        dsimp only [pop]; omega
      dsimp only [uTop]
      rw [List.head_eq_getElem]
      simpa [pop, e] using h
    let b4 := b3.writeRegN 3 uTop.val
    have eb4 : Exec (b := false) (.setN 3 (.load 0 (.sub (.reg 1) (.const 1)))) b3 b4
        (1 + costN (.load 0 (.sub (.reg 1) (.const 1)))) := by
      have htop3 : b3.regN 1 = pop.1.length := hst3.1
      have hv : evalN (.load 0 (.sub (.reg 1) (.const 1))) b3 = uTop.val := by
        simp [evalN, htop3, h3_st_top]
      dsimp only [b4]; rw [← hv]; exact .setN _ _ _
    have huTop_eq : uTop = vertexLeftBlocker T' k.succ := by
      rw [vertexLeftBlocker_of_pos T' (by simp)]; rfl
    let aVal := blockerBaseX (T'.upperVertex k.succ) (T'.groundedKnot uTop)
    let b5 := b4.writeRegR 10 aVal
    have eb5 : ∃ t5, Exec (b := false) vertexBlockerBaseXStmt b4 b5 t5 ∧ t5 ≤ 30 := by
      unfold vertexBlockerBaseXStmt
      by_cases hy0 : (T'.groundedKnot uTop) 1 = 0
      · have hc : evalB (BExpr.req (.load 3 (.reg 3)) (.const 0)) b4 = true := by
          simp [evalB_req, evalR, evalN, b4, h3_gy uTop, hy0]
        have hv : evalR (.load 2 (.reg 3)) b4 = aVal := by
          simp [evalR, evalN, b4, h3_xs uTop, aVal, hy0, Terrain.groundedKnot_zero_x]
        refine ⟨_, .iteTrue hc (by dsimp only [b5]; rw [← hv]; exact .setR _ _ _), by decide⟩
      · have hc : evalB (BExpr.req (.load 3 (.reg 3)) (.const 0)) b4 = false := by
          simp [evalB_req, evalR, evalN, b4, h3_gy uTop, hy0]
        have hv : evalR (.sub (.load 2 (.reg 2))
            (.mul (.load 4 (.reg 2))
              (.div (.sub (.load 2 (.reg 2)) (.load 2 (.reg 3)))
                    (.sub (.load 4 (.reg 2)) (.load 3 (.reg 3)))))) b4 = aVal := by
          dsimp only [aVal]
          rw [blockerBaseX_of_y_ne_zero hy0]
          simp only [evalR, evalN, b4, RealRAMState.writeRegN_arrR,
            RealRAMState.writeRegN_regN_ne _ (by decide : (2 : Fin 32) ≠ 3),
            RealRAMState.writeRegN_regN_self, h3_N2, h3_xs k.succ, h3_ys k.succ, h3_xs uTop,
            h3_gy uTop, Terrain.upperVertex_zero, Terrain.upperVertex_one,
              Terrain.groundedKnot_zero_x]
        refine ⟨_, .iteFalse hc (by dsimp only [b5]; rw [← hv]; exact .setR _ _ _), by decide⟩
    obtain ⟨t5, eb5, ht5⟩ := eb5
    let b6 := if isReflect then b5.writeArrR aStarBank (T'.m - k.succ.val) (-aVal)
              else b5.writeArrR aStarBank k.succ.val aVal
    have eb6 : ∃ t6, Exec (b := false)
        (if isReflect then .storeR aStarBank (.sub (.reg 0) (.reg 2)) (.neg (.reg 10))
         else .storeR aStarBank (.reg 2) (.reg 10)) b5 b6 t6 ∧ t6 ≤ 7 := by
      cases isReflect
      · have h1 : evalN (.reg 2) b5 = k.succ.val := by simp [evalN, b5, b4, h3_N2]
        have h2 : evalR (.reg 10) b5 = aVal := by simp [evalR, b5]
        refine ⟨3, ?_, by decide⟩
        simp only [Bool.false_eq_true, ↓reduceIte, b6]
        rw [← h1, ← h2]; exact .storeR _ _ _ _
      · have h1 : evalN (.sub (.reg 0) (.reg 2)) b5 = T'.m - k.succ.val := by
          simp [evalN, b5, b4, h3_N0, h3_N2]
        have h2 : evalR (.neg (.reg 10)) b5 = -aVal := by simp [evalR, b5]
        refine ⟨6, ?_, by decide⟩
        simp only [↓reduceIte, b6]
        rw [← h1, ← h2]; exact .storeR _ _ _ _
    obtain ⟨t6, eb6, ht6⟩ := eb6
    -- Emit final segment of edge `k` at index `cIdx = (pref ++ popEmitted T' k false
    -- pop.2).length`:
    let emPref := pref ++ popEmitted T' k false pop.2
    have hcnt6 : b6.regN cntReg = emPref.length := by
      have h : b3.regN cntReg = emPref.length := hseg3.1
      cases isReflect <;> simp [b6, b5, b4, hcnt_ne3, h]
    let b7 := b6.writeArrN edgeBank emPref.length k.castSucc.val
    let b8 := b7.writeArrR segX2Bank emPref.length (T'.xs k.succ)
    have eb7 : Exec (b := false) (.storeN edgeBank (.reg cntReg) (.reg 6)) b6 b7 3 := by
      have h1 : evalN (.reg cntReg) b6 = emPref.length := hcnt6
      have h2 : evalN (.reg 6) b6 = k.castSucc.val := by
        cases isReflect <;> simp [evalN, b6, b5, b4, h3_N6]
      dsimp only [b7]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have eb8 : Exec (b := false) (.storeR segX2Bank (.reg cntReg) (.load 2 (.reg 2))) b7 b8 4 := by
      have h1 : evalN (.reg cntReg) b7 = emPref.length := hcnt6
      have h2 : evalR (.load 2 (.reg 2)) b7 = T'.xs k.succ := by
        have h2a : b7.arrR 2 = b3.arrR 2 := by
          cases isReflect <;> simp [b7, b6, b5, b4, hAS_ne2.symm]
        have h2n : b7.regN 2 = k.succ.val := by
          cases isReflect <;> simp [b7, b6, b5, b4, h3_N2]
        simp only [evalR, evalN, h2a, h2n]
        exact h3_xs k.succ
      dsimp only [b8]; rw [← h1, ← h2]; exact .storeR _ _ _ _
    let uLFinal : Point :=
      if !pop.2.isEmpty then T'.groundedKnot uTop
      else if k.val = 0 then T'.leftBase
      else mkPt (rayBaseX (T'.upperVertex k.castSucc) (T'.upperVertex k.succ)) 0
    let b9 := (b8.writeArrR segULxBank emPref.length (uLFinal 0)).writeArrR
      segULyBank emPref.length (uLFinal 1)
    have eb9 : ∃ t9, Exec (b := false)
        (.ite (.neq (.reg 7) (.const 1))
          (seqList [
            .storeR segULxBank (.reg cntReg) (.load 2 (.reg 3)),
            .storeR segULyBank (.reg cntReg) (.load 3 (.reg 3))
          ])
          (.ite (.neq (.reg 2) (.const 1))
            (seqList [
              .storeR segULxBank (.reg cntReg) (.load 2 (.const 0)),
              .storeR segULyBank (.reg cntReg) (.const 0)
            ])
            (seqList [
              .storeR segULxBank (.reg cntReg)
                (.sub (.load 2 (.reg 6))
                  (.div (.mul (.load 4 (.reg 6)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))
                        (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))),
              .storeR segULyBank (.reg cntReg) (.const 0)
            ]))) b8 b9 t9 ∧ t9 ≤ 50 := by
      have h7_8 : b8.regN 7 = (if !pop.2.isEmpty then 1 else 0) := by
        cases isReflect <;> simpa [b8, b7, b6, b5, b4] using h7_3
      have hcnt8 : b8.regN cntReg = emPref.length := hcnt6
      have h8_xs : ∀ i : Fin (T'.m + 1), b8.arrR 2 i.val = T'.xs i := fun i ↦ by
        cases isReflect <;> simp [b8, b7, b6, b5, b4, hX2_ne2.symm, hAS_ne2.symm, h3_xs i]
      have h8_gy : ∀ i : Fin (T'.m + 1), b8.arrR 3 i.val = (T'.groundedKnot i) 1 := fun i ↦ by
        cases isReflect <;> simp [b8, b7, b6, b5, b4, hX2_ne3.symm, hAS_ne3.symm, h3_gy i]
      have h8_ys : ∀ i : Fin (T'.m + 1), b8.arrR 4 i.val = T'.ys i := fun i ↦ by
        cases isReflect <;> simp [b8, b7, b6, b5, b4, hX2_ne4.symm, hAS_ne4.symm, h3_ys i]
      cases hne_p : !pop.2.isEmpty
      · have hcf7 : evalB (.neq (.reg 7) (.const 1)) b8 = false := by
          simp [evalN, h7_8, hne_p]
        by_cases hk0 : k.val = 0
        · have h2_eq1 : b8.regN 2 = 1 := by
            cases isReflect <;> simp [b8, b7, b6, b5, b4, h3_N2, hk0]
          have hct2 : evalB (.neq (.reg 2) (.const 1)) b8 = true := by
            simp [evalN, h2_eq1]
          have huL_eq : uLFinal = T'.leftBase := by simp [uLFinal, hne_p, hk0]
          have e1 : Exec (b := false) (.storeR segULxBank (.reg cntReg) (.load 2 (.const 0)))
              b8 (b8.writeArrR segULxBank emPref.length (uLFinal 0)) 4 := by
            have hv : evalR (.load 2 (.const 0)) b8 = uLFinal 0 := by
              rw [huL_eq]
              have h0 : b8.arrR 2 0 = T'.xs 0 := h8_xs 0
              simp [evalR, evalN, h0, Terrain.leftX_eq_xs_zero]
            rw [← hcnt8, ← hv]; exact .storeR _ _ _ _
          have e2 : Exec (b := false) (.storeR segULyBank (.reg cntReg) (.const 0))
              (b8.writeArrR segULxBank emPref.length (uLFinal 0)) b9 3 := by
            have h1 : evalN (.reg cntReg) (b8.writeArrR segULxBank emPref.length (uLFinal 0)) =
                emPref.length := hcnt8
            have h2 : evalR (.const 0) (b8.writeArrR segULxBank emPref.length (uLFinal 0)) =
                uLFinal 1 := by rw [huL_eq]; simp [evalR]
            dsimp only [b9]; rw [← h1, ← h2]; exact .storeR _ _ _ _
          exact ⟨_, .iteFalse hcf7 (.iteTrue hct2 (.seq e1 e2)), by decide⟩
        · have h2_ne1 : b8.regN 2 ≠ 1 := by
            have : k.succ.val ≠ 1 := by simp [Fin.val_succ]; omega
            cases isReflect <;> simpa [b8, b7, b6, b5, b4, h3_N2] using this
          have hcf2 : evalB (.neq (.reg 2) (.const 1)) b8 = false := by
            simp [evalN, h2_ne1]
          have huL_eq : uLFinal = mkPt (rayBaseX (T'.upperVertex k.castSucc)
              (T'.upperVertex k.succ)) 0 := by simp [uLFinal, hne_p, hk0]
          let b8a := b8.writeArrR segULxBank emPref.length (uLFinal 0)
          have e1 : Exec (b := false) (.storeR segULxBank (.reg cntReg)
              (.sub (.load 2 (.reg 6))
                (.div (.mul (.load 4 (.reg 6)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))
                      (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))))
              b8 b8a 19 := by
            have hv : evalR (.sub (.load 2 (.reg 6))
                (.div (.mul (.load 4 (.reg 6)) (.sub (.load 2 (.reg 2)) (.load 2 (.reg 6))))
                      (.sub (.load 4 (.reg 2)) (.load 4 (.reg 6))))) b8 = uLFinal 0 := by
              have h6_8 : b8.regN 6 = k.castSucc.val := by
                cases isReflect <;> simp [b8, b7, b6, b5, b4, h3_N6]
              have h2_8 : b8.regN 2 = k.succ.val := by
                cases isReflect <;> simp [b8, b7, b6, b5, b4, h3_N2]
              rw [huL_eq]
              simp only [evalR, evalN, h6_8, h2_8, h8_xs k.castSucc, h8_xs k.succ,
                h8_ys k.castSucc, h8_ys k.succ, rayBaseX_eq_formula, Terrain.upperVertex_zero,
                Terrain.upperVertex_one, mkPt_zero]
            dsimp only [b8a]; rw [← hcnt8, ← hv]; exact .storeR _ _ _ _
          have e2 : Exec (b := false) (.storeR segULyBank (.reg cntReg) (.const 0)) b8a b9 3 := by
            have h1 : evalN (.reg cntReg) b8a = emPref.length := hcnt8
            have h2 : evalR (.const 0) b8a = uLFinal 1 := by rw [huL_eq]; simp [evalR]
            change Exec _ b8a (b8a.writeArrR segULyBank emPref.length (uLFinal 1)) 3
            rw [← h1, ← h2]; exact .storeR _ _ _ _
          exact ⟨_, .iteFalse hcf7 (.iteFalse hcf2 (.seq e1 e2)), by decide⟩
      · have hct7 : evalB (.neq (.reg 7) (.const 1)) b8 = true := by
          simp [evalN, h7_8, hne_p]
        have huL_eq : uLFinal = T'.groundedKnot uTop := by simp [uLFinal, hne_p]
        have h3_8 : b8.regN 3 = uTop.val := by cases isReflect <;> simp [b8, b7, b6, b5, b4]
        let b8a := b8.writeArrR segULxBank emPref.length (uLFinal 0)
        have e1 : Exec (b := false) (.storeR segULxBank (.reg cntReg) (.load 2 (.reg 3)))
            b8 b8a 4 := by
          have hv : evalR (.load 2 (.reg 3)) b8 = uLFinal 0 := by
            rw [huL_eq]; simp [evalR, evalN, h3_8, h8_xs uTop, Terrain.groundedKnot_zero_x]
          dsimp only [b8a]; rw [← hcnt8, ← hv]; exact .storeR _ _ _ _
        have e2 : Exec (b := false) (.storeR segULyBank (.reg cntReg) (.load 3 (.reg 3)))
            b8a b9 4 := by
          have h1 : evalN (.reg cntReg) b8a = emPref.length := hcnt8
          have h2 : evalR (.load 3 (.reg 3)) b8a = uLFinal 1 := by
            rw [huL_eq]; simp [evalR, evalN, b8a, h3_8, hULx_ne3.symm, h8_gy uTop]
          change Exec _ b8a (b8a.writeArrR segULyBank emPref.length (uLFinal 1)) 4
          rw [← h1, ← h2]; exact .storeR _ _ _ _
        exact ⟨_, .iteTrue hct7 (.seq e1 e2), by decide⟩
    obtain ⟨t9, eb9, ht9⟩ := eb9
    -- Final 4 updates: `cntReg++`, `arrN 0[top] := k.succ`, `top++`, `k++`:
    let b10 := b9.writeRegN cntReg (emPref.length + 1)
    let b11 := b10.writeArrN 0 pop.1.length k.succ.val
    let b12 := b11.writeRegN 1 (pop.1.length + 1)
    let b13 := b12.writeRegN 2 (k.succ.val + 1)
    have htop9 : b9.regN 1 = pop.1.length := by
      cases isReflect <;> simpa [b9, b8, b7, b6, b5, b4] using hst3.1
    have h2_9 : b9.regN 2 = k.succ.val := by
      cases isReflect <;> simp [b9, b8, b7, b6, b5, b4, h3_N2]
    have eb10 : Exec (b := false) (.setN cntReg (.add (.reg cntReg) (.const 1))) b9 b10 4 := by
      have hv : evalN (.add (.reg cntReg) (.const 1)) b9 = emPref.length + 1 := by
        simp [evalN, b9, b8, b7, hcnt6]
      dsimp only [b10]; rw [← hv]; exact .setN _ _ _
    have eb11 : Exec (b := false) (.storeN 0 (.reg 1) (.reg 2)) b10 b11 3 := by
      have h1 : evalN (.reg 1) b10 = pop.1.length := by simp [evalN, b10, hcnt_ne1.symm, htop9]
      have h2 : evalN (.reg 2) b10 = k.succ.val := by simp [evalN, b10, hcnt_ne2.symm, h2_9]
      dsimp only [b11]; rw [← h1, ← h2]; exact .storeN _ _ _ _
    have eb12 : Exec (b := false) (.setN 1 (.add (.reg 1) (.const 1))) b11 b12 4 := by
      have hv : evalN (.add (.reg 1) (.const 1)) b11 = pop.1.length + 1 := by
        simp [evalN, b11, b10, hcnt_ne1.symm, htop9]
      dsimp only [b12]; rw [← hv]; exact .setN _ _ _
    have eb13 : Exec (b := false) (.setN 2 (.add (.reg 2) (.const 1))) b12 b13 4 := by
      have hv : evalN (.add (.reg 2) (.const 1)) b12 = k.succ.val + 1 := by
        simp [evalN, b12, b11, b10, hcnt_ne2.symm, h2_9]
      dsimp only [b13]; rw [← hv]; exact .setN _ _ _
    -- Prove `Inv b13`, `variant b13 < variant σ`, and potential bound!
    -- Precompute bridge equalities from `b6` and `b13` back to `b3` (avoids `isReflect` blowup):
    have hb6_regN : ∀ r, b6.regN r = b4.regN r := fun r ↦ by cases isReflect <;> simp [b6, b5]
    have hb6_regR : ∀ r : Fin 32, r ≠ 10 → b6.regR r = b3.regR r := fun r hr ↦ by
      cases isReflect <;> simp [b6, b5, b4, hr]
    have hb6_arrR_ne : ∀ id : Fin 16, id ≠ aStarBank →
        b6.arrR id = b3.arrR id ∧ b6.highR id = b3.highR id := fun id hid ↦ by
      cases isReflect <;> simp [b6, b5, b4, hid]
    have hb6_arrN : b6.arrN = b3.arrN ∧ b6.highN = b3.highN := by
      cases isReflect <;> simp [b6, b5, b4]
    have hb13_regN_other : ∀ r : Fin 32, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ cntReg →
        b13.regN r = b3.regN r := fun r h1 h2 h3 hc ↦ by
      simp [b13, b12, b11, b10, b9, b8, b7, h1, h2, hc, hb6_regN r, b4, h3]
    have h2_13 : b13.regN 2 = k.val + 2 := by simp [b13, Fin.val_succ]
    have hst_next_eq : (runMonotoneStack T' (b13.regN 2) (by omega)).1 = k.succ :: pop.1 := by
      have h : runMonotoneStack T' (b13.regN 2) (by omega) =
          runMonotoneStack T' (k.val + 2) (by omega) := by congr 1
      rw [h]; simp only [runMonotoneStack_succ_succ, pop, stPrev]; rfl
    have hpref_next_eq : prefSegs (b13.regN 2) (by omega) = pref ++ edgeLeftSegs T' k := by
      have h : prefSegs (b13.regN 2) (by omega) = prefSegs (k.val + 2) (by omega) := by
        dsimp only [prefSegs]; congr 1
      rw [h]; exact hpref_succ k.val (by omega)
    have hst13 : StackMatches T' (runMonotoneStack T' (b13.regN 2) (by omega)).1 b13 := by
      rw [hst_next_eq]
      refine ⟨by simp [b13, b12], fun idx hi ↦ ?_⟩
      simp only [List.length_cons] at hi
      by_cases hlast : idx = pop.1.length
      · subst hlast; simp [b13, b12, b11]
      · have hlt : idx < pop.1.length := by omega
        have h0_eq : b10.arrN 0 = b3.arrN 0 := by
          simp [b10, b9, b8, b7, hedge0.symm, hb6_arrN.1]
        have hidx_eq : (k.succ :: pop.1)[(k.succ :: pop.1).length - 1 - idx]'(by
            simp only [List.length_cons]; omega) =
            pop.1[pop.1.length - 1 - idx]'(by omega) := by
          have he : (k.succ :: pop.1).length - 1 - idx = (pop.1.length - 1 - idx) + 1 := by
            simp only [List.length_cons]; omega
          simp only [he, List.getElem_cons_succ]
        rw [hidx_eq]
        simpa [b13, b12, b11, hlast, h0_eq] using hst3.2 idx hlt
    have hseg13_raw : SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
        (emPref ++ [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]) b13 := by
      refine segsMatch_append_one (by simp [b13, b12, b11, b10, hcnt_ne2,
        hcnt_ne1]) (fun idx hi ↦ ?_) ?_
      · have hne : idx ≠ emPref.length := Nat.ne_of_lt hi
        have ho := hseg3.2 idx hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 : b13.arrN edgeBank idx = b3.arrN edgeBank idx := by
            simp [b13, b12, b11, b10, b9, b8, b7, hedge0, hne, hb6_arrN.1]
          rw [h1]; exact ho.1
        · have h1 : b13.arrR segX2Bank idx = b3.arrR segX2Bank idx := by
            simp [b13, b12, b11, b10, b9, b8, b7, hX2_ULy, hX2_ULx, hne,
              (hb6_arrR_ne segX2Bank hAS_X2.symm).1]
          rw [h1]; exact ho.2.1
        · have h1 : b13.arrR segULxBank idx = b3.arrR segULxBank idx := by
            simp [b13, b12, b11, b10, b9, b8, b7, hULx_ULy, hX2_ULx.symm, hne,
              (hb6_arrR_ne segULxBank hAS_ULx.symm).1]
          rw [h1]; exact ho.2.2.1
        · have h1 : b13.arrR segULyBank idx = b3.arrR segULyBank idx := by
            simp [b13, b12, b11, b10, b9, b8, b7, hULx_ULy.symm, hX2_ULy.symm, hne,
              (hb6_arrR_ne segULyBank hAS_ULy.symm).1]
          rw [h1]; exact ho.2.2.2
      · refine ⟨by simp [b13, b12, b11, b10, b9, b8, b7, hedge0],
          by simp [b13, b12, b11, b10, b9, b8, hX2_ULy, hX2_ULx],
          by simp [b13, b12, b11, b10, b9, hULx_ULy],
          by simp [b13, b12, b11, b10, b9]⟩
    have hseg13 : SegsMatch T' segX2Bank segULxBank segULyBank edgeBank cntReg
        (prefSegs (b13.regN 2) (by omega)) b13 := by
      rw [hpref_next_eq]
      obtain ⟨hlen_f, hget_f⟩ := popEmitted_eq_edgeLeftSegs_fields T' k
      have hlen_eq : (emPref ++ [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]).length =
          (pref ++ edgeLeftSegs T' k).length := by
        calc (emPref ++ [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]).length
            = (pref ++ (popEmitted T' k false pop.2 ++
                [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal])).length := by
              simp only [emPref, List.append_assoc]
          _ = pref.length + (popEmitted T' k false pop.2 ++
                [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]).length := List.length_append
          _ = pref.length + (edgeLeftSegs T' k).length := congrArg (pref.length + ·) hlen_f
          _ = (pref ++ edgeLeftSegs T' k).length := List.length_append.symm
      refine ⟨hseg13_raw.1.trans hlen_eq, fun idx hi ↦ ?_⟩
      have hidx_raw : idx < (emPref ++ [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]).length :=
        hlen_eq ▸ hi
      have ho := hseg13_raw.2 idx hidx_raw
      have hidx_assoc : idx < (pref ++ (popEmitted T' k false pop.2 ++
          [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal])).length := by
        simpa only [emPref, List.append_assoc] using hidx_raw
      have hget_assoc : (emPref ++ [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal])[idx]'hidx_raw =
          (pref ++ (popEmitted T' k false pop.2 ++
            [LeftBlockerSeg.mk k 0 (T'.xs k.succ) uLFinal]))[idx]'hidx_assoc := by
        simp only [emPref, List.append_assoc]
      rw [hget_assoc] at ho
      by_cases hlt : idx < pref.length
      · simpa [List.getElem_append_left hlt] using ho
      · have hi2 : idx - pref.length < (edgeLeftSegs T' k).length := by
          simp only [List.length_append] at hi; omega
        have hf := hget_f (idx - pref.length) hi2
        simp only [List.getElem_append_right (not_lt.mp hlt)] at ho ⊢
        exact ⟨ho.1.trans (congrArg Fin.val hf.1), ho.2.1.trans hf.2.1,
          ho.2.2.1.trans (congrArg (· 0) hf.2.2), ho.2.2.2.trans (congrArg (· 1) hf.2.2)⟩
    have hpop_len_eq : pop.1.length + pop.2.length = stPrev.length := by
      have hdrop := popStack_eq_drop T' k.succ stPrev hne_stPrev
      have hplt := popStack_snd_length_lt T' k.succ stPrev hne_stPrev
      have h1 : pop.1.length = stPrev.length - pop.2.length := by
        dsimp only [pop]; rw [hdrop.1, List.length_drop]
      dsimp only [pop] at h1 ⊢; omega
    have hlen_em_eq : emPref.length + 1 = (prefSegs (b13.regN 2) (by omega)).length := by
      rw [← hseg13.1]; simp [b13, b12, b11, b10, hcnt_ne2, hcnt_ne1]
    have hlen_em_ge : pref.length + pop.2.length ≤ (prefSegs (b13.regN 2) (by omega)).length := by
      rw [hpref_next_eq, List.length_append, edgeLeftSegs_length]
      have hpop_eq_len : pop.2.length =
          (popStack T' k.succ (runMonotoneStack T' (k.val + 1) (by omega)).1).2.length := rfl
      rw [hpop_eq_len]
      have : max 1 (popStack T' k.succ
          (runMonotoneStack T' (k.val + 1) (by omega)).1).2.length ≥
          (popStack T' k.succ (runMonotoneStack T' (k.val + 1) (by omega)).1).2.length :=
        le_max_right _ _
      omega
    have hpref_mono : (prefSegs (σ.regN 2) hk_le).length ≤
        (prefSegs (b13.regN 2) (by omega)).length := by
      rw [hpref_eq, hpref_next_eq, List.length_append]; exact Nat.le_add_right _ _
    have hInv13 : Inv b13 := by
      refine ⟨by omega, by omega,
        by rw [hb13_regN_other 0 (by decide) (by decide) (by decide) hcnt_ne0.symm, h3_N0],
        hst13, hseg13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hb13_AS : b13.arrR aStarBank = b6.arrR aStarBank := by
          simp [b13, b12, b11, b10, b9, b8, b7, hAS_X2, hAS_ULx, hAS_ULy]
        by_cases hjeq : j = k.succ
        · subst hjeq
          cases isReflect <;> simp [hb13_AS, b6, huTop_eq, aVal]
        · have hj_lt : j.val < σ.regN 2 := by
            have : j.val ≠ k.succ.val := fun h ↦ hjeq (Fin.ext h)
            omega
          have hold := haStar_σ j hj_lt
          have hAS_eq : b3.arrR aStarBank = σ.arrR aStarBank :=
            (hAR3 aStarBank hAS_X2 hAS_ULx hAS_ULy).1
          cases isReflect
          · have hne : j.val ≠ k.val + 1 := fun h ↦ hjeq (Fin.ext (by simpa [Fin.val_succ] using h))
            simpa [hb13_AS, b6, b5, b4, hne, hAS_eq] using hold
          · have hne : T'.m - j.val ≠ T'.m - (k.val + 1) := by
              have h1 : j.val ≤ T'.m := by have := j.isLt; omega
              have h2 : k.val + 1 ≤ T'.m := by omega
              have h3 : j.val ≠ k.val + 1 :=
                fun h ↦ hjeq (Fin.ext (by simpa [Fin.val_succ] using h))
              omega
            simpa [hb13_AS, b6, b5, b4, hne, hAS_eq] using hold
      · intro r hr
        have h10 : r ≠ 10 := fun h ↦ by subst h; omega
        have h11 : r ≠ 11 := fun h ↦ by subst h; omega
        have h1 : b13.regR r = b6.regR r := rfl
        rw [h1, hb6_regR r h10, hRR3 r h11]; exact hRR_σ r hr
      · intro r hr hne
        have h1 : r ≠ 1 := fun h ↦ by subst h; omega
        have h2 : r ≠ 2 := fun h ↦ by subst h; omega
        have h3 : r ≠ 3 := fun h ↦ by subst h; omega
        have h4 : r ≠ 4 := fun h ↦ by subst h; omega
        have h6 : r ≠ 6 := fun h ↦ by subst h; omega
        have h7 : r ≠ 7 := fun h ↦ by subst h; omega
        rw [hb13_regN_other r h1 h2 h3 hne, hRN3 r h1 h3 h4 h7 hne]
        simp [b2, b1, h6, h7, hRN_σ r hr hne]
      · intro id h1 h2 h3 h4
        have h3' := hAR3 id h1 h2 h3
        have h0' := hAR_σ id h1 h2 h3 h4
        have h6' := hb6_arrR_ne id h4
        exact ⟨by simp [b13, b12, b11, b10, b9, b8, b7, h1, h2, h3, h6'.1, h3'.1, b2, b1, h0'.1],
          by simp [b13, b12, b11, b10, b9, b8, b7, h1, h2, h3, h6'.2, h3'.2, b2, b1, h0'.2]⟩
      · intro id h0 he
        have h3' := hAN3 id he
        have h0' := hAN_σ id h0 he
        exact ⟨by simp [b13, b12, b11, b10, b9, b8, b7, h0, he, hb6_arrN.1, h3'.1, b2, b1, h0'.1],
          by simp [b13, b12, b11, b10, b9, b8, b7, h0, he, hb6_arrN.2, h3'.2, b2, b1, h0'.2]⟩
      · have hEq : b13.highR segX2Bank = max (b3.highR segX2Bank) (emPref.length + 1) := by
          simp [b13, b12, b11, b10, b9, b8, b7, hX2_ULy, hX2_ULx,
            (hb6_arrR_ne segX2Bank hAS_X2.symm).2]
        rw [hEq, hlen_em_eq]
        exact max_le (hH3_1.trans (max_le (hHX2.trans (max_le_max_left _ hpref_mono))
          (le_max_of_le_right hlen_em_ge))) (le_max_right _ _)
      · have hEq : b13.highR segULxBank = max (b3.highR segULxBank) (emPref.length + 1) := by
          simp [b13, b12, b11, b10, b9, b8, b7, hULx_ULy, hX2_ULx.symm,
            (hb6_arrR_ne segULxBank hAS_ULx.symm).2]
        rw [hEq, hlen_em_eq]
        exact max_le (hH3_2.trans (max_le (hHULx.trans (max_le_max_left _ hpref_mono))
          (le_max_of_le_right hlen_em_ge))) (le_max_right _ _)
      · have hEq : b13.highR segULyBank = max (b3.highR segULyBank) (emPref.length + 1) := by
          simp [b13, b12, b11, b10, b9, b8, b7, hULx_ULy.symm, hX2_ULy.symm,
            (hb6_arrR_ne segULyBank hAS_ULy.symm).2]
        rw [hEq, hlen_em_eq]
        exact max_le (hH3_3.trans (max_le (hHULy.trans (max_le_max_left _ hpref_mono))
          (le_max_of_le_right hlen_em_ge))) (le_max_right _ _)
      · have h3_AS : b3.highR aStarBank = σ.highR aStarBank :=
          (hAR3 aStarBank hAS_X2 hAS_ULx hAS_ULy).2
        have hb13_hAS : b13.highR aStarBank = b6.highR aStarBank := by
          simp [b13, b12, b11, b10, b9, b8, b7, hAS_X2, hAS_ULx, hAS_ULy]
        rw [hb13_hAS]
        cases isReflect <;> simp only [b6, b5, b4, Bool.false_eq_true, ↓reduceIte,
            RealRAMState.writeArrR_highR_self, RealRAMState.writeRegR_highR,
            RealRAMState.writeRegN_highR, h3_AS]
        · exact max_le hHAS (le_max_of_le_right (by omega))
        · exact max_le hHAS (le_max_of_le_right (by omega))
      · have h3_N0H : b3.highN 0 = σ.highN 0 := (hAN3 0 hedge0.symm).2
        have hpop_le : pop.1.length + 1 ≤ b13.regN 2 := by
          have := hst_σ.1
          have hst_bd : stPrev.length ≤ σ.regN 2 := by
            have := hpref_len_le (σ.regN 2) hk_le
            have hinv_s := runMonotoneStack_invariant T' (k.val + 1) (by omega) (Nat.succ_pos _)
            -- Simple bound: every element of `stPrev` is `< k + 1` and strictly decreasing!
            have hdec : ∀ j (hj : j < stPrev.length), (stPrev[j]'hj).val + j ≤ k.val := by
              intro j; induction j with
              | zero => intro hj; have := hinv_s.2.2.2.2.1 _ (List.getElem_mem hj); omega
              | succ j' ih =>
                intro hj
                have h1 : (stPrev[j' + 1]'hj).val < (stPrev[j']'(by omega)).val :=
                  hinv_s.2.2.2.1 j' hj
                have h2 := ih (by omega); omega
            have hpos_st := List.length_pos_of_ne_nil hne_stPrev
            have h0 := hdec (stPrev.length - 1) (by omega)
            omega
          omega
        have h2_le : σ.regN 2 ≤ b13.regN 2 := by omega
        have hEq : b13.highN 0 = max (σ.highN 0) (pop.1.length + 1) := by
          simp [b13, b12, b11, b10, b9, b8, b7, hedge0.symm, hb6_arrN.2, h3_N0H]
        rw [hEq]
        exact max_le (hHN0.trans (max_le_max_left _ h2_le)) (le_max_of_le_right hpop_le)
      · have hEq : b13.highN edgeBank = max (b3.highN edgeBank) (emPref.length + 1) := by
          simp [b13, b12, b11, b10, b9, b8, b7, hedge0, hb6_arrN.2]
        rw [hEq, hlen_em_eq]
        exact max_le (hH3_4.trans (max_le (hHedge.trans (max_le_max_left _ hpref_mono))
          (le_max_of_le_right hlen_em_ge))) (le_max_right _ _)
    have hcost_g : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
    have hc4 : 1 + costN (.load 0 (.sub (.reg 1) (.const 1))) ≤ 10 := by decide
    refine ⟨b13, _,
      .seq eb1 (.seq eb2 (.seq eb3 (.seq eb4 (.seq eb5 (.seq eb6 (.seq eb7 (.seq eb8
        (.seq eb9 (.seq eb10 (.seq eb11 (.seq eb12 eb13))))))))))),
      hInv13, by simp only [variant, h2_13]; omega, ?_⟩
    have h1_old : σ.regN 1 = stPrev.length := by rw [hstPrev_eq]; exact hst_σ.1
    have h1_new : b13.regN 1 = pop.1.length + 1 := by simp [b13, b12]
    dsimp only [Phi]
    rw [h2_13, h1_old, h1_new]
    dsimp only [pop] at hpop_len_eq ⊢
    omega
  obtain ⟨σf, tw, hew, hInvF, hguardF, htw⟩ :=
    exec_while_potential Inv variant Phi hstep i5 hInv_init
  obtain ⟨hk_le, hk_ge1, hN0_f, hst_f, hseg_f, haStar_f, hRR_f, hRN_f, hAR_f, hAN_f,
    hHX2, hHULx, hHULy, hHAS, hHN0, hHedge⟩ := hInvF
  have hk_end : σf.regN 2 = T'.m + 1 := by
    have hgt : T'.m < σf.regN 2 := by simpa [evalN, hN0_f] using hguardF
    omega
  have hup_eq : prefSegs (σf.regN 2) hk_le = upperLeftSegs T' := by
    simp only [prefSegs, upperLeftSegs_eq_flatMap, hk_end]; rfl
  have hst_end : StackMatches T' (runMonotoneStack T' (T'.m + 1) (le_refl _)).1 σf := by
    have hfn : ∀ (n : ℕ) (hn : n ≤ T'.m + 1), n = T'.m + 1 →
        (runMonotoneStack T' n hn).1 = (runMonotoneStack T' (T'.m + 1) (le_refl _)).1 := by
      rintro _ _ rfl; rfl
    rwa [hfn (σf.regN 2) hk_le hk_end] at hst_f
  have hup_len : (upperLeftSegs T').length ≤ 2 * T'.m := (upperLeftSegs_spec T').2.1
  have h1_init : i5.regN 1 = 1 := by cases isReflect <;> simp [i5, i4, i3, i2, i1, hcnt_ne1.symm]
  have h2_init : i5.regN 2 = 1 := by cases isReflect <;> simp [i5, i4, i3, i2, i1, hcnt_ne2.symm]
  refine ⟨σf, _,
    .seq he_i1 (.seq he_i2 (.seq he_i3 (.seq he_i4 (.seq hei5 hew)))),
    hst_end,
    by rwa [hup_eq] at hseg_f,
    fun k ↦ haStar_f k (by omega), hN0_f, hRR_f, hRN_f, hAR_f, hAN_f,
    hHX2.trans (max_le_max_left _ (by rw [hup_eq]; exact hup_len)),
    hHULx.trans (max_le_max_left _ (by rw [hup_eq]; exact hup_len)),
    hHULy.trans (max_le_max_left _ (by rw [hup_eq]; exact hup_len)),
    hHAS, hHN0.trans (max_le_max_left _ (by omega)),
    hHedge.trans (max_le_max_left _ (by rw [hup_eq]; exact hup_len)), ?_⟩
  have hcost_g : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
  dsimp only [Phi] at htw
  rw [h1_init, h2_init] at htw
  omega

end Papers.arxiv_2206_02396


