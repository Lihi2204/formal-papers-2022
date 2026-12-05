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

/-!
# Linear-Time Terrain Diameter Algorithm (Theorem 2)

This module formalizes **Theorem 2** (`thm:diameteroft`, `main.tex:438-446`) of Vahideh Keikha,
*"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`): every 1.5D terrain admits a diameter
segment with an endpoint on the base `ℬ`, and such a diameter segment (together with its exact
length `terrainDiameter T`) is computed by a pure algebraic Real-RAM program (`Stmt false`) in
`O(n)` steps and `O(n)` space via two left-to-right lower-convex-hull monotone-stack passes (one on
`T` and one on `T.reflect`).

## Main definitions

* `Papers.arxiv_2206_02396.monotoneStackPassProg`: pure Real-RAM (`Stmt false`) linear-time
  monotone-stack pass evaluating all positive-slope 2-vertex grounded chords.
* `Papers.arxiv_2206_02396.diameterProg`: pure Real-RAM (`Stmt false`) `O(n)`-time, `O(n)`-space
  diameter algorithm computing a base-touching diameter segment `(p, q)` in `regR 1..4` and
  `terrainDiameter T` in `regR 0`.

## Main results

* `Papers.arxiv_2206_02396.exec_monotoneStackPassProg`: exact simulation and amortized `O(m)`
  step bound of a single monotone-stack pass.
* `Papers.arxiv_2206_02396.exec_diameterProg`: full correctness, `O(n)` step bound, and `O(n)`
  peak-space bound of `diameterProg`.
* `Papers.arxiv_2206_02396.theorem_diameter_linear_time`: **Theorem 2** (`thm:diameteroft`,
  `main.tex:438-446`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set


/-- Copy `T` from `(arrR 0, arrR 1)` into active pass buffers `(arrR 2, arrR 3, arrR 4)`. -/
@[expose] def loadForwardProg : Stmt false :=
  Stmt.forRange 5 (.const 0) (.add (.reg 0) (.const 1)) (seqList [
    .storeR 2 (.reg 5) (.load 0 (.reg 5)),
    .ite (.neq (.reg 5) (.const 0))
      (.storeR 3 (.reg 5) (.const 0))
      (.storeR 3 (.reg 5) (.load 1 (.reg 5))),
    .storeR 4 (.reg 5) (.load 1 (.reg 5))
  ])

/-- Copy `T.reflect` from `(arrR 0, arrR 1)` into active pass buffers `(arrR 2, arrR 3, arrR 4)`. -/
@[expose] def loadReflectProg : Stmt false :=
  Stmt.forRange 5 (.const 0) (.add (.reg 0) (.const 1)) (seqList [
    .setN 6 (.sub (.reg 0) (.reg 5)),
    .storeR 2 (.reg 5) (.neg (.load 0 (.reg 6))),
    .ite (.neq (.reg 5) (.const 0))
      (.storeR 3 (.reg 5) (.const 0))
      (.storeR 3 (.reg 5) (.load 1 (.reg 6))),
    .storeR 4 (.reg 5) (.load 1 (.reg 6))
  ])

/-- Save `regR 0..4` into `regR 25..29`. -/
@[expose] def saveBestStmt : Stmt false :=
  seqList [
    .setR 25 (.reg 0),
    .setR 26 (.reg 1),
    .setR 27 (.reg 2),
    .setR 28 (.reg 3),
    .setR 29 (.reg 4)
  ]

/-- Un-reflect Pass 2's segment (`x ↦ -x`) and retain the longer of Pass 1 (`regR 25..29`) and
Pass 2 (`regR 0..4`) in `regR 0..4`. -/
@[expose] def mergePass2Stmt : Stmt false :=
  seqList [
    .setR 1 (.neg (.reg 1)),
    .setR 3 (.neg (.reg 3)),
    Stmt.ifThen (.rlt (.reg 0) (.reg 25)) (seqList [
      .setR 0 (.reg 25),
      .setR 1 (.reg 26),
      .setR 2 (.reg 27),
      .setR 3 (.reg 28),
      .setR 4 (.reg 29)
    ])
  ]

/-- Full `O(n)`-time, `O(n)`-space pure Real-RAM (`Stmt false`) algorithm for **Theorem 2**
(`thm:diameteroft`): runs `monotoneStackPassProg` on `T`, saves the result in `regR 25..29`,
runs `monotoneStackPassProg` on `T.reflect`, reflects the Pass 2 segment back into `T`, and
retains the longer of the two in `regR 0..4`. -/
@[expose] def diameterProg : Stmt false :=
  .seq loadForwardProg
    (.seq monotoneStackPassProg
      (.seq saveBestStmt
        (.seq loadReflectProg
          (.seq monotoneStackPassProg mergePass2Stmt))))


/-- Exact simulation and amortized `O(m)` step bound of `monotoneStackPassProg` on any terrain `T`
loaded in `(regN 0, arrR 2, arrR 3, arrR 4)`. -/
theorem exec_monotoneStackPassProg (T : Terrain) (σ₀ : RealRAMState)
    (hload : ActiveTerrainLoaded T σ₀) :
    let res := runMonotoneStack T (T.m + 1) (le_refl _)
    ∃ σ' t, Exec monotoneStackPassProg σ₀ σ' t ∧
      BestSegInv T σ' ∧
      dist T.leftBase T.rightBase ≤ σ'.regR 0 ∧
      (∀ (u w : Fin (T.m + 1)), (u, w) ∈ res.2.2 →
        (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0) (T.groundedKnot w) ≤
          σ'.regR 0) ∧
      (∀ (u w k : Fin (T.m + 1)), (u, w, k) ∈ res.2.1 →
        (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 →
        ∀ hk : 1 ≤ k.val,
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
          (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
            (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) ≤ σ'.regR 0) ∧
      (∀ j, (hj : j + 1 < res.1.length) →
        let u := res.1[j + 1]'hj
        let w := res.1[j]'(by omega)
        (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
          (mkPt T.rightX (lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX)) ≤ σ'.regR 0) ∧
      σ'.regN 0 = T.m ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, σ'.highN id ≤ T.m + 1) ∧
      (∀ r : Fin 32, 20 ≤ r.val → σ'.regR r = σ₀.regR r) ∧
      t ≤ 670 * (T.m + 1) + 60 := by
  intro res
  have hx0 : σ₀.arrR 2 0 = T.leftX := hload.2.1 0
  have hxm : σ₀.arrR 2 (σ₀.regN 0) = T.rightX := by rw [hload.1]; exact hload.2.1 (Fin.last T.m)
  -- Phase 1: `passInitStmt`
  let σ₁ := (((((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR
    2 0).writeRegR 3 T.rightX).writeRegR 4 0).writeArrN 0 0 0).writeRegN 1 1).writeRegN 2 1
  have he_init : Exec passInitStmt σ₀ σ₁ 23 := by
    rw [passInitStmt_eq_seq]
    have e0 : Exec (b := false) (.setR 0 (.sub (.load 2 (.reg 0)) (.load 2 (.const 0))))
        σ₀ (σ₀.writeRegR 0 (T.rightX - T.leftX)) 6 := by
      have hv : evalR (.sub (.load 2 (.reg 0)) (.load 2 (.const 0))) σ₀ = T.rightX - T.leftX := by
        simp [evalR, evalN, hx0, hxm]
      rw [← hv]; exact .setR _ _ _
    have e1 : Exec (b := false) (.setR 1 (.load 2 (.const 0)))
        (σ₀.writeRegR 0 (T.rightX - T.leftX))
        ((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX) 3 := by
      have hv : evalR (.load 2 (.const 0)) (σ₀.writeRegR 0 (T.rightX - T.leftX)) = T.leftX := by
        simp [evalR, evalN, hx0]
      rw [← hv]; exact .setR _ _ _
    have e2 : Exec (b := false) (.setR 2 (.const 0))
        ((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX)
        (((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0) 2 := .setR _ _ _
    have e3 : Exec (b := false) (.setR 3 (.load 2 (.reg 0)))
        (((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0)
        ((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX) 3 := by
      have hv : evalR (.load 2 (.reg 0))
          (((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0) =
          T.rightX := by simp [evalR, evalN, hxm]
      rw [← hv]; exact .setR _ _ _
    have e4 : Exec (b := false) (.setR 4 (.const 0))
        ((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX)
        (((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0) 2 := .setR _ _ _
    have e5 : Exec (b := false) (.storeN 0 (.const 0) (.const 0))
        (((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0)
        ((((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0).writeArrN 0 0 0) 3 := .storeN _ _ _ _
    have e6 : Exec (b := false) (.setN 1 (.const 1))
        ((((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0).writeArrN 0 0 0)
        (((((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0).writeArrN 0 0 0).writeRegN 1 1) 2 := .setN _ _ _
    have e7 : Exec (b := false) (.setN 2 (.const 1))
        (((((((σ₀.writeRegR 0 (T.rightX - T.leftX)).writeRegR 1 T.leftX).writeRegR 2 0).writeRegR
          3 T.rightX).writeRegR 4 0).writeArrN 0 0 0).writeRegN 1 1) σ₁ 2 := .setN _ _ _
    exact .seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 e7))))))
  have hbase_dist : dist T.leftBase T.rightBase = T.rightX - T.leftX :=
    dist_of_y_zero rfl rfl T.leftX_lt_rightX.le
  -- Phase 2: `passOuterLoop` via `exec_while_potential`!
  let Inv : RealRAMState → Prop := fun σ ↦
    ∃ hk_le : σ.regN 2 ≤ T.m + 1,
      1 ≤ σ.regN 2 ∧
      ActiveTerrainLoaded T σ ∧ BestSegInv T σ ∧
      T.rightX - T.leftX ≤ σ.regR 0 ∧
      StackMatches T (runMonotoneStack T (σ.regN 2) hk_le).1 σ ∧
      (∀ (u w : Fin (T.m + 1)), (u, w) ∈ (runMonotoneStack T (σ.regN 2) hk_le).2.2 →
        (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0) (T.groundedKnot w) ≤
          σ.regR 0) ∧
      (∀ (u w k : Fin (T.m + 1)), (u, w, k) ∈ (runMonotoneStack T (σ.regN 2) hk_le).2.1 →
        (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
        T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
        cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 →
        ∀ hk : 1 ≤ k.val,
        dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
          (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
            (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) ≤ σ.regR 0) ∧
      σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
      (∀ r : Fin 32, 20 ≤ r.val → σ.regR r = σ₀.regR r)
  let var : RealRAMState → ℕ := fun σ ↦ T.m + 1 - σ.regN 2
  let Phi : RealRAMState → ℕ := fun σ ↦ 470 * (T.m + 1 - σ.regN 2) + 260 * σ.regN 1
  have houter := exec_while_potential (c := .nle (.reg 2) (.reg 0))
    (body := .seq passPopLoop (seqList [
      .setN 3 (.load 0 (.sub (.reg 1) (.const 1))),
      .setN 4 (.reg 2),
      checkPushCandStmt,
      .storeN 0 (.reg 1) (.reg 2),
      .setN 1 (.add (.reg 1) (.const 1)),
      .setN 2 (.add (.reg 2) (.const 1))])) Inv var Phi (fun σ hInv hguard ↦ by
    obtain ⟨hk_le, hk1, hld, hbst, hgeB, hst, hpush_c, hpop_c, hAR, hHR, hR20⟩ := hInv
    have hk_le_m : σ.regN 2 ≤ T.m := by
      have h : decide (σ.regN 2 ≤ σ.regN 0) = true := hguard
      have h' := of_decide_eq_true h
      rw [hld.1] at h'
      exact h'
    obtain ⟨n'', hn''⟩ : ∃ n'', σ.regN 2 = n'' + 1 := ⟨σ.regN 2 - 1, by omega⟩
    let k : Fin (T.m + 1) := ⟨n'' + 1, by omega⟩
    have hk_eq : σ.regN 2 = k.val := hn''
    have hrun_eq : runMonotoneStack T (σ.regN 2) hk_le =
        runMonotoneStack T (n'' + 1) (by omega) := by congr 1
    obtain ⟨hne_p, hlast_p, hhead_p, hstr_p, hlt_p, hconv_p, hlow_p, _, _⟩ :=
      runMonotoneStack_invariant T (n'' + 1) (by omega) (by omega)
    set st := (runMonotoneStack T (n'' + 1) (by omega)).1
    have hst' : StackMatches T st σ := by
      have hfst : (runMonotoneStack T (σ.regN 2) hk_le).1 = st := congrArg Prod.fst hrun_eq
      rwa [hfst] at hst
    have hpop_inv := popStack_invariant T k st hne_p hlast_p hstr_p
      (fun x hx ↦ by change x.val < n'' + 1; exact hlt_p x hx)
      hconv_p (fun j hj r hr ↦ hlow_p j hj r hr)
      (fun r h1 h2 ↦ by
        rw [hhead_p] at h1
        have h1' : n'' < r.val := h1
        have h2' : r.val < n'' + 1 := h2
        omega)
    obtain ⟨σp, tp, hep, hld_p, hbst_p, hst_p, hge_p, hcand_p, hN0_p, hN2_p, hAR_p, hAN_p, hHR_p,
        hHN_p, hR20_p, htp⟩ :=
      exec_popLoop T k st σ hld hbst hst' hk_eq hne_p hstr_p
        (fun x hx ↦ by change x.val < n'' + 1; exact hlt_p x hx)
        (fun j hj r hr ↦ hlow_p j hj r hr)
    set pop := popStack T k st
    have hpop_ne : pop.1 ≠ [] := popStack_fst_ne_nil T k st hne_p
    cases hpop_st : pop.1 with
    | nil => exact (hpop_ne hpop_st).elim
    | cons u rest =>
      have htop_p : σp.regN 1 = rest.length + 1 := by
        simpa [pop, hpop_st] using hst_p.1
      have hu_arr_p : σp.arrN 0 (σp.regN 1 - 1) = u.val := by
        have h1 := hst_p.2 rest.length (by simp [pop, hpop_st])
        have hlen_p : pop.1.length = rest.length + 1 := by simp [hpop_st]
        have hget : pop.1[pop.1.length - 1 - rest.length]'(by omega) = u := by
          simp [hpop_st]
        rw [htop_p]
        simpa [pop, hget] using h1
      let σq := (σp.writeRegN 3 u.val).writeRegN 4 k.val
      have he_q1 : Exec (b := false) (.setN 3 (.load 0 (.sub (.reg 1) (.const 1))))
          σp (σp.writeRegN 3 u.val) 5 := by
        have hv : evalN (.load 0 (.sub (.reg 1) (.const 1))) σp = u.val := by
          simp [evalN, hu_arr_p]
        rw [← hv]; exact .setN _ _ _
      have he_q2 : Exec (b := false) (.setN 4 (.reg 2)) (σp.writeRegN 3 u.val) σq 2 := by
        have hv : evalN (.reg 2) (σp.writeRegN 3 u.val) = k.val := by
          simp [evalN, hN2_p, hk_eq]
        dsimp only [σq]; rw [← hv]; exact .setN _ _ _
      have hpop1_eq : (popStack T k st).1 = u :: rest := hpop_st
      have huk : u < k := hpop_inv.2.2.2.1 u (by rw [hpop1_eq]; exact List.mem_cons_self)
      have habove_uk : ∀ r : Fin (T.m + 1), r < k →
          0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot k) (T.groundedKnot r) := fun r hr ↦ by
        have h1 := hpop_inv.2.2.2.2.2.2.1 r hr
        have hhead : (popStack T k st).1.head hpop_ne = u := by simp [hpop1_eq]
        rwa [hhead] at h1
      have hld_q : ActiveTerrainLoaded T σq :=
        ⟨by simp [σq, hld_p.1], hld_p.2.1, hld_p.2.2.1, hld_p.2.2.2.1, hld_p.2.2.2.2.1,
          hld_p.2.2.2.2.2⟩
      obtain ⟨σr, tr, her, hbst_r, hge_r, hcand_r, hNr, hARr, hANr, hHRr, hHNr, hR20r, htr⟩ :=
        exec_checkPushCandStmt hld_q (by simpa [bestSegInv_iff, σq] using hbst_p)
          (by simp [σq]) (by simp [σq]) huk habove_uk
      let σs := ((σr.writeArrN 0 (rest.length + 1) k.val).writeRegN 1 (rest.length + 2)).writeRegN
        2 (n'' + 2)
      have htop_r : σr.regN 1 = rest.length + 1 := by rw [hNr]; simp [σq, htop_p]
      have hk_r : σr.regN 2 = n'' + 1 := by rw [hNr]; simp [σq, hN2_p, hn'']
      have he_s1 : Exec (b := false) (.storeN 0 (.reg 1) (.reg 2)) σr
          (σr.writeArrN 0 (rest.length + 1) k.val) 3 := by
        have hv1 : evalN (.reg 1) σr = rest.length + 1 := htop_r
        have hv2 : evalN (.reg 2) σr = k.val := hk_r
        rw [← hv1, ← hv2]; exact .storeN _ _ _ _
      have he_s2 : Exec (b := false) (.setN 1 (.add (.reg 1) (.const 1)))
          (σr.writeArrN 0 (rest.length + 1) k.val)
          ((σr.writeArrN 0 (rest.length + 1) k.val).writeRegN 1 (rest.length + 2)) 4 := by
        have hv : evalN (.add (.reg 1) (.const 1)) (σr.writeArrN 0 (rest.length + 1) k.val) =
            rest.length + 2 := by simp [evalN, htop_r]
        rw [← hv]; exact .setN _ _ _
      have he_s3 : Exec (b := false) (.setN 2 (.add (.reg 2) (.const 1)))
          ((σr.writeArrN 0 (rest.length + 1) k.val).writeRegN 1 (rest.length + 2)) σs 4 := by
        have hv : evalN (.add (.reg 2) (.const 1))
            ((σr.writeArrN 0 (rest.length + 1) k.val).writeRegN 1 (rest.length + 2)) =
            n'' + 2 := by simp [evalN, hk_r]
        dsimp only [σs]; rw [← hv]; exact .setN _ _ _
      have hstep_exec := Exec.seq hep (.seq he_q1 (.seq he_q2 (.seq her
        (.seq he_s1 (.seq he_s2 he_s3)))))
      have hlen_bound : rest.length + 1 ≤ n'' + 1 := by
        -- `st` is strictly decreasing with elements `< n'' + 1`, so `pop.1.length ≤ n'' + 1`!
        have hlen_le : ∀ (L : List (Fin (T.m + 1))) (B : ℕ),
            (∀ j, (hj : j + 1 < L.length) → (L[j + 1]'hj) < (L[j]'(by omega))) →
            (∀ x ∈ L, x.val < B) → L.length ≤ B := by
          intro L B hdec hltB
          have hnodup : L.Nodup := List.pairwise_iff_getElem.mpr
            (fun i j hi hj hij ↦ by
              have hlt_ij : ∀ d, (hbd : i + d < L.length) → d > 0 → L[i + d]'hbd < L[i]'hi := by
                intro d
                induction d with
                | zero => intro _ h0; omega
                | succ d' ihd =>
                  intro hbd _
                  cases d' with
                  | zero => exact hdec i hbd
                  | succ d'' =>
                    exact (hdec (i + d'' + 1) hbd).trans (ihd (by omega) (Nat.succ_pos _))
              have hlt' := hlt_ij (j - i) (by omega) (by omega)
              have hj_eq : i + (j - i) = j := by omega
              have : L[j]'hj < L[i]'hi := by simpa [hj_eq] using hlt'
              exact ne_of_gt this)
          have hsub : L.toFinset ⊆ Finset.univ.filter (fun x : Fin (T.m + 1) ↦ x.val < B) := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltB x (List.mem_toFinset.mp hx)⟩
          have hcard : (Finset.univ.filter (fun x : Fin (T.m + 1) ↦ x.val < B)).card ≤ B := by
            calc (Finset.univ.filter (fun x : Fin (T.m + 1) ↦ x.val < B)).card
                = ((Finset.univ.filter (fun x : Fin (T.m + 1) ↦ x.val < B)).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range B).card := Finset.card_le_card fun v hv ↦ by
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
              _ = B := Finset.card_range B
          calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ ≤ B := hcard
        have h1 := hlen_le pop.1 (n'' + 1) hpop_inv.2.2.1
          (fun x hx ↦ hpop_inv.2.2.2.1 x hx)
        simpa [hpop_st] using h1
      refine ⟨σs, _, hstep_exec, ?_, ?_, ?_⟩
      · have hk_s : σs.regN 2 = n'' + 2 := by simp [σs]
        have hk_s_le : σs.regN 2 ≤ T.m + 1 := by omega
        have hrun_s : runMonotoneStack T (σs.regN 2) hk_s_le =
            runMonotoneStack T (n'' + 2) (by omega) := by congr 1
        refine ⟨hk_s_le, by omega, ?_, by simpa [bestSegInv_iff, σs] using hbst_r,
          hgeB.trans (hge_p.trans hge_r), ?_, ?_, ?_,
          by simp only [σs, RealRAMState.writeRegN_arrR, RealRAMState.writeArrN_arrR, hARr, σq,
            hAR_p, hAR],
          by simp only [σs, RealRAMState.writeRegN_highR, RealRAMState.writeArrN_highR, hHRr, σq,
            hHR_p, hHR],
          fun r hr ↦ by simp only [σs, RealRAMState.writeRegN_regR, RealRAMState.writeArrN_regR,
            hR20r r hr, σq, hR20_p r hr, hR20 r hr]⟩
        · refine ⟨by simp [σs, hNr, σq, hld_p.1], ?_, ?_, ?_, ?_, fun id ↦ ?_⟩
          · simp only [σs, RealRAMState.writeRegN_arrR, RealRAMState.writeArrN_arrR, hARr, σq]
            exact hld_p.2.1
          · simp only [σs, RealRAMState.writeRegN_arrR, RealRAMState.writeArrN_arrR, hARr, σq]
            exact hld_p.2.2.1
          · simp only [σs, RealRAMState.writeRegN_arrR, RealRAMState.writeArrN_arrR, hARr, σq]
            exact hld_p.2.2.2.1
          · simp only [σs, RealRAMState.writeRegN_highR, RealRAMState.writeArrN_highR, hHRr, σq]
            exact hld_p.2.2.2.2.1
          · simp only [σs, RealRAMState.writeRegN_highN]
            by_cases hid : id = 0
            · subst hid
              rw [RealRAMState.writeArrN_highN_self, hHNr]
              exact max_le (hld_p.2.2.2.2.2 0) (by omega)
            · rw [RealRAMState.writeArrN_highN_ne _ hid, hHNr]
              exact hld_p.2.2.2.2.2 id
        · rw [hrun_s]
          have hst_next : (runMonotoneStack T (n'' + 2) (by omega)).1 = k :: u :: rest := by
            simp only [runMonotoneStack_succ_succ]; rw [hpop1_eq]
          rw [hst_next]
          refine ⟨by simp [σs], fun idx hidx ↦ ?_⟩
          simp only [List.length_cons] at hidx
          simp only [σs, RealRAMState.writeRegN_arrN]
          by_cases htop_idx : idx = rest.length + 1
          · subst htop_idx
            rw [RealRAMState.writeArrN_arrN_self]
            simp
          · rw [RealRAMState.writeArrN_arrN_ne_idx _ _ htop_idx, hANr]
            have h1 := hst_p.2 idx (by rw [hpop_st]; simp only [List.length_cons]; omega)
            have hget : (k :: u :: rest)[(k :: u :: rest).length - 1 - idx]'(by
                simp only [List.length_cons]; omega) =
                pop.1[pop.1.length - 1 - idx]'(by
                rw [hpop_st]; simp only [List.length_cons]; omega) := by
              convert List.getElem_cons_succ k (u :: rest) ((u :: rest).length - 1 - idx)
                (by simp only [List.length_cons]; omega) using 2
              · simp only [List.length_cons]; omega
              · simp [hpop_st]
            simp only [σq, RealRAMState.writeRegN_arrN]
            exact h1.trans (congrArg Fin.val hget.symm)
        · intro a b hab hy hb
          rw [hrun_s] at hab
          simp only [runMonotoneStack_succ_succ, List.mem_append] at hab
          rcases hab with hnew | hold
          · change (a, b) ∈ (match pop.1 with | u' :: _ => [(u', k)] | [] => []) at hnew
            simp only [hpop_st, List.mem_singleton] at hnew
            injection hnew with h1 h2; subst a; subst b
            exact hcand_r hy hb
          · exact (hpush_c a b (hrun_eq ▸ hold) hy hb).trans (hge_p.trans hge_r)
        · intro a b c habc hy hb hcr hk1c
          rw [hrun_s] at habc
          simp only [runMonotoneStack_succ_succ, List.mem_append, List.mem_map] at habc
          rcases habc with ⟨⟨a', b'⟩, hmem, hEq⟩ | hold
          · rcases hEq with ⟨rfl, rfl, rfl⟩
            exact (hcand_p a' b' hmem hy hb hcr hk1c).trans hge_r
          · exact (hpop_c a b c (hrun_eq ▸ hold) hy hb hcr hk1c).trans (hge_p.trans hge_r)
      · simp only [var, σs, RealRAMState.writeRegN_regN_self]; omega
      · simp only [Phi, σs, RealRAMState.writeRegN_regN_self,
          RealRAMState.writeRegN_regN_ne _ (by decide : (1 : Fin 32) ≠ 2)]
        have hcost_g : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
        have hpop_len : pop.1.length + pop.2.length = st.length := hpop_inv.1
        have hst_len : σ.regN 1 = st.length := hst'.1
        have hpop_len' : pop.1.length = rest.length + 1 := by simp [hpop_st]
        omega)
  have hInv₁ : Inv σ₁ := by
    refine ⟨by simp [σ₁], by simp [σ₁], ?_, ?_, by simp [σ₁], ?_,
      fun _ _ hm ↦ by simp [σ₁] at hm,
      fun _ _ _ hm ↦ by simp [σ₁] at hm, rfl, rfl, fun r hr ↦ ?_⟩
    · refine ⟨by simp [σ₁, hload.1], hload.2.1, hload.2.2.1, hload.2.2.2.1, hload.2.2.2.2.1,
        fun id ↦ ?_⟩
      simp only [σ₁, RealRAMState.writeRegN_highN]
      by_cases hid : id = 0
      · subst hid
        rw [RealRAMState.writeArrN_highN_self]
        exact max_le (hload.2.2.2.2.2 0) (by omega)
      · rw [RealRAMState.writeArrN_highN_ne _ hid]; exact hload.2.2.2.2.2 id
    · refine ⟨⟨le_refl _, T.leftX_lt_rightX.le, by simp [σ₁]⟩, ?_, ?_⟩
      · have hp : mkPt (σ₁.regR 1) (σ₁.regR 2) = T.leftBase :=
          point_ext (by simp [σ₁]) (by simp [σ₁])
        have hq : mkPt (σ₁.regR 3) (σ₁.regR 4) = T.rightBase :=
          point_ext (by simp [σ₁]) (by simp [σ₁])
        rw [hp, hq]
        exact T.visible_of_mem_base ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
          ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩
      · have hp : mkPt (σ₁.regR 1) (σ₁.regR 2) = T.leftBase :=
          point_ext (by simp [σ₁]) (by simp [σ₁])
        have hq : mkPt (σ₁.regR 3) (σ₁.regR 4) = T.rightBase :=
          point_ext (by simp [σ₁]) (by simp [σ₁])
        rw [hp, hq, hbase_dist]; simp [σ₁]
    · have hrun1 : (runMonotoneStack T (σ₁.regN 2) (by simp [σ₁])).1 = [⟨0, by omega⟩] := by
        have h2 : runMonotoneStack T (σ₁.regN 2) (by simp [σ₁]) =
            runMonotoneStack T 1 (by omega) := by congr 1
        rw [h2]; rfl
      rw [hrun1]
      refine ⟨by simp [σ₁], fun idx hidx ↦ ?_⟩
      have hidx0 : idx = 0 := Nat.lt_one_iff.mp hidx
      subst hidx0; simp [σ₁]
    · have hne0 : r ≠ 0 := fun h ↦ by subst h; omega
      have hne1 : r ≠ 1 := fun h ↦ by subst h; omega
      have hne2 : r ≠ 2 := fun h ↦ by subst h; omega
      have hne3 : r ≠ 3 := fun h ↦ by subst h; omega
      have hne4 : r ≠ 4 := fun h ↦ by subst h; omega
      simp [σ₁, hne0, hne1, hne2, hne3, hne4]
  obtain ⟨σ₂, t₂, he₂, hInv₂, hguard₂, ht₂⟩ := houter σ₁ hInv₁
  obtain ⟨hk_le₂, _, hld₂, hbst₂, hgeB₂, hst₂, hpush₂, hpop₂, hAR₂, hHR₂, hR20₂⟩ := hInv₂
  have hk_eq₂ : σ₂.regN 2 = T.m + 1 := by
    have h : decide (σ₂.regN 2 ≤ σ₂.regN 0) = false := hguard₂
    have hnot := of_decide_eq_false h
    rw [hld₂.1] at hnot
    omega
  have hrun₂ : runMonotoneStack T (σ₂.regN 2) hk_le₂ = res := by congr 1
  rw [hrun₂] at hst₂ hpush₂ hpop₂
  -- Phase 3: `passFinalScan` via `exec_forRange`!
  obtain ⟨hne_fin, _, _, hstr_fin, _, _, hlow_fin, _, _⟩ :=
    runMonotoneStack_invariant T (T.m + 1) (le_refl _) (by omega)
  have htop_pos : 1 ≤ σ₂.regN 1 := by
    rw [hst₂.1]; exact List.length_pos_iff.mpr hne_fin
  let ScanInv : ℕ → RealRAMState → Prop := fun j σ ↦
    ActiveTerrainLoaded T σ ∧ BestSegInv T σ ∧ StackMatches T res.1 σ ∧
    σ₂.regR 0 ≤ σ.regR 0 ∧
    (∀ idx, (hidx : idx < j) → (hbd : idx + 1 < res.1.length) →
      let u := res.1[res.1.length - 1 - idx]'(by omega)
      let w := res.1[res.1.length - 2 - idx]'(by omega)
      (T.groundedKnot u) 1 < (T.groundedKnot w) 1 →
      T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w) →
      dist (mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0)
        (mkPt T.rightX (lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX)) ≤ σ.regR 0) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ r : Fin 32, 20 ≤ r.val → σ.regR r = σ₀.regR r)
  have hscan := exec_forRange (r := 5) (lo := .const 0) (hi := .sub (.reg 1) (.const 1))
    (body := seqList [
      .setN 3 (.load 0 (.reg 5)),
      .setN 4 (.load 0 (.add (.reg 5) (.const 1))),
      checkWallCandStmt]) ScanInv 125 σ₂ (by simp [evalN]) (by simp [evalN])
    ⟨⟨by simp [hld₂.1], hld₂.2.1, hld₂.2.2.1, hld₂.2.2.2.1, hld₂.2.2.2.2.1, hld₂.2.2.2.2.2⟩,
      hbst₂, ⟨by simp [hst₂.1], hst₂.2⟩, le_refl _, fun _ h ↦ by simp [evalN] at h,
      hAR₂, hHR₂, hR20₂⟩ (fun j σ _ hj_lt hj_reg hhi_eq hSI ↦ by
    obtain ⟨hld_s, hbst_s, hst_s, hge_s, hdone_s, hAR_s, hHR_s, hR20_s⟩ := hSI
    have hhi_val : evalN (.sub (.reg 1) (.const 1)) σ₂ = res.1.length - 1 := by
      simp [evalN, hst₂.1]
    have hj_bd : j + 1 < res.1.length := by rw [hhi_val] at hj_lt; omega
    let j' := res.1.length - 2 - j
    have hj'_bd : j' + 1 < res.1.length := by omega
    let u := res.1[j' + 1]'hj'_bd
    let w := res.1[j']'(by omega)
    have hu_arr : σ.arrN 0 j = u.val := by
      have h1 := hst_s.2 j (by omega)
      have heq : res.1.length - 1 - j = j' + 1 := by omega
      simpa [u, heq] using h1
    have hw_arr : σ.arrN 0 (j + 1) = w.val := by
      have h1 := hst_s.2 (j + 1) hj_bd
      have heq : res.1.length - 1 - (j + 1) = j' := by omega
      simpa [w, heq] using h1
    let σa := (σ.writeRegN 3 u.val).writeRegN 4 w.val
    have he1 : Exec (b := false) (.setN 3 (.load 0 (.reg 5))) σ (σ.writeRegN 3 u.val) 3 := by
      have hv : evalN (.load 0 (.reg 5)) σ = u.val := by simp [evalN, hj_reg, hu_arr]
      rw [← hv]; exact .setN _ _ _
    have he2 : Exec (b := false) (.setN 4 (.load 0 (.add (.reg 5) (.const 1))))
        (σ.writeRegN 3 u.val) σa 5 := by
      have hv : evalN (.load 0 (.add (.reg 5) (.const 1))) (σ.writeRegN 3 u.val) = w.val := by
        simp [evalN, hj_reg, hw_arr]
      dsimp only [σa]; rw [← hv]; exact .setN _ _ _
    have hld_a : ActiveTerrainLoaded T σa :=
      ⟨by simp [σa, hld_s.1], hld_s.2.1, hld_s.2.2.1, hld_s.2.2.2.1, hld_s.2.2.2.2.1,
        hld_s.2.2.2.2.2⟩
    have huw : u < w := hstr_fin j' hj'_bd
    have habove_uw : ∀ r : Fin (T.m + 1),
        0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) :=
      fun r ↦ hlow_fin j' hj'_bd r r.isLt
    obtain ⟨σb, tb, heb, hbst_b, hge_b, hcand_b, hNb, hARb, hANb, hHRb, hHNb, hR20b, htb⟩ :=
      exec_checkWallCandStmt hld_a (by simpa [bestSegInv_iff, σa] using hbst_s)
        (by simp [σa]) (by simp [σa]) huw habove_uw
    refine ⟨σb, 3 + (5 + tb), .seq he1 (.seq he2 heb), by omega,
      by rw [hNb]; simp [σa, hj_reg],
      by simp [evalN, hNb, σa, hst_s.1, hst₂.1],
      by simp [evalN, hNb, σa, hst_s.1, hst₂.1], ?_⟩
    refine ⟨⟨by simp [hNb, σa, hld_s.1],
        by simp only [RealRAMState.writeRegN_arrR, hARb, σa]; exact hld_s.2.1,
        by simp only [RealRAMState.writeRegN_arrR, hARb, σa]; exact hld_s.2.2.1,
        by simp only [RealRAMState.writeRegN_arrR, hARb, σa]; exact hld_s.2.2.2.1,
        by simp only [RealRAMState.writeRegN_highR, hHRb, σa]; exact hld_s.2.2.2.2.1,
        by simp only [RealRAMState.writeRegN_highN, hHNb, σa]; exact hld_s.2.2.2.2.2⟩,
      hbst_b, ⟨by simp [hNb, σa, hst_s.1],
        by simp only [RealRAMState.writeRegN_arrN, hANb, σa]; exact hst_s.2⟩,
      hge_s.trans hge_b, fun idx hidx hbd hy hb ↦ ?_,
      by simp only [RealRAMState.writeRegN_arrR, hARb, σa, hAR_s],
      by simp only [RealRAMState.writeRegN_highR, hHRb, σa, hHR_s],
      fun r hr ↦ by simp only [RealRAMState.writeRegN_regR, hR20b r hr, σa, hR20_s r hr]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hjeq
    · exact (hdone_s idx hlt hbd hy hb).trans hge_b
    · subst hjeq
      have hu' : res.1[res.1.length - 1 - idx]'(by omega) = u := by
        dsimp only [u]; congr 1; omega
      have hw' : res.1[res.1.length - 2 - idx]'(by omega) = w := rfl
      rw [hu', hw'] at hy hb ⊢
      exact hcand_b hy hb)
  obtain ⟨σ₃, t₃, he₃, hSI₃, _, ht₃⟩ := hscan
  obtain ⟨hld₃, hbst₃, _, hge₃, hdone₃, hAR₃, hHR₃, hR20₃⟩ := hSI₃
  have hlen_res : res.1.length ≤ T.m + 1 := by
    obtain ⟨_, _, _, hstr_r, hlt_r, _, _, _, _⟩ :=
      runMonotoneStack_invariant T (T.m + 1) (le_refl _) (by omega)
    have hnodup : res.1.Nodup := List.pairwise_iff_getElem.mpr (fun i j hi hj hij ↦ by
      have hlt_ij : ∀ d, (hbd : i + d < res.1.length) → d > 0 →
          res.1[i + d]'hbd < res.1[i]'hi := by
        intro d
        induction d with
        | zero => intro _ h0; omega
        | succ d' ihd =>
          intro hbd _
          cases d' with
          | zero => exact hstr_r i hbd
          | succ d'' => exact (hstr_r (i + d'' + 1) hbd).trans (ihd (by omega) (Nat.succ_pos _))
      have hlt' := hlt_ij (j - i) (by omega) (by omega)
      have hj_eq : i + (j - i) = j := by omega
      exact ne_of_gt (by simpa [hj_eq] using hlt'))
    calc res.1.length = res.1.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.univ : Finset (Fin (T.m + 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = T.m + 1 := Fintype.card_fin _
  refine ⟨σ₃, 23 + (t₂ + t₃), .seq he_init (.seq he₂ he₃), hbst₃,
    by rw [hbase_dist]; exact hgeB₂.trans hge₃,
    fun u w hm hy hb ↦ (hpush₂ u w hm hy hb).trans hge₃,
    fun u w k hm hy hb hcr hk1 ↦ (hpop₂ u w k hm hy hb hcr hk1).trans hge₃,
    fun j hj hy hb ↦ ?_,
    hld₃.1, hAR₃, hHR₃, hld₃.2.2.2.2.2, hR20₃, ?_⟩
  · let idx := res.1.length - 2 - j
    have hidx_lt : idx < evalN (.sub (.reg 1) (.const 1)) σ₂ := by
      simp [evalN, hst₂.1]; omega
    have hu' : res.1[res.1.length - 1 - idx]'(by omega) = res.1[j + 1]'hj := by
      congr 1; omega
    have hw' : res.1[res.1.length - 2 - idx]'(by omega) = res.1[j]'(by omega) := by
      congr 1; omega
    rw [← hu', ← hw'] at hy hb ⊢
    exact hdone₃ idx hidx_lt (by omega) hy hb
  · have hPhi1 : Phi σ₁ = 470 * T.m + 260 := by simp [Phi, σ₁]
    have hc_out : 1 + costB (.nle (.reg 2) (.reg 0)) = 4 := rfl
    have hc_lo : costN (.const 0) = 1 := rfl
    have hc_hi : costN (.sub (.reg 1) (.const 1)) = 3 := rfl
    have hhi_eval : evalN (.sub (.reg 1) (.const 1)) σ₂ = res.1.length - 1 := by
      simp [evalN, hst₂.1]
    have hlo_eval : evalN (.const 0) σ₂ = 0 := rfl
    rw [hPhi1, hc_out] at ht₂
    rw [hc_lo, hc_hi, hhi_eval, hlo_eval] at ht₃
    omega

/-- Execution lemma for `loadForwardProg`: copies `T` from `(arrR 0, arrR 1)` into active pass
buffers `(arrR 2, arrR 3, arrR 4)` in `≤ 40 * (T.m + 1) + 10` steps with `highR ≤ T.m + 1`. -/
private theorem exec_loadForwardProg (T : Terrain) :
    ∃ σ₁ t, Exec loadForwardProg (RealRAMState.ofTerrain T) σ₁ t ∧
      ActiveTerrainLoaded T σ₁ ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 0 i.val = T.xs i ∧ σ₁.arrR 1 i.val = T.ys i) ∧
      t ≤ 40 * (T.m + 1) + 10 := by
  let σ₀ := RealRAMState.ofTerrain T
  have h0m : σ₀.regN 0 = T.m := rfl
  have h0x : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i := fun i ↦ by
    simp only [σ₀, RealRAMState.ofTerrain_arrR, ↓reduceIte, i.isLt, ↓reduceDIte]
  have h0y : ∀ i : Fin (T.m + 1), σ₀.arrR 1 i.val = T.ys i := fun i ↦ by
    simp only [σ₀, RealRAMState.ofTerrain_arrR, show (1 : Fin 16) ≠ 0 by decide, ↓reduceIte, i.isLt,
      ↓reduceDIte]
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    σ.regN 0 = T.m ∧
    (∀ i : Fin (T.m + 1), σ.arrR 0 i.val = T.xs i ∧ σ.arrR 1 i.val = T.ys i) ∧
    (∀ i : Fin (T.m + 1), i.val < j →
      σ.arrR 2 i.val = T.xs i ∧ σ.arrR 3 i.val = (T.groundedKnot i) 1 ∧ σ.arrR 4 i.val = T.ys i) ∧
    (∀ id : Fin 16, σ.highR id ≤ T.m + 1) ∧
    (∀ id : Fin 16, σ.highN id ≤ T.m + 1)
  have hfor := exec_forRange (r := 5) (lo := .const 0) (hi := .add (.reg 0) (.const 1))
    (body := seqList [
      .storeR 2 (.reg 5) (.load 0 (.reg 5)),
      .ite (.neq (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.load 1 (.reg 5))),
      .storeR 4 (.reg 5) (.load 1 (.reg 5))]) Inv 20 σ₀
    (by simp [evalN, h0m]) (by simp [evalN, h0m])
    ⟨by simp [h0m], fun i ↦ ⟨h0x i, h0y i⟩, fun _ h ↦ by simp [evalN] at h,
      fun id ↦ by simp [σ₀]; split_ifs <;> omega,
      fun id ↦ by simp [σ₀]⟩
    (fun j σ _ hj_lt hj_reg _ hI ↦ by
      obtain ⟨hm, h01, hprev, hHR, hHN⟩ := hI
      have hj_bd : j < T.m + 1 := by simpa [evalN, h0m] using hj_lt
      let jf : Fin (T.m + 1) := ⟨j, hj_bd⟩
      have hxj : σ.arrR 0 j = T.xs jf := (h01 jf).1
      have hyj : σ.arrR 1 j = T.ys jf := (h01 jf).2
      let σa := σ.writeArrR 2 j (T.xs jf)
      have he1 : Exec (b := false) (.storeR 2 (.reg 5) (.load 0 (.reg 5))) σ σa 4 := by
        have hv1 : evalN (.reg 5) σ = j := hj_reg
        have hv2 : evalR (.load 0 (.reg 5)) σ = T.xs jf := by simp [evalR, evalN, hj_reg, hxj]
        dsimp only [σa]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      let σb := σa.writeArrR 3 j ((T.groundedKnot jf) 1)
      have he2 : ∃ t2, Exec (b := false) (.ite (.neq (.reg 5) (.const 0))
          (.storeR 3 (.reg 5) (.const 0)) (.storeR 3 (.reg 5) (.load 1 (.reg 5)))) σa σb t2 ∧
          t2 ≤ 8 := by
        by_cases hj0 : j = 0
        · have hc : evalB (.neq (.reg 5) (.const 0)) σa = true := by
            simp [evalN, σa, hj_reg, hj0]
          have hgy0 : (T.groundedKnot jf) 1 = 0 := by
            simp [jf, hj0]
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.const 0)) σa σb 3 := by
            have hv1 : evalN (.reg 5) σa = j := hj_reg
            have hv2 : evalR (.const 0) σa = (T.groundedKnot jf) 1 := hgy0.symm
            dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨1 + costB (.neq (.reg 5) (.const 0)) + 3, .iteTrue hc hst, by decide⟩
        · have hc : evalB (.neq (.reg 5) (.const 0)) σa = false := by
            simp [evalN, σa, hj_reg, hj0]
          have hgy : (T.groundedKnot jf) 1 = T.ys jf := by
            simp [jf, hj0]
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.load 1 (.reg 5))) σa σb 4 := by
            have hv1 : evalN (.reg 5) σa = j := hj_reg
            have hv2 : evalR (.load 1 (.reg 5)) σa = (T.groundedKnot jf) 1 := by
              simp [evalR, evalN, σa, hj_reg, hyj, hgy]
            dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨1 + costB (.neq (.reg 5) (.const 0)) + 4, .iteFalse hc hst, by decide⟩
      obtain ⟨t2, he2', ht2⟩ := he2
      let σc := σb.writeArrR 4 j (T.ys jf)
      have he3 : Exec (b := false) (.storeR 4 (.reg 5) (.load 1 (.reg 5))) σb σc 4 := by
        have hv1 : evalN (.reg 5) σb = j := hj_reg
        have hv2 : evalR (.load 1 (.reg 5)) σb = T.ys jf := by
          simp [evalR, evalN, σb, σa, hj_reg, hyj]
        dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      refine ⟨σc, 4 + (t2 + 4), .seq he1 (.seq he2' he3), by omega, hj_reg,
        by simp [evalN, σc, σb, σa, hm, h0m], by simp [evalN, σc, σb, σa, hm, h0m], ?_⟩
      refine ⟨by simp [σc, σb, σa, hm],
        fun i ↦ ⟨by simp [σc, σb, σa, (h01 i).1], by simp [σc, σb, σa, (h01 i).2]⟩,
        fun i hi ↦ ?_, fun id ↦ ?_, hHN⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i.val ≠ j := hlt.ne
          obtain ⟨hx, hgy, hy⟩ := hprev i hlt
          exact ⟨by simp [σc, σb, σa, hne, hx], by simp [σc, σb, σa, hne, hgy],
            by simp [σc, σb, σa, hne, hy]⟩
        · have hi_eq : i = jf := Fin.ext heq
          subst hi_eq
          exact ⟨by simp [σc, σb, σa, jf], by simp [σc, σb, jf], by simp [σc, jf]⟩
      · simp only [RealRAMState.writeRegN_highR]
        by_cases h4 : id = 4
        · subst h4; simp [σc, σb, σa, hHR 4]; omega
        · simp only [σc, RealRAMState.writeArrR_highR_ne _ h4]
          by_cases h3 : id = 3
          · subst h3; simp [σb, σa, hHR 3]; omega
          · simp only [σb, RealRAMState.writeArrR_highR_ne _ h3]
            by_cases h2 : id = 2
            · subst h2; simp [σa, hHR 2]; omega
            · simp only [σa, RealRAMState.writeArrR_highR_ne _ h2]; exact hHR id)
  obtain ⟨σ₁, t, he, hI, _, ht⟩ := hfor
  obtain ⟨hm, h01, hall, hHR, hHN⟩ := hI
  have hi_lt : ∀ i : Fin (T.m + 1), i.val < evalN (.add (.reg 0) (.const 1)) σ₀ := fun i ↦ by
    simp only [evalN, h0m]; exact i.isLt
  refine ⟨σ₁, t, he,
    ⟨hm, fun i ↦ (hall i (hi_lt i)).1, fun i ↦ (hall i (hi_lt i)).2.1,
      fun i ↦ (hall i (hi_lt i)).2.2, hHR, hHN⟩,
    h01, ?_⟩
  have hc1 : costN (.const 0) = 1 := rfl
  have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
  have hev1 : evalN (.const 0) σ₀ = 0 := rfl
  have hev2 : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, h0m]
  rw [hc1, hc2, hev1, hev2] at ht
  omega

/-- Execution lemma for `loadReflectProg`: copies `T.reflect` from `(arrR 0, arrR 1)` into active
pass buffers `(arrR 2, arrR 3, arrR 4)` in `≤ 45 * (T.m + 1) + 10` steps, preserving `regR` and
`arrR 0..1`. -/
private theorem exec_loadReflectProg (T : Terrain) (σ₀ : RealRAMState)
    (hm0 : σ₀.regN 0 = T.m)
    (h01 : ∀ i : Fin (T.m + 1), σ₀.arrR 0 i.val = T.xs i ∧ σ₀.arrR 1 i.val = T.ys i)
    (hHR0 : ∀ id : Fin 16, σ₀.highR id ≤ T.m + 1)
    (hHN0 : ∀ id : Fin 16, σ₀.highN id ≤ T.m + 1) :
    ∃ σ₁ t, Exec loadReflectProg σ₀ σ₁ t ∧
      ActiveTerrainLoaded T.reflect σ₁ ∧
      σ₁.regR = σ₀.regR ∧
      (∀ i : Fin (T.m + 1), σ₁.arrR 0 i.val = T.xs i ∧ σ₁.arrR 1 i.val = T.ys i) ∧
      t ≤ 45 * (T.m + 1) + 10 := by
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    σ.regN 0 = T.m ∧ σ.regR = σ₀.regR ∧
    (∀ i : Fin (T.m + 1), σ.arrR 0 i.val = T.xs i ∧ σ.arrR 1 i.val = T.ys i) ∧
    (∀ i : Fin (T.m + 1), i.val < j →
      σ.arrR 2 i.val = T.reflect.xs i ∧
      σ.arrR 3 i.val = (T.reflect.groundedKnot i) 1 ∧
      σ.arrR 4 i.val = T.reflect.ys i) ∧
    (∀ id : Fin 16, σ.highR id ≤ T.m + 1) ∧
    (∀ id : Fin 16, σ.highN id ≤ T.m + 1)
  have hfor := exec_forRange (r := 5) (lo := .const 0) (hi := .add (.reg 0) (.const 1))
    (body := seqList [
      .setN 6 (.sub (.reg 0) (.reg 5)),
      .storeR 2 (.reg 5) (.neg (.load 0 (.reg 6))),
      .ite (.neq (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.const 0))
        (.storeR 3 (.reg 5) (.load 1 (.reg 6))),
      .storeR 4 (.reg 5) (.load 1 (.reg 6))]) Inv 25 σ₀
    (by simp [evalN, hm0]) (by simp [evalN, hm0])
    ⟨by simp [hm0], rfl, h01, fun _ h ↦ by simp [evalN] at h, hHR0, hHN0⟩
    (fun j σ _ hj_lt hj_reg _ hI ↦ by
      obtain ⟨hm, hRR, h01s, hprev, hHR, hHN⟩ := hI
      have hj_bd : j < T.m + 1 := by simpa [evalN, hm0] using hj_lt
      let jf : Fin (T.m + 1) := ⟨j, hj_bd⟩
      have hrev_val : T.m - j = jf.rev.val := by simp [jf, Fin.val_rev]
      let σa := σ.writeRegN 6 jf.rev.val
      have he0 : Exec (b := false) (.setN 6 (.sub (.reg 0) (.reg 5))) σ σa 4 := by
        have hv : evalN (.sub (.reg 0) (.reg 5)) σ = jf.rev.val := by
          simp [evalN, hm, hj_reg, hrev_val]
        dsimp only [σa]; rw [← hv]; exact .setN _ _ _
      have hxj : σa.arrR 0 (σa.regN 6) = T.xs jf.rev := by
        simp only [σa, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self]
        exact (h01s jf.rev).1
      have hyj : σa.arrR 1 (σa.regN 6) = T.ys jf.rev := by
        simp only [σa, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_regN_self]
        exact (h01s jf.rev).2
      let σb := σa.writeArrR 2 j (T.reflect.xs jf)
      have he1 : Exec (b := false) (.storeR 2 (.reg 5) (.neg (.load 0 (.reg 6)))) σa σb 5 := by
        have hv1 : evalN (.reg 5) σa = j := by simp [evalN, σa, hj_reg]
        have hv2 : evalR (.neg (.load 0 (.reg 6))) σa = T.reflect.xs jf := by
          simp [evalR, evalN, hxj]
        dsimp only [σb]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      let σc := σb.writeArrR 3 j ((T.reflect.groundedKnot jf) 1)
      have he2 : ∃ t2, Exec (b := false) (.ite (.neq (.reg 5) (.const 0))
          (.storeR 3 (.reg 5) (.const 0)) (.storeR 3 (.reg 5) (.load 1 (.reg 6)))) σb σc t2 ∧
          t2 ≤ 8 := by
        by_cases hj0 : j = 0
        · have hc : evalB (.neq (.reg 5) (.const 0)) σb = true := by
            simp [evalN, σb, σa, hj_reg, hj0]
          have hgy0 : (T.reflect.groundedKnot jf) 1 = 0 := by
            rw [Terrain.groundedKnot_of_val_zero T.reflect (i := jf) hj0]; simp
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.const 0)) σb σc 3 := by
            have hv1 : evalN (.reg 5) σb = j := by simp [evalN, σb, σa, hj_reg]
            have hv2 : evalR (.const 0) σb = (T.reflect.groundedKnot jf) 1 := hgy0.symm
            dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨1 + costB (.neq (.reg 5) (.const 0)) + 3, .iteTrue hc hst, by decide⟩
        · have hc : evalB (.neq (.reg 5) (.const 0)) σb = false := by
            simp [evalN, σb, σa, hj_reg, hj0]
          have hgy : (T.reflect.groundedKnot jf) 1 = T.reflect.ys jf := by
            rw [Terrain.groundedKnot_of_val_ne_zero T.reflect (i := jf) hj0]; rfl
          have hst : Exec (b := false) (.storeR 3 (.reg 5) (.load 1 (.reg 6))) σb σc 4 := by
            have hv1 : evalN (.reg 5) σb = j := by simp [evalN, σb, σa, hj_reg]
            have hv2 : evalR (.load 1 (.reg 6)) σb = (T.reflect.groundedKnot jf) 1 := by
              rw [hgy]; simp [evalR, evalN, σb, hyj]
            dsimp only [σc]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
          exact ⟨1 + costB (.neq (.reg 5) (.const 0)) + 4, .iteFalse hc hst, by decide⟩
      obtain ⟨t2, he2', ht2⟩ := he2
      let σd := σc.writeArrR 4 j (T.reflect.ys jf)
      have he3 : Exec (b := false) (.storeR 4 (.reg 5) (.load 1 (.reg 6))) σc σd 4 := by
        have hv1 : evalN (.reg 5) σc = j := by simp [evalN, σc, σb, σa, hj_reg]
        have hv2 : evalR (.load 1 (.reg 6)) σc = T.reflect.ys jf := by
          simp [evalR, evalN, σc, σb, hyj]
        dsimp only [σd]; rw [← hv1, ← hv2]; exact .storeR _ _ _ _
      refine ⟨σd, 4 + (5 + (t2 + 4)), .seq he0 (.seq he1 (.seq he2' he3)), by omega,
        by simp [σd, σc, σb, σa, hj_reg],
        by simp [evalN, σd, σc, σb, σa, hm, hm0],
        by simp [evalN, σd, σc, σb, σa, hm, hm0], ?_⟩
      refine ⟨by simp [σd, σc, σb, σa, hm], hRR,
        fun i ↦ ⟨by simp [σd, σc, σb, σa, (h01s i).1], by simp [σd, σc, σb, σa, (h01s i).2]⟩,
        fun i hi ↦ ?_, fun id ↦ ?_, hHN⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i.val ≠ j := hlt.ne
          obtain ⟨hx, hgy, hy⟩ := hprev i hlt
          exact ⟨by simp [σd, σc, σb, σa, hne, hx], by simp [σd, σc, σb, σa, hne, hgy],
            by simp [σd, σc, σb, σa, hne, hy]⟩
        · have hi_eq : i = jf := Fin.ext heq
          subst hi_eq
          exact ⟨by simp [σd, σc, σb, jf], by simp [σd, σc, jf], by simp [σd, jf]⟩
      · simp only [σd, σc, σb, σa, RealRAMState.writeRegN_highR]
        by_cases h4 : id = 4
        · subst h4; simp [hHR 4]; omega
        · rw [RealRAMState.writeArrR_highR_ne _ h4]
          by_cases h3 : id = 3
          · subst h3; simp [hHR 3]; omega
          · rw [RealRAMState.writeArrR_highR_ne _ h3]
            by_cases h2 : id = 2
            · subst h2; simp [hHR 2]; omega
            · rw [RealRAMState.writeArrR_highR_ne _ h2]; exact hHR id)
  obtain ⟨σ₁, t, he, hI, _, ht⟩ := hfor
  obtain ⟨hm, hRR, h01', hall, hHR, hHN⟩ := hI
  have hi_lt : ∀ i : Fin (T.reflect.m + 1), i.val < evalN (.add (.reg 0) (.const 1)) σ₀ :=
    fun i ↦ by
    simp only [evalN, hm0]; exact i.isLt
  refine ⟨σ₁, t, he,
    ⟨hm, fun i ↦ (hall i (hi_lt i)).1, fun i ↦ (hall i (hi_lt i)).2.1,
      fun i ↦ (hall i (hi_lt i)).2.2, hHR, hHN⟩,
    hRR, h01', ?_⟩
  have hc1 : costN (.const 0) = 1 := rfl
  have hc2 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
  have hev1 : evalN (.const 0) σ₀ = 0 := rfl
  have hev2 : evalN (.add (.reg 0) (.const 1)) σ₀ = T.m + 1 := by simp [evalN, hm0]
  rw [hc1, hc2, hev1, hev2] at ht
  omega

/-- Full correctness, exact `O(n)` step bound, and exact `O(n)` space bound of `diameterProg` on
every 1.5D terrain `T`. -/
theorem exec_diameterProg (T : Terrain) :
    ∃ σ' steps, Exec diameterProg (RealRAMState.ofTerrain T) σ' steps ∧
      let p := mkPt (σ'.regR 1) (σ'.regR 2)
      let q := mkPt (σ'.regR 3) (σ'.regR 4)
      IsDiameterSegment T p q ∧ p ∈ T.base ∧ σ'.regR 0 = terrainDiameter T ∧
      σ'.regN 0 = T.m ∧
      (∀ i : Fin (T.m + 1), σ'.arrR 0 i.val = T.xs i ∧ σ'.arrR 1 i.val = T.ys i) ∧
      steps ≤ 1600 * T.vertexCount ∧
      σ'.liveSpace ≤ 54 * T.vertexCount := by
  -- Pass 1: forward monotone stack on `T`.
  obtain ⟨σ₁, t₁, he₁, hld₁, h01₁, ht₁⟩ := exec_loadForwardProg T
  obtain ⟨σ₂, t₂, he₂, hbst₂, hbase₂, hpush₂, hpop₂, hwall₂, hm₂, hAR₂, hHR₂, hHN₂, _, ht₂⟩ :=
    exec_monotoneStackPassProg T σ₁ hld₁
  -- Save Pass 1 result into `regR 25..29`.
  let σ₃ := ((((σ₂.writeRegR 25 (σ₂.regR 0)).writeRegR 26 (σ₂.regR 1)).writeRegR
    27 (σ₂.regR 2)).writeRegR 28 (σ₂.regR 3)).writeRegR 29 (σ₂.regR 4)
  have he₃ : Exec saveBestStmt σ₂ σ₃ 10 := by
    unfold saveBestStmt; simp only [seqList_cons_cons, seqList_singleton]
    let sa := σ₂.writeRegR 25 (σ₂.regR 0)
    let sb := sa.writeRegR 26 (σ₂.regR 1)
    let sc := sb.writeRegR 27 (σ₂.regR 2)
    let sd := sc.writeRegR 28 (σ₂.regR 3)
    have e0 : Exec (b := false) (.setR 25 (.reg 0)) σ₂ sa 2 := .setR _ _ _
    have e1 : Exec (b := false) (.setR 26 (.reg 1)) sa sb 2 := by
      have hv : evalR (.reg 1) sa = σ₂.regR 1 := by simp [evalR, sa]
      dsimp only [sb]; rw [← hv]; exact .setR _ _ _
    have e2 : Exec (b := false) (.setR 27 (.reg 2)) sb sc 2 := by
      have hv : evalR (.reg 2) sb = σ₂.regR 2 := by simp [evalR, sb, sa]
      dsimp only [sc]; rw [← hv]; exact .setR _ _ _
    have e3 : Exec (b := false) (.setR 28 (.reg 3)) sc sd 2 := by
      have hv : evalR (.reg 3) sc = σ₂.regR 3 := by simp [evalR, sc, sb, sa]
      dsimp only [sd]; rw [← hv]; exact .setR _ _ _
    have e4 : Exec (b := false) (.setR 29 (.reg 4)) sd σ₃ 2 := by
      have hv : evalR (.reg 4) sd = σ₂.regR 4 := by simp [evalR, sd, sc, sb, sa]
      dsimp only [σ₃]; rw [← hv]; exact .setR _ _ _
    exact .seq e0 (.seq e1 (.seq e2 (.seq e3 e4)))
  -- Pass 2: reflected monotone stack on `T.reflect`.
  have h01₃ : ∀ i : Fin (T.m + 1), σ₃.arrR 0 i.val = T.xs i ∧ σ₃.arrR 1 i.val = T.ys i := by
    intro i; simp only [σ₃, RealRAMState.writeRegR_arrR, hAR₂]; exact h01₁ i
  obtain ⟨σ₄, t₄, he₄, hld₄, hRR₄, h01₄, ht₄⟩ :=
    exec_loadReflectProg T σ₃ hm₂ h01₃
      (by simp only [σ₃, RealRAMState.writeRegR_highR, hHR₂]; exact hld₁.2.2.2.2.1) hHN₂
  obtain ⟨σ₅, t₅, he₅, hbst₅, _, hpush₅, hpop₅, hwall₅, hm₅, hAR₅, hHR₅, hHN₅, hR20₅, ht₅⟩ :=
    exec_monotoneStackPassProg T.reflect σ₄ hld₄
  -- Un-reflect Pass 2 result and pick `max` with Pass 1.
  let σ₆ := (σ₅.writeRegR 1 (-σ₅.regR 1)).writeRegR 3 (-σ₅.regR 3)
  have he₆a : Exec (b := false) (.setR 1 (.neg (.reg 1))) σ₅ (σ₅.writeRegR 1 (-σ₅.regR 1)) 3 :=
    .setR _ _ _
  have he₆b : Exec (b := false) (.setR 3 (.neg (.reg 3))) (σ₅.writeRegR 1 (-σ₅.regR 1)) σ₆ 3 := by
    have hv : evalR (.neg (.reg 3)) (σ₅.writeRegR 1 (-σ₅.regR 1)) = -σ₅.regR 3 := by simp [evalR]
    dsimp only [σ₆]; rw [← hv]; exact .setR _ _ _
  have hbst₆ : BestSegInv T σ₆ := by
    obtain ⟨hp_b5, hvis5, hd5⟩ := hbst₅
    have hp6 : mkPt (σ₆.regR 1) (σ₆.regR 2) = reflectX (mkPt (σ₅.regR 1) (σ₅.regR 2)) :=
      point_ext (by simp [σ₆]) (by simp [σ₆])
    have hq6 : mkPt (σ₆.regR 3) (σ₆.regR 4) = reflectX (mkPt (σ₅.regR 3) (σ₅.regR 4)) :=
      point_ext (by simp [σ₆]) (by simp [σ₆])
    refine ⟨?_, ?_, ?_⟩
    · rw [hp6]
      refine ⟨?_, ?_, by simp [hp_b5.2.2]⟩
      · have h1 := hp_b5.2.1
        simp only [Terrain.reflect_rightX, mkPt_zero] at h1
        simp only [reflectX_zero, mkPt_zero]; linarith
      · have h1 := hp_b5.1
        simp only [Terrain.reflect_leftX, mkPt_zero] at h1
        simp only [reflectX_zero, mkPt_zero]; linarith
    · rw [hp6, hq6, ← T.reflect_visible]
      simpa using hvis5
    · rw [hp6, hq6, dist_eq_sqrt]
      have hEq : dist (mkPt (σ₅.regR 1) (σ₅.regR 2)) (mkPt (σ₅.regR 3) (σ₅.regR 4)) =
          Real.sqrt ((reflectX (mkPt (σ₅.regR 1) (σ₅.regR 2)) 0 -
            reflectX (mkPt (σ₅.regR 3) (σ₅.regR 4)) 0) ^ 2 +
            (reflectX (mkPt (σ₅.regR 1) (σ₅.regR 2)) 1 -
            reflectX (mkPt (σ₅.regR 3) (σ₅.regR 4)) 1) ^ 2) := by
        rw [dist_eq_sqrt]; congr 1; simp only [reflectX_zero, reflectX_one, mkPt_zero,
          mkPt_one]; ring
      rw [← hEq, hd5]; simp [σ₆]
  have hR25 : σ₆.regR 25 = σ₂.regR 0 := by
    simp only [σ₆, RealRAMState.writeRegR_regR_ne _ (by decide : (25 : Fin 32) ≠ 3),
      RealRAMState.writeRegR_regR_ne _ (by decide : (25 : Fin 32) ≠ 1)]
    rw [hR20₅ 25 (by decide), hRR₄]; simp [σ₃]
  have hR26 : σ₆.regR 26 = σ₂.regR 1 := by
    simp only [σ₆, RealRAMState.writeRegR_regR_ne _ (by decide : (26 : Fin 32) ≠ 3),
      RealRAMState.writeRegR_regR_ne _ (by decide : (26 : Fin 32) ≠ 1)]
    rw [hR20₅ 26 (by decide), hRR₄]; simp [σ₃]
  have hR27 : σ₆.regR 27 = σ₂.regR 2 := by
    simp only [σ₆, RealRAMState.writeRegR_regR_ne _ (by decide : (27 : Fin 32) ≠ 3),
      RealRAMState.writeRegR_regR_ne _ (by decide : (27 : Fin 32) ≠ 1)]
    rw [hR20₅ 27 (by decide), hRR₄]; simp [σ₃]
  have hR28 : σ₆.regR 28 = σ₂.regR 3 := by
    simp only [σ₆, RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 3),
      RealRAMState.writeRegR_regR_ne _ (by decide : (28 : Fin 32) ≠ 1)]
    rw [hR20₅ 28 (by decide), hRR₄]; simp [σ₃]
  have hR29 : σ₆.regR 29 = σ₂.regR 4 := by
    simp only [σ₆, RealRAMState.writeRegR_regR_ne _ (by decide : (29 : Fin 32) ≠ 3),
      RealRAMState.writeRegR_regR_ne _ (by decide : (29 : Fin 32) ≠ 1)]
    rw [hR20₅ 29 (by decide), hRR₄]; simp [σ₃]
  have hmerge : ∃ σ₇ t₇, Exec mergePass2Stmt σ₅ σ₇ t₇ ∧
      BestSegInv T σ₇ ∧
      max (σ₂.regR 0) (σ₅.regR 0) ≤ σ₇.regR 0 ∧
      σ₇.regN 0 = T.m ∧ σ₇.arrR = σ₅.arrR ∧ σ₇.highR = σ₅.highR ∧ σ₇.highN = σ₅.highN ∧
      t₇ ≤ 25 := by
    by_cases hlt : σ₅.regR 0 < σ₂.regR 0
    · have h0 : σ₆.regR 0 = σ₅.regR 0 := by simp [σ₆]
      have hc : evalB (.rlt (.reg 0) (.reg 25)) σ₆ = true := by
        simp [evalR, h0, hR25, hlt]
      let σ₇ := ((((σ₆.writeRegR 0 (σ₂.regR 0)).writeRegR 1 (σ₂.regR 1)).writeRegR
        2 (σ₂.regR 2)).writeRegR 3 (σ₂.regR 3)).writeRegR 4 (σ₂.regR 4)
      have hcp : Exec (b := false) (seqList [
          .setR 0 (.reg 25), .setR 1 (.reg 26), .setR 2 (.reg 27), .setR 3 (.reg 28),
          .setR 4 (.reg 29)]) σ₆ σ₇ 10 := by
        simp only [seqList_cons_cons, seqList_singleton]
        let ca := σ₆.writeRegR 0 (σ₂.regR 0)
        let cb := ca.writeRegR 1 (σ₂.regR 1)
        let cc := cb.writeRegR 2 (σ₂.regR 2)
        let cd := cc.writeRegR 3 (σ₂.regR 3)
        have c0 : Exec (b := false) (.setR 0 (.reg 25)) σ₆ ca 2 := by
          dsimp only [ca]; rw [← hR25]; exact .setR _ _ _
        have c1 : Exec (b := false) (.setR 1 (.reg 26)) ca cb 2 := by
          have hv : evalR (.reg 26) ca = σ₂.regR 1 := by simp [evalR, ca, hR26]
          dsimp only [cb]; rw [← hv]; exact .setR _ _ _
        have c2 : Exec (b := false) (.setR 2 (.reg 27)) cb cc 2 := by
          have hv : evalR (.reg 27) cb = σ₂.regR 2 := by simp [evalR, cb, ca, hR27]
          dsimp only [cc]; rw [← hv]; exact .setR _ _ _
        have c3 : Exec (b := false) (.setR 3 (.reg 28)) cc cd 2 := by
          have hv : evalR (.reg 28) cc = σ₂.regR 3 := by simp [evalR, cc, cb, ca, hR28]
          dsimp only [cd]; rw [← hv]; exact .setR _ _ _
        have c4 : Exec (b := false) (.setR 4 (.reg 29)) cd σ₇ 2 := by
          have hv : evalR (.reg 29) cd = σ₂.regR 4 := by simp [evalR, cd, cc, cb, ca, hR29]
          dsimp only [σ₇]; rw [← hv]; exact .setR _ _ _
        exact .seq c0 (.seq c1 (.seq c2 (.seq c3 c4)))
      refine ⟨σ₇, 3 + (3 + (1 + costB (.rlt (.reg 0) (.reg 25)) + 10)),
        .seq he₆a (.seq he₆b (.iteTrue hc hcp)), ?_, ?_, hm₅, rfl, rfl, rfl, by decide⟩
      · simpa [bestSegInv_iff, σ₇] using hbst₂
      · simp [σ₇, max_eq_left hlt.le]
    · push Not at hlt
      have h0 : σ₆.regR 0 = σ₅.regR 0 := by simp [σ₆]
      have hc : evalB (.rlt (.reg 0) (.reg 25)) σ₆ = false := by
        simp [evalR, h0, hR25, not_lt.mpr hlt]
      refine ⟨σ₆, 3 + (3 + (1 + costB (.rlt (.reg 0) (.reg 25)) + 0)),
        .seq he₆a (.seq he₆b (.iteFalse hc (.skip σ₆))), hbst₆,
        by simp [σ₆, max_eq_right hlt], hm₅, rfl, rfl, rfl, by decide⟩
  obtain ⟨σ₇, t₇, he₇, hbst₇, hmax₇, hm₇, hAR₇, hHR₇, hHN₇, ht₇⟩ := hmerge
  -- Optimality: `terrainDiameter T ≤ max (σ₂.regR 0) (σ₅.regR 0) ≤ σ₇.regR 0`!
  have hdiam_le : terrainDiameter T ≤ max (σ₂.regR 0) (σ₅.regR 0) := by
    obtain ⟨p, q, hdiam, htouch⟩ := exists_diameter_touching_base T
    have hpass_cov : ∀ (T' : Terrain) (a b : Point) (B : ℝ),
        IsDiameterSegment T' a b → a 0 < b 0 → a ∈ T'.base → 0 < b 1 →
        (∀ (u w : Fin (T'.m + 1)), (u, w) ∈ (runMonotoneStack T' (T'.m + 1) (le_refl _)).2.2 →
          (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
          T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
          dist (mkPt (rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)) 0) (T'.groundedKnot w) ≤
            B) →
        (∀ (u w k : Fin (T'.m + 1)), (u, w, k) ∈ (runMonotoneStack T' (T'.m + 1) (le_refl _)).2.1 →
          (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
          T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
          cross2 (T'.groundedKnot u) (T'.groundedKnot w) (T'.groundedKnot k) < 0 →
          ∀ hk : 1 ≤ k.val,
          dist (mkPt (rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)) 0)
            (rayEdgeHit (T'.groundedKnot u) (T'.groundedKnot w)
              (T'.upperVertex ⟨k.val - 1, by omega⟩) (T'.upperVertex k)) ≤ B) →
        (∀ j, (hj : j + 1 < (runMonotoneStack T' (T'.m + 1) (le_refl _)).1.length) →
          let u := (runMonotoneStack T' (T'.m + 1) (le_refl _)).1[j + 1]'hj
          let w := (runMonotoneStack T' (T'.m + 1) (le_refl _)).1[j]'(by omega)
          (T'.groundedKnot u) 1 < (T'.groundedKnot w) 1 →
          T'.leftX ≤ rayBaseX (T'.groundedKnot u) (T'.groundedKnot w) →
          dist (mkPt (rayBaseX (T'.groundedKnot u) (T'.groundedKnot w)) 0)
            (mkPt T'.rightX (lineY (T'.groundedKnot u) (T'.groundedKnot w) T'.rightX)) ≤ B) →
        terrainDiameter T' ≤ B := by
      intro T' a b B hD hab ha_b hb_pos hp_c hpop_c hw_c
      obtain ⟨i₁, i₂, _, hy, hbase_ge, ha_eq, hcases⟩ :=
        diameter_captured_by_monotoneStack hD hab ha_b hb_pos
      rw [← hD.2, ha_eq]
      rcases hcases with ⟨hm, rfl⟩ | ⟨k, hk1, hm, hneg, rfl⟩ | ⟨⟨j, hj, rfl, rfl⟩, rfl⟩
      · exact hp_c i₁ i₂ hm hy hbase_ge
      · exact hpop_c i₁ i₂ k hm hy hbase_ge hneg hk1
      · exact hw_c j hj hy hbase_ge
    -- Orient `a 0 < b 0`.
    have hstep : ∀ a b : Point, IsDiameterSegment T a b → a 0 < b 0 →
        (a ∈ T.base ∨ b ∈ T.base) → terrainDiameter T ≤ max (σ₂.regR 0) (σ₅.regR 0) := by
      intro a b hD hab htb
      have ha_r := hD.1 (left_mem_segment ℝ a b)
      have hb_r := hD.1 (right_mem_segment ℝ a b)
      rcases htb with ha_b | hb_b
      · rcases eq_or_lt_of_le hb_r.2.2.1 with hb0 | hb_pos
        · have hd_le : dist a b ≤ dist T.leftBase T.rightBase := by
            rw [dist_of_y_zero ha_b.2.2 hb0.symm hab.le,
              dist_of_y_zero rfl rfl T.leftX_lt_rightX.le]
            simp only [Terrain.leftBase_zero, Terrain.rightBase_zero]
            linarith [ha_b.1, hb_r.2.1]
          rw [← hD.2]
          exact (hd_le.trans hbase₂).trans (le_max_left _ _)
        · exact (hpass_cov T a b (σ₂.regR 0) hD hab ha_b hb_pos hpush₂ hpop₂ hwall₂).trans
            (le_max_left _ _)
      · rcases eq_or_lt_of_le ha_r.2.2.1 with ha0 | ha_pos
        · have hd_le : dist a b ≤ dist T.leftBase T.rightBase := by
            rw [dist_of_y_zero ha0.symm hb_b.2.2 hab.le,
              dist_of_y_zero rfl rfl T.leftX_lt_rightX.le]
            simp only [Terrain.leftBase_zero, Terrain.rightBase_zero]
            linarith [ha_r.1, hb_b.2.1]
          rw [← hD.2]
          exact (hd_le.trans hbase₂).trans (le_max_left _ _)
        · have hDr := T.reflect_isDiameterSegment hD
          have hrb : reflectX b ∈ T.reflect.base :=
            ⟨by simp [Terrain.reflect_leftX]; linarith [hb_b.2.1],
              by simp [Terrain.reflect_rightX]; linarith [hb_b.1],
              by simp [hb_b.2.2]⟩
          have hle_r := hpass_cov T.reflect (reflectX b) (reflectX a) (σ₅.regR 0) hDr
            (by simp; linarith) hrb (by simpa using ha_pos)
            hpush₅ hpop₅ hwall₅
          rw [T.reflect_terrainDiameter] at hle_r
          exact hle_r.trans (le_max_right _ _)
    rcases lt_or_gt_of_ne (diameter_nonvertical hdiam) with hpq | hqp
    · exact hstep p q hdiam hpq htouch
    · exact hstep q p ⟨hdiam.1.symm, by rw [dist_comm, hdiam.2]⟩ hqp htouch.symm
  have hdiam_eq : σ₇.regR 0 = terrainDiameter T := by
    refine le_antisymm ?_ (hdiam_le.trans hmax₇)
    rw [← hbst₇.2.2]
    exact dist_le_terrainDiameter hbst₇.2.1
  have hvc := T.vertexCount_bounds
  have hvc3 := T.three_le_vertexCount
  have hspace : σ₇.liveSpace ≤ 54 * T.vertexCount := by
    have h1 := RealRAMState.liveSpace_le_of_uniform_high σ₇
      (MR := T.m + 1) (MN := T.m + 1)
      (by rw [hHR₇, hHR₅]; exact hld₄.2.2.2.2.1)
      (by rw [hHN₇]; exact hHN₅)
    omega
  refine ⟨σ₇, t₁ + (t₂ + (10 + (t₄ + (t₅ + t₇)))),
    .seq he₁ (.seq he₂ (.seq he₃ (.seq he₄ (.seq he₅ he₇)))),
    ⟨hbst₇.2.1, hbst₇.2.2.trans hdiam_eq⟩, hbst₇.1, hdiam_eq, hm₇,
    fun i ↦ by rw [hAR₇, hAR₅]; exact h01₄ i, ?_, hspace⟩
  have hm_eq : T.reflect.m = T.m := rfl
  rw [hm_eq] at ht₅
  omega

/-- **Theorem 2 (`thm:diameteroft`, `main.tex:438-446`)**: every 1.5D terrain `T` has a diameter
segment with a vertex on the base `ℬ`, and a pure algebraic Real-RAM program (`diameterProg : Stmt
false`) computes such a diameter segment in `O(n)` time and `O(n)` space. -/
theorem theorem_diameter_linear_time :
    ∃ (prog : Stmt false) (C₁ C₂ : ℕ), ∀ T : Terrain,
      ∃ σ' steps, Exec prog (RealRAMState.ofTerrain T) σ' steps ∧
        let p := mkPt (σ'.regR 1) (σ'.regR 2)
        let q := mkPt (σ'.regR 3) (σ'.regR 4)
        IsDiameterSegment T p q ∧ (p ∈ T.base ∨ q ∈ T.base) ∧
        steps ≤ C₁ * T.vertexCount ∧
        σ'.liveSpace ≤ C₂ * T.vertexCount := by
  refine ⟨diameterProg, 1600, 54, fun T ↦ ?_⟩
  obtain ⟨σ', steps, he, hdiam, hp_b, _, _, _, hsteps, hspace⟩ := exec_diameterProg T
  exact ⟨σ', steps, he, hdiam, Or.inl hp_b, hsteps, hspace⟩

end Papers.arxiv_2206_02396
