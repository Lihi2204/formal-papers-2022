module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimSweep

/-!
# Perimeter FPTAS Candidate Evaluation Body (Real-RAM)

This module implements and verifies the pure algebraic Real-RAM (`Stmt false`) candidate polygon
assembly (`buildPerimPtsStmt`) and single-combination evaluation body (`perimEvalBodyStmt`) called
inside `combOdometerLoop` by the Perimeter FPTAS (Theorem 3).

## Main definitions

* `Papers.arxiv_2206_02396.BestPerimInv`: invariant that `(regN 31, arrR 14, arrR 15, regR 31)`
  stores a valid convex `≤ k_eff`-gon in `T` together with its exact perimeter.
* `Papers.arxiv_2206_02396.buildPerimPtsStmt`: `O(G)` candidate point assembly matching
  `buildPerimPoints`.
* `Papers.arxiv_2206_02396.perimEvalEdgeStmt`: `O(r² (L+1)²)` visibility, hull, perimeter, and
  best-update check for one feasible edge `e`.
* `Papers.arxiv_2206_02396.perimEvalBodyStmt`: `O(m r² (L+1)²)` odometer body grouping cells,
  sweeping peak intervals across all `T.m` edges, and evaluating every feasible edge.

## Main results

* `Papers.arxiv_2206_02396.buildPerimPoints_length_le_of_groupCellsByCol`:
  `(buildPerimPoints T M (groupCellsByCol M idxs) t xCand).length ≤ idxs.length`.
* `Papers.arxiv_2206_02396.exec_buildPerimPtsStmt`: exact `O(G)` simulation of
  `buildPerimPoints`.
* `Papers.arxiv_2206_02396.exec_perimEvalBodyStmt`: exact Hoare rule for `perimEvalBodyStmt`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Point-Count Bound and `O(G)` Candidate Assembly (`buildPerimPtsStmt`) -/

/-- Number of candidate points emitted by `buildPerimPointsGo` on a grouped column list. -/
private def colPtCount : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lo, hi) :: rest => (if lo = hi then 1 else 2) + colPtCount rest

private theorem buildPerimPointsGo_length (T : Terrain) (t : ℕ) (xPeak Δx Δy : ℝ) :
    ∀ (j : ℕ) (cols : List (ℕ × ℕ × ℕ)),
      (buildPerimPointsGo T t xPeak Δx Δy j cols).length = colPtCount cols := by
  intro j cols
  induction cols generalizing j with
  | nil => simp [colPtCount]
  | cons hd rest ih =>
    rcases hd with ⟨c, lo, hi⟩
    rw [buildPerimPointsGo_cons]; unfold colPtCount
    dsimp only
    rw [List.length_append, ih (j + 1)]
    split_ifs <;> simp

private theorem colPtCount_groupCellsByCol_le (M : ℕ) :
    ∀ (idxs : List ℕ), colPtCount (groupCellsByCol M idxs) ≤ idxs.length := by
  intro idxs
  induction idxs with
  | nil => simp [colPtCount]
  | cons idx rest ih =>
    rw [groupCellsByCol_cons]
    dsimp only
    cases h : groupCellsByCol M rest with
    | nil => simp [colPtCount]
    | cons hd tail =>
      rcases hd with ⟨c', lo', hi'⟩
      rw [h] at ih
      dsimp only
      split_ifs
      · simp only [colPtCount, List.length_cons] at ih ⊢
        split_ifs at ih ⊢ <;> omega
      · simp only [colPtCount, ↓reduceIte, List.length_cons] at ih ⊢
        omega

/-- `buildPerimPoints` on `groupCellsByCol M idxs` emits at most `idxs.length` points. -/
theorem buildPerimPoints_length_le_of_groupCellsByCol (T : Terrain) (M : ℕ)
    (idxs : List ℕ) (t : ℕ) (xCand : ℝ) :
    (buildPerimPoints T M (groupCellsByCol M idxs) t xCand).length ≤ idxs.length := by
  rw [buildPerimPoints_eq_go, buildPerimPointsGo_length]
  exact colPtCount_groupCellsByCol_le M idxs

private theorem buildPerimPointsGo_append (T : Terrain) (t : ℕ) (xPeak Δx Δy : ℝ) :
    ∀ (j : ℕ) (pre suf : List (ℕ × ℕ × ℕ)),
      buildPerimPointsGo T t xPeak Δx Δy j (pre ++ suf) =
        buildPerimPointsGo T t xPeak Δx Δy j pre ++
          buildPerimPointsGo T t xPeak Δx Δy (j + pre.length) suf := by
  intro j pre
  induction pre generalizing j with
  | nil => intro suf; simp
  | cons hd rest ih =>
    intro suf
    rcases hd with ⟨c, lo, hi⟩
    simp only [List.cons_append, List.length_cons, buildPerimPointsGo_cons, List.append_assoc]
    rw [ih (j + 1) suf]
    have hadd : j + 1 + rest.length = j + (rest.length + 1) := by omega
    rw [hadd]

/-- `O(G)` candidate point assembly from `arrN 6, 7, 8[0..regN 7 - 1]` with peak `regN 10` at
`regR 9` into `arrR 2, 3[0..regN 20 - 1]`.
Touches ONLY `arrR 2, 3`, `regR 15`, `regN 11, 20, 23, 24, 25`. -/
@[expose] def buildPerimPtsStmt : Stmt false :=
  seqList [
    .setN 20 (.const 0),
    Stmt.forRange 11 (.const 0) (.reg 7) (seqList [
      .setN 23 (.load 6 (.reg 11)),
      .setN 24 (.load 7 (.reg 11)),
      .setN 25 (.load 8 (.reg 11)),
      .ite (.nlt (.reg 11) (.reg 10))
        (.setR 15 (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))))
        (.ite (.neq (.reg 11) (.reg 10))
          (.setR 15 (.reg 9))
          (.setR 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))))),
      .storeR 2 (.reg 20) (.reg 15),
      .storeR 3 (.reg 20) (.mul (.ofNat (.reg 24)) (.reg 5)),
      .setN 20 (.add (.reg 20) (.const 1)),
      Stmt.ifThen (.bnot (.neq (.reg 24) (.reg 25))) (seqList [
        .storeR 2 (.reg 20) (.reg 15),
        .storeR 3 (.reg 20) (.mul (.ofNat (.reg 25)) (.reg 5)),
        .setN 20 (.add (.reg 20) (.const 1))
      ])
    ])
  ]

/-- Exact Hoare rule for `buildPerimPtsStmt`. -/
theorem exec_buildPerimPtsStmt (T : Terrain) (σ₀ : RealRAMState)
    {M t : ℕ} {cols : List (ℕ × ℕ × ℕ)} {xCand : ℝ}
    (hG : σ₀.regN 7 = cols.length) (ht : σ₀.regN 10 = t)
    (hcols : (List.ofFn fun j : Fin (σ₀.regN 7) ↦
      (σ₀.arrN 6 j.val, σ₀.arrN 7 j.val, σ₀.arrN 8 j.val)) = cols)
    (hR1 : σ₀.regR 1 = T.leftX)
    (hR4 : σ₀.regR 4 = (T.rightX - T.leftX) / (M : ℝ))
    (hR5 : σ₀.regR 5 = terrainHeight T / (M : ℝ))
    (hR9 : σ₀.regR 9 = xCand) :
    let pts := buildPerimPoints T M cols t xCand
    ∃ σ' steps, Exec buildPerimPtsStmt σ₀ σ' steps ∧
      (List.ofFn fun i : Fin (σ'.regN 20) ↦ mkPt (σ'.arrR 2 i.val) (σ'.arrR 3 i.val)) = pts ∧
      σ'.regN 20 = pts.length ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 2 ≤ max (σ₀.highR 2) pts.length ∧
      σ'.highR 3 ≤ max (σ₀.highR 3) pts.length ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 15 → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 11 → r ≠ 20 → r ≠ 23 → r ≠ 24 → r ≠ 25 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 75 * cols.length + 20 := by
  intro pts
  set Δx := (T.rightX - T.leftX) / (M : ℝ)
  set Δy := terrainHeight T / (M : ℝ)
  let readPts : RealRAMState → List Point := fun σ ↦
    List.ofFn fun i : Fin (σ.regN 20) ↦ mkPt (σ.arrR 2 i.val) (σ.arrR 3 i.val)
  let s1 := σ₀.writeRegN 20 0
  have he1 : Exec (b := false) (.setN 20 (.const 0)) σ₀ s1 2 := .setN _ _ _
  let Inv : ℕ → RealRAMState → Prop := fun j σ ↦
    j ≤ cols.length ∧
    readPts σ = buildPerimPointsGo T t xCand Δx Δy 0 (cols.take j) ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) (σ.regN 20) ∧
    σ.highR 3 ≤ max (σ₀.highR 3) (σ.regN 20) ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
    (∀ r : Fin 32, r ≠ 15 → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 11 → r ≠ 20 → r ≠ 23 → r ≠ 24 → r ≠ 25 → σ.regN r = σ₀.regN r)
  have hinit : Inv 0 (s1.writeRegN 11 0) :=
    ⟨Nat.zero_le _, by simp [readPts, s1],
      fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _, rfl, rfl,
      fun _ _ ↦ rfl, fun r h11 h20 _ _ _ ↦ by simp [s1, h11, h20]⟩
  have h7_s1 : s1.regN 7 = cols.length := by simp [s1, hG]
  have hloop := exec_forRange (b := false) (r := 11) (lo := .const 0) (hi := .reg 7)
    (body := seqList [
      .setN 23 (.load 6 (.reg 11)),
      .setN 24 (.load 7 (.reg 11)),
      .setN 25 (.load 8 (.reg 11)),
      .ite (.nlt (.reg 11) (.reg 10))
        (.setR 15 (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))))
        (.ite (.neq (.reg 11) (.reg 10))
          (.setR 15 (.reg 9))
          (.setR 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))))),
      .storeR 2 (.reg 20) (.reg 15),
      .storeR 3 (.reg 20) (.mul (.ofNat (.reg 24)) (.reg 5)),
      .setN 20 (.add (.reg 20) (.const 1)),
      Stmt.ifThen (.bnot (.neq (.reg 24) (.reg 25))) (seqList [
        .storeR 2 (.reg 20) (.reg 15),
        .storeR 3 (.reg 20) (.mul (.ofNat (.reg 25)) (.reg 5)),
        .setN 20 (.add (.reg 20) (.const 1))
      ])
    ]) Inv 65 s1 (by simp [evalN]) (by simp [evalN]) hinit
    (fun j σ _ hj_lt h11 _ hI ↦ by
      rcases hI with ⟨_, hpts, hAR, hH2, hH3, hAN, hHN, hRR, hRN⟩
      have hj_len : j < cols.length := by rw [evalN, h7_s1] at hj_lt; exact hj_lt
      have hget_j : (σ.arrN 6 j, σ.arrN 7 j, σ.arrN 8 j) = cols[j]'hj_len := by
        have h1 := congrArg (fun l ↦ l[j]?) hcols
        rw [List.getElem?_eq_getElem (by simpa [hG] using hj_len),
          List.getElem?_eq_getElem hj_len] at h1
        have h2 := Option.some.inj h1
        rw [hAN]; simpa using h2
      set c := (cols[j]'hj_len).1
      set lo := (cols[j]'hj_len).2.1
      set hi := (cols[j]'hj_len).2.2
      have hc : σ.arrN 6 j = c := congrArg (fun p ↦ p.1) hget_j
      have hlo : σ.arrN 7 j = lo := congrArg (fun p ↦ p.2.1) hget_j
      have hhi : σ.arrN 8 j = hi := congrArg (fun p ↦ p.2.2) hget_j
      have h10σ : σ.regN 10 = t := by
        rw [hRN 10 (by decide) (by decide) (by decide) (by decide) (by decide), ht]
      have h7σ : σ.regN 7 = cols.length := by
        rw [hRN 7 (by decide) (by decide) (by decide) (by decide) (by decide), hG]
      have hR1σ : σ.regR 1 = T.leftX := by rw [hRR 1 (by decide), hR1]
      have hR4σ : σ.regR 4 = Δx := by rw [hRR 4 (by decide), hR4]
      have hR5σ : σ.regR 5 = Δy := by rw [hRR 5 (by decide), hR5]
      have hR9σ : σ.regR 9 = xCand := by rw [hRR 9 (by decide), hR9]
      set x := if j < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
               else if j = t then xCand else T.leftX + (c : ℝ) * Δx
      set len0 := σ.regN 20
      let τ1 := σ.writeRegN 23 c
      let τ2 := τ1.writeRegN 24 lo
      let τ3 := τ2.writeRegN 25 hi
      let τ4 := τ3.writeRegR 15 x
      have he_1 : Exec (b := false) (.setN 23 (.load 6 (.reg 11))) σ τ1 3 := by
        have h := Exec.setN (b := false) 23 (.load 6 (.reg 11)) σ
        have hv : evalN (.load 6 (.reg 11)) σ = c := by simp [evalN, h11, hc]
        rwa [hv] at h
      have he_2 : Exec (b := false) (.setN 24 (.load 7 (.reg 11))) τ1 τ2 3 := by
        have h := Exec.setN (b := false) 24 (.load 7 (.reg 11)) τ1
        have hv : evalN (.load 7 (.reg 11)) τ1 = lo := by simp [evalN, τ1, h11, hlo]
        rwa [hv] at h
      have he_3 : Exec (b := false) (.setN 25 (.load 8 (.reg 11))) τ2 τ3 3 := by
        have h := Exec.setN (b := false) 25 (.load 8 (.reg 11)) τ2
        have hv : evalN (.load 8 (.reg 11)) τ2 = hi := by simp [evalN, τ2, τ1, h11, hhi]
        rwa [hv] at h
      have he_x : ∃ t_x, Exec (b := false)
          (.ite (.nlt (.reg 11) (.reg 10))
            (.setR 15 (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))))
            (.ite (.neq (.reg 11) (.reg 10))
              (.setR 15 (.reg 9))
              (.setR 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4)))))) τ3 τ4 t_x ∧
          t_x ≤ 18 := by
        have hcb1 : costB (.nlt (.reg 11) (.reg 10)) = 3 := rfl
        have hcb2 : costB (.neq (.reg 11) (.reg 10)) = 3 := rfl
        by_cases hlt : j < t
        · have hct : evalB (.nlt (.reg 11) (.reg 10)) τ3 = true := by
            simp [evalN, τ3, τ2, τ1, h11, h10σ, hlt]
          have h := Exec.setR (b := false) 15
            (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))) τ3
          have hv : evalR (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))) τ3 =
              x := by simp [evalR, evalN, τ3, τ2, τ1, hR1σ, hR4σ, x, hlt]
          rw [hv] at h
          have hcr : costR (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))) =
              8 := rfl
          exact ⟨_, .iteTrue hct h, by rw [hcb1, hcr]; omega⟩
        · have hcf1 : evalB (.nlt (.reg 11) (.reg 10)) τ3 = false := by
            simp [evalN, τ3, τ2, τ1, h11, h10σ, hlt]
          by_cases heq : j = t
          · have hct2 : evalB (.neq (.reg 11) (.reg 10)) τ3 = true := by
              simp [evalN, τ3, τ2, τ1, h11, h10σ, heq]
            have h := Exec.setR (b := false) 15 (.reg 9) τ3
            have hv : evalR (.reg 9) τ3 = x := by simp [evalR, τ3, τ2, τ1, hR9σ, x, heq]
            rw [hv] at h
            have hcr : costR (.reg 9) = 1 := rfl
            exact ⟨_, .iteFalse hcf1 (.iteTrue hct2 h), by rw [hcb1, hcb2, hcr]; omega⟩
          · have hcf2 : evalB (.neq (.reg 11) (.reg 10)) τ3 = false := by
              simp [evalN, τ3, τ2, τ1, h11, h10σ, heq]
            have h := Exec.setR (b := false) 15
              (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))) τ3
            have hv : evalR (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))) τ3 = x := by
              simp [evalR, evalN, τ3, τ2, τ1, hR1σ, hR4σ, x, hlt, heq]
            rw [hv] at h
            have hcr : costR (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))) = 6 := rfl
            exact ⟨_, .iteFalse hcf1 (.iteFalse hcf2 h), by rw [hcb1, hcb2, hcr]; omega⟩
      obtain ⟨t_x, he_x', ht_x⟩ := he_x
      let τ5 := τ4.writeArrR 2 len0 x
      let τ6 := τ5.writeArrR 3 len0 ((lo : ℝ) * Δy)
      let τ7 := τ6.writeRegN 20 (len0 + 1)
      have he_5 : Exec (b := false) (.storeR 2 (.reg 20) (.reg 15)) τ4 τ5 3 := by
        have h := Exec.storeR (b := false) 2 (.reg 20) (.reg 15) τ4
        have h1 : evalN (.reg 20) τ4 = len0 := by simp [evalN, τ4, τ3, τ2, τ1, len0]
        have h2 : evalR (.reg 15) τ4 = x := by simp [evalR, τ4]
        rwa [h1, h2] at h
      have he_6 : Exec (b := false) (.storeR 3 (.reg 20) (.mul (.ofNat (.reg 24)) (.reg 5)))
          τ5 τ6 6 := by
        have h := Exec.storeR (b := false) 3 (.reg 20) (.mul (.ofNat (.reg 24)) (.reg 5)) τ5
        have h1 : evalN (.reg 20) τ5 = len0 := by simp [evalN, τ5, τ4, τ3, τ2, τ1, len0]
        have h2 : evalR (.mul (.ofNat (.reg 24)) (.reg 5)) τ5 = (lo : ℝ) * Δy := by
          simp [evalR, evalN, τ5, τ4, τ3, τ2, τ1, hR5σ]
        rwa [h1, h2] at h
      have he_7 : Exec (b := false) (.setN 20 (.add (.reg 20) (.const 1))) τ6 τ7 4 := by
        have h := Exec.setN (b := false) 20 (.add (.reg 20) (.const 1)) τ6
        have hv : evalN (.add (.reg 20) (.const 1)) τ6 = len0 + 1 := by
          simp [evalN, τ6, τ5, τ4, τ3, τ2, τ1, len0]
        rwa [hv] at h
      have htake_s : cols.take (j + 1) = cols.take j ++ [cols[j]'hj_len] :=
        List.take_succ_eq_append_getElem hj_len
      have hlen_t : (cols.take j).length = j := List.length_take_of_le hj_len.le
      have hgo_j : buildPerimPointsGo T t xCand Δx Δy j [cols[j]'hj_len] =
          if lo = hi then [mkPt x ((lo : ℝ) * Δy)]
          else [mkPt x ((lo : ℝ) * Δy), mkPt x ((hi : ℝ) * Δy)] := by
        have hcj_eq : cols[j]'hj_len = (c, lo, hi) := by
          rcases h : cols[j]'hj_len with ⟨a, b, d⟩; simp [c, lo, hi, h]
        rw [hcj_eq]; simp [buildPerimPointsGo_cons, x]
      have hlen0_eq : len0 = (buildPerimPointsGo T t xCand Δx Δy 0 (cols.take j)).length := by
        have := congrArg List.length hpts; simpa [readPts, len0] using this
      have hcb_ne : costB (.bnot (.neq (.reg 24) (.reg 25))) = 4 := rfl
      by_cases hlh : lo = hi
      · have hcf : evalB (.bnot (.neq (.reg 24) (.reg 25))) τ7 = false := by
          simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, hlh]
        refine ⟨τ7, _, .seq he_1 (.seq he_2 (.seq he_3 (.seq he_x'
            (.seq he_5 (.seq he_6 (.seq he_7 (.iteFalse hcf (.skip _)))))))),
          by rw [hcb_ne]; omega,
          by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, h11],
          by simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h7σ, h7_s1],
          by simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h7σ, h7_s1],
          ⟨by omega, ?_,
            fun id h2 h3 ↦ by
              simp only [τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrR,
                RealRAMState.writeRegN_highR, RealRAMState.writeArrR_arrR_ne_id _ h3,
                RealRAMState.writeArrR_highR_ne _ h3, RealRAMState.writeArrR_arrR_ne_id _ h2,
                RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeRegR_arrR,
                RealRAMState.writeRegR_highR]
              exact hAR id h2 h3,
            by simp only [τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeArrR_highR_self, RealRAMState.writeRegR_highR,
              RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
              RealRAMState.writeRegN_regN_self]; omega,
            by simp only [τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_self,
              RealRAMState.writeArrR_highR_ne _ (by decide : (3 : Fin 16) ≠ 2),
              RealRAMState.writeRegR_highR,
              RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
              RealRAMState.writeRegN_regN_self]; omega,
            hAN, hHN,
            fun r h15 ↦ by
              simp only [τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_regR,
                RealRAMState.writeArrR_regR, RealRAMState.writeRegR_regR_ne _ h15]
              exact hRR r h15,
            fun r h11' h20' h23' h24' h25' ↦ by
              simp only [τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_regN_ne _ h11',
                RealRAMState.writeRegN_regN_ne _ h20', RealRAMState.writeArrR_regN,
                RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_ne _ h25',
                RealRAMState.writeRegN_regN_ne _ h24', RealRAMState.writeRegN_regN_ne _ h23']
              exact hRN r h11' h20' h23' h24' h25'⟩⟩
        rw [htake_s, buildPerimPointsGo_append, zero_add, hlen_t, hgo_j]
        simp only [hlh, ↓reduceIte]
        apply List.ext_getElem (by simp [readPts, τ7, hlen0_eq])
        intro k hk1 hk2
        simp only [readPts, List.getElem_ofFn, τ7, τ6, τ5, τ4, τ3, τ2, τ1,
          RealRAMState.writeRegN_arrR,
          RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3)]
        by_cases hlast : k = len0
        · subst hlast
          rw [RealRAMState.writeArrR_arrR_self, RealRAMState.writeArrR_arrR_self,
            List.getElem_append_right (by omega)]
          simp [← hlen0_eq, hlh]
        · have hk_lt : k < len0 := by
            simp only [readPts, List.length_ofFn, τ7,
              RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
              RealRAMState.writeRegN_regN_self] at hk1
            omega
          rw [RealRAMState.writeArrR_arrR_ne_idx _ _ hlast,
            RealRAMState.writeArrR_arrR_ne_idx _ _ hlast,
            RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2),
            List.getElem_append_left (by omega)]
          have h1 := congrArg (fun l ↦ l[k]?) hpts
          rw [List.getElem?_eq_getElem (by simpa [readPts, len0] using hk_lt),
            List.getElem?_eq_getElem (by omega)] at h1
          simpa [readPts, RealRAMState.writeRegR_arrR, RealRAMState.writeRegN_arrR] using
            Option.some.inj h1
      · have hct : evalB (.bnot (.neq (.reg 24) (.reg 25))) τ7 = true := by
          simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, hlh]
        let τ8 := τ7.writeArrR 2 (len0 + 1) x
        let τ9 := τ8.writeArrR 3 (len0 + 1) ((hi : ℝ) * Δy)
        let τ10 := τ9.writeRegN 20 (len0 + 2)
        have he_8 : Exec (b := false) (.storeR 2 (.reg 20) (.reg 15)) τ7 τ8 3 := by
          have h := Exec.storeR (b := false) 2 (.reg 20) (.reg 15) τ7
          have h1 : evalN (.reg 20) τ7 = len0 + 1 := by simp [evalN, τ7]
          have h2 : evalR (.reg 15) τ7 = x := by simp [evalR, τ7, τ6, τ5, τ4]
          rwa [h1, h2] at h
        have he_9 : Exec (b := false) (.storeR 3 (.reg 20) (.mul (.ofNat (.reg 25)) (.reg 5)))
            τ8 τ9 6 := by
          have h := Exec.storeR (b := false) 3 (.reg 20) (.mul (.ofNat (.reg 25)) (.reg 5)) τ8
          have h1 : evalN (.reg 20) τ8 = len0 + 1 := by simp [evalN, τ8, τ7]
          have h2 : evalR (.mul (.ofNat (.reg 25)) (.reg 5)) τ8 = (hi : ℝ) * Δy := by
            simp [evalR, evalN, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, hR5σ]
          rwa [h1, h2] at h
        have he_10 : Exec (b := false) (.setN 20 (.add (.reg 20) (.const 1))) τ9 τ10 4 := by
          have h := Exec.setN (b := false) 20 (.add (.reg 20) (.const 1)) τ9
          have hv : evalN (.add (.reg 20) (.const 1)) τ9 = len0 + 2 := by
            simp [evalN, τ9, τ8, τ7]
          rwa [hv] at h
        refine ⟨τ10, _, .seq he_1 (.seq he_2 (.seq he_3 (.seq he_x'
            (.seq he_5 (.seq he_6 (.seq he_7 (.iteTrue hct (.seq he_8 (.seq he_9 he_10))))))))),
          by rw [hcb_ne]; omega,
          by simp [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h11],
          by simp [evalN, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h7σ, h7_s1],
          by simp [evalN, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h7σ, h7_s1],
          ⟨by omega, ?_,
            fun id h2 h3 ↦ by
              simp only [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrR,
                RealRAMState.writeRegN_highR, RealRAMState.writeArrR_arrR_ne_id _ h3,
                RealRAMState.writeArrR_highR_ne _ h3, RealRAMState.writeArrR_arrR_ne_id _ h2,
                RealRAMState.writeArrR_highR_ne _ h2, RealRAMState.writeRegR_arrR,
                RealRAMState.writeRegR_highR]
              exact hAR id h2 h3,
            by simp only [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_ne _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeArrR_highR_self, RealRAMState.writeRegR_highR,
              RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
              RealRAMState.writeRegN_regN_self]; omega,
            by simp only [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
              RealRAMState.writeArrR_highR_self,
              RealRAMState.writeArrR_highR_ne _ (by decide : (3 : Fin 16) ≠ 2),
              RealRAMState.writeRegR_highR,
              RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
              RealRAMState.writeRegN_regN_self]; omega,
            hAN, hHN,
            fun r h15 ↦ by
              simp only [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_regR,
                RealRAMState.writeArrR_regR, RealRAMState.writeRegR_regR_ne _ h15]
              exact hRR r h15,
            fun r h11' h20' h23' h24' h25' ↦ by
              simp only [τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1,
                RealRAMState.writeRegN_regN_ne _ h11', RealRAMState.writeRegN_regN_ne _ h20',
                RealRAMState.writeArrR_regN, RealRAMState.writeRegR_regN,
                RealRAMState.writeRegN_regN_ne _ h25', RealRAMState.writeRegN_regN_ne _ h24',
                RealRAMState.writeRegN_regN_ne _ h23']
              exact hRN r h11' h20' h23' h24' h25'⟩⟩
        rw [htake_s, buildPerimPointsGo_append, zero_add, hlen_t, hgo_j]
        simp only [hlh, ↓reduceIte]
        apply List.ext_getElem (by simp [readPts, τ10, hlen0_eq])
        intro k hk1 hk2
        simp only [readPts, List.getElem_ofFn, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1,
          RealRAMState.writeRegN_arrR,
          RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3)]
        by_cases hk_hi : k = len0 + 1
        · subst hk_hi
          rw [RealRAMState.writeArrR_arrR_self, RealRAMState.writeArrR_arrR_self,
            List.getElem_append_right (by omega)]
          have hidx1 : len0 + 1 - (buildPerimPointsGo T t xCand Δx Δy 0 (cols.take j)).length =
              1 := by omega
          simp [hidx1]
        · by_cases hk_lo : k = len0
          · subst hk_lo
            rw [List.getElem_append_right (by omega)]
            simp only [RealRAMState.writeArrR_arrR_ne_idx _ _ hk_hi,
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2),
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeRegN_arrR, RealRAMState.writeArrR_arrR_self,
              ← hlen0_eq, Nat.sub_self, List.getElem_cons_zero]
          · have hk_lt : k < len0 := by
              simp only [readPts, List.length_ofFn, τ10,
                RealRAMState.writeRegN_regN_ne _ (by decide : (20 : Fin 32) ≠ 11),
                RealRAMState.writeRegN_regN_self] at hk1
              omega
            rw [List.getElem_append_left (by omega)]
            simp only [RealRAMState.writeArrR_arrR_ne_idx _ _ hk_hi,
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (3 : Fin 16) ≠ 2),
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (2 : Fin 16) ≠ 3),
              RealRAMState.writeRegN_arrR, RealRAMState.writeRegR_arrR,
              RealRAMState.writeArrR_arrR_ne_idx _ _ hk_lo]
            have h1 := congrArg (fun l ↦ l[k]?) hpts
            rw [List.getElem?_eq_getElem (by simpa [readPts, len0] using hk_lt),
              List.getElem?_eq_getElem (by omega)] at h1
            simpa [readPts] using Option.some.inj h1)
  obtain ⟨s2, t_lp, he_lp, hI2, _, ht_lp⟩ := hloop
  rcases hI2 with ⟨_, hpts2, hAR2, hH2_2, hH3_2, hAN2, hHN2, hRR2, hRN2⟩
  have h7_eval : evalN (.reg 7) s1 = cols.length := h7_s1
  have hev0 : evalN (.const 0) s1 = 0 := rfl
  have hc0 : costN (.const 0) = 1 := rfl
  have hc7 : costN (.reg 7) = 1 := rfl
  simp only [h7_eval, hev0, List.take_length, hc0, hc7, Nat.sub_zero] at hpts2 ht_lp
  have hlen2 : s2.regN 20 = pts.length := by
    have := congrArg List.length hpts2
    simpa [readPts, pts, buildPerimPoints_eq_go, Δx, Δy] using this
  rw [hlen2] at hH2_2 hH3_2
  exact ⟨s2, _, by unfold buildPerimPtsStmt; simp only [seqList_cons_cons,
    seqList_singleton]; exact .seq he1 he_lp,
    hpts2, hlen2, hAR2, hH2_2, hH3_2, hAN2, hHN2, hRR2, hRN2, by omega⟩

/-! ## Section 2: Perimeter Evaluation Body (`perimEvalEdgeStmt`, `perimEvalBodyStmt`) -/

/-- Invariant that `(regN 31, arrR 14, arrR 15, regR 31)` stores a valid convex `≤ k_eff`-gon
inside `T` together with its exact perimeter. -/
@[expose] def BestPerimInv (T : Terrain) (k_eff : ℕ) (σ : RealRAMState) : Prop :=
  let ws : List Point :=
    List.ofFn fun i : Fin (σ.regN 31) ↦ mkPt (σ.arrR 14 i.val) (σ.arrR 15 i.val)
  IsConvexPolygonInTerrain T k_eff ws ∧ σ.regR 31 = polyPerimeter ws

/-- Characterization of `BestPerimInv`. -/
theorem bestPerimInv_iff (T : Terrain) (k_eff : ℕ) (σ : RealRAMState) :
    BestPerimInv T k_eff σ ↔
      let ws : List Point :=
        List.ofFn fun i : Fin (σ.regN 31) ↦ mkPt (σ.arrR 14 i.val) (σ.arrR 15 i.val)
      IsConvexPolygonInTerrain T k_eff ws ∧ σ.regR 31 = polyPerimeter ws := Iff.rfl

/-- Single-edge candidate evaluator (`xCand = arrR 8[regN 12]`): assembles `pts`, tests pairwise
visibility via `pairwiseVisStmt`, sorts/deduplicates via `lexSortDedupStmt`, takes `andrewHullStmt`,
computes `polyPerimStmt`, and updates the best polygon in `(arrR 14, arrR 15, regN 31, regR 31)`. -/
@[expose] def perimEvalEdgeStmt : Stmt false :=
  seqList [
    .setR 9 (.load 8 (.reg 12)),
    buildPerimPtsStmt,
    pairwiseVisStmt,
    Stmt.ifThen (.neq (.reg 22) (.const 1)) (seqList [
      lexSortDedupStmt,
      andrewHullStmt,
      polyPerimStmt,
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

/-- Full perimeter odometer body (`O(m r² (L+1)²)`): groups cells & selects peak `t`, sweeps
`peakFeasibleInterval` for all `T.m` edges, and evaluates every feasible edge `e`. -/
@[expose] def perimEvalBodyStmt : Stmt false :=
  seqList [
    groupAndPeakStmt,
    peakSweepStmt,
    Stmt.forRange 12 (.const 0) (.reg 0) (
      Stmt.ifThen (.band (.neq (.load 9 (.reg 12)) (.const 1))
          (.rle (.load 8 (.reg 12)) (.load 9 (.reg 12))))
        perimEvalEdgeStmt
    )
  ]

/-- Exact Hoare rule for `perimEvalEdgeStmt`. -/
theorem exec_perimEvalEdgeStmt (T : Terrain) (σ₀ : RealRAMState)
    {k_eff M r t : ℕ} {cols : List (ℕ × ℕ × ℕ)} {e : Fin T.m} {xCand : ℝ}
    (hST : SegTreeInv T σ₀) (hBest : BestPerimInv T k_eff σ₀)
    (hG : σ₀.regN 7 = cols.length) (ht : σ₀.regN 10 = t) (h12 : σ₀.regN 12 = e.val)
    (hcols : (List.ofFn fun j : Fin (σ₀.regN 7) ↦
      (σ₀.arrN 6 j.val, σ₀.arrN 7 j.val, σ₀.arrN 8 j.val)) = cols)
    (hG_le : cols.length ≤ r) (hr_le : r ≤ k_eff)
    (hpts_le : (buildPerimPoints T M cols t xCand).length ≤ r)
    (hR1 : σ₀.regR 1 = T.leftX)
    (hR4 : σ₀.regR 4 = (T.rightX - T.leftX) / (M : ℝ))
    (hR5 : σ₀.regR 5 = terrainHeight T / (M : ℝ))
    (hA8 : σ₀.arrR 8 e.val = xCand) :
    let pts := buildPerimPoints T M cols t xCand
    let ws := andrewHull (lexSortDedup pts)
    ∃ σ' steps, Exec perimEvalEdgeStmt σ₀ σ' steps ∧
      BestPerimInv T k_eff σ' ∧
      σ₀.regR 31 ≤ σ'.regR 31 ∧
      ((∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) → polyPerimeter ws ≤ σ'.regR 31) ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
        id ≠ 14 → id ≠ 15 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 2 ≤ max (σ₀.highR 2) r ∧ σ'.highR 3 ≤ max (σ₀.highR 3) r ∧
      σ'.highR 4 ≤ max (σ₀.highR 4) r ∧ σ'.highR 5 ≤ max (σ₀.highR 5) r ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) r ∧ σ'.highR 7 ≤ max (σ₀.highR 7) r ∧
      σ'.highR 14 ≤ max (σ₀.highR 14) r ∧ σ'.highR 15 ≤ max (σ₀.highR 15) r ∧
      (∀ reg : Fin 32, reg.val ≤ 8 → σ'.regR reg = σ₀.regR reg) ∧
      (∀ reg : Fin 32, reg.val ≤ 15 → reg ≠ 11 → σ'.regN reg = σ₀.regN reg) ∧
      steps ≤ (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 550 * r + 360 := by
  intro pts ws
  let s1 := σ₀.writeRegR 9 xCand
  have he1 : Exec (b := false) (.setR 9 (.load 8 (.reg 12))) σ₀ s1 3 := by
    have h := Exec.setR (b := false) 9 (.load 8 (.reg 12)) σ₀
    have hv : evalR (.load 8 (.reg 12)) σ₀ = xCand := by simp [evalR, evalN, h12, hA8]
    rwa [hv] at h
  obtain ⟨s2, t_bp, he_bp, hpts2, h20_2, hAR2, hH2_2, hH3_2, hAN2, hHN2, hRR2, hRN2, ht_bp⟩ :=
    exec_buildPerimPtsStmt T s1 hG ht hcols
      (by rw [show s1.regR 1 = σ₀.regR 1 from RealRAMState.writeRegR_regR_ne _ (by decide) _, hR1])
      (by rw [show s1.regR 4 = σ₀.regR 4 from RealRAMState.writeRegR_regR_ne _ (by decide) _, hR4])
      (by rw [show s1.regR 5 = σ₀.regR 5 from RealRAMState.writeRegR_regR_ne _ (by decide) _, hR5])
      (RealRAMState.writeRegR_regR_self _ _ _)
  have hpts2' : List.ofFn (fun i : Fin (s2.regN 20) ↦ mkPt (s2.arrR 2 i.val) (s2.arrR 3 i.val)) =
      pts := hpts2
  have h20_2' : s2.regN 20 = pts.length := h20_2
  have hpts_le' : pts.length ≤ r := hpts_le
  have hST2 : SegTreeInv T s2 := by
    refine ⟨⟨by
          rw [hRN2 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hST.1.1,
        fun i ↦ by rw [(hAR2 0 (by decide) (by decide)).1]; exact hST.1.2.1 i,
        fun i ↦ by rw [(hAR2 1 (by decide) (by decide)).1]; exact hST.1.2.2 i⟩,
      by rw [hRN2 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hST.2.1,
      by rw [hRN2 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hST.2.2.1,
      fun lev hlev bk hbk ↦ by
        have h0 := hST.2.2.2 lev hlev bk hbk
        have ha0 := (hAR2 0 (by decide) (by decide)).1
        have ha1 := (hAR2 1 (by decide) (by decide)).1
        simpa [blockHullInv_iff, ha0, ha1, hAN2, s1] using h0⟩
  obtain ⟨s3, t_pv, he_pv, hvis3, _, hAR3, hAN3, hHR3, hHN3, hRR3, hRN3, ht_pv⟩ :=
    exec_pairwiseVisStmt T s2 hST2
  rw [hpts2'] at hvis3
  have h20_3 : s3.regN 20 = pts.length := by
    rw [hRN3 20 (Or.inr (Or.inl rfl)), h20_2']
  have hpts_s3 :
      List.ofFn (fun i : Fin (s3.regN 20) ↦ mkPt (s3.arrR 2 i.val) (s3.arrR 3 i.val)) = pts := by
    rw [← hpts2']; apply List.ext_getElem (by simp [h20_3, h20_2'])
    intro j _ _; simp [hAR3]
  have hBest3 : BestPerimInv T k_eff s3 := by
    have h31n : s3.regN 31 = σ₀.regN 31 := by
      rw [hRN3 31 (Or.inr (Or.inr (Or.inr rfl))),
        hRN2 31 (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
    have h31r : s3.regR 31 = σ₀.regR 31 := by
      rw [hRR3 31 (by decide), hRR2 31 (by decide)]
      exact RealRAMState.writeRegR_regR_ne _ (by decide) _
    have h14 : s3.arrR 14 = σ₀.arrR 14 := by rw [hAR3, (hAR2 14 (by decide) (by decide)).1]; rfl
    have h15 : s3.arrR 15 = σ₀.arrR 15 := by rw [hAR3, (hAR2 15 (by decide) (by decide)).1]; rfl
    simpa [BestPerimInv, h31n, h31r, h14, h15] using hBest
  have hR31_3 : s3.regR 31 = σ₀.regR 31 := by
    rw [hRR3 31 (by decide), hRR2 31 (by decide)]
    exact RealRAMState.writeRegR_regR_ne _ (by decide) _
  have hH2_3 : s3.highR 2 ≤ max (σ₀.highR 2) r := by
    rw [hHR3]; exact hH2_2.trans (max_le (le_max_left _ _) (le_max_of_le_right hpts_le))
  have hH3_3 : s3.highR 3 ≤ max (σ₀.highR 3) r := by
    rw [hHR3]; exact hH3_2.trans (max_le (le_max_left _ _) (le_max_of_le_right hpts_le))
  have hpts_sq : (pts.length + 1) ^ 2 ≤ (r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ht_pv' : t_pv ≤ (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 250) * (r + 1) ^ 2 + 50 := by
    rw [h20_2'] at ht_pv
    have hm := Nat.mul_le_mul_left (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 250) hpts_sq
    omega
  have huv : (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 250) * (r + 1) ^ 2 + 80 * (r + 1) ^ 2 =
      (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 := by ring
  have hc_vis : costB (.neq (.reg 22) (.const 1)) = 3 := rfl
  -- Branch on pairwise visibility flag `s3.regN 22 == 1`:
  by_cases hvis : ∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q
  · have h22_1 : s3.regN 22 = 1 := hvis3.mpr hvis
    have hct1 : evalB (.neq (.reg 22) (.const 1)) s3 = true := by simp [evalN, h22_1]
    obtain ⟨s4, t_ls, he_ls, hlex4, h20_4, hAR4, hH2_4, hH3_4, hAN4, hHN4, hRR4, hRN4, ht_ls⟩ :=
      exec_lexSortDedupStmt s3
    rw [hpts_s3] at hlex4
    rw [h20_3] at h20_4 hH2_4 hH3_4 ht_ls
    have hsort4 : IsLexSorted (List.ofFn fun i : Fin (s4.regN 20) ↦
        mkPt (s4.arrR 2 i.val) (s4.arrR 3 i.val)) := by
      rw [hlex4]; exact lexSortDedup_sorted pts
    obtain ⟨s5, t_ah, he_ah, hws5, hlen5, hAR5, hH4_5, hH5_5, hH6_5, hH7_5, hAN5, hHN5, hRR5,
      hRN5, ht_ah⟩ := exec_andrewHullStmt s4 hsort4
    rw [hlex4] at hws5
    have hws5' : List.ofFn (fun i : Fin (s5.regN 21) ↦ mkPt (s5.arrR 4 i.val) (s5.arrR 5 i.val)) =
        ws := hws5
    have hlen5_r : s5.regN 21 ≤ r := hlen5.trans (h20_4.trans hpts_le')
    have hws_poly : IsConvexPolygonInTerrain T k_eff ws := by
      refine ⟨(andrewHull_length_le (lexSortDedup_sorted pts)).trans
          ((lexSortDedup_length_le pts).trans (hpts_le'.trans hr_le)),
        andrewHull_ccw (lexSortDedup_sorted pts), ?_⟩
      have hsub : convexHull ℝ {q | q ∈ ws} ⊆ convexHull ℝ {p | p ∈ pts} :=
        convexHull_min (fun q hq ↦ subset_convexHull ℝ _ ((mem_lexSortDedup_iff pts q).mp
          (andrewHull_subset (lexSortDedup_sorted pts) q hq))) (convex_convexHull ℝ _)
      exact hsub.trans ((convexHull_subset_terrain_iff_pairwise_visible (S := {p | p ∈ pts})).mpr
        fun p hp q hq ↦ hvis p hp q hq)
    obtain ⟨s6, t_pp, he_pp, hper6, hAR6, hAN6, hHR6, hHN6, hRR6, hRN6, ht_pp⟩ :=
      exec_polyPerimStmt s5
    rw [hws5'] at hper6
    have hR31_6 : s6.regR 31 = s3.regR 31 := by
      rw [hRR6 31 (by decide) (by decide), hRR5 31 (by decide) (by decide),
        hRR4 31 (by decide) (by decide)]
    have hBest6 : BestPerimInv T k_eff s6 := by
      have h31 : s6.regN 31 = s3.regN 31 := by
        rw [hRN6 31 (by decide) (by decide),
          hRN5 31 (by decide) (by decide) (by decide) (by decide),
          hRN4 31 (by decide) (by decide) (by decide) (by decide) (by decide)]
      have h14 : s6.arrR 14 = s3.arrR 14 := by
        rw [hAR6, (hAR5 14 (by decide) (by decide) (by decide) (by decide)).1,
          (hAR4 14 (by decide) (by decide)).1]
      have h15 : s6.arrR 15 = s3.arrR 15 := by
        rw [hAR6, (hAR5 15 (by decide) (by decide) (by decide) (by decide)).1,
          (hAR4 15 (by decide) (by decide)).1]
      simpa [BestPerimInv, h31, hR31_6, h14, h15] using hBest3
    have ht_ls' : t_ls ≤ 80 * (r + 1) ^ 2 + 40 := by
      have hm := Nat.mul_le_mul_left 80 hpts_sq; omega
    have ht_ah' : t_ah ≤ 400 * r + 150 := by omega
    have ht_pp' : t_pp ≤ 45 * r + 25 := by omega
    have hH2_6 : s6.highR 2 ≤ max (σ₀.highR 2) r := by
      rw [hHR6, (hAR5 2 (by decide) (by decide) (by decide) (by decide)).2]
      exact hH2_4.trans (max_le hH2_3 (le_max_of_le_right hpts_le))
    have hH3_6 : s6.highR 3 ≤ max (σ₀.highR 3) r := by
      rw [hHR6, (hAR5 3 (by decide) (by decide) (by decide) (by decide)).2]
      exact hH3_4.trans (max_le hH3_3 (le_max_of_le_right hpts_le))
    have hH4_6 : s6.highR 4 ≤ max (σ₀.highR 4) r := by
      rw [hHR6]; refine hH4_5.trans (max_le ?_ (le_max_of_le_right (h20_4.trans hpts_le)))
      rw [(hAR4 4 (by decide) (by decide)).2, hHR3, (hAR2 4 (by decide) (by decide)).2]
      exact le_max_left _ _
    have hH5_6 : s6.highR 5 ≤ max (σ₀.highR 5) r := by
      rw [hHR6]; refine hH5_5.trans (max_le ?_ (le_max_of_le_right (h20_4.trans hpts_le)))
      rw [(hAR4 5 (by decide) (by decide)).2, hHR3, (hAR2 5 (by decide) (by decide)).2]
      exact le_max_left _ _
    have hH6_6 : s6.highR 6 ≤ max (σ₀.highR 6) r := by
      rw [hHR6]; refine hH6_5.trans (max_le ?_ (le_max_of_le_right (h20_4.trans hpts_le)))
      rw [(hAR4 6 (by decide) (by decide)).2, hHR3, (hAR2 6 (by decide) (by decide)).2]
      exact le_max_left _ _
    have hH7_6 : s6.highR 7 ≤ max (σ₀.highR 7) r := by
      rw [hHR6]; refine hH7_5.trans (max_le ?_ (le_max_of_le_right (h20_4.trans hpts_le)))
      rw [(hAR4 7 (by decide) (by decide)).2, hHR3, (hAR2 7 (by decide) (by decide)).2]
      exact le_max_left _ _
    have hc_imp : costB (.rlt (.reg 31) (.reg 14)) = 3 := rfl
    by_cases himp : s6.regR 31 < s6.regR 14
    · have hct2 : evalB (.rlt (.reg 31) (.reg 14)) s6 = true := by simp [evalR, himp]
      set wlen := s6.regN 21
      have hwlen_eq : wlen = s5.regN 21 := hRN6 21 (by decide) (by decide)
      have hwlen_le : wlen ≤ r := by rw [hwlen_eq]; exact hlen5_r
      let CpInv : ℕ → RealRAMState → Prop := fun j τ ↦
        (∀ i < j, τ.arrR 14 i = s5.arrR 4 i ∧ τ.arrR 15 i = s5.arrR 5 i) ∧
        (∀ id : Fin 16, id ≠ 14 → id ≠ 15 → τ.arrR id = s6.arrR id ∧ τ.highR id = s6.highR id) ∧
        τ.highR 14 ≤ max (s6.highR 14) r ∧ τ.highR 15 ≤ max (s6.highR 15) r ∧
        τ.arrN = s6.arrN ∧ τ.highN = s6.highN ∧ τ.regR = s6.regR ∧
        (∀ reg : Fin 32, reg ≠ 23 → τ.regN reg = s6.regN reg)
      have hcp := exec_forRange (b := false) (r := 23) (lo := .const 0) (hi := .reg 21)
        (body := seqList [
          .storeR 14 (.reg 23) (.load 4 (.reg 23)),
          .storeR 15 (.reg 23) (.load 5 (.reg 23))
        ]) CpInv 10 s6 (by simp [evalN]) (by simp [evalN])
        ⟨fun _ hi ↦ by simp [evalN] at hi, fun _ _ _ ↦ ⟨rfl, rfl⟩,
          le_max_left _ _, le_max_left _ _, rfl, rfl, rfl, fun reg h23 ↦ by simp [h23]⟩
        (fun j τ _ hj h23 _ hCI ↦ by
          rcases hCI with ⟨hprev, hARτ, hH14, hH15, hANτ, hHNτ, hRRτ, hRNτ⟩
          have hj_w : j < wlen := by simpa [evalN, wlen] using hj
          let τ1 := τ.writeArrR 14 j (s5.arrR 4 j)
          let τ2 := τ1.writeArrR 15 j (s5.arrR 5 j)
          have he_c1 : Exec (b := false) (.storeR 14 (.reg 23) (.load 4 (.reg 23))) τ τ1 4 := by
            have h := Exec.storeR (b := false) 14 (.reg 23) (.load 4 (.reg 23)) τ
            have hv : evalR (.load 4 (.reg 23)) τ = s5.arrR 4 j := by
              simp only [evalR, evalN, h23, (hARτ 4 (by decide) (by decide)).1, hAR6]
            rwa [show evalN (.reg 23) τ = j from h23, hv] at h
          have he_c2 : Exec (b := false) (.storeR 15 (.reg 23) (.load 5 (.reg 23))) τ1 τ2 4 := by
            have h := Exec.storeR (b := false) 15 (.reg 23) (.load 5 (.reg 23)) τ1
            have hv : evalR (.load 5 (.reg 23)) τ1 = s5.arrR 5 j := by
              simp only [evalR, evalN, τ1, RealRAMState.writeArrR_regN, h23,
                RealRAMState.writeArrR_arrR_ne_id _ (by decide : (5 : Fin 16) ≠ 14),
                (hARτ 5 (by decide) (by decide)).1, hAR6]
            rwa [show evalN (.reg 23) τ1 = j from h23, hv] at h
          refine ⟨τ2, 8, .seq he_c1 he_c2, by omega, h23,
            by simp [evalN, τ2, τ1, hRNτ 21 (by decide)],
            by simp [evalN, τ2, τ1, hRNτ 21 (by decide)],
            ⟨fun i hi ↦ ?_,
              fun id h14 h15 ↦ by
                simp only [τ2, τ1, RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
                  RealRAMState.writeArrR_arrR_ne_id _ h15, RealRAMState.writeArrR_highR_ne _ h15,
                  RealRAMState.writeArrR_arrR_ne_id _ h14, RealRAMState.writeArrR_highR_ne _ h14]
                exact hARτ id h14 h15,
              by change max (τ.highR 14) (j + 1) ≤ _
                 exact max_le hH14 (le_max_of_le_right (by omega)),
              by change max (τ.highR 15) (j + 1) ≤ _
                 exact max_le hH15 (le_max_of_le_right (by omega)),
              hANτ, hHNτ, hRRτ, fun reg h23 ↦ by simp [τ2, τ1, h23, hRNτ reg h23]⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hne : i ≠ j := by omega
            simp only [τ2, τ1, RealRAMState.writeRegN_arrR,
              RealRAMState.writeArrR_arrR_ne_id _ (by decide : (14 : Fin 16) ≠ 15),
              RealRAMState.writeArrR_arrR_ne_idx _ _ hne]
            exact hprev i hlt
          · simp [τ2, τ1])
      obtain ⟨s7, t_cp, he_cp, hC7, _, ht_cp⟩ := hcp
      rcases hC7 with ⟨hcopy7, hAR7, hH14_7, hH15_7, hAN7, hHN7, hRR7, hRN7⟩
      have hc0 : costN (.const 0) = 1 := rfl
      have hc21 : costN (.reg 21) = 1 := rfl
      simp only [evalN, hc0, hc21, Nat.sub_zero] at hcopy7 ht_cp
      let s8 := s7.writeRegN 31 wlen
      let s9 := s8.writeRegR 31 (s6.regR 14)
      have he_n31 : Exec (b := false) (.setN 31 (.reg 21)) s7 s8 2 := by
        have h := Exec.setN (b := false) 31 (.reg 21) s7
        have hv : evalN (.reg 21) s7 = wlen := by rw [evalN, hRN7 21 (by decide)]
        rwa [hv] at h
      have he_r31 : Exec (b := false) (.setR 31 (.reg 14)) s8 s9 2 := by
        have h := Exec.setR (b := false) 31 (.reg 14) s8
        have hv : evalR (.reg 14) s8 = s6.regR 14 := by simp [evalR, s8, hRR7]
        rwa [hv] at h
      have hws_9 :
          List.ofFn (fun i : Fin (s9.regN 31) ↦ mkPt (s9.arrR 14 i.val) (s9.arrR 15 i.val)) =
            ws := by
        rw [← hws5']
        apply List.ext_getElem (by simp [s9, s8, hwlen_eq])
        intro j hj1 _
        simp only [s9, s8, RealRAMState.writeRegR_regN, RealRAMState.writeRegN_regN_self,
          List.length_ofFn, List.getElem_ofFn, Fin.val_cast, RealRAMState.writeRegR_arrR,
          RealRAMState.writeRegN_arrR] at hj1 ⊢
        have hp := hcopy7 j hj1
        rw [hp.1, hp.2]
      have hBest9 : BestPerimInv T k_eff s9 := ⟨by simpa [hws_9] using hws_poly,
        by rw [hws_9]; simp [s9, hper6]⟩
      have hH14_s6 : s6.highR 14 = σ₀.highR 14 := by
        rw [hHR6, (hAR5 14 (by decide) (by decide) (by decide) (by decide)).2,
          (hAR4 14 (by decide) (by decide)).2, hHR3, (hAR2 14 (by decide) (by decide)).2]; rfl
      have hH15_s6 : s6.highR 15 = σ₀.highR 15 := by
        rw [hHR6, (hAR5 15 (by decide) (by decide) (by decide) (by decide)).2,
          (hAR4 15 (by decide) (by decide)).2, hHR3, (hAR2 15 (by decide) (by decide)).2]; rfl
      refine ⟨s9, _, by
          unfold perimEvalEdgeStmt; simp only [seqList_cons_cons, seqList_singleton]
          exact .seq he1 (.seq he_bp (.seq he_pv (.iteTrue hct1 (.seq he_ls (.seq he_ah
            (.seq he_pp (.iteTrue hct2 (.seq he_cp (.seq he_n31 he_r31))))))))),
        hBest9, by simp [s9]; linarith [himp, hR31_6, hR31_3],
        fun _ ↦ by simp [s9, hper6],
        hAN7.trans (hAN6.trans (hAN5.trans (hAN4.trans (hAN3.trans hAN2)))),
        hHN7.trans (hHN6.trans (hHN5.trans (hHN4.trans (hHN3.trans hHN2)))),
        fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
          change s7.arrR id = _ ∧ s7.highR id = _
          rw [(hAR7 id h14 h15).1, (hAR7 id h14 h15).2, hAR6, hHR6,
            (hAR5 id h4 h5 h6 h7).1, (hAR5 id h4 h5 h6 h7).2,
            (hAR4 id h2 h3).1, (hAR4 id h2 h3).2, hAR3, hHR3]
          exact hAR2 id h2 h3,
        by change s7.highR 2 ≤ _; rw [(hAR7 2 (by decide) (by decide)).2]; exact hH2_6,
        by change s7.highR 3 ≤ _; rw [(hAR7 3 (by decide) (by decide)).2]; exact hH3_6,
        by change s7.highR 4 ≤ _; rw [(hAR7 4 (by decide) (by decide)).2]; exact hH4_6,
        by change s7.highR 5 ≤ _; rw [(hAR7 5 (by decide) (by decide)).2]; exact hH5_6,
        by change s7.highR 6 ≤ _; rw [(hAR7 6 (by decide) (by decide)).2]; exact hH6_6,
        by change s7.highR 7 ≤ _; rw [(hAR7 7 (by decide) (by decide)).2]; exact hH7_6,
        by change s7.highR 14 ≤ _; rw [← hH14_s6]; exact hH14_7,
        by change s7.highR 15 ≤ _; rw [← hH15_s6]; exact hH15_7,
        fun reg hle ↦ by
          have h31 : reg ≠ 31 := fun h ↦ by subst h; omega
          have h14 : reg ≠ 14 := fun h ↦ by subst h; omega
          have h15 : reg ≠ 15 := fun h ↦ by subst h; omega
          have h16 : reg ≠ 16 := fun h ↦ by subst h; omega
          have h9 : reg ≠ 9 := fun h ↦ by subst h; omega
          rw [show s9.regR reg = s7.regR reg from RealRAMState.writeRegR_regR_ne _ h31 _,
            hRR7, hRR6 reg h14 h15, hRR5 reg (by omega) (by omega), hRR4 reg h15 h16,
            hRR3 reg (Or.inl (by omega)), hRR2 reg h15]
          exact RealRAMState.writeRegR_regR_ne _ h9 _,
        fun reg hle h11 ↦ by
          have h31 : reg ≠ 31 := fun h ↦ by subst h; omega
          have h23 : reg ≠ 23 := fun h ↦ by subst h; omega
          have h24 : reg ≠ 24 := fun h ↦ by subst h; omega
          have h25 : reg ≠ 25 := fun h ↦ by subst h; omega
          have h26 : reg ≠ 26 := fun h ↦ by subst h; omega
          have h20 : reg ≠ 20 := fun h ↦ by subst h; omega
          have h21 : reg ≠ 21 := fun h ↦ by subst h; omega
          rw [show s9.regN reg = s7.regN reg from RealRAMState.writeRegN_regN_ne _ h31 _,
            hRN7 reg h23, hRN6 reg h23 h24, hRN5 reg h21 (by omega) (by omega) (by omega),
            hRN4 reg h20 h23 h24 h25 h26, hRN3 reg (Or.inl (by omega)),
            hRN2 reg h11 h20 h23 h24 h25]; rfl,
        by omega⟩
    · have hcf2 : evalB (.rlt (.reg 31) (.reg 14)) s6 = false := by simp [evalR, himp]
      have hH14_6 : s6.highR 14 ≤ max (σ₀.highR 14) r := by
        rw [hHR6, (hAR5 14 (by decide) (by decide) (by decide) (by decide)).2,
          (hAR4 14 (by decide) (by decide)).2, hHR3, (hAR2 14 (by decide) (by decide)).2]
        exact le_max_left _ _
      have hH15_6 : s6.highR 15 ≤ max (σ₀.highR 15) r := by
        rw [hHR6, (hAR5 15 (by decide) (by decide) (by decide) (by decide)).2,
          (hAR4 15 (by decide) (by decide)).2, hHR3, (hAR2 15 (by decide) (by decide)).2]
        exact le_max_left _ _
      refine ⟨s6, _, by
          unfold perimEvalEdgeStmt; simp only [seqList_cons_cons, seqList_singleton]
          exact .seq he1 (.seq he_bp (.seq he_pv (.iteTrue hct1 (.seq he_ls (.seq he_ah
            (.seq he_pp (.iteFalse hcf2 (.skip _)))))))),
        hBest6, by rw [hR31_6, hR31_3],
        fun _ ↦ by linarith [hper6],
        hAN6.trans (hAN5.trans (hAN4.trans (hAN3.trans hAN2))),
        hHN6.trans (hHN5.trans (hHN4.trans (hHN3.trans hHN2))),
        fun id h2 h3 h4 h5 h6 h7 _ _ ↦ by
          rw [hAR6, hHR6, (hAR5 id h4 h5 h6 h7).1, (hAR5 id h4 h5 h6 h7).2,
            (hAR4 id h2 h3).1, (hAR4 id h2 h3).2, hAR3, hHR3]
          exact hAR2 id h2 h3,
        hH2_6, hH3_6, hH4_6, hH5_6, hH6_6, hH7_6, hH14_6, hH15_6,
        fun reg hle ↦ by
          have h14 : reg ≠ 14 := fun h ↦ by subst h; omega
          have h15 : reg ≠ 15 := fun h ↦ by subst h; omega
          have h16 : reg ≠ 16 := fun h ↦ by subst h; omega
          have h9 : reg ≠ 9 := fun h ↦ by subst h; omega
          rw [hRR6 reg h14 h15, hRR5 reg (by omega) (by omega), hRR4 reg h15 h16,
            hRR3 reg (Or.inl (by omega)), hRR2 reg h15]
          exact RealRAMState.writeRegR_regR_ne _ h9 _,
        fun reg hle h11 ↦ by
          have h23 : reg ≠ 23 := fun h ↦ by subst h; omega
          have h24 : reg ≠ 24 := fun h ↦ by subst h; omega
          have h25 : reg ≠ 25 := fun h ↦ by subst h; omega
          have h26 : reg ≠ 26 := fun h ↦ by subst h; omega
          have h20 : reg ≠ 20 := fun h ↦ by subst h; omega
          have h21 : reg ≠ 21 := fun h ↦ by subst h; omega
          rw [hRN6 reg h23 h24, hRN5 reg h21 (by omega) (by omega) (by omega),
            hRN4 reg h20 h23 h24 h25 h26, hRN3 reg (Or.inl (by omega)),
            hRN2 reg h11 h20 h23 h24 h25]; rfl,
        by omega⟩
  · have h22_ne : s3.regN 22 ≠ 1 := fun h1 ↦ hvis (hvis3.mp h1)
    have hcf1 : evalB (.neq (.reg 22) (.const 1)) s3 = false := by simp [evalN, h22_ne]
    refine ⟨s3, _, by
        unfold perimEvalEdgeStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .seq he1 (.seq he_bp (.seq he_pv (.iteFalse hcf1 (.skip _)))),
      hBest3, by rw [hR31_3], fun h ↦ (hvis h).elim,
      hAN3.trans hAN2, hHN3.trans hHN2,
      fun id h2 h3 _ _ _ _ _ _ ↦ by rw [hAR3, hHR3]; exact hAR2 id h2 h3,
      hH2_3, hH3_3,
      by rw [hHR3, (hAR2 4 (by decide) (by decide)).2]; exact le_max_left _ _,
      by rw [hHR3, (hAR2 5 (by decide) (by decide)).2]; exact le_max_left _ _,
      by rw [hHR3, (hAR2 6 (by decide) (by decide)).2]; exact le_max_left _ _,
      by rw [hHR3, (hAR2 7 (by decide) (by decide)).2]; exact le_max_left _ _,
      by rw [hHR3, (hAR2 14 (by decide) (by decide)).2]; exact le_max_left _ _,
      by rw [hHR3, (hAR2 15 (by decide) (by decide)).2]; exact le_max_left _ _,
      fun reg hle ↦ by
        have h15 : reg ≠ 15 := fun h ↦ by subst h; omega
        have h9 : reg ≠ 9 := fun h ↦ by subst h; omega
        rw [hRR3 reg (Or.inl (by omega)), hRR2 reg h15]
        exact RealRAMState.writeRegR_regR_ne _ h9 _,
      fun reg hle h11 ↦ by
        have h20 : reg ≠ 20 := fun h ↦ by subst h; omega
        have h23 : reg ≠ 23 := fun h ↦ by subst h; omega
        have h24 : reg ≠ 24 := fun h ↦ by subst h; omega
        have h25 : reg ≠ 25 := fun h ↦ by subst h; omega
        rw [hRN3 reg (Or.inl (by omega)), hRN2 reg h11 h20 h23 h24 h25]; rfl,
      by omega⟩

/-- Exact Hoare rule for `perimEvalBodyStmt`. -/
theorem exec_perimEvalBodyStmt (T : Terrain) (σ₀ : RealRAMState)
    {k_eff M r : ℕ}
    (hST : SegTreeInv T σ₀) (hBest : BestPerimInv T k_eff σ₀)
    (hM_eq : σ₀.regN 4 = M)
    (hr_eq : σ₀.regN 8 = r) (hr_pos : 1 ≤ r) (hr_le : r ≤ k_eff)
    (hR1 : σ₀.regR 1 = T.leftX)
    (hR4 : σ₀.regR 4 = (T.rightX - T.leftX) / (M : ℝ))
    (hR5 : σ₀.regR 5 = terrainHeight T / (M : ℝ))
    (hcomb : (List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val).Pairwise (· < ·)) :
    let idxs := List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val
    let cols := groupCellsByCol M idxs
    let t := peakColIdx cols
    ∃ σ' steps, Exec perimEvalBodyStmt σ₀ σ' steps ∧
      BestPerimInv T k_eff σ' ∧
      σ₀.regR 31 ≤ σ'.regR 31 ∧
      (∀ (e : Fin T.m) (lo hi : ℝ),
        peakFeasibleInterval T M cols t e = some (lo, hi) → lo ≤ hi →
        let pts := buildPerimPoints T M cols t lo
        (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) →
        polyPerimeter (andrewHull (lexSortDedup pts)) ≤ σ'.regR 31) ∧
      (∀ id : Fin 16, id ≠ 6 → id ≠ 7 → id ≠ 8 → id ≠ 9 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 6 ≤ max (σ₀.highN 6) r ∧ σ'.highN 7 ≤ max (σ₀.highN 7) r ∧
      σ'.highN 8 ≤ max (σ₀.highN 8) r ∧ σ'.highN 9 ≤ max (σ₀.highN 9) T.m ∧
      (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
        id ≠ 8 → id ≠ 9 → id ≠ 14 → id ≠ 15 →
        σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 2 ≤ max (σ₀.highR 2) r ∧ σ'.highR 3 ≤ max (σ₀.highR 3) r ∧
      σ'.highR 4 ≤ max (σ₀.highR 4) r ∧ σ'.highR 5 ≤ max (σ₀.highR 5) r ∧
      σ'.highR 6 ≤ max (σ₀.highR 6) r ∧ σ'.highR 7 ≤ max (σ₀.highR 7) r ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) T.m ∧ σ'.highR 9 ≤ max (σ₀.highR 9) T.m ∧
      σ'.highR 14 ≤ max (σ₀.highR 14) r ∧ σ'.highR 15 ≤ max (σ₀.highR 15) r ∧
      (∀ reg : Fin 32, reg.val ≤ 5 → σ'.regR reg = σ₀.regR reg) ∧
      (∀ reg : Fin 32, reg.val ≤ 9 → reg ≠ 7 → σ'.regN reg = σ₀.regN reg) ∧
      steps ≤ (T.m + 1) * ((510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 +
        720 * r + 520) + 150 := by
  intro idxs cols t
  obtain ⟨s1, t_gp, he_gp, hG1, hG1_pos, hG1_le, hcols1, ht1, ht1_lt, hAR1, hHR1, hRR1, hAN1,
    hH6_1, hH7_1, hH8_1, hRN1, ht_gp⟩ := exec_groupAndPeakStmt σ₀ hM_eq hr_eq hr_pos hcomb
  have hG1' : s1.regN 7 = cols.length := hG1
  have hG_le_r : cols.length ≤ r := hG1' ▸ hG1_le
  have hcols1' : (List.ofFn fun j : Fin (s1.regN 7) ↦
      (s1.arrN 6 j.val, s1.arrN 7 j.val, s1.arrN 8 j.val)) = cols := hcols1
  have ht1' : s1.regN 10 = t := ht1
  have hT1 : TerrainLoaded T s1 :=
    ⟨by rw [hRN1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact hST.1.1,
      fun i ↦ by rw [hAR1]; exact hST.1.2.1 i,
      fun i ↦ by rw [hAR1]; exact hST.1.2.2 i⟩
  obtain ⟨s2, t_ps, he_ps, hpi2, hAR2, hH8_2, hH9_2, hAN2, hHN9_2, hRR2, hRN2, ht_ps⟩ :=
    exec_peakSweepStmt T s1 hT1 hG1' ht1' (by rw [← ht1', ← hG1']; exact ht1_lt) hcols1'
      (by rw [hRR1, hR1]) (by rw [hRR1, hR4]) (by rw [hRR1, hR5])
  have hST2 : SegTreeInv T s2 := by
    refine ⟨⟨by rw [hRN2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)]; exact hT1.1,
        fun i ↦ by rw [(hAR2 0 (by decide) (by decide)).1, hAR1]; exact hST.1.2.1 i,
        fun i ↦ by rw [(hAR2 1 (by decide) (by decide)).1, hAR1]; exact hST.1.2.2 i⟩,
      by rw [hRN2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hRN1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hST.2.1,
      by rw [hRN2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hRN1 5 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hST.2.2.1,
      fun lev hlev bk hbk ↦ by
        have h0 := hST.2.2.2 lev hlev bk hbk
        have ha0 : s2.arrR 0 = σ₀.arrR 0 := by rw [(hAR2 0 (by decide) (by decide)).1, hAR1]
        have ha1 : s2.arrR 1 = σ₀.arrR 1 := by rw [(hAR2 1 (by decide) (by decide)).1, hAR1]
        have ha4 : s2.arrN 4 = σ₀.arrN 4 := by
          rw [(hAN2 4 (by decide)).1, (hAN1 4 (by decide) (by decide) (by decide)).1]
        have ha5 : s2.arrN 5 = σ₀.arrN 5 := by
          rw [(hAN2 5 (by decide)).1, (hAN1 5 (by decide) (by decide) (by decide)).1]
        simpa [blockHullInv_iff, ha0, ha1, ha4, ha5] using h0⟩
  have hBest2 : BestPerimInv T k_eff s2 := by
    have h31n : s2.regN 31 = σ₀.regN 31 := by
      rw [hRN2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hRN1 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]
    have h31r : s2.regR 31 = σ₀.regR 31 := by rw [hRR2 31 (by decide), hRR1]
    have h14 : s2.arrR 14 = σ₀.arrR 14 := by rw [(hAR2 14 (by decide) (by decide)).1, hAR1]
    have h15 : s2.arrR 15 = σ₀.arrR 15 := by rw [(hAR2 15 (by decide) (by decide)).1, hAR1]
    simpa [BestPerimInv, h31n, h31r, h14, h15] using hBest
  have hG2 : s2.regN 7 = cols.length := by
    rw [hRN2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hG1']
  have ht2 : s2.regN 10 = t := by
    rw [hRN2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), ht1']
  have hcols2 : (List.ofFn fun j : Fin (s2.regN 7) ↦
      (s2.arrN 6 j.val, s2.arrN 7 j.val, s2.arrN 8 j.val)) = cols := by
    have ha6 := (hAN2 6 (by decide)).1
    have ha7 := (hAN2 7 (by decide)).1
    have ha8 := (hAN2 8 (by decide)).1
    rw [← hcols1']
    apply List.ext_getElem (by simp [hG2, hG1'])
    intro j _ _; simp [ha6, ha7, ha8]
  have hR31_2 : s2.regR 31 = σ₀.regR 31 := by rw [hRR2 31 (by decide), hRR1]
  let B_edge : ℕ := (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 550 * r + 375
  let EdgeInv : ℕ → RealRAMState → Prop := fun e σ ↦
    e ≤ T.m ∧
    SegTreeInv T σ ∧ BestPerimInv T k_eff σ ∧
    σ₀.regR 31 ≤ σ.regR 31 ∧
    σ.regN 7 = cols.length ∧ σ.regN 10 = t ∧
    σ.arrN = s2.arrN ∧ σ.highN = s2.highN ∧
    (∀ id : Fin 16, id ≠ 2 → id ≠ 3 → id ≠ 4 → id ≠ 5 → id ≠ 6 → id ≠ 7 →
      id ≠ 14 → id ≠ 15 → σ.arrR id = s2.arrR id ∧ σ.highR id = s2.highR id) ∧
    σ.highR 2 ≤ max (σ₀.highR 2) r ∧ σ.highR 3 ≤ max (σ₀.highR 3) r ∧
    σ.highR 4 ≤ max (σ₀.highR 4) r ∧ σ.highR 5 ≤ max (σ₀.highR 5) r ∧
    σ.highR 6 ≤ max (σ₀.highR 6) r ∧ σ.highR 7 ≤ max (σ₀.highR 7) r ∧
    σ.highR 14 ≤ max (σ₀.highR 14) r ∧ σ.highR 15 ≤ max (σ₀.highR 15) r ∧
    (∀ reg : Fin 32, reg.val ≤ 5 → σ.regR reg = σ₀.regR reg) ∧
    (∀ reg : Fin 32, reg.val ≤ 9 → reg ≠ 7 → σ.regN reg = σ₀.regN reg) ∧
    ∀ (k : Fin T.m), k.val < e → ∀ (lo hi : ℝ),
      peakFeasibleInterval T M cols t k = some (lo, hi) → lo ≤ hi →
      let pts := buildPerimPoints T M cols t lo
      (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) →
      polyPerimeter (andrewHull (lexSortDedup pts)) ≤ σ.regR 31
  have h2_init : EdgeInv 0 (s2.writeRegN 12 0) :=
    ⟨Nat.zero_le _,
      ⟨⟨by simp [hST2.1.1], hST2.1.2.1, hST2.1.2.2⟩, by simp [hST2.2.1], by simp [hST2.2.2.1],
        hST2.2.2.2⟩,
      by simpa [BestPerimInv] using hBest2, by simp [hR31_2],
      by simp [hG2], by simp [ht2], rfl, rfl,
      fun _ _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩,
      by rw [RealRAMState.writeRegN_highR, (hAR2 2 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 3 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 4 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 5 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 6 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 7 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 14 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      by rw [RealRAMState.writeRegN_highR, (hAR2 15 (by decide) (by decide)).2, hHR1]
         exact le_max_left _ _,
      fun reg hle ↦ by rw [RealRAMState.writeRegN_regR, hRR2 reg (by omega), hRR1],
      fun reg hle h7 ↦ by
        have h12 : reg ≠ 12 := fun h ↦ by subst h; omega
        rw [RealRAMState.writeRegN_regN_ne _ h12,
          hRN2 reg (by intro h; subst h; omega) h12 (by intro h; subst h; omega)
            (by intro h; subst h; omega) (by intro h; subst h; omega)
            (by intro h; subst h; omega) (by intro h; subst h; omega),
          hRN1 reg h7 (by intro h; subst h; omega) (by intro h; subst h; omega)
            (by intro h; subst h; omega) (by intro h; subst h; omega)
            (by intro h; subst h; omega) (by intro h; subst h; omega)
            (by intro h; subst h; omega)],
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  have hloop := exec_forRange (b := false) (r := 12) (lo := .const 0) (hi := .reg 0)
    (body := Stmt.ifThen (.band (.neq (.load 9 (.reg 12)) (.const 1))
        (.rle (.load 8 (.reg 12)) (.load 9 (.reg 12)))) perimEvalEdgeStmt)
    EdgeInv B_edge s2 (by simp [evalN]) (by simp [evalN]) h2_init
    (fun e σ _ he_lt h12 _ hEI ↦ by
      rcases hEI with ⟨_, hSTσ, hBestσ, hmonoσ, hGσ, htσ, hANσ, hHNσ, hARσ, hH2σ, hH3σ, hH4σ,
        hH5σ, hH6σ, hH7σ, hH14σ, hH15σ, hRRσ, hRNσ, hDoneσ⟩
      have he_m : e < T.m := by rw [evalN, hST2.1.1] at he_lt; exact he_lt
      let eF : Fin T.m := ⟨e, he_m⟩
      have hA8σ : σ.arrR 8 = s2.arrR 8 :=
        (hARσ 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).1
      have hA9σ : σ.arrR 9 = s2.arrR 9 :=
        (hARσ 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).1
      have hcb : costB (.band (.neq (.load 9 (.reg 12)) (.const 1))
          (.rle (.load 8 (.reg 12)) (.load 9 (.reg 12)))) = 10 := rfl
      by_cases hfeas : σ.arrN 9 e = 1 ∧ σ.arrR 8 e ≤ σ.arrR 9 e
      · have hct : evalB (.band (.neq (.load 9 (.reg 12)) (.const 1))
            (.rle (.load 8 (.reg 12)) (.load 9 (.reg 12)))) σ = true := by
          simp [evalN, evalR, h12, hfeas.1, hfeas.2]
        have hcolsσ : (List.ofFn fun j : Fin (σ.regN 7) ↦
            (σ.arrN 6 j.val, σ.arrN 7 j.val, σ.arrN 8 j.val)) = cols := by
          rw [← hcols2]; apply List.ext_getElem (by simp [hGσ, hG2])
          intro j _ _; simp [hANσ]
        have hpts_len : (buildPerimPoints T M cols t (σ.arrR 8 e)).length ≤ r := by
          have := buildPerimPoints_length_le_of_groupCellsByCol T M idxs t (σ.arrR 8 e)
          simpa [idxs, cols] using this
        obtain ⟨τ, dt, he_e, hBestτ, hmonoτ, hcovτ, hANτ, hHNτ, hARτ, hH2τ, hH3τ, hH4τ, hH5τ,
          hH6τ, hH7τ, hH14τ, hH15τ, hRRτ, hRNτ, hdt⟩ :=
          exec_perimEvalEdgeStmt T σ (k_eff := k_eff) (M := M) (r := r) (t := t) (cols := cols)
            (e := eF) (xCand := σ.arrR 8 e) hSTσ hBestσ hGσ htσ h12 hcolsσ hG_le_r hr_le
            hpts_len (by rw [hRRσ 1 (by decide), hR1]) (by rw [hRRσ 4 (by decide), hR4])
            (by rw [hRRσ 5 (by decide), hR5]) rfl
        have h0τ : τ.regN 0 = T.m := by rw [hRNτ 0 (by decide) (by decide), hSTσ.1.1]
        have hGτ : τ.regN 7 = cols.length := by rw [hRNτ 7 (by decide) (by decide), hGσ]
        have htτ : τ.regN 10 = t := by rw [hRNτ 10 (by decide) (by decide), htσ]
        refine ⟨τ, _, .iteTrue hct he_e, by rw [hcb]; dsimp only [B_edge]; omega,
          by rw [hRNτ 12 (by decide) (by decide), h12],
          by simp [evalN, h0τ, hST2.1.1], by simp [evalN, h0τ, hST2.1.1],
          ⟨by omega,
            ⟨⟨by simp [h0τ],
                fun i ↦ by
                  rw [RealRAMState.writeRegN_arrR, (hARτ 0 (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)).1]
                  exact hSTσ.1.2.1 i,
                fun i ↦ by
                  rw [RealRAMState.writeRegN_arrR, (hARτ 1 (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)).1]
                  exact hSTσ.1.2.2 i⟩,
              by rw [RealRAMState.writeRegN_regN_ne _ (by decide),
                  hRNτ 2 (by decide) (by decide)]; exact hSTσ.2.1,
              by rw [RealRAMState.writeRegN_regN_ne _ (by decide),
                  hRNτ 5 (by decide) (by decide)]; exact hSTσ.2.2.1,
              fun lev hlev bk hbk ↦ by
                have h0 := hSTσ.2.2.2 lev hlev bk hbk
                have ha0 := (hARτ 0 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)).1
                have ha1 := (hARτ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)).1
                simpa [blockHullInv_iff, ha0, ha1, hANτ] using h0⟩,
            by simpa [BestPerimInv] using hBestτ, hmonoσ.trans hmonoτ,
            by simp [hGτ], by simp [htτ], hANτ.trans hANσ, hHNτ.trans hHNσ,
            fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ by
              rw [RealRAMState.writeRegN_arrR, RealRAMState.writeRegN_highR,
                (hARτ id h2 h3 h4 h5 h6 h7 h14 h15).1, (hARτ id h2 h3 h4 h5 h6 h7 h14 h15).2]
              exact hARσ id h2 h3 h4 h5 h6 h7 h14 h15,
            by rw [RealRAMState.writeRegN_highR]; exact hH2τ.trans (max_le hH2σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]; exact hH3τ.trans (max_le hH3σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]; exact hH4τ.trans (max_le hH4σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]; exact hH5τ.trans (max_le hH5σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]; exact hH6τ.trans (max_le hH6σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]; exact hH7τ.trans (max_le hH7σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]
               exact hH14τ.trans (max_le hH14σ (le_max_right _ _)),
            by rw [RealRAMState.writeRegN_highR]
               exact hH15τ.trans (max_le hH15σ (le_max_right _ _)),
            fun reg hle ↦ by rw [RealRAMState.writeRegN_regR, hRRτ reg (by omega), hRRσ reg hle],
            fun reg hle h7 ↦ by
              have h12' : reg ≠ 12 := fun h ↦ by subst h; omega
              have h11' : reg ≠ 11 := fun h ↦ by subst h; omega
              rw [RealRAMState.writeRegN_regN_ne _ h12', hRNτ reg (by omega) h11',
                hRNσ reg hle h7],
            fun k hk lo hi hpi hle hvis ↦ ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (hDoneσ k hlt lo hi hpi hle hvis).trans hmonoτ
        · have hk_eq : k = eF := Fin.ext heq
          subst hk_eq
          have hm2 := hpi2 eF
          rw [hpi] at hm2
          have h8_lo : σ.arrR 8 e = lo := by rw [hA8σ]; exact hm2.2.1
          rw [← h8_lo] at hvis ⊢
          exact hcovτ hvis
      · have hcf : evalB (.band (.neq (.load 9 (.reg 12)) (.const 1))
            (.rle (.load 8 (.reg 12)) (.load 9 (.reg 12)))) σ = false := by
          simp only [evalB_band, evalB_neq, evalB_rle, evalN, evalR, h12, Bool.and_eq_false_iff]
          by_cases h1 : σ.arrN 9 e = 1
          · right; exact decide_eq_false (fun h2 ↦ hfeas ⟨h1, h2⟩)
          · left; exact decide_eq_false h1
        refine ⟨σ, _, .iteFalse hcf (.skip _), by rw [hcb]; dsimp only [B_edge]; omega,
          h12, by simp [evalN, hSTσ.1.1, hST2.1.1], by simp [evalN, hSTσ.1.1, hST2.1.1],
          ⟨by omega,
            ⟨⟨by simp [hSTσ.1.1], hSTσ.1.2.1, hSTσ.1.2.2⟩, by simp [hSTσ.2.1],
              by simp [hSTσ.2.2.1], hSTσ.2.2.2⟩,
            by simpa [BestPerimInv] using hBestσ, hmonoσ, by simp [hGσ], by simp [htσ],
            hANσ, hHNσ,
            fun id h2 h3 h4 h5 h6 h7 h14 h15 ↦ hARσ id h2 h3 h4 h5 h6 h7 h14 h15,
            hH2σ, hH3σ, hH4σ, hH5σ, hH6σ, hH7σ, hH14σ, hH15σ, hRRσ,
            fun reg hle h7 ↦ by
              have h12' : reg ≠ 12 := fun h ↦ by subst h; omega
              rw [RealRAMState.writeRegN_regN_ne _ h12']; exact hRNσ reg hle h7,
            fun k hk lo hi hpi hle hvis ↦ ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact hDoneσ k hlt lo hi hpi hle hvis
        · have hk_eq : k = eF := Fin.ext heq
          subst hk_eq
          have hm2 := hpi2 eF
          rw [hpi] at hm2
          have h9_1 : σ.arrN 9 e = 1 := by rw [hANσ]; exact hm2.1
          have h8_lo : σ.arrR 8 e = lo := by rw [hA8σ]; exact hm2.2.1
          have h9_hi : σ.arrR 9 e = hi := by rw [hA9σ]; exact hm2.2.2
          exact (hfeas ⟨h9_1, by rw [h8_lo, h9_hi]; exact hle⟩).elim)
  obtain ⟨s3, t_el, he_el, hE3, _, ht_el⟩ := hloop
  rcases hE3 with ⟨_, _, hBest3, hmono3, _, _, hAN3, hHN3, hAR3, hH2_3, hH3_3, hH4_3, hH5_3,
    hH6_3, hH7_3, hH14_3, hH15_3, hRR3, hRN3, hDone3⟩
  have h0_s2 : evalN (.reg 0) s2 = T.m := hST2.1.1
  have hev0 : evalN (.const 0) s2 = 0 := rfl
  have hc0 : costN (.const 0) = 1 := rfl
  have hc_r0 : costN (.reg 0) = 1 := rfl
  simp only [h0_s2, hev0, hc0, hc_r0, Nat.sub_zero] at hDone3 ht_el
  have hH8_3 : s3.highR 8 ≤ max (σ₀.highR 8) T.m := by
    rw [(hAR3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2]
    simpa [hHR1] using hH8_2
  have hH9_3 : s3.highR 9 ≤ max (σ₀.highR 9) T.m := by
    rw [(hAR3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2]
    simpa [hHR1] using hH9_2
  have hHN9_3 : s3.highN 9 ≤ max (σ₀.highN 9) T.m := by
    rw [hHN3]
    have h9_1 := (hAN1 9 (by decide) (by decide) (by decide)).2
    simpa [h9_1] using hHN9_2
  refine ⟨s3, _, by
      unfold perimEvalBodyStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he_gp (.seq he_ps he_el),
    hBest3, hmono3, fun e lo hi hpi hle hvis ↦ hDone3 e e.isLt lo hi hpi hle hvis,
    fun id h6 h7 h8 h9 ↦ by
      rw [hAN3, hHN3, (hAN2 id h9).1, (hAN2 id h9).2]; exact hAN1 id h6 h7 h8,
    by rw [hHN3, (hAN2 6 (by decide)).2]; exact hH6_1,
    by rw [hHN3, (hAN2 7 (by decide)).2]; exact hH7_1,
    by rw [hHN3, (hAN2 8 (by decide)).2]; exact hH8_1,
    hHN9_3,
    fun id h2 h3 h4 h5 h6 h7 h8 h9 h14 h15 ↦ by
      rw [(hAR3 id h2 h3 h4 h5 h6 h7 h14 h15).1, (hAR3 id h2 h3 h4 h5 h6 h7 h14 h15).2,
        (hAR2 id h8 h9).1, (hAR2 id h8 h9).2, hAR1, hHR1]
      exact ⟨rfl, rfl⟩,
    hH2_3, hH3_3, hH4_3, hH5_3, hH6_3, hH7_3, hH8_3, hH9_3, hH14_3, hH15_3,
    hRR3, hRN3, ?_⟩
  have hps_le : (160 * T.m + 80) * cols.length ≤ (160 * T.m + 80) * r :=
    Nat.mul_le_mul_left _ hG_le_r
  have h160 : (160 * T.m + 80) * r = 160 * T.m * r + 80 * r := by ring
  have h_el : T.m * (7 + 1 + B_edge) + 160 * T.m * r + 120 * T.m + 75 * r + 80 * r ≤
      (T.m + 1) * ((510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 +
        720 * r + 520) := by
    have h1 : T.m * (7 + 1 + B_edge) + 160 * T.m * r + 120 * T.m =
        T.m * (B_edge + 160 * r + 128) := by ring
    have h2 : B_edge + 160 * r + 128 ≤
        (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 720 * r + 520 := by
      dsimp only [B_edge]; omega
    have h3 := Nat.mul_le_mul_left T.m h2
    have h4 : 75 * r + 80 * r ≤
        (510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 720 * r + 520 := by omega
    have h5 : (T.m + 1) * ((510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 +
        720 * r + 520) =
        T.m * ((510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 720 * r + 520) +
        ((510 * (Nat.clog 2 (T.m + 1) + 1) ^ 2 + 330) * (r + 1) ^ 2 + 720 * r + 520) := by ring
    omega
  omega

end Papers.arxiv_2206_02396
