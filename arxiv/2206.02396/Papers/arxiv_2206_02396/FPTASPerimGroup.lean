module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimGeom
public import Papers.arxiv_2206_02396.FPTASSegTree
public import Papers.arxiv_2206_02396.FPTASRAM

/-!
# Perimeter FPTAS Column Grouping and Edge Superlevel Initialization (Real-RAM)

This module implements and verifies `groupAndPeakStmt` (`O(r)` forward column grouping and peak
column selection) and `initEdgeIntervalsStmt` (`O(m)` edge superlevel interval initialization),
together with the list/fold recurrence lemmas and `EdgeIntervalMatches` interface.

## Main definitions

* `Papers.arxiv_2206_02396.groupAndPeakStmt`: `O(r)` forward column grouping & peak index scan.
* `Papers.arxiv_2206_02396.initEdgeIntervalsStmt`: `O(m)` edge superlevel interval init.
* `Papers.arxiv_2206_02396.EdgeIntervalMatches`, `intersectLeftOpt`, `intersectRightOpt`.

## Main results

* `Papers.arxiv_2206_02396.exec_groupAndPeakStmt`: exact `O(r)` simulation of `groupCellsByCol`
  and `peakColIdx`.
* `Papers.arxiv_2206_02396.exec_initEdgeIntervalsStmt`: exact `O(m)` edge interval init.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Pure List & Finset Recurrence Lemmas -/

/-- Grouping a nonempty strictly increasing index list yields a nonempty column list whose length
is at most the input length. -/
theorem groupCellsByCol_length_bounds (M : ℕ) (xs : List ℕ) :
    (xs ≠ [] → groupCellsByCol M xs ≠ []) ∧
    (groupCellsByCol M xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨fun h ↦ (h rfl).elim, by simp⟩
  | cons a rest ih =>
    rw [groupCellsByCol_cons]
    dsimp only
    cases h : groupCellsByCol M rest with
    | nil => exact ⟨by simp, by simp⟩
    | cons hd tail =>
      rcases hd with ⟨c', lo', hi'⟩
      have hlen := ih.2
      rw [h] at hlen
      dsimp only
      split_ifs
      · exact ⟨by simp, by simp at hlen ⊢; omega⟩
      · exact ⟨by simp, by simp at hlen ⊢; omega⟩

/-- Forward append characterization of `groupCellsByCol` on nonempty strictly increasing lists. -/
theorem groupCellsByCol_append_singleton (M : ℕ) :
    ∀ {xs : List ℕ} {x : ℕ} {cols : List (ℕ × ℕ × ℕ)} (hne : cols ≠ []),
      xs.Pairwise (· < ·) → (∀ a ∈ xs, a < x) → groupCellsByCol M xs = cols →
      groupCellsByCol M (xs ++ [x]) =
        if (cols.getLast hne).1 = x / M then
          cols.dropLast ++ [((cols.getLast hne).1, (cols.getLast hne).2.1, x % M)]
        else cols ++ [(x / M, x % M, x % M)] := by
  intro xs
  induction xs with
  | nil => intro x cols hne _ _ h; simp only [groupCellsByCol_nil] at h; exact (hne h.symm).elim
  | cons a rest ih =>
    intro x cols hne hpw hlt hcols
    cases rest with
    | nil =>
      have hax : a < x := hlt a (by simp)
      have hc_eq : cols = [(a / M, a % M, a % M)] := by
        simpa [groupCellsByCol_cons] using hcols.symm
      subst hc_eq
      simp only [List.cons_append, List.nil_append, groupCellsByCol_cons, groupCellsByCol_nil,
        List.getLast_singleton, List.dropLast_singleton]
      by_cases hceq : a / M = x / M
      · have hmod_lt : a % M < x % M := by
          have ha := Nat.div_add_mod a M
          have hx := Nat.div_add_mod x M
          rw [hceq] at ha; omega
        simp [hceq, min_eq_left hmod_lt.le, max_eq_right hmod_lt.le]
      · simp [hceq]
    | cons b rest' =>
      have hpw_r : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hlt_r : ∀ u ∈ b :: rest', u < x := fun u hu ↦ hlt u (by simp [hu])
      have hne_r : groupCellsByCol M (b :: rest') ≠ [] :=
        (groupCellsByCol_length_bounds M (b :: rest')).1 (List.cons_ne_nil _ _)
      cases hr : groupCellsByCol M (b :: rest') with
      | nil => exact (hne_r hr).elim
      | cons hd tail =>
        rcases hd with ⟨c', lo', hi'⟩
        have hih := ih (List.cons_ne_nil (c', lo', hi') tail) hpw_r hlt_r hr
        have hax : a < x := hlt a (by simp)
        have hc_eq : cols =
            if a / M = c' then (c', min (a % M) lo', max (a % M) hi') :: tail
            else (a / M, a % M, a % M) :: (c', lo', hi') :: tail := by
          rw [← hcols]
          change (match groupCellsByCol M (b :: rest') with
            | [] => [(a / M, a % M, a % M)]
            | (c'', lo'', hi'') :: tail'' =>
              if a / M = c'' then (c'', min (a % M) lo'', max (a % M) hi'') :: tail''
              else (a / M, a % M, a % M) :: (c'', lo'', hi'') :: tail'') = _
          rw [hr]
        have hdef2 : groupCellsByCol M ((a :: b :: rest') ++ [x]) =
            match groupCellsByCol M ((b :: rest') ++ [x]) with
            | [] => [(a / M, a % M, a % M)]
            | (c'', lo'', hi'') :: tail'' =>
              if a / M = c'' then (c'', min (a % M) lo'', max (a % M) hi'') :: tail''
              else (a / M, a % M, a % M) :: (c'', lo'', hi'') :: tail'' := rfl
        cases tail with
        | nil =>
          simp only [List.getLast_singleton, List.dropLast_singleton, List.nil_append] at hih
          by_cases h1 : a / M = c'
          · simp only [h1, ↓reduceIte] at hc_eq; subst hc_eq
            rw [hdef2, hih]
            by_cases h2 : c' = x / M
            · have hax_mod : a % M < x % M := by
                have ha := Nat.div_add_mod a M
                have hx := Nat.div_add_mod x M
                rw [h1, h2] at ha; omega
              simp [h1, h2, max_eq_right hax_mod.le]
            · simp [h1, h2]
          · simp only [h1, ↓reduceIte] at hc_eq; subst hc_eq
            rw [hdef2, hih]
            by_cases h2 : c' = x / M
            · rw [← h2]; simp [h1]
            · simp [h1, h2]
        | cons hd2 tail2 =>
          have hne_t : hd2 :: tail2 ≠ [] := List.cons_ne_nil _ _
          have hgl : ((c', lo', hi') :: hd2 :: tail2).getLast (List.cons_ne_nil _ _) =
              (hd2 :: tail2).getLast hne_t := List.getLast_cons hne_t
          have hdl : ((c', lo', hi') :: hd2 :: tail2).dropLast =
              (c', lo', hi') :: (hd2 :: tail2).dropLast := List.dropLast_cons_of_ne_nil hne_t
          rw [hgl, hdl] at hih
          by_cases h1 : a / M = c'
          · simp only [h1, ↓reduceIte] at hc_eq; subst hc_eq
            rw [hdef2, hih]
            by_cases h2 : ((hd2 :: tail2).getLast hne_t).1 = x / M
            · simp only [h2, ↓reduceIte, List.cons_append, h1, List.getLast_cons hne_t,
                List.dropLast_cons_of_ne_nil hne_t]
            · simp only [h2, ↓reduceIte, List.cons_append, h1, List.getLast_cons hne_t]
          · simp only [h1, ↓reduceIte] at hc_eq; subst hc_eq
            rw [hdef2, hih]
            have hne_c : (c', lo', hi') :: hd2 :: tail2 ≠ [] := List.cons_ne_nil _ _
            by_cases h2 : ((hd2 :: tail2).getLast hne_t).1 = x / M
            · simp only [h2, ↓reduceIte, List.cons_append, h1, List.getLast_cons hne_c,
                List.getLast_cons hne_t, List.dropLast_cons_of_ne_nil hne_c,
                List.dropLast_cons_of_ne_nil hne_t]
            · simp only [h2, ↓reduceIte, List.cons_append, h1, List.getLast_cons hne_c,
                List.getLast_cons hne_t]

/-- `peakColIdx` is strictly less than `cols.length` for any nonempty `cols`. -/
theorem peakColIdx_lt_length {cols : List (ℕ × ℕ × ℕ)} (hne : cols ≠ []) :
    peakColIdx cols < cols.length := by
  have hgo : ∀ (l : List (ℕ × ℕ × ℕ)) (i bestI bestHi : ℕ),
      bestI < i → peakColIdxGo i bestI bestHi l < i + l.length := by
    intro l
    induction l with
    | nil => intro i bestI bestHi hlt; simp; omega
    | cons x rest ih =>
      intro i bestI bestHi hlt
      rcases x with ⟨c, lo, hi⟩
      rw [peakColIdxGo_cons]
      split_ifs
      · exact (ih (i + 1) i hi (by omega)).trans_le (by simp; omega)
      · exact (ih (i + 1) bestI bestHi (by omega)).trans_le (by simp; omega)
  cases cols with
  | nil => exact (hne rfl).elim
  | cons hd rest =>
    rcases hd with ⟨c, lo, hi⟩
    rw [peakColIdx_cons]
    exact (hgo rest 1 0 hi (by omega)).trans_le (by simp; omega)

/-- Stepping `peakColIdxGo` across `pre ++ suf`. -/
private theorem peakColIdxGo_append (i bestI bestHi : ℕ) :
    ∀ (pre suf : List (ℕ × ℕ × ℕ)),
      peakColIdxGo i bestI bestHi (pre ++ suf) =
        let res := pre.foldl
          (fun (st : ℕ × ℕ × ℕ) (e : ℕ × ℕ × ℕ) ↦
            if st.2.2 < e.2.2 then (st.1 + 1, st.1, e.2.2) else (st.1 + 1, st.2.1, st.2.2))
          (i, bestI, bestHi)
        peakColIdxGo res.1 res.2.1 res.2.2 suf := by
  intro pre
  induction pre generalizing i bestI bestHi with
  | nil => intro suf; simp
  | cons hd rest ih =>
    intro suf
    rcases hd with ⟨c, lo, hi⟩
    simp only [List.cons_append, peakColIdxGo_cons, List.foldl_cons]
    split_ifs <;> exact ih _ _ _ suf

/-- Stepping `peakFoldCols` across `pre ++ [entry]`. -/
theorem peakFoldCols_append_singleton (T : Terrain) (t : ℕ) (e : Fin T.m)
    (Δx Δy yTop : ℝ) :
    ∀ (pre : List (ℕ × ℕ × ℕ)) (entry : ℕ × ℕ × ℕ) (j : ℕ) (cur : Option (ℝ × ℝ)),
      peakFoldCols T t e Δx Δy yTop j cur (pre ++ [entry]) =
        peakFoldCols T t e Δx Δy yTop (j + pre.length)
          (peakFoldCols T t e Δx Δy yTop j cur pre) [entry] := by
  have hnone : ∀ l k, peakFoldCols T t e Δx Δy yTop k none l = none := by
    intro l; cases l <;> intro k <;> simp
  intro pre
  induction pre with
  | nil => intro entry j cur; simp
  | cons hd rest ih =>
    intro entry j cur
    rcases hd with ⟨c, lo, hi⟩
    have hcons : ∀ (l : List (ℕ × ℕ × ℕ)),
        peakFoldCols T t e Δx Δy yTop j cur ((c, lo, hi) :: l) =
          match cur with
          | none => none
          | some (loB, hiB) =>
            if j < t then
              match leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx)
                  ((hi : ℝ) * Δy) yTop e with
              | none => none
              | some bLo => peakFoldCols T t e Δx Δy yTop (j + 1) (some (max loB bLo, hiB)) l
            else if t < j then
              match rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
              | none => none
              | some bHi => peakFoldCols T t e Δx Δy yTop (j + 1) (some (loB, min hiB bHi)) l
            else peakFoldCols T t e Δx Δy yTop (j + 1) (some (loB, hiB)) l := fun _ ↦ rfl
    simp only [List.cons_append, List.length_cons]
    rw [hcons (rest ++ [entry]), hcons rest]
    cases cur with
    | none => simp [hnone]
    | some p =>
      rcases p with ⟨loB, hiB⟩
      dsimp only
      split_ifs with hlt hgt
      · cases leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => simp [hnone]
        | some bLo =>
          dsimp only
          rw [ih entry (j + 1) (some (max loB bLo, hiB))]
          congr 1; omega
      · cases rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => simp [hnone]
        | some bHi =>
          dsimp only
          rw [ih entry (j + 1) (some (loB, min hiB bHi))]
          congr 1; omega
      · rw [ih entry (j + 1) (some (loB, hiB))]
        congr 1; omega

/-! ## Section 2: `O(r)` Forward Column Grouping & Peak Column Selection (`groupAndPeakStmt`) -/

/-- Forward `O(r)` grouping of strictly increasing `arrN 3[0..regN 8 - 1]` (`1 ≤ r`) into
`(arrN 6, arrN 7, arrN 8)[0..regN 7 - 1]` and peak column index `regN 10 = peakColIdx cols`.
Touches ONLY `arrN 6, 7, 8`, `regN 7, 10, 11, 23..27`. -/
@[expose] def groupAndPeakStmt : Stmt false :=
  seqList [
    .setN 23 (.load 3 (.const 0)),
    .storeN 6 (.const 0) (.div (.reg 23) (.reg 4)),
    .storeN 7 (.const 0) (.mod (.reg 23) (.reg 4)),
    .storeN 8 (.const 0) (.mod (.reg 23) (.reg 4)),
    .setN 7 (.const 1),
    Stmt.forRange 24 (.const 1) (.reg 8) (seqList [
      .setN 23 (.load 3 (.reg 24)),
      .setN 25 (.div (.reg 23) (.reg 4)),
      .setN 26 (.mod (.reg 23) (.reg 4)),
      .setN 27 (.sub (.reg 7) (.const 1)),
      .ite (.neq (.reg 25) (.load 6 (.reg 27)))
        (.storeN 8 (.reg 27) (.reg 26))
        (seqList [
          .storeN 6 (.reg 7) (.reg 25),
          .storeN 7 (.reg 7) (.reg 26),
          .storeN 8 (.reg 7) (.reg 26),
          .setN 7 (.add (.reg 7) (.const 1))
        ])
    ]),
    .setN 10 (.const 0),
    .setN 11 (.load 8 (.const 0)),
    Stmt.forRange 24 (.const 1) (.reg 7) (
      Stmt.ifThen (.nlt (.reg 11) (.load 8 (.reg 24))) (seqList [
        .setN 10 (.reg 24),
        .setN 11 (.load 8 (.reg 24))
      ])
    )
  ]

/-- Exact Hoare rule for `groupAndPeakStmt`. -/
theorem exec_groupAndPeakStmt (σ₀ : RealRAMState) {M r : ℕ}
    (hM_eq : σ₀.regN 4 = M)
    (hr_eq : σ₀.regN 8 = r) (hr_pos : 1 ≤ r)
    (hpw : (List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val).Pairwise (· < ·)) :
    let idxs := List.ofFn fun i : Fin r ↦ σ₀.arrN 3 i.val
    let cols := groupCellsByCol M idxs
    ∃ σ' steps, Exec groupAndPeakStmt σ₀ σ' steps ∧
      σ'.regN 7 = cols.length ∧
      1 ≤ σ'.regN 7 ∧ σ'.regN 7 ≤ r ∧
      (List.ofFn fun j : Fin (σ'.regN 7) ↦
        (σ'.arrN 6 j.val, σ'.arrN 7 j.val, σ'.arrN 8 j.val)) = cols ∧
      σ'.regN 10 = peakColIdx cols ∧
      σ'.regN 10 < σ'.regN 7 ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧ σ'.regR = σ₀.regR ∧
      (∀ id : Fin 16, id ≠ 6 → id ≠ 7 → id ≠ 8 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 6 ≤ max (σ₀.highN 6) r ∧
      σ'.highN 7 ≤ max (σ₀.highN 7) r ∧
      σ'.highN 8 ≤ max (σ₀.highN 8) r ∧
      (∀ reg : Fin 32, reg ≠ 7 → reg ≠ 10 → reg ≠ 11 →
        reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → reg ≠ 26 → reg ≠ 27 → σ'.regN reg = σ₀.regN reg) ∧
      steps ≤ 75 * r + 60 := by
  intro idxs cols
  let readCols : RealRAMState → List (ℕ × ℕ × ℕ) := fun σ ↦
    List.ofFn fun j : Fin (σ.regN 7) ↦ (σ.arrN 6 j.val, σ.arrN 7 j.val, σ.arrN 8 j.val)
  let s1 := σ₀.writeRegN 23 (σ₀.arrN 3 0)
  let s2 := s1.writeArrN 6 0 (σ₀.arrN 3 0 / M)
  let s3 := s2.writeArrN 7 0 (σ₀.arrN 3 0 % M)
  let s4 := s3.writeArrN 8 0 (σ₀.arrN 3 0 % M)
  let s5 := s4.writeRegN 7 1
  have he1 : Exec (b := false) (.setN 23 (.load 3 (.const 0))) σ₀ s1 3 := .setN _ _ _
  have he2 : Exec (b := false) (.storeN 6 (.const 0) (.div (.reg 23) (.reg 4))) s1 s2 5 := by
    have h := Exec.storeN (b := false) 6 (.const 0) (.div (.reg 23) (.reg 4)) s1
    have hv : evalN (.div (.reg 23) (.reg 4)) s1 = σ₀.arrN 3 0 / M := by
      simp [evalN, s1, hM_eq]
    rwa [hv] at h
  have he3 : Exec (b := false) (.storeN 7 (.const 0) (.mod (.reg 23) (.reg 4))) s2 s3 5 := by
    have h := Exec.storeN (b := false) 7 (.const 0) (.mod (.reg 23) (.reg 4)) s2
    have hv : evalN (.mod (.reg 23) (.reg 4)) s2 = σ₀.arrN 3 0 % M := by
      simp [evalN, s2, s1, hM_eq]
    rwa [hv] at h
  have he4 : Exec (b := false) (.storeN 8 (.const 0) (.mod (.reg 23) (.reg 4))) s3 s4 5 := by
    have h := Exec.storeN (b := false) 8 (.const 0) (.mod (.reg 23) (.reg 4)) s3
    have hv : evalN (.mod (.reg 23) (.reg 4)) s3 = σ₀.arrN 3 0 % M := by
      simp [evalN, s3, s2, s1, hM_eq]
    rwa [hv] at h
  have he5 : Exec (b := false) (.setN 7 (.const 1)) s4 s5 2 := .setN _ _ _
  -- Grouping loop `i = 1..r-1`:
  let GrpInv : ℕ → RealRAMState → Prop := fun i σ ↦
    i ≤ r ∧
    1 ≤ σ.regN 7 ∧ σ.regN 7 ≤ i ∧
    readCols σ = groupCellsByCol M (idxs.take i) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.regR = σ₀.regR ∧
    (∀ id : Fin 16, id ≠ 6 → id ≠ 7 → id ≠ 8 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 6 ≤ max (σ₀.highN 6) i ∧
    σ.highN 7 ≤ max (σ₀.highN 7) i ∧
    σ.highN 8 ≤ max (σ₀.highN 8) i ∧
    (∀ reg : Fin 32, reg ≠ 7 → reg ≠ 23 → reg ≠ 24 → reg ≠ 25 → reg ≠ 26 → reg ≠ 27 →
      σ.regN reg = σ₀.regN reg)
  have h5_init : GrpInv 1 (s5.writeRegN 24 1) := by
    have htake1 : idxs.take 1 = [σ₀.arrN 3 0] := by
      apply List.ext_getElem (by simp [idxs]; omega)
      intro j hj1 hj2
      have hj0 : j = 0 := by simp at hj2; omega
      subst hj0; simp [idxs]
    refine ⟨hr_pos, by simp [s5], by simp [s5], ?_, rfl, rfl, rfl,
      fun id h6 h7 h8 ↦ by
        simp [s5, s4, s3, s2, s1, h6, h7, h8],
      by simp [s5, s4, s3, s2, s1], by simp [s5, s4, s3, s2, s1],
      by simp [s5, s4, s3, s2, s1],
      fun reg h7 h23 h24 _ _ _ ↦ by
        simp [s5, s4, s3, s2, s1, h7, h23, h24]⟩
    rw [htake1]
    simp only [readCols, groupCellsByCol_nil, groupCellsByCol_cons]
    apply List.ext_getElem (by simp [s5])
    intro j hj1 hj2
    have hj0 : j = 0 := by simp at hj2; omega
    subst hj0
    simp [s5, s4, s3, s2, s1]
  have hgrp := exec_forRange (b := false) (r := 24) (lo := .const 1) (hi := .reg 8)
    (body := seqList [
      .setN 23 (.load 3 (.reg 24)),
      .setN 25 (.div (.reg 23) (.reg 4)),
      .setN 26 (.mod (.reg 23) (.reg 4)),
      .setN 27 (.sub (.reg 7) (.const 1)),
      .ite (.neq (.reg 25) (.load 6 (.reg 27)))
        (.storeN 8 (.reg 27) (.reg 26))
        (seqList [
          .storeN 6 (.reg 7) (.reg 25),
          .storeN 7 (.reg 7) (.reg 26),
          .storeN 8 (.reg 7) (.reg 26),
          .setN 7 (.add (.reg 7) (.const 1))
        ])
    ]) GrpInv 38 s5
    (by simpa [evalN, s5, s4, s3, s2, s1, hr_eq] using hr_pos)
    (by simp [evalN]) h5_init
    (fun i σ hi_lo hi_lt h24 _ hGI ↦ by
      rcases hGI with ⟨hi_le, hG1, hGle, hrc, hAR, hHR, hRR, hAN, hH6, hH7, hH8, hRN⟩
      have hi_r : i < r := by
        rw [evalN] at hi_lt
        have : s5.regN 8 = r := by simp [s5, s4, s3, s2, s1, hr_eq]
        omega
      have hi_pos : 1 ≤ i := by simpa [evalN] using hi_lo
      have h4σ : σ.regN 4 = M := by
        rw [hRN 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hM_eq]
      have h8σ : σ.regN 8 = r := by
        rw [hRN 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr_eq]
      have hA3 : σ.arrN 3 = σ₀.arrN 3 := (hAN 3 (by decide) (by decide) (by decide)).1
      set x := σ₀.arrN 3 i
      set c := x / M
      set row := x % M
      set G := σ.regN 7
      let τ1 := σ.writeRegN 23 x
      let τ2 := τ1.writeRegN 25 c
      let τ3 := τ2.writeRegN 26 row
      let τ4 := τ3.writeRegN 27 (G - 1)
      have he_1 : Exec (b := false) (.setN 23 (.load 3 (.reg 24))) σ τ1 3 := by
        have h := Exec.setN (b := false) 23 (.load 3 (.reg 24)) σ
        have hv : evalN (.load 3 (.reg 24)) σ = x := by simp [evalN, h24, hA3, x]
        rwa [hv] at h
      have he_2 : Exec (b := false) (.setN 25 (.div (.reg 23) (.reg 4))) τ1 τ2 4 := by
        have h := Exec.setN (b := false) 25 (.div (.reg 23) (.reg 4)) τ1
        have hv : evalN (.div (.reg 23) (.reg 4)) τ1 = c := by simp [evalN, τ1, h4σ, c]
        rwa [hv] at h
      have he_3 : Exec (b := false) (.setN 26 (.mod (.reg 23) (.reg 4))) τ2 τ3 4 := by
        have h := Exec.setN (b := false) 26 (.mod (.reg 23) (.reg 4)) τ2
        have hv : evalN (.mod (.reg 23) (.reg 4)) τ2 = row := by simp [evalN, τ2, τ1, h4σ, row]
        rwa [hv] at h
      have he_4 : Exec (b := false) (.setN 27 (.sub (.reg 7) (.const 1))) τ3 τ4 4 := by
        have h := Exec.setN (b := false) 27 (.sub (.reg 7) (.const 1)) τ3
        have hv : evalN (.sub (.reg 7) (.const 1)) τ3 = G - 1 := by simp [evalN, τ3, τ2, τ1, G]
        rwa [hv] at h
      have htake_succ : idxs.take (i + 1) = idxs.take i ++ [x] := by
        rw [List.take_succ_eq_append_getElem (by simp [idxs]; omega)]
        simp [idxs, x]
      have hpw_take : (idxs.take i).Pairwise (· < ·) := hpw.take
      have hlt_take : ∀ a ∈ idxs.take i, a < x := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        simp only [List.length_take] at hj
        have hj_lt : j < i := by omega
        have hget : (idxs.take i)[j] = idxs[j]'(by simp [idxs]; omega) := List.getElem_take
        rw [hget]
        have := List.pairwise_iff_getElem.mp hpw j i (by simp; omega)
          (by simp; omega) hj_lt
        simpa [idxs, x] using this
      have hne_prev : groupCellsByCol M (idxs.take i) ≠ [] := by
        refine (groupCellsByCol_length_bounds M (idxs.take i)).1 ?_
        intro heq
        have := congrArg List.length heq
        simp [idxs] at this; omega
      cases hprev : groupCellsByCol M (idxs.take i) with
      | nil => exact (hne_prev hprev).elim
      | cons ch ct =>
        have happ := groupCellsByCol_append_singleton M
          (List.cons_ne_nil ch ct) hpw_take hlt_take hprev
        rw [hprev] at hrc
        have hlen_c : (ch :: ct).length = G := by
          have := congrArg List.length hrc.symm; simpa [readCols, G] using this
        have hgl_eq : (ch :: ct).getLast (List.cons_ne_nil _ _) =
            (σ.arrN 6 (G - 1), σ.arrN 7 (G - 1), σ.arrN 8 (G - 1)) := by
          rw [List.getLast_eq_getElem]
          have hidx : (ch :: ct).length - 1 < (ch :: ct).length := by omega
          have hidx' : G - 1 < (readCols σ).length := by simp [readCols, G]; omega
          have := congrArg (fun l ↦ l[G - 1]?) hrc
          simp only [List.getElem?_eq_getElem hidx', readCols, List.getElem_ofFn,
            List.getElem?_eq_getElem (by omega : G - 1 < (ch :: ct).length)] at this
          have h1 := Option.some.inj this
          simpa [hlen_c] using h1.symm
        by_cases hceq : c = σ.arrN 6 (G - 1)
        · -- Same column: overwrite `arrN 8[G - 1] := row`!
          have hct : evalB (.neq (.reg 25) (.load 6 (.reg 27))) τ4 = true := by
            simp [evalN, τ4, τ3, τ2, τ1, hceq]
          let τ5 := τ4.writeArrN 8 (G - 1) row
          have he_5 : Exec (b := false) (.storeN 8 (.reg 27) (.reg 26)) τ4 τ5 3 := by
            have h := Exec.storeN (b := false) 8 (.reg 27) (.reg 26) τ4
            have h1 : evalN (.reg 27) τ4 = G - 1 := by simp [evalN, τ4]
            have h2 : evalN (.reg 26) τ4 = row := by simp [evalN, τ4, τ3]
            rwa [h1, h2] at h
          have hc_eq : costB (.neq (.reg 25) (.load 6 (.reg 27))) = 4 := rfl
          refine ⟨τ5, _, .seq he_1 (.seq he_2 (.seq he_3 (.seq he_4 (.iteTrue hct he_5)))),
            by rw [hc_eq]; omega,
            by simp [τ5, τ4, τ3, τ2, τ1, h24],
            by simp [evalN, τ5, τ4, τ3, τ2, τ1, h8σ, s5, s4, s3, s2, s1, hr_eq],
            by simp [evalN, τ5, τ4, τ3, τ2, τ1, h8σ, s5, s4, s3, s2, s1, hr_eq],
            ⟨by omega, by simp [τ5, τ4, τ3, τ2, τ1]; omega, by simp [τ5, τ4, τ3, τ2, τ1]; omega,
              ?_, hAR, hHR, hRR,
              fun id h6 h7 h8 ↦ by
                simp only [τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrN,
                  RealRAMState.writeRegN_highN, RealRAMState.writeArrN_arrN_ne_id _ h8,
                  RealRAMState.writeArrN_highN_ne _ h8]
                exact hAN id h6 h7 h8,
              by simp only [τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_ne _ (by decide : (6 : Fin 16) ≠ 8)]; omega,
              by simp only [τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_ne _ (by decide : (7 : Fin 16) ≠ 8)]; omega,
              by simp only [τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_self]; omega,
              fun reg h7 h23 h24 h25 h26 h27 ↦ by
                simp only [τ5, τ4, τ3, τ2, τ1, RealRAMState.writeArrN_regN,
                  RealRAMState.writeRegN_regN_ne _ h24, RealRAMState.writeRegN_regN_ne _ h27,
                  RealRAMState.writeRegN_regN_ne _ h26, RealRAMState.writeRegN_regN_ne _ h25,
                  RealRAMState.writeRegN_regN_ne _ h23]
                exact hRN reg h7 h23 h24 h25 h26 h27⟩⟩
          rw [htake_succ, happ, hgl_eq]
          simp only [show x / M = c from rfl, hceq.symm, ↓reduceIte]
          apply List.ext_getElem (by simp [readCols, τ5, τ4, τ3, τ2, τ1, hlen_c, G]; omega)
          intro j hj1 hj2
          simp only [readCols, List.getElem_ofFn, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrN,
            RealRAMState.writeArrN_arrN_ne_id _ (by decide : (6 : Fin 16) ≠ 8),
            RealRAMState.writeArrN_arrN_ne_id _ (by decide : (7 : Fin 16) ≠ 8)]
          by_cases hlast : j = G - 1
          · subst hlast
            rw [RealRAMState.writeArrN_arrN_self, List.getElem_append_right (by simp [hlen_c])]
            simp [hlen_c, hceq, row]
          · have hj_lt : j < (ch :: ct).dropLast.length := by
              simp only [List.length_dropLast, hlen_c]
              simp only [readCols, List.length_ofFn, τ5, τ4, τ3, τ2, τ1,
                RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 24),
                RealRAMState.writeArrN_regN,
                RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 27),
                RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 26),
                RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 25),
                RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 23)] at hj1
              omega
            rw [RealRAMState.writeArrN_arrN_ne_idx _ _ hlast,
              List.getElem_append_left hj_lt, List.getElem_dropLast]
            have hj_G : j < G := by simp [hlen_c] at hj_lt; omega
            have hget : (readCols σ)[j]'(by simp [readCols]; omega) =
                (ch :: ct)[j]'(by omega) := by
              have hq := congrArg (fun l ↦ l[j]?) hrc
              rw [List.getElem?_eq_getElem (by simp [readCols]; omega),
                List.getElem?_eq_getElem (by omega)] at hq
              exact Option.some.inj hq
            simpa [readCols, τ4, τ3, τ2, τ1] using hget
        · -- New column: append `(c, row, row)` at index `G` and increment `regN 7`:
          have hcf : evalB (.neq (.reg 25) (.load 6 (.reg 27))) τ4 = false := by
            simp [evalN, τ4, τ3, τ2, τ1, hceq]
          let τ5 := τ4.writeArrN 6 G c
          let τ6 := τ5.writeArrN 7 G row
          let τ7 := τ6.writeArrN 8 G row
          let τ8 := τ7.writeRegN 7 (G + 1)
          have he_5 : Exec (b := false) (.storeN 6 (.reg 7) (.reg 25)) τ4 τ5 3 := by
            have h := Exec.storeN (b := false) 6 (.reg 7) (.reg 25) τ4
            have h1 : evalN (.reg 7) τ4 = G := by simp [evalN, τ4, τ3, τ2, τ1, G]
            have h2 : evalN (.reg 25) τ4 = c := by simp [evalN, τ4, τ3, τ2]
            rwa [h1, h2] at h
          have he_6 : Exec (b := false) (.storeN 7 (.reg 7) (.reg 26)) τ5 τ6 3 := by
            have h := Exec.storeN (b := false) 7 (.reg 7) (.reg 26) τ5
            have h1 : evalN (.reg 7) τ5 = G := by simp [evalN, τ5, τ4, τ3, τ2, τ1, G]
            have h2 : evalN (.reg 26) τ5 = row := by simp [evalN, τ5, τ4, τ3]
            rwa [h1, h2] at h
          have he_7 : Exec (b := false) (.storeN 8 (.reg 7) (.reg 26)) τ6 τ7 3 := by
            have h := Exec.storeN (b := false) 8 (.reg 7) (.reg 26) τ6
            have h1 : evalN (.reg 7) τ6 = G := by simp [evalN, τ6, τ5, τ4, τ3, τ2, τ1, G]
            have h2 : evalN (.reg 26) τ6 = row := by simp [evalN, τ6, τ5, τ4, τ3]
            rwa [h1, h2] at h
          have he_8 : Exec (b := false) (.setN 7 (.add (.reg 7) (.const 1))) τ7 τ8 4 := by
            have h := Exec.setN (b := false) 7 (.add (.reg 7) (.const 1)) τ7
            have h1 : evalN (.add (.reg 7) (.const 1)) τ7 = G + 1 := by
              simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, τ1, G]
            rwa [h1] at h
          have hc_eq : costB (.neq (.reg 25) (.load 6 (.reg 27))) = 4 := rfl
          refine ⟨τ8, _,
            .seq he_1 (.seq he_2 (.seq he_3 (.seq he_4
              (.iteFalse hcf (.seq he_5 (.seq he_6 (.seq he_7 he_8))))))),
            by rw [hc_eq]; omega,
            by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h24],
            by simp [evalN, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h8σ, s5, s4, s3, s2, s1, hr_eq],
            by simp [evalN, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h8σ, s5, s4, s3, s2, s1, hr_eq],
            ⟨by omega, by simp [τ8], by simp [τ8]; omega,
              ?_, hAR, hHR, hRR,
              fun id h6 h7 h8 ↦ by
                simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrN,
                  RealRAMState.writeRegN_highN,
                  RealRAMState.writeArrN_arrN_ne_id _ h8, RealRAMState.writeArrN_highN_ne _ h8,
                  RealRAMState.writeArrN_arrN_ne_id _ h7, RealRAMState.writeArrN_highN_ne _ h7,
                  RealRAMState.writeArrN_arrN_ne_id _ h6, RealRAMState.writeArrN_highN_ne _ h6]
                exact hAN id h6 h7 h8,
              by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_ne _ (by decide : (6 : Fin 16) ≠ 8),
                RealRAMState.writeArrN_highN_ne _ (by decide : (6 : Fin 16) ≠ 7),
                RealRAMState.writeArrN_highN_self]; omega,
              by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_ne _ (by decide : (7 : Fin 16) ≠ 8),
                RealRAMState.writeArrN_highN_self,
                RealRAMState.writeArrN_highN_ne _ (by decide : (7 : Fin 16) ≠ 6)]; omega,
              by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
                RealRAMState.writeArrN_highN_self,
                RealRAMState.writeArrN_highN_ne _ (by decide : (8 : Fin 16) ≠ 7),
                RealRAMState.writeArrN_highN_ne _ (by decide : (8 : Fin 16) ≠ 6)]; omega,
              fun reg h7 h23 h24 h25 h26 h27 ↦ by
                simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeArrN_regN,
                  RealRAMState.writeRegN_regN_ne _ h24, RealRAMState.writeRegN_regN_ne _ h7,
                  RealRAMState.writeRegN_regN_ne _ h27, RealRAMState.writeRegN_regN_ne _ h26,
                  RealRAMState.writeRegN_regN_ne _ h25, RealRAMState.writeRegN_regN_ne _ h23]
                exact hRN reg h7 h23 h24 h25 h26 h27⟩⟩
          rw [htake_succ, happ, hgl_eq]
          have hne_c : ¬ σ.arrN 6 (G - 1) = c := fun h ↦ hceq h.symm
          simp only [show x / M = c from rfl, hne_c, ↓reduceIte]
          apply List.ext_getElem (by
            simp only [readCols, List.length_ofFn, τ8,
              RealRAMState.writeRegN_regN_ne _ (by decide : (7 : Fin 32) ≠ 24),
              RealRAMState.writeRegN_regN_self, List.length_append, List.length_singleton, hlen_c])
          intro j hj1 hj2
          simp only [readCols, List.getElem_ofFn, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1,
            RealRAMState.writeRegN_arrN,
            RealRAMState.writeArrN_arrN_ne_id _ (by decide : (6 : Fin 16) ≠ 8),
            RealRAMState.writeArrN_arrN_ne_id _ (by decide : (6 : Fin 16) ≠ 7),
            RealRAMState.writeArrN_arrN_ne_id _ (by decide : (7 : Fin 16) ≠ 8)]
          by_cases hlast : j = G
          · subst hlast
            rw [RealRAMState.writeArrN_arrN_self, RealRAMState.writeArrN_arrN_self,
              RealRAMState.writeArrN_arrN_self, List.getElem_append_right (by omega)]
            simp [hlen_c, c, row]
          · have hj_lt : j < G := by
              simp only [readCols, List.length_ofFn, τ8, RealRAMState.writeRegN_regN_ne _
                (by decide : (7 : Fin 32) ≠ 24), RealRAMState.writeRegN_regN_self] at hj1
              omega
            rw [RealRAMState.writeArrN_arrN_ne_idx _ _ hlast,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hlast,
              RealRAMState.writeArrN_arrN_ne_idx _ _ hlast,
              RealRAMState.writeArrN_arrN_ne_id _ (by decide : (7 : Fin 16) ≠ 6),
              RealRAMState.writeArrN_arrN_ne_id _ (by decide : (8 : Fin 16) ≠ 7),
              RealRAMState.writeArrN_arrN_ne_id _ (by decide : (8 : Fin 16) ≠ 6),
              List.getElem_append_left (by omega)]
            have hget : (readCols σ)[j]'(by simp [readCols]; omega) =
                (ch :: ct)[j]'(by omega) := by
              have hq := congrArg (fun l ↦ l[j]?) hrc
              rw [List.getElem?_eq_getElem (by simp [readCols]; omega),
                List.getElem?_eq_getElem (by omega)] at hq
              exact Option.some.inj hq
            simpa [readCols, τ4, τ3, τ2, τ1] using hget)
  obtain ⟨s6, t_g, he_g, hG6, _, ht_g⟩ := hgrp
  rcases hG6 with ⟨_, hG1_6, hGle_6, hrc6, hAR6, hHR6, hRR6, hAN6, hH6_6, hH7_6, hH8_6, hRN6⟩
  have h8_s5 : s5.regN 8 = r := by simp [s5, s4, s3, s2, s1, hr_eq]
  simp only [evalN, h8_s5] at hrc6 hGle_6 hH6_6 hH7_6 hH8_6 ht_g
  have htake_all : idxs.take r = idxs := List.take_of_length_le (by simp [idxs])
  rw [htake_all] at hrc6
  have hlen_cols : s6.regN 7 = cols.length := by
    have := congrArg List.length hrc6
    simpa [readCols] using this
  -- Peak scan `j = 1..G-1`:
  let s7 := s6.writeRegN 10 0
  let s8 := s7.writeRegN 11 (s6.arrN 8 0)
  have he7 : Exec (b := false) (.setN 10 (.const 0)) s6 s7 2 := .setN _ _ _
  have he8 : Exec (b := false) (.setN 11 (.load 8 (.const 0))) s7 s8 3 := .setN _ _ _
  have hcols_ne : cols ≠ [] := by
    intro h; rw [h] at hlen_cols; simp at hlen_cols; omega
  obtain ⟨c0, crest, hce⟩ := List.exists_cons_of_ne_nil hcols_ne
  rcases c0 with ⟨c0a, c0b, c0c⟩
  have h0_hi : s6.arrN 8 0 = c0c := by
    have hget : (readCols s6)[0]? = cols[0]? := congrArg (fun l ↦ l[0]?) hrc6
    rw [hce] at hget
    simp only [readCols,
      List.getElem?_eq_getElem (by simp; omega : 0 < (readCols s6).length),
      List.getElem_ofFn, List.getElem?_cons_zero] at hget
    exact congrArg (fun p ↦ p.2.2) (Option.some.inj hget)
  let PkInv : ℕ → RealRAMState → Prop := fun j σ ↦
    1 ≤ j ∧ j ≤ cols.length ∧
    peakColIdxGo j (σ.regN 10) (σ.regN 11) (cols.drop j) = peakColIdx cols ∧
    σ.arrR = s6.arrR ∧ σ.highR = s6.highR ∧ σ.regR = s6.regR ∧
    σ.arrN = s6.arrN ∧ σ.highN = s6.highN ∧
    (∀ reg : Fin 32, reg ≠ 10 → reg ≠ 11 → reg ≠ 24 → σ.regN reg = s6.regN reg)
  have hpk_init : PkInv 1 (s8.writeRegN 24 1) := by
    refine ⟨le_refl 1, by omega, ?_, rfl, rfl, rfl, rfl, rfl,
      fun reg h10 h11 h24 ↦ by simp [s8, s7, h10, h11, h24]⟩
    simp only [RealRAMState.writeRegN_regN_ne _ (by decide : (10 : Fin 32) ≠ 24),
      RealRAMState.writeRegN_regN_ne _ (by decide : (11 : Fin 32) ≠ 24), s8, s7,
      RealRAMState.writeRegN_regN_ne _ (by decide : (10 : Fin 32) ≠ 11),
      RealRAMState.writeRegN_regN_self, h0_hi, hce, List.drop_succ_cons, List.drop_zero,
      peakColIdx_cons]
  have hpk := exec_forRange (b := false) (r := 24) (lo := .const 1) (hi := .reg 7)
    (body := Stmt.ifThen (.nlt (.reg 11) (.load 8 (.reg 24))) (seqList [
      .setN 10 (.reg 24),
      .setN 11 (.load 8 (.reg 24))
    ])) PkInv 14 s8
    (by simp [evalN, s8, s7]; omega) (by simp [evalN]) hpk_init
    (fun j σ hj_lo hj_lt h24 _ hPI ↦ by
      rcases hPI with ⟨hj1, hj_le, hgo_eq, hARp, hHRp, hRRp, hANp, hHNp, hRNp⟩
      have hj_cols : j < cols.length := by
        have : evalN (.reg 7) s8 = cols.length := by simp [evalN, s8, s7, hlen_cols]
        omega
      have hdrop : cols.drop j = cols[j] :: cols.drop (j + 1) := List.drop_eq_getElem_cons hj_cols
      have hget_j : (σ.arrN 6 j, σ.arrN 7 j, σ.arrN 8 j) = cols[j] := by
        have h1 : (readCols s6)[j]? = cols[j]? := congrArg (fun l ↦ l[j]?) hrc6
        simp only [readCols,
          List.getElem?_eq_getElem (by simp; omega : j < (readCols s6).length),
          List.getElem_ofFn, List.getElem?_eq_getElem hj_cols] at h1
        simpa [hANp] using Option.some.inj h1
      have hhi_j : σ.arrN 8 j = cols[j].2.2 := congrArg (fun p ↦ p.2.2) hget_j
      rw [hdrop] at hgo_eq
      have hgo_step : peakColIdxGo j (σ.regN 10) (σ.regN 11) (cols[j] :: cols.drop (j + 1)) =
          if σ.regN 11 < cols[j].2.2 then peakColIdxGo (j + 1) j cols[j].2.2 (cols.drop (j + 1))
          else peakColIdxGo (j + 1) (σ.regN 10) (σ.regN 11) (cols.drop (j + 1)) := by
        rcases hcj : cols[j] with ⟨a, b, c⟩; simp [peakColIdxGo_cons]
      rw [hgo_step] at hgo_eq
      by_cases hlt : σ.regN 11 < σ.arrN 8 j
      · have hct : evalB (.nlt (.reg 11) (.load 8 (.reg 24))) σ = true := by
          simp [evalN, h24, hlt]
        let τ1 := σ.writeRegN 10 j
        let τ2 := τ1.writeRegN 11 (σ.arrN 8 j)
        have he1' : Exec (b := false) (.setN 10 (.reg 24)) σ τ1 2 := by
          have h := Exec.setN (b := false) 10 (.reg 24) σ
          have hv : evalN (.reg 24) σ = j := h24
          rwa [hv] at h
        have he2' : Exec (b := false) (.setN 11 (.load 8 (.reg 24))) τ1 τ2 3 := by
          have h := Exec.setN (b := false) 11 (.load 8 (.reg 24)) τ1
          have hv : evalN (.load 8 (.reg 24)) τ1 = σ.arrN 8 j := by simp [evalN, τ1, h24]
          rwa [hv] at h
        have hcb : costB (.nlt (.reg 11) (.load 8 (.reg 24))) = 4 := rfl
        refine ⟨τ2, _, .iteTrue hct (.seq he1' he2'), by rw [hcb]; omega,
          by simp [τ2, τ1, h24],
          by simp [evalN, τ2, τ1, hRNp 7 (by decide) (by decide) (by decide), s8, s7],
          by simp [evalN, τ2, τ1, hRNp 7 (by decide) (by decide) (by decide), s8, s7],
          ⟨by omega, by omega, ?_, hARp, hHRp, hRRp, hANp, hHNp,
            fun reg h10 h11 h24' ↦ by
              simp [τ2, τ1, h10, h11, h24', hRNp reg h10 h11 h24']⟩⟩
        rw [hhi_j] at hlt
        simp only [hlt, ↓reduceIte] at hgo_eq
        simpa [τ2, τ1, hhi_j] using hgo_eq
      · have hcf : evalB (.nlt (.reg 11) (.load 8 (.reg 24))) σ = false := by
          simp [evalN, h24, hlt]
        have hcb : costB (.nlt (.reg 11) (.load 8 (.reg 24))) = 4 := rfl
        refine ⟨σ, _, .iteFalse hcf (.skip σ), by rw [hcb]; omega, h24,
          by simp [evalN, hRNp 7 (by decide) (by decide) (by decide), s8, s7],
          by simp [evalN, hRNp 7 (by decide) (by decide) (by decide), s8, s7],
          ⟨by omega, by omega, ?_, hARp, hHRp, hRRp, hANp, hHNp,
            fun reg h10 h11 h24' ↦ by simp [h24', hRNp reg h10 h11 h24']⟩⟩
        rw [hhi_j] at hlt
        simp only [hlt, ↓reduceIte] at hgo_eq
        simpa using hgo_eq)
  obtain ⟨s9, t_p, he_p, hP9, _, ht_p⟩ := hpk
  rcases hP9 with ⟨_, _, hgo9, hAR9, hHR9, hRR9, hAN9, hHN9, hRN9⟩
  have h7_s8 : evalN (.reg 7) s8 = cols.length := by simp [evalN, s8, s7, hlen_cols]
  rw [h7_s8, List.drop_length] at hgo9
  simp only [peakColIdxGo_nil] at hgo9
  have h7_s9 : s9.regN 7 = cols.length := by
    rw [hRN9 7 (by decide) (by decide) (by decide), hlen_cols]
  have hpk_lt : peakColIdx cols < cols.length := peakColIdx_lt_length hcols_ne
  have hc1 : costN (.const 1) = 1 := rfl
  have hc8 : costN (.reg 8) = 1 := rfl
  have hc7 : costN (.reg 7) = 1 := rfl
  have hev1 : evalN (.const 1) s8 = 1 := rfl
  simp only [hc1, hc8] at ht_g
  simp only [hc1, hc7, h7_s8, hev1] at ht_p
  refine ⟨s9, _, by
      unfold groupAndPeakStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5
        (.seq he_g (.seq he7 (.seq he8 he_p))))))),
    h7_s9, by omega, by omega, ?_, hgo9, by omega,
    hAR9.trans hAR6, hHR9.trans hHR6, hRR9.trans hRR6,
    fun id h6 h7 h8 ↦ by rw [hAN9, hHN9]; exact hAN6 id h6 h7 h8,
    by rw [hHN9]; exact hH6_6, by rw [hHN9]; exact hH7_6, by rw [hHN9]; exact hH8_6,
    fun reg h7 h10 h11 h23 h24 h25 h26 h27 ↦ by
      rw [hRN9 reg h10 h11 h24]; exact hRN6 reg h7 h23 h24 h25 h26 h27,
    by omega⟩
  have hrc9 : readCols s9 = readCols s6 := by
    apply List.ext_getElem (by simp [readCols, h7_s9, hlen_cols])
    intro j _ _; simp [readCols, hAN9]
  exact hrc9.trans hrc6

/-! ## Section 3: `O(m)` Edge Superlevel Interval Initialization (`initEdgeIntervalsStmt`) -/

/-- `O(m)` initialization of `arrR 8[e], arrR 9[e], arrN 9[e]` for `e = 0..T.m - 1` to
`[max xL_cell eLo, min xR_cell eHi]` and `valid = 1`, storing `yTop` in `regR 6`.
Touches ONLY `arrR 8, 9`, `arrN 9`, `regR 6, 15..22`, `regN 12, 23, 24`. -/
@[expose] def initEdgeIntervalsStmt : Stmt false :=
  seqList [
    .setN 23 (.load 6 (.reg 10)),
    .setN 24 (.load 8 (.reg 10)),
    .setR 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))),
    .setR 16 (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))),
    .setR 6 (.mul (.ofNat (.reg 24)) (.reg 5)),
    Stmt.forRange 12 (.const 0) (.reg 0) (seqList [
      .setR 17 (.load 0 (.reg 12)),
      .setR 18 (.load 0 (.add (.reg 12) (.const 1))),
      .setR 19 (.load 1 (.reg 12)),
      .setR 20 (.load 1 (.add (.reg 12) (.const 1))),
      .ite (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20)))
        (seqList [.setR 21 (.reg 17), .setR 22 (.reg 18)])
        (.ite (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20)))
          (seqList [
            .setR 21 (.add (.reg 17)
              (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                (.sub (.reg 18) (.reg 17)))),
            .setR 22 (.reg 18)
          ])
          (.ite (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6)))
            (seqList [
              .setR 21 (.reg 17),
              .setR 22 (.add (.reg 17)
                (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                  (.sub (.reg 18) (.reg 17))))
            ])
            (seqList [.setR 21 (.const 1), .setR 22 (.const 0)]))),
      .ite (.rle (.reg 15) (.reg 21))
        (.storeR 8 (.reg 12) (.reg 21))
        (.storeR 8 (.reg 12) (.reg 15)),
      .ite (.rle (.reg 16) (.reg 22))
        (.storeR 9 (.reg 12) (.reg 16))
        (.storeR 9 (.reg 12) (.reg 22)),
      .storeN 9 (.reg 12) (.const 1)
    ])
  ]

/-- Exact Hoare rule for `initEdgeIntervalsStmt`. -/
theorem exec_initEdgeIntervalsStmt (T : Terrain) (σ₀ : RealRAMState)
    {M : ℕ} {cols : List (ℕ × ℕ × ℕ)} {t : ℕ}
    (hT : TerrainLoaded T σ₀)
    (hG : σ₀.regN 7 = cols.length) (ht_eq : σ₀.regN 10 = t) (ht_lt : t < cols.length)
    (hcols : (List.ofFn fun j : Fin (σ₀.regN 7) ↦
      (σ₀.arrN 6 j.val, σ₀.arrN 7 j.val, σ₀.arrN 8 j.val)) = cols)
    (hR1 : σ₀.regR 1 = T.leftX)
    (hR4 : σ₀.regR 4 = (T.rightX - T.leftX) / (M : ℝ))
    (hR5 : σ₀.regR 5 = terrainHeight T / (M : ℝ)) :
    let Δx := (T.rightX - T.leftX) / (M : ℝ)
    let Δy := terrainHeight T / (M : ℝ)
    let ct := (cols[t]'ht_lt).1
    let hit := (cols[t]'ht_lt).2.2
    let xL_cell := T.leftX + (ct : ℝ) * Δx
    let xR_cell := T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx
    let yTop := (hit : ℝ) * Δy
    ∃ σ' steps, Exec initEdgeIntervalsStmt σ₀ σ' steps ∧
      σ'.regR 6 = yTop ∧
      (∀ e : Fin T.m,
        σ'.arrN 9 e.val = 1 ∧
        σ'.arrR 8 e.val = max xL_cell (edgeSuperlevelInterval T yTop e).1 ∧
        σ'.arrR 9 e.val = min xR_cell (edgeSuperlevelInterval T yTop e).2) ∧
      (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ'.arrR id = σ₀.arrR id ∧ σ'.highR id = σ₀.highR id) ∧
      σ'.highR 8 ≤ max (σ₀.highR 8) T.m ∧ σ'.highR 9 ≤ max (σ₀.highR 9) T.m ∧
      (∀ id : Fin 16, id ≠ 9 → σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN 9 ≤ max (σ₀.highN 9) T.m ∧
      (∀ r : Fin 32, r ≠ 6 → (r.val < 15 ∨ 22 < r.val) → σ'.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 12 → r ≠ 23 → r ≠ 24 → σ'.regN r = σ₀.regN r) ∧
      steps ≤ 120 * T.m + 40 := by
  intro Δx Δy ct hit xL_cell xR_cell yTop
  have hget_t : (σ₀.arrN 6 t, σ₀.arrN 7 t, σ₀.arrN 8 t) = cols[t]'ht_lt := by
    have h1 := congrArg (fun l ↦ l[t]?) hcols
    simp only [List.getElem?_eq_getElem (by simp; omega : t < (List.ofFn fun j : Fin (σ₀.regN 7) ↦
        (σ₀.arrN 6 j.val, σ₀.arrN 7 j.val, σ₀.arrN 8 j.val)).length),
      List.getElem_ofFn, List.getElem?_eq_getElem ht_lt] at h1
    exact Option.some.inj h1
  have hct : σ₀.arrN 6 t = ct := congrArg (fun p ↦ p.1) hget_t
  have hhit : σ₀.arrN 8 t = hit := congrArg (fun p ↦ p.2.2) hget_t
  let s1 := σ₀.writeRegN 23 ct
  let s2 := s1.writeRegN 24 hit
  let s3 := s2.writeRegR 15 xL_cell
  let s4 := s3.writeRegR 16 xR_cell
  let s5 := s4.writeRegR 6 yTop
  have he1 : Exec (b := false) (.setN 23 (.load 6 (.reg 10))) σ₀ s1 3 := by
    have h := Exec.setN (b := false) 23 (.load 6 (.reg 10)) σ₀
    have hv : evalN (.load 6 (.reg 10)) σ₀ = ct := by simp [evalN, ht_eq, hct]
    rwa [hv] at h
  have he2 : Exec (b := false) (.setN 24 (.load 8 (.reg 10))) s1 s2 3 := by
    have h := Exec.setN (b := false) 24 (.load 8 (.reg 10)) s1
    have hv : evalN (.load 8 (.reg 10)) s1 = hit := by simp [evalN, s1, ht_eq, hhit]
    rwa [hv] at h
  have he3 : Exec (b := false) (.setR 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))))
      s2 s3 7 := by
    have h := Exec.setR (b := false) 15 (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))) s2
    have hv : evalR (.add (.reg 1) (.mul (.ofNat (.reg 23)) (.reg 4))) s2 = xL_cell := by
      simp [evalR, evalN, s2, s1, hR1, hR4, xL_cell, Δx]
    rwa [hv] at h
  have he4 : Exec (b := false)
      (.setR 16 (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4)))) s3 s4 9 := by
    have h := Exec.setR (b := false) 16
      (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))) s3
    have hv : evalR (.add (.reg 1) (.mul (.ofNat (.add (.reg 23) (.const 1))) (.reg 4))) s3 =
        xR_cell := by simp [evalR, evalN, s3, s2, s1, hR1, hR4, xR_cell, Δx]
    rwa [hv] at h
  have he5 : Exec (b := false) (.setR 6 (.mul (.ofNat (.reg 24)) (.reg 5))) s4 s5 5 := by
    have h := Exec.setR (b := false) 6 (.mul (.ofNat (.reg 24)) (.reg 5)) s4
    have hv : evalR (.mul (.ofNat (.reg 24)) (.reg 5)) s4 = yTop := by
      simp [evalR, evalN, s4, s3, s2, s1, hR5, yTop, Δy]
    rwa [hv] at h
  let Inv : ℕ → RealRAMState → Prop := fun e σ ↦
    e ≤ T.m ∧
    σ.regR 6 = yTop ∧ σ.regR 15 = xL_cell ∧ σ.regR 16 = xR_cell ∧
    (∀ k : Fin T.m, k.val < e →
      σ.arrN 9 k.val = 1 ∧
      σ.arrR 8 k.val = max xL_cell (edgeSuperlevelInterval T yTop k).1 ∧
      σ.arrR 9 k.val = min xR_cell (edgeSuperlevelInterval T yTop k).2) ∧
    (∀ id : Fin 16, id ≠ 8 → id ≠ 9 → σ.arrR id = σ₀.arrR id ∧ σ.highR id = σ₀.highR id) ∧
    σ.highR 8 ≤ max (σ₀.highR 8) e ∧ σ.highR 9 ≤ max (σ₀.highR 9) e ∧
    (∀ id : Fin 16, id ≠ 9 → σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN 9 ≤ max (σ₀.highN 9) e ∧
    (∀ r : Fin 32, r ≠ 6 → (r.val < 15 ∨ 22 < r.val) → σ.regR r = σ₀.regR r) ∧
    (∀ r : Fin 32, r ≠ 12 → r ≠ 23 → r ≠ 24 → σ.regN r = σ₀.regN r)
  have h5_init : Inv 0 (s5.writeRegN 12 0) :=
    ⟨Nat.zero_le _, by simp [s5], by simp [s5, s4, s3], by simp [s5, s4],
      fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _,
      fun _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _,
      fun r h6 hr ↦ by
        have h15 : r ≠ 15 := fun h ↦ by subst h; omega
        have h16 : r ≠ 16 := fun h ↦ by subst h; omega
        simp [s5, s4, s3, s2, s1, h6, h15, h16],
      fun r h12 h23 h24 ↦ by simp [s5, s4, s3, s2, s1, h12, h23, h24]⟩
  have hloop := exec_forRange (b := false) (r := 12) (lo := .const 0) (hi := .reg 0)
    (body := seqList [
      .setR 17 (.load 0 (.reg 12)),
      .setR 18 (.load 0 (.add (.reg 12) (.const 1))),
      .setR 19 (.load 1 (.reg 12)),
      .setR 20 (.load 1 (.add (.reg 12) (.const 1))),
      .ite (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20)))
        (seqList [.setR 21 (.reg 17), .setR 22 (.reg 18)])
        (.ite (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20)))
          (seqList [
            .setR 21 (.add (.reg 17)
              (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                (.sub (.reg 18) (.reg 17)))),
            .setR 22 (.reg 18)
          ])
          (.ite (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6)))
            (seqList [
              .setR 21 (.reg 17),
              .setR 22 (.add (.reg 17)
                (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                  (.sub (.reg 18) (.reg 17))))
            ])
            (seqList [.setR 21 (.const 1), .setR 22 (.const 0)]))),
      .ite (.rle (.reg 15) (.reg 21))
        (.storeR 8 (.reg 12) (.reg 21))
        (.storeR 8 (.reg 12) (.reg 15)),
      .ite (.rle (.reg 16) (.reg 22))
        (.storeR 9 (.reg 12) (.reg 16))
        (.storeR 9 (.reg 12) (.reg 22)),
      .storeN 9 (.reg 12) (.const 1)
    ]) Inv 105 s5 (by simp [evalN]) (by simp [evalN]) h5_init
    (fun e σ _ he_lt h12 _ hI ↦ by
      rcases hI with ⟨_, h6σ, h15σ, h16σ, hprev, hAR, hH8, hH9, hAN, hHN9, hRR, hRN⟩
      have he_m : e < T.m := by
        have : evalN (.reg 0) s5 = T.m := by simp [evalN, s5, s4, s3, s2, s1, hT.1]
        omega
      let eF : Fin T.m := ⟨e, he_m⟩
      set x0 := T.xs ⟨e, by omega⟩
      set x1 := T.xs ⟨e + 1, by omega⟩
      set y0 := T.ys ⟨e, by omega⟩
      set y1 := T.ys ⟨e + 1, by omega⟩
      have hA0 : σ.arrR 0 = σ₀.arrR 0 := (hAR 0 (by decide) (by decide)).1
      have hA1 : σ.arrR 1 = σ₀.arrR 1 := (hAR 1 (by decide) (by decide)).1
      let τ1 := σ.writeRegR 17 x0
      let τ2 := τ1.writeRegR 18 x1
      let τ3 := τ2.writeRegR 19 y0
      let τ4 := τ3.writeRegR 20 y1
      have he_1 : Exec (b := false) (.setR 17 (.load 0 (.reg 12))) σ τ1 3 := by
        have h := Exec.setR (b := false) 17 (.load 0 (.reg 12)) σ
        have hv : evalR (.load 0 (.reg 12)) σ = x0 := by
          simp [evalR, evalN, h12, hA0, hT.2.1 ⟨e, by omega⟩, x0]
        rwa [hv] at h
      have he_2 : Exec (b := false) (.setR 18 (.load 0 (.add (.reg 12) (.const 1)))) τ1 τ2 5 := by
        have h := Exec.setR (b := false) 18 (.load 0 (.add (.reg 12) (.const 1))) τ1
        have hv : evalR (.load 0 (.add (.reg 12) (.const 1))) τ1 = x1 := by
          simp [evalR, evalN, τ1, h12, hA0, hT.2.1 ⟨e + 1, by omega⟩, x1]
        rwa [hv] at h
      have he_3 : Exec (b := false) (.setR 19 (.load 1 (.reg 12))) τ2 τ3 3 := by
        have h := Exec.setR (b := false) 19 (.load 1 (.reg 12)) τ2
        have hv : evalR (.load 1 (.reg 12)) τ2 = y0 := by
          simp [evalR, evalN, τ2, τ1, h12, hA1, hT.2.2 ⟨e, by omega⟩, y0]
        rwa [hv] at h
      have he_4 : Exec (b := false) (.setR 20 (.load 1 (.add (.reg 12) (.const 1)))) τ3 τ4 5 := by
        have h := Exec.setR (b := false) 20 (.load 1 (.add (.reg 12) (.const 1))) τ3
        have hv : evalR (.load 1 (.add (.reg 12) (.const 1))) τ3 = y1 := by
          simp [evalR, evalN, τ3, τ2, τ1, h12, hA1, hT.2.2 ⟨e + 1, by omega⟩, y1]
        rwa [hv] at h
      set eLo := (edgeSuperlevelInterval T yTop eF).1
      set eHi := (edgeSuperlevelInterval T yTop eF).2
      let τ5 := (τ4.writeRegR 21 eLo).writeRegR 22 eHi
      have he_iv : ∃ t_iv, Exec (b := false)
          (.ite (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20)))
            (seqList [.setR 21 (.reg 17), .setR 22 (.reg 18)])
            (.ite (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20)))
              (seqList [
                .setR 21 (.add (.reg 17)
                  (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                    (.sub (.reg 18) (.reg 17)))),
                .setR 22 (.reg 18)
              ])
              (.ite (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6)))
                (seqList [
                  .setR 21 (.reg 17),
                  .setR 22 (.add (.reg 17)
                    (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                      (.sub (.reg 18) (.reg 17))))
                ])
                (seqList [.setR 21 (.const 1), .setR 22 (.const 0)])))) τ4 τ5 t_iv ∧
          t_iv ≤ 50 := by
        have hr6 : τ4.regR 6 = yTop := by simp [τ4, τ3, τ2, τ1, h6σ]
        have hr17 : τ4.regR 17 = x0 := by simp [τ4, τ3, τ2, τ1]
        have hr18 : τ4.regR 18 = x1 := by simp [τ4, τ3, τ2]
        have hr19 : τ4.regR 19 = y0 := by simp [τ4, τ3]
        have hr20 : τ4.regR 20 = y1 := by simp [τ4]
        by_cases hc1 : yTop ≤ y0 ∧ yTop ≤ y1
        · have heq : eLo = x0 ∧ eHi = x1 := by
            simp [eLo, eHi, edgeSuperlevelInterval_eq_formula, hc1, eF, x0, x1, y0, y1]
          have hct : evalB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) τ4 =
              true := by simp [evalR, hr6, hr19, hr20, hc1.1, hc1.2]
          have ha : Exec (b := false) (.setR 21 (.reg 17)) τ4 (τ4.writeRegR 21 eLo) 2 := by
            have h := Exec.setR (b := false) 21 (.reg 17) τ4
            have hv : evalR (.reg 17) τ4 = eLo := by rw [evalR, hr17, heq.1]
            rwa [hv] at h
          have hb : Exec (b := false) (.setR 22 (.reg 18)) (τ4.writeRegR 21 eLo) τ5 2 := by
            have h := Exec.setR (b := false) 22 (.reg 18) (τ4.writeRegR 21 eLo)
            have hv : evalR (.reg 18) (τ4.writeRegR 21 eLo) = eHi := by
              simp [evalR, hr18, heq.2]
            rwa [hv] at h
          have hcb : costB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) = 7 := rfl
          exact ⟨_, .iteTrue hct (.seq ha hb), by rw [hcb]; omega⟩
        · have hcf1 : evalB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) τ4 =
              false := by
            simp only [evalB_band, evalB_rle, evalR, hr6, hr19, hr20, Bool.and_eq_false_iff]
            by_cases h1 : yTop ≤ y0
            · right; exact decide_eq_false (fun h2 ↦ hc1 ⟨h1, h2⟩)
            · left; exact decide_eq_false h1
          by_cases hc2 : y0 < yTop ∧ yTop ≤ y1
          · have hny0 : ¬ yTop ≤ y0 := not_le.mpr hc2.1
            have heq : eLo = x0 + ((yTop - y0) / (y1 - y0)) * (x1 - x0) ∧ eHi = x1 := by
              simp [eLo, eHi, edgeSuperlevelInterval_eq_formula, hny0, hc2, eF, x0, x1, y0, y1]
            have hct : evalB (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20))) τ4 =
                true := by simp [evalR, hr6, hr19, hr20, hc2.1, hc2.2]
            have ha : Exec (b := false) (.setR 21 (.add (.reg 17)
                (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                  (.sub (.reg 18) (.reg 17))))) τ4 (τ4.writeRegR 21 eLo) 14 := by
              have h := Exec.setR (b := false) 21 (.add (.reg 17)
                (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                  (.sub (.reg 18) (.reg 17)))) τ4
              have hv : evalR (.add (.reg 17)
                  (.mul (.div (.sub (.reg 6) (.reg 19)) (.sub (.reg 20) (.reg 19)))
                    (.sub (.reg 18) (.reg 17)))) τ4 = eLo := by
                simp [evalR, hr6, hr17, hr18, hr19, hr20, heq.1]
              rwa [hv] at h
            have hb : Exec (b := false) (.setR 22 (.reg 18)) (τ4.writeRegR 21 eLo) τ5 2 := by
              have h := Exec.setR (b := false) 22 (.reg 18) (τ4.writeRegR 21 eLo)
              have hv : evalR (.reg 18) (τ4.writeRegR 21 eLo) = eHi := by
                simp [evalR, hr18, heq.2]
              rwa [hv] at h
            have hcb1 : costB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) = 7 := rfl
            have hcb2 : costB (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20))) = 7 := rfl
            exact ⟨_, .iteFalse hcf1 (.iteTrue hct (.seq ha hb)), by rw [hcb1, hcb2]; omega⟩
          · have hcf2 : evalB (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20))) τ4 =
                false := by
              simp only [evalB_band, evalB_rlt, evalB_rle, evalR, hr6, hr19, hr20,
                Bool.and_eq_false_iff]
              by_cases h1 : y0 < yTop
              · right; exact decide_eq_false (fun h2 ↦ hc2 ⟨h1, h2⟩)
              · left; exact decide_eq_false h1
            by_cases hc3 : yTop ≤ y0 ∧ y1 < yTop
            · have hny1 : ¬ yTop ≤ y1 := not_le.mpr hc3.2
              have heq : eLo = x0 ∧ eHi = x0 + ((y0 - yTop) / (y0 - y1)) * (x1 - x0) := by
                simp [eLo, eHi, edgeSuperlevelInterval_eq_formula, hny1, hc3, eF, x0, x1, y0, y1]
              have hct : evalB (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6))) τ4 =
                  true := by simp [evalR, hr6, hr19, hr20, hc3.1, hc3.2]
              have ha : Exec (b := false) (.setR 21 (.reg 17)) τ4 (τ4.writeRegR 21 eLo) 2 := by
                have h := Exec.setR (b := false) 21 (.reg 17) τ4
                have hv : evalR (.reg 17) τ4 = eLo := by rw [evalR, hr17, heq.1]
                rwa [hv] at h
              have hb : Exec (b := false) (.setR 22 (.add (.reg 17)
                  (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                    (.sub (.reg 18) (.reg 17))))) (τ4.writeRegR 21 eLo) τ5 14 := by
                have h := Exec.setR (b := false) 22 (.add (.reg 17)
                  (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                    (.sub (.reg 18) (.reg 17)))) (τ4.writeRegR 21 eLo)
                have hv : evalR (.add (.reg 17)
                    (.mul (.div (.sub (.reg 19) (.reg 6)) (.sub (.reg 19) (.reg 20)))
                      (.sub (.reg 18) (.reg 17)))) (τ4.writeRegR 21 eLo) = eHi := by
                  simp [evalR, hr6, hr17, hr18, hr19, hr20, heq.2]
                rwa [hv] at h
              have hcb1 : costB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) =
                  7 := rfl
              have hcb2 : costB (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20))) =
                  7 := rfl
              have hcb3 : costB (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6))) =
                  7 := rfl
              exact ⟨_, .iteFalse hcf1 (.iteFalse hcf2 (.iteTrue hct (.seq ha hb))),
                by rw [hcb1, hcb2, hcb3]; omega⟩
            · have hcf3 : evalB (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6))) τ4 =
                  false := by
                simp only [evalB_band, evalB_rle, evalB_rlt, evalR, hr6, hr19, hr20,
                  Bool.and_eq_false_iff]
                by_cases h1 : yTop ≤ y0
                · right; exact decide_eq_false (fun h2 ↦ hc3 ⟨h1, h2⟩)
                · left; exact decide_eq_false h1
              have heq : eLo = 1 ∧ eHi = 0 := by
                simp [eLo, eHi, edgeSuperlevelInterval_eq_formula, hc1, hc2, hc3, eF, y0, y1]
              have ha : Exec (b := false) (.setR 21 (.const 1)) τ4 (τ4.writeRegR 21 eLo) 2 := by
                rw [heq.1]; exact .setR _ _ _
              have hb : Exec (b := false) (.setR 22 (.const 0)) (τ4.writeRegR 21 eLo) τ5 2 := by
                dsimp only [τ5]; rw [heq.2]; exact .setR _ _ _
              have hcb1 : costB (.band (.rle (.reg 6) (.reg 19)) (.rle (.reg 6) (.reg 20))) =
                  7 := rfl
              have hcb2 : costB (.band (.rlt (.reg 19) (.reg 6)) (.rle (.reg 6) (.reg 20))) =
                  7 := rfl
              have hcb3 : costB (.band (.rle (.reg 6) (.reg 19)) (.rlt (.reg 20) (.reg 6))) =
                  7 := rfl
              exact ⟨_, .iteFalse hcf1 (.iteFalse hcf2 (.iteFalse hcf3 (.seq ha hb))),
                by rw [hcb1, hcb2, hcb3]; omega⟩
      obtain ⟨t_iv, he_iv', ht_iv⟩ := he_iv
      let τ6 := τ5.writeArrR 8 e (max xL_cell eLo)
      let τ7 := τ6.writeArrR 9 e (min xR_cell eHi)
      let τ8 := τ7.writeArrN 9 e 1
      have he_6 : ∃ t6, Exec (b := false)
          (.ite (.rle (.reg 15) (.reg 21)) (.storeR 8 (.reg 12) (.reg 21))
            (.storeR 8 (.reg 12) (.reg 15))) τ5 τ6 t6 ∧ t6 ≤ 10 := by
        have h15_5 : τ5.regR 15 = xL_cell := by simp [τ5, τ4, τ3, τ2, τ1, h15σ]
        have h21_5 : τ5.regR 21 = eLo := by simp [τ5]
        have h12_5 : τ5.regN 12 = e := by simp [τ5, τ4, τ3, τ2, τ1, h12]
        have hcb : costB (.rle (.reg 15) (.reg 21)) = 3 := rfl
        have hc12 : costN (.reg 12) = 1 := rfl
        have hc21 : costR (.reg 21) = 1 := rfl
        have hc15 : costR (.reg 15) = 1 := rfl
        by_cases hle : xL_cell ≤ eLo
        · have hct : evalB (.rle (.reg 15) (.reg 21)) τ5 = true := by
            simp [evalR, h15_5, h21_5, hle]
          have h := Exec.storeR (b := false) 8 (.reg 12) (.reg 21) τ5
          have h1 : evalN (.reg 12) τ5 = e := h12_5
          have h2 : evalR (.reg 21) τ5 = max xL_cell eLo := by
            rw [evalR, h21_5, max_eq_right hle]
          rw [h1, h2] at h
          exact ⟨_, .iteTrue hct h, by rw [hcb, hc12, hc21]; omega⟩
        · have hcf : evalB (.rle (.reg 15) (.reg 21)) τ5 = false := by
            simp [evalR, h15_5, h21_5, hle]
          have h := Exec.storeR (b := false) 8 (.reg 12) (.reg 15) τ5
          have h1 : evalN (.reg 12) τ5 = e := h12_5
          have h2 : evalR (.reg 15) τ5 = max xL_cell eLo := by
            rw [evalR, h15_5, max_eq_left (le_of_not_ge hle)]
          rw [h1, h2] at h
          exact ⟨_, .iteFalse hcf h, by rw [hcb, hc12, hc15]; omega⟩
      obtain ⟨t6, he_6', ht6⟩ := he_6
      have he_7 : ∃ t7, Exec (b := false)
          (.ite (.rle (.reg 16) (.reg 22)) (.storeR 9 (.reg 12) (.reg 16))
            (.storeR 9 (.reg 12) (.reg 22))) τ6 τ7 t7 ∧ t7 ≤ 10 := by
        have h16_6 : τ6.regR 16 = xR_cell := by simp [τ6, τ5, τ4, τ3, τ2, τ1, h16σ]
        have h22_6 : τ6.regR 22 = eHi := by simp [τ6, τ5]
        have h12_6 : τ6.regN 12 = e := by simp [τ6, τ5, τ4, τ3, τ2, τ1, h12]
        have hcb : costB (.rle (.reg 16) (.reg 22)) = 3 := rfl
        have hc12 : costN (.reg 12) = 1 := rfl
        have hc16 : costR (.reg 16) = 1 := rfl
        have hc22 : costR (.reg 22) = 1 := rfl
        by_cases hle : xR_cell ≤ eHi
        · have hct : evalB (.rle (.reg 16) (.reg 22)) τ6 = true := by
            simp [evalR, h16_6, h22_6, hle]
          have h := Exec.storeR (b := false) 9 (.reg 12) (.reg 16) τ6
          have h1 : evalN (.reg 12) τ6 = e := h12_6
          have h2 : evalR (.reg 16) τ6 = min xR_cell eHi := by
            rw [evalR, h16_6, min_eq_left hle]
          rw [h1, h2] at h
          exact ⟨_, .iteTrue hct h, by rw [hcb, hc12, hc16]; omega⟩
        · have hcf : evalB (.rle (.reg 16) (.reg 22)) τ6 = false := by
            simp [evalR, h16_6, h22_6, hle]
          have h := Exec.storeR (b := false) 9 (.reg 12) (.reg 22) τ6
          have h1 : evalN (.reg 12) τ6 = e := h12_6
          have h2 : evalR (.reg 22) τ6 = min xR_cell eHi := by
            rw [evalR, h22_6, min_eq_right (le_of_not_ge hle)]
          rw [h1, h2] at h
          exact ⟨_, .iteFalse hcf h, by rw [hcb, hc12, hc22]; omega⟩
      obtain ⟨t7, he_7', ht7⟩ := he_7
      have he_8 : Exec (b := false) (.storeN 9 (.reg 12) (.const 1)) τ7 τ8 3 := by
        have h := Exec.storeN (b := false) 9 (.reg 12) (.const 1) τ7
        have h1 : evalN (.reg 12) τ7 = e := by simp [evalN, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h12]
        rwa [h1] at h
      have h0_s5 : s5.regN 0 = T.m := by simp [s5, s4, s3, s2, s1, hT.1]
      have h0_τ8 : τ8.regN 0 = T.m := by
        have := hRN 0 (by decide) (by decide) (by decide)
        simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, this, hT.1]
      refine ⟨τ8, _, .seq he_1 (.seq he_2 (.seq he_3 (.seq he_4
          (.seq he_iv' (.seq he_6' (.seq he_7' he_8)))))),
        by omega, by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h12],
        by simp [evalN, h0_τ8, h0_s5], by simp [evalN, h0_τ8, h0_s5],
        ⟨by omega, by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h6σ],
          by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h15σ],
          by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, h16σ],
          fun k hk ↦ ?_,
          fun id h8 h9 ↦ by
            simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrR,
              RealRAMState.writeRegN_highR, RealRAMState.writeArrN_arrR,
              RealRAMState.writeArrN_highR, RealRAMState.writeArrR_arrR_ne_id _ h9,
              RealRAMState.writeArrR_highR_ne _ h9, RealRAMState.writeArrR_arrR_ne_id _ h8,
              RealRAMState.writeArrR_highR_ne _ h8, RealRAMState.writeRegR_arrR,
              RealRAMState.writeRegR_highR]
            exact hAR id h8 h9,
          by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
            RealRAMState.writeArrN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (8 : Fin 16) ≠ 9),
            RealRAMState.writeArrR_highR_self, RealRAMState.writeRegR_highR]; omega,
          by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highR,
            RealRAMState.writeArrN_highR, RealRAMState.writeArrR_highR_self,
            RealRAMState.writeArrR_highR_ne _ (by decide : (9 : Fin 16) ≠ 8),
            RealRAMState.writeRegR_highR]; omega,
          fun id h9 ↦ by
            simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_arrN,
              RealRAMState.writeRegN_highN, RealRAMState.writeArrN_arrN_ne_id _ h9,
              RealRAMState.writeArrN_highN_ne _ h9, RealRAMState.writeArrR_arrN,
              RealRAMState.writeArrR_highN, RealRAMState.writeRegR_arrN,
              RealRAMState.writeRegR_highN]
            exact hAN id h9,
          by simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_highN,
            RealRAMState.writeArrN_highN_self, RealRAMState.writeArrR_highN,
            RealRAMState.writeRegR_highN]; omega,
          fun r h6 hr ↦ by
            have h17 : r ≠ 17 := fun h ↦ by subst h; omega
            have h18 : r ≠ 18 := fun h ↦ by subst h; omega
            have h19 : r ≠ 19 := fun h ↦ by subst h; omega
            have h20 : r ≠ 20 := fun h ↦ by subst h; omega
            have h21 : r ≠ 21 := fun h ↦ by subst h; omega
            have h22 : r ≠ 22 := fun h ↦ by subst h; omega
            simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_regR,
              RealRAMState.writeArrN_regR, RealRAMState.writeArrR_regR,
              RealRAMState.writeRegR_regR_ne _ h22, RealRAMState.writeRegR_regR_ne _ h21,
              RealRAMState.writeRegR_regR_ne _ h20, RealRAMState.writeRegR_regR_ne _ h19,
              RealRAMState.writeRegR_regR_ne _ h18, RealRAMState.writeRegR_regR_ne _ h17]
            exact hRR r h6 hr,
          fun r h12' h23 h24 ↦ by
            simp only [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, RealRAMState.writeRegN_regN_ne _ h12',
              RealRAMState.writeArrN_regN, RealRAMState.writeArrR_regN,
              RealRAMState.writeRegR_regN]
            exact hRN r h12' h23 h24⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hne : k.val ≠ e := hlt.ne
        obtain ⟨h1, h2, h3⟩ := hprev k hlt
        exact ⟨by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, hne, h1],
          by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, hne, h2],
          by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, hne, h3]⟩
      · have hk_eq : k = eF := Fin.ext heq
        subst hk_eq
        exact ⟨by simp [τ8, eF], by simp [τ8, τ7, τ6, eF, eLo], by simp [τ8, τ7, eF, eHi]⟩)
  obtain ⟨s6, t_lp, he_lp, hI6, _, ht_lp⟩ := hloop
  rcases hI6 with ⟨_, h6_6, _, _, hdone6, hAR6, hH8_6, hH9_6, hAN6, hHN9_6, hRR6, hRN6⟩
  have h0_s5 : evalN (.reg 0) s5 = T.m := by simp [evalN, s5, s4, s3, s2, s1, hT.1]
  have hc0 : costN (.const 0) = 1 := rfl
  have hc_r0 : costN (.reg 0) = 1 := rfl
  simp only [h0_s5, hc0, hc_r0] at hdone6 hH8_6 hH9_6 hHN9_6 ht_lp
  exact ⟨s6, _, by
      unfold initEdgeIntervalsStmt; simp only [seqList_cons_cons, seqList_singleton]
      exact .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 he_lp)))),
    h6_6, fun e ↦ hdone6 e e.isLt, hAR6, hH8_6, hH9_6, hAN6, hHN9_6, hRR6, hRN6, by omega⟩

/-! ## Section 4: `O(m)` Left and Right Visibility Sweeps (`leftSweepStmt`, `rightSweepStmt`) -/

/-- Exact state correspondence between edge arrays `(arrN 9[e], arrR 8[e], arrR 9[e])` and an
`Option (ℝ × ℝ)` feasibility interval. -/
@[expose] def EdgeIntervalMatches (σ : RealRAMState) (e : ℕ) : Option (ℝ × ℝ) → Prop
  | none => σ.arrN 9 e = 0
  | some (lo, hi) => σ.arrN 9 e = 1 ∧ σ.arrR 8 e = lo ∧ σ.arrR 9 e = hi

@[simp] theorem edgeIntervalMatches_none (σ : RealRAMState) (e : ℕ) :
    EdgeIntervalMatches σ e none ↔ σ.arrN 9 e = 0 := Iff.rfl

/-- Characterization of `EdgeIntervalMatches` for `some (lo, hi)`. -/
theorem edgeIntervalMatches_some (σ : RealRAMState) (e : ℕ) (lo hi : ℝ) :
    EdgeIntervalMatches σ e (some (lo, hi)) ↔
      σ.arrN 9 e = 1 ∧ σ.arrR 8 e = lo ∧ σ.arrR 9 e = hi := Iff.rfl

/-- Intersect an `Option (ℝ × ℝ)` interval with a left lower bound `Option ℝ`. -/
@[expose] noncomputable def intersectLeftOpt : Option (ℝ × ℝ) → Option ℝ → Option (ℝ × ℝ)
  | none, _ => none
  | _, none => none
  | some (lo, hi), some bLo => some (max lo bLo, hi)

@[simp] theorem intersectLeftOpt_none_left (b : Option ℝ) :
    intersectLeftOpt none b = none := rfl
@[simp] theorem intersectLeftOpt_none_right (iv : Option (ℝ × ℝ)) :
    intersectLeftOpt iv none = none := by cases iv <;> rfl
@[simp] theorem intersectLeftOpt_some_some (lo hi bLo : ℝ) :
    intersectLeftOpt (some (lo, hi)) (some bLo) = some (max lo bLo, hi) := rfl

/-- Intersect an `Option (ℝ × ℝ)` interval with a right upper bound `Option ℝ`. -/
@[expose] noncomputable def intersectRightOpt : Option (ℝ × ℝ) → Option ℝ → Option (ℝ × ℝ)
  | none, _ => none
  | _, none => none
  | some (lo, hi), some bHi => some (lo, min hi bHi)

@[simp] theorem intersectRightOpt_none_left (b : Option ℝ) :
    intersectRightOpt none b = none := rfl
@[simp] theorem intersectRightOpt_none_right (iv : Option (ℝ × ℝ)) :
    intersectRightOpt iv none = none := by cases iv <;> rfl
@[simp] theorem intersectRightOpt_some_some (lo hi bHi : ℝ) :
    intersectRightOpt (some (lo, hi)) (some bHi) = some (lo, min hi bHi) := rfl


end Papers.arxiv_2206_02396
