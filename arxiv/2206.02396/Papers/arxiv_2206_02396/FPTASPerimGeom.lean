module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimVis

/-!
# Bottom-Edge Push and Single-Peak Witness Theorem for Perimeter FPTAS

This module defines column grouping (`groupCellsByCol`), peak column selection (`peakColIdx`),
candidate point assembly (`buildPerimPoints`), and the combined peak 1D visibility interval
(`peakFeasibleInterval`), and proves the Perimeter Snap-Cell Approximation Theorem
(`exists_perim_cell_witness`).

## Main definitions

* `Papers.arxiv_2206_02396.groupCellsByCol`, `Papers.arxiv_2206_02396.peakColIdx`,
  `Papers.arxiv_2206_02396.buildPerimPoints`, `Papers.arxiv_2206_02396.peakFeasibleInterval`.

## Main results

* `Papers.arxiv_2206_02396.peakFeasibleInterval_spec` and
  `Papers.arxiv_2206_02396.exists_perim_cell_witness`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 3: Column Grouping, Peak-Cell Sweep, and Perimeter Witness Theorem -/

/-- Group a strictly increasing list of cell indices (`< M * M`, decoded as `(idx / M, idx % M)`)
into distinct columns `(col, rowMin, rowMax)`. -/
@[expose] def groupCellsByCol (M : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | idx :: rest =>
    let c := idx / M
    let r := idx % M
    match groupCellsByCol M rest with
    | [] => [(c, r, r)]
    | (c', lo', hi') :: tail =>
      if c = c' then (c', min r lo', max r hi') :: tail
      else (c, r, r) :: (c', lo', hi') :: tail

@[simp] theorem groupCellsByCol_nil (M : ℕ) : groupCellsByCol M [] = [] := rfl

/-- Step equation of `groupCellsByCol` on `idx :: rest`. -/
theorem groupCellsByCol_cons (M idx : ℕ) (rest : List ℕ) :
    groupCellsByCol M (idx :: rest) =
      let c := idx / M
      let r := idx % M
      match groupCellsByCol M rest with
      | [] => [(c, r, r)]
      | (c', lo', hi') :: tail =>
        if c = c' then (c', min r lo', max r hi') :: tail
        else (c, r, r) :: (c', lo', hi') :: tail := rfl

/-- Auxiliary scan for `peakColIdx`. -/
@[expose] def peakColIdxGo (i bestI bestHi : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => bestI
  | (_, _, hi) :: rest =>
    if bestHi < hi then peakColIdxGo (i + 1) i hi rest
    else peakColIdxGo (i + 1) bestI bestHi rest

@[simp] theorem peakColIdxGo_nil (i bestI bestHi : ℕ) :
    peakColIdxGo i bestI bestHi [] = bestI := rfl

/-- Step equation of `peakColIdxGo` on `(c, lo, hi) :: rest`. -/
theorem peakColIdxGo_cons (i bestI bestHi c lo hi : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    peakColIdxGo i bestI bestHi ((c, lo, hi) :: rest) =
      if bestHi < hi then peakColIdxGo (i + 1) i hi rest
      else peakColIdxGo (i + 1) bestI bestHi rest := rfl

/-- First column index achieving the maximum `rowMax` in a grouped column list. -/
@[expose] def peakColIdx (cols : List (ℕ × ℕ × ℕ)) : ℕ :=
  match cols with
  | [] => 0
  | (_, _, hi) :: rest => peakColIdxGo 1 0 hi rest

@[simp] theorem peakColIdx_nil : peakColIdx [] = 0 := rfl

@[simp] theorem peakColIdx_cons (c lo hi : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    peakColIdx ((c, lo, hi) :: rest) = peakColIdxGo 1 0 hi rest := rfl

/-- Auxiliary builder for `buildPerimPoints`. -/
@[expose] noncomputable def buildPerimPointsGo (T : Terrain) (t : ℕ) (xPeak Δx Δy : ℝ)
    (j : ℕ) : List (ℕ × ℕ × ℕ) → List Point
  | [] => []
  | (c, lo, hi) :: rest =>
    let x := if j < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
             else if j = t then xPeak
             else T.leftX + (c : ℝ) * Δx
    let pts := if lo = hi then [mkPt x ((lo : ℝ) * Δy)]
               else [mkPt x ((lo : ℝ) * Δy), mkPt x ((hi : ℝ) * Δy)]
    pts ++ buildPerimPointsGo T t xPeak Δx Δy (j + 1) rest

@[simp] theorem buildPerimPointsGo_nil (T : Terrain) (t : ℕ) (xPeak Δx Δy : ℝ) (j : ℕ) :
    buildPerimPointsGo T t xPeak Δx Δy j [] = [] := rfl

/-- Step equation of `buildPerimPointsGo` on `(c, lo, hi) :: rest`. -/
theorem buildPerimPointsGo_cons (T : Terrain) (t : ℕ) (xPeak Δx Δy : ℝ) (j c lo hi : ℕ)
    (rest : List (ℕ × ℕ × ℕ)) :
    buildPerimPointsGo T t xPeak Δx Δy j ((c, lo, hi) :: rest) =
      let x := if j < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
               else if j = t then xPeak
               else T.leftX + (c : ℝ) * Δx
      let pts := if lo = hi then [mkPt x ((lo : ℝ) * Δy)]
                 else [mkPt x ((lo : ℝ) * Δy), mkPt x ((hi : ℝ) * Δy)]
      pts ++ buildPerimPointsGo T t xPeak Δx Δy (j + 1) rest := rfl

/-- Assemble the candidate polygon points from grouped columns `cols` with peak column `t` at
abscissa `xPeak`. Each column contributes 1 point if `lo = hi` and 2 points if `lo < hi`. -/
@[expose] noncomputable def buildPerimPoints (T : Terrain) (M : ℕ)
    (cols : List (ℕ × ℕ × ℕ)) (t : ℕ) (xPeak : ℝ) : List Point :=
  let Δx := (T.rightX - T.leftX) / (M : ℝ)
  let Δy := terrainHeight T / (M : ℝ)
  buildPerimPointsGo T t xPeak Δx Δy 0 cols

/-- Expansion of `buildPerimPoints` into `buildPerimPointsGo`. -/
theorem buildPerimPoints_eq_go (T : Terrain) (M : ℕ) (cols : List (ℕ × ℕ × ℕ)) (t : ℕ)
    (xPeak : ℝ) :
    buildPerimPoints T M cols t xPeak =
      buildPerimPointsGo T t xPeak ((T.rightX - T.leftX) / (M : ℝ))
        (terrainHeight T / (M : ℝ)) 0 cols := rfl

/-- Auxiliary column fold for `peakFeasibleInterval`. -/
@[expose] noncomputable def peakFoldCols (T : Terrain) (t : ℕ) (e : Fin T.m)
    (Δx Δy yTop : ℝ) (j : ℕ) (cur : Option (ℝ × ℝ)) : List (ℕ × ℕ × ℕ) → Option (ℝ × ℝ)
  | [] => cur
  | (c, _, hi) :: rest =>
    match cur with
    | none => none
    | some (lo, hiB) =>
      if j < t then
        match leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => none
        | some bLo => peakFoldCols T t e Δx Δy yTop (j + 1) (some (max lo bLo, hiB)) rest
      else if t < j then
        match rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => none
        | some bHi => peakFoldCols T t e Δx Δy yTop (j + 1) (some (lo, min hiB bHi)) rest
      else peakFoldCols T t e Δx Δy yTop (j + 1) (some (lo, hiB)) rest

@[simp] theorem peakFoldCols_nil (T : Terrain) (t : ℕ) (e : Fin T.m)
    (Δx Δy yTop : ℝ) (j : ℕ) (cur : Option (ℝ × ℝ)) :
    peakFoldCols T t e Δx Δy yTop j cur [] = cur := rfl

@[simp] theorem peakFoldCols_none (T : Terrain) (t : ℕ) (e : Fin T.m)
    (Δx Δy yTop : ℝ) (j : ℕ) (cols : List (ℕ × ℕ × ℕ)) :
    peakFoldCols T t e Δx Δy yTop j none cols = none := by
  cases cols <;> rfl

/-- Step equation of `peakFoldCols` on a `some (lo, hiB)` accumulator and `(c, loC, hi) :: rest`. -/
theorem peakFoldCols_cons_some (T : Terrain) (t : ℕ) (e : Fin T.m)
    (Δx Δy yTop : ℝ) (j c loC hi : ℕ) (lo hiB : ℝ) (rest : List (ℕ × ℕ × ℕ)) :
    peakFoldCols T t e Δx Δy yTop j (some (lo, hiB)) ((c, loC, hi) :: rest) =
      if j < t then
        match leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => none
        | some bLo => peakFoldCols T t e Δx Δy yTop (j + 1) (some (max lo bLo, hiB)) rest
      else if t < j then
        match rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e with
        | none => none
        | some bHi => peakFoldCols T t e Δx Δy yTop (j + 1) (some (lo, min hiB bHi)) rest
      else peakFoldCols T t e Δx Δy yTop (j + 1) (some (lo, hiB)) rest := rfl

/-- Exact feasible interval `[lo, hi]` for `xPeak` on terrain edge `e` given grouped columns `cols`
and peak index `t` (`cols[t] = (c_t, lo_t, hi_t)`). Returns `none` if any left/right visibility
bound is empty, else `some (lo, hi)` (feasible iff `lo ≤ hi`). -/
@[expose] noncomputable def peakFeasibleInterval (T : Terrain) (M : ℕ)
    (cols : List (ℕ × ℕ × ℕ)) (t : ℕ) (e : Fin T.m) : Option (ℝ × ℝ) :=
  let Δx := (T.rightX - T.leftX) / (M : ℝ)
  let Δy := terrainHeight T / (M : ℝ)
  match cols[t]? with
  | none => none
  | some (ct, _, hit) =>
    let xL_cell := T.leftX + (ct : ℝ) * Δx
    let xR_cell := T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx
    let yTop := (hit : ℝ) * Δy
    let (eLo, eHi) := edgeSuperlevelInterval T yTop e
    let initLo := max xL_cell eLo
    let initHi := min xR_cell eHi
    peakFoldCols T t e Δx Δy yTop 0 (some (initLo, initHi)) cols

/-- Formula for `peakFeasibleInterval` when column `t` exists in `cols`. -/
theorem peakFeasibleInterval_of_getElem? {T : Terrain} {M : ℕ} {cols : List (ℕ × ℕ × ℕ)}
    {t ct lot hit : ℕ} (e : Fin T.m) (h : cols[t]? = some (ct, lot, hit)) :
    let Δx := (T.rightX - T.leftX) / (M : ℝ)
    let Δy := terrainHeight T / (M : ℝ)
    let yTop := (hit : ℝ) * Δy
    let (eLo, eHi) := edgeSuperlevelInterval T yTop e
    peakFeasibleInterval T M cols t e =
      peakFoldCols T t e Δx Δy yTop 0
        (some (max (T.leftX + (ct : ℝ) * Δx) eLo, min (T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx) eHi))
        cols := by
  simp only [peakFeasibleInterval, h]

private theorem groupCellsByCol_spec (M : ℕ) (hM : 0 < M) :
    ∀ (idxs : List ℕ), idxs.Pairwise (· < ·) → (∀ idx ∈ idxs, idx < M * M) →
      let cols := groupCellsByCol M idxs
      cols.Pairwise (fun a b ↦ a.1 < b.1) ∧
      (∀ entry ∈ cols, entry.1 < M ∧ entry.2.1 ≤ entry.2.2 ∧ entry.2.2 < M) ∧
      (cols.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) 0) ≤ idxs.length ∧
      (∀ idx ∈ idxs, ∃ entry ∈ cols,
        entry.1 = idx / M ∧ entry.2.1 ≤ idx % M ∧ idx % M ≤ entry.2.2) ∧
      (∀ entry ∈ cols, (entry.1 * M + entry.2.1) ∈ idxs ∧ (entry.1 * M + entry.2.2) ∈ idxs) := by
  have hfold_add : ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ),
      l.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) a =
        a + l.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, zero_add]
      rw [ih (a + _), ih (if x.2.1 = x.2.2 then 1 else 2)]; omega
  intro idxs
  induction idxs with
  | nil => intro _ _; exact ⟨by simp [groupCellsByCol], by simp [groupCellsByCol],
      by simp [groupCellsByCol], by simp [groupCellsByCol], by simp [groupCellsByCol]⟩
  | cons idx rest ih =>
    intro hpw hlt
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    have hidx_lt_rest := (List.pairwise_cons.mp hpw).1
    have hidx_lt : idx < M * M := hlt idx (by simp)
    have hrest_lt : ∀ x ∈ rest, x < M * M := fun x hx ↦ hlt x (by simp [hx])
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hpw_rest hrest_lt
    set c := idx / M
    set r := idx % M
    have hc_lt : c < M := Nat.div_lt_of_lt_mul hidx_lt
    have hr_lt : r < M := Nat.mod_lt idx hM
    have hidx_rec : c * M + r = idx := by
      dsimp only [c, r]; rw [mul_comm]; exact Nat.div_add_mod idx M
    have hdef : groupCellsByCol M (idx :: rest) =
        match groupCellsByCol M rest with
        | [] => [(c, r, r)]
        | (c', lo', hi') :: tail =>
          if c = c' then (c', min r lo', max r hi') :: tail
          else (c, r, r) :: (c', lo', hi') :: tail := rfl
    dsimp only
    rw [hdef]
    cases hgrp : groupCellsByCol M rest with
    | nil =>
      refine ⟨by simp, by simp [hc_lt, hr_lt], by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨(c, r, r), by simp, rfl, le_refl _, le_refl _⟩
        · obtain ⟨e, he, _⟩ := h4 x hxr; rw [hgrp] at he; simp at he
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨by simp [hidx_rec], by simp [hidx_rec]⟩
    | cons hd tail =>
      rcases hd with ⟨c', lo', hi'⟩
      rw [hgrp] at h1 h2 h3 h4 h5
      have hc'_in : (c' * M + lo') ∈ rest ∧ (c' * M + hi') ∈ rest := h5 (c', lo', hi') (by simp)
      have hlt_first : idx < c' * M + lo' := hidx_lt_rest _ hc'_in.1
      have hc_le : c ≤ c' := by
        have hlo'_lt : lo' < M :=
          (h2 (c', lo', hi') (by simp)).2.1.trans_lt (h2 (c', lo', hi') (by simp)).2.2
        have hdiv : (c' * M + lo') / M = c' := by
          rw [mul_comm c' M, Nat.mul_add_div hM, Nat.div_eq_of_lt hlo'_lt, add_zero]
        have := Nat.div_le_div_right (c := M) hlt_first.le
        rwa [hdiv] at this
      dsimp only
      split_ifs with hceq
      · -- Same column `c = c'`: since `idx < c' * M + lo'`, we have `r < lo'`!
        have hr_lt_lo : r < lo' := by
          have : c * M + r < c * M + lo' := by rw [hidx_rec, hceq]; exact hlt_first
          omega
        have hmin_eq : min r lo' = r := min_eq_left hr_lt_lo.le
        have hmax_eq : max r hi' = hi' :=
          max_eq_right (hr_lt_lo.le.trans (h2 (c', lo', hi') (by simp)).2.1)
        rw [hmin_eq, hmax_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨(List.pairwise_cons.mp h1).1, (List.pairwise_cons.mp h1).2⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | het
          · have hhd := h2 (c', lo', hi') (by simp)
            exact ⟨hhd.1, hr_lt_lo.le.trans hhd.2.1, hhd.2.2⟩
          · exact h2 e (by simp [het])
        · simp only [List.foldl_cons, zero_add] at h3 ⊢
          rw [hfold_add tail, hfold_add tail] at h3 ⊢
          have hhd := h2 (c', lo', hi') (by simp)
          dsimp only at hhd
          have hne_rh : r ≠ hi' := by omega
          simp only [hne_rh, ↓reduceIte]
          split_ifs at h3 <;> simp <;> omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact ⟨(c', r, hi'), by simp, hceq.symm, le_refl _,
              hr_lt_lo.le.trans (h2 (c', lo', hi') (by simp)).2.1⟩
          · obtain ⟨e, he, hec, hel, heh⟩ := h4 x hxr
            rcases List.mem_cons.mp he with rfl | het
            · exact ⟨(c', r, hi'), by simp, hec, hr_lt_lo.le.trans hel, heh⟩
            · exact ⟨e, by simp [het], hec, hel, heh⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | het
          · exact ⟨by simp [← hceq, hidx_rec], by simp [hc'_in.2]⟩
          · have ⟨ha, hb⟩ := h5 e (by simp [het])
            exact ⟨by simp [ha], by simp [hb]⟩
      · -- Strictly smaller column `c < c'`:
        have hc_lt' : c < c' := lt_of_le_of_ne hc_le hceq
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, h1⟩
          rcases List.mem_cons.mp he with rfl | het
          · exact hc_lt'
          · exact hc_lt'.trans ((List.pairwise_cons.mp h1).1 e het)
        · intro e he
          rcases List.mem_cons.mp he with rfl | het
          · exact ⟨hc_lt, le_refl _, hr_lt⟩
          · exact h2 e het
        · simp only [List.foldl_cons, zero_add, ↓reduceIte] at h3 ⊢
          rw [hfold_add tail] at h3 ⊢
          simp only [List.length_cons]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact ⟨(c, r, r), by simp, rfl, le_refl _, le_refl _⟩
          · obtain ⟨e, he, hec, hel, heh⟩ := h4 x hxr
            exact ⟨e, by simp [he], hec, hel, heh⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | het
          · exact ⟨by simp [hidx_rec], by simp [hidx_rec]⟩
          · have ⟨ha, hb⟩ := h5 e het
            exact ⟨by simp [ha], by simp [hb]⟩

private theorem peakColIdx_lt {cols : List (ℕ × ℕ × ℕ)} (hne : cols ≠ []) :
    peakColIdx cols < cols.length := by
  have hgo : ∀ (l : List (ℕ × ℕ × ℕ)) (i bestI bestHi : ℕ),
      bestI < i → peakColIdxGo i bestI bestHi l < i + l.length := by
    intro l
    induction l with
    | nil => intro i bestI bestHi hlt; simp [peakColIdxGo]; omega
    | cons x rest ih =>
      intro i bestI bestHi hlt
      rcases x with ⟨c, lo, hi⟩
      unfold peakColIdxGo
      split_ifs with h
      · exact (ih (i + 1) i hi (by omega)).trans_le (by simp; omega)
      · exact (ih (i + 1) bestI bestHi (by omega)).trans_le (by simp; omega)
  cases cols with
  | nil => exact (hne rfl).elim
  | cons hd rest =>
    rcases hd with ⟨c, lo, hi⟩
    unfold peakColIdx
    exact (hgo rest 1 0 hi (by omega)).trans_le (by simp; omega)

private theorem peakColIdx_max {cols : List (ℕ × ℕ × ℕ)} (hne : cols ≠ []) :
    ∀ j : Fin cols.length,
      (cols.get j).2.2 ≤ (cols.get ⟨peakColIdx cols, peakColIdx_lt hne⟩).2.2 := by
  have hgo : ∀ (pre suf : List (ℕ × ℕ × ℕ)) (bestI bestHi : ℕ)
      (hb : bestI < pre.length)
      (hbest : (pre.get ⟨bestI, hb⟩).2.2 = bestHi)
      (hpre_max : ∀ k : Fin pre.length, (pre.get k).2.2 ≤ bestHi),
      let r := peakColIdxGo pre.length bestI bestHi suf
      ∃ (hr : r < (pre ++ suf).length),
        ∀ k : Fin (pre ++ suf).length,
          ((pre ++ suf).get k).2.2 ≤ ((pre ++ suf).get ⟨r, hr⟩).2.2 := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro bestI bestHi hb hbest hpre_max
      have hr : bestI < (pre ++ []).length := by simpa using hb
      refine ⟨hr, fun k ↦ ?_⟩
      have hk : k.val < pre.length := by simpa using k.isLt
      have hg1 : (pre ++ []).get k = pre.get ⟨k.val, hk⟩ := by
        simp only [List.get_eq_getElem, List.append_nil]
      have hg2 : (pre ++ []).get ⟨bestI, hr⟩ = pre.get ⟨bestI, hb⟩ := by
        simp only [List.get_eq_getElem, List.append_nil]
      change ((pre ++ []).get k).2.2 ≤ ((pre ++ []).get ⟨bestI, hr⟩).2.2
      rw [hg1, hg2, hbest]
      exact hpre_max ⟨k.val, hk⟩
    | cons x rest ih =>
      intro bestI bestHi hb hbest hpre_max
      rcases x with ⟨c, lo, hi⟩
      let pre' := pre ++ [(c, lo, hi)]
      have hlen_p : pre'.length = pre.length + 1 := by simp [pre']
      have happ_eq : pre' ++ rest = pre ++ (c, lo, hi) :: rest := by simp [pre']
      have hgo_eq : peakColIdxGo pre.length bestI bestHi ((c, lo, hi) :: rest) =
          if bestHi < hi then peakColIdxGo pre'.length pre.length hi rest
          else peakColIdxGo pre'.length bestI bestHi rest := by
        simp only [peakColIdxGo, hlen_p]
      dsimp only
      rw [hgo_eq]
      split_ifs with hlt
      · have hb' : pre.length < pre'.length := by simp [pre']
        have hbest' : (pre'.get ⟨pre.length, hb'⟩).2.2 = hi := by
          simp [pre', List.get_eq_getElem]
        have hpre' : ∀ k : Fin pre'.length, (pre'.get k).2.2 ≤ hi := by
          intro k
          by_cases hk : k.val < pre.length
          · have hg : pre'.get k = pre.get ⟨k.val, hk⟩ := by
              simp only [pre', List.get_eq_getElem]; rw [List.getElem_append_left hk]
            rw [hg]; exact (hpre_max ⟨k.val, hk⟩).trans hlt.le
          · have hkeq : k.val = pre.length := by
              have hklt : k.val < pre.length + 1 := hlen_p ▸ k.isLt; omega
            have hg : pre'.get k = (c, lo, hi) := by
              simp only [pre', List.get_eq_getElem]
              rw [List.getElem_append_right (by omega)]; simp [hkeq]
            rw [hg]
        obtain ⟨hr, hmax⟩ := ih pre' pre.length hi hb' hbest' hpre'
        refine ⟨happ_eq ▸ hr, fun k ↦ ?_⟩
        have h1 := hmax ⟨k.val, happ_eq.symm ▸ k.isLt⟩
        simpa only [List.get_eq_getElem, happ_eq] using h1
      · have hb' : bestI < pre'.length := by simp [pre']; omega
        have hbest' : (pre'.get ⟨bestI, hb'⟩).2.2 = bestHi := by
          have hg : pre'.get ⟨bestI, hb'⟩ = pre.get ⟨bestI, hb⟩ := by
            simp only [pre', List.get_eq_getElem]; rw [List.getElem_append_left hb]
          rw [hg]; exact hbest
        have hpre' : ∀ k : Fin pre'.length, (pre'.get k).2.2 ≤ bestHi := by
          intro k
          by_cases hk : k.val < pre.length
          · have hg : pre'.get k = pre.get ⟨k.val, hk⟩ := by
              simp only [pre', List.get_eq_getElem]; rw [List.getElem_append_left hk]
            rw [hg]; exact hpre_max ⟨k.val, hk⟩
          · have hkeq : k.val = pre.length := by
              have hklt : k.val < pre.length + 1 := hlen_p ▸ k.isLt; omega
            have hg : pre'.get k = (c, lo, hi) := by
              simp only [pre', List.get_eq_getElem]
              rw [List.getElem_append_right (by omega)]; simp [hkeq]
            rw [hg]; dsimp only; omega
        obtain ⟨hr, hmax⟩ := ih pre' bestI bestHi hb' hbest' hpre'
        refine ⟨happ_eq ▸ hr, fun k ↦ ?_⟩
        have h1 := hmax ⟨k.val, happ_eq.symm ▸ k.isLt⟩
        simpa only [List.get_eq_getElem, happ_eq] using h1
  cases cols with
  | nil => exact (hne rfl).elim
  | cons hd rest =>
    rcases hd with ⟨c, lo, hi⟩
    obtain ⟨hr, hmax⟩ := hgo [(c, lo, hi)] rest 0 hi (by simp) rfl
      (fun k ↦ by
        have hk0 : k.val = 0 := by have hklt : k.val < 1 := k.isLt; omega
        have : k = ⟨0, by simp⟩ := Fin.ext hk0
        subst this; exact le_refl _)
    exact fun j ↦ hmax j

private theorem buildPerimPoints_length (T : Terrain) (M : ℕ) (cols : List (ℕ × ℕ × ℕ))
    (t : ℕ) (xPeak : ℝ) :
    (buildPerimPoints T M cols t xPeak).length =
      cols.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) 0 := by
  have hfold_add : ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ),
      l.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) a =
        a + l.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, zero_add]
      rw [ih (a + _), ih (if x.2.1 = x.2.2 then 1 else 2)]; omega
  have hgo : ∀ (j : ℕ) (l : List (ℕ × ℕ × ℕ)),
      (buildPerimPointsGo T t xPeak ((T.rightX - T.leftX) / (M : ℝ)) (terrainHeight T / (M : ℝ))
        j l).length = l.foldl (fun acc e ↦ acc + if e.2.1 = e.2.2 then 1 else 2) 0 := by
    intro j l
    induction l generalizing j with
    | nil => simp [buildPerimPointsGo]
    | cons x rest ih =>
      rcases x with ⟨c, lo, hi⟩
      simp only [buildPerimPointsGo, List.length_append, List.foldl_cons, zero_add]
      rw [ih (j + 1)]
      have h1 := hfold_add rest 1
      have h2 := hfold_add rest 2
      by_cases hlh : lo = hi <;>
        simp only [hlh, ↓reduceIte, List.length_cons, List.length_nil] <;> omega
  exact hgo 0 cols

private theorem mem_buildPerimPoints_iff (T : Terrain) (M : ℕ) (cols : List (ℕ × ℕ × ℕ))
    (t : ℕ) (xPeak : ℝ) (p : Point) :
    let Δx := (T.rightX - T.leftX) / (M : ℝ)
    let Δy := terrainHeight T / (M : ℝ)
    p ∈ buildPerimPoints T M cols t xPeak ↔
      ∃ (j : Fin cols.length),
        let (c, lo, hi) := cols.get j
        let x := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
                 else if j.val = t then xPeak
                 else T.leftX + (c : ℝ) * Δx
        p = mkPt x ((lo : ℝ) * Δy) ∨ p = mkPt x ((hi : ℝ) * Δy) := by
  intro Δx Δy
  have hgo : ∀ (base : ℕ) (l : List (ℕ × ℕ × ℕ)),
      p ∈ buildPerimPointsGo T t xPeak Δx Δy base l ↔
        ∃ (j : Fin l.length),
          let (c, lo, hi) := l.get j
          let x := if base + j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
                   else if base + j.val = t then xPeak
                   else T.leftX + (c : ℝ) * Δx
          p = mkPt x ((lo : ℝ) * Δy) ∨ p = mkPt x ((hi : ℝ) * Δy) := by
    intro base l
    induction l generalizing base with
    | nil => simp [buildPerimPointsGo]
    | cons hd rest ih =>
      rcases hd with ⟨c, lo, hi⟩
      simp only [buildPerimPointsGo, List.mem_append, ih (base + 1)]
      constructor
      · rintro (h1 | ⟨j, hj⟩)
        · refine ⟨⟨0, by simp⟩, ?_⟩
          simp only [List.get_eq_getElem, List.getElem_cons_zero, add_zero]
          by_cases hlh : lo = hi
          · subst hlh; simp only [↓reduceIte, List.mem_singleton] at h1; exact Or.inl h1
          · simp only [hlh, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1; exact h1
        · refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
          have hadd : base + (j.val + 1) = base + 1 + j.val := by omega
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, hadd] using hj
      · rintro ⟨j, hj⟩
        by_cases hj0 : j.val = 0
        · left
          have hjeq : j = ⟨0, by simp⟩ := Fin.ext hj0
          subst hjeq
          simp only [List.get_eq_getElem, List.getElem_cons_zero, add_zero] at hj
          by_cases hlh : lo = hi
          · subst hlh; simp only [↓reduceIte, List.mem_singleton]
            rcases hj with h | h <;> exact h
          · simp only [hlh, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
            exact hj
        · right
          have hj_lt : j.val - 1 < rest.length := by have := j.isLt; simp at this; omega
          refine ⟨⟨j.val - 1, hj_lt⟩, ?_⟩
          have hadd : base + 1 + (j.val - 1) = base + j.val := by omega
          have hget : ((c, lo, hi) :: rest).get j = rest.get ⟨j.val - 1, hj_lt⟩ := by
            simp only [List.get_eq_getElem]
            rcases j with ⟨jv, hjv⟩; simp only at hj0
            cases jv with | zero => omega | succ j' => rfl
          rw [hget] at hj
          simpa only [hadd] using hj
  simpa [buildPerimPoints] using hgo 0 cols

/-- Characterization of `peakFeasibleInterval` for a fixed edge `e`:
`peakFeasibleInterval T M cols t e = some (lo, hi)` with `x ∈ Icc lo hi` iff `x` lies in
`[X_ct, X_{ct+1}]`, lies on edge `e` with `yTop ≤ T.upperEnv x`, AND `(x, yTop)` sees every top
non-peak column point (`j ≠ t`). -/
theorem peakFeasibleInterval_spec {T : Terrain} {M : ℕ} {cols : List (ℕ × ℕ × ℕ)}
    {t : ℕ} (ht : t < cols.length) {e : Fin T.m}
    (hcols_pw : cols.Pairwise (fun a b ↦ a.1 < b.1))
    (ht_max : ∀ j : Fin cols.length, (cols.get j).2.2 ≤ (cols.get ⟨t, ht⟩).2.2)
    (hM : 0 < M) (hHT : 0 ≤ terrainHeight T)
    (hnonpeak_reg : ∀ j : Fin cols.length, j.val ≠ t →
      let Δx := (T.rightX - T.leftX) / (M : ℝ)
      let Δy := terrainHeight T / (M : ℝ)
      let (c, _, hi) := cols.get j
      let x := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
      mkPt x ((hi : ℝ) * Δy) ∈ T.region)
    {x : ℝ} (he1 : T.xs ⟨e.val, by omega⟩ ≤ x) (he2 : x ≤ T.xs ⟨e.val + 1, by omega⟩) :
    let Δx := (T.rightX - T.leftX) / (M : ℝ)
    let Δy := terrainHeight T / (M : ℝ)
    let (ct, _, hit) := cols.get ⟨t, ht⟩
    let yTop := (hit : ℝ) * Δy
    (∃ lo hi, peakFeasibleInterval T M cols t e = some (lo, hi) ∧ lo ≤ x ∧ x ≤ hi) ↔
      (T.leftX + (ct : ℝ) * Δx ≤ x ∧ x ≤ T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx ∧
       yTop ≤ T.upperEnv x ∧
       ∀ j : Fin cols.length, j.val ≠ t →
         let (c, _, hi) := cols.get j
         let xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
         T.Visible (mkPt xj ((hi : ℝ) * Δy)) (mkPt x yTop)) := by
  intro Δx Δy
  set ct := (cols.get ⟨t, ht⟩).1
  set hit := (cols.get ⟨t, ht⟩).2.2
  set yTop := (hit : ℝ) * Δy
  have hΔx_pos : 0 < Δx := div_pos (sub_pos.mpr T.leftX_lt_rightX) (Nat.cast_pos.mpr hM)
  have hΔy_nn : 0 ≤ Δy := div_nonneg hHT (Nat.cast_pos.mpr hM).le
  have hget_t : cols[t]? = some (cols.get ⟨t, ht⟩) := by
    rw [List.getElem?_eq_getElem ht]; rfl
  have hfold : ∀ (base : ℕ) (l : List (ℕ × ℕ × ℕ)) (hsub : ∀ k : Fin l.length,
        ∃ (hk : base + k.val < cols.length), l.get k = cols.get ⟨base + k.val, hk⟩)
      (cur : Option (ℝ × ℝ)),
      (∃ lo hi, peakFoldCols T t e Δx Δy yTop base cur l = some (lo, hi) ∧
          lo ≤ x ∧ x ≤ hi) ↔
        (∃ lo0 hi0, cur = some (lo0, hi0) ∧ lo0 ≤ x ∧ x ≤ hi0) ∧
        ∀ k : Fin l.length,
          let (c, _, hi) := l.get k
          (base + k.val < t →
            ∃ bLo, leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e =
              some bLo ∧ bLo ≤ x) ∧
          (t < base + k.val →
            ∃ bHi, rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi : ℝ) * Δy) yTop e =
              some bHi ∧ x ≤ bHi) := by
    intro base l
    induction l generalizing base with
    | nil =>
      intro _ cur
      simp [peakFoldCols]
    | cons hd rest ih =>
      intro hsub cur
      rcases hd with ⟨c, lo_r, hi_r⟩
      have hsub_rest : ∀ k : Fin rest.length,
          ∃ (hk : base + 1 + k.val < cols.length),
            rest.get k = cols.get ⟨base + 1 + k.val, hk⟩ := by
        intro k
        obtain ⟨hk, hkeq⟩ := hsub ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        have hk' : base + 1 + k.val < cols.length := by dsimp at hk; omega
        refine ⟨hk', ?_⟩
        have hget : ((c, lo_r, hi_r) :: rest).get ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ =
            rest.get k := rfl
        rw [← hget, hkeq]; congr 1; exact Fin.ext (by dsimp; omega)
      unfold peakFoldCols
      cases cur with
      | none =>
        constructor
        · rintro ⟨_, _, h, _⟩; dsimp only at h; cases h
        · rintro ⟨⟨_, _, h, _⟩, _⟩; cases h
      | some p =>
        rcases p with ⟨lo0, hi0⟩
        split_ifs with hlt hgt
        · cases hb : leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx)
              ((hi_r : ℝ) * Δy) yTop e with
          | none =>
            constructor
            · rintro ⟨_, _, h, _⟩; dsimp only at h; cases h
            · rintro ⟨_, hall⟩
              obtain ⟨bLo, hbLo, _⟩ := (hall ⟨0, by simp⟩).1 (by dsimp; omega)
              rw [hb] at hbLo; cases hbLo
          | some bLo =>
            rw [ih (base + 1) hsub_rest (some (max lo0 bLo, hi0))]
            constructor
            · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hrest⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              have hmax := max_le_iff.mp h2
              refine ⟨⟨lo0, hi0, rfl, hmax.1, h3⟩, fun k ↦ ?_⟩
              by_cases hk0 : k.val = 0
              · have : k = ⟨0, by simp⟩ := Fin.ext hk0; subst this
                exact ⟨fun _ ↦ ⟨bLo, hb, hmax.2⟩, fun hgt' ↦ by dsimp at hgt'; omega⟩
              · have hkl : k.val - 1 < rest.length := by have := k.isLt; simp at this; omega
                have hget : ((c, lo_r, hi_r) :: rest).get k = rest.get ⟨k.val - 1, hkl⟩ := by
                  simp only [List.get_eq_getElem]
                  rcases k with ⟨kv, hkv⟩; simp only at hk0
                  cases kv with | zero => omega | succ k' => rfl
                have hadd : base + 1 + (k.val - 1) = base + k.val := by omega
                rw [hget]; simpa only [hadd] using hrest ⟨k.val - 1, hkl⟩
            · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hall⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨bLo', hb', hb'le⟩ := (hall ⟨0, by simp⟩).1 (by dsimp; omega)
              rw [hb, Option.some.injEq] at hb'; subst hb'
              refine ⟨⟨max lo0 bLo, hi0, rfl, max_le h2 hb'le, h3⟩, fun k ↦ ?_⟩
              have hadd : base + 1 + k.val = base + (k.val + 1) := by omega
              have hget : rest.get k =
                  ((c, lo_r, hi_r) :: rest).get ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := rfl
              rw [hget, hadd]; exact hall ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        · cases hb : rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hi_r : ℝ) * Δy) yTop e with
          | none =>
            constructor
            · rintro ⟨_, _, h, _⟩; dsimp only at h; cases h
            · rintro ⟨_, hall⟩
              obtain ⟨bHi, hbHi, _⟩ := (hall ⟨0, by simp⟩).2 (by dsimp; omega)
              rw [hb] at hbHi; cases hbHi
          | some bHi =>
            rw [ih (base + 1) hsub_rest (some (lo0, min hi0 bHi))]
            constructor
            · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hrest⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              have hmin := le_min_iff.mp h3
              refine ⟨⟨lo0, hi0, rfl, h2, hmin.1⟩, fun k ↦ ?_⟩
              by_cases hk0 : k.val = 0
              · have : k = ⟨0, by simp⟩ := Fin.ext hk0; subst this
                exact ⟨fun hlt' ↦ by dsimp at hlt'; omega, fun _ ↦ ⟨bHi, hb, hmin.2⟩⟩
              · have hkl : k.val - 1 < rest.length := by have := k.isLt; simp at this; omega
                have hget : ((c, lo_r, hi_r) :: rest).get k = rest.get ⟨k.val - 1, hkl⟩ := by
                  simp only [List.get_eq_getElem]
                  rcases k with ⟨kv, hkv⟩; simp only at hk0
                  cases kv with | zero => omega | succ k' => rfl
                have hadd : base + 1 + (k.val - 1) = base + k.val := by omega
                rw [hget]; simpa only [hadd] using hrest ⟨k.val - 1, hkl⟩
            · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hall⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨bHi', hb', hb'ge⟩ := (hall ⟨0, by simp⟩).2 (by dsimp; omega)
              rw [hb, Option.some.injEq] at hb'; subst hb'
              refine ⟨⟨lo0, min hi0 bHi, rfl, h2, le_min h3 hb'ge⟩, fun k ↦ ?_⟩
              have hadd : base + 1 + k.val = base + (k.val + 1) := by omega
              have hget : rest.get k =
                  ((c, lo_r, hi_r) :: rest).get ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := rfl
              rw [hget, hadd]; exact hall ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        · rw [ih (base + 1) hsub_rest (some (lo0, hi0))]
          constructor
          · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hrest⟩
            refine ⟨⟨lo1, hi1, h1, h2, h3⟩, fun k ↦ ?_⟩
            by_cases hk0 : k.val = 0
            · have : k = ⟨0, by simp⟩ := Fin.ext hk0; subst this
              exact ⟨fun h1' ↦ by dsimp at h1'; omega, fun h2' ↦ by dsimp at h2'; omega⟩
            · have hkl : k.val - 1 < rest.length := by have := k.isLt; simp at this; omega
              have hget : ((c, lo_r, hi_r) :: rest).get k = rest.get ⟨k.val - 1, hkl⟩ := by
                simp only [List.get_eq_getElem]
                rcases k with ⟨kv, hkv⟩; simp only at hk0
                cases kv with | zero => omega | succ k' => rfl
              have hadd : base + 1 + (k.val - 1) = base + k.val := by omega
              rw [hget]; simpa only [hadd] using hrest ⟨k.val - 1, hkl⟩
          · rintro ⟨⟨lo1, hi1, h1, h2, h3⟩, hall⟩
            refine ⟨⟨lo1, hi1, h1, h2, h3⟩, fun k ↦ ?_⟩
            have hadd : base + 1 + k.val = base + (k.val + 1) := by omega
            have hget : rest.get k =
                ((c, lo_r, hi_r) :: rest).get ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := rfl
            rw [hget, hadd]; exact hall ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  unfold peakFeasibleInterval
  dsimp only
  rw [hget_t]
  dsimp only
  rw [hfold 0 cols (fun k ↦ ⟨by simp only [zero_add]; exact k.isLt, by simp only [zero_add]⟩) _]
  simp only [zero_add]
  have hsuper := edgeSuperlevelInterval_iff (T := T) (y := yTop) (e := e) he1 he2
  constructor
  · rintro ⟨⟨lo0, hi0, h0, hlo0, hhi0⟩, hbounds⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have ⟨hxL, heLo⟩ := max_le_iff.mp hlo0
    have ⟨hxR, heHi⟩ := le_min_iff.mp hhi0
    have hyTop_ok : yTop ≤ T.upperEnv x := hsuper.mpr ⟨heLo, heHi⟩
    refine ⟨hxL, hxR, hyTop_ok, fun j hne ↦ ?_⟩
    have hreg := hnonpeak_reg j hne
    have hy_le : ((cols.get j).2.2 : ℝ) * Δy ≤ yTop :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht_max j)) hΔy_nn
    have hpw := List.pairwise_iff_get.mp hcols_pw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc_lt : (cols.get j).1 < ct := hpw j ⟨t, ht⟩ (Fin.lt_def.mpr hlt)
      have hx_le : T.leftX + (((cols.get j).1 + 1 : ℕ) : ℝ) * Δx ≤ x := by
        have h1 : (((cols.get j).1 + 1 : ℕ) : ℝ) ≤ (ct : ℝ) := Nat.cast_le.mpr (by omega)
        have hm := mul_le_mul_of_nonneg_right h1 hΔx_pos.le
        linarith
      simp only [hlt, ↓reduceIte] at hreg ⊢
      exact (leftVisLowerBound_iff hreg hy_le he1 he2 hx_le hyTop_ok).mpr ((hbounds j).1 hlt)
    · have hc_gt : ct < (cols.get j).1 := hpw ⟨t, ht⟩ j (Fin.lt_def.mpr hgt)
      have hx_ge : x ≤ T.leftX + ((cols.get j).1 : ℝ) * Δx := by
        have h1 : ((ct + 1 : ℕ) : ℝ) ≤ ((cols.get j).1 : ℝ) := Nat.cast_le.mpr (by omega)
        have hm := mul_le_mul_of_nonneg_right h1 hΔx_pos.le
        linarith
      have hnot : ¬ j.val < t := by omega
      simp only [hnot, ↓reduceIte] at hreg ⊢
      exact ((rightVisUpperBound_iff hreg hy_le he1 he2 hx_ge hyTop_ok).mpr
        ((hbounds j).2 hgt)).symm
  · rintro ⟨hxL, hxR, hyTop_ok, hvis⟩
    have ⟨heLo, heHi⟩ := hsuper.mp hyTop_ok
    refine ⟨⟨_, _, rfl, max_le hxL heLo, le_min hxR heHi⟩, fun j ↦ ?_⟩
    have hpw := List.pairwise_iff_get.mp hcols_pw
    have hy_le : ((cols.get j).2.2 : ℝ) * Δy ≤ yTop :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht_max j)) hΔy_nn
    constructor
    · intro hlt
      have hne : j.val ≠ t := by omega
      have hreg := hnonpeak_reg j hne
      have hc_lt : (cols.get j).1 < ct := hpw j ⟨t, ht⟩ (Fin.lt_def.mpr hlt)
      have hx_le : T.leftX + (((cols.get j).1 + 1 : ℕ) : ℝ) * Δx ≤ x := by
        have h1 : (((cols.get j).1 + 1 : ℕ) : ℝ) ≤ (ct : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
      have hv := hvis j hne
      simp only [hlt, ↓reduceIte] at hreg hv
      exact (leftVisLowerBound_iff hreg hy_le he1 he2 hx_le hyTop_ok).mp hv
    · intro hgt
      have hne : j.val ≠ t := by omega
      have hreg := hnonpeak_reg j hne
      have hc_gt : ct < (cols.get j).1 := hpw ⟨t, ht⟩ j (Fin.lt_def.mpr hgt)
      have hx_ge : x ≤ T.leftX + ((cols.get j).1 : ℝ) * Δx := by
        have h1 : ((ct + 1 : ℕ) : ℝ) ≤ ((cols.get j).1 : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
      have hnot : ¬ j.val < t := by omega
      have hv := hvis j hne
      simp only [hnot, ↓reduceIte] at hreg hv
      exact (rightVisUpperBound_iff hreg hy_le he1 he2 hx_ge hyTop_ok).mp hv.symm

private theorem visible_lower_endpoints {T : Terrain} {a b : Point} {ya yb : ℝ}
    (hab : T.Visible a b) (hya0 : 0 ≤ ya) (hya1 : ya ≤ a 1) (hyb0 : 0 ≤ yb) (hyb1 : yb ≤ b 1) :
    T.Visible (mkPt (a 0) ya) (mkPt (b 0) yb) := by
  intro r hr
  obtain ⟨u, ⟨hu0, hu1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
  simp only [mkPt_zero, mkPt_one] at hrx hry
  have htop_mem : (1 - u) • a + u • b ∈ segment ℝ a b :=
    ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, by ring, rfl⟩
  have hreg_top := hab htop_mem
  have hx_eq : r 0 = ((1 - u) • a + u • b) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hy_le : r 1 ≤ ((1 - u) • a + u • b) 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hya1 (sub_nonneg.mpr hu1)
    have h2 := mul_le_mul_of_nonneg_left hyb1 hu0
    linarith
  have hy_nn : 0 ≤ r 1 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hu1) hya0
    have h2 := mul_nonneg hu0 hyb0
    linarith
  exact ⟨hx_eq ▸ hreg_top.1, hx_eq ▸ hreg_top.2.1, hy_nn,
    hy_le.trans (hx_eq ▸ hreg_top.2.2.2)⟩

private theorem peakFeasibleInterval_sub_edge {T : Terrain} {M : ℕ} {cols : List (ℕ × ℕ × ℕ)}
    {t : ℕ} (ht : t < cols.length) {e : Fin T.m} {lo hi xCand : ℝ}
    (hpi_eq : peakFeasibleInterval T M cols t e = some (lo, hi))
    (hxCand : xCand ∈ Icc lo hi) :
    T.xs ⟨e.val, by omega⟩ ≤ xCand ∧ xCand ≤ T.xs ⟨e.val + 1, by omega⟩ := by
  set Δx := (T.rightX - T.leftX) / (M : ℝ)
  set Δy := terrainHeight T / (M : ℝ)
  set ct := (cols.get ⟨t, ht⟩).1
  set hit := (cols.get ⟨t, ht⟩).2.2
  set yTop := (hit : ℝ) * Δy
  have hsuper_sub : (edgeSuperlevelInterval T yTop e).1 ≤ (edgeSuperlevelInterval T yTop e).2 →
      T.xs ⟨e.val, by omega⟩ ≤ (edgeSuperlevelInterval T yTop e).1 ∧
      (edgeSuperlevelInterval T yTop e).2 ≤ T.xs ⟨e.val + 1, by omega⟩ := by
    rw [edgeSuperlevelInterval_eq_formula]; dsimp only
    have hdx : 0 < T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩ :=
      sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp; omega)))
    split_ifs with h1 h2 h3
    · intro _; exact ⟨le_refl _, le_refl _⟩
    · intro _
      have hdy : 0 < T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩ := by
        linarith [h2.1, h2.2]
      have hu0 : 0 ≤ (yTop - T.ys ⟨e.val, by omega⟩) /
          (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) :=
        div_nonneg (by linarith [h2.1]) hdy.le
      exact ⟨by linarith [mul_nonneg hdx.le hu0], le_refl _⟩
    · intro _
      have hdy : 0 < T.ys ⟨e.val, by omega⟩ - T.ys ⟨e.val + 1, by omega⟩ := by
        linarith [h3.1, h3.2]
      have hu1 : (T.ys ⟨e.val, by omega⟩ - yTop) /
          (T.ys ⟨e.val, by omega⟩ - T.ys ⟨e.val + 1, by omega⟩) ≤ 1 :=
        (div_le_one hdy).mpr (by linarith [h3.2])
      exact ⟨le_refl _, by linarith [mul_le_mul_of_nonneg_left hu1 hdx.le]⟩
    · intro hbad; linarith
  have hfold_mono : ∀ (base : ℕ) (l : List (ℕ × ℕ × ℕ)) (a0 b0 a1 b1 : ℝ),
      peakFoldCols T t e Δx Δy yTop base (some (a0, b0)) l = some (a1, b1) →
      a0 ≤ a1 ∧ b1 ≤ b0 := by
    intro base l
    induction l generalizing base with
    | nil =>
      intro a0 b0 a1 b1 h; simp only [peakFoldCols, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.le, h.2.ge⟩
    | cons hd rest ih =>
      rcases hd with ⟨c, _, hr⟩
      intro a0 b0 a1 b1 h
      unfold peakFoldCols at h
      split_ifs at h with hlt hgt
      · cases hb : leftVisLowerBound T (T.leftX + ((c + 1 : ℕ) : ℝ) * Δx)
            ((hr : ℝ) * Δy) yTop e with
        | none =>
          rw [hb] at h; dsimp only at h; cases h
        | some bLo =>
          rw [hb] at h
          have ⟨h1, h2⟩ := ih (base + 1) (max a0 bLo) b0 a1 b1 h
          exact ⟨(le_max_left _ _).trans h1, h2⟩
      · cases hb : rightVisUpperBound T (T.leftX + (c : ℝ) * Δx) ((hr : ℝ) * Δy) yTop e with
        | none =>
          rw [hb] at h; dsimp only at h; cases h
        | some bHi =>
          rw [hb] at h
          have ⟨h1, h2⟩ := ih (base + 1) a0 (min b0 bHi) a1 b1 h
          exact ⟨h1, h2.trans (min_le_left _ _)⟩
      · exact ih (base + 1) a0 b0 a1 b1 h
  have hpi_unfold : peakFoldCols T t e Δx Δy yTop 0
      (some (max (T.leftX + (ct : ℝ) * Δx) (edgeSuperlevelInterval T yTop e).1,
        min (T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx) (edgeSuperlevelInterval T yTop e).2))
      cols = some (lo, hi) := by
    unfold peakFeasibleInterval at hpi_eq
    have hgt_t : cols[t]? = some (cols.get ⟨t, ht⟩) := by
      rw [List.getElem?_eq_getElem ht]; rfl
    simpa only [hgt_t] using hpi_eq
  have ⟨hlo_ge, hhi_le⟩ := hfold_mono 0 cols _ _ lo hi hpi_unfold
  have he_le : (edgeSuperlevelInterval T yTop e).1 ≤ (edgeSuperlevelInterval T yTop e).2 :=
    ((le_max_right _ _).trans hlo_ge).trans
      ((hxCand.1.trans hxCand.2).trans (hhi_le.trans (min_le_right _ _)))
  have ⟨hs1, hs2⟩ := hsuper_sub he_le
  exact ⟨hs1.trans (((le_max_right _ _).trans hlo_ge).trans hxCand.1),
    hxCand.2.trans (hhi_le.trans ((min_le_right _ _).trans hs2))⟩

private theorem exists_perim_cell_witness_ge2 {T : Terrain} {k k_eff M : ℕ} {ε : ℝ}
    (hHT_pos : 0 < terrainHeight T) (hM_pos : 0 < M)
    {vs : List Point} (hvs : IsConvexPolygonInTerrain T k_eff vs)
    (hvs_gt : (1 - ε / 2) * maxKGonPerimeter T k < polyPerimeter vs)
    (hpad_loss : 4 * ((T.rightX - T.leftX) / (M : ℝ)) + 4 * (terrainHeight T / (M : ℝ)) ≤
      (ε / 2) * maxKGonPerimeter T k)
    {cellCol cellRow : Point → ℕ}
    (hcell_bounds : ∀ p ∈ vs,
      cellCol p < M ∧ cellRow p < M ∧ cellCol p * M + cellRow p < M * M ∧
      T.leftX + (cellCol p : ℝ) * ((T.rightX - T.leftX) / (M : ℝ)) ≤ p 0 ∧
      p 0 ≤ T.leftX + ((cellCol p + 1 : ℕ) : ℝ) * ((T.rightX - T.leftX) / (M : ℝ)) ∧
      (cellRow p : ℝ) * (terrainHeight T / (M : ℝ)) ≤ p 1 ∧
      p 1 ≤ ((cellRow p + 1 : ℕ) : ℝ) * (terrainHeight T / (M : ℝ)))
    {idxs' : List ℕ}
    (hidxs_pw : idxs'.Pairwise (· < ·))
    (hlen2 : 2 ≤ idxs'.length)
    (hidxs_len_le : idxs'.length ≤ k_eff)
    (hidxs_lt : ∀ x ∈ idxs', x < M * M)
    (hidxs_mem : ∀ x, x ∈ idxs' ↔ ∃ p ∈ vs, cellCol p * M + cellRow p = x) :
    ∃ (idxs : List ℕ) (e : Fin T.m) (lo hi : ℝ),
      idxs.Pairwise (· < ·) ∧
      2 ≤ idxs.length ∧ idxs.length ≤ k_eff ∧
      (∀ idx ∈ idxs, idx < M * M) ∧
      let cols := groupCellsByCol M idxs
      let t := peakColIdx cols
      peakFeasibleInterval T M cols t e = some (lo, hi) ∧
      lo ≤ hi ∧
      ∀ xCand ∈ Icc lo hi,
        let pts := buildPerimPoints T M cols t xCand
        let ws := andrewHull (lexSortDedup pts)
        (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) ∧
        IsConvexPolygonInTerrain T k_eff ws ∧
        (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws := by
  set Δx := (T.rightX - T.leftX) / (M : ℝ)
  set Δy := terrainHeight T / (M : ℝ)
  have hΔx_pos : 0 < Δx := div_pos (sub_pos.mpr T.leftX_lt_rightX) (Nat.cast_pos.mpr hM_pos)
  have hΔy_pos : 0 < Δy := div_pos hHT_pos (Nat.cast_pos.mpr hM_pos)
  have hHT_nn : 0 ≤ terrainHeight T := hHT_pos.le
  set cols := groupCellsByCol M idxs'
  obtain ⟨hcols_pw, hcols_bd, hcols_cnt, hcols_cov, hcols_back⟩ :=
    groupCellsByCol_spec M hM_pos idxs' hidxs_pw hidxs_lt
  have hcols_ne : cols ≠ [] := by
    intro h0
    have hne_i : idxs' ≠ [] := by intro h'; rw [h'] at hlen2; simp at hlen2
    obtain ⟨x, hx⟩ : ∃ x, x ∈ idxs' := ⟨idxs'.head hne_i, List.head_mem hne_i⟩
    obtain ⟨e, he, _⟩ := hcols_cov x hx
    change e ∈ cols at he
    rw [h0] at he; simp at he
  set t := peakColIdx cols
  have ht_lt : t < cols.length := peakColIdx_lt hcols_ne
  have ht_max := peakColIdx_max hcols_ne
  set ct := (cols.get ⟨t, ht_lt⟩).1
  set lot := (cols.get ⟨t, ht_lt⟩).2.1
  set hit := (cols.get ⟨t, ht_lt⟩).2.2
  set yTop := (hit : ℝ) * Δy
  have hpeak_idx_in : ct * M + hit ∈ idxs' := (hcols_back _ (List.get_mem cols ⟨t, ht_lt⟩)).2
  obtain ⟨pPeak, hpPeak_mem, hpPeak_idx⟩ := (hidxs_mem _).mp hpeak_idx_in
  have hpPeak_col : cellCol pPeak = ct := by
    have hr1 := (hcell_bounds pPeak hpPeak_mem).2.1
    have hr2 := (hcols_bd _ (List.get_mem cols ⟨t, ht_lt⟩)).2.2
    have h1 : (cellCol pPeak * M + cellRow pPeak) / M = cellCol pPeak := by
      rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr1, add_zero]
    have h2 : (ct * M + hit) / M = ct := by
      rw [mul_comm ct M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr2, add_zero]
    rw [← h1, hpPeak_idx, h2]
  have hpPeak_row : cellRow pPeak = hit := by
    have hr1 := (hcell_bounds pPeak hpPeak_mem).2.1
    have hr2 := (hcols_bd _ (List.get_mem cols ⟨t, ht_lt⟩)).2.2
    have h1 : (cellCol pPeak * M + cellRow pPeak) % M = cellRow pPeak := by
      rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
    have h2 : (ct * M + hit) % M = hit := by
      rw [mul_comm ct M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
    rw [← h1, hpPeak_idx, h2]
  set xPeak0 := pPeak 0
  have hpPeak_bd := hcell_bounds pPeak hpPeak_mem
  rw [hpPeak_col, hpPeak_row] at hpPeak_bd
  have hpPeak_reg := hvs.2.2 (subset_convexHull ℝ _ hpPeak_mem)
  set Q_down := downwardClosure (convexHull ℝ {p | p ∈ vs})
  have hQd_conv : Convex ℝ Q_down := convex_downwardClosure (convex_convexHull ℝ _)
  have hQd_reg : Q_down ⊆ T.region := downwardClosure_subset_terrain hvs.2.2
  have hnonpeak_Qd : ∀ j : Fin cols.length, j.val ≠ t →
      let (c, lo, hi) := cols.get j
      let xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
      mkPt xj ((hi : ℝ) * Δy) ∈ Q_down ∧ mkPt xj ((lo : ℝ) * Δy) ∈ Q_down := by
    intro j hne
    set c := (cols.get j).1; set lo := (cols.get j).2.1; set hi := (cols.get j).2.2
    set xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
    have hhi_in : c * M + hi ∈ idxs' := (hcols_back _ (List.get_mem cols j)).2
    obtain ⟨pj, hpj_mem, hpj_idx⟩ := (hidxs_mem _).mp hhi_in
    have hpj_col : cellCol pj = c := by
      have hr1 := (hcell_bounds pj hpj_mem).2.1
      have hr2 := (hcols_bd _ (List.get_mem cols j)).2.2
      have h1 : (cellCol pj * M + cellRow pj) / M = cellCol pj := by
        rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr1, add_zero]
      have h2 : (c * M + hi) / M = c := by
        rw [mul_comm c M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr2, add_zero]
      rw [← h1, hpj_idx, h2]
    have hpj_row : cellRow pj = hi := by
      have hr1 := (hcell_bounds pj hpj_mem).2.1
      have hr2 := (hcols_bd _ (List.get_mem cols j)).2.2
      have h1 : (cellCol pj * M + cellRow pj) % M = cellRow pj := by
        rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
      have h2 : (c * M + hi) % M = hi := by
        rw [mul_comm c M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
      rw [← h1, hpj_idx, h2]
    have hpj_bd := hcell_bounds pj hpj_mem
    rw [hpj_col, hpj_row] at hpj_bd
    have hlo_le_hi : (lo : ℝ) * Δy ≤ (hi : ℝ) * Δy :=
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcols_bd _ (List.get_mem cols j)).2.1) hΔy_pos.le
    have hhi_le_yTop : (hi : ℝ) * Δy ≤ yTop :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht_max j)) hΔy_pos.le
    have hhi_in_Qd : mkPt xj ((hi : ℝ) * Δy) ∈ Q_down := by
      have hpw := List.pairwise_iff_get.mp hcols_pw
      have hx_between : (pj 0 ≤ xj ∧ xj ≤ xPeak0) ∨ (xPeak0 ≤ xj ∧ xj ≤ pj 0) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          have hc_lt : c < ct := hpw j ⟨t, ht_lt⟩ (Fin.lt_def.mpr hlt)
          have h1 : ((c + 1 : ℕ) : ℝ) ≤ (ct : ℝ) := Nat.cast_le.mpr (by omega)
          have hm := mul_le_mul_of_nonneg_right h1 hΔx_pos.le
          simp only [xj, hlt, ↓reduceIte]
          exact ⟨hpj_bd.2.2.2.2.1, by linarith [hpPeak_bd.2.2.2.1]⟩
        · right
          have hc_gt : ct < c := hpw ⟨t, ht_lt⟩ j (Fin.lt_def.mpr hgt)
          have h1 : ((ct + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr (by omega)
          have hm := mul_le_mul_of_nonneg_right h1 hΔx_pos.le
          have hnot : ¬ j.val < t := by omega
          simp only [xj, hnot, ↓reduceIte]
          exact ⟨by linarith [hpPeak_bd.2.2.2.2.1], hpj_bd.2.2.2.1⟩
      have hseg_pt : ∃ r ∈ convexHull ℝ {p | p ∈ vs}, r 0 = xj ∧ (hi : ℝ) * Δy ≤ r 1 := by
        rcases hx_between with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
          · refine ⟨pj, subset_convexHull ℝ _ hpj_mem, by linarith, hpj_bd.2.2.2.2.2.1⟩
          · dsimp only [xPeak0] at h1 h2 hlt
            set u := (xj - pj 0) / (pPeak 0 - pj 0)
            have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hlt).le
            have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
            refine ⟨(1 - u) • pj + u • pPeak,
              convex_convexHull ℝ _ (subset_convexHull ℝ _ hpj_mem)
                (subset_convexHull ℝ _ hpPeak_mem) (sub_nonneg.mpr hu1) hu0 (by ring), ?_, ?_⟩
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              dsimp only [u]; field_simp [(sub_pos.mpr hlt).ne']; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have hm1 := mul_le_mul_of_nonneg_left hpj_bd.2.2.2.2.2.1 (sub_nonneg.mpr hu1)
              have hm2 := mul_le_mul_of_nonneg_left (hhi_le_yTop.trans hpPeak_bd.2.2.2.2.2.1) hu0
              linarith
        · rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
          · refine ⟨pPeak, subset_convexHull ℝ _ hpPeak_mem, by linarith,
              hhi_le_yTop.trans hpPeak_bd.2.2.2.2.2.1⟩
          · dsimp only [xPeak0] at h1 h2 hlt
            set u := (xj - pPeak 0) / (pj 0 - pPeak 0)
            have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hlt).le
            have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
            refine ⟨(1 - u) • pPeak + u • pj,
              convex_convexHull ℝ _ (subset_convexHull ℝ _ hpPeak_mem)
                (subset_convexHull ℝ _ hpj_mem) (sub_nonneg.mpr hu1) hu0 (by ring), ?_, ?_⟩
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              dsimp only [u]; field_simp [(sub_pos.mpr hlt).ne']; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have hm1 :=
                mul_le_mul_of_nonneg_left (hhi_le_yTop.trans hpPeak_bd.2.2.2.2.2.1)
                  (sub_nonneg.mpr hu1)
              have hm2 := mul_le_mul_of_nonneg_left hpj_bd.2.2.2.2.2.1 hu0
              linarith
      obtain ⟨r, hr, hrx, hry⟩ := hseg_pt
      exact ⟨r, hr, by simp [hrx],
        by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
        by simpa using hry⟩
    have ⟨r, hr, hrx, _, hry⟩ := hhi_in_Qd
    exact ⟨hhi_in_Qd, ⟨r, hr, hrx,
      by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
      by simp only [mkPt_one] at hry ⊢; linarith⟩⟩
  obtain ⟨e, he1, he2⟩ := T.exists_edge_containing hpPeak_reg.1 hpPeak_reg.2.1
  have hnonpeak_reg : ∀ j : Fin cols.length, j.val ≠ t →
      let (c, _, hi) := cols.get j
      let xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
      mkPt xj ((hi : ℝ) * Δy) ∈ T.region := fun j hne ↦ hQd_reg (hnonpeak_Qd j hne).1
  have hxPeak0_ok :
      T.leftX + (ct : ℝ) * Δx ≤ xPeak0 ∧ xPeak0 ≤ T.leftX + ((ct + 1 : ℕ) : ℝ) * Δx ∧
      yTop ≤ T.upperEnv xPeak0 ∧
      ∀ j : Fin cols.length, j.val ≠ t →
        let (c, _, hi) := cols.get j
        let xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx else T.leftX + (c : ℝ) * Δx
        T.Visible (mkPt xj ((hi : ℝ) * Δy)) (mkPt xPeak0 yTop) := by
    refine ⟨hpPeak_bd.2.2.2.1, hpPeak_bd.2.2.2.2.1,
      hpPeak_bd.2.2.2.2.2.1.trans hpPeak_reg.2.2.2, fun j hne ↦ ?_⟩
    have hPeak_Qd : mkPt xPeak0 yTop ∈ Q_down :=
      ⟨pPeak, subset_convexHull ℝ _ hpPeak_mem, by simp [xPeak0],
        by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
        by simp only [mkPt_one]; exact hpPeak_bd.2.2.2.2.2.1⟩
    exact fun r hr ↦ hQd_reg (hQd_conv.segment_subset (hnonpeak_Qd j hne).1 hPeak_Qd hr)
  obtain ⟨lo, hi, hpi_eq, hlo_le, hle_hi⟩ :=
    (peakFeasibleInterval_spec ht_lt hcols_pw ht_max hM_pos hHT_nn hnonpeak_reg
      he1 he2).mpr hxPeak0_ok
  refine ⟨idxs', e, lo, hi, hidxs_pw, hlen2, hidxs_len_le, hidxs_lt, hpi_eq,
    hlo_le.trans hle_hi, fun xCand hxCand ↦ ?_⟩
  have hxCand_edge := peakFeasibleInterval_sub_edge ht_lt hpi_eq hxCand
  obtain ⟨hxC_L, hxC_R, hyC_ok, hxC_vis⟩ :=
    (peakFeasibleInterval_spec ht_lt hcols_pw ht_max hM_pos hHT_nn hnonpeak_reg
      hxCand_edge.1 hxCand_edge.2).mp ⟨lo, hi, hpi_eq, hxCand.1, hxCand.2⟩
  let pts := buildPerimPoints T M cols t xCand
  have hpts_vis : ∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q := by
    intro p hp q hq
    obtain ⟨jp, hjp⟩ := (mem_buildPerimPoints_iff T M cols t xCand p).mp hp
    obtain ⟨jq, hjq⟩ := (mem_buildPerimPoints_iff T M cols t xCand q).mp hq
    have htop_pt : ∀ (j : Fin cols.length) (r : Point),
        (let (c, lo, hi) := cols.get j
         let x := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
                  else if j.val = t then xCand else T.leftX + (c : ℝ) * Δx
         r = mkPt x ((lo : ℝ) * Δy) ∨ r = mkPt x ((hi : ℝ) * Δy)) →
        let (c, _, hi) := cols.get j
        let x := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
                 else if j.val = t then xCand else T.leftX + (c : ℝ) * Δx
        r 0 = x ∧ 0 ≤ r 1 ∧ r 1 ≤ (hi : ℝ) * Δy := by
      intro j r hr
      have hlo_le : ((cols.get j).2.1 : ℝ) * Δy ≤ ((cols.get j).2.2 : ℝ) * Δy :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hcols_bd _ (List.get_mem cols j)).2.1) hΔy_pos.le
      rcases hr with rfl | rfl
      · exact ⟨by simp, by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
          by simp only [mkPt_one]; exact hlo_le⟩
      · exact ⟨by simp, by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
          by simp only [mkPt_one]; exact le_refl _⟩
    obtain ⟨hpx, hpy0, hpy1⟩ := htop_pt jp p hjp
    obtain ⟨hqx, hqy0, hqy1⟩ := htop_pt jq q hjq
    let topPt : Fin cols.length → Point := fun j ↦
      let (c, _, hi) := cols.get j
      let x := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
               else if j.val = t then xCand else T.leftX + (c : ℝ) * Δx
      mkPt x ((hi : ℝ) * Δy)
    have htop_vis : T.Visible (topPt jp) (topPt jq) := by
      by_cases hjp_t : jp.val = t
      · by_cases hjq_t : jq.val = t
        · have heq : topPt jp = topPt jq := by
            have h1 : jp = ⟨t, ht_lt⟩ := Fin.ext hjp_t
            have h2 : jq = ⟨t, ht_lt⟩ := Fin.ext hjq_t
            rw [h1, h2]
          rw [heq]
          have hreg_t : topPt jq ∈ T.region := by
            have h2 : jq = ⟨t, ht_lt⟩ := Fin.ext hjq_t
            rw [h2]; dsimp only [topPt]
            simp only [lt_irrefl, ↓reduceIte]
            exact ⟨(T.xs_leftX_le _).trans hxCand_edge.1,
              hxCand_edge.2.trans (T.xs_le_rightX _),
              by simp only [mkPt_one]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le,
              by simpa using hyC_ok⟩
          intro r hr; rw [segment_same] at hr; rwa [Set.mem_singleton_iff.mp hr]
        · have h1 : jp = ⟨t, ht_lt⟩ := Fin.ext hjp_t
          rw [h1]; dsimp only [topPt]; simp only [lt_irrefl, ↓reduceIte, hjq_t]
          exact (hxC_vis jq hjq_t).symm
      · by_cases hjq_t : jq.val = t
        · have h2 : jq = ⟨t, ht_lt⟩ := Fin.ext hjq_t
          rw [h2]; dsimp only [topPt]; simp only [lt_irrefl, ↓reduceIte, hjp_t]
          exact hxC_vis jp hjp_t
        · have hp_Qd : topPt jp ∈ Q_down := by
            have h := (hnonpeak_Qd jp hjp_t).1
            dsimp only [topPt]; simp only [hjp_t, ↓reduceIte]; exact h
          have hq_Qd : topPt jq ∈ Q_down := by
            have h := (hnonpeak_Qd jq hjq_t).1
            dsimp only [topPt]; simp only [hjq_t, ↓reduceIte]; exact h
          exact fun r hr ↦ hQd_reg (hQd_conv.segment_subset hp_Qd hq_Qd hr)
    have hres := visible_lower_endpoints htop_vis hpy0 (by simpa [topPt] using hpy1)
      hqy0 (by simpa [topPt] using hqy1)
    have heq1 : mkPt ((topPt jp) 0) (p 1) = p := point_ext (by simp [topPt, hpx]) (by simp)
    have heq2 : mkPt ((topPt jq) 0) (q 1) = q := point_ext (by simp [topPt, hqx]) (by simp)
    rwa [heq1, heq2] at hres
  let ws := andrewHull (lexSortDedup pts)
  have hws_len : ws.length ≤ k_eff := by
    calc ws.length ≤ (lexSortDedup pts).length := andrewHull_length_le (lexSortDedup_sorted _)
      _ ≤ pts.length := lexSortDedup_length_le pts
      _ ≤ idxs'.length := by rw [buildPerimPoints_length]; exact hcols_cnt
      _ ≤ k_eff := hidxs_len_le
  have hws_reg : convexHull ℝ {q | q ∈ ws} ⊆ T.region := by
    have hsub : convexHull ℝ {q | q ∈ ws} ⊆ convexHull ℝ {p | p ∈ pts} :=
      convexHull_min (fun q hq ↦ subset_convexHull ℝ _ ((mem_lexSortDedup_iff pts q).mp
        (andrewHull_subset (lexSortDedup_sorted pts) q hq))) (convex_convexHull ℝ _)
    exact hsub.trans (convexHull_subset_terrain_iff_pairwise_visible.mpr hpts_vis)
  have hws_valid : IsConvexPolygonInTerrain T k_eff ws :=
    ⟨hws_len, andrewHull_ccw (lexSortDedup_sorted pts), hws_reg⟩
  have hclose_ws : ∀ p ∈ vs, ∃ q ∈ convexHull ℝ {r | r ∈ ws},
      |p 0 - q 0| ≤ Δx ∧ |p 1 - q 1| ≤ Δy := by
    intro p hp
    have hpb := hcell_bounds p hp
    have hidx_in : cellCol p * M + cellRow p ∈ idxs' := (hidxs_mem _).mpr ⟨p, hp, rfl⟩
    obtain ⟨entry, hentry_mem, hcol_eq, hlo_le, hle_hi⟩ := hcols_cov _ hidx_in
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hentry_mem
    have hdiv : (cellCol p * M + cellRow p) / M = cellCol p := by
      rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hpb.2.1, add_zero]
    have hmod : (cellCol p * M + cellRow p) % M = cellRow p := by
      rw [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hpb.2.1]
    rw [hdiv] at hcol_eq; rw [hmod] at hlo_le hle_hi
    set c := (cols.get j).1; set lo := (cols.get j).2.1; set hi := (cols.get j).2.2
    have hc_eq : c = cellCol p := by dsimp only [c]; rw [hj]; exact hcol_eq
    have hlo_le' : lo ≤ cellRow p := by dsimp only [lo]; rw [hj]; exact hlo_le
    have hle_hi' : cellRow p ≤ hi := by dsimp only [hi]; rw [hj]; exact hle_hi
    set xj := if j.val < t then T.leftX + ((c + 1 : ℕ) : ℝ) * Δx
              else if j.val = t then xCand else T.leftX + (c : ℝ) * Δx
    have hxj_in : T.leftX + (c : ℝ) * Δx ≤ xj ∧ xj ≤ T.leftX + ((c + 1 : ℕ) : ℝ) * Δx := by
      dsimp only [xj]
      split_ifs with h1 h2
      · exact ⟨by push_cast; linarith, le_refl _⟩
      · have hjeq : j = ⟨t, ht_lt⟩ := Fin.ext h2
        have hct : c = ct := by dsimp only [c, ct]; rw [hjeq]
        rw [hct]; exact ⟨hxC_L, hxC_R⟩
      · exact ⟨le_refl _, by push_cast; linarith⟩
    have hpt_lo_in : mkPt xj ((lo : ℝ) * Δy) ∈ convexHull ℝ {r | r ∈ ws} :=
      subset_convexHull_andrewHull (lexSortDedup_sorted pts) _
        ((mem_lexSortDedup_iff pts _).mpr ((mem_buildPerimPoints_iff T M cols t xCand _).mpr
          ⟨j, Or.inl rfl⟩))
    have hpt_hi_in : mkPt xj ((hi : ℝ) * Δy) ∈ convexHull ℝ {r | r ∈ ws} :=
      subset_convexHull_andrewHull (lexSortDedup_sorted pts) _
        ((mem_lexSortDedup_iff pts _).mpr ((mem_buildPerimPoints_iff T M cols t xCand _).mpr
          ⟨j, Or.inr rfl⟩))
    have hq_in : mkPt xj ((cellRow p : ℝ) * Δy) ∈ convexHull ℝ {r | r ∈ ws} := by
      rcases eq_or_lt_of_le (hlo_le'.trans hle_hi') with heq | hlt
      · have hreq : cellRow p = lo := by omega
        rw [hreq]; exact hpt_lo_in
      · set u := ((cellRow p : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))
        have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlo_le'))
          (sub_pos.mpr (Nat.cast_lt.mpr hlt)).le
        have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr (Nat.cast_lt.mpr hlt))).mpr
          (by linarith [show (cellRow p : ℝ) ≤ (hi : ℝ) from Nat.cast_le.mpr hle_hi'])
        have hq_eq : mkPt xj ((cellRow p : ℝ) * Δy) =
            (1 - u) • mkPt xj ((lo : ℝ) * Δy) + u • mkPt xj ((hi : ℝ) * Δy) := by
          apply point_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
            dsimp only [u]; field_simp [(sub_pos.mpr (Nat.cast_lt.mpr hlt)).ne']; ring
        rw [hq_eq]
        exact convex_convexHull ℝ _ hpt_lo_in hpt_hi_in (sub_nonneg.mpr hu1) hu0 (by ring)
    refine ⟨mkPt xj ((cellRow p : ℝ) * Δy), hq_in, ?_, ?_⟩
    · rw [abs_le]; simp only [mkPt_zero]; rw [hc_eq] at hxj_in
      have hstep : T.leftX + ((cellCol p + 1 : ℕ) : ℝ) * Δx =
          T.leftX + (cellCol p : ℝ) * Δx + Δx := by push_cast; ring
      constructor <;> linarith [hpb.2.2.2.1, hpb.2.2.2.2.1, hxj_in.1, hxj_in.2, hstep]
    · rw [abs_le]; simp only [mkPt_one]
      have hstep : ((cellRow p + 1 : ℕ) : ℝ) * Δy = (cellRow p : ℝ) * Δy + Δy := by
        push_cast; ring
      constructor <;> linarith [hpb.2.2.2.2.2.1, hpb.2.2.2.2.2.2, hstep]
  have hpad := polyPerimeter_le_add_box_pad hvs.2.1 (andrewHull_ccw (lexSortDedup_sorted pts))
    hΔx_pos.le hΔy_pos.le hclose_ws
  exact ⟨hpts_vis, hws_valid, by linarith⟩

/-- **Perimeter Snap-Cell Approximation Theorem**: for `3 ≤ k`, `0 < ε ≤ 1`, letting
`k_eff = min k (T.m + 3)` and `M = Nat.ceil (16 / ε)`:
either `baseSeg T` achieves `(1 - ε) * maxKGonPerimeter T k`,
or a tallest vertical segment achieves `(1 - ε) * maxKGonPerimeter T k`,
or (`0 < terrainHeight T` and) there exist a strictly increasing cell-index list `idxs`
(`2 ≤ idxs.length ≤ k_eff`, all `< M * M`) and an edge `e : Fin T.m` such that
`peakFeasibleInterval T M (groupCellsByCol M idxs) t e = some (lo, hi)` with `lo ≤ hi`, and for
EVERY `xCand ∈ Icc lo hi` the assembled polygon `ws := andrewHull (lexSortDedup pts)` satisfies
pairwise visibility of `pts`, `IsConvexPolygonInTerrain T k_eff ws`, and
`(1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws`. -/
theorem exists_perim_cell_witness {T : Terrain} {k : ℕ} {ε : ℝ}
    (hk : 3 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let k_eff := min k (T.m + 3)
    let M := Nat.ceil (16 / ε)
    (1 - ε) * maxKGonPerimeter T k ≤ 2 * (T.rightX - T.leftX) ∨
    (1 - ε) * maxKGonPerimeter T k ≤ 2 * terrainHeight T ∨
    (0 < terrainHeight T ∧
      ∃ (idxs : List ℕ) (e : Fin T.m) (lo hi : ℝ),
        idxs.Pairwise (· < ·) ∧
        2 ≤ idxs.length ∧ idxs.length ≤ k_eff ∧
        (∀ idx ∈ idxs, idx < M * M) ∧
        let cols := groupCellsByCol M idxs
        let t := peakColIdx cols
        peakFeasibleInterval T M cols t e = some (lo, hi) ∧
        lo ≤ hi ∧
        ∀ xCand ∈ Icc lo hi,
          let pts := buildPerimPoints T M cols t xCand
          let ws := andrewHull (lexSortDedup pts)
          (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) ∧
          IsConvexPolygonInTerrain T k_eff ws ∧
          (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws) := by
  intro k_eff M
  set Pstar := maxKGonPerimeter T k
  have hk_eff_ge3 : 3 ≤ k_eff := le_min hk (by omega)
  have hP_pos : 0 < Pstar := maxKGonPerimeter_pos T (by omega)
  have hP_eq : maxKGonPerimeter T k_eff = Pstar := (maxKGonPerimeter_eq_min T k).symm
  have hWT_le : 2 * (T.rightX - T.leftX) ≤ Pstar := two_mul_width_le_maxPerim T (by omega)
  have hHT_le : 2 * terrainHeight T ≤ Pstar := two_mul_height_le_maxPerim T (by omega)
  have hHT_nn := terrainHeight_nonneg T
  -- If `terrainHeight T = 0`, every polygon lies on `y = 0`, so `baseSeg` achieves `Pstar`!
  rcases eq_or_lt_of_le hHT_nn with hHT0 | hHT_pos
  · left
    have hP_le : Pstar ≤ 2 * (T.rightX - T.leftX) := by
      refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
        by simp⟩ ?_
      rintro P ⟨vs, hvs, rfl⟩
      have hsub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ baseSeg T} := by
        refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
        have hreg := hvs.2.2 (subset_convexHull ℝ _ hp)
        have hp1 : p 1 = 0 := le_antisymm
          (hreg.2.2.2.trans ((eval_le_terrainHeight T hreg.1 hreg.2.1).trans hHT0.symm.le))
          hreg.2.2.1
        have hset : ({q | q ∈ baseSeg T} : Set Point) = {mkPt T.leftX 0, mkPt T.rightX 0} := by
          ext q; simp [baseSeg_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hset, convexHull_pair]
        have hdx : 0 < T.rightX - T.leftX := sub_pos.mpr T.leftX_lt_rightX
        set u := (p 0 - T.leftX) / (T.rightX - T.leftX)
        refine ⟨1 - u, u, sub_nonneg.mpr ((div_le_one hdx).mpr (by linarith [hreg.2.1])),
          div_nonneg (sub_nonneg.mpr hreg.1) hdx.le, by ring, ?_⟩
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
          dsimp only [u]; field_simp [hdx.ne']; ring
        · simp [hp1]
      have hle := polyPerimeter_le_of_convexHull_subset hvs.2.1
        (Or.inl (by simp [baseSeg_eq_pair])) hsub
      rwa [polyPerimeter_baseSeg] at hle
    nlinarith
  · -- `0 < terrainHeight T`: pick `vs` with `(1 - ε / 2) * Pstar < polyPerimeter vs`!
    have hlt_sup : (1 - ε / 2) * Pstar < maxKGonPerimeter T k_eff := by rw [hP_eq]; nlinarith
    have hne_set :
        {P : ℝ | ∃ vs, IsConvexPolygonInTerrain T k_eff vs ∧ P = polyPerimeter vs}.Nonempty :=
      ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩, by simp⟩
    obtain ⟨Pval, ⟨vs, hvs, rfl⟩, hvs_gt⟩ := exists_lt_of_lt_csSup hne_set hlt_sup
    have hvs_pos : 0 < polyPerimeter vs := by nlinarith
    have hv2 : 2 ≤ vs.length := by
      by_contra hlt2; rw [polyPerimeter_of_length_lt_two (by omega)] at hvs_pos; linarith
    have hpos_v : 0 < vs.length := by omega
    have hM_ge : 16 / ε ≤ (M : ℝ) := Nat.le_ceil (16 / ε)
    have hM_pos : 0 < M :=
      Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (by norm_num) hε) hM_ge)
    set Δx := (T.rightX - T.leftX) / (M : ℝ)
    set Δy := terrainHeight T / (M : ℝ)
    have hΔx_pos : 0 < Δx := div_pos (sub_pos.mpr T.leftX_lt_rightX) (Nat.cast_pos.mpr hM_pos)
    have hΔy_pos : 0 < Δy := div_pos hHT_pos (Nat.cast_pos.mpr hM_pos)
    have hpad_loss : 4 * Δx + 4 * Δy ≤ (ε / 2) * Pstar := by
      have h1 : 16 ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
      have hdx_e : Δx ≤ (ε / 16) * (T.rightX - T.leftX) := by
        dsimp only [Δx]; rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]; nlinarith [T.leftX_lt_rightX]
      have hdy_e : Δy ≤ (ε / 16) * terrainHeight T := by
        dsimp only [Δy]; rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]; nlinarith
      nlinarith
    -- Map each vertex `p ∈ vs` to its cell index `cellIdx p < M * M`:
    let cellCol : Point → ℕ := fun p ↦ min (M - 1) (Nat.floor ((p 0 - T.leftX) / Δx))
    let cellRow : Point → ℕ := fun p ↦ min (M - 1) (Nat.floor (p 1 / Δy))
    let cellIdx : Point → ℕ := fun p ↦ cellCol p * M + cellRow p
    have hcell_bounds : ∀ p ∈ vs,
        cellCol p < M ∧ cellRow p < M ∧ cellIdx p < M * M ∧
        T.leftX + (cellCol p : ℝ) * Δx ≤ p 0 ∧
        p 0 ≤ T.leftX + ((cellCol p + 1 : ℕ) : ℝ) * Δx ∧
        (cellRow p : ℝ) * Δy ≤ p 1 ∧
        p 1 ≤ ((cellRow p + 1 : ℕ) : ℝ) * Δy := by
      intro p hp
      have hreg := hvs.2.2 (subset_convexHull ℝ _ hp)
      have hpy_le : p 1 ≤ terrainHeight T :=
        hreg.2.2.2.trans (eval_le_terrainHeight T hreg.1 hreg.2.1)
      have hc_lt : cellCol p < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
      have hr_lt : cellRow p < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
      have hidx_lt : cellIdx p < M * M := by
        dsimp only [cellIdx]; nlinarith
      have hx_rat_nn : 0 ≤ (p 0 - T.leftX) / Δx := div_nonneg (sub_nonneg.mpr hreg.1) hΔx_pos.le
      have hx_rat_le : (p 0 - T.leftX) / Δx ≤ (M : ℝ) := by
        rw [div_le_iff₀ hΔx_pos]
        have : (M : ℝ) * Δx = T.rightX - T.leftX := by
          dsimp only [Δx]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
        linarith [hreg.2.1]
      have hy_rat_nn : 0 ≤ p 1 / Δy := div_nonneg hreg.2.2.1 hΔy_pos.le
      have hy_rat_le : p 1 / Δy ≤ (M : ℝ) := by
        rw [div_le_iff₀ hΔy_pos]
        have : (M : ℝ) * Δy = terrainHeight T := by
          dsimp only [Δy]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
        linarith
      have hcx1 : T.leftX + (cellCol p : ℝ) * Δx ≤ p 0 := by
        have hle : (cellCol p : ℝ) ≤ (Nat.floor ((p 0 - T.leftX) / Δx) : ℝ) :=
          Nat.cast_le.mpr (min_le_right _ _)
        have hfl := Nat.floor_le hx_rat_nn
        have h1 : (cellCol p : ℝ) ≤ (p 0 - T.leftX) / Δx := hle.trans hfl
        have := (le_div_iff₀ hΔx_pos).mp h1; linarith
      have hcx2 : p 0 ≤ T.leftX + ((cellCol p + 1 : ℕ) : ℝ) * Δx := by
        by_cases htop : M - 1 ≤ Nat.floor ((p 0 - T.leftX) / Δx)
        · have heq : cellCol p = M - 1 := min_eq_left htop
          rw [heq, Nat.sub_add_cancel hM_pos]
          have : (M : ℝ) * Δx = T.rightX - T.leftX := by
            dsimp only [Δx]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
          linarith [hreg.2.1]
        · push Not at htop
          have heq : cellCol p = Nat.floor ((p 0 - T.leftX) / Δx) := min_eq_right htop.le
          rw [heq, Nat.cast_add, Nat.cast_one]
          have hlt := Nat.lt_floor_add_one ((p 0 - T.leftX) / Δx)
          have := (div_lt_iff₀ hΔx_pos).mp hlt; linarith
      have hcy1 : (cellRow p : ℝ) * Δy ≤ p 1 := by
        have hle : (cellRow p : ℝ) ≤ (Nat.floor (p 1 / Δy) : ℝ) :=
          Nat.cast_le.mpr (min_le_right _ _)
        have h1 : (cellRow p : ℝ) ≤ p 1 / Δy := hle.trans (Nat.floor_le hy_rat_nn)
        exact (le_div_iff₀ hΔy_pos).mp h1
      have hcy2 : p 1 ≤ ((cellRow p + 1 : ℕ) : ℝ) * Δy := by
        by_cases htop : M - 1 ≤ Nat.floor (p 1 / Δy)
        · have heq : cellRow p = M - 1 := min_eq_left htop
          rw [heq, Nat.sub_add_cancel hM_pos]
          have : (M : ℝ) * Δy = terrainHeight T := by
            dsimp only [Δy]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
          linarith
        · push Not at htop
          have heq : cellRow p = Nat.floor (p 1 / Δy) := min_eq_right htop.le
          rw [heq, Nat.cast_add, Nat.cast_one]
          have hlt := Nat.lt_floor_add_one (p 1 / Δy)
          have := (div_lt_iff₀ hΔy_pos).mp hlt; linarith
      exact ⟨hc_lt, hr_lt, hidx_lt, hcx1, hcx2, hcy1, hcy2⟩
    -- Sort & deduplicate `vs.map cellIdx`:
    let idxFin : Finset ℕ := (vs.map cellIdx).toFinset
    let idxs' := idxFin.sort (· ≤ ·)
    have hidxs_pw : idxs'.Pairwise (· < ·) := Finset.pairwise_sort idxFin (· ≤ ·) |> fun h ↦ by
      have hnd := idxFin.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_get] at h ⊢
      intro i j hij
      have hle := h i j hij
      have hne : idxs'.get i ≠ idxs'.get j := hnd.get_inj_iff.ne.mpr hij.ne
      exact lt_of_le_of_ne hle hne
    have hidxs_mem : ∀ x, x ∈ idxs' ↔ ∃ p ∈ vs, cellIdx p = x := by
      intro x; simp [idxs', idxFin]
    have hidxs_len_le : idxs'.length ≤ k_eff := by
      rw [Finset.length_sort]
      exact (List.toFinset_card_le _).trans (by simp only [List.length_map]; exact hvs.1)
    have hidxs_lt : ∀ x ∈ idxs', x < M * M := by
      intro x hx; obtain ⟨p, hp, rfl⟩ := (hidxs_mem x).mp hx; exact (hcell_bounds p hp).2.2.1
    -- If `idxs'.length ≤ 1`, all vertices of `vs` lie in ONE cell of size `Δx × Δy`!
    by_cases hlen1 : idxs'.length ≤ 1
    · right; left
      obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ vs := ⟨vs.get ⟨0, hpos_v⟩, List.get_mem vs ⟨0, hpos_v⟩⟩
      have hsame_col : ∀ p ∈ vs, cellCol p = cellCol p0 := by
        intro p hp
        have hm1 : cellIdx p ∈ idxs' := (hidxs_mem _).mpr ⟨p, hp, rfl⟩
        have hm2 : cellIdx p0 ∈ idxs' := (hidxs_mem _).mpr ⟨p0, hp0, rfl⟩
        have heq_idx : cellIdx p = cellIdx p0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen1 with h0 | h1
          · rw [List.length_eq_zero_iff.mp h0] at hm1; simp at hm1
          · rcases List.length_eq_one_iff.mp h1 with ⟨u, hu⟩
            rw [hu] at hm1 hm2; simp at hm1 hm2; exact hm1.trans hm2.symm
        have hr1 := (hcell_bounds p hp).2.1
        have hr2 := (hcell_bounds p0 hp0).2.1
        have hdiv1 : cellIdx p / M = cellCol p := by
          dsimp only [cellIdx]
          rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr1, add_zero]
        have hdiv2 : cellIdx p0 / M = cellCol p0 := by
          dsimp only [cellIdx]
          rw [mul_comm _ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr2, add_zero]
        rw [← hdiv1, ← hdiv2, heq_idx]
      have hsub_rect : convexHull ℝ {p | p ∈ vs} ⊆
          convexHull ℝ
            {q | q ∈ ccwRect (T.leftX + (cellCol p0 : ℝ) * Δx) 0 Δx (terrainHeight T)} := by
        refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
        have hb := hcell_bounds p hp
        rw [hsame_col p hp] at hb
        have hreg := hvs.2.2 (subset_convexHull ℝ _ hp)
        have hpy_le : p 1 ≤ terrainHeight T :=
          hreg.2.2.2.trans (eval_le_terrainHeight T hreg.1 hreg.2.1)
        set X0 := T.leftX + (cellCol p0 : ℝ) * Δx
        have hX1 : X0 + Δx = T.leftX + ((cellCol p0 + 1 : ℕ) : ℝ) * Δx := by
          dsimp only [X0]; push_cast; ring
        set tx := (p 0 - X0) / Δx
        set ty := p 1 / terrainHeight T
        have htx0 : 0 ≤ tx := div_nonneg (sub_nonneg.mpr hb.2.2.2.1) hΔx_pos.le
        have htx1 : tx ≤ 1 := (div_le_one hΔx_pos).mpr (by linarith [hb.2.2.2.2.1, hX1])
        have hty0 : 0 ≤ ty := div_nonneg hreg.2.2.1 hHT_pos.le
        have hty1 : ty ≤ 1 := (div_le_one hHT_pos).mpr hpy_le
        have hbot : (1 - tx) • mkPt X0 0 + tx • mkPt (X0 + Δx) 0 ∈
            convexHull ℝ {q | q ∈ ccwRect X0 0 Δx (terrainHeight T)} :=
          convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr htx1) htx0 (by ring)
        have htop : (1 - tx) • mkPt X0 (terrainHeight T) + tx • mkPt (X0 + Δx) (terrainHeight T) ∈
            convexHull ℝ {q | q ∈ ccwRect X0 0 Δx (terrainHeight T)} :=
          convex_convexHull ℝ _
            (subset_convexHull ℝ _ ((show mkPt X0 (0 + terrainHeight T) =
              mkPt X0 (terrainHeight T) by congr 1; ring) ▸
              mem_ccwRect_tl X0 0 Δx (terrainHeight T)))
            (subset_convexHull ℝ _ ((show mkPt (X0 + Δx) (0 + terrainHeight T) =
              mkPt (X0 + Δx) (terrainHeight T) by congr 1; ring) ▸
              mem_ccwRect_tr X0 0 Δx (terrainHeight T)))
            (sub_nonneg.mpr htx1) htx0 (by ring)
        have hp_eq : p = (1 - ty) • ((1 - tx) • mkPt X0 0 + tx • mkPt (X0 + Δx) 0) +
            ty • ((1 - tx) • mkPt X0 (terrainHeight T) +
              tx • mkPt (X0 + Δx) (terrainHeight T)) := by
          apply point_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
            dsimp only [tx, ty]; field_simp [hΔx_pos.ne']; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
            dsimp only [tx, ty]; field_simp [hHT_pos.ne']; ring
        rw [hp_eq]; exact convex_convexHull ℝ _ hbot htop (sub_nonneg.mpr hty1) hty0 (by ring)
      have hle_p := polyPerimeter_le_of_convexHull_subset hvs.2.1
        (isCCWConvex_ccwRect hΔx_pos hHT_pos) hsub_rect
      rw [polyPerimeter_ccwRect hΔx_pos.le hHT_pos.le] at hle_p
      linarith
    · -- Main case: `2 ≤ idxs'.length ≤ k_eff`!
      right; right
      exact ⟨hHT_pos, exists_perim_cell_witness_ge2 hHT_pos hM_pos hvs hvs_gt hpad_loss
        hcell_bounds hidxs_pw (by omega) hidxs_len_le hidxs_lt hidxs_mem⟩

end Papers.arxiv_2206_02396
