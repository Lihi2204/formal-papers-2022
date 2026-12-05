module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.BipartiteEuler

import Mathlib.Tactic.Ring

/-!
# External-Memory Step Primitives & Euler-Tour Ranking Phase (`BipartiteSteps`)

This module provides the pure streaming/sorting step specifications and Phase 1
(`emBuildEulerAndRank`) of the external-memory bipartiteness certifier (`lem_cycle`, Lemma 4 of
`arXiv:2210.13057`):
- Directed-edge ordering (`dirEdgeArray_eq_finRange`, `sort_leF1F0_dirEdge_eq`).
- Phase 1 steps (`eulerTagFirstStep`, `eulerNextIncStep`, `eulerToPermStep`) and
  `emBuildEulerAndRank_run`: materializes `dirEdgeArray W T` at slot `0`, computes `eulerSucc T`,
  and runs `emCycleRank` to write `cycleRankArray W L cid rank clen` at slot `4` in
  `≤ 1440 * sortIO M B (n + 1 + 2 * m_G)` I/Os.
- Phase 2 & 3 streaming/fold primitives (`bipPtrInfoStep`, `bipColorJoinStep`, `bipAnnotJoinStep`,
  `bipSameColorStep`, `bipReadPtrABStep`, `bipReadRankABStep`, `bipArcTagFn`, `bipArcSurvStep`).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Directed-edge array helpers -/

theorem dirEdgeArray_eq_finRange {W n : ℕ} [NeZero W]
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    dirEdgeArray W T =
      (List.finRange (2 * T.edgeFinset.card)).map fun i =>
        mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0 := by
  have hmap : dirEdgeArray W T =
      (dirEdgeList T).map fun p => mkElem W p.1.val p.2.val 0 0 := by
    rw [dirEdgeArray_eq_flatMap, dirEdgeList_eq_flatMap]
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro v _
    rw [List.map_map]; rfl
  rw [hmap]
  apply List.ext_getElem
  · simp [dirEdgeList_length]
  · intro i hi1 hi2
    have hiL : i < 2 * T.edgeFinset.card := by
      simp only [List.length_map, List.length_finRange] at hi2; exact hi2
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, dirEdgeEquiv_val]

theorem dirEdgeEquiv_lex_lt {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {i j : Fin (2 * T.edgeFinset.card)} (hij : i < j) :
    (dirEdgeEquiv T i).val.1.val < (dirEdgeEquiv T j).val.1.val ∨
      ((dirEdgeEquiv T i).val.1.val = (dirEdgeEquiv T j).val.1.val ∧
       (dirEdgeEquiv T i).val.2.val < (dirEdgeEquiv T j).val.2.val) := by
  have hi := dirEdgeList_block_of_getElem T (i := i.val) (by rw [dirEdgeList_length]; exact i.isLt)
  have hj := dirEdgeList_block_of_getElem T (i := j.val) (by rw [dirEdgeList_length]; exact j.isLt)
  rw [← dirEdgeEquiv_val] at hi hj
  set ui := (dirEdgeEquiv T i).val.1
  set uj := (dirEdgeEquiv T j).val.1
  by_cases hlt : ui.val < uj.val
  · exact Or.inl hlt
  · by_cases hgt : uj.val < ui.val
    · have hmono : adjOffset T (uj.val + 1) ≤ adjOffset T ui.val := adjOffset_mono T (by omega)
      have : i.val < j.val := hij
      omega
    · have hueq : ui = uj := Fin.ext (by omega)
      right
      refine ⟨by omega, ?_⟩
      have hdeg : adjOffset T (ui.val + 1) = adjOffset T ui.val + (adjList T ui).length := by
        rw [adjList_length]; simpa only [Fin.eta] using adjOffset_succ T ui.isLt
      have hki : i.val - adjOffset T ui.val < (adjList T ui).length := by omega
      have hkj : j.val - adjOffset T ui.val < (adjList T ui).length := by
        rw [← hueq] at hj; omega
      have hgi := dirEdgeList_getElem_adjOffset T ui hki
      have hgj := dirEdgeList_getElem_adjOffset T ui hkj
      have hvi : (dirEdgeEquiv T i).val.2 = (adjList T ui)[i.val - adjOffset T ui.val]'hki := by
        rw [dirEdgeEquiv_val]
        have hadd : adjOffset T ui.val + (i.val - adjOffset T ui.val) = i.val := by omega
        exact congrArg Prod.snd (by simpa only [hadd] using hgi)
      have hvj : (dirEdgeEquiv T j).val.2 = (adjList T ui)[j.val - adjOffset T ui.val]'hkj := by
        rw [dirEdgeEquiv_val]
        have hadd : adjOffset T ui.val + (j.val - adjOffset T ui.val) = j.val := by
          rw [← hueq] at hj; omega
        exact congrArg Prod.snd (by simpa only [hadd] using hgj)
      rw [hvi, hvj]
      have hlt_k : i.val - adjOffset T ui.val < j.val - adjOffset T ui.val := by
        have : i.val < j.val := hij; omega
      exact (List.pairwise_iff_getElem.mp (adjList_pairwise_lt T ui)) _ _ hki hkj hlt_k

/-- Any `leF1F0`-sorted permutation of a directed-edge table `(tail i, head i, g2 i, g3 i)`
places `revEdge T k` at index `k`! -/
theorem sort_leF1F0_dirEdge_eq {W n : ℕ} [NeZero W] (hnW : n < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (g2 g3 : Fin (2 * T.edgeFinset.card) → ℕ)
    {ys : List (EMElem W)}
    (hperm : ys.Perm ((List.finRange (2 * T.edgeFinset.card)).map fun i =>
      mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val (g2 i) (g3 i)))
    (hpw : ys.Pairwise fun a b => leF1F0 a b = true) :
    ys = (List.finRange (2 * T.edgeFinset.card)).map fun k =>
      mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
        (g2 (revEdge T k)) (g3 (revEdge T k)) := by
  let L := 2 * T.edgeFinset.card
  let fIn (i : Fin L) : EMElem W :=
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val (g2 i) (g3 i)
  let fOut (k : Fin L) : EMElem W :=
    mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
      (g2 (revEdge T k)) (g3 (revEdge T k))
  have hfOut_eq : ∀ k : Fin L, fOut k = fIn (revEdge T k) := fun k => by
    simp only [fOut, fIn, revEdge_val]
  have hperm_rev : ((List.finRange L).map fIn).Perm ((List.finRange L).map fOut) := by
    have hmap_eq : (List.finRange L).map fOut =
        ((List.finRange L).map (revEdge T)).map fIn := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _; exact hfOut_eq k
    rw [hmap_eq]
    apply List.Perm.map
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange L)
      ((List.nodup_finRange L).map (revEdge T).injective)).mpr ?_
    intro x
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact ⟨(revEdge T).symm x, (revEdge T).apply_symm_apply x⟩
  have hpw_ref : ((List.finRange L).map fOut).Pairwise fun a b => leF1F0 a b = true := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange L).imp ?_
    intro a b hab
    have hlex := dirEdgeEquiv_lex_lt T hab
    have ha0 : (fOut a).f0.val = (dirEdgeEquiv T a).val.2.val := finOfNat_val (by omega)
    have ha1 : (fOut a).f1.val = (dirEdgeEquiv T a).val.1.val := finOfNat_val (by omega)
    have hb0 : (fOut b).f0.val = (dirEdgeEquiv T b).val.2.val := finOfNat_val (by omega)
    have hb1 : (fOut b).f1.val = (dirEdgeEquiv T b).val.1.val := finOfNat_val (by omega)
    simp only [leF1F0_eq_true, ha0, ha1, hb0, hb1]
    rcases hlex with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Nat.le_of_lt h2⟩
  refine eq_of_perm_pairwise (hperm.trans hperm_rev) hpw hpw_ref ?_
  intro a ha b hb h1 h2
  have ha' := (hperm.trans hperm_rev).subset ha
  have hb' := (hperm.trans hperm_rev).subset hb
  simp only [List.mem_map, List.mem_finRange, true_and] at ha' hb'
  obtain ⟨ka, rfl⟩ := ha'
  obtain ⟨kb, rfl⟩ := hb'
  have ha0 : (fOut ka).f0.val = (dirEdgeEquiv T ka).val.2.val := finOfNat_val (by omega)
  have ha1 : (fOut ka).f1.val = (dirEdgeEquiv T ka).val.1.val := finOfNat_val (by omega)
  have hb0 : (fOut kb).f0.val = (dirEdgeEquiv T kb).val.2.val := finOfNat_val (by omega)
  have hb1 : (fOut kb).f1.val = (dirEdgeEquiv T kb).val.1.val := finOfNat_val (by omega)
  simp only [leF1F0_eq_true, ha0, ha1, hb0, hb1] at h1 h2
  have heq_p : (dirEdgeEquiv T ka).val = (dirEdgeEquiv T kb).val := by
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hkeq : ka = kb := (dirEdgeEquiv T).injective (Subtype.ext heq_p)
  rw [hkeq]

/-! ### Phase 1 streaming steps (`eulerTagFirstStep`, `eulerNextIncStep`, `eulerToPermStep`) -/

/-- Forward pass tagging each directed edge `i` in `dirEdgeArray W T` with
`(tail i, head i, i, adjOffset T (tail i))`. -/
@[expose]
def eulerTagFirstStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W × Fin W) → EMElem W →
      (Bool × Fin W × Fin W × Fin W) × Option (EMElem W)
  | (started, curU, firstIdx, idx), e =>
      let fIdx := if !started || e.f0 != curU then idx else firstIdx
      ((true, e.f0, fIdx, finOfNat W (idx.val + 1)),
        some (mkElem W e.f0.val e.f1.val idx.val fIdx.val))

theorem stepBlock_eulerTagFirst {W n : ℕ} [NeZero W] (hnW : n < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W) :
    (stepBlock (eulerTagFirstStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (dirEdgeArray W T)).2 =
      (List.finRange (2 * T.edgeFinset.card)).map fun i =>
        mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
          i.val (adjOffset T (dirEdgeEquiv T i).val.1.val) := by
  let L := 2 * T.edgeFinset.card
  let z : Fin W := ⟨0, NeZero.pos W⟩
  rw [dirEdgeArray_eq_finRange]
  have hgen : ∀ k (hk : k ≤ L),
      let pref := ((List.finRange L).take k).map fun i =>
        mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0
      let res := stepBlock (eulerTagFirstStep (W := W)) (false, z, z, z) pref
      res.2 = (((List.finRange L).take k).map fun i =>
        mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
          i.val (adjOffset T (dirEdgeEquiv T i).val.1.val)) ∧
      res.1.2.2.2.val = k ∧
      (∀ hkpos : 0 < k,
        let prev : Fin L := ⟨k - 1, by omega⟩
        res.1.1 = true ∧
        res.1.2.1.val = (dirEdgeEquiv T prev).val.1.val ∧
        res.1.2.2.1.val = adjOffset T (dirEdgeEquiv T prev).val.1.val) := by
    intro k
    induction k with
    | zero =>
        intro _; refine ⟨by simp [stepBlock_nil], rfl, fun h => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨hih_out, hih_idx, hih_st⟩ := ih (by omega)
        have htake : (List.finRange L).take (r + 1) =
            (List.finRange L).take r ++ [⟨r, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        let cur : Fin L := ⟨r, by omega⟩
        let u := (dirEdgeEquiv T cur).val.1
        let v := (dirEdgeEquiv T cur).val.2
        have hu_blk : adjOffset T u.val ≤ r ∧ r < adjOffset T (u.val + 1) := by
          have h := dirEdgeList_block_of_getElem T (i := r) (by rw [dirEdgeList_length]; omega)
          rwa [← dirEdgeEquiv_val (i := cur)] at h
        have he0 : (mkElem W u.val v.val 0 0).f0.val = u.val := finOfNat_val (by omega)
        have he1 : (mkElem W u.val v.val 0 0).f1.val = v.val := finOfNat_val (by omega)
        have hstep := stepBlock_append (eulerTagFirstStep (W := W)) (false, z, z, z)
          (((List.finRange L).take r).map fun i =>
            mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0)
          [mkElem W u.val v.val 0 0]
        dsimp only at hstep
        set st := (stepBlock (eulerTagFirstStep (W := W)) (false, z, z, z)
          (((List.finRange L).take r).map fun i =>
            mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0)).1
        have hfIdx : (if !st.1 || (mkElem W u.val v.val 0 0).f0 != st.2.1
            then st.2.2.2 else st.2.2.1).val = adjOffset T u.val := by
          by_cases hr0 : r = 0
          · subst hr0
            have hst0 : st = (false, z, z, z) := rfl
            rw [hst0]; simp only [Bool.not_false, Bool.true_or, ↓reduceIte, z]
            omega
          · obtain ⟨hs1, hs_u, hs_f⟩ := hih_st (by omega)
            let prev : Fin L := ⟨r - 1, by omega⟩
            have hp_blk : adjOffset T (dirEdgeEquiv T prev).val.1.val ≤ r - 1 ∧
                r - 1 < adjOffset T ((dirEdgeEquiv T prev).val.1.val + 1) := by
              have h := dirEdgeList_block_of_getElem T (i := r - 1)
                (by rw [dirEdgeList_length]; omega)
              rwa [← dirEdgeEquiv_val (i := prev)] at h
            by_cases hsame : (dirEdgeEquiv T prev).val.1 = u
            · have hneq_f : ((mkElem W u.val v.val 0 0).f0 != st.2.1) = false := by
                simp only [bne_eq_false_iff_eq]; exact Fin.ext (by rw [he0, hs_u, hsame])
              simp only [hs1, Bool.not_true, hneq_f, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                hs_f]
              exact congrArg (adjOffset T) (congrArg Fin.val hsame)
            · have hne_val : (dirEdgeEquiv T prev).val.1.val ≠ u.val :=
                fun h => hsame (Fin.ext h)
              have hneq_t : ((mkElem W u.val v.val 0 0).f0 != st.2.1) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro h; exact hne_val (by rw [← hs_u, ← congrArg Fin.val h, he0])
              simp only [hneq_t, Bool.or_true, ↓reduceIte, hih_idx]
              have hlex := dirEdgeEquiv_lex_lt T (i := prev) (j := cur)
                (Fin.lt_def.mpr (by dsimp only [prev, cur]; omega))
              have hlt_u : (dirEdgeEquiv T prev).val.1.val < u.val := by
                rcases hlex with h1 | ⟨h1, _⟩
                · exact h1
                · exact absurd h1 hne_val
              have hmono : adjOffset T ((dirEdgeEquiv T prev).val.1.val + 1) ≤ adjOffset T u.val :=
                adjOffset_mono T (by omega)
              omega
        dsimp only
        rw [htake, List.map_append, List.map_singleton, hstep]
        have hstep1 : stepBlock (eulerTagFirstStep (W := W)) st [mkElem W u.val v.val 0 0] =
            ((true, (mkElem W u.val v.val 0 0).f0,
                if !st.1 || (mkElem W u.val v.val 0 0).f0 != st.2.1 then st.2.2.2 else st.2.2.1,
                finOfNat W (st.2.2.2.val + 1)),
              [mkElem W u.val v.val r (adjOffset T u.val)]) := by
          rw [stepBlock_singleton]
          simp only [eulerTagFirstStep, he0, he1, hih_idx, hfIdx]
        rw [hstep1]
        refine ⟨by rw [hih_out, List.map_append, List.map_singleton], ?_, fun _ => ?_⟩
        · dsimp only; rw [finOfNat_val (by rw [hih_idx]; omega), hih_idx]
        · exact ⟨rfl, he0, hfIdx⟩
  have h := (hgen L le_rfl).1
  simpa only [List.take_of_length_le (by simp : (List.finRange L).length ≤ L)] using h

/-- Backward pass over reversed tagged directed edges computing `nextInc T i`. -/
@[expose]
def eulerNextIncStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W) → EMElem W → (Bool × Fin W × Fin W) × Option (EMElem W)
  | (started, nextU, nextIdx), e =>
      let succIdx := if started && e.f0 == nextU then nextIdx else e.f3
      ((true, e.f0, e.f2), some (mkElem W e.f0.val e.f1.val e.f2.val succIdx.val))

theorem stepBlock_eulerNextInc_reverse {W n : ℕ} [NeZero W] (hnW : n < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W) :
    let tagged := (List.finRange (2 * T.edgeFinset.card)).map fun i =>
      mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
        i.val (adjOffset T (dirEdgeEquiv T i).val.1.val)
    (stepBlock (eulerNextIncStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      tagged.reverse).2.reverse =
      (List.finRange (2 * T.edgeFinset.card)).map fun i =>
        mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
          i.val (nextInc T i).val := by
  let L := 2 * T.edgeFinset.card
  let z : Fin W := ⟨0, NeZero.pos W⟩
  let tag (i : Fin L) : EMElem W :=
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
      i.val (adjOffset T (dirEdgeEquiv T i).val.1.val)
  let out (i : Fin L) : EMElem W :=
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val i.val (nextInc T i).val
  have hgen : ∀ k (hk : k ≤ L),
      let pref := (((List.finRange L).map tag).reverse).take k
      let res := stepBlock (eulerNextIncStep (W := W)) (false, z, z) pref
      res.2 = (((List.finRange L).map out).reverse).take k ∧
      (∀ hkpos : 0 < k,
        let prev : Fin L := ⟨L - k, by omega⟩
        res.1.1 = true ∧
        res.1.2.1.val = (dirEdgeEquiv T prev).val.1.val ∧
        res.1.2.2.val = prev.val) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp [stepBlock_nil], fun h => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨hih_out, hih_st⟩ := ih (by omega)
        let cur : Fin L := ⟨L - (r + 1), by omega⟩
        let u := (dirEdgeEquiv T cur).val.1
        let v := (dirEdgeEquiv T cur).val.2
        have hlen_t : ((List.finRange L).map tag).reverse.length = L := by simp
        have hlen_o : ((List.finRange L).map out).reverse.length = L := by simp
        have hget_t : (((List.finRange L).map tag).reverse)[r]'(by omega) = tag cur := by
          rw [List.getElem_reverse]
          simp only [List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.cast_mk]
          congr 1; exact Fin.ext (by dsimp only [cur]; omega)
        have hget_o : (((List.finRange L).map out).reverse)[r]'(by omega) = out cur := by
          rw [List.getElem_reverse]
          simp only [List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.cast_mk]
          congr 1; exact Fin.ext (by dsimp only [cur]; omega)
        have htake_t : (((List.finRange L).map tag).reverse).take (r + 1) =
            (((List.finRange L).map tag).reverse).take r ++ [tag cur] := by
          rw [List.take_succ_eq_append_getElem (by omega), hget_t]
        have htake_o : (((List.finRange L).map out).reverse).take (r + 1) =
            (((List.finRange L).map out).reverse).take r ++ [out cur] := by
          rw [List.take_succ_eq_append_getElem (by omega), hget_o]
        have hu_blk : adjOffset T u.val ≤ cur.val ∧ cur.val < adjOffset T (u.val + 1) := by
          have h := dirEdgeList_block_of_getElem T (i := cur.val)
            (by rw [dirEdgeList_length]; exact cur.isLt)
          rwa [← dirEdgeEquiv_val] at h
        have hoff_le : adjOffset T u.val ≤ 2 * T.edgeFinset.card :=
          adjOffset_le_twice_edges T (Nat.le_of_lt u.isLt)
        have he0 : (tag cur).f0.val = u.val := finOfNat_val (by omega)
        have he1 : (tag cur).f1.val = v.val := finOfNat_val (by omega)
        have he2 : (tag cur).f2.val = cur.val := finOfNat_val (by omega)
        have he3 : (tag cur).f3.val = adjOffset T u.val :=
          finOfNat_val (lt_of_le_of_lt hoff_le hLW)
        have hstep := stepBlock_append (eulerNextIncStep (W := W)) (false, z, z)
          ((((List.finRange L).map tag).reverse).take r) [tag cur]
        dsimp only at hstep
        set st := (stepBlock (eulerNextIncStep (W := W)) (false, z, z)
          ((((List.finRange L).map tag).reverse).take r)).1
        have hsucc_eq : (if st.1 && (tag cur).f0 == st.2.1 then st.2.2 else (tag cur).f3).val =
            (nextInc T cur).val := by
          have hnv : (nextInc T cur).val =
              if cur.val + 1 < adjOffset T (u.val + 1) then cur.val + 1 else adjOffset T u.val :=
            nextInc_val_eq T cur
          rw [hnv]
          by_cases hr0 : r = 0
          · subst hr0
            have hst0 : st = (false, z, z) := rfl
            rw [hst0]
            have hnot_lt : ¬ (cur.val + 1 < adjOffset T (u.val + 1)) := by
              have hle := adjOffset_le_twice_edges T (k := u.val + 1) (by omega)
              dsimp only [cur]; omega
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnot_lt, he3]
          · obtain ⟨hs1, hs_u, hs_idx⟩ := hih_st (by omega)
            let nxt : Fin L := ⟨L - r, by omega⟩
            have hnxt_eq : cur.val + 1 = nxt.val := by dsimp only [cur, nxt]; omega
            have hnxt_blk : adjOffset T (dirEdgeEquiv T nxt).val.1.val ≤ nxt.val ∧
                nxt.val < adjOffset T ((dirEdgeEquiv T nxt).val.1.val + 1) := by
              have h := dirEdgeList_block_of_getElem T (i := nxt.val)
                (by rw [dirEdgeList_length]; exact nxt.isLt)
              rwa [← dirEdgeEquiv_val] at h
            by_cases hlt : cur.val + 1 < adjOffset T (u.val + 1)
            · have hsame : (dirEdgeEquiv T nxt).val.1 = u := by
                have hlex := dirEdgeEquiv_lex_lt T (i := cur) (j := nxt)
                  (Fin.lt_def.mpr (by dsimp only [cur, nxt]; omega))
                have hge : u.val ≤ (dirEdgeEquiv T nxt).val.1.val := by
                  rcases hlex with h1 | ⟨h1, _⟩ <;> omega
                by_contra hne
                have hgt : u.val + 1 ≤ (dirEdgeEquiv T nxt).val.1.val := by
                  have : u.val ≠ (dirEdgeEquiv T nxt).val.1.val := fun h => hne (Fin.ext h.symm)
                  omega
                have hmono := adjOffset_mono T hgt
                omega
              have heq_t : ((tag cur).f0 == st.2.1) = true := by
                simp only [beq_iff_eq]; exact Fin.ext (by rw [he0, hs_u, hsame])
              simp only [hs1, heq_t, Bool.and_true, ↓reduceIte, hlt, hs_idx]
              exact hnxt_eq.symm
            · have hne : (dirEdgeEquiv T nxt).val.1 ≠ u := by
                intro h; rw [h] at hnxt_blk; omega
              have heq_f : ((tag cur).f0 == st.2.1) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro h; exact hne (Fin.ext (by rw [← hs_u, ← congrArg Fin.val h, he0]))
              simp only [hs1, heq_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hlt, he3]
        dsimp only
        rw [htake_t, htake_o, hstep]
        have hstep1 : stepBlock (eulerNextIncStep (W := W)) st [tag cur] =
            ((true, (tag cur).f0, (tag cur).f2), [out cur]) := by
          rw [stepBlock_singleton]
          simp only [eulerNextIncStep, he0, he1, he2, hsucc_eq, out]
          rfl
        rw [hstep1]
        exact ⟨by rw [hih_out], fun _ => ⟨rfl, he0, he2⟩⟩
  have h := (hgen L le_rfl).1
  have hlen1 : ((List.finRange L).map tag).reverse.length ≤ L := by simp
  have hlen2 : ((List.finRange L).map out).reverse.length ≤ L := by simp
  rw [List.take_of_length_le hlen1, List.take_of_length_le hlen2] at h
  dsimp only
  rw [h, List.reverse_reverse]

/-- Convert `leF1F0`-sorted `eulerNext` array `[(head k, tail k, rev k, eulerSucc k)]` to
`permArray W L (eulerSucc T) (fun _ => 1) (fun i => i.val)`. -/
@[expose]
def eulerToPermStep {W : ℕ} [NeZero W] :
    Fin W → EMElem W → Fin W × Option (EMElem W)
  | idx, e => (finOfNat W (idx.val + 1), some (mkElem W idx.val e.f3.val 1 idx.val))

theorem stepBlock_eulerToPerm {W n : ℕ} [NeZero W]
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W) :
    let L := 2 * T.edgeFinset.card
    (stepBlock (eulerToPermStep (W := W)) ⟨0, NeZero.pos W⟩
      ((List.finRange L).map fun k =>
        mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
          (revEdge T k).val (eulerSucc T k).val)).2 =
      permArray W L (eulerSucc T) (fun _ => 1) (fun i => i.val) := by
  let L := 2 * T.edgeFinset.card
  have hgen : ∀ (xs : List (Fin L)) (r0 : ℕ) (hr : r0 + xs.length ≤ L)
      (hxs : ∀ j (hj : j < xs.length), (xs[j]'hj).val = r0 + j),
      (stepBlock (eulerToPermStep (W := W)) ⟨r0, by omega⟩
        (xs.map fun k =>
          mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
            (revEdge T k).val (eulerSucc T k).val)).2 =
        xs.map fun k => mkElem W k.val (eulerSucc T k).val 1 k.val := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp [stepBlock_nil]
    | cons a tl ih =>
        intro r0 hr hxs
        simp only [List.length_cons] at hr
        have ha : a.val = r0 := by have h0 := hxs 0 (by simp); simpa using h0
        have hf3 : (mkElem W (dirEdgeEquiv T a).val.2.val (dirEdgeEquiv T a).val.1.val
            (revEdge T a).val (eulerSucc T a).val).f3.val = (eulerSucc T a).val :=
          finOfNat_val (by omega)
        have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
        rw [List.map_cons, stepBlock_cons]
        simp only [eulerToPermStep, hf3, hfn]
        rw [ih (r0 + 1) (by omega) (fun j hj => by
          have := hxs (j + 1) (by simp; omega); simp at this; omega), ← ha]
        rfl
  simpa [permArray_eq_map] using hgen (List.finRange L) 0 (by simp) (fun j hj => by simp)

/-! ### Phase 2 & Phase 3 streaming and fold primitives -/

/-- Extract `(u, adjOffset T u, T.degree u, 0)` for `u ∈ Fin n` from `ptrArray W T`. -/
@[expose]
def bipPtrInfoStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W) → EMElem W → (Bool × Fin W × Fin W) × Option (EMElem W)
  | (false, _, _), e => ((true, e.f0, ⟨0, NeZero.pos W⟩), none)
  | (true, prevOff, idx), e =>
      ((true, e.f0, finOfNat W (idx.val + 1)),
        some (mkElem W idx.val prevOff.val (e.f0.val - prevOff.val) 0))

theorem stepBlock_bipPtrInfo {W n : ℕ} [NeZero W] (hnW : n < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W) :
    (stepBlock (bipPtrInfoStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (ptrArray W T)).2 =
      (List.finRange n).map fun u => mkElem W u.val (adjOffset T u.val) (T.degree u) 0 := by
  let z : Fin W := ⟨0, NeZero.pos W⟩
  have hptr0 : ptrArray W T =
      mkElem W (adjOffset T 0) 0 0 0 ::
        ((List.finRange n).map fun u => mkElem W (adjOffset T (u.val + 1)) 0 0 0) := by
    rw [ptrArray_eq_map]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.ext_getElem <;> simp
  rw [hptr0, stepBlock_cons]
  simp only [bipPtrInfoStep, adjOffset_zero]
  have hf00 : (mkElem W 0 0 0 0).f0 = z := Fin.ext (finOfNat_val (NeZero.pos W))
  rw [hf00]
  have hgen : ∀ (xs : List (Fin n)) (r0 : ℕ) (hr : r0 + xs.length ≤ n)
      (hxs : ∀ j (hj : j < xs.length), (xs[j]'hj).val = r0 + j),
      (stepBlock (bipPtrInfoStep (W := W))
        (true, ⟨adjOffset T r0, by
          have := adjOffset_le_twice_edges T (k := r0) (by omega); omega⟩, ⟨r0, by omega⟩)
        (xs.map fun u => mkElem W (adjOffset T (u.val + 1)) 0 0 0)).2 =
        xs.map fun u => mkElem W u.val (adjOffset T u.val) (T.degree u) 0 := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp [stepBlock_nil]
    | cons a tl ih =>
        intro r0 hr hxs
        simp only [List.length_cons] at hr
        have ha : a.val = r0 := by have h0 := hxs 0 (by simp); simpa using h0
        have hlt1 : adjOffset T (r0 + 1) < W := by
          have := adjOffset_le_twice_edges T (k := r0 + 1) (by omega); omega
        have hf0 : (mkElem W (adjOffset T (a.val + 1)) 0 0 0).f0 =
            ⟨adjOffset T (r0 + 1), hlt1⟩ := Fin.ext (by rw [ha]; exact finOfNat_val hlt1)
        have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
        have hdeg : adjOffset T (r0 + 1) - adjOffset T r0 = T.degree a := by
          have h := adjOffset_succ T (k := r0) (by omega)
          have hfa : (⟨r0, by omega⟩ : Fin n) = a := Fin.ext ha.symm
          rw [hfa] at h; omega
        rw [List.map_cons, stepBlock_cons]
        simp only [bipPtrInfoStep, hf0, hfn]
        rw [hdeg, List.map_cons, ih (r0 + 1) (by omega) (fun j hj => by
          have := hxs (j + 1) (by simp; omega); simp at this; omega)]
        congr 1; simp only [ha]
  simpa only [adjOffset_zero] using hgen (List.finRange n) 0 (by simp) (fun j hj => by simp)

/-- Two-stream step joining vertex info `[(u, adjOffset T u, deg u, 0)]` with
`cycleRankArray W L cid rank clen` to produce `bipartiteCertArray W n (eulerColor T rank)`. -/
@[expose]
def bipColorJoinStep {W : ℕ} [NeZero W] :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some v, some c =>
      if v.f2.val = 0 then ((), true, false, some (mkElem W v.f0.val 0 0 0))
      else if c.f0.val < v.f1.val then ((), false, true, none)
      else ((), true, true, some (mkElem W v.f0.val (c.f2.val % 2) 0 0))
  | (), some v, none => ((), true, false, some (mkElem W v.f0.val 0 0 0))
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_bipColorJoin {W n : ℕ} [NeZero W] (hnW : n < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W)
    {cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hrankW : ∀ i, rank i < W) :
    let L := 2 * T.edgeFinset.card
    let vInfo := (List.finRange n).map fun u => mkElem W u.val (adjOffset T u.val) (T.degree u) 0
    (runTwoStream (bipColorJoinStep (W := W)) () vInfo
      (cycleRankArray W L cid rank clen)).2 =
      bipartiteCertArray W n (eulerColor T rank) := by
  let L := 2 * T.edgeFinset.card
  let cr (i : Fin L) : EMElem W := mkElem W i.val (cid i) (rank i) (clen i)
  let vi (u : Fin n) : EMElem W := mkElem W u.val (adjOffset T u.val) (T.degree u) 0
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (j : ℕ) (hj : j ≤ L)
      (hle : j ≤ adjOffset T k),
      (runTwoStream (bipColorJoinStep (W := W)) ()
        (((List.finRange n).drop k).map vi) (((List.finRange L).drop j).map cr)).2 =
        ((List.finRange n).drop k).map fun u =>
          mkElem W u.val (if eulerColor T rank u then 1 else 0) 0 0 := by
    intro k hk j hj
    generalize hd : (n - k) + (L - j) = d
    induction d using Nat.strongRecOn generalizing k j with
    | ind d ih =>
        intro hle
        by_cases hkn : k = n
        · subst hkn
          have hnil : ∀ ys : List (EMElem W),
              (runTwoStream (bipColorJoinStep (W := W)) () [] ys).2 = [] := by
            intro ys; induction ys with
            | nil => simp [runTwoStream_nil_nil]
            | cons _ _ ihy => simp [runTwoStream_nil_cons, bipColorJoinStep, ihy]
          simp [List.drop_eq_nil_of_le, hnil]
        · have hklt : k < n := by omega
          let u : Fin n := ⟨k, hklt⟩
          have hdrop_v : (List.finRange n).drop k = u :: (List.finRange n).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [u]
          have hdeg_le : T.degree u ≤ L := by
            have h1 := adjOffset_succ T hklt
            have h2 := adjOffset_le_twice_edges T (k := k + 1) (by omega)
            dsimp only [u]; omega
          have hoff_lt : adjOffset T k < W := by
            have := adjOffset_le_twice_edges T (k := k) (by omega); omega
          have hvf0 : (vi u).f0.val = k := finOfNat_val (by omega)
          have hvf1 : (vi u).f1.val = adjOffset T k := finOfNat_val hoff_lt
          have hvf2 : (vi u).f2.val = T.degree u := finOfNat_val (by omega)
          by_cases hdeg0 : T.degree u = 0
          · have hcol_u : (if eulerColor T rank u then 1 else 0) = 0 := by
              simp [eulerColor_of_deg_zero _ _ hdeg0]
            have hle_next : j ≤ adjOffset T (k + 1) := by
              rw [adjOffset_succ T hklt]; exact le_trans hle (Nat.le_add_right _ _)
            rw [hdrop_v, List.map_cons, List.map_cons]
            cases hys : ((List.finRange L).drop j).map cr with
            | nil =>
                rw [runTwoStream_cons_nil]
                simp only [bipColorJoinStep, hvf0, hcol_u]
                rw [← hys, ih ((n - (k + 1)) + (L - j)) (by omega) (k + 1) (by omega) j hj rfl
                  hle_next]
            | cons y yt =>
                rw [runTwoStream_cons_cons]
                simp only [bipColorJoinStep, hvf2, hdeg0, ↓reduceIte, Bool.true_or,
                  Bool.false_eq_true, hvf0, hcol_u]
                rw [← hys, ih ((n - (k + 1)) + (L - j)) (by omega) (k + 1) (by omega) j hj rfl
                  hle_next]
          · have hdeg_pos : 0 < T.degree u := Nat.pos_of_ne_zero hdeg0
            have hoff_ltL : adjOffset T k < L := by
              have h1 := adjOffset_succ T hklt
              have h2 := adjOffset_le_twice_edges T (k := k + 1) (by omega)
              dsimp only [u] at hdeg_pos; omega
            have hjlt : j < L := by omega
            have hdrop_c : (List.finRange L).drop j =
                ⟨j, hjlt⟩ :: (List.finRange L).drop (j + 1) := by
              rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
            have hcf0 : (cr ⟨j, hjlt⟩).f0.val = j := finOfNat_val (by omega)
            rw [hdrop_v, hdrop_c, List.map_cons, List.map_cons]
            rw [runTwoStream_cons_cons]
            simp only [bipColorJoinStep, hvf2, hdeg0, ↓reduceIte, hcf0, hvf1]
            by_cases hlt : j < adjOffset T k
            · simp only [hlt, ↓reduceIte, Bool.false_or, Bool.not_true, Bool.false_eq_true]
              rw [← List.map_cons, ← hdrop_v]
              exact ih ((n - k) + (L - (j + 1))) (by omega) k hk (j + 1) (by omega) rfl (by omega)
            · have hjeq : j = adjOffset T k := by omega
              have hcf2 : (cr ⟨j, hjlt⟩).f2.val = rank ⟨j, hjlt⟩ :=
                finOfNat_val (hrankW ⟨j, hjlt⟩)
              have hfin_eq : (⟨j, hjlt⟩ : Fin L) = firstOutEdge T u hdeg_pos := Fin.ext hjeq
              have hcol_eq : rank ⟨j, hjlt⟩ % 2 = if eulerColor T rank u then 1 else 0 := by
                simp only [eulerColor_of_deg_pos _ _ hdeg_pos, hfin_eq]
                have hmod : rank (firstOutEdge T u hdeg_pos) % 2 < 2 := Nat.mod_lt _ (by omega)
                by_cases h1 : rank (firstOutEdge T u hdeg_pos) % 2 = 1
                · simp [h1]
                · simp [h1]; omega
              simp only [hlt, ↓reduceIte, Bool.true_or, hvf0, hcf2, hcol_eq, List.map_cons]
              have hle_next : j + 1 ≤ adjOffset T (k + 1) := by
                rw [adjOffset_succ T hklt]; dsimp only [u] at hdeg_pos; omega
              rw [ih ((n - (k + 1)) + (L - (j + 1))) (by omega) (k + 1) (by omega) (j + 1)
                (by omega) rfl hle_next]
  simpa [cycleRankArray_eq_map, bipartiteCertArray_eq_map, vi, cr] using
    hgen 0 (Nat.zero_le n) 0 (Nat.zero_le L)
    (Nat.zero_le _)

/-- 1-to-many sorted join attaching vertex attribute from `tbl` (key `f0 = 0..n-1`) onto a
`leF0`-monotone edge stream `xs` (all `e.f0 < n`), emitting `comb tbl[e.f0] e`. -/
@[expose]
def bipAnnotJoinStep {W : ℕ} (comb : EMElem W → EMElem W → EMElem W) :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some e, some v =>
      if e.f0.val = v.f0.val then ((), true, false, some (comb v e))
      else ((), false, true, none)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_bipAnnotJoin {W n : ℕ} [NeZero W] (hnW : n < W)
    (comb : EMElem W → EMElem W → EMElem W) (attr : Fin n → ℕ)
    {xs : List (EMElem W)}
    (hxs_lt : ∀ e ∈ xs, e.f0.val < n)
    (hxs_mono : xs.Pairwise fun a b => a.f0.val ≤ b.f0.val) :
    let tbl := (List.finRange n).map fun v => mkElem W v.val (attr v) 0 0
    (runTwoStream (bipAnnotJoinStep comb) () xs tbl).2 =
      xs.map fun e =>
        if h : e.f0.val < n then
          comb (mkElem W e.f0.val (attr ⟨e.f0.val, h⟩) 0 0) e
        else e := by
  have hgen : ∀ (r0 : ℕ) (hr0 : r0 ≤ n) (ys : List (EMElem W)),
      (∀ e ∈ ys, r0 ≤ e.f0.val ∧ e.f0.val < n) →
      (ys.Pairwise fun a b => a.f0.val ≤ b.f0.val) →
      (runTwoStream (bipAnnotJoinStep comb) () ys
        (((List.finRange n).drop r0).map fun v => mkElem W v.val (attr v) 0 0)).2 =
        ys.map fun e =>
          if h : e.f0.val < n then
            comb (mkElem W e.f0.val (attr ⟨e.f0.val, h⟩) 0 0) e
          else e := by
    intro r0 hr0 ys
    generalize hd : ys.length + (n - r0) = d
    induction d using Nat.strongRecOn generalizing r0 ys with
    | ind d ih =>
        intro hys_k hys_m
        cases ys with
        | nil =>
            have hnil : ∀ zs : List (EMElem W),
                (runTwoStream (bipAnnotJoinStep comb) () [] zs).2 = [] := by
              intro zs; induction zs with
              | nil => simp [runTwoStream_nil_nil]
              | cons _ _ ihz => simp [runTwoStream_nil_cons, bipAnnotJoinStep, ihz]
            simpa using hnil _
        | cons e et =>
            have he := hys_k e List.mem_cons_self
            have hr0_lt : r0 < n := by omega
            have hdrop : (List.finRange n).drop r0 =
                ⟨r0, hr0_lt⟩ :: (List.finRange n).drop (r0 + 1) := by
              rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
            rw [hdrop, List.map_cons]
            rw [runTwoStream_cons_cons]
            have hvf0 : (mkElem W r0 (attr ⟨r0, hr0_lt⟩) 0 0).f0.val = r0 :=
              finOfNat_val (by omega)
            simp only [bipAnnotJoinStep, hvf0]
            by_cases heq : e.f0.val = r0
            · simp only [heq, ↓reduceIte, Bool.true_or, Bool.false_eq_true, List.map_cons]
              have hcons : mkElem W r0 (attr ⟨r0, hr0_lt⟩) 0 0 ::
                  ((List.finRange n).drop (r0 + 1)).map (fun v => mkElem W v.val (attr v) 0 0) =
                  ((List.finRange n).drop r0).map (fun v => mkElem W v.val (attr v) 0 0) := by
                rw [hdrop, List.map_cons]
              rw [hcons]
              rw [List.pairwise_cons] at hys_m
              have hrec := ih (et.length + (n - r0)) (by simp only [List.length_cons] at hd; omega)
                r0 hr0 et rfl (fun x hx => hys_k x (List.mem_cons_of_mem e hx)) hys_m.2
              rw [hrec]
              simp only [hr0_lt, ↓reduceDIte]
            · simp only [heq, ↓reduceIte, Bool.false_or, Bool.not_true, Bool.false_eq_true]
              exact ih ((e :: et).length + (n - (r0 + 1))) (by omega) (r0 + 1) (by omega)
                (e :: et) rfl (fun x hx => by
                  have hx' := hys_k x hx
                  have hge : e.f0.val ≤ x.f0.val := by
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hmem
                    · exact le_rfl
                    · exact (List.pairwise_cons.mp hys_m).1 x hmem
                  omega) hys_m
  simpa using hgen 0 (Nat.zero_le n) xs (fun e he => ⟨Nat.zero_le _, hxs_lt e he⟩) hxs_mono

/-- Fold step scanning annotated edges `[(u, v, col u, col v)]` for any same-color edge. -/
@[expose]
def bipSameColorStep {W : ℕ} :
    (Bool × Fin W × Fin W) → EMElem W → (Bool × Fin W × Fin W)
  | (true, a, b), _ => (true, a, b)
  | (false, a, b), e => if e.f2 = e.f3 then (true, e.f0, e.f1) else (false, a, b)

theorem foldl_bipSameColor {W : ℕ} [NeZero W] (xs : List (EMElem W)) :
    let z : Fin W := ⟨0, NeZero.pos W⟩
    let res := xs.foldl (bipSameColorStep (W := W)) (false, z, z)
    (res.1 = false → ∀ e ∈ xs, e.f2 ≠ e.f3) ∧
    (res.1 = true → ∃ e ∈ xs, e.f2 = e.f3 ∧ res.2.1 = e.f0 ∧ res.2.2 = e.f1) := by
  let z : Fin W := ⟨0, NeZero.pos W⟩
  have hstay : ∀ (ys : List (EMElem W)) (a b : Fin W),
      ys.foldl (bipSameColorStep (W := W)) (true, a, b) = (true, a, b) := by
    intro ys; induction ys with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro a b; exact ih a b
  induction xs with
  | nil => exact ⟨fun _ _ h => by simp at h, fun h => by simp at h⟩
  | cons x xt ih =>
      simp only [List.foldl_cons, bipSameColorStep]
      by_cases heq : x.f2 = x.f3
      · simp only [heq, ↓reduceIte, hstay]
        exact ⟨fun h => (by cases h), fun _ => ⟨x, List.mem_cons_self, heq, rfl, rfl⟩⟩
      · simp only [heq, ↓reduceIte]
        refine ⟨fun hf e he => ?_, fun ht => ?_⟩
        · simp only [List.mem_cons] at he
          rcases he with rfl | hmem
          · exact heq
          · exact ih.1 hf e hmem
        · obtain ⟨e, he, h1, h2, h3⟩ := ih.2 ht
          exact ⟨e, List.mem_cons_of_mem x he, h1, h2, h3⟩

/-- Fold step reading `adjOffset T a` and `adjOffset T b` from `ptrArray W T`. -/
@[expose]
def bipReadPtrABStep {W : ℕ} [NeZero W] (a b : Fin W) :
    (Fin W × Fin W × Fin W) → EMElem W → (Fin W × Fin W × Fin W)
  | (idx, oA, oB), e =>
      (finOfNat W (idx.val + 1),
        if idx = a then e.f0 else oA,
        if idx = b then e.f0 else oB)

theorem foldl_bipReadPtrAB {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W)
    (a b : Fin n) :
    let z : Fin W := ⟨0, NeZero.pos W⟩
    let res := (ptrArray W T).foldl (bipReadPtrABStep ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) (z, z, z)
    res.2.1.val = adjOffset T a.val ∧ res.2.2.val = adjOffset T b.val := by
  let z : Fin W := ⟨0, NeZero.pos W⟩
  let aF : Fin W := ⟨a.val, by omega⟩
  let bF : Fin W := ⟨b.val, by omega⟩
  have hgen : ∀ k (hk : k ≤ n + 1),
      let res := (((List.range (n + 1)).take k).map fun i =>
        mkElem W (adjOffset T i) 0 0 0).foldl (bipReadPtrABStep aF bF) (z, z, z)
      res.1.val = k ∧
      (a.val < k → res.2.1.val = adjOffset T a.val) ∧
      (b.val < k → res.2.2.val = adjOffset T b.val) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun h => by omega, fun h => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨hidx, hA, hB⟩ := ih (by omega)
        have htake : (List.range (n + 1)).take (r + 1) = (List.range (n + 1)).take r ++ [r] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        set st := (((List.range (n + 1)).take r).map fun i =>
          mkElem W (adjOffset T i) 0 0 0).foldl (bipReadPtrABStep aF bF) (z, z, z)
        have hoff_lt : adjOffset T r < W := by
          have := adjOffset_le_twice_edges T (k := r) (by omega); omega
        have hf0 : (mkElem W (adjOffset T r) 0 0 0).f0.val = adjOffset T r :=
          finOfNat_val hoff_lt
        dsimp only [bipReadPtrABStep]
        refine ⟨by rw [finOfNat_val (by rw [hidx]; omega), hidx], fun ha => ?_, fun hb => ?_⟩
        · by_cases heq : st.1 = aF
          · have hra : r = a.val := by rw [← hidx, heq]
            simp only [heq, ↓reduceIte]; rw [hf0, hra]
          · have hne : r ≠ a.val := fun h => heq (Fin.ext (by rw [hidx, h]))
            simp only [heq, ↓reduceIte]; exact hA (by omega)
        · by_cases heq : st.1 = bF
          · have hrb : r = b.val := by rw [← hidx, heq]
            simp only [heq, ↓reduceIte]; rw [hf0, hrb]
          · have hne : r ≠ b.val := fun h => heq (Fin.ext (by rw [hidx, h]))
            simp only [heq, ↓reduceIte]; exact hB (by omega)
  have h := hgen (n + 1) le_rfl
  simp only [List.take_of_length_le (by simp : (List.range (n + 1)).length ≤ n + 1)] at h
  exact ⟨h.2.1 (by omega), h.2.2 (by omega)⟩

/-- Fold step reading `(cid idxA, rank idxA, clen idxA, rank idxB)` from `cycleRankArray`. -/
@[expose]
def bipReadRankABStep {W : ℕ} (idxA idxB : Fin W) :
    (Fin W × Fin W × Fin W × Fin W) → EMElem W → (Fin W × Fin W × Fin W × Fin W)
  | (cA, rA, clA, rB), e =>
      (if e.f0 = idxA then e.f1 else cA,
       if e.f0 = idxA then e.f2 else rA,
       if e.f0 = idxA then e.f3 else clA,
       if e.f0 = idxB then e.f2 else rB)

theorem foldl_bipReadRankAB {W L : ℕ} [NeZero W] (hLW : L < W)
    {cid rank clen : Fin L → ℕ}
    (hcidW : ∀ i, cid i < W) (hrankW : ∀ i, rank i < W) (hclenW : ∀ i, clen i < W)
    (ea eb : Fin L) :
    let z : Fin W := ⟨0, NeZero.pos W⟩
    let res := (cycleRankArray W L cid rank clen).foldl
      (bipReadRankABStep ⟨ea.val, by omega⟩ ⟨eb.val, by omega⟩) (z, z, z, z)
    res.1.val = cid ea ∧ res.2.1.val = rank ea ∧
      res.2.2.1.val = clen ea ∧ res.2.2.2.val = rank eb := by
  let z : Fin W := ⟨0, NeZero.pos W⟩
  let aF : Fin W := ⟨ea.val, by omega⟩
  let bF : Fin W := ⟨eb.val, by omega⟩
  have hgen : ∀ k (hk : k ≤ L),
      let res := (((List.finRange L).take k).map fun i =>
        mkElem W i.val (cid i) (rank i) (clen i)).foldl
          (bipReadRankABStep aF bF) (z, z, z, z)
      (ea.val < k → res.1.val = cid ea ∧ res.2.1.val = rank ea ∧ res.2.2.1.val = clen ea) ∧
      (eb.val < k → res.2.2.2.val = rank eb) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun h => by omega, fun h => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨hA, hB⟩ := ih (by omega)
        let cur : Fin L := ⟨r, by omega⟩
        have htake : (List.finRange L).take (r + 1) = (List.finRange L).take r ++ [cur] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [cur]
        rw [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        have hf0 : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f0 = ⟨r, by omega⟩ :=
          Fin.ext (finOfNat_val (by omega))
        have hf1 : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f1.val = cid cur :=
          finOfNat_val (hcidW cur)
        have hf2 : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f2.val = rank cur :=
          finOfNat_val (hrankW cur)
        have hf3 : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f3.val = clen cur :=
          finOfNat_val (hclenW cur)
        dsimp only [bipReadRankABStep]
        refine ⟨fun ha => ?_, fun hb => ?_⟩
        · by_cases heq : r = ea.val
          · have hcur : cur = ea := Fin.ext heq
            have hf0_eq : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f0 = aF :=
              hf0.trans (Fin.ext heq)
            simp only [hf0_eq, ↓reduceIte, hf1, hf2, hf3]
            rw [hcur]; exact ⟨rfl, rfl, rfl⟩
          · have hf0_ne : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f0 ≠ aF :=
              fun h => heq (by have := congrArg Fin.val (hf0.symm.trans h); exact this)
            simp only [hf0_ne, ↓reduceIte]; exact hA (by omega)
        · by_cases heq : r = eb.val
          · have hcur : cur = eb := Fin.ext heq
            have hf0_eq : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f0 = bF :=
              hf0.trans (Fin.ext heq)
            simp only [hf0_eq, ↓reduceIte, hf2]
            rw [hcur]
          · have hf0_ne : (mkElem W cur.val (cid cur) (rank cur) (clen cur)).f0 ≠ bF :=
              fun h => heq (by have := congrArg Fin.val (hf0.symm.trans h); exact this)
            simp only [hf0_ne, ↓reduceIte]; exact hB (by omega)
  have h := hgen L le_rfl
  simp only [List.take_of_length_le (by simp : (List.finRange L).length ≤ L)] at h
  exact ⟨(h.1 ea.isLt).1, (h.1 ea.isLt).2.1, (h.1 ea.isLt).2.2, h.2 eb.isLt⟩

/-- Lock-step combiner tagging each directed edge `(u, v)` with `(inArc, arcPos)`. -/
@[expose]
def bipArcTagFn {W : ℕ} [NeZero W] (cidA rankA P posB : Fin W)
    (eDir eRank : EMElem W) : Option (EMElem W) :=
  let pos := eulerArcPos rankA.val P.val eRank.f2.val
  let inA := eulerInArc cidA.val rankA.val P.val posB.val eRank.f1.val eRank.f2.val
  some (mkElem W eDir.f0.val eDir.f1.val (if inA then 1 else 0) pos)

theorem bipArcTagFn_eval {W : ℕ} [NeZero W] (cidA rankA P posB : Fin W)
    (eDir eRank : EMElem W) :
    bipArcTagFn cidA rankA P posB eDir eRank =
      let pos := eulerArcPos rankA.val P.val eRank.f2.val
      let inA := eulerInArc cidA.val rankA.val P.val posB.val eRank.f1.val eRank.f2.val
      some (mkElem W eDir.f0.val eDir.f1.val (if inA then 1 else 0) pos) := rfl

/-- Lock-step filter selecting surviving arc edges `inA e ∧ ¬ inA (rev e)` and emitting
`(pos e, tail e, e, 0)`. -/
@[expose]
def bipArcSurvStep {W : ℕ} [NeZero W] :
    Fin W → Option (EMElem W) → Option (EMElem W) → Fin W × Bool × Bool × Option (EMElem W)
  | idx, some a, some b =>
      let idx' := finOfNat W (idx.val + 1)
      if a.f2.val = 1 ∧ b.f2.val = 0 then
        (idx', true, true, some (mkElem W a.f3.val a.f0.val idx.val 0))
      else (idx', true, true, none)
  | idx, some _, none => (idx, true, false, none)
  | idx, none, some _ => (idx, false, true, none)
  | idx, none, none => (idx, false, false, none)

theorem runTwoStream_bipArcSurv {W n : ℕ} [NeZero W] (hnW : n < W) (hW2 : 2 ≤ W)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hLW : 2 * T.edgeFinset.card < W)
    (inA : Fin (2 * T.edgeFinset.card) → Bool)
    (pos : Fin (2 * T.edgeFinset.card) → ℕ) (hposW : ∀ i, pos i < W) :
    let L := 2 * T.edgeFinset.card
    let xs := (List.finRange L).map fun i =>
      mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
        (if inA i then 1 else 0) (pos i)
    let ys := (List.finRange L).map fun i =>
      mkElem W (dirEdgeEquiv T i).val.2.val (dirEdgeEquiv T i).val.1.val
        (if inA (revEdge T i) then 1 else 0) (pos (revEdge T i))
    (runTwoStream (bipArcSurvStep (W := W)) ⟨0, NeZero.pos W⟩ xs ys).2 =
      ((List.finRange L).filter fun i => inA i && !inA (revEdge T i)).map fun i =>
        mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0 := by
  let L := 2 * T.edgeFinset.card
  have hgen : ∀ (ks : List (Fin L)) (r0 : ℕ) (hr : r0 + ks.length ≤ L)
      (hks : ∀ j (hj : j < ks.length), (ks[j]'hj).val = r0 + j),
      (runTwoStream (bipArcSurvStep (W := W)) ⟨r0, by omega⟩
        (ks.map fun i =>
          mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
            (if inA i then 1 else 0) (pos i))
        (ks.map fun i =>
          mkElem W (dirEdgeEquiv T i).val.2.val (dirEdgeEquiv T i).val.1.val
            (if inA (revEdge T i) then 1 else 0) (pos (revEdge T i)))).2 =
        (ks.filter fun i => inA i && !inA (revEdge T i)).map fun i =>
          mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0 := by
    intro ks
    induction ks with
    | nil => intro _ _ _; simp [runTwoStream_nil_nil]
    | cons a tl ih =>
        intro r0 hr hks
        simp only [List.length_cons] at hr
        have ha : a.val = r0 := by have h0 := hks 0 (by simp); simpa using h0
        have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
        have hf0 : (mkElem W (dirEdgeEquiv T a).val.1.val (dirEdgeEquiv T a).val.2.val
            (if inA a then 1 else 0) (pos a)).f0.val = (dirEdgeEquiv T a).val.1.val :=
          finOfNat_val (by omega)
        have hf3 : (mkElem W (dirEdgeEquiv T a).val.1.val (dirEdgeEquiv T a).val.2.val
            (if inA a then 1 else 0) (pos a)).f3.val = pos a :=
          finOfNat_val (hposW a)
        have ha2 : (mkElem W (dirEdgeEquiv T a).val.1.val (dirEdgeEquiv T a).val.2.val
            (if inA a then 1 else 0) (pos a)).f2.val = if inA a then 1 else 0 :=
          finOfNat_val (by split_ifs <;> omega)
        have hb2 : (mkElem W (dirEdgeEquiv T a).val.2.val (dirEdgeEquiv T a).val.1.val
            (if inA (revEdge T a) then 1 else 0) (pos (revEdge T a))).f2.val =
            if inA (revEdge T a) then 1 else 0 :=
          finOfNat_val (by split_ifs <;> omega)
        rw [List.map_cons, List.map_cons]
        rw [runTwoStream_cons_cons]
        simp only [bipArcSurvStep, hfn, ha2, hb2]
        have hrec := ih (r0 + 1) (by omega) (fun j hj => by
          have := hks (j + 1) (by simp; omega); simp at this; omega)
        cases h1 : inA a <;> cases h2 : inA (revEdge T a)
        · simp [h1, h2, hrec]
        · simp [h1, h2, hrec]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, and_self, Bool.true_or,
            List.filter_cons, Bool.not_false, Bool.and_true, List.map_cons]
          simp only [h1, ↓reduceIte] at hf0 hf3
          simp only [hf0, hf3, hrec, ha]
        · simp [h1, h2, hrec]
  simpa using hgen (List.finRange L) 0 (by simp) (fun j hj => by simp)

/-! ### Phase 1 (`emBuildEulerAndRank`) -/

/-- Slot address inside `scrBase` for `emCertifyBipartite`: slots `0..9` have width `2 * Q` blocks
each, and `emCycleRank` scratch occupies `71 * Q` blocks starting at offset `20 * Q` (total
`91 * Q` blocks, where `Q = numBlocks B (n + 1 + 2 * m_G)`). -/
@[expose]
def bipSlot {W : ℕ} [NeZero W] (B : ℕ) (nF mGF scrBase : Fin W) (idx : ℕ) : Fin W :=
  finOfNat W (scrBase.val + idx * (2 * numBlocks B (nF.val + 1 + 2 * mGF.val)))

/-- Phase 1 of `emCertifyBipartite`: given `(nF, mGF, mTF, ptrT, edgeT, scrBase)`, materializes
`dirEdgeArray W T` at slot `0`, computes `eulerSucc T`, and runs `emCycleRank` to write
`cycleRankArray W L cid rank clen` at slot `4`. -/
def emBuildEulerAndRank {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let St := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (st : St) (idx : ℕ) : Fin W := bipSlot B st.1 st.2.1 st.2.2.2.2.2 idx
  let qL (st : St) : Fin W := finOfNat W (numBlocks B (2 * st.2.2.1.val))
  let lF (st : St) : Fin W := finOfNat W (2 * st.2.2.1.val)
  let z : Fin W := ⟨0, NeZero.pos W⟩
  let pMat : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      (st, (st.2.2.2.1, finOfNat W (numBlocks B (st.1.val + 1)),
            st.2.2.2.2.1, qL st, sl st 0, (false, z, z))))
    |>.comp ((emTwoStream hF4 (matDirStep (W := W))).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pTag : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 0, qL st, sl st 1, (false, z, z, z))))
    |>.comp ((emScanMap hF3 (eulerTagFirstStep (W := W))).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pRev1 : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 1, lF st, sl st 2)))
    |>.comp ((emReverse hF3).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pNext : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 2, qL st, sl st 3, (false, z, z))))
    |>.comp ((emScanMap hF3 (eulerNextIncStep (W := W))).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pRev2 : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 3, lF st, sl st 1)))
    |>.comp ((emReverse hF3).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pSort : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 1, qL st, sl st 9, sl st 2)))
    |>.comp ((emSort (leF1F0 (W := W))).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pPerm : EMProg W M B St St :=
    EMProg.pure (fun st : St => (st, (sl st 2, qL st, sl st 3, z)))
    |>.comp ((emScanMap hF3 (eulerToPermStep (W := W))).first St)
    |>.comp (EMProg.pure Prod.fst)
  let pRank : EMProg W M B St Unit :=
    EMProg.pure (fun st : St => (lF st, sl st 3, sl st 4, sl st 10))
    |>.comp (emCycleRank hF8)
  pMat.comp (pTag.comp (pRev1.comp (pNext.comp (pRev2.comp (pSort.comp (pPerm.comp pRank))))))

/-- Helper compressing the common `(pure (x ↦ (x, f x)) ; first p ; pure Prod.fst)` idiom. -/
theorem run_pure_first_fst {W M B : ℕ} [NeZero W] {A C D : Type}
    [BoundedCtrl W A] [BoundedCtrl W D]
    {f : A → C} {p : EMProg W M B C D} {a : A} {d : D}
    {cfg cfg' : EMConfig W (M / B)} {io : ℕ}
    (hwf : cfg.WellFormed B) (hr : p.Run (f a) cfg d cfg' io) :
    (((EMProg.pure fun x : A => (x, f x)).comp (p.first A)).comp (EMProg.pure Prod.fst)).Run
      a cfg a cfg' io := by
  have h1 := EMProg.run_comp hwf (EMProg.run_pure (fun x : A => (x, f x)) a cfg)
    (EMProg.run_first A hr)
  simpa only [Nat.zero_add, Nat.add_zero] using
    EMProg.run_comp hwf h1 (EMProg.run_pure Prod.fst (a, d) cfg')

theorem card_edgeFinset_le_of_le {n : ℕ} {T G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hTleG : T ≤ G) :
    T.edgeFinset.card ≤ G.edgeFinset.card := by
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTleG he
  exact Finset.card_le_card hsub

theorem emBuildEulerAndRank_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {n : ℕ} {G T : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTleG : T ≤ G)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    (h4mW : 4 * G.edgeFinset.card < W)
    {ptrT edgeT scrBase : Fin W}
    (hscrW : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjP : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrT.val ∨
      ptrT.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjE : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeT.val ∨
      edgeT.val + numBlocks B (2 * T.edgeFinset.card) ≤ scrBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrepT : AdjRowRep W B T cfg.disk ptrT.val edgeT.val) :
    let L := 2 * T.edgeFinset.card
    let Q := numBlocks B (n + 1 + 2 * G.edgeFinset.card)
    ∃ (cid rank clen : Fin L → ℕ) (cfg' : EMConfig W (M / B)) (io : ℕ),
      IsCycleRanking (eulerSucc T) (fun _ => 1) (fun i => i.val) cid rank clen ∧
      (emBuildEulerAndRank (W := W) (M := M) (B := B) hF8).Run
        (⟨n, by omega⟩, ⟨G.edgeFinset.card, by omega⟩,
          ⟨T.edgeFinset.card, by have := card_edgeFinset_le_of_le hTleG; omega⟩,
          ptrT, edgeT, scrBase) cfg () cfg' io ∧
      io ≤ 1440 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      DiskSlice cfg'.disk B (scrBase.val + 0 * (2 * Q)) (dirEdgeArray W T) ∧
      DiskSlice cfg'.disk B (scrBase.val + 4 * (2 * Q)) (cycleRankArray W L cid rank clen) ∧
      (∀ a, a < scrBase.val ∨ scrBase.val + 91 * Q ≤ a → cfg'.disk a = cfg.disk a) := by
  let L := 2 * T.edgeFinset.card
  set N := n + 1 + 2 * G.edgeFinset.card
  set Q := numBlocks B N
  let qL_nat := numBlocks B L
  have hmT_le : T.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_le_of_le hTleG
  have hqL_le : qL_nat ≤ Q := numBlocks_mono (by omega)
  have hq2mT_le : numBlocks B (2 * T.edgeFinset.card) ≤ Q := hqL_le
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := by
    exact scanIO_le_sortIO _ _ _
  let nF : Fin W := ⟨n, by omega⟩
  let mGF : Fin W := ⟨G.edgeFinset.card, by omega⟩
  let mTF : Fin W := ⟨T.edgeFinset.card, by omega⟩
  let inp : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W := (nF, mGF, mTF, ptrT, edgeT, scrBase)
  let slF (idx : ℕ) : Fin W := bipSlot B nF mGF scrBase idx
  have hsl_val : ∀ idx ≤ 10, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 20 * Q := by nlinarith
      omega)
  have hfn_qL : finOfNat W qL_nat = ⟨qL_nat, by
      have := numBlocks_le_self (B := B) (N := L) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := L) hB; omega))
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) = ⟨numBlocks B (n + 1), by
      have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_L : finOfNat W L = ⟨L, by omega⟩ := Fin.ext (finOfNat_val (by omega))
  -- Step 1: Materialize dirEdgeArray W T at s0
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hds₁, hpres₁⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) T (by omega)
      (outBase := slF 0)
      (by rw [hsl_val 0 (by omega)]
          have : numBlocks B (n + 1 + 2 * T.edgeFinset.card) ≤ Q := numBlocks_mono (by omega)
          rcases hdisjP with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 0 (by omega)]
          have : numBlocks B (n + 1 + 2 * T.edgeFinset.card) ≤ Q := numBlocks_mono (by omega)
          rcases hdisjE with h | h <;> [left; right] <;> omega)
      hwf hrepT
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  -- Step 2: Tag firstIdx (s0 -> s1)
  obtain ⟨cfg₂, hrun₂, hds₂, hpres₂⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (eulerTagFirstStep (W := W))
      (inBase := slF 0) (outBase := slF 1) (xs := dirEdgeArray W T)
      (by rw [dirEdgeArray_length]; omega)
      (by rw [dirEdgeArray_length, hsl_val 0 (by omega), hsl_val 1 (by omega)]; right; omega)
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₁ hwf₁ hds₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have htag_eq := stepBlock_eulerTagFirst (W := W) (by omega) T (by omega)
  rw [htag_eq] at hds₂
  let tagList := (List.finRange L).map fun i =>
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
      i.val (adjOffset T (dirEdgeEquiv T i).val.1.val)
  have htag_len : tagList.length = L := by simp [tagList]
  -- Step 3: Reverse s1 -> s2
  obtain ⟨cfg₃, hrun₃, hds₃, hpres₃⟩ :=
    emReverse_run hB (by omega : 3 ≤ M / B) (inBase := slF 1) (len := ⟨L, by omega⟩)
      (outBase := slF 2) (xs := tagList) (by rw [htag_len]; omega) htag_len.symm
      (by rw [htag_len, hsl_val 1 (by omega), hsl_val 2 (by omega)]; right; omega) hwf₂ hds₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  -- Step 4: Backward scan eulerNextIncStep (s2 -> s3)
  obtain ⟨cfg₄, hrun₄, hds₄, hpres₄⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (eulerNextIncStep (W := W))
      (inBase := slF 2) (outBase := slF 3) (xs := tagList.reverse)
      (by rw [List.length_reverse, htag_len]; omega)
      (by rw [List.length_reverse, htag_len, hsl_val 2 (by omega), hsl_val 3 (by omega)]
          right; omega)
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₃ hwf₃ hds₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  let nextRev := (stepBlock (eulerNextIncStep (W := W))
    (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) tagList.reverse).2
  have hnext_eq := stepBlock_eulerNextInc_reverse (W := W) (by omega) T (by omega)
  have hnextRev_len : nextRev.length = L := by
    have h1 := congrArg List.length hnext_eq
    simp only [List.length_reverse, List.length_map, List.length_finRange] at h1
    exact h1
  -- Step 5: Reverse s3 -> s1
  obtain ⟨cfg₅, hrun₅, hds₅, hpres₅⟩ :=
    emReverse_run hB (by omega : 3 ≤ M / B) (inBase := slF 3) (len := ⟨L, by omega⟩)
      (outBase := slF 1) (xs := nextRev) (by rw [hnextRev_len]; omega) hnextRev_len.symm
      (by rw [hnextRev_len, hsl_val 1 (by omega), hsl_val 3 (by omega)]; left; omega) hwf₄ hds₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  rw [show nextRev.reverse = _ from hnext_eq] at hds₅
  let nextList := (List.finRange L).map fun i =>
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val i.val (nextInc T i).val
  have hnext_len : nextList.length = L := by simp [nextList]
  -- Step 6: Sort s1 -> s2 (scratch s9) by leF1F0
  obtain ⟨ys₆, cfg₆, io₆, hrun₆, hio₆, hperm₆, hpw₆, hds₆, hpres₆⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF1F0 (W := W)) leF1F0_trans leF1F0_total
      (inBase := slF 1) (scratchBase := slF 9) (outBase := slF 2) (xs := nextList)
      (by rw [hnext_len]; omega)
      (by rw [hnext_len, hsl_val 1 (by omega), hsl_val 2 (by omega)]; right; omega)
      (by rw [hnext_len, hsl_val 1 (by omega), hsl_val 9 (by omega)]; right; omega)
      (by rw [hnext_len, hsl_val 2 (by omega), hsl_val 9 (by omega)]; left; omega)
      hwf₅ hds₅
  have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
  have hys₆_eq : ys₆ = (List.finRange L).map fun k =>
      mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
        (revEdge T k).val (eulerSucc T k).val := by
    have h := sort_leF1F0_dirEdge_eq (by omega) T (fun i => i.val)
      (fun i => (nextInc T i).val) hperm₆ hpw₆
    simpa only [← eulerSucc_apply] using h
  rw [hys₆_eq] at hds₆
  -- Step 7: Map s2 -> s3 to permArray
  obtain ⟨cfg₇, hrun₇, hds₇, hpres₇⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (eulerToPermStep (W := W))
      (inBase := slF 2) (outBase := slF 3)
      (xs := (List.finRange L).map fun k =>
        mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
          (revEdge T k).val (eulerSucc T k).val)
      (by simp; omega)
      (by simp only [List.length_map, List.length_finRange, hsl_val 2 (by omega),
          hsl_val 3 (by omega)]; right; omega)
      ⟨0, NeZero.pos W⟩ cfg₆ hwf₆ hds₆
  have hwf₇ : cfg₇.WellFormed B := hrun₇.wellFormed hwf₆
  rw [stepBlock_eulerToPerm T (by omega)] at hds₇
  -- Step 8: Run emCycleRank on (L, s3, s4, s10)
  obtain ⟨cid, rank, clen, cfg₈, io₈, hcr, hrun₈, hio₈, hds₈, hpres₈⟩ :=
    emCycleRank_run hB hF8 hW3 (L := L) (by omega) (by omega)
      (eulerSucc_fpf T) (w := fun _ => 1) (orig := fun i => i.val)
      (fun _ => le_rfl) (fun _ _ h => Fin.ext h)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega)
      (fun i => by omega)
      (inBase := slF 3) (outBase := slF 4) (scrBase := slF 10)
      (by rw [hsl_val 4 (by omega)]; omega)
      (by rw [hsl_val 10 (by omega)]; omega)
      (by rw [hsl_val 3 (by omega), hsl_val 4 (by omega)]; right; omega)
      (by rw [hsl_val 4 (by omega), hsl_val 10 (by omega)]; right; omega)
      hwf₇ hds₇
  -- Preservation of s0 (dirEdgeArray W T) from cfg₁ to cfg₈
  have hds0_final : DiskSlice cfg₈.disk B (scrBase.val + 0 * (2 * Q)) (dirEdgeArray W T) := by
    have h0eq : (slF 0).val = scrBase.val + 0 * (2 * Q) := hsl_val 0 (by omega)
    rw [← h0eq]
    intro j hj
    rw [← hds₁ j hj]
    rw [dirEdgeArray_length] at hj
    have hj_lt : j < Q := by
      have : numBlocks B (2 * T.edgeFinset.card) ≤ Q := hqL_le
      omega
    have ha_lt : (slF 0).val + j < scrBase.val + 2 * Q := by rw [h0eq]; omega
    rw [hpres₈ _ (by rw [hsl_val 4 (by omega)]; left; omega)
          (by rw [hsl_val 10 (by omega)]; left; omega),
        hpres₇ _ (by rw [stepBlock_eulerToPerm T (by omega), permArray_length,
          hsl_val 3 (by omega)]; left; omega),
        hpres₆ _ (by rw [hnext_len, hsl_val 2 (by omega)]; left; omega)
          (by rw [hnext_len, hsl_val 9 (by omega)]; left; omega),
        hpres₅ _ (by rw [hnextRev_len, hsl_val 1 (by omega)]; left; omega),
        hpres₄ _ (by rw [show (stepBlock _ _ _).2.length = L from hnextRev_len,
          hsl_val 3 (by omega)]; left; omega),
        hpres₃ _ (by rw [htag_len, hsl_val 2 (by omega)]; left; omega),
        hpres₂ _ (by rw [htag_eq, List.length_map, List.length_finRange,
          hsl_val 1 (by omega)]; left; omega)]
  have hds4_final : DiskSlice cfg₈.disk B (scrBase.val + 4 * (2 * Q))
      (cycleRankArray W L cid rank clen) := by
    rwa [hsl_val 4 (by omega)] at hds₈
  -- Assemble Run for emBuildEulerAndRank
  have hio_bound : io₁ + ((qL_nat + qL_nat) + (2 * qL_nat + ((qL_nat + qL_nat) +
      (2 * qL_nat + (io₆ + ((qL_nat + qL_nat) + io₈)))))) ≤ 1440 * sortIO M B N := by
    have hio1_le : io₁ ≤ 3 * scanIO B N := by
      have hm1 : n + 2 * T.edgeFinset.card + 1 ≤ N := by omega
      exact hio₁.trans (Nat.mul_le_mul_left 3 (scanIO_mono hm1))
    have hio6_le : io₆ ≤ 6 * sortIO M B N := by
      rw [hnext_len] at hio₆
      exact hio₆.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    have hio8_le : io₈ ≤ 1410 * sortIO M B N :=
      hio₈.trans (Nat.mul_le_mul_left 1410 (sortIO_mono (by omega)))
    omega
  have hstep_run : (emBuildEulerAndRank (W := W) (M := M) (B := B) hF8).Run inp cfg () cfg₈
      (io₁ + ((qL_nat + qL_nat) + (2 * qL_nat + ((qL_nat + qL_nat) +
        (2 * qL_nat + (io₆ + ((qL_nat + qL_nat) + io₈))))))) := by
    dsimp only [emBuildEulerAndRank]
    have hp1 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (st.2.2.2.1, finOfNat W (numBlocks B (st.1.val + 1)),
              st.2.2.2.2.1, finOfNat W (numBlocks B (2 * st.2.2.1.val)),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 0,
              (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg inp cfg₁ io₁ :=
      run_pure_first_fst hwf (by dsimp only [inp, nF, mGF, mTF]; rw [hfn_qP, hfn_qL]; exact hrun₁)
    have hp2 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 0,
              finOfNat W (numBlocks B (2 * st.2.2.1.val)),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 1,
              (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (eulerTagFirstStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₁ inp cfg₂ (qL_nat + qL_nat) := by
      have hlen_o : (stepBlock (eulerTagFirstStep (W := W))
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
          (dirEdgeArray W T)).2.length = L := by rw [htag_eq]; simp [L]
      exact run_pure_first_fst hwf₁ (by
        dsimp only [inp, mTF]; rw [hfn_qL]
        simpa only [dirEdgeArray_length, hlen_o] using hrun₂)
    have hrun₃' : (emReverse (W := W) (M := M) (B := B) (by omega : 3 ≤ M / B)).Run
        (slF 1, ⟨L, by omega⟩, slF 2) cfg₂ () cfg₃ (2 * qL_nat) := by
      simpa only [htag_len] using hrun₃
    have hp3 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 1,
              finOfNat W (2 * st.2.2.1.val),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 2)))
        |>.comp ((emReverse (by omega : 3 ≤ M / B)).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₂ inp cfg₃ (2 * qL_nat) :=
      run_pure_first_fst hwf₂ (by dsimp only [inp, mTF]; rw [hfn_L]; exact hrun₃')
    have hp4 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 2,
              finOfNat W (numBlocks B (2 * st.2.2.1.val)),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 3,
              (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (eulerNextIncStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₃ inp cfg₄ (qL_nat + qL_nat) :=
      run_pure_first_fst hwf₃ (by
        dsimp only [inp, mTF]; rw [hfn_qL]
        simpa only [List.length_reverse, htag_len,
          show (stepBlock _ _ _).2.length = L from hnextRev_len] using hrun₄)
    have hrun₅' : (emReverse (W := W) (M := M) (B := B) (by omega : 3 ≤ M / B)).Run
        (slF 3, ⟨L, by omega⟩, slF 1) cfg₄ () cfg₅ (2 * qL_nat) := by
      simpa only [hnextRev_len] using hrun₅
    have hp5 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 3,
              finOfNat W (2 * st.2.2.1.val),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 1)))
        |>.comp ((emReverse (by omega : 3 ≤ M / B)).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₄ inp cfg₅ (2 * qL_nat) :=
      run_pure_first_fst hwf₄ (by dsimp only [inp, mTF]; rw [hfn_L]; exact hrun₅')
    have hrun₆' : (emSort (W := W) (M := M) (B := B) (leF1F0 (W := W))).Run
        (slF 1, ⟨qL_nat, by have := numBlocks_le_self (B := B) (N := L) hB; omega⟩,
          slF 9, slF 2) cfg₅ () cfg₆ io₆ := by
      simpa only [hnext_len] using hrun₆
    have hp6 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 1,
              finOfNat W (numBlocks B (2 * st.2.2.1.val)),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 9,
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 2)))
        |>.comp ((emSort (leF1F0 (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₅ inp cfg₆ io₆ :=
      run_pure_first_fst hwf₅ (by dsimp only [inp, mTF]; rw [hfn_qL]; exact hrun₆')
    have hp7 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (st, (bipSlot B st.1 st.2.1 st.2.2.2.2.2 2,
              finOfNat W (numBlocks B (2 * st.2.2.1.val)),
              bipSlot B st.1 st.2.1 st.2.2.2.2.2 3,
              ⟨0, NeZero.pos W⟩)))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (eulerToPermStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₆ inp cfg₇ (qL_nat + qL_nat) := by
      have hlen_o : (stepBlock (eulerToPermStep (W := W)) ⟨0, NeZero.pos W⟩
          ((List.finRange L).map fun k =>
            mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
              (revEdge T k).val (eulerSucc T k).val)).2.length = L := by
        rw [stepBlock_eulerToPerm T (by omega), permArray_length]
      exact run_pure_first_fst hwf₆ (by
        dsimp only [inp, mTF]; rw [hfn_qL]
        simpa only [List.length_map, List.length_finRange, hlen_o] using hrun₇)
    have hp8 : (EMProg.pure (fun st : Fin W × Fin W × Fin W × Fin W × Fin W × Fin W =>
        (finOfNat W (2 * st.2.2.1.val),
         bipSlot B st.1 st.2.1 st.2.2.2.2.2 3,
         bipSlot B st.1 st.2.1 st.2.2.2.2.2 4,
         bipSlot B st.1 st.2.1 st.2.2.2.2.2 10))
        |>.comp (emCycleRank hF8)).Run inp cfg₇ () cfg₈ io₈ := by
      simpa only [Nat.zero_add] using
        EMProg.run_comp (io₁ := 0) (io₂ := io₈) hwf₇ (EMProg.run_pure _ _ cfg₇) (by
          dsimp only [inp, mTF]; rw [hfn_L]; exact hrun₈)
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4
            (EMProg.run_comp hwf₄ hp5
              (EMProg.run_comp hwf₅ hp6
                (EMProg.run_comp hwf₆ hp7 hp8))))))
  refine ⟨cid, rank, clen, cfg₈, _, hcr, hstep_run, hio_bound, hds0_final, hds4_final,
    fun a ha => ?_⟩
  have hLnb : numBlocks B L ≤ Q := hqL_le
  have h2mTnb : numBlocks B (2 * T.edgeFinset.card) ≤ Q := hqL_le
  rw [hpres₈ a (by rw [hsl_val 4 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 10 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
      hpres₇ a (by
        rw [stepBlock_eulerToPerm T (by omega), permArray_length, hsl_val 3 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₆ a (by
          rw [hnext_len, hsl_val 2 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega)
        (by
          rw [hnext_len, hsl_val 9 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega),
      hpres₅ a (by
        rw [hnextRev_len, hsl_val 1 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₄ a (by
        rw [show (stepBlock _ _ _).2.length = L from hnextRev_len, hsl_val 3 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₃ a (by
        rw [htag_len, hsl_val 2 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₂ a (by
        rw [htag_eq, List.length_map, List.length_finRange, hsl_val 1 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₁ a (by rw [hsl_val 0 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
