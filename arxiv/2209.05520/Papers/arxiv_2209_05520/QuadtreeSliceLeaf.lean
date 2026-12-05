module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeSliceBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaf-Cell Cost Bounds and Base Dissection Tree Witnesses (`QuadtreeSliceLeaf`)

Base cases for top-down Eulerian walk slicing (`QuadtreeSlice`):

- `leaf_pairsRealCost_le`: bounds `leafPairsRealCost m0 b (boxPairs m0 b runs) visFlag` by
  `2 * m0` times the sum of unit-grid edge costs inside leaf cell `b`.
- `colorTreeWitness_zero`: constructs the zero-visit `ColorTreeWitness` on any valid box.
- `colorTreeWitness_singleCell`: constructs a single-cell closed-tour `ColorTreeWitness` on any
  valid box containing the cell `c₀`.
-/

public section

namespace Papers.arxiv_2209_05520

private theorem dist_scale_2m0 (m0 : ℕ) (p q : Plane) :
    dist ((2 * (m0 : ℝ)) • p) ((2 * (m0 : ℝ)) • q) = (2 * (m0 : ℝ)) * dist p q := by
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]

private theorem leaf_center_scaled_eq (m0 cx cy : ℕ) :
    natPtToPlane (gridCenterScaled m0 (cx, cy)) = (2 * (m0 : ℝ)) • (GVert.leaf cx cy).pos := by
  ext i; fin_cases i
  · change (natPtToPlane (gridCenterScaled m0 (cx, cy))) 0 =
      ((2 * (m0 : ℝ)) • (GVert.leaf cx cy).pos) 0
    simp only [natPtToPlane_eq, gridCenterScaled_eq, GVert.pos_leaf, PiLp.smul_apply, smul_eq_mul,
      mkPlane_zero]
    push_cast; ring
  · change (natPtToPlane (gridCenterScaled m0 (cx, cy))) 1 =
      ((2 * (m0 : ℝ)) • (GVert.leaf cx cy).pos) 1
    simp only [natPtToPlane_eq, gridCenterScaled_eq, GVert.pos_leaf, PiLp.smul_apply, smul_eq_mul,
      mkPlane_one]
    push_cast; ring

private theorem edgeChain_dist_le_sum :
    ∀ {tIn tOut : ℕ × (GVert × GVert)} {inn : List (ℕ × (GVert × GVert))},
      IsEdgeChain (tIn :: (inn ++ [tOut])) →
      dist tIn.2.2.pos tOut.2.1.pos ≤ (inn.map fun t => gEdgeCost t.2).sum
  | tIn, tOut, [], hch => by
    have heq : tIn.2.2 = tOut.2.1 := hch.1
    rw [heq, dist_self]; simp
  | tIn, tOut, t :: ts, hch => by
    have h1 : tIn.2.2 = t.2.1 := hch.1
    have ih := edgeChain_dist_le_sum (tIn := t) (tOut := tOut) (inn := ts) hch.2
    rw [List.map_cons, List.sum_cons, h1]
    have htri := dist_triangle t.2.1.pos t.2.2.pos tOut.2.1.pos
    have hg : gEdgeCost t.2 = dist t.2.1.pos t.2.2.pos := rfl
    linarith

private theorem edgeChain_detour_le_sum {v : GVert}
    {tIn tOut : ℕ × (GVert × GVert)} {inn : List (ℕ × (GVert × GVert))}
    (hch : IsEdgeChain (tIn :: (inn ++ [tOut])))
    (hhit : v = tIn.2.2 ∨ ∃ t ∈ inn, v = t.2.2) :
    dist tIn.2.2.pos v.pos + dist v.pos tOut.2.1.pos ≤ (inn.map fun t => gEdgeCost t.2).sum := by
  rcases hhit with rfl | ⟨t, ht, rfl⟩
  · rw [dist_self, zero_add]; exact edgeChain_dist_le_sum hch
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    have hch1 : IsEdgeChain (tIn :: (l₁ ++ [t])) := by
      have h := isEdgeChain_of_append_left (l₁ := tIn :: l₁ ++ [t]) (l₂ := l₂ ++ [tOut])
        (by simpa [List.append_assoc] using hch)
      simpa [List.append_assoc] using h
    have hch2 : IsEdgeChain (t :: (l₂ ++ [tOut])) :=
      isEdgeChain_of_append_right (l₁ := tIn :: l₁) (by simpa [List.append_assoc] using hch)
    have h1 := edgeChain_dist_le_sum hch1
    have h2 := edgeChain_dist_le_sum hch2
    have htri : dist tIn.2.2.pos t.2.2.pos ≤ dist tIn.2.2.pos t.2.1.pos + gEdgeCost t.2 :=
      dist_triangle tIn.2.2.pos t.2.1.pos t.2.2.pos
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linarith

private theorem foldl_min_le_of_mem {l : List ℝ} {init x : ℝ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hle : ∀ (m : List ℝ) (z : ℝ), m.foldl min z ≤ z := by
        intro m; induction m with
        | nil => intro z; exact le_refl z
        | cons b bs ihb =>
          intro z; simp only [List.foldl_cons]; exact (ihb _).trans (min_le_left _ _)
      exact (hle as _).trans (min_le_right _ _)
    · exact ih hx'

/-- Bounds `leafPairsRealCost` on a leaf box `b` by `2 * m0` times the total unit-grid length of
all edges inside `b`, using triangle inequality on each crossing run and detouring through the
leaf center when `visFlag = true`. -/
theorem leaf_pairsRealCost_le {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h)
    {es : List (ℕ × (GVert × GVert))}
    (hval_e : ∀ t ∈ es, IsValidGridEdge (2 ^ h) t.2)
    (hport_e : ∀ t ∈ es,
      (∀ u cy y, IsVBridgeAt u cy y t.2 →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ)) ∧
      (∀ cx v x, IsHBridgeAt cx v x t.2 →
        ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ))))
    {runs : List (BoxRun GVert)}
    (hruns_valid : ∀ R ∈ runs, IsEdgeChain R.allEdges ∧
      R.inEdge ∈ es ∧ boxCrosses b R.inEdge.2 = true ∧
      R.outEdge ∈ es ∧ boxCrosses b R.outEdge.2 = true)
    (hinn_perm : (runs.flatMap BoxRun.innerEdges).Perm
      (es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell))
    {visFlag : Bool}
    (hvis_hit : visFlag = true → ∃ R ∈ runs,
      GVert.leaf b.1.1 b.1.2 = R.inEdge.2.2 ∨
        ∃ t ∈ R.innerEdges, GVert.leaf b.1.1 b.1.2 = t.2.2) :
    leafPairsRealCost m0 b (boxPairs m0 b runs) visFlag ≤
      2 * (m0 : ℝ) *
        ((es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell).map
          fun t => gEdgeCost t.2).sum := by
  have hpt_run : ∀ R ∈ runs,
      natPtToPlane (portalPt m0 b (runPair m0 b R).1) = (2 * (m0 : ℝ)) • R.inEdge.2.2.pos ∧
      natPtToPlane (portalPt m0 b (runPair m0 b R).2) = (2 * (m0 : ℝ)) • R.outEdge.2.1.pos := by
    intro R hR
    obtain ⟨_, hInEs, hInC, hOutEs, hOutC⟩ := hruns_valid R hR
    have h1 := (boxPortalIdx_spec hm0 ha (hval_e _ hInEs)
      (hport_e _ hInEs).1 (hport_e _ hInEs).2 hInC).2.2.2
    have h2 := (boxPortalIdx_spec hm0 ha (hval_e _ hOutEs)
      (hport_e _ hOutEs).1 (hport_e _ hOutEs).2 hOutC).2.2.1
    exact ⟨h1, h2⟩
  have hdirect_eq :
      ((boxPairs m0 b runs).map fun p =>
        dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))).sum =
      (runs.map fun R => (2 * (m0 : ℝ)) * dist R.inEdge.2.2.pos R.outEdge.2.1.pos).sum := by
    rw [boxPairs_eq]
    have hperm := sortPairs_perm (runs.map (runPair m0 b))
    rw [((hperm.map _).sum_eq), List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun R hR => ?_
    simp only [Function.comp_apply]
    obtain ⟨h1, h2⟩ := hpt_run R hR
    rw [canonPair_eq]
    split_ifs
    · rw [h1, h2, dist_scale_2m0]
    · dsimp only; rw [dist_comm, h1, h2, dist_scale_2m0]
  have hcost_runs :
      2 * (m0 : ℝ) *
        ((es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell).map
          fun t => gEdgeCost t.2).sum =
      (runs.map fun R => 2 * (m0 : ℝ) * (R.innerEdges.map fun t => gEdgeCost t.2).sum).sum := by
    rw [← (hinn_perm.map fun t => gEdgeCost t.2).sum_eq]
    have hgen : ∀ (L : List (BoxRun GVert)),
        2 * (m0 : ℝ) * ((L.flatMap BoxRun.innerEdges).map fun t => gEdgeCost t.2).sum =
        (L.map fun R => 2 * (m0 : ℝ) * (R.innerEdges.map fun t => gEdgeCost t.2).sum).sum := by
      intro L; induction L with
      | nil => simp
      | cons R rs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, mul_add, ih]
    exact hgen runs
  have hle_each : ∀ R ∈ runs,
      (2 * (m0 : ℝ)) * dist R.inEdge.2.2.pos R.outEdge.2.1.pos ≤
        2 * (m0 : ℝ) * (R.innerEdges.map fun t => gEdgeCost t.2).sum := by
    intro R hR
    exact mul_le_mul_of_nonneg_left (edgeChain_dist_le_sum (hruns_valid R hR).1) (by positivity)
  rw [hcost_runs]
  rw [leafPairsRealCost_eq]
  dsimp only
  cases hvis : visFlag with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, hdirect_eq]
    exact List.sum_le_sum hle_each
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdirect_eq]
    obtain ⟨R₀, hR₀, hhit⟩ := hvis_hit hvis
    have hdet_mem :
        (2 * (m0 : ℝ)) * (dist R₀.inEdge.2.2.pos (GVert.leaf b.1.1 b.1.2).pos +
          dist (GVert.leaf b.1.1 b.1.2).pos R₀.outEdge.2.1.pos -
          dist R₀.inEdge.2.2.pos R₀.outEdge.2.1.pos) ∈
        (boxPairs m0 b runs).map fun p =>
          dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (gridCenterScaled m0 b.1)) +
          dist (natPtToPlane (gridCenterScaled m0 b.1)) (natPtToPlane (portalPt m0 b p.2)) -
          dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2)) := by
      have hp_mem : canonPair (runPair m0 b R₀) ∈ boxPairs m0 b runs :=
        (sortPairs_perm _).symm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem hR₀))
      refine List.mem_map.mpr ⟨canonPair (runPair m0 b R₀), hp_mem, ?_⟩
      obtain ⟨h1, h2⟩ := hpt_run R₀ hR₀
      have hc := leaf_center_scaled_eq m0 b.1.1 b.1.2
      rw [canonPair_eq]; split_ifs
      · rw [h1, h2, hc, dist_scale_2m0, dist_scale_2m0, dist_scale_2m0]; ring
      · dsimp only
        rw [h1, h2, hc, dist_scale_2m0, dist_scale_2m0, dist_scale_2m0,
          dist_comm R₀.outEdge.2.1.pos (GVert.leaf b.1.1 b.1.2).pos,
          dist_comm (GVert.leaf b.1.1 b.1.2).pos R₀.inEdge.2.2.pos,
          dist_comm R₀.outEdge.2.1.pos R₀.inEdge.2.2.pos]
        ring
    have hfold_le := foldl_min_le_of_mem (init := ((boxPairs m0 b runs).map fun p =>
      dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (gridCenterScaled m0 b.1)) +
      dist (natPtToPlane (gridCenterScaled m0 b.1)) (natPtToPlane (portalPt m0 b p.2)) -
      dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))).headD 0) hdet_mem
    have hdet_R0 :
        2 * (m0 : ℝ) * (dist R₀.inEdge.2.2.pos (GVert.leaf b.1.1 b.1.2).pos +
          dist (GVert.leaf b.1.1 b.1.2).pos R₀.outEdge.2.1.pos) ≤
        2 * (m0 : ℝ) * (R₀.innerEdges.map fun t => gEdgeCost t.2).sum :=
      mul_le_mul_of_nonneg_left (edgeChain_detour_le_sum (hruns_valid R₀ hR₀).1 hhit)
        (by positivity)
    obtain ⟨rL, rR, rfl⟩ := List.append_of_mem hR₀
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *
    have hL : (rL.map fun R => 2 * (m0 : ℝ) * dist R.inEdge.2.2.pos R.outEdge.2.1.pos).sum ≤
        (rL.map fun R => 2 * (m0 : ℝ) * (R.innerEdges.map fun t => gEdgeCost t.2).sum).sum :=
      List.sum_le_sum fun R hR => hle_each R (by simp [hR])
    have hR' : (rR.map fun R => 2 * (m0 : ℝ) * dist R.inEdge.2.2.pos R.outEdge.2.1.pos).sum ≤
        (rR.map fun R => 2 * (m0 : ℝ) * (R.innerEdges.map fun t => gEdgeCost t.2).sum).sum :=
      List.sum_le_sum fun R hR => hle_each R (by simp [hR])
    linarith

/-- Builds the empty (`0`-visit, `0`-cost) `ColorTreeWitness` on any valid dissection box `b`. -/
theorem colorTreeWitness_zero (m0 rSide maxDem : ℕ) (ptMap : Option ℕ → ℕ × ℕ)
    (demMap : ℕ → ℕ) :
    ∀ (fuel : ℕ) (b : DBox), b.Valid → b.2.1 + b.2.2 ≤ fuel →
      ColorTreeWitness m0 rSide maxDem ptMap demMap b (((0, false), []), 0) [] 0 0
  | 0, b, hv, hle => by
    have : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    omega
  | fuel + 1, b, hv, hle => by
    cases hlf : b.isLeaf with
    | true => exact ColorTreeWitness.leafZero hlf
    | false =>
      obtain ⟨hv1, hv2, hV, hH⟩ := DBox.valid_children hv hlf
      have hdrop : b.child1.2.1 + b.child1.2.2 ≤ fuel ∧ b.child2.2.1 + b.child2.2.2 ≤ fuel := by
        rw [DBox.child1_eq, DBox.child2_eq]
        cases hvf : b.isVert
        · obtain ⟨h2, hpos⟩ := hH hvf; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · obtain ⟨h2, hpos⟩ := hV hvf; simp only [↓reduceIte]; omega
      have w1 := colorTreeWitness_zero m0 rSide maxDem ptMap demMap fuel b.child1 hv1 hdrop.1
      have w2 := colorTreeWitness_zero m0 rSide maxDem ptMap demMap fuel b.child2 hv2 hdrop.2
      simpa using ColorTreeWitness.node hlf w1 w2
        (glueColorStep_complete_zero m0 rSide maxDem b.isVert)

/-- Builds a closed single-cell `ColorTreeWitness` on any valid box `b` containing cell `c₀`
when all visits in `vis` lie at `c₀` and include the depot. -/
theorem colorTreeWitness_singleCell {m0 rSide maxDem : ℕ} {ptMap : Option ℕ → ℕ × ℕ}
    {demMap : ℕ → ℕ} {c₀ : ℕ × ℕ} {vis : List (Option ℕ)} {d : ℕ}
    (hloc : ∀ o ∈ vis, ptMap o = c₀) (hdep : vis.any Option.isNone = true)
    (hdem : d = ((vis.filterMap id).map demMap).sum) (hdle : d ≤ maxDem) :
    ∀ (fuel : ℕ) (b : DBox), b.Valid → b.2.1 + b.2.2 ≤ fuel → b.contains c₀ = true →
      ColorTreeWitness m0 rSide maxDem ptMap demMap b (((1, true), []), d) vis 0 0
  | 0, b, hv, hle, _ => by
    have : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    omega
  | fuel + 1, b, hv, hle, hcon => by
    cases hlf : b.isLeaf with
    | true =>
      have hc0_eq : c₀ = b.1 := by
        rw [DBox.isLeaf_eq] at hlf; simp only [decide_eq_true_eq] at hlf
        rw [DBox.contains_eq] at hcon; simp only [decide_eq_true_eq] at hcon
        exact Prod.ext (by omega) (by omega)
      exact ColorTreeWitness.leafClosed hlf (fun o ho => (hloc o ho).trans hc0_eq) hdep hdem hdle
    | false =>
      obtain ⟨hv1, hv2, hV, hH⟩ := DBox.valid_children hv hlf
      have hdrop : b.child1.2.1 + b.child1.2.2 ≤ fuel ∧ b.child2.2.1 + b.child2.2.2 ≤ fuel := by
        rw [DBox.child1_eq, DBox.child2_eq]
        cases hvf : b.isVert
        · obtain ⟨h2, hpos⟩ := hH hvf; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · obtain ⟨h2, hpos⟩ := hV hvf; simp only [↓reduceIte]; omega
      have hiff := (DBox.contains_children_iff hv hlf c₀).1
      rw [hcon] at hiff
      cases hc1 : b.child1.contains c₀ with
      | true =>
        have w1 := colorTreeWitness_singleCell (m0 := m0) (rSide := rSide)
          hloc hdep hdem hdle fuel b.child1 hv1 hdrop.1 hc1
        have w2 := colorTreeWitness_zero m0 rSide maxDem ptMap demMap fuel b.child2 hv2 hdrop.2
        simpa [dummyWalks_eq] using ColorTreeWitness.node hlf w1 w2
          (glueColorStep_complete_closed_left m0 rSide maxDem b.isVert hdle)
      | false =>
        have hc2 : b.child2.contains c₀ = true := by simpa [hc1] using hiff.symm
        have w1 := colorTreeWitness_zero m0 rSide maxDem ptMap demMap fuel b.child1 hv1 hdrop.1
        have w2 := colorTreeWitness_singleCell (m0 := m0) (rSide := rSide)
          hloc hdep hdem hdle fuel b.child2 hv2 hdrop.2 hc2
        simpa [dummyWalks_eq] using ColorTreeWitness.node hlf w1 w2
          (glueColorStep_complete_closed_right m0 rSide maxDem b.isVert hdle)

/-- Boolean partition of cell membership across the two children of a valid non-leaf box. -/
theorem box_children_bool {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false) (p : ℕ × ℕ) :
    (b.contains p = true → b.child1.contains p = !(b.child2.contains p)) ∧
    (b.contains p = false → b.child1.contains p = false ∧ b.child2.contains p = false) := by
  obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hv hnot p
  constructor
  · intro hb
    rcases hiff.mp hb with h1 | h2
    · have h2f : b.child2.contains p = false :=
        Bool.eq_false_iff.mpr fun h2 => hdisj ⟨h1, h2⟩
      rw [h1, h2f]; rfl
    · have h1f : b.child1.contains p = false :=
        Bool.eq_false_iff.mpr fun h1 => hdisj ⟨h1, h2⟩
      rw [h1f, h2]; rfl
  · intro hb
    refine ⟨Bool.eq_false_iff.mpr fun h1 => ?_, Bool.eq_false_iff.mpr fun h2 => ?_⟩
    · have := hiff.mpr (Or.inl h1); rw [hb] at this; exact Bool.noConfusion this
    · have := hiff.mpr (Or.inr h2); rw [hb] at this; exact Bool.noConfusion this

/-- The total edge cost inside a non-leaf aligned box equals the sum of its two children's inner
edge costs (bridge edges crossing between the two children have zero Euclidean length). -/
theorem costIn_split_children {h : ℕ} {b : DBox} (ha : b.Aligned h)
    (hnot : b.isLeaf = false) {es : List (ℕ × (GVert × GVert))}
    (hval_e : ∀ t ∈ es, IsValidGridEdge (2 ^ h) t.2) :
    ((es.filter fun t => b.child1.contains t.2.1.cell && b.child1.contains t.2.2.cell).map
        fun t => gEdgeCost t.2).sum +
      ((es.filter fun t => b.child2.contains t.2.1.cell && b.child2.contains t.2.2.cell).map
        fun t => gEdgeCost t.2).sum =
    ((es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell).map
        fun t => gEdgeCost t.2).sum := by
  induction es with
  | nil => simp
  | cons t ts ih =>
    have ih' := ih fun e he => hval_e e (List.mem_cons_of_mem t he)
    have hvt := hval_e t List.mem_cons_self
    have h1 := box_children_bool ha.1 hnot t.2.1.cell
    have h2 := box_children_bool ha.1 hnot t.2.2.cell
    simp only [List.filter_cons]
    cases hb1 : b.contains t.2.1.cell with
    | false =>
      obtain ⟨h1a, h1b⟩ := h1.2 hb1
      simp only [h1a, h1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih'
    | true =>
      cases hb2 : b.contains t.2.2.cell with
      | false =>
        obtain ⟨h2a, h2b⟩ := h2.2 hb2
        simp only [h2a, h2b, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih'
      | true =>
        have hc1 := h1.1 hb1
        have hc2 := h2.1 hb2
        cases h2a : b.child2.contains t.2.1.cell <;> cases h2b : b.child2.contains t.2.2.cell
        · simp only [hc1, hc2, h2a, h2b, Bool.not_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith
        · simp only [hc1, hc2, h2a, h2b, Bool.not_false, Bool.not_true, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hne : t.2.1.cell ≠ t.2.2.cell := by
            intro hcell; rw [hcell] at h2a; rw [h2a] at h2b; exact Bool.noConfusion h2b
          have h0 : gEdgeCost t.2 = 0 := by
            rw [gEdgeCost_eq]; rw [bridge_endpoints_pos_eq hvt hne, dist_self]
          linarith
        · simp only [hc1, hc2, h2a, h2b, Bool.not_false, Bool.not_true, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hne : t.2.1.cell ≠ t.2.2.cell := by
            intro hcell; rw [hcell] at h2a; rw [h2a] at h2b; exact Bool.noConfusion h2b
          have h0 : gEdgeCost t.2 = 0 := by
            rw [gEdgeCost_eq]; rw [bridge_endpoints_pos_eq hvt hne, dist_self]
          linarith
        · simp only [hc1, hc2, h2a, h2b, Bool.not_true, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith

/-- Filtering a visit list does not increase its total terminal demand. -/
theorem sum_dem_filter_le {vis : List (Option ℕ)} {p : Option ℕ → Bool} {demMap : ℕ → ℕ} :
    (((vis.filter p).filterMap id).map demMap).sum ≤ ((vis.filterMap id).map demMap).sum := by
  induction vis with
  | nil => simp
  | cons o os ih =>
    simp only [List.filter_cons]
    cases p o <;> cases o
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.filterMap_cons_none (f := id) rfl]; exact ih
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.filterMap_cons_some (f := id) rfl, List.map_cons, List.sum_cons]; omega
    · simp only [↓reduceIte]
      rw [List.filterMap_cons_none (f := id) rfl, List.filterMap_cons_none (f := id) rfl]
      exact ih
    · simp only [↓reduceIte]
      rw [List.filterMap_cons_some (f := id) rfl, List.filterMap_cons_some (f := id) rfl,
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      omega

/-- Splitting visited items across the two children of a non-leaf box is a permutation of the
items inside the parent box. -/
theorem filter_children_perm {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    (ptMap : Option ℕ → ℕ × ℕ) (visAll : List (Option ℕ)) :
    (visAll.filter (fun o => b.child1.contains (ptMap o)) ++
      visAll.filter (fun o => b.child2.contains (ptMap o))).Perm
      (visAll.filter (fun o => b.contains (ptMap o))) := by
  induction visAll with
  | nil => simp
  | cons o os ih =>
    have hch := box_children_bool hv hnot (ptMap o)
    simp only [List.filter_cons]
    cases hb : b.contains (ptMap o) with
    | false =>
      obtain ⟨h1, h2⟩ := hch.2 hb
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      have hc1 := hch.1 hb
      cases h2 : b.child2.contains (ptMap o)
      · simp only [hc1, h2, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact ih.cons o
      · simp only [hc1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (ih.cons o)

end Papers.arxiv_2209_05520
