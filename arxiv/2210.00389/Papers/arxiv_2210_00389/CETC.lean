module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Bader, Fuhuan Li, Anya Ganeshan,
   Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du, "Triangle Counting Through
   Cover-Edges", arXiv:2210.00389, https://arxiv.org/abs/2210.00389. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2210_00389.CoverEdge

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Algorithm 1 (CETC): Cover-Edge Triangle Counting, Correctness, and Time Complexity

Formalization of Section 2.2 of *"Triangle Counting Through Cover-Edges"*
(`arXiv:2210.00389`, `main.tex:201-266`):

- **Computable BFS (`alg:seq` lines 2–3, `main.tex:234-235`)**: `bfsReachableWithin`, `bfsDistOpt`,
  `bfsAllLevelsOpt`, `bfsAllLevels`, with exact shortest-path correctness (`bfsDistOpt_eq_some_iff`,
  `bfsAllLevels_eq_bfsLevel`, `validLeveling_bfsAllLevels`).
- **Algorithm 1 (`alg:seq`, `main.tex:226-242`)**: `orientedHorizontalEdges`, `cetcAccepts`,
  `cetcWithLevels`, and the end-to-end executable `cetc`.
- **Theorem 4 (`theo:correctness`, `main.tex:244-258`)**: `cetcWithLevels_eq_card_cliqueFinset`,
  `cetc_eq_card_cliqueFinset`, `cetcWithLevels_bfsLayer`, `cetcWithLevels_bfsLevel`.
- **Sequential complexity bounds (`main.tex:138, 261-265`)**: `card_orientedHorizontalEdges_le`,
  `cetcCommonNeighborChecks_le`, `cetcIntersectionWork_le`, `cetc_total_work_le`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_00389

/-! ### Computable Multi-Component BFS (`alg:seq` lines 2–3, `main.tex:234-235`) -/

section ComputableBFS

variable {V : Type*}

/-- Vertices within BFS distance `k` of `r` in a finite simple graph `G`, computed by `k` rounds
of frontier expansion. -/
def bfsReachableWithin (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : V) : ℕ → Finset V
  | 0 => {r}
  | k + 1 =>
    let prev := bfsReachableWithin G r k
    prev ∪ prev.biUnion (fun u ↦ G.neighborFinset u)

/-- A vertex belongs to `bfsReachableWithin G r k` if and only if there is a walk of length at
most `k` from `r` to `v`. -/
theorem mem_bfsReachableWithin_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (r v : V) (k : ℕ) :
    v ∈ bfsReachableWithin G r k ↔ ∃ w : G.Walk r v, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp only [bfsReachableWithin, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨Walk.nil, rfl⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
  | succ k ih =>
    simp only [bfsReachableWithin, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset, ih]
    constructor
    · rintro (⟨w, hw⟩ | ⟨u, ⟨w, hw⟩, huv⟩)
      · exact ⟨w, Nat.le_succ_of_le hw⟩
      · exact ⟨w.concat huv, by rw [Walk.length_concat]; omega⟩
    · rintro ⟨w, hw⟩
      by_cases hle : w.length ≤ k
      · exact Or.inl ⟨w, hle⟩
      · have hnil : ¬ w.Nil := fun h ↦ by
          cases h; simp at hle
        have hadj : G.Adj w.penultimate v := w.adj_penultimate hnil
        have hcon := congrArg Walk.length (w.concat_dropLast hadj)
        rw [Walk.length_concat] at hcon
        exact Or.inr ⟨w.penultimate, ⟨w.dropLast, by omega⟩, hadj⟩

/-- In a finite graph, any reachable pair has distance strictly less than `Fintype.card V`. -/
theorem dist_lt_card_of_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : G.dist u v < Fintype.card V := by
  classical
  obtain ⟨w⟩ := h
  have hp := w.toPath
  have hle : G.dist u v ≤ hp.1.length := G.dist_le hp.1
  have hlen : hp.1.length < Fintype.card V := hp.2.length_lt
  omega

/-- Membership in `bfsReachableWithin G r k` in terms of `G.Reachable` and `G.dist`. -/
theorem mem_bfsReachableWithin_iff_dist (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (r v : V) (k : ℕ) :
    v ∈ bfsReachableWithin G r k ↔ G.Reachable r v ∧ G.dist r v ≤ k := by
  rw [mem_bfsReachableWithin_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.reachable, (G.dist_le w).trans hw⟩
  · rintro ⟨hr, hd⟩
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    exact ⟨w, hw.le.trans hd⟩

/-- Computable single-source BFS distance from `r` to `v`: returns `some (G.dist r v)` if `v` is
reachable from `r`, and `none` otherwise. -/
def bfsDistOpt (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r v : V) : Option ℕ :=
  (List.range (Fintype.card V)).find? (fun k ↦ decide (v ∈ bfsReachableWithin G r k))

/-- Exact specification of `bfsDistOpt` when reachable. -/
theorem bfsDistOpt_eq_some_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r v : V) (d : ℕ) :
    bfsDistOpt G r v = some d ↔ G.Reachable r v ∧ G.dist r v = d := by
  unfold bfsDistOpt
  constructor
  · intro h
    have hmem := List.mem_of_find?_eq_some h
    have hpred := List.find?_some h
    simp only [decide_eq_true_eq, mem_bfsReachableWithin_iff_dist] at hpred
    refine ⟨hpred.1, ?_⟩
    have hlt : G.dist r v < Fintype.card V := dist_lt_card_of_reachable hpred.1
    by_contra hne
    have hstrict : G.dist r v < d := Nat.lt_of_le_of_ne hpred.2 hne
    have hd_lt : d < Fintype.card V := List.mem_range.mp hmem
    have hidx := List.find?_eq_some_iff_append.mp h
    obtain ⟨_, xs, ys, hrng, hxs⟩ := hidx
    have hdist_mem : G.dist r v ∈ xs := by
      have h1 : G.dist r v ∈ List.range (Fintype.card V) := List.mem_range.mpr hlt
      rw [hrng] at h1
      simp only [List.mem_append, List.mem_cons] at h1
      rcases h1 with h1 | rfl | h1
      · exact h1
      · omega
      · exfalso
        have hnodup : (List.range (Fintype.card V)).Pairwise (· < ·) :=
          List.pairwise_lt_range
        rw [hrng, List.pairwise_append] at hnodup
        have hlt2 := (List.pairwise_cons.mp hnodup.2.1).1 (G.dist r v) h1
        omega
    have hfalse := hxs (G.dist r v) hdist_mem
    simp only [Bool.not_eq_true', decide_eq_false_iff_not,
      mem_bfsReachableWithin_iff_dist] at hfalse
    exact hfalse ⟨hpred.1, le_rfl⟩
  · rintro ⟨hr, rfl⟩
    have hlt : G.dist r v < Fintype.card V := dist_lt_card_of_reachable hr
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp [mem_bfsReachableWithin_iff_dist, hr],
      List.range (G.dist r v),
      (List.range (Fintype.card V - G.dist r v - 1)).map (· + G.dist r v + 1), ?_, ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_range]
        by_cases hi : i < G.dist r v
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range]
          by_cases heq : i = G.dist r v
          · subst heq; simp
          · obtain ⟨t, ht⟩ : ∃ t : ℕ, i - G.dist r v = t + 1 := ⟨i - G.dist r v - 1, by omega⟩
            simp only [ht, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    · intro k hk
      have hk_lt : k < G.dist r v := List.mem_range.mp hk
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, mem_bfsReachableWithin_iff_dist]
      rintro ⟨_, hle⟩
      omega

/-- Exact specification of `bfsDistOpt` when unreachable. -/
theorem bfsDistOpt_eq_none_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r v : V) :
    bfsDistOpt G r v = none ↔ ¬ G.Reachable r v := by
  constructor
  · intro h hr
    have hs := (bfsDistOpt_eq_some_iff G r v (G.dist r v)).mpr ⟨hr, rfl⟩
    rw [h] at hs
    simp at hs
  · intro hnr
    cases h : bfsDistOpt G r v with
    | none => rfl
    | some d => exact absurd ((bfsDistOpt_eq_some_iff G r v d).mp h).1 hnr

/-- One iteration of the outer loop in lines 2–3 of Algorithm 1 (`alg:seq`, `main.tex:234-235`):
if `v` is unvisited (`levels v = none`), run BFS from `v` and record levels for its connected
component. -/
def bfsVisitComponent (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (levels : V → Option ℕ) (v : V) : V → Option ℕ :=
  match levels v with
  | some _ => levels
  | none => fun x ↦
    match levels x with
    | some d => some d
    | none => bfsDistOpt G v x

/-- Executable multi-component BFS returning `Option ℕ` levels (`alg:seq` lines 2–3,
`main.tex:234-235`). -/
def bfsAllLevelsOpt (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    V → Option ℕ :=
  (Finset.univ.sort (· ≤ ·)).foldl (bfsVisitComponent G) (fun _ ↦ none)

/-- Executable multi-component BFS level function `L : V → ℕ` (`alg:seq` lines 2–3,
`main.tex:234-235`). -/
def bfsAllLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (bfsAllLevelsOpt G v).getD 0

private lemma bfsVisit_invariant (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (l : List V) :
    ∃ rMap : G.ConnectedComponent → Option V,
      (∀ c, (rMap c).isSome ↔ ∃ u ∈ l, G.connectedComponentMk u = c) ∧
      (∀ c r, rMap c = some r → G.connectedComponentMk r = c) ∧
      (∀ x, l.foldl (bfsVisitComponent G) (fun _ ↦ none) x =
        (rMap (G.connectedComponentMk x)).map (fun r ↦ G.dist r x)) := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ none, fun c ↦ by simp, fun _ _ h ↦ by simp at h, fun _ ↦ rfl⟩
  | append_singleton l v ih =>
    obtain ⟨rMap, hdom, hmem, hval⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set f := l.foldl (bfsVisitComponent G) (fun _ ↦ none)
    cases hv : rMap (G.connectedComponentMk v) with
    | some r0 =>
      have hfv : f v = some (G.dist r0 v) := by rw [hval v, hv]; rfl
      have hstep : bfsVisitComponent G f v = f := by
        unfold bfsVisitComponent
        rw [hfv]
      rw [hstep]
      refine ⟨rMap, ?_, hmem, hval⟩
      intro c
      rw [hdom c]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, List.mem_append_left _ hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases List.mem_append.mp hu with hu | hu
        · exact ⟨u, hu, rfl⟩
        · rw [List.mem_singleton] at hu
          exact (hdom _).mp (by rw [hu, hv]; rfl)
    | none =>
      have hfv : f v = none := by rw [hval v, hv]; rfl
      let rMap' : G.ConnectedComponent → Option V := fun c ↦
        if c = G.connectedComponentMk v then some v else rMap c
      refine ⟨rMap', ?_, ?_, ?_⟩
      · intro c
        dsimp only [rMap']
        by_cases hc : c = G.connectedComponentMk v
        · subst hc
          simp only [↓reduceIte, Option.isSome_some, true_iff]
          exact ⟨v, by simp, rfl⟩
        · simp only [hc, ↓reduceIte, hdom c]
          constructor
          · rintro ⟨u, hu, huc⟩
            exact ⟨u, List.mem_append_left _ hu, huc⟩
          · rintro ⟨u, hu, huc⟩
            rcases List.mem_append.mp hu with hu | hu
            · exact ⟨u, hu, huc⟩
            · rw [List.mem_singleton] at hu
              subst hu
              exact absurd huc.symm hc
      · intro c r hr
        dsimp only [rMap'] at hr
        by_cases hc : c = G.connectedComponentMk v
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hr
          injection hr with hr
          exact hr ▸ hc.symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hr
          exact hmem c r hr
      · intro x
        unfold bfsVisitComponent
        rw [hfv]
        dsimp only [rMap']
        by_cases hx : G.connectedComponentMk x = G.connectedComponentMk v
        · have hfx : f x = none := by rw [hval x, hx, hv]; rfl
          have hreach : G.Reachable v x := (ConnectedComponent.exact hx).symm
          rw [hfx, ite_eq_left_iff.mpr fun h ↦ absurd hx h, Option.map_some]
          exact (bfsDistOpt_eq_some_iff G v x (G.dist v x)).mpr ⟨hreach, rfl⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
          cases hfx : f x with
          | some d =>
            rw [hval x] at hfx
            exact hfx.symm
          | none =>
            have hnr : ¬ G.Reachable v x := fun hr ↦ hx (ConnectedComponent.sound hr.symm)
            rw [hval x] at hfx
            simp only [hfx]
            exact (bfsDistOpt_eq_none_iff G v x).mpr hnr

/-- The executable multi-component BFS `bfsAllLevels G` agrees with the mathematical component-wise
BFS level function `bfsLevel G roots` for an explicit `ComponentRoots G`. -/
theorem exists_componentRoots_bfsAllLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] :
    ∃ roots : ComponentRoots G, ∀ v : V, bfsAllLevels G v = bfsLevel G roots v := by
  obtain ⟨rMap, hdom, hmem, hval⟩ := bfsVisit_invariant G (Finset.univ.sort (· ≤ ·))
  have hall : ∀ c : G.ConnectedComponent, (rMap c).isSome := by
    intro c
    rw [hdom c]
    obtain ⟨u, rfl⟩ := c.exists_rep
    exact ⟨u, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ u), rfl⟩
  let roots : ComponentRoots G :=
    { root := fun c ↦ (rMap c).get (hall c)
      mem_component := fun c ↦ hmem c _ (Option.some_get (hall c)).symm }
  refine ⟨roots, fun v ↦ ?_⟩
  rw [bfsLevel_eq_dist]
  unfold bfsAllLevels bfsAllLevelsOpt
  rw [hval v]
  have hs : rMap (G.connectedComponentMk v) = some (roots.root (G.connectedComponentMk v)) :=
    (Option.some_get (hall (G.connectedComponentMk v))).symm
  rw [hs]
  rfl

/-- `bfsAllLevels G` is a valid BFS leveling of `G`. -/
theorem validLeveling_bfsAllLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] : ValidLeveling G (bfsAllLevels G) := by
  obtain ⟨roots, hroots⟩ := exists_componentRoots_bfsAllLevels G
  exact validLeveling_of_eq (validLeveling_bfsLevel G roots) hroots

end ComputableBFS

/-! ### Algorithm 1 (CETC) and Theorem 4 (Correctness, `main.tex:226-258`) -/

section CETCAlgorithm

variable {V : Type*}

/-- The oriented horizontal-edge finset selected in line 5 of Algorithm 1 (`alg:seq`,
`main.tex:236-237`): pairs `(u, v)` with `G.Adj u v`, `L u = L v`, and `u < v`. -/
def orientedHorizontalEdges (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : Finset (V × V) :=
  Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ L p.1 = L p.2 ∧ p.1 < p.2

/-- Membership characterization for `orientedHorizontalEdges`. -/
theorem mem_orientedHorizontalEdges_iff [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → ℕ} {p : V × V} :
    p ∈ orientedHorizontalEdges G L ↔ G.Adj p.1 p.2 ∧ L p.1 = L p.2 ∧ p.1 < p.2 := by
  simp [orientedHorizontalEdges]

/-- The triangle-uniqueness acceptance condition from line 7 of Algorithm 1 (`alg:seq`,
`main.tex:239`): `(L u ≠ L w) ∨ (L u = L w ∧ v < w)`. -/
def cetcAccepts [LT V] (L : V → ℕ) (u v w : V) : Prop :=
  L u ≠ L w ∨ (L u = L w ∧ v < w)

/-- Decidability of `cetcAccepts`. -/
instance instDecidableCetcAccepts [LT V] [DecidableLT V] (L : V → ℕ) (u v w : V) :
    Decidable (cetcAccepts L u v w) :=
  inferInstanceAs (Decidable (L u ≠ L w ∨ (L u = L w ∧ v < w)))

/-- Characterization of `cetcAccepts`. -/
theorem cetcAccepts_iff [LT V] {L : V → ℕ} {u v w : V} :
    cetcAccepts L u v w ↔ L u ≠ L w ∨ (L u = L w ∧ v < w) :=
  Iff.rfl

/-- Lines 4–8 of Algorithm 1 (`alg:seq`, `main.tex:236-240`) given any level assignment `L`:
iterates over oriented horizontal edges `(u, v)` (`L u = L v`, `u < v`) and common neighbors
`w ∈ N(u) ∩ N(v)`, counting triples satisfying `cetcAccepts L u v w`. -/
def cetcWithLevels (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : ℕ :=
  ∑ p ∈ orientedHorizontalEdges G L,
    ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).filter fun w ↦ cetcAccepts L p.1 p.2 w).card

/-- Expansion of `cetcWithLevels` as the sum over oriented horizontal edges. -/
theorem cetcWithLevels_eq_sum (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) :
    cetcWithLevels G L =
      ∑ p ∈ orientedHorizontalEdges G L,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).filter
          fun w ↦ cetcAccepts L p.1 p.2 w).card := by
  rfl

/-- **Algorithm 1 (`alg:seq`, `main.tex:226-242`, CETC)**: runs multi-component BFS (`bfsAllLevels`)
and counts all triangles via horizontal cover-edges. -/
def cetc (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] : ℕ :=
  cetcWithLevels G (bfsAllLevels G)

/-- The finset of triples `(u, v, w)` counted by Algorithm 1 with level assignment `L`. -/
def cetcTriples (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : Finset (V × V × V) :=
  Finset.univ.filter fun t ↦
    G.Adj t.1 t.2.1 ∧ L t.1 = L t.2.1 ∧ t.1 < t.2.1 ∧
    G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 ∧ cetcAccepts L t.1 t.2.1 t.2.2

/-- Membership characterization for `cetcTriples`. -/
theorem mem_cetcTriples_iff [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → ℕ} {u v w : V} :
    (u, v, w) ∈ cetcTriples G L ↔
      G.Adj u v ∧ L u = L v ∧ u < v ∧ G.Adj u w ∧ G.Adj v w ∧ cetcAccepts L u v w := by
  simp [cetcTriples]

/-- `cetcWithLevels G L` equals the cardinality of `cetcTriples G L`. -/
theorem cetcWithLevels_eq_card_cetcTriples (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) :
    cetcWithLevels G L = (cetcTriples G L).card := by
  unfold cetcWithLevels
  have hsigma :
      (∑ p ∈ orientedHorizontalEdges G L,
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).filter
          fun w ↦ cetcAccepts L p.1 p.2 w).card) =
      ((orientedHorizontalEdges G L).sigma fun p ↦
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).filter
          fun w ↦ cetcAccepts L p.1 p.2 w).card := by
    rw [Finset.card_sigma]
  rw [hsigma]
  refine Finset.card_bij (fun s _ ↦ (s.1.1, s.1.2, s.2)) ?_ ?_ ?_
  · rintro ⟨⟨u, v⟩, w⟩ hs
    simp only [Finset.mem_sigma, mem_orientedHorizontalEdges_iff, Finset.mem_filter,
      Finset.mem_inter, mem_neighborFinset] at hs
    exact mem_cetcTriples_iff.mpr ⟨hs.1.1, hs.1.2.1, hs.1.2.2, hs.2.1.1, hs.2.1.2, hs.2.2⟩
  · rintro ⟨⟨u₁, v₁⟩, w₁⟩ _ ⟨⟨u₂, v₂⟩, w₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    rfl
  · rintro ⟨u, v, w⟩ ht
    rw [mem_cetcTriples_iff] at ht
    refine ⟨⟨(u, v), w⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, mem_orientedHorizontalEdges_iff, Finset.mem_filter,
      Finset.mem_inter, mem_neighborFinset]
    exact ⟨⟨ht.1, ht.2.1, ht.2.2.1⟩, ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩, ht.2.2.2.2.2⟩

private lemma triple_eq_of_strict_mono [LinearOrder V] {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (h1 : a₁ < b₁) (h2 : b₁ < c₁) (h3 : a₂ < b₂) (h4 : b₂ < c₂)
    (heq : ({a₁, b₁, c₁} : Finset V) = {a₂, b₂, c₂}) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha1 : a₁ ∈ ({a₂, b₂, c₂} : Finset V) := heq ▸ by simp
  have ha2 : a₂ ∈ ({a₁, b₁, c₁} : Finset V) := heq.symm ▸ by simp
  have hc1 : c₁ ∈ ({a₂, b₂, c₂} : Finset V) := heq ▸ by simp
  have hc2 : c₂ ∈ ({a₁, b₁, c₁} : Finset V) := heq.symm ▸ by simp
  have hb1 : b₁ ∈ ({a₂, b₂, c₂} : Finset V) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hc1 hc2 hb1
  have ha : a₁ = a₂ := by
    apply le_antisymm
    · rcases ha2 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h1
      · exact le_of_lt (h1.trans h2)
    · rcases ha1 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt h3
      · exact le_of_lt (h3.trans h4)
  have hc : c₁ = c₂ := by
    apply le_antisymm
    · rcases hc1 with rfl | rfl | rfl
      · exact le_of_lt (h3.trans h4)
      · exact le_of_lt h4
      · exact le_rfl
    · rcases hc2 with rfl | rfl | rfl
      · exact le_of_lt (h1.trans h2)
      · exact le_of_lt h2
      · exact le_rfl
  subst ha hc
  refine ⟨rfl, ?_, rfl⟩
  rcases hb1 with rfl | rfl | rfl
  · exact absurd h1 (lt_irrefl _)
  · rfl
  · exact absurd h2 (lt_irrefl _)

private lemma pair_eq_of_lt [LinearOrder V] {a₁ b₁ a₂ b₂ : V}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (heq : ({a₁, b₁} : Finset V) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 : a₁ ∈ ({a₂, b₂} : Finset V) := heq ▸ by simp
  have hb1 : b₁ ∈ ({a₂, b₂} : Finset V) := heq ▸ by simp
  have ha2 : a₂ ∈ ({a₁, b₁} : Finset V) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 ha2
  rcases ha1 with rfl | rfl
  · rcases hb1 with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
  · rcases ha2 with h | h
    · subst h; exact absurd h2 (lt_irrefl _)
    · subst h; exact absurd (h1.trans h2) (lt_irrefl _)

private lemma sort_three [LinearOrder V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : V, x < y ∧ y < z ∧ ({x, y, z} : Finset V) = {a, b, c} := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl⟩
  · exact ⟨a, c, b, h2, h3, by ext t; simp; tauto⟩
  · exact absurd (h1.trans h3) (not_lt.mpr (le_of_lt h2))
  · exact ⟨c, a, b, h2, h1, by ext t; simp; tauto⟩
  · exact ⟨b, a, c, h1, h2, by ext t; simp; tauto⟩
  · exact absurd (h2.trans h3) (not_lt.mpr (le_of_lt h1))
  · exact ⟨b, c, a, h3, h2, by ext t; simp; tauto⟩
  · exact ⟨c, b, a, h3, h1, by ext t; simp; tauto⟩

/-- **Theorem 4 (Correctness of Algorithm 1, `theo:correctness`, `main.tex:244-258`, general
valid-leveling version)**: For any finite simple graph `G` and any valid BFS leveling `L`,
`cetcWithLevels G L` equals the exact number of triangles `(G.cliqueFinset 3).card`. -/
theorem cetcWithLevels_eq_card_cliqueFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] {L : V → ℕ} (hL : ValidLeveling G L) :
    cetcWithLevels G L = (G.cliqueFinset 3).card := by
  rw [cetcWithLevels_eq_card_cetcTriples]
  refine Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset V)) ?_ ?_ ?_
  · -- Well-defined: every counted triple forms a 3-clique (triangle) in `G`.
    rintro ⟨u, v, w⟩ ht
    rw [mem_cetcTriples_iff] at ht
    obtain ⟨huv, _, _, huw, hvw, _⟩ := ht
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact huv
      · exact huw
      · exact huv.symm
      · exact absurd rfl hxy
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]),
        Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]
  · -- Injective: every triangle is counted at most once.
    rintro ⟨u₁, v₁, w₁⟩ ht₁ ⟨u₂, v₂, w₂⟩ ht₂ heq
    rw [mem_cetcTriples_iff] at ht₁ ht₂
    obtain ⟨huv₁, hLuv₁, hlt₁, huw₁, hvw₁, hacc₁⟩ := ht₁
    obtain ⟨huv₂, hLuv₂, hlt₂, huw₂, hvw₂, hacc₂⟩ := ht₂
    by_cases hsame : L u₁ = L w₁
    · -- Case 2: all three vertices have the same level; both triples are strictly sorted.
      have hvw_lt₁ : v₁ < w₁ := by
        rcases cetcAccepts_iff.mp hacc₁ with hne | ⟨_, hlt⟩
        · exact absurd hsame hne
        · exact hlt
      have hall_eq : ∀ x ∈ ({u₁, v₁, w₁} : Finset V), L x = L u₁ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact hLuv₁.symm
        · exact hsame.symm
      have hLu₂ : L u₂ = L u₁ := hall_eq u₂ (heq ▸ by simp)
      have hLw₂ : L w₂ = L u₁ := hall_eq w₂ (heq ▸ by simp)
      have hvw_lt₂ : v₂ < w₂ := by
        rcases cetcAccepts_iff.mp hacc₂ with hne | ⟨_, hlt⟩
        · exact absurd (hLu₂.trans hLw₂.symm) hne
        · exact hlt
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_strict_mono hlt₁ hvw_lt₁ hlt₂ hvw_lt₂ heq
      rfl
    · -- Case 1: `w₁` is the unique vertex whose level differs from the other two.
      have hw1_mem : w₁ ∈ ({u₂, v₂, w₂} : Finset V) := heq ▸ by simp
      have hw2_mem : w₂ ∈ ({u₁, v₁, w₁} : Finset V) := heq.symm ▸ by simp
      have hu2_mem : u₂ ∈ ({u₁, v₁, w₁} : Finset V) := heq.symm ▸ by simp
      have hv2_mem : v₂ ∈ ({u₁, v₁, w₁} : Finset V) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_mem hw2_mem hu2_mem hv2_mem
      have hw_eq : w₁ = w₂ := by
        rcases hw1_mem with h1 | h1 | h1
        · exfalso
          rw [← h1] at hLuv₂
          rcases hv2_mem with h2 | h2 | h2
          · exact hsame (hLuv₂.trans (congrArg L h2)).symm
          · exact hsame (hLuv₁.trans (hLuv₂.trans (congrArg L h2)).symm)
          · exact huv₂.ne (h1.symm.trans h2.symm)
        · exfalso
          rw [← h1] at hLuv₂
          rcases hu2_mem with h2 | h2 | h2
          · exact hsame ((congrArg L h2).symm.trans hLuv₂)
          · exact hsame (hLuv₁.trans ((congrArg L h2).symm.trans hLuv₂))
          · exact huv₂.ne (h2.trans h1)
        · exact h1
      subst hw_eq
      have hpair_eq : ({u₁, v₁} : Finset V) = {u₂, v₂} := by
        have h1 : ({u₁, v₁, w₁} : Finset V).erase w₁ = {u₁, v₁} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxne, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hxne
          · rintro (rfl | rfl)
            · exact ⟨huw₁.ne, Or.inl rfl⟩
            · exact ⟨hvw₁.ne, Or.inr (Or.inl rfl)⟩
        have h2 : ({u₂, v₂, w₁} : Finset V).erase w₁ = {u₂, v₂} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxne, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hxne
          · rintro (rfl | rfl)
            · exact ⟨huw₂.ne, Or.inl rfl⟩
            · exact ⟨hvw₂.ne, Or.inr (Or.inl rfl)⟩
        rw [← h1, ← h2, heq]
      obtain ⟨rfl, rfl⟩ := pair_eq_of_lt hlt₁ hlt₂ hpair_eq
      rfl
  · -- Surjective: every triangle in `G` is produced by a counted triple.
    intro Δ hΔ
    rw [mem_cliqueFinset_iff] at hΔ
    obtain ⟨a, b, c, hab, hac, hbc, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
    have ha : a ∈ Δ := hΔeq ▸ by simp
    have hb : b ∈ Δ := hΔeq ▸ by simp
    have hc : c ∈ Δ := hΔeq ▸ by simp
    have hadj_ab : G.Adj a b := hΔ.isClique ha hb hab
    have hadj_bc : G.Adj b c := hΔ.isClique hb hc hbc
    have hadj_ca : G.Adj c a := hΔ.isClique hc ha hac.symm
    rcases validLeveling_triangle_dichotomy hL hadj_ab hadj_bc hadj_ca with
        ⟨hLab, hLbc⟩ | ⟨hLab, hLac⟩ | ⟨hLbc, hLba⟩ | ⟨hLca, hLcb⟩
    · -- All three vertices lie on the same level: sort them as `x < y < z`.
      obtain ⟨x, y, z, hxy, hyz, hxyz⟩ := sort_three hab hac hbc
      have hx : x ∈ Δ := hΔeq ▸ hxyz ▸ by simp
      have hy : y ∈ Δ := hΔeq ▸ hxyz ▸ by simp
      have hz : z ∈ Δ := hΔeq ▸ hxyz ▸ by simp
      have hallL : ∀ q ∈ ({a, b, c} : Finset V), L q = L a := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rfl
        · exact hLab.symm
        · exact (hLab.trans hLbc).symm
      have hLx : L x = L a := hallL x (hxyz ▸ by simp)
      have hLy : L y = L a := hallL y (hxyz ▸ by simp)
      have hLz : L z = L a := hallL z (hxyz ▸ by simp)
      refine ⟨(x, y, z), mem_cetcTriples_iff.mpr ?_, hxyz.trans hΔeq.symm⟩
      exact ⟨hΔ.isClique hx hy (ne_of_lt hxy), hLx.trans hLy.symm, hxy,
        hΔ.isClique hx hz (ne_of_lt (hxy.trans hyz)), hΔ.isClique hy hz (ne_of_lt hyz),
        cetcAccepts_iff.mpr (Or.inr ⟨hLx.trans hLz.symm, hyz⟩)⟩
    · -- Unique horizontal edge `{a, b}`, apex `c`.
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨(a, b, c), mem_cetcTriples_iff.mpr ?_, hΔeq.symm⟩
        exact ⟨hadj_ab, hLab, hlt, hadj_ca.symm, hadj_bc, cetcAccepts_iff.mpr (Or.inl hLac)⟩
      · refine ⟨(b, a, c), mem_cetcTriples_iff.mpr ?_, by rw [hΔeq]; ext t; simp; tauto⟩
        exact ⟨hadj_ab.symm, hLab.symm, hlt, hadj_bc, hadj_ca.symm,
          cetcAccepts_iff.mpr (Or.inl (hLab ▸ hLac))⟩
    · -- Unique horizontal edge `{b, c}`, apex `a`.
      rcases lt_or_gt_of_ne hbc with hlt | hlt
      · refine ⟨(b, c, a), mem_cetcTriples_iff.mpr ?_, by rw [hΔeq]; ext t; simp; tauto⟩
        exact ⟨hadj_bc, hLbc, hlt, hadj_ab.symm, hadj_ca, cetcAccepts_iff.mpr (Or.inl hLba)⟩
      · refine ⟨(c, b, a), mem_cetcTriples_iff.mpr ?_, by rw [hΔeq]; ext t; simp; tauto⟩
        exact ⟨hadj_bc.symm, hLbc.symm, hlt, hadj_ca, hadj_ab.symm,
          cetcAccepts_iff.mpr (Or.inl (hLbc ▸ hLba))⟩
    · -- Unique horizontal edge `{c, a}`, apex `b`.
      rcases lt_or_gt_of_ne hac.symm with hlt | hlt
      · refine ⟨(c, a, b), mem_cetcTriples_iff.mpr ?_, by rw [hΔeq]; ext t; simp; tauto⟩
        exact ⟨hadj_ca, hLca, hlt, hadj_bc.symm, hadj_ab, cetcAccepts_iff.mpr (Or.inl hLcb)⟩
      · refine ⟨(a, c, b), mem_cetcTriples_iff.mpr ?_, by rw [hΔeq]; ext t; simp; tauto⟩
        exact ⟨hadj_ca.symm, hLca.symm, hlt, hadj_ab, hadj_bc.symm,
          cetcAccepts_iff.mpr (Or.inl (hLca ▸ hLcb))⟩

/-- **Theorem 4 (Correctness of Algorithm 1, `theo:correctness`, `main.tex:244-258`)**: The
executable CETC algorithm (`alg:seq`) accurately counts all triangles in any finite simple graph
`G` (connected or disconnected). -/
theorem cetc_eq_card_cliqueFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] :
    cetc G = (G.cliqueFinset 3).card :=
  cetcWithLevels_eq_card_cliqueFinset G (validLeveling_bfsAllLevels G)

/-- Correctness of CETC with single-root BFS layering `G.bfsLayer r`. -/
theorem cetcWithLevels_bfsLayer (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (r : V) :
    cetcWithLevels G (G.bfsLayer r) = (G.cliqueFinset 3).card :=
  cetcWithLevels_eq_card_cliqueFinset G (validLeveling_bfsLayer G r)

/-- Correctness of CETC with any component-wise BFS level assignment `bfsLevel G roots`. -/
theorem cetcWithLevels_bfsLevel (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (roots : ComponentRoots G) :
    cetcWithLevels G (bfsLevel G roots) = (G.cliqueFinset 3).card :=
  cetcWithLevels_eq_card_cliqueFinset G (validLeveling_bfsLevel G roots)

end CETCAlgorithm

/-! ### Sequential Time Complexity Bounds (`main.tex:138, 261-265`) -/

section SequentialComplexity

variable {V : Type*}

/-- The undirected horizontal-edge finset corresponding to a level assignment `L`. -/
def horizontalEdgeFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : Finset (Sym2 V) :=
  (orientedHorizontalEdges G L).image fun p ↦ s(p.1, p.2)

/-- Every edge in `horizontalEdgeFinset G L` belongs to `G.edgeFinset`. -/
theorem horizontalEdgeFinset_subset_edgeFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) :
    horizontalEdgeFinset G L ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, hp, rfl⟩
  rw [mem_orientedHorizontalEdges_iff] at hp
  exact mem_edgeFinset.mpr hp.1

/-- The orientation map `(u, v) ↦ s(u, v)` gives a bijection between `orientedHorizontalEdges G L`
and `horizontalEdgeFinset G L`. -/
theorem card_orientedHorizontalEdges_eq_card_horizontalEdgeFinset (G : SimpleGraph V) [Fintype V]
    [LinearOrder V] [DecidableRel G.Adj] (L : V → ℕ) :
    (orientedHorizontalEdges G L).card = (horizontalEdgeFinset G L).card := by
  unfold horizontalEdgeFinset
  symm
  apply Finset.card_image_of_injOn
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  have h₁' := mem_orientedHorizontalEdges_iff.mp (Finset.mem_coe.mp h₁)
  have h₂' := mem_orientedHorizontalEdges_iff.mp (Finset.mem_coe.mp h₂)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (h₁'.2.2.trans h₂'.2.2) (lt_irrefl _)

/-- The number of horizontal-edges is at most `m = #G.edgeFinset` (`main.tex:263`). -/
theorem card_orientedHorizontalEdges_le_card_edgeFinset (G : SimpleGraph V) [Fintype V]
    [LinearOrder V] [DecidableRel G.Adj] (L : V → ℕ) :
    (orientedHorizontalEdges G L).card ≤ G.edgeFinset.card := by
  rw [card_orientedHorizontalEdges_eq_card_horizontalEdgeFinset]
  exact Finset.card_le_card (horizontalEdgeFinset_subset_edgeFinset G L)

/-- Total number of inner-loop checks in line 6 of Algorithm 1 (`main.tex:238`). -/
def cetcCommonNeighborChecks (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : ℕ :=
  ∑ p ∈ orientedHorizontalEdges G L, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card

/-- Merge-path list-intersection work across all horizontal-edges (`d(u) + d(v)` per edge,
`main.tex:263, 459`). -/
def cetcIntersectionWork (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (L : V → ℕ) : ℕ :=
  ∑ p ∈ orientedHorizontalEdges G L, (G.degree p.1 + G.degree p.2)

/-- The inner-loop triangle checks in Algorithm 1 are bounded by `|S| · d_max ≤ m · d_max`
(`main.tex:263-265`). -/
theorem cetcCommonNeighborChecks_le (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) :
    cetcCommonNeighborChecks G L ≤ (orientedHorizontalEdges G L).card * G.maxDegree ∧
    cetcCommonNeighborChecks G L ≤ G.edgeFinset.card * G.maxDegree := by
  have h1 : cetcCommonNeighborChecks G L ≤ (orientedHorizontalEdges G L).card * G.maxDegree := by
    unfold cetcCommonNeighborChecks
    calc
      ∑ p ∈ orientedHorizontalEdges G L, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
          ≤ ∑ _p ∈ orientedHorizontalEdges G L, G.maxDegree := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            exact (Finset.card_le_card Finset.inter_subset_left).trans
              (by rw [card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree p.1)
      _ = (orientedHorizontalEdges G L).card * G.maxDegree := by
            rw [Finset.sum_const, smul_eq_mul]
  exact ⟨h1, h1.trans (Nat.mul_le_mul_right _
    (card_orientedHorizontalEdges_le_card_edgeFinset G L))⟩

/-- The list-intersection work across all horizontal-edges is at most `2 |S| d_max ≤ 2 m d_max`
(`main.tex:263-265`). -/
theorem cetcIntersectionWork_le (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (L : V → ℕ) :
    cetcIntersectionWork G L ≤ 2 * (orientedHorizontalEdges G L).card * G.maxDegree ∧
    cetcIntersectionWork G L ≤ 2 * G.edgeFinset.card * G.maxDegree := by
  have h1 : cetcIntersectionWork G L ≤ 2 * (orientedHorizontalEdges G L).card * G.maxDegree := by
    unfold cetcIntersectionWork
    calc
      ∑ p ∈ orientedHorizontalEdges G L, (G.degree p.1 + G.degree p.2)
          ≤ ∑ _p ∈ orientedHorizontalEdges G L, (2 * G.maxDegree) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have d1 := G.degree_le_maxDegree p.1
            have d2 := G.degree_le_maxDegree p.2
            omega
      _ = (orientedHorizontalEdges G L).card * (2 * G.maxDegree) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (orientedHorizontalEdges G L).card * G.maxDegree := by
            rw [Nat.mul_left_comm, Nat.mul_assoc]
  have h2 : 2 * (orientedHorizontalEdges G L).card * G.maxDegree ≤
      2 * G.edgeFinset.card * G.maxDegree :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (card_orientedHorizontalEdges_le_card_edgeFinset G L))
  exact ⟨h1, h1.trans h2⟩

/-- Overall `O(m · d_max)` time bound for Algorithm 1 combining BFS work `n + m` and intersection
work on any graph without isolated vertices (`main.tex:138, 261-265`). -/
theorem cetc_total_work_le (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    [Nonempty V] (hnoiso : ∀ v : V, 0 < G.degree v) (L : V → ℕ) :
    (Fintype.card V + G.edgeFinset.card) + cetcIntersectionWork G L ≤
      5 * G.edgeFinset.card * G.maxDegree := by
  have hcard_le : Fintype.card V ≤ 2 * G.edgeFinset.card := by
    calc
      Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hnoiso v
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdmax : 1 ≤ G.maxDegree := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Nat.le_trans (hnoiso v₀) (G.degree_le_maxDegree v₀)
  have hinter := (cetcIntersectionWork_le G L).2
  have h3 : 3 * G.edgeFinset.card ≤ 3 * G.edgeFinset.card * G.maxDegree :=
    Nat.le_mul_of_pos_right _ hdmax
  have hsum : 3 * G.edgeFinset.card * G.maxDegree + 2 * G.edgeFinset.card * G.maxDegree =
      5 * G.edgeFinset.card * G.maxDegree := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

end SequentialComplexity

end Papers.arxiv_2210_00389
