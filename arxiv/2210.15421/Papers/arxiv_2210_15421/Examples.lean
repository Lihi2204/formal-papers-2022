module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Ulisse Pizzagalli, Rolf Krause,
   "AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties",
   arXiv:2210.15421, https://arxiv.org/abs/2210.15421. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15421.Correctness
public import Papers.arxiv_2210_15421.Hyperlattice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses, Worked 4-Node Lattice Example, and Sharpness

Non-degenerate intended-domain witnesses and worked examples for
*AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
(`arXiv:2210.15421`):

1. **Worked 4-node simplified lattice example (`paper.md:123`)**: a `2 × 2` image-weighted
   lattice with `A = (0, 0)`, `B = (1, 0)`, `C = (0, 1)`, `D = (1, 1)` where `A → B → D`
   (cost `1 + 2 = 3`) is the unique shortest path beating `A → C → D` (cost `4 + 1 = 5`).
2. **Sharpness of `K = 1` on horizontal-first (`HV`) L-shaped paths**: the transposed `2 × 2`
   image-weighted lattice where `A → C → D` (cost `3`, 1 horizontal-first turn) is NOT yet
   optimal at `K = 1` (`BED = 5`), illustrating strict anytime improvement (`3 < 5`) at `K = 2`.
3. **Non-degenerate `3 × 3` 3-turn corridor witness**: a `3 × 3` two-matrix-weighted lattice
   whose unique shortest path from `(0, 0)` to `(2, 0)` makes 3 orthogonal turns (`HVHV`,
   cost `6`), proving sharpness of the `2 * K - 2` bound at `K = 2` (`BED = 21 > 6`), exact
   convergence at `K = 3`, and simultaneous non-vacuity of all main theorems.
4. **Non-degenerate 3D hyperlattice witness**: concrete `2 × 2 × 2` hyperlattice instance
   exercising `hyperAnyDijkstra_converges`.

## Main definitions

- `Papers.arxiv_2210_15421.fourNodeImage`, `Papers.arxiv_2210_15421.fourNodePathABD`,
  `Papers.arxiv_2210_15421.fourNodePathACD`: the worked 4-node lattice example (`paper.md:123`).
- `Papers.arxiv_2210_15421.hvImage`: transposed `2 × 2` image-weighted lattice with unique
  horizontal-first shortest path `A → C → D`.
- `Papers.arxiv_2210_15421.snakeVertWeights`, `Papers.arxiv_2210_15421.snakeHorizWeights`,
  `Papers.arxiv_2210_15421.snakeWeight`, `Papers.arxiv_2210_15421.snakePath`: `3 × 3`
  3-turn corridor lattice witness.

## Main results

- `Papers.arxiv_2210_15421.fourNode_example_correctness`: full verification of the worked
  4-node example (`paper.md:123`), including exact distance `3`, uniqueness, `K = 1` convergence,
  and predecessor-tree path reconstruction returning `fourNodePathABD`.
- `Papers.arxiv_2210_15421.hv_anytime_strict_improvement`: strict anytime improvement from
  `K = 1` (`BED = 5`) to `K = 2` (`BED = 3 = vertexDist`) on `hvImage`.
- `Papers.arxiv_2210_15421.snake_three_turn_sharpness_and_nonvacuity`: `K = 2` sharpness
  (`BED = 21 > 6`), `K = 3` exact convergence (`BED = 6`), and joint non-vacuity on `3 × 3`.
- `Papers.arxiv_2210_15421.hyper3d_nonvacuity_witness`: concrete `2 × 2 × 2` hyperlattice
  convergence witness.
-/

public section

namespace Papers.arxiv_2210_15421

open SimpleGraph

/-! ### 1. Worked 4-node simplified lattice example (`paper.md:123`) -/

/-- Image intensities on `Fin 2 × Fin 2` realizing edge weights `w(A, B) = 1`, `w(B, D) = 2`,
`w(A, C) = 4`, `w(C, D) = 1` for `A = (0, 0)`, `B = (1, 0)`, `C = (0, 1)`, `D = (1, 1)`. -/
@[expose] def fourNodeImage : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0
  | (1, 0) => 1
  | (1, 1) => 3
  | (0, 1) => 4

/-- The vertical-then-horizontal path `A → B → D` on `L₄(2, 2)`. -/
def fourNodePathABD : (latticeGraph 2 2).Walk (0, 0) (1, 1) :=
  Walk.cons (v := (1, 0)) (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)
    (Walk.cons (v := (1, 1)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inl rfl, rfl⟩)
      Walk.nil)

/-- The horizontal-then-vertical path `A → C → D` on `L₄(2, 2)`. -/
def fourNodePathACD : (latticeGraph 2 2).Walk (0, 0) (1, 1) :=
  Walk.cons (v := (0, 1)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inl rfl, rfl⟩)
    (Walk.cons (v := (1, 1)) (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)
      Walk.nil)

private theorem fourNodePathABD_weight :
    SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) fourNodePathABD = 3 := by
  unfold fourNodePathABD
  rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil]
  simp only [imageEdgeWeight_apply, fourNodeImage]
  norm_num

private theorem fourNodePathACD_weight :
    SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) fourNodePathACD = 5 := by
  unfold fourNodePathACD
  rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil]
  simp only [imageEdgeWeight_apply, fourNodeImage]
  norm_num

private theorem fourNode_lower_bound {u v : Fin 2 × Fin 2}
    (p : (latticeGraph 2 2).Walk u v) (hv : v = (1, 1)) :
    (match u with
      | (0, 0) => (3 : ℝ)
      | (1, 0) => 2
      | (0, 1) => 1
      | (1, 1) => 0) ≤ SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) p := by
  induction p with
  | nil =>
    subst hv
    simp
  | @cons a b _ hadj q ih =>
    have ih' := ih hv
    rw [SimpleGraph.walkLength_cons, imageEdgeWeight_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [latticeGraph_adj_iff, Fin.val_zero, Fin.val_one,
        Fin.zero_eta, Fin.mk_one] at hadj <;>
      try (rcases hadj with ⟨h1 | h2, h3⟩ | ⟨h1 | h2, h3⟩ <;> omega)
    all_goals
      simp only [fourNodeImage] at ih' ⊢
      norm_num at ih' ⊢
      linarith

private theorem fourNode_dist_AD :
    SimpleGraph.vertexDist (latticeGraph 2 2) (imageEdgeWeight fourNodeImage)
      (0, 0) (1, 1) = 3 := by
  have hw := isNonnegWeight_imageEdgeWeight fourNodeImage
  refine le_antisymm ?_ ?_
  · exact (SimpleGraph.vertexDist_le hw fourNodePathABD).trans_eq fourNodePathABD_weight
  · obtain ⟨p, -, hplen⟩ :=
      SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw
        (latticeGraph_reachable (H := 2) (W := 2) (0, 0) (1, 1))
    rw [← hplen]
    exact fourNode_lower_bound p rfl

private theorem fourNode_unique_shortest (q : (latticeGraph 2 2).Walk (0, 0) (1, 1))
    (hq_path : q.IsPath)
    (hq_opt : IsShortestWalk (latticeGraph 2 2) (imageEdgeWeight fourNodeImage) q) :
    q = fourNodePathABD := by
  have hq_len : SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) q = 3 := by
    rw [hq_opt.walkLength_eq, fourNode_dist_AD]
  cases q with
  | @cons _ b _ h1 q1 =>
    have hb_ne : b ≠ (0, 0) := h1.ne.symm
    have h1_cases : b = (1, 0) ∨ b = (0, 1) := by
      fin_cases b
      · exact absurd rfl hb_ne
      · exact Or.inr rfl
      · exact Or.inl rfl
      · simp [latticeGraph_adj_iff] at h1
    rcases h1_cases with rfl | rfl
    · cases q1 with
      | @cons _ c _ h2 q2 =>
        have hc_cases : c = (0, 0) ∨ c = (1, 1) := by
          fin_cases c
          · exact Or.inl rfl
          · simp [latticeGraph_adj_iff] at h2
          · exact absurd rfl h2.ne
          · exact Or.inr rfl
        rcases hc_cases with rfl | rfl
        · have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact absurd (Or.inr (Walk.start_mem_support _)) hnd.1
        · cases q2 with
          | nil =>
            unfold fourNodePathABD
            rfl
          | @cons _ d _ h3 q3 =>
            have hnd := hq_path.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
            exact absurd (Walk.end_mem_support q3) hnd.2.2.1
    · rw [SimpleGraph.walkLength_cons, imageEdgeWeight_apply] at hq_len
      have hrem := fourNode_lower_bound q1 rfl
      simp only [fourNodeImage] at hq_len
      norm_num at hq_len
      linarith

/-- **Worked 4-node lattice verification (`paper.md:123`)**: on `fourNodeImage`, `A → B → D`
(cost `3`) strictly beats `A → C → D` (cost `5`), is found at `K = 1`, converges by `K = 2`,
and is uniquely reconstructed by `reconstructWalk`. -/
theorem fourNode_example_correctness :
    SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) fourNodePathABD = 3 ∧
    SimpleGraph.walkLength (imageEdgeWeight fourNodeImage) fourNodePathACD = 5 ∧
    SimpleGraph.vertexDist (latticeGraph 2 2) (imageEdgeWeight fourNodeImage) (0, 0) (1, 1) = 3 ∧
    anyDijkstraDist (imageEdgeWeight fourNodeImage) (0, 0) 1 (1, 1) = (3 : ℝ) ∧
    reconstructWalk (anyDijkstraState (imageEdgeWeight fourNodeImage) (0, 0) 2) (0, 0) (1, 1) =
      some fourNodePathABD := by
  have hw := isNonnegWeight_imageEdgeWeight fourNodeImage
  have h1 : anyDijkstraDist (imageEdgeWeight fourNodeImage) (0, 0) 1 (1, 1) = (3 : ℝ) := by
    rw [← fourNode_dist_AD]
    apply vh_L_shape_found_at_one hw (0, 0) (1, 1)
    refine ⟨fourNodePathABD, ?_, rfl, by decide⟩
    exact isShortestWalk_of_walkLength_eq (fourNodePathABD_weight.trans fourNode_dist_AD.symm)
  have hrec :
      reconstructWalk (anyDijkstraState (imageEdgeWeight fourNodeImage) (0, 0) 2) (0, 0) (1, 1) =
        some fourNodePathABD :=
    anyDijkstra_reconstructWalk_eq_unique_shortest hw fourNodePathABD fourNode_unique_shortest
      (by decide)
  exact ⟨fourNodePathABD_weight, fourNodePathACD_weight, fourNode_dist_AD, h1, hrec⟩

/-! ### 2. Strict anytime improvement & `K = 1` sharpness on `HV` L-shaped paths -/

/-- Transposed `2 × 2` image intensities: `A → C → D` (`HV`) has cost `1 + 2 = 3`, while
`A → B → D` (`VH`) has cost `4 + 1 = 5`. -/
@[expose] def hvImage : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0
  | (0, 1) => 1
  | (1, 1) => 3
  | (1, 0) => 4

private theorem hv_colDist_00_10 :
    colDist (imageEdgeWeight hvImage) 0 0 1 = 4 := by
  rw [colDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)]
  simp only [imageEdgeWeight_apply, hvImage]
  norm_num

private theorem hv_rowDist_10_11 :
    rowDist (imageEdgeWeight hvImage) 1 0 1 = 1 := by
  rw [rowDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inl rfl, rfl⟩)]
  simp only [imageEdgeWeight_apply, hvImage]
  norm_num

private theorem hv_dist_1_eq_five :
    anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 1 (1, 1) = (5 : ℝ) := by
  refine le_antisymm ?_ ?_
  · have h := anyDijkstraDist_one_le_vh (imageEdgeWeight hvImage) (0, 0) (1, 1)
    rw [hv_colDist_00_10, hv_rowDist_10_11] at h
    norm_num at h
    exact h
  · rw [anyDijkstraDist_succ, anyDijkstraDist_zero, le_horizontalRelax_iff]
    intro j'
    fin_cases j'
    · dsimp only
      have h1 : ((4 : ℝ) : WithTop ℝ) ≤
          verticalRelax (imageEdgeWeight hvImage) (initDist (0, 0)) (1, 0) := by
        rw [le_verticalRelax_iff]
        intro i'
        fin_cases i'
        · dsimp only
          change ((4 : ℝ) : WithTop ℝ) ≤
            initDist (0, 0) (0, 0) + (colDist (imageEdgeWeight hvImage) 0 0 1 : WithTop ℝ)
          rw [initDist_self, zero_add, hv_colDist_00_10]
        · dsimp only
          change ((4 : ℝ) : WithTop ℝ) ≤
            initDist (0, 0) (1, 0) + (colDist (imageEdgeWeight hvImage) 0 1 1 : WithTop ℝ)
          rw [initDist_of_ne (by decide), WithTop.top_add]
          exact le_top
      change ((5 : ℝ) : WithTop ℝ) ≤
        verticalRelax (imageEdgeWeight hvImage) (initDist (0, 0)) (1, 0) +
          (rowDist (imageEdgeWeight hvImage) 1 0 1 : WithTop ℝ)
      rw [hv_rowDist_10_11]
      calc
        ((5 : ℝ) : WithTop ℝ) = ((4 : ℝ) : WithTop ℝ) + ((1 : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add]; norm_num
        _ ≤ verticalRelax (imageEdgeWeight hvImage) (initDist (0, 0)) (1, 0) +
              ((1 : ℝ) : WithTop ℝ) := add_le_add h1 le_rfl
    · dsimp only
      have htop : verticalRelax (imageEdgeWeight hvImage) (initDist (0, 0)) (1, 1) = ⊤ := by
        refine top_unique ?_
        rw [le_verticalRelax_iff]
        intro i'
        have hne : (i', (1 : Fin 2)) ≠ (0, 0) := fun h ↦ by
          have hs : (1 : Fin 2) = 0 := congrArg Prod.snd h
          exact absurd hs (by decide)
        rw [initDist_of_ne hne, WithTop.top_add]
      change ((5 : ℝ) : WithTop ℝ) ≤
        verticalRelax (imageEdgeWeight hvImage) (initDist (0, 0)) (1, 1) +
          (rowDist (imageEdgeWeight hvImage) 1 1 1 : WithTop ℝ)
      rw [htop, WithTop.top_add]
      exact le_top

private theorem hv_dist_AD :
    SimpleGraph.vertexDist (latticeGraph 2 2) (imageEdgeWeight hvImage) (0, 0) (1, 1) = 3 := by
  have hw := isNonnegWeight_imageEdgeWeight hvImage
  have hACD : SimpleGraph.walkLength (imageEdgeWeight hvImage) fourNodePathACD = 3 := by
    unfold fourNodePathACD
    rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil]
    simp only [imageEdgeWeight_apply, hvImage]
    norm_num
  have hlb : ∀ {u v : Fin 2 × Fin 2} (p : (latticeGraph 2 2).Walk u v), v = (1, 1) →
      (match u with
        | (0, 0) => (3 : ℝ)
        | (0, 1) => 2
        | (1, 0) => 1
        | (1, 1) => 0) ≤ SimpleGraph.walkLength (imageEdgeWeight hvImage) p := by
    intro u v p hv
    induction p with
    | nil => subst hv; simp
    | @cons a b _ hadj q ih =>
      have ih' := ih hv
      rw [SimpleGraph.walkLength_cons, imageEdgeWeight_apply]
      fin_cases a <;> fin_cases b <;>
        simp only [latticeGraph_adj_iff, Fin.val_zero, Fin.val_one,
          Fin.zero_eta, Fin.mk_one] at hadj <;>
        try (rcases hadj with ⟨h1 | h2, h3⟩ | ⟨h1 | h2, h3⟩ <;> omega)
      all_goals
        simp only [hvImage] at ih' ⊢
        norm_num at ih' ⊢
        linarith
  refine le_antisymm ((SimpleGraph.vertexDist_le hw fourNodePathACD).trans_eq hACD) ?_
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw
      (latticeGraph_reachable (H := 2) (W := 2) (0, 0) (1, 1))
  rw [← hplen]
  exact hlb p rfl

/-- **Sharpness of `K = 1` and strict anytime improvement** (`paper.md:72, 118`): on `hvImage`,
the unique shortest path `A → C → D` has `1` turn starting horizontally (`HV`), so `K = 1` yields
a strictly suboptimal anytime estimate `5 > 3`, while `K = 2` converges strictly to `3`. -/
theorem hv_anytime_strict_improvement :
    anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 1 (1, 1) = (5 : ℝ) ∧
    anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 2 (1, 1) = (3 : ℝ) ∧
    anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 2 (1, 1) <
      anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 1 (1, 1) := by
  have hw := isNonnegWeight_imageEdgeWeight hvImage
  have h2 : anyDijkstraDist (imageEdgeWeight hvImage) (0, 0) 2 (1, 1) = (3 : ℝ) := by
    rw [(anyDijkstraDist_eq_vertexDist_of_ge hw (0, 0) (by decide)).1 (1, 1), hv_dist_AD]
  refine ⟨hv_dist_1_eq_five, h2, ?_⟩
  rw [hv_dist_1_eq_five, h2]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

/-! ### 3. Non-degenerate `3 × 3` 3-turn corridor witness (sharpness at `K = 2` & non-vacuity) -/

/-- Vertical edge-weight matrix (`2 × 3`) for the `3 × 3` 3-turn snake corridor
`(0,0) → (0,1) → (0,2) → (1,2) → (1,1) → (1,0) → (2,0)`: weight `1` on corridor vertical edges
`(0,2)-(1,2)` and `(1,0)-(2,0)`, weight `20` on wall edges. -/
@[expose] def snakeVertWeights : Fin 2 → Fin 3 → ℝ
  | 0, 2 => 1
  | 1, 0 => 1
  | _, _ => 20

/-- Horizontal edge-weight matrix (`3 × 2`) for the `3 × 3` 3-turn snake corridor: weight `1` on
corridor horizontal edges in rows `0` and `1`, weight `20` on row `2`. -/
@[expose] def snakeHorizWeights : Fin 3 → Fin 2 → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 20

/-- Edge weight function on `L₄(3, 3)` built from `twoMatrixWeight` (`paper.md:33`). -/
def snakeWeight : Sym2 (Fin 3 × Fin 3) → ℝ :=
  twoMatrixWeight snakeVertWeights snakeHorizWeights

theorem snakeWeight_nonneg : IsNonnegWeight (latticeGraph 3 3) snakeWeight := by
  apply isNonnegWeight_twoMatrixWeight
  · intro i j; fin_cases i <;> fin_cases j <;> simp [snakeVertWeights]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [snakeHorizWeights]

/-- The 3-turn corridor path `(0,0) → (0,1) → (0,2) → (1,2) → (1,1) → (1,0) → (2,0)` on
`L₄(3, 3)` (`H, H, V, H, H, V` = 3 turns starting horizontally). -/
def snakePath : (latticeGraph 3 3).Walk (0, 0) (2, 0) :=
  Walk.cons (v := (0, 1)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inl rfl, rfl⟩) <|
  Walk.cons (v := (0, 2)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inl rfl, rfl⟩) <|
  Walk.cons (v := (1, 2)) (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩) <|
  Walk.cons (v := (1, 1)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inr rfl, rfl⟩) <|
  Walk.cons (v := (1, 0)) (by rw [latticeGraph_adj_iff]; exact Or.inr ⟨Or.inr rfl, rfl⟩) <|
  Walk.cons (v := (2, 0)) (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩) Walk.nil

private theorem snake_vert_edge (i : Fin 2) (j : Fin 3) :
    snakeWeight s((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j)) =
      snakeVertWeights i j :=
  twoMatrixWeight_vertical (H := 3) (W := 3) snakeVertWeights snakeHorizWeights i j

private theorem snake_horiz_edge (i : Fin 3) (j : Fin 2) :
    snakeWeight s((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)) =
      snakeHorizWeights i j :=
  twoMatrixWeight_horizontal (H := 3) (W := 3) snakeVertWeights snakeHorizWeights i j

private theorem snakePath_weight : SimpleGraph.walkLength snakeWeight snakePath = 6 := by
  unfold snakePath
  simp only [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero]
  have h01 : snakeWeight s((0, 0), (0, 1)) = 1 := snake_horiz_edge 0 0
  have h12 : snakeWeight s((0, 1), (0, 2)) = 1 := snake_horiz_edge 0 1
  have hv02 : snakeWeight s((0, 2), (1, 2)) = 1 := snake_vert_edge 0 2
  have hr12 : snakeWeight s((1, 2), (1, 1)) = 1 := by
    rw [Sym2.eq_swap]; exact snake_horiz_edge 1 1
  have hr10 : snakeWeight s((1, 1), (1, 0)) = 1 := by
    rw [Sym2.eq_swap]; exact snake_horiz_edge 1 0
  have hv10 : snakeWeight s((1, 0), (2, 0)) = 1 := snake_vert_edge 1 0
  rw [h01, h12, hv02, hr12, hr10, hv10]
  norm_num

private theorem snakeWeight_of_adj {x y : Fin 3 × Fin 3} (hxy : (latticeGraph 3 3).Adj x y) :
    snakeWeight s(x, y) =
      if x.2 = y.2 then
        if min x.1.val y.1.val = 0 ∧ x.2.val = 2 then 1
        else if min x.1.val y.1.val = 1 ∧ x.2.val = 0 then 1
        else 20
      else
        if x.1.val = 2 then 20 else 1 := by
  have hv_eval : ∀ (i : Fin 2) (j : Fin 3),
      snakeVertWeights i j =
        if i.val = 0 ∧ j.val = 2 then 1 else if i.val = 1 ∧ j.val = 0 then 1 else 20 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [snakeVertWeights]
  have hh_eval : ∀ (i : Fin 3) (j : Fin 2),
      snakeHorizWeights i j = if i.val = 2 then 20 else 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [snakeHorizWeights]
  rcases latticeGraph_adj_iff.mp hxy with ⟨h | h, hc⟩ | ⟨h | h, hr⟩
  · have hi : x.1.val < 2 := by omega
    have hEq : s(x, y) = s((⟨x.1.val, by omega⟩, x.2), (⟨x.1.val + 1, by omega⟩, x.2)) := by
      refine congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) rfl)
        (Prod.ext (Fin.ext h.symm) hc.symm)
    rw [hEq, snake_vert_edge ⟨x.1.val, hi⟩ x.2, hv_eval]
    have hmin : min x.1.val y.1.val = x.1.val := Nat.min_eq_left (by omega)
    simp only [hc, ↓reduceIte, hmin]
  · have hi : y.1.val < 2 := by omega
    have hEq : s(x, y) = s((⟨y.1.val + 1, by omega⟩, y.2), (⟨y.1.val, by omega⟩, y.2)) := by
      refine congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext h.symm) hc)
        (Prod.ext (Fin.ext rfl) rfl)
    rw [hEq, Sym2.eq_swap, snake_vert_edge ⟨y.1.val, hi⟩ y.2, hv_eval]
    have hmin : min x.1.val y.1.val = y.1.val := Nat.min_eq_right (by omega)
    simp only [hc, ↓reduceIte, hmin]
  · have hj : x.2.val < 2 := by omega
    have hne : x.2 ≠ y.2 := fun heq ↦ by omega
    have hEq : s(x, y) = s((x.1, ⟨x.2.val, by omega⟩), (x.1, ⟨x.2.val + 1, by omega⟩)) := by
      refine congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext rfl (Fin.ext rfl))
        (Prod.ext hr.symm (Fin.ext h.symm))
    rw [hEq, snake_horiz_edge x.1 ⟨x.2.val, hj⟩, hh_eval]
    simp only [hne, ↓reduceIte]
  · have hj : y.2.val < 2 := by omega
    have hne : x.2 ≠ y.2 := fun heq ↦ by omega
    have hEq : s(x, y) = s((x.1, ⟨y.2.val + 1, by omega⟩), (x.1, ⟨y.2.val, by omega⟩)) := by
      refine congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext rfl (Fin.ext h.symm))
        (Prod.ext hr.symm (Fin.ext rfl))
    rw [hEq, Sym2.eq_swap, snake_horiz_edge x.1 ⟨y.2.val, hj⟩, hh_eval]
    simp only [hne, ↓reduceIte]

private theorem snake_lower_bound {u v : Fin 3 × Fin 3}
    (p : (latticeGraph 3 3).Walk u v) (hv : v = (2, 0)) :
    (match u with
      | (0, 0) => (6 : ℝ)
      | (0, 1) => 5
      | (0, 2) => 4
      | (1, 2) => 3
      | (1, 1) => 2
      | (1, 0) => 1
      | (2, 0) => 0
      | (2, 1) => 20
      | (2, 2) => 23) ≤ SimpleGraph.walkLength snakeWeight p := by
  induction p with
  | nil => subst hv; simp
  | @cons a b _ hadj q ih =>
    have ih' := ih hv
    rw [SimpleGraph.walkLength_cons, snakeWeight_of_adj hadj]
    fin_cases a <;> fin_cases b <;>
      simp only [latticeGraph_adj_iff, Fin.ext_iff] at hadj <;>
      try (rcases hadj with ⟨h1 | h2, h3⟩ | ⟨h1 | h2, h3⟩ <;> omega)
    all_goals
      norm_num at ih' ⊢
      linarith

private theorem snake_dist_00_20 :
    SimpleGraph.vertexDist (latticeGraph 3 3) snakeWeight (0, 0) (2, 0) = 6 := by
  refine le_antisymm ((SimpleGraph.vertexDist_le snakeWeight_nonneg snakePath).trans_eq
    snakePath_weight) ?_
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist snakeWeight_nonneg
      (latticeGraph_reachable (H := 3) (W := 3) (0, 0) (2, 0))
  rw [← hplen]
  exact snake_lower_bound p rfl

private theorem snake_colDist_ge_twenty (j : Fin 3) (i₁ i₂ : Fin 3)
    (h : (j = 0 ∧ i₁ = 0 ∧ i₂ ≠ 0) ∨ (j = 1 ∧ i₁ ≠ i₂) ∨ (j = 2 ∧ i₂ = 2 ∧ i₁ ≠ 2)) :
    20 ≤ colDist snakeWeight j i₁ i₂ := by
  have h00_10 : colDist snakeWeight 0 0 1 = 20 := by
    rw [colDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)]
    exact snake_vert_edge 0 0
  have h01_11 : colDist snakeWeight 1 0 1 = 20 := by
    rw [colDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)]
    exact snake_vert_edge 0 1
  have h11_21 : colDist snakeWeight 1 1 2 = 20 := by
    rw [colDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)]
    exact snake_vert_edge 1 1
  have h12_22 : colDist snakeWeight 2 1 2 = 20 := by
    rw [colDist_of_adj _ (by rw [latticeGraph_adj_iff]; exact Or.inl ⟨Or.inl rfl, rfl⟩)]
    exact snake_vert_edge 1 2
  rcases h with ⟨rfl, rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, rfl, hne⟩
  · fin_cases i₂
    · exact absurd rfl hne
    · change 20 ≤ colDist snakeWeight 0 0 1; linarith
    · change 20 ≤ colDist snakeWeight 0 0 2
      rw [← colDist_add_of_le_of_le snakeWeight 0 (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide)]
      have h12 := colDist_nonneg snakeWeight_nonneg 0 1 2
      linarith
  · fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · change 20 ≤ colDist snakeWeight 1 0 1; linarith
    · change 20 ≤ colDist snakeWeight 1 0 2
      rw [← colDist_add_of_le_of_le snakeWeight 1 (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide)]
      linarith
    · change 20 ≤ colDist snakeWeight 1 1 0
      rw [colDist_comm]; linarith
    · exact absurd rfl hne
    · change 20 ≤ colDist snakeWeight 1 1 2; linarith
    · change 20 ≤ colDist snakeWeight 1 2 0
      rw [colDist_comm, ← colDist_add_of_le_of_le snakeWeight 1 (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide)]
      linarith
    · change 20 ≤ colDist snakeWeight 1 2 1
      rw [colDist_comm]; linarith
    · exact absurd rfl hne
  · fin_cases i₁
    · change 20 ≤ colDist snakeWeight 2 0 2
      rw [← colDist_add_of_le_of_le snakeWeight 2 (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide)]
      have h01 := colDist_nonneg snakeWeight_nonneg 2 0 1
      linarith
    · change 20 ≤ colDist snakeWeight 2 1 2; linarith
    · exact absurd rfl hne

private theorem snake_iter2_row2_ge_twenty :
    ∀ j : Fin 3, ((20 : ℝ) : WithTop ℝ) ≤ anyDijkstraDist snakeWeight (0, 0) 2 (2, j) := by
  have h1v_col0 : ∀ i : Fin 3, i ≠ 0 →
      ((20 : ℝ) : WithTop ℝ) ≤ anyDijkstraHalfStep snakeWeight (0, 0) 1 (i, 0) := by
    intro i hi
    rw [anyDijkstraHalfStep_succ_even _ _ Even.zero, anyDijkstraHalfStep_zero,
      le_verticalRelax_iff]
    intro i'
    fin_cases i'
    · dsimp only
      change ((20 : ℝ) : WithTop ℝ) ≤
        initDist (0, 0) (0, 0) + (colDist snakeWeight 0 0 i : WithTop ℝ)
      rw [initDist_self, zero_add]
      exact WithTop.coe_le_coe.mpr (snake_colDist_ge_twenty 0 0 i (Or.inl ⟨rfl, rfl, hi⟩))
    · dsimp only
      rw [initDist_of_ne (by decide), WithTop.top_add]
      exact le_top
    · dsimp only
      rw [initDist_of_ne (by decide), WithTop.top_add]
      exact le_top
  have h1v_other : ∀ (i : Fin 3) (j : Fin 3), j ≠ 0 →
      anyDijkstraHalfStep snakeWeight (0, 0) 1 (i, j) = ⊤ := by
    intro i j hj
    refine top_unique ?_
    rw [anyDijkstraHalfStep_succ_even _ _ Even.zero, anyDijkstraHalfStep_zero,
      le_verticalRelax_iff]
    intro i'
    have hne : (i', j) ≠ (0, 0) := fun h ↦ hj (congrArg Prod.snd h)
    rw [initDist_of_ne hne, WithTop.top_add]
  have h1h_row12 : ∀ (i : Fin 3) (j : Fin 3), i ≠ 0 →
      ((20 : ℝ) : WithTop ℝ) ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (i, j) := by
    intro i j hi
    rw [anyDijkstraHalfStep_succ_odd _ _ (by decide), le_horizontalRelax_iff]
    intro j'
    by_cases hj0 : j' = 0
    · subst hj0
      have hnn : (0 : WithTop ℝ) ≤ (rowDist snakeWeight i 0 j : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (rowDist_nonneg snakeWeight_nonneg i 0 j)
      calc
        ((20 : ℝ) : WithTop ℝ) = (20 : WithTop ℝ) + 0 := (add_zero _).symm
        _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 1 (i, 0) +
              (rowDist snakeWeight i 0 j : WithTop ℝ) := add_le_add (h1v_col0 i hi) hnn
    · rw [h1v_other i j' hj0, WithTop.top_add]
      exact le_top
  have h2v_row2 : ∀ j : Fin 3,
      ((20 : ℝ) : WithTop ℝ) ≤ anyDijkstraHalfStep snakeWeight (0, 0) 3 (2, j) := by
    intro j
    rw [anyDijkstraHalfStep_succ_even _ _ (by decide), le_verticalRelax_iff]
    intro i'
    by_cases hi0 : i' = 0
    · subst hi0
      have h0 : (0 : WithTop ℝ) ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (0, j) := by
        have hvd := vertexDist_le_anyDijkstraHalfStep snakeWeight_nonneg (0, 0) 2 (0, j)
        exact (WithTop.coe_le_coe.mpr
          (SimpleGraph.vertexDist_nonneg snakeWeight_nonneg (0, 0) (0, j))).trans hvd
      have hcd : (20 : ℝ) ≤ colDist snakeWeight j 0 2 := by
        fin_cases j
        · exact snake_colDist_ge_twenty 0 0 2 (Or.inl ⟨rfl, rfl, by decide⟩)
        · exact snake_colDist_ge_twenty 1 0 2 (Or.inr (Or.inl ⟨rfl, by decide⟩))
        · exact snake_colDist_ge_twenty 2 0 2 (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩))
      calc
        ((20 : ℝ) : WithTop ℝ) = 0 + (20 : WithTop ℝ) := (zero_add _).symm
        _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (0, j) +
              (colDist snakeWeight j 0 2 : WithTop ℝ) :=
              add_le_add h0 (WithTop.coe_le_coe.mpr hcd)
    · by_cases hi1 : i' = 1
      · subst hi1
        by_cases hj2 : j = 2
        · subst hj2
          have h0 : (0 : WithTop ℝ) ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (1, 2) := by
            have hvd := vertexDist_le_anyDijkstraHalfStep snakeWeight_nonneg (0, 0) 2 (1, 2)
            exact (WithTop.coe_le_coe.mpr
              (SimpleGraph.vertexDist_nonneg snakeWeight_nonneg (0, 0) (1, 2))).trans hvd
          have hcd := snake_colDist_ge_twenty 2 1 2 (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩))
          calc
            ((20 : ℝ) : WithTop ℝ) = 0 + (20 : WithTop ℝ) := (zero_add _).symm
            _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (1, 2) +
                  (colDist snakeWeight 2 1 2 : WithTop ℝ) :=
                  add_le_add h0 (WithTop.coe_le_coe.mpr hcd)
        · have hnn : (0 : WithTop ℝ) ≤ (colDist snakeWeight j 1 2 : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (colDist_nonneg snakeWeight_nonneg j 1 2)
          calc
            ((20 : ℝ) : WithTop ℝ) = (20 : WithTop ℝ) + 0 := (add_zero _).symm
            _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (1, j) +
                  (colDist snakeWeight j 1 2 : WithTop ℝ) :=
                  add_le_add (h1h_row12 1 j (by decide)) hnn
      · have hnn : (0 : WithTop ℝ) ≤ (colDist snakeWeight j i' 2 : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (colDist_nonneg snakeWeight_nonneg j i' 2)
        calc
          ((20 : ℝ) : WithTop ℝ) = (20 : WithTop ℝ) + 0 := (add_zero _).symm
          _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 2 (i', j) +
                (colDist snakeWeight j i' 2 : WithTop ℝ) :=
                add_le_add (h1h_row12 i' j hi0) hnn
  intro j
  rw [anyDijkstraDist_eq_halfStep_two_mul, show 2 * 2 = 3 + 1 from rfl,
    anyDijkstraHalfStep_succ_odd _ _ (by decide), le_horizontalRelax_iff]
  intro j'
  have hnn : (0 : WithTop ℝ) ≤ (rowDist snakeWeight 2 j' j : WithTop ℝ) :=
    WithTop.coe_le_coe.mpr (rowDist_nonneg snakeWeight_nonneg 2 j' j)
  calc
    ((20 : ℝ) : WithTop ℝ) = (20 : WithTop ℝ) + 0 := (add_zero _).symm
    _ ≤ anyDijkstraHalfStep snakeWeight (0, 0) 3 (2, j') +
          (rowDist snakeWeight 2 j' j : WithTop ℝ) := add_le_add (h2v_row2 j') hnn

/-- **Sharpness at `K = 2` and joint non-vacuity on `L₄(3, 3)`**: on the 3-turn corridor lattice
`snakeWeight`, the shortest path from `(0, 0)` to `(2, 0)` has `walkTurns = 3` and cost `6`;
iteration `K = 2` still has `BED ≥ 20 > 6` (proving the `2 * K - 2` bound is sharp at `K = 2`),
while `K = 3` reaches the exact distance `6`, and `K = 5` converges globally with valid
shortest-path reconstruction. -/
theorem snake_three_turn_sharpness_and_nonvacuity :
    walkTurns snakePath = 3 ∧
    SimpleGraph.vertexDist (latticeGraph 3 3) snakeWeight (0, 0) (2, 0) = 6 ∧
    ((20 : ℝ) : WithTop ℝ) ≤ anyDijkstraDist snakeWeight (0, 0) 2 (2, 0) ∧
    anyDijkstraDist snakeWeight (0, 0) 3 (2, 0) = (6 : ℝ) ∧
    (∃ q : (latticeGraph 3 3).Walk (0, 0) (2, 0),
      reconstructWalk (anyDijkstraState snakeWeight (0, 0) 5) (0, 0) (2, 0) = some q ∧
      q.IsPath ∧ IsShortestWalk (latticeGraph 3 3) snakeWeight q) := by
  have hturns : walkTurns snakePath = 3 := by decide
  have h3 : anyDijkstraDist snakeWeight (0, 0) 3 (2, 0) = (6 : ℝ) := by
    rw [← snake_dist_00_20]
    refine le_antisymm ?_ (vertexDist_le_anyDijkstraDist snakeWeight_nonneg (0, 0) 3 (2, 0))
    rw [snake_dist_00_20, ← snakePath_weight]
    exact anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two snakeWeight_nonneg
      snakePath (by decide) (by omega)
  have hrec := anyDijkstra_reconstructWalk_isShortest snakeWeight_nonneg (0, 0) (2, 0) (K := 5)
    (by decide)
  exact ⟨hturns, snake_dist_00_20, snake_iter2_row2_ge_twenty 0, h3, hrec⟩

/-! ### 4. Concrete 3D hyperlattice witness (`paper.md:130`) -/

/-- Non-degenerate 3D hyperlattice (`2 × 2 × 2` cube) witness for `hyperAnyDijkstra_converges`
with unit edge weights. -/
theorem hyper3d_nonvacuity_witness :
    let dims : Fin 3 → ℕ := fun _ ↦ 2
    let w : Sym2 (HyperCoord dims) → ℝ := fun _ ↦ 1
    let s : HyperCoord dims := fun _ ↦ 0
    let t : HyperCoord dims := fun _ ↦ 1
    hyperAnyDijkstra w s 8 t =
      (SimpleGraph.vertexDist (hyperLatticeGraph dims) w s t : WithTop ℝ) := by
  intro dims w s t
  have hw : IsNonnegWeight (hyperLatticeGraph dims) w := fun _ _ _ ↦ by norm_num [w]
  exact hyperAnyDijkstra_converges hw s t (by decide)

end Papers.arxiv_2210_15421
