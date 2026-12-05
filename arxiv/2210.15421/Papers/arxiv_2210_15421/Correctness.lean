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

public import CslibFrontier.Algorithms.Dijkstra.Defs
public import Papers.arxiv_2210_15421.Algorithm

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2, Convergence, Predecessor Path Reconstruction, and Dijkstra Equivalence

Main correctness proofs for
*AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
(`arXiv:2210.15421`), covering Lemma 2, full convergence and stopping-criterion exactness,
acyclic predecessor path reconstruction for arbitrary nonnegative weights, uniqueness of
reconstructed shortest paths, single-iteration convergence on uniform images / constant-weight
grids, and exact equivalence with `CslibFrontier`'s classical Dijkstra SSSP formulation.

## Main definitions

- `Papers.arxiv_2210_15421.ValidPredState`: structural invariant on `(BED, PRED, UPD)`
  recording source initialization, nonnegativity, predecessor relaxation inequalities, and
  strict-rank acyclicity.
- `Papers.arxiv_2210_15421.reconstructWalkAux`, `Papers.arxiv_2210_15421.reconstructWalk`:
  fuel-bounded walk reconstruction following `PRED` pointers back to the source `s`.
- `Papers.arxiv_2210_15421.latticeDijkstraInstance`: conversion of a `ℕ`-weighted `H × W`
  lattice into a `Cslib.Algorithms.Dijkstra.Instance` via the column-major encoding
  `colMajorEquiv H W` (`paper.md:43`).

## Main results

- `Papers.arxiv_2210_15421.vertexDist_le_anyDijkstraHalfStep`,
  `Papers.arxiv_2210_15421.vertexDist_le_anyDijkstraDist`: soundness (upper-bound invariant).
- `Papers.arxiv_2210_15421.anyDijkstraHalfStep_le_walkLength_of_turns`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two`:
  exact sharp half-step and full-iteration turn bounds (`2 * K - 2` for arbitrary paths,
  `2 * K - 1` for vertical-first paths).
- `Papers.arxiv_2210_15421.lemma_2_shortest_path_of_turns_le` (**Lemma 2**, `paper.md:114`):
  at iteration `K ≥ 1`, AnyDijkstra finds exact shortest-path costs for every node admitting a
  shortest path with at most `K - 1` turns (with `K = 1` straight and vertical-then-horizontal
  L-shape corollaries `straight_shortest_path_found_at_one`, `vh_L_shape_found_at_one`).
- `Papers.arxiv_2210_15421.fixedPoint_eq_vertexDist`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_eq_vertexDist_of_fixed`,
  `Papers.arxiv_2210_15421.anyDijkstraHalfStepState_converged_of_no_update`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_eq_vertexDist_of_ge` (**Main Convergence Proof**,
  `paper.md:62, 71-72, 102, 121-125`): exact fixed-point characterization, stopping-criterion
  correctness, and guaranteed finite convergence within `K ≥ max 1 ((H * W + 1) / 2)` iterations.
- `Papers.arxiv_2210_15421.anyDijkstraHalfStepState_validPred`,
  `Papers.arxiv_2210_15421.reconstructWalk_isPath_and_weight_le`,
  `Papers.arxiv_2210_15421.anyDijkstra_reconstructWalk_isShortest`,
  `Papers.arxiv_2210_15421.anyDijkstra_reconstructWalk_eq_unique_shortest`: anytime valid
  simple-path reconstruction, exact shortest-path reconstruction at convergence, and uniqueness
  (`paper.md:71, 102, 121-125`).
- `Papers.arxiv_2210_15421.anyDijkstraDist_const_weight_eq_vertexDist_at_one`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_const_image_eq_zero_at_one`: exact convergence in
  1 full iteration (2 half-steps) on constant-weight lattices and uniform-color images
  (`paper.md:68`).
- `Papers.arxiv_2210_15421.anyDijkstra_eq_cslib_dijkstra_dist`: exact agreement between
  AnyDijkstra's converged distances and `Cslib.Algorithms.Dijkstra.Instance.dist` (`paper.md:71`).
-/

public section

namespace Papers.arxiv_2210_15421

open SimpleGraph

/-! ### 1. Soundness (upper-bound invariant) -/

/-- Vertical relaxation preserves the lower bound `vertexDist s x ≤ d x`. -/
theorem vertexDist_le_verticalRelax {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W)
    {d : Fin H × Fin W → WithTop ℝ}
    (hd : ∀ x, (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤ d x)
    (x : Fin H × Fin W) :
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤ verticalRelax w d x := by
  rw [le_verticalRelax_iff]
  intro i'
  have hseg : SimpleGraph.vertexDist (latticeGraph H W) w (i', x.2) x ≤ colDist w x.2 i' x.1 :=
    vertexDist_le_colDist hw x.2 i' x.1
  have htri := SimpleGraph.vertexDist_triangle hw
    (latticeGraph_reachable s (i', x.2)) (latticeGraph_reachable (i', x.2) x)
  have hreal : SimpleGraph.vertexDist (latticeGraph H W) w s x ≤
      SimpleGraph.vertexDist (latticeGraph H W) w s (i', x.2) + colDist w x.2 i' x.1 := by
    linarith
  calc
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ)
      ≤ ((SimpleGraph.vertexDist (latticeGraph H W) w s (i', x.2) +
          colDist w x.2 i' x.1 : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hreal
    _ = (SimpleGraph.vertexDist (latticeGraph H W) w s (i', x.2) : WithTop ℝ) +
          (colDist w x.2 i' x.1 : WithTop ℝ) := WithTop.coe_add _ _
    _ ≤ d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ) :=
        add_le_add (hd (i', x.2)) le_rfl

/-- Horizontal relaxation preserves the lower bound `vertexDist s x ≤ d x`. -/
theorem vertexDist_le_horizontalRelax {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W)
    {d : Fin H × Fin W → WithTop ℝ}
    (hd : ∀ x, (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤ d x)
    (x : Fin H × Fin W) :
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤ horizontalRelax w d x := by
  rw [le_horizontalRelax_iff]
  intro j'
  have hseg : SimpleGraph.vertexDist (latticeGraph H W) w (x.1, j') x ≤ rowDist w x.1 j' x.2 :=
    vertexDist_le_rowDist hw x.1 j' x.2
  have htri := SimpleGraph.vertexDist_triangle hw
    (latticeGraph_reachable s (x.1, j')) (latticeGraph_reachable (x.1, j') x)
  have hreal : SimpleGraph.vertexDist (latticeGraph H W) w s x ≤
      SimpleGraph.vertexDist (latticeGraph H W) w s (x.1, j') + rowDist w x.1 j' x.2 := by
    linarith
  calc
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ)
      ≤ ((SimpleGraph.vertexDist (latticeGraph H W) w s (x.1, j') +
          rowDist w x.1 j' x.2 : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hreal
    _ = (SimpleGraph.vertexDist (latticeGraph H W) w s (x.1, j') : WithTop ℝ) +
          (rowDist w x.1 j' x.2 : WithTop ℝ) := WithTop.coe_add _ _
    _ ≤ d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ) :=
        add_le_add (hd (x.1, j')) le_rfl

/-- Soundness invariant (half-steps): `vertexDist s x ≤ anyDijkstraHalfStep w s m x` for all
`m` and `x`. -/
theorem vertexDist_le_anyDijkstraHalfStep {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) (m : ℕ)
    (x : Fin H × Fin W) :
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤
      anyDijkstraHalfStep w s m x := by
  induction m generalizing x with
  | zero =>
    rw [anyDijkstraHalfStep_zero]
    by_cases hxs : x = s
    · subst hxs
      simp only [initDist_self, SimpleGraph.vertexDist_self hw, WithTop.coe_zero, le_rfl]
    · simp only [initDist_of_ne hxs, le_top]
  | succ m ih =>
    by_cases hm : Even m
    · rw [anyDijkstraHalfStep_succ_even w s hm]
      exact vertexDist_le_verticalRelax hw s ih x
    · rw [anyDijkstraHalfStep_succ_odd w s hm]
      exact vertexDist_le_horizontalRelax hw s ih x

/-- Soundness invariant (full iterations): `vertexDist s x ≤ anyDijkstraDist w s K x`. -/
theorem vertexDist_le_anyDijkstraDist {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) (K : ℕ)
    (x : Fin H × Fin W) :
    (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤
      anyDijkstraDist w s K x := by
  rw [anyDijkstraDist_eq_halfStep_two_mul]
  exact vertexDist_le_anyDijkstraHalfStep hw s (2 * K) x

/-! ### 2. Turn-parity lemma and Lemma 2 (`paper.md:114-120`) -/

private theorem dirListTurns_even_iff_last_eq_head :
    ∀ (d₀ : EdgeDir) (l : List EdgeDir),
      Even (dirListTurns (d₀ :: l)) ↔ (d₀ :: l).getLast (List.cons_ne_nil _ _) = d₀ := by
  intro d₀ l
  induction l generalizing d₀ with
  | nil =>
    simp [dirListTurns_singleton]
  | cons d₁ ds ih =>
    simp only [dirListTurns_cons_cons, List.getLast_cons (List.cons_ne_nil d₁ ds)]
    by_cases h : d₀ = d₁
    · subst h
      simp only [↓reduceIte, zero_add]
      exact ih d₀
    · simp only [h, ↓reduceIte]
      have hflip : ∀ x : EdgeDir, x = d₀ ↔ x ≠ d₁ := by
        intro x
        cases x <;> cases d₀ <;> cases d₁ <;> simp_all
      rw [Nat.add_comm 1, Nat.even_add_one, ih d₁, hflip]

private theorem walkTurns_even_iff_last_dir {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) (hp : ¬ p.Nil) {d₀ d_last : EdgeDir}
    (hfirst : walkFirstDir p = some d₀)
    (hlast : (walkEdgeDirs p).getLast (by
      cases p with
      | nil => exact absurd Walk.nil_nil hp
      | cons _ _ => exact List.cons_ne_nil _ _) = d_last) :
    Even (walkTurns p) ↔ d_last = d₀ := by
  cases p with
  | nil => exact absurd Walk.nil_nil hp
  | cons hadj q =>
    rw [walkFirstDir_cons, Option.some.injEq] at hfirst
    subst hfirst
    have h := dirListTurns_even_iff_last_eq_head (edgeDir hadj) (walkEdgeDirs q)
    simp only [walkEdgeDirs_cons] at hlast
    rw [walkTurns_cons, ← hlast]
    exact h

private theorem walkEdgeDirs_getLast_of_walkHasDir {H W : ℕ} {d : EdgeDir}
    {u v : Fin H × Fin W} (p : (latticeGraph H W).Walk u v) (hp : ¬ p.Nil)
    (hdir : WalkHasDir d p) :
    (walkEdgeDirs p).getLast (by
      cases p with
      | nil => exact absurd Walk.nil_nil hp
      | cons _ _ => exact List.cons_ne_nil _ _) = d := by
  induction p with
  | nil => exact absurd Walk.nil_nil hp
  | cons hadj q ih =>
    cases q with
    | nil =>
      cases d
      · exact hdir.1
      · exact hdir.1
    | cons hadj' r =>
      have hdir' : WalkHasDir d (Walk.cons hadj' r) := by
        cases d
        · exact hdir.2
        · exact hdir.2
      simpa only [walkEdgeDirs_cons, List.getLast_cons (List.cons_ne_nil _ _)] using
        ih Walk.not_nil_cons hdir'

/-- Minimum number of AnyDijkstra half-steps required to capture a walk `p`: `0` for an empty
walk, `walkTurns p + 1` for a walk starting vertically, and `walkTurns p + 2` for a walk
starting horizontally. -/
@[expose] def walkRequiredHalfSteps {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) : ℕ :=
  match walkFirstDir p with
  | none => 0
  | some .vertical => walkTurns p + 1
  | some .horizontal => walkTurns p + 2

/-- Exact half-step turn bound: after `m ≥ walkRequiredHalfSteps p` half-steps,
`anyDijkstraHalfStep w s m t ≤ walkLength w p`. -/
theorem anyDijkstraHalfStep_le_walkLength_of_turns {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} (hw : IsNonnegWeight (latticeGraph H W) w)
    {s t : Fin H × Fin W} (p : (latticeGraph H W).Walk s t)
    {m : ℕ} (hm : walkRequiredHalfSteps p ≤ m) :
    anyDijkstraHalfStep w s m t ≤ (SimpleGraph.walkLength w p : WithTop ℝ) := by
  suffices ∀ (k : ℕ) {t' : Fin H × Fin W} (q : (latticeGraph H W).Walk s t'),
      walkRequiredHalfSteps q = k →
      anyDijkstraHalfStep w s k t' ≤ (SimpleGraph.walkLength w q : WithTop ℝ) by
    exact (anyDijkstraHalfStep_antitone w s hm t).trans
      (this (walkRequiredHalfSteps p) p rfl)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t' q hreq
    by_cases hnil : q.Nil
    · cases q with
      | nil =>
        have hk0 : k = 0 := by
          simpa [walkRequiredHalfSteps, walkFirstDir_nil] using hreq.symm
        subst hk0
        simp [anyDijkstraHalfStep_zero, initDist_self]
      | cons _ _ => exact absurd hnil Walk.not_nil_cons
    · rcases exists_last_segment_split q hnil with
          ⟨d, hqdir, hqfirst, hqt0⟩ |
          ⟨d, mid, q₁, q₂, hqeq, hq₁nil, hq₂nil, hq₂dir, hq₁first, hqturns⟩
      · -- q is straight (0 turns)
        cases d with
        | vertical =>
          have hk1 : k = 1 := by
            simp [walkRequiredHalfSteps, hqfirst, hqt0] at hreq
            exact hreq.symm
          subst hk1
          rw [anyDijkstraHalfStep_succ_even w s Even.zero, anyDijkstraHalfStep_zero]
          have hcol : s.2 = t'.2 := hqdir.col_eq
          have hstep := verticalRelax_le_add w (initDist s) s.1 t'
          have hs_eq : (s.1, t'.2) = s := Prod.ext rfl hcol.symm
          rw [hs_eq, initDist_self, zero_add] at hstep
          have hcol_le := colDist_le_walkLength_of_isVertical hw hqdir
          rw [hcol] at hcol_le
          exact hstep.trans (WithTop.coe_le_coe.mpr hcol_le)
        | horizontal =>
          have hk2 : k = 2 := by
            simp [walkRequiredHalfSteps, hqfirst, hqt0] at hreq
            exact hreq.symm
          subst hk2
          have hodd1 : ¬ Even 1 := by decide
          rw [anyDijkstraHalfStep_succ_odd w s hodd1]
          have hrow : s.1 = t'.1 := hqdir.row_eq
          have hstep := horizontalRelax_le_add w (anyDijkstraHalfStep w s 1) s.2 t'
          have hs_eq : (t'.1, s.2) = s := Prod.ext hrow.symm rfl
          rw [hs_eq] at hstep
          have hs0 : anyDijkstraHalfStep w s 1 s ≤ 0 := by
            simpa [anyDijkstraHalfStep_zero, initDist_self] using
              anyDijkstraHalfStep_succ_le w s 0 s
          have hrow_le := rowDist_le_walkLength_of_isHorizontal hw hqdir
          rw [hrow] at hrow_le
          calc
            horizontalRelax w (anyDijkstraHalfStep w s 1) t'
              ≤ anyDijkstraHalfStep w s 1 s + (rowDist w t'.1 s.2 t'.2 : WithTop ℝ) := hstep
            _ ≤ 0 + (rowDist w t'.1 s.2 t'.2 : WithTop ℝ) := add_le_add hs0 le_rfl
            _ = (rowDist w t'.1 s.2 t'.2 : WithTop ℝ) := zero_add _
            _ ≤ (SimpleGraph.walkLength w q : WithTop ℝ) := WithTop.coe_le_coe.mpr hrow_le
      · -- q = q₁.append q₂ with last nonempty straight segment q₂ of orientation d
        have hqfirst_some : ∃ d₀, walkFirstDir q = some d₀ := by
          cases q with
          | nil => exact absurd Walk.nil_nil hnil
          | cons h _ => exact ⟨edgeDir h, rfl⟩
        obtain ⟨d₀, hd₀⟩ := hqfirst_some
        have hreq1 : walkRequiredHalfSteps q₁ + 1 = k := by
          rw [← hreq]
          unfold walkRequiredHalfSteps
          rw [hq₁first, hd₀, hqturns]
          cases d₀ <;> rfl
        have hk_pos : 0 < k := by omega
        have hk1_lt : k - 1 < k := by omega
        have hreq1' : walkRequiredHalfSteps q₁ = k - 1 := by omega
        have hmid := ih (k - 1) hk1_lt q₁ hreq1'
        have hlast_q : (walkEdgeDirs q).getLast (by
            cases q with
            | nil => exact absurd Walk.nil_nil hnil
            | cons _ _ => exact List.cons_ne_nil _ _) = d := by
          have hq₂ne : walkEdgeDirs q₂ ≠ [] := by
            cases q₂ with
            | nil => exact absurd Walk.nil_nil hq₂nil
            | cons _ _ => exact List.cons_ne_nil _ _
          have hlast_eq : (walkEdgeDirs q).getLast (by
              cases q with
              | nil => exact absurd Walk.nil_nil hnil
              | cons _ _ => exact List.cons_ne_nil _ _) =
              (walkEdgeDirs q₂).getLast hq₂ne := by
            subst hqeq
            simp only [walkEdgeDirs_append, List.getLast_append_of_ne_nil _ hq₂ne]
          rw [hlast_eq]
          exact walkEdgeDirs_getLast_of_walkHasDir q₂ hq₂nil hq₂dir
        have hpar : Even (walkTurns q) ↔ d = d₀ :=
          walkTurns_even_iff_last_dir q hnil hd₀ hlast_q
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq]
        cases d with
        | vertical =>
          have hev_k1 : Even (k - 1) := by
            cases d₀ with
            | vertical =>
              have hev_t : Even (walkTurns q) := hpar.mpr rfl
              have hk_val : k = walkTurns q + 1 := by
                simpa [walkRequiredHalfSteps, hd₀] using hreq.symm
              have : k - 1 = walkTurns q := by omega
              rw [this]; exact hev_t
            | horizontal =>
              have hodd_t : ¬ Even (walkTurns q) := by
                intro hev
                have := hpar.mp hev
                cases this
              have hk_val : k = walkTurns q + 2 := by
                simpa [walkRequiredHalfSteps, hd₀] using hreq.symm
              obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hodd_t
              exact ⟨r + 1, by omega⟩
          rw [anyDijkstraHalfStep_succ_even w s hev_k1]
          have hcol : mid.2 = t'.2 := hq₂dir.col_eq
          have hstep := verticalRelax_le_add w (anyDijkstraHalfStep w s (k - 1)) mid.1 t'
          have hmid_eq : (mid.1, t'.2) = mid := Prod.ext rfl hcol.symm
          rw [hmid_eq] at hstep
          have hcol_le := colDist_le_walkLength_of_isVertical hw hq₂dir
          rw [hcol] at hcol_le
          calc
            verticalRelax w (anyDijkstraHalfStep w s (k - 1)) t'
              ≤ anyDijkstraHalfStep w s (k - 1) mid + (colDist w t'.2 mid.1 t'.1 : WithTop ℝ) :=
                  hstep
            _ ≤ (SimpleGraph.walkLength w q₁ : WithTop ℝ) +
                  (SimpleGraph.walkLength w q₂ : WithTop ℝ) :=
                  add_le_add hmid (WithTop.coe_le_coe.mpr hcol_le)
            _ = (SimpleGraph.walkLength w q : WithTop ℝ) := by
                  rw [← WithTop.coe_add, hqeq, SimpleGraph.walkLength_append]
        | horizontal =>
          have hodd_k1 : ¬ Even (k - 1) := by
            cases d₀ with
            | vertical =>
              have hodd_t : ¬ Even (walkTurns q) := by
                intro hev
                have := hpar.mp hev
                cases this
              have hk_val : k = walkTurns q + 1 := by
                simpa [walkRequiredHalfSteps, hd₀] using hreq.symm
              have : k - 1 = walkTurns q := by omega
              rw [this]; exact hodd_t
            | horizontal =>
              have hev_t : Even (walkTurns q) := hpar.mpr rfl
              have hk_val : k = walkTurns q + 2 := by
                simpa [walkRequiredHalfSteps, hd₀] using hreq.symm
              obtain ⟨r, hr⟩ := hev_t
              rw [Nat.not_even_iff_odd]
              exact ⟨r, by omega⟩
          rw [anyDijkstraHalfStep_succ_odd w s hodd_k1]
          have hrow : mid.1 = t'.1 := hq₂dir.row_eq
          have hstep := horizontalRelax_le_add w (anyDijkstraHalfStep w s (k - 1)) mid.2 t'
          have hmid_eq : (t'.1, mid.2) = mid := Prod.ext hrow.symm rfl
          rw [hmid_eq] at hstep
          have hrow_le := rowDist_le_walkLength_of_isHorizontal hw hq₂dir
          rw [hrow] at hrow_le
          calc
            horizontalRelax w (anyDijkstraHalfStep w s (k - 1)) t'
              ≤ anyDijkstraHalfStep w s (k - 1) mid + (rowDist w t'.1 mid.2 t'.2 : WithTop ℝ) :=
                  hstep
            _ ≤ (SimpleGraph.walkLength w q₁ : WithTop ℝ) +
                  (SimpleGraph.walkLength w q₂ : WithTop ℝ) :=
                  add_le_add hmid (WithTop.coe_le_coe.mpr hrow_le)
            _ = (SimpleGraph.walkLength w q : WithTop ℝ) := by
                  rw [← WithTop.coe_add, hqeq, SimpleGraph.walkLength_append]

/-- Sharp full-iteration turn bound: after `K ≥ 1` full iterations (`2 * K` half-steps),
AnyDijkstra captures every walk with at most `2 * K - 2` turns (and every vertical-first walk
with at most `2 * K - 1` turns). -/
theorem anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} (hw : IsNonnegWeight (latticeGraph H W) w)
    {s t : Fin H × Fin W} (p : (latticeGraph H W).Walk s t)
    {K : ℕ} (hK : 1 ≤ K) (ht : walkTurns p ≤ 2 * K - 2) :
    anyDijkstraDist w s K t ≤ (SimpleGraph.walkLength w p : WithTop ℝ) := by
  rw [anyDijkstraDist_eq_halfStep_two_mul]
  apply anyDijkstraHalfStep_le_walkLength_of_turns hw p
  unfold walkRequiredHalfSteps
  cases walkFirstDir p with
  | none => dsimp only; omega
  | some d => cases d <;> (dsimp only; omega)

/-- Vertical-first sharp turn bound: after `K ≥ 1` full iterations, AnyDijkstra captures every
vertical-first walk with at most `2 * K - 1` turns (in particular L-shaped `VH` paths at
`K = 1`, `paper.md:118`). -/
theorem anyDijkstraDist_le_walkLength_of_vertical_first {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} (hw : IsNonnegWeight (latticeGraph H W) w)
    {s t : Fin H × Fin W} (p : (latticeGraph H W).Walk s t)
    (hv : walkFirstDir p = some .vertical)
    {K : ℕ} (hK : 1 ≤ K) (ht : walkTurns p ≤ 2 * K - 1) :
    anyDijkstraDist w s K t ≤ (SimpleGraph.walkLength w p : WithTop ℝ) := by
  rw [anyDijkstraDist_eq_halfStep_two_mul]
  apply anyDijkstraHalfStep_le_walkLength_of_turns hw p
  unfold walkRequiredHalfSteps
  rw [hv]
  dsimp only
  omega

/-- **Lemma 2** (`paper.md:114`): At iteration `K ≥ 1`, AnyDijkstra finds the exact shortest-path
cost for every vertex `t` admitting a shortest path from `s` with at most `K - 1` turns. -/
theorem lemma_2_shortest_path_of_turns_le {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s t : Fin H × Fin W)
    {K : ℕ} (hK : 1 ≤ K)
    (hpath : ∃ p : (latticeGraph H W).Walk s t,
      IsShortestWalk (latticeGraph H W) w p ∧ walkTurns p ≤ K - 1) :
    anyDijkstraDist w s K t = (SimpleGraph.vertexDist (latticeGraph H W) w s t : WithTop ℝ) := by
  obtain ⟨p, hopt, hturns⟩ := hpath
  refine le_antisymm ?_ (vertexDist_le_anyDijkstraDist hw s K t)
  rw [← hopt]
  exact anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two hw p hK (by omega)

/-- Straight-path corollary of Lemma 2 (`paper.md:71, 118`): every target reachable by a straight
(`0`-turn) shortest path is solved exactly at iteration `K = 1`. -/
theorem straight_shortest_path_found_at_one {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s t : Fin H × Fin W)
    (hpath : ∃ p : (latticeGraph H W).Walk s t,
      IsShortestWalk (latticeGraph H W) w p ∧ IsStraightWalk p) :
    anyDijkstraDist w s 1 t = (SimpleGraph.vertexDist (latticeGraph H W) w s t : WithTop ℝ) := by
  obtain ⟨p, hopt, hstr⟩ := hpath
  exact lemma_2_shortest_path_of_turns_le hw s t le_rfl
    ⟨p, hopt, by rw [(walkTurns_eq_zero_iff_isStraight p).mpr hstr]⟩

/-- L-shaped vertical-then-horizontal corollary of Lemma 2 (`paper.md:118`): every target whose
shortest path consists of a vertical sub-path followed by a horizontal sub-path (`1` turn,
starting vertically) is solved exactly at iteration `K = 1`. -/
theorem vh_L_shape_found_at_one {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s t : Fin H × Fin W)
    (hpath : ∃ p : (latticeGraph H W).Walk s t,
      IsShortestWalk (latticeGraph H W) w p ∧
      walkFirstDir p = some .vertical ∧ walkTurns p ≤ 1) :
    anyDijkstraDist w s 1 t = (SimpleGraph.vertexDist (latticeGraph H W) w s t : WithTop ℝ) := by
  obtain ⟨p, hopt, hfirst, hturns⟩ := hpath
  refine le_antisymm ?_ (vertexDist_le_anyDijkstraDist hw s 1 t)
  rw [← hopt]
  exact anyDijkstraDist_le_walkLength_of_vertical_first hw p hfirst le_rfl (by omega)

/-! ### 3. Fixed-point characterization, stopping condition, and convergence -/

/-- Fixed-point optimality: any upper bound `d` on `vertexDist s` with `d s ≤ 0` that is fixed
under both vertical and horizontal relaxation equals `vertexDist s` everywhere. -/
theorem fixedPoint_eq_vertexDist {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W)
    {d : Fin H × Fin W → WithTop ℝ}
    (hs : d s ≤ 0)
    (hge : ∀ x, (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) ≤ d x)
    (hV : verticalRelax w d = d) (hH : horizontalRelax w d = d)
    (x : Fin H × Fin W) :
    d x = (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
  have hedge : ∀ {u v : Fin H × Fin W}, (latticeGraph H W).Adj u v →
      d v ≤ d u + (w s(u, v) : WithTop ℝ) := by
    intro u v hadj
    by_cases hcol : u.2 = v.2
    · have h1 := verticalRelax_le_add w d u.1 v
      rw [hV] at h1
      have hu_eq : (u.1, v.2) = u := Prod.ext rfl hcol.symm
      have hadj' : (latticeGraph H W).Adj (u.1, v.2) (v.1, v.2) := by
        rw [hu_eq]; exact hadj
      have hcd : colDist w v.2 u.1 v.1 = w s(u, v) := by
        rw [colDist_of_adj w hadj', hu_eq]
      rw [hu_eq, hcd] at h1
      exact h1
    · have hrow : u.1 = v.1 := by
        rcases latticeGraph_adj_iff.mp hadj with ⟨_, hc⟩ | ⟨_, hr⟩
        · exact absurd hc hcol
        · exact hr
      have h1 := horizontalRelax_le_add w d u.2 v
      rw [hH] at h1
      have hu_eq : (v.1, u.2) = u := Prod.ext hrow.symm rfl
      have hadj' : (latticeGraph H W).Adj (v.1, u.2) (v.1, v.2) := by
        rw [hu_eq]; exact hadj
      have hrd : rowDist w v.1 u.2 v.2 = w s(u, v) := by
        rw [rowDist_of_adj w hadj', hu_eq]
      rw [hu_eq, hrd] at h1
      exact h1
  have hwalk : ∀ {a b : Fin H × Fin W} (p : (latticeGraph H W).Walk a b),
      d b ≤ d a + (SimpleGraph.walkLength w p : WithTop ℝ) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v y hadj q ih =>
      rw [SimpleGraph.walkLength_cons, WithTop.coe_add, ← add_assoc]
      exact ih.trans (add_le_add (hedge hadj) le_rfl)
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (latticeGraph_reachable s x)
  refine le_antisymm ?_ (hge x)
  calc
    d x ≤ d s + (SimpleGraph.walkLength w p : WithTop ℝ) := hwalk p
    _ ≤ 0 + (SimpleGraph.walkLength w p : WithTop ℝ) := add_le_add hs le_rfl
    _ = (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
        rw [zero_add, hplen]

/-- Stopping criterion for full iterations (`paper.md:62`): if iteration `K + 1` leaves `BED`
unchanged, then `anyDijkstraDist w s K` is already exact for every vertex. -/
theorem anyDijkstraDist_eq_vertexDist_of_fixed {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) {K : ℕ}
    (hfix : anyDijkstraDist w s (K + 1) = anyDijkstraDist w s K) (x : Fin H × Fin W) :
    anyDijkstraDist w s K x = (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
  have hV : verticalRelax w (anyDijkstraDist w s K) = anyDijkstraDist w s K := by
    ext y
    refine le_antisymm (verticalRelax_le w _ y) ?_
    have hle := horizontalRelax_le w (verticalRelax w (anyDijkstraDist w s K)) y
    have hEq := congrFun hfix y
    rw [anyDijkstraDist_succ] at hEq
    exact hEq.symm.le.trans hle
  have hH : horizontalRelax w (anyDijkstraDist w s K) = anyDijkstraDist w s K := by
    calc
      horizontalRelax w (anyDijkstraDist w s K)
        = horizontalRelax w (verticalRelax w (anyDijkstraDist w s K)) := by rw [hV]
      _ = anyDijkstraDist w s (K + 1) := (anyDijkstraDist_succ w s K).symm
      _ = anyDijkstraDist w s K := hfix
  have hs : anyDijkstraDist w s K s ≤ 0 := by
    simpa [anyDijkstraDist_zero, initDist_self] using
      anyDijkstraDist_antitone w s (Nat.zero_le K) s
  exact fixedPoint_eq_vertexDist hw s hs (vertexDist_le_anyDijkstraDist hw s K) hV hH x

/-- Exact stopping criterion on the `(BED, PRED, UPD)` state machine (`paper.md:62`):
whenever half-step `m + 1` (with `m ≥ 1`) performs zero updates (`∀ y, upd y = false`),
the distances at half-step `m` equal `vertexDist` for every vertex. -/
theorem anyDijkstraHalfStepState_converged_of_no_update {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} (hw : IsNonnegWeight (latticeGraph H W) w)
    (s : Fin H × Fin W) {m : ℕ} (hm : 1 ≤ m)
    (hstop : ∀ y, (anyDijkstraHalfStepState w s (m + 1)).upd y = false)
    (x : Fin H × Fin W) :
    (anyDijkstraHalfStepState w s m).bed x =
      (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
  obtain ⟨hbed_m, _⟩ := anyDijkstraHalfStepState_bed_and_upd hw s m
  obtain ⟨_, hupd_m1⟩ := anyDijkstraHalfStepState_bed_and_upd hw s (m + 1)
  have hfix : anyDijkstraHalfStep w s (m + 1) = anyDijkstraHalfStep w s m := by
    ext y
    have hnotlt : ¬ anyDijkstraHalfStep w s (m + 1) y < anyDijkstraHalfStep w s m y := by
      have hu := hupd_m1 m rfl y
      rw [hstop y] at hu
      simpa using hu.symm
    exact le_antisymm (anyDijkstraHalfStep_succ_le w s m y) (not_lt.mp hnotlt)
  have hs : anyDijkstraHalfStep w s m s ≤ 0 := by
    simpa [anyDijkstraHalfStep_zero, initDist_self] using
      anyDijkstraHalfStep_antitone w s (Nat.zero_le m) s
  rw [hbed_m]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_cases hk : Even k
  · -- m = k + 1 is odd (just ran vertical); m + 1 is horizontal
    have hodd : ¬ Even (k + 1) := by
      obtain ⟨r, hr⟩ := hk
      rw [Nat.not_even_iff_odd]
      exact ⟨r, by omega⟩
    have hV : verticalRelax w (anyDijkstraHalfStep w s (k + 1)) =
        anyDijkstraHalfStep w s (k + 1) := by
      rw [anyDijkstraHalfStep_succ_even w s hk]
      exact verticalRelax_idempotent hw _
    have hH : horizontalRelax w (anyDijkstraHalfStep w s (k + 1)) =
        anyDijkstraHalfStep w s (k + 1) := by
      rw [← anyDijkstraHalfStep_succ_odd w s hodd]
      exact hfix
    exact fixedPoint_eq_vertexDist hw s hs (vertexDist_le_anyDijkstraHalfStep hw s (k + 1)) hV hH x
  · -- m = k + 1 is even (just ran horizontal); m + 1 is vertical
    have hev : Even (k + 1) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hk
      exact ⟨r + 1, by omega⟩
    have hH : horizontalRelax w (anyDijkstraHalfStep w s (k + 1)) =
        anyDijkstraHalfStep w s (k + 1) := by
      rw [anyDijkstraHalfStep_succ_odd w s hk]
      exact horizontalRelax_idempotent hw _
    have hV : verticalRelax w (anyDijkstraHalfStep w s (k + 1)) =
        anyDijkstraHalfStep w s (k + 1) := by
      rw [← anyDijkstraHalfStep_succ_even w s hev]
      exact hfix
    exact fixedPoint_eq_vertexDist hw s hs (vertexDist_le_anyDijkstraHalfStep hw s (k + 1)) hV hH x

/-- **Main Convergence Theorem** (`paper.md:71-72, 102, 121-125`): on any finite `H × W` lattice
with nonnegative edge weights, for every `K ≥ max 1 ((H * W + 1) / 2)`, AnyDijkstra has
converged to the exact shortest-path distance `vertexDist` at every vertex, and all subsequent
sweeps perform zero updates. -/
theorem anyDijkstraDist_eq_vertexDist_of_ge {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W)
    {K : ℕ} (hK : max 1 ((H * W + 1) / 2) ≤ K) :
    (∀ x, anyDijkstraDist w s K x =
      (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ)) ∧
    (∀ x, (anyDijkstraHalfStepState w s (2 * K + 1)).upd x = false) := by
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK2 : (H * W + 1) / 2 ≤ K := (le_max_right _ _).trans hK
  have hconv : ∀ x, anyDijkstraDist w s K x =
      (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
    intro x
    obtain ⟨p, hp_path, hp_len⟩ :=
      SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (latticeGraph_reachable s x)
    have hturns := walkTurns_le_of_isPath hp_path
    refine le_antisymm ?_ (vertexDist_le_anyDijkstraDist hw s K x)
    rw [← hp_len]
    exact anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two hw p hK1 (by omega)
  refine ⟨hconv, fun x ↦ ?_⟩
  have hu := (anyDijkstraHalfStepState_bed_and_upd hw s (2 * K + 1)).2 (2 * K) rfl x
  rw [hu]
  have hge := vertexDist_le_anyDijkstraHalfStep hw s (2 * K + 1) x
  have hprev : anyDijkstraHalfStep w s (2 * K) x =
      (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
    rw [← anyDijkstraDist_eq_halfStep_two_mul]
    exact hconv x
  rw [hprev]
  exact decide_eq_false (not_lt.mpr hge)

/-! ### 4. Predecessor arborescence invariant, path reconstruction, and uniqueness -/

/-- Structural invariant on `(BED, PRED, UPD)` guaranteeing that finite `BED` entries are
witnessed by a valid acyclic predecessor tree rooted at `s`. -/
structure ValidPredState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (st : AnyDijkstraState H W) : Prop where
  /-- Source distance is `0`. -/
  bed_source : st.bed s = 0
  /-- Source predecessor is `s` (`paper.md:49`). -/
  pred_source : st.pred s = some s
  /-- All tentative distances are nonnegative. -/
  bed_nonneg : ∀ x, (0 : WithTop ℝ) ≤ st.bed x
  /-- Every finite non-source vertex has an adjacent predecessor satisfying the relaxation
  inequality `bed(pred x) + w(pred x, x) ≤ bed x`. -/
  pred_step : ∀ x, x ≠ s → st.bed x < ⊤ →
    ∃ p : Fin H × Fin W, st.pred x = some p ∧ (latticeGraph H W).Adj p x ∧
      st.bed p + (w s(p, x) : WithTop ℝ) ≤ st.bed x
  /-- Acyclicity: there exists a vertex rank strictly decreasing along every finite non-source
  predecessor link. -/
  pred_acyclic : ∃ rank : Fin H × Fin W → ℕ,
    ∀ x p, x ≠ s → st.bed x < ⊤ → st.pred x = some p → rank p < rank x

theorem validPredState_initState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : ValidPredState w s (initState s) where
  bed_source := by rw [initState_bed, initDist_self]
  pred_source := initState_pred_self s
  bed_nonneg x := by
    rw [initState_bed]
    exact initDist_nonneg s x
  pred_step x hne hlt := by
    rw [initState_bed, initDist_of_ne hne] at hlt
    exact absurd hlt (lt_irrefl _)
  pred_acyclic := ⟨fun _ ↦ 0, fun x _ hne hlt _ ↦ by
    rw [initState_bed, initDist_of_ne hne] at hlt
    exact absurd hlt (lt_irrefl _)⟩

theorem validPredState_transpose {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    {s : Fin H × Fin W} {st : AnyDijkstraState H W} (h : ValidPredState w s st) :
    ValidPredState (transposeWeight w) (s.2, s.1) (transposeState st) where
  bed_source := h.bed_source
  pred_source := by
    rw [transposeState_pred, h.pred_source, Option.map_some, transposeCoord_apply]
  bed_nonneg y := h.bed_nonneg (y.2, y.1)
  pred_step y hne hlt := by
    have hne' : (y.2, y.1) ≠ s := fun heq ↦ hne (Prod.ext (congrArg Prod.snd heq)
      (congrArg Prod.fst heq))
    obtain ⟨p, hp, hadj, hineq⟩ := h.pred_step (y.2, y.1) hne' hlt
    refine ⟨(p.2, p.1), ?_, ?_, ?_⟩
    · rw [transposeState_pred, hp, Option.map_some, transposeCoord_apply]
    · rw [latticeGraph_adj_iff] at hadj ⊢
      exact hadj.symm
    · exact hineq
  pred_acyclic := by
    obtain ⟨rank, hrank⟩ := h.pred_acyclic
    refine ⟨fun y ↦ rank (y.2, y.1), fun y p hne hlt hp ↦ ?_⟩
    have hne' : (y.2, y.1) ≠ s := fun heq ↦ hne (Prod.ext (congrArg Prod.snd heq)
      (congrArg Prod.fst heq))
    rw [transposeState_pred, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hqp' : q = (p.2, p.1) := by
      cases q; cases p
      rw [transposeCoord_apply, Prod.mk.injEq] at hqp
      exact Prod.ext hqp.2 hqp.1
    subst hqp'
    exact hrank (y.2, y.1) (p.2, p.1) hne' hlt hq

/-- Key preservation theorem: a single-source column relaxation `relaxColFrom w st u` preserves
`ValidPredState`, including strict acyclicity even in the presence of zero-weight edges. -/
theorem validPredState_relaxColFrom {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {s : Fin H × Fin W}
    {st : AnyDijkstraState H W} (hst : ValidPredState w s st) (u : Fin H × Fin W) :
    ValidPredState w s (relaxColFrom w st u) := by
  let st' := relaxColFrom w st u
  have hcond_s : ¬ (s.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 s.1 : WithTop ℝ) < st.bed s) := by
    intro ⟨_, hlt⟩
    rw [hst.bed_source] at hlt
    have h0 : (0 : WithTop ℝ) ≤ st.bed u + (colDist w u.2 u.1 s.1 : WithTop ℝ) := by
      have h1 := hst.bed_nonneg u
      have h2 : (0 : WithTop ℝ) ≤ (colDist w u.2 u.1 s.1 : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (colDist_nonneg hw u.2 u.1 s.1)
      simpa only [add_zero] using add_le_add h1 h2
    exact not_lt.mpr h0 hlt
  have hbed_s : st'.bed s = 0 := by
    refine le_antisymm ((relaxColFrom_bed_le w st u s).trans_eq hst.bed_source) ?_
    by_cases hc : s.2 = u.2
    · rw [relaxColFrom_bed_eq_of_col_eq w st u s hc]
      refine le_min hst.bed_source.ge ?_
      have h1 := hst.bed_nonneg u
      have h2 : (0 : WithTop ℝ) ≤ (colDist w u.2 u.1 s.1 : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (colDist_nonneg hw u.2 u.1 s.1)
      simpa only [add_zero] using add_le_add h1 h2
    · rw [relaxColFrom_bed_eq_of_col_ne w st u s hc]
      exact hst.bed_source.ge
  have hpred_s : st'.pred s = some s := by
    rw [relaxColFrom_pred_eq_of_not w st u s hcond_s, hst.pred_source]
  have hbed_nn : ∀ x, (0 : WithTop ℝ) ≤ st'.bed x := by
    intro x
    by_cases hc : x.2 = u.2
    · rw [relaxColFrom_bed_eq_of_col_eq w st u x hc]
      refine le_min (hst.bed_nonneg x) ?_
      have h1 := hst.bed_nonneg u
      have h2 : (0 : WithTop ℝ) ≤ (colDist w u.2 u.1 x.1 : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (colDist_nonneg hw u.2 u.1 x.1)
      simpa only [add_zero] using add_le_add h1 h2
    · rw [relaxColFrom_bed_eq_of_col_ne w st u x hc]
      exact hst.bed_nonneg x
  have hupd_step : ∀ x,
      (x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x) →
      x.1 ≠ u.1 ∧ (latticeGraph H W).Adj (stepColToward x u) x ∧
        st'.bed (stepColToward x u) + (w s(stepColToward x u, x) : WithTop ℝ) ≤ st'.bed x := by
    intro x ⟨hcol, hlt⟩
    have hne_row : x.1 ≠ u.1 := by
      intro heq
      have hxu : x = u := Prod.ext heq hcol
      subst hxu
      simp only [colDist_self, WithTop.coe_zero, add_zero, lt_self_iff_false] at hlt
    have hadj := stepColToward_adj hne_row
    have hbed_x : st'.bed x = st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) := by
      rw [relaxColFrom_bed_eq_of_col_eq w st u x hcol, min_eq_right hlt.le]
    have hbed_p : st'.bed (stepColToward x u) ≤
        st.bed u + (colDist w u.2 u.1 (stepColToward x u).1 : WithTop ℝ) := by
      have hpcol : (stepColToward x u).2 = u.2 := (stepColToward_col x u).trans hcol
      rw [relaxColFrom_bed_eq_of_col_eq w st u (stepColToward x u) hpcol]
      exact min_le_right _ _
    refine ⟨hne_row, hadj, ?_⟩
    rw [hbed_x]
    calc
      st'.bed (stepColToward x u) + (w s(stepColToward x u, x) : WithTop ℝ)
        ≤ st.bed u + (colDist w u.2 u.1 (stepColToward x u).1 : WithTop ℝ) +
            (w s(stepColToward x u, x) : WithTop ℝ) := add_le_add hbed_p le_rfl
      _ = st.bed u + ((colDist w u.2 u.1 (stepColToward x u).1 +
            w s(stepColToward x u, x) : ℝ) : WithTop ℝ) := by
            rw [add_assoc, WithTop.coe_add]
      _ = st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) := by
            rw [colDist_stepColToward_add_edge w hcol hne_row]
  have hpred_step : ∀ x, x ≠ s → st'.bed x < ⊤ →
      ∃ p, st'.pred x = some p ∧ (latticeGraph H W).Adj p x ∧
        st'.bed p + (w s(p, x) : WithTop ℝ) ≤ st'.bed x := by
    intro x hne hlt
    by_cases hcond : x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x
    · obtain ⟨_, hadj, hineq⟩ := hupd_step x hcond
      exact ⟨stepColToward x u,
        relaxColFrom_pred_eq_of_lt w st u x hcond.1 hcond.2, hadj, hineq⟩
    · have hbed_eq : st'.bed x = st.bed x := by
        by_cases hc : x.2 = u.2
        · have hge : st.bed x ≤ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) :=
            not_lt.mp (fun hlt' ↦ hcond ⟨hc, hlt'⟩)
          rw [relaxColFrom_bed_eq_of_col_eq w st u x hc, min_eq_left hge]
        · exact relaxColFrom_bed_eq_of_col_ne w st u x hc
      have hlt_old : st.bed x < ⊤ := hbed_eq ▸ hlt
      obtain ⟨p, hp, hadj, hineq⟩ := hst.pred_step x hne hlt_old
      refine ⟨p, ?_, hadj, ?_⟩
      · rw [relaxColFrom_pred_eq_of_not w st u x hcond, hp]
      · rw [hbed_eq]
        exact (add_le_add (relaxColFrom_bed_le w st u p) le_rfl).trans hineq
  have hacyc : ∃ rank' : Fin H × Fin W → ℕ,
      ∀ x p, x ≠ s → st'.bed x < ⊤ → st'.pred x = some p → rank' p < rank' x := by
    classical
    obtain ⟨rank, hrank⟩ := hst.pred_acyclic
    let isUpd : Fin H × Fin W → Prop := fun x ↦
      x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x
    let key : Fin H × Fin W → WithTop ℝ ×ₗ (ℕ ×ₗ ℕ) := fun x ↦
      toLex (st'.bed x, toLex (if isUpd x then natRowDist x.1.val u.1.val + 1 else 0, rank x))
    refine ⟨fun x ↦ (Finset.univ.filter fun y ↦ key y < key x).card, fun x p hne hlt hp ↦ ?_⟩
    have hkey_lt : key p < key x := by
      have hbed_px : st'.bed p ≤ st'.bed x := by
        obtain ⟨p', hp', hadj, hineq⟩ := hpred_step x hne hlt
        rw [hp] at hp'
        cases hp'
        have hw0 : (0 : WithTop ℝ) ≤ (w s(p, x) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (hw hadj)
        calc
          st'.bed p = st'.bed p + 0 := (add_zero _).symm
          _ ≤ st'.bed p + (w s(p, x) : WithTop ℝ) := add_le_add le_rfl hw0
          _ ≤ st'.bed x := hineq
      by_cases hstrict : st'.bed p < st'.bed x
      · exact Prod.Lex.left _ _ hstrict
      · have hbed_eq : st'.bed p = st'.bed x := le_antisymm hbed_px (not_lt.mp hstrict)
        by_cases hx : isUpd x
        · have hp_eq : p = stepColToward x u := by
            have hp' := relaxColFrom_pred_eq_of_lt w st u x hx.1 hx.2
            rw [hp] at hp'
            exact Option.some.inj hp'
          obtain ⟨hne_row, _, _⟩ := hupd_step x hx
          subst hp_eq
          change toLex (st'.bed (stepColToward x u), _) < toLex (st'.bed x, _)
          rw [hbed_eq]
          refine Prod.Lex.right _ ?_
          by_cases hp_upd : isUpd (stepColToward x u)
          · have hdist := stepColToward_dist_lt hne_row
            exact Prod.Lex.left _ _ (by simp only [hx, hp_upd, ↓reduceIte]; omega)
          · exact Prod.Lex.left _ _ (by simp only [hx, hp_upd, ↓reduceIte]; omega)
        · have hbed_x_old : st'.bed x = st.bed x := by
            by_cases hc : x.2 = u.2
            · have hge : st.bed x ≤ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) :=
                not_lt.mp (fun hlt' ↦ hx ⟨hc, hlt'⟩)
              rw [relaxColFrom_bed_eq_of_col_eq w st u x hc, min_eq_left hge]
            · exact relaxColFrom_bed_eq_of_col_ne w st u x hc
          have hp_old : st.pred x = some p := by
            rwa [relaxColFrom_pred_eq_of_not w st u x hx] at hp
          have hp_not_upd : ¬ isUpd p := by
            intro hp_upd
            have hlt_p : st'.bed p < st.bed p := by
              rw [relaxColFrom_bed_eq_of_col_eq w st u p hp_upd.1, min_eq_right hp_upd.2.le]
              exact hp_upd.2
            obtain ⟨p', hp', hadj', hineq'⟩ := hst.pred_step x hne (hbed_x_old ▸ hlt)
            rw [hp_old] at hp'
            cases hp'
            have hw0 : (0 : WithTop ℝ) ≤ (w s(p, x) : WithTop ℝ) :=
              WithTop.coe_le_coe.mpr (hw hadj')
            have hp_le_x : st.bed p ≤ st.bed x := by
              calc
                st.bed p = st.bed p + 0 := (add_zero _).symm
                _ ≤ st.bed p + (w s(p, x) : WithTop ℝ) := add_le_add le_rfl hw0
                _ ≤ st.bed x := hineq'
            have : st'.bed p < st'.bed x := lt_of_lt_of_le hlt_p (hp_le_x.trans_eq hbed_x_old.symm)
            exact hstrict this
          have hlt_old : st.bed x < ⊤ := hbed_x_old ▸ hlt
          have hrank_lt : rank p < rank x := hrank x p hne hlt_old hp_old
          change toLex (st'.bed p, toLex (if isUpd p then natRowDist p.1.val u.1.val + 1 else 0,
              rank p)) <
            toLex (st'.bed x, toLex (if isUpd x then natRowDist x.1.val u.1.val + 1 else 0,
              rank x))
          rw [hbed_eq]
          simp only [hx, hp_not_upd, ↓reduceIte]
          exact Prod.Lex.right _ (Prod.Lex.right _ hrank_lt)
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.trans hkey_lt
    · intro heq
      have hp_mem : p ∈ Finset.univ.filter (fun y ↦ key y < key x) := by
        simp [hkey_lt]
      rw [← heq] at hp_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hp_mem
  exact ⟨hbed_s, hpred_s, hbed_nn, hpred_step, hacyc⟩

theorem validPredState_verticalSweepState {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {s : Fin H × Fin W}
    (active : Fin H × Fin W → Bool) {st : AnyDijkstraState H W}
    (hst : ValidPredState w s st) :
    ValidPredState w s (verticalSweepState w active st) := by
  have hcol : ∀ (j : Fin W) (l : List (Fin H)) (acc : AnyDijkstraState H W),
      ValidPredState w s acc →
      ValidPredState w s (l.foldl (fun a i ↦ relaxColFrom w a (i, j)) acc) := by
    intro j l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons i rest ih =>
      intro acc hacc
      exact ih _ (validPredState_relaxColFrom hw hacc (i, j))
  have hall : ∀ (cols : List (Fin W)) (acc : AnyDijkstraState H W),
      ValidPredState w s acc →
      ValidPredState w s (cols.foldl (fun a j ↦ verticalSweepCol w active j a) acc) := by
    intro cols
    induction cols with
    | nil => intro acc hacc; exact hacc
    | cons j rest ih =>
      intro acc hacc
      rw [List.foldl_cons, verticalSweepCol_eq_foldl]
      exact ih _ (hcol j _ acc hacc)
  rw [verticalSweepState_eq_foldl]
  apply hall
  exact ⟨hst.bed_source, hst.pred_source, hst.bed_nonneg, hst.pred_step, hst.pred_acyclic⟩

theorem validPredState_horizontalSweepState {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {s : Fin H × Fin W}
    (active : Fin H × Fin W → Bool) {st : AnyDijkstraState H W}
    (hst : ValidPredState w s st) :
    ValidPredState w s (horizontalSweepState w active st) := by
  rw [horizontalSweepState_eq_transpose]
  have h1 := validPredState_transpose hst
  have h2 := validPredState_verticalSweepState (isNonnegWeight_transpose hw)
    (fun y ↦ active (y.2, y.1)) h1
  have h3 := validPredState_transpose h2
  have hw_eq : transposeWeight (transposeWeight w) = w := by
    ext e
    induction e using Sym2.ind with
    | _ a b => rfl
  rw [hw_eq] at h3
  exact h3

/-- Every half-step state of AnyDijkstra maintains the `ValidPredState` invariant. -/
theorem anyDijkstraHalfStepState_validPred {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) (m : ℕ) :
    ValidPredState w s (anyDijkstraHalfStepState w s m) := by
  induction m with
  | zero =>
    rw [anyDijkstraHalfStepState_zero]
    exact validPredState_initState w s
  | succ m ih =>
    rcases m with _ | _ | m
    · rw [anyDijkstraHalfStepState_one]
      exact validPredState_verticalSweepState hw _ (validPredState_initState w s)
    · rw [anyDijkstraHalfStepState_two]
      exact validPredState_horizontalSweepState hw _ ih
    · rw [anyDijkstraHalfStepState_add_three]
      split_ifs
      · exact validPredState_verticalSweepState hw _ ih
      · exact validPredState_horizontalSweepState hw _ ih

/-- Fuel-bounded predecessor walk reconstruction from `s` to `x`. -/
def reconstructWalkAux {H W : ℕ} (st : AnyDijkstraState H W) (s : Fin H × Fin W) :
    ℕ → (x : Fin H × Fin W) → Option ((latticeGraph H W).Walk s x)
  | 0, x => if h : x = s then some (Walk.nil.copy rfl h.symm) else none
  | n + 1, x =>
    if h : x = s then some (Walk.nil.copy rfl h.symm)
    else match st.pred x with
    | some p =>
      if hadj : (latticeGraph H W).Adj p x then
        (reconstructWalkAux st s n p).map fun q ↦ q.concat hadj
      else none
    | none => none

/-- Reconstruct a path from `s` to `x` using fuel `H * W` from the predecessor matrix `PRED`. -/
def reconstructWalk {H W : ℕ} (st : AnyDijkstraState H W) (s x : Fin H × Fin W) :
    Option ((latticeGraph H W).Walk s x) :=
  reconstructWalkAux st s (H * W) x

private theorem validPredState_reconstruct_aux {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    {s : Fin H × Fin W} {st : AnyDijkstraState H W} (hst : ValidPredState w s st)
    {rank : Fin H × Fin W → ℕ}
    (hrank : ∀ x p, x ≠ s → st.bed x < ⊤ → st.pred x = some p → rank p < rank x) :
    ∀ (k : ℕ) (x : Fin H × Fin W),
      st.bed x < ⊤ →
      (Finset.univ.filter fun y ↦ rank y < rank x).card ≤ k →
      ∃ q : (latticeGraph H W).Walk s x,
        reconstructWalkAux st s k x = some q ∧
        (∀ v ∈ q.support, v = x ∨ rank v < rank x) ∧
        q.IsPath ∧
        (SimpleGraph.walkLength w q : WithTop ℝ) ≤ st.bed x := by
  intro k
  induction k with
  | zero =>
    intro x hlt hcard
    by_cases hxs : x = s
    · subst hxs
      refine ⟨Walk.nil, ?_, ?_, Walk.IsPath.nil, ?_⟩
      · simp [reconstructWalkAux]
      · intro v hv
        simp only [Walk.support_nil, List.mem_singleton] at hv
        exact Or.inl hv
      · simp [hst.bed_source]
    · obtain ⟨p, hp, _, _⟩ := hst.pred_step x hxs hlt
      have hlt_r : rank p < rank x := hrank x p hxs hlt hp
      have hpos : 0 < (Finset.univ.filter fun y ↦ rank y < rank x).card :=
        Finset.card_pos.mpr ⟨p, by simp [hlt_r]⟩
      omega
  | succ k ih =>
    intro x hlt hcard
    by_cases hxs : x = s
    · subst hxs
      refine ⟨Walk.nil, ?_, ?_, Walk.IsPath.nil, ?_⟩
      · simp [reconstructWalkAux]
      · intro v hv
        simp only [Walk.support_nil, List.mem_singleton] at hv
        exact Or.inl hv
      · simp [hst.bed_source]
    · obtain ⟨p, hp, hadj, hineq⟩ := hst.pred_step x hxs hlt
      have hlt_r : rank p < rank x := hrank x p hxs hlt hp
      have hp_fin : st.bed p < ⊤ := by
        by_contra htop
        have hptop : st.bed p = ⊤ := top_unique (not_lt.mp htop)
        rw [hptop, WithTop.top_add] at hineq
        exact not_lt.mpr hineq hlt
      have hp_card : (Finset.univ.filter fun y ↦ rank y < rank p).card ≤ k := by
        have hss : (Finset.univ.filter fun y ↦ rank y < rank p) ⊂
            (Finset.univ.filter fun y ↦ rank y < rank x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy.trans hlt_r
          · have hm : p ∈ Finset.univ.filter (fun y ↦ rank y < rank x) := by simp [hlt_r]
            rw [← heq] at hm
            simp at hm
        have := Finset.card_lt_card hss
        omega
      obtain ⟨q, hq_eq, hq_rank, hq_path, hq_wt⟩ := ih p hp_fin hp_card
      refine ⟨q.concat hadj, ?_, ?_, ?_, ?_⟩
      · unfold reconstructWalkAux
        simp only [hxs, ↓reduceDIte, hp, hadj, hq_eq, Option.map_some]
      · intro v hv
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvq | rfl
        · right
          rcases hq_rank v hvq with rfl | hvr
          · exact hlt_r
          · exact hvr.trans hlt_r
        · exact Or.inl rfl
      · refine hq_path.concat ?_ hadj
        intro hx_mem
        rcases hq_rank x hx_mem with hxp | hlt_self
        · rw [hxp] at hlt_r
          exact lt_irrefl _ hlt_r
        · exact lt_irrefl _ (hlt_self.trans hlt_r)
      · rw [Walk.concat_eq_append, SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons,
          SimpleGraph.walkLength_nil, add_zero, WithTop.coe_add]
        exact (add_le_add hq_wt le_rfl).trans hineq

/-- **Anytime simple-path reconstruction guarantee** (`paper.md:33, 72`): at every step where
`st` satisfies `ValidPredState` and `st.bed x < ⊤` (in particular for ALL vertices after
`K ≥ 1` full iterations / `≥ 2` half-steps), `reconstructWalk` succeeds and returns a simple
path `q : Walk s x` with `walkLength w q ≤ st.bed x`. -/
theorem reconstructWalk_isPath_and_weight_le {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    {s : Fin H × Fin W} {st : AnyDijkstraState H W} (hst : ValidPredState w s st)
    {x : Fin H × Fin W} (hfin : st.bed x < ⊤) :
    ∃ q : (latticeGraph H W).Walk s x,
      reconstructWalk st s x = some q ∧ q.IsPath ∧
      (SimpleGraph.walkLength w q : WithTop ℝ) ≤ st.bed x := by
  obtain ⟨rank, hrank⟩ := hst.pred_acyclic
  have hcard : (Finset.univ.filter fun y : Fin H × Fin W ↦ rank y < rank x).card ≤ H * W := by
    calc
      (Finset.univ.filter fun y : Fin H × Fin W ↦ rank y < rank x).card
        ≤ (Finset.univ : Finset (Fin H × Fin W)).card := Finset.card_filter_le _ _
      _ = H * W := by simp [Fintype.card_prod]
  obtain ⟨q, hq, _, hpath, hwt⟩ := validPredState_reconstruct_aux hst hrank (H * W) x hfin hcard
  exact ⟨q, hq, hpath, hwt⟩

/-- **Main Path-Correctness Theorem** (`paper.md:102, 121-125`): upon convergence
(`K ≥ max 1 ((H * W + 1) / 2)`), `reconstructWalk` on `anyDijkstraState w s K` produces a
simple shortest path from `s` to every vertex `x` of the lattice. -/
theorem anyDijkstra_reconstructWalk_isShortest {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s x : Fin H × Fin W)
    {K : ℕ} (hK : max 1 ((H * W + 1) / 2) ≤ K) :
    ∃ q : (latticeGraph H W).Walk s x,
      reconstructWalk (anyDijkstraState w s K) s x = some q ∧
      q.IsPath ∧ IsShortestWalk (latticeGraph H W) w q := by
  have hvalid : ValidPredState w s (anyDijkstraState w s K) := by
    rw [anyDijkstraState_eq_halfStepState]
    exact anyDijkstraHalfStepState_validPred hw s (2 * K)
  have hbed : (anyDijkstraState w s K).bed x =
      (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
    rw [anyDijkstraState_bed_eq hw s K]
    exact (anyDijkstraDist_eq_vertexDist_of_ge hw s hK).1 x
  have hfin : (anyDijkstraState w s K).bed x < ⊤ := hbed ▸ WithTop.coe_lt_top _
  obtain ⟨q, hq, hpath, hwt⟩ := reconstructWalk_isPath_and_weight_le hvalid hfin
  rw [hbed, WithTop.coe_le_coe] at hwt
  exact ⟨q, hq, hpath, le_antisymm hwt (SimpleGraph.vertexDist_le hw q)⟩

/-- **Uniqueness corollary** (`paper.md:71`): if a target `x` has a unique simple shortest path
`p*` from `s`, then the path reconstructed by AnyDijkstra coincides with `p*`. -/
theorem anyDijkstra_reconstructWalk_eq_unique_shortest {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} (hw : IsNonnegWeight (latticeGraph H W) w)
    {s x : Fin H × Fin W} (pStar : (latticeGraph H W).Walk s x)
    (huniq : ∀ q : (latticeGraph H W).Walk s x,
      q.IsPath → IsShortestWalk (latticeGraph H W) w q → q = pStar)
    {K : ℕ} (hK : max 1 ((H * W + 1) / 2) ≤ K) :
    reconstructWalk (anyDijkstraState w s K) s x = some pStar := by
  obtain ⟨q, hq, hpath, hopt⟩ := anyDijkstra_reconstructWalk_isShortest hw s x hK
  rw [hq, huniq q hpath hopt]

/-! ### 5. Single-iteration convergence on constant-weight grids and uniform images -/

private theorem manhattan_le_walk_length {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) :
    natRowDist u.1.val v.1.val + natRowDist u.2.val v.2.val ≤ p.length := by
  induction p with
  | nil => simp [natRowDist_self]
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons]
    rcases latticeGraph_adj_iff.mp hadj with ⟨hstep, hcol⟩ | ⟨hstep, hrow⟩
    · have h1 := natRowDist_le_of_step (c := c.1.val) hstep
      rw [hcol]
      omega
    · have h2 := natRowDist_le_of_step (c := c.2.val) hstep
      rw [hrow]
      omega

private theorem walkLength_const {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {c : ℝ}
    (hc : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) = c) {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w p = (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.walkLength_cons, hc hadj, ih, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- **Constant-weight / uniform-grid 1-iteration convergence** (`paper.md:68`): when all lattice
edges share a constant weight `c ≥ 0`, AnyDijkstra finds exact shortest paths to EVERY vertex
in 1 full iteration (`2` half-steps: `1v` and `1h`). -/
theorem anyDijkstraDist_const_weight_eq_vertexDist_at_one {H W : ℕ}
    {w : Sym2 (Fin H × Fin W) → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hwc : ∀ ⦃a b : Fin H × Fin W⦄, (latticeGraph H W).Adj a b → w s(a, b) = c)
    (s x : Fin H × Fin W) :
    anyDijkstraDist w s 1 x = (SimpleGraph.vertexDist (latticeGraph H W) w s x : WithTop ℝ) := by
  have hw : IsNonnegWeight (latticeGraph H W) w := fun a b hab ↦ (hwc hab).symm ▸ hc0
  refine le_antisymm ?_ (vertexDist_le_anyDijkstraDist hw s 1 x)
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (latticeGraph_reachable s x)
  have hcol_val : colDist w s.2 s.1 x.1 = (natRowDist s.1.val x.1.val : ℝ) * c := by
    by_cases hle : s.1.val ≤ x.1.val
    · rw [colDist_eq_sum_of_le w s.2 hle, natRowDist_eq_sub_of_le hle]
      have hterm : ∀ r : Fin (x.1.val - s.1.val),
          w s((⟨s.1.val + r.val, by omega⟩, s.2), (⟨s.1.val + r.val + 1, by omega⟩, s.2)) = c := by
        intro r
        apply hwc
        rw [latticeGraph_adj_iff]
        exact Or.inl ⟨Or.inl rfl, rfl⟩
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [colDist_comm, colDist_eq_sum_of_le w s.2 (by omega), natRowDist_comm,
        natRowDist_eq_sub_of_le (by omega)]
      have hterm : ∀ r : Fin (s.1.val - x.1.val),
          w s((⟨x.1.val + r.val, by omega⟩, s.2), (⟨x.1.val + r.val + 1, by omega⟩, s.2)) = c := by
        intro r
        apply hwc
        rw [latticeGraph_adj_iff]
        exact Or.inl ⟨Or.inl rfl, rfl⟩
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrow_val : rowDist w x.1 s.2 x.2 = (natRowDist s.2.val x.2.val : ℝ) * c := by
    by_cases hle : s.2.val ≤ x.2.val
    · rw [rowDist_eq_sum_of_le w x.1 hle, natRowDist_eq_sub_of_le hle]
      have hterm : ∀ r : Fin (x.2.val - s.2.val),
          w s((x.1, ⟨s.2.val + r.val, by omega⟩), (x.1, ⟨s.2.val + r.val + 1, by omega⟩)) = c := by
        intro r
        apply hwc
        rw [latticeGraph_adj_iff]
        exact Or.inr ⟨Or.inl rfl, rfl⟩
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [rowDist_comm, rowDist_eq_sum_of_le w x.1 (by omega), natRowDist_comm,
        natRowDist_eq_sub_of_le (by omega)]
      have hterm : ∀ r : Fin (s.2.val - x.2.val),
          w s((x.1, ⟨x.2.val + r.val, by omega⟩), (x.1, ⟨x.2.val + r.val + 1, by omega⟩)) = c := by
        intro r
        apply hwc
        rw [latticeGraph_adj_iff]
        exact Or.inr ⟨Or.inl rfl, rfl⟩
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hman : ((natRowDist s.1.val x.1.val + natRowDist s.2.val x.2.val : ℕ) : ℝ) ≤
      (p.length : ℝ) := Nat.cast_le.mpr (manhattan_le_walk_length p)
  have hreal : colDist w s.2 s.1 x.1 + rowDist w x.1 s.2 x.2 ≤
      SimpleGraph.vertexDist (latticeGraph H W) w s x := by
    rw [← hplen, walkLength_const hwc p, hcol_val, hrow_val, ← add_mul]
    rw [Nat.cast_add] at hman
    exact mul_le_mul_of_nonneg_right hman hc0
  exact (anyDijkstraDist_one_le_vh w s x).trans (WithTop.coe_le_coe.mpr hreal)

/-- **Uniform-color image convergence** (`paper.md:68`): on any constant-intensity image
`I(i, j) = v₀`, AnyDijkstra converges to exact distance `0` for every pixel in 1 full iteration
(`2` half-steps). -/
theorem anyDijkstraDist_const_image_eq_zero_at_one {H W : ℕ} (v₀ : ℝ)
    (s x : Fin H × Fin W) :
    anyDijkstraDist (imageEdgeWeight (fun _ : Fin H × Fin W ↦ v₀)) s 1 x = 0 := by
  have hwc : ∀ ⦃a b : Fin H × Fin W⦄, (latticeGraph H W).Adj a b →
      imageEdgeWeight (fun _ : Fin H × Fin W ↦ v₀) s(a, b) = 0 := by
    intro a b _; rw [imageEdgeWeight_apply, sub_self, abs_zero]
  rw [anyDijkstraDist_const_weight_eq_vertexDist_at_one le_rfl hwc s x]
  have hw : IsNonnegWeight (latticeGraph H W) (imageEdgeWeight (fun _ ↦ v₀)) :=
    isNonnegWeight_imageEdgeWeight _
  obtain ⟨p⟩ := latticeGraph_reachable s x
  have hle : SimpleGraph.vertexDist (latticeGraph H W) (imageEdgeWeight (fun _ ↦ v₀)) s x ≤ 0 := by
    have := SimpleGraph.vertexDist_le hw p
    rw [walkLength_const hwc p, mul_zero] at this
    exact this
  have hge := SimpleGraph.vertexDist_nonneg hw s x
  rw [le_antisymm hle hge]
  rfl

/-! ### 6. Equivalence with `CslibFrontier`'s classical Dijkstra SSSP (`paper.md:71`) -/

/-- Convert a `ℕ`-weighted `H × W` lattice with start vertex `s` into a
`Cslib.Algorithms.Dijkstra.Instance` using the column-major vertex indexing `colMajorEquiv H W`
(`paper.md:43`). -/
@[expose] def latticeDijkstraInstance (H W : ℕ) (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) : Cslib.Algorithms.Dijkstra.Instance where
  n := H * W
  weight u v :=
    if (latticeGraph H W).Adj ((colMajorEquiv H W).symm u) ((colMajorEquiv H W).symm v) then
      some (wNat s((colMajorEquiv H W).symm u, (colMajorEquiv H W).symm v))
    else none
  source := colMajorEquiv H W s

private def toDijkstraVertex {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) (u : Fin H × Fin W) : (latticeDijkstraInstance H W wNat s).Vertex :=
  colMajorEquiv H W u

private def walkToQuiverPath {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) :
    {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v →
      Quiver.Path (V := (latticeDijkstraInstance H W wNat s).Vertex)
        (toDijkstraVertex wNat s u) (toDijkstraVertex wNat s v)
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ v' _ hadj q =>
    (Quiver.Path.nil.cons (⟨wNat s(u, v'), by
      simp [latticeDijkstraInstance, toDijkstraVertex, hadj]⟩ :
      Quiver.Hom (V := (latticeDijkstraInstance H W wNat s).Vertex)
        (toDijkstraVertex wNat s u) (toDijkstraVertex wNat s v'))).comp
      (walkToQuiverPath wNat s q)

private theorem walkLength_copy_eq {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    SimpleGraph.walkLength w (p.copy hu hv) = SimpleGraph.walkLength w p := by
  subst hu; subst hv; rfl

private theorem addWeight_walkToQuiverPath {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) {u v : Fin H × Fin W} (p : (latticeGraph H W).Walk u v) :
    (walkToQuiverPath wNat s p).addWeight (latticeDijkstraInstance H W wNat s).arrowWeight =
      ((p.edges.map wNat).sum : ℕ∞) := by
  let I := latticeDijkstraInstance H W wNat s
  induction p with
  | nil =>
    exact Quiver.Path.addWeight_nil (V := I.Vertex) I.arrowWeight _
  | @cons a b c hadj q ih =>
    unfold walkToQuiverPath
    rw [Quiver.Path.addWeight_comp (V := I.Vertex),
      Quiver.Path.addWeight_cons (V := I.Vertex),
      Quiver.Path.addWeight_nil (V := I.Vertex), zero_add, ih]
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    rfl

private def quiverPathToWalk {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) :
    {u v : (latticeDijkstraInstance H W wNat s).Vertex} →
      Quiver.Path (V := (latticeDijkstraInstance H W wNat s).Vertex) u v →
      (latticeGraph H W).Walk ((colMajorEquiv H W).symm u) ((colMajorEquiv H W).symm v)
  | _, _, .nil => .nil
  | _, v, @Quiver.Path.cons _ _ _ b _ q e =>
    have hadj : (latticeGraph H W).Adj
        ((colMajorEquiv H W).symm b) ((colMajorEquiv H W).symm v) := by
      have he := e.2
      unfold latticeDijkstraInstance at he
      dsimp only at he
      split_ifs at he with h
      · exact h
    (quiverPathToWalk wNat s q).concat hadj

private theorem walkLength_quiverPathToWalk {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s : Fin H × Fin W) {u v : (latticeDijkstraInstance H W wNat s).Vertex}
    (p : Quiver.Path (V := (latticeDijkstraInstance H W wNat s).Vertex) u v) :
    ((quiverPathToWalk wNat s p).edges.map wNat).sum =
      (p.addWeight (latticeDijkstraInstance H W wNat s).arrowWeight).toNat ∧
    p.addWeight (latticeDijkstraInstance H W wNat s).arrowWeight ≠ ⊤ := by
  let I := latticeDijkstraInstance H W wNat s
  induction p with
  | nil =>
    simp [quiverPathToWalk]
  | @cons b c q e ih =>
    unfold quiverPathToWalk
    rw [Quiver.Path.addWeight_cons (V := I.Vertex)]
    have he_val : e.1 = wNat s((colMajorEquiv H W).symm b, (colMajorEquiv H W).symm c) := by
      have he := e.2
      unfold latticeDijkstraInstance at he
      dsimp only at he
      split_ifs at he with h
      · exact (Option.some.inj he).symm
    have harrow : I.arrowWeight e =
        (wNat s((colMajorEquiv H W).symm b, (colMajorEquiv H W).symm c) : ℕ∞) := by
      change (e.1 : ℕ∞) = _
      rw [he_val]
    change _ ∧ q.addWeight I.arrowWeight + I.arrowWeight e ≠ ⊤
    rw [harrow]
    have hne : q.addWeight I.arrowWeight +
        (wNat s((colMajorEquiv H W).symm b, (colMajorEquiv H W).symm c) : ℕ∞) ≠ ⊤ := by
      intro htop
      rcases WithTop.add_eq_top.mp htop with h1 | h2
      · exact ih.2 h1
      · exact WithTop.coe_ne_top h2
    refine ⟨?_, hne⟩
    rw [Walk.concat_eq_append, Walk.edges_append, List.map_append, List.sum_append, ih.1]
    simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ih.2
    have hm' : q.addWeight I.arrowWeight = (m : ℕ∞) := hm.symm
    rw [hm', ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast]

private theorem walkLength_natCast {V : Type*} {G : SimpleGraph V} (wNat : Sym2 V → ℕ)
    {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength (fun e ↦ (wNat e : ℝ)) p = ((p.edges.map wNat).sum : ℝ) := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.walkLength_cons, ih]
    simp

/-- **Exact equivalence with `CslibFrontier` Dijkstra SSSP** (`paper.md:71`): for any
`ℕ`-weighted `H × W` lattice, upon convergence (`K ≥ max 1 ((H * W + 1) / 2)`), AnyDijkstra
computes the exact same shortest-path distance as `Cslib.Algorithms.Dijkstra.Instance.dist`. -/
theorem anyDijkstra_eq_cslib_dijkstra_dist {H W : ℕ} (wNat : Sym2 (Fin H × Fin W) → ℕ)
    (s t : Fin H × Fin W) {K : ℕ} (hK : max 1 ((H * W + 1) / 2) ≤ K) :
    ∃ d : ℕ,
      (latticeDijkstraInstance H W wNat s).dist (colMajorEquiv H W s) (colMajorEquiv H W t) =
        (d : ℕ∞) ∧
      anyDijkstraDist (fun e ↦ (wNat e : ℝ)) s K t = ((d : ℝ) : WithTop ℝ) := by
  let w : Sym2 (Fin H × Fin W) → ℝ := fun e ↦ (wNat e : ℝ)
  have hw : IsNonnegWeight (latticeGraph H W) w := fun a b _ ↦ Nat.cast_nonneg _
  obtain ⟨p, -, hplen⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (latticeGraph_reachable s t)
  refine ⟨(p.edges.map wNat).sum, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · have hle : (latticeDijkstraInstance H W wNat s).dist
          (colMajorEquiv H W s) (colMajorEquiv H W t) ≤
          (walkToQuiverPath wNat s p).addWeight
            (latticeDijkstraInstance H W wNat s).arrowWeight := iInf_le _ _
      exact hle.trans_eq (addWeight_walkToQuiverPath wNat s p)
    · apply le_iInf
      intro q
      obtain ⟨hsum, hne⟩ := walkLength_quiverPathToWalk wNat s q
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm' : q.addWeight (latticeDijkstraInstance H W wNat s).arrowWeight = (m : ℕ∞) :=
        hm.symm
      rw [hm']
      let hwalk : (latticeGraph H W).Walk s t :=
        (quiverPathToWalk wNat s q).copy (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      have hle_r : SimpleGraph.walkLength w p ≤ SimpleGraph.walkLength w hwalk := by
        rw [hplen]
        exact SimpleGraph.vertexDist_le hw hwalk
      have hlen_copy : SimpleGraph.walkLength w hwalk =
          SimpleGraph.walkLength w (quiverPathToWalk wNat s q) :=
        walkLength_copy_eq w (quiverPathToWalk wNat s q)
          (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      rw [hlen_copy, walkLength_natCast, walkLength_natCast, hsum, hm', ENat.toNat_natCast] at hle_r
      have hle_n : (p.edges.map wNat).sum ≤ m := by
        exact_mod_cast hle_r
      exact WithTop.coe_le_coe.mpr hle_n
  · rw [(anyDijkstraDist_eq_vertexDist_of_ge hw s hK).1 t, ← hplen, walkLength_natCast]

end Papers.arxiv_2210_15421
