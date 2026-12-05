module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, Lucia Williams,
   Brendan Mumey, Alexandru I. Tomescu, "Minimum Flow Decomposition in Graphs with Cycles using
   Integer Linear Programming", arXiv:2209.00042 (v1), https://arxiv.org/abs/2209.00042.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00042.FiguresTrace
public import Papers.arxiv_2209_00042.WalkReachabilityExactK

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Figures 5–6: Algorithm 1 Constraint-Generation Trace and Walk-Reachability Spanning Tree

Formalizes Figures 5 and 6 of Dias, Williams, Mumey, and Tomescu (`arXiv:2209.00042v1`):

1. **Figure 5 (, `fig5Net`)**: 10-vertex flow network
   `{0=s, 1=a, 2=b, 3=c, 4=d, 5=e, 6=f, 7=g, 8=h, 9=t}` admitting a 4-FDT (`fig5_hasFDT_4`),
   together with the 3-step cut-generation trace of Algorithm 1:
   - Iteration 1 (`fig5W1`, `fig5C1`, `fig5_iter1_spec`): balanced `fig5W1` violates `fig5C1`
     (`{c, d, e, f, g}`).
   - Iteration 2 (`fig5W2`, `fig5C2`, `fig5_iter2_spec`): balanced `fig5W2` satisfies the cut for
     `fig5C1` but violates `fig5C2` (`{e, f, g}`).
   - Iteration 3 (`fig5Trail3`, `fig5W3`, `fig5_iter3_spec`): valid `s`–`t` trail satisfying both
     cuts `fig5C1` and `fig5C2`, with strongly connected `tarjanAuxDigraph` induced on
     `activeTerminalSet`.
2. **Figure 6 (, `fig5X3_nat`, `fig6Y`, `fig6D`, `fig6Phi`)**:
   explicit spanning tree rooted at `s` (`fig6D 1 = 0` at unselected node `a`) witnessing
   `SatisfiesWalkReachRaw` and `SatisfiesRepairedWalkReachLin` (`fig6_reachability_witness`) for
   both `M_in = |E|` and `M_in = fig5Net.totalEdgeFlow`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v1`): Figure 5 and Figure 6.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section Figure5

/-- Adjacency matrix of Figure 5 / Figure 6 (`0=s, 1=a, 2=b, 3=c, 4=d, 5=e, 6=f, 7=g, 8=h,
9=t`). -/
@[expose] def fig5Adj (u v : Fin 10) : Bool :=
  (u == 0 && v == 2) || (u == 0 && v == 1) || (u == 2 && v == 1) || (u == 2 && v == 3) ||
  (u == 1 && v == 8) || (u == 1 && v == 9) || (u == 3 && v == 4) || (u == 3 && v == 8) ||
  (u == 4 && v == 5) || (u == 4 && v == 8) || (u == 5 && v == 6) || (u == 5 && v == 3) ||
  (u == 6 && v == 7) || (u == 7 && v == 5) || (u == 8 && v == 9)

/-- Conserved positive flow values on `fig5Adj` compatible with `fig5Trail3`. -/
@[expose] def fig5Flow (u v : Fin 10) : ℕ :=
  if u == 0 && v == 2 then 3 else
  if u == 0 && v == 1 then 2 else
  if u == 2 && v == 1 then 1 else
  if u == 2 && v == 3 then 2 else
  if u == 1 && v == 8 then 1 else
  if u == 1 && v == 9 then 2 else
  if u == 3 && v == 4 then 2 else
  if u == 3 && v == 8 then 1 else
  if u == 4 && v == 5 then 1 else
  if u == 4 && v == 8 then 1 else
  if u == 5 && v == 6 then 1 else
  if u == 5 && v == 3 then 1 else
  if u == 6 && v == 7 then 1 else
  if u == 7 && v == 5 then 1 else
  if u == 8 && v == 9 then 3 else 0

/-- Spanning-tree parent map for `fig5Net`. -/
@[expose] def fig5Parent : Fin 10 → Fin 10
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 1 | 9 => 1

/-- Flow network of Figures 5 and 6. -/
@[expose] def fig5Net : FlowNetwork (Fin 10) :=
  mkFinFlowNetwork fig5Adj 0 9 fig5Parent fig5Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Strongly connected subgraph `C₁ = {c, d, e, f, g}` violated in Figure 5 Iteration 1. -/
def fig5C1 : SCSubgraph fig5Net.digraph where
  verts := {3, 4, 5, 6, 7}
  edges := Finset.univ.filter fun a ↦
    (a.1 == 3 && a.2.1 == 4) || (a.1 == 4 && a.2.1 == 5) || (a.1 == 5 && a.2.1 == 3) ||
    (a.1 == 5 && a.2.1 == 6) || (a.1 == 6 && a.2.1 == 7) || (a.1 == 7 && a.2.1 == 5)
  edges_nonempty := ⟨⟨3, 4, ⟨rfl⟩⟩, by simp⟩
  edges_mem_verts := by
    rintro ⟨u, v, e⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    revert u v h; decide
  stronglyConnected := by
    let p : ArrowWalk fig5Net.digraph.AdjHom 3 3 :=
      mkFinWalk fig5Adj (u := 3) (v := 3) [3, 4, 5, 6, 7, 5, 3] (by decide)
    have hp_pairs : (p.arrows.map fun b ↦ (b.1, b.2.1)) =
        ([3, 4, 5, 6, 7, 5, 3] : List (Fin 10)).zip
          ([3, 4, 5, 6, 7, 5, 3] : List (Fin 10)).tail :=
      mkFinWalk_map_pairs fig5Adj [3, 4, 5, 6, 7, 5, 3] _
    have hp_verts : p.vertices = [3, 4, 5, 6, 7, 5, 3] :=
      mkFinWalk_vertices fig5Adj [3, 4, 5, 6, 7, 5, 3] _
    refine scSubgraph_stronglyConnected_of_closed_walk fig5Net.digraph {3, 4, 5, 6, 7} _
      (by decide) p (fun a ha ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [arrow_mem_iff_mem_map_pairs, hp_pairs] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases a with ⟨u, v, e⟩
      revert u v ha; decide
    · rw [hp_verts] at hz; revert z hz; decide
    · rw [hp_verts]; revert z hz; decide

/-- Strongly connected subgraph `C₂ = {e, f, g}` violated in Figure 5 Iteration 2. -/
def fig5C2 : SCSubgraph fig5Net.digraph where
  verts := {5, 6, 7}
  edges := Finset.univ.filter fun a ↦
    (a.1 == 5 && a.2.1 == 6) || (a.1 == 6 && a.2.1 == 7) || (a.1 == 7 && a.2.1 == 5)
  edges_nonempty := ⟨⟨5, 6, ⟨rfl⟩⟩, by simp⟩
  edges_mem_verts := by
    rintro ⟨u, v, e⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    revert u v h; decide
  stronglyConnected := by
    let p : ArrowWalk fig5Net.digraph.AdjHom 5 5 :=
      mkFinWalk fig5Adj (u := 5) (v := 5) [5, 6, 7, 5] (by decide)
    have hp_pairs : (p.arrows.map fun b ↦ (b.1, b.2.1)) =
        ([5, 6, 7, 5] : List (Fin 10)).zip ([5, 6, 7, 5] : List (Fin 10)).tail :=
      mkFinWalk_map_pairs fig5Adj [5, 6, 7, 5] _
    have hp_verts : p.vertices = [5, 6, 7, 5] := mkFinWalk_vertices fig5Adj [5, 6, 7, 5] _
    refine scSubgraph_stronglyConnected_of_closed_walk fig5Net.digraph {5, 6, 7} _
      (by decide) p (fun a ha ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [arrow_mem_iff_mem_map_pairs, hp_pairs] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases a with ⟨u, v, e⟩
      revert u v ha; decide
    · rw [hp_verts] at hz; revert z hz; decide
    · rw [hp_verts]; revert z hz; decide

/-- Edge mask for Iteration 1 of Figure 5. -/
@[expose] def fig5W1Mask (u v : Fin 10) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 8) || (u == 8 && v == 9) ||
  (u == 3 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3) ||
  (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)

private def fig5W1Val (u v : Fin 10) : ℤ := if fig5W1Mask u v = true then 1 else 0

/-- Edge set `W₁` of Figure 5 Iteration 1. -/
def fig5W1 : Finset (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :=
  Finset.univ.filter fun a ↦ fig5W1Mask a.1 a.2.1

/-- Edge assignment `x` for Figure 5 Iteration 1 (`fig5W1Mask`). -/
def fig5W1X : Assignment fig5Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig5W1Val u v

/-- Edge mask for Iteration 2 of Figure 5. -/
@[expose] def fig5W2Mask (u v : Fin 10) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 4) || (u == 4 && v == 8) ||
  (u == 8 && v == 9) || (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)

private def fig5W2Val (u v : Fin 10) : ℤ := if fig5W2Mask u v = true then 1 else 0

/-- Edge set `W₂` of Figure 5 Iteration 2. -/
def fig5W2 : Finset (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :=
  Finset.univ.filter fun a ↦ fig5W2Mask a.1 a.2.1

/-- Edge assignment `x` for Figure 5 Iteration 2 (`fig5W2Mask`). -/
def fig5W2X : Assignment fig5Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig5W2Val u v

/-- Vertex list for the Figure 5 Iteration 3 trail `[s, b, c, d, e, f, g, e, c, h, t]`. -/
@[expose] def fig5Trail3Verts : List (Fin 10) := [0, 2, 3, 4, 5, 6, 7, 5, 3, 8, 9]

/-- Edge mask for the Figure 5 Iteration 3 trail. -/
@[expose] def fig5W3Mask (u v : Fin 10) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 4) || (u == 4 && v == 5) ||
  (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5) || (u == 5 && v == 3) ||
  (u == 3 && v == 8) || (u == 8 && v == 9)

private def fig5W3ValNat (u v : Fin 10) : ℕ := if fig5W3Mask u v = true then 1 else 0
private def fig5W3ValInt (u v : Fin 10) : ℤ := (fig5W3ValNat u v : ℤ)

/-- Trail `W₃ = [s, b, c, d, e, f, g, e, c, h, t]` of Figure 5 Iteration 3. -/
def fig5Trail3 : ArrowWalk fig5Net.digraph.AdjHom 0 9 :=
  mkFinWalk fig5Adj (u := 0) (v := 9) fig5Trail3Verts (by decide)

/-- Edge set `W₃` of Figure 5 Iteration 3. -/
def fig5W3 : Finset (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :=
  Finset.univ.filter fun a ↦ fig5W3Mask a.1 a.2.1

/-- Membership characterization for `fig5W3`. -/
@[simp]
theorem mem_fig5W3 (a : Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :
    a ∈ fig5W3 ↔ fig5W3Mask a.1 a.2.1 = true := by
  simp [fig5W3]

/-- Edge assignment `x` for Figure 5 Iteration 3 (`fig5W3Mask`). -/
def fig5W3X : Assignment fig5Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ if fig5W3Mask u v = true then 1 else 0

/-- Iteration 1 trace: `fig5W1X` satisfies `SatisfiesSingleTrailCons fig5Net`,
`fig5C1` is a violating strongly connected subgraph (`IsViolatingSCSubgraph`), so
`fig5C1` fails `\eqref{eq:trails-elim}` and no single `s`–`t` trail covers `fig5W1`. -/
theorem fig5_iter1_spec :
    SatisfiesSingleTrailCons fig5Net fig5W1X ∧
    IsViolatingSCSubgraph fig5Net fig5C1 fig5W1X ∧
    ¬ SatisfiesTrailElimImp fig5C1 fig5W1X ∧
    ¬ ∃ p : ArrowWalk fig5Net.digraph.AdjHom fig5Net.source fig5Net.sink,
      IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ a ∈ fig5W1 := by
  have hcons : SatisfiesSingleTrailCons fig5Net fig5W1X := by
    rw [satisfiesSingleTrailCons_iff]
    refine ⟨fun u v _ ↦ ?_, ?_, fun v hvs hvt ↦ ?_⟩
    · change Optimization.IsBinary ((if fig5W1Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig5W1Mask u v = true <;> simp [h]
    · change (∑ v : Fin 10, ∑ _e : fig5Net.digraph.AdjHom 0 v, fig5W1Val 0 v) ≤ 1
      rw [sum_finDigraph_out_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      decide
    · rw [show fig5Net.source = 0 from rfl] at hvs
      rw [show fig5Net.sink = 9 from rfl] at hvt
      change excessAt (fun ⦃a b : Fin 10⦄ (_ : fig5Net.digraph.AdjHom a b) ↦
        fig5W1Val a b) v = 0
      rw [excessAt_finDigraph_val fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      have hv : v ≠ 0 ∧ v ≠ 9 := ⟨hvs, hvt⟩
      revert v hv; decide
  have hviol : IsViolatingSCSubgraph fig5Net fig5C1 fig5W1X := by
    rw [isViolatingSCSubgraph_iff]
    refine ⟨by decide, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases a with ⟨u, v, e⟩
      change (if fig5W1Mask u v = true then (1 : ℤ) else 0) = 1
      have ha' : ((u == 3 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3) ||
          (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)) = true := by
        simpa [fig5C1] using ha
      revert u v ha'; decide
    · rw [SCSubgraph.mem_outEdges] at ha
      rcases a with ⟨u, v, e⟩
      change (if fig5W1Mask u v = true then (1 : ℤ) else 0) = 0
      have hadj : fig5Adj u v = true := e.down
      have hu : u ∈ ({3, 4, 5, 6, 7} : Finset (Fin 10)) := ha.1
      have hnot : ¬ ((u == 3 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3) ||
          (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)) = true := fun h ↦
        ha.2 (by simpa [fig5C1] using h)
      revert u v hadj hu hnot; decide
  refine ⟨hcons, hviol, not_satisfiesTrailElimImp_of_isViolating hviol, fun ⟨p, _, hp⟩ ↦ ?_⟩
  have hmem : ∀ a, fig5W1X a.2.2 = 1 ↔ a ∈ p.arrows := fun ⟨u, v, e⟩ ↦ by
    rw [hp]
    simp only [fig5W1, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if fig5W1Mask u v = true then (1 : ℤ) else 0) = 1 ↔ fig5W1Mask u v = true
    by_cases h : fig5W1Mask u v = true <;> simp [h]
  exact not_satisfiesTrailElimImp_of_isViolating hviol
    (satisfiesTrailElimImp_of_trail fig5Net (fun u v _ ↦ by
      change Optimization.IsBinary ((if fig5W1Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig5W1Mask u v = true <;> simp [h]) hmem fig5C1)

/-- Iteration 2 trace: `fig5W2X` satisfies `SatisfiesSingleTrailCons fig5Net`
and the Iteration 1 cut `SatisfiesTrailElimImp fig5C1 fig5W2X`, yet `fig5C2` (`{e, f, g}`) is
violating (`IsViolatingSCSubgraph`), so `fig5C2` fails `\eqref{eq:trails-elim}` and no `s`–`t` trail
covers `fig5W2`. -/
theorem fig5_iter2_spec :
    SatisfiesSingleTrailCons fig5Net fig5W2X ∧
    SatisfiesTrailElimImp fig5C1 fig5W2X ∧
    IsViolatingSCSubgraph fig5Net fig5C2 fig5W2X ∧
    ¬ SatisfiesTrailElimImp fig5C2 fig5W2X ∧
    ¬ ∃ p : ArrowWalk fig5Net.digraph.AdjHom fig5Net.source fig5Net.sink,
      IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ a ∈ fig5W2 := by
  have hcons : SatisfiesSingleTrailCons fig5Net fig5W2X := by
    rw [satisfiesSingleTrailCons_iff]
    refine ⟨fun u v _ ↦ ?_, ?_, fun v hvs hvt ↦ ?_⟩
    · change Optimization.IsBinary ((if fig5W2Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig5W2Mask u v = true <;> simp [h]
    · change (∑ v : Fin 10, ∑ _e : fig5Net.digraph.AdjHom 0 v, fig5W2Val 0 v) ≤ 1
      rw [sum_finDigraph_out_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      decide
    · rw [show fig5Net.source = 0 from rfl] at hvs
      rw [show fig5Net.sink = 9 from rfl] at hvt
      change excessAt (fun ⦃a b : Fin 10⦄ (_ : fig5Net.digraph.AdjHom a b) ↦
        fig5W2Val a b) v = 0
      rw [excessAt_finDigraph_val fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      have hv : v ≠ 0 ∧ v ≠ 9 := ⟨hvs, hvt⟩
      revert v hv; decide
  have hc1_sat : SatisfiesTrailElimImp fig5C1 fig5W2X := by
    rw [satisfiesTrailElimImp_iff]
    intro _
    let a48 : Σ u v : Fin 10, fig5Net.digraph.AdjHom u v := ⟨4, 8, ⟨rfl⟩⟩
    have h48_out : a48 ∈ fig5C1.outEdges := by
      rw [SCSubgraph.mem_outEdges]
      refine ⟨by decide, ?_⟩
      simp [fig5C1, a48]
    have hnn : ∀ a ∈ fig5C1.outEdges, (0 : ℤ) ≤ fig5W2X a.2.2 := fun ⟨u, v, _⟩ _ ↦ by
      change (0 : ℤ) ≤ if fig5W2Mask u v = true then 1 else 0
      by_cases h : fig5W2Mask u v = true <;> simp [h]
    have hle := Finset.single_le_sum hnn h48_out
    have h48_one : fig5W2X a48.2.2 = 1 := rfl
    omega
  have hviol : IsViolatingSCSubgraph fig5Net fig5C2 fig5W2X := by
    rw [isViolatingSCSubgraph_iff]
    refine ⟨by decide, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases a with ⟨u, v, e⟩
      change (if fig5W2Mask u v = true then (1 : ℤ) else 0) = 1
      have ha' : ((u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)) = true := by
        simpa [fig5C2] using ha
      revert u v ha'; decide
    · rw [SCSubgraph.mem_outEdges] at ha
      rcases a with ⟨u, v, e⟩
      change (if fig5W2Mask u v = true then (1 : ℤ) else 0) = 0
      have hadj : fig5Adj u v = true := e.down
      have hu : u ∈ ({5, 6, 7} : Finset (Fin 10)) := ha.1
      have hnot : ¬ ((u == 5 && v == 6) || (u == 6 && v == 7) || (u == 7 && v == 5)) = true :=
        fun h ↦ ha.2 (by simpa [fig5C2] using h)
      revert u v hadj hu hnot; decide
  refine ⟨hcons, hc1_sat, hviol, not_satisfiesTrailElimImp_of_isViolating hviol,
    fun ⟨p, _, hp⟩ ↦ ?_⟩
  have hmem : ∀ a, fig5W2X a.2.2 = 1 ↔ a ∈ p.arrows := fun ⟨u, v, e⟩ ↦ by
    rw [hp]
    simp only [fig5W2, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if fig5W2Mask u v = true then (1 : ℤ) else 0) = 1 ↔ fig5W2Mask u v = true
    by_cases h : fig5W2Mask u v = true <;> simp [h]
  exact not_satisfiesTrailElimImp_of_isViolating hviol
    (satisfiesTrailElimImp_of_trail fig5Net (fun u v _ ↦ by
      change Optimization.IsBinary ((if fig5W2Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig5W2Mask u v = true <;> simp [h]) hmem fig5C2)

private lemma fig5W3_arrows_mem (a : Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :
    a ∈ fig5Trail3.arrows ↔ a ∈ fig5W3 := by
  have hp_pairs : (fig5Trail3.arrows.map fun b ↦ (b.1, b.2.1)) =
      fig5Trail3Verts.zip fig5Trail3Verts.tail := by
    change ((mkFinWalk fig5Adj fig5Trail3Verts _).arrows.map fun b ↦ (b.1, b.2.1)) = _
    exact mkFinWalk_map_pairs fig5Adj fig5Trail3Verts _
  rw [arrow_mem_iff_mem_map_pairs, hp_pairs]
  rcases a with ⟨u, v, e⟩
  simp only [fig5W3, Finset.mem_filter, Finset.mem_univ, true_and]
  revert u v; decide

/-- Iteration 3 trace: `fig5Trail3` is a valid `s`–`t` trail covering `fig5W3`,
`fig5W3X` satisfies `SatisfiesSingleTrailCons` and both elimination cuts `fig5C1`, `fig5C2`, and
`tarjanAuxDigraph` induced on `activeTerminalSet` is strongly connected. -/
theorem fig5_iter3_spec :
    IsTrail fig5Trail3 ∧
    (∀ a, a ∈ fig5Trail3.arrows ↔ a ∈ fig5W3) ∧
    SatisfiesSingleTrailCons fig5Net fig5W3X ∧
    SatisfiesTrailElimImp fig5C1 fig5W3X ∧
    SatisfiesTrailElimImp fig5C2 fig5W3X ∧
    ((tarjanAuxDigraph fig5Net.digraph 0 9 (fig5W3 : Set _)).induce
      (activeTerminalSet fig5Net.digraph 0 9 (fig5W3 : Set _))).IsStronglyConnected := by
  have hp_pairs : (fig5Trail3.arrows.map fun b ↦ (b.1, b.2.1)) =
      fig5Trail3Verts.zip fig5Trail3Verts.tail := by
    change ((mkFinWalk fig5Adj fig5Trail3Verts _).arrows.map fun b ↦ (b.1, b.2.1)) = _
    exact mkFinWalk_map_pairs fig5Adj fig5Trail3Verts _
  have htr : IsTrail fig5Trail3 :=
    isTrail_of_nodup_map_pairs fig5Trail3 (by rw [hp_pairs]; decide)
  have hx_eq : fig5W3X = walkAssignment fig5Trail3 (1 : ℤ) := by
    refine walkAssignment_trail_eq_indicator fig5Trail3 htr fig5W3X ?_ fun u v e ↦ ?_
    · intro u v _
      change Optimization.IsBinary ((if fig5W3Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig5W3Mask u v = true <;> simp [h]
    · rw [fig5W3_arrows_mem]
      simp only [fig5W3, Finset.mem_filter, Finset.mem_univ, true_and]
      change (if fig5W3Mask u v = true then (1 : ℤ) else 0) = 1 ↔ fig5W3Mask u v = true
      by_cases h : fig5W3Mask u v = true <;> simp [h]
  have hcons : SatisfiesSingleTrailCons fig5Net fig5W3X := by
    rw [hx_eq]
    exact single_trail_cons_of_trail fig5Net fig5Trail3 htr
  have hx_bin : ∀ u v (e : fig5Net.digraph.AdjHom u v),
      Optimization.IsBinary ((fig5W3X e : ℤ) : ℝ) := fun u v _ ↦ by
    change Optimization.IsBinary ((if fig5W3Mask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
    by_cases h : fig5W3Mask u v = true <;> simp [h]
  have hx_mem : ∀ a, fig5W3X a.2.2 = 1 ↔ a ∈ fig5Trail3.arrows := fun ⟨u, v, e⟩ ↦ by
    rw [fig5W3_arrows_mem]
    simp only [fig5W3, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if fig5W3Mask u v = true then (1 : ℤ) else 0) = 1 ↔ fig5W3Mask u v = true
    by_cases h : fig5W3Mask u v = true <;> simp [h]
  have hc1 := satisfiesTrailElimImp_of_trail fig5Net hx_bin hx_mem fig5C1
  have hc2 := satisfiesTrailElimImp_of_trail fig5Net hx_bin hx_mem fig5C2
  have hsc := tarjanAux_induce_sc_of_trail fig5Net ⟨⟨0, 2, ⟨rfl⟩⟩⟩ fig5W3 fig5Trail3 htr
    fig5W3_arrows_mem
  exact ⟨htr, fig5W3_arrows_mem, hcons, hc1, hc2, hsc⟩

/-- `fig5Net` admits a 4-FDT containing `fig5Trail3` (weight `1`) alongside three `s`–`t` paths
of weights `(1, 1, 2)`. -/
theorem fig5_hasFDT_4 : HasFDT fig5Net 4 := by
  let t1 := mkFinWalk fig5Adj (u := 0) (v := 9) [0, 2, 3, 4, 8, 9] (by decide)
  let t2 := mkFinWalk fig5Adj (u := 0) (v := 9) [0, 2, 1, 8, 9] (by decide)
  let t3 := mkFinWalk fig5Adj (u := 0) (v := 9) [0, 1, 9] (by decide)
  have ht0 : IsTrail fig5Trail3 := fig5_iter3_spec.1
  have ht1 : IsTrail t1 := isTrail_of_nodup_map_pairs t1 (by rw [mkFinWalk_map_pairs]; decide)
  have ht2 : IsTrail t2 := isTrail_of_nodup_map_pairs t2 (by rw [mkFinWalk_map_pairs]; decide)
  have ht3 : IsTrail t3 := isTrail_of_nodup_map_pairs t3 (by rw [mkFinWalk_map_pairs]; decide)
  let walks : Fin 4 → Σ a b : Fin 10, ArrowWalk (finDigraph fig5Adj).AdjHom a b :=
    ![⟨0, 9, fig5Trail3⟩, ⟨0, 9, t1⟩, ⟨0, 9, t2⟩, ⟨0, 9, t3⟩]
  let weights : Fin 4 → ℕ := ![1, 1, 1, 2]
  have hsum : (∑ i : Fin 4, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig5Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_four]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change walkAssignment (mkFinWalk fig5Adj fig5Trail3Verts _) (1 : ℤ) e +
        walkAssignment t1 (1 : ℤ) e + walkAssignment t2 (1 : ℤ) e +
        walkAssignment t3 (2 : ℤ) e = fig5Net.intFlow e
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk,
      walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fig5Adj u v = true := e.down
    rw [show fig5Net.intFlow e = (fig5Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨4, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig5Net.source = 0 from rfl, show fig5Net.sink = 9 from rfl]
  fin_cases i
  · exact ⟨rfl, rfl, ht0⟩
  · exact ⟨rfl, rfl, ht1⟩
  · exact ⟨rfl, rfl, ht2⟩
  · exact ⟨rfl, rfl, ht3⟩

end Figure5

section Figure6

/-- Natural-number edge indicator `x` of `W₃` in Figure 6. -/
def fig5X3_nat : Assignment fig5Net.digraph.AdjHom ℕ :=
  fun ⦃u v⦄ _ ↦ fig5W3ValNat u v

/-- Evaluation lemma for `fig5X3_nat`. -/
@[simp]
theorem fig5X3_nat_apply (u v : Fin 10) (e : fig5Net.digraph.AdjHom u v) :
    fig5X3_nat e = if fig5W3Mask u v = true then 1 else 0 := by rfl

/-- Blue spanning-tree edge mask `y` shown in Figure 6 left. -/
@[expose] def fig6YMask (u v : Fin 10) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 4) || (u == 4 && v == 5) ||
  (u == 5 && v == 6) || (u == 6 && v == 7) || (u == 3 && v == 8) || (u == 8 && v == 9)

private def fig6YVal (u v : Fin 10) : ℤ := if fig6YMask u v = true then 1 else 0

/-- Spanning-tree indicator assignment `y` in Figure 6. -/
def fig6Y : Assignment fig5Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig6YVal u v

/-- Evaluation lemma for `fig6Y`. -/
@[simp]
theorem fig6Y_apply (u v : Fin 10) (e : fig5Net.digraph.AdjHom u v) :
    fig6Y e = if fig6YMask u v = true then 1 else 0 := by rfl

/-- Pseudo-distances `d` labeled on vertices `{s, a, b, c, d, e, f, g, h, t}` in Figure 6:
note `d_a = 0` because vertex `a = 1` is unselected. -/
@[expose] def fig6D : Fin 10 → ℕ := ![1, 0, 2, 3, 4, 5, 6, 7, 4, 5]

private def fig6PhiVal (u v : Fin 10) : ℤ :=
  fig6YVal u v * ((fig6D v : ℤ) - (fig6D u : ℤ))

/-- Signed difference product `ϕ_{uv} = y_{uv} * (d_v - d_u)` for Figure 6. -/
def fig6Phi : Assignment fig5Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig6PhiVal u v

/-- Evaluation lemma for `fig6Phi`. -/
@[simp]
theorem fig6Phi_apply (u v : Fin 10) (e : fig5Net.digraph.AdjHom u v) :
    fig6Phi e = (if fig6YMask u v = true then 1 else 0) * ((fig6D v : ℤ) - (fig6D u : ℤ)) := by rfl

/-- Figure 6 satisfies `d_a = 0`, raw reachability
`SatisfiesWalkReachRaw`, and the repaired linearized reachability system
`SatisfiesRepairedWalkReachLin` for both `M_in = |E|` and `M_in = fig5Net.totalEdgeFlow`. -/
theorem fig6_reachability_witness :
    fig6D 1 = 0 ∧
    SatisfiesWalkReachRaw fig5Net.digraph 0 9 fig5X3_nat fig6D fig6Y ∧
    SatisfiesRepairedWalkReachLin fig5Net.digraph 0 9
      (Fintype.card (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) : ℤ)
      fig5X3_nat fig6D fig6Y fig6Phi ∧
    SatisfiesRepairedWalkReachLin fig5Net.digraph 0 9
      (fig5Net.totalEdgeFlow : ℤ) fig5X3_nat fig6D fig6Y fig6Phi := by
  have hraw : SatisfiesWalkReachRaw fig5Net.digraph 0 9 fig5X3_nat fig6D fig6Y := by
    rw [satisfiesWalkReachRaw_iff]
    refine ⟨?_, fun v hvs hvt ↦ ?_, rfl, fun v hvs hin0 ↦ ?_, fun u v _ ↦ ?_,
      fun u v _ hy1 ↦ ?_, fun v hvs hin1 ↦ ?_, fun v hvs hin1 ↦ ?_⟩
    · change (∑ v : Fin 10, ∑ _e : fig5Net.digraph.AdjHom 0 v, fig5W3ValInt 0 v) ≤ 1
      rw [sum_finDigraph_out_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      decide
    · change excessAt (fun ⦃a b : Fin 10⦄ (_ : fig5Net.digraph.AdjHom a b) ↦
        fig5W3ValInt a b) v = 0
      rw [excessAt_finDigraph_val fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      have hv : v ≠ 0 ∧ v ≠ 9 := ⟨hvs, hvt⟩
      revert v hv; decide
    · change (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5W3ValNat u v) = 0 at hin0
      rw [sum_finDigraph_in_nat fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)] at hin0
      revert v hvs hin0; decide
    · change Optimization.IsBinary ((if fig6YMask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig6YMask u v = true <;> simp [h]
    · change (if fig6YMask u v = true then (1 : ℤ) else 0) = 1 at hy1
      change 1 ≤ if fig5W3Mask u v = true then 1 else 0
      revert u v hy1; decide
    · change 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5W3ValNat u v at hin1
      change (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6YVal u v) = 1
      rw [sum_finDigraph_in_nat fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)] at hin1
      rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      revert v hvs hin1; decide
    · change 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5W3ValNat u v at hin1
      change 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6PhiVal u v
      rw [sum_finDigraph_in_nat fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)] at hin1
      rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      revert v hvs hin1; decide
  have hraw' := (satisfiesWalkReachRaw_iff _ _ _ _ _ _).mp hraw
  have hd_le : ∀ v : Fin 10, fig6D v ≤ Fintype.card (Fin 10) := fun v ↦ by fin_cases v <;> decide
  have hsigned : ∀ ⦃u v : Fin 10⦄ (e : fig5Net.digraph.AdjHom u v),
      SatisfiesSignedProdLin (Fintype.card (Fin 10) : ℤ) (fig6Y e)
        ((fig6D v : ℤ) - (fig6D u : ℤ)) (fig6Phi e) := by
    intro u v _
    have hdu := hd_le u
    have hdv := hd_le v
    refine (satisfiesSignedProdLin_iff_eq_mul (by omega) (by omega)).mpr ⟨?_, rfl⟩
    change Optimization.IsBinary ((if fig6YMask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
    by_cases h : fig6YMask u v = true <;> simp [h]
  have hlin_mk : ∀ M_in : ℤ, 0 < M_in →
      (∀ v : Fin 10, v ≠ 0 →
        (∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, (fig5X3_nat e : ℤ)) ≤ M_in) →
      SatisfiesRepairedWalkReachLin fig5Net.digraph 0 9 M_in fig5X3_nat fig6D fig6Y fig6Phi := by
    intro M_in hMin hbound
    rw [satisfiesRepairedWalkReachLin_iff]
    refine ⟨hraw'.1, hraw'.2.1, rfl, hd_le, fun v hvs ↦ ?_, hraw'.2.2.2.2.1, fun u v _ ↦ ?_,
      fun v hvs ↦ ?_, fun v hvs ↦ ?_, fun v hvs ↦ ?_, hsigned⟩
    · change (10 : ℤ) * (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v,
        fig5W3ValInt u v) ≥ (fig6D v : ℤ)
      rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
      revert v hvs; decide
    · change (if fig6YMask u v = true then (1 : ℤ) else 0) ≤
        ((if fig5W3Mask u v = true then 1 else 0 : ℕ) : ℤ)
      revert u v; decide
    · by_cases h0 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e) = 0
      · have hphi0 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6PhiVal u v) = 0 := by
          rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
          change (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5W3ValNat u v) = 0 at h0
          rw [sum_finDigraph_in_nat fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)] at h0
          revert v h0; decide
        change (∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, (fig5X3_nat e : ℤ)) ≤
          M_in * ∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, fig6Phi e
        rw [← natCast_sum_in_eq, h0, Nat.cast_zero]
        change 0 ≤ M_in * (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6PhiVal u v)
        rw [hphi0, mul_zero]
      · have h1 : 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e :=
          Nat.pos_of_ne_zero h0
        have hphi1 : (1 : ℤ) ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v,
            fig6Phi _e := hraw'.2.2.2.2.2.2.2 v hvs h1
        exact (hbound v hvs).trans (le_mul_of_one_le_right hMin.le hphi1)
    · by_cases h0 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e) = 0
      · have hy0 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6YVal u v) = 0 := by
          rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
          change (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5W3ValNat u v) = 0 at h0
          rw [sum_finDigraph_in_nat fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)] at h0
          revert v h0; decide
        change (∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, (fig5X3_nat e : ℤ)) ≤
          M_in * ∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, fig6Y e
        rw [← natCast_sum_in_eq, h0, Nat.cast_zero]
        change 0 ≤ M_in * (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6YVal u v)
        rw [hy0, mul_zero]
      · have h1 : 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e :=
          Nat.pos_of_ne_zero h0
        have hy1 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6Y _e) = 1 :=
          hraw'.2.2.2.2.2.2.1 v hvs h1
        rw [hy1, mul_one]
        exact hbound v hvs
    · by_cases h0 : (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e) = 0
      · change (∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig6YVal u v) ≤ 1
        rw [sum_finDigraph_in_int fig5Net.digraph fig5Adj (fun _ _ ↦ Iff.rfl)]
        revert v; decide
      · have h1 : 1 ≤ ∑ u : Fin 10, ∑ _e : fig5Net.digraph.AdjHom u v, fig5X3_nat _e :=
          Nat.pos_of_ne_zero h0
        exact (hraw'.2.2.2.2.2.2.1 v hvs h1).le
  have hle_tot : (Fintype.card (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) : ℤ) ≤
      (fig5Net.totalEdgeFlow : ℤ) := by
    refine Int.ofNat_le.mpr ?_
    rw [fig5Net.totalEdgeFlow_def]
    simpa using Finset.card_nsmul_le_sum (s := Finset.univ)
      (f := fun a : Σ u v : Fin 10, fig5Net.digraph.AdjHom u v ↦ fig5Net.flow a.2.2) 1
      fun a _ ↦ fig5Net.flow_pos a.2.2
  have hcard_pos : (0 : ℤ) < Fintype.card (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) :=
    Int.natCast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, 2, ⟨rfl⟩⟩⟩)
  have hb_card : ∀ v : Fin 10, v ≠ 0 →
      (∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u v, (fig5X3_nat e : ℤ)) ≤
        (Fintype.card (Σ u v : Fin 10, fig5Net.digraph.AdjHom u v) : ℤ) := fun v _ ↦
    sum_in_le_card_edges_of_le_one fig5X3_nat (fun u v _ ↦ by
      change (if fig5W3Mask u v = true then 1 else 0) ≤ 1
      by_cases h : fig5W3Mask u v = true <;> simp [h]) v
  refine ⟨rfl, hraw, hlin_mk _ hcard_pos hb_card,
    hlin_mk _ (lt_of_lt_of_le hcard_pos hle_tot) fun v hvs ↦ (hb_card v hvs).trans hle_tot⟩

end Figure6

section ModelNonVacuityWitnesses

/-- `fig1Net` admits an exact 4-element FDPC. -/
theorem fig1_hasExactFDPC_4 : HasExactFDPC fig1Net 4 := by
  obtain ⟨m, hm, D, hD⟩ := fig1_hasFDPC_4
  have hm4 : m = 4 := by
    by_contra hne
    exact fig1_not_hasFDPC_3 ⟨m, by omega, D, hD⟩
  subst hm4
  exact ⟨D, hD⟩

/-- `fig1Net` admits an exact 3-element FDT. -/
theorem fig1_hasExactFDT_3 : HasExactFDT fig1Net 3 := by
  obtain ⟨m, hm, D, hD⟩ := fig1_hasFDT_3
  have hm3 : m = 3 := by
    by_contra hne
    exact fig1_not_hasFDT_2 ⟨m, by omega, D, hD⟩
  subst hm3
  exact ⟨D, hD⟩

/-- `fig1Net` admits an exact 2-element FDW. -/
theorem fig1_hasExactFDW_2 : HasExactFDW fig1Net 2 := by
  obtain ⟨m, hm, D, hD⟩ := fig1_hasFDW_2
  have hm2 : m = 2 := by
    by_contra hne
    exact fig1_not_hasFDW_1 ⟨m, by omega, D, hD⟩
  subst hm2
  exact ⟨D, hD⟩

/-- Unconditional joint-hypothesis witness for repaired Model 1 (`SatisfiesRepairedModPC`). -/
theorem fig1_repairedModPC_witness :
    ∃ x w pi c d, SatisfiesRepairedModPC fig1Net 4 x w pi c d :=
  (hasFDPC_iff_exists_repairedModPC fig1Net 4).mp fig1_hasFDPC_4

/-- Unconditional joint-hypothesis witness for exact-`k` repaired Model 1
(`SatisfiesExactRepairedModPC`). -/
theorem fig1_exactRepairedModPC_witness :
    ∃ x w pi c d, SatisfiesExactRepairedModPC fig1Net 4 x w pi c d :=
  (hasExactFDPC_iff_exists_exactRepairedModPC ⟨⟨0, 2, ⟨rfl⟩⟩⟩ 4).mp fig1_hasExactFDPC_4

/-- Unconditional joint-hypothesis witness for repaired Model 2 (`SatisfiesRepairedModPT`) and
Algorithm 1 (`algoTrail`). -/
theorem fig1_repairedModPT_witness :
    (∀ Cset, ∃ x w pi beta, SatisfiesRepairedModPT fig1Net 3 Cset x w pi beta) ∧
    algoTrail fig1Net 3 = true :=
  ⟨(hasFDT_iff_forall_repairedModPT fig1Net 3).mp fig1_hasFDT_3,
    (algoTrail_termination_and_correctness fig1Net 3).2.mpr fig1_hasFDT_3⟩

/-- Unconditional joint-hypothesis witness for exact-`k` repaired Model 2
(`SatisfiesExactRepairedModPT`). -/
theorem fig1_exactRepairedModPT_witness :
    ∀ Cset, ∃ x w pi beta, SatisfiesExactRepairedModPT fig1Net 3 Cset x w pi beta :=
  (hasExactFDT_iff_forall_repairedModPT fig1Net ⟨⟨0, 2, ⟨rfl⟩⟩⟩ 3).mp fig1_hasExactFDT_3

/-- Unconditional joint-hypothesis witness for repaired Model 3 (`SatisfiesRepairedModPW`). -/
theorem fig1_repairedModPW_witness :
    ∃ x w d y pi phi, SatisfiesRepairedModPW fig1Net 3 x w d y pi phi :=
  (hasFDT_iff_exists_repairedModPW fig1Net 3).mp fig1_hasFDT_3

/-- Unconditional joint-hypothesis witness for exact-`k` repaired Model 3
(`SatisfiesExactRepairedModPW`). -/
theorem fig1_exactRepairedModPW_witness :
    ∃ x w d y pi phi, SatisfiesExactRepairedModPW fig1Net 3 x w d y pi phi :=
  (hasExactFDT_iff_exists_exactRepairedModPW fig1Net ⟨⟨0, 2, ⟨rfl⟩⟩⟩ 3).mp fig1_hasExactFDT_3

/-- Unconditional joint-hypothesis witness for repaired Model 4 (`SatisfiesRepairedModPWII`). -/
theorem fig1_repairedModPWII_witness :
    ∃ x w d y zeta varphi phi, SatisfiesRepairedModPWII fig1Net 2 x w d y zeta varphi phi :=
  (hasFDW_iff_exists_repairedModPWII fig1Net 2).mp fig1_hasFDW_2

/-- Unconditional joint-hypothesis witness for exact-`k` repaired Model 4
(`SatisfiesExactRepairedModPWII`). -/
theorem fig1_exactRepairedModPWII_witness :
    ∃ x w d y zeta varphi phi,
      SatisfiesExactRepairedModPWII fig1Net 2 x w d y zeta varphi phi :=
  (hasExactFDW_iff_exists_exactRepairedModPWII fig1Net ⟨⟨0, 2, ⟨rfl⟩⟩⟩ 2).mp fig1_hasExactFDW_2

end ModelNonVacuityWitnesses

end Papers.arxiv_2209_00042
