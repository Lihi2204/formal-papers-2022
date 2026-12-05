module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.Defs

/-!
# Concrete Lattice Realizations and Connectivity Counterexamples

Formalizes the three finite-lattice realizations and structural counterexamples illustrating the
difference between pairwise Hopf connectivity, symmetric Borromean triangle connectivity, and
asymmetric $2 \times 2$ chainmail Borromean connectivity:

1. **Figure 2 (`mapping.png`) $16$-site network realization** (Section II, lines 52–60): on a
   $6 \times 6$ square grid, the $16$ occupied sites decompose under Borromean connectivity into a
   $10$-ring cluster (`fig2LargeCluster`), a $3$-ring Borromean triplet (`fig2TripletCluster`),
   and $3$ collinear isolated singlets (`fig2Singlets`) that remain connected in the Hopf graph.
2. **One-site-wide Hopf bridge disconnection witness** (Section III.A, line 183; Figure 4): two
   $2 \times 2$ blocks joined by a $1$-site-wide, $3$-site-long bridge `(2, 0), (3, 0), (4, 0)` on
   a $7 \times 3$ grid form a single connected Hopf component of size $11$, whereas in the
   Borromean graph the central bridge site `(3, 0)` is isolated and the two $5$-site end clusters
   are disconnected.
3. **Symmetric vs. asymmetric $2 \times 2$ chainmail contrast** (Section II, line 158; Figure 1;
   Appendix, line 241): on a fully occupied $2 \times 2$ unit cell, the symmetric Borromean graph
   is complete ($3$-regular), whereas under the asymmetric chainmail rule green `(0, 0)` and red
   `(1, 1)` belong to $8$ allowed triangles and have degree $3$, while blue `(0, 1)` and yellow
   `(1, 0)` belong to $4$ triangles, have degree $2$, and are not adjacent to each other.
4. **Non-Brunnian multi-site isolation and Hopf dimer contrast** (Section I, line 28; Section
   III.B, line 196; Section III.C, line 219): deleting `(1, 1)` from a $6$-site connected
   configuration on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ isolates `(1, 2)` and `(2, 1)` while
   leaving a $3$-clique; on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,3$, an isolated $2$-site
   configuration forms one Hopf dimer of size $2$ with no Borromean edges.

## Main declarations

- `Papers.«arxiv-2206.13571».fig2LargeCluster`, `Papers.«arxiv-2206.13571».fig2TripletCluster`,
  `Papers.«arxiv-2206.13571».fig2Singlets`, `Papers.«arxiv-2206.13571».fig2OccupiedFinset`,
  `Papers.«arxiv-2206.13571».fig2Config`: the $16$-site configuration of Figure 2 (`mapping.png`).
- `Papers.«arxiv-2206.13571».fig2_largeCluster_reachable`,
  `Papers.«arxiv-2206.13571».fig2_tripletCluster_reachable`,
  `Papers.«arxiv-2206.13571».fig2_singlets_isolated`: exact Borromean component decomposition and
  Hopf comparison on `fig2Config`.
- `Papers.«arxiv-2206.13571».bridgeOccupiedFinset`, `Papers.«arxiv-2206.13571».bridgeConfig`,
  `Papers.«arxiv-2206.13571».bridgeConfig_hopf_connected`,
  `Papers.«arxiv-2206.13571».bridgeConfig_borromean_disconnected`: $1$-site-wide bridge
  disconnection witness on $\mathrm{Fin}\,7 \times \mathrm{Fin}\,3$.
- `Papers.«arxiv-2206.13571».full2x2Config`, `Papers.«arxiv-2206.13571».full2x2_borromean_complete`,
  `Papers.«arxiv-2206.13571».full2x2_chainmail_sublattice_triangle_counts`,
  `Papers.«arxiv-2206.13571».full2x2_chainmail_not_adj_blue_yellow`,
  `Papers.«arxiv-2206.13571».full2x2_chainmail_degrees`,
  `Papers.«arxiv-2206.13571».full2x2_not_brunnian`,
  `Papers.«arxiv-2206.13571».fig2_triplet_removal_isolates`: $2 \times 2$ unit-cell contrast.
- `Papers.«arxiv-2206.13571».nonBrunnianBranchFinset`,
  `Papers.«arxiv-2206.13571».nonBrunnianBranchConfig`,
  `Papers.«arxiv-2206.13571».nonBrunnianBranch_connected`,
  `Papers.«arxiv-2206.13571».nonBrunnianBranch_delete_center_splits`,
  `Papers.«arxiv-2206.13571».hopfDimerOccupiedFinset`, `Papers.«arxiv-2206.13571».hopfDimerConfig`,
  `Papers.«arxiv-2206.13571».hopfDimer_component_card`:
  non-Brunnian multi-site isolation and $2$-site Hopf dimer witnesses.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section I (line 28),
  Section II (`Mapping and Computation`, lines 52–60 and line 158), Figure 1
  (`\label{fig:chainmail}`), Figure 2 (`\label{fig:mapping}`), Section III.A (line 183),
  Figure 4 (`\label{fig:perczample}`), Section III.B (line 196), Section III.C (line 219), and
  Appendix (line 241).
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid SimpleGraph

private lemma hopfRectGraph_adj_iff_step {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} :
    (hopfRectGraph ω).Adj u v ↔
      IsUpStep u.1 v.1 ∨ IsDownStep u.1 v.1 ∨ IsLeftStep u.1 v.1 ∨ IsRightStep u.1 v.1 := by
  rw [hopfRectGraph_adj, rectGridGraph_adj_iff_step]

private lemma borromeanRectGraph_adj_iff_coords {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} :
    (borromeanRectGraph ω).Adj u v ↔
      ∃ w : Fin m × Fin n, ω w = true ∧
        IsUnitRightTriangle ((u.1.1 : ℤ), (u.1.2 : ℤ)) ((v.1.1 : ℤ), (v.1.2 : ℤ))
          ((w.1 : ℤ), (w.2 : ℤ)) := by
  simp only [borromeanRectGraph_adj, rectSiteToZ2_apply]

private lemma graph_degree_eq_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u = (Finset.univ.filter fun v ↦ G.Adj u v).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma reachable_step {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hadj : G.Adj u v) (hvw : G.Reachable v w) : G.Reachable u w :=
  hadj.reachable.trans hvw

private lemma borromean_step {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v w : RectOccupiedSite ω}
    (hadj : ∃ z : Fin m × Fin n, ω z = true ∧
      IsUnitRightTriangle ((u.1.1 : ℤ), (u.1.2 : ℤ)) ((v.1.1 : ℤ), (v.1.2 : ℤ))
        ((z.1 : ℤ), (z.2 : ℤ)))
    (hvw : (borromeanRectGraph ω).Reachable v w) :
    (borromeanRectGraph ω).Reachable u w :=
  (borromeanRectGraph_adj_iff_coords.mpr hadj).reachable.trans hvw

private lemma connectedComponent_supp_eq_of_closed {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u₀ : V} (hu₀ : u₀ ∈ S)
    (hreach : ∀ u ∈ S, G.Reachable u u₀)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    (G.connectedComponentMk u₀).supp = S := by
  ext u
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hr ↦ ?_, fun hu ↦ hreach u hu⟩
  rcases hr.symm with ⟨w⟩
  suffices hwalk : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S from hwalk w hu₀
  intro x y w
  induction w with
  | nil => exact id
  | @cons a b c hadj _ ih => exact fun ha ↦ ih (hclosed a ha b hadj)

private lemma natCard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    Nat.card {x : α | p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

/-! ### 1. Figure 2 (`mapping.png`) 16-Site Network Realization -/

/-- The $10$-site Borromean cluster in the upper-left and middle-left region of Figure 2
(`mapping.png`, Section II, lines 52–60) on $\mathrm{Fin}\,6 \times \mathrm{Fin}\,6$. -/
@[expose] def fig2LargeCluster : Finset (Fin 6 × Fin 6) :=
  {(0, 5), (0, 4), (0, 3), (0, 2), (1, 4), (1, 2), (2, 4), (2, 3), (2, 2), (2, 1)}

/-- The $3$-site Borromean triplet in the upper-right region of Figure 2 (`mapping.png`,
Section II, lines 52–60) on $\mathrm{Fin}\,6 \times \mathrm{Fin}\,6$. -/
@[expose] def fig2TripletCluster : Finset (Fin 6 × Fin 6) :=
  {(4, 5), (4, 4), (5, 4)}

/-- The $3$ collinear unlinked singlets in the lower-right region of Figure 2 (`mapping.png`,
Section II, lines 52–60) on $\mathrm{Fin}\,6 \times \mathrm{Fin}\,6$. -/
@[expose] def fig2Singlets : Finset (Fin 6 × Fin 6) :=
  {(4, 2), (4, 1), (4, 0)}

/-- All $16$ occupied lattice sites of Figure 2 (`mapping.png`, Section II, lines 52–60). -/
@[expose] def fig2OccupiedFinset : Finset (Fin 6 × Fin 6) :=
  fig2LargeCluster ∪ fig2TripletCluster ∪ fig2Singlets

/-- Boolean site-occupation configuration for Figure 2 (`mapping.png`) on
$\mathrm{Fin}\,6 \times \mathrm{Fin}\,6$. -/
@[expose] def fig2Config (u : Fin 6 × Fin 6) : Bool :=
  decide (u ∈ fig2OccupiedFinset)

/-- Coordinate evaluation of `fig2Config`. -/
@[simp, grind =] lemma fig2Config_apply (u : Fin 6 × Fin 6) :
    fig2Config u = decide (u ∈ fig2OccupiedFinset) :=
  rfl

/-- The large Borromean cluster in Figure 2 has $10$ sites (Section II, line 60). -/
theorem card_fig2LargeCluster : fig2LargeCluster.card = 10 := by
  decide

/-- The Borromean triplet in Figure 2 has $3$ sites (Section II, line 60). -/
theorem card_fig2TripletCluster : fig2TripletCluster.card = 3 := by
  decide

/-- The collinear unlinked column in Figure 2 has $3$ sites (Section II, line 60). -/
theorem card_fig2Singlets : fig2Singlets.card = 3 := by
  decide

/-- Figure 2 contains $16$ occupied sites in total (Section II, lines 52–60). -/
theorem card_fig2OccupiedFinset : fig2OccupiedFinset.card = 16 := by
  decide

/-- The three geometric groups of Figure 2 are pairwise disjoint. -/
theorem fig2_clusters_disjoint :
    Disjoint fig2LargeCluster fig2TripletCluster ∧
      Disjoint fig2LargeCluster fig2Singlets ∧
      Disjoint fig2TripletCluster fig2Singlets := by
  decide

private lemma fig2_borr_adj_03_04 :
    (borromeanRectGraph fig2Config).Adj ⟨(0, 3), by decide⟩ ⟨(0, 4), by decide⟩ := by
  rw [borromeanRectGraph_adj_iff_coords]; decide

private lemma fig2_borr_adj_14_04 :
    (borromeanRectGraph fig2Config).Adj ⟨(1, 4), by decide⟩ ⟨(0, 4), by decide⟩ := by
  rw [borromeanRectGraph_adj_iff_coords]; decide

private lemma fig2_borr_adj_12_03 :
    (borromeanRectGraph fig2Config).Adj ⟨(1, 2), by decide⟩ ⟨(0, 3), by decide⟩ := by
  rw [borromeanRectGraph_adj_iff_coords]; decide

private lemma fig2_largeCluster_reachable_hub (u : RectOccupiedSite fig2Config)
    (hu : u.1 ∈ fig2LargeCluster) :
    (borromeanRectGraph fig2Config).Reachable u ⟨(0, 4), by decide⟩ := by
  rcases u with ⟨u, hocc⟩
  fin_cases hu
  · exact borromean_step (by decide +revert) (Reachable.refl _)
  · exact Reachable.refl _
  · exact fig2_borr_adj_03_04.reachable
  · exact borromean_step (by decide +revert) fig2_borr_adj_03_04.reachable
  · exact fig2_borr_adj_14_04.reachable
  · exact reachable_step fig2_borr_adj_12_03 fig2_borr_adj_03_04.reachable
  · exact borromean_step (by decide +revert) fig2_borr_adj_14_04.reachable
  · exact borromean_step (by decide +revert) fig2_borr_adj_14_04.reachable
  · exact borromean_step (by decide +revert)
      (reachable_step fig2_borr_adj_12_03 fig2_borr_adj_03_04.reachable)
  · exact borromean_step (by decide +revert)
      (reachable_step fig2_borr_adj_12_03 fig2_borr_adj_03_04.reachable)

/-- Every pair of occupied sites in `fig2LargeCluster` is reachable in
`borromeanRectGraph fig2Config` (Figure 2, Section II, lines 52–60). -/
theorem fig2_largeCluster_reachable :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2LargeCluster → v.1 ∈ fig2LargeCluster →
        (borromeanRectGraph fig2Config).Reachable u v := by
  intro u v hu hv
  exact (fig2_largeCluster_reachable_hub u hu).trans (fig2_largeCluster_reachable_hub v hv).symm

/-- No site in `fig2LargeCluster` shares a Borromean edge with any occupied site outside
`fig2LargeCluster` (Figure 2, Section II, lines 52–60). -/
theorem fig2_largeCluster_no_external_adj :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2LargeCluster → v.1 ∉ fig2LargeCluster →
        ¬(borromeanRectGraph fig2Config).Adj u v := by
  intro u v hu hv
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

private lemma fig2_largeCluster_supp :
    ((borromeanRectGraph fig2Config).connectedComponentMk ⟨(0, 4), by decide⟩).supp =
      {u : RectOccupiedSite fig2Config | u.1 ∈ fig2LargeCluster} := by
  apply connectedComponent_supp_eq_of_closed (by decide)
  · exact fig2_largeCluster_reachable_hub
  · exact fun u hu v hadj ↦ by_contra fun hv ↦ fig2_largeCluster_no_external_adj u v hu hv hadj

/-- The connected component of `(0, 4)` in `borromeanRectGraph fig2Config` has lattice support
equal to `fig2LargeCluster` (Figure 2, Section II, lines 52–60). -/
theorem fig2_largeCluster_supp_image :
    Subtype.val ''
        ((borromeanRectGraph fig2Config).connectedComponentMk ⟨(0, 4), by decide⟩).supp =
      (fig2LargeCluster : Set (Fin 6 × Fin 6)) := by
  rw [fig2_largeCluster_supp]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨?_, fun hz ↦ ⟨⟨z, by decide +revert⟩, hz, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact hu

/-- The connected component of `(0, 4)` in `borromeanRectGraph fig2Config` has cardinality $10$
(Figure 2, Section II, line 60). -/
theorem fig2_largeCluster_component_card :
    Nat.card
        (((borromeanRectGraph fig2Config).connectedComponentMk ⟨(0, 4), by decide⟩).supp) =
      10 := by
  rw [fig2_largeCluster_supp, natCard_setOf_eq_card_filter]
  decide

/-- The three sites `(4, 5)`, `(4, 4)`, and `(5, 4)` in `fig2TripletCluster` are pairwise
adjacent in `borromeanRectGraph fig2Config` (Figure 2, Section II, lines 52–60). -/
theorem fig2_tripletCluster_pairwise_adj :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2TripletCluster → v.1 ∈ fig2TripletCluster → u ≠ v →
        (borromeanRectGraph fig2Config).Adj u v := by
  intro u v hu hv hne
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

/-- Every pair of occupied sites in `fig2TripletCluster` is reachable in
`borromeanRectGraph fig2Config` (Figure 2, Section II, lines 52–60). -/
theorem fig2_tripletCluster_reachable :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2TripletCluster → v.1 ∈ fig2TripletCluster →
        (borromeanRectGraph fig2Config).Reachable u v := by
  intro u v hu hv
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact (fig2_tripletCluster_pairwise_adj u v hu hv huv).reachable

/-- No site in `fig2TripletCluster` shares a Borromean edge with any occupied site outside
`fig2TripletCluster` (Figure 2, Section II, lines 52–60). -/
theorem fig2_tripletCluster_no_external_adj :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2TripletCluster → v.1 ∉ fig2TripletCluster →
        ¬(borromeanRectGraph fig2Config).Adj u v := by
  intro u v hu hv
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

private lemma fig2_tripletCluster_supp :
    ((borromeanRectGraph fig2Config).connectedComponentMk ⟨(4, 4), by decide⟩).supp =
      {u : RectOccupiedSite fig2Config | u.1 ∈ fig2TripletCluster} := by
  apply connectedComponent_supp_eq_of_closed (by decide)
  · exact fun u hu ↦ fig2_tripletCluster_reachable u ⟨(4, 4), by decide⟩ hu (by decide)
  · exact fun u hu v hadj ↦ by_contra fun hv ↦ fig2_tripletCluster_no_external_adj u v hu hv hadj

/-- The connected component of `(4, 4)` in `borromeanRectGraph fig2Config` has lattice support
equal to `fig2TripletCluster` (Figure 2, Section II, line 60). -/
theorem fig2_tripletCluster_supp_image :
    Subtype.val ''
        ((borromeanRectGraph fig2Config).connectedComponentMk ⟨(4, 4), by decide⟩).supp =
      (fig2TripletCluster : Set (Fin 6 × Fin 6)) := by
  rw [fig2_tripletCluster_supp]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨?_, fun hz ↦ ⟨⟨z, by decide +revert⟩, hz, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact hu

/-- The connected component of the Borromean triplet in `borromeanRectGraph fig2Config` has
cardinality $3$ (Figure 2, Section II, line 60). -/
theorem fig2_tripletCluster_component_card :
    Nat.card
        (((borromeanRectGraph fig2Config).connectedComponentMk ⟨(4, 4), by decide⟩).supp) =
      3 := by
  rw [fig2_tripletCluster_supp, natCard_setOf_eq_card_filter]
  decide

/-- Each of the three collinear sites `(4, 2)`, `(4, 1)`, and `(4, 0)` in `fig2Singlets` is
isolated in `borromeanRectGraph fig2Config` (Figure 2, Section II, line 60). -/
theorem fig2_singlets_isolated :
    ∀ s ∈ fig2Singlets, ∀ hs : fig2Config s = true, ∀ v : RectOccupiedSite fig2Config,
      ¬(borromeanRectGraph fig2Config).Adj ⟨s, hs⟩ v := by
  intro s hs_mem hs v
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

/-- In `borromeanRectGraph fig2Config`, each singlet in `fig2Singlets` forms a connected component
of cardinality $1$ (Figure 2, Section II, line 60). -/
theorem fig2_singlets_component_card :
    ∀ s ∈ fig2Singlets, ∀ hs : fig2Config s = true,
      Nat.card (((borromeanRectGraph fig2Config).connectedComponentMk ⟨s, hs⟩).supp) = 1 := by
  intro s hs_mem hs
  have hsupp :
      ((borromeanRectGraph fig2Config).connectedComponentMk ⟨s, hs⟩).supp = {⟨s, hs⟩} := by
    apply connectedComponent_supp_eq_of_closed (Set.mem_singleton _)
    · intro u hu
      rw [Set.mem_singleton_iff.mp hu]
    · intro u hu v hadj
      rw [Set.mem_singleton_iff.mp hu] at hadj
      exact absurd hadj (fig2_singlets_isolated s hs_mem hs v)
  rw [hsupp]
  exact Nat.card_unique

/-- In the pairwise Hopf graph `hopfRectGraph fig2Config`, `(4, 2)` is adjacent to `(4, 1)`. -/
theorem fig2_singlets_hopf_adj_top :
    (hopfRectGraph fig2Config).Adj ⟨(4, 2), by decide⟩ ⟨(4, 1), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]
  decide

/-- In the pairwise Hopf graph `hopfRectGraph fig2Config`, `(4, 1)` is adjacent to `(4, 0)`. -/
theorem fig2_singlets_hopf_adj_bottom :
    (hopfRectGraph fig2Config).Adj ⟨(4, 1), by decide⟩ ⟨(4, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]
  decide

/-- In the pairwise Hopf graph `hopfRectGraph fig2Config`, all three collinear sites in
`fig2Singlets` belong to the same connected component. -/
theorem fig2_singlets_hopf_reachable :
    ∀ u v : RectOccupiedSite fig2Config,
      u.1 ∈ fig2Singlets → v.1 ∈ fig2Singlets →
        (hopfRectGraph fig2Config).Reachable u v := by
  have hhub : ∀ u : RectOccupiedSite fig2Config,
      u.1 ∈ fig2Singlets → (hopfRectGraph fig2Config).Reachable u ⟨(4, 1), by decide⟩ := by
    rintro ⟨u, hocc⟩ hu
    fin_cases hu
    · exact fig2_singlets_hopf_adj_top.reachable
    · exact Reachable.refl _
    · exact fig2_singlets_hopf_adj_bottom.symm.reachable
  intro u v hu hv
  exact (hhub u hu).trans (hhub v hv).symm

/-! ### 2. Concrete 1-Site-Wide Hopf Bridge Disconnection Witness -/

/-- Left $2 \times 2$ block `{(0, 0), (1, 0), (0, 1), (1, 1)}` of the $7 \times 3$ bridge witness
(Section III.A, line 183; Figure 4). -/
@[expose] def bridgeLeftBlock : Finset (Fin 7 × Fin 3) :=
  {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- Right $2 \times 2$ block `{(5, 0), (6, 0), (5, 1), (6, 1)}` of the $7 \times 3$ bridge witness
(Section III.A, line 183; Figure 4). -/
@[expose] def bridgeRightBlock : Finset (Fin 7 × Fin 3) :=
  {(5, 0), (6, 0), (5, 1), (6, 1)}

/-- Eleven-site configuration on $\mathrm{Fin}\,7 \times \mathrm{Fin}\,3$ consisting of two
$2 \times 2$ blocks joined by a $1$-site-wide, $3$-site-long bridge `(2, 0), (3, 0), (4, 0)`
(Section III.A, line 183; Figure 4). -/
@[expose] def bridgeOccupiedFinset : Finset (Fin 7 × Fin 3) :=
  bridgeLeftBlock ∪ {(2, 0), (3, 0), (4, 0)} ∪ bridgeRightBlock

/-- Left Borromean component `{(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)}` of `bridgeConfig`. -/
@[expose] def bridgeLeftBorrCluster : Finset (Fin 7 × Fin 3) :=
  bridgeLeftBlock ∪ {(2, 0)}

/-- Right Borromean component `{(4, 0), (5, 0), (6, 0), (5, 1), (6, 1)}` of `bridgeConfig`. -/
@[expose] def bridgeRightBorrCluster : Finset (Fin 7 × Fin 3) :=
  {(4, 0)} ∪ bridgeRightBlock

/-- Boolean site-occupation configuration for the $1$-site-wide Hopf bridge witness on
$\mathrm{Fin}\,7 \times \mathrm{Fin}\,3$. -/
@[expose] def bridgeConfig (u : Fin 7 × Fin 3) : Bool :=
  decide (u ∈ bridgeOccupiedFinset)

/-- Coordinate evaluation of `bridgeConfig`. -/
@[simp, grind =] lemma bridgeConfig_apply (u : Fin 7 × Fin 3) :
    bridgeConfig u = decide (u ∈ bridgeOccupiedFinset) :=
  rfl

/-- The bridge configuration occupies $11$ sites on $\mathrm{Fin}\,7 \times \mathrm{Fin}\,3$. -/
theorem card_bridgeOccupiedFinset : bridgeOccupiedFinset.card = 11 := by
  decide

private lemma bridge_hopf_adj_20_30 :
    (hopfRectGraph bridgeConfig).Adj ⟨(2, 0), by decide⟩ ⟨(3, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridge_hopf_adj_10_20 :
    (hopfRectGraph bridgeConfig).Adj ⟨(1, 0), by decide⟩ ⟨(2, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridge_hopf_adj_00_10 :
    (hopfRectGraph bridgeConfig).Adj ⟨(0, 0), by decide⟩ ⟨(1, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridge_hopf_adj_40_30 :
    (hopfRectGraph bridgeConfig).Adj ⟨(4, 0), by decide⟩ ⟨(3, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridge_hopf_adj_50_40 :
    (hopfRectGraph bridgeConfig).Adj ⟨(5, 0), by decide⟩ ⟨(4, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridge_hopf_adj_60_50 :
    (hopfRectGraph bridgeConfig).Adj ⟨(6, 0), by decide⟩ ⟨(5, 0), by decide⟩ := by
  rw [hopfRectGraph_adj_iff_step]; decide

private lemma bridgeConfig_hopf_reachable_center (u : RectOccupiedSite bridgeConfig) :
    (hopfRectGraph bridgeConfig).Reachable u ⟨(3, 0), by decide⟩ := by
  rcases u with ⟨u, hocc⟩
  have hmem : u ∈ bridgeOccupiedFinset := of_decide_eq_true hocc
  fin_cases hmem
  · exact reachable_step bridge_hopf_adj_00_10
      (reachable_step bridge_hopf_adj_10_20 bridge_hopf_adj_20_30.reachable)
  · exact reachable_step bridge_hopf_adj_10_20 bridge_hopf_adj_20_30.reachable
  · refine reachable_step ?_ (reachable_step bridge_hopf_adj_00_10
      (reachable_step bridge_hopf_adj_10_20 bridge_hopf_adj_20_30.reachable))
    rw [hopfRectGraph_adj_iff_step]; decide +revert
  · refine reachable_step ?_
      (reachable_step bridge_hopf_adj_10_20 bridge_hopf_adj_20_30.reachable)
    rw [hopfRectGraph_adj_iff_step]; decide +revert
  · exact bridge_hopf_adj_20_30.reachable
  · exact Reachable.refl _
  · exact bridge_hopf_adj_40_30.reachable
  · exact reachable_step bridge_hopf_adj_50_40 bridge_hopf_adj_40_30.reachable
  · exact reachable_step bridge_hopf_adj_60_50
      (reachable_step bridge_hopf_adj_50_40 bridge_hopf_adj_40_30.reachable)
  · refine reachable_step ?_
      (reachable_step bridge_hopf_adj_50_40 bridge_hopf_adj_40_30.reachable)
    rw [hopfRectGraph_adj_iff_step]; decide +revert
  · refine reachable_step ?_ (reachable_step bridge_hopf_adj_60_50
      (reachable_step bridge_hopf_adj_50_40 bridge_hopf_adj_40_30.reachable))
    rw [hopfRectGraph_adj_iff_step]; decide +revert

/-- Under pairwise Hopf connectivity, all $11$ occupied sites of `bridgeConfig` form a single
connected component (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_hopf_connected : (hopfRectGraph bridgeConfig).Connected where
  preconnected u v :=
    (bridgeConfig_hopf_reachable_center u).trans (bridgeConfig_hopf_reachable_center v).symm
  nonempty := ⟨⟨(3, 0), by decide⟩⟩

/-- In `borromeanRectGraph bridgeConfig`, the central bridge site `(3, 0)` has no neighbors
(Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_bridge_isolated :
    ∀ v : RectOccupiedSite bridgeConfig,
      ¬(borromeanRectGraph bridgeConfig).Adj ⟨(3, 0), by decide⟩ v := by
  intro v
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

/-- No occupied site in `bridgeLeftBorrCluster` shares a Borromean edge with any occupied site
outside `bridgeLeftBorrCluster` (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_leftCluster_no_external_adj :
    ∀ u v : RectOccupiedSite bridgeConfig,
      u.1 ∈ bridgeLeftBorrCluster → v.1 ∉ bridgeLeftBorrCluster →
        ¬(borromeanRectGraph bridgeConfig).Adj u v := by
  rintro ⟨u, hu_occ⟩ v hu hv
  rw [borromeanRectGraph_adj_iff_coords]
  fin_cases hu <;> decide +revert

/-- No occupied site in `bridgeRightBorrCluster` shares a Borromean edge with any occupied site
outside `bridgeRightBorrCluster` (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_rightCluster_no_external_adj :
    ∀ u v : RectOccupiedSite bridgeConfig,
      u.1 ∈ bridgeRightBorrCluster → v.1 ∉ bridgeRightBorrCluster →
        ¬(borromeanRectGraph bridgeConfig).Adj u v := by
  rintro ⟨u, hu_occ⟩ v hu hv
  rw [borromeanRectGraph_adj_iff_coords]
  fin_cases hu <;> decide +revert

private lemma bridgeConfig_leftCluster_reachable_hub (u : RectOccupiedSite bridgeConfig)
    (hu : u.1 ∈ bridgeLeftBorrCluster) :
    (borromeanRectGraph bridgeConfig).Reachable u ⟨(1, 0), by decide⟩ := by
  rcases u with ⟨u, hocc⟩
  fin_cases hu <;>
    first | exact Reachable.refl _ | exact borromean_step (by decide +revert) (Reachable.refl _)

private lemma bridgeConfig_rightCluster_reachable_hub (u : RectOccupiedSite bridgeConfig)
    (hu : u.1 ∈ bridgeRightBorrCluster) :
    (borromeanRectGraph bridgeConfig).Reachable u ⟨(5, 0), by decide⟩ := by
  rcases u with ⟨u, hocc⟩
  fin_cases hu <;>
    first | exact Reachable.refl _ | exact borromean_step (by decide +revert) (Reachable.refl _)

private lemma bridgeConfig_leftCluster_supp :
    ((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(1, 0), by decide⟩).supp =
      {u : RectOccupiedSite bridgeConfig | u.1 ∈ bridgeLeftBorrCluster} := by
  apply connectedComponent_supp_eq_of_closed (by decide)
  · exact bridgeConfig_leftCluster_reachable_hub
  · exact fun u hu v hadj ↦
      by_contra fun hv ↦ bridgeConfig_leftCluster_no_external_adj u v hu hv hadj

private lemma bridgeConfig_rightCluster_supp :
    ((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(5, 0), by decide⟩).supp =
      {u : RectOccupiedSite bridgeConfig | u.1 ∈ bridgeRightBorrCluster} := by
  apply connectedComponent_supp_eq_of_closed (by decide)
  · exact bridgeConfig_rightCluster_reachable_hub
  · exact fun u hu v hadj ↦
      by_contra fun hv ↦ bridgeConfig_rightCluster_no_external_adj u v hu hv hadj

/-- The left and right Borromean components of `bridgeConfig` each have cardinality $5$, while
the central bridge site `(3, 0)` has cardinality $1$ (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_component_cards :
    Nat.card
        (((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(1, 0), by decide⟩).supp) =
      5 ∧
    Nat.card
        (((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(5, 0), by decide⟩).supp) =
      5 ∧
    Nat.card
        (((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(3, 0), by decide⟩).supp) =
      1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bridgeConfig_leftCluster_supp, natCard_setOf_eq_card_filter]
    decide
  · rw [bridgeConfig_rightCluster_supp, natCard_setOf_eq_card_filter]
    decide
  · have hsupp :
        ((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(3, 0), by decide⟩).supp =
          {⟨(3, 0), by decide⟩} := by
      apply connectedComponent_supp_eq_of_closed (Set.mem_singleton _)
      · intro u hu
        rw [Set.mem_singleton_iff.mp hu]
      · intro u hu v hadj
        rw [Set.mem_singleton_iff.mp hu] at hadj
        exact absurd hadj (bridgeConfig_bridge_isolated v)
    rw [hsupp]
    exact Nat.card_unique

/-- Under Borromean connectivity, `(0, 0)` and `(5, 0)` are not reachable across the $1$-site-wide
bridge (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_borromean_not_reachable :
    ¬(borromeanRectGraph bridgeConfig).Reachable ⟨(0, 0), by decide⟩ ⟨(5, 0), by decide⟩ := by
  intro hr
  have h01 :
      (borromeanRectGraph bridgeConfig).Reachable ⟨(0, 0), by decide⟩ ⟨(1, 0), by decide⟩ :=
    bridgeConfig_leftCluster_reachable_hub ⟨(0, 0), by decide⟩ (by decide)
  have hmem :
      (⟨(5, 0), by decide⟩ : RectOccupiedSite bridgeConfig) ∈
        ((borromeanRectGraph bridgeConfig).connectedComponentMk ⟨(1, 0), by decide⟩).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hr.symm.trans h01
  rw [bridgeConfig_leftCluster_supp] at hmem
  revert hmem
  decide

/-- `borromeanRectGraph bridgeConfig` is disconnected, demonstrating that a $1$-site-wide Hopf
bridge severs Borromean percolation (Section III.A, line 183; Figure 4). -/
theorem bridgeConfig_borromean_disconnected : ¬(borromeanRectGraph bridgeConfig).Connected := by
  intro hconn
  exact bridgeConfig_borromean_not_reachable (hconn ⟨(0, 0), by decide⟩ ⟨(5, 0), by decide⟩)

/-! ### 3. Concrete $2 \times 2$ Chainmail vs. Symmetric Borromean Contrast -/

/-- All $4$ sites of the $2 \times 2$ unit cell $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$
(Section II, line 158; Figure 1; Appendix, line 241). -/
@[expose] def full2x2OccupiedFinset : Finset (Fin 2 × Fin 2) :=
  Finset.univ

/-- Fully occupied $2 \times 2$ unit cell on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$
(Section II, line 158; Figure 1; Appendix, line 241). -/
@[expose] def full2x2Config (u : Fin 2 × Fin 2) : Bool :=
  decide (u ∈ full2x2OccupiedFinset)

/-- Every site of $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ is occupied in `full2x2Config`. -/
@[simp, grind =] lemma full2x2Config_apply (u : Fin 2 × Fin 2) :
    full2x2Config u = true := by
  decide +revert

/-- On the fully occupied $2 \times 2$ unit cell, the symmetric Borromean graph is complete: any
two distinct sites share an edge (Section II, line 158). -/
theorem full2x2_borromean_complete :
    ∀ u v : RectOccupiedSite full2x2Config,
      u ≠ v → (borromeanRectGraph full2x2Config).Adj u v := by
  intro u v hne
  rw [borromeanRectGraph_adj_iff_coords]
  decide +revert

/-- Every vertex in `borromeanRectGraph full2x2Config` has degree $3$ (Section II, line 158). -/
theorem full2x2_borromean_degree :
    ∀ u : RectOccupiedSite full2x2Config,
      (borromeanRectGraph full2x2Config).degree u = 3 := by
  intro u
  rw [graph_degree_eq_card_filter]
  simp only [borromeanRectGraph_adj_iff_coords]
  decide +revert

/-- On any rectangular grid configuration $\omega$, the asymmetric $2 \times 2$ chainmail graph is
a spanning subgraph of the symmetric Borromean graph (Section II, line 158). -/
theorem chainmailRectGraph_le_borromeanRectGraph {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    chainmailRectGraph ω ≤ borromeanRectGraph ω := by
  intro u v hadj
  rw [chainmailRectGraph_adj] at hadj
  rw [borromeanRectGraph_adj]
  rcases hadj with ⟨w, hw, htri⟩
  exact ⟨w, hw, htri.isUnitRightTriangle⟩

/-- Sublattice triangle-count asymmetry on the four corners `(0, 0)`, `(0, 1)`, `(1, 0)`, and
`(1, 1)` of the $2 \times 2$ chainmail unit cell: green `(0, 0)` and red `(1, 1)` belong to $8$
allowed chainmail triangles each, whereas blue `(0, 1)` and yellow `(1, 0)` belong to $4$ each
(Section II, line 158; Figure 1; Appendix, line 241). -/
theorem full2x2_chainmail_sublattice_triangle_counts :
    ((trianglesContaining (0, 0)).filter isChainmailTriangleSet).card = 8 ∧
      ((trianglesContaining (0, 1)).filter isChainmailTriangleSet).card = 4 ∧
      ((trianglesContaining (1, 0)).filter isChainmailTriangleSet).card = 4 ∧
      ((trianglesContaining (1, 1)).filter isChainmailTriangleSet).card = 8 := by
  simp only [card_chainmailTrianglesContaining, isGreenOrRed_iff_even_sum]
  decide

/-- On the fully occupied $2 \times 2$ unit cell under the asymmetric chainmail rule, blue
`(0, 1)` and yellow `(1, 0)` are not adjacent (Section II, line 158; Figure 1; Appendix,
line 241). -/
theorem full2x2_chainmail_not_adj_blue_yellow :
    ¬(chainmailRectGraph full2x2Config).Adj ⟨(0, 1), by decide⟩ ⟨(1, 0), by decide⟩ := by
  rw [chainmailRectGraph_adj]
  rintro ⟨⟨wx, wy⟩, _, htri⟩
  rw [isChainmailTriangle_def] at htri
  rcases htri with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hng⟩⟩
  · rw [isRightAngleCorner_iff_coords] at h; simp only [rectSiteToZ2_apply] at h; omega
  · rw [isRightAngleCorner_iff_coords] at h; simp only [rectSiteToZ2_apply] at h; omega
  · rw [isRightAngleCorner_iff_coords] at h; rw [isGreenOrRed_iff_even_sum] at hng
    simp only [rectSiteToZ2_apply] at h hng
    fin_cases wx <;> fin_cases wy <;> simp at h hng

private lemma full2x2_chainmail_adj_iff (u v : RectOccupiedSite full2x2Config) :
    (chainmailRectGraph full2x2Config).Adj u v ↔
      u ≠ v ∧ ¬(u.1 = (0, 1) ∧ v.1 = (1, 0)) ∧ ¬(u.1 = (1, 0) ∧ v.1 = (0, 1)) := by
  have h01 : IsChainmailTriangle (0, 1) (0, 0) (1, 1) := by
    rw [isChainmailTriangle_def, isUnitRightTriangle_def]; refine ⟨Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [isRightAngleCorner_iff_coords, isGreenOrRed_iff_even_sum]
  have h10 : IsChainmailTriangle (1, 0) (0, 0) (1, 1) := by
    rw [isChainmailTriangle_def, isUnitRightTriangle_def]; refine ⟨Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [isRightAngleCorner_iff_coords, isGreenOrRed_iff_even_sum]
  refine ⟨fun hadj ↦ ⟨hadj.ne, fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩, fun ⟨hne, h1, h2⟩ ↦ ?_⟩
  · rw [(Subtype.ext hu : u = ⟨(0, 1), by decide⟩),
      (Subtype.ext hv : v = ⟨(1, 0), by decide⟩)] at hadj
    exact full2x2_chainmail_not_adj_blue_yellow hadj
  · rw [(Subtype.ext hu : u = ⟨(1, 0), by decide⟩),
      (Subtype.ext hv : v = ⟨(0, 1), by decide⟩)] at hadj
    exact full2x2_chainmail_not_adj_blue_yellow hadj.symm
  · rw [chainmailRectGraph_adj]; rcases u with ⟨⟨ux, uy⟩, _⟩; rcases v with ⟨⟨vx, vy⟩, _⟩
    simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hne h1 h2
    fin_cases ux <;> fin_cases uy <;> fin_cases vx <;> fin_cases vy <;>
      simp only [rectSiteToZ2_apply]
    all_goals
      first
      | (exfalso; simp_all; done) | exact ⟨(1, 1), rfl, by simpa using h01.symm₁₂⟩
      | exact ⟨(1, 1), rfl, by simpa using h10.symm₁₂⟩
      | exact ⟨(0, 1), rfl, by simpa using h01.symm₁₂.symm₂₃⟩
      | exact ⟨(1, 1), rfl, by simpa using h01⟩ | exact ⟨(0, 0), rfl, by simpa using h01.symm₂₃⟩
      | exact ⟨(1, 1), rfl, by simpa using h10⟩ | exact ⟨(0, 0), rfl, by simpa using h10.symm₂₃⟩
      | exact ⟨(0, 1), rfl, by simpa using h01.symm₁₃⟩
      | exact ⟨(0, 0), rfl, by simpa using h01.symm₁₃.symm₂₃⟩
      | exact ⟨(0, 0), rfl, by simpa using h10.symm₁₃.symm₂₃⟩

/-- On the fully occupied $2 \times 2$ unit cell under the asymmetric chainmail rule, green
`(0, 0)` and red `(1, 1)` have degree $3$, whereas blue `(0, 1)` and yellow `(1, 0)` have
degree $2$ (Section II, line 158; Figure 1; Appendix, line 241). -/
theorem full2x2_chainmail_degrees :
    (chainmailRectGraph full2x2Config).degree ⟨(0, 0), by decide⟩ = 3 ∧
      (chainmailRectGraph full2x2Config).degree ⟨(1, 1), by decide⟩ = 3 ∧
      (chainmailRectGraph full2x2Config).degree ⟨(0, 1), by decide⟩ = 2 ∧
      (chainmailRectGraph full2x2Config).degree ⟨(1, 0), by decide⟩ = 2 := by
  have hdeg : ∀ u : RectOccupiedSite full2x2Config,
      (chainmailRectGraph full2x2Config).degree u = (Finset.univ.filter fun v ↦
        u ≠ v ∧ ¬(u.1 = (0, 1) ∧ v.1 = (1, 0)) ∧ ¬(u.1 = (1, 0) ∧ v.1 = (0, 1))).card := by
    intro u; rw [graph_degree_eq_card_filter]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, full2x2_chainmail_adj_iff]
  simp only [hdeg]; decide

/-- Removing any single site $s$ from the fully occupied $2 \times 2$ unit cell leaves a
connected $3$-clique in `borromeanRectGraph`, showing that Borromean lattices are not Brunnian
(Section I, line 28). -/
theorem full2x2_not_brunnian (s : Fin 2 × Fin 2) :
    let ω' : Fin 2 × Fin 2 → Bool := fun u ↦ full2x2Config u && decide (u ≠ s)
    (borromeanRectGraph ω').Connected ∧
      ∀ u v : RectOccupiedSite ω', u ≠ v → (borromeanRectGraph ω').Adj u v := by
  intro ω'
  have hadj : ∀ u v : RectOccupiedSite ω', u ≠ v → (borromeanRectGraph ω').Adj u v := by
    intro u v hne
    rw [borromeanRectGraph_adj_iff_coords]
    fin_cases s <;> decide +revert
  have hne : Nonempty (RectOccupiedSite ω') := by
    fin_cases s <;> first | exact ⟨⟨(1, 0), by decide⟩⟩ | exact ⟨⟨(0, 0), by decide⟩⟩
  refine ⟨{ preconnected := fun u v ↦ ?_, nonempty := hne }, hadj⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact (hadj u v huv).reachable

/-- Deleting any site $s$ of the $3$-site triplet `fig2TripletCluster` leaves the remaining two
sites with no Borromean edges (Section I, line 28). -/
theorem fig2_triplet_removal_isolates {s : Fin 6 × Fin 6} (hs : s ∈ fig2TripletCluster) :
    let ω' : Fin 6 × Fin 6 → Bool :=
      fun u ↦ decide (u ∈ fig2TripletCluster) && decide (u ≠ s)
    ∀ u v : RectOccupiedSite ω', ¬(borromeanRectGraph ω').Adj u v := by
  intro ω' u v hadj
  rw [borromeanRectGraph_adj] at hadj
  rcases hadj with ⟨w, hw, htri⟩
  have hsub : {u.1, v.1, w} ⊆ fig2TripletCluster.erase s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have hu := u.2; simp only [ω', Bool.and_eq_true, decide_eq_true_eq] at hu
      exact Finset.mem_erase.mpr ⟨hu.2, hu.1⟩
    · have hv := v.2; simp only [ω', Bool.and_eq_true, decide_eq_true_eq] at hv
      exact Finset.mem_erase.mpr ⟨hv.2, hv.1⟩
    · simp only [ω', Bool.and_eq_true, decide_eq_true_eq] at hw
      exact Finset.mem_erase.mpr ⟨hw.2, hw.1⟩
  have hne := htri.pairwise_ne
  have hne_uv : u.1 ≠ v.1 := fun h ↦ hne.1 (congrArg rectSiteToZ2 h)
  have hne_uw : u.1 ≠ w := fun h ↦ hne.2.1 (congrArg rectSiteToZ2 h)
  have hne_vw : v.1 ≠ w := fun h ↦ hne.2.2 (congrArg rectSiteToZ2 h)
  have hcard3 : ({u.1, v.1, w} : Finset (Fin 6 × Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
      Finset.card_pair hne_vw]
  have hcard2 : (fig2TripletCluster.erase s).card = 2 := by
    rw [Finset.card_erase_of_mem hs, card_fig2TripletCluster]
  have hle := Finset.card_le_card hsub
  omega

/-! ### 4. Non-Brunnian Multi-Site Isolation and Hopf Dimer Contrast -/

/-- Six-site configuration on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ showing that deleting
`(1, 1)` isolates two sites while leaving a connected $3$-clique (Section I, line 28). -/
@[expose] def nonBrunnianBranchFinset : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (1, 0), (0, 1), (1, 1), (1, 2), (2, 1)}

/-- Boolean site-occupation configuration for the $6$-site non-Brunnian witness. -/
@[expose] def nonBrunnianBranchConfig (u : Fin 3 × Fin 3) : Bool :=
  decide (u ∈ nonBrunnianBranchFinset)

/-- Coordinate evaluation of `nonBrunnianBranchConfig`. -/
@[simp, grind =] lemma nonBrunnianBranchConfig_apply (u : Fin 3 × Fin 3) :
    nonBrunnianBranchConfig u = decide (u ∈ nonBrunnianBranchFinset) := rfl

/-- Before deleting `(1, 1)`, `nonBrunnianBranchConfig` is connected (Section I, line 28). -/
theorem nonBrunnianBranch_connected :
    (borromeanRectGraph nonBrunnianBranchConfig).Connected where
  preconnected u v := by
    have hhub : ∀ x : RectOccupiedSite nonBrunnianBranchConfig,
        (borromeanRectGraph nonBrunnianBranchConfig).Reachable x ⟨(1, 1), by decide⟩ := fun x ↦ by
      by_cases hx : x = ⟨(1, 1), by decide⟩
      · subst hx; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by rw [borromeanRectGraph_adj_iff_coords]; decide +revert)
    exact (hhub u).trans (hhub v).symm
  nonempty := ⟨⟨(1, 1), by decide⟩⟩

/-- Deleting `(1, 1)` from `nonBrunnianBranchConfig` isolates both `(1, 2)` and `(2, 1)` (zero
degree and no neighbors), while `{(0, 0), (1, 0), (0, 1)}` remains a connected $3$-clique
component in `borromeanRectGraph` (Section I, line 28). -/
theorem nonBrunnianBranch_delete_center_splits :
    let ω' : Fin 3 × Fin 3 → Bool := fun u ↦ nonBrunnianBranchConfig u && decide (u ≠ (1, 1))
    (∀ v : RectOccupiedSite ω', ¬(borromeanRectGraph ω').Adj ⟨(1, 2), by decide⟩ v) ∧
      (∀ v : RectOccupiedSite ω', ¬(borromeanRectGraph ω').Adj ⟨(2, 1), by decide⟩ v) ∧
      (borromeanRectGraph ω').degree ⟨(1, 2), by decide⟩ = 0 ∧
      (borromeanRectGraph ω').degree ⟨(2, 1), by decide⟩ = 0 ∧
      (∀ u v : RectOccupiedSite ω',
        u.1 ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 3)) →
        v.1 ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 3)) →
        u ≠ v → (borromeanRectGraph ω').Adj u v) ∧
      Nat.card (((borromeanRectGraph ω').connectedComponentMk ⟨(0, 0), by decide⟩).supp) = 3 := by
  intro ω'
  have hiso : ∀ s ∈ ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)), ∀ (hs : ω' s = true)
      (v : RectOccupiedSite ω'), ¬(borromeanRectGraph ω').Adj ⟨s, hs⟩ v := fun s _ hs v ↦ by
    rw [borromeanRectGraph_adj_iff_coords]; decide +revert
  have hclique : ∀ u v : RectOccupiedSite ω',
      u.1 ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 3)) →
      v.1 ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 3)) →
      u ≠ v → (borromeanRectGraph ω').Adj u v := fun u v hu hv hne ↦ by
    clear hiso; rw [borromeanRectGraph_adj_iff_coords]; decide +revert
  have hsupp : ((borromeanRectGraph ω').connectedComponentMk ⟨(0, 0), by decide⟩).supp =
      {u : RectOccupiedSite ω' | u.1 ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (Fin 3 × Fin 3))} := by
    apply connectedComponent_supp_eq_of_closed (by decide)
    · intro u hu; by_cases hu0 : u = ⟨(0, 0), by decide⟩
      · subst hu0; exact Reachable.refl _
      · exact (hclique u ⟨(0, 0), by decide⟩ hu (by decide) hu0).reachable
    · clear hiso hclique; intro u hu v hadj
      simp only [Set.mem_ofPred_eq] at hu ⊢; rw [borromeanRectGraph_adj_iff_coords] at hadj
      decide +revert
  have hdeg0 : ∀ s : RectOccupiedSite ω', (∀ v, ¬(borromeanRectGraph ω').Adj s v) →
      (borromeanRectGraph ω').degree s = 0 := fun s hs ↦ by
    simp only [graph_degree_eq_card_filter, Finset.filter_eq_empty_iff.mpr fun v _ ↦ hs v,
      Finset.card_empty]
  refine ⟨hiso (1, 2) (by decide) (by decide), hiso (2, 1) (by decide) (by decide),
    hdeg0 _ (hiso _ (by decide) _), hdeg0 _ (hiso _ (by decide) _), hclique, ?_⟩
  rw [hsupp, natCard_setOf_eq_card_filter]; decide

/-- Occupied sites `{(1, 1), (2, 1)}` of the isolated $2$-site Hopf dimer configuration on
$\mathrm{Fin}\,4 \times \mathrm{Fin}\,3$. -/
@[expose] def hopfDimerOccupiedFinset : Finset (Fin 4 × Fin 3) :=
  {(1, 1), (2, 1)}

/-- Boolean site-occupation configuration for the isolated $2$-site Hopf dimer witness on
$\mathrm{Fin}\,4 \times \mathrm{Fin}\,3$. -/
@[expose] def hopfDimerConfig (u : Fin 4 × Fin 3) : Bool :=
  decide (u ∈ hopfDimerOccupiedFinset)

/-- Coordinate evaluation of `hopfDimerConfig`. -/
@[simp, grind =] lemma hopfDimerConfig_apply (u : Fin 4 × Fin 3) :
    hopfDimerConfig u = decide (u ∈ hopfDimerOccupiedFinset) :=
  rfl

/-- In `hopfRectGraph hopfDimerConfig`, the two sites `(1, 1)` and `(2, 1)` form one connected
component of size $2$ with no Borromean edges because all four flanking triangle-partner sites
`(1, 0), (2, 0), (1, 2), (2, 2)` are vacant (Section III.B, line 196; Section III.C, line 219). -/
theorem hopfDimer_component_card :
    (hopfRectGraph hopfDimerConfig).Connected ∧
      (∀ u : RectOccupiedSite hopfDimerConfig,
        Nat.card (((hopfRectGraph hopfDimerConfig).connectedComponentMk u).supp) = 2) ∧
      (∀ u v : RectOccupiedSite hopfDimerConfig,
        ¬(borromeanRectGraph hopfDimerConfig).Adj u v) := by
  have hadj : (hopfRectGraph hopfDimerConfig).Adj ⟨(2, 1), by decide⟩ ⟨(1, 1), by decide⟩ := by
    rw [hopfRectGraph_adj_iff_step]
    decide
  have hhub : ∀ u : RectOccupiedSite hopfDimerConfig,
      (hopfRectGraph hopfDimerConfig).Reachable u ⟨(1, 1), by decide⟩ := by
    rintro ⟨u, hocc⟩
    have hmem : u ∈ hopfDimerOccupiedFinset := of_decide_eq_true hocc
    fin_cases hmem <;> first | exact Reachable.refl _ | exact hadj.reachable
  have hconn : (hopfRectGraph hopfDimerConfig).Connected :=
    { preconnected := fun u v ↦ (hhub u).trans (hhub v).symm
      nonempty := ⟨⟨(1, 1), by decide⟩⟩ }
  refine ⟨hconn, fun u ↦ ?_, ?_⟩
  · have hsupp : ((hopfRectGraph hopfDimerConfig).connectedComponentMk u).supp =
        {x : RectOccupiedSite hopfDimerConfig | True} :=
      connectedComponent_supp_eq_of_closed trivial (fun v _ ↦ hconn v u) (fun _ _ _ _ ↦ trivial)
    rw [hsupp, natCard_setOf_eq_card_filter]
    decide
  · intro u v
    rw [borromeanRectGraph_adj_iff_coords]
    decide +revert

end Papers.arxiv_2206_13571
