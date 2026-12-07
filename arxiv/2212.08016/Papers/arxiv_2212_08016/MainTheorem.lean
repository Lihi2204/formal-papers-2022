module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.MetricSpace.GraphComparison.Alexandrov
public import Papers.arxiv_2212_08016.MultipathDefs
public import Papers.arxiv_2212_08016.VertexFusion

import Papers.arxiv_2212_08016.Multipath
import Papers.arxiv_2212_08016.TrivialModel

/-!
# Graph Comparison Meets Alexandrov: Dichotomy and Classification (`arXiv:2212.08016`)

This module establishes the main dichotomy theorem, the connected vertex-fusion reformulation, the
complete 5-array classification of finite connected graphs with trivial metric comparison, the
planar $\ell_\infty$ universal test criterion, and the Hilbert-space embedding remarks from Nina
Lebedeva and Anton Petrunin, *Graph comparison meets Alexandrov* (`arXiv:2212.08016v2`,
`graph-alexandrov-en.tex`):

1. **Connected vertex-fusion reformulation
(`Papers.arxiv_2212_08016.reformulation_connected_trichotomy`,
   `Papers.arxiv_2212_08016.reformulation_connected_trichotomy_pseudo`,
   `Papers.arxiv_2212_08016.not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star`)**:
   for every connected
   finite graph $G$, either $G$-comparison holds in every metric (and pseudometric) space, or
   $C_4 \prec G$, or $T_3 \prec G$, with the trivial-comparison branch mutually exclusive from the
   two vertex-fusion branches.
2. **Main dichotomy and planar $\ell_\infty$ universal test
   (`Papers.arxiv_2212_08016.graph_comparison_dichotomy`,
   `Papers.arxiv_2212_08016.graph_comparison_dichotomy_pseudo`,
   `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_meetsComparison_real_prod`,
   `Papers.arxiv_2212_08016.trivial_meetsComparison_pseudo_iff_meetsComparison_real_prod`)**:
   for an arbitrary
   finite graph $G$ (possibly disconnected or empty), either $G$-comparison holds in every metric
   space, or $G$-comparison implies $C_4$-comparison, or $G$-comparison implies $T_3$-comparison;
   moreover, $G$-comparison is trivial across all metric or pseudometric spaces in any universe if
   and only if it holds in the single 2-dimensional $\ell_\infty$ plane $\mathbb{R} \times
   \mathbb{R}$.
3. **5-array classification of connected graphs with trivial comparison
   (`Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_trivial_meetsComparison`,
   `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_exists_attachedPathCliqueGraph`,
   `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_meetsComparison_real_prod`,
   `Papers.arxiv_2212_08016.meetsComparison_real_prod_iff_exists_attachedPathCliqueGraph`)**:
   a connected finite
   graph $G$ has trivial metric comparison if and only if $G$ is isomorphic to
   `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` for valid parameters
   `(m₁, k₁, ℓ, k₂, m₂)`.
4. **Hilbert-space remarks, the banner graph, and intended-domain non-vacuity witnesses
   (`Papers.arxiv_2212_08016.meetsComparison_completeBipartite_hilbert_isometry`,
   `Papers.arxiv_2212_08016.meetsComparison_all_finite_graphs_hilbert_isometry`,
   `Papers.arxiv_2212_08016.bannerGraph5`,
   `Papers.«arxiv-
   2212.08016».exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star`,
   `Papers.«arxiv-
   2212.08016».exists_closed_convex_hilbert_isometry_of_meetsComparison_bannerGraph5`,
   `Papers.arxiv_2212_08016.bannerGraph5_euclideanPlane_nonvacuity`,
   `Papers.arxiv_2212_08016.attachedPathCliqueGraph_nonvacuity`)**: Schoenberg isometric
   embeddings into subsets
   of Hilbert spaces from all complete bipartite or all finite graph comparisons; the 5-vertex
   banner graph (`pic-45`) fusing to both $C_4$ and $T_3$; vanishing Alexandrov curvature
   ($\mathrm{CAT}(0)$ and $\mathrm{CBB}(0)$) and isometric equivalence to a closed convex subset of
   a Hilbert space for complete length spaces meeting any such graph comparison; and concrete
   intended-domain non-vacuity witnesses for both classification regimes.

## Main declarations

* `Papers.arxiv_2212_08016.not_meetsComparison_real_prod_of_vertexFusesTo_cycle_or_star`,
  `Papers.arxiv_2212_08016.not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star`,
  `Papers.arxiv_2212_08016.reformulation_connected_trichotomy_pseudo`,
  `Papers.arxiv_2212_08016.reformulation_connected_trichotomy`
* `Papers.arxiv_2212_08016.graph_comparison_dichotomy_pseudo`,
  `Papers.arxiv_2212_08016.graph_comparison_dichotomy`,
  `Papers.arxiv_2212_08016.trivial_meetsComparison_pseudo_iff_meetsComparison_real_prod`,
  `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_meetsComparison_real_prod`
* `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_trivial_meetsComparison`,
  `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_exists_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_meetsComparison_real_prod`,
  `Papers.arxiv_2212_08016.meetsComparison_real_prod_iff_exists_attachedPathCliqueGraph`
* `Papers.arxiv_2212_08016.meetsComparison_completeBipartite_hilbert_isometry`,
  `Papers.arxiv_2212_08016.meetsComparison_all_finite_graphs_hilbert_isometry`
* `Papers.arxiv_2212_08016.bannerGraph5`, `Papers.arxiv_2212_08016.bannerGraph5_def`,
  `Papers.arxiv_2212_08016.bannerGraph5_adj`,
  `Papers.arxiv_2212_08016.instDecidableRelBannerGraph5Adj`,
  `Papers.arxiv_2212_08016.connected_bannerGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four_bannerGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_four_bannerGraph5`,
  `Papers.arxiv_2212_08016.not_meetsComparison_bannerGraph5_real_prod`,
  `Papers.«arxiv-
  2212.08016».exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star`,
  `Papers.«arxiv-
  2212.08016».exists_closed_convex_hilbert_isometry_of_meetsComparison_bannerGraph5`
* `Papers.arxiv_2212_08016.bannerGraph5_euclideanPlane_nonvacuity`,
  `Papers.arxiv_2212_08016.attachedPathCliqueGraph_nonvacuity`

## Source correspondence

* Main Theorem (`Γ`-comparison is trivial or implies `C₄`- or `T₃`-comparison) and reduction across
  connected components — `graph-alexandrov-en.tex`
  (`arXiv:2212.08016v2`), lines 179–183 and 204–206:
  `Papers.arxiv_2212_08016.graph_comparison_dichotomy`,
  `Papers.arxiv_2212_08016.graph_comparison_dichotomy_pseudo`.
* Corollary (complete 5-array description `(m₁, k₁, ℓ, k₂, m₂)` of finite connected graphs with
  trivial comparison, `pic-15`) — `graph-alexandrov-en.tex`, lines 188–199:
  `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_of_trivial_meetsComparison`,
  `Papers.arxiv_2212_08016.trivial_meetsComparison_iff_exists_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.attachedPathCliqueGraph_nonvacuity`.
* Reformulation for connected finite graphs (`Γ`-comparison is trivial, `C₄ ≺ Γ`, or `T₃ ≺ Γ`) —
  `graph-alexandrov-en.tex`, lines 234–241:
  `Papers.arxiv_2212_08016.reformulation_connected_trichotomy`,
  `Papers.arxiv_2212_08016.reformulation_connected_trichotomy_pseudo`,
  `Papers.arxiv_2212_08016.not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star`.
* First remark (complete bipartite comparisons and all-graph comparisons imply isometric embedding
  into a Hilbert space via Schoenberg's criterion) — `graph-alexandrov-en.tex`, lines 422–425:
  `Papers.arxiv_2212_08016.meetsComparison_completeBipartite_hilbert_isometry`,
  `Papers.arxiv_2212_08016.meetsComparison_all_finite_graphs_hilbert_isometry`.
* Second remark and banner graph (`pic-45`: if `C₄ ≺ Γ` and `T₃ ≺ Γ`, any complete length space
  meeting `Γ`-comparison has vanishing Alexandrov curvature and is isometric to a closed convex set
  in a Hilbert space) — `graph-alexandrov-en.tex`, lines 427–437:
  `Papers.arxiv_2212_08016.bannerGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_cycleGraph_four_bannerGraph5`,
  `Papers.arxiv_2212_08016.vertexFusesTo_starGraph_four_bannerGraph5`,
  `Papers.«arxiv-
  2212.08016».exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star`,
  `Papers.«arxiv-
  2212.08016».exists_closed_convex_hilbert_isometry_of_meetsComparison_bannerGraph5`,
  `Papers.arxiv_2212_08016.bannerGraph5_euclideanPlane_nonvacuity`.

## Formalization Notes

* None in the statements proved in this module; `Papers.arxiv_2212_08016.VertexFusesTo`
  incorporates the
  adjacent-vertex requirement documented in `Papers/arxiv_2212_08016/VertexFusion.lean` and
  `Papers/arxiv_2212_08016/Errata.lean`.
-/

public section

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Section 1: Reformulation for Connected Finite Graphs -/

section Reformulation

/-- If either the four-cycle `cycleGraph 4` or the tripod `starGraph (0 : Fin 4)` is obtained from
`G` by multi-step adjacent vertex fusion, then `G`-comparison fails in the plane `ℝ × ℝ` equipped
with its supremum metric. -/
theorem not_meetsComparison_real_prod_of_vertexFusesTo_cycle_or_star {V : Type*}
    {G : SimpleGraph V}
    (h : (VertexFusesTo (cycleGraph 4)) G ∨ (VertexFusesTo (starGraph (0 : Fin 4))) G) :
    ¬ G.MeetsComparison (ℝ × ℝ) := by
  rcases h with hC4 | hT3 <;> intro hG
  · exact not_meetsComparison_cycleGraph_four_real_prod ((VertexFusesTo.meetsComparison hC4) hG)
  · exact not_meetsComparison_starGraph_four_real_prod ((VertexFusesTo.meetsComparison hT3) hG)

universe w in
/-- Mutual exclusivity between trivial graph comparison and the vertex-fusion branches: if
`(VertexFusesTo (cycleGraph 4)) G` or `(VertexFusesTo (starGraph (0 : Fin 4))) G`, then not every
metric
space in universe `w` meets `G`-comparison. -/
theorem not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star {V : Type*}
    {G : SimpleGraph V}
    (h : (VertexFusesTo (cycleGraph 4)) G ∨ (VertexFusesTo (starGraph (0 : Fin 4))) G) :
    ¬ (∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) := by
  rcases h with hC4 | hT3 <;> intro htriv
  · exact not_forall_meetsComparison_cycleGraph_four.{w}
      fun X _ ↦ (VertexFusesTo.meetsComparison hC4) (htriv X)
  · exact not_forall_meetsComparison_starGraph_four.{w}
      fun X _ ↦ (VertexFusesTo.meetsComparison hT3) (htriv X)

universe w in
/-- Pseudometric strengthening of the connected vertex-fusion trichotomy: for any connected finite
simple graph `G`, either `G`-comparison holds in every pseudometric space in universe `w`, or
`cycleGraph 4` is obtained from `G` by multi-step adjacent vertex fusion, or `starGraph (0 : Fin 4)`
is obtained from `G` by multi-step adjacent vertex fusion. -/
theorem reformulation_connected_trichotomy_pseudo {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) :
    (∀ (X : Type w) [PseudoMetricSpace X], G.MeetsComparison X) ∨
      (VertexFusesTo (cycleGraph 4)) G ∨
      (VertexFusesTo (starGraph (0 : Fin 4))) G := by
  by_cases hC4 : (VertexFusesTo (cycleGraph 4)) G
  · exact Or.inr (Or.inl hC4)
  · by_cases hT3 : (VertexFusesTo (starGraph (0 : Fin 4))) G
    · exact Or.inr (Or.inr hT3)
    · refine Or.inl fun X _ ↦ ?_
      have hmp : (IsMultipath G) := isMultipath_of_not_vertexFusesTo hconn hC4 hT3
      obtain ⟨_, k, hseq⟩ := exists_isMultipathWithSeq_of_isMultipath hmp
      have htriv : IsTrivialMultipathSeq k :=
        isTrivialMultipathSeq_of_not_vertexFusesTo hseq hC4 hT3
      exact meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq hseq htriv X

universe w in
/-- **Connected vertex-fusion trichotomy.** For any connected finite simple graph `G`, either
(a) `G`-comparison holds in every metric space in universe `w`, or
(b) `(VertexFusesTo (cycleGraph 4)) G`, or
(c) `(VertexFusesTo (starGraph (0 : Fin 4))) G`. -/
theorem reformulation_connected_trichotomy {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) :
    (∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) ∨
      (VertexFusesTo (cycleGraph 4)) G ∨
      (VertexFusesTo (starGraph (0 : Fin 4))) G := by
  rcases reformulation_connected_trichotomy_pseudo.{w} G hconn with htriv | hrem
  · exact Or.inl fun X _ ↦ htriv X
  · exact Or.inr hrem

end Reformulation

/-! ### Section 2: Main Dichotomy Theorem and Planar $\ell_\infty$ Universal Test -/

section MainDichotomy

universe w in
/-- **Main graph-comparison dichotomy on pseudometric spaces.** For any finite simple graph `G`
(connected or disconnected, empty or nonempty), either `G`-comparison holds in every pseudometric
space in universe `w`, or `G`-comparison implies `(cycleGraph 4)`-comparison across all pseudometric
spaces in universe `w`, or `G`-comparison implies `(starGraph (0 : Fin 4))`-comparison across all
pseudometric spaces in universe `w`. -/
theorem graph_comparison_dichotomy_pseudo {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∀ (X : Type w) [PseudoMetricSpace X], G.MeetsComparison X) ∨
      (∀ (X : Type w) [PseudoMetricSpace X],
        G.MeetsComparison X → (cycleGraph 4).MeetsComparison X) ∨
      (∀ (X : Type w) [PseudoMetricSpace X],
        G.MeetsComparison X → (starGraph (0 : Fin 4)).MeetsComparison X) := by
  by_cases hall : ∀ c : G.ConnectedComponent,
      ∀ (X : Type w) [PseudoMetricSpace X], (G.induce c.supp).MeetsComparison X
  · exact Or.inl fun X _ ↦
      meetsComparison_iff_forall_connectedComponent.mpr fun c ↦ hall c X
  · push Not at hall
    obtain ⟨c, X₀, _, hnot⟩ := hall
    rcases reformulation_connected_trichotomy_pseudo.{w} (G.induce c.supp)
        c.maximal_connected_induce_supp.1 with htriv | hC4 | hT3
    · exact False.elim (hnot (htriv X₀))
    · exact Or.inr (Or.inl fun X _ hG ↦ (VertexFusesTo.meetsComparison hC4) (hG.induce c.supp))
    · exact Or.inr (Or.inr fun X _ hG ↦ (VertexFusesTo.meetsComparison hT3) (hG.induce c.supp))

universe w in
/-- **Main graph-comparison dichotomy.** For any finite simple graph `G` (connected or disconnected,
empty or nonempty), either `G`-comparison holds in every metric space in universe `w`, or
`G`-comparison implies `(cycleGraph 4)`-comparison across all metric spaces in universe `w`, or
`G`-comparison implies `(starGraph (0 : Fin 4))`-comparison across all metric spaces in universe
`w`. -/
theorem graph_comparison_dichotomy {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) ∨
      (∀ (X : Type w) [MetricSpace X],
        G.MeetsComparison X → (cycleGraph 4).MeetsComparison X) ∨
      (∀ (X : Type w) [MetricSpace X],
        G.MeetsComparison X → (starGraph (0 : Fin 4)).MeetsComparison X) := by
  rcases graph_comparison_dichotomy_pseudo.{w} G with htriv | hC4 | hT3
  · exact Or.inl fun X _ ↦ htriv X
  · exact Or.inr (Or.inl fun X _ hG ↦ hC4 X hG)
  · exact Or.inr (Or.inr fun X _ hG ↦ hT3 X hG)

universe w in
private lemma meetsComparison_real_prod_of_forall_metricSpace {V : Type*} {G : SimpleGraph V}
    (htriv : ∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) :
    G.MeetsComparison (ℝ × ℝ) := by
  let ms : MetricSpace (ULift.{w} (ℝ × ℝ)) :=
    MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hisom : @Isometry (ℝ × ℝ) (ULift.{w} (ℝ × ℝ)) inferInstance ms.toPseudoEMetricSpace
      ULift.up :=
    @Isometry.of_dist_eq (ℝ × ℝ) (ULift.{w} (ℝ × ℝ)) inferInstance ms.toPseudoMetricSpace
      ULift.up fun _ _ ↦ rfl
  exact @MeetsComparison.of_isometry _ (ℝ × ℝ) (ULift.{w} (ℝ × ℝ)) inferInstance
    ms.toPseudoMetricSpace G ULift.up hisom (@htriv (ULift.{w} (ℝ × ℝ)) ms)

universe w in
/-- **Planar $\ell_\infty$ universal test for pseudometric graph comparison.** For any finite simple
graph `G`, `G`-comparison holds in every pseudometric space in universe `w` if and only if it holds
in the single metric space `ℝ × ℝ` (equipped with its supremum metric). -/
theorem trivial_meetsComparison_pseudo_iff_meetsComparison_real_prod {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∀ (X : Type w) [PseudoMetricSpace X], G.MeetsComparison X) ↔
      G.MeetsComparison (ℝ × ℝ) := by
  refine ⟨fun htriv ↦ meetsComparison_real_prod_of_forall_metricSpace.{w} fun X _ ↦ htriv X,
    fun hR2 X _ ↦ meetsComparison_iff_forall_connectedComponent.mpr fun c ↦ ?_⟩
  rcases reformulation_connected_trichotomy_pseudo.{w} (G.induce c.supp)
      c.maximal_connected_induce_supp.1 with htriv | hC4 | hT3
  · exact htriv X
  · exact False.elim (not_meetsComparison_real_prod_of_vertexFusesTo_cycle_or_star (Or.inl hC4)
      (hR2.induce c.supp))
  · exact False.elim (not_meetsComparison_real_prod_of_vertexFusesTo_cycle_or_star (Or.inr hT3)
      (hR2.induce c.supp))

universe w in
/-- **Planar $\ell_\infty$ universal test for trivial graph comparison.** For any finite simple
graph `G`, `G`-comparison holds in every metric space in universe `w` if and only if it holds in the
single metric space `ℝ × ℝ` (equipped with its supremum metric). -/
theorem trivial_meetsComparison_iff_meetsComparison_real_prod {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) ↔
      G.MeetsComparison (ℝ × ℝ) :=
  ⟨meetsComparison_real_prod_of_forall_metricSpace.{w},
    fun hR2 X _ ↦ trivial_meetsComparison_pseudo_iff_meetsComparison_real_prod.{w}.mpr hR2 X⟩

end MainDichotomy

/-! ### Section 3: Complete 5-Array Classification of Connected Graphs with Trivial Comparison -/

section ClassificationCorollary

universe w in
/-- **Classification of connected finite graphs with trivial comparison.** If `G` is a connected
finite simple graph whose comparison holds in every metric space in universe `w`, then `G` is
isomorphic to `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` (constructed
from a path of length
`ℓ ≥ 0` and two complete graphs `K_{m₁}`, `K_{m₂}` by attaching `k₁` vertices of `K_{m₁}` to the
left end and `k₂` vertices of `K_{m₂}` to the right end) for valid parameters
`IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂`. -/
theorem exists_attachedPathCliqueGraph_of_trivial_meetsComparison {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (htriv : ∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) :
    ∃ m₁ k₁ ℓ k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ∧
      Nonempty (G ≃g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) := by
  have hC4 : ¬ (VertexFusesTo (cycleGraph 4)) G := fun h ↦
    not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star.{w} (Or.inl h) htriv
  have hT3 : ¬ (VertexFusesTo (starGraph (0 : Fin 4))) G := fun h ↦
    not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star.{w} (Or.inr h) htriv
  have hmp : (IsMultipath G) := isMultipath_of_not_vertexFusesTo hconn hC4 hT3
  obtain ⟨_, k, hseq⟩ := exists_isMultipathWithSeq_of_isMultipath hmp
  have hk_seq : IsTrivialMultipathSeq k :=
    isTrivialMultipathSeq_of_not_vertexFusesTo hseq hC4 hT3
  obtain ⟨hk_pos, ⟨e₁⟩⟩ := isMultipathWithSeq_iff.mp hseq
  obtain ⟨m₁, k₁, ℓ, k₂, m₂, hvalid, ⟨e₂⟩⟩ :=
    exists_attachedPathCliqueGraph_iso_of_isTrivialMultipathSeq hk_pos hk_seq
  exact ⟨m₁, k₁, ℓ, k₂, m₂, hvalid, ⟨e₁.trans e₂⟩⟩

universe w in
/-- **Two-way characterization of connected finite graphs with trivial comparison.** For a connected
finite simple graph `G`, `G`-comparison holds in every metric space in universe `w` if and only if
`G` is isomorphic to `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` for valid
5-array
parameters `(m₁, k₁, ℓ, k₂, m₂)`. -/
theorem trivial_meetsComparison_iff_exists_attachedPathCliqueGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (∀ (X : Type w) [MetricSpace X], G.MeetsComparison X) ↔
      ∃ m₁ k₁ ℓ k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ∧
        Nonempty (G ≃g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) := by
  refine ⟨exists_attachedPathCliqueGraph_of_trivial_meetsComparison.{w} hconn, ?_⟩
  rintro ⟨m₁, k₁, ℓ, k₂, m₂, hvalid, ⟨e⟩⟩ X _
  exact (meetsComparison_attachedPathCliqueGraph hvalid X).of_iso e

/-- Testing graph comparison on `ℝ × ℝ` alone suffices to classify a connected finite graph as a
valid 5-array attached path-clique graph. -/
theorem exists_attachedPathCliqueGraph_of_meetsComparison_real_prod {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hR2 : G.MeetsComparison (ℝ × ℝ)) :
    ∃ m₁ k₁ ℓ k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ∧
      Nonempty (G ≃g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) :=
  exists_attachedPathCliqueGraph_of_trivial_meetsComparison.{0} hconn
    (trivial_meetsComparison_iff_meetsComparison_real_prod.{0}.mpr hR2)

/-- A connected finite graph `G` meets comparison in `ℝ × ℝ` if and only if `G` is isomorphic to
`Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` for valid parameters `(m₁,
k₁, ℓ, k₂, m₂)`. -/
theorem meetsComparison_real_prod_iff_exists_attachedPathCliqueGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.MeetsComparison (ℝ × ℝ) ↔
      ∃ m₁ k₁ ℓ k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ∧
        Nonempty (G ≃g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) :=
  trivial_meetsComparison_iff_meetsComparison_real_prod.{0}.symm.trans
    (trivial_meetsComparison_iff_exists_attachedPathCliqueGraph.{0} hconn)

end ClassificationCorollary

/-! ### Section 4: Hilbert-Space Remarks, Banner Graph, and Intended-Domain Non-Vacuity -/

section RemarksAndWitnesses

universe u

/-- **Complete bipartite graph comparisons imply Hilbert-space isometric embedding.** If a metric
space `X` meets `(completeBipartiteGraph (Fin m) (Fin n))`-comparison for all `m, n : ℕ`, then `X`
admits an isometric embedding `Φ : X → H` into a real Hilbert space `H` in the same universe (and in
particular is isometrically equivalent to the subset `Set.range Φ` of `H`). -/
theorem meetsComparison_completeBipartite_hilbert_isometry {X : Type u} [MetricSpace X]
    (h : ∀ m n : ℕ, (completeBipartiteGraph (Fin m) (Fin n)).MeetsComparison X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), Isometry Φ ∧ Nonempty (X ≃ᵢ Set.range Φ) := by
  obtain ⟨H, instNACG, instIPS, instComp, Φ, hΦ⟩ :=
    exists_hilbert_isometry_of_forall_completeBipartiteGraph h
  exact ⟨H, instNACG, instIPS, instComp, Φ, hΦ, ⟨hΦ.isometryEquivOnRange⟩⟩

/-- **All finite graph comparisons imply Hilbert-space isometric embedding.** If a metric space `X`
meets `G`-comparison for every finite simple graph `G : SimpleGraph (Fin n)` (`n : ℕ`), then `X`
admits an isometric embedding `Φ : X → H` into a real Hilbert space `H` in the same universe (and in
particular is isometrically equivalent to the subset `Set.range Φ` of `H`). -/
theorem meetsComparison_all_finite_graphs_hilbert_isometry {X : Type u} [MetricSpace X]
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.MeetsComparison X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), Isometry Φ ∧ Nonempty (X ≃ᵢ Set.range Φ) := by
  obtain ⟨H, instNACG, instIPS, instComp, Φ, hΦ⟩ :=
    exists_hilbert_isometry_of_forall_finite_graph h
  exact ⟨H, instNACG, instIPS, instComp, Φ, hΦ, ⟨hΦ.isometryEquivOnRange⟩⟩

/-- The 5-vertex banner graph on `Fin 5` consisting of the 4-cycle `0 - 1 - 2 - 3 - 0` together with
a pendant leaf `4` attached to `0`. -/
def bannerGraph5 : SimpleGraph (Fin 5) :=
  .fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 4)

/-- Definitional unfolding of `Papers.arxiv_2212_08016.bannerGraph5`. -/
theorem bannerGraph5_def :
    bannerGraph5 =
      .fromRel (fun u v : Fin 5 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 4)) := by
  rfl

@[simp, grind =]
theorem bannerGraph5_adj {u v : Fin 5} :
    bannerGraph5.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) := by
  simp only [bannerGraph5, fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidability of adjacency in `Papers.arxiv_2212_08016.bannerGraph5`. -/
instance instDecidableRelBannerGraph5Adj : DecidableRel bannerGraph5.Adj :=
  fun _ _ ↦ decidable_of_iff _ bannerGraph5_adj.symm

/-- The 5-vertex banner graph `bannerGraph5` is connected. -/
theorem connected_bannerGraph5 : bannerGraph5.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact .refl 0
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

private def cycleGraphFourIsoInduceBanner :
    cycleGraph 4 ≃g bannerGraph5.induce {u : Fin 5 | u ≠ 4} where
  toFun
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, h⟩ => False.elim (h rfl)
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨u, hu⟩ ↦ by fin_cases u <;> first | rfl | exact False.elim (hu rfl)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp only [Equiv.coe_fn_mk, induce_adj, bannerGraph5_adj] <;> decide

private def starGraphFourIsoInduceBanner :
    starGraph (0 : Fin 4) ≃g bannerGraph5.induce {u : Fin 5 | u ≠ 2} where
  toFun
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨4, by decide⟩
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, h⟩ => False.elim (h rfl)
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨u, hu⟩ ↦ by fin_cases u <;> first | rfl | exact False.elim (hu rfl)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp only [Equiv.coe_fn_mk, induce_adj, bannerGraph5_adj] <;> decide

/-- Deleting the pendant vertex `4` exhibits `cycleGraph 4` as a nonempty induced subgraph of the
connected graph `bannerGraph5`, hence `(VertexFusesTo (cycleGraph 4)) bannerGraph5`. -/
theorem vertexFusesTo_cycleGraph_four_bannerGraph5 :
    (VertexFusesTo (cycleGraph 4)) bannerGraph5 :=
  (VertexFusesTo.of_iso cycleGraphFourIsoInduceBanner).trans
    (vertexFusesTo_induce_of_connected connected_bannerGraph5 ⟨0, by decide⟩)

/-- Deleting the opposite cycle vertex `2` exhibits the tripod `starGraph (0 : Fin 4)` (centered at
`0` with leaves `1, 3, 4`) as a nonempty induced subgraph of the connected graph `bannerGraph5`,
hence `(VertexFusesTo (starGraph (0 : Fin 4))) bannerGraph5`. -/
theorem vertexFusesTo_starGraph_four_bannerGraph5 :
    (VertexFusesTo (starGraph (0 : Fin 4))) bannerGraph5 :=
  (VertexFusesTo.of_iso starGraphFourIsoInduceBanner).trans
    (vertexFusesTo_induce_of_connected connected_bannerGraph5 ⟨0, by decide⟩)

/-- The plane `ℝ × ℝ` equipped with its supremum metric fails `bannerGraph5`-comparison. -/
theorem not_meetsComparison_bannerGraph5_real_prod :
    ¬ bannerGraph5.MeetsComparison (ℝ × ℝ) :=
  not_meetsComparison_real_prod_of_vertexFusesTo_cycle_or_star
    (Or.inl vertexFusesTo_cycleGraph_four_bannerGraph5)

/-- **Vanishing Alexandrov curvature and closed-convex Hilbert embedding from joint `C₄`- and `T₃`-
fusion.** If both `cycleGraph 4` and `starGraph (0 : Fin 4)` are obtained from `G` by multi-step
adjacent vertex fusion, then any complete length metric space `X` meeting `G`-comparison has
vanishing curvature in the sense of Alexandrov (`TauCeti.IsCATZeroSpace X` and
`TauCeti.IsCBBZeroSpace X`) and is isometrically equivalent to a closed convex subset `C` of a real
Hilbert space `H` in the same universe. -/
theorem exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star {V : Type*}
    {G : SimpleGraph V} {X : Type u} [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (hC4 : (VertexFusesTo (cycleGraph 4)) G) (hT3 : (VertexFusesTo (starGraph (0 : Fin 4))) G)
    (hG : G.MeetsComparison X) :
    (TauCeti.IsCATZeroSpace X ∧ TauCeti.IsCBBZeroSpace X) ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (C : Set H), IsClosed C ∧ Convex ℝ C ∧ Nonempty (X ≃ᵢ C) :=
  exists_closed_convex_hilbert_isometry_of_meetsComparison_cycle_and_star
    ((VertexFusesTo.meetsComparison hC4) hG) ((VertexFusesTo.meetsComparison hT3) hG)

/-- Any complete length metric space `X` meeting `bannerGraph5`-comparison has vanishing Alexandrov
curvature (`TauCeti.IsCATZeroSpace X` and `TauCeti.IsCBBZeroSpace X`) and is isometrically
equivalent to a closed convex subset of a real Hilbert space in the same universe. -/
theorem exists_closed_convex_hilbert_isometry_of_meetsComparison_bannerGraph5 {X : Type u}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (hX : bannerGraph5.MeetsComparison X) :
    (TauCeti.IsCATZeroSpace X ∧ TauCeti.IsCBBZeroSpace X) ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (C : Set H), IsClosed C ∧ Convex ℝ C ∧ Nonempty (X ≃ᵢ C) :=
  exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star
    vertexFusesTo_cycleGraph_four_bannerGraph5
    vertexFusesTo_starGraph_four_bannerGraph5
    hX

/-- **Intended-domain joint non-vacuity witness for flat-Alexandrov graph comparison.** The
connected 5-vertex banner graph `bannerGraph5` simultaneously fuses to both `cycleGraph 4` and
`starGraph (0 : Fin 4)`, defines a genuinely nontrivial comparison condition (failing on `ℝ × ℝ`),
and is satisfied by the complete 2-dimensional Euclidean length space `EuclideanSpace ℝ (Fin 2)`,
instantiating all hypotheses of
`exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star`. -/
theorem bannerGraph5_euclideanPlane_nonvacuity :
    bannerGraph5.Connected ∧
      (VertexFusesTo (cycleGraph 4)) bannerGraph5 ∧
      (VertexFusesTo (starGraph (0 : Fin 4))) bannerGraph5 ∧
      ¬ bannerGraph5.MeetsComparison (ℝ × ℝ) ∧
      bannerGraph5.MeetsComparison (EuclideanSpace ℝ (Fin 2)) ∧
      (TauCeti.IsCATZeroSpace (EuclideanSpace ℝ (Fin 2)) ∧
        TauCeti.IsCBBZeroSpace (EuclideanSpace ℝ (Fin 2))) :=
  ⟨connected_bannerGraph5,
    vertexFusesTo_cycleGraph_four_bannerGraph5,
    vertexFusesTo_starGraph_four_bannerGraph5,
    not_meetsComparison_bannerGraph5_real_prod,
    meetsComparison_of_innerProductSpace,
    (exists_closed_convex_hilbert_isometry_of_vertexFusesTo_cycle_and_star
      vertexFusesTo_cycleGraph_four_bannerGraph5
      vertexFusesTo_starGraph_four_bannerGraph5
      (X := EuclideanSpace ℝ (Fin 2))
      meetsComparison_of_innerProductSpace).1⟩

universe w in
/-- **Intended-domain non-vacuity witness for the 5-array classification.** The 8-vertex attached
path-clique graph `attachedPathCliqueGraph 3 2 2 1 2` (attaching 2 vertices of `K₃` and 1 vertex of
`K₂` to the ends of a length-2 path `P₂`) has valid parameters, is connected and non-complete,
avoids both `cycleGraph 4` and `starGraph (0 : Fin 4)` under vertex fusion, and meets graph
comparison in every pseudometric and metric space in universe `w`. -/
theorem attachedPathCliqueGraph_nonvacuity :
    IsValidPathCliqueParams 3 2 2 1 2 ∧
      (attachedPathCliqueGraph 3 2 2 1 2).Connected ∧
      attachedPathCliqueGraph 3 2 2 1 2 ≠ ⊤ ∧
      ¬ (VertexFusesTo (cycleGraph 4)) (attachedPathCliqueGraph 3 2 2 1 2) ∧
      ¬ (VertexFusesTo (starGraph (0 : Fin 4))) (attachedPathCliqueGraph 3 2 2 1 2) ∧
      (∀ (X : Type w) [PseudoMetricSpace X],
        (attachedPathCliqueGraph 3 2 2 1 2).MeetsComparison X) ∧
      (∀ (X : Type w) [MetricSpace X],
        (attachedPathCliqueGraph 3 2 2 1 2).MeetsComparison X) := by
  have hvalid : IsValidPathCliqueParams 3 2 2 1 2 :=
    isValidPathCliqueParams_iff.mpr ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have htriv_pseudo : ∀ (X : Type w) [PseudoMetricSpace X],
      (attachedPathCliqueGraph 3 2 2 1 2).MeetsComparison X :=
    fun X _ ↦ meetsComparison_attachedPathCliqueGraph hvalid X
  have htriv_metric : ∀ (X : Type w) [MetricSpace X],
      (attachedPathCliqueGraph 3 2 2 1 2).MeetsComparison X :=
    fun X _ ↦ htriv_pseudo X
  have hnot_top : attachedPathCliqueGraph 3 2 2 1 2 ≠ ⊤ := by
    intro htop
    have hadj : (attachedPathCliqueGraph 3 2 2 1 2).Adj
        (Sum.inl 0) (Sum.inr (Sum.inr 0)) := by
      rw [htop]
      decide
    exact attachedPathCliqueGraph_adj_inl_inr_inr.mp hadj
  exact ⟨hvalid,
    connected_attachedPathCliqueGraph hvalid,
    hnot_top,
    fun hC4 ↦
      not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star.{w} (Or.inl hC4) htriv_metric,
    fun hT3 ↦
      not_trivial_meetsComparison_of_vertexFusesTo_cycle_or_star.{w} (Or.inr hT3) htriv_metric,
    htriv_pseudo,
    htriv_metric⟩

end RemarksAndWitnesses

end Papers.arxiv_2212_08016
