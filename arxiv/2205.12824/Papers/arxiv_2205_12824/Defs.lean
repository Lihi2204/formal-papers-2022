module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Lehner, "A note on classes of
   subgraphs of locally finite graphs", arXiv:2205.12824 (v1), https://arxiv.org/abs/2205.12824.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Graph Classes, Containment, $T_\infty$, and Standard Families

Foundational definitions for Lehner's characterization of locally finite graphs containing a given
class of countable connected simple graphs: isomorphism-closed graph classes, (strong) containment
and universality for unrooted and rooted classes, the associated rooted class $\mathcal{G}^\bullet$,
ball-topology closedness, the countably infinite regular tree $T_\infty$ (`infRegTree`) with its
uniqueness up to isomorphism and topological-minor characterization, and the standard classes
$\mathcal{G}_\infty$, $\mathcal{G}_d$, polynomial growth, and locally finite planar graphs.

## Main declarations

- `IsIsoClosed`, `ContainsClass`, `StronglyContainsClass`,
  `RootedContainsClass`, `RootedStronglyContainsClass`,
  `Papers.arxiv_2205_12824.IsUniversalFor`, `Papers.arxiv_2205_12824.IsStronglyUniversalFor`.
- `Papers.arxiv_2205_12824.toRootedClass`, `Papers.arxiv_2205_12824.IsClosedBallClass`,
  `Papers.arxiv_2205_12824.IsClosedBallClass.forall_not_mem_of_not_mem`,
  `IsClosedBallClass.isIsoClosed`, `isClosedBallClass_iff_forall_not_mem`.
- `Papers.arxiv_2205_12824.infRegTree`, `Papers.arxiv_2205_12824.infRegTree_isTree`,
  `Papers.arxiv_2205_12824.infRegTree_neighborSet_infinite`, `Papers.arxiv_2205_12824.IsInfRegTree`,
  `infRegTree_isInfRegTree`, `IsInfRegTree.nonempty_iso_infRegTree`,
  `Papers.arxiv_2205_12824.HasSubdivInfRegTree`,
  `Papers.arxiv_2205_12824.hasSubdivInfRegTree_iff_isTopologicalMinor_of_isInfRegTree`,
  `Papers.arxiv_2205_12824.not_hasSubdivInfRegTree_of_isLocallyFinite`.
- `locallyFiniteClass`, `starGraph`, `boundedDegreeClass`,
  `mem_boundedDegreeClass_iff_not_starGraph_isContained`, `HasPolyGrowth`,
  `Papers.arxiv_2205_12824.hasPolyGrowth_iff_exists_mul_pow`,
  `Papers.arxiv_2205_12824.hasPolyGrowth_iff_exists_mul_pow_pos`,
  `hasPolyGrowth_iff_exists_real_polynomial`, `polyGrowthClass`,
  `Papers.arxiv_2205_12824.planarLocallyFiniteClass`.

## Source correspondence

Corresponds to `arXiv:2205.12824v1` (Sections 1–2 and Section 3 definitions):
- Containment, strong containment, universality, graph classes, and rooted classes (Sections 1–2):
  `IsIsoClosed`, `ContainsClass`, `StronglyContainsClass`,
  `RootedContainsClass`, `RootedStronglyContainsClass`,
  `IsUniversalFor`, `IsStronglyUniversalFor`, `toRootedClass`.
- Closed graph classes (Section 1, ball formulation): `Papers.arxiv_2205_12824.IsClosedBallClass`,
  `Papers.arxiv_2205_12824.IsClosedBallClass.forall_not_mem_of_not_mem`,
  `IsClosedBallClass.isIsoClosed`, `isClosedBallClass_iff_forall_not_mem`.
- The countably infinite regular tree $T_\infty$ (Sections 1–2): `infRegTree`,
  `IsInfRegTree`, `IsInfRegTree.nonempty_iso_infRegTree`,
  `Papers.arxiv_2205_12824.HasSubdivInfRegTree`.
- Standard classes $\mathcal{G}_\infty$, $\mathcal{G}_d$, polynomial growth, and locally finite
  planar graphs (Sections 1 and 3): `locallyFiniteClass`, `starGraph`,
  `Papers.arxiv_2205_12824.boundedDegreeClass`,
  `mem_boundedDegreeClass_iff_not_starGraph_isContained`, `HasPolyGrowth`,
  `Papers.arxiv_2205_12824.hasPolyGrowth_iff_exists_mul_pow_pos`,
  `hasPolyGrowth_iff_exists_real_polynomial`, `polyGrowthClass`,
  `Papers.arxiv_2205_12824.planarLocallyFiniteClass`.
-/

@[expose] public section

namespace Papers.arxiv_2205_12824

open SimpleGraph

/-! ### Graph Classes, Containment, Universality, and Rooted Classes -/

section GraphClasses

variable {V W : Type*}

/-- A set of countable connected simple graphs is isomorphism-closed (a graph class) if it is
closed under graph isomorphism. -/
def IsIsoClosed (𝒢 : Set CountableGraph) : Prop :=
  ∀ ⦃G H : CountableGraph⦄, G ∈ 𝒢 → G.IsIso H → H ∈ 𝒢
theorem isIsoClosed_def (𝒢 : Set CountableGraph) :
    IsIsoClosed 𝒢 = ∀ ⦃G H : CountableGraph⦄, G ∈ 𝒢 → G.IsIso H → H ∈ 𝒢 := rfl
@[simp, grind =] theorem isIsoClosed_iff {𝒢 : Set CountableGraph} :
    IsIsoClosed 𝒢 ↔ ∀ ⦃G H : CountableGraph⦄, G ∈ 𝒢 → G.IsIso H → H ∈ 𝒢 := Iff.rfl

/-- A simple graph `H` contains a class `𝒢` if every `G ∈ 𝒢` embeds as a subgraph of `H`. -/
def ContainsClass (H : SimpleGraph V) (𝒢 : Set CountableGraph) : Prop :=
  ∀ G ∈ 𝒢, G.graph ⊑ H
theorem containsClass_def (H : SimpleGraph V) (𝒢 : Set CountableGraph) :
    ContainsClass H 𝒢 = ∀ G ∈ 𝒢, G.graph ⊑ H := rfl
@[simp, grind =] theorem containsClass_iff {H : SimpleGraph V} {𝒢 : Set CountableGraph} :
    ContainsClass H 𝒢 ↔ ∀ G ∈ 𝒢, G.graph ⊑ H := Iff.rfl

/-- A simple graph `H` strongly contains a class `𝒢` if every `G ∈ 𝒢` embeds as an induced
subgraph of `H`. -/
def StronglyContainsClass (H : SimpleGraph V) (𝒢 : Set CountableGraph) : Prop :=
  ∀ G ∈ 𝒢, G.graph ⊴ H
theorem stronglyContainsClass_def (H : SimpleGraph V) (𝒢 : Set CountableGraph) :
    StronglyContainsClass H 𝒢 = ∀ G ∈ 𝒢, G.graph ⊴ H := rfl
@[simp, grind =] theorem stronglyContainsClass_iff {H : SimpleGraph V} {𝒢 : Set CountableGraph} :
    StronglyContainsClass H 𝒢 ↔ ∀ G ∈ 𝒢, G.graph ⊴ H := Iff.rfl

/-- Strong containment of a graph class implies containment. -/
theorem StronglyContainsClass.containsClass {H : SimpleGraph V} {𝒢 : Set CountableGraph}
    (h : StronglyContainsClass H 𝒢) : ContainsClass H 𝒢 :=
  fun G hG ↦ (h G hG).isContained
/-- Containment is antitonic in the graph class. -/
theorem ContainsClass.mono {H : SimpleGraph V} {𝒢₁ 𝒢₂ : Set CountableGraph}
    (h : ContainsClass H 𝒢₂) (hsub : 𝒢₁ ⊆ 𝒢₂) : ContainsClass H 𝒢₁ :=
  fun G hG ↦ h G (hsub hG)
/-- Strong containment is antitonic in the graph class. -/
theorem StronglyContainsClass.mono {H : SimpleGraph V} {𝒢₁ 𝒢₂ : Set CountableGraph}
    (h : StronglyContainsClass H 𝒢₂) (hsub : 𝒢₁ ⊆ 𝒢₂) : StronglyContainsClass H 𝒢₁ :=
  fun G hG ↦ h G (hsub hG)
/-- Containment transfers along subgraph inclusion of the ambient graph. -/
theorem ContainsClass.of_isContained {H : SimpleGraph V} {K : SimpleGraph W}
    {𝒢 : Set CountableGraph} (h : ContainsClass H 𝒢) (hHK : H ⊑ K) : ContainsClass K 𝒢 :=
  fun G hG ↦ (h G hG).trans hHK
/-- Strong containment transfers along induced-subgraph inclusion of the ambient graph. -/
theorem StronglyContainsClass.of_isIndContained {H : SimpleGraph V} {K : SimpleGraph W}
    {𝒢 : Set CountableGraph} (h : StronglyContainsClass H 𝒢) (hHK : H ⊴ K) :
    StronglyContainsClass K 𝒢 :=
  fun G hG ↦ (h G hG).trans hHK

/-- A rooted graph `(H, v)` contains a set `ℋ` of rooted isomorphism classes if every
representative of every class in `ℋ` admits a `PointedCopy` into `(H, v)`. -/
def RootedContainsClass (H : SimpleGraph V) (v : V) (ℋ : Set RootedCountableClass) : Prop :=
  ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
    Nonempty (PointedCopy x.graph x.root H v)
theorem rootedContainsClass_def (H : SimpleGraph V) (v : V) (ℋ : Set RootedCountableClass) :
    RootedContainsClass H v ℋ =
      ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
        Nonempty (PointedCopy x.graph x.root H v) := rfl
@[simp, grind =] theorem rootedContainsClass_iff {H : SimpleGraph V} {v : V}
    {ℋ : Set RootedCountableClass} :
    RootedContainsClass H v ℋ ↔
      ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
        Nonempty (PointedCopy x.graph x.root H v) := Iff.rfl

/-- A rooted graph `(H, v)` strongly contains a set `ℋ` of rooted isomorphism classes if every
representative of every class in `ℋ` admits a `PointedEmbedding` into `(H, v)`. -/
def RootedStronglyContainsClass (H : SimpleGraph V) (v : V) (ℋ : Set RootedCountableClass) :
    Prop :=
  ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
    Nonempty (PointedEmbedding x.graph x.root H v)
theorem rootedStronglyContainsClass_def (H : SimpleGraph V) (v : V)
    (ℋ : Set RootedCountableClass) :
    RootedStronglyContainsClass H v ℋ =
      ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
        Nonempty (PointedEmbedding x.graph x.root H v) := rfl
@[simp, grind =] theorem rootedStronglyContainsClass_iff {H : SimpleGraph V} {v : V}
    {ℋ : Set RootedCountableClass} :
    RootedStronglyContainsClass H v ℋ ↔
      ∀ c ∈ ℋ, ∀ x : RootedCountableGraph, RootedCountableClass.mk x = c →
        Nonempty (PointedEmbedding x.graph x.root H v) := Iff.rfl

/-- Rooted strong containment implies rooted containment. -/
theorem RootedStronglyContainsClass.rootedContainsClass {H : SimpleGraph V} {v : V}
    {ℋ : Set RootedCountableClass} (h : RootedStronglyContainsClass H v ℋ) :
    RootedContainsClass H v ℋ :=
  fun c hc x hx ↦ (h c hc x hx).elim fun f ↦ ⟨f.toPointedCopy⟩
/-- Rooted containment is antitonic in the rooted class. -/
theorem RootedContainsClass.mono {H : SimpleGraph V} {v : V}
    {ℋ₁ ℋ₂ : Set RootedCountableClass} (h : RootedContainsClass H v ℋ₂) (hsub : ℋ₁ ⊆ ℋ₂) :
    RootedContainsClass H v ℋ₁ :=
  fun c hc x hx ↦ h c (hsub hc) x hx
/-- Rooted strong containment is antitonic in the rooted class. -/
theorem RootedStronglyContainsClass.mono {H : SimpleGraph V} {v : V}
    {ℋ₁ ℋ₂ : Set RootedCountableClass} (h : RootedStronglyContainsClass H v ℋ₂)
    (hsub : ℋ₁ ⊆ ℋ₂) : RootedStronglyContainsClass H v ℋ₁ :=
  fun c hc x hx ↦ h c (hsub hc) x hx
/-- Rooted containment holds for all representatives if and only if it holds for one representative
of each class in `ℋ`. -/
theorem rootedContainsClass_iff_exists_rep {H : SimpleGraph V} {v : V}
    {ℋ : Set RootedCountableClass} :
    RootedContainsClass H v ℋ ↔
      ∀ c ∈ ℋ, ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ Nonempty (PointedCopy x.graph x.root H v) := by
  refine ⟨fun h c hc ↦ ?_, fun h c hc y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := RootedCountableClass.exists_rep c
    exact ⟨x, hx, h c hc x hx⟩
  · obtain ⟨x, hx, ⟨f⟩⟩ := h c hc
    obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp (hy.trans hx.symm)
    exact ⟨f.comp e.toPointedCopy⟩
/-- Rooted strong containment holds for all representatives if and only if it holds for one
representative of each class in `ℋ`. -/
theorem rootedStronglyContainsClass_iff_exists_rep {H : SimpleGraph V} {v : V}
    {ℋ : Set RootedCountableClass} :
    RootedStronglyContainsClass H v ℋ ↔
      ∀ c ∈ ℋ, ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ Nonempty (PointedEmbedding x.graph x.root H v) := by
  refine ⟨fun h c hc ↦ ?_, fun h c hc y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := RootedCountableClass.exists_rep c
    exact ⟨x, hx, h c hc x hx⟩
  · obtain ⟨x, hx, ⟨f⟩⟩ := h c hc
    obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp (hy.trans hx.symm)
    exact ⟨f.comp e.toPointedEmbedding⟩

/-- A `CountableGraph` `G` is universal for `𝒢` if `G ∈ 𝒢` and `G` contains `𝒢`. -/
def IsUniversalFor (G : CountableGraph) (𝒢 : Set CountableGraph) : Prop :=
  G ∈ 𝒢 ∧ ContainsClass G.graph 𝒢
theorem isUniversalFor_def (G : CountableGraph) (𝒢 : Set CountableGraph) :
    IsUniversalFor G 𝒢 = (G ∈ 𝒢 ∧ ContainsClass G.graph 𝒢) := rfl
@[simp, grind =] theorem isUniversalFor_iff {G : CountableGraph} {𝒢 : Set CountableGraph} :
    IsUniversalFor G 𝒢 ↔ G ∈ 𝒢 ∧ ContainsClass G.graph 𝒢 := Iff.rfl

/-- A `CountableGraph` `G` is strongly universal for `𝒢` if `G ∈ 𝒢` and `G` strongly contains
`𝒢`. -/
def IsStronglyUniversalFor (G : CountableGraph) (𝒢 : Set CountableGraph) : Prop :=
  G ∈ 𝒢 ∧ StronglyContainsClass G.graph 𝒢
theorem isStronglyUniversalFor_def (G : CountableGraph) (𝒢 : Set CountableGraph) :
    IsStronglyUniversalFor G 𝒢 = (G ∈ 𝒢 ∧ StronglyContainsClass G.graph 𝒢) := rfl
@[simp, grind =] theorem isStronglyUniversalFor_iff {G : CountableGraph} {𝒢 : Set CountableGraph} :
    IsStronglyUniversalFor G 𝒢 ↔ G ∈ 𝒢 ∧ StronglyContainsClass G.graph 𝒢 := Iff.rfl
/-- A strongly universal graph for `𝒢` is universal for `𝒢`. -/
theorem IsStronglyUniversalFor.isUniversalFor {G : CountableGraph} {𝒢 : Set CountableGraph}
    (h : IsStronglyUniversalFor G 𝒢) : IsUniversalFor G 𝒢 :=
  ⟨h.1, h.2.containsClass⟩

/-- The associated rooted class $\mathcal{G}^\bullet$ of rooted isomorphism classes arising from
graphs in `𝒢`. -/
def toRootedClass (𝒢 : Set CountableGraph) : Set RootedCountableClass :=
  {c | ∃ G ∈ 𝒢, ∃ v : G.verts, RootedCountableClass.mk ⟨G, v⟩ = c}
theorem toRootedClass_def (𝒢 : Set CountableGraph) :
    toRootedClass 𝒢 = {c | ∃ G ∈ 𝒢, ∃ v : G.verts, RootedCountableClass.mk ⟨G, v⟩ = c} := rfl
@[simp, grind =] theorem mem_toRootedClass_iff {𝒢 : Set CountableGraph} {c : RootedCountableClass} :
    c ∈ toRootedClass 𝒢 ↔ ∃ G ∈ 𝒢, ∃ v : G.verts, RootedCountableClass.mk ⟨G, v⟩ = c := Iff.rfl
/-- Every rooted graph whose underlying graph lies in `𝒢` represents a class in `toRootedClass 𝒢`.
-/
theorem mk_mem_toRootedClass_of_mem {𝒢 : Set CountableGraph} {G : CountableGraph} (hG : G ∈ 𝒢)
    (v : G.verts) : RootedCountableClass.mk ⟨G, v⟩ ∈ toRootedClass 𝒢 :=
  ⟨G, hG, v, rfl⟩
/-- For an isomorphism-closed graph class `𝒢`, a rooted graph represents a class in
`toRootedClass 𝒢` if and only if its underlying graph belongs to `𝒢`. -/
theorem mk_mem_toRootedClass_iff_of_isIsoClosed {𝒢 : Set CountableGraph} (hiso : IsIsoClosed 𝒢)
    (x : RootedCountableGraph) :
    RootedCountableClass.mk x ∈ toRootedClass 𝒢 ↔ x.toCountableGraph ∈ 𝒢 := by
  refine ⟨?_, fun hx ↦ ⟨x.toCountableGraph, hx, x.root, rfl⟩⟩
  rintro ⟨G, hG, v, hmk⟩
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp hmk
  exact hiso hG ⟨e.toIso⟩
/-- `toRootedClass` is monotone under set inclusion. -/
theorem toRootedClass_mono {𝒢₁ 𝒢₂ : Set CountableGraph} (h : 𝒢₁ ⊆ 𝒢₂) :
    toRootedClass 𝒢₁ ⊆ toRootedClass 𝒢₂ := by
  rintro c ⟨G, hG, v, rfl⟩; exact ⟨G, h hG, v, rfl⟩
/-- `toRootedClass` commutes with indexed unions. -/
theorem toRootedClass_iUnion {ι : Sort*} (𝒢 : ι → Set CountableGraph) :
    toRootedClass (⋃ i, 𝒢 i) = ⋃ i, toRootedClass (𝒢 i) := by
  ext c; simp only [mem_toRootedClass_iff, Set.mem_iUnion]
  exact ⟨fun ⟨G, ⟨i, hG⟩, v, hmk⟩ ↦ ⟨i, G, hG, v, hmk⟩,
    fun ⟨i, G, hG, v, hmk⟩ ↦ ⟨G, ⟨i, hG⟩, v, hmk⟩⟩
/-- Every rooted class arising from a class of locally finite graphs is locally finite. -/
theorem toRootedClass_subset_locallyFinite {𝒢 : Set CountableGraph}
    (hlf : ∀ G ∈ 𝒢, G.IsLocallyFinite) :
    ∀ c ∈ toRootedClass 𝒢, c.IsLocallyFinite := by
  rintro c ⟨G, hG, v, rfl⟩; exact hlf G hG

/-- Ball-topology closedness of a class `𝒢` of locally finite countable graphs: every `G ∈ 𝒢` is
locally finite, and every locally finite `G ∉ 𝒢` contains a closed ball not pointed-isomorphic to
any closed ball of the same radius in any graph of `𝒢`. -/
def IsClosedBallClass (𝒢 : Set CountableGraph) : Prop :=
  (∀ G ∈ 𝒢, G.IsLocallyFinite) ∧
    ∀ G : CountableGraph, G.IsLocallyFinite → G ∉ 𝒢 →
      ∃ (v : G.verts) (r : ℕ),
        ¬ ∃ H ∈ 𝒢, ∃ w : H.verts,
          IsPointedIso (G.graph.closedBallGraph v r) (G.graph.closedBallRoot v r)
            (H.graph.closedBallGraph w r) (H.graph.closedBallRoot w r)
theorem isClosedBallClass_def (𝒢 : Set CountableGraph) :
    IsClosedBallClass 𝒢 =
      ((∀ G ∈ 𝒢, G.IsLocallyFinite) ∧
        ∀ G : CountableGraph, G.IsLocallyFinite → G ∉ 𝒢 →
          ∃ (v : G.verts) (r : ℕ),
            ¬ ∃ H ∈ 𝒢, ∃ w : H.verts,
              IsPointedIso (G.graph.closedBallGraph v r) (G.graph.closedBallRoot v r)
                (H.graph.closedBallGraph w r) (H.graph.closedBallRoot w r)) := rfl
@[simp, grind =] theorem isClosedBallClass_iff {𝒢 : Set CountableGraph} :
    IsClosedBallClass 𝒢 ↔
      (∀ G ∈ 𝒢, G.IsLocallyFinite) ∧
        ∀ G : CountableGraph, G.IsLocallyFinite → G ∉ 𝒢 →
          ∃ (v : G.verts) (r : ℕ),
            ¬ ∃ H ∈ 𝒢, ∃ w : H.verts,
              IsPointedIso (G.graph.closedBallGraph v r) (G.graph.closedBallRoot v r)
                (H.graph.closedBallGraph w r) (H.graph.closedBallRoot w r) := Iff.rfl

private def liftWalkClosedBall {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkClosedBall q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

private lemma liftWalkClosedBall_length {G : SimpleGraph V} {s : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ s) : (liftWalkClosedBall p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma edist_le_length_support {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (Walk.cons hadj q).length := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma edist_closedBallGraph_eq_of_add_le {G : SimpleGraph V} {u : V} {R : ℕ}
    {v x : G.closedBallSet u R} (h : G.edist u v.1 + G.edist v.1 x.1 ≤ R) :
    (G.closedBallGraph u R).edist v x = G.edist v.1 x.1 := by
  refine le_antisymm ?_ ((Embedding.induce (G := G) (G.closedBallSet u R)).toHom.edist_le v x)
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) ((le_add_left le_rfl).trans h))
  have hsupp : ∀ z ∈ p.support, z ∈ G.closedBallSet u R := fun z hz ↦
    G.edist_triangle.trans ((add_le_add le_rfl (edist_le_length_support p hz)).trans
      (by simpa [hp] using h))
  simpa [closedBallGraph_def, liftWalkClosedBall_length, hp] using
    (liftWalkClosedBall p hsupp).edist_le

/-- In a ball-closed class `𝒢`, every graph `G ∉ 𝒢` (whether or not locally finite) has, around
*every* vertex `u`, a closed `r`-ball not pointed-isomorphic to any closed `r`-ball of any graph in
`𝒢`. -/
theorem IsClosedBallClass.forall_not_mem_of_not_mem {𝒢 : Set CountableGraph}
    (hcl : IsClosedBallClass 𝒢) {G : CountableGraph} (hG : G ∉ 𝒢) (u : G.verts) :
    ∃ r : ℕ, ¬ ∃ H ∈ 𝒢, ∃ w : H.verts,
      IsPointedIso (G.graph.closedBallGraph u r) (G.graph.closedBallRoot u r)
        (H.graph.closedBallGraph w r) (H.graph.closedBallRoot w r) := by
  by_cases hlf : G.IsLocallyFinite
  · obtain ⟨v, r₀, hno⟩ := hcl.2 G hlf hG
    let d : ℕ := G.graph.dist u v
    have hduv : G.graph.edist u v = d := (G.connected u v).coe_dist_eq_edist.symm
    refine ⟨d + r₀, ?_⟩
    rintro ⟨H, hH, w, ⟨e⟩⟩
    refine hno ⟨H, hH, ?_⟩
    let v' : G.graph.closedBallSet u (d + r₀) :=
      ⟨v, by rw [mem_closedBallSet, hduv]; exact_mod_cast Nat.le_add_right d r₀⟩
    let w' : H.verts := (e v').1
    have hdw' : H.graph.edist w w' = d := by
      have h3 : (H.graph.closedBallGraph w (d + r₀)).edist (e (G.graph.closedBallRoot u (d + r₀)))
          (e v') = (G.graph.closedBallGraph u (d + r₀)).edist
            (G.graph.closedBallRoot u (d + r₀)) v' :=
        le_antisymm (e.toIso.toHom.edist_le _ _)
          (by
            simpa using e.symm.toIso.toHom.edist_le
              (e (G.graph.closedBallRoot u (d + r₀))) (e v'))
      rw [e.map_root] at h3
      rw [← edist_closedBallGraph_root H.graph w (d + r₀) (e v'), h3,
        edist_closedBallGraph_root G.graph u (d + r₀) v', hduv]
    have hGmem : ∀ x : G.graph.closedBallSet v r₀, x.1 ∈ G.graph.closedBallSet u (d + r₀) :=
      fun x ↦ G.graph.edist_triangle.trans (by
        rw [hduv, Nat.cast_add]; exact add_le_add le_rfl (mem_closedBallSet.mp x.2))
    have hHmem : ∀ y : H.graph.closedBallSet w' r₀, y.1 ∈ H.graph.closedBallSet w (d + r₀) :=
      fun y ↦ H.graph.edist_triangle.trans (by
        rw [hdw', Nat.cast_add]; exact add_le_add le_rfl (mem_closedBallSet.mp y.2))
    have hfwd : ∀ x : G.graph.closedBallSet v r₀,
        (e ⟨x.1, hGmem x⟩).1 ∈ H.graph.closedBallSet w' r₀ := fun x ↦ by
      have hed := edist_closedBallGraph_eq_of_add_le (v := v') (x := ⟨x.1, hGmem x⟩)
        (by rw [hduv, Nat.cast_add]; exact add_le_add le_rfl (mem_closedBallSet.mp x.2))
      exact ((Embedding.induce (G := H.graph) _).toHom.edist_le _ _).trans
        ((e.toIso.toHom.edist_le _ _).trans (hed.le.trans (mem_closedBallSet.mp x.2)))
    have hbwd : ∀ y : H.graph.closedBallSet w' r₀,
        (e.symm ⟨y.1, hHmem y⟩).1 ∈ G.graph.closedBallSet v r₀ := fun y ↦ by
      have hed := edist_closedBallGraph_eq_of_add_le (v := e v') (x := ⟨y.1, hHmem y⟩)
        (by rw [hdw', Nat.cast_add]; exact add_le_add le_rfl (mem_closedBallSet.mp y.2))
      have hstep : G.graph.edist v (e.symm ⟨y.1, hHmem y⟩).1 ≤
          (G.graph.closedBallGraph u (d + r₀)).edist (e.symm (e v')) (e.symm ⟨y.1, hHmem y⟩) := by
        rw [e.symm_apply_apply]
        exact (Embedding.induce (G := G.graph) (G.graph.closedBallSet u (d + r₀))).toHom.edist_le
          v' (e.symm ⟨y.1, hHmem y⟩)
      exact hstep.trans
        ((e.symm.toIso.toHom.edist_le _ _).trans (hed.le.trans (mem_closedBallSet.mp y.2)))
    refine ⟨w', ⟨⟨{
      toEquiv :=
        ⟨fun x ↦ ⟨(e ⟨x.1, hGmem x⟩).1, hfwd x⟩, fun y ↦ ⟨(e.symm ⟨y.1, hHmem y⟩).1, hbwd y⟩,
         fun x ↦ Subtype.ext (by simp), fun y ↦ Subtype.ext (by simp)⟩
      map_rel_iff' := fun {a b} ↦ e.map_adj_iff }, Subtype.ext rfl⟩⟩⟩
  · simp only [CountableGraph.isLocallyFinite_iff, isLocallyFinite_iff, not_forall] at hlf
    obtain ⟨v, hvinf⟩ := hlf
    let d : ℕ := G.graph.dist u v
    refine ⟨d + 1, fun ⟨H, hH, w, ⟨e⟩⟩ ↦ ?_⟩
    have hsub : G.graph.neighborSet v ⊆ G.graph.closedBallSet u (d + 1) := fun x hx ↦ by
      rw [mem_closedBallSet, Nat.cast_add, Nat.cast_one]
      exact G.graph.edist_triangle.trans (by
        rw [(G.connected u v).coe_dist_eq_edist, edist_eq_one_iff_adj.mpr hx])
    have _ : Finite (H.graph.closedBallSet w (d + 1)) :=
      ((hcl.1 H hH).finite_closedBallSet w (d + 1)).to_subtype
    exact hvinf ((Set.finite_coe_iff.mp (Finite.of_equiv _ e.toIso.toEquiv.symm)).subset hsub)

/-- Every ball-closed graph class is isomorphism-closed. -/
theorem IsClosedBallClass.isIsoClosed {𝒢 : Set CountableGraph} (hcl : IsClosedBallClass 𝒢) :
    IsIsoClosed 𝒢 := by
  intro G H hG ⟨e⟩
  by_contra hH
  obtain ⟨v, r, hno⟩ := hcl.2 H (e.isLocallyFinite_iff.mp (hcl.1 G hG)) hH
  let pe : PointedIso H.graph v G.graph (e.symm v) := ⟨e.symm, rfl⟩
  exact hno ⟨G, hG, e.symm v, ⟨pe.restrictClosedBall r⟩⟩

/-- A class of locally finite graphs is ball-closed if and only if every graph outside the class
has a closed ball of positive radius not pointed-isomorphic to any closed ball in the class. -/
theorem isClosedBallClass_iff_forall_not_mem {𝒢 : Set CountableGraph}
    (hlf : ∀ G ∈ 𝒢, G.IsLocallyFinite) :
    IsClosedBallClass 𝒢 ↔
      ∀ G ∉ 𝒢, ∃ (v : G.verts) (r : ℕ), 0 < r ∧
        ¬ ∃ H ∈ 𝒢, ∃ w : H.verts,
          IsPointedIso (G.graph.closedBallGraph v r) (G.graph.closedBallRoot v r)
            (H.graph.closedBallGraph w r) (H.graph.closedBallRoot w r) := by
  refine ⟨fun hcl G hG ↦ ?_, fun h ↦ ⟨hlf, fun G _ hG ↦ ?_⟩⟩
  · obtain ⟨v⟩ := G.connected.nonempty
    obtain ⟨r, hno⟩ := hcl.forall_not_mem_of_not_mem hG v
    exact ⟨v, max r 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right r 1),
      fun ⟨H, hH, w, hpi⟩ ↦ hno ⟨H, hH, w, hpi.closedBall_of_le (le_max_left r 1)⟩⟩
  · obtain ⟨v, r, _, hno⟩ := h G hG
    exact ⟨v, r, hno⟩

end GraphClasses

/-! ### The Countably Infinite Regular Tree $T_\infty$ -/

section InfRegTree

/-- The countably infinite regular tree $T_\infty$ on `List ℕ`, where two words are adjacent if
one is obtained from the other by prepending a single natural number. -/
def infRegTree : SimpleGraph (List ℕ) where
  Adj u v := (∃ n : ℕ, u = n :: v) ∨ (∃ n : ℕ, v = n :: u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd (congrArg List.length h) (by simp)⟩
theorem infRegTree_def :
    infRegTree =
      { Adj := fun u v ↦ (∃ n : ℕ, u = n :: v) ∨ (∃ n : ℕ, v = n :: u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd (congrArg List.length h) (by simp)⟩ } :=
  rfl
@[simp, grind =] theorem infRegTree_adj (u v : List ℕ) :
    infRegTree.Adj u v ↔ (∃ n : ℕ, u = n :: v) ∨ (∃ n : ℕ, v = n :: u) := Iff.rfl

private lemma infRegTree_reachable_nil (u : List ℕ) : infRegTree.Reachable u [] := by
  induction u with
  | nil => exact Reachable.refl []
  | cons n l ih => exact (Adj.reachable (Or.inl ⟨n, rfl⟩)).trans ih

private lemma infRegTree_eq_tail_of_length_le {w x : List ℕ}
    (hadj : infRegTree.Adj w x) (hlen : x.length ≤ w.length) : x = w.tail := by
  rcases hadj with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [hn]; rfl
  · have h : x.length = w.length + 1 := by simp [hn]
    omega

/-- `SimpleGraph.infRegTree` is a tree. -/
theorem infRegTree_isTree : infRegTree.IsTree := by
  refine ⟨⟨fun u v ↦ (infRegTree_reachable_nil u).trans (infRegTree_reachable_nil v).symm⟩, ?_⟩
  intro v c hc
  obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image List.length ⟨v, by simp⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hmem : ∀ u ∈ c'.support, u.length ≤ w.length := fun u hu ↦
    hw_max u (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp hu))
  have hsnd := infRegTree_eq_tail_of_length_le (c'.adj_snd hc'.not_nil)
    (hmem _ (Walk.getVert_mem_support c' 1))
  have hpen := infRegTree_eq_tail_of_length_le (c'.adj_penultimate hc'.not_nil).symm
    (hmem _ (Walk.getVert_mem_support c' _))
  exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)

/-- Every vertex of `SimpleGraph.infRegTree` has infinitely many neighbors. -/
theorem infRegTree_neighborSet_infinite (v : List ℕ) : (infRegTree.neighborSet v).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n :: v)
    (fun _ _ h ↦ (List.cons.inj h).1) (fun n ↦ Or.inr ⟨n, rfl⟩)

/-- Every vertex of `SimpleGraph.infRegTree` has countably many neighbors. -/
theorem infRegTree_neighborSet_countable (v : List ℕ) : (infRegTree.neighborSet v).Countable :=
  Set.to_countable _

/-- A simple graph `T` is a countably infinite regular tree ($T_\infty$) if it is a tree in which
every vertex has countably infinite degree. -/
def IsInfRegTree {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, (T.neighborSet v).Infinite ∧ (T.neighborSet v).Countable
theorem isInfRegTree_def {V : Type*} (T : SimpleGraph V) :
    IsInfRegTree T =
      (T.IsTree ∧ ∀ v : V, (T.neighborSet v).Infinite ∧ (T.neighborSet v).Countable) := rfl
@[simp, grind =] theorem isInfRegTree_iff {V : Type*} {T : SimpleGraph V} :
    IsInfRegTree T ↔
      T.IsTree ∧ ∀ v : V, (T.neighborSet v).Infinite ∧ (T.neighborSet v).Countable := Iff.rfl

/-- `infRegTree` is a countably infinite regular tree. -/
theorem infRegTree_isInfRegTree : IsInfRegTree infRegTree :=
  ⟨infRegTree_isTree, fun v ↦
    ⟨infRegTree_neighborSet_infinite v, infRegTree_neighborSet_countable v⟩⟩

private lemma tree_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r₀ v : V} (p : T.Path r₀ v) : p.1.length = T.dist r₀ v := by
  classical
  refine le_antisymm ?_ (dist_le p.1)
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r₀ v
  have hpq : p = q.toPath := (hT.isAcyclic.subsingleton_path r₀ v).elim p q.toPath
  rw [hpq, ← hq]; exact q.length_bypass_le_length

private lemma tree_dist_concat_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r₀ a b : V}
    (pa : T.Path r₀ a) (pb : T.Path r₀ b) (hab : T.Adj a b) (ha : a ∈ pb.1.support) :
    T.dist r₀ b = T.dist r₀ a + 1 := by
  have hcat := hT.isAcyclic.path_concat pa.2 pb.2 hab ha
  rw [← tree_path_length_eq_dist hT pb, ← tree_path_length_eq_dist hT pa, hcat, Walk.length_concat]

private lemma tree_adj_dist_cases {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {u v : V} (huv : T.Adj u v) :
    T.dist r₀ v = T.dist r₀ u + 1 ∨ T.dist r₀ u = T.dist r₀ v + 1 := by
  classical
  let pu : T.Path r₀ u := (hT.connected r₀ u).some.toPath
  let pv : T.Path r₀ v := (hT.connected r₀ v).some.toPath
  by_cases hmem : u ∈ pv.1.support
  · exact Or.inl (tree_dist_concat_eq hT pu pv huv hmem)
  · exact Or.inr (tree_dist_concat_eq hT pv pu huv.symm
      (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pu.2 pv.2 huv hmem))

private lemma tree_existsUnique_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {v : V} (hv : v ≠ r₀) : ∃! u : V, T.Adj u v ∧ T.dist r₀ u + 1 = T.dist r₀ v := by
  classical
  let pv : T.Path r₀ v := (hT.connected r₀ v).some.toPath
  let u₀ : V := pv.1.penultimate
  have hadj₀ : T.Adj u₀ v := pv.1.adj_penultimate (Walk.not_nil_of_ne hv.symm)
  have hdist₀ : T.dist r₀ u₀ + 1 = T.dist r₀ v :=
    (tree_dist_concat_eq hT (hT.connected r₀ u₀).some.toPath pv hadj₀
      (Walk.getVert_mem_support pv.1 _)).symm
  refine ⟨u₀, ⟨hadj₀, hdist₀⟩, fun u ⟨hadj, hdist⟩ ↦ ?_⟩
  let pu : T.Path r₀ u := (hT.connected r₀ u).some.toPath
  have hmem : u ∈ pv.1.support := by
    by_contra hnot
    have hdu := tree_dist_concat_eq hT pv pu hadj.symm
      (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pu.2 pv.2 hadj hnot)
    omega
  exact hT.isAcyclic.eq_penultimate_of_adj_end pv.2 hadj.symm hmem

private lemma tree_parent_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {u₁ u₂ v : V} (h₁ : T.Adj u₁ v ∧ T.dist r₀ u₁ + 1 = T.dist r₀ v)
    (h₂ : T.Adj u₂ v ∧ T.dist r₀ u₂ + 1 = T.dist r₀ v) : u₁ = u₂ := by
  have hv : v ≠ r₀ := by intro h; subst h; simp at h₁
  obtain ⟨_, _, huniq⟩ := tree_existsUnique_parent hT r₀ hv
  exact (huniq u₁ h₁).trans (huniq u₂ h₂).symm

/-- Uniqueness of $T_\infty$ up to isomorphism: every tree in which every vertex has countably
infinite degree is isomorphic to `infRegTree`. -/
theorem IsInfRegTree.nonempty_iso_infRegTree {V : Type*} {T : SimpleGraph V}
    (hT : IsInfRegTree T) : Nonempty (T ≃g infRegTree) := by
  classical
  obtain ⟨r₀⟩ := hT.1.connected.nonempty
  let children (u : V) : Set V := {v : V | T.Adj u v ∧ T.dist r₀ v = T.dist r₀ u + 1}
  have hchild_inf : ∀ u : V, (children u).Infinite := fun u ↦ by
    by_cases hu : u = r₀
    · subst hu
      have heq : children u = T.neighborSet u := by
        ext v; simp only [children, Set.mem_ofPred_eq, mem_neighborSet]
        exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj,
          (tree_adj_dist_cases hT.1 u hadj).resolve_right (by simp)⟩⟩
      exact heq ▸ (hT.2 u).1
    · obtain ⟨p, ⟨_, hdp⟩, huniq⟩ := tree_existsUnique_parent hT.1 r₀ hu
      have heq : children u = T.neighborSet u \ {p} := by
        ext v; simp only [children, Set.mem_ofPred_eq, Set.mem_sdiff, mem_neighborSet,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hadj, hdv⟩ ↦ ⟨hadj, fun hv ↦ by subst hv; omega⟩, fun ⟨hadj, hne⟩ ↦ ⟨hadj, ?_⟩⟩
        exact (tree_adj_dist_cases hT.1 r₀ hadj).resolve_right
          fun h ↦ hne (huniq v ⟨hadj.symm, h.symm⟩)
      exact heq ▸ (hT.2 u).1.sdiff (Set.finite_singleton p)
  have hchild_cnt : ∀ u : V, (children u).Countable := fun u ↦ (hT.2 u).2.mono fun _ hv ↦ hv.1
  let childEquiv : ∀ u : V, ℕ ≃ children u := fun u ↦
    let _ : Infinite (children u) := (hchild_inf u).to_subtype
    let _ : Countable (children u) := (hchild_cnt u).to_subtype
    let _ : Denumerable (children u) := (nonempty_denumerable (children u)).some
    (Denumerable.eqv (children u)).symm
  let f : List ℕ → V := List.rec r₀ fun n _ prev ↦ (childEquiv prev n).1
  have hf_dist : ∀ l : List ℕ, T.dist r₀ (f l) = l.length := fun l ↦ by
    induction l with
    | nil => simp [f]
    | cons n l ih =>
      change T.dist r₀ (childEquiv (f l) n).1 = l.length + 1; rw [(childEquiv (f l) n).2.2, ih]
  have hf_adj_cons : ∀ (n : ℕ) (l : List ℕ), T.Adj (f l) (f (n :: l)) :=
    fun n l ↦ (childEquiv (f l) n).2.1
  have hf_inj : Function.Injective f := by
    suffices h : ∀ k : ℕ, ∀ l₁ l₂ : List ℕ, l₁.length = k → l₂.length = k → f l₁ = f l₂ → l₁ = l₂ by
      intro l₁ l₂ heq
      exact h l₁.length l₁ l₂ rfl (by rw [← hf_dist l₁, ← hf_dist l₂, heq]) heq
    intro k; induction k with
    | zero => intro l₁ l₂ h₁ h₂ _; rw [List.length_eq_zero_iff.mp h₁, List.length_eq_zero_iff.mp h₂]
    | succ k ih =>
      rintro (_ | ⟨n₁, t₁⟩) (_ | ⟨n₂, t₂⟩) h₁ h₂ heq
      · simp at h₁
      · simp at h₁
      · simp at h₂
      · have ht_eq : f t₁ = f t₂ :=
          tree_parent_eq hT.1 r₀
            ⟨hf_adj_cons n₁ t₁, by rw [hf_dist t₁, hf_dist (n₁ :: t₁)]; rfl⟩
            ⟨heq ▸ hf_adj_cons n₂ t₂, by rw [hf_dist t₂, hf_dist (n₁ :: t₁), h₁]; simpa using h₂⟩
        obtain rfl := ih t₁ t₂ (by simpa using h₁) (by simpa using h₂) ht_eq
        rw [(childEquiv (f t₁)).injective (Subtype.ext heq)]
  have hf_surj : Function.Surjective f := by
    suffices h : ∀ d : ℕ, ∀ v : V, T.dist r₀ v = d → ∃ l : List ℕ, f l = v from
      fun v ↦ h (T.dist r₀ v) v rfl
    intro d; induction d with
    | zero => intro v hv; exact ⟨[], hT.1.connected.dist_eq_zero_iff.mp hv⟩
    | succ d ih =>
      intro v hv
      have hvne : v ≠ r₀ := by intro h; subst h; simp at hv
      obtain ⟨u, ⟨hadj, hdu⟩, -⟩ := tree_existsUnique_parent hT.1 r₀ hvne
      obtain ⟨l, rfl⟩ := ih u (by omega)
      exact ⟨(childEquiv (f l)).symm ⟨v, ⟨hadj, hdu.symm⟩⟩ :: l,
        congrArg Subtype.val ((childEquiv (f l)).apply_symm_apply ⟨v, ⟨hadj, hdu.symm⟩⟩)⟩
  let e : List ℕ ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hstep : ∀ l₁ l₂ : List ℕ, T.Adj (f l₁) (f l₂) →
      T.dist r₀ (f l₂) = T.dist r₀ (f l₁) + 1 → ∃ n : ℕ, l₂ = n :: l₁ := by
    rintro l₁ (_ | ⟨n, t₂⟩) hadj h
    · rw [hf_dist []] at h; simp at h
    · have ht : f l₁ = f t₂ :=
        tree_parent_eq hT.1 r₀ ⟨hadj, h.symm⟩
          ⟨hf_adj_cons n t₂, by rw [hf_dist t₂, hf_dist (n :: t₂)]; rfl⟩
      exact ⟨n, congrArg (n :: ·) (hf_inj ht).symm⟩
  have hadj_iff : ∀ l₁ l₂ : List ℕ, T.Adj (e l₁) (e l₂) ↔ infRegTree.Adj l₁ l₂ := fun l₁ l₂ ↦ by
    change T.Adj (f l₁) (f l₂) ↔ infRegTree.Adj l₁ l₂
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · rcases tree_adj_dist_cases hT.1 r₀ hadj with h | h
      exacts [Or.inr (hstep l₁ l₂ hadj h), Or.inl (hstep l₂ l₁ hadj.symm h)]
    · rcases hadj with ⟨n, rfl⟩ | ⟨n, rfl⟩
      exacts [(hf_adj_cons n l₂).symm, hf_adj_cons n l₁]
  exact ⟨(⟨e, fun {a b} ↦ hadj_iff a b⟩ : infRegTree ≃g T).symm⟩

/-- A simple graph `G` contains a subdivision of $T_\infty$ when `infRegTree` is a
topological minor of `G`. -/
def HasSubdivInfRegTree {V : Type*} (G : SimpleGraph V) : Prop :=
  IsTopologicalMinor infRegTree G
theorem hasSubdivInfRegTree_def {V : Type*} (G : SimpleGraph V) :
    HasSubdivInfRegTree G = IsTopologicalMinor infRegTree G := rfl
@[simp, grind =] theorem hasSubdivInfRegTree_iff {V : Type*} {G : SimpleGraph V} :
    HasSubdivInfRegTree G ↔ IsTopologicalMinor infRegTree G := Iff.rfl

/-- `HasSubdivInfRegTree G` is independent of the choice of model of $T_\infty$. -/
theorem hasSubdivInfRegTree_iff_isTopologicalMinor_of_isInfRegTree {W V : Type*}
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : IsInfRegTree T) :
    HasSubdivInfRegTree G ↔ IsTopologicalMinor T G := by
  obtain ⟨e⟩ := hT.nonempty_iso_infRegTree
  exact e.isTopologicalMinor_congr_left.symm

/-- No locally finite simple graph contains a subdivision of $T_\infty$. -/
theorem not_hasSubdivInfRegTree_of_isLocallyFinite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsLocallyFinite) : ¬ HasSubdivInfRegTree G := by
  rintro ⟨f, hf⟩
  have hle := hf.encard_neighborSet_le []
  rw [(infRegTree_neighborSet_infinite []).encard_eq] at hle
  exact (hG (f [])).encard_lt_top.not_ge (top_le_iff.mp hle ▸ le_rfl)

end InfRegTree

/-! ### Standard Graph Classes from the Paper -/

section StandardClasses

/-- The class $\mathcal{G}_\infty$ of all connected, locally finite countable simple graphs. -/
def locallyFiniteClass : Set CountableGraph := {G | G.IsLocallyFinite}
theorem locallyFiniteClass_def : locallyFiniteClass = {G | G.IsLocallyFinite} := rfl
@[simp, grind =] theorem mem_locallyFiniteClass_iff {G : CountableGraph} :
    G ∈ locallyFiniteClass ↔ G.IsLocallyFinite := Iff.rfl
/-- $\mathcal{G}_\infty$ is isomorphism-closed. -/
theorem isIsoClosed_locallyFiniteClass : IsIsoClosed locallyFiniteClass :=
  fun _ _ hG ⟨e⟩ ↦ e.isLocallyFinite_iff.mp hG
/-- $\mathcal{G}_\infty$ is ball-closed. -/
theorem isClosedBallClass_locallyFiniteClass : IsClosedBallClass locallyFiniteClass :=
  ⟨fun _ hG ↦ hG, fun _ hlf hnot ↦ (hnot hlf).elim⟩

/-- The class $\mathcal{G}_d$ of all connected countable simple graphs in which every vertex has
degree strictly less than `d`. -/
def boundedDegreeClass (d : ℕ) : Set CountableGraph :=
  {G | ∀ v : G.verts, (G.graph.neighborSet v).encard < (d : ℕ∞)}
theorem boundedDegreeClass_def (d : ℕ) :
    boundedDegreeClass d = {G | ∀ v : G.verts, (G.graph.neighborSet v).encard < (d : ℕ∞)} := rfl
@[simp, grind =] theorem mem_boundedDegreeClass_iff {d : ℕ} {G : CountableGraph} :
    G ∈ boundedDegreeClass d ↔ ∀ v : G.verts, (G.graph.neighborSet v).encard < (d : ℕ∞) := Iff.rfl

/-- Each bounded-degree class $\mathcal{G}_d$ is isomorphism-closed. -/
theorem isIsoClosed_boundedDegreeClass (d : ℕ) : IsIsoClosed (boundedDegreeClass d) := by
  rintro G H hG ⟨e⟩ w
  have heq : H.graph.neighborSet w = e '' G.graph.neighborSet (e.symm w) := by
    ext y; simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun h ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · exact e.map_adj_iff.mp (by simpa using h)
    · rintro ⟨x, hx, rfl⟩; simpa using e.map_adj_iff.mpr hx
  rw [heq, e.injective.encard_image]
  exact hG (e.symm w)

/-- $\mathcal{G}_d$ is monotone in the degree bound `d`. -/
theorem boundedDegreeClass_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    boundedDegreeClass d₁ ⊆ boundedDegreeClass d₂ :=
  fun _ hG v ↦ lt_of_lt_of_le (hG v) (Nat.cast_le.mpr h)

/-- Every graph in $\mathcal{G}_d$ is locally finite. -/
theorem boundedDegreeClass_subset_locallyFiniteClass (d : ℕ) :
    boundedDegreeClass d ⊆ locallyFiniteClass := fun _ hG v ↦
  Set.encard_lt_top_iff.mp (lt_trans (hG v) (ENat.natCast_lt_top d))

private lemma encard_neighborSet_eq_closedBallOne {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).encard =
      ((G.closedBallGraph v 1).neighborSet (G.closedBallRoot v 1)).encard := by
  let f : G.closedBallSet v 1 → V := Subtype.val
  have himg : G.neighborSet v =
      f '' (G.closedBallGraph v 1).neighborSet (G.closedBallRoot v 1) := by
    ext x; simp only [mem_neighborSet, Set.mem_image, closedBallGraph_adj, closedBallRoot_val, f]
    exact ⟨fun hx ↦ ⟨⟨x, (edist_eq_one_iff_adj.mpr hx).le⟩, hx, rfl⟩,
      fun ⟨_, hx, hval⟩ ↦ hval ▸ hx⟩
  rw [himg, Subtype.val_injective.encard_image]

/-- Each bounded-degree class $\mathcal{G}_d$ is ball-closed. -/
theorem isClosedBallClass_boundedDegreeClass (d : ℕ) :
    IsClosedBallClass (boundedDegreeClass d) := by
  refine ⟨boundedDegreeClass_subset_locallyFiniteClass d, fun G _ hnot ↦ ?_⟩
  simp only [mem_boundedDegreeClass_iff, not_forall, not_lt] at hnot
  obtain ⟨v, hv⟩ := hnot
  refine ⟨v, 1, ?_⟩
  rintro ⟨H, hH, w, ⟨e⟩⟩
  have henb : (H.graph.closedBallGraph w 1).neighborSet (H.graph.closedBallRoot w 1) =
      e.toIso '' (G.graph.closedBallGraph v 1).neighborSet (G.graph.closedBallRoot v 1) := by
    ext y; simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [← e.map_adj_iff, e.map_root, e.apply_symm_apply]; exact hy
    · rintro ⟨x, hx, rfl⟩
      have h1 := e.map_adj_iff.mpr hx
      rwa [e.map_root] at h1
  have hcard : (G.graph.neighborSet v).encard = (H.graph.neighborSet w).encard := by
    rw [encard_neighborSet_eq_closedBallOne G.graph v,
      encard_neighborSet_eq_closedBallOne H.graph w, henb, e.toIso.injective.encard_image]
  exact (not_le_of_gt (hH w)) (hcard ▸ hv)

/-- The star graph with `d` leaves on `Option (Fin d)`, with center `none` and leaves `some i`. -/
def starGraph (d : ℕ) : SimpleGraph (Option (Fin d)) where
  Adj x y := (x = none ∧ y.isSome) ∨ (y = none ∧ x.isSome)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> simp at hx⟩
theorem starGraph_def (d : ℕ) :
    starGraph d =
      { Adj := fun x y ↦ (x = none ∧ y.isSome) ∨ (y = none ∧ x.isSome)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> simp at hx⟩ } := rfl
@[simp, grind =] theorem starGraph_adj (d : ℕ) (x y : Option (Fin d)) :
    (starGraph d).Adj x y ↔ (x = none ∧ y.isSome) ∨ (y = none ∧ x.isSome) := Iff.rfl

/-- A connected countable graph belongs to $\mathcal{G}_d$ if and only if it does not contain a
star with `d` leaves as a subgraph. -/
theorem mem_boundedDegreeClass_iff_not_starGraph_isContained {d : ℕ} {G : CountableGraph} :
    G ∈ boundedDegreeClass d ↔ ¬ (starGraph d ⊑ G.graph) := by
  classical
  refine ⟨fun hG ⟨f⟩ ↦ ?_, fun hnot v ↦ ?_⟩
  · have hsub : Set.range (fun i : Fin d ↦ f (some i)) ⊆ G.graph.neighborSet (f none) := by
      rintro _ ⟨i, rfl⟩
      exact f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
    have hle : (d : ℕ∞) ≤ (G.graph.neighborSet (f none)).encard := by
      calc (d : ℕ∞) = (Set.univ : Set (Fin d)).encard := by simp
        _ = (Set.range (fun i : Fin d ↦ f (some i))).encard := by
          rw [← Set.image_univ,
            Function.Injective.encard_image (f := fun i : Fin d ↦ f (some i))
              (fun _ _ h ↦ Option.some.inj (f.injective h)) Set.univ]
        _ ≤ (G.graph.neighborSet (f none)).encard := Set.encard_le_encard hsub
    exact (not_le_of_gt (hG (f none))) hle
  · by_contra hle
    rw [not_lt] at hle
    have hemb : Nonempty (Fin d ↪ G.graph.neighborSet v) := by
      by_cases hfin : (G.graph.neighborSet v).Finite
      · have hd : d ≤ hfin.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact ENat.natCast_le_natCast.mp (hfin.cast_ncard_eq.symm ▸ hle)
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hd
        let e := (t.equivFinOfCardEq ht_card).symm
        refine ⟨⟨fun i ↦ ⟨(e i).1, hfin.mem_toFinset.mp (ht_sub (e i).2)⟩, fun i j h ↦ ?_⟩⟩
        exact e.injective (Subtype.ext (congrArg (fun x : G.graph.neighborSet v ↦ x.1) h))
      · have hinf : (G.graph.neighborSet v).Infinite := hfin
        have _ : Infinite (G.graph.neighborSet v) := hinf.to_subtype
        exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding (G.graph.neighborSet v))⟩
    obtain ⟨g⟩ := hemb
    let φ : Option (Fin d) → G.verts | none => v | some i => (g i).1
    refine hnot ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, fun {x y} hxy ↦ ?_⟩⟩
    · rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · cases y with | none => simp at hy | some j => exact (g j).2
      · cases x with | none => simp at hx | some i => exact (g i).2.symm
    · change φ x = φ y at hxy
      cases x <;> cases y <;> dsimp only [φ] at hxy
      exacts [rfl, False.elim ((g _).2.ne hxy), False.elim ((g _).2.ne hxy.symm),
        congrArg some (g.injective (Subtype.ext hxy))]

/-- A simple graph `G` has polynomial growth if there exist a polynomial `P : Polynomial ℕ` and a
vertex `v : V` such that every closed `r`-ball around `v` has cardinality at most `P(r)` in `ℕ∞`.
-/
def HasPolyGrowth {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (P : Polynomial ℕ) (v : V), ∀ r : ℕ, (G.closedBallSet v r).encard ≤ ((P.eval r : ℕ) : ℕ∞)
theorem hasPolyGrowth_def {V : Type*} (G : SimpleGraph V) :
    HasPolyGrowth G =
      ∃ (P : Polynomial ℕ) (v : V),
        ∀ r : ℕ, (G.closedBallSet v r).encard ≤ ((P.eval r : ℕ) : ℕ∞) := rfl
@[simp, grind =] theorem hasPolyGrowth_iff {V : Type*} {G : SimpleGraph V} :
    HasPolyGrowth G ↔
      ∃ (P : Polynomial ℕ) (v : V),
        ∀ r : ℕ, (G.closedBallSet v r).encard ≤ ((P.eval r : ℕ) : ℕ∞) := Iff.rfl

/-- Every connected graph of polynomial growth is locally finite. -/
theorem HasPolyGrowth.isLocallyFinite {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hpg : HasPolyGrowth G) : G.IsLocallyFinite := by
  obtain ⟨P, v, hP⟩ := hpg; intro u
  let d := G.dist v u
  have hsub : G.neighborSet u ⊆ G.closedBallSet v (d + 1) := fun x hx ↦ by
    rw [mem_closedBallSet, Nat.cast_add, Nat.cast_one]
    exact G.edist_triangle.trans
      (by rw [(hconn v u).coe_dist_eq_edist, edist_eq_one_iff_adj.mpr hx])
  exact (Set.finite_of_encard_le_coe (hP (d + 1))).subset hsub

/-- Graph isomorphisms preserve polynomial growth. -/
theorem Iso.hasPolyGrowth_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasPolyGrowth G ↔ HasPolyGrowth H := by
  have himg : ∀ (v : V) (r : ℕ), H.closedBallSet (e v) r = e '' G.closedBallSet v r := by
    intro v r; ext y; simp only [mem_closedBallSet, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.symm y, by simpa using (e.symm.toHom.edist_le (e v) y).trans hy,
        e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.toHom.edist_le v x).trans hx⟩
  refine ⟨fun ⟨P, v, hP⟩ ↦ ⟨P, e v, fun r ↦ ?_⟩, fun ⟨P, w, hP⟩ ↦ ⟨P, e.symm w, fun r ↦ ?_⟩⟩
  · rw [himg v r, e.injective.encard_image]; exact hP r
  · have h := himg (e.symm w) r; rw [e.apply_symm_apply] at h
    specialize hP r; rw [h, e.injective.encard_image] at hP; exact hP

/-- Polynomial growth is equivalent to a uniform bound `a * (r + 1) ^ b` on closed `r`-balls. -/
theorem hasPolyGrowth_iff_exists_mul_pow {V : Type*} {G : SimpleGraph V} :
    HasPolyGrowth G ↔
      ∃ (a b : ℕ) (v : V),
        ∀ r : ℕ, (G.closedBallSet v r).encard ≤ ((a * (r + 1) ^ b : ℕ) : ℕ∞) := by
  refine ⟨fun ⟨P, v, hP⟩ ↦ ?_, fun ⟨a, b, v, hab⟩ ↦ ?_⟩
  · refine ⟨∑ i ∈ P.support, P.coeff i, P.natDegree, v, fun r ↦ (hP r).trans ?_⟩
    refine Nat.cast_le.mpr ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
    exact (Nat.pow_le_pow_left (Nat.le_succ r) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos r) (Polynomial.le_natDegree_of_mem_supp i hi))
  · refine ⟨Polynomial.C a * (Polynomial.X + 1) ^ b, v, fun r ↦ (hab r).trans ?_⟩
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]

/-- Polynomial growth is equivalent to a bound `a * r ^ b` on closed `r`-balls for `r ≥ 1`. -/
theorem hasPolyGrowth_iff_exists_mul_pow_pos {V : Type*} {G : SimpleGraph V} :
    HasPolyGrowth G ↔
      ∃ (a b : ℕ) (v : V),
        ∀ r : ℕ, 1 ≤ r → (G.closedBallSet v r).encard ≤ ((a * r ^ b : ℕ) : ℕ∞) := by
  rw [hasPolyGrowth_iff_exists_mul_pow]
  refine ⟨fun ⟨a, b, v, hab⟩ ↦ ⟨a * 2 ^ b, b, v, fun r hr ↦ (hab r).trans ?_⟩,
    fun ⟨a, b, v, hab⟩ ↦ ⟨a + 1, b, v, fun r ↦ ?_⟩⟩
  · refine Nat.cast_le.mpr ?_
    calc a * (r + 1) ^ b ≤ a * (2 * r) ^ b :=
          Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) b)
      _ = a * 2 ^ b * r ^ b := by rw [mul_pow, mul_assoc]
  · rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
    · simp only [closedBallSet_zero, Set.encard_singleton, zero_add, one_pow, mul_one]
      exact_mod_cast Nat.succ_pos a
    · exact (hab r hr).trans (Nat.cast_le.mpr (Nat.mul_le_mul
        (Nat.le_succ a) (Nat.pow_le_pow_left (Nat.le_succ r) b)))

/-- Polynomial growth is equivalent to bounding closed `r`-ball sizes (`r ≥ 1`) by a real
polynomial. -/
theorem hasPolyGrowth_iff_exists_real_polynomial {V : Type*} {G : SimpleGraph V} :
    HasPolyGrowth G ↔
      ∃ (P : Polynomial ℝ) (v : V),
        ∀ r : ℕ, 1 ≤ r →
          (G.closedBallSet v r).Finite ∧ ((G.closedBallSet v r).ncard : ℝ) ≤ P.eval (r : ℝ) := by
  rw [hasPolyGrowth_iff_exists_mul_pow_pos]
  refine ⟨fun ⟨a, b, v, hab⟩ ↦ ⟨Polynomial.C (a : ℝ) * Polynomial.X ^ b, v, fun r hr ↦ ?_⟩,
    fun ⟨P, v, hP⟩ ↦ ?_⟩
  · have hfin : (G.closedBallSet v r).Finite := Set.finite_of_encard_le_coe (hab r hr)
    have hnc : (G.closedBallSet v r).ncard ≤ a * r ^ b :=
      ENat.natCast_le_natCast.mp (hfin.cast_ncard_eq.symm ▸ hab r hr)
    exact ⟨hfin, by
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
        (Nat.cast_le (α := ℝ)).mpr hnc⟩
  · obtain ⟨a, ha⟩ := exists_nat_ge (∑ i ∈ P.support, |P.coeff i|)
    refine ⟨a, P.natDegree, v, fun r hr ↦ ?_⟩
    obtain ⟨hfin, hle⟩ := hP r hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpoly : P.eval (r : ℝ) ≤ (a : ℝ) * (r : ℝ) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      calc ∑ i ∈ P.support, P.coeff i * (r : ℝ) ^ i
          ≤ ∑ i ∈ P.support, |P.coeff i| * (r : ℝ) ^ P.natDegree := Finset.sum_le_sum fun i hi ↦
            mul_le_mul (le_abs_self _)
              (pow_le_pow_right₀ hr1 (Polynomial.le_natDegree_of_mem_supp i hi))
              (pow_nonneg (by positivity) _) (abs_nonneg _)
        _ = (∑ i ∈ P.support, |P.coeff i|) * (r : ℝ) ^ P.natDegree := (Finset.sum_mul _ _ _).symm
        _ ≤ (a : ℝ) * (r : ℝ) ^ P.natDegree :=
            mul_le_mul_of_nonneg_right ha (pow_nonneg (by positivity) _)
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr (Nat.cast_le.mp (hle.trans (by exact_mod_cast hpoly)))

/-- The class of all connected countable simple graphs of polynomial growth. -/
def polyGrowthClass : Set CountableGraph := {G | HasPolyGrowth G.graph}
theorem polyGrowthClass_def : polyGrowthClass = {G | HasPolyGrowth G.graph} := rfl
@[simp, grind =] theorem mem_polyGrowthClass_iff {G : CountableGraph} :
    G ∈ polyGrowthClass ↔ HasPolyGrowth G.graph := Iff.rfl
/-- `polyGrowthClass` is isomorphism-closed. -/
theorem isIsoClosed_polyGrowthClass : IsIsoClosed polyGrowthClass :=
  fun _ _ hG ⟨e⟩ ↦ (Iso.hasPolyGrowth_iff e).mp hG
/-- Every graph in `polyGrowthClass` is locally finite. -/
theorem polyGrowthClass_subset_locallyFiniteClass : polyGrowthClass ⊆ locallyFiniteClass :=
  fun G hG ↦ hG.isLocallyFinite G.connected

/-- The class of all connected, locally finite, topologically planar countable simple graphs. -/
def planarLocallyFiniteClass : Set CountableGraph :=
  {G | G.IsLocallyFinite ∧ G.graph.IsTopologicallyPlanar}
theorem planarLocallyFiniteClass_def :
    planarLocallyFiniteClass = {G | G.IsLocallyFinite ∧ G.graph.IsTopologicallyPlanar} := rfl
@[simp, grind =] theorem mem_planarLocallyFiniteClass_iff {G : CountableGraph} :
    G ∈ planarLocallyFiniteClass ↔ G.IsLocallyFinite ∧ G.graph.IsTopologicallyPlanar := Iff.rfl
/-- `planarLocallyFiniteClass` is isomorphism-closed. -/
theorem isIsoClosed_planarLocallyFiniteClass : IsIsoClosed planarLocallyFiniteClass :=
  fun _ _ hG ⟨e⟩ ↦ ⟨e.isLocallyFinite_iff.mp hG.1, e.isTopologicallyPlanar_iff.mp hG.2⟩
/-- Every graph in `planarLocallyFiniteClass` is locally finite. -/
theorem planarLocallyFiniteClass_subset_locallyFiniteClass :
    planarLocallyFiniteClass ⊆ locallyFiniteClass :=
  fun _ hG ↦ hG.1

end StandardClasses

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def natRayGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma natRayGraph_connected : natRayGraph.Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨0⟩ }
  suffices h : ∀ n : ℕ, natRayGraph.Reachable 0 n from (h a).symm.trans (h b)
  intro n; induction n with
  | zero => exact Reachable.refl 0
  | succ n ih => exact ih.trans (Adj.reachable (Or.inl rfl))

/-- Positive infinite witness: the one-way infinite ray on `ℕ` belongs to $\mathcal{G}_3$,
`polyGrowthClass`, and $\mathcal{G}_\infty$, does not belong to $\mathcal{G}_2$, and contains no
subdivision of $T_\infty$. -/
theorem exists_infinite_ray_witness :
    ∃ G : CountableGraph, G.verts.Infinite ∧ G ∈ boundedDegreeClass 3 ∧
      G ∉ boundedDegreeClass 2 ∧ G ∈ polyGrowthClass ∧ G ∈ locallyFiniteClass ∧
      ¬ HasSubdivInfRegTree G.graph := by
  let G : CountableGraph := ⟨Set.univ, natRayGraph.comap Subtype.val, by
    let e : (natRayGraph.comap (Subtype.val : ↥(Set.univ : Set ℕ) → ℕ)) ≃g natRayGraph :=
      ⟨Equiv.Set.univ ℕ, fun {_ _} ↦ Iff.rfl⟩
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, trivial⟩⟩ }
    exact (natRayGraph_connected a.1 b.1).map e.symm.toHom⟩
  have hdeg : ∀ v : G.verts, (G.graph.neighborSet v).encard < (3 : ℕ∞) := fun ⟨n, _⟩ ↦ by
    have hsub : G.graph.neighborSet ⟨n, trivial⟩ ⊆ {⟨n + 1, trivial⟩, ⟨n - 1, trivial⟩} := by
      rintro ⟨m, _⟩ (h | h)
      · exact Or.inl (Subtype.ext h.symm)
      · exact Or.inr (Subtype.ext (by dsimp only at h ⊢; omega))
    exact (Set.encard_le_encard hsub).trans_lt
      ((Set.encard_insert_le _ _).trans_lt (by rw [Set.encard_singleton]; decide))
  have hnot2 : G ∉ boundedDegreeClass 2 := fun h ↦ by
    have hsub : ({⟨0, trivial⟩, ⟨2, trivial⟩} : Set G.verts) ⊆
        G.graph.neighborSet ⟨1, trivial⟩ := by
      rintro x (rfl | rfl); exacts [Or.inr rfl, Or.inl rfl]
    have h2 : (2 : ℕ∞) ≤ (G.graph.neighborSet ⟨1, trivial⟩).encard :=
      (Set.encard_pair (by decide)).symm.trans_le (Set.encard_le_encard hsub)
    exact (not_le_of_gt (h ⟨1, trivial⟩)) h2
  have hpg : HasPolyGrowth G.graph := by
    refine hasPolyGrowth_iff_exists_mul_pow.mpr ⟨1, 1, ⟨0, trivial⟩, fun r ↦ ?_⟩
    have hsub : G.graph.closedBallSet ⟨0, trivial⟩ r ⊆
        (fun k : Fin (r + 1) ↦ (⟨k.1, trivial⟩ : G.verts)) '' Set.univ := by
      rintro ⟨m, _⟩ hm
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hm)
      have hlen : p.length ≤ r := Nat.cast_le.mp (hp.symm ▸ mem_closedBallSet.mp hm)
      have hdiff : ∀ {a b : G.verts} (q : G.graph.Walk a b), b.1 ≤ a.1 + q.length := by
        intro a b q; induction q with
        | nil => simp
        | cons hadj _ ih => rw [Walk.length_cons]; rcases hadj with h | h <;> omega
      have hle := hdiff p; dsimp only at hle
      exact ⟨⟨m, Nat.lt_succ_of_le (by omega)⟩, trivial, rfl⟩
    calc (G.graph.closedBallSet ⟨0, trivial⟩ r).encard
        ≤ ((fun k : Fin (r + 1) ↦ (⟨k.1, trivial⟩ : G.verts)) '' Set.univ).encard :=
          Set.encard_le_encard hsub
      _ ≤ (Set.univ : Set (Fin (r + 1))).encard := Set.encard_image_le _ _
      _ = ((1 * (r + 1) ^ 1 : ℕ) : ℕ∞) := by simp
  have hlf : G.IsLocallyFinite := boundedDegreeClass_subset_locallyFiniteClass 3 hdeg
  exact ⟨G, Set.infinite_univ, hdeg, hnot2, hpg, hlf,
    not_hasSubdivInfRegTree_of_isLocallyFinite hlf⟩

/-- Negative infinite witness: `infRegTree` contains a subdivision of $T_\infty$ and
is neither locally finite nor of polynomial growth. -/
theorem infRegTree_negative_witness :
    HasSubdivInfRegTree infRegTree ∧ ¬ infRegTree.IsLocallyFinite ∧ ¬ HasPolyGrowth infRegTree :=
  ⟨IsTopologicalMinor.refl infRegTree,
    fun h ↦ (infRegTree_neighborSet_infinite []) (h []),
    fun h ↦ (infRegTree_neighborSet_infinite [])
      (h.isLocallyFinite infRegTree_isTree.connected [])⟩

end Witnesses

end Papers.arxiv_2205_12824
