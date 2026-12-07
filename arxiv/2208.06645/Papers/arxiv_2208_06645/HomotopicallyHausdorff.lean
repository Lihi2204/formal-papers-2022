module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v2),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.FilterBasis
public import Papers.arxiv_2208_06645.CechShapeGroup
public import Papers.arxiv_2208_06645.SpanierDefs
public import Papers.arxiv_2208_06645.SpanierGroup
public import Papers.arxiv_2208_06645.StarRefinement

import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# `n`-Homotopically Hausdorff Spaces and Topologies on Higher Homotopy Groups

Pointwise and global `n`-homotopically Hausdorff spaces (Definition 5.2), the implication from
`π_n`-shape injectivity to the `n`-homotopically Hausdorff property (Section 5, line 485), the
Spanier-group core of the partial converse for spaces failing semilocal `π_n`-triviality at most at
a single point (Corollary 5.4), and the Spanier and shape group topologies on `π_n(X, x₀)`
(Remark 5.5) from Section 5 of Aceti–Brazas (`arXiv:2208.06645v2`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2208_06645`:

- `IsHomotopicallyHausdorffAt`, `IsHomotopicallyHausdorff`,
  `isHomotopicallyHausdorffAt_iff_nhds`: Definition 5.2 and equivalence between open neighborhoods
  and the neighborhood filter `𝓝 x`.
- `pathConjugateEquiv_mem_spanierGroup_of_forall_opens_mem_range`,
  `pathConjugateEquiv_mem_shapeKernel_of_forall_opens_mem_range`,
  `IsPiShapeInjective.isHomotopicallyHausdorffAt`,
  `IsPiShapeInjective.isHomotopicallyHausdorff`: elements representable in every neighborhood of
  `x` conjugate into `π_n^{Sp}(X, x₀) ≤ ker(Ψ_n)`, so `π_n`-shape injectivity implies the
  `n`-homotopically Hausdorff property.
- `spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt`,
  `spanierGroup_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt`,
  `spanierGroup_eq_bot_of_isHomotopicallyHausdorffAt_of_isolated`,
  `spanierGroup_eq_bot_iff_isHomotopicallyHausdorffAt_of_isolated`: Spanier-group core of
  Corollary 5.4 on simply connected spaces that are $LC^0$ at `x` and semilocally `π_n`-trivial
  away from `x`.
- `normalSubgroupGroupFilterBasis`, `spanierGroupFilterBasis`, `spanierTopology`,
  `shapeGroupFilterBasis`, `shapeTopology`, `shapeLimitTopology`,
  `isTopologicalGroup_spanierTopology`, `isTopologicalGroup_shapeTopology`,
  `hasBasis_nhds_spanierTopology`, `hasBasis_nhds_shapeTopology`,
  `shapeTopology_eq_induced_shapeHomotopyHom`, `spanierTopology_le_shapeTopology`,
  `t2Space_shapeTopology_iff_isPiShapeInjective`,
  `t2Space_spanierTopology_iff_spanierGroup_eq_bot`: Remark 5.5 group topologies on `π_n(X, x₀)`,
  initial-topology characterization via `Ψ_n`, finer-topology comparison (`spanierTopology ≤
  shapeTopology`, i.e. every shape-open set is Spanier-open), and Hausdorffness criteria.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 5, lines 481–485 and 495–518).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Topology Topology.Homotopy unitInterval

universe u v

namespace Papers.arxiv_2208_06645

/-! ### Definition 5.2: `n`-homotopically Hausdorff spaces -/

/-- A topological space `X` is `n`-*homotopically Hausdorff at* `x ∈ X` if no nontrivial element
of `π_n(X, x)` lies in the image of `π_n(V, x) → π_n(X, x)` for every open neighborhood `V` of
`x`. -/
def IsHomotopicallyHausdorffAt (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x : X) :
    Prop :=
  ∀ g : π_ n X x,
    (∀ (V : Opens X) (hxV : x ∈ V),
      g ∈ (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) →
    g = 1

/-- Defining characterization of `IsHomotopicallyHausdorffAt`. -/
theorem isHomotopicallyHausdorffAt_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x : X) :
    IsHomotopicallyHausdorffAt n X x ↔
      ∀ g : π_ n X x,
        (∀ (V : Opens X) (hxV : x ∈ V),
          g ∈ (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
            (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) →
        g = 1 := by rfl

/-- A topological space `X` is `n`-*homotopically Hausdorff* if it is `n`-homotopically Hausdorff
at every point `x : X`. -/
def IsHomotopicallyHausdorff (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsHomotopicallyHausdorffAt n X x

/-- Defining characterization of `IsHomotopicallyHausdorff`. -/
theorem isHomotopicallyHausdorff_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] :
    IsHomotopicallyHausdorff n X ↔ ∀ x : X, IsHomotopicallyHausdorffAt n X x := by rfl

section HomotopicallyHausdorffAPI

variable {X : Type u} [TopologicalSpace X]

/-- Equivalence between the open-neighborhood formulation of `IsHomotopicallyHausdorffAt` and
quantification over all neighborhoods `s ∈ 𝓝 x`. -/
theorem isHomotopicallyHausdorffAt_iff_nhds (n : ℕ) [NeZero n] {x : X} :
    IsHomotopicallyHausdorffAt n X x ↔
      ∀ g : π_ n X x,
        (∀ (s : Set X) (hs : s ∈ 𝓝 x),
          g ∈ (HomotopyGroup.mapHom (x := (⟨x, mem_of_mem_nhds hs⟩ : s)) (y := x)
            (ContinuousMap.subtypeVal (s := s)) rfl).range) →
        g = 1 := by
  rw [isHomotopicallyHausdorffAt_def]
  refine ⟨fun h g hg ↦ h g fun V hxV ↦ hg (V : Set X) (V.isOpen.mem_nhds hxV), fun h g hg ↦ h g ?_⟩
  intro s hs
  obtain ⟨V_set, hVs, hVo, hxV⟩ := mem_nhds_iff.mp hs
  let V : Opens X := ⟨V_set, hVo⟩
  obtain ⟨a, ha⟩ := hg V hxV
  rw [← ha]
  let inc : C((V : Set X), s) := ContinuousMap.inclusion hVs
  refine ⟨HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X)))
    (y := (⟨x, mem_of_mem_nhds hs⟩ : s)) inc rfl a, ?_⟩
  exact DFunLike.congr_fun
    (HomotopyGroup.mapHom_comp (N := Fin n) (x := (⟨x, hxV⟩ : (V : Set X)))
      (y := (⟨x, mem_of_mem_nhds hs⟩ : s)) (z := x)
      (ContinuousMap.subtypeVal (s := s)) rfl inc rfl) a

/-- Contrapositive characterization of `IsHomotopicallyHausdorffAt`: every nontrivial element of
`π_n(X, x)` fails to lift to some open neighborhood `V` of `x`. -/
theorem isHomotopicallyHausdorffAt_iff_forall_ne_one (n : ℕ) [NeZero n] {x : X} :
    IsHomotopicallyHausdorffAt n X x ↔
      ∀ g : π_ n X x, g ≠ 1 →
        ∃ (V : Opens X) (hxV : x ∈ V),
          g ∉ (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
            (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range := by
  rw [isHomotopicallyHausdorffAt_def]
  refine ⟨fun h g hne ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra! hall
    exact hne (h g hall)
  · by_contra hne
    obtain ⟨V, hxV, hnot⟩ := h g hne
    exact hnot (hg V hxV)

/-- If `X` is semilocally `π_n`-trivial at `x` (`n ≥ 1`), then `X` is `n`-homotopically Hausdorff
at `x`. -/
theorem IsSemilocallyPiTrivialAt.isHomotopicallyHausdorffAt {n : ℕ} [NeZero n] {x : X}
    (h : IsSemilocallyPiTrivialAt n X x) : IsHomotopicallyHausdorffAt n X x := by
  rw [isSemilocallyPiTrivialAt_def] at h
  obtain ⟨U, hxU, hUnull⟩ := h
  rw [isHomotopicallyHausdorffAt_def]
  intro g hg
  obtain ⟨a, ha⟩ := hg U hxU
  rw [← ha]
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
  let subU : C((U : Set X), X) := ContinuousMap.subtypeVal (s := (U : Set X))
  have hsub : subU ⟨x, hxU⟩ = x := rfl
  let c : π_ n (U : Set X) ⟨x, hxU⟩ := ⟦γ⟧
  change HomotopyGroup.mapHom subU hsub c = 1
  have hnull : (GenLoop.toSphere (GenLoop.map subU hsub γ)).Nullhomotopic := by
    rw [GenLoop.toSphere_map subU hsub γ]; exact hUnull (GenLoop.toSphere γ)
  exact (HomotopyGroup.mapHom_apply subU hsub c).trans ((HomotopyGroup.map_mk subU hsub γ).trans
    ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).mpr hnull))

/-- Every semilocally `π_n`-trivial space (`n ≥ 1`) is `n`-homotopically Hausdorff. -/
theorem IsSemilocallyPiTrivial.isHomotopicallyHausdorff {n : ℕ} [NeZero n]
    (h : IsSemilocallyPiTrivial n X) : IsHomotopicallyHausdorff n X := by
  rw [isSemilocallyPiTrivial_def] at h
  exact fun x ↦ (h x).isHomotopicallyHausdorffAt

/-- If `X` is $LC^m$ at `x` and `(n : ℕ∞) ≤ m`, then `X` is `n`-homotopically Hausdorff at `x`. -/
theorem IsLCAt.isHomotopicallyHausdorffAt {n : ℕ} [NeZero n] {m : ℕ∞} {x : X}
    (h : IsLCAt m X x) (hn : (n : ℕ∞) ≤ m) : IsHomotopicallyHausdorffAt n X x :=
  (h.isSemilocallyPiTrivialAt hn).isHomotopicallyHausdorffAt

/-- Every $LC^m$ space is `n`-homotopically Hausdorff for all `1 ≤ n` with `(n : ℕ∞) ≤ m`. -/
theorem IsLC.isHomotopicallyHausdorff {n : ℕ} [NeZero n] {m : ℕ∞}
    (h : IsLC m X) (hn : (n : ℕ∞) ≤ m) : IsHomotopicallyHausdorff n X :=
  fun x ↦ (h.isLCAt x).isHomotopicallyHausdorffAt hn

/-! ### `π_n`-shape injectivity implies `n`-homotopically Hausdorff (Section 5, line 485) -/

/-- If `g : π_n(X, x)` lifts to `π_n(V, x)` for every open neighborhood `V` of `x`, then for any
path `α : Path x₀ x`, `pathConjugateEquiv n α g` belongs to `spanierGroup n X x₀`. -/
theorem pathConjugateEquiv_mem_spanierGroup_of_forall_opens_mem_range (n : ℕ) [NeZero n]
    {x₀ x : X} (α : Path x₀ x) {g : π_ n X x}
    (hg : ∀ (V : Opens X) (hxV : x ∈ V),
      g ∈ (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) :
    pathConjugateEquiv n α g ∈ spanierGroup n X x₀ := by
  refine (mem_spanierGroup_iff n).mpr fun 𝒰 ↦ ?_
  obtain ⟨V, hV, hxV⟩ := 𝒰.exists_mem x
  obtain ⟨a, ha⟩ := hg V hxV
  rw [← ha]
  exact pathConjugateEquiv_mapHom_mem_relSpanierGroup n α hV hxV a

/-- If `g : π_n(X, x)` lifts to `π_n(V, x)` for every open neighborhood `V` of `x`, then for any
path `α : Path x₀ x`, `pathConjugateEquiv n α g` belongs to `shapeKernel n X x₀`. -/
theorem pathConjugateEquiv_mem_shapeKernel_of_forall_opens_mem_range (n : ℕ) [NeZero n]
    {x₀ x : X} (α : Path x₀ x) {g : π_ n X x}
    (hg : ∀ (V : Opens X) (hxV : x ∈ V),
      g ∈ (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) :
    pathConjugateEquiv n α g ∈ shapeKernel n X x₀ :=
  spanierGroup_le_shapeKernel n X x₀
    (pathConjugateEquiv_mem_spanierGroup_of_forall_opens_mem_range n α hg)

/-- Any element of `π_n(X, x₀)` representable in every open neighborhood of `x₀` belongs to
`spanierGroup n X x₀`. -/
theorem mem_spanierGroup_of_forall_opens_mem_range (n : ℕ) [NeZero n] {x₀ : X}
    {g : π_ n X x₀}
    (hg : ∀ (V : Opens X) (hxV : x₀ ∈ V),
      g ∈ (HomotopyGroup.mapHom (x := (⟨x₀, hxV⟩ : (V : Set X))) (y := x₀)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) :
    g ∈ spanierGroup n X x₀ := by
  simpa using pathConjugateEquiv_mem_spanierGroup_of_forall_opens_mem_range n (Path.refl x₀) hg

/-- Any element of `π_n(X, x₀)` representable in every open neighborhood of `x₀` belongs to
`shapeKernel n X x₀`. -/
theorem mem_shapeKernel_of_forall_opens_mem_range (n : ℕ) [NeZero n] {x₀ : X}
    {g : π_ n X x₀}
    (hg : ∀ (V : Opens X) (hxV : x₀ ∈ V),
      g ∈ (HomotopyGroup.mapHom (x := (⟨x₀, hxV⟩ : (V : Set X))) (y := x₀)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range) :
    g ∈ shapeKernel n X x₀ :=
  spanierGroup_le_shapeKernel n X x₀ (mem_spanierGroup_of_forall_opens_mem_range n hg)

/-- If `spanierGroup n X x₀ = ⊥`, then `X` is `n`-homotopically Hausdorff at `x₀`. -/
theorem isHomotopicallyHausdorffAt_of_spanierGroup_eq_bot {n : ℕ} [NeZero n] {x₀ : X}
    (h : spanierGroup n X x₀ = ⊥) : IsHomotopicallyHausdorffAt n X x₀ := fun _ hg ↦ by
  have hmem := mem_spanierGroup_of_forall_opens_mem_range n hg
  rwa [h, Subgroup.mem_bot] at hmem

/-- On a path-connected space `X`, if `spanierGroup n X x₀ = ⊥` at some basepoint `x₀`, then `X`
is `n`-homotopically Hausdorff. -/
theorem isHomotopicallyHausdorff_of_spanierGroup_eq_bot {n : ℕ} [NeZero n] [PathConnectedSpace X]
    {x₀ : X} (h : spanierGroup n X x₀ = ⊥) : IsHomotopicallyHausdorff n X := fun x g hg ↦ by
  let α : Path x₀ x := (PathConnectedSpace.joined x₀ x).somePath
  have hmem := pathConjugateEquiv_mem_spanierGroup_of_forall_opens_mem_range n α hg
  rw [h, Subgroup.mem_bot] at hmem
  exact (map_eq_one_iff (pathConjugateEquiv n α) (pathConjugateEquiv n α).injective).mp hmem

/-- If `(X, x₀)` is `π_n`-shape injective, then `X` is `n`-homotopically Hausdorff at `x₀`. -/
theorem IsPiShapeInjective.isHomotopicallyHausdorffAt {n : ℕ} [NeZero n] {x₀ : X}
    (h : IsPiShapeInjective n X x₀) : IsHomotopicallyHausdorffAt n X x₀ := fun _ hg ↦ by
  have hmem := mem_shapeKernel_of_forall_opens_mem_range n hg
  rwa [isPiShapeInjective_iff_shapeKernel_eq_bot.mp h, Subgroup.mem_bot] at hmem

/-- On a path-connected space `X`, if `(X, x₀)` is `π_n`-shape injective, then `X` is
`n`-homotopically Hausdorff at every point. -/
theorem IsPiShapeInjective.isHomotopicallyHausdorff {n : ℕ} [NeZero n] [PathConnectedSpace X]
    {x₀ : X} (h : IsPiShapeInjective n X x₀) : IsHomotopicallyHausdorff n X := fun x g hg ↦ by
  let α : Path x₀ x := (PathConnectedSpace.joined x₀ x).somePath
  have hmem := pathConjugateEquiv_mem_shapeKernel_of_forall_opens_mem_range n α hg
  rw [isPiShapeInjective_iff_shapeKernel_eq_bot.mp h, Subgroup.mem_bot] at hmem
  exact (map_eq_one_iff (pathConjugateEquiv n α) (pathConjugateEquiv n α).injective).mp hmem

end HomotopicallyHausdorffAPI

/-! ### Spanier-group core of Corollary 5.4 (Section 5, lines 495–507) -/

section IsolatedBadPoint

variable {X : Type u} [TopologicalSpace X]

private theorem standardSuccSimplexBoundary_zero_eq_bot_hh :
    standardSuccSimplexBoundary 0 = (⊥ : AbstractSimplicialComplex (Fin 2)) :=
  toPreAbstractSimplicialComplex_injective <|
    (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 0).trans
      PreAbstractSimplicialComplex.simplexBoundary_univ_fin_two

private theorem exists_open_path_in_of_isLCAt_zero {x : X} (hLC0 : IsLCAt 0 X x)
    (V : Opens X) (hxV : x ∈ V) :
    ∃ (V' : Opens X) (hV'V : (V' : Set X) ⊆ V), x ∈ V' ∧
      ∀ (y₀ : X) (hy₀ : y₀ ∈ V'),
        Nonempty (Path (⟨x, hxV⟩ : (V : Set X)) ⟨y₀, hV'V hy₀⟩) := by
  obtain ⟨V'_set, hV'o, hxV', hV'V, hext⟩ := isLCAt_iff_isOpen.mp hLC0 V V.isOpen hxV
  refine ⟨⟨V'_set, hV'o⟩, hV'V, hxV', fun y₀ hy₀ ↦ ?_⟩
  let hle : standardSuccSimplexBoundary 0 ≤ ⊥ := standardSuccSimplexBoundary_zero_eq_bot_hh.le
  let fFun : Realization (standardSuccSimplexBoundary 0) → X :=
    ![x, y₀] ∘ realizationBotHomeomorph ∘ realizationMap hle
  let f : C(Realization (standardSuccSimplexBoundary 0), X) :=
    ⟨fFun, continuous_of_discreteTopology.comp
      (realizationBotHomeomorph.continuous.comp (continuous_realizationMap hle))⟩
  have hfV' : Set.range f ⊆ V'_set := by
    rintro _ ⟨z, rfl⟩
    dsimp only [f, ContinuousMap.coe_mk, fFun, Function.comp_apply]
    rcases Fin.exists_fin_two.mp ⟨realizationBotHomeomorph (realizationMap hle z), rfl⟩ with
      h0 | h1 <;> [rw [h0]; rw [h1]] <;> assumption
  obtain ⟨g, hgV, hgf⟩ := hext 0 le_rfl f hfV'
  let γX : unitInterval → X := fun t ↦ g (realizationOneSimplexHomeomorphUnitInterval.symm t)
  have hγX_cont : Continuous γX :=
    g.continuous.comp realizationOneSimplexHomeomorphUnitInterval.symm.continuous
  have hγX_mem : ∀ t : unitInterval, γX t ∈ (V : Set X) := fun _ ↦ hgV (mem_range_self _)
  have hγ0 : γX 0 = x := by
    have hv0 : realizationOneSimplexHomeomorphUnitInterval.symm 0 =
        realizationMap le_top (vertex (standardSuccSimplexBoundary 0) 0) := by
      apply realizationOneSimplexHomeomorphUnitInterval.injective; simp
    change g (realizationOneSimplexHomeomorphUnitInterval.symm 0) = x
    rw [hv0]
    simpa [f, fFun] using DFunLike.congr_fun hgf (vertex (standardSuccSimplexBoundary 0) 0)
  have hγ1 : γX 1 = y₀ := by
    have hv1 : realizationOneSimplexHomeomorphUnitInterval.symm 1 =
        realizationMap le_top (vertex (standardSuccSimplexBoundary 0) 1) := by
      apply realizationOneSimplexHomeomorphUnitInterval.injective; simp
    change g (realizationOneSimplexHomeomorphUnitInterval.symm 1) = y₀
    rw [hv1]
    simpa [f, fFun] using DFunLike.congr_fun hgf (vertex (standardSuccSimplexBoundary 0) 1)
  exact ⟨{
    toFun := fun t ↦ ⟨γX t, hγX_mem t⟩
    continuous_toFun := hγX_cont.subtype_mk hγX_mem
    source' := Subtype.ext hγ0
    target' := Subtype.ext hγ1 }⟩

/-- If `X` is simply connected, $LC^0$ at `x`, and semilocally `π_n`-trivial at every point
`y ≠ x`, then for every open neighborhood `V` of `x`, `π_n^{Sp}(X, x)` is contained in the image of
`π_n(V, x) → π_n(X, x)`. -/
theorem spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] {x : X}
    (hLC0 : IsLCAt 0 X x) (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y)
    (V : Opens X) (hxV : x ∈ V) :
    spanierGroup n X x ≤
      (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range := by
  classical
  obtain ⟨V', hV'V, hxV', hpath⟩ := exists_open_path_in_of_isLCAt_zero hLC0 V hxV
  have hexW : ∀ y : {y : X // y ∉ V'}, ∃ W : Opens X, y.1 ∈ W ∧
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (W : Set X)),
        ((ContinuousMap.subtypeVal (s := (W : Set X))).comp f).Nullhomotopic := fun y ↦ by
    simpa only [isSemilocallyPiTrivialAt_def] using hTriv y.1 (fun hxy ↦ y.2 (hxy ▸ hxV'))
  choose W hyW hW_null using hexW
  let U_fam : Option {y : X // y ∉ V'} → Opens X
    | none => V'
    | some y => W y
  have hU_cov : ∀ z : X, ∃ i, z ∈ U_fam i := fun z ↦ by
    by_cases hz : z ∈ V'
    · exact ⟨none, hz⟩
    · exact ⟨some ⟨z, hz⟩, hyW ⟨z, hz⟩⟩
  let 𝒰 : OpenCover X := OpenCover.ofIndexed U_fam hU_cov
  refine (spanierGroup_le_relSpanierGroup n 𝒰 x).trans ?_
  rw [relSpanierGroup_def]
  refine iSup₂_le fun U hU ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α g hg ↦ ?_
  obtain ⟨i, rfl⟩ := (OpenCover.mem_ofIndexed_iff (U := U_fam) (hU := hU_cov)).mp hU
  cases i with
  | none =>
    obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α V' hy₀).mp hg
    obtain ⟨β_V⟩ := hpath y₀ hy₀
    let β : Path x y₀ := β_V.map continuous_subtype_val
    have hαβ : pathConjugateEquiv n α = pathConjugateEquiv n β :=
      pathConjugateEquiv_congr n (SimplyConnectedSpace.paths_homotopic α β)
    let inc : C((V' : Set X), (V : Set X)) := ContinuousMap.inclusion hV'V
    let a_V : π_ n (V : Set X) ⟨y₀, hV'V hy₀⟩ :=
      HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (V' : Set X)))
        (y := (⟨y₀, hV'V hy₀⟩ : (V : Set X))) inc rfl a
    have ha_eq : HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (V' : Set X))) (y := y₀)
        (ContinuousMap.subtypeVal (s := (V' : Set X))) rfl a =
        HomotopyGroup.mapHom (x := (⟨y₀, hV'V hy₀⟩ : (V : Set X))) (y := y₀)
          (ContinuousMap.subtypeVal (s := (V : Set X))) rfl a_V :=
      (DFunLike.congr_fun
        (HomotopyGroup.mapHom_comp (N := Fin n) (x := (⟨y₀, hy₀⟩ : (V' : Set X)))
          (y := (⟨y₀, hV'V hy₀⟩ : (V : Set X))) (z := y₀)
          (ContinuousMap.subtypeVal (s := (V : Set X))) rfl inc rfl) a).symm
    rw [hαβ, ha_eq]
    refine ⟨pathConjugateEquiv n β_V a_V, ?_⟩
    exact mapHom_pathConjugateEquiv n
      (x₀ := (⟨x, hxV⟩ : (V : Set X))) (y₀ := (⟨y₀, hV'V hy₀⟩ : (V : Set X))) (z₀ := x)
      (ContinuousMap.subtypeVal (s := (V : Set X))) rfl β_V a_V
  | some y =>
    obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α (W y) hy₀).mp hg
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
    let subW : C((W y : Set X), X) := ContinuousMap.subtypeVal (s := (W y : Set X))
    have hsub : subW ⟨y₀, hy₀⟩ = y₀ := rfl
    let c : π_ n (W y : Set X) ⟨y₀, hy₀⟩ := ⟦γ⟧
    have hnull : (GenLoop.toSphere (GenLoop.map subW hsub γ)).Nullhomotopic := by
      rw [GenLoop.toSphere_map subW hsub γ]; exact hW_null y (GenLoop.toSphere γ)
    have hmap1 : HomotopyGroup.mapHom subW hsub c = 1 :=
      (HomotopyGroup.mapHom_apply subW hsub c).trans ((HomotopyGroup.map_mk subW hsub γ).trans
        ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).mpr hnull))
    change pathConjugateEquiv n α (HomotopyGroup.mapHom subW hsub c) ∈ _
    rw [hmap1, map_one]
    exact one_mem _

/-- Neighborhood-filter variant of
`spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt` for an arbitrary
neighborhood `s ∈ 𝓝 x`. -/
theorem spanierGroup_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] {x : X}
    (hLC0 : IsLCAt 0 X x) (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y)
    {s : Set X} (hs : s ∈ 𝓝 x) :
    spanierGroup n X x ≤
      (HomotopyGroup.mapHom (x := (⟨x, mem_of_mem_nhds hs⟩ : s)) (y := x)
        (ContinuousMap.subtypeVal (s := s)) rfl).range := by
  obtain ⟨V_set, hVs, hVo, hxV⟩ := mem_nhds_iff.mp hs
  let V : Opens X := ⟨V_set, hVo⟩
  refine (spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt
    n hLC0 hTriv V hxV).trans ?_
  rintro _ ⟨a, rfl⟩
  let inc : C((V : Set X), s) := ContinuousMap.inclusion hVs
  refine ⟨HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X)))
    (y := (⟨x, mem_of_mem_nhds hs⟩ : s)) inc rfl a, ?_⟩
  exact DFunLike.congr_fun
    (HomotopyGroup.mapHom_comp (N := Fin n) (x := (⟨x, hxV⟩ : (V : Set X)))
      (y := (⟨x, mem_of_mem_nhds hs⟩ : s)) (z := x)
      (ContinuousMap.subtypeVal (s := s)) rfl inc rfl) a

/-- If `X` is simply connected, $LC^0$ at `x`, semilocally `π_n`-trivial at every `y ≠ x`, and
`n`-homotopically Hausdorff at `x`, then `spanierGroup n X x = ⊥`. -/
theorem spanierGroup_eq_bot_of_isHomotopicallyHausdorffAt_of_isolated
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] {x : X}
    (hLC0 : IsLCAt 0 X x) (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y)
    (hHH : IsHomotopicallyHausdorffAt n X x) :
    spanierGroup n X x = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact fun g hg ↦ hHH g fun V hxV ↦
    spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt n hLC0 hTriv V hxV hg

/-- On a simply connected space `X` that is $LC^0$ at `x` and semilocally `π_n`-trivial away from
`x`, triviality of `spanierGroup n X x` is equivalent to `IsHomotopicallyHausdorffAt n X x`. -/
theorem spanierGroup_eq_bot_iff_isHomotopicallyHausdorffAt_of_isolated
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] {x : X}
    (hLC0 : IsLCAt 0 X x) (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y) :
    spanierGroup n X x = ⊥ ↔ IsHomotopicallyHausdorffAt n X x :=
  ⟨isHomotopicallyHausdorffAt_of_spanierGroup_eq_bot,
    spanierGroup_eq_bot_of_isHomotopicallyHausdorffAt_of_isolated n hLC0 hTriv⟩

end IsolatedBadPoint

/-! ### Remark 5.5: Spanier topology and shape topology on `π_n(X, x₀)` -/

section GroupTopologies

/-- General `GroupFilterBasis` constructed from a nonempty cofinally-directed family of normal
subgroups `{N_j | j ∈ J}` of a group `G`. -/
@[instance_reducible]
def normalSubgroupGroupFilterBasis {G : Type u} [Group G] {J : Type v} [Nonempty J]
    (N : J → Subgroup G) [hN : ∀ j, (N j).Normal]
    (hdir : ∀ j₁ j₂ : J, ∃ k : J, N k ≤ N j₁ ⊓ N j₂) : GroupFilterBasis G where
  sets := Set.range fun j : J ↦ (N j : Set G)
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨j₁, rfl⟩ ⟨j₂, rfl⟩
    obtain ⟨k, hk⟩ := hdir j₁ j₂
    exact ⟨(N k : Set G), Set.mem_range_self k, fun g hg ↦
      ⟨(le_inf_iff.mp hk).1 hg, (le_inf_iff.mp hk).2 hg⟩⟩
  one' := by rintro _ ⟨j, rfl⟩; exact (N j).one_mem
  mul' := by
    rintro _ ⟨j, rfl⟩
    refine ⟨(N j : Set G), Set.mem_range_self j, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (N j).mul_mem ha hb
  inv' := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(N j : Set G), Set.mem_range_self j, fun a ha ↦ (N j).inv_mem ha⟩
  conj' := by
    rintro g₀ _ ⟨j, rfl⟩
    exact ⟨(N j : Set G), Set.mem_range_self j, fun a ha ↦ (hN j).conj_mem a ha g₀⟩

/-- Left cosets `g N_j` form a neighborhood basis of `g` in the topology induced by
`normalSubgroupGroupFilterBasis`. -/
theorem hasBasis_nhds_normalSubgroupGroupFilterBasis {G : Type u} [Group G] {J : Type v}
    [Nonempty J] (N : J → Subgroup G) [∀ j, (N j).Normal]
    (hdir : ∀ j₁ j₂ : J, ∃ k : J, N k ≤ N j₁ ⊓ N j₂) (g : G) :
    (@nhds G (normalSubgroupGroupFilterBasis N hdir).topology g).HasBasis
      (fun _ : J ↦ True) (fun j : J ↦ (g * ·) '' (N j : Set G)) := by
  let B := normalSubgroupGroupFilterBasis N hdir
  refine Filter.hasBasis_iff.mpr fun s ↦ ?_
  rw [(B.nhds_hasBasis g).mem_iff]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hsub⟩
    exact ⟨j, trivial, hsub⟩
  · rintro ⟨j, -, hsub⟩
    exact ⟨(N j : Set G), Set.mem_range_self j, hsub⟩

/-- The topology of `normalSubgroupGroupFilterBasis` agrees with the topology generated by all left
cosets `{g N_j | j ∈ J, g ∈ G}` as a basis. -/
theorem topology_normalSubgroupGroupFilterBasis_eq_generateFrom {G : Type u} [Group G]
    {J : Type v} [Nonempty J] (N : J → Subgroup G) [∀ j, (N j).Normal]
    (hdir : ∀ j₁ j₂ : J, ∃ k : J, N k ≤ N j₁ ⊓ N j₂) :
    (normalSubgroupGroupFilterBasis N hdir).topology =
      TopologicalSpace.generateFrom
        {s : Set G | ∃ (g : G) (j : J), s = (g * ·) '' (N j : Set G)} := by
  let t := (normalSubgroupGroupFilterBasis N hdir).topology
  let Bset : Set (Set G) := {s : Set G | ∃ (g : G) (j : J), s = (g * ·) '' (N j : Set G)}
  have hbasis := hasBasis_nhds_normalSubgroupGroupFilterBasis N hdir
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨g, j, rfl⟩
    rw [@isOpen_iff_mem_nhds G t]
    rintro _ ⟨h, hh, rfl⟩
    refine (hbasis (g * h)).mem_iff.mpr ⟨j, trivial, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨h * k, (N j).mul_mem hh hk, (mul_assoc g h k).symm⟩
  · intro O hO
    rw [@isOpen_iff_mem_nhds G t] at hO
    have hcov : O = ⋃ g ∈ O, (g * ·) ''
        (N (Classical.choose ((hbasis g).mem_iff.mp (hO g ‹_›))) : Set G) := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun hxO ↦ ⟨x, hxO, 1, (N _).one_mem, mul_one x⟩, ?_⟩
      rintro ⟨g, hgO, hmem⟩
      exact (Classical.choose_spec ((hbasis g).mem_iff.mp (hO g hgO))).2 hmem
    let _ : TopologicalSpace G := TopologicalSpace.generateFrom Bset
    rw [hcov]
    exact isOpen_iUnion fun g ↦
      isOpen_iUnion fun _ ↦ isOpen_generateFrom_of_mem (g := Bset) ⟨g, _, rfl⟩

/-- The topology of `normalSubgroupGroupFilterBasis` is Hausdorff if and only if `⨅ j, N j = ⊥`. -/
theorem t2Space_normalSubgroupGroupFilterBasis_iff {G : Type u} [Group G] {J : Type v}
    [Nonempty J] (N : J → Subgroup G) [∀ j, (N j).Normal]
    (hdir : ∀ j₁ j₂ : J, ∃ k : J, N k ≤ N j₁ ⊓ N j₂) :
    @T2Space G (normalSubgroupGroupFilterBasis N hdir).topology ↔ (⨅ j : J, N j) = ⊥ := by
  let B := normalSubgroupGroupFilterBasis N hdir
  let _ : TopologicalSpace G := B.topology
  rw [B.t2Space_iff_sInter_subset rfl, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg ↦ h ?_, fun h g hg ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact Subgroup.mem_iInf.mp hg j
  · exact mem_singleton_iff.mpr (h g (Subgroup.mem_iInf.mpr fun j ↦ hg _ (Set.mem_range_self j)))

private instance instNormalFinsetInf {G : Type u} [Group G] {ι : Type v} (S : Finset ι)
    (f : ι → Subgroup G) [hf : ∀ i, (f i).Normal] : (S.inf f).Normal where
  conj_mem n hn g := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S' _ ih =>
      rw [Finset.inf_insert, Subgroup.mem_inf] at hn ⊢
      exact ⟨(hf i).conj_mem n hn.1 g, ih hn.2⟩

private theorem mem_finset_inf_subgroup {G : Type u} [Group G] {ι : Type v} (S : Finset ι)
    (f : ι → Subgroup G) {g : G} :
    g ∈ S.inf f ↔ ∀ i ∈ S, g ∈ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S' _ ih => simp [Finset.inf_insert, ih]

/-- `GroupFilterBasis` on `π_n(X, x₀)` formed by the relative Spanier subgroups
`{π_n^{Sp}(𝒰, x₀) | 𝒰 ∈ O(X)}`. -/
@[instance_reducible]
def spanierGroupFilterBasis (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    GroupFilterBasis (π_ n X x₀) :=
  normalSubgroupGroupFilterBasis (fun 𝒰 : OpenCover X ↦ relSpanierGroup n 𝒰 x₀) fun 𝒰₁ 𝒰₂ ↦
    ⟨𝒰₁.inter 𝒰₂, le_inf (relSpanierGroup_mono n (𝒰₁.inter_refines_left 𝒰₂) x₀)
      (relSpanierGroup_mono n (𝒰₁.inter_refines_right 𝒰₂) x₀)⟩

/-- The *Spanier topology* on `π_n(X, x₀)`, generated by left cosets of relative Spanier subgroups
`π_n^{Sp}(𝒰, x₀)` for `𝒰 ∈ O(X)`. -/
@[instance_reducible]
def spanierTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (π_ n X x₀) :=
  (spanierGroupFilterBasis n X x₀).topology

/-- `GroupFilterBasis` on `π_n(X, x₀)` formed by finite intersections of canonical nerve-map
kernels `ker(p_{𝒰#})` over `(𝒰, U₀) ∈ Λ`. -/
@[instance_reducible]
def shapeGroupFilterBasis (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    GroupFilterBasis (π_ n X x₀) :=
  normalSubgroupGroupFilterBasis
    (fun S : Finset (NormalPointedOpenCover X x₀) ↦
      S.inf fun 𝒰 ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker)
    fun S₁ S₂ ↦ by
      classical
      exact ⟨S₁ ∪ S₂, by rw [Finset.inf_union]⟩

/-- The *shape topology* on `π_n(X, x₀)`, generated by left cosets of canonical nerve-map kernels
`ker(p_{𝒰#})` over `(𝒰, U₀) ∈ Λ`. -/
@[instance_reducible]
def shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (π_ n X x₀) :=
  (shapeGroupFilterBasis n X x₀).topology

/-- The inverse-limit topology on `π̌_n(X, x₀) = ShapeHomotopyGroup n X x₀` induced from the
product `∏_{𝒰 ∈ Λ} π_n(|N(𝒰)|, [U₀])` where each factor carries the discrete topology `⊥`. -/
@[instance_reducible]
def shapeLimitTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (ShapeHomotopyGroup n X x₀) :=
  TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace (NormalPointedOpenCover X x₀)
      (fun 𝒰 ↦ HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex) (fun _ ↦ ⊥))

/-- `π_n(X, x₀)` is a topological group with respect to `spanierTopology n X x₀`. -/
theorem isTopologicalGroup_spanierTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : @IsTopologicalGroup (π_ n X x₀) (spanierTopology n X x₀) _ :=
  (spanierGroupFilterBasis n X x₀).isTopologicalGroup

/-- `π_n(X, x₀)` is a topological group with respect to `shapeTopology n X x₀`. -/
theorem isTopologicalGroup_shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : @IsTopologicalGroup (π_ n X x₀) (shapeTopology n X x₀) _ :=
  (shapeGroupFilterBasis n X x₀).isTopologicalGroup

/-- `π̌_n(X, x₀)` is a topological group with respect to the inverse-limit topology
`shapeLimitTopology n X x₀`. -/
theorem isTopologicalGroup_shapeLimitTopology (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    @IsTopologicalGroup (ShapeHomotopyGroup n X x₀) (shapeLimitTopology n X x₀) _ := by
  let Λ := NormalPointedOpenCover X x₀
  let P : Λ → Type u := fun 𝒰 ↦ HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex
  let tP : ∀ 𝒰 : Λ, TopologicalSpace (P 𝒰) := fun _ ↦ ⊥
  have hTG : ∀ 𝒰 : Λ, @IsTopologicalGroup (P 𝒰) (tP 𝒰) _ := fun 𝒰 ↦ by
    let _ : TopologicalSpace (P 𝒰) := ⊥
    have _ : DiscreteTopology (P 𝒰) := ⟨rfl⟩
    exact { continuous_mul := continuous_of_discreteTopology
            continuous_inv := continuous_of_discreteTopology }
  let _ : TopologicalSpace (∀ 𝒰 : Λ, P 𝒰) := @Pi.topologicalSpace Λ P tP
  have _ : IsTopologicalGroup (∀ 𝒰 : Λ, P 𝒰) := @Pi.isTopologicalGroup Λ P tP _ hTG
  let _ : TopologicalSpace (ShapeHomotopyGroup n X x₀) := shapeLimitTopology n X x₀
  exact Topology.IsInducing.isTopologicalGroup (shapeHomotopySubgroup n X x₀).subtype ⟨rfl⟩

/-- The inverse-limit topology `shapeLimitTopology n X x₀` on `π̌_n(X, x₀)` is Hausdorff. -/
theorem t2Space_shapeLimitTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : @T2Space (ShapeHomotopyGroup n X x₀) (shapeLimitTopology n X x₀) := by
  let Λ := NormalPointedOpenCover X x₀
  let P : Λ → Type u := fun 𝒰 ↦ HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex
  let tP : ∀ 𝒰 : Λ, TopologicalSpace (P 𝒰) := fun _ ↦ ⊥
  have hT2 : ∀ 𝒰 : Λ, @T2Space (P 𝒰) (tP 𝒰) := fun 𝒰 ↦ by
    let _ : TopologicalSpace (P 𝒰) := ⊥
    have _ : DiscreteTopology (P 𝒰) := ⟨rfl⟩
    exact inferInstance
  let _ : TopologicalSpace (∀ 𝒰 : Λ, P 𝒰) := @Pi.topologicalSpace Λ P tP
  have _ : T2Space (∀ 𝒰 : Λ, P 𝒰) := @Pi.t2Space Λ P tP hT2
  let _ : TopologicalSpace (ShapeHomotopyGroup n X x₀) := shapeLimitTopology n X x₀
  exact T2Space.of_injective_continuous Subtype.val_injective continuous_induced_dom

/-- Left cosets `g · π_n^{Sp}(𝒰, x₀)` (`𝒰 ∈ O(X)`) form a neighborhood basis of `g` in
`spanierTopology n X x₀`. -/
theorem hasBasis_nhds_spanierTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) (g : π_ n X x₀) :
    (@nhds (π_ n X x₀) (spanierTopology n X x₀) g).HasBasis
      (fun _ : OpenCover X ↦ True)
      (fun 𝒰 : OpenCover X ↦ (g * ·) '' (relSpanierGroup n 𝒰 x₀ : Set (π_ n X x₀))) :=
  hasBasis_nhds_normalSubgroupGroupFilterBasis _ _ g

/-- Relative Spanier groups `π_n^{Sp}(𝒰, x₀)` (`𝒰 ∈ O(X)`) form a neighborhood basis of `1` in
`spanierTopology n X x₀`. -/
theorem hasBasis_nhds_one_spanierTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    (@nhds (π_ n X x₀) (spanierTopology n X x₀) 1).HasBasis
      (fun _ : OpenCover X ↦ True)
      (fun 𝒰 : OpenCover X ↦ (relSpanierGroup n 𝒰 x₀ : Set (π_ n X x₀))) := by
  simpa only [one_mul, Set.image_id'] using hasBasis_nhds_spanierTopology n X x₀ 1

/-- `spanierTopology n X x₀` is generated by the left cosets `{g · π_n^{Sp}(𝒰, x₀)}` as a
topological basis. -/
theorem spanierTopology_eq_generateFrom_leftCosets (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    spanierTopology n X x₀ =
      TopologicalSpace.generateFrom
        {s : Set (π_ n X x₀) | ∃ (g : π_ n X x₀) (𝒰 : OpenCover X),
          s = (g * ·) '' (relSpanierGroup n 𝒰 x₀ : Set (π_ n X x₀))} :=
  topology_normalSubgroupGroupFilterBasis_eq_generateFrom _ _

/-- Finite-intersection neighborhood basis of `g` in `shapeTopology n X x₀`. -/
theorem hasBasis_nhds_shapeTopology_finset (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) (g : π_ n X x₀) :
    (@nhds (π_ n X x₀) (shapeTopology n X x₀) g).HasBasis
      (fun _ : Finset (NormalPointedOpenCover X x₀) ↦ True)
      (fun S ↦ (g * ·) ''
        ((S.inf fun 𝒰 ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker : Subgroup (π_ n X x₀)) :
          Set (π_ n X x₀))) :=
  hasBasis_nhds_normalSubgroupGroupFilterBasis _ _ g

/-- Every finite intersection of canonical nerve-map kernels contains the kernel `ker(p_{𝒲#})` of a
single normal pointed open cover `𝒲 ∈ Λ`. -/
theorem exists_ker_canonicalHom_le_finset_inf (n : ℕ) [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    (S : Finset (NormalPointedOpenCover X x₀)) :
    ∃ 𝒲 : NormalPointedOpenCover X x₀,
      (𝒲.1.canonicalHom 𝒲.2 n).ker ≤ S.inf fun 𝒰 ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨default, by simp⟩
  | insert 𝒰 S' _ ih =>
    obtain ⟨𝒲₀, h𝒲₀⟩ := ih
    let 𝒲 := 𝒰.inter 𝒲₀
    refine ⟨𝒲, ?_⟩
    rw [Finset.inf_insert, le_inf_iff]
    refine ⟨fun a ha ↦ ?_, le_trans (fun a ha ↦ ?_) h𝒲₀⟩
    · rw [MonoidHom.mem_ker] at ha ⊢
      rw [← PointedOpenCover.bondingHom_canonicalHom_apply (𝒰.inter_refines_left 𝒲₀) 𝒲.2 𝒰.2 a,
        ha, map_one]
    · rw [MonoidHom.mem_ker] at ha ⊢
      rw [← PointedOpenCover.bondingHom_canonicalHom_apply (𝒰.inter_refines_right 𝒲₀) 𝒲.2 𝒲₀.2 a,
        ha, map_one]

/-- Single-cover left cosets `g · ker(p_{𝒰#})` (`𝒰 ∈ Λ`) form a neighborhood basis of `g` in
`shapeTopology n X x₀`. -/
theorem hasBasis_nhds_shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) (g : π_ n X x₀) :
    (@nhds (π_ n X x₀) (shapeTopology n X x₀) g).HasBasis
      (fun _ : NormalPointedOpenCover X x₀ ↦ True)
      (fun 𝒰 : NormalPointedOpenCover X x₀ ↦
        (g * ·) '' ((𝒰.1.canonicalHom 𝒰.2 n).ker : Set (π_ n X x₀))) := by
  refine Filter.hasBasis_iff.mpr fun s ↦ ?_
  rw [(hasBasis_nhds_shapeTopology_finset n X x₀ g).mem_iff]
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨𝒲, h𝒲⟩ := exists_ker_canonicalHom_le_finset_inf n S
    exact ⟨𝒲, trivial, (Set.image_mono (SetLike.coe_subset_coe.mpr h𝒲)).trans hS⟩
  · rintro ⟨𝒰, -, h𝒰⟩
    exact ⟨{𝒰}, trivial, by simpa using h𝒰⟩

/-- The kernels `ker(p_{𝒰#})` (`𝒰 ∈ Λ`) form a neighborhood basis of `1` in
`shapeTopology n X x₀`. -/
theorem hasBasis_nhds_one_shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    (@nhds (π_ n X x₀) (shapeTopology n X x₀) 1).HasBasis
      (fun _ : NormalPointedOpenCover X x₀ ↦ True)
      (fun 𝒰 : NormalPointedOpenCover X x₀ ↦
        ((𝒰.1.canonicalHom 𝒰.2 n).ker : Set (π_ n X x₀))) := by
  simpa only [one_mul, Set.image_id'] using hasBasis_nhds_shapeTopology n X x₀ 1

/-- `shapeTopology n X x₀` equals the topology generated by left cosets
`{g · ker(p_{𝒰#}) | 𝒰 ∈ Λ, g ∈ π_n(X, x₀)}`. -/
theorem shapeTopology_eq_generateFrom_leftCosets (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    shapeTopology n X x₀ =
      TopologicalSpace.generateFrom
        {s : Set (π_ n X x₀) | ∃ (g : π_ n X x₀) (𝒰 : NormalPointedOpenCover X x₀),
          s = (g * ·) '' ((𝒰.1.canonicalHom 𝒰.2 n).ker : Set (π_ n X x₀))} := by
  have hdir : ∀ 𝒰₁ 𝒰₂ : NormalPointedOpenCover X x₀, ∃ 𝒲 : NormalPointedOpenCover X x₀,
      (𝒲.1.canonicalHom 𝒲.2 n).ker ≤
        (𝒰₁.1.canonicalHom 𝒰₁.2 n).ker ⊓ (𝒰₂.1.canonicalHom 𝒰₂.2 n).ker := fun 𝒰₁ 𝒰₂ ↦ by
    classical
    simpa [Finset.inf_insert] using exists_ker_canonicalHom_le_finset_inf n ({𝒰₁, 𝒰₂} : Finset _)
  let B₁ := normalSubgroupGroupFilterBasis
    (fun 𝒰 : NormalPointedOpenCover X x₀ ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker) hdir
  have heq : shapeTopology n X x₀ = B₁.topology := by
    rw [TopologicalSpace.ext_iff_nhds]
    intro g
    exact (hasBasis_nhds_shapeTopology n X x₀ g).eq_of_same_basis
      (hasBasis_nhds_normalSubgroupGroupFilterBasis _ hdir g)
  exact heq.trans (topology_normalSubgroupGroupFilterBasis_eq_generateFrom _ hdir)

/-- `shapeTopology n X x₀` is the initial topology induced by `Ψ_n : π_n(X, x₀) → π̌_n(X, x₀)`
from the inverse-limit topology `shapeLimitTopology n X x₀`. -/
theorem shapeTopology_eq_induced_shapeHomotopyHom (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    shapeTopology n X x₀ =
      TopologicalSpace.induced (shapeHomotopyHom n X x₀) (shapeLimitTopology n X x₀) := by
  rw [TopologicalSpace.ext_iff_nhds]
  intro g
  let Λ := NormalPointedOpenCover X x₀
  let P : Λ → Type u := fun 𝒰 ↦ HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex
  let tP : ∀ 𝒰 : Λ, TopologicalSpace (P 𝒰) := fun _ ↦ ⊥
  let φ : π_ n X x₀ → ∀ 𝒰 : Λ, P 𝒰 := Subtype.val ∘ shapeHomotopyHom n X x₀
  have hind : TopologicalSpace.induced (shapeHomotopyHom n X x₀) (shapeLimitTopology n X x₀) =
      TopologicalSpace.induced φ (@Pi.topologicalSpace Λ P tP) := by
    dsimp only [shapeLimitTopology, φ]; exact induced_compose
  rw [hind, @nhds_induced _ _ (@Pi.topologicalSpace Λ P tP) φ g,
    @nhds_pi Λ P tP (φ g)]
  have hdisc : ∀ 𝒰 : Λ, @nhds (P 𝒰) (tP 𝒰) (φ g 𝒰) = pure (φ g 𝒰) := fun 𝒰 ↦ by
    let _ : TopologicalSpace (P 𝒰) := ⊥
    have _ : DiscreteTopology (P 𝒰) := ⟨rfl⟩
    exact congrFun (nhds_discrete (P 𝒰)) (φ g 𝒰)
  simp_rw [hdisc]
  ext s
  rw [(hasBasis_nhds_shapeTopology_finset n X x₀ g).mem_iff, mem_comap]
  constructor
  · rintro ⟨S, -, hS⟩
    refine ⟨(S : Set Λ).pi fun 𝒰 ↦ {φ g 𝒰}, ?_, fun h hh ↦ hS ?_⟩
    · exact Filter.pi_mem_pi S.finite_toSet fun 𝒰 _ ↦ mem_pure.mpr rfl
    · refine ⟨g⁻¹ * h, (mem_finset_inf_subgroup S _).mpr fun 𝒰 h𝒰 ↦ ?_, mul_inv_cancel_left g h⟩
      have heq : 𝒰.1.canonicalHom 𝒰.2 n h = 𝒰.1.canonicalHom 𝒰.2 n g :=
        mem_singleton_iff.mp (hh 𝒰 h𝒰)
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  · rintro ⟨u, hu, hus⟩
    obtain ⟨S, t, htf, htu⟩ := Filter.mem_pi'.mp hu
    refine ⟨S, trivial, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    refine hus (htu fun 𝒰 h𝒰 ↦ ?_)
    have hk_ker : 𝒰.1.canonicalHom 𝒰.2 n k = 1 :=
      MonoidHom.mem_ker.mp ((mem_finset_inf_subgroup S _).mp hk 𝒰 h𝒰)
    have hmap : φ (g * k) 𝒰 = φ g 𝒰 := by
      change 𝒰.1.canonicalHom 𝒰.2 n (g * k) = 𝒰.1.canonicalHom 𝒰.2 n g
      rw [map_mul, hk_ker, mul_one]
    rw [hmap]
    exact mem_pure.mp (htf 𝒰)

/-- The canonical homomorphism `Ψ_n : π_n(X, x₀) → π̌_n(X, x₀)` is continuous from
`shapeTopology n X x₀` to `shapeLimitTopology n X x₀`. -/
theorem continuous_shapeHomotopyHom (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    Continuous[shapeTopology n X x₀, shapeLimitTopology n X x₀] (shapeHomotopyHom n X x₀) := by
  let _ : TopologicalSpace (π_ n X x₀) := shapeTopology n X x₀
  let _ : TopologicalSpace (ShapeHomotopyGroup n X x₀) := shapeLimitTopology n X x₀
  exact continuous_iff_le_induced.mpr (shapeTopology_eq_induced_shapeHomotopyHom n X x₀).le

private theorem exists_relSpanierGroup_le_finset_inf_ker (n : ℕ) [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} (S : Finset (NormalPointedOpenCover X x₀)) :
    ∃ 𝒱 : OpenCover X,
      relSpanierGroup n 𝒱 x₀ ≤ S.inf fun 𝒰 ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨OpenCover.univ X, by simp⟩
  | insert 𝒰 S' _ ih =>
    obtain ⟨𝒱₁, -, h𝒱₁⟩ := exists_refines_relSpanierGroup_le_ker_canonicalHom n 𝒰.1 𝒰.2
    obtain ⟨𝒱₂, h𝒱₂⟩ := ih
    refine ⟨𝒱₁.inter 𝒱₂, ?_⟩
    rw [Finset.inf_insert]
    exact le_inf ((relSpanierGroup_mono n (𝒱₁.inter_refines_left 𝒱₂) x₀).trans h𝒱₁)
      ((relSpanierGroup_mono n (𝒱₁.inter_refines_right 𝒱₂) x₀).trans h𝒱₂)

/-- The Spanier topology on `π_n(X, x₀)` is always finer than the shape topology (in Lean's
`TopologicalSpace` order, `t₁ ≤ t₂` means `t₁` is finer than `t₂`, i.e.,
`IsOpen[t₂] s → IsOpen[t₁] s`). -/
theorem spanierTopology_le_shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : spanierTopology n X x₀ ≤ shapeTopology n X x₀ := by
  refine le_of_nhds_le_nhds fun g s hs ↦ ?_
  obtain ⟨S, -, hS⟩ := (hasBasis_nhds_shapeTopology_finset n X x₀ g).mem_iff.mp hs
  obtain ⟨𝒱, h𝒱⟩ := exists_relSpanierGroup_le_finset_inf_ker n S
  exact (hasBasis_nhds_spanierTopology n X x₀ g).mem_iff.mpr
    ⟨𝒱, trivial, (Set.image_mono (SetLike.coe_subset_coe.mpr h𝒱)).trans hS⟩

/-- Every open subset of `π_n(X, x₀)` in `shapeTopology n X x₀` is open in
`spanierTopology n X x₀` (explicit open-set statement of `spanierTopology_le_shapeTopology`). -/
theorem isOpen_spanierTopology_of_isOpen_shapeTopology (n : ℕ) [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {s : Set (π_ n X x₀)}
    (hs : IsOpen[shapeTopology n X x₀] s) : IsOpen[spanierTopology n X x₀] s :=
  spanierTopology_le_shapeTopology n X x₀ s hs

/-- `(π_n(X, x₀), spanierTopology n X x₀)` is Hausdorff if and only if
`spanierGroup n X x₀ = ⊥`. -/
theorem t2Space_spanierTopology_iff_spanierGroup_eq_bot (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    @T2Space (π_ n X x₀) (spanierTopology n X x₀) ↔ spanierGroup n X x₀ = ⊥ := by
  rw [spanierGroup_def]
  exact t2Space_normalSubgroupGroupFilterBasis_iff _ _

/-- `(π_n(X, x₀), shapeTopology n X x₀)` is Hausdorff if and only if `(X, x₀)` is `π_n`-shape
injective. -/
theorem t2Space_shapeTopology_iff_isPiShapeInjective (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] (x₀ : X) :
    @T2Space (π_ n X x₀) (shapeTopology n X x₀) ↔ IsPiShapeInjective n X x₀ := by
  change @T2Space (π_ n X x₀) (normalSubgroupGroupFilterBasis _ _).topology ↔ _
  rw [t2Space_normalSubgroupGroupFilterBasis_iff, isPiShapeInjective_iff_shapeKernel_eq_bot]
  have hker : (⨅ S : Finset (NormalPointedOpenCover X x₀),
      S.inf fun 𝒰 ↦ (𝒰.1.canonicalHom 𝒰.2 n).ker) = shapeKernel n X x₀ := by
    ext g
    rw [Subgroup.mem_iInf, mem_shapeKernel_iff_forall_normal]
    refine ⟨fun h 𝒰 ↦ ?_, fun h S ↦ (mem_finset_inf_subgroup S _).mpr fun 𝒰 _ ↦ h 𝒰⟩
    simpa using h {𝒰}
  rw [hker]

end GroupTopologies

/-! ### Non-vacuity on Euclidean unit spheres `S^d` -/

section SphereNonVacuity

/-- For every `n ≥ 1`, `π_n(S^n, d₀)` is nontrivial. -/
theorem nontrivial_homotopyGroup_sphere (n : ℕ) [NeZero n] :
    Nontrivial (π_ n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (TauCeti.sphereNorthPole n)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let d₀ := TauCeti.sphereNorthPole n
  let γ : Ω^ (Fin n) S d₀ := (GenLoop.sphereEquiv n S d₀).symm ⟨ContinuousMap.id S, rfl⟩
  refine ⟨⟨(⟦γ⟧ : π_ n S d₀), 1, fun heq ↦ ?_⟩⟩
  have hsph : GenLoop.toSphere γ = ContinuousMap.id S :=
    (GenLoop.coe_sphereEquiv_apply γ).symm.trans
      (congrArg Subtype.val
        ((GenLoop.sphereEquiv n S d₀).apply_symm_apply ⟨ContinuousMap.id S, rfl⟩))
  have hnull := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere γ).mp heq
  rw [hsph] at hnull
  exact TauCeti.not_contractibleSpace_sphere ((contractible_iff_id_nullhomotopic S).mpr hnull)

/-- Every Euclidean unit sphere `S^d` (`d ≥ 0`) is `n`-homotopically Hausdorff for all `n ≥ 1`. -/
theorem isHomotopicallyHausdorff_sphere (d n : ℕ) [NeZero n] :
    IsHomotopicallyHausdorff n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  (isLC_top_sphere d).isHomotopicallyHausdorff le_top

/-- On every Euclidean unit sphere `S^d`, the Spanier topology on `π_n(S^d, x₀)` is Hausdorff. -/
theorem t2Space_spanierTopology_sphere (d n : ℕ) [NeZero n]
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    @T2Space (π_ n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀)
      (spanierTopology n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀) :=
  (t2Space_spanierTopology_iff_spanierGroup_eq_bot n _ x₀).mpr
    (spanierGroup_eq_bot_of_isSemilocallyPiTrivial n x₀
      ((isLC_top_sphere d).isSemilocallyPiTrivial le_top))

/-- Joint intended-domain witness for the isolated-point Spanier-group criterion on `S^n`
(`2 ≤ n`), where `S^n` is simply connected, compact, Hausdorff, and $LC^\infty$, and `π_n(S^n, d₀)`
is nontrivial. -/
theorem spanierGroup_sphere_eq_bot_via_isolated {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    spanierGroup n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (TauCeti.sphereNorthPole n) = ⊥ := by
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  exact spanierGroup_eq_bot_of_isHomotopicallyHausdorffAt_of_isolated n
    (((isLC_top_sphere n).isLCAt _).mono zero_le)
    (fun y _ ↦ ((isLC_top_sphere n).isLCAt y).isSemilocallyPiTrivialAt le_top)
    (isHomotopicallyHausdorff_sphere n n _)

end SphereNonVacuity

end Papers.arxiv_2208_06645
