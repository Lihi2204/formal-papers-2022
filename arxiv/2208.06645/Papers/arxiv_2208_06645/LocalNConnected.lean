module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import Papers.arxiv_2208_06645.SpanierDefs
public import Papers.arxiv_2208_06645.StarRefinement

import all Papers.arxiv_2208_06645.StarRefinement
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Local `n`-Connectedness and Comparison with $LC^n$ and Semilocal `n`-Connectedness

Pointwise and global local `n`-connectedness (neighborhood bases of `n`-connected open sets) and
the hierarchy

$$\text{locally } n\text{-connected} \implies LC^n \implies \text{semilocally } n\text{-connected}$$

from Section 1 (line 196) and Section 4 (lines 394–395) of Aceti–Brazas (`arXiv:2208.06645v1`),
built on `TopologicalSpace.IsNConnected` from
`PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead`:

- `IsLocallyNConnectedAt` and `IsLocallyNConnected`, their monotonicity in `n`, inheritance by open
  subsets, and equivalence at `n = 0` with `LocallyPathConnectedSpace`.
- Pointwise and global implications from local `n`-connectedness to `IsLCAt (n : ℕ∞)` / `IsLC`
  and from local `n`-connectedness to `IsSemilocallyPiTrivialAt` / `IsSemilocallyPiTrivial` and
  `IsSemilocallyNConnectedAt` / `IsSemilocallyNConnected`.
- Local `n`-connectedness of spaces with open contractible neighborhood bases, Euclidean spaces
  $\mathbb{R}^d$, and Euclidean unit spheres $S^d \subseteq \mathbb{R}^{d+1}$ for all $d, n \in
  \mathbb{N}$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `IsLocallyNConnectedAt`, `IsLocallyNConnected`, `isLocallyNConnectedAt_def`,
  `isLocallyNConnected_def`, `IsLocallyNConnected.isLocallyNConnectedAt`,
  `IsLocallyNConnectedAt.mono`, `IsLocallyNConnected.mono`,
  `IsOpen.isLocallyNConnected`, `isLocallyNConnected_zero_iff_locallyPathConnectedSpace`:
  pointwise and global local `n`-connectedness and characterization at `n = 0`.
- `IsLocallyNConnectedAt.isLCAt`, `IsLocallyNConnected.isLC`,
  `IsLocallyNConnectedAt.isSemilocallyPiTrivialAt`, `IsLocallyNConnected.isSemilocallyPiTrivial`,
  `IsLocallyNConnectedAt.isSemilocallyNConnectedAt`,
  `IsLocallyNConnected.isSemilocallyNConnected`: pointwise and global comparison implications.
- `isLocallyNConnected_of_open_contractible_nhds`, `isLocallyNConnected_euclideanSpace`,
  `isLocallyNConnected_sphere`: open-contractible criterion and Euclidean / spherical witnesses.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 1, line 196; Section 4, lines 394–395).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter TopologicalSpace AbstractSimplicialComplex
open scoped Topology Topology.Homotopy

universe u

namespace Papers.arxiv_2208_06645

/-! ### Pointwise and global local `n`-connectedness -/

/-- A topological space `X` is locally `n`-connected at `x : X` (`n : ℕ`) if every neighborhood
`U ∈ 𝓝 x` contains an open neighborhood `V : Opens X` of `x` with `(V : Set X) ⊆ U` such that `V`
is `n`-connected (`TopologicalSpace.IsNConnected n V`). -/
def IsLocallyNConnectedAt (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ U ∧ TopologicalSpace.IsNConnected n V

/-- A topological space `X` is locally `n`-connected (`n : ℕ`) if it is locally `n`-connected at
every point `x : X`. -/
def IsLocallyNConnected (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsLocallyNConnectedAt n X x

theorem isLocallyNConnectedAt_def (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :
    IsLocallyNConnectedAt n X x =
      (∀ U ∈ 𝓝 x, ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ U ∧ TopologicalSpace.IsNConnected n V) := by
  rfl

theorem isLocallyNConnected_def (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsLocallyNConnected n X = ∀ x : X, IsLocallyNConnectedAt n X x := by
  rfl

section BasicAPI

variable {X : Type u} [TopologicalSpace X]

/-- Every point of a locally `n`-connected space satisfies `IsLocallyNConnectedAt n X x`. -/
theorem IsLocallyNConnected.isLocallyNConnectedAt {n : ℕ} (h : IsLocallyNConnected n X) (x : X) :
    IsLocallyNConnectedAt n X x :=
  h x

/-- Pointwise local `n`-connectedness is antitone in the connectivity bound `n`. -/
theorem IsLocallyNConnectedAt.mono {m n : ℕ} {x : X}
    (h : IsLocallyNConnectedAt n X x) (hmn : m ≤ n) : IsLocallyNConnectedAt m X x := by
  intro U hU
  obtain ⟨V, hxV, hVU, hVn⟩ := h U hU
  exact ⟨V, hxV, hVU, hVn.mono hmn⟩

/-- Global local `n`-connectedness is antitone in the connectivity bound `n`. -/
theorem IsLocallyNConnected.mono {m n : ℕ} (h : IsLocallyNConnected n X) (hmn : m ≤ n) :
    IsLocallyNConnected m X :=
  fun x ↦ (h x).mono hmn

/-- Every open subset of a locally `n`-connected space is locally `n`-connected. -/
theorem IsOpen.isLocallyNConnected {n : ℕ} {W : Set X} (hW : IsOpen W)
    (hX : IsLocallyNConnected n X) : IsLocallyNConnected n W := by
  intro x U hU
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hU
  have hWO : IsOpen ((Subtype.val : W → X) '' U₀) := hW.isOpenMap_subtype_val U₀ hU₀o
  obtain ⟨V, hxV, hVsub, hVn⟩ := hX x.1 ((Subtype.val : W → X) '' U₀)
    (hWO.mem_nhds ⟨x, hxU₀, rfl⟩)
  have hVW : (V : Set X) ⊆ W := hVsub.trans (Subtype.coe_image_subset W U₀)
  let V' : Opens W := ⟨Subtype.val ⁻¹' (V : Set X), V.2.preimage continuous_subtype_val⟩
  have hequiv : (V' : Set W) ≃ₜ (V : Set X) :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hVW y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨V', hxV, fun z hz ↦ ?_, hequiv.isNConnected_space_iff.mpr hVn⟩
  obtain ⟨z', hz'U₀, hz'eq⟩ := hVsub hz
  exact Subtype.val_injective hz'eq ▸ hU₀U hz'U₀

/-- A topological space `X` is locally `0`-connected if and only if it is locally path-connected
(`LocallyPathConnectedSpace X`). -/
theorem isLocallyNConnected_zero_iff_locallyPathConnectedSpace :
    IsLocallyNConnected 0 X ↔ LocallyPathConnectedSpace X := by
  constructor
  · intro h
    refine ⟨fun x ↦ Filter.hasBasis_self.mpr fun U hU ↦ ?_⟩
    obtain ⟨V, hxV, hVU, hV0⟩ := h x U hU
    have hpc : PathConnectedSpace V :=
      TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace.mp hV0
    exact ⟨V, V.2.mem_nhds hxV, isPathConnected_iff_pathConnectedSpace.mpr hpc, hVU⟩
  · intro _ x U hU
    obtain ⟨V, ⟨hVo, hxV, hVpc⟩, hVU⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp hU
    exact ⟨⟨V, hVo⟩, hxV, hVU,
      TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace.mpr
        (isPathConnected_iff_pathConnectedSpace.mp hVpc)⟩

end BasicAPI

/-! ### Implications to $LC^n$ and semilocal `n`-connectedness -/

section Implications

variable {X : Type u} [TopologicalSpace X]

/-- If `X` is locally `n`-connected at `x`, then `X` is $LC^n$ at `x` (`IsLCAt (n : ℕ∞) X x`). -/
theorem IsLocallyNConnectedAt.isLCAt {n : ℕ} {x : X}
    (h : IsLocallyNConnectedAt n X x) : IsLCAt (n : ℕ∞) X x := by
  rw [isLCAt_def]
  intro U hU
  obtain ⟨V, hxV, hVU, hVn⟩ := h U hU
  refine ⟨(V : Set X), V.2.mem_nhds hxV, hVU, fun k hk f hfV ↦ ?_⟩
  have hkn : k ≤ n := WithTop.coe_le_coe.mp hk
  let fV : C(Realization (standardSuccSimplexBoundary k), V) :=
    ⟨fun z ↦ ⟨f z, hfV (mem_range_self z)⟩, f.continuous.subtype_mk _⟩
  rcases k with _ | d
  · have hpc : PathConnectedSpace V := hVn.pathConnectedSpace
    let v₀ := vertex (standardSuccSimplexBoundary 0) 0
    let v₁ := vertex (standardSuccSimplexBoundary 0) 1
    let γ : Path (fV v₀) (fV v₁) := PathConnectedSpace.somePath (fV v₀) (fV v₁)
    let gV : C(Realization (⊤ : AbstractSimplicialComplex (Fin 2)), V) :=
      ⟨γ ∘ realizationOneSimplexHomeomorphUnitInterval,
        γ.continuous.comp realizationOneSimplexHomeomorphUnitInterval.continuous⟩
    let g : C(Realization (⊤ : AbstractSimplicialComplex (Fin 2)), X) :=
      (ContinuousMap.subtypeVal (s := (V : Set X))).comp gV
    refine ⟨g, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hVU (gV w).2
    · ext z
      rcases eq_vertex_zero_or_one_of_boundaryZero z with rfl | rfl <;>
        simp [g, gV, fV, v₀, v₁] <;> rfl
  · let y₀ : V := fV (standardSuccSimplexBoundaryOrigin (d + 1))
    have hsub : Subsingleton (π_ (d + 1) V y₀) := hVn.subsingleton_homotopyGroup hkn y₀
    have hfV_null : fV.Nullhomotopic :=
      (mk_genLoopOfSimplexBoundaryMap_eq_one_iff_nullhomotopic fV rfl).mp (hsub.elim _ _)
    obtain ⟨gV, hgV⟩ := exists_standardSimplex_extension_of_nullhomotopic fV hfV_null
    let g : C(Realization (standardSimplex (d + 2)), X) :=
      (ContinuousMap.subtypeVal (s := (V : Set X))).comp gV
    refine ⟨g, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hVU (gV w).2
    · ext z
      exact congrArg Subtype.val (DFunLike.congr_fun hgV z)

/-- Every locally `n`-connected space is $LC^n$ (`IsLC (n : ℕ∞) X`). -/
theorem IsLocallyNConnected.isLC {n : ℕ} (h : IsLocallyNConnected n X) : IsLC (n : ℕ∞) X := by
  rw [isLC_def]
  exact fun x ↦ (h x).isLCAt

private theorem nullhomotopic_sphere_of_extension {k : ℕ} {U : Opens X}
    (hext : ∀ fB : C(Realization (standardSuccSimplexBoundary k), X), Set.range fB ⊆ U →
      ∃ g : C(Realization (standardSimplex (k + 1)), X),
        g.comp (realizationContinuousMap le_top) = fB)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, (U : Set X))) :
    ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic := by
  have hball : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcontr : ContractibleSpace (Realization (standardSimplex (k + 1))) :=
    (realizationTopHomeomorphClosedBall (k + 1)).contractibleSpace
  let e := pointedSimplexBoundaryHomeomorphSphere k
  let fX : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
    (ContinuousMap.subtypeVal (s := (U : Set X))).comp f
  let fB : C(Realization (standardSuccSimplexBoundary k), X) :=
    fX.comp (e : C(Realization (standardSuccSimplexBoundary k),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  obtain ⟨g, hgf⟩ := hext fB (by rintro _ ⟨z, rfl⟩; exact (f (e z)).2)
  have hfB_null : fB.Nullhomotopic :=
    hgf ▸ ((id_nullhomotopic _).comp_right g).comp_left (realizationContinuousMap le_top)
  have hfX_eq : fX = fB.comp (e.symm :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        Realization (standardSuccSimplexBoundary k))) := by ext z; simp [fB, e]
  change fX.Nullhomotopic
  rw [hfX_eq]
  exact hfB_null.comp_left _

/-- If `X` is locally `n`-connected at `x`, then `X` is semilocally `n`-connected at `x`. -/
theorem IsLocallyNConnectedAt.isSemilocallyNConnectedAt {n : ℕ} {x : X}
    (h : IsLocallyNConnectedAt n X x) : IsSemilocallyNConnectedAt n X x := by
  rw [isSemilocallyNConnectedAt_def]
  obtain ⟨V, hVo, hxV, -, hext⟩ := isLCAt_iff_isOpen.mp h.isLCAt univ isOpen_univ (mem_univ x)
  refine ⟨⟨V, hVo⟩, hxV, fun k hk f ↦ nullhomotopic_sphere_of_extension (fun fB hfB ↦ ?_) f⟩
  obtain ⟨g, -, hgf⟩ := hext k (WithTop.coe_le_coe.mpr hk) fB hfB
  exact ⟨g, hgf⟩

/-- Every locally `n`-connected space is semilocally `n`-connected. -/
theorem IsLocallyNConnected.isSemilocallyNConnected {n : ℕ}
    (h : IsLocallyNConnected n X) : IsSemilocallyNConnected n X := by
  rw [isSemilocallyNConnected_def]
  exact fun x ↦ (h x).isSemilocallyNConnectedAt

/-- If `X` is locally `n`-connected at `x` and `k ≤ n`, then `X` is semilocally `π_k`-trivial at
`x`. -/
theorem IsLocallyNConnectedAt.isSemilocallyPiTrivialAt {k n : ℕ} {x : X}
    (h : IsLocallyNConnectedAt n X x) (hkn : k ≤ n) : IsSemilocallyPiTrivialAt k X x := by
  obtain ⟨U, hxU, hU⟩ := Eq.mp (isSemilocallyNConnectedAt_def n X x) h.isSemilocallyNConnectedAt
  rw [isSemilocallyPiTrivialAt_def]
  exact ⟨U, hxU, hU k hkn⟩

/-- Every locally `n`-connected space is semilocally `π_k`-trivial for all `k ≤ n`. -/
theorem IsLocallyNConnected.isSemilocallyPiTrivial {k n : ℕ}
    (h : IsLocallyNConnected n X) (hkn : k ≤ n) : IsSemilocallyPiTrivial k X := by
  rw [isSemilocallyPiTrivial_def]
  exact fun x ↦ (h x).isSemilocallyPiTrivialAt hkn

end Implications

/-! ### Open-contractible criterion and Euclidean / spherical witnesses -/

private theorem isNConnected_of_contractibleSpace (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ContractibleSpace Y] : TopologicalSpace.IsNConnected n Y :=
  (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace
    (ContinuousMap.const Y (0 : ℝ))).isNConnected_space_iff.mpr
    (TopologicalSpace.isNConnected_of_topologicalVectorSpace n ℝ)

/-- Any topological space in which every neighborhood of every point contains a contractible open
neighborhood of that point is locally `n`-connected for every `n : ℕ`. -/
theorem isLocallyNConnected_of_open_contractible_nhds (n : ℕ) {X : Type u} [TopologicalSpace X]
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ U ∧ ContractibleSpace V) :
    IsLocallyNConnected n X := by
  intro x U hU
  obtain ⟨V, hxV, hVU, hVc⟩ := h x U hU
  exact ⟨V, hxV, hVU, @isNConnected_of_contractibleSpace n V _ hVc⟩

/-- Every finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` is locally `n`-connected
for all `d, n : ℕ`. -/
theorem isLocallyNConnected_euclideanSpace (d n : ℕ) :
    IsLocallyNConnected n (EuclideanSpace ℝ (Fin d)) := by
  refine isLocallyNConnected_of_open_contractible_nhds n fun x U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hc : ContractibleSpace (Metric.ball x r) :=
    (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩
  exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hrU, hc⟩

private theorem isLocallyNConnected_of_chartedSpace_euclideanSpace (d n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    IsLocallyNConnected n M := by
  refine isLocallyNConnected_of_open_contractible_nhds n fun x U hU ↦ ?_
  let H := EuclideanSpace ℝ (Fin d)
  let e := chartAt H x
  have hmem : e.symm ⁻¹' U ∩ e.target ∈ 𝓝 (e x) := by
    have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
      rw [← Filter.mem_map, e.symm_map_nhds_eq (mem_chart_source H x)]
      exact hU
    exact Filter.inter_mem hU' (e.open_target.mem_nhds (mem_chart_target H x))
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
  have hBt : Metric.ball (e x) r ⊆ e.symm.source :=
    fun y hy ↦ by simpa only [OpenPartialHomeomorph.symm_source] using (hr_sub hy).2
  have hV_open : IsOpen (e.symm '' Metric.ball (e x) r) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hxV : x ∈ e.symm '' Metric.ball (e x) r :=
    ⟨e x, Metric.mem_ball_self hr, e.left_inv (mem_chart_source H x)⟩
  have hVU : e.symm '' Metric.ball (e x) r ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hr_sub hy).1
  have hB_contr : ContractibleSpace (Metric.ball (e x) r) :=
    (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
  have hV_contr : ContractibleSpace (e.symm '' Metric.ball (e x) r) :=
    (e.symm.homeomorphOfImageSubsetSource hBt rfl).contractibleSpace_iff.mp hB_contr
  exact ⟨⟨e.symm '' Metric.ball (e x) r, hV_open⟩, hxV, hVU, hV_contr⟩

/-- Every Euclidean unit sphere `S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`
(`d ≥ 0`) is locally `n`-connected for every `n : ℕ`. -/
theorem isLocallyNConnected_sphere (d n : ℕ) :
    IsLocallyNConnected n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  isLocallyNConnected_of_chartedSpace_euclideanSpace d n _

end Papers.arxiv_2208_06645

end

end
