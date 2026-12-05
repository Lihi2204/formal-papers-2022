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

public import Papers.arxiv_2208_06645.HomotopicallyHausdorff
public import Papers.arxiv_2208_06645.OntoLemma
public import Papers.arxiv_2208_06645.ShapeKernel

import all Papers.arxiv_2208_06645.CechShapeGroup
import all Papers.arxiv_2208_06645.HomotopicallyHausdorff
import all Papers.arxiv_2208_06645.SpanierGroup
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Čech Shape Homotopy Isomorphism, Isolated Non-Triviality, and Sphere Witnesses

Section 5 shape-kernel corollaries and Section 6 isomorphism theorems of Aceti–Brazas
(`arXiv:2208.06645v1`):

- **Corollary 5.4** (`shapeKernel` form, lines 495–497): on a simply connected, paracompact (in
  particular compact) Hausdorff, $LC^{n-1}$ space $X$ (`n ≥ 2`) that fails to be semilocally
  $\pi_n$-trivial at most at a single point $x \in X$, every $g \in \ker(\Psi_n)$ is represented in
  every neighborhood of $x$, and $n$-homotopical Hausdorffness at $x$ implies $\pi_n$-shape
  injectivity.
- **Remark 5.5** (equality of group topologies, line 517): on a paracompact Hausdorff $LC^{n-1}$
  space $X$, the Spanier topology and the shape topology on $\pi_n(X, x_0)$ coincide, and under the
  hypotheses of Theorem 1.2 the canonical map $\Psi_n$ is a homeomorphic group isomorphism onto
  $\check{\pi}_n(X, x_0)$ with its inverse-limit topology.
- **Theorem 1.2** (, lines 208–210, proof lines 549–552): on a paracompact
  Hausdorff $LC^{n-1}$ space $X$ that is semilocally $\pi_n$-trivial (`n ≥ 1`), the canonical
  homomorphism $\Psi_n : \pi_n(X, x_0) \to \check{\pi}_n(X, x_0)$ is a group isomorphism
  (`bijective_shapeHomotopyHom`, `shapeHomotopyMulEquiv`), generalizing the $LC^n$ theorem of
  Kozlowski–Segal (`bijective_shapeHomotopyHom_of_isLC`, `shapeHomotopyMulEquivOfIsLC`).
- **Intended-domain non-vacuity on Euclidean unit spheres $S^n$** (`n ≥ 1`): every hypothesis of
  Theorems 1.1 and 1.2 holds simultaneously on $S^n$ with nontrivial $\pi_n(S^n, d_0)$ and
  $\check{\pi}_n(S^n, d_0)$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `shapeKernel_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt`,
  `shapeKernel_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt`,
  `isPiShapeInjective_of_isHomotopicallyHausdorffAt_of_isolated`,
  `isPiShapeInjective_iff_isHomotopicallyHausdorffAt_of_isolated`,
  `shapeKernel_le_range_and_isPiShapeInjective_of_compact_isolated`: Corollary 5.4 on `shapeKernel`
  and `IsPiShapeInjective`.
- `spanierTopology_eq_shapeTopology`: Remark 5.5 equality of Spanier and shape topologies on
  paracompact Hausdorff $LC^{n-1}$ spaces.
- `injective_shapeHomotopyHom`, `surjective_shapeHomotopyHom`, `bijective_shapeHomotopyHom`,
  `shapeHomotopyMulEquiv`: Theorem 1.2.
- `bijective_shapeHomotopyHom_of_isLC`, `shapeHomotopyMulEquivOfIsLC`: Kozlowski–Segal $LC^n$
  corollary.
- `nontrivial_shapeHomotopyGroup_sphere`, `sphere_theorems_nonvacuous`: intended-domain non-vacuity
  on $S^n$.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 1, , lines 206–210; Section 5, lines 495–518; Section 6, lines
  521–552).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter TopologicalSpace AbstractSimplicialComplex
open scoped Topology Topology.Homotopy

universe u

namespace Papers.arxiv_2208_06645

/-! ### Corollary 5.4: Shape kernel at an isolated non-semilocally-`π_n`-trivial point -/

section IsolatedBadPointShapeKernel

variable {X : Type u} [TopologicalSpace X]

/-- On a simply connected paracompact Hausdorff $LC^{n-1}$ space `X` (`n ≥ 1`) that is semilocally
`π_n`-trivial away from `x`, every element of `shapeKernel n X x` lifts to every open neighborhood
`V` of `x`. -/
theorem shapeKernel_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x : X}
    (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y) (V : Opens X) (hxV : x ∈ V) :
    shapeKernel n X x ≤
      (HomotopyGroup.mapHom (x := (⟨x, hxV⟩ : (V : Set X))) (y := x)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl).range := by
  rw [← spanierGroup_eq_shapeKernel n X hLC x]
  exact spanierGroup_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt n
    ((hLC.isLCAt x).mono zero_le) hTriv V hxV

/-- Neighborhood-filter variant of
`shapeKernel_le_range_mapHom_nhds_of_forall_ne_isSemilocallyPiTrivialAt` for any neighborhood
`s ∈ 𝓝 x`. -/
theorem shapeKernel_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x : X}
    (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y) {s : Set X} (hs : s ∈ 𝓝 x) :
    shapeKernel n X x ≤
      (HomotopyGroup.mapHom (x := (⟨x, mem_of_mem_nhds hs⟩ : s)) (y := x)
        (ContinuousMap.subtypeVal (s := s)) rfl).range := by
  rw [← spanierGroup_eq_shapeKernel n X hLC x]
  exact spanierGroup_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt n
    ((hLC.isLCAt x).mono zero_le) hTriv hs

/-- Partial converse of `IsPiShapeInjective → IsHomotopicallyHausdorff`: if `X` is simply
connected, paracompact, Hausdorff, $LC^{n-1}$, semilocally `π_n`-trivial away from `x`, and
`n`-homotopically Hausdorff at `x`, then `(X, x)` is `π_n`-shape injective. -/
theorem isPiShapeInjective_of_isHomotopicallyHausdorffAt_of_isolated
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x : X}
    (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y)
    (hHH : IsHomotopicallyHausdorffAt n X x) :
    IsPiShapeInjective n X x :=
  (isPiShapeInjective_iff_spanierGroup_eq_bot hLC).mpr <|
    spanierGroup_eq_bot_of_isHomotopicallyHausdorffAt_of_isolated n
      ((hLC.isLCAt x).mono zero_le) hTriv hHH

/-- Equivalence between `IsPiShapeInjective n X x` and `IsHomotopicallyHausdorffAt n X x` on a
simply connected paracompact Hausdorff $LC^{n-1}$ space semilocally `π_n`-trivial away from `x`. -/
theorem isPiShapeInjective_iff_isHomotopicallyHausdorffAt_of_isolated
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x : X}
    (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y) :
    IsPiShapeInjective n X x ↔ IsHomotopicallyHausdorffAt n X x :=
  ⟨IsPiShapeInjective.isHomotopicallyHausdorffAt,
    isPiShapeInjective_of_isHomotopicallyHausdorffAt_of_isolated n hLC hTriv⟩

/-- Compact Hausdorff isolated-singularity shape-kernel criterion: for `n ≥ 1` and a simply
connected, $LC^{n-1}$, compact Hausdorff space `X` that fails to be semilocally `π_n`-trivial at
most at `x`, every `g ∈ shapeKernel n X x` lifts to every neighborhood `s ∈ 𝓝 x`, and
`IsHomotopicallyHausdorffAt n X x` implies `IsPiShapeInjective n X x`. -/
theorem shapeKernel_le_range_and_isPiShapeInjective_of_compact_isolated
    (n : ℕ) [NeZero n] [SimplyConnectedSpace X] [CompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x : X}
    (hTriv : ∀ y : X, y ≠ x → IsSemilocallyPiTrivialAt n X y) :
    (∀ (s : Set X) (hs : s ∈ 𝓝 x),
      shapeKernel n X x ≤
        (HomotopyGroup.mapHom (x := (⟨x, mem_of_mem_nhds hs⟩ : s)) (y := x)
          (ContinuousMap.subtypeVal (s := s)) rfl).range) ∧
      (IsHomotopicallyHausdorffAt n X x → IsPiShapeInjective n X x) :=
  ⟨fun _ hs ↦
    shapeKernel_le_range_mapHom_mem_nhds_of_forall_ne_isSemilocallyPiTrivialAt n hLC hTriv hs,
    isPiShapeInjective_of_isHomotopicallyHausdorffAt_of_isolated n hLC hTriv⟩

end IsolatedBadPointShapeKernel

/-! ### Equality of the Spanier and shape topologies -/

/-- On a paracompact Hausdorff $LC^{n-1}$ space `X` (`n ≥ 1`), the Spanier topology and the shape
topology on `π_n(X, x₀)` coincide. -/
theorem spanierTopology_eq_shapeTopology (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X) :
    spanierTopology n X x₀ = shapeTopology n X x₀ := by
  refine le_antisymm (spanierTopology_le_shapeTopology n X x₀) (le_of_nhds_le_nhds fun g s hs ↦ ?_)
  obtain ⟨𝒰, -, h𝒰⟩ := (hasBasis_nhds_spanierTopology n X x₀ g).mem_iff.mp hs
  obtain ⟨𝒱, h𝒱⟩ := exists_normalCover_canonicalHom_ker_le_relSpanierGroup n hLC x₀ 𝒰
  exact (hasBasis_nhds_shapeTopology n X x₀ g).mem_iff.mpr
    ⟨𝒱, trivial, (Set.image_mono (SetLike.coe_subset_coe.mpr h𝒱)).trans h𝒰⟩

/-! ### Shape homotopy isomorphism and Kozlowski–Segal corollary -/

section ShapeIsomorphism

variable {X : Type u} [TopologicalSpace X]

/-- If `X` is paracompact, Hausdorff, $LC^{n-1}$, and semilocally `π_n`-trivial (`n ≥ 1`), then
`(X, x₀)` is `π_n`-shape injective (`Ψ_n` is injective). -/
theorem injective_shapeHomotopyHom (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X) :
    Function.Injective (shapeHomotopyHom n X x₀) :=
  (isPiShapeInjective_iff_spanierGroup_eq_bot hLC).mpr
    (spanierGroup_eq_bot_of_isSemilocallyPiTrivial n x₀ hTriv)

/-- If `X` is paracompact, Hausdorff, $LC^{n-1}$, and semilocally `π_n`-trivial (`n ≥ 1`), then
`Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)` is surjective. -/
theorem surjective_shapeHomotopyHom (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X) :
    Function.Surjective (shapeHomotopyHom n X x₀) := by
  obtain ⟨𝒰₀, h𝒰₀_bot⟩ := exists_relSpanierGroup_eq_bot_of_isSemilocallyPiTrivial n x₀ hTriv
  obtain ⟨𝒱, h𝒱_ker⟩ := exists_normalCover_canonicalHom_ker_le_relSpanierGroup n hLC x₀ 𝒰₀
  have h𝒱_inj : Function.Injective (𝒱.1.canonicalHom 𝒱.2 n) :=
    (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr (h𝒱_ker.trans h𝒰₀_bot.le))
  intro y
  have hex := exists_canonicalHom_eq_shapeHomotopyProj n hLC x₀ y
  choose g_cov hg_cov using hex
  refine ⟨g_cov 𝒱, ShapeHomotopyGroup.ext fun 𝒰 ↦ ?_⟩
  let 𝒲 : NormalPointedOpenCover X x₀ := 𝒱.inter 𝒰
  have href_V : 𝒲.1.Refines 𝒱.1 := 𝒱.inter_refines_left 𝒰
  have href_U : 𝒲.1.Refines 𝒰.1 := 𝒱.inter_refines_right 𝒰
  have hg_eq : g_cov 𝒲 = g_cov 𝒱 := h𝒱_inj <| by
    rw [← PointedOpenCover.bondingHom_canonicalHom_apply href_V 𝒲.2 𝒱.2 (g_cov 𝒲),
      hg_cov 𝒲, bondingHom_shapeHomotopyProj href_V y, hg_cov 𝒱]
  rw [shapeHomotopyProj_shapeHomotopyHom_apply, ← hg_eq,
    ← PointedOpenCover.bondingHom_canonicalHom_apply href_U 𝒲.2 𝒰.2 (g_cov 𝒲),
    hg_cov 𝒲, bondingHom_shapeHomotopyProj href_U y]

/-- Bijectivity of `Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)`: for `n ≥ 1` and a paracompact Hausdorff
$LC^{n-1}$ space `X` that is semilocally `π_n`-trivial, the canonical homomorphism
`shapeHomotopyHom n X x₀` is bijective. -/
theorem bijective_shapeHomotopyHom (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X) :
    Function.Bijective (shapeHomotopyHom n X x₀) :=
  ⟨injective_shapeHomotopyHom n hLC hTriv x₀, surjective_shapeHomotopyHom n hLC hTriv x₀⟩

/-- Canonical group isomorphism `Ψ_n : π_n(X, x₀) ≃* π̌_n(X, x₀)` on a paracompact Hausdorff
$LC^{n-1}$ semilocally `π_n`-trivial space (`n ≥ 1`). -/
def shapeHomotopyMulEquiv (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X) :
    π_ n X x₀ ≃* ShapeHomotopyGroup n X x₀ :=
  MulEquiv.ofBijective (shapeHomotopyHom n X x₀) (bijective_shapeHomotopyHom n hLC hTriv x₀)

/-- `shapeHomotopyMulEquiv` agrees pointwise with `shapeHomotopyHom`. -/
@[simp]
theorem shapeHomotopyMulEquiv_apply (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X)
    (g : π_ n X x₀) :
    shapeHomotopyMulEquiv n hLC hTriv x₀ g = shapeHomotopyHom n X x₀ g := by
  rfl

/-- Coordinate projection of `shapeHomotopyMulEquiv` at any normal pointed open cover `𝒰`. -/
theorem shapeHomotopyProj_shapeHomotopyMulEquiv_apply (n : ℕ) [NeZero n] [ParacompactSpace X]
    [T2Space X] (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (hTriv : IsSemilocallyPiTrivial n X) (x₀ : X)
    (𝒰 : NormalPointedOpenCover X x₀) (g : π_ n X x₀) :
    shapeHomotopyProj n 𝒰 (shapeHomotopyMulEquiv n hLC hTriv x₀ g) =
      𝒰.1.canonicalHom 𝒰.2 n g := by
  rfl

/-- **Kozlowski–Segal theorem**: if `X` is paracompact Hausdorff and $LC^n$ (`n ≥ 1`), then
`Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)` is bijective. -/
theorem bijective_shapeHomotopyHom_of_isLC (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC (n : ℕ∞) X) (x₀ : X) :
    Function.Bijective (shapeHomotopyHom n X x₀) :=
  bijective_shapeHomotopyHom n (hLC.mono (WithTop.coe_le_coe.mpr (Nat.sub_le n 1)))
    (hLC.isSemilocallyPiTrivial le_rfl) x₀

/-- **Kozlowski–Segal group isomorphism** `π_n(X, x₀) ≃* π̌_n(X, x₀)` for paracompact Hausdorff
$LC^n$ spaces (`n ≥ 1`). -/
def shapeHomotopyMulEquivOfIsLC (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC (n : ℕ∞) X) (x₀ : X) :
    π_ n X x₀ ≃* ShapeHomotopyGroup n X x₀ :=
  MulEquiv.ofBijective (shapeHomotopyHom n X x₀) (bijective_shapeHomotopyHom_of_isLC n hLC x₀)

/-- `shapeHomotopyMulEquivOfIsLC` agrees pointwise with `shapeHomotopyHom`. -/
@[simp]
theorem shapeHomotopyMulEquivOfIsLC_apply (n : ℕ) [NeZero n] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC (n : ℕ∞) X) (x₀ : X) (g : π_ n X x₀) :
    shapeHomotopyMulEquivOfIsLC n hLC x₀ g = shapeHomotopyHom n X x₀ g := by
  rfl

end ShapeIsomorphism

/-! ### Intended-domain non-vacuity on Euclidean unit spheres $S^n$ (`n ≥ 1`) -/

section SphereWitnesses

/-- For every `n ≥ 1`, the `n`-th Čech (shape) homotopy group `π̌_n(S^n, d₀)` of the Euclidean unit
`n`-sphere is nontrivial. -/
theorem nontrivial_shapeHomotopyGroup_sphere (n : ℕ) [NeZero n] :
    Nontrivial (ShapeHomotopyGroup n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (TauCeti.sphereNorthPole n)) := by
  let _ : Nontrivial (π_ n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (TauCeti.sphereNorthPole n)) := nontrivial_homotopyGroup_sphere n
  exact (shapeHomotopyMulEquivOfIsLC n ((isLC_top_sphere n).mono le_top)
    (TauCeti.sphereNorthPole n)).symm.nontrivial

/-- Joint intended-domain verification on Euclidean unit spheres `S^n` (`n ≥ 1`): `S^n` is path
connected, compact, paracompact, Hausdorff, $LC^{n-1}$, and semilocally `π_n`-trivial, with
`spanierGroup n S^n d₀ = shapeKernel n S^n d₀ = ⊥`, bijective `Ψ_n`, and nontrivial `π_n(S^n, d₀)`
and `π̌_n(S^n, d₀)`. -/
theorem sphere_theorems_nonvacuous (n : ℕ) [NeZero n] :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let d₀ := TauCeti.sphereNorthPole n
    PathConnectedSpace S ∧ CompactSpace S ∧ ParacompactSpace S ∧ T2Space S ∧
      IsLC ((n - 1 : ℕ) : ℕ∞) S ∧ IsSemilocallyPiTrivial n S ∧
      spanierGroup n S d₀ = shapeKernel n S d₀ ∧
      shapeKernel n S d₀ = ⊥ ∧
      Function.Bijective (shapeHomotopyHom n S d₀) ∧
      Nontrivial (π_ n S d₀) ∧ Nontrivial (ShapeHomotopyGroup n S d₀) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let d₀ := TauCeti.sphereNorthPole n
  have hpc : PathConnectedSpace S := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact instPathConnectedSpaceSphereSucc k
  have hLC : IsLC ((n - 1 : ℕ) : ℕ∞) S := (isLC_top_sphere n).mono le_top
  have hTriv : IsSemilocallyPiTrivial n S := (isLC_top_sphere n).isSemilocallyPiTrivial le_top
  have hEq : spanierGroup n S d₀ = shapeKernel n S d₀ := spanierGroup_eq_shapeKernel n S hLC d₀
  have hBot : shapeKernel n S d₀ = ⊥ :=
    hEq.symm.trans (spanierGroup_eq_bot_of_isSemilocallyPiTrivial n d₀ hTriv)
  exact ⟨hpc, inferInstance, inferInstance, inferInstance, hLC, hTriv, hEq, hBot,
    bijective_shapeHomotopyHom n hLC hTriv d₀,
    nontrivial_homotopyGroup_sphere n, nontrivial_shapeHomotopyGroup_sphere n⟩

/-- Joint intended-domain verification for the compact isolated-singularity shape-kernel criterion
on `S^n` (`2 ≤ n`): `S^n` is simply connected, compact, Hausdorff, and $LC^{n-1}$ with nontrivial
`π_n(S^n, d₀)` and satisfies `IsPiShapeInjective n S^n d₀`. -/
theorem sphere_isolated_corollary_nonvacuous {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let d₀ := TauCeti.sphereNorthPole n
    SimplyConnectedSpace S ∧ CompactSpace S ∧ T2Space S ∧ IsLC ((n - 1 : ℕ) : ℕ∞) S ∧
      IsHomotopicallyHausdorffAt n S d₀ ∧ IsPiShapeInjective n S d₀ ∧ Nontrivial (π_ n S d₀) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let d₀ := TauCeti.sphereNorthPole n
  have _ : SimplyConnectedSpace S := TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  have hLC : IsLC ((n - 1 : ℕ) : ℕ∞) S := (isLC_top_sphere n).mono le_top
  have hHH : IsHomotopicallyHausdorffAt n S d₀ := isHomotopicallyHausdorff_sphere n n d₀
  exact ⟨inferInstance, inferInstance, inferInstance, hLC, hHH,
    (shapeKernel_le_range_and_isPiShapeInjective_of_compact_isolated n hLC
      (fun y _ ↦ ((isLC_top_sphere n).isLCAt y).isSemilocallyPiTrivialAt le_top)).2 hHH,
    nontrivial_homotopyGroup_sphere n⟩

end SphereWitnesses

end Papers.arxiv_2208_06645
end
end
