module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_05124.SubmanifoldTransversality
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import PaperLib.Geometry.Manifold.Transversality.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Function Graphs, Simultaneous Local Hyperplane Flattening, and Graph-Component Lifting

This module develops smooth scalar function graphs in `B × ℝ`, simultaneous local submersion
coordinate balls flattening families of linear combinations into Euclidean hyperplanes and open
half-spaces, and combinatorial graph-component lifting underlying Section 4.3 and Appendix A.2 of
Abigail Hickok, *Persistence Diagram Bundles: A Multidimensional Generalization of Vineyards*
(`arXiv:2210.05124v2`), proved under standard Lean axioms.

1. **Smooth scalar function graphs**: `functionGraph g = {(p, g p) | p ∈ B}`
   is a smooth `(finrank ℝ E)`-dimensional embedded submanifold of `B × ℝ` whose intrinsic tangent
   subspace at `(p, g p)` consists of `(v, mvfderiv I g p v)`, and two function graphs intersect
   transversely in `B × ℝ` if and only if `0` is a regular value of `g₁ - g₂ : B → ℝ`.
2. **Local submersion coordinate ball and simultaneous hyperplane flattening**: at a regular
zero `p` of
   `u : B → (Fin m → ℝ)`, we construct an open neighborhood `U` of `p`, a positive scale `c > 0`,
   and a homeomorphism `φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1` sending
   `p` to `0` whose first `m` coordinates equal `c * u · r`, linearizing all linear combinations of
   the components of `u` simultaneously into Euclidean hyperplanes and strict open half-balls,
   paired with convexity, path-connectedness, and origin-closure density of nonempty open
   half-space cones.
3. **Graph-component lifting**: partitioning an edge family of index
   pairs into connected components of its edge-incidence graph yields pairwise vertex-disjoint
   blocks on each of which the `Prod.fst` projection of the graph intersection in `B × ℝ` equals the
   base coincidence locus globally on `B` (and hence on a finite open cover).

## Main declarations

- `Papers.arxiv_2210_05124.functionGraph`,
  `Papers.arxiv_2210_05124.functionGraph_def`,
  `Papers.arxiv_2210_05124.mem_functionGraph_iff`,
  `Papers.arxiv_2210_05124.isEmbeddedSubmanifold_functionGraph`,
  `Papers.arxiv_2210_05124.mem_submanifoldTangentSubspace_functionGraph_iff`,
  `Papers.arxiv_2210_05124.isTransverseSubmanifolds_functionGraph_iff`.
- `Papers.arxiv_2210_05124.firstCoordLinearFunctional`,
  `Papers.arxiv_2210_05124.firstCoordLinearFunctional_apply`,
  `Papers.arxiv_2210_05124.convex_ball_inter_hyperplanes_halfspaces`,
  `Papers.arxiv_2210_05124.isPathConnected_ball_inter_hyperplanes_halfspaces`,
  `Papers.arxiv_2210_05124.zero_mem_closure_ball_inter_hyperplanes_halfspaces`,
  `Papers.arxiv_2210_05124.exists_localLinearizingBallChart`.
- `Papers.arxiv_2210_05124.exists_vertexDisjoint_partition_proj_inter_graphs`,
  `Papers.arxiv_2210_05124.exists_finite_openCover_partition_proj_inter_graphs`.

## Source correspondence

- `theory.tex`:
  - `\label{eq:Ma_def}` and `\label{lem:manifolds}` (lines 438, 498–504):
    `Papers.arxiv_2210_05124.functionGraph`,
    `Papers.arxiv_2210_05124.isEmbeddedSubmanifold_functionGraph`,
    `Papers.arxiv_2210_05124.mem_submanifoldTangentSubspace_functionGraph_iff`,
    `Papers.arxiv_2210_05124.isTransverseSubmanifolds_functionGraph_iff`.
  - `\label{lem:open_cover}` (lines 1012–1037):
    `Papers.arxiv_2210_05124.exists_vertexDisjoint_partition_proj_inter_graphs`,
    `Papers.arxiv_2210_05124.exists_finite_openCover_partition_proj_inter_graphs`.
  - Proof engines of `\label{lem:uniqueY}` and `\label{lem:Zboundary}` (lines 1205–1234, 1274–1288):
    `Papers.arxiv_2210_05124.firstCoordLinearFunctional`,
    `Papers.arxiv_2210_05124.convex_ball_inter_hyperplanes_halfspaces`,
    `Papers.arxiv_2210_05124.isPathConnected_ball_inter_hyperplanes_halfspaces`,
    `Papers.arxiv_2210_05124.zero_mem_closure_ball_inter_hyperplanes_halfspaces`,
    `Papers.arxiv_2210_05124.exists_localLinearizingBallChart`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_05124

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

/-! ### Section 1: Smooth Scalar Function Graphs -/

section FunctionGraphsDefs

variable {B : Type*}

/-- The graph `{(p, g p) | p ∈ B} ⊆ B × ℝ` of a scalar function `g : B → ℝ`. -/
@[expose] def functionGraph (g : B → ℝ) : Set (B × ℝ) :=
  {q : B × ℝ | q.2 = g q.1}

/-- Unfolding characterization of `functionGraph`. -/
theorem functionGraph_def (g : B → ℝ) :
    functionGraph g = {q : B × ℝ | q.2 = g q.1} :=
  rfl

@[simp, grind =]
theorem mem_functionGraph_iff {g : B → ℝ} {q : B × ℝ} :
    q ∈ functionGraph g ↔ q.2 = g q.1 :=
  Iff.rfl

end FunctionGraphsDefs

section FunctionGraphsManifold

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- Smoothness of the difference `f - g` of two smooth scalar functions on `(B, I)`. -/
private theorem contMDiff_sub_real {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {f g : M' → ℝ} (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (hg : ContMDiff I' 𝓘(ℝ) ∞ g) :
    ContMDiff I' 𝓘(ℝ) ∞ (fun x ↦ f x - g x) :=
  (contDiff_fst.sub contDiff_snd).contMDiff.comp (hf.prodMk_space hg)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- Vector-valued differential of `fun q : B × ℝ ↦ q.2 - g q.1`. -/
private theorem mvfderiv_graphDefining_apply {g : B → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (q : B × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ)) q) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun p : B × ℝ ↦ p.2 - g p.1) q v =
      (v : E × ℝ).2 - mvfderiv I g q.1 (v : E × ℝ).1 := by
  have h1 : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : B × ℝ → ℝ) q := mdifferentiableAt_snd
  have h2 : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (g ∘ Prod.fst) q :=
    ((hg q.1).mdifferentiableAt (by simp)).comp q mdifferentiableAt_fst
  change mvfderiv (I.prod 𝓘(ℝ)) (Prod.snd - g ∘ Prod.fst) q v = _
  rw [mvfderiv_sub h1 h2, sub_apply,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.mfderiv_snd_apply,
    TauCeti.mvfderiv_comp_fst_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- Regularity of `0` for `fun q : B × ℝ ↦ q.2 - g q.1`. -/
private theorem isRegularValue_graphDefining {g : B → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    TauCeti.IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : B × ℝ ↦ q.2 - g q.1) 0 := by
  let F : B × ℝ → ℝ := fun q ↦ q.2 - g q.1
  rw [TauCeti.isRegularValue_iff]
  intro q _
  rw [TauCeti.isRegularPoint_iff]
  intro t
  let v : TangentSpace (I.prod 𝓘(ℝ)) q :=
    ((0 : E), NormedSpace.fromTangentSpace (𝕜 := ℝ) (F q) t)
  refine ⟨v, ?_⟩
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F q)).injective
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_graphDefining_apply hg q v]
  have h0 : mvfderiv I g q.1 (0 : TangentSpace I q.1) = 0 := map_zero _
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (F q) t -
      mvfderiv I g q.1 (0 : TangentSpace I q.1) =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (F q) t
  rw [h0, sub_zero]

/-- The graph `functionGraph g ⊆ B × ℝ` of a smooth scalar function `g : B → ℝ` is a smooth
`(finrank ℝ E)`-dimensional embedded submanifold of `B × ℝ`. -/
theorem isEmbeddedSubmanifold_functionGraph {g : B → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    Manifold.IsEmbeddedSubmanifold (I.prod 𝓘(ℝ)) ∞ (Module.finrank ℝ E) (functionGraph g) := by
  let F : B × ℝ → ℝ := fun q ↦ q.2 - g q.1
  have hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
    contMDiff_sub_real contMDiff_snd (hg.comp contMDiff_fst)
  have hreg : TauCeti.IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) F 0 := isRegularValue_graphDefining hg
  have hpre : F ⁻¹' {(0 : ℝ)} = functionGraph g := by
    ext q
    simp [F, sub_eq_zero]
  have hdim : Module.finrank ℝ (E × ℝ) - Module.finrank ℝ ℝ = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, add_tsub_cancel_right]
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue hhr hF
    BoundarylessManifold.isInteriorPoint hreg
    (by rw [Module.finrank_prod, Module.finrank_self]; omega)
  rwa [hpre, hdim] at hsub

/-- Intrinsic tangent subspace of `functionGraph g` at `(p, g p)`: tangent vectors `(v, τ)` with
`τ = mvfderiv I g p v`. -/
theorem mem_submanifoldTangentSubspace_functionGraph_iff {g : B → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (p : B) (v : TangentSpace (I.prod 𝓘(ℝ)) (p, g p)) :
    v ∈ Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g) (p, g p) ↔
      (v : E × ℝ).2 = mvfderiv I g p (v : E × ℝ).1 := by
  let F : B × ℝ → ℝ := fun q ↦ q.2 - g q.1
  have hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
    contMDiff_sub_real contMDiff_snd (hg.comp contMDiff_fst)
  have hreg : TauCeti.IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) F 0 := isRegularValue_graphDefining hg
  have hpre : F ⁻¹' {(0 : ℝ)} = functionGraph g := by
    ext q
    simp [F, sub_eq_zero]
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hp : (p, g p) ∈ F ⁻¹' {(0 : ℝ)} := by simp [F]
  have htan := Manifold.submanifoldTangentSubspace_preimage_regularValue hhr hF
    BoundarylessManifold.isInteriorPoint hreg hp
  rw [hpre] at htan
  rw [htan, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (p, g p))).map_eq_zero_iff,
    NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_graphDefining_apply hg (p, g p) v, sub_eq_zero]

/-- **Graph Transversality Criterion (`M_{a, i}` pitchfork `M_{a, j}` iff Regular Value).**
Two smooth function graphs `functionGraph g₁` and `functionGraph g₂` intersect transversely in
`B × ℝ` if and only if `0` is a regular value of `g₁ - g₂ : B → ℝ`. -/
theorem isTransverseSubmanifolds_functionGraph_iff {g₁ g₂ : B → ℝ}
    (hg₁ : ContMDiff I 𝓘(ℝ) ∞ g₁) (hg₂ : ContMDiff I 𝓘(ℝ) ∞ g₂) :
    IsTransverseSubmanifolds (I.prod 𝓘(ℝ)) (functionGraph g₁) (functionGraph g₂) ↔
      TauCeti.IsRegularValue I 𝓘(ℝ) (fun p ↦ g₁ p - g₂ p) 0 := by
  rw [isTransverseSubmanifolds_iff, TauCeti.isRegularValue_iff]
  have hdiff_mv : ∀ (p : B) (v : TangentSpace I p),
      mvfderiv I (fun q ↦ g₁ q - g₂ q) p v = mvfderiv I g₁ p v - mvfderiv I g₂ p v := by
    intro p v
    change mvfderiv I (g₁ - g₂) p v = _
    rw [mvfderiv_sub ((hg₁ p).mdifferentiableAt (by simp)) ((hg₂ p).mdifferentiableAt (by simp)),
      sub_apply]
  constructor
  · intro htr p hp0
    have hpg : g₁ p = g₂ p := sub_eq_zero.1 hp0
    have hq₁ : (p, g₁ p) ∈ functionGraph g₁ := rfl
    have hq₂ : (p, g₁ p) ∈ functionGraph g₂ := hpg
    have hsup := htr (p, g₁ p) hq₁ hq₂
    rw [TauCeti.isRegularPoint_iff]
    intro c
    let cR : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p - g₂ p) c
    let w₀ : TangentSpace (I.prod 𝓘(ℝ)) (p, g₁ p) := ((0 : E), cR)
    have hmem : w₀ ∈
        Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₁) (p, g₁ p) ⊔
          Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₂) (p, g₁ p) := by
      rw [hsup]
      trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.1 hmem
    have hEq_tan₂ :
        ∀ z : TangentSpace (I.prod 𝓘(ℝ)) (p, g₁ p),
          z ∈ Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₂) (p, g₁ p) ↔
            (z : E × ℝ).2 = mvfderiv I g₂ p (z : E × ℝ).1 := by
      rw [hpg]
      exact fun z ↦ mem_submanifoldTangentSubspace_functionGraph_iff hg₂ p z
    have hu₁_eq := (mem_submanifoldTangentSubspace_functionGraph_iff hg₁ p u₁).1 hu₁
    have hu₂_eq : (u₂ : E × ℝ).2 = mvfderiv I g₂ p (u₂ : E × ℝ).1 := (hEq_tan₂ u₂).1 hu₂
    let v₁ : TangentSpace I p := (u₁ : E × ℝ).1
    let v₂ : TangentSpace I p := (u₂ : E × ℝ).1
    have hsum' : (u₁ : E × ℝ) + (u₂ : E × ℝ) = ((0 : E), cR) := hsum
    have hv12 : v₁ + v₂ = 0 := congrArg Prod.fst hsum'
    have hτ12 : (u₁ : E × ℝ).2 + (u₂ : E × ℝ).2 = cR := congrArg Prod.snd hsum'
    have hv₂ : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hv12
    have hu₂_neg : mvfderiv I g₂ p v₂ = -mvfderiv I g₂ p v₁ := by
      rw [hv₂, map_neg]
    refine ⟨v₁, ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p - g₂ p)).injective
    rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, hdiff_mv p v₁]
    change mvfderiv I g₁ p v₁ - mvfderiv I g₂ p v₁ = cR
    change (u₁ : E × ℝ).2 = mvfderiv I g₁ p v₁ at hu₁_eq
    change (u₂ : E × ℝ).2 = mvfderiv I g₂ p v₂ at hu₂_eq
    linarith
  · intro hreg ⟨p, t⟩ ht₁ ht₂
    change t = g₁ p at ht₁
    change t = g₂ p at ht₂
    subst ht₁
    have hpg : g₁ p - g₂ p = 0 := sub_eq_zero.2 ht₂
    have hsurj : Surjective (mfderiv I 𝓘(ℝ) (fun q ↦ g₁ q - g₂ q) p) :=
      TauCeti.isRegularPoint_iff.1 (hreg p hpg)
    rw [Submodule.eq_top_iff']
    intro w
    let wT : TangentSpace I p := (w : E × ℝ).1
    let τ : ℝ := (w : E × ℝ).2
    obtain ⟨v₁, hv₁⟩ := hsurj
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p - g₂ p)).symm (τ - mvfderiv I g₂ p wT))
    have hv₁_mv : mvfderiv I g₁ p v₁ - mvfderiv I g₂ p v₁ = τ - mvfderiv I g₂ p wT := by
      rw [← hdiff_mv p v₁, mvfderiv_apply_eq_mfderiv_apply, hv₁]
      rfl
    let u₁ : TangentSpace (I.prod 𝓘(ℝ)) (p, g₁ p) := ((v₁ : E), mvfderiv I g₁ p v₁)
    let u₂ : TangentSpace (I.prod 𝓘(ℝ)) (p, g₁ p) :=
      (((wT - v₁ : TangentSpace I p) : E), mvfderiv I g₂ p (wT - v₁))
    have hu₁ : u₁ ∈
        Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₁) (p, g₁ p) :=
      (mem_submanifoldTangentSubspace_functionGraph_iff hg₁ p u₁).2 rfl
    have hu₂ : u₂ ∈
        Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₂) (p, g₁ p) := by
      have hEq_tan :
          ∀ z : TangentSpace (I.prod 𝓘(ℝ)) (p, g₁ p),
            z ∈ Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (functionGraph g₂) (p, g₁ p) ↔
              (z : E × ℝ).2 = mvfderiv I g₂ p (z : E × ℝ).1 := by
        rw [ht₂]
        exact fun z ↦ mem_submanifoldTangentSubspace_functionGraph_iff hg₂ p z
      exact (hEq_tan u₂).2 rfl
    refine Submodule.mem_sup.2 ⟨u₁, hu₁, u₂, hu₂, ?_⟩
    change (((v₁ : E) + ((wT - v₁ : TangentSpace I p) : E),
      mvfderiv I g₁ p v₁ + mvfderiv I g₂ p (wT - v₁)) : E × ℝ) = (w : E × ℝ)
    refine Prod.ext (add_sub_cancel (v₁ : E) (wT : E)) ?_
    have hmap_sub : mvfderiv I g₂ p (wT - v₁) = mvfderiv I g₂ p wT - mvfderiv I g₂ p v₁ :=
      map_sub (mvfderiv I g₂ p) wT v₁
    linarith

end FunctionGraphsManifold

/-! ### Section 2: Local Submersion Coordinate Ball and Simultaneous Hyperplane Flattening -/

section LocalHyperplaneFlattening

/-- The continuous linear functional `x ↦ ∑ r : Fin m, w r * x ⟨r.1, ...⟩` on
`EuclideanSpace ℝ (Fin n)` (`m ≤ n`), evaluating a linear combination of the first `m` coordinates.
Used to express flattened linear combinations of `m` independent defining functions on a local
submersion coordinate ball. -/
@[expose] noncomputable def firstCoordLinearFunctional {m n : ℕ} (hmn : m ≤ n)
    (w : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ r : Fin m, w r • (EuclideanSpace.proj ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩)

@[simp, grind =]
theorem firstCoordLinearFunctional_apply {m n : ℕ} (hmn : m ≤ n) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    firstCoordLinearFunctional hmn w x =
      ∑ r : Fin m, w r * x ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ := by
  simp [firstCoordLinearFunctional]

/-- Convexity of the intersection of the open Euclidean unit ball with any family of hyperplanes
`{x | α e x = 0}` and strict open half-spaces `{x | β s x > 0}`. -/
theorem convex_ball_inter_hyperplanes_halfspaces {n : ℕ} {ι κ : Type*}
    (α : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (β : κ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    Convex ℝ
      {x : EuclideanSpace ℝ (Fin n) |
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        (∀ e : ι, α e x = 0) ∧
        (∀ s : κ, 0 < β s x)} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1 hx.1 hy.1 ha hb hab,
    fun e ↦ by simp [map_add, map_smul, hx.2.1 e, hy.2.1 e], fun s ↦ ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [hy.2.2 s]
  · linarith [mul_pos ha_pos (hx.2.2 s), mul_nonneg hb (hy.2.2 s).le]

/-- Consequently, the intersection of the open Euclidean unit ball with any family of hyperplanes
and strict open half-spaces is path-connected (`IsPathConnected`) whenever it is nonempty. -/
theorem isPathConnected_ball_inter_hyperplanes_halfspaces {n : ℕ} {ι κ : Type*}
    (α : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (β : κ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hne : {x : EuclideanSpace ℝ (Fin n) |
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      (∀ e : ι, α e x = 0) ∧ (∀ s : κ, 0 < β s x)}.Nonempty) :
    IsPathConnected
      {x : EuclideanSpace ℝ (Fin n) |
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        (∀ e : ι, α e x = 0) ∧ (∀ s : κ, 0 < β s x)} :=
  (convex_ball_inter_hyperplanes_halfspaces α β).isPathConnected hne

/-- If the intersection of the open Euclidean unit ball with a family of linear hyperplanes and
strict open half-spaces is nonempty, then the origin `0` belongs to its closure (via radial
scaling `t • x₀ → 0` as `t → 0⁺`). -/
theorem zero_mem_closure_ball_inter_hyperplanes_halfspaces {n : ℕ} {ι κ : Type*}
    (α : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (β : κ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hne : {x : EuclideanSpace ℝ (Fin n) |
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      (∀ e : ι, α e x = 0) ∧ (∀ s : κ, 0 < β s x)}.Nonempty) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ closure
      {x : EuclideanSpace ℝ (Fin n) |
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        (∀ e : ι, α e x = 0) ∧ (∀ s : κ, 0 < β s x)} := by
  obtain ⟨x₀, hx₀_ball, hx₀_eq, hx₀_lt⟩ := hne
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx₀0 : x₀ = 0
  · subst hx₀0
    exact ⟨0, ⟨Metric.mem_ball_self zero_lt_one, hx₀_eq, hx₀_lt⟩, by simp [hε]⟩
  · have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀0
    have hnorm_lt : ‖x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx₀_ball
    let t : ℝ := min (1 / 2) (ε / (2 * ‖x₀‖))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eps : t ≤ ε / (2 * ‖x₀‖) := min_le_right _ _
    refine ⟨t • x₀, ⟨?_, fun e ↦ ?_, fun s ↦ ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      nlinarith
    · rw [map_smul, hx₀_eq e, smul_zero]
    · rw [map_smul, smul_eq_mul]; exact mul_pos ht_pos (hx₀_lt s)
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖x₀‖ ≤ (ε / (2 * ‖x₀‖)) * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right ht_le_eps hnorm_pos.le
      have h2 : (ε / (2 * ‖x₀‖)) * ‖x₀‖ = ε / 2 := by field_simp [hnorm_pos.ne']
      linarith

/-- Linear isomorphism splitting `EuclideanSpace ℝ (Fin n)` into `(Fin m → ℝ) × (Fin c → ℝ)`
when `m + c = n`. -/
private noncomputable def splitEuclideanLinearEquiv {m c n : ℕ} (hmn : m ≤ n) (hmc : m + c = n) :
    ((Fin m → ℝ) × (Fin c → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun (p : (Fin m → ℝ) × (Fin c → ℝ)) := WithLp.toLp 2 fun k : Fin n ↦
    if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, by omega⟩
  map_add' p q := by
    ext k
    change (if hk : k.1 < m then (p.1 + q.1) ⟨k.1, hk⟩ else (p.2 + q.2) ⟨k.1 - m, _⟩) =
      (if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, _⟩) +
      (if hk : k.1 < m then q.1 ⟨k.1, hk⟩ else q.2 ⟨k.1 - m, _⟩)
    split_ifs <;> rfl
  map_smul' s p := by
    ext k
    change (if hk : k.1 < m then (s • p.1) ⟨k.1, hk⟩ else (s • p.2) ⟨k.1 - m, _⟩) =
      s * (if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, _⟩)
    split_ifs <;> rfl
  invFun x :=
    (fun r : Fin m ↦ x.ofLp ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩,
     fun s : Fin c ↦ x.ofLp ⟨m + s.1, by omega⟩)
  left_inv p := Prod.ext
    (funext fun r ↦ by
      change (if hk : r.1 < m then p.1 ⟨r.1, hk⟩ else p.2 _) = p.1 r
      simp [r.2])
    (funext fun s ↦ by
      change (if hk : m + s.1 < m then p.1 ⟨m + s.1, hk⟩ else p.2 ⟨m + s.1 - m, _⟩) = p.2 s
      rw [dite_eq_right (by omega)]
      exact congrArg p.2 (Fin.ext (by dsimp; omega)))
  right_inv x := by
    ext k
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with hk
    · rfl
    · exact congrArg x.ofLp (Fin.ext (by dsimp; omega))

private noncomputable def splitEuclideanEquiv {m c n : ℕ} (hmn : m ≤ n) (hmc : m + c = n) :
    ((Fin m → ℝ) × (Fin c → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (splitEuclideanLinearEquiv hmn hmc).toContinuousLinearEquiv

private theorem splitEuclideanEquiv_apply_first {m c n : ℕ} (hmn : m ≤ n) (hmc : m + c = n)
    (p : (Fin m → ℝ) × (Fin c → ℝ)) (r : Fin m) :
    (splitEuclideanEquiv hmn hmc p) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = p.1 r := by
  change (splitEuclideanLinearEquiv hmn hmc p).ofLp ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = p.1 r
  change (if hk : r.1 < m then p.1 ⟨r.1, hk⟩ else p.2 _) = p.1 r
  simp [r.2]

/-- **Simultaneous Local Submersion Coordinate Ball**. At any regular zero `p` of a smooth map
`u : B → (Fin m → ℝ)` (`m ≤ finrank ℝ E`), there exist an open neighborhood `U` of `p`, a scale
`c > 0`, and a homeomorphism `φ` onto the open Euclidean unit ball sending `p` to `0` whose first
`m` coordinates equal `c * u q.1 r`. -/
theorem exists_localLinearizingBallChart
    {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    {m : ℕ} (hmn : m ≤ Module.finrank ℝ E)
    {u : B → (Fin m → ℝ)} (hu : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ u)
    {p : B} (hup : u p = 0)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p)) :
    ∃ (U : Set B) (hpU : p ∈ U) (c : ℝ)
      (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1),
      IsOpen U ∧ 0 < c ∧
      (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 ∧
      (∀ (q : U) (r : Fin m),
        (φ q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = c * u q.1 r) ∧
      (∀ (q : U) (w : Fin m → ℝ),
        (∑ r : Fin m, w r * u q.1 r = 0 ↔
          firstCoordLinearFunctional hmn w (φ q) = 0) ∧
        (0 < ∑ r : Fin m, w r * u q.1 r ↔
          0 < firstCoordLinearFunctional hmn w (φ q))) := by
  have hhr : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  have hsub := hu.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    isOpen_univ (mem_univ p) hhr hsurj
  let k_cod : ℕ := Module.finrank ℝ E - Module.finrank ℝ (Fin m → ℝ)
  have hmc : m + k_cod = Module.finrank ℝ E := by
    simp only [k_cod, Module.finrank_fin_fun]; omega
  let eDom : OpenPartialHomeomorph B E := hsub.domChart.transHomeomorph I.toHomeomorph
  let eCod : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ) := hsub.codChart
  have hp_dom : p ∈ hsub.domChart.source := hsub.mem_domChart_source
  have hp_cod_tgt : eCod 0 ∈ eCod.target :=
    eCod.map_source (hup ▸ hsub.source_subset_preimage_source hp_dom)
  let e₁ : OpenPartialHomeomorph B ((Fin m → ℝ) × (Fin k_cod → ℝ)) :=
    eDom.transHomeomorph hsub.equiv.toHomeomorph
  have hp_e₁ : p ∈ e₁.source := by
    simpa only [e₁, eDom, OpenPartialHomeomorph.transHomeomorph_source] using hp_dom
  have he₁_fst : ∀ q ∈ e₁.source, (e₁ q).1 = eCod (u q) := fun q hq ↦ by
    have hq_dom : q ∈ hsub.domChart.source := by
      simpa only [e₁, eDom, OpenPartialHomeomorph.transHomeomorph_source] using hq
    have hcod := hsub.codChart_extend_apply hq_dom
    rw [Manifold.IsSubmersionAtOfComplement.projection_apply] at hcod
    exact hcod.symm
  let e₂ : OpenPartialHomeomorph B ((Fin m → ℝ) × (Fin k_cod → ℝ)) :=
    e₁.trans (eCod.symm.prod (OpenPartialHomeomorph.refl (Fin k_cod → ℝ)))
  have hp_e₂ : p ∈ e₂.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.symm_source]
    exact ⟨hp_e₁, by rw [he₁_fst p hp_e₁, hup]; exact hp_cod_tgt, trivial⟩
  have he₂_fst : ∀ q ∈ e₂.source, (e₂ q).1 = u q := fun q hq ↦ by
    rw [OpenPartialHomeomorph.trans_source] at hq
    have hq_dom : q ∈ hsub.domChart.source := by
      simpa only [e₁, eDom, OpenPartialHomeomorph.transHomeomorph_source] using hq.1
    change (eCod.symm (e₁ q).1, (e₁ q).2).1 = u q
    rw [he₁_fst q hq.1, eCod.left_inv (hsub.source_subset_preimage_source hq_dom)]
  let y₀ : Fin k_cod → ℝ := (e₂ p).2
  let shear0 : ((Fin m → ℝ) × (Fin k_cod → ℝ)) ≃ₜ ((Fin m → ℝ) × (Fin k_cod → ℝ)) :=
    (Homeomorph.refl (Fin m → ℝ)).prodCongr (Homeomorph.addRight (-y₀))
  let e₃ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (e₂.transHomeomorph shear0).transHomeomorph (splitEuclideanEquiv hmn hmc).toHomeomorph
  have hp_e₃ : p ∈ e₃.source := by
    simpa only [e₃, OpenPartialHomeomorph.transHomeomorph_source] using hp_e₂
  have he₃_p : e₃ p = 0 := by
    have hshear_p : shear0 (e₂ p) = (0 : (Fin m → ℝ) × (Fin k_cod → ℝ)) :=
      Prod.ext (by rw [show (shear0 (e₂ p)).1 = (e₂ p).1 from rfl, he₂_fst p hp_e₂, hup]; rfl)
        (add_neg_cancel y₀)
    change splitEuclideanEquiv hmn hmc (shear0 (e₂ p)) = 0
    rw [hshear_p, map_zero]
  have he₃_first : ∀ q ∈ e₃.source, ∀ r : Fin m,
      (e₃ q) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = u q r := fun q hq r ↦ by
    have hq₂ : q ∈ e₂.source := by
      simpa only [e₃, OpenPartialHomeomorph.transHomeomorph_source] using hq
    change (splitEuclideanEquiv hmn hmc (shear0 (e₂ q))) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = u q r
    rw [splitEuclideanEquiv_apply_first]
    exact he₂_fst q hq₂ ▸ rfl
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.isOpen_iff.1 e₃.open_target 0 (he₃_p ▸ e₃.map_source hp_e₃)
  let c : ℝ := δ⁻¹
  have hc_pos : 0 < c := inv_pos.2 hδ_pos
  let e₄ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    e₃.transHomeomorph (Homeomorph.smulOfNeZero c hc_pos.ne')
  have hball1_sub :
      Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ⊆ e₄.target := fun z hz ↦ by
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
    apply hball_sub
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    change ‖c⁻¹ • z‖ < δ
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), inv_inv]
    nlinarith
  let U : Set B := e₄.source ∩ e₄ ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U := e₄.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U :=
    ⟨by simpa only [e₄, OpenPartialHomeomorph.transHomeomorph_source] using hp_e₃,
     by
      change c • e₃ p ∈ Metric.ball 0 1
      rw [he₃_p, smul_zero]; exact Metric.mem_ball_self zero_lt_one⟩
  let e₅ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    e₄.restrOpen U hU_open
  have he₅_src : e₅.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 inter_subset_left]
  have he₅_tgt : e₅.target = Metric.ball 0 1 := by
    ext z
    simp only [e₅, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ⟨hball1_sub hz, e₄.map_target (hball1_sub hz), ?_⟩⟩
    · have hzU : e₄ (e₄.symm z) ∈ Metric.ball 0 1 := hz.2.2
      rwa [e₄.right_inv hz.1] at hzU
    · change e₄ (e₄.symm z) ∈ Metric.ball 0 1
      rwa [e₄.right_inv (hball1_sub hz)]
  let φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 :=
    (Homeomorph.setCongr he₅_src.symm).trans
      (e₅.toHomeomorphSourceTarget.trans (Homeomorph.setCongr he₅_tgt))
  have hφ_coe : ∀ q : U, (φ q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = c • e₃ q.1 :=
    fun _ ↦ rfl
  have hφ_p : (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 := by
    rw [hφ_coe, he₃_p, smul_zero]
  have hφ_coord : ∀ (q : U) (r : Fin m),
      (φ q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = c * u q.1 r := fun q r ↦ by
    have hq₃ : q.1 ∈ e₃.source := by
      simpa only [e₄, OpenPartialHomeomorph.transHomeomorph_source] using q.2.1
    rw [hφ_coe]
    change c * (e₃ q.1) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = c * u q.1 r
    rw [he₃_first q.1 hq₃ r]
  refine ⟨U, hpU, c, φ, hU_open, hc_pos, hφ_p, hφ_coord, fun q w ↦ ?_⟩
  have hsum_eq : firstCoordLinearFunctional hmn w (φ q) = c * ∑ r : Fin m, w r * u q.1 r := by
    rw [firstCoordLinearFunctional_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hφ_coord q r]; ring
  rw [hsum_eq]
  exact ⟨⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.1 h0).resolve_left hc_pos.ne'⟩,
    ⟨fun hpos ↦ mul_pos hc_pos hpos, fun hpos ↦ pos_of_mul_pos_right hpos hc_pos.le⟩⟩

end LocalHyperplaneFlattening

/-! ### Section 3: Graph-Component Lifting -/

section GraphComponentLifting

/-- Incidence graph of a pair family `(u, v) : E → V × V`. -/
private def edgeIncidenceGraph {V E : Type*} (u v : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e : E, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Walk propagation of function equality along `edgeIncidenceGraph u v`. -/
private theorem eq_of_walk_edgeIncidenceGraph {V E B : Type*} {u v : E → V}
    (g : V → B → ℝ) (p : B) {x y : V} (w : (edgeIncidenceGraph u v).Walk x y)
    (heq : ∀ e : E,
      (edgeIncidenceGraph u v).connectedComponentMk (u e) =
        (edgeIncidenceGraph u v).connectedComponentMk x →
      g (u e) p = g (v e) p) :
    g x p = g y p := by
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    have hcomp_ab :
        (edgeIncidenceGraph u v).connectedComponentMk a =
          (edgeIncidenceGraph u v).connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    obtain ⟨_, e, hdir⟩ := hadj
    have hstep : g a p = g b p := by
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq e rfl
      · exact (heq e hcomp_ab.symm).symm
    exact hstep.trans (ih fun e he ↦ heq e (he.trans hcomp_ab.symm))

/-- **Global Graph-Component Lifting (`\label{lem:open_cover}`, Global Form).**
Given any family `g : V → B → ℝ` and pairs `u, v : Fin m → V`, `Finset.univ` partitions into
pairwise vertex-disjoint nonempty blocks `S ∈ P` on each of which the `Prod.fst` projection of
`⋂ e ∈ S, (functionGraph (g (u e)) ∩ functionGraph (g (v e)))` equals
`⋂ e ∈ S, {p : B | g (u e) p = g (v e) p}`. -/
theorem exists_vertexDisjoint_partition_proj_inter_graphs
    {V B : Type*} [DecidableEq V] (g : V → B → ℝ) {m : ℕ} (u v : Fin m → V) :
    ∃ P : Finset (Finset (Fin m)),
      (∀ S ∈ P, S.Nonempty) ∧
      (P : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      P.sup id = Finset.univ ∧
      (∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ →
        Disjoint (S₁.biUnion fun e ↦ ({u e, v e} : Finset V))
          (S₂.biUnion fun e ↦ ({u e, v e} : Finset V))) ∧
      (∀ S ∈ P,
        Prod.fst '' (⋂ e ∈ S, (functionGraph (g (u e)) ∩ functionGraph (g (v e)))) =
          ⋂ e ∈ S, {p : B | g (u e) p = g (v e) p}) := by
  classical
  let G := edgeIncidenceGraph u v
  have hedge_comp : ∀ e : Fin m, G.connectedComponentMk (u e) = G.connectedComponentMk (v e) := by
    intro e
    by_cases hne : u e = v e
    · rw [hne]
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ⟨hne, e, Or.inl ⟨rfl, rfl⟩⟩
  let edgeComp : Fin m → G.ConnectedComponent := fun e ↦ G.connectedComponentMk (u e)
  let comps : Finset G.ConnectedComponent := Finset.univ.image edgeComp
  let block : G.ConnectedComponent → Finset (Fin m) :=
    fun c ↦ Finset.univ.filter (fun e ↦ edgeComp e = c)
  refine ⟨comps.image block, ?_, ?_, ?_, ?_, ?_⟩
  · rintro S hS
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 hS₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 hS₂
    have hc_ne : c₁ ≠ c₂ := fun hEq ↦ hne (congrArg block hEq)
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    exact fun _ he₁ he₂ ↦ hc_ne ((Finset.mem_filter.1 he₁).2.symm.trans (Finset.mem_filter.1 he₂).2)
  · ext e
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup]
    exact ⟨block (edgeComp e),
      Finset.mem_image.2 ⟨edgeComp e, Finset.mem_image.2 ⟨e, Finset.mem_univ e, rfl⟩, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 hS₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 hS₂
    have hc_ne : c₁ ≠ c₂ := fun hEq ↦ hne (congrArg block hEq)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨e₁, he₁, hw_e₁⟩ := Finset.mem_biUnion.1 hw₁
    obtain ⟨e₂, he₂, hw_e₂⟩ := Finset.mem_biUnion.1 hw₂
    have hcomp₁ : G.connectedComponentMk w = c₁ := by
      have hc₁ := (Finset.mem_filter.1 he₁).2
      rcases Finset.mem_insert.1 hw_e₁ with rfl | hw_v₁
      · exact hc₁
      · rw [Finset.mem_singleton.1 hw_v₁, ← hedge_comp e₁]; exact hc₁
    have hcomp₂ : G.connectedComponentMk w = c₂ := by
      have hc₂ := (Finset.mem_filter.1 he₂).2
      rcases Finset.mem_insert.1 hw_e₂ with rfl | hw_v₂
      · exact hc₂
      · rw [Finset.mem_singleton.1 hw_v₂, ← hedge_comp e₂]; exact hc₂
    exact hc_ne (hcomp₁.symm.trans hcomp₂)
  · intro S hS
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.1 hc
    ext p
    simp only [mem_image, mem_iInter, mem_inter_iff, mem_functionGraph_iff, mem_ofPred_eq,
      Prod.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨y, hy⟩ e he ↦ (hy e he).1.symm.trans (hy e he).2,
      fun hp ↦ ⟨g (u e₀) p, fun e he ↦ ?_⟩⟩
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (Finset.mem_filter.1 he).2.symm
    have h_ue : g (u e₀) p = g (u e) p :=
      eq_of_walk_edgeIncidenceGraph g p walk fun e' he' ↦
        hp e' (Finset.mem_filter.2 ⟨Finset.mem_univ e', he'⟩)
    exact ⟨h_ue, h_ue.trans (hp e he)⟩

/-- **Finite Open Cover Graph-Component Lifting.**
Every topological space `B` admits a finite open cover `{U k}_{k : Fin 1}` (`U 0 = Set.univ`)
together with a partition `P k` of `Finset.univ : Finset (Fin m)` into pairwise vertex-disjoint
nonempty blocks on each of which the projection of the graph intersection over `U k × ℝ` equals the
coincidence locus in `U k`. -/
theorem exists_finite_openCover_partition_proj_inter_graphs
    {V B : Type*} [TopologicalSpace B] [DecidableEq V] (g : V → B → ℝ)
    {m : ℕ} (u v : Fin m → V) :
    ∃ (K : ℕ) (U : Fin K → Set B) (P : Fin K → Finset (Finset (Fin m))),
      0 < K ∧
      (∀ k : Fin K, IsOpen (U k)) ∧
      (⋃ k : Fin K, U k) = Set.univ ∧
      (∀ k : Fin K, ∀ S ∈ P k, S.Nonempty) ∧
      (∀ k : Fin K, ((P k : Set (Finset (Fin m)))).PairwiseDisjoint id) ∧
      (∀ k : Fin K, (P k).sup id = Finset.univ) ∧
      (∀ k : Fin K, ∀ S₁ ∈ P k, ∀ S₂ ∈ P k, S₁ ≠ S₂ →
        Disjoint (S₁.biUnion fun e ↦ ({u e, v e} : Finset V))
          (S₂.biUnion fun e ↦ ({u e, v e} : Finset V))) ∧
      (∀ k : Fin K, ∀ S ∈ P k,
        Prod.fst '' ((U k ×ˢ (Set.univ : Set ℝ)) ∩
          ⋂ e ∈ S, (functionGraph (g (u e)) ∩ functionGraph (g (v e)))) =
          U k ∩ ⋂ e ∈ S, {p : B | g (u e) p = g (v e) p}) := by
  obtain ⟨P₀, hne, hdisj, hsup, hvdisj, hproj⟩ :=
    exists_vertexDisjoint_partition_proj_inter_graphs g u v
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ P₀, zero_lt_one, fun _ ↦ isOpen_univ,
    iUnion_const Set.univ, fun _ ↦ hne, fun _ ↦ hdisj, fun _ ↦ hsup, fun _ ↦ hvdisj,
    fun _ S hS ↦ ?_⟩
  rw [univ_prod_univ, univ_inter, univ_inter]
  exact hproj S hS

end GraphComponentLifting

end Papers.arxiv_2210_05124
