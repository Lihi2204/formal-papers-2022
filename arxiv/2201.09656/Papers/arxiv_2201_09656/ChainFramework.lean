module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Submersion.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Manifold Chains and General Geometric Assumptions

This module formalizes Section 3.1 (*General assumptions*) of Alessandro Benfenati and Alessio
Marta, *A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical
foundations* (`arXiv:2201.09656v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09656».eucModel`: the boundaryless Euclidean model with corners on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2201.09656».isSubmersion_eucModel_iff_surjective_mfderiv`: equivalence between
  smooth submersions and maps with everywhere surjective differential between Euclidean-modelled
  manifolds, together with `isOpenMap_of_isSubmersion_eucModel`.
* `Papers.«arxiv-2201.09656».isSmoothEmbedding_eucModel_iff_injective_mfderiv_and_isEmbedding`:
  characterization of smooth embeddings via everywhere injective differential and topological
  embedding.
* `Papers.«arxiv-2201.09656».euclideanRiemannianMetric` and `opensEuclideanMetric`: canonical
  Euclidean `C^∞` Riemannian metrics on `EuclideanSpace ℝ (Fin d)` and its open subsets.
* `Papers.«arxiv-2201.09656».ManifoldChain`: a finite sequence of connected, Hausdorff,
  second-countable smooth manifolds $M_0 \xrightarrow{\Lambda_1} M_1 \to \cdots
  \xrightarrow{\Lambda_n} M_n$ with a smooth Riemannian metric $g^{(n)}$ on $M_n$, together with
  `ManifoldChain.instT3Space`, `ManifoldChain.SatisfiesAssumption2`, composite transition maps
  `ManifoldChain.transitionMap`, tail maps `ManifoldChain.tailMap` and
  `ManifoldChain.layerTailMap`, and the network map `ManifoldChain.networkMap`.

## Source correspondence

* `\label{def:sequence_of_maps}`, `\label{as_1}`, `\label{Assumption_2}`:
  `ManifoldChain`, `ManifoldChain.pathConnectedSpace`, `ManifoldChain.instT3Space`,
  `ManifoldChain.transitionMap`, `ManifoldChain.tailMap`, `ManifoldChain.layerTailMap`,
  `ManifoldChain.networkMap`.
* `\label{def:submersion}` and subsequent remark:
  `isSubmersion_eucModel_iff_surjective_mfderiv`, `isSubmersion_eucModel_comp`,
  `isSubmersion_comp_subtypeVal`, `isOpenMap_of_isSubmersion_eucModel`.
* `\label{def:embedding}`:
  `isSmoothEmbedding_eucModel_iff_injective_mfderiv_and_isEmbedding`,
  `isSmoothEmbedding_eucModel_comp`.
* `\label{as_2}`: `ManifoldChain.SatisfiesAssumption2`,
  `ManifoldChain.isSmoothEmbedding_layer`, `ManifoldChain.isSubmersion_layer`,
  `ManifoldChain.isSmoothEmbedding_transitionMap`, `ManifoldChain.isSubmersion_transitionMap`,
  `ManifoldChain.isSubmersion_tailMap`, `ManifoldChain.isSubmersion_networkMap`.
-/

public noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

/-! ### Euclidean Model Spaces and Manifold Submersion/Embedding Equivalences -/

/-- The boundaryless model with corners on `EuclideanSpace ℝ (Fin d)`. -/
abbrev eucModel (d : ℕ) : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))

theorem eucModel_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : eucModel d x = x := rfl

theorem eucModel_symm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (eucModel d).symm x = x := rfl

/-- Between manifolds modelled on Euclidean spaces, a `C^∞` map is a smooth submersion if and
only if its manifold differential is surjective at every point. -/
theorem isSubmersion_eucModel_iff_surjective_mfderiv {dM dN : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M]
    [IsManifold (eucModel dM) ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin dN)) N]
    [IsManifold (eucModel dN) ∞ N]
    {f : M → N} (hf : ContMDiff (eucModel dM) (eucModel dN) ∞ f) :
    Manifold.IsSubmersion (eucModel dM) (eucModel dN) ∞ f ↔
      ∀ x : M, Function.Surjective (mfderiv (eucModel dM) (eucModel dN) f x) := by
  refine ⟨fun h x ↦ h.surjective_mfderiv (by simp) x, fun h ↦ ?_⟩
  exact (hf.isSubmersionOfComplement_of_surjective_mfderiv (by simp) h).isSubmersion

/-- Every smooth submersion between manifolds modelled on Euclidean spaces is an open map. -/
theorem isOpenMap_of_isSubmersion_eucModel {dM dN : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin dN)) N]
    {f : M → N} (hf : Manifold.IsSubmersion (eucModel dM) (eucModel dN) ∞ f) :
    IsOpenMap f := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨U, hU_open, hfxU, s, hs_fx, hs_smooth, hfs⟩ :=
    (hf.isSubmersionAt x).exists_contMDiffOn_section
  have hs_cont : ContinuousAt s (f x) :=
    hs_smooth.continuousOn.continuousAt (hU_open.mem_nhds hfxU)
  have hmem : U ∩ s ⁻¹' W ∈ 𝓝 (f x) :=
    Filter.inter_mem (hU_open.mem_nhds hfxU)
      (hs_cont.preimage_mem_nhds (hW.mem_nhds (hs_fx.symm ▸ hxW)))
  exact Filter.mem_of_superset hmem fun z hz ↦ ⟨s z, hz.2, hfs z hz.1⟩

/-- Between manifolds modelled on Euclidean spaces, a `C^∞` map is a smooth embedding if and
only if its manifold differential is everywhere injective and it is a topological embedding. -/
theorem isSmoothEmbedding_eucModel_iff_injective_mfderiv_and_isEmbedding {dM dN : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M]
    [IsManifold (eucModel dM) ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin dN)) N]
    [IsManifold (eucModel dN) ∞ N]
    {f : M → N} (hf : ContMDiff (eucModel dM) (eucModel dN) ∞ f) :
    Manifold.IsSmoothEmbedding (eucModel dM) (eucModel dN) ∞ f ↔
      (∀ x : M, Function.Injective (mfderiv (eucModel dM) (eucModel dN) f x)) ∧
        Topology.IsEmbedding f := by
  refine ⟨fun h ↦ ⟨fun x ↦ h.isImmersion.mfderiv_injective (by simp) x, h.isEmbedding⟩, ?_⟩
  rintro ⟨hinj, hemb⟩
  exact ⟨hf.isImmersion_of_injective_mfderiv (by simp) hinj, hemb⟩

/-- Composition of smooth embeddings between manifolds modelled on Euclidean spaces. -/
theorem isSmoothEmbedding_eucModel_comp {d₁ d₂ d₃ : ℕ}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    [IsManifold (eucModel d₁) ∞ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂]
    {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace (EuclideanSpace ℝ (Fin d₃)) M₃]
    [IsManifold (eucModel d₃) ∞ M₃]
    {f : M₁ → M₂} {g : M₂ → M₃}
    (hg : Manifold.IsSmoothEmbedding (eucModel d₂) (eucModel d₃) ∞ g)
    (hf : Manifold.IsSmoothEmbedding (eucModel d₁) (eucModel d₂) ∞ f) :
    Manifold.IsSmoothEmbedding (eucModel d₁) (eucModel d₃) ∞ (g ∘ f) := by
  rw [isSmoothEmbedding_eucModel_iff_injective_mfderiv_and_isEmbedding
    (hg.contMDiff.comp hf.contMDiff)]
  refine ⟨fun x ↦ ?_, hg.isEmbedding.comp hf.isEmbedding⟩
  rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp))]
  exact (hg.isImmersion.mfderiv_injective (by simp) (f x)).comp
    (hf.isImmersion.mfderiv_injective (by simp) x)

/-- Composition of smooth submersions between manifolds modelled on Euclidean spaces. -/
theorem isSubmersion_eucModel_comp {d₁ d₂ d₃ : ℕ}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    [IsManifold (eucModel d₁) ∞ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂]
    {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace (EuclideanSpace ℝ (Fin d₃)) M₃]
    [IsManifold (eucModel d₃) ∞ M₃]
    {f : M₁ → M₂} {g : M₂ → M₃}
    (hg : Manifold.IsSubmersion (eucModel d₂) (eucModel d₃) ∞ g)
    (hf : Manifold.IsSubmersion (eucModel d₁) (eucModel d₂) ∞ f) :
    Manifold.IsSubmersion (eucModel d₁) (eucModel d₃) ∞ (g ∘ f) := by
  rw [isSubmersion_eucModel_iff_surjective_mfderiv (hg.contMDiff.comp hf.contMDiff)]
  intro x
  rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  exact (hg.surjective_mfderiv (by simp) (f x)).comp (hf.surjective_mfderiv (by simp) x)

/-- Restricting a smooth submersion to an open subset of its domain yields a smooth submersion. -/
theorem isSubmersion_comp_subtypeVal {dM dN : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M]
    [IsManifold (eucModel dM) ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin dN)) N]
    [IsManifold (eucModel dN) ∞ N]
    {f : M → N} (hf : Manifold.IsSubmersion (eucModel dM) (eucModel dN) ∞ f)
    (U : TopologicalSpace.Opens M) :
    Manifold.IsSubmersion (eucModel dM) (eucModel dN) ∞ (f ∘ (Subtype.val : U → M)) := by
  rw [isSubmersion_eucModel_iff_surjective_mfderiv (hf.contMDiff.comp contMDiff_subtype_val)]
  intro x
  have hsub : Manifold.IsSubmersionAt (eucModel dM) (eucModel dN) ∞ (f ∘ Subtype.val) x :=
    (TauCeti.isLocalDiffeomorph_subtype_val x).isSubmersionAt_comp_iff.mpr (hf.isSubmersionAt x.1)
  exact hsub.surjective_mfderiv (by simp)

/-- The canonical Euclidean `C^∞` Riemannian metric on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanRiemannianMetric (d : ℕ) :
    Bundle.ContMDiffRiemannianMetric (eucModel d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace (eucModel d) x) where
  inner := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).inner
  symm := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).symm
  pos := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).pos
  isVonNBounded := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).contMDiff.of_le le_top

@[simp]
theorem euclideanRiemannianMetric_inner (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace (eucModel d) x) :
    (euclideanRiemannianMetric d).inner x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  rfl

/-- The induced Euclidean `C^∞` Riemannian metric on any open subset of
`EuclideanSpace ℝ (Fin d)`. -/
def opensEuclideanMetric {d : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Bundle.ContMDiffRiemannianMetric (eucModel d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (eucModel d) x) :=
  (euclideanRiemannianMetric d).pullback Subtype.val contMDiff_subtype_val
    (fun x ↦ (Manifold.IsImmersion.of_opens U).mfderiv_injective (n := ∞) (by simp) x)

@[simp]
theorem opensEuclideanMetric_inner {d : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (x : U)
    (v w : TangentSpace (eucModel d) x) :
    (opensEuclideanMetric U).inner x v w =
      (euclideanRiemannianMetric d).inner x.1
        (mfderiv (eucModel d) (eucModel d) Subtype.val x v)
        (mfderiv (eucModel d) (eucModel d) Subtype.val x w) :=
  Bundle.ContMDiffRiemannianMetric.pullback_inner _ _ _ _ _ _ _

/-! ### Manifold Chains and General Assumptions -/

/-- A sequence of smooth maps $M_0 \xrightarrow{\Lambda_1} M_1 \to \cdots \xrightarrow{\Lambda_n}
M_n$ between connected, Hausdorff, second-countable smooth manifolds of dimensions $d_i$, with
the output manifold $M_n$ equipped with a smooth Riemannian metric $g^{(n)}$. -/
structure ManifoldChain (n : ℕ) where
  /-- Dimension $d_i = \dim M_i$ of the $i$-th manifold in the chain. -/
  dim : Fin (n + 1) → ℕ
  /-- Carrier type of the $i$-th manifold $M_i$. -/
  manifold : Fin (n + 1) → Type*
  /-- Topology on the $i$-th manifold $M_i$. -/
  [topologicalSpace : ∀ i, TopologicalSpace (manifold i)]
  /-- Euclidean chart structure on the $i$-th manifold $M_i$. -/
  [chartedSpace : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (dim i))) (manifold i)]
  [isManifold : ∀ i, IsManifold (eucModel (dim i)) ∞ (manifold i)]
  [t2Space : ∀ i, T2Space (manifold i)]
  [secondCountable : ∀ i, SecondCountableTopology (manifold i)]
  [connectedSpace : ∀ i, ConnectedSpace (manifold i)]
  /-- The $i$-th smooth transition map $\Lambda_{i+1} : M_i \to M_{i+1}$. -/
  layer : (i : Fin n) → manifold i.castSucc → manifold i.succ
  /-- Smoothness of each layer map $\Lambda_{i+1}$. -/
  contMDiff_layer : ∀ i : Fin n,
    ContMDiff (eucModel (dim i.castSucc)) (eucModel (dim i.succ)) ∞ (layer i)
  /-- Smooth Riemannian metric $g^{(n)}$ on the output manifold $M_n$. -/
  outputMetric : Bundle.ContMDiffRiemannianMetric (eucModel (dim (Fin.last n))) ∞
    (EuclideanSpace ℝ (Fin (dim (Fin.last n))))
    (fun x : manifold (Fin.last n) ↦ TangentSpace (eucModel (dim (Fin.last n))) x)

namespace ManifoldChain

variable {n : ℕ} (C : ManifoldChain n)

/-- Topological space instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instTopologicalSpace (i : Fin (n + 1)) : TopologicalSpace (C.manifold i) :=
  C.topologicalSpace i

/-- Charted space instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instChartedSpace (i : Fin (n + 1)) :
    ChartedSpace (EuclideanSpace ℝ (Fin (C.dim i))) (C.manifold i) :=
  C.chartedSpace i

/-- Smooth manifold instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instIsManifold (i : Fin (n + 1)) : IsManifold (eucModel (C.dim i)) ∞ (C.manifold i) :=
  C.isManifold i

/-- Hausdorff ($T_2$) instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instT2Space (i : Fin (n + 1)) : T2Space (C.manifold i) :=
  C.t2Space i

/-- Second-countable topology instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instSecondCountableTopology (i : Fin (n + 1)) :
    SecondCountableTopology (C.manifold i) :=
  C.secondCountable i

/-- Connectedness instance on the $i$-th manifold $M_i$ of a `ManifoldChain`. -/
instance instConnectedSpace (i : Fin (n + 1)) : ConnectedSpace (C.manifold i) :=
  C.connectedSpace i

/-- Local compactness of each manifold $M_i$, inherited from finite-dimensional Euclidean charts. -/
instance instLocallyCompactSpace (i : Fin (n + 1)) : LocallyCompactSpace (C.manifold i) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (C.dim i))) (C.manifold i)

/-- Regular Hausdorff ($T_3$) separation on each manifold $M_i$ in the chain. -/
instance instT3Space (i : Fin (n + 1)) : T3Space (C.manifold i) :=
  inferInstance

/-- Every manifold in the chain is path-connected, being a connected manifold modelled on a
real normed space. -/
theorem pathConnectedSpace (i : Fin (n + 1)) : PathConnectedSpace (C.manifold i) := by
  have : LocallyPathConnectedSpace (C.manifold i) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (C.dim i))) (C.manifold i)
  exact pathConnectedSpace_iff_connectedSpace.mpr (C.connectedSpace i)

/-- Every manifold in the chain is nonempty. -/
theorem nonempty (i : Fin (n + 1)) : Nonempty (C.manifold i) :=
  ConnectedSpace.toNonempty

/-- Rank-dichotomy hypothesis on layer maps: non-contracting layers ($\dim M_i \le \dim M_{i+1}$)
are smooth embeddings, and dimension-reducing layers ($\dim M_{i+1} < \dim M_i$) are smooth
submersions. -/
def SatisfiesAssumption2 : Prop :=
  ∀ i : Fin n,
    (C.dim i.castSucc ≤ C.dim i.succ →
      Manifold.IsSmoothEmbedding (eucModel (C.dim i.castSucc))
        (eucModel (C.dim i.succ)) ∞ (C.layer i)) ∧
    (C.dim i.succ < C.dim i.castSucc →
      Manifold.IsSubmersion (eucModel (C.dim i.castSucc))
        (eucModel (C.dim i.succ)) ∞ (C.layer i))

@[simp]
theorem satisfiesAssumption2_iff :
    C.SatisfiesAssumption2 ↔
      ∀ i : Fin n,
        (C.dim i.castSucc ≤ C.dim i.succ →
          Manifold.IsSmoothEmbedding (eucModel (C.dim i.castSucc))
            (eucModel (C.dim i.succ)) ∞ (C.layer i)) ∧
        (C.dim i.succ < C.dim i.castSucc →
          Manifold.IsSubmersion (eucModel (C.dim i.castSucc))
            (eucModel (C.dim i.succ)) ∞ (C.layer i)) :=
  Iff.rfl

/-- Under `SatisfiesAssumption2`, every non-contracting layer map is a smooth embedding. -/
theorem isSmoothEmbedding_layer (hC : C.SatisfiesAssumption2) (i : Fin n)
    (hdim : C.dim i.castSucc ≤ C.dim i.succ) :
    Manifold.IsSmoothEmbedding (eucModel (C.dim i.castSucc))
      (eucModel (C.dim i.succ)) ∞ (C.layer i) :=
  (hC i).1 hdim

/-- Under `SatisfiesAssumption2`, every dimension-reducing layer map is a smooth submersion. -/
theorem isSubmersion_layer (hC : C.SatisfiesAssumption2) (i : Fin n)
    (hdim : C.dim i.succ < C.dim i.castSucc) :
    Manifold.IsSubmersion (eucModel (C.dim i.castSucc))
      (eucModel (C.dim i.succ)) ∞ (C.layer i) :=
  (hC i).2 hdim

private def castManifold {i j : Fin (n + 1)} (h : i = j) : C.manifold i → C.manifold j :=
  fun x ↦ h ▸ x

private theorem castManifold_heq {i j : Fin (n + 1)} (h : i = j) (x : C.manifold i) :
    HEq (C.castManifold h x) x := by
  subst h
  rfl

private theorem contMDiff_castManifold {i j : Fin (n + 1)} (h : i = j) :
    ContMDiff (eucModel (C.dim i)) (eucModel (C.dim j)) ∞ (C.castManifold h) := by
  subst h
  exact contMDiff_id

private theorem isSmoothEmbedding_castManifold {i j : Fin (n + 1)} (h : i = j) :
    Manifold.IsSmoothEmbedding (eucModel (C.dim i)) (eucModel (C.dim j)) ∞
      (C.castManifold h) := by
  subst h
  exact Manifold.IsSmoothEmbedding.id

private theorem isSubmersion_castManifold {i j : Fin (n + 1)} (h : i = j) :
    Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim j)) ∞ (C.castManifold h) := by
  subst h
  change Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim i)) ∞ id
  rw [isSubmersion_eucModel_iff_surjective_mfderiv contMDiff_id]
  intro x
  simpa [mfderiv_id] using Function.surjective_id

private def transitionStep (i : Fin (n + 1)) :
    (d : ℕ) → (hd : i.1 + d < n + 1) → C.manifold i → C.manifold ⟨i.1 + d, hd⟩
  | 0, _, x => x
  | d + 1, hd, x =>
    let m : Fin n := ⟨i.1 + d, by omega⟩
    C.layer m (transitionStep i d (by omega) x)

private theorem transitionStep_heq (i : Fin (n + 1)) {d₁ d₂ : ℕ}
    (hd₁ : i.1 + d₁ < n + 1) (hd₂ : i.1 + d₂ < n + 1) (h : d₁ = d₂) (x : C.manifold i) :
    HEq (C.transitionStep i d₁ hd₁ x) (C.transitionStep i d₂ hd₂ x) := by
  subst h
  rfl

private theorem transitionStep_heq_of_eq {i₁ i₂ : Fin (n + 1)} (hi : i₁ = i₂)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : i₁.1 + d₁ < n + 1) (h₂ : i₂.1 + d₂ < n + 1)
    {x₁ : C.manifold i₁} {x₂ : C.manifold i₂} (hx : HEq x₁ x₂) :
    HEq (C.transitionStep i₁ d₁ h₁ x₁) (C.transitionStep i₂ d₂ h₂ x₂) := by
  subst hi
  subst hd
  cases hx
  rfl

private theorem layer_heq {m₁ m₂ : Fin n} (hm : m₁ = m₂)
    {x₁ : C.manifold m₁.castSucc} {x₂ : C.manifold m₂.castSucc} (hx : HEq x₁ x₂) :
    HEq (C.layer m₁ x₁) (C.layer m₂ x₂) := by
  subst hm
  cases hx
  rfl

private theorem transitionStep_comp_heq (i : Fin (n + 1)) (d₁ d₂ : ℕ)
    (hd₁ : i.1 + d₁ < n + 1) (hd₂ : (i.1 + d₁) + d₂ < n + 1) (hd : i.1 + (d₁ + d₂) < n + 1)
    (x : C.manifold i) :
    HEq (C.transitionStep ⟨i.1 + d₁, hd₁⟩ d₂ hd₂ (C.transitionStep i d₁ hd₁ x))
      (C.transitionStep i (d₁ + d₂) hd x) := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    dsimp only [transitionStep]
    exact C.layer_heq (Fin.ext (Nat.add_assoc i.1 d₁ d₂))
      (ih (by omega) (by omega))

private theorem contMDiff_transitionStep (i : Fin (n + 1)) (d : ℕ) (hd : i.1 + d < n + 1) :
    ContMDiff (eucModel (C.dim i)) (eucModel (C.dim ⟨i.1 + d, hd⟩)) ∞
      (C.transitionStep i d hd) := by
  induction d with
  | zero => exact contMDiff_id
  | succ d ih =>
    exact (C.contMDiff_layer ⟨i.1 + d, by omega⟩).comp (ih (by omega))

private theorem isSmoothEmbedding_cod_eq {d₁ : ℕ} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    {j₁ j₂ : Fin (n + 1)} (hj : j₁ = j₂) {f : M₁ → C.manifold j₁}
    (hf : Manifold.IsSmoothEmbedding (eucModel d₁) (eucModel (C.dim j₁)) ∞ f) :
    Manifold.IsSmoothEmbedding (eucModel d₁) (eucModel (C.dim j₂)) ∞ (fun x ↦ hj ▸ f x) := by
  subst hj
  exact hf

private theorem isSubmersion_cod_eq {d₁ : ℕ} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    {j₁ j₂ : Fin (n + 1)} (hj : j₁ = j₂) {f : M₁ → C.manifold j₁}
    (hf : Manifold.IsSubmersion (eucModel d₁) (eucModel (C.dim j₁)) ∞ f) :
    Manifold.IsSubmersion (eucModel d₁) (eucModel (C.dim j₂)) ∞ (fun x ↦ hj ▸ f x) := by
  subst hj
  exact hf

private theorem isSmoothEmbedding_transitionStep (hC : C.SatisfiesAssumption2)
    (i : Fin (n + 1)) (d : ℕ) (hd : i.1 + d < n + 1)
    (hmono : ∀ m : Fin n, i.1 ≤ m.1 → m.1 < i.1 + d → C.dim m.castSucc ≤ C.dim m.succ) :
    Manifold.IsSmoothEmbedding (eucModel (C.dim i)) (eucModel (C.dim ⟨i.1 + d, hd⟩)) ∞
      (C.transitionStep i d hd) := by
  induction d with
  | zero => exact Manifold.IsSmoothEmbedding.id
  | succ d ih =>
    let m : Fin n := ⟨i.1 + d, by omega⟩
    have hm : C.dim m.castSucc ≤ C.dim m.succ :=
      hmono m (Nat.le_add_right i.1 d) (Nat.lt_succ_self (i.1 + d))
    have ih' := C.isSmoothEmbedding_cod_eq (j₁ := ⟨i.1 + d, m.castSucc.2⟩) (j₂ := m.castSucc)
      rfl (ih m.castSucc.2 (fun k hk₁ hk₂ ↦ hmono k hk₁ (Nat.lt_succ_of_lt hk₂)))
    have hcomp := isSmoothEmbedding_eucModel_comp (C.isSmoothEmbedding_layer hC m hm) ih'
    exact hcomp

private theorem isSubmersion_transitionStep (hC : C.SatisfiesAssumption2)
    (i : Fin (n + 1)) (d : ℕ) (hd : i.1 + d < n + 1)
    (hanti : ∀ m : Fin n, i.1 ≤ m.1 → m.1 < i.1 + d → C.dim m.succ < C.dim m.castSucc) :
    Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim ⟨i.1 + d, hd⟩)) ∞
      (C.transitionStep i d hd) := by
  induction d with
  | zero =>
    change Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim i)) ∞ id
    rw [isSubmersion_eucModel_iff_surjective_mfderiv contMDiff_id]
    intro x
    simpa [mfderiv_id] using Function.surjective_id
  | succ d ih =>
    let m : Fin n := ⟨i.1 + d, by omega⟩
    have hm : C.dim m.succ < C.dim m.castSucc :=
      hanti m (Nat.le_add_right i.1 d) (Nat.lt_succ_self (i.1 + d))
    have ih' := C.isSubmersion_cod_eq (j₁ := ⟨i.1 + d, m.castSucc.2⟩) (j₂ := m.castSucc)
      rfl (ih m.castSucc.2 (fun k hk₁ hk₂ ↦ hanti k hk₁ (Nat.lt_succ_of_lt hk₂)))
    have hcomp := isSubmersion_eucModel_comp (C.isSubmersion_layer hC m hm) ih'
    exact hcomp

/-- The composite smooth map $\Lambda_j \circ \cdots \circ \Lambda_{i+1} : M_i \to M_j$
for $i \le j$. -/
def transitionMap (i j : Fin (n + 1)) (hij : i ≤ j) : C.manifold i → C.manifold j :=
  C.castManifold (Fin.ext (Nat.add_sub_of_le hij) :
      (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j) ∘
    C.transitionStep i (j.1 - i.1) (by omega)

/-- The transition map from $M_i$ to itself is the identity. -/
@[simp]
theorem transitionMap_self (i : Fin (n + 1)) (hii : i ≤ i := le_rfl) :
    C.transitionMap i i hii = id := by
  funext x
  apply eq_of_heq
  have h1 : HEq (C.transitionMap i i hii x) (C.transitionStep i (i.1 - i.1) (by omega) x) :=
    C.castManifold_heq _ _
  have h2 : HEq (C.transitionStep i (i.1 - i.1) (by omega) x)
      (C.transitionStep i 0 (by omega) x) :=
    C.transitionStep_heq i (by omega) (by omega) (Nat.sub_self i.1) x
  exact h1.trans h2

/-- The single-step transition map from $M_i$ to $M_{i+1}$ is the layer map $\Lambda_{i+1}$. -/
@[simp]
theorem transitionMap_succ (i : Fin n)
    (h : i.castSucc ≤ i.succ := Fin.castSucc_le_succ i) :
    C.transitionMap i.castSucc i.succ h = C.layer i := by
  funext x
  apply eq_of_heq
  have hsub : (i.succ).1 - (i.castSucc).1 = 1 := by simp
  have h1 : HEq (C.transitionMap i.castSucc i.succ h x)
      (C.transitionStep i.castSucc ((i.succ).1 - (i.castSucc).1) (by omega) x) :=
    C.castManifold_heq _ _
  have h2 : HEq (C.transitionStep i.castSucc ((i.succ).1 - (i.castSucc).1) (by omega) x)
      (C.transitionStep i.castSucc 1 (by omega) x) :=
    C.transitionStep_heq i.castSucc (by omega) (by omega) hsub x
  exact h1.trans h2

/-- Transition maps compose functorially along $i \le j \le k$. -/
theorem transitionMap_comp {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    C.transitionMap j k hjk ∘ C.transitionMap i j hij =
      C.transitionMap i k (hij.trans hjk) := by
  funext x
  simp only [Function.comp_apply]
  apply eq_of_heq
  have hij_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j :=
    Fin.ext (Nat.add_sub_of_le hij)
  have h1 : HEq (C.transitionMap j k hjk (C.transitionMap i j hij x))
      (C.transitionStep j (k.1 - j.1) (by omega) (C.transitionMap i j hij x)) :=
    C.castManifold_heq _ _
  have h2 : HEq (C.transitionStep j (k.1 - j.1) (by omega) (C.transitionMap i j hij x))
      (C.transitionStep ⟨i.1 + (j.1 - i.1), by omega⟩ (k.1 - j.1) (by omega)
        (C.transitionStep i (j.1 - i.1) (by omega) x)) :=
    C.transitionStep_heq_of_eq hij_eq.symm rfl (by omega) (by omega) (C.castManifold_heq _ _)
  have h3 : HEq (C.transitionStep ⟨i.1 + (j.1 - i.1), by omega⟩ (k.1 - j.1) (by omega)
        (C.transitionStep i (j.1 - i.1) (by omega) x))
      (C.transitionStep i ((j.1 - i.1) + (k.1 - j.1)) (by omega) x) :=
    C.transitionStep_comp_heq i (j.1 - i.1) (k.1 - j.1) (by omega) (by omega) (by omega) x
  have hsub : (j.1 - i.1) + (k.1 - j.1) = k.1 - i.1 := by
    have hij' : i.1 ≤ j.1 := hij
    have hjk' : j.1 ≤ k.1 := hjk
    omega
  have h4 : HEq (C.transitionStep i ((j.1 - i.1) + (k.1 - j.1)) (by omega) x)
      (C.transitionStep i (k.1 - i.1) (by omega) x) :=
    C.transitionStep_heq i (by omega) (by omega) hsub x
  have h5 : HEq (C.transitionStep i (k.1 - i.1) (by omega) x)
      (C.transitionMap i k (hij.trans hjk) x) :=
    (C.castManifold_heq _ _).symm
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Pointwise form of functorial composition for transition maps along $i \le j \le k$. -/
theorem transitionMap_comp_apply {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (x : C.manifold i) :
    C.transitionMap j k hjk (C.transitionMap i j hij x) =
      C.transitionMap i k (hij.trans hjk) x :=
  congrFun (C.transitionMap_comp hij hjk) x

/-- Every composite transition map is $C^\infty$. -/
theorem contMDiff_transitionMap (i j : Fin (n + 1)) (hij : i ≤ j) :
    ContMDiff (eucModel (C.dim i)) (eucModel (C.dim j)) ∞ (C.transitionMap i j hij) :=
  (C.contMDiff_castManifold _).comp (C.contMDiff_transitionStep i (j.1 - i.1) (by omega))

/-- If dimensions are nondecreasing along $[i, j]$, the transition map is a smooth embedding. -/
theorem isSmoothEmbedding_transitionMap (hC : C.SatisfiesAssumption2)
    (i j : Fin (n + 1)) (hij : i ≤ j)
    (hmono : ∀ m : Fin n, i.1 ≤ m.1 → m.1 < j.1 → C.dim m.castSucc ≤ C.dim m.succ) :
    Manifold.IsSmoothEmbedding (eucModel (C.dim i)) (eucModel (C.dim j)) ∞
      (C.transitionMap i j hij) :=
  isSmoothEmbedding_eucModel_comp (C.isSmoothEmbedding_castManifold _)
    (C.isSmoothEmbedding_transitionStep hC i (j.1 - i.1) (by omega)
      (fun m hm₁ hm₂ ↦ hmono m hm₁ (by omega)))

/-- If dimensions are strictly decreasing along $[i, j]$, the transition map is a smooth
submersion. -/
theorem isSubmersion_transitionMap (hC : C.SatisfiesAssumption2)
    (i j : Fin (n + 1)) (hij : i ≤ j)
    (hanti : ∀ m : Fin n, i.1 ≤ m.1 → m.1 < j.1 → C.dim m.succ < C.dim m.castSucc) :
    Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim j)) ∞
      (C.transitionMap i j hij) :=
  isSubmersion_eucModel_comp (C.isSubmersion_castManifold _)
    (C.isSubmersion_transitionStep hC i (j.1 - i.1) (by omega)
      (fun m hm₁ hm₂ ↦ hanti m hm₁ (by omega)))

/-- The full neural network map $\mathcal{N} = \Lambda_n \circ \cdots \circ \Lambda_1 :
M_0 \to M_n$. -/
def networkMap : C.manifold 0 → C.manifold (Fin.last n) :=
  C.transitionMap 0 (Fin.last n) (Fin.zero_le _)

theorem networkMap_def :
    C.networkMap = C.transitionMap 0 (Fin.last n) (Fin.zero_le _) := by
  rfl

/-- The tail map from the $k$-th manifold $M_k$ to the output manifold $M_n$. -/
def tailMap (k : Fin (n + 1)) : C.manifold k → C.manifold (Fin.last n) :=
  C.transitionMap k (Fin.last n) (Fin.le_last k)

theorem tailMap_def (k : Fin (n + 1)) :
    C.tailMap k = C.transitionMap k (Fin.last n) (Fin.le_last k) := by
  rfl

/-- The tail map $\mathcal{N}_{i+1} = \Lambda_n \circ \cdots \circ \Lambda_{i+1} :
M_i \to M_n$ starting at the domain of the $i$-th layer. -/
def layerTailMap (i : Fin n) : C.manifold i.castSucc → C.manifold (Fin.last n) :=
  C.transitionMap i.castSucc (Fin.last n) (Fin.le_last _)

theorem layerTailMap_def (i : Fin n) :
    C.layerTailMap i = C.transitionMap i.castSucc (Fin.last n) (Fin.le_last _) := by
  rfl

@[simp]
theorem tailMap_zero : C.tailMap 0 = C.networkMap := by
  rfl

@[simp]
theorem tailMap_castSucc (i : Fin n) : C.tailMap i.castSucc = C.layerTailMap i := by
  rfl

@[simp]
theorem tailMap_last : C.tailMap (Fin.last n) = id :=
  C.transitionMap_self (Fin.last n)

/-- Precomposing the tail map from $M_j$ with the transition map $M_i \to M_j$ yields the tail
map from $M_i$. -/
theorem tailMap_comp_transitionMap {i j : Fin (n + 1)} (hij : i ≤ j) :
    C.tailMap j ∘ C.transitionMap i j hij = C.tailMap i :=
  C.transitionMap_comp hij (Fin.le_last j)

/-- Pointwise form of `tailMap_comp_transitionMap`. -/
theorem tailMap_transitionMap_apply {i j : Fin (n + 1)} (hij : i ≤ j) (x : C.manifold i) :
    C.tailMap j (C.transitionMap i j hij x) = C.tailMap i x :=
  congrFun (C.tailMap_comp_transitionMap hij) x

/-- Factoring the layer tail map $\mathcal{N}_{i+1} : M_i \to M_n$ through $\Lambda_{i+1}$. -/
theorem tailMap_succ_comp_layer (i : Fin n) :
    C.tailMap i.succ ∘ C.layer i = C.layerTailMap i := by
  rw [← C.transitionMap_succ i, tailMap_def, layerTailMap_def, C.transitionMap_comp]

/-- Smoothness of the full network map $\mathcal{N} : M_0 \to M_n$. -/
theorem contMDiff_networkMap :
    ContMDiff (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last n))) ∞ C.networkMap :=
  C.contMDiff_transitionMap 0 (Fin.last n) (Fin.zero_le _)

/-- Smoothness of each tail map $M_k \to M_n$. -/
theorem contMDiff_tailMap (k : Fin (n + 1)) :
    ContMDiff (eucModel (C.dim k)) (eucModel (C.dim (Fin.last n))) ∞ (C.tailMap k) :=
  C.contMDiff_transitionMap k (Fin.last n) (Fin.le_last k)

/-- Smoothness of each layer tail map $\mathcal{N}_{i+1} : M_i \to M_n$. -/
theorem contMDiff_layerTailMap (i : Fin n) :
    ContMDiff (eucModel (C.dim i.castSucc)) (eucModel (C.dim (Fin.last n))) ∞
      (C.layerTailMap i) :=
  C.contMDiff_transitionMap i.castSucc (Fin.last n) (Fin.le_last _)

/-- When every layer strictly reduces dimension, every tail map $\mathcal{N}_k : M_k \to M_n$
is a smooth submersion. -/
theorem isSubmersion_tailMap (hC : C.SatisfiesAssumption2)
    (hanti : ∀ m : Fin n, C.dim m.succ < C.dim m.castSucc) (k : Fin (n + 1)) :
    Manifold.IsSubmersion (eucModel (C.dim k)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap k) :=
  C.isSubmersion_transitionMap hC k (Fin.last n) (Fin.le_last k) (fun m _ _ ↦ hanti m)

/-- When every layer strictly reduces dimension, the full network map $\mathcal{N} : M_0 \to M_n$
is a smooth submersion. -/
theorem isSubmersion_networkMap (hC : C.SatisfiesAssumption2)
    (hanti : ∀ m : Fin n, C.dim m.succ < C.dim m.castSucc) :
    Manifold.IsSubmersion (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last n))) ∞ C.networkMap :=
  C.isSubmersion_tailMap hC hanti 0

end ManifoldChain

end Papers.arxiv_2201_09656
