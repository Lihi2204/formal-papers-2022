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

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import PaperLib.Geometry.RiemannianMetric.SingularPseudoDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.NonSubmersionCounterexample
public import Papers.arxiv_2201_09656.QuotientGeometry
public import Papers.arxiv_2201_09656.SingularExamples
public import Papers.arxiv_2201_09656.SmoothLayer
public import Papers.arxiv_2201_09656.SubmersionQuotient
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Equivalence Classes, Cauchy Null Curves, and Level Curves

This module formalizes Sections 5.1 (*Equivalence classes of a neural network*,
`\label{subsec:equivalence}`) and 5.2 (*Level curves*, `\label{subsec:level}`) of Alessandro
Benfenati and Alessio Marta, *A singular Riemannian geometry approach to Deep Neural Networks I.
Theoretical foundations* (`arXiv:2201.09656v2`), under standard Lean axioms. Section 5.3 lives in
`Papers.«arxiv-2201.09656».ParameterSpaceApplications`.

## Main declarations

* `ManifoldChain.cauchyNullCurve_tailMap_eq`,
  `ManifoldChain.cauchyNullCurve_of_vectorField_tailMap_eq`,
  `ManifoldChain.mem_verticalSubspace_of_pseudoLength_eq_zero`: Cauchy null curves
  $\dot{\gamma} = v$ with $v \in \ker g^{(i)}$ keep $\mathcal{N}_i$ constant, have zero
  pseudolength, and stay inside $[p]_i$; conversely piecewise $C^1$ null curves have vertical
  interior velocities.
* `ManifoldChain.isEmbeddedSubmanifold_fiber_of_isSubmersion`,
  `ManifoldChain.fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion`,
  `ManifoldChain.connectedComponentIn_fiber_subset_equivClass_of_isSubmersion`,
  `ManifoldChain.exists_local_verticalFrame_of_isSubmersion`,
  `ManifoldChain.equivClass_eq_union_nullCurves_of_isSubmersion`,
  `ManifoldChain.equivalenceClass_summary_of_isSubmersion`,
  `ManifoldChain.inputEquivalenceClass_summary_of_isSubmersion`: smooth submanifold fibers,
  connected-component containment/equality, smooth local frames of $\mathcal{V}M_i = \ker g^{(i)}$,
  and union-of-null-curves representation for $M_i$ and $M_0$.
* `Papers.«arxiv-2201.09656».ackleyFunction`, `ackleyFunction_symm`, `ackleyLevelSet`,
  `ackleyFunction_disconnected_levelSet`: symmetry and topological disconnection of the Ackley
  level set at `ackleyFunction 1 0` into four separate connected components containing `(1, 0)`,
  `(-1, 0)`, `(0, 1)`, and `(0, -1)`.
* `Papers.«arxiv-2201.09656».univOpenDiffeomorph`, `levelCurveTargetFn`, `levelCurveSoftplusNet`:
  global diffeomorphism $\mathbb{R}^d \simeq \mathrm{univOpen}\ d$ and the two-layer softplus
  network computing $\ln(1 + (1 + e^{2x_0 + x_1})^4)$.
* `Papers.«arxiv-2201.09656».levelCurveSoftplusNet_pullbackMetric_matrix`,
  `Papers.«arxiv-2201.09656».levelCurveSoftplusNet_eq17_asymmetric_ne`,
  `Papers.«arxiv-2201.09656».levelCurveSoftplusNet_nullSubspace_eq`,
  `Papers.«arxiv-2201.09656».levelCurveSoftplusNet_cauchy_unique`: exact symmetric pullback Gram
  matrix $g^{(0)}$, refutation of the asymmetric $(0, 1)$-entry in Eq. (19), one-dimensional null
  space $\mathrm{Span}\{(1, -2)^T\}$, and unique null-curve solution recovering each level line.

## Source correspondence

* Section 5.1 (`\label{subsec:equivalence}`, `Manuscript.tex` lines 779–798,
  `\label{eq:cauchy_null}` and Remark): `ManifoldChain.cauchyNullCurve_tailMap_eq`,
  `ManifoldChain.cauchyNullCurve_of_vectorField_tailMap_eq`,
  `ManifoldChain.mem_verticalSubspace_of_pseudoLength_eq_zero`,
  `ManifoldChain.isEmbeddedSubmanifold_fiber_of_isSubmersion`,
  `ManifoldChain.exists_smoothCauchyNullCurve_of_mem_connectedComponentIn`,
  `ManifoldChain.fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion`,
  `ManifoldChain.connectedComponentIn_fiber_subset_equivClass_of_isSubmersion`,
  `ManifoldChain.exists_local_verticalFrame_of_isSubmersion`,
  `ManifoldChain.equivClass_eq_union_nullCurves_of_isSubmersion`,
  `ManifoldChain.equivalenceClass_summary_of_isSubmersion`,
  `ManifoldChain.inputEquivalenceClass_summary_of_isSubmersion`.
* Section 5.2 (`\label{subsec:level}`, `Manuscript.tex` lines 800–818, Eq. (16) and Figure
  `fig:ackley_function`): `ackleyFunction`, `ackleyFunction_symm`, `ackleyLevelSet`,
  `ackleyFunction_one_zero_lt_barrier`, `ackleyFunction_disconnected_levelSet`.
* Section 5.2 (`Manuscript.tex` lines 821–891, `\label{eq:example}`, `\label{eq:Exweigths}`,
  Figure `fig:example`, Eq. (19)–(20)): `levelCurveTargetFn`, `levelCurveSoftplusNet`,
  `levelCurveSoftplusNet_hasFullRank`, `levelCurveSoftplusNet_satisfiesAssumption2`,
  `levelCurveSoftplusNet_isSubmersion_networkMap`, `levelCurveSoftplusNet_networkMap_apply`,
  `levelCurveSoftplusNet_pullbackMetric_matrix`, `levelCurveSoftplusNet_eq17_asymmetric_ne`,
  `levelCurveSoftplusNet_nullSubspace_eq`, `levelCurveSoftplusNet_cauchy_unique`,
  `levelCurveSoftplusNet_equivClass_eq`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2201_09656

/-! ### Equivalence Classes, Local Vertical Frames, and Cauchy Null Curves (Section 5.1) -/

namespace ManifoldChain

variable {n : ℕ} (C : ManifoldChain n)

/-- Any $C^1$ curve $\gamma : \mathbb{R} \to M_i$ starting at $\gamma(0) = p$ whose tangent
vector $\dot{\gamma}(t)$ everywhere lies in $\mathcal{V}_{\gamma(t)} M_i = \ker g^{(i)}_{\gamma(t)}$
keeps $\mathcal{N}_i \circ \gamma$ constant, has zero pseudolength $\ell_i(\gamma) = 0$, and stays
inside $[p]_i$ for all $t \in \mathbb{R}$. -/
theorem cauchyNullCurve_tailMap_eq (i : Fin (n + 1)) {p : C.manifold i}
    {γ : ℝ → C.manifold i} (hγ : ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) 1 γ)
    (h0 : γ 0 = p)
    (hnull : ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 ∈ C.verticalSubspace i (γ t)) :
    (∀ t : ℝ, C.tailMap i (γ t) = C.tailMap i p) ∧
      C.pseudoLength i γ = 0 ∧
      (∀ t : ℝ, γ t ∈ C.equivClass i p) := by
  have hcomp_md : MDifferentiable 𝓘(ℝ) (eucModel (C.dim (Fin.last n))) (C.tailMap i ∘ γ) :=
    ((C.contMDiff_tailMap i).mdifferentiable (by simp)).comp (hγ.mdifferentiable (by simp))
  have hzero : ∀ t : ℝ,
      mfderiv 𝓘(ℝ) (eucModel (C.dim (Fin.last n))) (C.tailMap i ∘ γ) t = 0 := fun t ↦ by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    let r : ℝ := s
    have hs : s = r • (1 : TangentSpace 𝓘(ℝ) t) := by change r = r * (1 : ℝ); ring
    have h1 : mfderiv 𝓘(ℝ) (eucModel (C.dim (Fin.last n))) (C.tailMap i ∘ γ) t 1 = 0 := by
      rw [mfderiv_comp_apply t ((C.contMDiff_tailMap i (γ t)).mdifferentiableAt (by simp))
        (hγ.mdifferentiable (by simp) t)]
      have hker := hnull t
      rw [C.verticalSubspace_eq_ker_mfderiv] at hker
      exact hker
    rw [hs, ContinuousLinearMap.map_smul, h1, smul_zero, zero_apply]
  have hconst : ∀ t : ℝ, C.tailMap i (γ t) = C.tailMap i p := fun t ↦ by
    rw [← h0]
    exact hcomp_md.apply_eq_of_mfderiv_eq_zero hzero t 0
  have hlen : C.pseudoLength i γ = 0 :=
    C.pseudoLength_eq_zero_of_tailMap_const i
      (TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ.contMDiffOn)
      (fun s _ ↦ hconst s)
  have hmem : ∀ t : ℝ, γ t ∈ C.equivClass i p := fun t ↦ by
    rw [C.mem_equivClass_iff]
    let η : ℝ → C.manifold i := fun s ↦ γ (s * t)
    have hη : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim i)) 1 η (Icc 0 1) :=
      (hγ.comp (contDiff_id.mul contDiff_const).contMDiff).contMDiffOn
    refine C.indistinguishable_of_contMDiffOn_tailMap_const i hη
      (by simp [η, h0]) (by simp [η]) (fun s _ ↦ hconst (s * t))
  exact ⟨hconst, hlen, hmem⟩

/-- Any $C^1$ solution $\gamma : \mathbb{R} \to M_i$ to the Cauchy problem
$\dot{\gamma} = V(\gamma)$, $\gamma(0) = p$, for a vertical vector field
$V_x \in \ker g^{(i)}_x$ keeps $\mathcal{N}_i$ constant, has zero pseudolength, and remains inside
$[p]_i$ (`\label{eq:cauchy_null}`). -/
theorem cauchyNullCurve_of_vectorField_tailMap_eq (i : Fin (n + 1)) {p : C.manifold i}
    (V : Π x : C.manifold i, TangentSpace (eucModel (C.dim i)) x)
    (hV : ∀ x : C.manifold i, V x ∈ (C.pullbackMetric i).nullSubspace x)
    {γ : ℝ → C.manifold i} (hγ : ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) 1 γ)
    (h0 : γ 0 = p)
    (hode : ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 = V (γ t)) :
    (∀ t : ℝ, C.tailMap i (γ t) = C.tailMap i p) ∧
      C.pseudoLength i γ = 0 ∧
      (∀ t : ℝ, γ t ∈ C.equivClass i p) :=
  C.cauchyNullCurve_tailMap_eq i hγ h0 fun t ↦ by
    rw [hode t, C.verticalSubspace_def]
    exact hV (γ t)

/-- Conversely, every piecewise $C^1$ curve $\gamma : [0, 1] \to M_i$ with zero pseudolength
$\ell_i(\gamma) = 0$ keeps $\mathcal{N}_i \circ \gamma$ constant on $[0, 1]$ and has vertical
velocity $\dot{\gamma}(t) \in \mathcal{V}_{\gamma(t)} M_i$ at every $t \in (0, 1)$. -/
theorem mem_verticalSubspace_of_pseudoLength_eq_zero (i : Fin (n + 1)) {γ : ℝ → C.manifold i}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1)
    (hlen : C.pseudoLength i γ = 0) :
    (∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = C.tailMap i (γ 0)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 ∈ C.verticalSubspace i (γ t) := by
  rw [C.pseudoLength_eq_outputCurveLength_tailMap i hγ, outputCurveLength_def] at hlen
  have hγN := Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
    ((C.contMDiff_tailMap i).of_le (by simp))
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = C.tailMap i (γ 0) := fun s hs ↦ by
    simpa using C.outputSingularMetric.eqOn_const_of_pseudoLength_eq_zero
      C.isPosDef_outputSingularMetric hγN hlen s hs
  refine ⟨hconst, fun t ht ↦ ?_⟩
  by_cases hmd : MDifferentiableAt 𝓘(ℝ) (eucModel (C.dim i)) γ t
  · rw [C.verticalSubspace_eq_ker_mfderiv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← mfderiv_comp_apply t ((C.contMDiff_tailMap i (γ t)).mdifferentiableAt (by simp)) hmd]
    have hev : C.tailMap i ∘ γ =ᶠ[𝓝 t] fun _ : ℝ ↦ C.tailMap i (γ 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hconst s ⟨hs.1.le, hs.2.le⟩
    simp [hev.mfderiv_eq, mfderiv_const]
  · rw [mfderiv_zero_of_not_mdifferentiableAt hmd, zero_apply]
    exact Submodule.zero_mem _

/-- Fact 2(a) of Section 5.1: whenever $\mathcal{N}_i : M_i \to M_n$ is a smooth submersion,
every fiber $\mathcal{N}_i^{-1}(a)$ is a $(d_i - d_n)$-dimensional $C^\infty$ embedded submanifold
of $M_i$ (even without assuming connected fibers). -/
theorem isEmbeddedSubmanifold_fiber_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (a : C.manifold (Fin.last n)) :
    Manifold.IsEmbeddedSubmanifold (eucModel (C.dim i)) ∞ (C.dim i - C.dim (Fin.last n))
      (C.tailMap i ⁻¹' {a}) := by
  have x₀ : C.manifold i := Classical.arbitrary (C.manifold i)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim (Fin.last n)))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim i))) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
        (C.tailMap i) x₀).toLinearMap) (hsub.surjective_mfderiv (by simp) x₀)
  have hreg : TauCeti.IsRegularValue (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
      (C.tailMap i) a :=
    TauCeti.isRegularValue_iff.mpr fun z _ ↦
      TauCeti.isRegularPoint_iff.mpr (hsub.surjective_mfderiv (by simp) z)
  simpa only [finrank_euclideanSpace_fin] using
    Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := ∞) (by simp)
      (C.contMDiff_tailMap i) BoundarylessManifold.isInteriorPoint hreg hdim

/-- On any smooth submersion fiber $\mathcal{N}_i^{-1}(\mathcal{N}_i(p))$, every point $y$ in the
connected component of $p$ is joined to $p$ by a $C^\infty$ Cauchy null curve in $M_i$. -/
theorem exists_smoothCauchyNullCurve_of_mem_connectedComponentIn (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    {p y : C.manifold i}
    (hy : y ∈ connectedComponentIn (C.tailMap i ⁻¹' {C.tailMap i p}) p) :
    ∃ γ : ℝ → C.manifold i,
      ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) ∞ γ ∧ γ 0 = p ∧ γ 1 = y ∧
        (∀ t : ℝ, C.tailMap i (γ t) = C.tailMap i p) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 ∈ C.verticalSubspace i (γ t)) := by
  let F : Set (C.manifold i) := C.tailMap i ⁻¹' {C.tailMap i p}
  let dF := C.dim i - C.dim (Fin.last n)
  have hemb : Manifold.IsEmbeddedSubmanifold (eucModel (C.dim i)) ∞ dF F :=
    C.isEmbeddedSubmanifold_fiber_of_isSubmersion i hsub (C.tailMap i p)
  obtain ⟨CS, hman, hval⟩ := hemb.exists_inducedManifold
  let _ : ChartedSpace (Fin dF → ℝ) F := CS
  have _ : IsManifold 𝓘(ℝ, Fin dF → ℝ) ∞ F := hman
  have _ : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (Fin dF → ℝ) F
  let K : TopologicalSpace.Opens F :=
    ⟨connectedComponent (⟨p, rfl⟩ : F), isOpen_connectedComponent⟩
  have _ : IsManifold 𝓘(ℝ, Fin dF → ℝ) (⊤ : ℕ∞) K :=
    (inferInstance : IsManifold 𝓘(ℝ, Fin dF → ℝ) ∞ K)
  have _ : ConnectedSpace K := Subtype.connectedSpace
    ⟨⟨⟨p, rfl⟩, mem_connectedComponent⟩, isConnected_connectedComponent.isPreconnected⟩
  have hyF : y ∈ F := connectedComponentIn_subset F p hy
  have hyK : (⟨y, hyF⟩ : F) ∈ K := by
    change (⟨y, hyF⟩ : F) ∈ connectedComponent (⟨p, rfl⟩ : F)
    have himg : y ∈ (Subtype.val : F → C.manifold i) '' connectedComponent (⟨p, rfl⟩ : F) := by
      rwa [← connectedComponentIn_eq_image (rfl : p ∈ F)]
    rcases himg with ⟨⟨y', hy'⟩, hy'K, rfl⟩
    exact hy'K
  obtain ⟨γK, hγK, h0K, h1K⟩ := TauCeti.exists_contMDiff_curve
    (I := 𝓘(ℝ, Fin dF → ℝ)) (n := (⊤ : ℕ∞))
    (⟨⟨p, rfl⟩, mem_connectedComponent⟩ : K) ⟨⟨y, hyF⟩, hyK⟩
  let γ : ℝ → C.manifold i := (Subtype.val : F → C.manifold i) ∘ (Subtype.val : K → F) ∘ γK
  have hγ : ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) ∞ γ :=
    hval.comp ((contMDiff_subtype_val (U := K)).comp hγK)
  have hconst : ∀ t : ℝ, C.tailMap i (γ t) = C.tailMap i p := fun t ↦ (γK t).1.2
  refine ⟨γ, hγ, congrArg (Subtype.val ∘ Subtype.val) (h0K 0 le_rfl),
    congrArg (Subtype.val ∘ Subtype.val) (h1K 1 le_rfl), hconst, fun t ↦ ?_⟩
  rw [C.verticalSubspace_eq_ker_mfderiv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← mfderiv_comp_apply t ((C.contMDiff_tailMap i (γ t)).mdifferentiableAt (by simp))
      (hγ.mdifferentiable (by simp) t)]
  have hev : C.tailMap i ∘ γ =ᶠ[𝓝 t] fun _ : ℝ ↦ C.tailMap i p :=
    Filter.Eventually.of_forall hconst
  simp [hev.mfderiv_eq, mfderiv_const]

/-- For any smooth submersion $\mathcal{N}_i$ (even with disconnected fibers), fiber-path
equivalence $\sim_{\mathcal{N}_i}$ coincides with belonging to the same connected component of the
fiber $\mathcal{N}_i^{-1}(\mathcal{N}_i(p))$. -/
theorem fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (p y : C.manifold i) :
    C.FiberPathEquiv i p y ↔
      y ∈ connectedComponentIn (C.tailMap i ⁻¹' {C.tailMap i p}) p := by
  rw [C.fiberPathEquiv_def]
  constructor
  · rintro ⟨γ, hγ, h0, h1, hconst⟩
    have himg : γ '' Icc 0 1 ⊆ connectedComponentIn (C.tailMap i ⁻¹' {C.tailMap i p}) p :=
      (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩ fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hconst s hs
    exact himg ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  · intro hy
    obtain ⟨γ, hγ, h0, h1, hconst, _⟩ :=
      C.exists_smoothCauchyNullCurve_of_mem_connectedComponentIn i hsub hy
    exact ⟨γ, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one
      (hγ.of_le (by simp)).contMDiffOn, h0, h1, fun s _ ↦ hconst s⟩

/-- Fact 2(b) of Section 5.1: unconditionally for any smooth submersion $\mathcal{N}_i$, the
connected component of $p$ in $\mathcal{N}_i^{-1}(\mathcal{N}_i(p))$ is contained in $[p]_i$. -/
theorem connectedComponentIn_fiber_subset_equivClass_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (p : C.manifold i) :
    connectedComponentIn (C.tailMap i ⁻¹' {C.tailMap i p}) p ⊆ C.equivClass i p := by
  intro y hy
  rw [C.mem_equivClass_iff]
  exact C.indistinguishable_of_fiberPathEquiv i
    ((C.fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion i hsub p y).mpr hy)

/-- Local smooth vertical frame around every $x \in M_i$: when $\mathcal{N}_i$ is a smooth
submersion, there exist an open neighborhood $U \ni x$ and $d_i - d_n$ smooth vector fields on
$M_i$ that form a basis of $\mathcal{V}_y M_i = \ker g^{(i)}_y$ at every $y \in U$ (Section 5.1
and Remark). -/
theorem exists_local_verticalFrame_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (x : C.manifold i) :
    ∃ U : Set (C.manifold i), IsOpen U ∧ x ∈ U ∧
      ∃ X : Fin (C.dim i - C.dim (Fin.last n)) →
          Π y : C.manifold i, TangentSpace (eucModel (C.dim i)) y,
        TauCeti.IsDistributionFrameOn (eucModel (C.dim i)) ∞ (C.verticalSubspace i) X U :=
  (TauCeti.isContMDiffDistribution_iff.mp
    (C.isContMDiffDistribution_verticalSubspace_of_isSubmersion i hsub)) x

/-- When $\mathcal{N}_i$ is a smooth submersion with preconnected fibers, the equivalence class
$[p]_i$ equals the fiber $\mathcal{N}_i^{-1}(\mathcal{N}_i(p))$, the union of all $C^\infty$
Cauchy null curves through $p$, and the union of all piecewise $C^1$ null curves through $p$. -/
theorem equivClass_eq_union_nullCurves_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    C.equivClass i p =
        {y | ∃ γ : ℝ → C.manifold i, ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) ∞ γ ∧
          γ 0 = p ∧ γ 1 = y ∧
          ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 ∈ C.verticalSubspace i (γ t)} ∧
      C.equivClass i p = {y | C.NullCurveEquiv i p y} := by
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · constructor
    · intro hy
      have hfp : C.FiberPathEquiv i p y :=
        (C.indistinguishable_iff_fiberPathEquiv_of_isSubmersion i hsub hconn p y).mp
          ((C.mem_equivClass_iff i p y).mp hy)
      have hcc := (C.fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion i hsub p y).mp hfp
      obtain ⟨γ, hγ, h0, h1, _, hnull⟩ :=
        C.exists_smoothCauchyNullCurve_of_mem_connectedComponentIn i hsub hcc
      exact ⟨γ, hγ, h0, h1, hnull⟩
    · rintro ⟨γ, hγ, h0, rfl, hnull⟩
      exact (C.cauchyNullCurve_tailMap_eq i (hγ.of_le (by simp)) h0 hnull).2.2 1
  · simp only [mem_equivClass_iff, Set.mem_ofPred_eq,
      C.indistinguishable_iff_fiberPathEquiv_of_isSubmersion i hsub hconn,
      C.nullCurveEquiv_iff_fiberPathEquiv]

/-- Summary of Section 5.1 (Facts 1–3, Remark, and Cauchy null-curve construction) at any
manifold $M_i$: equivalence-class invariance of $\mathcal{N}_i$, smooth submanifold fibers and
connected-component equality/containment, maximal integral submanifold property for
$\mathcal{V}M_i$, local smooth vertical frames, and null-curve characterization. -/
theorem equivalenceClass_summary_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    (∀ y ∈ C.equivClass i p, C.tailMap i p = C.tailMap i y) ∧
      (∀ a : C.manifold (Fin.last n),
        Manifold.IsEmbeddedSubmanifold (eucModel (C.dim i)) ∞ (C.dim i - C.dim (Fin.last n))
          (C.tailMap i ⁻¹' {a})) ∧
      C.equivClass i p = connectedComponentIn (C.tailMap i ⁻¹' {C.tailMap i p}) p ∧
      (∃ CS : ChartedSpace (Fin (C.dim i - C.dim (Fin.last n)) → ℝ) (C.equivClass i p),
        let _ := CS
        IsManifold 𝓘(ℝ, Fin (C.dim i - C.dim (Fin.last n)) → ℝ) ∞ (C.equivClass i p) ∧
        TauCeti.IsIntegralManifold 𝓘(ℝ, Fin (C.dim i - C.dim (Fin.last n)) → ℝ) ∞
          (C.verticalSubspace i) (Subtype.val : C.equivClass i p → C.manifold i)) ∧
      (∀ x : C.manifold i, ∃ U : Set (C.manifold i), IsOpen U ∧ x ∈ U ∧
        ∃ X : Fin (C.dim i - C.dim (Fin.last n)) →
            Π y : C.manifold i, TangentSpace (eucModel (C.dim i)) y,
          TauCeti.IsDistributionFrameOn (eucModel (C.dim i)) ∞ (C.verticalSubspace i) X U) ∧
      C.equivClass i p =
        {y | ∃ γ : ℝ → C.manifold i, ContMDiff 𝓘(ℝ) (eucModel (C.dim i)) ∞ γ ∧
          γ 0 = p ∧ γ 1 = y ∧
          ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim i)) γ t 1 ∈ C.verticalSubspace i (γ t)} := by
  refine ⟨fun y hy ↦ C.tailMap_eq_of_indistinguishable i ((C.mem_equivClass_iff i p y).mp hy),
    fun a ↦ C.isEmbeddedSubmanifold_fiber_of_isSubmersion i hsub a, ?_, ?_,
    fun x ↦ C.exists_local_verticalFrame_of_isSubmersion i hsub x,
    (C.equivClass_eq_union_nullCurves_of_isSubmersion i hsub hconn p).1⟩
  · ext y
    rw [C.mem_equivClass_iff, C.indistinguishable_iff_fiberPathEquiv_of_isSubmersion i hsub hconn,
      C.fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion i hsub]
  · obtain ⟨CS, hman, _, hint⟩ := C.isIntegralManifold_equivClass_of_isSubmersion i hsub hconn p
    exact ⟨CS, hman, hint⟩

/-- Input-space specialization ($i = 0$) of `equivalenceClass_summary_of_isSubmersion` matching
`\label{subsec:equivalence}` (`Manuscript.tex` lines 781–794). -/
theorem inputEquivalenceClass_summary_of_isSubmersion
    (hsub : Manifold.IsSubmersion (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last n))) ∞
      C.networkMap)
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.networkMap ⁻¹' {a}))
    (p : C.manifold 0) :
    (∀ y ∈ C.equivClass 0 p, C.networkMap p = C.networkMap y) ∧
      (∀ a : C.manifold (Fin.last n),
        Manifold.IsEmbeddedSubmanifold (eucModel (C.dim 0)) ∞ (C.dim 0 - C.dim (Fin.last n))
          (C.networkMap ⁻¹' {a})) ∧
      C.equivClass 0 p = connectedComponentIn (C.networkMap ⁻¹' {C.networkMap p}) p ∧
      (∃ CS : ChartedSpace (Fin (C.dim 0 - C.dim (Fin.last n)) → ℝ) (C.equivClass 0 p),
        let _ := CS
        IsManifold 𝓘(ℝ, Fin (C.dim 0 - C.dim (Fin.last n)) → ℝ) ∞ (C.equivClass 0 p) ∧
        TauCeti.IsIntegralManifold 𝓘(ℝ, Fin (C.dim 0 - C.dim (Fin.last n)) → ℝ) ∞
          (C.verticalSubspace 0) (Subtype.val : C.equivClass 0 p → C.manifold 0)) ∧
      C.equivClass 0 p =
        {y | ∃ γ : ℝ → C.manifold 0, ContMDiff 𝓘(ℝ) (eucModel (C.dim 0)) ∞ γ ∧
          γ 0 = p ∧ γ 1 = y ∧
          ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) γ t 1 ∈ C.verticalSubspace 0 (γ t)} := by
  have hsub' : Manifold.IsSubmersion (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap 0) := by
    simpa only [C.tailMap_zero] using hsub
  have hconn' : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap 0 ⁻¹' {a}) := by
    simpa only [C.tailMap_zero] using hconn
  obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
    C.equivalenceClass_summary_of_isSubmersion 0 hsub' hconn' p
  rw [C.tailMap_zero] at h1 h2 h3
  exact ⟨h1, h2, h3, h4, h6⟩

end ManifoldChain

/-! ### Ackley Function and Disconnected Level Set (Section 5.2) -/

/-- The two-dimensional Ackley function
$a(x, y) = -20 \exp(-0.2 \sqrt{0.5(x^2 + y^2)}) - \exp(0.5(\cos(2\pi x) + \cos(2\pi y))) + e + 20$.
-/
def ackleyFunction (x y : ℝ) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) -
    Real.exp (0.5 * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
    Real.exp 1 + 20

/-- Unfolding formula for `ackleyFunction`. -/
theorem ackleyFunction_def (x y : ℝ) :
    ackleyFunction x y =
      -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) -
        Real.exp (0.5 * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
        Real.exp 1 + 20 := by
  rfl

/-- Symmetry of the Ackley function under sign flips $x \mapsto -x$, $y \mapsto -y$, and
coordinate swap $(x, y) \mapsto (y, x)$. -/
theorem ackleyFunction_symm (x y : ℝ) :
    ackleyFunction (-x) y = ackleyFunction x y ∧
      ackleyFunction x (-y) = ackleyFunction x y ∧
      ackleyFunction y x = ackleyFunction x y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ackleyFunction_def, neg_sq, mul_neg, Real.cos_neg]
  · simp only [ackleyFunction_def, neg_sq, mul_neg, Real.cos_neg]
  · simp only [ackleyFunction_def, add_comm (x ^ 2), add_comm (Real.cos (2 * Real.pi * x))]

/-- Equality of `ackleyFunction` at `(1, 0)`, `(-1, 0)`, `(0, 1)`, and `(0, -1)`. -/
theorem ackleyFunction_pts_eq :
    ackleyFunction 1 0 = ackleyFunction (-1) 0 ∧
      ackleyFunction 1 0 = ackleyFunction 0 1 ∧
      ackleyFunction 1 0 = ackleyFunction 0 (-1) :=
  ⟨(ackleyFunction_symm 1 0).1.symm, (ackleyFunction_symm 1 0).2.2.symm,
    (ackleyFunction_symm 1 0).2.2.symm.trans (ackleyFunction_symm 0 1).2.1.symm⟩

/-- Continuity of the Ackley function on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_ackleyFunction : Continuous (fun p : ℝ × ℝ ↦ ackleyFunction p.1 p.2) := by
  unfold ackleyFunction
  refine ((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))))))).sub
    (Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).add
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))))).add
    continuous_const).add continuous_const)

/-- Level set $\{p \in \mathbb{R}^2 \mid a(p_1, p_2) = k\}$ of the Ackley function. -/
def ackleyLevelSet (k : ℝ) : Set (ℝ × ℝ) :=
  {p | ackleyFunction p.1 p.2 = k}

/-- Unfolding formula for `ackleyLevelSet`. -/
theorem ackleyLevelSet_def (k : ℝ) :
    ackleyLevelSet k = {p | ackleyFunction p.1 p.2 = k} := by
  rfl

@[simp]
theorem mem_ackleyLevelSet_iff (k : ℝ) (p : ℝ × ℝ) :
    p ∈ ackleyLevelSet k ↔ ackleyFunction p.1 p.2 = k := by
  rfl

private theorem ackleyFunction_one_zero_lt_half (y : ℝ) :
    ackleyFunction 1 0 < ackleyFunction (1 / 2) y := by
  have h01 : ackleyFunction 1 0 = 20 - 20 * Real.exp (-0.2 * Real.sqrt 0.5) := by
    rw [ackleyFunction_def]
    have hsq : (0.5 : ℝ) * (1 ^ 2 + 0 ^ 2) = 0.5 := by norm_num
    have hc : Real.cos (2 * Real.pi * 1) + Real.cos (2 * Real.pi * 0) = 2 := by
      rw [mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero]
      norm_num
    have hm : (0.5 : ℝ) * 2 = 1 := by norm_num
    rw [hsq, hc, hm]
    ring
  have hsqrt_lt : Real.sqrt 0.5 < 0.72 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hexp_lb : 0.856 < Real.exp (-0.2 * Real.sqrt 0.5) := by
    have h1 : (-0.144 : ℝ) < -0.2 * Real.sqrt 0.5 := by linarith
    have h2 : (0.856 : ℝ) ≤ Real.exp (-0.144) := by linarith [Real.add_one_le_exp (-0.144 : ℝ)]
    exact lt_of_le_of_lt h2 (Real.exp_lt_exp.mpr h1)
  have h_upper : ackleyFunction 1 0 < 2.88 := by rw [h01]; linarith
  have hsqrt_lb : 0.35 < Real.sqrt 0.125 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_mono : Real.sqrt 0.125 ≤ Real.sqrt (0.5 * ((1 / 2 : ℝ) ^ 2 + y ^ 2)) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hexp_ub1 : Real.exp (-0.2 * Real.sqrt (0.5 * ((1 / 2 : ℝ) ^ 2 + y ^ 2))) < 0.935 := by
    have h1 : -0.2 * Real.sqrt (0.5 * ((1 / 2 : ℝ) ^ 2 + y ^ 2)) < -0.07 := by linarith
    have h2 : Real.exp (-0.07 : ℝ) = (Real.exp (0.07 : ℝ))⁻¹ := by rw [← Real.exp_neg]
    have h3 : (1.07 : ℝ) ≤ Real.exp 0.07 := by linarith [Real.add_one_le_exp (0.07 : ℝ)]
    have h4 : (Real.exp (0.07 : ℝ))⁻¹ ≤ (1.07 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    have h5 : (1.07 : ℝ)⁻¹ < 0.935 := by norm_num
    exact lt_trans (Real.exp_lt_exp.mpr h1) (by linarith)
  have hcos_le : Real.cos (2 * Real.pi * (1 / 2)) + Real.cos (2 * Real.pi * y) ≤ 0 := by
    have hpi : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by ring_nf; exact Real.cos_pi
    linarith [Real.cos_le_one (2 * Real.pi * y)]
  have hexp_ub2 :
      Real.exp (0.5 * (Real.cos (2 * Real.pi * (1 / 2)) + Real.cos (2 * Real.pi * y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h_lower : (3.018 : ℝ) < ackleyFunction (1 / 2) y := by rw [ackleyFunction_def]; linarith
  linarith

/-- On all four lines $x = \pm 1/2$ and $y = \pm 1/2$, the Ackley function strictly exceeds its
value at $(1, 0)$. -/
theorem ackleyFunction_one_zero_lt_barrier (p : ℝ × ℝ)
    (hp : p.1 = 1 / 2 ∨ p.1 = -1 / 2 ∨ p.2 = 1 / 2 ∨ p.2 = -1 / 2) :
    ackleyFunction 1 0 < ackleyFunction p.1 p.2 := by
  rcases hp with h | h | h | h
  · rw [h]; exact ackleyFunction_one_zero_lt_half p.2
  · have h' : p.1 = -(1 / 2 : ℝ) := by linarith
    rw [h', (ackleyFunction_symm (1 / 2) p.2).1]
    exact ackleyFunction_one_zero_lt_half p.2
  · rw [h, ← (ackleyFunction_symm p.1 (1 / 2)).2.2]
    exact ackleyFunction_one_zero_lt_half p.1
  · have h' : p.2 = -(1 / 2 : ℝ) := by linarith
    rw [h', (ackleyFunction_symm p.1 (1 / 2)).2.1, ← (ackleyFunction_symm p.1 (1 / 2)).2.2]
    exact ackleyFunction_one_zero_lt_half p.1

private theorem not_isPreconnected_of_sep_fst {S U : Set (ℝ × ℝ)} {c : ℝ} {p q : ℝ × ℝ}
    (hU : IsPreconnected U) (hUS : U ⊆ S) (hpU : p ∈ U) (hqU : q ∈ U)
    (hne : ∀ r ∈ S, r.1 ≠ c) (hpc : p.1 < c) (hqc : c < q.1) : False := by
  have hsub : U ⊆ {r : ℝ × ℝ | r.1 < c} ∪ {r : ℝ × ℝ | c < r.1} :=
    fun r hr ↦ lt_or_gt_of_ne (hne r (hUS hr))
  have hdisj : Disjoint {r : ℝ × ℝ | r.1 < c} {r : ℝ × ℝ | c < r.1} :=
    Set.disjoint_iff.mpr fun r ⟨h1, h2⟩ ↦ by
      change r.1 < c at h1; change c < r.1 at h2; exact lt_asymm h1 h2
  rcases hU.subset_or_subset (isOpen_lt continuous_fst continuous_const)
      (isOpen_lt continuous_const continuous_fst) hdisj hsub with hL | hR
  · exact absurd (hL hqU) (not_lt_of_gt hqc)
  · exact absurd (hR hpU) (not_lt_of_gt hpc)

private theorem not_isPreconnected_of_sep_snd {S U : Set (ℝ × ℝ)} {c : ℝ} {p q : ℝ × ℝ}
    (hU : IsPreconnected U) (hUS : U ⊆ S) (hpU : p ∈ U) (hqU : q ∈ U)
    (hne : ∀ r ∈ S, r.2 ≠ c) (hpc : p.2 < c) (hqc : c < q.2) : False := by
  have hsub : U ⊆ {r : ℝ × ℝ | r.2 < c} ∪ {r : ℝ × ℝ | c < r.2} :=
    fun r hr ↦ lt_or_gt_of_ne (hne r (hUS hr))
  have hdisj : Disjoint {r : ℝ × ℝ | r.2 < c} {r : ℝ × ℝ | c < r.2} :=
    Set.disjoint_iff.mpr fun r ⟨h1, h2⟩ ↦ by
      change r.2 < c at h1; change c < r.2 at h2; exact lt_asymm h1 h2
  rcases hU.subset_or_subset (isOpen_lt continuous_snd continuous_const)
      (isOpen_lt continuous_const continuous_snd) hdisj hsub with hL | hR
  · exact absurd (hL hqU) (not_lt_of_gt hqc)
  · exact absurd (hR hpU) (not_lt_of_gt hpc)

private theorem ackley_sep_fst {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {c : ℝ}
    (hc : c = 1 / 2 ∨ c = -1 / 2)
    (hU : IsPreconnected U) (hUS : U ⊆ ackleyLevelSet (ackleyFunction 1 0))
    (hpU : p ∈ U) (hqU : q ∈ U) (hpc : p.1 < c) (hqc : c < q.1) : False := by
  refine not_isPreconnected_of_sep_fst hU hUS hpU hqU (fun r hr hrc ↦ ?_) hpc hqc
  have hlt := ackleyFunction_one_zero_lt_barrier r (by
    rcases hc with rfl | rfl
    · exact Or.inl hrc
    · exact Or.inr (Or.inl hrc))
  rw [mem_ackleyLevelSet_iff] at hr
  linarith

private theorem ackley_sep_snd {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {c : ℝ}
    (hc : c = 1 / 2 ∨ c = -1 / 2)
    (hU : IsPreconnected U) (hUS : U ⊆ ackleyLevelSet (ackleyFunction 1 0))
    (hpU : p ∈ U) (hqU : q ∈ U) (hpc : p.2 < c) (hqc : c < q.2) : False := by
  refine not_isPreconnected_of_sep_snd hU hUS hpU hqU (fun r hr hrc ↦ ?_) hpc hqc
  have hlt := ackleyFunction_one_zero_lt_barrier r (by
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl hrc))
    · exact Or.inr (Or.inr (Or.inr hrc)))
  rw [mem_ackleyLevelSet_iff] at hr
  linarith

/-- The Ackley level set at `ackleyFunction 1 0` is disconnected and not path-connected: the four
axial points `(1, 0)`, `(-1, 0)`, `(0, 1)`, and `(0, -1)` all belong to the level set yet lie in
four pairwise distinct connected components and cannot be joined by paths inside the level set. -/
theorem ackleyFunction_disconnected_levelSet :
    let S := ackleyLevelSet (ackleyFunction 1 0)
    let pts : Fin 4 → ℝ × ℝ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]
    ¬ IsPreconnected S ∧ ¬ IsPathConnected S ∧ (∀ i : Fin 4, pts i ∈ S) ∧
      ∀ i j : Fin 4, i ≠ j →
        connectedComponentIn S (pts i) ≠ connectedComponentIn S (pts j) ∧
          ¬ JoinedIn S (pts i) (pts j) := by
  intro S pts
  have hmem : ∀ i : Fin 4, pts i ∈ S := fun i ↦ by
    obtain ⟨h1, h2, h3⟩ := ackleyFunction_pts_eq
    fin_cases i
    · rfl
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  have hsep : ∀ i j : Fin 4, i ≠ j →
      ¬ ∃ U : Set (ℝ × ℝ), IsPreconnected U ∧ U ⊆ S ∧ pts i ∈ U ∧ pts j ∈ U := by
    intro i j hij ⟨U, hU, hUS, hiU, hjU⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inr rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inr rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inr rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_snd (Or.inl rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inl rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_fst (Or.inr rfl) hU hUS hjU hiU (by norm_num [pts]) (by norm_num [pts])
    · exact ackley_sep_snd (Or.inl rfl) hU hUS hiU hjU (by norm_num [pts]) (by norm_num [pts])
  have hnot_pre : ¬ IsPreconnected S := fun hS ↦
    hsep 0 1 (by decide) ⟨S, hS, Subset.rfl, hmem 0, hmem 1⟩
  have hnot_path : ¬ IsPathConnected S := fun hp ↦ hnot_pre hp.isConnected.isPreconnected
  refine ⟨hnot_pre, hnot_path, hmem, fun i j hij ↦ ⟨fun hcomp ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩⟩
  · refine hsep i j hij ⟨connectedComponentIn S (pts i), isPreconnected_connectedComponentIn,
      connectedComponentIn_subset S (pts i), mem_connectedComponentIn (hmem i), ?_⟩
    rw [hcomp]
    exact mem_connectedComponentIn (hmem j)
  · refine hsep i j hij ⟨Set.range γ, ?_, fun _ ⟨t, ht⟩ ↦ ht ▸ hγ t, ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
    rw [← Set.image_univ]
    exact isPreconnected_univ.image γ γ.continuous.continuousOn

/-! ### Worked Softplus Network and Eq. (19)–(20) Discrepancy (Section 5.2) -/

/-- The canonical $C^\infty$ diffeomorphism $\mathbb{R}^d \simeq \mathrm{univOpen}\ d$. -/
def univOpenDiffeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮eucModel d, eucModel d⟯ univOpen d where
  toFun x := ⟨x, trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (univOpen d)]
    exact contMDiff_id
  contMDiff_invFun := contMDiff_subtype_val

@[simp]
theorem univOpenDiffeomorph_coe_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (univOpenDiffeomorph d x : EuclideanSpace ℝ (Fin d)) = x := by
  rfl

@[simp]
theorem univOpenDiffeomorph_symm_apply (d : ℕ) (x : univOpen d) :
    (univOpenDiffeomorph d).symm x = x.1 := by
  rfl

/-- Target scalar regression function $f(x_0, x_1) = \ln(1 + (1 + e^{2x_0 + x_1})^4)$ of
Section 5.2. -/
def levelCurveTargetFn (x₀ x₁ : ℝ) : ℝ :=
  Real.log (1 + (1 + Real.exp (2 * x₀ + x₁)) ^ 4)

/-- Unfolding formula for `levelCurveTargetFn`. -/
theorem levelCurveTargetFn_def (x₀ x₁ : ℝ) :
    levelCurveTargetFn x₀ x₁ = Real.log (1 + (1 + Real.exp (2 * x₀ + x₁)) ^ 4) := by
  rfl

/-- Two points $(x_0, x_1)$ and $(p, q)$ share the same value of `levelCurveTargetFn` if and
only if $2 x_0 + x_1 = 2 p + q$. -/
theorem levelCurveTargetFn_eq_iff (x₀ x₁ p q : ℝ) :
    levelCurveTargetFn x₀ x₁ = levelCurveTargetFn p q ↔ 2 * x₀ + x₁ = 2 * p + q := by
  rw [levelCurveTargetFn_def, levelCurveTargetFn_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hlog : 1 + (1 + Real.exp (2 * x₀ + x₁)) ^ 4 = 1 + (1 + Real.exp (2 * p + q)) ^ 4 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h
  have hadd : 1 + Real.exp (2 * x₀ + x₁) = 1 + Real.exp (2 * p + q) :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp (add_left_cancel hlog)
  exact Real.exp_injective (add_left_cancel hadd)

/-- Coordinatewise Fréchet derivative of `feedforwardSoftplusLayer A`. -/
theorem fderiv_feedforwardSoftplusLayer {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (x v : EuclideanSpace ℝ (Fin d_in)) (i : Fin d_out) :
    fderiv ℝ (fun z ↦ ((feedforwardSoftplusLayer A).eval z).1) x v i =
      Real.sigmoid (∑ j : Fin d_in, A i j * x j) * (∑ j : Fin d_in, A i j * v j) := by
  let proj : Fin d_in → EuclideanSpace ℝ (Fin d_in) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have hcomp : (fun z ↦ ((feedforwardSoftplusLayer A).eval z).1) =
      (EuclideanSpace.equiv (Fin d_out) ℝ).symm ∘
        (fun z : EuclideanSpace ℝ (Fin d_in) ↦ fun r : Fin d_out ↦
          softplus (∑ j : Fin d_in, A r j * z j)) := by
    funext z
    ext r
    exact feedforwardSoftplusLayer_eval_coord A z r
  have hlin : ∀ r : Fin d_out,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d_in) ↦ ∑ j : Fin d_in, A r j * z j)
        (∑ j : Fin d_in, A r j • proj j) x := fun r ↦ by
    have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d_in) ↦
        ∑ j : Fin d_in, (A r j • proj j) z) (∑ j : Fin d_in, A r j • proj j) x :=
      HasFDerivAt.fun_sum fun j _ ↦ ((proj j).hasFDerivAt.const_smul (A r j))
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [proj])
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d_in) ↦ fun r : Fin d_out ↦
        softplus (∑ j : Fin d_in, A r j * z j))
      (ContinuousLinearMap.pi fun r : Fin d_out ↦
        Real.sigmoid (∑ j : Fin d_in, A r j * x j) • (∑ j : Fin d_in, A r j • proj j)) x :=
    hasFDerivAt_pi.mpr fun r ↦
      (hasDerivAt_softplus (∑ j : Fin d_in, A r j * x j)).comp_hasFDerivAt x (hlin r)
  have hf := ((EuclideanSpace.equiv (Fin d_out) ℝ).symm.hasFDerivAt.comp x hpi)
  rw [hcomp, hf.fderiv]
  simp [proj]

private theorem sigmoid_eq_exp_div' (t : ℝ) : Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- The worked two-layer softplus network of Section 5.2 (`\label{eq:example}`,
`\label{eq:Exweigths}`) with $A^{(1)} = \begin{pmatrix} 2 & 1 \\ 1 & 0 \end{pmatrix}$,
$A^{(2)} = \begin{pmatrix} 4 & 0 \end{pmatrix}$, zero biases, $M_0 = \mathbb{R}^2$,
$M_1 = (0, \infty)^2$, and $M_2 = (0, \infty)$. -/
@[expose] def levelCurveSoftplusNet : SmoothNeuralNetwork 2 where
  two_le := le_rfl
  dim i := match i.1 with | 0 => 2 | 1 => 2 | _ => 1
  inputOpen := univOpen 2
  inputNonempty := instNonemptyUnivOpen 2
  inputConnected := instConnectedUnivOpen 2
  layer
    | ⟨0, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])
    | ⟨1, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])

/-- `levelCurveSoftplusNet` has full-rank weight matrices at every layer. -/
theorem levelCurveSoftplusNet_hasFullRank : levelCurveSoftplusNet.HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]
  intro i
  fin_cases i
  · change (feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_injective _ (by decide)]
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [feedforwardSoftplusLayer_weights, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero] at h0 h1
    ext k
    fin_cases k
    · exact h1
    · dsimp; linarith
  · change (feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide)]
    refine fun y ↦ ⟨![y 0 / 4, 0], ?_⟩
    ext k; fin_cases k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- `levelCurveSoftplusNet` satisfies Assumption 2 (`SatisfiesAssumption2`). -/
theorem levelCurveSoftplusNet_satisfiesAssumption2 :
    levelCurveSoftplusNet.toManifoldChain.SatisfiesAssumption2 :=
  levelCurveSoftplusNet.satisfiesAssumption2_of_hasFullRank levelCurveSoftplusNet_hasFullRank

/-- The composite network map $\mathcal{N} = \Lambda_2 \circ \Lambda_1$ of
`levelCurveSoftplusNet` is a smooth submersion $M_0 \to M_2$. -/
theorem levelCurveSoftplusNet_isSubmersion_networkMap :
    Manifold.IsSubmersion
      (eucModel (levelCurveSoftplusNet.toManifoldChain.dim 0))
      (eucModel (levelCurveSoftplusNet.toManifoldChain.dim (Fin.last 2))) ∞
      levelCurveSoftplusNet.toManifoldChain.networkMap := by
  let C := levelCurveSoftplusNet.toManifoldChain
  have hnet : C.networkMap = C.layer 1 ∘ C.layer 0 := by
    rw [ManifoldChain.networkMap_def]
    change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) = _
    rw [← C.transitionMap_comp (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide)]
    exact congrArg₂ (· ∘ ·) (C.transitionMap_succ 1) (C.transitionMap_succ 0)
  have hrk := (SmoothNeuralNetwork.hasFullRank_iff _).mp levelCurveSoftplusNet_hasFullRank
  have hsub0 : Manifold.IsSubmersion (eucModel (C.dim (0 : Fin 2).castSucc))
      (eucModel (C.dim (0 : Fin 2).succ)) ∞ (C.layer 0) := by
    change Manifold.IsSubmersion (eucModel (levelCurveSoftplusNet.dim (0 : Fin 2).castSucc))
      (eucModel (levelCurveSoftplusNet.dim (0 : Fin 2).succ)) ∞
      (levelCurveSoftplusNet.layerMap 0)
    rw [show levelCurveSoftplusNet.layerMap 0 =
        (levelCurveSoftplusNet.layer 0).evalOn (levelCurveSoftplusNet.openSet 0) from
      funext (levelCurveSoftplusNet.layerMap_apply 0)]
    exact (levelCurveSoftplusNet.layer 0).isSubmersion_evalOn_of_hasFullRank _ le_rfl (hrk 0)
  have hsub1 : Manifold.IsSubmersion (eucModel (C.dim (1 : Fin 2).castSucc))
      (eucModel (C.dim (1 : Fin 2).succ)) ∞ (C.layer 1) := by
    change Manifold.IsSubmersion (eucModel (levelCurveSoftplusNet.dim (1 : Fin 2).castSucc))
      (eucModel (levelCurveSoftplusNet.dim (1 : Fin 2).succ)) ∞
      (levelCurveSoftplusNet.layerMap 1)
    rw [show levelCurveSoftplusNet.layerMap 1 =
        (levelCurveSoftplusNet.layer 1).evalOn (levelCurveSoftplusNet.openSet 1) from
      funext (levelCurveSoftplusNet.layerMap_apply 1)]
    exact (levelCurveSoftplusNet.layer 1).isSubmersion_evalOn_of_hasFullRank _ (by decide) (hrk 1)
  rw [hnet]
  exact isSubmersion_eucModel_comp hsub1 hsub0

private theorem levelCurveSoftplusNet_networkMap_factor
    (x : levelCurveSoftplusNet.toManifoldChain.manifold 0) :
    levelCurveSoftplusNet.toManifoldChain.networkMap x =
      levelCurveSoftplusNet.toManifoldChain.layer 1
        (levelCurveSoftplusNet.toManifoldChain.layer 0 x) := by
  let C := levelCurveSoftplusNet.toManifoldChain
  rw [ManifoldChain.networkMap_def]
  change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) x = _
  rw [← C.transitionMap_comp_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
    (by decide) (by decide)]
  exact (congrArg _ (congrFun (C.transitionMap_succ 0) x)).trans
    (congrFun (C.transitionMap_succ 1) (C.layer 0 x))

/-- Exact coordinate formula for the network map of `levelCurveSoftplusNet`:
$\mathcal{N}(x_0, x_1) = \ln(1 + (1 + e^{2 x_0 + x_1})^4)$. -/
theorem levelCurveSoftplusNet_networkMap_apply
    (x : levelCurveSoftplusNet.toManifoldChain.manifold 0) :
    (levelCurveSoftplusNet.toManifoldChain.networkMap x).1 (0 : Fin 1) =
      levelCurveTargetFn (x.1 (0 : Fin 2)) (x.1 (1 : Fin 2)) := by
  let C := levelCurveSoftplusNet.toManifoldChain
  let x₀ : univOpen 2 := x
  let hid : openPositiveOrthant 2 := C.layer 0 x
  let out : openPositiveOrthant 1 := C.layer 1 (C.layer 0 x)
  have hnet := levelCurveSoftplusNet_networkMap_factor x
  have hl0 : hid.1 0 = softplus (2 * x₀.1 0 + x₀.1 1) := by
    have hev : hid = (feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).eval x₀.1 :=
      (levelCurveSoftplusNet.layerMap_apply 0 x).trans
        ((levelCurveSoftplusNet.layer 0).evalOn_apply _ x)
    rw [hev, feedforwardSoftplusLayer_eval_coord]
    simp [Fin.sum_univ_two]
  have hl1 : out.1 0 = softplus (4 * hid.1 0) := by
    have hev : out = (feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])).eval hid.1 :=
      (levelCurveSoftplusNet.layerMap_apply 1 (C.layer 0 x)).trans
        ((levelCurveSoftplusNet.layer 1).evalOn_apply _ (C.layer 0 x))
    rw [hev, feedforwardSoftplusLayer_eval_coord]
    simp [Fin.sum_univ_two]
  change (C.networkMap x).1 (0 : Fin 1) = _
  rw [hnet]
  change out.1 0 = _
  rw [hl1, hl0, softplus_def, softplus_def, levelCurveTargetFn_def]
  have hpow : (4 : ℝ) * Real.log (1 + Real.exp (2 * x₀.1 0 + x₀.1 1)) =
      Real.log ((1 + Real.exp (2 * x₀.1 0 + x₀.1 1)) ^ 4) := by
    rw [Real.log_pow]; norm_num
  rw [hpow, Real.exp_log (by positivity)]

private def levelCurveLayer1Euc (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).eval x).1

private def levelCurveLayer2Euc (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  ((feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])).eval y).1

private theorem contMDiff_levelCurveLayer1Euc :
    ContMDiff (eucModel 2) (eucModel 2) ((∞ : ℕ∞ω) + 1) levelCurveLayer1Euc :=
  contMDiff_subtype_val.comp
    (feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).contMDiff_eval

private theorem contMDiff_levelCurveLayer2Euc :
    ContMDiff (eucModel 2) (eucModel 1) ((∞ : ℕ∞ω) + 1) levelCurveLayer2Euc :=
  contMDiff_subtype_val.comp
    (feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])).contMDiff_eval

private theorem levelCurve_pullback_eq_twoStep :
    (levelCurveSoftplusNet.toManifoldChain.pullbackMetric 0).pullback
        (univOpenDiffeomorph 2) ((univOpenDiffeomorph 2).contMDiff.of_le (by simp)) =
      (canonicalEuclideanSingularMetric 1).pullback
        (levelCurveLayer2Euc ∘ levelCurveLayer1Euc)
        (contMDiff_levelCurveLayer2Euc.comp contMDiff_levelCurveLayer1Euc) := by
  let C := levelCurveSoftplusNet.toManifoldChain
  let f₀ : EuclideanSpace ℝ (Fin 2) → C.manifold 0 := univOpenDiffeomorph 2
  let f₁ : C.manifold (Fin.last 2) → EuclideanSpace ℝ (Fin 1) := Subtype.val
  have hf₀ : ContMDiff (eucModel 2) (eucModel (C.dim 0)) ((∞ : ℕ∞ω) + 1) f₀ :=
    (univOpenDiffeomorph 2).contMDiff.of_le (by simp)
  have hcomp : f₁ ∘ C.networkMap ∘ f₀ = levelCurveLayer2Euc ∘ levelCurveLayer1Euc := by
    funext x
    have hnet := levelCurveSoftplusNet_networkMap_factor (f₀ x)
    have hev0 : (C.layer 0 (f₀ x) : openPositiveOrthant 2) =
        (feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).eval x :=
      (levelCurveSoftplusNet.layerMap_apply 0 (f₀ x)).trans
        ((levelCurveSoftplusNet.layer 0).evalOn_apply _ (f₀ x))
    have hev1 : (C.layer 1 (C.layer 0 (f₀ x)) : openPositiveOrthant 1) =
        (feedforwardSoftplusLayer (Matrix.of ![![(4 : ℝ), 0]])).eval
          (C.layer 0 (f₀ x) : openPositiveOrthant 2).1 :=
      (levelCurveSoftplusNet.layerMap_apply 1 _).trans
        ((levelCurveSoftplusNet.layer 1).evalOn_apply _ _)
    change (C.networkMap (f₀ x)).1 = levelCurveLayer2Euc (levelCurveLayer1Euc x)
    rw [hnet]
    change (C.layer 1 (C.layer 0 (f₀ x)) : openPositiveOrthant 1).1 = _
    rw [hev1, hev0]
    rfl
  ext x v w
  have hlhs : (((C.pullbackMetric 0).pullback (univOpenDiffeomorph 2)
      ((univOpenDiffeomorph 2).contMDiff.of_le (by simp))).form x) v w =
      (C.pullbackMetric 0).form (f₀ x)
        (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x v)
        (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x w) := by
    change (((C.pullbackMetric 0).pullback f₀ hf₀).form x) v w = _
    exact Manifold.SingularRiemannianMetric.pullback_form (C.pullbackMetric 0) f₀ hf₀ x v w
  rw [hlhs, Manifold.SingularRiemannianMetric.pullback_form, C.pullbackMetric_form, C.tailMap_zero]
  have hinner : (opensEuclideanMetric (openPositiveOrthant 1)).inner (C.networkMap (f₀ x))
      (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ x)
        (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x v))
      (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ x)
        (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x w)) =
      (euclideanRiemannianMetric 1).inner (f₁ (C.networkMap (f₀ x)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ x))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ x)
            (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x v)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ x))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ x)
            (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x w))) :=
    opensEuclideanMetric_inner (openPositiveOrthant 1) (C.networkMap (f₀ x)) _ _
  change (opensEuclideanMetric (openPositiveOrthant 1)).inner (C.networkMap (f₀ x)) _ _ =
    (canonicalEuclideanSingularMetric 1).form _ _ _
  rw [hinner, canonicalEuclideanSingularMetric_form, euclideanRiemannianMetric_inner]
  have hmd1' : MDifferentiableAt (eucModel 1) (eucModel 1)
      (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1))
      (C.networkMap (f₀ x)) :=
    (contMDiff_subtype_val (U := openPositiveOrthant 1) (n := ∞)).mdifferentiableAt (by simp)
  have hmd1 : MDifferentiableAt (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁
      (C.networkMap (f₀ x)) := hmd1'
  have hmd2 : MDifferentiableAt (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2)))
      C.networkMap (f₀ x) :=
    C.contMDiff_networkMap.mdifferentiableAt (by simp)
  have hmd3 : MDifferentiableAt (eucModel 2) (eucModel (C.dim 0)) f₀ x :=
    hf₀.mdifferentiableAt (by simp)
  have hdiff : ∀ u : TangentSpace (eucModel 2) x,
      NormedSpace.fromTangentSpace (f₁ (C.networkMap (f₀ x)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ x))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ x)
            (mfderiv (eucModel 2) (eucModel (C.dim 0)) f₀ x u))) =
        NormedSpace.fromTangentSpace ((levelCurveLayer2Euc ∘ levelCurveLayer1Euc) x)
          (mfderiv (eucModel 2) (eucModel 1) (levelCurveLayer2Euc ∘ levelCurveLayer1Euc) x u) := by
    intro u
    rw [← mfderiv_comp_apply (f₀ x) hmd1 hmd2,
      ← mfderiv_comp_apply x (hmd1.comp (f₀ x) hmd2) hmd3,
      mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact congrArg (fun g ↦ fderiv ℝ g x u) hcomp
  rw [hdiff v, hdiff w]

private theorem jacobianMatrix_levelCurveLayer1Euc (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix levelCurveLayer1Euc x =
      Matrix.of ![![2 * Real.sigmoid (2 * x 0 + x 1), Real.sigmoid (2 * x 0 + x 1)],
        ![Real.sigmoid (x 0), 0]] := by
  ext i j
  rw [jacobianMatrix_apply]
  change fderiv ℝ (fun z ↦ ((feedforwardSoftplusLayer _).eval z).1) x _ i = _
  rw [fderiv_feedforwardSoftplusLayer]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, EuclideanSpace.single]; ring

private theorem jacobianMatrix_levelCurveLayer2Euc (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix levelCurveLayer2Euc y =
      Matrix.of ![![4 * Real.sigmoid (4 * y 0), 0]] := by
  ext i j
  rw [jacobianMatrix_apply]
  change fderiv ℝ (fun z ↦ ((feedforwardSoftplusLayer _).eval z).1) y _ i = _
  rw [fderiv_feedforwardSoftplusLayer]
  fin_cases i; fin_cases j <;> simp [Fin.sum_univ_two, EuclideanSpace.single]; ring

/-- Exact pullback Gram matrix $g^{(0)}$ of `levelCurveSoftplusNet` on $\mathbb{R}^2$, pulled back
along `univOpenDiffeomorph 2`:
$g^{(0)} = \begin{pmatrix} \xi \psi^2 & \xi \psi \chi \\ \xi \psi \chi & \xi \psi^2 / 4
\end{pmatrix}$ with $\xi \psi^2 / 4 = \xi \chi^2$. -/
theorem levelCurveSoftplusNet_pullbackMetric_matrix (x : EuclideanSpace ℝ (Fin 2)) :
    let χ := Real.exp (2 * x 0 + x 1) / (1 + Real.exp (2 * x 0 + x 1))
    let ψ := 2 * χ
    let y₀ := softplus (2 * x 0 + x 1)
    let ξ := 16 * Real.exp (8 * y₀) / (1 + Real.exp (4 * y₀)) ^ 2
    let g₀ := (levelCurveSoftplusNet.toManifoldChain.pullbackMetric 0).pullback
      (univOpenDiffeomorph 2) ((univOpenDiffeomorph 2).contMDiff.of_le (by simp))
    metricMatrix g₀ x = Matrix.of ![![ξ * ψ ^ 2, ξ * ψ * χ], ![ξ * ψ * χ, ξ * χ ^ 2]] ∧
      ξ * χ ^ 2 = ξ * ψ ^ 2 / 4 := by
  intro χ ψ y₀ ξ g₀
  refine ⟨?_, by dsimp only [ψ]; ring⟩
  have hmetric : metricMatrix g₀ x =
      (jacobianMatrix levelCurveLayer1Euc x)ᵀ *
        ((jacobianMatrix levelCurveLayer2Euc (levelCurveLayer1Euc x))ᵀ *
          metricMatrix (canonicalEuclideanSingularMetric 1)
            (levelCurveLayer2Euc (levelCurveLayer1Euc x)) *
          jacobianMatrix levelCurveLayer2Euc (levelCurveLayer1Euc x)) *
        jacobianMatrix levelCurveLayer1Euc x := by
    dsimp only [g₀]
    rw [levelCurve_pullback_eq_twoStep]
    exact metricMatrix_twoStepPullback (canonicalEuclideanSingularMetric 1)
      levelCurveLayer1Euc levelCurveLayer2Euc contMDiff_levelCurveLayer1Euc
      contMDiff_levelCurveLayer2Euc x
  rw [hmetric, metricMatrix_canonicalEuclideanSingularMetric, Matrix.mul_one,
    jacobianMatrix_levelCurveLayer1Euc, jacobianMatrix_levelCurveLayer2Euc]
  have hy0 : levelCurveLayer1Euc x 0 = y₀ := by
    change ((feedforwardSoftplusLayer (Matrix.of ![![(2 : ℝ), 1], ![1, 0]])).eval x).1 0 = _
    rw [feedforwardSoftplusLayer_eval_coord]
    simp [Fin.sum_univ_two, y₀]
  rw [hy0]
  have hsig1 : Real.sigmoid (2 * x 0 + x 1) = χ := sigmoid_eq_exp_div' (2 * x 0 + x 1)
  have hsig4 : (4 * Real.sigmoid (4 * y₀)) ^ 2 = ξ := by
    rw [sigmoid_eq_exp_div' (4 * y₀)]
    have hexp8 : Real.exp (8 * y₀) = (Real.exp (4 * y₀)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    dsimp only [ξ]
    rw [hexp8]
    field_simp
    norm_num
  rw [hsig1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    ((try dsimp only [ψ]); rw [← hsig4]; ring)

/-- Refutation of the asymmetric $(0, 1)$-entry $\chi \psi \omega$ in Eq. (19)–(20) of Section 5.2
(`Manuscript.tex` lines 851–860, with $\omega = \chi$): at $x = (0, 0)$, the true $(0, 1)$-entry
is $\xi \psi \chi = 2048 / 289$, whereas the written entry $\chi \psi \chi$ equals $1 / 4$, making
the written matrix asymmetric and unequal to the true pullback metric matrix. -/
theorem levelCurveSoftplusNet_eq17_asymmetric_ne :
    let χ : ℝ := Real.exp 0 / (1 + Real.exp 0)
    let ψ : ℝ := 2 * χ
    let y₀ : ℝ := softplus 0
    let ξ : ℝ := 16 * Real.exp (8 * y₀) / (1 + Real.exp (4 * y₀)) ^ 2
    let g₀ := (levelCurveSoftplusNet.toManifoldChain.pullbackMetric 0).pullback
      (univOpenDiffeomorph 2) ((univOpenDiffeomorph 2).contMDiff.of_le (by simp))
    let G := metricMatrix g₀ 0
    let G_paper : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![ξ * ψ ^ 2, χ * ψ * χ], ![ξ * ψ * χ, ξ * χ ^ 2]]
    G 0 1 = 2048 / 289 ∧ χ * ψ * χ = 1 / 4 ∧ G 0 1 ≠ G_paper 0 1 ∧ G ≠ G_paper ∧
      G_paper 0 1 ≠ G_paper 1 0 := by
  intro χ ψ y₀ ξ g₀ G G_paper
  have hmat := (levelCurveSoftplusNet_pullbackMetric_matrix 0).1
  have hχ : χ = 1 / 2 := by dsimp only [χ]; norm_num
  have hψ : ψ = 1 := by dsimp only [ψ]; rw [hχ]; norm_num
  have hy0 : y₀ = Real.log 2 := by dsimp only [y₀]; rw [softplus_def, Real.exp_zero]; norm_num
  have hexp4 : Real.exp (4 * y₀) = 16 := by
    rw [hy0, show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  have hexp8 : Real.exp (8 * y₀) = 256 := by
    have h8 : Real.exp (8 * y₀) = (Real.exp (4 * y₀)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h8, hexp4]; norm_num
  have hξ : ξ = 4096 / 289 := by dsimp only [ξ]; rw [hexp4, hexp8]; norm_num
  have hG01 : G 0 1 = 2048 / 289 := by
    change metricMatrix g₀ 0 0 1 = _
    rw [hmat]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      PiLp.zero_apply, mul_zero, add_zero]
    change ξ * ψ * χ = 2048 / 289
    rw [hξ, hψ, hχ]; norm_num
  have hpaper01 : G_paper 0 1 = 1 / 4 := by
    dsimp only [G_paper]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hχ, hψ]; norm_num
  have hpaper10 : G_paper 1 0 = 2048 / 289 := by
    dsimp only [G_paper]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hξ, hψ, hχ]; norm_num
  have hne01 : G 0 1 ≠ G_paper 0 1 := by rw [hG01, hpaper01]; norm_num
  refine ⟨hG01, ?_, hne01, fun heq ↦ hne01 (congrArg (fun M ↦ M 0 1) heq), ?_⟩
  · rw [hχ, hψ]; norm_num
  · rw [hpaper01, hpaper10]; norm_num

/-- Null subspace $\ker g^{(0)}_x$ of `levelCurveSoftplusNet` on $\mathbb{R}^2$ (pulled back via
`univOpenDiffeomorph 2`): at every $x \in \mathbb{R}^2$, it is spanned by $(1, -2)^T$. -/
theorem levelCurveSoftplusNet_nullSubspace_eq (x : EuclideanSpace ℝ (Fin 2)) :
    let g₀ := (levelCurveSoftplusNet.toManifoldChain.pullbackMetric 0).pullback
      (univOpenDiffeomorph 2) ((univOpenDiffeomorph 2).contMDiff.of_le (by simp))
    (g₀.nullSubspace x).map (NormedSpace.fromTangentSpace x).toLinearMap =
      Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), -2]} := by
  intro g₀
  have hker : ∀ v : TangentSpace (eucModel 2) x,
      v ∈ g₀.nullSubspace x ↔
        2 * NormedSpace.fromTangentSpace x v 0 + NormedSpace.fromTangentSpace x v 1 = 0 := by
    intro v
    let u := NormedSpace.fromTangentSpace x v
    have hu : v = (NormedSpace.fromTangentSpace x).symm u :=
      ((NormedSpace.fromTangentSpace x).symm_apply_apply v).symm
    rw [Manifold.SingularRiemannianMetric.mem_nullSubspace_iff]
    conv_lhs => rw [hu]
    rw [form_eq_dotProduct_metricMatrix, (levelCurveSoftplusNet_pullbackMetric_matrix x).1]
    set χ := Real.exp (2 * x 0 + x 1) / (1 + Real.exp (2 * x 0 + x 1))
    set ψ := 2 * χ
    set y₀ := softplus (2 * x 0 + x 1)
    set ξ := 16 * Real.exp (8 * y₀) / (1 + Real.exp (4 * y₀)) ^ 2
    have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
    have hχ_pos : 0 < χ := by dsimp only [χ]; positivity
    have hdot : dotProduct u.ofLp
        ((Matrix.of ![![ξ * ψ ^ 2, ξ * ψ * χ], ![ξ * ψ * χ, ξ * χ ^ 2]]).mulVec u.ofLp) =
        ξ * χ ^ 2 * (2 * u 0 + u 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ψ]
      ring
    rw [hdot, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff]
    simp only [hξ_pos.ne', sq_eq_zero_iff, hχ_pos.ne', false_or]
    rfl
  ext u
  rw [Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨NormedSpace.fromTangentSpace x v 0, ?_⟩
    have hlin := (hker v).mp hv
    ext i; fin_cases i
    · simp
    · simp; linarith
  · rintro ⟨c, rfl⟩
    refine ⟨(NormedSpace.fromTangentSpace x).symm (c • WithLp.toLp 2 ![1, -2]), ?_,
      (NormedSpace.fromTangentSpace x).apply_symm_apply _⟩
    rw [hker, (NormedSpace.fromTangentSpace x).apply_symm_apply]
    simp; ring

/-- Uniqueness of solutions to the constant-velocity ODE $\dot{\gamma} = v$ in a normed real
vector space. -/
theorem cauchy_const_vel_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {p₀ v : E} (h0 : γ 0 = p₀) (hd : ∀ t : ℝ, HasDerivAt γ v t) (t : ℝ) :
    γ t = p₀ + t • v := by
  let δ : ℝ → E := fun s ↦ γ s - s • v
  have hδd : ∀ s : ℝ, HasDerivAt δ 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ r • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
    have hsub : HasDerivAt (fun r : ℝ ↦ γ r - r • v) (v - (1 : ℝ) • v) s := (hd s).sub hlin
    simpa [δ] using hsub
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hδd s).differentiableAt)
    (fun s ↦ (hδd s).deriv) t 0
  have hsub : γ t - t • v = p₀ := by simpa [δ, h0] using hconst
  calc γ t = (γ t - t • v) + t • v := by abel
    _ = p₀ + t • v := by rw [hsub]

/-- Unique solution of the null-curve Cauchy problem $\dot{\gamma} = (1, -2)^T$,
$\gamma(0) = (p, q)^T$ for `levelCurveSoftplusNet`: $\gamma(t) = (t + p, q - 2t)^T$, having
zero pseudolength and tracing out the entire equivalence class and level line
$\{(x_0, x_1) \mid 2 x_0 + x_1 = 2 p + q\}$. -/
theorem levelCurveSoftplusNet_cauchy_unique (p q : ℝ) :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t + p, q - 2 * t]
    let γM : ℝ → levelCurveSoftplusNet.toManifoldChain.manifold 0 :=
      fun t ↦ (⟨γ₀ t, trivial⟩ : univOpen 2)
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = WithLp.toLp 2 ![p, q] →
        (∀ t, HasDerivAt γ v t) → ∀ t, γ t = γ₀ t) ∧
      (γ₀ 0 = WithLp.toLp 2 ![p, q] ∧ ∀ t, HasDerivAt γ₀ v t) ∧
      (∀ t, mfderiv 𝓘(ℝ) (eucModel (levelCurveSoftplusNet.toManifoldChain.dim 0)) γM t 1 ∈
        (levelCurveSoftplusNet.toManifoldChain.pullbackMetric 0).nullSubspace (γM t)) ∧
      levelCurveSoftplusNet.toManifoldChain.pseudoLength 0 γM = 0 ∧
      Set.range γ₀ = {x : EuclideanSpace ℝ (Fin 2) | 2 * x 0 + x 1 = 2 * p + q} ∧
      Set.range γM =
        levelCurveSoftplusNet.toManifoldChain.equivClass 0
          ((⟨WithLp.toLp 2 ![p, q], trivial⟩ : univOpen 2)) := by
  intro v γ₀ γM
  let C := levelCurveSoftplusNet.toManifoldChain
  have hlin_γ0 : ∀ t : ℝ, γ₀ t = WithLp.toLp 2 ![p, q] + t • v := fun t ↦ by
    ext i; fin_cases i <;> simp [γ₀, v] <;> ring
  have huniq : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = WithLp.toLp 2 ![p, q] →
      (∀ t, HasDerivAt γ v t) → ∀ t, γ t = γ₀ t := fun γ h0 hd t ↦
    (cauchy_const_vel_unique h0 hd t).trans (hlin_γ0 t).symm
  have hex : γ₀ 0 = WithLp.toLp 2 ![p, q] ∧ ∀ t, HasDerivAt γ₀ v t := by
    refine ⟨by ext i; fin_cases i <;> simp [γ₀], fun t ↦ ?_⟩
    rw [show γ₀ = fun s : ℝ ↦ WithLp.toLp 2 ![p, q] + s • v from funext hlin_γ0]
    simpa using ((hasDerivAt_id t).smul_const v).const_add (WithLp.toLp 2 ![p, q])
  have hγM_contDiff : ContMDiff 𝓘(ℝ) (eucModel (C.dim 0)) ∞ γM := by
    change ContMDiff 𝓘(ℝ) (eucModel 2) ∞ (fun t ↦ (⟨γ₀ t, trivial⟩ : univOpen 2))
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (univOpen 2), contMDiff_iff_contDiff,
      show γ₀ = fun s : ℝ ↦ WithLp.toLp 2 ![p, q] + s • v from funext hlin_γ0]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  let x₀ : C.manifold 0 := (⟨WithLp.toLp 2 ![p, q], trivial⟩ : univOpen 2)
  have hconst_net : ∀ t : ℝ, C.networkMap (γM t) = C.networkMap x₀ := fun t ↦ by
    apply Subtype.ext; ext i; fin_cases i
    change (C.networkMap (γM t)).1 (0 : Fin 1) = (C.networkMap x₀).1 (0 : Fin 1)
    rw [levelCurveSoftplusNet_networkMap_apply, levelCurveSoftplusNet_networkMap_apply,
      levelCurveTargetFn_eq_iff]
    change 2 * (t + p) + (q - 2 * t) = 2 * p + q
    ring
  have hnull : ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) γM t 1 ∈
      (C.pullbackMetric 0).nullSubspace (γM t) := fun t ↦ by
    rw [C.mem_nullSubspace_pullbackMetric_iff, C.tailMap_zero,
      ← mfderiv_comp_apply t (C.contMDiff_networkMap.mdifferentiableAt (by simp))
        (hγM_contDiff.mdifferentiableAt (by simp))]
    rw [show C.networkMap ∘ γM = fun _ : ℝ ↦ C.networkMap x₀ from funext hconst_net, mfderiv_const]
    rfl
  have hlen : C.pseudoLength 0 γM = 0 := by
    refine C.pseudoLength_eq_zero_of_tailMap_const 0 (a := C.networkMap x₀)
      (TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one
        (hγM_contDiff.of_le (by simp)).contMDiffOn) (fun s _ ↦ ?_)
    rw [C.tailMap_zero]; exact hconst_net s
  have hrange0 : Set.range γ₀ = {x : EuclideanSpace ℝ (Fin 2) | 2 * x 0 + x 1 = 2 * p + q} := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; change 2 * (t + p) + (q - 2 * t) = 2 * p + q; ring
    · intro hx; change 2 * x 0 + x 1 = 2 * p + q at hx
      refine ⟨x 0 - p, ?_⟩; ext i; fin_cases i <;> [simp [γ₀]; (simp [γ₀]; linarith)]
  have hrangeM : Set.range γM = C.equivClass 0 x₀ := by
    ext y; rw [C.mem_equivClass_iff]; constructor
    · rintro ⟨t, rfl⟩
      let η : ℝ → C.manifold 0 := fun s ↦ γM (s * t)
      have hη : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 η (Icc 0 1) :=
        ((hγM_contDiff.of_le (by simp)).comp (contDiff_id.mul contDiff_const).contMDiff).contMDiffOn
      refine C.indistinguishable_of_contMDiffOn_tailMap_const 0 hη ?_ ?_ (fun s _ ↦ ?_)
      · apply Subtype.ext; ext i; fin_cases i <;> simp [η, γM, γ₀, x₀]
      · simp [η]
      · simp only [C.tailMap_zero, η]; rw [hconst_net (s * t)]
    · intro hy
      have hnet := C.networkMap_eq_of_indistinguishable hy
      have hcoord : (C.networkMap x₀).1 (0 : Fin 1) = (C.networkMap y).1 (0 : Fin 1) :=
        congrArg (fun z : openPositiveOrthant 1 ↦ z.1 0) hnet
      rw [levelCurveSoftplusNet_networkMap_apply, levelCurveSoftplusNet_networkMap_apply,
        levelCurveTargetFn_eq_iff] at hcoord
      have hy_mem : y.1 ∈ {x : EuclideanSpace ℝ (Fin 2) | 2 * x 0 + x 1 = 2 * p + q} := by
        change 2 * y.1 (0 : Fin 2) + y.1 (1 : Fin 2) = 2 * p + q
        exact hcoord.symm
      rw [← hrange0] at hy_mem
      rcases hy_mem with ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  exact ⟨huniq, hex, hnull, hlen, hrange0, hrangeM⟩

/-- Every equivalence class $[x]_0$ of `levelCurveSoftplusNet` coincides with the full affine
level line $\{y \in M_0 \mid 2 y_0 + y_1 = 2 x_0 + x_1\}$. -/
theorem levelCurveSoftplusNet_equivClass_eq
    (x : levelCurveSoftplusNet.toManifoldChain.manifold 0) :
    levelCurveSoftplusNet.toManifoldChain.equivClass 0 x =
      {y | 2 * y.1 (0 : Fin 2) + y.1 (1 : Fin 2) = 2 * x.1 (0 : Fin 2) + x.1 (1 : Fin 2)} := by
  have hx : x = (⟨WithLp.toLp 2 ![x.1 (0 : Fin 2), x.1 (1 : Fin 2)], trivial⟩ : univOpen 2) := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  have hr := (levelCurveSoftplusNet_cauchy_unique (x.1 (0 : Fin 2)) (x.1 (1 : Fin 2))).2.2.2.2.2
  rw [← hx] at hr; rw [← hr]; ext y; constructor
  · rintro ⟨t, rfl⟩
    change 2 * (t + x.1 (0 : Fin 2)) + (x.1 (1 : Fin 2) - 2 * t) =
      2 * x.1 (0 : Fin 2) + x.1 (1 : Fin 2)
    ring
  · intro hy
    change 2 * y.1 (0 : Fin 2) + y.1 (1 : Fin 2) = 2 * x.1 (0 : Fin 2) + x.1 (1 : Fin 2) at hy
    refine ⟨y.1 (0 : Fin 2) - x.1 (0 : Fin 2), ?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> [simp; (simp; linarith)]

end Papers.arxiv_2201_09656
end
