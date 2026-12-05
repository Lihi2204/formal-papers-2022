module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01967.GreenRepresentation3D

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Head Compartment Gauss--Green Geometry and Off-Diagonal Smoothness of 3D BIOs

This module develops two analytical prerequisites for the continuous symmetric boundary integral
formulation of the EEG forward problem (`arXiv:2211.01967v1`, Section 2.2 & Section 3.1):

1. **Head compartment Gauss--Green geometry (`IsGaussGreenHeadGeometry`)**: boundary interface
   unions `compartmentInterfaces`, piecewise outward normals `headCompartmentNormal`,
   `GaussGreenBundle 3` instantiation `headCompartmentGaussGreenBundle`, finiteness and null-volume
   lemmas for $\Gamma_i$ and $\partial\Omega_k$, boundary integral splitting across $\Gamma_k \cup
   \Gamma_{k-1}$, and a full proof that every concentric spherical head model satisfies
   `IsGaussGreenHeadGeometry`.
2. **Off-diagonal smoothness and boundary limits of 3D BIOs**: Fréchet differentiability and
   continuity of `singleLayerBIO` and `doubleLayerBIO` away from $\Gamma_j$, identification of
   $\partial_{\bm{n}_i} (\mathcal{S}_j \psi) = \mathcal{D}^*_{ij} \psi$ and
   $\mathcal{N}_{ij} \varphi = \partial_{\bm{n}_i}(\mathcal{D}_j \varphi)$ for $i \ne j$.

## Main declarations

* `compartmentInterfaces`, `headCompartmentNormal`, `headCompartmentGaussGreenBundle`,
  `IsGaussGreenHeadGeometry`, `isFiniteMeasure_interface_restrict`,
  `volume_frontier_compartment_eq_zero`, `norm_normal_eq_one_of_mem_interface`,
  `integrable_frontier_compartment_split`, `isGaussGreenHeadGeometry_concentricSphericalHead`.
* `hasFDerivAt_singleLayerBIO_of_notMem`, `continuousAt_singleLayerBIO_of_notMem`,
  `fderiv_singleLayerBIO_of_ne_eq_adjointDoubleLayerBIO`, `tendsto_fderiv_singleLayerBIO_of_ne`,
  `hasFDerivAt_doubleLayerBIO_of_notMem`, `tendsto_fderiv_doubleLayerBIO_of_notMem`,
  `hypersingularBIO_eq_fderiv_of_ne`.

## Source correspondence

* Section 2.2 (`\label{sec:background}`, lines 207–290) and Section 3.1 (lines 504–512): head
  compartment Gauss--Green bundles and off-diagonal smoothness of the 3D layer potentials.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Section 1: Head Gauss--Green Geometry -/

/-- The interface union bounding compartment $\Omega_k$: $\Gamma_0$ for $k = 0$, and
$\Gamma_k \cup \Gamma_{k-1}$ for $0 < k < N$. -/
def compartmentInterfaces {N : ℕ} (G : NestedHeadGeometry N) (k : Fin N) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  if 0 < k.1 then G.interface k ∪ G.interface ⟨k.1 - 1, by omega⟩ else G.interface k

theorem compartmentInterfaces_def {N : ℕ} (G : NestedHeadGeometry N) (k : Fin N) :
    compartmentInterfaces G k =
      if 0 < k.1 then G.interface k ∪ G.interface ⟨k.1 - 1, by omega⟩
      else G.interface k := by rfl

/-- Piecewise outward normal field on $\partial\Omega_k$: $+\bm{n}_k$ on $\Gamma_k$, and
$-\bm{n}_{k-1}$ on $\Gamma_{k-1}$ when $0 < k$. -/
def headCompartmentNormal {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (k : Fin N) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let := Classical.propDecidable
  if r ∈ G.interface k then n k r
  else if 0 < k.1 then
    if r ∈ G.interface ⟨k.1 - 1, by omega⟩ then -n ⟨k.1 - 1, by omega⟩ r else 0
  else 0

theorem headCompartmentNormal_def {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (k : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    let := Classical.propDecidable
    headCompartmentNormal G n k r =
      if r ∈ G.interface k then n k r
      else if 0 < k.1 then
        if r ∈ G.interface ⟨k.1 - 1, by omega⟩ then -n ⟨k.1 - 1, by omega⟩ r else 0
      else 0 := by rfl

theorem headCompartmentNormal_of_mem {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {k : Fin N} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface k) :
    headCompartmentNormal G n k r = n k r := by
  classical rw [headCompartmentNormal_def]; exact ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)

theorem headCompartmentNormal_of_notMem_of_mem_prev {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {k : Fin N} {r : EuclideanSpace ℝ (Fin 3)} (hk : 0 < k.1)
    (hrnot : r ∉ G.interface k) (hrprev : r ∈ G.interface ⟨k.1 - 1, by omega⟩) :
    headCompartmentNormal G n k r = -n ⟨k.1 - 1, by omega⟩ r := by
  classical
  rw [headCompartmentNormal_def]
  simp [hrnot, hk, hrprev]

/-- The `GaussGreenBundle 3` attached to compartment $\Omega_k$ of a nested head geometry `G`. -/
def headCompartmentGaussGreenBundle {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (k : Fin N) : GaussGreenBundle 3 where
  interiorSet := G.compartment k
  boundarySet := frontier (G.compartment k)
  interiorMeasure := volume
  boundaryMeasure :=
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier (G.compartment k))
  outwardNormal := headCompartmentNormal G n k

@[simp]
theorem headCompartmentGaussGreenBundle_interiorSet {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : Fin N) :
    (headCompartmentGaussGreenBundle G n k).interiorSet = G.compartment k := by
  rw [headCompartmentGaussGreenBundle]

@[simp]
theorem headCompartmentGaussGreenBundle_boundarySet {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : Fin N) :
    (headCompartmentGaussGreenBundle G n k).boundarySet = frontier (G.compartment k) := by
  rw [headCompartmentGaussGreenBundle]

@[simp]
theorem headCompartmentGaussGreenBundle_interiorMeasure {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : Fin N) :
    (headCompartmentGaussGreenBundle G n k).interiorMeasure = volume := by
  rw [headCompartmentGaussGreenBundle]

@[simp]
theorem headCompartmentGaussGreenBundle_boundaryMeasure {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : Fin N) :
    (headCompartmentGaussGreenBundle G n k).boundaryMeasure =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier (G.compartment k)) := by
  rw [headCompartmentGaussGreenBundle]

@[simp]
theorem headCompartmentGaussGreenBundle_outwardNormal {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : Fin N) :
    (headCompartmentGaussGreenBundle G n k).outwardNormal = headCompartmentNormal G n k := by
  rw [headCompartmentGaussGreenBundle]

/-- Compatibility of a nested head geometry `G` and interface normal fields `n` with the $C^1$
Gauss--Green divergence theorem on each compartment $\Omega_k$. -/
def IsGaussGreenHeadGeometry {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k : Fin N,
    frontier (G.compartment k) = compartmentInterfaces G k ∧
    IsGaussGreenBoundaryDomain (G.compartment k) (headCompartmentGaussGreenBundle G n k)

theorem isGaussGreenHeadGeometry_def {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsGaussGreenHeadGeometry G n ↔
      ∀ k : Fin N, frontier (G.compartment k) = compartmentInterfaces G k ∧
        IsGaussGreenBoundaryDomain (G.compartment k) (headCompartmentGaussGreenBundle G n k) :=
  Iff.rfl

theorem isFiniteMeasure_interface_restrict {N : ℕ} {G : NestedHeadGeometry N}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hGG : IsGaussGreenHeadGeometry G n) (j : Fin N) :
    IsFiniteMeasure ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (G.interface j)) := by
  obtain ⟨hfr, hD⟩ := hGG j
  have hfin : IsFiniteMeasure (headCompartmentGaussGreenBundle G n j).boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  have hsub : G.interface j ⊆ frontier (G.compartment j) := by
    rw [hfr, compartmentInterfaces_def]; split_ifs <;> [exact subset_union_left; exact subset_rfl]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hle : μHE[2] (G.interface j) ≤ μHE[2] (frontier (G.compartment j)) := measure_mono hsub
  have hlt : μHE[2] (frontier (G.compartment j)) < ⊤ := by
    have hlt' := hfin.measure_univ_lt_top
    rw [headCompartmentGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ] at hlt'
    exact hlt'
  exact hle.trans_lt hlt

theorem volume_frontier_compartment_eq_zero {N : ℕ} {G : NestedHeadGeometry N}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hGG : IsGaussGreenHeadGeometry G n) (k : Fin N) :
    volume (frontier (G.compartment k)) = 0 := by
  obtain ⟨_, hD⟩ := hGG k
  have hfin : IsFiniteMeasure (headCompartmentGaussGreenBundle G n k).boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  refine volume_eq_zero_of_finite_hausdorff2 ?_
  have hlt := hfin.measure_univ_lt_top
  rwa [headCompartmentGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ] at hlt

theorem norm_normal_eq_one_of_mem_interface {N : ℕ} {G : NestedHeadGeometry N}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hGG : IsGaussGreenHeadGeometry G n) {j : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface j) : ‖n j r‖ = 1 := by
  obtain ⟨hfr, hD⟩ := hGG j
  have hsub : G.interface j ⊆ frontier (G.compartment j) := by
    rw [hfr, compartmentInterfaces_def]; split_ifs <;> [exact subset_union_left; exact subset_rfl]
  have h1 := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.1 r (hsub hr)
  rwa [headCompartmentGaussGreenBundle_outwardNormal, headCompartmentNormal_of_mem G n hr] at h1

theorem integrable_frontier_compartment_split {N : ℕ} {G : NestedHeadGeometry N}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hGG : IsGaussGreenHeadGeometry G n) (k : Fin N)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IntegrableOn g (frontier (G.compartment k))
      (headCompartmentGaussGreenBundle G n k).boundaryMeasure) :
    ∫ y in frontier (G.compartment k), g y
        ∂(headCompartmentGaussGreenBundle G n k).boundaryMeasure =
      (∫ y in G.interface k, g y ∂μHE[2]) +
        if _ : 0 < k.1 then ∫ y in G.interface ⟨k.1 - 1, by omega⟩, g y ∂μHE[2] else 0 := by
  obtain ⟨hfr, _⟩ := hGG k
  have hg' : IntegrableOn g (frontier (G.compartment k)) μHE[2] := by
    simpa only [IntegrableOn, headCompartmentGaussGreenBundle_boundaryMeasure,
      Measure.restrict_restrict_of_subset subset_rfl] using hg
  rw [headCompartmentGaussGreenBundle_boundaryMeasure,
    Measure.restrict_restrict_of_subset subset_rfl]
  rw [hfr, compartmentInterfaces_def] at hg' ⊢
  by_cases hk : 0 < k.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)] at hg'
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
    split_ifs
    have hne : k ≠ ⟨k.1 - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdisj : Disjoint (G.interface k) (G.interface ⟨k.1 - 1, by omega⟩) :=
      G.pairwise_disjoint_interface hne
    exact setIntegral_union hdisj (G.isClosed_interface _).measurableSet
      (hg'.mono_set subset_union_left) (hg'.mono_set subset_union_right)
  · simp [hk]

/-- Every concentric spherical head model `concentricSphericalHead` with radial outward normals
`n i r := (R i)⁻¹ • r` satisfies `IsGaussGreenHeadGeometry`. -/
theorem isGaussGreenHeadGeometry_concentricSphericalHead {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) :
    IsGaussGreenHeadGeometry (concentricSphericalHead hN R hR0 hRmono)
      (fun i r ↦ (R i)⁻¹ • r) := by
  classical
  let G := concentricSphericalHead hN R hR0 hRmono
  let n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i r ↦ (R i)⁻¹ • r
  intro k
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, hN⟩ := Fin.ext hk0
    have hcomp : G.compartment k = ball 0 (R k) := by
      rw [hk_eq]
      exact concentricSphericalHead_compartment_zero hN R hR0 hRmono
    have hfr : frontier (G.compartment k) = sphere 0 (R k) := by
      rw [hcomp, frontier_ball 0 (hR0 k).ne']
    have hnotk : ¬ (0 < k.1) := by omega
    have hfr_eq : frontier (G.compartment k) = compartmentInterfaces G k := by
      rw [hfr, compartmentInterfaces_def, ite_eq_right_iff.mpr (fun h ↦ (hnotk h).elim),
        interface_concentricSphericalHead]
    have hD_ball := isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) (hR0 k)
    have hDb := isGaussGreenBoundaryDomain_iff.mp hD_ball
    refine ⟨hfr_eq, isGaussGreenBoundaryDomain_iff.mpr ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hfin := hDb.2.2.2.1
      rwa [ballGaussGreenBundle3_boundaryMeasure, ← hcomp] at hfin
    · rw [headCompartmentGaussGreenBundle_boundaryMeasure,
        Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self,
          measure_empty]
    · rw [headCompartmentGaussGreenBundle_outwardNormal]
      have hfn : headCompartmentNormal G n k =
          fun r ↦ if r ∈ G.interface k then n k r else 0 := by
        ext r; rw [headCompartmentNormal_def]
        by_cases hr : r ∈ G.interface k <;> simp [hr, hnotk]
      rw [hfn]
      exact Measurable.ite (G.isClosed_interface k).measurableSet
        ((measurable_const : Measurable (fun _ ↦ (R k)⁻¹)).smul measurable_id) measurable_const
    · intro x hx
      rw [hfr_eq, compartmentInterfaces_def, ite_eq_right_iff.mpr (fun h ↦ (hnotk h).elim)] at hx
      rw [headCompartmentGaussGreenBundle_outwardNormal, headCompartmentNormal_of_mem G n hx]
      rw [interface_concentricSphericalHead, mem_sphere_zero_iff_norm] at hx
      simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos (hR0 k), hx, inv_mul_cancel₀ (hR0 k).ne']
    · intro F hF
      obtain ⟨hiΩ, hiBd, heq⟩ := hDb.2.2.2.2.2.2.2 F hF
      have hnorm_eq : ∀ x ∈ frontier (G.compartment k),
          ⟪F x, (headCompartmentGaussGreenBundle G n k).outwardNormal x⟫_ℝ =
          ⟪F x, (ballGaussGreenBundle3 0 (R k)).outwardNormal x⟫_ℝ := fun x hx ↦ by
        have hmem : x ∈ G.interface k := by
          simpa only [hfr_eq, compartmentInterfaces_def, hk0, lt_self_iff_false, ↓reduceIte]
            using hx
        have hxs : ‖x‖ = R k := by
          simpa only [G, interface_concentricSphericalHead, mem_sphere_zero_iff_norm] using hmem
        simp only [headCompartmentGaussGreenBundle_outwardNormal,
          headCompartmentNormal_of_mem G n hmem, ballGaussGreenBundle3_outwardNormal, sub_zero, hxs,
          n]
      rw [hcomp]
      refine ⟨hiΩ, ?_, ?_⟩
      · have hiBd' : IntegrableOn (fun x ↦ ⟪F x, (ballGaussGreenBundle3 0 (R k)).outwardNormal x⟫_ℝ)
            (frontier (ball 0 (R k)))
            (headCompartmentGaussGreenBundle G n k).boundaryMeasure := by
          simpa only [headCompartmentGaussGreenBundle_boundaryMeasure,
            ballGaussGreenBundle3_boundaryMeasure, hcomp] using hiBd
        exact hiBd'.congr_fun (fun x hx ↦ (hnorm_eq x (hcomp.symm ▸ hx)).symm)
          isClosed_frontier.measurableSet
      · rw [heq, headCompartmentGaussGreenBundle_boundaryMeasure,
          ballGaussGreenBundle3_boundaryMeasure]
        have hcomp' : (concentricSphericalHead hN R hR0 hRmono).compartment k = ball 0 (R k) :=
          hcomp
        rw [hcomp']
        exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦
          (hnorm_eq x (hcomp.symm ▸ hx)).symm
  · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    let k' : Fin N := ⟨k.1 - 1, by omega⟩
    have ha : 0 < R k' := hR0 k'
    have hb : 0 < R k := hR0 k
    have hab : R k' < R k := hRmono (Fin.mk_lt_mk.mpr (Nat.sub_lt hkpos zero_lt_one))
    have hcomp : G.compartment k = ball 0 (R k) \ closedBall 0 (R k') :=
      concentricSphericalHead_compartment_of_pos hN R hR0 hRmono hkpos
    have hcl_ball : ∀ r : ℝ, 0 < r →
        closure (ball (0 : EuclideanSpace ℝ (Fin 3)) r) = closedBall 0 r := fun r hr ↦
      closure_ball 0 hr.ne'
    have hfr_sub1 : frontier (G.compartment k) ⊆ sphere 0 (R k) ∪ sphere 0 (R k') := fun x hx ↦ by
      have hx1 : x ∈ closure (ball 0 (R k) \ closedBall 0 (R k')) := hcomp ▸ hx.1
      have hcl : x ∈ closure (ball 0 (R k)) := (closure_mono sdiff_subset) hx1
      rw [hcl_ball _ hb, mem_closedBall_zero_iff] at hcl
      have hnot_out : ¬ ‖x‖ < R k' := fun hlt ↦ by
        have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin 3)) (R k')) (G.compartment k) := by
          rw [hcomp, Set.disjoint_left]; intro y hy1 hy2
          exact hy2.2 (ball_subset_closedBall hy1)
        have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R k') :=
          mem_ball_zero_iff.mpr hlt
        exact Set.disjoint_left.mp (hdisj.closure_right isOpen_ball) hx_ball hx.1
      have hnot_in : x ∉ G.compartment k := fun h ↦ by
        apply hx.2
        rwa [(G.isOpen_compartment k).interior_eq]
      rcases eq_or_lt_of_le hcl with h1 | h1
      · exact Or.inl (mem_sphere_zero_iff_norm.mpr h1)
      · have hle : ‖x‖ ≤ R k' := by
          by_contra! hgt
          exact hnot_in (hcomp ▸ ⟨mem_ball_zero_iff.mpr h1, fun hle' ↦
            hgt.not_ge (mem_closedBall_zero_iff.mp hle')⟩)
        exact Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm hle (not_lt.mp hnot_out)))
    have hfr_sub2 : sphere 0 (R k) ∪ sphere 0 (R k') ⊆ frontier (G.compartment k) := by
      intro x hx
      have hmem_int : ∀ r, r = R k ∨ r = R k' → ‖x‖ = r → x ∈ frontier (G.compartment k) := by
        intro r hr_eq_disj hxr
        have hxnot : x ∉ G.compartment k := by
          rw [hcomp, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff]
          intro ⟨h1, h2⟩; rcases hr_eq_disj with rfl | rfl <;> linarith
        refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
          fun h ↦ hxnot (interior_subset h)⟩
        rcases eq_or_ne r (R k) with rfl | hr_eq
        · let δ := min ((R k - R k') / 2) (ε / 2)
          have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
          have ht : 0 < 1 - δ / R k := by
            rw [sub_pos, div_lt_one hb]; linarith [min_le_left ((R k - R k') / 2) (ε / 2)]
          refine ⟨(1 - δ / R k) • x, ?_, ?_⟩
          · have hn : ‖(1 - δ / R k) • x‖ = R k - δ := by
              rw [norm_smul, Real.norm_of_nonneg ht.le, hxr]; field_simp [hb.ne']
            rw [hcomp, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hn]
            exact ⟨by linarith, by linarith [min_le_left ((R k - R k') / 2) (ε / 2)]⟩
          · rw [dist_eq_norm, show x - (1 - δ / R k) • x = (δ / R k) • x by module, norm_smul,
              Real.norm_of_nonneg (by positivity), hxr, div_mul_cancel₀ _ hb.ne']
            linarith [min_le_right ((R k - R k') / 2) (ε / 2)]
        · have hr_k' : r = R k' := hr_eq_disj.resolve_left hr_eq
          subst hr_k'
          let δ := min ((R k - R k') / 2) (ε / 2)
          have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
          refine ⟨(1 + δ / R k') • x, ?_, ?_⟩
          · have hn : ‖(1 + δ / R k') • x‖ = R k' + δ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), hxr]; field_simp [ha.ne']
            rw [hcomp, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hn]
            exact ⟨by linarith [min_le_left ((R k - R k') / 2) (ε / 2)], by linarith⟩
          · rw [dist_eq_norm, show x - (1 + δ / R k') • x = (-(δ / R k')) • x by module, norm_smul,
              norm_neg, Real.norm_of_nonneg (by positivity), hxr, div_mul_cancel₀ _ ha.ne']
            linarith [min_le_right ((R k - R k') / 2) (ε / 2)]
      rcases hx with hxk | hxk'
      · exact hmem_int (R k) (Or.inl rfl) (mem_sphere_zero_iff_norm.mp hxk)
      · exact hmem_int (R k') (Or.inr rfl) (mem_sphere_zero_iff_norm.mp hxk')
    have hfr : frontier (G.compartment k) = sphere 0 (R k) ∪ sphere 0 (R k') :=
      Set.Subset.antisymm hfr_sub1 hfr_sub2
    have hfr_eq : frontier (G.compartment k) = compartmentInterfaces G k := by
      rw [hfr, compartmentInterfaces_def, ite_eq_left_iff.mpr (fun h ↦ (h hkpos).elim),
        interface_concentricSphericalHead, interface_concentricSphericalHead]
    have hDa := isGaussGreenBoundaryDomain_iff.mp
      (isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) ha)
    have hDb := isGaussGreenBoundaryDomain_iff.mp
      (isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) hb)
    have hfin_a : μHE[2] (sphere (0 : EuclideanSpace ℝ (Fin 3)) (R k')) < ⊤ := by
      have hlt := hDa.2.2.2.1.measure_univ_lt_top
      rwa [ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_apply_univ,
        frontier_ball 0 ha.ne'] at hlt
    have hfin_b : μHE[2] (sphere (0 : EuclideanSpace ℝ (Fin 3)) (R k)) < ⊤ := by
      have hlt := hDb.2.2.2.1.measure_univ_lt_top
      rwa [ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_apply_univ,
        frontier_ball 0 hb.ne'] at hlt
    have hfin_bd : IsFiniteMeasure (headCompartmentGaussGreenBundle G n k).boundaryMeasure := by
      refine ⟨?_⟩
      rw [headCompartmentGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ, hfr]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin_b, hfin_a⟩)
    have hmeas_ν : Measurable (headCompartmentGaussGreenBundle G n k).outwardNormal := by
      rw [headCompartmentGaussGreenBundle_outwardNormal]
      have hfn : headCompartmentNormal G n k = fun r ↦
          if r ∈ G.interface k then n k r
          else if r ∈ G.interface k' then -n k' r else 0 := by
        ext r i
        rw [headCompartmentNormal_def]
        split_ifs <;> rfl
      rw [hfn]
      exact Measurable.ite (G.isClosed_interface k).measurableSet
        ((measurable_const : Measurable (fun _ ↦ (R k)⁻¹)).smul measurable_id)
        (Measurable.ite (G.isClosed_interface k').measurableSet
          (((measurable_const : Measurable (fun _ ↦ (R k')⁻¹)).smul measurable_id).neg)
          measurable_const)
    have hdisj_sph : Disjoint (G.interface k) (G.interface k') :=
      G.pairwise_disjoint_interface (Fin.ne_of_val_ne (by simp [k']; omega))
    have hunit_ν : ∀ x ∈ frontier (G.compartment k),
        ‖(headCompartmentGaussGreenBundle G n k).outwardNormal x‖ = 1 := by
      intro x hx
      rw [hfr_eq, compartmentInterfaces_def, ite_eq_left_iff.mpr (fun h ↦ (h hkpos).elim)] at hx
      rcases hx with hxk | hxk'
      · have hxs : ‖x‖ = R k := by
          simpa only [G, interface_concentricSphericalHead, mem_sphere_zero_iff_norm] using hxk
        rw [headCompartmentGaussGreenBundle_outwardNormal, headCompartmentNormal_of_mem G n hxk]
        simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos hb, hxs, inv_mul_cancel₀ hb.ne']
      · have hnotk : x ∉ G.interface k := Set.disjoint_right.mp hdisj_sph hxk'
        have hxs : ‖x‖ = R k' := by
          simpa only [G, interface_concentricSphericalHead, mem_sphere_zero_iff_norm] using hxk'
        rw [headCompartmentGaussGreenBundle_outwardNormal,
          headCompartmentNormal_of_notMem_of_mem_prev G n hkpos hnotk hxk']
        change ‖-(((R k')⁻¹ • x))‖ = 1
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), hxs,
          inv_mul_cancel₀ ha.ne']
    refine ⟨hfr_eq, isGaussGreenBoundaryDomain_iff.mpr
      ⟨rfl, rfl, rfl, hfin_bd, ?_, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩⟩
    · rw [headCompartmentGaussGreenBundle_boundaryMeasure,
        Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self,
          measure_empty]
    · obtain ⟨hiΩa, hiBda, heqa⟩ := hDa.2.2.2.2.2.2.2 F hF
      obtain ⟨hiΩb, hiBdb, heqb⟩ := hDb.2.2.2.2.2.2.2 F hF
      have hiΩ : IntegrableOn (fderivDivergence F) (G.compartment k) volume :=
        hiΩb.mono_set (hcomp.symm ▸ sdiff_subset)
      have hiBda' : IntegrableOn (fun x ↦ ⟪F x, n k' x⟫_ℝ) (sphere 0 (R k')) μHE[2] := by
        have hiBda_base : IntegrableOn
            (fun x ↦ ⟪F x, (ballGaussGreenBundle3 0 (R k')).outwardNormal x⟫_ℝ)
            (sphere 0 (R k')) μHE[2] := by
          rw [← frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) ha.ne']
          simpa only [IntegrableOn, ballGaussGreenBundle3_boundaryMeasure,
            Measure.restrict_restrict_of_subset subset_rfl] using hiBda
        refine hiBda_base.congr_fun (fun x hx ↦ ?_) isClosed_sphere.measurableSet
        rw [mem_sphere_zero_iff_norm] at hx
        simp only [ballGaussGreenBundle3_outwardNormal, sub_zero, n, hx]
      have hiBdb' : IntegrableOn (fun x ↦ ⟪F x, n k x⟫_ℝ) (sphere 0 (R k)) μHE[2] := by
        have hiBdb_base : IntegrableOn
            (fun x ↦ ⟪F x, (ballGaussGreenBundle3 0 (R k)).outwardNormal x⟫_ℝ)
            (sphere 0 (R k)) μHE[2] := by
          rw [← frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hb.ne']
          simpa only [IntegrableOn, ballGaussGreenBundle3_boundaryMeasure,
            Measure.restrict_restrict_of_subset subset_rfl] using hiBdb
        refine hiBdb_base.congr_fun (fun x hx ↦ ?_) isClosed_sphere.measurableSet
        rw [mem_sphere_zero_iff_norm] at hx
        simp only [ballGaussGreenBundle3_outwardNormal, sub_zero, n, hx]
      have hiBd_u : IntegrableOn (fun x ↦ ⟪F x, headCompartmentNormal G n k x⟫_ℝ)
          (frontier (G.compartment k)) μHE[2] := by
        rw [hfr]
        refine IntegrableOn.union ?_ ?_
        · refine hiBdb'.congr_fun (fun x hx ↦ ?_) isClosed_sphere.measurableSet
          have hmem : x ∈ G.interface k := by rwa [interface_concentricSphericalHead]
          rw [headCompartmentNormal_of_mem G n hmem]
        · refine hiBda'.neg.congr_fun (fun x hx ↦ ?_) isClosed_sphere.measurableSet
          have hmem : x ∈ G.interface k' := by rwa [interface_concentricSphericalHead]
          have hnot : x ∉ G.interface k := Set.disjoint_right.mp hdisj_sph hmem
          rw [headCompartmentNormal_of_notMem_of_mem_prev G n hkpos hnot hmem,
            inner_neg_right, Pi.neg_apply]
      refine ⟨hiΩ, by simpa only [IntegrableOn, headCompartmentGaussGreenBundle_boundaryMeasure,
        headCompartmentGaussGreenBundle_outwardNormal,
        Measure.restrict_restrict_of_subset subset_rfl] using hiBd_u, ?_⟩
      have hsplit_vol : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (R k), fderivDivergence F x =
          (∫ x in G.compartment k, fderivDivergence F x) +
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (R k'), fderivDivergence F x := by
        have hae : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R k') =ᵐ[volume] ball 0 (R k') := by
          have hs : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R k') \ ball 0 (R k') =
              sphere 0 (R k') :=
            closedBall_sdiff_ball
          exact ae_eq_set.mpr ⟨by rw [hs]; exact Measure.addHaar_sphere volume 0 (R k'),
            by simp [sdiff_eq_empty.mpr ball_subset_closedBall]⟩
        have hsub_cb : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R k') ⊆ ball 0 (R k) :=
          closedBall_subset_ball hab
        have hdecomp : ball (0 : EuclideanSpace ℝ (Fin 3)) (R k) =
            (ball 0 (R k) \ closedBall 0 (R k')) ∪ closedBall 0 (R k') :=
          (sdiff_union_of_subset hsub_cb).symm
        have hiΩa_cb : IntegrableOn (fderivDivergence F)
            (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R k')) volume :=
          hiΩa.congr_set_ae (ae_eq_set.mpr ⟨(ae_eq_set.mp hae).1, (ae_eq_set.mp hae).2⟩)
        rw [hdecomp, setIntegral_union disjoint_sdiff_self_left isClosed_closedBall.measurableSet
          (hcomp ▸ hiΩ) hiΩa_cb, hcomp, setIntegral_congr_set hae]
      have heqa' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (R k'), fderivDivergence F x =
          ∫ x in sphere 0 (R k'), ⟪F x, n k' x⟫_ℝ ∂μHE[2] := by
        rw [heqa, ballGaussGreenBundle3_boundaryMeasure,
          Measure.restrict_restrict_of_subset subset_rfl, frontier_ball 0 ha.ne']
        refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hx
        simp only [ballGaussGreenBundle3_outwardNormal, sub_zero, n, hx]
      have heqb' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (R k), fderivDivergence F x =
          ∫ x in sphere 0 (R k), ⟪F x, n k x⟫_ℝ ∂μHE[2] := by
        rw [heqb, ballGaussGreenBundle3_boundaryMeasure,
          Measure.restrict_restrict_of_subset subset_rfl, frontier_ball 0 hb.ne']
        refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hx
        simp only [ballGaussGreenBundle3_outwardNormal, sub_zero, n, hx]
      have hvol_diff : ∫ x in G.compartment k, fderivDivergence F x =
          (∫ x in sphere 0 (R k), ⟪F x, n k x⟫_ℝ ∂μHE[2]) -
            ∫ x in sphere 0 (R k'), ⟪F x, n k' x⟫_ℝ ∂μHE[2] := by linarith
      have hbd_split : ∫ x in frontier (G.compartment k),
            ⟪F x, (headCompartmentGaussGreenBundle G n k).outwardNormal x⟫_ℝ
              ∂(headCompartmentGaussGreenBundle G n k).boundaryMeasure =
          (∫ x in sphere 0 (R k), ⟪F x, n k x⟫_ℝ ∂μHE[2]) -
            ∫ x in sphere 0 (R k'), ⟪F x, n k' x⟫_ℝ ∂μHE[2] := by
        rw [headCompartmentGaussGreenBundle_boundaryMeasure,
          headCompartmentGaussGreenBundle_outwardNormal,
          Measure.restrict_restrict_of_subset subset_rfl, hfr]
        have hdisj_s : Disjoint (sphere (0 : EuclideanSpace ℝ (Fin 3)) (R k)) (sphere 0 (R k'))
          := by
          simpa only [G, interface_concentricSphericalHead] using hdisj_sph
        have h1 : IntegrableOn (fun x ↦ ⟪F x, headCompartmentNormal G n k x⟫_ℝ)
            (sphere 0 (R k)) μHE[2] := by
          have hiBd' : IntegrableOn (fun x ↦ ⟪F x, headCompartmentNormal G n k x⟫_ℝ)
              (sphere 0 (R k) ∪ sphere 0 (R k')) μHE[2] := hfr ▸ hiBd_u
          exact hiBd'.mono_set subset_union_left
        have h2 : IntegrableOn (fun x ↦ ⟪F x, headCompartmentNormal G n k x⟫_ℝ)
            (sphere 0 (R k')) μHE[2] := by
          have hiBd' : IntegrableOn (fun x ↦ ⟪F x, headCompartmentNormal G n k x⟫_ℝ)
              (sphere 0 (R k) ∪ sphere 0 (R k')) μHE[2] := hfr ▸ hiBd_u
          exact hiBd'.mono_set subset_union_right
        rw [setIntegral_union hdisj_s isClosed_sphere.measurableSet h1 h2]
        have heq_b : ∫ x in sphere 0 (R k), ⟪F x, headCompartmentNormal G n k x⟫_ℝ ∂μHE[2] =
            ∫ x in sphere 0 (R k), ⟪F x, n k x⟫_ℝ ∂μHE[2] :=
          setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
            have hmem : x ∈ G.interface k := by rwa [interface_concentricSphericalHead]
            rw [headCompartmentNormal_of_mem G n hmem]
        have heq_a : ∫ x in sphere 0 (R k'), ⟪F x, headCompartmentNormal G n k x⟫_ℝ ∂μHE[2] =
            -∫ x in sphere 0 (R k'), ⟪F x, n k' x⟫_ℝ ∂μHE[2] := by
          rw [← integral_neg]
          refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
          have hmem : x ∈ G.interface k' := by rwa [interface_concentricSphericalHead]
          have hnot : x ∉ G.interface k := Set.disjoint_right.mp hdisj_sph hmem
          rw [headCompartmentNormal_of_notMem_of_mem_prev G n hkpos hnot hmem, inner_neg_right]
        rw [heq_b, heq_a, sub_eq_add_neg]
      rw [hvol_diff, hbd_split]

/-! ### Section 2: Off-Diagonal Smoothness and Boundary Limits -/

private lemma exists_ball_dist_le_of_notMem_interface {N : ℕ} (G : NestedHeadGeometry N)
    (j : Fin N) {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ G.interface j) :
    ∃ δ > 0, ∀ y ∈ ball r δ, ∀ r' ∈ G.interface j, δ ≤ ‖y - r'‖ := by
  obtain ⟨ε, hε0, hε⟩ := Metric.isOpen_iff.mp (G.isClosed_interface j).isOpen_compl r hr
  refine ⟨ε / 2, by positivity, fun y hy r' hr' ↦ ?_⟩
  have hnot : r' ∉ ball r ε := fun hm ↦ hε hm hr'
  rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hnot
  rw [mem_ball, dist_eq_norm] at hy
  have ht := norm_add_le (y - r') (r - y)
  rw [show (y - r') + (r - y) = r - r' by abel] at ht
  rw [norm_sub_rev r y] at ht
  linarith

private lemma continuousOn_grad_laplaceGreen3D {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ G.interface j) :
    ContinuousOn (fun r' ↦ (-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹) • innerSL ℝ (y - r'))
      (G.interface j) := by
  intro r' hr'
  have hne : y - r' ≠ 0 := sub_ne_zero.mpr fun h ↦ hy (h ▸ hr')
  exact (ContinuousAt.smul (ContinuousAt.neg (ContinuousAt.inv₀
    (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).norm.pow 3))
    (mul_ne_zero (by positivity) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)))))
    (((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).continuous).continuousAt.comp
      (continuousAt_const.sub continuousAt_id))).continuousWithinAt

/-- Off-diagonal Fr\'echet differentiability of `singleLayerBIO G j ψ` at any `r ∉ Γ_j`. -/
theorem hasFDerivAt_singleLayerBIO_of_notMem {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IntegrableOn ψ (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ G.interface j) :
    HasFDerivAt (singleLayerBIO G j ψ)
      (∫ r' in G.interface j,
        (-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (r - r') ∂μHE[2]) r := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_ball_dist_le_of_notMem_interface G j hr
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (G.interface j)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y r' ↦ laplaceGreen3D y r' * ψ r'
  let F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y r' ↦ (-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (y - r')
  have hker_cont : ∀ y : EuclideanSpace ℝ (Fin 3),
      ContinuousOn (fun r' ↦ laplaceGreen3D y r') {y}ᶜ := fun y r' hr' ↦ by
    have hne : y - r' ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hr'))
    rw [show (fun z ↦ laplaceGreen3D y z) = fun z ↦ 1 / (4 * Real.pi * ‖y - z‖) from
      funext (laplaceGreen3D_def y)]
    exact ((continuousAt_const.div (continuousAt_const.mul
      (continuousAt_const.sub continuousAt_id).norm)
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
  have hF_meas : ∀ᶠ y in 𝓝 r, AEStronglyMeasurable (F y) μ := by
    refine Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ ?_
    have hsub : G.interface j ⊆ {y}ᶜ := fun r' hr' hry ↦ by
      have := hδ y hy r' hr'; rw [hry, sub_self, norm_zero] at this; linarith
    have hcont : ContinuousOn (fun r' ↦ laplaceGreen3D y r') (G.interface j) :=
      (hker_cont y).mono hsub
    exact (hcont.aestronglyMeasurable (G.isClosed_interface j).measurableSet).mul
      hψ.aestronglyMeasurable
  have hF_int : Integrable (F r) μ := by
    have hbd : ∀ᵐ r' ∂μ, ‖F r r'‖ ≤ (4 * Real.pi * δ)⁻¹ * ‖ψ r'‖ := by
      filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hge := hδ r (mem_ball_self hδ0) r' hr'
      have hne : r ≠ r' := fun h ↦ hr (h ▸ hr')
      rw [norm_mul, Real.norm_of_nonneg (laplaceGreen3D_pos hne).le,
        laplaceGreen3D_def, one_div]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))) (norm_nonneg _)
    exact (hψ.norm.const_mul _).mono' (hF_meas.self_of_nhds) hbd
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by
    have hsm : (fun r' ↦ F' r r') = fun r' ↦ ψ r' • ((-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹) •
        innerSL ℝ (r - r')) := by
      ext r' v; simp [F']; ring
    change AEStronglyMeasurable (fun r' ↦ F' r r') μ
    rw [hsm]
    exact hψ.aestronglyMeasurable.smul
      ((continuousOn_grad_laplaceGreen3D G j hr).aestronglyMeasurable
        (G.isClosed_interface j).measurableSet)
  have h_bound : ∀ᵐ r' ∂μ, ∀ y ∈ ball r δ, ‖F' y r'‖ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * ‖ψ r'‖ := by
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr' y hy
    have hge := hδ y hy r' hr'
    have hpos : 0 < ‖y - r'‖ := hδ0.trans_le hge
    calc ‖F' y r'‖
      _ = |-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r'| * ‖innerSL ℝ (y - r')‖ := norm_smul _ _
      _ ≤ ((4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ‖ψ r'‖) * ‖y - r'‖ := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), innerSL_apply_norm]
          rfl
      _ = (4 * Real.pi * ‖y - r'‖ ^ 2)⁻¹ * ‖ψ r'‖ := by
          field_simp [Real.pi_ne_zero, hpos.ne']
      _ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * ‖ψ r'‖ := by
          refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hge 2) (by positivity)
  have h_diff : ∀ᵐ r' ∂μ, ∀ y ∈ ball r δ, HasFDerivAt (F · r') (F' y r') y := by
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr' y hy
    have hne : y ≠ r' := fun h ↦ by
      have := hδ y hy r' hr'; rw [h, sub_self, norm_zero] at this; linarith
    refine ((hasFDerivAt_laplaceGreen3D hne).mul_const (ψ r')).congr_fderiv ?_
    ext v; simp [F']; ring
  rw [show singleLayerBIO G j ψ = fun x ↦ ∫ r', F x r' ∂μ from
    funext fun x ↦ singleLayerBIO_eq_integral G j ψ x]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds r hδ0) hF_meas hF_int
    hF'_meas h_bound (hψ.norm.const_mul _) h_diff

/-- At `r ∉ G.interface j`, `singleLayerBIO G j ψ` is continuous at `r`. -/
theorem continuousAt_singleLayerBIO_of_notMem {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IntegrableOn ψ (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ G.interface j) :
    ContinuousAt (singleLayerBIO G j ψ) r :=
  (hasFDerivAt_singleLayerBIO_of_notMem G j hψ hr).continuousAt

/-- Off-diagonal Fr\'echet derivative evaluation for `singleLayerBIO`: for `i ≠ j` and
`r ∈ G.interface i`,
`fderiv ℝ (singleLayerBIO G j ψ) r (n i r) = adjointDoubleLayerBIO G n i j ψ r`. -/
theorem fderiv_singleLayerBIO_of_ne_eq_adjointDoubleLayerBIO {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IntegrableOn ψ (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface i) :
    fderiv ℝ (singleLayerBIO G j ψ) r (n i r) = adjointDoubleLayerBIO G n i j ψ r := by
  have hrnot : r ∉ G.interface j := Set.disjoint_left.mp (G.pairwise_disjoint_interface hij) hr
  have hd := hasFDerivAt_singleLayerBIO_of_notMem G j hψ hrnot
  rw [hd.fderiv, adjointDoubleLayerBIO_eq_integral]
  have hint : Integrable (fun r' ↦
      (-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (r - r'))
      (μHE[2].restrict (G.interface j)) := by
    obtain ⟨δ, hδ0, hδ⟩ := exists_ball_dist_le_of_notMem_interface G j hrnot
    have hmeas : AEStronglyMeasurable (fun r' ↦
        (-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (r - r'))
        (μHE[2].restrict (G.interface j)) := by
      have hsm : (fun r' ↦ (-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (r - r')) =
          fun r' ↦ ψ r' • ((-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹) • innerSL ℝ (r - r')) := by
        ext r' v; simp; ring
      rw [hsm]
      exact hψ.aestronglyMeasurable.smul
        ((continuousOn_grad_laplaceGreen3D G j hrnot).aestronglyMeasurable
          (G.isClosed_interface j).measurableSet)
    refine (hψ.norm.const_mul ((4 * Real.pi * δ ^ 2)⁻¹)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
    have hge := hδ r (mem_ball_self hδ0) r' hr'
    have hpos : 0 < ‖r - r'‖ := hδ0.trans_le hge
    calc ‖(-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (r - r')‖
      _ = |-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ψ r'| * ‖innerSL ℝ (r - r')‖ := norm_smul _ _
      _ ≤ ((4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ‖ψ r'‖) * ‖r - r'‖ := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), innerSL_apply_norm]; rfl
      _ = (4 * Real.pi * ‖r - r'‖ ^ 2)⁻¹ * ‖ψ r'‖ := by
          field_simp [Real.pi_ne_zero, hpos.ne']
      _ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * ‖ψ r'‖ := by
          refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hge 2) (by positivity)
  rw [ContinuousLinearMap.integral_apply hint (n i r)]
  refine setIntegral_congr_fun (G.isClosed_interface j).measurableSet fun r' _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, normalDerivLaplaceGreen3D_def,
    norm_sub_rev r' r]
  rw [← neg_sub r' r, inner_neg_left]; ring

/-- Off-diagonal convergence of directional derivatives of `singleLayerBIO` across `Γ_i`
(`i ≠ j`). -/
theorem tendsto_fderiv_singleLayerBIO_of_ne {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : IntegrableOn ψ (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface i) :
    Tendsto (fun y ↦ fderiv ℝ (singleLayerBIO G j ψ) y (n i r)) (𝓝 r)
      (𝓝 (adjointDoubleLayerBIO G n i j ψ r)) := by
  have hrnot : r ∉ G.interface j := Set.disjoint_left.mp (G.pairwise_disjoint_interface hij) hr
  obtain ⟨δ, hδ0, hδ⟩ := exists_ball_dist_le_of_notMem_interface G j hrnot
  rw [← fderiv_singleLayerBIO_of_ne_eq_adjointDoubleLayerBIO G n hij hψ hr]
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y r' ↦ normalDerivLaplaceGreen3D r' y (n i r) * ψ r'
  have hF_eq : ∀ y ∈ ball r δ,
      fderiv ℝ (singleLayerBIO G j ψ) y (n i r) = ∫ r' in G.interface j, F y r' ∂μHE[2] := by
    intro y hy
    have hynot : y ∉ G.interface j := fun hm ↦ by
      have := hδ y hy y hm; rw [sub_self, norm_zero] at this; linarith
    have hd := hasFDerivAt_singleLayerBIO_of_notMem G j hψ hynot
    have hint : Integrable (fun r' ↦
        (-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (y - r'))
        (μHE[2].restrict (G.interface j)) := by
      have hmeas : AEStronglyMeasurable (fun r' ↦
          (-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (y - r'))
          (μHE[2].restrict (G.interface j)) := by
        have hsm : (fun r' ↦ (-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (y - r')) =
            fun r' ↦ ψ r' • ((-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹) • innerSL ℝ (y - r')) := by
          ext r' v; simp; ring
        rw [hsm]
        exact hψ.aestronglyMeasurable.smul
          ((continuousOn_grad_laplaceGreen3D G j hynot).aestronglyMeasurable
            (G.isClosed_interface j).measurableSet)
      refine (hψ.norm.const_mul ((4 * Real.pi * δ ^ 2)⁻¹)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hge := hδ y hy r' hr'
      have hpos : 0 < ‖y - r'‖ := hδ0.trans_le hge
      calc ‖(-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r') • innerSL ℝ (y - r')‖
        _ = |-(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ψ r'| * ‖innerSL ℝ (y - r')‖ := norm_smul _ _
        _ ≤ ((4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ * ‖ψ r'‖) * ‖y - r'‖ := by
            rw [abs_mul, abs_neg, abs_of_pos (by positivity), innerSL_apply_norm]; rfl
        _ = (4 * Real.pi * ‖y - r'‖ ^ 2)⁻¹ * ‖ψ r'‖ := by
            field_simp [Real.pi_ne_zero, hpos.ne']
        _ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * ‖ψ r'‖ := by
            refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hge 2) (by positivity)
    rw [hd.fderiv, ContinuousLinearMap.integral_apply hint (n i r)]
    refine setIntegral_congr_fun (G.isClosed_interface j).measurableSet fun r' _ ↦ ?_
    simp only [F, smul_apply, smul_eq_mul, innerSL_apply_apply, normalDerivLaplaceGreen3D_def,
      norm_sub_rev r' y]
    rw [← neg_sub r' y, inner_neg_left]; ring
  have htend : Tendsto (fun y ↦ ∫ r' in G.interface j, F y r' ∂μHE[2]) (𝓝 r)
      (𝓝 (∫ r' in G.interface j, F r r' ∂μHE[2])) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun r' ↦ (4 * Real.pi * δ ^ 2)⁻¹ * ‖n i r‖ * ‖ψ r'‖) ?_ ?_
      ((hψ.norm.const_mul _)) ?_
    · refine Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ ?_
      have hcont : ContinuousOn (fun r' ↦ normalDerivLaplaceGreen3D r' y (n i r)) (G.interface j) :=
        fun r' hr' ↦ by
          have hne : r' - y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
            have := hδ y hy r' hr'; rw [h, sub_self, norm_zero] at this; linarith
          have hnum : ContinuousAt (fun z ↦ ⟪z - y, n i r⟫_ℝ) r' :=
            (continuousAt_id.sub continuousAt_const).inner continuousAt_const
          have hden : ContinuousAt (fun z ↦ 4 * Real.pi * ‖z - y‖ ^ 3) r' :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.pow 3)
          have hdiv : ContinuousAt (fun z ↦ ⟪z - y, n i r⟫_ℝ / (4 * Real.pi * ‖z - y‖ ^ 3)) r' :=
            hnum.div hden (mul_ne_zero (by positivity) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)))
          simpa only [normalDerivLaplaceGreen3D_def] using hdiv.continuousWithinAt
      exact (hcont.aestronglyMeasurable (G.isClosed_interface j).measurableSet).mul
        hψ.aestronglyMeasurable
    · refine Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ ?_
      filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hge := hδ y hy r' hr'
      have hpos : 0 < ‖y - r'‖ := hδ0.trans_le hge
      have hden_pos : 0 < 4 * Real.pi * ‖r' - y‖ ^ 3 := by
        rw [norm_sub_rev]; positivity
      rw [norm_mul, normalDerivLaplaceGreen3D_def, Real.norm_eq_abs, abs_div,
        abs_of_pos hden_pos, norm_sub_rev r' y]
      calc (|⟪r' - y, n i r⟫_ℝ| / (4 * Real.pi * ‖y - r'‖ ^ 3)) * ‖ψ r'‖
        _ ≤ ((‖y - r'‖ * ‖n i r‖) / (4 * Real.pi * ‖y - r'‖ ^ 3)) * ‖ψ r'‖ := by
            gcongr; rw [← norm_sub_rev r' y]; exact abs_real_inner_le_norm _ _
        _ = (4 * Real.pi * ‖y - r'‖ ^ 2)⁻¹ * ‖n i r‖ * ‖ψ r'‖ := by
            field_simp [Real.pi_ne_zero, hpos.ne']
        _ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * ‖n i r‖ * ‖ψ r'‖ := by gcongr
    · filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hne : r' - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hrnot (h.symm ▸ hr')
      have hcont : ContinuousAt (fun y ↦ F y r') r := by
        simp only [F, normalDerivLaplaceGreen3D_def]
        have hnum : ContinuousAt (fun y ↦ ⟪r' - y, n i r⟫_ℝ) r :=
          (continuousAt_const.sub continuousAt_id).inner continuousAt_const
        have hden : ContinuousAt (fun y ↦ 4 * Real.pi * ‖r' - y‖ ^ 3) r :=
          continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).norm.pow 3)
        exact (hnum.div hden (mul_ne_zero (by positivity)
          (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)))).mul continuousAt_const
      exact hcont.tendsto
  rw [hF_eq r (mem_ball_self hδ0)]
  exact htend.congr' (Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ (hF_eq y hy).symm)

private lemma hasFDerivAt_normalDerivLaplaceGreen3D {r r' v : EuclideanSpace ℝ (Fin 3)}
    (h : r ≠ r') :
    HasFDerivAt (fun y ↦ normalDerivLaplaceGreen3D y r' v)
      ((4 * Real.pi)⁻¹ •
        ((‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ v -
          (3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r'))) r := by
  have hne : r - r' ≠ 0 := sub_ne_zero.mpr h
  have hnorm : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsq : ‖r - r'‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  have hsub : HasFDerivAt (fun y ↦ y - r') (ContinuousLinearMap.id ℝ _) r :=
    (hasFDerivAt_id r).sub_const r'
  have hinn : HasFDerivAt (fun y ↦ ⟪y - r', v⟫_ℝ) (innerSL ℝ v) r := by
    have heq_fn : (fun y ↦ ⟪y - r', v⟫_ℝ) = fun y ↦ (innerSL ℝ v) (y - r') :=
      funext fun y ↦ real_inner_comm _ _
    rw [heq_fn]
    exact (((innerSL ℝ v).hasFDerivAt).comp r hsub).congr_fderiv (by ext w; simp)
  have hnormsq : HasFDerivAt (fun y ↦ ‖y - r'‖ ^ 2) ((2 : ℝ) • innerSL ℝ (r - r')) r := by
    have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ (r - r')) (r - r') :=
      (hasStrictFDerivAt_norm_sq (r - r')).hasFDerivAt
    refine (hs.comp r hsub).congr_fderiv ?_
    ext w
    simp [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1)) (‖r - r'‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hsq)
  have hcomp : HasFDerivAt (fun y ↦ (‖y - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ) * (‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1)) • ((2 : ℝ) • innerSL ℝ (r - r')))
      r := by
    refine ((hrpow.hasFDerivAt).comp r hnormsq).congr_fderiv ?_
    ext w; simp [smul_apply, smul_eq_mul]; ring
  have hpow3 : (‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖r - r'‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖r - r'‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  have hpow5 : (‖r - r'‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1) = (‖r - r'‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast ‖r - r'‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ) - 1) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  have hprod := (hinn.mul hcomp).const_mul (4 * Real.pi)⁻¹
  have heq : (fun y ↦ (4 * Real.pi)⁻¹ * (⟪y - r', v⟫_ℝ * (‖y - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)))) =
      fun y ↦ normalDerivLaplaceGreen3D y r' v := by
    ext y; rw [normalDerivLaplaceGreen3D_def]
    by_cases hy : ‖y - r'‖ = 0
    · simp [hy]
    · rw [← Real.rpow_natCast ‖y - r'‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      field_simp [Real.pi_ne_zero, hy]
  change HasFDerivAt
      (fun y ↦ (4 * Real.pi)⁻¹ * (⟪y - r', v⟫_ℝ * (‖y - r'‖ ^ 2) ^ (-(3 / 2 : ℝ)))) _ r at hprod
  rw [heq] at hprod
  refine hprod.congr_fderiv ?_
  ext w; simp only [hpow3, hpow5, smul_apply, smul_eq_mul, sub_apply, add_apply,
    innerSL_apply_apply, real_inner_comm v]
  ring

private lemma opNorm_dblDeriv_le {r r' v : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ0 : 0 < δ)
    (hge : δ ≤ ‖r - r'‖) :
    ‖(4 * Real.pi)⁻¹ •
      ((‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ v -
        (3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r'))‖ ≤
      (Real.pi * δ ^ 3)⁻¹ * ‖v‖ := by
  have hpos : 0 < ‖r - r'‖ := hδ0.trans_le hge
  have h1 : ‖(‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ v‖ ≤ (‖r - r'‖ ^ 3)⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
  have h2 : ‖(3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r')‖ ≤
      3 * (‖r - r'‖ ^ 3)⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    calc |3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5| * ‖r - r'‖
      _ ≤ (3 * (‖r - r'‖ * ‖v‖) / ‖r - r'‖ ^ 5) * ‖r - r'‖ := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (pow_pos hpos 5)]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
            (by positivity)) (norm_nonneg _)
      _ = 3 * (‖r - r'‖ ^ 3)⁻¹ * ‖v‖ := by field_simp [hpos.ne']
  calc ‖(4 * Real.pi)⁻¹ •
        ((‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ v -
          (3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r'))‖
    _ = (4 * Real.pi)⁻¹ * ‖(‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ v -
        (3 * ⟪r - r', v⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r')‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (4 * Real.pi)⁻¹ * ((‖r - r'‖ ^ 3)⁻¹ * ‖v‖ + 3 * (‖r - r'‖ ^ 3)⁻¹ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = (Real.pi * ‖r - r'‖ ^ 3)⁻¹ * ‖v‖ := by field_simp [Real.pi_ne_zero, hpos.ne']; ring
    _ ≤ (Real.pi * δ ^ 3)⁻¹ * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hge 3) (by positivity)

private lemma aEStronglyMeasurable_dblDeriv_integrand {N : ℕ} (G : NestedHeadGeometry N)
    (j : Fin N) (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hn : AEStronglyMeasurable n (μHE[2].restrict (G.interface j)))
    (hφ : AEStronglyMeasurable φ (μHE[2].restrict (G.interface j)))
    {y : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ r' ∈ G.interface j, δ ≤ ‖y - r'‖) :
    AEStronglyMeasurable (fun r' ↦ (φ r' / (4 * Real.pi)) •
      ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n r') -
        (3 * ⟪y - r', n r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r')))
      (μHE[2].restrict (G.interface j)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (G.interface j)
  have h1 : ContinuousOn (fun r' ↦ (‖y - r'‖ ^ 3)⁻¹ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (G.interface j) := fun r' hr' ↦ by
    have hpos : 0 < ‖y - r'‖ := hδ0.trans_le (hδ r' hr')
    exact (ContinuousAt.inv₀ ((continuousAt_const.sub continuousAt_id).norm.pow 3)
      (pow_ne_zero 3 hpos.ne')).continuousWithinAt
  have h2 : AEStronglyMeasurable (fun r' ↦ (‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n r')) μ :=
    (h1.aestronglyMeasurable (G.isClosed_interface j).measurableSet).smul
      (((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).continuous).comp_aestronglyMeasurable hn)
  have hcont_r : ContinuousOn (fun r' ↦ y - r') (G.interface j) :=
    continuousOn_const.sub continuousOn_id
  have hcont_p : ContinuousOn (fun r' ↦ (‖y - r'‖ ^ 5)⁻¹ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (G.interface j) := fun r' hr' ↦ by
    have hpos : 0 < ‖y - r'‖ := hδ0.trans_le (hδ r' hr')
    exact (ContinuousAt.inv₀ ((continuousAt_const.sub continuousAt_id).norm.pow 5)
      (pow_ne_zero 5 hpos.ne')).continuousWithinAt
  have hsc : AEStronglyMeasurable (fun r' ↦ 3 * ⟪y - r', n r'⟫_ℝ / ‖y - r'‖ ^ 5) μ := by
    simp_rw [div_eq_mul_inv]
    exact (aestronglyMeasurable_const.mul (continuous_inner.comp_aestronglyMeasurable
      ((hcont_r.aestronglyMeasurable (G.isClosed_interface j).measurableSet).prodMk hn))).mul
      (hcont_p.aestronglyMeasurable (G.isClosed_interface j).measurableSet)
  have h3 : AEStronglyMeasurable (fun r' ↦ (3 * ⟪y - r', n r'⟫_ℝ / ‖y - r'‖ ^ 5) •
      innerSL ℝ (y - r')) μ :=
    hsc.smul ((((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).continuous).continuousOn.comp hcont_r
      (mapsTo_univ _ _)).aestronglyMeasurable (G.isClosed_interface j).measurableSet)
  simp_rw [div_eq_mul_inv]
  exact (hφ.mul_const _).smul (h2.sub h3)

/-- Off-diagonal Fr\'echet differentiability of `doubleLayerBIO G n j φ` at any `r ∉ Γ_j`. -/
theorem hasFDerivAt_doubleLayerBIO_of_notMem {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hn : AEStronglyMeasurable (n j) (μHE[2].restrict (G.interface j)))
    (hφ : AEStronglyMeasurable φ (μHE[2].restrict (G.interface j)))
    (hbd : IntegrableOn (fun r' ↦ ‖n j r'‖ * ‖φ r'‖) (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ G.interface j) :
    HasFDerivAt (doubleLayerBIO G n j φ)
      (∫ r' in G.interface j, (φ r' / (4 * Real.pi)) •
        ((‖r - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
          (3 * ⟪r - r', n j r'⟫_ℝ / ‖r - r'‖ ^ 5) • innerSL ℝ (r - r')) ∂μHE[2]) r := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_ball_dist_le_of_notMem_interface G j hr
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (G.interface j)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y r' ↦ normalDerivLaplaceGreen3D y r' (n j r') * φ r'
  let F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y r' ↦ (φ r' / (4 * Real.pi)) •
      ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
        (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r'))
  have hF_meas : ∀ᶠ y in 𝓝 r, AEStronglyMeasurable (F y) μ := by
    refine Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ ?_
    have hcont1 : ContinuousOn (fun r' ↦ (4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ • (y - r'))
        (G.interface j) := fun r' hr' ↦ by
      have hge := hδ y hy r' hr'
      have hpos : 0 < ‖y - r'‖ := hδ0.trans_le hge
      exact ((ContinuousAt.inv₀ (continuousAt_const.mul ((continuousAt_const.sub
        continuousAt_id).norm.pow 3)) (mul_ne_zero (by positivity)
        (pow_ne_zero 3 hpos.ne'))).smul (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    have heq : F y = fun r' ↦ ⟪(4 * Real.pi * ‖y - r'‖ ^ 3)⁻¹ • (y - r'), n j r'⟫_ℝ * φ r' := by
      ext r'
      simp only [F, normalDerivLaplaceGreen3D_def, real_inner_smul_left, div_eq_inv_mul]
    rw [heq]
    exact ((continuous_inner.comp_aestronglyMeasurable
      (hcont1.aestronglyMeasurable (G.isClosed_interface j).measurableSet |>.prodMk hn))).mul hφ
  have hF_int : Integrable (F r) μ := by
    refine (hbd.const_mul (4 * Real.pi * δ ^ 2)⁻¹).mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
    have hge := hδ r (mem_ball_self hδ0) r' hr'
    have hpos : 0 < ‖r - r'‖ := hδ0.trans_le hge
    rw [norm_mul, normalDerivLaplaceGreen3D_def, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖r - r'‖ ^ 3)]
    calc (|⟪r - r', n j r'⟫_ℝ| / (4 * Real.pi * ‖r - r'‖ ^ 3)) * ‖φ r'‖
      _ ≤ ((‖r - r'‖ * ‖n j r'‖) / (4 * Real.pi * ‖r - r'‖ ^ 3)) * ‖φ r'‖ := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = (4 * Real.pi * ‖r - r'‖ ^ 2)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by
          field_simp [Real.pi_ne_zero, hpos.ne']
      _ ≤ (4 * Real.pi * δ ^ 2)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by gcongr
  have hF'_meas : AEStronglyMeasurable (F' r) μ :=
    aEStronglyMeasurable_dblDeriv_integrand G j (n j) φ hn hφ hδ0 (hδ r (mem_ball_self hδ0))
  have h_bound : ∀ᵐ r' ∂μ, ∀ y ∈ ball r δ,
      ‖F' y r'‖ ≤ (Real.pi * δ ^ 3)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr' y hy
    have hge := hδ y hy r' hr'
    have hsm : F' y r' = φ r' • ((4 * Real.pi)⁻¹ •
        ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
          (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r'))) := by
      ext w; simp [F', div_eq_mul_inv, smul_eq_mul]; ring
    rw [hsm, norm_smul]
    calc ‖φ r'‖ * _ ≤ ‖φ r'‖ * ((Real.pi * δ ^ 3)⁻¹ * ‖n j r'‖) :=
          mul_le_mul_of_nonneg_left (opNorm_dblDeriv_le hδ0 hge) (norm_nonneg _)
      _ = (Real.pi * δ ^ 3)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by ring
  have h_diff : ∀ᵐ r' ∂μ, ∀ y ∈ ball r δ, HasFDerivAt (F · r') (F' y r') y := by
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr' y hy
    have hne : y ≠ r' := fun h ↦ by
      have := hδ y hy r' hr'; rw [h, sub_self, norm_zero] at this; linarith
    refine ((hasFDerivAt_normalDerivLaplaceGreen3D hne).mul_const (φ r')).congr_fderiv ?_
    ext w; simp [F', div_eq_mul_inv, smul_eq_mul]; ring
  rw [show doubleLayerBIO G n j φ = fun x ↦ ∫ r', F x r' ∂μ from
    funext fun x ↦ doubleLayerBIO_eq_integral G n j φ x]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds r hδ0) hF_meas hF_int
    hF'_meas h_bound (hbd.const_mul _) h_diff

/-- Off-diagonal convergence of directional derivatives of `doubleLayerBIO` at `r ∉ Γ_j`. -/
theorem tendsto_fderiv_doubleLayerBIO_of_notMem {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hn : AEStronglyMeasurable (n j) (μHE[2].restrict (G.interface j)))
    (hφ : AEStronglyMeasurable φ (μHE[2].restrict (G.interface j)))
    (hbd : IntegrableOn (fun r' ↦ ‖n j r'‖ * ‖φ r'‖) (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∉ G.interface j) (v : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun y ↦ fderiv ℝ (doubleLayerBIO G n j φ) y v) (𝓝 r)
      (𝓝 (fderiv ℝ (doubleLayerBIO G n j φ) r v)) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_ball_dist_le_of_notMem_interface G j hr
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (G.interface j)
  let F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y r' ↦ (φ r' / (4 * Real.pi)) •
      ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
        (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r'))
  have hint_F' : ∀ y ∈ ball r δ, Integrable (F' y) μ := fun y hy ↦ by
    have hmeas := aEStronglyMeasurable_dblDeriv_integrand G j (n j) φ hn hφ hδ0 (hδ y hy)
    refine (hbd.const_mul (Real.pi * δ ^ 3)⁻¹).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
    have hsm : F' y r' = φ r' • ((4 * Real.pi)⁻¹ •
        ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
          (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r'))) := by
      ext w; simp [F', div_eq_mul_inv, smul_eq_mul]; ring
    rw [hsm, norm_smul]
    calc ‖φ r'‖ * _ ≤ ‖φ r'‖ * ((Real.pi * δ ^ 3)⁻¹ * ‖n j r'‖) :=
          mul_le_mul_of_nonneg_left (opNorm_dblDeriv_le hδ0 (hδ y hy r' hr')) (norm_nonneg _)
      _ = (Real.pi * δ ^ 3)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by ring
  have hval_eq : ∀ y ∈ ball r δ,
      fderiv ℝ (doubleLayerBIO G n j φ) y v = ∫ r', F' y r' v ∂μ := fun y hy ↦ by
    have hynot : y ∉ G.interface j := fun hm ↦ by
      have := hδ y hy y hm; rw [sub_self, norm_zero] at this; linarith
    rw [(hasFDerivAt_doubleLayerBIO_of_notMem G n j hn hφ hbd hynot).fderiv,
      ContinuousLinearMap.integral_apply (hint_F' y hy) v]
  have htend : Tendsto (fun y ↦ ∫ r', F' y r' v ∂μ) (𝓝 r) (𝓝 (∫ r', F' r r' v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun r' ↦ (Real.pi * δ ^ 3)⁻¹ * ‖v‖ * (‖n j r'‖ * ‖φ r'‖)) ?_ ?_
      (hbd.const_mul _) ?_
    · exact Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦
        (hint_F' y hy).aestronglyMeasurable.apply_continuousLinearMap v
    · refine Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ ?_
      filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hsm : F' y r' = φ r' • ((4 * Real.pi)⁻¹ •
          ((‖y - r'‖ ^ 3)⁻¹ • innerSL ℝ (n j r') -
            (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) • innerSL ℝ (y - r'))) := by
        ext w; simp [F', div_eq_mul_inv, smul_eq_mul]; ring
      calc ‖F' y r' v‖ ≤ ‖F' y r'‖ * ‖v‖ := (F' y r').le_opNorm v
        _ ≤ ((Real.pi * δ ^ 3)⁻¹ * (‖n j r'‖ * ‖φ r'‖)) * ‖v‖ := by
            gcongr; rw [hsm, norm_smul]
            calc ‖φ r'‖ * _ ≤ ‖φ r'‖ * ((Real.pi * δ ^ 3)⁻¹ * ‖n j r'‖) :=
                  mul_le_mul_of_nonneg_left (opNorm_dblDeriv_le hδ0 (hδ y hy r' hr'))
                    (norm_nonneg _)
              _ = (Real.pi * δ ^ 3)⁻¹ * (‖n j r'‖ * ‖φ r'‖) := by ring
        _ = (Real.pi * δ ^ 3)⁻¹ * ‖v‖ * (‖n j r'‖ * ‖φ r'‖) := by ring
    · filter_upwards [ae_restrict_mem (G.isClosed_interface j).measurableSet] with r' hr'
      have hne : r - r' ≠ 0 := sub_ne_zero.mpr fun h ↦ hr (h ▸ hr')
      have hnorm : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hcont1 : ContinuousAt (fun y ↦ (‖y - r'‖ ^ 3)⁻¹ * ⟪n j r', v⟫_ℝ) r :=
        ((ContinuousAt.inv₀ ((continuousAt_id.sub continuousAt_const).norm.pow 3)
          (pow_ne_zero 3 hnorm))).mul continuousAt_const
      have hcont2 : ContinuousAt
          (fun y ↦ (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) * ⟪y - r', v⟫_ℝ) r := by
        have h1 : ContinuousAt (fun y ↦ 3 * ⟪y - r', n j r'⟫_ℝ) r :=
          continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inner continuousAt_const)
        have h2 : ContinuousAt (fun y ↦ ‖y - r'‖ ^ 5) r :=
          (continuousAt_id.sub continuousAt_const).norm.pow 5
        have h3 : ContinuousAt (fun y ↦ ⟪y - r', v⟫_ℝ) r :=
          (continuousAt_id.sub continuousAt_const).inner continuousAt_const
        exact (h1.div h2 (pow_ne_zero 5 hnorm)).mul h3
      have hcont : ContinuousAt (fun y ↦ (φ r' / (4 * Real.pi)) *
          ((‖y - r'‖ ^ 3)⁻¹ * ⟪n j r', v⟫_ℝ -
            (3 * ⟪y - r', n j r'⟫_ℝ / ‖y - r'‖ ^ 5) * ⟪y - r', v⟫_ℝ)) r :=
        continuousAt_const.mul (hcont1.sub hcont2)
      have hcont' : ContinuousAt (fun y ↦ F' y r' v) r := by
        simpa only [F', smul_apply, smul_eq_mul, sub_apply, innerSL_apply_apply] using hcont
      exact hcont'.tendsto
  rw [hval_eq r (mem_ball_self hδ0)]
  exact htend.congr' (Eventually.mono (ball_mem_nhds r hδ0) fun y hy ↦ (hval_eq y hy).symm)

/-- For `i ≠ j` and `r ∈ G.interface i`, `hypersingularBIO G n i j φ r` equals the smooth
off-diagonal Fr\'echet derivative `fderiv ℝ (doubleLayerBIO G n j φ) r (n i r)`. -/
theorem hypersingularBIO_eq_fderiv_of_ne {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hn : AEStronglyMeasurable (n j) (μHE[2].restrict (G.interface j)))
    (hφ : AEStronglyMeasurable φ (μHE[2].restrict (G.interface j)))
    (hbd : IntegrableOn (fun r' ↦ ‖n j r'‖ * ‖φ r'‖) (G.interface j) μHE[2])
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface i) :
    hypersingularBIO G n i j φ r = fderiv ℝ (doubleLayerBIO G n j φ) r (n i r) := by
  have := G.nhdsWithin_compartment_neBot_of_mem_interface hr
  have hrnot : r ∉ G.interface j := Set.disjoint_left.mp (G.pairwise_disjoint_interface hij) hr
  rw [hypersingularBIO_def]
  exact (Filter.Tendsto.mono_left
    (tendsto_fderiv_doubleLayerBIO_of_notMem G n j hn hφ hbd hrnot (n i r))
    nhdsWithin_le_nhds).limUnder_eq

end Papers.arxiv_2211_01967

end
