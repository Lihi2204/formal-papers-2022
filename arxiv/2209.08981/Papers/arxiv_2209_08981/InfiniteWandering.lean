/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunhua Sun, Anjian Xu, "Characterizations
   of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc",
   arXiv:2209.08981 (arXiv:2209.08981v2), https://arxiv.org/abs/2209.08981v2, DOI:
   https://doi.org/10.1007/s11425-022-2011-6. Original paper copyright (c) 2022 Shunhua Sun,
   Anjian Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InvariantSubspace.Universal
public import Papers.arxiv_2209_08981.WanderingCharacterization

/-!
# Infinite-Dimensional Wandering Subspaces and Boundary Fiber Isometries

Formalizes Section 3 (Proposition 3.1, Definitions 3.2–3.3, Propositions 3.4–3.5, and Theorem 3.6)
of Shunhua Sun and Anjian Xu, *Characterizations of functions in wandering subspaces of the Bergman
Shift via the Hardy space of the Bidisc* (`arXiv:2209.08981v2`,
`main.tex`), together with an intended-domain witness triple of
infinite-wandering invariant subspaces of `Papers.arxiv_2209_08981.bergmanCompression`, under
standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2209_08981`:

* `boundaryOrbitCrossLp_hilbertBasis`,
  `ae_tsum_sliceOrbit_mul_star_hilbertBasis`,
  `ae_forall_tsum_sliceOrbit_mul_star_hilbertBasis`:
  Proposition 3.1 establishing almost-everywhere boundary cross-series orthonormality along any
  countably indexed orthonormal basis of `bergmanCompression.wanderingSubmodule M`.
* `orbitLift`, `wanderingOrbitSubspace`,
  `orbitLiftEquiv`, `pointwiseOrbitVec`,
  `ae_inner_pointwiseOrbitVec_of_mem_wanderingSubspace`,
  `ae_orthonormal_pointwiseOrbitVec_hilbertBasis`:
  Definition 3.2 embedding wandering subspaces globally into $\ell^2(\mathbb{N}, H^2(\mathbb{T}))$
  and pointwise almost everywhere into $\ell^2(\mathbb{N}, \mathbb{C})$.
* `wanderingBasisTransfer`, `pointwiseFiberSubspace`,
  `pointwiseFiberBasis`, `pointwiseWanderingOp`,
  `ae_pointwiseWanderingOp_spec`:
  Definitions 3.3 and Proposition 3.4 constructing the global isometric transfer between wandering
  orbit models and the pointwise almost-everywhere boundary fiber isometry $T_w$.
* `exists_unitary_intertwining_orbitLift`,
  `exists_unitary_intertwining_pointwiseFiber_ae`:
  Proposition 3.5 intertwining arbitrary unitaries $U : \mathcal{W}_{\mathcal{N}} \xrightarrow{\sim}
  \mathcal{W}_{\mathcal{M}}$ with unitaries $V$ on the global $\ell^2(\mathbb{N}, H^2(\mathbb{T}))$
  orbit spaces and pointwise almost-everywhere fibers.
* `wanderingBasisTransfer_comp`, `ae_pointwiseWanderingOp_comp`,
  `exists_witness_infinite_wandering_triple`:
  Theorem 3.6 cocycle composition law for nested invariant subspaces
  $\mathcal{N} \subseteq \mathcal{L} \subseteq \mathcal{M}$ and a concrete strictly nested triple
  in `SymmetricBidiskSpace` with infinite-dimensional wandering subspaces.

## Source correspondence

In `main.tex`:
* Proposition 3.1 (`lines 260–279`): `boundaryOrbitCrossLp_hilbertBasis`,
  `ae_tsum_sliceOrbit_mul_star_hilbertBasis`,
  `ae_forall_tsum_sliceOrbit_mul_star_hilbertBasis`.
* Definition 3.2 (`lines 280–284`): `orbitLift`,
  `wanderingOrbitSubspace`, `orbitLiftEquiv`,
  `pointwiseOrbitVec`,
  `ae_inner_pointwiseOrbitVec_of_mem_wanderingSubspace`.
* Definition 3.3 & Proposition 3.4 (`lines 285–294`): `wanderingBasisTransfer`,
  `pointwiseFiberSubspace`, `pointwiseWanderingOp`,
  `ae_pointwiseWanderingOp_spec`.
* Proposition 3.5 (`lines 295–304`): `exists_unitary_intertwining_orbitLift`,
  `exists_unitary_intertwining_pointwiseFiber_ae`.
* Theorem 3.6 (`lines 307–319`): `wanderingBasisTransfer_comp`,
  `ae_pointwiseWanderingOp_comp`,
  `exists_witness_infinite_wandering_triple`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus Metric Set Submodule TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2209_08981

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Section 1: Proposition 3.1 (Boundary Cross-Series Orthonormality) -/

section Proposition31

/-- Along any `ℕ`-indexed orthonormal basis `b` of the wandering subspace of a
`bergmanCompression`-invariant subspace `M`, the $L^1(\mathbb{T})$ cross-series
`boundaryOrbitCrossLp (b k) (b k')` equals the constant `1` when `k = k'` and `0` when
`k ≠ k'`. -/
theorem boundaryOrbitCrossLp_hilbertBasis {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (k k' : ℕ) :
    boundaryOrbitCrossLp (b k : SymmetricBidiskSpace) (b k' : SymmetricBidiskSpace) =
      Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure
        (if k = k' then (1 : ℂ) else 0) := by
  have hconst : ∀ q ∈ bergmanCompression.wanderingSubmodule M, HasConstBoundaryOrbitSq q :=
    fun q hq ↦ hasConstBoundaryOrbitSq_of_mem_wanderingSubspace hinv hq
  have hlp := boundaryOrbitCrossLp_eq_const_of_forall_hasConstBoundaryOrbitSq hconst
    (b k).2 (b k').2
  have hon : ⟪(b k' : SymmetricBidiskSpace), (b k : SymmetricBidiskSpace)⟫_ℂ =
      if k = k' then (1 : ℂ) else 0 := by
    change ⟪b k', b k⟫_ℂ = _
    rw [orthonormal_iff_ite.mp b.orthonormal k' k]
    by_cases h : k = k' <;> simp [h, eq_comm]
  rwa [hon] at hlp

/-- Pointwise almost-everywhere cross-series orthonormality along a Hilbert basis `b` of
`bergmanCompression.wanderingSubmodule M`. -/
theorem ae_tsum_sliceOrbit_mul_star_hilbertBasis {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (k k' : ℕ) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Summable (fun j : ℕ ↦
        ((sliceOrbit (b k : SymmetricBidiskSpace) j :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w *
          star (((sliceOrbit (b k' : SymmetricBidiskSpace) j :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w)) ∧
      (∑' j : ℕ,
        ((sliceOrbit (b k : SymmetricBidiskSpace) j :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w *
          star (((sliceOrbit (b k' : SymmetricBidiskSpace) j :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w)) =
        if k = k' then (1 : ℂ) else 0 := by
  have hconst : ∀ q ∈ bergmanCompression.wanderingSubmodule M, HasConstBoundaryOrbitSq q :=
    fun q hq ↦ hasConstBoundaryOrbitSq_of_mem_wanderingSubspace hinv hq
  have hae := ae_tsum_sliceOrbit_mul_star_eq_inner_of_forall_hasConstBoundaryOrbitSq hconst
    (b k).2 (b k').2
  have hon : ⟪(b k' : SymmetricBidiskSpace), (b k : SymmetricBidiskSpace)⟫_ℂ =
      if k = k' then (1 : ℂ) else 0 := by
    change ⟪b k', b k⟫_ℂ = _
    rw [orthonormal_iff_ite.mp b.orthonormal k' k]
    by_cases h : k = k' <;> simp [h, eq_comm]
  rwa [hon] at hae

/-- Simultaneous almost-everywhere cross-series orthonormality for all basis indices `k, k' : ℕ`. -/
theorem ae_forall_tsum_sliceOrbit_mul_star_hilbertBasis {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      ∀ k k' : ℕ,
        Summable (fun j : ℕ ↦
          ((sliceOrbit (b k : SymmetricBidiskSpace) j :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w *
            star (((sliceOrbit (b k' : SymmetricBidiskSpace) j :
              Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w)) ∧
        (∑' j : ℕ,
          ((sliceOrbit (b k : SymmetricBidiskSpace) j :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w *
            star (((sliceOrbit (b k' : SymmetricBidiskSpace) j :
              Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w)) =
          if k = k' then (1 : ℂ) else 0 := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro k'
  exact ae_tsum_sliceOrbit_mul_star_hilbertBasis hinv b k k'

end Proposition31

/-! ### Section 2: Definition 3.2 (Orbit Lift $L$ and Pointwise Boundary Vectors $L_w$) -/

section OrbitLiftAndPointwise

/-- Global orbit lift $L : \mathcal{H} \to \ell^2(\mathbb{N}, H^2(\mathbb{T}))$ sending `q` to
`j ↦ sliceOrbit q j`. -/
def orbitLift : SymmetricBidiskSpace →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 :=
  bidiskToLpHardy.toLinearIsometry.comp rudinSubspace.subtypeₗᵢ

/-- Definitional expansion of `orbitLift`. -/
theorem orbitLift_def :
    orbitLift = bidiskToLpHardy.toLinearIsometry.comp rudinSubspace.subtypeₗᵢ := by
  rfl

@[simp]
theorem orbitLift_apply (q : SymmetricBidiskSpace) (j : ℕ) :
    orbitLift q j = sliceOrbit q j := by
  rw [orbitLift_def]
  change bidiskToLpHardy (q : PolydiskHardySpace (Fin 2)) j = sliceOrbit q j
  exact (sliceOrbit_eq_bidiskToLpHardy q j).symm

/-- Image of the wandering subspace `bergmanCompression.wanderingSubmodule M` inside
`lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2` under `orbitLift`. -/
def wanderingOrbitSubspace (M : Submodule ℂ SymmetricBidiskSpace) :
    Submodule ℂ (lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2) :=
  (bergmanCompression.wanderingSubmodule M).map orbitLift.toLinearMap

/-- Definitional expansion of `wanderingOrbitSubspace`. -/
theorem wanderingOrbitSubspace_def (M : Submodule ℂ SymmetricBidiskSpace) :
    wanderingOrbitSubspace M =
      (bergmanCompression.wanderingSubmodule M).map orbitLift.toLinearMap := by
  rfl

/-- Whenever `M` is closed in `SymmetricBidiskSpace`, `wanderingOrbitSubspace M` is closed in
`lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2`. -/
theorem isClosed_wanderingOrbitSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (hM : IsClosed (M : Set SymmetricBidiskSpace)) :
    IsClosed (wanderingOrbitSubspace M : Set (lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2)) := by
  rw [wanderingOrbitSubspace_def, Submodule.map_coe]
  exact orbitLift.isometry.isClosedEmbedding.isClosedMap _
    (bergmanCompression.isClosed_wanderingSubmodule hM)

/-- Complete Hilbert space structure on `wanderingOrbitSubspace M` when `M` is closed. -/
theorem completeSpace_wanderingOrbitSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (hM : IsClosed (M : Set SymmetricBidiskSpace)) :
    CompleteSpace ↥(wanderingOrbitSubspace M) :=
  (isClosed_wanderingOrbitSubspace hM).completeSpace_coe

/-- Linear isometric equivalence between `bergmanCompression.wanderingSubmodule M` and its orbit
model `wanderingOrbitSubspace M`. -/
def orbitLiftEquiv (M : Submodule ℂ SymmetricBidiskSpace) :
    ↥(bergmanCompression.wanderingSubmodule M) ≃ₗᵢ[ℂ] ↥(wanderingOrbitSubspace M) :=
  let f : ↥(bergmanCompression.wanderingSubmodule M) →ₗᵢ[ℂ] ↥(wanderingOrbitSubspace M) :=
    { toLinearMap :=
        (orbitLift.comp (bergmanCompression.wanderingSubmodule M).subtypeₗᵢ).toLinearMap.codRestrict
          (wanderingOrbitSubspace M) fun q ↦ by
            rw [wanderingOrbitSubspace_def]; exact ⟨q.1, q.2, rfl⟩
      norm_map' q := orbitLift.norm_map (q : SymmetricBidiskSpace) }
  { toLinearEquiv :=
      LinearEquiv.ofBijective f.toLinearMap
        ⟨f.injective, fun y ↦ by
          obtain ⟨q, hq, hqe⟩ := (wanderingOrbitSubspace_def M ▸ y.2 :
            (y : lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2) ∈
              (bergmanCompression.wanderingSubmodule M).map orbitLift.toLinearMap)
          exact ⟨⟨q, hq⟩, Subtype.ext hqe⟩⟩
    norm_map' q := f.norm_map q }

@[simp]
theorem coe_orbitLiftEquiv (M : Submodule ℂ SymmetricBidiskSpace)
    (q : ↥(bergmanCompression.wanderingSubmodule M)) :
    (orbitLiftEquiv M q : lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2) =
      orbitLift (q : SymmetricBidiskSpace) := by
  rfl

private lemma memℓp_sliceOrbit_of_summable_norm_sq {q : SymmetricBidiskSpace} {w : UnitAddCircle}
    (hw : Summable (fun j : ℕ ↦
      ‖((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w‖ ^ 2)) :
    Memℓp (fun j : ℕ ↦ ((sliceOrbit q j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) 2 := by
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hw

/-- Almost everywhere on `UnitAddCircle`, the boundary orbit sequence `j ↦ sliceOrbit q j w`
belongs to `ℓ²(ℕ, ℂ)`. -/
theorem ae_memℓp_sliceOrbit (q : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Memℓp (fun j : ℕ ↦
        ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          UnitAddCircle → ℂ) w) 2 :=
  (ae_summable_sliceOrbit_norm_sq q).mono fun _ hw ↦ memℓp_sliceOrbit_of_summable_norm_sq hw

/-- Pointwise boundary orbit vector $L_w q \in \ell^2(\mathbb{N}, \mathbb{C})$ (returning `0` on
the null set where `Memℓp` fails). -/
def pointwiseOrbitVec (q : SymmetricBidiskSpace) (w : UnitAddCircle) : lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  exact if h : Memℓp (fun j : ℕ ↦
      ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        UnitAddCircle → ℂ) w) 2
  then ⟨fun j : ℕ ↦
    ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w, h⟩
  else 0

/-- Definitional expansion of `pointwiseOrbitVec`. -/
theorem pointwiseOrbitVec_def (q : SymmetricBidiskSpace) (w : UnitAddCircle) :
    pointwiseOrbitVec q w =
      let := Classical.propDecidable
      if h : Memℓp (fun j : ℕ ↦
          ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
            UnitAddCircle → ℂ) w) 2
      then ⟨fun j : ℕ ↦
        ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w, h⟩
      else 0 := by
  classical
  rfl

/-- Almost everywhere on `UnitAddCircle`, the `j`-th coordinate of `pointwiseOrbitVec q w` equals
`sliceOrbit q j w`. -/
theorem ae_pointwiseOrbitVec_apply (q : SymmetricBidiskSpace) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      ∀ j : ℕ, pointwiseOrbitVec q w j =
        ((sliceOrbit q j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) w := by
  filter_upwards [ae_memℓp_sliceOrbit q] with w hw j
  rw [pointwiseOrbitVec_def, dite_eq_left hw]

private lemma inner_pointwiseOrbitVec_eq_tsum (q₁ q₂ : SymmetricBidiskSpace) {w : UnitAddCircle}
    (h₁ : Memℓp (fun j : ℕ ↦ ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) 2)
    (h₂ : Memℓp (fun j : ℕ ↦ ((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) 2) :
    ⟪pointwiseOrbitVec q₂ w, pointwiseOrbitVec q₁ w⟫_ℂ =
      ∑' j : ℕ, ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w *
        star (((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  have hq₁ : pointwiseOrbitVec q₁ w j =
      ((sliceOrbit q₁ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w := by
    rw [pointwiseOrbitVec_def, dite_eq_left h₁]
  have hq₂ : pointwiseOrbitVec q₂ w j =
      ((sliceOrbit q₂ j : Lp ℂ 2 μT) : UnitAddCircle → ℂ) w := by
    rw [pointwiseOrbitVec_def, dite_eq_left h₂]
  rw [hq₁, hq₂]
  simp only [RCLike.inner_apply, Complex.star_def]

/-- Almost everywhere on `UnitAddCircle`, `⟪pointwiseOrbitVec q₂ w, pointwiseOrbitVec q₁ w⟫_ℂ =
⟪q₂, q₁⟫_ℂ` for any two vectors `q₁, q₂ ∈ bergmanCompression.wanderingSubmodule M`. -/
theorem ae_inner_pointwiseOrbitVec_of_mem_wanderingSubspace
    {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    {q₁ q₂ : SymmetricBidiskSpace}
    (hq₁ : q₁ ∈ bergmanCompression.wanderingSubmodule M)
    (hq₂ : q₂ ∈ bergmanCompression.wanderingSubmodule M) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      ⟪pointwiseOrbitVec q₂ w, pointwiseOrbitVec q₁ w⟫_ℂ = ⟪q₂, q₁⟫_ℂ := by
  have hconst : ∀ q ∈ bergmanCompression.wanderingSubmodule M, HasConstBoundaryOrbitSq q :=
    fun q hq ↦ hasConstBoundaryOrbitSq_of_mem_wanderingSubspace hinv hq
  filter_upwards [ae_memℓp_sliceOrbit q₁, ae_memℓp_sliceOrbit q₂,
    ae_tsum_sliceOrbit_mul_star_eq_inner_of_forall_hasConstBoundaryOrbitSq hconst hq₁ hq₂] with
    w h₁ h₂ ⟨_, hsum⟩
  rw [inner_pointwiseOrbitVec_eq_tsum q₁ q₂ h₁ h₂, hsum]

/-- Orthogonal vectors in `bergmanCompression.wanderingSubmodule M` map to pointwise orthogonal
vectors in `ℓ²(ℕ, ℂ)` almost everywhere on `UnitAddCircle`. -/
theorem ae_inner_pointwiseOrbitVec_eq_zero_of_inner_eq_zero
    {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    {q₁ q₂ : SymmetricBidiskSpace}
    (hq₁ : q₁ ∈ bergmanCompression.wanderingSubmodule M)
    (hq₂ : q₂ ∈ bergmanCompression.wanderingSubmodule M)
    (horth : ⟪q₂, q₁⟫_ℂ = 0) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      ⟪pointwiseOrbitVec q₂ w, pointwiseOrbitVec q₁ w⟫_ℂ = 0 :=
  (ae_inner_pointwiseOrbitVec_of_mem_wanderingSubspace hinv hq₁ hq₂).mono fun _ hw ↦
    hw.trans horth

/-- Almost everywhere on `UnitAddCircle`, `k ↦ pointwiseOrbitVec (b k) w` is an orthonormal
family in `ℓ²(ℕ, ℂ)`. -/
theorem ae_orthonormal_pointwiseOrbitVec_hilbertBasis
    {M : Submodule ℂ SymmetricBidiskSpace}
    (hinv : M.map bergmanCompression.toLinearMap ≤ M)
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w) := by
  have hae_mem : ∀ᵐ w ∂μT, ∀ k : ℕ,
      Memℓp (fun j : ℕ ↦ ((sliceOrbit (b k : SymmetricBidiskSpace) j : Lp ℂ 2 μT) :
        UnitAddCircle → ℂ) w) 2 :=
    ae_all_iff.mpr fun k ↦ ae_memℓp_sliceOrbit (b k : SymmetricBidiskSpace)
  filter_upwards [hae_mem, ae_forall_tsum_sliceOrbit_mul_star_hilbertBasis hinv b] with w hmem hsum
  rw [orthonormal_iff_ite]
  intro k' k
  rw [inner_pointwiseOrbitVec_eq_tsum (b k : SymmetricBidiskSpace) (b k' : SymmetricBidiskSpace)
    (hmem k) (hmem k'), (hsum k k').2]
  by_cases h : k' = k <;> simp [h, eq_comm]

end OrbitLiftAndPointwise

/-! ### Section 3: Definition 3.3 and Proposition 3.4 (Transfer Operator $T_w$) -/

section WanderingTransfer

/-- Global isometric transfer operator $T : \mathcal{L}(\mathcal{W}_N) \xrightarrow{\sim}
\mathcal{L}(\mathcal{W}_M)$ mapping `orbitLift (bN k)` to `orbitLift (bM k)`. -/
def wanderingBasisTransfer {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    ↥(wanderingOrbitSubspace N) ≃ₗᵢ[ℂ] ↥(wanderingOrbitSubspace M) :=
  (orbitLiftEquiv N).symm.trans (bN.repr.trans (bM.repr.symm.trans (orbitLiftEquiv M)))

/-- Definitional expansion of `wanderingBasisTransfer`. -/
theorem wanderingBasisTransfer_def {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    wanderingBasisTransfer bN bM =
      (orbitLiftEquiv N).symm.trans (bN.repr.trans (bM.repr.symm.trans (orbitLiftEquiv M))) := by
  rfl

/-- `wanderingBasisTransfer bN bM` sends `orbitLiftEquiv N (bN k)` to `orbitLiftEquiv M (bM k)`. -/
@[simp]
theorem wanderingBasisTransfer_apply_basis {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (k : ℕ) :
    wanderingBasisTransfer bN bM (orbitLiftEquiv N (bN k)) = orbitLiftEquiv M (bM k) := by
  rw [wanderingBasisTransfer_def]
  simp [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]

/-- `wanderingBasisTransfer bN bM` is an isometry. -/
theorem isometry_wanderingBasisTransfer {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    Isometry (wanderingBasisTransfer bN bM) :=
  (wanderingBasisTransfer bN bM).isometry

/-- Closed span inside `ℓ²(ℕ, ℂ)` of the pointwise boundary orbit vectors
`k ↦ pointwiseOrbitVec (b k) w` at `w : UnitAddCircle`. -/
def pointwiseFiberSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (w : UnitAddCircle) : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w)
    ).topologicalClosure

/-- Definitional expansion of `pointwiseFiberSubspace`. -/
theorem pointwiseFiberSubspace_def {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle) :
    pointwiseFiberSubspace b w =
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w)
        ).topologicalClosure := by
  rfl

/-- `pointwiseFiberSubspace b w` is norm-closed in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isClosed_pointwiseFiberSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle) :
    IsClosed (pointwiseFiberSubspace b w : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  Submodule.isClosed_topologicalClosure _

/-- Complete Hilbert space structure on `pointwiseFiberSubspace b w`. -/
theorem completeSpace_pointwiseFiberSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle) :
    CompleteSpace ↥(pointwiseFiberSubspace b w) :=
  (isClosed_pointwiseFiberSubspace b w).completeSpace_coe

/-- Every `pointwiseOrbitVec (b k) w` belongs to `pointwiseFiberSubspace b w`. -/
theorem pointwiseOrbitVec_mem_pointwiseFiberSubspace {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (w : UnitAddCircle) (k : ℕ) :
    pointwiseOrbitVec (b k : SymmetricBidiskSpace) w ∈ pointwiseFiberSubspace b w :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma orthonormal_pointwiseFiberVec {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle)
    (hb : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w)) :
    Orthonormal ℂ (fun k : ℕ ↦
      (⟨pointwiseOrbitVec (b k : SymmetricBidiskSpace) w,
        pointwiseOrbitVec_mem_pointwiseFiberSubspace b w k⟩ : ↥(pointwiseFiberSubspace b w))) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  change ⟪pointwiseOrbitVec (b k₁ : SymmetricBidiskSpace) w,
    pointwiseOrbitVec (b k₂ : SymmetricBidiskSpace) w⟫_ℂ = _
  exact orthonormal_iff_ite.mp hb k₁ k₂

private lemma top_le_closure_span_pointwiseFiberVec {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle) :
    (⊤ : Submodule ℂ ↥(pointwiseFiberSubspace b w)) ≤
      (Submodule.span ℂ (Set.range fun k : ℕ ↦
        (⟨pointwiseOrbitVec (b k : SymmetricBidiskSpace) w,
          pointwiseOrbitVec_mem_pointwiseFiberSubspace b w k⟩ :
          ↥(pointwiseFiberSubspace b w)))).topologicalClosure := by
  rintro ⟨x, hx⟩ _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hx_cl : x ∈ closure (Submodule.span ℂ (Set.range fun k : ℕ ↦
      pointwiseOrbitVec (b k : SymmetricBidiskSpace) w) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
  have hu_in : ∃ y ∈ Submodule.span ℂ (Set.range fun k : ℕ ↦
      (⟨pointwiseOrbitVec (b k : SymmetricBidiskSpace) w,
        pointwiseOrbitVec_mem_pointwiseFiberSubspace b w k⟩ : ↥(pointwiseFiberSubspace b w))),
      (y : lp (fun _ : ℕ ↦ ℂ) 2) = u := by
    refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, rfl⟩
      (fun x₁ x₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by simp [h₁, h₂]⟩)
      (fun c x _ ⟨y, hy, h⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by simp [h]⟩) hu
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨pointwiseOrbitVec (b k : SymmetricBidiskSpace) w,
      pointwiseOrbitVec_mem_pointwiseFiberSubspace b w k⟩,
      Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hu_in
  exact ⟨y, hy, hdist⟩

/-- Whenever `k ↦ pointwiseOrbitVec (b k) w` is orthonormal, it forms a Hilbert basis of
`pointwiseFiberSubspace b w`. -/
def pointwiseFiberBasis {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle)
    (hb : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w)) :
    HilbertBasis ℕ ℂ ↥(pointwiseFiberSubspace b w) :=
  let : CompleteSpace ↥(pointwiseFiberSubspace b w) := completeSpace_pointwiseFiberSubspace b w
  HilbertBasis.mk (orthonormal_pointwiseFiberVec b w hb)
    (top_le_closure_span_pointwiseFiberVec b w)

@[simp]
theorem coe_pointwiseFiberBasis {M : Submodule ℂ SymmetricBidiskSpace}
    (b : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) (w : UnitAddCircle)
    (hb : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (b k : SymmetricBidiskSpace) w)) (k : ℕ) :
    (pointwiseFiberBasis b w hb k : lp (fun _ : ℕ ↦ ℂ) 2) =
      pointwiseOrbitVec (b k : SymmetricBidiskSpace) w := by
  let : CompleteSpace ↥(pointwiseFiberSubspace b w) := completeSpace_pointwiseFiberSubspace b w
  unfold pointwiseFiberBasis
  change (HilbertBasis.mk (orthonormal_pointwiseFiberVec b w hb)
    (top_le_closure_span_pointwiseFiberVec b w) k : ↥(pointwiseFiberSubspace b w)).1 = _
  rw [HilbertBasis.coe_mk]

/-- Pointwise boundary transfer operator $T_w : \ell^2(\mathbb{N}, \mathbb{C}) \to
\ell^2(\mathbb{N}, \mathbb{C})$ mapping `pointwiseOrbitVec (bN k) w` to
`pointwiseOrbitVec (bM k) w` isometrically on `pointwiseFiberSubspace bN w` and `0` on its
orthogonal complement (and `0` outside the full-measure orthonormal set). -/
def pointwiseWanderingOp {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (w : UnitAddCircle) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  let : CompleteSpace ↥(pointwiseFiberSubspace bN w) := completeSpace_pointwiseFiberSubspace bN w
  exact if h : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w) ∧
      Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (bM k : SymmetricBidiskSpace) w)
  then
    let iso : ↥(pointwiseFiberSubspace bN w) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bM w) :=
      (pointwiseFiberBasis bN w h.1).repr.trans (pointwiseFiberBasis bM w h.2).repr.symm
    (pointwiseFiberSubspace bM w).subtypeL.comp
      (iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (pointwiseFiberSubspace bN w).orthogonalProjectionOnto)
  else 0

private lemma pointwiseWanderingOp_of_orthonormal {M N : Submodule ℂ SymmetricBidiskSpace}
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    {w : UnitAddCircle}
    (hN : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w))
    (hM : Orthonormal ℂ (fun k : ℕ ↦ pointwiseOrbitVec (bM k : SymmetricBidiskSpace) w)) :
    let _ : CompleteSpace ↥(pointwiseFiberSubspace bN w) :=
      completeSpace_pointwiseFiberSubspace bN w
    let iso : ↥(pointwiseFiberSubspace bN w) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bM w) :=
      (pointwiseFiberBasis bN w hN).repr.trans (pointwiseFiberBasis bM w hM).repr.symm
    pointwiseWanderingOp bN bM w =
      (pointwiseFiberSubspace bM w).subtypeL.comp
        (iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (pointwiseFiberSubspace bN w).orthogonalProjectionOnto) := by
  classical
  dsimp only [pointwiseWanderingOp]
  rw [dite_eq_left ⟨hN, hM⟩]

/-- **Boundary fiber isometry**: almost everywhere on `UnitAddCircle`,
`pointwiseWanderingOp bN bM w` maps every `pointwiseOrbitVec (bN k) w` to
`pointwiseOrbitVec (bM k) w`, maps `pointwiseFiberSubspace bN w` into
`pointwiseFiberSubspace bM w`, and acts isometrically on `pointwiseFiberSubspace bN w`. -/
theorem ae_pointwiseWanderingOp_spec {M N : Submodule ℂ SymmetricBidiskSpace}
    (hM_inv : M.map bergmanCompression.toLinearMap ≤ M)
    (hN_inv : N.map bergmanCompression.toLinearMap ≤ N)
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      (∀ k : ℕ, pointwiseWanderingOp bN bM w (pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w) =
        pointwiseOrbitVec (bM k : SymmetricBidiskSpace) w) ∧
      (∀ x ∈ pointwiseFiberSubspace bN w,
        pointwiseWanderingOp bN bM w x ∈ pointwiseFiberSubspace bM w ∧
          ‖pointwiseWanderingOp bN bM w x‖ = ‖x‖) := by
  filter_upwards [ae_orthonormal_pointwiseOrbitVec_hilbertBasis hN_inv bN,
    ae_orthonormal_pointwiseOrbitVec_hilbertBasis hM_inv bM] with w hN hM
  let : CompleteSpace ↥(pointwiseFiberSubspace bN w) := completeSpace_pointwiseFiberSubspace bN w
  let iso : ↥(pointwiseFiberSubspace bN w) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bM w) :=
    (pointwiseFiberBasis bN w hN).repr.trans (pointwiseFiberBasis bM w hM).repr.symm
  have hop : pointwiseWanderingOp bN bM w =
      (pointwiseFiberSubspace bM w).subtypeL.comp
        (iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (pointwiseFiberSubspace bN w).orthogonalProjectionOnto) :=
    pointwiseWanderingOp_of_orthonormal bN bM hN hM
  refine ⟨fun k ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    have hproj : (pointwiseFiberSubspace bN w).orthogonalProjectionOnto
        (pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w) = pointwiseFiberBasis bN w hN k := by
      apply Subtype.ext
      change ((pointwiseFiberSubspace bN w).starProjection
        (pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w)) =
        (pointwiseFiberBasis bN w hN k : lp (fun _ : ℕ ↦ ℂ) 2)
      rw [coe_pointwiseFiberBasis, Submodule.starProjection_eq_self_iff.mpr
        (pointwiseOrbitVec_mem_pointwiseFiberSubspace bN w k)]
    rw [hproj]
    have hiso : iso (pointwiseFiberBasis bN w hN k) = pointwiseFiberBasis bM w hM k := by
      simp [iso, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
    rw [show iso.toContinuousLinearEquiv.toContinuousLinearMap (pointwiseFiberBasis bN w hN k) =
      iso (pointwiseFiberBasis bN w hN k) from rfl, hiso, coe_pointwiseFiberBasis]
  · rw [hop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    refine ⟨Submodule.coe_mem _, ?_⟩
    rw [Submodule.norm_coe]
    have hiso_norm : ‖iso ((pointwiseFiberSubspace bN w).orthogonalProjectionOnto x)‖ =
        ‖(pointwiseFiberSubspace bN w).orthogonalProjectionOnto x‖ := iso.norm_map _
    change ‖iso ((pointwiseFiberSubspace bN w).orthogonalProjectionOnto x)‖ = ‖x‖
    rw [hiso_norm, ← Submodule.norm_coe]
    change ‖(pointwiseFiberSubspace bN w).starProjection x‖ = ‖x‖
    rw [Submodule.starProjection_eq_self_iff.mpr hx]

end WanderingTransfer

/-! ### Section 4: Proposition 3.5 (Unitary Intertwining) -/

section Proposition35

/-- **Global $\ell^2(\mathbb{N}, H^2(\mathbb{T}))$ unitary intertwining**: for any
unitary operator `U : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ]
↥(bergmanCompression.wanderingSubmodule M)`, there exists a unitary operator
`V : ↥(wanderingOrbitSubspace N) ≃ₗᵢ[ℂ] ↥(wanderingOrbitSubspace M)` satisfying
`orbitLiftEquiv M (U q) = V (orbitLiftEquiv N q)` for all `q`. -/
theorem exists_unitary_intertwining_orbitLift {M N : Submodule ℂ SymmetricBidiskSpace}
    (U : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ]
      ↥(bergmanCompression.wanderingSubmodule M)) :
    ∃ V : ↥(wanderingOrbitSubspace N) ≃ₗᵢ[ℂ] ↥(wanderingOrbitSubspace M),
      ∀ q : ↥(bergmanCompression.wanderingSubmodule N),
        orbitLiftEquiv M (U q) = V (orbitLiftEquiv N q) := by
  refine ⟨(orbitLiftEquiv N).symm.trans (U.trans (orbitLiftEquiv M)), fun q ↦ ?_⟩
  simp

/-- **Pointwise boundary fiber unitary intertwining**: for any `bergmanCompression`-invariant
subspaces `M, N`, orthonormal bases `bN, bM`, and unitary operator
`U : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ] ↥(bergmanCompression.wanderingSubmodule M)`,
at almost every `w : UnitAddCircle` there exist fiber isometric equivalences `L_N`, `L_M`, and
`V` intertwining `U`. -/
theorem exists_unitary_intertwining_pointwiseFiber_ae {M N : Submodule ℂ SymmetricBidiskSpace}
    (hM_inv : M.map bergmanCompression.toLinearMap ≤ M)
    (hN_inv : N.map bergmanCompression.toLinearMap ≤ N)
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (U : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ]
      ↥(bergmanCompression.wanderingSubmodule M)) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      ∃ (L_N : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ]
          ↥(pointwiseFiberSubspace bN w))
        (L_M : ↥(bergmanCompression.wanderingSubmodule M) ≃ₗᵢ[ℂ]
          ↥(pointwiseFiberSubspace bM w))
        (V : ↥(pointwiseFiberSubspace bN w) ≃ₗᵢ[ℂ]
          ↥(pointwiseFiberSubspace bM w)),
        (∀ k : ℕ, (L_N (bN k) : lp (fun _ : ℕ ↦ ℂ) 2) =
          pointwiseOrbitVec (bN k : SymmetricBidiskSpace) w) ∧
        (∀ k : ℕ, (L_M (bM k) : lp (fun _ : ℕ ↦ ℂ) 2) =
          pointwiseOrbitVec (bM k : SymmetricBidiskSpace) w) ∧
        ∀ q : ↥(bergmanCompression.wanderingSubmodule N), L_M (U q) = V (L_N q) := by
  filter_upwards [ae_orthonormal_pointwiseOrbitVec_hilbertBasis hN_inv bN,
    ae_orthonormal_pointwiseOrbitVec_hilbertBasis hM_inv bM] with w hN hM
  let L_N : ↥(bergmanCompression.wanderingSubmodule N) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bN w) :=
    bN.repr.trans (pointwiseFiberBasis bN w hN).repr.symm
  let L_M : ↥(bergmanCompression.wanderingSubmodule M) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bM w) :=
    bM.repr.trans (pointwiseFiberBasis bM w hM).repr.symm
  let V : ↥(pointwiseFiberSubspace bN w) ≃ₗᵢ[ℂ] ↥(pointwiseFiberSubspace bM w) :=
    L_N.symm.trans (U.trans L_M)
  refine ⟨L_N, L_M, V, fun k ↦ ?_, fun k ↦ ?_, fun q ↦ ?_⟩
  · simp [L_N, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  · simp [L_M, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  · simp [V]

end Proposition35

/-! ### Section 5: Theorem 3.6 and Concrete Infinite-Wandering Triple Witness -/

section Theorem36

/-- **Global transfer composition**: for any three wandering-subspace bases `bM`, `bL`, `bN`,
`wanderingBasisTransfer bM bN = (wanderingBasisTransfer bM bL).trans
(wanderingBasisTransfer bL bN)`. -/
theorem wanderingBasisTransfer_comp {M L N : Submodule ℂ SymmetricBidiskSpace}
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (bL : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule L))
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N)) :
    wanderingBasisTransfer bM bN =
      (wanderingBasisTransfer bM bL).trans (wanderingBasisTransfer bL bN) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  simp only [wanderingBasisTransfer_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **Pointwise boundary cocycle decomposition**: for `bergmanCompression`-invariant subspaces `M`,
`L`, `N` with bases `bM`, `bL`, `bN`, almost everywhere on `UnitAddCircle`,
$T_w^{(M, N)} = T_w^{(L, N)} \circ T_w^{(M, L)}$. -/
theorem ae_pointwiseWanderingOp_comp {M L N : Submodule ℂ SymmetricBidiskSpace}
    (hM_inv : M.map bergmanCompression.toLinearMap ≤ M)
    (hL_inv : L.map bergmanCompression.toLinearMap ≤ L)
    (hN_inv : N.map bergmanCompression.toLinearMap ≤ N)
    (bM : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M))
    (bL : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule L))
    (bN : HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N)) :
    ∀ᵐ w ∂(AddCircle.haarAddCircle (T := 1)),
      pointwiseWanderingOp bM bN w =
        (pointwiseWanderingOp bL bN w).comp (pointwiseWanderingOp bM bL w) := by
  filter_upwards [ae_orthonormal_pointwiseOrbitVec_hilbertBasis hM_inv bM,
    ae_orthonormal_pointwiseOrbitVec_hilbertBasis hL_inv bL,
    ae_orthonormal_pointwiseOrbitVec_hilbertBasis hN_inv bN] with w hM hL hN
  let : CompleteSpace ↥(pointwiseFiberSubspace bM w) :=
    completeSpace_pointwiseFiberSubspace bM w
  let : CompleteSpace ↥(pointwiseFiberSubspace bL w) :=
    completeSpace_pointwiseFiberSubspace bL w
  let : CompleteSpace ↥(pointwiseFiberSubspace bN w) :=
    completeSpace_pointwiseFiberSubspace bN w
  rw [pointwiseWanderingOp_of_orthonormal bM bN hM hN,
    pointwiseWanderingOp_of_orthonormal bL bN hL hN,
    pointwiseWanderingOp_of_orthonormal bM bL hM hL]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.trans_apply]
  have hproj : (pointwiseFiberSubspace bL w).orthogonalProjectionOnto
      ((pointwiseFiberBasis bL w hL).repr.symm
        ((pointwiseFiberBasis bM w hM).repr
          ((pointwiseFiberSubspace bM w).orthogonalProjectionOnto x)) :
        lp (fun _ : ℕ ↦ ℂ) 2) =
      (pointwiseFiberBasis bL w hL).repr.symm
        ((pointwiseFiberBasis bM w hM).repr
          ((pointwiseFiberSubspace bM w).orthogonalProjectionOnto x)) := by
    apply Subtype.ext
    change (pointwiseFiberSubspace bL w).starProjection _ = _
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)]
  rw [hproj, LinearIsometryEquiv.apply_symm_apply]

/-- **Intended-domain joint non-vacuity witness**: there exist closed
`bergmanCompression`-invariant subspaces `N < L < M` of `SymmetricBidiskSpace`, each with
infinite-dimensional wandering subspace and each admitting an `ℕ`-indexed orthonormal Hilbert
basis. -/
theorem exists_witness_infinite_wandering_triple :
    ∃ M L N : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (M : Set SymmetricBidiskSpace) ∧
        IsClosed (L : Set SymmetricBidiskSpace) ∧
        IsClosed (N : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        L.map bergmanCompression.toLinearMap ≤ L ∧
        N.map bergmanCompression.toLinearMap ≤ N ∧
        N < L ∧ L < M ∧
        ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule M) ∧
        ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule L) ∧
        ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule N) ∧
        Nonempty (HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule M)) ∧
        Nonempty (HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule L)) ∧
        Nonempty (HilbertBasis ℕ ℂ ↥(bergmanCompression.wanderingSubmodule N)) := by
  obtain ⟨Mc, hMc⟩ := exists_infinite_wandering_chain_bergmanCompression
  rcases hMc 0 with ⟨hM_closed, hM_inv, hLM, hM_inf⟩
  rcases hMc 1 with ⟨hL_closed, hL_inv, hNL, hL_inf⟩
  rcases hMc 2 with ⟨hN_closed, hN_inv, -, hN_inf⟩
  have hcomplete : ∀ {K : Submodule ℂ SymmetricBidiskSpace},
      IsClosed (K : Set SymmetricBidiskSpace) →
        CompleteSpace ↥(bergmanCompression.wanderingSubmodule K) := fun hK ↦
    (bergmanCompression.isClosed_wanderingSubmodule hK).completeSpace_coe
  have hsep : ∀ K : Submodule ℂ SymmetricBidiskSpace,
      SeparableSpace ↥(bergmanCompression.wanderingSubmodule K) := fun K ↦
    inferInstance
  let : CompleteSpace ↥(bergmanCompression.wanderingSubmodule (Mc 0)) := hcomplete hM_closed
  let : CompleteSpace ↥(bergmanCompression.wanderingSubmodule (Mc 1)) := hcomplete hL_closed
  let : CompleteSpace ↥(bergmanCompression.wanderingSubmodule (Mc 2)) := hcomplete hN_closed
  let : SeparableSpace ↥(bergmanCompression.wanderingSubmodule (Mc 0)) := hsep (Mc 0)
  let : SeparableSpace ↥(bergmanCompression.wanderingSubmodule (Mc 1)) := hsep (Mc 1)
  let : SeparableSpace ↥(bergmanCompression.wanderingSubmodule (Mc 2)) := hsep (Mc 2)
  exact ⟨Mc 0, Mc 1, Mc 2, hM_closed, hL_closed, hN_closed, hM_inv, hL_inv, hN_inv, hNL, hLM,
    hM_inf, hL_inf, hN_inf,
    ContinuousLinearMap.exists_hilbertBasis_nat _ hM_inf,
    ContinuousLinearMap.exists_hilbertBasis_nat _ hL_inf,
    ContinuousLinearMap.exists_hilbertBasis_nat _ hN_inf⟩

end Theorem36

end Papers.arxiv_2209_08981
