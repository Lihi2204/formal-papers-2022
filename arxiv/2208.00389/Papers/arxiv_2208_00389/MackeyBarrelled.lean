module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Polar
public import Papers.arxiv_2208_00389.Metrizability

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Mackey Topology, Normability, and Barrelledness of $\tau_F$

This module formalizes the final part of Section 5 of Kumar and Jindal (Definition 5.14 through
Corollary 5.19): the bipolar characterization of the Mackey topology (Definition 5.14), the core
Mackey-topology properties (Proposition 5.15(i)--(iii)), the normability criterion for countable
extended locally convex spaces (Theorem 5.16), barrelledness of $\tau_F$ for extended Banach spaces
(Theorem 5.18), and Mackeyness of $\tau_F$ for extended Banach spaces (Corollary 5.19), together
with infinite-dimensional extended Banach witnesses on $c_0$.

## Main declarations

- `ExtendedLocallyConvex.isMackeyDisk_dualPairing_iff`,
  `ExtendedLocallyConvex.hasBasis_nhds_zero_mackeyTopology_bipolar`: Definition 5.14, bridging
  the paper's bipolar-closed weak-$*$ compact neighborhood
  basis with `LinearMap.mackeyTopology` for `(topDualPairing 𝕜 X).flip`.
- `ExtendedLocallyConvex.mackeyTopology_isCompatible`,
  `ExtendedLocallyConvex.mackeyTopology_le_of_dual_eq`,
  `ExtendedLocallyConvex.eq_mackeyTopology_of_firstCountable`,
  `ExtendedLocallyConvex.isVonNBounded_mackeyTopology_iff`: Proposition 5.15(i)--(iii).
- `ExtendedLocallyConvex.flcTopology_eq_seminorm_of_dual_eq`: Theorem 5.16, generalized to any
  seminorm without requiring Hausdorffness.
- `ExtendedLocallyConvex.barrelledSpace_flc_of_complete`: Theorem 5.18.
- `ExtendedLocallyConvex.eq_mackeyTopology_of_barrelledSpace`,
  `ExtendedLocallyConvex.mackeySpace_flc_of_complete`: Corollary 5.19.
- `ExtendedLocallyConvex.example512Norm_completeSpace`,
  `ExtendedLocallyConvex.example512Norm_one_flc_barrelled_and_mackey`,
  `ExtendedLocallyConvex.example512Topology_normability_witness`: non-vacuity checks on $c_0$.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 5, Definition 5.14: `isMackeyDisk_dualPairing_iff`,
  `hasBasis_nhds_zero_mackeyTopology_bipolar`.
- Section 5, Proposition 5.15: `mackeyTopology_isCompatible`,
  `mackeyTopology_le_of_dual_eq`, `eq_mackeyTopology_of_firstCountable`,
  `isVonNBounded_mackeyTopology_iff`.
- Section 5, Theorem 5.16:
  `flcTopology_eq_seminorm_of_dual_eq`.
- Section 5, Definition 5.17: Mathlib's `BarrelledSpace` and `IsBarrel` (with Bourbaki's barrel
  characterization `barrelledSpace_iff_forall_isBarrel_mem_nhds`).
- Section 5, Theorem 5.18: `barrelledSpace_flc_of_complete`.
- Section 5, Corollary 5.19:
  `eq_mackeyTopology_of_barrelledSpace`, `mackeySpace_flc_of_complete`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section MackeyBridge

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- For the canonical pairing between `X` and `StrongDual 𝕜 X`, a subset `A ⊆ StrongDual 𝕜 X` is
a Mackey disk (contains `0`, `𝕜`-balanced, `ℝ`-convex, weak-$*$ compact) if and only if `A` is
weak-$*$ compact and satisfies `(A_∘)^∘ = A`. -/
theorem isMackeyDisk_dualPairing_iff {A : Set (StrongDual 𝕜 X)} :
    (topDualPairing 𝕜 X).flip.IsMackeyDisk A ↔
      IsCompact (StrongDual.toWeakDual '' A) ∧
        (topDualPairing 𝕜 X).flip.polar ((topDualPairing 𝕜 X).polar A) = A := by
  let B := (topDualPairing 𝕜 X).flip
  have htoW : Continuous
      (fun f : WeakBilin B.flip ↦ StrongDual.toWeakDual ((toWeakBilin B.flip).symm f)) :=
    WeakDual.continuous_of_continuous_eval fun x ↦ WeakBilin.eval_continuous B.flip x
  have hfromW : Continuous
      (fun f : WeakDual 𝕜 X ↦ toWeakBilin B.flip f.toStrongDual) :=
    WeakBilin.continuous_of_continuous_eval B.flip fun x ↦ WeakDual.eval_continuous x
  constructor
  · intro hA
    refine ⟨?_, Subset.antisymm (fun f hf ↦ ?_) ((topDualPairing 𝕜 X).subset_bipolar A)⟩
    · have himg : (fun f : WeakBilin B.flip ↦
          StrongDual.toWeakDual ((toWeakBilin B.flip).symm f)) '' (toWeakBilin B.flip '' A) =
          StrongDual.toWeakDual '' A := by
        rw [image_image]; rfl
      rw [← himg]
      exact hA.isCompact.image htoW
    · obtain ⟨g, hgA, hg⟩ := hA.exists_mem_forall_apply_eq (φ := f.toLinearMap) fun x hx ↦
        hf x ((B.mackeySeminorm_le_iff hA).mp hx)
      have hfg : f = g := ContinuousLinearMap.ext fun x ↦ hg x
      exact hfg ▸ hgA
  · rintro ⟨hcomp, hbip⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hbip]
      exact (topDualPairing 𝕜 X).flip.zero_mem_polar _
    · rw [← hbip]
      exact (LinearMap.polar_AbsConvex _).1
    · rw [← hbip]
      exact (LinearMap.polar_AbsConvex _).2.lift ℝ
    · have himg : (fun f : WeakDual 𝕜 X ↦ toWeakBilin B.flip f.toStrongDual) ''
          (StrongDual.toWeakDual '' A) = toWeakBilin B.flip '' A := by
        rw [image_image]; rfl
      rw [← himg]
      exact hcomp.image hfromW

/-- The family of polars `{A_∘ : A ⊆ X* weak-* compact and (A_∘)^∘ = A}` forms a neighborhood
basis of `0` for the Mackey topology `((topDualPairing 𝕜 X).flip).mackeyTopology` on `X`. -/
theorem hasBasis_nhds_zero_mackeyTopology_bipolar :
    (@nhds X ((topDualPairing 𝕜 X).flip).mackeyTopology 0).HasBasis
      (fun A : Set (StrongDual 𝕜 X) ↦
        IsCompact (StrongDual.toWeakDual '' A) ∧
          (topDualPairing 𝕜 X).flip.polar ((topDualPairing 𝕜 X).polar A) = A)
      (fun A ↦ (topDualPairing 𝕜 X).polar A) := by
  let B := (topDualPairing 𝕜 X).flip
  have hws : @WithSeminorms 𝕜 X _ _ _ _ (mackeySeminormFamily B) B.mackeyTopology :=
    @WithSeminorms.mk 𝕜 X _ _ _ _ (mackeySeminormFamily B) B.mackeyTopology B.mackeyTopology_def
  have hbas : (@nhds X B.mackeyTopology 0).HasBasis
      (fun sr : Finset {K : Set (StrongDual 𝕜 X) // B.IsMackeyDisk K} × ℝ ↦ 0 < sr.2)
      (fun sr ↦ (sr.1.sup (mackeySeminormFamily B)).ball 0 sr.2) := by
    let _ : TopologicalSpace X := B.mackeyTopology
    exact hws.hasBasis_zero_ball
  refine hbas.to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ hr
    obtain ⟨K₀, hK₀, hsub⟩ := B.exists_isMackeyDisk_superset_finset s
    let c : 𝕜 := ((2 / r : ℝ) : 𝕜)
    let A : Set (StrongDual 𝕜 X) := c • K₀
    have hA_disk : B.IsMackeyDisk A := hK₀.smul c
    refine ⟨A, isMackeyDisk_dualPairing_iff.mp hA_disk, fun x hxA ↦ ?_⟩
    rw [Seminorm.mem_ball_zero]
    have hsup_le_fam : s.sup (mackeySeminormFamily B) ≤ B.mackeySeminorm K₀ hK₀ :=
      Finset.sup_le fun J hJ z ↦ by
        rw [mackeySeminormFamily_apply, B.mackeySeminorm_le_iff J.2]
        intro f hfJ
        exact B.norm_apply_le_mackeySeminorm hK₀ z (hsub J hJ hfJ)
    have hsup_le : (s.sup (mackeySeminormFamily B)) x ≤ B.mackeySeminorm K₀ hK₀ x :=
      hsup_le_fam x
    have hK₀_le : B.mackeySeminorm K₀ hK₀ x ≤ r / 2 := by
      rw [B.mackeySeminorm_le_iff hK₀]
      intro f hfK₀
      have hcf_mem : c • f ∈ A := smul_mem_smul_set hfK₀
      have hbd : ‖(c • f) x‖ ≤ 1 := hxA _ hcf_mem
      have hc_pos : 0 < 2 / r := by positivity
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos] at hbd
      have hle_div : ‖f x‖ ≤ 1 / (2 / r) := (le_div_iff₀' hc_pos).mpr hbd
      calc ‖B x f‖ = ‖f x‖ := rfl
        _ ≤ 1 / (2 / r) := hle_div
        _ = r / 2 := by rw [one_div, inv_div]
    exact (hsup_le.trans hK₀_le).trans_lt (half_lt_self hr)
  · intro A hA
    have hA_disk : B.IsMackeyDisk A := isMackeyDisk_dualPairing_iff.mpr hA
    refine ⟨({⟨A, hA_disk⟩}, 1), one_pos, fun x hx ↦ ?_⟩
    rw [Seminorm.mem_ball_zero, Finset.sup_singleton, mackeySeminormFamily_apply] at hx
    intro f hfA
    exact (B.norm_apply_le_mackeySeminorm hA_disk x hfA).trans hx.le

end MackeyBridge

section Proposition515

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

private lemma isVonNBounded_iff_forall_clm_isBounded
    (τ : TopologicalSpace X) (hadd : @IsTopologicalAddGroup X τ _)
    (hsmul : @ContinuousSMul 𝕜 X _ _ τ) (hlc : @LocallyConvexSpace ℝ X _ _ _ _ τ) (A : Set X) :
    @IsVonNBounded 𝕜 X _ _ _ τ A ↔
      ∀ ψ : X →ₗ[𝕜] 𝕜, @Continuous X 𝕜 τ _ ψ → IsBounded (ψ '' A) := by
  let _ : TopologicalSpace X := τ
  have _ : IsTopologicalAddGroup X := hadd
  have _ : ContinuousSMul 𝕜 X := hsmul
  have _ : LocallyConvexSpace ℝ X := hlc
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
  exact ⟨fun h ψ hψ ↦ h ⟨ψ, hψ⟩, fun h ψ ↦ h ψ.toLinearMap ψ.continuous⟩

/-- On any topological vector space `(X, τ)`, the Mackey topology
`((topDualPairing 𝕜 X).flip).mackeyTopology` is a locally convex topology with the exact same
continuous linear functionals as `τ`. -/
theorem mackeyTopology_isCompatible [t : TopologicalSpace X] :
    IsLocallyConvexTopology 𝕜 X ((topDualPairing 𝕜 X).flip).mackeyTopology ∧
      ∀ φ : X →ₗ[𝕜] 𝕜,
        @Continuous X 𝕜 ((topDualPairing 𝕜 X).flip).mackeyTopology _ φ ↔ Continuous φ := by
  have hcompat := ((topDualPairing 𝕜 X).flip).isCompatibleTopology_mackeyTopology
  refine ⟨⟨hcompat.isTopologicalAddGroup, hcompat.continuousSMul, hcompat.locallyConvexSpace⟩, ?_⟩
  intro φ
  rw [hcompat.continuous_iff φ]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact (funext hψ : (φ : X → 𝕜) = ψ) ▸ ψ.continuous
  · intro hφ
    exact ⟨{ toLinearMap := φ, cont := hφ }, fun _ ↦ rfl⟩

/-- The Mackey topology is the finest locally convex topology on `X` preserving all `τ`-continuous
linear functionals (in Mathlib's `TopologicalSpace` order, `mackeyTopology ≤ σ` for every
compatible `σ`). -/
theorem mackeyTopology_le_of_dual_eq {σ : TopologicalSpace X} [t : TopologicalSpace X]
    (hσ : IsLocallyConvexTopology 𝕜 X σ)
    (hdual : ∀ φ : X →ₗ[𝕜] 𝕜, @Continuous X 𝕜 σ _ φ ↔ @Continuous X 𝕜 t _ φ) :
    ((@topDualPairing 𝕜 X _ _ _ _ _ t _).flip).mackeyTopology ≤ σ := by
  have hcompat : ∀ φ : X →ₗ[𝕜] 𝕜,
      @Continuous X 𝕜 σ _ φ ↔
        ∃ ψ : @StrongDual 𝕜 _ _ X t _ _,
          ∀ x : X, φ x = (@topDualPairing 𝕜 X _ _ _ _ _ t _).flip x ψ :=
    fun φ ↦ (hdual φ).trans ⟨fun h ↦ ⟨⟨φ, h⟩, fun _ ↦ rfl⟩,
      fun ⟨ψ, hψ⟩ ↦ (funext hψ : (φ : X → 𝕜) = ψ) ▸ ψ.continuous⟩
  let B := (@topDualPairing 𝕜 X _ _ _ _ _ t _).flip
  exact (B.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin
    hσ.1 hσ.2.1 hσ.2.2).mp hcompat |>.1

/-- A locally convex space `(X, τ)` and its Mackey topology `(X, τ_M)` have the exact same von
Neumann bounded subsets. -/
theorem isVonNBounded_mackeyTopology_iff [t : TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] (A : Set X) :
    IsVonNBounded 𝕜 A ↔
      @IsVonNBounded 𝕜 X _ _ _ ((topDualPairing 𝕜 X).flip).mackeyTopology A := by
  have hm := mackeyTopology_isCompatible (𝕜 := 𝕜) (X := X)
  let B := (topDualPairing 𝕜 X).flip
  rw [isVonNBounded_iff_forall_clm_isBounded t inferInstance inferInstance inferInstance A,
    isVonNBounded_iff_forall_clm_isBounded B.mackeyTopology hm.1.1 hm.1.2.1 hm.1.2.2 A]
  exact forall_congr' fun ψ ↦ imp_congr_left (hm.2 ψ).symm

/-- Every first-countable (in particular, every metrizable) locally convex space `(X, τ)`
coincides with its Mackey topology `τ = τ_M`. -/
theorem eq_mackeyTopology_of_firstCountable [t : TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X]
    [FirstCountableTopology X] :
    t = ((topDualPairing 𝕜 X).flip).mackeyTopology := by
  let B := (topDualPairing 𝕜 X).flip
  have hle : B.mackeyTopology ≤ t :=
    mackeyTopology_le_of_dual_eq ⟨inferInstance, inferInstance, inferInstance⟩
      fun _ ↦ Iff.rfl
  refine le_antisymm ?_ hle
  rw [← @continuous_id_iff_le X t B.mackeyTopology]
  have _ : BornologicalSpace 𝕜 X := FirstCountableTopology.instBornologicalSpace
  exact BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex
    (toMackeySpace B).toLinearMap fun S hS ↦ by
      change @IsVonNBounded 𝕜 X _ _ _ B.mackeyTopology ((id : X → X) '' S)
      rw [image_id]
      exact (isVonNBounded_mackeyTopology_iff S).mp hS

end Proposition515

section NormabilityTheorem516

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

private lemma isLocallyConvexTopology_ofSeminorm (q : Seminorm 𝕜 X) :
    IsLocallyConvexTopology 𝕜 X (ExtendedSeminorm.ofSeminorm q).topology :=
  ⟨(ExtendedSeminorm.ofSeminorm q).isTopologicalAddGroup,
    ExtendedSeminorm.continuousSMul_ofSeminorm q,
    ExtendedSeminorm.locallyConvexSpace_ofSeminorm q⟩

private lemma topology_le_of_firstCountable_dual_eq
    (t : TopologicalSpace X) (hadd : @IsTopologicalAddGroup X t _)
    (hsmul : @ContinuousSMul 𝕜 X _ _ t) (hlc : @LocallyConvexSpace ℝ X _ _ _ _ t)
    (hfc : @FirstCountableTopology X t)
    {σ : TopologicalSpace X} (hσ : IsLocallyConvexTopology 𝕜 X σ)
    (hdual : ∀ f : X →ₗ[𝕜] 𝕜, @Continuous X 𝕜 t _ f ↔ @Continuous X 𝕜 σ _ f) :
    t ≤ σ :=
  (@eq_mackeyTopology_of_firstCountable 𝕜 X _ _ _ _ _ t hadd hsmul hlc hfc).trans_le
    (mackeyTopology_le_of_dual_eq (t := t) hσ fun f ↦ (hdual f).symm)

private lemma topology_ofSeminorm_le_of_dual_eq (q : Seminorm 𝕜 X) {σ : TopologicalSpace X}
    (hσ : IsLocallyConvexTopology 𝕜 X σ)
    (hdual : ∀ f : X →ₗ[𝕜] 𝕜,
      @Continuous X 𝕜 (ExtendedSeminorm.ofSeminorm q).topology _ f ↔ @Continuous X 𝕜 σ _ f) :
    (ExtendedSeminorm.ofSeminorm q).topology ≤ σ := by
  have hadd_q : @IsTopologicalAddGroup X (ExtendedSeminorm.ofSeminorm q).topology _ :=
    (ExtendedSeminorm.ofSeminorm q).isTopologicalAddGroup
  have hsmul_q : @ContinuousSMul 𝕜 X _ _ (ExtendedSeminorm.ofSeminorm q).topology :=
    ExtendedSeminorm.continuousSMul_ofSeminorm q
  have hlc_q : @LocallyConvexSpace ℝ X _ _ _ _ (ExtendedSeminorm.ofSeminorm q).topology :=
    ExtendedSeminorm.locallyConvexSpace_ofSeminorm q
  have hfc_q : @FirstCountableTopology X (ExtendedSeminorm.ofSeminorm q).topology := by
    let _ : TopologicalSpace X := (ExtendedSeminorm.ofSeminorm q).topology
    exact (ExtendedSeminorm.withSeminorms_ofSeminorm q).firstCountableTopology
  exact topology_le_of_firstCountable_dual_eq (ExtendedSeminorm.ofSeminorm q).topology
    hadd_q hsmul_q hlc_q hfc_q hσ hdual

private lemma bddAbove_seminorm_of_isElcsBounded_dual_eq (q : Seminorm 𝕜 X)
    {σ : TopologicalSpace X} (hσ : IsLocallyConvexTopology 𝕜 X σ)
    (hdual : ∀ f : X →ₗ[𝕜] 𝕜,
      @Continuous X 𝕜 (ExtendedSeminorm.ofSeminorm q).topology _ f ↔ @Continuous X 𝕜 σ _ f)
    {A : Set X} (hA : @IsElcsBounded X _ _ σ A) : BddAbove (q '' A) := by
  have hvn_σ : @IsVonNBounded 𝕜 X _ _ _ σ A := by
    let _ : TopologicalSpace X := σ
    have _ : ContinuousSMul 𝕜 X := hσ.2.1
    have _ : LocallyConvexSpace ℝ X := hσ.2.2
    exact (isElcsBounded_iff_isVonNBounded A).mp hA
  have hbdd_σ := (isVonNBounded_iff_forall_clm_isBounded σ hσ.1 hσ.2.1 hσ.2.2 A).mp hvn_σ
  let _ : TopologicalSpace X := (ExtendedSeminorm.ofSeminorm q).topology
  have hadd_q : IsTopologicalAddGroup X := (ExtendedSeminorm.ofSeminorm q).isTopologicalAddGroup
  have hsmul_q : ContinuousSMul 𝕜 X := ExtendedSeminorm.continuousSMul_ofSeminorm q
  have hlc_q : LocallyConvexSpace ℝ X := ExtendedSeminorm.locallyConvexSpace_ofSeminorm q
  have hws_q : WithSeminorms (fun _ : Unit ↦ q) := ExtendedSeminorm.withSeminorms_ofSeminorm q
  have hvn_q : IsVonNBounded 𝕜 A :=
    (isVonNBounded_iff_forall_clm_isBounded _ hadd_q hsmul_q hlc_q A).mpr fun ψ hψ ↦
      hbdd_σ ψ ((hdual ψ).mp hψ)
  exact (hws_q.isVonNBounded_iff_seminorm_bddAbove).mp hvn_q ()

/-- Suppose `(X, τ)` is an elcs with countably generated `𝓝 0` and `q` is a seminorm on `X`
having the same continuous linear functionals as `(X, τ)`. Then `τ_F` is induced by `q`. -/
theorem flcTopology_eq_seminorm_of_dual_eq [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) [(𝓝 (0 : X)).IsCountablyGenerated]
    (q : Seminorm 𝕜 X)
    (hdual : ∀ f : X →ₗ[𝕜] 𝕜,
      @Continuous X 𝕜 (ExtendedSeminorm.ofSeminorm q).topology _ f ↔ Continuous f) :
    @flcTopology 𝕜 X _ _ _ t = (ExtendedSeminorm.ofSeminorm q).topology := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hdual_F : ∀ f : X →ₗ[𝕜] 𝕜,
      @Continuous X 𝕜 (ExtendedSeminorm.ofSeminorm q).topology _ f ↔
        @Continuous X 𝕜 (@flcTopology 𝕜 X _ _ _ t) _ f := fun f ↦
    (hdual f).trans (continuous_linearMap_iff_flc he f)
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hq_le_F : (ExtendedSeminorm.ofSeminorm q).topology ≤ @flcTopology 𝕜 X _ _ _ t :=
    topology_ofSeminorm_le_of_dual_eq q hlcF hdual_F
  refine le_antisymm ?_ hq_le_F
  refine @flcTopology_le_of_le 𝕜 X _ _ _ _ _ t (ExtendedSeminorm.ofSeminorm q).topology
    (isLocallyConvexTopology_ofSeminorm q) ?_
  -- Show `t ≤ (ofSeminorm q).topology` via `q.closedBall 0 1 ∈ 𝓝 0`.
  have hball_nhds : q.closedBall 0 1 ∈ 𝓝 (0 : X) := by
    by_contra hnot
    obtain ⟨U, hU⟩ := (𝓝 (0 : X)).exists_antitone_basis
    have hnot_n : ∀ n : ℕ, q.closedBall 0 ((n : ℝ) + 1) ∉ 𝓝 (0 : X) := fun n hmem ↦ by
      have hmul : Continuous (fun x : X ↦ (n + 1) • x) := continuous_nsmul (n + 1)
      have hpre : (fun x : X ↦ (n + 1) • x) ⁻¹' q.closedBall 0 ((n : ℝ) + 1) ∈ 𝓝 (0 : X) :=
        hmul.continuousAt.preimage_mem_nhds (by simpa using hmem)
      have heq : (fun x : X ↦ (n + 1) • x) ⁻¹' q.closedBall 0 ((n : ℝ) + 1) =
          q.closedBall 0 1 := by
        ext x
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simp only [mem_preimage, Seminorm.mem_closedBall_zero]
        rw [← Nat.cast_smul_eq_nsmul 𝕜 (n + 1) x, map_smul_eq_mul, RCLike.norm_natCast]
        push_cast
        exact mul_le_iff_le_one_right hn_pos
      exact hnot (heq ▸ hpre)
    have hx_ex : ∀ n : ℕ, ∃ x ∈ U n, ((n : ℝ) + 1) < q x := fun n ↦ by
      by_contra hall
      push Not at hall
      exact hnot_n n (Filter.mem_of_superset (hU.mem n) fun x hx ↦ by
        simpa [Seminorm.mem_closedBall_zero] using hall x hx)
    choose x hxU hxq using hx_ex
    have hx_tend : Tendsto x atTop (𝓝 (0 : X)) := by
      rw [hU.toHasBasis.tendsto_right_iff]
      intro n _
      exact eventually_atTop.mpr ⟨n, fun m hm ↦ hU.antitone hm (hxU m)⟩
    have hx_bdd_t : IsElcsBounded (range x) := isElcsBounded_range_of_tendsto he hx_tend
    have hx_bdd_F : @IsElcsBounded X _ _ (@flcTopology 𝕜 X _ _ _ t) (range x) := hx_bdd_t.flc he
    obtain ⟨M, hM⟩ := bddAbove_seminorm_of_isElcsBounded_dual_eq q hlcF hdual_F hx_bdd_F
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hqn : q (x n) ≤ M := hM (mem_image_of_mem q (mem_range_self n))
    linarith [hxq n]
  have hball1 : (ExtendedSeminorm.ofSeminorm q).ball 0 1 ∈ 𝓝 (0 : X) := by
    have hmul : Continuous (fun x : X ↦ (2 : ℕ) • x) := continuous_nsmul 2
    have hpre : (fun x : X ↦ (2 : ℕ) • x) ⁻¹' q.closedBall 0 1 ∈ 𝓝 (0 : X) :=
      hmul.continuousAt.preimage_mem_nhds (by simpa using hball_nhds)
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    simp only [mem_preimage, Seminorm.mem_closedBall_zero] at hx
    rw [ExtendedSeminorm.mem_ball_zero, ExtendedSeminorm.ofSeminorm_apply]
    change ENNReal.ofReal (q x) < 1
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ?_
    rw [← Nat.cast_smul_eq_nsmul 𝕜 2 x, map_smul_eq_mul, RCLike.norm_natCast] at hx
    norm_num at hx
    linarith
  exact ((ExtendedSeminorm.ofSeminorm q).continuous_iff_le_topology hadd).mp
    ((ExtendedSeminorm.continuous_iff_ball_one_mem_nhds hadd _).mpr hball1)

end NormabilityTheorem516

section BarrelledAndMackey

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- If `(X, N)` is an extended Banach space (`@CompleteSpace X N.toEMetricSpace.toUniformSpace`),
then `(X, τ_F)` is a barrelled space (`BarrelledSpace`). -/
theorem barrelledSpace_flc_of_complete (N : ExtendedNorm 𝕜 X)
    (hcomp : @CompleteSpace X N.toEMetricSpace.toUniformSpace) :
    @BarrelledSpace 𝕜 X _ _ _ (@flcTopology 𝕜 X _ _ _ N.topology) := by
  let τF : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ N.topology
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ N.topology
  have haddN : @IsTopologicalAddGroup X N.topology _ := N.toExtendedSeminorm.isTopologicalAddGroup
  have hle_NF : N.topology ≤ τF := @le_flcTopology 𝕜 X _ _ _ _ _ N.topology haddN
  have hsmulN : @ContinuousConstSMul 𝕜 X N.topology _ := N.toExtendedSeminorm.continuousConstSMul
  have hbaire : @BaireSpace X N.topology := N.baireSpace hcomp
  let _ : TopologicalSpace X := τF
  have _ : IsTopologicalAddGroup X := hlcF.1
  have _ : ContinuousSMul 𝕜 X := hlcF.2.1
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds]
  intro T hT
  have hT_clN : @IsClosed X N.topology T := by
    rw [← @isOpen_compl_iff X T N.topology]
    exact hle_NF _ ((@isOpen_compl_iff X T τF).mpr hT.isClosed)
  have hS_closed : ∀ n : ℕ, @IsClosed X N.topology (((n + 1 : ℕ) : 𝕜) • T) := fun n ↦ by
    let _ : TopologicalSpace X := N.topology
    have _ : ContinuousConstSMul 𝕜 X := hsmulN
    have hc_ne : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (Homeomorph.smulOfNeZero ((n + 1 : ℕ) : 𝕜) hc_ne).isClosedMap T hT_clN
  have hS_univ : (⋃ n : ℕ, ((n + 1 : ℕ) : 𝕜) • T) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent x).exists_pos
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, ?_⟩
    have hn_abs : r ≤ ‖((n + 1 : ℕ) : ℝ)‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hn.trans (by push_cast; linarith)
    obtain ⟨t, ht, htx⟩ := hr ((n + 1 : ℕ) : ℝ) hn_abs (mem_singleton x)
    have htx' : ((n + 1 : ℕ) : ℝ) • t = x := htx
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at htx'
    norm_cast at htx'
    exact ⟨t, ht, htx'⟩
  have hex_int : ∃ n₀ : ℕ, (@interior X N.topology (((n₀ + 1 : ℕ) : 𝕜) • T)).Nonempty := by
    let _ : TopologicalSpace X := N.topology
    have _ : BaireSpace X := hbaire
    exact nonempty_interior_of_iUnion_of_closed hS_closed hS_univ
  rcases hex_int with ⟨n₀, x, hx_int⟩
  have hx_mem : x ∈ ((n₀ + 1 : ℕ) : 𝕜) • T := @interior_subset X N.topology _ x hx_int
  have hnegx_mem : -x ∈ ((n₀ + 1 : ℕ) : 𝕜) • T := by
    rcases hx_mem with ⟨t, ht, rfl⟩
    refine ⟨-t, ?_, smul_neg _ _⟩
    have hbal := hT.balanced (-1 : 𝕜) (by simp) (smul_mem_smul_set ht)
    simpa using hbal
  have hT_nhdsN : T ∈ @nhds X N.topology 0 := by
    let m : ℕ := 2 * (n₀ + 1)
    have hx_nhdsN : ((n₀ + 1 : ℕ) : 𝕜) • T ∈ @nhds X N.topology x := by
      let _ : TopologicalSpace X := N.topology
      exact mem_interior_iff_mem_nhds.mp hx_int
    have hV : (fun z : X ↦ x + z) ⁻¹' (((n₀ + 1 : ℕ) : 𝕜) • T) ∈ @nhds X N.topology 0 := by
      let _ : TopologicalSpace X := N.topology
      have _ : IsTopologicalAddGroup X := haddN
      exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hx_nhdsN)
    have hW : (fun y : X ↦ m • y) ⁻¹'
        ((fun z : X ↦ x + z) ⁻¹' (((n₀ + 1 : ℕ) : 𝕜) • T)) ∈ @nhds X N.topology 0 := by
      let _ : TopologicalSpace X := N.topology
      have _ : IsTopologicalAddGroup X := haddN
      exact (continuous_nsmul m).continuousAt.preimage_mem_nhds (by simpa using hV)
    refine Filter.mem_of_superset hW fun y hy ↦ ?_
    have hy1 : x + m • y ∈ ((n₀ + 1 : ℕ) : 𝕜) • T := hy
    have hconvS : Convex ℝ (((n₀ + 1 : ℕ) : 𝕜) • T) := by
      have hconvR : Convex ℝ T := convex_RCLike_iff_convex_real.mp hT.convex
      exact hconvR.linear_image ((LinearMap.lsmul 𝕜 X ((n₀ + 1 : ℕ) : 𝕜)).restrictScalars ℝ)
    have hmid : (1 / 2 : ℝ) • (x + m • y) + (1 / 2 : ℝ) • (-x) ∈ ((n₀ + 1 : ℕ) : 𝕜) • T :=
      hconvS hy1 hnegx_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • (x + m • y) + (1 / 2 : ℝ) • (-x) =
        ((n₀ + 1 : ℕ) : 𝕜) • y := by
      rw [smul_add, smul_neg, add_right_comm, add_neg_cancel, zero_add]
      have hm_eq : (1 / 2 : ℝ) * (m : ℝ) = ((n₀ + 1 : ℕ) : ℝ) := by
        dsimp [m]
        push_cast
        ring
      rw [← Nat.cast_smul_eq_nsmul ℝ m y, smul_smul, hm_eq,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_natCast]
    rw [hmid_eq] at hmid
    rcases hmid with ⟨t, ht, hty⟩
    have hc_ne : ((n₀ + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀)
    have hy_eq : y = t := smul_right_injective X hc_ne hty.symm
    exact hy_eq ▸ ht
  have h0T : (0 : X) ∈ T := hT.zero_mem
  have hbalT : Balanced 𝕜 T := hT.balanced
  have hconvT : Convex ℝ T := convex_RCLike_iff_convex_real.mp hT.convex
  have habsT : Absorbent ℝ T := hT.absorbent
  let p : Seminorm 𝕜 X := hT.gaugeSeminorm
  have hp_eq : ExtendedSeminorm.ofSeminorm p = minkowskiExtendedSeminorm h0T hbalT hconvT := by
    ext z
    exact (extendedGauge_eq_ofReal_gauge habsT z).symm
  have hp_contN : @Continuous X ℝ N.topology _ p := by
    let _ : TopologicalSpace X := N.topology
    rw [← ExtendedSeminorm.ofSeminorm_continuous_iff, hp_eq]
    exact (continuous_minkowskiExtendedSeminorm_iff h0T hbalT hconvT).mpr hT_nhdsN
  have hp_contF : Continuous p :=
    (@continuous_seminorm_iff_flc 𝕜 X _ _ _ _ _ N.topology N.isExtendedLocallyConvex p).mp hp_contN
  refine Filter.mem_of_superset (Seminorm.ball_mem_nhds hp_contF one_pos) ?_
  rw [Seminorm.ball_zero_eq]
  exact setOfPred_gauge_lt_one_subset_self hconvT h0T habsT

/-- Every barrelled locally convex space over `𝕜 ∈ {ℝ, ℂ}` is a Mackey space
(`t = ((topDualPairing 𝕜 X).flip).mackeyTopology`). -/
theorem eq_mackeyTopology_of_barrelledSpace [t : TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X]
    [BarrelledSpace 𝕜 X] :
    t = ((topDualPairing 𝕜 X).flip).mackeyTopology := by
  let B := (topDualPairing 𝕜 X).flip
  have hle : B.mackeyTopology ≤ t :=
    mackeyTopology_le_of_dual_eq ⟨inferInstance, inferInstance, inferInstance⟩ fun _ ↦ Iff.rfl
  refine le_antisymm ?_ hle
  rw [← @continuous_id_iff_le X t B.mackeyTopology]
  change Continuous (toMackeySpace B).toLinearMap
  rw [(MackeySpace.withSeminorms B).continuous_iff_continuous_comp]
  intro K
  refine Seminorm.continuous_of_lowerSemicontinuous _ ?_
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro M
  have heq : ((MackeySpace.seminormFamily B K).comp (toMackeySpace B).toLinearMap) ⁻¹' Iic M =
      ⋂ f ∈ K.1, {x : X | ‖f x‖ ≤ M} := by
    ext x
    simp only [mem_preimage, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, mem_Iic,
      MackeySpace.seminormFamily_apply, toMackeySpace_symm_apply, B.mackeySeminorm_le_iff K.2,
      mem_iInter, mem_ofPred_eq]
    rfl
  rw [heq]
  exact isClosed_biInter fun f _ ↦ isClosed_le f.continuous.norm continuous_const

/-- If `(X, N)` is an extended Banach space, then its finest locally convex space `(X, τ_F)` is a
Mackey space. -/
theorem mackeySpace_flc_of_complete (N : ExtendedNorm 𝕜 X)
    (hcomp : @CompleteSpace X N.toEMetricSpace.toUniformSpace) :
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ N.topology
    @flcTopology 𝕜 X _ _ _ N.topology = ((topDualPairing 𝕜 X).flip).mackeyTopology := by
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ N.topology
  let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ N.topology
  have _ : IsTopologicalAddGroup X := hlcF.1
  have _ : ContinuousSMul 𝕜 X := hlcF.2.1
  have _ : LocallyConvexSpace ℝ X := hlcF.2.2
  have _ : BarrelledSpace 𝕜 X := barrelledSpace_flc_of_complete N hcomp
  exact eq_mackeyTopology_of_barrelledSpace

end BarrelledAndMackey

section NonVacuityWitnesses

private lemma completeSpace_of_metricSpace_criterion {α : Type*} (M : MetricSpace α)
    (H : ∀ u : ℕ → α, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, M.dist (u m) (u k) < ε) →
      ∃ a : α, ∀ ε > 0, ∃ N, ∀ m ≥ N, M.dist (u m) a < ε) :
    @CompleteSpace α M.toUniformSpace := by
  let _ : MetricSpace α := M
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨a, ha⟩ := H u (Metric.cauchySeq_iff.mp hu)
  exact ⟨a, Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atTop.mpr (ha ε hε)⟩

private lemma example512_supNorm_limit (n : ℕ) (v : ℕ → C₀(ℕ, ℝ))
    (hv_zero : ∀ k i, i ≤ n → v k i = 0)
    (hv_cauchy : ∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ k ≥ K, ‖v m - v k‖ < ε) :
    ∃ w : C₀(ℕ, ℝ), (∀ ε > 0, ∃ K, ∀ m ≥ K, ‖v m - w‖ < ε) ∧ ∀ i ≤ n, w i = 0 := by
  have hv_cs : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    simpa only [dist_eq_norm] using hv_cauchy ε hε
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv_cs
  have hw_zero : ∀ i ≤ n, w i = 0 := fun i hi ↦ by
    have hconst : Tendsto (fun k ↦ (v k) i) atTop (𝓝 (0 : ℝ)) := by
      have hz : ∀ k, (v k) i = 0 := fun k ↦ hv_zero k i hi
      simp_rw [hz]
      exact tendsto_const_nhds
    have heval : Tendsto (fun k ↦ (v k) i) atTop (𝓝 (w i)) := by
      rw [Metric.tendsto_nhds] at hw ⊢
      intro ε hε
      filter_upwards [hw ε hε] with k hk
      rw [Real.dist_eq]
      exact (BoundedContinuousFunction.norm_coe_le_norm (v k - w).toBCF i).trans_lt
        (by simpa [dist_eq_norm] using hk)
    exact tendsto_nhds_unique heval hconst
  refine ⟨w, fun ε hε ↦ ?_, hw_zero⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw ε hε)
  exact ⟨K, fun m hm ↦ by simpa only [dist_eq_norm] using hK m hm⟩

/-- The extended normed space `(C₀(ℕ, ℝ), example512Norm n)` is an extended Banach space (complete
in the extended-norm uniformity). -/
theorem example512Norm_completeSpace (n : ℕ) :
    @CompleteSpace C₀(ℕ, ℝ) (example512Norm n).toEMetricSpace.toUniformSpace := by
  rw [← (example512Norm n).toBoundedMetricSpace_uniformSpace_eq]
  refine completeSpace_of_metricSpace_criterion
    (example512Norm n).toBoundedMetricSpace fun u hu ↦ ?_
  -- First pick `N₀` with `dist (u m) (u N₀) < 1 / 2`, so `(u m - u N₀) i = 0` for `i ≤ n`.
  obtain ⟨N₀, hN₀⟩ := hu (1 / 2) (by norm_num)
  have htail_zero : ∀ m ≥ N₀, ∀ i ≤ n, (u m - u N₀) i = 0 := by
    intro m hm i hi
    have hd : (example512Norm n).toBoundedMetricSpace.dist (u m) (u N₀) < 1 / 2 :=
      hN₀ m hm N₀ le_rfl
    change (min ((example512Norm n) (u m - u N₀)) 1).toReal < 1 / 2 at hd
    have hfin_min : min ((example512Norm n) (u m - u N₀)) 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hlt_min : min ((example512Norm n) (u m - u N₀)) 1 < 1 / 2 := by
      have h1 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hd
      simpa [ENNReal.ofReal_toReal hfin_min] using h1
    have hlt1 : min ((example512Norm n) (u m - u N₀)) 1 < 1 :=
      hlt_min.trans (by norm_num)
    have hlt_N : (example512Norm n) (u m - u N₀) < 1 := by
      by_contra hge
      rw [min_eq_right (le_of_not_gt hge)] at hlt1
      exact hlt1.false
    by_contra hne
    have hex : ∃ j ≤ n, (u m - u N₀) j ≠ 0 := ⟨i, hi, hne⟩
    have htop : (example512Norm n) (u m - u N₀) = ⊤ := by
      rw [example512Norm_apply]; simp only [hex, ↓reduceIte]
    rw [htop] at hlt_N
    exact hlt_N.not_ge le_top
  -- Translate to `v k := u (k + N₀) - u N₀`, which is sup-norm Cauchy in `C₀(ℕ, ℝ)`.
  let v : ℕ → C₀(ℕ, ℝ) := fun k ↦ u (k + N₀) - u N₀
  have hv_cauchy : ∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ k ≥ K, ‖v m - v k‖ < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hu (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    have hd : (example512Norm n).toBoundedMetricSpace.dist (u (m + N₀)) (u (k + N₀)) <
        min ε (1 / 2) :=
      hK (m + N₀) (hm.trans (Nat.le_add_right m N₀)) (k + N₀) (hk.trans (Nat.le_add_right k N₀))
    change (min ((example512Norm n) (u (m + N₀) - u (k + N₀))) 1).toReal < min ε (1 / 2) at hd
    have hfin_min : min ((example512Norm n) (u (m + N₀) - u (k + N₀))) 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hmin_pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have hlt_min : min ((example512Norm n) (u (m + N₀) - u (k + N₀))) 1 <
        ENNReal.ofReal (min ε (1 / 2)) := by
      have h1 := (ENNReal.ofReal_lt_ofReal_iff hmin_pos).mpr hd
      rwa [ENNReal.ofReal_toReal hfin_min] at h1
    have hlt1 : min ((example512Norm n) (u (m + N₀) - u (k + N₀))) 1 < 1 := by
      refine hlt_min.trans_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by norm_num))
    have hlt_N : (example512Norm n) (u (m + N₀) - u (k + N₀)) < ENNReal.ofReal (min ε (1 / 2)) := by
      by_cases hle1 : (example512Norm n) (u (m + N₀) - u (k + N₀)) ≤ 1
      · rwa [min_eq_left hle1] at hlt_min
      · rw [min_eq_right (le_of_not_ge hle1)] at hlt1
        exact absurd hlt1 (lt_irrefl 1)
    have hno : ¬ ∃ j ≤ n, (u (m + N₀) - u (k + N₀)) j ≠ 0 := by
      rintro ⟨j, hj, hne⟩
      have htop : (example512Norm n) (u (m + N₀) - u (k + N₀)) = ⊤ := by
        rw [example512Norm_apply]; simp only [show ∃ j ≤ n, (u (m + N₀) - u (k + N₀)) j ≠ 0 from
          ⟨j, hj, hne⟩, ↓reduceIte]
      rw [htop] at hlt_N
      exact hlt_N.not_ge le_top
    have heq_val : (example512Norm n) (u (m + N₀) - u (k + N₀)) = ‖v m - v k‖ₑ := by
      have hsub : u (m + N₀) - u (k + N₀) = v m - v k := by
        dsimp [v]; abel
      rw [example512Norm_apply, hsub]
      rw [hsub] at hno
      simp only [hno, ↓reduceIte]
    rw [heq_val, ← ofReal_norm] at hlt_N
    have hnorm_lt : ‖v m - v k‖ < min ε (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hmin_pos).mp hlt_N
    exact hnorm_lt.trans_le (min_le_left _ _)
  obtain ⟨w, hw, hw_zero⟩ :=
    example512_supNorm_limit n v (fun k i hi ↦ htail_zero (k + N₀) (Nat.le_add_left N₀ k) i hi)
      hv_cauchy
  refine ⟨u N₀ + w, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := hw (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨K + N₀, fun m hm ↦ ?_⟩
  have hkm : K ≤ m - N₀ := Nat.le_sub_of_add_le hm
  have hmk : m - N₀ + N₀ = m := Nat.sub_add_cancel (Nat.le_of_add_left_le hm)
  have hno : ¬ ∃ j ≤ n, (u m - (u N₀ + w)) j ≠ 0 := by
    rintro ⟨j, hj, hne⟩
    apply hne
    change u m j - (u N₀ j + w j) = 0
    have h1 : u m j - u N₀ j = 0 := htail_zero m (Nat.le_of_add_left_le hm) j hj
    have h2 : w j = 0 := hw_zero j hj
    linarith
  have heq_sub : u m - (u N₀ + w) = v (m - N₀) - w := by
    dsimp [v]; rw [hmk]; abel
  have hnorm_lt : ‖u m - (u N₀ + w)‖ < min ε (1 / 2) := by
    rw [heq_sub]
    exact hK (m - N₀) hkm
  change (min ((example512Norm n) (u m - (u N₀ + w))) 1).toReal < ε
  have hval : (example512Norm n) (u m - (u N₀ + w)) = ‖u m - (u N₀ + w)‖ₑ := by
    rw [example512Norm_apply]
    simp only [hno, ↓reduceIte]
  rw [hval, ← ofReal_norm]
  have hle1 : ‖u m - (u N₀ + w)‖ < 1 := hnorm_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hmin_eq : min (ENNReal.ofReal ‖u m - (u N₀ + w)‖) 1 = ENNReal.ofReal ‖u m - (u N₀ + w)‖ :=
    min_eq_left ((ENNReal.ofReal_le_ofReal hle1.le).trans_eq ENNReal.ofReal_one)
  rw [hmin_eq, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact hnorm_lt.trans_le (min_le_left _ _)

/-- On `c₀ = C₀(ℕ, ℝ)`, `example512Norm 1` is an infinite-dimensional non-conventional extended
Banach space (`X_fin ≠ ⊥` and `X_fin ≠ ⊤`) whose finest locally convex topology is barrelled and
Mackey. -/
theorem example512Norm_one_flc_barrelled_and_mackey :
    let N : ExtendedNorm ℝ C₀(ℕ, ℝ) := example512Norm 1
    N.toExtendedSeminorm.finiteSubmodule ≠ ⊥ ∧
      N.toExtendedSeminorm.finiteSubmodule ≠ ⊤ ∧
      @BarrelledSpace ℝ C₀(ℕ, ℝ) _ _ _ (@flcTopology ℝ C₀(ℕ, ℝ) _ _ _ N.topology) ∧
      (let _ : TopologicalSpace C₀(ℕ, ℝ) := @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ N.topology;
        @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ N.topology =
          ((topDualPairing ℝ C₀(ℕ, ℝ)).flip).mackeyTopology) := by
  intro N
  have hcomp : @CompleteSpace C₀(ℕ, ℝ) N.toEMetricSpace.toUniformSpace :=
    example512Norm_completeSpace 1
  have hbot : N.toExtendedSeminorm.finiteSubmodule ≠ ⊥ := by
    let e₂ : C₀(ℕ, ℝ) :=
      { toFun := fun i ↦ if i = 2 then (1 : ℝ) else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
          intro ε hε
          rw [Filter.eventually_iff, mem_cocompact]
          refine ⟨{2}, isCompact_singleton, fun i hi ↦ ?_⟩
          have hi2 : i ≠ 2 := fun h ↦ hi (mem_singleton_iff.mpr h)
          simpa [hi2] using hε }
    have he₂_fin : e₂ ∈ N.toExtendedSeminorm.finiteSubmodule := by
      change N e₂ < ⊤
      have hno : ¬ ∃ i ≤ 1, e₂ i ≠ 0 := by
        rintro ⟨i, hi, hne⟩
        have hi2 : i ≠ 2 := by omega
        exact hne (by simp [e₂, hi2])
      have hNe₂ : N e₂ = ‖e₂‖ₑ := by
        rw [show N = example512Norm 1 from rfl, example512Norm_apply]
        simp [hno]
      rw [hNe₂]
      exact eNorm_lt_top
    have he₂_ne : e₂ ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h 2
      simp [e₂] at this
    intro hEq
    rw [hEq] at he₂_fin
    exact he₂_ne he₂_fin
  have htop : N.toExtendedSeminorm.finiteSubmodule ≠ ⊤ := by
    let e₀ : C₀(ℕ, ℝ) :=
      { toFun := fun i ↦ if i = 0 then (1 : ℝ) else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
          intro ε hε
          rw [Filter.eventually_iff, mem_cocompact]
          refine ⟨{0}, isCompact_singleton, fun i hi ↦ ?_⟩
          have hi0 : i ≠ 0 := fun h ↦ hi (mem_singleton_iff.mpr h)
          simpa [hi0] using hε }
    intro hEq
    have he₀_fin : e₀ ∈ N.toExtendedSeminorm.finiteSubmodule := hEq ▸ Submodule.mem_top
    change N e₀ < ⊤ at he₀_fin
    have hex : ∃ i ≤ 1, e₀ i ≠ 0 := ⟨0, by omega, by simp [e₀]⟩
    have hNtop : N e₀ = ⊤ := by
      rw [show N = example512Norm 1 from rfl, example512Norm_apply]
      simp [hex]
    exact he₀_fin.ne hNtop
  exact ⟨hbot, htop, barrelledSpace_flc_of_complete N hcomp, mackeySpace_flc_of_complete N hcomp⟩

/-- On `c₀ = C₀(ℕ, ℝ)`, `example512Topology` is a Hausdorff countable elcs sharing the continuous
dual of `normSeminorm ℝ C₀(ℕ, ℝ)`, and its finest locally convex topology equals the topology
induced by `normSeminorm ℝ C₀(ℕ, ℝ)`. -/
theorem example512Topology_normability_witness :
    (@nhds C₀(ℕ, ℝ) example512Topology 0).IsCountablyGenerated ∧
      (∀ f : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ,
        @Continuous C₀(ℕ, ℝ) ℝ (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).topology _
          f ↔
          @Continuous C₀(ℕ, ℝ) ℝ example512Topology _ f) ∧
      @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology =
        (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).topology := by
  have hex := example512_flc_eq_supNorm
  have he : @IsExtendedLocallyConvex ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology := hex.1
  have hflc_eq : @flcTopology ℝ C₀(ℕ, ℝ) _ _ _ example512Topology =
      (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := hex.2.2.2
  have hcg : (@nhds C₀(ℕ, ℝ) example512Topology 0).IsCountablyGenerated := by
    rw [example512Topology_def, nhds_iInf]
    have _ (n : ℕ) : (@nhds C₀(ℕ, ℝ) (example512Norm n).topology 0).IsCountablyGenerated := by
      let _ : EMetricSpace C₀(ℕ, ℝ) := (example512Norm n).toEMetricSpace
      exact FirstCountableTopology.nhds_generated_countable 0
    refine Filter.iInf.isCountablyGenerated _
  have hnorm_eq : (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).topology =
      (inferInstance : TopologicalSpace C₀(ℕ, ℝ)) := by
    refine le_antisymm ?_ ?_
    · exact topologicalSpace_le_of_nhds_zero
        (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).isTopologicalAddGroup
        inferInstance fun U hU ↦ by
          obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
          refine Filter.mem_of_superset
            ((ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).hasBasis_nhds_zero.mem_of_mem
              (ENNReal.ofReal_pos.mpr hr)) fun x hx ↦ hrU ?_
          rw [ExtendedSeminorm.mem_ball_zero, ExtendedSeminorm.ofSeminorm_apply] at hx
          change ENNReal.ofReal ‖x‖ < ENNReal.ofReal r at hx
          rw [Metric.mem_ball, dist_zero_right]
          exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hx
    · exact topologicalSpace_le_of_nhds_zero inferInstance
        (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).isTopologicalAddGroup fun U hU ↦ by
          obtain ⟨r, hr, hrU⟩ :=
            (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).hasBasis_nhds_zero.mem_iff.mp hU
          let r' : ℝ := (min r 1).toReal
          have hr'_pos : 0 < r' :=
            ENNReal.toReal_pos (lt_min hr zero_lt_one).ne'
              ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
          refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr'_pos) fun x hx ↦ hrU ?_
          rw [Metric.mem_ball, dist_zero_right] at hx
          rw [ExtendedSeminorm.mem_ball_zero, ExtendedSeminorm.ofSeminorm_apply]
          change ENNReal.ofReal ‖x‖ < r
          have hlt : ENNReal.ofReal ‖x‖ < min r 1 := by
            rw [← ENNReal.ofReal_toReal ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne]
            exact (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hx
          exact hlt.trans_le (min_le_left r 1)
  have hdual : ∀ f : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ,
      @Continuous C₀(ℕ, ℝ) ℝ (ExtendedSeminorm.ofSeminorm (normSeminorm ℝ C₀(ℕ, ℝ))).topology _ f ↔
        @Continuous C₀(ℕ, ℝ) ℝ example512Topology _ f := by
    intro f
    rw [hnorm_eq, ← hflc_eq]
    exact (@continuous_linearMap_iff_flc ℝ C₀(ℕ, ℝ) _ _ _ _ _ example512Topology he f).symm
  refine ⟨hcg, hdual, ?_⟩
  let _ : TopologicalSpace C₀(ℕ, ℝ) := example512Topology
  exact flcTopology_eq_seminorm_of_dual_eq he (normSeminorm ℝ C₀(ℕ, ℝ)) hdual

end NonVacuityWitnesses

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
