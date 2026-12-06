/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v1),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation

import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Spectral and Multiplicity Convergence Under Norm-Resolvent Convergence

Spectral/eigenspace transfer between `T` and `T.resolvent z₀`, simple spectral poles for bounded
self-adjoint operators, cluster multiplicity preservation (`d₀ = 1, 2`), and unbounded
norm-resolvent wrappers (`Papers.«arxiv-2209.04546»`), proved under standard Lean axioms.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v1`):
  spectral and multiplicity tools supporting `eq:approx1`–`eq:approx3` (lines 200–392).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour
open scoped BigOperators ENNReal InnerProductSpace LinearPMap NNReal Real

namespace Papers.arxiv_2209_04546

private lemma linearEquiv_finiteDimensional_iff {K V V₂ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂] (e : V ≃ₗ[K] V₂) :
    FiniteDimensional K V ↔ FiniteDimensional K V₂ :=
  ⟨fun h ↦ have := h; e.finiteDimensional, fun h ↦ have := h; e.symm.finiteDimensional⟩

private lemma mem_ker_pmap_sub_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (lam : ℂ) (x : A.domain) :
    x ∈ LinearMap.ker (lam • A.domain.subtype - A.toFun) ↔ lam • (x : H) = A x := by
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero]

/-! ### 1. Unbounded Operator ↔ Bounded Resolvent Correspondence -/

/-- Spectral mapping between `T` and `T.resolvent z₀` for `lam ≠ z₀`. -/
theorem mem_spectrum_iff_mem_spectrum_resolvent {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →ₗ.[ℂ] H} {z₀ : ℂ} (hz₀ : z₀ ∈ T.resolventSet)
    {lam : ℂ} (hne : lam ≠ z₀) :
    lam ∈ T.spectrum ↔ (z₀ - lam)⁻¹ ∈ spectrum ℂ (T.resolvent z₀) := by
  have hmap :=
    TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz₀ (inv_ne_zero (sub_ne_zero.mpr hne.symm))
  rw [inv_inv, sub_sub_cancel] at hmap
  exact (LinearPMap.mem_spectrum_iff _ _).trans (not_iff_comm.mp hmap)

/-- Real-parameter specialization of `mem_spectrum_iff_mem_spectrum_resolvent`. -/
theorem mem_realSpectrum_iff_mem_spectrum_resolvent {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →ₗ.[ℂ] H} {z₀ r : ℝ}
    (hz₀ : (z₀ : ℂ) ∈ T.resolventSet) (hr : r ≠ z₀) :
    (r : ℂ) ∈ T.spectrum ↔ (((z₀ - r)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ (T.resolvent (z₀ : ℂ)) := by
  simpa only [Complex.ofReal_inv, Complex.ofReal_sub] using
    mem_spectrum_iff_mem_spectrum_resolvent hz₀ (mt Complex.ofReal_inj.mp hr)

/-- Every spectral value of a bounded self-adjoint operator on a Hilbert space is real. -/
theorem isSelfAdjoint_spectrum_subset_im_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ S) : μ.im = 0 :=
  (LinearPMap.isSelfAdjoint_toPMap_top hS).spectrum_subset_im_eq_zero
    (by rwa [ContinuousLinearMap.spectrum_toPMap_top])

/-- The `(z₀ - lam)⁻¹`-eigenspace of `T.resolvent z₀` equals the `lam`-eigenspace of `T`
embedded via `T.domain.subtype`. -/
theorem eigenspace_resolvent_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →ₗ.[ℂ] H} {z₀ : ℂ} (hz₀ : z₀ ∈ T.resolventSet) {lam : ℂ} (hne : lam ≠ z₀) :
    LinearMap.ker (((z₀ - lam)⁻¹ • (1 : H →L[ℂ] H) - T.resolvent z₀).toLinearMap) =
      Submodule.map T.domain.subtype (LinearMap.ker (lam • T.domain.subtype - T.toFun)) := by
  have hdiff : z₀ - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, one_apply_eq_self, Submodule.mem_map, Submodule.coe_subtype,
    LinearPMap.toFun_eq_coe, sub_eq_zero]
  constructor
  · intro hx
    have hdom : x ∈ T.domain := by
      have hx' := T.domain.smul_mem (z₀ - lam) (LinearPMap.resolvent_mem_domain hz₀ x)
      rwa [← hx, smul_smul, mul_inv_cancel₀ hdiff, one_smul] at hx'
    refine ⟨⟨x, hdom⟩, eq_of_sub_eq_zero ?_, rfl⟩
    have hsmul := LinearPMap.smul_sub_apply_resolvent hz₀ x
    rw [show (⟨T.resolvent z₀ x, LinearPMap.resolvent_mem_domain hz₀ x⟩ : T.domain) =
      (z₀ - lam)⁻¹ • ⟨x, hdom⟩ from Subtype.ext hx.symm, ← hx, LinearPMap.map_smul,
      smul_smul] at hsmul
    have hmul := congrArg ((z₀ - lam) • ·) hsmul
    simp only [smul_sub, smul_smul, mul_left_comm, mul_inv_cancel₀ hdiff, mul_one, one_smul,
      sub_smul] at hmul
    rw [show lam • x - T ⟨x, hdom⟩ = (z₀ • x - T ⟨x, hdom⟩) - (z₀ • x - lam • x) by abel,
      hmul, sub_self]
  · rintro ⟨x', hx', rfl⟩
    have hres := LinearPMap.resolvent_smul_sub_apply hz₀ x'
    rw [← hx', ← sub_smul, map_smul] at hres; exact (inv_smul_eq_iff₀ hdiff).mpr hres.symm

/-- `T.resolvent z₀` at `(z₀ - lam)⁻¹` and `T` at `lam` have the same geometric multiplicity. -/
theorem finrank_eigenspace_resolvent_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →ₗ.[ℂ] H} {z₀ : ℂ} (hz₀ : z₀ ∈ T.resolventSet) {lam : ℂ} (hne : lam ≠ z₀) :
    Module.finrank ℂ
        (LinearMap.ker (((z₀ - lam)⁻¹ • (1 : H →L[ℂ] H) - T.resolvent z₀).toLinearMap)) =
      Module.finrank ℂ (LinearMap.ker (lam • T.domain.subtype - T.toFun)) := by
  rw [eigenspace_resolvent_eq hz₀ hne]
  exact ((Submodule.equivMapOfInjective T.domain.subtype
    (Submodule.subtype_injective _) _).symm).finrank_eq

/-- Finite-dimensionality equivalence for eigenspaces of `T.resolvent z₀` and `T`. -/
theorem finiteDimensional_eigenspace_resolvent_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →ₗ.[ℂ] H} {z₀ : ℂ} (hz₀ : z₀ ∈ T.resolventSet)
    {lam : ℂ} (hne : lam ≠ z₀) :
    FiniteDimensional ℂ
        (LinearMap.ker (((z₀ - lam)⁻¹ • (1 : H →L[ℂ] H) - T.resolvent z₀).toLinearMap)) ↔
      FiniteDimensional ℂ (LinearMap.ker (lam • T.domain.subtype - T.toFun)) := by
  rw [eigenspace_resolvent_eq hz₀ hne]
  exact (linearEquiv_finiteDimensional_iff (Submodule.equivMapOfInjective T.domain.subtype
    (Submodule.subtype_injective _) _)).symm

/-- Unitary conjugation preserves the geometric multiplicity of every eigenvalue `lam`. -/
theorem finrank_eigenspace_unitaryConj {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (lam : ℂ) :
    Module.finrank ℂ (LinearMap.ker (lam • (LinearPMap.unitaryConj U T).domain.subtype -
        (LinearPMap.unitaryConj U T).toFun)) =
      Module.finrank ℂ (LinearMap.ker (lam • T.domain.subtype - T.toFun)) := by
  let A := LinearPMap.unitaryConj U T
  exact (LinearEquiv.finrank_eq ({
    toFun := fun y ↦ ⟨⟨U (y.1 : H), LinearPMap.map_mem_unitaryConj_domain U T y.1⟩,
      (mem_ker_pmap_sub_iff _ _ _).mpr (by rw [LinearPMap.unitaryConj_apply_map, ← map_smul,
        (mem_ker_pmap_sub_iff _ _ _).mp y.2])⟩
    invFun := fun x ↦ ⟨⟨U.symm (x.1 : H'),
      (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T)).mp x.1.2⟩,
      (mem_ker_pmap_sub_iff _ _ _).mpr (by
        have hx := congrArg U.symm ((mem_ker_pmap_sub_iff _ _ _).mp x.2)
        rwa [LinearPMap.unitaryConj_apply, map_smul, U.symm_apply_apply] at hx)⟩
    map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (U.map_add _ _))
    map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (U.map_smul _ _))
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext (U.symm_apply_apply _))
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext (U.apply_symm_apply _)) } :
    LinearMap.ker (lam • T.domain.subtype - T.toFun) ≃ₗ[ℂ]
      LinearMap.ker (lam • A.domain.subtype - A.toFun))).symm

/-! ### 2. Simple Spectral Poles for Bounded Self-Adjoint Operators -/

/-- The restriction of a bounded self-adjoint `S` to a Riesz spectral subspace is symmetric. -/
theorem isSymmetric_spectralPartOnRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {W : Set ℂ} {C : Cycle} (hC : (S.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    (LinearPMap.spectralPartOnRange hC).toLinearMap.IsSymmetric := fun u v ↦ by
  change ⟪(LinearPMap.spectralPartOnRange hC u : H), (v : H)⟫_ℂ =
    ⟪(u : H), (LinearPMap.spectralPartOnRange hC v : H)⟫_ℂ
  rw [LinearPMap.coe_spectralPartOnRange_apply hC u, LinearPMap.coe_spectralPartOnRange_apply hC v]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) (u : H) (v : H)

/-- The restriction of a bounded self-adjoint `S` to a Riesz spectral subspace is self-adjoint. -/
theorem isSelfAdjoint_spectralPartOnRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {W : Set ℂ} {C : Cycle} (hC : (S.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    [CompleteSpace
      (LinearMap.range ((S.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)] :
    IsSelfAdjoint (LinearPMap.spectralPartOnRange hC) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_spectralPartOnRange hS hC)

/-- Every isolated spectral point `μ₀` of a bounded self-adjoint `S` is a simple spectral pole. -/
theorem isSimpleSpectralPole_of_isIsolatedSpectralPoint_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) {μ₀ : ℂ}
    (hiso : (S.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀) :
    (S.toLinearMap.toPMap ⊤).IsSimpleSpectralPole μ₀ := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC]
  let M := LinearMap.range ((S.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  let A := LinearPMap.spectralPartOnRange hC
  have hμ₀_im : μ₀.im = 0 := isSelfAdjoint_spectrum_subset_im_eq_zero hS
    ((ContinuousLinearMap.spectrum_toPMap_top S) ▸ hiso.mem_spectrum)
  have hdiff_sa : IsSelfAdjoint (A - μ₀ • (1 : M →L[ℂ] M)) :=
    (isSelfAdjoint_spectralPartOnRange hS hC).sub (by rw [IsSelfAdjoint, star_smul,
      star_one, Complex.star_def, Complex.conj_eq_iff_im.mpr hμ₀_im])
  have hspec_zero : ∀ z ∈ spectrum ℂ (A - μ₀ • (1 : M →L[ℂ] M)), z = 0 := fun z hz ↦ by
    have hz' : z + μ₀ ∈ spectrum ℂ A := by
      change ¬ IsUnit (algebraMap ℂ (M →L[ℂ] M) (z + μ₀) - A)
      rwa [show algebraMap ℂ (M →L[ℂ] M) (z + μ₀) - A = algebraMap ℂ (M →L[ℂ] M) z -
        (A - μ₀ • (1 : M →L[ℂ] M)) by simp only [Algebra.algebraMap_eq_smul_one, add_smul]; abel]
    rw [LinearPMap.spectrum_spectralPartOnRange hC] at hz'; exact add_eq_right.mp hz'
  have hrad_zero : spectralRadius ℂ (A - μ₀ • (1 : M →L[ℂ] M)) = 0 := by
    simp only [spectralRadius_eq_of_unital, ENNReal.iSup_eq_zero]
    exact fun z hz ↦ by simp [hspec_zero z hz]
  simpa only [ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero] using
    ((A - μ₀ • (1 : M →L[ℂ] M)).spectralRadius_eq_nnNorm hdiff_sa).symm.trans hrad_zero

/-- At an isolated spectral point `μ₀` of a bounded self-adjoint `S`, the range of the point
Riesz projection equals `ker (μ₀ • 1 - S)`. -/
theorem range_pointRieszProjection_eq_ker_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {μ₀ : ℂ} (hiso : (S.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀) :
    LinearMap.range ((S.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap =
      LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S).toLinearMap) := by
  rw [(LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace hiso).mp
    (isSimpleSpectralPole_of_isIsolatedSpectralPoint_of_isSelfAdjoint hS hiso)]
  ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Submodule.coe_subtype, LinearPMap.toFun_eq_coe]
  exact ⟨fun ⟨⟨_, _⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩

/-! ### 3. Eigenvalue and Multiplicity Preservation Under Norm Convergence -/

/-- Upper semicontinuity of the spectrum along a norm-convergent filter. -/
theorem eventually_spectrum_subset_of_isOpen {H ι : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H} {S₀ : H →L[ℂ] H}
    (hlim : Tendsto S l (𝓝 S₀)) {U : Set ℂ} (hU : IsOpen U) (hsub : spectrum ℂ S₀ ⊆ U) :
    ∀ᶠ i in l, spectrum ℂ (S i) ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := ContinuousLinearMap.exists_pos_forall_spectrum_subset_of_isOpen hU hsub
  exact ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually (gt_mem_nhds hδ)).mono
    fun _ hi ↦ hball _ hi

private lemma circleCycle_winding_set_eq {μ₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    {z : ℂ | z ∉ Cycle.trace (circleCycle μ₀ ρ) ∧ Cycle.windingNumber z (circleCycle μ₀ ρ) = 1} =
      Metric.ball μ₀ ρ := by
  ext z; simp only [mem_ofPred_eq, Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos hρ,
    Metric.mem_ball]
  exact ⟨fun ⟨hne, hw⟩ ↦ by_contra fun hge ↦ one_ne_zero <| hw ▸
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ.le
      (lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)),
    fun hlt ↦ ⟨hlt.ne, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt⟩⟩

private lemma ker_sub_eq_map_eigenspace_spectralPartOnRange {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} {W : Set ℂ} {C : Cycle}
    (hC : (S.toLinearMap.toPMap ⊤).IsSpectralCycle W C) {ν : ℂ} (hν : ν ∈ W) :
    LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S).toLinearMap) = Submodule.map
        (LinearMap.range ((S.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtype
        (Module.End.eigenspace (LinearPMap.spectralPartOnRange hC).toLinearMap ν) := by
  let P := (S.toLinearMap.toPMap ⊤).rieszProjection C
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, one_apply_eq_self, Submodule.mem_map, Submodule.coe_subtype,
    Module.End.mem_eigenspace_iff, sub_eq_zero]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, h⟩ ↦ h ▸ (by
    have hy' : (LinearPMap.spectralPartOnRange hC y : H) = ν • (y : H) := congrArg Subtype.val hy
    rw [LinearPMap.coe_spectralPartOnRange_apply hC y] at hy'; exact hy'.symm)⟩
  let y : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain :=
    ⟨⟨x - P x, show P (x - P x) = 0 by
      rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]⟩,
      (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩
  have hBy : LinearPMap.spectralPartOnKer hC.isIn_resolventSet y =
      ν • (y : LinearMap.ker P.toLinearMap) := by
    apply Subtype.ext; rw [LinearPMap.coe_spectralPartOnKer_apply]; change S (x - P x) = ν • _
    have hcomm : P (S x) = S (P x) :=
      LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, trivial⟩
    rw [map_sub, ← hcomm, ← hx, map_smul, smul_sub]
  have hνN : ν ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).resolventSet := by
    by_contra hn; exact ((LinearPMap.spectrum_spectralPartOnKer hC).subset <|
      (LinearPMap.mem_spectrum_iff _ _).mpr hn).2 hν
  have hy0 := congrArg (fun u : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain ↦
    ((u : LinearMap.ker P.toLinearMap) : H)) (LinearPMap.eq_zero_of_apply_eq_smul hνN y hBy)
  have hx_M : x ∈ LinearMap.range P.toLinearMap := ⟨x, (sub_eq_zero.mp hy0).symm⟩
  exact ⟨⟨x, hx_M⟩, Subtype.ext (by
    rw [LinearPMap.coe_spectralPartOnRange_apply hC ⟨x, hx_M⟩]; exact hx.symm), rfl⟩

private lemma eventually_spectral_cluster_finrank_eq_pos {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H}
    {S₀ : H →L[ℂ] H} (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hS₀ : IsSelfAdjoint S₀)
    (hlim : Tendsto S l (𝓝 S₀)) {μ₀ : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hiso : Metric.ball μ₀ r ∩ spectrum ℂ S₀ = {μ₀})
    (hfin : FiniteDimensional ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap))) :
    ∀ᶠ i in l, ∃ W : Finset ℂ, (W : Set ℂ) = spectrum ℂ (S i) ∩ Metric.ball μ₀ ρ ∧
      (∀ ν ∈ W, ν.im = 0 ∧
        0 < Module.finrank ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap)) ∧
        FiniteDimensional ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap))) ∧
      ∑ ν ∈ W, Module.finrank ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap)) =
        Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) := by
  let C := circleCycle μ₀ ρ
  have hiso_pmap : Metric.ball μ₀ r ∩ (S₀.toLinearMap.toPMap ⊤).spectrum = {μ₀} := by
    rwa [ContinuousLinearMap.spectrum_toPMap_top S₀]
  have hC₀ := LinearPMap.isSpectralCycle_circleCycle hiso_pmap hρ0 hρr
  have hiso_pt := LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, hiso_pmap⟩
  let P₀ := (S₀.toLinearMap.toPMap ⊤).rieszProjection C
  have hrange₀ : LinearMap.range P₀.toLinearMap =
      LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap) := by
    dsimp only [P₀, C]; rw [← LinearPMap.pointRieszProjection_eq_rieszProjection hiso_pt hC₀]
    exact range_pointRieszProjection_eq_ker_of_isSelfAdjoint hS₀ hiso_pt
  let d₀ := Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap))
  have hd₀_pos : 0 < d₀ := by
    have : FiniteDimensional ℂ (LinearMap.range P₀.toLinearMap) := hrange₀ ▸ hfin
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp
      (LinearPMap.rieszProjection_ne_zero_of_nonempty hC₀ (singleton_nonempty μ₀))
    have : Nontrivial (LinearMap.range P₀.toLinearMap) :=
      ⟨⟨⟨P₀ x, x, rfl⟩, 0, Subtype.coe_ne_coe.mp hx⟩⟩
    dsimp only [d₀]
    rw [← hrange₀]
    exact Module.finrank_pos (M := LinearMap.range P₀.toLinearMap)
  have hP_lim := ContinuousLinearMap.tendsto_rieszProjection_of_tendsto hlim (Cycle.isIn_iff.mpr
    fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff S₀ z).mp
      (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz))
  have hnorm_lim : Tendsto (fun i ↦ ‖((S i).toLinearMap.toPMap ⊤).rieszProjection C - P₀‖ *
      ‖(2 : ℂ) • P₀ - 1‖) l (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hP_lim).mul_const _
  filter_upwards [hS, ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto hlim hC₀,
    hnorm_lim.eventually (gt_mem_nhds zero_lt_one)] with i hSi hCi_raw hnorm_lt
  have hCi : ((S i).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (S i) ∩ Metric.ball μ₀ ρ) C := by rwa [circleCycle_winding_set_eq hρ0] at hCi_raw
  let P_i := ((S i).toLinearMap.toPMap ⊤).rieszProjection C
  let K : ℂ → Submodule ℂ H := fun ν ↦ LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap)
  have hfinrank_eq : Module.finrank ℂ (LinearMap.range P_i.toLinearMap) = d₀ := by
    dsimp only [d₀]
    exact hrange₀ ▸ ContinuousLinearMap.finrank_range_eq_of_isIdempotent_norm_sub_lt
      (LinearPMap.rieszProjection_mul_self hCi) (LinearPMap.rieszProjection_mul_self hC₀) hnorm_lt
  have : FiniteDimensional ℂ (LinearMap.range P_i.toLinearMap) :=
    Module.finite_of_finrank_pos (hfinrank_eq.symm ▸ hd₀_pos)
  let B := LinearPMap.spectralPartOnRange hCi
  have hB_symm := isSymmetric_spectralPartOnRange hSi hCi
  let ev : Fin d₀ → ℝ := hB_symm.eigenvalues hfinrank_eq
  let W : Finset ℂ := Finset.univ.image (fun j ↦ (ev j : ℂ))
  have hW_eq : (W : Set ℂ) = spectrum ℂ (S i) ∩ Metric.ball μ₀ ρ := by
    rw [← LinearPMap.spectrum_spectralPartOnRange hCi]; ext ν
    rw [ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly B ν,
      hB_symm.roots_charpoly_eq_eigenvalues hfinrank_eq]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, W,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply]; rfl
  have hdim_ν : ∀ ν ∈ spectrum ℂ (S i) ∩ Metric.ball μ₀ ρ, FiniteDimensional ℂ (K ν) ∧
      Module.finrank ℂ (K ν) = (Finset.univ.filter fun j : Fin d₀ ↦ (ev j : ℂ) = ν).card := by
    intro ν hν
    have heq : K ν = _ := ker_sub_eq_map_eigenspace_spectralPartOnRange hCi hν
    have e := (Submodule.equivMapOfInjective (LinearMap.range P_i.toLinearMap).subtype
      (Submodule.subtype_injective _) (Module.End.eigenspace B.toLinearMap ν)).symm
    exact ⟨by rw [heq]; exact (linearEquiv_finiteDimensional_iff e).mpr inferInstance, by
      rw [heq, e.finrank_eq, ← hB_symm.card_filter_eigenvalues_eq hfinrank_eq ν]; rfl⟩
  refine ⟨W, hW_eq, fun ν hνW ↦ ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hνW
    obtain ⟨hf, hc⟩ := hdim_ν (ev j : ℂ) (hW_eq ▸ Finset.mem_coe.mpr hνW)
    exact ⟨Complex.ofReal_im _, hc ▸ Finset.card_pos.mpr ⟨j, by simp⟩, hf⟩
  · rw [Finset.sum_congr rfl fun ν hν ↦ (hdim_ν ν (hW_eq ▸ Finset.mem_coe.mpr hν)).2,
      ← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := W)
        (f := fun j : Fin d₀ ↦ (ev j : ℂ)) (fun j _ ↦ Finset.mem_coe.mpr (by simp [W])),
      Finset.card_univ, Fintype.card_fin]

/-- **Spectral-cluster multiplicity preservation** inside `Metric.ball μ₀ ρ` (`0 < ρ < r`) under
norm convergence of bounded self-adjoint operators. -/
theorem eventually_spectral_cluster_finrank_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H}
    {S₀ : H →L[ℂ] H} (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hS₀ : IsSelfAdjoint S₀)
    (hlim : Tendsto S l (𝓝 S₀)) {μ₀ : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hiso : Metric.ball μ₀ r ∩ spectrum ℂ S₀ = {μ₀})
    (hfin : FiniteDimensional ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap))) :
    ∀ᶠ i in l, ∃ W : Finset ℂ, (W : Set ℂ) = spectrum ℂ (S i) ∩ Metric.ball μ₀ ρ ∧
      (∀ ν ∈ W, ν.im = 0 ∧
        FiniteDimensional ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap))) ∧
      ∑ ν ∈ W, Module.finrank ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap)) =
        Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) :=
  (eventually_spectral_cluster_finrank_eq_pos hS hS₀ hlim hr hρ0 hρr hiso hfin).mono
    fun _ ⟨W, hW, him, hsum⟩ ↦ ⟨W, hW, fun ν hν ↦ ⟨(him ν hν).1, (him ν hν).2.2⟩, hsum⟩

private lemma spectral_cluster_card_pos_and_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {S : H →L[ℂ] H} {W : Finset ℂ} {d : ℕ}
    (hpos : ∀ ν ∈ W, 0 < Module.finrank ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S).toLinearMap)))
    (hsum : ∑ ν ∈ W, Module.finrank ℂ (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S).toLinearMap)) = d)
    (hd : 0 < d) : 0 < W.card ∧ W.card ≤ d := by
  refine ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, Finset.sum_empty] at hsum; omega), ?_⟩
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, hsum] using
    (Finset.sum_le_sum fun ν hν ↦ hpos ν hν : ∑ _ ∈ W, (1 : ℕ) ≤ _)

private lemma mem_spectrum_real_of_mem_inter {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : H →L[ℂ] H} {W : Finset ℂ} {U : Set ℂ} (hW : (W : Set ℂ) = spectrum ℂ S ∩ U)
    {ν : ℂ} (hν : ν ∈ W) (him : ν.im = 0) :
    ((ν.re : ℝ) : ℂ) = ν ∧ ((ν.re : ℝ) : ℂ) ∈ spectrum ℂ S := by
  have hre : ((ν.re : ℝ) : ℂ) = ν := Complex.ext rfl him.symm
  exact ⟨hre, hre ▸ (hW ▸ Finset.mem_coe.mpr hν : ν ∈ spectrum ℂ S ∩ U).1⟩

/-- Simple-eigenvalue (`d₀ = 1`) persistence under operator-norm convergence of bounded self-adjoint
operators for any radius `0 < ε < r`. -/
theorem exists_unique_simple_eigenvalue_of_tendsto_lt {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H}
    {S₀ : H →L[ℂ] H} (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hS₀ : IsSelfAdjoint S₀)
    (hlim : Tendsto S l (𝓝 S₀)) {μ₀ : ℂ} {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r)
    (hiso : Metric.ball μ₀ r ∩ spectrum ℂ S₀ = {μ₀})
    (hdim : Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) = 1) :
    ∃ e : ι → ℝ,
      (∀ᶠ i in l, (e i : ℂ) ∈ spectrum ℂ (S i) ∧
        Module.finrank ℂ (LinearMap.ker (((e i : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 ∧
        spectrum ℂ (S i) ∩ Metric.ball μ₀ ε = {(e i : ℂ)}) ∧
      Tendsto (fun i ↦ (e i : ℂ)) l (𝓝 μ₀) := by
  classical
  have hfin : FiniteDimensional ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) :=
    Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  let P : ι → ℝ → Prop := fun i x ↦ (x : ℂ) ∈ spectrum ℂ (S i) ∧
    Module.finrank ℂ (LinearMap.ker (((x : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 ∧
    spectrum ℂ (S i) ∩ Metric.ball μ₀ ε = {(x : ℂ)}
  have hex : ∀ᶠ i in l, ∃ x : ℝ, P i x :=
    (eventually_spectral_cluster_finrank_eq_pos hS hS₀ hlim hr hε0 hεr hiso hfin).mono
      fun i ⟨W, hW_eq, hW_prop, hsum⟩ ↦ by
    rw [hdim] at hsum
    obtain ⟨hpos, hle⟩ :=
      spectral_cluster_card_pos_and_le (fun ν hν ↦ (hW_prop ν hν).2.1) hsum zero_lt_one
    obtain ⟨ν₀, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle hpos)
    obtain ⟨hr₀, hs₀⟩ := mem_spectrum_real_of_mem_inter hW_eq (Finset.mem_singleton_self ν₀)
      (hW_prop ν₀ (Finset.mem_singleton_self ν₀)).1
    exact ⟨ν₀.re, hs₀, by rw [hr₀]; simpa only [Finset.sum_singleton] using hsum,
      by rw [← hW_eq, Finset.coe_singleton, hr₀]⟩
  let e : ι → ℝ := fun i ↦ if h : ∃ x : ℝ, P i x then h.choose else 0
  have he_prop : ∀ᶠ i in l, P i (e i) := hex.mono fun i hi ↦ by
    dsimp only [e]; split_ifs; exact hi.choose_spec
  refine ⟨e, he_prop, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  filter_upwards [he_prop, eventually_spectral_cluster_finrank_eq_pos hS hS₀ hlim hr
    (lt_min hδ hε0) ((min_le_right δ ε).trans_lt hεr) hiso hfin] with
      i ⟨_, _, hspec_eq⟩ ⟨W', hW'_eq, _, hsum'⟩
  obtain ⟨ν', hν'⟩ := (Finset.nonempty_iff_ne_empty (s := W')).mpr fun h ↦ by
    rw [h, Finset.sum_empty, hdim] at hsum'; exact one_ne_zero hsum'.symm
  have hmem : ν' ∈ spectrum ℂ (S i) ∩ Metric.ball μ₀ (min δ ε) := hW'_eq ▸ Finset.mem_coe.mpr hν'
  exact (by rw [← Set.mem_singleton_iff, ← hspec_eq]; exact ⟨hmem.1,
    Metric.ball_subset_ball (min_le_right δ ε) hmem.2⟩ : ν' = (e i : ℂ)) ▸
    Metric.ball_subset_ball (min_le_left δ ε) hmem.2

/-- Simple-eigenvalue (`d₀ = 1`) persistence with isolation radius `min r 1 / 2`. -/
theorem exists_unique_simple_eigenvalue_of_tendsto {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H}
    {S₀ : H →L[ℂ] H} (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hS₀ : IsSelfAdjoint S₀)
    (hlim : Tendsto S l (𝓝 S₀)) {μ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hiso : Metric.ball μ₀ r ∩ spectrum ℂ S₀ = {μ₀})
    (hdim : Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) = 1) :
    ∃ e : ι → ℝ,
      (∀ᶠ i in l, (e i : ℂ) ∈ spectrum ℂ (S i) ∧
        Module.finrank ℂ (LinearMap.ker (((e i : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 ∧
        spectrum ℂ (S i) ∩ Metric.ball μ₀ (min r 1 / 2) = {(e i : ℂ)}) ∧
      Tendsto (fun i ↦ (e i : ℂ)) l (𝓝 μ₀) :=
  exists_unique_simple_eigenvalue_of_tendsto_lt hS hS₀ hlim hr (by positivity)
    ((div_le_div_of_nonneg_right (min_le_left r 1) (by positivity)).trans_lt (half_lt_self hr))
    hiso hdim

/-- Double-eigenvalue (`d₀ = 2`) persistence under operator-norm convergence of bounded
self-adjoint operators. -/
theorem exists_pair_eigenvalues_of_tendsto {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {S : ι → H →L[ℂ] H}
    {S₀ : H →L[ℂ] H} (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hS₀ : IsSelfAdjoint S₀)
    (hlim : Tendsto S l (𝓝 S₀)) {μ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hiso : Metric.ball μ₀ r ∩ spectrum ℂ S₀ = {μ₀})
    (hdim : Module.finrank ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) = 2) :
    ∃ e₁ e₂ : ι → ℝ,
      (∀ᶠ i in l, (e₁ i : ℂ) ∈ spectrum ℂ (S i) ∧ (e₂ i : ℂ) ∈ spectrum ℂ (S i) ∧
        (if e₁ i = e₂ i then
          Module.finrank ℂ (LinearMap.ker (((e₁ i : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 2
        else
          Module.finrank ℂ
            (LinearMap.ker (((e₁ i : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 ∧
          Module.finrank ℂ
            (LinearMap.ker (((e₂ i : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1) ∧
        spectrum ℂ (S i) ∩ Metric.ball μ₀ (r / 2) = {(e₁ i : ℂ), (e₂ i : ℂ)}) ∧
      Tendsto (fun i ↦ (e₁ i : ℂ)) l (𝓝 μ₀) ∧ Tendsto (fun i ↦ (e₂ i : ℂ)) l (𝓝 μ₀) := by
  classical
  have hfin : FiniteDimensional ℂ (LinearMap.ker ((μ₀ • (1 : H →L[ℂ] H) - S₀).toLinearMap)) :=
    Module.finite_of_finrank_pos (hdim ▸ zero_lt_two)
  let P : ι → ℝ × ℝ → Prop := fun i p ↦
    (p.1 : ℂ) ∈ spectrum ℂ (S i) ∧ (p.2 : ℂ) ∈ spectrum ℂ (S i) ∧
    (if p.1 = p.2 then
      Module.finrank ℂ (LinearMap.ker (((p.1 : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 2
    else
      Module.finrank ℂ (LinearMap.ker (((p.1 : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 ∧
      Module.finrank ℂ (LinearMap.ker (((p.2 : ℂ) • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1) ∧
    spectrum ℂ (S i) ∩ Metric.ball μ₀ (r / 2) = {(p.1 : ℂ), (p.2 : ℂ)}
  have hex : ∀ᶠ i in l, ∃ p : ℝ × ℝ, P i p :=
    (eventually_spectral_cluster_finrank_eq_pos hS hS₀ hlim hr
      (half_pos hr) (half_lt_self hr) hiso hfin).mono fun i ⟨W, hW_eq, hW_prop, hsum⟩ ↦ by
    rw [hdim] at hsum
    obtain ⟨hpos, hle⟩ :=
      spectral_cluster_card_pos_and_le (fun ν hν ↦ (hW_prop ν hν).2.1) hsum zero_lt_two
    rcases (by omega : W.card = 1 ∨ W.card = 2) with hc1 | hc2
    · obtain ⟨ν₁, rfl⟩ := Finset.card_eq_one.mp hc1
      have hm := Finset.mem_singleton_self ν₁
      obtain ⟨hr1, hs1⟩ := mem_spectrum_real_of_mem_inter hW_eq hm (hW_prop ν₁ hm).1
      refine ⟨(ν₁.re, ν₁.re), hs1, hs1, ?_,
        by rw [← hW_eq, Finset.coe_singleton, hr1, pair_eq_singleton]⟩
      simp only [ite_true]; rw [hr1]; simpa only [Finset.sum_singleton] using hsum
    · obtain ⟨ν₁, ν₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
      have hm1 : ν₁ ∈ ({ν₁, ν₂} : Finset ℂ) := by simp
      have hm2 : ν₂ ∈ ({ν₁, ν₂} : Finset ℂ) := by simp
      obtain ⟨h1r, h1s⟩ := mem_spectrum_real_of_mem_inter hW_eq hm1 (hW_prop ν₁ hm1).1
      obtain ⟨h2r, h2s⟩ := mem_spectrum_real_of_mem_inter hW_eq hm2 (hW_prop ν₂ hm2).1
      have hre : ν₁.re ≠ ν₂.re := fun heq ↦ hne (by rw [← h1r, ← h2r, heq])
      have hsp : Module.finrank ℂ (LinearMap.ker ((ν₁ • (1 : H →L[ℂ] H) - S i).toLinearMap)) +
          Module.finrank ℂ (LinearMap.ker ((ν₂ • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 2 := by
        simpa only [Finset.sum_pair hne] using hsum
      have hd1 := (hW_prop ν₁ hm1).2.1; have hd2 := (hW_prop ν₂ hm2).2.1
      refine ⟨(ν₁.re, ν₂.re), h1s, h2s, ?_,
        by rw [← hW_eq, Finset.coe_insert, Finset.coe_singleton, h1r, h2r]⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hre, h1r, h2r]; exact ⟨by omega, by omega⟩
  let pair : ι → ℝ × ℝ := fun i ↦ if h : ∃ p : ℝ × ℝ, P i p then h.choose else (0, 0)
  let e₁ : ι → ℝ := fun i ↦ (pair i).1; let e₂ : ι → ℝ := fun i ↦ (pair i).2
  have hpair : ∀ᶠ i in l, P i (e₁ i, e₂ i) := hex.mono fun i hi ↦ by
    dsimp only [e₁, e₂, pair]; split_ifs; exact hi.choose_spec
  have htend : ∀ δ > 0, ∀ᶠ i in l,
      (e₁ i : ℂ) ∈ Metric.ball μ₀ δ ∧ (e₂ i : ℂ) ∈ Metric.ball μ₀ δ := fun δ hδ ↦ by
    filter_upwards [hpair, eventually_spectral_cluster_finrank_eq_pos hS hS₀ hlim hr
      (lt_min hδ (half_pos hr)) ((min_le_right δ (r / 2)).trans_lt (half_lt_self hr)) hiso hfin]
      with i ⟨_, _, hdims, hspec_eq⟩ ⟨W', hW'_eq, _, hsum'⟩
    rw [hdim] at hsum'
    have hW'_sub : (W' : Set ℂ) ⊆ {(e₁ i : ℂ), (e₂ i : ℂ)} := hW'_eq ▸ hspec_eq ▸
      inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right δ (r / 2)))
    have hmem_ball : ∀ ν ∈ W', ν ∈ Metric.ball μ₀ δ := fun ν hν ↦ Metric.ball_subset_ball
      (min_le_left δ (r / 2)) (hW'_eq ▸ Finset.mem_coe.mpr hν : ν ∈ _ ∩ Metric.ball μ₀ _).2
    by_cases heq : e₁ i = e₂ i
    · obtain ⟨ν, hν⟩ := (Finset.nonempty_iff_ne_empty (s := W')).mpr fun h ↦ by
        rw [h, Finset.sum_empty] at hsum'; omega
      have hb := (by simpa [heq] using hW'_sub hν : ν = (e₁ i : ℂ)) ▸ hmem_ball ν hν
      exact ⟨hb, by simpa [heq] using hb⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq] at hdims
      have hin : ∀ {a b : ℂ}, (W' : Set ℂ) ⊆ {a, b} → Module.finrank ℂ
          (LinearMap.ker ((b • (1 : H →L[ℂ] H) - S i).toLinearMap)) = 1 → a ∈ W' :=
        fun {a b} hsub hb ↦ by_contra fun hnot ↦ by
          have hle := Finset.sum_le_sum_of_subset (f := fun ν ↦ Module.finrank ℂ
            (LinearMap.ker ((ν • (1 : H →L[ℂ] H) - S i).toLinearMap))) (fun ν hν ↦
              (hsub hν).elim (fun h ↦ absurd h (fun he ↦ hnot (he ▸ hν))) Finset.mem_singleton.mpr)
          rw [Finset.sum_singleton, hb] at hle; omega
      exact ⟨hmem_ball _ (hin hW'_sub hdims.2),
        hmem_ball _ (hin (fun ν hν ↦ (hW'_sub hν).symm) hdims.1)⟩
  refine ⟨e₁, e₂, hpair,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (htend δ hδ).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (htend δ hδ).mono fun _ h ↦ h.2⟩

/-! ### 4. Unbounded Self-Adjoint Norm-Resolvent Convergence Wrappers -/

private lemma tendsto_inv_sub_real {ι : Type*} {l : Filter ι} {e : ι → ℝ} {z₀ E₀ : ℝ}
    (hE₀_ne : E₀ ≠ z₀) (h : Tendsto (fun i ↦ (e i : ℂ)) l (𝓝 (((z₀ - E₀)⁻¹ : ℝ) : ℂ))) :
    Tendsto (fun i ↦ z₀ - (e i)⁻¹) l (𝓝 E₀) ∧ ∀ᶠ i in l, e i ≠ 0 := by
  have hne : (z₀ - E₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hE₀_ne.symm)
  have hreal : Tendsto e l (𝓝 (z₀ - E₀)⁻¹) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp h
  exact ⟨by simpa only [inv_inv, sub_sub_cancel] using
      (tendsto_const_nhds (x := z₀)).sub (hreal.inv₀ hne),
    hreal.eventually (eventually_ne_nhds hne)⟩

private lemma mem_ball_ofReal {E E₀ δ : ℝ} (h : E ∈ Metric.ball E₀ δ) :
    (E : ℂ) ∈ Metric.ball (E₀ : ℂ) δ := by
  simpa only [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Real.dist_eq] using h

private lemma inv_sub_real_ball_delta {z₀ E₀ ε : ℝ} (hE₀_ne : E₀ ≠ z₀) (hε : 0 < ε) :
    ∃ δ > 0, (∀ z ∈ Metric.ball (E₀ : ℂ) δ, z ≠ (z₀ : ℂ)) ∧ ∀ z ∈ Metric.ball (E₀ : ℂ) δ,
      ((z₀ : ℂ) - z)⁻¹ ∈ Metric.ball (((z₀ - E₀)⁻¹ : ℝ) : ℂ) ε := by
  have hcont : ContinuousAt (fun z : ℂ ↦ ((z₀ : ℂ) - z)⁻¹) (E₀ : ℂ) :=
    (continuousAt_const.sub continuousAt_id).inv₀
      (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hE₀_ne.symm))
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min δ₀ (|z₀ - E₀| / 2),
    lt_min hδ₀ (half_pos (abs_pos.mpr (sub_ne_zero.mpr hE₀_ne.symm))), fun z hz heqz ↦ ?_,
    fun z hz ↦ (by
      simpa only [Metric.mem_ball, Complex.ofReal_inv, Complex.ofReal_sub] using
        hball₀ ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))⟩
  have hlt : dist z (E₀ : ℂ) < |z₀ - E₀| / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
  rw [heqz, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
  linarith [abs_nonneg (z₀ - E₀)]

private lemma unbounded_eigval_transfer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →ₗ.[ℂ] H} {z₀ e : ℝ} (hz₀ : (z₀ : ℂ) ∈ T.resolventSet) (hne : e ≠ 0) :
    let E : ℝ := z₀ - e⁻¹
    ((E : ℂ) ∈ T.spectrum ↔ (e : ℂ) ∈ spectrum ℂ (T.resolvent (z₀ : ℂ))) ∧
    Module.finrank ℂ (LinearMap.ker ((E : ℂ) • T.domain.subtype - T.toFun)) = Module.finrank ℂ
      (LinearMap.ker (((e : ℂ) • (1 : H →L[ℂ] H) - T.resolvent (z₀ : ℂ)).toLinearMap)) := by
  intro E; have hE_ne : E ≠ z₀ := fun h ↦ inv_ne_zero hne (by dsimp only [E] at h; linarith)
  have hinv : (z₀ - E)⁻¹ = e := by simp [E]
  exact ⟨by rw [mem_realSpectrum_iff_mem_spectrum_resolvent hz₀ hE_ne, hinv],
    by rw [← finrank_eigenspace_resolvent_eq hz₀ (mt Complex.ofReal_inj.mp hE_ne),
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, hinv]⟩

private lemma unbounded_inv_sub_eq_ofReal {z₀ e : ℝ} {lam : ℂ}
    (h : ((z₀ : ℂ) - lam)⁻¹ = (e : ℂ)) : lam = ((z₀ - e⁻¹ : ℝ) : ℂ) := by
  have hsub : (z₀ : ℂ) - lam = (e : ℂ)⁻¹ := by rw [← h, inv_inv]
  push_cast; exact eq_sub_of_add_eq (by rw [← hsub, add_sub_cancel])

/-- **Unbounded simple-eigenvalue convergence wrapper:** if self-adjoint `T i` converge in norm
resolvent at `z₀ ∈ ℝ` to `S₀`, and `(z₀ - E₀)⁻¹` is an isolated simple eigenvalue of `S₀`, then
eventually `T i` has a unique simple eigenvalue `E i → E₀`. -/
theorem eventually_unbounded_simple_eigenvalue_of_tendsto_resolvent {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {T : ι → H →ₗ.[ℂ] H} (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) {z₀ : ℝ}
    (hz₀ : ∀ᶠ i in l, (z₀ : ℂ) ∈ (T i).resolventSet) {S₀ : H →L[ℂ] H} (hS₀ : IsSelfAdjoint S₀)
    (hres : Tendsto (fun i ↦ (T i).resolvent (z₀ : ℂ)) l (𝓝 S₀)) {E₀ : ℝ}
    (hE₀_ne : E₀ ≠ z₀) {r : ℝ} (hr : 0 < r)
    (hiso : Metric.ball (((z₀ - E₀)⁻¹ : ℝ) : ℂ) r ∩ spectrum ℂ S₀ = {(((z₀ - E₀)⁻¹ : ℝ) : ℂ)})
    (hdim : Module.finrank ℂ
      (LinearMap.ker (((((z₀ - E₀)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) - S₀).toLinearMap)) = 1) :
    ∃ E : ι → ℝ, (∀ᶠ i in l, (E i : ℂ) ∈ (T i).spectrum ∧
        Module.finrank ℂ (LinearMap.ker ((E i : ℂ) • (T i).domain.subtype - (T i).toFun)) = 1) ∧
      (∃ δ > 0, ∀ᶠ i in l, Metric.ball (E₀ : ℂ) δ ∩ (T i).spectrum = {(E i : ℂ)}) ∧
      Tendsto E l (𝓝 E₀) := by
  let ε : ℝ := min (r / 2) (|(z₀ - E₀)⁻¹| / 2)
  have hε0 : 0 < ε := lt_min (half_pos hr)
    (half_pos (abs_pos.mpr (inv_ne_zero (sub_ne_zero.mpr hE₀_ne.symm))))
  obtain ⟨e, he_prop, he_lim⟩ := exists_unique_simple_eigenvalue_of_tendsto_lt
    ((hT.and hz₀).mono fun _ ⟨hTi, hzi⟩ ↦ hTi.isSelfAdjoint_resolvent hzi (Complex.ofReal_im z₀))
    hS₀ hres hr hε0 ((min_le_left _ _).trans_lt (half_lt_self hr)) hiso hdim
  obtain ⟨hE_lim, he_ne0⟩ := tendsto_inv_sub_real hE₀_ne he_lim
  obtain ⟨δ, hδ, hne_z₀, hball_map⟩ := inv_sub_real_ball_delta hE₀_ne hε0
  refine ⟨fun i ↦ z₀ - (e i)⁻¹, ?_, ⟨δ, hδ, ?_⟩, hE_lim⟩
  · filter_upwards [hz₀, he_prop, he_ne0] with i hzi ⟨hs, hf, _⟩ hne0
    exact let ⟨h1, h2⟩ := unbounded_eigval_transfer hzi hne0; ⟨h1.mpr hs, h2.trans hf⟩
  · filter_upwards [hz₀, he_prop, he_ne0, hE_lim.eventually (Metric.ball_mem_nhds E₀ hδ)]
      with i hzi ⟨hs, _, hspec_eq⟩ hne0 hEi_ball
    ext lam; simp only [mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨hb, hl⟩ ↦ unbounded_inv_sub_eq_ofReal (Set.mem_singleton_iff.mp <| hspec_eq ▸
        ⟨(mem_spectrum_iff_mem_spectrum_resolvent hzi (hne_z₀ lam hb)).mp hl, hball_map lam hb⟩),
      fun h ↦ h ▸ ⟨mem_ball_ofReal hEi_ball, (unbounded_eigval_transfer hzi hne0).1.mpr hs⟩⟩

/-- **Unbounded two-fold eigenvalue convergence wrapper:** if `(T i).resolvent (z₀ : ℂ) → S₀` in
norm and `(z₀ - E₀)⁻¹` is an isolated eigenvalue of `S₀` with multiplicity `2`, then eventually
`T i` has two real eigenvalues `E₁ i, E₂ i → E₀` whose multiplicities sum to `2`. -/
theorem eventually_unbounded_pair_eigenvalues_of_tendsto_resolvent {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    {T : ι → H →ₗ.[ℂ] H} (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) {z₀ : ℝ}
    (hz₀ : ∀ᶠ i in l, (z₀ : ℂ) ∈ (T i).resolventSet) {S₀ : H →L[ℂ] H} (hS₀ : IsSelfAdjoint S₀)
    (hres : Tendsto (fun i ↦ (T i).resolvent (z₀ : ℂ)) l (𝓝 S₀)) {E₀ : ℝ}
    (hE₀_ne : E₀ ≠ z₀) {r : ℝ} (hr : 0 < r)
    (hiso : Metric.ball (((z₀ - E₀)⁻¹ : ℝ) : ℂ) r ∩ spectrum ℂ S₀ = {(((z₀ - E₀)⁻¹ : ℝ) : ℂ)})
    (hdim : Module.finrank ℂ
      (LinearMap.ker (((((z₀ - E₀)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) - S₀).toLinearMap)) = 2) :
    ∃ E₁ E₂ : ι → ℝ,
      (∀ᶠ i in l, (E₁ i : ℂ) ∈ (T i).spectrum ∧ (E₂ i : ℂ) ∈ (T i).spectrum ∧
        (if E₁ i = E₂ i then
          Module.finrank ℂ (LinearMap.ker ((E₁ i : ℂ) • (T i).domain.subtype - (T i).toFun)) = 2
        else
          Module.finrank ℂ
            (LinearMap.ker ((E₁ i : ℂ) • (T i).domain.subtype - (T i).toFun)) = 1 ∧
          Module.finrank ℂ
            (LinearMap.ker ((E₂ i : ℂ) • (T i).domain.subtype - (T i).toFun)) = 1)) ∧
      (∃ δ > 0, ∀ᶠ i in l, Metric.ball (E₀ : ℂ) δ ∩ (T i).spectrum = {(E₁ i : ℂ), (E₂ i : ℂ)}) ∧
      Tendsto E₁ l (𝓝 E₀) ∧ Tendsto E₂ l (𝓝 E₀) := by
  let μ₀ : ℂ := (((z₀ - E₀)⁻¹ : ℝ) : ℂ)
  let r' : ℝ := min r |(z₀ - E₀)⁻¹|
  have hr' : 0 < r' := lt_min hr (abs_pos.mpr (inv_ne_zero (sub_ne_zero.mpr hE₀_ne.symm)))
  have hiso' : Metric.ball μ₀ r' ∩ spectrum ℂ S₀ = {μ₀} :=
    Subset.antisymm (hiso ▸ inter_subset_inter_left _
      (Metric.ball_subset_ball (min_le_left _ _)))
      (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hr', (hiso ▸ Set.mem_singleton μ₀).2⟩)
  obtain ⟨e₁, e₂, he_prop, he₁_lim, he₂_lim⟩ := exists_pair_eigenvalues_of_tendsto
    ((hT.and hz₀).mono fun _ ⟨hTi, hzi⟩ ↦ hTi.isSelfAdjoint_resolvent hzi (Complex.ofReal_im z₀))
    hS₀ hres hr' hiso' hdim
  obtain ⟨hE₁_lim, he₁_ne0⟩ := tendsto_inv_sub_real hE₀_ne he₁_lim
  obtain ⟨hE₂_lim, he₂_ne0⟩ := tendsto_inv_sub_real hE₀_ne he₂_lim
  obtain ⟨δ, hδ, hne_z₀, hball_map⟩ := inv_sub_real_ball_delta hE₀_ne (half_pos hr')
  refine ⟨fun i ↦ z₀ - (e₁ i)⁻¹, fun i ↦ z₀ - (e₂ i)⁻¹, ?_, ⟨δ, hδ, ?_⟩, hE₁_lim, hE₂_lim⟩
  · filter_upwards [hz₀, he_prop, he₁_ne0, he₂_ne0] with i hzi ⟨hs1, hs2, hdims, _⟩ hne1 hne2
    obtain ⟨hspec1, hfin1⟩ := unbounded_eigval_transfer hzi hne1
    obtain ⟨hspec2, hfin2⟩ := unbounded_eigval_transfer hzi hne2
    have heq : z₀ - (e₁ i)⁻¹ = z₀ - (e₂ i)⁻¹ ↔ e₁ i = e₂ i := by
      simp only [sub_right_inj, inv_inj]
    refine ⟨hspec1.mpr hs1, hspec2.mpr hs2, ?_⟩
    split_ifs with h1 <;> split_ifs at hdims with h2
    · exact hfin1.trans hdims
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · exact ⟨hfin1.trans hdims.1, hfin2.trans hdims.2⟩
  · filter_upwards [hz₀, he_prop, he₁_ne0, he₂_ne0,
      hE₁_lim.eventually (Metric.ball_mem_nhds E₀ hδ),
      hE₂_lim.eventually (Metric.ball_mem_nhds E₀ hδ)] with
        i hzi ⟨hs1, hs2, _, hspec_eq⟩ hne1 hne2 hE1_ball hE2_ball
    ext lam; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hb, hs⟩ ↦ ?_, fun h ↦ h.elim
      (fun h1 ↦ h1 ▸ ⟨mem_ball_ofReal hE1_ball, (unbounded_eigval_transfer hzi hne1).1.mpr hs1⟩)
      (fun h2 ↦ h2 ▸ ⟨mem_ball_ofReal hE2_ball, (unbounded_eigval_transfer hzi hne2).1.mpr hs2⟩)⟩
    have hmem : ((z₀ : ℂ) - lam)⁻¹ ∈
        spectrum ℂ ((T i).resolvent (z₀ : ℂ)) ∩ Metric.ball μ₀ (r' / 2) :=
      ⟨(mem_spectrum_iff_mem_spectrum_resolvent hzi (hne_z₀ lam hb)).mp hs, hball_map lam hb⟩
    exact (hspec_eq ▸ hmem).elim (fun h1 ↦ Or.inl (unbounded_inv_sub_eq_ofReal h1))
      (fun h2 ↦ Or.inr (unbounded_inv_sub_eq_ofReal h2))

/-- For uniformly lower-bounded self-adjoint `T i` with `(T i).resolvent (z₀ : ℂ) → S₀`
(`z₀ < γ`) and `spectrum ℂ S₀ ⊆ U` (`U` open), every real spectral value `E ≤ B` eventually maps
into `U` under `E ↦ (z₀ - E)⁻¹`. -/
theorem eventually_forall_le_realSpectrum_mem_ball_of_tendsto_resolvent
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {l : Filter ι} {T : ι → H →ₗ.[ℂ] H} (hT : ∀ᶠ i in l, IsSelfAdjoint (T i))
    {γ z₀ : ℝ} (hT_lb : ∀ᶠ i in l, (T i).HasLowerBound γ) (hz₀ : z₀ < γ)
    {S₀ : H →L[ℂ] H} (hres : Tendsto (fun i ↦ (T i).resolvent (z₀ : ℂ)) l (𝓝 S₀))
    {B : ℝ} {U : Set ℂ} (hU : IsOpen U) (hspec : spectrum ℂ S₀ ⊆ U) :
    ∀ᶠ i in l, ∀ E : ℝ, E ≤ B → (E : ℂ) ∈ (T i).spectrum → (((z₀ - E)⁻¹ : ℝ) : ℂ) ∈ U := by
  filter_upwards [hT, hT_lb, eventually_spectrum_subset_of_isOpen hres hU hspec] with
      i hTi hTi_lb hsub E _ hE
  have hz₀_res : (z₀ : ℂ) ∈ (T i).resolventSet := hTi_lb.ofReal_mem_resolventSet hTi hz₀
  exact hsub ((mem_realSpectrum_iff_mem_spectrum_resolvent hz₀_res
    fun h ↦ by subst h; exact (LinearPMap.mem_spectrum_iff _ _).mp hE hz₀_res).mp hE)

end Papers.arxiv_2209_04546

end
