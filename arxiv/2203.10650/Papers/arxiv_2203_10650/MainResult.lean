module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2203_10650.AbstractBorg
public import Papers.arxiv_2203_10650.AbstractInverseProblem
public import Papers.arxiv_2203_10650.AsymptoticStability
public import Papers.arxiv_2203_10650.Basic
public import Papers.arxiv_2203_10650.SignedSquareRoot
public import Papers.arxiv_2203_10650.SpectralDefs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Inverse Spectral Theorem for Compact Self-Adjoint Hankel Operators

Complete proof of the main theorem (Theorem 1.1, ) of Zhehui Liang and Sergei
Treil, *A dynamical system approach to the inverse spectral problem for Hankel operators: a model
case* (`arXiv:2203.10650v6`), together with three concrete infinite-dimensional rational-sequence
witnesses separating the trivial-kernel and nontrivial-kernel regimes, under standard Lean axioms.

## Main declarations

* `existsUnique_hankel_of_isIntertwiningPair`, `ker_hankel_eq_bot_iff_of_isIntertwiningPair`,
  `main_theorem`: existence, uniqueness, and trivial-kernel spectral series criterion for compact
  self-adjoint Hankel operators on `ℓ²(ℕ, ℂ)` with intertwining nonzero simple eigenvalues
  `(lam, μ)` tending to `0`.
* `altHarmonicLam`, `altHarmonicMu`, `main_theorem_witness_ker_bot`: alternating-sign harmonic
  intertwining pair realizing `ker Γ = ⊥`.
* `geomSubLam`, `geomSubMu`, `main_theorem_witness_ker_ne_bot_series_one_conv`: geometric witness
  where the first trivial-kernel series converges, realizing `ker Γ ≠ ⊥`.
* `geomAddLam`, `geomAddMu`, `main_theorem_witness_ker_ne_bot_series_two_conv`: geometric witness
  where the first series diverges while the second series converges, realizing `ker Γ ≠ ⊥`.

## Source correspondence

* Section 1, Theorem 1.1, Equations ,
  ,  and Section 4.1: `existsUnique_hankel_of_isIntertwiningPair`,
  `ker_hankel_eq_bot_iff_of_isIntertwiningPair`, `main_theorem`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open Complex ContinuousLinearMap Filter InnerProductSpace
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Topology lp

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Compactness and eigenvalue transfer along core restrictions -/

section CoreTransferHelpers

private lemma adjoint_subtypeL_apply_coe' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K] (u : K) :
    (K.subtypeL†) (u : H) = u :=
  ext_inner_right ℂ fun _ ↦ by rw [adjoint_inner_left]; rfl

private lemma orth_ker_starProj_mem_ker' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (x : H) :
    (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮᗮ.starProjection x ∈ LinearMap.ker (T : H →ₗ[ℂ] H) := by
  let N := LinearMap.ker (T : H →ₗ[ℂ] H)
  let : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  exact (SetLike.ext_iff.mp N.orthogonal_orthogonal _).mp (Nᗮᗮ.orthogonalProjectionOnto x).2

private lemma eq_subtypeL_conj_of_ker_orthogonal' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {K : Submodule ℂ H}
    [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K)
    (hker : ∀ x : H, T (Kᗮ.starProjection x) = 0) :
    T = K.subtypeL ∘L T.restrict hinv ∘L K.subtypeL† := ContinuousLinearMap.ext fun x ↦ by
  have hsum := (Submodule.starProjection_add_starProjection_orthogonal (K := K) x).symm
  have hproj : K.starProjection x = ((K.subtypeL†) x : H) := by rw [K.adjoint_subtypeL]; rfl
  calc T x = T (K.starProjection x) + T (Kᗮ.starProjection x) := by rw [← map_add, ← hsum]
    _ = (K.subtypeL ∘L T.restrict hinv ∘L K.subtypeL†) x := by rw [hker x, add_zero, hproj]; rfl

private lemma isSelfAdjoint_restrict_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {K : Submodule ℂ H} [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K) :
    IsSelfAdjoint (T.restrict hinv) := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
  change ⟪T x.1, y.1⟫_ℂ = ⟪x.1, T y.1⟫_ℂ; rw [← adjoint_inner_left T, hT.adjoint_eq]

private lemma isCompactOperator_restrict_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    {K : Submodule ℂ H} [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K) :
    IsCompactOperator (T.restrict hinv) := by
  have hfun : ((T.restrict hinv : K →L[ℂ] K) : K → K) =
      (K.subtypeL† : H →L[ℂ] K) ∘ (T ∘ K.subtypeL) := funext fun u ↦ by
    simp only [Function.comp_apply]
    have hval : T (K.subtypeL u) = ((T.restrict hinv u : K) : H) := rfl
    rw [hval, adjoint_subtypeL_apply_coe' K (T.restrict hinv u)]
  rw [hfun]; exact (hT.comp_clm K.subtypeL).clm_comp (K.subtypeL†)

private lemma isCompactOperator_conj_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {T : E₁ →L[ℂ] E₁}
    (hT : IsCompactOperator T) (A : E₁ →L[ℂ] E₂) (B : E₂ →L[ℂ] E₁) :
    IsCompactOperator (A ∘L T ∘L B) :=
  (hT.comp_clm B).clm_comp A

private lemma hasEigenvalue_iff_of_equiv' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {S : Module.End ℂ E₁} {S' : Module.End ℂ E₂} {z : ℂ}
    (e : S.eigenspace z ≃ₗ[ℂ] S'.eigenspace z) :
    S'.HasEigenvalue z ↔ S.HasEigenvalue z := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨y, hy, hy0⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, fun h0 ↦ hy0 <|
      congrArg Subtype.val (e.symm.injective ((Subtype.ext h0).trans (map_zero e.symm).symm))⟩,
    fun ⟨x, hx, hx0⟩ ↦ ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, fun h0 ↦ hx0 <|
      congrArg Subtype.val (e.injective ((Subtype.ext h0).trans (map_zero e).symm))⟩⟩

private def eigenspaceLeftInvConjEquiv' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {A : E₁ →L[ℂ] E₂} {B : E₂ →L[ℂ] E₁} (S : E₁ →L[ℂ] E₁) (hBA : ∀ u : E₁, B (A u) = u)
    {z : ℂ} (hz : z ≠ 0) :
    Module.End.eigenspace (S : Module.End ℂ E₁) z ≃ₗ[ℂ]
      Module.End.eigenspace ((A ∘L S ∘L B) : Module.End ℂ E₂) z :=
  LinearEquiv.ofLinearMap
    { toFun := fun u ↦ ⟨A u.1, Module.End.mem_eigenspace_iff.mpr <| by
        change A (S (B (A u.1))) = z • A u.1; rw [hBA u.1, ← map_smul A z u.1]
        exact congrArg A (Module.End.mem_eigenspace_iff.mp u.2)⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.1) }
    { toFun := fun x ↦ ⟨B x.1, Module.End.mem_eigenspace_iff.mpr <| by
        have hx : A (S (B x.1)) = z • x.1 := Module.End.mem_eigenspace_iff.mp x.2
        simpa [hBA, map_smul] using congrArg B hx⟩
      map_add' := fun x y ↦ Subtype.ext (map_add B x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul B c x.1) }
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      have hx : A (S (B x.1)) = z • x.1 := Module.End.mem_eigenspace_iff.mp x.2
      have hB : S (B x.1) = z • B x.1 := by simpa [hBA, map_smul] using congrArg B hx
      have hz_eq : z • A (B x.1) = z • x.1 := by rw [← map_smul A, ← hB, hx]
      exact (inv_smul_smul₀ hz _).symm.trans
        ((congrArg (z⁻¹ • ·) hz_eq).trans (inv_smul_smul₀ hz _)))
    (LinearMap.ext fun u ↦ Subtype.ext (hBA u.1))

private lemma hasNonzeroEigenvalues_leftInv_conj_iff' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {A : E₁ →L[ℂ] E₂} {B : E₂ →L[ℂ] E₁} {S : E₁ →L[ℂ] E₁} (hBA : ∀ u : E₁, B (A u) = u)
    {ν : ℕ → ℝ} :
    HasNonzeroEigenvalues (A ∘L S ∘L B) ν ↔ HasNonzeroEigenvalues S ν := by
  rw [hasNonzeroEigenvalues_iff, hasNonzeroEigenvalues_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun hz ↦
    iff_congr (hasEigenvalue_iff_of_equiv' (eigenspaceLeftInvConjEquiv' S hBA hz)) Iff.rfl

private lemma hasSimpleNonzeroEigenvalues_leftInv_conj_iff' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {A : E₁ →L[ℂ] E₂} {B : E₂ →L[ℂ] E₁} {S : E₁ →L[ℂ] E₁} (hBA : ∀ u : E₁, B (A u) = u)
    {ν : ℕ → ℝ} :
    HasSimpleNonzeroEigenvalues (A ∘L S ∘L B) ν ↔ HasSimpleNonzeroEigenvalues S ν := by
  rw [hasSimpleNonzeroEigenvalues_iff, hasSimpleNonzeroEigenvalues_iff]
  refine and_congr (hasNonzeroEigenvalues_leftInv_conj_iff' hBA)
    (forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_)
  let e := eigenspaceLeftInvConjEquiv' S hBA hz
  exact imp_congr (hasEigenvalue_iff_of_equiv' e) (by rw [e.finrank_eq])

private lemma hasSimpleNonzeroEigenvalues_restrict_orthogonal_ker_iff' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {ν : ℕ → ℝ} (hT : IsSelfAdjoint T) :
    HasSimpleNonzeroEigenvalues
      (T.restrict (fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hT x)) ν ↔
      HasSimpleNonzeroEigenvalues T ν := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ
  let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  have hT_eq : T = K.subtypeL ∘L
      T.restrict (fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hT x) ∘L K.subtypeL† :=
    eq_subtypeL_conj_of_ker_orthogonal' _ (orth_ker_starProj_mem_ker' T)
  conv_rhs => rw [hT_eq]
  exact (hasSimpleNonzeroEigenvalues_leftInv_conj_iff' (adjoint_subtypeL_apply_coe' K)).symm

private lemma sq_nonneg_of_isSelfAdjoint' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    0 ≤ T ^ 2 := by
  have hpos : (T† ∘L T).IsPositive := isPositive_adjoint_comp_self T
  rwa [hT.adjoint_eq, ← mul_def, ← sq, ← nonneg_iff_isPositive] at hpos

end CoreTransferHelpers

/-! ### Main Theorem (Theorem 1.1) -/

section MainHankelTheorem

private lemma exists_canonical_core_triple {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto lam atTop (𝓝 0)) :
    ∃ (W W₁ R R₁ : ℓ² →L[ℂ] ℓ²) (p q q₀ : ℓ²),
      0 ≤ W ∧ IsSelfAdjoint W ∧ LinearMap.ker (W : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ∧
      IsCompactOperator W ∧ HasSimpleNonzeroEigenvalues W (fun k : ℕ ↦ lam k ^ 2) ∧
      W₁ = W - InnerProductSpace.rankOne ℂ p p ∧ 0 ≤ W₁ ∧ IsSelfAdjoint W₁ ∧
      IsCompactOperator W₁ ∧ HasSimpleNonzeroEigenvalues W₁ (fun k : ℕ ↦ μ k ^ 2) ∧
      R = signedPosSqrt W lam ∧ R₁ = signedPosSqrt W₁ μ ∧
      IsSelfAdjoint R ∧ IsSelfAdjoint R₁ ∧ IsCompactOperator R ∧ IsCompactOperator R₁ ∧
      LinearMap.ker (R : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ∧
      R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p ∧
      p = R q ∧ W.posSqrt q₀ = p ∧ ‖q‖ = ‖q₀‖ ∧
      HasSimpleNonzeroEigenvalues R lam ∧ HasSimpleNonzeroEigenvalues R₁ μ ∧
      IsAsymptoticallyStable (douglasSigmaAdj R R₁) := by
  have hlam_sq := tendsto_zero_iff_tendsto_sq_zero.mp hlam
  obtain ⟨W, W₁, p, hW_pos, hW_sa, hW_ker, hW_comp, hW_eig, hdiff_W, hW₁_pos, hW₁_sa, hW₁_comp,
    hW₁_eig, _⟩ := exists_borgTriple hinter hlam_sq
  let R := signedPosSqrt W lam; let R₁ := signedPosSqrt W₁ μ
  have hR_sa := isSelfAdjoint_signedPosSqrt hW_pos lam
  have hR₁_sa := isSelfAdjoint_signedPosSqrt hW₁_pos μ
  have hR_comp := isCompactOperator_signedPosSqrt hW_pos hW_comp lam
  have hR₁_comp := isCompactOperator_signedPosSqrt hW₁_pos hW₁_comp μ
  have hR_ker : LinearMap.ker (R : ℓ² →ₗ[ℂ] ℓ²) = ⊥ :=
    (ker_signedPosSqrt hW_pos lam).trans hW_ker
  have hR_eig := hasSimpleNonzeroEigenvalues_signedPosSqrt hW_pos hinter.injective_sq_lam
    hinter.lam_ne_zero hW_eig
  have hR₁_eig := hasSimpleNonzeroEigenvalues_signedPosSqrt hW₁_pos hinter.injective_sq_mu
    hinter.mu_ne_zero hW₁_eig
  have hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p := by
    rw [signedPosSqrt_sq hW_pos lam, signedPosSqrt_sq hW₁_pos μ, hdiff_W, sub_sub_cancel]
  obtain ⟨q₀, ⟨hq₀_eq, _, _⟩, _⟩ := exists_posSqrt_apply_eq_of_borgTriple hinter hlam_sq hW_pos
    hW_comp hW_ker hW_eig hdiff_W hW₁_eig.hasNonzeroEigenvalues
  obtain ⟨q, hq⟩ := (mem_range_signedPosSqrt_iff hW_pos lam p).mpr ⟨q₀, hq₀_eq⟩
  have hnorm : ‖q‖ = ‖q₀‖ := norm_eq_of_signedPosSqrt_apply_eq hW_pos hW_ker lam hq hq₀_eq
  have hstab := (isCyclicVector_sq_and_isAsymptoticallyStable_douglasSigmaAdj hR_sa hR₁_sa hR_comp
    hR₁_comp hR_ker hdiff hq.symm hR_eig.hasNonzeroEigenvalues hR₁_eig.hasNonzeroEigenvalues
    hinter).2
  exact ⟨W, W₁, R, R₁, p, q, q₀, hW_pos, hW_sa, hW_ker, hW_comp, hW_eig, hdiff_W, hW₁_pos, hW₁_sa,
    hW₁_comp, hW₁_eig, rfl, rfl, hR_sa, hR₁_sa, hR_comp, hR₁_comp, hR_ker, hdiff, hq.symm, hq₀_eq,
    hnorm, hR_eig, hR₁_eig, hstab⟩

private lemma eq_constructedHankel_of_hankel {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto lam atTop (𝓝 0)) {R R₁ : ℓ² →L[ℂ] ℓ²} {p q : ℓ²}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hR_comp : IsCompactOperator R) (hR₁_comp : IsCompactOperator R₁)
    (hker : LinearMap.ker (R : ℓ² →ₗ[ℂ] ℓ²) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hR_eig : HasSimpleNonzeroEigenvalues R lam) (hR₁_eig : HasSimpleNonzeroEigenvalues R₁ μ)
    (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁)) {Γ' : ℓ² →L[ℂ] ℓ²}
    (hsa' : IsSelfAdjoint Γ') (hcomp' : IsCompactOperator Γ') (hΓ' : IsHankel Γ')
    (hlam' : HasSimpleNonzeroEigenvalues Γ' lam)
    (hμ' : HasSimpleNonzeroEigenvalues (Γ' ∘L forwardShift) μ) :
    ∃ U : ℓ² ≃ₗᵢ[ℂ] (LinearMap.ker (Γ' : ℓ² →ₗ[ℂ] ℓ²))ᗮ,
      IsHankelCoreUnitary Γ' R R₁ U ∧
      Γ' = constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab := by
  have hlam_sq := tendsto_zero_iff_tendsto_sq_zero.mp hlam
  let K' := (LinearMap.ker (Γ' : ℓ² →ₗ[ℂ] ℓ²))ᗮ
  let : CompleteSpace K' := Submodule.instOrthogonalCompleteSpace _
  let hinv' : ∀ x ∈ K', Γ' x ∈ K' := fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hsa' x
  let hinv₁' : ∀ x ∈ K', (Γ' ∘L forwardShift) x ∈ K' :=
    fun x _ ↦ hΓ'.comp_forwardShift_apply_mem_orthogonal_ker hsa' x
  let R' : K' →L[ℂ] K' := Γ'.restrict hinv'
  let R₁' : K' →L[ℂ] K' := (Γ' ∘L forwardShift).restrict hinv₁'
  let p' : K' := ⟨Γ' (stdBasisVec 0), apply_mem_orthogonal_ker_of_isSelfAdjoint hsa' _⟩
  have hR'_sa : IsSelfAdjoint R' := isSelfAdjoint_restrict_sub hsa' hinv'
  have hR₁'_sa : IsSelfAdjoint R₁' :=
    isSelfAdjoint_restrict_sub (hΓ'.isSelfAdjoint_comp_forwardShift hsa') hinv₁'
  have hR'_comp : IsCompactOperator R' := isCompactOperator_restrict_sub hcomp' hinv'
  have hR₁'_comp : IsCompactOperator R₁' :=
    isCompactOperator_restrict_sub (hcomp'.comp_clm forwardShift) hinv₁'
  have hker' : LinearMap.ker (R' : K' →ₗ[ℂ] K') = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hmem : x.1 ∈ LinearMap.ker (Γ' : ℓ² →ₗ[ℂ] ℓ²) ⊓ K' := ⟨congrArg Subtype.val hx, x.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  have hdiff' : R' ^ 2 - R₁' ^ 2 = InnerProductSpace.rankOne ℂ p' p' :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      have hsq1 : ((R' ^ 2) x : ℓ²) = (Γ' ^ 2) x.1 := by simp [R', sq, mul_apply_eq_comp]
      have hsq2 : ((R₁' ^ 2) x : ℓ²) = ((Γ' ∘L forwardShift) ^ 2) x.1 := by
        simp [R₁', sq, mul_apply_eq_comp]
      change ((R' ^ 2) x : ℓ²) - ((R₁' ^ 2) x : ℓ²) = ⟪p', x⟫_ℂ • p'.1
      rw [hsq1, hsq2, hΓ'.comp_forwardShift_sq hsa', sub_apply, InnerProductSpace.rankOne_apply,
        sub_sub_cancel]; rfl
  have hΓ₁_conj : Γ' ∘L forwardShift = K'.subtypeL ∘L R₁' ∘L K'.subtypeL† :=
    eq_subtypeL_conj_of_ker_orthogonal' hinv₁' fun x ↦
      hΓ'.ker_le_ker_comp_forwardShift (orth_ker_starProj_mem_ker' Γ' x)
  have hR'_eig : HasSimpleNonzeroEigenvalues R' lam :=
    (hasSimpleNonzeroEigenvalues_restrict_orthogonal_ker_iff' hsa').mpr hlam'
  have hR₁'_eig : HasSimpleNonzeroEigenvalues R₁' μ := by
    rw [hΓ₁_conj] at hμ'
    exact (hasSimpleNonzeroEigenvalues_leftInv_conj_iff' (adjoint_subtypeL_apply_coe' K')).mp hμ'
  have hW_ker : LinearMap.ker ((R ^ 2 : ℓ² →L[ℂ] ℓ²) : ℓ² →ₗ[ℂ] ℓ²) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      rw [LinearMap.mem_ker, coe_coe, sq, mul_apply_eq_comp] at hx
      have hRx : R x = 0 := (LinearMap.ker_eq_bot.mp hker) (hx.trans (map_zero R).symm)
      exact (LinearMap.ker_eq_bot.mp hker) (hRx.trans (map_zero R).symm)
  have hW'_ker : LinearMap.ker ((R' ^ 2 : K' →L[ℂ] K') : K' →ₗ[ℂ] K') = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      rw [LinearMap.mem_ker, coe_coe, sq, mul_apply_eq_comp] at hx
      have hRx : R' x = 0 := (LinearMap.ker_eq_bot.mp hker') (hx.trans (map_zero R').symm)
      exact (LinearMap.ker_eq_bot.mp hker') (hRx.trans (map_zero R').symm)
  have hW_comp : IsCompactOperator ((R ^ 2 : ℓ² →L[ℂ] ℓ²) : ℓ² → ℓ²) := by
    have hfun : ((R ^ 2 : ℓ² →L[ℂ] ℓ²) : ℓ² → ℓ²) = R ∘ R := by
      ext x; simp [sq, mul_apply_eq_comp]
    rw [hfun]; exact hR_comp.clm_comp R
  have hW'_comp : IsCompactOperator ((R' ^ 2 : K' →L[ℂ] K') : K' → K') := by
    have hfun : ((R' ^ 2 : K' →L[ℂ] K') : K' → K') = R' ∘ R' := by
      ext x; simp [sq, mul_apply_eq_comp]
    rw [hfun]; exact hR'_comp.clm_comp R'
  have heq_sq := areTriplesUnitarilyEquivalent_of_borgTriple hinter hlam_sq
    (sq_nonneg_of_isSelfAdjoint' hR) hW_comp hW_ker
    (hR_eig.sq hR hinter.injective_sq_lam hinter.lam_ne_zero)
    (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hdiff).symm)
    ((hR₁_eig.sq hR₁ hinter.injective_sq_mu hinter.mu_ne_zero).hasNonzeroEigenvalues)
    (sq_nonneg_of_isSelfAdjoint' hR'_sa) hW'_comp hW'_ker
    (hR'_eig.sq hR'_sa hinter.injective_sq_lam hinter.lam_ne_zero)
    (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hdiff').symm)
    ((hR₁'_eig.sq hR₁'_sa hinter.injective_sq_mu hinter.mu_ne_zero).hasNonzeroEigenvalues)
  have heq := (areTriplesUnitarilyEquivalent_iff_sq hinter.injective_sq_lam hinter.lam_ne_zero
    hinter.injective_sq_mu hinter.mu_ne_zero hR hR_comp hR_eig.hasNonzeroEigenvalues
    hR₁ hR₁_comp hR₁_eig.hasNonzeroEigenvalues hR'_sa hR'_comp hR'_eig.hasNonzeroEigenvalues
    hR₁'_sa hR₁'_comp hR₁'_eig.hasNonzeroEigenvalues).mpr heq_sq
  obtain ⟨U, hUR, hUR₁, _⟩ := areTriplesUnitarilyEquivalent_iff.mp heq
  have hU : IsHankelCoreUnitary Γ' R R₁ U :=
    isHankelCoreUnitary_iff.mpr ⟨hinv', hinv₁', hUR, hUR₁⟩
  exact ⟨U, hU, eq_constructedHankel_of_isHankelCoreUnitary hR hR₁ hker hdiff hp hstab hΓ' hU⟩

/-- **Existence and uniqueness in Theorem 1.1.** Given real sequences
`(lam n)` and `(μ n)` satisfying the intertwining condition `|lam 0| > |μ 0| > |lam 1| > ... > 0`
with `lam n → 0` (which automatically forces `μ n → 0`), there exists a unique compact
self-adjoint Hankel operator `Γ` on `ℓ²(ℕ, ℂ)` whose nonzero eigenvalues are simple and coincide
with `lam` and whose shifted truncation `Γ ∘L forwardShift` has simple nonzero eigenvalues `μ`. -/
theorem existsUnique_hankel_of_isIntertwiningPair {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto lam atTop (𝓝 0)) :
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ IsCompactOperator Γ ∧ IsHankel Γ ∧
      HasSimpleNonzeroEigenvalues Γ lam ∧
      HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) μ := by
  obtain ⟨_, _, R, R₁, p, q, _, _, _, _, _, _, _, _, _, _, _, _, _, hR_sa, hR₁_sa, hR_comp,
    hR₁_comp, hR_ker, hdiff, hp, _, _, hR_eig, hR₁_eig, hstab⟩ :=
    exists_canonical_core_triple hinter hlam
  let Γ₀ := constructedHankel R R₁ q hR_sa hR₁_sa hR_ker hdiff hp hstab
  let V₀ := constructedHankelUnitary R R₁ q hR_sa hR₁_sa hR_ker hdiff hp hstab
  let K₀ := (LinearMap.ker (Γ₀ : ℓ² →ₗ[ℂ] ℓ²))ᗮ
  let : CompleteSpace K₀ := Submodule.instOrthogonalCompleteSpace _
  have hsa₀ : IsSelfAdjoint Γ₀ := isSelfAdjoint_constructedHankel hR_sa hR₁_sa hR_ker hdiff hp hstab
  have hΓ₀ : IsHankel Γ₀ := isHankel_constructedHankel hR_sa hR₁_sa hR_ker hdiff hp hstab
  have hV₀ : IsHankelCoreUnitary Γ₀ R R₁ V₀ :=
    isHankelCoreUnitary_constructedHankel hR_sa hR₁_sa hR_ker hdiff hp hstab
  have hΓ₀_eq : Γ₀ = K₀.subtypeL ∘L ((V₀ : _ →L[ℂ] K₀) ∘L R ∘L (V₀.symm : K₀ →L[ℂ] _)) ∘L
      K₀.subtypeL† := by rw [show Γ₀ = _ from hV₀.eq_subtypeL_conj]; ext; rfl
  have hΓ₀_S_eq : Γ₀ ∘L forwardShift =
      K₀.subtypeL ∘L ((V₀ : _ →L[ℂ] K₀) ∘L R₁ ∘L (V₀.symm : K₀ →L[ℂ] _)) ∘L K₀.subtypeL† := by
    rw [show Γ₀ ∘L forwardShift = _ from hV₀.comp_forwardShift_eq_subtypeL_conj hΓ₀]; ext; rfl
  have hcomp₀ : IsCompactOperator Γ₀ := by
    rw [hΓ₀_eq]; exact isCompactOperator_conj_clm (isCompactOperator_conj_clm hR_comp _ _) _ _
  have hlam₀ : HasSimpleNonzeroEigenvalues Γ₀ lam := by
    rw [hΓ₀_eq]
    exact (hasSimpleNonzeroEigenvalues_leftInv_conj_iff' (adjoint_subtypeL_apply_coe' K₀)).mpr
      ((hasSimpleNonzeroEigenvalues_conj_iff V₀).mpr hR_eig)
  have hμ₀ : HasSimpleNonzeroEigenvalues (Γ₀ ∘L forwardShift) μ := by
    rw [hΓ₀_S_eq]
    exact (hasSimpleNonzeroEigenvalues_leftInv_conj_iff' (adjoint_subtypeL_apply_coe' K₀)).mpr
      ((hasSimpleNonzeroEigenvalues_conj_iff V₀).mpr hR₁_eig)
  exact ⟨Γ₀, ⟨hsa₀, hcomp₀, hΓ₀, hlam₀, hμ₀⟩, fun Γ' ⟨hsa', hcomp', hΓ', hlam', hμ'⟩ ↦ by
    obtain ⟨_, _, heq⟩ := eq_constructedHankel_of_hankel hinter hlam hR_sa hR₁_sa hR_comp hR₁_comp
      hR_ker hdiff hp hR_eig hR₁_eig hstab hsa' hcomp' hΓ' hlam' hμ'
    exact heq⟩

/-- **Trivial-kernel criterion in Theorem 1.1.** For the compact self-adjoint
Hankel operator `Γ` realizing `(lam, μ)`, `ker Γ = ⊥` holds if and only if both series
`∑ (1 - μ_j^2 / lam_j^2)` and `∑ (μ_j^2 / lam_{j+1}^2 - 1)` diverge to `+∞`. -/
theorem ker_hankel_eq_bot_iff_of_isIntertwiningPair {lam μ : ℕ → ℝ}
    (hinter : IsIntertwiningPair lam μ) (hlam : Tendsto lam atTop (𝓝 0)) {Γ : ℓ² →L[ℂ] ℓ²}
    (hsa : IsSelfAdjoint Γ) (hcomp : IsCompactOperator Γ) (hΓ : IsHankel Γ)
    (hlam_eig : HasSimpleNonzeroEigenvalues Γ lam)
    (hμ_eig : HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) μ) :
    LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ↔
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (μ j ^ 2 / lam (j + 1) ^ 2 - 1))
        atTop atTop := by
  have hlam_sq := tendsto_zero_iff_tendsto_sq_zero.mp hlam
  obtain ⟨W, W₁, R, R₁, p, q, q₀, hW_pos, _, hW_ker, hW_comp, hW_eig, hdiff_W, _, _, _, hW₁_eig,
    hR_eq, _, hR_sa, hR₁_sa, hR_comp, hR₁_comp, hR_ker, hdiff, hp, hq₀_eq, hnorm, hR_eig, hR₁_eig,
    hstab⟩ := exists_canonical_core_triple hinter hlam
  obtain ⟨U, hU, _⟩ := eq_constructedHankel_of_hankel hinter hlam hR_sa hR₁_sa hR_comp hR₁_comp
    hR_ker hdiff hp hR_eig hR₁_eig hstab hsa hcomp hΓ hlam_eig hμ_eig
  rw [ker_eq_bot_iff_of_isHankelCoreUnitary hR_sa hR₁_sa hR_ker hdiff hp hstab hΓ hU]
  have hcrit1 : ‖q‖ = 1 ↔
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop := by
    rw [← exists_posSqrt_apply_eq_norm_one_iff_of_borgTriple hinter hlam_sq hW_pos hW_comp hW_ker
      hW_eig hdiff_W hW₁_eig.hasNonzeroEigenvalues]
    refine ⟨fun hq1 ↦ ⟨q₀, hq₀_eq, hnorm ▸ hq1⟩, fun ⟨q', hq', hq'1⟩ ↦ ?_⟩
    have hker_s : LinearMap.ker (W.posSqrt : ℓ² →ₗ[ℂ] ℓ²) = ⊥ := by rwa [ker_posSqrt hW_pos]
    have hqq' : q' = q₀ := (LinearMap.ker_eq_bot.mp hker_s) (hq'.trans hq₀_eq.symm)
    rw [hnorm, ← hqq', hq'1]
  have hcrit2 :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop →
      (q ∉ LinearMap.range (R : ℓ² →ₗ[ℂ] ℓ²) ↔
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (μ j ^ 2 / lam (j + 1) ^ 2 - 1))
          atTop atTop) := fun hker1 ↦ by
    have hmem : q ∉ LinearMap.range (R : ℓ² →ₗ[ℂ] ℓ²) ↔
        p ∉ LinearMap.range (W : ℓ² →ₗ[ℂ] ℓ²) := by
      have h1 := mem_range_iff_mem_range_sq_of_apply_eq hR_ker hp.symm
      rw [show ((R : ℓ² →ₗ[ℂ] ℓ²) ^ 2) = (W : ℓ² →ₗ[ℂ] ℓ²) by
        change ((R ^ 2 : ℓ² →L[ℂ] ℓ²) : ℓ² →ₗ[ℂ] ℓ²) = (W : ℓ² →ₗ[ℂ] ℓ²)
        rw [hR_eq, signedPosSqrt_sq hW_pos lam]] at h1
      exact not_congr h1
    exact hmem.trans (notMem_range_iff_of_borgTriple hinter hlam_sq hW_pos hW_comp hW_ker hW_eig
      hdiff_W hW₁_eig.hasNonzeroEigenvalues hker1)
  exact ⟨fun ⟨hq1, hqn⟩ ↦ let h1 := hcrit1.mp hq1; ⟨h1, (hcrit2 h1).mp hqn⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hcrit1.mpr h1, (hcrit2 h1).mpr h2⟩⟩

/-- **Main Theorem (Theorem 1.1, ).** Complete existence, uniqueness, and
trivial-kernel spectral characterization for compact self-adjoint Hankel operators realizing an
intertwining pair `(lam, μ)` with `lam n → 0`. -/
theorem main_theorem {lam μ : ℕ → ℝ} (hinter : IsIntertwiningPair lam μ)
    (hlam : Tendsto lam atTop (𝓝 0)) :
    (∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ IsCompactOperator Γ ∧ IsHankel Γ ∧
      HasSimpleNonzeroEigenvalues Γ lam ∧
      HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) μ) ∧
    (∀ Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ → IsCompactOperator Γ → IsHankel Γ →
      HasSimpleNonzeroEigenvalues Γ lam → HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) μ →
      (LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ ↔
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - μ j ^ 2 / lam j ^ 2)) atTop atTop ∧
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (μ j ^ 2 / lam (j + 1) ^ 2 - 1))
          atTop atTop)) :=
  ⟨existsUnique_hankel_of_isIntertwiningPair hinter hlam, fun _ hsa hcomp hΓ hlam_e hμ_e ↦
    ker_hankel_eq_bot_iff_of_isIntertwiningPair hinter hlam hsa hcomp hΓ hlam_e hμ_e⟩

end MainHankelTheorem

/-! ### Concrete Infinite-Dimensional Rational-Sequence Witnesses -/

section ConcreteWitnesses

/-- Witness 1 (`ker Γ = ⊥`, alternating signs): `λ_n = (-1)^n / (2n + 1)` and
`μ_n = 1 / (2n + 2)` (`n : ℕ`). -/
def altHarmonicLam (n : ℕ) : ℝ := (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)

/-- Shifted truncation eigenvalues `μ_n = 1 / (2n + 2)` for Witness 1. -/
def altHarmonicMu (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 2)

@[simp]
theorem abs_altHarmonicLam (n : ℕ) : |altHarmonicLam n| = 1 / (2 * (n : ℝ) + 1) := by
  rw [altHarmonicLam, abs_div, abs_neg_one_pow, abs_of_pos (by positivity)]

@[simp]
theorem abs_altHarmonicMu (n : ℕ) : |altHarmonicMu n| = 1 / (2 * (n : ℝ) + 2) := by
  rw [altHarmonicMu, abs_of_pos (by positivity)]

/-- `altHarmonicLam` and `altHarmonicMu` satisfy the intertwining hypothesis and `λ_n → 0`,
producing a unique compact self-adjoint Hankel operator `Γ` with `ker Γ = ⊥`. -/
theorem main_theorem_witness_ker_bot :
    IsIntertwiningPair altHarmonicLam altHarmonicMu ∧
    Tendsto altHarmonicLam atTop (𝓝 0) ∧
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ IsCompactOperator Γ ∧ IsHankel Γ ∧
      HasSimpleNonzeroEigenvalues Γ altHarmonicLam ∧
      HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) altHarmonicMu ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) = ⊥ := by
  have hinter : IsIntertwiningPair altHarmonicLam altHarmonicMu :=
    isIntertwiningPair_iff.mpr fun n ↦ by
      rw [abs_altHarmonicLam, abs_altHarmonicMu, abs_altHarmonicLam]; push_cast
      refine ⟨by positivity, ?_, ?_⟩ <;>
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hlam : Tendsto altHarmonicLam atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_altHarmonicLam]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hser1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (1 - altHarmonicMu j ^ 2 / altHarmonicLam j ^ 2)) atTop atTop := by
    have hcomp : ∀ j : ℕ, (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1)) ≤
        1 - altHarmonicMu j ^ 2 / altHarmonicLam j ^ 2 := fun j ↦ by
      rw [← sq_abs (altHarmonicMu j), ← sq_abs (altHarmonicLam j), abs_altHarmonicMu,
        abs_altHarmonicLam]
      have h1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hcalc : 1 - (1 / (2 * (j : ℝ) + 2)) ^ 2 / (1 / (2 * (j : ℝ) + 1)) ^ 2 =
          (4 * (j : ℝ) + 3) / (2 * (j : ℝ) + 2) ^ 2 := by field_simp [h1.ne', h2.ne']; ring
      rw [hcalc, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact tendsto_atTop_mono (fun N ↦ by
      simpa only [Finset.mul_sum] using Finset.sum_le_sum fun j _ ↦ hcomp j)
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num))
  have hser2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (altHarmonicMu j ^ 2 / altHarmonicLam (j + 1) ^ 2 - 1)) atTop atTop := by
    have hcomp : ∀ j : ℕ, (1 / ((j : ℝ) + 1)) ≤
        altHarmonicMu j ^ 2 / altHarmonicLam (j + 1) ^ 2 - 1 := fun j ↦ by
      rw [← sq_abs (altHarmonicMu j), ← sq_abs (altHarmonicLam (j + 1)), abs_altHarmonicMu,
        abs_altHarmonicLam]; push_cast
      have h2 : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
      have h3 : (0 : ℝ) < 2 * ((j : ℝ) + 1) + 1 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hcalc : (1 / (2 * (j : ℝ) + 2)) ^ 2 / (1 / (2 * ((j : ℝ) + 1) + 1)) ^ 2 - 1 =
          (4 * (j : ℝ) + 5) / (2 * (j : ℝ) + 2) ^ 2 := by field_simp [h2.ne', h3.ne']; ring
      rw [hcalc, div_le_div_iff₀ hj (by positivity)]
      nlinarith
    exact tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun j _ ↦ hcomp j)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨⟨Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e⟩, huniq⟩, hker_iff⟩ := main_theorem hinter hlam
  exact ⟨hinter, hlam, Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e,
      (hker_iff Γ hsa hcomp hΓ hlam_e hμ_e).mpr ⟨hser1, hser2⟩⟩,
    fun Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e', _⟩ ↦ huniq Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e'⟩⟩

/-- Witness 2 (`ker Γ ≠ ⊥`, first series converges): `λ_n = (1 / 2) ^ n` and
`μ_n = (1 - (1 / 4) ^ (n + 1)) * (1 / 2) ^ n`. -/
def geomSubLam (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- Shifted truncation eigenvalues `μ_n = (1 - (1 / 4) ^ (n + 1)) * (1 / 2) ^ n` for Witness 2. -/
def geomSubMu (n : ℕ) : ℝ := (1 - (1 / 4 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ n

/-- `geomSubLam` and `geomSubMu` yield a unique compact self-adjoint Hankel operator `Γ` with
nontrivial kernel (`ker Γ ≠ ⊥`) because `∑ (1 - μ_j^2 / λ_j^2)` converges. -/
theorem main_theorem_witness_ker_ne_bot_series_one_conv :
    IsIntertwiningPair geomSubLam geomSubMu ∧
    Tendsto geomSubLam atTop (𝓝 0) ∧
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ IsCompactOperator Γ ∧ IsHankel Γ ∧
      HasSimpleNonzeroEigenvalues Γ geomSubLam ∧
      HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) geomSubMu ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := by
  have hq4 : ∀ n : ℕ, (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := fun n ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (Nat.le_add_left 1 n)).trans_eq (pow_one _)
  have hinter : IsIntertwiningPair geomSubLam geomSubMu :=
    isIntertwiningPair_iff.mpr fun n ↦ by
      have h4p : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
      have h2p : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have h1m : 0 < 1 - (1 / 4 : ℝ) ^ (n + 1) := by linarith [hq4 n]
      dsimp only [geomSubLam, geomSubMu]
      rw [abs_of_pos (mul_pos h1m h2p), abs_of_pos h2p,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)), pow_succ' (1 / 2 : ℝ) n]
      refine ⟨mul_pos h1m h2p, ?_, ?_⟩ <;> nlinarith [hq4 n]
  have hlam : Tendsto geomSubLam atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum1 : Summable (fun j : ℕ ↦ 1 - geomSubMu j ^ 2 / geomSubLam j ^ 2) := by
    have hgeom : Summable (fun j : ℕ ↦ 2 * (1 / 4 : ℝ) ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective).mul_left 2
    refine Summable.of_nonneg_of_le
      (fun j ↦ sub_nonneg.mpr
        ((div_le_one (hinter.sq_lam_pos j)).mpr (hinter.sq_mu_lt_sq_lam j).le))
      (fun j ↦ ?_) hgeom
    rw [← div_pow, geomSubMu, geomSubLam,
      mul_div_cancel_right₀ _ (by positivity : (1 / 2 : ℝ) ^ j ≠ 0)]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) ^ (j + 1))]
  obtain ⟨⟨Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e⟩, huniq⟩, hker_iff⟩ := main_theorem hinter hlam
  have hnot : LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := fun hbot ↦ by
    obtain ⟨htop, _⟩ := (hker_iff Γ hsa hcomp hΓ hlam_e hμ_e).mp hbot
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htop
      ((∑' j : ℕ, (1 - geomSubMu j ^ 2 / geomSubLam j ^ 2)) + 1))
    linarith [hN N le_rfl, hsum1.sum_le_tsum (Finset.range N) fun j _ ↦
      sub_nonneg.mpr ((div_le_one (hinter.sq_lam_pos j)).mpr (hinter.sq_mu_lt_sq_lam j).le)]
  exact ⟨hinter, hlam, Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e, hnot⟩,
    fun Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e', _⟩ ↦ huniq Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e'⟩⟩

/-- Witness 3 (`ker Γ ≠ ⊥`, first series diverges, second series converges): `λ_n = (1 / 2) ^ n`
and `μ_n = (1 + (1 / 4) ^ (n + 1)) * (1 / 2) ^ (n + 1)`. -/
def geomAddLam (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- Shifted truncation eigenvalues `μ_n = (1 + (1 / 4) ^ (n + 1)) * (1 / 2) ^ (n + 1)` for
Witness 3. -/
def geomAddMu (n : ℕ) : ℝ := (1 + (1 / 4 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 1)

/-- `geomAddLam` and `geomAddMu` satisfy the intertwining condition and `λ_n → 0`, have divergent
first trivial-kernel series, yet yield a unique compact self-adjoint Hankel operator `Γ` with
`ker Γ ≠ ⊥` because `∑ (μ_j^2 / λ_{j+1}^2 - 1)` converges. -/
theorem main_theorem_witness_ker_ne_bot_series_two_conv :
    IsIntertwiningPair geomAddLam geomAddMu ∧
    Tendsto geomAddLam atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 - geomAddMu j ^ 2 / geomAddLam j ^ 2))
      atTop atTop ∧
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ IsCompactOperator Γ ∧ IsHankel Γ ∧
      HasSimpleNonzeroEigenvalues Γ geomAddLam ∧
      HasSimpleNonzeroEigenvalues (Γ ∘L forwardShift) geomAddMu ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := by
  have hq4 : ∀ n : ℕ, (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := fun n ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (Nat.le_add_left 1 n)).trans_eq (pow_one _)
  have hinter : IsIntertwiningPair geomAddLam geomAddMu :=
    isIntertwiningPair_iff.mpr fun n ↦ by
      have h4p : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
      have h2p : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have h2sp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have h1p : 0 < 1 + (1 / 4 : ℝ) ^ (n + 1) := by positivity
      dsimp only [geomAddLam, geomAddMu]
      rw [abs_of_pos (mul_pos h1p h2sp), abs_of_pos h2p, abs_of_pos h2sp, pow_succ' (1 / 2 : ℝ) n]
      refine ⟨mul_pos h1p (by positivity), ?_, ?_⟩ <;> nlinarith [hq4 n]
  have hlam : Tendsto geomAddLam atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hser1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (1 - geomAddMu j ^ 2 / geomAddLam j ^ 2)) atTop atTop := by
    have hterm : ∀ j : ℕ, (39 / 64 : ℝ) ≤ 1 - geomAddMu j ^ 2 / geomAddLam j ^ 2 := fun j ↦ by
      rw [← div_pow, geomAddMu, geomAddLam, pow_succ' (1 / 2 : ℝ) j,
        show ((1 + (1 / 4 : ℝ) ^ (j + 1)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)) / (1 / 2 : ℝ) ^ j =
          (1 + (1 / 4 : ℝ) ^ (j + 1)) / 2 by field_simp]
      have hle : (1 + (1 / 4 : ℝ) ^ (j + 1)) / 2 ≤ 5 / 8 := by linarith [hq4 j]
      have hnn : 0 ≤ (1 + (1 / 4 : ℝ) ^ (j + 1)) / 2 := by positivity
      linarith [(sq_le_sq₀ hnn (by norm_num : (0 : ℝ) ≤ 5 / 8)).mpr hle]
    have hbd : ∀ N : ℕ, (N : ℝ) * (39 / 64 : ℝ) ≤
        ∑ j ∈ Finset.range N, (1 - geomAddMu j ^ 2 / geomAddLam j ^ 2) := fun N ↦ by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hterm j
    exact tendsto_atTop_mono hbd
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 39 / 64))
  have hsum2 : Summable (fun j : ℕ ↦ geomAddMu j ^ 2 / geomAddLam (j + 1) ^ 2 - 1) := by
    have hgeom : Summable (fun j : ℕ ↦ 3 * (1 / 4 : ℝ) ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective).mul_left 3
    refine Summable.of_nonneg_of_le
      (fun j ↦ sub_nonneg.mpr ((one_le_div (hinter.sq_lam_pos (j + 1))).mpr
        (hinter.sq_lam_succ_lt_sq_mu j).le))
      (fun j ↦ ?_) hgeom
    rw [← div_pow, geomAddMu, geomAddLam,
      mul_div_cancel_right₀ _ (by positivity : (1 / 2 : ℝ) ^ (j + 1) ≠ 0)]
    have hle : ((1 / 4 : ℝ) ^ (j + 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ (j + 1) := by
      nlinarith [hq4 j, show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (j + 1) by positivity]
    linarith
  obtain ⟨⟨Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e⟩, huniq⟩, hker_iff⟩ := main_theorem hinter hlam
  have hnot : LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := fun hbot ↦ by
    obtain ⟨_, htop⟩ := (hker_iff Γ hsa hcomp hΓ hlam_e hμ_e).mp hbot
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htop
      ((∑' j : ℕ, (geomAddMu j ^ 2 / geomAddLam (j + 1) ^ 2 - 1)) + 1))
    linarith [hN N le_rfl, hsum2.sum_le_tsum (Finset.range N) fun j _ ↦
      sub_nonneg.mpr ((one_le_div (hinter.sq_lam_pos (j + 1))).mpr
        (hinter.sq_lam_succ_lt_sq_mu j).le)]
  exact ⟨hinter, hlam, hser1, Γ, ⟨hsa, hcomp, hΓ, hlam_e, hμ_e, hnot⟩,
    fun Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e', _⟩ ↦ huniq Γ' ⟨hsa', hcomp', hΓ', hlam_e', hμ_e'⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2203_10650

end
