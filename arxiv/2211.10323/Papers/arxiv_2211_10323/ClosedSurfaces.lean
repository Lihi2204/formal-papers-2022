module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.SphereCharacterization

import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

/-!
# Closed Surfaces, Slice Charts, and Curvature Invariance

This module develops the embedded submanifold infrastructure needed for Section 4 of Marco Antônio
do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **`IsClosedSurface`**: nonempty, compact, connected, smooth (`C^∞`) `2`-dimensional embedded
   submanifold of `ℝ³` without boundary.
2. **Slice-chart regular parametrizations (`exists_sliceChart_param`)**: extraction around any
   `p ∈ S` of a `C²` regular parametrization `φ : Metric.ball 0 δ → S ∩ W` with continuous local
   inverse `τ : W → ℝ²`.
3. **Curvature invariance (`gaussCurvature_eq_of_submanifold`)**: Euclidean Gaussian curvature is
   independent of the choice of `C²` regular local parametrization around `q ∈ S`.

## Main declarations

- `Papers.arxiv_2211_10323.IsClosedSurface`,
  `Papers.arxiv_2211_10323.isClosedSurface_def`
- `Papers.arxiv_2211_10323.exists_sliceChart_param`
- `Papers.arxiv_2211_10323.gaussCurvature_eq_of_submanifold`

## Source correspondence

- `arXiv:2211.10323`, Section 4 (closed surface and ovaloid setup following `\ref{teo:inv_cp}`):
  `IsClosedSurface`, `exists_sliceChart_param`, `gaussCurvature_eq_of_submanifold`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section ClosedSurfaces

/-- A **closed surface** in `ℝ³` is a nonempty, compact, connected, smooth (`C^∞`) `2`-dimensional
embedded submanifold without boundary. -/
@[expose] def IsClosedSurface (S : Set ℝ³) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 S

/-- Definitional unfolding of `IsClosedSurface`. -/
theorem isClosedSurface_def (S : Set ℝ³) :
    IsClosedSurface S =
      (S.Nonempty ∧ IsCompact S ∧ IsConnected S ∧
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 S) := rfl

/-- Nonemptiness of a closed surface. -/
theorem IsClosedSurface.nonempty {S : Set ℝ³} (hS : IsClosedSurface S) : S.Nonempty := hS.1

/-- Compactness of a closed surface. -/
theorem IsClosedSurface.isCompact {S : Set ℝ³} (hS : IsClosedSurface S) : IsCompact S := hS.2.1

/-- Closedness of a closed surface in `ℝ³`. -/
theorem IsClosedSurface.isClosed {S : Set ℝ³} (hS : IsClosedSurface S) : IsClosed S :=
  hS.isCompact.isClosed

/-- Connectedness of a closed surface. -/
theorem IsClosedSurface.isConnected {S : Set ℝ³} (hS : IsClosedSurface S) : IsConnected S :=
  hS.2.2.1

/-- Embedded smooth `2`-submanifold structure of a closed surface. -/
theorem IsClosedSurface.isEmbeddedSubmanifold {S : Set ℝ³} (hS : IsClosedSurface S) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 S := hS.2.2.2

/-- Local slice-chart regular parametrization of a `C^r` (`2 ≤ r`) `2`-dimensional embedded
submanifold `S ⊆ ℝ³` around `p ∈ S`: yields `φ : ℝ² → ℝ³`, a radius `δ > 0`, and an open
neighborhood `W` of `p` in `ℝ³` such that `φ` maps `Metric.ball 0 δ` homeomorphically and
regularly (`C^2` on `Metric.ball 0 δ` with `normalCross φ u ≠ 0`) onto `S ∩ W`. -/
theorem exists_sliceChart_param {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {p : ℝ³} (hp : p ∈ S) :
    ∃ (φ : ℝ² → ℝ³) (δ : ℝ) (W : Set ℝ³),
      0 < δ ∧ IsOpen W ∧ p ∈ W ∧ φ 0 = p ∧
      (∀ u ∈ Metric.ball (0 : ℝ²) δ, ContDiffAt ℝ 2 φ u) ∧
      (∀ u ∈ Metric.ball (0 : ℝ²) δ, normalCross φ u ≠ 0) ∧
      Set.BijOn φ (Metric.ball (0 : ℝ²) δ) (S ∩ W) ∧
      ∃ τ : ℝ³ → ℝ², ContinuousOn τ W ∧
        (∀ u ∈ Metric.ball (0 : ℝ²) δ, τ (φ u) = u) ∧
        (∀ z ∈ S ∩ W, φ (τ z) = z) := by
  obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) r 2 S).mp hS
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ := he_charts p hp
  let F2 := Fin 2 → ℝ
  let F1 := Fin (Module.finrank ℝ ℝ³ - 2) → ℝ
  let toE : ℝ² ≃L[ℝ] F2 := (WithLp.linearEquiv 2 ℝ F2).toContinuousLinearEquiv
  let q₁ : F2 := (e p).1
  have hqp2 : (e p).2 = 0 := (hslice p hpsrc).mp hp
  have heq : (q₁, (0 : F1)) = e p := Prod.ext rfl hqp2.symm
  have hqtgt : (q₁, (0 : F1)) ∈ e.target := heq ▸ e.map_source hpsrc
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hq₁U₁, h0U₂, hU_sub⟩ :=
    isOpen_prod_iff.mp e.open_target q₁ (0 : F1) hqtgt
  let aff : ℝ² ≃ₜ F2 := toE.toHomeomorph.trans (Homeomorph.addRight q₁)
  have haff0 : aff 0 = q₁ := by simp [aff]
  let V : Set ℝ² := aff ⁻¹' U₁
  have hV_open : IsOpen V := hU₁_open.preimage aff.continuous
  have h0V : (0 : ℝ²) ∈ V := by simpa [V, haff0] using hq₁U₁
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  let B : Set ℝ² := Metric.ball 0 δ
  let U₁' : Set F2 := aff '' B
  have hU₁'_open : IsOpen U₁' := aff.isOpenMap _ Metric.isOpen_ball
  have hU₁'_sub : U₁' ⊆ U₁ := Set.image_subset_iff.mpr hball_sub
  let W : Set ℝ³ := e.source ∩ e ⁻¹' (U₁' ×ˢ U₂)
  have hW_open : IsOpen W :=
    e.continuousOn.isOpen_inter_preimage e.open_source (hU₁'_open.prod hU₂_open)
  have hpW : p ∈ W := by
    refine ⟨hpsrc, ?_⟩
    rw [Set.mem_preimage, ← heq]
    exact ⟨⟨0, Metric.mem_ball_self hδ_pos, haff0⟩, h0U₂⟩
  let g : ℝ² → F2 × F1 := fun u ↦ (toE u + q₁, 0)
  let φ : ℝ² → ℝ³ := fun u ↦ e.symm (g u)
  let τ : ℝ³ → ℝ² := fun z ↦ toE.symm ((e z).1 - q₁)
  have hg_mem : ∀ u ∈ B, g u ∈ U₁' ×ˢ U₂ := fun u hu ↦
    ⟨⟨u, hu, rfl⟩, h0U₂⟩
  have hg_tgt : ∀ u ∈ B, g u ∈ e.target := fun u hu ↦
    hU_sub (Set.prod_mono_left hU₁'_sub (hg_mem u hu))
  have hφ_cd : ∀ u ∈ B, ContDiffAt ℝ 2 φ u := fun u hu ↦ by
    have hes_cd : ContDiffAt ℝ 2 e.symm (g u) :=
      contMDiffAt_iff_contDiffAt.mp
        ((hesymm.contMDiffAt (e.open_target.mem_nhds (hg_tgt u hu))).of_le hr)
    have hg_cd : ContDiffAt ℝ 2 g u :=
      ((toE.contDiff.add contDiff_const).prodMk contDiff_const).contDiffAt
    exact hes_cd.comp u hg_cd
  have hφ_nc : ∀ u ∈ B, normalCross φ u ≠ 0 := fun u hu ↦ by
    rw [← injective_fderiv_iff_normalCross_ne_zero]
    have htgt : g u ∈ e.target := hg_tgt u hu
    have hsrc : φ u ∈ e.source := e.map_target htgt
    have hcont_g : Continuous g := (toE.continuous.add continuous_const).prodMk continuous_const
    have hev : (fun w ↦ (e (φ w)).1 - q₁) =ᶠ[𝓝 u] toE := by
      have hnh : ∀ᶠ w in 𝓝 u, g w ∈ e.target :=
        hcont_g.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htgt)
      filter_upwards [hnh] with w hw
      dsimp [φ]
      rw [e.right_inv hw]
      simp [g]
    have he_cd : ContDiffAt ℝ 2 e (φ u) :=
      contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hsrc)).of_le hr)
    have h1_cd : ContDiffAt ℝ 2 (fun z ↦ (e z).1 - q₁) (φ u) :=
      (contDiffAt_fst.comp (φ u) he_cd).sub contDiffAt_const
    have hd_comp : HasFDerivAt (fun w ↦ (e (φ w)).1 - q₁)
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) (φ u)).comp (fderiv ℝ φ u)) u :=
      (h1_cd.differentiableAt (by norm_num)).hasFDerivAt.comp u
        ((hφ_cd u hu).differentiableAt (by norm_num)).hasFDerivAt
    have hd_toE : HasFDerivAt (fun w ↦ (e (φ w)).1 - q₁) toE.toContinuousLinearMap u :=
      toE.hasFDerivAt.congr_of_eventuallyEq hev
    have heq_d := hd_comp.unique hd_toE
    intro v₁ v₂ hv
    apply toE.injective
    have happ : ((fderiv ℝ (fun z ↦ (e z).1 - q₁) (φ u)).comp (fderiv ℝ φ u)) v₁ =
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) (φ u)).comp (fderiv ℝ φ u)) v₂ := by
      simp only [ContinuousLinearMap.comp_apply, hv]
    rwa [heq_d] at happ
  have hτ_φ : ∀ u ∈ B, τ (φ u) = u := fun u hu ↦ by
    dsimp [τ, φ]
    rw [e.right_inv (hg_tgt u hu)]
    simp [g]
  have hφ_τ : ∀ z ∈ S ∩ W, φ (τ z) = z := fun z ⟨hzS, hzsrc, _⟩ ↦ by
    dsimp [φ, g, τ]
    rw [toE.apply_symm_apply, sub_add_cancel]
    have h2 : (e z).2 = 0 := (hslice z hzsrc).mp hzS
    have hpair : ((e z).1, (0 : F1)) = e z := Prod.ext rfl h2.symm
    rw [hpair, e.left_inv hzsrc]
  refine ⟨φ, δ, W, hδ_pos, hW_open, hpW, by dsimp [φ, g]; simp [heq, e.left_inv hpsrc],
    hφ_cd, hφ_nc, ⟨?_, ?_, ?_⟩, τ, ?_, hτ_φ, hφ_τ⟩
  · intro u hu
    have htgt := hg_tgt u hu
    have hsrc : φ u ∈ e.source := e.map_target htgt
    refine ⟨(hslice (φ u) hsrc).mpr ?_, hsrc, ?_⟩
    · change (e (e.symm (g u))).2 = 0; rw [e.right_inv htgt]
    · change e (e.symm (g u)) ∈ U₁' ×ˢ U₂; rw [e.right_inv htgt]; exact hg_mem u hu
  · intro u₁ hu₁ u₂ hu₂ hfeq
    calc u₁ = τ (φ u₁) := (hτ_φ u₁ hu₁).symm
      _ = τ (φ u₂) := by rw [hfeq]
      _ = u₂ := hτ_φ u₂ hu₂
  · intro z hz
    refine ⟨τ z, ?_, hφ_τ z hz⟩
    obtain ⟨_, _, hez⟩ := hz
    obtain ⟨u, huB, hu_eq⟩ := hez.1
    have htau : τ z = u := by
      dsimp [τ]
      rw [← hu_eq]
      simp [aff]
    rwa [htau]
  · intro z hz
    have hcont_e : ContinuousAt e z := e.continuousOn.continuousAt (e.open_source.mem_nhds hz.1)
    exact ((toE.symm.continuous.continuousAt.comp
      ((continuousAt_fst.comp hcont_e).sub continuousAt_const))).continuousWithinAt

private lemma gaussCurvature_comp_diffeo' {φ : ℝ² → ℝ³} {τ : ℝ² → ℝ²}
    (hφ : ContDiffAt ℝ 2 φ 0) (hτ : ContDiffAt ℝ 2 τ 0) (hτ0 : τ 0 = 0)
    (hφnc : normalCross φ 0 ≠ 0) (hτ_inj : Function.Injective (fderiv ℝ τ 0)) :
    gaussCurvature (φ ∘ τ) 0 = gaussCurvature φ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hτ_surj : Function.Surjective (fderiv ℝ τ 0) :=
    LinearMap.injective_iff_surjective.mp hτ_inj
  have hφ_inj : Function.Injective (fderiv ℝ φ 0) :=
    (injective_fderiv_iff_normalCross_ne_zero φ 0).mpr hφnc
  have hφ0 : ContDiffAt ℝ 2 φ (τ 0) := by simpa [hτ0] using hφ
  have hcomp_deriv : HasFDerivAt (φ ∘ τ) ((fderiv ℝ φ 0).comp (fderiv ℝ τ 0)) 0 := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ 0) (τ 0) := by
      rw [hτ0]; exact (hφ.differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp 0 (hτ.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp_fderiv : fderiv ℝ (φ ∘ τ) 0 = (fderiv ℝ φ 0).comp (fderiv ℝ τ 0) :=
    hcomp_deriv.fderiv
  have hcomp_inj : Function.Injective (fderiv ℝ (φ ∘ τ) 0) := by
    rw [hcomp_fderiv]; exact hφ_inj.comp hτ_inj
  have hcomp_nc : normalCross (φ ∘ τ) 0 ≠ 0 :=
    (injective_fderiv_iff_normalCross_ne_zero (φ ∘ τ) 0).mp hcomp_inj
  have hrange_eq : (fderiv ℝ (φ ∘ τ) 0).range = (fderiv ℝ φ 0).range := by
    rw [hcomp_fderiv]
    change ((fderiv ℝ φ 0).toLinearMap.comp (fderiv ℝ τ 0).toLinearMap).range =
      (fderiv ℝ φ 0).toLinearMap.range
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hτ_surj, Submodule.map_top]
  have hν_orth : unitNormal (φ ∘ τ) 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [← hrange_eq]; exact unitNormal_mem_orthogonal_range_fderiv (φ ∘ τ) 0
  set s : ℝ := ⟪unitNormal φ 0, unitNormal (φ ∘ τ) 0⟫_ℝ
  have hunit_eq : unitNormal (φ ∘ τ) 0 = s • unitNormal φ 0 :=
    eq_smul_unitNormal_of_mem_orthogonal hφnc hν_orth
  have hs_sq : s ^ 2 = 1 := by
    have h1 := inner_self_unitNormal_of_ne_zero hcomp_nc
    rw [hunit_eq, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hφnc] at h1
    linarith
  have hφτ_cd : ContDiffAt ℝ 2 (φ ∘ τ) 0 := hφ0.comp 0 hτ
  let eτ : ℝ² ≃ₗ[ℝ] ℝ² := LinearEquiv.ofInjectiveEndo (fderiv ℝ τ 0).toLinearMap hτ_inj
  let A : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b eτ.toLinearMap
  have hA_det : A.det ≠ 0 := (LinearEquiv.isUnit_det eτ b b).ne_zero
  have hAe : ∀ k : Fin 2, fderiv ℝ τ 0 (EuclideanSpace.single k 1) =
      ∑ m : Fin 2, A m k • EuclideanSpace.single m 1 := fun k ↦ by
    have hrep := b.sum_repr (fderiv ℝ τ 0 (EuclideanSpace.single k 1))
    conv_lhs => rw [← hrep]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [A, eτ, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hI_eq : firstFundForm (φ ∘ τ) 0 = Aᵀ * firstFundForm φ 0 * A := by
    have expand : ∀ k : Fin 2, fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single k 1)) =
        A 0 k • paramTangent φ 0 0 + A 1 k • paramTangent φ 0 1 := fun k ↦ by
      rw [hAe k, Fin.sum_univ_two, map_add, map_smul, map_smul, paramTangent_def,
        paramTangent_def]
    ext i j
    have hti : paramTangent (φ ∘ τ) 0 i =
        fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single i 1)) := by
      rw [paramTangent_def, hcomp_fderiv, ContinuousLinearMap.comp_apply]
    have htj : paramTangent (φ ∘ τ) 0 j =
        fderiv ℝ φ 0 (fderiv ℝ τ 0 (EuclideanSpace.single j 1)) := by
      rw [paramTangent_def, hcomp_fderiv, ContinuousLinearMap.comp_apply]
    rw [firstFundForm_apply, hti, htj, expand i, expand j,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, firstFundForm_apply]
    ring
  have hII_eq : secondFundFormMat (φ ∘ τ) 0 = s • (Aᵀ * secondFundFormMat φ 0 * A) := by
    have hAe2 : ∀ k : Fin 2, fderiv ℝ τ 0 (EuclideanSpace.single k 1) =
        A 0 k • EuclideanSpace.single 0 1 + A 1 k • EuclideanSpace.single 1 1 := fun k ↦ by
      rw [hAe k, Fin.sum_univ_two]
    ext i j
    have h0 : ContDiffAt ℝ 2 φ (τ 0) := hφ0
    rw [secondFundFormMat_apply_eq_inner_secondFundamentalForm hφτ_cd i j, hunit_eq,
      real_inner_smul_left, h0.secondFundamentalForm_comp hτ hτ_surj]
    have hsec : TauCeti.secondFundamentalForm ℝ φ (τ 0) =
        TauCeti.secondFundamentalForm ℝ φ 0 := by rw [hτ0]
    rw [hsec, hAe2 i, hAe2 j, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, map_add, map_smul,
      inner_add_right, real_inner_smul_right,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 0 0,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 0 1,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 1 0,
      ← secondFundFormMat_apply_eq_inner_secondFundamentalForm hφ 1 1,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  rw [gaussCurvature_eq_det_div hcomp_nc, gaussCurvature_eq_det_div hφnc, hII_eq, hI_eq,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hs_sq, one_mul]
  field_simp [hA_det]

private lemma gaussCurvature_congr_nhds_zero {φ ψ : ℝ² → ℝ³} (h : φ =ᶠ[𝓝 0] ψ) :
    gaussCurvature φ 0 = gaussCurvature ψ 0 := by
  have hnc : normalCross φ 0 = normalCross ψ 0 := by
    simp [normalCross_def, paramTangent_def, h.fderiv_eq]
  have hI : firstFundForm φ 0 = firstFundForm ψ 0 := by
    ext i j; simp [firstFundForm_apply, paramTangent_def, h.fderiv_eq]
  have hII : secondFundFormMat φ 0 = secondFundFormMat ψ 0 := by
    have hsd : ∀ i j : Fin 2, paramSecondDeriv φ 0 i j = paramSecondDeriv ψ 0 i j := fun i j ↦ by
      have h1 : (fun u ↦ paramTangent φ u j) =ᶠ[𝓝 0] (fun u ↦ paramTangent ψ u j) := by
        obtain ⟨s, hs_mem, hs_eq⟩ := Filter.eventually_iff_exists_mem.mp h
        obtain ⟨U, hUs, hUopen, h0U⟩ := mem_nhds_iff.mp hs_mem
        exact Filter.eventually_of_mem (hUopen.mem_nhds h0U) fun y hy ↦ by
          have hy_eq : φ =ᶠ[𝓝 y] ψ :=
            Filter.eventually_of_mem (hUopen.mem_nhds hy) fun z hz ↦ hs_eq z (hUs hz)
          simp [paramTangent_def, hy_eq.fderiv_eq]
      simp [paramSecondDeriv_def, h1.fderiv_eq]
    ext i j; simp [secondFundFormMat_apply, unitNormal_def, hnc, hsd]
  simp [gaussCurvature_def, weingartenMatrix_def, hI, hII]

/-- On any `C^r` (`2 ≤ r`) `2`-dimensional embedded submanifold `S ⊆ ℝ³`, Euclidean Gaussian
curvature at `q ∈ S` is independent of the choice of regular `C²` local parametrization `φ`
(`φ 0 = q`, `normalCross φ 0 ≠ 0`, `∀ᶠ u in 𝓝 0, φ u ∈ S`). -/
theorem gaussCurvature_eq_of_submanifold {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {q : ℝ³} {φ ψ : ℝ² → ℝ³}
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = q) (hφnc : normalCross φ 0 ≠ 0)
    (hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S)
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ0 : ψ 0 = q) (hψnc : normalCross ψ 0 ≠ 0)
    (hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ S) :
    gaussCurvature φ 0 = gaussCurvature ψ 0 := by
  have hqS : q ∈ S := hφ0 ▸ hφS.self_of_nhds
  obtain ⟨_, he_charts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, ℝ³) r 2 S).mp hS
  obtain ⟨e, hqsrc, hslice, he, hesymm⟩ := he_charts q hqS
  let toE : ℝ² ≃L[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let q₁ : Fin 2 → ℝ := (e q).1
  let g_add : ℝ² → (Fin 2 → ℝ) × (Fin (Module.finrank ℝ ℝ³ - 2) → ℝ) := fun u ↦ (toE u + q₁, 0)
  let φ_e : ℝ² → ℝ³ := fun u ↦ e.symm (g_add u)
  have hq2 : (e q).2 = 0 := (hslice q hqsrc).mp hqS
  have heq : (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) = e q := Prod.ext rfl hq2.symm
  have hqtgt : (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) ∈ e.target :=
    heq ▸ e.map_source hqsrc
  have hg0 : g_add 0 = (q₁, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) := by simp [g_add]
  have hφ_e0 : φ_e 0 = q := by dsimp [φ_e]; rw [hg0, heq, e.left_inv hqsrc]
  have hφ_e_cd : ContDiffAt ℝ 2 φ_e 0 := by
    have hes_cd : ContDiffAt ℝ 2 e.symm (g_add 0) := by
      rw [hg0]
      exact contMDiffAt_iff_contDiffAt.mp
        ((hesymm.contMDiffAt (e.open_target.mem_nhds hqtgt)).of_le hr)
    exact hes_cd.comp 0 (((toE.contDiff.add contDiff_const).prodMk contDiff_const).contDiffAt)
  have hφ_e_nc : normalCross φ_e 0 ≠ 0 := by
    rw [← injective_fderiv_iff_normalCross_ne_zero]
    have hcomp_ev : (fun u : ℝ² ↦ (e (φ_e u)).1 - q₁) =ᶠ[𝓝 0] toE := by
      have hcont_m : Continuous g_add :=
        (toE.continuous.add continuous_const).prodMk continuous_const
      filter_upwards [hcont_m.continuousAt.preimage_mem_nhds
        (hg0 ▸ e.open_target.mem_nhds hqtgt)] with u hu
      dsimp [φ_e]; rw [e.right_inv hu]; simp [g_add]
    have he_cd : ContDiffAt ℝ 2 e q :=
      contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hqsrc)).of_le hr)
    have h1_cd : ContDiffAt ℝ 2 (fun z ↦ (e z).1 - q₁) q :=
      (contDiffAt_fst.comp q he_cd).sub contDiffAt_const
    have hd_comp : HasFDerivAt (fun u ↦ (e (φ_e u)).1 - q₁)
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) 0 := by
      have h1 : HasFDerivAt (fun z ↦ (e z).1 - q₁) (fderiv ℝ (fun z ↦ (e z).1 - q₁) q) (φ_e 0) := by
        rw [hφ_e0]; exact (h1_cd.differentiableAt (by norm_num)).hasFDerivAt
      exact h1.comp 0 (hφ_e_cd.differentiableAt (by norm_num)).hasFDerivAt
    have heq_deriv := hd_comp.unique (toE.hasFDerivAt.congr_of_eventuallyEq hcomp_ev)
    intro v₁ v₂ hv
    apply toE.injective
    have h3 : ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) v₁ =
        ((fderiv ℝ (fun z ↦ (e z).1 - q₁) q).comp (fderiv ℝ φ_e 0)) v₂ := by
      simp only [ContinuousLinearMap.comp_apply, hv]
    rwa [heq_deriv] at h3
  have hcongr : ∀ {χ : ℝ² → ℝ³}, ContDiffAt ℝ 2 χ 0 → χ 0 = q → normalCross χ 0 ≠ 0 →
      (∀ᶠ u in 𝓝 0, χ u ∈ S) → gaussCurvature χ 0 = gaussCurvature φ_e 0 := by
    intro χ hχ hχ0 hχnc hχS
    let τ : ℝ² → ℝ² := fun u ↦ toE.symm ((e (χ u)).1 - q₁)
    have hτ0 : τ 0 = 0 := by simp [τ, hχ0, q₁]
    have hτ_cd : ContDiffAt ℝ 2 τ 0 := by
      have he_cd : ContDiffAt ℝ 2 e q :=
        contMDiffAt_iff_contDiffAt.mp ((he.contMDiffAt (e.open_source.mem_nhds hqsrc)).of_le hr)
      have he_χ0 : ContDiffAt ℝ 2 e (χ 0) := hχ0 ▸ he_cd
      exact toE.symm.contDiff.contDiffAt.comp 0
        (((contDiffAt_fst.comp (χ 0) he_χ0).comp 0 hχ).sub contDiffAt_const)
    have hχ_ev : χ =ᶠ[𝓝 0] φ_e ∘ τ := by
      have hsrc : ∀ᶠ u in 𝓝 0, χ u ∈ e.source :=
        hχ.continuousAt.preimage_mem_nhds (hχ0 ▸ e.open_source.mem_nhds hqsrc)
      filter_upwards [hsrc, hχS] with u husrc huS
      dsimp [φ_e, g_add, τ, Function.comp_apply]
      have h2 : (e (χ u)).2 = 0 := (hslice (χ u) husrc).mp huS
      have hprod : ((e (χ u)).1, (0 : Fin (Module.finrank ℝ ℝ³ - 2) → ℝ)) = e (χ u) :=
        Prod.ext rfl h2.symm
      rw [toE.apply_symm_apply, sub_add_cancel, hprod, e.left_inv husrc]
    have hτ_inj : Function.Injective (fderiv ℝ τ 0) := by
      have hd_comp : HasFDerivAt (φ_e ∘ τ) ((fderiv ℝ φ_e 0).comp (fderiv ℝ τ 0)) 0 := by
        have h1 : HasFDerivAt φ_e (fderiv ℝ φ_e 0) (τ 0) := by
          rw [hτ0]; exact (hφ_e_cd.differentiableAt (by norm_num)).hasFDerivAt
        exact h1.comp 0 (hτ_cd.differentiableAt (by norm_num)).hasFDerivAt
      have hd_χ := (hχ.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq hχ_ev.symm
      have hfeq := hd_χ.unique hd_comp
      have hχ_inj : Function.Injective (fderiv ℝ χ 0) :=
        (injective_fderiv_iff_normalCross_ne_zero χ 0).mpr hχnc
      intro v₁ v₂ hv
      apply hχ_inj
      rw [hfeq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
    exact (gaussCurvature_congr_nhds_zero hχ_ev).trans
      (gaussCurvature_comp_diffeo' hφ_e_cd hτ_cd hτ0 hφ_e_nc hτ_inj)
  exact (hcongr hφ hφ0 hφnc hφS).trans (hcongr hψ hψ0 hψnc hψS).symm

end ClosedSurfaces

end Papers.arxiv_2211_10323
