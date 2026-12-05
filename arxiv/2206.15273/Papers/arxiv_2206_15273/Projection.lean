module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse van Oostrum, Johannes Müller, Nihat
   Ay, "Invariance Properties of the Natural Gradient in Overparametrised Systems",
   arXiv:2206.15273 (v1), https://arxiv.org/abs/2206.15273, DOI:
   https://doi.org/10.1007/s41884-022-00067-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15273.Defs

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section 2: Natural Gradient, Generalised Inverses, Lemma 1, and Theorem 1

This module formalizes Section 2 of van Oostrum, Müller, and Ay
(`arXiv:2206.15273v1`), *Invariance Properties of the Natural Gradient in Overparametrised
Systems*:

1. **Non-singular locus and intrinsic natural gradient (Definition 1, Eq. (2))**:
   We show `nonSingularPoints_subset` (`Smooth(M) ⊆ M`), prove that the intrinsic tangent subspace
   `T_p M` coincides with the local embedded-submanifold tangent space around every
   `p ∈ Smooth(M)` (`submanifoldTangentSubspace_eq_of_mem_nonSingularPoints`), and establish the
   defining inner-product property (`inner_naturalGrad_eq`) and orthogonal-projection identity
   `naturalGrad I M L p = Π_p (grad_p^Z L)` (`naturalGrad_eq_starProjection`).
2. **Coordinate calculus and Gram matrix**:
   We expand `mfderiv φ ξ` in the coordinate pushforward basis `{∂_i(ξ)}_i`
   (`mfderiv_apply_eq_sum_pushforwardCoordVec`, `span_range_pushforwardCoordVec_eq_range_mfderiv`),
   prove the chain rule `coordGrad_eq_fderiv`, and establish symmetry (`gramMatrix_transpose`) and
   positive semidefiniteness (`gramMatrix_posSemidef`) of `gramMatrix I φ ξ`.
3. **Generalised inverses and Moore–Penrose pseudoinverse (Definition 2, Eq. (4))**:
   Using `Matrix.IsInnerInverse` and `Matrix.pinv` from
   `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` together with `Matrix.IsMinNormInverse`
   from `PaperLib.Analysis.Matrix.BlockSVD`, we prove that `A *ᵥ (A_pinv *ᵥ w) = w` on
   `LinearMap.range A.mulVecLin` (`mulVec_self_of_mem_range_of_isInnerInverse`), establish the
   minimum-norm optimality and uniqueness of `A.pinv *ᵥ b` (`pinv_mulVec_norm_le`,
   `pinv_mulVec_norm_eq_iff`), and connect the four real Penrose equations to `A.pinv`
   (`pinv_eq_of_penrose`).
4. **Lemma 1 and Theorem 1**:
   We prove Lemma 1 (`starProjection_eq_sum_generalizedInverse`), deduce Theorem 1 both in its
   general projection form `dφ_ξ(∇̃_ξ L) = Π_ξ(grad_{φ(ξ)}^Z L)`
   (`naturalParamGradOnModel_eq_starProjection`, Eq. (8) `\label{thm1b}`) and in its proper-point
   equality `dφ_ξ(∇̃_ξ L) = grad_{φ(ξ)}^M L` (`naturalParamGradOnModel_eq_naturalGrad`,
   Eq. (9) `\label{thm1}`, plus `naturalParamGradOnModel_pinv_eq_naturalGrad`), prove
   `coordGrad_mem_range_gramMatrix`, and provide an unconditional rank-deficient witness
   (`witness_lemma1_rankDeficient`) on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Papers.arxiv_2206_15273.nonSingularPoints_subset`,
  `Papers.arxiv_2206_15273.submanifoldTangentSubspace_eq_of_mem_nonSingularPoints`
- `Papers.arxiv_2206_15273.naturalGrad_mem`,
  `Papers.arxiv_2206_15273.inner_naturalGrad_eq`,
  `Papers.arxiv_2206_15273.naturalGrad_eq_starProjection`
- `Papers.arxiv_2206_15273.mfderiv_apply_eq_sum_pushforwardCoordVec`,
  `Papers.arxiv_2206_15273.span_range_pushforwardCoordVec_eq_range_mfderiv`,
  `Papers.arxiv_2206_15273.coordGrad_eq_fderiv`,
  `Papers.arxiv_2206_15273.gramMatrix_transpose`,
  `Papers.arxiv_2206_15273.gramMatrix_posSemidef`
- `Papers.arxiv_2206_15273.mulVec_self_of_mem_range_of_isInnerInverse`,
  `Papers.arxiv_2206_15273.pinv_mulVec_norm_le`,
  `Papers.arxiv_2206_15273.pinv_mulVec_norm_eq_iff`,
  `Papers.arxiv_2206_15273.pinv_eq_of_penrose`
- `Papers.arxiv_2206_15273.mfderiv_naturalParamGrad_eq_naturalParamGradOnModel`
- `Papers.arxiv_2206_15273.starProjection_eq_sum_generalizedInverse`
- `Papers.arxiv_2206_15273.naturalParamGradOnModel_eq_starProjection`,
  `Papers.arxiv_2206_15273.naturalParamGradOnModel_eq_naturalGrad`,
  `Papers.arxiv_2206_15273.naturalParamGradOnModel_pinv_eq_naturalGrad`,
  `Papers.arxiv_2206_15273.coordGrad_mem_range_gramMatrix`
- `Papers.arxiv_2206_15273.witness_lemma1_rankDeficient`
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

section NonSingularAndNaturalGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- Every point of `nonSingularPoints I M` belongs to `M`. -/
theorem nonSingularPoints_subset {M : Set Z} : nonSingularPoints I M ⊆ M :=
  fun _ hp ↦ hp.1

/-- Around a point `p ∈ nonSingularPoints I M`, the intrinsic tangent subspace of `M` agrees with
that of the local embedded submanifold `U ∩ M`. -/
theorem submanifoldTangentSubspace_eq_of_mem_nonSingularPoints {M : Set Z} {p : Z}
    (hp : p ∈ nonSingularPoints I M) :
    ∃ (U : Set Z) (k : ℕ), IsOpen U ∧ p ∈ U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ k (U ∩ M) ∧
      Manifold.submanifoldTangentSubspace I M p =
        Manifold.submanifoldTangentSubspace I (U ∩ M) p := by
  obtain ⟨_, U, k, hU, hpU, hsub⟩ := hp
  refine ⟨U, k, hU, hpU, hsub, ?_⟩
  rw [Manifold.submanifoldTangentSubspace_def, Manifold.submanifoldTangentSubspace_def]
  congr 1
  have hcont : ContinuousOn (extChartAt I p).symm (extChartAt I p).target := by
    refine (chartAt H p).continuousOn_symm.comp I.continuous_symm.continuousOn ?_
    intro w hw
    rw [extChartAt_target] at hw
    exact hw.1
  have hmem_tgt : extChartAt I p p ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hpre : (extChartAt I p).symm ⁻¹' U ∈ 𝓝[(extChartAt I p).target] (extChartAt I p p) :=
    (hcont (extChartAt I p p) hmem_tgt).preimage_mem_nhdsWithin
      (hU.mem_nhds (by simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hpU))
  rw [mem_nhdsWithin] at hpre
  obtain ⟨V, hV_open, hpV, hVT⟩ := hpre
  let S := extChartAt I p '' (M ∩ (extChartAt I p).source)
  have hS_sub : S ⊆ (extChartAt I p).target := by
    rintro _ ⟨z, ⟨_, hzsrc⟩, rfl⟩
    exact (extChartAt I p).map_source hzsrc
  have hset : extChartAt I p '' ((U ∩ M) ∩ (extChartAt I p).source) =
      S ∩ ((extChartAt I p).symm ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨hzU, hzM⟩, hzsrc⟩, rfl⟩
      refine ⟨⟨z, ⟨hzM, hzsrc⟩, rfl⟩, ?_⟩
      simpa only [mem_preimage, (extChartAt I p).left_inv hzsrc] using hzU
    · rintro ⟨⟨z, ⟨hzM, hzsrc⟩, rfl⟩, hwU⟩
      have hzU : z ∈ U := by
        simpa only [mem_preimage, (extChartAt I p).left_inv hzsrc] using hwU
      exact ⟨z, ⟨⟨hzU, hzM⟩, hzsrc⟩, rfl⟩
  rw [hset]
  apply le_antisymm
  · rw [← tangentConeAt_inter_nhds (hV_open.mem_nhds hpV)]
    refine tangentConeAt_mono fun w hw ↦ ⟨hw.1, hVT ⟨hw.2, hS_sub hw.1⟩⟩
  · exact tangentConeAt_mono inter_subset_left

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]

/-- Membership of `naturalGrad I M L p` in the tangent space `T_p M`. -/
theorem naturalGrad_mem (M : Set Z) (L : Z → ℝ) (p : Z) :
    naturalGrad I M L p ∈ Manifold.submanifoldTangentSubspace I M p :=
  Submodule.coe_mem _

/-- Characterizing inner-product property of `naturalGrad I M L p` on `T_p M`:
for every `w ∈ T_p M`, `⟪naturalGrad I M L p, w⟫_ℝ = dL_p(w)`. -/
theorem inner_naturalGrad_eq (M : Set Z) (L : Z → ℝ) (p : Z)
    {w : TangentSpace I p} (hw : w ∈ Manifold.submanifoldTangentSubspace I M p) :
    ⟪naturalGrad I M L p, w⟫_ℝ = mvfderiv I L p w := by
  let W := Manifold.submanifoldTangentSubspace I M p
  let gW : W := (InnerProductSpace.toDual ℝ W).symm ((mvfderiv I L p).comp W.subtypeL)
  have hsub : inner ℝ gW ⟨w, hw⟩ = inner ℝ (gW : TangentSpace I p) w := rfl
  change ⟪(gW : TangentSpace I p), w⟫_ℝ = mvfderiv I L p w
  rw [← hsub]
  simp [gW, InnerProductSpace.toDual_symm_apply]

/-- Equation (2) of the paper: the natural gradient equals the orthogonal projection of the
ambient Riemannian gradient `TauCeti.Manifold.mgradient I L p` onto `T_p M`. -/
theorem naturalGrad_eq_starProjection [IsManifold I 1 Z] (M : Set Z) (L : Z → ℝ) (p : Z) :
    naturalGrad I M L p =
      (Manifold.submanifoldTangentSubspace I M p).starProjection
        (TauCeti.Manifold.mgradient I L p) := by
  let W := Manifold.submanifoldTangentSubspace I M p
  have hmem : naturalGrad I M L p - W.starProjection (TauCeti.Manifold.mgradient I L p) ∈ W :=
    W.sub_mem (naturalGrad_mem I M L p) (W.starProjection_apply_mem _)
  have hortho : ∀ w ∈ W,
      ⟪naturalGrad I M L p - W.starProjection (TauCeti.Manifold.mgradient I L p), w⟫_ℝ = 0 := by
    intro w hw
    rw [inner_sub_left, inner_naturalGrad_eq I M L p hw]
    have hproj := W.starProjection_inner_eq_zero (TauCeti.Manifold.mgradient I L p) w hw
    rw [inner_sub_left, TauCeti.Manifold.inner_mgradient, sub_eq_zero] at hproj
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hortho _ hmem))

end NonSingularAndNaturalGrad

section CoordinateCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- Linearity of `mfderiv φ ξ` expressed in terms of `pushforwardCoordVec`. -/
theorem mfderiv_apply_eq_sum_pushforwardCoordVec {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (ξ : Fin d → ℝ) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) ξ) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ v =
      ∑ i : Fin d, (NormedSpace.fromTangentSpace ξ v) i • pushforwardCoordVec I φ ξ i := by
  have hv : v = ∑ i : Fin d, (NormedSpace.fromTangentSpace ξ v) i •
      (NormedSpace.fromTangentSpace ξ).symm (Pi.single i (1 : ℝ)) := by
    apply (NormedSpace.fromTangentSpace ξ).injective
    rw [map_sum]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, pushforwardCoordVec_def]

/-- The linear span of the coordinate pushforward vectors `{∂_i(ξ)}_i` equals the range of
`mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ`. -/
theorem span_range_pushforwardCoordVec_eq_range_mfderiv {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (ξ : Fin d → ℝ) :
    Submodule.span ℝ (Set.range (pushforwardCoordVec I φ ξ)) =
      LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ).toLinearMap := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(NormedSpace.fromTangentSpace ξ).symm (Pi.single i 1), rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, mfderiv_apply_eq_sum_pushforwardCoordVec]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Chain-rule identity: when `φ` is `C¹` at `ξ` and `L` is `C¹` at `φ(ξ)`, the `i`-th entry of
`coordGrad I φ L ξ` equals the directional derivative `fderiv ℝ (L ∘ φ) ξ (Pi.single i 1)`. -/
theorem coordGrad_eq_fderiv {d : ℕ} {φ : (Fin d → ℝ) → Z} {L : Z → ℝ}
    {ξ : Fin d → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ ξ)
    (hL : MDifferentiableAt I 𝓘(ℝ) L (φ ξ)) (i : Fin d) :
    coordGrad I φ L ξ i = fderiv ℝ (L ∘ φ) ξ (Pi.single i 1) := by
  have hcomp : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) (L ∘ φ) ξ =
      (mfderiv I 𝓘(ℝ) L (φ ξ)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ) :=
    mfderiv_comp ξ hL hφ
  have hmv : mvfderiv 𝓘(ℝ, Fin d → ℝ) (L ∘ φ) ξ
      ((NormedSpace.fromTangentSpace ξ).symm (Pi.single i 1)) =
      mvfderiv I L (φ ξ) (pushforwardCoordVec I φ ξ i) := by
    simp only [mvfderiv, pushforwardCoordVec_def, hcomp, ContinuousLinearMap.comp_apply]
    rfl
  rw [coordGrad_apply, ← hmv, mvfderiv_eq_fderiv]
  simp

variable [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]

/-- Symmetry of the Gram matrix `G(ξ)ᵀ = G(ξ)`. -/
theorem gramMatrix_transpose {d : ℕ} (φ : (Fin d → ℝ) → Z) (ξ : Fin d → ℝ) :
    (gramMatrix I φ ξ)ᵀ = gramMatrix I φ ξ := by
  ext i j
  simp [real_inner_comm]

/-- Positive semidefiniteness of the Gram matrix `G(ξ)`. -/
theorem gramMatrix_posSemidef {d : ℕ} (φ : (Fin d → ℝ) → Z) (ξ : Fin d → ℝ) :
    (gramMatrix I φ ξ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun (v : Fin d → ℝ) ↦ ?_⟩
  · ext i j
    simp [real_inner_comm]
  · have hquad : star v ⬝ᵥ (gramMatrix I φ ξ *ᵥ v) =
        ⟪∑ i : Fin d, v i • pushforwardCoordVec I φ ξ i,
         ∑ j : Fin d, v j • pushforwardCoordVec I φ ξ j⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, star_trivial, sum_inner,
        inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      ring
    rw [hquad]
    exact real_inner_self_nonneg

end CoordinateCalculus

section GeneralizedInverseProperties

/-- Equation (4) of the paper: if `A_pinv` is a generalised inverse of `A`
(`Matrix.IsInnerInverse A A_pinv`), then `A *ᵥ (A_pinv *ᵥ w) = w` for every `w` in the range of
`A.mulVecLin`. -/
theorem mulVec_self_of_mem_range_of_isInnerInverse {R : Type*} [CommSemiring R]
    {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n m R} {A_pinv : Matrix m n R} (h : Matrix.IsInnerInverse A A_pinv)
    {w : n → R} (hw : w ∈ LinearMap.range A.mulVecLin) :
    A *ᵥ (A_pinv *ᵥ w) = w := by
  obtain ⟨v, rfl⟩ := hw
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.mul_mul_eq_self]

private theorem toEuclideanLin_toLp_two {n m : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Minimum-norm optimality of the Moore–Penrose pseudoinverse solution: if `A *ᵥ x = b`, then
`‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 x‖`. -/
theorem pinv_mulVec_norm_le {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) {x : m → ℝ} {b : n → ℝ} (hxb : A *ᵥ x = b) :
    ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  classical
  have hx : A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 b := by
    rw [toEuclideanLin_toLp_two, hxb]
  rw [← toEuclideanLin_toLp_two]
  exact (Matrix.isMinNormInverse_pinv A).norm_toEuclideanLin_le hx

/-- Uniqueness of the minimum-norm solution: if `A *ᵥ x = b`, then
`‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ↔ x = A.pinv *ᵥ b`. -/
theorem pinv_mulVec_norm_eq_iff {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) {x : m → ℝ} {b : n → ℝ} (hxb : A *ᵥ x = b) :
    ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ↔ x = A.pinv *ᵥ b := by
  classical
  have hx : A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 b := by
    rw [toEuclideanLin_toLp_two, hxb]
  rw [← toEuclideanLin_toLp_two,
    (Matrix.isMinNormInverse_pinv A).norm_eq_norm_toEuclideanLin_iff hx]
  exact ⟨fun h ↦ congr_arg WithLp.ofLp h, fun h ↦ congr_arg (WithLp.toLp 2) h⟩

/-- Uniqueness of the Moore–Penrose pseudoinverse from the four real Penrose equations. -/
theorem pinv_eq_of_penrose {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n m ℝ} {G : Matrix m n ℝ}
    (h1 : A * G * A = A) (h2 : G * A * G = G)
    (h3 : (A * G)ᵀ = A * G) (h4 : (G * A)ᵀ = G * A) :
    G = A.pinv :=
  (Matrix.isMoorePenroseInverse_iff.mpr
    ⟨h1, h2, by simpa [Matrix.IsHermitian] using h3,
      by simpa [Matrix.IsHermitian] using h4⟩).eq_pinv

end GeneralizedInverseProperties

section Lemma1AndTheorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- The differential `dφ_ξ` maps `naturalParamGrad I φ L G_pinv ξ` to
`naturalParamGradOnModel I φ L G_pinv ξ`. -/
theorem mfderiv_naturalParamGrad_eq_naturalParamGradOnModel {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (L : Z → ℝ) (G_pinv : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ (naturalParamGrad I φ L G_pinv ξ) =
      naturalParamGradOnModel I φ L G_pinv ξ := by
  rw [naturalParamGrad_def, mfderiv_apply_eq_sum_pushforwardCoordVec, naturalParamGradOnModel_def]
  simp

/-- **Lemma 1**: For a finite-dimensional real inner product space `V`, vectors
`e : Fin d → V`, Gram matrix `G_{ij} = ⟪e i, e j⟫`, `covec : V →ₗ[ℝ] ℝ`, and `v ∈ V` with
`⟪v, w⟫ = covec w` for all `w ∈ V`, any inner inverse `G_pinv` of `G` satisfies
`Π(v) = ∑ i, (∑ j, G_pinv i j * covec (e j)) • e i`. -/
theorem starProjection_eq_sum_generalizedInverse
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} (e : Fin d → V) (G_pinv : Matrix (Fin d) (Fin d) ℝ)
    (hG_pinv : Matrix.IsInnerInverse (Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ) G_pinv)
    (covec : V →ₗ[ℝ] ℝ) (v : V) (hv : ∀ w : V, ⟪v, w⟫_ℝ = covec w) :
    (Submodule.span ℝ (Set.range e)).starProjection v =
      ∑ i : Fin d, (∑ j : Fin d, G_pinv i j * covec (e j)) • e i := by
  let W := Submodule.span ℝ (Set.range e)
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ
  let u : V := ∑ i : Fin d, (∑ j : Fin d, G_pinv i j * covec (e j)) • e i
  have huW : u ∈ W :=
    Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  have hproj_mem : W.starProjection v ∈ W := W.starProjection_apply_mem v
  rw [Submodule.mem_span_range_iff_exists_fun] at hproj_mem
  obtain ⟨c, hc⟩ := hproj_mem
  have homega_e : ∀ j : Fin d, covec (e j) = ∑ l : Fin d, G j l * c l := by
    intro j
    have horth := W.starProjection_inner_eq_zero v (e j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [inner_sub_left, sub_eq_zero, hv (e j), ← hc, sum_inner] at horth
    rw [horth]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    exact mul_comm _ _
  have hu_inner_e : ∀ k : Fin d, ⟪u, e k⟫_ℝ = covec (e k) := by
    intro k
    have h1 : ⟪u, e k⟫_ℝ = ∑ i : Fin d, (∑ j : Fin d, G_pinv i j * covec (e j)) * G k i := by
      simp only [u, sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm]
      rfl
    rw [h1]
    simp_rw [homega_e]
    have hcalc : (∑ i : Fin d, (∑ j : Fin d, G_pinv i j * ∑ l : Fin d, G j l * c l) * G k i) =
        ∑ l : Fin d, ((G * G_pinv * G) k l) * c l := by
      calc (∑ i : Fin d, (∑ j : Fin d, G_pinv i j * ∑ l : Fin d, G j l * c l) * G k i)
          = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, G k i * G_pinv i j * G j l * c l := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, G k i * G_pinv i j * G j l * c l := by
              conv_lhs => rw [Finset.sum_comm]
              conv_lhs => enter [2, j]; rw [Finset.sum_comm]
              conv_lhs => rw [Finset.sum_comm]
              conv_lhs => enter [2, l]; rw [Finset.sum_comm]
        _ = ∑ l : Fin d, ((G * G_pinv * G) k l) * c l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [Matrix.mul_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
    rw [hcalc]
    have hG_eq : (Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ) = G := rfl
    rw [hG_eq] at hG_pinv
    rw [hG_pinv.mul_mul_eq_self, ← homega_e k]
  have hortho_all : ∀ w ∈ W, ⟪W.starProjection v - u, w⟫_ℝ = 0 := by
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨wcoeff, rfl⟩ := hw
    simp only [inner_sub_left, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hproj_k := W.starProjection_inner_eq_zero v (e k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_sub_left, sub_eq_zero, hv (e k)] at hproj_k
    rw [← hproj_k, hu_inner_e k, sub_self, mul_zero]
  have hdiff_mem : W.starProjection v - u ∈ W :=
    W.sub_mem (W.starProjection_apply_mem v) huW
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hortho_all _ hdiff_mem))

variable [FiniteDimensional ℝ E] [IsManifold I 1 Z]
  [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]

/-- **Theorem 1, Equation (8)**: For any `ξ` and any inner inverse `G_pinv`
of `G(ξ)`, the pushforward `dφ_ξ(∇̃_ξ L)` equals the orthogonal projection of
`grad_{φ(ξ)}^Z L` onto `span {∂_i(ξ)}_i`. -/
theorem naturalParamGradOnModel_eq_starProjection
    {d : ℕ} {φ : (Fin d → ℝ) → Z} {L : Z → ℝ}
    {G_pinv : Matrix (Fin d) (Fin d) ℝ} {ξ : Fin d → ℝ}
    (hG_pinv : Matrix.IsInnerInverse (gramMatrix I φ ξ) G_pinv) :
    naturalParamGradOnModel I φ L G_pinv ξ =
      (Submodule.span ℝ (Set.range (pushforwardCoordVec I φ ξ))).starProjection
        (TauCeti.Manifold.mgradient I L (φ ξ)) := by
  have hproj := starProjection_eq_sum_generalizedInverse
    (pushforwardCoordVec I φ ξ) G_pinv hG_pinv
    (mvfderiv I L (φ ξ)).toLinearMap
    (TauCeti.Manifold.mgradient I L (φ ξ))
    (fun w ↦ TauCeti.Manifold.inner_mgradient w)
  rw [hproj]
  rfl

/-- **Theorem 1, Equation (9)**: When `φ` is proper at `ξ` (`φ(ξ) ∈ Smooth(M)`
and `span {∂_i(ξ)}_i = T_{φ(ξ)} M`), the pushforward of the natural parameter gradient equals the
natural gradient `grad_{φ(ξ)}^M L`. -/
theorem naturalParamGradOnModel_eq_naturalGrad
    {d : ℕ} {φ : (Fin d → ℝ) → Z} {Ξ : Set (Fin d → ℝ)} {L : Z → ℝ}
    {G_pinv : Matrix (Fin d) (Fin d) ℝ} {ξ : Fin d → ℝ}
    (hG_pinv : Matrix.IsInnerInverse (gramMatrix I φ ξ) G_pinv)
    (hproper : IsProperAt I φ Ξ ξ) :
    naturalParamGradOnModel I φ L G_pinv ξ =
      naturalGrad I (φ '' Ξ) L (φ ξ) := by
  rw [naturalParamGradOnModel_eq_starProjection I hG_pinv, hproper.2.2,
    ← naturalGrad_eq_starProjection]

/-- Specialization of Theorem 1 to the canonical Moore–Penrose pseudoinverse
`(gramMatrix I φ ξ).pinv`. -/
theorem naturalParamGradOnModel_pinv_eq_naturalGrad
    {d : ℕ} {φ : (Fin d → ℝ) → Z} {Ξ : Set (Fin d → ℝ)} {L : Z → ℝ} {ξ : Fin d → ℝ}
    (hproper : IsProperAt I φ Ξ ξ) :
    naturalParamGradOnModel I φ L (gramMatrix I φ ξ).pinv ξ =
      naturalGrad I (φ '' Ξ) L (φ ξ) :=
  naturalParamGradOnModel_eq_naturalGrad I
    (Matrix.isMoorePenroseInverse_pinv (gramMatrix I φ ξ)).isInnerInverse hproper

/-- Every coordinate gradient vector `coordGrad I φ L ξ` lies in the range of `gramMatrix I φ ξ`
(since `dL(∂_i(ξ)) = ⟪grad^Z L, ∂_i(ξ)⟫ = ⟪Π_ξ(grad^Z L), ∂_i(ξ)⟫`). -/
theorem coordGrad_mem_range_gramMatrix
    {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ) (ξ : Fin d → ℝ) :
    coordGrad I φ L ξ ∈ LinearMap.range (gramMatrix I φ ξ).mulVecLin := by
  let W := Submodule.span ℝ (Set.range (pushforwardCoordVec I φ ξ))
  let v := TauCeti.Manifold.mgradient I L (φ ξ)
  have hmem : W.starProjection v ∈ W := W.starProjection_apply_mem v
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  ext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have horth := W.starProjection_inner_eq_zero v (pushforwardCoordVec I φ ξ i)
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [inner_sub_left, sub_eq_zero, TauCeti.Manifold.inner_mgradient, ← hc, sum_inner] at horth
  change ∑ j : Fin d, ⟪pushforwardCoordVec I φ ξ i, pushforwardCoordVec I φ ξ j⟫_ℝ * c j =
    mvfderiv I L (φ ξ) (pushforwardCoordVec I φ ξ i)
  rw [horth]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  exact mul_comm _ _

end Lemma1AndTheorem1

section NonDegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 1
(`starProjection_eq_sum_generalizedInverse`): on `EuclideanSpace ℝ (Fin 3)` with `d = 3`, the
rank-2 family `e = [(1, 0, 0), (0, 1, 0), (1, 1, 0)]` has singular Gram matrix `G` of rank `2 < 3`
and non-Moore–Penrose inner inverse `G_pinv = diag(1, 1, 0)`, and the projection formula recovers
`WithLp.toLp 2 ![1, 2, 0]` for `v = WithLp.toLp 2 ![1, 2, 3]`. -/
theorem witness_lemma1_rankDeficient :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![1, 1, 0]]
    let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ
    let G_pinv : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 0]]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
    let covec : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) v
    G.rank = 2 ∧
      Matrix.IsInnerInverse G G_pinv ∧
      ¬ Matrix.IsMoorePenroseInverse G G_pinv ∧
      (∀ w : EuclideanSpace ℝ (Fin 3), ⟪v, w⟫_ℝ = covec w) ∧
      (Submodule.span ℝ (Set.range e)).starProjection v = WithLp.toLp 2 ![1, 2, 0] := by
  intro e G G_pinv v covec
  have hG_val : G = Matrix.of ![![(1 : ℝ), 0, 1], ![0, 1, 1], ![1, 1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, e, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hG_inner : Matrix.IsInnerInverse G G_pinv := by
    rw [Matrix.isInnerInverse_iff, hG_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_pinv, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hG_not_mp : ¬ Matrix.IsMoorePenroseInverse G G_pinv := by
    intro hmp
    have hsym := hmp.isHermitian_mul_left
    have h02 := congr_fun (congr_fun hsym 0) 2
    rw [hG_val] at h02
    simp [G_pinv, Matrix.mul_apply, Fin.sum_univ_three] at h02
  have hG_rank : G.rank = 2 := by
    let L : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let R₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    have hLR : G = L * R₀ := by
      rw [hG_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, R₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hle : G.rank ≤ 2 := by
      rw [hLR]
      exact (Matrix.rank_mul_le_left L R₀).trans
        ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin 2))
    have hG_pinv_outer : G_pinv * G * G_pinv = G_pinv := by
      rw [hG_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G_pinv, Matrix.mul_apply, Fin.sum_univ_three]
    have hG_pinv_le : G_pinv.rank ≤ G.rank := by
      calc G_pinv.rank = (G_pinv * G * G_pinv).rank := by rw [hG_pinv_outer]
        _ ≤ (G_pinv * G).rank := Matrix.rank_mul_le_left _ _
        _ ≤ G.rank := Matrix.rank_mul_le_right _ _
    have hG_pinv_ge : 2 ≤ G_pinv.rank := by
      let E₃₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
      have hId : E₃₂ᵀ * G_pinv * E₃₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [E₃₂, G_pinv, Matrix.mul_apply, Fin.sum_univ_three]
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by
            rw [Matrix.rank_one, Fintype.card_fin]
        _ = (E₃₂ᵀ * G_pinv * E₃₂).rank := by rw [hId]
        _ ≤ (E₃₂ᵀ * G_pinv).rank := Matrix.rank_mul_le_left _ _
        _ ≤ G_pinv.rank := Matrix.rank_mul_le_right _ _
    omega
  refine ⟨hG_rank, hG_inner, hG_not_mp, fun _ ↦ rfl, ?_⟩
  rw [starProjection_eq_sum_generalizedInverse e G_pinv hG_inner covec v (fun _ ↦ rfl)]
  ext i
  fin_cases i <;>
    simp [e, G_pinv, covec, v, PiLp.inner_apply, Fin.sum_univ_three]

end NonDegenerateWitness

end Papers.arxiv_2206_15273
