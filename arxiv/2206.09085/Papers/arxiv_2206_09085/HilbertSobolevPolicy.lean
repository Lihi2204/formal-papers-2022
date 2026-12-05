module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2206_09085.HilbertSobolevMetric
public import Papers.arxiv_2206_09085.PolicyCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Affine Control Laws, 1D Sobolev Domination, and Ancillary Policy Families

This module completes the policy-space foundations built on `HilbertSobolevMetric` and
`PolicyCounterexamples`:

1. **Affine control laws and $C^0$ domination**:
   `affineFun`, `affineLipPolicy`, `affinePolicySet X U L` (compact in both the uniform $C^0$
   topology on `C(↥X, ↥U)` and the Hilbert–Sobolev distance $d_{\mathcal{L}}$), and the
   $C^0$-domination inequality `exists_dist_le_mul_hilbertSobolevDist_affine` whenever `X`
   contains a closed ball of positive radius in its interior.
2. **1D Sobolev embedding $H^1([a, b]) \hookrightarrow C^0([a, b])$**:
   `intervalDomain a b hab` and `exists_dist_le_mul_hilbertSobolevDist_interval`, proving
   uniform $C^0$ domination by $d_{\mathcal{L}}$ for arbitrary Lipschitz policies on any
   non-degenerate 1D interval $[a, b]$ ($a < b$).
3. **Genuine `AncillaryFamily` carrier and non-degenerate instances**:
   `AncillaryFamily X U` with derived theorems `AncillaryFamily.isCompact_toContinuousMap`,
   `AncillaryFamily.eq_of_hilbertSobolevDist_eq_zero`, and `AncillaryFamily.continuous_eval`,
   instantiated via `uniformLipFamily`, `affineUniformFamily`, `affineSobolevFamily`,
   `sobolev1DFamily`, and the non-affine quadratic family `quadAncillaryFamily1D`.

## Main declarations

- `Papers.«arxiv-2206.09085».affineFun`, `Papers.«arxiv-2206.09085».affineLipPolicy`,
  `Papers.«arxiv-2206.09085».affinePolicySet`,
  `Papers.«arxiv-2206.09085».isCompact_image_toContinuousMap_affinePolicySet`,
  `Papers.«arxiv-2206.09085».isCompact_affinePolicySet`,
  `Papers.«arxiv-2206.09085».exists_dist_le_mul_hilbertSobolevDist_affine`.
- `Papers.«arxiv-2206.09085».intervalDomain`,
  `Papers.«arxiv-2206.09085».exists_dist_le_mul_hilbertSobolevDist_interval`.
- `Papers.«arxiv-2206.09085».AncillaryFamily`,
  `Papers.«arxiv-2206.09085».AncillaryFamily.isCompact_toContinuousMap`,
  `Papers.«arxiv-2206.09085».uniformLipFamily`, `Papers.«arxiv-2206.09085».affineUniformFamily`,
  `Papers.«arxiv-2206.09085».affineSobolevFamily`, `Papers.«arxiv-2206.09085».sobolev1DFamily`,
  `Papers.«arxiv-2206.09085».quadAncillaryFamily1D`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`):
  - Section 2.1 (`Example 1`, affine feedback laws): `affineLipPolicy`, `affinePolicySet`,
    `isCompact_affinePolicySet`, `exists_dist_le_mul_hilbertSobolevDist_affine`.
  - Section 2.2 (`Lemma 1`, compactness and $C^0$ continuity): `AncillaryFamily`,
    `AncillaryFamily.isCompact_toContinuousMap`, `uniformLipFamily`, `affineUniformFamily`,
    `affineSobolevFamily`, `sobolev1DFamily`, `quadAncillaryFamily1D`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_09085

/-! ### 1. Affine control laws and $C^0$ domination -/

section AffineSection

/-- Ambient affine map `x ↦ K *ᵥ x + k` on `EuclideanSpace ℝ (Fin nx)`. -/
@[expose] def affineFun {nx nu : ℕ} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu)) (x : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nu) :=
  (Matrix.toEuclideanLin K).toContinuousLinearMap x + k

/-- Explicit matrix-vector evaluation of `affineFun`. -/
@[simp]
theorem affineFun_def {nx nu : ℕ} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu)) (x : EuclideanSpace ℝ (Fin nx)) :
    affineFun K k x = WithLp.toLp 2 (K.mulVec x.ofLp) + k := by
  simp [affineFun, Matrix.toLpLin_apply]

private theorem toEuclideanCLM_sub {nx nu : ℕ} (K₁ K₂ : Matrix (Fin nu) (Fin nx) ℝ) :
    (Matrix.toEuclideanLin K₁).toContinuousLinearMap -
      (Matrix.toEuclideanLin K₂).toContinuousLinearMap =
      (Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap := by
  ext x
  simp [Matrix.toLpLin_apply]

private theorem affineFun_sub {nx nu : ℕ} (K₁ K₂ : Matrix (Fin nu) (Fin nx) ℝ)
    (k₁ k₂ : EuclideanSpace ℝ (Fin nu)) (x : EuclideanSpace ℝ (Fin nx)) :
    affineFun K₁ k₁ x - affineFun K₂ k₂ x = affineFun (K₁ - K₂) (k₁ - k₂) x := by
  ext i
  simp only [affineFun_def, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply,
    Pi.add_apply, Matrix.sub_mulVec]
  ring

private theorem norm_toEuclideanCLM_eq {nx nu : ℕ} (K : Matrix (Fin nu) (Fin nx) ℝ) :
    ‖(Matrix.toEuclideanLin K).toContinuousLinearMap‖ = ‖K‖ :=
  (Matrix.l2_opNorm_def K).symm

/-- Global Lipschitz bound `‖K‖₊` for the ambient affine map `affineFun K k`. -/
theorem lipschitzWith_affineFun {nx nu : ℕ} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu)) :
    LipschitzWith ‖K‖₊ (affineFun K k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, affineFun, affineFun]
  have hsub : (Matrix.toEuclideanLin K).toContinuousLinearMap x + k -
      ((Matrix.toEuclideanLin K).toContinuousLinearMap y + k) =
      (Matrix.toEuclideanLin K).toContinuousLinearMap (x - y) := by
    rw [map_sub]; abel
  rw [hsub]
  calc ‖(Matrix.toEuclideanLin K).toContinuousLinearMap (x - y)‖
      ≤ ‖(Matrix.toEuclideanLin K).toContinuousLinearMap‖ * ‖x - y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖K‖ * dist x y := by rw [norm_toEuclideanCLM_eq, dist_eq_norm]

private theorem hasFDerivAt_affineFun {nx nu : ℕ} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu)) (x : EuclideanSpace ℝ (Fin nx)) :
    HasFDerivAt (affineFun K k) (Matrix.toEuclideanLin K).toContinuousLinearMap x :=
  ((Matrix.toEuclideanLin K).toContinuousLinearMap.hasFDerivAt).add_const k

/-- Affine feedback policy `x ↦ K *ᵥ x + k` mapping `X` into `U`. -/
@[expose] def affineLipPolicy {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k : EuclideanSpace ℝ (Fin nu))
    (hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun K k x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) : LipPolicy X U where
  toFun x := ⟨affineFun K k x.1, hmem x.1 x.2⟩
  exists_lipschitzWith := ⟨‖K‖₊,
    LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_affineFun K k).dist_le_mul x.1 y.1⟩

/-- Pointwise evaluation of `affineLipPolicy`. -/
@[simp]
theorem affineLipPolicy_apply {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (K : Matrix (Fin nu) (Fin nx) ℝ) (k : EuclideanSpace ℝ (Fin nu))
    (hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun K k x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) (x : ↥X) :
    (affineLipPolicy K k hmem x).1 = affineFun K k x.1 := rfl

/-- Lipschitz bound `LipschitzWith ‖K‖₊` for `affineLipPolicy K k`. -/
theorem lipschitzWith_affineLipPolicy {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu))
    (hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun K k x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    LipschitzWith ‖K‖₊ (affineLipPolicy K k hmem) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_affineFun K k).dist_le_mul x.1 y.1

/-- Weak Jacobian of an affine policy equals the constant Jacobian of `K` almost everywhere
on `X`. -/
theorem weakJacobian_affineLipPolicy {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (K : Matrix (Fin nu) (Fin nx) ℝ)
    (k : EuclideanSpace ℝ (Fin nu))
    (hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun K k x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    weakJacobian (affineLipPolicy K k hmem) =ᵐ[
      volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))]
      fun _ ↦ clmToJacobianCLM nx nu (Matrix.toEuclideanLin K).toContinuousLinearMap := by
  have heq : Set.EqOn (affineFun K k) (policyExtendZero (affineLipPolicy K k hmem))
      (X : Set (EuclideanSpace ℝ (Fin nx))) := by
    intro x hx
    rw [policyExtendZero_of_mem _ hx, affineLipPolicy_apply]
  have hd : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))),
      DifferentiableAt ℝ (affineFun K k) x :=
    Filter.Eventually.of_forall fun x ↦ (hasFDerivAt_affineFun K k x).differentiableAt
  filter_upwards [weakJacobian_ae_eq_of_eqOn (affineLipPolicy K k hmem) heq hd] with x hx
  rw [hx, (hasFDerivAt_affineFun K k x).fderiv]

/-- Set of affine feedback policies with gain matrix norm `‖K‖ ≤ L`. -/
@[expose] def affinePolicySet {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (L : ℝ≥0) : Set (LipPolicy X U) :=
  {μ | ∃ (K : Matrix (Fin nu) (Fin nx) ℝ) (k : EuclideanSpace ℝ (Fin nu))
    (hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun K k x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))),
    ‖K‖ ≤ L ∧ μ = affineLipPolicy K k hmem}

/-- Every policy in `affinePolicySet X U L` is uniformly `L`-Lipschitz. -/
theorem lipschitzWith_of_mem_affinePolicySet {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {L : ℝ≥0} {μ : LipPolicy X U} (hμ : μ ∈ affinePolicySet X U L) :
    LipschitzWith L μ := by
  rcases hμ with ⟨K, k, hmem, hK, rfl⟩
  have hnn : ‖K‖₊ ≤ L := by exact_mod_cast hK
  exact (lipschitzWith_affineLipPolicy K k hmem).weaken hnn

/-- `affinePolicySet X U L` is always nonempty (containing constant policies). -/
theorem affinePolicySet_nonempty {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (L : ℝ≥0) : (affinePolicySet X U L).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := U.nonempty
  have hmem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      affineFun (0 : Matrix (Fin nu) (Fin nx) ℝ) u₀ x ∈
        (U : Set (EuclideanSpace ℝ (Fin nu))) := by
    intro x _
    simpa [affineFun] using hu₀
  refine ⟨affineLipPolicy 0 u₀ hmem, 0, u₀, hmem, ?_, rfl⟩
  simp

private def affineParamSet {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (L : ℝ≥0) : Set (Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu)) :=
  {p | ‖p.1‖ ≤ L ∧ ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
    affineFun p.1 p.2 x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))}

private theorem continuous_matrix_entry {nx nu : ℕ} (i : Fin nu) (j : Fin nx) :
    Continuous (fun K : Matrix (Fin nu) (Fin nx) ℝ ↦ K i j) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hmul : (K₁ - K₂) i j =
      ((Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap (EuclideanSpace.single j 1)) i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hle : |(K₁ - K₂) i j| ≤
      ‖(Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap (EuclideanSpace.single j 1)‖ := by
    rw [hmul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
      ((Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap (EuclideanSpace.single j 1)) i
  calc |K₁ i j - K₂ i j| = |(K₁ - K₂) i j| := by simp
    _ ≤ ‖(Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap (EuclideanSpace.single j 1)‖ := hle
    _ ≤ ‖(Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap‖ *
          ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖K₁ - K₂‖ * 1 := by
          rw [norm_toEuclideanCLM_eq]
          gcongr
          simp [PiLp.norm_single]
    _ = ‖K₁ - K₂‖ := mul_one _

private theorem continuous_affineFun_uncurry {nx nu : ℕ} :
    Continuous (fun q : (Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu)) ×
        EuclideanSpace ℝ (Fin nx) ↦ affineFun q.1.1 q.1.2 q.2) := by
  let e : (Fin nu → ℝ) ≃ₜ EuclideanSpace ℝ (Fin nu) :=
    (WithLp.linearEquiv 2 ℝ (Fin nu → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph
  have h1 : Continuous (fun q : (Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu)) ×
      EuclideanSpace ℝ (Fin nx) ↦ WithLp.toLp 2 (q.1.1.mulVec q.2.ofLp)) := by
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    have hcoord : (fun q : (Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu)) ×
        EuclideanSpace ℝ (Fin nx) ↦ (q.1.1.mulVec q.2.ofLp) i) =
        fun q ↦ ∑ j : Fin nx, q.1.1 i j * q.2 j := by
      ext q; rfl
    rw [hcoord]
    have hterm : ∀ j : Fin nx, Continuous (fun q : (Matrix (Fin nu) (Fin nx) ℝ ×
        EuclideanSpace ℝ (Fin nu)) × EuclideanSpace ℝ (Fin nx) ↦ q.1.1 i j * q.2 j) :=
      fun j ↦ ((continuous_matrix_entry i j).comp (continuous_fst.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin nx ↦ ℝ) j).comp continuous_snd)
    exact continuous_finsetSum _ fun j _ ↦ hterm j
  have h2 : Continuous (fun q : (Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu)) ×
      EuclideanSpace ℝ (Fin nx) ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  exact (h1.add h2).congr fun q ↦ (affineFun_def q.1.1 q.1.2 q.2).symm

private theorem isCompact_affineParamSet {nx nu : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (L : ℝ≥0) :
    IsCompact (affineParamSet X U L) := by
  obtain ⟨x₀, hx₀⟩ := X.nonempty
  obtain ⟨R_U, hR_U⟩ := U.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin nu))
  let R_k : ℝ := R_U + (L : ℝ) * ‖x₀‖
  have hsub : affineParamSet X U L ⊆
      Metric.closedBall (0 : Matrix (Fin nu) (Fin nx) ℝ) L ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin nu)) R_k := by
    rintro ⟨K, k⟩ ⟨hK, hmem⟩
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hK, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hkx₀ : ‖affineFun K k x₀‖ ≤ R_U := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR_U (hmem x₀ hx₀)
    have hKx₀ : ‖(Matrix.toEuclideanLin K).toContinuousLinearMap x₀‖ ≤ (L : ℝ) * ‖x₀‖ := by
      calc ‖(Matrix.toEuclideanLin K).toContinuousLinearMap x₀‖
          ≤ ‖(Matrix.toEuclideanLin K).toContinuousLinearMap‖ * ‖x₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖K‖ * ‖x₀‖ := by rw [norm_toEuclideanCLM_eq]
        _ ≤ (L : ℝ) * ‖x₀‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    have hk_eq : k = affineFun K k x₀ - (Matrix.toEuclideanLin K).toContinuousLinearMap x₀ := by
      rw [affineFun]; abel
    rw [hk_eq]
    calc ‖affineFun K k x₀ - (Matrix.toEuclideanLin K).toContinuousLinearMap x₀‖
        ≤ ‖affineFun K k x₀‖ + ‖(Matrix.toEuclideanLin K).toContinuousLinearMap x₀‖ :=
          norm_sub_le _ _
      _ ≤ R_U + (L : ℝ) * ‖x₀‖ := add_le_add hkx₀ hKx₀
  have hclosed : IsClosed (affineParamSet X U L) := by
    have h1 : IsClosed {p : Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu) |
        ‖p.1‖ ≤ (L : ℝ)} :=
      isClosed_le continuous_fst.norm continuous_const
    have h2 : IsClosed {p : Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu) |
        ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
          affineFun p.1 p.2 x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))} := by
      have heq : {p : Matrix (Fin nu) (Fin nx) ℝ × EuclideanSpace ℝ (Fin nu) |
          ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
            affineFun p.1 p.2 x ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))} =
          ⋂ x : ↥(X : Set (EuclideanSpace ℝ (Fin nx))),
            (fun p ↦ affineFun p.1 p.2 x.1) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin nu))) := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun x ↦
        U.isCompact.isClosed.preimage
          (continuous_affineFun_uncurry.comp (continuous_id.prodMk continuous_const))
    exact h1.inter h2
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hclosed hsub

/-- `affinePolicySet X U L` is compact in the uniform $C^0$ topology on `C(↥X, ↥U)`. -/
theorem isCompact_image_toContinuousMap_affinePolicySet {nx nu : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (L : ℝ≥0) :
    IsCompact (LipPolicy.toContinuousMap '' affinePolicySet X U L) := by
  let Φ : ↥(affineParamSet X U L) →
      C(↥(X : Set (EuclideanSpace ℝ (Fin nx))), ↥(U : Set (EuclideanSpace ℝ (Fin nu)))) :=
    fun p ↦ (affineLipPolicy p.1.1 p.1.2 p.2.2).toContinuousMap
  have himg : LipPolicy.toContinuousMap '' affinePolicySet X U L = Set.range Φ := by
    ext f
    constructor
    · rintro ⟨μ, ⟨K, k, hmem, hK, rfl⟩, rfl⟩
      exact ⟨⟨(K, k), hK, hmem⟩, rfl⟩
    · rintro ⟨⟨⟨K, k⟩, hK, hmem⟩, rfl⟩
      exact ⟨affineLipPolicy K k hmem, ⟨K, k, hmem, hK, rfl⟩, rfl⟩
  rw [himg]
  have : CompactSpace ↥(affineParamSet X U L) :=
    isCompact_iff_compactSpace.1 (isCompact_affineParamSet X U L)
  have hunc : Continuous (fun q : ↥(affineParamSet X U L) ×
      ↥(X : Set (EuclideanSpace ℝ (Fin nx))) ↦ Φ q.1 q.2) := by
    have heq : (fun q : ↥(affineParamSet X U L) × ↥(X : Set (EuclideanSpace ℝ (Fin nx))) ↦
        Φ q.1 q.2) = fun q ↦ ⟨affineFun q.1.1.1 q.1.1.2 q.2.1, q.1.2.2 q.2.1 q.2.2⟩ := rfl
    rw [heq]
    exact Continuous.subtype_mk (continuous_affineFun_uncurry.comp
      ((continuous_subtype_val.comp (continuous_fst : Continuous fun q :
        ↥(affineParamSet X U L) × ↥(X : Set (EuclideanSpace ℝ (Fin nx))) ↦ q.1)).prodMk
        (continuous_subtype_val.comp continuous_snd))) _
  exact isCompact_range (ContinuousMap.continuous_of_continuous_uncurry Φ hunc)

private theorem sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.2 ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- `affinePolicySet X U L` is compact in the Hilbert–Sobolev pseudometric `hilbertSobolevDist`. -/
theorem isCompact_affinePolicySet {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (L : ℝ≥0) : IsCompact (affinePolicySet X U L) := by
  let Ψ : ↥(affineParamSet X U L) → LipPolicy X U :=
    fun p ↦ affineLipPolicy p.1.1 p.1.2 p.2.2
  have himg : affinePolicySet X U L = Set.range Ψ := by
    ext μ
    constructor
    · rintro ⟨K, k, hmem, hK, rfl⟩
      exact ⟨⟨(K, k), hK, hmem⟩, rfl⟩
    · rintro ⟨⟨⟨K, k⟩, hK, hmem⟩, rfl⟩
      exact ⟨K, k, hmem, hK, rfl⟩
  rw [himg]
  have : CompactSpace ↥(affineParamSet X U L) :=
    isCompact_iff_compactSpace.1 (isCompact_affineParamSet X U L)
  obtain ⟨R_X, hR_X⟩ := X.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin nx))
  let V : ℝ := volume.real (X : Set (EuclideanSpace ℝ (Fin nx)))
  have hVnonneg : 0 ≤ V := MeasureTheory.measureReal_nonneg
  have hcont : Continuous Ψ := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let D := max R_X 0 + 1
    let C : ℝ := √(2 * V * D ^ 2 + V * (nx : ℝ)) + √(2 * V) + 1
    have hCpos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hCpos, fun q hq ↦ ?_⟩
    rw [dist_lipPolicy_eq_hilbertSobolevDist]
    have hK_dist : ‖q.1.1 - p.1.1‖ < ε / C := by
      simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hq
    have hk_dist : ‖q.1.2 - p.1.2‖ < ε / C := by
      simpa [dist_eq_norm] using (le_max_right _ _).trans_lt hq
    have hval_pt : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖policyExtendZero (Ψ q) x - policyExtendZero (Ψ p) x‖ ^ 2 ≤
          2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2 := by
      intro x hx
      have hxR : ‖x‖ ≤ R_X := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_X hx
      have hxD : ‖x‖ ≤ D := by linarith [le_max_left R_X 0]
      have hsub : policyExtendZero (Ψ q) x - policyExtendZero (Ψ p) x =
          (Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x + (q.1.2 - p.1.2) := by
        rw [policyExtendZero_of_mem _ hx, policyExtendZero_of_mem _ hx]
        change affineFun q.1.1 q.1.2 x - affineFun p.1.1 p.1.2 x = _
        rw [affineFun_sub, affineFun]
      rw [hsub]
      have hnorm : ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x +
          (q.1.2 - p.1.2)‖ ≤ ‖q.1.1 - p.1.1‖ * D + ‖q.1.2 - p.1.2‖ := by
        have hlin : ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x‖ ≤
            ‖q.1.1 - p.1.1‖ * ‖x‖ := by
          calc ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x‖
              ≤ ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap‖ * ‖x‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖q.1.1 - p.1.1‖ * ‖x‖ := by rw [norm_toEuclideanCLM_eq]
        calc ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x +
                (q.1.2 - p.1.2)‖
            ≤ ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x‖ +
                ‖q.1.2 - p.1.2‖ := norm_add_le _ _
          _ ≤ ‖q.1.1 - p.1.1‖ * ‖x‖ + ‖q.1.2 - p.1.2‖ := by gcongr
          _ ≤ ‖q.1.1 - p.1.1‖ * D + ‖q.1.2 - p.1.2‖ := by gcongr
      calc ‖(Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap x +
              (q.1.2 - p.1.2)‖ ^ 2
          ≤ (‖q.1.1 - p.1.1‖ * D + ‖q.1.2 - p.1.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ 2 * (‖q.1.1 - p.1.1‖ * D) ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2 := by
            nlinarith [sq_nonneg (‖q.1.1 - p.1.1‖ * D - ‖q.1.2 - p.1.2‖)]
        _ = 2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2 := by ring
    have hval_int : ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖policyExtendZero (Ψ q) x - policyExtendZero (Ψ p) x‖ ^ 2 ≤
        V * (2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2) := by
      have hint_rhs : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin nx) ↦
          2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2)
          (X : Set (EuclideanSpace ℝ (Fin nx))) :=
        integrableOn_const (hs := X.isCompact.measure_lt_top.ne)
      calc ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
              ‖policyExtendZero (Ψ q) x - policyExtendZero (Ψ p) x‖ ^ 2
          ≤ ∫ _ in (X : Set (EuclideanSpace ℝ (Fin nx))),
              (2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2) :=
            setIntegral_mono_on (integrableOn_policyExtendZero_sub_sq (Ψ q) (Ψ p))
              hint_rhs X.isCompact.isClosed.measurableSet hval_pt
        _ = V * (2 * ‖q.1.1 - p.1.1‖ ^ 2 * D ^ 2 + 2 * ‖q.1.2 - p.1.2‖ ^ 2) := by
            simp [V, smul_eq_mul]
    have hgrad_ae : (fun x ↦ ‖weakJacobian (Ψ q) x - weakJacobian (Ψ p) x‖ ^ 2) =ᵐ[
        volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))]
        fun _ ↦ ‖clmToJacobianCLM nx nu
          (Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap‖ ^ 2 := by
      filter_upwards [weakJacobian_affineLipPolicy q.1.1 q.1.2 q.2.2,
        weakJacobian_affineLipPolicy p.1.1 p.1.2 p.2.2] with x hxq hxp
      rw [hxq, hxp, ← map_sub, toEuclideanCLM_sub]
    have hgrad_int : ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖weakJacobian (Ψ q) x - weakJacobian (Ψ p) x‖ ^ 2 ≤
        V * ((nx : ℝ) * ‖q.1.1 - p.1.1‖ ^ 2) := by
      rw [integral_congr_ae hgrad_ae]
      simp only [setIntegral_const, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hVnonneg
      have hnorm : ‖clmToJacobianCLM nx nu
          (Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap‖ ≤
          √(nx : ℝ) * ‖q.1.1 - p.1.1‖ := by
        have h := norm_clmToJacobianCLM_le
          (Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap
        rwa [norm_toEuclideanCLM_eq] at h
      calc ‖clmToJacobianCLM nx nu
              (Matrix.toEuclideanLin (q.1.1 - p.1.1)).toContinuousLinearMap‖ ^ 2
          ≤ (√(nx : ℝ) * ‖q.1.1 - p.1.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (nx : ℝ) * ‖q.1.1 - p.1.1‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsq_le : hilbertSobolevDist (Ψ q) (Ψ p) ^ 2 ≤
        (2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ ^ 2 +
          (2 * V) * ‖q.1.2 - p.1.2‖ ^ 2 := by
      rw [hilbertSobolevDist_sq_eq_integral]
      linarith [hval_int, hgrad_int]
    have hsqrt_le : hilbertSobolevDist (Ψ q) (Ψ p) ≤
        √(2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ +
          √(2 * V) * ‖q.1.2 - p.1.2‖ := by
      calc hilbertSobolevDist (Ψ q) (Ψ p)
          = √(hilbertSobolevDist (Ψ q) (Ψ p) ^ 2) :=
            (Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)).symm
        _ ≤ √((2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ ^ 2 +
              (2 * V) * ‖q.1.2 - p.1.2‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ ≤ √((2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ ^ 2) +
              √((2 * V) * ‖q.1.2 - p.1.2‖ ^ 2) :=
            sqrt_add_le_aux (by positivity) (by positivity)
        _ = √(2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ +
              √(2 * V) * ‖q.1.2 - p.1.2‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    calc hilbertSobolevDist (Ψ q) (Ψ p)
        ≤ √(2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ +
            √(2 * V) * ‖q.1.2 - p.1.2‖ := hsqrt_le
      _ < √(2 * V * D ^ 2 + V * (nx : ℝ)) * (ε / C) + √(2 * V) * (ε / C) +
            1 * (ε / C) := by
          have h1 : √(2 * V * D ^ 2 + V * (nx : ℝ)) * ‖q.1.1 - p.1.1‖ ≤
              √(2 * V * D ^ 2 + V * (nx : ℝ)) * (ε / C) :=
            mul_le_mul_of_nonneg_left hK_dist.le (Real.sqrt_nonneg _)
          have h2 : √(2 * V) * ‖q.1.2 - p.1.2‖ ≤ √(2 * V) * (ε / C) :=
            mul_le_mul_of_nonneg_left hk_dist.le (Real.sqrt_nonneg _)
          linarith [div_pos hε hCpos]
      _ = ε := by
          have hCne : C ≠ 0 := hCpos.ne'
          dsimp only [C]
          field_simp
  exact isCompact_range hcont

/-- $C^0$ domination by `hilbertSobolevDist` for arbitrary affine policies whenever `X` contains
an open ball `Metric.ball c r` of positive radius `r > 0`. -/
theorem exists_dist_le_mul_hilbertSobolevDist_affine_of_ball {nx nu : ℕ}
    {X : EuclideanDomain nx} (U : EuclideanDomain nu)
    (c : EuclideanSpace ℝ (Fin nx)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball c r ⊆ (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₁ K₂ : Matrix (Fin nu) (Fin nx) ℝ) (k₁ k₂ : EuclideanSpace ℝ (Fin nu))
        (h₁ : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
          affineFun K₁ k₁ x ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
        (h₂ : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
          affineFun K₂ k₂ x ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
        (x : ↥(X : Set (EuclideanSpace ℝ (Fin nx)))),
        dist (affineLipPolicy K₁ k₁ h₁ x) (affineLipPolicy K₂ k₂ h₂ x) ≤
          C * hilbertSobolevDist (affineLipPolicy K₁ k₁ h₁) (affineLipPolicy K₂ k₂ h₂) := by
  let B : Set (EuclideanSpace ℝ (Fin nx)) := Metric.ball c r
  let V : ℝ := volume.real B
  have hB_pos : 0 < volume B := Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hr⟩
  have hB_lt_top : volume B < ⊤ := measure_ball_lt_top
  have hVpos : 0 < V := ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  let D : ℝ := Metric.diam (X : Set (EuclideanSpace ℝ (Fin nx)))
  have hcX : c ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := hball (Metric.mem_ball_self hr)
  have hDnonneg : 0 ≤ D := Metric.diam_nonneg
  let C : ℝ := D / √V + √(2 * (1 + r ^ 2) / V) + 1
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun K₁ K₂ k₁ k₂ h₁ h₂ x ↦ ?_⟩
  let μ₁ := affineLipPolicy K₁ k₁ h₁
  let μ₂ := affineLipPolicy K₂ k₂ h₂
  let A : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu) :=
    (Matrix.toEuclideanLin (K₁ - K₂)).toContinuousLinearMap
  let m : EuclideanSpace ℝ (Fin nu) := affineFun (K₁ - K₂) (k₁ - k₂) c
  have hm_eq : ∀ y : EuclideanSpace ℝ (Fin nx),
      affineFun (K₁ - K₂) (k₁ - k₂) y = A (y - c) + m := by
    intro y
    simp only [m, A, affineFun, map_sub]
    abel
  have hgrad_ae : (fun y ↦ ‖weakJacobian μ₁ y - weakJacobian μ₂ y‖ ^ 2) =ᵐ[
      volume.restrict B] fun _ ↦ ‖clmToJacobianCLM nx nu A‖ ^ 2 := by
    have hXae1 := (weakJacobian_affineLipPolicy K₁ k₁ h₁).filter_mono
      (ae_mono (Measure.restrict_mono hball le_rfl))
    have hXae2 := (weakJacobian_affineLipPolicy K₂ k₂ h₂).filter_mono
      (ae_mono (Measure.restrict_mono hball le_rfl))
    filter_upwards [hXae1, hXae2] with y hy₁ hy₂
    rw [hy₁, hy₂, ← map_sub, toEuclideanCLM_sub]
  have hVA : V * ‖A‖ ^ 2 ≤ hilbertSobolevDist μ₁ μ₂ ^ 2 := by
    have hJac : V * ‖clmToJacobianCLM nx nu A‖ ^ 2 ≤
        ∫ y in (X : Set (EuclideanSpace ℝ (Fin nx))),
          ‖weakJacobian μ₁ y - weakJacobian μ₂ y‖ ^ 2 := by
      calc V * ‖clmToJacobianCLM nx nu A‖ ^ 2
          = ∫ _ in B, ‖clmToJacobianCLM nx nu A‖ ^ 2 := by
            simp [V, smul_eq_mul]
        _ = ∫ y in B, ‖weakJacobian μ₁ y - weakJacobian μ₂ y‖ ^ 2 :=
            (integral_congr_ae hgrad_ae).symm
        _ ≤ ∫ y in (X : Set (EuclideanSpace ℝ (Fin nx))),
              ‖weakJacobian μ₁ y - weakJacobian μ₂ y‖ ^ 2 :=
            setIntegral_mono_set (integrableOn_weakJacobian_sub_sq μ₁ μ₂)
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall fun _ hx ↦ hball hx)
    have hop : ‖A‖ ^ 2 ≤ ‖clmToJacobianCLM nx nu A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_norm_clmToJacobianCLM A) 2
    calc V * ‖A‖ ^ 2 ≤ V * ‖clmToJacobianCLM nx nu A‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hop hVpos.le
      _ ≤ ∫ y in (X : Set (EuclideanSpace ℝ (Fin nx))),
            ‖weakJacobian μ₁ y - weakJacobian μ₂ y‖ ^ 2 := hJac
      _ ≤ hilbertSobolevDist μ₁ μ₂ ^ 2 := integral_weakJacobian_sub_sq_le μ₁ μ₂
  have hm_pt : ∀ y ∈ B,
      ‖m‖ ^ 2 ≤ 2 * ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 + 2 * r ^ 2 * ‖A‖ ^ 2 := by
    intro y hy
    have hyX : y ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := hball hy
    have hyr : ‖y - c‖ ≤ r := by
      simpa [B, Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.1 hy).le
    have hm_sub : m = (policyExtendZero μ₁ y - policyExtendZero μ₂ y) - A (y - c) := by
      rw [policyExtendZero_of_mem _ hyX, policyExtendZero_of_mem _ hyX,
        affineLipPolicy_apply, affineLipPolicy_apply, affineFun_sub, hm_eq y]
      abel
    have hnorm : ‖m‖ ≤ ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ + ‖A‖ * r := by
      calc ‖m‖ = ‖(policyExtendZero μ₁ y - policyExtendZero μ₂ y) - A (y - c)‖ := by rw [hm_sub]
        _ ≤ ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ + ‖A (y - c)‖ := norm_sub_le _ _
        _ ≤ ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ + ‖A‖ * ‖y - c‖ := by
              gcongr; exact A.le_opNorm _
        _ ≤ ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ + ‖A‖ * r := by
              gcongr
    calc ‖m‖ ^ 2 ≤ (‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ + ‖A‖ * r) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 + 2 * (‖A‖ * r) ^ 2 := by
          nlinarith [sq_nonneg (‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ - ‖A‖ * r)]
      _ = 2 * ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 + 2 * r ^ 2 * ‖A‖ ^ 2 := by ring
  have hint_val := integrableOn_policyExtendZero_sub_sq μ₁ μ₂
  have hVm : V * ‖m‖ ^ 2 ≤ 2 * (1 + r ^ 2) * hilbertSobolevDist μ₁ μ₂ ^ 2 := by
    have hint_B : IntegrableOn (fun y ↦ ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2) B :=
      hint_val.mono_set hball
    have hint_const_m : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin nx) ↦ ‖m‖ ^ 2) B :=
      integrableOn_const (hs := hB_lt_top.ne)
    have hint_rhs : IntegrableOn (fun y ↦
        2 * ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 + 2 * r ^ 2 * ‖A‖ ^ 2) B :=
      (hint_B.const_mul 2).add (integrableOn_const (hs := hB_lt_top.ne))
    have hB_int : ∫ y in B, ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 ≤
        hilbertSobolevDist μ₁ μ₂ ^ 2 := by
      calc ∫ y in B, ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2
          ≤ ∫ y in (X : Set (EuclideanSpace ℝ (Fin nx))),
              ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2 :=
            setIntegral_mono_set hint_val (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall fun _ hx ↦ hball hx)
        _ ≤ hilbertSobolevDist μ₁ μ₂ ^ 2 := integral_policyExtendZero_sub_sq_le μ₁ μ₂
    have hmono := setIntegral_mono_on hint_const_m hint_rhs Metric.isOpen_ball.measurableSet hm_pt
    rw [integral_add (hint_B.const_mul 2) (integrableOn_const (hs := hB_lt_top.ne)),
      integral_const_mul] at hmono
    simp only [setIntegral_const, smul_eq_mul] at hmono
    have hmono' : V * ‖m‖ ^ 2 ≤
        (2 * ∫ y in B, ‖policyExtendZero μ₁ y - policyExtendZero μ₂ y‖ ^ 2) +
          V * (2 * r ^ 2 * ‖A‖ ^ 2) := by
      simpa [V] using hmono
    have h2r : 2 * r ^ 2 * (V * ‖A‖ ^ 2) ≤ 2 * r ^ 2 * hilbertSobolevDist μ₁ μ₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hVA (by positivity)
    linarith [hB_int, h2r, hmono']
  have hA_bound : ‖A‖ ≤ hilbertSobolevDist μ₁ μ₂ / √V := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hVpos)]
    calc ‖A‖ * √V = √(V * ‖A‖ ^ 2) := by
          rw [mul_comm, Real.sqrt_mul hVpos.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √(hilbertSobolevDist μ₁ μ₂ ^ 2) := Real.sqrt_le_sqrt hVA
      _ = hilbertSobolevDist μ₁ μ₂ := Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)
  have hm_bound : ‖m‖ ≤ √(2 * (1 + r ^ 2) / V) * hilbertSobolevDist μ₁ μ₂ := by
    have hdiv : ‖m‖ ^ 2 ≤ (2 * (1 + r ^ 2) / V) * hilbertSobolevDist μ₁ μ₂ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hVpos]
      linarith
    calc ‖m‖ = √(‖m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((2 * (1 + r ^ 2) / V) * hilbertSobolevDist μ₁ μ₂ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = √(2 * (1 + r ^ 2) / V) * hilbertSobolevDist μ₁ μ₂ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)]
  have hxc : ‖x.1 - c‖ ≤ D := by
    simpa [D, dist_eq_norm] using Metric.dist_le_diam_of_mem X.isCompact.isBounded x.2 hcX
  have hdist : dist (μ₁ x) (μ₂ x) = ‖A (x.1 - c) + m‖ := by
    change dist (μ₁ x).1 (μ₂ x).1 = _
    rw [dist_eq_norm, affineLipPolicy_apply, affineLipPolicy_apply, affineFun_sub, hm_eq x.1]
  rw [hdist]
  calc ‖A (x.1 - c) + m‖
      ≤ ‖A (x.1 - c)‖ + ‖m‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖x.1 - c‖ + ‖m‖ := by gcongr; exact A.le_opNorm _
    _ ≤ (hilbertSobolevDist μ₁ μ₂ / √V) * D +
          √(2 * (1 + r ^ 2) / V) * hilbertSobolevDist μ₁ μ₂ := by
          gcongr
          exact div_nonneg (hilbertSobolevDist_nonneg _ _) (Real.sqrt_nonneg _)
    _ = (D / √V + √(2 * (1 + r ^ 2) / V)) * hilbertSobolevDist μ₁ μ₂ := by ring
    _ ≤ C * hilbertSobolevDist μ₁ μ₂ := by
        gcongr
        · exact hilbertSobolevDist_nonneg _ _
        · dsimp only [C]; linarith

/-- $C^0$ domination by `hilbertSobolevDist` over `affinePolicySet X U L` whenever `X` contains a
closed ball `Metric.closedBall c r ⊆ interior X` of positive radius `r > 0`. -/
theorem exists_dist_le_mul_hilbertSobolevDist_affine {nx nu : ℕ}
    {X : EuclideanDomain nx} (U : EuclideanDomain nu) (L : ℝ≥0)
    (c : EuclideanSpace ℝ (Fin nx)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ interior (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ∈ affinePolicySet X U L, ∀ ν ∈ affinePolicySet X U L,
      ∀ x : ↥(X : Set (EuclideanSpace ℝ (Fin nx))),
        dist (μ x) (ν x) ≤ C * hilbertSobolevDist μ ν := by
  have hball' : Metric.ball c r ⊆ (X : Set (EuclideanSpace ℝ (Fin nx))) :=
    Metric.ball_subset_closedBall.trans (hball.trans interior_subset)
  obtain ⟨C, hCpos, hC⟩ :=
    exists_dist_le_mul_hilbertSobolevDist_affine_of_ball U c r hr hball'
  refine ⟨C, hCpos, ?_⟩
  rintro μ ⟨K₁, k₁, h₁, _, rfl⟩ ν ⟨K₂, k₂, h₂, _, rfl⟩ x
  exact hC K₁ K₂ k₁ k₂ h₁ h₂ x

/-- `hilbertSobolevDist` separates distinct policies in `affinePolicySet X U L` whenever `X`
contains a positive-radius closed ball in its interior. -/
theorem affinePolicySet_eq_of_hilbertSobolevDist_eq_zero {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {L : ℝ≥0}
    (c : EuclideanSpace ℝ (Fin nx)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ interior (X : Set (EuclideanSpace ℝ (Fin nx))))
    {μ ν : LipPolicy X U} (hμ : μ ∈ affinePolicySet X U L) (hν : ν ∈ affinePolicySet X U L)
    (h0 : hilbertSobolevDist μ ν = 0) : μ = ν := by
  obtain ⟨C, _, hC⟩ := exists_dist_le_mul_hilbertSobolevDist_affine U L c r hr hball
  ext1 x
  have hd : dist (μ x) (ν x) ≤ 0 := by
    simpa [h0] using hC μ hμ ν hν x
  exact dist_le_zero.1 hd

end AffineSection

/-! ### 2. 1D Sobolev embedding $H^1([a, b]) \hookrightarrow C^0([a, b])$ -/

section Sobolev1DSection

/-- Compact interval domain $[a, b] \subseteq \mathbb{R}^1$ for $a < b$. -/
@[expose] def intervalDomain (a b : ℝ) (hab : a < b) : EuclideanDomain 1 :=
  boxDomain (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab.le)

/-- Membership criterion for `intervalDomain a b hab`. -/
@[simp]
theorem mem_intervalDomain {a b : ℝ} {hab : a < b} (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intervalDomain a b hab ↔ x 0 ∈ Set.Icc a b := by
  change x ∈ boxDomain (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab.le) ↔ _
  rw [mem_boxDomain]
  constructor
  · intro h; exact h 0
  · intro h i; rw [Fin.eq_zero i]; exact h

private def e1M : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem e1M_apply (x : EuclideanSpace ℝ (Fin 1)) : e1M x = x 0 := rfl

private theorem e1M_symm_apply (t : ℝ) : e1M.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private theorem measurePreserving_e1M : MeasurePreserving e1M volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem lipschitzWith_e1M_symm : LipschitzWith 1 e1M.symm := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [e1M_symm_apply, Real.dist_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem hasDerivAt_e1M_symm (t : ℝ) :
    HasDerivAt e1M.symm (EuclideanSpace.single 0 (1 : ℝ)) t := by
  have hlin : (fun u : ℝ ↦ u • EuclideanSpace.single 0 (1 : ℝ)) = e1M.symm := by
    ext u i
    rw [Fin.eq_zero i]
    simp [e1M_symm_apply, EuclideanSpace.single]
  rw [← hlin]
  exact ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).congr_deriv
    (one_smul ℝ _)

private theorem sq_setIntegral_le_volume_mul_setIntegral_sq {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume.real S) (hS_lt : volume S ≠ ⊤)
    {f : ℝ → ℝ} (hf1 : IntegrableOn f S) (hf2 : IntegrableOn (fun t ↦ |f t| ^ 2) S) :
    (∫ t in S, |f t|) ^ 2 ≤ volume.real S * ∫ t in S, |f t| ^ 2 := by
  let V : ℝ := volume.real S
  let A : ℝ := ∫ t in S, |f t|
  have h1 : IntegrableOn (fun t ↦ V * |f t|) S := hf1.abs.const_mul V
  have h2 : IntegrableOn (fun t ↦ A) S := integrableOn_const (hs := hS_lt)
  have h_prod : IntegrableOn (fun t ↦ 2 * V * A * |f t|) S := by
    change Integrable (fun t ↦ 2 * V * A * |f t|) (volume.restrict S)
    simpa only [mul_assoc] using hf1.abs.const_mul (2 * V * A)
  have hnonneg : 0 ≤ ∫ t in S, (V * |f t| - A) ^ 2 :=
    setIntegral_nonneg hS_meas fun t _ ↦ sq_nonneg _
  have hexpand : ∫ t in S, (V * |f t| - A) ^ 2 =
      V ^ 2 * (∫ t in S, |f t| ^ 2) - V * A ^ 2 := by
    have h_eq : ∫ t in S, (V * |f t| - A) ^ 2 =
        ∫ t in S, (V ^ 2 * |f t| ^ 2 - 2 * V * A * |f t| + A ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
    have h_add : ∫ t in S, (V ^ 2 * |f t| ^ 2 - 2 * V * A * |f t| + A ^ 2) =
        (∫ t in S, (V ^ 2 * |f t| ^ 2 - 2 * V * A * |f t|)) + ∫ _ in S, A ^ 2 :=
      integral_add ((hf2.const_mul (V ^ 2)).sub h_prod) (integrableOn_const (hs := hS_lt))
    have h_sub : ∫ t in S, (V ^ 2 * |f t| ^ 2 - 2 * V * A * |f t|) =
        (∫ t in S, V ^ 2 * |f t| ^ 2) - ∫ t in S, 2 * V * A * |f t| :=
      integral_sub (hf2.const_mul (V ^ 2)) h_prod
    have hmul1 : ∫ t in S, V ^ 2 * |f t| ^ 2 = V ^ 2 * ∫ t in S, |f t| ^ 2 :=
      integral_const_mul _ _
    have hmul2 : ∫ t in S, 2 * V * A * |f t| = 2 * V * A * A := by
      simpa [A, mul_assoc] using integral_const_mul (2 * V * A) (fun t ↦ |f t|)
    have hconst : ∫ _ in S, A ^ 2 = V * A ^ 2 := by simp [V, smul_eq_mul]
    rw [h_eq, h_add, h_sub, hmul1, hmul2, hconst]
    ring
  rw [hexpand] at hnonneg
  have hVA : V * A ^ 2 ≤ V ^ 2 * (∫ t in S, |f t| ^ 2) := by linarith
  have hmul : V * A ^ 2 ≤ V * (V * ∫ t in S, |f t| ^ 2) := by linarith
  exact (mul_le_mul_iff_right₀ hS_pos).1 hmul

/-- Genuine 1D Sobolev embedding $H^1([a, b]) \hookrightarrow C^0([a, b])$: on any non-degenerate
interval $[a, b]$ ($a < b$), `hilbertSobolevDist` uniformly dominates the $C^0$ distance for
*all* pairs of `LipPolicy (intervalDomain a b hab) U`. -/
theorem exists_dist_le_mul_hilbertSobolevDist_interval {nu : ℕ} {a b : ℝ} (hab : a < b)
    (U : EuclideanDomain nu) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : LipPolicy (intervalDomain a b hab) U,
      ∀ x : ↥(intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1))),
        dist (μ x) (ν x) ≤ C * hilbertSobolevDist μ ν := by
  let L_len : ℝ := b - a
  have hLpos : 0 < L_len := sub_pos.2 hab
  let C : ℝ := 1 / √L_len + √L_len + 1
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun μ ν x ↦ ?_⟩
  let g : ℝ → EuclideanSpace ℝ (Fin nu) :=
    fun t ↦ mcShaneExtend μ (e1M.symm t) - mcShaneExtend ν (e1M.symm t)
  have hμ_lip := (lipschitzWith_mcShaneExtend μ).comp lipschitzWith_e1M_symm
  have hν_lip := (lipschitzWith_mcShaneExtend ν).comp lipschitzWith_e1M_symm
  let K : ℝ≥0 := (Real.sqrt nu).toNNReal * μ.lipConst + (Real.sqrt nu).toNNReal * ν.lipConst
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm]
    have hsub : g s - g t = (mcShaneExtend μ (e1M.symm s) - mcShaneExtend μ (e1M.symm t)) -
        (mcShaneExtend ν (e1M.symm s) - mcShaneExtend ν (e1M.symm t)) := by
      dsimp only [g]; abel
    rw [hsub]
    calc ‖(mcShaneExtend μ (e1M.symm s) - mcShaneExtend μ (e1M.symm t)) -
            (mcShaneExtend ν (e1M.symm s) - mcShaneExtend ν (e1M.symm t))‖
        ≤ ‖mcShaneExtend μ (e1M.symm s) - mcShaneExtend μ (e1M.symm t)‖ +
            ‖mcShaneExtend ν (e1M.symm s) - mcShaneExtend ν (e1M.symm t)‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt nu * (μ.lipConst : ℝ) * 1) * dist s t +
            (Real.sqrt nu * (ν.lipConst : ℝ) * 1) * dist s t := by
          gcongr
          · simpa [dist_eq_norm] using hμ_lip.dist_le_mul s t
          · simpa [dist_eq_norm] using hν_lip.dist_le_mul s t
      _ = (K : ℝ) * dist s t := by
          simp [K, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]; ring
  have hI_symm : e1M.symm ⁻¹' (intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1))) =
      Set.Icc a b := by
    ext t
    change e1M.symm t ∈ (intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1))) ↔ _
    rw [SetLike.mem_coe, mem_intervalDomain]
    rfl
  have hdiff_μ : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      DifferentiableAt ℝ (mcShaneExtend μ) (e1M.symm t) := by
    have h1 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        DifferentiableAt ℝ (mcShaneExtend μ) y :=
      (lipschitzWith_mcShaneExtend μ).ae_differentiableAt
    have h2 : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ (mcShaneExtend μ) (e1M.symm t) :=
      measurePreserving_e1M.symm.quasiMeasurePreserving.ae h1
    exact ae_restrict_of_ae h2
  have hdiff_ν : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      DifferentiableAt ℝ (mcShaneExtend ν) (e1M.symm t) := by
    have h1 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        DifferentiableAt ℝ (mcShaneExtend ν) y :=
      (lipschitzWith_mcShaneExtend ν).ae_differentiableAt
    have h2 : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ (mcShaneExtend ν) (e1M.symm t) :=
      measurePreserving_e1M.symm.quasiMeasurePreserving.ae h1
    exact ae_restrict_of_ae h2
  have hjac_μ : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      weakJacobian μ (e1M.symm t) =
        clmToJacobianCLM 1 nu (fderiv ℝ (mcShaneExtend μ) (e1M.symm t)) := by
    have hX := (ae_restrict_iff' (intervalDomain a b hab).isCompact.isClosed.measurableSet).1
      (weakJacobian_ae_eq_of_eqOn μ (mcShaneExtend_eqOn μ)
        (ae_restrict_of_ae (lipschitzWith_mcShaneExtend μ).ae_differentiableAt))
    have hX' := measurePreserving_e1M.symm.quasiMeasurePreserving.ae hX
    filter_upwards [ae_restrict_of_ae hX', ae_restrict_mem measurableSet_Icc] with t ht htIcc
    exact ht (by rw [SetLike.mem_coe, mem_intervalDomain]; simpa [e1M_symm_apply] using htIcc)
  have hjac_ν : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      weakJacobian ν (e1M.symm t) =
        clmToJacobianCLM 1 nu (fderiv ℝ (mcShaneExtend ν) (e1M.symm t)) := by
    have hX := (ae_restrict_iff' (intervalDomain a b hab).isCompact.isClosed.measurableSet).1
      (weakJacobian_ae_eq_of_eqOn ν (mcShaneExtend_eqOn ν)
        (ae_restrict_of_ae (lipschitzWith_mcShaneExtend ν).ae_differentiableAt))
    have hX' := measurePreserving_e1M.symm.quasiMeasurePreserving.ae hX
    filter_upwards [ae_restrict_of_ae hX', ae_restrict_mem measurableSet_Icc] with t ht htIcc
    exact ht (by rw [SetLike.mem_coe, mem_intervalDomain]; simpa [e1M_symm_apply] using htIcc)
  have hderiv_coord_ae : ∀ i : Fin nu, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      deriv (fun u ↦ (g u) i) t =
        (weakJacobian μ (e1M.symm t) - weakJacobian ν (e1M.symm t)) (i, 0) := by
    intro i
    filter_upwards [hdiff_μ, hdiff_ν, hjac_μ, hjac_ν] with t htμ htν hjμ hjν
    have hg_at : HasDerivAt g ((fderiv ℝ (mcShaneExtend μ) (e1M.symm t) -
        fderiv ℝ (mcShaneExtend ν) (e1M.symm t)) (EuclideanSpace.single 0 (1 : ℝ))) t := by
      have h1 := htμ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_e1M_symm t)
      have h2 := htν.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_e1M_symm t)
      exact h1.fun_sub h2
    let pr : EuclideanSpace ℝ (Fin nu) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin nu ↦ ℝ) i
    have hi_at : HasDerivAt (fun u ↦ (g u) i)
        (pr ((fderiv ℝ (mcShaneExtend μ) (e1M.symm t) -
          fderiv ℝ (mcShaneExtend ν) (e1M.symm t)) (EuclideanSpace.single 0 (1 : ℝ)))) t :=
      pr.hasFDerivAt.comp_hasDerivAt t hg_at
    rw [hi_at.deriv]
    simp [pr, hjμ, hjν, clmToJacobianCLM_apply]
  have hint_val_Icc : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc a b) :=
    (hg_lip.continuous.norm.pow 2).continuousOn.integrableOn_Icc
  have hint_val_1 : IntegrableOn g (Set.Icc a b) :=
    hg_lip.continuous.continuousOn.integrableOn_Icc
  have hIcc_vol : volume.real (Set.Icc a b) = L_len := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hLpos.le]
  have hIcc_lt : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hval_int_le : ∫ t in Set.Icc a b, ‖g t‖ ^ 2 ≤ hilbertSobolevDist μ ν ^ 2 := by
    have heq_on : ∀ t ∈ Set.Icc a b,
        ‖g t‖ ^ 2 = ‖policyExtendZero μ (e1M.symm t) - policyExtendZero ν (e1M.symm t)‖ ^ 2 := by
      intro t ht
      have htI : e1M.symm t ∈ (intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1))) := by
        rw [SetLike.mem_coe, mem_intervalDomain]; simpa [e1M_symm_apply] using ht
      dsimp only [g]
      rw [policyExtendZero_of_mem _ htI, policyExtendZero_of_mem _ htI,
        mcShaneExtend_eq_of_mem μ htI, mcShaneExtend_eq_of_mem ν htI]
    rw [setIntegral_congr_fun measurableSet_Icc heq_on, ← hI_symm]
    rw [measurePreserving_e1M.symm.setIntegral_preimage_emb e1M.symm.measurableEmbedding
      (fun y ↦ ‖policyExtendZero μ y - policyExtendZero ν y‖ ^ 2)
      (intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1)))]
    exact integral_policyExtendZero_sub_sq_le μ ν
  have hgrad_int_le : ∫ t in Set.Icc a b,
      ‖weakJacobian μ (e1M.symm t) - weakJacobian ν (e1M.symm t)‖ ^ 2 ≤
      hilbertSobolevDist μ ν ^ 2 := by
    rw [← hI_symm]
    rw [measurePreserving_e1M.symm.setIntegral_preimage_emb e1M.symm.measurableEmbedding
      (fun y ↦ ‖weakJacobian μ y - weakJacobian ν y‖ ^ 2)
      (intervalDomain a b hab : Set (EuclideanSpace ℝ (Fin 1)))]
    exact integral_weakJacobian_sub_sq_le μ ν
  have hdiff_bound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖g t - g s‖ ≤ √L_len * hilbertSobolevDist μ ν := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · simpa [norm_sub_rev] using this t ht s hs (le_of_not_ge hst)
    have hg_coord_lip : ∀ i : Fin nu, LipschitzWith K (fun u ↦ (g u) i) := fun i ↦ by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      calc dist ((g u) i) ((g v) i) = |(g u - g v) i| := Real.dist_eq _ _
        _ ≤ ‖g u - g v‖ := PiLp.norm_apply_le (g u - g v) i
        _ ≤ (K : ℝ) * dist u v := hg_lip.dist_le_mul u v
    have hint_deriv : ∀ i : Fin nu,
        IntegrableOn (fun u ↦ deriv (fun v ↦ (g v) i) u) (Set.Icc a b) := fun i ↦ by
      have hac_ab : AbsolutelyContinuousOnInterval (fun u ↦ (g u) i) a b :=
        (hg_coord_lip i).lipschitzOnWith.absolutelyContinuousOnInterval
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1
        hac_ab.intervalIntegrable_deriv
    have hint_sq : ∀ i : Fin nu,
        IntegrableOn (fun u ↦ |deriv (fun v ↦ (g v) i) u| ^ 2) (Set.Icc a b) := fun i ↦ by
      have hbd : ∀ u, |deriv (fun v ↦ (g v) i) u| ^ 2 ≤ (K : ℝ) ^ 2 := fun u ↦ by
        have hd : ‖deriv (fun v ↦ (g v) i) u‖ ≤ K :=
          norm_deriv_le_of_lipschitz (hg_coord_lip i)
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hd) 2
      have hconst : IntegrableOn (fun _ : ℝ ↦ (K : ℝ) ^ 2) (Set.Icc a b) :=
        integrableOn_const (hs := hIcc_lt)
      exact hconst.mono' ((hint_deriv i).aestronglyMeasurable.norm.pow 2)
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd u)
    have hderiv_sq_ae : ∀ i : Fin nu, (fun u ↦ |deriv (fun v ↦ (g v) i) u| ^ 2) =ᵐ[
        volume.restrict (Set.Icc a b)]
        fun u ↦ ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 :=
      fun i ↦ by
        filter_upwards [hderiv_coord_ae i] with u hu
        rw [hu, sq_abs]
    have hsq_coord : ∀ i : Fin nu, ((g t) i - (g s) i) ^ 2 ≤
        L_len * ∫ u in Set.Icc a b,
          ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 := by
      intro i
      have hac : AbsolutelyContinuousOnInterval (fun u ↦ (g u) i) s t :=
        (hg_coord_lip i).lipschitzOnWith.absolutelyContinuousOnInterval
      have hftc : ∫ u in s..t, deriv (fun v ↦ (g v) i) u = (g t) i - (g s) i :=
        hac.integral_deriv_eq_sub
      have habs_le : |(g t) i - (g s) i| ≤ ∫ u in Set.Icc a b, |deriv (fun v ↦ (g v) i) u| := by
        rw [← hftc]
        calc |∫ u in s..t, deriv (fun v ↦ (g v) i) u|
            ≤ ∫ u in s..t, |deriv (fun v ↦ (g v) i) u| :=
              intervalIntegral.abs_integral_le_integral_abs hst
          _ = ∫ u in Set.Ioc s t, |deriv (fun v ↦ (g v) i) u| :=
              intervalIntegral.integral_of_le hst
          _ ≤ ∫ u in Set.Icc a b, |deriv (fun v ↦ (g v) i) u| :=
              setIntegral_mono_set (hint_deriv i).abs (Filter.Eventually.of_forall fun _ ↦
                abs_nonneg _)
                (Filter.Eventually.of_forall fun _ hu ↦
                  Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hs.1 ht.2) hu)
      have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq measurableSet_Icc
        (by rw [hIcc_vol]; exact hLpos) hIcc_lt (hint_deriv i) (hint_sq i)
      rw [hIcc_vol] at hcs
      calc ((g t) i - (g s) i) ^ 2 = |(g t) i - (g s) i| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ u in Set.Icc a b, |deriv (fun v ↦ (g v) i) u|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ ≤ L_len * ∫ u in Set.Icc a b, |deriv (fun v ↦ (g v) i) u| ^ 2 := hcs
        _ = L_len * ∫ u in Set.Icc a b,
              ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 := by
            rw [integral_congr_ae (hderiv_sq_ae i)]
    have hnorm_sq : ‖g t - g s‖ ^ 2 ≤ L_len * hilbertSobolevDist μ ν ^ 2 := by
      have hint_jac_i : ∀ i : Fin nu, IntegrableOn
          (fun u ↦ ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2)
          (Set.Icc a b) := fun i ↦ (hint_sq i).congr (hderiv_sq_ae i)
      calc ‖g t - g s‖ ^ 2 = ∑ i : Fin nu, ((g t) i - (g s) i) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; rfl
        _ ≤ ∑ i : Fin nu, L_len * ∫ u in Set.Icc a b,
              ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hsq_coord i
        _ = L_len * ∑ i : Fin nu, ∫ u in Set.Icc a b,
              ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = L_len * ∫ u in Set.Icc a b, ∑ i : Fin nu,
              ((weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)) (i, 0)) ^ 2 := by
            rw [← integral_finsetSum _ fun i _ ↦ hint_jac_i i]
        _ = L_len * ∫ u in Set.Icc a b,
              ‖weakJacobian μ (e1M.symm u) - weakJacobian ν (e1M.symm u)‖ ^ 2 := by
            congr 2; ext u
            rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right, Fin.sum_univ_one]
        _ ≤ L_len * hilbertSobolevDist μ ν ^ 2 :=
            mul_le_mul_of_nonneg_left hgrad_int_le hLpos.le
    calc ‖g t - g s‖ = √(‖g t - g s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(L_len * hilbertSobolevDist μ ν ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = √L_len * hilbertSobolevDist μ ν := by
          rw [Real.sqrt_mul hLpos.le, Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)]
  have hgt_bound : ∀ t ∈ Set.Icc a b,
      ‖g t‖ ≤ (1 / √L_len + √L_len) * hilbertSobolevDist μ ν := by
    intro t ht
    have hpt : ∀ s ∈ Set.Icc a b, ‖g t‖ ≤ ‖g s‖ + √L_len * hilbertSobolevDist μ ν := fun s hs ↦
      calc ‖g t‖ = ‖g s + (g t - g s)‖ := by congr 1; abel
        _ ≤ ‖g s‖ + ‖g t - g s‖ := norm_add_le _ _
        _ ≤ ‖g s‖ + √L_len * hilbertSobolevDist μ ν :=
            add_le_add le_rfl (hdiff_bound s hs t ht)
    have hint_norm : IntegrableOn (fun s ↦ ‖g s‖) (Set.Icc a b) := hint_val_1.norm
    have hmono := setIntegral_mono_on (integrableOn_const (hs := hIcc_lt))
      (hint_norm.add (integrableOn_const (hs := hIcc_lt))) measurableSet_Icc hpt
    change ∫ _ in Set.Icc a b, ‖g t‖ ≤
        ∫ s in Set.Icc a b, (‖g s‖ + √L_len * hilbertSobolevDist μ ν) at hmono
    rw [integral_add hint_norm (integrableOn_const (hs := hIcc_lt)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hIcc_vol] at hmono
    have hval_norm_sq : (∫ s in Set.Icc a b, ‖g s‖) ^ 2 ≤ L_len * hilbertSobolevDist μ ν ^ 2 := by
      have hint_sq_r : IntegrableOn (fun s ↦ |‖g s‖| ^ 2) (Set.Icc a b) := by
        simpa [sq_abs] using hint_val_Icc
      have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq measurableSet_Icc
        (by rw [hIcc_vol]; exact hLpos) hIcc_lt hint_norm hint_sq_r
      rw [hIcc_vol] at hcs
      have hcs' : (∫ s in Set.Icc a b, ‖g s‖) ^ 2 ≤ L_len * ∫ s in Set.Icc a b, ‖g s‖ ^ 2 := by
        simpa [abs_of_nonneg (norm_nonneg _), sq_abs] using hcs
      exact hcs'.trans (mul_le_mul_of_nonneg_left hval_int_le hLpos.le)
    have hval_norm : ∫ s in Set.Icc a b, ‖g s‖ ≤ √L_len * hilbertSobolevDist μ ν := by
      calc ∫ s in Set.Icc a b, ‖g s‖
          ≤ |∫ s in Set.Icc a b, ‖g s‖| := le_abs_self _
        _ = √((∫ s in Set.Icc a b, ‖g s‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(L_len * hilbertSobolevDist μ ν ^ 2) := Real.sqrt_le_sqrt hval_norm_sq
        _ = √L_len * hilbertSobolevDist μ ν := by
            rw [Real.sqrt_mul hLpos.le, Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)]
    have hLmul : L_len * ‖g t‖ ≤
        (√L_len + L_len * √L_len) * hilbertSobolevDist μ ν := by
      linarith [hmono, hval_norm]
    have hsqrt_div : (√L_len + L_len * √L_len) / L_len = 1 / √L_len + √L_len := by
      have hspos : √L_len ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
      have hsq : √L_len * √L_len = L_len := Real.mul_self_sqrt hLpos.le
      field_simp [hLpos.ne', hspos]
      nlinarith [hsq]
    calc ‖g t‖ = (L_len * ‖g t‖) / L_len := (mul_div_cancel_left₀ _ hLpos.ne').symm
      _ ≤ ((√L_len + L_len * √L_len) * hilbertSobolevDist μ ν) / L_len :=
          div_le_div_of_nonneg_right hLmul hLpos.le
      _ = ((√L_len + L_len * √L_len) / L_len) * hilbertSobolevDist μ ν := by ring
      _ = (1 / √L_len + √L_len) * hilbertSobolevDist μ ν := by rw [hsqrt_div]
  have hxIcc : x.1 0 ∈ Set.Icc a b := (mem_intervalDomain x.1).1 x.2
  have hge1 : dist (μ x) (ν x) = ‖g (x.1 0)‖ := by
    have heq_x : e1M.symm (x.1 0) = x.1 := by
      ext i; rw [Fin.eq_zero i]; rfl
    change dist (μ x).1 (ν x).1 = _
    rw [dist_eq_norm]
    dsimp only [g]
    rw [heq_x, mcShaneExtend_eq_of_mem μ x.2, mcShaneExtend_eq_of_mem ν x.2]
    rfl
  rw [hge1]
  calc ‖g (x.1 0)‖
      ≤ (1 / √L_len + √L_len) * hilbertSobolevDist μ ν := hgt_bound (x.1 0) hxIcc
    _ ≤ C * hilbertSobolevDist μ ν := by
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (hilbertSobolevDist_nonneg _ _)

end Sobolev1DSection

/-! ### 3. Ancillary policy family carrier and non-degenerate instances -/

section AncillaryFamilySection

/-- Genuine ancillary policy family over compact domains `X ⊆ ℝ^{nx}` and `U ⊆ ℝ^{nu}`.
In addition to nonemptiness and `d_L`-compactness (`isCompact_hilbertSobolev`), the structure
packages a uniform Lipschitz bound `lipBound` (ruled out from `d_L`-compactness alone by
`tentPolicy`) and a $C^0$-domination constant `domConst > 0` (ruled out in dimension `nx ≥ 2` by
`logSpikePolicy`). -/
structure AncillaryFamily {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu) where
  /-- Underlying set of admissible feedback policies. -/
  carrier : Set (LipPolicy X U)
  /-- Nonemptiness of the ancillary family. -/
  nonempty : carrier.Nonempty
  /-- Compactness in the Hilbert–Sobolev pseudometric `hilbertSobolevDist`. -/
  isCompact_hilbertSobolev : IsCompact carrier
  /-- Uniform Lipschitz constant shared by every policy in `carrier`. -/
  lipBound : ℝ≥0
  /-- Uniform Lipschitz bound across `carrier`. -/
  lipschitzWith : ∀ μ ∈ carrier, LipschitzWith lipBound μ
  /-- Positive $C^0$-domination constant relating uniform and Hilbert–Sobolev distances. -/
  domConst : ℝ
  /-- Strict positivity of `domConst`. -/
  domConst_pos : 0 < domConst
  /-- Pointwise $C^0$ domination by `hilbertSobolevDist` across `carrier`. -/
  dist_le_domConst_mul : ∀ μ ∈ carrier, ∀ ν ∈ carrier,
    ∀ x : ↥(X : Set (EuclideanSpace ℝ (Fin nx))),
      dist (μ x) (ν x) ≤ domConst * hilbertSobolevDist μ ν

/-- Every policy in `ℱ.carrier` is uniformly `ℱ.lipBound`-Lipschitz. -/
theorem AncillaryFamily.lipschitzWith_of_mem {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) {μ : LipPolicy X U}
    (hμ : μ ∈ ℱ.carrier) : LipschitzWith ℱ.lipBound μ :=
  ℱ.lipschitzWith μ hμ

/-- `hilbertSobolevDist` separates distinct policies in `ℱ.carrier`. -/
theorem AncillaryFamily.eq_of_hilbertSobolevDist_eq_zero {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) {μ ν : LipPolicy X U}
    (hμ : μ ∈ ℱ.carrier) (hν : ν ∈ ℱ.carrier) (h0 : hilbertSobolevDist μ ν = 0) : μ = ν := by
  ext1 x
  have hd : dist (μ x) (ν x) ≤ 0 := by
    simpa [h0] using ℱ.dist_le_domConst_mul μ hμ ν hν x
  exact dist_le_zero.1 hd

/-- The embedding `LipPolicy.toContinuousMap` maps `ℱ.carrier` onto a compact subset of
`C(↥X, ↥U)` with the uniform $C^0$ topology. -/
theorem AncillaryFamily.isCompact_toContinuousMap {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) :
    IsCompact (LipPolicy.toContinuousMap '' ℱ.carrier) := by
  have : CompactSpace ↥(X : Set (EuclideanSpace ℝ (Fin nx))) :=
    isCompact_iff_compactSpace.1 X.isCompact
  refine ℱ.isCompact_hilbertSobolev.image_of_continuousOn ?_
  rw [Metric.continuousOn_iff]
  intro μ hμ ε hε
  refine ⟨ε / (ℱ.domConst + 1), div_pos hε (by linarith [ℱ.domConst_pos]), fun ν hν hdist ↦ ?_⟩
  rw [dist_lipPolicy_eq_hilbertSobolevDist] at hdist
  have hle : dist ν.toContinuousMap μ.toContinuousMap ≤ ℱ.domConst * hilbertSobolevDist ν μ := by
    refine ContinuousMap.dist_le (mul_nonneg ℱ.domConst_pos.le (hilbertSobolevDist_nonneg _ _))
      |>.2 fun x ↦ ?_
    exact ℱ.dist_le_domConst_mul ν hν μ hμ x
  calc dist ν.toContinuousMap μ.toContinuousMap
      ≤ ℱ.domConst * hilbertSobolevDist ν μ := hle
    _ ≤ ℱ.domConst * (ε / (ℱ.domConst + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le ℱ.domConst_pos.le
    _ < (ℱ.domConst + 1) * (ε / (ℱ.domConst + 1)) := by
        gcongr
        · exact div_pos hε (by linarith [ℱ.domConst_pos])
        · linarith
    _ = ε := mul_div_cancel₀ ε (by linarith [ℱ.domConst_pos])

/-- Joint continuity of evaluation `(μ, x) ↦ μ x` on `ℱ.carrier × ↥X`. -/
theorem AncillaryFamily.continuous_eval {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) :
    Continuous (fun p : ↥ℱ.carrier × ↥(X : Set (EuclideanSpace ℝ (Fin nx))) ↦ p.1.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨⟨μ, hμ⟩, x⟩ ε hε
  let M : ℝ := ℱ.domConst + (ℱ.lipBound : ℝ) + 1
  have hMpos : 0 < M := by
    have : 0 ≤ (ℱ.lipBound : ℝ) := ℱ.lipBound.coe_nonneg
    linarith [ℱ.domConst_pos]
  refine ⟨ε / M, div_pos hε hMpos, fun ⟨⟨ν, hν⟩, y⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdist_μν : hilbertSobolevDist ν μ < ε / M := by
    have := (le_max_left (dist (⟨ν, hν⟩ : ↥ℱ.carrier) ⟨μ, hμ⟩) (dist y x)).trans_lt hdist
    simpa [Subtype.dist_eq, dist_lipPolicy_eq_hilbertSobolevDist] using this
  have hdist_xy : dist y x < ε / M :=
    (le_max_right (dist (⟨ν, hν⟩ : ↥ℱ.carrier) ⟨μ, hμ⟩) (dist y x)).trans_lt hdist
  have h1 : dist (ν y) (μ y) ≤ ℱ.domConst * hilbertSobolevDist ν μ :=
    ℱ.dist_le_domConst_mul ν hν μ hμ y
  have h2 : dist (μ y) (μ x) ≤ (ℱ.lipBound : ℝ) * dist y x :=
    (ℱ.lipschitzWith μ hμ).dist_le_mul y x
  calc dist (ν y) (μ x)
      ≤ dist (ν y) (μ y) + dist (μ y) (μ x) := dist_triangle _ _ _
    _ ≤ ℱ.domConst * hilbertSobolevDist ν μ + (ℱ.lipBound : ℝ) * dist y x :=
        add_le_add h1 h2
    _ ≤ ℱ.domConst * (ε / M) + (ℱ.lipBound : ℝ) * (ε / M) :=
        add_le_add (mul_le_mul_of_nonneg_left hdist_μν.le ℱ.domConst_pos.le)
          (mul_le_mul_of_nonneg_left hdist_xy.le ℱ.lipBound.coe_nonneg)
    _ < (ℱ.domConst + (ℱ.lipBound : ℝ) + 1) * (ε / M) := by
        have : 0 < ε / M := div_pos hε hMpos
        linarith
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- General constructor packaging any nonempty $d_{\mathcal{L}}$-compact, uniformly Lipschitz,
$C^0$-dominated policy set as an `AncillaryFamily`. -/
@[expose] def uniformLipFamily {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (S : Set (LipPolicy X U)) (hne : S.Nonempty) (hcomp : IsCompact S)
    (L : ℝ≥0) (hlip : ∀ μ ∈ S, LipschitzWith L μ)
    (C : ℝ) (hCpos : 0 < C)
    (hdom : ∀ μ ∈ S, ∀ ν ∈ S, ∀ x : ↥(X : Set (EuclideanSpace ℝ (Fin nx))),
      dist (μ x) (ν x) ≤ C * hilbertSobolevDist μ ν) : AncillaryFamily X U where
  carrier := S
  nonempty := hne
  isCompact_hilbertSobolev := hcomp
  lipBound := L
  lipschitzWith := hlip
  domConst := C
  domConst_pos := hCpos
  dist_le_domConst_mul := hdom

/-- Affine feedback family `affinePolicySet X U L` packaged as an `AncillaryFamily`, whenever
`X` contains a closed ball of positive radius in its interior. -/
@[expose] def affineUniformFamily {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (L : ℝ≥0) (c : EuclideanSpace ℝ (Fin nx)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ interior (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    AncillaryFamily X U :=
  let hdom := exists_dist_le_mul_hilbertSobolevDist_affine U L c r hr hball
  uniformLipFamily (affinePolicySet X U L) (affinePolicySet_nonempty X U L)
    (isCompact_affinePolicySet X U L) L (fun _ hμ ↦ lipschitzWith_of_mem_affinePolicySet hμ)
    hdom.choose hdom.choose_spec.1 hdom.choose_spec.2

/-- Non-degenerate 2D→1D affine instance on `unitBoxDomain 2` → `unitBoxDomain 1`. -/
@[expose] def affineSobolevFamily (L : ℝ≥0) :
    AncillaryFamily (unitBoxDomain 2) (unitBoxDomain 1) :=
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hball : Metric.closedBall c (1 / 4) ⊆
      interior (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hopen : IsOpen (Metric.ball c (1 / 3)) := Metric.isOpen_ball
    have hsub_open : Metric.ball c (1 / 3) ⊆
        (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      rw [SetLike.mem_coe, mem_unitBoxDomain]
      intro i
      have hcoord : |x i - c i| ≤ ‖x - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i
      have hlt : ‖x - c‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hci : c i = 1 / 2 := by fin_cases i <;> simp [c]
      rw [hci] at hcoord
      have hab : |x i - 1 / 2| < 1 / 3 := hcoord.trans_lt hlt
      rw [abs_lt] at hab
      exact ⟨by linarith, by linarith⟩
    have hsub_cb : Metric.closedBall c (1 / 4) ⊆ Metric.ball c (1 / 3) := by
      intro x hx
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.1 hx).trans_lt (by norm_num)
    exact hsub_cb.trans (interior_maximal hsub_open hopen)
  affineUniformFamily (unitBoxDomain 2) (unitBoxDomain 1) L c (1 / 4) (by norm_num) hball

/-- 1D Sobolev-embedded ancillary family on `intervalDomain a b hab` ($a < b$): any nonempty
$d_{\mathcal{L}}$-compact uniformly Lipschitz set automatically admits a uniform $C^0$
domination constant via `exists_dist_le_mul_hilbertSobolevDist_interval`. -/
@[expose] def sobolev1DFamily {nu : ℕ} {a b : ℝ} (hab : a < b) (U : EuclideanDomain nu)
    (S : Set (LipPolicy (intervalDomain a b hab) U)) (hne : S.Nonempty) (hcomp : IsCompact S)
    (L : ℝ≥0) (hlip : ∀ μ ∈ S, LipschitzWith L μ) :
    AncillaryFamily (intervalDomain a b hab) U :=
  let hdom := exists_dist_le_mul_hilbertSobolevDist_interval hab U
  uniformLipFamily S hne hcomp L hlip hdom.choose hdom.choose_spec.1
    (fun μ _ ν _ x ↦ hdom.choose_spec.2 μ ν x)

/-! #### Concrete non-affine 1D quadratic policy family on `[0, 1]` -/

/-- Clamped quadratic map `x ↦ θ * (clamp₀¹ (x 0))^2` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def quadFun1D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ θ * (max 0 (min 1 (x 0))) ^ 2

/-- Every value of `quadFun1D θ` lies in `[0, 1]` for `θ ∈ [0, 1]`. -/
theorem quadFun1D_mem_unitBox {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    quadFun1D θ x ∈ (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [SetLike.mem_coe, mem_unitBoxDomain]
  intro i; rw [Fin.eq_zero i]
  dsimp only [quadFun1D, WithLp.ofLp_toLp]
  have hc0 : 0 ≤ max 0 (min 1 (x 0)) := le_max_left _ _
  have hc1 : max 0 (min 1 (x 0)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hsq : (max 0 (min 1 (x 0))) ^ 2 ≤ 1 := by nlinarith
  refine ⟨mul_nonneg hθ.1 (sq_nonneg _), ?_⟩
  calc θ * (max 0 (min 1 (x 0))) ^ 2 ≤ 1 * 1 := mul_le_mul hθ.2 hsq (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Global Lipschitz bound `2` for `quadFun1D θ` with `θ ∈ [0, 1]`. -/
theorem lipschitzWith_quadFun1D {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    LipschitzWith 2 (quadFun1D θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, PiLp.sub_apply, quadFun1D]
  let u := max 0 (min 1 (x 0))
  let v := max 0 (min 1 (y 0))
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hv0 : 0 ≤ v := le_max_left _ _
  have hv1 : v ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have huv : |u - v| ≤ |x 0 - y 0| := by
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_le]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [max_eq_left ha, max_eq_right hb, abs_le]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hmin : ∀ s t : ℝ, |min 1 s - min 1 t| ≤ |s - t| := fun s t ↦ by
      rcases le_total 1 s with hs | hs <;> rcases le_total 1 t with ht | ht
      · rw [min_eq_left hs, min_eq_left ht, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hs, min_eq_right ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [min_eq_right hs, min_eq_left ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [min_eq_right hs, min_eq_right ht]
    exact (hmax _ _).trans (hmin (x 0) (y 0))
  have hsum : |u + v| ≤ 2 := by rw [abs_of_nonneg (add_nonneg hu0 hv0)]; linarith
  calc |θ * u ^ 2 - θ * v ^ 2| = |θ| * (|u + v| * |u - v|) := by
        rw [show θ * u ^ 2 - θ * v ^ 2 = θ * ((u + v) * (u - v)) by ring, abs_mul, abs_mul]
    _ ≤ 1 * (2 * |x 0 - y 0|) := by
        gcongr
        rw [abs_of_nonneg hθ.1]; exact hθ.2
    _ = 2 * |x 0 - y 0| := one_mul _

/-- Non-affine quadratic feedback policy on `[0, 1] → [0, 1]` for `θ ∈ [0, 1]`. -/
@[expose] def quadPolicy1D (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) :
    LipPolicy (intervalDomain 0 1 zero_lt_one) (unitBoxDomain 1) where
  toFun x := ⟨quadFun1D θ x.1, quadFun1D_mem_unitBox hθ x.1⟩
  exists_lipschitzWith := ⟨2, LipschitzWith.of_dist_le_mul fun x y ↦
    (lipschitzWith_quadFun1D hθ).dist_le_mul x.1 y.1⟩

/-- Pointwise evaluation of `quadPolicy1D`. -/
@[simp]
theorem quadPolicy1D_apply {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (x : ↥(intervalDomain 0 1 zero_lt_one)) :
    (quadPolicy1D θ hθ x).1 = quadFun1D θ x.1 := rfl

/-- Uniform Lipschitz bound `2` for `quadPolicy1D θ`. -/
theorem lipschitzWith_quadPolicy1D {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    LipschitzWith 2 (quadPolicy1D θ hθ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_quadFun1D hθ).dist_le_mul x.1 y.1

/-- Non-affine 1D quadratic policy family on `[0, 1] → [0, 1]`. -/
@[expose] def quadPolicySet1D :
    Set (LipPolicy (intervalDomain 0 1 zero_lt_one) (unitBoxDomain 1)) :=
  {μ | ∃ θ, ∃ hθ : θ ∈ Set.Icc 0 1, μ = quadPolicy1D θ hθ}

/-- `quadPolicySet1D` is compact in `hilbertSobolevDist`. -/
theorem isCompact_quadPolicySet1D : IsCompact quadPolicySet1D := by
  let Γ : Set.Icc (0 : ℝ) 1 → LipPolicy (intervalDomain 0 1 zero_lt_one) (unitBoxDomain 1) :=
    fun θ ↦ quadPolicy1D θ.1 θ.2
  have himg : quadPolicySet1D = Set.range Γ := by
    ext μ
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨⟨θ, hθ⟩, rfl⟩
    · rintro ⟨⟨θ, hθ⟩, rfl⟩; exact ⟨θ, hθ, rfl⟩
  rw [himg]
  have hcont : Continuous Γ := by
    rw [Metric.continuous_iff]
    intro θ₁ ε hε
    refine ⟨ε / 3, div_pos hε (by norm_num), fun θ₂ hθ ↦ ?_⟩
    rw [dist_lipPolicy_eq_hilbertSobolevDist]
    rw [Subtype.dist_eq, Real.dist_eq] at hθ
    have hθ_dist : |θ₂.1 - θ₁.1| < ε / 3 := hθ
    have hI_vol :
        volume.real (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
      have heq : (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) =
          e1M ⁻¹' Set.Icc 0 1 := by
        ext x; rw [SetLike.mem_coe, mem_intervalDomain]; simp [e1M_apply]
      rw [heq, measureReal_def,
        measurePreserving_e1M.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    have hval_pt : ∀ x ∈ (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
        ‖policyExtendZero (Γ θ₂) x - policyExtendZero (Γ θ₁) x‖ ^ 2 ≤ |θ₂.1 - θ₁.1| ^ 2 := by
      intro x hx
      rw [policyExtendZero_of_mem _ hx, policyExtendZero_of_mem _ hx]
      change ‖quadFun1D θ₂.1 x - quadFun1D θ₁.1 x‖ ^ 2 ≤ _
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, quadFun1D, Real.sqrt_sq_eq_abs]
      have hxI := (mem_intervalDomain x).1 hx
      have hmax : max 0 (min 1 (x 0)) = x 0 := by
        rw [min_eq_right hxI.2, max_eq_right hxI.1]
      rw [hmax, ← sub_mul, mul_pow]
      have hx01 : (x 0 ^ 2) ^ 2 ≤ 1 := by
        have h1 : x 0 ^ 2 ≤ 1 := by nlinarith [hxI.1, hxI.2]
        nlinarith [sq_nonneg (x 0)]
      calc (θ₂.1 - θ₁.1) ^ 2 * (x 0 ^ 2) ^ 2
          ≤ (θ₂.1 - θ₁.1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hx01 (sq_nonneg _)
        _ = (θ₂.1 - θ₁.1) ^ 2 := mul_one _
    have hval_int : ∫ x in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
        ‖policyExtendZero (Γ θ₂) x - policyExtendZero (Γ θ₁) x‖ ^ 2 ≤ |θ₂.1 - θ₁.1| ^ 2 := by
      have hlt : volume (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ :=
        (intervalDomain 0 1 zero_lt_one).isCompact.measure_lt_top.ne
      calc ∫ x in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
              ‖policyExtendZero (Γ θ₂) x - policyExtendZero (Γ θ₁) x‖ ^ 2
          ≤ ∫ _ in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
              |θ₂.1 - θ₁.1| ^ 2 :=
            setIntegral_mono_on (integrableOn_policyExtendZero_sub_sq _ _)
              (integrableOn_const (hs := hlt))
              (intervalDomain 0 1 zero_lt_one).isCompact.isClosed.measurableSet hval_pt
        _ = |θ₂.1 - θ₁.1| ^ 2 := by simp [hI_vol]
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).smulRight
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hdiff_fun : ∀ θ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Set.Ioo 0 1 →
        HasFDerivAt (quadFun1D θ) ((2 * θ * x 0) • p₀) x := by
      intro θ x hx
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * (y 0) ^ 2)
          ((2 * θ * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x := by
        have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * (y 0 * y 0))
            (θ • (x 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) +
              x 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))) x :=
          (hproj.mul hproj).const_mul θ
        refine (h2.congr_fderiv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by ring)
        ext y; simp; ring
      have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (θ * (y 0) ^ 2) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ((2 * θ * x 0) • p₀) x := by
        refine (hsq.smul_const (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).congr_fderiv ?_
        ext y i; rw [Fin.eq_zero i]; simp [p₀, ContinuousLinearMap.smulRight_apply]
      refine hL.congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo 0 1} :=
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
      filter_upwards [hopen.mem_nhds hx] with y hy
      ext i; rw [Fin.eq_zero i]
      simp [quadFun1D, min_eq_right hy.2.le, max_eq_right hy.1.le]
    have hIoo_ae : ∀ᵐ x ∂(volume.restrict (intervalDomain 0 1 zero_lt_one :
        Set (EuclideanSpace ℝ (Fin 1)))), x 0 ∈ Set.Ioo 0 1 := by
      have heq_sub : (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) \
          {x | x 0 ∈ Set.Ioo 0 1} = e1M ⁻¹' {0, 1} := by
        ext x
        simp only [Set.mem_sdiff, SetLike.mem_coe, mem_intervalDomain, mem_Icc, Set.mem_ofPred_eq,
          mem_Ioo, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, e1M_apply]
        constructor
        · rintro ⟨⟨h0, h1⟩, hnot⟩
          by_cases he0 : x 0 = 0
          · exact Or.inl he0
          · by_cases he1 : x 0 = 1
            · exact Or.inr he1
            · exfalso; exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm he0), lt_of_le_of_ne h1 he1⟩
        · rintro (h0 | h1) <;> refine ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1, h.2]⟩
      have hnull : volume ((intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) \
          {x | x 0 ∈ Set.Ioo 0 1}) = 0 := by
        rw [heq_sub, measurePreserving_e1M.measure_preimage
          ((measurableSet_singleton (1 : ℝ)).insert 0).nullMeasurableSet,
          ← Set.singleton_union]
        exact measure_union_null Real.volume_singleton Real.volume_singleton
      rw [ae_restrict_iff' (intervalDomain 0 1 zero_lt_one).isCompact.isClosed.measurableSet]
      have h1 : ∀ᵐ x ∂volume,
          x ∉ ((intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) \
            {x | x 0 ∈ Set.Ioo 0 1}) :=
        ae_iff.2 (by convert hnull using 2; ext x; simp [and_assoc])
      filter_upwards [h1] with x hx hxI
      by_contra hnot
      exact hx ⟨hxI, hnot⟩
    have hgrad_ae : (fun x ↦ ‖weakJacobian (Γ θ₂) x - weakJacobian (Γ θ₁) x‖ ^ 2) ≤ᵐ[
        volume.restrict (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1)))]
        fun _ ↦ 4 * |θ₂.1 - θ₁.1| ^ 2 := by
      have heq1 : Set.EqOn (quadFun1D θ₁.1) (policyExtendZero (Γ θ₁))
          (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
        rw [policyExtendZero_of_mem _ hx]; rfl
      have heq2 : Set.EqOn (quadFun1D θ₂.1) (policyExtendZero (Γ θ₂))
          (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
        rw [policyExtendZero_of_mem _ hx]; rfl
      have hd1 : ∀ᵐ x ∂(volume.restrict (intervalDomain 0 1 zero_lt_one :
          Set (EuclideanSpace ℝ (Fin 1)))), DifferentiableAt ℝ (quadFun1D θ₁.1) x := by
        filter_upwards [hIoo_ae] with x hx; exact (hdiff_fun θ₁.1 x hx).differentiableAt
      have hd2 : ∀ᵐ x ∂(volume.restrict (intervalDomain 0 1 zero_lt_one :
          Set (EuclideanSpace ℝ (Fin 1)))), DifferentiableAt ℝ (quadFun1D θ₂.1) x := by
        filter_upwards [hIoo_ae] with x hx; exact (hdiff_fun θ₂.1 x hx).differentiableAt
      filter_upwards [weakJacobian_ae_eq_of_eqOn (Γ θ₂) heq2 hd2,
        weakJacobian_ae_eq_of_eqOn (Γ θ₁) heq1 hd1, hIoo_ae] with x hx2 hx1 hxIoo
      rw [hx2, hx1, (hdiff_fun θ₂.1 x hxIoo).fderiv, (hdiff_fun θ₁.1 x hxIoo).fderiv]
      have hsub_clm : (2 * θ₂.1 * x 0) • p₀ - (2 * θ₁.1 * x 0) • p₀ =
          (2 * θ₂.1 * x 0 - 2 * θ₁.1 * x 0) • p₀ := by
        ext y; simp [sub_smul]
      rw [← map_sub, hsub_clm]
      have hnorm : ‖clmToJacobianCLM 1 1 ((2 * θ₂.1 * x 0 - 2 * θ₁.1 * x 0) • p₀)‖ ≤
          2 * |θ₂.1 - θ₁.1| := by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        have hx01 : |x 0| ≤ 1 := by rw [abs_of_pos hxIoo.1]; exact hxIoo.2.le
        have hcoef : |2 * θ₂.1 * x 0 - 2 * θ₁.1 * x 0| ≤ 2 * |θ₂.1 - θ₁.1| := by
          rw [show 2 * θ₂.1 * x 0 - 2 * θ₁.1 * x 0 = 2 * (θ₂.1 - θ₁.1) * x 0 by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |θ₂.1 - θ₁.1| * |x 0| ≤ 2 * |θ₂.1 - θ₁.1| * 1 := by gcongr
            _ = 2 * |θ₂.1 - θ₁.1| := mul_one _
        have hunit : ‖clmToJacobianCLM 1 1 p₀‖ ≤ 1 := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type_right, Fin.sum_univ_one]
          simp [p₀, clmToJacobianCLM_apply]
        calc |2 * θ₂.1 * x 0 - 2 * θ₁.1 * x 0| * ‖clmToJacobianCLM 1 1 p₀‖
            ≤ (2 * |θ₂.1 - θ₁.1|) * 1 := mul_le_mul hcoef hunit (norm_nonneg _) (by positivity)
          _ = 2 * |θ₂.1 - θ₁.1| := mul_one _
      calc ‖clmToJacobianCLM 1 1 _‖ ^ 2 ≤ (2 * |θ₂.1 - θ₁.1|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = 4 * |θ₂.1 - θ₁.1| ^ 2 := by ring
    have hgrad_int : ∫ x in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
        ‖weakJacobian (Γ θ₂) x - weakJacobian (Γ θ₁) x‖ ^ 2 ≤ 4 * |θ₂.1 - θ₁.1| ^ 2 := by
      have hlt : volume (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ :=
        (intervalDomain 0 1 zero_lt_one).isCompact.measure_lt_top.ne
      calc ∫ x in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
              ‖weakJacobian (Γ θ₂) x - weakJacobian (Γ θ₁) x‖ ^ 2
          ≤ ∫ _ in (intervalDomain 0 1 zero_lt_one : Set (EuclideanSpace ℝ (Fin 1))),
              4 * |θ₂.1 - θ₁.1| ^ 2 :=
            integral_mono_ae (integrableOn_weakJacobian_sub_sq _ _)
              (integrableOn_const (hs := hlt)) hgrad_ae
        _ = 4 * |θ₂.1 - θ₁.1| ^ 2 := by simp [hI_vol]
    have hsq : hilbertSobolevDist (Γ θ₂) (Γ θ₁) ^ 2 ≤ 9 * |θ₂.1 - θ₁.1| ^ 2 := by
      rw [hilbertSobolevDist_sq_eq_integral]
      linarith [hval_int, hgrad_int, sq_nonneg |θ₂.1 - θ₁.1|]
    calc hilbertSobolevDist (Γ θ₂) (Γ θ₁)
        = √(hilbertSobolevDist (Γ θ₂) (Γ θ₁) ^ 2) :=
          (Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)).symm
      _ ≤ √(9 * |θ₂.1 - θ₁.1| ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * |θ₂.1 - θ₁.1| := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _),
            show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hθ_dist (by norm_num)
      _ = ε := by ring
  exact isCompact_range hcont

/-- Non-affine 1D quadratic ancillary family on `[0, 1] → [0, 1]`, instantiated via the 1D
Sobolev embedding constructor `sobolev1DFamily`. -/
@[expose] def quadAncillaryFamily1D :
    AncillaryFamily (intervalDomain 0 1 zero_lt_one) (unitBoxDomain 1) :=
  sobolev1DFamily zero_lt_one (unitBoxDomain 1) quadPolicySet1D
    ⟨quadPolicy1D 0 ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    isCompact_quadPolicySet1D 2
    (fun μ ⟨θ, hθ, hμ⟩ ↦ by subst hμ; exact lipschitzWith_quadPolicy1D hθ)

end AncillaryFamilySection

end Papers.arxiv_2206_09085

end
