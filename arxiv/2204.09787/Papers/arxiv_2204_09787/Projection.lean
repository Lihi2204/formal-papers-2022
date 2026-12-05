module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Bridge
public import PaperLib.Analysis.ReproducingKernel.MeanEmbedding
public import Mathlib.Analysis.Matrix.PosDef

/-!
# RKHS Projection Operator, Assumption 3, and $L^1$ Stability

This module formalizes the RKHS kernel mean embeddings $\mathbb{K}$ (`embedK`, `embedKMeasure`),
the basis Gram matrix $G$ (`gramG`), Assumption 3 (`HasRKHSKernel`), the projection operator
$\mathbb{S}$ (`projS`), projected density $\hat{\rho}$ (`projWeights`, `projDensity`), the
projection conjugate and optimality lemma (`lemma_proj_conjugate`), and the $L^1$-to-RKHS
stability bound (`l1_projDensity_sub_le`) from Cai, Yang, and Wang (`arXiv:2204.09787v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.embedK`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.embedKMeasure`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.gramG`: RKHS mean embeddings for densities and
  measures on $\mathcal{O}^3$, and the finite-basis Gram matrix $G$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.HasRKHSKernel`: Assumption 3 on
  the bounded continuous PSD kernel $\mathcal{K}$ and minimum eigenvalue
  $\alpha \le \lambda_{\min}(G)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.projS`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.projWeights`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.projDensity`: RKHS projection operator $\mathbb{S}$
  and projected density $\hat{\rho}$ with optimal weights $\hat{w}$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_proj_conjugate`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.norm_embedK_projDensity_sub_le`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.eq_projWeights_of_norm_sub_eq`: duality, RKHS
  projection optimality, and weight uniqueness (`Lemma \ref{proj-conjugate}`).
* `Papers.arxiv_2204_09787.EpisodicPOMDP.l1_projDensity_sub_le_of_weights`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.l1_projDensity_sub_le`: $L^1$-to-RKHS stability bound
  $\|\hat{\rho} - \rho\|_1 \le (d_{\rm o}^{3/2}/\alpha)\|\mathbb{K}P - \mathbb{K}\rho\|_{\cH}$.

## Source correspondence

* `body.tex` §3.2 (`\eqref{rkhsembedding}`, `\eqref{gmatdef}`, Assumption `\ref{asmp3}`,
  `\eqref{sopdef}`, `\eqref{distance-def}`).
* `appendix.tex` §E.2 (`Lemma \ref{proj-conjugate}`, `\eqref{pdagger-def}`), §F.2, and §F.3 (,
  `\eqref{22511241}`–`\eqref{22511259}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

/-! ### RKHS Mean Embeddings and Gram Matrix (`\eqref{rkhsembedding}`, `\eqref{gmatdef}`) -/

section RKHSEmbedding

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- RKHS kernel mean embedding $\mathbb{K} p \in \mathcal{H}$ of a density
$p : \mathcal{O}^3 \to \mathbb{R}$ with respect to the product reference measure
$\mu_{\mathcal{O}}^3$. -/
def embedK (k : (O × O × O) → (O × O × O) → ℝ)
    [Fact (RKHS.toOpKernel k).PosSemidef] (p : (O × O × O) → ℝ) :
    RKHS.OfKernel (RKHS.toOpKernel k) :=
  RKHS.kernelMeanEmbed k (M.μO.prod (M.μO.prod M.μO)) p

/-- Definitional equation for `EpisodicPOMDP.embedK`. -/
theorem embedK_def (k : (O × O × O) → (O × O × O) → ℝ)
    [Fact (RKHS.toOpKernel k).PosSemidef] (p : (O × O × O) → ℝ) :
    M.embedK k p = RKHS.kernelMeanEmbed k (M.μO.prod (M.μO.prod M.μO)) p := by
  rfl

omit M in
/-- RKHS kernel mean embedding $\mathbb{K} P \in \mathcal{H}$ of a measure $P$ on
$\mathcal{O}^3$. -/
def embedKMeasure (_M : EpisodicPOMDP S O A Θ) (k : (O × O × O) → (O × O × O) → ℝ)
    [Fact (RKHS.toOpKernel k).PosSemidef] (P : Measure (O × O × O)) :
    RKHS.OfKernel (RKHS.toOpKernel k) :=
  RKHS.kernelMeanEmbedMeasure k P

/-- Definitional equation for `EpisodicPOMDP.embedKMeasure`. -/
theorem embedKMeasure_def (k : (O × O × O) → (O × O × O) → ℝ)
    [Fact (RKHS.toOpKernel k).PosSemidef] (P : Measure (O × O × O)) :
    M.embedKMeasure k P = RKHS.kernelMeanEmbedMeasure k P := by
  rfl

/-- RKHS Gram matrix $G \in \mathbb{R}^{d_{\rm o} \times d_{\rm o}}$ of the observation-triple
basis functions $\{\phi_i\}_{i=1}^{d_{\rm o}}$ with entries
$[G]_{i, j} = \langle \mathbb{K}\phi_i, \mathbb{K}\phi_j \rangle_{\mathcal{H}}$. -/
def gramG {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (k : (O × O × O) → (O × O × O) → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] :
    Matrix (Fin do_) (Fin do_) ℝ :=
  RKHS.kernelEmbedGram k (M.μO.prod (M.μO.prod M.μO)) A1.φ

/-- Definitional equation for `EpisodicPOMDP.gramG`. -/
theorem gramG_def {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (k : (O × O × O) → (O × O × O) → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] :
    M.gramG A1 k = RKHS.kernelEmbedGram k (M.μO.prod (M.μO.prod M.μO)) A1.φ := by
  rfl

@[simp, grind =]
theorem gramG_apply {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (k : (O × O × O) → (O × O × O) → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef]
    (i j : Fin do_) :
    M.gramG A1 k i j = ⟪M.embedK k (A1.φ i), M.embedK k (A1.φ j)⟫_ℝ := by
  rw [gramG_def, RKHS.kernelEmbedGram_apply]
  rfl

/-- Symmetry (Hermitianness) of the basis Gram matrix `M.gramG A1 k`. -/
theorem isHermitian_gramG {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (k : (O × O × O) → (O × O × O) → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] :
    (M.gramG A1 k).IsHermitian :=
  RKHS.isHermitian_kernelEmbedGram k (M.μO.prod (M.μO.prod M.μO)) A1.φ

/-- Positive semidefiniteness of the basis Gram matrix `M.gramG A1 k`. -/
theorem posSemidef_gramG {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (k : (O × O × O) → (O × O × O) → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] :
    (M.gramG A1 k).PosSemidef :=
  RKHS.posSemidef_kernelEmbedGram k (M.μO.prod (M.μO.prod M.μO)) A1.φ

end RKHSEmbedding

/-! ### Assumption 3 and Spectral / Inverse Gram Bounds -/

section Assumption3

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

/-- **Assumption 3** (, `body.tex:358-360`): regularity of the reproducing kernel
$\mathcal{K} : \mathcal{O}^3 \times \mathcal{O}^3 \to \mathbb{R}$ and uniform lower bound
$\alpha \le \lambda_{\min}(G)$ on the eigenvalues of the basis Gram matrix $G$. -/
structure HasRKHSKernel {ds do_ : ℕ} (M : EpisodicPOMDP S O A Θ)
    (A1 : M.HasLinearApprox ds do_) [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)] where
  /-- Reproducing kernel $\mathcal{K} : \mathcal{O}^3 \times \mathcal{O}^3 \to \mathbb{R}$. -/
  k : (O × O × O) → (O × O × O) → ℝ
  /-- Positive semidefiniteness of $\mathcal{K}$. -/
  psd_k : RKHS.IsPsdKernel k
  /-- Joint continuity of $\mathcal{K}$ on $\mathcal{O}^3 \times \mathcal{O}^3$. -/
  cont_k : Continuous (Function.uncurry k)
  /-- Uniform bound $|\mathcal{K}(x, y)| \le 1$. -/
  abs_k_le_one : ∀ x y, |k x y| ≤ 1
  /-- Lower bound $\alpha > 0$ on the minimum eigenvalue of $G$. -/
  α : ℝ
  /-- Positivity $\alpha > 0$. -/
  α_pos : 0 < α
  /-- Minimum eigenvalue lower bound $\alpha \le \lambda_i(G)$ for all $i \in [d_{\rm o}]$. -/
  eigenvalues_ge : ∀ [Fact (RKHS.toOpKernel k).PosSemidef] (i : Fin do_),
    α ≤ (M.isHermitian_gramG A1 k).eigenvalues i

/-- Positive semidefiniteness of the lifted operator kernel `RKHS.toOpKernel A3.k`. -/
theorem HasRKHSKernel.factPosSemidef {ds do_ : ℕ} {M : EpisodicPOMDP S O A Θ}
    {A1 : M.HasLinearApprox ds do_} [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A3 : M.HasRKHSKernel A1) :
    Fact (RKHS.toOpKernel A3.k).PosSemidef :=
  ⟨A3.psd_k.posSemidef_toOpKernel⟩

end Assumption3

end EpisodicPOMDP

/-- Scoped `Fact` instance for `RKHS.toOpKernel A3.k` from Assumption 3, active throughout
`namespace Papers.arxiv_2204_09787`. -/
scoped instance instFactPosSemidefHasRKHSKernel {S O A Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
    {ds do_ : ℕ} {M : EpisodicPOMDP S O A Θ} {A1 : M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] {A3 : M.HasRKHSKernel A1} :
    Fact (RKHS.toOpKernel A3.k).PosSemidef :=
  A3.factPosSemidef

namespace EpisodicPOMDP

section Assumption3Spectral

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

/-- Under Assumption 3, the basis Gram matrix $G$ is strictly positive definite. -/
theorem HasRKHSKernel.posDef_gramG {ds do_ : ℕ} {M : EpisodicPOMDP S O A Θ}
    {A1 : M.HasLinearApprox ds do_} [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A3 : M.HasRKHSKernel A1) :
    (M.gramG A1 A3.k).PosDef := by
  rw [(M.isHermitian_gramG A1 A3.k).posDef_iff_eigenvalues_pos]
  intro i
  exact lt_of_lt_of_le A3.α_pos (A3.eigenvalues_ge i)

/-- Under Assumption 3, the quadratic form of $G$ satisfies
$\alpha \|v\|_2^2 \le v^\top G v$ for all $v \in \mathbb{R}^{d_{\rm o}}$. -/
theorem HasRKHSKernel.eigenvalue_lower_bound {ds do_ : ℕ} {M : EpisodicPOMDP S O A Θ}
    {A1 : M.HasLinearApprox ds do_} [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A3 : M.HasRKHSKernel A1) (v : Fin do_ → ℝ) :
    A3.α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M.gramG A1 A3.k *ᵥ v) := by
  let hH := M.isHermitian_gramG A1 A3.k
  have hdiff_eq :
      M.gramG A1 A3.k - A3.α • (1 : Matrix (Fin do_) (Fin do_) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin do_) (Fin do_) ℝ) hH.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ hH.eigenvalues i - A3.α) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin do_) (Fin do_) ℝ) hH.eigenvectorUnitary),
      ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hpsd : (M.gramG A1 A3.k - A3.α • (1 : Matrix (Fin do_) (Fin do_) ℝ)).PosSemidef := by
    rw [hdiff_eq]
    refine (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr ?_
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (A3.eigenvalues_ge i)
  have hquad := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  exact hquad

/-- Operator-norm bound on $G^{-1}$ under Assumption 3:
$\|G^{-1} v\|_2 \le \frac{1}{\alpha} \|v\|_2$ for all $v \in \mathbb{R}^{d_{\rm o}}$. -/
theorem HasRKHSKernel.norm_inv_gramG_mulVec_le {ds do_ : ℕ} {M : EpisodicPOMDP S O A Θ}
    {A1 : M.HasLinearApprox ds do_} [TopologicalSpace O] [OpensMeasurableSpace O]
    [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
    (A3 : M.HasRKHSKernel A1) (v : Fin do_ → ℝ) :
    √(∑ i, ((M.gramG A1 A3.k)⁻¹ *ᵥ v) i ^ 2) ≤ (1 / A3.α) * √(∑ i, v i ^ 2) := by
  let G := M.gramG A1 A3.k
  let u := G⁻¹ *ᵥ v
  have hGu : G *ᵥ u = v := by
    change G *ᵥ (G⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp A3.posDef_gramG.isUnit),
      Matrix.one_mulVec]
  have heig : A3.α * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by
    have h := A3.eigenvalue_lower_bound u
    rwa [show M.gramG A1 A3.k *ᵥ u = v from hGu] at h
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hu_sq : (u ⬝ᵥ u) = ∑ i, u i ^ 2 := by simp [dotProduct, sq]
  have hv_sq : (v ⬝ᵥ v) = ∑ i, v i ^ 2 := by simp [dotProduct, sq]
  by_cases hu0 : u ⬝ᵥ u = 0
  · rw [← hu_sq, hu0, Real.sqrt_zero]
    exact mul_nonneg (one_div_nonneg.mpr A3.α_pos.le) (Real.sqrt_nonneg _)
  · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    have hsq_le : (A3.α * (u ⬝ᵥ u)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) :=
      (pow_le_pow_left₀ (mul_nonneg A3.α_pos.le hu_nn) heig 2).trans hcs
    have hα_sq : A3.α ^ 2 * (u ⬝ᵥ u) ≤ v ⬝ᵥ v := by nlinarith
    have hu_le : ∑ i, u i ^ 2 ≤ (1 / A3.α) ^ 2 * ∑ i, v i ^ 2 := by
      rw [← hu_sq, ← hv_sq]
      calc u ⬝ᵥ u = (1 / A3.α) ^ 2 * (A3.α ^ 2 * (u ⬝ᵥ u)) := by
            field_simp [A3.α_pos.ne']
        _ ≤ (1 / A3.α) ^ 2 * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_left hα_sq (sq_nonneg _)
    calc √(∑ i, u i ^ 2)
        ≤ √((1 / A3.α) ^ 2 * ∑ i, v i ^ 2) := Real.sqrt_le_sqrt hu_le
      _ = (1 / A3.α) * √(∑ i, v i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (one_div_nonneg.mpr A3.α_pos.le)]

end Assumption3Spectral

/-! ### Projection Operator $\mathbb{S}$ and `Lemma \ref{proj-conjugate}` -/

section ProjectionOperator

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- RKHS projection operator $\mathbb{S}$ mapping $f : \mathcal{O}^3 \to \mathbb{R}$ to a
linear combination of basis kernel embeddings (`\eqref{sopdef}`). -/
def projS {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (f : (O × O × O) → ℝ) : (O × O × O) → ℝ :=
  RKHS.kernelProjOp A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ f

/-- Definitional equation for `EpisodicPOMDP.projS`. -/
theorem projS_def {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (f : (O × O × O) → ℝ) :
    M.projS A1 A3 f = RKHS.kernelProjOp A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ f := by
  rfl

@[simp, grind =]
theorem projS_apply {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (f : (O × O × O) → ℝ) (x : O × O × O) :
    M.projS A1 A3 f x =
      ∑ i, ∑ j, (M.gramG A1 A3.k)⁻¹ i j *
        (∫ y, A1.φ i y * A3.k x y ∂(M.μO.prod (M.μO.prod M.μO))) *
        (∫ y', A1.φ j y' * f y' ∂(M.μO.prod (M.μO.prod M.μO))) := by
  rw [projS_def, gramG_def, RKHS.kernelProjOp_apply]

/-- Optimal RKHS projection weight vector $\hat{w} = G^{-1} b$ for a measure $P$ on
$\mathcal{O}^3$, where $b_i = \mathbb{E}_{X \sim \phi_i, Y \sim P}[\mathcal{K}(X, Y)]$. -/
def projWeights {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) : Fin do_ → ℝ :=
  RKHS.kernelProjWeights A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ P

/-- Definitional equation for `EpisodicPOMDP.projWeights`. -/
theorem projWeights_def {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) :
    M.projWeights A1 A3 P =
      RKHS.kernelProjWeights A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ P := by
  rfl

@[simp, grind =]
theorem projWeights_apply {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) (j : Fin do_) :
    M.projWeights A1 A3 P j =
      ((M.gramG A1 A3.k)⁻¹ *ᵥ
        fun i ↦ ∫ x, ∫ y, A1.φ i x * A3.k x y ∂P ∂(M.μO.prod (M.μO.prod M.μO))) j := by
  rw [projWeights_def, gramG_def, RKHS.kernelProjWeights_apply]

/-- Projected density $\hat{\rho} = \sum_{j=1}^{d_{\rm o}} \hat{w}_j \phi_j$ of a measure $P$
onto $\mathrm{span}(\{\phi_j\}_{j=1}^{d_{\rm o}})$ (`\eqref{pdagger-def}`). -/
def projDensity {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) (x : O × O × O) : ℝ :=
  RKHS.kernelProjDensity A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ P x

/-- Definitional equation for `EpisodicPOMDP.projDensity`. -/
theorem projDensity_def {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) :
    M.projDensity A1 A3 P =
      RKHS.kernelProjDensity A3.k (M.μO.prod (M.μO.prod M.μO)) A1.φ P := by
  rfl

@[simp, grind =]
theorem projDensity_apply {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) (x : O × O × O) :
    M.projDensity A1 A3 P x = ∑ j, M.projWeights A1 A3 P j * A1.φ j x := by
  rw [projDensity_def, projWeights_def, RKHS.kernelProjDensity_apply]

/-- The projected density `M.projDensity A1 A3 P` lies in `Submodule.span ℝ (Set.range A1.φ)`. -/
lemma projDensity_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) :
    M.projDensity A1 A3 P ∈ Submodule.span ℝ (Set.range A1.φ) := by
  have heq : M.projDensity A1 A3 P = ∑ j, M.projWeights A1 A3 P j • A1.φ j := by
    ext x
    simp [projDensity_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Measurability of `M.projDensity A1 A3 P`. -/
lemma measurable_projDensity {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) :
    Measurable (M.projDensity A1 A3 P) := by
  have heq : M.projDensity A1 A3 P = fun x ↦ ∑ j, M.projWeights A1 A3 P j * A1.φ j x :=
    funext (M.projDensity_apply A1 A3 P)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (A1.measurable_φ j)

/-- Integrability of `M.projDensity A1 A3 P` with respect to $\mu_{\mathcal{O}}^3$. -/
lemma integrable_projDensity {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) :
    Integrable (M.projDensity A1 A3 P) (M.μO.prod (M.μO.prod M.μO)) := by
  have heq : M.projDensity A1 A3 P = fun x ↦ ∑ j, M.projWeights A1 A3 P j * A1.φ j x :=
    funext (M.projDensity_apply A1 A3 P)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_of_integral_eq_one (A1.φ_integral j)).const_mul _

/-- Bochner integrability of the scalar kernel section `z ↦ kerFun _ z 1` under any finite
measure `P` on `O × O × O` (`IsProbabilityMeasure` in particular). -/
lemma integrable_kerFun_one_of_prob {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] :
    Integrable (fun z ↦ RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) z 1) P :=
  RKHS.integrable_kerFun_one_of_abs_le A3.cont_k A3.abs_k_le_one

/-- Bochner integrability of `z ↦ A1.φ i z • kerFun _ z 1` with respect to
$\mu_{\mathcal{O}}^3$. -/
lemma integrable_phi_smul_kerFun {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1) (i : Fin do_) :
    Integrable (fun z ↦ A1.φ i z •
      RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) z 1)
      (M.μO.prod (M.μO.prod M.μO)) :=
  RKHS.integrable_smul_kerFun_one_of_abs_le A3.cont_k
    (integrable_of_integral_eq_one (A1.φ_integral i)) A3.abs_k_le_one

/-- **Duality identity** (`Lemma \ref{proj-conjugate}`, part 1; `appendix.tex:912-927`): for any
finite measure $P$ (in particular any probability measure $P$) and any bounded measurable
$f : \mathcal{O}^3 \to \mathbb{R}$,
$\mathbb{E}_{X \sim P}[(\mathbb{S}f)(X)] =
\int_{\mathcal{O}^3} f(x) \hat{\rho}(x)\,d\mu_{\mathcal{O}}^3(x)$. -/
theorem lemma_proj_conjugate {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P]
    {f : (O × O × O) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B) :
    ∫ x, M.projS A1 A3 f x ∂P =
      ∫ x, f x * M.projDensity A1 A3 P x ∂(M.μO.prod (M.μO.prod M.μO)) := by
  rw [M.projS_def, M.projDensity_def]
  refine RKHS.integral_kernelProjOp_eq (M.integrable_phi_smul_kerFun A1 A3)
    (M.integrable_kerFun_one_of_prob A3 P) fun j ↦ ?_
  have hint_phi : Integrable (A1.φ j) (M.μO.prod (M.μO.prod M.μO)) :=
    integrable_of_integral_eq_one (A1.φ_integral j)
  refine (hint_phi.norm.const_mul |B|).mono'
    (hf_meas.mul (A1.measurable_φ j)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hf_bdd x).trans (le_abs_self B)) (abs_nonneg _)

/-- **Projection optimality** (`Lemma \ref{proj-conjugate}`, part 2; `appendix.tex:1184-1211`):
for any weight vector $w' \in \mathbb{R}^{d_{\rm o}}$, the projected density $\hat{\rho}$
achieves the minimum RKHS distance $\|\mathbb{K}\rho' - \mathbb{K}P\|_{\mathcal{H}}$ over
$\rho' = \sum_j w'_j \phi_j$. -/
theorem norm_embedK_projDensity_sub_le {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (w' : Fin do_ → ℝ) :
    ‖M.embedK A3.k (M.projDensity A1 A3 P) - M.embedKMeasure A3.k P‖ ≤
      ‖M.embedK A3.k (∑ j, w' j • A1.φ j) - M.embedKMeasure A3.k P‖ := by
  rw [M.embedK_def, M.embedKMeasure_def, M.projDensity_def]
  exact RKHS.norm_kernelMeanEmbed_kernelProjDensity_sub_le A3.posDef_gramG
    (M.integrable_phi_smul_kerFun A1 A3) (M.integrable_kerFun_one_of_prob A3 P) w'

/-- Projection optimality over all densities $\rho' \in \mathrm{span}(\{\phi_j\})$. -/
theorem norm_embedK_projDensity_sub_le_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P]
    {ρ' : (O × O × O) → ℝ} (hρ' : ρ' ∈ Submodule.span ℝ (Set.range A1.φ)) :
    ‖M.embedK A3.k (M.projDensity A1 A3 P) - M.embedKMeasure A3.k P‖ ≤
      ‖M.embedK A3.k ρ' - M.embedKMeasure A3.k P‖ := by
  obtain ⟨w', hw'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hρ'
  simpa [hw'] using M.norm_embedK_projDensity_sub_le A1 A3 P w'

/-- Global minimizer characterization of `M.projWeights A1 A3 P`. -/
theorem isMinOn_projWeights {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] :
    IsMinOn
      (fun w' : Fin do_ → ℝ ↦
        ‖M.embedK A3.k (∑ j, w' j • A1.φ j) - M.embedKMeasure A3.k P‖)
      Set.univ (M.projWeights A1 A3 P) := by
  simp_rw [M.embedK_def, M.embedKMeasure_def]
  rw [M.projWeights_def]
  exact RKHS.isMin_kernelProjDensity A3.posDef_gramG
    (M.integrable_phi_smul_kerFun A1 A3) (M.integrable_kerFun_one_of_prob A3 P)

/-- Uniqueness of the optimal projection weights `M.projWeights A1 A3 P` under Assumption 3. -/
theorem eq_projWeights_of_norm_sub_eq {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] {w' : Fin do_ → ℝ}
    (hw' : ‖M.embedK A3.k (∑ j, w' j • A1.φ j) - M.embedKMeasure A3.k P‖ =
      ‖M.embedK A3.k (M.projDensity A1 A3 P) - M.embedKMeasure A3.k P‖) :
    w' = M.projWeights A1 A3 P := by
  rw [M.embedK_def, M.embedKMeasure_def, M.projDensity_def] at hw'
  rw [M.projWeights_def]
  exact RKHS.eq_kernelProjWeights_of_norm_sub_eq A3.posDef_gramG
    (M.integrable_phi_smul_kerFun A1 A3) (M.integrable_kerFun_one_of_prob A3 P) hw'

end ProjectionOperator

/-! ### $L^1$-to-RKHS Stability Bound (`appendix.tex:1240-1331`, `1383-1394`) -/

section L1Stability

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- Helper: normal equation for `G *ᵥ (M.projWeights A1 A3 P - w)` in terms of RKHS inner
products against the residual `M.embedKMeasure A3.k P - M.embedK A3.k ρ`. -/
private lemma gramG_mulVec_projWeights_sub {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (w : Fin do_ → ℝ) (i : Fin do_) :
    (M.gramG A1 A3.k *ᵥ (M.projWeights A1 A3 P - w)) i =
      ⟪M.embedK A3.k (A1.φ i),
        M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)⟫_ℝ := by
  let ρ : (O × O × O) → ℝ := fun x ↦ ∑ j, w j * A1.φ j x
  have hρ_sum : ρ = ∑ j, w j • A1.φ j := by
    ext x
    simp [ρ]
  have h1 : (M.gramG A1 A3.k *ᵥ M.projWeights A1 A3 P) i =
      ⟪M.embedK A3.k (A1.φ i), M.embedKMeasure A3.k P⟫_ℝ := by
    rw [M.gramG_def, M.projWeights_def,
      RKHS.mulVec_kernelProjWeights_eq P A3.posDef_gramG]
    rw [M.embedK_def, M.embedKMeasure_def,
      RKHS.inner_kernelMeanEmbed_kernelMeanEmbedMeasure
        (M.integrable_phi_smul_kerFun A1 A3 i) (M.integrable_kerFun_one_of_prob A3 P)]
  have h2 : (M.gramG A1 A3.k *ᵥ w) i = ⟪M.embedK A3.k (A1.φ i), M.embedK A3.k ρ⟫_ℝ := by
    have hKρ : M.embedK A3.k ρ = ∑ j, w j • M.embedK A3.k (A1.φ j) := by
      rw [hρ_sum, M.embedK_def]
      exact RKHS.kernelMeanEmbed_sum_smul Finset.univ w A1.φ
        fun j _ ↦ M.integrable_phi_smul_kerFun A1 A3 j
    rw [hKρ, inner_sum]
    simp only [Matrix.mulVec, dotProduct, gramG_apply, real_inner_smul_right, mul_comm]
  rw [Matrix.mulVec_sub, Pi.sub_apply, h1, h2, inner_sub_right]

/-- Helper: unit RKHS norm bound `‖M.embedK A3.k (A1.φ i)‖ ≤ 1` for each basis density
$\phi_i$ (`\eqref{9121122}`). -/
private lemma norm_embedK_phi_le_one {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1) (i : Fin do_) :
    ‖M.embedK A3.k (A1.φ i)‖ ≤ 1 := by
  rw [M.embedK_def]
  have hnorm := RKHS.norm_kernelMeanEmbed_le (k := A3.k) (μ := M.μO.prod (M.μO.prod M.μO))
    (p := A1.φ i) (C := 1) (fun z ↦ (le_abs_self _).trans (A3.abs_k_le_one z z))
    (integrable_of_integral_eq_one (A1.φ_integral i))
  have hint_abs : ∫ z, |A1.φ i z| ∂(M.μO.prod (M.μO.prod M.μO)) = 1 := by
    have heq : (fun z ↦ |A1.φ i z|) = A1.φ i := funext fun z ↦ abs_of_nonneg (A1.φ_nonneg i z)
    rw [heq, A1.φ_integral i]
  simpa [hint_abs] using hnorm

/-- Euclidean weight-error bound `\eqref{22511259}`: for any finite measure $P$ and weight
vector $w \in \mathbb{R}^{d_{\rm o}}$ representing $\rho = \sum_j w_j \phi_j$,
$\|\hat{w} - w\|_2 \le
\frac{\sqrt{d_{\rm o}}}{\alpha} \|\mathbb{K} P - \mathbb{K} \rho\|_{\mathcal{H}}$. -/
theorem l2_projWeights_sub_le {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (w : Fin do_ → ℝ) :
    √(∑ j, (M.projWeights A1 A3 P j - w j) ^ 2) ≤
      (√(do_ : ℝ) / A3.α) *
        ‖M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)‖ := by
  let G := M.gramG A1 A3.k
  let Δw := M.projWeights A1 A3 P - w
  let r := M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)
  have hinv_eq : G⁻¹ *ᵥ (G *ᵥ Δw) = Δw := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp A3.posDef_gramG.isUnit),
      Matrix.one_mulVec]
  have hcomp_sq : ∀ i : Fin do_, (G *ᵥ Δw) i ^ 2 ≤ ‖r‖ ^ 2 := fun i ↦ by
    have hnorm : |(G *ᵥ Δw) i| ≤ ‖r‖ := by
      rw [M.gramG_mulVec_projWeights_sub A1 A3 P w i]
      calc |⟪M.embedK A3.k (A1.φ i), r⟫_ℝ|
          ≤ ‖M.embedK A3.k (A1.φ i)‖ * ‖r‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖r‖ := mul_le_mul_of_nonneg_right (M.norm_embedK_phi_le_one A1 A3 i)
            (norm_nonneg _)
        _ = ‖r‖ := one_mul _
    rw [← sq_abs ((G *ᵥ Δw) i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
  have hsum_sq : ∑ i : Fin do_, (G *ᵥ Δw) i ^ 2 ≤ (do_ : ℝ) * ‖r‖ ^ 2 := by
    calc ∑ i : Fin do_, (G *ᵥ Δw) i ^ 2
        ≤ ∑ _i : Fin do_, ‖r‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp_sq i
      _ = (do_ : ℝ) * ‖r‖ ^ 2 := by simp
  have hsqrt_G : √(∑ i, (G *ᵥ Δw) i ^ 2) ≤ √(do_ : ℝ) * ‖r‖ := by
    calc √(∑ i, (G *ᵥ Δw) i ^ 2)
        ≤ √((do_ : ℝ) * ‖r‖ ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = √(do_ : ℝ) * ‖r‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg do_), Real.sqrt_sq (norm_nonneg r)]
  have hnorm_inv := A3.norm_inv_gramG_mulVec_le (G *ᵥ Δw)
  rw [hinv_eq] at hnorm_inv
  calc √(∑ j, (M.projWeights A1 A3 P j - w j) ^ 2)
      = √(∑ j, Δw j ^ 2) := rfl
    _ ≤ (1 / A3.α) * √(∑ i, (G *ᵥ Δw) i ^ 2) := hnorm_inv
    _ ≤ (1 / A3.α) * (√(do_ : ℝ) * ‖r‖) :=
        mul_le_mul_of_nonneg_left hsqrt_G (one_div_nonneg.mpr A3.α_pos.le)
    _ = (√(do_ : ℝ) / A3.α) * ‖r‖ := by ring

/-- $L^1$-to-RKHS stability bound in weight form (`appendix.tex:1240-1331`, `1383-1394`):
for any finite measure $P$ (in particular any probability measure $P$) and weight vector
$w \in \mathbb{R}^{d_{\rm o}}$,
$\|\hat{\rho} - \sum_j w_j \phi_j\|_1 \le \frac{d_{\rm o}^{3/2}}{\alpha}
\|\mathbb{K} P - \mathbb{K} (\sum_j w_j \phi_j)\|_{\mathcal{H}}$. -/
theorem l1_projDensity_sub_le_of_weights {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (w : Fin do_ → ℝ) :
    ∫ x, |M.projDensity A1 A3 P x - ∑ j, w j * A1.φ j x|
        ∂(M.μO.prod (M.μO.prod M.μO)) ≤
      ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
        ‖M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)‖ := by
  let μO3 := M.μO.prod (M.μO.prod M.μO)
  let Δw := M.projWeights A1 A3 P - w
  have hpt : ∀ x : O × O × O,
      |M.projDensity A1 A3 P x - ∑ j, w j * A1.φ j x| ≤
        √(∑ j, Δw j ^ 2) * ∑ j, A1.φ j x := fun x ↦ by
    have hdiff : M.projDensity A1 A3 P x - ∑ j, w j * A1.φ j x = ∑ j, Δw j * A1.φ j x := by
      rw [projDensity_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Δw, sub_mul]
    have hcs : (∑ j, Δw j * A1.φ j x) ^ 2 ≤ (∑ j, Δw j ^ 2) * (∑ j, A1.φ j x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Δw (fun j ↦ A1.φ j x)
    have hphi_l2_l1 : ∑ j, A1.φ j x ^ 2 ≤ (∑ j, A1.φ j x) ^ 2 := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin do_)),
          A1.φ j x ^ 2 ≤ A1.φ j x * ∑ k, A1.φ k x := fun j hj ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ A1.φ_nonneg k x) hj) (A1.φ_nonneg j x)
      calc ∑ j, A1.φ j x ^ 2
          ≤ ∑ j, A1.φ j x * ∑ k, A1.φ k x := Finset.sum_le_sum hterm
        _ = (∑ j, A1.φ j x) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hphi_sum_nn : 0 ≤ ∑ j, A1.φ j x := Finset.sum_nonneg fun j _ ↦ A1.φ_nonneg j x
    rw [hdiff, ← Real.sqrt_sq_eq_abs]
    calc √((∑ j, Δw j * A1.φ j x) ^ 2)
        ≤ √((∑ j, Δw j ^ 2) * (∑ j, A1.φ j x ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = √(∑ j, Δw j ^ 2) * √(∑ j, A1.φ j x ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg (Δw j)) _
      _ ≤ √(∑ j, Δw j ^ 2) * √((∑ j, A1.φ j x) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hphi_l2_l1) (Real.sqrt_nonneg _)
      _ = √(∑ j, Δw j ^ 2) * ∑ j, A1.φ j x := by rw [Real.sqrt_sq hphi_sum_nn]
  have hint_phi : ∀ j : Fin do_, Integrable (A1.φ j) μO3 := fun j ↦
    integrable_of_integral_eq_one (A1.φ_integral j)
  have hint_lhs : Integrable (fun x ↦ |M.projDensity A1 A3 P x - ∑ j, w j * A1.φ j x|) μO3 := by
    refine ((M.integrable_projDensity A1 A3 P).sub ?_).abs
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hint_phi j).const_mul (w j)
  have hint_rhs : Integrable (fun x ↦ √(∑ j, Δw j ^ 2) * ∑ j, A1.φ j x) μO3 :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_phi j).const_mul _
  have hint_sum : ∫ x, ∑ j, A1.φ j x ∂μO3 = (do_ : ℝ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_phi j]
    simp [μO3, A1.φ_integral]
  have hdo_pos : (0 : ℝ) < (do_ : ℝ) := Nat.cast_pos.mpr A1.do_pos
  have hrpow : (do_ : ℝ) * √(do_ : ℝ) = (do_ : ℝ) ^ (3 / 2 : ℝ) := by
    calc (do_ : ℝ) * √(do_ : ℝ)
        = (do_ : ℝ) ^ (1 : ℝ) * (do_ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (do_ : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hdo_pos 1 (1 / 2)).symm
      _ = (do_ : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  calc ∫ x, |M.projDensity A1 A3 P x - ∑ j, w j * A1.φ j x| ∂μO3
      ≤ ∫ x, √(∑ j, Δw j ^ 2) * ∑ j, A1.φ j x ∂μO3 := integral_mono hint_lhs hint_rhs hpt
    _ = √(∑ j, Δw j ^ 2) * (do_ : ℝ) := by rw [integral_const_mul, hint_sum]
    _ ≤ ((√(do_ : ℝ) / A3.α) *
          ‖M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)‖) *
          (do_ : ℝ) :=
        mul_le_mul_of_nonneg_right (M.l2_projWeights_sub_le A1 A3 P w) hdo_pos.le
    _ = (((do_ : ℝ) * √(do_ : ℝ)) / A3.α) *
          ‖M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)‖ := by ring
    _ = ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
          ‖M.embedKMeasure A3.k P - M.embedK A3.k (fun x ↦ ∑ j, w j * A1.φ j x)‖ := by
        rw [hrpow]

/-- $L^1$-to-RKHS stability bound for any $\rho \in \mathrm{span}(\{\phi_j\}_{j=1}^{d_{\rm o}})$
(`appendix.tex:1240-1331`, `1383-1394`):
$\|\hat{\rho} - \rho\|_1 \le \frac{d_{\rm o}^{3/2}}{\alpha}
\|\mathbb{K} P - \mathbb{K} \rho\|_{\mathcal{H}}$. -/
theorem l1_projDensity_sub_le {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P]
    {ρ : (O × O × O) → ℝ} (hρ : ρ ∈ Submodule.span ℝ (Set.range A1.φ)) :
    ∫ x, |M.projDensity A1 A3 P x - ρ x| ∂(M.μO.prod (M.μO.prod M.μO)) ≤
      ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) * ‖M.embedKMeasure A3.k P - M.embedK A3.k ρ‖ := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hρ
  have hρ_eq : ρ = fun x ↦ ∑ j, w j * A1.φ j x := by
    rw [← hw]
    ext x
    simp
  rw [hρ_eq]
  exact M.l1_projDensity_sub_le_of_weights A1 A3 P w

end L1Stability

end EpisodicPOMDP

end Papers.arxiv_2204_09787
