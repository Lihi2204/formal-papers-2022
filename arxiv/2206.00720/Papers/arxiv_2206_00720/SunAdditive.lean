module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Fasano, Giovanni Rebaudo, Niccolò
   Anceschi, "Bayesian Inference for the Multinomial Probit Model under Gaussian Prior
   Distribution", arXiv:2206.00720 (v1), https://arxiv.org/abs/2206.00720. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2206_00720.SunPosterior

/-!
# Section 2 (Part 2): SUN Additive Characterization (`eq3`), Bayes Normalization & Algorithm 1

This module completes Section 2 of Fasano, Rebaudo, and Anceschi (`arXiv:2206.00720v1`,
`main.tex:261–316`):
1. **SUN Additive Representation** (`\label{eq3}`, `main.tex:268–273`): `sunAdditiveMap`,
   conditional Gaussian law `map_sunAdditiveMap_left_multivariateGaussian`, Schur-complement
   positive definiteness (`sunSchur_posDef`), joint Gaussian density identity
   (`sunAdditive_joint_gaussian_density_eq`), and the exact pushforward characterization
   `map_sunAdditiveMap_prod_eq_sunMeasure`:
   $$\left(\mathrm{N}_q(\boldsymbol{0}, \bar{\boldsymbol{\Omega}} -
   \boldsymbol{\Delta}\boldsymbol{\Gamma}^{-1}\boldsymbol{\Delta}^\intercal) \otimes
   \mathrm{TN}_h(\boldsymbol{0}, \boldsymbol{\Gamma}; A_{-\boldsymbol{\gamma}})\right)
   .\mathrm{map}\,(\mathrm{sunAdditiveMap}) =
   \mathrm{SUN}_{q,h}(\boldsymbol{\xi}, \boldsymbol{\Omega}, \boldsymbol{\Delta},
   \boldsymbol{\gamma}, \boldsymbol{\Gamma}).$$
2. **SUN Probability Measure & Bayes Normalization for Theorem 1** (`main.tex:294–302`):
   `isProbabilityMeasure_sunMeasure`, `integral_sunPDFReal_eq_one`,
   `integral_mnpPrior_mul_mnpLikelihood`, and `theorem_1_sunPosteriorPDFReal_eq_bayes`.
3. **Algorithm 1 Exact Posterior Sampling** (`\label{algo1}`, `main.tex:305–315`):
   `algo1SampleMap`, `postV0Cov_eq_inv_sq_smul_condBetaCov`, `postV0Cov_posDef`, and
   `algorithm_1_exact_posterior_law`.
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

private theorem inner_toEuclideanLin_eq_dot {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (a b : EuclideanSpace ℝ α) :
    ⟪a, M.toEuclideanLin b⟫ = a.ofLp ⬝ᵥ (M *ᵥ b.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-! ### 1. SUN Additive Map, Conditional Law & Schur-Complement Joint Gaussian Identity -/

/-- The SUN additive representation map of Equation `(3)` (`main.tex:268–272`). -/
noncomputable def sunAdditiveMap {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (v₀ : EuclideanSpace ℝ ι) (v₁ : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  ξ + WithLp.toLp 2 (diagScaleMatrix Ω *ᵥ (v₀.ofLp + (Δ * Γ⁻¹) *ᵥ v₁.ofLp))

theorem sunAdditiveMap_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (v₀ : EuclideanSpace ℝ ι) (v₁ : EuclideanSpace ℝ κ) :
    sunAdditiveMap ξ Ω Δ Γ v₀ v₁ =
      ξ + WithLp.toLp 2 (diagScaleMatrix Ω *ᵥ (v₀.ofLp + (Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by rfl

@[simp]
theorem sunAdditiveMap_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (v₀ : EuclideanSpace ℝ ι) (v₁ : EuclideanSpace ℝ κ) (i : ι) :
    sunAdditiveMap ξ Ω Δ Γ v₀ v₁ i =
      ξ i + (diagScaleMatrix Ω *ᵥ (v₀.ofLp + (Δ * Γ⁻¹) *ᵥ v₁.ofLp)) i := by rfl

theorem measurable_sunAdditiveMap {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ) :
    Measurable (Function.uncurry (sunAdditiveMap ξ Ω Δ Γ)) := by
  have hfun : Function.uncurry (sunAdditiveMap ξ Ω Δ Γ) =
      fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        ξ + (diagScaleMatrix Ω).toEuclideanLin.toContinuousLinearMap p.1 +
          (diagScaleMatrix Ω * Δ * Γ⁻¹).toEuclideanLin.toContinuousLinearMap p.2 := by
    ext ⟨v₀, v₁⟩ i
    simp [Function.uncurry, sunAdditiveMap_def, Matrix.toLpLin_apply, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, add_assoc]
  rw [hfun]
  exact ((continuous_const.add
    ((diagScaleMatrix Ω).toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst)).add
    ((diagScaleMatrix Ω * Δ * Γ⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.comp
      continuous_snd)).measurable

/-- Conditional Gaussian law of the SUN additive representation given $\mathbf{V}_1 = \mathbf{v}_1$
(`main.tex:268–272`). -/
theorem map_sunAdditiveMap_left_multivariateGaussian
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ) (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosSemidef)
    (v₁ : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ)).map
        (fun v₀ ↦ sunAdditiveMap ξ Ω Δ Γ v₀ v₁) =
      multivariateGaussian (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))
        (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) := by
  have hfun : (fun v₀ : EuclideanSpace ℝ ι ↦ sunAdditiveMap ξ Ω Δ Γ v₀ v₁) =
      fun v₀ ↦ (diagScaleMatrix Ω).toEuclideanLin v₀ +
        (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by
    ext v₀ i
    simp [sunAdditiveMap_def, Matrix.toLpLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, add_comm, add_left_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hV₀ (diagScaleMatrix Ω)]
  congr 1
  · simp
  · rw [diagScaleMatrix_transpose, Matrix.mul_sub, Matrix.sub_mul,
      diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
    simp only [Matrix.mul_assoc]

/-- Covariance decomposition for the additive representation `(3)` (`main.tex:268–272`). -/
theorem sunAdditive_cov_decomposition
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) :
    (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) +
        (diagScaleMatrix Ω * Δ * Γ⁻¹) * Γ * (diagScaleMatrix Ω * Δ * Γ⁻¹)ᵀ = Ω := by
  have hΓsymm : (Γ⁻¹)ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
  have hΓinv : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ hΓ.det_pos.ne'.isUnit
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hΓsymm, diagScaleMatrix_transpose]
  calc
    (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) +
        diagScaleMatrix Ω * Δ * Γ⁻¹ * Γ * (Γ⁻¹ * (Δᵀ * diagScaleMatrix Ω))
      = (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) +
          diagScaleMatrix Ω * Δ * (Γ⁻¹ * Γ) * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω := by
        simp only [Matrix.mul_assoc]
    _ = Ω := by rw [hΓinv, Matrix.mul_one, sub_add_cancel]

/-- Schur complement determinant identity connecting the two covariance factorizations of
$(\mathbf{V}_0, \mathbf{V}_1)$ (`main.tex:263, 268–272`). -/
theorem det_corrMatrix_mul_det_schur_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) :
    (corrMatrix Ω).det * (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).det =
      (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).det * Γ.det := by
  let _ : Invertible (corrMatrix Ω) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (corrMatrix_posDef hΩ).det_pos.ne'.isUnit |>.invertible
  let _ : Invertible Γ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hΓ.det_pos.ne'.isUnit |>.invertible
  have h1 := Matrix.det_fromBlocks₁₁ (corrMatrix Ω) Δ Δᵀ Γ
  have h2 := Matrix.det_fromBlocks₂₂ (corrMatrix Ω) Δ Δᵀ Γ
  simp only [Matrix.invOf_eq_nonsing_inv] at h1 h2
  rw [← h1, h2, mul_comm]

/-- Positive definiteness of the conditional Schur complement
$\boldsymbol{\Gamma} - \boldsymbol{\Delta}^\intercal \bar{\boldsymbol{\Omega}}^{-1}
\boldsymbol{\Delta}$ whenever $\bar{\boldsymbol{\Omega}} -
\boldsymbol{\Delta} \boldsymbol{\Gamma}^{-1} \boldsymbol{\Delta}^\intercal \succ 0$. -/
theorem sunSchur_posDef
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).PosDef := by
  set Ωb := corrMatrix Ω
  set S₁ := Ωb - Δ * Γ⁻¹ * Δᵀ
  set S₂ := Γ - Δᵀ * Ωb⁻¹ * Δ
  have hΩb : Ωb.PosDef := corrMatrix_posDef hΩ
  have hΩbinv : Ωb⁻¹ * Ωb = 1 := Matrix.nonsing_inv_mul _ hΩb.det_pos.ne'.isUnit
  have hΓinv : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΓ.det_pos.ne'.isUnit
  have hS₁inv : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hV₀.det_pos.ne'.isUnit
  have hK : (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹).PosDef := by
    have hΓsymm : (Γ⁻¹)ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
    have hterm : (Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹).PosSemidef := by
      have heq : Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹ = (Δ * Γ⁻¹)ᴴ * S₁⁻¹ * (Δ * Γ⁻¹) := by
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hΓsymm]
        simp only [Matrix.mul_assoc]
      rw [heq]
      exact hV₀.inv.posSemidef.conjTranspose_mul_mul_same (Δ * Γ⁻¹)
    exact hΓ.inv.add_posSemidef hterm
  have hmul : S₂ * (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) = 1 := by
    calc S₂ * (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹)
        = (Γ - Δᵀ * Ωb⁻¹ * Δ) * Γ⁻¹ + (Γ - Δᵀ * Ωb⁻¹ * Δ) * (Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) := by
          rw [Matrix.mul_add]
      _ = (1 - Δᵀ * Ωb⁻¹ * Δ * Γ⁻¹) +
          (Δᵀ * S₁⁻¹ * Δ * Γ⁻¹ - Δᵀ * Ωb⁻¹ * Δ * Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) := by
          rw [Matrix.sub_mul, hΓinv, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Γ Γ⁻¹, hΓinv, Matrix.one_mul]
      _ = 1 - Δᵀ * Ωb⁻¹ * Δ * Γ⁻¹ +
          Δᵀ * Ωb⁻¹ * (Ωb - Δ * Γ⁻¹ * Δᵀ) * S₁⁻¹ * Δ * Γ⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Ωb⁻¹ Ωb, hΩbinv, Matrix.one_mul]
      _ = 1 - Δᵀ * Ωb⁻¹ * Δ * Γ⁻¹ + Δᵀ * Ωb⁻¹ * (S₁ * S₁⁻¹) * Δ * Γ⁻¹ := by
          simp only [S₁, Matrix.mul_assoc]
      _ = 1 := by rw [hS₁inv, Matrix.mul_one, sub_add_cancel]
  rw [show S₂ = (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹)⁻¹ from (Matrix.inv_eq_left_inv hmul).symm]
  exact hK.inv

/-- Positive definiteness of the conditional covariance
$\boldsymbol{\Omega} - \boldsymbol{\omega}\boldsymbol{\Delta}\boldsymbol{\Gamma}^{-1}
\boldsymbol{\Delta}^\intercal\boldsymbol{\omega}$. -/
theorem sunCondCov_posDef
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).PosDef := by
  have heq : Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω =
      diagScaleMatrix Ω * (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ) * (diagScaleMatrix Ω)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      show (diagScaleMatrix Ω)ᴴ = diagScaleMatrix Ω from diagScaleMatrix_transpose Ω,
      diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
    simp only [Matrix.mul_assoc]
  rw [heq]
  refine hV₀.mul_mul_conjTranspose_same fun u v huv ↦ ?_
  change u ᵥ* diagScaleMatrix Ω = v ᵥ* diagScaleMatrix Ω at huv
  have hmul := congrArg (· ᵥ* (diagScaleMatrix Ω)⁻¹) huv
  simpa only [Matrix.vecMul_vecMul, diagScaleMatrix_mul_inv hΩ, Matrix.vecMul_one] using hmul

private theorem sun_blockInv_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    let Ωb := corrMatrix Ω
    let S₁ := Ωb - Δ * Γ⁻¹ * Δᵀ
    let S₂ := Γ - Δᵀ * Ωb⁻¹ * Δ
    Matrix.fromBlocks S₁⁻¹ (-(S₁⁻¹ * Δ * Γ⁻¹)) (-(Γ⁻¹ * Δᵀ * S₁⁻¹))
        (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) =
      Matrix.fromBlocks (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) (-(Ωb⁻¹ * Δ * S₂⁻¹))
        (-(S₂⁻¹ * Δᵀ * Ωb⁻¹)) S₂⁻¹ := by
  intro Ωb S₁ S₂
  have hΩb : Ωb.PosDef := corrMatrix_posDef hΩ
  have hS₂ : S₂.PosDef := sunSchur_posDef hΩ Δ hΓ hV₀
  have hΩbL : Ωb * Ωb⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΩb.det_pos.ne'.isUnit
  have hΓL : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ hΓ.det_pos.ne'.isUnit
  have hS₁L : S₁⁻¹ * S₁ = 1 := Matrix.nonsing_inv_mul _ hV₀.det_pos.ne'.isUnit
  have hS₂R : S₂ * S₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS₂.det_pos.ne'.isUnit
  let B := Matrix.fromBlocks Ωb Δ Δᵀ Γ
  let A₁ := Matrix.fromBlocks S₁⁻¹ (-(S₁⁻¹ * Δ * Γ⁻¹)) (-(Γ⁻¹ * Δᵀ * S₁⁻¹))
    (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹)
  let A₂ := Matrix.fromBlocks (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) (-(Ωb⁻¹ * Δ * S₂⁻¹))
    (-(S₂⁻¹ * Δᵀ * Ωb⁻¹)) S₂⁻¹
  have hA₁B : A₁ * B = 1 := by
    simp only [A₁, B, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc S₁⁻¹ * Ωb + -(S₁⁻¹ * Δ * Γ⁻¹) * Δᵀ
          = S₁⁻¹ * (Ωb - Δ * Γ⁻¹ * Δᵀ) := by
            rw [Matrix.mul_sub, Matrix.neg_mul]; simp only [Matrix.mul_assoc]; abel
        _ = 1 := hS₁L
    · calc S₁⁻¹ * Δ + -(S₁⁻¹ * Δ * Γ⁻¹) * Γ
          = S₁⁻¹ * Δ - S₁⁻¹ * Δ * (Γ⁻¹ * Γ) := by
            rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc]; abel
        _ = 0 := by rw [hΓL, Matrix.mul_one, sub_self]
    · calc -(Γ⁻¹ * Δᵀ * S₁⁻¹) * Ωb + (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) * Δᵀ
          = Γ⁻¹ * Δᵀ - Γ⁻¹ * Δᵀ * (S₁⁻¹ * (Ωb - Δ * Γ⁻¹ * Δᵀ)) := by
            rw [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
            simp only [Matrix.mul_assoc]; abel
        _ = 0 := by rw [hS₁L, Matrix.mul_one, sub_self]
    · calc -(Γ⁻¹ * Δᵀ * S₁⁻¹) * Δ + (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) * Γ
          = -(Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ) + (Γ⁻¹ * Γ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * (Γ⁻¹ * Γ)) := by
            rw [Matrix.neg_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hΓL, Matrix.mul_one]; abel
  have hBA₂ : B * A₂ = 1 := by
    simp only [A₂, B, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc Ωb * (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) + Δ * -(S₂⁻¹ * Δᵀ * Ωb⁻¹)
          = Ωb * Ωb⁻¹ + (Ωb * Ωb⁻¹) * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹ - Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹ := by
            rw [Matrix.mul_add, Matrix.mul_neg]; simp only [Matrix.mul_assoc]; abel
        _ = 1 := by rw [hΩbL, Matrix.one_mul, add_sub_cancel_right]
    · calc Ωb * -(Ωb⁻¹ * Δ * S₂⁻¹) + Δ * S₂⁻¹
          = -((Ωb * Ωb⁻¹) * Δ * S₂⁻¹) + Δ * S₂⁻¹ := by
            rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hΩbL, Matrix.one_mul, neg_add_cancel]
    · calc Δᵀ * (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) + Γ * -(S₂⁻¹ * Δᵀ * Ωb⁻¹)
          = Δᵀ * Ωb⁻¹ - (Γ - Δᵀ * Ωb⁻¹ * Δ) * S₂⁻¹ * Δᵀ * Ωb⁻¹ := by
            rw [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]; abel
        _ = 0 := by rw [show Γ - Δᵀ * Ωb⁻¹ * Δ = S₂ from rfl, hS₂R, Matrix.one_mul, sub_self]
    · calc Δᵀ * -(Ωb⁻¹ * Δ * S₂⁻¹) + Γ * S₂⁻¹
          = (Γ - Δᵀ * Ωb⁻¹ * Δ) * S₂⁻¹ := by
            rw [Matrix.mul_neg, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
        _ = 1 := hS₂R
  calc A₁ = A₁ * (B * A₂) := by rw [hBA₂, Matrix.mul_one]
    _ = (A₁ * B) * A₂ := by rw [Matrix.mul_assoc]
    _ = A₂ := by rw [hA₁B, Matrix.one_mul]

/-- Quadratic-form identity equating the conditional-marginal and marginal-conditional exponents
of the joint Gaussian law of $(\mathbf{V}_0, \mathbf{V}_1)$ (`main.tex:263, 268–272`). -/
theorem sunAdditive_quadForm_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef)
    (ξ β : EuclideanSpace ℝ ι) (v₁ : EuclideanSpace ℝ κ) :
    let ω := diagScaleMatrix Ω
    let Ωb := corrMatrix Ω
    let Ωc := Ω - ω * Δ * Γ⁻¹ * Δᵀ * ω
    let S₂ := Γ - Δᵀ * Ωb⁻¹ * Δ
    ⟪β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)),
        Ωc⁻¹.toEuclideanLin (β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)))⟫ +
      ⟪v₁, Γ⁻¹.toEuclideanLin v₁⟫ =
    ⟪β - ξ, Ω⁻¹.toEuclideanLin (β - ξ)⟫ +
      ⟪v₁ - WithLp.toLp 2 ((Δᵀ * Ωb⁻¹ * ω⁻¹) *ᵥ (β - ξ).ofLp),
        S₂⁻¹.toEuclideanLin (v₁ - WithLp.toLp 2 ((Δᵀ * Ωb⁻¹ * ω⁻¹) *ᵥ (β - ξ).ofLp))⟫ := by
  intro ω Ωb Ωc S₂
  set S₁ := Ωb - Δ * Γ⁻¹ * Δᵀ
  set u : ι → ℝ := ω⁻¹ *ᵥ (β - ξ).ofLp
  have hΩb : Ωb.PosDef := corrMatrix_posDef hΩ
  have hS₂ : S₂.PosDef := sunSchur_posDef hΩ Δ hΓ hV₀
  have hω_inv_T : (ω⁻¹)ᵀ = ω⁻¹ := diagScaleMatrix_inv_transpose Ω
  have hω_mul_inv : ω * ω⁻¹ = 1 := diagScaleMatrix_mul_inv hΩ
  have hω_inv_mul : ω⁻¹ * ω = 1 := diagScaleMatrix_inv_mul hΩ
  have hΩinv : Ω⁻¹ = ω⁻¹ * Ωb⁻¹ * ω⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Ω * (ω⁻¹ * Ωb⁻¹ * ω⁻¹)
        = (ω * Ωb * ω) * (ω⁻¹ * Ωb⁻¹ * ω⁻¹) := by
          rw [diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
      _ = ω * Ωb * (ω * ω⁻¹) * Ωb⁻¹ * ω⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ω * (Ωb * Ωb⁻¹) * ω⁻¹ := by rw [hω_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hΩb.det_pos.ne'.isUnit, Matrix.mul_one, hω_mul_inv]
  have hΩcinv : Ωc⁻¹ = ω⁻¹ * S₁⁻¹ * ω⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hΩc_eq : Ωc = ω * S₁ * ω := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
      simp only [Ωc, Matrix.mul_assoc]
    calc Ωc * (ω⁻¹ * S₁⁻¹ * ω⁻¹)
        = (ω * S₁ * ω) * (ω⁻¹ * S₁⁻¹ * ω⁻¹) := by rw [hΩc_eq]
      _ = ω * S₁ * (ω * ω⁻¹) * S₁⁻¹ * ω⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ω * (S₁ * S₁⁻¹) * ω⁻¹ := by rw [hω_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hV₀.det_pos.ne'.isUnit, Matrix.mul_one, hω_mul_inv]
  have hdiff_u : ω⁻¹ *ᵥ (β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))).ofLp =
      u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp := by
    have hsub : (β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))).ofLp =
        (β - ξ).ofLp - (ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp := by ext i; simp [sub_sub]
    rw [hsub, mulVec_sub, mulVec_mulVec]
    have hmat : ω⁻¹ * (ω * Δ * Γ⁻¹) = Δ * Γ⁻¹ := by
      simp only [← Matrix.mul_assoc, hω_inv_mul, Matrix.one_mul]
    rw [hmat]
  have hlhs1 : ⟪β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)),
      Ωc⁻¹.toEuclideanLin (β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)))⟫ =
      (u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp) ⬝ᵥ (S₁⁻¹ *ᵥ (u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by
    rw [inner_toEuclideanLin_eq_dot, hΩcinv]
    have hmul : (ω⁻¹ * S₁⁻¹ * ω⁻¹) *ᵥ
        (β - (ξ + WithLp.toLp 2 ((ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))).ofLp =
        ω⁻¹ *ᵥ (S₁⁻¹ *ᵥ (u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdiff_u]
    rw [hmul, dotProduct_mulVec, ← mulVec_transpose, hω_inv_T, hdiff_u, dotProduct_mulVec]
  have hrhs1 : ⟪β - ξ, Ω⁻¹.toEuclideanLin (β - ξ)⟫ = u ⬝ᵥ (Ωb⁻¹ *ᵥ u) := by
    rw [inner_toEuclideanLin_eq_dot, hΩinv]
    simp only [Matrix.mul_assoc, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hω_inv_T, dotProduct_mulVec]
  have hrhs2 : ⟪v₁ - WithLp.toLp 2 ((Δᵀ * Ωb⁻¹ * ω⁻¹) *ᵥ (β - ξ).ofLp),
      S₂⁻¹.toEuclideanLin (v₁ - WithLp.toLp 2 ((Δᵀ * Ωb⁻¹ * ω⁻¹) *ᵥ (β - ξ).ofLp))⟫ =
      (v₁.ofLp - (Δᵀ * Ωb⁻¹) *ᵥ u) ⬝ᵥ (S₂⁻¹ *ᵥ (v₁.ofLp - (Δᵀ * Ωb⁻¹) *ᵥ u)) := by
    rw [inner_toEuclideanLin_eq_dot]
    have hsub : (v₁ - WithLp.toLp 2 ((Δᵀ * Ωb⁻¹ * ω⁻¹) *ᵥ (β - ξ).ofLp)).ofLp =
        v₁.ofLp - (Δᵀ * Ωb⁻¹) *ᵥ u := by
      ext k; simp [u, mulVec_mulVec, Matrix.mul_assoc]
    rw [hsub]
  rw [hlhs1, inner_toEuclideanLin_eq_dot, hrhs1, hrhs2]
  have hblk := sun_blockInv_eq hΩ Δ hΓ hV₀
  let w : ι ⊕ κ → ℝ := Sum.elim u v₁.ofLp
  have hquad := congrArg (fun M ↦ w ⬝ᵥ (M *ᵥ w)) hblk
  have hΓT : (Γ⁻¹)ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
  have hΩbT : (Ωb⁻¹)ᵀ = Ωb⁻¹ := hΩb.inv.isHermitian.eq
  have hdot_elim : ∀ (a₁ b₁ : ι → ℝ) (a₂ b₂ : κ → ℝ),
      Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun _ _ _ _ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hLHS_blk : w ⬝ᵥ ((Matrix.fromBlocks S₁⁻¹ (-(S₁⁻¹ * Δ * Γ⁻¹)) (-(Γ⁻¹ * Δᵀ * S₁⁻¹))
        (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹)) *ᵥ w) =
      (u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp) ⬝ᵥ (S₁⁻¹ *ᵥ (u - (Δ * Γ⁻¹) *ᵥ v₁.ofLp)) +
        v₁.ofLp ⬝ᵥ (Γ⁻¹ *ᵥ v₁.ofLp) := by
    have hfw : (Matrix.fromBlocks S₁⁻¹ (-(S₁⁻¹ * Δ * Γ⁻¹)) (-(Γ⁻¹ * Δᵀ * S₁⁻¹))
          (Γ⁻¹ + Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹)) *ᵥ w =
        Sum.elim (S₁⁻¹ *ᵥ u - (S₁⁻¹ * Δ * Γ⁻¹) *ᵥ v₁.ofLp)
          (-((Γ⁻¹ * Δᵀ * S₁⁻¹) *ᵥ u) + (Γ⁻¹ *ᵥ v₁.ofLp +
            (Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by
      simp [w, Matrix.fromBlocks_mulVec, neg_mulVec, add_mulVec, sub_eq_add_neg]
    rw [hfw, show w = Sum.elim u v₁.ofLp from rfl, hdot_elim]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_neg, mulVec_sub, sub_dotProduct]
    have hc1 : ((Δ * Γ⁻¹) *ᵥ v₁.ofLp) ⬝ᵥ (S₁⁻¹ *ᵥ u) =
        v₁.ofLp ⬝ᵥ ((Γ⁻¹ * Δᵀ * S₁⁻¹) *ᵥ u) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul,
        hΓT, mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
    have hc2 : ((Δ * Γ⁻¹) *ᵥ v₁.ofLp) ⬝ᵥ (S₁⁻¹ *ᵥ ((Δ * Γ⁻¹) *ᵥ v₁.ofLp)) =
        v₁.ofLp ⬝ᵥ ((Γ⁻¹ * Δᵀ * S₁⁻¹ * Δ * Γ⁻¹) *ᵥ v₁.ofLp) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul, hΓT,
        mulVec_mulVec, mulVec_mulVec, dotProduct_comm]
      simp only [Matrix.mul_assoc]
    have hc3 : u ⬝ᵥ (S₁⁻¹ *ᵥ ((Δ * Γ⁻¹) *ᵥ v₁.ofLp)) =
        u ⬝ᵥ ((S₁⁻¹ * Δ * Γ⁻¹) *ᵥ v₁.ofLp) := by rw [mulVec_mulVec, Matrix.mul_assoc]
    rw [hc1, hc2, hc3]; ring
  have hRHS_blk : w ⬝ᵥ ((Matrix.fromBlocks (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹)
        (-(Ωb⁻¹ * Δ * S₂⁻¹)) (-(S₂⁻¹ * Δᵀ * Ωb⁻¹)) S₂⁻¹) *ᵥ w) =
      u ⬝ᵥ (Ωb⁻¹ *ᵥ u) +
        (v₁.ofLp - (Δᵀ * Ωb⁻¹) *ᵥ u) ⬝ᵥ (S₂⁻¹ *ᵥ (v₁.ofLp - (Δᵀ * Ωb⁻¹) *ᵥ u)) := by
    have hfw : (Matrix.fromBlocks (Ωb⁻¹ + Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹)
          (-(Ωb⁻¹ * Δ * S₂⁻¹)) (-(S₂⁻¹ * Δᵀ * Ωb⁻¹)) S₂⁻¹) *ᵥ w =
        Sum.elim (Ωb⁻¹ *ᵥ u + (Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) *ᵥ u - (Ωb⁻¹ * Δ * S₂⁻¹) *ᵥ v₁.ofLp)
          (-((S₂⁻¹ * Δᵀ * Ωb⁻¹) *ᵥ u) + S₂⁻¹ *ᵥ v₁.ofLp) := by
      simp [w, Matrix.fromBlocks_mulVec, neg_mulVec, add_mulVec, sub_eq_add_neg]
    rw [hfw, show w = Sum.elim u v₁.ofLp from rfl, hdot_elim]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_neg, mulVec_sub, sub_dotProduct]
    have hc1 : ((Δᵀ * Ωb⁻¹) *ᵥ u) ⬝ᵥ (S₂⁻¹ *ᵥ v₁.ofLp) =
        u ⬝ᵥ ((Ωb⁻¹ * Δ * S₂⁻¹) *ᵥ v₁.ofLp) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hΩbT, mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
    have hc2 : ((Δᵀ * Ωb⁻¹) *ᵥ u) ⬝ᵥ (S₂⁻¹ *ᵥ ((Δᵀ * Ωb⁻¹) *ᵥ u)) =
        u ⬝ᵥ ((Ωb⁻¹ * Δ * S₂⁻¹ * Δᵀ * Ωb⁻¹) *ᵥ u) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hΩbT, mulVec_mulVec, mulVec_mulVec, dotProduct_comm]
      simp only [Matrix.mul_assoc]
    have hc3 : v₁.ofLp ⬝ᵥ (S₂⁻¹ *ᵥ ((Δᵀ * Ωb⁻¹) *ᵥ u)) =
        v₁.ofLp ⬝ᵥ ((S₂⁻¹ * Δᵀ * Ωb⁻¹) *ᵥ u) := by rw [mulVec_mulVec, Matrix.mul_assoc]
    rw [hc1, hc2, hc3]; ring
  rw [← hLHS_blk, ← hRHS_blk, hquad]

/-- Exact joint Gaussian density factorization connecting the additive representation `(3)` to the
SUN density (`main.tex:263, 268–272`). -/
theorem sunAdditive_joint_gaussian_density_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (Δ : Matrix ι κ ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef)
    (ξ β : EuclideanSpace ℝ ι) (v₁ : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))
        (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) β *
      multivariateGaussianPDFReal 0 Γ v₁ =
    multivariateGaussianPDFReal ξ Ω β *
      multivariateGaussianPDFReal
        (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp))
        (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁ := by
  have hΩc : (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).PosDef :=
    sunCondCov_posDef hΩ Δ Γ hV₀
  have hS₂ : (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).PosDef := sunSchur_posDef hΩ Δ hΓ hV₀
  have hdet : (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).det * Γ.det =
      Ω.det * (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).det := by
    have hΩc_det : (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).det =
        (diagScaleMatrix Ω).det * (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).det * (diagScaleMatrix Ω).det := by
      have hΩc_eq : Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω =
          diagScaleMatrix Ω * (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ) * diagScaleMatrix Ω := by
        rw [Matrix.mul_sub, Matrix.sub_mul,
          diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
        simp only [Matrix.mul_assoc]
      rw [hΩc_eq, Matrix.det_mul, Matrix.det_mul]
    have hΩ_det : Ω.det =
        (diagScaleMatrix Ω).det * (corrMatrix Ω).det * (diagScaleMatrix Ω).det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, diagScaleMatrix_mul_corrMatrix_mul_diagScaleMatrix hΩ]
    rw [hΩc_det, hΩ_det]
    have hschur := det_corrMatrix_mul_det_schur_eq hΩ Δ hΓ
    linear_combination (diagScaleMatrix Ω).det * (diagScaleMatrix Ω).det * (-hschur)
  have hdet_rpow :
      (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).det ^ (-(1 : ℝ) / 2) *
          Γ.det ^ (-(1 : ℝ) / 2) =
        Ω.det ^ (-(1 : ℝ) / 2) * (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hΩc.det_pos.le hΓ.det_pos.le, hdet,
      Real.mul_rpow hΩ.det_pos.le hS₂.det_pos.le]
  have hq := sunAdditive_quadForm_eq hΩ Δ hΓ hV₀ ξ β v₁
  have hexp :
      Real.exp (-⟪β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)),
          (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω)⁻¹.toEuclideanLin
            (β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)))⟫ / 2) *
        Real.exp (-⟪v₁, Γ⁻¹.toEuclideanLin v₁⟫ / 2) =
      Real.exp (-⟪β - ξ, Ω⁻¹.toEuclideanLin (β - ξ)⟫ / 2) *
        Real.exp (-⟪v₁ - WithLp.toLp 2
            ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp),
          (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ)⁻¹.toEuclideanLin
            (v₁ - WithLp.toLp 2
              ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp))⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only at hq; linarith
  simp only [multivariateGaussianPDFReal_def, sub_zero]
  calc ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)),
            (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω)⁻¹.toEuclideanLin
              (β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)))⟫ / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪v₁, Γ⁻¹.toEuclideanLin v₁⟫ / 2))
      = ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2)) *
        ((Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).det ^ (-(1 : ℝ) / 2) *
          Γ.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-⟪β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)),
            (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω)⁻¹.toEuclideanLin
              (β - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)))⟫ / 2) *
          Real.exp (-⟪v₁, Γ⁻¹.toEuclideanLin v₁⟫ / 2)) := by ring
    _ = _ := by rw [hdet_rpow, hexp]; ring

/-- Integrating the joint conditional-marginal Gaussian density over $A_{-\boldsymbol{\gamma}}$
yields `sunPDFReal ξ Ω Δ γ Γ β` (`main.tex:261–273`). -/
theorem setIntegral_orthantAbove_sunJoint_eq_sunPDFReal
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) (β : EuclideanSpace ℝ ι) :
    (∫ v₁ in orthantAbove γ,
        multivariateGaussianPDFReal ξ Ω β *
          multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁ /
          mvNormalZeroCDF Γ γ) =
      sunPDFReal ξ Ω Δ γ Γ β := by
  simp_rw [mul_div_assoc]
  rw [integral_const_mul, integral_div,
    setIntegral_orthantAbove_multivariateGaussianPDFReal, sunPDFReal_def]

/-! ### 2. Exact Pushforward Law for Equation `(3)` & SUN Normalization -/

private theorem measurable_sunJointDensity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) :
    Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      (orthantAbove γ).indicator (fun v₁' ↦ ENNReal.ofReal
        (multivariateGaussianPDFReal ξ Ω p.2 *
          multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁' / mvNormalZeroCDF Γ γ)) p.1 := by
  let L := (Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹).toEuclideanLin.toContinuousLinearMap
  have hlin : Continuous fun β : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp) := by
    have heq : (fun β : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp)) =
        fun β ↦ L (β - ξ) := by ext β k; rfl
    rw [heq]; exact L.continuous.comp (continuous_id.sub continuous_const)
  have hpdf2 : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal
        (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp))
        (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) p.1 := by
    have heq : (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal
          (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp))
          (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) p.1) =
        fun p ↦ multivariateGaussianPDFReal 0 (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ)
          (p.1 - WithLp.toLp 2
            ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp)) := by
      ext p; simp [multivariateGaussianPDFReal_def]
    rw [heq]
    exact (measurable_multivariateGaussianPDFReal 0 _).comp
      (continuous_fst.measurable.sub (hlin.comp continuous_snd).measurable)
  have hpdf1 : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal ξ Ω p.2 :=
    (measurable_multivariateGaussianPDFReal ξ Ω).comp measurable_snd
  have hprod_ind : (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      (orthantAbove γ).indicator (fun v₁' ↦ ENNReal.ofReal
        (multivariateGaussianPDFReal ξ Ω p.2 *
          multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁' / mvNormalZeroCDF Γ γ)) p.1) =
      (orthantAbove γ ×ˢ Set.univ).indicator fun p ↦ ENNReal.ofReal
        (multivariateGaussianPDFReal ξ Ω p.2 *
          multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.2 - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) p.1 / mvNormalZeroCDF Γ γ) := by
    ext ⟨v₁, β⟩; by_cases hv : v₁ ∈ orthantAbove γ <;> simp [hv]
  rw [hprod_ind]
  exact (ENNReal.measurable_ofReal.comp ((hpdf1.mul hpdf2).div_const _)).indicator
    ((measurableSet_orthantAbove γ).prod MeasurableSet.univ)

private theorem measurable_sunCondDensity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ) :
    Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (multivariateGaussianPDFReal
        (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ p.1.ofLp))
        (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) p.2) := by
  let Lc := (diagScaleMatrix Ω * Δ * Γ⁻¹).toEuclideanLin.toContinuousLinearMap
  have hlin : Continuous fun v₁ : EuclideanSpace ℝ κ ↦
      ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp) := by
    have heq : (fun v₁ : EuclideanSpace ℝ κ ↦
        ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)) =
        fun v₁ ↦ ξ + Lc v₁ := by ext v₁ i; rfl
    rw [heq]; exact continuous_const.add Lc.continuous
  have hmeas_pdf : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal
        (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ p.1.ofLp))
        (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) p.2 := by
    have heq : (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal
          (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ p.1.ofLp))
          (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) p.2) =
        fun p ↦ multivariateGaussianPDFReal 0
          (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω)
          (p.2 - (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ p.1.ofLp))) := by
      ext p; simp [multivariateGaussianPDFReal_def]
    rw [heq]
    exact (measurable_multivariateGaussianPDFReal 0 _).comp
      (continuous_snd.measurable.sub (hlin.comp continuous_fst).measurable)
  exact ENNReal.measurable_ofReal.comp hmeas_pdf

/-- **Additive Characterization of the Unified Skew-Normal Distribution** (`\label{eq3}`,
`main.tex:268–273`): if $\mathbf{V}_0 \sim \mathrm{N}_q(\boldsymbol{0}, \bar{\boldsymbol{\Omega}} -
\boldsymbol{\Delta}\boldsymbol{\Gamma}^{-1}\boldsymbol{\Delta}^\intercal)$ and
$\mathbf{V}_1 \sim \mathrm{TN}_h(\boldsymbol{0}, \boldsymbol{\Gamma}; A_{-\boldsymbol{\gamma}})$
are independent, then $\boldsymbol{\xi} + \boldsymbol{\omega}(\mathbf{V}_0 +
\boldsymbol{\Delta}\boldsymbol{\Gamma}^{-1}\mathbf{V}_1) \sim
\mathrm{SUN}_{q,h}(\boldsymbol{\xi}, \boldsymbol{\Omega}, \boldsymbol{\Delta},
\boldsymbol{\gamma}, \boldsymbol{\Gamma})$. -/
theorem map_sunAdditiveMap_prod_eq_sunMeasure
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    ((multivariateGaussian 0 (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ)).prod
        (truncatedNormalMeasure 0 Γ (orthantAbove γ))).map
        (Function.uncurry (sunAdditiveMap ξ Ω Δ Γ)) =
      sunMeasure ξ Ω Δ γ Γ := by
  have : IsProbabilityMeasure (truncatedNormalMeasure 0 Γ (orthantAbove γ)) :=
    isProbabilityMeasure_truncatedNormalMeasure_orthantAbove 0 γ hΓ
  have hΩc : (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω).PosDef :=
    sunCondCov_posDef hΩ Δ Γ hV₀
  have hS₂ : (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ).PosDef := sunSchur_posDef hΩ Δ hΓ hV₀
  have hZ_eq : (∫ y in orthantAbove γ, multivariateGaussianPDFReal 0 Γ y) =
      mvNormalZeroCDF Γ γ := by
    rw [setIntegral_orthantAbove_multivariateGaussianPDFReal, add_zero]
  have hZ_pos : 0 < mvNormalZeroCDF Γ γ := mvNormalZeroCDF_pos hΓ γ
  ext s hs
  rw [Measure.map_apply (measurable_sunAdditiveMap ξ Ω Δ Γ) hs,
    Measure.prod_apply_symm ((measurable_sunAdditiveMap ξ Ω Δ Γ) hs),
    sunMeasure_def, withDensity_apply _ hs]
  have hslice : ∀ v₁ : EuclideanSpace ℝ κ,
      (multivariateGaussian 0 (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ))
          ((fun v₀ ↦ (v₀, v₁)) ⁻¹' (Function.uncurry (sunAdditiveMap ξ Ω Δ Γ) ⁻¹' s)) =
        ∫⁻ β in s, ENNReal.ofReal
          (multivariateGaussianPDFReal
            (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))
            (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) β) ∂volume := by
    intro v₁
    have hmeas_v₁ : Measurable (fun v₀ ↦ sunAdditiveMap ξ Ω Δ Γ v₀ v₁) := by
      have hfun : (fun v₀ : EuclideanSpace ℝ ι ↦ sunAdditiveMap ξ Ω Δ Γ v₀ v₁) =
          fun v₀ ↦ (diagScaleMatrix Ω).toEuclideanLin.toContinuousLinearMap v₀ +
            (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp)) := by
        ext v₀ i
        simp [sunAdditiveMap_def, Matrix.toLpLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, add_comm, add_left_comm]
      rw [hfun]
      exact ((diagScaleMatrix Ω).toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const).measurable
    have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ s)
      (map_sunAdditiveMap_left_multivariateGaussian ξ hΩ Δ Γ hV₀.posSemidef v₁)
    rw [Measure.map_apply hmeas_v₁ hs,
      multivariateGaussian_eq_withDensity hΩc, withDensity_apply _ hs,
      multivariateGaussianPDF_def] at hmap
    exact hmap
  simp_rw [hslice]
  have hmeas_tn : Measurable fun v₁ : EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (truncatedNormalPDFReal 0 Γ (orthantAbove γ) v₁) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hfun : truncatedNormalPDFReal 0 Γ (orthantAbove γ) =
        (orthantAbove γ).indicator (fun x ↦ multivariateGaussianPDFReal 0 Γ x /
          ∫ y in orthantAbove γ, multivariateGaussianPDFReal 0 Γ y) :=
      funext fun z ↦ truncatedNormalPDFReal_def 0 Γ (orthantAbove γ) z
    rw [hfun]
    exact ((measurable_multivariateGaussianPDFReal 0 Γ).div_const _).indicator
      (measurableSet_orthantAbove γ)
  rw [truncatedNormalMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hmeas_tn]
  · have hmul : ∀ v₁ : EuclideanSpace ℝ κ,
        ENNReal.ofReal (truncatedNormalPDFReal 0 Γ (orthantAbove γ) v₁) *
            (∫⁻ β in s, ENNReal.ofReal
              (multivariateGaussianPDFReal
                (ξ + WithLp.toLp 2 ((diagScaleMatrix Ω * Δ * Γ⁻¹) *ᵥ v₁.ofLp))
                (Ω - diagScaleMatrix Ω * Δ * Γ⁻¹ * Δᵀ * diagScaleMatrix Ω) β) ∂volume) =
          ∫⁻ β in s, (orthantAbove γ).indicator (fun v₁' ↦ ENNReal.ofReal
            (multivariateGaussianPDFReal ξ Ω β *
              multivariateGaussianPDFReal
                (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp))
                (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁' / mvNormalZeroCDF Γ γ)) v₁ ∂volume := by
      intro v₁
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun β ↦ ?_
      rw [truncatedNormalPDFReal_def, hZ_eq]
      by_cases hv : v₁ ∈ orthantAbove γ
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv,
          ← ENNReal.ofReal_mul (div_nonneg (multivariateGaussianPDFReal_nonneg 0 Γ v₁) hZ_pos.le)]
        congr 1
        rw [div_mul_eq_mul_div, mul_comm (multivariateGaussianPDFReal 0 Γ v₁),
          sunAdditive_joint_gaussian_density_eq hΩ Δ hΓ hV₀ ξ β v₁]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, ENNReal.ofReal_zero, zero_mul]
    simp only [Pi.mul_apply]
    rw [lintegral_congr hmul,
      lintegral_lintegral_swap (measurable_sunJointDensity ξ Ω Δ γ Γ).aemeasurable]
    refine lintegral_congr fun β ↦ ?_
    rw [lintegral_indicator (measurableSet_orthantAbove γ)]
    set wβ := WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp)
    have hint : IntegrableOn (fun v₁ ↦ multivariateGaussianPDFReal ξ Ω β *
        multivariateGaussianPDFReal wβ (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁ /
          mvNormalZeroCDF Γ γ) (orthantAbove γ) volume :=
      (((integrable_multivariateGaussianPDFReal wβ hS₂).const_mul _).div_const _).integrableOn
    have hnn : ∀ v₁, 0 ≤ multivariateGaussianPDFReal ξ Ω β *
        multivariateGaussianPDFReal wβ (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁ /
          mvNormalZeroCDF Γ γ := fun v₁ ↦
      div_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg ξ Ω β)
        (multivariateGaussianPDFReal_nonneg wβ _ v₁)) hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      setIntegral_orthantAbove_sunJoint_eq_sunPDFReal]
  · exact (measurable_sunCondDensity ξ Ω Δ Γ).lintegral_prod_right'

/-- Under positive-definite parameters, `sunMeasure ξ Ω Δ γ Γ` is a probability measure
(`main.tex:261–273`). -/
theorem isProbabilityMeasure_sunMeasure
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    IsProbabilityMeasure (sunMeasure ξ Ω Δ γ Γ) := by
  have : IsProbabilityMeasure (truncatedNormalMeasure 0 Γ (orthantAbove γ)) :=
    isProbabilityMeasure_truncatedNormalMeasure_orthantAbove 0 γ hΓ
  rw [← map_sunAdditiveMap_prod_eq_sunMeasure ξ hΩ Δ γ hΓ hV₀]
  constructor
  rw [Measure.map_apply (measurable_sunAdditiveMap ξ Ω Δ Γ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The SUN density integrates to $1$ over $\mathbb{R}^\iota$ (`main.tex:261–273`). -/
theorem integral_sunPDFReal_eq_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (hV₀ : (corrMatrix Ω - Δ * Γ⁻¹ * Δᵀ).PosDef) :
    ∫ β, sunPDFReal ξ Ω Δ γ Γ β = 1 := by
  have : IsProbabilityMeasure (sunMeasure ξ Ω Δ γ Γ) :=
    isProbabilityMeasure_sunMeasure ξ hΩ Δ γ hΓ hV₀
  have hZ_pos : 0 < mvNormalZeroCDF Γ γ := mvNormalZeroCDF_pos hΓ γ
  have hnonneg : ∀ β, 0 ≤ sunPDFReal ξ Ω Δ γ Γ β := fun β ↦ by
    rw [sunPDFReal_def]
    exact mul_nonneg (multivariateGaussianPDFReal_nonneg ξ Ω β)
      (div_nonneg (mvNormalZeroCDF_nonneg _ _) hZ_pos.le)
  have hmeas : AEStronglyMeasurable (sunPDFReal ξ Ω Δ γ Γ) volume := by
    have hfun : sunPDFReal ξ Ω Δ γ Γ = fun β ↦
        (multivariateGaussianPDFReal ξ Ω β *
          (∫ v₁ in orthantAbove γ, multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) v₁)) * (mvNormalZeroCDF Γ γ)⁻¹ := by
      ext β; rw [setIntegral_orthantAbove_multivariateGaussianPDFReal, sunPDFReal_def,
        div_eq_mul_inv, mul_assoc]
    let L := (Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹).toEuclideanLin.toContinuousLinearMap
    have hlin : Continuous fun β : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp) := by
      have hl : (fun β : EuclideanSpace ℝ ι ↦
          WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp)) =
          fun β ↦ L (β - ξ) := by ext β k; rfl
      rw [hl]; exact L.continuous.comp (continuous_id.sub continuous_const)
    have hpair : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        multivariateGaussianPDFReal
          (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.1 - ξ).ofLp))
          (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) p.2 := by
      have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          multivariateGaussianPDFReal
            (WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.1 - ξ).ofLp))
            (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ) p.2) =
          fun p ↦ multivariateGaussianPDFReal 0 (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ)
            (p.2 - WithLp.toLp 2
              ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (p.1 - ξ).ofLp)) := by
        ext p; simp [multivariateGaussianPDFReal_def]
      rw [heq]
      exact (measurable_multivariateGaussianPDFReal 0 _).comp
        (continuous_snd.measurable.sub (hlin.comp continuous_fst).measurable)
    rw [hfun]
    exact ((measurable_multivariateGaussianPDFReal ξ Ω).aestronglyMeasurable.mul
      (hpair.stronglyMeasurable.integral_prod_right').aestronglyMeasurable).mul_const _
  have huniv : (sunMeasure ξ Ω Δ γ Γ).real Set.univ = 1 := by simp [Measure.real_def]
  rw [sunMeasure_def, Measure.real_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hmeas]
  exact huniv

/-! ### 3. Algorithm 1 Exact Posterior Sampling (`\label{algo1}`) & Bayes Normalization -/

/-- The Algorithm 1 posterior sampling map (`main.tex:311`). -/
noncomputable def algo1SampleMap {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (v₀ : EuclideanSpace ℝ (Fin m × Fin p))
    (v₁ : EuclideanSpace ℝ (Fin m × Fin n)) : EuclideanSpace ℝ (Fin m × Fin p) :=
  ν • (v₀ + WithLp.toLp 2 ((postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹) *ᵥ v₁.ofLp))

theorem algo1SampleMap_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (v₀ : EuclideanSpace ℝ (Fin m × Fin p))
    (v₁ : EuclideanSpace ℝ (Fin m × Fin n)) :
    algo1SampleMap ν S X y v₀ v₁ =
      ν • (v₀ + WithLp.toLp 2
        ((postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹) *ᵥ v₁.ofLp)) := by rfl

@[simp]
theorem algo1SampleMap_apply {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (v₀ : EuclideanSpace ℝ (Fin m × Fin p))
    (v₁ : EuclideanSpace ℝ (Fin m × Fin n)) (ij : Fin m × Fin p) :
    algo1SampleMap ν S X y v₀ v₁ ij =
      ν * (v₀ ij + ((postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹) *ᵥ v₁.ofLp) ij) := by
  rfl

/-- Algorithm 1 step `[3]` is the specialization of the SUN additive map `(3)` (`main.tex:311`). -/
theorem algo1SampleMap_eq_sunAdditiveMap {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (v₀ : EuclideanSpace ℝ (Fin m × Fin p)) (v₁ : EuclideanSpace ℝ (Fin m × Fin n)) :
    algo1SampleMap ν S X y v₀ v₁ =
      sunAdditiveMap 0 (mnpPriorCov m p ν)
        (postDeltaMatrix ν S X y) (postGammaMatrix ν S X y) v₀ v₁ := by
  rw [algo1SampleMap_def, sunAdditiveMap_def, diagScaleMatrix_mnpPriorCov hν, zero_add]
  ext ij; simp [Matrix.smul_mulVec, mul_add]

/-- The Algorithm 1 Step `[1]` covariance matrix
$\mathbf{I}_{p(L-1)} - \boldsymbol{\Delta}_{\mathrm{pst}} \boldsymbol{\Gamma}_{\mathrm{pst}}^{-1}
\boldsymbol{\Delta}_{\mathrm{pst}}^\intercal$ equals $\nu^{-2} \mathbf{V}$
(`main.tex:309, 339`). -/
theorem postV0Cov_eq_inv_sq_smul_condBetaCov {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) -
        postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹ * (postDeltaMatrix ν S X y)ᵀ =
      (ν ^ 2)⁻¹ • condBetaCov ν S X y := by
  set M := mnpMarginalCov ν S X y
  set U := stackedDesignMatrix X y
  set Λ := stackedCovMatrix S y
  have hM : M.PosDef := mnpMarginalCov_posDef ν hS X y
  have hs_mul : diagScaleMatrix M * (diagScaleMatrix M)⁻¹ = 1 := diagScaleMatrix_mul_inv hM
  have hs_inv_mul : (diagScaleMatrix M)⁻¹ * diagScaleMatrix M = 1 := diagScaleMatrix_inv_mul hM
  have hΓinv : (postGammaMatrix ν S X y)⁻¹ = diagScaleMatrix M * M⁻¹ * diagScaleMatrix M := by
    refine Matrix.inv_eq_right_inv ?_
    rw [postGammaMatrix_def, postScaleMatrix_def]
    calc (diagScaleMatrix M)⁻¹ * M * (diagScaleMatrix M)⁻¹ *
          (diagScaleMatrix M * M⁻¹ * diagScaleMatrix M)
        = (diagScaleMatrix M)⁻¹ * M * ((diagScaleMatrix M)⁻¹ * diagScaleMatrix M) *
            M⁻¹ * diagScaleMatrix M := by simp only [Matrix.mul_assoc]
      _ = (diagScaleMatrix M)⁻¹ * (M * M⁻¹) * diagScaleMatrix M := by
          rw [hs_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit, Matrix.mul_one, hs_inv_mul]
  have hquad : postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹ *
        (postDeltaMatrix ν S X y)ᵀ = (ν ^ 2) • (Uᵀ * M⁻¹ * U) := by
    rw [postDeltaMatrix_def, postScaleMatrix_def, hΓinv, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, diagScaleMatrix_inv_transpose M,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    calc Uᵀ * (diagScaleMatrix M)⁻¹ * (diagScaleMatrix M * M⁻¹ * diagScaleMatrix M) *
          ((diagScaleMatrix M)⁻¹ * U)
        = Uᵀ * ((diagScaleMatrix M)⁻¹ * diagScaleMatrix M) * M⁻¹ *
            (diagScaleMatrix M * (diagScaleMatrix M)⁻¹) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * M⁻¹ * U := by rw [hs_inv_mul, hs_mul, Matrix.mul_one, Matrix.mul_one]
  have hQinv : (mnpPriorCov m p ν)⁻¹ =
      (ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [mnpPriorCov_def, smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero 2 hν.ne'),
      one_smul, Matrix.mul_one]
  have hM_eq : M = Λ + U * mnpPriorCov m p ν * Uᵀ := by
    rw [show M = mnpMarginalCov ν S X y from rfl, mnpMarginalCov_def, mnpPriorCov_def,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_comm]
  have hcap := Matrix.woodbury_capacitance_inv_eq_sub (A₁ := Λ) (A₂ := U)
    (A₃ := mnpPriorCov m p ν) (A₄ := Uᵀ) (stackedCovMatrix_posDef hS y).isUnit
    (mnpPriorCov_posDef hν.ne').isUnit (by rw [← hM_eq]; exact hM.isUnit)
  rw [← hM_eq, hQinv, ← condBetaCov_def, mnpPriorCov_def] at hcap
  have hV_eq : condBetaCov ν S X y = (ν ^ 2) • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) -
      (ν ^ 4) • (Uᵀ * M⁻¹ * U) := by
    rw [hcap]; congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, Matrix.mul_assoc]
    congr 1; ring
  rw [hquad, hV_eq, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hν.ne'), one_smul,
    smul_smul]
  congr 1; field_simp [hν.ne']

/-- Positive definiteness of the Algorithm 1 Step `[1]` covariance matrix
$\mathbf{I}_{p(L-1)} - \boldsymbol{\Delta}_{\mathrm{pst}} \boldsymbol{\Gamma}_{\mathrm{pst}}^{-1}
\boldsymbol{\Delta}_{\mathrm{pst}}^\intercal$ (`main.tex:309`). -/
theorem postV0Cov_posDef {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    ((1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) -
      postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹ *
        (postDeltaMatrix ν S X y)ᵀ).PosDef := by
  rw [postV0Cov_eq_inv_sq_smul_condBetaCov hν hS X y]
  have hVinv : (((ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) +
      (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ *
        stackedDesignMatrix X y)).PosDef :=
    (Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hν))).add_posSemidef
      ((stackedCovMatrix_posDef hS y).inv.posSemidef.conjTranspose_mul_mul_same
        (stackedDesignMatrix X y))
  have hV : (condBetaCov ν S X y).PosDef := by rw [condBetaCov_def]; exact hVinv.inv
  exact hV.smul (inv_pos.mpr (sq_pos_of_pos hν))

/-- **Algorithm 1 Exact Posterior Sampling Theorem** (`\label{algo1}`, `main.tex:305–315`):
drawing $\mathbf{V}_0 \sim \mathrm{N}_{p(L-1)}(\boldsymbol{0}, \mathbf{I}_{p(L-1)} -
\boldsymbol{\Delta}_{\mathrm{pst}}\boldsymbol{\Gamma}_{\mathrm{pst}}^{-1}
\boldsymbol{\Delta}_{\mathrm{pst}}^\intercal)$ and $\mathbf{V}_1 \sim
\mathrm{TN}_{n(L-1)}(\boldsymbol{0}, \boldsymbol{\Gamma}_{\mathrm{pst}}; [0, \infty)^{n(L-1)})$
independently and setting $\boldsymbol{\beta} = \nu(\mathbf{V}_0 +
\boldsymbol{\Delta}_{\mathrm{pst}}\boldsymbol{\Gamma}_{\mathrm{pst}}^{-1}\mathbf{V}_1)$ produces
exact samples from the SUN posterior of Theorem 1. -/
theorem algorithm_1_exact_posterior_law {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    ((multivariateGaussian 0
        ((1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) -
          postDeltaMatrix ν S X y * (postGammaMatrix ν S X y)⁻¹ *
            (postDeltaMatrix ν S X y)ᵀ)).prod
      (truncatedNormalMeasure 0 (postGammaMatrix ν S X y) (nonnegOrthant (Fin m × Fin n)))).map
      (Function.uncurry (algo1SampleMap ν S X y)) =
    sunMeasure 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y) := by
  have hfun : Function.uncurry (algo1SampleMap ν S X y) =
      Function.uncurry (sunAdditiveMap 0 (mnpPriorCov m p ν)
        (postDeltaMatrix ν S X y) (postGammaMatrix ν S X y)) := by
    ext ⟨v₀, v₁⟩ ij
    exact congrArg (fun v ↦ v ij) (algo1SampleMap_eq_sunAdditiveMap hν S X y v₀ v₁)
  rw [hfun, ← corrMatrix_mnpPriorCov (m := m) (p := p) hν, ← orthantAbove_zero]
  exact map_sunAdditiveMap_prod_eq_sunMeasure 0 (mnpPriorCov_posDef hν.ne')
    (postDeltaMatrix ν S X y) 0 (postGammaMatrix_posDef ν hS X y)
    (by rw [corrMatrix_mnpPriorCov hν]; exact postV0Cov_posDef hν hS X y)

/-- The SUN posterior measure of Theorem 1 is a probability measure (`main.tex:294–302`). -/
theorem isProbabilityMeasure_sunPosteriorMeasure {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    IsProbabilityMeasure
      (sunMeasure 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y)) :=
  isProbabilityMeasure_sunMeasure 0 (mnpPriorCov_posDef hν.ne')
    (postDeltaMatrix ν S X y) 0 (postGammaMatrix_posDef ν hS X y)
    (by rw [corrMatrix_mnpPriorCov hν]; exact postV0Cov_posDef hν hS X y)

/-- **Marginal Likelihood / Bayes Normalizing Constant Identity** (`main.tex:294–302`):
$\int_{\mathbb{R}^{p(L-1)}} p(\boldsymbol{\beta})\, p(\mathbf{y} \mid \boldsymbol{\beta},
\mathbf{X})\, d\boldsymbol{\beta} = \Phi_{n(L-1)}(\boldsymbol{0};
\nu^2 \bar{\mathbf{X}} \bar{\mathbf{X}}^\intercal + \boldsymbol{\Lambda})$. -/
theorem integral_mnpPrior_mul_mnpLikelihood {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    ∫ β, mnpPriorPDFReal m p ν β * mnpLikelihood S X y β =
      mvNormalZeroCDF (mnpMarginalCov ν S X y) 0 := by
  have hZ : 0 < mvNormalZeroCDF (mnpMarginalCov ν S X y) 0 :=
    mvNormalZeroCDF_pos (mnpMarginalCov_posDef ν hS X y) 0
  have hone : ∫ β, sunPDFReal 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0
      (postGammaMatrix ν S X y) β = 1 :=
    integral_sunPDFReal_eq_one 0 (mnpPriorCov_posDef hν.ne')
      (postDeltaMatrix ν S X y) 0 (postGammaMatrix_posDef ν hS X y)
      (by rw [corrMatrix_mnpPriorCov hν]; exact postV0Cov_posDef hν hS X y)
  simp_rw [theorem_1_sunPosteriorPDFReal hν hS X y] at hone
  rw [integral_div] at hone
  exact (div_eq_one_iff_eq hZ.ne').mp hone

/-- **Exact Bayes' Theorem Statement of Theorem 1** (`\label{teo1}`, `main.tex:294–302`):
the SUN density equals the exact normalized Bayes posterior density
$p(\boldsymbol{\beta}) p(\mathbf{y} \mid \boldsymbol{\beta}, \mathbf{X}) /
\int p(\boldsymbol{\beta}') p(\mathbf{y} \mid \boldsymbol{\beta}', \mathbf{X})\,
d\boldsymbol{\beta}'$. -/
theorem theorem_1_sunPosteriorPDFReal_eq_bayes {n m p : ℕ} {ν : ℝ} (hν : 0 < ν)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    sunPDFReal 0 (mnpPriorCov m p ν) (postDeltaMatrix ν S X y) 0 (postGammaMatrix ν S X y) β =
      (mnpPriorPDFReal m p ν β * mnpLikelihood S X y β) /
        ∫ β', mnpPriorPDFReal m p ν β' * mnpLikelihood S X y β' := by
  rw [integral_mnpPrior_mul_mnpLikelihood hν hS X y,
    theorem_1_sunPosteriorPDFReal hν hS X y β]

end Papers.arxiv_2206_00720
