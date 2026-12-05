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

public import Papers.arxiv_2206_00720.VariationalDual

/-!
# Section 3 (Part 2): Block Woodbury Decomposition, Mean-Field Optimality & CAVI Algorithm 2

This module formalizes the CAVI derivation and Algorithm 2 (`main.tex:348–406`) of Fasano, Rebaudo,
and Anceschi (`arXiv:2206.00720v1`):
1. **Observation-unit block extraction & positive definiteness of $\boldsymbol{\Sigma}_i^*$**
   (`main.tex:365, 391–404`): `unitBlock`, `unitBlock_stackedCovMatrix_inv_self`,
   `unitBlock_stackedCovMatrix_inv_ne`, `sub_woodburyHMatrix_posDef`, `caviBlockPrecision`,
   `caviBlockCov`, `caviBlockPrecision_posDef`, and `caviBlockCov_posDef`.
2. **Full conditional truncated normal density & mean-field KL optimality** (`main.tex:348–352,
   392–405`): `unitVec`, `insertUnitVec`, `caviCrossPredictor`, `caviBlockMean`,
   `caviOptimalFactorPDFReal`, `caviOptimalFactorMeasure`,
   `isProbabilityMeasure_caviOptimalFactorMeasure`, `quadForm_sub_woodburyHMatrix_decomp`,
   `caviBlock_complete_square`, `caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal`,
   `fullCond_dualMarginalZPosterior_eq`, `meanField_logKernel_expectation_eq`, and
   `cavi_coord_kl_optimality`.
3. **Algorithm 2 (`\label{algo2}`) Gauss–Seidel CAVI updates & fixed-point characterization**
   (`main.tex:359–388`): `truncatedNormalMean`, `caviCoordUpdate`, `caviSweep`, `caviIter`,
   `caviSweep_gaussSeidel_coord`, `caviCoordUpdate_fixedPoint_iff`,
   `caviSweep_eq_self_of_fixedPoint`, `algo2OutputPDFReal`, and `isPFMBDensity_algo2OutputPDFReal`.
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability InformationTheory
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

variable {n m p : ℕ}

/-! ### 1. Observation-Unit Block Extraction & Positive Definiteness of $\boldsymbol{\Sigma}_i^*$ -/

/-- The $(L-1) \times (L-1)$ $(i, j)$-block $\mathbf{M}_{[i, j]}$ of a partitioned
$n(L-1) \times n(L-1)$ matrix $\mathbf{M}$ (`main.tex:365, 373, 396`). -/
def unitBlock (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  M.submatrix (fun r ↦ (r, i)) (fun s ↦ (s, j))

theorem unitBlock_def (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    unitBlock M i j = M.submatrix (fun r ↦ (r, i)) (fun s ↦ (s, j)) := by rfl

@[simp] theorem unitBlock_apply (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (i j : Fin n) (r s : Fin m) : unitBlock M i j r s = M (r, i) (s, j) := by rfl

/-- The diagonal $(i, i)$-block of $\mathbf{M}$ coincides with `Matrix.blockDiag M i`. -/
theorem unitBlock_self_eq_blockDiag (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i : Fin n) :
    unitBlock M i i = Matrix.blockDiag M i := by rfl

@[simp] theorem unitBlock_add (M N : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    unitBlock (M + N) i j = unitBlock M i j + unitBlock N i j := by rfl

@[simp] theorem unitBlock_sub (M N : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    unitBlock (M - N) i j = unitBlock M i j - unitBlock N i j := by rfl

@[simp] theorem unitBlock_neg (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    unitBlock (-M) i j = -unitBlock M i j := by rfl

@[simp] theorem unitBlock_smul (c : ℝ) (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (i j : Fin n) : unitBlock (c • M) i j = c • unitBlock M i j := by rfl

@[simp] theorem unitBlock_transpose (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i j : Fin n) :
    (unitBlock M i j)ᵀ = unitBlock Mᵀ j i := by rfl

/-- Every principal diagonal block $\mathbf{M}_{[i, i]}$ of a positive-definite matrix $\mathbf{M}$
is positive definite. -/
theorem unitBlock_posDef {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ}
    (hM : M.PosDef) (i : Fin n) : (unitBlock M i i).PosDef :=
  hM.submatrix fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- The $(i, i)$ diagonal block of $\boldsymbol{\Lambda}^{-1}$ is
$\boldsymbol{\Lambda}_{[i,i]}^{-1}$ (`main.tex:365, 396`). -/
@[simp] theorem unitBlock_stackedCovMatrix_inv_self
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) (i : Fin n) :
    unitBlock (stackedCovMatrix S y)⁻¹ i i = (obsBlockCov S (y i))⁻¹ := by
  ext r s; simp [stackedCovMatrix_inv hS y]

/-- For $i \neq j$, the $(i, j)$ off-diagonal block of $\boldsymbol{\Lambda}^{-1}$ vanishes
(`main.tex:356, 396`). -/
theorem unitBlock_stackedCovMatrix_inv_ne
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) {i j : Fin n} (hij : i ≠ j) :
    unitBlock (stackedCovMatrix S y)⁻¹ i j = 0 := by
  ext r s; simp [stackedCovMatrix_inv hS y, Matrix.blockDiagonal_apply, hij]

/-- Positive definiteness of $\boldsymbol{\Lambda}^{-1} - \mathbf{H}$ (`main.tex:391`). -/
theorem sub_woodburyHMatrix_posDef {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y).PosDef := by
  rw [← woodbury_mnpMarginalCov_inv hν hS X y]
  exact (mnpMarginalCov_posDef ν hS X y).inv

/-- Symmetry of $\boldsymbol{\Lambda}^{-1} - \mathbf{H}$. -/
theorem sub_woodburyHMatrix_isSymm {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y).IsSymm :=
  (sub_woodburyHMatrix_posDef hν hS X y).isHermitian

/-- Symmetry of the Woodbury matrix $\mathbf{H}$. -/
theorem woodburyHMatrix_isSymm {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    (woodburyHMatrix ν S X y).IsSymm := by
  have heq : woodburyHMatrix ν S X y =
      (stackedCovMatrix S y)⁻¹ - ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) := by abel
  rw [heq]
  exact (stackedCovMatrix_posDef hS y).inv.isHermitian.sub (sub_woodburyHMatrix_isSymm hν hS X y)

/-- Off-diagonal simplification (`main.tex:356, 396`): for $i \neq j$,
$(\boldsymbol{\Lambda}^{-1} - \mathbf{H})_{[i, j]} = -\mathbf{H}_{[i, j]}$. -/
theorem unitBlock_sub_woodburyHMatrix_ne (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    {i j : Fin n} (hij : i ≠ j) :
    unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) i j =
      -unitBlock (woodburyHMatrix ν S X y) i j := by
  rw [unitBlock_sub, unitBlock_stackedCovMatrix_inv_ne hS y hij, zero_sub]

section ModelParams
variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- The $i$-th CAVI precision block $\boldsymbol{\Lambda}_{[i,i]}^{-1} - \mathbf{H}_{[i,i]}$
(`main.tex:365, 396, 404`). -/
noncomputable def caviBlockPrecision (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  (obsBlockCov S (y i))⁻¹ - unitBlock (woodburyHMatrix ν S X y) i i

theorem caviBlockPrecision_def (i : Fin n) :
    caviBlockPrecision ν S X y i =
      (obsBlockCov S (y i))⁻¹ - unitBlock (woodburyHMatrix ν S X y) i i := by rfl

/-- The $i$-th CAVI covariance block
$\boldsymbol{\Sigma}_i^* = (\boldsymbol{\Lambda}_{[i,i]}^{-1} - \mathbf{H}_{[i,i]})^{-1}$
of Algorithm 2 Step [1] (`main.tex:365, 404`). -/
noncomputable def caviBlockCov (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  (caviBlockPrecision ν S X y i)⁻¹

theorem caviBlockCov_def (i : Fin n) :
    caviBlockCov ν S X y i = (caviBlockPrecision ν S X y i)⁻¹ := by rfl

end ModelParams

/-- `caviBlockPrecision` is the $(i, i)$ block of $\boldsymbol{\Lambda}^{-1} - \mathbf{H}$. -/
theorem caviBlockPrecision_eq_unitBlock (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) (i : Fin n) :
    caviBlockPrecision ν S X y i =
      unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) i i := by
  rw [caviBlockPrecision_def, unitBlock_sub, unitBlock_stackedCovMatrix_inv_self hS y i]

/-- Positive definiteness of $\boldsymbol{\Lambda}_{[i,i]}^{-1} - \mathbf{H}_{[i,i]}$
(`main.tex:365, 404`). -/
theorem caviBlockPrecision_posDef {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) (i : Fin n) :
    (caviBlockPrecision ν S X y i).PosDef := by
  rw [caviBlockPrecision_eq_unitBlock ν hS X y i]
  exact unitBlock_posDef (sub_woodburyHMatrix_posDef hν hS X y) i

/-- Positive definiteness of $\boldsymbol{\Sigma}_i^*$ (`main.tex:365, 404`). -/
theorem caviBlockCov_posDef {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) (i : Fin n) :
    (caviBlockCov ν S X y i).PosDef :=
  (caviBlockPrecision_posDef hν hS X y i).inv

/-- Inverse identity $(\boldsymbol{\Sigma}_i^*)^{-1} = \boldsymbol{\Lambda}_{[i,i]}^{-1} -
\mathbf{H}_{[i,i]}$. -/
theorem caviBlockCov_inv_eq_caviBlockPrecision {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) (i : Fin n) :
    (caviBlockCov ν S X y i)⁻¹ = caviBlockPrecision ν S X y i := by
  rw [caviBlockCov_def]
  exact nonsing_inv_nonsing_inv (caviBlockPrecision ν S X y i)
    ((isUnit_iff_isUnit_det _).mp (caviBlockPrecision_posDef hν hS X y i).isUnit)

/-! ### 2. Block Quadratic-Form Expansion, Full Conditional & Mean-Field Optimality -/

/-- Extraction of the $i$-th unit latent utility block $\bar{\mathbf{z}}_i \in \mathbb{R}^{L-1}$
from $\bar{\mathbf{z}} \in \mathbb{R}^{n(L-1)}$ (`main.tex:288, 396`). -/
noncomputable def unitVec (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun r ↦ z (r, i)

theorem unitVec_def (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) :
    unitVec z i = WithLp.toLp 2 fun r ↦ z (r, i) := by rfl

@[simp] theorem unitVec_apply (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) (r : Fin m) :
    unitVec z i r = z (r, i) := by rfl

/-- Replacing block $i$ of a block profile $\mathbf{z} : \mathrm{Fin}\ n \to \mathbb{R}^{L-1}$
by $\mathbf{w} \in \mathbb{R}^{L-1}$ and reassembling into $\mathbb{R}^{n(L-1)}$. -/
noncomputable def insertUnitVec (z : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m × Fin n) :=
  (stackedBlockMeasurableEquiv n m).symm (Function.update z i w)

theorem insertUnitVec_def (z : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) :
    insertUnitVec z i w = (stackedBlockMeasurableEquiv n m).symm (Function.update z i w) := by rfl

@[simp] theorem unitVec_insertUnitVec_self (z : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) :
    unitVec (insertUnitVec z i w) i = w := by
  ext r; simp [unitVec_apply, insertUnitVec_def, stackedBlockMeasurableEquiv_symm_apply]

theorem unitVec_insertUnitVec_ne (z : Fin n → EuclideanSpace ℝ (Fin m)) {i j : Fin n} (hji : j ≠ i)
    (w : EuclideanSpace ℝ (Fin m)) :
    unitVec (insertUnitVec z i w) j = z j := by
  ext r; simp [unitVec_apply, insertUnitVec_def, stackedBlockMeasurableEquiv_symm_apply, hji]

section CaviCarriers
variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- Cross-block predictor $\mathbf{H}_{[i, -i]} \bar{\mathbf{z}}_{-i} =
\sum_{j \neq i} \mathbf{H}_{[i, j]} \bar{\mathbf{z}}_j \in \mathbb{R}^{L-1}$
(`main.tex:373, 396, 402`). -/
noncomputable def caviCrossPredictor (i : Fin n)
    (z : Fin n → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2
    (∑ j ∈ Finset.univ.erase i, unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (z j).ofLp)

theorem caviCrossPredictor_def (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviCrossPredictor ν S X y i z =
      WithLp.toLp 2
        (∑ j ∈ Finset.univ.erase i, unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (z j).ofLp) := by
  rfl

/-- CAVI block mean parameter
$\boldsymbol{\mu}_i^* = \boldsymbol{\Sigma}_i^* \mathbf{H}_{[i, -i]} \mathbf{m}_{-i}$
(`main.tex:373, 404`). -/
noncomputable def caviBlockMean (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (caviBlockCov ν S X y i *ᵥ (caviCrossPredictor ν S X y i mVec).ofLp)

theorem caviBlockMean_def (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviBlockMean ν S X y i mVec =
      WithLp.toLp 2 (caviBlockCov ν S X y i *ᵥ (caviCrossPredictor ν S X y i mVec).ofLp) := by rfl

/-- The optimal mean-field factor density $q^*(\bar{\mathbf{z}}_i)$ (`main.tex:401–404`). -/
noncomputable def caviOptimalFactorPDFReal (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) : ℝ :=
  truncatedNormalPDFReal (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)
    (nonnegOrthant (Fin m)) z_i

theorem caviOptimalFactorPDFReal_def (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    caviOptimalFactorPDFReal ν S X y i mVec z_i =
      truncatedNormalPDFReal (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)
        (nonnegOrthant (Fin m)) z_i := by rfl

/-- The optimal mean-field factor measure
$q^*(\bar{\mathbf{z}}_i) = \mathrm{TN}_{L-1}(\boldsymbol{\mu}_i^*, \boldsymbol{\Sigma}_i^*;
[0, \infty)^{L-1})$ (`main.tex:375, 401–404`). -/
noncomputable def caviOptimalFactorMeasure (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) : Measure (EuclideanSpace ℝ (Fin m)) :=
  truncatedNormalMeasure (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)
    (nonnegOrthant (Fin m))

theorem caviOptimalFactorMeasure_def (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviOptimalFactorMeasure ν S X y i mVec =
      truncatedNormalMeasure (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)
        (nonnegOrthant (Fin m)) := by rfl

/-- Unnormalized exponential kernel of the $i$-th mean-field equation (`main.tex:401–403`). -/
noncomputable def caviBlockKernel (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp
    (-(1 / 2 : ℝ) * (z_i.ofLp ⬝ᵥ (caviBlockPrecision ν S X y i *ᵥ z_i.ofLp)) +
      z_i.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i mVec).ofLp)

theorem caviBlockKernel_def (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    caviBlockKernel ν S X y i mVec z_i =
      Real.exp
        (-(1 / 2 : ℝ) * (z_i.ofLp ⬝ᵥ (caviBlockPrecision ν S X y i *ᵥ z_i.ofLp)) +
          z_i.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i mVec).ofLp) := by rfl

end CaviCarriers

/-- Every CAVI optimal factor measure $q^*(\bar{\mathbf{z}}_i)$ is a probability measure
(`main.tex:375, 404`). -/
theorem isProbabilityMeasure_caviOptimalFactorMeasure {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mVec) := by
  rw [caviOptimalFactorMeasure_def]
  exact isProbabilityMeasure_truncatedNormalMeasure_nonnegOrthant _
    (caviBlockCov_posDef hν hS X y i)

/-- Partitioned double-sum expansion of $\bar{\mathbf{z}}^\intercal \mathbf{M} \bar{\mathbf{z}}$. -/
theorem dotProduct_mulVec_eq_sum_unitBlock
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) =
      ∑ j : Fin n, ∑ k : Fin n,
        (unitVec z j).ofLp ⬝ᵥ (unitBlock M j k *ᵥ (unitVec z k).ofLp) := by
  change ∑ ri : Fin m × Fin n, z ri * ∑ sk : Fin m × Fin n, M ri sk * z sk =
    ∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin m, z (r, j) * ∑ s : Fin m, M (r, j) (s, k) * z (s, k)
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ r : Fin m, z (r, j) * ∑ sk : Fin m × Fin n, M (r, j) sk * z sk
      = ∑ r : Fin m, z (r, j) * ∑ k : Fin n, ∑ s : Fin m, M (r, j) (s, k) * z (s, k) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Fintype.sum_prod_type_right]
    _ = ∑ r : Fin m, ∑ k : Fin n, z (r, j) * ∑ s : Fin m, M (r, j) (s, k) * z (s, k) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, ∑ r : Fin m, z (r, j) * ∑ s : Fin m, M (r, j) (s, k) * z (s, k) :=
        Finset.sum_comm

/-- Single-coordinate block decomposition of a symmetric quadratic form around unit $i$. -/
theorem symm_quadForm_unitBlock_decomp
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hM : M.IsSymm)
    (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) :
    z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) =
      (unitVec z i).ofLp ⬝ᵥ (unitBlock M i i *ᵥ (unitVec z i).ofLp) +
        2 * ((unitVec z i).ofLp ⬝ᵥ
          ∑ j ∈ Finset.univ.erase i, unitBlock M i j *ᵥ (unitVec z j).ofLp) +
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          (unitVec z j).ofLp ⬝ᵥ (unitBlock M j k *ᵥ (unitVec z k).ofLp) := by
  rw [dotProduct_mulVec_eq_sum_unitBlock M z, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcol : ∑ j ∈ Finset.univ.erase i,
        ∑ k : Fin n, (unitVec z j).ofLp ⬝ᵥ (unitBlock M j k *ᵥ (unitVec z k).ofLp) =
      (∑ j ∈ Finset.univ.erase i, (unitVec z j).ofLp ⬝ᵥ (unitBlock M j i *ᵥ (unitVec z i).ofLp)) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        (unitVec z j).ofLp ⬝ᵥ (unitBlock M j k *ᵥ (unitVec z k).ofLp) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hsymm_term : ∑ j ∈ Finset.univ.erase i,
        (unitVec z j).ofLp ⬝ᵥ (unitBlock M j i *ᵥ (unitVec z i).ofLp) =
      (unitVec z i).ofLp ⬝ᵥ ∑ j ∈ Finset.univ.erase i, unitBlock M i j *ᵥ (unitVec z j).ofLp := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htr : unitBlock M j i = (unitBlock M i j)ᵀ := by rw [unitBlock_transpose, hM.eq]
    rw [htr, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hcol, hsymm_term, dotProduct_sum]; ring

/-- **Block quadratic-form decomposition of the full conditional exponent** (`main.tex:394–397`). -/
theorem quadForm_sub_woodburyHMatrix_decomp {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin n) :
    -(1 / 2 : ℝ) *
        (z.ofLp ⬝ᵥ (((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) *ᵥ z.ofLp)) =
      -(1 / 2 : ℝ) *
          ((unitVec z i).ofLp ⬝ᵥ (caviBlockPrecision ν S X y i *ᵥ (unitVec z i).ofLp)) +
        (unitVec z i).ofLp ⬝ᵥ (caviCrossPredictor ν S X y i (unitVec z)).ofLp -
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
            (unitVec z j).ofLp ⬝ᵥ
              (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ
                (unitVec z k).ofLp) := by
  rw [symm_quadForm_unitBlock_decomp (sub_woodburyHMatrix_isSymm hν hS X y) z i,
    ← caviBlockPrecision_eq_unitBlock ν hS X y i]
  have hcross : ∑ j ∈ Finset.univ.erase i,
        unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) i j *ᵥ (unitVec z j).ofLp =
      -(caviCrossPredictor ν S X y i (unitVec z)).ofLp := by
    change ∑ j ∈ Finset.univ.erase i,
        unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) i j *ᵥ (unitVec z j).ofLp =
      -∑ j ∈ Finset.univ.erase i, unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (unitVec z j).ofLp
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [unitBlock_sub_woodburyHMatrix_ne ν hS X y (Finset.mem_erase.mp hj).1.symm, neg_mulVec]
  rw [hcross, dotProduct_neg]; ring

/-- **Completion of the square in $\bar{\mathbf{z}}_i$ for the CAVI mean-field update**
(`main.tex:396–404`). -/
theorem caviBlock_complete_square {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    -(1 / 2 : ℝ) * (z_i.ofLp ⬝ᵥ (caviBlockPrecision ν S X y i *ᵥ z_i.ofLp)) +
        z_i.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i mVec).ofLp =
      -(1 / 2 : ℝ) *
          ((z_i - caviBlockMean ν S X y i mVec).ofLp ⬝ᵥ
            ((caviBlockCov ν S X y i)⁻¹ *ᵥ (z_i - caviBlockMean ν S X y i mVec).ofLp)) +
        (1 / 2 : ℝ) *
          ((caviBlockMean ν S X y i mVec).ofLp ⬝ᵥ
            ((caviBlockCov ν S X y i)⁻¹ *ᵥ (caviBlockMean ν S X y i mVec).ofLp)) := by
  set P := caviBlockPrecision ν S X y i
  set h := (caviCrossPredictor ν S X y i mVec).ofLp
  set μ := caviBlockMean ν S X y i mVec
  have hP_pos : P.PosDef := caviBlockPrecision_posDef hν hS X y i
  have hP_symm : P.IsSymm := hP_pos.isHermitian
  have hPμ : P *ᵥ μ.ofLp = h := by
    change P *ᵥ (P⁻¹ *ᵥ h) = h
    rw [mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP_pos.isUnit), one_mulVec]
  have hμPz : μ.ofLp ⬝ᵥ (P *ᵥ z_i.ofLp) = z_i.ofLp ⬝ᵥ h := by
    calc μ.ofLp ⬝ᵥ (P *ᵥ z_i.ofLp)
        = (Pᵀ *ᵥ μ.ofLp) ⬝ᵥ z_i.ofLp := by rw [← dotProduct_transpose_mulVec, dotProduct_comm]
      _ = z_i.ofLp ⬝ᵥ h := by rw [hP_symm.eq, hPμ, dotProduct_comm]
  rw [caviBlockCov_inv_eq_caviBlockPrecision hν hS X y i]
  change -(1 / 2 : ℝ) * (z_i.ofLp ⬝ᵥ (P *ᵥ z_i.ofLp)) + z_i.ofLp ⬝ᵥ h =
    -(1 / 2 : ℝ) * ((z_i.ofLp - μ.ofLp) ⬝ᵥ (P *ᵥ (z_i.ofLp - μ.ofLp))) +
      (1 / 2 : ℝ) * (μ.ofLp ⬝ᵥ (P *ᵥ μ.ofLp))
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hPμ, hμPz]; ring

/-- Pointwise factorization of `caviBlockKernel` into a positive constant times
$\phi_{L-1}(\mathbf{z}_i - \boldsymbol{\mu}_i^*; \boldsymbol{\Sigma}_i^*)$ (`main.tex:401–404`). -/
theorem caviBlockKernel_eq_const_mul_multivariateGaussianPDFReal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    caviBlockKernel ν S X y i mVec z_i =
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * (caviBlockCov ν S X y i).det ^ ((1 : ℝ) / 2) *
        Real.exp
          ((1 / 2 : ℝ) *
            ((caviBlockMean ν S X y i mVec).ofLp ⬝ᵥ
              ((caviBlockCov ν S X y i)⁻¹ *ᵥ (caviBlockMean ν S X y i mVec).ofLp)))) *
        multivariateGaussianPDFReal (caviBlockMean ν S X y i mVec)
          (caviBlockCov ν S X y i) z_i := by
  set μ := caviBlockMean ν S X y i mVec
  set W := caviBlockCov ν S X y i
  rw [caviBlockKernel_def, caviBlock_complete_square hν hS X y i mVec z_i,
    Real.exp_add, multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hpow1 : (2 * Real.pi) ^ ((m : ℝ) / 2) * (2 * Real.pi) ^ (-(m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
  have hpow2 : W.det ^ ((1 : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (caviBlockCov_posDef hν hS X y i).det_pos, neg_div,
      add_neg_cancel, Real.rpow_zero]
  have hinner : ⟪z_i - μ, W⁻¹.toEuclideanLin (z_i - μ)⟫ =
      (z_i - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z_i - μ).ofLp) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    exact dotProduct_comm _ _
  have hexp : -(1 / 2 : ℝ) * ((z_i - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z_i - μ).ofLp)) =
      -((z_i - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z_i - μ).ofLp)) / 2 := by ring
  rw [hinner, hexp]
  calc Real.exp (-((z_i - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z_i - μ).ofLp)) / 2) *
        Real.exp (1 / 2 * (μ.ofLp ⬝ᵥ (W⁻¹ *ᵥ μ.ofLp)))
      = ((2 * Real.pi) ^ ((m : ℝ) / 2) * (2 * Real.pi) ^ (-(m : ℝ) / 2)) *
        (W.det ^ ((1 : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-((z_i - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z_i - μ).ofLp)) / 2) *
          Real.exp (1 / 2 * (μ.ofLp ⬝ᵥ (W⁻¹ *ᵥ μ.ofLp)))) := by rw [hpow1, hpow2, one_mul, one_mul]
    _ = _ := by ring

/-- Strict positivity of the normalizing integral of `caviBlockKernel` over $[0, \infty)^{L-1}$. -/
theorem setIntegral_nonnegOrthant_caviBlockKernel_pos {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    0 < ∫ w in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec w := by
  set μ := caviBlockMean ν S X y i mVec
  set W := caviBlockCov ν S X y i
  set C := (2 * Real.pi) ^ ((m : ℝ) / 2) * W.det ^ ((1 : ℝ) / 2) *
    Real.exp ((1 / 2 : ℝ) * (μ.ofLp ⬝ᵥ (W⁻¹ *ᵥ μ.ofLp)))
  have hfun : caviBlockKernel ν S X y i mVec = fun w ↦ C * multivariateGaussianPDFReal μ W w :=
    funext fun w ↦ caviBlockKernel_eq_const_mul_multivariateGaussianPDFReal hν hS X y i mVec w
  have hC : 0 < C := by have hdet := (caviBlockCov_posDef hν hS X y i).det_pos; positivity
  rw [hfun, integral_const_mul]
  exact mul_pos hC (setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ
    (caviBlockCov_posDef hν hS X y i))

/-- **Normalization of the CAVI mean-field kernel over $[0, \infty)^{L-1}$**
(`main.tex:401–404`). -/
theorem caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    (nonnegOrthant (Fin m)).indicator
        (fun x ↦ caviBlockKernel ν S X y i mVec x /
          ∫ w in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec w)
        z_i =
      caviOptimalFactorPDFReal ν S X y i mVec z_i := by
  set μ := caviBlockMean ν S X y i mVec
  set W := caviBlockCov ν S X y i
  set C := (2 * Real.pi) ^ ((m : ℝ) / 2) * W.det ^ ((1 : ℝ) / 2) *
    Real.exp ((1 / 2 : ℝ) * (μ.ofLp ⬝ᵥ (W⁻¹ *ᵥ μ.ofLp)))
  rw [caviOptimalFactorPDFReal_def, truncatedNormalPDFReal_def]
  congr 1; ext x
  have hfun : caviBlockKernel ν S X y i mVec = fun w ↦ C * multivariateGaussianPDFReal μ W w :=
    funext fun w ↦ caviBlockKernel_eq_const_mul_multivariateGaussianPDFReal hν hS X y i mVec w
  have hC_pos : 0 < C := by
    have hdet : 0 < W.det := (caviBlockCov_posDef hν hS X y i).det_pos
    positivity
  rw [hfun, MeasureTheory.integral_const_mul, mul_div_mul_left _ _ hC_pos.ne']

/-- **Exact Full Conditional Truncated Normal Density (`main.tex:392–398`)**:
given $\bar{\mathbf{z}}_{-i} \ge \boldsymbol{0}$, the normalized conditional density
$p(\bar{\mathbf{z}}_i \mid \bar{\mathbf{z}}_{-i}, \bar{\mathbf{y}})$ equals
$\mathrm{TN}_{L-1}(\boldsymbol{\Sigma}_i^* \mathbf{H}_{[i, -i]} \bar{\mathbf{z}}_{-i},
\boldsymbol{\Sigma}_i^*; [0, \infty)^{L-1})$. -/
theorem fullCond_dualMarginalZPosterior_eq {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (hz : ∀ j ≠ i, z j ∈ nonnegOrthant (Fin m)) (z_i : EuclideanSpace ℝ (Fin m)) :
    dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec z i z_i) /
        (∫ w, dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec z i w)) =
      caviOptimalFactorPDFReal ν S X y i z z_i := by
  set M := mnpMarginalCov ν S X y
  have hM : M.PosDef := mnpMarginalCov_posDef ν hS X y
  have hZ : 0 < ∫ x in nonnegOrthant (Fin m × Fin n), multivariateGaussianPDFReal 0 M x :=
    setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos 0 hM
  set restQuad := -(1 / 2 : ℝ) *
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      (z j).ofLp ⬝ᵥ (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ
        (z k).ofLp)
  set C₀ := (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) *
    M.det ^ (-(1 : ℝ) / 2) * Real.exp restQuad /
    (∫ x in nonnegOrthant (Fin m × Fin n), multivariateGaussianPDFReal 0 M x)
  have hC₀_pos : 0 < C₀ := by have hdet := hM.det_pos; positivity
  have hmem_iff : ∀ w : EuclideanSpace ℝ (Fin m),
      insertUnitVec z i w ∈ nonnegOrthant (Fin m × Fin n) ↔ w ∈ nonnegOrthant (Fin m) := by
    intro w
    constructor
    · intro h
      rw [mem_nonnegOrthant_iff]
      intro r
      have hr := (mem_nonnegOrthant_iff _).mp h (r, i)
      simpa [← unitVec_apply, unitVec_insertUnitVec_self] using hr
    · intro hw
      rw [mem_nonnegOrthant_iff]
      intro ⟨r, j⟩
      change 0 ≤ unitVec (insertUnitVec z i w) j r
      by_cases hji : j = i
      · subst hji; rw [unitVec_insertUnitVec_self]; exact (mem_nonnegOrthant_iff w).mp hw r
      · rw [unitVec_insertUnitVec_ne z hji]; exact (mem_nonnegOrthant_iff (z j)).mp (hz j hji) r
  have hfactor : ∀ w : EuclideanSpace ℝ (Fin m),
      dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec z i w) =
        C₀ * (nonnegOrthant (Fin m)).indicator (caviBlockKernel ν S X y i z) w := by
    intro w
    rw [dualMarginalZPosteriorPDFReal_apply, truncatedNormalPDFReal_def]
    by_cases hw : w ∈ nonnegOrthant (Fin m)
    · rw [Set.indicator_of_mem ((hmem_iff w).mpr hw), Set.indicator_of_mem hw,
        caviBlockKernel_def]
      have hnum : multivariateGaussianPDFReal 0 M (insertUnitVec z i w) =
          (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) *
            M.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪insertUnitVec z i w, M⁻¹.toEuclideanLin (insertUnitVec z i w)⟫ / 2) := by
        rw [multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
      have hquad : -⟪insertUnitVec z i w, M⁻¹.toEuclideanLin (insertUnitVec z i w)⟫ / 2 =
          -(1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (caviBlockPrecision ν S X y i *ᵥ w.ofLp)) +
            w.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i z).ofLp + restQuad := by
        have hinner : ⟪insertUnitVec z i w, M⁻¹.toEuclideanLin (insertUnitVec z i w)⟫ =
            (insertUnitVec z i w).ofLp ⬝ᵥ (M⁻¹ *ᵥ (insertUnitVec z i w).ofLp) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
        have hdecomp := quadForm_sub_woodburyHMatrix_decomp hν hS X y (insertUnitVec z i w) i
        rw [hinner, woodbury_mnpMarginalCov_inv hν hS X y]
        have hcross_eq : caviCrossPredictor ν S X y i (unitVec (insertUnitVec z i w)) =
            caviCrossPredictor ν S X y i z := by
          rw [caviCrossPredictor_def, caviCrossPredictor_def]; congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [unitVec_insertUnitVec_ne z (Finset.mem_erase.mp hj).1 w]
        have hrest_eq : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
              (unitVec (insertUnitVec z i w) j).ofLp ⬝ᵥ
                (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ
                  (unitVec (insertUnitVec z i w) k).ofLp) =
            ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
              (z j).ofLp ⬝ᵥ
                (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ
                  (z k).ofLp) := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [unitVec_insertUnitVec_ne z (Finset.mem_erase.mp hj).1 w,
            unitVec_insertUnitVec_ne z (Finset.mem_erase.mp hk).1 w]
        rw [unitVec_insertUnitVec_self, hcross_eq, hrest_eq] at hdecomp
        dsimp only [restQuad]
        linarith [hdecomp]
      change multivariateGaussianPDFReal 0 M (insertUnitVec z i w) /
          (∫ x in nonnegOrthant (Fin m × Fin n), multivariateGaussianPDFReal 0 M x) = _
      rw [hnum, hquad, Real.exp_add]
      dsimp only [C₀]
      ring
    · rw [Set.indicator_of_notMem (mt (hmem_iff w).mp hw), Set.indicator_of_notMem hw, mul_zero]
  simp_rw [hfactor]
  rw [integral_const_mul, integral_indicator measurableSet_nonnegOrthant,
    mul_div_mul_left _ _ hC₀_pos.ne',
    ← caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal hν hS X y i z z_i]
  by_cases hz_i : z_i ∈ nonnegOrthant (Fin m)
  · simp [hz_i]
  · simp [hz_i]

/-- **Mean-Field Expectation Identity (`main.tex:351, 399–404`)**:
averaging the cross-block predictor $\mathbf{H}_{[i, -i]} \bar{\mathbf{z}}_{-i}$ under a
factorized probability measure $\bigotimes_{j=1}^n q_j$ yields $\mathbf{H}_{[i, -i]}
\mathbb{E}_{q_{-i}}[\bar{\mathbf{z}}_{-i}]$, so the expected log-kernel equals
$\log(\mathrm{caviBlockKernel}\ \nu\ S\ X\ y\ i\ \mathbf{m}\ \bar{\mathbf{z}}_i)$. -/
theorem meanField_logKernel_expectation_eq (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ j, IsProbabilityMeasure (qUnit j)]
    (hq_int : ∀ j, Integrable id (qUnit j))
    (z_i : EuclideanSpace ℝ (Fin m)) :
    ∫ w, Real.log (caviBlockKernel ν S X y i w z_i) ∂(Measure.pi qUnit) =
      Real.log (caviBlockKernel ν S X y i (fun j ↦ ∫ x, x ∂(qUnit j)) z_i) := by
  simp_rw [caviBlockKernel_def, Real.log_exp]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ∫ w, z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp)
          ∂(Measure.pi qUnit) =
        z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ
          (∫ x, x ∂(qUnit j)).ofLp) := by
    intro j _
    let φ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (innerSL ℝ z_i).comp ((unitBlock (woodburyHMatrix ν S X y) i j).toEuclideanLin
        |>.toContinuousLinearMap)
    have hφ : ∀ x : EuclideanSpace ℝ (Fin m),
        z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ x.ofLp) = φ x := by
      intro x
      change z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ x.ofLp) =
        ⟪z_i, (unitBlock (woodburyHMatrix ν S X y) i j).toEuclideanLin x⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    simp_rw [hφ]
    have hmp : MeasurePreserving (Function.eval j) (Measure.pi qUnit) (qUnit j) :=
      measurePreserving_eval qUnit j
    have hcomp : ∫ w, φ (Function.eval j w) ∂(Measure.pi qUnit) = ∫ x, φ x ∂(qUnit j) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
        φ.continuous.aestronglyMeasurable]
    change ∫ w, φ (Function.eval j w) ∂(Measure.pi qUnit) = _
    rw [hcomp]
    exact φ.integral_comp_id_comm (hq_int j)
  have hsum_int : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp))
        (Measure.pi qUnit) := by
    intro j _
    let φ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (innerSL ℝ z_i).comp ((unitBlock (woodburyHMatrix ν S X y) i j).toEuclideanLin
        |>.toContinuousLinearMap)
    have hφ : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp)) =
        fun w ↦ φ (Function.eval j w) := by
      ext w
      change z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp) =
        ⟪z_i, (unitBlock (woodburyHMatrix ν S X y) i j).toEuclideanLin (w j)⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hφ]
    exact (measurePreserving_eval qUnit j).integrable_comp_of_integrable
      (φ.integrable_comp (hq_int j))
  have hcross_eq : ∀ w : Fin n → EuclideanSpace ℝ (Fin m),
      z_i.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i w).ofLp =
        ∑ j ∈ Finset.univ.erase i,
          z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp) := fun w ↦ by
    rw [caviCrossPredictor_def]
    exact dotProduct_sum z_i.ofLp (Finset.univ.erase i) _
  have hsum_int_all : ∀ s : Finset (Fin n), (∀ j ∈ s, j ∈ Finset.univ.erase i) →
      Integrable (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ s, z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp))
        (Measure.pi qUnit) ∧
      ∫ w, (∑ j ∈ s, z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp))
          ∂(Measure.pi qUnit) =
        ∑ j ∈ s, ∫ w, z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp)
          ∂(Measure.pi qUnit) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s ha ih =>
      intro hs
      have ha' := hs a (Finset.mem_cons_self a s)
      have hs' : ∀ j ∈ s, j ∈ Finset.univ.erase i := fun j hj ↦ hs j (Finset.mem_cons_of_mem hj)
      obtain ⟨hint_s, heq_s⟩ := ih hs'
      have hfun : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
            ∑ j ∈ Finset.cons a s ha,
              z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp)) =
          fun w ↦ z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i a *ᵥ (w a).ofLp) +
            ∑ j ∈ s, z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp) := by
        ext w; exact Finset.sum_cons ha
      rw [hfun]
      refine ⟨(hsum_int a ha').add hint_s, ?_⟩
      rw [integral_add (hsum_int a ha') hint_s, heq_s, Finset.sum_cons ha]
  obtain ⟨hsum_int', hsum_eq⟩ := hsum_int_all (Finset.univ.erase i) (fun _ hj ↦ hj)
  simp_rw [hcross_eq]
  rw [integral_add (integrable_const _) hsum_int', integral_const, probReal_univ, one_smul, hsum_eq]
  congr 1
  exact Finset.sum_congr rfl hterm

/-- **Coordinate-Wise Mean-Field KL Optimality (`main.tex:346–352, 400–405`)**:
for any probability density $q_i$ supported on $[0, \infty)^{L-1}$ and fixed off-$i$ means
$\mathbf{m}_{-i}$, the coordinate-$i$ variational objective
$\int q_i(\bar{\mathbf{z}}_i)\bigl(\log q_i(\bar{\mathbf{z}}_i) -
\log(\mathrm{caviBlockKernel}(\bar{\mathbf{z}}_i))\bigr)\, d\bar{\mathbf{z}}_i$
equals $\mathrm{KL}(q_i \,\|\, q_i^*) - \log Z_i$, and is globally minimized at
$q_i^* = \mathrm{TN}_{L-1}(\boldsymbol{\mu}_i^*, \boldsymbol{\Sigma}_i^*; [0, \infty)^{L-1})$. -/
theorem cavi_coord_kl_optimality {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m))
    (q_i : EuclideanSpace ℝ (Fin m) → ℝ)
    (hq_nn : ∀ z, 0 ≤ q_i z)
    (hq_supp : ∀ z, z ∉ nonnegOrthant (Fin m) → q_i z = 0)
    (hq_int : Integrable q_i volume) (hq_one : ∫ z, q_i z = 1)
    (hkl_int : Integrable (fun z ↦ q_i z *
      Real.log (q_i z / caviOptimalFactorPDFReal ν S X y i mVec z)) volume) :
    ∫ z, q_i z * Real.log (q_i z / caviBlockKernel ν S X y i mVec z) =
      densityKLReal volume q_i (caviOptimalFactorPDFReal ν S X y i mVec) -
        Real.log (∫ w in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec w) ∧
    -(Real.log (∫ w in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec w)) ≤
      ∫ z, q_i z * Real.log (q_i z / caviBlockKernel ν S X y i mVec z) := by
  set Z := ∫ w in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec w
  have hZ : 0 < Z := setIntegral_nonnegOrthant_caviBlockKernel_pos hν hS X y i mVec
  have hpt : ∀ z, q_i z * Real.log (q_i z / caviBlockKernel ν S X y i mVec z) =
      q_i z * Real.log (q_i z / caviOptimalFactorPDFReal ν S X y i mVec z) -
        q_i z * Real.log Z := by
    intro z
    by_cases hqz : q_i z = 0
    · simp [hqz]
    · have hz_mem : z ∈ nonnegOrthant (Fin m) := by
        by_contra hnot; exact hqz (hq_supp z hnot)
      have hker_pos : 0 < caviBlockKernel ν S X y i mVec z := by
        rw [caviBlockKernel_def]; exact Real.exp_pos _
      have hopt : caviOptimalFactorPDFReal ν S X y i mVec z =
          caviBlockKernel ν S X y i mVec z / Z := by
        rw [← caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal hν hS X y i mVec z,
          Set.indicator_of_mem hz_mem]
      rw [hopt, div_div_eq_mul_div, mul_comm (q_i z) Z, mul_div_assoc,
        Real.log_mul hZ.ne' (div_ne_zero hqz hker_pos.ne')]
      ring
  have hdecomp : ∫ z, q_i z * Real.log (q_i z / caviBlockKernel ν S X y i mVec z) =
      densityKLReal volume q_i (caviOptimalFactorPDFReal ν S X y i mVec) - Real.log Z := by
    simp_rw [hpt]
    rw [integral_sub hkl_int (hq_int.mul_const (Real.log Z)), integral_mul_const, hq_one, one_mul,
      densityKLReal_def]
  refine ⟨hdecomp, ?_⟩
  have hopt_nn : ∀ z, 0 ≤ caviOptimalFactorPDFReal ν S X y i mVec z := fun z ↦ by
    rw [← caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal hν hS X y i mVec z]
    refine Set.indicator_nonneg (fun x _ ↦ div_nonneg ?_ hZ.le) z
    rw [caviBlockKernel_def]; exact (Real.exp_pos _).le
  have hopt_abs : ∀ z, q_i z ≠ 0 → caviOptimalFactorPDFReal ν S X y i mVec z ≠ 0 := by
    intro z hqz
    have hz_mem : z ∈ nonnegOrthant (Fin m) := by
      by_contra hnot; exact hqz (hq_supp z hnot)
    rw [← caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal hν hS X y i mVec z,
      Set.indicator_of_mem hz_mem]
    refine div_ne_zero ?_ hZ.ne'
    rw [caviBlockKernel_def]; exact (Real.exp_pos _).ne'
  have hopt_int : Integrable (caviOptimalFactorPDFReal ν S X y i mVec) volume := by
    have hfun : caviOptimalFactorPDFReal ν S X y i mVec =
        (nonnegOrthant (Fin m)).indicator (fun x ↦
          multivariateGaussianPDFReal (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i) x /
            ∫ w in nonnegOrthant (Fin m), multivariateGaussianPDFReal
              (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i) w) :=
      funext fun z ↦ by rw [caviOptimalFactorPDFReal_def, truncatedNormalPDFReal_def]
    rw [hfun]
    exact ((integrable_multivariateGaussianPDFReal _ (caviBlockCov_posDef hν hS X y i)).div_const _)
      |>.indicator measurableSet_nonnegOrthant
  have hopt_one : ∫ z, caviOptimalFactorPDFReal ν S X y i mVec z = 1 :=
    integral_truncatedNormalPDFReal_nonnegOrthant_eq_one _ (caviBlockCov_posDef hν hS X y i)
  have hkl_nn := densityKLReal_nonneg volume q_i (caviOptimalFactorPDFReal ν S X y i mVec)
    hq_nn hopt_nn hopt_abs hq_int hopt_int hq_one hopt_one hkl_int
  linarith

/-- **Kullback–Leibler divergence uniqueness of the CAVI factor measure**
(`main.tex:346–352, 404`). -/
theorem klDiv_caviOptimalFactorMeasure_eq_zero_iff {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m))
    (q_i : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure q_i] :
    klDiv q_i (caviOptimalFactorMeasure ν S X y i mVec) = 0 ↔
      q_i = caviOptimalFactorMeasure ν S X y i mVec := by
  have : IsProbabilityMeasure (caviOptimalFactorMeasure ν S X y i mVec) :=
    isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mVec
  exact klDiv_eq_zero_iff

/-! ### 3. Algorithm 2 (CAVI Algorithm, `\label{algo2}`) & Fixed-Point Stationarity -/

/-- First moment $\mathbb{E}[\bar{\mathbf{z}}_i]$ of $\mathrm{TN}_{L-1}(\boldsymbol{\mu},
\mathbf{W}; [0, \infty)^{L-1})$ (`main.tex:375`). -/
noncomputable def truncatedNormalMean
    (μ : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∫ z, z ∂(truncatedNormalMeasure μ W (nonnegOrthant (Fin m)))

theorem truncatedNormalMean_def (μ : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    truncatedNormalMean μ W = ∫ z, z ∂(truncatedNormalMeasure μ W (nonnegOrthant (Fin m))) := by rfl

section Algo2
variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- Single-coordinate Gauss–Seidel CAVI update of Algorithm 2 Steps [2.1]–[2.2]
(`main.tex:371–376`). -/
noncomputable def caviCoordUpdate (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) : Fin n → EuclideanSpace ℝ (Fin m) :=
  Function.update mVec i
    (truncatedNormalMean (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i))

theorem caviCoordUpdate_def (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviCoordUpdate ν S X y i mVec =
      Function.update mVec i
        (truncatedNormalMean (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)) := by rfl

@[simp] theorem caviCoordUpdate_self (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviCoordUpdate ν S X y i mVec i =
      truncatedNormalMean (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i) := by
  simp [caviCoordUpdate]

theorem caviCoordUpdate_ne {i j : Fin n} (hji : j ≠ i)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviCoordUpdate ν S X y i mVec j = mVec j := by simp [caviCoordUpdate, hji]

/-- `caviCrossPredictor` depends only on the off-$i$ coordinates $\mathbf{m}_{-i}$
(`main.tex:373`). -/
theorem caviCrossPredictor_congr_ne (i : Fin n) {mVec₁ mVec₂ : Fin n → EuclideanSpace ℝ (Fin m)}
    (h : ∀ j ≠ i, mVec₁ j = mVec₂ j) :
    caviCrossPredictor ν S X y i mVec₁ = caviCrossPredictor ν S X y i mVec₂ := by
  rw [caviCrossPredictor_def, caviCrossPredictor_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_erase.mp hj).1]

/-- Updating coordinate $i$ leaves $\boldsymbol{\mu}_i^*$ invariant. -/
@[simp] theorem caviBlockMean_caviCoordUpdate_self (i : Fin n)
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviBlockMean ν S X y i (caviCoordUpdate ν S X y i mVec) = caviBlockMean ν S X y i mVec := by
  rw [caviBlockMean_def, caviBlockMean_def,
    caviCrossPredictor_congr_ne ν S X y i fun j hj ↦ caviCoordUpdate_ne ν S X y hj mVec]

/-- Idempotence of the single-coordinate CAVI update `caviCoordUpdate`. -/
@[simp] theorem caviCoordUpdate_idem (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviCoordUpdate ν S X y i (caviCoordUpdate ν S X y i mVec) =
      caviCoordUpdate ν S X y i mVec := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [caviCoordUpdate_ne ν S X y hji]

/-- A full Gauss–Seidel sweep of Algorithm 2 Step [2] over units $i = 1, \ldots, n$
(`main.tex:371–376`). -/
noncomputable def caviSweep
    (mVec : Fin n → EuclideanSpace ℝ (Fin m)) : Fin n → EuclideanSpace ℝ (Fin m) :=
  (List.finRange n).foldl (fun acc i ↦ caviCoordUpdate ν S X y i acc) mVec

theorem caviSweep_def (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviSweep ν S X y mVec =
      (List.finRange n).foldl (fun acc i ↦ caviCoordUpdate ν S X y i acc) mVec := by rfl

/-- Exact Gauss–Seidel ordering of Algorithm 2 Step [2.1] (`main.tex:373`):
after updating coordinates $0, \ldots, i-1$, the $i$-th coordinate update evaluates
$\boldsymbol{\mu}_i^{(t)} = \boldsymbol{\Sigma}_i^* \mathbf{H}_{[i, -i]} (\mathbf{m}_1^{(t)},
\ldots, \mathbf{m}_{i-1}^{(t)}, \mathbf{m}_{i+1}^{(t-1)}, \ldots, \mathbf{m}_n^{(t-1)})$. -/
theorem caviSweep_gaussSeidel_coord (mVec : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    caviSweep ν S X y mVec i =
      truncatedNormalMean
        (caviBlockMean ν S X y i (fun j ↦ if j < i then caviSweep ν S X y mVec j else mVec j))
        (caviBlockCov ν S X y i) := by
  have hfold_ne : ∀ (L : List (Fin n)) (s : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin n),
      j ∉ L → L.foldl (fun acc k ↦ caviCoordUpdate ν S X y k acc) s j = s j := by
    intro L; induction L with
    | nil => intro _ _ _; rfl
    | cons k tl ih =>
      intro s j hj
      rw [List.foldl_cons, ih _ j (fun h ↦ hj (List.mem_cons_of_mem k h)),
        caviCoordUpdate_ne ν S X y (fun h ↦ hj (by rw [h]; exact List.mem_cons_self))]
  have hsplit : List.finRange n =
      (List.finRange n).take i.val ++ i :: (List.finRange n).drop (i.val + 1) := by
    have hi_lt : i.val < (List.finRange n).length := by simp
    have hdrop := List.drop_eq_getElem_cons hi_lt
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hdrop
    rw [← hdrop, List.take_append_drop]
  set pref := (List.finRange n).take i.val
  set suff := (List.finRange n).drop (i.val + 1)
  set mid := pref.foldl (fun acc k ↦ caviCoordUpdate ν S X y k acc) mVec
  have hi_not_suff : i ∉ suff := by
    intro hi
    rw [List.mem_iff_getElem] at hi
    obtain ⟨t, ht, hval⟩ := hi
    simp only [suff, List.getElem_drop, List.getElem_finRange] at hval
    have hlt : i.val + 1 + t = i.val := congrArg Fin.val hval
    omega
  have hsweep_eq : caviSweep ν S X y mVec =
      suff.foldl (fun acc k ↦ caviCoordUpdate ν S X y k acc) (caviCoordUpdate ν S X y i mid) := by
    rw [caviSweep_def, hsplit, List.foldl_append, List.foldl_cons]
  rw [hsweep_eq, hfold_ne suff _ i hi_not_suff, caviCoordUpdate_self]
  congr 1
  rw [caviBlockMean_def, caviBlockMean_def]
  congr 1; congr 1
  refine congrArg WithLp.ofLp (caviCrossPredictor_congr_ne ν S X y i fun j hji ↦ ?_)
  by_cases hlt : j < i
  · simp only [hlt, ↓reduceIte]
    have hj_not_suff : j ∉ suff := by
      intro hj
      rw [List.mem_iff_getElem] at hj
      obtain ⟨t, ht, hval⟩ := hj
      simp only [suff, List.getElem_drop, List.getElem_finRange] at hval
      have h1 : i.val + 1 + t = j.val := congrArg Fin.val hval
      have h2 : j.val < i.val := hlt
      omega
    rw [hfold_ne suff _ j hj_not_suff, caviCoordUpdate_ne ν S X y hji]
  · simp only [hlt, ↓reduceIte]
    have hj_not_pref : j ∉ pref := by
      intro hj
      rw [List.mem_iff_getElem] at hj
      obtain ⟨t, ht, hval⟩ := hj
      simp only [pref, List.getElem_take, List.getElem_finRange] at hval
      have h1 : t = j.val := congrArg Fin.val hval
      have h2 : t < i.val := by
        simp only [pref, List.length_take, List.length_finRange] at ht; omega
      exact hlt (show j.val < i.val by omega)
    exact hfold_ne pref mVec j hj_not_pref

/-- The $t$-th outer iteration of Algorithm 2 (`main.tex:368–379`). -/
noncomputable def caviIter (t : ℕ)
    (mVec₀ : Fin n → EuclideanSpace ℝ (Fin m)) : Fin n → EuclideanSpace ℝ (Fin m) :=
  (caviSweep ν S X y)^[t] mVec₀

theorem caviIter_def (t : ℕ) (mVec₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviIter ν S X y t mVec₀ = (caviSweep ν S X y)^[t] mVec₀ := by rfl

@[simp] theorem caviIter_zero (mVec₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviIter ν S X y 0 mVec₀ = mVec₀ := by rfl

theorem caviIter_succ (t : ℕ) (mVec₀ : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviIter ν S X y (t + 1) mVec₀ = caviSweep ν S X y (caviIter ν S X y t mVec₀) :=
  Function.iterate_succ_apply' (caviSweep ν S X y) t mVec₀

/-- **Mean-field fixed-point characterization of Algorithm 2**
(`main.tex:351, 371–376, 401–404`). -/
theorem caviCoordUpdate_fixedPoint_iff (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    (∀ i : Fin n, caviCoordUpdate ν S X y i mStar = mStar) ↔
      ∀ i : Fin n,
        mStar i = truncatedNormalMean (caviBlockMean ν S X y i mStar) (caviBlockCov ν S X y i) := by
  constructor
  · intro h i; simpa [caviCoordUpdate_self] using (congrFun (h i) i).symm
  · intro h i; ext j
    by_cases hji : j = i
    · subst hji; simp [h j]
    · simp [caviCoordUpdate_ne ν S X y hji]

/-- Any stationary mean-field profile $\mathbf{m}^*$ is a fixed point of `caviSweep`. -/
theorem caviSweep_eq_self_of_fixedPoint {mStar : Fin n → EuclideanSpace ℝ (Fin m)}
    (hfp : ∀ i : Fin n, caviCoordUpdate ν S X y i mStar = mStar) :
    caviSweep ν S X y mStar = mStar := by
  rw [caviSweep_def]
  have hlist : ∀ L : List (Fin n),
      L.foldl (fun acc i ↦ caviCoordUpdate ν S X y i acc) mStar = mStar := by
    intro L; induction L with
    | nil => rfl
    | cons i tl ih => simp only [List.foldl_cons, hfp i, ih]
  exact hlist (List.finRange n)

/-- The Algorithm 2 output joint variational density
$q^*(\boldsymbol{\beta}, \bar{\mathbf{z}}) = q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})
\prod_{i=1}^n q^*(\bar{\mathbf{z}}_i)$ (`main.tex:362, 381–386`). -/
noncomputable def algo2OutputPDFReal (mStar : Fin n → EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) β *
    ∏ i : Fin n, caviOptimalFactorPDFReal ν S X y i mStar (unitVec z i)

theorem algo2OutputPDFReal_def (mStar : Fin n → EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    algo2OutputPDFReal ν S X y mStar β z =
      multivariateGaussianPDFReal (condBetaMean ν S X y z) (condBetaCov ν S X y) β *
        ∏ i : Fin n, caviOptimalFactorPDFReal ν S X y i mStar (unitVec z i) := by rfl

/-- The Algorithm 2 output density belongs to the PFM-B variational family
$\mathcal{Q}_{\mathrm{PFM-B}}$ (`main.tex:336, 386`). -/
theorem isPFMBDensity_algo2OutputPDFReal (mStar : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsPFMBDensity (algo2OutputPDFReal ν S X y mStar) := by
  rw [isPFMBDensity_iff]
  exact ⟨optimalCondBetaPDFReal ν S X y, fun i ↦ caviOptimalFactorPDFReal ν S X y i mStar,
    fun β z ↦ by rw [algo2OutputPDFReal_def, optimalCondBetaPDFReal_def]; rfl⟩

end Algo2

end Papers.arxiv_2206_00720
