module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v1), https://arxiv.org/abs/2210.09044v1, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09044.PriorCovariance

/-!
# Prior Discrepancy Sampling and Algorithm 1

This module formalizes Section 5 ("Specifying the prior") and Algorithm 1
("Compute samples of the prior discrepancy") of `arXiv:2210.09044v1` under standard Lean axioms:

1. Partitioning `ω : ParamIdx ιm ιn → ℝ` into `omegaIntercept` (`ω₀`) and `omegaMatrix` (`Ω`),
   we prove `δ(z, (C⁻¹)ᵀ ω) = L^{-1/2} ω₀ + ζ⁻¹ L^{-1/2} Ω M_z^{1/2} (z - z̃)`.
2. Along `ẑ_k = z̃ + (k / K) • (z_r - z̃)` (`rayController`), evaluating `δ(ẑ_k, (C⁻¹)ᵀ ω)` scales
   the directional term linearly by `k / K`.
3. Defining `c = √((z_r - z̃)ᵀ M_z (z_r - z̃))` (`rayDistance`), under `ω ~ 𝓝(0, I_p)` the pair
   `(ω₀, Ω M_z^{1/2} (z_r - z̃))` has law `𝓝(0, diag(I_m, c² I_m))` and marginal `𝓝(0, c² I_m)`.
4. A single Algorithm 1 draw (`alg1RaySample`) has the exact same Gaussian law `𝓝(0, Σ_ray)` as
   evaluating the prior `𝓝(0, M_θ⁻¹)` along the ray (`truePriorRaySample`), and `S` outer-loop
   draws (`alg1MultiSample`) match `S` independent prior draws (`truePriorMultiSample`).

## Main declarations

* `Papers.arxiv_2210_09044.omegaIntercept`, `Papers.arxiv_2210_09044.omegaMatrix`,
  `Papers.arxiv_2210_09044.discrepancyEval_transpose_priorFactorInv_mulVec`.
* `Papers.arxiv_2210_09044.rayController`, `Papers.arxiv_2210_09044.rayController_last`,
  `Papers.arxiv_2210_09044.discrepancyEval_rayController_eq`.
* `Papers.arxiv_2210_09044.rayDistance`, `Papers.arxiv_2210_09044.sq_rayDistance`,
  `Papers.arxiv_2210_09044.map_omegaIntercept_omegaMatrix_sqrt_stdGaussian`,
  `Papers.arxiv_2210_09044.map_omegaMatrix_sqrt_stdGaussian`.
* `Papers.arxiv_2210_09044.alg1RaySample`, `Papers.arxiv_2210_09044.truePriorRaySample`,
  `Papers.arxiv_2210_09044.rayTrajectoryCovariance`,
  `Papers.arxiv_2210_09044.alg1RaySample_law_eq_map_priorFactorInv`,
  `Papers.arxiv_2210_09044.alg1RaySample_law_eq_prior_law`,
  `Papers.arxiv_2210_09044.alg1MultiSample`, `Papers.arxiv_2210_09044.truePriorMultiSample`,
  `Papers.arxiv_2210_09044.alg1MultiSample_law_eq`.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v1`): Section 5 & Algorithm 1,
  lines 439–475.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

section BlockPartitionAndDiscrepancySample

variable {ιm ιn : Type*}

/-- State-intercept component `ω₀ ∈ ℝ^m` extracted from `ω : ParamIdx ιm ιn → ℝ` via
`ω₀ i = ω (Sum.inl i)`. -/
def omegaIntercept (ω : ParamIdx ιm ιn → ℝ) : ιm → ℝ := fun i ↦ ω (Sum.inl i)

theorem omegaIntercept_def (ω : ParamIdx ιm ιn → ℝ) :
    omegaIntercept ω = fun i ↦ ω (Sum.inl i) := by rfl

@[simp] theorem omegaIntercept_apply (ω : ParamIdx ιm ιn → ℝ) (i : ιm) :
    omegaIntercept ω i = ω (Sum.inl i) := by rfl

@[simp] theorem omegaIntercept_zero : omegaIntercept (0 : ParamIdx ιm ιn → ℝ) = 0 := by rfl

/-- State-controller interaction matrix `Ω ∈ ℝ^{m × n}` extracted from `ω : ParamIdx ιm ιn → ℝ`
via `Ω i j = ω (Sum.inr (i, j))`. -/
def omegaMatrix (ω : ParamIdx ιm ιn → ℝ) : Matrix ιm ιn ℝ :=
  Matrix.of fun i j ↦ ω (Sum.inr (i, j))

theorem omegaMatrix_def (ω : ParamIdx ιm ιn → ℝ) :
    omegaMatrix ω = Matrix.of fun i j ↦ ω (Sum.inr (i, j)) := by rfl

@[simp] theorem omegaMatrix_apply (ω : ParamIdx ιm ιn → ℝ) (i : ιm) (j : ιn) :
    omegaMatrix ω i j = ω (Sum.inr (i, j)) := by rfl

@[simp] theorem omegaMatrix_zero : omegaMatrix (0 : ParamIdx ιm ιn → ℝ) = 0 := by ext i j; rfl

private theorem toEuclideanLin_ofLp {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x

private theorem transpose_inv_cfcSqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  rw [transpose_nonsing_inv, htr]

private theorem inv_cfcSqrt_mul_self_eq_sqrt [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef) : (CFC.sqrt M_z)⁻¹ * M_z = CFC.sqrt M_z := by
  have hMu : IsUnit (CFC.sqrt M_z) := hMz.isStrictlyPositive.isUnit_cfcSqrt M_z
  have hMM : (CFC.sqrt M_z)⁻¹ * CFC.sqrt M_z = 1 :=
    nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hMu)
  calc
    (CFC.sqrt M_z)⁻¹ * M_z = (CFC.sqrt M_z)⁻¹ * (CFC.sqrt M_z * CFC.sqrt M_z) := by
        rw [CFC.sqrt_mul_sqrt_self M_z hMz.posSemidef.nonneg]
    _ = ((CFC.sqrt M_z)⁻¹ * CFC.sqrt M_z) * CFC.sqrt M_z := (Matrix.mul_assoc _ _ _).symm
    _ = CFC.sqrt M_z := by rw [hMM, Matrix.one_mul]

private theorem kronRowVec_mulVec_inr [Fintype ιm] [Fintype ιn]
    (A : Matrix ιm ιm ℝ) (u : ιn → ℝ) (ω : ParamIdx ιm ιn → ℝ) :
    kronRowVec A u *ᵥ (ω ∘ Sum.inr) = A *ᵥ (omegaMatrix ω *ᵥ u) := by
  ext i
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronRowVec_apply, Function.comp_apply,
    omegaMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem kronecker_mulVec_inr [Fintype ιm] [Fintype ιn]
    (A : Matrix ιm ιm ℝ) (B : Matrix ιn ιn ℝ) (ω : ParamIdx ιm ιn → ℝ) (i : ιm) (j : ιn) :
    ((A ⊗ₖ B) *ᵥ (ω ∘ Sum.inr)) (i, j) = (A * omegaMatrix ω * Bᵀ) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Function.comp_apply,
    Matrix.mul_apply, transpose_apply, omegaMatrix_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Prior discrepancy sample identity** (`main.tex` Section 5, line 448): evaluating the model
discrepancy `δ(z, θ)` at `θ = (C⁻¹)ᵀ ω` decomposes into `L^{-1/2} ω₀` plus
`ζ⁻¹ L^{-1/2} Ω M_z^{1/2} (z - z̃)`. -/
theorem discrepancyEval_transpose_priorFactorInv_mulVec
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (z zTilde : ιn → ℝ) (ζ : ℝ) (ω : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) =
      (CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω +
        ζ⁻¹ • ((CFC.sqrt L)⁻¹ *ᵥ (omegaMatrix ω *ᵥ (CFC.sqrt M_z *ᵥ (z - zTilde)))) := by
  have hinl : ∀ i : ιm, ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) (Sum.inl i) =
      ((CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω) i -
        ζ⁻¹ * ((CFC.sqrt L)⁻¹ *ᵥ (omegaMatrix ω *ᵥ (CFC.sqrt M_z *ᵥ zTilde))) i := by
    intro i; rw [transpose_priorFactorInv, fromBlocks_mulVec, Sum.elim_inl]
    change ((CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω) i +
        (kronRowVec (CFC.sqrt L)⁻¹ ((-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde)) *ᵥ (ω ∘ Sum.inr)) i = _
    rw [kronRowVec_mulVec_inr, mulVec_smul, mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hinr : ∀ (i : ιm) (j : ιn),
      ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) (Sum.inr (i, j)) =
        ζ⁻¹ * ((CFC.sqrt L)⁻¹ * omegaMatrix ω * (CFC.sqrt M_z)⁻¹) i j := by
    intro i j; rw [transpose_priorFactorInv, fromBlocks_mulVec, Sum.elim_inr]
    simp only [zero_mulVec, zero_add]
    rw [kronecker_mulVec_inr, transpose_smul, transpose_inv_cfcSqrt_eq]
    simp [Matrix.mul_smul, smul_eq_mul]
  ext i; rw [discrepancyEval_apply, hinl i]
  let vz := M_z *ᵥ z
  have hsum : ∑ j : ιn, vz j * ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) (Sum.inr (i, j)) =
      ζ⁻¹ * ((CFC.sqrt L)⁻¹ *ᵥ (omegaMatrix ω *ᵥ (CFC.sqrt M_z *ᵥ z))) i := by
    simp_rw [hinr i]
    have hmul : ∑ j : ιn, vz j *
        (ζ⁻¹ * ((CFC.sqrt L)⁻¹ * omegaMatrix ω * (CFC.sqrt M_z)⁻¹) i j) =
        ζ⁻¹ * (((CFC.sqrt L)⁻¹ * omegaMatrix ω * (CFC.sqrt M_z)⁻¹) *ᵥ vz) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, mulVec_mulVec, Matrix.mul_assoc ((CFC.sqrt L)⁻¹ * omegaMatrix ω),
      inv_cfcSqrt_mul_self_eq_sqrt hMz, ← mulVec_mulVec, ← mulVec_mulVec]
  change _ + ∑ j : ιn, vz j * _ = _
  rw [hsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_sub, mulVec_sub, mulVec_sub,
    Pi.sub_apply]; ring

/-- Evaluating `δ(z, (C⁻¹)ᵀ ω)` at `z = z̃` cancels the slope term and leaves `L^{-1/2} ω₀`. -/
@[simp] theorem discrepancyEval_transpose_priorFactorInv_mulVec_self
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde : ιn → ℝ) (ζ : ℝ) (ω : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z zTilde ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) =
      (CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω := by
  rw [discrepancyEval_transpose_priorFactorInv_mulVec L hMz zTilde zTilde ζ ω]; simp

end BlockPartitionAndDiscrepancySample

section ControllerRay

variable {ιm ιn : Type*}

/-- Controller ray point `ẑ_k = z̃ + (k / K) • (z_r - z̃)` interpolating between `z̃` (`zTilde`)
and `z_r` (`zRef`) at step `k : Fin (K + 1)`. -/
noncomputable def rayController (zTilde zRef : ιn → ℝ) (K : ℕ) (k : Fin (K + 1)) : ιn → ℝ :=
  zTilde + ((k : ℝ) / (K : ℝ)) • (zRef - zTilde)

theorem rayController_def (zTilde zRef : ιn → ℝ) (K : ℕ) (k : Fin (K + 1)) :
    rayController zTilde zRef K k = zTilde + ((k : ℝ) / (K : ℝ)) • (zRef - zTilde) := by rfl

@[simp] theorem rayController_apply (zTilde zRef : ιn → ℝ) (K : ℕ) (k : Fin (K + 1)) (j : ιn) :
    rayController zTilde zRef K k j =
      zTilde j + ((k : ℝ) / (K : ℝ)) * (zRef j - zTilde j) := by rfl

@[simp] theorem rayController_zero (zTilde zRef : ιn → ℝ) (K : ℕ) :
    rayController zTilde zRef K 0 = zTilde := by ext j; simp

/-- At the final step `k = Fin.last K` (for `K ≠ 0`), `rayController` reaches `z_r`. -/
theorem rayController_last (zTilde zRef : ιn → ℝ) {K : ℕ} (hK : K ≠ 0) :
    rayController zTilde zRef K (Fin.last K) = zRef := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  ext j; simp [Fin.val_last, div_self hK']

/-- Displacement of `rayController` from `z̃` equals `(k / K) • (z_r - z̃)`. -/
@[simp] theorem rayController_sub_zTilde (zTilde zRef : ιn → ℝ) (K : ℕ) (k : Fin (K + 1)) :
    rayController zTilde zRef K k - zTilde = ((k : ℝ) / (K : ℝ)) • (zRef - zTilde) :=
  add_sub_cancel_left _ _

/-- For `K ≠ 0`, every weight `(k : ℝ) / (K : ℝ)` lies in `[0, 1]` and `rayController` is a
convex combination of `z̃` and `z_r`. -/
theorem rayWeight_mem_Icc_and_convex {K : ℕ} (hK : K ≠ 0) (k : Fin (K + 1))
    (zTilde zRef : ιn → ℝ) :
    (k : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      rayController zTilde zRef K k =
        (1 - (k : ℝ) / (K : ℝ)) • zTilde + ((k : ℝ) / (K : ℝ)) • zRef := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  refine ⟨⟨div_nonneg (Nat.cast_nonneg k) hKpos.le, (div_le_one hKpos).mpr hk_le⟩, ?_⟩
  ext j; simp only [rayController_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Ray discrepancy evaluation** (`main.tex` Section 5, line 454): along `ẑ_k`, evaluating
`δ(ẑ_k, (C⁻¹)ᵀ ω)` scales `L^{-1/2} Ω M_z^{1/2} (z_r - z̃)` by `(k / K) * ζ⁻¹`. -/
theorem discrepancyEval_rayController_eq
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) (k : Fin (K + 1)) (ω : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z (rayController zTilde zRef K k) ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) =
      (CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω +
        ((k : ℝ) / (K : ℝ) * ζ⁻¹) •
          ((CFC.sqrt L)⁻¹ *ᵥ (omegaMatrix ω *ᵥ (CFC.sqrt M_z *ᵥ (zRef - zTilde)))) := by
  rw [discrepancyEval_transpose_priorFactorInv_mulVec L hMz _ zTilde ζ ω,
    rayController_sub_zTilde, mulVec_smul, mulVec_smul, mulVec_smul, smul_smul, mul_comm ζ⁻¹]

/-- At the endpoint `k = Fin.last K` (when `K ≠ 0`), `δ(ẑ_K, (C⁻¹)ᵀ ω)` evaluates at `z_r`. -/
theorem discrepancyEval_rayController_last
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde zRef : ιn → ℝ) (ζ : ℝ) {K : ℕ} (hK : K ≠ 0) (ω : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z (rayController zTilde zRef K (Fin.last K))
        ((priorFactorInv L M_z zTilde ζ)ᵀ *ᵥ ω) =
      (CFC.sqrt L)⁻¹ *ᵥ omegaIntercept ω +
        ζ⁻¹ • ((CFC.sqrt L)⁻¹ *ᵥ (omegaMatrix ω *ᵥ (CFC.sqrt M_z *ᵥ (zRef - zTilde)))) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [discrepancyEval_rayController_eq L hMz zTilde zRef ζ K (Fin.last K) ω]
  simp [Fin.val_last, div_self hK']

end ControllerRay

section RayDistanceAndGaussianProjection

variable {ιm ιn : Type*}

/-- The `M_z`-weighted Euclidean distance `c = √((z_r - z̃)ᵀ M_z (z_r - z̃))` between `z̃` and
`z_r` (Algorithm 1, Step 2). -/
noncomputable def rayDistance [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) : ℝ :=
  Real.sqrt ((zRef - zTilde) ⬝ᵥ (M_z *ᵥ (zRef - zTilde)))

theorem rayDistance_def [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) :
    rayDistance M_z zTilde zRef =
      Real.sqrt ((zRef - zTilde) ⬝ᵥ (M_z *ᵥ (zRef - zTilde))) := by rfl

@[simp] theorem rayDistance_self [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    rayDistance M_z z z = 0 := by simp [rayDistance_def]

/-- `rayDistance M_z zTilde zRef` is nonnegative. -/
theorem rayDistance_nonneg [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) :
    0 ≤ rayDistance M_z zTilde zRef := Real.sqrt_nonneg _

private theorem rayQuadratic_nonneg [Fintype ιn] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef)
    (zTilde zRef : ιn → ℝ) : 0 ≤ (zRef - zTilde) ⬝ᵥ (M_z *ᵥ (zRef - zTilde)) := by
  simpa using hMz.dotProduct_mulVec_nonneg (zRef - zTilde)

/-- For positive definite `M_z` and `z_r ≠ z̃`, `rayDistance M_z zTilde zRef` is positive. -/
theorem rayDistance_pos [Fintype ιn] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    {zTilde zRef : ιn → ℝ} (hz : zRef ≠ zTilde) : 0 < rayDistance M_z zTilde zRef :=
  Real.sqrt_pos.mpr (by simpa using hMz.dotProduct_mulVec_pos (sub_ne_zero.mpr hz))

/-- For positive semidefinite `M_z`, `rayDistance M_z zTilde zRef ^ 2` equals
`(z_r - z̃)ᵀ M_z (z_r - z̃)`. -/
theorem sq_rayDistance [Fintype ιn] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef)
    (zTilde zRef : ιn → ℝ) :
    rayDistance M_z zTilde zRef ^ 2 = (zRef - zTilde) ⬝ᵥ (M_z *ᵥ (zRef - zTilde)) :=
  Real.sq_sqrt (rayQuadratic_nonneg hMz zTilde zRef)

private theorem dotProduct_toEuclideanLin_cfcSqrt [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef) (v : ιn → ℝ) :
    (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 v)).ofLp ⬝ᵥ
        (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 v)).ofLp =
      v ⬝ᵥ (M_z *ᵥ v) := by
  rw [toEuclideanLin_ofLp]
  have hMsq : CFC.sqrt M_z * CFC.sqrt M_z = M_z := CFC.sqrt_mul_sqrt_self M_z hMz.nonneg
  have htrS : (CFC.sqrt M_z)ᵀ = CFC.sqrt M_z := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M_z)).isHermitian.eq]
  have htr : CFC.sqrt M_z *ᵥ v = v ᵥ* CFC.sqrt M_z := by
    simpa only [htrS] using mulVec_transpose (CFC.sqrt M_z) v
  calc
    (CFC.sqrt M_z *ᵥ v) ⬝ᵥ (CFC.sqrt M_z *ᵥ v)
        = (v ᵥ* CFC.sqrt M_z) ⬝ᵥ (CFC.sqrt M_z *ᵥ v) := by rw [htr]
    _ = v ⬝ᵥ (CFC.sqrt M_z *ᵥ (CFC.sqrt M_z *ᵥ v)) :=
        (dotProduct_mulVec v (CFC.sqrt M_z) _).symm
    _ = v ⬝ᵥ (M_z *ᵥ v) := by rw [mulVec_mulVec, hMsq]

/-- For positive semidefinite `M_z`, `rayDistance M_z zTilde zRef ^ 2` equals
`‖M_z^{1/2} (z_r - z̃)‖₂ ^ 2`. -/
theorem sq_rayDistance_eq_norm_sq_sqrt [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef) (zTilde zRef : ιn → ℝ) :
    rayDistance M_z zTilde zRef ^ 2 =
      ‖toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))‖ ^ 2 := by
  rw [sq_rayDistance hMz, ← dotProduct_toEuclideanLin_cfcSqrt hMz (zRef - zTilde),
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- For positive semidefinite `M_z`, `rayDistance M_z zTilde zRef` equals
`‖M_z^{1/2} (z_r - z̃)‖₂`. -/
theorem rayDistance_eq_norm_sqrt [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef) (zTilde zRef : ιn → ℝ) :
    rayDistance M_z zTilde zRef =
      ‖toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))‖ :=
  (sq_eq_sq₀ (rayDistance_nonneg M_z zTilde zRef) (norm_nonneg _)).mp
    (sq_rayDistance_eq_norm_sq_sqrt hMz zTilde zRef)

private noncomputable def scaleSecondBlockMatrix [DecidableEq ιm] (c : ℝ) :
    Matrix (ιm ⊕ ιm) (ιm ⊕ ιm) ℝ :=
  fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 (c • (1 : Matrix ιm ιm ℝ))

private theorem scaleSecondBlockMatrix_mul_transpose [Fintype ιm] [DecidableEq ιm] (c : ℝ) :
    scaleSecondBlockMatrix (ιm := ιm) c * (scaleSecondBlockMatrix (ιm := ιm) c)ᵀ =
      fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 (c ^ 2 • (1 : Matrix ιm ιm ℝ)) := by
  rw [scaleSecondBlockMatrix, fromBlocks_transpose, fromBlocks_multiply]
  simp [sq, smul_smul]

private theorem posSemidef_fromBlocks_one_sq_smul [Finite ιm] [DecidableEq ιm] (c : ℝ) :
    (fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 (c ^ 2 • (1 : Matrix ιm ιm ℝ))).PosSemidef := by
  have := Fintype.ofFinite ιm
  rw [← scaleSecondBlockMatrix_mul_transpose c]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    posSemidef_conjTranspose_mul_self (scaleSecondBlockMatrix (ιm := ιm) c)ᵀ

private noncomputable def jointProjectionMatrix (ιm : Type*) [DecidableEq ιm] (u : ιn → ℝ) :
    Matrix (ιm ⊕ ιm) (ParamIdx ιm ιn) ℝ :=
  fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 (kronRowVec (1 : Matrix ιm ιm ℝ) u)

private theorem jointProjectionMatrix_toEuclideanLin
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (u : ιn → ℝ) (ω : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    (jointProjectionMatrix ιm u).toEuclideanLin ω =
      WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp) (omegaMatrix ω.ofLp *ᵥ u)) := by
  ext s; rw [toEuclideanLin_ofLp, jointProjectionMatrix, fromBlocks_mulVec]
  rcases s with i | i <;> simp [omegaIntercept, kronRowVec_mulVec_inr]

private theorem jointProjectionMatrix_mul_transpose [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (u : ιn → ℝ) : jointProjectionMatrix ιm u * (jointProjectionMatrix ιm u)ᵀ =
      fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 ((u ⬝ᵥ u) • (1 : Matrix ιm ιm ℝ)) := by
  rw [jointProjectionMatrix, fromBlocks_transpose, fromBlocks_multiply]
  simp [transpose_kronRowVec, kronRowVec_mul_kronColVec]

/-- **Joint Gaussian law of `(ω₀, Ω M_z^{1/2} (z_r - z̃))`** (`main.tex` Section 5, lines
450 & 457): under `ω ~ 𝓝(0, I_p)`, the pair `(ω₀, Ω M_z^{1/2} (z_r - z̃))` has block-diagonal
Gaussian law `𝓝(0, diag(I_m, c² I_m))` on `EuclideanSpace ℝ (ιm ⊕ ιm)`. -/
theorem map_omegaIntercept_omegaMatrix_sqrt_stdGaussian
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef) (zTilde zRef : ιn → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ParamIdx ιm ιn))).map
        (fun ω ↦ WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp)
          (omegaMatrix ω.ofLp *ᵥ
            (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))).ofLp))) =
      multivariateGaussian 0
        (fromBlocks (1 : Matrix ιm ιm ℝ) 0 0
          (rayDistance M_z zTilde zRef ^ 2 • (1 : Matrix ιm ιm ℝ))) := by
  let u := (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))).ofLp
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ParamIdx ιm ιn)) PosSemidef.one (jointProjectionMatrix ιm u) 0
  simp only [multivariateGaussian_zero_one, map_zero, add_zero, Matrix.mul_one] at hmap
  rw [show (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
      WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp) (omegaMatrix ω.ofLp *ᵥ u))) =
      fun ω ↦ (jointProjectionMatrix ιm u).toEuclideanLin ω by
      funext ω; exact (jointProjectionMatrix_toEuclideanLin u ω).symm,
    hmap, jointProjectionMatrix_mul_transpose,
    dotProduct_toEuclideanLin_cfcSqrt hMz (zRef - zTilde), ← sq_rayDistance hMz]

/-- **Gaussian law of the projected random matrix** (`main.tex` Section 5, line 457): when
`ω ~ 𝓝(0, I_p)` and `M_z` is positive semidefinite, `Ω M_z^{1/2} (z_r - z̃)` has distribution
`𝓝(0, c² I_m)` with `c = rayDistance M_z zTilde zRef`. -/
theorem map_omegaMatrix_sqrt_stdGaussian
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosSemidef) (zTilde zRef : ιn → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ParamIdx ιm ιn))).map
        (fun ω ↦ WithLp.toLp 2 (omegaMatrix ω.ofLp *ᵥ
          (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))).ofLp)) =
      multivariateGaussian 0 (rayDistance M_z zTilde zRef ^ 2 • (1 : Matrix ιm ιm ℝ)) := by
  let c := rayDistance M_z zTilde zRef
  let u := (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))).ofLp
  have hJ_meas : Measurable (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
      WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp) (omegaMatrix ω.ofLp *ᵥ u))) := by
    have heq : (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp) (omegaMatrix ω.ofLp *ᵥ u))) =
        fun ω ↦ (jointProjectionMatrix ιm u).toEuclideanLin ω := by
      funext ω; exact (jointProjectionMatrix_toEuclideanLin u ω).symm
    rw [heq]; exact (jointProjectionMatrix ιm u).toEuclideanLin.toContinuousLinearMap.measurable
  have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (ιm ⊕ ιm)) (posSemidef_fromBlocks_one_sq_smul (ιm := ιm) c) Sum.inr
  rw [← map_omegaIntercept_omegaMatrix_sqrt_stdGaussian hMz zTilde zRef,
    Measure.map_map (by fun_prop) hJ_meas] at hcomp
  have h0 : (WithLp.toLp 2 fun k : ιm ↦ (0 : EuclideanSpace ℝ (ιm ⊕ ιm)) (Sum.inr k)) = 0 := by
    ext; simp
  have hsub : (fromBlocks (1 : Matrix ιm ιm ℝ) 0 0
      (c ^ 2 • (1 : Matrix ιm ιm ℝ))).submatrix Sum.inr Sum.inr = c ^ 2 • 1 := by ext; simp
  rw [h0, hsub] at hcomp; exact hcomp

end RayDistanceAndGaussianProjection

section Algorithm1PriorRaySampling

variable {ιm ιn : Type*}

private theorem inv_cfcSqrt_mul_inv_cfcSqrt [Fintype ιm] [DecidableEq ιm]
    {L : Matrix ιm ιm ℝ} (hL : L.PosDef) : (CFC.sqrt L)⁻¹ * (CFC.sqrt L)⁻¹ = L⁻¹ := by
  symm; apply inv_eq_right_inv
  have hLu : IsUnit (CFC.sqrt L) := hL.isStrictlyPositive.isUnit_cfcSqrt L
  have hLL : CFC.sqrt L * (CFC.sqrt L)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hLu)
  have hLsq : CFC.sqrt L * CFC.sqrt L = L := CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg
  calc
    L * ((CFC.sqrt L)⁻¹ * (CFC.sqrt L)⁻¹)
        = (CFC.sqrt L * CFC.sqrt L) * ((CFC.sqrt L)⁻¹ * (CFC.sqrt L)⁻¹) := by rw [hLsq]
    _ = CFC.sqrt L * ((CFC.sqrt L * (CFC.sqrt L)⁻¹) * (CFC.sqrt L)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hLL, Matrix.one_mul, hLL]

private theorem map_inv_sqrt_stdGaussian [Fintype ιm] [DecidableEq ιm]
    {L : Matrix ιm ιm ℝ} (hL : L.PosDef) :
    (stdGaussian (EuclideanSpace ℝ ιm)).map (fun ω₀ ↦ toEuclideanLin (CFC.sqrt L)⁻¹ ω₀) =
      multivariateGaussian 0 L⁻¹ := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ιm) PosSemidef.one (CFC.sqrt L)⁻¹ 0
  simp only [multivariateGaussian_zero_one, map_zero, add_zero, Matrix.mul_one,
    transpose_inv_cfcSqrt_eq] at hmap
  rw [hmap, inv_cfcSqrt_mul_inv_cfcSqrt hL]

/-- Single-sample trajectory evaluator of Algorithm 1 (`\label{alg:prior_samples}`, lines
469–472): given `ω = (ω₀, ω₁)` on `ℝ^m × ℝ^m`, evaluates
`L^{-1/2} ω₀ + ((k / K) * ζ⁻¹ * c) • (L^{-1/2} ω₁)` across `k : Fin (K + 1)`. -/
noncomputable def alg1RaySample [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ)
    (ω : EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) : EuclideanSpace ℝ (Fin (K + 1) × ιm) :=
  WithLp.toLp 2 fun ki ↦
    ((CFC.sqrt L)⁻¹ *ᵥ ω.1.ofLp +
      ((ki.1 : ℝ) / (K : ℝ) * ζ⁻¹ * rayDistance M_z zTilde zRef) •
        ((CFC.sqrt L)⁻¹ *ᵥ ω.2.ofLp)) ki.2

theorem alg1RaySample_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ)
    (ω : EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) :
    alg1RaySample L M_z zTilde zRef ζ K ω = WithLp.toLp 2 fun ki ↦
      ((CFC.sqrt L)⁻¹ *ᵥ ω.1.ofLp +
        ((ki.1 : ℝ) / (K : ℝ) * ζ⁻¹ * rayDistance M_z zTilde zRef) •
          ((CFC.sqrt L)⁻¹ *ᵥ ω.2.ofLp)) ki.2 := by rfl

@[simp] theorem alg1RaySample_apply [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ)
    (ω : EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) (ki : Fin (K + 1) × ιm) :
    (alg1RaySample L M_z zTilde zRef ζ K ω).ofLp ki =
      ((CFC.sqrt L)⁻¹ *ᵥ ω.1.ofLp) ki.2 +
        ((ki.1 : ℝ) / (K : ℝ) * ζ⁻¹ * rayDistance M_z zTilde zRef) *
          ((CFC.sqrt L)⁻¹ *ᵥ ω.2.ofLp) ki.2 := by rfl

/-- True prior ray evaluator mapping `θ : EuclideanSpace ℝ (ParamIdx ιm ιn)` to its discrepancy
trajectory `k ↦ δ(ẑ_k, θ)` in `EuclideanSpace ℝ (Fin (K + 1) × ιm)`. -/
noncomputable def truePriorRaySample [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (K : ℕ)
    (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) : EuclideanSpace ℝ (Fin (K + 1) × ιm) :=
  WithLp.toLp 2 fun ki ↦ discrepancyEval M_z (rayController zTilde zRef K ki.1) θ.ofLp ki.2

theorem truePriorRaySample_def [Fintype ιm] [Fintype ιn] (M_z : Matrix ιn ιn ℝ)
    (zTilde zRef : ιn → ℝ) (K : ℕ) (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    truePriorRaySample M_z zTilde zRef K θ = WithLp.toLp 2 fun ki ↦
      discrepancyEval M_z (rayController zTilde zRef K ki.1) θ.ofLp ki.2 := by rfl

@[simp] theorem truePriorRaySample_apply [Fintype ιm] [Fintype ιn] (M_z : Matrix ιn ιn ℝ)
    (zTilde zRef : ιn → ℝ) (K : ℕ) (θ : EuclideanSpace ℝ (ParamIdx ιm ιn))
    (ki : Fin (K + 1) × ιm) : (truePriorRaySample M_z zTilde zRef K θ).ofLp ki =
      discrepancyEval M_z (rayController zTilde zRef K ki.1) θ.ofLp ki.2 := by rfl

/-- Joint covariance matrix `Σ_ray` on `(Fin (K + 1) × ιm)` of the prior discrepancy trajectory
along `ẑ_0, …, ẑ_K`, with entries `(1 + (k / K) * (k' / K) * ζ⁻¹ ^ 2 * c ^ 2) * L⁻¹_{i, i'}`. -/
noncomputable def rayTrajectoryCovariance [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    Matrix (Fin (K + 1) × ιm) (Fin (K + 1) × ιm) ℝ :=
  Matrix.of fun ki kj ↦
    (1 + ((ki.1 : ℝ) / (K : ℝ)) * ((kj.1 : ℝ) / (K : ℝ)) * ζ⁻¹ ^ 2 *
      rayDistance M_z zTilde zRef ^ 2) * L⁻¹ ki.2 kj.2

theorem rayTrajectoryCovariance_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    rayTrajectoryCovariance L M_z zTilde zRef ζ K = Matrix.of fun ki kj ↦
      (1 + ((ki.1 : ℝ) / (K : ℝ)) * ((kj.1 : ℝ) / (K : ℝ)) * ζ⁻¹ ^ 2 *
        rayDistance M_z zTilde zRef ^ 2) * L⁻¹ ki.2 kj.2 := by rfl

@[simp] theorem rayTrajectoryCovariance_apply [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ)
    (ki kj : Fin (K + 1) × ιm) :
    rayTrajectoryCovariance L M_z zTilde zRef ζ K ki kj =
      (1 + ((ki.1 : ℝ) / (K : ℝ)) * ((kj.1 : ℝ) / (K : ℝ)) * ζ⁻¹ ^ 2 *
        rayDistance M_z zTilde zRef ^ 2) * L⁻¹ ki.2 kj.2 := by rfl

private noncomputable def pairFromSum (w : EuclideanSpace ℝ (ιm ⊕ ιm)) :
    EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm :=
  (WithLp.toLp 2 (w.ofLp ∘ Sum.inl), WithLp.toLp 2 (w.ofLp ∘ Sum.inr))

private theorem measurable_pairFromSum [Finite ιm] : Measurable (pairFromSum (ιm := ιm)) := by
  have := Fintype.ofFinite ιm
  rw [show pairFromSum (ιm := ιm) =
    fun w ↦ (WithLp.toLp 2 (w.ofLp ∘ Sum.inl), WithLp.toLp 2 (w.ofLp ∘ Sum.inr)) from rfl]
  fun_prop

private theorem map_pairFromSum_stdGaussian [Fintype ιm] :
    (stdGaussian (EuclideanSpace ℝ (ιm ⊕ ιm))).map pairFromSum =
      (stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm)) := by
  let μm := Measure.pi (fun _ : ιm ↦ gaussianReal 0 1)
  let μs := Measure.pi (fun _ : ιm ⊕ ιm ↦ gaussianReal 0 1)
  have hs : stdGaussian (EuclideanSpace ℝ (ιm ⊕ ιm)) = μs.map (WithLp.toLp 2) :=
    map_pi_eq_stdGaussian.symm
  have hm : stdGaussian (EuclideanSpace ℝ ιm) = μm.map (WithLp.toLp 2) :=
    map_pi_eq_stdGaussian.symm
  have hpi : μs.map (MeasurableEquiv.sumPiEquivProdPi (fun _ : ιm ⊕ ιm ↦ ℝ)) = μm.prod μm :=
    (measurePreserving_sumPiEquivProdPi (fun _ : ιm ⊕ ιm ↦ gaussianReal 0 1)).map_eq
  rw [hs, hm, Measure.map_map measurable_pairFromSum (by fun_prop),
    Measure.map_prod_map μm μm (by fun_prop) (by fun_prop), ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private theorem map_scaleSecondBlockMatrix_stdGaussian [Fintype ιm] [DecidableEq ιm] (c : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ιm ⊕ ιm))).map
        (fun w ↦ (scaleSecondBlockMatrix (ιm := ιm) c).toEuclideanLin w) =
      multivariateGaussian 0
        (fromBlocks (1 : Matrix ιm ιm ℝ) 0 0 (c ^ 2 • (1 : Matrix ιm ιm ℝ))) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ιm ⊕ ιm)) PosSemidef.one (scaleSecondBlockMatrix (ιm := ιm) c) 0
  simp only [multivariateGaussian_zero_one, map_zero, add_zero, Matrix.mul_one] at hmap
  rw [hmap, scaleSecondBlockMatrix_mul_transpose]

private noncomputable def rayReadoutMatrix [Fintype ιm] [DecidableEq ιm]
    (L : Matrix ιm ιm ℝ) (ζ : ℝ) (K : ℕ) : Matrix (Fin (K + 1) × ιm) (ιm ⊕ ιm) ℝ :=
  Matrix.of fun ki ↦ Sum.elim ((CFC.sqrt L)⁻¹ ki.2)
    (fun j ↦ ((ki.1 : ℝ) / (K : ℝ) * ζ⁻¹) * (CFC.sqrt L)⁻¹ ki.2 j)

private theorem measurable_rayReadout [Fintype ιm] [DecidableEq ιm] (L : Matrix ιm ιm ℝ) (ζ : ℝ)
    (K : ℕ) : Measurable fun y ↦ (rayReadoutMatrix L ζ K).toEuclideanLin y :=
  (rayReadoutMatrix L ζ K).toEuclideanLin.toContinuousLinearMap.measurable

private theorem alg1RaySample_comp_pairFromSum [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ)
    (w : EuclideanSpace ℝ (ιm ⊕ ιm)) :
    alg1RaySample L M_z zTilde zRef ζ K (pairFromSum w) =
      (rayReadoutMatrix L ζ K).toEuclideanLin
        ((scaleSecondBlockMatrix (rayDistance M_z zTilde zRef)).toEuclideanLin w) := by
  have hsc : ((scaleSecondBlockMatrix (rayDistance M_z zTilde zRef)).toEuclideanLin w).ofLp =
      Sum.elim (w.ofLp ∘ Sum.inl) (rayDistance M_z zTilde zRef • (w.ofLp ∘ Sum.inr)) := by
    rw [toEuclideanLin_ofLp, scaleSecondBlockMatrix, fromBlocks_mulVec]; simp [smul_mulVec]
  ext ki; rw [toEuclideanLin_ofLp, hsc]
  simp only [alg1RaySample_apply, pairFromSum, rayReadoutMatrix, mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem truePriorRaySample_comp_priorFactorInv
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) (ω : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    truePriorRaySample M_z zTilde zRef K (toEuclideanLin (priorFactorInv L M_z zTilde ζ)ᵀ ω) =
      (rayReadoutMatrix L ζ K).toEuclideanLin
        ((jointProjectionMatrix ιm (CFC.sqrt M_z *ᵥ (zRef - zTilde))).toEuclideanLin ω) := by
  ext ki
  have hdisc := congrFun (discrepancyEval_rayController_eq L hMz zTilde zRef ζ K ki.1 ω.ofLp) ki.2
  rw [truePriorRaySample_apply, toEuclideanLin_ofLp, hdisc, toEuclideanLin_ofLp,
    jointProjectionMatrix_toEuclideanLin, WithLp.ofLp_toLp]
  simp only [rayReadoutMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem measurable_alg1RaySample [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    Measurable (alg1RaySample L M_z zTilde zRef ζ K) := by
  have h : alg1RaySample L M_z zTilde zRef ζ K = (WithLp.toLp 2) ∘
      fun (ω : EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) (ki : Fin (K + 1) × ιm) ↦
        (∑ j : ιm, (CFC.sqrt L)⁻¹ ki.2 j * ω.1.ofLp j) +
          ((ki.1 : ℝ) / (K : ℝ) * ζ⁻¹ * rayDistance M_z zTilde zRef) *
            (∑ j : ιm, (CFC.sqrt L)⁻¹ ki.2 j * ω.2.ofLp j) := by
    funext ω; ext ki; simp [mulVec, dotProduct]
  rw [h]; fun_prop

private theorem measurable_truePriorRaySample [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (K : ℕ) :
    Measurable (truePriorRaySample (ιm := ιm) M_z zTilde zRef K) := by
  have h : truePriorRaySample (ιm := ιm) M_z zTilde zRef K = (WithLp.toLp 2) ∘
      fun (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) (ki : Fin (K + 1) × ιm) ↦
        θ.ofLp (Sum.inl ki.2) +
          ∑ j : ιn, (M_z *ᵥ rayController zTilde zRef K ki.1) j * θ.ofLp (Sum.inr (ki.2, j)) := by
    funext θ; ext ki; simp [discrepancyEval_apply]
  rw [h]; fun_prop

private theorem map_alg1RaySample_eq_map_rayReadout [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm))).map
        (alg1RaySample L M_z zTilde zRef ζ K) =
      (multivariateGaussian 0
        (fromBlocks (1 : Matrix ιm ιm ℝ) 0 0
           (rayDistance M_z zTilde zRef ^ 2 • (1 : Matrix ιm ιm ℝ)))).map
        (fun y ↦ (rayReadoutMatrix L ζ K).toEuclideanLin y) := by
  let c := rayDistance M_z zTilde zRef
  have hSc_meas : Measurable (fun w : EuclideanSpace ℝ (ιm ⊕ ιm) ↦
      (scaleSecondBlockMatrix (ιm := ιm) c).toEuclideanLin w) :=
    (scaleSecondBlockMatrix (ιm := ιm) c).toEuclideanLin.toContinuousLinearMap.measurable
  rw [← map_pairFromSum_stdGaussian,
    Measure.map_map (measurable_alg1RaySample L M_z zTilde zRef ζ K) measurable_pairFromSum,
    show alg1RaySample L M_z zTilde zRef ζ K ∘ pairFromSum =
      (fun y ↦ (rayReadoutMatrix L ζ K).toEuclideanLin y) ∘
        (fun w ↦ (scaleSecondBlockMatrix c).toEuclideanLin w) by
      funext w; exact alg1RaySample_comp_pairFromSum L M_z zTilde zRef ζ K w,
    ← Measure.map_map (measurable_rayReadout L ζ K) hSc_meas,
    map_scaleSecondBlockMatrix_stdGaussian c]

private theorem rayReadoutMatrix_cov_eq [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    {L : Matrix ιm ιm ℝ} (hL : L.PosDef)
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    rayReadoutMatrix L ζ K *
        fromBlocks (1 : Matrix ιm ιm ℝ) 0 0
          (rayDistance M_z zTilde zRef ^ 2 • (1 : Matrix ιm ιm ℝ)) *
        (rayReadoutMatrix L ζ K)ᵀ =
      rayTrajectoryCovariance L M_z zTilde zRef ζ K := by
  have hLL := inv_cfcSqrt_mul_inv_cfcSqrt hL
  have hsym : ∀ a b : ιm, (CFC.sqrt L)⁻¹ a b = (CFC.sqrt L)⁻¹ b a := fun a b ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (transpose_inv_cfcSqrt_eq L) b) a
  ext ki kj
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, rayReadoutMatrix,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rayTrajectoryCovariance_apply]
  have hsumL : ∑ x : ιm, (CFC.sqrt L)⁻¹ ki.2 x * (CFC.sqrt L)⁻¹ kj.2 x = L⁻¹ ki.2 kj.2 := by
    rw [← hLL, Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ by rw [hsym kj.2 x]
  calc
    _ = ∑ x : ιm, (CFC.sqrt L)⁻¹ ki.2 x * (CFC.sqrt L)⁻¹ kj.2 x +
          (((ki.1 : ℝ) / (K : ℝ)) * ((kj.1 : ℝ) / (K : ℝ)) * ζ⁻¹ ^ 2 *
            rayDistance M_z zTilde zRef ^ 2) *
          ∑ x : ιm, (CFC.sqrt L)⁻¹ ki.2 x * (CFC.sqrt L)⁻¹ kj.2 x := by
        rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro x _; ring
    _ = _ := by rw [hsumL]; ring

/-- **Gaussian law of Algorithm 1 single-sample trajectory**: when `L` is positive definite,
pushing `𝓝(0, I_m) ⊗ 𝓝(0, I_m)` forward by `alg1RaySample` yields
`𝓝(0, rayTrajectoryCovariance L M_z zTilde zRef ζ K)`. -/
theorem alg1RaySample_law_eq_multivariateGaussian
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] {L : Matrix ιm ιm ℝ} (hL : L.PosDef)
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm))).map
        (alg1RaySample L M_z zTilde zRef ζ K) =
      multivariateGaussian 0 (rayTrajectoryCovariance L M_z zTilde zRef ζ K) := by
  rw [map_alg1RaySample_eq_map_rayReadout]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ιm ⊕ ιm))
    (posSemidef_fromBlocks_one_sq_smul (ιm := ιm) (rayDistance M_z zTilde zRef))
    (rayReadoutMatrix L ζ K) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap, rayReadoutMatrix_cov_eq hL]

/-- **Distributional equivalence of Algorithm 1 with `(C⁻¹)ᵀ ω_p` ray evaluation** (`main.tex`
Section 5, lines 454–460): pushing `𝓝(0, I_m) ⊗ 𝓝(0, I_m)` forward by `alg1RaySample` equals
pushing `𝓝(0, I_p)` forward by `ω ↦ truePriorRaySample M_z zTilde zRef K ((C⁻¹)ᵀ ω)`. -/
theorem alg1RaySample_law_eq_map_priorFactorInv
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm))).map
        (alg1RaySample L M_z zTilde zRef ζ K) =
      (stdGaussian (EuclideanSpace ℝ (ParamIdx ιm ιn))).map
        (fun ω ↦ truePriorRaySample M_z zTilde zRef K
          (toEuclideanLin (priorFactorInv L M_z zTilde ζ)ᵀ ω)) := by
  let u := CFC.sqrt M_z *ᵥ (zRef - zTilde)
  have hJ_meas : Measurable (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
      (jointProjectionMatrix ιm u).toEuclideanLin ω) :=
    (jointProjectionMatrix ιm u).toEuclideanLin.toContinuousLinearMap.measurable
  rw [map_alg1RaySample_eq_map_rayReadout,
    show (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        truePriorRaySample M_z zTilde zRef K
          (toEuclideanLin (priorFactorInv L M_z zTilde ζ)ᵀ ω)) =
      (fun y ↦ (rayReadoutMatrix L ζ K).toEuclideanLin y) ∘
        (fun ω ↦ (jointProjectionMatrix ιm u).toEuclideanLin ω) by
      funext ω; exact truePriorRaySample_comp_priorFactorInv L hMz zTilde zRef ζ K ω,
    ← Measure.map_map (measurable_rayReadout L ζ K) hJ_meas,
    show (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        (jointProjectionMatrix ιm u).toEuclideanLin ω) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (omegaIntercept ω.ofLp)
        (omegaMatrix ω.ofLp *ᵥ
          (toEuclideanLin (CFC.sqrt M_z) (WithLp.toLp 2 (zRef - zTilde))).ofLp)) by
      funext ω; rw [toEuclideanLin_ofLp]; exact jointProjectionMatrix_toEuclideanLin u ω,
    map_omegaIntercept_omegaMatrix_sqrt_stdGaussian hMz.posSemidef zTilde zRef]

/-- **Main Theorem 1: Distributional exactness of Algorithm 1 against the prior `𝓝(0, M_θ⁻¹)`**
(`main.tex` Section 5 & Algorithm 1). -/
theorem alg1RaySample_law_eq_prior_law
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde zRef : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (K : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm))).map
        (alg1RaySample L M_z zTilde zRef ζ K) =
      (multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹).map
        (truePriorRaySample M_z zTilde zRef K) := by
  have hC_meas : Measurable (fun ω : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
      toEuclideanLin (priorFactorInv L M_z zTilde ζ)ᵀ ω) :=
    (priorFactorInv L M_z zTilde ζ)ᵀ.toEuclideanLin.toContinuousLinearMap.measurable
  rw [alg1RaySample_law_eq_map_priorFactorInv L hMz zTilde zRef ζ K,
    ← map_transpose_priorFactorInv_stdGaussian hL hMz zTilde hζ,
    Measure.map_map (measurable_truePriorRaySample M_z zTilde zRef K) hC_meas]
  rfl

/-- Evaluating `θ ~ 𝓝(0, M_θ⁻¹)` along `rayController` has Gaussian law `𝓝(0, Σ_ray)`. -/
theorem truePriorRaySample_law_eq_multivariateGaussian
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde zRef : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (K : ℕ) :
    (multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹).map
        (truePriorRaySample M_z zTilde zRef K) =
      multivariateGaussian 0 (rayTrajectoryCovariance L M_z zTilde zRef ζ K) := by
  rw [← alg1RaySample_law_eq_prior_law hL hMz zTilde zRef hζ K,
    alg1RaySample_law_eq_multivariateGaussian hL M_z zTilde zRef ζ K]

/-- Multi-sample trajectory evaluator for the outer loop `s = 1, …, S` of Algorithm 1. -/
noncomputable def alg1MultiSample [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K S : ℕ)
    (ω : Fin S → EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) :
    Fin S → EuclideanSpace ℝ (Fin (K + 1) × ιm) :=
  fun s ↦ alg1RaySample L M_z zTilde zRef ζ K (ω s)

theorem alg1MultiSample_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K S : ℕ)
    (ω : Fin S → EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) :
    alg1MultiSample L M_z zTilde zRef ζ K S ω =
      fun s ↦ alg1RaySample L M_z zTilde zRef ζ K (ω s) := by rfl

@[simp] theorem alg1MultiSample_apply [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (ζ : ℝ) (K S : ℕ)
    (ω : Fin S → EuclideanSpace ℝ ιm × EuclideanSpace ℝ ιm) (s : Fin S) :
    alg1MultiSample L M_z zTilde zRef ζ K S ω s =
      alg1RaySample L M_z zTilde zRef ζ K (ω s) := by rfl

/-- Multi-sample true prior ray evaluator for `S` parameter realizations. -/
noncomputable def truePriorMultiSample [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (K S : ℕ)
    (θ : Fin S → EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    Fin S → EuclideanSpace ℝ (Fin (K + 1) × ιm) :=
  fun s ↦ truePriorRaySample M_z zTilde zRef K (θ s)

theorem truePriorMultiSample_def [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (K S : ℕ)
    (θ : Fin S → EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    truePriorMultiSample M_z zTilde zRef K S θ =
      fun s ↦ truePriorRaySample M_z zTilde zRef K (θ s) := by rfl

@[simp] theorem truePriorMultiSample_apply [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zTilde zRef : ιn → ℝ) (K S : ℕ)
    (θ : Fin S → EuclideanSpace ℝ (ParamIdx ιm ιn)) (s : Fin S) :
    truePriorMultiSample M_z zTilde zRef K S θ s =
      truePriorRaySample M_z zTilde zRef K (θ s) := by rfl

/-- **Main Theorem 2: Outer-loop multi-sample distributional exactness of Algorithm 1**
(`\label{alg:prior_samples}`, lines 467–473). -/
theorem alg1MultiSample_law_eq
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde zRef : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (K S : ℕ) :
    (Measure.pi fun _ : Fin S ↦
        (stdGaussian (EuclideanSpace ℝ ιm)).prod (stdGaussian (EuclideanSpace ℝ ιm))).map
        (alg1MultiSample L M_z zTilde zRef ζ K S) =
      (Measure.pi fun _ : Fin S ↦
        multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹).map
        (truePriorMultiSample M_z zTilde zRef K S) := by
  rw [funext (alg1MultiSample_def L M_z zTilde zRef ζ K S),
    funext (truePriorMultiSample_def M_z zTilde zRef K S),
    Measure.pi_map_pi fun _ ↦ (measurable_alg1RaySample L M_z zTilde zRef ζ K).aemeasurable,
    Measure.pi_map_pi fun _ ↦ (measurable_truePriorRaySample M_z zTilde zRef K).aemeasurable]
  simp_rw [alg1RaySample_law_eq_prior_law hL hMz zTilde zRef hζ K]

end Algorithm1PriorRaySampling

end Papers.arxiv_2210_09044
