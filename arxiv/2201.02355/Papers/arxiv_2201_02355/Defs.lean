module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projective Embedding of Dynamical Systems: Projectors, Orderings, and Decay Functions

This module formalizes the foundational objects from Sections 2.1, 2.2, and 2.4 of Caravelli,
Traversa, Bonnin, and Bonani,
*Projective Embedding of Dynamical Systems: uniform mean field equations* (`arXiv:2201.02355v1`):

1. **Extended vectors, diagonal lifts, and observable projections**: the all-ones vector `onesVec`,
   coordinate diagonal matrix `diagMat`, arithmetic mean `meanVal`, and projector-induced observable
   `pedsProjection` (`\bar{x}_i = (1 / N) ∑_{j,k} Ω_{jk} X_{i,k}`).
2. **Projectors and the uniform mean-field projector**: trivial projectors (`IsTrivialProjector`,
   proved equivalent to `Ω = 1`), the uniform mean-field projector `uniformMeanFieldProj`
   (`Ω_{1,ij} = 1 / N`), idempotency, symmetry, the sandwich identity `Ω₁ X Ω₁ = ⟨X⟩ Ω₁`, and
   matrix power identities `(Ω₁ X)^{k+1} = ⟨X⟩^k (Ω₁ X)` including the explicit `2 × 2` square
   formula.
3. **Extended variable orderings**: permutation-weighted orderings `VariableOrdering`,
   non-commutative matrix monomials `orderedMatrixMonomial`, `standardOrdering`, `balancedOrdering`,
   invariance of permutation-symmetric sums, two-variable convex orderings, and diagonal collapse
   under the trivial projector `Ω = 1`.
4. **Decay functions**: `standardDecay`, diagonal generalizations `generalizedDecayA` and
   `generalizedDecayB`, reduction to `standardDecay` for uniform diagonal entries, and asymptotic
   eligibility `IsOmegaEligible`.

## Main declarations

- `Papers.arxiv_2201_02355.onesVec`, `Papers.arxiv_2201_02355.diagMat`,
  `Papers.arxiv_2201_02355.meanVal`, `Papers.arxiv_2201_02355.pedsProjection`.
- `Papers.arxiv_2201_02355.IsTrivialProjector`, `Papers.arxiv_2201_02355.uniformMeanFieldProj`,
  `Papers.arxiv_2201_02355.isTrivialProjector_iff_eq_one`,
  `Papers.arxiv_2201_02355.isIdempotentElem_uniformMeanFieldProj`,
  `Papers.arxiv_2201_02355.pow_succ_uniformMeanFieldProj_mul_diagMat`.
- `Papers.arxiv_2201_02355.VariableOrdering`, `Papers.arxiv_2201_02355.orderedMatrixMonomial`,
  `Papers.arxiv_2201_02355.standardOrdering`, `Papers.arxiv_2201_02355.balancedOrdering`,
  `Papers.arxiv_2201_02355.twoVarOrdering`.
- `Papers.arxiv_2201_02355.standardDecay`, `Papers.arxiv_2201_02355.generalizedDecayA`,
  `Papers.arxiv_2201_02355.generalizedDecayB`, `Papers.arxiv_2201_02355.IsOmegaEligible`.

## Source correspondence

- `Draft_JNS.tex:258-278`: `onesVec`, `diagMat`, `diagMat_mulVec_ones`,
  `pedsProjection`, `pedsProjectionLinearMap`.
- `Draft_JNS.tex:285-328`: `VariableOrdering`, `matrixFactorProduct`,
  `orderedMatrixMonomial`, `standardOrdering`, `balancedOrdering`, `sum_balanced_weights`,
  `sum_weights_perm_invariant`, `twoVarOrdering`, `orderedMatrixMonomial_twoVarOrdering`.
- `Draft_JNS.tex:330-353`: `standardDecay`, `generalizedDecayA`,
  `generalizedDecayB`, `IsOmegaEligible`.
- `Draft_JNS.tex:420-486`: `IsTrivialProjector`, `isTrivialProjector_iff_range_eq_top`,
  `isTrivialProjector_iff_eq_one`, `uniformMeanFieldProj`, `isIdempotentElem_uniformMeanFieldProj`,
  `uniformMeanFieldProj_mul_diagMat_mul_self`, `pow_succ_uniformMeanFieldProj_mul_diagMat`,
  `uniformMeanFieldProj_mul_diagMat_sq_fin_two`, `orderedMatrixMonomial_one`,
  `orderedMatrixMonomial_eq_diagMat_iff_eq_one`.

## Formalization Notes

None in Section 2 definitions.
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter
open scoped BigOperators Topology

/-! ### Extended vectors, diagonal matrices, and observable averages -/

/-- The all-ones vector `(1, …, 1)` in `Fin N → ℝ`. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ ↦ 1

theorem onesVec_def (N : ℕ) : onesVec N = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by rfl

/-- When `N` is nonzero, the all-ones vector in `Fin N → ℝ` is nonzero. -/
theorem onesVec_ne_zero {N : ℕ} [NeZero N] : onesVec N ≠ 0 := by
  intro h
  have h0 : onesVec N ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ = 0 := congr_fun h _
  simp at h0

/-- The `N × N` diagonal matrix `diag(X₁, …, X_N)` associated with an extended state vector
`X : Fin N → ℝ`. -/
def diagMat {N : ℕ} (X : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal X

theorem diagMat_def {N : ℕ} (X : Fin N → ℝ) : diagMat X = Matrix.diagonal X := by rfl

@[simp, grind =]
theorem diagMat_apply_same {N : ℕ} (X : Fin N → ℝ) (i : Fin N) : diagMat X i i = X i := by
  simp [diagMat]

theorem diagMat_apply {N : ℕ} (X : Fin N → ℝ) (i j : Fin N) :
    diagMat X i j = if i = j then X i else 0 := by
  simp [diagMat, Matrix.diagonal_apply]

@[simp]
theorem diagMat_zero (N : ℕ) : diagMat (0 : Fin N → ℝ) = 0 := by
  ext i j; simp [diagMat_apply]

@[simp]
theorem diagMat_ones (N : ℕ) : diagMat (onesVec N) = 1 := by
  ext i j; simp [diagMat_apply, Matrix.one_apply]

@[simp]
theorem diagMat_smul {N : ℕ} (c : ℝ) (X : Fin N → ℝ) : diagMat (c • X) = c • diagMat X := by
  ext i j; simp [diagMat_apply]

theorem diagMat_smul_ones {N : ℕ} (c : ℝ) :
    diagMat (c • onesVec N) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [diagMat_smul, diagMat_ones]

@[simp]
theorem diagMat_add {N : ℕ} (X Y : Fin N → ℝ) : diagMat (X + Y) = diagMat X + diagMat Y := by
  ext i j; by_cases h : i = j <;> simp [diagMat_apply, h]

@[simp]
theorem diagMat_mul {N : ℕ} (X Y : Fin N → ℝ) : diagMat X * diagMat Y = diagMat (X * Y) := by
  simp [diagMat, Matrix.diagonal_mul_diagonal]

@[simp]
theorem diagMat_pow {N : ℕ} (X : Fin N → ℝ) (k : ℕ) :
    diagMat X ^ k = diagMat (fun i ↦ X i ^ k) := by
  induction k with
  | zero => ext i j; simp [diagMat_apply, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih, diagMat_mul]
    ext i j; by_cases h : i = j <;> simp [diagMat_apply, h, pow_succ]

/-- Every diagonal matrix is symmetric. -/
theorem isSymm_diagMat {N : ℕ} (X : Fin N → ℝ) : (diagMat X).IsSymm :=
  Matrix.isSymm_diagonal X

/-- Any two diagonal matrices commute. -/
theorem commute_diagMat {N : ℕ} (X Y : Fin N → ℝ) : Commute (diagMat X) (diagMat Y) := by
  change diagMat X * diagMat Y = diagMat Y * diagMat X
  rw [diagMat_mul, diagMat_mul, mul_comm]

/-- Multiplying the diagonal matrix `diagMat X` by `onesVec N` recovers the vector `X`. -/
@[simp, grind =]
theorem diagMat_mulVec_ones {N : ℕ} (X : Fin N → ℝ) : diagMat X *ᵥ onesVec N = X := by
  ext i; simp [diagMat, Matrix.mulVec_diagonal]

/-- Multiplying any matrix on the right by `diagMat X` scales column `j` by `X j`. -/
theorem mul_diagMat_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) (i j : Fin N) :
    (A * diagMat X) i j = A i j * X j := by
  simp [diagMat, Matrix.mul_diagonal]

/-- Multiplying any matrix on the left by `diagMat X` scales row `i` by `X i`. -/
theorem diagMat_mul_apply {N : ℕ} (X : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (diagMat X * A) i j = X i * A i j := by
  simp [diagMat, Matrix.diagonal_mul]

/-- The arithmetic mean `⟨X⟩ = (1 / N) ∑_{j=1}^N X_j` of an extended state vector `X : Fin N → ℝ`.
-/
noncomputable def meanVal {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, X j

theorem meanVal_def {N : ℕ} (X : Fin N → ℝ) : meanVal X = (N : ℝ)⁻¹ * ∑ j : Fin N, X j := by rfl

@[simp]
theorem meanVal_zero (N : ℕ) : meanVal (0 : Fin N → ℝ) = 0 := by
  simp [meanVal]

@[simp]
theorem meanVal_ones (N : ℕ) [NeZero N] : meanVal (onesVec N) = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [meanVal, hN]

@[simp]
theorem meanVal_smul_ones {N : ℕ} [NeZero N] (c : ℝ) : meanVal (c • onesVec N) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [meanVal, hN]

theorem meanVal_add {N : ℕ} (X Y : Fin N → ℝ) : meanVal (X + Y) = meanVal X + meanVal Y := by
  simp [meanVal, Finset.sum_add_distrib, mul_add]

theorem meanVal_sub {N : ℕ} (X Y : Fin N → ℝ) : meanVal (X - Y) = meanVal X - meanVal Y := by
  simp [meanVal, Finset.sum_sub_distrib, mul_sub]

theorem meanVal_smul {N : ℕ} (c : ℝ) (X : Fin N → ℝ) : meanVal (c • X) = c * meanVal X := by
  simp [meanVal, ← Finset.mul_sum, mul_left_comm]

/-- The scalar observable projection `(1 / N) ∑_{j,k=1}^N Ω_{jk} X_k = (1 / N) 1ᵀ Ω X` associated
with an `N × N` projector `Ω`. -/
noncomputable def pedsProjection {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, Ω j k * X k

theorem pedsProjection_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) :
    pedsProjection Ω X = (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, Ω j k * X k := by rfl

/-- `pedsProjection Ω X` equals the arithmetic mean of `Ω *ᵥ X`. -/
theorem pedsProjection_eq_meanVal_mulVec {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) :
    pedsProjection Ω X = meanVal (Ω *ᵥ X) := by
  simp [pedsProjection, meanVal, Matrix.mulVec, dotProduct]

/-- Bundled `ℝ`-linear map form of `pedsProjection Ω`. -/
noncomputable def pedsProjectionLinearMap {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := pedsProjection Ω
  map_add' X Y := by simp [pedsProjection_eq_meanVal_mulVec, Matrix.mulVec_add, meanVal_add]
  map_smul' c X := by simp [pedsProjection_eq_meanVal_mulVec, Matrix.mulVec_smul, meanVal_smul]

@[simp, grind =]
theorem pedsProjectionLinearMap_apply {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) :
    pedsProjectionLinearMap Ω X = pedsProjection Ω X := by rfl

/-! ### Projection operators and the uniform mean-field projector -/

private lemma mul_one_sub_self_of_isIdempotentElem {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) : Ω * (1 - Ω) = 0 := by
  rw [mul_sub, mul_one, hΩ.eq, sub_self]

private lemma one_sub_self_mul_of_isIdempotentElem {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) : (1 - Ω) * Ω = 0 := by
  rw [sub_mul, one_mul, hΩ.eq, sub_self]

private lemma isIdempotentElem_one_sub {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) : IsIdempotentElem (1 - Ω) :=
  hΩ.one_sub

/-- An `N × N` projector `Ω` is *trivial* if it is idempotent and has full rank `N`. -/
def IsTrivialProjector {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsIdempotentElem Ω ∧ Ω.rank = N

theorem isTrivialProjector_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) :
    IsTrivialProjector Ω ↔ IsIdempotentElem Ω ∧ Ω.rank = N := by rfl

/-- Equivalent span characterization of `IsTrivialProjector`: `Ω` is idempotent and its column
space spans all of `Fin N → ℝ`. -/
theorem isTrivialProjector_iff_range_eq_top {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) :
    IsTrivialProjector Ω ↔ IsIdempotentElem Ω ∧ LinearMap.range Ω.mulVecLin = ⊤ := by
  rw [IsTrivialProjector, Matrix.rank]
  refine and_congr_right fun _ ↦ ?_
  have hfin : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun ℝ
  constructor
  · intro hr
    exact Submodule.eq_top_of_finrank_eq (hr.trans hfin.symm)
  · intro htop
    rw [htop, finrank_top, hfin]

/-- The identity matrix is the unique trivial `N × N` projector. -/
theorem isTrivialProjector_iff_eq_one {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) :
    IsTrivialProjector Ω ↔ Ω = 1 := by
  rw [isTrivialProjector_iff_range_eq_top]
  constructor
  · rintro ⟨hΩ, htop⟩
    ext i j
    have hj : (Pi.single j 1 : Fin N → ℝ) ∈ LinearMap.range Ω.mulVecLin := by
      rw [htop]; trivial
    rcases hj with ⟨v, hv⟩
    have hv_eq : Ω *ᵥ v = Pi.single j 1 := hv
    have hv' : Ω *ᵥ (Pi.single j 1) = Pi.single j 1 := by
      calc Ω *ᵥ (Pi.single j 1) = Ω *ᵥ (Ω *ᵥ v) := by rw [hv_eq]
        _ = (Ω * Ω) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = Ω *ᵥ v := by rw [hΩ.eq]
        _ = Pi.single j 1 := hv_eq
    have hij := congr_fun hv' i
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hij
  · rintro rfl
    refine ⟨IsIdempotentElem.one, ?_⟩
    rw [Matrix.mulVecLin_one, LinearMap.range_id]

/-- The *uniform mean-field projector* `Ω₁` of size `N × N` with every entry equal to `1 / N`. -/
noncomputable def uniformMeanFieldProj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

theorem uniformMeanFieldProj_def (N : ℕ) :
    uniformMeanFieldProj N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem uniformMeanFieldProj_apply (N : ℕ) (i j : Fin N) :
    uniformMeanFieldProj N i j = (N : ℝ)⁻¹ := by rfl

/-- The uniform mean-field projector is symmetric. -/
theorem isSymm_uniformMeanFieldProj (N : ℕ) : (uniformMeanFieldProj N).IsSymm := by
  ext i j; simp

@[simp]
theorem transpose_uniformMeanFieldProj (N : ℕ) :
    (uniformMeanFieldProj N)ᵀ = uniformMeanFieldProj N :=
  isSymm_uniformMeanFieldProj N

/-- For `N ≠ 0`, the uniform mean-field projector `Ω₁` is idempotent (`Ω₁² = Ω₁`). -/
theorem isIdempotentElem_uniformMeanFieldProj (N : ℕ) [NeZero N] :
    IsIdempotentElem (uniformMeanFieldProj N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j
  simp [Matrix.mul_apply, hN]

@[simp]
theorem uniformMeanFieldProj_mul_self (N : ℕ) [NeZero N] :
    uniformMeanFieldProj N * uniformMeanFieldProj N = uniformMeanFieldProj N :=
  (isIdempotentElem_uniformMeanFieldProj N).eq

theorem uniformMeanFieldProj_pow_succ (N : ℕ) [NeZero N] (k : ℕ) :
    uniformMeanFieldProj N ^ (k + 1) = uniformMeanFieldProj N :=
  (isIdempotentElem_uniformMeanFieldProj N).pow_succ_eq k

/-- Action of `uniformMeanFieldProj N` on any vector `X`: `Ω₁ *ᵥ X = ⟨X⟩ • 1`. -/
@[simp, grind =]
theorem uniformMeanFieldProj_mulVec {N : ℕ} (X : Fin N → ℝ) :
    uniformMeanFieldProj N *ᵥ X = meanVal X • onesVec N := by
  ext i
  simp [Matrix.mulVec, dotProduct, meanVal, Finset.mul_sum]

/-- `onesVec N` is fixed by `uniformMeanFieldProj N` when `N ≠ 0`. -/
theorem uniformMeanFieldProj_mulVec_ones (N : ℕ) [NeZero N] :
    uniformMeanFieldProj N *ᵥ onesVec N = onesVec N := by
  rw [uniformMeanFieldProj_mulVec, meanVal_ones, one_smul]

/-- The complement `1 - Ω₁` annihilates `onesVec N` when `N ≠ 0`. -/
@[simp]
theorem one_sub_uniformMeanFieldProj_mulVec_ones (N : ℕ) [NeZero N] :
    (1 - uniformMeanFieldProj N) *ᵥ onesVec N = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, uniformMeanFieldProj_mulVec_ones, sub_self]

/-- `(1 - Ω₁) *ᵥ X = X - ⟨X⟩ • 1`. -/
theorem one_sub_uniformMeanFieldProj_mulVec {N : ℕ} (X : Fin N → ℝ) :
    (1 - uniformMeanFieldProj N) *ᵥ X = X - meanVal X • onesVec N := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, uniformMeanFieldProj_mulVec]

/-- For `Ω₁`, `pedsProjection` coincides with the arithmetic mean `meanVal`. -/
@[simp]
theorem pedsProjection_uniformMeanFieldProj {N : ℕ} [NeZero N] (X : Fin N → ℝ) :
    pedsProjection (uniformMeanFieldProj N) X = meanVal X := by
  rw [pedsProjection_eq_meanVal_mulVec, uniformMeanFieldProj_mulVec, meanVal_smul_ones]

/-- Entrywise formula for `Ω₁ * diagMat X`: row `i`, column `j` equals `X_j / N`. -/
@[simp, grind =]
theorem uniformMeanFieldProj_mul_diagMat_apply {N : ℕ} (X : Fin N → ℝ) (i j : Fin N) :
    (uniformMeanFieldProj N * diagMat X) i j = (N : ℝ)⁻¹ * X j := by
  rw [mul_diagMat_apply, uniformMeanFieldProj_apply]

/-- Key sandwich identity `Ω₁ * diagMat X * Ω₁ = ⟨X⟩ • Ω₁` for the uniform mean-field projector. -/
theorem uniformMeanFieldProj_mul_diagMat_mul_self {N : ℕ} (X : Fin N → ℝ) :
    uniformMeanFieldProj N * diagMat X * uniformMeanFieldProj N =
      meanVal X • uniformMeanFieldProj N := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, uniformMeanFieldProj_apply, meanVal_def]
  simp_rw [uniformMeanFieldProj_mul_diagMat_apply, uniformMeanFieldProj_apply]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Power collapse `(Ω₁ * diagMat X)^{k+1} = ⟨X⟩^k • (Ω₁ * diagMat X)` for all `k : ℕ`. -/
theorem pow_succ_uniformMeanFieldProj_mul_diagMat {N : ℕ} (X : Fin N → ℝ) (k : ℕ) :
    (uniformMeanFieldProj N * diagMat X) ^ (k + 1) =
      meanVal X ^ k • (uniformMeanFieldProj N * diagMat X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (uniformMeanFieldProj N * diagMat X) ^ (k + 2)
        = (uniformMeanFieldProj N * diagMat X) ^ (k + 1) *
            (uniformMeanFieldProj N * diagMat X) := pow_succ _ (k + 1)
      _ = meanVal X ^ k • ((uniformMeanFieldProj N * diagMat X * uniformMeanFieldProj N) *
            diagMat X) := by
          rw [ih, smul_mul_assoc]
          congr 1
          simp only [Matrix.mul_assoc]
      _ = meanVal X ^ (k + 1) • (uniformMeanFieldProj N * diagMat X) := by
          rw [uniformMeanFieldProj_mul_diagMat_mul_self, smul_mul_assoc, smul_smul, pow_succ]

/-- Explicit `2 × 2` square formula `(Ω₁ X)²_{ij} = (1 / 4) * X_j * (X_0 + X_1) =
⟨X⟩ (Ω₁ X)_{ij}`. -/
theorem uniformMeanFieldProj_mul_diagMat_sq_fin_two (X : Fin 2 → ℝ) (i j : Fin 2) :
    ((uniformMeanFieldProj 2 * diagMat X) ^ 2) i j = (4⁻¹ : ℝ) * (X j * (X 0 + X 1)) ∧
      ((uniformMeanFieldProj 2 * diagMat X) ^ 2) i j =
        meanVal X * (uniformMeanFieldProj 2 * diagMat X) i j := by
  have hpow := pow_succ_uniformMeanFieldProj_mul_diagMat X 1
  have hij : ((uniformMeanFieldProj 2 * diagMat X) ^ 2) i j =
      meanVal X * (uniformMeanFieldProj 2 * diagMat X) i j := by
    simpa [pow_one] using congr_fun (congr_fun hpow i) j
  refine ⟨?_, hij⟩
  rw [hij, meanVal_def, Fin.sum_univ_two, uniformMeanFieldProj_mul_diagMat_apply]
  norm_num
  ring

/-- Action of `(Ω₁ * diagMat X)^k` on `onesVec N`: equals `⟨X⟩^k • onesVec N` for every `k : ℕ`. -/
theorem pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones {N : ℕ}
    (X : Fin N → ℝ) (k : ℕ) :
    ((uniformMeanFieldProj N * diagMat X) ^ k) *ᵥ onesVec N = meanVal X ^ k • onesVec N := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ_uniformMeanFieldProj_mul_diagMat, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      diagMat_mulVec_ones, uniformMeanFieldProj_mulVec, smul_smul, pow_succ]

/-! ### Extended variable orderings -/

/-- A PEDS *variable ordering* on `m` extended variables is a family of real weights indexed by
permutations `σ ∈ Equiv.Perm (Fin m)` whose sum over the symmetric group equals `1`. -/
@[ext]
structure VariableOrdering (m : ℕ) where
  /-- Permutation weight `o_{σ(1)⋯σ(m)}`. -/
  weights : Equiv.Perm (Fin m) → ℝ
  /-- Normalization `∑_{σ ∈ S(m)} o_σ = 1`. -/
  sum_weights : ∑ σ : Equiv.Perm (Fin m), weights σ = 1

/-- Ordered matrix product `(Ω X_{σ(1)})^{α_{σ(1)}} ⋯ (Ω X_{σ(m)})^{α_{σ(m)}}` for a single
permutation `σ`. -/
def matrixFactorProduct {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin N) (Fin N) ℝ :=
  (List.ofFn fun r : Fin m ↦ (Ω * diagMat (X (σ r))) ^ α (σ r)).prod

theorem matrixFactorProduct_def {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct Ω X α σ =
      (List.ofFn fun r : Fin m ↦ (Ω * diagMat (X (σ r))) ^ α (σ r)).prod := by rfl

@[simp]
theorem matrixFactorProduct_zero_exp {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct Ω X (fun _ ↦ 0) σ = 1 := by
  simp [matrixFactorProduct]

/-- Ordered matrix monomial `{(Ω X₁)^{α₁} ⋯ (Ω Xₘ)^{αₘ}}_S` weighted by `S : VariableOrdering m`.
-/
def orderedMatrixMonomial {m N : ℕ} (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ σ : Equiv.Perm (Fin m), S.weights σ • matrixFactorProduct Ω X α σ

theorem orderedMatrixMonomial_def {m N : ℕ} (S : VariableOrdering m)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial S Ω X α =
      ∑ σ : Equiv.Perm (Fin m), S.weights σ • matrixFactorProduct Ω X α σ := by rfl

@[simp]
theorem orderedMatrixMonomial_zero_exp {m N : ℕ} (S : VariableOrdering m)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) :
    orderedMatrixMonomial S Ω X (fun _ ↦ 0) = 1 := by
  simp [orderedMatrixMonomial, ← Finset.sum_smul, S.sum_weights]

/-- The *standard ordering* places weight `1` on the identity permutation and `0` on all other
permutations. -/
def standardOrdering (m : ℕ) : VariableOrdering m where
  weights σ := if σ = 1 then 1 else 0
  sum_weights := by simp

@[simp, grind =]
theorem standardOrdering_weights {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (standardOrdering m).weights σ = if σ = 1 then 1 else 0 := by rfl

/-- Under `standardOrdering`, `orderedMatrixMonomial` evaluates to the unpermuted matrix product
`(Ω X₁)^{α₁} ⋯ (Ω Xₘ)^{αₘ}`. -/
@[simp]
theorem orderedMatrixMonomial_standardOrdering {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial (standardOrdering m) Ω X α =
      (List.ofFn fun r : Fin m ↦ (Ω * diagMat (X r)) ^ α r).prod := by
  simp [orderedMatrixMonomial, standardOrdering, matrixFactorProduct]

/-- Normalization `(1 / m!) ∑_{σ ∈ S(m)} 1 = 1` for the balanced ordering. -/
theorem sum_balanced_weights (m : ℕ) :
    ∑ _σ : Equiv.Perm (Fin m), ((m.factorial : ℝ))⁻¹ = 1 := by
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [Fintype.card_perm, Fintype.card_fin, hfac]

/-- The *balanced ordering* assigns equal weight `1 / m!` to every permutation in `S(m)`. -/
noncomputable def balancedOrdering (m : ℕ) : VariableOrdering m where
  weights _ := ((m.factorial : ℝ))⁻¹
  sum_weights := sum_balanced_weights m

@[simp, grind =]
theorem balancedOrdering_weights {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (balancedOrdering m).weights σ = ((m.factorial : ℝ))⁻¹ := by rfl

theorem orderedMatrixMonomial_balancedOrdering {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial (balancedOrdering m) Ω X α =
      ((m.factorial : ℝ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin m), matrixFactorProduct Ω X α σ := by
  simp [orderedMatrixMonomial, Finset.smul_sum]

/-- Any permutation-invariant map `M` satisfies `∑_{σ ∈ S(m)} o_σ • M(a ∘ σ) = M(a)` for every
ordering `S`. -/
theorem sum_weights_perm_invariant {α_val V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (S : VariableOrdering m) (M : (Fin m → α_val) → V) (a : Fin m → α_val)
    (hM : ∀ σ : Equiv.Perm (Fin m), M (a ∘ σ) = M a) :
    ∑ σ : Equiv.Perm (Fin m), S.weights σ • M (a ∘ σ) = M a := by
  simp_rw [hM, ← Finset.sum_smul, S.sum_weights, one_smul]

/-- Two-variable ordering with weights `o_{12} = a` and `o_{21} = b` (`a + b = 1`). -/
def twoVarOrdering (a b : ℝ) (hab : a + b = 1) : VariableOrdering 2 where
  weights σ := if σ = 1 then a else b
  sum_weights := by
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    rw [hcard, Finset.sum_pair hne]
    simpa [hne.symm] using hab

/-- Explicit two-variable ordered monomial formula
`{(Ω X₀)^{α₀} (Ω X₁)^{α₁}}_S = a (Ω X₀)^{α₀} (Ω X₁)^{α₁} + b (Ω X₁)^{α₁} (Ω X₀)^{α₀}`. -/
theorem orderedMatrixMonomial_twoVarOrdering {N : ℕ} (a b : ℝ) (hab : a + b = 1)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin 2 → Fin N → ℝ) (α : Fin 2 → ℕ) :
    orderedMatrixMonomial (twoVarOrdering a b hab) Ω X α =
      a • ((Ω * diagMat (X 0)) ^ α 0 * (Ω * diagMat (X 1)) ^ α 1) +
        b • ((Ω * diagMat (X 1)) ^ α 1 * (Ω * diagMat (X 0)) ^ α 0) := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [orderedMatrixMonomial_def, hcard, Finset.sum_pair hne]
  simp [twoVarOrdering, hne.symm, matrixFactorProduct, List.ofFn_succ]

private lemma list_prod_diagMat {N : ℕ} {ι : Type*} (l : List ι) (f : ι → Fin N → ℝ) :
    (l.map fun r ↦ diagMat (f r)).prod = diagMat (fun s ↦ (l.map fun r ↦ f r s).prod) := by
  induction l with
  | nil => simp [← diagMat_ones, onesVec_def]
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, ih, diagMat_mul]
    rfl

/-- For the trivial projector `Ω = 1`, every ordered matrix monomial collapses to the commuting
diagonal product `X₁^{α₁} ⋯ Xₘ^{αₘ}` regardless of the ordering `S`. -/
theorem orderedMatrixMonomial_one {m N : ℕ} (S : VariableOrdering m)
    (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial S 1 X α = diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by
  have hfac : ∀ σ : Equiv.Perm (Fin m),
      matrixFactorProduct 1 X α σ = diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by
    intro σ
    rw [matrixFactorProduct]
    have hmap : (List.ofFn fun r : Fin m ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) *
          diagMat (X (σ r))) ^ α (σ r)) =
        (List.finRange m).map (fun r ↦ diagMat (fun s ↦ X (σ r) s ^ α (σ r))) := by
      rw [List.ofFn_eq_map]
      refine List.map_congr_left fun r _ ↦ ?_
      rw [one_mul, diagMat_pow]
    rw [hmap, list_prod_diagMat]
    congr 1; ext s
    have hfn : List.map ((fun r : Fin m ↦ X (σ r) s ^ α (σ r))) (List.finRange m) =
        List.ofFn (fun r : Fin m ↦ X (σ r) s ^ α (σ r)) := (List.ofFn_eq_map).symm
    rw [hfn, List.prod_ofFn]
    exact Equiv.prod_comp σ (fun r ↦ X r s ^ α r)
  simp_rw [orderedMatrixMonomial, hfac, ← Finset.sum_smul, S.sum_weights, one_smul]

private lemma list_prod_eq_single_of_forall_ne_one {M : Type*} [Monoid M] {ι : Type*}
    (l : List ι) (hl : l.Nodup) (r₀ : ι) (hr₀ : r₀ ∈ l) (f : ι → M)
    (hf : ∀ r, r ≠ r₀ → f r = 1) : (l.map f).prod = f r₀ := by
  induction l with
  | nil => cases hr₀
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hr₀ with rfl | hmem
    · have htl : (tl.map f).prod = 1 := List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact hf r fun h ↦ hl.1 (h ▸ hr)
      rw [htl, mul_one]
    · rw [hf a (fun h ↦ hl.1 (h ▸ hmem)), one_mul, ih hl.2 hmem]

/-- When `m ≠ 0`, every ordered matrix monomial collapses to the commuting diagonal product
`X₁^{α₁} ⋯ Xₘ^{αₘ}` for all `X` and `α` if and only if `Ω = 1`. -/
theorem orderedMatrixMonomial_eq_diagMat_iff_eq_one {m N : ℕ} [NeZero m] (S : VariableOrdering m)
    (Ω : Matrix (Fin N) (Fin N) ℝ) :
    (∀ (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ),
      orderedMatrixMonomial S Ω X α = diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r)) ↔ Ω = 1 := by
  refine ⟨fun h ↦ ?_, fun h X α ↦ h ▸ orderedMatrixMonomial_one S X α⟩
  let r₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hspec := h (fun _ ↦ onesVec N) (Pi.single r₀ 1)
  have hfac : ∀ σ : Equiv.Perm (Fin m),
      matrixFactorProduct Ω (fun _ ↦ onesVec N) (Pi.single r₀ 1) σ = Ω := fun σ ↦ by
    rw [matrixFactorProduct_def, List.ofFn_eq_map]
    have hmem : σ.symm r₀ ∈ List.finRange m := List.mem_finRange _
    rw [list_prod_eq_single_of_forall_ne_one (List.finRange m) (List.nodup_finRange m)
      (σ.symm r₀) hmem _ fun r hr ↦ by
        have hne : σ r ≠ r₀ := fun heq ↦ hr (σ.symm_apply_apply r ▸ heq ▸ rfl)
        simp [Pi.single_eq_of_ne hne]]
    simp [diagMat_ones]
  rw [orderedMatrixMonomial_def] at hspec
  simp_rw [hfac, ← Finset.sum_smul, S.sum_weights, one_smul, onesVec_apply, one_pow,
    Finset.prod_const_one, ← onesVec_def, diagMat_ones] at hspec
  exact hspec

/-! ### Decay functions and `Ω`-eligibility -/

/-- The *standard decay function* `G(Ω; X) = -α (I - Ω) X`. -/
def standardDecay {N : ℕ} (α : ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  -α • ((1 - Ω) *ᵥ X)

theorem standardDecay_def {N : ℕ} (α : ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) :
    standardDecay α Ω X = -α • ((1 - Ω) *ᵥ X) := by rfl

@[simp]
theorem standardDecay_one {N : ℕ} (α : ℝ) (X : Fin N → ℝ) :
    standardDecay α (1 : Matrix (Fin N) (Fin N) ℝ) X = 0 := by
  simp [standardDecay]

@[simp]
theorem mulVec_standardDecay_of_isIdempotentElem {N : ℕ} (α : ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (X : Fin N → ℝ) :
    Ω *ᵥ standardDecay α Ω X = 0 := by
  rw [standardDecay, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_one_sub_self_of_isIdempotentElem hΩ, Matrix.zero_mulVec, smul_zero]

/-- Generalized diagonal decay function (Generalization A): `G_A(Ω; X) = -D (I - Ω) X`. -/
def generalizedDecayA {N : ℕ} (D : Fin N → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) : Fin N → ℝ :=
  -((diagMat D * (1 - Ω)) *ᵥ X)

theorem generalizedDecayA_def {N : ℕ} (D : Fin N → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) :
    generalizedDecayA D Ω X = -((diagMat D * (1 - Ω)) *ᵥ X) := by rfl

/-- Generalized projected diagonal decay function (Generalization B):
`G_B(Ω; X) = -(I - Ω) D (I - Ω) X`. -/
def generalizedDecayB {N : ℕ} (D : Fin N → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) : Fin N → ℝ :=
  -(((1 - Ω) * diagMat D * (1 - Ω)) *ᵥ X)

theorem generalizedDecayB_def {N : ℕ} (D : Fin N → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) :
    generalizedDecayB D Ω X = -(((1 - Ω) * diagMat D * (1 - Ω)) *ᵥ X) := by rfl

/-- When all diagonal entries of `D` equal `α`, `generalizedDecayA` reduces to `standardDecay`. -/
@[simp]
theorem generalizedDecayA_const {N : ℕ} (α : ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → ℝ) :
    generalizedDecayA (fun _ ↦ α) Ω X = standardDecay α Ω X := by
  have hD : diagMat (fun _ : Fin N ↦ α) = α • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; simp [diagMat_apply, Matrix.one_apply]
  rw [generalizedDecayA, hD, smul_mul_assoc, one_mul, Matrix.smul_mulVec, ← neg_smul,
    standardDecay]

/-- When all diagonal entries of `D` equal `α` and `Ω` is idempotent, `generalizedDecayB` reduces
to `standardDecay`. -/
theorem generalizedDecayB_const {N : ℕ} (α : ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (X : Fin N → ℝ) :
    generalizedDecayB (fun _ ↦ α) Ω X = standardDecay α Ω X := by
  have hD : diagMat (fun _ : Fin N ↦ α) = α • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; simp [diagMat_apply, Matrix.one_apply]
  rw [generalizedDecayB, hD, mul_smul_comm, mul_one, smul_mul_assoc,
    (isIdempotentElem_one_sub hΩ).eq, Matrix.smul_mulVec, ← neg_smul, standardDecay]

/-- A decay function `G` is *`Ω`-eligible* if along every trajectory `X : ℝ → ℝ^N` whose
complementary mode `X_c(t) = (I - Ω) X(t)` satisfies `dX_c/dt = (I - Ω) G(X(t))`, both
`Ω G(X(t)) → 0` and `X_c(t) → 0` as `t → +∞`. -/
def IsOmegaEligible {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ X : ℝ → (Fin N → ℝ),
    (∀ t : ℝ, HasDerivAt (fun s ↦ (1 - Ω) *ᵥ X s) ((1 - Ω) *ᵥ G (X t)) t) →
      Tendsto (fun t ↦ Ω *ᵥ G (X t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (1 - Ω) *ᵥ X t) atTop (𝓝 0)

theorem isOmegaEligible_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsOmegaEligible Ω G ↔
      ∀ X : ℝ → (Fin N → ℝ),
        (∀ t : ℝ, HasDerivAt (fun s ↦ (1 - Ω) *ᵥ X s) ((1 - Ω) *ᵥ G (X t)) t) →
          Tendsto (fun t ↦ Ω *ᵥ G (X t)) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ (1 - Ω) *ᵥ X t) atTop (𝓝 0) := by rfl

end Papers.arxiv_2201_02355
