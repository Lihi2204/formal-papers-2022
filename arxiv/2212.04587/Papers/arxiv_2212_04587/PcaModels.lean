module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# PCA-Based Data-Constructed QoI Maps (`arXiv:2212.04587`)

This module formalizes Section 5 of Michael Pilosov, Carlos
del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with
Maximal Updated Densities* (`arXiv:2212.04587`, `main.tex`).
The Section 6 spatial and temporal applications (`PoissonExample`, `AdcircExample`) live in
`Papers/arxiv_2212_04587/PcaApplications.lean`.

## Main declarations

- **PCA data-constructed QoI maps and spectral properties (Section 5)**:
  - `Papers.arxiv_2212_04587.zScoredResidualMatrix`: Z-scored simulation residual matrix
    `X_{k,i} = (M_{k,i} - d_i) / σ_i`.
  - `Papers.arxiv_2212_04587.pcaTransform`: PCA change-of-basis transformation `Y = X * P`.
  - `Papers.arxiv_2212_04587.pcaMap`: PCA-based Quantity of Interest map `Q_{PCA}` using `m`
    principal component columns.
  - `Papers.arxiv_2212_04587.pcaMap_eq_toEuclideanLin`,
    `Papers.arxiv_2212_04587.pcaTransform_zScoredResidualMatrix_apply`: linear Euclidean
    representation of `pcaMap` via `Pᵀ.toEuclideanLin` and consistency with `pcaTransform` on
    sample rows.
  - `Papers.arxiv_2212_04587.exists_svd_diagonalizes_transpose_mul`: every real `s × n` matrix
    admits an orthogonal right singular matrix `V ∈ O(n)` diagonalizing `Xᵀ * X` to the squared
    nonnegative decreasing singular values.
  - `Papers.arxiv_2212_04587.exists_svd_V_not_diagonalizes_mul_transpose`: concrete `2 × 2`
    witness showing the right singular matrix `V` from `X = U * Σ * Vᵀ` does not diagonalize
    `X * Xᵀ` in general.
  - `Papers.arxiv_2212_04587.pcaTransform_transpose_mul_self`,
    `Papers.arxiv_2212_04587.exists_pcaTransform_orthogonal_cols`: orthogonality of the
    transformed principal component score columns (`Yᵀ * Y = diagonal (fun i ↦ svals i ^ 2)`,
    line 1194).
  - `Papers.arxiv_2212_04587.pca_column_perm_invariance`,
    `Papers.arxiv_2212_04587.pcaMap_perm_invariance`: permuting columns of `X` conjugates
    `Xᵀ * X` and preserves all sorted eigenvalues `eigenvalues₀`, and `pcaMap` is invariant under
    arbitrary measurement orderings `π : Equiv.Perm (Fin n)` (lines 1214, 1237).
  - `Papers.arxiv_2212_04587.hasLaw_pcaMap_covariance`, `Papers.arxiv_2212_04587.hasLaw_pcaMap`,
    `Papers.arxiv_2212_04587.hasLaw_pcaMap_eval`: under independent additive `N(0, σ_i^2)`
    datum noise at `lam_true`, `pcaMap` has law `multivariateGaussian 0 (Pᵀ * P)` (hence
    standard multivariate Gaussian `N(0, I_m)` when `Pᵀ * P = 1`, with `N(0, 1)` marginals).

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:PCA}`, lines 1188–1243): `\label{eq:pca}`, orthogonal principal
    component scores (line 1194), SVD covariance
    diagonalization, observed `N(0, 1)` law (line 1236), and measurement ordering invariance
    (lines 1214, 1237).

## Formalization Notes

- **Section 5, line 1209 (`arXiv:2212.04587`)**: With `X ∈ ℝ^{s × n}` (`s` samples, `n`
  features) and `P ∈ ℝ^{n × n}` whose columns are the right singular vectors `V` in `X = U Σ Vᵀ`
  (lines 1200, 1208, 1210), the text writes that `P` diagonalizes `C_X = X Xᵀ`. In fact, `V`
  diagonalizes `Xᵀ X ∈ ℝ^{n × n}`
  (`Papers.arxiv_2212_04587.exists_svd_diagonalizes_transpose_mul`), whereas
  `X Xᵀ ∈ ℝ^{s × s}` does not match the size of `P` when `s ≠ n` and need not be diagonalized by
  `V` even when `s = n`
  (`Papers.arxiv_2212_04587.exists_svd_V_not_diagonalizes_mul_transpose`).
- **Section 5, line 1215 (`arXiv:2212.04587`)**: The text writes `𝒩(0, σ_i)` for the
  measurement noise distribution while dividing by `σ_i` in `\label{eq:matrix_res}` and
  `\label{eq:q_pca}` to obtain unit-variance `𝒩(0, 1)` components (line 1236). Consistent with
  `\label{eq:obs_data_error}` (`ξ_i ~ N(0, σ_j^2)`), `σ_i` denotes the standard deviation, so the
  variance parameter is `σ_i^2`.
-/

public section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped NNReal

/-! ### Section 5: Z-Scored Residuals, PCA Transformation, and $Q_{\mathrm{PCA}}$ -/

section PCADefs

/-- Z-scored residual matrix `X_{k,i} = (M_{sim,k,i} - d_i) / σ_i` formed from `s` simulated
samples of `n` data points. -/
noncomputable def zScoredResidualMatrix {s n : ℕ} (M_sim : Fin s → Fin n → ℝ) (d σ : Fin n → ℝ) :
    Matrix (Fin s) (Fin n) ℝ :=
  Matrix.of fun k i ↦ (M_sim k i - d i) / σ i

/-- Definitional expansion of `zScoredResidualMatrix`. -/
theorem zScoredResidualMatrix_def {s n : ℕ} (M_sim : Fin s → Fin n → ℝ) (d σ : Fin n → ℝ) :
    zScoredResidualMatrix M_sim d σ = Matrix.of fun k i ↦ (M_sim k i - d i) / σ i := by
  unfold zScoredResidualMatrix
  rfl

@[simp, grind =]
theorem zScoredResidualMatrix_apply {s n : ℕ} (M_sim : Fin s → Fin n → ℝ) (d σ : Fin n → ℝ)
    (k : Fin s) (i : Fin n) :
    zScoredResidualMatrix M_sim d σ k i = (M_sim k i - d i) / σ i := by
  unfold zScoredResidualMatrix
  rfl

/-- Continuity of `zScoredResidualMatrix` in the simulated sample array `M_sim`. -/
@[fun_prop]
theorem continuous_zScoredResidualMatrix_sim {s n : ℕ} (d σ : Fin n → ℝ) :
    Continuous fun M_sim : Fin s → Fin n → ℝ ↦ zScoredResidualMatrix M_sim d σ := by
  rw [show (fun M_sim : Fin s → Fin n → ℝ ↦ zScoredResidualMatrix M_sim d σ) =
      fun M_sim k i ↦ (M_sim k i - d i) / σ i from by
    funext M_sim k i
    exact zScoredResidualMatrix_apply M_sim d σ k i]
  refine continuous_pi fun k ↦ continuous_pi fun i ↦ ?_
  fun_prop

/-- Continuity of `zScoredResidualMatrix` in the observation datum vector `d`. -/
@[fun_prop]
theorem continuous_zScoredResidualMatrix_data {s n : ℕ} (M_sim : Fin s → Fin n → ℝ)
    (σ : Fin n → ℝ) :
    Continuous fun d : Fin n → ℝ ↦ zScoredResidualMatrix M_sim d σ := by
  rw [show (fun d : Fin n → ℝ ↦ zScoredResidualMatrix M_sim d σ) =
      fun d k i ↦ (M_sim k i - d i) / σ i from by
    funext d k i
    exact zScoredResidualMatrix_apply M_sim d σ k i]
  refine continuous_pi fun k ↦ continuous_pi fun i ↦ ?_
  fun_prop

/-- Measurability of `zScoredResidualMatrix` in the observation datum vector `d`. -/
@[fun_prop]
theorem measurable_zScoredResidualMatrix_data {s n : ℕ} (M_sim : Fin s → Fin n → ℝ)
    (σ : Fin n → ℝ) :
    Measurable fun d : Fin n → ℝ ↦ zScoredResidualMatrix M_sim d σ :=
  (continuous_zScoredResidualMatrix_data M_sim σ).measurable

/-- PCA change-of-basis transformation `Y = X * P`. -/
def pcaTransform {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin s) (Fin n) ℝ :=
  X * P

/-- Definitional expansion of `pcaTransform`. -/
theorem pcaTransform_def {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    pcaTransform X P = X * P := by
  unfold pcaTransform
  rfl

@[simp, grind =]
theorem pcaTransform_apply {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (k : Fin s) (l : Fin n) :
    pcaTransform X P k l = ∑ i : Fin n, X k i * P i l :=
  Matrix.mul_apply (M := X) (N := P)

/-- Continuity of `pcaTransform` in the data matrix `X`. -/
@[fun_prop]
theorem continuous_pcaTransform {s n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun X : Matrix (Fin s) (Fin n) ℝ ↦ pcaTransform X P := by
  refine continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
  simp only [pcaTransform_apply]
  fun_prop

/-- PCA-constructed Quantity of Interest map `Q_{PCA}` taking `m` principal component columns
`P : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def pcaMap {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (d σ : Fin n → ℝ) (lam : Λ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l ↦ ∑ i : Fin n, P i l * ((M_eval lam i - d i) / σ i)

/-- Definitional expansion of `pcaMap`. -/
theorem pcaMap_def {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (d σ : Fin n → ℝ) (lam : Λ) :
    pcaMap P M_eval d σ lam =
      WithLp.toLp 2 fun l ↦ ∑ i : Fin n, P i l * ((M_eval lam i - d i) / σ i) := by
  unfold pcaMap
  rfl

@[simp, grind =]
theorem pcaMap_apply {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (d σ : Fin n → ℝ) (lam : Λ) (l : Fin m) :
    pcaMap P M_eval d σ lam l = ∑ i : Fin n, P i l * ((M_eval lam i - d i) / σ i) := by
  unfold pcaMap
  rfl

/-- Expressing `pcaMap` as the Euclidean linear action of `Pᵀ` on the Z-scored residual vector. -/
theorem pcaMap_eq_toEuclideanLin {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (d σ : Fin n → ℝ) (lam : Λ) :
    pcaMap P M_eval d σ lam =
      Pᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ (M_eval lam i - d i) / σ i) := by
  ext l
  simp [pcaMap_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Consistency between `pcaTransform` of `zScoredResidualMatrix` and `pcaMap` evaluated on sample
rows when `m = n`. -/
theorem pcaTransform_zScoredResidualMatrix_apply {s n : ℕ}
    (M_sim : Fin s → Fin n → ℝ) (d σ : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin s) (l : Fin n) :
    pcaTransform (zScoredResidualMatrix M_sim d σ) P k l = pcaMap P M_sim d σ k l := by
  simp only [pcaTransform_apply, zScoredResidualMatrix_apply, pcaMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Continuity of `pcaMap` in the parameter `lam` when `M_eval` is continuous. -/
@[fun_prop]
theorem continuous_pcaMap {Λ : Type*} [TopologicalSpace Λ] {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) ℝ) {M_eval : Λ → Fin n → ℝ} (hM : Continuous M_eval)
    (d σ : Fin n → ℝ) :
    Continuous (pcaMap P M_eval d σ) := by
  rw [show pcaMap P M_eval d σ =
      fun lam ↦ WithLp.toLp 2 fun l ↦ ∑ i : Fin n, P i l * ((M_eval lam i - d i) / σ i) from
    funext fun lam ↦ pcaMap_def P M_eval d σ lam]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun l ↦ ?_)
  fun_prop

/-- Measurability of `pcaMap` in the parameter `lam` when `M_eval` is measurable. -/
@[fun_prop]
theorem measurable_pcaMap {Λ : Type*} [MeasurableSpace Λ] {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) ℝ) {M_eval : Λ → Fin n → ℝ} (hM : Measurable M_eval)
    (d σ : Fin n → ℝ) :
    Measurable (pcaMap P M_eval d σ) := by
  rw [show pcaMap P M_eval d σ =
      fun lam ↦ WithLp.toLp 2 fun l ↦ ∑ i : Fin n, P i l * ((M_eval lam i - d i) / σ i) from
    funext fun lam ↦ pcaMap_def P M_eval d σ lam]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (Measurable.of_eval fun l ↦ ?_)
  fun_prop

/-- Continuity of `pcaMap` with respect to the observation datum vector `d`. -/
@[fun_prop]
theorem continuous_pcaMap_data {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (σ : Fin n → ℝ) (lam : Λ) :
    Continuous fun d : Fin n → ℝ ↦ pcaMap P M_eval d σ lam := by
  simp only [pcaMap_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun l ↦ ?_)
  fun_prop

/-- Measurability of `pcaMap` with respect to the observation datum vector `d`. -/
@[fun_prop]
theorem measurable_pcaMap_data {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (σ : Fin n → ℝ) (lam : Λ) :
    Measurable fun d : Fin n → ℝ ↦ pcaMap P M_eval d σ lam :=
  (continuous_pcaMap_data P M_eval σ lam).measurable

end PCADefs

/-! ### Section 5: SVD Diagonalization of $X^\top X$, Permutation Invariance, and Gaussian Law -/

section PCATheorems

/-- For any real `s × n` matrix `X`, there exist an orthogonal matrix
`V ∈ Matrix.orthogonalGroup (Fin n) ℝ` (from the SVD `X = U * Σ * Vᵀ`) and nonnegative
decreasing singular values `svals : Fin n → ℝ` (zero-padded when `s < n`) such that
`Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun i ↦ svals i ^ 2)`. Note that `V` diagonalizes
`Xᵀ * X`, not `X * Xᵀ` in general. -/
theorem exists_svd_diagonalizes_transpose_mul {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (svals : Fin n → ℝ),
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 ≤ svals i) ∧ Antitone svals ∧
        Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun i ↦ svals i ^ 2) := by
  obtain ⟨D, hU, hV, hs_nonneg, hs_anti, hX⟩ := Matrix.exists_fullSVD X
  let svals : Fin n → ℝ := fun i ↦
    if hi : i.1 < min s n then D.s ⟨i.1, hi⟩ else 0
  have hsvals_nonneg : ∀ i, 0 ≤ svals i := by
    intro i
    dsimp only [svals]
    split_ifs with hi
    · exact hs_nonneg ⟨i.1, hi⟩
    · exact le_rfl
  have hsvals_anti : Antitone svals := by
    intro i j hij
    dsimp only [svals]
    by_cases hi : i.1 < min s n <;> by_cases hj : j.1 < min s n
    · simp only [hi, ↓reduceDIte, hj]
      exact hs_anti (show (⟨i.1, hi⟩ : Fin (min s n)) ≤ ⟨j.1, hj⟩ from hij)
    · simp only [hi, ↓reduceDIte, hj]
      exact hs_nonneg ⟨i.1, hi⟩
    · exfalso
      exact hi (lt_of_le_of_lt hij hj)
    · simp only [hi, ↓reduceDIte, hj, le_rfl]
  have hsigma : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal (fun i ↦ svals i ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      by_cases hi : i.1 < min s n
      · have his : i.1 < s := lt_of_lt_of_le hi (min_le_left s n)
        rw [Finset.sum_eq_single ⟨i.1, his⟩]
        · simp [svals, his, Matrix.FullSVD.sigmaMatrix_apply, sq]
        · intro k _ hki
          have hne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
          simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have hsi : ¬ i.1 < s := fun his ↦ hi (Nat.lt_min.2 ⟨his, i.2⟩)
        have hsum : ∑ k : Fin s, D.sigmaMatrixᵀ i k * D.sigmaMatrix k i = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : k.1 ≠ i.1 := fun h ↦ hsi (h ▸ k.2)
          simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, hne]
        simp only [svals, hi, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact hsum
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases hki : k.1 = i.1
      · have hkj : k.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hki.symm.trans h))
        simp [Matrix.FullSVD.sigmaMatrix_apply, hkj]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hki]
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin s) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hdiag : D.Vᵀ * (Xᵀ * X) * D.V = Matrix.diagonal (fun i ↦ svals i ^ 2) := by
    rw [hX, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [hVgram, Matrix.mul_one, ← Matrix.mul_assoc D.Uᵀ D.U, hUgram, Matrix.one_mul,
      ← Matrix.mul_assoc D.Vᵀ D.V, hVgram, Matrix.one_mul, hsigma]
  exact ⟨D.V, svals, hV, hsvals_nonneg, hsvals_anti, hdiag⟩

/-- Uncorrelated/orthogonal principal component score columns: when `V` diagonalizes `Xᵀ * X` via
`Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun i ↦ svals i ^ 2)`, the transformed matrix
`Y = pcaTransform X V = X * V` satisfies `Yᵀ * Y = Matrix.diagonal (fun i ↦ svals i ^ 2)`
(line 1194). -/
theorem pcaTransform_transpose_mul_self {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (svals : Fin n → ℝ)
    (hdiag : Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun i ↦ svals i ^ 2)) :
    (pcaTransform X V)ᵀ * (pcaTransform X V) = Matrix.diagonal (fun i ↦ svals i ^ 2) := by
  rw [pcaTransform_def, Matrix.transpose_mul, ← Matrix.mul_assoc (Vᵀ * Xᵀ) X V,
    Matrix.mul_assoc Vᵀ Xᵀ X]
  exact hdiag

/-- Existence of an orthogonal principal-component basis `V ∈ Matrix.orthogonalGroup (Fin n) ℝ`
yielding uncorrelated/orthogonal score columns `Y = pcaTransform X V` with nonincreasing column
norms `svals` (line 1194). -/
theorem exists_pcaTransform_orthogonal_cols {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (svals : Fin n → ℝ),
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 ≤ svals i) ∧ Antitone svals ∧
        (pcaTransform X V)ᵀ * (pcaTransform X V) = Matrix.diagonal (fun i ↦ svals i ^ 2) := by
  obtain ⟨V, svals, hV, hs_nonneg, hs_anti, hdiag⟩ := exists_svd_diagonalizes_transpose_mul X
  exact ⟨V, svals, hV, hs_nonneg, hs_anti, pcaTransform_transpose_mul_self X V svals hdiag⟩

/-- Counterexample showing that for a `2 × 2` matrix `X = U * diagonal svals * Vᵀ` in SVD form,
the right orthogonal matrix `V` need not diagonalize `X * Xᵀ` (contradicting the claim on line 1209
of `arXiv:2212.04587`). Here `X` has first row `(1, 1)` and second row `(0, 0)`, so every full
SVD right factor `V` satisfies `(Vᵀ * (X * Xᵀ) * V) 0 1 ≠ 0`. -/
theorem exists_svd_V_not_diagonalizes_mul_transpose :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ (U V : Matrix (Fin 2) (Fin 2) ℝ) (svals : Fin 2 → ℝ),
        U ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        V ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        (∀ i, 0 ≤ svals i) →
        Antitone svals →
        X = U * Matrix.diagonal svals * Vᵀ →
        ¬ ∃ d : Fin 2 → ℝ, Vᵀ * (X * Xᵀ) * V = Matrix.diagonal d := by
  refine ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0,
    fun U V svals hU hV hs_nonneg hs_anti hX hdiag ↦ ?_⟩
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  change X = U * Matrix.diagonal svals * Vᵀ at hX
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU
  have hVgram : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV
  have hXtX : Xᵀ * X = V * Matrix.diagonal (fun i ↦ svals i ^ 2) * Vᵀ := by
    rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUgram, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal svals),
      Matrix.diagonal_mul_diagonal]
    have hsq : Matrix.diagonal (fun i ↦ svals i * svals i) =
        Matrix.diagonal (fun i ↦ svals i ^ 2) := by
      congr 1
      ext i
      exact (sq (svals i)).symm
    rw [hsq]
  have htr : svals 0 ^ 2 + svals 1 ^ 2 = 2 := by
    have htr1 : (V * Matrix.diagonal (fun i ↦ svals i ^ 2) * Vᵀ).trace =
        svals 0 ^ 2 + svals 1 ^ 2 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVgram, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_two]
    have htr2 : (Xᵀ * X).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, X, Matrix.of_apply]
      norm_num
    linarith [congrArg Matrix.trace hXtX]
  have hdet : svals 0 ^ 2 * svals 1 ^ 2 = 0 := by
    have hdet1 : (V * Matrix.diagonal (fun i ↦ svals i ^ 2) * Vᵀ).det =
        svals 0 ^ 2 * svals 1 ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hVVt,
        Matrix.det_one, one_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    have hdet2 : (Xᵀ * X).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, X, Matrix.of_apply]
      norm_num
    linarith [congrArg Matrix.det hXtX]
  have hs1 : svals 1 = 0 := by
    rcases mul_eq_zero.mp hdet with hs0 | hs1
    · have hs0' : svals 0 = 0 := sq_eq_zero_iff.mp hs0
      have hle : svals 1 ≤ svals 0 := hs_anti (by decide : (0 : Fin 2) ≤ 1)
      exact le_antisymm (hle.trans hs0'.le) (hs_nonneg 1)
    · exact sq_eq_zero_iff.mp hs1
  have hmul : (Xᵀ * X) * V = V * Matrix.diagonal (fun i ↦ svals i ^ 2) := by
    rw [hXtX, Matrix.mul_assoc, Matrix.mul_assoc, hVgram, Matrix.mul_one]
  have hcol0 : V 0 0 + V 1 0 = V 0 0 * svals 0 ^ 2 := by
    have h00 := congrFun (congrFun hmul 0) 0
    simpa [X, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h00
  have hcol1 : V 0 1 + V 1 1 = 0 := by
    have h01 := congrFun (congrFun hmul 0) 1
    simpa [X, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hs1] using h01
  have hs0_sq : svals 0 ^ 2 = 2 := by
    rw [hs1] at htr
    linarith
  have hV00_eq : V 1 0 = V 0 0 := by
    rw [hs0_sq] at hcol0
    linarith
  have hV01_eq : V 1 1 = -V 0 1 := by linarith [hcol1]
  have hnorm0 : V 0 0 ^ 2 + V 1 0 ^ 2 = 1 := by
    have hv0 := congrFun (congrFun hVgram 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using hv0
  have hnorm1 : V 0 1 ^ 2 + V 1 1 ^ 2 = 1 := by
    have hv1 := congrFun (congrFun hVgram 1) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using hv1
  have hV00_ne : V 0 0 ≠ 0 := by
    intro h0
    rw [hV00_eq, h0] at hnorm0
    norm_num at hnorm0
  have hV01_ne : V 0 1 ≠ 0 := by
    intro h0
    rw [hV01_eq, h0] at hnorm1
    norm_num at hnorm1
  rcases hdiag with ⟨d, hd⟩
  have hentry_zero : (Vᵀ * (X * Xᵀ) * V) 0 1 = 0 := by
    rw [hd]
    simp
  have hX0 : X 0 0 = 1 ∧ X 0 1 = 1 ∧ X 1 0 = 0 ∧ X 1 1 = 0 := by
    simp [X]
  have hentry_val : (Vᵀ * (X * Xᵀ) * V) 0 1 = 2 * V 0 0 * V 0 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      hX0.1, hX0.2.1, hX0.2.2.1, hX0.2.2.2]
    ring
  rw [hentry_val] at hentry_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hV00_ne) hV01_ne hentry_zero

/-- Column permutation invariance of PCA (line 1237): permuting columns of `X` via
`X' := X.submatrix id π` conjugates the Gram matrix `X'ᵀ * X' = (Xᵀ * X).submatrix π π` and
leaves all sorted eigenvalues `eigenvalues₀` unchanged. -/
theorem pca_column_perm_invariance {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ)
    (π : Equiv.Perm (Fin n)) :
    (X.submatrix id π)ᵀ * (X.submatrix id π) = (Xᵀ * X).submatrix π π ∧
      ∀ (hX : (Xᵀ * X).IsHermitian)
        (hX' : ((X.submatrix id π)ᵀ * (X.submatrix id π)).IsHermitian),
        hX'.eigenvalues₀ = hX.eigenvalues₀ := by
  have hgram : (X.submatrix id π)ᵀ * (X.submatrix id π) = (Xᵀ * X).submatrix π π := by
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨hgram, fun hX hX' ↦ ?_⟩
  let P : Matrix (Fin n) (Fin n) ℝ := π.permMatrix ℝ
  let Q : Matrix (Fin n) (Fin n) ℝ := π⁻¹.permMatrix ℝ
  have hPQ : P * Q = 1 := by
    simp [P, Q, ← Matrix.permMatrix_mul]
  have hQP : Q * P = 1 := by
    simp [P, Q, ← Matrix.permMatrix_mul]
  let U : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hconj : (X.submatrix id π)ᵀ * (X.submatrix id π) = U.val * (Xᵀ * X) * U.val⁻¹ := by
    rw [hgram]
    change (Xᵀ * X).submatrix π π = P * (Xᵀ * X) * P⁻¹
    rw [hPinv]
    ext i j
    have hP_apply : ∀ a b : Fin n, P a b = if π a = b then 1 else 0 := by
      intro a b
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hQ_apply : ∀ a b : Fin n, Q a b = if a = π b then 1 else 0 := by
      intro a b
      simp [Q, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.symm_apply_eq]
    change (Xᵀ * X) (π i) (π j) = (P * (Xᵀ * X) * Q) i j
    rw [Matrix.mul_apply]
    calc
      (Xᵀ * X) (π i) (π j) = ∑ x : Fin n, (Xᵀ * X) (π i) x * Q x j := by
        rw [Finset.sum_eq_single (π j)]
        · simp [hQ_apply]
        · intro b _ hbj
          simp [hQ_apply, hbj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      _ = ∑ x : Fin n, (P * (Xᵀ * X)) i x * Q x j := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        symm
        rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
        · simp [hP_apply]
        · intro a _ hai
          simp [hP_apply, Ne.symm hai]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
  have hchar : ((X.submatrix id π)ᵀ * (X.submatrix id π)).charpoly = (Xᵀ * X).charpoly := by
    rw [hconj]
    exact Matrix.charpoly_units_conj U (Xᵀ * X)
  rw [← List.ofFn_inj, ← hX'.sort_roots_charpoly_eq_eigenvalues₀,
    ← hX.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- Exact invariance of `pcaMap` under any permutation `π : Equiv.Perm (Fin n)` of the
measurement ordering `{z_i}_{i=1}^n`, provided the principal component rows are permuted
accordingly (`P.submatrix π id`, lines 1214, 1237). -/
theorem pcaMap_perm_invariance {Λ : Type*} {n m : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (M_eval : Λ → Fin n → ℝ) (d σ : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (lam : Λ) :
    pcaMap (P.submatrix π id) (fun lam' i ↦ M_eval lam' (π i)) (d ∘ π) (σ ∘ π) lam =
      pcaMap P M_eval d σ lam := by
  ext l
  simp only [pcaMap_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact Equiv.sum_comp π fun i ↦ P i l * ((M_eval lam i - d i) / σ i)

/-- Exact Gaussian law of `pcaMap` at `lam_true` under independent zero-mean Gaussian datum
errors `ξ i ~ N(0, σ_i^2)` for arbitrary `P : Matrix (Fin n) (Fin m) ℝ`: the resulting law is
`multivariateGaussian 0 (Pᵀ * P)`. -/
theorem hasLaw_pcaMap_covariance {Λ Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) ℝ) (M_eval : Λ → Fin n → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (lam_true : Λ)
    {ξ : Fin n → Ω → ℝ} {prob : Measure Ω} (hξ_indep : iIndepFun ξ prob)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨(σ i) ^ 2, sq_nonneg _⟩) prob) :
    HasLaw (fun ω ↦ pcaMap P M_eval (fun i ↦ M_eval lam_true i + ξ i ω) σ lam_true)
      (multivariateGaussian 0 (Pᵀ * P)) prob := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ -ξ i ω / σ i
  have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) prob := by
    intro i
    have hmul := gaussianReal_const_mul (hξ_law i) (-(σ i)⁻¹)
    have hfun : (fun ω ↦ -(σ i)⁻¹ * ξ i ω) = Z i := by
      ext ω
      simp only [Z]
      ring
    have hvar : NNReal.mk ((-(σ i)⁻¹) ^ 2) (sq_nonneg _) * ⟨(σ i) ^ 2, sq_nonneg _⟩ = 1 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_one, neg_sq, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (hσ i))
    rwa [hfun, mul_zero, hvar] at hmul
  have hZ_indep : iIndepFun Z prob := by
    have hcomp : Z = fun i ↦ (fun x : ℝ ↦ -x / σ i) ∘ ξ i := rfl
    rw [hcomp]
    exact hξ_indep.comp (fun i x ↦ -x / σ i) fun i ↦ by fun_prop
  have hZ_pi : HasLaw (fun ω i ↦ Z i ω) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) prob :=
    hZ_indep.hasLaw_pi hZ_law
  have hZ_vec : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Z i ω)
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) prob := by
    have htoLp : HasLaw (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      refine ⟨(WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable, ?_⟩
      rw [map_pi_eq_stdGaussian, multivariateGaussian_zero_one]
    exact htoLp.fun_comp hZ_pi
  have hmap : (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map Pᵀ.toEuclideanLin =
      multivariateGaussian 0 (Pᵀ * P) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one Pᵀ 0
    simpa only [add_zero, map_zero, zero_add, Matrix.mul_one, Matrix.transpose_transpose] using haff
  have hlin : HasLaw Pᵀ.toEuclideanLin (multivariateGaussian 0 (Pᵀ * P))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨(by fun_prop : Measurable Pᵀ.toEuclideanLin).aemeasurable, hmap⟩
  have hcomp := hlin.fun_comp hZ_vec
  have heq : (fun ω ↦ Pᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ Z i ω)) =
      fun ω ↦ pcaMap P M_eval (fun i ↦ M_eval lam_true i + ξ i ω) σ lam_true := by
    ext ω l
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Matrix.transpose_apply, pcaMap_apply, Z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rwa [heq] at hcomp

/-- Exact observed `𝒩(0, I_m)` distribution of `pcaMap` at `lam_true` when `P` has orthonormal
columns (`Pᵀ * P = 1`) and the datum noise `ξ i ~ N(0, σ_i^2)` is independent across coordinates
(line 1236). -/
theorem hasLaw_pcaMap {Λ Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Matrix (Fin n) (Fin m) ℝ} (hP : Pᵀ * P = 1)
    (M_eval : Λ → Fin n → ℝ) {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (lam_true : Λ)
    {ξ : Fin n → Ω → ℝ} {prob : Measure Ω} (hξ_indep : iIndepFun ξ prob)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨(σ i) ^ 2, sq_nonneg _⟩) prob) :
    HasLaw (fun ω ↦ pcaMap P M_eval (fun i ↦ M_eval lam_true i + ξ i ω) σ lam_true)
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) prob :=
  hP ▸ hasLaw_pcaMap_covariance P M_eval hσ lam_true hξ_indep hξ_law

/-- Componentwise standard normal `𝒩(0, 1)` law for each principal component `(pcaMap ... ) l`
at `lam_true` when `Pᵀ * P = 1` (line 1236). -/
theorem hasLaw_pcaMap_eval {Λ Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Matrix (Fin n) (Fin m) ℝ} (hP : Pᵀ * P = 1)
    (M_eval : Λ → Fin n → ℝ) {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (lam_true : Λ)
    {ξ : Fin n → Ω → ℝ} {prob : Measure Ω} (hξ_indep : iIndepFun ξ prob)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨(σ i) ^ 2, sq_nonneg _⟩) prob)
    (l : Fin m) :
    HasLaw (fun ω ↦ pcaMap P M_eval (fun i ↦ M_eval lam_true i + ξ i ω) σ lam_true l)
      (gaussianReal 0 1) prob := by
  have heval : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ x l)
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) (gaussianReal 0 1) := by
    simpa only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] using
      measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin m)))
        (S := (1 : Matrix (Fin m) (Fin m) ℝ)) Matrix.PosSemidef.one (i := l)
  exact heval.fun_comp_hasLaw (hasLaw_pcaMap hP M_eval hσ lam_true hξ_indep hξ_law)

end PCATheorems

end Papers.arxiv_2212_04587
