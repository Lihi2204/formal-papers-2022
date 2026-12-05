module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2205_11033.Preliminaries
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.SingularValues

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Condition Constants, Eigenvalue Identities, and Singular Values

This module formalizes under standard Lean axioms the minimum-eigenvalue and minimum-positive-
eigenvalue Rayleigh quotient theory, the local and uniform spectral condition constants $\xi(x)$ and
$\xi$, and the spectral congruence, eigenvalue, singular-value, and closed-form identities from
Section 4 (Equation (39) and Lemmas 10–11) of Md Sarowar Morshed, *Augmented Newton Method for
Optimization: Global Linear Rate and Momentum Interpretation* (`arXiv:2205.11033v1`), on
`EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ` (including `n = 0`) and possibly singular Hessians.

## Main declarations

- `Papers.arxiv_2205_11033.minEigenvalue` and `Papers.arxiv_2205_11033.minPosEigenvalue`:
  smallest eigenvalue $\lambda_{\min}(A)$ and smallest positive eigenvalue $\lambda_{\min}^+(A)$ of
  a real square matrix, with `IsLeast` characterizations and Rayleigh bounds on the full space
  (`minEigenvalue_mul_norm_sq_le`) and on `LinearMap.range A.toEuclideanLin`
  (`minPosEigenvalue_mul_norm_sq_le_of_mem_range`, `sInf_rayleigh_range_eq_minPosEigenvalue`).
- `Papers.arxiv_2205_11033.condConstAt`, `Papers.arxiv_2205_11033.condConst`, and
  `Papers.arxiv_2205_11033.scaledSingularValues`: local conditioning constant $\xi(x)$, sublevel
  conditioning constant $\xi = \inf_{x \in \mathcal{Q}_\rho} \xi(x)$, and scaled singular values
  $\sigma_i(x)$.
- `Papers.arxiv_2205_11033.eigenvalues₀_sqrt_hessianMatrix_mul_regInvMatrix`,
  `Papers.arxiv_2205_11033.eigenvalues₀_inv_sqrt_mul_dualCurvMatrix`,
  `Papers.arxiv_2205_11033.eigenvalues₀_regInvMatrix_eq_dualCurvMatrix`,
  `Papers.arxiv_2205_11033.spectrum_regInvMatrix_eq_dualCurvMatrix`, and
  `Papers.arxiv_2205_11033.minPosEigenvalue_regInvMatrix_eq_dualCurvMatrix`: spectral congruence
  and identical sorted eigenvalues of $\mathbf{H}(x)^{1/2} \mathbf{K}(x) \mathbf{H}(x)^{1/2}$ and
  $G^{-1/2} \mathbf{L}(x) G^{-1/2}$.
- `Papers.arxiv_2205_11033.range_hessianMatrix_eq_range_sqrt_mul_regInvMatrix`,
  `Papers.arxiv_2205_11033.condConstAt_eq_minPosEigenvalue`,
  `Papers.arxiv_2205_11033.condConstAt_eq_inf_scaledSingularValues`, and
  `Papers.arxiv_2205_11033.condConstAt_eq_div_minPosEigenvalue`: range invariance and closed-form
  spectral formulas for $\xi(x)$.

## Source correspondence

- Section 4, Equation (39): `condConstAt`,
  `condConst`, `condConstAt_nonneg`, `condConstAt_lt_one`, `bddBelow_image_condConstAt`,
  `condConst_nonneg`, `condConst_le_condConstAt`, `condConst_lt_one`.
- Section 4, Lemma 10 (`\label{als:an:lem:10}`, Equations (40)–(42) `\label{als:an:40}`):
  `sqrt_hessianMatrix_mul_regInvMatrix_eq`,
  `inv_sqrt_mul_dualCurvMatrix_eq`, `inv_sqrt_mul_dualCurvMatrix_eq_smul`,
  `charpoly_sqrt_hessianMatrix_mul_regInvMatrix`,
  `eigenvalues₀_sqrt_hessianMatrix_mul_regInvMatrix`,
  `eigenvalues₀_inv_sqrt_mul_dualCurvMatrix`,
  `eigenvalues₀_regInvMatrix_eq_dualCurvMatrix`,
  `spectrum_regInvMatrix_eq_dualCurvMatrix`,
  `minPosEigenvalue_regInvMatrix_eq_dualCurvMatrix`.
- Section 4, Lemma 11 (`\label{als:an:lem:11}`, Equation (43) `\label{als:an:43}`):
  `scaledSingularValues`, `sq_scaledSingularValues_eq_eigenvalues₀_inv_sqrt_hessian`,
  `scaledSingularValues_eq_sqrt_eigenvalues₀_hessian_inv`,
  `scaledSingularValues_eq_sqrt_eigenvalues₀_inv_sqrt_hessian`,
  `range_hessianMatrix_eq_range_sqrt_mul_regInvMatrix`, `condConstAt_eq_minPosEigenvalue`,
  `condConstAt_eq_inf_scaledSingularValues`, `condConstAt_eq_div_minPosEigenvalue`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Minimum eigenvalue, minimum positive eigenvalue, and Rayleigh bounds -/

/-- Smallest real spectral value $\lambda_{\min}(A) = \inf \mathrm{Spec}_{\mathbb{R}}(A)$ of a
square real matrix `A : Matrix (Fin n) (Fin n) ℝ` (equal to `0` when `n = 0`). -/
noncomputable def minEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (spectrum ℝ A)

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    minEigenvalue A = sInf (spectrum ℝ A) := rfl

/-- A nonzero real scalar multiple `c • 1` of the identity matrix is a unit. -/
lemma isUnit_smul_one_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  ⟨⟨c • 1, c⁻¹ • 1, by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hc, one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul]⟩, rfl⟩

/-- The minimum eigenvalue of the zero matrix is `0` in every dimension `n : ℕ`. -/
@[simp, grind =]
theorem minEigenvalue_zero {n : ℕ} : minEigenvalue (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : spectrum ℝ (0 : Matrix (Fin 0) (Fin 0) ℝ) = ∅ := by
      ext μ
      simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact isUnit_of_subsingleton _
    rw [minEigenvalue, hemp, Real.sInf_empty]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hZ : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Matrix.isHermitian_zero
    have heig : hZ.eigenvalues = 0 := hZ.eigenvalues_eq_zero_iff.mpr rfl
    have hspec : spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℝ) = {0} := by
      rw [hZ.spectrum_real_eq_range_eigenvalues, heig]; ext μ; simp
    simp [minEigenvalue, hspec]

/-- Every element of `spectrum ℝ A` is bounded below by `minEigenvalue A`. -/
theorem minEigenvalue_le_of_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) : minEigenvalue A ≤ μ :=
  csInf_le A.finite_real_spectrum.bddBelow hμ

/-- Every indexed eigenvalue of a real symmetric (`IsHermitian`) matrix `A` is at least
`minEigenvalue A`. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : minEigenvalue A ≤ hA.eigenvalues i :=
  minEigenvalue_le_of_mem_spectrum (hA.eigenvalues_mem_spectrum_real i)

/-- Every sorted eigenvalue `hA.eigenvalues₀ i` of a real symmetric (`IsHermitian`) matrix `A` is
at least `minEigenvalue A`. -/
theorem minEigenvalue_le_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    minEigenvalue A ≤ hA.eigenvalues₀ i := by
  rw [← hA.eigenvalues_apply_equivOfCardEq i]
  exact minEigenvalue_le_eigenvalues hA _

/-- In positive dimension `0 < n`, `minEigenvalue A` is the least element of `spectrum ℝ A` and
coincides with the last entry of the decreasingly sorted list `hA.eigenvalues₀`. -/
theorem isLeast_spectrum_minEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) : IsLeast (spectrum ℝ A) (minEigenvalue A) := by
  let lastIdx : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, by simp [Fintype.card_fin, hn]⟩
  have hleast : IsLeast (spectrum ℝ A) (hA.eigenvalues₀ lastIdx) := by
    refine ⟨?_, ?_⟩
    · rw [← hA.eigenvalues_apply_equivOfCardEq lastIdx]
      exact hA.eigenvalues_mem_spectrum_real _
    · rw [hA.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      rw [Matrix.IsHermitian.eigenvalues]
      refine hA.eigenvalues₀_antitone ?_
      rw [Fin.le_def]
      change (((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i :
        Fin (Fintype.card (Fin n))) : ℕ) ≤ Fintype.card (Fin n) - 1
      omega
  rwa [minEigenvalue, hleast.csInf_eq]

/-- In positive dimension `0 < n`, `minEigenvalue A` belongs to `spectrum ℝ A` for any symmetric
(`IsHermitian`) matrix `A`. -/
theorem minEigenvalue_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) : minEigenvalue A ∈ spectrum ℝ A :=
  (isLeast_spectrum_minEigenvalue hA hn).1

/-- For a positive-semidefinite matrix `A`, `minEigenvalue A` is nonnegative in every dimension
`n : ℕ` (including `n = 0`). -/
theorem minEigenvalue_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hPos : A.PosSemidef) : 0 ≤ minEigenvalue A := by
  rw [minEigenvalue]
  refine Real.sInf_nonneg fun μ hμ ↦ ?_
  rw [hPos.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hPos.eigenvalues_nonneg i

/-- For a positive-definite matrix `A` in positive dimension `0 < n`, `minEigenvalue A` is strictly
positive. -/
theorem minEigenvalue_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hPD : A.PosDef) (hn : 0 < n) : 0 < minEigenvalue A := by
  have hmem := minEigenvalue_mem_spectrum hPD.isHermitian hn
  rw [hPD.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact hPD.eigenvalues_pos i

/-- **Rayleigh lower bound on `EuclideanSpace ℝ (Fin n)`.** For any real symmetric (`IsHermitian`)
matrix `A` and vector `x` (in any dimension `n : ℕ`, including `n = 0`),
`minEigenvalue A * ‖x‖ ^ 2 ≤ quadNormSq A x`. -/
theorem minEigenvalue_mul_norm_sq_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue A * ‖x‖ ^ 2 ≤ quadNormSq A x := by
  let b := hA.eigenvectorBasis
  have hx : ∑ j : Fin n, b.repr x j • b j = x := b.sum_repr x
  have hnorm : ‖x‖ ^ 2 = ∑ j : Fin n, ‖b.repr x j‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using (b.sum_sq_norm_inner_right x).symm
  have hquad : quadNormSq A x = ∑ j : Fin n, hA.eigenvalues j * ‖b.repr x j‖ ^ 2 := by
    rw [quadNormSq_def]
    conv_lhs => rw [← hx]
    exact hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr x j)
  rw [hnorm, Finset.mul_sum, hquad]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hA j) (sq_nonneg _)

/-- Smallest strictly positive real spectral value
$\lambda_{\min}^+(A) = \inf \{\mu \in \mathrm{Spec}_{\mathbb{R}}(A) : \mu > 0\}$ of a square real
matrix `A : Matrix (Fin n) (Fin n) ℝ` (equal to `0` when `A` has no positive real eigenvalues). -/
noncomputable def minPosEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {μ ∈ spectrum ℝ A | 0 < μ}

/-- Definitional unfolding of `minPosEigenvalue`. -/
theorem minPosEigenvalue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    minPosEigenvalue A = sInf {μ ∈ spectrum ℝ A | 0 < μ} := rfl

/-- `minPosEigenvalue A` is always nonnegative. -/
theorem minPosEigenvalue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ minPosEigenvalue A :=
  Real.sInf_nonneg fun _ hμ ↦ hμ.2.le

/-- The minimum positive eigenvalue of the zero matrix is `0` in every dimension `n : ℕ`. -/
@[simp, grind =]
theorem minPosEigenvalue_zero {n : ℕ} : minPosEigenvalue (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have hemp : {μ ∈ spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℝ) | 0 < μ} = ∅ := by
    ext μ
    simp only [Set.mem_ofPred_eq, spectrum.mem_iff, sub_zero, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hnot hpos
    rw [Algebra.algebraMap_eq_smul_one] at hnot
    exact hnot (isUnit_smul_one_matrix hpos.ne')
  rw [minPosEigenvalue, hemp, Real.sInf_empty]

private lemma finite_posSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    {μ ∈ spectrum ℝ A | 0 < μ}.Finite :=
  A.finite_real_spectrum.subset (fun _ h ↦ h.1)

/-- Every positive real spectral value of `A` is bounded below by `minPosEigenvalue A`. -/
theorem minPosEigenvalue_le_of_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) (hpos : 0 < μ) : minPosEigenvalue A ≤ μ :=
  csInf_le (finite_posSpectrum A).bddBelow ⟨hμ, hpos⟩

/-- A nonzero positive-semidefinite matrix has at least one strictly positive real eigenvalue. -/
theorem nonempty_posSpectrum_of_posSemidef_of_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hA0 : A ≠ 0) : {μ ∈ spectrum ℝ A | 0 < μ}.Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt hA.isHermitian.eigenvalues_eq_zero_iff.mp hA0)
  exact ⟨hA.isHermitian.eigenvalues i, hA.isHermitian.eigenvalues_mem_spectrum_real i,
    lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)⟩

/-- For a nonzero positive-semidefinite matrix `A`, `minPosEigenvalue A` is the least element of
`{μ ∈ spectrum ℝ A | 0 < μ}`. -/
theorem isLeast_posSpectrum_minPosEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hA0 : A ≠ 0) :
    IsLeast {μ ∈ spectrum ℝ A | 0 < μ} (minPosEigenvalue A) := by
  have hfin := finite_posSpectrum A
  have hne_fin : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr (nonempty_posSpectrum_of_posSemidef_of_ne_zero hA hA0)
  have hleast : IsLeast {μ ∈ spectrum ℝ A | 0 < μ} (hfin.toFinset.min' hne_fin) :=
    ⟨hfin.mem_toFinset.mp (Finset.min'_mem _ hne_fin),
      fun μ hμ ↦ Finset.min'_le _ μ (hfin.mem_toFinset.mpr hμ)⟩
  rwa [minPosEigenvalue, hleast.csInf_eq]

/-- For a nonzero positive-semidefinite matrix `A`, `minPosEigenvalue A` is strictly positive. -/
theorem minPosEigenvalue_pos_of_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hA0 : A ≠ 0) : 0 < minPosEigenvalue A :=
  (isLeast_posSpectrum_minPosEigenvalue hA hA0).1.2

/-- For a positive-semidefinite matrix `A`, `minPosEigenvalue A = 0` if and only if `A = 0`. -/
theorem minPosEigenvalue_eq_zero_iff_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : minPosEigenvalue A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA0 ↦ by simp [hA0]⟩
  by_contra hne
  exact (minPosEigenvalue_pos_of_ne_zero hA hne).ne' h0

/-- For a positive-definite matrix `A`, `minPosEigenvalue A = minEigenvalue A` in every dimension
`n : ℕ` (including `n = 0`). -/
theorem minPosEigenvalue_eq_minEigenvalue_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hPD : A.PosDef) : minPosEigenvalue A = minEigenvalue A := by
  have hset : {μ ∈ spectrum ℝ A | 0 < μ} = spectrum ℝ A := by
    ext μ
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rw [hPD.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro ⟨i, rfl⟩; exact hPD.eigenvalues_pos i
  rw [minPosEigenvalue, minEigenvalue, hset]

/-- **Rayleigh lower bound on `LinearMap.range A.toEuclideanLin`.** For any positive-semidefinite
matrix `A` and `v ∈ LinearMap.range A.toEuclideanLin`,
`minPosEigenvalue A * ‖v‖ ^ 2 ≤ quadNormSq A v`. -/
theorem minPosEigenvalue_mul_norm_sq_le_of_mem_range {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ LinearMap.range A.toEuclideanLin) :
    minPosEigenvalue A * ‖v‖ ^ 2 ≤ quadNormSq A v := by
  let b := hA.isHermitian.eigenvectorBasis
  have hv_sum : ∑ j : Fin n, b.repr v j • b j = v := b.sum_repr v
  have hnorm : ‖v‖ ^ 2 = ∑ j : Fin n, ‖b.repr v j‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using (b.sum_sq_norm_inner_right v).symm
  have hquad : quadNormSq A v = ∑ j : Fin n, hA.isHermitian.eigenvalues j * ‖b.repr v j‖ ^ 2 := by
    rw [quadNormSq_def]
    conv_lhs => rw [← hv_sum]
    exact hA.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr v j)
  rw [hnorm, Finset.mul_sum, hquad]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases (hA.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
  · obtain ⟨u, rfl⟩ := hv
    have hcoord : b.repr (A.toEuclideanLin u) j = 0 := by
      rw [b.repr_apply_apply, inner_toEuclideanLin_comm_of_isHermitian hA.isHermitian,
        hA.isHermitian.toEuclideanLin_eigenvectorBasis j, ← hj0]
      simp
    simp [hcoord]
  · exact mul_le_mul_of_nonneg_right
      (minPosEigenvalue_le_of_mem_spectrum (hA.isHermitian.eigenvalues_mem_spectrum_real j) hjpos)
      (sq_nonneg _)

/-- **Courant–Fischer variational characterization of `minPosEigenvalue` on the range.** For any
positive-semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ`, the infimum of the Rayleigh quotient
`quadNormSq A v / ‖v‖ ^ 2` over nonzero `v ∈ LinearMap.range A.toEuclideanLin` equals
`minPosEigenvalue A` (including when `A = 0` or `n = 0`, where both sides vanish). -/
theorem sInf_rayleigh_range_eq_minPosEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ quadNormSq A v / ‖v‖ ^ 2) ''
      {v | v ∈ LinearMap.range A.toEuclideanLin ∧ v ≠ 0}) = minPosEigenvalue A := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hleast_eig := isLeast_posSpectrum_minPosEigenvalue hA hA0
    have hmem := hleast_eig.1.1
    have hpos := hleast_eig.1.2
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    let w := hA.isHermitian.eigenvectorBasis i
    have hw_norm : ‖w‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one i
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    have hw_eig : A.toEuclideanLin w = minPosEigenvalue A • w := by simp [w, hi]
    have hw_range : w ∈ LinearMap.range A.toEuclideanLin :=
      ⟨(minPosEigenvalue A)⁻¹ • w, by rw [map_smul, hw_eig, smul_smul, inv_mul_cancel₀ hpos.ne',
        one_smul]⟩
    have hleast_ray : IsLeast
        ((fun v : EuclideanSpace ℝ (Fin n) ↦ quadNormSq A v / ‖v‖ ^ 2) ''
          {v | v ∈ LinearMap.range A.toEuclideanLin ∧ v ≠ 0})
        (minPosEigenvalue A) := by
      refine ⟨⟨w, ⟨hw_range, hw_ne⟩, ?_⟩, ?_⟩
      · dsimp only
        rw [quadNormSq_def, hw_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]
        norm_num
      · rintro _ ⟨v, ⟨hv_range, hv_ne⟩, rfl⟩
        exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv_ne) 2)).mpr
          (minPosEigenvalue_mul_norm_sq_le_of_mem_range hA hv_range)
    exact hleast_ray.csInf_eq

/-! ### 2. Spectral condition constants (`condConstAt`, `condConst`) and scaled singular values -/

/-- Pointwise spectral condition constant $\xi(x)$ of the regularized Hessian sandwich
$\mathbf{H}(x)^{1/2} \mathbf{K}(x) \mathbf{H}(x)^{1/2}$ restricted to
$\mathrm{Range}(\mathbf{H}(x))$. -/
noncomputable def condConstAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦
    ⟪(CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
        CFC.sqrt (hessianMatrix f x)).toEuclideanLin v, v⟫_ℝ / ‖v‖ ^ 2) ''
    {v | v ∈ LinearMap.range (hessianMatrix f x).toEuclideanLin ∧ v ≠ 0})

/-- Definitional unfolding of `condConstAt`. -/
theorem condConstAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    condConstAt f G ρ x =
      sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪(CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
            CFC.sqrt (hessianMatrix f x)).toEuclideanLin v, v⟫_ℝ / ‖v‖ ^ 2) ''
        {v | v ∈ LinearMap.range (hessianMatrix f x).toEuclideanLin ∧ v ≠ 0}) := rfl

/-- Uniform spectral condition constant $\xi = \inf_{x \in \mathcal{Q}_\rho} \xi(x)$ over the
sublevel set `levelSet f G L ρ x₀ y₀`. -/
noncomputable def condConst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (condConstAt f G ρ '' levelSet f G L ρ x₀ y₀)

/-- Definitional unfolding of `condConst`. -/
theorem condConst_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    condConst f G L ρ x₀ y₀ = sInf (condConstAt f G ρ '' levelSet f G L ρ x₀ y₀) := rfl

/-- Scaled Hessian singular values $\sigma_i(x)$, defined as the decreasingly sorted singular values
of $\mathbf{H}(x)^{1/2} G^{-1/2}$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scaledSingularValues {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹).toEuclideanLin.singularValues i

/-- Definitional unfolding of `scaledSingularValues`. -/
theorem scaledSingularValues_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    scaledSingularValues f G x i =
      (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹).toEuclideanLin.singularValues i := rfl

/-- Every scaled singular value `scaledSingularValues f G x i` is nonnegative. -/
theorem scaledSingularValues_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ scaledSingularValues f G x i :=
  LinearMap.singularValues_nonneg _ _

/-- The sequence `scaledSingularValues f G x` is nonincreasing (`Antitone`). -/
theorem scaledSingularValues_antitone {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Antitone (scaledSingularValues f G x) :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij

/-! ### 3. Matrix square-root helpers and spectral congruence identities -/

/-- The continuous functional calculus square root `CFC.sqrt A` of a real square matrix is
symmetric. -/
lemma transpose_cfcSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

/-- The matrix square root `CFC.sqrt G` of a positive-definite matrix `G` is positive definite. -/
lemma posDef_cfcSqrt_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    (CFC.sqrt G).PosDef := by
  have hpsd : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hdet : IsUnit (CFC.sqrt G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hG.isStrictlyPositive.isUnit_cfcSqrt G)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) fun hzero ↦ hv ?_
  have hmv : CFC.sqrt G *ᵥ v = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hzero.symm
  calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((CFC.sqrt G)⁻¹ * CFC.sqrt G) *ᵥ v := by rw [(CFC.sqrt G).nonsing_inv_mul hdet]
    _ = (CFC.sqrt G)⁻¹ *ᵥ (CFC.sqrt G *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hmv, Matrix.mulVec_zero]

/-- Right-inverse identity `CFC.sqrt G * (CFC.sqrt G)⁻¹ = 1` for positive-definite `G`. -/
lemma cfcSqrt_mul_inv_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    CFC.sqrt G * (CFC.sqrt G)⁻¹ = 1 :=
  (CFC.sqrt G).mul_nonsing_inv
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hG).isUnit)

/-- Left-inverse identity `(CFC.sqrt G)⁻¹ * CFC.sqrt G = 1` for positive-definite `G`. -/
lemma inv_cfcSqrt_mul_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    (CFC.sqrt G)⁻¹ * CFC.sqrt G = 1 :=
  (CFC.sqrt G).nonsing_inv_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hG).isUnit)

/-- Symmetry of `(CFC.sqrt G)⁻¹` for a positive-definite real matrix `G`. -/
lemma transpose_inv_cfcSqrt_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : ((CFC.sqrt G)⁻¹)ᵀ = (CFC.sqrt G)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_cfcSqrt_of_posDef hG).inv.isHermitian.eq

/-- Squaring identity `(CFC.sqrt G)⁻¹ * (CFC.sqrt G)⁻¹ = G⁻¹` for positive-definite `G`. -/
lemma inv_cfcSqrt_mul_inv_cfcSqrt {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (CFC.sqrt G)⁻¹ * (CFC.sqrt G)⁻¹ = G⁻¹ := by
  let R := CFC.sqrt G
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hprod : (R⁻¹ * R⁻¹) * G = 1 := by
    calc (R⁻¹ * R⁻¹) * G = (R⁻¹ * R⁻¹) * (R * R) := by rw [hRR]
      _ = R⁻¹ * (R⁻¹ * R) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_cfcSqrt_mul_of_posDef hG, Matrix.mul_one, inv_cfcSqrt_mul_of_posDef hG]
  exact (Matrix.inv_eq_left_inv hprod).symm

/-- Cancellation identity `(CFC.sqrt G)⁻¹ * G = CFC.sqrt G` for positive-definite `G`. -/
lemma inv_cfcSqrt_mul_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    (CFC.sqrt G)⁻¹ * G = CFC.sqrt G := by
  let R := CFC.sqrt G
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  calc R⁻¹ * G = R⁻¹ * (R * R) := by rw [hRR]
    _ = (R⁻¹ * R) * R := (Matrix.mul_assoc _ _ _).symm
    _ = R := by rw [inv_cfcSqrt_mul_of_posDef hG, Matrix.one_mul]

private lemma inv_smul_add_eq_smul_inv {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (ρ⁻¹ • 1 + A)⁻¹ = ρ • (1 + ρ • A)⁻¹ := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 + ρ • A
  have hP_det : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (Matrix.PosDef.one.add_posSemidef (hA.smul hρ.le)).isUnit
  have hfac : ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + A = ρ⁻¹ • P := by
    dsimp only [P]; rw [smul_add, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [hfac]
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
      P.mul_nonsing_inv hP_det])

/-- Congruence `Aᵀ * Q * A` preserves positive definiteness whenever `A` is invertible (`IsUnit A`).
-/
lemma posDef_transpose_mul_mul_of_isUnit {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hA : IsUnit A) : (Aᵀ * Q * A).PosDef := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hpsd : (Aᵀ * Q * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hQ.posSemidef.conjTranspose_mul_mul_same A
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun u hu ↦ ?_
  let uLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have huLp_ne : uLp ≠ 0 := fun h0 ↦ hu (congrArg WithLp.ofLp h0)
  have hAu_ne : A.toEuclideanLin uLp ≠ 0 := fun h0 ↦ huLp_ne <| by
    have h1 : (A⁻¹ * A).toEuclideanLin uLp = 0 := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        map_zero] using congrArg A⁻¹.toEuclideanLin h0
    rwa [A.nonsing_inv_mul hAdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply] at h1
  have hpos : 0 < quadNormSq (Aᵀ * Q * A) uLp := by
    rw [← quadNormSq_toEuclideanLin]; exact quadNormSq_pos_of_posDef hQ hAu_ne
  rwa [quadNormSq_eq_dotProduct_mulVec] at hpos

private lemma posSemidef_cfcSqrt_sandwich {n : ℕ} {S B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) : (CFC.sqrt S * B * CFC.sqrt S).PosSemidef := by
  have hR : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  conv => enter [1, 2]; rw [← hR]
  exact hB.mul_mul_conjTranspose_same _

private lemma posSemidef_inv_cfcSqrt_sandwich {n : ℕ} {G B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hB : B.PosSemidef) : ((CFC.sqrt G)⁻¹ * B * (CFC.sqrt G)⁻¹).PosSemidef := by
  have hR : ((CFC.sqrt G)⁻¹)ᴴ = (CFC.sqrt G)⁻¹ := (posDef_cfcSqrt_of_posDef hG).inv.isHermitian.eq
  conv => enter [1, 2]; rw [← hR]
  exact hB.mul_mul_conjTranspose_same _

/-- For `(hessianMatrix f x).PosSemidef`, `G.PosDef`, and `0 < ρ`, the regularized Hessian sandwich
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` is positive
semidefinite. -/
theorem posSemidef_sqrt_hessianMatrix_mul_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
      CFC.sqrt (hessianMatrix f x)).PosSemidef :=
  posSemidef_cfcSqrt_sandwich (posSemidef_regInvMatrix hG hρ hH)

/-- For `G.PosDef` and `0 < ρ`, the scaled dual curvature matrix
`(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_sqrt_mul_dualCurvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hG : G.PosDef) (hρ : 0 < ρ) :
    ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹).PosSemidef :=
  posSemidef_inv_cfcSqrt_sandwich hG (posSemidef_dualCurvMatrix hG hρ)

/-- For `(hessianMatrix f x).PosSemidef` and `G.PosDef`, the scaled Hessian
`(CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_sqrt_mul_hessianMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) :
    ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹).PosSemidef :=
  posSemidef_inv_cfcSqrt_sandwich hG hH

/-- For `G.PosDef`, the sandwich
`CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)` is positive semidefinite. -/
theorem posSemidef_sqrt_hessianMatrix_mul_inv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hG : G.PosDef) :
    (CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)).PosSemidef :=
  posSemidef_cfcSqrt_sandwich hG.inv.posSemidef

/-- When `(hessianMatrix f x).PosSemidef`, `G.PosDef`, and `0 < ρ`, `condConstAt f G ρ x` is
nonnegative. -/
theorem condConstAt_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    0 ≤ condConstAt f G ρ x := by
  rw [condConstAt_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨v, -, rfl⟩
  dsimp only; rw [real_inner_comm, ← quadNormSq_def]
  exact div_nonneg
    (quadNormSq_nonneg_of_posSemidef (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ) v)
    (sq_nonneg _)

/-- Left Gram factorization of the scaled Hessian: putting
`Y = CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹`, one has
`Yᵀ * Y = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`. -/
theorem transpose_mul_self_sqrt_hessian_inv_sqrt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) :
    (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹)ᵀ *
        (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹) =
      (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹ := by
  rw [Matrix.transpose_mul, transpose_cfcSqrt, transpose_inv_cfcSqrt_of_posDef hG]
  calc ((CFC.sqrt G)⁻¹ * CFC.sqrt (hessianMatrix f x)) *
        (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹)
      = (CFC.sqrt G)⁻¹ * (CFC.sqrt (hessianMatrix f x) * CFC.sqrt (hessianMatrix f x)) *
          (CFC.sqrt G)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self _ hH.nonneg]

/-- Right Gram factorization of `CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)`:
putting `Y = CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹`, one has
`Y * Yᵀ = CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)`. -/
theorem self_mul_transpose_sqrt_hessian_inv_sqrt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {G : Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hG : G.PosDef) :
    (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹) *
        (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹)ᵀ =
      CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x) := by
  rw [Matrix.transpose_mul, transpose_cfcSqrt, transpose_inv_cfcSqrt_of_posDef hG]
  calc (CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹) *
        ((CFC.sqrt G)⁻¹ * CFC.sqrt (hessianMatrix f x))
      = CFC.sqrt (hessianMatrix f x) * ((CFC.sqrt G)⁻¹ * (CFC.sqrt G)⁻¹) *
          CFC.sqrt (hessianMatrix f x) := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x) := by
          rw [inv_cfcSqrt_mul_inv_cfcSqrt hG]

/-- Resolvent factorization of `CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
CFC.sqrt (hessianMatrix f x)` in terms of `Y = CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹`:
`M₁ = Y * (ρ⁻¹ • 1 + Yᵀ * Y)⁻¹ * Yᵀ`. -/
theorem sqrt_hessianMatrix_mul_regInvMatrix_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    let Y := CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹
    CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x) =
      Y * (ρ⁻¹ • 1 + Yᵀ * Y)⁻¹ * Yᵀ := by
  intro Y
  let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
  have hYtY : Yᵀ * Y = S := transpose_mul_self_sqrt_hessian_inv_sqrt hH hG
  have hYt : Yᵀ = (CFC.sqrt G)⁻¹ * CFC.sqrt (hessianMatrix f x) := by
    dsimp only [Y]; rw [Matrix.transpose_mul, transpose_cfcSqrt, transpose_inv_cfcSqrt_of_posDef hG]
  let Q : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • 1 + S
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp
    ((Matrix.PosDef.one.smul (inv_pos.mpr hρ)).add_posSemidef
      (posSemidef_inv_sqrt_mul_hessianMatrix hH hG)).isUnit
  have hG_scale : CFC.sqrt G * Q * CFC.sqrt G = ρ⁻¹ • G + hessianMatrix f x := by
    dsimp only [Q, S]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
    congr 1
    calc CFC.sqrt G * ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹) * CFC.sqrt G
        = (CFC.sqrt G * (CFC.sqrt G)⁻¹) * hessianMatrix f x * ((CFC.sqrt G)⁻¹ * CFC.sqrt G) := by
            simp only [Matrix.mul_assoc]
      _ = hessianMatrix f x := by
            rw [cfcSqrt_mul_inv_of_posDef hG, inv_cfcSqrt_mul_of_posDef hG, Matrix.one_mul,
              Matrix.mul_one]
  have hK : regInvMatrix f G ρ x = (CFC.sqrt G)⁻¹ * Q⁻¹ * (CFC.sqrt G)⁻¹ := by
    rw [regInvMatrix_def, ← hG_scale]
    refine Matrix.inv_eq_right_inv ?_
    calc (CFC.sqrt G * Q * CFC.sqrt G) * ((CFC.sqrt G)⁻¹ * Q⁻¹ * (CFC.sqrt G)⁻¹)
        = CFC.sqrt G * Q * (CFC.sqrt G * (CFC.sqrt G)⁻¹) * Q⁻¹ * (CFC.sqrt G)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt G * (Q * Q⁻¹) * (CFC.sqrt G)⁻¹ := by
            rw [cfcSqrt_mul_inv_of_posDef hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Q.mul_nonsing_inv hQdet, Matrix.mul_one, cfcSqrt_mul_inv_of_posDef hG]
  rw [hK, hYtY, hYt]; dsimp only [Y, Q]; simp only [Matrix.mul_assoc]

/-- Resolvent factorization of `(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹` in terms
of `Y = CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹`:
`M₂ = Yᵀ * (ρ⁻¹ • 1 + Y * Yᵀ)⁻¹ * Y`. -/
theorem inv_sqrt_mul_dualCurvMatrix_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {G : Matrix (Fin n) (Fin n) ℝ} (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hG : G.PosDef) :
    let Y := CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹
    (CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹ =
      Yᵀ * (ρ⁻¹ • 1 + Y * Yᵀ)⁻¹ * Y := by
  intro Y
  have hYYt : Y * Yᵀ = CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x) :=
    self_mul_transpose_sqrt_hessian_inv_sqrt f x hG
  have hYt : Yᵀ = (CFC.sqrt G)⁻¹ * CFC.sqrt (hessianMatrix f x) := by
    dsimp only [Y]; rw [Matrix.transpose_mul, transpose_cfcSqrt, transpose_inv_cfcSqrt_of_posDef hG]
  rw [dualCurvMatrix_def, hYYt, hYt]; dsimp only [Y]; simp only [Matrix.mul_assoc]

/-- Push-through representation of `(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹` as
a rational function of `S = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`:
`M₂ = ρ • (S * (1 + ρ • S)⁻¹)`. -/
theorem inv_sqrt_mul_dualCurvMatrix_eq_smul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
    (CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹ =
      ρ • (S * (1 + ρ • S)⁻¹) := by
  intro S
  let Y := CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹
  have hYtY : Yᵀ * Y = S := transpose_mul_self_sqrt_hessian_inv_sqrt hH hG
  have hYYt_psd : (Y * Yᵀ).PosSemidef := by
    rw [self_mul_transpose_sqrt_hessian_inv_sqrt f x hG]
    exact posSemidef_sqrt_hessianMatrix_mul_inv hG
  let P : Matrix (Fin n) (Fin n) ℝ := 1 + Y * (ρ • Yᵀ)
  have hP_eq : P = 1 + ρ • (Y * Yᵀ) := by dsimp only [P]; rw [Matrix.mul_smul]
  have hP_pd : P.PosDef := by
    rw [hP_eq]; exact Matrix.PosDef.one.add_posSemidef (hYYt_psd.smul hρ.le)
  have hpush : (1 + ρ • (Y * Yᵀ))⁻¹ * Y = Y * (1 + ρ • S)⁻¹ := by
    simpa only [P, hP_eq, Matrix.smul_mul, hYtY] using
      Matrix.one_add_mul_inv_mul_eq (A₂ := Y) (A₄ := ρ • Yᵀ) hP_pd.isUnit
  rw [inv_sqrt_mul_dualCurvMatrix_eq f ρ x hG]
  change Yᵀ * (ρ⁻¹ • 1 + Y * Yᵀ)⁻¹ * Y = ρ • (S * (1 + ρ • S)⁻¹)
  rw [inv_smul_add_eq_smul_inv hρ hYYt_psd, Matrix.mul_assoc, Matrix.smul_mul, hpush,
    Matrix.mul_smul, ← Matrix.mul_assoc, hYtY]

/-- Product-commutation identity for the characteristic polynomials of
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` and
`(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹`. -/
theorem charpoly_sqrt_hessianMatrix_mul_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
        CFC.sqrt (hessianMatrix f x)).charpoly =
      ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹).charpoly := by
  let Y := CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹
  let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
  let B := (ρ⁻¹ • 1 + Yᵀ * Y)⁻¹ * Yᵀ
  have hYtY : Yᵀ * Y = S := transpose_mul_self_sqrt_hessian_inv_sqrt hH hG
  have hM₁ : CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
      CFC.sqrt (hessianMatrix f x) = Y * B := by
    rw [sqrt_hessianMatrix_mul_regInvMatrix_eq hH hG hρ]; dsimp only [Y, B]; rw [Matrix.mul_assoc]
  have hM₂ : (CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹ = B * Y := by
    rw [inv_sqrt_mul_dualCurvMatrix_eq_smul hH hG hρ]
    let P : Matrix (Fin n) (Fin n) ℝ := 1 + ρ • S
    have hS_psd := posSemidef_inv_sqrt_mul_hessianMatrix hH hG
    have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp
      (Matrix.PosDef.one.add_posSemidef (hS_psd.smul hρ.le)).isUnit
    have hcomm : S * P⁻¹ = P⁻¹ * S := by
      have hSP : P * S = S * P := by
        dsimp only [P]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul]
      calc S * P⁻¹ = (P⁻¹ * P) * S * P⁻¹ := by rw [P.nonsing_inv_mul hP_det, Matrix.one_mul]
        _ = P⁻¹ * (P * S) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * (S * P) * P⁻¹ := by rw [hSP]
        _ = P⁻¹ * S * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * S := by rw [P.mul_nonsing_inv hP_det, Matrix.mul_one]
    have hBY : B * Y = (ρ⁻¹ • 1 + S)⁻¹ * S := by dsimp only [B]; rw [Matrix.mul_assoc, hYtY]
    change ρ • (S * P⁻¹) = B * Y
    rw [hBY, inv_smul_add_eq_smul_inv hρ hS_psd, Matrix.smul_mul, hcomm]
  rw [hM₁, hM₂, Matrix.charpoly_mul_comm]

private lemma rational_antitone_of_antitone {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {μ : Fin m → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hanti : Antitone μ) :
    Antitone (fun i : Fin m ↦ (ρ * μ i) / (1 + ρ * μ i)) := by
  intro i j hij
  have hle : μ j ≤ μ i := hanti hij
  have h1 : 0 < 1 + ρ * μ j := by have := hnn j; positivity
  have h2 : 0 < 1 + ρ * μ i := by have := hnn i; positivity
  rw [div_le_div_iff₀ h1 h2]; nlinarith

/-- Sorted-eigenvalue formula for `(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹`:
for every `i`, its `i`-th decreasing eigenvalue equals `(ρ * λ_i) / (1 + ρ * λ_i)`, where `λ_i` is
the `i`-th decreasing eigenvalue of `S = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`. -/
theorem eigenvalues₀_inv_sqrt_mul_dualCurvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ)
    (i : Fin (Fintype.card (Fin n))) :
    let hM₂ := (posSemidef_inv_sqrt_mul_dualCurvMatrix (f := f) (x := x) hG hρ).isHermitian
    let hS := (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian
    hM₂.eigenvalues₀ i = (ρ * hS.eigenvalues₀ i) / (1 + ρ * hS.eigenvalues₀ i) := by
  intro hM₂ hS
  let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
  let M₂ := (CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹
  have hS_psd : S.PosSemidef := posSemidef_inv_sqrt_mul_hessianMatrix hH hG
  have hS_symm : S.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have hM₂_symm : M₂.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM₂
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := hS_symm.eigenvectorBasis hn
  let P : Matrix (Fin n) (Fin n) ℝ := 1 + ρ • S
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.PosDef.one.add_posSemidef (hS_psd.smul hρ.le)).isUnit
  have heig_M₂ : ∀ j : Fin (Fintype.card (Fin n)),
      M₂.toEuclideanLin (b j) =
        ((ρ * hS.eigenvalues₀ j) / (1 + ρ * hS.eigenvalues₀ j)) • b j := by
    intro j
    have hSb : S.toEuclideanLin (b j) = hS.eigenvalues₀ j • b j :=
      hS_symm.apply_eigenvectorBasis hn j
    have hPb : P.toEuclideanLin (b j) = (1 + ρ * hS.eigenvalues₀ j) • b j := by
      dsimp only [P]
      rw [map_add, map_smul, LinearMap.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply, LinearMap.smul_apply, ← Matrix.toEuclideanLin, hSb, smul_smul,
        add_smul, one_smul]
    have hden_pos : 0 < 1 + ρ * hS.eigenvalues₀ j := by
      have := hS_psd.eigenvalues₀_nonneg j; positivity
    have hPinv_b : P⁻¹.toEuclideanLin (b j) = (1 + ρ * hS.eigenvalues₀ j)⁻¹ • b j := by
      have h1 : P⁻¹.toEuclideanLin (P.toEuclideanLin (b j)) = b j := by
        have hcomp : (P⁻¹ * P).toEuclideanLin (b j) = b j := by
          rw [P.nonsing_inv_mul hP_det, Matrix.toEuclideanLin, Matrix.toLpLin_one,
            LinearMap.id_apply]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
          hcomp
      rw [hPb, map_smul] at h1
      calc P⁻¹.toEuclideanLin (b j)
          = (1 + ρ * hS.eigenvalues₀ j)⁻¹ •
              ((1 + ρ * hS.eigenvalues₀ j) • P⁻¹.toEuclideanLin (b j)) := by
              rw [smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul]
        _ = (1 + ρ * hS.eigenvalues₀ j)⁻¹ • b j := by rw [h1]
    have hM₂_eq : M₂ = ρ • (S * P⁻¹) := inv_sqrt_mul_dualCurvMatrix_eq_smul hH hG hρ
    calc M₂.toEuclideanLin (b j)
        = (ρ • (S * P⁻¹)).toEuclideanLin (b j) := by rw [hM₂_eq]
      _ = ρ • S.toEuclideanLin (P⁻¹.toEuclideanLin (b j)) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = ρ • S.toEuclideanLin ((1 + ρ * hS.eigenvalues₀ j)⁻¹ • b j) := by rw [hPinv_b]
      _ = ((ρ * hS.eigenvalues₀ j) / (1 + ρ * hS.eigenvalues₀ j)) • b j := by
            rw [map_smul, hSb, smul_smul, smul_smul]; congr 1; ring
  have hanti := rational_antitone_of_antitone hρ (fun j ↦ hS_psd.eigenvalues₀_nonneg j)
    hS.eigenvalues₀_antitone
  exact congrFun (hM₂_symm.eigenvalues_eq_of_eigenbasis hn b hanti heig_M₂) i

/-- Sorted-eigenvalue equality between
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` and
`(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹`. -/
theorem eigenvalues₀_regInvMatrix_eq_dualCurvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ).isHermitian.eigenvalues₀ =
      (posSemidef_inv_sqrt_mul_dualCurvMatrix (f := f) (x := x) hG hρ).isHermitian.eigenvalues₀ :=
  by
  let hM₁ := (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ).isHermitian
  let hM₂ := (posSemidef_inv_sqrt_mul_dualCurvMatrix (f := f) (x := x) hG hρ).isHermitian
  rw [← List.ofFn_inj, ← hM₁.sort_roots_charpoly_eq_eigenvalues₀,
    ← hM₂.sort_roots_charpoly_eq_eigenvalues₀,
    charpoly_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ]

/-- Sorted-eigenvalue formula for
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` in terms of
the sorted eigenvalues of `S = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`. -/
theorem eigenvalues₀_sqrt_hessianMatrix_mul_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ)
    (i : Fin (Fintype.card (Fin n))) :
    let hM₁ := (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ).isHermitian
    let hS := (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian
    hM₁.eigenvalues₀ i = (ρ * hS.eigenvalues₀ i) / (1 + ρ * hS.eigenvalues₀ i) := by
  intro hM₁ hS
  rw [congrFun (eigenvalues₀_regInvMatrix_eq_dualCurvMatrix hH hG hρ) i]
  exact eigenvalues₀_inv_sqrt_mul_dualCurvMatrix hH hG hρ i

/-- Equality of real spectra of
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` and
`(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹`. -/
theorem spectrum_regInvMatrix_eq_dualCurvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    spectrum ℝ
        (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)) =
      spectrum ℝ ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹) := by
  let hM₁ := (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ).isHermitian
  let hM₂ := (posSemidef_inv_sqrt_mul_dualCurvMatrix (f := f) (x := x) hG hρ).isHermitian
  have heig : hM₁.eigenvalues = hM₂.eigenvalues :=
    (hM₁.eigenvalues_eq_eigenvalues_iff hM₂).mpr
      (charpoly_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ)
  rw [hM₁.spectrum_real_eq_range_eigenvalues, hM₂.spectrum_real_eq_range_eigenvalues, heig]

/-- Equality of smallest positive eigenvalues `minPosEigenvalue` of
`CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)` and
`(CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹`. -/
theorem minPosEigenvalue_regInvMatrix_eq_dualCurvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    minPosEigenvalue
        (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)) =
      minPosEigenvalue ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ x * (CFC.sqrt G)⁻¹) := by
  rw [minPosEigenvalue_def, minPosEigenvalue_def,
    spectrum_regInvMatrix_eq_dualCurvMatrix hH hG hρ]

/-! ### 4. Range invariance, singular-value formulas, and closed-form identities for `condConstAt`
-/

/-- Range invariance of the Hessian under regularized positive-definite sandwiching:
`LinearMap.range (hessianMatrix f x).toEuclideanLin` coincides with the range of
`(CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
CFC.sqrt (hessianMatrix f x)).toEuclideanLin`. -/
theorem range_hessianMatrix_eq_range_sqrt_mul_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    LinearMap.range (hessianMatrix f x).toEuclideanLin =
      LinearMap.range
        (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
          CFC.sqrt (hessianMatrix f x)).toEuclideanLin := by
  let M := CFC.sqrt (hessianMatrix f x)
  let K := regInvMatrix f G ρ x
  have hK : K.PosDef := posDef_regInvMatrix hG hρ hH
  have hker : LinearMap.ker K.toEuclideanLin ≤ LinearMap.ker Mᵀ.toEuclideanLin := by
    intro v hv
    have hv0 : v = 0 :=
      (quadNormSq_eq_zero_iff_of_posDef hK).mp
        ((quadNormSq_eq_zero_iff_of_posSemidef hK.posSemidef).mpr (LinearMap.mem_ker.mp hv))
    simp [hv0]
  have hrange := range_toEuclideanLin_transpose_eq_transpose_mul_posSemidef_mul hK.posSemidef hker
  have hM_range : LinearMap.range (hessianMatrix f x).toEuclideanLin =
      LinearMap.range Mᵀ.toEuclideanLin := by
    rw [transpose_cfcSqrt]; exact hH.range_toEuclideanLin_sqrt.symm
  rw [hM_range]
  have hMt : Mᵀ = M := transpose_cfcSqrt _
  simpa only [hMt] using hrange

/-- Squared `scaledSingularValues f G x i` equals the `i`-th decreasing eigenvalue of
`S = (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`. -/
theorem sq_scaledSingularValues_eq_eigenvalues₀_inv_sqrt_hessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (i : Fin n) :
    scaledSingularValues f G x i ^ 2 =
      (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) := by
  let Y := CFC.sqrt (hessianMatrix f x) * (CFC.sqrt G)⁻¹
  let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
  let hS := (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian
  let j : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  have hj_val : (j : ℕ) = (i : ℕ) := Fin.val_cast (Fintype.card_fin n).symm i
  have hcast_eq : Y.toEuclideanLin.singularValues i = Y.toEuclideanLin.singularValues j := by
    rw [hj_val]
  rw [scaledSingularValues_def, hcast_eq,
    Y.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace j]
  have hYtY : Yᵀ * Y = S := transpose_mul_self_sqrt_hessian_inv_sqrt hH hG
  have hop : LinearMap.adjoint Y.toEuclideanLin ∘ₗ Y.toEuclideanLin = S.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change Yᵀ.toEuclideanLin ∘ₗ Y.toEuclideanLin = S.toEuclideanLin
    rw [← hYtY]
    exact (Matrix.toLpLin_mul_same 2 Yᵀ Y).symm
  exact congrFun
    (LinearMap.IsSymmetric.eigenvalues_congr hop Y.toEuclideanLin.isSymmetric_adjoint_comp_self
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS) finrank_euclideanSpace) j

/-- Characterization of `scaledSingularValues f G x i` as the square root of the `i`-th decreasing
eigenvalue of `(CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹`. -/
theorem scaledSingularValues_eq_sqrt_eigenvalues₀_inv_sqrt_hessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (i : Fin n) :
    scaledSingularValues f G x i =
      Real.sqrt
        ((posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i)) := by
  rw [← sq_scaledSingularValues_eq_eigenvalues₀_inv_sqrt_hessian hH hG i,
    Real.sqrt_sq (scaledSingularValues_nonneg f G x i)]

/-- Characterization of `scaledSingularValues f G x i` as the square root of the `i`-th decreasing
eigenvalue of `CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)`. -/
theorem scaledSingularValues_eq_sqrt_eigenvalues₀_hessian_inv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (i : Fin n) :
    scaledSingularValues f G x i =
      Real.sqrt
        ((posSemidef_sqrt_hessianMatrix_mul_inv (f := f) (x := x) hG).isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i)) := by
  let hT := (posSemidef_sqrt_hessianMatrix_mul_inv (f := f) (x := x) hG).isHermitian
  let hS := (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian
  have hchar : (CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)).charpoly =
      ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹).charpoly := by
    rw [← self_mul_transpose_sqrt_hessian_inv_sqrt f x hG,
      ← transpose_mul_self_sqrt_hessian_inv_sqrt hH hG, Matrix.charpoly_mul_comm]
  have heig : hT.eigenvalues₀ = hS.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues₀,
      ← hS.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  rw [scaledSingularValues_eq_sqrt_eigenvalues₀_inv_sqrt_hessian hH hG i, heig]

/-- First spectral identity for `condConstAt`:
`condConstAt f G ρ x = minPosEigenvalue (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
CFC.sqrt (hessianMatrix f x))`. -/
theorem condConstAt_eq_minPosEigenvalue {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    condConstAt f G ρ x =
      minPosEigenvalue
        (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)) := by
  rw [condConstAt_def, range_hessianMatrix_eq_range_sqrt_mul_regInvMatrix hH hG hρ]
  have hfun :
      (fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪(CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
            CFC.sqrt (hessianMatrix f x)).toEuclideanLin v, v⟫_ℝ / ‖v‖ ^ 2) =
      (fun v : EuclideanSpace ℝ (Fin n) ↦
        quadNormSq
          (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x *
            CFC.sqrt (hessianMatrix f x)) v / ‖v‖ ^ 2) := by
    ext v; rw [real_inner_comm, ← quadNormSq_def]
  rw [hfun]
  exact sInf_rayleigh_range_eq_minPosEigenvalue
    (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ)

private lemma posSpectrum_regInvMatrix_eq_image_posSpectrum_scaledHessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    {μ ∈ spectrum ℝ
        (CFC.sqrt (hessianMatrix f x) * regInvMatrix f G ρ x * CFC.sqrt (hessianMatrix f x)) |
      0 < μ} =
      (fun t : ℝ ↦ (ρ * t) / (1 + ρ * t)) ''
        {t ∈ spectrum ℝ ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹) | 0 < t} := by
  let hM₁ := (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ).isHermitian
  let hS_psd := posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG
  let hS := hS_psd.isHermitian
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_image, hM₁.spectrum_real_eq_range_eigenvalues,
    hS.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨⟨i, rfl⟩, hμ_pos⟩
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
    have hform := eigenvalues₀_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ j
    have hj_M₁ : hM₁.eigenvalues i = hM₁.eigenvalues₀ j := rfl
    have hj_S : hS.eigenvalues i = hS.eigenvalues₀ j := rfl
    rw [hj_M₁, hform, ← hj_S] at hμ_pos ⊢
    have ht_pos : 0 < hS.eigenvalues i := by
      by_contra hle
      have ht0 := le_antisymm (not_lt.mp hle) (hS_psd.eigenvalues_nonneg i)
      simp [ht0] at hμ_pos
    exact ⟨hS.eigenvalues i, ⟨⟨i, rfl⟩, ht_pos⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, ht_pos⟩, rfl⟩
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
    exact ⟨⟨i, eigenvalues₀_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ j⟩, by positivity⟩

/-- Second spectral identity for `condConstAt`: expression as the infimum of
`(ρ * σ_i(x)^2) / (1 + ρ * σ_i(x)^2)` over positive scaled singular values `σ_i(x) > 0`. -/
theorem condConstAt_eq_inf_scaledSingularValues {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    condConstAt f G ρ x =
      sInf ((fun i : Fin n ↦
        (ρ * scaledSingularValues f G x i ^ 2) /
          (1 + ρ * scaledSingularValues f G x i ^ 2)) ''
        {i : Fin n | 0 < scaledSingularValues f G x i}) := by
  rw [condConstAt_eq_minPosEigenvalue hH hG hρ, minPosEigenvalue_def,
    posSpectrum_regInvMatrix_eq_image_posSpectrum_scaledHessian hH hG hρ]
  congr 1
  let hS := (posSemidef_inv_sqrt_mul_hessianMatrix (x := x) hH hG).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  ext μ
  simp only [Set.mem_image, Set.mem_ofPred_eq, hS.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨t, ⟨⟨k, rfl⟩, ht_pos⟩, rfl⟩
    let j : Fin (Fintype.card (Fin n)) := e.symm k
    let i : Fin n := Fin.cast (Fintype.card_fin n) j
    have hij : Fin.cast (Fintype.card_fin n).symm i = j := by simp [i]
    have hsq : scaledSingularValues f G x i ^ 2 = hS.eigenvalues k := by
      rw [sq_scaledSingularValues_eq_eigenvalues₀_inv_sqrt_hessian hH hG i, hij]; rfl
    have hσ_pos : 0 < scaledSingularValues f G x i := by
      by_contra hle
      have h0 := le_antisymm (not_lt.mp hle) (scaledSingularValues_nonneg f G x i)
      rw [← hsq, h0] at ht_pos; norm_num at ht_pos
    exact ⟨i, hσ_pos, by rw [hsq]⟩
  · rintro ⟨i, hσ_pos, rfl⟩
    let j : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
    let k : Fin n := e j
    have hsq : scaledSingularValues f G x i ^ 2 = hS.eigenvalues k := by
      rw [sq_scaledSingularValues_eq_eigenvalues₀_inv_sqrt_hessian hH hG i]
      exact (hS.eigenvalues_apply_equivOfCardEq j).symm
    exact ⟨scaledSingularValues f G x i ^ 2, ⟨⟨k, hsq.symm⟩, pow_pos hσ_pos 2⟩, rfl⟩

/-- Third spectral identity for `condConstAt`: closed-form rational formula in terms of
`minPosEigenvalue ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹)`. -/
theorem condConstAt_eq_div_minPosEigenvalue {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    condConstAt f G ρ x =
      (ρ * minPosEigenvalue ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹)) /
        (1 + ρ * minPosEigenvalue ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹)) := by
  let S := (CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹
  have hS : S.PosSemidef := posSemidef_inv_sqrt_mul_hessianMatrix hH hG
  rw [condConstAt_eq_minPosEigenvalue hH hG hρ, minPosEigenvalue_def,
    posSpectrum_regInvMatrix_eq_image_posSpectrum_scaledHessian hH hG hρ]
  change sInf ((fun t : ℝ ↦ (ρ * t) / (1 + ρ * t)) '' {t ∈ spectrum ℝ S | 0 < t}) =
    (ρ * minPosEigenvalue S) / (1 + ρ * minPosEigenvalue S)
  by_cases hS0 : S = 0
  · rw [hS0]
    have hemp : {t ∈ spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℝ) | 0 < t} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, spectrum.mem_iff, sub_zero, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hnot ht_pos; rw [Algebra.algebraMap_eq_smul_one] at hnot
      exact hnot (isUnit_smul_one_matrix ht_pos.ne')
    simp [hemp]
  · have hleast_S := isLeast_posSpectrum_minPosEigenvalue hS hS0
    have hleast_img : IsLeast
        ((fun t : ℝ ↦ (ρ * t) / (1 + ρ * t)) '' {t ∈ spectrum ℝ S | 0 < t})
        ((ρ * minPosEigenvalue S) / (1 + ρ * minPosEigenvalue S)) := by
      refine ⟨⟨minPosEigenvalue S, hleast_S.1, rfl⟩, ?_⟩
      rintro _ ⟨t, ht_mem, rfl⟩
      have hle : minPosEigenvalue S ≤ t := hleast_S.2 ht_mem
      have hm_pos : 0 < minPosEigenvalue S := hleast_S.1.2
      have ht_pos : 0 < t := ht_mem.2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact hleast_img.csInf_eq

/-- Under `(hessianMatrix f x).PosSemidef`, `G.PosDef`, and `0 < ρ`, the condition constant
`condConstAt f G ρ x` is strictly less than `1` (in every dimension `n : ℕ`, including `n = 0` and
when `hessianMatrix f x = 0`). -/
theorem condConstAt_lt_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    condConstAt f G ρ x < 1 := by
  rw [condConstAt_eq_div_minPosEigenvalue hH hG hρ]
  have hnn := minPosEigenvalue_nonneg ((CFC.sqrt G)⁻¹ * hessianMatrix f x * (CFC.sqrt G)⁻¹)
  rw [div_lt_one (by positivity)]; linarith

/-- If `hessianMatrix f z` is positive semidefinite for all `z ∈ levelSet f G L ρ x₀ y₀`,
`G.PosDef`, and `0 < ρ`, then `condConstAt f G ρ '' levelSet f G L ρ x₀ y₀` is bounded below. -/
theorem bddBelow_image_condConstAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    BddBelow (condConstAt f G ρ '' levelSet f G L ρ x₀ y₀) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact condConstAt_nonneg (hH z hz) hG hρ⟩

/-- If `hessianMatrix f z` is positive semidefinite on `levelSet f G L ρ x₀ y₀`, `G.PosDef`, and
`0 < ρ`, then `0 ≤ condConst f G L ρ x₀ y₀`. -/
theorem condConst_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) : 0 ≤ condConst f G L ρ x₀ y₀ := by
  rw [condConst_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩; exact condConstAt_nonneg (hH z hz) hG hρ

/-- For any `x ∈ levelSet f G L ρ x₀ y₀`, `condConst f G L ρ x₀ y₀ ≤ condConstAt f G ρ x` whenever
`hessianMatrix f` is positive semidefinite on `levelSet`, `G.PosDef`, and `0 < ρ`. -/
theorem condConst_le_condConstAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ x : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) (hx : x ∈ levelSet f G L ρ x₀ y₀) :
    condConst f G L ρ x₀ y₀ ≤ condConstAt f G ρ x :=
  csInf_le (bddBelow_image_condConstAt hH hG hρ) ⟨x, hx, rfl⟩

/-- Under positive-semidefiniteness of `hessianMatrix f` on `levelSet`, `G.PosDef`, and `0 < ρ`,
`condConst f G L ρ x₀ y₀ < 1`. -/
theorem condConst_lt_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) : condConst f G L ρ x₀ y₀ < 1 :=
  (condConst_le_condConstAt hH hG hρ (self_mem_levelSet f G L ρ x₀ y₀)).trans_lt
    (condConstAt_lt_one (hH x₀ (self_mem_levelSet f G L ρ x₀ y₀)) hG hρ)

end Papers.arxiv_2205_11033
