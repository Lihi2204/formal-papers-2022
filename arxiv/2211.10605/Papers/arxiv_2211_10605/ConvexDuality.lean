module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v2), https://arxiv.org/abs/2211.10605v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2211_10605.SystemModel

import PaperLib.Analysis.ComplexHessian.Minkowski
import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.InverseTraceDet
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Waterfilling
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Spectral Decompositions, Log-Det Concavity, Matrix Waterfilling, and Slater Duality

This module develops the reusable spectral, matrix-analytic, and convex duality results used in the
solutions of problems $(\mathrm{P}1)$, $(\mathrm{P}2)$, and $(\mathrm{P}3)$ and the R-max
vertex characterization in `arXiv:2211.10605v2`, proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* **Unitary EVD nullspace partition and thin SVD**:
  `Papers.arxiv_2211_10605.exists_posSemidef_nullspace_partition`,
  `exists_matrix_nullspace_partition`, `exists_matrix_thin_svd`,
  `fromCols_conjTranspose_mul_self`, `fromCols_mul_fromBlocks_mul_conjTranspose`,
  `posSemidef_cong_fromCols_iff`, `posDef_cong_fromCols_iff`, `trace_cong_fromCols`,
  `det_one_add_mul_conjTranspose_comm`.
* **Concavity of log-determinant and rate, convexity of inverse trace and CRB**:
  `Papers.arxiv_2211_10605.concaveOn_re_log_det_posDef`, `concaveOn_achievableRate`,
  `continuousOn_achievableRate`, `convexOn_re_trace_inv_posDef`, `convexOn_extendedTargetCRB`.
* **Hadamard equality, matrix waterfilling, and R-max optimality**:
  `Papers.arxiv_2211_10605.eq_diagonal_of_posDef_of_re_det_eq_prod_re_diag`,
  `waterfilling_unconstrained_opt_and_unique`, `exists_telatar_waterfilling_optimal`.
* **Finite-dimensional convex Slater strong duality**:
  `Papers.arxiv_2211_10605.exists_dual_multipliers_of_slater`,
  `exists_dual_multipliers_scalar_of_slater`.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Part 1: Unitary EVD Nullspace Partition, Thin SVD, and Block Congruence Identities -/

private theorem eq_zero_of_conjTranspose_mul_self_eq_zero {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (hX : Xᴴ * X = 0) : X = 0 := by
  ext i j
  have hdiag : (Xᴴ * X) j j = 0 := by rw [hX]; rfl
  have hre : (∑ k : Fin m, star (X k j) * X k j).re = 0 := by
    simpa [Matrix.mul_apply] using congrArg Complex.re hdiag
  have hnorm_sum : ∑ k : Fin m, ‖X k j‖ ^ 2 = 0 := by
    have hterm : ∀ k : Fin m, (star (X k j) * X k j).re = ‖X k j‖ ^ 2 := fun k ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum] at hre
    simpa only [hterm] using hre
  have hzero : ‖X i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hnorm_sum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

private theorem posSemidef_diagonal_ofReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  simpa [Complex.le_def] using hd i

private theorem logb_two_prod_eq_sum {n : ℕ} {f : Fin n → ℝ} (hf : ∀ k, 0 < f k) :
    Real.logb 2 (∏ k : Fin n, f k) = ∑ k : Fin n, Real.logb 2 (f k) := by
  simp only [Real.logb, Real.log_prod (fun k _ ↦ (hf k).ne'), Finset.sum_div]

/-- Spectral nullspace partition of a Hermitian positive semidefinite matrix `D`: decomposes
`D = Q₁ * diagonal σ * Q₁ᴴ` with `σ i > 0` and `[Q₁ Q₀]` unitary so `D * Q₀ = 0` and
`Q₀ᴴ * D = 0`. -/
theorem exists_posSemidef_nullspace_partition {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ)
    (hD : D.PosSemidef) :
    ∃ (r d : ℕ) (_ : r + d = M) (Q₁ : Matrix (Fin M) (Fin r) ℂ)
      (Q₀ : Matrix (Fin M) (Fin d) ℂ) (σ : Fin r → ℝ),
      (∀ i, 0 < σ i) ∧
      Q₁ᴴ * Q₁ = 1 ∧ Q₀ᴴ * Q₀ = 1 ∧ Q₁ᴴ * Q₀ = 0 ∧ Q₀ᴴ * Q₁ = 0 ∧
      Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1 ∧
      D = Q₁ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Q₁ᴴ ∧
      D * Q₀ = 0 ∧ Q₀ᴴ * D = 0 := by
  classical
  let hH := hD.isHermitian
  let U : Matrix (Fin M) (Fin M) ℂ := hH.eigenvectorUnitary
  let lam : Fin M → ℝ := hH.eigenvalues
  have hUU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUU₂ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  let s₁ : Finset (Fin M) := Finset.univ.filter (fun i ↦ lam i ≠ 0)
  let s₀ : Finset (Fin M) := Finset.univ.filter (fun i ↦ lam i = 0)
  have hs_disj : Disjoint s₁ s₀ := Finset.disjoint_left.mpr fun a h1 h0 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hs_union : s₁ ∪ s₀ = Finset.univ := by
    ext a; simp [s₁, s₀, ne_or_eq]
  have hrd : s₁.card + s₀.card = M := by
    rw [← Finset.card_union_of_disjoint hs_disj, hs_union, Finset.card_univ, Fintype.card_fin]
  let e₁ : Fin s₁.card ≃ {i : Fin M // i ∈ s₁} := (Finset.equivFin s₁).symm
  let e₀ : Fin s₀.card ≃ {i : Fin M // i ∈ s₀} := (Finset.equivFin s₀).symm
  let f₁ : Fin s₁.card → Fin M := fun j ↦ (e₁ j).1
  let f₀ : Fin s₀.card → Fin M := fun k ↦ (e₀ k).1
  have hf₁_inj : Function.Injective f₁ := Subtype.val_injective.comp e₁.injective
  have hf₀_inj : Function.Injective f₀ := Subtype.val_injective.comp e₀.injective
  have hf_ne : ∀ j k, f₁ j ≠ f₀ k := fun j k hjk ↦ by
    have h1 : lam (f₁ j) ≠ 0 := (Finset.mem_filter.mp (e₁ j).2).2
    have h0 : lam (f₀ k) = 0 := (Finset.mem_filter.mp (e₀ k).2).2
    exact h1 (hjk ▸ h0)
  let Q₁ : Matrix (Fin M) (Fin s₁.card) ℂ := U.submatrix id f₁
  let Q₀ : Matrix (Fin M) (Fin s₀.card) ℂ := U.submatrix id f₀
  let σ : Fin s₁.card → ℝ := fun j ↦ lam (f₁ j)
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦
    lt_of_le_of_ne (hD.eigenvalues_nonneg (f₁ j)) ((Finset.mem_filter.mp (e₁ j).2).2).symm
  have hQ₁₁ : Q₁ᴴ * Q₁ = 1 := by
    ext j k
    have hentry : (Q₁ᴴ * Q₁) j k = (Uᴴ * U) (f₁ j) (f₁ k) := by
      simp [Q₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry, hUU₁]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, hf₁_inj.ne hjk]
  have hQ₀₀ : Q₀ᴴ * Q₀ = 1 := by
    ext j k
    have hentry : (Q₀ᴴ * Q₀) j k = (Uᴴ * U) (f₀ j) (f₀ k) := by
      simp [Q₀, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry, hUU₁]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, hf₀_inj.ne hjk]
  have hQ₁₀ : Q₁ᴴ * Q₀ = 0 := by
    ext j k
    have hentry : (Q₁ᴴ * Q₀) j k = (Uᴴ * U) (f₁ j) (f₀ k) := by
      simp [Q₁, Q₀, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry, hUU₁, Matrix.one_apply_ne (hf_ne j k), Matrix.zero_apply]
  have hQ₀₁ : Q₀ᴴ * Q₁ = 0 := by
    ext j k
    have hentry : (Q₀ᴴ * Q₁) j k = (Uᴴ * U) (f₀ j) (f₁ k) := by
      simp [Q₁, Q₀, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry, hUU₁, Matrix.one_apply_ne (hf_ne k j).symm, Matrix.zero_apply]
  have hsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1 := by
    ext i i'
    have hsum₁ : ∑ j : Fin s₁.card, U i (f₁ j) * star (U i' (f₁ j)) =
        ∑ a ∈ s₁, U i a * star (U i' a) := by
      rw [← Finset.sum_coe_sort s₁ (fun a ↦ U i a * star (U i' a))]
      exact Equiv.sum_comp e₁ (fun a : {x : Fin M // x ∈ s₁} ↦ U i a.1 * star (U i' a.1))
    have hsum₀ : ∑ k : Fin s₀.card, U i (f₀ k) * star (U i' (f₀ k)) =
        ∑ a ∈ s₀, U i a * star (U i' a) := by
      rw [← Finset.sum_coe_sort s₀ (fun a ↦ U i a * star (U i' a))]
      exact Equiv.sum_comp e₀ (fun a : {x : Fin M // x ∈ s₀} ↦ U i a.1 * star (U i' a.1))
    have htot : (Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ) i i' = (U * Uᴴ) i i' := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q₁, Q₀,
        Matrix.submatrix_apply, id_eq]
      rw [hsum₁, hsum₀, ← Finset.sum_union hs_disj, hs_union]
    rw [htot, hUU₂]
  have hD_eq : D = Q₁ * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Q₁ᴴ := by
    have hspec : D = U * Matrix.diagonal (fun a ↦ (lam a : ℂ)) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    ext i i'
    have hL : D i i' = ∑ a : Fin M, U i a * (lam a : ℂ) * star (U i' a) := by
      conv_lhs => rw [hspec, Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    have hR : (Q₁ * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Q₁ᴴ) i i' =
        ∑ j : Fin s₁.card, U i (f₁ j) * (lam (f₁ j) : ℂ) * star (U i' (f₁ j)) := by
      rw [Matrix.mul_apply]
      simp [Q₁, σ, Matrix.mul_diagonal]
    have hsum₁ : ∑ j : Fin s₁.card, U i (f₁ j) * (lam (f₁ j) : ℂ) * star (U i' (f₁ j)) =
        ∑ a ∈ s₁, U i a * (lam a : ℂ) * star (U i' a) := by
      rw [← Finset.sum_coe_sort s₁ (fun a ↦ U i a * (lam a : ℂ) * star (U i' a))]
      exact Equiv.sum_comp e₁
        (fun a : {x : Fin M // x ∈ s₁} ↦ U i a.1 * (lam a.1 : ℂ) * star (U i' a.1))
    have hsum₀ : ∑ a ∈ s₀, U i a * (lam a : ℂ) * star (U i' a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    rw [hL, hR, hsum₁, ← hs_union, Finset.sum_union hs_disj, hsum₀, add_zero]
  exact ⟨s₁.card, s₀.card, hrd, Q₁, Q₀, σ, hσ_pos, hQ₁₁, hQ₀₀, hQ₁₀, hQ₀₁, hsum, hD_eq,
    by rw [hD_eq, Matrix.mul_assoc, hQ₁₀, Matrix.mul_zero],
    by rw [hD_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ₀₁, Matrix.zero_mul, Matrix.zero_mul]⟩

/-- Right-singular nullspace partition of a matrix `H`: decomposes `Hᴴ * H = V₁ * diag(lam²) * V₁ᴴ`
with `lam i > 0`, `[V₁ V₀]` unitary, and `H * V₀ = 0`. -/
theorem exists_matrix_nullspace_partition {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ) :
    ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ)
      (V₀ : Matrix (Fin M) (Fin d) ℂ) (lam : Fin r → ℝ),
      (∀ i, 0 < lam i) ∧
      V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
      V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
      Hᴴ * H = V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
      H * V₀ = 0 := by
  obtain ⟨r, d, hrd, V₁, V₀, σ, hσ, hV₁₁, hV₀₀, hV₁₀, hV₀₁, hsum, hHH, hHH₀, _⟩ :=
    exists_posSemidef_nullspace_partition (Hᴴ * H) (Matrix.posSemidef_conjTranspose_mul_self H)
  let lam : Fin r → ℝ := fun i ↦ Real.sqrt (σ i)
  have hdiag : Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) =
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; exact_mod_cast Real.sq_sqrt (hσ i).le
    · simp [hij]
  have hHV₀ : H * V₀ = 0 := by
    refine eq_zero_of_conjTranspose_mul_self_eq_zero (H * V₀) ?_
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ H V₀, hHH₀,
      Matrix.mul_zero]
  exact ⟨r, d, hrd, V₁, V₀, lam, fun i ↦ Real.sqrt_pos.mpr (hσ i), hV₁₁, hV₀₀, hV₁₀, hV₀₁,
    hsum, hdiag ▸ hHH, hHV₀⟩

/-- Thin singular value decomposition of a matrix `B : Matrix (Fin N) (Fin r) ℂ`: gives
`B = U * diagonal σ * Vᴴ` with positive singular values `σ k > 0`, orthonormal `U`, `V`, and a
complementary nullspace isometry `V₀` satisfying `B * V₀ = 0`. -/
theorem exists_matrix_thin_svd {N r : ℕ} (B : Matrix (Fin N) (Fin r) ℂ) :
    ∃ (rt d0 : ℕ) (_ : rt + d0 = r) (U : Matrix (Fin N) (Fin rt) ℂ)
      (V : Matrix (Fin r) (Fin rt) ℂ) (V₀ : Matrix (Fin r) (Fin d0) ℂ) (σ : Fin rt → ℝ),
      (∀ k, 0 < σ k) ∧
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ V₀ᴴ * V₀ = 1 ∧ Vᴴ * V₀ = 0 ∧ V₀ᴴ * V = 0 ∧
      V * Vᴴ + V₀ * V₀ᴴ = 1 ∧
      B = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ ∧
      B * V₀ = 0 := by
  obtain ⟨rt, d0, hrd, V, V₀, σ, hσ, hVV, hV₀₀, hVV₀, hV₀V, hsum, hBB, hBV₀⟩ :=
    exists_matrix_nullspace_partition B
  let Dinv : Matrix (Fin rt) (Fin rt) ℂ := Matrix.diagonal (fun k ↦ ((σ k)⁻¹ : ℂ))
  let D : Matrix (Fin rt) (Fin rt) ℂ := Matrix.diagonal (fun k ↦ (σ k : ℂ))
  let U : Matrix (Fin N) (Fin rt) ℂ := B * V * Dinv
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j; by_cases hij : i = j <;> simp [Dinv, hij, Ne.symm]
  have hDinv_D : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne')]
    · simp [hij]
  have hDsq : Dinv * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : ℂ)) * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ i).ne'
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; field_simp [hne]
    · simp [hij]
  have hUU : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = Dinv * Vᴴ * (Bᴴ * B) * V * Dinv := by
        dsimp [U]; simp only [Matrix.conjTranspose_mul, hDinv_herm, Matrix.mul_assoc]
      _ = Dinv * (Vᴴ * V) * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : ℂ)) * (Vᴴ * V) * Dinv := by
        rw [hBB]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, Matrix.mul_one, hDsq]
  have hB_eq : B = U * D * Vᴴ := by
    symm
    calc
      U * D * Vᴴ = B * V * (Dinv * D) * Vᴴ := by dsimp [U]; simp only [Matrix.mul_assoc]
      _ = B * (V * Vᴴ) := by rw [hDinv_D, Matrix.mul_one, Matrix.mul_assoc]
      _ = B * (1 - V₀ * V₀ᴴ) := by rw [eq_sub_of_add_eq hsum]
      _ = B := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBV₀, Matrix.zero_mul,
        sub_zero]
  exact ⟨rt, d0, hrd, U, V, V₀, σ, hσ, hUU, hVV, hV₀₀, hVV₀, hV₀V, hsum, hB_eq, hBV₀⟩

/-- Unitarity of `[Q₁ Q₀]` built from complementary orthonormal columns `Q₁` and `Q₀`. -/
theorem fromCols_conjTranspose_mul_self {M r d : ℕ}
    {Q₁ : Matrix (Fin M) (Fin r) ℂ} {Q₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : Q₁ᴴ * Q₁ = 1) (h₀₀ : Q₀ᴴ * Q₀ = 1)
    (h₁₀ : Q₁ᴴ * Q₀ = 0) (h₀₁ : Q₀ᴴ * Q₁ = 0)
    (hsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1) :
    (Matrix.fromCols Q₁ Q₀)ᴴ * Matrix.fromCols Q₁ Q₀ = 1 ∧
    Matrix.fromCols Q₁ Q₀ * (Matrix.fromCols Q₁ Q₀)ᴴ = 1 := by
  have hct : (Matrix.fromCols Q₁ Q₀)ᴴ = Matrix.fromRows Q₁ᴴ Q₀ᴴ := by
    have h := congrArg Matrix.conjTranspose
      (Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose Q₁ᴴ Q₀ᴴ)
    simpa [Matrix.conjTranspose_conjTranspose] using h.symm
  refine ⟨?_, ?_⟩
  · rw [hct, Matrix.fromRows_mul_fromCols, h₁₁, h₁₀, h₀₁, h₀₀, Matrix.fromBlocks_one]
  · rw [hct, Matrix.fromCols_mul_fromRows, hsum]

/-- Block expansion of `fromCols Q₁ Q₀ * fromBlocks S₁₁ C D₂₁ S₀₀ * (fromCols Q₁ Q₀)ᴴ`. -/
theorem fromCols_mul_fromBlocks_mul_conjTranspose {M r d : ℕ}
    (Q₁ : Matrix (Fin M) (Fin r) ℂ) (Q₀ : Matrix (Fin M) (Fin d) ℂ)
    (S₁₁ : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin d) ℂ)
    (D₂₁ : Matrix (Fin d) (Fin r) ℂ) (S₀₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁ C D₂₁ S₀₀ * (Matrix.fromCols Q₁ Q₀)ᴴ =
      Q₁ * S₁₁ * Q₁ᴴ + Q₁ * C * Q₀ᴴ + Q₀ * D₂₁ * Q₁ᴴ + Q₀ * S₀₀ * Q₀ᴴ := by
  have hct : (Matrix.fromCols Q₁ Q₀)ᴴ = Matrix.fromRows Q₁ᴴ Q₀ᴴ := by
    have h := congrArg Matrix.conjTranspose
      (Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose Q₁ᴴ Q₀ᴴ)
    simpa [Matrix.conjTranspose_conjTranspose] using h.symm
  rw [hct]
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Finset.sum_mul, Finset.sum_add_distrib, add_mul, mul_assoc]
  ring

private theorem posSemidef_cong_unitary_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n]
    {Q : Matrix m n ℂ} (hQQ₁ : Qᴴ * Q = 1) (B : Matrix n n ℂ) :
    (Q * B * Qᴴ).PosSemidef ↔ B.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun hB ↦ hB.mul_mul_conjTranspose_same Q⟩
  have h1 : Qᴴ * (Q * B * Qᴴ) * Q = B := by
    calc
      Qᴴ * (Q * B * Qᴴ) * Q = (Qᴴ * Q) * B * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hQQ₁, Matrix.one_mul, Matrix.mul_one]
  rw [← h1]
  simpa [Matrix.conjTranspose_conjTranspose] using h.mul_mul_conjTranspose_same Qᴴ

private theorem posDef_cong_unitary_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Q : Matrix m n ℂ} (hQQ₁ : Qᴴ * Q = 1) (hQQ₂ : Q * Qᴴ = 1) (B : Matrix n n ℂ) :
    (Q * B * Qᴴ).PosDef ↔ B.PosDef := by
  have hQ_inj : Function.Injective Q.vecMul := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hQQ₂, Matrix.vecMul_one] using congrArg (fun v ↦ v ᵥ* Qᴴ) hxy
  have hQh_inj : Function.Injective Qᴴ.vecMul := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hQQ₁, Matrix.vecMul_one] using congrArg (fun v ↦ v ᵥ* Q) hxy
  refine ⟨fun h ↦ ?_, fun hB ↦ hB.mul_mul_conjTranspose_same hQ_inj⟩
  have h1 : Qᴴ * (Q * B * Qᴴ) * Q = B := by
    calc
      Qᴴ * (Q * B * Qᴴ) * Q = (Qᴴ * Q) * B * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hQQ₁, Matrix.one_mul, Matrix.mul_one]
  rw [← h1]
  simpa [Matrix.conjTranspose_conjTranspose] using h.mul_mul_conjTranspose_same hQh_inj

/-- Congruence invariance of positive semidefiniteness under the unitary basis `[Q₁ Q₀]`. -/
theorem posSemidef_cong_fromCols_iff {M r d : ℕ}
    {Q₁ : Matrix (Fin M) (Fin r) ℂ} {Q₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : Q₁ᴴ * Q₁ = 1) (h₀₀ : Q₀ᴴ * Q₀ = 1)
    (h₁₀ : Q₁ᴴ * Q₀ = 0) (h₀₁ : Q₀ᴴ * Q₁ = 0)
    (hsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (S₁₁ : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin d) ℂ)
    (S₀₀ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁ C Cᴴ S₀₀ *
      (Matrix.fromCols Q₁ Q₀)ᴴ).PosSemidef ↔
      (Matrix.fromBlocks S₁₁ C Cᴴ S₀₀).PosSemidef :=
  posSemidef_cong_unitary_iff
    (fromCols_conjTranspose_mul_self h₁₁ h₀₀ h₁₀ h₀₁ hsum).1
    (Matrix.fromBlocks S₁₁ C Cᴴ S₀₀)

/-- Congruence invariance of positive definiteness under the unitary basis `[Q₁ Q₀]`. -/
theorem posDef_cong_fromCols_iff {M r d : ℕ}
    {Q₁ : Matrix (Fin M) (Fin r) ℂ} {Q₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : Q₁ᴴ * Q₁ = 1) (h₀₀ : Q₀ᴴ * Q₀ = 1)
    (h₁₀ : Q₁ᴴ * Q₀ = 0) (h₀₁ : Q₀ᴴ * Q₁ = 0)
    (hsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (S₁₁ : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin d) ℂ)
    (S₀₀ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁ C Cᴴ S₀₀ *
      (Matrix.fromCols Q₁ Q₀)ᴴ).PosDef ↔
      (Matrix.fromBlocks S₁₁ C Cᴴ S₀₀).PosDef :=
  have hQ := fromCols_conjTranspose_mul_self h₁₁ h₀₀ h₁₀ h₀₁ hsum
  posDef_cong_unitary_iff hQ.1 hQ.2 (Matrix.fromBlocks S₁₁ C Cᴴ S₀₀)

/-- Trace invariance under congruence by `[Q₁ Q₀]`. -/
theorem trace_cong_fromCols {M r d : ℕ}
    {Q₁ : Matrix (Fin M) (Fin r) ℂ} {Q₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : Q₁ᴴ * Q₁ = 1) (h₀₀ : Q₀ᴴ * Q₀ = 1)
    (h₁₀ : Q₁ᴴ * Q₀ = 0) (h₀₁ : Q₀ᴴ * Q₁ = 0)
    (S₁₁ : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin d) ℂ)
    (D₂₁ : Matrix (Fin d) (Fin r) ℂ) (S₀₀ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁ C D₂₁ S₀₀ *
      (Matrix.fromCols Q₁ Q₀)ᴴ).trace = S₁₁.trace + S₀₀.trace := by
  have hct : (Matrix.fromCols Q₁ Q₀)ᴴ = Matrix.fromRows Q₁ᴴ Q₀ᴴ := by
    have h := congrArg Matrix.conjTranspose
      (Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose Q₁ᴴ Q₀ᴴ)
    simpa [Matrix.conjTranspose_conjTranspose] using h.symm
  have hQQ₁ : (Matrix.fromCols Q₁ Q₀)ᴴ * Matrix.fromCols Q₁ Q₀ = 1 := by
    rw [hct, Matrix.fromRows_mul_fromCols, h₁₁, h₁₀, h₀₁, h₀₀, Matrix.fromBlocks_one]
  rw [Matrix.trace_mul_cycle, hQQ₁, Matrix.one_mul]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Sylvester determinant identity for conjugate-transposed factors:
`det (1 + X * Yᴴ) = det (1 + Yᴴ * X)`. -/
theorem det_one_add_mul_conjTranspose_comm {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    (1 + X * Yᴴ).det = (1 + Yᴴ * X).det :=
  Matrix.det_one_add_mul_comm X Yᴴ

/-! ### Part 2: Log-Determinant Concavity, Rate Continuity, and Inverse-Trace Convexity -/

private theorem convex_setOf_posDef (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} := by
  intro A hA B hB a b ha hb hab
  change (a • A + b • B).PosDef
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hB
  · exact (hA.smul ha_pos).add_posSemidef (hB.posSemidef.smul hb)

private theorem posSemidef_real_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : ((c : ℝ) • A).PosSemidef :=
  hA.smul hc

/-- Concavity of `A ↦ Real.log (RCLike.re A.det)` on the cone of positive definite Hermitian
matrices. -/
theorem concaveOn_re_log_det_posDef (n : ℕ) :
    ConcaveOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef}
      (fun A ↦ Real.log (RCLike.re A.det)) := by
  refine ⟨convex_setOf_posDef n, fun A hA B hB a b ha hb hab ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim A 1, Subsingleton.elim B 1]
  · let φ : Matrix (Fin n) (Fin n) ℂ → ℝ := fun M ↦ RCLike.re M.det ^ (1 / (n : ℝ))
    have hA_det_pos : 0 < RCLike.re A.det := Complex.det_re_pos_of_posDef hA
    have hB_det_pos : 0 < RCLike.re B.det := Complex.det_re_pos_of_posDef hB
    have hC_det_pos : 0 < RCLike.re (a • A + b • B).det :=
      Complex.det_re_pos_of_posDef (convex_setOf_posDef n hA hB ha hb hab)
    have hφA_pos : 0 < φ A := Real.rpow_pos_of_pos hA_det_pos _
    have hφB_pos : 0 < φ B := Real.rpow_pos_of_pos hB_det_pos _
    have hφ_conc : a * φ A + b * φ B ≤ φ (a • A + b • B) :=
      (Complex.concaveOn_rpow_det_re n).2 hA.posSemidef hB.posSemidef ha hb hab
    have hcomb_pos : 0 < a * φ A + b * φ B := by
      rcases eq_or_lt_of_le ha with rfl | _
      · rw [zero_add] at hab; subst hab; simpa using hφB_pos
      · positivity
    have hlog_conc : a * Real.log (φ A) + b * Real.log (φ B) ≤ Real.log (a * φ A + b * φ B) :=
      strictConcaveOn_log_Ioi.concaveOn.2 hφA_pos hφB_pos ha hb hab
    have hlog_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ, 0 < RCLike.re M.det →
        (n : ℝ) * Real.log (φ M) = Real.log (RCLike.re M.det) := fun M hM ↦ by
      simp only [φ, Real.log_rpow hM]
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (hlog_conc.trans (Real.log_le_log hcomb_pos hφ_conc)) (Nat.cast_nonneg n)
    rw [mul_add, ← mul_assoc, mul_comm (n : ℝ) a, mul_assoc, ← mul_assoc (n : ℝ) b,
      mul_comm (n : ℝ) b, mul_assoc, hlog_eq A hA_det_pos, hlog_eq B hB_det_pos,
      hlog_eq (a • A + b • B) hC_det_pos] at hmul
    exact hmul

/-- Concavity of the achievable rate `S ↦ achievableRate σ_ID_sq H_ID S` on the positive
semidefinite cone. -/
theorem concaveOn_achievableRate {M N_ID : ℕ} {σ_ID_sq : ℝ} (hσ : 0 < σ_ID_sq)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) :
    ConcaveOn ℝ {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}
      (achievableRate σ_ID_sq H_ID) := by
  have hconv_psd : Convex ℝ {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef} :=
    fun S₁ hS₁ S₂ hS₂ a b ha hb _ ↦ (hS₁.smul ha).add (hS₂.smul hb)
  refine ⟨hconv_psd, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  let T : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin N_ID) (Fin N_ID) ℂ :=
    fun S ↦ 1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)
  have hT_pd : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → (T S).PosDef := fun S hS ↦ by
    have hQ : (((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).PosSemidef := by
      change ((1 / σ_ID_sq : ℝ) • (H_ID * S * H_IDᴴ)).PosSemidef
      exact (hS.mul_mul_conjTranspose_same H_ID).smul (one_div_nonneg.mpr hσ.le)
    exact Matrix.PosDef.one.add_posSemidef hQ
  have hT_aff : T (a • S₁ + b • S₂) = a • T S₁ + b • T S₂ := by
    have h1 : (a : ℝ) • (1 : Matrix (Fin N_ID) (Fin N_ID) ℂ) +
        (b : ℝ) • (1 : Matrix (Fin N_ID) (Fin N_ID) ℂ) = 1 := by
      rw [← add_smul, hab, one_smul]
    simp only [T, smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm ((1 / σ_ID_sq : ℝ) : ℂ) a, smul_comm ((1 / σ_ID_sq : ℝ) : ℂ) b]
    conv_lhs => rw [← h1]
    abel
  have hconc_log := (concaveOn_re_log_det_posDef N_ID).2 (hT_pd S₁ hS₁) (hT_pd S₂ hS₂) ha hb hab
  rw [← hT_aff] at hconc_log
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [achievableRate_apply, Real.logb, smul_eq_mul]
  have hdiv := div_le_div_of_nonneg_right hconc_log hlog2.le
  rw [smul_eq_mul, smul_eq_mul] at hdiv
  linarith [show a * (Real.log (RCLike.re (T S₁).det) / Real.log 2) +
      b * (Real.log (RCLike.re (T S₂).det) / Real.log 2) =
      (a * Real.log (RCLike.re (T S₁).det) + b * Real.log (RCLike.re (T S₂).det)) /
        Real.log 2 by ring]

/-- Continuity of `S ↦ achievableRate σ_ID_sq H_ID S` on the positive semidefinite cone. -/
theorem continuousOn_achievableRate {M N_ID : ℕ} {σ_ID_sq : ℝ} (hσ : 0 < σ_ID_sq)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) :
    ContinuousOn (achievableRate σ_ID_sq H_ID)
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef} := by
  let g : Matrix (Fin M) (Fin M) ℂ → ℝ :=
    fun S ↦ RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det
  have hg_cont : Continuous g := by
    have hmat : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦
        1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
      fun_prop
    exact Complex.continuous_re.comp hmat.matrix_det
  have hlog : ContinuousOn (fun S ↦ Real.log (g S) / Real.log 2)
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef} := by
    refine ContinuousOn.div_const (fun S hS ↦ ?_) (Real.log 2)
    have hQ : (((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).PosSemidef := by
      change ((1 / σ_ID_sq : ℝ) • (H_ID * S * H_IDᴴ)).PosSemidef
      exact (hS.mul_mul_conjTranspose_same H_ID).smul (one_div_nonneg.mpr hσ.le)
    have hge : 1 ≤ g S := one_le_re_det_one_add_of_posSemidef hQ
    exact (Real.continuousAt_log (by linarith)).comp hg_cont.continuousAt |>.continuousWithinAt
  have hfun : (fun S ↦ Real.log (g S) / Real.log 2) = achievableRate σ_ID_sq H_ID := by
    ext S; simp [Real.logb, g]
  rwa [← hfun]

/-- Convexity of `A ↦ RCLike.re A⁻¹.trace` on the cone of positive definite Hermitian
matrices. -/
theorem convexOn_re_trace_inv_posDef (n : ℕ) :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} (fun A ↦ RCLike.re A⁻¹.trace) := by
  have h := Matrix.convexOn_invTrace (n := n)
  have heq : (Matrix.invTrace : Matrix (Fin n) (Fin n) ℂ → ℝ) = fun A ↦ RCLike.re A⁻¹.trace := by
    ext A; simp [Matrix.invTrace_def]
  rwa [← heq]

/-- Convexity of the extended-target CRB metric `extendedTargetCRB N_S σ_S_sq L` on the positive
definite cone when `0 ≤ σ_S_sq`. -/
theorem convexOn_extendedTargetCRB {M : ℕ} (N_S : ℕ) {σ_S_sq : ℝ} (hσ : 0 ≤ σ_S_sq) (L : ℕ) :
    ConvexOn ℝ {S : Matrix (Fin M) (Fin M) ℂ | S.PosDef} (extendedTargetCRB N_S σ_S_sq L) := by
  have hc : 0 ≤ σ_S_sq * (N_S : ℝ) / (L : ℝ) :=
    div_nonneg (mul_nonneg hσ (Nat.cast_nonneg N_S)) (Nat.cast_nonneg L)
  have h := (convexOn_re_trace_inv_posDef M).smul hc
  have heq : (fun S : Matrix (Fin M) (Fin M) ℂ ↦
      (σ_S_sq * (N_S : ℝ) / (L : ℝ)) • RCLike.re S⁻¹.trace) =
      extendedTargetCRB N_S σ_S_sq L := by
    ext S; simp
  rwa [← heq]

/-! ### Part 3: Hadamard Equality, Matrix Waterfilling, and R-max Optimality -/

/-- Equality case of Hadamard's inequality for complex positive definite matrices: if `A` is
positive definite and `Re(det A) = ∏ i, Re(A i i)`, then `A` is diagonal. -/
theorem eq_diagonal_of_posDef_of_re_det_eq_prod_re_diag :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}, A.PosDef →
      RCLike.re A.det = (∏ i : Fin n, RCLike.re (A i i)) →
      ∀ i j : Fin n, i ≠ j → A i j = 0
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | n + 1, A, hA, heq, i, j, hij => by
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := A.submatrix e e
    have hB_pd : B.PosDef := hA.submatrix e.injective
    have hB_eq : RCLike.re B.det = ∏ x : Fin n ⊕ Fin 1, RCLike.re (B x x) := by
      rw [Matrix.det_submatrix_equiv_self e A]
      simpa only [B, Matrix.submatrix_apply, Equiv.prod_comp e (fun k ↦ RCLike.re (A k k))]
        using heq
    let A₁₁ : Matrix (Fin n) (Fin n) ℂ := B.toBlocks₁₁
    let v : Matrix (Fin n) (Fin 1) ℂ := B.toBlocks₁₂
    let d : Matrix (Fin 1) (Fin 1) ℂ := B.toBlocks₂₂
    have hB_blocks : B = Matrix.fromBlocks A₁₁ v vᴴ d := by
      have h21 : B.toBlocks₂₁ = vᴴ := by
        ext a b
        have h := congrFun (congrFun hB_pd.isHermitian.eq (Sum.inr a)) (Sum.inl b)
        simpa [Matrix.toBlocks₂₁, v, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply] using h.symm
      rw [← h21]
      exact (Matrix.fromBlocks_toBlocks B).symm
    have hA₁₁_pd : A₁₁.PosDef := hB_pd.submatrix Sum.inl_injective
    have hd_pd : d.PosDef := hB_pd.submatrix Sum.inr_injective
    have hA₁₁_det_pos : 0 < RCLike.re A₁₁.det := Complex.det_re_pos_of_posDef hA₁₁_pd
    have hd_pos : 0 < RCLike.re (d 0 0) := by
      simpa [Matrix.det_fin_one] using Complex.det_re_pos_of_posDef hd_pd
    have hA₁₁_im : A₁₁.det.im = 0 := Complex.det_im_eq_zero_of_isHermitian hA₁₁_pd.isHermitian
    have hA₁₁_inv_pd : A₁₁⁻¹.PosDef := hA₁₁_pd.inv
    have hquad_psd : (vᴴ * A₁₁⁻¹ * v).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using
        hA₁₁_inv_pd.posSemidef.mul_mul_conjTranspose_same vᴴ
    have hquad_nonneg : 0 ≤ RCLike.re ((vᴴ * A₁₁⁻¹ * v) 0 0) :=
      (Complex.le_def.mp (hquad_psd.diag_nonneg (i := (0 : Fin 1)))).1
    have hA₁₁_unit : IsUnit A₁₁.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0] at hA₁₁_det_pos; simp at hA₁₁_det_pos
    let _ : Invertible A₁₁ := Matrix.invertibleOfIsUnitDet A₁₁ hA₁₁_unit
    have hdet_schur : B.det = A₁₁.det * (d 0 0 - (vᴴ * A₁₁⁻¹ * v) 0 0) := by
      conv_lhs => rw [hB_blocks, Matrix.det_fromBlocks₁₁]
      rw [Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_assoc]
    have hdet_re : RCLike.re B.det =
        RCLike.re A₁₁.det * (RCLike.re (d 0 0) - RCLike.re ((vᴴ * A₁₁⁻¹ * v) 0 0)) := by
      rw [hdet_schur]
      change (A₁₁.det * (d 0 0 - (vᴴ * A₁₁⁻¹ * v) 0 0)).re = _
      rw [Complex.mul_re, hA₁₁_im, zero_mul, sub_zero]
      simp [RCLike.re_to_complex]
    have hprod_split : ∏ x : Fin n ⊕ Fin 1, RCLike.re (B x x) =
        (∏ k : Fin n, RCLike.re (A₁₁ k k)) * RCLike.re (d 0 0) := by
      rw [Fintype.prod_sum_type]; simp [A₁₁, d, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    have hhad : RCLike.re A₁₁.det ≤ ∏ k : Fin n, RCLike.re (A₁₁ k k) :=
      hA₁₁_pd.posSemidef.re_det_le_prod_re_diag
    have hstep1 : RCLike.re B.det ≤ RCLike.re A₁₁.det * RCLike.re (d 0 0) := by
      rw [hdet_re]; nlinarith
    have hstep2 : RCLike.re A₁₁.det * RCLike.re (d 0 0) ≤
        (∏ k : Fin n, RCLike.re (A₁₁ k k)) * RCLike.re (d 0 0) :=
      mul_le_mul_of_nonneg_right hhad hd_pos.le
    have hA₁₁_eq : RCLike.re A₁₁.det = ∏ k : Fin n, RCLike.re (A₁₁ k k) :=
      mul_right_cancel₀ hd_pos.ne' (by linarith [hB_eq, hprod_split, hstep1, hstep2])
    have hquad_zero : RCLike.re ((vᴴ * A₁₁⁻¹ * v) 0 0) = 0 :=
      (mul_eq_zero.mp (by linarith [hB_eq, hprod_split, hstep1, hstep2, hdet_re])).resolve_left
        hA₁₁_det_pos.ne'
    have hv_zero : ∀ k : Fin n, v k 0 = 0 := by
      let u : Fin n → ℂ := fun k ↦ v k 0
      have hre_dot : RCLike.re (star u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) = 0 := by
        have hcalc : (vᴴ * A₁₁⁻¹ * v) 0 0 = star u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, u, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [← hcalc]; exact hquad_zero
      by_contra hne; push Not at hne; obtain ⟨k₀, hk₀⟩ := hne
      linarith [hA₁₁_inv_pd.re_dotProduct_pos (fun h0 : u = 0 ↦ hk₀ (congrFun h0 k₀))]
    have hB_diag : ∀ x y : Fin n ⊕ Fin 1, x ≠ y → B x y = 0 := by
      intro x y hxy
      rcases x with a | a <;> rcases y with b | b
      · simpa [A₁₁, Matrix.toBlocks₁₁] using
          eq_diagonal_of_posDef_of_re_det_eq_prod_re_diag hA₁₁_pd hA₁₁_eq a b
            (fun h ↦ hxy (congrArg Sum.inl h))
      · rw [Fin.eq_zero b]; exact hv_zero a
      · have hba : B (Sum.inl b) (Sum.inr a) = 0 := by
          rw [Fin.eq_zero a]; exact hv_zero b
        have hsym := congrFun (congrFun hB_pd.isHermitian.eq (Sum.inr a)) (Sum.inl b)
        simpa [Matrix.conjTranspose_apply, hba] using hsym.symm
      · exact False.elim (hxy (congrArg Sum.inr (Subsingleton.elim a b)))
    simpa [B] using hB_diag (e.symm i) (e.symm j) (fun h ↦ hij (e.symm.injective h))

private lemma waterfilling_1d_strict_bound {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    let pStar := max 0 (1 / Real.log 2 - 1 / c)
    Real.logb 2 (1 + c * x) - x ≤ Real.logb 2 (1 + c * pStar) - pStar ∧
      (x ≠ pStar → Real.logb 2 (1 + c * x) - x < Real.logb 2 (1 + c * pStar) - pStar) := by
  intro pStar
  have hpStar : 0 ≤ pStar := le_max_left _ _
  have ha : 0 < 1 + c * x := by positivity
  have hb : 0 < 1 + c * pStar := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hslope_le : (c / (Real.log 2 * (1 + c * pStar))) * (x - pStar) ≤ x - pStar := by
    rcases le_total (1 / Real.log 2 - 1 / c) 0 with hle | hge
    · have hp0 : pStar = 0 := max_eq_left hle
      have hcle : c ≤ Real.log 2 := (one_div_le_one_div hlog2 hc).mp (by linarith)
      have hcoeff : c / (Real.log 2 * (1 + c * pStar)) ≤ 1 := by
        rw [hp0, mul_zero, add_zero, mul_one]; exact (div_le_one hlog2).mpr hcle
      simpa using mul_le_mul_of_nonneg_right hcoeff (by linarith : 0 ≤ x - pStar)
    · have hb_eq : Real.log 2 * (1 + c * pStar) = c := by
        dsimp only [pStar]
        rw [max_eq_right hge]; field_simp [hlog2.ne', hc.ne']; ring
      rw [hb_eq, div_self hc.ne', one_mul]
  have hlog_sub_eq : Real.log (1 + c * x) - Real.log (1 + c * pStar) =
      Real.log ((1 + c * x) / (1 + c * pStar)) := (Real.log_div ha.ne' hb.ne').symm
  have hfrac_eq : (1 + c * x) / (1 + c * pStar) - 1 = c * (x - pStar) / (1 + c * pStar) := by
    field_simp [hb.ne']; ring
  have hlog_le : Real.logb 2 (1 + c * x) - Real.logb 2 (1 + c * pStar) ≤
      (c / (Real.log 2 * (1 + c * pStar))) * (x - pStar) := by
    rw [Real.logb, Real.logb, ← sub_div, hlog_sub_eq]
    have h1 := div_le_div_of_nonneg_right
      ((Real.log_le_sub_one_of_pos (div_pos ha hb)).trans_eq hfrac_eq) hlog2.le
    exact h1.trans_eq (by field_simp [hlog2.ne', hb.ne'])
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hab_ne : (1 + c * x) / (1 + c * pStar) ≠ 1 := fun heq ↦
    hne (mul_left_cancel₀ hc.ne' (by linarith [(div_eq_one_iff_eq hb.ne').mp heq]))
  have hlog_lt : Real.logb 2 (1 + c * x) - Real.logb 2 (1 + c * pStar) <
      (c / (Real.log 2 * (1 + c * pStar))) * (x - pStar) := by
    rw [Real.logb, Real.logb, ← sub_div, hlog_sub_eq]
    have h1 := div_lt_div_of_pos_right
      ((Real.log_lt_sub_one_of_pos (div_pos ha hb) hab_ne).trans_eq hfrac_eq) hlog2
    exact h1.trans_eq (by field_simp [hlog2.ne', hb.ne'])
  linarith

/-- Unconstrained matrix waterfilling optimality and uniqueness (core of Proposition 1):
maximizes `log₂ det(I + σ_ID⁻² diag(g) S) - tr(S)` over `S succeq 0`, with unique optimizer
`diag(max(0, 1 / ln 2 - σ_ID² / g_k))`. -/
theorem waterfilling_unconstrained_opt_and_unique {r_tilde : ℕ}
    {g : Fin r_tilde → ℝ} (hg : ∀ k, 0 < g k) {σ_ID_sq : ℝ} (hσ : 0 < σ_ID_sq) :
    let p_tilde : Fin r_tilde → ℝ := fun k ↦ max 0 (1 / Real.log 2 - σ_ID_sq / g k)
    let S_star : Matrix (Fin r_tilde) (Fin r_tilde) ℂ :=
      Matrix.diagonal (fun k ↦ (p_tilde k : ℂ))
    S_star.PosSemidef ∧
    Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) •
      (Matrix.diagonal (fun k ↦ (g k : ℂ)) * S_star)).det) - RCLike.re S_star.trace =
      ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) ∧
    ∀ S : Matrix (Fin r_tilde) (Fin r_tilde) ℂ, S.PosSemidef →
      Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) •
        (Matrix.diagonal (fun k ↦ (g k : ℂ)) * S)).det) - RCLike.re S.trace ≤
        ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) ∧
      (Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) •
        (Matrix.diagonal (fun k ↦ (g k : ℂ)) * S)).det) - RCLike.re S.trace =
        ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) →
        S = S_star) := by
  intro p_tilde S_star
  let D_g : Matrix (Fin r_tilde) (Fin r_tilde) ℂ := Matrix.diagonal (fun k ↦ (g k : ℂ))
  let D_s : Matrix (Fin r_tilde) (Fin r_tilde) ℂ :=
    Matrix.diagonal (fun k ↦ ((Real.sqrt (g k / σ_ID_sq) : ℝ) : ℂ))
  have hDs_herm : D_sᴴ = D_s := by
    ext i j; by_cases hij : i = j <;> simp [D_s, hij, Ne.symm]
  have hDs_sq : D_s * D_s = ((1 / σ_ID_sq : ℝ) : ℂ) • D_g := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D_g, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos (hg i) hσ).le]
      push_cast; ring
    · simp [D_g, hij]
  have hdet_eq : ∀ S : Matrix (Fin r_tilde) (Fin r_tilde) ℂ,
      (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S)).det = (1 + D_s * S * D_s).det := fun S ↦ by
    calc
      (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S)).det
        = (1 + D_s * (D_s * S)).det := by
          rw [← smul_mul_assoc, ← hDs_sq, Matrix.mul_assoc]
      _ = (1 + (D_s * S) * D_s).det := Matrix.det_one_add_mul_comm D_s (D_s * S)
  have hM_pd : ∀ {S : Matrix (Fin r_tilde) (Fin r_tilde) ℂ}, S.PosSemidef →
      (1 + D_s * S * D_s).PosDef := fun {S} hS ↦ by
    have hpsd : (D_s * S * D_s).PosSemidef := by
      simpa only [hDs_herm] using hS.mul_mul_conjTranspose_same D_s
    exact Matrix.PosDef.one.add_posSemidef hpsd
  have hdiag_S : ∀ {S : Matrix (Fin r_tilde) (Fin r_tilde) ℂ}, S.PosSemidef →
      ∀ k : Fin r_tilde, 0 ≤ RCLike.re (S k k) ∧ (S k k).im = 0 := fun hS k ↦
    ⟨(Complex.le_def.mp (hS.diag_nonneg (i := k))).1,
      (Complex.le_def.mp (hS.diag_nonneg (i := k))).2.symm⟩
  have hM_diag : ∀ {S : Matrix (Fin r_tilde) (Fin r_tilde) ℂ}, S.PosSemidef →
      ∀ k : Fin r_tilde, RCLike.re ((1 + D_s * S * D_s) k k) =
        1 + (g k / σ_ID_sq) * RCLike.re (S k k) := fun {S} hS k ↦ by
    have hS_im : (S k k).im = 0 := (hdiag_S hS k).2
    have hsq : Real.sqrt (g k / σ_ID_sq) * Real.sqrt (g k / σ_ID_sq) = g k / σ_ID_sq :=
      Real.mul_self_sqrt (div_pos (hg k) hσ).le
    have hentry : (1 + D_s * S * D_s) k k = 1 + ((g k / σ_ID_sq : ℝ) : ℂ) * S k k := by
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [mul_right_comm, ← Complex.ofReal_mul, hsq]
    rw [hentry]
    change (1 + ((g k / σ_ID_sq : ℝ) : ℂ) * S k k).re = _
    simp [Complex.mul_re, hS_im, RCLike.re_to_complex]
  have hS_star_psd : S_star.PosSemidef := posSemidef_diagonal_ofReal fun k ↦ le_max_left _ _
  have hS_star_val :
      Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S_star)).det) -
        RCLike.re S_star.trace =
        ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) := by
    have hmat : 1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S_star) =
        Matrix.diagonal (fun k ↦ ((1 + (g k / σ_ID_sq) * p_tilde k : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D_g, S_star]; ring
      · simp [D_g, S_star, hij]
    have hdet_star : RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S_star)).det =
        ∏ k : Fin r_tilde, (1 + (g k / σ_ID_sq) * p_tilde k) := by
      rw [hmat, Matrix.det_diagonal]
      simp only [RCLike.re_to_complex, ← Complex.ofReal_prod, Complex.ofReal_re]
    have htr_star : RCLike.re S_star.trace = ∑ k : Fin r_tilde, p_tilde k := by
      rw [Matrix.trace_diagonal]; simp [← Complex.ofReal_sum]
    rw [hdet_star, logb_two_prod_eq_sum fun k ↦ add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_pos (hg k) hσ).le (le_max_left _ _)), htr_star, Finset.sum_sub_distrib]
  refine ⟨hS_star_psd, hS_star_val, fun S hS ↦ ?_⟩
  have hM := hM_pd hS
  have hhad : RCLike.re (1 + D_s * S * D_s).det ≤
      ∏ k : Fin r_tilde, (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) := by
    simpa only [hM_diag hS] using hM.posSemidef.re_det_le_prod_re_diag
  have hdet_pos : 0 < RCLike.re (1 + D_s * S * D_s).det := Complex.det_re_pos_of_posDef hM
  have hfactor_pos : ∀ k : Fin r_tilde, 0 < 1 + (g k / σ_ID_sq) * RCLike.re (S k k) := fun k ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_pos (hg k) hσ).le (hdiag_S hS k).1)
  have hlog_had : Real.logb 2 (RCLike.re (1 + D_s * S * D_s).det) ≤
      ∑ k : Fin r_tilde, Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) := by
    rw [← logb_two_prod_eq_sum hfactor_pos]
    exact Real.logb_le_logb_of_le one_lt_two hdet_pos hhad
  have htr_eq : RCLike.re S.trace = ∑ k : Fin r_tilde, RCLike.re (S k k) := by
    simp [Matrix.trace, Matrix.diag]
  have h1d_pt : ∀ k : Fin r_tilde,
      Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) - RCLike.re (S k k) ≤
        Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k := fun k ↦ by
    simpa only [one_div_div] using
      (waterfilling_1d_strict_bound (div_pos (hg k) hσ) (hdiag_S hS k).1).1
  have h1d_sum : ∑ k : Fin r_tilde,
      (Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) - RCLike.re (S k k)) ≤
      ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) :=
    Finset.sum_le_sum fun k _ ↦ h1d_pt k
  have hsum_split : ∑ k : Fin r_tilde,
      (Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) - RCLike.re (S k k)) =
      (∑ k : Fin r_tilde, Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k))) -
        ∑ k : Fin r_tilde, RCLike.re (S k k) := Finset.sum_sub_distrib _ _
  have hbound : Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S)).det) -
      RCLike.re S.trace ≤
      ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) := by
    rw [hdet_eq S, htr_eq]; linarith
  refine ⟨hbound, fun heq ↦ ?_⟩
  rw [hdet_eq S, htr_eq] at heq
  have heq_had : Real.logb 2 (RCLike.re (1 + D_s * S * D_s).det) =
      ∑ k : Fin r_tilde, Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) := by linarith
  have heq_1d : ∑ k : Fin r_tilde,
      (Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) - RCLike.re (S k k)) =
      ∑ k : Fin r_tilde, (Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k) := by linarith
  have hdiag_eq : ∀ k : Fin r_tilde, RCLike.re (S k k) = p_tilde k := fun k ↦ by
    by_contra hne
    have hne' : RCLike.re (S k k) ≠ max 0 (1 / Real.log 2 - 1 / (g k / σ_ID_sq)) := by
      simpa only [one_div_div] using hne
    have hlt_pt :=
      (waterfilling_1d_strict_bound (div_pos (hg k) hσ) (hdiag_S hS k).1).2 hne'
    have hlt_pt' : Real.logb 2 (1 + (g k / σ_ID_sq) * RCLike.re (S k k)) - RCLike.re (S k k) <
        Real.logb 2 (1 + (g k / σ_ID_sq) * p_tilde k) - p_tilde k := by
      simpa only [one_div_div] using hlt_pt
    have hlt := Finset.sum_lt_sum (fun j _ ↦ h1d_pt j) ⟨k, Finset.mem_univ k, hlt_pt'⟩
    linarith
  have hdet_had_eq : RCLike.re (1 + D_s * S * D_s).det =
      ∏ k : Fin r_tilde, RCLike.re ((1 + D_s * S * D_s) k k) := by
    have hprod_eq : Real.logb 2 (RCLike.re (1 + D_s * S * D_s).det) =
        Real.logb 2 (∏ k : Fin r_tilde, RCLike.re ((1 + D_s * S * D_s) k k)) := by
      rw [heq_had, logb_two_prod_eq_sum (fun k ↦ by rw [hM_diag hS k]; exact hfactor_pos k)]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hM_diag hS k]
    have hprod_pos : 0 < ∏ k : Fin r_tilde, RCLike.re ((1 + D_s * S * D_s) k k) :=
      Finset.prod_pos fun k _ ↦ by rw [hM_diag hS k]; exact hfactor_pos k
    exact (Real.strictMonoOn_logb one_lt_two).injOn hdet_pos hprod_pos hprod_eq
  have hM_diag_only := eq_diagonal_of_posDef_of_re_det_eq_prod_re_diag hM hdet_had_eq
  ext i j
  by_cases hij : i = j
  · subst hij; apply Complex.ext
    · simpa [S_star] using hdiag_eq i
    · simp [(hdiag_S hS i).2, S_star]
  · have hM_ij : (1 + D_s * S * D_s) i j = 0 := hM_diag_only i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at hM_ij
    have hs_i : (Real.sqrt (g i / σ_ID_sq) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (hg i) hσ)).ne'
    have hs_j : (Real.sqrt (g j / σ_ID_sq) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (hg j) hσ)).ne'
    have hS_ij : S i j = 0 :=
      ((mul_eq_zero.mp hM_ij).resolve_right hs_j |> mul_eq_zero.mp).resolve_left hs_i
    simp [S_star, hij, hS_ij]

/-- Existence of a Telatar waterfilling optimal covariance matrix `S_ID` for the R-max problem
$\max_{\boldsymbol{S} \succeq \boldsymbol{0}, \mathrm{tr}(\boldsymbol{S}) \le P}
R(\boldsymbol{S})$. -/
theorem exists_telatar_waterfilling_optimal {M N_ID : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) {σ_ID_sq P : ℝ}
    (hσ : 0 < σ_ID_sq) (hP : 0 < P) :
    ∃ S_ID : Matrix (Fin M) (Fin M) ℂ,
      S_ID.PosSemidef ∧ RCLike.re S_ID.trace ≤ P ∧
      ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_ID := by
  obtain ⟨rt, d0, _, U, V, V₀, σ, hσ_sv, hUU, hVV, _, _, _, hsum, hH_svd, _⟩ :=
    exists_matrix_thin_svd H_ID
  rcases Nat.eq_zero_or_pos rt with rfl | hrt
  · refine ⟨0, Matrix.PosSemidef.zero, by simpa using hP.le, fun S _ _ ↦ ?_⟩
    have hH0 : H_ID = 0 := by
      ext i j; rw [hH_svd]; simp [Matrix.mul_apply]
    simp [hH0]
  · have : Nonempty (Fin rt) := Fin.pos_iff_nonempty.mp hrt
    let w : Fin rt → ℝ := fun _ ↦ 1
    let g : Fin rt → ℝ := fun k ↦ (σ k) ^ 2 / σ_ID_sq
    have hw : ∀ k ∈ (Finset.univ : Finset (Fin rt)), 0 < w k := fun _ _ ↦ zero_lt_one
    have hg : ∀ k ∈ (Finset.univ : Finset (Fin rt)), 0 < g k :=
      fun k _ ↦ div_pos (sq_pos_of_pos (hσ_sv k)) hσ
    obtain ⟨lam, ⟨hlam_pos, htot⟩, _⟩ :=
      Optimization.existsUnique_waterLevel Finset.univ_nonempty hw hg hP
    let p_star : Fin rt → ℝ := Optimization.waterfillingAlloc w g lam
    have hmax := Optimization.isMaxOn_waterfillingAlloc_logb hw hg hlam_pos htot
    let D_σ : Matrix (Fin rt) (Fin rt) ℂ := Matrix.diagonal (fun k ↦ (σ k : ℂ))
    let D_s : Matrix (Fin rt) (Fin rt) ℂ :=
      Matrix.diagonal (fun k ↦ ((σ k / Real.sqrt σ_ID_sq : ℝ) : ℂ))
    have hDs_herm : D_sᴴ = D_s := by
      ext i j; by_cases hij : i = j <;> simp [D_s, hij, Ne.symm]
    have hDs_sq : D_s * D_s = ((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * D_σ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hσ.le]
        push_cast; ring
      · simp [hij]
    have hrate_eq : ∀ S : Matrix (Fin M) (Fin M) ℂ,
        achievableRate σ_ID_sq H_ID S =
          Real.logb 2 (RCLike.re (1 + D_s * (Vᴴ * S * V) * D_s).det) := fun S ↦ by
      have h1 : 1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) =
          1 + U * (((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)) * Uᴴ := by
        conv_lhs => rw [hH_svd]
        have hD_ct : (Matrix.diagonal (fun k ↦ (σ k : ℂ)))ᴴ =
            Matrix.diagonal (fun k ↦ (σ k : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_ct,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rfl
      have hdet1 : (1 + U * (((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)) * Uᴴ).det =
          (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)).det := by
        calc
          (1 + U * (((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)) * Uᴴ).det
            = (1 + U * ((((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)) * Uᴴ)).det := by
              simp only [Matrix.mul_assoc]
          _ = (1 + (((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)) * (Uᴴ * U)).det := by
              rw [Matrix.det_one_add_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)).det := by
              rw [hUU, Matrix.mul_one]
      have hdet2 : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)).det =
          (1 + D_s * (Vᴴ * S * V) * D_s).det := by
        calc
          (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_σ * (Vᴴ * S * V) * D_σ)).det
            = (1 + D_σ * (((1 / σ_ID_sq : ℝ) : ℂ) • ((Vᴴ * S * V) * D_σ))).det := by
              rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
          _ = (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • ((Vᴴ * S * V) * (D_σ * D_σ))).det := by
              rw [Matrix.det_one_add_mul_comm]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = (1 + (Vᴴ * S * V) * (D_s * D_s)).det := by
              rw [← Matrix.mul_smul, ← hDs_sq]
          _ = (1 + D_s * (Vᴴ * S * V) * D_s).det := by
              rw [← Matrix.mul_assoc (Vᴴ * S * V) D_s D_s,
                Matrix.det_one_add_mul_comm ((Vᴴ * S * V) * D_s) D_s, ← Matrix.mul_assoc]
      rw [achievableRate_def, h1, hdet1, hdet2]
    let S_ID : Matrix (Fin M) (Fin M) ℂ := V * Matrix.diagonal (fun k ↦ (p_star k : ℂ)) * Vᴴ
    have hS_ID_psd : S_ID.PosSemidef :=
      (posSemidef_diagonal_ofReal
        (Optimization.waterfillingAlloc_nonneg w g lam)).mul_mul_conjTranspose_same V
    have hS_ID_tr : RCLike.re S_ID.trace = P := by
      have htr : S_ID.trace = (Matrix.diagonal (fun k ↦ (p_star k : ℂ))).trace := by
        dsimp [S_ID]
        rw [Matrix.trace_mul_comm (V * Matrix.diagonal (fun k ↦ (p_star k : ℂ))) Vᴴ,
          ← Matrix.mul_assoc, hVV, Matrix.one_mul]
      rw [htr, Matrix.trace_diagonal]
      simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
      rw [Optimization.sum_waterfillingAlloc, htot]
    have hS_ID_proj : Vᴴ * S_ID * V = Matrix.diagonal (fun k ↦ (p_star k : ℂ)) := by
      dsimp [S_ID]
      calc
        Vᴴ * (V * Matrix.diagonal (fun k ↦ (p_star k : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal (fun k ↦ (p_star k : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k ↦ (p_star k : ℂ)) := by
            rw [hVV, Matrix.one_mul, Matrix.mul_one]
    have hS_ID_rate : achievableRate σ_ID_sq H_ID S_ID =
        ∑ k : Fin rt, w k * Real.logb 2 (1 + g k * p_star k) := by
      rw [hrate_eq S_ID, hS_ID_proj]
      have hdiag_mat : 1 + D_s * Matrix.diagonal (fun k ↦ (p_star k : ℂ)) * D_s =
          Matrix.diagonal (fun k ↦ ((1 + g k * p_star k : ℝ) : ℂ)) := by
        dsimp [D_s]
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
          rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hσ.le]
          dsimp [g]; push_cast; ring
        · simp [Matrix.add_apply, Matrix.one_apply_ne hij, hij]
      have hdet_star : RCLike.re (1 + D_s * Matrix.diagonal (fun k ↦ (p_star k : ℂ)) * D_s).det =
          ∏ k : Fin rt, (1 + g k * p_star k) := by
        rw [hdiag_mat, Matrix.det_diagonal]
        simp only [RCLike.re_to_complex, ← Complex.ofReal_prod, Complex.ofReal_re]
      rw [hdet_star, logb_two_prod_eq_sum fun k ↦ add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (hg k (Finset.mem_univ k)).le
          (Optimization.waterfillingAlloc_nonneg w g lam k))]
      dsimp only [p_star]; simp only [w, one_mul]
    refine ⟨S_ID, hS_ID_psd, hS_ID_tr.le, fun S hS hTr ↦ ?_⟩
    let S₁ : Matrix (Fin rt) (Fin rt) ℂ := Vᴴ * S * V
    have hS₁_psd : S₁.PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same Vᴴ
    have hS₀_psd : (V₀ᴴ * S * V₀).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same V₀ᴴ
    have htr_split : S.trace = S₁.trace + (V₀ᴴ * S * V₀).trace := by
      have htr1 : S₁.trace = (S * (V * Vᴴ)).trace := by
        dsimp [S₁]; rw [Matrix.trace_mul_comm (Vᴴ * S) V, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (V * Vᴴ) S]
      have htr0 : (V₀ᴴ * S * V₀).trace = (S * (V₀ * V₀ᴴ)).trace := by
        rw [Matrix.trace_mul_comm (V₀ᴴ * S) V₀, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (V₀ * V₀ᴴ) S]
      rw [htr1, htr0, ← Matrix.trace_add, ← Matrix.mul_add, hsum, Matrix.mul_one]
    have hS₀_tr_nonneg : 0 ≤ RCLike.re (V₀ᴴ * S * V₀).trace :=
      (RCLike.nonneg_iff.mp hS₀_psd.trace_nonneg).1
    have hS₁_tr_le : RCLike.re S₁.trace ≤ P := by
      have hre_split : RCLike.re S.trace = RCLike.re S₁.trace + RCLike.re (V₀ᴴ * S * V₀).trace := by
        rw [htr_split, map_add]
      linarith
    let p : Fin rt → ℝ := fun k ↦ RCLike.re (S₁ k k)
    have hp_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin rt)), 0 ≤ p k := fun k _ ↦
      (Complex.le_def.mp (hS₁_psd.diag_nonneg (i := k))).1
    have hp_sum : ∑ k : Fin rt, p k ≤ P := by
      have htr_sum : RCLike.re S₁.trace = ∑ k : Fin rt, p k := by simp [p, Matrix.trace]
      linarith
    have hM_psd : (1 + D_s * S₁ * D_s).PosDef := by
      have h1 : (D_s * S₁ * D_s).PosSemidef := by
        simpa only [hDs_herm] using hS₁_psd.mul_mul_conjTranspose_same D_s
      exact Matrix.PosDef.one.add_posSemidef h1
    have hM_diag : ∀ k : Fin rt, RCLike.re ((1 + D_s * S₁ * D_s) k k) = 1 + g k * p k := fun k ↦ by
      have hentry : (1 + D_s * S₁ * D_s) k k = 1 + ((g k : ℝ) : ℂ) * S₁ k k := by
        rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
        rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hσ.le]
        dsimp [g]; push_cast; ring
      rw [hentry]
      change (1 + ((g k : ℝ) : ℂ) * S₁ k k).re = _
      simp [Complex.mul_re, p, RCLike.re_to_complex]
    have hhad : RCLike.re (1 + D_s * S₁ * D_s).det ≤ ∏ k : Fin rt, (1 + g k * p k) := by
      simpa only [hM_diag] using hM_psd.posSemidef.re_det_le_prod_re_diag
    have hdet_pos : 0 < RCLike.re (1 + D_s * S₁ * D_s).det := Complex.det_re_pos_of_posDef hM_psd
    have hfactor_pos : ∀ k : Fin rt, 0 < 1 + g k * p k := fun k ↦
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (hg k (Finset.mem_univ k)).le (hp_nonneg k (Finset.mem_univ k)))
    have hrate_le : achievableRate σ_ID_sq H_ID S ≤
        ∑ k : Fin rt, w k * Real.logb 2 (1 + g k * p k) := by
      rw [hrate_eq S]
      have h1 := Real.logb_le_logb_of_le one_lt_two hdet_pos hhad
      rw [logb_two_prod_eq_sum hfactor_pos] at h1
      simpa [w] using h1
    have hwf := hmax ⟨hp_nonneg, hp_sum⟩
    change ∑ k : Fin rt, w k * Real.logb 2 (1 + g k * p k) ≤
        ∑ k : Fin rt, w k * Real.logb 2 (1 + g k * p_star k) at hwf
    linarith [hrate_le, hwf, hS_ID_rate]

/-! ### Part 4: Finite-Dimensional Convex Slater Strong Duality Theorem -/

private lemma nonneg_of_forall_add_mul_nonneg {a b : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ a + r * b) : 0 ≤ b := by
  by_contra hb; push Not at hb
  have h1 := h ((|a| + 1) / (-b)) (div_nonneg (by positivity) (by linarith))
  have hmul : ((|a| + 1) / (-b)) * b = -(|a| + 1) := by
    have hb0 : b ≠ 0 := hb.ne
    field_simp [hb0]
  rw [hmul] at h1
  linarith [le_abs_self a]

private lemma ge_zero_of_forall_eps_add {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + ε * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hpos : 0 < b + 1 := by positivity
  let ε : ℝ := (-a / 2) / (b + 1)
  have hε : 0 < ε := div_pos (by linarith) hpos
  have hmul : ε * b ≤ ε * (b + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hcancel : ε * (b + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hpos.ne'
  linarith [h ε hε]

/-- Finite-dimensional convex Slater strong duality theorem with scalar inequality constraints
`g i x ≤ 0` and Hermitian PSD constraint `(G x).toMatrix.PosSemidef`. -/
theorem exists_dual_multipliers_of_slater {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℝ} (hf : ConcaveOn ℝ Ω f)
    {k : ℕ} {g : Fin k → E → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (g i))
    {m : ℕ} {G : E → Matrix.HermFrobenius (Fin m)}
    (hG : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (G (a • x + b • y) - (a • G x + b • G y)).toMatrix.PosSemidef)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hg₀ : ∀ i, g i x₀ < 0) (hG₀ : (G x₀).toMatrix.PosDef)
    {p_star : ℝ}
    (hp : ∀ x ∈ Ω, (∀ i, g i x ≤ 0) → (G x).toMatrix.PosSemidef → f x ≤ p_star) :
    ∃ (y : Fin k → ℝ) (Z : Matrix.HermFrobenius (Fin m)),
      (∀ i, 0 ≤ y i) ∧ Z.toMatrix.PosSemidef ∧
      ∀ x ∈ Ω, f x - ∑ i : Fin k, y i * g i x +
        RCLike.re (Z.toMatrix * (G x).toMatrix).trace ≤ p_star := by
  let H := WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin k) × Matrix.HermFrobenius (Fin m)))
  let pack : ℝ → EuclideanSpace ℝ (Fin k) → Matrix.HermFrobenius (Fin m) → H :=
    fun t u U ↦ WithLp.toLp 2 (t, WithLp.toLp 2 (u, U))
  let W : Set H := {w | ∃ x ∈ Ω, ∃ (t : ℝ) (u : EuclideanSpace ℝ (Fin k))
    (U : Matrix.HermFrobenius (Fin m)), w = pack t u U ∧ p_star - f x < t ∧
      (∀ i, g i x ≤ u i) ∧ (U + G x).toMatrix.PosSemidef}
  have hW_ne : W.Nonempty := by
    refine ⟨pack (p_star - f x₀ + 1) 0 0, x₀, hx₀, p_star - f x₀ + 1, 0, 0, rfl,
      by linarith, fun i ↦ (hg₀ i).le, ?_⟩
    simpa only [zero_add] using hG₀.posSemidef
  have hW_zero : (0 : H) ∉ W := by
    rintro ⟨x, hx, t, u, U, hpack, ht, hu, hU⟩
    have h0 : pack t u U = 0 := hpack.symm
    have ht0 : t = 0 := congrArg (fun z : H ↦ (WithLp.ofLp z).1) h0
    have hu0 : u = 0 := congrArg (fun z : H ↦ (WithLp.ofLp (WithLp.ofLp z).2).1) h0
    have hU0 : U = 0 := congrArg (fun z : H ↦ (WithLp.ofLp (WithLp.ofLp z).2).2) h0
    subst ht0; subst hu0; subst hU0
    linarith [hp x hx (fun i ↦ by simpa using hu i) (by simpa using hU)]
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, hx₁, t₁, u₁, U₁, rfl, ht₁, hu₁, hU₁⟩
      _ ⟨x₂, hx₂, t₂, u₂, U₂, rfl, ht₂, hu₂, hU₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hΩ hx₁ hx₂ ha hb hab, a * t₁ + b * t₂, a • u₁ + b • u₂,
      a • U₁ + b • U₂, rfl, ?_, ?_, ?_⟩
    · have hf_comb : a * f x₁ + b * f x₂ ≤ f (a • x₁ + b • x₂) := hf.2 hx₁ hx₂ ha hb hab
      have hlt : a * (p_star - f x₁) + b * (p_star - f x₂) < a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa using ht₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · rw [add_zero] at hab; subst hab; simpa using ht₁
          · linarith [mul_lt_mul_of_pos_left ht₁ ha_pos, mul_lt_mul_of_pos_left ht₂ hb_pos]
      have hps : a * p_star + b * p_star = p_star := by
        calc a * p_star + b * p_star = (a + b) * p_star := by ring
          _ = p_star := by rw [hab, one_mul]
      linarith
    · intro i
      have hg_comb := (hg i).2 hx₁ hx₂ ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hg_comb
      have hu_i : (a • u₁ + b • u₂) i = a * u₁ i + b * u₂ i := rfl
      rw [hu_i]; nlinarith [hu₁ i, hu₂ i]
    · have hsum_mat : ((a • U₁ + b • U₂) + G (a • x₁ + b • x₂)).toMatrix =
          a • (U₁ + G x₁).toMatrix + b • (U₂ + G x₂).toMatrix +
            (G (a • x₁ + b • x₂) - (a • G x₁ + b • G x₂)).toMatrix := by
        simp only [map_add, map_sub, map_smul, smul_add]; abel
      rw [hsum_mat]
      exact ((hU₁.smul ha).add (hU₂.smul hb)).add (hG x₁ hx₁ x₂ hx₂ a b ha hb hab)
  obtain ⟨v, hv_ne, hv_nonneg⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne hW_zero
  let α : ℝ := (WithLp.ofLp v).1
  let β : EuclideanSpace ℝ (Fin k) := (WithLp.ofLp (WithLp.ofLp v).2).1
  let Z₀ : Matrix.HermFrobenius (Fin m) := (WithLp.ofLp (WithLp.ofLp v).2).2
  have hv_inner : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin k))
      (U : Matrix.HermFrobenius (Fin m)),
      inner ℝ v (pack t u U) = α * t + (∑ i : Fin k, β i * u i) + inner ℝ Z₀ U := by
    intro t u U
    change inner ℝ (pack α β Z₀) (pack t u U) = _
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have hβu : inner ℝ β u = ∑ i : Fin k, β i * u i := by
      simpa [dotProduct, mul_comm] using EuclideanSpace.inner_toLp_toLp (β.ofLp) (u.ofLp)
    simp only [pack, RCLike.inner_apply, conj_trivial]
    rw [hβu]
    ring
  have hα_nonneg : 0 ≤ α := by
    refine nonneg_of_forall_add_mul_nonneg (a := α * (p_star - f x₀ + 1)) fun r hr ↦ ?_
    have h0 := hv_nonneg _ ⟨x₀, hx₀, p_star - f x₀ + 1 + r, 0, 0, rfl, by linarith,
      fun i ↦ (hg₀ i).le, by simpa only [zero_add] using hG₀.posSemidef⟩
    rw [hv_inner] at h0
    have hz : ∀ x : Fin k, ((0 : EuclideanSpace ℝ (Fin k)) x) = 0 := fun _ ↦ rfl
    simp only [hz, mul_zero, Finset.sum_const_zero, inner_zero_right, add_zero] at h0
    linarith
  have hβ_nonneg : ∀ i : Fin k, 0 ≤ β i := fun i ↦ by
    refine nonneg_of_forall_add_mul_nonneg (a := α * (p_star - f x₀ + 1)) fun r hr ↦ ?_
    let u : EuclideanSpace ℝ (Fin k) := r • EuclideanSpace.single i 1
    have hu_ge : ∀ j, g j x₀ ≤ u j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [u]; linarith [hg₀ j]
      · simp [u, hj, (hg₀ j).le]
    have h0 := hv_nonneg _ ⟨x₀, hx₀, p_star - f x₀ + 1, u, 0, rfl, by linarith, hu_ge,
      by simpa only [zero_add] using hG₀.posSemidef⟩
    rw [hv_inner] at h0
    have hsum_u : ∑ j : Fin k, β j * u j = r * β i := by
      have hsingle : ∀ j : Fin k, β j * u j = if j = i then r * β i else 0 := fun j ↦ by
        by_cases hj : j = i <;> simp [u, hj, mul_comm]
      simp [hsingle]
    rwa [hsum_u, inner_zero_right, add_zero] at h0
  have hZ₀_psd : Z₀.toMatrix.PosSemidef := by
    rw [← ProperCone.mem_hermPsdCone_iff, ← ProperCone.innerDual_hermPsdCone (Fin m),
      ProperCone.mem_innerDual]
    intro P hP
    rw [real_inner_comm]
    refine nonneg_of_forall_add_mul_nonneg (a := α * (p_star - f x₀ + 1)) fun r hr ↦ ?_
    have hPG_psd : (r • P + G x₀).toMatrix.PosSemidef := by
      rw [map_add, map_smul]
      exact ((ProperCone.mem_hermPsdCone_iff.mp hP).smul hr).add hG₀.posSemidef
    have h0 := hv_nonneg _ ⟨x₀, hx₀, p_star - f x₀ + 1, 0, r • P, rfl, by linarith,
      fun i ↦ (hg₀ i).le, hPG_psd⟩
    rw [hv_inner] at h0; simpa [inner_smul_right] using h0
  have hmain_ge : ∀ x ∈ Ω,
      0 ≤ α * (p_star - f x) + (∑ i : Fin k, β i * g i x) - inner ℝ Z₀ (G x) := fun x hx ↦ by
    refine ge_zero_of_forall_eps_add hα_nonneg fun ε hε ↦ ?_
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i ↦ g i x)
    have h0 := hv_nonneg _ ⟨x, hx, p_star - f x + ε, u, -G x, rfl, by linarith,
      fun _ ↦ le_rfl, by simp [Matrix.PosSemidef.zero]⟩
    rw [hv_inner] at h0
    simp only [u, inner_neg_right] at h0
    linarith
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
    · exfalso
      have hx₀_ineq := hmain_ge x₀ hx₀
      rw [← hα0, zero_mul, zero_add] at hx₀_ineq
      have hβ_sum_nonpos : ∑ i : Fin k, β i * g i x₀ ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg i) (hg₀ i).le
      have hZG_nonneg : 0 ≤ inner ℝ Z₀ (G x₀) := ProperCone.inner_nonneg_of_mem_hermPsdCone
        (ProperCone.mem_hermPsdCone_iff.mpr hZ₀_psd)
        (ProperCone.mem_hermPsdCone_iff.mpr hG₀.posSemidef)
      have hβ_zero : β = 0 := by
        ext i
        have hle : ∑ j : Fin k, β j * g j x₀ ≤ β i * g i x₀ := by
          have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ β j * g j x₀)
            (Finset.mem_univ i)).symm
          have herase : ∑ j ∈ Finset.univ.erase i, β j * g j x₀ ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg j) (hg₀ j).le
          linarith
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg i) (hg₀ i).le
        exact (mul_eq_zero.mp (by linarith : β i * g i x₀ = 0)).resolve_right (hg₀ i).ne
      have hZ₀_zero : Z₀ = 0 := by
        by_contra hZ_ne
        have hG₀_int : G x₀ ∈ interior (ProperCone.hermPsdCone (Fin m) :
            Set (Matrix.HermFrobenius (Fin m))) :=
          ProperCone.mem_interior_hermPsdCone_iff.mpr hG₀
        rw [ProperCone.mem_interior_iff_forall_innerDual_pos, ProperCone.innerDual_hermPsdCone]
          at hG₀_int
        have hpos := hG₀_int Z₀ (ProperCone.mem_hermPsdCone_iff.mpr hZ₀_psd) hZ_ne
        rw [real_inner_comm] at hpos; linarith
      exact hv_ne (WithLp.ofLp_injective (p := 2) (Prod.ext hα0.symm
        (WithLp.ofLp_injective (p := 2) (Prod.ext hβ_zero hZ₀_zero))))
    · exact hα_pos
  let y : Fin k → ℝ := fun i ↦ β i / α
  let Z : Matrix.HermFrobenius (Fin m) := (1 / α) • Z₀
  refine ⟨y, Z, fun i ↦ div_nonneg (hβ_nonneg i) hα_pos.le,
    by rw [map_smul]; exact hZ₀_psd.smul (one_div_nonneg.mpr hα_pos.le), fun x hx ↦ ?_⟩
  have hineq := div_nonneg (hmain_ge x hx) hα_pos.le
  have h1 : (α * (p_star - f x) + (∑ i : Fin k, β i * g i x) - inner ℝ Z₀ (G x)) / α =
      (p_star - f x) + (∑ i : Fin k, y i * g i x) - inner ℝ Z (G x) := by
    have hsum_y : ∑ i : Fin k, y i * g i x = (∑ i : Fin k, β i * g i x) / α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]; ring
    simp only [Z, inner_smul_left, RCLike.conj_to_real, hsum_y]
    field_simp [hα_pos.ne']
  rw [h1, Matrix.HermFrobenius.inner_eq_re_trace_mul] at hineq
  change 0 ≤ p_star - f x + (∑ i : Fin k, y i * g i x) -
    RCLike.re (Z.toMatrix * (G x).toMatrix).trace at hineq
  linarith

/-- Scalar-only specialization of `exists_dual_multipliers_of_slater` without an LMI constraint. -/
theorem exists_dual_multipliers_scalar_of_slater {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℝ} (hf : ConcaveOn ℝ Ω f)
    {k : ℕ} {g : Fin k → E → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (g i))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hg₀ : ∀ i, g i x₀ < 0)
    {p_star : ℝ} (hp : ∀ x ∈ Ω, (∀ i, g i x ≤ 0) → f x ≤ p_star) :
    ∃ y : Fin k → ℝ, (∀ i, 0 ≤ y i) ∧
      ∀ x ∈ Ω, f x - ∑ i : Fin k, y i * g i x ≤ p_star := by
  let G : E → Matrix.HermFrobenius (Fin 0) := fun _ ↦ 0
  have hG : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (G (a • x + b • y) - (a • G x + b • G y)).toMatrix.PosSemidef := fun _ _ _ _ _ _ _ _ _ ↦ by
    simp [G, Matrix.PosSemidef.zero]
  have hG₀ : (G x₀).toMatrix.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    Matrix.isHermitian_zero fun v hv ↦ False.elim (hv (Subsingleton.elim v 0))
  obtain ⟨y, _, hy, _, hlag⟩ := exists_dual_multipliers_of_slater hΩ hf hg hG hx₀ hg₀ hG₀
    (fun x hx hgx _ ↦ hp x hx hgx)
  exact ⟨y, hy, fun x hx ↦ by simpa [G] using hlag x hx⟩

end Papers.arxiv_2211_10605
