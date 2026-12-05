module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2208_12930.Compatibility

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

/-!
# Block Matrix Identities, Schur Jacobian, and Prior Factorization

Formalizes the Section 3 algebraic decompositions, Schur-complement Jacobian, and exact prior
factorization $\pi(\theta_j, \theta_{-j}) = \pi(\theta_j)\,\pi(\theta_{-j})$ (Eq. 5–7, L123–140)
establishing that the conjugate Normal--Inverse-Wishart prior satisfies the Hughes et al. (2014)
non-informative margins condition (`HasNonInformativeMargins`) for every variable $j$.

## Main declarations

* `Papers.«arxiv-2208.12930».det_eq_schurScalar_mul_det_blockSubmatrix`: Schur determinant
  factorization $|\Sigma| = \sigma_j \, |\Sigma_{-j}|$.
* `Papers.«arxiv-2208.12930».trace_mul_inv_block_decomp`: exact block trace decomposition
  $\mathrm{tr}(\Lambda \Sigma^{-1}) = \mathrm{tr}(\Lambda_{-j}\Sigma_{-j}^{-1}) +
  \lambda_j \sigma_j^{-1} + \sigma_j^{-1}\langle \beta_j - \beta_{0j},
  \Lambda_{-j}(\beta_j - \beta_{0j})\rangle$.
* `Papers.«arxiv-2208.12930».gaussianQuadForm_block_decomp`: exact block quadratic-form
  decomposition $\langle \mu - \mu_0, \Sigma^{-1}(\mu - \mu_0)\rangle =
  \langle \mu_{-j} - \mu_{0,-j}, \Sigma_{-j}^{-1}(\mu_{-j} - \mu_{0,-j})\rangle +
  \sigma_j^{-1}(\alpha_j + \langle \beta_j, \mu_{0,-j}\rangle - \mu_{0j})^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section BlockAlgebra

/-- **Schur determinant factorization** (Section 3, L123–129): for any positive-definite
symmetric matrix $S \in \mathbb{S}^{q+1}_{++}$ and variable $j \in \mathrm{Fin}\,(q + 1)$,
$\det S = \sigma_j \, \det S_{-j}$. -/
theorem det_eq_schurScalar_mul_det_blockSubmatrix {q : ℕ} (j : Fin (q + 1))
    {S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)}
    (hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).det =
      schurScalar j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) *
        (blockSubmatrix j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).det := by
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
  let S_split := S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j)
  have hdet_split : S_split.det = S_mat.det :=
    Matrix.det_submatrix_equiv_self (splitIndexEquiv j) S_mat
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ blockOmega j S_mat
  let B : Matrix (Fin 1) (Fin q) ℝ := Matrix.of fun _ l ↦ blockXi j S_mat l
  let D : Matrix (Fin q) (Fin q) ℝ := blockSubmatrix j S_mat
  have hD : D.PosDef := posDef_blockSubmatrix j hS
  have hD_inv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD.det_pos.ne'.isUnit
  have hB_mul : B * D⁻¹ * D = B := by
    rw [Matrix.mul_assoc, hD_inv, Matrix.mul_one]
  have hfb : S_split = Matrix.fromBlocks A B Bᵀ D := by
    have hsub := submatrix_splitIndexEquiv_eq_fromBlocks j S
    change S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j) = _
    rw [hsub]
    ext (u | k) (v | l) <;> simp [A, B, D, S_mat]
  have hschur_mat : A - B * D⁻¹ * Bᵀ =
      Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat := by
    ext u v
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    simp only [Matrix.sub_apply, Matrix.of_apply, schurScalar_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.toLpLin_apply,
      Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, A, B, D]
    congr 1
    have hinv_sym : (blockSubmatrix j S_mat)⁻¹.IsSymm := hD.inv.isHermitian
    have hinner : ∀ k : Fin q,
        ∑ l : Fin q, blockXi j S_mat l * (blockSubmatrix j S_mat)⁻¹ l k =
          ∑ l : Fin q, (blockSubmatrix j S_mat)⁻¹ k l * blockXi j S_mat l := fun k ↦
      Finset.sum_congr rfl fun l _ ↦ by
        have hinv_kl : (blockSubmatrix j S_mat)⁻¹ l k = (blockSubmatrix j S_mat)⁻¹ k l :=
          congr_fun (congr_fun hinv_sym k) l
        rw [mul_comm, hinv_kl]
    simp_rw [hinner]
  have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hD.det_pos.ne'.isUnit
  have : Invertible D := hD_unit.invertible
  have hdet_fb : (Matrix.fromBlocks A B Bᵀ D).det = D.det * (A - B * D⁻¹ * Bᵀ).det := by
    rw [Matrix.det_fromBlocks₂₂ A B Bᵀ D, Matrix.invOf_eq_nonsing_inv]
  rw [← hdet_split, hfb, hdet_fb, hschur_mat, Matrix.det_fin_one, Matrix.of_apply, mul_comm]

private def slopeRowMatrix {q : ℕ} (β : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin 1) (Fin q) ℝ :=
  Matrix.of fun _ k ↦ β k

private lemma symm_toEuclideanLin_slope_eq_blockXi {q : ℕ} (j : Fin (q + 1))
    {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hD : (blockSubmatrix j S).PosDef) :
    (blockSubmatrix j S).toEuclideanLin (regressionSlope j S) = blockXi j S := by
  let D := blockSubmatrix j S
  have hD_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD.det_pos.ne'.isUnit
  rw [regressionSlope_def]
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have h1 : ∑ x : Fin q, ∑ x_1 : Fin q, D i x * (D⁻¹ x x_1 * blockXi j S x_1) =
      ∑ x_1 : Fin q, (∑ x : Fin q, D i x * D⁻¹ x x_1) * blockXi j S x_1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x_1 _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
  rw [h1]
  have hrow : ∀ x_1 : Fin q,
      (∑ x : Fin q, D i x * D⁻¹ x x_1) = (1 : Matrix (Fin q) (Fin q) ℝ) i x_1 :=
    fun x_1 ↦ congr_fun (congr_fun hD_inv i) x_1
  simp_rw [hrow, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private lemma submatrix_inv_equiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix n n ℝ) (hM : IsUnit M.det) :
    (M⁻¹).submatrix e e = (M.submatrix e e)⁻¹ := by
  have hright : (M.submatrix e e) * ((M⁻¹).submatrix e e) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e fun i ↦ M (e a) i * M⁻¹ i (e b)]
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have hab := congr_fun (congr_fun hmul (e a)) (e b)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
  have hdet_sub : IsUnit (M.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]; exact hM
  have hleft : (M.submatrix e e)⁻¹ * (M.submatrix e e) = 1 :=
    Matrix.nonsing_inv_mul (M.submatrix e e) hdet_sub
  calc (M⁻¹).submatrix e e
      = 1 * (M⁻¹).submatrix e e := (Matrix.one_mul _).symm
    _ = ((M.submatrix e e)⁻¹ * (M.submatrix e e)) * (M⁻¹).submatrix e e := by rw [hleft]
    _ = (M.submatrix e e)⁻¹ * ((M.submatrix e e) * (M⁻¹).submatrix e e) := Matrix.mul_assoc _ _ _
    _ = (M.submatrix e e)⁻¹ := by rw [hright, Matrix.mul_one]

private lemma blockUpperShear_split_eq {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
    (hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
    let U := Matrix.blockUpperShear (slopeRowMatrix (regressionSlope j S_mat))
    let Δ : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat) 0 0 (blockSubmatrix j S_mat)
    U * Δ * Uᵀ = S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j) := by
  intro S_mat U Δ
  let β := regressionSlope j S_mat
  let D := blockSubmatrix j S_mat
  have hD : D.PosDef := posDef_blockSubmatrix j hS
  have hD_sym : D.IsSymm := hD.isHermitian
  have hDβ : ∀ k : Fin q, (D.toEuclideanLin β) k = blockXi j S_mat k :=
    fun k ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin q) ↦ v k)
      (symm_toEuclideanLin_slope_eq_blockXi j hD)
  have hU_def : U = Matrix.fromBlocks 1 (slopeRowMatrix β) 0 1 := rfl
  have hUT_def : Uᵀ = Matrix.fromBlocks 1 0 (slopeRowMatrix β)ᵀ 1 := by
    simp [hU_def, Matrix.fromBlocks_transpose]
  have hmul1 : U * Δ =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat)
        (slopeRowMatrix β * D) 0 D := by
    rw [hU_def]
    dsimp only [Δ, D]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hmul2 : U * Δ * Uᵀ =
      Matrix.fromBlocks
        ((Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat) +
          slopeRowMatrix β * D * (slopeRowMatrix β)ᵀ)
        (slopeRowMatrix β * D)
        (D * (slopeRowMatrix β)ᵀ)
        D := by
    rw [hmul1, hUT_def, Matrix.fromBlocks_multiply]
    simp
  rw [hmul2, submatrix_splitIndexEquiv_eq_fromBlocks j S]
  congr 1
  · ext u v
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      slopeRowMatrix, schurScalar_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    have hsum : ∑ x : Fin q, (∑ x_1 : Fin q, β x_1 * D x_1 x) * β x =
        ∑ x : Fin q, blockXi j S_mat x * (D⁻¹.toEuclideanLin (blockXi j S_mat)) x := by
      have hsym_sum : ∀ x : Fin q,
          (∑ x_1 : Fin q, β x_1 * D x_1 x) = (D.toEuclideanLin β) x := fun x ↦ by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        have hD_kl : D x_1 x = D x x_1 := congr_fun (congr_fun hD_sym x) x_1
        rw [hD_kl, mul_comm]
      simp_rw [hsym_sum, hDβ]
      change ∑ x : Fin q, (blockXi j S_mat) x * (regressionSlope j S_mat) x = _
      rw [regressionSlope_def]
    rw [hsum]
    dsimp only [D]
    have hcomm :
        ∑ x : Fin q,
          (blockXi j S_mat).ofLp x *
            ((blockSubmatrix j S_mat)⁻¹.toEuclideanLin (blockXi j S_mat)).ofLp x =
          ∑ x : Fin q,
            ((blockSubmatrix j S_mat)⁻¹.toEuclideanLin (blockXi j S_mat)).ofLp x *
              (blockXi j S_mat).ofLp x :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hcomm]
    change blockOmega j S_mat - _ + _ = blockOmega j S_mat
    ring
  · ext u l
    rw [Subsingleton.elim u 0]
    simp only [Matrix.mul_apply, Matrix.of_apply, slopeRowMatrix]
    have hsym_sum : ∑ x : Fin q, β x * D x l = (D.toEuclideanLin β) l := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hD_kl : D x l = D l x := congr_fun (congr_fun hD_sym l) x
      rw [hD_kl, mul_comm]
    rw [hsym_sum, hDβ]
  · ext k v
    rw [Subsingleton.elim v 0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, slopeRowMatrix]
    exact hDβ k

private lemma inv_split_eq_shear_mul_diag {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
    (hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
    let U_inv := Matrix.blockUpperShear (-slopeRowMatrix (regressionSlope j S_mat))
    let Δ_inv : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ (schurScalar j S_mat)⁻¹) 0 0 (blockSubmatrix j S_mat)⁻¹
    (S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j))⁻¹ =
      U_invᵀ * Δ_inv * U_inv := by
  intro S_mat U_inv Δ_inv
  let S_split := S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j)
  let U := Matrix.blockUpperShear (slopeRowMatrix (regressionSlope j S_mat))
  let Δ : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat) 0 0 (blockSubmatrix j S_mat)
  have hσ : 0 < schurScalar j S_mat :=
    ((posDef_iff_blockSubmatrix_and_schurScalar_pos j S).mp hS).2
  have hD : (blockSubmatrix j S_mat).PosDef := posDef_blockSubmatrix j hS
  have hU_def : U = Matrix.fromBlocks 1 (slopeRowMatrix (regressionSlope j S_mat)) 0 1 := rfl
  have hU_inv_def :
      U_inv = Matrix.fromBlocks 1 (-slopeRowMatrix (regressionSlope j S_mat)) 0 1 := rfl
  have hUU : U * U_inv = 1 := by
    rw [hU_def, hU_inv_def, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hUU' : U_inv * U = 1 := by
    rw [hU_def, hU_inv_def, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hΔΔ : Δ * Δ_inv = 1 := by
    dsimp only [Δ, Δ_inv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    have h11 : (Matrix.of fun _ _ : Fin 1 ↦ schurScalar j S_mat) *
        (Matrix.of fun _ _ : Fin 1 ↦ (schurScalar j S_mat)⁻¹) = 1 := by
      ext u v
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      simp [Matrix.mul_apply, mul_inv_cancel₀ hσ.ne']
    have h22 : blockSubmatrix j S_mat * (blockSubmatrix j S_mat)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hD.det_pos.ne'.isUnit
    rw [h11, h22, Matrix.fromBlocks_one]
  have hprod : S_split * (U_invᵀ * Δ_inv * U_inv) = 1 := by
    have hldu : S_split = U * Δ * Uᵀ := (blockUpperShear_split_eq j S hS).symm
    have hT : Uᵀ * U_invᵀ = 1 := by rw [← Matrix.transpose_mul, hUU', Matrix.transpose_one]
    calc S_split * (U_invᵀ * Δ_inv * U_inv)
        = U * Δ * (Uᵀ * U_invᵀ) * Δ_inv * U_inv := by
          rw [hldu]; simp only [Matrix.mul_assoc]
      _ = U * (Δ * Δ_inv) * U_inv := by
          rw [hT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΔΔ, Matrix.mul_one, hUU]
  exact Matrix.inv_eq_right_inv hprod

/-- **Block trace decomposition** (Section 3, L126–140): for positive-definite covariance
$S \in \mathbb{S}^{q+1}_{++}$ and symmetric scale matrix $\Lambda \in \mathbb{S}^{q+1}$ whose
principal submatrix $\Lambda_{-j}$ is positive definite,
$$\mathrm{tr}(\Lambda S^{-1}) = \mathrm{tr}(\Lambda_{-j} S_{-j}^{-1}) +
\lambda_j \sigma_j^{-1} + \sigma_j^{-1}
\langle \beta_j - \beta_{0j}, \Lambda_{-j}(\beta_j - \beta_{0j}) \rangle$$
where $\lambda_j = \mathrm{schurScalar}\; j\; \Lambda$ and
$\beta_{0j} = \mathrm{regressionSlope}\; j\; \Lambda = \Lambda_{-j}^{-1}\psi_j$. -/
theorem trace_mul_inv_block_decomp {q : ℕ} (j : Fin (q + 1))
    {S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)}
    (hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef)
    (Λ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
    (hΛ_neg : (blockSubmatrix j (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).PosDef) :
    let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
    let Λ_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Λ
    let β := regressionSlope j S_mat
    let β₀ := regressionSlope j Λ_mat
    let σ := schurScalar j S_mat
    let lamJ := schurScalar j Λ_mat
    Matrix.trace (Λ_mat * S_mat⁻¹) =
      Matrix.trace (blockSubmatrix j Λ_mat * (blockSubmatrix j S_mat)⁻¹) +
        lamJ * σ⁻¹ +
        σ⁻¹ * ⟪β - β₀, (blockSubmatrix j Λ_mat).toEuclideanLin (β - β₀)⟫ := by
  intro S_mat Λ_mat β β₀ σ lamJ
  let e := splitIndexEquiv j
  let S_split := S_mat.submatrix e e
  let Λ_split := Λ_mat.submatrix e e
  have hinv_sub : (S_mat⁻¹).submatrix e e = S_split⁻¹ :=
    submatrix_inv_equiv e S_mat hS.det_pos.ne'.isUnit
  have htrace_sub : Matrix.trace (Λ_mat * S_mat⁻¹) = Matrix.trace (Λ_split * S_split⁻¹) := by
    have htr_e : Matrix.trace ((Λ_mat * S_mat⁻¹).submatrix e e) =
        Matrix.trace (Λ_mat * S_mat⁻¹) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun i ↦ (Λ_mat * S_mat⁻¹) i i
    rw [← htr_e, ← hinv_sub]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Λ_split]
    exact (Equiv.sum_comp e fun i ↦ Λ_mat (e a) i * S_mat⁻¹ i (e b)).symm
  let U_inv := Matrix.blockUpperShear (-slopeRowMatrix β)
  let Δ_inv : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ σ⁻¹) 0 0 (blockSubmatrix j S_mat)⁻¹
  have hS_inv : S_split⁻¹ = U_invᵀ * Δ_inv * U_inv := inv_split_eq_shear_mul_diag j S hS
  have hcyc : Matrix.trace (Λ_split * S_split⁻¹) =
      Matrix.trace ((U_inv * Λ_split * U_invᵀ) * Δ_inv) := by
    rw [hS_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hU_inv_def : U_inv = Matrix.fromBlocks 1 (-slopeRowMatrix β) 0 1 := by
    dsimp only [U_inv]
    rw [Matrix.blockUpperShear_def]
  have hU_invT_def : U_invᵀ = Matrix.fromBlocks 1 0 (-slopeRowMatrix β)ᵀ 1 := by
    simp [hU_inv_def, Matrix.fromBlocks_transpose]
  have hΛ_fb : Λ_split =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ blockOmega j Λ_mat)
        (Matrix.of fun (_ : Fin 1) (l : Fin q) ↦ blockXi j Λ_mat l)
        (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦ blockXi j Λ_mat k)
        (blockSubmatrix j Λ_mat) :=
    submatrix_splitIndexEquiv_eq_fromBlocks j Λ
  have hconj : U_inv * Λ_split * U_invᵀ =
      Matrix.fromBlocks
        ((Matrix.of fun _ _ : Fin 1 ↦ blockOmega j Λ_mat) -
          slopeRowMatrix β * (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦ blockXi j Λ_mat k) -
          ((Matrix.of fun (_ : Fin 1) (l : Fin q) ↦ blockXi j Λ_mat l) -
            slopeRowMatrix β * blockSubmatrix j Λ_mat) * (slopeRowMatrix β)ᵀ)
        ((Matrix.of fun (_ : Fin 1) (l : Fin q) ↦ blockXi j Λ_mat l) -
          slopeRowMatrix β * blockSubmatrix j Λ_mat)
        ((Matrix.of fun (k : Fin q) (_ : Fin 1) ↦ blockXi j Λ_mat k) -
          blockSubmatrix j Λ_mat * (slopeRowMatrix β)ᵀ)
        (blockSubmatrix j Λ_mat) := by
    rw [hU_invT_def, hU_inv_def, hΛ_fb, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_assoc]
  rw [htrace_sub, hcyc, hconj]
  dsimp only [Δ_inv]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_zero, add_zero, zero_add]
  have hΛ_neg_sym : (blockSubmatrix j Λ_mat).IsSymm := hΛ_neg.isHermitian
  have hΛβ₀ : ∀ k : Fin q,
      ((blockSubmatrix j Λ_mat).toEuclideanLin β₀) k = blockXi j Λ_mat k :=
    fun k ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin q) ↦ v k)
      (symm_toEuclideanLin_slope_eq_blockXi j hΛ_neg)
  have hquad_id :
      blockOmega j Λ_mat - ∑ x : Fin q, β x * blockXi j Λ_mat x -
          ∑ x : Fin q, (blockXi j Λ_mat x - ∑ x_1 : Fin q, β x_1 * blockSubmatrix j Λ_mat x_1 x) *
            β x =
        lamJ + ⟪β - β₀, (blockSubmatrix j Λ_mat).toEuclideanLin (β - β₀)⟫ := by
    rw [show lamJ = schurScalar j Λ_mat from rfl, schurScalar_def,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    have h_inner_sym :
        ∑ k : Fin q, (β k - β₀ k) * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * (β l - β₀ l) =
          (∑ k : Fin q, ∑ l : Fin q, β k * blockSubmatrix j Λ_mat k l * β l) -
            2 * ∑ k : Fin q, β k * blockXi j Λ_mat k +
            ∑ k : Fin q, blockXi j Λ_mat k * (blockSubmatrix j Λ_mat)⁻¹.toEuclideanLin
              (blockXi j Λ_mat) k := by
      have hterm1 : ∑ k : Fin q, β₀ k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β l =
          ∑ k : Fin q, β k * blockXi j Λ_mat k := by
        calc ∑ k : Fin q, β₀ k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β l
            = ∑ l : Fin q, β l * ∑ k : Fin q, blockSubmatrix j Λ_mat l k * β₀ k := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
                have hkl : blockSubmatrix j Λ_mat k l = blockSubmatrix j Λ_mat l k :=
                  congr_fun (congr_fun hΛ_neg_sym l) k
                rw [hkl]; ring
          _ = ∑ l : Fin q, β l * blockXi j Λ_mat l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              have hsum_l : ∑ k : Fin q, blockSubmatrix j Λ_mat l k * β₀ k =
                  ((blockSubmatrix j Λ_mat).toEuclideanLin β₀) l := rfl
              rw [hsum_l, hΛβ₀]
      have hterm2 : ∑ k : Fin q, β k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l =
          ∑ k : Fin q, β k * blockXi j Λ_mat k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsum_k : ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l =
            ((blockSubmatrix j Λ_mat).toEuclideanLin β₀) k := rfl
        rw [hsum_k, hΛβ₀]
      have hterm3 : ∑ k : Fin q, β₀ k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l =
          ∑ k : Fin q, blockXi j Λ_mat k *
            ((blockSubmatrix j Λ_mat)⁻¹.toEuclideanLin (blockXi j Λ_mat)) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsum_k : ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l =
            ((blockSubmatrix j Λ_mat).toEuclideanLin β₀) k := rfl
        rw [hsum_k, hΛβ₀, mul_comm]
        dsimp only [β₀]
        rw [regressionSlope_def]
      have hexp :
          ∑ k : Fin q, (β k - β₀ k) * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * (β l - β₀ l) =
          (∑ k : Fin q, ∑ l : Fin q, β k * blockSubmatrix j Λ_mat k l * β l) -
            (∑ k : Fin q, β k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l) -
            (∑ k : Fin q, β₀ k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β l) +
            (∑ k : Fin q, β₀ k * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * β₀ l) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_sub, Finset.mul_sum]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hexp, hterm1, hterm2, hterm3]
      ring
    have hsub_β : ∀ k : Fin q,
        (∑ l : Fin q, blockSubmatrix j Λ_mat k l * (β - β₀) l) * (β - β₀) k =
          (β k - β₀ k) * ∑ l : Fin q, blockSubmatrix j Λ_mat k l * (β l - β₀ l) :=
      fun _ ↦ mul_comm _ _
    simp_rw [hsub_β]
    rw [h_inner_sym]
    have hcross :
        ∑ x : Fin q,
            (blockXi j Λ_mat x - ∑ x_1 : Fin q, β x_1 * blockSubmatrix j Λ_mat x_1 x) * β x =
          (∑ x : Fin q, β x * blockXi j Λ_mat x) -
            (∑ k : Fin q, ∑ l : Fin q, β k * blockSubmatrix j Λ_mat k l * β l) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    rw [hcross]
    have hsym_xi :
        ∑ x : Fin q,
          (∑ x_1 : Fin q, (blockSubmatrix j Λ_mat)⁻¹ x x_1 * blockXi j Λ_mat x_1) *
            blockXi j Λ_mat x =
          ∑ x : Fin q,
            blockXi j Λ_mat x * ((blockSubmatrix j Λ_mat)⁻¹.toEuclideanLin (blockXi j Λ_mat)) x :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hsym_xi]
    ring
  simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.transpose_apply, slopeRowMatrix]
  rw [hquad_id]
  ring

/-- **Block Gaussian quadratic-form decomposition** (Section 3, Eq. 5–7, L127–136):
for any mean vector $\mu, \mu_0 \in \mathbb{R}^{q+1}$ and positive-definite covariance
$S \in \mathbb{S}^{q+1}_{++}$,
$$\langle \mu - \mu_0, S^{-1}(\mu - \mu_0) \rangle =
\langle \mu_{-j} - \mu_{0,-j}, S_{-j}^{-1}(\mu_{-j} - \mu_{0,-j}) \rangle +
\sigma_j^{-1}(\alpha_j + \langle \beta_j, \mu_{0,-j} \rangle - \mu_{0j})^2.$$ -/
theorem gaussianQuadForm_block_decomp {q : ℕ} (j : Fin (q + 1))
    (μ μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)}
    (hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
    let α := regressionIntercept j μ S_mat
    let β := regressionSlope j S_mat
    let σ := schurScalar j S_mat
    ⟪μ - μ₀, S_mat⁻¹.toEuclideanLin (μ - μ₀)⟫ =
      ⟪coordsNegJ j μ - coordsNegJ j μ₀,
        (blockSubmatrix j S_mat)⁻¹.toEuclideanLin (coordsNegJ j μ - coordsNegJ j μ₀)⟫ +
        σ⁻¹ * (α + ⟪β, coordsNegJ j μ₀⟫ - coordJ j μ₀) ^ 2 := by
  intro S_mat α β σ
  let e := splitIndexEquiv j
  let S_split := S_mat.submatrix e e
  let d := μ - μ₀
  let d_split : Fin 1 ⊕ Fin q → ℝ := fun idx ↦ d (e idx)
  have hinv_sub : (S_mat⁻¹).submatrix e e = S_split⁻¹ :=
    submatrix_inv_equiv e S_mat hS.det_pos.ne'.isUnit
  have hquad_split : ⟪d, S_mat⁻¹.toEuclideanLin d⟫ =
      ∑ a : Fin 1 ⊕ Fin q, d_split a * ∑ b : Fin 1 ⊕ Fin q, S_split⁻¹ a b * d_split b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    rw [← Equiv.sum_comp e]
    have hinner : ∀ a : Fin 1 ⊕ Fin q,
        ∑ i : Fin (q + 1), S_mat⁻¹ (e a) i * d i =
          ∑ b : Fin 1 ⊕ Fin q, S_split⁻¹ a b * d_split b := fun a ↦ by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h_ab : S_mat⁻¹ (e a) (e b) = S_split⁻¹ a b := by
        rw [← hinv_sub]; rfl
      rw [h_ab]
    simp_rw [hinner]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let U_inv := Matrix.blockUpperShear (-slopeRowMatrix β)
  let Δ_inv : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ σ⁻¹) 0 0 (blockSubmatrix j S_mat)⁻¹
  have hS_inv : S_split⁻¹ = U_invᵀ * Δ_inv * U_inv := inv_split_eq_shear_mul_diag j S hS
  let w : Fin 1 ⊕ Fin q → ℝ := U_inv.mulVec d_split
  have hw_inl : w (Sum.inl 0) = α + ⟪β, coordsNegJ j μ₀⟫ - coordJ j μ₀ := by
    dsimp only [w, U_inv]
    rw [Matrix.blockUpperShear_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, one_mul, Matrix.neg_apply, slopeRowMatrix,
      Matrix.of_apply, d_split, d, e, splitIndexEquiv_inl, splitIndexEquiv_inr]
    have hα : α = μ j - ⟪β, coordsNegJ j μ⟫ := by
      dsimp only [α, β]
      rw [regressionIntercept_def, coordJ_apply]
    have hdiff : ∀ i : Fin (q + 1), (μ - μ₀) i = μ i - μ₀ i := fun _ ↦ rfl
    simp_rw [hdiff]
    rw [hα, coordJ_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, coordsNegJ_apply, neg_mul,
      Finset.sum_neg_distrib]
    have hsub : ∑ x : Fin q, β x * (μ (j.succAbove x) - μ₀ (j.succAbove x)) =
        (∑ x : Fin q, β x * μ (j.succAbove x)) - ∑ x : Fin q, β x * μ₀ (j.succAbove x) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    simp_rw [mul_comm (β _)]
    ring
  have hw_inr : ∀ k : Fin q, w (Sum.inr k) = coordsNegJ j μ k - coordsNegJ j μ₀ k := fun k ↦ by
    dsimp only [w, U_inv]
    rw [Matrix.blockUpperShear_def]
    simp [Matrix.mulVec, dotProduct, d_split, d, e, Matrix.one_apply]
  rw [hquad_split, hS_inv]
  have hquad_w : (∑ a : Fin 1 ⊕ Fin q, d_split a *
        ∑ b : Fin 1 ⊕ Fin q, (U_invᵀ * Δ_inv * U_inv) a b * d_split b) =
      ∑ a : Fin 1 ⊕ Fin q, w a * ∑ b : Fin 1 ⊕ Fin q, Δ_inv a b * w b := by
    change d_split ⬝ᵥ ((U_invᵀ * Δ_inv * U_inv).mulVec d_split) = w ⬝ᵥ (Δ_inv.mulVec w)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad_w, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one,
    Δ_inv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, zero_mul, zero_add,
    hw_inl, hw_inr, Finset.sum_const_zero, add_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct (x := coordsNegJ j μ - coordsNegJ j μ₀)]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((coordsNegJ j μ) x - (coordsNegJ j μ₀) x) *
        ∑ a₂, (blockSubmatrix j S_mat)⁻¹ x a₂ * ((coordsNegJ j μ) a₂ - (coordsNegJ j μ₀) a₂) =
      (∑ x_1, (blockSubmatrix j S_mat)⁻¹ x x_1 * ((coordsNegJ j μ) x_1 - (coordsNegJ j μ₀) x_1)) *
        ((coordsNegJ j μ) x - (coordsNegJ j μ₀) x)
    ring
  · ring

end BlockAlgebra

end Papers.arxiv_2208_12930
