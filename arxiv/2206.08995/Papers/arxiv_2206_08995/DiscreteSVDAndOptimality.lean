module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2206_08995.Defs

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Discrete Weighted SVD–POD Equivalence and Variational Optimality

Discrete proper orthogonal decomposition (POD) via the singular value decomposition of weighted
data matrices, Rayleigh eigenmode expansions, single-mode and Ky Fan multi-mode energy optimality,
and mean-square weighted projection reconstruction error minimization, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08995.weightedPOD_eigenequation_of_svd`, `weightedPOD_of_full_svd`,
  `exists_weightedPOD_from_svd`, `uniformWeight_weightedPOD_eq_lsv`.
* `Papers.arxiv_2206_08995.discretePODEnergy_eq_rayleigh`, `discretePODEnergy_eq_sum_proj_sq`,
  `discretePODEnergy_le_kth_eigenvalue_of_orthog`, `discretePODEnergy_le_max_eigenvalue`.
* `Papers.arxiv_2206_08995.discretePODEnergy_eq_sum_proj_sq_min`,
  `discretePODEnergySum_le_sum_eigenvalues`, `discretePODEnergySum_leading_modes_eq`.
* `Papers.arxiv_2206_08995.weightedOrthogonalProj`, `meanSqReconstructionError`,
  `weightedNormSq_sub_weightedOrthogonalProj`, `meanSqReconstructionError_eq_totalEnergy_sub_sum`,
  `meanSqReconstructionError_ge_leading_modes`.

## Source correspondence

Formalizes Sections 3.2, 5.4, 6.0, and 8.5 of Peter Frame and Aaron Towne (`arXiv:2206.08995v1`).
-/

public section
noncomputable section
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2206_08995

section SVDToPOD
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma cfc_sqrt_det_ne_zero {W : Matrix ι ι 𝕜} (hW : W.PosDef) :
    (CFC.sqrt W).det ≠ 0 := fun hdet ↦ by
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hWdet : W.det = 0 := by rw [← hsq, Matrix.det_mul, hdet, mul_zero]
  exact hW.det_pos.ne' (by simp [hWdet])

private lemma mul_conjTranspose_mul_self_of_orthog {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq γ] (A : Matrix α γ 𝕜) {V : Matrix β γ 𝕜} (hV : Vᴴ * V = 1) :
    (A * Vᴴ) * (A * Vᴴ)ᴴ = A * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

private lemma pod_eigenequation_of_symm_factorization {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (C : Matrix ι ι 𝕜) (U : Matrix ι r 𝕜) (Λ : Matrix r r 𝕜)
    (hfac : CFC.sqrt W * C * CFC.sqrt W = U * Λ * Uᴴ) (hU : Uᴴ * U = 1) :
    let Φ := (CFC.sqrt W)⁻¹ * U
    C * W * Φ = Φ * Λ ∧ Φᴴ * W * Φ = 1 := by
  intro Φ
  have hunit : IsUnit (CFC.sqrt W).det := isUnit_iff_ne_zero.mpr (cfc_sqrt_det_ne_zero hW)
  have hmul_inv : CFC.sqrt W * (CFC.sqrt W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 := Matrix.nonsing_inv_mul _ hunit
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hSinv : ((CFC.sqrt W)⁻¹)ᴴ = (CFC.sqrt W)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq]
  refine ⟨?_, ?_⟩
  · calc C * W * Φ
        = ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * C * (CFC.sqrt W * CFC.sqrt W) * ((CFC.sqrt W)⁻¹ * U) :=
          by rw [hinv_mul, Matrix.one_mul, hsq]
      _ = (CFC.sqrt W)⁻¹ * (CFC.sqrt W * C * CFC.sqrt W) * ((CFC.sqrt W * (CFC.sqrt W)⁻¹) * U) :=
          by simp only [Matrix.mul_assoc]
      _ = Φ * Λ := by rw [hfac, hmul_inv, Matrix.one_mul]; simp [Φ, Matrix.mul_assoc, hU]
  · calc Φᴴ * W * Φ
        = Uᴴ * ((CFC.sqrt W)⁻¹)ᴴ * (CFC.sqrt W * CFC.sqrt W) * ((CFC.sqrt W)⁻¹ * U) := by
          rw [Matrix.conjTranspose_mul, hsq]
      _ = Uᴴ * ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * (CFC.sqrt W * (CFC.sqrt W)⁻¹) * U := by
          rw [hSinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one, Matrix.mul_one, hU]

/-- Given a thin or truncated SVD `weightedDataMatrix W Q = U * diag(σ) * Vᴴ` with `Uᴴ * U = 1`
and `Vᴴ * V = 1`, `Φ := (CFC.sqrt W)⁻¹ * U` satisfies `sampleCorrelation Q * W * Φ = Φ * diag(σ²)`
and `Φᴴ * W * Φ = 1`. -/
theorem weightedPOD_eigenequation_of_svd {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (hm : 0 < m) (Q : Matrix ι (Fin m) 𝕜) (U : Matrix ι r 𝕜)
    (V : Matrix (Fin m) r 𝕜) (σ : r → ℝ)
    (hSVD : weightedDataMatrix W Q = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    let Φ := (CFC.sqrt W)⁻¹ * U
    let Λ := Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜))
    sampleCorrelation Q * W * Φ = Φ * Λ ∧ Φᴴ * W * Φ = 1 := by
  intro Φ Λ
  have hD : (Matrix.diagonal (fun k ↦ (σ k : 𝕜)))ᴴ = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) := by
    rw [Matrix.diagonal_conjTranspose]; ext a b; simp [Matrix.diagonal_apply]
  have hDD : Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) = Λ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; ring
  have hfac : CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W = U * Λ * Uᴴ := by
    rw [← weightedSymmCorrelation_def, ← weightedDataMatrix_mul_conjTranspose hm W Q, hSVD,
      mul_conjTranspose_mul_self_of_orthog _ hV]
    simp only [Matrix.conjTranspose_mul, hD, ← hDD, Matrix.mul_assoc]
  exact pod_eigenequation_of_symm_factorization hW (sampleCorrelation Q) U Λ hfac hU

/-- Given a full rectangular SVD `weightedDataMatrix W Q = U * sigmaMat * Vᴴ` with unitary `U, V`,
`Φ := (CFC.sqrt W)⁻¹ * U` satisfies `W`-orthonormality and the POD eigenvalue equation with
eigenvalues `σᵢ²` for `i < m` and `0` otherwise. -/
theorem weightedPOD_of_full_svd {N m : ℕ} {W : Matrix (Fin N) (Fin N) 𝕜} (hW : W.PosDef)
    (hm : 0 < m) (Q : Matrix (Fin N) (Fin m) 𝕜) (U : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : Matrix.unitaryGroup (Fin m) 𝕜) (σ : Fin N → ℝ) (sigmaMat : Matrix (Fin N) (Fin m) 𝕜)
    (hSigma : ∀ i j, sigmaMat i j = if (i : ℕ) = (j : ℕ) then (σ i : 𝕜) else 0)
    (hSVD : weightedDataMatrix W Q =
      (U : Matrix (Fin N) (Fin N) 𝕜) * sigmaMat * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ) :
    let Φ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin N) (Fin N) 𝕜)
    let Λ := Matrix.diagonal (fun i : Fin N ↦ if (i : ℕ) < m then ((σ i) ^ 2 : 𝕜) else 0)
    sampleCorrelation Q * W * Φ = Φ * Λ ∧ Φᴴ * W * Φ = 1 := by
  intro Φ Λ
  have hU : (U : Matrix (Fin N) (Fin N) 𝕜)ᴴ * (U : Matrix (Fin N) (Fin N) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV : (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have hSigmaMul : sigmaMat * sigmaMatᴴ = Λ := by
    ext i₁ i₂; rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, hSigma, Λ, Matrix.diagonal_apply]
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · simp only [↓reduceIte]; split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i₁.val, hi⟩]
        · simp [sq]
        · intro j _ hj; simp [show (i₁ : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
        · simp
      · exact Finset.sum_eq_zero fun j _ ↦ by
          simp [show (i₁ : ℕ) ≠ (j : ℕ) from fun h ↦ hi (h ▸ j.isLt)]
    · simp only [hne, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : (i₁ : ℕ) = (j : ℕ)
      · simp [show (i₂ : ℕ) ≠ (j : ℕ) from fun h ↦ hne (Fin.ext (h1.trans h.symm))]
      · simp [h1]
  have hfac : CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W =
      (U : Matrix (Fin N) (Fin N) 𝕜) * Λ * (U : Matrix (Fin N) (Fin N) 𝕜)ᴴ := by
    rw [← weightedSymmCorrelation_def, ← weightedDataMatrix_mul_conjTranspose hm W Q, hSVD,
      mul_conjTranspose_mul_self_of_orthog _ hV]
    simp only [Matrix.conjTranspose_mul, ← hSigmaMul, Matrix.mul_assoc]
  exact pod_eigenequation_of_symm_factorization hW (sampleCorrelation Q)
    (U : Matrix (Fin N) (Fin N) 𝕜) Λ hfac hU

private lemma exists_full_svd_of_matrix {N m : ℕ} (A : Matrix (Fin N) (Fin m) 𝕜) :
    ∃ (U : Matrix.unitaryGroup (Fin N) 𝕜) (V : Matrix.unitaryGroup (Fin m) 𝕜),
      A = (U : Matrix (Fin N) (Fin N) 𝕜) *
        (Matrix.of fun (i : Fin N) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) then ((Matrix.toEuclideanLin A).singularValues (i : ℕ) : 𝕜)
          else 0) *
        (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let f := EuclideanSpace.basisFun (Fin N) 𝕜
  obtain ⟨Ulin, Vlin, hlin⟩ :=
    (Matrix.toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U : Matrix.unitaryGroup (Fin N) 𝕜 :=
    ⟨Ulin.toMatrix f.toBasis f.toBasis, Ulin.toMatrix_mem_unitaryGroup f f⟩
  let V : Matrix.unitaryGroup (Fin m) 𝕜 :=
    star ⟨Vlin.toMatrix e.toBasis e.toBasis, Vlin.toMatrix_mem_unitaryGroup e e⟩
  rw [show (Ulin : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
      Ulin.toLinearEquiv.toLinearMap from rfl,
    show (Vlin : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      Vlin.toLinearEquiv.toLinearMap from rfl] at hlin
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hlin
  conv_lhs at hmat => rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hmat
  refine ⟨U, V, ?_⟩
  have hVcoe : (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ = Vlin.toMatrix e.toBasis e.toBasis := by
    simp [V, Matrix.star_eq_conjTranspose]
  rw [hVcoe]; conv_lhs => rw [hmat]
  rw [Matrix.mul_assoc]; congr 2; ext i j; simp only [Matrix.of_apply]
  split_ifs with hij
  · simp [hij]
  · rfl

private lemma singularValues_toEuclideanLin_eq_zero {N m : ℕ} (A : Matrix (Fin N) (Fin m) 𝕜)
    {j : ℕ} (hj : m ≤ j) : (Matrix.toEuclideanLin A).singularValues j = 0 :=
  (Matrix.toEuclideanLin A).singularValues_of_finrank_le
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hj)

/-- Unconditional existence of discrete weighted POD modes from SVD. -/
theorem exists_weightedPOD_from_svd {N m : ℕ} {W : Matrix (Fin N) (Fin N) 𝕜} (hW : W.PosDef)
    (hm : 0 < m) (Q : Matrix (Fin N) (Fin m) 𝕜) :
    ∃ Φ : Matrix (Fin N) (Fin N) 𝕜, Φᴴ * W * Φ = 1 ∧
      sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun i : Fin N ↦
        (((Matrix.toEuclideanLin (weightedDataMatrix W Q)).singularValues i : ℝ) ^ 2 : 𝕜)) := by
  obtain ⟨U, V, hSVD⟩ := exists_full_svd_of_matrix (weightedDataMatrix W Q)
  let σ : Fin N → ℝ := fun i ↦ (Matrix.toEuclideanLin (weightedDataMatrix W Q)).singularValues i
  let sigmaMat : Matrix (Fin N) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (σ i : 𝕜) else 0
  have hpod := weightedPOD_of_full_svd hW hm Q U V σ sigmaMat (fun _ _ ↦ rfl) hSVD
  refine ⟨(CFC.sqrt W)⁻¹ * (U : Matrix (Fin N) (Fin N) 𝕜), hpod.2, ?_⟩
  rw [hpod.1]; congr 2; ext i; split_ifs with hi
  · rfl
  · simp [singularValues_toEuclideanLin_eq_zero _ (not_lt.mp hi)]

/-- With uniform weight `W = 1`, `σᵢ(Q)² = m * σᵢ(weightedDataMatrix 1 Q)²`. -/
theorem sq_singularValues_eq_mul_sq_singularValues_weightedDataMatrix_one {m : ℕ}
    (Q : Matrix ι (Fin m) 𝕜) (hm : 0 < m) (i : ℕ) :
    ((Matrix.toEuclideanLin Q).singularValues i) ^ 2 = (m : ℝ) *
      ((Matrix.toEuclideanLin
        (weightedDataMatrix (1 : Matrix ι ι 𝕜) Q)).singularValues i) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlin : Matrix.toEuclideanLin (weightedDataMatrix (1 : Matrix ι ι 𝕜) Q) =
      ((Real.sqrt m : 𝕜)⁻¹) • Matrix.toEuclideanLin Q := by rw [weightedDataMatrix_one, map_smul]
  rw [hlin, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, norm_inv,
    RCLike.norm_of_nonneg (Real.sqrt_nonneg m), mul_pow, inv_pow, Real.sq_sqrt hm_pos.le]
  field_simp [hm_pos.ne']

/-- When `W = 1`, unitary left singular vectors `U` diagonalize `sampleCorrelation Q` directly
with POD eigenvalues `λᵢ` satisfying `σᵢ(Q)² = m * λᵢ`. -/
theorem uniformWeight_weightedPOD_eq_lsv {N m : ℕ} (Q : Matrix (Fin N) (Fin m) 𝕜) (hm : 0 < m) :
    ∃ U : Matrix.unitaryGroup (Fin N) 𝕜,
      sampleCorrelation Q * (U : Matrix (Fin N) (Fin N) 𝕜) =
        (U : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i : Fin N ↦
          (((Matrix.toEuclideanLin
            (weightedDataMatrix (1 : Matrix (Fin N) (Fin N) 𝕜) Q)).singularValues
              i : ℝ) ^ 2 : 𝕜)) ∧
      ∀ i : ℕ, ((Matrix.toEuclideanLin Q).singularValues i) ^ 2 =
        (m : ℝ) * ((Matrix.toEuclideanLin
          (weightedDataMatrix (1 : Matrix (Fin N) (Fin N) 𝕜) Q)).singularValues i) ^ 2 := by
  obtain ⟨Φ, horth, heig⟩ :=
    exists_weightedPOD_from_svd (Matrix.PosDef.one : (1 : Matrix (Fin N) (Fin N) 𝕜).PosDef) hm Q
  have hU : Φ ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using horth)
  exact ⟨⟨Φ, hU⟩, by simpa using heig,
    fun i ↦ sq_singularValues_eq_mul_sq_singularValues_weightedDataMatrix_one Q hm i⟩

end SVDToPOD

section RayleighOptimality
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private lemma weightedInner_eq_star_mulVec_dotProduct {W : Matrix ι ι 𝕜}
    (hW : W.IsHermitian) (x φ : ι → 𝕜) : weightedInner W x φ = star (W *ᵥ φ) ⬝ᵥ x := by
  rw [weightedInner_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hW.eq]

/-- The discrete POD energy functional equals the Rayleigh quotient with `sampleCorrelation Q`. -/
theorem discretePODEnergy_eq_rayleigh {m : ℕ} {W : Matrix ι ι 𝕜} (hW : W.IsHermitian)
    (Q : Matrix ι (Fin m) 𝕜) (φ : ι → 𝕜) :
    discretePODEnergy W Q φ =
      (weightedNormSq W φ)⁻¹ *
        RCLike.re (weightedInner W (sampleCorrelation Q *ᵥ (W *ᵥ φ)) φ) := by
  rw [discretePODEnergy_def, weightedInner_eq_star_mulVec_dotProduct hW]; congr 1
  let u := W *ᵥ φ
  have hQ : sampleCorrelation Q *ᵥ u = ((m : 𝕜)⁻¹) • (Q *ᵥ (Qᴴ *ᵥ u)) := by
    rw [sampleCorrelation_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hcast : (m : 𝕜)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
  change (m : ℝ)⁻¹ * ∑ k : Fin m, ‖weightedInner W (fun i ↦ Q i k) φ‖ ^ 2 =
    RCLike.re (star u ⬝ᵥ (sampleCorrelation Q *ᵥ u))
  rw [hQ, dotProduct_smul, smul_eq_mul, hcast, RCLike.re_ofReal_mul]; congr 1
  have hdot : star u ⬝ᵥ (Q *ᵥ (Qᴴ *ᵥ u)) = star (Qᴴ *ᵥ u) ⬝ᵥ (Qᴴ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec]; congr 1
    rw [Matrix.star_mulVec Qᴴ u, Matrix.conjTranspose_conjTranspose]
  rw [hdot, dotProduct, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : weightedInner W (fun i ↦ Q i k) φ = star ((Qᴴ *ᵥ u) k) := by
    rw [weightedInner_eq_star_mulVec_dotProduct hW]
    simp [u, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
  rw [hinner, norm_star, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma weightedInner_basis_expansion [DecidableEq ι]
    (Φ W : Matrix ι ι 𝕜) (hΦ_orth : Φᴴ * W * Φ = 1) (φ : ι → 𝕜) :
    Φ *ᵥ (fun k ↦ weightedInner W φ (fun i ↦ Φ i k)) = φ ∧
      ∀ d : ι → 𝕜,
        weightedInner W (Φ *ᵥ d) (Φ *ᵥ (fun k ↦ weightedInner W φ (fun i ↦ Φ i k))) =
          star (fun k ↦ weightedInner W φ (fun i ↦ Φ i k)) ⬝ᵥ d := by
  have hleft_inv : Φ * (Φᴴ * W) = 1 :=
    mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using hΦ_orth)
  let c : ι → 𝕜 := fun k ↦ weightedInner W φ (fun i ↦ Φ i k)
  have hc_eq : c = (Φᴴ * W) *ᵥ φ := by
    ext k; rw [← Matrix.mulVec_mulVec]
    simp [c, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply]
  have hφ_exp : Φ *ᵥ c = φ := by rw [hc_eq, Matrix.mulVec_mulVec, hleft_inv, Matrix.one_mulVec]
  refine ⟨hφ_exp, fun d ↦ ?_⟩
  rw [weightedInner_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hΦ_orth, Matrix.one_mulVec]

/-- Eigenmode projection expansion of `discretePODEnergy` in a `W`-orthonormal POD basis `Φ`. -/
theorem discretePODEnergy_eq_sum_proj_sq [DecidableEq ι] {m : ℕ}
    {W : Matrix ι ι 𝕜} (hW : W.IsHermitian) (Q : Matrix ι (Fin m) 𝕜) (Φ : Matrix ι ι 𝕜)
    (ev : ι → ℝ) (hΦ_orth : Φᴴ * W * Φ = 1)
    (hΦ_eig : sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun k ↦ (ev k : 𝕜)))
    (φ : ι → 𝕜) :
    discretePODEnergy W Q φ =
      ∑ k : ι, (‖weightedInner W φ (fun i ↦ Φ i k)‖ ^ 2 / weightedNormSq W φ) * ev k := by
  obtain ⟨hφ_exp, hinner_quad⟩ := weightedInner_basis_expansion Φ W hΦ_orth φ
  let c : ι → 𝕜 := fun k ↦ weightedInner W φ (fun i ↦ Φ i k)
  have hCWφ : sampleCorrelation Q *ᵥ (W *ᵥ φ) = Φ *ᵥ (fun k ↦ (ev k : 𝕜) * c k) := by
    conv_lhs => rw [← hφ_exp]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΦ_eig, ← Matrix.mulVec_mulVec]
    congr 1; ext k; simp [c, Matrix.mulVec_diagonal]
  have harg : weightedInner W (sampleCorrelation Q *ᵥ (W *ᵥ φ)) φ =
      star c ⬝ᵥ (fun k ↦ (ev k : 𝕜) * c k) := by
    rw [hCWφ]; conv_lhs => enter [3]; rw [← hφ_exp]
    exact hinner_quad _
  rw [discretePODEnergy_eq_rayleigh hW Q φ, harg, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkc : RCLike.re ((star c) k * ((ev k : 𝕜) * c k)) = ‖c k‖ ^ 2 * ev k := by
    rw [Pi.star_apply, mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
  rw [hkc, div_eq_mul_inv]; dsimp only [c]; ring

private lemma weightedNormSq_eq_sum_proj_sq [DecidableEq ι]
    (Φ W : Matrix ι ι 𝕜) (hΦ_orth : Φᴴ * W * Φ = 1) (φ : ι → 𝕜) :
    weightedNormSq W φ = ∑ k : ι, ‖weightedInner W φ (fun i ↦ Φ i k)‖ ^ 2 := by
  obtain ⟨hφ_exp, hinner_quad⟩ := weightedInner_basis_expansion Φ W hΦ_orth φ
  rw [weightedNormSq_def]; conv_lhs => rw [← hφ_exp]
  rw [hinner_quad, dotProduct, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma weightedInner_col_self [DecidableEq ι]
    (Φ W : Matrix ι ι 𝕜) (hΦ_orth : Φᴴ * W * Φ = 1) (j k : ι) :
    weightedInner W (fun i ↦ Φ i k) (fun i ↦ Φ i j) = if j = k then 1 else 0 := by
  have hjk : (Φᴴ * W * Φ) j k = weightedInner W (fun i ↦ Φ i k) (fun i ↦ Φ i j) := by
    rw [Matrix.mul_assoc]
    simp only [weightedInner_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [← hjk, hΦ_orth, Matrix.one_apply]

/-- Inductive `k`-th mode variational optimality under antitone POD eigenvalues `ev`. -/
theorem discretePODEnergy_le_kth_eigenvalue_of_orthog [LinearOrder ι] {m : ℕ}
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (Q : Matrix ι (Fin m) 𝕜) (Φ : Matrix ι ι 𝕜) (ev : ι → ℝ)
    (hanti : Antitone ev) (hΦ_orth : Φᴴ * W * Φ = 1)
    (hΦ_eig : sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun k ↦ (ev k : 𝕜))) (k : ι) :
    (∀ φ : ι → 𝕜, φ ≠ 0 → (∀ j : ι, j < k → weightedInner W φ (fun i ↦ Φ i j) = 0) →
      discretePODEnergy W Q φ ≤ ev k) ∧
    (fun i ↦ Φ i k) ≠ 0 ∧ (∀ j : ι, j < k → weightedInner W (fun i ↦ Φ i k) (fun i ↦ Φ i j) = 0) ∧
    discretePODEnergy W Q (fun i ↦ Φ i k) = ev k := by
  have hcol_ne : (fun i ↦ Φ i k) ≠ 0 := fun h0 ↦ by
    have h1 := weightedInner_col_self Φ W hΦ_orth k k
    rw [h0, weightedInner_zero_left] at h1; simp at h1
  have hcol_orth : ∀ j : ι, j < k → weightedInner W (fun i ↦ Φ i k) (fun i ↦ Φ i j) = 0 :=
    fun j hj ↦ by rw [weightedInner_col_self Φ W hΦ_orth j k]; simp [hj.ne]
  have hcol_eq : discretePODEnergy W Q (fun i ↦ Φ i k) = ev k := by
    rw [discretePODEnergy_eq_sum_proj_sq hW.isHermitian Q Φ ev hΦ_orth hΦ_eig,
      weightedNormSq_def, weightedInner_col_self Φ W hΦ_orth k k]
    simp only [↓reduceIte, RCLike.one_re, div_one]; rw [Finset.sum_eq_single k]
    · rw [weightedInner_col_self Φ W hΦ_orth k k]; simp
    · intro j _ hj; rw [weightedInner_col_self Φ W hΦ_orth j k]; simp [hj]
    · simp
  refine ⟨fun φ hφ h_orth ↦ ?_, hcol_ne, hcol_orth, hcol_eq⟩
  have hnorm_pos : 0 < weightedNormSq W φ := weightedNormSq_pos_of_ne_zero hW hφ
  rw [discretePODEnergy_eq_sum_proj_sq hW.isHermitian Q Φ ev hΦ_orth hΦ_eig]
  have hsum_w : ∑ j : ι, ‖weightedInner W φ (fun i ↦ Φ i j)‖ ^ 2 / weightedNormSq W φ = 1 := by
    rw [← Finset.sum_div, ← weightedNormSq_eq_sum_proj_sq Φ W hΦ_orth φ, div_self hnorm_pos.ne']
  calc ∑ j : ι, (‖weightedInner W φ (fun i ↦ Φ i j)‖ ^ 2 / weightedNormSq W φ) * ev j
      ≤ ∑ j : ι, (‖weightedInner W φ (fun i ↦ Φ i j)‖ ^ 2 / weightedNormSq W φ) * ev k := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases lt_or_ge j k with hj | hj
        · rw [h_orth j hj]; simp
        · exact mul_le_mul_of_nonneg_left (hanti hj) (div_nonneg (sq_nonneg _) hnorm_pos.le)
    _ = ev k := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- First-mode variational optimality under antitone POD eigenvalues `ev` on `[OrderBot ι]`. -/
theorem discretePODEnergy_le_max_eigenvalue [LinearOrder ι] [OrderBot ι] {m : ℕ}
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (Q : Matrix ι (Fin m) 𝕜) (Φ : Matrix ι ι 𝕜) (ev : ι → ℝ)
    (hanti : Antitone ev) (hΦ_orth : Φᴴ * W * Φ = 1)
    (hΦ_eig : sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun k ↦ (ev k : 𝕜))) :
    (∀ φ : ι → 𝕜, φ ≠ 0 → discretePODEnergy W Q φ ≤ ev ⊥) ∧
    (fun i ↦ Φ i ⊥) ≠ 0 ∧ discretePODEnergy W Q (fun i ↦ Φ i ⊥) = ev ⊥ := by
  have hk := discretePODEnergy_le_kth_eigenvalue_of_orthog hW Q Φ ev hanti hΦ_orth hΦ_eig ⊥
  exact ⟨fun φ hφ ↦ hk.1 φ hφ fun j hj ↦ False.elim (not_lt_bot hj), hk.2.1, hk.2.2.2⟩

end RayleighOptimality

section MultiModeAndRankTruncation
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private lemma sum_filter_lt_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k, f j) =
      ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun i j h ↦ Fin.ext (by simpa using h)⟩
  have hmap : Finset.univ.map emb = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k := by
    ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩⟩
  rw [← hmap, Finset.sum_map]; rfl

/-- Rank-truncated discrete POD energy expansion over `Fin (min m N)`. -/
theorem discretePODEnergy_eq_sum_proj_sq_min {N m : ℕ} {W : Matrix (Fin N) (Fin N) 𝕜}
    (hW : W.PosDef) (hm : 0 < m) (Q : Matrix (Fin N) (Fin m) 𝕜) :
    ∃ (Φ : Matrix (Fin N) (Fin N) 𝕜) (ev : Fin N → ℝ),
      Φᴴ * W * Φ = 1 ∧ sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) ∧
      Antitone ev ∧ (∀ i, 0 ≤ ev i) ∧ (∀ i : Fin N, min m N ≤ (i : ℕ) → ev i = 0) ∧
      ∀ φ : Fin N → 𝕜, discretePODEnergy W Q φ =
        ∑ i : Fin (min m N),
          (‖weightedInner W φ
            (fun r ↦ Φ r ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m N)⟩)‖ ^ 2 /
            weightedNormSq W φ) * ev ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m N)⟩ := by
  obtain ⟨Φ, horth, heig⟩ := exists_weightedPOD_from_svd hW hm Q
  let A := Matrix.toEuclideanLin (weightedDataMatrix W Q)
  let ev : Fin N → ℝ := fun i ↦ (A.singularValues (i : ℕ)) ^ 2
  have heig' : sampleCorrelation Q * W * Φ = Φ * Matrix.diagonal (fun i ↦ (ev i : 𝕜)) := by
    simpa [ev] using heig
  have hev_zero : ∀ i : Fin N, min m N ≤ (i : ℕ) → ev i = 0 := fun i hi ↦ by
    dsimp only [ev, A]
    simp [singularValues_toEuclideanLin_eq_zero (weightedDataMatrix W Q) (by omega : m ≤ (i : ℕ))]
  refine ⟨Φ, ev, horth, heig',
    fun i j hij ↦ pow_le_pow_left₀ (A.singularValues_nonneg _)
      (A.singularValues_antitone (Fin.le_def.mp hij)) 2,
    fun _ ↦ sq_nonneg _, hev_zero, fun φ ↦ ?_⟩
  rw [discretePODEnergy_eq_sum_proj_sq hW.isHermitian Q Φ ev horth heig' φ,
    ← sum_filter_lt_eq_sum_fin (min_le_right m N)
      (fun k : Fin N ↦ (‖weightedInner W φ (fun i ↦ Φ i k)‖ ^ 2 / weightedNormSq W φ) * ev k)]
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
  rw [hev_zero j (not_lt.mp (by simpa using hj_not)), mul_zero]

private lemma inner_withLp_mulVec_of_sq {W S : Matrix ι ι 𝕜} (hS : S.IsHermitian)
    (hsq : S * S = W) (u v : ι → 𝕜) :
    inner 𝕜 (WithLp.toLp 2 (S *ᵥ u)) (WithLp.toLp 2 (S *ᵥ v)) = weightedInner W v u := by
  have hdot : (∑ i : ι, inner 𝕜 ((S *ᵥ u) i) ((S *ᵥ v) i)) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ v) := by
    simp [RCLike.inner_apply, dotProduct, mul_comm]
  rw [PiLp.inner_apply]
  change (∑ i : ι, inner 𝕜 ((S *ᵥ u) i) ((S *ᵥ v) i)) = _
  rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS.eq, hsq,
    weightedInner_def]

private lemma weightedSymmCorrelation_mulVec_cfcSqrt [DecidableEq ι] {W : Matrix ι ι 𝕜}
    (hW : W.PosSemidef) {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) (u : ι → 𝕜) :
    weightedSymmCorrelation W Q *ᵥ (CFC.sqrt W *ᵥ u) =
      CFC.sqrt W *ᵥ (sampleCorrelation Q *ᵥ (W *ᵥ u)) := by
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW)
  rw [weightedSymmCorrelation_def, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (CFC.sqrt W * sampleCorrelation Q) (CFC.sqrt W) (CFC.sqrt W), hsq,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma rayleigh_withLp_cfcSqrt [DecidableEq ι] {W : Matrix ι ι 𝕜} (hW : W.PosDef)
    {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) (u : ι → 𝕜) :
    let S := Matrix.toEuclideanLin (weightedSymmCorrelation W Q)
    RCLike.re (inner 𝕜 (S (WithLp.toLp 2 (CFC.sqrt W *ᵥ u)))
        (WithLp.toLp 2 (CFC.sqrt W *ᵥ u))) =
      RCLike.re (weightedInner W (sampleCorrelation Q *ᵥ (W *ᵥ u)) u) := by
  intro S
  have hsym : S.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedSymmCorrelation W Q)
  have hSw : S (WithLp.toLp 2 (CFC.sqrt W *ᵥ u)) =
      WithLp.toLp 2 (CFC.sqrt W *ᵥ (sampleCorrelation Q *ᵥ (W *ᵥ u))) := by
    ext i; exact congr_fun (weightedSymmCorrelation_mulVec_cfcSqrt hW.posSemidef Q u) i
  have hS_herm : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  rw [hsym, hSw, inner_withLp_mulVec_of_sq hS_herm hsq]

/-- Cumulative `k`-mode energy optimality (Ky Fan trace upper bound) for any `W`-orthogonal
family `ψ : Fin k → ι → 𝕜` of nonzero vectors. -/
theorem discretePODEnergySum_le_sum_eigenvalues [DecidableEq ι] {m k : ℕ}
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (Q : Matrix ι (Fin m) 𝕜) (ψ : Fin k → ι → 𝕜)
    (hψ_ne : ∀ i : Fin k, ψ i ≠ 0)
    (hψ_orth : ∀ i j : Fin k, i ≠ j → weightedInner W (ψ j) (ψ i) = 0) :
    let S := Matrix.toEuclideanLin (weightedSymmCorrelation W Q)
    let hS : S.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedSymmCorrelation W Q)
    discretePODEnergySum W Q ψ ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k,
        hS.eigenvalues (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)) j := by
  intro S hS
  let c : Fin k → ℝ := fun i ↦ (Real.sqrt (weightedNormSq W (ψ i)))⁻¹
  let w : Fin k → EuclideanSpace 𝕜 ι :=
    fun i ↦ ((c i : ℝ) : 𝕜) • WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i)
  have hnorm_pos : ∀ i, 0 < weightedNormSq W (ψ i) :=
    fun i ↦ weightedNormSq_pos_of_ne_zero hW (hψ_ne i)
  have hc_sq : ∀ i, c i * c i = (weightedNormSq W (ψ i))⁻¹ := fun i ↦ by
    dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt (hnorm_pos i).le]
  have hS_herm : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hw_ortho : Orthonormal 𝕜 w := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [w]
    rw [inner_smul_left, inner_smul_right, inner_withLp_mulVec_of_sq hS_herm hsq,
      RCLike.conj_ofReal]
    rcases eq_or_ne i j with rfl | hij
    · have hself : weightedInner W (ψ i) (ψ i) = (weightedNormSq W (ψ i) : 𝕜) := by
        rw [weightedNormSq_def]
        exact (RCLike.conj_eq_iff_re.mp
          (by rw [← RCLike.star_def, weightedInner_conj_symm hW.isHermitian])).symm
      have hmul : ((c i : ℝ) : 𝕜) * ((c i : ℝ) : 𝕜) * (weightedNormSq W (ψ i) : 𝕜) =
          (((c i * c i * weightedNormSq W (ψ i) : ℝ)) : 𝕜) := by push_cast; rfl
      rw [hself, ← mul_assoc, hmul, hc_sq, inv_mul_cancel₀ (hnorm_pos i).ne', RCLike.ofReal_one]
      simp
    · rw [hψ_orth i j hij]; simp [hij]
  have hky := hS.sum_re_inner_apply_self_le_sum_eigenvalues
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)) hw_ortho
  have heq : ∑ i : Fin k, RCLike.re (inner 𝕜 (S (w i)) (w i)) = discretePODEnergySum W Q ψ := by
    rw [discretePODEnergySum_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc]
    have hmul : ((c i : ℝ) : 𝕜) * ((c i : ℝ) : 𝕜) = (((c i * c i : ℝ)) : 𝕜) := by push_cast; rfl
    rw [hmul, hc_sq, RCLike.re_ofReal_mul, rayleigh_withLp_cfcSqrt hW Q (ψ i),
      discretePODEnergy_eq_rayleigh hW.isHermitian Q (ψ i)]
  simpa only [heq, Fintype.card_fin] using hky

/-- Leading `k`-mode cumulative energy attainment by `W`-orthonormal POD eigenvectors. -/
theorem discretePODEnergySum_leading_modes_eq [DecidableEq ι] {m k : ℕ}
    {W : Matrix ι ι 𝕜} (hW : W.PosDef) (Q : Matrix ι (Fin m) 𝕜) (hk : k ≤ Fintype.card ι) :
    let S := Matrix.toEuclideanLin (weightedSymmCorrelation W Q)
    let hS : S.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedSymmCorrelation W Q)
    ∃ ψ : Fin k → ι → 𝕜,
      (∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0) ∧
      (∀ i : Fin k, sampleCorrelation Q *ᵥ (W *ᵥ ψ i) =
        ((hS.eigenvalues (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι))
          ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) : 𝕜) • ψ i) ∧
      discretePODEnergySum W Q ψ =
        ∑ j ∈ Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k,
          hS.eigenvalues (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)) j := by
  intro S hS
  let hn := finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)
  let b := hS.eigenvectorBasis hn
  let ψ : Fin k → ι → 𝕜 :=
    fun i ↦ (CFC.sqrt W)⁻¹ *ᵥ (b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).ofLp
  have hunit : IsUnit (CFC.sqrt W).det := isUnit_iff_ne_zero.mpr (cfc_sqrt_det_ne_zero hW)
  have hmul_inv : CFC.sqrt W * (CFC.sqrt W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : (CFC.sqrt W)⁻¹ * CFC.sqrt W = 1 := Matrix.nonsing_inv_mul _ hunit
  have hS_herm : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.2 hW.posSemidef)
  have hsqrt_ψ : ∀ i : Fin k,
      CFC.sqrt W *ᵥ ψ i = (b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).ofLp := fun i ↦ by
    dsimp only [ψ]; rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hψ_ortho : ∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0 := by
    intro i j; rw [← inner_withLp_mulVec_of_sq hS_herm hsq, hsqrt_ψ i, hsqrt_ψ j]
    change inner 𝕜 (b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
      (b ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = _
    rw [orthonormal_iff_ite.mp b.orthonormal]; simp [Fin.ext_iff]
  have hS_apply : ∀ i : Fin k, S (WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i)) =
      ((hS.eigenvalues hn ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) : 𝕜) •
        WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i) := fun i ↦ by
    have htoLp : WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i) = b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
      ext a; exact congr_fun (hsqrt_ψ i) a
    rw [htoLp]; exact hS.apply_eigenvectorBasis hn _
  have hψ_eig : ∀ i : Fin k, sampleCorrelation Q *ᵥ (W *ᵥ ψ i) =
      ((hS.eigenvalues hn ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) : 𝕜) • ψ i := fun i ↦ by
    have h1 := congrArg WithLp.ofLp (hS_apply i)
    change weightedSymmCorrelation W Q *ᵥ (CFC.sqrt W *ᵥ ψ i) =
      ((hS.eigenvalues hn ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℝ) : 𝕜) • (CFC.sqrt W *ᵥ ψ i) at h1
    rw [weightedSymmCorrelation_mulVec_cfcSqrt hW.posSemidef Q (ψ i)] at h1
    have h2 := congrArg ((CFC.sqrt W)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_smul, hsqrt_ψ i] at h2
    exact h2
  refine ⟨ψ, hψ_ortho, hψ_eig, ?_⟩
  rw [discretePODEnergySum_def, sum_filter_lt_eq_sum_fin hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : weightedNormSq W (ψ i) = 1 := by rw [weightedNormSq_def, hψ_ortho i i]; simp
  have hself : inner 𝕜 (WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i))
      (WithLp.toLp 2 (CFC.sqrt W *ᵥ ψ i)) = 1 := by
    rw [inner_withLp_mulVec_of_sq hS_herm hsq, hψ_ortho i i]; simp
  rw [discretePODEnergy_eq_rayleigh hW.isHermitian Q (ψ i), hnorm, inv_one, one_mul,
    ← rayleigh_withLp_cfcSqrt hW Q (ψ i), hS_apply i, inner_smul_left, RCLike.conj_ofReal,
    hself, mul_one, RCLike.ofReal_re]

end MultiModeAndRankTruncation

section ReconstructionOptimality
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The `W`-orthogonal projection of `q` onto the span of `ψ : Fin k → ι → 𝕜`. -/
def weightedOrthogonalProj {k : ℕ} (W : Matrix ι ι 𝕜) (ψ : Fin k → ι → 𝕜) (q : ι → 𝕜) : ι → 𝕜 :=
  ∑ i : Fin k, weightedInner W q (ψ i) • ψ i

theorem weightedOrthogonalProj_def {k : ℕ} (W : Matrix ι ι 𝕜) (ψ : Fin k → ι → 𝕜) (q : ι → 𝕜) :
    weightedOrthogonalProj W ψ q = ∑ i : Fin k, weightedInner W q (ψ i) • ψ i := by rfl

@[simp]
theorem weightedOrthogonalProj_apply {k : ℕ} (W : Matrix ι ι 𝕜) (ψ : Fin k → ι → 𝕜)
    (q : ι → 𝕜) (r : ι) :
    weightedOrthogonalProj W ψ q r = ∑ i : Fin k, weightedInner W q (ψ i) * ψ i r := by
  simp [weightedOrthogonalProj_def]

/-- Sample-mean squared `W`-norm reconstruction error over the `m` columns of `Q`. -/
def meanSqReconstructionError {m k : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (ψ : Fin k → ι → 𝕜) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m,
    weightedNormSq W ((fun r ↦ Q r j) - weightedOrthogonalProj W ψ (fun r ↦ Q r j))

theorem meanSqReconstructionError_def {m k : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (ψ : Fin k → ι → 𝕜) :
    meanSqReconstructionError W Q ψ = (m : ℝ)⁻¹ * ∑ j : Fin m,
      weightedNormSq W ((fun r ↦ Q r j) - weightedOrthogonalProj W ψ (fun r ↦ Q r j)) := by rfl

private lemma weightedInner_sub_left (W : Matrix ι ι 𝕜) (u₁ u₂ v : ι → 𝕜) :
    weightedInner W (u₁ - u₂) v = weightedInner W u₁ v - weightedInner W u₂ v := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, Matrix.mulVec_sub, dotProduct_sub]

private lemma weightedInner_sum_left {α : Type*} (s : Finset α) (W : Matrix ι ι 𝕜)
    (f : α → ι → 𝕜) (v : ι → 𝕜) :
    weightedInner W (∑ a ∈ s, f a) v = ∑ a ∈ s, weightedInner W (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, weightedInner_add_left, ih, Finset.sum_insert ha]

private lemma weightedInner_weightedOrthogonalProj_right {k : ℕ} (W : Matrix ι ι 𝕜)
    (ψ : Fin k → ι → 𝕜) (u q : ι → 𝕜) :
    weightedInner W u (weightedOrthogonalProj W ψ q) =
      ∑ i : Fin k, star (weightedInner W q (ψ i)) * weightedInner W u (ψ i) := by
  simp only [weightedInner_apply, weightedOrthogonalProj_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Pointwise Pythagorean identity for `weightedOrthogonalProj` on a `W`-orthonormal `k`-tuple. -/
theorem weightedNormSq_sub_weightedOrthogonalProj {k : ℕ} {W : Matrix ι ι 𝕜}
    (hW : W.IsHermitian) (ψ : Fin k → ι → 𝕜)
    (hψ : ∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0) (q : ι → 𝕜) :
    weightedNormSq W (q - weightedOrthogonalProj W ψ q) =
      weightedNormSq W q - ∑ i : Fin k, ‖weightedInner W q (ψ i)‖ ^ 2 := by
  have hp_proj : ∀ j : Fin k,
      weightedInner W (weightedOrthogonalProj W ψ q) (ψ j) = weightedInner W q (ψ j) := fun j ↦ by
    rw [weightedOrthogonalProj_def, weightedInner_sum_left, Finset.sum_eq_single j]
    · rw [weightedInner_smul_left, hψ j j]; simp
    · intro i _ hij; rw [weightedInner_smul_left, hψ j i]; simp [hij.symm]
    · simp
  have hres_orth : ∀ j : Fin k,
      weightedInner W (q - weightedOrthogonalProj W ψ q) (ψ j) = 0 := fun j ↦ by
    rw [weightedInner_sub_left, hp_proj j, sub_self]
  have hres_p : weightedInner W (q - weightedOrthogonalProj W ψ q)
      (weightedOrthogonalProj W ψ q) = 0 := by
    rw [weightedInner_weightedOrthogonalProj_right]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hres_orth j, mul_zero]
  have hp_res : weightedInner W (weightedOrthogonalProj W ψ q)
      (q - weightedOrthogonalProj W ψ q) = 0 := by
    rw [← weightedInner_conj_symm hW, hres_p, star_zero]
  have hp_norm : RCLike.re
      (weightedInner W (weightedOrthogonalProj W ψ q) (weightedOrthogonalProj W ψ q)) =
      ∑ i : Fin k, ‖weightedInner W q (ψ i)‖ ^ 2 := by
    rw [weightedInner_weightedOrthogonalProj_right, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_proj i, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hq_decomp : weightedInner W q q =
      weightedInner W (q - weightedOrthogonalProj W ψ q) (q - weightedOrthogonalProj W ψ q) +
        weightedInner W (weightedOrthogonalProj W ψ q) (weightedOrthogonalProj W ψ q) := by
    conv_lhs => rw [(sub_add_cancel q (weightedOrthogonalProj W ψ q)).symm]
    rw [weightedInner_add_left, weightedInner_add_right, weightedInner_add_right, hres_p, hp_res]
    ring
  have hre := congrArg RCLike.re hq_decomp
  rw [map_add, hp_norm] at hre; rw [weightedNormSq_def, weightedNormSq_def]; linarith

/-- Pythagorean sample-mean reconstruction error identity on any `W`-orthonormal `k`-tuple. -/
theorem meanSqReconstructionError_eq_totalEnergy_sub_sum {m k : ℕ} {W : Matrix ι ι 𝕜}
    (hW : W.IsHermitian) (Q : Matrix ι (Fin m) 𝕜) (ψ : Fin k → ι → 𝕜)
    (hψ : ∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0) :
    (∀ q : ι → 𝕜, weightedNormSq W (q - weightedOrthogonalProj W ψ q) =
      weightedNormSq W q - ∑ i : Fin k, ‖weightedInner W q (ψ i)‖ ^ 2) ∧
    meanSqReconstructionError W Q ψ =
      ((m : ℝ)⁻¹ * ∑ j : Fin m, weightedNormSq W (fun r ↦ Q r j)) -
        discretePODEnergySum W Q ψ := by
  refine ⟨weightedNormSq_sub_weightedOrthogonalProj hW ψ hψ, ?_⟩
  have hnorm_one : ∀ i : Fin k, weightedNormSq W (ψ i) = 1 := fun i ↦ by
    rw [weightedNormSq_def, hψ i i]; simp
  have hsum_eq : discretePODEnergySum W Q ψ =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ i : Fin k, ‖weightedInner W (fun r ↦ Q r j) (ψ i)‖ ^ 2 := by
    rw [discretePODEnergySum_def]
    simp_rw [discretePODEnergy_def, hnorm_one, inv_one, one_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [meanSqReconstructionError_def, hsum_eq]
  simp_rw [weightedNormSq_sub_weightedOrthogonalProj hW ψ hψ]
  rw [Finset.sum_sub_distrib, mul_sub]

/-- Minimum mean-square `W`-reconstruction error theorem: for `k ≤ Fintype.card ι` and
positive-definite `W`, there exists a `W`-orthonormal `k`-tuple `ψ_opt` of leading POD modes
minimizing `meanSqReconstructionError W Q` among all `W`-orthonormal `k`-tuples. -/
theorem meanSqReconstructionError_ge_leading_modes {m k : ℕ} {W : Matrix ι ι 𝕜}
    (hW : W.PosDef) (Q : Matrix ι (Fin m) 𝕜) (hk : k ≤ Fintype.card ι) :
    ∃ (ψ_opt : Fin k → ι → 𝕜) (ev : Fin k → ℝ),
      (∀ i j : Fin k, weightedInner W (ψ_opt j) (ψ_opt i) = if i = j then 1 else 0) ∧
      Antitone ev ∧
      (∀ i : Fin k, sampleCorrelation Q *ᵥ (W *ᵥ ψ_opt i) = (ev i : 𝕜) • ψ_opt i) ∧
      discretePODEnergySum W Q ψ_opt = (∑ i : Fin k, ev i) ∧
      ∀ ψ : Fin k → ι → 𝕜,
        (∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0) →
        meanSqReconstructionError W Q ψ_opt ≤ meanSqReconstructionError W Q ψ := by
  classical
  let S := Matrix.toEuclideanLin (weightedSymmCorrelation W Q)
  let hS : S.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedSymmCorrelation W Q)
  let hn := finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)
  obtain ⟨ψ_opt, hψ_opt_orth, hψ_opt_eig, hψ_opt_sum⟩ :=
    discretePODEnergySum_leading_modes_eq hW Q hk
  let ev : Fin k → ℝ := fun i ↦ hS.eigenvalues hn ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  refine ⟨ψ_opt, ev, hψ_opt_orth,
    fun i j hij ↦ hS.eigenvalues_antitone hn (Fin.le_def.mp hij), hψ_opt_eig,
    hψ_opt_sum.trans (sum_filter_lt_eq_sum_fin hk (hS.eigenvalues hn)), fun ψ hψ ↦ ?_⟩
  have hψ_ne : ∀ i : Fin k, ψ i ≠ 0 := fun i h0 ↦ by
    have h1 := hψ i i; rw [h0, weightedInner_zero_left] at h1; simp at h1
  have hψ_orth : ∀ i j : Fin k, i ≠ j → weightedInner W (ψ j) (ψ i) = 0 := fun i j hij ↦ by
    rw [hψ i j]; simp [hij]
  have hbound : discretePODEnergySum W Q ψ ≤ discretePODEnergySum W Q ψ_opt := by
    rw [hψ_opt_sum]; exact discretePODEnergySum_le_sum_eigenvalues hW Q ψ hψ_ne hψ_orth
  have herr_opt := (meanSqReconstructionError_eq_totalEnergy_sub_sum hW.isHermitian Q ψ_opt
    hψ_opt_orth).2
  have herr_ψ := (meanSqReconstructionError_eq_totalEnergy_sub_sum hW.isHermitian Q ψ hψ).2
  linarith

end ReconstructionOptimality

end Papers.arxiv_2206_08995
end
