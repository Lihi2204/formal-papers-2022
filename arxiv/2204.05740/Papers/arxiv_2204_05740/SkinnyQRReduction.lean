module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2204_05740.AdaptiveCrossApprox
public import Papers.arxiv_2204_05740.FredholmTikhonov

/-!
# Skinny QR Reduction, Compressed General-Form Tikhonov, and Range Projector

Formalization of Sections 3.1 and 3.2 of Thomas Mach, Lothar Reichel, and Marc Van Barel,
*Adaptive cross approximation for Tikhonov regularization in general form*, `arXiv:2204.05740v1`:
skinny QR factorization of the adaptive cross approximant, subspace-restricted and compressed
`k × k` general-form Tikhonov minimization, standard-form substitution, and orthogonal range
projection for the modified discrepancy principle.

## Source correspondence

- `paper15.tex`, Section 3.1 (,
  `\eqref{QRfact}`–`\eqref{reduced}`, lines 387–481):
  - Skinny QR and subspace problem (`\eqref{QRfact}`–`\eqref{nullcond2}`):
    `Papers.arxiv_2204_05740.qrmk_eq`, `Papers.arxiv_2204_05740.exists_acaApprox_skinny_qr`,
    `Papers.arxiv_2204_05740.sub_le_finrank_ker_mulVecLin_of_rank_le`,
    `Papers.arxiv_2204_05740.sub_le_finrank_ker_of_rank_le`,
    `Papers.arxiv_2204_05740.sub_le_finrank_ker_acaApprox`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_subspace_eq`,
    `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaSubspaceObj_iff`,
    `Papers.arxiv_2204_05740.mul_qr_of_qrmk`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_subspace_of_isUnit_qr`.
  - Compressed `k × k` QR reduction (`\eqref{LQ}`–`\eqref{tikhonov4}`):
    `Papers.arxiv_2204_05740.exists_thin_qr_reg_factor`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_subspace_eq_compressed_add_orth`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_subspace_iff_compressed`,
    `Papers.arxiv_2204_05740.isMinOn_acaSubspaceObj_iff_compressed`,
    `Papers.arxiv_2204_05740.acaTikhonovSol_subspace_eq_compressed`.
  - Standard-form substitution and lifted minimizer (`\eqref{reduced}`):
    `Papers.arxiv_2204_05740.acaReducedStdSol`,
    `Papers.arxiv_2204_05740.acaReducedSubspaceSol`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_compressed_of_isUnit`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_subspace_of_isUnit_rl`,
    `Papers.arxiv_2204_05740.isMinOn_tikhonovObjective_iff_eq_acaReducedStdSol`,
    `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaReducedStdSol`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_compressed_eq_tikhonovObjective_reduced`,
    `Papers.arxiv_2204_05740.inv_toEuclideanLin_acaReducedStdSol_eq_compressed`,
    `Papers.arxiv_2204_05740.inv_toEuclideanLin_acaReducedStdSol_eq_subspace`,
    `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_range_iff_eq_acaReducedSubspaceSol`,
    `Papers.arxiv_2204_05740.existsUnique_mem_range_isMinOn_acaTikhonovObj`.
- `paper15.tex`, Section 3.2 (, `\eqref{discr2}`,
  lines 496–518):
  `Papers.arxiv_2204_05740.acaColProj`, `Papers.arxiv_2204_05740.isSymm_acaColProj`,
  `Papers.arxiv_2204_05740.acaColProj_mul_self`,
  `Papers.arxiv_2204_05740.inner_acaColProj_sub_eq_zero`,
  `Papers.arxiv_2204_05740.range_acaColProj_toEuclideanLin_eq_range_q`,
  `Papers.arxiv_2204_05740.range_acaColProj_toEuclideanLin_eq`,
  `Papers.arxiv_2204_05740.acaColProj_toEuclideanLin_mem_range`,
  `Papers.arxiv_2204_05740.acaColProj_toEuclideanLin_eq_self_of_mem_range`,
  `Papers.arxiv_2204_05740.norm_subspace_sub_acaColProj_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_eq_dotProduct)
open scoped InnerProductSpace Matrix

section EuclideanNormHelpers

private lemma norm_sq_eq_vecL2NormSq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = vecL2NormSq u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_sq_eq_vecL2NormSq {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq n] (L : Matrix p n ℝ) (x : EuclideanSpace ℝ n) :
    ‖L.toEuclideanLin x‖ ^ 2 = vecL2NormSq (L *ᵥ x.ofLp) :=
  norm_sq_eq_vecL2NormSq _

private lemma transpose_mul_self_of_isUnitaryCols {m ι : Type*} [Fintype m] [DecidableEq ι]
    {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ

private lemma norm_toEuclideanLin_sq_of_isUnitaryCols {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) (z : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [norm_toEuclideanLin_sq_eq_vecL2NormSq, ← dotProduct_transpose_mul_self_mulVec,
    transpose_mul_self_of_isUnitaryCols hQ, one_mulVec, ← vecL2NormSq_eq_dotProduct,
    ← norm_sq_eq_vecL2NormSq]

private lemma norm_toEuclideanLin_of_isUnitaryCols {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {Q : Matrix m ι ℝ} (hQ : Q.IsUnitaryCols) (z : EuclideanSpace ℝ ι) :
    ‖Q.toEuclideanLin z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_toEuclideanLin_sq_of_isUnitaryCols hQ z)

end EuclideanNormHelpers

/-! ### 1. Skinny QR reduction and subspace general-form Tikhonov -/

section SkinnyQRAndSubspace

/-- **Skinny QR factor representation** `M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` obtained from
`M_k = W_c * W_rᵀ`, `W_c = Q_c * R_c`, and `W_r = Q_r * R_r`. -/
theorem qrmk_eq {m n ι : Type*} [Fintype ι]
    {M_k : Matrix m n ℝ} {W_c Q_c : Matrix m ι ℝ} {W_r Q_r : Matrix n ι ℝ}
    {R_c R_r : Matrix ι ι ℝ}
    (hMk : M_k = W_c * W_rᵀ) (hWc : W_c = Q_c * R_c) (hWr : W_r = Q_r * R_r) :
    M_k = Q_c * R_c * R_rᵀ * Q_rᵀ := by
  rw [hMk, hWc, hWr, transpose_mul, ← Matrix.mul_assoc]

/-- **Skinny QR factorization of the `k`-step ACA skeleton approximation**: for `k ≤ m` and
`k ≤ n`, the column and row factor matrices `acaColMatrix A pivots k` and `acaRowMatrix A pivots k`
admit thin QR factorizations `Q_c * R_c` and `Q_r * R_r` with orthonormal columns, upper-triangular
factors with nonnegative diagonals, `acaApprox A pivots k = Q_c * R_c * R_rᵀ * Q_rᵀ`, and
invertible `R_c, R_r` whenever the first `k` ACA pivot values are nonzero. -/
theorem exists_acaApprox_skinny_qr {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (pivots : ℕ → Fin m × Fin n) :
    ∃ (Q_c : Matrix (Fin m) (Fin k) ℝ) (R_c : Matrix (Fin k) (Fin k) ℝ)
      (Q_r : Matrix (Fin n) (Fin k) ℝ) (R_r : Matrix (Fin k) (Fin k) ℝ),
      Q_c.IsUnitaryCols ∧ Q_r.IsUnitaryCols ∧
      R_c.IsUpperTriangular ∧ R_r.IsUpperTriangular ∧
      (∀ j : Fin k, 0 ≤ R_c j j) ∧ (∀ j : Fin k, 0 ≤ R_r j j) ∧
      acaColMatrix A pivots k = Q_c * R_c ∧
      acaRowMatrix A pivots k = Q_r * R_r ∧
      acaApprox A pivots k = Q_c * R_c * R_rᵀ * Q_rᵀ ∧
      ((∀ t < k, acaPivotVal A pivots t ≠ 0) → IsUnit R_c ∧ IsUnit R_r) := by
  obtain ⟨Q_c, R_c, hQc, hRc_tri, hRc_nn, hWc, _⟩ :=
    exists_thin_qr_factorization hkm (acaColMatrix A pivots k)
  obtain ⟨Q_r, R_r, hQr, hRr_tri, hRr_nn, hWr, _⟩ :=
    exists_thin_qr_factorization hkn (acaRowMatrix A pivots k)
  have hMk : acaApprox A pivots k = Q_c * R_c * R_rᵀ * Q_rᵀ :=
    qrmk_eq (acaApprox_eq_colMatrix_mul_rowMatrix_transpose A pivots k) hWc hWr
  refine ⟨Q_c, R_c, Q_r, R_r, hQc, hQr, hRc_tri, hRr_tri, hRc_nn, hRr_nn, hWc, hWr, hMk,
    fun hpiv ↦ ?_⟩
  have hrank : (acaApprox A pivots k).rank = k :=
    rank_acaApprox_eq_of_acaPivotVal_ne_zero A pivots k hpiv
  have hRc_rank : R_c.rank = Fintype.card (Fin k) := by
    have h1 : k ≤ (Q_c * R_c).rank := by
      calc k = (acaApprox A pivots k).rank := hrank.symm
        _ = (Q_c * R_c * (R_rᵀ * Q_rᵀ)).rank := by rw [hMk, Matrix.mul_assoc]
        _ ≤ (Q_c * R_c).rank := rank_mul_le_left _ _
    have h2 : (Q_c * R_c).rank ≤ R_c.rank := rank_mul_le_right Q_c R_c
    have h3 : R_c.rank ≤ k := R_c.rank_le_card_width.trans_eq (Fintype.card_fin k)
    rw [Fintype.card_fin]; omega
  have hRc_unit : IsUnit R_c :=
    mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hRc_rank)
  have hRrT_rank : R_rᵀ.rank = Fintype.card (Fin k) := by
    have h1 : k ≤ (R_rᵀ * Q_rᵀ).rank := by
      calc k = (acaApprox A pivots k).rank := hrank.symm
        _ = (Q_c * R_c * (R_rᵀ * Q_rᵀ)).rank := by rw [hMk, Matrix.mul_assoc]
        _ ≤ (R_rᵀ * Q_rᵀ).rank := rank_mul_le_right _ _
    have h2 : (R_rᵀ * Q_rᵀ).rank ≤ R_rᵀ.rank := rank_mul_le_left R_rᵀ Q_rᵀ
    have h3 : R_rᵀ.rank ≤ k := R_rᵀ.rank_le_card_width.trans_eq (Fintype.card_fin k)
    rw [Fintype.card_fin]; omega
  have hRrT_unit : IsUnit R_rᵀ :=
    mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hRrT_rank)
  have hRr_unit : IsUnit R_r := by
    rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det]
    exact hRrT_unit
  exact ⟨hRc_unit, hRr_unit⟩

/-- **Null-space dimension lower bound (`mulVecLin`)**: any matrix `M : Matrix m n ℝ` of rank at
most `k` has null-space dimension at least `Fintype.card n - k`. -/
theorem sub_le_finrank_ker_mulVecLin_of_rank_le {m n : Type*} [Fintype n] {k : ℕ}
    {M : Matrix m n ℝ} (hrank : M.rank ≤ k) :
    Fintype.card n - k ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card n at hrn
  omega

/-- **Null-space dimension lower bound (`toEuclideanLin`)**: any matrix `M : Matrix m n ℝ` of rank
at most `k` has Euclidean null-space dimension at least `Fintype.card n - k`. -/
theorem sub_le_finrank_ker_of_rank_le {m n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {M : Matrix m n ℝ} (hrank : M.rank ≤ k) :
    Fintype.card n - k ≤ Module.finrank ℝ (LinearMap.ker M.toEuclideanLin) := by
  have hker : LinearMap.ker M.toEuclideanLin =
      (LinearMap.ker M.mulVecLin).comap (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap := by
    ext x
    simp [LinearMap.mem_ker, toLpLin_apply, ← (WithLp.ofLp_injective 2).eq_iff]
  rw [hker, ← LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (n → ℝ)),
    Submodule.map_comap_eq_of_surjective (WithLp.linearEquiv 2 ℝ (n → ℝ)).surjective]
  exact sub_le_finrank_ker_mulVecLin_of_rank_le hrank

/-- **Null-space dimension of the `k`-step ACA approximation**: `acaApprox A pivots k` has
Euclidean null-space dimension at least `Fintype.card n - k`. -/
theorem sub_le_finrank_ker_acaApprox {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    Fintype.card n - k ≤ Module.finrank ℝ (LinearMap.ker (acaApprox A pivots k).toEuclideanLin) :=
  sub_le_finrank_ker_of_rank_le (rank_acaApprox_le A pivots k)

/-- **Subspace-restricted Tikhonov objective identity**: restricting `x = Q_r y` to
`\mathcal{R}(Q_r)` transforms `acaTikhonovObj M_k L g μ (Q_r y)` into
`acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ y`. -/
theorem acaTikhonovObj_subspace_eq {m n p : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] {k : ℕ} (M_k : Matrix m n ℝ) (L : Matrix p n ℝ) (Q_r : Matrix n (Fin k) ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    acaTikhonovObj M_k L g μ (Q_r.toEuclideanLin y) =
      acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ y := by
  rw [acaTikhonovObj_def, acaTikhonovObj_def, toEuclideanLin, toEuclideanLin,
    ← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply, ← toLpLin_mul_same]

/-- **Exact uniqueness criterion for the subspace-restricted Tikhonov problem**: for `0 < μ`,
`y ↦ acaTikhonovObj M_k L g μ (Q_r.toEuclideanLin y)` admits a unique global minimizer on
`EuclideanSpace ℝ (Fin k)` if and only if `HasJointTrivialKernel (M_k * Q_r) (L * Q_r)`
(`ker(M_k Q_r) ∩ ker(L Q_r) = {0}`). -/
theorem existsUnique_isMinOn_acaSubspaceObj_iff {m n p : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] {k : ℕ} (M_k : Matrix m n ℝ) (L : Matrix p n ℝ)
    (Q_r : Matrix n (Fin k) ℝ) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    (∃! y : EuclideanSpace ℝ (Fin k),
      IsMinOn (fun y ↦ acaTikhonovObj M_k L g μ (Q_r.toEuclideanLin y)) Set.univ y) ↔
      HasJointTrivialKernel (M_k * Q_r) (L * Q_r) := by
  have hfun : (fun y ↦ acaTikhonovObj M_k L g μ (Q_r.toEuclideanLin y)) =
      acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ :=
    funext (acaTikhonovObj_subspace_eq M_k L Q_r g μ)
  rw [hfun, existsUnique_isMinOn_acaTikhonovObj_iff _ _ g hμ]

/-- Right-multiplying `M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` by `Q_r` with orthonormal columns yields
`M_k * Q_r = Q_c * R_c * R_rᵀ`. -/
theorem mul_qr_of_qrmk {m n : Type*} [Fintype n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hQr : Q_r.IsUnitaryCols) :
    M_k * Q_r = Q_c * R_c * R_rᵀ := by
  rw [hMk, Matrix.mul_assoc (Q_c * R_c * R_rᵀ) Q_rᵀ Q_r, transpose_mul_self_of_isUnitaryCols hQr,
    Matrix.mul_one]

/-- **Nonsingular triangular QR factors imply trivial subspace joint kernel**: if
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with `Q_c.IsUnitaryCols`, `Q_r.IsUnitaryCols`, `IsUnit R_c`, and
`IsUnit R_r`, then `M_k * Q_r = Q_c * R_c * R_rᵀ`, `(M_k * Q_r).mulVec` is injective, and
`HasJointTrivialKernel (M_k * Q_r) (L * Q_r)` holds for every regularization matrix `L`. -/
theorem hasJointTrivialKernel_subspace_of_isUnit_qr {m n p : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {M_k : Matrix m n ℝ} (L : Matrix p n ℝ)
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols)
    (hRc : IsUnit R_c) (hRr : IsUnit R_r) :
    M_k * Q_r = Q_c * R_c * R_rᵀ ∧
      Function.Injective (M_k * Q_r).mulVec ∧
      HasJointTrivialKernel (M_k * Q_r) (L * Q_r) := by
  have hmul : M_k * Q_r = Q_c * R_c * R_rᵀ := mul_qr_of_qrmk hMk hQr
  have hRrT : IsUnit R_rᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hRr
  have hcore_det : IsUnit (R_c * R_rᵀ).det :=
    (isUnit_iff_isUnit_det _).mp (hRc.mul hRrT)
  have hinj : Function.Injective (M_k * Q_r).mulVec := fun y₁ y₂ hy ↦ by
    simp only [hmul, Matrix.mul_assoc, ← mulVec_mulVec] at hy
    have hcore_eq : (R_c * R_rᵀ) *ᵥ y₁ = (R_c * R_rᵀ) *ᵥ y₂ := by
      simpa only [mulVec_mulVec] using hQc.mulVec_injective hy
    calc y₁ = ((R_c * R_rᵀ)⁻¹ * (R_c * R_rᵀ)) *ᵥ y₁ := by
          rw [nonsing_inv_mul _ hcore_det, one_mulVec]
      _ = (R_c * R_rᵀ)⁻¹ *ᵥ ((R_c * R_rᵀ) *ᵥ y₁) := (mulVec_mulVec _ _ _).symm
      _ = (R_c * R_rᵀ)⁻¹ *ᵥ ((R_c * R_rᵀ) *ᵥ y₂) := by rw [hcore_eq]
      _ = ((R_c * R_rᵀ)⁻¹ * (R_c * R_rᵀ)) *ᵥ y₂ := mulVec_mulVec _ _ _
      _ = y₂ := by rw [nonsing_inv_mul _ hcore_det, one_mulVec]
  exact ⟨hmul, hinj, HasJointTrivialKernel.of_left_injective (L * Q_r) hinj⟩

end SkinnyQRAndSubspace

section CompressedQR

/-- **Thin QR factorization of the subspace-projected regularization operator**: for `k ≤ p`,
`L * Q_r` admits a thin QR factorization `Q_L * R_L` with orthonormal columns `Q_L` and
upper-triangular `R_L` having nonnegative diagonal entries. -/
theorem exists_thin_qr_reg_factor {p n k : ℕ} (hkp : k ≤ p)
    (L : Matrix (Fin p) (Fin n) ℝ) (Q_r : Matrix (Fin n) (Fin k) ℝ) :
    ∃ (Q_L : Matrix (Fin p) (Fin k) ℝ) (R_L : Matrix (Fin k) (Fin k) ℝ),
      Q_L.IsUnitaryCols ∧ R_L.IsUpperTriangular ∧
      (∀ j : Fin k, 0 ≤ R_L j j) ∧ L * Q_r = Q_L * R_L := by
  obtain ⟨Q_L, R_L, hQL, hRL_tri, hRL_nn, hLQ, _⟩ := exists_thin_qr_factorization hkp (L * Q_r)
  exact ⟨Q_L, R_L, hQL, hRL_tri, hRL_nn, hLQ⟩

/-- **Pythagorean decomposition into the compressed `k × k` Tikhonov problem**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `L * Q_r = Q_L * R_L` with `Q_c, Q_r, Q_L` having orthonormal
columns, the subspace objective splits into the `k × k` compressed Tikhonov objective plus the
constant orthogonal residual `‖(1 - Q_c * Q_cᵀ) g‖²`. -/
theorem acaTikhonovObj_subspace_eq_compressed_add_orth {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ y =
      acaTikhonovObj (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ y +
        ‖(1 - Q_c * Q_cᵀ).toEuclideanLin g‖ ^ 2 := by
  have hmul : M_k * Q_r = Q_c * (R_c * R_rᵀ) := by
    rw [← Matrix.mul_assoc]; exact mul_qr_of_qrmk hMk hQr
  let w : EuclideanSpace ℝ (Fin k) := (R_c * R_rᵀ).toEuclideanLin y - Q_cᵀ.toEuclideanLin g
  have hsplit : (M_k * Q_r).toEuclideanLin y - g =
      Q_c.toEuclideanLin w - (1 - Q_c * Q_cᵀ).toEuclideanLin g := by
    dsimp [w]
    simp only [hmul, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply, toLpLin_one, LinearMap.id_apply]
    abel
  have hQc_orth : Q_cᴴ * (1 - Q_c * Q_cᵀ) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      transpose_mul_self_of_isUnitaryCols hQc, Matrix.one_mul, sub_self]
  have hinner : ⟪Q_c.toEuclideanLin w, (1 - Q_c * Q_cᵀ).toEuclideanLin g⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hQc_orth, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hres : ‖(M_k * Q_r).toEuclideanLin y - g‖ ^ 2 =
      ‖w‖ ^ 2 + ‖(1 - Q_c * Q_cᵀ).toEuclideanLin g‖ ^ 2 := by
    rw [hsplit, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
        (by rw [inner_neg_right, hinner, neg_zero]),
      norm_neg, ← sq, ← sq, norm_toEuclideanLin_sq_of_isUnitaryCols hQc w]
  have hreg : ‖(L * Q_r).toEuclideanLin y‖ ^ 2 = ‖R_L.toEuclideanLin y‖ ^ 2 := by
    rw [hLQ, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact norm_toEuclideanLin_sq_of_isUnitaryCols hQL (R_L.toEuclideanLin y)
  rw [acaTikhonovObj_def, acaTikhonovObj_def, hres, hreg]; dsimp [w]; ring

/-- **Equivalence of trivial joint kernel under QR compression**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` and `L * Q_r = Q_L * R_L` with `Q_c, Q_r, Q_L` having orthonormal
columns, `HasJointTrivialKernel (M_k * Q_r) (L * Q_r)` holds iff
`HasJointTrivialKernel (R_c * R_rᵀ) R_L` holds. -/
theorem hasJointTrivialKernel_subspace_iff_compressed {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols) :
    HasJointTrivialKernel (M_k * Q_r) (L * Q_r) ↔ HasJointTrivialKernel (R_c * R_rᵀ) R_L := by
  have hmul : M_k * Q_r = Q_c * (R_c * R_rᵀ) := by
    rw [← Matrix.mul_assoc]; exact mul_qr_of_qrmk hMk hQr
  have hM0 : ∀ v : Fin k → ℝ, (M_k * Q_r) *ᵥ v = 0 ↔ (R_c * R_rᵀ) *ᵥ v = 0 := fun v ↦ by
    rw [hmul, ← mulVec_mulVec]
    exact ⟨fun hv ↦ hQc.mulVec_injective (hv.trans (mulVec_zero Q_c).symm),
      fun hv ↦ by rw [hv, mulVec_zero]⟩
  have hL0 : ∀ v : Fin k → ℝ, (L * Q_r) *ᵥ v = 0 ↔ R_L *ᵥ v = 0 := fun v ↦ by
    rw [hLQ, ← mulVec_mulVec]
    exact ⟨fun hv ↦ hQL.mulVec_injective (hv.trans (mulVec_zero Q_L).symm),
      fun hv ↦ by rw [hv, mulVec_zero]⟩
  simp only [hasJointTrivialKernel_iff, hM0, hL0]

/-- **Equivalence of global minimizers under QR compression**: `y` minimizes the subspace Tikhonov
objective `acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ` iff `y` minimizes the `k × k` compressed
objective `acaTikhonovObj (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ`. -/
theorem isMinOn_acaSubspaceObj_iff_compressed {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ) Set.univ y ↔
      IsMinOn (acaTikhonovObj (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ) Set.univ y := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  refine ⟨fun h y' ↦ ?_, fun h y' ↦ ?_⟩
  · have hy := h y'
    rw [acaTikhonovObj_subspace_eq_compressed_add_orth hMk hLQ hQc hQr hQL g μ y,
      acaTikhonovObj_subspace_eq_compressed_add_orth hMk hLQ hQc hQr hQL g μ y'] at hy
    linarith
  · have hy := h y'
    rw [acaTikhonovObj_subspace_eq_compressed_add_orth hMk hLQ hQc hQr hQL g μ y,
      acaTikhonovObj_subspace_eq_compressed_add_orth hMk hLQ hQc hQr hQL g μ y']
    linarith

/-- **Closed-form solution equality under QR compression**: under `0 < μ` and
`HasJointTrivialKernel (M_k * Q_r) (L * Q_r)`, the `n × k` subspace Tikhonov solution equals the
`k × k` compressed Tikhonov solution. -/
theorem acaTikhonovSol_subspace_eq_compressed {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hker : HasJointTrivialKernel (M_k * Q_r) (L * Q_r))
    (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ =
      acaTikhonovSol (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ := by
  have hker_comp := (hasJointTrivialKernel_subspace_iff_compressed hMk hLQ hQc hQr hQL).mp hker
  have hmin := isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g
  have hmin_comp := (isMinOn_acaSubspaceObj_iff_compressed hMk hLQ hQc hQr hQL g μ _).mp hmin
  exact (isMinOn_acaTikhonovObj_iff_eq_sol hker_comp hμ _ _).mp hmin_comp

end CompressedQR

section StandardFormReduction

/-- **Reduced `k × k` standard-form Tikhonov solution**
`z_μ = ((R_c * R_rᵀ * R_L⁻¹).tikhonovMatrix μ) (Q_cᵀ g)` obtained via `z = R_L y`. -/
noncomputable def acaReducedStdSol {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ) (Q_c : Matrix m (Fin k) ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) : EuclideanSpace ℝ (Fin k) :=
  ((R_c * R_rᵀ * R_L⁻¹).tikhonovMatrix μ).toEuclideanLin (Q_cᵀ.toEuclideanLin g)

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaReducedStdSol`. -/
theorem acaReducedStdSol_def {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ) (Q_c : Matrix m (Fin k) ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaReducedStdSol R_c R_r R_L Q_c g μ =
      ((R_c * R_rᵀ * R_L⁻¹).tikhonovMatrix μ).toEuclideanLin (Q_cᵀ.toEuclideanLin g) := by rfl

/-- At `g = 0`, `Papers.arxiv_2204_05740.acaReducedStdSol` evaluates to `0`. -/
@[simp, grind =] theorem acaReducedStdSol_zero_rhs {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ) (Q_c : Matrix m (Fin k) ℝ) (μ : ℝ) :
    acaReducedStdSol R_c R_r R_L Q_c 0 μ = 0 := by simp [acaReducedStdSol_def]

/-- **Lifted subspace approximate Tikhonov solution**
`x̃_μ = Q_r (R_L⁻¹ z_μ) ∈ \mathcal{R}(Q_r)` reconstructed from `acaReducedStdSol`. -/
noncomputable def acaReducedSubspaceSol {m n : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Q_r : Matrix n (Fin k) ℝ) (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ)
    (Q_c : Matrix m (Fin k) ℝ) (g : EuclideanSpace ℝ m) (μ : ℝ) : EuclideanSpace ℝ n :=
  Q_r.toEuclideanLin (R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ))

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaReducedSubspaceSol`. -/
theorem acaReducedSubspaceSol_def {m n : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Q_r : Matrix n (Fin k) ℝ) (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ)
    (Q_c : Matrix m (Fin k) ℝ) (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ =
      Q_r.toEuclideanLin (R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ)) := by rfl

/-- At `g = 0`, `Papers.arxiv_2204_05740.acaReducedSubspaceSol` evaluates to `0`. -/
@[simp, grind =] theorem acaReducedSubspaceSol_zero_rhs {m n : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (Q_r : Matrix n (Fin k) ℝ) (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ)
    (Q_c : Matrix m (Fin k) ℝ) (μ : ℝ) :
    acaReducedSubspaceSol Q_r R_c R_r R_L Q_c 0 μ = 0 := by simp [acaReducedSubspaceSol_def]

/-- When `R_L` is nonsingular (`IsUnit R_L`), `HasJointTrivialKernel (R_c * R_rᵀ) R_L` holds. -/
theorem hasJointTrivialKernel_compressed_of_isUnit {k : ℕ}
    (R_c R_r : Matrix (Fin k) (Fin k) ℝ) {R_L : Matrix (Fin k) (Fin k) ℝ} (hRL : IsUnit R_L) :
    HasJointTrivialKernel (R_c * R_rᵀ) R_L := by
  have hdet : IsUnit R_L.det := (isUnit_iff_isUnit_det _).mp hRL
  refine HasJointTrivialKernel.of_right_injective (R_c * R_rᵀ) (fun y₁ y₂ hy ↦ ?_)
  calc y₁ = (R_L⁻¹ * R_L) *ᵥ y₁ := by rw [nonsing_inv_mul _ hdet, one_mulVec]
    _ = R_L⁻¹ *ᵥ (R_L *ᵥ y₁) := (mulVec_mulVec _ _ _).symm
    _ = R_L⁻¹ *ᵥ (R_L *ᵥ y₂) := by rw [hy]
    _ = (R_L⁻¹ * R_L) *ᵥ y₂ := mulVec_mulVec _ _ _
    _ = y₂ := by rw [nonsing_inv_mul _ hdet, one_mulVec]

/-- When `R_L` is nonsingular (`IsUnit R_L`) in the QR factorization `L * Q_r = Q_L * R_L`,
`HasJointTrivialKernel (M_k * Q_r) (L * Q_r)` holds automatically. -/
theorem hasJointTrivialKernel_subspace_of_isUnit_rl {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRL : IsUnit R_L) : HasJointTrivialKernel (M_k * Q_r) (L * Q_r) :=
  (hasJointTrivialKernel_subspace_iff_compressed hMk hLQ hQc hQr hQL).mpr
    (hasJointTrivialKernel_compressed_of_isUnit R_c R_r hRL)

/-- Global minimizer characterization of `acaReducedStdSol` for the standard-form reduced
Tikhonov objective `(R_c * R_rᵀ * R_L⁻¹).tikhonovObjective (Q_cᵀ.toEuclideanLin g) μ`. -/
theorem isMinOn_tikhonovObjective_iff_eq_acaReducedStdSol {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ) (Q_c : Matrix m (Fin k) ℝ)
    (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) (z : EuclideanSpace ℝ (Fin k)) :
    IsMinOn ((R_c * R_rᵀ * R_L⁻¹).tikhonovObjective (Q_cᵀ.toEuclideanLin g) μ) Set.univ z ↔
      z = acaReducedStdSol R_c R_r R_L Q_c g μ := by
  let A_red := R_c * R_rᵀ * R_L⁻¹
  let b_red := Q_cᵀ.toEuclideanLin g
  have hleast := isLeast_tikhonovObjective A_red b_red hμ
  rw [isMinOn_univ_iff]
  refine ⟨fun hz ↦ ?_, fun hz w ↦ ?_⟩
  · have hle1 := hz (acaReducedStdSol R_c R_r R_L Q_c g μ)
    have hle2 : A_red.tikhonovObjective b_red μ (acaReducedStdSol R_c R_r R_L Q_c g μ) ≤
        A_red.tikhonovObjective b_red μ z := by
      rw [acaReducedStdSol_def]; exact hleast.2 ⟨z, rfl⟩
    exact (tikhonovObjective_eq_iff A_red b_red hμ z).mp (le_antisymm hle1 hle2)
  · rw [hz, acaReducedStdSol_def]; exact hleast.2 ⟨w, rfl⟩

/-- For `0 < μ`, `acaReducedStdSol R_c R_r R_L Q_c g μ` is the unique global minimizer of the
reduced `k × k` standard-form Tikhonov objective. -/
theorem existsUnique_isMinOn_acaReducedStdSol {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ) (Q_c : Matrix m (Fin k) ℝ)
    (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    ∃! z : EuclideanSpace ℝ (Fin k),
      IsMinOn ((R_c * R_rᵀ * R_L⁻¹).tikhonovObjective (Q_cᵀ.toEuclideanLin g) μ) Set.univ z :=
  ⟨acaReducedStdSol R_c R_r R_L Q_c g μ,
    (isMinOn_tikhonovObjective_iff_eq_acaReducedStdSol R_c R_r R_L Q_c g hμ _).mpr rfl,
    fun _ hz ↦ (isMinOn_tikhonovObjective_iff_eq_acaReducedStdSol R_c R_r R_L Q_c g hμ _).mp hz⟩

/-- **Standard-form substitution identity** (`z = R_L y`): when `IsUnit R_L`, the compressed
general-form objective at `y` equals the reduced standard-form objective at
`R_L.toEuclideanLin y`. -/
theorem acaTikhonovObj_compressed_eq_tikhonovObjective_reduced {k : ℕ}
    (R_c R_r : Matrix (Fin k) (Fin k) ℝ) {R_L : Matrix (Fin k) (Fin k) ℝ} (hRL : IsUnit R_L)
    (b : EuclideanSpace ℝ (Fin k)) (μ : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    acaTikhonovObj (R_c * R_rᵀ) R_L b μ y =
      (R_c * R_rᵀ * R_L⁻¹).tikhonovObjective b μ (R_L.toEuclideanLin y) := by
  have hdet : IsUnit R_L.det := (isUnit_iff_isUnit_det _).mp hRL
  rw [acaTikhonovObj_def, tikhonovObjective_def, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, Matrix.mul_assoc (R_c * R_rᵀ) R_L⁻¹ R_L, nonsing_inv_mul _ hdet,
    Matrix.mul_one]

/-- **Back-substitution recovery of the compressed Tikhonov solution**: when `IsUnit R_L` and
`0 < μ`, `R_L⁻¹ z_μ = acaTikhonovSol (R_c * R_rᵀ) R_L (Q_cᵀ g) μ`. -/
theorem inv_toEuclideanLin_acaReducedStdSol_eq_compressed {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (R_c R_r : Matrix (Fin k) (Fin k) ℝ) {R_L : Matrix (Fin k) (Fin k) ℝ}
    (hRL : IsUnit R_L) (Q_c : Matrix m (Fin k) ℝ) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ) =
      acaTikhonovSol (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ := by
  have hdet : IsUnit R_L.det := (isUnit_iff_isUnit_det _).mp hRL
  let z_μ := acaReducedStdSol R_c R_r R_L Q_c g μ
  let y_μ := R_L⁻¹.toEuclideanLin z_μ
  have hRy : R_L.toEuclideanLin y_μ = z_μ := by
    dsimp [y_μ]
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv _ hdet,
      toLpLin_one, LinearMap.id_apply]
  have hz_min := (isMinOn_tikhonovObjective_iff_eq_acaReducedStdSol R_c R_r R_L Q_c g hμ z_μ).mpr
    rfl
  have hy_min :
      IsMinOn (acaTikhonovObj (R_c * R_rᵀ) R_L (Q_cᵀ.toEuclideanLin g) μ) Set.univ y_μ := by
    rw [isMinOn_univ_iff]; intro y
    rw [acaTikhonovObj_compressed_eq_tikhonovObjective_reduced R_c R_r hRL _ μ y_μ,
      acaTikhonovObj_compressed_eq_tikhonovObjective_reduced R_c R_r hRL _ μ y, hRy]
    exact isMinOn_univ_iff.mp hz_min (R_L.toEuclideanLin y)
  exact (isMinOn_acaTikhonovObj_iff_eq_sol
    (hasJointTrivialKernel_compressed_of_isUnit R_c R_r hRL) hμ _ y_μ).mp hy_min

/-- **Back-substitution recovery of the subspace Tikhonov solution**: under `IsUnit R_L` and
`0 < μ`, `R_L⁻¹ z_μ = acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ`. -/
theorem inv_toEuclideanLin_acaReducedStdSol_eq_subspace {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype p] {k : ℕ} {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRL : IsUnit R_L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ) =
      acaTikhonovSol (M_k * Q_r) (L * Q_r) g μ := by
  rw [inv_toEuclideanLin_acaReducedStdSol_eq_compressed R_c R_r hRL Q_c g hμ]
  exact (acaTikhonovSol_subspace_eq_compressed hMk hLQ hQc hQr hQL
    (hasJointTrivialKernel_subspace_of_isUnit_rl hMk hLQ hQc hQr hQL hRL) g hμ).symm

/-- **Exact subspace optimality characterization of `acaReducedSubspaceSol`**: when `IsUnit R_L`
and `0 < μ`, `x ∈ Set.range Q_r.toEuclideanLin` minimizes `acaTikhonovObj M_k L g μ` over
`Set.range Q_r.toEuclideanLin` iff `x = acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ`. -/
theorem isMinOn_acaTikhonovObj_range_iff_eq_acaReducedSubspaceSol {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] {k : ℕ}
    {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRL : IsUnit R_L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ n) :
    (x ∈ Set.range Q_r.toEuclideanLin ∧
      IsMinOn (acaTikhonovObj M_k L g μ) (Set.range Q_r.toEuclideanLin) x) ↔
      x = acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ := by
  have hker := hasJointTrivialKernel_subspace_of_isUnit_rl hMk hLQ hQc hQr hQL hRL
  have hy_eq := inv_toEuclideanLin_acaReducedStdSol_eq_subspace hMk hLQ hQc hQr hQL hRL g hμ
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨y, rfl⟩, hmin⟩
    have hy_min : IsMinOn (acaTikhonovObj (M_k * Q_r) (L * Q_r) g μ) Set.univ y := by
      rw [isMinOn_univ_iff]; intro y'
      rw [← acaTikhonovObj_subspace_eq, ← acaTikhonovObj_subspace_eq]
      exact hmin ⟨y', rfl⟩
    have hy_sol : y = R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ) := by
      rw [hy_eq]; exact (isMinOn_acaTikhonovObj_iff_eq_sol hker hμ g y).mp hy_min
    rw [acaReducedSubspaceSol_def, hy_sol]
  · rw [hx, acaReducedSubspaceSol_def]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨y', rfl⟩
    change acaTikhonovObj M_k L g μ
        (Q_r.toEuclideanLin (R_L⁻¹.toEuclideanLin (acaReducedStdSol R_c R_r R_L Q_c g μ))) ≤
      acaTikhonovObj M_k L g μ (Q_r.toEuclideanLin y')
    rw [acaTikhonovObj_subspace_eq M_k L Q_r, acaTikhonovObj_subspace_eq M_k L Q_r, hy_eq]
    exact isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g) y'

/-- **Unique subspace minimizer over `\mathcal{R}(Q_r)`**: under `IsUnit R_L` and `0 < μ`, there
exists a unique vector in `Set.range Q_r.toEuclideanLin` minimizing `acaTikhonovObj M_k L g μ` over
`Set.range Q_r.toEuclideanLin`. -/
theorem existsUnique_mem_range_isMinOn_acaTikhonovObj {m n p : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p] {k : ℕ}
    {M_k : Matrix m n ℝ} {L : Matrix p n ℝ}
    {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ} {Q_L : Matrix p (Fin k) ℝ}
    {R_c R_r R_L : Matrix (Fin k) (Fin k) ℝ}
    (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ) (hLQ : L * Q_r = Q_L * R_L)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hQL : Q_L.IsUnitaryCols)
    (hRL : IsUnit R_L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    ∃! x : EuclideanSpace ℝ n,
      x ∈ Set.range Q_r.toEuclideanLin ∧
        IsMinOn (acaTikhonovObj M_k L g μ) (Set.range Q_r.toEuclideanLin) x := by
  classical
  have hiff := isMinOn_acaTikhonovObj_range_iff_eq_acaReducedSubspaceSol hMk hLQ hQc hQr hQL hRL g
    hμ
  exact ⟨acaReducedSubspaceSol Q_r R_c R_r R_L Q_c g μ, (hiff _).mpr rfl, fun _ hx ↦ (hiff _).mp hx⟩

end StandardFormReduction

/-! ### 2. Orthogonal projector onto `\mathcal{R}(M_k)` for the discrepancy principle -/

section DiscrepancyProjector

/-- **Column-space projector matrix** `Q_c * Q_cᵀ : Matrix m m ℝ` built from the skinny-QR column
factor `Q_c : Matrix m (Fin k) ℝ`. -/
def acaColProj {m : Type*} {k : ℕ} (Q_c : Matrix m (Fin k) ℝ) : Matrix m m ℝ := Q_c * Q_cᵀ

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaColProj`. -/
theorem acaColProj_def {m : Type*} {k : ℕ} (Q_c : Matrix m (Fin k) ℝ) :
    acaColProj Q_c = Q_c * Q_cᵀ := by rfl

/-- At `Q_c = 0`, `Papers.arxiv_2204_05740.acaColProj` is zero. -/
@[simp, grind =] theorem acaColProj_zero {m : Type*} {k : ℕ} :
    acaColProj (0 : Matrix m (Fin k) ℝ) = 0 := by simp [acaColProj_def]

/-- `Papers.arxiv_2204_05740.acaColProj Q_c` is symmetric under transposition for every `Q_c`. -/
@[simp, grind =] theorem acaColProj_transpose {m : Type*} {k : ℕ} (Q_c : Matrix m (Fin k) ℝ) :
    (acaColProj Q_c)ᵀ = acaColProj Q_c := by
  rw [acaColProj_def, transpose_mul, transpose_transpose]

/-- `Papers.arxiv_2204_05740.acaColProj Q_c` is a symmetric matrix (`IsSymm`). -/
theorem isSymm_acaColProj {m : Type*} {k : ℕ} (Q_c : Matrix m (Fin k) ℝ) :
    (acaColProj Q_c).IsSymm := acaColProj_transpose Q_c

/-- **Idempotence of `acaColProj`**: when `Q_c.IsUnitaryCols`,
`acaColProj Q_c * acaColProj Q_c = acaColProj Q_c`. -/
theorem acaColProj_mul_self {m : Type*} [Fintype m] {k : ℕ} {Q_c : Matrix m (Fin k) ℝ}
    (hQc : Q_c.IsUnitaryCols) : acaColProj Q_c * acaColProj Q_c = acaColProj Q_c := by
  rw [acaColProj_def, Matrix.mul_assoc Q_c Q_cᵀ (Q_c * Q_cᵀ), ← Matrix.mul_assoc Q_cᵀ Q_c Q_cᵀ,
    transpose_mul_self_of_isUnitaryCols hQc, Matrix.one_mul]

/-- **Orthogonality of projection and residual**: when `Q_c.IsUnitaryCols`, the projected vector
`(acaColProj Q_c) g` is orthogonal to its residual `g - (acaColProj Q_c) g`. -/
theorem inner_acaColProj_sub_eq_zero {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Q_c : Matrix m (Fin k) ℝ} (hQc : Q_c.IsUnitaryCols) (g : EuclideanSpace ℝ m) :
    ⟪(acaColProj Q_c).toEuclideanLin g, g - (acaColProj Q_c).toEuclideanLin g⟫_ℝ = 0 := by
  have hsub : g - (acaColProj Q_c).toEuclideanLin g = (1 - acaColProj Q_c).toEuclideanLin g := by
    simp [toEuclideanLin, toLpLin_one]
  have horth : (acaColProj Q_c)ᴴ * (1 - acaColProj Q_c) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, acaColProj_transpose, Matrix.mul_sub,
      Matrix.mul_one, acaColProj_mul_self hQc, sub_self]
  rw [hsub, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, horth, map_zero,
    LinearMap.zero_apply, inner_zero_right]

/-- When `Q_c.IsUnitaryCols`, the Euclidean range of `acaColProj Q_c` equals the Euclidean range of
`Q_c`. -/
theorem range_acaColProj_toEuclideanLin_eq_range_q {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {Q_c : Matrix m (Fin k) ℝ} (hQc : Q_c.IsUnitaryCols) :
    LinearMap.range (acaColProj Q_c).toEuclideanLin = LinearMap.range Q_c.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨Q_cᵀ.toEuclideanLin g, by
      rw [acaColProj_def, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨Q_c.toEuclideanLin z, ?_⟩
    rw [acaColProj_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_assoc, transpose_mul_self_of_isUnitaryCols hQc, Matrix.mul_one]

/-- **Exact range identity `\mathcal{R}(Q_c Q_cᵀ) = \mathcal{R}(M_k)`**: when
`M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with `Q_c.IsUnitaryCols`, `Q_r.IsUnitaryCols`, `IsUnit R_c`, and
`IsUnit R_r`, the orthogonal projector `acaColProj Q_c` has exact Euclidean range
`LinearMap.range M_k.toEuclideanLin`. -/
theorem range_acaColProj_toEuclideanLin_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ} (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hRc : IsUnit R_c) (hRr : IsUnit R_r) :
    LinearMap.range (acaColProj Q_c).toEuclideanLin = LinearMap.range M_k.toEuclideanLin := by
  rw [range_acaColProj_toEuclideanLin_eq_range_q hQc]
  have hmul : M_k * Q_r = Q_c * (R_c * R_rᵀ) := by
    rw [← Matrix.mul_assoc]; exact mul_qr_of_qrmk hMk hQr
  have hRrT : IsUnit R_rᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact hRr
  have hcore_det : IsUnit (R_c * R_rᵀ).det := (isUnit_iff_isUnit_det _).mp (hRc.mul hRrT)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨Q_r.toEuclideanLin ((R_c * R_rᵀ)⁻¹.toEuclideanLin z), ?_⟩
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hmul, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, Matrix.mul_assoc, mul_nonsing_inv _ hcore_det, Matrix.mul_one]
  · rintro _ ⟨x, rfl⟩
    refine ⟨(R_c * R_rᵀ * Q_rᵀ).toEuclideanLin x, ?_⟩
    rw [hMk, Matrix.mul_assoc Q_c R_c R_rᵀ, Matrix.mul_assoc Q_c (R_c * R_rᵀ) Q_rᵀ]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- For every vector `gHat : EuclideanSpace ℝ m`, `(acaColProj Q_c).toEuclideanLin gHat` lies in
`LinearMap.range M_k.toEuclideanLin` whenever `Q_c, Q_r` have orthonormal columns and `R_c, R_r`
are invertible. -/
theorem acaColProj_toEuclideanLin_mem_range {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ} (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hRc : IsUnit R_c) (hRr : IsUnit R_r)
    (gHat : EuclideanSpace ℝ m) :
    (acaColProj Q_c).toEuclideanLin gHat ∈ LinearMap.range M_k.toEuclideanLin := by
  rw [← range_acaColProj_toEuclideanLin_eq hMk hQc hQr hRc hRr]
  exact LinearMap.mem_range_self _ gHat

/-- **Fixed-point property on `\mathcal{R}(M_k)`**: when `M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with
`Q_c.IsUnitaryCols`, `Q_r.IsUnitaryCols`, `IsUnit R_c`, and `IsUnit R_r`, every vector
`x ∈ LinearMap.range M_k.toEuclideanLin` is fixed by `(acaColProj Q_c).toEuclideanLin`. -/
theorem acaColProj_toEuclideanLin_eq_self_of_mem_range {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ} (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols) (hRc : IsUnit R_c) (hRr : IsUnit R_r)
    {x : EuclideanSpace ℝ m} (hx : x ∈ LinearMap.range M_k.toEuclideanLin) :
    (acaColProj Q_c).toEuclideanLin x = x := by
  rw [← range_acaColProj_toEuclideanLin_eq hMk hQc hQr hRc hRr] at hx
  rcases hx with ⟨y, rfl⟩
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, acaColProj_mul_self hQc]

/-- **Compressed discrepancy residual norm identity**: when `M_k = Q_c * R_c * R_rᵀ * Q_rᵀ` with
`Q_c.IsUnitaryCols` and `Q_r.IsUnitaryCols`, the projected discrepancy norm
`‖M_k (Q_r y) - (Q_c Q_cᵀ) g‖` equals the `k`-dimensional residual norm
`‖(R_c R_rᵀ) y - Q_cᵀ g‖`. -/
theorem norm_subspace_sub_acaColProj_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ}
    {M_k : Matrix m n ℝ} {Q_c : Matrix m (Fin k) ℝ} {Q_r : Matrix n (Fin k) ℝ}
    {R_c R_r : Matrix (Fin k) (Fin k) ℝ} (hMk : M_k = Q_c * R_c * R_rᵀ * Q_rᵀ)
    (hQc : Q_c.IsUnitaryCols) (hQr : Q_r.IsUnitaryCols)
    (g : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ (Fin k)) :
    ‖M_k.toEuclideanLin (Q_r.toEuclideanLin y) - (acaColProj Q_c).toEuclideanLin g‖ =
      ‖(R_c * R_rᵀ).toEuclideanLin y - Q_cᵀ.toEuclideanLin g‖ := by
  have hmul : M_k * Q_r = Q_c * (R_c * R_rᵀ) := by
    rw [← Matrix.mul_assoc]; exact mul_qr_of_qrmk hMk hQr
  have hvec : M_k.toEuclideanLin (Q_r.toEuclideanLin y) - (acaColProj Q_c).toEuclideanLin g =
      Q_c.toEuclideanLin ((R_c * R_rᵀ).toEuclideanLin y - Q_cᵀ.toEuclideanLin g) := by
    rw [acaColProj_def, map_sub]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hmul]
  rw [hvec, norm_toEuclideanLin_of_isUnitaryCols hQc]

end DiscrepancyProjector

end Papers.arxiv_2204_05740
