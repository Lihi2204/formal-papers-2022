module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Díaz de Alba, Luisa Fermo,
   Federica Pes, Giuseppe Rodriguez, "Regularized minimal-norm solution of an overdetermined
   system of first kind integral equations", arXiv:2201.12054, https://arxiv.org/abs/2201.12054,
   DOI: https://doi.org/10.1007/s11075-022-01282-2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MorozovDiscrepancy
public import Papers.arxiv_2201_12054.MinimalNormMethod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Regularized Minimal-Norm Solution via Singular Systems and Truncated Eigendecomposition

Formalization of Section 4 (, lines 851–1170) and Section 5's noise
scaling (, `\eqref{noise}`, lines 1184–1197) of `arXiv:2201.12054v1`:
* Singular system & Theorem 4.1 (, `\eqref{etaort}`, `\eqref{etaort2}`):
  `blockOrthoRiesz`, `blockOrthoCoeff`, `blockOrthoRiesz_eq_doubleSum`,
  `blockOrthoRiesz_singularSystem_of_posPrefix`, `minNormSol_eq_sum_blockOrthoRiesz_of_posCutoff`,
  `minNormSol_eq_sum_blockOrthoRiesz_and_singularSystem`.
* Square-root factor `L` & reduced matrix `Ĝ` (`\eqref{normfc}`): `blockSqrtFactor`,
  `blockReducedMatrix`, `blockReducedMatrix_mul_transpose`,
  `norm_minNormSol_and_blockReducedMatrix_system`,
  `blockReducedMatrix_cond_sq_eq_blockGramMatrix_cond`.
* TEIG & variational optimality (`\eqref{freg}`, `\eqref{truncated}`): `blockTeigCoeff`,
  `blockTruncGram`, `blockTeigSol`, `blockTeigSol_eq_sum_blockOrthoRiesz`,
  `blockTeigCoeff_eq_pseudoinverse_and_penrose`, `blockTeigSol_eq_doubleSum_blockRiesz`,
  `norm_blockTeigSol_identities`, `norm_blockTeigSol_mono_and_le_minNormSol`,
  `blockTeigCoeff_variational_optimality`.
* Residual, Morozov discrepancy, L-curve, `κ_best`, Section 5 noise, & Remark 4.2:
  `norm_residual_blockTeigCoeff_sq`, `norm_residual_blockTeigCoeff_antitone`, `blockMorozovParam`,
  `blockMorozovParam_discrepancy_and_minimal`, `lCurvePoint`, `lCurvePoint_eq_gram_log`,
  `lCurvePoint_antitone_fst_mono_snd`, `norm_sub_blockTeigSol_eq_blockSqrtFactor`,
  `norm_sub_blockTeigSol_sq_eq_pythagorean`, `norm_sub_blockTeigSol_le_iff_blockSqrtFactor`,
  `blockTeigSol_full`, `norm_blockTeigSol_morozov_sub_minNormSol_le`,
  `blockTeigSol_morozov_converges`, `blockMorozovParam_eq_totalCount_of_last_inner_ne_zero`,
  `scaledNoiseVec`, `norm_scaledNoiseVec`, `tendsto_blockTeigSol_morozov_scaledNoise`,
  `exists_posDef_collocation_morozovParam_lt_totalCount` (Remark 4.2 `README.md#formalization-notes`
  anchor).
-/

public noncomputable section

open MeasureTheory Set Filter DirichletCurvature
open scoped InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2201_12054

/-- Section 5 scaled noise vector `e = (δ / √N) ‖g_exact‖₂ w` (`\eqref{noise}`). -/
def scaledNoiseVec {N : ℕ} (δ : ℝ) (gExact w : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := (δ / Real.sqrt N) • ‖gExact‖ • w
theorem scaledNoiseVec_def {N : ℕ} (δ : ℝ) (gExact w : EuclideanSpace ℝ (Fin N)) :
    scaledNoiseVec δ gExact w = (δ / Real.sqrt N) • ‖gExact‖ • w := by rfl

/-- Euclidean norm of `scaledNoiseVec` for `1 ≤ N` (`\eqref{noise}`). -/
theorem norm_scaledNoiseVec {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (gExact w : EuclideanSpace ℝ (Fin N)) :
    ‖scaledNoiseVec δ gExact w‖ = (|δ| / Real.sqrt N) * ‖gExact‖ * ‖w‖ := by
  rw [scaledNoiseVec_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)), abs_norm, mul_assoc]

section Defs
variable (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℝ → ℝ → ℝ)
  (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ) (hk : ∀ ℓ i, IntegrableOn (k ℓ (x ℓ i)) (Icc a b))

/-- Orthonormalized Riesz function `η̂_ℓ = ∑_j (u_{j ℓ} / √λ_ℓ) η_j` (`\eqref{etaort2}`). -/
def blockOrthoRiesz (ℓ : Fin (totalCount n)) : DirichletCurvatureSpace a b hab :=
  let K := blockIntegralOp a b hab k x hk; K.orthoRiesz K.gramEigval K.gramEigvec ℓ
theorem blockOrthoRiesz_def (ℓ : Fin (totalCount n)) : blockOrthoRiesz a b hab k x hk ℓ =
    (blockIntegralOp a b hab k x hk).orthoRiesz (blockIntegralOp a b hab k x hk).gramEigval
      (blockIntegralOp a b hab k x hk).gramEigvec ℓ := by rfl
/-- Orthonormalized coefficient vector `ĉ` with `ĉ_ℓ = (u_ℓᵀ g) / √λ_ℓ` (`\eqref{etaort2}`). -/
def blockOrthoCoeff (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    EuclideanSpace ℝ (Fin (totalCount n)) := let K := blockIntegralOp a b hab k x hk
  WithLp.toLp 2 (ContinuousLinearMap.orthoCoeff K.gramEigval K.gramEigvec g)
theorem blockOrthoCoeff_def (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockOrthoCoeff a b hab k x hk g = WithLp.toLp 2 (ContinuousLinearMap.orthoCoeff
      (blockIntegralOp a b hab k x hk).gramEigval
      (blockIntegralOp a b hab k x hk).gramEigvec g) := by rfl
/-- Spectral square-root factor `L = Λ^{1/2} Uᵀ` (`\eqref{normfc}`). -/
def blockSqrtFactor : Matrix (Fin (totalCount n)) (Fin (totalCount n)) ℝ :=
  let K := blockIntegralOp a b hab k x hk
  Matrix.diagonal (Real.sqrt ∘ K.gramEigval) * (ContinuousLinearMap.eigMatrix K.gramEigvec)ᵀ
theorem blockSqrtFactor_def : blockSqrtFactor a b hab k x hk =
    Matrix.diagonal (Real.sqrt ∘ (blockIntegralOp a b hab k x hk).gramEigval) *
      (ContinuousLinearMap.eigMatrix (blockIntegralOp a b hab k x hk).gramEigvec)ᵀ := by rfl
/-- Reduced coefficient matrix `Ĝ = U Λ^{1/2}` (Section 4, lines 996–998). -/
def blockReducedMatrix : Matrix (Fin (totalCount n)) (Fin (totalCount n)) ℝ :=
  let K := blockIntegralOp a b hab k x hk
  ContinuousLinearMap.eigMatrix K.gramEigvec * Matrix.diagonal (Real.sqrt ∘ K.gramEigval)
theorem blockReducedMatrix_def : blockReducedMatrix a b hab k x hk =
    ContinuousLinearMap.eigMatrix (blockIntegralOp a b hab k x hk).gramEigvec *
      Matrix.diagonal (Real.sqrt ∘ (blockIntegralOp a b hab k x hk).gramEigval) := by rfl
/-- TEIG coefficient vector `c^{(κ)} = ∑_{ℓ.val < κ} ((u_ℓᵀ g) / λ_ℓ) u_ℓ` (`\eqref{truncated}`). -/
def blockTeigCoeff (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    EuclideanSpace ℝ (Fin (totalCount n)) := let K := blockIntegralOp a b hab k x hk
  ContinuousLinearMap.teigCoeff K.gramEigval K.gramEigvec κ g
theorem blockTeigCoeff_def (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockTeigCoeff a b hab k x hk κ g = ContinuousLinearMap.teigCoeff
      (blockIntegralOp a b hab k x hk).gramEigval
      (blockIntegralOp a b hab k x hk).gramEigvec κ g := by rfl
/-- Rank-`κ` truncated Gram matrix `G_κ = U Λ_κ Uᵀ` (Section 4, line 1092). -/
def blockTruncGram (κ : ℕ) : Matrix (Fin (totalCount n)) (Fin (totalCount n)) ℝ :=
  let K := blockIntegralOp a b hab k x hk; let U := ContinuousLinearMap.eigMatrix K.gramEigvec
  U * ContinuousLinearMap.truncDiag K.gramEigval κ * Uᵀ
theorem blockTruncGram_def (κ : ℕ) : blockTruncGram a b hab k x hk κ =
    ContinuousLinearMap.eigMatrix (blockIntegralOp a b hab k x hk).gramEigvec *
      ContinuousLinearMap.truncDiag (blockIntegralOp a b hab k x hk).gramEigval κ *
      (ContinuousLinearMap.eigMatrix (blockIntegralOp a b hab k x hk).gramEigvec)ᵀ := by rfl
/-- TEIG regularized minimal-norm solution `f^{(κ)} = ∑_{ℓ.val < κ} ĉ_ℓ η̂_ℓ` (`\eqref{freg}`). -/
def blockTeigSol (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    DirichletCurvatureSpace a b hab :=
  let K := blockIntegralOp a b hab k x hk; K.teigSol K.gramEigval K.gramEigvec κ g
theorem blockTeigSol_def (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockTeigSol a b hab k x hk κ g = (blockIntegralOp a b hab k x hk).teigSol
      (blockIntegralOp a b hab k x hk).gramEigval
      (blockIntegralOp a b hab k x hk).gramEigvec κ g := by rfl
/-- Morozov discrepancy truncation parameter `κ_d` (`\eqref{discrepancy}`). -/
def blockMorozovParam (g : EuclideanSpace ℝ (Fin (totalCount n))) (τ δ_e : ℝ) : ℕ :=
  ContinuousLinearMap.morozovTruncParam (blockIntegralOp a b hab k x hk).gramEigvec g τ δ_e
theorem blockMorozovParam_def (g : EuclideanSpace ℝ (Fin (totalCount n))) (τ δ_e : ℝ) :
    blockMorozovParam a b hab k x hk g τ δ_e = ContinuousLinearMap.morozovTruncParam
      (blockIntegralOp a b hab k x hk).gramEigvec g τ δ_e := by rfl
/-- L-curve coordinate pair `(log ‖K f^{(κ)} - g‖₂, log ‖f^{(κ)}‖_W)` (`\eqref{lcurve}`). -/
def lCurvePoint (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) : ℝ × ℝ :=
  (Real.log ‖blockIntegralOp a b hab k x hk (blockTeigSol a b hab k x hk κ g) - g‖,
    Real.log ‖blockTeigSol a b hab k x hk κ g‖)
theorem lCurvePoint_def (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    lCurvePoint a b hab k x hk κ g =
      (Real.log ‖blockIntegralOp a b hab k x hk (blockTeigSol a b hab k x hk κ g) - g‖,
        Real.log ‖blockTeigSol a b hab k x hk κ g‖) := by rfl
end Defs

section BlockCollocation
variable {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℝ → ℝ → ℝ)
  (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ) (hk : ∀ ℓ i, IntegrableOn (k ℓ (x ℓ i)) (Icc a b))

@[simp] theorem blockOrthoCoeff_apply (g : EuclideanSpace ℝ (Fin (totalCount n)))
    (ℓ : Fin (totalCount n)) : blockOrthoCoeff a b hab k x hk g ℓ =
      ⟪(blockIntegralOp a b hab k x hk).gramEigvec ℓ, g⟫_ℝ /
        Real.sqrt ((blockIntegralOp a b hab k x hk).gramEigval ℓ) := by
  rw [blockOrthoCoeff_def, PiLp.toLp_apply, ContinuousLinearMap.orthoCoeff_apply]

private lemma blockSqrtFactor_eq_spectralSqrtFactor : blockSqrtFactor a b hab k x hk =
    ContinuousLinearMap.spectralSqrtFactor (blockIntegralOp a b hab k x hk).gramEigval
      (blockIntegralOp a b hab k x hk).gramEigvec := by rfl

private lemma gramEigval_pos (hpos : (blockGramMatrix a b hab k x hk).PosDef) :
    ∀ ℓ : Fin (totalCount n), 0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ := by
  rw [blockGramMatrix_def] at hpos
  exact (blockIntegralOp a b hab k x hk).gramEigval_pos_of_posDef hpos

/-! ### Section 4.1: Orthonormalized Riesz functions, singular system, and Theorem 4.1 -/

/-- Block double-sum Riesz-representer formula for `blockOrthoRiesz` (`\eqref{etaort2}`). -/
theorem blockOrthoRiesz_eq_doubleSum (ℓ : Fin (totalCount n)) :
    let K := blockIntegralOp a b hab k x hk
    blockOrthoRiesz a b hab k x hk ℓ = ∑ r : Fin m, ∑ i : Fin (n r),
      (K.gramEigvec ℓ (lexIndexEquiv n ⟨r, i⟩) / Real.sqrt (K.gramEigval ℓ)) •
        blockRiesz a b hab k x hk r i := by
  intro K; rw [blockOrthoRiesz_def, K.orthoRiesz_def, ← (lexIndexEquiv n).sum_comp]
  rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
    by rw [rieszRepresenter_blockIntegralOp]
/-- Positive-eigenvalue truncation remark (lines 974–977): if `0 < λ_ℓ` for `ℓ.val < N_pos`,
`blockOrthoRiesz` is pairwise orthonormal and forms a singular system on those modes. -/
theorem blockOrthoRiesz_singularSystem_of_posPrefix {N_pos : ℕ} (hpos : ∀ ℓ : Fin (totalCount n),
    ℓ.val < N_pos → 0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ) :
    let K := blockIntegralOp a b hab k x hk
    (∀ k₁ k₂ : Fin (totalCount n), k₁.val < N_pos → k₂.val < N_pos →
      ⟪blockOrthoRiesz a b hab k x hk k₁, blockOrthoRiesz a b hab k x hk k₂⟫_ℝ =
        if k₁ = k₂ then 1 else 0) ∧ ∀ ℓ : Fin (totalCount n), ℓ.val < N_pos →
        K (blockOrthoRiesz a b hab k x hk ℓ) = Real.sqrt (K.gramEigval ℓ) • K.gramEigvec ℓ ∧
          K.adjoint (K.gramEigvec ℓ) =
            Real.sqrt (K.gramEigval ℓ) • blockOrthoRiesz a b hab k x hk ℓ ∧
          K.adjoint (K (blockOrthoRiesz a b hab k x hk ℓ)) =
            K.gramEigval ℓ • blockOrthoRiesz a b hab k x hk ℓ ∧
          K (K.adjoint (K.gramEigvec ℓ)) = K.gramEigval ℓ • K.gramEigvec ℓ := by
  intro K; have hspec := K.gramMatrix_mulVec_gramEigvec
  refine ⟨fun k₁ k₂ hk₁ hk₂ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [blockOrthoRiesz_def, blockOrthoRiesz_def]
    exact K.inner_orthoRiesz_eq hspec (hpos k₁ hk₁) (hpos k₂ hk₂)
  · rw [blockOrthoRiesz_def]; exact ⟨K.apply_orthoRiesz hspec (hpos ℓ hℓ),
      K.adjoint_eigvec_eq (hpos ℓ hℓ), K.adjoint_apply_orthoRiesz hspec (hpos ℓ hℓ),
      K.apply_adjoint_eigvec hspec ℓ⟩
/-- **Theorem 4.1** (, `\eqref{etaort}`, `\eqref{etaort2}`): under `G.PosDef`,
`blockOrthoRiesz` is an orthonormal basis of `(ker K)ᗮ`, `f† = ∑_ℓ ĉ_ℓ η̂_ℓ`, and
`{√λ_ℓ, η̂_ℓ, u_ℓ}` is the singular system of `K = blockIntegralOp`. -/
theorem minNormSol_eq_sum_blockOrthoRiesz_and_singularSystem
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    Orthonormal ℝ (blockOrthoRiesz a b hab k x hk) ∧
      Submodule.span ℝ (Set.range (blockOrthoRiesz a b hab k x hk)) =
        (LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (totalCount n))))ᗮ ∧
      minNormSol a b hab k x hk g = ∑ ℓ : Fin (totalCount n),
        blockOrthoCoeff a b hab k x hk g ℓ • blockOrthoRiesz a b hab k x hk ℓ ∧
      ∀ ℓ : Fin (totalCount n),
        K (blockOrthoRiesz a b hab k x hk ℓ) = Real.sqrt (K.gramEigval ℓ) • K.gramEigvec ℓ ∧
          K.adjoint (K.gramEigvec ℓ) =
            Real.sqrt (K.gramEigval ℓ) • blockOrthoRiesz a b hab k x hk ℓ ∧
          K.adjoint (K (blockOrthoRiesz a b hab k x hk ℓ)) =
            K.gramEigval ℓ • blockOrthoRiesz a b hab k x hk ℓ ∧
          K (K.adjoint (K.gramEigvec ℓ)) = K.gramEigval ℓ • K.gramEigvec ℓ := by
  intro K; have heig := gramEigval_pos hab k x hk hpos; have hspec := K.gramMatrix_mulVec_gramEigvec
  have hfun : blockOrthoRiesz a b hab k x hk = K.orthoRiesz K.gramEigval K.gramEigvec :=
    funext fun ℓ ↦ blockOrthoRiesz_def a b hab k x hk ℓ
  refine ⟨hfun ▸ K.orthoRiesz_orthonormal hspec heig,
    hfun ▸ K.span_orthoRiesz_eq_ker_orthogonal heig, ?_,
    fun ℓ ↦ (blockOrthoRiesz_singularSystem_of_posPrefix hab k x hk
      (N_pos := totalCount n) (fun j _ ↦ heig j)).2 ℓ ℓ.isLt⟩
  rw [minNormSol_def, K.moorePenrose_eq_sum_orthoRiesz hspec heig g]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [blockOrthoCoeff_apply, ContinuousLinearMap.orthoCoeff_apply, blockOrthoRiesz_def]

/-! ### Section 4.2: Square-root factor, reduced matrix, and condition-number relation -/

private lemma transpose_blockReducedMatrix :
    (blockReducedMatrix a b hab k x hk)ᵀ = blockSqrtFactor a b hab k x hk := by
  rw [blockReducedMatrix_def, blockSqrtFactor_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
/-- Factorization identity `Ĝ Ĝᵀ = G` (Section 4, lines 996–998). -/
theorem blockReducedMatrix_mul_transpose :
    blockReducedMatrix a b hab k x hk * (blockReducedMatrix a b hab k x hk)ᵀ =
      blockGramMatrix a b hab k x hk := by
  let K := blockIntegralOp a b hab k x hk
  rw [transpose_blockReducedMatrix, blockReducedMatrix_def, blockSqrtFactor_def]
  have hdiag : Matrix.diagonal (Real.sqrt ∘ K.gramEigval) *
      Matrix.diagonal (Real.sqrt ∘ K.gramEigval) = Matrix.diagonal K.gramEigval := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext ℓ
    exact Real.mul_self_sqrt (K.gramEigval_nonneg ℓ)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, ← Matrix.mul_assoc]
  exact (blockGramMatrix_spectral_factorization hab k x hk).2.2.2.2.symm
/-- Matrix relation `ĉ = L c`, norm identities `‖f†‖_W = ‖ĉ‖₂ = ‖L c‖₂`, and `Ĝ ĉ = g`
(`\eqref{normfc}`, lines 979–996). -/
theorem norm_minNormSol_and_blockReducedMatrix_system
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    let c := ContinuousLinearMap.spectralCoeff K.gramEigval K.gramEigvec g
    (blockOrthoCoeff a b hab k x hk g).ofLp = blockSqrtFactor a b hab k x hk *ᵥ c.ofLp ∧
      ‖minNormSol a b hab k x hk g‖ = ‖blockOrthoCoeff a b hab k x hk g‖ ∧
      ‖minNormSol a b hab k x hk g‖ = ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ c.ofLp)‖ ∧
      blockReducedMatrix a b hab k x hk *ᵥ (blockOrthoCoeff a b hab k x hk g).ofLp = g.ofLp := by
  intro K c; have heig := gramEigval_pos hab k x hk hpos; have hs := K.gramMatrix_mulVec_gramEigvec
  have hc : (blockOrthoCoeff a b hab k x hk g).ofLp = blockSqrtFactor a b hab k x hk *ᵥ c.ofLp := by
    rw [blockOrthoCoeff_def, blockSqrtFactor_eq_spectralSqrtFactor,
      ContinuousLinearMap.spectralSqrtFactor_mulVec_spectralCoeff heig g]
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [minNormSol_def, blockOrthoCoeff_def]; exact K.norm_moorePenrose_eq_norm_orthoCoeff hs heig g
  · rw [minNormSol_def, blockSqrtFactor_eq_spectralSqrtFactor]
    exact K.norm_moorePenrose_eq_norm_spectralSqrtFactor hs heig g
  · rw [hc, Matrix.mulVec_mulVec, ← transpose_blockReducedMatrix, blockReducedMatrix_mul_transpose]
    exact (minNormSol_eq_sum_spectralCoeff hab k x hk hpos g).1
/-- Spectral condition-number square-root relation between `Ĝ = U Λ^{1/2}` and `G = U Λ Uᵀ`
(lines 997–998): `(√λ_max / √λ_min) ^ 2 = λ_max / λ_min` with sharp singular-value norm bounds. -/
theorem blockReducedMatrix_cond_sq_eq_blockGramMatrix_cond
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (hn : 1 ≤ totalCount n) :
    let K := blockIntegralOp a b hab k x hk; let iMax : Fin (totalCount n) := ⟨0, hn⟩
    let iMin : Fin (totalCount n) := ⟨totalCount n - 1, Nat.sub_lt hn zero_lt_one⟩
    let lamMax := K.gramEigval iMax; let lamMin := K.gramEigval iMin
    0 < lamMin ∧ (∀ ℓ : Fin (totalCount n), lamMin ≤ K.gramEigval ℓ ∧ K.gramEigval ℓ ≤ lamMax) ∧
      (∀ v : EuclideanSpace ℝ (Fin (totalCount n)),
        Real.sqrt lamMin * ‖v‖ ≤ ‖WithLp.toLp 2 (blockReducedMatrix a b hab k x hk *ᵥ v.ofLp)‖ ∧
          ‖WithLp.toLp 2 (blockReducedMatrix a b hab k x hk *ᵥ v.ofLp)‖ ≤ Real.sqrt lamMax * ‖v‖) ∧
      Real.sqrt lamMax / Real.sqrt lamMin = Real.sqrt (lamMax / lamMin) ∧
      (Real.sqrt lamMax / Real.sqrt lamMin) ^ 2 = lamMax / lamMin := by
  intro K iMax iMin lamMax lamMin; have hpos_eig := gramEigval_pos hab k x hk hpos
  have hext : ∀ ℓ : Fin (totalCount n), lamMin ≤ K.gramEigval ℓ ∧ K.gramEigval ℓ ≤ lamMax :=
    fun ℓ ↦ ⟨K.gramEigval_antitone (Fin.le_def.mpr (Nat.le_pred_of_lt ℓ.isLt)),
      K.gramEigval_antitone (Fin.le_def.mpr (Nat.zero_le _))⟩
  refine ⟨hpos_eig iMin, hext, fun v ↦ ?_, (Real.sqrt_div (hpos_eig iMax).le lamMin).symm,
    by rw [div_pow, Real.sq_sqrt (hpos_eig iMax).le, Real.sq_sqrt (hpos_eig iMin).le]⟩
  have hRtR : (blockReducedMatrix a b hab k x hk)ᵀ * blockReducedMatrix a b hab k x hk =
      Matrix.diagonal K.gramEigval := by
    rw [blockReducedMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ContinuousLinearMap.eigMatrix _)ᵀ,
      ContinuousLinearMap.transpose_mul_eigMatrix, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext ℓ; exact Real.mul_self_sqrt (hpos_eig ℓ).le
  set Rv := WithLp.toLp 2 (blockReducedMatrix a b hab k x hk *ᵥ v.ofLp)
  have hnorm_sq : ‖Rv‖ ^ 2 = ∑ ℓ : Fin (totalCount n), K.gramEigval ℓ * (v ℓ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hRtR, dotProduct]; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  have hv_sq : ‖v‖ ^ 2 = ∑ ℓ : Fin (totalCount n), (v ℓ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [sq_abs]
  have hlow : (Real.sqrt lamMin * ‖v‖) ^ 2 ≤ ‖Rv‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hpos_eig iMin).le, hv_sq, Finset.mul_sum, hnorm_sq]
    exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hext ℓ).1 (sq_nonneg _)
  have hhigh : ‖Rv‖ ^ 2 ≤ (Real.sqrt lamMax * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hpos_eig iMax).le, hv_sq, Finset.mul_sum, hnorm_sq]
    exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hext ℓ).2 (sq_nonneg _)
  exact ⟨by nlinarith [mul_nonneg (Real.sqrt_nonneg lamMin) (norm_nonneg v), norm_nonneg Rv],
    by nlinarith [mul_nonneg (Real.sqrt_nonneg lamMax) (norm_nonneg v), norm_nonneg Rv]⟩

/-! ### Section 4.3: TEIG regularized minimal-norm solution and variational optimality -/

/-- Orthonormalized expansion `f^{(κ)} = ∑_{ℓ.val < κ} ĉ_ℓ η̂_ℓ` (`\eqref{freg}`). -/
theorem blockTeigSol_eq_sum_blockOrthoRiesz (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockTeigSol a b hab k x hk κ g =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (totalCount n) ↦ ℓ.val < κ),
        blockOrthoCoeff a b hab k x hk g ℓ • blockOrthoRiesz a b hab k x hk ℓ := by
  rw [blockTeigSol_def, ContinuousLinearMap.teigSol_def]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [blockOrthoCoeff_apply, ContinuousLinearMap.orthoCoeff_apply, blockOrthoRiesz_def]

/-- Rank-deficient minimal-norm expansion (lines 975–977): if `λ_ℓ > 0` for `ℓ.val < N_pos` and
`λ_ℓ ≤ 0` for `N_pos ≤ ℓ.val`, truncating `\eqref{etaort}` at `N_pos` recovers `minNormSol`. -/
theorem minNormSol_eq_sum_blockOrthoRiesz_of_posCutoff {N_pos : ℕ}
    (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < N_pos →
      0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (hnonpos : ∀ ℓ : Fin (totalCount n), N_pos ≤ ℓ.val →
      (blockIntegralOp a b hab k x hk).gramEigval ℓ ≤ 0)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) : minNormSol a b hab k x hk g =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (totalCount n) ↦ ℓ.val < N_pos),
        blockOrthoCoeff a b hab k x hk g ℓ • blockOrthoRiesz a b hab k x hk ℓ := by
  let K := blockIntegralOp a b hab k x hk; have hspec := K.gramMatrix_mulVec_gramEigvec
  rw [← blockTeigSol_eq_sum_blockOrthoRiesz, blockTeigSol_def, minNormSol_def]
  let fT : DirichletCurvatureSpace a b hab := K.teigSol K.gramEigval K.gramEigvec N_pos g
  have hf_orth : fT ∈ K.kerᗮ := by
    change K.teigSol _ _ N_pos g ∈ _
    rw [K.teigSol_eq_sum_rieszRepresenter hpos g, K.ker_orthogonal_eq_span_rieszRepresenters]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hres_orth : g - K fT ∈ K.rangeᗮ := by
    rw [K.orthogonal_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hg_all := (K.gramEigvec.sum_repr' g).symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ℓ : Fin (totalCount n) ↦ ℓ.val < N_pos)] at hg_all
    have hg_sum : g - K fT =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (totalCount n) ↦ ¬ ℓ.val < N_pos),
          ⟪K.gramEigvec ℓ, g⟫_ℝ • K.gramEigvec ℓ := by
      change g - K (K.teigSol K.gramEigval K.gramEigvec N_pos g) = _
      rw [K.apply_teigSol_eq_sum hspec hpos g]; conv_lhs => lhs; rw [hg_all]
      exact add_sub_cancel_left _ _
    rw [hg_sum, map_sum]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have h0 : K.adjoint (K.gramEigvec ℓ) = 0 := inner_self_eq_zero.mp <| by
      rw [ContinuousLinearMap.adjoint_inner_right, K.apply_adjoint_eigvec hspec ℓ,
        le_antisymm (hnonpos ℓ (not_lt.mp (Finset.mem_filter.mp hℓ).2)) (K.gramEigval_nonneg ℓ),
        zero_smul, inner_zero_left]
    rw [map_smul, h0, smul_zero]
  have : CompleteSpace K.range := K.isClosed_range_fin.completeSpace_coe
  have hproj : K fT = K.range.starProjection g :=
    (Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ fT) hres_orth).symm
  have hker : fT - K.moorePenrose K.isClosed_range_fin g ∈ K.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      K.apply_moorePenrose_eq_starProjection K.isClosed_range_fin g, hproj, sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_mem _ hf_orth (K.moorePenrose_apply_mem_ker_orthogonal K.isClosed_range_fin g))
    _ hker))).symm
/-- Matrix pseudoinverse `c^{(κ)} = U Λ_κ† Uᵀ g` and Penrose equations (`\eqref{truncated}`). -/
theorem blockTeigCoeff_eq_pseudoinverse_and_penrose {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n),
    ℓ.val < κ → 0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk; let U := ContinuousLinearMap.eigMatrix K.gramEigvec
    let Λκ := ContinuousLinearMap.truncDiag K.gramEigval κ
    let ΛκPinv := ContinuousLinearMap.truncDiagPinv K.gramEigval κ
    blockTeigCoeff a b hab k x hk κ g = ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ℓ.val < κ),
        (⟪K.gramEigvec ℓ, g⟫_ℝ / K.gramEigval ℓ) • K.gramEigvec ℓ ∧
      (blockTeigCoeff a b hab k x hk κ g).ofLp = (U * ΛκPinv * Uᵀ) *ᵥ g.ofLp ∧
      Λκ * ΛκPinv * Λκ = Λκ ∧ ΛκPinv * Λκ * ΛκPinv = ΛκPinv ∧
      (Λκ * ΛκPinv).IsHermitian ∧ (ΛκPinv * Λκ).IsHermitian := by
  intro K U Λκ ΛκPinv; rw [blockTeigCoeff_def]
  have hne : ∀ ℓ : Fin (totalCount n), ℓ.val < κ → K.gramEigval ℓ ≠ 0 := fun ℓ hℓ ↦ (hpos ℓ hℓ).ne'
  exact ⟨ContinuousLinearMap.teigCoeff_def _ _ κ g,
    ContinuousLinearMap.teigCoeff_eq_eigMatrix_mul_truncDiagPinv _ _ κ g,
    ContinuousLinearMap.truncDiag_mul_pinv_mul_self hne,
    ContinuousLinearMap.truncDiagPinv_mul_self_mul_pinv hne,
    ContinuousLinearMap.isHermitian_truncDiag_mul_pinv _ κ,
    ContinuousLinearMap.isHermitian_truncDiagPinv_mul _ κ⟩
/-- Implicit Riesz-representer expansion of `blockTeigSol` (`\eqref{freg}`). -/
theorem blockTeigSol_eq_doubleSum_blockRiesz {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ →
    0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) : let K := blockIntegralOp a b hab k x hk
    blockTeigSol a b hab k x hk κ g =
        ∑ j : Fin (totalCount n), blockTeigCoeff a b hab k x hk κ g j • K.rieszRepresenter j ∧
      blockTeigSol a b hab k x hk κ g = ∑ ℓ : Fin m, ∑ i : Fin (n ℓ),
        blockTeigCoeff a b hab k x hk κ g (lexIndexEquiv n ⟨ℓ, i⟩) •
          blockRiesz a b hab k x hk ℓ i := by
  intro K; have h1 : blockTeigSol a b hab k x hk κ g =
      ∑ j : Fin (totalCount n), blockTeigCoeff a b hab k x hk κ g j • K.rieszRepresenter j := by
    rw [blockTeigSol_def, blockTeigCoeff_def]; exact K.teigSol_eq_sum_rieszRepresenter hpos g
  refine ⟨h1, ?_⟩; rw [h1, ← (lexIndexEquiv n).sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦
    by rw [rieszRepresenter_blockIntegralOp]
/-- Norm identities `‖f^{(κ)}‖_W = ‖L c^{(κ)}‖₂ = √((c^{(κ)})ᵀ G c^{(κ)})` (lines 1142–1143). -/
theorem norm_blockTeigSol_identities {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ →
    0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    ‖blockTeigSol a b hab k x hk κ g‖ = ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ
        (blockTeigCoeff a b hab k x hk κ g).ofLp)‖ ∧
      ‖blockTeigSol a b hab k x hk κ g‖ = Real.sqrt ((blockTeigCoeff a b hab k x hk κ g).ofLp ⬝ᵥ
        (blockGramMatrix a b hab k x hk *ᵥ (blockTeigCoeff a b hab k x hk κ g).ofLp)) := by
  let K := blockIntegralOp a b hab k x hk; refine ⟨?_, ?_⟩
  · rw [blockTeigSol_def, blockSqrtFactor_eq_spectralSqrtFactor, blockTeigCoeff_def]
    exact K.norm_teigSol_eq_norm_spectralSqrtFactor K.gramMatrix_mulVec_gramEigvec
      K.gramEigval_nonneg hpos g
  · have hsq : ‖blockTeigSol a b hab k x hk κ g‖ ^ 2 = (blockTeigCoeff a b hab k x hk κ g).ofLp ⬝ᵥ
        (blockGramMatrix a b hab k x hk *ᵥ (blockTeigCoeff a b hab k x hk κ g).ofLp) := by
      rw [blockTeigSol_def, blockTeigCoeff_def, blockGramMatrix_def]
      exact K.norm_teigSol_sq_eq_dotProduct_gramMatrix hpos g
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- Monotonicity and minimal-norm bound `‖f^{(κ)}‖_W ≤ ‖f^{(κ+1)}‖_W ≤ ‖f†‖_W` (lines 1080–1081). -/
theorem norm_blockTeigSol_mono_and_le_minNormSol (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    ‖blockTeigSol a b hab k x hk κ g‖ ≤ ‖blockTeigSol a b hab k x hk (κ + 1) g‖ ∧
      ‖blockTeigSol a b hab k x hk (κ + 1) g‖ ≤ ‖minNormSol a b hab k x hk g‖ := by
  let K := blockIntegralOp a b hab k x hk; have hpos_eig := gramEigval_pos hab k x hk hpos
  have hspec := K.gramMatrix_mulVec_gramEigvec; refine ⟨?_, ?_⟩
  · rw [blockTeigSol_def, blockTeigSol_def]
    exact K.norm_teigSol_mono hspec (Nat.le_succ κ) (fun ℓ _ ↦ hpos_eig ℓ) g
  · rw [blockTeigSol_def, minNormSol_def]; exact K.norm_teigSol_le_moorePenrose hspec hpos_eig _ g
/-- Constrained variational optimality of TEIG (lines 1083–1097): `c^{(κ)}` minimizes `‖G_κ c - g‖₂`
and uniquely minimizes `‖L c‖₂ = ‖∑_j c_j η_j‖_W` among all minimizers of `‖G_κ c - g‖₂`. -/
theorem blockTeigCoeff_variational_optimality (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk; let cκ := blockTeigCoeff a b hab k x hk κ g
    let Gκ := blockTruncGram a b hab k x hk κ; let L := blockSqrtFactor a b hab k x hk
    (∀ d : EuclideanSpace ℝ (Fin (totalCount n)),
      ‖WithLp.toLp 2 (Gκ *ᵥ cκ.ofLp) - g‖ ≤ ‖WithLp.toLp 2 (Gκ *ᵥ d.ofLp) - g‖) ∧
      ∀ c : EuclideanSpace ℝ (Fin (totalCount n)), (∀ d : EuclideanSpace ℝ (Fin (totalCount n)),
          ‖WithLp.toLp 2 (Gκ *ᵥ c.ofLp) - g‖ ≤ ‖WithLp.toLp 2 (Gκ *ᵥ d.ofLp) - g‖) →
        ‖WithLp.toLp 2 (L *ᵥ cκ.ofLp)‖ ≤ ‖WithLp.toLp 2 (L *ᵥ c.ofLp)‖ ∧
          (‖WithLp.toLp 2 (L *ᵥ c.ofLp)‖ = ‖WithLp.toLp 2 (L *ᵥ cκ.ofLp)‖ ↔ c = cκ) ∧
          ‖blockTeigSol a b hab k x hk κ g‖ ≤
            ‖∑ j : Fin (totalCount n), c j • K.rieszRepresenter j‖ := by
  intro K cκ Gκ L; have hpos_eig := gramEigval_pos hab k x hk hpos
  refine ⟨fun d ↦ ?_, fun c hc ↦ ?_⟩
  · simpa only [Gκ, cκ, blockTruncGram_def, blockTeigCoeff_def] using
      ContinuousLinearMap.teigCoeff_isLeastSquares_truncGram K.gramEigvec
        (fun ℓ _ ↦ hpos_eig ℓ) g d
  · dsimp only [Gκ] at hc; rw [blockTruncGram_def] at hc
    have hle : ‖WithLp.toLp 2 (L *ᵥ cκ.ofLp)‖ ≤ ‖WithLp.toLp 2 (L *ᵥ c.ofLp)‖ := by
      simpa only [L, cκ, blockSqrtFactor_eq_spectralSqrtFactor, blockTeigCoeff_def] using
        ContinuousLinearMap.norm_spectralSqrtFactor_teigCoeff_le K.gramEigvec hpos_eig hc
    refine ⟨hle, ?_, ?_⟩
    · simpa only [L, cκ, blockSqrtFactor_eq_spectralSqrtFactor, blockTeigCoeff_def] using
        ContinuousLinearMap.norm_spectralSqrtFactor_teigCoeff_eq_iff K.gramEigvec hpos_eig hc
    · rw [(norm_blockTeigSol_identities hab k x hk (fun ℓ _ ↦ hpos_eig ℓ) g).1,
        K.norm_sum_rieszRepresenter_eq_norm_spectralSqrtFactor K.gramMatrix_mulVec_gramEigvec
          K.gramEigval_nonneg c.ofLp, ← blockSqrtFactor_eq_spectralSqrtFactor]; exact hle

/-! ### Section 4.4: Residual, Morozov discrepancy, L-curve, `κ_best`, and Remark 4.2 -/

private lemma apply_blockTeigSol_eq_blockGramMatrix_mulVec {κ : ℕ}
    (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ →
      0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockIntegralOp a b hab k x hk (blockTeigSol a b hab k x hk κ g) =
      WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
        (blockTeigCoeff a b hab k x hk κ g).ofLp) := by
  rw [blockTeigSol_def, blockGramMatrix_def, blockTeigCoeff_def]
  exact (blockIntegralOp a b hab k x hk).apply_teigSol_eq_gramMatrix_mulVec hpos g
/-- Residual-norm identity `‖G c^{(κ)} - g‖₂² = ‖U (Λ Λ_κ† - I) Uᵀ g‖₂² = ∑_{j≥κ} (u_jᵀ g)²`
(`\eqref{residual}`). -/
theorem norm_residual_blockTeigCoeff_sq {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ →
    0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk; let U := ContinuousLinearMap.eigMatrix K.gramEigvec
    let ΛκPinv := ContinuousLinearMap.truncDiagPinv K.gramEigval κ
    ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κ g).ofLp) - g‖ ^ 2 =
        ‖WithLp.toLp 2 ((U * (Matrix.diagonal K.gramEigval * ΛκPinv - 1) * Uᵀ) *ᵥ g.ofLp)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κ g).ofLp) - g‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (totalCount n) ↦ κ ≤ j.val),
          ⟪K.gramEigvec j, g⟫_ℝ ^ 2 := by
  intro K U ΛκPinv
  have hprod : (U * Matrix.diagonal K.gramEigval * Uᵀ) * (U * ΛκPinv * Uᵀ) =
      U * (Matrix.diagonal K.gramEigval * ΛκPinv) * Uᵀ := by
    calc (U * Matrix.diagonal K.gramEigval * Uᵀ) * (U * ΛκPinv * Uᵀ)
        = U * Matrix.diagonal K.gramEigval * (Uᵀ * U) * ΛκPinv * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal K.gramEigval * ΛκPinv) * Uᵀ := by
          rw [ContinuousLinearMap.transpose_mul_eigMatrix, Matrix.mul_one, Matrix.mul_assoc U]
  have hmul : blockGramMatrix a b hab k x hk *ᵥ (blockTeigCoeff a b hab k x hk κ g).ofLp - g.ofLp =
      (U * (Matrix.diagonal K.gramEigval * ΛκPinv - 1) * Uᵀ) *ᵥ g.ofLp := by
    calc blockGramMatrix a b hab k x hk *ᵥ (blockTeigCoeff a b hab k x hk κ g).ofLp - g.ofLp
        = (U * (Matrix.diagonal K.gramEigval * ΛκPinv) * Uᵀ) *ᵥ g.ofLp - (U * 1 * Uᵀ) *ᵥ g.ofLp :=
          by rw [(blockTeigCoeff_eq_pseudoinverse_and_penrose hab k x hk hpos g).2.1,
            (blockGramMatrix_spectral_factorization hab k x hk).2.2.2.2, Matrix.mulVec_mulVec,
            hprod, Matrix.mul_one, ContinuousLinearMap.eigMatrix_mul_transpose, Matrix.one_mulVec]
      _ = (U * (Matrix.diagonal K.gramEigval * ΛκPinv - 1) * Uᵀ) *ᵥ g.ofLp := by
          rw [← Matrix.sub_mulVec, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine ⟨by rw [show WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
      (blockTeigCoeff a b hab k x hk κ g).ofLp) - g = WithLp.toLp 2
      ((U * (Matrix.diagonal K.gramEigval * ΛκPinv - 1) * Uᵀ) *ᵥ g.ofLp) from
      by ext i; exact congrFun hmul i], ?_⟩
  rw [← apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk hpos g, blockTeigSol_def]
  exact K.norm_residual_teigSol_sq K.gramMatrix_mulVec_gramEigvec hpos g
/-- Antitonicity of the TEIG residual norm in `κ` (Section 4, line 1126). -/
theorem norm_residual_blockTeigCoeff_antitone {κ₁ κ₂ : ℕ} (hle : κ₁ ≤ κ₂)
    (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ₂ →
      0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) : ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
        (blockTeigCoeff a b hab k x hk κ₂ g).ofLp) - g‖ ≤
      ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
        (blockTeigCoeff a b hab k x hk κ₁ g).ofLp) - g‖ := by
  rw [← apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk hpos g,
    ← apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk
      (fun ℓ hℓ ↦ hpos ℓ (lt_of_lt_of_le hℓ hle)) g, blockTeigSol_def, blockTeigSol_def]
  exact (blockIntegralOp a b hab k x hk).norm_residual_teigSol_antitone
    (blockIntegralOp a b hab k x hk).gramMatrix_mulVec_gramEigvec hle hpos g
/-- Discrepancy bound and minimality of `blockMorozovParam` (`\eqref{discrepancy}`). -/
theorem blockMorozovParam_discrepancy_and_minimal (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) {τ δ_e : ℝ} (hτδ : 0 ≤ τ * δ_e) :
    let κd := blockMorozovParam a b hab k x hk g τ δ_e; κd ≤ totalCount n ∧
      ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κd g).ofLp) - g‖ ≤ τ * δ_e ∧
      ∀ κ : ℕ, κ < κd → τ * δ_e < ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κ g).ofLp) - g‖ := by
  intro κd; let K := blockIntegralOp a b hab k x hk
  have hpos_eig := gramEigval_pos hab k x hk hpos; have hspec := K.gramMatrix_mulVec_gramEigvec
  refine ⟨ContinuousLinearMap.morozovTruncParam_le _ g τ δ_e, ?_, fun κ hκ ↦ ?_⟩
  · rw [← apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk (fun ℓ _ ↦ hpos_eig ℓ) g,
      blockTeigSol_def]; exact K.norm_residual_morozovTruncParam_le hspec hpos_eig g hτδ
  · rw [← apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk (fun ℓ _ ↦ hpos_eig ℓ) g,
      blockTeigSol_def]; exact K.lt_norm_residual_of_lt_morozovTruncParam hspec hpos_eig g hτδ hκ
/-- Algebraic `(log ‖G c^{(κ)} - g‖₂, log ‖L c^{(κ)}‖₂)` representation (`\eqref{lcurve}`). -/
theorem lCurvePoint_eq_gram_log {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ →
    0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) : lCurvePoint a b hab k x hk κ g =
      (Real.log ‖WithLp.toLp 2 (blockGramMatrix a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κ g).ofLp) - g‖,
        Real.log ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ
          (blockTeigCoeff a b hab k x hk κ g).ofLp)‖) := by
  rw [lCurvePoint_def, apply_blockTeigSol_eq_blockGramMatrix_mulVec hab k x hk hpos g,
    (norm_blockTeigSol_identities hab k x hk hpos g).1]
/-- Monotonicity tradeoff of `lCurvePoint` (`\eqref{lcurve}`) under positive norms. -/
theorem lCurvePoint_antitone_fst_mono_snd {κ₁ κ₂ : ℕ} (hle : κ₁ ≤ κ₂)
    (hpos : ∀ ℓ : Fin (totalCount n), ℓ.val < κ₂ →
      0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ) {g : EuclideanSpace ℝ (Fin (totalCount n))}
    (hres : 0 < ‖blockIntegralOp a b hab k x hk (blockTeigSol a b hab k x hk κ₂ g) - g‖)
    (hsol : 0 < ‖blockTeigSol a b hab k x hk κ₁ g‖) :
    (lCurvePoint a b hab k x hk κ₂ g).1 ≤ (lCurvePoint a b hab k x hk κ₁ g).1 ∧
      (lCurvePoint a b hab k x hk κ₁ g).2 ≤ (lCurvePoint a b hab k x hk κ₂ g).2 := by
  let K := blockIntegralOp a b hab k x hk; have hspec := K.gramMatrix_mulVec_gramEigvec
  rw [lCurvePoint_def, lCurvePoint_def, blockTeigSol_def, blockTeigSol_def]
  exact ⟨Real.log_le_log hres (K.norm_residual_teigSol_antitone hspec hle hpos g),
    Real.log_le_log hsol (K.norm_teigSol_mono hspec hle hpos g)⟩
/-- Error-norm identity `‖f - f^{(κ)}‖_W = ‖L (c - c^{(κ)})‖₂` on `(ker K)ᗮ` (`\eqref{kbest}`). -/
theorem norm_sub_blockTeigSol_eq_blockSqrtFactor {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n),
    ℓ.val < κ → 0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (c : Fin (totalCount n) → ℝ) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    ‖(∑ j : Fin (totalCount n), c j • K.rieszRepresenter j) - blockTeigSol a b hab k x hk κ g‖ =
      ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ
        (c - (blockTeigCoeff a b hab k x hk κ g).ofLp))‖ := by
  intro K; rw [blockTeigSol_def, blockSqrtFactor_eq_spectralSqrtFactor, blockTeigCoeff_def]
  exact K.norm_sub_teigSol_eq K.gramMatrix_mulVec_gramEigvec K.gramEigval_nonneg hpos c g
/-- Orthogonal Pythagorean error decomposition for arbitrary `f ∈ W([a, b])` (`\eqref{kbest}`). -/
theorem norm_sub_blockTeigSol_sq_eq_pythagorean {κ : ℕ} (hpos : ∀ ℓ : Fin (totalCount n),
    ℓ.val < κ → 0 < (blockIntegralOp a b hab k x hk).gramEigval ℓ)
    (f : DirichletCurvatureSpace a b hab) (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    let N := LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (totalCount n)))
    ‖f - blockTeigSol a b hab k x hk κ g‖ ^ 2 =
      ‖N.starProjection f‖ ^ 2 + ‖Nᗮ.starProjection f - blockTeigSol a b hab k x hk κ g‖ ^ 2 := by
  intro K N; have : CompleteSpace N := (isClosed_singleton.preimage K.continuous).completeSpace_coe
  have hteig_orth : blockTeigSol a b hab k x hk κ g ∈ Nᗮ := by
    rw [(blockTeigSol_eq_doubleSum_blockRiesz hab k x hk hpos g).1,
      K.ker_orthogonal_eq_span_rieszRepresenters]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h0 : ⟪N.starProjection f, Nᗮ.starProjection f - blockTeigSol a b hab k x hk κ g⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
      (Submodule.sub_mem _ (Nᗮ.starProjection_apply_mem f) hteig_orth)
      _ (N.starProjection_apply_mem f)
  rw [show f - blockTeigSol a b hab k x hk κ g =
      N.starProjection f + (Nᗮ.starProjection f - blockTeigSol a b hab k x hk κ g) by
    rw [← add_sub_assoc, Submodule.starProjection_orthogonal_val, add_sub_cancel]]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
/-- Equivalence of `κ_best` optimality in `W([a, b])` and `L`-weighted norm (`\eqref{kbest}`). -/
theorem norm_sub_blockTeigSol_le_iff_blockSqrtFactor
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (f : DirichletCurvatureSpace a b hab)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) (κ₁ κ₂ : ℕ) :
    let K := blockIntegralOp a b hab k x hk
    let c := ContinuousLinearMap.spectralCoeff K.gramEigval K.gramEigvec (K f)
    ‖f - blockTeigSol a b hab k x hk κ₁ g‖ ≤ ‖f - blockTeigSol a b hab k x hk κ₂ g‖ ↔
      ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ
          (c.ofLp - (blockTeigCoeff a b hab k x hk κ₁ g).ofLp))‖ ≤
        ‖WithLp.toLp 2 (blockSqrtFactor a b hab k x hk *ᵥ
          (c.ofLp - (blockTeigCoeff a b hab k x hk κ₂ g).ofLp))‖ := by
  intro K c; have heig := gramEigval_pos hab k x hk hpos
  have hproj : (LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (totalCount n))))ᗮ.starProjection f =
      ∑ j : Fin (totalCount n), c j • K.rieszRepresenter j := by
    have hcomp := DFunLike.congr_fun
      (K.moorePenrose_comp_eq_starProjection_ker_orthogonal K.isClosed_range_fin) f
    change K.moorePenrose K.isClosed_range_fin (K f) = _ at hcomp
    rw [← hcomp, ← minNormSol_def]; exact (minNormSol_eq_sum_spectralCoeff hab k x hk hpos (K f)).2
  have hp₁ := norm_sub_blockTeigSol_sq_eq_pythagorean hab k x hk (fun ℓ _ ↦ heig ℓ) f g (κ := κ₁)
  have hp₂ := norm_sub_blockTeigSol_sq_eq_pythagorean hab k x hk (fun ℓ _ ↦ heig ℓ) f g (κ := κ₂)
  dsimp only at hp₁ hp₂
  rw [hproj, norm_sub_blockTeigSol_eq_blockSqrtFactor hab k x hk (fun ℓ _ ↦ heig ℓ) c.ofLp g]
    at hp₁ hp₂; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, hp₁, hp₂, norm_nonneg (WithLp.toLp 2
      (blockSqrtFactor a b hab k x hk *ᵥ (c.ofLp - (blockTeigCoeff a b hab k x hk κ₂ g).ofLp)))]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, hp₁, hp₂,
      norm_nonneg (f - blockTeigSol a b hab k x hk κ₂ g)]

/-- Full-truncation identity `f^{(N_m)} = f†` (Remark 4.2, lines 1167–1168). -/
theorem blockTeigSol_full (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    blockTeigSol a b hab k x hk (totalCount n) g = minNormSol a b hab k x hk g := by
  rw [blockTeigSol_def, minNormSol_def]; exact (blockIntegralOp a b hab k x hk).teigSol_full
    (blockIntegralOp a b hab k x hk).gramMatrix_mulVec_gramEigvec (gramEigval_pos hab k x hk hpos) g

/-- Explicit stability bound `‖f^{(κ_d)} - f†‖_W ≤ ((τ + 1) / √λ_{N_m - 1}) δ_e` (Remark 4.2). -/
theorem norm_blockTeigSol_morozov_sub_minNormSol_le
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (hn : 1 ≤ totalCount n)
    {gExact g_δ : EuclideanSpace ℝ (Fin (totalCount n))} {τ δ_e : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ_e) (hnoise : ‖g_δ - gExact‖ ≤ δ_e) :
    let K := blockIntegralOp a b hab k x hk
    let iMin : Fin (totalCount n) := ⟨totalCount n - 1, Nat.sub_lt hn zero_lt_one⟩
    ‖blockTeigSol a b hab k x hk (blockMorozovParam a b hab k x hk g_δ τ δ_e) g_δ -
        minNormSol a b hab k x hk gExact‖ ≤ ((τ + 1) / Real.sqrt (K.gramEigval iMin)) * δ_e := by
  intro K iMin; rw [blockTeigSol_def, blockMorozovParam_def, minNormSol_def]
  exact K.norm_teigSol_morozov_sub_moorePenrose_le K.gramMatrix_mulVec_gramEigvec
    (gramEigval_pos hab k x hk hpos iMin)
    (fun ℓ ↦ K.gramEigval_antitone (Fin.le_def.mpr (Nat.le_pred_of_lt ℓ.isLt))) hτ hδ hnoise

/-- Morozov TEIG regularization convergence [Engl--Hanke--Neubauer, Def. 3.1] (Remark 4.2). -/
theorem blockTeigSol_morozov_converges (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (gExact : EuclideanSpace ℝ (Fin (totalCount n))) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ_e : ℝ, 0 ≤ δ_e → δ_e < δ₀ →
      ∀ g_δ : EuclideanSpace ℝ (Fin (totalCount n)), ‖g_δ - gExact‖ ≤ δ_e →
        ‖blockTeigSol a b hab k x hk (blockMorozovParam a b hab k x hk g_δ τ δ_e) g_δ -
            minNormSol a b hab k x hk gExact‖ < ε := by
  let K := blockIntegralOp a b hab k x hk; intro ε hε
  obtain ⟨δ₀, hδ₀, hconv⟩ := K.teigSol_morozov_converges K.gramMatrix_mulVec_gramEigvec
    (gramEigval_pos hab k x hk hpos) gExact hτ ε hε
  refine ⟨δ₀, hδ₀, fun δ_e hδ_nn hδ_lt g_δ hnoise ↦ ?_⟩
  rw [blockTeigSol_def, blockMorozovParam_def, minNormSol_def]; exact hconv _ hδ_nn hδ_lt g_δ hnoise

/-- Non-degenerate last-mode threshold sharpness in Remark 4.2 (lines 1166–1168): when
`⟪u_{N_m - 1}, gExact⟫_ℝ ≠ 0`, `blockMorozovParam = totalCount n` for all small `δ_e ≥ 0`. -/
theorem blockMorozovParam_eq_totalCount_of_last_inner_ne_zero
    (hpos : (blockGramMatrix a b hab k x hk).PosDef) (hn : 1 ≤ totalCount n)
    {gExact : EuclideanSpace ℝ (Fin (totalCount n))}
    (hlast : ⟪(blockIntegralOp a b hab k x hk).gramEigvec
      ⟨totalCount n - 1, Nat.sub_lt hn zero_lt_one⟩, gExact⟫_ℝ ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ_e : ℝ, 0 ≤ δ_e → δ_e < δ₀ →
      ∀ g_δ : EuclideanSpace ℝ (Fin (totalCount n)), ‖g_δ - gExact‖ ≤ δ_e →
        blockMorozovParam a b hab k x hk g_δ τ δ_e = totalCount n ∧
          blockTeigSol a b hab k x hk (blockMorozovParam a b hab k x hk g_δ τ δ_e) g_δ =
            minNormSol a b hab k x hk g_δ := by
  obtain ⟨δ₀, hδ₀, heq⟩ := ContinuousLinearMap.morozovTruncParam_eq_card_of_last_inner_ne_zero
    (blockIntegralOp a b hab k x hk).gramEigvec gExact hn hlast hτ
  refine ⟨δ₀, hδ₀, fun δ_e hδ_nn hδ_lt g_δ hnoise ↦ ?_⟩
  have hκ : blockMorozovParam a b hab k x hk g_δ τ δ_e = totalCount n := by
    rw [blockMorozovParam_def]; exact heq δ_e hδ_nn hδ_lt g_δ hnoise
  exact ⟨hκ, by rw [hκ, blockTeigSol_full hab k x hk hpos g_δ]⟩

/-- Morozov TEIG convergence under Section 5's scaled noise model (`\eqref{noise}`, Remark 4.2). -/
theorem tendsto_blockTeigSol_morozov_scaledNoise (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (hn : 1 ≤ totalCount n) (gExact w : EuclideanSpace ℝ (Fin (totalCount n)))
    {τ : ℝ} (hτ : 1 < τ) :
    let K := blockIntegralOp a b hab k x hk
    let g_δ : ℝ → EuclideanSpace ℝ (Fin (totalCount n)) :=
      fun δ ↦ gExact + scaledNoiseVec δ gExact w
    (∀ δ : ℝ, δ ≠ 0 → gExact ≠ 0 → w ≠ 0 →
      ‖K (minNormSol a b hab k x hk gExact) - g_δ δ‖ < τ * ‖scaledNoiseVec δ gExact w‖) ∧
      Tendsto (fun δ : ℝ ↦ blockTeigSol a b hab k x hk
        (blockMorozovParam a b hab k x hk (g_δ δ) τ ‖scaledNoiseVec δ gExact w‖) (g_δ δ))
        (nhds 0) (nhds (minNormSol a b hab k x hk gExact)) := by
  intro K g_δ; have hK_exact : K (minNormSol a b hab k x hk gExact) = gExact :=
    (eq_minNormSol_of_blockGramMatrix_mulVec hab k x hk
      (minNormSol_eq_sum_spectralCoeff hab k x hk hpos gExact).1).2
  refine ⟨fun δ hδ hg hw ↦ ?_, ?_⟩
  · rw [show K (minNormSol a b hab k x hk gExact) - g_δ δ = -scaledNoiseVec δ gExact w by
      simp only [hK_exact, g_δ, sub_add_cancel_left], norm_neg]
    have hnorm_pos : 0 < ‖scaledNoiseVec δ gExact w‖ := by
      rw [norm_scaledNoiseVec hn]; exact mul_pos (mul_pos (div_pos (abs_pos.mpr hδ)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) (norm_pos_iff.mpr hg)) (norm_pos_iff.mpr hw)
    linarith [mul_lt_mul_of_pos_right hτ hnorm_pos]
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀, hconv⟩ := blockTeigSol_morozov_converges hab k x hk hpos gExact
      (by linarith : 0 ≤ τ) ε hε
    have hcont : Continuous (fun δ : ℝ ↦ ‖scaledNoiseVec δ gExact w‖) := by
      rw [show (fun δ : ℝ ↦ ‖scaledNoiseVec δ gExact w‖) =
          fun δ ↦ (|δ| / Real.sqrt (totalCount n)) * ‖gExact‖ * ‖w‖ from
        funext fun δ ↦ norm_scaledNoiseVec hn δ gExact w]; fun_prop
    have h0 : ‖scaledNoiseVec (0 : ℝ) gExact w‖ = 0 := by
      rw [scaledNoiseVec_def, zero_div, zero_smul, norm_zero]
    filter_upwards [hcont.continuousAt.eventually (h0 ▸ gt_mem_nhds hδ₀)] with δ hδ_lt
    rw [dist_eq_norm]; exact hconv _ (norm_nonneg _) hδ_lt (g_δ δ)
      (by simp only [g_δ, add_sub_cancel_left, le_rfl])
end BlockCollocation

private lemma integral_quartic_unit (a₄ a₃ a₂ a₁ : ℝ) :
    (∫ t in (0 : ℝ)..1, a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t) =
      a₄ / 5 + a₃ / 4 + a₂ / 3 + a₁ / 2 := by
  have ci : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 1 :=
    fun _ hg ↦ hg.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_const_mul a₁, integral_id]
  simp [intervalIntegral.integral_const_mul, integral_pow]; ring

/-- Genuine-carrier counterexample for the degenerate last-mode case in Remark 4.2
(`README.md#formalization-notes`
anchor, lines 1166–1168): on `DirichletCurvatureSpace 0 1 zero_lt_one`, a 2-equation collocation
system with positive-definite `blockGramMatrix`, `gExact ≠ 0`, and `τ = 2 > 1` satisfies
`blockMorozovParam ... g_δ τ δ ≤ 1 < 2` for every `δ > 0` (and `= 1` on `(0, 1)`), while
`blockTeigSol` still converges to `minNormSol ... gExact` as `δ → 0⁺`. -/
theorem exists_posDef_collocation_morozovParam_lt_totalCount :
    ∃ (n : Fin 2 → ℕ) (k : Fin 2 → ℝ → ℝ → ℝ) (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
      (hk : ∀ ℓ i, IntegrableOn (k ℓ (x ℓ i)) (Icc 0 1))
      (gExact : EuclideanSpace ℝ (Fin (totalCount n))) (τ : ℝ),
      totalCount n = 2 ∧ (blockGramMatrix 0 1 zero_lt_one k x hk).PosDef ∧ 1 < τ ∧ gExact ≠ 0 ∧
      blockIntegralOp 0 1 zero_lt_one k x hk (minNormSol 0 1 zero_lt_one k x hk gExact) = gExact ∧
      (∀ δ : ℝ, 0 < δ → let g_δ := (1 + δ) • gExact
        ‖g_δ - gExact‖ = δ ∧ blockMorozovParam 0 1 zero_lt_one k x hk g_δ τ δ ≤ 1) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        blockMorozovParam 0 1 zero_lt_one k x hk ((1 + δ) • gExact) τ δ = 1) ∧
      Tendsto (fun δ : ℝ ↦ blockTeigSol 0 1 zero_lt_one k x hk
        (blockMorozovParam 0 1 zero_lt_one k x hk ((1 + δ) • gExact) τ |δ|) ((1 + δ) • gExact))
        (nhdsWithin 0 (Ioi 0)) (nhds (minNormSol 0 1 zero_lt_one k x hk gExact)) := by
  let n : Fin 2 → ℕ := fun _ ↦ 1; let x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ := fun _ _ ↦ 1 / 2
  let k : Fin 2 → ℝ → ℝ → ℝ := fun ℓ _ t ↦ if ℓ = 0 then 1 else 2 * t - 1
  have hk : ∀ ℓ i, IntegrableOn (k ℓ (x ℓ i)) (Icc 0 1) := fun ℓ _ ↦ by
    fin_cases ℓ <;> exact Continuous.integrableOn_Icc (by dsimp [k]; fun_prop)
  have htot : totalCount n = 2 := by rw [totalCount_def, Fin.sum_univ_two]; rfl
  let K := blockIntegralOp 0 1 zero_lt_one k x hk
  let F₁ : ℝ → ℝ := fun t ↦ 6 * t - 6 * t ^ 2
  let F₂ : ℝ → ℝ := fun t ↦ -60 * t ^ 3 + 90 * t ^ 2 - 30 * t
  have hF₁ : HasDirichletCurvature 0 1 F₁ := ⟨by norm_num [F₁], by norm_num [F₁],
    hasCurvatureSobolev_of_contDiffOn zero_lt_one (by dsimp [F₁]; fun_prop)⟩
  have hF₂ : HasDirichletCurvature 0 1 F₂ := ⟨by norm_num [F₂], by norm_num [F₂],
    hasCurvatureSobolev_of_contDiffOn zero_lt_one (by dsimp [F₂]; fun_prop)⟩
  let f₁ := DirichletCurvatureSpace.ofHasDirichletCurvature (hab := zero_lt_one) hF₁
  let f₂ := DirichletCurvatureSpace.ofHasDirichletCurvature (hab := zero_lt_one) hF₂
  let i₀ : Fin (totalCount n) := ⟨0, by omega⟩; let i₁ : Fin (totalCount n) := ⟨1, by omega⟩
  have hlex0 : lexIndexEquiv n ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ = i₀ := by ext; simp [i₀]
  have hlex1 : lexIndexEquiv n ⟨1, ⟨0, Nat.zero_lt_one⟩⟩ = i₁ := by
    ext; simp [lexIndexEquiv_apply_val, i₁, prefixCount_succ n (by omega : 0 < 2), n]
  have hint : ∀ (ℓ : Fin 2) (F : ℝ → ℝ) (hF : HasDirichletCurvature 0 1 F) (a₄ a₃ a₂ a₁ : ℝ),
      (∀ t, k ℓ (1 / 2) t * F t = a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t) →
      K (DirichletCurvatureSpace.ofHasDirichletCurvature hF)
        (lexIndexEquiv n ⟨ℓ, ⟨0, Nat.zero_lt_one⟩⟩) = a₄ / 5 + a₃ / 4 + a₂ / 3 + a₁ / 2 :=
    fun ℓ F hF a₄ a₃ a₂ a₁ hp ↦ by
      rw [blockIntegralOp_apply, ← integral_quartic_unit a₄ a₃ a₂ a₁]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_lt_one.le] at ht; simp only [x, zeroExtend_of_mem _ ht]; exact hp t
  have hKf : K f₁ i₀ = 1 ∧ K f₁ i₁ = 0 ∧ K f₂ i₀ = 0 ∧ K f₂ i₁ = 1 :=
    ⟨by rw [← hlex0, hint 0 F₁ hF₁ 0 0 (-6) 6 (fun t ↦ by simp [k, F₁]; ring)]; norm_num,
      by rw [← hlex1, hint 1 F₁ hF₁ 0 (-12) 18 (-6) (fun t ↦ by simp [k, F₁]; ring)]; norm_num,
      by rw [← hlex0, hint 0 F₂ hF₂ 0 (-60) 90 (-30) (fun t ↦ by simp [k, F₂]; ring)]; norm_num,
      by rw [← hlex1, hint 1 F₂ hF₂ (-120) 240 (-150) 30 (fun t ↦ by simp [k, F₂]; ring)]; norm_num⟩
  have hpos : (blockGramMatrix 0 1 zero_lt_one k x hk).PosDef := by
    rw [blockGramMatrix_def, K.posDef_gramMatrix_iff_surjective]
    intro y; refine ⟨y i₀ • f₁ + y i₁ • f₂, ?_⟩; ext ⟨val, isLt⟩
    rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
    · change (K (y i₀ • f₁ + y i₁ • f₂)) i₀ = y i₀; simp [map_add, map_smul, hKf.1, hKf.2.2.1]
    · change (K (y i₀ • f₁ + y i₁ • f₂)) i₁ = y i₁; simp [map_add, map_smul, hKf.2.1, hKf.2.2.2]
  let gExact : EuclideanSpace ℝ (Fin (totalCount n)) := K.gramEigvec i₀
  have hg_norm : ‖gExact‖ = 1 := K.gramEigvec.orthonormal.1 i₀
  have hK_exact : K (minNormSol 0 1 zero_lt_one k x hk gExact) = gExact :=
    (eq_minNormSol_of_blockGramMatrix_mulVec zero_lt_one k x hk
      (minNormSol_eq_sum_spectralCoeff zero_lt_one k x hk hpos gExact).1).2
  have hlast0 : ∀ α : ℝ, ⟪K.gramEigvec ⟨totalCount n - 1, by omega⟩, α • gExact⟫_ℝ = 0 := fun α ↦ by
    have hidx : (⟨totalCount n - 1, by omega⟩ : Fin (totalCount n)) ≠ i₀ := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp [i₀] at hv; omega
    rw [inner_smul_right, orthonormal_iff_ite.mp K.gramEigvec.orthonormal, ite_eq_right hidx]
    exact mul_zero α
  have hle_one : ∀ δ : ℝ, 0 < δ →
      blockMorozovParam 0 1 zero_lt_one k x hk ((1 + δ) • gExact) 2 δ ≤ 1 := fun δ _ ↦ by
    rw [blockMorozovParam_def]
    have hlt := (K.morozovTruncParam_lt_of_last_inner_eq_zero K.gramMatrix_mulVec_gramEigvec
      (gramEigval_pos zero_lt_one k x hk hpos) ((1 + δ) • gExact) (by omega) (hlast0 (1 + δ))
      (by norm_num : (0 : ℝ) ≤ 2)).1 δ; dsimp only [K] at hlt; omega
  have hsub : ∀ δ : ℝ, (1 + δ) • gExact - gExact = δ • gExact :=
    fun δ ↦ by rw [add_smul, one_smul, add_sub_cancel_left]
  refine ⟨n, k, x, hk, gExact, 2, htot, hpos, by norm_num, K.gramEigvec.orthonormal.ne_zero i₀,
    hK_exact, fun δ hδ ↦ ⟨?_, hle_one δ hδ⟩, fun δ hδ hδ1 ↦ ?_, ?_⟩
  · rw [hsub δ, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, hg_norm, mul_one]
  · apply le_antisymm (hle_one δ hδ); by_contra hlt
    have h0 : blockMorozovParam 0 1 zero_lt_one k x hk ((1 + δ) • gExact) 2 δ = 0 := by omega
    have htail := ContinuousLinearMap.sum_tail_morozovTruncParam_le K.gramEigvec
      ((1 + δ) • gExact) 2 δ
    rw [← blockMorozovParam_def, h0] at htail
    have hmem : i₀ ∈ Finset.univ.filter (fun ℓ : Fin (totalCount n) ↦ 0 ≤ ℓ.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Nat.zero_le _⟩
    have hsingle := Finset.single_le_sum
      (f := fun ℓ : Fin (totalCount n) ↦ ⟪K.gramEigvec ℓ, (1 + δ) • gExact⟫_ℝ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    rw [show ⟪K.gramEigvec i₀, (1 + δ) • gExact⟫_ℝ = 1 + δ by
      rw [inner_smul_right, orthonormal_iff_ite.mp K.gramEigvec.orthonormal,
        ite_eq_left rfl, mul_one]] at hsingle; nlinarith [le_trans hsingle htail]
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀, hconv⟩ := blockTeigSol_morozov_converges zero_lt_one k x hk hpos gExact
      (by norm_num : (0 : ℝ) ≤ 2) ε hε
    filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Metric.ball_mem_nhds 0 hδ₀)] with δ ⟨_, hδ_lt⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hδ_lt; rw [dist_eq_norm]
    exact hconv |δ| (abs_nonneg δ) hδ_lt ((1 + δ) • gExact)
      (by rw [hsub δ, norm_smul, Real.norm_eq_abs, hg_norm, mul_one])
end Papers.arxiv_2201_12054
