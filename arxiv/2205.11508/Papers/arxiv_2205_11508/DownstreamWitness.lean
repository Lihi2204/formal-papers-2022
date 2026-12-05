module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.DownstreamBounds
public import Papers.arxiv_2205_11508.VICRegLinear
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Summary Unification Corollaries and Joint Non-Vacuity Benchmarks

This module formalizes the remaining unification diagram edges from `fig:summary` (linear SimCLR
and linear VICReg to PCA, plus symmetric-`G` LPP–CCA generalized-eigenvalue equivalence) and the
joint intended-domain non-vacuity benchmarks from Randall Balestriero and Yann LeCun, *Contrastive
and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral Embedding Methods*
(`arXiv:2205.11508v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».normalizedSupervisedRelation_posSemidef`: positive semidefiniteness
  of class-normalized supervised relation matrices.
* `Papers.«arxiv-2205.11508».summary_simclr_linear_pca`,
  `Papers.«arxiv-2205.11508».summary_lpp_cca_of_isSymm`,
  `Papers.«arxiv-2205.11508».summary_vicreg_linear_pca_eigenvector`: unification-diagram
  corollaries (`content/summary_figure.tex`).
* `Papers.«arxiv-2205.11508».joint_ssl_intended_domain_benchmark`,
  `Papers.«arxiv-2205.11508».vicreg_downstream_optimal_intended_domain_witness`: joint
  unconditional intended-domain non-vacuity witnesses across VICReg, LPP, SimCLR, BarlowTwins,
  CCA, and downstream linear probes.

## Source correspondence

* `content/summary_figure.tex`: `\label{fig:summary}`.
* `content/downstream.tex`: `\label{sec:same_coin}`, `\label{thm:optimal}`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### 1. Summary Unification Diagram Corollaries (`fig:summary`) -/

/-- **Linear SimCLR with Sample Gram Matrix Recovers PCA** (`content/summary_figure.tex:45`,
`content/simclr.tex:182,195-197`): taking `Φ = X` and `G = X * Xᵀ` (`K ≤ D`), `kernelPcaHead`
globally minimizes `kernelMdsLoss (X * Xᵀ) X W` and attains the exact PCA tail eigenvalue error. -/
theorem summary_simclr_linear_pca {N D K : ℕ} (hKD : K ≤ D) (X : Matrix (Fin N) (Fin D) ℝ) :
    (∀ W : Matrix (Fin D) (Fin K) ℝ,
      kernelMdsLoss (X * Xᵀ) X (kernelPcaHead hKD X) ≤ kernelMdsLoss (X * Xᵀ) X W) ∧
    kernelMdsLoss (X * Xᵀ) X (kernelPcaHead hKD X) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin N)) ↦ K ≤ (i : ℕ)),
        ((posSemidef_mul_transpose_self X).isHermitian.eigenvalues₀ i) ^ 2 := by
  refine ⟨fun W ↦ ?_, kernelMdsLoss_kernelPcaHead hKD X⟩
  rw [kernelMdsLoss_kernelPcaHead hKD X]
  exact sum_sq_eigenvalues₀_le_kernelMdsLoss X W

/-- **LPP ↔ CCA Correspondence for Symmetric Relation `G`** (`content/summary_figure.tex:57`):
writing `Lx = Xᵀ * graphLaplacian G * X`, `Gx = Xᵀ * G * X`, and `Dx = Xᵀ * degreeMatrix G * X`,
we have `Lx + Gx = Dx`, and whenever `Lx.PosDef` and `Gx.PosSemidef`, the generalized eigenvalue
problem `Gx *ᵥ u = lam • (Lx *ᵥ u)` (`-1 < lam`) matches `(Dx⁻¹ * Gx) *ᵥ u = (lam / (1 + lam)) • u`.
-/
theorem summary_lpp_cca_of_isSymm {N D : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ)
    (hLx : (Xᵀ * graphLaplacian G * X).PosDef) (hGx : (Xᵀ * G * X).PosSemidef)
    (u : Fin D → ℝ) {lam : ℝ} (hlam : -1 < lam) :
    let Lx := Xᵀ * graphLaplacian G * X
    let Gx := Xᵀ * G * X
    let Dx := Xᵀ * degreeMatrix G * X
    Lx + Gx = Dx ∧ Dx.PosDef ∧
      (Gx *ᵥ u = lam • (Lx *ᵥ u) ↔ (Dx⁻¹ * Gx) *ᵥ u = (lam / (1 + lam)) • u) := by
  intro Lx Gx Dx
  have hsum : Lx + Gx = Dx := by
    dsimp only [Lx, Gx, Dx]; rw [graphLaplacian_def]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have hDx : Dx.PosDef := hsum ▸ posDef_within_add_between hLx hGx
  refine ⟨hsum, hDx, ?_⟩
  simpa only [← hsum] using lda_iff_supervised_cca_eigenvec hLx hGx u hlam

/-- **Linear VICReg PCA Eigenvector Preservation** (`content/summary_figure.tex:47`): when `X` is
column-centered and the sample Gram matrix `G = X * Xᵀ` has isotropic degree `c • 1`, every PCA
eigenvector `v` of `Xᵀ * X` with eigenvalue `μ` is an eigenvector of
`linearVicregTargetMatrix α γ (X * Xᵀ) X` with eigenvalue
`(N : ℝ)⁻¹ * μ - (γ / (α * (N : ℝ))) * (c * μ - μ ^ 2)`. -/
theorem summary_vicreg_linear_pca_eigenvector {N D : ℕ} (α γ c μ : ℝ)
    {X : Matrix (Fin N) (Fin D) ℝ} (hX : IsColumnCentered X)
    (hdeg : degreeMatrix (X * Xᵀ) = c • 1)
    {v : Fin D → ℝ} (hv : (Xᵀ * X) *ᵥ v = μ • v) :
    linearVicregTargetMatrix α γ (X * Xᵀ) X *ᵥ v =
      ((N : ℝ)⁻¹ * μ - (γ / (α * (N : ℝ))) * (c * μ - μ ^ 2)) • v := by
  have hcov : empiricalCov X = (N : ℝ)⁻¹ • (Xᵀ * X) := by
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hX]
  have hXLX : Xᵀ * graphLaplacian (X * Xᵀ) * X =
      c • (Xᵀ * X) - (Xᵀ * X) * (Xᵀ * X) := by
    rw [graphLaplacian_def, hdeg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hsq : (Xᵀ * X * (Xᵀ * X)) *ᵥ v = μ ^ 2 • v := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
  rw [linearVicregTargetMatrix_def, hcov, hXLX, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hv, hsq]
  ext d
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Joint Intended-Domain Non-Vacuity Benchmarks -/

/-- The class-normalized supervised relation matrix `normalizedSupervisedRelation y` is symmetric
positive semidefinite for every label vector `y`. -/
theorem normalizedSupervisedRelation_posSemidef {N C : ℕ} (y : Fin N → Fin C) :
    (normalizedSupervisedRelation y).PosSemidef := by
  let B : Matrix (Fin N) (Fin C) ℝ :=
    Matrix.of fun i c ↦ if y i = c then Real.sqrt (classCount y c : ℝ)⁻¹ else 0
  have hBB : B * Bᴴ = normalizedSupervisedRelation y := by
    ext i j; rw [Matrix.mul_apply, normalizedSupervisedRelation_apply]
    by_cases hij : y i = y j
    · rw [Finset.sum_eq_single (y i) (fun c _ hc ↦ by simp [B, hc.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [B, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial, hij, ↓reduceIte]
      exact Real.mul_self_sqrt (by positivity)
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hci : y i = c
      · simp [B, show y j ≠ c from fun h ↦ hij (hci.trans h.symm)]
      · simp [B, hci]
  exact hBB ▸ Matrix.posSemidef_self_mul_conjTranspose B

/-- **Joint Intended-Domain Non-Vacuity Benchmark (`N = 4, D = 2, K = 2, C = 2`)**: on a single
explicit balanced 2-class dataset `(X, y, Y)` with centered inputs `X`, positive-definite
`empiricalCov X` and `totalScatter X`, supervised relation graphs `supervisedRelation y` and
`normalizedSupervisedRelation y`, positive-semidefinite block relation `G_psd = (1 / 2) • (1 +
supervisedRelation y)`, and centered binary target `Y`, all standing hypotheses and zero-error
optimality conditions across VICReg, LPP, SimCLR, CCA, and downstream linear probing hold
simultaneously. -/
theorem joint_ssl_intended_domain_benchmark :
    let y : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, -1; -2, 1; -1, -1]
    let Y : Matrix (Fin 4) (Fin 2) ℝ := !![(1 : ℝ), -1; 1, -1; -1, 1; -1, 1]
    let G_norm := normalizedSupervisedRelation y
    let G_sup := supervisedRelation y
    let G_psd : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ)⁻¹ • (1 + G_sup)
    let Xb := G_sup * X
    let Zstar : Matrix (Fin 4) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1; -1, 1; -1, -1]
    let Z_sim : Matrix (Fin 4) (Fin 2) ℝ :=
      !![(Real.sqrt 2)⁻¹, 0; (Real.sqrt 2)⁻¹, 0; 0, (Real.sqrt 2)⁻¹; 0, (Real.sqrt 2)⁻¹]
    IsColumnCentered X ∧ IsColumnCentered Y ∧ Y ≠ 0 ∧
      (empiricalCov X).PosDef ∧ (totalScatter X).PosDef ∧
      G_norm.PosSemidef ∧ IsSymmetricGraph G_sup ∧ IsRightStochasticGraph G_sup ∧
      G_psd.PosSemidef ∧ mdsLoss G_psd Z_sim = 0 ∧
      (Xᵀ * degreeMatrix G_sup * X).PosDef ∧ (Xᵀ * graphLaplacian G_sup * X).PosDef ∧
      (Xᵀ * X).PosDef ∧ (Xbᵀ * Xb).PosDef ∧
      IsColumnCentered Zstar ∧ empiricalCov Zstar = 1 ∧
      vicregSpectralMatrix 4 1 G_sup * Zstar = Zstar * Matrix.diagonal ![(1 : ℝ), 1 / 2] ∧
      IsLEFeasible G_sup ((2 : ℝ)⁻¹ • Zstar) ∧
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G_sup.toEuclideanLin ∧
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G_psd.toEuclideanLin ∧
      (∃ W : Matrix (Fin 2) (Fin 2) ℝ, linearProbeLoss Y Zstar W = 0) ∧
      ∃ W : Matrix (Fin 2) (Fin 2) ℝ, linearProbeLoss Y Z_sim W = 0 := by
  intro y X Y G_norm G_sup G_psd Xb Zstar Z_sim
  have hXcent : IsColumnCentered X := by
    rw [isColumnCentered_iff]; intro d; fin_cases d <;> simp [X, Fin.sum_univ_four]
  have hYcent : IsColumnCentered Y := by
    rw [isColumnCentered_iff]; intro c; fin_cases c <;> simp [Y, Fin.sum_univ_four]
  have hXTX_eq : Xᵀ * X = Matrix.diagonal ![(10 : ℝ), 4] := by
    ext d1 d2; fin_cases d1 <;> fin_cases d2 <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hXTX_pd : (Xᵀ * X).PosDef :=
    hXTX_eq ▸ Matrix.PosDef.diagonal fun d ↦ by fin_cases d <;> norm_num
  have htot_pd : (totalScatter X).PosDef := by
    have htot_eq : totalScatter X = Matrix.diagonal ![(5 / 2 : ℝ), 1] := by
      rw [totalScatter_def, hXTX_eq]; ext d1 d2; fin_cases d1 <;> fin_cases d2
      all_goals norm_num [Matrix.diagonal_apply]
    exact htot_eq ▸ Matrix.PosDef.diagonal fun d ↦ by fin_cases d <;> norm_num
  have hcov_pd : (empiricalCov X).PosDef := by
    rw [empiricalCov_def, totalScatter_def, Matrix.mul_assoc,
      centeringMatrix_mul_eq_self_of_isColumnCentered hXcent] at *; exact htot_pd
  have hGsup_eq : G_sup = !![(0 : ℝ), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G_sup, y, supervisedRelation_apply]
  have hGsup_symm : IsSymmetricGraph G_sup := by
    rw [isSymmetricGraph_iff, isZeroDiagNonneg_iff]
    exact ⟨supervisedRelation_isSymm y, fun i ↦ by fin_cases i <;> simp [hGsup_eq],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hGsup_eq]⟩
  have hZZ_psd : Z_sim * Z_simᵀ = G_psd := by
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z_sim, G_psd, hGsup_eq, Matrix.mul_apply, Fin.sum_univ_two, hsq]
  have hdeg_sup : degreeMatrix G_sup = 1 := by
    rw [degreeMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [degreeVec_apply, hGsup_eq, Fin.sum_univ_four]
  have hZcent : IsColumnCentered Zstar := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [Zstar, Fin.sum_univ_four]
  have hXb_pd : (Xbᵀ * Xb).PosDef := by
    have hGsup2 : G_supᵀ * G_sup = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hGsup_eq, Matrix.mul_apply, Fin.sum_univ_four]
    have hXb2 : Xbᵀ * Xb = Xᵀ * X := by
      dsimp [Xb]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G_supᵀ, hGsup2,
        Matrix.one_mul]
    exact hXb2 ▸ hXTX_pd
  refine ⟨hXcent, hYcent, fun h ↦ by simpa [Y] using congrArg (fun M ↦ M 0 0) h, hcov_pd,
    htot_pd, normalizedSupervisedRelation_posSemidef y, hGsup_symm,
    (isRightStochasticGraph_iff G_sup).mpr ⟨((isSymmetricGraph_iff G_sup).mp hGsup_symm).2,
      fun i ↦ by fin_cases i <;> simp [hGsup_eq, Fin.sum_univ_four]⟩,
    by have hct : Z_simᵀ = Z_simᴴ := by ext i j; rfl
       rw [← hZZ_psd, hct]; exact Matrix.posSemidef_self_mul_conjTranspose Z_sim,
    by rw [mdsLoss_def, hZZ_psd, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)],
    by rw [hdeg_sup, Matrix.mul_one]; exact hXTX_pd,
    by have hlap_eq : Xᵀ * graphLaplacian G_sup * X = Matrix.diagonal ![(2 : ℝ), 8] := by
         rw [graphLaplacian_def, hdeg_sup]; ext d1 d2; fin_cases d1 <;> fin_cases d2 <;>
           simp [X, hGsup_eq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
       exact hlap_eq ▸ Matrix.PosDef.diagonal fun d ↦ by fin_cases d <;> norm_num,
    hXTX_pd, hXb_pd, hZcent,
    by rw [empiricalCov_def, Matrix.mul_assoc,
         centeringMatrix_mul_eq_self_of_isColumnCentered hZcent]
       ext k1 k2; fin_cases k1 <;> fin_cases k2 <;>
         simp [Zstar, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num,
    by rw [vicregSpectralMatrix_def, graphLaplacian_def, hdeg_sup, Matrix.sub_mul,
         centeringMatrix_mul_eq_self_of_isColumnCentered hZcent]
       ext i k; fin_cases i <;> fin_cases k <;>
         simp [Zstar, hGsup_eq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring,
    (isLEFeasible_iff _ _).mpr (by rw [hdeg_sup, Matrix.mul_one]; exact ⟨by
      rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [Zstar, Fin.sum_univ_four],
      by ext k1 k2; fin_cases k1 <;> fin_cases k2 <;>
        simp [Zstar, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num⟩),
    range_le_of_mul_eq (B := Y) (by
      ext i c; fin_cases i <;> fin_cases c <;> simp [hGsup_eq, Y, Matrix.mul_apply,
        Fin.sum_univ_four]),
    range_le_of_mul_eq (B := Y) (by
      ext i c; fin_cases i <;> fin_cases c <;>
        simp [G_psd, hGsup_eq, Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num),
    ⟨!![(1 : ℝ), -1; 0, 0], (linearProbeLoss_eq_zero_iff_sub _ _ _).mpr (by
      ext i c; fin_cases i <;> fin_cases c <;> simp [Zstar, Y, Matrix.mul_apply,
        Fin.sum_univ_two])⟩,
    ⟨!![Real.sqrt 2, -Real.sqrt 2; -Real.sqrt 2, Real.sqrt 2],
      (linearProbeLoss_eq_zero_iff_sub _ _ _).mpr (by
        ext i c; fin_cases i <;> fin_cases c <;> simp [Z_sim, Y, Matrix.mul_apply,
          Fin.sum_univ_two])⟩⟩

private lemma witness_gNorm_data :
    let G_norm := normalizedSupervisedRelation (![0, 0, 1, 1] : Fin 4 → Fin 2)
    G_norm.PosSemidef ∧ degreeMatrix G_norm = (1 : ℝ) • 1 ∧
      (centeringMatrix 4 * G_norm).rank = 1 := by
  intro G_norm
  have hcc0 : classCount (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 = 2 := by rw [classCount_def]; decide
  have hcc1 : classCount (![0, 0, 1, 1] : Fin 4 → Fin 2) 1 = 2 := by rw [classCount_def]; decide
  have hGeq : G_norm =
      !![(2 : ℝ)⁻¹, 2⁻¹, 0, 0; 2⁻¹, 2⁻¹, 0, 0; 0, 0, 2⁻¹, 2⁻¹; 0, 0, 2⁻¹, 2⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G_norm, normalizedSupervisedRelation_apply, hcc0, hcc1]
  have hdeg_norm : degreeMatrix G_norm = (1 : ℝ) • 1 := by
    rw [degreeMatrix_def, one_smul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [degreeVec_apply, hGeq, Fin.sum_univ_four] <;> norm_num
  have hMG_norm_eq : centeringMatrix 4 * G_norm =
      !![(4 : ℝ)⁻¹, 4⁻¹, -4⁻¹, -4⁻¹; 4⁻¹, 4⁻¹, -4⁻¹, -4⁻¹;
         -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹; -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [centeringMatrix_def, hGeq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hrank_norm : (centeringMatrix 4 * G_norm).rank = 1 := by
    let u : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(2 : ℝ)⁻¹, 2⁻¹, -2⁻¹, -2⁻¹] i
    have hu : centeringMatrix 4 * G_norm = u * uᵀ := by
      rw [hMG_norm_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [u, Matrix.mul_apply, Function.swap] <;> norm_num
    refine le_antisymm (hu ▸ (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width u).trans
      (by simp))) (rank_pos_of_entry_ne_zero (i := 0) (j := 0) (by rw [hMG_norm_eq]; norm_num))
  exact ⟨normalizedSupervisedRelation_posSemidef _, hdeg_norm, hrank_norm⟩

private lemma witness_gReg_data :
    let G_reg := normalizedSupervisedRelation (![0, 0, 1, 2] : Fin 4 → Fin 3)
    let G_cent := centeringMatrix 4 * G_reg
    G_reg.PosSemidef ∧ degreeMatrix G_reg = (1 : ℝ) • 1 ∧ G_cent.rank = 2 ∧
      G_cent.PosSemidef ∧ IsColumnCentered G_cent := by
  intro G_reg G_cent
  have hcc0 : classCount (![0, 0, 1, 2] : Fin 4 → Fin 3) 0 = 2 := by rw [classCount_def]; decide
  have hcc1 : classCount (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 1 := by rw [classCount_def]; decide
  have hcc2 : classCount (![0, 0, 1, 2] : Fin 4 → Fin 3) 2 = 1 := by rw [classCount_def]; decide
  have hGeq : G_reg = !![(2 : ℝ)⁻¹, 2⁻¹, 0, 0; 2⁻¹, 2⁻¹, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G_reg, normalizedSupervisedRelation_apply, hcc0, hcc1, hcc2]
  have hreg_psd := normalizedSupervisedRelation_posSemidef (![0, 0, 1, 2] : Fin 4 → Fin 3)
  have hdeg_reg : degreeMatrix G_reg = (1 : ℝ) • 1 := by
    rw [degreeMatrix_def, one_smul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [degreeVec_apply, hGeq, Fin.sum_univ_four] <;> norm_num
  have hMG_reg_eq : G_cent =
      !![(4 : ℝ)⁻¹, 4⁻¹, -4⁻¹, -4⁻¹; 4⁻¹, 4⁻¹, -4⁻¹, -4⁻¹;
         -4⁻¹, -4⁻¹, 3 / 4, -4⁻¹; -4⁻¹, -4⁻¹, -4⁻¹, 3 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G_cent, centeringMatrix_def, hGeq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hrank_reg : G_cent.rank = 2 := by
    let B : Matrix (Fin 4) (Fin 2) ℝ := !![(4 : ℝ)⁻¹, -4⁻¹; 4⁻¹, -4⁻¹; -4⁻¹, 3 / 4; -4⁻¹, -4⁻¹]
    have hBC : G_cent = B * !![(1 : ℝ), 1, 0, -2; 0, 0, 1, -1] := by
      rw [hMG_reg_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine le_antisymm (hBC ▸ (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width B).trans
      (by simp))) ?_
    have hB_rank : B.rank = 2 := by
      simpa using (Matrix.rank_eq_card_iff_mulVec_injective B).mpr fun u v huv ↦ by
        have h0 := congrFun huv 0; have h2 := congrFun huv 2
        norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
        ext k; fin_cases k <;> simp <;> linarith
    have hC_sub : LinearMap.range B.toEuclideanLin ≤ LinearMap.range G_cent.toEuclideanLin :=
      range_le_of_mul_eq (A := G_cent) (B := !![(1 : ℝ), 0; 0, 0; 0, 1; 0, 0]) (by
        rw [hMG_reg_eq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, Matrix.mul_apply, Fin.sum_univ_four])
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← hB_rank,
      Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Submodule.finrank_mono hC_sub
  have hGcent_psd : G_cent.PosSemidef :=
    (regular_comm_centeringMatrix (by norm_num) hreg_psd hdeg_reg).2.2
  have hGcent_cent : IsColumnCentered G_cent := by
    rw [isColumnCentered_iff]; intro j; fin_cases j <;> rw [hMG_reg_eq] <;>
      simp [Fin.sum_univ_four] <;> norm_num
  exact ⟨hreg_psd, hdeg_reg, hrank_reg, hGcent_psd, hGcent_cent⟩

private lemma witness_vicreg_regular_gNorm :
    let G_norm := normalizedSupervisedRelation (![0, 0, 1, 1] : Fin 4 → Fin 2)
    ∃ h : G_norm.IsSymm,
      LinearMap.range (vicregOptimalRepr (1 * 1) 1 h (by decide : 1 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4 * G_norm).toEuclideanLin := by
  rcases witness_gNorm_data with ⟨hpsd, hdeg, hrk⟩
  exact ⟨hpsd.isHermitian.isSymm, (exists_vicreg_regular_downstream_optimal_iff (by norm_num)
    zero_lt_one zero_lt_one hpsd hdeg hrk (by decide)).2.2.1⟩

private lemma witness_vicreg_regular_gReg :
    let G_reg := normalizedSupervisedRelation (![0, 0, 1, 2] : Fin 4 → Fin 3)
    ∃ h : G_reg.IsSymm,
      LinearMap.range (vicregOptimalRepr (1 * 1) 1 h (by decide : 2 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4 * G_reg).toEuclideanLin := by
  rcases witness_gReg_data with ⟨hpsd, hdeg, hrk, _, _⟩
  exact ⟨hpsd.isHermitian.isSymm, (exists_vicreg_regular_downstream_optimal_iff (by norm_num)
    zero_lt_one zero_lt_one hpsd hdeg hrk (by decide)).2.2.1⟩

private lemma witness_vicreg_gCent :
    let G_cent := centeringMatrix 4 * normalizedSupervisedRelation (![0, 0, 1, 2] : Fin 4 → Fin 3)
    ∃ h : G_cent.IsSymm,
      LinearMap.range (vicregOptimalRepr 1 1 h (by decide : 2 ≤ 4)).toEuclideanLin =
        LinearMap.range G_cent.toEuclideanLin := by
  rcases witness_gReg_data with ⟨_, _, hrk, hpsd, hcent⟩
  exact ⟨hpsd.isHermitian.isSymm, (exists_vicreg_downstream_optimal_iff (by norm_num)
    zero_lt_one zero_lt_one hpsd hcent hrk (by decide)).2.1⟩

private lemma witness_vicreg_gPd :
    let G_pd : Matrix (Fin 4) (Fin 4) ℝ :=
      1 + normalizedSupervisedRelation (![0, 0, 1, 1] : Fin 4 → Fin 2)
    ∃ h : G_pd.IsSymm,
      LinearMap.range (vicregOptimalRepr (2 * 1 * (‖graphLaplacian G_pd‖ + 1)) 1 h
          (by decide : 3 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4).toEuclideanLin := by
  have hpd := Matrix.PosDef.one.add_posSemidef witness_gNorm_data.1
  exact ⟨hpd.isHermitian.isSymm, (exists_vicreg_posDef_range_eq (by norm_num) hpd
    (by decide : 4 - 1 ≤ 3) (by decide : 3 ≤ 4) zero_lt_one).2.2.1⟩

private lemma witness_simclr_gCent :
    let G_cent := centeringMatrix 4 * normalizedSupervisedRelation (![0, 0, 1, 2] : Fin 4 → Fin 3)
    ∃ Z : Matrix (Fin 4) (Fin 2) ℝ, mdsLoss G_cent Z = 0 ∧
      ∀ (C : ℕ) (Y : Matrix (Fin 4) (Fin C) ℝ),
        (∃ W : Matrix (Fin 2) (Fin C) ℝ, ‖Y - Z * W‖ ^ 2 = 0) ↔
          LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G_cent.toEuclideanLin := by
  rcases witness_gReg_data with ⟨_, _, hrk, hpsd, _⟩
  exact exists_simclr_downstream_optimal_iff hpsd hrk.le (by decide)

private lemma witness_barlow_gPd :
    let G_pd : Matrix (Fin 4) (Fin 4) ℝ :=
      1 + normalizedSupervisedRelation (![0, 0, 1, 1] : Fin 4 → Fin 2)
    LinearMap.range ((1 : Matrix (Fin 4) (Fin 4) ℝ) * ccaOptimalWa 1 G_pd
        (le_min le_rfl le_rfl)).toEuclideanLin = LinearMap.range G_pd.toEuclideanLin := by
  have hpd := Matrix.PosDef.one.add_posSemidef witness_gNorm_data.1
  have hres := exists_barlowTwins_posDef_range_eq (by norm_num) hpd le_rfl
  exact hres.2.2.2.2

private lemma witness_barlow_ridge_gCent :
    let G_cent := centeringMatrix 4 * normalizedSupervisedRelation (![0, 0, 1, 2] : Fin 4 → Fin 3)
    let e := finSumFinEquiv (m := 4) (n := 4)
    let Φa : Matrix (Fin (4 + 4)) (Fin 4) ℝ := Matrix.of fun p j ↦ match e.symm p with
      | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
    let Φb : Matrix (Fin (4 + 4)) (Fin 4) ℝ := Matrix.of fun p j ↦ match e.symm p with
      | Sum.inl i => G_cent i j | Sum.inr i => if i = j then Real.sqrt 1 else 0
    LinearMap.range ((1 : Matrix (Fin 4) (Fin 4) ℝ) *
      ccaOptimalWa Φa Φb (le_min (by decide : 2 ≤ 4) (by decide : 2 ≤ 4))).toEuclideanLin =
        LinearMap.range G_cent.toEuclideanLin := by
  intro G_cent e Φa Φb
  have hrk : G_cent.rank = 2 := witness_gReg_data.2.2.1
  have hres := (exists_barlowTwins_ridge_range_eq (by norm_num : 0 < 4) G_cent
    hrk.le (by decide : 2 ≤ 4) zero_lt_one (le_refl 1)).2.2.2.2.2.2.2.2 hrk
  dsimp only [Φa, Φb, e]
  convert hres <;> (rename_i p _; cases finSumFinEquiv.symm p <;> rfl)

/-- **VICReg Downstream Optimality Joint Non-Vacuity Witness (`N = 4`)**: explicitly instantiates
`exists_vicreg_regular_downstream_optimal_iff` (`G_norm` with `c = 1, K = 1` and `G_reg` with
`c = 1, K = 2 ≥ 1`), `exists_vicreg_downstream_optimal_iff` (`G_cent = centeringMatrix 4 * G_reg`
with `K = 2 ≥ 1`), `exists_vicreg_posDef_range_eq` (`G_pd = 1 + G_norm` with `K = 3`),
`exists_simclr_downstream_optimal_iff` (`G_cent`, `K = 2`), `exists_barlowTwins_posDef_range_eq`
(`G_pd`), and `exists_barlowTwins_ridge_range_eq` (`G_cent`, `K = 2`). -/
theorem vicreg_downstream_optimal_intended_domain_witness :
    let y₂ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let y₃ : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    let G_norm := normalizedSupervisedRelation y₂
    let G_reg := normalizedSupervisedRelation y₃
    let G_cent := centeringMatrix 4 * G_reg
    let G_pd : Matrix (Fin 4) (Fin 4) ℝ := 1 + G_norm
    (∃ h : G_norm.IsSymm,
      LinearMap.range (vicregOptimalRepr (1 * 1) 1 h (by decide : 1 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4 * G_norm).toEuclideanLin) ∧
    (∃ h : G_reg.IsSymm,
      LinearMap.range (vicregOptimalRepr (1 * 1) 1 h (by decide : 2 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4 * G_reg).toEuclideanLin) ∧
    (∃ h : G_cent.IsSymm,
      LinearMap.range (vicregOptimalRepr 1 1 h (by decide : 2 ≤ 4)).toEuclideanLin =
        LinearMap.range G_cent.toEuclideanLin) ∧
    (∃ h : G_pd.IsSymm,
      LinearMap.range (vicregOptimalRepr (2 * 1 * (‖graphLaplacian G_pd‖ + 1)) 1 h
          (by decide : 3 ≤ 4)).toEuclideanLin =
        LinearMap.range (centeringMatrix 4).toEuclideanLin) ∧
    (∃ Z : Matrix (Fin 4) (Fin 2) ℝ, mdsLoss G_cent Z = 0 ∧
      ∀ (C : ℕ) (Y : Matrix (Fin 4) (Fin C) ℝ),
        (∃ W : Matrix (Fin 2) (Fin C) ℝ, ‖Y - Z * W‖ ^ 2 = 0) ↔
          LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G_cent.toEuclideanLin) ∧
    LinearMap.range ((1 : Matrix (Fin 4) (Fin 4) ℝ) * ccaOptimalWa 1 G_pd
        (le_min le_rfl le_rfl)).toEuclideanLin = LinearMap.range G_pd.toEuclideanLin ∧
    (let e := finSumFinEquiv (m := 4) (n := 4)
     let Φa : Matrix (Fin (4 + 4)) (Fin 4) ℝ := Matrix.of fun p j ↦ match e.symm p with
       | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
     let Φb : Matrix (Fin (4 + 4)) (Fin 4) ℝ := Matrix.of fun p j ↦ match e.symm p with
       | Sum.inl i => G_cent i j | Sum.inr i => if i = j then Real.sqrt 1 else 0
     LinearMap.range ((1 : Matrix (Fin 4) (Fin 4) ℝ) *
       ccaOptimalWa Φa Φb (le_min (by decide : 2 ≤ 4) (by decide : 2 ≤ 4))).toEuclideanLin =
         LinearMap.range G_cent.toEuclideanLin) :=
  ⟨witness_vicreg_regular_gNorm, witness_vicreg_regular_gReg, witness_vicreg_gCent,
    witness_vicreg_gPd, witness_simclr_gCent, witness_barlow_gPd, witness_barlow_ridge_gCent⟩

end Papers.arxiv_2205_11508
