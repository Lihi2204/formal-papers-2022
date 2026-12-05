module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao,
   Wei-Jie Chen, Chun-Na Li, "Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin
   Loss", arXiv:2203.00399 (v1), https://arxiv.org/abs/2203.00399. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00399.OptimalityAndSV
public import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subproblem Derivations, Well-Posedness, and Convergence of $L'_{0/1}$-ADMM

This module formalizes the subproblem derivations, iteration well-posedness, convergence theory,
and sharpness counterexamples for $L'_{0/1}$-ADMM solving $L_{0/1}$-KSVM from
`arXiv:2203.00399v1` under standard Lean axioms:

1. **Section 3.3.2 Subproblem Derivations (`\label{ADMM}`, `\label{prox_T}`, `\label{prox_u}`,
   `\label{dk}`, `\label{wk1}`, `\label{euqation-w}`, `\label{lambda-k}`)**:
   masking projections, row-submatrix Gram decomposition and positive semidefiniteness,
   completion of the square for $L_\sigma$, global optimality of `admmUUpdate`, positive
   (semi)definiteness of the normal matrix, and equivalence of `\eqref{wk1}` and
   `\eqref{euqation-w}`.
2. **Algorithm 1 Well-Posedness (`\label{Alg-SQREDM}`)**: existence and uniqueness of single-step
   updates and infinite $L'_{0/1}$-ADMM trajectories when $\widetilde{\mathbf{K}}$ is positive
   definite and $\sigma > 0$.
3. **Section 3.3.3 & Appendix A.3 Theorem 4 (`\label{convergence}`, `\label{conver1}`)**:
   constant working-set subsequence (`\eqref{TKT}`), primal feasibility
   ($\boldsymbol{\varpi}^* = \mathbf{0}$), normal limit identity
   $\widetilde{\mathbf{K}} \alpha^* = \widetilde{\mathbf{K}} \boldsymbol{\lambda}^*$
   (`\eqref{euqation-w-1}`), P-stationarity of $(\boldsymbol{\lambda}^*, \mathbf{u}^*)$ for all
   $\gamma' \in (0, 1/\sigma)$ (and of $(\alpha^*, \mathbf{u}^*)$ when
   $\det(\widetilde{\mathbf{K}})$ is a unit), and unconditional local optimality on
   `ksvmFeasibleSet` without requiring invertibility of $\widetilde{\mathbf{K}}$.
4. **Sharpness & Proof-Step Counterexamples**:
   a period-2 Gaussian-kernel trajectory ($m = 1$) with a non-feasible cluster point (`L1214`),
   and a convergent positive-definite Gaussian-kernel trajectory ($m = 2$) failing
   `IsKSVMPStationary` at $\gamma = 1/\sigma$ (`\eqref{prox11-2}`) while satisfying it for all
   $\gamma' \in (0, 1/\sigma)$ and preserving `IsLocalMinOn`.

## Main declarations

* `Papers.arxiv_2203_00399.maskVec_add_compl`,
  `Papers.arxiv_2203_00399.inner_maskVec_compl_eq_zero`,
  `Papers.arxiv_2203_00399.rowSubmatrixGram_eq_transpose_submatrix_mul`,
  `Papers.arxiv_2203_00399.rowSubmatrixGram_add_compl`,
  `Papers.arxiv_2203_00399.posSemidef_rowSubmatrixGram`
* `Papers.arxiv_2203_00399.admmUUpdate_eq_proxL01`,
  `Papers.arxiv_2203_00399.admmAugLagrangian_eq_proxObj`,
  `Papers.arxiv_2203_00399.isMinOn_admmAugLagrangian_admmUUpdate`,
  `Papers.arxiv_2203_00399.admmAugLagrangian_sub_prox_eq_admmAlphaSubproblemObj`,
  `Papers.arxiv_2203_00399.isMinOn_admmAugLagrangian_sub_prox_iff_admmAlphaSubproblemObj`,
  `Papers.arxiv_2203_00399.isMinOn_admmAlphaSubproblemObj_iff_normalEq`
* `Papers.arxiv_2203_00399.existsUnique_isAdmmStep_of_posDef`,
  `Papers.arxiv_2203_00399.existsUnique_isAdmmTrajectory_of_posDef`
* `Papers.arxiv_2203_00399.exists_strictMono_const_workingSet`,
  `Papers.arxiv_2203_00399.admm_limit_isKSVMFeasible`,
  `Papers.arxiv_2203_00399.admm_limit_toEuclideanLin_eq`,
  `Papers.arxiv_2203_00399.admm_limit_lam_isKSVMPStationary`,
  `Papers.arxiv_2203_00399.admm_limit_isLocalMinOn`,
  `Papers.arxiv_2203_00399.ksvm_admm_limit_isLocalMinOn`
* `Papers.arxiv_2203_00399.exists_admm_periodic_clusterPt_not_feasible`,
  `Papers.arxiv_2203_00399.exists_admm_limit_not_pStationary_at_inv_sigma`

## Source correspondence

* `L01-KSVM.tex` (`arXiv:2203.00399v1`):
  Section 3.3.2 (`L463-528`), Algorithm 1 (`\label{Alg-SQREDM}`, `L529-543`), Section 3.3.3
  Theorem 4 (`\label{convergence}`, `L544-552`), and Appendix A.3 (`\label{conver1}`,
  `L1208-1258`).
  See `README.md#formalization-notes` for notes on full-sequence convergence (`L1214`) and the
  open endpoint $\gamma' \in (0, 1/\sigma)$.
-/

public noncomputable section

namespace Papers.arxiv_2203_00399

open Matrix Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Masking Projections and Row-Submatrix Gram Identities (`L485-516`) -/

/-- Orthogonal decomposition $\mathbf{v}_T + \mathbf{v}_{\overline{T}} = \mathbf{v}$ of any
Euclidean vector across $T$ and its complement $T^c$. -/
theorem maskVec_add_compl {m : ℕ} (T : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    maskVec T v + maskVec Tᶜ v = v := by
  ext i; by_cases hi : i ∈ T <;> simp [hi]

/-- Coordinatewise masked vectors on $T$ and $T^c$ are orthogonal in $\mathbb{R}^m$. -/
theorem inner_maskVec_compl_eq_zero {m : ℕ} (T : Finset (Fin m))
    (u v : EuclideanSpace ℝ (Fin m)) : ⟪maskVec T u, maskVec Tᶜ v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ T <;> simp [hi]

private theorem maskVec_add {m : ℕ} (T : Finset (Fin m)) (u v : EuclideanSpace ℝ (Fin m)) :
    maskVec T (u + v) = maskVec T u + maskVec T v := by
  ext i; by_cases hi : i ∈ T <;> simp [hi]

private theorem maskVec_smul {m : ℕ} (T : Finset (Fin m)) (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    maskVec T (c • v) = c • maskVec T v := by
  ext i; by_cases hi : i ∈ T <;> simp [hi]

private theorem toEuclideanLin_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_maskDiagMatrix {m : ℕ} (T : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : (maskDiagMatrix T).toEuclideanLin v = maskVec T v := by
  classical
  ext i; rw [maskDiagMatrix_def]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ T <;> simp [hi]

private theorem maskDiagMatrix_add_compl {m : ℕ} (T : Finset (Fin m)) :
    maskDiagMatrix T + maskDiagMatrix Tᶜ = 1 := by
  classical
  ext i j; rw [maskDiagMatrix_def, maskDiagMatrix_def]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ T <;> simp [hi]
  · simp [hij]

/-- Explicit row-submatrix identification $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T =
\widetilde{\mathbf{K}}^\top P_T \widetilde{\mathbf{K}}$, where $\widetilde{\mathbf{K}}_T$ is the
`T × Fin m` row submatrix `tildeK.submatrix (Subtype.val : T → Fin m) id`. -/
theorem rowSubmatrixGram_eq_transpose_submatrix_mul {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (T : Finset (Fin m)) :
    rowSubmatrixGram tildeK T =
      (tildeK.submatrix (Subtype.val : T → Fin m) id)ᵀ *
        tildeK.submatrix (Subtype.val : T → Fin m) id := by
  classical
  ext i j
  rw [rowSubmatrixGram_def, maskDiagMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
  calc
    ∑ k : Fin m, (tildeKᵀ * Matrix.diagonal fun l : Fin m ↦ if l ∈ T then (1 : ℝ) else 0) i k *
        tildeK k j
      = ∑ k : Fin m, tildeKᵀ i k * (if k ∈ T then (1 : ℝ) else 0) * tildeK k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal]
    _ = ∑ k : Fin m, if k ∈ T then tildeK k i * tildeK k j else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ∈ T <;> simp [hk]
    _ = ∑ k ∈ T, tildeK k i * tildeK k j := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ k : T, tildeK k.1 i * tildeK k.1 j := (Finset.sum_coe_sort T _).symm
    _ = ∑ k : T,
          (tildeK.submatrix (Subtype.val : T → Fin m) id)ᵀ i k *
            tildeK.submatrix (Subtype.val : T → Fin m) id k j := rfl

/-- Row-submatrix Gram decomposition $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T +
\widetilde{\mathbf{K}}_{\overline{T}}^\top \widetilde{\mathbf{K}}_{\overline{T}} =
\widetilde{\mathbf{K}}^\top \widetilde{\mathbf{K}}$. -/
theorem rowSubmatrixGram_add_compl {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (T : Finset (Fin m)) :
    rowSubmatrixGram tildeK T + rowSubmatrixGram tildeK Tᶜ = tildeKᵀ * tildeK := by
  rw [rowSubmatrixGram_def, rowSubmatrixGram_def, ← Matrix.add_mul, ← Matrix.mul_add,
    maskDiagMatrix_add_compl, Matrix.mul_one]

private theorem posSemidef_maskDiagMatrix {m : ℕ} (T : Finset (Fin m)) :
    (maskDiagMatrix T).PosSemidef := by
  classical
  rw [maskDiagMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro i; by_cases hi : i ∈ T <;> simp [hi]

/-- For every matrix $\widetilde{\mathbf{K}}$ and subset $T \subseteq \mathrm{Fin}\,m$, the
row-submatrix Gram product $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T$ is positive
semidefinite. -/
theorem posSemidef_rowSubmatrixGram {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (T : Finset (Fin m)) : (rowSubmatrixGram tildeK T).PosSemidef := by
  rw [rowSubmatrixGram_def]
  have h := (posSemidef_maskDiagMatrix T).conjTranspose_mul_mul_same tildeK
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private theorem toEuclideanLin_rowSubmatrixGram {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (T : Finset (Fin m)) (α : EuclideanSpace ℝ (Fin m)) :
    (rowSubmatrixGram tildeK T).toEuclideanLin α =
      tildeKᵀ.toEuclideanLin (maskVec T (tildeK.toEuclideanLin α)) := by
  rw [rowSubmatrixGram_def]
  have hmul : (tildeKᵀ * maskDiagMatrix T * tildeK).toEuclideanLin α =
      tildeKᵀ.toEuclideanLin ((maskDiagMatrix T).toEuclideanLin (tildeK.toEuclideanLin α)) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, toEuclideanLin_maskDiagMatrix]

private theorem inner_toEuclideanLin_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  have hct : Mᵀ = Mᴴ := (conjTranspose_eq_transpose_of_trivial (A := M)).symm
  rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem inner_toEuclideanLin_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

private theorem transpose_eq_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]

/-! ### 2. Subproblem Derivations and Algorithm 1 Well-Posedness (`L485-543`) -/

/-- Equivalence between the closed-form ADMM $\mathbf{u}$-update via the working set $T_k$ and
the proximal operator $\mathrm{Prox}_{(C/\sigma)\|(\cdot)_+\|_0}(\mathbf{z})$. -/
theorem admmUUpdate_eq_proxL01 {m : ℕ} (C σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    admmUUpdate C σ z = proxL01 (1 / σ) C z := by
  rw [admmUUpdate_def]; ext i
  rw [proxL01_apply, proxL01Coord_def, show 2 * (1 / σ) * C = 2 * C / σ by ring]
  by_cases hi : i ∈ admmWorkingSet C σ z
  · rw [maskVec_apply_of_notMem z (by simp [hi]),
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_admmWorkingSet_iff.mp hi) h]
  · rw [maskVec_apply_of_mem z (by simp [hi]),
      ite_eq_right_iff.mpr fun h ↦ absurd (mem_admmWorkingSet_iff.mpr h) hi]

/-- Completion of the square for the augmented Lagrangian $L_\sigma(\alpha; \mathbf{u};
\boldsymbol{\lambda})$ in $\mathbf{u}$ around $\mathbf{z} = \mathbf{e} +
\widetilde{\mathbf{K}}\alpha - \boldsymbol{\lambda}/\sigma$ when $\sigma > 0$. -/
theorem admmAugLagrangian_eq_proxObj {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (α u lam : EuclideanSpace ℝ (Fin m)) :
    admmAugLagrangian tildeK C σ α u lam =
      C * (l0PosCount u : ℝ) + (σ / 2) * ‖u - admmZVec tildeK σ α lam‖ ^ 2 +
        ((1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ - ‖lam‖ ^ 2 / (2 * σ)) := by
  rw [admmAugLagrangian_def, admmZVec_def]
  set r : EuclideanSpace ℝ (Fin m) := u - onesVec m - tildeK.toEuclideanLin α
  have hsub : u - (onesVec m + tildeK.toEuclideanLin α - (1 / σ) • lam) = r + (1 / σ) • lam := by
    dsimp [r]; abel
  have hnorm_smul : ‖(1 / σ) • lam‖ ^ 2 = (1 / σ) ^ 2 * ‖lam‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  rw [hsub, @norm_add_sq_real, real_inner_smul_right, real_inner_comm r lam, hnorm_smul]
  field_simp [hσ.ne']; ring

/-- Global optimality of `admmUUpdate C σ (admmZVec tildeK σ α lam)` for the $\mathbf{u}$-subproblem
$\min_{\mathbf{u} \in \mathbb{R}^m} L_\sigma(\alpha, \mathbf{u}, \boldsymbol{\lambda})$ when
$C > 0$ and $\sigma > 0$. -/
theorem isMinOn_admmAugLagrangian_admmUUpdate {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (α lam : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ admmAugLagrangian tildeK C σ α u lam) Set.univ
      (admmUUpdate C σ (admmZVec tildeK σ α lam)) := by
  rw [isMinOn_iff]; intro u _
  let z := admmZVec tildeK σ α lam
  rw [admmAugLagrangian_eq_proxObj tildeK C hσ α _ lam,
    admmAugLagrangian_eq_proxObj tildeK C hσ α u lam, admmUUpdate_eq_proxL01]
  have hmin := proxL01_minimal (one_div_pos.mpr hσ) hC z u
  have hdiv : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ^ 2 / (2 * (1 / σ)) = (σ / 2) * ‖w‖ ^ 2 :=
    fun w ↦ by field_simp [hσ.ne']
  rw [hdiv, hdiv] at hmin; dsimp [z] at hmin; linarith

/-- Positive semidefiniteness of the normal matrix
$\widetilde{\mathbf{K}} + \sigma \widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T$ when
$\widetilde{\mathbf{K}}$ is positive semidefinite and $\sigma \ge 0$. -/
theorem posSemidef_add_smul_rowSubmatrixGram {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {σ : ℝ} (hK : tildeK.PosSemidef) (hσ : 0 ≤ σ) (T : Finset (Fin m)) :
    (tildeK + σ • rowSubmatrixGram tildeK T).PosSemidef :=
  hK.add ((posSemidef_rowSubmatrixGram tildeK T).smul hσ)

/-- Positive definiteness of the normal matrix
$\widetilde{\mathbf{K}} + \sigma \widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T$ when
$\widetilde{\mathbf{K}}$ is positive definite and $\sigma \ge 0$. -/
theorem posDef_add_smul_rowSubmatrixGram {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {σ : ℝ} (hK : tildeK.PosDef) (hσ : 0 ≤ σ) (T : Finset (Fin m)) :
    (tildeK + σ • rowSubmatrixGram tildeK T).PosDef :=
  hK.add_posSemidef ((posSemidef_rowSubmatrixGram tildeK T).smul hσ)

/-- Exact constant-shift identity between the proximal augmented-Lagrangian $\alpha$-subproblem
$L_\sigma(\alpha; \mathbf{u}_{\mathrm{next}}; \boldsymbol{\lambda}) - \frac{\sigma}{2}
\langle \alpha - \alpha_{\mathrm{prev}}, \widetilde{\mathbf{K}}_{\overline{T}}^\top
\widetilde{\mathbf{K}}_{\overline{T}} (\alpha - \alpha_{\mathrm{prev}}) \rangle$ and
`admmAlphaSubproblemObj`. -/
theorem admmAugLagrangian_sub_prox_eq_admmAlphaSubproblemObj {m : ℕ}
    (tildeK : Matrix (Fin m) (Fin m) ℝ) (C σ : ℝ) (T : Finset (Fin m))
    (αPrev uNext lam α : EuclideanSpace ℝ (Fin m)) :
    admmAugLagrangian tildeK C σ α uNext lam -
        (σ / 2) * ⟪α - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α - αPrev)⟫_ℝ =
      admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α +
        (C * (l0PosCount uNext : ℝ) + ⟪lam, uNext - onesVec m⟫_ℝ) := by
  rw [admmAugLagrangian_def, admmAlphaSubproblemObj_def,
    inner_sub_right lam (uNext - onesVec m) (tildeK.toEuclideanLin α)]
  ring

/-- Minimizing $L_\sigma(\alpha; \mathbf{u}_{\mathrm{next}}; \boldsymbol{\lambda}) -
\frac{\sigma}{2} \langle \alpha - \alpha_{\mathrm{prev}},
\widetilde{\mathbf{K}}_{\overline{T}}^\top \widetilde{\mathbf{K}}_{\overline{T}}
(\alpha - \alpha_{\mathrm{prev}}) \rangle$ over $\alpha \in \mathbb{R}^m$ is equivalent to
minimizing `admmAlphaSubproblemObj`. -/
theorem isMinOn_admmAugLagrangian_sub_prox_iff_admmAlphaSubproblemObj {m : ℕ}
    (tildeK : Matrix (Fin m) (Fin m) ℝ) (C σ : ℝ) (T : Finset (Fin m))
    (αPrev uNext lam α : EuclideanSpace ℝ (Fin m)) :
    IsMinOn
        (fun α' ↦ admmAugLagrangian tildeK C σ α' uNext lam -
          (σ / 2) * ⟪α' - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α' - αPrev)⟫_ℝ)
        Set.univ α ↔
      IsMinOn (admmAlphaSubproblemObj tildeK σ T αPrev uNext lam) Set.univ α := by
  simp only [isMinOn_iff, admmAugLagrangian_sub_prox_eq_admmAlphaSubproblemObj,
    add_le_add_iff_right]

private theorem maskVec_compl_admmVVec_eq {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C σ : ℝ)
    (αPrev lam : EuclideanSpace ℝ (Fin m)) :
    let z := admmZVec tildeK σ αPrev lam
    let T := admmWorkingSet C σ z
    maskVec Tᶜ (admmVVec σ (admmUUpdate C σ z) lam) = maskVec Tᶜ (tildeK.toEuclideanLin αPrev) := by
  intro z T; ext i
  by_cases hi : i ∈ T
  · simp [hi]
  · have hci : i ∈ Tᶜ := by simp [hi]
    rw [maskVec_apply_of_mem _ hci, maskVec_apply_of_mem _ hci, admmVVec_def, admmUUpdate_def]
    have hu : maskVec (admmWorkingSet C σ z)ᶜ z i = z i := maskVec_apply_of_mem z hci
    have hz : z i = 1 + (tildeK.toEuclideanLin αPrev) i - (1 / σ) * lam i := by
      rw [show z = admmZVec tildeK σ αPrev lam from rfl, admmZVec_def]
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, hu, hz]
    ring

private theorem admmAlphaSubproblemObj_eq_quadForm {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C σ : ℝ} (hσ : 0 < σ) (αPrev lam α : EuclideanSpace ℝ (Fin m)) :
    let z := admmZVec tildeK σ αPrev lam
    let T := admmWorkingSet C σ z
    let uNext := admmUUpdate C σ z
    let v := admmVVec σ uNext lam
    let M := tildeK + σ • rowSubmatrixGram tildeK T
    let b := σ • tildeKᵀ.toEuclideanLin (maskVec T v)
    admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α =
      (1 / 2 : ℝ) * ⟪α, M.toEuclideanLin α⟫_ℝ - ⟪α, b⟫_ℝ +
        ((σ / 2) * ‖uNext - onesVec m‖ ^ 2 -
          (σ / 2) * ⟪αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin αPrev⟫_ℝ) := by
  intro z T uNext v M b
  have hGc_symm := (posSemidef_rowSubmatrixGram tildeK Tᶜ).isHermitian
  have hprox_expand :
      ⟪α - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α - αPrev)⟫_ℝ =
        ⟪α, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin α⟫_ℝ -
          2 * ⟪α, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin αPrev⟫_ℝ +
          ⟪αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin αPrev⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← inner_toEuclideanLin_symm hGc_symm α αPrev,
      real_inner_comm ((rowSubmatrixGram tildeK Tᶜ).toEuclideanLin α) αPrev]; ring
  have hnorm_Kα :
      ‖tildeK.toEuclideanLin α‖ ^ 2 =
        ⟪α, (rowSubmatrixGram tildeK T).toEuclideanLin α⟫_ℝ +
          ⟪α, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin α⟫_ℝ := by
    have hktk : (tildeKᵀ * tildeK).toEuclideanLin α =
        tildeKᵀ.toEuclideanLin (tildeK.toEuclideanLin α) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose tildeK α,
      ← hktk, ← rowSubmatrixGram_add_compl tildeK T, toEuclideanLin_add, inner_add_right]
  have hnorm_res :
      -⟪lam, tildeK.toEuclideanLin α⟫_ℝ +
          (σ / 2) * ‖uNext - onesVec m - tildeK.toEuclideanLin α‖ ^ 2 =
        (σ / 2) * ‖uNext - onesVec m‖ ^ 2 - σ * ⟪α, tildeKᵀ.toEuclideanLin v⟫_ℝ +
          (σ / 2) * ‖tildeK.toEuclideanLin α‖ ^ 2 := by
    rw [norm_sub_sq_real (uNext - onesVec m) (tildeK.toEuclideanLin α)]
    have hv_inner : σ * ⟪α, tildeKᵀ.toEuclideanLin v⟫_ℝ =
        σ * ⟪uNext - onesVec m, tildeK.toEuclideanLin α⟫_ℝ + ⟪lam, tildeK.toEuclideanLin α⟫_ℝ := by
      rw [inner_toEuclideanLin_transpose, real_inner_comm v (tildeK.toEuclideanLin α)]
      dsimp [v]; rw [admmVVec_def, inner_add_left, real_inner_smul_left]
      field_simp [hσ.ne']
    linarith
  have hv_in : ⟪α, tildeKᵀ.toEuclideanLin v⟫_ℝ =
      ⟪α, tildeKᵀ.toEuclideanLin (maskVec T v)⟫_ℝ +
        ⟪α, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin αPrev⟫_ℝ := by
    conv_lhs => rw [← maskVec_add_compl T v]
    rw [map_add, inner_add_right, maskVec_compl_admmVVec_eq tildeK C σ αPrev lam,
      ← toEuclideanLin_rowSubmatrixGram]
  have hM_quad : ⟪α, M.toEuclideanLin α⟫_ℝ = ⟪α, tildeK.toEuclideanLin α⟫_ℝ +
      σ * ⟪α, (rowSubmatrixGram tildeK T).toEuclideanLin α⟫_ℝ := by
    dsimp [M]; rw [toEuclideanLin_add, toEuclideanLin_smul, inner_add_right, real_inner_smul_right]
  have hb_inner : ⟪α, b⟫_ℝ = σ * ⟪α, tildeKᵀ.toEuclideanLin (maskVec T v)⟫_ℝ := by
    dsimp [b]; rw [real_inner_smul_right]
  calc
    admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α =
        (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ -
          (σ / 2) * ⟪α - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α - αPrev)⟫_ℝ +
          (-⟪lam, tildeK.toEuclideanLin α⟫_ℝ +
            (σ / 2) * ‖uNext - onesVec m - tildeK.toEuclideanLin α‖ ^ 2) := by
      rw [admmAlphaSubproblemObj_def]; ring
    _ = (1 / 2 : ℝ) * ⟪α, M.toEuclideanLin α⟫_ℝ - ⟪α, b⟫_ℝ +
          ((σ / 2) * ‖uNext - onesVec m‖ ^ 2 -
            (σ / 2) * ⟪αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin αPrev⟫_ℝ) := by
      rw [hprox_expand, hnorm_res, hnorm_Kα, hv_in, hM_quad, hb_inner]; ring

private theorem nonneg_inner_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have hdot := hM.dotProduct_mulVec_nonneg v.ofLp
  have heq : star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪v, M.toEuclideanLin v⟫_ℝ := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, star_trivial,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [← heq]

/-- For positive semidefinite $\widetilde{\mathbf{K}}$ and $\sigma > 0$, a vector $\alpha \in
\mathbb{R}^m$ globally minimizes the proximal $\alpha$-subproblem objective if and only if it
satisfies the simplified normal equation
$(\widetilde{\mathbf{K}} + \sigma \widetilde{\mathbf{K}}_{T_k}^\top \widetilde{\mathbf{K}}_{T_k})
\alpha = \sigma \widetilde{\mathbf{K}}_{T_k}^\top \mathbf{v}_{T_k}^k$. -/
theorem isMinOn_admmAlphaSubproblemObj_iff_normalEq {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C σ : ℝ} (hK : tildeK.PosSemidef) (hσ : 0 < σ)
    (αPrev lam α : EuclideanSpace ℝ (Fin m)) :
    let z := admmZVec tildeK σ αPrev lam
    let T := admmWorkingSet C σ z
    let uNext := admmUUpdate C σ z
    IsMinOn (admmAlphaSubproblemObj tildeK σ T αPrev uNext lam) Set.univ α ↔
      IsAdmmAlphaNormalEq tildeK σ T (admmVVec σ uNext lam) α := by
  intro z T uNext
  let v := admmVVec σ uNext lam
  let M := tildeK + σ • rowSubmatrixGram tildeK T
  let b := σ • tildeKᵀ.toEuclideanLin (maskVec T v)
  have hM_psd : M.PosSemidef := posSemidef_add_smul_rowSubmatrixGram hK hσ.le T
  have hM_symm : M.IsHermitian := hM_psd.isHermitian
  have hdiff : ∀ α' : EuclideanSpace ℝ (Fin m),
      admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α' -
          admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α =
        ⟪α' - α, M.toEuclideanLin α - b⟫_ℝ +
          (1 / 2 : ℝ) * ⟪α' - α, M.toEuclideanLin (α' - α)⟫_ℝ := by
    intro α'
    have h1 := admmAlphaSubproblemObj_eq_quadForm (tildeK := tildeK) (C := C) hσ αPrev lam α'
    have h2 := admmAlphaSubproblemObj_eq_quadForm (tildeK := tildeK) (C := C) hσ αPrev lam α
    dsimp only at h1 h2; rw [h1, h2]
    have hq : (1 / 2 : ℝ) * ⟪α', M.toEuclideanLin α'⟫_ℝ -
        (1 / 2 : ℝ) * ⟪α, M.toEuclideanLin α⟫_ℝ =
        ⟪α' - α, M.toEuclideanLin α⟫_ℝ +
          (1 / 2 : ℝ) * ⟪α' - α, M.toEuclideanLin (α' - α)⟫_ℝ := by
      rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left,
        ← inner_toEuclideanLin_symm hM_symm α' α, real_inner_comm (M.toEuclideanLin α') α]; ring
    have hl : ⟪α', b⟫_ℝ - ⟪α, b⟫_ℝ = ⟪α' - α, b⟫_ℝ := (inner_sub_left α' α b).symm
    rw [inner_sub_right]; linarith
  rw [isMinOn_iff, isAdmmAlphaNormalEq_def]
  constructor
  · intro hmin
    let g := M.toEuclideanLin α - b
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hstep : ∀ t : ℝ, 0 ≤ -t * ‖g‖ ^ 2 + (t ^ 2 / 2) * ⟪g, M.toEuclideanLin g⟫_ℝ := by
      intro t
      have hle := hmin (α - t • g) (Set.mem_univ _)
      have hd := hdiff (α - t • g)
      have hsub : (α - t • g) - α = -(t • g) := by abel
      rw [hsub, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, map_neg,
        map_smul, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
        real_inner_smul_right] at hd
      dsimp [g] at hd; linarith
    rcases (nonneg_inner_of_posSemidef hM_psd g).eq_or_lt with hMg0 | hMg_pos
    · have h1 := hstep 1; rw [← hMg0] at h1; linarith
    · let t₀ := ‖g‖ ^ 2 / ⟪g, M.toEuclideanLin g⟫_ℝ
      have ht₀ := hstep t₀
      have hcalc : -t₀ * ‖g‖ ^ 2 + (t₀ ^ 2 / 2) * ⟪g, M.toEuclideanLin g⟫_ℝ =
          -(‖g‖ ^ 2) ^ 2 / (2 * ⟪g, M.toEuclideanLin g⟫_ℝ) := by
        dsimp [t₀]; field_simp [hMg_pos.ne']; ring
      have hneg : -(‖g‖ ^ 2) ^ 2 / (2 * ⟪g, M.toEuclideanLin g⟫_ℝ) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hgnorm) (by positivity))
      linarith
  · intro heq α' _
    have hd := hdiff α'
    have h0 : M.toEuclideanLin α - b = 0 := sub_eq_zero.mpr heq
    rw [h0, inner_zero_right, zero_add] at hd
    linarith [nonneg_inner_of_posSemidef hM_psd (α' - α)]

private theorem toEuclideanLin_eq_iff_eq_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : IsUnit M.det) (x y : EuclideanSpace ℝ (Fin m)) :
    M.toEuclideanLin x = y ↔ x = M⁻¹.toEuclideanLin y := by
  constructor
  · intro hxy
    have hleft : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
    rw [← hleft, hxy]
  · intro hx
    have hright : M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
    rw [hx, hright]

/-- When $\widetilde{\mathbf{K}}$ is positive definite and $\sigma > 0$, every current state
$s = (\alpha^k, \mathbf{u}^k, \boldsymbol{\lambda}^k)$ admits a unique next iterate satisfying
`IsAdmmStep tildeK C η σ s sNext`. -/
theorem existsUnique_isAdmmStep_of_posDef {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ} (hK : tildeK.PosDef) (hσ : 0 < σ)
    (s : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ∃! sNext, IsAdmmStep tildeK C η σ s sNext := by
  let z := admmZVec tildeK σ s.1 s.2.2
  let T := admmWorkingSet C σ z
  let uNext := admmUUpdate C σ z
  let M := tildeK + σ • rowSubmatrixGram tildeK T
  have hM : M.PosDef := posDef_add_smul_rowSubmatrixGram hK hσ.le T
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  let rhs := σ • tildeKᵀ.toEuclideanLin (maskVec T (admmVVec σ uNext s.2.2))
  let αNext := M⁻¹.toEuclideanLin rhs
  let lamNext := admmLambdaUpdate tildeK η σ T s.2.2 αNext uNext
  refine ⟨(αNext, uNext, lamNext), ?_, ?_⟩
  · dsimp only; rw [isAdmmStep_def]
    refine ⟨rfl, ?_, rfl⟩
    rw [isAdmmAlphaNormalEq_def]
    exact (toEuclideanLin_eq_iff_eq_inv hMdet αNext rhs).mpr rfl
  · rintro ⟨α', u', lam'⟩ hstep
    rw [isAdmmStep_def] at hstep
    obtain ⟨hu', hα', hlam'⟩ := hstep
    dsimp only at hu' hα' hlam'
    subst hu'
    rw [isAdmmAlphaNormalEq_def] at hα'
    have hα_eq : α' = αNext := (toEuclideanLin_eq_iff_eq_inv hMdet α' rhs).mp hα'
    subst hα_eq; subst hlam'; rfl

/-- When $\widetilde{\mathbf{K}}$ is positive definite and $\sigma > 0$, every initial state $s_0$
generates a unique infinite trajectory $\Psi : \mathbb{N} \to \mathbb{R}^m \times \mathbb{R}^m
\times \mathbb{R}^m$ of $L'_{0/1}$-ADMM. -/
theorem existsUnique_isAdmmTrajectory_of_posDef {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ} (hK : tildeK.PosDef) (hσ : 0 < σ)
    (s₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ∃! Ψ, Ψ 0 = s₀ ∧ IsAdmmTrajectory tildeK C η σ Ψ := by
  let stepFn := fun s ↦ (existsUnique_isAdmmStep_of_posDef (C := C) (η := η) hK hσ s).choose
  have hstepFn : ∀ s, IsAdmmStep tildeK C η σ s (stepFn s) :=
    fun s ↦ (existsUnique_isAdmmStep_of_posDef (C := C) (η := η) hK hσ s).choose_spec.1
  have hstepUniq : ∀ s s', IsAdmmStep tildeK C η σ s s' → s' = stepFn s := fun s s' hs' ↦
    (existsUnique_isAdmmStep_of_posDef (C := C) (η := η) hK hσ s).choose_spec.2 s' hs'
  let Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun k ↦ Nat.rec s₀ (fun _ cur ↦ stepFn cur) k
  refine ⟨Ψ, ⟨rfl, ?_⟩, ?_⟩
  · rw [isAdmmTrajectory_def]; exact fun k ↦ hstepFn (Ψ k)
  · rintro Ψ' ⟨hΨ'0, hΨ'traj⟩
    rw [isAdmmTrajectory_def] at hΨ'traj
    ext k : 1
    induction k with
    | zero => exact hΨ'0
    | succ k ih => exact hstepUniq (Ψ k) (Ψ' (k + 1)) (ih ▸ hΨ'traj k)

/-! ### 3. Convergence Analysis of $L'_{0/1}$-ADMM (Section 3.3.3 & Appendix A.3 Theorem 4) -/

/-- Because $\mathrm{Finset}(\mathrm{Fin}\,m)$ is finite, every working-set sequence
$W : \mathbb{N} \to \mathrm{Finset}(\mathrm{Fin}\,m)$ admits a strictly increasing subsequence
along which $W(\varphi(r)) = T$ is constant. -/
theorem exists_strictMono_const_workingSet {m : ℕ} (W : ℕ → Finset (Fin m)) :
    ∃ (T : Finset (Fin m)) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ r : ℕ, W (φ r) = T := by
  obtain ⟨T, hT_inf⟩ := Finite.exists_infinite_fiber W
  let e : ℕ ≃o (W ⁻¹' {T}) := @Nat.Subtype.orderIsoOfNat (W ⁻¹' {T}) hT_inf
  exact ⟨T, fun r ↦ (e r : ℕ), fun _ _ hab ↦ e.strictMono hab, fun r ↦ Set.mem_preimage.mp (e r).2⟩

private theorem continuous_toEuclideanLin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous M.toEuclideanLin := by
  have heq : (M.toEuclideanLin : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M := by ext v; simp
  rw [heq]; exact (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).continuous

private theorem continuous_maskVec {m : ℕ} (T : Finset (Fin m)) :
    Continuous (maskVec T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  have heq : (maskVec T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      (maskDiagMatrix T).toEuclideanLin := by ext v i; rw [toEuclideanLin_maskDiagMatrix]
  rw [heq]; exact continuous_toEuclideanLin (maskDiagMatrix T)

private theorem admm_subseq_limit_equations {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    {T : Finset (Fin m)} {φ : ℕ → ℕ} (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) (hφ : StrictMono φ)
    (hWT : ∀ r : ℕ, admmWorkingSet C σ (admmZVec tildeK σ (Ψ (φ r)).1 (Ψ (φ r)).2.2) = T) :
    admmResidual tildeK αStar uStar = 0 ∧
      maskVec T uStar = 0 ∧
      maskVec Tᶜ lamStar = 0 ∧
      admmZVec tildeK σ αStar lamStar = uStar - (1 / σ) • lamStar ∧
      maskVec Tᶜ uStar = maskVec Tᶜ (admmZVec tildeK σ αStar lamStar) ∧
      tildeK.toEuclideanLin αStar = tildeKᵀ.toEuclideanLin lamStar ∧
      Tendsto (fun r ↦ admmZVec tildeK σ (Ψ (φ r)).1 (Ψ (φ r)).2.2)
        atTop (𝓝 (admmZVec tildeK σ αStar lamStar)) := by
  rw [isAdmmTrajectory_def] at hΨ
  have hsub0 := hlim.comp hφ.tendsto_atTop
  have hsub1 := ((tendsto_add_atTop_iff_nat 1).mpr hlim).comp hφ.tendsto_atTop
  have hα0 : Tendsto (fun r ↦ (Ψ (φ r)).1) atTop (𝓝 αStar) :=
    continuous_fst.continuousAt.tendsto.comp hsub0
  have hlam0 : Tendsto (fun r ↦ (Ψ (φ r)).2.2) atTop (𝓝 lamStar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub0
  have hα1 : Tendsto (fun r ↦ (Ψ (φ r + 1)).1) atTop (𝓝 αStar) :=
    continuous_fst.continuousAt.tendsto.comp hsub1
  have hu1 : Tendsto (fun r ↦ (Ψ (φ r + 1)).2.1) atTop (𝓝 uStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub1
  have hlam1 : Tendsto (fun r ↦ (Ψ (φ r + 1)).2.2) atTop (𝓝 lamStar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub1
  let zSeq := fun r ↦ admmZVec tildeK σ (Ψ (φ r)).1 (Ψ (φ r)).2.2
  let zStar := admmZVec tildeK σ αStar lamStar
  have hz_lim : Tendsto zSeq atTop (𝓝 zStar) := by
    dsimp [zSeq, zStar]; simp only [admmZVec_def]
    exact (tendsto_const_nhds.add ((continuous_toEuclideanLin tildeK).tendsto _ |>.comp hα0)).sub
      (hlam0.const_smul (1 / σ))
  let varpiSeq := fun r ↦ admmResidual tildeK (Ψ (φ r + 1)).1 (Ψ (φ r + 1)).2.1
  let varpiStar := admmResidual tildeK αStar uStar
  have hvarpi_lim : Tendsto varpiSeq atTop (𝓝 varpiStar) := by
    dsimp [varpiSeq, varpiStar]; simp only [admmResidual_def]
    exact (hu1.sub tendsto_const_nhds).sub
      ((continuous_toEuclideanLin tildeK).tendsto _ |>.comp hα1)
  have hstep_r : ∀ r : ℕ,
      (Ψ (φ r + 1)).2.1 = maskVec Tᶜ (zSeq r) ∧
        (tildeK + σ • rowSubmatrixGram tildeK T).toEuclideanLin (Ψ (φ r + 1)).1 =
          σ • tildeKᵀ.toEuclideanLin
            (maskVec T (admmVVec σ (Ψ (φ r + 1)).2.1 (Ψ (φ r)).2.2)) ∧
        (Ψ (φ r + 1)).2.2 = maskVec T ((Ψ (φ r)).2.2 + (η * σ) • varpiSeq r) := by
    intro r
    have hs := hΨ (φ r); rw [isAdmmStep_def] at hs; dsimp only at hs; rw [hWT r] at hs
    obtain ⟨hu_eq, hnorm_eq, hlam_eq⟩ := hs
    rw [admmUUpdate_def, hWT r] at hu_eq
    rw [isAdmmAlphaNormalEq_def] at hnorm_eq
    rw [admmLambdaUpdate_def] at hlam_eq
    exact ⟨hu_eq, hnorm_eq, hlam_eq⟩
  have hlam_eq_lim : lamStar = maskVec T (lamStar + (η * σ) • varpiStar) :=
    tendsto_nhds_unique hlam1 <|
      (((continuous_maskVec T).tendsto _).comp
        (hlam0.add (hvarpi_lim.const_smul (η * σ)))).congr fun r ↦ ((hstep_r r).2.2).symm
  have hu_eq_lim : uStar = maskVec Tᶜ zStar :=
    tendsto_nhds_unique hu1 <|
      (((continuous_maskVec Tᶜ).tendsto _).comp hz_lim).congr fun r ↦ ((hstep_r r).1).symm
  have hlam_compl : maskVec Tᶜ lamStar = 0 := by
    ext i
    by_cases hi : i ∈ T
    · simp [hi]
    · have hli := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hlam_eq_lim
      rw [maskVec_apply_of_notMem _ hi] at hli; simp [hi, hli]
  have hvarpi_T : ∀ i ∈ T, varpiStar i = 0 := by
    intro i hi
    have hli := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hlam_eq_lim
    rw [maskVec_apply_of_mem _ hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hli
    exact (mul_eq_zero.mp (by linarith : (η * σ) * varpiStar i = 0)).resolve_left
      (mul_pos hη hσ).ne'
  have hu_T : maskVec T uStar = 0 := by
    ext i
    by_cases hi : i ∈ T
    · have hui := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_eq_lim
      simp [hi] at hui; simp [hi, hui]
    · simp [hi]
  have hu_compl : maskVec Tᶜ uStar = maskVec Tᶜ zStar := by
    ext i
    by_cases hi : i ∈ T
    · simp [hi]
    · have hui := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_eq_lim
      simp [hi, hui]
  have hzk1 : zStar = -varpiStar + uStar - (1 / σ) • lamStar := by
    dsimp [zStar, varpiStar]; rw [admmZVec_def, admmResidual_def]; abel
  have hvarpi_zero : varpiStar = 0 := by
    ext i
    by_cases hi : i ∈ T
    · exact hvarpi_T i hi
    · have hci : i ∈ Tᶜ := by simp [hi]
      have hui := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_eq_lim
      rw [maskVec_apply_of_mem _ hci, hzk1] at hui
      have hli : lamStar i = 0 := by
        simpa [maskVec_apply_of_mem _ hci] using
          congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hlam_compl
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, hli, mul_zero, sub_zero, PiLp.zero_apply] at hui ⊢
      linarith
  have hz_eq : zStar = uStar - (1 / σ) • lamStar := by rw [hzk1, hvarpi_zero, neg_zero, zero_add]
  have hnorm_lim :
      (tildeK + σ • rowSubmatrixGram tildeK T).toEuclideanLin αStar =
        σ • tildeKᵀ.toEuclideanLin (maskVec T (admmVVec σ uStar lamStar)) := by
    have hlhs :=
      ((continuous_toEuclideanLin (tildeK + σ • rowSubmatrixGram tildeK T)).tendsto _).comp hα1
    have hv_lim : Tendsto (fun r ↦ admmVVec σ (Ψ (φ r + 1)).2.1 (Ψ (φ r)).2.2)
        atTop (𝓝 (admmVVec σ uStar lamStar)) := by
      simp only [admmVVec_def]; exact (hu1.sub tendsto_const_nhds).add (hlam0.const_smul (1 / σ))
    have hrhs := (((continuous_toEuclideanLin tildeKᵀ).tendsto _).comp
      (((continuous_maskVec T).tendsto _).comp hv_lim)).const_smul σ
    exact tendsto_nhds_unique hlhs (hrhs.congr fun r ↦ ((hstep_r r).2.1).symm)
  have hK_eq_KT : tildeK.toEuclideanLin αStar = tildeKᵀ.toEuclideanLin lamStar := by
    have hu_sub : uStar - onesVec m = tildeK.toEuclideanLin αStar :=
      sub_eq_zero.mp (by simpa [varpiStar, admmResidual_def] using hvarpi_zero)
    have hvStar_eq :
        admmVVec σ uStar lamStar = tildeK.toEuclideanLin αStar + (1 / σ) • lamStar := by
      rw [admmVVec_def, hu_sub]
    have hlamT_eq : maskVec T lamStar = lamStar := by
      have h := maskVec_add_compl T lamStar; rwa [hlam_compl, add_zero] at h
    rw [toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_rowSubmatrixGram, hvStar_eq,
      maskVec_add, maskVec_smul, hlamT_eq, map_add, map_smul, smul_add, smul_smul,
      mul_one_div_cancel hσ.ne', one_smul,
      add_comm (σ • tildeKᵀ.toEuclideanLin (maskVec T (tildeK.toEuclideanLin αStar)))] at hnorm_lim
    exact add_right_cancel hnorm_lim
  exact ⟨hvarpi_zero, hu_T, hlam_compl, hz_eq, hu_compl, hK_eq_KT, hz_lim⟩

/-- Every convergent trajectory of $L'_{0/1}$-ADMM with $\eta > 0$ and $\sigma > 0$ has
vanishing limit primal residual $\boldsymbol{\varpi}^* = \mathbf{0}$. -/
theorem admm_limit_admmResidual_eq_zero {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hη : 0 < η) (hσ : 0 < σ) (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) :
    admmResidual tildeK αStar uStar = 0 := by
  obtain ⟨T, φ, hφ, hWT⟩ := exists_strictMono_const_workingSet
    (fun k ↦ admmWorkingSet C σ (admmZVec tildeK σ (Ψ k).1 (Ψ k).2.2))
  exact (admm_subseq_limit_equations hη hσ hΨ hlim hφ hWT).1

/-- Every convergent trajectory of $L'_{0/1}$-ADMM with $\eta > 0$ and $\sigma > 0$ has a
primal-feasible limit $(\alpha^*, \mathbf{u}^*)$ satisfying
$\mathbf{u}^* - \widetilde{\mathbf{K}} \alpha^* = \mathbf{e}$. -/
theorem admm_limit_isKSVMFeasible {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hη : 0 < η) (hσ : 0 < σ) (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) :
    IsKSVMFeasible tildeK αStar uStar := by
  have h0 := admm_limit_admmResidual_eq_zero hη hσ hΨ hlim
  rw [admmResidual_def] at h0; rw [isKSVMFeasible_iff]
  exact sub_eq_zero.mp (by rw [← h0]; abel)

/-- For any symmetric positive semidefinite matrix $\widetilde{\mathbf{K}}$, $\eta > 0$, and
$\sigma > 0$, the limit $(\alpha^*, \mathbf{u}^*, \boldsymbol{\lambda}^*)$ of any convergent
$L'_{0/1}$-ADMM trajectory satisfies $\widetilde{\mathbf{K}} \alpha^* =
\widetilde{\mathbf{K}} \boldsymbol{\lambda}^*$. -/
theorem admm_limit_toEuclideanLin_eq {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosSemidef) (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) :
    tildeK.toEuclideanLin αStar = tildeK.toEuclideanLin lamStar := by
  obtain ⟨T, φ, hφ, hWT⟩ := exists_strictMono_const_workingSet
    (fun k ↦ admmWorkingSet C σ (admmZVec tildeK σ (Ψ k).1 (Ψ k).2.2))
  have hKT := (admm_subseq_limit_equations hη hσ hΨ hlim hφ hWT).2.2.2.2.2.1
  rwa [transpose_eq_of_posSemidef hK] at hKT

/-- Refined proximal stationarity of the dual multiplier limit: for any positive semidefinite
$\widetilde{\mathbf{K}}$, $C > 0$, $\eta > 0$, $\sigma > 0$, and convergent $L'_{0/1}$-ADMM
trajectory $\Psi \to (\alpha^*, \mathbf{u}^*, \boldsymbol{\lambda}^*)$, the pair
$(\boldsymbol{\lambda}^*, \mathbf{u}^*)$ is a P-stationary point of $L_{0/1}$-KSVM for every
proximal parameter $\gamma' \in (0, 1/\sigma)$. -/
theorem admm_limit_lam_isKSVMPStationary {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ γ' : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosSemidef) (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar)))
    (hγ' : 0 < γ') (hγ'σ : γ' < 1 / σ) :
    IsKSVMPStationary tildeK C γ' lamStar uStar := by
  obtain ⟨T, φ, hφ, hWT⟩ := exists_strictMono_const_workingSet
    (fun k ↦ admmWorkingSet C σ (admmZVec tildeK σ (Ψ k).1 (Ψ k).2.2))
  obtain ⟨_, hu_T, hlam_compl, hz_eq, hu_compl, hKT, hz_lim⟩ :=
    admm_subseq_limit_equations hη hσ hΨ hlim hφ hWT
  have hfeas_α := admm_limit_isKSVMFeasible hη hσ hΨ hlim
  have hK_eq : tildeK.toEuclideanLin αStar = tildeK.toEuclideanLin lamStar := by
    rwa [transpose_eq_of_posSemidef hK] at hKT
  have hfeas_lam : IsKSVMFeasible tildeK lamStar uStar := by
    rw [isKSVMFeasible_iff] at hfeas_α ⊢; rwa [← hK_eq]
  rw [isKSVMPStationary_def]
  refine ⟨hγ', hfeas_lam, ?_⟩
  ext i; rw [proxL01_apply]
  let zSeq := fun r ↦ admmZVec tildeK σ (Ψ (φ r)).1 (Ψ (φ r)).2.2
  let zStar := admmZVec tildeK σ αStar lamStar
  have hzi_lim : Tendsto (fun r ↦ zSeq r i) atTop (𝓝 (zStar i)) :=
    (PiLp.continuous_apply 2 _ i).tendsto _ |>.comp hz_lim
  have hγσ_lt : γ' * σ < 1 := (lt_div_iff₀ hσ).mp hγ'σ
  by_cases hi : i ∈ T
  · have hu0 : uStar i = 0 := by
      simpa [maskVec_apply_of_mem _ hi] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_T
    have hz0 : 0 ≤ zStar i := ge_of_tendsto hzi_lim <| Filter.Eventually.of_forall fun r ↦
      (mem_admmWorkingSet_iff.mp ((hWT r).symm ▸ hi)).1.le
    have hz_ub : zStar i ≤ √(2 * C / σ) := le_of_tendsto hzi_lim <| Filter.Eventually.of_forall
      fun r ↦ (mem_admmWorkingSet_iff.mp ((hWT r).symm ▸ hi)).2
    have hzi_val : zStar i = -(1 / σ) * lamStar i := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hz_eq
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu0, zero_sub] at h; linarith
    have hlam_nonpos : lamStar i ≤ 0 := by
      rw [hzi_val] at hz0; nlinarith [one_div_pos.mpr hσ]
    rcases hlam_nonpos.eq_or_lt with hlam0 | hlam_neg
    · simp [PiLp.sub_apply, PiLp.smul_apply, hu0, hlam0]
    · have hw_pos : 0 < uStar i - γ' * lamStar i := by rw [hu0, zero_sub]; nlinarith
      have hw_le : uStar i - γ' * lamStar i ≤ √(2 * γ' * C) := by
        rw [hu0, zero_sub]
        have hsq_z : zStar i ^ 2 ≤ 2 * C / σ :=
          (pow_le_pow_left₀ hz0 hz_ub 2).trans_eq (Real.sq_sqrt (by positivity))
        have hlam_sq : lamStar i ^ 2 ≤ 2 * C * σ := by
          rw [hzi_val] at hsq_z
          have hmul := mul_le_mul_of_nonneg_left hsq_z (sq_nonneg σ)
          have h1 : σ ^ 2 * (-(1 / σ) * lamStar i) ^ 2 = lamStar i ^ 2 := by field_simp [hσ.ne']
          have h2 : σ ^ 2 * (2 * C / σ) = 2 * C * σ := by field_simp [hσ.ne']
          linarith
        have hw_sq : (-(γ' * lamStar i)) ^ 2 ≤ 2 * γ' * C := calc
          (-(γ' * lamStar i)) ^ 2 = γ' ^ 2 * lamStar i ^ 2 := by ring
          _ ≤ γ' ^ 2 * (2 * C * σ) := mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg γ')
          _ = (γ' * σ) * (2 * γ' * C) := by ring
          _ ≤ 1 * (2 * γ' * C) := mul_le_mul_of_nonneg_right hγσ_lt.le (by positivity)
          _ = 2 * γ' * C := one_mul _
        rw [← Real.sqrt_sq (by nlinarith : 0 ≤ -(γ' * lamStar i))]
        exact Real.sqrt_le_sqrt hw_sq
      simpa [PiLp.sub_apply, PiLp.smul_apply, hu0] using proxL01Coord_of_mem_Ioc ⟨hw_pos, hw_le⟩
  · have hci : i ∈ Tᶜ := by simp [hi]
    have hlam0 : lamStar i = 0 := by
      simpa [maskVec_apply_of_mem _ hci] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hlam_compl
    have hui_eq : uStar i = zStar i := by
      simpa [maskVec_apply_of_mem _ hci] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_compl
    have hnot_open : ¬ (0 < uStar i ∧ uStar i < √(2 * C / σ)) := by
      rintro ⟨hpos, hlt⟩
      rw [hui_eq] at hpos hlt
      obtain ⟨r, hr⟩ := (hzi_lim.eventually (isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩)).exists
      exact hi (hWT r ▸ mem_admmWorkingSet_iff.mpr ⟨hr.1, hr.2.le⟩)
    by_cases hu_nonpos : uStar i ≤ 0
    · simpa [PiLp.sub_apply, PiLp.smul_apply, hlam0] using proxL01Coord_of_nonpos hu_nonpos
    · push Not at hu_nonpos
      have hu_ge : √(2 * C / σ) ≤ uStar i := le_of_not_gt fun hlt ↦ hnot_open ⟨hu_nonpos, hlt⟩
      have hthresh_lt : √(2 * γ' * C) < √(2 * C / σ) := by
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        linarith [mul_lt_mul_of_pos_left hγ'σ (by positivity : 0 < 2 * C),
          show 2 * C * (1 / σ) = 2 * C / σ by ring]
      simpa [PiLp.sub_apply, PiLp.smul_apply, hlam0] using
        proxL01Coord_of_gt (hthresh_lt.trans_le hu_ge)

/-- When $\widetilde{\mathbf{K}}$ is positive semidefinite and $\det(\widetilde{\mathbf{K}})$ is
a unit, the primal and dual limit multipliers of any convergent $L'_{0/1}$-ADMM trajectory
coincide ($\alpha^* = \boldsymbol{\lambda}^*$), and $(\alpha^*, \mathbf{u}^*)$ is a P-stationary
point of $L_{0/1}$-KSVM for every $\gamma' \in (0, 1/\sigma)$. -/
theorem admm_limit_isKSVMPStationary_of_isUnit_det {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ γ' : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosSemidef) (hdet : IsUnit tildeK.det)
    (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar)))
    (hγ' : 0 < γ') (hγ'σ : γ' < 1 / σ) :
    αStar = lamStar ∧ IsKSVMPStationary tildeK C γ' αStar uStar := by
  have hK_eq := admm_limit_toEuclideanLin_eq hK hη hσ hΨ hlim
  have hα_eq_lam : αStar = lamStar := by
    have h1 := (toEuclideanLin_eq_iff_eq_inv hdet αStar (tildeK.toEuclideanLin lamStar)).mp hK_eq
    have h2 := ((toEuclideanLin_eq_iff_eq_inv hdet lamStar
      (tildeK.toEuclideanLin lamStar)).mp rfl).symm
    exact h1.trans h2
  exact ⟨hα_eq_lam, hα_eq_lam ▸ admm_limit_lam_isKSVMPStationary hK hC hη hσ hΨ hlim hγ' hγ'σ⟩

/-- If $(\alpha^*, \mathbf{u}^*, \boldsymbol{\lambda}^*)$ is the limit of a trajectory generated
by $L'_{0/1}$-ADMM with positive semidefinite $\widetilde{\mathbf{K}}$ and $C, \eta, \sigma > 0$
(with zero invertibility assumption on $\widetilde{\mathbf{K}}$), then $(\alpha^*, \mathbf{u}^*)$
is feasible and a local minimizer of $L_{0/1}$-KSVM on `ksvmFeasibleSet tildeK`. -/
theorem admm_limit_isLocalMinOn {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosSemidef) (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory tildeK C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) :
    (αStar, uStar) ∈ ksvmFeasibleSet tildeK ∧
      IsLocalMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (αStar, uStar) := by
  have hfeasStar := admm_limit_isKSVMFeasible hη hσ hΨ hlim
  let γ' : ℝ := 1 / (2 * σ)
  have hγ'_lt : γ' < 1 / σ := by
    dsimp [γ']; rw [div_lt_div_iff₀ (by positivity) hσ]; linarith
  have hstat_lam := admm_limit_lam_isKSVMPStationary hK hC hη hσ hΨ hlim (by positivity) hγ'_lt
  have hloc_lam := (isLocalMinOn_of_isKSVMPStationary hK hC hstat_lam).2
  have hK_eq := admm_limit_toEuclideanLin_eq hK hη hσ hΨ hlim
  let d : EuclideanSpace ℝ (Fin m) := αStar - lamStar
  have hKd : tildeK.toEuclideanLin d = 0 := by dsimp [d]; rw [map_sub, hK_eq, sub_self]
  let τ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) := fun p ↦ (p.1 - d, p.2)
  have hτ_cont : Continuous τ := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hτ_pt : τ (αStar, uStar) = (lamStar, uStar) := by ext i <;> simp [τ, d]
  have hτ_maps : Set.MapsTo τ (ksvmFeasibleSet tildeK) (ksvmFeasibleSet tildeK) := by
    rintro ⟨α, u⟩ hp
    rw [mem_ksvmFeasibleSet_iff, isKSVMFeasible_iff] at hp ⊢
    dsimp [τ]; rw [map_sub, hKd, sub_zero, hp]
  have hτ_obj : ∀ p, ksvmObjective tildeK C (τ p) = ksvmObjective tildeK C p := by
    rintro ⟨α, u⟩; dsimp [τ]
    rw [ksvmObjective_mk, ksvmObjective_mk, map_sub, hKd, sub_zero, inner_sub_left,
      ← inner_toEuclideanLin_symm hK.isHermitian d α, hKd, inner_zero_left, sub_zero]
  refine ⟨mem_ksvmFeasibleSet_iff.mpr hfeasStar, ?_⟩
  have hτ_within : Tendsto τ (𝓝[ksvmFeasibleSet tildeK] (αStar, uStar))
      (𝓝[ksvmFeasibleSet tildeK] (lamStar, uStar)) := by
    rw [← hτ_pt]
    exact (hτ_cont.tendsto (αStar, uStar)).inf (Filter.tendsto_principal_principal.mpr hτ_maps)
  filter_upwards [hτ_within hloc_lam] with p hp
  have hp' : ksvmObjective tildeK C (lamStar, uStar) ≤ ksvmObjective tildeK C (τ p) := hp
  rwa [← hτ_pt, hτ_obj, hτ_obj] at hp'

/-- Kernel-level convergence theorem for $L'_{0/1}$-ADMM: for any kernel function $k$, training
dataset $(x, y)$, parameters $C, \eta, \sigma > 0$, and convergent trajectory
$\Psi \to (\alpha^*, \mathbf{u}^*, \boldsymbol{\lambda}^*)$, the limit pair
$(\alpha^*, \mathbf{u}^*)$ is feasible and a local optimal solution of $L_{0/1}$-KSVM. -/
theorem ksvm_admm_limit_isLocalMinOn {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C η σ : ℝ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {αStar uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hk : IsKernelFunction k) (hC : 0 < C) (hη : 0 < η) (hσ : 0 < σ)
    (hΨ : IsAdmmTrajectory (ksvmTildeK k x y) C η σ Ψ)
    (hlim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar))) :
    (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y) ∧
      IsLocalMinOn (ksvmObjective (ksvmTildeK k x y) C)
        (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar) :=
  admm_limit_isLocalMinOn (posSemidef_ksvmTildeK hk x y) hC hη hσ hΨ hlim

/-! ### 4. Sharpness and Proof-Step Counterexamples -/

private theorem ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h0 : u 0 = v 0) : u = v := by
  ext i; rw [Subsingleton.elim i 0]; exact h0

private theorem ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then a else b

@[simp] private theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

/-- Explicit $m = 1$ Gaussian-kernel $L'_{0/1}$-ADMM period-2 trajectory ($C = 1$, $\sigma = 1$,
$\eta = 3$) demonstrating that a subsequence cluster point (`MapClusterPt`) of an
$L'_{0/1}$-ADMM sequence need not be primal feasible, justifying full-sequence convergence
$\boldsymbol{\Psi}^k \to \boldsymbol{\Psi}^*$ in the convergence theorem. -/
theorem exists_admm_periodic_clusterPt_not_feasible :
    let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let tildeK := ksvmTildeK k x y
    IsKernelFunction k ∧
      IsBinaryLabelVec y ∧
      tildeK.PosDef ∧
      ∃ (Ψ : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (αStar uStar lamStar : EuclideanSpace ℝ (Fin 1)),
        IsAdmmTrajectory tildeK 1 3 1 Ψ ∧
        MapClusterPt (αStar, uStar, lamStar) atTop Ψ ∧
        ¬ IsKSVMFeasible tildeK αStar uStar := by
  let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let tildeK := ksvmTildeK k x y
  have hk : IsKernelFunction k :=
    isKernelFunction_iff_isPsdKernel.mpr (RKHS.isPsdKernel_gaussianKernel 1)
  have hy : IsBinaryLabelVec y := isBinaryLabelVec_iff.mpr fun _ ↦ Or.inl rfl
  have hpd : tildeK.PosDef :=
    posDef_ksvmTildeK (RKHS.isStrictPdKernel_gaussianKernel zero_lt_one)
      (Function.injective_of_subsingleton x) hy
  have hK00 : tildeK 0 0 = 1 := by
    change ksvmTildeK (RKHS.gaussianKernel 1) x y 0 0 = 1
    rw [ksvmTildeK_apply, RKHS.gaussianKernel_self]; norm_num [y]
  have hK_lin : ∀ v : EuclideanSpace ℝ (Fin 1), tildeK.toEuclideanLin v = v := fun v ↦
    ext_fin1 (by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hK00])
  have hKT_lin : ∀ v : EuclideanSpace ℝ (Fin 1), tildeKᵀ.toEuclideanLin v = v := by
    rw [transpose_eq_of_posSemidef hpd.posSemidef]; exact hK_lin
  let α₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 / 2 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  let lam₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-3 / 2 : ℝ)
  let α₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  let s₀ := (α₀, u₀, lam₀)
  let s₁ := (α₁, u₁, lam₁)
  let Ψ := fun n : ℕ ↦ if Even n then s₀ else s₁
  have hnot_two_le_sqrt2 : ¬ ((2 : ℝ) ≤ √(2 * 1 / 1)) := fun hle ↦ by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hle 2
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hone_le_sqrt2 : (1 : ℝ) ≤ √(2 * 1 / 1) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hstep01 : IsAdmmStep tildeK 1 3 1 s₀ s₁ := by
    rw [isAdmmStep_def]; dsimp only [s₀, s₁]
    set z₀ := admmZVec tildeK 1 α₀ lam₀
    have hz₀ : z₀ 0 = 2 := by
      change (admmZVec tildeK 1 α₀ lam₀) 0 = 2; rw [admmZVec_def, hK_lin]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply, α₀, lam₀]
      norm_num
    have h0_notMem : (0 : Fin 1) ∉ admmWorkingSet 1 1 z₀ := by
      rw [mem_admmWorkingSet_iff, hz₀]; exact fun h ↦ hnot_two_le_sqrt2 h.2
    refine ⟨ext_fin1 ?_, ?_, ext_fin1 ?_⟩
    · rw [admmUUpdate_def, maskVec_apply_of_mem z₀ (Finset.mem_compl.mpr h0_notMem), hz₀]
    · rw [isAdmmAlphaNormalEq_def, toEuclideanLin_add, toEuclideanLin_smul,
        toEuclideanLin_rowSubmatrixGram, hK_lin, hKT_lin, hKT_lin]
      exact ext_fin1 (by
        simp only [PiLp.add_apply, PiLp.smul_apply, maskVec_apply_of_notMem _ h0_notMem, α₁]
        norm_num)
    · rw [admmLambdaUpdate_def, maskVec_apply_of_notMem _ h0_notMem]
  have hstep10 : IsAdmmStep tildeK 1 3 1 s₁ s₀ := by
    rw [isAdmmStep_def]; dsimp only [s₀, s₁]
    set z₁ := admmZVec tildeK 1 α₁ lam₁
    have hz₁ : z₁ 0 = 1 := by
      change (admmZVec tildeK 1 α₁ lam₁) 0 = 1; rw [admmZVec_def, hK_lin]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply, α₁, lam₁]
      norm_num
    have h0_mem : (0 : Fin 1) ∈ admmWorkingSet 1 1 z₁ := by
      rw [mem_admmWorkingSet_iff, hz₁]; exact ⟨zero_lt_one, hone_le_sqrt2⟩
    refine ⟨ext_fin1 ?_, ?_, ext_fin1 ?_⟩
    · rw [admmUUpdate_def, maskVec_apply_of_notMem z₁ (by simp [h0_mem])]
    · rw [isAdmmAlphaNormalEq_def, toEuclideanLin_add, toEuclideanLin_smul,
        toEuclideanLin_rowSubmatrixGram, hK_lin, hKT_lin, hKT_lin]
      exact ext_fin1 (by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          maskVec_apply_of_mem _ h0_mem, admmVVec_def, PiLp.sub_apply, onesVec_apply, α₀, u₀, lam₁]
        norm_num)
    · rw [admmLambdaUpdate_def, maskVec_apply_of_mem _ h0_mem, admmResidual_def, hK_lin]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, onesVec_apply,
        α₀, u₀, lam₀, lam₁]
      norm_num
  have htraj : IsAdmmTrajectory tildeK 1 3 1 Ψ := by
    rw [isAdmmTrajectory_def]; intro n
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simpa [Ψ, hn, hn1] using hstep01
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simpa [Ψ, hn, hn1] using hstep10
  have hcluster : MapClusterPt s₀ atTop Ψ := by
    rw [mapClusterPt_iff_frequently]; intro U hU
    rw [Filter.frequently_atTop]; intro N
    exact ⟨2 * N, by omega, by simpa [Ψ, even_two_mul N] using mem_of_mem_nhds hU⟩
  have hnot_feas : ¬ IsKSVMFeasible tildeK α₀ u₀ := by
    rw [isKSVMFeasible_iff, hK_lin]; intro hfeas
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hfeas
    simp only [PiLp.sub_apply, onesVec_apply, α₀, u₀] at h0; norm_num at h0
  exact ⟨hk, hy, hpd, Ψ, α₀, u₀, lam₀, htraj, hcluster, hnot_feas⟩

/-- Explicit $m = 2$ positive-definite Gaussian-kernel $L'_{0/1}$-ADMM trajectory ($C = 1/2$,
$\sigma = 4$, $\eta = 1$) converging to $\alpha^* = \boldsymbol{\lambda}^* = (-1, 0)$ and
$\mathbf{u}^* = (0, 1/2)$ with $z_2^k = \frac{1}{2} + \frac{1}{2} \cdot 5^{-(k+1)} \searrow
\frac{1}{2} = \sqrt{2C/\sigma}$ on $\overline{T}_k = \{1\}$. At the limit,
`IsKSVMPStationary` fails at the endpoint $\gamma = 1/\sigma = 1/4$, while holding for all
$\gamma' \in (0, 1/\sigma)$ and preserving `IsLocalMinOn`. -/
theorem exists_admm_limit_not_pStationary_at_inv_sigma :
    let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 fun _ ↦ √(Real.log 2)]
    let y : Fin 2 → ℝ := fun _ ↦ 1
    let tildeK := ksvmTildeK k x y
    let C : ℝ := 1 / 2
    let η : ℝ := 1
    let σ : ℝ := 4
    IsKernelFunction k ∧
      IsBinaryLabelVec y ∧
      tildeK.PosDef ∧
      tildeK = Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2) ∧
      ∃ (Ψ : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (αStar uStar lamStar : EuclideanSpace ℝ (Fin 2)),
        IsAdmmTrajectory tildeK C η σ Ψ ∧
        Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar)) ∧
        ¬ IsKSVMPStationary tildeK C (1 / σ) αStar uStar ∧
        (∀ γ' : ℝ, 0 < γ' → γ' < 1 / σ → IsKSVMPStationary tildeK C γ' αStar uStar) ∧
        (αStar, uStar) ∈ ksvmFeasibleSet tildeK ∧
        IsLocalMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (αStar, uStar) := by
  let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 fun _ ↦ √(Real.log 2)]
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let tildeK := ksvmTildeK k x y
  let C : ℝ := 1 / 2
  let η : ℝ := 1
  let σ : ℝ := 4
  have hk : IsKernelFunction k :=
    isKernelFunction_iff_isPsdKernel.mpr (RKHS.isPsdKernel_gaussianKernel 1)
  have hy : IsBinaryLabelVec y := isBinaryLabelVec_iff.mpr fun _ ↦ Or.inl rfl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx01 : x 0 ≠ x 1 := fun h ↦ by
    have h0 : (0 : ℝ) = √(Real.log 2) := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    linarith [Real.sqrt_pos.mpr hlog2_pos]
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hx01
    · exact absurd hij.symm hx01
    · rfl
  have hpd : tildeK.PosDef :=
    posDef_ksvmTildeK (RKHS.isStrictPdKernel_gaussianKernel zero_lt_one) hx_inj hy
  have hoff : k (augmentPoint (x 0)) (augmentPoint (x 1)) = 1 / 2 := by
    change RKHS.gaussianKernel 1 (augmentPoint (x 0)) (augmentPoint (x 1)) = 1 / 2
    rw [RKHS.gaussianKernel_def]
    have hnorm_sq : ‖augmentPoint (x 0) - augmentPoint (x 1)‖ ^ 2 = Real.log 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (augmentPoint (x 0) - augmentPoint (x 1)) 0 = -√(Real.log 2) := by
        change augmentPoint (x 0) (0 : Fin 1).castSucc -
            augmentPoint (x 1) (0 : Fin 1).castSucc = -√(Real.log 2)
        rw [augmentPoint_castSucc, augmentPoint_castSucc]; simp [x]
      have h1 : (augmentPoint (x 0) - augmentPoint (x 1)) 1 = 0 := by
        change augmentPoint (x 0) (Fin.last 1) - augmentPoint (x 1) (Fin.last 1) = 0
        rw [augmentPoint_last, augmentPoint_last, sub_self]
      rw [h0, h1]; simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hlog2_pos.le]
    rw [hnorm_sq, show -(1 / (1 : ℝ) ^ 2) * Real.log 2 = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hK_eq_mat : tildeK = Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 1 / 2) := by
    ext i j; revert i j; rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change ksvmTildeK (RKHS.gaussianKernel 1) x y 0 0 = _
      rw [ksvmTildeK_apply, RKHS.gaussianKernel_self]; norm_num [y]
    · change ksvmTildeK k x y 0 1 = _; rw [ksvmTildeK_apply, hoff]; norm_num [y]
    · change ksvmTildeK k x y 1 0 = _
      rw [ksvmTildeK_apply, hk.symm (augmentPoint (x 1)) (augmentPoint (x 0)), hoff]
      norm_num [y]
    · change ksvmTildeK (RKHS.gaussianKernel 1) x y 1 1 = _
      rw [ksvmTildeK_apply, RKHS.gaussianKernel_self]; norm_num [y]
  have hKT_eq : tildeKᵀ = tildeK := transpose_eq_of_posSemidef hpd.posSemidef
  have hsqrt_thresh : √(2 * C / σ) = 1 / 2 := by
    dsimp [C, σ]
    rw [show (2 * (1 / 2) / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let δ : ℕ → ℝ := fun n ↦ (1 / 5 : ℝ) ^ (n + 1)
  let αSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ vec2 (-1 + δ n) 0
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ vec2 0 (1 / 2 + (5 / 2) * δ n)
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ vec2 (-1 + δ n) 0
  let Ψ := fun n : ℕ ↦ (αSeq n, uSeq n, lamSeq n)
  let αStar : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0
  let uStar : EuclideanSpace ℝ (Fin 2) := vec2 0 (1 / 2)
  let lamStar : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ 1 / 5 := fun n ↦ by
    dsimp [δ]; rw [pow_succ']
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) (n := n)]
  have hδ_succ : ∀ n : ℕ, δ (n + 1) = δ n / 5 := fun n ↦ by dsimp [δ]; rw [pow_succ]; ring
  have hK_vec : ∀ a : ℝ, tildeK.toEuclideanLin (vec2 a 0) = vec2 a (a / 2) := fun a ↦
    ext_fin2
      (by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hK_eq_mat])
      (by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hK_eq_mat]; ring)
  have htraj : IsAdmmTrajectory tildeK C η σ Ψ := by
    rw [isAdmmTrajectory_def]; intro n
    rw [isAdmmStep_def]; dsimp only [Ψ]
    set zn := admmZVec tildeK σ (αSeq n) (lamSeq n)
    have hzn_eq : zn = vec2 (1 / 4 + (3 / 4) * δ n) (1 / 2 + δ n / 2) := by
      change admmZVec tildeK σ (vec2 (-1 + δ n) 0) (vec2 (-1 + δ n) 0) = _
      rw [admmZVec_def, hK_vec]
      exact ext_fin2 (by simp [σ]; ring) (by simp [σ]; ring)
    have h0_mem : (0 : Fin 2) ∈ admmWorkingSet C σ zn := by
      rw [mem_admmWorkingSet_iff, hsqrt_thresh, hzn_eq, vec2_zero]
      exact ⟨by linarith [hδ_pos n], by linarith [hδ_le n]⟩
    have h1_notMem : (1 : Fin 2) ∉ admmWorkingSet C σ zn := by
      rw [mem_admmWorkingSet_iff, hsqrt_thresh, hzn_eq, vec2_one]
      exact fun h ↦ by linarith [h.2, hδ_pos n]
    refine ⟨ext_fin2 ?_ ?_, ?_, ext_fin2 ?_ ?_⟩
    · rw [admmUUpdate_def, maskVec_apply_of_notMem zn (by simp [h0_mem])]; simp [uSeq]
    · rw [admmUUpdate_def, maskVec_apply_of_mem zn (Finset.mem_compl.mpr h1_notMem), hzn_eq]
      simp [uSeq, hδ_succ n]
    · rw [isAdmmAlphaNormalEq_def, toEuclideanLin_add, toEuclideanLin_smul,
        toEuclideanLin_rowSubmatrixGram, hKT_eq]
      have hmask_v : maskVec (admmWorkingSet C σ zn) (admmVVec σ (uSeq (n + 1)) (lamSeq n)) =
          vec2 ((-5 + δ n) / 4) 0 := ext_fin2
        (by rw [maskVec_apply_of_mem _ h0_mem, admmVVec_def]; simp [uSeq, lamSeq, σ]; ring)
        (by rw [maskVec_apply_of_notMem _ h1_notMem]; simp)
      have hαn1 : αSeq (n + 1) = vec2 (-1 + δ (n + 1)) 0 := rfl
      have hmask_Kα : maskVec (admmWorkingSet C σ zn) (tildeK.toEuclideanLin (αSeq (n + 1))) =
          vec2 (-1 + δ (n + 1)) 0 := by
        rw [hαn1, hK_vec]
        exact ext_fin2 (by rw [maskVec_apply_of_mem _ h0_mem]; simp)
          (by rw [maskVec_apply_of_notMem _ h1_notMem]; simp)
      rw [hmask_v, hmask_Kα, hαn1, hK_vec, hK_vec]
      exact ext_fin2 (by simp [σ, hδ_succ n]; ring) (by simp [σ, hδ_succ n]; ring)
    · rw [admmLambdaUpdate_def, maskVec_apply_of_mem _ h0_mem, admmResidual_def,
        show αSeq (n + 1) = vec2 (-1 + δ (n + 1)) 0 from rfl, hK_vec]
      simp [uSeq, lamSeq, η, σ, hδ_succ n]; ring
    · rw [admmLambdaUpdate_def, maskVec_apply_of_notMem _ h1_notMem]; simp [lamSeq]
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num))
  have hvec2_lim : ∀ (f g : ℕ → ℝ) (a b : ℝ),
      Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
      Tendsto (fun n ↦ vec2 (f n) (g n)) atTop (𝓝 (vec2 a b)) := by
    intro f g a b hf hg
    refine ((PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
    rw [Fin.forall_fin_two]; exact ⟨hf, hg⟩
  have hα_lim : Tendsto αSeq atTop (𝓝 αStar) :=
    hvec2_lim _ _ _ _ (by simpa using tendsto_const_nhds.add hδ_lim) tendsto_const_nhds
  have hu_lim : Tendsto uSeq atTop (𝓝 uStar) := by
    refine hvec2_lim _ _ _ _ tendsto_const_nhds ?_
    have hmul : Tendsto (fun n ↦ (5 / 2 : ℝ) * δ n) atTop (𝓝 0) := by
      simpa using hδ_lim.const_mul (5 / 2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hmul
  have hΨ_lim : Tendsto Ψ atTop (𝓝 (αStar, uStar, lamStar)) :=
    hα_lim.prodMk_nhds (hu_lim.prodMk_nhds hα_lim)
  have hnot_stat : ¬ IsKSVMPStationary tildeK C (1 / σ) αStar uStar := by
    rw [isKSVMPStationary_def]; rintro ⟨_, _, hprox⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hprox
    rw [proxL01_apply] at h1
    have harg : (uStar - (1 / σ) • αStar) 1 = 1 / 2 := by simp [uStar, αStar, σ]
    have hthr : √(2 * (1 / σ) * C) = 1 / 2 := by
      dsimp [C, σ]
      rw [show (2 * (1 / 4) * (1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg, proxL01Coord_of_mem_Ioc (by rw [hthr]; exact ⟨by norm_num, le_rfl⟩)] at h1
    simp [uStar] at h1
  have hC_pos : 0 < C := by norm_num [C]
  have hη_pos : 0 < η := by norm_num [η]
  have hσ_pos : 0 < σ := by norm_num [σ]
  have hdet : IsUnit tildeK.det := (Matrix.isUnit_iff_isUnit_det tildeK).mp hpd.isUnit
  have hstat_lt : ∀ γ' : ℝ, 0 < γ' → γ' < 1 / σ → IsKSVMPStationary tildeK C γ' αStar uStar :=
    fun γ' hγ' hγ'σ ↦
      (admm_limit_isKSVMPStationary_of_isUnit_det hpd.posSemidef hdet hC_pos hη_pos hσ_pos
        htraj hΨ_lim hγ' hγ'σ).2
  have hloc := admm_limit_isLocalMinOn hpd.posSemidef hC_pos hη_pos hσ_pos htraj hΨ_lim
  exact ⟨hk, hy, hpd, hK_eq_mat, Ψ, αStar, uStar, lamStar, htraj, hΨ_lim, hnot_stat, hstat_lt,
    hloc.1, hloc.2⟩

end Papers.arxiv_2203_00399
