module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2203_12223.ObjectiveTransform

/-!
# Subproblem (P3) Factorization and Rank-1 / Rank-2 Determinant Analysis

This file formalizes Section III-C1 and the rank-1 / rank-2 determinant analysis of Section III-C2
in Jinsong Hu, Xiaoqiang Shi, Youjia Chen, Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting
Intelligent Surface-Aided Covert Communications"*, arXiv:2203.12223 (v2), under standard Lean
axioms.

## Main declarations

* `det_one_add_outerProd`, `det_one_add_smul_outerProd`, `det_one_add_two_outerProd`,
  `det_one_add_two_smul_outerProd`, `mul_outerProd`, `outerProd_smul_left`, `outerProd_add_right`,
  `outerProd_mulVec`, `trace_outerProd`, `rank_smul_outerProd_le_one`, `rank_outerProd_le_one`, and
  `re_det_posDef_pos`: Weinstein-Aronszajn determinant identity, outer-product vector identities,
  and exact closed-form determinants for rank-1 and rank-2 outer-product perturbations of the
  identity matrix over `ℂ`.
* `singleElementMatrix`, `subproblemMatrixF1`, `subproblemRateF1`,
  `covertRateUpperBound_eq_logb_det_A_add_subproblemRateF1`, `rank_matrixA_eq`, `IsFeasibleP3`,
  `matrixD`, `matrixE`, `matrixE_eq_add`, `posDef_matrixE`, `inv_matrixD_mul_inv_eq_inv_matrixE`,
  and `subproblemRateF1_eq_logb_det_D_add`: Problem $\mathrm{(P3)}$ formulation, auxiliary matrices
  $\mathbf{D}_n$ and $\mathbf{E}_n$, positive definiteness and invertibility, full-rank property
  $\mathrm{rank}(\mathbf{A}_n) = N_b$, and log-determinant factorizations of $f_0(\mathbf{\Theta},
  P_a)$ and $f_1(\mathbf{\Theta}, P_a)$.
* `rank_inv_A_mul_B_eq_rank_B`, `rank_matrixB_le_one`, `rank_inv_A_mul_matrixB_le_one`,
  `inv_mul_matrixB_eq_zero_of_rank_zero`, `eigenIota`, `eigenIota_nonneg`, `inv_mul_matrixB_sq`,
  `exists_evd_inv_mul_matrixB`, `det_matrixD_eq`, and `logb_det_matrixD_eq`: rank bounds for
  $\mathbf{A}_n^{-1}\mathbf{B}_n$, scalar eigenvalue $\iota_n \ge 0$, minimal polynomial and EVD
  $\mathbf{A}_n^{-1}\mathbf{B}_n = \mathbf{W}_n \mathrm{diag}(\iota_n, 0, \dots, 0)
  \mathbf{W}_n^{-1}$, and $\log_2 |\mathbf{D}_n| = \log_2(1 + |\theta_n|^2 \iota_n)$.
* `eigenLambda`, `quadB`, `quadC`, `ofReal_quadB_eq`, `ofReal_quadC_eq`,
  `normSq_eigenLambda_le_quadB_mul_quadC`, `normSq_eigenLambda_fin_one`, `exactSecondDet`,
  `printedSecondDet`, `det_one_add_theta_inv_E_mul_outerProd`,
  `det_one_add_theta_inv_E_mul_matrixC`, `exactSecondDet_pos`,
  `subproblemRateF1_eq_exact_closedForm`, and `subproblemRateF1_fin_one`: rank-2 determinant
  analysis of $\mathbf{I}_{N_b} + \theta_n \mathbf{E}_n^{-1}\mathbf{C}_n + \theta_n^*
  \mathbf{E}_n^{-1}\mathbf{C}_n^H$, Cauchy-Schwarz inequality $|\lambda_n|^2 \le q_b q_c$, exact
  closed-form expression for $f_1(\theta_n)$, and $N_b = 1$ specialization.
* `errata_line319_rank_lt_counterexample`, `errata_eq23_active_norm_ne_one_counterexample`, and
  `errata_eq23_multi_antenna_passive_counterexample`: formal counterexamples for the rank-inequality
  and second-determinant discrepancies in Section III-C2.

## Source correspondence

* Section III-C1, lines 286–317, Equations (18)–(21): `subproblemMatrixF1`, `subproblemRateF1`,
  `covertRateUpperBound_eq_logb_det_A_add_subproblemRateF1`, `rank_matrixA_eq`, `IsFeasibleP3`,
  `isFeasibleP3_thetaCoeff_of_mem_iff_relayTransmitPower_le`, `matrixD`, `matrixE`,
  `matrixE_eq_add`, `posDef_matrixE`, `inv_matrixD_mul_inv_eq_inv_matrixE`,
  `subproblemRateF1_eq_logb_det_D_add`.
* Section III-C2, lines 319–326, Equation (22): `rank_inv_A_mul_B_eq_rank_B`,
  `rank_inv_A_mul_matrixB_le_one`, `inv_mul_matrixB_eq_zero_of_rank_zero`, `eigenIota`,
  `eigenIota_nonneg`, `inv_mul_matrixB_sq`, `exists_evd_inv_mul_matrixB`, `det_matrixD_eq`,
  `logb_det_matrixD_eq`.
* Section III-C2, lines 328–343, Equations (23)–(24): `eigenLambda`, `quadB`, `quadC`,
  `ofReal_quadB_eq`, `ofReal_quadC_eq`, `normSq_eigenLambda_le_quadB_mul_quadC`, `exactSecondDet`,
  `printedSecondDet`, `det_one_add_theta_inv_E_mul_matrixC`,
  `subproblemRateF1_eq_exact_closedForm`, `subproblemRateF1_fin_one`,
  `printedSecondDet_eq_exactSecondDet_of_norm_eq_one_fin_one`.

## Formalization notes

* Section III-C2, line 319 writes $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) <
  \mathrm{rank}(\mathbf{B}_n) = 1$ and states that $\mathbf{A}_n^{-1}\mathbf{B}_n$ is not
  diagonalizable when $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) = 0$. Since $\mathbf{A}_n$ is
  invertible, left-multiplying by $\mathbf{A}_n^{-1}$ preserves rank
  (`rank_inv_A_mul_B_eq_rank_B`, `errata_line319_rank_lt_counterexample`), so the weak inequality
  $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) = \mathrm{rank}(\mathbf{B}_n) \le 1$ holds
  (`rank_inv_A_mul_matrixB_le_one`), and when its rank is zero the matrix vanishes identically
  (`inv_mul_matrixB_eq_zero_of_rank_zero`) and is trivially diagonal.
* Equations (23)–(24), lines 330–343 write $1 + |\theta_n|^2 |\lambda_n|^2 +
  2\,\mathrm{Re}(\theta_n \lambda_n) - v_n' v_n |\lambda_n|^2$ with $v_n' v_n = 1$ for
  $\det(\mathbf{I}_{N_b} + \theta_n \mathbf{E}_n^{-1}\mathbf{C}_n +
  \theta_n^* \mathbf{E}_n^{-1}\mathbf{C}_n^H)$. The exact rank-2 determinant is
  $1 + |\theta_n|^2(|\lambda_n|^2 - q_b q_c) + 2\,\mathrm{Re}(\theta_n \lambda_n)$ where
  $q_b = \mathrm{Re}(\mathbf{b}_n^H \mathbf{E}_n^{-1} \mathbf{b}_n)$ and
  $q_c = \mathrm{Re}(\mathbf{c}_n^H \mathbf{E}_n^{-1} \mathbf{c}_n)$
  (`det_one_add_theta_inv_E_mul_matrixC`, `subproblemRateF1_eq_exact_closedForm`). The printed
  expression coincides with the exact determinant when $N_b = 1$ and $|\theta_n| = 1$
  (`printedSecondDet_eq_exactSecondDet_of_norm_eq_one_fin_one`), but differs when $|\theta_n| \neq
  1$ for an active element (`errata_eq23_active_norm_ne_one_counterexample`) or when $N_b \ge 2$
  and $|\lambda_n|^2 < q_b q_c$ (`errata_eq23_multi_antenna_passive_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {m k l N N_a N_b : ℕ}

/-! ### General Positive-Definite, Outer-Product, and Weinstein-Aronszajn Identities -/

/-- The real part of the determinant of any positive definite complex matrix is strictly positive.
-/
theorem re_det_posDef_pos {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) : 0 < M.det.re := by
  rw [re_det_isHermitian_eq_prod_eigenvalues hM.isHermitian]
  exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i

private theorem isUnit_det_of_posDef {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private theorem isHermitian_inv_of_isHermitian {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    M⁻¹.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM.eq]

@[simp] private theorem im_star_dotProduct_mulVec_of_isHermitian {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (x : Fin m → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have him := congrArg Complex.im (hM.star_dotProduct_mulVec_comm x x)
  simp only [RCLike.star_def, Complex.conj_im] at him; linarith

private theorem star_dotProduct_mulVec_eq_ofReal_re {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (x : Fin m → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) :=
  Complex.ext rfl (by simp [im_star_dotProduct_mulVec_of_isHermitian hM x])

private theorem eq_zero_of_rank_eq_zero {A : Matrix (Fin m) (Fin k) ℂ} (h : A.rank = 0) :
    A = 0 := by
  have hrange : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
  rw [hrange, Submodule.mem_bot] at hmem
  have hj := congrFun hmem i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hj

/-- Left-multiplying an outer product by a matrix acts on the left vector:
$\mathbf{A}(\mathbf{u}\mathbf{v}^H) = (\mathbf{A}\mathbf{u})\mathbf{v}^H$. -/
theorem mul_outerProd (A : Matrix (Fin m) (Fin k) ℂ) (u : Fin k → ℂ) (v : Fin l → ℂ) :
    A * outerProd u v = outerProd (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

/-- Scalar multiplication on the left vector of an outer product:
$(c\mathbf{u})\mathbf{v}^H = c(\mathbf{u}\mathbf{v}^H)$. -/
theorem outerProd_smul_left (c : ℂ) (u : Fin m → ℂ) (v : Fin k → ℂ) :
    outerProd (c • u) v = c • outerProd u v := by ext i j; simp [mul_assoc]

/-- Right-additivity of outer products:
$\mathbf{u}(\mathbf{v}_1 + \mathbf{v}_2)^H = \mathbf{u}\mathbf{v}_1^H +
\mathbf{u}\mathbf{v}_2^H$. -/
theorem outerProd_add_right (u : Fin m → ℂ) (v₁ v₂ : Fin k → ℂ) :
    outerProd u (v₁ + v₂) = outerProd u v₁ + outerProd u v₂ := by
  ext i j; simp only [outerProd_apply, Matrix.add_apply, Pi.add_apply, star_add, mul_add]

/-- Action of a complex outer product $\mathbf{u}\mathbf{v}^H$ on a vector $\mathbf{w}$:
$(\mathbf{u}\mathbf{v}^H)\mathbf{w} = (\mathbf{v}^H\mathbf{w})\mathbf{u}$. -/
theorem outerProd_mulVec (u : Fin m → ℂ) (v w : Fin k → ℂ) :
    outerProd u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The trace of a rank-1 outer product $\mathbf{u}\mathbf{v}^H$ equals $\mathbf{v}^H\mathbf{u}$. -/
theorem trace_outerProd (u v : Fin m → ℂ) : (outerProd u v).trace = star v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag_apply, outerProd_apply, dotProduct, Pi.star_apply, mul_comm]

/-- Any scalar multiple of an outer product has matrix rank at most `1`. -/
theorem rank_smul_outerProd_le_one (c : ℂ) (u : Fin m → ℂ) (v : Fin k → ℂ) :
    (c • outerProd u v).rank ≤ 1 := by
  rw [← outerProd_smul_left, outerProd_def]; exact Matrix.rank_vecMulVec_le (c • u) (star v)

/-- Any outer product has matrix rank at most `1`. -/
theorem rank_outerProd_le_one (u : Fin m → ℂ) (v : Fin k → ℂ) : (outerProd u v).rank ≤ 1 := by
  simpa using rank_smul_outerProd_le_one 1 u v

private theorem det_one_add_mul_eq_det_one_add_mul (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin m) ℂ) : (1 + A * B).det = (1 + B * A).det :=
  Matrix.det_one_add_mul_comm A B

/-- Rank-1 Sylvester determinant identity:
$\det(\mathbf{I}_m + \mathbf{u}\mathbf{v}^H) = 1 + \mathbf{v}^H \mathbf{u}$. -/
theorem det_one_add_outerProd (u v : Fin m → ℂ) : (1 + outerProd u v).det = 1 + (star v ⬝ᵥ u) := by
  rw [outerProd_def, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

/-- Scaled rank-1 Sylvester determinant identity:
$\det(\mathbf{I}_m + c\,\mathbf{u}\mathbf{v}^H) = 1 + c(\mathbf{v}^H \mathbf{u})$. -/
theorem det_one_add_smul_outerProd (c : ℂ) (u v : Fin m → ℂ) :
    (1 + c • outerProd u v).det = 1 + c * (star v ⬝ᵥ u) := by
  rw [← outerProd_smul_left, det_one_add_outerProd, dotProduct_smul, smul_eq_mul]

/-- Rank-2 Sylvester / Weinstein-Aronszajn determinant identity:
$\det(\mathbf{I}_m + \mathbf{u}_1\mathbf{v}_1^H + \mathbf{u}_2\mathbf{v}_2^H) =
(1 + \mathbf{v}_1^H\mathbf{u}_1)(1 + \mathbf{v}_2^H\mathbf{u}_2) -
(\mathbf{v}_1^H\mathbf{u}_2)(\mathbf{v}_2^H\mathbf{u}_1)$. -/
theorem det_one_add_two_outerProd (u₁ v₁ u₂ v₂ : Fin m → ℂ) :
    (1 + outerProd u₁ v₁ + outerProd u₂ v₂).det = (1 + (star v₁ ⬝ᵥ u₁)) * (1 + (star v₂ ⬝ᵥ u₂)) -
        (star v₁ ⬝ᵥ u₂) * (star v₂ ⬝ᵥ u₁) := by
  let U : Matrix (Fin m) (Fin 2) ℂ := Matrix.of fun i k ↦ if k = 0 then u₁ i else u₂ i
  let V : Matrix (Fin 2) (Fin m) ℂ :=
    Matrix.of fun k j ↦ if k = 0 then star (v₁ j) else star (v₂ j)
  have hUV : outerProd u₁ v₁ + outerProd u₂ v₂ = U * V := by
    ext i j; simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_assoc, hUV, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  change (1 + (star v₁ ⬝ᵥ u₁)) * (1 + (star v₂ ⬝ᵥ u₂)) -
    (0 + (star v₁ ⬝ᵥ u₂)) * (0 + (star v₂ ⬝ᵥ u₁)) = _
  simp only [zero_add]

/-- Scaled rank-2 Sylvester / Weinstein-Aronszajn determinant identity. -/
theorem det_one_add_two_smul_outerProd (c₁ c₂ : ℂ) (u₁ v₁ u₂ v₂ : Fin m → ℂ) :
    (1 + c₁ • outerProd u₁ v₁ + c₂ • outerProd u₂ v₂).det =
      (1 + c₁ * (star v₁ ⬝ᵥ u₁)) * (1 + c₂ * (star v₂ ⬝ᵥ u₂)) -
        c₁ * c₂ * (star v₁ ⬝ᵥ u₂) * (star v₂ ⬝ᵥ u₁) := by
  rw [← outerProd_smul_left c₁, ← outerProd_smul_left c₂, det_one_add_two_outerProd,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]; ring

/-! ### Section III-C1: Problem (P3), Auxiliary Matrices $\mathbf{D}_n$ and $\mathbf{E}_n$ -/

/-- Single-element covariance matrix $\mathbf{A}_n + |z|^2 \mathbf{B}_n + z \mathbf{C}_n +
z^* \mathbf{C}_n^H$ obtained when the $n$-th HR-RIS coefficient takes value $z \in \mathbb{C}$. -/
noncomputable def singleElementMatrix (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    Matrix (Fin N_b) (Fin N_b) ℂ :=
  matrixA Q ρ H_rb H_ar H_ab θ n + ((‖z‖ ^ 2 : ℝ) : ℂ) • matrixB Q ρ H_rb H_ar n +
    z • matrixC ρ H_rb H_ar H_ab θ n + star z • (matrixC ρ H_rb H_ar H_ab θ n)ᴴ

theorem singleElementMatrix_def (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    singleElementMatrix Q ρ H_rb H_ar H_ab θ n z =
      matrixA Q ρ H_rb H_ar H_ab θ n + ((‖z‖ ^ 2 : ℝ) : ℂ) • matrixB Q ρ H_rb H_ar n +
        z • matrixC ρ H_rb H_ar H_ab θ n + star z • (matrixC ρ H_rb H_ar H_ab θ n)ᴴ := rfl

/-- Evaluating `singleElementMatrix` at $z = \theta_n$ recovers $\mathbf{R} + \rho \mathbf{U}_b$. -/
theorem upperBoundMatrix_eq_singleElementMatrix (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    upperBoundMatrix P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      singleElementMatrix Q (transmitSNR P_a σ_b_sq) H_rb H_ar H_ab (thetaCoeff Q β μ) n
        (thetaCoeff Q β μ n) := by rw [upperBoundMatrix_eq_singleElement, singleElementMatrix_def]

/-- Representation of `singleElementMatrix` as $\mathbf{I}_{N_b}$ plus a sum of Gram matrices. -/
theorem singleElementMatrix_eq_one_add (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let X := z • outerProd (bobVec H_rb n) (aliceVec H_ar n) + remChannel H_rb H_ar H_ab θ n
    singleElementMatrix Q ρ H_rb H_ar H_ab θ n z =
      1 + ((∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
        (if n ∈ Q then ((‖z‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb n) (bobVec H_rb n) else 0) +
        (ρ : ℂ) • (X * Xᴴ)) := by
  dsimp only; set E_n := outerProd (bobVec H_rb n) (aliceVec H_ar n)
  set R_n := remChannel H_rb H_ar H_ab θ n
  have hXX : (z • E_n + R_n) * (z • E_n + R_n)ᴴ =
      R_n * R_nᴴ + ((‖z‖ ^ 2 : ℝ) : ℂ) • (E_n * E_nᴴ) +
        z • (E_n * R_nᴴ) + star z • (E_n * R_nᴴ)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; abel_nf
  rw [singleElementMatrix_def, matrixA_def, matrixB_def, matrixC_def, hXX,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  split_ifs <;> simp only [smul_add, smul_comm (ρ : ℂ), E_n, R_n] <;> abel_nf

private theorem posSemidef_singleElementPerturb (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let X := z • outerProd (bobVec H_rb n) (aliceVec H_ar n) + remChannel H_rb H_ar H_ab θ n
    ((∑ i ∈ Q.erase n, ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)) +
      (if n ∈ Q then ((‖z‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb n) (bobVec H_rb n) else 0) +
      (ρ : ℂ) • (X * Xᴴ)).PosSemidef := by
  classical
  have h1 : (∑ i ∈ Q.erase n,
      ((‖θ i‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb i) (bobVec H_rb i)).PosSemidef := by
    induction Q.erase n using Finset.induction with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert i s his ih =>
        rw [Finset.sum_insert his]
        exact ((posSemidef_outerProd_self _).smul (by exact_mod_cast sq_nonneg ‖θ i‖)).add ih
  have h2 : (if n ∈ Q then
      ((‖z‖ ^ 2 : ℝ) : ℂ) • outerProd (bobVec H_rb n) (bobVec H_rb n) else 0).PosSemidef := by
    split_ifs
    · exact (posSemidef_outerProd_self _).smul (by exact_mod_cast sq_nonneg ‖z‖)
    · exact Matrix.PosSemidef.zero
  exact (h1.add h2).add ((Matrix.posSemidef_self_mul_conjTranspose _).smul (by exact_mod_cast hρ))

/-- For any $\rho \ge 0$ and any $z \in \mathbb{C}$, `singleElementMatrix` is positive definite. -/
theorem posDef_singleElementMatrix (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).PosDef := by
  rw [singleElementMatrix_eq_one_add]
  exact posDef_one_add_posSemidef (posSemidef_singleElementPerturb Q hρ H_rb H_ar H_ab θ n z)

/-- `singleElementMatrix` is Hermitian for any real $\rho$ and complex $z$. -/
theorem isHermitian_singleElementMatrix (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).IsHermitian := by
  rw [singleElementMatrix_def, add_assoc (matrixA Q ρ H_rb H_ar H_ab θ n + _)]
  have hB : (((‖z‖ ^ 2 : ℝ) : ℂ) • matrixB Q ρ H_rb H_ar n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_matrixB Q ρ H_rb H_ar n).eq]
  have hC : (z • matrixC ρ H_rb H_ar H_ab θ n +
      star z • (matrixC ρ H_rb H_ar H_ab θ n)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star, add_comm]
  exact ((isHermitian_matrixA Q ρ H_rb H_ar H_ab θ n).add hB).add hC

/-- For $\rho \ge 0$, the determinant of `singleElementMatrix` has real part at least `1`. -/
theorem one_le_re_det_singleElementMatrix (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    1 ≤ (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re := by
  rw [singleElementMatrix_eq_one_add]
  exact one_le_re_det_one_add_posSemidef
    (posSemidef_singleElementPerturb Q hρ H_rb H_ar H_ab θ n z)

/-- For $\rho \ge 0$, the determinant of `singleElementMatrix` has strictly positive real part. -/
theorem re_det_singleElementMatrix_pos (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    0 < (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re :=
  re_det_posDef_pos (posDef_singleElementMatrix Q hρ H_rb H_ar H_ab θ n z)

/-- When $\rho \ge 0$, $\mathbf{A}_n$ has full rank $\mathrm{rank}(\mathbf{A}_n) = N_b$. -/
theorem rank_matrixA_eq (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) :
    (matrixA Q ρ H_rb H_ar H_ab θ n).rank = N_b := by
  simpa [Fintype.card_fin] using Matrix.rank_of_isUnit _ (isUnit_matrixA Q hρ H_rb H_ar H_ab θ n)

/-- Inner matrix $\mathbf{I}_{N_b} + |\theta_n|^2 \mathbf{A}_n^{-1}\mathbf{B}_n +
\theta_n \mathbf{A}_n^{-1}\mathbf{C}_n + \theta_n^* \mathbf{A}_n^{-1}\mathbf{C}_n^H$ of $f_1$. -/
noncomputable def subproblemMatrixF1 (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ)
    (θ_n : ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) + θ_n • (A_n⁻¹ * C_n) + star θ_n • (A_n⁻¹ * C_nᴴ)

theorem subproblemMatrixF1_def (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    subproblemMatrixF1 A_n B_n C_n θ_n = 1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) +
        θ_n • (A_n⁻¹ * C_n) + star θ_n • (A_n⁻¹ * C_nᴴ) := rfl

/-- Single-element subproblem objective function
$f_1(\theta_n) = \log_2 |\mathbf{I}_{N_b} + |\theta_n|^2 \mathbf{A}_n^{-1}\mathbf{B}_n +
\theta_n \mathbf{A}_n^{-1}\mathbf{C}_n + \theta_n^* \mathbf{A}_n^{-1}\mathbf{C}_n^H|$. -/
noncomputable def subproblemRateF1 (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) : ℝ :=
  Real.logb 2
    ((1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) +
      θ_n • (A_n⁻¹ * C_n) + star θ_n • (A_n⁻¹ * C_nᴴ)).det.re)

theorem subproblemRateF1_def (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    subproblemRateF1 A_n B_n C_n θ_n = Real.logb 2
        ((1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) +
          θ_n • (A_n⁻¹ * C_n) + star θ_n • (A_n⁻¹ * C_nᴴ)).det.re) := rfl

theorem subproblemRateF1_eq_logb_subproblemMatrixF1 (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ)
    (θ_n : ℂ) :
    subproblemRateF1 A_n B_n C_n θ_n = Real.logb 2 (subproblemMatrixF1 A_n B_n C_n θ_n).det.re :=
  rfl

/-- Left-multiplying `subproblemMatrixF1` by invertible $\mathbf{A}_n$ recovers
$\mathbf{A}_n + |\theta_n|^2 \mathbf{B}_n + \theta_n \mathbf{C}_n + \theta_n^* \mathbf{C}_n^H$. -/
theorem mul_subproblemMatrixF1 {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : IsUnit A_n.det)
    (B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    A_n * subproblemMatrixF1 A_n B_n C_n θ_n =
      A_n + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • B_n + θ_n • C_n + star θ_n • C_nᴴ := by
  rw [subproblemMatrixF1_def]
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_nonsing_inv_cancel_left A_n _ hA]

/-- Determinant factorization for `singleElementMatrix` into $\det \mathbf{A}_n$ and
$\det(\mathrm{subproblemMatrixF1})$. -/
theorem re_det_subproblemMatrixF1_eq_div (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    (subproblemMatrixF1 A_n B_n C_n z).det.re =
      (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re / A_n.det.re := by
  dsimp only; set A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  set B_n := matrixB Q ρ H_rb H_ar n; set C_n := matrixC ρ H_rb H_ar H_ab θ n
  have hA_unit : IsUnit A_n.det := isUnit_det_matrixA Q hρ H_rb H_ar H_ab θ n
  have hA_pos : 0 < A_n.det.re := re_det_matrixA_pos Q hρ H_rb H_ar H_ab θ n
  have hmul : A_n.det * (subproblemMatrixF1 A_n B_n C_n z).det =
      (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det := by
    rw [← Matrix.det_mul, mul_subproblemMatrixF1 hA_unit, singleElementMatrix_def]
  rw [det_isHermitian_eq_ofReal_re (isHermitian_matrixA Q ρ H_rb H_ar H_ab θ n),
    det_isHermitian_eq_ofReal_re (isHermitian_singleElementMatrix Q ρ H_rb H_ar H_ab θ n z)]
    at hmul
  have hdet : (subproblemMatrixF1 A_n B_n C_n z).det =
      (((singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re / A_n.det.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hA_pos.ne')
      (by simpa [mul_comm] using hmul)
  rw [hdet, Complex.ofReal_re]

/-- Strict positivity of $\mathrm{Re}\det(\mathrm{subproblemMatrixF1})$ for all $z \in \mathbb{C}$
when $\rho \ge 0$. -/
theorem re_det_subproblemMatrixF1_pos (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    0 < (subproblemMatrixF1 A_n B_n C_n z).det.re := by
  dsimp only; rw [re_det_subproblemMatrixF1_eq_div Q hρ H_rb H_ar H_ab θ n z]
  exact div_pos (re_det_singleElementMatrix_pos Q hρ H_rb H_ar H_ab θ n z)
    (re_det_matrixA_pos Q hρ H_rb H_ar H_ab θ n)

/-- Decomposition of the single-element log-determinant into $\log_2 |\mathbf{A}_n| + f_1(z)$ for
any $z \in \mathbb{C}$ when $\rho \ge 0$. -/
theorem logb_det_singleElementMatrix_eq_add_subproblemRateF1 (Q : Finset (Fin N)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    Real.logb 2 (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re =
      Real.logb 2 A_n.det.re + subproblemRateF1 A_n B_n C_n z := by
  dsimp only
  have hA_pos := re_det_matrixA_pos Q hρ H_rb H_ar H_ab θ n
  have hS_pos := re_det_singleElementMatrix_pos Q hρ H_rb H_ar H_ab θ n z
  rw [subproblemRateF1_eq_logb_subproblemMatrixF1,
    re_det_subproblemMatrixF1_eq_div Q hρ H_rb H_ar H_ab θ n z,
    Real.logb_div hS_pos.ne' hA_pos.ne', add_sub_cancel]

/-- Exact additive decomposition $f_0(\mathbf{\Theta}, P_a) = \log_2 |\mathbf{A}_n| +
f_1(\mathbf{\Theta}, P_a)$ isolating the $n$-th HR-RIS element. -/
theorem covertRateUpperBound_eq_logb_det_A_add_subproblemRateF1 (Q : Finset (Fin N))
    {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
    let B_n := matrixB Q ρ H_rb H_ar n; let C_n := matrixC ρ H_rb H_ar H_ab θ n
    covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab =
      Real.logb 2 A_n.det.re + subproblemRateF1 A_n B_n C_n (θ n) := by
  dsimp only
  rw [covertRateUpperBound_def, upperBoundMatrix_eq_singleElementMatrix Q P_a σ_b_sq H_rb H_ar H_ab
    β μ n]
  exact logb_det_singleElementMatrix_eq_add_subproblemRateF1 Q (transmitSNR_nonneg hPa hσ)
    H_rb H_ar H_ab (thetaCoeff Q β μ) n (thetaCoeff Q β μ n)

/-- Feasibility predicate for single-element subproblem $\mathrm{(P3)}$: unit modulus $|z| = 1$ for
passive elements $n \notin \mathbb{Q}$, and active relay power bound
$|z|^2 \le (P_r^{\mathrm{max}} - \widetilde{P}_{r,n}) / (\sigma_b^2 + P_a \|\mathbf{b}_n\|^2)$ for
active elements $n \in \mathbb{Q}$. -/
def IsFeasibleP3 (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (z : ℂ) : Prop :=
  if n ∈ Q then
    ‖z‖ ^ 2 ≤
      (P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) / (σ_b_sq + P_a * bobVecNormSq H_rb n)
  else ‖z‖ = 1

theorem IsFeasibleP3_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z = (if n ∈ Q then
        ‖z‖ ^ 2 ≤
          (P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) / (σ_b_sq + P_a * bobVecNormSq H_rb n)
      else ‖z‖ = 1) := rfl

@[simp] theorem isFeasibleP3_iff (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z ↔ if n ∈ Q then
        ‖z‖ ^ 2 ≤
          (P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) / (σ_b_sq + P_a * bobVecNormSq H_rb n)
      else ‖z‖ = 1 := Iff.rfl

theorem isFeasibleP3_of_mem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∈ Q) (z : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z ↔ ‖z‖ ^ 2 ≤
        (P_r_max - otherRelayPower Q P_a σ_b_sq H_rb β n) / (σ_b_sq + P_a * bobVecNormSq H_rb n) :=
  by simp [IsFeasibleP3, hn]

theorem isFeasibleP3_of_notMem {Q : Finset (Fin N)} (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) {n : Fin N} (hn : n ∉ Q) (z : ℂ) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n z ↔ ‖z‖ = 1 := by simp [IsFeasibleP3, hn]

/-- For an active element $n \in \mathbb{Q}$, $\theta_n$ satisfies `IsFeasibleP3` if and only if
the total active relay transmit power satisfies $P_r \le P_r^{\mathrm{max}}$. -/
theorem isFeasibleP3_thetaCoeff_of_mem_iff_relayTransmitPower_le (Q : Finset (Fin N))
    {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) {n : Fin N} (hn : n ∈ Q) :
    IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n) ↔
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max := by
  rw [isFeasibleP3_of_mem _ _ _ _ _ hn, norm_thetaCoeff_of_mem β μ hn,
    relayTransmitPower_le_iff_norm_beta_sq_le Q hPa hσ P_r_max H_rb β μ hn]

/-- Auxiliary matrix $\mathbf{D}_n = \mathbf{I}_{N_b} + |\theta_n|^2 \mathbf{A}_n^{-1}\mathbf{B}_n$.
-/
noncomputable def matrixD (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ)
    (θ_n : ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ := 1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n)

/-- Auxiliary matrix $\mathbf{E}_n = \mathbf{A}_n \mathbf{D}_n$. -/
noncomputable def matrixE (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ)
    (θ_n : ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ := A_n * matrixD A_n B_n θ_n

theorem matrixD_def (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    matrixD A_n B_n θ_n = 1 + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • (A_n⁻¹ * B_n) := rfl

theorem matrixE_def (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    matrixE A_n B_n θ_n = A_n * matrixD A_n B_n θ_n := rfl

/-- `matrixD` depends on $\theta_n$ only through its modulus $\|\theta_n\|$. -/
theorem matrixD_congr_norm (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ) {z₁ z₂ : ℂ}
    (h : ‖z₁‖ = ‖z₂‖) : matrixD A_n B_n z₁ = matrixD A_n B_n z₂ := by
  rw [matrixD_def, matrixD_def, h]

/-- `matrixE` depends on $\theta_n$ only through its modulus $\|\theta_n\|$. -/
theorem matrixE_congr_norm (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ) {z₁ z₂ : ℂ}
    (h : ‖z₁‖ = ‖z₂‖) : matrixE A_n B_n z₁ = matrixE A_n B_n z₂ := by
  rw [matrixE_def, matrixE_def, matrixD_congr_norm A_n B_n h]

/-- Decomposition of `subproblemMatrixF1` in terms of $\mathbf{D}_n$. -/
theorem subproblemMatrixF1_eq_matrixD_add (A_n B_n C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    subproblemMatrixF1 A_n B_n C_n θ_n =
      matrixD A_n B_n θ_n + θ_n • (A_n⁻¹ * C_n) + star θ_n • (A_n⁻¹ * C_nᴴ) := rfl

/-- When $\mathbf{A}_n$ is invertible, $\mathbf{E}_n = \mathbf{A}_n + |\theta_n|^2 \mathbf{B}_n$. -/
theorem matrixE_eq_add {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : IsUnit A_n.det)
    (B_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    matrixE A_n B_n θ_n = A_n + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • B_n := by
  rw [matrixE_def, matrixD_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_nonsing_inv_cancel_left A_n B_n hA]

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\mathbf{E}_n = \mathbf{A}_n \mathbf{D}_n$ is positive definite. -/
theorem posDef_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : (matrixE A_n B_n θ_n).PosDef := by
  rw [matrixE_eq_add (isUnit_det_of_posDef hA)]
  exact hA.add_posSemidef (hB.smul (by exact_mod_cast sq_nonneg ‖θ_n‖))

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\mathbf{E}_n$ is Hermitian. -/
theorem isHermitian_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : (matrixE A_n B_n θ_n).IsHermitian :=
  (posDef_matrixE hA hB θ_n).isHermitian

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\mathbf{E}_n$ is invertible. -/
theorem isUnit_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : IsUnit (matrixE A_n B_n θ_n) :=
  (posDef_matrixE hA hB θ_n).isUnit

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\det \mathbf{E}_n$ is a unit. -/
theorem isUnit_det_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : IsUnit (matrixE A_n B_n θ_n).det :=
  isUnit_det_of_posDef (posDef_matrixE hA hB θ_n)

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\mathrm{Re}\det \mathbf{E}_n > 0$. -/
theorem re_det_matrixE_pos {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : 0 < (matrixE A_n B_n θ_n).det.re :=
  re_det_posDef_pos (posDef_matrixE hA hB θ_n)

/-- Determinant of $\mathbf{D}_n$ expressed as the ratio $\det \mathbf{E}_n / \det \mathbf{A}_n$. -/
theorem det_matrixD_eq_div {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) :
    (matrixD A_n B_n θ_n).det = (((matrixE A_n B_n θ_n).det.re / A_n.det.re : ℝ) : ℂ) := by
  have hmul : A_n.det * (matrixD A_n B_n θ_n).det = (matrixE A_n B_n θ_n).det := by
    rw [← Matrix.det_mul, ← matrixE_def]
  rw [det_isHermitian_eq_ofReal_re hA.isHermitian,
    det_isHermitian_eq_ofReal_re (isHermitian_matrixE hA hB θ_n)] at hmul
  rw [Complex.ofReal_div]
  exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (re_det_posDef_pos hA).ne')
    (by simpa [mul_comm] using hmul)

/-- Real part of $\det \mathbf{D}_n$ as $\mathrm{Re}\det \mathbf{E}_n / \mathrm{Re}\det
\mathbf{A}_n$. -/
theorem re_det_matrixD_eq_div {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) :
    (matrixD A_n B_n θ_n).det.re = (matrixE A_n B_n θ_n).det.re / A_n.det.re := by
  rw [det_matrixD_eq_div hA hB θ_n, Complex.ofReal_re]

/-- Strict positivity $\mathrm{Re}\det \mathbf{D}_n > 0$ when $\mathbf{A}_n$ is positive definite
and $\mathbf{B}_n$ is positive semidefinite. -/
theorem re_det_matrixD_pos {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : 0 < (matrixD A_n B_n θ_n).det.re := by
  rw [re_det_matrixD_eq_div hA hB θ_n]
  exact div_pos (re_det_matrixE_pos hA hB θ_n) (re_det_posDef_pos hA)

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\det \mathbf{D}_n$ is real. -/
theorem det_matrixD_eq_ofReal_re {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) :
    (matrixD A_n B_n θ_n).det = ((matrixD A_n B_n θ_n).det.re : ℂ) := by
  rw [re_det_matrixD_eq_div hA hB θ_n, ← det_matrixD_eq_div hA hB θ_n]

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\det \mathbf{D}_n$ is a unit. -/
theorem isUnit_det_matrixD {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : IsUnit (matrixD A_n B_n θ_n).det := by
  rw [det_matrixD_eq_ofReal_re hA hB θ_n]
  exact Ne.isUnit (Complex.ofReal_ne_zero.mpr (re_det_matrixD_pos hA hB θ_n).ne')

/-- When $\mathbf{A}_n$ is positive definite and $\mathbf{B}_n$ is positive semidefinite,
$\mathbf{D}_n$ is invertible. -/
theorem isUnit_matrixD {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef)
    (hB : B_n.PosSemidef) (θ_n : ℂ) : IsUnit (matrixD A_n B_n θ_n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_matrixD hA hB θ_n)

/-- Reverse-order inverse identity $\mathbf{D}_n^{-1} \mathbf{A}_n^{-1} = \mathbf{E}_n^{-1}$. -/
theorem inv_matrixD_mul_inv_eq_inv_matrixE (A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    (matrixD A_n B_n θ_n)⁻¹ * A_n⁻¹ = (matrixE A_n B_n θ_n)⁻¹ :=
  (Matrix.mul_inv_rev A_n (matrixD A_n B_n θ_n)).symm

/-- Factorization of `subproblemMatrixF1` through $\mathbf{D}_n$ and $\mathbf{E}_n =
\mathbf{A}_n \mathbf{D}_n$. -/
theorem matrixD_mul_one_add_inv_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ}
    (hA : A_n.PosDef) (hB : B_n.PosSemidef) (C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    matrixD A_n B_n θ_n *
        (1 + θ_n • ((matrixE A_n B_n θ_n)⁻¹ * C_n) +
          star θ_n • ((matrixE A_n B_n θ_n)⁻¹ * C_nᴴ)) =
      subproblemMatrixF1 A_n B_n C_n θ_n := by
  have hD : IsUnit (matrixD A_n B_n θ_n).det := isUnit_det_matrixD hA hB θ_n
  rw [← inv_matrixD_mul_inv_eq_inv_matrixE, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv_cancel_left _ _ hD, Matrix.mul_nonsing_inv_cancel_left _ _ hD,
    subproblemMatrixF1_eq_matrixD_add]

/-- Factorization of $\mathbf{A}_n + |\theta_n|^2 \mathbf{B}_n + \theta_n \mathbf{C}_n +
\theta_n^* \mathbf{C}_n^H$ through $\mathbf{E}_n = \mathbf{A}_n \mathbf{D}_n$. -/
theorem matrixE_mul_one_add_inv_matrixE {A_n B_n : Matrix (Fin N_b) (Fin N_b) ℂ}
    (hA : A_n.PosDef) (hB : B_n.PosSemidef) (C_n : Matrix (Fin N_b) (Fin N_b) ℂ) (θ_n : ℂ) :
    matrixE A_n B_n θ_n *
        (1 + θ_n • ((matrixE A_n B_n θ_n)⁻¹ * C_n) +
          star θ_n • ((matrixE A_n B_n θ_n)⁻¹ * C_nᴴ)) =
      A_n + ((‖θ_n‖ ^ 2 : ℝ) : ℂ) • B_n + θ_n • C_n + star θ_n • C_nᴴ := by
  nth_rw 1 [matrixE_def]
  rw [Matrix.mul_assoc, matrixD_mul_one_add_inv_matrixE hA hB C_n θ_n,
    mul_subproblemMatrixF1 (isUnit_det_of_posDef hA)]

/-- Log-determinant factorization of $f_1(\mathbf{\Theta}, P_a)$ into $\log_2 |\mathbf{D}_n|$ and
$\log_2 |\mathbf{I}_{N_b} + \theta_n \mathbf{E}_n^{-1}\mathbf{C}_n +
\theta_n^* \mathbf{E}_n^{-1}\mathbf{C}_n^H|$. -/
theorem subproblemRateF1_eq_logb_det_D_add (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let D_n := matrixD A_n B_n z
    let E_n := matrixE A_n B_n z
    subproblemRateF1 A_n B_n C_n z = Real.logb 2 D_n.det.re +
        Real.logb 2 (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det.re := by
  dsimp only; set A_n := matrixA Q ρ H_rb H_ar H_ab θ n; set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n; set D_n := matrixD A_n B_n z
  set E_n := matrixE A_n B_n z
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hB : B_n.PosSemidef := posSemidef_matrixB Q hρ H_rb H_ar n
  have hE_pos : 0 < E_n.det.re := re_det_matrixE_pos hA hB z
  have hD_pos : 0 < D_n.det.re := re_det_matrixD_pos hA hB z
  have hS_pos : 0 < (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re :=
    re_det_singleElementMatrix_pos Q hρ H_rb H_ar H_ab θ n z
  have hEmul : E_n.det * (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det =
      (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det := by
    rw [← Matrix.det_mul, matrixE_mul_one_add_inv_matrixE hA hB C_n z, singleElementMatrix_def]
  rw [det_isHermitian_eq_ofReal_re (isHermitian_matrixE hA hB z),
    det_isHermitian_eq_ofReal_re (isHermitian_singleElementMatrix Q ρ H_rb H_ar H_ab θ n z)]
    at hEmul
  have h2_det : (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det =
      (((singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re / E_n.det.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hE_pos.ne')
      (by simpa [mul_comm] using hEmul)
  have h2_re : (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det.re =
      (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det.re / E_n.det.re := by
    rw [h2_det, Complex.ofReal_re]
  have h2_pos : 0 < (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det.re := by
    rw [h2_re]; exact div_pos hS_pos hE_pos
  have hDmul : D_n.det * (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det =
      (subproblemMatrixF1 A_n B_n C_n z).det := by
    rw [← Matrix.det_mul, matrixD_mul_one_add_inv_matrixE hA hB C_n z]
  have hF1_re : (subproblemMatrixF1 A_n B_n C_n z).det.re =
      D_n.det.re * (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det.re := by
    have h := congrArg Complex.re hDmul.symm
    rw [det_matrixD_eq_ofReal_re hA hB z, h2_det, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← h2_re] at h; exact h
  rw [subproblemRateF1_eq_logb_subproblemMatrixF1, hF1_re, Real.logb_mul hD_pos.ne' h2_pos.ne']

/-! ### Section III-C2: Rank-1 Eigenvalue $\iota_n$ and $\log_2 |\mathbf{D}_n|$ -/

/-- Left-multiplying $\mathbf{B}_n$ by the inverse of an invertible matrix $\mathbf{A}_n$ preserves
its matrix rank: $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) = \mathrm{rank}(\mathbf{B}_n)$. -/
theorem rank_inv_A_mul_B_eq_rank_B {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : IsUnit A_n.det)
    (B_n : Matrix (Fin N_b) (Fin N_b) ℂ) : (A_n⁻¹ * B_n).rank = B_n.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det A_n⁻¹ B_n (Matrix.isUnit_nonsing_inv_det A_n hA)

/-- The rank-1 matrix $\mathbf{B}_n$ satisfies $\mathrm{rank}(\mathbf{B}_n) \le 1$. -/
theorem rank_matrixB_le_one (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (n : Fin N) : (matrixB Q ρ H_rb H_ar n).rank ≤ 1 := by
  rw [matrixB_eq_smul_outerProd]; exact rank_smul_outerProd_le_one _ _ _

/-- Rank-1 outer-product form of $\mathbf{A}_n^{-1}\mathbf{B}_n$. -/
theorem inv_mul_matrixB_eq_smul_outerProd (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (A_n : Matrix (Fin N_b) (Fin N_b) ℂ) (n : Fin N) :
    A_n⁻¹ * matrixB Q ρ H_rb H_ar n = ((matrixBCoeff Q ρ H_ar n : ℝ) : ℂ) •
        outerProd (A_n⁻¹ *ᵥ bobVec H_rb n) (bobVec H_rb n) := by
  rw [matrixB_eq_smul_outerProd, Matrix.mul_smul, mul_outerProd]

/-- For any matrix $\mathbf{A}_n$, $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) \le 1$. -/
theorem rank_inv_A_mul_matrixB_le_one (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (A_n : Matrix (Fin N_b) (Fin N_b) ℂ) (n : Fin N) :
    (A_n⁻¹ * matrixB Q ρ H_rb H_ar n).rank ≤ 1 := by
  rw [inv_mul_matrixB_eq_smul_outerProd]; exact rank_smul_outerProd_le_one _ _ _

/-- Whenever $\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) = 0$, the matrix vanishes identically
(and is in particular diagonalizable). -/
theorem inv_mul_matrixB_eq_zero_of_rank_zero (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (A_n : Matrix (Fin N_b) (Fin N_b) ℂ) (n : Fin N)
    (hrank : (A_n⁻¹ * matrixB Q ρ H_rb H_ar n).rank = 0) :
    A_n⁻¹ * matrixB Q ρ H_rb H_ar n = 0 :=
  eq_zero_of_rank_eq_zero hrank

/-- Counterexample showing that the strict rank inequality
$\mathrm{rank}(\mathbf{A}_n^{-1}\mathbf{B}_n) < \mathrm{rank}(\mathbf{B}_n)$ printed on line 319 is
never satisfied when $\mathbf{A}_n$ is invertible, since $\mathrm{rank}(\mathbf{A}_n^{-1}
\mathbf{B}_n) = \mathrm{rank}(\mathbf{B}_n)$. -/
theorem errata_line319_rank_lt_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧
      let ρ := transmitSNR P_a σ_b_sq
      let A_n := matrixA Q ρ H_rb H_ar H_ab (thetaCoeff Q β μ) n; let B_n := matrixB Q ρ H_rb H_ar n
      B_n.rank = 1 ∧ (A_n⁻¹ * B_n).rank = 1 ∧ ¬((A_n⁻¹ * B_n).rank < B_n.rank) := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H21 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1; let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{0}, 1, 1, H12, H21, H11, β0, μ0, 0,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one), ?_⟩
  dsimp only
  have hB : matrixB ({0} : Finset (Fin 2)) (transmitSNR 1 1) H12 H21 0 =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [matrixB_eq_smul_outerProd, matrixBCoeff_def, transmitSNR_def]
    ext i j; fin_cases i; fin_cases j; simp [bobVec_apply, aliceVec_apply, H12, H21]; norm_num
  have hB_rank : (matrixB ({0} : Finset (Fin 2)) (transmitSNR 1 1) H12 H21 0).rank = 1 := by
    rw [hB, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
      Matrix.rank_one, Fintype.card_fin]
  have hA_unit : IsUnit (matrixA ({0} : Finset (Fin 2)) (transmitSNR 1 1) H12 H21 H11
      (thetaCoeff {0} β0 μ0) 0).det :=
    isUnit_det_matrixA {0} (transmitSNR_nonneg zero_le_one zero_lt_one) H12 H21 H11 _ 0
  have hAB_rank : ((matrixA ({0} : Finset (Fin 2)) (transmitSNR 1 1) H12 H21 H11
      (thetaCoeff {0} β0 μ0) 0)⁻¹ *
      matrixB ({0} : Finset (Fin 2)) (transmitSNR 1 1) H12 H21 0).rank = 1 := by
    rw [rank_inv_A_mul_B_eq_rank_B hA_unit, hB_rank]
  exact ⟨hB_rank, hAB_rank, by rw [hAB_rank, hB_rank]; exact lt_irrefl 1⟩

/-- Nonnegative real eigenvalue $\iota_n = (\rho \|\mathbf{a}_n\|^2 + \mathbf{1}_{n \in
\mathbb{Q}}) \mathrm{Re}(\mathbf{b}_n^H \mathbf{A}_n^{-1} \mathbf{b}_n)$ of the rank-1 matrix
$\mathbf{A}_n^{-1}\mathbf{B}_n$. -/
noncomputable def eigenIota (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (A_n : Matrix (Fin N_b) (Fin N_b) ℂ) (n : Fin N) : ℝ :=
  matrixBCoeff Q ρ H_ar n * (star (bobVec H_rb n) ⬝ᵥ (A_n⁻¹ *ᵥ bobVec H_rb n)).re

theorem eigenIota_def (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (A_n : Matrix (Fin N_b) (Fin N_b) ℂ) (n : Fin N) :
    eigenIota Q ρ H_rb H_ar A_n n =
      matrixBCoeff Q ρ H_ar n * (star (bobVec H_rb n) ⬝ᵥ (A_n⁻¹ *ᵥ bobVec H_rb n)).re := rfl

/-- When $\rho \ge 0$ and $\mathbf{A}_n$ is positive definite, $\iota_n \ge 0$. -/
theorem eigenIota_nonneg (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef) (n : Fin N) :
    0 ≤ eigenIota Q ρ H_rb H_ar A_n n := by
  rw [eigenIota_def]
  exact mul_nonneg (matrixBCoeff_nonneg Q hρ H_ar n)
    (hA.inv.posSemidef.re_dotProduct_nonneg (bobVec H_rb n))

/-- Minimal-polynomial identity $(\mathbf{A}_n^{-1}\mathbf{B}_n)^2 =
\iota_n (\mathbf{A}_n^{-1}\mathbf{B}_n)$ for Hermitian $\mathbf{A}_n$. -/
theorem inv_mul_matrixB_sq (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.IsHermitian) (n : Fin N) :
    (A_n⁻¹ * matrixB Q ρ H_rb H_ar n) ^ 2 =
      (eigenIota Q ρ H_rb H_ar A_n n : ℂ) • (A_n⁻¹ * matrixB Q ρ H_rb H_ar n) := by
  rw [sq, inv_mul_matrixB_eq_smul_outerProd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    outerProd_mul_outerProd,
    star_dotProduct_mulVec_eq_ofReal_re (isHermitian_inv_of_isHermitian hA), eigenIota_def,
    smul_smul, smul_smul]
  congr 1; push_cast; ring

private theorem dotProduct_star_mulVec_adj {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℂ)
    (x : Fin s → ℂ) (y : Fin r → ℂ) : star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact diagonalizability $\mathbf{A}_n^{-1}\mathbf{B}_n = \mathbf{W}_n \mathrm{diag}(\iota_n,
0, \dots, 0) \mathbf{W}_n^{-1}$ for every receiver antenna count $N_b \ge 1$ whenever
$\mathbf{A}_n \succ \mathbf{0}$, covering both rank-1 and rank-0 cases
(Section III-C2, line 319). -/
theorem exists_evd_inv_mul_matrixB (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.PosDef) (n : Fin N) (hNb : 0 < N_b) :
    ∃ W : Matrix (Fin N_b) (Fin N_b) ℂ, IsUnit W ∧
      A_n⁻¹ * matrixB Q ρ H_rb H_ar n =
        W * Matrix.diagonal (fun i : Fin N_b ↦
          if i = ⟨0, hNb⟩ then (eigenIota Q ρ H_rb H_ar A_n n : ℂ) else 0) * W⁻¹ := by
  classical
  let U : Matrix (Fin N_b) (Fin N_b) ℂ := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have hU1 : U * star U = 1 := (Unitary.mem_iff.mp hA.isHermitian.eigenvectorUnitary.2).2
  have hU2 : star U * U = 1 := (Unitary.mem_iff.mp hA.isHermitian.eigenvectorUnitary.2).1
  have hspec := hA.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  have hAn_spec : A_n = U * Matrix.diagonal (fun i : Fin N_b ↦ (d i : ℂ)) * star U := hspec
  have hd_pos : ∀ i : Fin N_b, 0 < d i := hA.eigenvalues_pos
  have hsqrt_ne : ∀ i : Fin N_b, Real.sqrt (d i) ≠ 0 := fun i ↦
    (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hU_mul (a b : Fin N_b → ℂ) :
      (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) =
        U * Matrix.diagonal (fun i ↦ a i * b i) * star U := by
    calc (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U)
        = U * (Matrix.diagonal a * (star U * U) * Matrix.diagonal b) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ a i * b i) * star U := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  let s : Fin N_b → ℂ := fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)
  let t : Fin N_b → ℂ := fun i ↦ (Real.sqrt (d i) : ℂ)
  let S : Matrix (Fin N_b) (Fin N_b) ℂ := U * Matrix.diagonal s * star U
  let S_inv : Matrix (Fin N_b) (Fin N_b) ℂ := U * Matrix.diagonal t * star U
  have hS_mul1 : S * S_inv = 1 := by
    change (U * Matrix.diagonal s * star U) * (U * Matrix.diagonal t * star U) = 1
    rw [hU_mul, show Matrix.diagonal (fun i ↦ s i * t i) = 1 from by
      rw [← Matrix.diagonal_one]; exact congrArg Matrix.diagonal (funext fun i ↦ by
        simp only [s, t, ← Complex.ofReal_mul, inv_mul_cancel₀ (hsqrt_ne i),
          Complex.ofReal_one]), Matrix.mul_one, hU1]
  have hS_mul2 : S_inv * S = 1 := by
    change (U * Matrix.diagonal t * star U) * (U * Matrix.diagonal s * star U) = 1
    rw [hU_mul, show Matrix.diagonal (fun i ↦ t i * s i) = 1 from by
      rw [← Matrix.diagonal_one]; exact congrArg Matrix.diagonal (funext fun i ↦ by
        simp only [s, t, ← Complex.ofReal_mul, mul_inv_cancel₀ (hsqrt_ne i),
          Complex.ofReal_one]), Matrix.mul_one, hU1]
  have hS_unit : IsUnit S := ⟨⟨S, S_inv, hS_mul1, hS_mul2⟩, rfl⟩
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      show (star U)ᴴ = U from by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose],
      show Uᴴ = star U from rfl,
      show star s = s from funext fun i ↦ by simp [s, RCLike.star_def, Complex.conj_ofReal],
      Matrix.mul_assoc]
  have hSS_mul_A : (S * S) * A_n = 1 := by
    rw [show S = U * Matrix.diagonal s * star U from rfl, hAn_spec, hU_mul, hU_mul]
    have hdiag1 : Matrix.diagonal (fun i ↦ s i * s i * (d i : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ by
        simp only [s, ← Complex.ofReal_mul]
        rw [← mul_inv, Real.mul_self_sqrt (hd_pos i).le, inv_mul_cancel₀ (hd_pos i).ne',
          Complex.ofReal_one])
    rw [hdiag1, Matrix.mul_one, hU1]
  have hAinv_eq : A_n⁻¹ = S * S := Matrix.inv_eq_left_inv hSS_mul_A
  set b_n := bobVec H_rb n
  set α := matrixBCoeff Q ρ H_ar n
  set v : Fin N_b → ℂ := S *ᵥ b_n
  set ι := eigenIota Q ρ H_rb H_ar A_n n
  have hSB_S : S * matrixB Q ρ H_rb H_ar n * S = (α : ℂ) • outerProd v v := by
    rw [matrixB_eq_smul_outerProd, Matrix.mul_smul, Matrix.smul_mul, mul_outerProd]
    congr 1; nth_rw 2 [← hS_herm.eq]; exact outerProd_mul_conjTranspose_matrix v b_n S
  have hv_dot : star v ⬝ᵥ v = star b_n ⬝ᵥ (A_n⁻¹ *ᵥ b_n) := by
    calc star v ⬝ᵥ v
        = star b_n ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ b_n)) := dotProduct_star_mulVec_adj S b_n v
      _ = star b_n ⬝ᵥ (A_n⁻¹ *ᵥ b_n) := by
            rw [hS_herm.eq, Matrix.mulVec_mulVec, ← hAinv_eq]
  have hι_v : ι = α * (star v ⬝ᵥ v).re := by rw [hv_dot]; rfl
  by_cases hv : v = 0
  · have hAinv_b : A_n⁻¹ *ᵥ b_n = 0 := by
      rw [hAinv_eq, ← Matrix.mulVec_mulVec]; change S *ᵥ v = 0; rw [hv, Matrix.mulVec_zero]
    have hM0 : A_n⁻¹ * matrixB Q ρ H_rb H_ar n = 0 := by
      rw [inv_mul_matrixB_eq_smul_outerProd, hAinv_b]; ext i j; simp
    have hι0 : ι = 0 := by rw [hι_v, hv, dotProduct_zero, Complex.zero_re, mul_zero]
    refine ⟨1, isUnit_one, ?_⟩
    rw [hM0, hι0]; simp
  · set nv_sq : ℝ := ∑ i : Fin N_b, ‖v i‖ ^ 2
    have hnv_dot : star v ⬝ᵥ v = (nv_sq : ℂ) := by
      rw [dotProduct]; dsimp only [nv_sq]; rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hnv_pos : 0 < nv_sq := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j))
    have hι_eq : ι = α * nv_sq := by rw [hι_v, hnv_dot, Complex.ofReal_re]
    set r : ℝ := Real.sqrt nv_sq
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnv_pos
    have hrr : r * r = nv_sq := Real.mul_self_sqrt hnv_pos.le
    set u : Fin N_b → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have hsu : star u = ((r⁻¹ : ℝ) : ℂ) • star v := by ext i; simp [u]
      rw [hsu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnv_dot,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show r⁻¹ * (r⁻¹ * nv_sq) = 1 from by rw [← hrr]; field_simp [hr_pos.ne'],
        Complex.ofReal_one]
    have hSBS_u : S * matrixB Q ρ H_rb H_ar n * S = (ι : ℂ) • outerProd u u := by
      rw [hSB_S]
      have hou : outerProd u u = ((r⁻¹ * r⁻¹ : ℝ) : ℂ) • outerProd v v := by
        rw [outerProd_smul_left, outerProd_smul_right, smul_smul, RCLike.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [hou, smul_smul, ← Complex.ofReal_mul, hι_eq]
      congr 1; apply congrArg Complex.ofReal; rw [← hrr]; field_simp [hr_pos.ne']
    let i0 : Fin N_b := ⟨0, hNb⟩
    let e0 : Fin N_b → ℂ := Pi.single i0 1
    let φ : ℂ := if u i0 = 0 then 1 else -(u i0) / (‖u i0‖ : ℂ)
    have hφ_mul : φ * star φ = 1 := by
      by_cases hu0 : u i0 = 0
      · simp [φ, hu0]
      · simp only [φ, hu0, ↓reduceIte, RCLike.star_def, map_div₀, map_neg, Complex.conj_ofReal]
        calc (-(u i0) / (‖u i0‖ : ℂ)) * (-(star (u i0)) / (‖u i0‖ : ℂ))
            = (u i0 * star (u i0)) / ((‖u i0‖ : ℂ) ^ 2) := by ring
          _ = ((‖u i0‖ : ℂ) ^ 2) / ((‖u i0‖ : ℂ) ^ 2) := by rw [RCLike.star_def, Complex.mul_conj']
          _ = 1 := div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu0)))
    have hφ_star_u : star φ * u i0 = -((‖u i0‖ : ℝ) : ℂ) := by
      by_cases hu0 : u i0 = 0
      · simp [φ, hu0]
      · simp only [φ, hu0, ↓reduceIte, RCLike.star_def, map_div₀, map_neg, Complex.conj_ofReal]
        have hnz : (‖u i0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu0)
        calc (-(star (u i0)) / (‖u i0‖ : ℂ)) * u i0
            = -(u i0 * star (u i0)) / (‖u i0‖ : ℂ) := by ring
          _ = -((‖u i0‖ : ℂ) ^ 2) / (‖u i0‖ : ℂ) := by rw [RCLike.star_def, Complex.mul_conj']
          _ = -((‖u i0‖ : ℝ) : ℂ) := by field_simp [hnz]
    have hφ_u_star : φ * star (u i0) = -((‖u i0‖ : ℝ) : ℂ) := by
      simpa [RCLike.star_def, mul_comm, Complex.conj_ofReal] using congrArg star hφ_star_u
    let w : Fin N_b → ℂ := u - φ • e0
    let dw : ℝ := 2 + 2 * ‖u i0‖
    have hdw_pos : 0 < dw := by positivity
    have he0_l (f : Fin N_b → ℂ) : star e0 ⬝ᵥ f = f i0 :=
      (Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [e0, hj])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [e0])
    have he0_dot : star e0 ⬝ᵥ e0 = 1 := (he0_l e0).trans (by simp [e0])
    have he0_u : star e0 ⬝ᵥ u = u i0 := he0_l u
    have hu_e0 : star u ⬝ᵥ e0 = star (u i0) :=
      (Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [e0, hj])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [e0])
    have hw_dot : star w ⬝ᵥ w = (dw : ℂ) := by
      have hsw : star w = star u - star φ • star e0 := by ext i; simp [w]
      rw [hsw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu_norm, dotProduct_smul, hu_e0,
        smul_dotProduct, he0_u, smul_dotProduct, dotProduct_smul, he0_dot]
      simp only [smul_eq_mul, mul_one, mul_comm (star φ) φ, hφ_mul, hφ_u_star, hφ_star_u]
      dsimp only [dw]; push_cast; ring
    have hw_e0 : star w ⬝ᵥ (φ • e0) = -((dw / 2 : ℝ) : ℂ) := by
      have hsw : star w = star u - star φ • star e0 := by ext i; simp [w]
      rw [hsw, sub_dotProduct, dotProduct_smul, hu_e0, smul_dotProduct, dotProduct_smul, he0_dot]
      simp only [smul_eq_mul, mul_one, mul_comm (star φ) φ, hφ_mul, hφ_u_star]
      dsimp only [dw]; push_cast; ring
    let c : ℂ := ((2 / dw : ℝ) : ℂ)
    let H : Matrix (Fin N_b) (Fin N_b) ℂ := 1 - c • outerProd w w
    have hHH : H * H = 1 := by
      have hc_eq : c * c * (dw : ℂ) = 2 * c := by
        have hdw_c : (dw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdw_pos.ne'
        dsimp only [c]; push_cast; rw [mul_assoc, div_mul_cancel₀ _ hdw_c, mul_comm]
      have hPP : (c • outerProd w w) * (c • outerProd w w) = (2 * c) • outerProd w w := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, outerProd_mul_outerProd, hw_dot, smul_smul,
          hc_eq]
      dsimp only [H]; simp only [sub_mul, mul_sub, one_mul, mul_one]; rw [hPP, two_mul, add_smul]
      abel
    have hH_unit : IsUnit H := ⟨⟨H, H, hHH, hHH⟩, rfl⟩
    have hH_inv : H⁻¹ = H := Matrix.inv_eq_right_inv hHH
    have hH_herm : H.IsHermitian := by
      rw [Matrix.IsHermitian, show H = 1 - c • outerProd w w from rfl, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, conjTranspose_outerProd,
        show star c = c from by simp [c, RCLike.star_def, Complex.conj_ofReal]]
    have hHe0 : H *ᵥ (φ • e0) = u := by
      rw [show H = 1 - c • outerProd w w from rfl, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, outerProd_mulVec, hw_e0, smul_smul]
      have hcw : c * -((dw / 2 : ℝ) : ℂ) = -1 := by
        dsimp only [c]; rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
        have h1 : (2 / dw) * -(dw / 2) = -1 := by field_simp [hdw_pos.ne']
        rw [h1, Complex.ofReal_neg, Complex.ofReal_one]
      rw [hcw, neg_one_smul, sub_neg_eq_add]; ext i; simp [w]
    have hdiag : Matrix.diagonal (fun i : Fin N_b ↦ if i = i0 then (ι : ℂ) else 0) =
        (ι : ℂ) • outerProd (φ • e0) (φ • e0) := by
      have he : outerProd (φ • e0) (φ • e0) = outerProd e0 e0 := by
        rw [outerProd_smul_left, outerProd_smul_right, smul_smul, hφ_mul, one_smul]
      rw [he]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply, e0,
        Pi.single_apply]
      by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> simp [hi, hj, Ne.symm]
    have hHDH : H * Matrix.diagonal (fun i : Fin N_b ↦ if i = i0 then (ι : ℂ) else 0) * H⁻¹ =
        S * matrixB Q ρ H_rb H_ar n * S := by
      rw [hdiag, hH_inv, Matrix.mul_smul, Matrix.smul_mul, mul_outerProd, hHe0, ← hH_herm.eq,
        outerProd_mul_conjTranspose_matrix, hHe0, hSBS_u]
    refine ⟨S * H, hS_unit.mul hH_unit, ?_⟩
    calc A_n⁻¹ * matrixB Q ρ H_rb H_ar n
        = S * (S * matrixB Q ρ H_rb H_ar n) := by rw [hAinv_eq, Matrix.mul_assoc]
      _ = S * ((S * matrixB Q ρ H_rb H_ar n * S) * S⁻¹) := by
          rw [Matrix.mul_assoc (S * matrixB Q ρ H_rb H_ar n) S S⁻¹,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit), Matrix.mul_one]
      _ = S * ((H * Matrix.diagonal (fun i : Fin N_b ↦ if i = i0 then (ι : ℂ) else 0) * H⁻¹) *
            S⁻¹) := by rw [hHDH]
      _ = (S * H) * Matrix.diagonal (fun i : Fin N_b ↦ if i = i0 then (ι : ℂ) else 0) *
            (S * H)⁻¹ := by
          rw [Matrix.mul_inv_rev S H]; simp only [Matrix.mul_assoc]

/-- When $\mathbf{A}_n$ is Hermitian, the trace of $\mathbf{A}_n^{-1}\mathbf{B}_n$ equals
$\iota_n$. -/
theorem trace_inv_A_mul_matrixB_eq_eigenIota (Q : Finset (Fin N)) (ρ : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    {A_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hA : A_n.IsHermitian) (n : Fin N) :
    (A_n⁻¹ * matrixB Q ρ H_rb H_ar n).trace = (eigenIota Q ρ H_rb H_ar A_n n : ℂ) := by
  rw [inv_mul_matrixB_eq_smul_outerProd, Matrix.trace_smul, trace_outerProd,
    star_dotProduct_mulVec_eq_ofReal_re (isHermitian_inv_of_isHermitian hA), smul_eq_mul,
    ← Complex.ofReal_mul, eigenIota_def]

/-- Exact determinant formula $\det \mathbf{D}_n = 1 + |\theta_n|^2 \iota_n$ for any Hermitian
matrix $\mathbf{A}_n$. -/
theorem det_matrixD_eq (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) {A_n : Matrix (Fin N_b) (Fin N_b) ℂ}
    (hA : A_n.IsHermitian) (n : Fin N) (θ_n : ℂ) : (matrixD A_n (matrixB Q ρ H_rb H_ar n) θ_n).det =
      ((1 + ‖θ_n‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n : ℝ) : ℂ) := by
  rw [matrixD_def, inv_mul_matrixB_eq_smul_outerProd, smul_smul, det_one_add_smul_outerProd,
    star_dotProduct_mulVec_eq_ofReal_re (isHermitian_inv_of_isHermitian hA), eigenIota_def]
  push_cast; ring

/-- Real part of the determinant of $\mathbf{D}_n$:
$\mathrm{Re}\det \mathbf{D}_n = 1 + |\theta_n|^2 \iota_n$. -/
theorem re_det_matrixD_eq (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) {A_n : Matrix (Fin N_b) (Fin N_b) ℂ}
    (hA : A_n.IsHermitian) (n : Fin N) (θ_n : ℂ) :
    (matrixD A_n (matrixB Q ρ H_rb H_ar n) θ_n).det.re =
      1 + ‖θ_n‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n := by
  rw [det_matrixD_eq Q ρ H_rb H_ar hA n θ_n, Complex.ofReal_re]

/-- Exact log-determinant identity $\log_2 |\mathbf{D}_n| = \log_2(1 + |\theta_n|^2 \iota_n)$. -/
theorem logb_det_matrixD_eq (Q : Finset (Fin N)) (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) {A_n : Matrix (Fin N_b) (Fin N_b) ℂ}
    (hA : A_n.IsHermitian) (n : Fin N) (θ_n : ℂ) :
    Real.logb 2 (matrixD A_n (matrixB Q ρ H_rb H_ar n) θ_n).det.re =
      Real.logb 2 (1 + ‖θ_n‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n) := by
  rw [re_det_matrixD_eq Q ρ H_rb H_ar hA n θ_n]

/-! ### Section III-C2: Eigenvalue $\lambda_n$, Rank-2 Determinant, and Counterexamples -/

/-- Complex eigenvalue $\lambda_n = \mathbf{c}_n^H \mathbf{E}_n^{-1} \mathbf{b}_n$ of the rank-1
matrix $\mathbf{E}_n^{-1}\mathbf{C}_n = (\mathbf{E}_n^{-1}\mathbf{b}_n)\mathbf{c}_n^H$. -/
noncomputable def eigenLambda (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n c_n : Fin m → ℂ) : ℂ :=
  star c_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)

/-- Quadratic form $q_b = \mathrm{Re}(\mathbf{b}_n^H \mathbf{E}_n^{-1} \mathbf{b}_n)$. -/
noncomputable def quadB (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n : Fin m → ℂ) : ℝ :=
  (star b_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)).re

/-- Quadratic form $q_c = \mathrm{Re}(\mathbf{c}_n^H \mathbf{E}_n^{-1} \mathbf{c}_n)$. -/
noncomputable def quadC (E_n : Matrix (Fin m) (Fin m) ℂ) (c_n : Fin m → ℂ) : ℝ :=
  (star c_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n)).re

theorem eigenLambda_def (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n c_n : Fin m → ℂ) :
    eigenLambda E_n b_n c_n = star c_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n) := rfl

theorem quadB_def (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n : Fin m → ℂ) :
    quadB E_n b_n = (star b_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)).re := rfl

theorem quadC_def (E_n : Matrix (Fin m) (Fin m) ℂ) (c_n : Fin m → ℂ) :
    quadC E_n c_n = (star c_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n)).re := rfl

/-- When $\mathbf{E}_n$ is Hermitian, the quadratic form $q_b$ coerced to `ℂ` equals
$\mathbf{b}_n^H \mathbf{E}_n^{-1} \mathbf{b}_n$. -/
theorem ofReal_quadB_eq {E_n : Matrix (Fin m) (Fin m) ℂ} (hE : E_n.IsHermitian)
    (b_n : Fin m → ℂ) : (quadB E_n b_n : ℂ) = star b_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n) := by
  rw [quadB_def, ← star_dotProduct_mulVec_eq_ofReal_re (isHermitian_inv_of_isHermitian hE)]

/-- When $\mathbf{E}_n$ is Hermitian, the quadratic form $q_c$ coerced to `ℂ` equals
$\mathbf{c}_n^H \mathbf{E}_n^{-1} \mathbf{c}_n$. -/
theorem ofReal_quadC_eq {E_n : Matrix (Fin m) (Fin m) ℂ} (hE : E_n.IsHermitian)
    (c_n : Fin m → ℂ) : (quadC E_n c_n : ℂ) = star c_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n) := by
  rw [quadC_def, ← star_dotProduct_mulVec_eq_ofReal_re (isHermitian_inv_of_isHermitian hE)]

/-- The trace of $\mathbf{E}_n^{-1}(\mathbf{b}_n\mathbf{c}_n^H)$ equals $\lambda_n$. -/
theorem trace_inv_E_mul_outerProd_eq_eigenLambda (E_n : Matrix (Fin m) (Fin m) ℂ)
    (b_n c_n : Fin m → ℂ) : (E_n⁻¹ * outerProd b_n c_n).trace = eigenLambda E_n b_n c_n := by
  rw [mul_outerProd, trace_outerProd, eigenLambda_def]

/-- When $\mathbf{E}_n$ is positive definite, $q_b \ge 0$. -/
theorem quadB_nonneg {E_n : Matrix (Fin m) (Fin m) ℂ} (hE : E_n.PosDef) (b_n : Fin m → ℂ) :
    0 ≤ quadB E_n b_n := hE.inv.posSemidef.re_dotProduct_nonneg b_n

/-- When $\mathbf{E}_n$ is positive definite, $q_c \ge 0$. -/
theorem quadC_nonneg {E_n : Matrix (Fin m) (Fin m) ℂ} (hE : E_n.PosDef) (c_n : Fin m → ℂ) :
    0 ≤ quadC E_n c_n := hE.inv.posSemidef.re_dotProduct_nonneg c_n

/-- Cauchy-Schwarz inequality for $\lambda_n$: when $\mathbf{E}_n$ is positive definite,
$|\lambda_n|^2 \le q_b q_c$. -/
theorem normSq_eigenLambda_le_quadB_mul_quadC {E_n : Matrix (Fin m) (Fin m) ℂ} (hE : E_n.PosDef)
    (b_n c_n : Fin m → ℂ) : ‖eigenLambda E_n b_n c_n‖ ^ 2 ≤ quadB E_n b_n * quadC E_n c_n := by
  have hcs := hE.inv.star_dotProduct_mulVec_mul_le c_n b_n
  have hHerm : E_n⁻¹.IsHermitian := hE.inv.isHermitian
  have h1 : star (star c_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)) * (star c_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)) =
      ((‖eigenLambda E_n b_n c_n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← eigenLambda_def, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h2 : (star c_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n)) * (star b_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n)) =
      ((quadB E_n b_n * quadC E_n c_n : ℝ) : ℂ) := by
    rw [star_dotProduct_mulVec_eq_ofReal_re hHerm c_n,
      star_dotProduct_mulVec_eq_ofReal_re hHerm b_n, ← quadC_def, ← quadB_def,
      ← Complex.ofReal_mul, mul_comm (quadC E_n c_n)]
  rw [h1, h2] at hcs
  have hsub : 0 ≤ quadB E_n b_n * quadC E_n c_n - ‖eigenLambda E_n b_n c_n‖ ^ 2 :=
    (RCLike.nonneg_iff.mp (sub_nonneg.mpr hcs)).1
  linarith

private theorem re_star_mul_ofReal_mul_self (e0 : ℝ) (z : ℂ) :
    (star z * ((e0 : ℂ) * z)).re = e0 * ‖z‖ ^ 2 := by
  have h : star z * ((e0 : ℂ) * z) = (e0 : ℂ) * (star z * z) := by ring
  rw [h, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- For a single-antenna receiver ($m = 1$) and Hermitian $\mathbf{E}_n$,
$|\lambda_n|^2 = q_b q_c$. -/
theorem normSq_eigenLambda_fin_one {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.IsHermitian)
    (b_n c_n : Fin 1 → ℂ) : ‖eigenLambda E_n b_n c_n‖ ^ 2 = quadB E_n b_n * quadC E_n c_n := by
  have hHerm : E_n⁻¹.IsHermitian := isHermitian_inv_of_isHermitian hE
  set e0 : ℝ := (E_n⁻¹ 0 0).re
  have him : (E_n⁻¹ 0 0).im = 0 := by
    have h0 := congrArg (fun M ↦ (M 0 0).im) hHerm.eq
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h0; linarith
  have hE0 : E_n⁻¹ 0 0 = (e0 : ℂ) := Complex.ext rfl him
  have hL : eigenLambda E_n b_n c_n = star (c_n 0) * ((e0 : ℂ) * b_n 0) := by
    simp only [eigenLambda_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply]
    rw [hE0]
  have hB : quadB E_n b_n = e0 * ‖b_n 0‖ ^ 2 := by
    simp only [quadB_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply]
    rw [hE0, re_star_mul_ofReal_mul_self]
  have hC : quadC E_n c_n = e0 * ‖c_n 0‖ ^ 2 := by
    simp only [quadC_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply]
    rw [hE0, re_star_mul_ofReal_mul_self]
  rw [hL, hB, hC, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc (‖c_n 0‖ * (|e0| * ‖b_n 0‖)) ^ 2 = |e0| ^ 2 * (‖b_n 0‖ ^ 2 * ‖c_n 0‖ ^ 2) := by ring
    _ = e0 * ‖b_n 0‖ ^ 2 * (e0 * ‖c_n 0‖ ^ 2) := by rw [sq_abs]; ring

/-- Exact real scalar formula $1 + |\theta_n|^2(|\lambda_n|^2 - q_b q_c) +
2\,\mathrm{Re}(\theta_n \lambda_n)$ for
$\det(\mathbf{I}_{m} + \theta_n \mathbf{E}_n^{-1}\mathbf{C}_n +
\theta_n^* \mathbf{E}_n^{-1}\mathbf{C}_n^H)$. -/
noncomputable def exactSecondDet (E_n : Matrix (Fin m) (Fin m) ℂ)
    (b_n c_n : Fin m → ℂ) (θ_n : ℂ) : ℝ :=
  1 + ‖θ_n‖ ^ 2 * (‖eigenLambda E_n b_n c_n‖ ^ 2 - quadB E_n b_n * quadC E_n c_n) +
    2 * (θ_n * eigenLambda E_n b_n c_n).re

/-- Printed real scalar formula $1 + |\theta_n|^2 |\lambda_n|^2 +
2\,\mathrm{Re}(\theta_n \lambda_n) - |\lambda_n|^2$ (with $v_n' v_n = 1$) in the source paper. -/
noncomputable def printedSecondDet (E_n : Matrix (Fin m) (Fin m) ℂ)
    (b_n c_n : Fin m → ℂ) (θ_n : ℂ) : ℝ := 1 + ‖θ_n‖ ^ 2 * ‖eigenLambda E_n b_n c_n‖ ^ 2 +
    2 * (θ_n * eigenLambda E_n b_n c_n).re - ‖eigenLambda E_n b_n c_n‖ ^ 2

theorem exactSecondDet_def (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n c_n : Fin m → ℂ) (θ_n : ℂ) :
    exactSecondDet E_n b_n c_n θ_n =
      1 + ‖θ_n‖ ^ 2 * (‖eigenLambda E_n b_n c_n‖ ^ 2 - quadB E_n b_n * quadC E_n c_n) +
        2 * (θ_n * eigenLambda E_n b_n c_n).re := rfl

theorem printedSecondDet_def (E_n : Matrix (Fin m) (Fin m) ℂ) (b_n c_n : Fin m → ℂ) (θ_n : ℂ) :
    printedSecondDet E_n b_n c_n θ_n = 1 + ‖θ_n‖ ^ 2 * ‖eigenLambda E_n b_n c_n‖ ^ 2 +
        2 * (θ_n * eigenLambda E_n b_n c_n).re - ‖eigenLambda E_n b_n c_n‖ ^ 2 := rfl

/-- Exact rank-2 determinant identity for
$\mathbf{I}_m + \theta_n \mathbf{E}_n^{-1}(\mathbf{b}_n\mathbf{c}_n^H) +
\theta_n^* \mathbf{E}_n^{-1}(\mathbf{b}_n\mathbf{c}_n^H)^H$ when $\mathbf{E}_n$ is Hermitian. -/
theorem det_one_add_theta_inv_E_mul_outerProd {E_n : Matrix (Fin m) (Fin m) ℂ}
    (hE : E_n.IsHermitian) (b_n c_n : Fin m → ℂ) (θ_n : ℂ) :
    (1 + θ_n • (E_n⁻¹ * outerProd b_n c_n) +
      star θ_n • (E_n⁻¹ * (outerProd b_n c_n)ᴴ)).det =
        (exactSecondDet E_n b_n c_n θ_n : ℂ) := by
  have hHerm : E_n⁻¹.IsHermitian := isHermitian_inv_of_isHermitian hE
  rw [conjTranspose_outerProd, mul_outerProd, mul_outerProd, det_one_add_two_smul_outerProd]
  have h1 : star c_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n) = eigenLambda E_n b_n c_n := rfl
  have h2 : star b_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n) = star (eigenLambda E_n b_n c_n) := by
    rw [eigenLambda_def, ← hHerm.star_dotProduct_mulVec_comm c_n b_n]
  have h3 : star c_n ⬝ᵥ (E_n⁻¹ *ᵥ c_n) = (quadC E_n c_n : ℂ) :=
    star_dotProduct_mulVec_eq_ofReal_re hHerm c_n
  have h4 : star b_n ⬝ᵥ (E_n⁻¹ *ᵥ b_n) = (quadB E_n b_n : ℂ) :=
    star_dotProduct_mulVec_eq_ofReal_re hHerm b_n
  rw [h1, h2, h3, h4]
  set w : ℂ := θ_n * eigenLambda E_n b_n c_n
  have hw_star : star θ_n * star (eigenLambda E_n b_n c_n) = star w := by simp [w]
  have hw_add : w + star w = ((2 * w.re : ℝ) : ℂ) := by rw [RCLike.star_def, Complex.add_conj]
  have hw_mul : w * star w = ((‖θ_n‖ ^ 2 * ‖eigenLambda E_n b_n c_n‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_mul, mul_pow,
      Complex.ofReal_mul]
  have hθ_mul : θ_n * star θ_n = ((‖θ_n‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  calc (1 + w) * (1 + star θ_n * star (eigenLambda E_n b_n c_n)) -
        θ_n * star θ_n * (quadC E_n c_n : ℂ) * (quadB E_n b_n : ℂ)
      = 1 + (w + star w) + w * star w -
          (θ_n * star θ_n) * (quadC E_n c_n : ℂ) * (quadB E_n b_n : ℂ) := by rw [hw_star]; ring
    _ = (exactSecondDet E_n b_n c_n θ_n : ℂ) := by
        rw [hw_add, hw_mul, hθ_mul, exactSecondDet_def]; push_cast; ring

/-- Exact rank-2 determinant identity for $\mathbf{I}_{N_b} + \theta_n \mathbf{E}_n^{-1}\mathbf{C}_n
+ \theta_n^* \mathbf{E}_n^{-1}\mathbf{C}_n^H$. -/
theorem det_one_add_theta_inv_E_mul_matrixC (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) {E_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hE : E_n.IsHermitian)
    (n : Fin N) (z : ℂ) :
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det = (exactSecondDet E_n b_n c_n z : ℂ) := by
  dsimp only; rw [matrixC_eq_outerProd]; exact det_one_add_theta_inv_E_mul_outerProd hE _ _ z

/-- Real-part rank-2 determinant identity for $\mathbf{I}_{N_b} +
\theta_n \mathbf{E}_n^{-1}\mathbf{C}_n + \theta_n^* \mathbf{E}_n^{-1}\mathbf{C}_n^H$. -/
theorem re_det_one_add_theta_inv_E_mul_matrixC (ρ : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (θ : Fin N → ℂ) {E_n : Matrix (Fin N_b) (Fin N_b) ℂ} (hE : E_n.IsHermitian)
    (n : Fin N) (z : ℂ) :
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let b_n := bobVec H_rb n
    let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det.re = exactSecondDet E_n b_n c_n z := by
  dsimp only; rw [det_one_add_theta_inv_E_mul_matrixC ρ H_rb H_ar H_ab θ hE n z, Complex.ofReal_re]

/-- Strict positivity of `exactSecondDet` for all $z \in \mathbb{C}$ when $\rho \ge 0$ and
$\mathbf{E}_n = \mathbf{A}_n \mathbf{D}_n$. -/
theorem exactSecondDet_pos (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let E_n := matrixE A_n B_n z
    0 < exactSecondDet E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n) z := by
  dsimp only; set A_n := matrixA Q ρ H_rb H_ar H_ab θ n; set B_n := matrixB Q ρ H_rb H_ar n
  set C_n := matrixC ρ H_rb H_ar H_ab θ n; set E_n := matrixE A_n B_n z
  have hA : A_n.PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hB : B_n.PosSemidef := posSemidef_matrixB Q hρ H_rb H_ar n
  have hE : E_n.IsHermitian := isHermitian_matrixE hA hB z
  have hEmul : E_n.det * (1 + z • (E_n⁻¹ * C_n) + star z • (E_n⁻¹ * C_nᴴ)).det =
      (singleElementMatrix Q ρ H_rb H_ar H_ab θ n z).det := by
    rw [← Matrix.det_mul, matrixE_mul_one_add_inv_matrixE hA hB C_n z, singleElementMatrix_def]
  rw [det_isHermitian_eq_ofReal_re hE,
    det_one_add_theta_inv_E_mul_matrixC ρ H_rb H_ar H_ab θ hE n z,
    det_isHermitian_eq_ofReal_re (isHermitian_singleElementMatrix Q ρ H_rb H_ar H_ab θ n z),
    ← Complex.ofReal_mul] at hEmul
  have hre := Complex.ofReal_injective hEmul
  exact pos_of_mul_pos_right (hre.symm ▸ re_det_singleElementMatrix_pos Q hρ H_rb H_ar H_ab θ n z)
    (re_det_matrixE_pos hA hB z).le

/-- Exact closed-form expression for the single-element objective $f_1(z)$:
$f_1(z) = \log_2(1 + |z|^2 \iota_n) +
\log_2(1 + |z|^2(|\lambda_n|^2 - q_b q_c) + 2\,\mathrm{Re}(z \lambda_n))$. -/
theorem subproblemRateF1_eq_exact_closedForm (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n z
    let b_n := bobVec H_rb n; let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    subproblemRateF1 A_n B_n C_n z = Real.logb 2 (1 + ‖z‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n) +
        Real.logb 2 (exactSecondDet E_n b_n c_n z) := by
  dsimp only
  have hA : (matrixA Q ρ H_rb H_ar H_ab θ n).PosDef := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hB : (matrixB Q ρ H_rb H_ar n).PosSemidef := posSemidef_matrixB Q hρ H_rb H_ar n
  rw [subproblemRateF1_eq_logb_det_D_add Q hρ H_rb H_ar H_ab θ n z,
    logb_det_matrixD_eq Q ρ H_rb H_ar hA.isHermitian n z,
    re_det_one_add_theta_inv_E_mul_matrixC ρ H_rb H_ar H_ab θ (isHermitian_matrixE hA hB z) n z]

/-- For a single-antenna receiver ($m = 1$) and Hermitian $\mathbf{E}_n$, `exactSecondDet`
simplifies to $1 + 2\,\mathrm{Re}(\theta_n \lambda_n)$. -/
theorem exactSecondDet_fin_one {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.IsHermitian)
    (b_n c_n : Fin 1 → ℂ) (θ_n : ℂ) :
    exactSecondDet E_n b_n c_n θ_n = 1 + 2 * (θ_n * eigenLambda E_n b_n c_n).re := by
  rw [exactSecondDet_def, normSq_eigenLambda_fin_one hE b_n c_n, sub_self, mul_zero, add_zero]

/-- Single-antenna legitimate receiver ($N_b = 1$) closed-form expression for $f_1(z)$:
$f_1(z) = \log_2(1 + |z|^2 \iota_n) + \log_2(1 + 2\,\mathrm{Re}(z \lambda_n))$. -/
theorem subproblemRateF1_fin_one (Q : Finset (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_rb : Matrix (Fin 1) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin 1) (Fin N_a) ℂ) (θ : Fin N → ℂ) (n : Fin N) (z : ℂ) :
    let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
    let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n z
    let b_n := bobVec H_rb n; let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
    subproblemRateF1 A_n B_n C_n z = Real.logb 2 (1 + ‖z‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n) +
        Real.logb 2 (1 + 2 * (z * eigenLambda E_n b_n c_n).re) := by
  dsimp only
  have hA := posDef_matrixA Q hρ H_rb H_ar H_ab θ n
  have hB := posSemidef_matrixB Q hρ H_rb H_ar n
  rw [subproblemRateF1_eq_exact_closedForm Q hρ H_rb H_ar H_ab θ n z,
    exactSecondDet_fin_one (isHermitian_matrixE hA hB z)]

/-- When $m = 1$ ($N_b = 1$) and $\|\theta_n\| = 1$ (passive reflecting element), the printed
second determinant formula coincides with `exactSecondDet`. -/
theorem printedSecondDet_eq_exactSecondDet_of_norm_eq_one_fin_one
    {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.IsHermitian) (b_n c_n : Fin 1 → ℂ)
    {θ_n : ℂ} (hθ : ‖θ_n‖ = 1) :
    printedSecondDet E_n b_n c_n θ_n = exactSecondDet E_n b_n c_n θ_n := by
  rw [printedSecondDet_def, exactSecondDet_fin_one hE, hθ]; ring

/-- Difference between `printedSecondDet` and `exactSecondDet`. -/
theorem printedSecondDet_sub_exactSecondDet (E_n : Matrix (Fin m) (Fin m) ℂ)
    (b_n c_n : Fin m → ℂ) (θ_n : ℂ) :
    printedSecondDet E_n b_n c_n θ_n - exactSecondDet E_n b_n c_n θ_n =
      (‖θ_n‖ ^ 2 - 1) * ‖eigenLambda E_n b_n c_n‖ ^ 2 +
        ‖θ_n‖ ^ 2 * (quadB E_n b_n * quadC E_n c_n - ‖eigenLambda E_n b_n c_n‖ ^ 2) := by
  rw [printedSecondDet_def, exactSecondDet_def]; ring

/-- At $N_b = 1$, `printedSecondDet` minus `exactSecondDet` equals
$(|\theta_n|^2 - 1)|\lambda_n|^2$. -/
theorem printedSecondDet_sub_exactSecondDet_fin_one
    {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.IsHermitian) (b_n c_n : Fin 1 → ℂ) (θ_n : ℂ) :
    printedSecondDet E_n b_n c_n θ_n - exactSecondDet E_n b_n c_n θ_n =
      (‖θ_n‖ ^ 2 - 1) * ‖eigenLambda E_n b_n c_n‖ ^ 2 := by
  rw [printedSecondDet_def, exactSecondDet_fin_one hE]; ring

/-- Counterexample showing that for an active element $n \in \mathbb{Q}$ with $|\theta_n| \neq 1$,
even when $N_b = 1$, the printed second determinant formula in Eq. (23) differs from the actual
determinant and from $f_1(\theta_n)$ because $-v_n' v_n |\lambda_n|^2$ omits the $|\theta_n|^2$
factor. -/
theorem errata_eq23_active_norm_ne_one_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 1) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧ n ∈ Q ∧
      let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
      let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
      let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n (θ n)
      let b_n := bobVec H_rb n; let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
      (1 + θ n • (E_n⁻¹ * C_n) + star (θ n) • (E_n⁻¹ * C_nᴴ)).det.re ≠
        printedSecondDet E_n b_n c_n (θ n) ∧
      subproblemRateF1 A_n B_n C_n (θ n) ≠
        Real.logb 2 (1 + ‖θ n‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n) +
          Real.logb 2 (printedSecondDet E_n b_n c_n (θ n)) := by
  let H12 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H21 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let β0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 else 1; let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  have hβ_unit : HasUnitPassiveModulus ({0} : Finset (Fin 2)) β0 := by
    intro i hi; have hi0 : i ≠ 0 := by simpa using hi
    simp [β0, hi0]
  refine ⟨{0}, 1, 1, H12, H21, H11, β0, μ0, 0,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hβ_unit, Finset.mem_singleton_self 0, ?_⟩
  dsimp only; set ρ := transmitSNR 1 1; set θ := thetaCoeff ({0} : Finset (Fin 2)) β0 μ0
  set A_n := matrixA ({0} : Finset (Fin 2)) ρ H12 H21 H11 θ 0
  set B_n := matrixB ({0} : Finset (Fin 2)) ρ H12 H21 0; set C_n := matrixC ρ H12 H21 H11 θ 0
  set E_n := matrixE A_n B_n (θ 0); set b_n := bobVec H12 0; set c_n := matrixCVec ρ H12 H21 H11 θ 0
  have hρ : 0 ≤ ρ := transmitSNR_nonneg zero_le_one zero_lt_one
  have hA : A_n.PosDef := posDef_matrixA ({0} : Finset (Fin 2)) hρ H12 H21 H11 θ 0
  have hB : B_n.PosSemidef := posSemidef_matrixB ({0} : Finset (Fin 2)) hρ H12 H21 0
  have hE_herm : E_n.IsHermitian := isHermitian_matrixE hA hB (θ 0)
  have hθ0 : θ 0 = 2 := by simp [θ, β0, μ0]
  have hEn : E_n = Matrix.of fun _ _ ↦ 13 := by
    change matrixE A_n B_n (θ 0) = _; rw [matrixE_eq_add (isUnit_det_of_posDef hA)]
    change matrixA ({0} : Finset (Fin 2)) ρ H12 H21 H11 θ 0 +
      ((‖θ 0‖ ^ 2 : ℝ) : ℂ) • matrixB ({0} : Finset (Fin 2)) ρ H12 H21 0 = _
    rw [matrixA_def, matrixB_def, remChannel_def]; ext i j; fin_cases i; fin_cases j
    simp [θ, ρ, transmitSNR_def, bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0,
      Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; norm_num
  have hEn_inv : E_n⁻¹ 0 0 = (13 : ℂ)⁻¹ := by
    rw [hEn, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Matrix.of_apply,
      Ring.inverse_eq_inv]
  have hlambda : eigenLambda E_n b_n c_n = 2 / 13 := by
    simp only [eigenLambda_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply,
      hEn_inv, b_n, c_n, matrixCVec_def, remChannel_def, ρ, transmitSNR_def]
    simp [θ, bobVec_apply, aliceVec_apply, H12, H21, H11, β0, μ0, Matrix.mulVec, dotProduct]; ring
  have hlambda_pos : 0 < ‖eigenLambda E_n b_n c_n‖ ^ 2 := by rw [hlambda]; norm_num
  have hdiff : 0 < printedSecondDet E_n b_n c_n (θ 0) - exactSecondDet E_n b_n c_n (θ 0) := by
    rw [printedSecondDet_sub_exactSecondDet_fin_one hE_herm, hθ0]
    have hnorm2 : ‖(2 : ℂ)‖ ^ 2 - 1 = 3 := by norm_num
    rw [hnorm2]; linarith
  have hne : exactSecondDet E_n b_n c_n (θ 0) ≠ printedSecondDet E_n b_n c_n (θ 0) := by linarith
  have hexact_pos : 0 < exactSecondDet E_n b_n c_n (θ 0) :=
    exactSecondDet_pos {0} hρ H12 H21 H11 θ 0 (θ 0)
  have hprint_pos : 0 < printedSecondDet E_n b_n c_n (θ 0) := by linarith
  refine ⟨?_, ?_⟩
  · rw [re_det_one_add_theta_inv_E_mul_matrixC ρ H12 H21 H11 θ hE_herm 0 (θ 0)]; exact hne
  · rw [subproblemRateF1_eq_exact_closedForm {0} hρ H12 H21 H11 θ 0 (θ 0)]
    intro hlog_eq; have hlog := add_left_cancel hlog_eq
    exact hne ((Real.strictMonoOn_logb one_lt_two).injOn hexact_pos hprint_pos hlog)

/-- Counterexample showing that for a multi-antenna receiver ($N_b = 2$), even for a passive
element $n \notin \mathbb{Q}$ ($|\theta_n| = 1$) with $\lambda_n \neq 0$ and genuinely
diagonalizable $\mathbf{E}_n^{-1}\mathbf{C}_n = \mathbf{T}_n \mathrm{diag}(\lambda_n, 0)
\mathbf{T}_n^{-1}$, the printed second determinant formula in Eq. (23) differs from the actual
determinant and from $f_1(\theta_n)$ whenever $|\lambda_n|^2 < q_b q_c$. -/
theorem errata_eq23_multi_antenna_passive_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin 2) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 1) ℂ) (H_ab : Matrix (Fin 2) (Fin 1) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ HasUnitPassiveModulus Q β ∧ n ∉ Q ∧
      let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
      let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
      let C_n := matrixC ρ H_rb H_ar H_ab θ n; let E_n := matrixE A_n B_n (θ n)
      let b_n := bobVec H_rb n; let c_n := matrixCVec ρ H_rb H_ar H_ab θ n
      ‖θ n‖ = 1 ∧ eigenLambda E_n b_n c_n ≠ 0 ∧
      (∃ T_n : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T_n ∧ E_n⁻¹ * C_n = T_n *
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then eigenLambda E_n b_n c_n else 0) *
          T_n⁻¹) ∧
      ‖eigenLambda E_n b_n c_n‖ ^ 2 < quadB E_n b_n * quadC E_n c_n ∧
      (1 + θ n • (E_n⁻¹ * C_n) + star (θ n) • (E_n⁻¹ * C_nᴴ)).det.re ≠
        printedSecondDet E_n b_n c_n (θ n) ∧
      subproblemRateF1 A_n B_n C_n (θ n) ≠
        Real.logb 2 (1 + ‖θ n‖ ^ 2 * eigenIota Q ρ H_rb H_ar A_n n) +
          Real.logb 2 (printedSecondDet E_n b_n c_n (θ n)) := by
  let H_rb : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 1
  let H_ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H_ab : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let β0 : Fin 2 → ℂ := fun _ ↦ 1; let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨{0}, 1, 1, H_rb, H_ar, H_ab, β0, μ0, 1,
    by simp [activeCount_def], by simp [activeCount_def], zero_lt_one, zero_lt_one,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one), by decide, ?_⟩
  dsimp only; set ρ := transmitSNR 1 1; set θ := thetaCoeff ({0} : Finset (Fin 2)) β0 μ0
  set A_n := matrixA ({0} : Finset (Fin 2)) ρ H_rb H_ar H_ab θ 1
  set B_n := matrixB ({0} : Finset (Fin 2)) ρ H_rb H_ar 1; set C_n := matrixC ρ H_rb H_ar H_ab θ 1
  set E_n := matrixE A_n B_n (θ 1); set b_n := bobVec H_rb 1
  set c_n := matrixCVec ρ H_rb H_ar H_ab θ 1
  have hρ : 0 ≤ ρ := transmitSNR_nonneg zero_le_one zero_lt_one
  have hA : A_n.PosDef := posDef_matrixA ({0} : Finset (Fin 2)) hρ H_rb H_ar H_ab θ 1
  have hB : B_n.PosSemidef := posSemidef_matrixB ({0} : Finset (Fin 2)) hρ H_rb H_ar 1
  have hE_herm : E_n.IsHermitian := isHermitian_matrixE hA hB (θ 1)
  have hθ1 : θ 1 = 1 := by simp [θ, μ0]
  have hnorm1 : ‖θ 1‖ = 1 := by rw [hθ1, norm_one]
  have hEn : E_n = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℂ) else 3) := by
    change matrixE A_n B_n (θ 1) = _; rw [matrixE_eq_add (isUnit_det_of_posDef hA), hθ1]
    change matrixA ({0} : Finset (Fin 2)) ρ H_rb H_ar H_ab θ 1 +
      ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ) • matrixB ({0} : Finset (Fin 2)) ρ H_rb H_ar 1 = _
    rw [matrixA_def, matrixB_def, remChannel_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [θ, ρ, transmitSNR_def, bobVec_apply, aliceVec_apply, H_rb, H_ar, H_ab, β0, μ0,
        Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two] <;> norm_num
  have hEn_inv : E_n⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℂ)⁻¹ else 3⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [hEn, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hb : b_n = fun _ ↦ 1 := by ext i; fin_cases i <;> simp [b_n, bobVec_apply, H_rb]
  have hc : c_n = fun i ↦ if i = 0 then 1 else 0 := by
    ext i; fin_cases i <;>
      simp [c_n, matrixCVec_def, remChannel_def, ρ, transmitSNR_def, θ, bobVec_apply,
        aliceVec_apply, H_rb, H_ar, H_ab, β0, μ0, Matrix.mulVec, dotProduct]
  have hlambda : eigenLambda E_n b_n c_n = 1 / 4 := by
    simp [eigenLambda_def, hEn_inv, hb, hc, Matrix.mulVec_diagonal, dotProduct]
  have hlam_ne : eigenLambda E_n b_n c_n ≠ 0 := by rw [hlambda]; norm_num
  let T_n : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 0) else (if j = 0 then 4 else 1)
  let T_inv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3⁻¹ else 0) else (if j = 0 then -4 / 3 else 1)
  have hT_mul : T_n * T_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T_n, T_inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hT_mul2 : T_inv * T_n = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T_n, T_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_unit : IsUnit T_n := ⟨⟨T_n, T_inv, hT_mul, hT_mul2⟩, rfl⟩
  have hT_inv_eq : T_n⁻¹ = T_inv := Matrix.inv_eq_right_inv hT_mul
  have hevd : E_n⁻¹ * C_n = T_n * Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then eigenLambda E_n b_n c_n else 0) * T_n⁻¹ := by
    have hC : C_n = outerProd b_n c_n := by simp [C_n, c_n, b_n, matrixC_eq_outerProd]
    rw [hC, hT_inv_eq, hlambda]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hEn_inv, hb, hc, T_n, T_inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hqb : quadB E_n b_n = 7 / 12 := by
    simp [quadB_def, hEn_inv, hb, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    norm_num
  have hqc : quadC E_n c_n = 1 / 4 := by
    simp [quadC_def, hEn_inv, hc, Matrix.mulVec_diagonal, dotProduct]
  have hstrict : ‖eigenLambda E_n b_n c_n‖ ^ 2 < quadB E_n b_n * quadC E_n c_n := by
    rw [hlambda, hqb, hqc]; norm_num
  have hexact : exactSecondDet E_n b_n c_n (θ 1) = 17 / 12 := by
    rw [exactSecondDet_def, hθ1, hlambda, hqb, hqc]; norm_num
  have hprint : printedSecondDet E_n b_n c_n (θ 1) = 3 / 2 := by
    rw [printedSecondDet_def, hθ1, hlambda]; norm_num
  refine ⟨hnorm1, hlam_ne, ⟨T_n, hT_unit, hevd⟩, hstrict, ?_, ?_⟩
  · rw [re_det_one_add_theta_inv_E_mul_matrixC ρ H_rb H_ar H_ab θ hE_herm 1 (θ 1), hexact, hprint]
    norm_num
  · rw [subproblemRateF1_eq_exact_closedForm {0} hρ H_rb H_ar H_ab θ 1 (θ 1), hexact, hprint]
    intro hlog_eq; have hlog := add_left_cancel hlog_eq
    exact ((Real.strictMonoOn_logb one_lt_two) (by norm_num) (by norm_num)
      (by norm_num : (17 / 12 : ℝ) < 3 / 2)).ne hlog

end Papers.arxiv_2203_12223
