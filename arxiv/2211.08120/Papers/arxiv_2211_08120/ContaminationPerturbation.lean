module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TraceRatioPerturbation
public import Mathlib.Topology.Order.LeftRightNhds
public import Papers.arxiv_2211_08120.ScatterMatrices
public import Papers.arxiv_2211_08120.SingleClassContamination

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perturbation Analysis of Trace Ratio under Single-Class Contamination

This module formalizes Section 3.2 (`subsec:Perturbation`) of `arXiv:2211.08120v2` under standard
Lean axioms inside `namespace Papers.«arxiv-2211.08120»`:

1. **General trace-ratio perturbation theorem and spectral bounds**: paper-level statements of
   Zhang–Yang's asymptotic perturbation theorem for symmetric $\mathbf{B}$ (with
   $|\rho(\mathbf{V}_{\mathrm{TR}})|$) and positive-semidefinite $\mathbf{B}$ (with
   $\rho(\mathbf{V}_{\mathrm{TR}})$), the global projector-difference bound $\le 1$, spectral
   norm and condition-number inequalities for SPD $\mathbf{W}$, and a $2 \times 2$ counterexample
   showing that omitting the absolute value around $\rho(\mathbf{V}_{\mathrm{TR}})$ fails when
   $\mathbf{B}$ is only symmetric.
2. **Single-class contamination spectral norm bounds**: exact spectral norms of rank-1 outer
   products, exact and asymptotic $o(\varepsilon)$ bounds for $\|\Delta \mathbf{B}\|$,
   $\|\Delta \mathbf{W}\|$, and $\|[\Delta \mathbf{B}, \Delta \mathbf{W}]\|$ when a single class
   is contaminated with unchanged covariance (${}^c\boldsymbol{\Sigma}_{j_0} =
   \boldsymbol{\Sigma}_{j_0}$), and little-$o$ stability under $\eta = C \varepsilon$.
3. **Repaired asymptotic upper bounds and counterexamples**: the repaired $o(\varepsilon)$
   perturbation bounds (both via $\tau$ and via the condition number
   $\lambda_1(\mathbf{W}) / \lambda_p(\mathbf{W})$) together with counterexamples disproving
   the extra class-probability factor $p_1$ in the source's $\|\Delta\mathbf{W}\|$ bound and
   asymptotic subspace upper limit.

## Main declarations

* `spectralNorm_orthonormalProjMat_sub_le_one`, `spectralNorm_eq_eigenvalues₀_zero_of_posDef`,
  `mul_eigenvalues₀_last_le_sum_bottom`, `div_sum_bottom_mul_spectralNorm_le_cond`,
  `thm_pert_symm`, `thm_pert_posSemidef`, `errata_thm_pert_indefinite_B_counterexample`.
* `spectralNorm_vecMulVec_eq`, `spectralNorm_vecMulVec_self`,
  `spectralNorm_vecMulVec_add_symm_le`, `isLittleO_comp_const_mul`,
  `contamWithinCov_sub_singleClass_eq_smul`, `spectralNorm_contamWithinCov_sub_singleClass`,
  `spectralNorm_contamWithinCov_sub_singleClass_le`,
  `spectralNorm_contamBetweenCov_sub_singleClass_le`,
  `spectralNorm_contamBetweenCov_sub_singleClass_isLittleO`,
  `spectralNorm_fromCols_singleClass_isLittleO`.
* `singleClass_traceRatio_perturbation_tau_isLittleO`,
  `singleClass_traceRatio_perturbation_cond_isLittleO`,
  `errata_singleClass_deltaW_norm_counterexample`, `errata_upperlim_TR_counterexample`.

## Source correspondence

From `arXiv:2211.08120v2` (`RobTRatios_v2.tex`, Section 3.2, lines 766–829):

* `\label{thm:pert}` (Zhang–Yang Thm. 4.1): `thm_pert_symm`, `thm_pert_posSemidef`,
  `errata_thm_pert_indefinite_B_counterexample`, `spectralNorm_orthonormalProjMat_sub_le_one`,
  `spectralNorm_eq_eigenvalues₀_zero_of_posDef`, `mul_eigenvalues₀_last_le_sum_bottom`,
  `div_sum_bottom_mul_spectralNorm_le_cond`.
* Single-class contamination norm bounds: `spectralNorm_vecMulVec_eq`,
  `spectralNorm_vecMulVec_self`, `spectralNorm_vecMulVec_add_symm_le`,
  `spectralNorm_contamWithinCov_sub_singleClass`,
  `spectralNorm_contamWithinCov_sub_singleClass_le`,
  `spectralNorm_contamBetweenCov_sub_singleClass_le`,
  `spectralNorm_contamBetweenCov_sub_singleClass_isLittleO`,
  `spectralNorm_fromCols_singleClass_isLittleO`, `isLittleO_comp_const_mul`.
* `\label{eq:Upperlim_TR}` (repaired): `singleClass_traceRatio_perturbation_tau_isLittleO`,
  `singleClass_traceRatio_perturbation_cond_isLittleO`,
  `errata_singleClass_deltaW_norm_counterexample`, `errata_upperlim_TR_counterexample`.

## Formalization notes

1. In `\label{thm:pert}` (`RobTRatios_v2.tex`, lines 772–777), $\mathbf{B}$ is only assumed
   symmetric (not positive semidefinite), yet $\sigma = \|\Delta\mathbf{B}\| +
   \rho(\mathbf{V}_{\mathrm{TR}})\|\Delta\mathbf{W}\| \le
   (1 + \rho(\mathbf{V}_{\mathrm{TR}}))\eta$ omits absolute values around
   $\rho(\mathbf{V}_{\mathrm{TR}})$. When $\mathbf{B}$ is indefinite or negative definite,
   $\rho(\mathbf{V}_{\mathrm{TR}})$ can be negative and the un-abs'd upper bound becomes strictly
   negative for small $\eta > 0$ (`errata_thm_pert_indefinite_B_counterexample`). The repaired
   general statement uses $|\rho(\mathbf{V}_{\mathrm{TR}})|$ (`thm_pert_symm`), while for
   positive-semidefinite $\mathbf{B}$ we have $\rho(\mathbf{V}_{\mathrm{TR}}) \ge 0$
   (`thm_pert_posSemidef`).
2. In Section 3.2 (`RobTRatios_v2.tex`, lines 793, 800, 806–808, and `\label{eq:Upperlim_TR}` at
   line 814), the single-class within-class perturbation norm is bounded as
   $\|\Delta\mathbf{W}\| \le \varepsilon p_1^2 \|\Delta_1\|^2 + o(\varepsilon)$ with an extra
   factor of $p_1$, whereas the exact expansion gives
   $\|\Delta\mathbf{W}\| = \varepsilon(1 - \varepsilon) p_1 \|\Delta_1\|^2$. This spurious factor
   invalidates both the $\|\Delta\mathbf{W}\|$ bound whenever $0 < p_1 < 1$ and $\Delta_1 \ne 0$
   (`errata_singleClass_deltaW_norm_counterexample`) and `\label{eq:Upperlim_TR}` on a
   non-degenerate three-group, two-dimensional mixture with $p_1 = 1/32$
   (`errata_upperlim_TR_counterexample`).
-/

public section

open Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2211_08120

/-! ### Private Helpers -/

section PrivateHelpers

private lemma isLittleO_const_mul_sq_id (C : ℝ) :
    (fun ε : ℝ ↦ C * ε ^ 2) =o[𝓝 (0 : ℝ)] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨c / (|C| + 1), div_pos hc (by positivity), fun ε hε ↦ ?_⟩
  simp only [Real.dist_eq, sub_zero] at hε
  simp only [Real.norm_eq_abs, id_eq, abs_mul, sq]
  have hden : 0 < |C| + 1 := by positivity
  have h1 : |C| * |ε| ≤ c := by
    calc |C| * |ε| ≤ (|C| + 1) * |ε| := by nlinarith [abs_nonneg ε]
      _ ≤ (|C| + 1) * (c / (|C| + 1)) := mul_le_mul_of_nonneg_left hε.le hden.le
      _ = c := mul_div_cancel₀ c hden.ne'
  calc |C| * (|ε| * |ε|) = (|C| * |ε|) * |ε| := by ring
    _ ≤ c * |ε| := mul_le_mul_of_nonneg_right h1 (abs_nonneg ε)

private lemma mixtureBetweenCov_eq_sum_offset {g d : ℕ} (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) :
    mixtureBetweenCov w μ =
      ∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j) := by
  simp only [mixtureBetweenCov_def, mixtureMean_def, groupCenterOffset_def]

private lemma eigenvalues₀_diagonal_fin_two {a b : ℝ} (hab : b ≤ a) :
    have hD : (Matrix.diagonal ![a, b]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.diagonal_transpose _
    hD.eigenvalues₀ ⟨0, by decide⟩ = a ∧ hD.eigenvalues₀ ⟨1, by decide⟩ = b := by
  intro hD
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hanti : Antitone (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have heig : ∀ i : Fin 2, (Matrix.diagonal ![a, b]).toEuclideanLin (e i) = ![a, b] i • e i :=
    fun i ↦ by ext j; fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have heq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace e hanti heig
  exact ⟨(congrFun heq ⟨0, by decide⟩).trans rfl, (congrFun heq ⟨1, by decide⟩).trans rfl⟩

private lemma spectralNorm_one_fin_two :
    Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def, Finset.sup_const]
  simpa only [← Matrix.spectralNorm_eq_l2OpNorm] using h

private def eZeroMat : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma eZeroMat_mem_stiefel : eZeroMat ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j; simp [eZeroMat, Matrix.mul_apply]

private lemma stiefel_fin_two_one_sq_add {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
  have h00 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00

private lemma trace_transpose_one_mul_fin_two {U : Matrix (Fin 2) (Fin 1) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) :
    (Uᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * U).trace = 1 := by
  rw [Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hU, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one]

private lemma trace_transpose_diag_mul_fin_two (a b : ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ) :
    (Uᵀ * Matrix.diagonal ![a, b] * U).trace = a * U 0 0 ^ 2 + b * U 1 0 ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num; ring

private lemma abs_entry_le_spectralNorm_orthonormalProjMat_sub_eZero
    {V' : Matrix (Fin 2) (Fin 1) ℝ} (hV' : V' ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) :
    |V' 1 0| ≤ Matrix.spectralNorm (Matrix.orthonormalProjMat eZeroMat -
      Matrix.orthonormalProjMat V') := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_norm : ‖e₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    simp [e₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])
  have hunit := stiefel_fin_two_one_sq_add hV'
  have hact :
      ‖(Matrix.orthonormalProjMat eZeroMat - Matrix.orthonormalProjMat V').toEuclideanLin e₁‖ =
        |V' 1 0| := by
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
    have h0 : ((Matrix.orthonormalProjMat eZeroMat -
        Matrix.orthonormalProjMat V').toEuclideanLin e₁) 0 = -(V' 0 0 * V' 1 0) := by
      simp [Matrix.orthonormalProjMat_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, eZeroMat, e₁, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
    have h1 : ((Matrix.orthonormalProjMat eZeroMat -
        Matrix.orthonormalProjMat V').toEuclideanLin e₁) 1 = -(V' 1 0 * V' 1 0) := by
      simp [Matrix.orthonormalProjMat_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, eZeroMat, e₁, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; nlinarith
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
    (Matrix.orthonormalProjMat eZeroMat - Matrix.orthonormalProjMat V') e₁
  rw [hact, he₁_norm, mul_one] at hle; exact hle

private lemma mul_eq_complProj_mul_add_proj_mul {p k : ℕ}
    (H : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ) :
    H * V = Matrix.orthonormalComplProjMat V * H * V + V * (Vᵀ * H * V) := by
  rw [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]; abel

private lemma scalar_abs_v1_lower_bound {ε ρ' v₀ v₁ : ℝ}
    (hε0 : 0 < ε) (hε16 : ε < 1 / 16) (hunit : v₀ ^ 2 + v₁ ^ 2 = 1) (hρ' : 15 / 16 ≤ ρ')
    (hrow : ((31 / 1024 : ℝ) * ε ^ 2 - ρ' * ((1 / 32 : ℝ) * ε * (1 - ε))) * v₀ +
      ((31 / 1024 : ℝ) * ε ^ 2 - ρ' * (1 + (1 / 32 : ℝ) * ε * (1 - ε))) * v₁ = 0) :
    (3 / 128 : ℝ) * ε ≤ |v₁| := by
  by_cases hv1 : (1 / 4 : ℝ) ≤ |v₁|
  · linarith
  · push Not at hv1
    set a : ℝ := (31 / 1024 : ℝ) * ε ^ 2
    set b : ℝ := (1 / 32 : ℝ) * ε * (1 - ε)
    have hv0_ge : (15 / 16 : ℝ) ≤ |v₀| := by
      have hv1_sq : v₁ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg v₁]) hv1
      exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by rw [sq_abs]; nlinarith)
    have hv0_le : |v₀| ≤ 1 :=
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg v₁])
    have ha_nonneg : 0 ≤ a := by dsimp only [a]; positivity
    have ha_lt : a < (31 / 16384 : ℝ) * ε := by dsimp only [a]; nlinarith
    have hb_ge : (15 / 512 : ℝ) * ε ≤ b := by dsimp only [b]; nlinarith
    have hb_le : b ≤ 1 / 512 := by dsimp only [b]; nlinarith
    have hden_pos : 0 < ρ' * (1 + b) - a := by nlinarith
    have hnum_pos : 0 < ρ' * b - a := by nlinarith
    have habs_rel : (ρ' * (1 + b) - a) * |v₁| = (ρ' * b - a) * |v₀| := by
      have h := congrArg abs (show (ρ' * (1 + b) - a) * v₁ = (a - ρ' * b) * v₀ by linarith)
      rw [abs_mul, abs_mul, abs_sub_comm a (ρ' * b), abs_of_pos hden_pos,
        abs_of_pos hnum_pos] at h
      exact h
    have h1 : (3 / 128 : ℝ) * ε * (ρ' * (1 + b) - a) ≤ (1539 / 65536 : ℝ) * ε * ρ' := by
      have hεb : ε * ρ' * b ≤ ε * ρ' * (1 / 512) :=
        mul_le_mul_of_nonneg_left hb_le (mul_nonneg hε0.le (by linarith))
      nlinarith
    have h2 : (1800 / 65536 : ℝ) * ε * ρ' - a ≤ (ρ' * b - a) * |v₀| := by
      have h3 : (15 / 512 : ℝ) * ε * (15 / 16 : ℝ) ≤ b * |v₀| :=
        mul_le_mul hb_ge hv0_ge (by norm_num) (by linarith)
      nlinarith
    have hkey : (3 / 128 : ℝ) * ε * (ρ' * (1 + b) - a) ≤ (ρ' * (1 + b) - a) * |v₁| := by
      rw [habs_rel]; nlinarith
    exact le_of_mul_le_mul_right (by linarith) hden_pos

private lemma eventually_le_const_mul_of_isLittleO {r : ℝ → ℝ} (hr : r =o[𝓝 (0 : ℝ)] id)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ε ≤ c * ε := by
  refine ((eventually_nhdsWithin_of_eventually_nhds (hr.bound hc)).and
    self_mem_nhdsWithin).mono fun ε ⟨hb, hε⟩ ↦ ?_
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hε] at hb
  exact (le_abs_self (r ε)).trans hb

end PrivateHelpers

/-! ### 1. General Trace-Ratio Perturbation Theorem and Indefinite-`B` Counterexample -/

section GeneralPerturbation

/-- For any two orthonormal-column matrices of the same dimensions, the spectral norm of the
difference of their orthogonal projectors is at most `1`. -/
theorem spectralNorm_orthonormalProjMat_sub_le_one {p k : ℕ}
    {V V' : Matrix (Fin p) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin p) (Fin k))
    (hV' : V' ∈ Matrix.stiefelMatrixSet (Fin p) (Fin k)) :
    Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤ 1 :=
  (spectralNorm_orthonormalProjMat_sub_mem_Icc hV hV').2

/-- For a symmetric positive-definite matrix `W`, its spectral norm equals its largest
eigenvalue. -/
theorem spectralNorm_eq_eigenvalues₀_zero_of_posDef {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hp : 0 < p) :
    Matrix.spectralNorm W =
      hW.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact hW.posSemidef.l2_opNorm_eq_eigenvalues₀_zero

/-- The sum of the `k` smallest eigenvalues of a real symmetric `p × p` matrix is at least `k`
times its smallest eigenvalue. -/
theorem mul_eigenvalues₀_last_le_sum_bottom {p k : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.IsHermitian) (hk : k ≤ p) (hp : 0 < p) :
    (k : ℝ) * hW.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card (Fin p) - k + i.1, by
        rw [Fintype.card_fin]; omega⟩ := by
  calc (k : ℝ) * hW.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩
      = ∑ _i : Fin k, hW.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin k, nsmul_eq_mul]
    _ ≤ ∑ i : Fin k, hW.eigenvalues₀ ⟨Fintype.card (Fin p) - k + i.1, by
          rw [Fintype.card_fin]; omega⟩ := by
          refine Finset.sum_le_sum fun i _ ↦ hW.eigenvalues₀_antitone ?_
          rw [Fin.mk_le_mk, Fintype.card_fin]; omega

/-- For a symmetric positive-definite `p × p` matrix `W` and `1 ≤ k ≤ p`, the factor
`(k / τ) * ‖W‖₂` (where `τ` is the sum of the `k` smallest eigenvalues of `W`) is bounded above by
the spectral condition number `λ_1(W) / λ_p(W)`. -/
theorem div_sum_bottom_mul_spectralNorm_le_cond {p k : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hk1 : 1 ≤ k) (hk : k ≤ p) :
    (k : ℝ) / (∑ i : Fin k, hW.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin p) - k + i.1, by rw [Fintype.card_fin]; omega⟩) *
      Matrix.spectralNorm W ≤
      hW.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ /
        hW.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
  have hp : 0 < p := by omega
  have hlam_pos : 0 < hW.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
    rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hW.eigenvalues_pos _
  have htau_ge := mul_eigenvalues₀_last_le_sum_bottom hW.isHermitian hk hp
  have htau_pos : 0 < ∑ i : Fin k, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - k + i.1, by rw [Fintype.card_fin]; omega⟩ :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hlam_pos) htau_ge
  have hdiv : (k : ℝ) / (∑ i : Fin k, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - k + i.1, by rw [Fintype.card_fin]; omega⟩) ≤
      1 / hW.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
    rw [div_le_div_iff₀ htau_pos hlam_pos, one_mul]; exact htau_ge
  rw [spectralNorm_eq_eigenvalues₀_zero_of_posDef hW hp]
  calc _ ≤ (1 / hW.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩) *
          hW.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ :=
        mul_le_mul_of_nonneg_right hdiv (hW.posSemidef.eigenvalues₀_nonneg _)
    _ = _ := by rw [one_div, inv_mul_eq_div]

/-- Asymptotic trace-ratio perturbation theorem for a general symmetric numerator `B` and
symmetric positive-definite denominator `W`, using `|traceRatio B W V|` in the scale `σ`. -/
theorem thm_pert_symm {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk1 : 1 ≤ k) (hk : k < p)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Matrix.IsTraceRatioMax B W V)
    (hγ : 0 < ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))).eigenvalues₀
          ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) :
    let H := (Matrix.isHermitian_iff_isSymm.mpr hB).sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))
    let γ := H.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      H.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩
    let τ := ∑ i : Fin k, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - k + i.1, by rw [Fintype.card_fin]; omega⟩
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (ΔB ΔW : Matrix (Fin p) (Fin p) ℝ), ΔB.IsSymm → ΔW.IsSymm →
          Matrix.spectralNorm (Matrix.fromCols ΔB ΔW) ≤ η →
            Matrix.spectralNorm ΔB + |Matrix.traceRatio B W V| * Matrix.spectralNorm ΔW ≤
              (1 + |Matrix.traceRatio B W V|) * η ∧
            (W + ΔW).PosDef ∧
            (∃ V' : Matrix (Fin p) (Fin k) ℝ, Matrix.IsTraceRatioMax (B + ΔB) (W + ΔW) V') ∧
            ∀ V' : Matrix (Fin p) (Fin k) ℝ, Matrix.IsTraceRatioMax (B + ΔB) (W + ΔW) V' →
              Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
                (4 * (Matrix.spectralNorm ΔB +
                    |Matrix.traceRatio B W V| * Matrix.spectralNorm ΔW) / γ) *
                  (1 + (k : ℝ) / τ * Matrix.spectralNorm (W + ΔW)) + r η := by
  have hρ : Matrix.traceRatio B W V = Matrix.traceRatioOpt B W k := hV.traceRatio_eq_traceRatioOpt
  have hγ' : 0 < ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
    ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; omega⟩ := by simpa only [hρ] using hγ
  obtain ⟨r, hr, hev⟩ := Matrix.traceRatio_perturbation_isLittleO
    (Matrix.isHermitian_iff_isSymm.mpr hB) hW hk1 (by rw [Fintype.card_fin]; exact hk) hV hγ'
  refine ⟨r, hr, hev.mono fun η hη ΔB ΔW hΔB hΔW hnorm ↦ ?_⟩
  simpa only [hρ] using hη ΔB ΔW (Matrix.isHermitian_iff_isSymm.mpr hΔB)
    (Matrix.isHermitian_iff_isSymm.mpr hΔW) hnorm

/-- Asymptotic trace-ratio perturbation theorem for a symmetric positive-semidefinite numerator
`B` and symmetric positive-definite denominator `W`, where `0 ≤ traceRatio B W V` allows dropping
the absolute value around `traceRatio B W V`. -/
theorem thm_pert_posSemidef {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (hk1 : 1 ≤ k) (hk : k < p)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Matrix.IsTraceRatioMax B W V)
    (hγ : 0 < (hB.isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))).eigenvalues₀
          ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      (hB.isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))).eigenvalues₀
          ⟨k, by rw [Fintype.card_fin]; omega⟩) :
    let H := hB.isHermitian.sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))
    let γ := H.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      H.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩
    let τ := ∑ i : Fin k, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - k + i.1, by rw [Fintype.card_fin]; omega⟩
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (ΔB ΔW : Matrix (Fin p) (Fin p) ℝ), ΔB.IsSymm → ΔW.IsSymm →
          Matrix.spectralNorm (Matrix.fromCols ΔB ΔW) ≤ η →
            Matrix.spectralNorm ΔB + Matrix.traceRatio B W V * Matrix.spectralNorm ΔW ≤
              (1 + Matrix.traceRatio B W V) * η ∧
            (W + ΔW).PosDef ∧
            (∃ V' : Matrix (Fin p) (Fin k) ℝ, Matrix.IsTraceRatioMax (B + ΔB) (W + ΔW) V') ∧
            ∀ V' : Matrix (Fin p) (Fin k) ℝ, Matrix.IsTraceRatioMax (B + ΔB) (W + ΔW) V' →
              Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
                (4 * (Matrix.spectralNorm ΔB +
                    Matrix.traceRatio B W V * Matrix.spectralNorm ΔW) / γ) *
                  (1 + (k : ℝ) / τ * Matrix.spectralNorm (W + ΔW)) + r η := by
  have hρ : Matrix.traceRatio B W V = Matrix.traceRatioOpt B W k := hV.traceRatio_eq_traceRatioOpt
  have hγ' : 0 < (hB.isHermitian.sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
        ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
    (hB.isHermitian.sub
      (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; omega⟩ := by simpa only [hρ] using hγ
  obtain ⟨r, hr, hev⟩ := Matrix.traceRatio_perturbation_isLittleO_of_posSemidef
    hB hW hk1 (by rw [Fintype.card_fin]; exact hk) hV hγ'
  refine ⟨r, hr, hev.mono fun η hη ΔB ΔW hΔB hΔW hnorm ↦ ?_⟩
  simpa only [hρ] using hη ΔB ΔW (Matrix.isHermitian_iff_isSymm.mpr hΔB)
    (Matrix.isHermitian_iff_isSymm.mpr hΔW) hnorm

/-- Counterexample showing that omitting the absolute value around `traceRatio B W V` in the
asymptotic trace-ratio perturbation bound fails when `B` is only symmetric (not positive
semidefinite).

For `B = diag(-2, -4)` (symmetric), `W = I₂` (SPD), `k = 1`, and `V = e₀`, we have
`traceRatio B W V = -2`, spectral gap `γ = 2 > 0`, and `τ = 1`. Taking symmetric perturbations
`ΔB = 0`, `ΔW = η • I₂` with `‖[ΔB, ΔW]‖ = η` makes the un-abs'd right-hand side equal to
`-4 η (2 + η) + r(η)`, which is strictly negative for small `η > 0` whenever `r = o(η)`, whereas
the projector-difference norm on the left-hand side is always nonnegative. -/
theorem errata_thm_pert_indefinite_B_counterexample :
    ∃ (B W : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (hB : B.IsSymm) (hW : W.PosDef),
      Matrix.IsTraceRatioMax B W V ∧
      Matrix.traceRatio B W V = -2 ∧
      let H := (Matrix.isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W V)))
      let γ := H.eigenvalues₀ ⟨0, by decide⟩ - H.eigenvalues₀ ⟨1, by decide⟩
      let τ := ∑ i : Fin 1, hW.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1 + i.1, by simp⟩
      γ = 2 ∧ τ = 1 ∧
      ¬ ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
        ∀ᶠ η in 𝓝[>] (0 : ℝ),
          ∀ (ΔB ΔW : Matrix (Fin 2) (Fin 2) ℝ), ΔB.IsSymm → ΔW.IsSymm →
            Matrix.spectralNorm (Matrix.fromCols ΔB ΔW) ≤ η →
              ∃ V' : Matrix (Fin 2) (Fin 1) ℝ,
                Matrix.IsTraceRatioMax (B + ΔB) (W + ΔW) V' ∧
                Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
                  (4 * (Matrix.spectralNorm ΔB +
                      Matrix.traceRatio B W V * Matrix.spectralNorm ΔW) / γ) *
                    (1 + ((1 : ℕ) : ℝ) / τ * Matrix.spectralNorm (W + ΔW)) + r η := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -4]
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hB : B.IsSymm := Matrix.diagonal_transpose _
  have hW : W.PosDef := Matrix.PosDef.one
  have hρV : Matrix.traceRatio B W eZeroMat = -2 := by
    rw [Matrix.traceRatio_def, trace_transpose_diag_mul_fin_two,
      trace_transpose_one_mul_fin_two eZeroMat_mem_stiefel, div_one]; simp [eZeroMat]
  have hV : Matrix.IsTraceRatioMax B W eZeroMat := by
    rw [Matrix.isTraceRatioMax_iff]
    refine ⟨eZeroMat_mem_stiefel, fun U hU ↦ ?_⟩
    change Matrix.traceRatio B W U ≤ Matrix.traceRatio B W eZeroMat
    rw [hρV, Matrix.traceRatio_def, trace_transpose_diag_mul_fin_two,
      trace_transpose_one_mul_fin_two hU, div_one]
    nlinarith [stiefel_fin_two_one_sq_add hU, sq_nonneg (U 1 0)]
  have hW_diag : W = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hH_diag : B - Matrix.traceRatio B W eZeroMat • W = Matrix.diagonal ![0, -2] := by
    rw [hρV]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, W, Matrix.diagonal_apply]
  have hγ_eq :
      ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W eZeroMat)))).eigenvalues₀
          ⟨0, by decide⟩ -
      ((Matrix.isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatio B W eZeroMat)))).eigenvalues₀
          ⟨1, by decide⟩ = 2 := by
    have heig := eigenvalues₀_diagonal_fin_two (a := (0 : ℝ)) (b := -2) (by norm_num)
    have h0 : ((Matrix.isHermitian_iff_isSymm.mpr hB).sub (hW.isHermitian.smul
        (IsSelfAdjoint.all (Matrix.traceRatio B W eZeroMat)))).eigenvalues₀
          ⟨0, by decide⟩ = 0 := by simpa [hH_diag] using heig.1
    have h1 : ((Matrix.isHermitian_iff_isSymm.mpr hB).sub (hW.isHermitian.smul
        (IsSelfAdjoint.all (Matrix.traceRatio B W eZeroMat)))).eigenvalues₀
          ⟨1, by decide⟩ = -2 := by simpa [hH_diag] using heig.2
    linarith
  have hτ_eq : ∑ i : Fin 1, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1 + i.1, by simp⟩ = 1 := by
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
    simpa [hW_diag] using (eigenvalues₀_diagonal_fin_two (a := (1 : ℝ)) (b := 1) le_rfl).2
  refine ⟨B, W, eZeroMat, hB, hW, hV, hρV, hγ_eq, hτ_eq, ?_⟩
  rintro ⟨r, hr, hev⟩
  obtain ⟨η, ⟨hη_pert, hη_r⟩, hη_pos⟩ :=
    ((hev.and (eventually_le_const_mul_of_isLittleO hr zero_lt_one)).and
      self_mem_nhdsWithin).exists
  have hΔW_symm : (η • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hΔW_norm : Matrix.spectralNorm (η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = η := by
    rw [Matrix.spectralNorm_smul, spectralNorm_one_fin_two, mul_one, abs_of_pos hη_pos]
  have hfrom : Matrix.spectralNorm (Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (η • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≤ η := by
    rw [Matrix.spectralNorm_fromCols_zero_left, hΔW_norm]
  obtain ⟨V', _, hbound⟩ :=
    hη_pert 0 (η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.transpose_zero hΔW_symm hfrom
  have hWsum_norm : Matrix.spectralNorm (W + η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 + η := by
    rw [show W + η • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 + η) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by dsimp only [W]; module,
      Matrix.spectralNorm_smul, spectralNorm_one_fin_two, mul_one, abs_of_pos (by linarith)]
  have hnonneg :=
    Matrix.spectralNorm_nonneg (Matrix.orthonormalProjMat eZeroMat - Matrix.orthonormalProjMat V')
  rw [hγ_eq, hτ_eq, hρV, Matrix.spectralNorm_zero, hΔW_norm, hWsum_norm] at hbound
  nlinarith

end GeneralPerturbation

/-! ### 2. Rank-1 Spectral Norms and Single-Class Contamination Norm Bounds -/

section SingleClassNormBounds

variable {g d : ℕ}

private lemma vecMulVec_toEuclideanLin (u v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec u v).toEuclideanLin x = ⟪WithLp.toLp 2 v, x⟫_ℝ • WithLp.toLp 2 u := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The spectral norm of the rank-1 outer product `u vᵀ` equals `‖u‖₂ * ‖v‖₂`. -/
theorem spectralNorm_vecMulVec_eq (u v : Fin d → ℝ) :
    Matrix.spectralNorm (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    rw [vecMulVec_toEuclideanLin, norm_smul, Real.norm_eq_abs]
    calc |⟪WithLp.toLp 2 v, x⟫_ℝ| * ‖WithLp.toLp 2 u‖
        ≤ (‖WithLp.toLp 2 v‖ * ‖x‖) * ‖WithLp.toLp 2 u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ * ‖x‖ := by ring
  · by_cases hv : WithLp.toLp 2 v = 0
    · rw [hv, norm_zero, mul_zero]; exact Matrix.spectralNorm_nonneg _
    · have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hv
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
        (Matrix.vecMulVec u v) (WithLp.toLp 2 v)
      rw [vecMulVec_toEuclideanLin, norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
        abs_of_nonneg (sq_nonneg _)] at hle
      refine le_of_mul_le_mul_right ?_ hv_pos
      calc ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 v‖
          = ‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 u‖ := by ring
        _ ≤ Matrix.spectralNorm (Matrix.vecMulVec u v) * ‖WithLp.toLp 2 v‖ := hle

/-- The spectral norm of the symmetric rank-1 outer product `u uᵀ` equals `‖u‖₂ ^ 2`. -/
theorem spectralNorm_vecMulVec_self (u : Fin d → ℝ) :
    Matrix.spectralNorm (Matrix.vecMulVec u u) = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [spectralNorm_vecMulVec_eq, sq]

/-- The spectral norm of the symmetrized outer product `u vᵀ + v uᵀ` is at most
`2 * ‖u‖₂ * ‖v‖₂`. -/
theorem spectralNorm_vecMulVec_add_symm_le (u v : Fin d → ℝ) :
    Matrix.spectralNorm (Matrix.vecMulVec u v + Matrix.vecMulVec v u) ≤
      2 * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  calc Matrix.spectralNorm (Matrix.vecMulVec u v + Matrix.vecMulVec v u)
      ≤ Matrix.spectralNorm (Matrix.vecMulVec u v) + Matrix.spectralNorm (Matrix.vecMulVec v u) :=
        Matrix.spectralNorm_add_le _ _
    _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ + ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
        rw [spectralNorm_vecMulVec_eq, spectralNorm_vecMulVec_eq]
    _ = 2 * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by ring

/-- A function `r = o(η)` as `η → 0` remains `o(ε)` under any linear rescaling `η = C * ε`. -/
theorem isLittleO_comp_const_mul {r : ℝ → ℝ} (hr : r =o[𝓝 (0 : ℝ)] id) (C : ℝ) :
    (fun ε : ℝ ↦ r (C * ε)) =o[𝓝 (0 : ℝ)] id := by
  have htend : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hbigO : (fun ε : ℝ ↦ C * ε) =O[𝓝 (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨|C|, Filter.Eventually.of_forall fun ε ↦ by simp [Real.norm_eq_abs]⟩
  exact (hr.comp_tendsto htend).trans_isBigO hbigO

/-- Exact within-class covariance perturbation `ΔW(ε)` under single-class contamination of group
`j₀` with unchanged group covariance (`Sc j₀ = S j₀`). -/
theorem contamWithinCov_sub_singleClass_eq_smul (w : Fin g → ℝ) (μ μc : Fin g → Fin d → ℝ)
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (j₀ : Fin g)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀) :
    contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S =
      (ε * (1 - ε) * w j₀) • Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) := by
  rw [contamWithinCov_singleClass w μ μc S Sc ε j₀ hsingle, mixtureWithinCov_def, hSc₀, sub_self,
    zero_add]
  ext i k; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Exact spectral norm of the within-class covariance perturbation `ΔW(ε)` under single-class
contamination of group `j₀` with `Sc j₀ = S j₀`, for `0 ≤ w j₀` and `ε ∈ [0, 1]`. -/
theorem spectralNorm_contamWithinCov_sub_singleClass (w : Fin g → ℝ) (μ μc : Fin g → Fin d → ℝ)
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (j₀ : Fin g)
    (hw₀ : 0 ≤ w j₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀) :
    Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S) =
      ε * (1 - ε) * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2 := by
  rw [contamWithinCov_sub_singleClass_eq_smul w μ μc S Sc ε j₀ hsingle hSc₀,
    Matrix.spectralNorm_smul, spectralNorm_vecMulVec_self,
    abs_of_nonneg (mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hw₀)]

/-- Linear upper bound `‖ΔW(ε)‖₂ ≤ ε * w j₀ * ‖Δ_{j₀}‖₂²` under single-class contamination with
unchanged group covariance, for `0 ≤ w j₀` and `ε ∈ [0, 1]`. -/
theorem spectralNorm_contamWithinCov_sub_singleClass_le (w : Fin g → ℝ) (μ μc : Fin g → Fin d → ℝ)
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (j₀ : Fin g)
    (hw₀ : 0 ≤ w j₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀) :
    Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S) ≤
      ε * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2 := by
  rw [spectralNorm_contamWithinCov_sub_singleClass w μ μc S Sc j₀ hw₀ hε0 hε1 hsingle hSc₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hw₀) (sq_nonneg _)

/-- Quantitative spectral norm bound for the between-class covariance perturbation `ΔB(ε)` under
single-class contamination of group `j₀`, for `0 ≤ w j₀` and `0 ≤ ε`. -/
theorem spectralNorm_contamBetweenCov_sub_singleClass_le (w : Fin g → ℝ)
    (μ μc : Fin g → Fin d → ℝ) {ε : ℝ} (j₀ : Fin g) (hw : ∑ j, w j = 1) (hw₀ : 0 ≤ w j₀)
    (hε0 : 0 ≤ ε) (hμc : ∀ j, j ≠ j₀ → μc j = μ j) :
    Matrix.spectralNorm (contamBetweenCov w μ μc ε - mixtureBetweenCov w μ) ≤
      2 * ε * w j₀ * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ *
        ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ +
      |w j₀ * (1 - w j₀)| * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2 * ε ^ 2 := by
  have hdiff : contamBetweenCov w μ μc ε - mixtureBetweenCov w μ =
      (ε * w j₀) • (Matrix.vecMulVec (groupCenterOffset w μ j₀) (meanShift μ μc j₀) +
        Matrix.vecMulVec (meanShift μ μc j₀) (groupCenterOffset w μ j₀)) +
      (ε ^ 2 * w j₀ * (1 - w j₀)) •
        Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) := by
    rw [contamBetweenCov_singleClass w μ μc ε j₀ hw hμc, mixtureBetweenCov_eq_sum_offset,
      add_assoc, add_sub_cancel_left]
  rw [hdiff]
  refine (Matrix.spectralNorm_add_le _ _).trans ?_
  rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, spectralNorm_vecMulVec_self,
    abs_of_nonneg (mul_nonneg hε0 hw₀), mul_assoc (ε ^ 2), abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have h1 := mul_le_mul_of_nonneg_left
    (spectralNorm_vecMulVec_add_symm_le (groupCenterOffset w μ j₀) (meanShift μ μc j₀))
    (mul_nonneg hε0 hw₀)
  linarith

/-- Asymptotic `o(ε)` spectral norm bound for `ΔB(ε)` as `ε → 0⁺` under single-class
contamination of group `j₀`. -/
theorem spectralNorm_contamBetweenCov_sub_singleClass_isLittleO (w : Fin g → ℝ)
    (μ μc : Fin g → Fin d → ℝ) (j₀ : Fin g) (hw : ∑ j, w j = 1) (hw₀ : 0 ≤ w j₀)
    (hμc : ∀ j, j ≠ j₀ → μc j = μ j) :
    ∃ r_B : ℝ → ℝ, r_B =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Matrix.spectralNorm (contamBetweenCov w μ μc ε - mixtureBetweenCov w μ) ≤
          2 * ε * w j₀ * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ *
            ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ + r_B ε :=
  ⟨fun ε ↦ (|w j₀ * (1 - w j₀)| * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2) * ε ^ 2,
    isLittleO_const_mul_sq_id _,
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
      spectralNorm_contamBetweenCov_sub_singleClass_le w μ μc j₀ hw hw₀ hε.le hμc⟩

/-- Asymptotic `o(ε)` spectral norm bound for the horizontal perturbation block `[ΔB(ε), ΔW(ε)]`
as `ε → 0⁺` under single-class contamination of group `j₀` with `Sc j₀ = S j₀`. -/
theorem spectralNorm_fromCols_singleClass_isLittleO (w : Fin g → ℝ) (μ μc : Fin g → Fin d → ℝ)
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin g)
    (hw : ∑ j, w j = 1) (hw₀ : 0 ≤ w j₀)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀) :
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Matrix.spectralNorm (Matrix.fromCols
          (contamBetweenCov w μ μc ε - mixtureBetweenCov w μ)
          (contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S)) ≤
          ε * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ *
            (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ +
              ‖WithLp.toLp 2 (meanShift μ μc j₀)‖) + r ε := by
  refine ⟨fun ε ↦ (|w j₀ * (1 - w j₀)| * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2) * ε ^ 2,
    isLittleO_const_mul_sq_id _,
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_⟩
  have hB := spectralNorm_contamBetweenCov_sub_singleClass_le w μ μc j₀ hw hw₀ hε.1.le
    fun j hj ↦ (hsingle j hj).1
  have hW := spectralNorm_contamWithinCov_sub_singleClass_le w μ μc S Sc j₀ hw₀ hε.1.le hε.2.le
    hsingle hSc₀
  have hfc := Matrix.spectralNorm_fromCols_le_add
    (contamBetweenCov w μ μc ε - mixtureBetweenCov w μ)
    (contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S)
  linarith

end SingleClassNormBounds

/-! ### 3. Repaired Single-Class Asymptotic Upper Bounds and Errata Counterexamples -/

section RepairedUpperBoundAndErrata

variable {g d k : ℕ}

/-- Repaired asymptotic trace-ratio subspace perturbation bound under single-class contamination
with unchanged covariance (`Sc j₀ = S j₀`), expressed via `1 + (k / τ) * ‖W‖₂` (without the
spurious extra `w j₀` factor inside the parenthesis). -/
theorem singleClass_traceRatio_perturbation_tau_isLittleO (w : Fin g → ℝ)
    (μ μc : Fin g → Fin d → ℝ) (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin g)
    (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (hW : (mixtureWithinCov w S).PosDef)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀)
    (hk1 : 1 ≤ k) (hk : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ}
    (hV : Matrix.IsTraceRatioMax (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)
    (hγ : 0 < ((posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all
          (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)))).eigenvalues₀
            ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      ((posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all
          (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)))).eigenvalues₀
            ⟨k, by rw [Fintype.card_fin]; omega⟩) :
    let B := mixtureBetweenCov w μ
    let W := mixtureWithinCov w S
    let ρ := Matrix.traceRatio B W V
    let H := (posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
      (hW.isHermitian.smul (IsSelfAdjoint.all ρ))
    let γ := H.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      H.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩
    let τ := ∑ i : Fin k, hW.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin d) - k + i.1, by rw [Fintype.card_fin]; omega⟩
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (contamWithinCov w μ μc S Sc ε).PosDef ∧
        (∃ V' : Matrix (Fin d) (Fin k) ℝ,
          Matrix.IsTraceRatioMax (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S Sc ε) V') ∧
        ∀ V' : Matrix (Fin d) (Fin k) ℝ,
          Matrix.IsTraceRatioMax (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S Sc ε) V' →
            Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
              (4 / γ) * ε * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ *
                (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ +
                  ρ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖) *
                (1 + (k : ℝ) / τ * Matrix.spectralNorm W) + r ε := by
  set B := mixtureBetweenCov w μ
  set W := mixtureWithinCov w S
  have hB : B.PosSemidef := posSemidef_mixtureBetweenCov hw μ
  set ρ := Matrix.traceRatio B W V
  have hρ_nonneg : 0 ≤ ρ :=
    Matrix.traceRatio_nonneg_of_posSemidef hB hW hk1 hV.mem_stiefelMatrixSet
  set γ := (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all ρ))).eigenvalues₀
      ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
    (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all ρ))).eigenvalues₀
      ⟨k, by rw [Fintype.card_fin]; omega⟩
  set τ := ∑ i : Fin k, hW.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin d) - k + i.1, by rw [Fintype.card_fin]; omega⟩
  have hτ_nonneg : 0 ≤ τ := Finset.sum_nonneg fun i _ ↦ hW.posSemidef.eigenvalues₀_nonneg _
  set δ := ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖
  set Δ := ‖WithLp.toLp 2 (meanShift μ μc j₀)‖
  set C₀ : ℝ := w j₀ * Δ * (2 * δ + Δ)
  set C₁ : ℝ := C₀ + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ C₀ := mul_nonneg (mul_nonneg (hw j₀) (norm_nonneg _)) (by positivity); linarith
  set Q : ℝ := |w j₀ * (1 - w j₀)| * Δ ^ 2
  set L : ℝ := w j₀ * Δ * (2 * δ + ρ * Δ)
  set D : ℝ := w j₀ * Δ ^ 2
  set F₀ : ℝ := 1 + (k : ℝ) / τ * Matrix.spectralNorm W
  set F₁ : ℝ := (k : ℝ) / τ * D
  have hQ_nonneg : 0 ≤ Q := by positivity
  have hD_nonneg : 0 ≤ D := mul_nonneg (hw j₀) (sq_nonneg _)
  have hF₁_nonneg : 0 ≤ F₁ := mul_nonneg (div_nonneg (Nat.cast_nonneg k) hτ_nonneg) hD_nonneg
  have hL_nonneg : 0 ≤ L := mul_nonneg (mul_nonneg (hw j₀) (norm_nonneg _))
    (add_nonneg (by positivity) (mul_nonneg hρ_nonneg (norm_nonneg _)))
  obtain ⟨r₀, hr₀, hev_pert⟩ := thm_pert_posSemidef hB hW hk1 hk hV hγ
  have htend : Tendsto (fun ε : ℝ ↦ C₁ * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ mul_pos hC₁_pos hε⟩
    have hcont : Tendsto (fun ε : ℝ ↦ C₁ * ε) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := C₁)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact hcont.mono_left nhdsWithin_le_nhds
  set K : ℝ := (4 / γ) * (L * F₁ + Q * F₀ + Q * F₁)
  refine ⟨fun ε ↦ K * ε ^ 2 + r₀ (C₁ * ε),
    (isLittleO_const_mul_sq_id K).add (isLittleO_comp_const_mul hr₀ C₁), ?_⟩
  have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (min 1 (1 / (Q + 1))) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
  refine ((htend.eventually hev_pert).and hε_small).mono fun ε ⟨hpert, hε⟩ ↦ ?_
  have hε_pos : 0 < ε := hε.1
  have hε_one : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε_Q : Q * ε ≤ 1 := by
    have hden : 0 < Q + 1 := by positivity
    calc Q * ε ≤ (Q + 1) * ε := by nlinarith
      _ ≤ (Q + 1) * (1 / (Q + 1)) :=
        mul_le_mul_of_nonneg_left (hε.2.le.trans (min_le_right _ _)) hden.le
      _ = 1 := mul_one_div_cancel hden.ne'
  set ΔB := contamBetweenCov w μ μc ε - B
  set ΔW := contamWithinCov w μ μc S Sc ε - W
  have hB_add : B + ΔB = contamBetweenCov w μ μc ε := add_sub_cancel B _
  have hW_add : W + ΔW = contamWithinCov w μ μc S Sc ε := add_sub_cancel W _
  have hΔB_symm : ΔB.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_contamBetweenCov w μ μc ε).eq,
      (isSymm_mixtureBetweenCov w μ).eq]
  have hΔW_symm : ΔW.IsSymm := by
    rw [show ΔW = (ε * (1 - ε) * w j₀) •
        Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) from
      contamWithinCov_sub_singleClass_eq_smul w μ μc S Sc ε j₀ hsingle hSc₀,
      Matrix.IsSymm, Matrix.transpose_smul]
    congr 1; ext i l; simp [Matrix.vecMulVec_apply, mul_comm]
  have hΔB_le : Matrix.spectralNorm ΔB ≤ 2 * ε * w j₀ * δ * Δ + Q * ε ^ 2 :=
    spectralNorm_contamBetweenCov_sub_singleClass_le w μ μc j₀ hwsum (hw j₀) hε_pos.le
      fun j hj ↦ (hsingle j hj).1
  have hΔW_le : Matrix.spectralNorm ΔW ≤ D * ε := by
    simpa only [D, mul_comm, mul_left_comm, mul_assoc] using
      spectralNorm_contamWithinCov_sub_singleClass_le w μ μc S Sc j₀ (hw j₀)
        hε_pos.le hε_one hsingle hSc₀
  have hfrom : Matrix.spectralNorm (Matrix.fromCols ΔB ΔW) ≤ C₁ * ε := by
    have hQsq : Q * ε ^ 2 ≤ ε := by nlinarith
    calc Matrix.spectralNorm (Matrix.fromCols ΔB ΔW)
        ≤ Matrix.spectralNorm ΔB + Matrix.spectralNorm ΔW :=
          Matrix.spectralNorm_fromCols_le_add _ _
      _ ≤ (2 * ε * w j₀ * δ * Δ + Q * ε ^ 2) + D * ε := add_le_add hΔB_le hΔW_le
      _ = C₀ * ε + Q * ε ^ 2 := by dsimp only [C₀, D]; ring
      _ ≤ C₀ * ε + ε := add_le_add le_rfl hQsq
      _ = C₁ * ε := by dsimp only [C₁]; ring
  obtain ⟨_, hW'_pd, hex, hall⟩ := hpert ΔB ΔW hΔB_symm hΔW_symm hfrom
  rw [hW_add] at hW'_pd
  rw [hB_add, hW_add] at hex hall
  refine ⟨hW'_pd, hex, fun V' hV' ↦ (hall V' hV').trans ?_⟩
  have hσ_le : Matrix.spectralNorm ΔB + ρ * Matrix.spectralNorm ΔW ≤ L * ε + Q * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hΔW_le hρ_nonneg
    dsimp only [L, D]; linarith
  have hW'_norm : Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε) ≤
      Matrix.spectralNorm W + D * ε := by
    rw [← hW_add]; exact (Matrix.spectralNorm_add_le W ΔW).trans (add_le_add le_rfl hΔW_le)
  have hfac_le : 1 + (k : ℝ) / τ * Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε) ≤
      F₀ + F₁ * ε := by
    have h1 := mul_le_mul_of_nonneg_left hW'_norm (div_nonneg (Nat.cast_nonneg k) hτ_nonneg)
    dsimp only [F₀, F₁]; linarith
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) / τ * Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε) :=
    add_nonneg zero_le_one (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hτ_nonneg)
      (Matrix.spectralNorm_nonneg _))
  have hmul : (4 * (Matrix.spectralNorm ΔB + ρ * Matrix.spectralNorm ΔW) / γ) *
      (1 + (k : ℝ) / τ * Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε)) ≤
      (4 / γ) * (L * ε + Q * ε ^ 2) * (F₀ + F₁ * ε) := by
    have hleft : 4 * (Matrix.spectralNorm ΔB + ρ * Matrix.spectralNorm ΔW) / γ ≤
        (4 / γ) * (L * ε + Q * ε ^ 2) := by
      rw [show 4 * (Matrix.spectralNorm ΔB + ρ * Matrix.spectralNorm ΔW) / γ =
        (4 / γ) * (Matrix.spectralNorm ΔB + ρ * Matrix.spectralNorm ΔW) by ring]
      exact mul_le_mul_of_nonneg_left hσ_le (div_nonneg (by norm_num) hγ.le)
    exact mul_le_mul hleft hfac_le hfac_nonneg
      (mul_nonneg (div_nonneg (by norm_num) hγ.le) (by positivity))
  have hterm : (4 / γ) * (Q * F₁ * ε ^ 3) ≤ (4 / γ) * (Q * F₁ * ε ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hQ_nonneg hF₁_nonneg)) (div_nonneg (by norm_num) hγ.le)
  have hid1 : (4 / γ) * (L * ε + Q * ε ^ 2) * (F₀ + F₁ * ε) =
      (4 / γ) * ε * w j₀ * Δ * (2 * δ + ρ * Δ) * F₀ +
      (4 / γ) * (L * F₁ + Q * F₀) * ε ^ 2 + (4 / γ) * (Q * F₁ * ε ^ 3) := by
    dsimp only [L]; ring
  have hid2 : K * ε ^ 2 = (4 / γ) * (L * F₁ + Q * F₀) * ε ^ 2 + (4 / γ) * (Q * F₁ * ε ^ 2) := by
    dsimp only [K]; ring
  linarith

/-- Repaired condition-number asymptotic trace-ratio perturbation bound under single-class
contamination with unchanged covariance (`Sc j₀ = S j₀`), expressed via
`1 + λ_1(W) / λ_p(W)` (without the spurious extra `w j₀` factor inside the parenthesis). -/
theorem singleClass_traceRatio_perturbation_cond_isLittleO (w : Fin g → ℝ)
    (μ μc : Fin g → Fin d → ℝ) (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin g)
    (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (hW : (mixtureWithinCov w S).PosDef)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀)
    (hk1 : 1 ≤ k) (hk : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ}
    (hV : Matrix.IsTraceRatioMax (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)
    (hγ : 0 < ((posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all
          (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)))).eigenvalues₀
            ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      ((posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
        (hW.isHermitian.smul (IsSelfAdjoint.all
          (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) V)))).eigenvalues₀
            ⟨k, by rw [Fintype.card_fin]; omega⟩) :
    let B := mixtureBetweenCov w μ
    let W := mixtureWithinCov w S
    let ρ := Matrix.traceRatio B W V
    let H := (posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
      (hW.isHermitian.smul (IsSelfAdjoint.all ρ))
    let γ := H.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      H.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩
    ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (contamWithinCov w μ μc S Sc ε).PosDef ∧
        (∃ V' : Matrix (Fin d) (Fin k) ℝ,
          Matrix.IsTraceRatioMax (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S Sc ε) V') ∧
        ∀ V' : Matrix (Fin d) (Fin k) ℝ,
          Matrix.IsTraceRatioMax (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S Sc ε) V' →
            Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
              (4 / γ) * ε * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ *
                (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ +
                  ρ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖) *
                (1 + hW.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ /
                  hW.isHermitian.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩) +
                r ε := by
  dsimp only
  set B := mixtureBetweenCov w μ
  set W := mixtureWithinCov w S
  set ρ := Matrix.traceRatio B W V
  set H := (posSemidef_mixtureBetweenCov hw μ).isHermitian.sub
    (hW.isHermitian.smul (IsSelfAdjoint.all ρ))
  set γ := H.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
    H.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩
  obtain ⟨r, hr, hev⟩ :=
    singleClass_traceRatio_perturbation_tau_isLittleO w μ μc S Sc j₀ hw hwsum hW hsingle hSc₀
      hk1 hk hV hγ
  have hcond := div_sum_bottom_mul_spectralNorm_le_cond hW hk1 hk.le
  have hρ_nonneg : 0 ≤ ρ := Matrix.traceRatio_nonneg_of_posSemidef
    (posSemidef_mixtureBetweenCov hw μ) hW hk1 hV.mem_stiefelMatrixSet
  refine ⟨r, hr, (hev.and self_mem_nhdsWithin).mono fun ε ⟨⟨hpd, hex, hall⟩, hε_pos⟩ ↦ ?_⟩
  refine ⟨hpd, hex, fun V' hV' ↦ (hall V' hV').trans ?_⟩
  have hcoeff : 0 ≤ (4 / γ) * ε * w j₀ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ *
      (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ +
        ρ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖) := by
    have h1 : 0 ≤ 4 / γ := div_nonneg (by norm_num) hγ.le
    have h2 : 0 ≤ 2 * ‖WithLp.toLp 2 (groupCenterOffset w μ j₀)‖ +
        ρ * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ :=
      add_nonneg (by positivity) (mul_nonneg hρ_nonneg (norm_nonneg _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 hε_pos.le) (hw j₀))
      (norm_nonneg _)) h2
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcond) hcoeff) le_rfl

/-- Counterexample showing that the extra factor `w j₀` in the single-class within-class
perturbation norm bound `‖ΔW(ε)‖₂ ≤ ε * (w j₀)² * ‖Δ_{j₀}‖₂² + o(ε)` fails whenever
`0 < w j₀ < 1` and `meanShift μ μc j₀ ≠ 0`. -/
theorem errata_singleClass_deltaW_norm_counterexample (w : Fin g → ℝ)
    (μ μc : Fin g → Fin d → ℝ) (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin g)
    (hw_pos : 0 < w j₀) (hw_lt : w j₀ < 1) (hΔ : meanShift μ μc j₀ ≠ 0)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) (hSc₀ : Sc j₀ = S j₀) :
    ¬ ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Matrix.spectralNorm (contamWithinCov w μ μc S Sc ε - mixtureWithinCov w S) ≤
          ε * (w j₀) ^ 2 * ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2 + r ε := by
  rintro ⟨r, hr, hev⟩
  set M : ℝ := ‖WithLp.toLp 2 (meanShift μ μc j₀)‖ ^ 2
  have hM_pos : 0 < M :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hΔ (congrArg WithLp.ofLp h))
  set c : ℝ := w j₀ * (1 - w j₀) * M / 4
  have hc_pos : 0 < c := by have : 0 < 1 - w j₀ := sub_pos.mpr hw_lt; positivity
  have hsmall := Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos (sub_pos.mpr hw_lt)))
  obtain ⟨ε, ⟨hbound, hrε⟩, hε⟩ :=
    ((hev.and (eventually_le_const_mul_of_isLittleO hr hc_pos)).and hsmall).exists
  have hε_pos : 0 < ε := hε.1
  have hε_one : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε_half : ε < (1 - w j₀) / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  rw [spectralNorm_contamWithinCov_sub_singleClass w μ μc S Sc j₀ hw_pos.le hε_pos.le hε_one
    hsingle hSc₀] at hbound
  have hstrict : c * ε < (1 - ε - w j₀) * (ε * w j₀ * M) := by
    have hmul_pos : 0 < ε * w j₀ * M := mul_pos (mul_pos hε_pos hw_pos) hM_pos
    have h2 : (1 - w j₀) / 4 * (ε * w j₀ * M) < (1 - ε - w j₀) * (ε * w j₀ * M) :=
      mul_lt_mul_of_pos_right (by linarith) hmul_pos
    have h3 : c * ε = (1 - w j₀) / 4 * (ε * w j₀ * M) := by dsimp only [c]; ring
    linarith
  nlinarith

/-- Counterexample showing that the extra class-probability factor `w 0` inside the parenthesis of
the condition-number asymptotic upper bound fails on a non-degenerate three-group, two-dimensional
Gaussian-mixture configuration.

Take `w = (1/32, 31/64, 31/64)`, `μ = ((0, 0), (1, 0), (-1, 0))`, `S j = Sc j = I₂`, and
`μc = ((1, 1), (1, 0), (-1, 0))`. Every standing assumption holds (`w > 0`, `∑ w = 1`, all group
covariances SPD, `W = I₂` SPD, `B = diag(31/32, 0)` PSD, `V = e₀` a `k = 1` trace-ratio maximizer
with `ρ = 31/32` and strict gap `γ = 31/32 > 0`), yet every perturbed maximizer `V'` satisfies
`‖V Vᵀ - V' V'ᵀ‖₂ ≥ (3 / 128) ε` for all `ε ∈ (0, 1 / 16)`, whereas the bound with the extra
factor `w 0` has leading coefficient `(1 / 64) ε = (2 / 128) ε`. -/
theorem errata_upperlim_TR_counterexample :
    ∃ (w : Fin 3 → ℝ) (μ μc : Fin 3 → Fin 2 → ℝ)
      (S Sc : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 2) (Fin 1) ℝ)
      (hB : (mixtureBetweenCov w μ).PosSemidef)
      (hW : (mixtureWithinCov w S).PosDef),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, (S j).PosDef) ∧ (∀ j, (Sc j).PosDef) ∧
      (∀ j, j ≠ 0 → μc j = μ j ∧ Sc j = S j) ∧ Sc 0 = S 0 ∧
      Matrix.IsTraceRatioMax (mixtureBetweenCov w μ) (mixtureWithinCov w S) V ∧
      let B := mixtureBetweenCov w μ
      let W := mixtureWithinCov w S
      let ρ := Matrix.traceRatio B W V
      let H := hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all ρ))
      let γ := H.eigenvalues₀ ⟨0, by decide⟩ - H.eigenvalues₀ ⟨1, by decide⟩
      let lam₁ := hW.isHermitian.eigenvalues₀ ⟨0, by decide⟩
      let lam_p := hW.isHermitian.eigenvalues₀ ⟨1, by decide⟩
      0 < γ ∧
      ¬ ∃ r : ℝ → ℝ, r =o[𝓝 (0 : ℝ)] id ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∃ V' : Matrix (Fin 2) (Fin 1) ℝ,
            Matrix.IsTraceRatioMax (contamBetweenCov w μ μc ε)
              (contamWithinCov w μ μc S Sc ε) V' ∧
            Matrix.spectralNorm (Matrix.orthonormalProjMat V - Matrix.orthonormalProjMat V') ≤
              (4 / γ) * ε * w 0 * ‖WithLp.toLp 2 (meanShift μ μc 0)‖ *
                (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ 0)‖ +
                  w 0 * ρ * ‖WithLp.toLp 2 (meanShift μ μc 0)‖) *
                (1 + lam₁ / lam_p) + r ε := by
  let w : Fin 3 → ℝ := ![1 / 32, 31 / 64, 31 / 64]
  let μ : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![-1, 0]]
  let μc : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 0], ![-1, 0]]
  let S : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hw_pos : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_sum : ∑ j, w j = 1 := by norm_num [w, Fin.sum_univ_three]
  have hS_pd : ∀ j, (S j).PosDef := fun _ ↦ Matrix.PosDef.one
  have hsingle : ∀ j, j ≠ 0 → μc j = μ j ∧ S j = S j := fun j hj ↦ by
    fin_cases j
    · exact (hj rfl).elim
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hW_eq : mixtureWithinCov w S = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i l; fin_cases i <;> fin_cases l <;>
      norm_num [mixtureWithinCov_apply, w, S, Fin.sum_univ_three]
  have hδ0 : groupCenterOffset w μ 0 = 0 := by
    ext l; fin_cases l <;> norm_num [groupCenterOffset_apply, w, μ, Fin.sum_univ_three]
  have hΔ0 : meanShift μ μc 0 = ![1, 1] := by
    ext l; fin_cases l <;> norm_num [meanShift_apply, μ, μc]
  have hΔ0_sq : ‖WithLp.toLp 2 (meanShift μ μc 0)‖ ^ 2 = 2 := by
    rw [hΔ0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hB_eq : mixtureBetweenCov w μ = Matrix.diagonal ![31 / 32, 0] := by
    ext i l; fin_cases i <;> fin_cases l <;>
      norm_num [mixtureBetweenCov_apply, mixtureMean_apply, w, μ, Fin.sum_univ_three,
        Matrix.diagonal_apply]
  have hB : (mixtureBetweenCov w μ).PosSemidef :=
    posSemidef_mixtureBetweenCov (fun j ↦ (hw_pos j).le) μ
  have hW : (mixtureWithinCov w S).PosDef := hW_eq ▸ Matrix.PosDef.one
  have hρV : Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) eZeroMat =
      31 / 32 := by
    rw [hB_eq, hW_eq, Matrix.traceRatio_def, trace_transpose_diag_mul_fin_two,
      trace_transpose_one_mul_fin_two eZeroMat_mem_stiefel, div_one]; norm_num [eZeroMat]
  have hV : Matrix.IsTraceRatioMax (mixtureBetweenCov w μ) (mixtureWithinCov w S) eZeroMat := by
    rw [Matrix.isTraceRatioMax_iff]
    refine ⟨eZeroMat_mem_stiefel, fun U hU ↦ ?_⟩
    change Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) U ≤
      Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) eZeroMat
    rw [hρV, hB_eq, hW_eq, Matrix.traceRatio_def, trace_transpose_diag_mul_fin_two,
      trace_transpose_one_mul_fin_two hU, div_one]
    nlinarith [stiefel_fin_two_one_sq_add hU, sq_nonneg (U 1 0)]
  have hW_diag : mixtureWithinCov w S = Matrix.diagonal ![1, 1] := by
    rw [hW_eq]; ext i l; fin_cases i <;> fin_cases l <;> simp
  have hH_diag : mixtureBetweenCov w μ -
      Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S) eZeroMat •
        mixtureWithinCov w S = Matrix.diagonal ![0, -31 / 32] := by
    rw [hρV, hB_eq, hW_eq]; ext i l; fin_cases i <;> fin_cases l <;>
      norm_num [Matrix.diagonal_apply]
  have hγ_eq :
      (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all
        (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S)
          eZeroMat)))).eigenvalues₀ ⟨0, by decide⟩ -
      (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all
        (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S)
          eZeroMat)))).eigenvalues₀ ⟨1, by decide⟩ = 31 / 32 := by
    have heig := eigenvalues₀_diagonal_fin_two (a := (0 : ℝ)) (b := -31 / 32) (by norm_num)
    have h0 : (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all
        (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S)
          eZeroMat)))).eigenvalues₀ ⟨0, by decide⟩ = 0 := by simpa [hH_diag] using heig.1
    have h1 : (hB.isHermitian.sub (hW.isHermitian.smul (IsSelfAdjoint.all
        (Matrix.traceRatio (mixtureBetweenCov w μ) (mixtureWithinCov w S)
          eZeroMat)))).eigenvalues₀ ⟨1, by decide⟩ = -31 / 32 := by simpa [hH_diag] using heig.2
    linarith
  have hlam₁ : hW.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1 := by
    simpa [hW_diag] using (eigenvalues₀_diagonal_fin_two (a := (1 : ℝ)) (b := 1) le_rfl).1
  have hlam_p : hW.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
    simpa [hW_diag] using (eigenvalues₀_diagonal_fin_two (a := (1 : ℝ)) (b := 1) le_rfl).2
  refine ⟨w, μ, μc, S, S, eZeroMat, hB, hW, hw_pos, hw_sum, hS_pd, hS_pd, hsingle, rfl, hV,
    by linarith, ?_⟩
  rintro ⟨r, hr, hev⟩
  obtain ⟨ε, ⟨⟨V', hV', hbound⟩, hrε⟩, hε⟩ :=
    ((hev.and (eventually_le_const_mul_of_isLittleO hr (by norm_num : (0 : ℝ) < 1 / 256))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16))).exists
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 / 16 := hε.2
  have hrhs_simpl :
      (4 / (31 / 32 : ℝ)) * ε * w 0 * ‖WithLp.toLp 2 (meanShift μ μc 0)‖ *
        (2 * ‖WithLp.toLp 2 (groupCenterOffset w μ 0)‖ +
          w 0 * (31 / 32 : ℝ) * ‖WithLp.toLp 2 (meanShift μ μc 0)‖) *
        (1 + (1 : ℝ) / 1) = (1 / 64 : ℝ) * ε := by
    have hw0 : w 0 = 1 / 32 := by simp [w]
    have hδ0_norm : ‖WithLp.toLp 2 (groupCenterOffset w μ 0)‖ = 0 := by rw [hδ0]; simp
    have hsq : ‖WithLp.toLp 2 (meanShift μ μc 0)‖ * ‖WithLp.toLp 2 (meanShift μ μc 0)‖ = 2 := by
      rw [← sq, hΔ0_sq]
    rw [hw0, hδ0_norm]; nlinarith
  rw [hγ_eq, hρV, hlam₁, hlam_p, hrhs_simpl] at hbound
  set a : ℝ := (31 / 1024 : ℝ) * ε ^ 2
  set b : ℝ := (1 / 32 : ℝ) * ε * (1 - ε)
  have hBε : contamBetweenCov w μ μc ε = !![31 / 32 + a, a; a, a] := by
    rw [contamBetweenCov_singleClass w μ μc ε 0 hw_sum (fun j hj ↦ (hsingle j hj).1),
      ← mixtureBetweenCov_eq_sum_offset, hB_eq, hδ0, hΔ0]
    ext i l; fin_cases i <;> fin_cases l <;> simp [w, a] <;> ring
  have hWε_add : contamWithinCov w μ μc S S ε =
      mixtureWithinCov w S +
        (ε * (1 - ε) * w 0) • Matrix.vecMulVec (meanShift μ μc 0) (meanShift μ μc 0) :=
    eq_add_of_sub_eq' (contamWithinCov_sub_singleClass_eq_smul w μ μc S S ε 0 hsingle rfl)
  have hWε : contamWithinCov w μ μc S S ε = !![1 + b, b; b, 1 + b] := by
    rw [hWε_add, hW_eq, hΔ0]; ext i l; fin_cases i <;> fin_cases l <;> simp [w, b] <;> ring
  have hWε_pd : (contamWithinCov w μ μc S S ε).PosDef := by
    rw [hWε_add]
    have hvec : (Matrix.vecMulVec (meanShift μ μc 0) (meanShift μ μc 0)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (meanShift μ μc 0)
    exact hW.add_posSemidef
      (hvec.smul (mul_nonneg (mul_nonneg hε_pos.le (by linarith)) (hw_pos 0).le))
  set ρ' := Matrix.traceRatio (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S S ε) V'
  have hρ'_ge : (15 / 16 : ℝ) ≤ ρ' := by
    have hle := hV'.traceRatio_le eZeroMat_mem_stiefel
    have heval : Matrix.traceRatio (contamBetweenCov w μ μc ε) (contamWithinCov w μ μc S S ε)
        eZeroMat = (31 / 32 + a) / (1 + b) := by
      rw [Matrix.traceRatio_def, hBε, hWε]
      have hnum : (eZeroMatᵀ * !![31 / 32 + a, a; a, a] * eZeroMat).trace = 31 / 32 + a := by
        simp [Matrix.trace, Matrix.mul_apply, eZeroMat]
      have hden : (eZeroMatᵀ * !![1 + b, b; b, 1 + b] * eZeroMat).trace = 1 + b := by
        simp [Matrix.trace, Matrix.mul_apply, eZeroMat]
      rw [hnum, hden]
    have h1b_pos : 0 < 1 + b := by dsimp only [b]; nlinarith
    have hquot : (15 / 16 : ℝ) ≤ (31 / 32 + a) / (1 + b) := by
      rw [le_div_iff₀ h1b_pos]; dsimp only [a, b]; nlinarith
    exact hquot.trans (heval ▸ hle)
  have hWpos : ∀ U ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1),
      0 < (Uᵀ * contamWithinCov w μ μc S S ε * U).trace := fun U hU ↦
    Matrix.trace_transpose_mul_pos_of_posDef hWε_pd le_rfl hU
  set Hε := contamBetweenCov w μ μc ε - ρ' • contamWithinCov w μ μc S S ε
  have hHε_symm : Hε.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      (isSymm_contamBetweenCov w μ μc ε).eq,
      (isSymm_contamWithinCov w μ μc (fun j ↦ (hS_pd j).isHermitian.isSymm)
        (fun j ↦ (hS_pd j).isHermitian.isSymm) ε).eq]
  have hcompl := Matrix.orthonormalComplProjMat_mul_mul_eq_zero_of_isRayleighStiefelMax hHε_symm
    ((Matrix.isTraceRatioMax_iff_isRayleighStiefelMax hWpos).mp hV')
  have h1x1_zero : V'ᵀ * Hε * V' = 0 := by
    have htr : (V'ᵀ * Hε * V').trace = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
      dsimp only [ρ']
      rw [Matrix.traceRatio_def, div_mul_cancel₀ _ (hWpos V' hV'.mem_stiefelMatrixSet).ne',
        sub_self]
    ext i l; fin_cases i; fin_cases l; simpa [Matrix.trace, Fin.sum_univ_one] using htr
  have hHV'_zero : Hε * V' = 0 := by
    rw [mul_eq_complProj_mul_add_proj_mul Hε V', hcompl, h1x1_zero, Matrix.mul_zero, zero_add]
  have hrow1 : (a - ρ' * b) * V' 0 0 + (a - ρ' * (1 + b)) * V' 1 0 = 0 := by
    simpa [Hε, hBε, hWε, Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun hHV'_zero 1) 0
  have hv_le := abs_entry_le_spectralNorm_orthonormalProjMat_sub_eZero hV'.mem_stiefelMatrixSet
  have hv_ge := scalar_abs_v1_lower_bound hε_pos hε_lt
    (stiefel_fin_two_one_sq_add hV'.mem_stiefelMatrixSet) hρ'_ge hrow1
  linarith

end RepairedUpperBoundAndErrata

end Papers.arxiv_2211_08120
