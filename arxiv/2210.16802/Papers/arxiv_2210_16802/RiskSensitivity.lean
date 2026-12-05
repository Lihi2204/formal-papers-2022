module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2210_16802.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Threshold, Perturbed Covariance, and Risk-Sensitivity Divergence

This module formalizes the spectral threshold analysis, perturbed covariance $\tilde V_{t+1}$ and
its Woodbury expansion, risk-sensitivity divergence $\gamma(\tilde P_{t+1}, \theta_t)$, existence
and uniqueness of the Lagrange multiplier $\lambda_t = \theta_t^{-1}$, and repaired Proposition 1
of Shenglun Yi and Mattia Zorzi, *Robust fixed-lag smoothing under model perturbations*
(`arXiv:2210.16802v1`).

## Main declarations

* `Papers.arxiv_2210_16802.posDef_augH_mul_mul_transpose`,
  `Papers.arxiv_2210_16802.maxEigBlock`,
  `Papers.arxiv_2210_16802.posDef_inv_sub_smul_augH_iff`,
  `Papers.arxiv_2210_16802.posDef_inv_sub_smul_augH_iff_lt_inv`:
  largest eigenvalue $r(\tilde H \tilde P_{t+1} \tilde H^\top)$ and exact spectral threshold
  characterizing $\tilde P_{t+1}^{-1} - \theta \tilde H^\top \tilde H > 0$.
* `Papers.arxiv_2210_16802.perturbedCov`, `Papers.arxiv_2210_16802.posDef_perturbedCov`,
  `Papers.arxiv_2210_16802.perturbedCov_eq_woodbury`,
  `Papers.arxiv_2210_16802.le_perturbedCov`:
  perturbed covariance $\tilde V_{t+1}$, Woodbury expansion, and Loewner dominance.
* `Papers.arxiv_2210_16802.gammaDiv`, `Papers.arxiv_2210_16802.gammaBarRepaired`,
  `Papers.arxiv_2210_16802.gammaBarLiteral`,
  `Papers.arxiv_2210_16802.gammaDiv_eq_spectral_sum`,
  `Papers.arxiv_2210_16802.gammaDiv_eq_gammaBarRepaired`,
  `Papers.arxiv_2210_16802.hasDerivAt_gammaDiv`,
  `Papers.arxiv_2210_16802.hasDerivAt_gammaDiv_lambda`,
  `Papers.arxiv_2210_16802.strictMonoOn_gammaDiv`,
  `Papers.arxiv_2210_16802.strictAntiOn_gammaDiv_inv`,
  `Papers.arxiv_2210_16802.tendsto_gammaDiv_atTop_inv`,
  `Papers.arxiv_2210_16802.existsUnique_theta_gammaDiv_eq`,
  `Papers.arxiv_2210_16802.existsUnique_lambda_gammaDiv_eq`,
  `Papers.arxiv_2210_16802.proposition1_iff`,
  `Papers.arxiv_2210_16802.proposition1_existsUnique`,
  `Papers.arxiv_2210_16802.riskSensitivityTheta`,
  `Papers.arxiv_2210_16802.riskSensitivityLambda`:
  risk-sensitivity divergence, monotonicity, boundary blow-up, unique multiplier
  $\lambda_t = \theta_t^{-1}$, and repaired Proposition 1.

## Source correspondence

* Perturbed covariance and Woodbury identity (`Final-FI-D-21-01970.tex:421,542,655-659`):
  `perturbedCov`, `posDef_perturbedCov`, `perturbedCov_eq_woodbury`, `le_perturbedCov`.
* Risk-sensitivity divergence, derivative, limits, and unique solution
  (`Final-FI-D-21-01970.tex:422-425,543-570,590`):
  `gammaDiv`, `hasDerivAt_gammaDiv_lambda`, `strictMonoOn_gammaDiv`,
  `tendsto_gammaDiv_atTop_inv`, `existsUnique_theta_gammaDiv_eq`,
  `existsUnique_lambda_gammaDiv_eq`, `existsUnique_theta_gammaDiv_eq_zero`,
  `riskSensitivityTheta`, `riskSensitivityLambda`.
* Repaired Proposition 1 (`Final-FI-D-21-01970.tex:623-654`):
  `gammaBarRepaired`, `gammaBarLiteral`, `gammaDiv_eq_gammaBarRepaired`,
  `proposition1_iff`, `proposition1_existsUnique`.

## Formalization notes

Proposition 1 (`Final-FI-D-21-01970.tex:626-627`) prints $(P_{t+1}^{L,L} - \theta_t I)^{-1}$ in
the displayed definition of $\bar\gamma(P_{t+1}^{L,L}, \theta_t)$ instead of
$(P_{t+1}^{L,L} - \theta_t^{-1} I)^{-1}$, whereas its own proof (lines 639-650) and Algorithm 2
Step 21 (line 700) use $\Gamma_{t+1} = P_{t+1}^{L,L} - \theta_t^{-1} I_n$. This module formalizes
the repaired equivalence using `gammaBarRepaired` and defines `gammaBarLiteral` for the
counterexample in `Papers/arxiv_2210_16802/Examples.lean`.
-/

public section

open Filter Topology Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_16802

/-! ### Private Helpers -/

private lemma real_transpose_eq_of_isHermitian {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  ext i j
  simpa using (hA.apply j i).symm

private lemma isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA]

private lemma lt_inv_iff_mul_lt_one {a b : ℝ} (hb : 0 < b) : a < b⁻¹ ↔ a * b < 1 := by
  rw [← one_div, lt_div_iff₀ hb]

private lemma posSemidef_transpose_mul_self {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℝ) : (Aᵀ * A).PosSemidef := by
  classical
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosSemidef.one
  simpa [Matrix.one_mul, Matrix.conjTranspose_eq_transpose_of_trivial] using
    h1.conjTranspose_mul_mul_same A

private lemma dotProduct_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  calc x ⬝ᵥ (Aᵀ * A) *ᵥ x
      = x ⬝ᵥ Aᵀ *ᵥ (A *ᵥ x) := congrArg (x ⬝ᵥ ·) (Matrix.mulVec_mulVec x Aᵀ A).symm
    _ = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := Matrix.dotProduct_mulVec x Aᵀ (A *ᵥ x)
    _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]

private lemma eigenvectorBasis_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (i : ι) :
    (hQ.eigenvectorBasis i).ofLp ⬝ᵥ (hQ.eigenvectorBasis i).ofLp = 1 := by
  have hn := hQ.eigenvectorBasis.norm_eq_one i
  have hsq : ‖hQ.eigenvectorBasis i‖ ^ 2 =
      (hQ.eigenvectorBasis i).ofLp ⬝ᵥ (hQ.eigenvectorBasis i).ofLp := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [hn, one_pow] at hsq
  exact hsq.symm

private lemma dotProduct_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hsq : (⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫) ^ 2 ≤
      ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hnu : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hnv : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rwa [hinner, hnu, hnv] at hsq

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_mulVec_le_maxEigenvalue {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] {A : Matrix ι κ ℝ} (hQ : (A * Aᵀ).IsHermitian) (x : κ → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ hQ.maxEigenvalue * (x ⬝ᵥ x) := by
  classical
  set y : ι → ℝ := A *ᵥ x
  by_cases hy : y = 0
  · have hmax : 0 ≤ hQ.maxEigenvalue := by
      have hpsd : (A * Aᵀ).PosSemidef := by
        simpa [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosSemidef.one (n := κ) (R := ℝ)).mul_mul_conjTranspose_same A
      exact (hQ.posSemidef_iff_minEigenvalue_nonneg.mp hpsd).trans
        hQ.minEigenvalue_le_maxEigenvalue
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    simp only [hy, dotProduct_zero]
    exact mul_nonneg hmax hx
  · have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
    have hdot : y ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
      calc y ⬝ᵥ y = y ⬝ᵥ A *ᵥ x := rfl
        _ = (y ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec y A x
        _ = (Aᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
    have hAt : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A * Aᵀ) *ᵥ y := by
      calc (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = (y ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ y) := by rw [Matrix.mulVec_transpose]
        _ = y ⬝ᵥ A *ᵥ (Aᵀ *ᵥ y) := (Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y)).symm
        _ = y ⬝ᵥ (A * Aᵀ) *ᵥ y := by rw [Matrix.mulVec_mulVec]
    have hsq : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (hQ.maxEigenvalue * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by
      calc (y ⬝ᵥ y) * (y ⬝ᵥ y) = ((Aᵀ *ᵥ y) ⬝ᵥ x) ^ 2 := by rw [← sq, hdot]
        _ ≤ ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) * (x ⬝ᵥ x) := dotProduct_sq_le (Aᵀ *ᵥ y) x
        _ = (y ⬝ᵥ (A * Aᵀ) *ᵥ y) * (x ⬝ᵥ x) := by rw [hAt]
        _ ≤ (hQ.maxEigenvalue * (y ⬝ᵥ y)) * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right (hQ.dotProduct_le_maxEigenvalue_mul y)
              (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
        _ = (hQ.maxEigenvalue * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by ring
    exact le_of_mul_le_mul_right hsq hy_pos

private lemma posDef_one_sub_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (θ : ℝ) :
    (1 - θ • Q).PosDef ↔ θ * hQ.isHermitian.maxEigenvalue < 1 := by
  have hmax_pos : 0 < hQ.isHermitian.maxEigenvalue :=
    hQ.minEigenvalue_pos.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hHerm : (1 - θ • Q).IsHermitian :=
    Matrix.isHermitian_one.sub (isHermitian_smul_real hQ.isHermitian θ)
  by_cases hθ : θ ≤ 0
  · have hpd : (1 - θ • Q).PosDef := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact Matrix.PosDef.one.add_posSemidef (hQ.posSemidef.smul (neg_nonneg.mpr hθ))
    have hlt : θ * hQ.isHermitian.maxEigenvalue < 1 :=
      (mul_nonpos_of_nonpos_of_nonneg hθ hmax_pos.le).trans_lt zero_lt_one
    exact ⟨fun _ ↦ hlt, fun _ ↦ hpd⟩
  · push Not at hθ
    constructor
    · intro hpd
      obtain ⟨i, hi⟩ := hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      set v : ι → ℝ := (hQ.isHermitian.eigenvectorBasis i).ofLp
      have hv_norm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hQ.isHermitian i
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        rw [h0, dotProduct_zero] at hv_norm; exact zero_ne_one hv_norm
      have hQv : Q *ᵥ v = hQ.isHermitian.maxEigenvalue • v := by
        rw [← hi]; exact hQ.isHermitian.mulVec_eigenvectorBasis i
      have hpos := hpd.dotProduct_mulVec_pos hv_ne
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        hQv, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hpos
      linarith
    · intro hlt
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
      have hx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
      have hquad := hQ.isHermitian.dotProduct_le_maxEigenvalue_mul x
      have hrew : star x ⬝ᵥ (1 - θ • Q) *ᵥ x = x ⬝ᵥ x - θ * (x ⬝ᵥ Q *ᵥ x) := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      rw [hrew]
      nlinarith

private lemma scalar_gamma_nonneg {u : ℝ} (hu : u < 1) :
    0 ≤ u / (1 - u) + Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hlog : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hrew : u / (1 - u) = (1 - u)⁻¹ - 1 := by field_simp; ring
  linarith

private lemma scalar_gamma_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    a / (1 - a) + Real.log (1 - a) < b / (1 - b) + Real.log (1 - b) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hratio_gt : 1 < (1 - a) / (1 - b) := (one_lt_div h1b).mpr (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hratio_gt) hratio_gt.ne'
  rw [Real.log_div h1a.ne' h1b.ne'] at hlog
  have hstep1 : (1 - a) / (1 - b) - 1 = (b - a) / (1 - b) := by field_simp; ring
  have hstep2 : b / (1 - b) - a / (1 - a) = (b - a) / ((1 - b) * (1 - a)) := by
    field_simp; ring
  have hstep3 : (b - a) / (1 - b) ≤ (b - a) / ((1 - b) * (1 - a)) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos h1b h1a) (by nlinarith)
  linarith

private lemma scalar_gamma_lower_bound {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t⁻¹ - 1) ^ 2 ≤ (1 - t) / t + Real.log t := by
  set s : ℝ := Real.sqrt t⁻¹
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr ht)
  have hs_sq : s ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
  have hlog_s : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  have hlog_t : Real.log t = -(2 * Real.log s) := by
    have h1 : Real.log t⁻¹ = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    rw [Real.log_inv] at h1
    linarith
  have hdiv : (1 - t) / t = s ^ 2 - 1 := by rw [hs_sq]; field_simp
  rw [hdiv, hlog_t]
  nlinarith

/-! ### 1. Largest Eigenvalue and Spectral Threshold -/

/-- The `(L, L)` principal block `P_{t+1}^{L,L}` of a positive-definite augmented covariance
matrix `P` is positive definite. -/
theorem posDef_blockOf_last {L n : ℕ} {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    (blockOf P (Fin.last L) (Fin.last L)).PosDef := by
  have hinj : Function.Injective (fun a : Fin n ↦ (Fin.last L, a)) := fun _ _ h ↦ by
    simpa using h
  have hsub : blockOf P (Fin.last L) (Fin.last L) =
      P.submatrix (fun a : Fin n ↦ (Fin.last L, a)) (fun b : Fin n ↦ (Fin.last L, b)) := by
    ext a b; simp [blockOf_apply]
  rw [hsub]
  exact hP.submatrix hinj

/-- `H̃ * P * H̃ᵀ` is positive definite whenever `P` is positive definite. -/
theorem posDef_augH_mul_mul_transpose {L n : ℕ}
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    (augH L n * P * (augH L n)ᵀ).PosDef := by
  rw [augH_mul_mul_transpose]
  exact posDef_blockOf_last hP

/-- Largest eigenvalue `r(H̃ P H̃ᵀ)` of the `(L, L)` lag-`L` block of a positive-definite
augmented covariance matrix `P`. -/
noncomputable def maxEigBlock {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (hP : P.PosDef) : ℝ :=
  (posDef_augH_mul_mul_transpose hP).isHermitian.maxEigenvalue

/-- Defining equation for `maxEigBlock`. -/
theorem maxEigBlock_def {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (hP : P.PosDef) :
    maxEigBlock P hP = (posDef_augH_mul_mul_transpose hP).isHermitian.maxEigenvalue := by rfl

/-- `maxEigBlock P hP` is strictly positive whenever `P` is positive definite and `n ≠ 0`. -/
theorem maxEigBlock_pos {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    0 < maxEigBlock P hP :=
  (posDef_augH_mul_mul_transpose hP).minEigenvalue_pos.trans_le
    (posDef_augH_mul_mul_transpose hP).isHermitian.minEigenvalue_le_maxEigenvalue

/-- Spectral threshold for `1 - θ • (H̃ P H̃ᵀ)`: positive definite iff `θ * r(H̃ P H̃ᵀ) < 1`. -/
theorem posDef_one_sub_smul_augH_mul_iff {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) (θ : ℝ) :
    (1 - θ • (augH L n * P * (augH L n)ᵀ)).PosDef ↔ θ * maxEigBlock P hP < 1 :=
  posDef_one_sub_smul_iff (posDef_augH_mul_mul_transpose hP) θ

/-- Exact spectral threshold for the perturbed precision matrix:
`P⁻¹ - θ • (H̃ᵀ H̃) > 0` if and only if `θ * r(H̃ P H̃ᵀ) < 1`. -/
theorem posDef_inv_sub_smul_augH_iff {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) (θ : ℝ) :
    (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)).PosDef ↔ θ * maxEigBlock P hP < 1 := by
  have hQ := posDef_augH_mul_mul_transpose hP
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  by_cases hθ : θ ≤ 0
  · have hpd : (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)).PosDef := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hP.inv.add_posSemidef ((posSemidef_transpose_mul_self (augH L n)).smul (by linarith))
    have hlt : θ * maxEigBlock P hP < 1 :=
      (mul_nonpos_of_nonpos_of_nonneg hθ hmax_pos.le).trans_lt zero_lt_one
    exact ⟨fun _ ↦ hlt, fun _ ↦ hpd⟩
  · push Not at hθ
    rw [hP.posDef_inv_sub_smul_iff ((augH L n)ᵀ * augH L n) θ]
    set S : Matrix (AugIdx L n) (AugIdx L n) ℝ := CFC.sqrt P
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
    have hS_symm : Sᵀ = S := real_transpose_eq_of_isHermitian hS_psd.isHermitian
    have hS_sq : S * Sᵀ = P := hP.posSemidef.sqrt_mul_transpose_sqrt
    set A : Matrix (Fin n) (AugIdx L n) ℝ := augH L n * S
    have hAtA : S * ((augH L n)ᵀ * augH L n) * S = Aᵀ * A := by
      simp only [A, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
    have hAAt : A * Aᵀ = augH L n * P * (augH L n)ᵀ := by
      calc A * Aᵀ = augH L n * (S * Sᵀ) * (augH L n)ᵀ := by
            simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = augH L n * P * (augH L n)ᵀ := by rw [hS_sq]
    rw [hAtA]
    have hHerm : (1 - θ • (Aᵀ * A)).IsHermitian :=
      Matrix.isHermitian_one.sub
        (isHermitian_smul_real (posSemidef_transpose_mul_self A).isHermitian θ)
    constructor
    · intro hpd
      obtain ⟨i, hi⟩ := hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      set v : Fin n → ℝ := (hQ.isHermitian.eigenvectorBasis i).ofLp
      have hv_norm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hQ.isHermitian i
      have hQv : (augH L n * P * (augH L n)ᵀ) *ᵥ v = maxEigBlock P hP • v := by
        rw [maxEigBlock_def, ← hi]
        exact hQ.isHermitian.mulVec_eigenvectorBasis i
      set x : AugIdx L n → ℝ := Aᵀ *ᵥ v
      have hAx : A *ᵥ x = maxEigBlock P hP • v := by
        calc A *ᵥ x = (A * Aᵀ) *ᵥ v := Matrix.mulVec_mulVec v A Aᵀ
          _ = maxEigBlock P hP • v := by rw [hAAt, hQv]
      have hx_norm : x ⬝ᵥ x = maxEigBlock P hP := by
        calc x ⬝ᵥ x = (v ᵥ* A) ⬝ᵥ x := congrArg (· ⬝ᵥ x) (Matrix.mulVec_transpose A v)
          _ = v ⬝ᵥ A *ᵥ x := (Matrix.dotProduct_mulVec v A x).symm
          _ = v ⬝ᵥ (maxEigBlock P hP • v) := by rw [hAx]
          _ = maxEigBlock P hP := by rw [dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, dotProduct_zero] at hx_norm; exact hmax_pos.ne hx_norm
      have hpos := hpd.dotProduct_mulVec_pos hx_ne
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self A x,
        hx_norm, hAx, smul_dotProduct, hv_norm, mul_one] at hpos
      nlinarith
    · intro hlt
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
      have hx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
      have hAAt_herm : (A * Aᵀ).IsHermitian := hAAt ▸ hQ.isHermitian
      have hcongr : hAAt_herm.maxEigenvalue = maxEigBlock P hP := by
        have h2 := Matrix.IsHermitian.minEigenvalue_congr (congrArg Neg.neg hAAt)
          hAAt_herm.neg hQ.isHermitian.neg
        rw [hAAt_herm.minEigenvalue_neg, hQ.isHermitian.minEigenvalue_neg, neg_inj] at h2
        rw [maxEigBlock_def]
        exact h2
      have hbound : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ maxEigBlock P hP * (x ⬝ᵥ x) :=
        hcongr ▸ dotProduct_mulVec_le_maxEigenvalue hAAt_herm x
      have hquad : star x ⬝ᵥ (1 - θ • (Aᵀ * A)) *ᵥ x =
          x ⬝ᵥ x - θ * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self A x]
      rw [hquad]
      nlinarith

/-- Reciprocal form of the spectral threshold:
`P⁻¹ - θ • (H̃ᵀ H̃) > 0` if and only if `θ < (maxEigBlock P hP)⁻¹`. -/
theorem posDef_inv_sub_smul_augH_iff_lt_inv {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) (θ : ℝ) :
    (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)).PosDef ↔ θ < (maxEigBlock P hP)⁻¹ :=
  (posDef_inv_sub_smul_augH_iff hP θ).trans (lt_inv_iff_mul_lt_one (maxEigBlock_pos hP)).symm

/-! ### 2. Perturbed Covariance `Ṽ_{t+1}` and Woodbury Expansion -/

/-- Perturbed augmented error covariance `Ṽ_{t+1} = (P̃_{t+1}⁻¹ - θ H̃ᵀ H̃)⁻¹`. -/
noncomputable def perturbedCov {L n : ℕ}
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  (P⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹

/-- Defining equation for `perturbedCov`. -/
theorem perturbedCov_def {L n : ℕ}
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    perturbedCov P θ = (P⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ := by rfl

/-- At `θ = 0`, the perturbed covariance reduces to `P` when `P > 0`. -/
theorem perturbedCov_zero {L n : ℕ} {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    perturbedCov P 0 = P := by
  rw [perturbedCov_def, zero_smul, sub_zero]
  exact Matrix.nonsing_inv_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')

/-- Positive definiteness of `Ṽ_{t+1}` below the spectral threshold `θ * r(H̃ P H̃ᵀ) < 1`. -/
theorem posDef_perturbedCov {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    (perturbedCov P θ).PosDef :=
  ((posDef_inv_sub_smul_augH_iff hP θ).mpr hθ).inv

/-- Negative definiteness of `Γ = H̃ P H̃ᵀ - θ⁻¹ I` when `0 < θ` and `θ * r(H̃ P H̃ᵀ) < 1`. -/
theorem posDef_neg_gammaMatrix {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ * maxEigBlock P hP < 1) :
    (-(augH L n * P * (augH L n)ᵀ - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
  have h1 : (1 - θ • (augH L n * P * (augH L n)ᵀ)).PosDef :=
    (posDef_one_sub_smul_augH_mul_iff hP θ).mpr hθ
  have hrew : -(augH L n * P * (augH L n)ᵀ - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      θ⁻¹ • (1 - θ • (augH L n * P * (augH L n)ᵀ)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hθ0.ne', one_smul, neg_sub]
  rw [hrew]
  exact h1.smul (inv_pos.mpr hθ0)

/-- Invertibility of `Γ = H̃ P H̃ᵀ - θ⁻¹ I` when `0 < θ` and `θ * r(H̃ P H̃ᵀ) < 1`. -/
theorem isUnit_gammaMatrix {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ * maxEigBlock P hP < 1) :
    IsUnit (augH L n * P * (augH L n)ᵀ - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  simpa using (posDef_neg_gammaMatrix hP hθ0 hθ).isUnit.neg

/-- Woodbury expansion of the perturbed covariance:
`Ṽ_{t+1} = P̃_{t+1} - P̃_{t+1} H̃ᵀ (H̃ P̃_{t+1} H̃ᵀ - θ⁻¹ I)⁻¹ H̃ P̃_{t+1}`. -/
theorem perturbedCov_eq_woodbury {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ * maxEigBlock P hP < 1) :
    perturbedCov P θ =
      P - P * (augH L n)ᵀ *
        (augH L n * P * (augH L n)ᵀ - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        augH L n * P := by
  set Q : Matrix (Fin n) (Fin n) ℝ := augH L n * P * (augH L n)ᵀ
  set Γ : Matrix (Fin n) (Fin n) ℝ := Q - θ⁻¹ • 1
  have hPinv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hΓinv : Γ * Γ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp (isUnit_gammaMatrix hP hθ0 hθ))
  have hQ_eq : Q = Γ + θ⁻¹ • 1 := (sub_add_cancel Q (θ⁻¹ • 1)).symm
  rw [perturbedCov_def]
  refine Matrix.inv_eq_right_inv ?_
  have hterm :
      θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)) =
        θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by
    have hmid : augH L n * P * (augH L n)ᵀ * Γ⁻¹ = 1 + θ⁻¹ • Γ⁻¹ := by
      calc augH L n * P * (augH L n)ᵀ * Γ⁻¹ = (Γ + θ⁻¹ • 1) * Γ⁻¹ := by rw [← hQ_eq]
        _ = 1 + θ⁻¹ • Γ⁻¹ := by rw [Matrix.add_mul, hΓinv, Matrix.smul_mul, Matrix.one_mul]
    calc θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P))
        = θ • ((augH L n)ᵀ * ((augH L n * P * (augH L n)ᵀ * Γ⁻¹) * (augH L n * P))) := by
          simp only [Matrix.mul_assoc]
      _ = θ • ((augH L n)ᵀ * ((1 + θ⁻¹ • Γ⁻¹) * (augH L n * P))) := by rw [hmid]
      _ = θ • ((augH L n)ᵀ * (augH L n * P)) +
            (θ * θ⁻¹) • ((augH L n)ᵀ * (Γ⁻¹ * (augH L n * P))) := by
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_smul, smul_add, smul_smul]
      _ = θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by
          rw [mul_inv_cancel₀ hθ0.ne', one_smul]; simp only [Matrix.mul_assoc]
  have h1 : P⁻¹ * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P) =
      (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by
    calc P⁻¹ * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)
        = (P⁻¹ * P) * ((augH L n)ᵀ * Γ⁻¹ * augH L n * P) := by simp only [Matrix.mul_assoc]
      _ = (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by rw [hPinv, Matrix.one_mul]
  calc (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)) * (P - P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)
      = (P⁻¹ * P - P⁻¹ * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)) -
          (θ • ((augH L n)ᵀ * augH L n * P) -
            θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P))) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul]; abel
    _ = (1 - (augH L n)ᵀ * Γ⁻¹ * augH L n * P) -
          (θ • ((augH L n)ᵀ * augH L n * P) -
            (θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P)) := by
        rw [hPinv, h1, hterm]
    _ = 1 := by abel

/-- For `0 ≤ θ` below the spectral threshold, `Ṽ_{t+1} - P̃_{t+1}` is positive semidefinite. -/
theorem perturbedCov_sub_posSemidef {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ * maxEigBlock P hP < 1) :
    (perturbedCov P θ - P).PosSemidef := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · rw [perturbedCov_zero hP, sub_self]
    exact Matrix.PosSemidef.zero
  · rw [perturbedCov_eq_woodbury hP hpos hθ]
    set Γ : Matrix (Fin n) (Fin n) ℝ := augH L n * P * (augH L n)ᵀ - θ⁻¹ • 1
    have hneg_inv : (-Γ)⁻¹.PosDef := (posDef_neg_gammaMatrix hP hpos hθ).inv
    have hΓ_det : IsUnit Γ.det :=
      (Matrix.isUnit_iff_isUnit_det Γ).mp (isUnit_gammaMatrix hP hpos hθ)
    have hinv_neg : (-Γ)⁻¹ = -Γ⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv Γ hΓ_det]
    have hP_symm : Pᵀ = P := real_transpose_eq_of_isHermitian hP.isHermitian
    have hneg_eq : -(P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P) =
        (P * (augH L n)ᵀ) * (-Γ)⁻¹ * (P * (augH L n)ᵀ)ᴴ := by
      rw [hinv_neg, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP_symm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hsub : P - P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P - P =
        -(P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P) := by abel
    rw [hsub, hneg_eq]
    exact hneg_inv.posSemidef.mul_mul_conjTranspose_same (P * (augH L n)ᵀ)

/-- Loewner order dominance `P̃_{t+1} ≤ Ṽ_{t+1}` for `0 ≤ θ` below the spectral threshold. -/
theorem le_perturbedCov {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ * maxEigBlock P hP < 1) :
    P ≤ perturbedCov P θ :=
  Matrix.le_iff.mpr (perturbedCov_sub_posSemidef hP hθ0 hθ)

/-! ### 3. Risk-Sensitivity Divergence `γ`, Repaired Proposition 1, and Unique `θ_t`/`λ_t` -/

/-- Risk-sensitivity KL divergence `γ(P̃_{t+1}, θ)`. -/
noncomputable def gammaDiv {L n : ℕ}
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) : ℝ :=
  2⁻¹ * (((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ - 1).trace +
    Real.log (1 - θ • ((augH L n)ᵀ * augH L n * P)).det)

/-- Defining equation for `gammaDiv`. -/
theorem gammaDiv_def {L n : ℕ}
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    gammaDiv P θ =
      2⁻¹ * (((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ - 1).trace +
        Real.log (1 - θ • ((augH L n)ᵀ * augH L n * P)).det) := by rfl

/-- At `θ = 0`, `gammaDiv P 0 = 0`. -/
@[simp]
theorem gammaDiv_zero {L n : ℕ} (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    gammaDiv P 0 = 0 := by
  simp [gammaDiv_def]

/-- Reduced `n × n` risk-sensitivity divergence `γ̄(Q, θ)` in the repaired form using
`Γ = Q - θ⁻¹ I`. -/
noncomputable def gammaBarRepaired {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : ℝ :=
  -2⁻¹ * ((Q * (Q - θ⁻¹ • 1)⁻¹).trace + Real.log (1 - Q * (Q - θ⁻¹ • 1)⁻¹).det)

/-- Defining equation for `gammaBarRepaired`. -/
theorem gammaBarRepaired_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    gammaBarRepaired Q θ =
      -2⁻¹ * ((Q * (Q - θ⁻¹ • 1)⁻¹).trace + Real.log (1 - Q * (Q - θ⁻¹ • 1)⁻¹).det) := by rfl

/-- Literal displayed expression for `γ̄(Q, θ)` using `Q - θ I` instead of `Q - θ⁻¹ I`,
recorded for the display discrepancy counterexample. -/
noncomputable def gammaBarLiteral {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : ℝ :=
  -2⁻¹ * ((Q * (Q - θ • 1)⁻¹).trace + Real.log (1 - Q * (Q - θ • 1)⁻¹).det)

/-- Defining equation for `gammaBarLiteral`. -/
theorem gammaBarLiteral_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    gammaBarLiteral Q θ =
      -2⁻¹ * ((Q * (Q - θ • 1)⁻¹).trace + Real.log (1 - Q * (Q - θ • 1)⁻¹).det) := by rfl

/-- Explicit inverse `(I - θ H̃ᵀ H̃ P)⁻¹ = I + θ H̃ᵀ (I - θ H̃ P H̃ᵀ)⁻¹ H̃ P`. -/
theorem inv_one_sub_smul_augH_mul {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    (1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ =
      1 + θ • ((augH L n)ᵀ * (1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * augH L n * P) := by
  set Q : Matrix (Fin n) (Fin n) ℝ := augH L n * P * (augH L n)ᵀ
  have h1Q : (1 - θ • Q).PosDef := (posDef_one_sub_smul_augH_mul_iff hP θ).mpr hθ
  have h1Q_mul : (1 - θ • Q) * (1 - θ • Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h1Q.det_pos.ne')
  refine Matrix.inv_eq_right_inv ?_
  have hmid :
      θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P) -
        θ • ((augH L n)ᵀ * augH L n * P *
          (θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P))) =
      θ • ((augH L n)ᵀ * augH L n * P) := by
    have hpull :
        θ • ((augH L n)ᵀ * augH L n * P *
          (θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P))) =
        θ • ((augH L n)ᵀ * ((θ • Q) * (1 - θ • Q)⁻¹) * augH L n * P) := by
      simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hpull]
    calc θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P) -
          θ • ((augH L n)ᵀ * ((θ • Q) * (1 - θ • Q)⁻¹) * augH L n * P)
        = θ • ((augH L n)ᵀ * (((1 : Matrix (Fin n) (Fin n) ℝ) - θ • Q) * (1 - θ • Q)⁻¹) *
            augH L n * P) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, smul_sub]
      _ = θ • ((augH L n)ᵀ * augH L n * P) := by rw [h1Q_mul, Matrix.mul_one]
  calc (1 - θ • ((augH L n)ᵀ * augH L n * P)) *
        (1 + θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P))
      = 1 + (θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P) -
          θ • ((augH L n)ᵀ * augH L n * P *
            (θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P)))) -
          θ • ((augH L n)ᵀ * augH L n * P) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul]
        abel
    _ = 1 := by rw [hmid, add_sub_cancel_right]

/-- Determinant reduction `det(I - θ H̃ᵀ H̃ P) = det(I - θ H̃ P H̃ᵀ)` by Weinstein–Aronszajn. -/
theorem det_one_sub_smul_augH_mul {L n : ℕ}
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    (1 - θ • ((augH L n)ᵀ * augH L n * P)).det =
      (1 - θ • (augH L n * P * (augH L n)ᵀ)).det := by
  have h1 : θ • ((augH L n)ᵀ * augH L n * P) = (θ • (augH L n)ᵀ) * (augH L n * P) := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : θ • (augH L n * P * (augH L n)ᵀ) = (augH L n * P) * (θ • (augH L n)ᵀ) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [h1, h2]
  exact Matrix.det_one_sub_mul_comm (θ • (augH L n)ᵀ) (augH L n * P)

/-- Positivity of `det(I - θ H̃ᵀ H̃ P)` below the spectral threshold. -/
theorem det_one_sub_smul_augH_mul_pos {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    0 < (1 - θ • ((augH L n)ᵀ * augH L n * P)).det := by
  rw [det_one_sub_smul_augH_mul]
  exact ((posDef_one_sub_smul_augH_mul_iff hP θ).mpr hθ).det_pos

private lemma trace_inv_one_sub_smul_augH_sub_one {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    ((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ - 1).trace =
      θ * ((1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * (augH L n * P * (augH L n)ᵀ)).trace := by
  rw [inv_one_sub_smul_augH_mul hP hθ, add_sub_cancel_left, Matrix.trace_smul, smul_eq_mul]
  congr 1
  calc ((augH L n)ᵀ * (1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * augH L n * P).trace
      = ((augH L n)ᵀ * ((1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * (augH L n * P))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * (augH L n * P) * (augH L n)ᵀ).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((1 - θ • (augH L n * P * (augH L n)ᵀ))⁻¹ * (augH L n * P * (augH L n)ᵀ)).trace := by
        simp only [Matrix.mul_assoc]

private lemma inv_one_sub_smul_spectral {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {θ : ℝ}
    (hθ : θ * hQ.isHermitian.maxEigenvalue < 1) :
    let U : Matrix (Fin n) (Fin n) ℝ := hQ.isHermitian.eigenvectorUnitary
    let d : Fin n → ℝ := hQ.isHermitian.eigenvalues
    (1 - θ • Q) = U * Matrix.diagonal (fun i ↦ 1 - θ * d i) * star U ∧
    (1 - θ • Q)⁻¹ * Q = U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U ∧
    ∀ i : Fin n, 0 < 1 - θ * d i := by
  intro U d
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal d * star U := by
    have hs := hQ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, d, Function.comp_def] using hs
  have hpos : ∀ i : Fin n, 0 < 1 - θ * d i := fun i ↦ by
    have hdi_pos : 0 < d i := hQ.eigenvalues_pos i
    have hdi_le : d i ≤ hQ.isHermitian.maxEigenvalue :=
      hQ.isHermitian.eigenvalues_le_maxEigenvalue i
    by_cases hθ0 : 0 ≤ θ <;> nlinarith
  have h1Q : 1 - θ • Q = U * Matrix.diagonal (fun i ↦ 1 - θ * d i) * star U := by
    calc 1 - θ • Q = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U -
          θ • (U * Matrix.diagonal d * star U) := by
          rw [Matrix.mul_one, hUU, ← hspec]
      _ = U * (1 - θ • Matrix.diagonal d) * star U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun i ↦ 1 - θ * d i) * star U := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hinv : (1 - θ • Q)⁻¹ = U * Matrix.diagonal (fun i ↦ (1 - θ * d i)⁻¹) * star U := by
    rw [h1Q]
    refine Matrix.inv_eq_right_inv ?_
    calc U * Matrix.diagonal (fun i ↦ 1 - θ * d i) * star U *
          (U * Matrix.diagonal (fun i ↦ (1 - θ * d i)⁻¹) * star U)
        = U * (Matrix.diagonal (fun i ↦ 1 - θ * d i) * (star U * U) *
            Matrix.diagonal (fun i ↦ (1 - θ * d i)⁻¹)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U := by
          rw [hUsU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hpos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hprod : (1 - θ • Q)⁻¹ * Q = U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U := by
    calc (1 - θ • Q)⁻¹ * Q
        = U * (Matrix.diagonal (fun i ↦ (1 - θ * d i)⁻¹) * (star U * U) *
            Matrix.diagonal d) * star U := by
          rw [hinv, hspec]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U := by
          rw [hUsU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  exact ⟨h1Q, hprod, hpos⟩

/-- Spectral sum representation of `gammaDiv P θ` in terms of the positive eigenvalues of
`H̃ P H̃ᵀ`. -/
theorem gammaDiv_eq_spectral_sum {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    gammaDiv P θ =
      2⁻¹ * ∑ i : Fin n,
        (θ * (posDef_augH_mul_mul_transpose hP).isHermitian.eigenvalues i /
            (1 - θ * (posDef_augH_mul_mul_transpose hP).isHermitian.eigenvalues i) +
          Real.log (1 - θ * (posDef_augH_mul_mul_transpose hP).isHermitian.eigenvalues i)) := by
  set Q := augH L n * P * (augH L n)ᵀ
  have hQ := posDef_augH_mul_mul_transpose hP
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hQ.isHermitian.eigenvectorUnitary
  set d : Fin n → ℝ := hQ.isHermitian.eigenvalues
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  obtain ⟨h1Q, hprod, hpos⟩ := inv_one_sub_smul_spectral hQ hθ
  have hdet : (1 - θ • Q).det = ∏ i : Fin n, (1 - θ * d i) := by
    rw [h1Q, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hlog : Real.log (1 - θ • ((augH L n)ᵀ * augH L n * P)).det =
      ∑ i : Fin n, Real.log (1 - θ * d i) := by
    rw [det_one_sub_smul_augH_mul, hdet, Real.log_prod fun i _ ↦ (hpos i).ne']
  have htr : ((1 - θ • Q)⁻¹ * Q).trace = ∑ i : Fin n, d i / (1 - θ * d i) := by
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUsU, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [gammaDiv_def, trace_inv_one_sub_smul_augH_sub_one hP hθ, htr, hlog, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc]

/-- `gammaDiv P θ` is nonnegative below the spectral threshold. -/
theorem gammaDiv_nonneg {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    0 ≤ gammaDiv P θ := by
  rw [gammaDiv_eq_spectral_sum hP hθ]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  have hpos := (inv_one_sub_smul_spectral (posDef_augH_mul_mul_transpose hP) hθ).2.2 i
  exact scalar_gamma_nonneg (by linarith)

/-- Exact algebraic equivalence between `gammaDiv P θ` and the repaired reduced divergence
`gammaBarRepaired (blockOf P (Fin.last L) (Fin.last L)) θ`. -/
theorem gammaDiv_eq_gammaBarRepaired {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ * maxEigBlock P hP < 1) :
    gammaDiv P θ = gammaBarRepaired (blockOf P (Fin.last L) (Fin.last L)) θ := by
  set Q : Matrix (Fin n) (Fin n) ℝ := augH L n * P * (augH L n)ᵀ
  set Γ : Matrix (Fin n) (Fin n) ℝ := Q - θ⁻¹ • 1
  have hQ_eq : blockOf P (Fin.last L) (Fin.last L) = Q := (augH_mul_mul_transpose P).symm
  have hΓ_mul : Γ * Γ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp (isUnit_gammaMatrix hP hθ0 hθ))
  have hinv_eq : (1 - θ • Q)⁻¹ = -(θ⁻¹ • Γ⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hfac : (1 : Matrix (Fin n) (Fin n) ℝ) - θ • Q = (-θ) • Γ := by
      rw [show Γ = Q - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl, smul_sub, neg_smul,
        smul_smul, neg_mul, mul_inv_cancel₀ hθ0.ne', neg_smul, one_smul, sub_neg_eq_add,
        add_comm, sub_eq_add_neg]
    rw [hfac, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hΓ_mul, neg_mul,
      neg_smul, neg_neg, mul_inv_cancel₀ hθ0.ne', one_smul]
  have htr : θ * ((1 - θ • Q)⁻¹ * Q).trace = -(Q * Γ⁻¹).trace := by
    rw [hinv_eq, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      mul_neg, ← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul, Matrix.trace_mul_comm]
  have hmat : 1 - Q * Γ⁻¹ = (1 - θ • Q)⁻¹ := by
    rw [hinv_eq]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - Q * Γ⁻¹
        = Γ * Γ⁻¹ - Q * Γ⁻¹ := by rw [hΓ_mul]
      _ = (Γ - Q) * Γ⁻¹ := (Matrix.sub_mul Γ Q Γ⁻¹).symm
      _ = (-(θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) * Γ⁻¹ := by congr 1; simp only [Γ]; abel
      _ = -(θ⁻¹ • Γ⁻¹) := by rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul]
  have hdet : Real.log (1 - Q * Γ⁻¹).det = -Real.log (1 - θ • Q).det := by
    rw [hmat, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [gammaDiv_def, trace_inv_one_sub_smul_augH_sub_one hP hθ, det_one_sub_smul_augH_mul,
    htr, hQ_eq, gammaBarRepaired_def, hdet]
  ring

private lemma trace_sq_resolvent_eq_spectral_sum {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    (((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ * ((augH L n)ᵀ * augH L n * P)) ^ 2).trace =
      ∑ i : Fin n,
        ((posDef_augH_mul_mul_transpose hP).isHermitian.eigenvalues i /
          (1 - θ * (posDef_augH_mul_mul_transpose hP).isHermitian.eigenvalues i)) ^ 2 := by
  set Q := augH L n * P * (augH L n)ᵀ
  have hQ := posDef_augH_mul_mul_transpose hP
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hQ.isHermitian.eigenvectorUnitary
  set d : Fin n → ℝ := hQ.isHermitian.eigenvalues
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  obtain ⟨_, hdiag, _⟩ := inv_one_sub_smul_spectral hQ hθ
  have h1Q : (1 - θ • Q).PosDef := (posDef_one_sub_smul_augH_mul_iff hP θ).mpr hθ
  have h1Q_mul : (1 - θ • Q)⁻¹ * (1 - θ • Q) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h1Q.det_pos.ne')
  have hB : (1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ * ((augH L n)ᵀ * augH L n * P) =
      (augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P := by
    rw [inv_one_sub_smul_augH_mul hP hθ, Matrix.add_mul, Matrix.one_mul]
    have h1 : (1 - θ • Q)⁻¹ * (θ • Q) = (1 - θ • Q)⁻¹ - 1 := by
      have hsub : (1 - θ • Q)⁻¹ * (1 - (1 - θ • Q)) = (1 - θ • Q)⁻¹ - 1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, h1Q_mul]
      simpa only [sub_sub_cancel] using hsub
    have h2 : θ • ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P) *
          ((augH L n)ᵀ * augH L n * P) =
        (augH L n)ᵀ * ((1 - θ • Q)⁻¹ * (θ • Q)) * augH L n * P := by
      simp only [Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h2, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
    abel
  have hsq : (((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ * ((augH L n)ᵀ * augH L n * P)) ^ 2).trace =
      (((1 - θ • Q)⁻¹ * Q) * ((1 - θ • Q)⁻¹ * Q)).trace := by
    rw [sq, hB]
    calc ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P *
          ((augH L n)ᵀ * (1 - θ • Q)⁻¹ * augH L n * P)).trace
        = ((augH L n)ᵀ * ((1 - θ • Q)⁻¹ * Q * (1 - θ • Q)⁻¹ * augH L n * P)).trace := by
          simp only [Q, Matrix.mul_assoc]
      _ = ((1 - θ • Q)⁻¹ * Q * (1 - θ • Q)⁻¹ * augH L n * P * (augH L n)ᵀ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (((1 - θ • Q)⁻¹ * Q) * ((1 - θ • Q)⁻¹ * Q)).trace := by
          simp only [Q, Matrix.mul_assoc]
  rw [hsq, hdiag]
  have hprod :
      U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U *
        (U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U) =
      U * Matrix.diagonal (fun i ↦ (d i / (1 - θ * d i)) ^ 2) * star U := by
    calc U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U *
          (U * Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * star U)
        = U * (Matrix.diagonal (fun i ↦ d i / (1 - θ * d i)) * (star U * U) *
            Matrix.diagonal (fun i ↦ d i / (1 - θ * d i))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i / (1 - θ * d i)) ^ 2) * star U := by
          rw [hUsU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUsU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Derivative of `θ ↦ gammaDiv P θ` on `(-∞, r(H̃ P H̃ᵀ)⁻¹)`. -/
theorem hasDerivAt_gammaDiv {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock P hP < 1) :
    HasDerivAt (gammaDiv P)
      (2⁻¹ * θ * (((1 - θ • ((augH L n)ᵀ * augH L n * P))⁻¹ *
        ((augH L n)ᵀ * augH L n * P)) ^ 2).trace) θ := by
  have hQ := posDef_augH_mul_mul_transpose hP
  set d : Fin n → ℝ := hQ.isHermitian.eigenvalues
  have hpos := (inv_one_sub_smul_spectral hQ hθ).2.2
  have hopen : IsOpen {s : ℝ | s * maxEigBlock P hP < 1} :=
    isOpen_lt (continuous_id.mul continuous_const) continuous_const
  have heq : gammaDiv P =ᶠ[𝓝 θ] fun s ↦
      2⁻¹ * ∑ i : Fin n, (s * d i / (1 - s * d i) + Real.log (1 - s * d i)) := by
    filter_upwards [hopen.mem_nhds hθ] with s hs
    exact gammaDiv_eq_spectral_sum hP hs
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ ↦ s * d i / (1 - s * d i) + Real.log (1 - s * d i))
        (θ * (d i / (1 - θ * d i)) ^ 2) θ := by
    intro i
    have h1 : HasDerivAt (fun s : ℝ ↦ s * d i) (d i) θ := by
      simpa using (hasDerivAt_id θ).mul_const (d i)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s * d i) (-d i) θ := h1.const_sub 1
    refine ((h1.div h2 (hpos i).ne').add (h2.log (hpos i).ne')).congr_deriv ?_
    have hne : 1 - θ * d i ≠ 0 := (hpos i).ne'
    field_simp [hne]
    ring
  have hsum : HasDerivAt
      (fun s : ℝ ↦ 2⁻¹ * ∑ i : Fin n, (s * d i / (1 - s * d i) + Real.log (1 - s * d i)))
      (2⁻¹ * ∑ i : Fin n, θ * (d i / (1 - θ * d i)) ^ 2) θ :=
    (HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul 2⁻¹
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [trace_sq_resolvent_eq_spectral_sum hP hθ, ← Finset.mul_sum]
  ring

/-- Derivative of `λ ↦ gammaDiv P λ⁻¹` for `λ > r(H̃ P H̃ᵀ)`, matching the closed-form trace
formula in the paper. -/
theorem hasDerivAt_gammaDiv_lambda {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {lam : ℝ} (hlam : maxEigBlock P hP < lam) :
    HasDerivAt (fun s : ℝ ↦ gammaDiv P s⁻¹)
      (-(lam⁻¹ ^ 3 / 2) * (((1 - lam⁻¹ • ((augH L n)ᵀ * augH L n * P))⁻¹ *
        ((augH L n)ᵀ * augH L n * P)) ^ 2).trace) lam := by
  have hlam_pos : 0 < lam := (maxEigBlock_pos hP).trans hlam
  have hθ : lam⁻¹ * maxEigBlock P hP < 1 := by rwa [inv_mul_lt_iff₀ hlam_pos, mul_one]
  have hcomp := (hasDerivAt_gammaDiv hP hθ).comp lam (hasDerivAt_inv hlam_pos.ne')
  refine hcomp.congr_deriv ?_
  have hne : lam ≠ 0 := hlam_pos.ne'
  field_simp [hne]

/-- The derivative of `λ ↦ gammaDiv P λ⁻¹` is strictly negative on `(r(H̃ P H̃ᵀ), ∞)`. -/
theorem deriv_gammaDiv_inv_neg {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    ∀ lam ∈ Set.Ioi (maxEigBlock P hP), deriv (fun s : ℝ ↦ gammaDiv P s⁻¹) lam < 0 := by
  intro lam hlam
  rw [(hasDerivAt_gammaDiv_lambda hP hlam).deriv]
  have hlam_pos : 0 < lam := (maxEigBlock_pos hP).trans hlam
  have hθ : lam⁻¹ * maxEigBlock P hP < 1 := by rwa [inv_mul_lt_iff₀ hlam_pos, mul_one]
  rw [trace_sq_resolvent_eq_spectral_sum hP hθ]
  have hQ := posDef_augH_mul_mul_transpose hP
  have hpos := (inv_one_sub_smul_spectral hQ hθ).2.2
  have hsum_pos : 0 < ∑ i : Fin n,
      (hQ.isHermitian.eigenvalues i / (1 - lam⁻¹ * hQ.isHermitian.eigenvalues i)) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (div_pos (hQ.eigenvalues_pos i) (hpos i)))
      Finset.univ_nonempty
  have hc : 0 < lam⁻¹ ^ 3 / 2 := by positivity
  nlinarith

/-- `θ ↦ gammaDiv P θ` is strictly increasing on `[0, r(H̃ P H̃ᵀ)⁻¹)`. -/
theorem strictMonoOn_gammaDiv {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    StrictMonoOn (gammaDiv P) (Set.Ico 0 (maxEigBlock P hP)⁻¹) := by
  intro a ha b hb hab
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have ha_lt : a * maxEigBlock P hP < 1 := (lt_inv_iff_mul_lt_one hmax_pos).mp ha.2
  have hb_lt : b * maxEigBlock P hP < 1 := (lt_inv_iff_mul_lt_one hmax_pos).mp hb.2
  rw [gammaDiv_eq_spectral_sum hP ha_lt, gammaDiv_eq_spectral_sum hP hb_lt]
  have hQ := posDef_augH_mul_mul_transpose hP
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hdi_pos : 0 < hQ.isHermitian.eigenvalues i := hQ.eigenvalues_pos i
  have hdi_le : hQ.isHermitian.eigenvalues i ≤ maxEigBlock P hP :=
    hQ.isHermitian.eigenvalues_le_maxEigenvalue i
  have hbi : b * hQ.isHermitian.eigenvalues i < 1 := by nlinarith [hb.1]
  exact scalar_gamma_strictMono (mul_nonneg ha.1 hdi_pos.le)
    (mul_lt_mul_of_pos_right hab hdi_pos) hbi

/-- `λ ↦ gammaDiv P λ⁻¹` is strictly decreasing on `(r(H̃ P H̃ᵀ), ∞)`. -/
theorem strictAntiOn_gammaDiv_inv {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    StrictAntiOn (fun lam : ℝ ↦ gammaDiv P lam⁻¹) (Set.Ioi (maxEigBlock P hP)) := by
  intro a ha b hb hab
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have ha_pos : 0 < a := hmax_pos.trans ha
  have hb_pos : 0 < b := hmax_pos.trans hb
  have ha_mem : a⁻¹ ∈ Set.Ico 0 (maxEigBlock P hP)⁻¹ :=
    ⟨(inv_pos.mpr ha_pos).le, (inv_lt_inv₀ ha_pos hmax_pos).mpr ha⟩
  have hb_mem : b⁻¹ ∈ Set.Ico 0 (maxEigBlock P hP)⁻¹ :=
    ⟨(inv_pos.mpr hb_pos).le, (inv_lt_inv₀ hb_pos hmax_pos).mpr hb⟩
  exact strictMonoOn_gammaDiv hP hb_mem ha_mem ((inv_lt_inv₀ hb_pos ha_pos).mpr hab)

/-- Boundary blow-up: `gammaDiv P θ → +∞` as `θ → (maxEigBlock P hP)⁻¹` from below. -/
theorem tendsto_gammaDiv_atTop_inv {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    Tendsto (gammaDiv P) (𝓝[<] (maxEigBlock P hP)⁻¹) atTop := by
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have hQ := posDef_augH_mul_mul_transpose hP
  obtain ⟨i₀, hi₀⟩ := hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have ht_tend : Tendsto (fun θ : ℝ ↦ 1 - θ * maxEigBlock P hP)
      (𝓝[<] (maxEigBlock P hP)⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun θ : ℝ ↦ 1 - θ * maxEigBlock P hP) := by fun_prop
      have hval : 1 - (maxEigBlock P hP)⁻¹ * maxEigBlock P hP = 0 := by
        rw [inv_mul_cancel₀ hmax_pos.ne', sub_self]
      rw [← hval]
      exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hmul : θ * maxEigBlock P hP < 1 := (lt_inv_iff_mul_lt_one hmax_pos).mp hθ
      change 0 < 1 - θ * maxEigBlock P hP
      linarith
  have hlb_tend : Tendsto (fun θ : ℝ ↦ 2⁻¹ * (Real.sqrt (1 - θ * maxEigBlock P hP)⁻¹ - 1) ^ 2)
      (𝓝[<] (maxEigBlock P hP)⁻¹) atTop := by
    have hsqrt : Tendsto (fun y : ℝ ↦ Real.sqrt y) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans (by
          rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx)⟩
    have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_id
    have hsq : Tendsto (fun u : ℝ ↦ 2⁻¹ * u ^ 2) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max (2 * B) 1, fun u hu ↦ ?_⟩
      have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
      have hu2 : 2 * B ≤ u := (le_max_left _ _).trans hu
      nlinarith
    exact hsq.comp (hsub.comp (hsqrt.comp (tendsto_inv_nhdsGT_zero.comp ht_tend)))
  refine tendsto_atTop_mono' _ ?_ hlb_tend
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ_lt : θ * maxEigBlock P hP < 1 := (lt_inv_iff_mul_lt_one hmax_pos).mp hθ
  rw [gammaDiv_eq_spectral_sum hP hθ_lt]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ θ * hQ.isHermitian.eigenvalues i / (1 - θ * hQ.isHermitian.eigenvalues i) +
        Real.log (1 - θ * hQ.isHermitian.eigenvalues i) := fun i ↦
    scalar_gamma_nonneg (by
      have := (inv_one_sub_smul_spectral hQ hθ_lt).2.2 i; linarith)
  have hle_sum :
      θ * hQ.isHermitian.eigenvalues i₀ / (1 - θ * hQ.isHermitian.eigenvalues i₀) +
          Real.log (1 - θ * hQ.isHermitian.eigenvalues i₀) ≤
        ∑ i : Fin n,
          (θ * hQ.isHermitian.eigenvalues i / (1 - θ * hQ.isHermitian.eigenvalues i) +
            Real.log (1 - θ * hQ.isHermitian.eigenvalues i)) :=
    Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
  refine (scalar_gamma_lower_bound (sub_pos.mpr hθ_lt)).trans ?_
  have hrew : (1 - (1 - θ * maxEigBlock P hP)) / (1 - θ * maxEigBlock P hP) +
      Real.log (1 - θ * maxEigBlock P hP) =
      θ * maxEigBlock P hP / (1 - θ * maxEigBlock P hP) +
        Real.log (1 - θ * maxEigBlock P hP) := by ring
  rw [hrew, maxEigBlock_def, ← hi₀]
  exact hle_sum

/-- Asymptotic limit `gammaDiv P λ⁻¹ → 0` as `λ → +∞`. -/
theorem tendsto_gammaDiv_inv_atTop {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    Tendsto (fun lam : ℝ ↦ gammaDiv P lam⁻¹) atTop (𝓝 0) := by
  have hcont : ContinuousAt (gammaDiv P) 0 := (hasDerivAt_gammaDiv hP (by simp)).continuousAt
  rw [← gammaDiv_zero P]
  exact hcont.tendsto.comp tendsto_inv_atTop_zero

/-- Right-hand boundary blow-up `gammaDiv P λ⁻¹ → +∞` as `λ → r(H̃ P H̃ᵀ)⁺`. -/
theorem tendsto_gammaDiv_inv_nhdsGT {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    Tendsto (fun lam : ℝ ↦ gammaDiv P lam⁻¹) (𝓝[>] (maxEigBlock P hP)) atTop := by
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have hinv_tend : Tendsto (fun lam : ℝ ↦ lam⁻¹)
      (𝓝[>] (maxEigBlock P hP)) (𝓝[<] (maxEigBlock P hP)⁻¹) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuousAt_inv₀ hmax_pos.ne').tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact (inv_lt_inv₀ (hmax_pos.trans hlam) hmax_pos).mpr hlam
  exact (tendsto_gammaDiv_atTop_inv hP).comp hinv_tend

/-- Unique solution `θ ∈ (0, r(H̃ P H̃ᵀ)⁻¹)` to `gammaDiv P θ = c` for every tolerance `c > 0`. -/
theorem existsUnique_theta_gammaDiv_eq {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    ∃! θ : ℝ, 0 < θ ∧ θ < (maxEigBlock P hP)⁻¹ ∧ gammaDiv P θ = c := by
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have hinv_pos : 0 < (maxEigBlock P hP)⁻¹ := inv_pos.mpr hmax_pos
  have hev_ge : ∀ᶠ θ in 𝓝[<] (maxEigBlock P hP)⁻¹, c ≤ gammaDiv P θ :=
    (tendsto_gammaDiv_atTop_inv hP).eventually (Filter.eventually_ge_atTop c)
  have hev_pos : ∀ᶠ θ in 𝓝[<] (maxEigBlock P hP)⁻¹, 0 < θ ∧ θ < (maxEigBlock P hP)⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hinv_pos), self_mem_nhdsWithin] with θ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨b, hb_ge, hb_pos, hb_lt⟩ := (hev_ge.and hev_pos).exists
  have hcont : ContinuousOn (gammaDiv P) (Set.Icc 0 b) := fun θ hθ ↦
    (hasDerivAt_gammaDiv hP
      ((lt_inv_iff_mul_lt_one hmax_pos).mp (hθ.2.trans_lt hb_lt))).continuousAt.continuousWithinAt
  have hmem : c ∈ Set.Icc (gammaDiv P 0) (gammaDiv P b) := by
    rw [gammaDiv_zero]; exact ⟨hc.le, hb_ge⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hb_pos.le hcont hmem
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_mem.1 with rfl | hlt
    · rw [gammaDiv_zero] at hθ_eq; linarith
    · exact hlt
  have hθ_lt : θ < (maxEigBlock P hP)⁻¹ := hθ_mem.2.trans_lt hb_lt
  refine ⟨θ, ⟨hθ_pos, hθ_lt, hθ_eq⟩, ?_⟩
  rintro θ' ⟨hθ'_pos, hθ'_lt, hθ'_eq⟩
  exact strictMonoOn_gammaDiv hP |>.injOn ⟨hθ'_pos.le, hθ'_lt⟩ ⟨hθ_pos.le, hθ_lt⟩
    (hθ'_eq.trans hθ_eq.symm)

/-- Unique Lagrange multiplier `λ > r(H̃ P H̃ᵀ)` solving `gammaDiv P λ⁻¹ = c` for `c > 0`. -/
theorem existsUnique_lambda_gammaDiv_eq {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    ∃! lam : ℝ, maxEigBlock P hP < lam ∧ gammaDiv P lam⁻¹ = c := by
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  obtain ⟨θ, ⟨hθ_pos, hθ_lt, hθ_eq⟩, huniq⟩ := existsUnique_theta_gammaDiv_eq hP hc
  refine ⟨θ⁻¹, ⟨?_, by simpa only [inv_inv] using hθ_eq⟩, ?_⟩
  · simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hmax_pos) hθ_pos).mpr hθ_lt
  · rintro lam ⟨hlam, hlam_eq⟩
    have hlam_pos : 0 < lam := hmax_pos.trans hlam
    have hinv_eq : lam⁻¹ = θ :=
      huniq lam⁻¹ ⟨inv_pos.mpr hlam_pos, (inv_lt_inv₀ hlam_pos hmax_pos).mpr hlam, hlam_eq⟩
    rw [← inv_inv lam, hinv_eq]

/-- At zero tolerance `c = 0`, `θ = 0` is the unique solution in `[0, r(H̃ P H̃ᵀ)⁻¹)`. -/
theorem existsUnique_theta_gammaDiv_eq_zero {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) :
    ∃! θ : ℝ, 0 ≤ θ ∧ θ < (maxEigBlock P hP)⁻¹ ∧ gammaDiv P θ = 0 := by
  have hinv_pos : 0 < (maxEigBlock P hP)⁻¹ := inv_pos.mpr (maxEigBlock_pos hP)
  refine ⟨0, ⟨le_rfl, hinv_pos, gammaDiv_zero P⟩, ?_⟩
  rintro θ ⟨hθ0, hθ_lt, hθ_eq⟩
  exact strictMonoOn_gammaDiv hP |>.injOn ⟨hθ0, hθ_lt⟩ ⟨le_rfl, hinv_pos⟩
    (hθ_eq.trans (gammaDiv_zero P).symm)

/-- Repaired pointwise equivalence: for `θ ∈ (0, r(P^{L,L})⁻¹)`,
`γ(P̃_{t+1}, θ) = c` holds if and only if `γ̄(P_{t+1}^{L,L}, θ) = c` with
`Γ_{t+1} = P_{t+1}^{L,L} - θ⁻¹ I_n`. -/
theorem proposition1_iff {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < (maxEigBlock P hP)⁻¹) (c : ℝ) :
    gammaDiv P θ = c ↔ gammaBarRepaired (blockOf P (Fin.last L) (Fin.last L)) θ = c := by
  rw [gammaDiv_eq_gammaBarRepaired hP hθ0 ((lt_inv_iff_mul_lt_one (maxEigBlock_pos hP)).mp hθ)]

/-- Repaired unique-solution reduction: for every tolerance `c > 0`, there is a unique
`θ ∈ (0, r(P^{L,L})⁻¹)` solving the reduced `n × n` equation `γ̄(P_{t+1}^{L,L}, θ) = c`. -/
theorem proposition1_existsUnique {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    ∃! θ : ℝ, 0 < θ ∧ θ < (maxEigBlock P hP)⁻¹ ∧
      gammaBarRepaired (blockOf P (Fin.last L) (Fin.last L)) θ = c := by
  obtain ⟨θ, ⟨hθ0, hθ, heq⟩, huniq⟩ := existsUnique_theta_gammaDiv_eq hP hc
  refine ⟨θ, ⟨hθ0, hθ, (proposition1_iff hP hθ0 hθ c).mp heq⟩, ?_⟩
  rintro θ' ⟨hθ'0, hθ', heq'⟩
  exact huniq θ' ⟨hθ'0, hθ', (proposition1_iff hP hθ'0 hθ' c).mpr heq'⟩

/-- Canonical risk-sensitivity parameter `θ_t = λ_t⁻¹` solving `gammaDiv P θ_t = c` for `P > 0`
and `c > 0`, and returning `0` when `c ≤ 0` or `¬ P.PosDef`. -/
noncomputable def riskSensitivityTheta {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℝ) : ℝ := by
  classical
  exact if h : P.PosDef ∧ 0 < c then (existsUnique_theta_gammaDiv_eq h.1 h.2).choose else 0

/-- Defining equation for `riskSensitivityTheta`. -/
theorem riskSensitivityTheta_def {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℝ) [Decidable (P.PosDef ∧ 0 < c)] :
    riskSensitivityTheta P c =
      if h : P.PosDef ∧ 0 < c then (existsUnique_theta_gammaDiv_eq h.1 h.2).choose else 0 := by
  dsimp [riskSensitivityTheta]
  split_ifs <;> rfl

/-- At zero tolerance `c = 0`, `riskSensitivityTheta P 0 = 0`. -/
@[simp]
theorem riskSensitivityTheta_zero_right {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    riskSensitivityTheta P 0 = 0 := by
  classical
  rw [riskSensitivityTheta_def]
  simp

private lemma riskSensitivityTheta_spec {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    0 < riskSensitivityTheta P c ∧ riskSensitivityTheta P c < (maxEigBlock P hP)⁻¹ ∧
      gammaDiv P (riskSensitivityTheta P c) = c := by
  classical
  rw [riskSensitivityTheta_def]
  split_ifs with h
  · exact (existsUnique_theta_gammaDiv_eq hP hc).choose_spec.1
  · exact absurd ⟨hP, hc⟩ h

/-- Positivity of `riskSensitivityTheta P c` when `P > 0` and `c > 0`. -/
theorem riskSensitivityTheta_pos {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    0 < riskSensitivityTheta P c :=
  (riskSensitivityTheta_spec hP hc).1

/-- Nonnegativity of `riskSensitivityTheta P c` when `P > 0` and `0 ≤ c`. -/
theorem riskSensitivityTheta_nonneg {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ riskSensitivityTheta P c := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · exact (riskSensitivityTheta_pos hP hpos).le

/-- Strict spectral bound `riskSensitivityTheta P c < (maxEigBlock P hP)⁻¹` for `0 ≤ c`. -/
theorem riskSensitivityTheta_lt_inv_maxEig {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    riskSensitivityTheta P c < (maxEigBlock P hP)⁻¹ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [riskSensitivityTheta_zero_right]; exact inv_pos.mpr (maxEigBlock_pos hP)
  · exact (riskSensitivityTheta_spec hP hpos).2.1

/-- Product form `riskSensitivityTheta P c * maxEigBlock P hP < 1` for `0 ≤ c`. -/
theorem riskSensitivityTheta_mul_maxEig_lt_one {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    riskSensitivityTheta P c * maxEigBlock P hP < 1 :=
  (lt_inv_iff_mul_lt_one (maxEigBlock_pos hP)).mp (riskSensitivityTheta_lt_inv_maxEig hP hc)

/-- Defining divergence identity `gammaDiv P (riskSensitivityTheta P c) = c` for `0 ≤ c`. -/
theorem gammaDiv_riskSensitivityTheta {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    gammaDiv P (riskSensitivityTheta P c) = c := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · exact (riskSensitivityTheta_spec hP hpos).2.2

/-- Reduced divergence identity `gammaBarRepaired P^{L,L} (riskSensitivityTheta P c) = c`
for `c > 0`. -/
theorem gammaBarRepaired_riskSensitivityTheta {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    gammaBarRepaired (blockOf P (Fin.last L) (Fin.last L)) (riskSensitivityTheta P c) = c :=
  (proposition1_iff hP (riskSensitivityTheta_pos hP hc)
    (riskSensitivityTheta_lt_inv_maxEig hP hc.le) c).mp (gammaDiv_riskSensitivityTheta hP hc.le)

/-- Uniqueness characterization of `riskSensitivityTheta P c` on `[0, r(H̃ P H̃ᵀ)⁻¹)`. -/
theorem riskSensitivityTheta_unique {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < (maxEigBlock P hP)⁻¹) (heq : gammaDiv P θ = c) :
    θ = riskSensitivityTheta P c :=
  strictMonoOn_gammaDiv hP |>.injOn ⟨hθ0, hθ⟩
    ⟨riskSensitivityTheta_nonneg hP hc, riskSensitivityTheta_lt_inv_maxEig hP hc⟩
    (heq.trans (gammaDiv_riskSensitivityTheta hP hc).symm)

/-- Canonical Lagrange multiplier `λ_t = θ_t⁻¹` for the KL-ball minimax problem. -/
noncomputable def riskSensitivityLambda {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℝ) : ℝ :=
  (riskSensitivityTheta P c)⁻¹

/-- Defining equation for `riskSensitivityLambda`. -/
theorem riskSensitivityLambda_def {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℝ) :
    riskSensitivityLambda P c = (riskSensitivityTheta P c)⁻¹ := by rfl

/-- `riskSensitivityLambda P c` strictly exceeds `maxEigBlock P hP` whenever `c > 0`. -/
theorem riskSensitivityLambda_gt_maxEig {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    maxEigBlock P hP < riskSensitivityLambda P c := by
  rw [riskSensitivityLambda_def]
  have hθ_pos := riskSensitivityTheta_pos hP hc
  have hθ_lt := riskSensitivityTheta_lt_inv_maxEig hP hc.le
  simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr (maxEigBlock_pos hP)) hθ_pos).mpr hθ_lt

/-- Positivity of `riskSensitivityLambda P c` whenever `c > 0`. -/
theorem riskSensitivityLambda_pos {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    0 < riskSensitivityLambda P c :=
  (maxEigBlock_pos hP).trans (riskSensitivityLambda_gt_maxEig hP hc)

/-- Defining divergence identity `gammaDiv P (riskSensitivityLambda P c)⁻¹ = c` for `c > 0`. -/
theorem gammaDiv_inv_riskSensitivityLambda {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    gammaDiv P (riskSensitivityLambda P c)⁻¹ = c := by
  rw [riskSensitivityLambda_def, inv_inv]
  exact gammaDiv_riskSensitivityTheta hP hc.le

/-- Uniqueness characterization of `riskSensitivityLambda P c` on `(r(H̃ P H̃ᵀ), ∞)`. -/
theorem riskSensitivityLambda_unique {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c)
    {lam : ℝ} (hlam : maxEigBlock P hP < lam) (heq : gammaDiv P lam⁻¹ = c) :
    lam = riskSensitivityLambda P c := by
  have hmax_pos : 0 < maxEigBlock P hP := maxEigBlock_pos hP
  have hlam_pos : 0 < lam := hmax_pos.trans hlam
  have hθ_eq : lam⁻¹ = riskSensitivityTheta P c :=
    riskSensitivityTheta_unique hP hc.le (inv_pos.mpr hlam_pos).le
      ((inv_lt_inv₀ hlam_pos hmax_pos).mpr hlam) heq
  rw [riskSensitivityLambda_def, ← hθ_eq, inv_inv]

/-! ### 4. Standalone `n × n` Proposition 1 Solver (`reducedRiskSensitivityTheta`) -/

private lemma posDef_embedZero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (Q.submatrix (Prod.snd : AugIdx 0 n → Fin n) Prod.snd).PosDef :=
  hQ.submatrix fun p q (h : p.2 = q.2) ↦ Prod.ext (Fin.ext (by omega)) h

private lemma blockOf_embedZero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    blockOf (Q.submatrix (Prod.snd : AugIdx 0 n → Fin n) Prod.snd) (Fin.last 0) (Fin.last 0) =
      Q := by
  ext a b
  simp [blockOf_apply]

private lemma maxEigBlock_embedZero {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    maxEigBlock (Q.submatrix (Prod.snd : AugIdx 0 n → Fin n) Prod.snd) (posDef_embedZero hQ) =
      hQ.isHermitian.maxEigenvalue := by
  have hQeq :
      augH 0 n * Q.submatrix (Prod.snd : AugIdx 0 n → Fin n) Prod.snd * (augH 0 n)ᵀ = Q := by
    rw [augH_mul_mul_transpose, blockOf_embedZero]
  have h1 := Matrix.IsHermitian.minEigenvalue_congr (congrArg Neg.neg hQeq)
    (posDef_augH_mul_mul_transpose (posDef_embedZero hQ)).isHermitian.neg hQ.isHermitian.neg
  rw [Matrix.IsHermitian.minEigenvalue_neg, Matrix.IsHermitian.minEigenvalue_neg, neg_inj] at h1
  exact h1

/-- Standalone `n × n` Proposition 1 existence and uniqueness: for any positive definite `n × n`
matrix `Q` (`n ≠ 0`) and tolerance `c > 0`, there exists a unique `θ ∈ (0, r(Q)⁻¹)` solving
`γ̄(Q, θ) = c`. -/
theorem existsUnique_theta_gammaBarRepaired_eq {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    ∃! θ : ℝ, 0 < θ ∧ θ < hQ.isHermitian.maxEigenvalue⁻¹ ∧ gammaBarRepaired Q θ = c := by
  have hprop := proposition1_existsUnique (posDef_embedZero hQ) hc
  rwa [blockOf_embedZero, maxEigBlock_embedZero] at hprop

/-- Standalone `n × n` risk-sensitivity parameter `θ_t` (Algorithm 2 Step 20): for `Q > 0` and
`c > 0`, returns the unique `θ ∈ (0, r(Q)⁻¹)` solving `gammaBarRepaired Q θ = c`, and returns
`0` when `c ≤ 0` or `¬ Q.PosDef`. -/
noncomputable def reducedRiskSensitivityTheta {n : ℕ} [NeZero n]
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : ℝ := by
  classical
  exact if h : Q.PosDef ∧ 0 < c then (existsUnique_theta_gammaBarRepaired_eq h.1 h.2).choose else 0

/-- Defining equation for `reducedRiskSensitivityTheta`. -/
theorem reducedRiskSensitivityTheta_def {n : ℕ} [NeZero n]
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) [Decidable (Q.PosDef ∧ 0 < c)] :
    reducedRiskSensitivityTheta Q c =
      if h : Q.PosDef ∧ 0 < c then
        (existsUnique_theta_gammaBarRepaired_eq h.1 h.2).choose
      else 0 := by
  dsimp [reducedRiskSensitivityTheta]
  split_ifs <;> rfl

/-- At zero tolerance `c = 0`, `reducedRiskSensitivityTheta Q 0 = 0`. -/
@[simp]
theorem reducedRiskSensitivityTheta_zero_right {n : ℕ} [NeZero n]
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    reducedRiskSensitivityTheta Q 0 = 0 := by
  classical
  rw [reducedRiskSensitivityTheta_def]
  simp

/-- When `c ≤ 0`, `reducedRiskSensitivityTheta Q c = 0`. -/
theorem reducedRiskSensitivityTheta_of_nonpos {n : ℕ} [NeZero n]
    (Q : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≤ 0) :
    reducedRiskSensitivityTheta Q c = 0 := by
  classical
  rw [reducedRiskSensitivityTheta_def]
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- When `¬ Q.PosDef`, `reducedRiskSensitivityTheta Q c = 0`. -/
theorem reducedRiskSensitivityTheta_of_not_posDef {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ¬ Q.PosDef) (c : ℝ) :
    reducedRiskSensitivityTheta Q c = 0 := by
  classical
  rw [reducedRiskSensitivityTheta_def]
  split_ifs with h
  · exact absurd h.1 hQ
  · rfl

private lemma reducedRiskSensitivityTheta_spec {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    0 < reducedRiskSensitivityTheta Q c ∧
      reducedRiskSensitivityTheta Q c < hQ.isHermitian.maxEigenvalue⁻¹ ∧
      gammaBarRepaired Q (reducedRiskSensitivityTheta Q c) = c := by
  classical
  rw [reducedRiskSensitivityTheta_def]
  split_ifs with h
  · exact (existsUnique_theta_gammaBarRepaired_eq hQ hc).choose_spec.1
  · exact absurd ⟨hQ, hc⟩ h

/-- Positivity of `reducedRiskSensitivityTheta Q c` when `Q > 0` and `c > 0`. -/
theorem reducedRiskSensitivityTheta_pos {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    0 < reducedRiskSensitivityTheta Q c :=
  (reducedRiskSensitivityTheta_spec hQ hc).1

/-- Nonnegativity of `reducedRiskSensitivityTheta Q c` when `Q > 0` and `0 ≤ c`. -/
theorem reducedRiskSensitivityTheta_nonneg {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ reducedRiskSensitivityTheta Q c := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · exact (reducedRiskSensitivityTheta_pos hQ hpos).le

/-- Strict spectral bound `reducedRiskSensitivityTheta Q c < hQ.isHermitian.maxEigenvalue⁻¹`
for `0 ≤ c`. -/
theorem reducedRiskSensitivityTheta_lt_inv_maxEig {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    reducedRiskSensitivityTheta Q c < hQ.isHermitian.maxEigenvalue⁻¹ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [reducedRiskSensitivityTheta_zero_right]
    exact inv_pos.mpr (hQ.minEigenvalue_pos.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue)
  · exact (reducedRiskSensitivityTheta_spec hQ hpos).2.1

/-- Product form `reducedRiskSensitivityTheta Q c * hQ.isHermitian.maxEigenvalue < 1`
for `0 ≤ c`. -/
theorem reducedRiskSensitivityTheta_mul_maxEig_lt_one {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    reducedRiskSensitivityTheta Q c * hQ.isHermitian.maxEigenvalue < 1 :=
  (lt_inv_iff_mul_lt_one
    (hQ.minEigenvalue_pos.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue)).mp
    (reducedRiskSensitivityTheta_lt_inv_maxEig hQ hc)

/-- Defining reduced divergence identity
`gammaBarRepaired Q (reducedRiskSensitivityTheta Q c) = c` for `c > 0`. -/
theorem gammaBarRepaired_reducedRiskSensitivityTheta {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    gammaBarRepaired Q (reducedRiskSensitivityTheta Q c) = c :=
  (reducedRiskSensitivityTheta_spec hQ hc).2.2

/-- Uniqueness characterization of `reducedRiskSensitivityTheta Q c` on `(0, r(Q)⁻¹)` for
`c > 0`. -/
theorem reducedRiskSensitivityTheta_unique {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < hQ.isHermitian.maxEigenvalue⁻¹)
    (heq : gammaBarRepaired Q θ = c) :
    θ = reducedRiskSensitivityTheta Q c := by
  obtain ⟨θ₀, _, huniq⟩ := existsUnique_theta_gammaBarRepaired_eq hQ hc
  have h1 := huniq θ ⟨hθ0, hθ, heq⟩
  have h2 := huniq (reducedRiskSensitivityTheta Q c)
    ⟨reducedRiskSensitivityTheta_pos hQ hc, reducedRiskSensitivityTheta_lt_inv_maxEig hQ hc.le,
      gammaBarRepaired_reducedRiskSensitivityTheta hQ hc⟩
  exact h1.trans h2.symm

/-- When `c ≤ 0`, `riskSensitivityTheta P c = 0`. -/
theorem riskSensitivityTheta_of_nonpos {L n : ℕ} [NeZero n]
    (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) {c : ℝ} (hc : c ≤ 0) :
    riskSensitivityTheta P c = 0 := by
  classical
  rw [riskSensitivityTheta_def]
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- When `¬ P.PosDef`, `riskSensitivityTheta P c = 0`. -/
theorem riskSensitivityTheta_of_not_posDef {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : ¬ P.PosDef) (c : ℝ) :
    riskSensitivityTheta P c = 0 := by
  classical
  rw [riskSensitivityTheta_def]
  split_ifs with h
  · exact absurd h.1 hP
  · rfl

/-- Exact agreement between the standalone `n × n` solver `reducedRiskSensitivityTheta` applied to
the `(L, L)` block `P^{L,L}` and the full `(L + 1)n × (L + 1)n` solver `riskSensitivityTheta P c`
for any positive definite `P` and `c : ℝ` (justifying Algorithm 2 Step 20). -/
theorem reducedRiskSensitivityTheta_blockOf_eq {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef) (c : ℝ) :
    reducedRiskSensitivityTheta (blockOf P (Fin.last L) (Fin.last L)) c =
      riskSensitivityTheta P c := by
  by_cases hc : 0 < c
  · have hQ : (blockOf P (Fin.last L) (Fin.last L)).PosDef := posDef_blockOf_last hP
    have hmax : maxEigBlock P hP = hQ.isHermitian.maxEigenvalue := by
      have h1 := Matrix.IsHermitian.minEigenvalue_congr
        (congrArg Neg.neg (augH_mul_mul_transpose P))
        (posDef_augH_mul_mul_transpose hP).isHermitian.neg hQ.isHermitian.neg
      rw [Matrix.IsHermitian.minEigenvalue_neg, Matrix.IsHermitian.minEigenvalue_neg,
        neg_inj] at h1
      exact h1
    refine (reducedRiskSensitivityTheta_unique hQ hc (riskSensitivityTheta_pos hP hc) ?_
      (gammaBarRepaired_riskSensitivityTheta hP hc)).symm
    rw [← hmax]
    exact riskSensitivityTheta_lt_inv_maxEig hP hc.le
  · push Not at hc
    rw [reducedRiskSensitivityTheta_of_nonpos _ hc, riskSensitivityTheta_of_nonpos _ hc]

end Papers.arxiv_2210_16802
