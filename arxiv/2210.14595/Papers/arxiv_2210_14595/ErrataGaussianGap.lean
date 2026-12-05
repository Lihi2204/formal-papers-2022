module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_14595.GapBound

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2210_14595.ErrataGaussian
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexample for the Small-$\rho$ Gaussian Performance-Gap Erratum

This module constructs the concrete 2D nilpotent counterexample to the literal Gaussian
performance-gap inequality in `theory.tex` Theorem 4:

- `Papers.«arxiv-2210.14595».counterexample_thm_gap_small_rho`:
  failure of the literal performance-gap inequality
  $J^{K_1, M, t} - J^{K_1} \le 2 C_1 C_2 \mathcal{G} + (C_2^2 + C_3)\mathcal{G}^2$
  on a 2D nilpotent controllable plant at small $\rho = 2^{-400}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2210_14595

section Group2SmallRhoGap

private lemma steadyStateNoiseCov_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    steadyStateNoiseCov A B K₀ W = Matrix.steinSeries (A + B * K₀)ᵀ W := rfl

private abbrev g2A : Matrix (Fin 2) (Fin 2) ℝ := 0
private abbrev g2B : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev g2K₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
private abbrev g2K₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private abbrev g2Q : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev g2R : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev g2W : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev g2P₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
private abbrev g2P : Matrix (Fin 2) (Fin 2) ℝ := 1
private noncomputable abbrev g2ρ₀ : ℝ := 1 / 2
private noncomputable abbrev g2ρ : ℝ := (1 / 16 : ℝ) ^ 100
private abbrev g2t : ℕ := 2
private noncomputable abbrev g2μ : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
  Measure.infinitePi fun _ ↦ multivariateGaussian 0 1
private abbrev g2w : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
  fun k ω ↦ ω k

private lemma K0_2d_opNorm : ‖g2K₀‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · have hx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀ x‖ ^ 2 = (x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [g2K₀]
      rfl
    have hx_le : (x 1) ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg (x 0)]
    exact le_of_sq_le_sq (hx.trans_le hx_le) (by positivity)
  · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
    have hKe₁ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀ e₁‖ = 1 := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀ e₁‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [g2K₀, e₁]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    calc 1 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀ e₁‖ := hKe₁.symm
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) g2K₀‖ := by rw [he₁, mul_one]

private lemma pi_norm_fin2 (a b : ℝ) : ‖![a, b]‖ = max |a| |b| := by
  rw [Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  simp [Real.norm_eq_abs]

private lemma group2_system_hyps :
    g2Q.PosDef ∧ g2R.PosDef ∧ g2W.PosDef ∧ g2P₀.PosDef ∧ g2P.PosDef ∧
    0 < g2ρ₀ ∧ g2ρ₀ < 1 ∧ 0 < g2ρ ∧ g2ρ < 1 ∧ 1 ≤ g2t ∧
    (g2A + g2B * g2K₀).IsSchurStable ∧ (g2A + g2B * g2K₁).IsSchurStable ∧
    (g2A + g2B * g2K₀)ᵀ * g2P₀ * (g2A + g2B * g2K₀) - g2P₀ + g2Q + g2K₀ᵀ * g2R * g2K₀ = 0 ∧
    (g2ρ₀ • g2P₀ - (g2A + g2B * g2K₀)ᵀ * g2P₀ * (g2A + g2B * g2K₀)).PosDef ∧
    (g2ρ • g2P - (g2A + g2B * g2K₁)ᵀ * g2P * (g2A + g2B * g2K₁)).PosDef ∧
    (g2ρ • g2P - ((g2A + g2B * g2K₀) ^ g2t)ᵀ * g2P * (g2A + g2B * g2K₀) ^ g2t).PosDef ∧
    g2P₀ = Matrix.diagonal ![1, 3] ∧
    steadyStateNoiseCov g2A g2B g2K₀ g2W = Matrix.diagonal ![2, 1] := by
  have hK₀_eq : g2A + g2B * g2K₀ = g2K₀ := by simp
  have hK₁_eq : g2A + g2B * g2K₁ = 0 := by simp
  have hK₀_sq : g2K₀ ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hP₀_diag : g2P₀ = Matrix.diagonal ![1, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hP₀ : g2P₀.PosDef := by
    rw [hP₀_diag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hlyap₀ :
      (g2A + g2B * g2K₀)ᵀ * g2P₀ * (g2A + g2B * g2K₀) - g2P₀ + g2Q + g2K₀ᵀ * g2R * g2K₀ = 0 := by
    rw [hK₀_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdec₀ : (g2ρ₀ • g2P₀ - (g2A + g2B * g2K₀)ᵀ * g2P₀ * (g2A + g2B * g2K₀)).PosDef := by
    have hmat : g2ρ₀ • g2P₀ - (g2A + g2B * g2K₀)ᵀ * g2P₀ * (g2A + g2B * g2K₀) =
      (1 / 2 : ℝ) • 1 := by
      rw [hK₀_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hmat]; exact posDef_smul_one (by norm_num)
  have hW_tilde : steadyStateNoiseCov g2A g2B g2K₀ g2W = Matrix.diagonal ![2, 1] := by
    rw [steadyStateNoiseCov_eq, hK₀_eq]
    have hKt_stab : g2K₀ᵀ.IsSchurStable :=
      IsNilpotent.isSchurStable ⟨2, by rw [← Matrix.transpose_pow, hK₀_sq, Matrix.transpose_zero]⟩
    have hsol : Matrix.steinLinearMap g2K₀ᵀ (Matrix.diagonal ![2, 1]) = g2W := by
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
    exact (hKt_stab.eq_steinSeries_of_steinLinearMap_eq hsol).symm
  have hρ_lt1 : g2ρ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hP₀, Matrix.PosDef.one,
    by norm_num, by norm_num, by positivity, hρ_lt1, by norm_num, ?_, ?_, hlyap₀, hdec₀, ?_, ?_,
    hP₀_diag, hW_tilde⟩
  · rw [hK₀_eq]; exact IsNilpotent.isSchurStable ⟨2, hK₀_sq⟩
  · rw [hK₁_eq]; exact Matrix.isSchurStable_zero
  · rw [hK₁_eq]; simpa using posDef_smul_one (n := 2) (c := g2ρ) (by positivity)
  · rw [hK₀_eq]; change (g2ρ • g2P - (g2K₀ ^ 2)ᵀ * g2P * (g2K₀ ^ 2)).PosDef
    rw [hK₀_sq]; simpa using posDef_smul_one (n := 2) (c := g2ρ) (by positivity)

private lemma group2_matrix_norms :
    let W_tilde := steadyStateNoiseCov g2A g2B g2K₀ g2W
    let Q₁ := g2Q + g2K₁ᵀ * g2R * g2K₁
    let A₁ := g2A + g2B * g2K₁
    let Δ₁ := g2B * (g2K₀ - g2K₁)
    let Δ₂ := g2K₀ᵀ * g2R * g2K₀ - g2K₁ᵀ * g2R * g2K₁
    ‖g2K₁ - g2K₀‖ = 1 ∧ ‖Δ₁‖ = 1 ∧ Q₁ = 1 ∧ ‖Δ₂‖ = 1 ∧ ‖g2P₀⁻¹‖ = 1 ∧
    ‖W_tilde‖ = 2 ∧ ‖g2P‖ = 1 ∧ ‖g2P⁻¹‖ = 1 ∧
    (g2W * g2P).trace = 2 ∧ (W_tilde * g2P).trace = 3 ∧
    posDefMatNorm g2P Q₁ = 1 ∧ posDefMatNorm g2P₀ Q₁ = 1 ∧
    (∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)) = 1 ∧
    posDefMatNorm W_tilde⁻¹ g2P = 2 ∧ posDefMatNorm g2P g2P₀ = 3 ∧
    0 ≤ posDefMatNorm W_tilde⁻¹ g2P₀ ∧ posDefMatNorm W_tilde⁻¹ g2P₀ ≤ 6 := by
  intro W_tilde Q₁ A₁ Δ₁ Δ₂
  obtain ⟨_, _, _, hP₀, _, _, _, _, _, _, _, _, _, _, _, _, hP₀_diag, hW_tilde⟩ :=
    group2_system_hyps
  change W_tilde = Matrix.diagonal ![2, 1] at hW_tilde
  have hP₀_inv : g2P₀⁻¹ = Matrix.diagonal ![1, (3 : ℝ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [hP₀_diag, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWt_inv : W_tilde⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := by
    apply Matrix.inv_eq_right_inv
    rw [hW_tilde, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWt_pd : W_tilde.PosDef := by
    rw [hW_tilde, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hWt_inv_pd : W_tilde⁻¹.PosDef := by
    rw [hWt_inv, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hWt_inv_inv : (W_tilde⁻¹)⁻¹ = W_tilde :=
    Matrix.nonsing_inv_nonsing_inv _ hWt_pd.det_pos.ne'.isUnit
  have hWt_norm : ‖W_tilde‖ = 2 := by
    rw [hW_tilde, Matrix.l2_opNorm_diagonal, pi_norm_fin2]; norm_num
  have hP₀_norm : ‖g2P₀‖ = 3 := by
    rw [hP₀_diag, Matrix.l2_opNorm_diagonal, pi_norm_fin2]; norm_num
  have hP₀_inv_norm : ‖g2P₀⁻¹‖ = 1 := by
    rw [hP₀_inv, Matrix.l2_opNorm_diagonal, pi_norm_fin2]; norm_num
  have hP_norm : ‖g2P‖ = 1 := by simp
  have hP_inv_norm : ‖g2P⁻¹‖ = 1 := by
    rw [Matrix.inv_eq_right_inv (Matrix.one_mul 1)]; exact hP_norm
  have hK_norm : ‖g2K₁ - g2K₀‖ = 1 := by
    rw [show g2K₁ - g2K₀ = -g2K₀ by simp, norm_neg]; exact K0_2d_opNorm
  have hΔ₁_norm : ‖Δ₁‖ = 1 := by
    dsimp [Δ₁]; rw [show g2B * (g2K₀ - g2K₁) = g2K₀ by simp]; exact K0_2d_opNorm
  have hQ₁_eq : Q₁ = 1 := by simp [Q₁]
  have hΔ₂_eq : Δ₂ = Matrix.diagonal ![0, 1] := by
    dsimp [Δ₂]; simp only [Matrix.zero_mul, sub_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΔ₂_norm : ‖Δ₂‖ = 1 := by
    rw [hΔ₂_eq, Matrix.l2_opNorm_diagonal, pi_norm_fin2]; norm_num
  have htr_WP : (g2W * g2P).trace = 2 := by
    rw [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr_WtP : (W_tilde * g2P).trace = 3 := by
    rw [Matrix.mul_one, hW_tilde, Matrix.trace_diagonal]
    norm_num [Fin.sum_univ_two]
  have h_mat_PQ₁ : posDefMatNorm g2P Q₁ = 1 := by
    rw [hQ₁_eq, posDefMatNorm_one_left, show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 by simp]
  have h_mat_P₀Q₁ : posDefMatNorm g2P₀ Q₁ = 1 := by
    rw [hQ₁_eq, show (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) • 1 from by simp,
      posDefMatNorm_smul_one_right hP₀ 1, abs_one, one_mul, hP₀_inv_norm]
  have hsum : (∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)) = 1 := by
    have hA₁ : A₁ = 0 := by simp [A₁]
    rw [tsum_eq_single 0]
    · simp [hQ₁_eq, inducedMatNorm_one_eq_one Matrix.PosDef.one]
    · intro s hs
      rw [hA₁, zero_pow hs, hQ₁_eq, inducedMatNorm_zero_right]
  have h_mat_WtP : posDefMatNorm W_tilde⁻¹ g2P = 2 := by
    rw [show g2P = (1 : ℝ) • 1 from by simp, posDefMatNorm_smul_one_right hWt_inv_pd 1,
      abs_one, one_mul, hWt_inv_inv, hWt_norm]
  have h_mat_PP₀ : posDefMatNorm g2P g2P₀ = 3 := by
    rw [posDefMatNorm_one_left, hP₀_norm]
  have h_mat_WtP₀ : posDefMatNorm W_tilde⁻¹ g2P₀ ≤ 6 := by
    calc posDefMatNorm W_tilde⁻¹ g2P₀ ≤ ‖g2P₀‖ * ‖(W_tilde⁻¹)⁻¹‖ :=
          posDefMatNorm_le_opNorm_mul_inv hWt_inv_pd g2P₀
      _ = 3 * 2 := by rw [hWt_inv_inv, hP₀_norm, hWt_norm]
      _ = 6 := by norm_num
  exact ⟨hK_norm, hΔ₁_norm, hQ₁_eq, hΔ₂_norm, hP₀_inv_norm, hWt_norm, hP_norm, hP_inv_norm,
    htr_WP, htr_WtP, h_mat_PQ₁, h_mat_P₀Q₁, hsum, h_mat_WtP, h_mat_PP₀,
    posDefMatNorm_nonneg W_tilde⁻¹ g2P₀, h_mat_WtP₀⟩

private lemma group2_rho_bounds :
    g2ρ ^ (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 100 ∧
    g2ρ ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ 200 ∧
    0 < g2ρ ∧ g2ρ < 1 / 2 ∧
    99 / 100 ≤ 1 - g2ρ ^ (1 / 4 : ℝ) ∧
    1 - g2ρ ^ (1 / 4 : ℝ) ≤ 1 := by
  have hρ_pow4 : g2ρ ^ (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 100 := by
    have hpow : g2ρ = ((1 / 2 : ℝ) ^ (100 : ℕ)) ^ (4 : ℕ) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hρ_m2 : g2ρ ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ 200 := by
    have hpow : g2ρ = ((1 / 2 : ℝ) ^ (200 : ℕ)) ^ (2 : ℕ) := by
      rw [← pow_mul, show 200 * 2 = 4 * 100 by norm_num, pow_mul]
      norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hρ_lt_half : g2ρ < 1 / 2 := by
    calc g2ρ = (1 / 16 : ℝ) ^ 100 := rfl
      _ ≤ (1 / 16 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ < 1 / 2 := by norm_num
  have h1mρ4_gt : 99 / 100 ≤ 1 - g2ρ ^ (1 / 4 : ℝ) := by
    rw [hρ_pow4]
    have h100 : ((1 / 2 : ℝ) ^ 100) ≤ 1 / 100 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : (7 : ℕ) ≤ 100)).trans
        (by norm_num)
    linarith
  have h1mρ4_lt : 1 - g2ρ ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [hρ_pow4]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 100]
  exact ⟨hρ_pow4, hρ_m2, by positivity, hρ_lt_half, h1mρ4_gt, h1mρ4_lt⟩

private lemma group2_scalar_gap_bound
    (ρ a₀ M Q_const E_val C₁ C₂ C₃ C₄ G x_wt_p0 : ℝ)
    (hρ_pos : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hρ_m2 : ρ ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ 200)
    (h1mρ4_ge : 99 / 100 ≤ 1 - ρ ^ (1 / 4 : ℝ)) (h1mρ4_le : 1 - ρ ^ (1 / 4 : ℝ) ≤ 1)
    (ha₀ : a₀ = Real.sqrt 32 * (1 - ρ ^ (1 / 4 : ℝ))⁻¹)
    (hM : M = a₀ * 1)
    (hQ_const : Q_const = (6 * ρ * 3 ^ 2 + (1 - ρ) * (2 ^ 2 + 2 * 2 : ℝ) * 2 ^ 2) /
      ((1 - ρ) * (1 - ρ ^ 2)))
    (hE_val : E_val = (4 * (2 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (2 * (2 : ℝ) * 2 * 1 * 1)) * (M / 1) ^ 2))
    (hC₁ : C₁ = Real.sqrt (2 * 1 / (1 - ρ)))
    (hC₂ : C₂ = 1 * 1 * 1)
    (hC₃ : C₃ = 1 * 1)
    (hx_nn : 0 ≤ x_wt_p0) (hx_le : x_wt_p0 ≤ 6)
    (hC₄ : C₄ = (2 : ℝ) ^ (3 / 4 : ℝ) *
      (Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * x_wt_p0 ^ 2) ^ (1 / 4 : ℝ))
    (hG : G = C₄ * ((2 : ℝ) * E_val) ^ (1 / 4 : ℝ)) :
    0 < M ∧ 32 ≤ M ^ 2 ∧ M < 6 ∧
    2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 < 1 / 10 ^ 12 := by
  have h1mρ_ge : 1 / 2 < 1 - ρ := by linarith
  have hM_eq : M = a₀ := by rw [hM, mul_one]
  have hM_pos : 0 < M := by
    rw [hM_eq, ha₀]
    have hden_pos : 0 < 1 - ρ ^ (1 / 4 : ℝ) := by linarith
    positivity
  have hM_sq_ge : 32 ≤ M ^ 2 := by
    rw [hM_eq, ha₀, mul_pow, Real.sq_sqrt (by norm_num)]
    have hinv_ge : 1 ≤ (1 - ρ ^ (1 / 4 : ℝ))⁻¹ :=
      (one_le_inv₀ (by linarith)).mpr h1mρ4_le
    nlinarith [one_le_pow₀ hinv_ge (n := 2)]
  have hM_lt6 : M < 6 := by
    rw [hM_eq, ha₀]
    have hinv_le : (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ 100 / 99 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) h1mρ4_ge
      linarith
    have hsq : (Real.sqrt 32 * (100 / 99)) ^ 2 < 6 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hle := mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg 32)
    linarith
  have hC₁_le : C₁ ≤ 2 := by
    rw [hC₁, mul_one]
    have hsq : (2 : ℝ) / (1 - ρ) ≤ 2 ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
  have hC₂_eq : C₂ = 1 := by rw [hC₂]; norm_num
  have hC₃_eq : C₃ = 1 := by rw [hC₃]; norm_num
  have hden_ge : (1 / 4 : ℝ) ≤ (1 - ρ) * (1 - ρ ^ 2) := by nlinarith
  have hQ_const_nn : 0 ≤ Q_const := by
    rw [hQ_const]; exact div_nonneg (by nlinarith) (by linarith)
  have hQ_const_le : Q_const ≤ 200 := by
    rw [hQ_const]
    have hnum : 6 * ρ * 3 ^ 2 + (1 - ρ) * (2 ^ 2 + 2 * 2) * 2 ^ 2 ≤ 50 := by nlinarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hinner_nn : 0 ≤ Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * x_wt_p0 ^ 2 := by positivity
  have hC₄_nn : 0 ≤ C₄ := by rw [hC₄]; positivity
  have hC₄_le : C₄ ≤ 16 := by
    rw [hC₄]
    have hinner : Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * x_wt_p0 ^ 2 ≤ 4096 := by nlinarith
    have h14 : (Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * x_wt_p0 ^ 2) ^ (1 / 4 : ℝ) ≤ 8 := by
      have hpow : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
        rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_le_rpow hinner_nn hinner (by norm_num)).trans hpow.le
    have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (2 : ℝ) ^ (3 / 4 : ℝ) *
          (Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * x_wt_p0 ^ 2) ^ (1 / 4 : ℝ)
        ≤ 2 * 8 := mul_le_mul h234 h14 (Real.rpow_nonneg hinner_nn _) (by norm_num)
      _ = 16 := by norm_num
  have hden200_ge : (2 : ℝ) ^ 199 ≤ (2 : ℝ) ^ 200 - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 199 := one_le_pow₀ (by norm_num)
    linarith [show (2 : ℝ) ^ 200 = 2 * (2 : ℝ) ^ 199 by ring]
  have hE_nn : 0 ≤ E_val := by
    rw [hE_val, hρ_m2]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 200 - 1 := by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) 199]
    positivity
  have hE_le : E_val ≤ 1 / 2 ^ 196 := by
    rw [hE_val, hρ_m2]
    have hexp_le : Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (2 : ℝ) * 2 * 1 * 1)) * (M / 1) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    have hpre : 4 * (2 : ℝ) / ((2 : ℝ) ^ 200 - 1) ≤ 1 / 2 ^ 196 := by
      rw [div_le_div_iff₀ (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) 199]) (by positivity)]
      calc 4 * 2 * (2 : ℝ) ^ 196 = (2 : ℝ) ^ 199 := by ring
        _ ≤ (2 : ℝ) ^ 200 - 1 := hden200_ge
        _ = 1 * ((2 : ℝ) ^ 200 - 1) := (one_mul _).symm
    calc 4 * (2 : ℝ) / ((2 : ℝ) ^ 200 - 1) * _ ≤ (1 / 2 ^ 196) * 1 :=
          mul_le_mul hpre hexp_le (Real.exp_pos _).le (by positivity)
      _ = 1 / 2 ^ 196 := mul_one _
  have hG_le : G ≤ 1 / 2 ^ 44 := by
    rw [hG]
    have h_tE : (2 : ℝ) * E_val ≤ (1 / 2 ^ 48 : ℝ) ^ (4 : ℕ) := by
      have hpow : (1 / 2 ^ 48 : ℝ) ^ (4 : ℕ) = 1 / 2 ^ 192 := by ring
      rw [hpow]
      calc (2 : ℝ) * E_val ≤ 2 * (1 / 2 ^ 196) := mul_le_mul_of_nonneg_left hE_le (by norm_num)
        _ = 1 / 2 ^ 195 := by ring
        _ ≤ 1 / 2 ^ 192 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))
    have hrpow : ((2 : ℝ) * E_val) ^ (1 / 4 : ℝ) ≤ 1 / 2 ^ 48 := by
      have h1 := Real.rpow_le_rpow (by positivity) h_tE (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hG_nn : 0 ≤ ((2 : ℝ) * E_val) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    calc C₄ * ((2 : ℝ) * E_val) ^ (1 / 4 : ℝ)
        ≤ 16 * (1 / 2 ^ 48) := mul_le_mul hC₄_le hrpow hG_nn (by norm_num)
      _ = 1 / 2 ^ 44 := by ring
  have hG_nn : 0 ≤ G := by rw [hG]; exact mul_nonneg hC₄_nn (Real.rpow_nonneg (by positivity) _)
  have hC₁_nn : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  have hfinal : 2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 ≤
      4 * (1 / 2 ^ 44) + 2 * (1 / 2 ^ 44) ^ 2 := by
    rw [hC₂_eq, hC₃_eq]
    have h1 : 2 * C₁ * 1 * G ≤ 4 * (1 / 2 ^ 44) := by
      calc 2 * C₁ * 1 * G = 2 * (C₁ * G) := by ring
        _ ≤ 2 * (2 * (1 / 2 ^ 44)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hC₁_le hG_le hG_nn (by norm_num)) (by norm_num)
        _ = 4 * (1 / 2 ^ 44) := by ring
    have h2 : (1 ^ 2 + 1) * G ^ 2 ≤ 2 * (1 / 2 ^ 44) ^ 2 := by
      calc (1 ^ 2 + 1) * G ^ 2 = 2 * G ^ 2 := by ring
        _ ≤ 2 * (1 / 2 ^ 44) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG_nn hG_le 2) (by norm_num)
    exact add_le_add h1 h2
  have hnum : (4 : ℝ) * (1 / 2 ^ 44) + 2 * (1 / 2 ^ 44) ^ 2 < 1 / 10 ^ 12 := by norm_num
  exact ⟨hM_pos, hM_sq_ge, hM_lt6, hfinal.trans_lt hnum⟩

private lemma group2_upper_bound :
    let W_tilde := steadyStateNoiseCov g2A g2B g2K₀ g2W
    let K_norm := ‖g2K₁ - g2K₀‖
    let a₀ := Real.sqrt (8 * (2 : ℝ) * ‖W_tilde‖ * ‖g2P‖ * ‖g2P⁻¹‖) *
      (1 - g2ρ ^ (1 / 4 : ℝ))⁻¹
    let M : ℝ := a₀ * K_norm
    let Q₁ := g2Q + g2K₁ᵀ * g2R * g2K₁
    let A₁ := g2A + g2B * g2K₁
    let Δ₁ := g2B * (g2K₀ - g2K₁)
    let Δ₂ := g2K₀ᵀ * g2R * g2K₀ - g2K₁ᵀ * g2R * g2K₁
    let Q_const := (6 * g2ρ * (W_tilde * g2P).trace ^ 2 +
      (1 - g2ρ) * (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P ^ 2) /
        ((1 - g2ρ) * (1 - g2ρ ^ 2))
    let E_fn : ℝ → ℝ := fun a ↦
      (4 * (2 : ℝ) / (g2ρ ^ (-(1 / 2 : ℝ)) - 1)) *
        Real.exp (-((1 - g2ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (2 * (2 : ℝ) * ‖W_tilde‖ * ‖g2P‖ * ‖g2P⁻¹‖)) * a ^ 2)
    let C₁ := Real.sqrt ((g2W * g2P).trace * posDefMatNorm g2P Q₁ / (1 - g2ρ))
    let C₂ := ‖Δ₁‖ * posDefMatNorm g2P₀ Q₁ * ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖g2P₀⁻¹‖
    let C₄ := (2 : ℝ) ^ (3 / 4 : ℝ) *
      (Q_const * posDefMatNorm g2P g2P₀ ^ 2 +
        (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P₀ ^ 2) ^ (1 / 4 : ℝ)
    let G := C₄ * ((g2t : ℝ) * E_fn (M / K_norm)) ^ (1 / 4 : ℝ)
    K_norm = 1 ∧ 0 < M ∧ 32 ≤ M ^ 2 ∧ M < 6 ∧
    2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 < 1 / 10 ^ 12 := by
  intro W_tilde K_norm a₀ M Q₁ A₁ Δ₁ Δ₂ Q_const E_fn C₁ C₂ C₃ C₄ G
  obtain ⟨hK_norm, hΔ₁_norm, _, hΔ₂_norm, hP₀_inv_norm, hWt_norm, hP_norm, hP_inv_norm,
    htr_WP, htr_WtP, h_mat_PQ₁, h_mat_P₀Q₁, hsum, h_mat_WtP, h_mat_PP₀,
    hx_nn, hx_le⟩ := group2_matrix_norms
  obtain ⟨_, hρ_m2, hρ_pos, hρ_half, h1mρ4_ge, h1mρ4_le⟩ := group2_rho_bounds
  have ha₀ : a₀ = Real.sqrt 32 * (1 - g2ρ ^ (1 / 4 : ℝ))⁻¹ := by
    dsimp [a₀]; rw [hWt_norm, hP_norm, hP_inv_norm]; norm_num
  have hM : M = a₀ * 1 := by dsimp [M, K_norm]; rw [hK_norm]
  have hQ_const : Q_const = (6 * g2ρ * 3 ^ 2 + (1 - g2ρ) * (2 ^ 2 + 2 * 2 : ℝ) * 2 ^ 2) /
      ((1 - g2ρ) * (1 - g2ρ ^ 2)) := by
    dsimp [Q_const]; rw [htr_WtP, h_mat_WtP]
  have hE_val : E_fn (M / K_norm) = (4 * (2 : ℝ) / (g2ρ ^ (-(1 / 2 : ℝ)) - 1)) *
      Real.exp (-((1 - g2ρ ^ (1 / 4 : ℝ)) ^ 2 / (2 * (2 : ℝ) * 2 * 1 * 1)) * (M / 1) ^ 2) := by
    dsimp [E_fn, K_norm]; rw [hWt_norm, hP_norm, hP_inv_norm, hK_norm]
  have hC₁ : C₁ = Real.sqrt (2 * 1 / (1 - g2ρ)) := by
    dsimp [C₁]; rw [htr_WP, h_mat_PQ₁]
  have hC₂ : C₂ = 1 * 1 * 1 := by
    dsimp [C₂]; rw [hΔ₁_norm, h_mat_P₀Q₁, hsum]
  have hC₃ : C₃ = 1 * 1 := by
    dsimp [C₃]; rw [hΔ₂_norm, hP₀_inv_norm]
  have hC₄ : C₄ = (2 : ℝ) ^ (3 / 4 : ℝ) *
      (Q_const * 3 ^ 2 + (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P₀ ^ 2) ^ (1 / 4 : ℝ) := by
    dsimp [C₄]; rw [h_mat_PP₀]
  have hG : G = C₄ * ((2 : ℝ) * E_fn (M / K_norm)) ^ (1 / 4 : ℝ) := by
    dsimp [G]
  obtain ⟨hM_pos, hM_sq, hM_lt6, hgap⟩ := group2_scalar_gap_bound g2ρ a₀ M Q_const
    (E_fn (M / K_norm)) C₁ C₂ C₃ C₄ G (posDefMatNorm W_tilde⁻¹ g2P₀)
    hρ_pos hρ_half hρ_m2 h1mρ4_ge h1mρ4_le ha₀ hM hQ_const hE_val hC₁ hC₂ hC₃ hx_nn hx_le hC₄ hG
  exact ⟨hK_norm, hM_pos, hM_sq, hM_lt6, hgap⟩

private lemma group2_nominal_cost_le :
    lqCost g2μ g2Q g2R
      (fun k ω ↦ linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
      (fun k ω ↦ Matrix.toEuclideanLin g2K₁
        (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)) ≤ 2 := by
  have hw_meas : ∀ k, Measurable (g2w k) := fun k ↦ measurable_pi_apply k
  have hw_law : ∀ k, HasLaw (g2w k) (multivariateGaussian 0 1) g2μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨_, _, hw_mem4⟩ := gaussian_noise_moments Matrix.PosDef.one hw_law
  have hw_mem2 : ∀ k, MemLp (g2w k) 2 g2μ := fun k ↦ (hw_mem4 k).mono_exponent (by norm_num)
  have hw_sq : ∀ k, ∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ = 2 := fun k ↦ by
    have h1 : ∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ =
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂(g2μ.map (g2w k)) :=
      (integral_map (hw_meas k).aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm
    rw [h1, (hw_law k).map_eq, multivariateGaussian_zero_one,
      ProbabilityTheory.integral_norm_sq_stdGaussian, Fintype.card_fin]
    norm_num
  have hcost_succ : ∀ k,
      (fun ω ↦ stageCost g2Q g2R
          (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) (k + 1))
          (Matrix.toEuclideanLin g2K₁
            (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) (k + 1)))) =
        fun ω ↦ ‖g2w k ω‖ ^ 2 := fun k ↦ by
    have hsucc : ∀ ω, linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) (k + 1) = g2w k ω :=
      fun ω ↦ by simp
    ext ω
    rw [hsucc ω, stageCost_def, map_zero, LinearMap.zero_apply, posDefVecNorm_zero,
      zero_pow (by norm_num), add_zero, posDefVecNorm_def, CFC.sqrt_one,
      Matrix.toEuclideanCLM_apply, toEuclideanLin_one_apply]
  have hnom_int : ∀ k, Integrable (fun ω ↦ stageCost g2Q g2R
      (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
      (Matrix.toEuclideanLin g2K₁
        (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k))) g2μ := by
    intro k
    rcases k with _ | k
    · simp [stageCost_def]
    · rw [hcost_succ k]; exact (hw_mem2 k).norm.integrable_sq
  have hnom_bdd : ∀ k, ∫ ω, stageCost g2Q g2R
      (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
      (Matrix.toEuclideanLin g2K₁
        (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)) ∂g2μ ≤ 2 := by
    intro k
    rcases k with _ | k
    · simp [stageCost_def]
    · rw [hcost_succ k, hw_sq k]
  exact lqCost_le_of_forall_integral_le g2μ g2Q g2R _ _ (by norm_num) hnom_int hnom_bdd

private lemma group2_noise_props :
    (∀ k, Measurable (g2w k)) ∧ iIndepFun g2w g2μ ∧
    (∀ k, HasLaw (g2w k) (multivariateGaussian 0 1) g2μ) ∧
    (∀ k, ∫ ω, g2w k ω ∂g2μ = 0) ∧
    (∀ k, TauCeti.covMatrix (g2μ.map (g2w k)) = 1) ∧
    (∀ k, MemLp (g2w k) 4 g2μ) ∧
    (∀ k, MemLp (g2w k) 2 g2μ) ∧
    (∀ k, ∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ = 2) := by
  have hw_meas : ∀ k, Measurable (g2w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun g2w g2μ := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hw_law : ∀ k, HasLaw (g2w k) (multivariateGaussian 0 1) g2μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨hw_mean, hw_cov, hw_mem4⟩ := gaussian_noise_moments Matrix.PosDef.one hw_law
  have hw_mem2 : ∀ k, MemLp (g2w k) 2 g2μ := fun k ↦ (hw_mem4 k).mono_exponent (by norm_num)
  have hw_sq : ∀ k, ∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ = 2 := fun k ↦ by
    have h1 : ∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ =
        ∫ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 ∂(g2μ.map (g2w k)) :=
      (integral_map (hw_meas k).aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm
    rw [h1, (hw_law k).map_eq, multivariateGaussian_zero_one,
      ProbabilityTheory.integral_norm_sq_stdGaussian, Fintype.card_fin]
    norm_num
  exact ⟨hw_meas, hw_indep, hw_law, hw_mean, hw_cov, hw_mem4, hw_mem2, hw_sq⟩

private lemma group2_switched_mem2 (M : ℝ) (hM_nn : 0 ≤ M) :
    let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    (∀ k ω, x (k + 1) ω = u k ω + g2w k ω) ∧
    (∀ k ω, x (k + 1) ω 1 = g2w k ω 1) ∧
    (∀ k, MemLp (x k) 2 g2μ) ∧
    (∀ k, MemLp (u k) 2 g2μ) := by
  intro x u
  obtain ⟨hw_meas, _, _, _, _, hw_mem4, _, _⟩ := group2_noise_props
  have hu_coord1 : ∀ k ω, u k ω 1 = 0 := fun k ω ↦ by
    dsimp [u]
    rw [switchedInput_def, switchStep_def]
    split_ifs <;> simp [Matrix.mulVec]
  have hx_succ_eq : ∀ k ω, x (k + 1) ω = u k ω + g2w k ω := fun k ω ↦ by
    dsimp [x, u]; simp
  have hx_coord1 : ∀ k ω, x (k + 1) ω 1 = g2w k ω 1 := fun k ω ↦ by
    rw [hx_succ_eq k ω, PiLp.add_apply, hu_coord1 k ω, zero_add]
  have hx_mem2 : ∀ k, MemLp (x k) 2 g2μ := fun k ↦
    (memLp_switchedState_four g2A g2B g2K₁ g2K₀ M g2t hw_meas hw_mem4 k).mono_exponent
      (by norm_num)
  have hu_mem2 : ∀ k, MemLp (u k) 2 g2μ := by
    intro k
    have hdiff : MemLp (fun ω ↦ u k ω - Matrix.toEuclideanLin g2K₀ (x k ω)) 2 g2μ := by
      have hw_path :
          Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) ↦ (fun s : ℕ ↦ g2w s ω)) :=
        measurable_pi_iff.mpr hw_meas
      exact MemLp.of_bound
        (((measurable_switchedInput g2A g2B g2K₁ g2K₀ M g2t k).comp hw_path).sub
          ((measurable_toEuclideanLin g2K₀).comp
            ((measurable_switchedState g2A g2B g2K₁ g2K₀ M g2t k).comp
              hw_path))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun ω ↦ switchStep_diff_norm_le g2K₁ g2K₀ hM_nn g2t _ _)
    have hK₀ : MemLp (fun ω ↦ Matrix.toEuclideanLin g2K₀ (x k ω)) 2 g2μ :=
      g2K₀.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hx_mem2 k)
    have heq : u k = (fun ω ↦ Matrix.toEuclideanLin g2K₀ (x k ω)) +
        (fun ω ↦ u k ω - Matrix.toEuclideanLin g2K₀ (x k ω)) := by
      ext ω; simp
    rw [heq]; exact hK₀.add hdiff
  exact ⟨hx_succ_eq, hx_coord1, hx_mem2, hu_mem2⟩

private lemma group2_switched_x_sq_ge2 (M : ℝ) (hM_nn : 0 ≤ M) (k : ℕ) :
    2 ≤ ∫ ω, ‖switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) (k + 1)‖ ^ 2 ∂g2μ := by
  let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  obtain ⟨hw_meas, hw_indep, _, hw_mean, _, _, hw_mem2, hw_sq⟩ := group2_noise_props
  obtain ⟨hx_succ_eq, _, _, hu_mem2⟩ := group2_switched_mem2 M hM_nn
  change ∀ k ω, x (k + 1) ω = u k ω + g2w k ω at hx_succ_eq
  have hpt : ∀ ω, ‖x (k + 1) ω‖ ^ 2 =
      ‖u k ω‖ ^ 2 + 2 * ⟪u k ω, g2w k ω⟫_ℝ + ‖g2w k ω‖ ^ 2 := fun ω ↦ by
    rw [hx_succ_eq k ω, norm_add_sq_real]
  have hcongr_u : ∀ v₁ v₂ : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ s < k, v₁ s = v₂ s) →
      (switchStep g2K₁ g2K₀ M g2t (switchedState g2A g2B g2K₁ g2K₀ M g2t v₁ k)
        (switchedCounter g2A g2B g2K₁ g2K₀ M g2t v₁ k)).1 =
      (switchStep g2K₁ g2K₀ M g2t (switchedState g2A g2B g2K₁ g2K₀ M g2t v₂ k)
        (switchedCounter g2A g2B g2K₁ g2K₀ M g2t v₂ k)).1 := fun v₁ v₂ hv ↦ by
    rw [switchedState_congr_of_lt g2A g2B g2K₁ g2K₀ M g2t hv,
      switchedCounter_congr_of_lt g2A g2B g2K₁ g2K₀ M g2t hv]
  have hind : IndepFun (u k) (g2w k) g2μ :=
    indepFun_of_factors_range_Ico hw_meas hw_indep k (k + 1)
      (measurable_switchedInput g2A g2B g2K₁ g2K₀ M g2t k) hcongr_u
      (measurable_pi_apply k) fun v₁ v₂ hv ↦
        hv k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)
  have hbil : ∫ ω, (innerSL ℝ) (u k ω) (g2w k ω) ∂g2μ = 0 := by
    rw [hind.integral_bilin ((hu_mem2 k).integrable one_le_two)
      ((hw_mem2 k).integrable one_le_two) (innerSL ℝ), hw_mean k, map_zero]
  have hint_u2 : Integrable (fun ω ↦ ‖u k ω‖ ^ 2) g2μ := (hu_mem2 k).norm.integrable_sq
  have hint_bil : Integrable (fun ω ↦ ⟪u k ω, g2w k ω⟫_ℝ) g2μ :=
    hind.integrable_bilin ((hu_mem2 k).integrable one_le_two)
      ((hw_mem2 k).integrable one_le_two) (innerSL ℝ)
  have hint_w2 : Integrable (fun ω ↦ ‖g2w k ω‖ ^ 2) g2μ := (hw_mem2 k).norm.integrable_sq
  have hint_sum2 : Integrable (fun ω ↦ ‖u k ω‖ ^ 2 + 2 * ⟪u k ω, g2w k ω⟫_ℝ) g2μ :=
    hint_u2.add (hint_bil.const_mul 2)
  change 2 ≤ ∫ ω, ‖x (k + 1) ω‖ ^ 2 ∂g2μ
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add hint_sum2 hint_w2,
    integral_add hint_u2 (hint_bil.const_mul 2), integral_const_mul]
  change (∫ ω, ‖u k ω‖ ^ 2 ∂g2μ) + 2 * (∫ ω, (innerSL ℝ) (u k ω) (g2w k ω) ∂g2μ) +
      (∫ ω, ‖g2w k ω‖ ^ 2 ∂g2μ) ≥ 2
  rw [hbil, hw_sq k, mul_zero, add_zero]
  linarith only [integral_nonneg (μ := g2μ) fun ω ↦ sq_nonneg ‖u k ω‖]

private lemma group2_switched_u_sq_ge (M : ℝ) (hM_nn : 0 ≤ M) (hM_lt6 : M < 6) (k : ℕ) :
    32 * ((1 / 10 : ℝ) * (1 / (3 * 3 ^ 19))) ≤
      ∫ ω, ‖switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) (k + 1)‖ ^ 2 ∂g2μ := by
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  obtain ⟨hw_meas, _, _, _, _, _, _, _⟩ := group2_noise_props
  obtain ⟨_, hx_coord1, _, hu_mem2⟩ := group2_switched_mem2 M hM_nn
  change ∀ k ω, x (k + 1) ω 1 = g2w k ω 1 at hx_coord1
  let S : Set Ω := {ω | g2w k ω 1 ∈ Set.Icc (6 : ℝ) (61 / 10)}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (hw_meas k))
  have hS_prob : (1 / 10 : ℝ) * (1 / (3 * 3 ^ 19)) ≤ g2μ.real S := by
    have hw_law1 : HasLaw (fun ω ↦ g2w k ω 1) (gaussianReal 0 1) g2μ :=
      hasLaw_coord_infinitePi_gaussian (n := 2) k 1
    have hIcc := gaussianReal_zero_one_Icc_ge (a := 6) (b := 61 / 10) (by norm_num)
      (by positivity) fun v hv ↦ gaussianPDFReal_zero_one_ge_of_sq_le (k := 19) (by
        have hv1 : 0 ≤ v := by linarith only [hv.1]
        push_cast
        nlinarith only [hv.1, hv.2, hv1])
    have hmap : (gaussianReal 0 1).real (Set.Icc 6 (61 / 10)) = g2μ.real S := by
      rw [← hw_law1.map_eq, map_measureReal_apply_of_aemeasurable hw_law1.aemeasurable
        measurableSet_Icc]
      rfl
    have hsub : (61 / 10 : ℝ) - 6 = 1 / 10 := by norm_num
    rw [hsub] at hIcc
    exact hmap ▸ hIcc
  have hpt : ∀ ω, S.indicator (fun _ ↦ (32 : ℝ)) ω ≤ ‖u (k + 1) ω‖ ^ 2 := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hw6 : 6 ≤ g2w k ω 1 := hω.1
      have htrig : M ≤ ‖Matrix.toEuclideanLin (g2K₁ - g2K₀) (x (k + 1) ω)‖ := by
        have hnorm_eq :
            ‖Matrix.toEuclideanLin (g2K₁ - g2K₀) (x (k + 1) ω)‖ = |g2w k ω 1| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs,
            Real.sqrt_sq_eq_abs, hx_coord1]
        rw [hnorm_eq]
        linarith only [hM_lt6, hw6, le_abs_self (g2w k ω 1)]
      have hu_eq : u (k + 1) ω = Matrix.toEuclideanLin g2K₀ (x (k + 1) ω) := by
        dsimp [u]
        rw [switchedInput_def, switchStep_def]
        split_ifs <;> rfl
      have hu_sq : ‖u (k + 1) ω‖ ^ 2 = (g2w k ω 1) ^ 2 := by
        rw [hu_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_coord1]
      rw [hu_sq]
      nlinarith only [hw6]
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hint_ind : ∫ ω, S.indicator (fun _ ↦ (32 : ℝ)) ω ∂g2μ = 32 * g2μ.real S := by
    have heq : S.indicator (fun _ ↦ (32 : ℝ)) = fun ω ↦ 32 * S.indicator (1 : Ω → ℝ) ω := by
      ext ω; by_cases h : ω ∈ S <;> simp [h]
    rw [heq, integral_const_mul, integral_indicator_one hS_meas]
  calc 32 * ((1 / 10 : ℝ) * (1 / (3 * 3 ^ 19)))
      ≤ 32 * g2μ.real S := mul_le_mul_of_nonneg_left hS_prob (by norm_num)
    _ = ∫ ω, S.indicator (fun _ ↦ (32 : ℝ)) ω ∂g2μ := hint_ind.symm
    _ ≤ ∫ ω, ‖u (k + 1) ω‖ ^ 2 ∂g2μ :=
        integral_mono ((integrable_const _).indicator hS_meas)
          (hu_mem2 (k + 1)).norm.integrable_sq hpt

private lemma group2_switched_stage_ub (M : ℝ) (hM_nn : 0 ≤ M) :
    let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    ∃ J_ub : ℝ, 0 ≤ J_ub ∧ ∀ k, ∫ ω, stageCost g2Q g2R (x k ω) (u k ω) ∂g2μ ≤ J_ub := by
  intro x u
  obtain ⟨hw_meas, _, _, hw_mean, hw_cov, _, hw_mem2, _⟩ := group2_noise_props
  obtain ⟨_, _, hx_mem2, hu_mem2⟩ := group2_switched_mem2 M hM_nn
  obtain ⟨_, _, _, hP₀, _, hρ₀0, hρ₀1, _, _, _, _, _, _, hdec₀, _, _, _, _⟩ :=
    group2_system_hyps
  have hstage_int : ∀ k, Integrable (fun ω ↦ stageCost g2Q g2R (x k ω) (u k ω)) g2μ := by
    intro k
    have heq : (fun ω ↦ stageCost g2Q g2R (x k ω) (u k ω)) =
        fun ω ↦ ‖x k ω‖ ^ 2 + ‖u k ω‖ ^ 2 := by
      ext ω; simp [stageCost_def, posDefVecNorm_def, CFC.sqrt_one]
    rw [heq]; exact (hx_mem2 k).norm.integrable_sq.add (hu_mem2 k).norm.integrable_sq
  let J_ub : ℝ :=
    (12 * (1 + (1 / 2 : ℝ)) * ‖g2B‖ ^ 2 * ‖g2P₀‖ / (1 - 1 / 2) ^ 2 + 3 * ‖g2R‖) * M ^ 2 +
      12 * (1 + (1 / 2 : ℝ)) * (g2W * g2P₀).trace / (1 - 1 / 2) ^ 2
  have hJ_ub_nn : 0 ≤ J_ub := by
    dsimp [J_ub]
    have htr : 0 ≤ (g2W * g2P₀).trace := by
      simp [Matrix.trace]
      norm_num
    positivity
  refine ⟨J_ub, hJ_ub_nn, fun k ↦ ?_⟩
  have h1 : ∀ ω, stageCost g2Q g2R (x k ω) (u k ω) ≤
      3 * (posDefVecNorm g2P₀ (x k ω) ^ 2 + M ^ 2 * ‖g2R‖) := fun ω ↦ by
    have hnorm_u : ‖u k ω‖ ≤ ‖x k ω‖ + M := by
      have hdiff := switchStep_diff_norm_le g2K₁ g2K₀ hM_nn g2t (x k ω)
        (switchedCounter g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k)
      have hu_norm : ‖Matrix.toEuclideanLin g2K₀ (x k ω)‖ ≤ ‖x k ω‖ := by
        have h := g2K₀.l2_opNorm_mulVec (x k ω)
        rw [K0_2d_opNorm, one_mul] at h
        exact h
      calc ‖u k ω‖ = ‖(u k ω - Matrix.toEuclideanLin g2K₀ (x k ω)) +
            Matrix.toEuclideanLin g2K₀ (x k ω)‖ := by abel_nf
        _ ≤ ‖u k ω - Matrix.toEuclideanLin g2K₀ (x k ω)‖ +
            ‖Matrix.toEuclideanLin g2K₀ (x k ω)‖ := norm_add_le _ _
        _ ≤ M + ‖x k ω‖ := add_le_add hdiff hu_norm
        _ = ‖x k ω‖ + M := add_comm _ _
    have hxP₀ : ‖x k ω‖ ^ 2 ≤ posDefVecNorm g2P₀ (x k ω) ^ 2 := by
      rw [posDefVecNorm_sq_eq_dotProduct hP₀.posSemidef, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith only [sq_nonneg (x k ω 1)]
    have hR1 : ‖g2R‖ = 1 := by simp
    have hsq_u : ‖u k ω‖ ^ 2 ≤ 2 * (‖x k ω‖ ^ 2 + M ^ 2) := by
      calc ‖u k ω‖ ^ 2 ≤ (‖x k ω‖ + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
        _ ≤ 2 * (‖x k ω‖ ^ 2 + M ^ 2) := by nlinarith only [sq_nonneg (‖x k ω‖ - M)]
    rw [stageCost_def, posDefVecNorm_def, posDefVecNorm_def, CFC.sqrt_one, hR1, mul_one]
    simp only [Matrix.toEuclideanCLM_apply, toEuclideanLin_one_apply]
    linarith only [hxP₀, hsq_u, sq_nonneg M]
  have hEV := lemma_ev g2A g2B g2K₁ g2K₀ g2P₀ g2W M (1 / 2) g2t g2w hP₀ ⟨hρ₀0, hρ₀1⟩ hdec₀ hM_nn
    hw_meas hw_mem2 hw_mean hw_cov k
  have hint_x : Integrable (fun ω ↦ posDefVecNorm g2P₀ (x k ω) ^ 2) g2μ := by
    have h4 : MemLp (fun ω ↦ posDefVecNorm g2P₀ (x k ω)) 2 g2μ := by
      have heq : (fun ω ↦ posDefVecNorm g2P₀ (x k ω)) =
          fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt g2P₀) (x k ω)‖ := by
        ext ω; rw [posDefVecNorm_def]
      rw [heq]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt g2P₀)).comp_memLp' (hx_mem2 k)).norm
    exact h4.integrable_sq
  have hmono := integral_mono (hstage_int k)
    ((hint_x.add (integrable_const _)).const_mul 3) h1
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hint_x (integrable_const _), integral_const,
    probReal_univ, one_smul] at hmono
  have halg : 3 * (4 * (1 + (1 / 2 : ℝ)) * (M ^ 2 * ‖g2B‖ ^ 2 * ‖g2P₀‖ + (g2W * g2P₀).trace) /
      (1 - 1 / 2) ^ 2 + M ^ 2 * ‖g2R‖) = J_ub := by dsimp [J_ub]; ring
  linarith only [hmono, hEV, halg]

private lemma group2_switched_stage_bounds (M : ℝ) (hM_nn : 0 ≤ M) (_hM_sq : 32 ≤ M ^ 2)
    (hM_lt6 : M < 6) :
    let c₀ : ℝ := 32 * ((1 / 10 : ℝ) * (1 / (3 * 3 ^ 19)))
    let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
    (∀ k, Integrable (fun ω ↦ stageCost g2Q g2R (x k ω) (u k ω)) g2μ) ∧
    (∀ k, 2 + c₀ ≤ ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ) ∧
    ∃ J_ub : ℝ, 0 ≤ J_ub ∧ ∀ k, ∫ ω, stageCost g2Q g2R (x k ω) (u k ω) ∂g2μ ≤ J_ub := by
  intro c₀ x u
  obtain ⟨_, _, hx_mem2, hu_mem2⟩ := group2_switched_mem2 M hM_nn
  have hstage_int : ∀ k, Integrable (fun ω ↦ stageCost g2Q g2R (x k ω) (u k ω)) g2μ := by
    intro k
    have heq : (fun ω ↦ stageCost g2Q g2R (x k ω) (u k ω)) =
        fun ω ↦ ‖x k ω‖ ^ 2 + ‖u k ω‖ ^ 2 := by
      ext ω; simp [stageCost_def, posDefVecNorm_def, CFC.sqrt_one]
    rw [heq]; exact (hx_mem2 k).norm.integrable_sq.add (hu_mem2 k).norm.integrable_sq
  have hstage_ge : ∀ k, 2 + c₀ ≤ ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ := by
    intro k
    have heq : (fun ω ↦ stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω)) =
        fun ω ↦ ‖x (k + 1) ω‖ ^ 2 + ‖u (k + 1) ω‖ ^ 2 := by
      ext ω; simp [stageCost_def, posDefVecNorm_def, CFC.sqrt_one]
    rw [heq, integral_add (hx_mem2 (k + 1)).norm.integrable_sq
      (hu_mem2 (k + 1)).norm.integrable_sq]
    exact add_le_add (group2_switched_x_sq_ge2 M hM_nn k) (group2_switched_u_sq_ge M hM_nn hM_lt6 k)
  exact ⟨hstage_int, hstage_ge, group2_switched_stage_ub M hM_nn⟩

private lemma group2_switched_lower_bound (M : ℝ) (hM_nn : 0 ≤ M) (hM_sq : 32 ≤ M ^ 2)
    (hM_lt6 : M < 6) :
    lqCost g2μ g2Q g2R
        (fun k ω ↦ linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin g2K₁
          (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)) ≤ 2 ∧
    2 + 1 / 10 ^ 10 < lqCost g2μ g2Q g2R
        (fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k)
        (fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k) := by
  refine ⟨group2_nominal_cost_le, ?_⟩
  let x := fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  let u := fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k
  let c₀ : ℝ := 32 * ((1 / 10 : ℝ) * (1 / (3 * 3 ^ 19)))
  have hc₀_gt : 1 / 10 ^ 10 < c₀ := by dsimp [c₀]; norm_num
  obtain ⟨hstage_int, hstage_ge, J_ub, hJ_ub_nn, hint_sum⟩ :=
    group2_switched_stage_bounds M hM_nn hM_sq hM_lt6
  let avg : ℕ → ℝ := fun T ↦
    (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost g2Q g2R (x k ω) (u k ω) ∂g2μ
  have havg_bdd : ∀ T, avg T ≤ J_ub + 1 := by
    intro T
    by_cases hT : T = 0
    · subst hT; simpa [avg] using by linarith
    · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      dsimp [avg]
      rw [integral_finsetSum _ fun k _ ↦ hstage_int k]
      calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, stageCost g2Q g2R (x k ω) (u k ω) ∂g2μ
          ≤ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, J_ub := by
            gcongr with k _; exact hint_sum k
        _ = J_ub := by simp [inv_mul_cancel_left₀ hT_pos.ne']
        _ ≤ J_ub + 1 := by linarith
  have havg_ge : ∀ T : ℕ, 1 ≤ T → (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (2 + c₀) ≤ avg T := by
    intro T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    dsimp [avg]
    rw [integral_finsetSum _ fun k _ ↦ hstage_int k]
    have hsplit : ∑ k ∈ Finset.range T, ∫ ω, stageCost g2Q g2R (x k ω) (u k ω) ∂g2μ =
        (∫ ω, stageCost g2Q g2R (x 0 ω) (u 0 ω) ∂g2μ) +
          ∑ k ∈ Finset.range (T - 1),
            ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ := by
      have hT_eq : T = (T - 1) + 1 := by omega
      conv_lhs => rw [hT_eq, Finset.sum_range_succ']
      rw [add_comm]
    rw [hsplit]
    have h0_nn : 0 ≤ ∫ ω, stageCost g2Q g2R (x 0 ω) (u 0 ω) ∂g2μ :=
      integral_nonneg fun ω ↦ stageCost_nonneg g2Q g2R _ _
    have hsum_ge : ((T - 1 : ℕ) : ℝ) * (2 + c₀) ≤
        ∑ k ∈ Finset.range (T - 1),
          ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ := by
      calc ((T - 1 : ℕ) : ℝ) * (2 + c₀) = ∑ _k ∈ Finset.range (T - 1), (2 + c₀) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (T - 1),
            ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ :=
          Finset.sum_le_sum fun k _ ↦ hstage_ge k
    calc (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (2 + c₀)
        = (T : ℝ)⁻¹ * (((T - 1 : ℕ) : ℝ) * (2 + c₀)) := by ring
      _ ≤ (T : ℝ)⁻¹ * ((∫ ω, stageCost g2Q g2R (x 0 ω) (u 0 ω) ∂g2μ) +
            ∑ k ∈ Finset.range (T - 1),
              ∫ ω, stageCost g2Q g2R (x (k + 1) ω) (u (k + 1) ω) ∂g2μ) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hT_pos.le)
  have hlim_c : Tendsto (fun T : ℕ ↦ (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (2 + c₀))
      atTop (𝓝 (2 + c₀)) := by
    have h1 : Tendsto (fun T : ℕ ↦ ((T : ℝ) - 1) / (T : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun T : ℕ ↦ (1 : ℝ) - (T : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hT_pos]
    have h2 : Tendsto (fun T : ℕ ↦ (((T - 1 : ℕ) : ℝ) / (T : ℝ))) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      rw [Nat.cast_sub hT, Nat.cast_one]
    simpa using h2.mul_const (2 + c₀)
  have hJ_ge : 2 + c₀ ≤ lqCost g2μ g2Q g2R x u := by
    by_contra hlt
    push Not at hlt
    set m : ℝ := (lqCost g2μ g2Q g2R x u + (2 + c₀)) / 2
    have hm1 : lqCost g2μ g2Q g2R x u < m := left_lt_add_div_two.mpr hlt
    have hm2 : m < 2 + c₀ := add_div_two_lt_right.mpr hlt
    have hbdd : IsBoundedUnder (· ≤ ·) atTop avg :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall havg_bdd)
    have hev1 : ∀ᶠ T in atTop, avg T < m :=
      Filter.eventually_lt_of_limsup_lt (by simpa [lqCost_def] using hm1) hbdd
    have hev2 : ∀ᶠ T in atTop, m < (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (2 + c₀) :=
      hlim_c.eventually (Ioi_mem_nhds hm2)
    have hev3 : ∀ᶠ T in atTop, (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (2 + c₀) ≤ avg T :=
      (eventually_ge_atTop 1).mono havg_ge
    obtain ⟨T, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
    linarith
  exact (add_lt_add_of_le_of_lt le_rfl hc₀_gt).trans_le hJ_ge

/-- **Counterexample to the literal `thm:gap` inequality (`theory.tex`, line 133)** on a 2D
nilpotent controllable system at small $\rho = 2^{-400}$: all standing, Lyapunov, and Gaussian
hypotheses hold, while $2 C_1 C_2 \mathcal{G} + (C_2^2 + C_3)\mathcal{G}^2 < 10^{-12} <
10^{-10} < J^{K_1, M, t} - J^{K_1}$. -/
theorem counterexample_thm_gap_small_rho :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B K₁ K₀ Q R W P₀ P : Matrix (Fin 2) (Fin 2) ℝ) (ρ₀ ρ M : ℝ) (t : ℕ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧ 0 < M ∧ 0 < ‖K₁ - K₀‖ ∧
      Matrix.IsControllable A B ∧
      (A + B * K₀).IsSchurStable ∧ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) ∧
      (∀ k, ∫ ω, w k ω ∂μ = 0) ∧
      (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
      let W_tilde := steadyStateNoiseCov A B K₀ W
      let K_norm := ‖K₁ - K₀‖
      let a₀ := Real.sqrt (8 * (2 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹
      let Q₁ := Q + K₁ᵀ * R * K₁
      let A₁ := A + B * K₁
      let Δ₁ := B * (K₀ - K₁)
      let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
      let Q_const := (6 * ρ * (W_tilde * P).trace ^ 2 +
        (1 - ρ) * (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ P ^ 2) /
          ((1 - ρ) * (1 - ρ ^ 2))
      let E_fn : ℝ → ℝ := fun a ↦
        (4 * (2 : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
          Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
            (2 * (2 : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2)
      let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
      let C₂ := ‖Δ₁‖ * posDefMatNorm P₀ Q₁ * ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
      let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
      let C₄ := (2 : ℝ) ^ (3 / 4 : ℝ) *
        (Q_const * posDefMatNorm P P₀ ^ 2 +
          (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ P₀ ^ 2) ^ (1 / 4 : ℝ)
      let G := C₄ * ((t : ℝ) * E_fn (M / K_norm)) ^ (1 / 4 : ℝ)
      a₀ * K_norm ≤ M ∧
      ¬ (lqCost μ Q R
          (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
          (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
        lqCost μ Q R
          (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
          (fun k ω ↦ Matrix.toEuclideanLin K₁
            (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
        2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2) := by
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let W_tilde := steadyStateNoiseCov g2A g2B g2K₀ g2W
  let K_norm := ‖g2K₁ - g2K₀‖
  let a₀ := Real.sqrt (8 * (2 : ℝ) * ‖W_tilde‖ * ‖g2P‖ * ‖g2P⁻¹‖) * (1 - g2ρ ^ (1 / 4 : ℝ))⁻¹
  let M : ℝ := a₀ * K_norm
  obtain ⟨hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hS₀, hS₁, hlyap₀, hdec₀, hdec₁,
    hdec₀t, _, _⟩ := group2_system_hyps
  obtain ⟨hK_eq, hM_pos, hM_sq, hM_lt6, hgap_ub⟩ := group2_upper_bound
  change K_norm = 1 at hK_eq
  change 0 < M at hM_pos
  change 32 ≤ M ^ 2 at hM_sq
  change M < 6 at hM_lt6
  obtain ⟨hnom_le, hsw_gt⟩ := group2_switched_lower_bound M hM_pos.le hM_sq hM_lt6
  have hK_pos : 0 < K_norm := by rw [hK_eq]; norm_num
  have hw_meas : ∀ k, Measurable (g2w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun g2w g2μ := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hw_law : ∀ k, HasLaw (g2w k) (multivariateGaussian 0 g2W) g2μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨hw_mean, hw_cov, _⟩ := gaussian_noise_moments hW hw_law
  refine ⟨Ω, inferInstance, g2μ, inferInstance, g2A, g2B, g2K₁, g2K₀, g2Q, g2R, g2W, g2P₀, g2P,
    g2ρ₀, g2ρ, M, g2t, g2w,
    hQ, hR, hW, hP₀, hP, hρ₀0, hρ₀1, hρ0, hρ1, ht, hM_pos, hK_pos, isControllable_one g2A, hS₀,
    hS₁, hlyap₀, hdec₀, hdec₁, hdec₀t, hw_meas, hw_indep, hw_law, hw_mean, hw_cov, le_rfl, ?_⟩
  intro hle
  have hgap_ub' :
      2 * Real.sqrt ((g2W * g2P).trace * posDefMatNorm g2P (g2Q + g2K₁ᵀ * g2R * g2K₁) / (1 - g2ρ)) *
        (‖g2B * (g2K₀ - g2K₁)‖ * posDefMatNorm g2P₀ (g2Q + g2K₁ᵀ * g2R * g2K₁) *
          ∑' s : ℕ, inducedMatNorm (g2Q + g2K₁ᵀ * g2R * g2K₁) ((g2A + g2B * g2K₁) ^ s)) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) *
          ((6 * g2ρ * (W_tilde * g2P).trace ^ 2 +
            (1 - g2ρ) * (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P ^ 2) /
              ((1 - g2ρ) * (1 - g2ρ ^ 2)) * posDefMatNorm g2P g2P₀ ^ 2 +
            (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P₀ ^ 2) ^ (1 / 4 : ℝ) *
          ((g2t : ℝ) * ((4 * (2 : ℝ) / (g2ρ ^ (-(1 / 2 : ℝ)) - 1)) *
            Real.exp (-((1 - g2ρ ^ (1 / 4 : ℝ)) ^ 2 /
              (2 * (2 : ℝ) * ‖W_tilde‖ * ‖g2P‖ * ‖g2P⁻¹‖)) * (M / K_norm) ^ 2))) ^ (1 / 4 : ℝ)) +
      ((‖g2B * (g2K₀ - g2K₁)‖ * posDefMatNorm g2P₀ (g2Q + g2K₁ᵀ * g2R * g2K₁) *
          ∑' s : ℕ, inducedMatNorm (g2Q + g2K₁ᵀ * g2R * g2K₁) ((g2A + g2B * g2K₁) ^ s)) ^ 2 +
        ‖g2K₀ᵀ * g2R * g2K₀ - g2K₁ᵀ * g2R * g2K₁‖ * ‖g2P₀⁻¹‖) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) *
          ((6 * g2ρ * (W_tilde * g2P).trace ^ 2 +
            (1 - g2ρ) * (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P ^ 2) /
              ((1 - g2ρ) * (1 - g2ρ ^ 2)) * posDefMatNorm g2P g2P₀ ^ 2 +
            (2 ^ 2 + 2 * 2 : ℝ) * posDefMatNorm W_tilde⁻¹ g2P₀ ^ 2) ^ (1 / 4 : ℝ) *
          ((g2t : ℝ) * ((4 * (2 : ℝ) / (g2ρ ^ (-(1 / 2 : ℝ)) - 1)) *
            Real.exp (-((1 - g2ρ ^ (1 / 4 : ℝ)) ^ 2 /
              (2 * (2 : ℝ) * ‖W_tilde‖ * ‖g2P‖ * ‖g2P⁻¹‖)) * (M / K_norm) ^ 2))) ^
            (1 / 4 : ℝ)) ^ 2 <
      1 / 10 ^ 12 := hgap_ub
  have hnom_le' : lqCost g2μ g2Q g2R
        (fun k ω ↦ linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin g2K₁
          (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)) ≤ 2 := hnom_le
  have hsw_gt' : 2 + 1 / 10 ^ 10 < lqCost g2μ g2Q g2R
        (fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k)
        (fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k) := hsw_gt
  dsimp only [K_norm, W_tilde] at hgap_ub'
  have h1 : (1 / 10 ^ 10 : ℝ) < lqCost g2μ g2Q g2R
      (fun k ω ↦ switchedState g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k)
      (fun k ω ↦ switchedInput g2A g2B g2K₁ g2K₀ M g2t (fun s ↦ g2w s ω) k) -
      lqCost g2μ g2Q g2R
      (fun k ω ↦ linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)
      (fun k ω ↦ Matrix.toEuclideanLin g2K₁
        (linearFeedbackState g2A g2B g2K₁ (fun s ↦ g2w s ω) k)) :=
    lt_sub_iff_add_lt'.mpr ((add_le_add hnom_le' le_rfl).trans_lt hsw_gt')
  have h2 : (1 / 10 ^ 10 : ℝ) < 1 / 10 ^ 12 := h1.trans (lt_of_le_of_lt hle hgap_ub')
  norm_num at h2

end Group2SmallRhoGap

end Papers.arxiv_2210_14595
