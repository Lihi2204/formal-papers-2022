module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2203_03004.SystemModel

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Achievable Sum Rate Theorem, Médard Bound, and Appendix A Identities

This module formalizes Theorem 1 and Appendix A of `arXiv:2203.03004v2` under standard Lean
axioms:

1. **Appendix A matrix identities and rank-1 degeneracy**: the Woodbury matrix identity (74)-(75)
   via `Matrix.woodbury_inv_add_smul_mul`, Sylvester's determinant identity (76)-(77) via
   `InformationTheory.det_one_add_mul_comm` and its rank-1 specialization, and the rank-1
   determinant degeneracy witness for `N ≥ 2`.
2. **Médard worst-case uncorrelated noise mutual-information lower bound**: proved directly from
   the Donsker–Varadhan variational inequality
   (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`) and the planar Gaussian density of
   `InformationTheory.complexGaussian1D` via
   `TauCeti.Probability.multivariateGaussian_eq_withDensity`.
3. **Theorem 1 (user rates, sum rate, and non-vacuity witness)**: post-SIC received signal for
   User 1, interference-limited received signal for User 2, achievable rate lower bounds (9)-(11)
   and (79), vector-beamformer mutual-information invariance, and a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2203_03004.appendixA_woodbury_identity`,
  `Papers.arxiv_2203_03004.appendixA_woodbury_identity_posSemidef`,
  `Papers.arxiv_2203_03004.appendixA_conditional_cov_eq`,
  `Papers.arxiv_2203_03004.appendixA_sylvester_det`,
  `Papers.arxiv_2203_03004.appendixA_sylvester_det_rank1`,
  `Papers.arxiv_2203_03004.appendixA_rank1_det_zero`,
  `Papers.arxiv_2203_03004.appendixA_twoPiE_rank1_det_zero`.
* `Papers.arxiv_2203_03004.medard_mutualInfoRV_lower_bound`,
  `Papers.arxiv_2203_03004.medard_mutualInfoRV_bits_lower_bound`,
  `Papers.arxiv_2203_03004.medard_mutualInfoRV_bits_le_toReal`.
* `Papers.arxiv_2203_03004.user1PostSicSignal`, `Papers.arxiv_2203_03004.user2Signal`,
  `Papers.arxiv_2203_03004.theorem1_user1_rate`,
  `Papers.arxiv_2203_03004.theorem1_user2_rate`,
  `Papers.arxiv_2203_03004.theorem1_sum_rate`,
  `Papers.arxiv_2203_03004.theorem1_sum_rate_toReal`,
  `Papers.arxiv_2203_03004.exists_theorem1_nontrivial_witness`.

## Source correspondence

* Theorem 1 (`main.tex:358-373`): equations (9)-(11).
* Appendix A (`main.tex:1097-1150`): equations (71)-(79).

## Formalization Notes

* **Rank-1 determinant degeneracy (`main.tex:1104-1137`)**: Appendix A writes
  `log_2 det(2π e v_i)` and subtracts `log_2 det(...)` where `v_i = α_i^2 w_i w_i^H`. For
  `N ≥ 2` AP antennas, `v_i` has rank at most `1` so `det(v_i) = 0` and `det(2π e v_i) = 0`
  (`appendixA_rank1_det_zero`, `appendixA_twoPiE_rank1_det_zero`), making `log_2 det(2π e v_i)`
  degenerate. Theorem 1 remains valid for all `N ≥ 1` and is proved here directly via the scalar
  Donsker–Varadhan Médard bound (`medard_mutualInfoRV_lower_bound`).
* **Matrix-shape typo in `Γ_2` (`main.tex:1113`)**: Written `h^[2]H v_1 h^[2]` (an `N × N`
  matrix) instead of the scalar `h^[2] v_1 h^[2]H` (matching (72) and final rate (11) / (79)).
* **Conservative variance bound in `Γ_i` (`main.tex:1112` vs `1147-1148`)**: Equation (73)
  gives `∑_k σ_h^2 tr(v_k) + σ_n^2 = σ_h^2 (α_1^2 ‖w_1‖^2 + α_2^2 ‖w_2‖^2) + σ_n^2`, which
  is bounded above by `σ_h^2 (‖w_1‖^2 + ‖w_2‖^2) + σ_n^2` using `α_1^2 + α_2^2 = 1`, yielding
  the conservative minimum achievable rates (10)-(11) and (79).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators Matrix ComplexOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2203_03004

/-! ### 1. Matrix Woodbury, Sylvester, and Rank-1 Degeneracy -/

section MatrixIdentities

private lemma replicateCol_mul_replicateRow_mul {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.replicateCol (Fin 1) (star h) * (Matrix.replicateRow (Fin 1) h * V) =
      Matrix.vecMulVec (star h) h * V := by
  rw [← Matrix.mul_assoc]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma replicateRow_mul_replicateCol {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.replicateRow (Fin 1) h * V) * Matrix.replicateCol (Fin 1) (star h) =
      Matrix.of (fun _ _ : Fin 1 ↦ h ⬝ᵥ (V *ᵥ star h)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring)

private lemma replicateRow_mul_mul_replicateCol {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.replicateRow (Fin 1) h * V) * (1 : Matrix (Fin N) (Fin N) ℂ)⁻¹ *
        Matrix.replicateCol (Fin 1) (star h) =
      Matrix.of (fun _ _ : Fin 1 ↦ h ⬝ᵥ (V *ᵥ star h)) := by
  rw [inv_one, Matrix.mul_one, replicateRow_mul_replicateCol]

/-- Woodbury matrix identity for the rank-1 update `1 + Γ⁻¹ • (vecMulVec (star h) h * V)`. -/
theorem appendixA_woodbury_identity {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) {Γ : ℂ} (hΓ : Γ ≠ 0)
    (hden : Γ + h ⬝ᵥ (V *ᵥ star h) ≠ 0) :
    IsUnit (1 + Γ⁻¹ • (Matrix.vecMulVec (star h) h * V)) ∧
      (1 + Γ⁻¹ • (Matrix.vecMulVec (star h) h * V))⁻¹ =
        1 - (Γ + h ⬝ᵥ (V *ᵥ star h))⁻¹ • (Matrix.vecMulVec (star h) h * V) := by
  let A₁ : Matrix (Fin N) (Fin N) ℂ := 1
  let A₂ : Matrix (Fin N) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (star h)
  let A₄ : Matrix (Fin 1) (Fin N) ℂ := Matrix.replicateRow (Fin 1) h * V
  have hA₁ : IsUnit A₁ := isUnit_one
  have hc : Γ⁻¹ ≠ 0 := inv_ne_zero hΓ
  have hprod : A₂ * A₄ = Matrix.vecMulVec (star h) h * V :=
    replicateCol_mul_replicateRow_mul h V
  have hcap_eq : (Γ⁻¹)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) + A₄ * A₁⁻¹ * A₂ =
      Matrix.of (fun _ _ : Fin 1 ↦ Γ + h ⬝ᵥ (V *ᵥ star h)) := by
    rw [inv_inv, replicateRow_mul_mul_replicateCol]
    ext i j
    simp [Subsingleton.elim i j]
  have hC : IsUnit ((Γ⁻¹)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) + A₄ * A₁⁻¹ * A₂) := by
    rw [hcap_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simpa [isUnit_iff_ne_zero] using hden
  have hunit : IsUnit (1 + Γ⁻¹ • (Matrix.vecMulVec (star h) h * V)) := by
    rw [← hprod]
    exact (Matrix.isUnit_add_smul_mul_iff A₂ A₄ hc hA₁).mpr hC
  refine ⟨hunit, ?_⟩
  have hinv := Matrix.woodbury_inv_add_smul_mul hc hA₁ hC
  rw [hprod] at hinv
  rw [hinv, hcap_eq]
  have hcap_inv : (Matrix.of (fun _ _ : Fin 1 ↦ Γ + h ⬝ᵥ (V *ᵥ star h)))⁻¹ =
      (Γ + h ⬝ᵥ (V *ᵥ star h))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j,
      mul_inv_cancel₀ hden]
  rw [hcap_inv]
  dsimp only [A₁]
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hprod]

/-- Positive-semidefinite specialization of `appendixA_woodbury_identity` for `0 < Γ`. -/
theorem appendixA_woodbury_identity_posSemidef {N : ℕ} (h : Fin N → ℂ)
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V.PosSemidef) {Γ : ℝ} (hΓ : 0 < Γ) :
    IsUnit (1 + ((Γ : ℂ)⁻¹) • (Matrix.vecMulVec (star h) h * V)) ∧
      (1 + ((Γ : ℂ)⁻¹) • (Matrix.vecMulVec (star h) h * V))⁻¹ =
        1 - (((Γ : ℂ) + h ⬝ᵥ (V *ᵥ star h))⁻¹) • (Matrix.vecMulVec (star h) h * V) := by
  have hre : 0 ≤ (h ⬝ᵥ (V *ᵥ star h)).re := by
    have h0 := hV.re_dotProduct_nonneg (star h)
    simpa only [star_star, RCLike.re_eq_complex_re] using h0
  have hden : (Γ : ℂ) + h ⬝ᵥ (V *ᵥ star h) ≠ 0 := by
    intro heq
    have hre_eq := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre_eq
    linarith
  exact appendixA_woodbury_identity h V (Complex.ofReal_ne_zero.mpr hΓ.ne') hden

/-- Equivalence between the conditional covariance factor `V - (Γ + h V hᴴ)⁻¹ • (V hᴴ h V)` and
`V * (1 + Γ⁻¹ • (hᴴ h V))⁻¹`. -/
theorem appendixA_conditional_cov_eq {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) {Γ : ℂ} (hΓ : Γ ≠ 0)
    (hden : Γ + h ⬝ᵥ (V *ᵥ star h) ≠ 0) :
    V - (Γ + h ⬝ᵥ (V *ᵥ star h))⁻¹ • (V * Matrix.vecMulVec (star h) h * V) =
      V * (1 + Γ⁻¹ • (Matrix.vecMulVec (star h) h * V))⁻¹ := by
  rw [(appendixA_woodbury_identity h V hΓ hden).2, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- Sylvester determinant identity for `1 + Γ⁻¹ • (vecMulVec (star h) h * V)`. -/
theorem appendixA_sylvester_det {N : ℕ} (h : Fin N → ℂ)
    (V : Matrix (Fin N) (Fin N) ℂ) (Γ : ℂ) :
    (1 + Γ⁻¹ • (Matrix.vecMulVec (star h) h * V)).det =
      1 + Γ⁻¹ * (h ⬝ᵥ (V *ᵥ star h)) := by
  let A : Matrix (Fin N) (Fin 1) ℂ := Γ⁻¹ • Matrix.replicateCol (Fin 1) (star h)
  let B : Matrix (Fin 1) (Fin N) ℂ := Matrix.replicateRow (Fin 1) h * V
  have hAB : A * B = Γ⁻¹ • (Matrix.vecMulVec (star h) h * V) := by
    rw [Matrix.smul_mul, replicateCol_mul_replicateRow_mul]
  have hBA : B * A = Matrix.of (fun _ _ : Fin 1 ↦ Γ⁻¹ * (h ⬝ᵥ (V *ᵥ star h))) := by
    rw [Matrix.mul_smul, replicateRow_mul_replicateCol]
    ext i j
    simp
  rw [← hAB, PaperLib.InformationTheory.det_one_add_mul_comm A B, hBA, Matrix.det_unique]
  simp

/-- Rank-1 beamforming specialization of `appendixA_sylvester_det` for
`V = (α ^ 2 : ℂ) • vecMulVec w (star w)`. -/
theorem appendixA_sylvester_det_rank1 {N : ℕ} (h w : Fin N → ℂ) (α Γ : ℝ) :
    let V : Matrix (Fin N) (Fin N) ℂ := ((α ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec w (star w)
    (1 + ((Γ : ℂ)⁻¹) • (Matrix.vecMulVec (star h) h * V)).det =
      1 + ((α ^ 2 * ‖chanInner h w‖ ^ 2 / Γ : ℝ) : ℂ) := by
  dsimp only
  rw [appendixA_sylvester_det]
  have hmulVec : (Matrix.vecMulVec w (star w)) *ᵥ star h = (star (chanInner h w)) • w := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      chanInner_def, star_sum, star_mul', Pi.star_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : h ⬝ᵥ (((((α ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec w (star w)) *ᵥ star h)) =
      ((α ^ 2 * ‖chanInner h w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, hmulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← chanInner_def]
    have hnorm : chanInner h w * star (chanInner h w) = ((‖chanInner h w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_comm (star (chanInner h w)) (chanInner h w), hnorm, Complex.ofReal_mul]
  rw [hquad, Complex.ofReal_div, mul_comm ((Γ : ℂ)⁻¹), div_eq_mul_inv]

/-- Rank-1 determinant degeneracy witness: for `N ≥ 2` antennas, the rank-1 transmit covariance
matrix `V = (α ^ 2 : ℂ) • vecMulVec w (star w)` has determinant zero. -/
theorem appendixA_rank1_det_zero {N : ℕ} (hN : 2 ≤ N) (w : Fin N → ℂ) (α : ℝ) :
    let V : Matrix (Fin N) (Fin N) ℂ := ((α ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec w (star w)
    V.det = 0 := by
  dsimp only
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  by_cases hw0 : star w i₀ = 0
  · refine ⟨Pi.single i₀ 1, fun h ↦ ?_, ?_⟩
    · have h0 := congrFun h i₀
      simp at h0
    · ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Pi.zero_apply]
      rw [show star w i₀ = 0 from hw0, mul_zero, mul_zero]
  · let x : Fin N → ℂ := star w i₁ • Pi.single i₀ 1 - star w i₀ • Pi.single i₁ 1
    refine ⟨x, fun hx ↦ ?_, ?_⟩
    · have hx1 := congrFun hx i₁
      simp only [x, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply,
        hne.symm, ↓reduceIte, mul_zero, smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at hx1
      exact hw0 hx1
    · have hdot : star w ⬝ᵥ x = 0 := by
        simp only [x, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Pi.zero_apply]
      have hrow : ∑ j : Fin N, ((α ^ 2 : ℝ) : ℂ) * (w i * star w j) * x j =
          ((α ^ 2 : ℝ) : ℂ) * w i * (star w ⬝ᵥ x) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrow, hdot, mul_zero]

/-- Scaling the degenerate rank-1 transmit covariance matrix by `2π e` still yields zero
determinant when `N ≥ 2`. -/
theorem appendixA_twoPiE_rank1_det_zero {N : ℕ} (hN : 2 ≤ N) (w : Fin N → ℂ) (α : ℝ) :
    let V : Matrix (Fin N) (Fin N) ℂ := ((α ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec w (star w)
    (((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) • V).det = 0 := by
  dsimp only
  rw [Matrix.det_smul, appendixA_rank1_det_zero hN w α, mul_zero]

end MatrixIdentities

/-! ### 2. Médard Worst-Case Uncorrelated Noise Mutual-Information Bound -/

section MedardBound

private lemma posDef_finTwo_scale {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hdiag : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun _ ↦ ha

private lemma multivariateGaussianPDFReal_finTwo_scale (m u : EuclideanSpace ℝ (Fin 2))
    {v : ℝ} (hv : 0 < v) :
    TauCeti.Probability.multivariateGaussianPDFReal m
        ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u =
      (Real.pi * v)⁻¹ * Real.exp (-‖u - m‖ ^ 2 / v) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hv2 : 0 < v / 2 := div_pos hv zero_lt_two
  have hS_det : S.det = (v / 2) ^ 2 := by simp [S, Fintype.card_fin]
  have hS_inv : S⁻¹ = (v / 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hv2.ne',
      one_smul]
  have hlin : S⁻¹.toEuclideanLin (u - m) = (v / 2)⁻¹ • (u - m) := by
    rw [hS_inv]
    simp
  have hnorm : ⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ / 2 = ‖u - m‖ ^ 2 / v := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv.ne']
  have hrpow1 : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hrpow2 : S.det ^ (-(1 : ℝ) / 2) = (v / 2)⁻¹ := by
    rw [hS_det, ← Real.rpow_natCast, ← Real.rpow_mul hv2.le]
    norm_num [Real.rpow_neg_one]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ / 2) = _
  rw [hrpow1, hrpow2, neg_div, hnorm, ← neg_div]
  congr 1
  field_simp [Real.pi_pos.ne', hv.ne']

private lemma norm_sq_complex_sub (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * Complex.re (a * star b) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.re (z * star z) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h4 : Complex.re (b * star a) = Complex.re (a * star b) := by
    have hconj : star (a * star b) = b * star a := by simp [mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [hsq (a - b), hsq a, hsq b]
  have hexp : (a - b) * star (a - b) = a * star a + b * star b - (a * star b + b * star a) := by
    simp only [star_sub]
    ring
  rw [hexp, Complex.sub_re, Complex.add_re, Complex.add_re, h4]
  ring

/-- **Médard worst-case uncorrelated noise mutual-information lower bound** (nats):
if `X ~ CN(0, vX)` (`0 < vX`) and `Y = g * X + Z` where `Z` has finite second moment, is
uncorrelated with `X` (`∫ ω, X ω * star (Z ω) ∂P = 0`), and satisfies `∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ Γ`
(`0 < Γ`), then `ENNReal.ofReal (Real.log (1 + vX * ‖g‖ ^ 2 / Γ)) ≤ mutualInfoRV X Y P`. -/
theorem medard_mutualInfoRV_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → ℂ} {g : ℂ} {vX Γ : ℝ}
    (hvX : 0 < vX) (hΓ : 0 < Γ)
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 vX) P)
    (hY : Y = fun ω ↦ g * X ω + Z ω)
    (hZ_mem : MemLp Z 2 P)
    (hXZ : ∫ ω, X ω * star (Z ω) ∂P = 0)
    (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ Γ) :
    ENNReal.ofReal (Real.log (1 + vX * ‖g‖ ^ 2 / Γ)) ≤
      InformationTheory.mutualInfoRV X Y P := by
  by_cases hg : g = 0
  · subst hg
    simp
  let D : ℝ := ‖g‖ ^ 2 * vX + Γ
  have hD : 0 < D := by positivity
  let κ : ℂ := star g * ((vX / D : ℝ) : ℂ)
  let v_err : ℝ := vX * Γ / D
  have hv_err : 0 < v_err := by positivity
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ ^ 2 / vX - ‖p.1 - κ * p.2‖ ^ 2 / v_err
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact ((continuous_fst.norm.pow 2).div_const vX).sub
      (((continuous_fst.sub (continuous_const.mul continuous_snd)).norm.pow 2).div_const v_err)
  have hX_ae : AEMeasurable X P := hX.aemeasurable
  have hZ_ae : AEMeasurable Z P := hZ_mem.aestronglyMeasurable.aemeasurable
  have hY_ae : AEMeasurable Y P := by
    rw [hY]
    exact (hX_ae.const_mul g).add hZ_ae
  let μX : Measure ℂ := InformationTheory.complexGaussian1D 0 vX
  let μY : Measure ℂ := P.map Y
  let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (X ω, Y ω)
  have hρ_fst : ρ.fst = μX := by rw [Measure.fst_map_prodMk₀ hX_ae hY_ae, hX.map_eq]
  have hρ_snd : ρ.snd = μY := Measure.snd_map_prodMk₀ hX_ae hY_ae
  let S_X : Matrix (Fin 2) (Fin 2) ℝ := (vX / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S_err : Matrix (Fin 2) (Fin 2) ℝ := (v_err / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS_X : S_X.PosDef := posDef_finTwo_scale (div_pos hvX zero_lt_two)
  have hS_err : S_err.PosDef := posDef_finTwo_scale (div_pos hv_err zero_lt_two)
  have hinner_lint : ∀ y : ℂ,
      ∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (f (x, y))) ∂μX = ENNReal.ofReal (v_err / vX) := by
    intro y
    let e := InformationTheory.complexToR2
    let gy : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      fun u ↦ ENNReal.ofReal (Real.exp (f (e.symm u, y)))
    have hsymm_cont : Continuous e.symm := by
      rw [show (e.symm : EuclideanSpace ℝ (Fin 2) → ℂ) =
          fun u ↦ (u 0 : ℂ) + (u 1 : ℂ) * Complex.I from
        funext InformationTheory.complexToR2_symm_apply]
      fun_prop
    have hgy_meas : Measurable gy :=
      Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
        (hf_cont.measurable.comp (hsymm_cont.measurable.prodMk measurable_const)))
    have hmap_lin :
        ∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (f (x, y))) ∂μX = ∫⁻ u, gy u ∂(μX.map e) := by
      rw [lintegral_map hgy_meas e.measurable]
      exact lintegral_congr fun x ↦ by simp [gy]
    rw [hmap_lin, show μX = InformationTheory.complexGaussian1D 0 vX from rfl,
      InformationTheory.map_complexToR2_complexGaussian1D 0 hvX.le,
      InformationTheory.complexToR2_zero,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS_X 0,
      lintegral_withDensity_eq_lintegral_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S_X) hgy_meas]
    have hcongr : (fun u ↦ TauCeti.Probability.multivariateGaussianPDF 0 S_X u * gy u) =
        fun u ↦ ENNReal.ofReal (v_err / vX) *
          TauCeti.Probability.multivariateGaussianPDF (e (κ * y)) S_err u := by
      funext u
      simp only [TauCeti.Probability.multivariateGaussianPDF_def, gy]
      rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [multivariateGaussianPDFReal_finTwo_scale 0 u hvX,
        multivariateGaussianPDFReal_finTwo_scale (e (κ * y)) u hv_err, sub_zero]
      have hu1 : ‖e.symm u‖ ^ 2 = ‖u‖ ^ 2 := by
        have h := InformationTheory.norm_complexToR2 (e.symm u)
        rw [e.apply_symm_apply] at h
        exact congrArg (· ^ 2) h.symm
      have hu2 : ‖e.symm u - κ * y‖ ^ 2 = ‖u - e (κ * y)‖ ^ 2 := by
        have h := InformationTheory.norm_complexToR2 (e.symm u - κ * y)
        rw [InformationTheory.complexToR2_sub, e.apply_symm_apply] at h
        exact congrArg (· ^ 2) h.symm
      dsimp only [f]
      rw [hu1, hu2, mul_assoc, ← Real.exp_add]
      rw [show -‖u‖ ^ 2 / vX + (‖u‖ ^ 2 / vX - ‖u - e (κ * y)‖ ^ 2 / v_err) =
          -‖u - e (κ * y)‖ ^ 2 / v_err by ring, ← mul_assoc]
      congr 1
      field_simp [Real.pi_pos.ne', hvX.ne', hv_err.ne']
    simp_rw [Pi.mul_apply]
    rw [hcongr, lintegral_const_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF (e (κ * y)) S_err),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS_err _, measure_univ, mul_one]
  have hprod_lint :
      ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂(μX.prod μY) =
        ENNReal.ofReal (v_err / vX) := by
    have hf_meas : Measurable fun p : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (f p)) :=
      Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp hf_cont.measurable)
    rw [lintegral_prod_symm _ hf_meas.aemeasurable]
    simp_rw [hinner_lint]
    rw [lintegral_const, measure_univ, mul_one]
  have hef : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) (μX.prod μY) := by
    refine ⟨(Real.continuous_exp.comp hf_cont).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (Real.exp_pos _).le), hprod_lint]
    exact ENNReal.ofReal_lt_top
  have hlog_int : ∫ p : ℂ × ℂ, Real.exp (f p) ∂(μX.prod μY) = v_err / vX := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.comp hf_cont).aestronglyMeasurable, hprod_lint,
      ENNReal.toReal_ofReal (by positivity)]
  have hX_mem : MemLp X 2 P :=
    hX.memLp (InformationTheory.memLp_id_complexGaussian1D 0 vX 2 (by simp))
  have hY_mem : MemLp Y 2 P := by
    rw [hY]
    exact (hX_mem.const_mul g).add hZ_mem
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX_mem.aestronglyMeasurable).mp hX_mem
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hZ_mem.aestronglyMeasurable).mp hZ_mem
  have hXY_err_mem : MemLp (fun ω ↦ X ω - κ * Y ω) 2 P := hX_mem.sub (hY_mem.const_mul κ)
  have hXY_err_sq : Integrable (fun ω ↦ ‖X ω - κ * Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hXY_err_mem.aestronglyMeasurable).mp hXY_err_mem
  have hXY_ae : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_ae.prodMk hY_ae
  have hf_int : Integrable f ρ :=
    (integrable_map_measure hf_cont.aestronglyMeasurable hXY_ae).mpr
      ((hX_sq.div_const vX).sub (hXY_err_sq.div_const v_err))
  have hX_normSq : ∫ ω, ‖X ω‖ ^ 2 ∂P = vX := by
    have hcomp := hX.integral_comp (continuous_norm.pow 2).aestronglyMeasurable
    change ∫ ω, ‖X ω‖ ^ 2 ∂P = ∫ x, ‖x‖ ^ 2 ∂InformationTheory.complexGaussian1D 0 vX at hcomp
    rw [hcomp, InformationTheory.integral_norm_sq_complexGaussian1D hvX.le]
  have hκg : (1 : ℂ) - κ * g = ((Γ / D : ℝ) : ℂ) := by
    have hgn : star g * g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (1 : ℂ) - κ * g = (1 : ℂ) - (star g * g) * ((vX / D : ℝ) : ℂ) by
        dsimp only [κ]; ring,
      hgn, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    dsimp only [D]
    field_simp [hD.ne']
    ring
  have hκ_norm : ‖κ‖ ^ 2 = ‖g‖ ^ 2 * vX ^ 2 / D ^ 2 := by
    dsimp only [κ]
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hvX hD),
      mul_pow]
    ring
  let c : ℝ := Γ / D
  have herr_expand : ∀ ω, ‖X ω - κ * Y ω‖ ^ 2 =
      c ^ 2 * ‖X ω‖ ^ 2 + ‖κ‖ ^ 2 * ‖Z ω‖ ^ 2 -
        2 * Complex.re (((c : ℂ) * star κ) * (X ω * star (Z ω))) := fun ω ↦ by
    have hsub : X ω - κ * Y ω = (c : ℂ) * X ω - κ * Z ω := by
      rw [hY]
      calc
        X ω - κ * (g * X ω + Z ω) = (1 - κ * g) * X ω - κ * Z ω := by ring
        _ = (c : ℂ) * X ω - κ * Z ω := by rw [hκg]
    rw [hsub, norm_sq_complex_sub]
    rw [show ‖(c : ℂ) * X ω‖ ^ 2 = c ^ 2 * ‖X ω‖ ^ 2 by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
      show ‖κ * Z ω‖ ^ 2 = ‖κ‖ ^ 2 * ‖Z ω‖ ^ 2 by rw [norm_mul, mul_pow],
      show (c : ℂ) * X ω * star (κ * Z ω) = ((c : ℂ) * star κ) * (X ω * star (Z ω)) by
        rw [star_mul]; ring]
  have hcross_int : Integrable (fun ω ↦ ((c : ℂ) * star κ) * (X ω * star (Z ω))) P :=
    (hX_mem.integrable_mul hZ_mem.star).const_mul ((c : ℂ) * star κ)
  have hcross_re_int :
      Integrable (fun ω ↦ 2 * Complex.re (((c : ℂ) * star κ) * (X ω * star (Z ω)))) P := by
    simpa only [RCLike.re_eq_complex_re] using hcross_int.re.const_mul 2
  have hcross_zero :
      ∫ ω, 2 * Complex.re (((c : ℂ) * star κ) * (X ω * star (Z ω))) ∂P = 0 := by
    rw [integral_const_mul]
    change 2 * ∫ ω, RCLike.re (((c : ℂ) * star κ) * (X ω * star (Z ω))) ∂P = 0
    rw [integral_re hcross_int, integral_const_mul, hXZ, mul_zero, map_zero, mul_zero]
  have herr_int_eq : ∫ ω, ‖X ω - κ * Y ω‖ ^ 2 ∂P =
      c ^ 2 * vX + ‖κ‖ ^ 2 * ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
    simp_rw [herr_expand]
    rw [integral_sub (f := fun ω ↦ c ^ 2 * ‖X ω‖ ^ 2 + ‖κ‖ ^ 2 * ‖Z ω‖ ^ 2)
        ((hX_sq.const_mul (c ^ 2)).add (hZ_sq.const_mul (‖κ‖ ^ 2))) hcross_re_int,
      integral_add (f := fun ω ↦ c ^ 2 * ‖X ω‖ ^ 2) (g := fun ω ↦ ‖κ‖ ^ 2 * ‖Z ω‖ ^ 2)
        (hX_sq.const_mul (c ^ 2)) (hZ_sq.const_mul (‖κ‖ ^ 2)),
      integral_const_mul, integral_const_mul, hX_normSq, hcross_zero, sub_zero]
  have herr_le : ∫ ω, ‖X ω - κ * Y ω‖ ^ 2 ∂P ≤ v_err := by
    rw [herr_int_eq]
    have h1 : c ^ 2 * vX + ‖κ‖ ^ 2 * ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ c ^ 2 * vX + ‖κ‖ ^ 2 * Γ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ_var (sq_nonneg ‖κ‖))
    have h2 : c ^ 2 * vX + ‖κ‖ ^ 2 * Γ = v_err := by
      rw [hκ_norm]
      dsimp only [c, v_err, D]
      field_simp [hD.ne']
      ring
    linarith
  have hf_int_nonneg : 0 ≤ ∫ p, f p ∂ρ := by
    rw [integral_map hXY_ae hf_cont.aestronglyMeasurable]
    change 0 ≤ ∫ ω, ‖X ω‖ ^ 2 / vX - ‖X ω - κ * Y ω‖ ^ 2 / v_err ∂P
    rw [integral_sub (f := fun ω ↦ ‖X ω‖ ^ 2 / vX) (g := fun ω ↦ ‖X ω - κ * Y ω‖ ^ 2 / v_err)
        (hX_sq.div_const vX) (hXY_err_sq.div_const v_err),
      integral_div, integral_div, hX_normSq, div_self hvX.ne']
    have hdiv_le : (∫ ω, ‖X ω - κ * Y ω‖ ^ 2 ∂P) / v_err ≤ 1 := (div_le_one hv_err).mpr herr_le
    linarith
  have hlog_eq : Real.log (1 + vX * ‖g‖ ^ 2 / Γ) = -Real.log (v_err / vX) := by
    have hinv : 1 + vX * ‖g‖ ^ 2 / Γ = (v_err / vX)⁻¹ := by
      dsimp only [v_err, D]
      field_simp [hvX.ne', hΓ.ne', hD.ne']
      ring
    rw [hinv, Real.log_inv]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ) (ν := μX.prod μY)
    hf_int hef
  rw [hlog_int] at hdv
  have hle : ENNReal.ofReal (Real.log (1 + vX * ‖g‖ ^ 2 / Γ)) ≤
      ENNReal.ofReal (∫ p, f p ∂ρ - Real.log (v_err / vX)) :=
    ENNReal.ofReal_le_ofReal (by linarith [hlog_eq])
  refine hle.trans (hdv.trans ?_)
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def, ← hρ_fst, ← hρ_snd]

/-- **Médard worst-case uncorrelated noise mutual-information lower bound** (bits). -/
theorem medard_mutualInfoRV_bits_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → ℂ} {g : ℂ} {vX Γ : ℝ}
    (hvX : 0 < vX) (hΓ : 0 < Γ)
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 vX) P)
    (hY : Y = fun ω ↦ g * X ω + Z ω)
    (hZ_mem : MemLp Z 2 P)
    (hXZ : ∫ ω, X ω * star (Z ω) ∂P = 0)
    (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ Γ) :
    ENNReal.ofReal (Real.logb 2 (1 + vX * ‖g‖ ^ 2 / Γ)) ≤
      InformationTheory.mutualInfoRV X Y P / ENNReal.ofReal (Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, ENNReal.ofReal_div_of_pos hlog2]
  exact ENNReal.div_le_div_right
    (medard_mutualInfoRV_lower_bound hvX hΓ hX hY hZ_mem hXZ hZ_var) _

/-- Real-valued bit lower bound from `medard_mutualInfoRV_bits_lower_bound` when
`mutualInfoRV X Y P ≠ ∞`. -/
theorem medard_mutualInfoRV_bits_le_toReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → ℂ} {g : ℂ} {vX Γ : ℝ}
    (hvX : 0 < vX) (hΓ : 0 < Γ)
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 vX) P)
    (hY : Y = fun ω ↦ g * X ω + Z ω)
    (hZ_mem : MemLp Z 2 P)
    (hXZ : ∫ ω, X ω * star (Z ω) ∂P = 0)
    (hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ Γ)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ⊤) :
    Real.logb 2 (1 + vX * ‖g‖ ^ 2 / Γ) ≤
      (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := medard_mutualInfoRV_bits_lower_bound hvX hΓ hX hY hZ_mem hXZ hZ_var
  have htop : InformationTheory.mutualInfoRV X Y P / ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
    ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.mpr hlog2).ne'
  have hreal := ENNReal.toReal_mono htop h
  have hnn : 0 ≤ Real.logb 2 (1 + vX * ‖g‖ ^ 2 / Γ) :=
    Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog2.le] at hreal
  exact hreal

end MedardBound

/-! ### 3. Achievable User Rates, Sum Rate, and Non-Vacuity Witness -/

section AchievableRates

/-- Post-SIC received signal of User 1 after cancelling User 2's estimated-channel signal. -/
def user1PostSicSignal {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    (s1 s2 : ℂ) (hTilde1 : Fin N → ℂ) (n1 : ℂ) : ℂ :=
  (α1 : ℂ) * chanInner h1 w1 * s1 +
    ((α1 : ℂ) * chanInner hTilde1 w1 * s1 + (α2 : ℂ) * chanInner hTilde1 w2 * s2 + n1)

/-- Definitional unfolding of `user1PostSicSignal`. -/
theorem user1PostSicSignal_def {N : ℕ} (h1 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    (s1 s2 : ℂ) (hTilde1 : Fin N → ℂ) (n1 : ℂ) :
    user1PostSicSignal h1 w1 w2 α1 α2 s1 s2 hTilde1 n1 =
      (α1 : ℂ) * chanInner h1 w1 * s1 +
        ((α1 : ℂ) * chanInner hTilde1 w1 * s1 + (α2 : ℂ) * chanInner hTilde1 w2 * s2 + n1) :=
  (rfl)

/-- Received signal of User 2 treating User 1's estimated-channel signal as interference. -/
def user2Signal {N : ℕ} (h2 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    (s1 s2 : ℂ) (hTilde2 : Fin N → ℂ) (n2 : ℂ) : ℂ :=
  (α2 : ℂ) * chanInner h2 w2 * s2 +
    ((α1 : ℂ) * chanInner h2 w1 * s1 +
      (α1 : ℂ) * chanInner hTilde2 w1 * s1 + (α2 : ℂ) * chanInner hTilde2 w2 * s2 + n2)

/-- Definitional unfolding of `user2Signal`. -/
theorem user2Signal_def {N : ℕ} (h2 w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    (s1 s2 : ℂ) (hTilde2 : Fin N → ℂ) (n2 : ℂ) :
    user2Signal h2 w1 w2 α1 α2 s1 s2 hTilde2 n2 =
      (α2 : ℂ) * chanInner h2 w2 * s2 +
        ((α1 : ℂ) * chanInner h2 w1 * s1 +
          (α1 : ℂ) * chanInner hTilde2 w1 * s1 + (α2 : ℂ) * chanInner hTilde2 w2 * s2 + n2) :=
  (rfl)

/-- Subtracting User 2's estimated-channel contribution from the total received signal at User 1
yields `user1PostSicSignal`. -/
theorem receivedSignal_sub_sic_eq_user1PostSicSignal {M N : ℕ}
    (hAUhat hAUtilde : Fin N → ℂ) (hIUhat hIUtilde : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    (w1 w2 : Fin N → ℂ) (α1 α2 : ℝ) (s1 s2 n1 : ℂ) :
    let hHat1 := effectiveChannel hAUhat hIUhat GAI v
    let hTilde1 := effectiveChannel hAUtilde hIUtilde GAI v
    receivedSignal (hAUhat + hAUtilde) (hIUhat + hIUtilde) GAI v w1 w2 α1 α2 s1 s2 n1 -
      (α2 : ℂ) * chanInner hHat1 w2 * s2 =
      user1PostSicSignal hHat1 w1 w2 α1 α2 s1 s2 hTilde1 n1 := by
  dsimp only
  rw [receivedSignal_decomp, user1PostSicSignal_def, chanInner_def, chanInner_def, chanInner_def,
    chanInner_def]
  ring

/-- The total received signal at User 2 matches `user2Signal`. -/
theorem receivedSignal_eq_user2Signal {M N : ℕ}
    (hAUhat hAUtilde : Fin N → ℂ) (hIUhat hIUtilde : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ)
    (w1 w2 : Fin N → ℂ) (α1 α2 : ℝ) (s1 s2 n2 : ℂ) :
    let hHat2 := effectiveChannel hAUhat hIUhat GAI v
    let hTilde2 := effectiveChannel hAUtilde hIUtilde GAI v
    receivedSignal (hAUhat + hAUtilde) (hIUhat + hIUtilde) GAI v w1 w2 α1 α2 s1 s2 n2 =
      user2Signal hHat2 w1 w2 α1 α2 s1 s2 hTilde2 n2 := by
  dsimp only
  rw [receivedSignal_decomp, user2Signal_def, chanInner_def, chanInner_def, chanInner_def,
    chanInner_def]
  ring

/-- Vector-beamformer mutual information equals scalar-symbol mutual information whenever `w ≠ 0`.
-/
theorem mutualInfoRV_smul_beamformer_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {w : Fin N → ℂ} (hw : w ≠ 0)
    {X : Ω → ℂ} {Y : Ω → ℂ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (fun ω ↦ X ω • w) Y P =
      InformationTheory.mutualInfoRV X Y P := by
  have hwnorm : (vecNormSq w : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ne_eq, vecNormSq_eq_zero_iff]
    exact hw
  let f : ℂ → (Fin N → ℂ) := fun z ↦ z • w
  let g : (Fin N → ℂ) → ℂ := fun u ↦ (star w ⬝ᵥ u) / (vecNormSq w : ℂ)
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by
    simp only [g, dotProduct]
    fun_prop
  have hgf : g ∘ f = id := by
    funext z
    simp only [Function.comp_apply, id_eq, f, g, dotProduct, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply]
    have hdot : ∑ x : Fin N, star (w x) * (z * w x) = z * (vecNormSq w : ℂ) := by
      rw [vecNormSq_def, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hmul : star (w n) * w n = ((‖w n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hmul]
      ring
    rw [hdot, mul_div_cancel_right₀ z hwnorm]
  have hle1 : InformationTheory.mutualInfoRV (fun ω ↦ X ω • w) Y P ≤
      InformationTheory.mutualInfoRV X Y P := by
    simpa [f, Function.comp_def] using
      InformationTheory.mutualInfoRV_comp_le hX hY hf_meas measurable_id
  have hle2 : InformationTheory.mutualInfoRV X Y P ≤
      InformationTheory.mutualInfoRV (fun ω ↦ X ω • w) Y P := by
    have h := InformationTheory.mutualInfoRV_comp_le (hf_meas.aemeasurable.comp_aemeasurable hX)
      hY hg_meas measurable_id
    change InformationTheory.mutualInfoRV ((g ∘ f) ∘ X) (id ∘ Y) P ≤
      InformationTheory.mutualInfoRV (fun ω ↦ X ω • w) Y P at h
    simpa [hgf] using h
  exact le_antisymm hle1 hle2

private lemma measurable_chanInner {N : ℕ} (w : Fin N → ℂ) :
    Measurable fun h : Fin N → ℂ ↦ chanInner h w := by
  simp_rw [chanInner_def, dotProduct]
  fun_prop

private lemma hasLaw_chanInner_effectiveError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {hTilde : Ω → Fin N → ℂ} {σh_sq : ℝ} (hσh : 0 ≤ σh_sq)
    (hh : HasLaw hTilde (effectiveErrorLaw N σh_sq) P) (w : Fin N → ℂ) :
    HasLaw (fun ω ↦ chanInner (hTilde ω) w)
      (InformationTheory.complexGaussian1D 0 (σh_sq * vecNormSq w)) P := by
  let L : Matrix Unit (Fin N) ℂ := Matrix.replicateRow Unit w
  have hh' : HasLaw hTilde
      (TauCeti.Probability.properComplexGaussianMeasure 0 (channelErrorCovMatrix N σh_sq)) P := by
    rwa [effectiveErrorLaw_def] at hh
  have haff := hh'.affine_properComplexGaussianMeasure
    (posSemidef_channelErrorCovMatrix N hσh) L 0
  have hmean : L *ᵥ (0 : Fin N → ℂ) + 0 = 0 := by simp
  have hcov : L * channelErrorCovMatrix N σh_sq * Lᴴ =
      Matrix.of (fun _ _ : Unit ↦ ((σh_sq * vecNormSq w : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩
    simp only [L, channelErrorCovMatrix_def, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, vecNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hwn : w n * star (w n) = ((‖w n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hwn]
    ring
  rw [hmean, hcov] at haff
  have hmap : HasLaw (fun z : Unit → ℂ ↦ z ())
      (InformationTheory.complexGaussian1D 0 (σh_sq * vecNormSq w))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of (fun _ _ : Unit ↦ ((σh_sq * vecNormSq w : ℝ) : ℂ)))) := by
    refine ⟨(measurable_pi_apply ()).aemeasurable, ?_⟩
    rw [InformationTheory.complexGaussian1D_def]
    congr 2
  refine (hmap.comp haff).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, add_zero, Matrix.mulVec, L,
    Matrix.replicateRow_apply, dotProduct, chanInner_def]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private lemma hasLaw_smul_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℂ} (hs : HasLaw s (InformationTheory.complexGaussian1D 0 1) P) (α : ℝ) :
    HasLaw (fun ω ↦ (α : ℂ) * s ω) (InformationTheory.complexGaussian1D 0 (α ^ 2)) P := by
  have hmap : HasLaw (fun z : ℂ ↦ (α : ℂ) * z)
      (InformationTheory.complexGaussian1D ((α : ℂ) * 0) (1 * ‖(α : ℂ)‖ ^ 2))
      (InformationTheory.complexGaussian1D 0 1) :=
    ⟨by fun_prop, InformationTheory.map_const_mul_complexGaussian1D (α : ℂ) 0 zero_le_one⟩
  have h := hmap.comp hs
  rw [mul_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma integral_complexGaussian1D_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (InformationTheory.complexGaussian1D 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h := hX.integral_comp aestronglyMeasurable_id
  change ∫ ω, X ω ∂P = ∫ z, z ∂InformationTheory.complexGaussian1D 0 v at h
  rw [h, InformationTheory.integral_id_complexGaussian1D]

private lemma integral_norm_sq_complexGaussian1D_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 v) P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P = v := by
  have h := hX.integral_comp (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ ω, ‖X ω‖ ^ 2 ∂P = ∫ z, ‖z‖ ^ 2 ∂InformationTheory.complexGaussian1D 0 v at h
  rw [h, InformationTheory.integral_norm_sq_complexGaussian1D hv]

private lemma memLp_prod_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hInd : A ⟂ᵢ[P] B) :
    MemLp (fun ω ↦ A ω * B ω) 2 P := by
  have hA2 := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have hB2 := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hInd2 := hInd.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hmul : Integrable (fun ω ↦ ‖A ω * B ω‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖A ω * B ω‖ ^ 2) = fun ω ↦ ‖A ω‖ ^ 2 * ‖B ω‖ ^ 2 from
      funext fun ω ↦ by rw [norm_mul, mul_pow]]
    exact hInd2.integrable_mul hA2 hB2
  exact (memLp_two_iff_integrable_sq_norm (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable)).mpr
    hmul

private lemma memLp_mul_of_memLp4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 4 P) (hB : MemLp B 4 P) :
    MemLp (fun ω ↦ A ω * B ω) 2 P := by
  have hA4 : Integrable (fun ω ↦ ‖A ω‖ ^ 4) P := hA.integrable_norm_pow (by norm_num)
  have hB4 : Integrable (fun ω ↦ ‖B ω‖ ^ 4) P := hB.integrable_norm_pow (by norm_num)
  have hsq : Integrable (fun ω ↦ ‖A ω * B ω‖ ^ 2) P := by
    refine ((hA4.add hB4).div_const 2).mono'
      ((hA.aestronglyMeasurable.mul hB.aestronglyMeasurable).norm.pow 2) (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    nlinarith [sq_nonneg (‖A ω‖ ^ 2 - ‖B ω‖ ^ 2)]
  exact (memLp_two_iff_integrable_sq_norm
    (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable)).mpr hsq

private lemma integral_norm_sq_prod_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hInd : A ⟂ᵢ[P] B) :
    ∫ ω, ‖A ω * B ω‖ ^ 2 ∂P = (∫ ω, ‖A ω‖ ^ 2 ∂P) * (∫ ω, ‖B ω‖ ^ 2 ∂P) := by
  have hA2 := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have hB2 := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hInd2 := hInd.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  rw [show (fun ω ↦ ‖A ω * B ω‖ ^ 2) = fun ω ↦ ‖A ω‖ ^ 2 * ‖B ω‖ ^ 2 from
    funext fun ω ↦ by rw [norm_mul, mul_pow]]
  exact hInd2.integral_fun_mul_eq_mul_integral hA2.aestronglyMeasurable hB2.aestronglyMeasurable

private lemma integral_mul_star_eq_zero_of_indep_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℂ} (hA : MemLp A 2 P)
    (hB : MemLp B 2 P) (hInd : A ⟂ᵢ[P] B) (hmean : ∫ ω, A ω ∂P = 0) :
    ∫ ω, A ω * star (B ω) ∂P = 0 := by
  have hInd' : A ⟂ᵢ[P] (fun ω ↦ star (B ω)) :=
    hInd.comp measurable_id continuous_star.measurable
  rw [hInd'.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable
    hB.star.aestronglyMeasurable, hmean, zero_mul]

private lemma integral_mul_star_eq_zero_of_indep_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℂ} (hA : MemLp A 2 P)
    (hB : MemLp B 2 P) (hInd : A ⟂ᵢ[P] B) (hmean : ∫ ω, B ω ∂P = 0) :
    ∫ ω, A ω * star (B ω) ∂P = 0 := by
  have hInd' : A ⟂ᵢ[P] (fun ω ↦ star (B ω)) :=
    hInd.comp measurable_id continuous_star.measurable
  have hBmean : ∫ ω, star (B ω) ∂P = 0 := by
    rw [Complex.star_def, integral_conj, hmean, map_zero]
  rw [hInd'.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable
    hB.star.aestronglyMeasurable, hBmean, mul_zero]

private lemma integral_norm_sq_add_of_orthog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hAB : ∫ ω, A ω * star (B ω) ∂P = 0) :
    ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P = (∫ ω, ‖A ω‖ ^ 2 ∂P) + (∫ ω, ‖B ω‖ ^ 2 ∂P) := by
  have hA2 := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have hB2 := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hcross_int : Integrable (fun ω ↦ A ω * star (B ω)) P := hA.integrable_mul hB.star
  have hcross_re_int : Integrable (fun ω ↦ 2 * Complex.re (A ω * star (B ω))) P := by
    simpa only [RCLike.re_eq_complex_re] using hcross_int.re.const_mul 2
  have hexp : ∀ ω, ‖A ω + B ω‖ ^ 2 =
      ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2 + 2 * Complex.re (A ω * star (B ω)) := fun ω ↦ by
    simpa only [sub_neg_eq_add, norm_neg, star_neg, mul_neg, Complex.neg_re] using
      norm_sq_complex_sub (A ω) (-B ω)
  have hcross0 : ∫ ω, 2 * Complex.re (A ω * star (B ω)) ∂P = 0 := by
    rw [integral_const_mul]
    change 2 * ∫ ω, RCLike.re (A ω * star (B ω)) ∂P = 0
    rw [integral_re hcross_int, hAB, map_zero, mul_zero]
  simp_rw [hexp]
  rw [integral_add (f := fun ω ↦ ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2) (hA2.add hB2) hcross_re_int,
    integral_add (f := fun ω ↦ ‖A ω‖ ^ 2) (g := fun ω ↦ ‖B ω‖ ^ 2) hA2 hB2, hcross0, add_zero]

private lemma indepFun_swap_chain {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (h1 : A ⟂ᵢ[P] (fun ω ↦ (B ω, C ω))) (h2 : B ⟂ᵢ[P] C) :
    B ⟂ᵢ[P] (fun ω ↦ (A ω, C ω)) := by
  have hAC : A ⟂ᵢ[P] C := h1.comp measurable_id measurable_snd
  have hLawA : HasLaw A (P.map A) P := hasLaw_map hA
  have hLawB : HasLaw B (P.map B) P := hasLaw_map hB
  have hLawC : HasLaw C (P.map C) P := hasLaw_map hC
  have hLawBC := (indepFun_iff_hasLaw_prodMk_prod hLawB hLawC).mp h2
  have hLawAC := (indepFun_iff_hasLaw_prodMk_prod hLawA hLawC).mp hAC
  have hLawABC := (indepFun_iff_hasLaw_prodMk_prod hLawA hLawBC).mp h1
  let e : α × (β × γ) ≃ᵐ β × (α × γ) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2))
      invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
  have hmap_e : ((P.map A).prod ((P.map B).prod (P.map C))).map e =
      (P.map B).prod ((P.map A).prod (P.map C)) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply e.measurable (hs.prod ht),
      Measure.prod_apply (e.measurable (hs.prod ht))]
    have hinner : ∀ a : α,
        ((P.map B).prod (P.map C)) (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) =
          ((P.map B) s) * ((P.map C) (Prod.mk a ⁻¹' t)) := fun a ↦ by
      rw [show Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)) = s ×ˢ (Prod.mk a ⁻¹' t) by ext ⟨b, c⟩; simp [e],
        Measure.prod_prod]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht), Measure.prod_apply ht]
  exact (indepFun_iff_hasLaw_prodMk_prod hLawB hLawAC).mpr
    ((HasLaw.mk e.measurable.aemeasurable hmap_e).comp hLawABC)

private def errorPlusNoise {N : ℕ} (w1 w2 : Fin N → ℂ) (α1 α2 : ℝ)
    (s1 s2 : ℂ) (hTilde : Fin N → ℂ) (n : ℂ) : ℂ :=
  (α1 : ℂ) * chanInner hTilde w1 * s1 + (α2 : ℂ) * chanInner hTilde w2 * s2 + n

private lemma errorPlusNoise_properties {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ}
    (w1 w2 : Fin N → ℂ) {α1 α2 σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hα : α1 ^ 2 + α2 ^ 2 = 1)
    {s1 s2 : Ω → ℂ} {hTilde : Ω → Fin N → ℂ} {n : Ω → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh : HasLaw hTilde (effectiveErrorLaw N σh_sq) P)
    (hn_mem : MemLp n 2 P) (hn_mean : ∫ ω, n ω ∂P = 0)
    (hn_var : ∫ ω, ‖n ω - ∫ u, n u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, hTilde ω, n ω)))
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde ω, n ω)))
    (hInd_hn : hTilde ⟂ᵢ[P] n) :
    let Z : Ω → ℂ := fun ω ↦ errorPlusNoise w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde ω) (n ω)
    MemLp Z 2 P ∧
      ∫ ω, s1 ω * star (Z ω) ∂P = 0 ∧
      ∫ ω, s2 ω * star (Z ω) ∂P = 0 ∧
      ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
  have hn_sq : ∫ ω, ‖n ω‖ ^ 2 ∂P ≤ σn_sq := by
    simpa only [hn_mean, sub_zero] using hn_var
  let hw1 : Ω → ℂ := fun ω ↦ chanInner (hTilde ω) w1
  let hw2 : Ω → ℂ := fun ω ↦ chanInner (hTilde ω) w2
  let Z1 : Ω → ℂ := fun ω ↦ (α1 : ℂ) * hw1 ω * s1 ω
  let Z2 : Ω → ℂ := fun ω ↦ (α2 : ℂ) * hw2 ω * s2 ω
  let Z : Ω → ℂ := fun ω ↦ Z1 ω + Z2 ω + n ω
  have hhw1_law := hasLaw_chanInner_effectiveError hσh hh w1
  have hhw2_law := hasLaw_chanInner_effectiveError hσh hh w2
  have hs1_mem : MemLp s1 2 P :=
    hs1.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs2_mem : MemLp s2 2 P :=
    hs2.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs1_mem4 : MemLp s1 4 P :=
    hs1.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 4 (by simp))
  have hs2_mem4 : MemLp s2 4 P :=
    hs2.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 4 (by simp))
  have hhw1_mem : MemLp hw1 2 P :=
    hhw1_law.memLp
      (InformationTheory.memLp_id_complexGaussian1D 0 (σh_sq * vecNormSq w1) 2 (by simp))
  have hhw2_mem : MemLp hw2 2 P :=
    hhw2_law.memLp
      (InformationTheory.memLp_id_complexGaussian1D 0 (σh_sq * vecNormSq w2) 2 (by simp))
  have hhw1_mem4 : MemLp hw1 4 P :=
    hhw1_law.memLp
      (InformationTheory.memLp_id_complexGaussian1D 0 (σh_sq * vecNormSq w1) 4 (by simp))
  have hhw2_mem4 : MemLp hw2 4 P :=
    hhw2_law.memLp
      (InformationTheory.memLp_id_complexGaussian1D 0 (σh_sq * vecNormSq w2) 4 (by simp))
  have hInd_s1_h : s1 ⟂ᵢ[P] hTilde :=
    hInd_s1.comp measurable_id (measurable_fst.comp measurable_snd)
  have hInd_s1_hw1 : s1 ⟂ᵢ[P] hw1 := hInd_s1_h.comp measurable_id (measurable_chanInner w1)
  have hInd_s1_n : s1 ⟂ᵢ[P] n := hInd_s1.comp measurable_id (measurable_snd.comp measurable_snd)
  have hInd_s2_h : s2 ⟂ᵢ[P] hTilde := hInd_s2.comp measurable_id measurable_fst
  have hInd_s2_hw2 : s2 ⟂ᵢ[P] hw2 := hInd_s2_h.comp measurable_id (measurable_chanInner w2)
  have hInd_s2_n : s2 ⟂ᵢ[P] n := hInd_s2.comp measurable_id measurable_snd
  have hInd_s1_s2h : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, hTilde ω)) :=
    hInd_s1.comp measurable_id (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hInd_s1_hn : s1 ⟂ᵢ[P] (fun ω ↦ (hTilde ω, n ω)) := hInd_s1.comp measurable_id measurable_snd
  have hZ1_mem : MemLp Z1 2 P := by
    rw [show Z1 = fun ω ↦ ((α1 : ℂ) * s1 ω) * hw1 ω by funext ω; dsimp [Z1]; ring]
    exact memLp_prod_of_indep (hs1_mem.const_mul (α1 : ℂ)) hhw1_mem
      (hInd_s1_hw1.comp (measurable_const.mul measurable_id) measurable_id)
  have hZ2_mem : MemLp Z2 2 P := by
    rw [show Z2 = fun ω ↦ ((α2 : ℂ) * s2 ω) * hw2 ω by funext ω; dsimp [Z2]; ring]
    exact memLp_prod_of_indep (hs2_mem.const_mul (α2 : ℂ)) hhw2_mem
      (hInd_s2_hw2.comp (measurable_const.mul measurable_id) measurable_id)
  have hZ_mem : MemLp Z 2 P := (hZ1_mem.add hZ2_mem).add hn_mem
  have hs1_mean : ∫ ω, s1 ω ∂P = 0 := integral_complexGaussian1D_zero hs1
  have hs2_mean : ∫ ω, s2 ω ∂P = 0 := integral_complexGaussian1D_zero hs2
  have hhw1_mean : ∫ ω, hw1 ω ∂P = 0 := integral_complexGaussian1D_zero hhw1_law
  have hhw2_mean : ∫ ω, hw2 ω ∂P = 0 := integral_complexGaussian1D_zero hhw2_law
  have hs1_var : ∫ ω, ‖s1 ω‖ ^ 2 ∂P = 1 := integral_norm_sq_complexGaussian1D_hasLaw zero_le_one hs1
  have hs2_var : ∫ ω, ‖s2 ω‖ ^ 2 ∂P = 1 := integral_norm_sq_complexGaussian1D_hasLaw zero_le_one hs2
  have hhw1_var : ∫ ω, ‖hw1 ω‖ ^ 2 ∂P = σh_sq * vecNormSq w1 :=
    integral_norm_sq_complexGaussian1D_hasLaw (mul_nonneg hσh (vecNormSq_nonneg w1)) hhw1_law
  have hhw2_var : ∫ ω, ‖hw2 ω‖ ^ 2 ∂P = σh_sq * vecNormSq w2 :=
    integral_norm_sq_complexGaussian1D_hasLaw (mul_nonneg hσh (vecNormSq_nonneg w2)) hhw2_law
  have hs1_Z1 : ∫ ω, s1 ω * star (Z1 ω) ∂P = 0 := by
    have hs1_star : MemLp (fun ω ↦ star (s1 ω)) 4 P := hs1_mem4.star
    have hss : MemLp (fun ω ↦ s1 ω * star (s1 ω)) 2 P := memLp_mul_of_memLp4 hs1_mem4 hs1_star
    have hInd : (fun ω ↦ s1 ω * star (s1 ω)) ⟂ᵢ[P] hw1 :=
      hInd_s1_hw1.comp (measurable_id.mul continuous_star.measurable) measurable_id
    rw [show (fun ω ↦ s1 ω * star (Z1 ω)) =
        fun ω ↦ star (α1 : ℂ) * ((s1 ω * star (s1 ω)) * star (hw1 ω)) by
      funext ω; dsimp only [Z1]; simp only [star_mul]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_right hss hhw1_mem hInd hhw1_mean, mul_zero]
  have hs1_Z2 : ∫ ω, s1 ω * star (Z2 ω) ∂P = 0 := by
    have hInd : s1 ⟂ᵢ[P] Z2 := hInd_s1_s2h.comp measurable_id
      ((measurable_const.mul ((measurable_chanInner w2).comp measurable_snd)).mul measurable_fst)
    exact integral_mul_star_eq_zero_of_indep_left hs1_mem hZ2_mem hInd hs1_mean
  have hs1_Z : ∫ ω, s1 ω * star (Z ω) ∂P = 0 := by
    have i1 : Integrable (fun ω ↦ s1 ω * star (Z1 ω)) P := hs1_mem.integrable_mul hZ1_mem.star
    have i2 : Integrable (fun ω ↦ s1 ω * star (Z2 ω)) P := hs1_mem.integrable_mul hZ2_mem.star
    have i3 : Integrable (fun ω ↦ s1 ω * star (n ω)) P := hs1_mem.integrable_mul hn_mem.star
    have i12 : Integrable (fun ω ↦ s1 ω * star (Z1 ω) + s1 ω * star (Z2 ω)) P := i1.add i2
    rw [show (fun ω ↦ s1 ω * star (Z ω)) =
        fun ω ↦ (s1 ω * star (Z1 ω) + s1 ω * star (Z2 ω)) + s1 ω * star (n ω) by
      funext ω; dsimp only [Z]; simp only [star_add]; ring,
      integral_add i12 i3, integral_add i1 i2, hs1_Z1, hs1_Z2,
      integral_mul_star_eq_zero_of_indep_left hs1_mem hn_mem hInd_s1_n hs1_mean,
      add_zero, add_zero]
  have hs2_Z1 : ∫ ω, s2 ω * star (Z1 ω) ∂P = 0 := by
    have hhw1_star : MemLp (fun ω ↦ star (hw1 ω)) 2 P := hhw1_mem.star
    have hprod_mem : MemLp (fun ω ↦ s2 ω * star (hw1 ω)) 2 P :=
      memLp_prod_of_indep hs2_mem hhw1_star
        (hInd_s2_h.comp measurable_id (continuous_star.measurable.comp (measurable_chanInner w1)))
    have hInd : (fun ω ↦ star (s1 ω)) ⟂ᵢ[P] (fun ω ↦ s2 ω * star (hw1 ω)) :=
      hInd_s1_s2h.comp continuous_star.measurable
        (measurable_fst.mul (continuous_star.measurable.comp ((measurable_chanInner w1).comp
          measurable_snd)))
    have hs1_star_mean : ∫ ω, star (s1 ω) ∂P = 0 := by
      rw [Complex.star_def, integral_conj, hs1_mean, map_zero]
    rw [show (fun ω ↦ s2 ω * star (Z1 ω)) =
        fun ω ↦ star (α1 : ℂ) * (star (s1 ω) * (s2 ω * star (hw1 ω))) by
      funext ω; dsimp only [Z1]; simp only [star_mul]; ring, integral_const_mul,
      hInd.integral_fun_mul_eq_mul_integral hs1_mem.star.aestronglyMeasurable
        hprod_mem.aestronglyMeasurable, hs1_star_mean, zero_mul, mul_zero]
  have hs2_Z2 : ∫ ω, s2 ω * star (Z2 ω) ∂P = 0 := by
    have hs2_star : MemLp (fun ω ↦ star (s2 ω)) 4 P := hs2_mem4.star
    have hss : MemLp (fun ω ↦ s2 ω * star (s2 ω)) 2 P := memLp_mul_of_memLp4 hs2_mem4 hs2_star
    have hInd : (fun ω ↦ s2 ω * star (s2 ω)) ⟂ᵢ[P] hw2 :=
      hInd_s2_hw2.comp (measurable_id.mul continuous_star.measurable) measurable_id
    rw [show (fun ω ↦ s2 ω * star (Z2 ω)) =
        fun ω ↦ star (α2 : ℂ) * ((s2 ω * star (s2 ω)) * star (hw2 ω)) by
      funext ω; dsimp only [Z2]; simp only [star_mul]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_right hss hhw2_mem hInd hhw2_mean, mul_zero]
  have hs2_Z : ∫ ω, s2 ω * star (Z ω) ∂P = 0 := by
    have i1 : Integrable (fun ω ↦ s2 ω * star (Z1 ω)) P := hs2_mem.integrable_mul hZ1_mem.star
    have i2 : Integrable (fun ω ↦ s2 ω * star (Z2 ω)) P := hs2_mem.integrable_mul hZ2_mem.star
    have i3 : Integrable (fun ω ↦ s2 ω * star (n ω)) P := hs2_mem.integrable_mul hn_mem.star
    have i12 : Integrable (fun ω ↦ s2 ω * star (Z1 ω) + s2 ω * star (Z2 ω)) P := i1.add i2
    rw [show (fun ω ↦ s2 ω * star (Z ω)) =
        fun ω ↦ (s2 ω * star (Z1 ω) + s2 ω * star (Z2 ω)) + s2 ω * star (n ω) by
      funext ω; dsimp only [Z]; simp only [star_add]; ring,
      integral_add i12 i3, integral_add i1 i2, hs2_Z1, hs2_Z2,
      integral_mul_star_eq_zero_of_indep_left hs2_mem hn_mem hInd_s2_n hs2_mean,
      add_zero, add_zero]
  have hZ12_orth : ∫ ω, Z1 ω * star (Z2 ω) ∂P = 0 := by
    have hhw12_mem : MemLp (fun ω ↦ hw1 ω * star (Z2 ω)) 2 P := by
      have hhw2_star : MemLp (fun ω ↦ star (hw2 ω)) 4 P := hhw2_mem4.star
      have hhw_prod : MemLp (fun ω ↦ ((α2 : ℂ) * hw1 ω) * star (hw2 ω)) 2 P :=
        memLp_mul_of_memLp4 (hhw1_mem4.const_mul (α2 : ℂ)) hhw2_star
      have hs2_star : MemLp (fun ω ↦ star (s2 ω)) 2 P := hs2_mem.star
      have hInd_s2_hh : (fun ω ↦ star (s2 ω)) ⟂ᵢ[P] (fun ω ↦ ((α2 : ℂ) * hw1 ω) * star (hw2 ω)) :=
        hInd_s2_h.comp continuous_star.measurable
          ((measurable_const.mul (measurable_chanInner w1)).mul
            (continuous_star.measurable.comp (measurable_chanInner w2)))
      rw [show (fun ω ↦ hw1 ω * star (Z2 ω)) =
          fun ω ↦ star (s2 ω) * (((α2 : ℂ) * hw1 ω) * star (hw2 ω)) by
        funext ω; dsimp only [Z2]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        ring]
      exact memLp_prod_of_indep hs2_star hhw_prod hInd_s2_hh
    have hstar_mem : MemLp (fun ω ↦ star (hw1 ω) * Z2 ω) 2 P := by
      rw [show (fun ω ↦ star (hw1 ω) * Z2 ω) = fun ω ↦ star (hw1 ω * star (Z2 ω)) by
        funext ω; simp [mul_comm]]
      exact hhw12_mem.star
    have hInd_s1_rem : s1 ⟂ᵢ[P] (fun ω ↦ hw1 ω * star (Z2 ω)) :=
      hInd_s1_s2h.comp measurable_id
        (((measurable_chanInner w1).comp measurable_snd).mul
          (continuous_star.measurable.comp
            ((measurable_const.mul ((measurable_chanInner w2).comp measurable_snd)).mul
              measurable_fst)))
    have hInd_s1_prod : s1 ⟂ᵢ[P] (fun ω ↦ star (hw1 ω) * Z2 ω) := by
      rw [show (fun ω ↦ star (hw1 ω) * Z2 ω) = fun ω ↦ star (hw1 ω * star (Z2 ω)) by
        funext ω; simp [mul_comm]]
      exact hInd_s1_rem.comp measurable_id continuous_star.measurable
    rw [show (fun ω ↦ Z1 ω * star (Z2 ω)) =
        fun ω ↦ (α1 : ℂ) * (s1 ω * star (star (hw1 ω) * Z2 ω)) by
      funext ω; dsimp only [Z1]; simp only [star_mul, star_star]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_left hs1_mem hstar_mem hInd_s1_prod hs1_mean, mul_zero]
  have hZ1n : ∫ ω, Z1 ω * star (n ω) ∂P = 0 := by
    have hInd_s1_prod : s1 ⟂ᵢ[P] (fun ω ↦ star (hw1 ω) * n ω) :=
      hInd_s1_hn.comp measurable_id
        ((continuous_star.measurable.comp ((measurable_chanInner w1).comp measurable_fst)).mul
          measurable_snd)
    have hhw1_star : MemLp (fun ω ↦ star (hw1 ω)) 2 P := hhw1_mem.star
    have hprod_mem : MemLp (fun ω ↦ star (hw1 ω) * n ω) 2 P :=
      memLp_prod_of_indep hhw1_star hn_mem
        (hInd_hn.comp (continuous_star.measurable.comp (measurable_chanInner w1)) measurable_id)
    rw [show (fun ω ↦ Z1 ω * star (n ω)) =
        fun ω ↦ (α1 : ℂ) * (s1 ω * star (star (hw1 ω) * n ω)) by
      funext ω; dsimp only [Z1]; simp only [star_mul, star_star]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_left hs1_mem hprod_mem hInd_s1_prod hs1_mean, mul_zero]
  have hZ2n : ∫ ω, Z2 ω * star (n ω) ∂P = 0 := by
    have hInd_s2_prod : s2 ⟂ᵢ[P] (fun ω ↦ star (hw2 ω) * n ω) :=
      hInd_s2.comp measurable_id
        ((continuous_star.measurable.comp ((measurable_chanInner w2).comp measurable_fst)).mul
          measurable_snd)
    have hhw2_star : MemLp (fun ω ↦ star (hw2 ω)) 2 P := hhw2_mem.star
    have hprod_mem : MemLp (fun ω ↦ star (hw2 ω) * n ω) 2 P :=
      memLp_prod_of_indep hhw2_star hn_mem
        (hInd_hn.comp (continuous_star.measurable.comp (measurable_chanInner w2)) measurable_id)
    rw [show (fun ω ↦ Z2 ω * star (n ω)) =
        fun ω ↦ (α2 : ℂ) * (s2 ω * star (star (hw2 ω) * n ω)) by
      funext ω; dsimp only [Z2]; simp only [star_mul, star_star]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_left hs2_mem hprod_mem hInd_s2_prod hs2_mean, mul_zero]
  have hZ12_n : ∫ ω, (Z1 ω + Z2 ω) * star (n ω) ∂P = 0 := by
    have i1 : Integrable (fun ω ↦ Z1 ω * star (n ω)) P := hZ1_mem.integrable_mul hn_mem.star
    have i2 : Integrable (fun ω ↦ Z2 ω * star (n ω)) P := hZ2_mem.integrable_mul hn_mem.star
    rw [show (fun ω ↦ (Z1 ω + Z2 ω) * star (n ω)) =
        fun ω ↦ Z1 ω * star (n ω) + Z2 ω * star (n ω) by funext ω; ring,
      integral_add i1 i2, hZ1n, hZ2n, add_zero]
  have hZ1_var : ∫ ω, ‖Z1 ω‖ ^ 2 ∂P = α1 ^ 2 * (σh_sq * vecNormSq w1) := by
    rw [show (fun ω ↦ ‖Z1 ω‖ ^ 2) = fun ω ↦ α1 ^ 2 * ‖s1 ω * hw1 ω‖ ^ 2 by
      funext ω; dsimp only [Z1]
      rw [show (α1 : ℂ) * hw1 ω * s1 ω = (α1 : ℂ) * (s1 ω * hw1 ω) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    rw [integral_const_mul, integral_norm_sq_prod_of_indep hs1_mem hhw1_mem hInd_s1_hw1,
      hs1_var, hhw1_var, one_mul]
  have hZ2_var : ∫ ω, ‖Z2 ω‖ ^ 2 ∂P = α2 ^ 2 * (σh_sq * vecNormSq w2) := by
    rw [show (fun ω ↦ ‖Z2 ω‖ ^ 2) = fun ω ↦ α2 ^ 2 * ‖s2 ω * hw2 ω‖ ^ 2 by
      funext ω; dsimp only [Z2]
      rw [show (α2 : ℂ) * hw2 ω * s2 ω = (α2 : ℂ) * (s2 ω * hw2 ω) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    rw [integral_const_mul, integral_norm_sq_prod_of_indep hs2_mem hhw2_mem hInd_s2_hw2,
      hs2_var, hhw2_var, one_mul]
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    have hZ12_mem : MemLp (fun ω ↦ Z1 ω + Z2 ω) 2 P := hZ1_mem.add hZ2_mem
    dsimp only [Z]
    rw [integral_norm_sq_add_of_orthog hZ12_mem hn_mem hZ12_n,
      integral_norm_sq_add_of_orthog hZ1_mem hZ2_mem hZ12_orth, hZ1_var, hZ2_var]
    have hle1 : α1 ^ 2 * (σh_sq * vecNormSq w1) ≤ σh_sq * vecNormSq w1 :=
      mul_le_of_le_one_left (mul_nonneg hσh (vecNormSq_nonneg w1)) (by nlinarith [sq_nonneg α2])
    have hle2 : α2 ^ 2 * (σh_sq * vecNormSq w2) ≤ σh_sq * vecNormSq w2 :=
      mul_le_of_le_one_left (mul_nonneg hσh (vecNormSq_nonneg w2)) (by nlinarith [sq_nonneg α1])
    linarith
  exact ⟨hZ_mem, hs1_Z, hs2_Z, hZ_var⟩

/-- **Achievable rate lower bound for User 1**: under `s1, s2 ~ CN(0, 1)`, effective error
`hTilde1 ~ effectiveErrorLaw N σh_sq`, zero-mean uncorrelated noise `n1` of variance `≤ σn_sq`,
and `α1^2 + α2^2 = 1`, User 1's post-SIC rate `nomaUser1Rate` is bounded above by the mutual
information (in bits) between `(α1 : ℂ) * s1` and `user1PostSicSignal`. -/
theorem theorem1_user1_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h1 w1 w2 : Fin N → ℂ) {α1 α2 σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hα : α1 ^ 2 + α2 ^ 2 = 1)
    {s1 s2 : Ω → ℂ} {hTilde1 : Ω → Fin N → ℂ} {n1 : Ω → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh1 : HasLaw hTilde1 (effectiveErrorLaw N σh_sq) P)
    (hn1_mem : MemLp n1 2 P) (hn1_mean : ∫ ω, n1 ω ∂P = 0)
    (hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, hTilde1 ω, n1 ω)))
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde1 ω, n1 ω)))
    (hInd_hn : hTilde1 ⟂ᵢ[P] n1) :
    ENNReal.ofReal (nomaUser1Rate h1 w1 w2 α1 σh_sq σn_sq) ≤
      InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
        (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P /
          ENNReal.ofReal (Real.log 2) := by
  by_cases hα1 : α1 = 0
  · subst hα1
    simp [nomaUser1Rate_def]
  have hvX : 0 < α1 ^ 2 := sq_pos_of_ne_zero hα1
  have hΓ : 0 < σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    have hv1 := vecNormSq_nonneg w1
    have hv2 := vecNormSq_nonneg w2
    positivity
  let Z : Ω → ℂ := fun ω ↦ errorPlusNoise w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)
  obtain ⟨hZ_mem, hZ_s1, _, hZ_var⟩ := errorPlusNoise_properties w1 w2 hσh hα hs1 hs2 hh1
    hn1_mem hn1_mean hn1_var hInd_s1 hInd_s2 hInd_hn
  have hXZ : ∫ ω, ((α1 : ℂ) * s1 ω) * star (Z ω) ∂P = 0 := by
    rw [show (fun ω ↦ ((α1 : ℂ) * s1 ω) * star (Z ω)) =
        fun ω ↦ (α1 : ℂ) * (s1 ω * star (Z ω)) by funext ω; ring,
      integral_const_mul, hZ_s1, mul_zero]
  have hY_eq : (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) =
      fun ω ↦ chanInner h1 w1 * ((α1 : ℂ) * s1 ω) + Z ω := by
    funext ω
    rw [user1PostSicSignal_def]
    dsimp only [Z, errorPlusNoise]
    ring
  rw [nomaUser1Rate_def, hY_eq]
  exact medard_mutualInfoRV_bits_lower_bound hvX hΓ (hasLaw_smul_complexGaussian hs1 α1) rfl
    hZ_mem hXZ hZ_var

/-- **Achievable rate lower bound for User 2**: under `s1, s2 ~ CN(0, 1)`, effective error
`hTilde2 ~ effectiveErrorLaw N σh_sq`, zero-mean uncorrelated noise `n2` of variance `≤ σn_sq`,
and `α1^2 + α2^2 = 1`, User 2's achievable rate `nomaUser2Rate` is bounded above by the mutual
information (in bits) between `(α2 : ℂ) * s2` and `user2Signal`. -/
theorem theorem1_user2_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h2 w1 w2 : Fin N → ℂ) {α1 α2 σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hα : α1 ^ 2 + α2 ^ 2 = 1)
    {s1 s2 : Ω → ℂ} {hTilde2 : Ω → Fin N → ℂ} {n2 : Ω → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh2 : HasLaw hTilde2 (effectiveErrorLaw N σh_sq) P)
    (hn2_mem : MemLp n2 2 P) (hn2_mean : ∫ ω, n2 ω ∂P = 0)
    (hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (s1 ω, hTilde2 ω, n2 ω)))
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω)))
    (hInd_hn : hTilde2 ⟂ᵢ[P] n2) :
    ENNReal.ofReal (nomaUser2Rate h2 w1 w2 α1 α2 σh_sq σn_sq) ≤
      InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
        (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P /
          ENNReal.ofReal (Real.log 2) := by
  by_cases hα2 : α2 = 0
  · subst hα2
    simp [nomaUser2Rate_def]
  have hvX : 0 < α2 ^ 2 := sq_pos_of_ne_zero hα2
  have hΓ : 0 < α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 +
      σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    have hv1 := vecNormSq_nonneg w1
    have hv2 := vecNormSq_nonneg w2
    positivity
  let Z0 : Ω → ℂ := fun ω ↦ (α1 : ℂ) * chanInner h2 w1 * s1 ω
  let Zerr : Ω → ℂ := fun ω ↦ errorPlusNoise w2 w1 α2 α1 (s2 ω) (s1 ω) (hTilde2 ω) (n2 ω)
  let Z : Ω → ℂ := fun ω ↦ Z0 ω + Zerr ω
  obtain ⟨hZerr_mem, hZerr_s2, hZerr_s1, hZerr_var⟩ :=
    errorPlusNoise_properties w2 w1 hσh (add_comm (α2 ^ 2) _ ▸ hα)
      hs2 hs1 hh2 hn2_mem hn2_mean hn2_var hInd_s2 hInd_s1 hInd_hn
  have hs1_mem : MemLp s1 2 P :=
    hs1.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs2_mem : MemLp s2 2 P :=
    hs2.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hZ0_mem : MemLp Z0 2 P := hs1_mem.const_mul ((α1 : ℂ) * chanInner h2 w1)
  have hZ_mem : MemLp Z 2 P := hZ0_mem.add hZerr_mem
  have hXZ0 : ∫ ω, ((α2 : ℂ) * s2 ω) * star (Z0 ω) ∂P = 0 := by
    have hInd : s2 ⟂ᵢ[P] s1 := hInd_s2.comp measurable_id measurable_fst
    rw [show (fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Z0 ω)) =
        fun ω ↦ ((α2 : ℂ) * star ((α1 : ℂ) * chanInner h2 w1)) * (s2 ω * star (s1 ω)) by
      funext ω; dsimp only [Z0]; simp only [star_mul]; ring, integral_const_mul,
      integral_mul_star_eq_zero_of_indep_left hs2_mem hs1_mem hInd
        (integral_complexGaussian1D_zero hs2), mul_zero]
  have hXZerr : ∫ ω, ((α2 : ℂ) * s2 ω) * star (Zerr ω) ∂P = 0 := by
    rw [show (fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Zerr ω)) =
        fun ω ↦ (α2 : ℂ) * (s2 ω * star (Zerr ω)) by funext ω; ring,
      integral_const_mul, hZerr_s2, mul_zero]
  have hXZ : ∫ ω, ((α2 : ℂ) * s2 ω) * star (Z ω) ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Z0 ω)) P :=
      (hs2_mem.const_mul (α2 : ℂ)).integrable_mul hZ0_mem.star
    have h2 : Integrable (fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Zerr ω)) P :=
      (hs2_mem.const_mul (α2 : ℂ)).integrable_mul hZerr_mem.star
    rw [show (fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Z ω)) =
        fun ω ↦ ((α2 : ℂ) * s2 ω) * star (Z0 ω) + ((α2 : ℂ) * s2 ω) * star (Zerr ω) by
      funext ω; dsimp only [Z]; simp only [star_add]; ring,
      integral_add h1 h2, hXZ0, hXZerr, add_zero]
  have hZ0_Zerr : ∫ ω, Z0 ω * star (Zerr ω) ∂P = 0 := by
    rw [show (fun ω ↦ Z0 ω * star (Zerr ω)) =
        fun ω ↦ ((α1 : ℂ) * chanInner h2 w1) * (s1 ω * star (Zerr ω)) by
      funext ω; dsimp only [Z0]; ring, integral_const_mul, hZerr_s1, mul_zero]
  have hZ0_var : ∫ ω, ‖Z0 ω‖ ^ 2 ∂P = α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 := by
    rw [show (fun ω ↦ ‖Z0 ω‖ ^ 2) = fun ω ↦ (α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2) * ‖s1 ω‖ ^ 2 by
      funext ω; dsimp only [Z0]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs], integral_const_mul,
      integral_norm_sq_complexGaussian1D_hasLaw zero_le_one hs1, mul_one]
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤
      α1 ^ 2 * ‖chanInner h2 w1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    dsimp only [Z]
    rw [integral_norm_sq_add_of_orthog hZ0_mem hZerr_mem hZ0_Zerr, hZ0_var]
    linarith [hZerr_var, add_comm (vecNormSq w1) (vecNormSq w2)]
  have hY_eq : (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) =
      fun ω ↦ chanInner h2 w2 * ((α2 : ℂ) * s2 ω) + Z ω := by
    funext ω
    rw [user2Signal_def]
    dsimp only [Z, Z0, Zerr, errorPlusNoise]
    ring
  rw [nomaUser2Rate_def, hY_eq]
  exact medard_mutualInfoRV_bits_lower_bound hvX hΓ (hasLaw_smul_complexGaussian hs2 α2) rfl
    hZ_mem hXZ hZ_var

/-- **Achievable NOMA sum-rate lower bound**: the achievable NOMA sum rate `nomaSumRate` is
bounded above by the sum of the two users' post-SIC and interference-limited mutual informations in
bits. -/
theorem theorem1_sum_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h1 h2 w1 w2 : Fin N → ℂ) {α1 α2 σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hα : α1 ^ 2 + α2 ^ 2 = 1)
    {s1 s2 : Ω → ℂ} {hTilde1 hTilde2 : Ω → Fin N → ℂ} {n1 n2 : Ω → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh1 : HasLaw hTilde1 (effectiveErrorLaw N σh_sq) P)
    (hh2 : HasLaw hTilde2 (effectiveErrorLaw N σh_sq) P)
    (hn1_mem : MemLp n1 2 P) (hn1_mean : ∫ ω, n1 ω ∂P = 0)
    (hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hn2_mem : MemLp n2 2 P) (hn2_mean : ∫ ω, n2 ω ∂P = 0)
    (hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, (hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))))
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ ((hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))))
    (hInd_hn1 : hTilde1 ⟂ᵢ[P] n1)
    (hInd_hn2 : hTilde2 ⟂ᵢ[P] n2) :
    ENNReal.ofReal (nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq) ≤
      (InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
          (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P +
        InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
          (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P) /
        ENNReal.ofReal (Real.log 2) := by
  have hInd_u1_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, hTilde1 ω, n1 ω)) :=
    hInd_s1.comp measurable_id (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hInd_u1_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde1 ω, n1 ω)) :=
    hInd_s2.comp measurable_id measurable_fst
  have hInd_s1_2 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, (hTilde2 ω, n2 ω))) :=
    hInd_s1.comp measurable_id (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hInd_u2_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω)) :=
    hInd_s1.comp measurable_id (measurable_snd.comp measurable_snd)
  have hInd_u2_s2_pair : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω)) :=
    hInd_s2.comp measurable_id measurable_snd
  have hInd_u2_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (s1 ω, hTilde2 ω, n2 ω)) :=
    indepFun_swap_chain hs1.aemeasurable hs2.aemeasurable
      (hh2.aemeasurable.prodMk hn2_mem.aestronglyMeasurable.aemeasurable)
      hInd_s1_2 hInd_u2_s2_pair
  have hr1 := theorem1_user1_rate h1 w1 w2 hσh hσn hα hs1 hs2 hh1 hn1_mem hn1_mean hn1_var
    hInd_u1_s1 hInd_u1_s2 hInd_hn1
  have hr2 := theorem1_user2_rate h2 w1 w2 hσh hσn hα hs1 hs2 hh2 hn2_mem hn2_mean hn2_var
    hInd_u2_s2 hInd_u2_s1 hInd_hn2
  rw [nomaSumRate_def,
    ENNReal.ofReal_add (nomaUser1Rate_nonneg h1 w1 w2 α1 hσh hσn.le)
      (nomaUser2Rate_nonneg h2 w1 w2 α1 α2 hσh hσn.le),
    ENNReal.add_div]
  exact add_le_add hr1 hr2

/-- Real-valued form of `theorem1_sum_rate` when both users' mutual informations are finite. -/
theorem theorem1_sum_rate_toReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h1 h2 w1 w2 : Fin N → ℂ) {α1 α2 σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hα : α1 ^ 2 + α2 ^ 2 = 1)
    {s1 s2 : Ω → ℂ} {hTilde1 hTilde2 : Ω → Fin N → ℂ} {n1 n2 : Ω → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh1 : HasLaw hTilde1 (effectiveErrorLaw N σh_sq) P)
    (hh2 : HasLaw hTilde2 (effectiveErrorLaw N σh_sq) P)
    (hn1_mem : MemLp n1 2 P) (hn1_mean : ∫ ω, n1 ω ∂P = 0)
    (hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hn2_mem : MemLp n2 2 P) (hn2_mean : ∫ ω, n2 ω ∂P = 0)
    (hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, (hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))))
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ ((hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))))
    (hInd_hn1 : hTilde1 ⟂ᵢ[P] n1)
    (hInd_hn2 : hTilde2 ⟂ᵢ[P] n2)
    (hfin1 : InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
      (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P ≠ ⊤)
    (hfin2 : InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
      (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P ≠ ⊤) :
    nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq ≤
      ((InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
          (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P).toReal +
        (InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
          (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P).toReal) /
        Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := theorem1_sum_rate h1 h2 w1 w2 hσh hσn hα hs1 hs2 hh1 hh2 hn1_mem hn1_mean hn1_var
    hn2_mem hn2_mean hn2_var hInd_s1 hInd_s2 hInd_hn1 hInd_hn2
  have hsum_top : (InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
      (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P +
      InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
      (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P) /
      ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (ENNReal.ofReal_pos.mpr hlog2).ne'
  have hreal := ENNReal.toReal_mono hsum_top h
  rw [ENNReal.toReal_ofReal (nomaSumRate_nonneg h1 h2 w1 w2 α1 α2 hσh hσn.le),
    ENNReal.toReal_div, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal hlog2.le] at hreal
  exact hreal

/-- Non-vacuity witness showing all hypotheses of `theorem1_sum_rate` hold jointly on a genuine
product probability space for `N = 2`, `α1 = 3 / 5`, `α2 = 4 / 5`, nonzero `w1`, `w2`,
`σh_sq = 1`, `σn_sq = 1`, with channel ordering `‖h2 w2‖^2 ≤ ‖h1 w1‖^2` and strictly positive
achievable sum rate. -/
theorem exists_theorem1_nontrivial_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h1 h2 w1 w2 : Fin 2 → ℂ) (α1 α2 σh_sq σn_sq : ℝ)
      (s1 s2 : Ω → ℂ) (hTilde1 hTilde2 : Ω → Fin 2 → ℂ) (n1 n2 : Ω → ℂ),
      0 ≤ σh_sq ∧ 0 < σn_sq ∧ α1 ^ 2 + α2 ^ 2 = 1 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧
      ‖chanInner h2 w2‖ ^ 2 ≤ ‖chanInner h1 w1‖ ^ 2 ∧
      HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P ∧
      HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P ∧
      HasLaw hTilde1 (effectiveErrorLaw 2 σh_sq) P ∧
      HasLaw hTilde2 (effectiveErrorLaw 2 σh_sq) P ∧
      MemLp n1 2 P ∧ ∫ ω, n1 ω ∂P = 0 ∧ ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ σn_sq ∧
      MemLp n2 2 P ∧ ∫ ω, n2 ω ∂P = 0 ∧ ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ σn_sq ∧
      (s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, (hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω)))) ∧
      (s2 ⟂ᵢ[P] (fun ω ↦ ((hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω)))) ∧
      (hTilde1 ⟂ᵢ[P] n1) ∧ (hTilde2 ⟂ᵢ[P] n2) ∧
      0 < nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq ∧
      ENNReal.ofReal (nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq) ≤
        (InformationTheory.mutualInfoRV (fun ω ↦ (α1 : ℂ) * s1 ω)
            (fun ω ↦ user1PostSicSignal h1 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde1 ω) (n1 ω)) P +
          InformationTheory.mutualInfoRV (fun ω ↦ (α2 : ℂ) * s2 ω)
            (fun ω ↦ user2Signal h2 w1 w2 α1 α2 (s1 ω) (s2 ω) (hTilde2 ω) (n2 ω)) P) /
          ENNReal.ofReal (Real.log 2) := by
  let Ω_e := (Fin 2 → ℂ) × ℂ
  let Ω := ℂ × (ℂ × (Ω_e × Ω_e))
  let μs : Measure ℂ := InformationTheory.complexGaussian1D 0 1
  let μh : Measure (Fin 2 → ℂ) := effectiveErrorLaw 2 1
  let μn : Measure ℂ := InformationTheory.complexGaussian1D 0 1
  let μe : Measure Ω_e := μh.prod μn
  let μee : Measure (Ω_e × Ω_e) := μe.prod μe
  let μrest : Measure (ℂ × (Ω_e × Ω_e)) := μs.prod μee
  let P : Measure Ω := μs.prod μrest
  have hP : IsProbabilityMeasure P := inferInstance
  let s1 : Ω → ℂ := fun ω ↦ ω.1
  let s2 : Ω → ℂ := fun ω ↦ ω.2.1
  let hTilde1 : Ω → Fin 2 → ℂ := fun ω ↦ ω.2.2.1.1
  let n1 : Ω → ℂ := fun ω ↦ ω.2.2.1.2
  let hTilde2 : Ω → Fin 2 → ℂ := fun ω ↦ ω.2.2.2.1
  let n2 : Ω → ℂ := fun ω ↦ ω.2.2.2.2
  let h1 : Fin 2 → ℂ := ![2, 0]
  let h2 : Fin 2 → ℂ := ![0, 1]
  let w1 : Fin 2 → ℂ := ![1, 0]
  let w2 : Fin 2 → ℂ := ![0, 1]
  let α1 : ℝ := 3 / 5
  let α2 : ℝ := 4 / 5
  have hs1 : HasLaw s1 μs P := measurePreserving_fst.hasLaw
  have hrest : HasLaw (fun ω : Ω ↦ ω.2) μrest P := measurePreserving_snd.hasLaw
  have hs2 : HasLaw s2 μs P := measurePreserving_fst.hasLaw.comp hrest
  have hee : HasLaw (fun ω : Ω ↦ ω.2.2) μee P := measurePreserving_snd.hasLaw.comp hrest
  have he1 : HasLaw (fun ω : Ω ↦ ω.2.2.1) μe P := measurePreserving_fst.hasLaw.comp hee
  have he2 : HasLaw (fun ω : Ω ↦ ω.2.2.2) μe P := measurePreserving_snd.hasLaw.comp hee
  have hh1 : HasLaw hTilde1 μh P := measurePreserving_fst.hasLaw.comp he1
  have hn1 : HasLaw n1 μn P := measurePreserving_snd.hasLaw.comp he1
  have hh2 : HasLaw hTilde2 μh P := measurePreserving_fst.hasLaw.comp he2
  have hn2 : HasLaw n2 μn P := measurePreserving_snd.hasLaw.comp he2
  have hn1_mem : MemLp n1 2 P :=
    hn1.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hn2_mem : MemLp n2 2 P :=
    hn2.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hn1_mean : ∫ ω, n1 ω ∂P = 0 := integral_complexGaussian1D_zero hn1
  have hn2_mean : ∫ ω, n2 ω ∂P = 0 := integral_complexGaussian1D_zero hn2
  have hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ 1 := by
    simpa [hn1_mean] using (integral_norm_sq_complexGaussian1D_hasLaw zero_le_one hn1).le
  have hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ 1 := by
    simpa [hn2_mean] using (integral_norm_sq_complexGaussian1D_hasLaw zero_le_one hn2).le
  have hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (s2 ω, (hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))) :=
    (indepFun_iff_hasLaw_prodMk_prod hs1 hrest).mpr HasLaw.id
  have hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ ((hTilde1 ω, n1 ω), (hTilde2 ω, n2 ω))) :=
    (indepFun_iff_hasLaw_prodMk_prod hs2 hee).mpr hrest
  have hInd_hn1 : hTilde1 ⟂ᵢ[P] n1 := (indepFun_iff_hasLaw_prodMk_prod hh1 hn1).mpr he1
  have hInd_hn2 : hTilde2 ⟂ᵢ[P] n2 := (indepFun_iff_hasLaw_prodMk_prod hh2 hn2).mpr he2
  have hw1 : w1 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [w1] at h0
  have hw2 : w2 ≠ 0 := fun h ↦ by
    have h1' := congrFun h 1
    simp [w2] at h1'
  have hc1 : chanInner h1 w1 = 2 := by
    simp [h1, w1, chanInner_def, dotProduct, Fin.sum_univ_two]
  have hc2 : chanInner h2 w2 = 1 := by
    simp [h2, w2, chanInner_def, dotProduct, Fin.sum_univ_two]
  have hord : ‖chanInner h2 w2‖ ^ 2 ≤ ‖chanInner h1 w1‖ ^ 2 := by
    rw [hc1, hc2]
    norm_num
  have hsum_pos : 0 < nomaSumRate h1 h2 w1 w2 α1 α2 1 1 := by
    have hr1_pos : 0 < nomaUser1Rate h1 w1 w2 α1 1 1 := by
      rw [nomaUser1Rate_def, hc1]
      have hv1 := vecNormSq_nonneg w1
      have hv2 := vecNormSq_nonneg w2
      have harg : 0 < α1 ^ 2 * ‖(2 : ℂ)‖ ^ 2 / (1 * (vecNormSq w1 + vecNormSq w2) + 1) := by
        have hden : 0 < 1 * (vecNormSq w1 + vecNormSq w2) + 1 := by linarith
        have hn : (0 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
        dsimp only [α1]
        positivity
      exact Real.logb_pos one_lt_two (lt_add_of_pos_right 1 harg)
    have hr2_nn : 0 ≤ nomaUser2Rate h2 w1 w2 α1 α2 1 1 :=
      nomaUser2Rate_nonneg h2 w1 w2 α1 α2 zero_le_one zero_le_one
    rw [nomaSumRate_def]
    linarith
  have hα : α1 ^ 2 + α2 ^ 2 = 1 := by norm_num [α1, α2]
  have hbound := theorem1_sum_rate h1 h2 w1 w2 zero_le_one zero_lt_one hα
    hs1 hs2 hh1 hh2 hn1_mem hn1_mean hn1_var hn2_mem hn2_mean hn2_var
    hInd_s1 hInd_s2 hInd_hn1 hInd_hn2
  refine ⟨Ω, inferInstance, P, hP, h1, h2, w1, w2, α1, α2, 1, 1,
    s1, s2, hTilde1, hTilde2, n1, n2,
    zero_le_one, zero_lt_one, hα, hw1, hw2, hord,
    hs1, hs2, hh1, hh2, hn1_mem, hn1_mean, hn1_var, hn2_mem, hn2_mean, hn2_var,
    hInd_s1, hInd_s2, hInd_hn1, hInd_hn2, hsum_pos, hbound⟩

end AchievableRates

end Papers.arxiv_2203_03004
