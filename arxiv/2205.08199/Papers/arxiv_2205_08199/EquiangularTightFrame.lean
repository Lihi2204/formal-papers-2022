module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Amani, Simone Bombari,
   Marco Mondelli, Rattana Pukdee, Stefano Rini, "Sharp asymptotics on the compression of
   two-layer neural networks", arXiv:2205.08199 (v4), https://arxiv.org/abs/2205.08199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ReluGaussianKernel
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2205_08199.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Equiangular Tight Frame Analysis for Two-Layer Neural Network Compression

Establishes the exact ETF limit objective, uniform optimal scaling amplitude bound, full
`M = 2` optimality characterization, ETF optimality conjecture statement, Frobenius kernel distance,
and concrete non-degenerate joint witnesses for `arXiv:2205.08199v4`.

## Main declarations

* `kernelMatrix_eq_of_isUnitETF`, `posDef_kernelMatrix_of_isUnitETF`,
  `covariancePseudoInverse_kernelMatrix_of_isUnitETF`, `limitObjective_eq_of_isUnitETF`.
* `optimalLimitScaling_apply_of_isUnitETF`, `abs_optimalLimitScaling_le_of_isUnitETF`.
* `limitObjective_fin_two_eq`, `limitObjective_le_four_of_fin_two`,
  `limitObjective_eq_four_iff_isUnitETF_fin_two`, `isUnitETF_fin_two_iff_eq_neg`,
  `limitObjective_le_of_isUnitETF_fin_two`.
* `etfOptimalityConjecture`, `etfOptimalityConjecture_two`, `kernelFrobeniusDist`,
  `kernelFrobeniusDist_nonneg`, `kernelFrobeniusDist_symm`, `kernelFrobeniusDist_self`,
  `kernelFrobeniusDist_eq_sqrt_sum`.
* `exists_isUnitETF_fin_two`, `exists_isUnitETF_fin_three`,
  `exists_joint_assumptions_and_etf_witness`.

## Source correspondence

From `arxiv_version1.tex` (`arXiv:2205.08199v4`, Section V):

* `lem:etf objective` and `eq:etf objective`: `limitObjective_eq_of_isUnitETF`.
* Satisfaction of Assumption `(A-b)` at ETF: `optimalLimitScaling_apply_of_isUnitETF` and
  `abs_optimalLimitScaling_le_of_isUnitETF`.
* `lemma:M2`: `limitObjective_fin_two_eq`, `limitObjective_le_four_of_fin_two`,
  `limitObjective_eq_four_iff_isUnitETF_fin_two`, `limitObjective_le_of_isUnitETF_fin_two`.
* Section V ETF optimality conjecture: `etfOptimalityConjecture` and
  `etfOptimalityConjecture_two`.
* `eq:distance`: `kernelFrobeniusDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08199

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Exact Kernel Matrix Inverse and ETF Limit Objective -/

section ETFObjective

private lemma kernelMatrix_apply_eq_reluArcKernel {d M N : ℕ}
    {u : Fin M → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (i : Fin M) (j : Fin N) :
    kernelMatrix u v i j = Real.reluArcKernel ⟪u i, v j⟫_ℝ := by
  rw [kernelMatrix_apply, ← ProbabilityTheory.reluGaussianKernel_def,
    ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one (hu i) (hv j)]

private lemma neg_inv_sub_one_mem_Icc {M : ℕ} (hM : 2 ≤ M) :
    -((M : ℝ) - 1)⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hinv_pos : 0 < ((M : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((M : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  exact ⟨by linarith, by linarith⟩

private lemma reluArcKernel_neg_inv_sub_one_lt_one {M : ℕ} (hM : 2 ≤ M) :
    Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) < Real.reluArcKernel 1 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlt : -((M : ℝ) - 1)⁻¹ < 1 := by
    have hpos : 0 < ((M : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  exact Real.strictMonoOn_reluArcKernel (neg_inv_sub_one_mem_Icc hM)
    ⟨by norm_num, le_rfl⟩ hlt

private lemma etf_denom_pos {M : ℕ} (hM : 2 ≤ M) :
    0 < Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) := by
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hc1 : 0 ≤ Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) :=
    Real.reluArcKernel_nonneg_of_mem_Icc (neg_inv_sub_one_mem_Icc hM)
  rw [Real.reluArcKernel_one]
  nlinarith

/-- Decomposition `G_{VV} = c₁ 11ᵀ + c₂ I` of the ReLU Gaussian kernel matrix for a unit ETF. -/
theorem kernelMatrix_eq_of_isUnitETF {d M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : IsUnitETF v) :
    kernelMatrix v v =
      Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) +
        (Real.reluArcKernel 1 - Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)) •
          (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext i j
  rw [kernelMatrix_apply_eq_reluArcKernel hv.unit_norm hv.unit_norm]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
    mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv.unit_norm i, one_pow]
    ring
  · simp only [hij, ↓reduceIte, hv.inner_of_ne hij]
    ring

/-- The ReLU Gaussian kernel matrix of any unit ETF with `2 ≤ M` is strictly positive definite. -/
theorem posDef_kernelMatrix_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) :
    (kernelMatrix v v).PosDef := by
  let c₁ : ℝ := Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)
  let c₂ : ℝ := Real.reluArcKernel 1 - c₁
  have hc₁ : 0 ≤ c₁ := Real.reluArcKernel_nonneg_of_mem_Icc (neg_inv_sub_one_mem_Icc hM)
  have hc₂ : 0 < c₂ := sub_pos.mpr (reluArcKernel_neg_inv_sub_one_lt_one hM)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_kernelMatrix v).isHermitian, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ kernelMatrix v v *ᵥ x =
      c₁ * (∑ i : Fin M, x i) ^ 2 + c₂ * ∑ i : Fin M, (x i) ^ 2 := by
    rw [kernelMatrix_eq_of_isUnitETF hv]
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hJ : x ⬝ᵥ (Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) *ᵥ x) = (∑ i : Fin M, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    have hI : x ⬝ᵥ x = ∑ i : Fin M, (x i) ^ 2 := by
      simp only [dotProduct, sq]
    rw [hJ, hI]
  rw [hquad]
  have hsum_sq_pos : 0 < ∑ i : Fin M, (x i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin M, x i ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, by positivity⟩
  nlinarith [sq_nonneg (∑ i : Fin M, x i)]

/-- Explicit Sherman-Morrison Moore-Penrose inverse of `kernelMatrix v v` for a unit ETF. -/
theorem covariancePseudoInverse_kernelMatrix_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) :
    (kernelMatrix v v).covariancePseudoInverse =
      -(Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) /
          ((Real.reluArcKernel 1 - Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)) *
            (Real.reluArcKernel 1 +
              ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)))) •
          Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) +
        (Real.reluArcKernel 1 - Real.reluArcKernel (-((M : ℝ) - 1)⁻¹))⁻¹ •
          (1 : Matrix (Fin M) (Fin M) ℝ) := by
  let c₁ : ℝ := Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)
  let c₂ : ℝ := Real.reluArcKernel 1 - c₁
  let den : ℝ := Real.reluArcKernel 1 + ((M : ℝ) - 1) * c₁
  let J : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let D : Matrix (Fin M) (Fin M) ℝ :=
    -(c₁ / (c₂ * den)) • J + c₂⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ)
  have hc₂_ne : c₂ ≠ 0 := (sub_pos.mpr (reluArcKernel_neg_inv_sub_one_lt_one hM)).ne'
  have hden_eq : den = (M : ℝ) * c₁ + c₂ := by dsimp [c₁, c₂, den]; ring
  have hden_ne : den ≠ 0 := (etf_denom_pos hM).ne'
  have hJJ : J * J = (M : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hGD : kernelMatrix v v * D = 1 := by
    rw [kernelMatrix_eq_of_isUnitETF hv]
    change (c₁ • J + c₂ • 1) * (-(c₁ / (c₂ * den)) • J + c₂⁻¹ • 1) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hJJ, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, smul_smul, smul_smul,
      smul_smul, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
    have hcoeff : c₁ * (-(c₁ / (c₂ * den)) * (M : ℝ)) + c₁ * c₂⁻¹ + c₂ * -(c₁ / (c₂ * den)) = 0 :=
      by
      field_simp [hc₂_ne, hden_ne]
      rw [hden_eq]
      ring
    have hdiag : c₂ * c₂⁻¹ = 1 := mul_inv_cancel₀ hc₂_ne
    linarith [show c₂ * c₂⁻¹ * (1 : Matrix (Fin M) (Fin M) ℝ) i j =
      (1 : Matrix (Fin M) (Fin M) ℝ) i j by rw [hdiag, one_mul]]
  have hDG : D * kernelMatrix v v = 1 := by
    have hsymG : (kernelMatrix v v)ᵀ = kernelMatrix v v := kernelMatrix_transpose v v
    have hsymD : Dᵀ = D := by
      ext i j; simp [D, J, Matrix.one_apply, eq_comm]
    calc D * kernelMatrix v v = (Dᵀ * (kernelMatrix v v)ᵀ) := by rw [hsymD, hsymG]
      _ = (kernelMatrix v v * D)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix (Fin M) (Fin M) ℝ)ᵀ := by rw [hGD]
      _ = 1 := Matrix.transpose_one
  have hpen : D = (kernelMatrix v v).covariancePseudoInverse := by
    refine Matrix.eq_covariancePseudoInverse_of_penrose (posSemidef_kernelMatrix v) ?_ ?_ ?_ ?_
    · rw [hGD, Matrix.one_mul]
    · rw [hDG, Matrix.one_mul]
    · rw [hGD]; exact Matrix.isHermitian_one
    · rw [hDG]; exact Matrix.isHermitian_one
  exact hpen.symm

private lemma covariancePseudoInverse_mulVec_one_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) :
    (kernelMatrix v v).covariancePseudoInverse *ᵥ (1 : Fin M → ℝ) =
      (Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹))⁻¹ •
        (1 : Fin M → ℝ) := by
  let c₁ : ℝ := Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)
  let c₂ : ℝ := Real.reluArcKernel 1 - c₁
  let den : ℝ := Real.reluArcKernel 1 + ((M : ℝ) - 1) * c₁
  have hc₂_ne : c₂ ≠ 0 := (sub_pos.mpr (reluArcKernel_neg_inv_sub_one_lt_one hM)).ne'
  have hden_eq : den = (M : ℝ) * c₁ + c₂ := by dsimp [c₁, c₂, den]; ring
  have hden_ne : den ≠ 0 := (etf_denom_pos hM).ne'
  rw [covariancePseudoInverse_kernelMatrix_of_isUnitETF hM hv]
  change (-(c₁ / (c₂ * den)) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) +
      c₂⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ (1 : Fin M → ℝ) = den⁻¹ • (1 : Fin M → ℝ)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hc₂_ne, hden_ne]
  rw [hden_eq]
  ring

/-- Exact evaluation of the target-independent limit objective at a unit ETF
(`lem:etf objective`, `eq:etf objective`). -/
theorem limitObjective_eq_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) :
    limitObjective v =
      (M : ℝ) /
        (Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)) := by
  rw [limitObjective_def, covariancePseudoInverse_mulVec_one_of_isUnitETF hM hv, dotProduct_smul,
    smul_eq_mul]
  have h11 : (1 : Fin M → ℝ) ⬝ᵥ (1 : Fin M → ℝ) = (M : ℝ) := by simp [dotProduct]
  rw [h11, div_eq_mul_inv, mul_comm]

/-- Closed-form coordinate values of `optimalLimitScaling` at a unit ETF. -/
theorem optimalLimitScaling_apply_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M) (μa : ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) (i : Fin M) :
    optimalLimitScaling μa v i =
      (M : ℝ) * μa /
        (2 * Real.pi *
          (Real.reluArcKernel 1 +
            ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹))) := by
  have hden_ne :
      Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) ≠ 0 :=
    (etf_denom_pos hM).ne'
  rw [optimalLimitScaling_apply, covariancePseudoInverse_mulVec_one_of_isUnitETF hM hv]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  field_simp [hden_ne, Real.pi_ne_zero]

/-- Uniform `M`-independent bound proving Assumption `(A-b)` at a unit ETF with constant `|μa|`. -/
theorem abs_optimalLimitScaling_le_of_isUnitETF {d M : ℕ} (hM : 2 ≤ M) (μa : ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : IsUnitETF v) (i : Fin M) :
    |optimalLimitScaling μa v i| ≤ |μa| := by
  rw [optimalLimitScaling_apply_of_isUnitETF hM μa hv i]
  have hmem := neg_inv_sub_one_mem_Icc hM
  have hge : 1 / (2 * Real.pi) + (1 / 4 : ℝ) * (-((M : ℝ) - 1)⁻¹) ≤
      Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) := by
    rw [Real.reluArcKernel_eq_tsum_of_mem_Icc hmem]
    have htsum_nonneg : 0 ≤ ∑' k : ℕ,
        Real.reluKernelCoeff (k + 1) * (-((M : ℝ) - 1)⁻¹) ^ (2 * (k + 1)) := by
      refine tsum_nonneg fun k ↦ mul_nonneg (Real.reluKernelCoeff_nonneg (k + 1)) ?_
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_ge : (M : ℝ) / (2 * Real.pi) ≤
      Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) := by
    have hmul : ((M : ℝ) - 1) * (1 / (2 * Real.pi) + (1 / 4 : ℝ) * (-((M : ℝ) - 1)⁻¹)) ≤
        ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹) :=
      mul_le_mul_of_nonneg_left hge hM1_pos.le
    have hsimp : ((M : ℝ) - 1) * (1 / (2 * Real.pi) + (1 / 4 : ℝ) * (-((M : ℝ) - 1)⁻¹)) =
        ((M : ℝ) - 1) / (2 * Real.pi) - 1 / 4 := by
      field_simp [hM1_pos.ne', hpi_pos.ne']; ring
    rw [Real.reluArcKernel_one]
    have hquarter : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsub : (M : ℝ) / (2 * Real.pi) = ((M : ℝ) - 1) / (2 * Real.pi) + 1 / (2 * Real.pi) := by
      field_simp [hpi_pos.ne']; ring
    linarith
  have hden_pos : 0 < 2 * Real.pi *
      (Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)) :=
    mul_pos (by positivity) (etf_denom_pos hM)
  have hM_le_den : (M : ℝ) ≤ 2 * Real.pi *
      (Real.reluArcKernel 1 + ((M : ℝ) - 1) * Real.reluArcKernel (-((M : ℝ) - 1)⁻¹)) := by
    have := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    rwa [mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)] at this
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), abs_of_pos hden_pos]
  rw [div_le_iff₀ hden_pos]
  nlinarith [abs_nonneg μa]

end ETFObjective

/-! ### Optimality of ETFs in the `M = 2` Case -/

section CaseMTwo

/-- Exact closed-form evaluation of `limitObjective` for any pair of unit vectors (`M = 2`),
covering both the non-degenerate (`⟪v 0, v 1⟫_ℝ < 1`) and collinear (`⟪v 0, v 1⟫_ℝ = 1`) cases. -/
theorem limitObjective_fin_two_eq {d : ℕ} {v : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ‖v i‖ = 1) :
    limitObjective v = 4 / (1 + 2 * Real.reluArcKernel ⟪v 0, v 1⟫_ℝ) := by
  let g : ℝ := Real.reluArcKernel ⟪v 0, v 1⟫_ℝ
  have hinner_mem : ⟪v 0, v 1⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hcs : |⟪v 0, v 1⟫_ℝ| ≤ 1 := by
      simpa [hv 0, hv 1] using abs_real_inner_le_norm (v 0) (v 1)
    exact abs_le.mp hcs
  have hg_nonneg : 0 ≤ g := Real.reluArcKernel_nonneg_of_mem_Icc hinner_mem
  have hg_le : g ≤ 1 / 2 := Real.reluArcKernel_le_half_of_mem_Icc hinner_mem
  have hG_entry : ∀ i j : Fin 2, kernelMatrix v v i j = if i = j then 1 / 2 else g := by
    intro i j
    rw [kernelMatrix_apply_eq_reluArcKernel hv hv]
    fin_cases i <;> fin_cases j
    · simp [hv 0, Real.reluArcKernel_one]
    · simp [g]
    · simp [g, real_inner_comm]
    · simp [hv 1, Real.reluArcKernel_one]
  by_cases hlt : g < 1 / 2
  · have hdet_ne : 1 - 4 * g ^ 2 ≠ 0 := by nlinarith
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -(4 * g)
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 - 4 * g ^ 2)⁻¹ • A
    have hGA : kernelMatrix v v * A = (1 - 4 * g ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp only [Matrix.mul_apply, A, Matrix.of_apply, Fin.sum_univ_two, hG_entry,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hAG : A * kernelMatrix v v = (1 - 4 * g ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp only [Matrix.mul_apply, A, Matrix.of_apply, Fin.sum_univ_two, hG_entry,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hGD : kernelMatrix v v * D = 1 := by
      dsimp [D]
      rw [Matrix.mul_smul, hGA, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hDG : D * kernelMatrix v v = 1 := by
      dsimp [D]
      rw [Matrix.smul_mul, hAG, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hpinv : (kernelMatrix v v).covariancePseudoInverse = D := by
      refine (Matrix.eq_covariancePseudoInverse_of_penrose (posSemidef_kernelMatrix v) ?_ ?_ ?_
        ?_).symm
      · rw [hGD, Matrix.one_mul]
      · rw [hDG, Matrix.one_mul]
      · rw [hGD]; exact Matrix.isHermitian_one
      · rw [hDG]; exact Matrix.isHermitian_one
    rw [limitObjective_def, hpinv]
    have hquad : (1 : Fin 2 → ℝ) ⬝ᵥ D *ᵥ 1 = (1 - 4 * g ^ 2)⁻¹ * (4 - 8 * g) := by
      dsimp only [D]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [A, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.one_apply, mul_one, one_mul,
        Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
      ring
    rw [hquad]
    have hden_ne : 1 + 2 * g ≠ 0 := by linarith
    change (1 - 4 * g ^ 2)⁻¹ * (4 - 8 * g) = 4 / (1 + 2 * g)
    field_simp [hdet_ne, hden_ne]
    ring
  · have hg_eq : g = 1 / 2 := le_antisymm hg_le (not_lt.mp hlt)
    have hG_all : ∀ i j : Fin 2, kernelMatrix v v i j = 1 / 2 := by
      intro i j; rw [hG_entry i j, hg_eq]; split_ifs <;> rfl
    have hG_sq : kernelMatrix v v * kernelMatrix v v = kernelMatrix v v := by
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hG_all]
      norm_num
    have hpinv : (kernelMatrix v v).covariancePseudoInverse = kernelMatrix v v := by
      refine (Matrix.eq_covariancePseudoInverse_of_penrose (posSemidef_kernelMatrix v) ?_ ?_ ?_
        ?_).symm
      · rw [hG_sq, hG_sq]
      · rw [hG_sq, hG_sq]
      · rw [hG_sq]; exact (posSemidef_kernelMatrix v).isHermitian
      · rw [hG_sq]; exact (posSemidef_kernelMatrix v).isHermitian
    rw [limitObjective_def, hpinv]
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one, one_mul, Fin.sum_univ_two, hG_all]
    change (1 / 2 + 1 / 2) + (1 / 2 + 1 / 2) = 4 / (1 + 2 * g)
    rw [hg_eq]
    norm_num

/-- Upper bound `R̃(V) ≤ 4` for all pairs of unit vectors (`lemma:M2`). -/
theorem limitObjective_le_four_of_fin_two {d : ℕ} {v : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ‖v i‖ = 1) : limitObjective v ≤ 4 := by
  rw [limitObjective_fin_two_eq hv]
  have hinner_mem : ⟪v 0, v 1⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    exact abs_le.mp (by simpa [hv 0, hv 1] using abs_real_inner_le_norm (v 0) (v 1))
  have hg : 0 ≤ Real.reluArcKernel ⟪v 0, v 1⟫_ℝ :=
    Real.reluArcKernel_nonneg_of_mem_Icc hinner_mem
  have hden : 1 ≤ 1 + 2 * Real.reluArcKernel ⟪v 0, v 1⟫_ℝ := by linarith
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- Exact characterization of the `M = 2` maximizers: `R̃(V) = 4` if and only if `v` is a unit
ETF (equivalently `v 1 = -v 0`). -/
theorem limitObjective_eq_four_iff_isUnitETF_fin_two {d : ℕ}
    {v : Fin 2 → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1) :
    limitObjective v = 4 ↔ IsUnitETF v := by
  have hinner_mem : ⟪v 0, v 1⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by simpa [hv 0, hv 1] using abs_real_inner_le_norm (v 0) (v 1))
  constructor
  · intro h4
    rw [limitObjective_fin_two_eq hv] at h4
    have hg_nonneg : 0 ≤ Real.reluArcKernel ⟪v 0, v 1⟫_ℝ :=
      Real.reluArcKernel_nonneg_of_mem_Icc hinner_mem
    have hden_pos : 0 < 1 + 2 * Real.reluArcKernel ⟪v 0, v 1⟫_ℝ := by linarith
    have hg0 : Real.reluArcKernel ⟪v 0, v 1⟫_ℝ = 0 := by
      have hmul := (div_eq_iff hden_pos.ne').mp h4
      linarith
    have hinner_neg : ⟪v 0, v 1⟫_ℝ = -1 := by
      by_contra hne
      have hgt : -1 < ⟪v 0, v 1⟫_ℝ := lt_of_le_of_ne hinner_mem.1 (Ne.symm hne)
      have hpos : Real.reluArcKernel (-1) < Real.reluArcKernel ⟪v 0, v 1⟫_ℝ :=
        Real.strictMonoOn_reluArcKernel ⟨le_rfl, by norm_num⟩ hinner_mem hgt
      rw [Real.reluArcKernel_neg_one, hg0] at hpos
      exact lt_irrefl 0 hpos
    refine (isUnitETF_iff v).mpr ⟨hv, fun i j hij ↦ ?_⟩
    norm_num
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hinner_neg
    · rw [real_inner_comm]; exact hinner_neg
    · exact absurd rfl hij
  · intro hetf
    rw [limitObjective_eq_of_isUnitETF le_rfl hetf]
    norm_num [Real.reluArcKernel_one, Real.reluArcKernel_neg_one]

/-- Equivalent antipodal characterization of `IsUnitETF` for `M = 2`. -/
theorem isUnitETF_fin_two_iff_eq_neg {d : ℕ} {v : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ‖v i‖ = 1) : IsUnitETF v ↔ v 1 = -v 0 := by
  constructor
  · intro hetf
    have hinner : ⟪v 0, v 1⟫_ℝ = -1 := by
      have h := hetf.inner_of_ne (show (0 : Fin 2) ≠ 1 by decide)
      norm_num at h
      exact h
    have hnorm : ‖v 0 + v 1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hv 0, hv 1, hinner]; norm_num
    have hadd : v 0 + v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact eq_neg_of_add_eq_zero_right hadd
  · intro hneg
    refine (isUnitETF_iff v).mpr ⟨hv, fun i j hij ↦ ?_⟩
    have h01 : ⟪v 0, v 1⟫_ℝ = -1 := by
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hv 0]; norm_num
    norm_num
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · rw [real_inner_comm]; exact h01
    · exact absurd rfl hij

/-- ETF optimality for `M = 2`: every pair of unit vectors has limit objective at most that of
any unit ETF (`lemma:M2`). -/
theorem limitObjective_le_of_isUnitETF_fin_two {d : ℕ}
    {v v_etf : Fin 2 → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (hetf : IsUnitETF v_etf) : limitObjective v ≤ limitObjective v_etf := by
  rw [(limitObjective_eq_four_iff_isUnitETF_fin_two hetf.unit_norm).mpr hetf]
  exact limitObjective_le_four_of_fin_two hv

end CaseMTwo

/-! ### ETF Optimality Conjecture and Kernel Frobenius Distance -/

section ConjectureAndDistance

/-- Section V open conjecture: for fixed ambient dimension `d` and compressed width `M`, every
unit ETF maximizes the target-independent limit objective `limitObjective` among unit-norm
weight configurations. -/
def etfOptimalityConjecture (d M : ℕ) : Prop :=
  ∀ (v v_etf : Fin M → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖v i‖ = 1) → IsUnitETF v_etf → limitObjective v ≤ limitObjective v_etf

theorem etfOptimalityConjecture_def (d M : ℕ) :
    etfOptimalityConjecture d M =
      (∀ (v v_etf : Fin M → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ = 1) → IsUnitETF v_etf → limitObjective v ≤ limitObjective v_etf) := by
  rfl

@[simp] theorem etfOptimalityConjecture_iff (d M : ℕ) :
    etfOptimalityConjecture d M ↔
      ∀ (v v_etf : Fin M → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ = 1) → IsUnitETF v_etf → limitObjective v ≤ limitObjective v_etf := by
  rw [etfOptimalityConjecture_def]

/-- The ETF optimality conjecture holds unconditionally for `M = 2` in every dimension `d`. -/
theorem etfOptimalityConjecture_two (d : ℕ) : etfOptimalityConjecture d 2 :=
  fun _ _ hv hetf ↦ limitObjective_le_of_isUnitETF_fin_two hv hetf

section FrobeniusDistance

open scoped Matrix.Norms.Frobenius

/-- Distance `d(V, V') = ‖G_{VV} - G_{V'V'}‖_F` between two compressed weight configurations
(`eq:distance`). -/
def kernelFrobeniusDist {d M : ℕ} (v v' : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖kernelMatrix v v - kernelMatrix v' v'‖

theorem kernelFrobeniusDist_def {d M : ℕ} (v v' : Fin M → EuclideanSpace ℝ (Fin d)) :
    kernelFrobeniusDist v v' = ‖kernelMatrix v v - kernelMatrix v' v'‖ := by rfl

theorem kernelFrobeniusDist_nonneg {d M : ℕ} (v v' : Fin M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelFrobeniusDist v v' := by
  rw [kernelFrobeniusDist_def]
  exact norm_nonneg _

theorem kernelFrobeniusDist_symm {d M : ℕ} (v v' : Fin M → EuclideanSpace ℝ (Fin d)) :
    kernelFrobeniusDist v v' = kernelFrobeniusDist v' v := by
  rw [kernelFrobeniusDist_def, kernelFrobeniusDist_def, ← neg_sub, norm_neg]

@[simp] theorem kernelFrobeniusDist_self {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    kernelFrobeniusDist v v = 0 := by
  rw [kernelFrobeniusDist_def, sub_self, norm_zero]

/-- Explicit square-root sum-of-squares expansion of `kernelFrobeniusDist`. -/
theorem kernelFrobeniusDist_eq_sqrt_sum {d M : ℕ} (v v' : Fin M → EuclideanSpace ℝ (Fin d)) :
    kernelFrobeniusDist v v' =
      Real.sqrt (∑ i : Fin M, ∑ j : Fin M, (kernelMatrix v v i j - kernelMatrix v' v' i j) ^ 2) :=
  by
  rw [kernelFrobeniusDist_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, sq_abs]

end FrobeniusDistance

end ConjectureAndDistance

/-! ### Non-Degenerate ETF and Joint Assumption Witnesses -/

section NonVacuityWitnesses

/-- Concrete unit ETF witness for `d = 2, M = 2`: antipodal unit vectors `(1, 0), (-1, 0)`. -/
theorem exists_isUnitETF_fin_two :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2), IsUnitETF v := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  refine ⟨v, ?_⟩
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i; fin_cases i <;> simp [v, e₀]
  exact (isUnitETF_fin_two_iff_eq_neg hv).mpr (by simp [v])

/-- Concrete unit ETF witness for `d = 2, M = 3`: vertices of an equilateral triangle on `S¹`. -/
theorem exists_isUnitETF_fin_three :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2), IsUnitETF v := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hinner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  refine ⟨v, (isUnitETF_iff v).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [hnorm_sq]
      fin_cases i <;> simp [v, v₀, v₁, v₂] <;> nlinarith [hsq3]
    nlinarith [norm_nonneg (v i)]
  · intro i j hij
    have hcast : -(((3 : ℕ) : ℝ) - 1)⁻¹ = -(1 / 2 : ℝ) := by norm_num
    rw [hcast, hinner]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [v, v₀, v₁]
    · simp [v, v₀, v₂]
    · simp [v, v₀, v₁]
    · exact absurd rfl hij
    · simp [v, v₁, v₂]; nlinarith [hsq3]
    · simp [v, v₀, v₂]
    · simp [v, v₁, v₂]; nlinarith [hsq3]
    · exact absurd rfl hij

/-- Joint non-vacuity witness showing that Assumptions `(A-w)`, `(A-a)`, `(A-b)`, and `IsUnitETF`
hold simultaneously on a concrete non-degenerate probability space with non-constant random
weights and non-constant random coefficients (`d = 2, N = 2, M = 2`). -/
theorem exists_joint_assumptions_and_etf_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (σW A μa B : ℝ) (w : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)) (a : Fin 2 → Ω → ℝ)
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsSubgaussianUnitWeights P σW w ∧
      IsBoundedTargetCoeffs P A μa w a ∧
      IsUnitETF v ∧
      (∀ m, |optimalLimitScaling μa v m| ≤ B) ∧
      (∃ ω₁ ω₂, w 0 ω₁ ≠ w 0 ω₂) ∧
      (∃ ω₁ ω₂, a 0 ω₁ ≠ a 0 ω₂) := by
  let S := Fin 4
  let T := Fin 2
  let Ω := (Fin 2 → S) × (Fin 2 → T)
  let pS : PMF S := PMF.ofFintype (fun _ : S ↦ ((4 : ENNReal)⁻¹)) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let pT : PMF T := PMF.ofFintype (fun _ : T ↦ ((2 : ENNReal)⁻¹)) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let μS : Measure S := pS.toMeasure
  let μT : Measure T := pT.toMeasure
  have : IsProbabilityMeasure μS := PMF.toMeasure.isProbabilityMeasure pS
  have : IsProbabilityMeasure μT := PMF.toMeasure.isProbabilityMeasure pT
  let PW : Measure (Fin 2 → S) := Measure.pi fun _ : Fin 2 ↦ μS
  let PA : Measure (Fin 2 → T) := Measure.pi fun _ : Fin 2 ↦ μT
  let P : Measure Ω := PW.prod PA
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let wVal : S → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  let aVal : T → ℝ := ![1, 3]
  let w : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ wVal (ω.1 n)
  let a : Fin 2 → Ω → ℝ := fun n ω ↦ aVal (ω.2 n)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  let σW : ℝ := Real.sqrt 2 / Real.sqrt (Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hσW_nonneg : 0 ≤ σW := by positivity
  have hwVal_norm (s : S) : ‖wVal s‖ = 1 := by
    fin_cases s <;> simp [wVal, e₀, e₁]
  have haVal_le (t : T) : |aVal t| ≤ 3 := by
    fin_cases t <;> norm_num [aVal]
  have hmeas_w (n : Fin 2) : Measurable (w n) :=
    (measurable_of_finite wVal).comp ((measurable_pi_apply n).comp measurable_fst)
  have hmeas_a (n : Fin 2) : Measurable (a n) :=
    (measurable_of_finite aVal).comp ((measurable_pi_apply n).comp measurable_snd)
  have hfst_mp : MeasurePreserving Prod.fst P PW := MeasureTheory.measurePreserving_fst
  have hsnd_mp : MeasurePreserving Prod.snd P PA := MeasureTheory.measurePreserving_snd
  have hcoordW_mp (n : Fin 2) : MeasurePreserving (fun ω : Ω ↦ ω.1 n) P μS :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μS) n).comp hfst_mp
  have hcoordA_mp (n : Fin 2) : MeasurePreserving (fun ω : Ω ↦ ω.2 n) P μT :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μT) n).comp hsnd_mp
  have hw_map (n : Fin 2) : P.map (w n) = μS.map wVal := by
    change P.map (wVal ∘ fun ω : Ω ↦ ω.1 n) = μS.map wVal
    rw [← Measure.map_map (measurable_of_finite wVal) ((measurable_pi_apply n).comp measurable_fst),
      (hcoordW_mp n).map_eq]
  have ha_map (n : Fin 2) : P.map (a n) = μT.map aVal := by
    change P.map (aVal ∘ fun ω : Ω ↦ ω.2 n) = μT.map aVal
    rw [← Measure.map_map (measurable_of_finite aVal) ((measurable_pi_apply n).comp measurable_snd),
      (hcoordA_mp n).map_eq]
  have hw_indep : ProbabilityTheory.iIndepFun w P := by
    let fw : (Fin 2 → S) → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun x n ↦ wVal (x n)
    have hmeas_fw : Measurable fw :=
      measurable_pi_iff.mpr fun n ↦ (measurable_of_finite wVal).comp (measurable_pi_apply n)
    have hpi : ProbabilityTheory.iIndepFun (fun n (x : Fin 2 → S) ↦ wVal (x n)) PW :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_finite wVal).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hmeas_w n).aemeasurable).mpr ?_
    have hpi_eq := (iIndepFun_iff_map_fun_eq_pi_map fun n ↦
      ((measurable_of_finite wVal).comp (measurable_pi_apply n)).aemeasurable).mp hpi
    change P.map (fw ∘ Prod.fst) = Measure.pi fun n ↦ P.map (w n)
    rw [← Measure.map_map hmeas_fw measurable_fst, hfst_mp.map_eq]
    have hpi_eq' : PW.map fw = Measure.pi fun n ↦ PW.map (fun x : Fin 2 → S ↦ wVal (x n)) :=
      hpi_eq
    rw [hpi_eq']
    refine congrArg Measure.pi (funext fun n ↦ ?_)
    rw [hw_map n]
    change PW.map (wVal ∘ fun x : Fin 2 → S ↦ x n) = μS.map wVal
    rw [← Measure.map_map (measurable_of_finite wVal) (measurable_pi_apply n),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μS) n).map_eq]
  have ha_indep : ProbabilityTheory.iIndepFun a P := by
    let fa : (Fin 2 → T) → Fin 2 → ℝ := fun y n ↦ aVal (y n)
    have hmeas_fa : Measurable fa :=
      measurable_pi_iff.mpr fun n ↦ (measurable_of_finite aVal).comp (measurable_pi_apply n)
    have hpi : ProbabilityTheory.iIndepFun (fun n (y : Fin 2 → T) ↦ aVal (y n)) PA :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_finite aVal).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map fun n ↦ (hmeas_a n).aemeasurable).mpr ?_
    have hpi_eq := (iIndepFun_iff_map_fun_eq_pi_map fun n ↦
      ((measurable_of_finite aVal).comp (measurable_pi_apply n)).aemeasurable).mp hpi
    change P.map (fa ∘ Prod.snd) = Measure.pi fun n ↦ P.map (a n)
    rw [← Measure.map_map hmeas_fa measurable_snd, hsnd_mp.map_eq]
    have hpi_eq' : PA.map fa = Measure.pi fun n ↦ PA.map (fun y : Fin 2 → T ↦ aVal (y n)) :=
      hpi_eq
    rw [hpi_eq']
    refine congrArg Measure.pi (funext fun n ↦ ?_)
    rw [ha_map n]
    change PA.map (aVal ∘ fun y : Fin 2 → T ↦ y n) = μT.map aVal
    rw [← Measure.map_map (measurable_of_finite aVal) (measurable_pi_apply n),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μT) n).map_eq]
  have hwa_indep : IndepFun (fun ω n ↦ w n ω) (fun ω n ↦ a n ω) P :=
    ProbabilityTheory.indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ (measurable_of_finite wVal).comp (measurable_pi_apply n))
      (measurable_pi_iff.mpr fun n ↦ (measurable_of_finite aVal).comp (measurable_pi_apply n))
  have hw_int (n : Fin 2) : ∫ ω, w n ω ∂P = 0 := by
    have h1 : ∫ ω, w n ω ∂P = ∫ s, wVal s ∂μS := by
      rw [← (hcoordW_mp n).map_eq,
        MeasureTheory.integral_map (hcoordW_mp n).measurable.aemeasurable
          (measurable_of_finite wVal).aestronglyMeasurable]
    rw [h1, integral_fintype (Integrable.of_finite)]
    dsimp [S]
    rw [Fin.sum_univ_four]
    simp [μS, Measure.real_def, pS, wVal, smul_neg]
  have ha_int (n : Fin 2) : ∫ ω, a n ω ∂P = 2 := by
    have h1 : ∫ ω, a n ω ∂P = ∫ t, aVal t ∂μT := by
      rw [← (hcoordA_mp n).map_eq,
        MeasureTheory.integral_map (hcoordA_mp n).measurable.aemeasurable
          (measurable_of_finite aVal).aestronglyMeasurable]
    rw [h1, integral_fintype (Integrable.of_finite)]
    dsimp [T]
    rw [Fin.sum_univ_two]
    simp only [μT, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      pT, PMF.ofFintype_apply, aVal, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hw_orlicz (n : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
      MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ∧
      psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt 2 := by
    have hle_one : ∀ ω, |⟪u, w n ω⟫_ℝ| ≤ |((1 : ℝ))| := fun ω ↦ by
      rw [abs_one]
      simpa [w, hu, hwVal_norm (ω.1 n)] using abs_real_inner_le_norm u (w n ω)
    have hconst_mem : MemOrliczPsi 2 (fun _ : Ω ↦ (1 : ℝ)) P := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_const two_pos]
      exact ENNReal.ofReal_ne_top
    have hmem : MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P := by
      rw [memOrliczPsi_iff_lt_top]
      exact lt_of_le_of_lt
        (eOrliczPsiNorm_mono_ae two_pos (Filter.Eventually.of_forall hle_one))
        (memOrliczPsi_iff_lt_top.mp hconst_mem)
    refine ⟨hmem, ?_⟩
    calc psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P
        ≤ psiOrliczNorm 2 (fun _ : Ω ↦ (1 : ℝ)) P :=
          psiOrliczNorm_mono_ae two_pos hconst_mem (Filter.Eventually.of_forall hle_one)
      _ = |(1 : ℝ)| / (Real.log 2) ^ (1 / (2 : ℝ)) := psiOrliczNorm_const two_pos 1 P
      _ = σW / Real.sqrt 2 := by
          rw [abs_one, ← Real.sqrt_eq_rpow]
          dsimp [σW]
          have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          field_simp [hsq2]
  have hv_etf : IsUnitETF v := by
    have hv_norm : ∀ i, ‖v i‖ = 1 := fun i ↦ by fin_cases i <;> simp [v, e₀]
    exact (isUnitETF_fin_two_iff_eq_neg hv_norm).mpr (by simp [v])
  refine ⟨Ω, inferInstance, P, inferInstance, σW, 3, 2, 2, w, a, v, ?_, ?_, hv_etf, ?_, ?_, ?_⟩
  · exact (isSubgaussianUnitWeights_iff P σW w).mpr
      ⟨hσW_nonneg, hw_indep, hmeas_w, fun i j ↦ by rw [hw_map i, hw_map j], hw_int,
        fun n ω ↦ hwVal_norm (ω.1 n), hw_orlicz⟩
  · exact (isBoundedTargetCoeffs_iff P 3 2 w a).mpr
      ⟨by norm_num, by norm_num, ha_indep, hwa_indep, hmeas_a,
        fun i j ↦ by rw [ha_map i, ha_map j], fun n ω ↦ haVal_le (ω.2 n), ha_int⟩
  · intro m
    simpa using abs_optimalLimitScaling_le_of_isUnitETF le_rfl 2 hv_etf m
  · refine ⟨(fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 1, fun _ ↦ 0), ?_⟩
    simp only [w, wVal, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e₀] at h0
    norm_num at h0
  · refine ⟨(fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 0, fun _ ↦ 1), ?_⟩
    norm_num [a, aVal]

end NonVacuityWitnesses

end Papers.arxiv_2205_08199

end
