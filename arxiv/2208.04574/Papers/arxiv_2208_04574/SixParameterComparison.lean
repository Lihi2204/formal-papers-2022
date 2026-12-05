module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import Papers.arxiv_2208_04574.FlatPlateReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with the General 6-Parameter Linear Shell Model

Orthogonal tangential/normal splitting (`\eqref{54,1}`), engineering vs. Lamé stiffness
identities, 6-parameter Pietraszkiewicz–Chróścielewski and Eremeyev–Pietraszkiewicz quadratic
energies (`\eqref{56}`, `\eqref{58}`), constitutive matching of the $O(h^5)$ linear isotropic
Cosserat shell model (Remark 5.1 (i)–(v)), and Cayley–Hamilton curvature expansions
(`linear-models.tex`, Section 5, lines 1132–1198).

## Main declarations

- **Tangential/normal splitting**: `tangentialPart`, `normalPart`, `tangentialPart_add_normalPart`,
  `tangentialPart_tensorA_eq`, `normalPart_tensorA_eq`,
  `frobenius_inner_tangentialPart_normalPart`, `frobenius_norm_sq_tangentialPart_add_normalPart`,
  and `frobenius_norm_sq_normalPart` (Footnote 2).
- **Engineering vs. Lamé stiffnesses and errata**: `stretchingStiffness`, `bendingStiffness`,
  `stretchingStiffness_eq`, `stretchingStiffness_mul_poissonRatio`,
  `stretchingStiffness_mul_one_sub_poissonRatio`, `bendingStiffness_eq`,
  `bendingStiffness_mul_poissonRatio`, `bendingStiffness_mul_one_sub_poissonRatio`,
  `erratum_pietraszkiewicz_C_nu`, and `erratum_pietraszkiewicz_D_nu`.
- **6-parameter comparison & Remark 5.1**: `energyPietraszkiewicz`, `energyEP`,
  `energyPietraszkiewicz_eq_energyEP`, `two_mul_shellEnergy_eq_tangential`,
  `two_mul_curvEnergy_eq_tangential`, `shellMembEnergy_add_curvEnergy_eq_energyEP`,
  `shellMembEnergy_add_curvEnergy_lin_eq_energyEP`, `drillCoupleModulus_eq`,
  `erratum_remark_5_1_beta1`, `tensorB_sq_eq_two_meanCurv_sub_gaussCurv`,
  `curvEnergy_mul_tensorB_sq_eq`, `mpEnergy_strain_bend_mul_tensorB_eq`,
  `shellEnergyBilin_strain_mul_tensorB_eq`, and `remark_5_1_v_parabolicCylinder_witness`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  Section 5 (`A comparison with the general 6-parameter shell linear model`, lines 1132–1198):
  `\eqref{54,1}`, Footnote 2, `\eqref{56}`, `\eqref{58}`, and Remark 5.1 (i)–(v).

## Formalization Notes

- Lines 1159–1161: the Lamé–engineering relations write
  $C\nu = \frac{4\mu(\lambda+\mu)}{\lambda+2\mu}h$ and
  $D\nu = \frac{4\mu(\lambda+\mu)}{\lambda+2\mu}\frac{h^3}{12}$ (the formulas for $C$ and $D$
  rather than $C\nu$ and $D\nu$), whereas $C\nu = \frac{2\mu\lambda}{\lambda+2\mu}h$ and
  $D\nu = \frac{2\mu\lambda}{\lambda+2\mu}\frac{h^3}{12}$ (`erratum_pietraszkiewicz_C_nu`,
  `erratum_pietraszkiewicz_D_nu`).
- Remark 5.1 (i) (line 1179): $\beta_1$ is stated as
  $2(h - {\rm K}\frac{h^3}{12})\mu L_{\rm c}^2 \frac{12 b_3 - b_1}{3}$, whereas matching
  $W_{\rm curv}(\mathcal{K}_{e,s}^{\rm lin})$ gives
  $2(h - {\rm K}\frac{h^3}{12})\mu L_{\rm c}^2 \frac{3 b_3 - b_1}{3}$
  (`shellMembEnergy_add_curvEnergy_eq_energyEP`, `erratum_remark_5_1_beta1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma matrix_inv_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)

private lemma norm_euclideanSingle {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-! ### 1. Orthogonal Tangential/Normal Splitting (`\eqref{54,1}`, Footnote 2) -/

section TangentialNormalSplitting

/-- Tangential part `X^∥ = A * X` of a `3 × 3` matrix with respect to the projection tensor `A`
(`\eqref{54,1}`). -/
def tangentialPart (A X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := A * X

theorem tangentialPart_def (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentialPart A X = A * X := by rfl

@[simp, grind =] theorem tangentialPart_apply (A X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    tangentialPart A X i j = (A * X) i j := by rfl

/-- Normal part `X^⊥ = (1 - A) * X` of a `3 × 3` matrix with respect to the projection tensor `A`
(`\eqref{54,1}`). -/
def normalPart (A X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 - A) * X

theorem normalPart_def (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    normalPart A X = (1 - A) * X := by rfl

@[simp, grind =] theorem normalPart_apply (A X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    normalPart A X i j = ((1 - A) * X) i j := by rfl

/-- Reconstruction identity `X^∥ + X^⊥ = X`. -/
theorem tangentialPart_add_normalPart (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentialPart A X + normalPart A X = X := by
  rw [tangentialPart_def, normalPart_def, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

/-- At a regular point, `tangentialPart (tensorA y₀ x) X = (1 - n₀ ⊗ n₀) * X` (`\eqref{54,1}`). -/
theorem tangentialPart_tensorA_eq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentialPart (tensorA y₀ x) X =
      (1 - Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x)) * X := by
  rw [tangentialPart_def, tensorA_eq_one_sub_outer hnc]

/-- At a regular point, `normalPart (tensorA y₀ x) X = (n₀ ⊗ n₀) * X` (`\eqref{54,1}`). -/
theorem normalPart_tensorA_eq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    normalPart (tensorA y₀ x) X =
      Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) * X := by
  rw [normalPart_def, tensorA_eq_one_sub_outer hnc, sub_sub_cancel]

/-- Orthogonality `⟪X^∥, Y^⊥⟫ = 0` at a regular point. -/
theorem frobenius_inner_tangentialPart_normalPart {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪tangentialPart (tensorA y₀ x) X, normalPart (tensorA y₀ x) Y⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    tangentialPart_def, normalPart_def, Matrix.transpose_mul, (tensorA_isSymm hnc).eq]
  have hidem : tensorA y₀ x * (1 - tensorA y₀ x) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, tensorA_sq hnc, sub_self]
  calc (Xᵀ * tensorA y₀ x * ((1 - tensorA y₀ x) * Y)).trace
      = (Xᵀ * ((tensorA y₀ x * (1 - tensorA y₀ x)) * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = 0 := by simp [hidem]

/-- Orthogonal Frobenius Pythagoras identity `‖X‖² = ‖X^∥‖² + ‖X^⊥‖²`. -/
theorem frobenius_norm_sq_tangentialPart_add_normalPart {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖X‖ ^ 2 =
      ‖tangentialPart (tensorA y₀ x) X‖ ^ 2 + ‖normalPart (tensorA y₀ x) X‖ ^ 2 := by
  conv_lhs => rw [← tangentialPart_add_normalPart (tensorA y₀ x) X]
  rw [norm_add_sq_real, frobenius_inner_tangentialPart_normalPart hnc X X]; ring

/-- Footnote 2 identity: at a regular point (`normalCross y₀ x ≠ 0`),
`‖X^⊥‖² = ‖Xᵀ n₀‖²`. -/
theorem frobenius_norm_sq_normalPart {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖normalPart (tensorA y₀ x) X‖ ^ 2 = ∑ i : Fin 3, (Xᵀ *ᵥ unitNormalVec y₀ x) i ^ 2 := by
  rw [normalPart_tensorA_eq hnc, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have hnorm : ∑ k : Fin 3, unitNormalVec y₀ x k ^ 2 = 1 := by
    simpa only [dotProduct, sq] using dotProduct_unitNormalVec_self hnc
  have hentry : ∀ i j : Fin 3,
      (Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) * X) i j =
        unitNormalVec y₀ x i * (Xᵀ *ᵥ unitNormalVec y₀ x) j := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  calc ∑ i : Fin 3, ∑ j : Fin 3,
        (Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) * X) i j *
          (Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) * X) i j
      = (∑ i : Fin 3, unitNormalVec y₀ x i ^ 2) *
          ∑ j : Fin 3, (Xᵀ *ᵥ unitNormalVec y₀ x) j ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hentry i j]; ring
    _ = ∑ j : Fin 3, (Xᵀ *ᵥ unitNormalVec y₀ x) j ^ 2 := by rw [hnorm, one_mul]

end TangentialNormalSplitting

/-! ### 2. Engineering vs. Lamé Stiffness Identities and Line 1159–1161 Errata -/

section StiffnessModuli

/-- Stretching (in-plane) stiffness `C = E h / (1 - ν²)` of a shell of thickness `h`. -/
noncomputable def stretchingStiffness (E ν h : ℝ) : ℝ := E * h / (1 - ν ^ 2)

theorem stretchingStiffness_def (E ν h : ℝ) :
    stretchingStiffness E ν h = E * h / (1 - ν ^ 2) := by rfl

/-- Bending stiffness `D = E h³ / (12 (1 - ν²))` of a shell of thickness `h`. -/
noncomputable def bendingStiffness (E ν h : ℝ) : ℝ := E * h ^ 3 / (12 * (1 - ν ^ 2))

theorem bendingStiffness_def (E ν h : ℝ) :
    bendingStiffness E ν h = E * h ^ 3 / (12 * (1 - ν ^ 2)) := by rfl

private lemma one_sub_poissonRatio_sq {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    1 - poissonRatio μ lam ^ 2 =
      (lam + 2 * μ) * (3 * lam + 2 * μ) / (4 * (lam + μ) ^ 2) := by
  have h1 : lam + μ ≠ 0 := by linarith
  rw [poissonRatio_def]; field_simp [h1]; ring

/-- True Lamé expression for the stretching stiffness `C = 4 μ (λ + μ) / (λ + 2 μ) * h`. -/
theorem stretchingStiffness_eq {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) (h : ℝ) :
    stretchingStiffness (youngModulus μ lam) (poissonRatio μ lam) h =
      4 * μ * (lam + μ) / (lam + 2 * μ) * h := by
  have h1 : lam + μ ≠ 0 := by linarith
  have h2 : lam + 2 * μ ≠ 0 := by linarith
  have h3 : 3 * lam + 2 * μ ≠ 0 := by linarith
  have h1ν : 1 - poissonRatio μ lam ^ 2 ≠ 0 := by
    rw [one_sub_poissonRatio_sq hμ hlm]
    exact div_ne_zero (mul_ne_zero h2 h3) (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
  rw [stretchingStiffness_def, youngModulus_def]
  apply mul_left_cancel₀ (mul_ne_zero h1ν h2)
  have he1 : ((1 - poissonRatio μ lam ^ 2) * (lam + 2 * μ)) *
      ((μ * (3 * lam + 2 * μ) / (lam + μ) * h) / (1 - poissonRatio μ lam ^ 2)) =
      (lam + 2 * μ) * (μ * (3 * lam + 2 * μ) * h / (lam + μ)) := by
    calc ((1 - poissonRatio μ lam ^ 2) * (lam + 2 * μ)) *
          ((μ * (3 * lam + 2 * μ) / (lam + μ) * h) / (1 - poissonRatio μ lam ^ 2))
        = (lam + 2 * μ) * ((1 - poissonRatio μ lam ^ 2) *
            ((μ * (3 * lam + 2 * μ) / (lam + μ) * h) / (1 - poissonRatio μ lam ^ 2))) := by ring
      _ = (lam + 2 * μ) * (μ * (3 * lam + 2 * μ) / (lam + μ) * h) := by
          rw [mul_div_cancel₀ _ h1ν]
      _ = (lam + 2 * μ) * (μ * (3 * lam + 2 * μ) * h / (lam + μ)) := by ring
  have h2d : (lam + 2 * μ) * (4 * μ * (lam + μ) / (lam + 2 * μ) * h) =
      4 * μ * (lam + μ) * h := by
    calc (lam + 2 * μ) * (4 * μ * (lam + μ) / (lam + 2 * μ) * h)
        = ((lam + 2 * μ) * (4 * μ * (lam + μ) / (lam + 2 * μ))) * h := by ring
      _ = (4 * μ * (lam + μ)) * h := by rw [mul_div_cancel₀ _ h2]
      _ = 4 * μ * (lam + μ) * h := by ring
  rw [he1, mul_assoc (1 - poissonRatio μ lam ^ 2) (lam + 2 * μ), h2d,
    one_sub_poissonRatio_sq hμ hlm]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 h1))
  field_simp [h1, h2]

/-- True Lamé expression for `C * ν = 2 μ λ / (λ + 2 μ) * h` (correcting line 1159). -/
theorem stretchingStiffness_mul_poissonRatio {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (h : ℝ) :
    stretchingStiffness (youngModulus μ lam) (poissonRatio μ lam) h * poissonRatio μ lam =
      2 * μ * lam / (lam + 2 * μ) * h := by
  have h1 : lam + μ ≠ 0 := by linarith
  have h2 : lam + 2 * μ ≠ 0 := by linarith
  rw [stretchingStiffness_eq hμ hlm, poissonRatio_def]
  apply mul_left_cancel₀ (mul_ne_zero h2 (mul_ne_zero two_ne_zero h1))
  field_simp [h1, h2]; ring

/-- Lamé expression for `C * (1 - ν) = 2 μ h`. -/
theorem stretchingStiffness_mul_one_sub_poissonRatio {μ lam : ℝ} (hμ : 0 < μ)
    (hlm : 0 < 2 * lam + μ) (h : ℝ) :
    stretchingStiffness (youngModulus μ lam) (poissonRatio μ lam) h *
        (1 - poissonRatio μ lam) = 2 * μ * h := by
  have h1 : lam + μ ≠ 0 := by linarith
  have h2 : lam + 2 * μ ≠ 0 := by linarith
  rw [stretchingStiffness_eq hμ hlm, poissonRatio_def]
  apply mul_left_cancel₀ (mul_ne_zero h2 (mul_ne_zero two_ne_zero h1))
  field_simp [h1, h2]; ring

private lemma bendingStiffness_eq_stretchingStiffness (E ν h : ℝ) :
    bendingStiffness E ν h = stretchingStiffness E ν (h ^ 3 / 12) := by
  rw [bendingStiffness_def, stretchingStiffness_def, mul_div_assoc', div_div, mul_comm 12]

/-- True Lamé expression for `D = 4 μ (λ + μ) / (λ + 2 μ) * (h³ / 12)`. -/
theorem bendingStiffness_eq {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) (h : ℝ) :
    bendingStiffness (youngModulus μ lam) (poissonRatio μ lam) h =
      4 * μ * (lam + μ) / (lam + 2 * μ) * (h ^ 3 / 12) := by
  rw [bendingStiffness_eq_stretchingStiffness, stretchingStiffness_eq hμ hlm]

/-- True Lamé expression for `D * ν = 2 μ λ / (λ + 2 μ) * (h³ / 12)` (correcting line 1160). -/
theorem bendingStiffness_mul_poissonRatio {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (h : ℝ) :
    bendingStiffness (youngModulus μ lam) (poissonRatio μ lam) h * poissonRatio μ lam =
      2 * μ * lam / (lam + 2 * μ) * (h ^ 3 / 12) := by
  rw [bendingStiffness_eq_stretchingStiffness, stretchingStiffness_mul_poissonRatio hμ hlm]

/-- Lamé expression for `D * (1 - ν) = μ * (h³ / 6)`. -/
theorem bendingStiffness_mul_one_sub_poissonRatio {μ lam : ℝ} (hμ : 0 < μ)
    (hlm : 0 < 2 * lam + μ) (h : ℝ) :
    bendingStiffness (youngModulus μ lam) (poissonRatio μ lam) h *
        (1 - poissonRatio μ lam) = μ * (h ^ 3 / 6) := by
  rw [bendingStiffness_eq_stretchingStiffness, stretchingStiffness_mul_one_sub_poissonRatio hμ hlm]
  ring

/-- Disproof of `C * ν = 4 μ (λ + μ) / (λ + 2 μ) * h` (lines 1159–1161): it fails for every
`(μ, lam, h)` with `0 < μ`, `0 < 2 * lam + μ`, `0 < h` (true difference `2 * μ * h > 0`). -/
theorem erratum_pietraszkiewicz_C_nu {μ lam h : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (hh : 0 < h) :
    stretchingStiffness (youngModulus μ lam) (poissonRatio μ lam) h * poissonRatio μ lam ≠
      4 * μ * (lam + μ) / (lam + 2 * μ) * h := by
  rw [stretchingStiffness_mul_poissonRatio hμ hlm]
  have hden : lam + 2 * μ ≠ 0 := by linarith
  have hdiff : 4 * μ * (lam + μ) / (lam + 2 * μ) * h -
      2 * μ * lam / (lam + 2 * μ) * h = 2 * μ * h := by
    apply mul_left_cancel₀ hden; field_simp [hden]; ring
  have hpos : 0 < 2 * μ * h := by positivity
  linarith only [hdiff, hpos]

/-- Disproof of `D * ν = 4 μ (λ + μ) / (λ + 2 μ) * (h³ / 12)` (lines 1159–1161): it fails for
every `(μ, lam, h)` with `0 < μ`, `0 < 2 * lam + μ`, `0 < h` (true difference `μ * h³ / 6 > 0`). -/
theorem erratum_pietraszkiewicz_D_nu {μ lam h : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ)
    (hh : 0 < h) :
    bendingStiffness (youngModulus μ lam) (poissonRatio μ lam) h * poissonRatio μ lam ≠
      4 * μ * (lam + μ) / (lam + 2 * μ) * (h ^ 3 / 12) := by
  rw [bendingStiffness_mul_poissonRatio hμ hlm]
  have hden : lam + 2 * μ ≠ 0 := by linarith
  have hdiff : 4 * μ * (lam + μ) / (lam + 2 * μ) * (h ^ 3 / 12) -
      2 * μ * lam / (lam + 2 * μ) * (h ^ 3 / 12) = μ * h ^ 3 / 6 := by
    apply mul_left_cancel₀ hden; field_simp [hden]; ring
  have hpos : 0 < μ * h ^ 3 / 6 := by positivity
  linarith only [hdiff, hpos]

end StiffnessModuli

/-! ### 3. 6-Parameter Energies (`\eqref{56}`, `\eqref{58}`) and Remark 5.1 (i)–(v) -/

section EnergyComparison

/-- 6-parameter Pietraszkiewicz–Chróścielewski quadratic shell energy density `W_{\rm P}`
(`\eqref{56}`). -/
noncomputable def energyPietraszkiewicz (C D ν αs αt : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n₀ : Fin 3 → ℝ) (E Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let Epar := tangentialPart A E; let Kpar := tangentialPart A Kmat
  (1 / 2 : ℝ) *
    (C * (ν * Epar.trace ^ 2 + (1 - ν) * (Eparᵀ * Epar).trace) +
      αs * C * (1 - ν) * ∑ i : Fin 3, (Eᵀ *ᵥ n₀) i ^ 2 +
      D * (ν * Kpar.trace ^ 2 + (1 - ν) * (Kparᵀ * Kpar).trace) +
      αt * D * (1 - ν) * ∑ i : Fin 3, (Kmatᵀ *ᵥ n₀) i ^ 2)

theorem energyPietraszkiewicz_def (C D ν αs αt : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n₀ : Fin 3 → ℝ) (E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    energyPietraszkiewicz C D ν αs αt A n₀ E Kmat =
      let Epar := tangentialPart A E; let Kpar := tangentialPart A Kmat
      (1 / 2 : ℝ) *
        (C * (ν * Epar.trace ^ 2 + (1 - ν) * (Eparᵀ * Epar).trace) +
          αs * C * (1 - ν) * ∑ i : Fin 3, (Eᵀ *ᵥ n₀) i ^ 2 +
          D * (ν * Kpar.trace ^ 2 + (1 - ν) * (Kparᵀ * Kpar).trace) +
          αt * D * (1 - ν) * ∑ i : Fin 3, (Kmatᵀ *ᵥ n₀) i ^ 2) := by rfl

/-- General 8-parameter Eremeyev–Pietraszkiewicz quadratic shell energy density `W_{\rm EP}`
(`\eqref{58}`). -/
noncomputable def energyEP (α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n₀ : Fin 3 → ℝ) (E Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let Epar := tangentialPart A E; let Kpar := tangentialPart A Kmat
  (1 / 2 : ℝ) *
    (α₁ * Epar.trace ^ 2 + α₂ * (Epar * Epar).trace +
      α₃ * (Eparᵀ * Epar).trace + α₄ * ∑ i : Fin 3, (Eᵀ *ᵥ n₀) i ^ 2 +
      β₁ * Kpar.trace ^ 2 + β₂ * (Kpar * Kpar).trace +
      β₃ * (Kparᵀ * Kpar).trace + β₄ * ∑ i : Fin 3, (Kmatᵀ *ᵥ n₀) i ^ 2)

theorem energyEP_def (α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n₀ : Fin 3 → ℝ) (E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    energyEP α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ A n₀ E Kmat =
      let Epar := tangentialPart A E; let Kpar := tangentialPart A Kmat
      (1 / 2 : ℝ) *
        (α₁ * Epar.trace ^ 2 + α₂ * (Epar * Epar).trace +
          α₃ * (Eparᵀ * Epar).trace + α₄ * ∑ i : Fin 3, (Eᵀ *ᵥ n₀) i ^ 2 +
          β₁ * Kpar.trace ^ 2 + β₂ * (Kpar * Kpar).trace +
          β₃ * (Kparᵀ * Kpar).trace + β₄ * ∑ i : Fin 3, (Kmatᵀ *ᵥ n₀) i ^ 2) := by rfl

/-- `W_{\rm P}` (`\eqref{56}`) is a specialization of `W_{\rm EP}` (`\eqref{58}`). -/
theorem energyPietraszkiewicz_eq_energyEP (C D ν αs αt : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n₀ : Fin 3 → ℝ) (E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    energyPietraszkiewicz C D ν αs αt A n₀ E Kmat =
      energyEP (C * ν) 0 (C * (1 - ν)) (αs * C * (1 - ν))
        (D * ν) 0 (D * (1 - ν)) (αt * D * (1 - ν)) A n₀ E Kmat := by
  rw [energyPietraszkiewicz_def, energyEP_def]; ring

private lemma trace_transpose_mul_self_eq_norm_sq {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    (Xᵀ * X).trace = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_sym_skew_trace {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    2 * ‖Matrix.infinitesimalStrain X‖ ^ 2 = (Xᵀ * X).trace + (X * X).trace ∧
      2 * ‖Matrix.infinitesimalRotation X‖ ^ 2 = (Xᵀ * X).trace - (X * X).trace := by
  have htrT : (Xᵀ * Xᵀ).trace = (X * X).trace := by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose]
  have htrC : (X * Xᵀ).trace = (Xᵀ * X).trace := by rw [Matrix.trace_mul_comm]
  have hsym : 2 * ‖Matrix.infinitesimalStrain X‖ ^ 2 = (Xᵀ * X).trace + (X * X).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_infinitesimalStrain X).eq,
      Matrix.infinitesimalStrain_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htrT, htrC]; ring
  have hskew : 2 * ‖Matrix.infinitesimalRotation X‖ ^ 2 = (Xᵀ * X).trace - (X * X).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_infinitesimalRotation,
      Matrix.infinitesimalRotation_def, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, htrT, htrC]; ring
  exact ⟨hsym, hskew⟩

private lemma trace_tangential_of_mul_tensorA {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hXA : X * tensorA y₀ x = X) :
    let Xpar := tangentialPart (tensorA y₀ x) X
    X.trace = Xpar.trace ∧ (X * X).trace = (Xpar * Xpar).trace ∧
      (Xᵀ * X).trace = (Xparᵀ * Xpar).trace + ∑ i : Fin 3, (Xᵀ *ᵥ unitNormalVec y₀ x) i ^ 2 := by
  intro Xpar
  refine ⟨by dsimp only [Xpar]; rw [tangentialPart_def, Matrix.trace_mul_comm, hXA], ?_, ?_⟩
  · calc (X * X).trace = (X * (X * tensorA y₀ x)).trace := by rw [hXA]
      _ = ((tensorA y₀ x * X) * X).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (tensorA y₀ x * (X * tensorA y₀ x * X)).trace := by rw [hXA, Matrix.mul_assoc]
      _ = (Xpar * Xpar).trace := by simp only [Xpar, tangentialPart_def, Matrix.mul_assoc]
  · rw [trace_transpose_mul_self_eq_norm_sq, trace_transpose_mul_self_eq_norm_sq,
      frobenius_norm_sq_tangentialPart_add_normalPart hnc X, frobenius_norm_sq_normalPart hnc X]

/-- Expresses `2 * shellEnergy μ lam μc E` in tangential/normal 6-parameter form (`\eqref{58}`)
whenever `E * A_{y₀} = E`. -/
theorem two_mul_shellEnergy_eq_tangential {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (μ lam μc : ℝ)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hEA : E * tensorA y₀ x = E) :
    let Epar := tangentialPart (tensorA y₀ x) E
    2 * shellEnergy μ lam μc E =
      (2 * lam * μ / (lam + 2 * μ)) * Epar.trace ^ 2 +
        (μ - μc) * (Epar * Epar).trace + (μ + μc) * (Eparᵀ * Epar).trace +
        (μ + μc) * ∑ i : Fin 3, (Eᵀ *ᵥ unitNormalVec y₀ x) i ^ 2 := by
  intro Epar
  obtain ⟨htr, htr2, hnorm⟩ := trace_tangential_of_mul_tensorA hnc hEA
  obtain ⟨hsym, hskew⟩ := frobenius_norm_sq_sym_skew_trace E
  rw [shellEnergy_def]
  calc 2 * (μ * ‖Matrix.infinitesimalStrain E‖ ^ 2 + μc * ‖Matrix.infinitesimalRotation E‖ ^ 2 +
        lam * μ / (lam + 2 * μ) * E.trace ^ 2)
      = μ * (2 * ‖Matrix.infinitesimalStrain E‖ ^ 2) +
          μc * (2 * ‖Matrix.infinitesimalRotation E‖ ^ 2) +
          (2 * lam * μ / (lam + 2 * μ)) * E.trace ^ 2 := by ring
    _ = _ := by rw [hsym, hskew, htr, htr2, hnorm]; ring

/-- Expresses `2 * curvEnergy μ Lc b₁ b₂ b₃ Kmat` in tangential/normal 6-parameter form
(`\eqref{58}`) whenever `Kmat * A_{y₀} = Kmat`, showing the exact `2 * (3 * b₃ - b₁) / 3`
coefficient of `(tr K^∥)²` (correcting `(12 * b₃ - b₁) / 3` on line 1179). -/
theorem two_mul_curvEnergy_eq_tangential {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (μ Lc b₁ b₂ b₃ : ℝ)
    {Kmat : Matrix (Fin 3) (Fin 3) ℝ} (hKA : Kmat * tensorA y₀ x = Kmat) :
    let Kpar := tangentialPart (tensorA y₀ x) Kmat
    2 * curvEnergy μ Lc b₁ b₂ b₃ Kmat =
      μ * Lc ^ 2 * (2 * ((3 * b₃ - b₁) / 3) * Kpar.trace ^ 2 +
        (b₁ - b₂) * (Kpar * Kpar).trace + (b₁ + b₂) * (Kparᵀ * Kpar).trace +
        (b₁ + b₂) * ∑ i : Fin 3, (Kmatᵀ *ᵥ unitNormalVec y₀ x) i ^ 2) := by
  intro Kpar
  obtain ⟨htr, htr2, hnorm⟩ := trace_tangential_of_mul_tensorA hnc hKA
  obtain ⟨hsym, hskew⟩ := frobenius_norm_sq_sym_skew_trace Kmat
  have hdev : ‖Elasticity.deviatoric (Matrix.infinitesimalStrain Kmat)‖ ^ 2 =
      ‖Matrix.infinitesimalStrain Kmat‖ ^ 2 - (1 / 3 : ℝ) * Kmat.trace ^ 2 := by
    have hp := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric
      (Matrix.infinitesimalStrain Kmat)
    rw [Matrix.trace_infinitesimalStrain] at hp; norm_num [Fintype.card_fin] at hp
    linarith only [hp]
  have hcomb : 2 * (b₁ * ‖Elasticity.deviatoric (Matrix.infinitesimalStrain Kmat)‖ ^ 2 +
      b₂ * ‖Matrix.infinitesimalRotation Kmat‖ ^ 2 + b₃ * Kmat.trace ^ 2) =
      2 * ((3 * b₃ - b₁) / 3) * Kmat.trace ^ 2 + (b₁ - b₂) * (Kmat * Kmat).trace +
        (b₁ + b₂) * (Kmatᵀ * Kmat).trace := by
    have ha := congrArg (b₁ * ·) hsym; have hb := congrArg (b₂ * ·) hskew
    rw [hdev]; linarith only [ha, hb]
  rw [curvEnergy_def, mul_left_comm, hcomb, htr, htr2, hnorm]; ring

/-- Remark 5.1 (i) with the corrected `β₁ = 2 * (h - K * h³ / 12) * μ * Lc² * ((3 * b₃ - b₁) / 3)`:
for any `E, Kmat` satisfying `E * A_{y₀} = E` and `Kmat * A_{y₀} = Kmat` at a regular point, the
$O(h)$-leading part `(h + K h³/12) W_shell(E) + (h - K h³/12) W_curv(Kmat)` equals `W_{\rm EP}`
with the explicit constitutive coefficients. -/
theorem shellMembEnergy_add_curvEnergy_eq_energyEP {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (μ lam μc Lc b₁ b₂ b₃ h K : ℝ)
    {E Kmat : Matrix (Fin 3) (Fin 3) ℝ}
    (hEA : E * tensorA y₀ x = E) (hKA : Kmat * tensorA y₀ x = Kmat) :
    let α₁ := (h + K * h ^ 3 / 12) * (2 * μ * lam / (2 * μ + lam))
    let α₂ := (h + K * h ^ 3 / 12) * (μ - μc); let α₃ := (h + K * h ^ 3 / 12) * (μ + μc)
    let α₄ := (h + K * h ^ 3 / 12) * (μ + μc)
    let β₁ := 2 * (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * ((3 * b₃ - b₁) / 3)
    let β₂ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ - b₂)
    let β₃ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    let β₄ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    shellMembEnergy μ lam μc h K E + (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat =
      energyEP α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat := by
  intro α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄
  have hE := two_mul_shellEnergy_eq_tangential hnc μ lam μc hEA
  have hK := two_mul_curvEnergy_eq_tangential hnc μ Lc b₁ b₂ b₃ hKA
  rw [shellMembEnergy_def, energyEP_def]
  have hdiv : 2 * lam * μ / (lam + 2 * μ) = 2 * μ * lam / (2 * μ + lam) := by ring
  rw [hdiv] at hE; dsimp only at hE hK ⊢
  calc (h + K * h ^ 3 / 12) * shellEnergy μ lam μc E +
        (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat
      = (1 / 2 : ℝ) * ((h + K * h ^ 3 / 12) * (2 * shellEnergy μ lam μc E) +
          (h - K * h ^ 3 / 12) * (2 * curvEnergy μ Lc b₁ b₂ b₃ Kmat)) := by ring
    _ = _ := by rw [hE, hK]; ring

/-- Specialization of `shellMembEnergy_add_curvEnergy_eq_energyEP` directly to the linearized shell
strain and curvature measures `linStrainMat` and `linCurvMat`. -/
theorem shellMembEnergy_add_curvEnergy_lin_eq_energyEP {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    let K := gaussCurv y₀ x
    let α₁ := (h + K * h ^ 3 / 12) * (2 * μ * lam / (2 * μ + lam))
    let α₂ := (h + K * h ^ 3 / 12) * (μ - μc); let α₃ := (h + K * h ^ 3 / 12) * (μ + μc)
    let α₄ := (h + K * h ^ 3 / 12) * (μ + μc)
    let β₁ := 2 * (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * ((3 * b₃ - b₁) / 3)
    let β₂ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ - b₂)
    let β₃ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    let β₄ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    let E := linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹ vGrad ϑ
    let Kmat := linCurvMat (gradTheta0 y₀ x)⁻¹ ϑGrad
    shellMembEnergy μ lam μc h K E + (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat =
      energyEP α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat :=
  shellMembEnergy_add_curvEnergy_eq_energyEP hnc μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x)
    (linStrainMat_mul_tensorA hnc (gradSurfaceMat y₀ x) vGrad ϑ)
    (linCurvMat_mul_tensorA hnc ϑGrad)

/-- Remark 5.1 (ii): the in-plane rotational (drill) couple modulus satisfies
`\mu_{\rm c}^{\mathrm{drill}} = \alpha_3 - \alpha_2 =
2 (h + {\rm K} \frac{h^3}{12}) \mu_{\rm c}`. -/
theorem drillCoupleModulus_eq (h K μ μc : ℝ) :
    (h + K * h ^ 3 / 12) * (μ + μc) - (h + K * h ^ 3 / 12) * (μ - μc) =
      2 * (h + K * h ^ 3 / 12) * μc := by ring

/-- Counterexample to `β₁` stated in Remark 5.1 (i) (line 1179): on `flatPlaneParam` with `E = 0`
and `Kmat = liftFlat 1` (realized by `ϑGrad = gradSurfaceMat flatPlaneParam 0`), the paper's `β₁`
makes `W_{\rm EP}` exceed `(h - K * h³ / 12) * curvEnergy` by `12 * h * μ * Lc² * b₃ > 0`. -/
theorem erratum_remark_5_1_beta1 {μ lam μc Lc b₁ b₂ b₃ h : ℝ}
    (hμ : 0 < μ) (hLc : 0 < Lc) (hb₃ : 0 < b₃) (hh : 0 < h) :
    let y₀ := ParametricSurface.flatPlaneParam; let x : ℝ² := 0
    let K := gaussCurv y₀ x; let E : Matrix (Fin 3) (Fin 3) ℝ := 0
    let Kmat := linCurvMat (gradTheta0 y₀ x)⁻¹ (gradSurfaceMat y₀ x)
    let α₁ := (h + K * h ^ 3 / 12) * (2 * μ * lam / (2 * μ + lam))
    let α₂ := (h + K * h ^ 3 / 12) * (μ - μc); let α₃ := (h + K * h ^ 3 / 12) * (μ + μc)
    let α₄ := (h + K * h ^ 3 / 12) * (μ + μc)
    let β₁Paper := 2 * (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * ((12 * b₃ - b₁) / 3)
    let β₂ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ - b₂)
    let β₃ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    let β₄ := (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * (b₁ + b₂)
    Kmat = liftFlat 1 ∧
      energyEP α₁ α₂ α₃ α₄ β₁Paper β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat -
        (shellMembEnergy μ lam μc h K E + (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat) =
        12 * h * μ * Lc ^ 2 * b₃ ∧
      shellMembEnergy μ lam μc h K E + (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat <
        energyEP α₁ α₂ α₃ α₄ β₁Paper β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat := by
  intro y₀ x K E Kmat α₁ α₂ α₃ α₄ β₁Paper β₂ β₃ β₄
  have hKmat : Kmat = liftFlat 1 := by
    rw [show Kmat = linCurvMat (gradTheta0 y₀ x)⁻¹ (gradSurfaceMat y₀ x) from rfl,
      linCurvMat_flatPlaneParam, linCurvPlate_def, gradSurfaceMat_flatPlaneParam,
      ← liftFlat_one_eq_appendZero_flatGrad]
  have heq := shellMembEnergy_add_curvEnergy_eq_energyEP (normalCross_flatPlaneParam_ne_zero x)
    μ lam μc Lc b₁ b₂ b₃ h (gaussCurv ParametricSurface.flatPlaneParam 0)
    (Matrix.zero_mul (tensorA ParametricSurface.flatPlaneParam 0))
    (linCurvMat_mul_tensorA (normalCross_flatPlaneParam_ne_zero 0)
      (gradSurfaceMat ParametricSurface.flatPlaneParam 0))
  have hKpar_tr : (tangentialPart (tensorA y₀ x) Kmat).trace = 2 := by
    rw [hKmat, tangentialPart_def, tensorA_flatPlaneParam, liftFlat_mul_liftFlat, Matrix.one_mul,
      trace_liftFlat, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hdiff : energyEP α₁ α₂ α₃ α₄ β₁Paper β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat -
      (shellMembEnergy μ lam μc h K E + (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat) =
      12 * h * μ * Lc ^ 2 * b₃ := by
    have hsm : shellMembEnergy μ lam μc h K E +
        (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat =
        energyEP α₁ α₂ α₃ α₄ (2 * (h - K * h ^ 3 / 12) * μ * Lc ^ 2 * ((3 * b₃ - b₁) / 3))
          β₂ β₃ β₄ (tensorA y₀ x) (unitNormalVec y₀ x) E Kmat := heq
    rw [hsm, energyEP_def, energyEP_def]; dsimp only
    rw [show K = 0 from gaussCurv_flatPlaneParam x, hKpar_tr]
    dsimp only [β₁Paper, K]; rw [gaussCurv_flatPlaneParam]; ring
  have hpos : 0 < 12 * h * μ * Lc ^ 2 * b₃ := by positivity
  exact ⟨hKmat, hdiff, by linarith only [hdiff, hpos]⟩

/-- Cayley–Hamilton identity `B_{y₀}^2 = 2 H B_{y₀} - K A_{y₀}` (Remark 5.1 (v)). -/
theorem tensorB_sq_eq_two_meanCurv_sub_gaussCurv {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x ^ 2 = (2 * meanCurv y₀ x) • tensorB y₀ x - gaussCurv y₀ x • tensorA y₀ x := by
  rw [sq, ← sub_eq_zero]
  have h := tensorB_sq_sub_two_meanCurv_add_gaussCurv_eq_zero hy0 hnc
  rw [← h]; abel

/-- Remark 5.1 (v): Cayley–Hamilton expansion of `W_{\rm curv}(\mathcal{K}_{e,s}^{\rm lin}
B_{y_0}^2)` showing explicit dependence on both mean curvature `H` and Gauss curvature `K`
whenever `Kmat * A_{y₀} = Kmat`. -/
theorem curvEnergy_mul_tensorB_sq_eq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (μ Lc b₁ b₂ b₃ : ℝ) {Kmat : Matrix (Fin 3) (Fin 3) ℝ}
    (hKA : Kmat * tensorA y₀ x = Kmat) :
    let H := meanCurv y₀ x; let K := gaussCurv y₀ x; let B := tensorB y₀ x
    curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B ^ 2) =
      4 * H ^ 2 * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B) -
        4 * H * K * curvEnergyBilin μ Lc b₁ b₂ b₃ (Kmat * B) Kmat +
        K ^ 2 * curvEnergy μ Lc b₁ b₂ b₃ Kmat := by
  intro H K B
  have hmat : Kmat * B ^ 2 = (2 * H) • (Kmat * B) + (-K) • Kmat := by
    rw [show B ^ 2 = tensorB y₀ x ^ 2 from rfl, tensorB_sq_eq_two_meanCurv_sub_gaussCurv hy0 hnc,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hKA, sub_eq_add_neg, ← neg_smul]
  rw [hmat, ← curvEnergyBilin_self μ Lc b₁ b₂ b₃ ((2 * H) • (Kmat * B) + (-K) • Kmat),
    curvEnergyBilin_add_left, curvEnergyBilin_add_right, curvEnergyBilin_add_right,
    curvEnergyBilin_smul_left, curvEnergyBilin_smul_right, curvEnergyBilin_smul_left,
    curvEnergyBilin_smul_right, curvEnergyBilin_smul_left, curvEnergyBilin_smul_right,
    curvEnergyBilin_smul_left, curvEnergyBilin_smul_right,
    curvEnergyBilin_symm μ Lc b₁ b₂ b₃ Kmat (Kmat * B), curvEnergyBilin_self, curvEnergyBilin_self]
  ring

/-- Remark 5.1 (v): Cayley–Hamilton expansion of `W_{\rm mp}((E B_{y_0} + C_{y_0} Kmat) B_{y_0})`
showing explicit mean-curvature `H` and Gauss-curvature `K` dependence when `E * A_{y₀} = E`. -/
theorem mpEnergy_strain_bend_mul_tensorB_eq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (μ lam μc : ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ} (Kmat : Matrix (Fin 3) (Fin 3) ℝ)
    (hEA : E * tensorA y₀ x = E) :
    let H := meanCurv y₀ x; let K := gaussCurv y₀ x
    let B := tensorB y₀ x; let C := tensorC y₀ x
    mpEnergy μ lam μc ((E * B + C * Kmat) * B) =
      4 * H ^ 2 * mpEnergy μ lam μc (E * B) +
        4 * H * (mpEnergyBilin μ lam μc (E * B) (C * Kmat * B) -
          K * mpEnergyBilin μ lam μc (E * B) E) +
        mpEnergy μ lam μc (C * Kmat * B) -
        2 * K * mpEnergyBilin μ lam μc (C * Kmat * B) E +
        K ^ 2 * mpEnergy μ lam μc E := by
  intro H K B C
  have hmat : (E * B + C * Kmat) * B = (2 * H) • (E * B) + (C * Kmat * B + (-K) • E) := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← sq,
      tensorB_sq_eq_two_meanCurv_sub_gaussCurv hy0 hnc, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, hEA, sub_eq_add_neg, ← neg_smul]; abel
  rw [hmat, ← mpEnergyBilin_self μ lam μc ((2 * H) • (E * B) + (C * Kmat * B + (-K) • E)),
    mpEnergyBilin_add_left, mpEnergyBilin_add_right, mpEnergyBilin_add_right,
    mpEnergyBilin_add_left, mpEnergyBilin_add_right, mpEnergyBilin_add_right,
    mpEnergyBilin_add_right, mpEnergyBilin_add_right,
    mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_symm μ lam μc (C * Kmat * B) (E * B),
    mpEnergyBilin_symm μ lam μc E (E * B), mpEnergyBilin_symm μ lam μc E (C * Kmat * B),
    mpEnergyBilin_self, mpEnergyBilin_self, mpEnergyBilin_self, mpEnergy_smul]
  ring

/-- Remark 5.1 (v): Cayley–Hamilton expansion of `\mathcal{W}_{\rm shell}(E, (E B_{y_0} +
C_{y_0} Kmat) B_{y_0})` when `E * A_{y₀} = E`. -/
theorem shellEnergyBilin_strain_mul_tensorB_eq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (μ lam μc : ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ} (Kmat : Matrix (Fin 3) (Fin 3) ℝ)
    (hEA : E * tensorA y₀ x = E) :
    let H := meanCurv y₀ x; let K := gaussCurv y₀ x
    let B := tensorB y₀ x; let C := tensorC y₀ x
    shellEnergyBilin μ lam μc E ((E * B + C * Kmat) * B) =
      2 * H * shellEnergyBilin μ lam μc E (E * B) - K * shellEnergy μ lam μc E +
        shellEnergyBilin μ lam μc E (C * Kmat * B) := by
  intro H K B C
  have hmat : (E * B + C * Kmat) * B = (2 * H) • (E * B) + (-K) • E + C * Kmat * B := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← sq,
      tensorB_sq_eq_two_meanCurv_sub_gaussCurv hy0 hnc, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, hEA, sub_eq_add_neg, ← neg_smul]
  rw [hmat, shellEnergyBilin_add_right, shellEnergyBilin_add_right, shellEnergyBilin_smul_right,
    shellEnergyBilin_smul_right, shellEnergyBilin_self]; ring

/-- Non-flat curved-shell witness for Remark 5.1 (v) on `ParametricSurface.parabolicCylinderParam`
at `0`: even though `gaussCurv = 0`, `meanCurv = 1 / 2 ≠ 0` drives a strictly positive `4 H²`
contribution `W_{\rm curv}(Kmat * B²)` from Cayley–Hamilton. -/
theorem remark_5_1_v_parabolicCylinder_witness {μ Lc b₁ b₂ b₃ : ℝ}
    (hμ : 0 < μ) (hLc : 0 < Lc) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    let y₀ := ParametricSurface.parabolicCylinderParam; let x : ℝ² := 0
    let Kmat := linCurvMat (gradTheta0 y₀ x)⁻¹ (Matrix.of ![![1, 0], ![0, 0], ![0, 0]])
    gaussCurv y₀ x = 0 ∧ meanCurv y₀ x = 1 / 2 ∧
      curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x ^ 2) =
        4 * meanCurv y₀ x ^ 2 * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x) ∧
      0 < curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x ^ 2) := by
  intro y₀ x Kmat
  have hcd : ContDiffAt ℝ 2 y₀ x := ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hnc : ParametricSurface.normalCross y₀ x ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero x
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1; let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hy0_eq : y₀ = fun p ↦ P0 p • e0 + P1 p • e1 + ((1 / 2 : ℝ) * (P0 p * P0 p)) • e2 := by
    funext p; ext k; fin_cases k <;>
      simp [y₀, ParametricSurface.parabolicCylinderParam_def, P0, P1, e0, e1, e2, sq]
  have hfd (q : ℝ²) :
      fderiv ℝ y₀ q = P0.smulRight e0 + P1.smulRight e1 + (q 0 • P0).smulRight e2 := by
    have hq0 : HasFDerivAt (fun p ↦ (1 / 2 : ℝ) * (P0 p * P0 p)) (q 0 • P0) q := by
      convert ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul (1 / 2 : ℝ)
        using 1
      ext v; simp [P0]; ring
    rw [hy0_eq]; exact (((P0.hasFDerivAt (x := q)).smul_const e0).fun_add
      ((P1.hasFDerivAt (x := q)).smul_const e1)).fun_add (hq0.smul_const e2) |>.fderiv
  have htan (q : ℝ²) (α : Fin 2) :
      ParametricSurface.paramTangent y₀ q α = if α = 0 then e0 + q 0 • e2 else e1 := by
    rw [ParametricSurface.paramTangent_def, hfd]; fin_cases α <;> ext k <;> simp [P0, P1]
  have hsec (α β : Fin 2) : ParametricSurface.paramSecondDeriv y₀ x α β =
      if α = 0 ∧ β = 0 then e2 else 0 := by
    rw [ParametricSurface.paramSecondDeriv_def]
    fin_cases β <;> dsimp
    · have hfn : (fun r ↦ ParametricSurface.paramTangent y₀ r 0) = fun r ↦ e0 + P0 r • e2 := by
        funext r; simp [htan, P0]
      have hd : HasFDerivAt (fun r ↦ e0 + P0 r • e2) (P0.smulRight e2) x := by
        simpa using (hasFDerivAt_const e0 x).fun_add ((P0.hasFDerivAt (x := x)).smul_const e2)
      rw [hfn, hd.fderiv]; fin_cases α <;> simp [P0]
    · have hfn : (fun r ↦ ParametricSurface.paramTangent y₀ r 1) = fun _ ↦ e1 := by
        funext r; simp [htan]
      rw [hfn, fderiv_const_apply]; fin_cases α <;> rfl
  have hI : ParametricSurface.firstFundForm y₀ x = 1 := by
    rw [ParametricSurface.firstFundForm_parabolicCylinderParam]
    ext i j; fin_cases i <;> fin_cases j <;> simp [x]
  have hnc0 : ParametricSurface.normalCross y₀ x = e2 := by
    rw [ParametricSurface.normalCross_parabolicCylinderParam]
    ext k; fin_cases k <;> simp [x, e2]
  have hN0 : ParametricSurface.unitNormal y₀ x = e2 := by
    rw [ParametricSurface.unitNormal_def, hnc0, norm_euclideanSingle]; simp
  have hn0 : unitNormalVec y₀ x = Pi.single 2 1 := by
    rw [unitNormalVec_def, hN0]; ext k; fin_cases k <;> simp [e2]
  have hII : ParametricSurface.secondFundFormMat y₀ x = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; rw [ParametricSurface.secondFundFormMat_apply, hsec, hN0]
    fin_cases i <;> fin_cases j <;> simp [e2]
  have hW : weingartenMap y₀ x = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [weingartenMap_def, hI, matrix_inv_one, Matrix.one_mul, hII]
  have hK0 : gaussCurv y₀ x = 0 := by
    rw [gaussCurv_eq_det_weingartenMap, hW, Matrix.det_fin_two]; simp
  have hH0 : meanCurv y₀ x = 1 / 2 := by
    have htr := two_mul_meanCurv_eq_trace_weingartenMap y₀ x
    rw [hW, Matrix.trace_fin_two] at htr; simp at htr; linarith
  have hG0 : gradTheta0 y₀ x = 1 := by
    rw [gradTheta0_def, hn0]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [appendCol_apply, gradSurfaceMat_apply, htan, x, e0, e1]
  have hB : tensorB y₀ x = liftFlat (Matrix.of ![![1, 0], ![0, 0]]) := by
    rw [tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hcd hnc, hG0, hW, matrix_inv_one, Matrix.one_mul,
      Matrix.mul_one]
  have hKmat : Kmat = liftFlat (Matrix.of ![![1, 0], ![0, 0]]) := by
    rw [show Kmat = linCurvMat (gradTheta0 y₀ x)⁻¹ (Matrix.of ![![1, 0], ![0, 0], ![0, 0]])
        from rfl, linCurvMat_def, hG0, matrix_inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [appendZero_apply, liftFlat_apply]
  have hcurv : curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x ^ 2) =
      4 * meanCurv y₀ x ^ 2 * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x) := by
    have he := curvEnergy_mul_tensorB_sq_eq hcd hnc μ Lc b₁ b₂ b₃
      (linCurvMat_mul_tensorA hnc (Matrix.of ![![1, 0], ![0, 0], ![0, 0]]))
    dsimp only at he; rw [hK0] at he; simpa using he
  have hKB_ne : Kmat * tensorB y₀ x ≠ 0 := by
    rw [hKmat, hB, liftFlat_mul_liftFlat]; intro h0
    have h00 := congrFun (congrFun h0 0) 0; simp [liftFlat_apply] at h00
  have hKB_pos : 0 < curvEnergy μ Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x) := by
    have hb := (curvEnergy_bounds hμ.le Lc b₁ b₂ b₃ (Kmat * tensorB y₀ x)).1
    exact lt_of_lt_of_le (mul_pos (curvMinEig_pos hμ hLc hb₁ hb₂ hb₃)
      (sq_pos_of_pos (norm_pos_iff.mpr hKB_ne))) hb
  refine ⟨hK0, hH0, hcurv, ?_⟩; rw [hcurv, hH0]; positivity

end EnergyComparison

end Papers.arxiv_2208_04574

end
