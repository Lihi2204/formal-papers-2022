/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov,
   "Mean-field type discrete stochastic linear quadratic optimal control problems",
   arXiv:2210.01804 (v1), https://arxiv.org/abs/2210.01804. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01804.Setting

/-!
# Coupled Mean-Field Riccati Difference Equations and Completion of Squares

Backward Riccati difference equations, positive-definite control Hessians, Kalman–Riccati feedback
gains, Joseph stabilized quadratic forms, and single-step completion of squares for the mean-field
discrete stochastic linear-quadratic optimal control problem (`arXiv:2210.01804v1`):

- Unified two-weight single-step stochastic Riccati operator `twoWeightRiccatiStep`, control
  Hessian `twoWeightHessian`, cross-coupling matrix `twoWeightCross`, and feedback gain
  `twoWeightGain`.
- Coupled backward fluctuation and mean Riccati sequences `fluctRiccati` ($P_k$) and `meanRiccati`
  ($\Pi_k$), together with `stdMeanRiccati` ($\overline{Q}_N = 0, \overline{R}_k = 0$) for equation
  `\eqref{lq1}` and the literal equation `\eqref{ricc}` sequence `paperLiteralRiccati` (carrying the
  `+` sign and $h = 1$ as printed in the source paper).
- Proofs under `AssumptionJ` and $h \ge 0$ that $P_k \ge 0$ and $\Pi_k \ge 0$ for all $k \le N$,
  that the control Hessians $W_k > 0$ and $\overline{W}_k > 0$ are strictly positive definite and
  invertible (`IsUnit`), and that single-step quadratic costs decompose via completion of squares.

## Main declarations

- `Papers.arxiv_2210_01804.twoWeightHessian`,
  `Papers.arxiv_2210_01804.twoWeightCross`,
  `Papers.arxiv_2210_01804.twoWeightGain`,
  `Papers.arxiv_2210_01804.twoWeightRiccatiStep`.
- `Papers.arxiv_2210_01804.posDef_twoWeightHessian`,
  `Papers.arxiv_2210_01804.twoWeight_completion_of_squares`,
  `Papers.arxiv_2210_01804.twoWeight_joseph_quadForm`,
  `Papers.arxiv_2210_01804.posSemidef_twoWeightRiccatiStep`.
- `Papers.arxiv_2210_01804.fluctRiccati`,
  `Papers.arxiv_2210_01804.meanRiccati`,
  `Papers.arxiv_2210_01804.stdMeanRiccati`,
  `Papers.arxiv_2210_01804.fluctHessian`,
  `Papers.arxiv_2210_01804.meanHessian`,
  `Papers.arxiv_2210_01804.stdMeanHessian`,
  `Papers.arxiv_2210_01804.fluctGain`,
  `Papers.arxiv_2210_01804.meanGain`,
  `Papers.arxiv_2210_01804.stdMeanGain`,
  `Papers.arxiv_2210_01804.posSemidef_fluctRiccati`,
  `Papers.arxiv_2210_01804.posSemidef_meanRiccati`,
  `Papers.arxiv_2210_01804.posSemidef_stdMeanRiccati`,
  `Papers.arxiv_2210_01804.posDef_fluctHessian`,
  `Papers.arxiv_2210_01804.posDef_meanHessian`,
  `Papers.arxiv_2210_01804.posDef_stdMeanHessian`,
  `Papers.arxiv_2210_01804.meanRiccati_eq_fluctRiccati_of_zero_meanField`.
- `Papers.arxiv_2210_01804.paperLiteralRiccati`,
  `Papers.arxiv_2210_01804.paperLiteralFeedbackGain`.

## Source correspondence

- `\label{lqp}`, `\label{ricc}` (`main.tex:134-160`): coupled Riccati recursion `fluctRiccati` and
  `stdMeanRiccati` (and general `meanRiccati`), positivity property $P_k \ge 0$ and $\Pi_k \ge 0$
  (`posSemidef_fluctRiccati`, `posSemidef_stdMeanRiccati`, `posSemidef_meanRiccati`), feedback gains
  `fluctGain` and `stdMeanGain`, classical non-mean-field reduction
  `meanRiccati_eq_fluctRiccati_of_zero_meanField` (`main.tex:57`), and literal printed formulas
  `paperLiteralRiccati` and `paperLiteralFeedbackGain`.

## Formalization Notes

Equation `\eqref{ricc}` (`main.tex:145-151`) prints a `+` sign before the quadratic feedback term
instead of the Schur-complement `-` sign, omits the step-variance factor $h$ when $h \neq 1$, and
omits the coupled mean-state Riccati sequence $\Pi_k$ involving $\overline{A}_k, \overline{C}_k,
\overline{Q}_k$. Both the repaired coupled Riccati system and the literal printed recursion
`paperLiteralRiccati` are defined here so that `Optimality.lean` proves the sharp theorem while
`Counterexamples.lean` refutes optimality of the literal printed formula on shared definitions.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2210_01804

/-! ### Two-weight single-step stochastic Riccati operator -/

/-- Two-weight stochastic control Hessian $U + B^{\intercal} \Pi B + h (D^{\intercal} P D)$. -/
noncomputable def twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  U + Bᵀ * PiMat * B + h • (Dᵀ * P * D)

theorem twoWeightHessian_def {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) :
    twoWeightHessian B D U h P PiMat = U + Bᵀ * PiMat * B + h • (Dᵀ * P * D) :=
  rfl

/-- Two-weight stochastic cross-coupling matrix $B^{\intercal} \Pi M + h (D^{\intercal} P L)$. -/
noncomputable def twoWeightCross {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  Bᵀ * PiMat * M + h • (Dᵀ * P * L)

theorem twoWeightCross_def {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) :
    twoWeightCross M B L D h P PiMat = Bᵀ * PiMat * M + h • (Dᵀ * P * L) :=
  rfl

/-- Two-weight optimal feedback gain matrix $K = -W^{-1} H$. -/
noncomputable def twoWeightGain {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  -(twoWeightHessian B D U h P PiMat)⁻¹ * twoWeightCross M B L D h P PiMat

theorem twoWeightGain_def {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) :
    twoWeightGain M B L D U h P PiMat =
      -(twoWeightHessian B D U h P PiMat)⁻¹ * twoWeightCross M B L D h P PiMat :=
  rfl

/-- Single-step two-weight stochastic Riccati operator
$$S + M^{\intercal} \Pi M + h (L^{\intercal} P L) - H^{\intercal} W^{-1} H.$$ -/
noncomputable def twoWeightRiccatiStep {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let W := twoWeightHessian B D U h P PiMat
  let H := twoWeightCross M B L D h P PiMat
  S + Mᵀ * PiMat * M + h • (Lᵀ * P * L) - Hᵀ * W⁻¹ * H

theorem twoWeightRiccatiStep_def {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ)
    (P PiMat : Matrix (Fin n) (Fin n) ℝ) :
    twoWeightRiccatiStep M B L D S U h P PiMat =
      S + Mᵀ * PiMat * M + h • (Lᵀ * P * L) -
        (twoWeightCross M B L D h P PiMat)ᵀ *
          (twoWeightHessian B D U h P PiMat)⁻¹ *
          twoWeightCross M B L D h P PiMat :=
  rfl

/-- Strict positive definiteness of `twoWeightHessian` whenever $U > 0$, $P \ge 0$, $\Pi \ge 0$,
and $h \ge 0$. -/
theorem posDef_twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    (twoWeightHessian B D U h P PiMat).PosDef := by
  have hBPiB : (Bᵀ * PiMat * B).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPi.conjTranspose_mul_mul_same B
  have hDPD : (Dᵀ * P * D).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same D
  have hhDPD : (h • (Dᵀ * P * D)).PosSemidef := by
    have hsymm : (Dᵀ * P * D).IsSymm := Matrix.isHermitian_iff_isSymm.mp hDPD.isHermitian
    have hHerm : (h • (Dᵀ * P * D)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, hsymm.eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    change 0 ≤ symmQuadForm (h • (Dᵀ * P * D)) x
    rw [symmQuadForm_smul_matrix]
    exact mul_nonneg hh (symmQuadForm_nonneg hDPD x)
  exact (hU.add_posSemidef hBPiB).add_posSemidef hhDPD

/-- Symmetry of `twoWeightHessian` when $U > 0$, $P \ge 0$, $\Pi \ge 0$, and $h \ge 0$. -/
theorem isSymm_twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    (twoWeightHessian B D U h P PiMat).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_twoWeightHessian B D hU hh hP hPi).isHermitian

/-- Invertibility (`IsUnit`) of `twoWeightHessian` when $U > 0$, $P \ge 0$, $\Pi \ge 0$, and
$h \ge 0$. -/
theorem isUnit_twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    IsUnit (twoWeightHessian B D U h P PiMat) :=
  (posDef_twoWeightHessian B D hU hh hP hPi).isUnit

theorem mul_inv_twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    twoWeightHessian B D U h P PiMat * (twoWeightHessian B D U h P PiMat)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_twoWeightHessian B D hU hh hP hPi))

theorem inv_mul_twoWeightHessian {n r : ℕ}
    (B D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    (twoWeightHessian B D U h P PiMat)⁻¹ * twoWeightHessian B D U h P PiMat = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_twoWeightHessian B D hU hh hP hPi))

theorem twoWeightHessian_mul_twoWeightGain {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    twoWeightHessian B D U h P PiMat * twoWeightGain M B L D U h P PiMat =
      -twoWeightCross M B L D h P PiMat := by
  rw [twoWeightGain, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_inv_twoWeightHessian B D hU hh hP hPi, Matrix.one_mul]

/-- Single-step algebraic completion-of-squares identity for the two-weight stochastic Riccati
operator. -/
theorem twoWeight_completion_of_squares {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r)) :
    symmQuadForm S x + symmQuadForm U u +
      symmQuadForm PiMat (M.toEuclideanLin x + B.toEuclideanLin u) +
      h * symmQuadForm P (L.toEuclideanLin x + D.toEuclideanLin u) =
    symmQuadForm (twoWeightRiccatiStep M B L D S U h P PiMat) x +
      symmQuadForm (twoWeightHessian B D U h P PiMat)
        (u - (twoWeightGain M B L D U h P PiMat).toEuclideanLin x) := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPisymm : PiMat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPi.isHermitian
  have hWpos : (twoWeightHessian B D U h P PiMat).PosDef :=
    posDef_twoWeightHessian B D hU hh hP hPi
  have hWsymm : (twoWeightHessian B D U h P PiMat).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hWpos.isHermitian
  have hWinv_symm : (twoWeightHessian B D U h P PiMat)⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hWpos.inv.isHermitian
  set W := twoWeightHessian B D U h P PiMat
  set H := twoWeightCross M B L D h P PiMat
  set K := twoWeightGain M B L D U h P PiMat
  rw [symmQuadForm_add hPisymm, symmQuadForm_add hPsymm, symmQuadForm_sub hWsymm]
  rw [symmQuadForm_toEuclideanLin M PiMat x, symmQuadForm_toEuclideanLin B PiMat u,
    symmQuadForm_toEuclideanLin L P x, symmQuadForm_toEuclideanLin D P u,
    symmQuadForm_toEuclideanLin K W x]
  have hWK : Kᵀ * W * K = Hᵀ * W⁻¹ * H := by
    have hK : K = -W⁻¹ * H := rfl
    have hKT : Kᵀ = -Hᵀ * W⁻¹ := by
      rw [hK, Matrix.transpose_mul, Matrix.transpose_neg, hWinv_symm.eq, Matrix.mul_neg,
        Matrix.neg_mul]
    rw [hKT, hK]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc
      Hᵀ * W⁻¹ * W * (W⁻¹ * H) = Hᵀ * (W⁻¹ * W) * (W⁻¹ * H) := by
        simp only [Matrix.mul_assoc]
      _ = Hᵀ * (1 : Matrix (Fin r) (Fin r) ℝ) * (W⁻¹ * H) := by
        rw [inv_mul_twoWeightHessian B D hU hh hP hPi]
      _ = Hᵀ * W⁻¹ * H := by
        rw [Matrix.mul_one, ← Matrix.mul_assoc]
  have hCrossWK : symmBilinForm W u (K.toEuclideanLin x) = -⟪u, H.toEuclideanLin x⟫_ℝ := by
    rw [symmBilinForm_eq_inner]
    have hWK_lin : W.toEuclideanLin (K.toEuclideanLin x) = -(H.toEuclideanLin x) := by
      have hmul := twoWeightHessian_mul_twoWeightGain M B L D hU hh hP hPi
      calc
        W.toEuclideanLin (K.toEuclideanLin x) = (W * K).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, LinearMap.comp_apply]
        _ = (-H).toEuclideanLin x := by rw [hmul]
        _ = -(H.toEuclideanLin x) := by simp [map_neg]
    rw [hWK_lin, inner_neg_right]
  have hCrossMB : symmBilinForm PiMat (M.toEuclideanLin x) (B.toEuclideanLin u) =
      ⟪u, (Bᵀ * PiMat * M).toEuclideanLin x⟫_ℝ := by
    rw [symmBilinForm_comm hPisymm, symmBilinForm_toEuclideanLin_left]
    simp [Matrix.toEuclideanLin, LinearMap.comp_apply, Matrix.mul_assoc]
  have hCrossLD : symmBilinForm P (L.toEuclideanLin x) (D.toEuclideanLin u) =
      ⟪u, (Dᵀ * P * L).toEuclideanLin x⟫_ℝ := by
    rw [symmBilinForm_comm hPsymm, symmBilinForm_toEuclideanLin_left]
    simp [Matrix.toEuclideanLin, LinearMap.comp_apply, Matrix.mul_assoc]
  have hInnerH : ⟪u, H.toEuclideanLin x⟫_ℝ =
      ⟪u, (Bᵀ * PiMat * M).toEuclideanLin x⟫_ℝ + h * ⟪u, (Dᵀ * P * L).toEuclideanLin x⟫_ℝ := by
    change ⟪u, (Bᵀ * PiMat * M + h • (Dᵀ * P * L)).toEuclideanLin x⟫_ℝ = _
    simp [map_add, map_smul, inner_add_right, inner_smul_right]
  have hWu : symmQuadForm W u =
      symmQuadForm U u + symmQuadForm (Bᵀ * PiMat * B) u + h * symmQuadForm (Dᵀ * P * D) u := by
    change symmQuadForm (U + Bᵀ * PiMat * B + h • (Dᵀ * P * D)) u = _
    rw [symmQuadForm_add_matrix, symmQuadForm_add_matrix, symmQuadForm_smul_matrix]
  have hRstep : symmQuadForm (twoWeightRiccatiStep M B L D S U h P PiMat) x =
      symmQuadForm S x + symmQuadForm (Mᵀ * PiMat * M) x + h * symmQuadForm (Lᵀ * P * L) x -
        symmQuadForm (Hᵀ * W⁻¹ * H) x := by
    rw [twoWeightRiccatiStep_def, symmQuadForm_sub_matrix, symmQuadForm_add_matrix,
      symmQuadForm_add_matrix, symmQuadForm_smul_matrix]
  rw [hWK, hCrossWK, hCrossMB, hCrossLD, hWu, hRstep, hInnerH]
  ring

/-- Joseph stabilized quadratic-form representation of `twoWeightRiccatiStep`. -/
theorem twoWeight_joseph_quadForm {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm (twoWeightRiccatiStep M B L D S U h P PiMat) x =
      let K := twoWeightGain M B L D U h P PiMat
      symmQuadForm S x +
        symmQuadForm U (K.toEuclideanLin x) +
        symmQuadForm PiMat (M.toEuclideanLin x + B.toEuclideanLin (K.toEuclideanLin x)) +
        h * symmQuadForm P (L.toEuclideanLin x + D.toEuclideanLin (K.toEuclideanLin x)) := by
  have hcs := twoWeight_completion_of_squares M B L D S hU hh hP hPi x
    ((twoWeightGain M B L D U h P PiMat).toEuclideanLin x)
  rw [sub_self, symmQuadForm_zero, add_zero] at hcs
  exact hcs.symm

/-- Symmetry of `twoWeightRiccatiStep` when $S$ is symmetric, $U > 0$, $P \ge 0$, $\Pi \ge 0$, and
$h \ge 0$. -/
theorem isSymm_twoWeightRiccatiStep {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    (twoWeightRiccatiStep M B L D S U h P PiMat).IsSymm := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPisymm : PiMat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPi.isHermitian
  have hWpos : (twoWeightHessian B D U h P PiMat).PosDef :=
    posDef_twoWeightHessian B D hU hh hP hPi
  have hWinv_symm : (twoWeightHessian B D U h P PiMat)⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hWpos.inv.isHermitian
  rw [twoWeightRiccatiStep_def, Matrix.IsSymm]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, hPsymm.eq, hPisymm.eq,
    hWinv_symm.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `twoWeightRiccatiStep` whenever $S \ge 0$, $U > 0$, $P \ge 0$,
$\Pi \ge 0$, and $h \ge 0$. -/
theorem posSemidef_twoWeightRiccatiStep {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin r) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U.PosDef)
    {h : ℝ} (hh : 0 ≤ h)
    {P PiMat : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPi : PiMat.PosSemidef) :
    (twoWeightRiccatiStep M B L D S U h P PiMat).PosSemidef := by
  have hSsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hHerm : (twoWeightRiccatiStep M B L D S U h P PiMat).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_twoWeightRiccatiStep M B L D hSsymm hU hh hP hPi)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  change 0 ≤ symmQuadForm (twoWeightRiccatiStep M B L D S U h P PiMat) x
  rw [twoWeight_joseph_quadForm M B L D S hU hh hP hPi x]
  dsimp only
  have h1 := symmQuadForm_nonneg hS x
  have h2 := symmQuadForm_nonneg hU.posSemidef
    ((twoWeightGain M B L D U h P PiMat).toEuclideanLin x)
  have h3 := symmQuadForm_nonneg hPi
    (M.toEuclideanLin x + B.toEuclideanLin ((twoWeightGain M B L D U h P PiMat).toEuclideanLin x))
  have h4 := mul_nonneg hh (symmQuadForm_nonneg hP
    (L.toEuclideanLin x + D.toEuclideanLin ((twoWeightGain M B L D U h P PiMat).toEuclideanLin x)))
  linarith

/-! ### Coupled backward Riccati sequences for Problem `(MF-LQ)` -/

/-- Auxiliary backward recursion computing `(fluctRiccati, meanRiccati)` indexed by steps from the
terminal horizon $N$. -/
noncomputable def coupledRiccatiFromTerminal {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0 => (QN, QN + QbarN)
  | m + 1 =>
    let prev := coupledRiccatiFromTerminal A Abar B C Cbar D Q Qbar QN QbarN R Rbar h m
    if hm : N - (m + 1) < N then
      let idx : Fin N := ⟨N - (m + 1), hm⟩
      (twoWeightRiccatiStep (A idx) (B idx) (C idx) (D idx) (Q idx) (R idx) h prev.1 prev.1,
       twoWeightRiccatiStep (A idx + Abar idx) (B idx) (C idx + Cbar idx) (D idx)
         (Q idx + Qbar idx) (R idx + Rbar idx) h prev.1 prev.2)
    else
      prev

/-- Backward fluctuation Riccati sequence $P_k$ ($0 \le k \le N$), initialized at $P_N = Q_N$. -/
noncomputable def fluctRiccati {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (coupledRiccatiFromTerminal A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R (fun _ ↦ 0)
    h (N - k)).1

/-- Coupled backward mean Riccati sequence $\Pi_k$ ($0 \le k \le N$), initialized at
$\Pi_N = Q_N + \overline{Q}_N$. -/
noncomputable def meanRiccati {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (coupledRiccatiFromTerminal A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (N - k)).2

private lemma coupledRiccatiFromTerminal_fst_indep {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (m : ℕ) :
    (coupledRiccatiFromTerminal A Abar B C Cbar D Q Qbar QN QbarN R Rbar h m).1 =
      (coupledRiccatiFromTerminal A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R
        (fun _ ↦ 0) h m).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [coupledRiccatiFromTerminal]
    split_ifs with hm
    · simp only [ih]
    · exact ih

@[simp]
theorem fluctRiccati_terminal {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) :
    fluctRiccati A B C D Q QN R h N = QN := by
  simp [fluctRiccati, coupledRiccatiFromTerminal]

@[simp]
theorem meanRiccati_terminal {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) :
    meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h N = QN + QbarN := by
  simp [meanRiccati, coupledRiccatiFromTerminal]

/-- Backward recursion step for `fluctRiccati` at $k < N$. -/
theorem fluctRiccati_step {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) {k : ℕ} (hk : k < N) :
    fluctRiccati A B C D Q QN R h k =
      let idx : Fin N := ⟨k, hk⟩
      let Pnext := fluctRiccati A B C D Q QN R h (k + 1)
      twoWeightRiccatiStep (A idx) (B idx) (C idx) (D idx) (Q idx) (R idx) h Pnext Pnext := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - ((N - (k + 1)) + 1) = k := by omega
  rw [fluctRiccati, hsub]
  simp only [coupledRiccatiFromTerminal, hidx, hk, ↓reduceDIte]
  rfl

/-- Backward recursion step for `meanRiccati` at $k < N$. -/
theorem meanRiccati_step {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) {k : ℕ} (hk : k < N) :
    meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k =
      let idx : Fin N := ⟨k, hk⟩
      let Pnext := fluctRiccati A B C D Q QN R h (k + 1)
      let Pinext := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k + 1)
      twoWeightRiccatiStep (A idx + Abar idx) (B idx) (C idx + Cbar idx) (D idx)
        (Q idx + Qbar idx) (R idx + Rbar idx) h Pnext Pinext := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - ((N - (k + 1)) + 1) = k := by omega
  rw [meanRiccati, hsub]
  simp only [coupledRiccatiFromTerminal, hidx, hk, ↓reduceDIte]
  rw [coupledRiccatiFromTerminal_fst_indep]
  rfl

/-- Coupled mean Riccati sequence $\Pi_k$ specialized to `costFunctional` ($\overline{Q}_N = 0$,
$\overline{R}_k = 0$). -/
noncomputable def stdMeanRiccati {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  meanRiccati A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k

theorem stdMeanRiccati_def {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : ℕ) :
    stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k =
      meanRiccati A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k :=
  rfl

@[simp]
theorem stdMeanRiccati_terminal {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) :
    stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h N = QN := by
  simp [stdMeanRiccati]

/-- Step-$k$ fluctuation control Hessian $W_k = R_k + B_k^{\intercal} P_{k+1} B_k +
h (D_k^{\intercal} P_{k+1} D_k)$. -/
noncomputable def fluctHessian {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin r) ℝ :=
  let Pnext := fluctRiccati A B C D Q QN R h (k.1 + 1)
  twoWeightHessian (B k) (D k) (R k) h Pnext Pnext

theorem fluctHessian_def {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    fluctHessian A B C D Q QN R h k =
      twoWeightHessian (B k) (D k) (R k) h
        (fluctRiccati A B C D Q QN R h (k.1 + 1))
        (fluctRiccati A B C D Q QN R h (k.1 + 1)) :=
  rfl

/-- Step-$k$ fluctuation feedback gain $K_k = -W_k^{-1} H_k$. -/
noncomputable def fluctGain {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin n) ℝ :=
  let Pnext := fluctRiccati A B C D Q QN R h (k.1 + 1)
  twoWeightGain (A k) (B k) (C k) (D k) (R k) h Pnext Pnext

theorem fluctGain_def {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    fluctGain A B C D Q QN R h k =
      twoWeightGain (A k) (B k) (C k) (D k) (R k) h
        (fluctRiccati A B C D Q QN R h (k.1 + 1))
        (fluctRiccati A B C D Q QN R h (k.1 + 1)) :=
  rfl

/-- Step-$k$ mean control Hessian $\overline{W}_k = (R_k + \overline{R}_k) +
B_k^{\intercal} \Pi_{k+1} B_k + h (D_k^{\intercal} P_{k+1} D_k)$. -/
noncomputable def meanHessian {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin r) ℝ :=
  let Pnext := fluctRiccati A B C D Q QN R h (k.1 + 1)
  let Pinext := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k.1 + 1)
  twoWeightHessian (B k) (D k) (R k + Rbar k) h Pnext Pinext

theorem meanHessian_def {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k =
      twoWeightHessian (B k) (D k) (R k + Rbar k) h
        (fluctRiccati A B C D Q QN R h (k.1 + 1))
        (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k.1 + 1)) :=
  rfl

/-- Step-$k$ mean feedback gain $\overline{K}_k = -\overline{W}_k^{-1} \overline{H}_k$. -/
noncomputable def meanGain {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin n) ℝ :=
  let Pnext := fluctRiccati A B C D Q QN R h (k.1 + 1)
  let Pinext := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k.1 + 1)
  twoWeightGain (A k + Abar k) (B k) (C k + Cbar k) (D k) (R k + Rbar k) h Pnext Pinext

theorem meanGain_def {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k =
      twoWeightGain (A k + Abar k) (B k) (C k + Cbar k) (D k) (R k + Rbar k) h
        (fluctRiccati A B C D Q QN R h (k.1 + 1))
        (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k.1 + 1)) :=
  rfl

/-- Step-$k$ mean control Hessian for `costFunctional`
($\overline{Q}_N = 0, \overline{R}_k = 0$). -/
noncomputable def stdMeanHessian {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin r) ℝ :=
  meanHessian A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k

theorem stdMeanHessian_def {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    stdMeanHessian A Abar B C Cbar D Q Qbar QN R h k =
      meanHessian A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k :=
  rfl

/-- Step-$k$ mean feedback gain for `costFunctional` ($\overline{Q}_N = 0, \overline{R}_k = 0$). -/
noncomputable def stdMeanGain {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) : Matrix (Fin r) (Fin n) ℝ :=
  meanGain A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k

theorem stdMeanGain_def {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    stdMeanGain A Abar B C Cbar D Q Qbar QN R h k =
      meanGain A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h k :=
  rfl

private lemma posSemidef_coupledRiccatiFromTerminal {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    let pair := coupledRiccatiFromTerminal A Abar B C Cbar D Q Qbar QN QbarN R Rbar h m
    pair.1.PosSemidef ∧ pair.2.PosSemidef := by
  induction m with
  | zero =>
    exact ⟨hJ.1, hJ.2.1⟩
  | succ m ih =>
    simp only [coupledRiccatiFromTerminal]
    split_ifs with hm
    · let idx : Fin N := ⟨N - (m + 1), hm⟩
      refine ⟨?_, ?_⟩
      · exact posSemidef_twoWeightRiccatiStep (A idx) (B idx) (C idx) (D idx)
          (hJ.2.2.1 idx) (hJ.2.2.2.2.1 idx) hh ih.1 ih.1
      · exact posSemidef_twoWeightRiccatiStep (A idx + Abar idx) (B idx) (C idx + Cbar idx)
          (D idx) (hJ.2.2.2.1 idx) (hJ.2.2.2.2.2 idx) hh ih.1 ih.2
    · exact ih

/-- Positive semidefiniteness $P_k \ge 0$ of `fluctRiccati` for all $k$ under `AssumptionJ` and
$h \ge 0$. -/
theorem posSemidef_fluctRiccati {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (fluctRiccati A B C D Q QN R h k).PosSemidef := by
  have hJ0 : AssumptionJ Q (fun _ ↦ 0) QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1
      (fun idx ↦ by simpa using hJ.2.2.1 idx) hJ.2.2.2.2.1
  exact (posSemidef_coupledRiccatiFromTerminal A (fun _ ↦ 0) B C (fun _ ↦ 0) D hJ0 hh (N - k)).1

/-- Positive semidefiniteness $\Pi_k \ge 0$ of `meanRiccati` for all $k$ under `AssumptionJ` and
$h \ge 0$. -/
theorem posSemidef_meanRiccati {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).PosSemidef :=
  (posSemidef_coupledRiccatiFromTerminal A Abar B C Cbar D hJ hh (N - k)).2

/-- Positive semidefiniteness of `stdMeanRiccati` under `AssumptionJ` and $h \ge 0$. -/
theorem posSemidef_stdMeanRiccati {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k).PosSemidef := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  exact posSemidef_meanRiccati A Abar B C Cbar D hJ_std hh k

/-- Strict positive definiteness $W_k > 0$ of `fluctHessian` under `AssumptionJ` and $h \ge 0$. -/
theorem posDef_fluctHessian {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : Fin N) :
    (fluctHessian A B C D Q QN R h k).PosDef := by
  have hP := posSemidef_fluctRiccati A B C D hJ hh (k.1 + 1)
  exact posDef_twoWeightHessian (B k) (D k) (hJ.2.2.2.2.1 k) hh hP hP

/-- Strict positive definiteness $\overline{W}_k > 0$ of `meanHessian` under `AssumptionJ` and
$h \ge 0$. -/
theorem posDef_meanHessian {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : Fin N) :
    (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).PosDef := by
  have hP := posSemidef_fluctRiccati A B C D hJ hh (k.1 + 1)
  have hPi := posSemidef_meanRiccati A Abar B C Cbar D hJ hh (k.1 + 1)
  exact posDef_twoWeightHessian (B k) (D k) (hJ.2.2.2.2.2 k) hh hP hPi

/-- Strict positive definiteness of `stdMeanHessian` under `AssumptionJ` and $h \ge 0$. -/
theorem posDef_stdMeanHessian {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {h : ℝ} (hh : 0 ≤ h) (k : Fin N) :
    (stdMeanHessian A Abar B C Cbar D Q Qbar QN R h k).PosDef := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  exact posDef_meanHessian A Abar B C Cbar D hJ_std hh k

/-- In the absence of mean-field coefficients ($\overline{A}_k = 0, \overline{C}_k = 0,
\overline{Q}_k = 0, \overline{Q}_N = 0, \overline{R}_k = 0$), `meanRiccati` coincides identically
with `fluctRiccati`. -/
theorem meanRiccati_eq_fluctRiccati_of_zero_meanField {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : ℕ) :
    meanRiccati A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R (fun _ ↦ 0) h k =
      fluctRiccati A B C D Q QN R h k := by
  suffices hpair : ∀ m : ℕ,
      (coupledRiccatiFromTerminal A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R
        (fun _ ↦ 0) h m).2 =
      (coupledRiccatiFromTerminal A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R
        (fun _ ↦ 0) h m).1 from hpair (N - k)
  intro m
  induction m with
  | zero => simp [coupledRiccatiFromTerminal]
  | succ m ih =>
    simp only [coupledRiccatiFromTerminal]
    split_ifs with hm
    · simp [ih]
    · exact ih

@[simp]
theorem meanGain_eq_fluctGain_of_zero_meanField {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (k : Fin N) :
    meanGain A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN 0 R (fun _ ↦ 0) h k =
      fluctGain A B C D Q QN R h k := by
  simp [meanGain, fluctGain, meanRiccati_eq_fluctRiccati_of_zero_meanField]

/-! ### Literal printed Riccati recursion for exact counterexample auditing -/

/-- Auxiliary backward recursion for `paperLiteralRiccati`, indexed by steps from the terminal
horizon $N$. -/
noncomputable def paperLiteralRiccatiAux {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => QN
  | m + 1 =>
    let Pnext := paperLiteralRiccatiAux A B C D Q QN R m
    if hm : N - (m + 1) < N then
      let idx : Fin N := ⟨N - (m + 1), hm⟩
      let W := R idx + (B idx)ᵀ * Pnext * B idx + (D idx)ᵀ * Pnext * D idx
      let H := (B idx)ᵀ * Pnext * A idx + (D idx)ᵀ * Pnext * C idx
      Q idx + (A idx)ᵀ * Pnext * A idx + (C idx)ᵀ * Pnext * C idx + Hᵀ * W⁻¹ * H
    else
      Pnext

/-- Uncoupled backward matrix recursion with a `+` sign before the quadratic feedback term
$H^{\intercal} W^{-1} H$, unit step variance $h = 1$, and no mean-field matrices. -/
noncomputable def paperLiteralRiccati {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  paperLiteralRiccatiAux A B C D Q QN R (N - k)

@[simp]
theorem paperLiteralRiccati_terminal {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) :
    paperLiteralRiccati A B C D Q QN R N = QN := by
  simp [paperLiteralRiccati, paperLiteralRiccatiAux]

theorem paperLiteralRiccati_step {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) {k : ℕ} (hk : k < N) :
    paperLiteralRiccati A B C D Q QN R k =
      let idx : Fin N := ⟨k, hk⟩
      let Pnext := paperLiteralRiccati A B C D Q QN R (k + 1)
      let W := R idx + (B idx)ᵀ * Pnext * B idx + (D idx)ᵀ * Pnext * D idx
      let H := (B idx)ᵀ * Pnext * A idx + (D idx)ᵀ * Pnext * C idx
      Q idx + (A idx)ᵀ * Pnext * A idx + (C idx)ᵀ * Pnext * C idx + Hᵀ * W⁻¹ * H := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - ((N - (k + 1)) + 1) = k := by omega
  rw [paperLiteralRiccati, hsub]
  simp only [paperLiteralRiccatiAux, hidx, hk, ↓reduceDIte]
  rfl

/-- Uncoupled state-feedback gain associated with `paperLiteralRiccati`:
$-(R_k + B_k^{\intercal} P_{k+1}^{\mathrm{lit}} B_k +
D_k^{\intercal} P_{k+1}^{\mathrm{lit}} D_k)^{-1}
(B_k^{\intercal} P_{k+1}^{\mathrm{lit}} A_k + D_k^{\intercal} P_{k+1}^{\mathrm{lit}} C_k)$. -/
noncomputable def paperLiteralFeedbackGain {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) (k : Fin N) : Matrix (Fin r) (Fin n) ℝ :=
  let Pnext := paperLiteralRiccati A B C D Q QN R (k.1 + 1)
  let W := R k + (B k)ᵀ * Pnext * B k + (D k)ᵀ * Pnext * D k
  let H := (B k)ᵀ * Pnext * A k + (D k)ᵀ * Pnext * C k
  (-W⁻¹ * H)

theorem paperLiteralFeedbackGain_def {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ) (k : Fin N) :
    paperLiteralFeedbackGain A B C D Q QN R k =
      let Pnext := paperLiteralRiccati A B C D Q QN R (k.1 + 1)
      let W := R k + (B k)ᵀ * Pnext * B k + (D k)ᵀ * Pnext * D k
      let H := (B k)ᵀ * Pnext * A k + (D k)ᵀ * Pnext * C k
      (-W⁻¹ * H) :=
  rfl

end Papers.arxiv_2210_01804
