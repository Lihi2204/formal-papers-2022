/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Das, Srinivasan Krishnaswamy,
   Somanath Majhi, "H$_2$ Optimal Model Order Reduction over a Finite Time Interval",
   arXiv:2201.00662 (v1), https://arxiv.org/abs/2201.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00662.ErrorRealization
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Exponential
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cost Function Gradients, Optimality Conditions, and Similarity Invariance

This module formalizes Section 3.1 and Remark 1–2 of Das, Krishnaswamy, and
Majhi (`arXiv:2201.00662v1`):

1. **Matrix exponential Fréchet derivative and trace duality**:
   `matrixExpFrechetDeriv X Y = ∫ s in 0..1, exp ((1 - s) • X) * Y * exp (s • X)`
   (`\ref{Frechet Derivative}`), its equivalence to `TauCeti.expFDeriv` and the upper-right block
   of `exp [[X, Y], [0, X]]`, its trace symmetry `Tr(S L(X, Δ)) = Tr(L(X, S) Δ)`, and Lemma 1
   (`trace_sylvester_duality`).
2. **Closed-form gradients of `J(A_r, B_r, C_r)` (Theorem 1)**:
   `gradCostA`, `gradCostB`, `gradCostC` (`\ref{GradA}`–`\ref{GradC}`), proved as exact Fréchet
   derivatives (`HasFDerivAt`) both under general Lyapunov/Sylvester solutions `(P_r, X)` and
   canonically for Hurwitz-stable systems via `lyapunovGramian` and `sylvesterCrossGramian`.
3. **First-order necessary conditions without diagonalizability (Remark 1)**:
   vanishing of `gradCostA`, `gradCostB`, `gradCostC` at any interior local minimizer of `costJ`,
   without requiring `A_r` to be diagonalizable.
4. **State-space `GL_r(ℝ)` similarity invariance and commutator gauge identity (Remark 2)**:
   invariance of `impulseResponse`, `h2TauNorm`, `costJ`, and `IsH2TauOptimal` under
   `(A_r, B_r, C_r) ↦ (T A_r T⁻¹, T B_r, C_r T⁻¹)`, and the exact commutator gauge identity
   `A_r (∇_{A_r} J)ᵀ - (∇_{A_r} J)ᵀ A_r + B_r (∇_{B_r} J)ᵀ - (∇_{C_r} J)ᵀ C_r = 0`.

## Main declarations

- `Papers.arxiv_2201_00662.matrixExpFrechetDeriv`,
  `Papers.arxiv_2201_00662.trace_sylvester_duality`.
- `Papers.arxiv_2201_00662.lyapunovGramian`,
  `Papers.arxiv_2201_00662.sylvesterCrossGramian`,
  `Papers.arxiv_2201_00662.matrixS_tau`,
  `Papers.arxiv_2201_00662.gradCostA`,
  `Papers.arxiv_2201_00662.gradCostB`,
  `Papers.arxiv_2201_00662.gradCostC`,
  `Papers.arxiv_2201_00662.frobeniusInnerCLM`.
- `Papers.arxiv_2201_00662.hasFDerivAt_costJ_A`,
  `Papers.arxiv_2201_00662.hasFDerivAt_costJ_B`,
  `Papers.arxiv_2201_00662.hasFDerivAt_costJ_C`,
  `Papers.arxiv_2201_00662.hasFDerivAt_costJ_A_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.hasFDerivAt_costJ_joint`,
  `Papers.arxiv_2201_00662.gradCost_eq_zero_of_isLocalMin`.
- `Papers.arxiv_2201_00662.impulseResponse_transform`,
  `Papers.arxiv_2201_00662.costJ_transform`,
  `Papers.arxiv_2201_00662.isH2TauOptimal_transform_iff`,
  `Papers.arxiv_2201_00662.gradCost_commutator_gauge`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2201_00662

section L2NormHelper
open scoped Matrix.Norms.L2Operator

private lemma entry_norm_exp_mul_exp_le {n r m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    {A : Matrix n n ℝ} {Ar : Matrix r r ℝ} (B : Matrix n m ℝ) (Br : Matrix r m ℝ)
    {K₁ α₁ K₂ α₂ t : ℝ}
    (h1 : ‖NormedSpace.exp (t • A)‖ ≤ K₁ * Real.exp (-α₁ * t))
    (h2 : ‖NormedSpace.exp (t • Arᵀ)‖ ≤ K₂ * Real.exp (-α₂ * t))
    (i : n) (j : r) :
    ‖(NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)) i j‖ ≤
      K₁ * Matrix.matrixFrobNorm (B * Brᵀ) * K₂ * Real.exp (-(α₁ + α₂) * t) := by
  have hexp : Real.exp (-α₁ * t) * Real.exp (-α₂ * t) = Real.exp (-(α₁ + α₂) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfrob : ‖B * Brᵀ‖ ≤ Matrix.matrixFrobNorm (B * Brᵀ) :=
    Matrix.l2_opNorm_le_matrixFrobNorm (B * Brᵀ)
  calc ‖(NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)) i j‖
      ≤ ‖NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)‖ :=
          Matrix.norm_apply_le_l2_opNorm _ i j
    _ ≤ ‖NormedSpace.exp (t • A) * (B * Brᵀ)‖ * ‖NormedSpace.exp (t • Arᵀ)‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ (‖NormedSpace.exp (t • A)‖ * ‖B * Brᵀ‖) * ‖NormedSpace.exp (t • Arᵀ)‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (K₁ * Real.exp (-α₁ * t) * Matrix.matrixFrobNorm (B * Brᵀ)) *
          (K₂ * Real.exp (-α₂ * t)) :=
          mul_le_mul
            (mul_le_mul h1 hfrob (norm_nonneg _) (le_trans (norm_nonneg _) h1))
            h2 (norm_nonneg _)
            (mul_nonneg (le_trans (norm_nonneg _) h1) (Matrix.matrixFrobNorm_nonneg _))
    _ = K₁ * Matrix.matrixFrobNorm (B * Brᵀ) * K₂ * Real.exp (-(α₁ + α₂) * t) := by
          rw [← hexp]; ring

end L2NormHelper

open scoped Matrix.Norms.Operator

/-! ### 1. Matrix Exponential Fréchet Derivative and Sylvester Trace Duality -/

section MatrixCalculusHelpers

/-- Fréchet derivative `L(X, Y) = ∫ s in 0..1, exp ((1 - s) • X) * Y * exp (s • X)` of the
matrix exponential at `X` in direction `Y`. -/
def matrixExpFrechetDeriv {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (X Y : Matrix r r 𝕜) : Matrix r r 𝕜 :=
  ∫ s in (0 : ℝ)..1,
    NormedSpace.exp (((1 - s : ℝ) : 𝕜) • X) * Y * NormedSpace.exp ((s : 𝕜) • X)

/-- Definitional expansion of `matrixExpFrechetDeriv`. -/
theorem matrixExpFrechetDeriv_def {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (X Y : Matrix r r 𝕜) :
    matrixExpFrechetDeriv X Y =
      ∫ s in (0 : ℝ)..1,
        NormedSpace.exp (((1 - s : ℝ) : 𝕜) • X) * Y * NormedSpace.exp ((s : 𝕜) • X) :=
  rfl

/-- Real specialization of `matrixExpFrechetDeriv`. -/
theorem matrixExpFrechetDeriv_real {r : Type*} [Fintype r] [DecidableEq r]
    (X Y : Matrix r r ℝ) :
    matrixExpFrechetDeriv X Y =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X) :=
  rfl

private abbrev OpCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] F

private def ofRealMatCLM (a b : Type*) [Fintype a] [Fintype b] :
    OpCLM (Matrix a b ℝ) (Matrix a b ℂ) where
  toFun := ofRealMat
  map_add' M N := by ext i j; simp
  map_smul' c M := by ext i j; simp
  cont := continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)

private lemma ofRealMat_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    ofRealMat (M * N) = ofRealMat M * ofRealMat N := by
  ext i j; simp [Matrix.mul_apply]

private lemma ofRealMat_exp_smul {r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix r r ℝ) (t : ℝ) :
    ofRealMat (NormedSpace.exp (t • X)) = NormedSpace.exp ((t : ℂ) • ofRealMat X) := by
  let L := ofRealMatCLM r r
  have hpow : ∀ (M : Matrix r r ℝ) (k : ℕ), ofRealMat (M ^ k) = (ofRealMat M) ^ k := fun M k ↦ by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, pow_succ, ofRealMat_mul, ih]
  let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix r r ℂ) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  have hLsum : L (∑' k : ℕ, ((Nat.factorial k : ℚ)⁻¹) • ((t • X) ^ k)) =
      ∑' k : ℕ, L (((Nat.factorial k : ℚ)⁻¹) • ((t • X) ^ k)) :=
    L.map_tsum (NormedSpace.expSeries_summable' (t • X))
  change L (∑' k : ℕ, ((Nat.factorial k : ℚ)⁻¹) • ((t • X) ^ k)) = _
  rw [hLsum]
  refine tsum_congr fun k ↦ ?_
  change ofRealMat (((Nat.factorial k : ℚ)⁻¹) • ((t • X) ^ k)) = _
  have hqsmul : ∀ (q : ℚ) (M : Matrix r r ℝ), ofRealMat (q • M) = q • ofRealMat M := fun q M ↦ by
    ext i j; simp [Rat.smul_def]
  rw [hqsmul, hpow]; congr 2; ext i j; simp

/-- Compatibility of `matrixExpFrechetDeriv` with real-to-complex entry embedding `ofRealMat`. -/
theorem ofRealMat_matrixExpFrechetDeriv {r : Type*} [Fintype r] [DecidableEq r]
    (X Y : Matrix r r ℝ) :
    ofRealMat (matrixExpFrechetDeriv X Y) =
      matrixExpFrechetDeriv (ofRealMat X) (ofRealMat Y) := by
  let L := ofRealMatCLM r r
  have hc : Continuous fun s : ℝ ↦
      NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X) :=
    ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hcomm := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  rw [matrixExpFrechetDeriv_real, matrixExpFrechetDeriv_def]
  have hL : ofRealMat (∫ s in (0 : ℝ)..1,
      NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X)) =
      ∫ s in (0 : ℝ)..1,
        L (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X)) :=
    hcomm.symm
  rw [hL]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ofRealMat (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X)) = _
  rw [ofRealMat_mul, ofRealMat_mul, ofRealMat_exp_smul X (1 - s), ofRealMat_exp_smul X s]
  convert rfl

/-- Identification of `matrixExpFrechetDeriv` with `TauCeti.expFDeriv ℝ`. -/
theorem matrixExpFrechetDeriv_eq_expFDeriv {r : Type*} [Fintype r] [DecidableEq r]
    (X Y : Matrix r r ℝ) :
    matrixExpFrechetDeriv X Y = TauCeti.expFDeriv ℝ X Y :=
  (TauCeti.expFDeriv_apply_eq_integral X Y).symm

/-- Identification of `matrixExpFrechetDeriv X Y` with the upper-right block of
`NormedSpace.exp (Matrix.fromBlocks X Y 0 X)`. -/
theorem matrixExpFrechetDeriv_eq_toBlocks₁₂ {r : Type*} [Fintype r] [DecidableEq r]
    (X Y : Matrix r r ℝ) :
    matrixExpFrechetDeriv X Y = (NormedSpace.exp (Matrix.fromBlocks X Y 0 X)).toBlocks₁₂ :=
  (Matrix.toBlocks₁₂_exp_fromBlocks_zero₂₁ X Y X).symm

private def traceCLM (r : Type*) [Fintype r] : OpCLM (Matrix r r ℝ) ℝ where
  toFun M := M.trace
  map_add' := Matrix.trace_add
  map_smul' c M := by rw [Matrix.trace_smul]; rfl
  cont := Continuous.matrix_trace continuous_id

@[simp] private lemma traceCLM_apply (r : Type*) [Fintype r] (M : Matrix r r ℝ) :
    traceCLM r M = M.trace := rfl

private def mulLeftCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (L : Matrix a b ℝ) : OpCLM (Matrix b c ℝ) (Matrix a c ℝ) where
  toFun M := L * M
  map_add' := Matrix.mul_add L
  map_smul' c M := by rw [Matrix.mul_smul, RingHom.id_apply]
  cont := continuous_const.matrix_mul continuous_id

@[simp] private lemma mulLeftCLM_apply {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (L : Matrix a b ℝ) (M : Matrix b c ℝ) :
    mulLeftCLM L M = L * M := rfl

private def mulRightCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (R : Matrix b c ℝ) : OpCLM (Matrix a b ℝ) (Matrix a c ℝ) where
  toFun M := M * R
  map_add' M N := Matrix.add_mul M N R
  map_smul' c M := by rw [Matrix.smul_mul, RingHom.id_apply]
  cont := continuous_id.matrix_mul continuous_const

@[simp] private lemma mulRightCLM_apply {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (R : Matrix b c ℝ) (M : Matrix a b ℝ) :
    mulRightCLM R M = M * R := rfl

private def transposeCLM (a b : Type*) [Fintype a] [Fintype b] :
    OpCLM (Matrix a b ℝ) (Matrix b a ℝ) where
  toFun M := Mᵀ
  map_add' := Matrix.transpose_add
  map_smul' c M := by rw [Matrix.transpose_smul, RingHom.id_apply]
  cont := Continuous.matrix_transpose continuous_id

@[simp] private lemma transposeCLM_apply (a b : Type*) [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    transposeCLM a b M = Mᵀ := rfl

private def idMatCLM (a b : Type*) [Fintype a] [Fintype b] :
    OpCLM (Matrix a b ℝ) (Matrix a b ℝ) where
  toFun M := M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id

@[simp] private lemma idMatCLM_apply (a b : Type*) [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    idMatCLM a b M = M := rfl

private def mulBilinCLM (a b c : Type*) [Fintype a] [Fintype b] [Fintype c] :
    OpCLM (Matrix a b ℝ) (OpCLM (Matrix b c ℝ) (Matrix a c ℝ)) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun N ↦ M * N
          map_add' := Matrix.mul_add M
          map_smul' := fun r N ↦ by rw [Matrix.mul_smul, RingHom.id_apply] }
      map_add' := fun M₁ M₂ ↦ by ext N i j; simp [Matrix.add_mul]
      map_smul' := fun r M ↦ by ext N i j; simp [Matrix.smul_mul] }
    1
    fun M N ↦ by
      rw [one_mul]
      exact Matrix.linfty_opNorm_mul M N

@[simp] private lemma mulBilinCLM_apply {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    mulBilinCLM a b c M N = M * N := rfl

private lemma hasDerivAt_mul_mat {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {f : ℝ → Matrix a b ℝ} {g : ℝ → Matrix b c ℝ}
    {f' : Matrix a b ℝ} {g' : Matrix b c ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite c
  have h : HasDerivAt (fun s ↦ f s * g s) _ t :=
    ((mulBilinCLM a b c).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt
  refine h.congr_deriv ?_
  have h1 : (((ContinuousLinearMap.precompR ℝ (mulBilinCLM a b c)) (f t))
      (ContinuousLinearMap.toSpanSingleton ℝ g')) 1 = f t * g' := by
    change f t * ((1 : ℝ) • g') = f t * g'
    rw [one_smul]
  have h2 : (((ContinuousLinearMap.precompL ℝ (mulBilinCLM a b c))
      (ContinuousLinearMap.toSpanSingleton ℝ f')) (g t)) 1 = f' * g t := by
    change ((1 : ℝ) • f') * g t = f' * g t
    rw [one_smul]
  erw [add_apply, h1, h2, add_comm]

/-- Trace adjointness of the matrix exponential Fréchet derivative:
`Tr(S * L(X, Δ)) = Tr(L(X, S) * Δ)`. -/
theorem trace_mul_matrixExpFrechetDeriv {r : Type*} [Fintype r] [DecidableEq r]
    (X S Δ : Matrix r r ℝ) :
    (S * matrixExpFrechetDeriv X Δ).trace = (matrixExpFrechetDeriv X S * Δ).trace := by
  have hcΔ : Continuous fun s : ℝ ↦
      NormedSpace.exp ((1 - s) • X) * Δ * NormedSpace.exp (s • X) :=
    ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hcS : Continuous fun s : ℝ ↦
      NormedSpace.exp ((1 - s) • X) * S * NormedSpace.exp (s • X) :=
    ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  let L₁ : OpCLM (Matrix r r ℝ) ℝ := (traceCLM r).comp (mulLeftCLM S)
  let L₂ : OpCLM (Matrix r r ℝ) ℝ := (traceCLM r).comp (mulRightCLM Δ)
  have h1 : (S * matrixExpFrechetDeriv X Δ).trace =
      ∫ s in (0 : ℝ)..1,
        (S * (NormedSpace.exp ((1 - s) • X) * Δ * NormedSpace.exp (s • X))).trace :=
    (L₁.intervalIntegral_comp_comm (hcΔ.intervalIntegrable (μ := volume) 0 1)).symm
  have h2 : (matrixExpFrechetDeriv X S * Δ).trace =
      ∫ s in (0 : ℝ)..1,
        ((NormedSpace.exp ((1 - s) • X) * S * NormedSpace.exp (s • X)) * Δ).trace :=
    (L₂.intervalIntegral_comp_comm (hcS.intervalIntegrable (μ := volume) 0 1)).symm
  rw [h1, h2]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ ((NormedSpace.exp ((1 - u) • X) * S * NormedSpace.exp (u • X)) * Δ).trace)
    (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [sub_sub_cancel]
  set E₁ := NormedSpace.exp ((1 - s) • X)
  set E₂ := NormedSpace.exp (s • X)
  calc (S * (E₁ * Δ * E₂)).trace
      = ((E₁ * Δ * E₂) * S).trace := Matrix.trace_mul_comm _ _
    _ = ((E₁ * Δ) * (E₂ * S)).trace := by simp only [Matrix.mul_assoc]
    _ = ((E₂ * S) * (E₁ * Δ)).trace := Matrix.trace_mul_comm _ _
    _ = ((E₂ * S * E₁) * Δ).trace := by simp only [Matrix.mul_assoc]

/-- **Sylvester trace duality** (Lemma 1, `\ref{Lemma1}`):
if `A M + M B + C = 0` and `N A + B N + D = 0`, then `Tr(C N) = Tr(D M)`. -/
theorem trace_sylvester_duality {a b : Type*} [Fintype a] [Fintype b]
    {A : Matrix a a ℝ} {B : Matrix b b ℝ} {M C : Matrix a b ℝ} {N D : Matrix b a ℝ}
    (hM : A * M + M * B + C = 0) (hN : N * A + B * N + D = 0) :
    (C * N).trace = (D * M).trace := by
  have hC : C = -(A * M + M * B) := eq_neg_of_add_eq_zero_right hM
  have hD : D = -(N * A + B * N) := eq_neg_of_add_eq_zero_right hN
  rw [hC, hD, Matrix.neg_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_add]
  have h1 : (A * M * N).trace = (N * A * M).trace := by
    rw [Matrix.mul_assoc A M N, Matrix.trace_mul_comm A (M * N), Matrix.mul_assoc M N A,
      Matrix.trace_mul_comm M (N * A)]
  have h2 : (M * B * N).trace = (B * N * M).trace := by
    rw [Matrix.mul_assoc M B N, Matrix.trace_mul_comm M (B * N)]
  rw [h1, h2]

end MatrixCalculusHelpers

/-! ### 2. Extra Lyapunov and Sylvester Solutions & Closed-Form Gradients -/

section GradientDefinitions

/-- Frobenius inner product continuous linear functional `Δ ↦ Tr(Gᵀ Δ)` on `Matrix a b ℝ`. -/
def frobeniusInnerCLM {a b : Type*} [Fintype a] [Fintype b] (G : Matrix a b ℝ) :
    Matrix a b ℝ →L[ℝ] ℝ where
  toFun Δ := (Gᵀ * Δ).trace
  map_add' Δ₁ Δ₂ := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c Δ := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl
  cont := Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)

/-- Definitional expansion of `frobeniusInnerCLM`. -/
@[simp]
theorem frobeniusInnerCLM_apply {a b : Type*} [Fintype a] [Fintype b]
    (G Δ : Matrix a b ℝ) :
    frobeniusInnerCLM G Δ = (Gᵀ * Δ).trace := rfl

/-- Canonical solution `P_r = ∫ t in 0..∞, exp (t • A_r) * (B_r * B_rᵀ) * exp (t • A_rᵀ)` to
the continuous Lyapunov equation `P_r A_rᵀ + A_r P_r + B_r B_rᵀ = 0`
(`\ref{Extra Lyapunov Equation}`). -/
def lyapunovGramian {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) : Matrix r r ℝ :=
  Matrix.infiniteControllabilityGramian Ar Br

/-- Definitional expansion of `lyapunovGramian`. -/
theorem lyapunovGramian_def {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) :
    lyapunovGramian Ar Br = Matrix.infiniteControllabilityGramian Ar Br := rfl

/-- Symmetry of `lyapunovGramian Ar Br`. -/
theorem isSymm_lyapunovGramian {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) :
    (lyapunovGramian Ar Br).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian Ar Br

/-- For Hurwitz-stable `Ar`, `lyapunovGramian Ar Br` solves
`P_r * A_rᵀ + A_r * P_r + B_r * B_rᵀ = 0` (`\ref{Extra Lyapunov Equation}`). -/
theorem lyapunovGramian_eq_zero {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable) (Br : Matrix r m ℝ) :
    lyapunovGramian Ar Br * Arᵀ + Ar * lyapunovGramian Ar Br + Br * Brᵀ = 0 := by
  have h := hAr.mul_infiniteControllabilityGramian_add_mul_transpose Br
  rw [← lyapunovGramian_def, add_comm] at h
  exact add_eq_zero_iff_eq_neg.mpr h

/-- Canonical solution `X = ∫ t in 0..∞, exp (t • A) * (B * B_rᵀ) * exp (t • A_rᵀ)` to the
cross Sylvester equation `Xᵀ Aᵀ + A_r Xᵀ + B_r Bᵀ = 0` (`\ref{Extra Sylvester Equation}`). -/
def sylvesterCrossGramian {n r m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (A : Matrix n n ℝ) (Ar : Matrix r r ℝ) (B : Matrix n m ℝ) (Br : Matrix r m ℝ) :
    Matrix n r ℝ :=
  ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)

/-- Definitional expansion of `sylvesterCrossGramian`. -/
theorem sylvesterCrossGramian_def {n r m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (A : Matrix n n ℝ) (Ar : Matrix r r ℝ) (B : Matrix n m ℝ) (Br : Matrix r m ℝ) :
    sylvesterCrossGramian A Ar B Br =
      ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ) :=
  rfl

private lemma continuous_exp_smul_op {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_mul_exp_op {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (M₁ : Matrix n n ℝ) (K : Matrix n r ℝ) (M₂ : Matrix r r ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M₁) * K * NormedSpace.exp (t • M₂) :=
  ((continuous_exp_smul_op M₁).matrix_mul continuous_const).matrix_mul (continuous_exp_smul_op M₂)

private lemma hasDerivAt_exp_smul_op (r : Type*) [Fintype r] [DecidableEq r]
    (A : Matrix r r ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

private lemma hasDerivAt_exp_smul_op' (r : Type*) [Fintype r] [DecidableEq r]
    (A : Matrix r r ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

/-- For Hurwitz-stable `A` and `Ar`, each entry of the integrand of `sylvesterCrossGramian` is
integrable on `Set.Ici 0`. -/
theorem integrableOn_sylvesterCrossGramian_apply {n r m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable)
    (B : Matrix n m ℝ) (Br : Matrix r m ℝ) (i : n) (j : r) :
    IntegrableOn
      (fun t : ℝ ↦ (NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)) i j)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨K₁, α₁, hK₁, hα₁, hdec₁⟩ := hA.exists_l2_opNorm_exp_smul_le
  obtain ⟨K₂, α₂, hK₂, hα₂, hdec₂⟩ := hAr.transpose.exists_l2_opNorm_exp_smul_le
  let c : ℝ := K₁ * Matrix.matrixFrobNorm (B * Brᵀ) * K₂
  have hdom : IntegrableOn (fun t : ℝ ↦ c * Real.exp (-(α₁ + α₂) * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(α₁ + α₂)) (by linarith) 0).const_mul c)
  have hcont : Continuous fun t : ℝ ↦
      (NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)) i j :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
      (continuous_exp_mul_exp_op A (B * Brᵀ) Arᵀ)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact entry_norm_exp_mul_exp_le B Br (hdec₁ t ht) (hdec₂ t ht) i j

/-- For Hurwitz-stable `A` and `Ar`, `sylvesterCrossGramian A Ar B Br` solves
`Xᵀ * Aᵀ + Ar * Xᵀ + Br * Bᵀ = 0` (`\ref{Extra Sylvester Equation}`). -/
theorem sylvesterCrossGramian_eq_zero {n r m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable)
    (B : Matrix n m ℝ) (Br : Matrix r m ℝ) :
    (sylvesterCrossGramian A Ar B Br)ᵀ * Aᵀ + Ar * (sylvesterCrossGramian A Ar B Br)ᵀ +
      Br * Bᵀ = 0 := by
  let _ : ENormedAddMonoid (Matrix n r ℝ) := NormedAddGroup.toENormedAddMonoid
  let f : ℝ → Matrix n r ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * (B * Brᵀ) * NormedSpace.exp (t • Arᵀ)
  let L : OpCLM (Matrix n r ℝ) (Matrix n r ℝ) :=
    { toFun := fun Z ↦ A * Z + Z * Arᵀ
      map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c Z ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
      cont := (continuous_const.matrix_mul continuous_id).add
        (continuous_id.matrix_mul continuous_const) }
  have hfin : ∀ T : ℝ, A * (∫ t in (0 : ℝ)..T, f t) + (∫ t in (0 : ℝ)..T, f t) * Arᵀ =
      f T - B * Brᵀ := fun T ↦ by
    have hf_int : IntervalIntegrable f volume 0 T :=
      (continuous_exp_mul_exp_op A (B * Brᵀ) Arᵀ).intervalIntegrable (μ := volume) 0 T
    have hcomm := L.intervalIntegral_comp_comm hf_int
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T, HasDerivAt f (L (f s)) s := fun s _ ↦ by
      have h1 := hasDerivAt_mul_mat
        (hasDerivAt_mul_mat (hasDerivAt_exp_smul_op' n A s) (hasDerivAt_const s (B * Brᵀ)))
        (hasDerivAt_exp_smul_op r Arᵀ s)
      refine h1.congr_deriv ?_
      change _ = A * f s + f s * Arᵀ
      simp only [f, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    have hL_int : IntervalIntegrable (fun s ↦ L (f s)) volume 0 T :=
      (L.continuous.comp (continuous_exp_mul_exp_op A (B * Brᵀ) Arᵀ)).intervalIntegrable
        (μ := volume) 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hL_int
    change L (∫ t in (0 : ℝ)..T, f t) = f T - B * Brᵀ
    rw [← hcomm, hftc]
    simp [f]
  obtain ⟨K₁, α₁, hK₁, hα₁, hdec₁⟩ := hA.exists_l2_opNorm_exp_smul_le
  obtain ⟨K₂, α₂, hK₂, hα₂, hdec₂⟩ := hAr.transpose.exists_l2_opNorm_exp_smul_le
  let c : ℝ := (Fintype.card r : ℝ) * (K₁ * Matrix.matrixFrobNorm (B * Brᵀ) * K₂)
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg hK₁.le (Matrix.matrixFrobNorm_nonneg _)) hK₂.le)
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ c * Real.exp (-(α₁ + α₂) * t) := fun t ht ↦ by
    rw [Matrix.linfty_opNorm_def]
    have hrow : ∀ i : n, (∑ j : r, ‖f t i j‖₊) ≤
        ⟨c * Real.exp (-(α₁ + α₂) * t), mul_nonneg hc_nn (Real.exp_pos _).le⟩ := fun i ↦ by
      change ((∑ j : r, ‖f t i j‖₊ : NNReal) : ℝ) ≤ c * Real.exp (-(α₁ + α₂) * t)
      push_cast
      calc ∑ j : r, ‖f t i j‖
          ≤ ∑ _j : r, K₁ * Matrix.matrixFrobNorm (B * Brᵀ) * K₂ * Real.exp (-(α₁ + α₂) * t) :=
            Finset.sum_le_sum fun j _ ↦ entry_norm_exp_mul_exp_le B Br (hdec₁ t ht) (hdec₂ t ht) i j
        _ = c * Real.exp (-(α₁ + α₂) * t) := by
            simp [c, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ hrow i)
  have hint_ici : IntegrableOn f (Set.Ici (0 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ c * Real.exp (-(α₁ + α₂) * t)) (Set.Ici (0 : ℝ)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (a := -(α₁ + α₂)) (by linarith) 0).const_mul c)
    refine hdom.mono' (continuous_exp_mul_exp_op A (B * Brᵀ) Arᵀ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact hbound t ht
  have hint_ioi := (integrableOn_Ici_iff_integrableOn_Ioi).mp hint_ici
  have htend_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (sylvesterCrossGramian A Ar B Br)) := by
    rw [sylvesterCrossGramian_def, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id
  have hlhs : Tendsto (fun T : ℝ ↦ L (∫ t in (0 : ℝ)..T, f t)) atTop
      (𝓝 (L (sylvesterCrossGramian A Ar B Br))) :=
    L.continuous.continuousAt.tendsto.comp htend_int
  have hrhs : Tendsto (fun T : ℝ ↦ f T - B * Brᵀ) atTop (𝓝 (-(B * Brᵀ))) := by
    have hf0 : Tendsto f atTop (𝓝 (0 : Matrix n r ℝ)) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ c * Real.exp (-(α₁ + α₂) * t))
        (eventually_ge_atTop (0 : ℝ) |>.mono hbound) ?_
      have harg : Tendsto (fun t : ℝ ↦ -(α₁ + α₂) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul c
    simpa [zero_sub] using hf0.sub tendsto_const_nhds
  have heq_fn : (fun T : ℝ ↦ L (∫ t in (0 : ℝ)..T, f t)) = fun T : ℝ ↦ f T - B * Brᵀ :=
    funext hfin
  have hlhs' : Tendsto (fun T : ℝ ↦ f T - B * Brᵀ) atTop
      (𝓝 (L (sylvesterCrossGramian A Ar B Br))) := by
    simpa [heq_fn] using hlhs
  have hAX : A * sylvesterCrossGramian A Ar B Br + sylvesterCrossGramian A Ar B Br * Arᵀ =
      -(B * Brᵀ) := tendsto_nhds_unique hlhs' hrhs
  have htr := congrArg Matrix.transpose hAX
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, add_comm] at htr
  rw [add_comm ((sylvesterCrossGramian A Ar B Br)ᵀ * Aᵀ)]
  exact add_eq_zero_iff_eq_neg.mpr htr

/-- Auxiliary matrix `S_τ = Xᵀ exp (τ Aᵀ) Cᵀ C_r - P_r exp (τ A_rᵀ) C_rᵀ C_r` (`\ref{Stau}`). -/
def matrixS_tau {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    (Pr : Matrix r r ℝ) (X : Matrix n r ℝ) : Matrix r r ℝ :=
  Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * red.C -
    Pr * NormedSpace.exp (τ • red.Aᵀ) * red.Cᵀ * red.C

/-- Definitional expansion of `matrixS_tau`. -/
theorem matrixS_tau_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    (Pr : Matrix r r ℝ) (X : Matrix n r ℝ) :
    matrixS_tau full red τ Pr X =
      Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * red.C -
        Pr * NormedSpace.exp (τ • red.Aᵀ) * red.Cᵀ * red.C := rfl

/-- Closed-form gradient `∇_{A_r} J = 2 (Q_{r,τ} P_r + Y_τᵀ X + τ (L(A_r τ, S_τ))ᵀ)`
(`\ref{GradA}`). -/
def gradCostA {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    (Pr : Matrix r r ℝ) (X : Matrix n r ℝ) : Matrix r r ℝ :=
  (2 : ℝ) • (observabilityGramianTau red τ * Pr +
    (crossObservabilityGramianTau full red τ)ᵀ * X +
    τ • (matrixExpFrechetDeriv (τ • red.A) (matrixS_tau full red τ Pr X))ᵀ)

/-- Definitional expansion of `gradCostA`. -/
theorem gradCostA_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    (Pr : Matrix r r ℝ) (X : Matrix n r ℝ) :
    gradCostA full red τ Pr X =
      (2 : ℝ) • (observabilityGramianTau red τ * Pr +
        (crossObservabilityGramianTau full red τ)ᵀ * X +
        τ • (matrixExpFrechetDeriv (τ • red.A) (matrixS_tau full red τ Pr X))ᵀ) := rfl

/-- Closed-form gradient `∇_{B_r} J = 2 (Q_{r,τ} B_r + Y_τᵀ B)` (`\ref{GradB}`). -/
def gradCostB {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    Matrix r m ℝ :=
  (2 : ℝ) • (observabilityGramianTau red τ * red.B +
    (crossObservabilityGramianTau full red τ)ᵀ * full.B)

/-- Definitional expansion of `gradCostB`. -/
theorem gradCostB_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    gradCostB full red τ =
      (2 : ℝ) • (observabilityGramianTau red τ * red.B +
        (crossObservabilityGramianTau full red τ)ᵀ * full.B) := rfl

/-- Closed-form gradient `∇_{C_r} J = 2 (C_r P_{r,τ} - C X_τ)` (`\ref{GradC}`). -/
def gradCostC {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    Matrix p r ℝ :=
  (2 : ℝ) • (red.C * controllabilityGramianTau red τ -
    full.C * crossControllabilityGramianTau full red τ)

/-- Definitional expansion of `gradCostC`. -/
theorem gradCostC_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    gradCostC full red τ =
      (2 : ℝ) • (red.C * controllabilityGramianTau red τ -
        full.C * crossControllabilityGramianTau full red τ) := rfl

end GradientDefinitions

/-! ### 3. Fréchet Derivative Proofs for `costJ` (Theorem 1 & Remark 1) -/

section GradientTheorems

private lemma contDiff_exp_matrix (r : Type*) [Fintype r] [DecidableEq r] :
    ContDiff ℝ 1 (NormedSpace.exp : Matrix r r ℝ → Matrix r r ℝ) := by
  let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
  exact (contDiff_iff_contDiffAt.mpr fun x ↦ (NormedSpace.exp_analytic x).contDiffAt).of_le
    le_top

private lemma contDiff_mul_matrix (a b c : Type*) [Fintype a] [Fintype b] [Fintype c] :
    ContDiff ℝ 1 (fun p : Matrix a b ℝ × Matrix b c ℝ ↦ p.1 * p.2) :=
  (mulBilinCLM a b c).isBoundedBilinearMap.contDiff.of_le le_top

private lemma differentiable_parametric_intervalIntegral {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ → E} (hf : ContDiff ℝ 1 f.uncurry) (a b : ℝ) :
    Differentiable ℝ (fun x ↦ ∫ t in a..b, f x t) := fun _ ↦
  (intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
    hf.contDiffOn).differentiableAt

private lemma differentiable_crossObservabilityGramianTau {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) (τ : ℝ) :
    Differentiable ℝ
      (fun Ar : Matrix r r ℝ ↦ crossObservabilityGramianTau full ⟨Ar, Br, Cr⟩ τ) := by
  have h1 : ContDiff ℝ 1 (fun p : Matrix r r ℝ × ℝ ↦
      NormedSpace.exp (p.2 • full.Aᵀ) * (full.Cᵀ * Cr)) :=
    (contDiff_mul_matrix n n r).comp
      (((contDiff_exp_matrix n).comp (contDiff_snd.smul contDiff_const)).prodMk contDiff_const)
  have h2 : ContDiff ℝ 1 (fun p : Matrix r r ℝ × ℝ ↦ NormedSpace.exp (p.2 • p.1)) :=
    (contDiff_exp_matrix r).comp (contDiff_snd.smul contDiff_fst)
  have hmat : ContDiff ℝ 1 (Function.uncurry fun (Ar : Matrix r r ℝ) (t : ℝ) ↦
      NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * Cr) * NormedSpace.exp (t • Ar)) :=
    (contDiff_mul_matrix n r r).comp (h1.prodMk h2)
  exact (differentiable_parametric_intervalIntegral hmat 0 τ).neg

private lemma observabilityGramianTau_eq_opIntegral {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype p]
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) (τ : ℝ) :
    observabilityGramianTau ⟨Ar, Br, Cr⟩ τ =
      ∫ v in (0 : ℝ)..τ, NormedSpace.exp (v • Arᵀ) * (Crᵀ * Cr) * NormedSpace.exp (v • Ar) := by
  ext i j
  rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply]
  simp only [Matrix.transpose_transpose]
  let entry : OpCLM (Matrix r r ℝ) ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  have hc : Continuous fun v : ℝ ↦
      NormedSpace.exp (v • Arᵀ) * (Crᵀ * Cr) * NormedSpace.exp (v • Ar) :=
    ((continuous_exp_smul_op Arᵀ).matrix_mul continuous_const).matrix_mul
      (continuous_exp_smul_op Ar)
  exact entry.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 τ)

private lemma differentiable_observabilityGramianTau {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype p]
    (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) (τ : ℝ) :
    Differentiable ℝ (fun Ar : Matrix r r ℝ ↦ observabilityGramianTau ⟨Ar, Br, Cr⟩ τ) := by
  have htr : ContDiff ℝ 1 (fun p : Matrix r r ℝ × ℝ ↦ NormedSpace.exp (p.2 • p.1ᵀ)) :=
    (contDiff_exp_matrix r).comp
      (contDiff_snd.smul ((transposeCLM r r).contDiff.comp contDiff_fst))
  have hmid : ContDiff ℝ 1 (fun p : Matrix r r ℝ × ℝ ↦
      NormedSpace.exp (p.2 • p.1ᵀ) * (Crᵀ * Cr)) :=
    (contDiff_mul_matrix r r r).comp (htr.prodMk contDiff_const)
  have hright : ContDiff ℝ 1 (fun p : Matrix r r ℝ × ℝ ↦ NormedSpace.exp (p.2 • p.1)) :=
    (contDiff_exp_matrix r).comp (contDiff_snd.smul contDiff_fst)
  have hmat : ContDiff ℝ 1 (Function.uncurry fun (Ar : Matrix r r ℝ) (t : ℝ) ↦
      NormedSpace.exp (t • Arᵀ) * (Crᵀ * Cr) * NormedSpace.exp (t • Ar)) :=
    (contDiff_mul_matrix r r r).comp (hmid.prodMk hright)
  rw [show (fun Ar : Matrix r r ℝ ↦ observabilityGramianTau ⟨Ar, Br, Cr⟩ τ) = fun Ar ↦
    ∫ t in (0 : ℝ)..τ, NormedSpace.exp (t • Arᵀ) * (Crᵀ * Cr) * NormedSpace.exp (t • Ar)
    from funext fun Ar ↦ observabilityGramianTau_eq_opIntegral Ar Br Cr τ]
  exact differentiable_parametric_intervalIntegral hmat 0 τ

/-- **Fréchet derivative of `J` with respect to `C_r`** (`\ref{GradC}`, Theorem 1):
`∇_{C_r} J = 2 (C_r P_{r,τ} - C X_τ)`. -/
theorem hasFDerivAt_costJ_C {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    HasFDerivAt (fun Cr' : Matrix p r ℝ ↦ costJ full τ Ar Br Cr')
      (frobeniusInnerCLM (gradCostC full ⟨Ar, Br, Cr⟩ τ)) Cr := by
  let red : LtiRealization r m p := ⟨Ar, Br, Cr⟩
  let Ptau : Matrix n n ℝ := controllabilityGramianTau full τ
  let Xtau : Matrix n r ℝ := crossControllabilityGramianTau full red τ
  let Prtau : Matrix r r ℝ := controllabilityGramianTau red τ
  have heq : (fun Cr' : Matrix p r ℝ ↦ costJ full τ Ar Br Cr') =
      fun Cr' : Matrix p r ℝ ↦
        (full.C * Ptau * full.Cᵀ).trace +
          (-(2 : ℝ) * (full.C * Xtau * Cr'ᵀ).trace + (Cr' * Prtau * Cr'ᵀ).trace) := by
    funext Cr'
    have hX : crossControllabilityGramianTau full ⟨Ar, Br, Cr'⟩ τ = Xtau := rfl
    have hP : controllabilityGramianTau ⟨Ar, Br, Cr'⟩ τ = Prtau := rfl
    rw [costJ_eq_trace_controllability, hX, hP, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq]
  let Llin : OpCLM (Matrix p r ℝ) ℝ :=
    (-(2 : ℝ)) • ((traceCLM p).comp ((mulLeftCLM (full.C * Xtau)).comp (transposeCLM p r)))
  have h2 : HasFDerivAt (fun Cr' : Matrix p r ℝ ↦ -(2 : ℝ) * (full.C * Xtau * Cr'ᵀ).trace)
      Llin Cr := Llin.hasFDerivAt
  have h3 := (traceCLM p).hasFDerivAt.comp Cr
    ((mulBilinCLM p r p).hasFDerivAt_of_bilinear
      (mulRightCLM Prtau).hasFDerivAt (transposeCLM p r).hasFDerivAt)
  have hsum := (h2.add h3).const_add ((full.C * Ptau * full.Cᵀ).trace : ℝ)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change _ = ((gradCostC full red τ)ᵀ * Δ).trace
  have hPr_symm : Prtauᵀ = Prtau := isSymm_controllabilityGramianTau red τ
  simp only [Llin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, traceCLM_apply, mulLeftCLM_apply,
    mulRightCLM_apply, transposeCLM_apply, mulBilinCLM_apply, smul_eq_mul, gradCostC_def,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add]
  have htr1 : (full.C * Xtau * Δᵀ).trace = (Xtauᵀ * full.Cᵀ * Δ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm Δ (Xtauᵀ * full.Cᵀ)]
  have htr2 : (Cr * Prtau * Δᵀ).trace = (Prtau * Crᵀ * Δ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPr_symm, Matrix.trace_mul_comm Δ (Prtau * Crᵀ)]
  have htr3 : (Δ * Prtau * Crᵀ).trace = (Prtau * Crᵀ * Δ).trace := by
    rw [Matrix.mul_assoc Δ Prtau Crᵀ, Matrix.trace_mul_comm Δ (Prtau * Crᵀ)]
  rw [show controllabilityGramianTau red τ = Prtau from rfl,
    show crossControllabilityGramianTau full red τ = Xtau from rfl, htr1, htr2, htr3, hPr_symm]
  ring

/-- **Fréchet derivative of `J` with respect to `B_r`** (`\ref{GradB}`, Theorem 1):
`∇_{B_r} J = 2 (Q_{r,τ} B_r + Y_τᵀ B)`. -/
theorem hasFDerivAt_costJ_B {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    HasFDerivAt (fun Br' : Matrix r m ℝ ↦ costJ full τ Ar Br' Cr)
      (frobeniusInnerCLM (gradCostB full ⟨Ar, Br, Cr⟩ τ)) Br := by
  let red : LtiRealization r m p := ⟨Ar, Br, Cr⟩
  let Qtau : Matrix n n ℝ := observabilityGramianTau full τ
  let Ytau : Matrix n r ℝ := crossObservabilityGramianTau full red τ
  let Qrtau : Matrix r r ℝ := observabilityGramianTau red τ
  have heq : (fun Br' : Matrix r m ℝ ↦ costJ full τ Ar Br' Cr) =
      fun Br' : Matrix r m ℝ ↦
        (full.Bᵀ * Qtau * full.B).trace +
          ((2 : ℝ) * (full.Bᵀ * Ytau * Br').trace + (Br'ᵀ * Qrtau * Br').trace) := by
    funext Br'
    have hY : crossObservabilityGramianTau full ⟨Ar, Br', Cr⟩ τ = Ytau := rfl
    have hQ : observabilityGramianTau ⟨Ar, Br', Cr⟩ τ = Qrtau := rfl
    rw [costJ_eq_trace_observability, hY, hQ, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq]
  let Llin : OpCLM (Matrix r m ℝ) ℝ :=
    (2 : ℝ) • ((traceCLM m).comp (mulLeftCLM (full.Bᵀ * Ytau)))
  have h2 : HasFDerivAt (fun Br' : Matrix r m ℝ ↦ (2 : ℝ) * (full.Bᵀ * Ytau * Br').trace)
      Llin Br := Llin.hasFDerivAt
  have h3 := (traceCLM m).hasFDerivAt.comp Br
    ((mulBilinCLM m r m).hasFDerivAt_of_bilinear
      ((mulRightCLM Qrtau).comp (transposeCLM r m)).hasFDerivAt (idMatCLM r m).hasFDerivAt)
  have hsum := (h2.add h3).const_add ((full.Bᵀ * Qtau * full.B).trace : ℝ)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change _ = ((gradCostB full red τ)ᵀ * Δ).trace
  have hQr_symm : Qrtauᵀ = Qrtau := isSymm_observabilityGramianTau red τ
  simp only [Llin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, traceCLM_apply, mulLeftCLM_apply,
    mulRightCLM_apply, transposeCLM_apply, mulBilinCLM_apply, idMatCLM_apply,
    smul_eq_mul, gradCostB_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add]
  have htr3 : (Δᵀ * Qrtau * Br).trace = (Brᵀ * Qrtau * Δ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQr_symm, Matrix.mul_assoc]
  rw [show observabilityGramianTau red τ = Qrtau from rfl,
    show crossObservabilityGramianTau full red τ = Ytau from rfl, htr3, hQr_symm]
  simp only [Matrix.mul_assoc]
  ring

/-- **Fréchet derivative of `J` with respect to `A_r`** (`\ref{GradA}`, Theorem 1) for any
solutions `P_r, X` of `\ref{Extra Lyapunov Equation}` and `\ref{Extra Sylvester Equation}` with
`P_r.IsSymm`. -/
theorem hasFDerivAt_costJ_A {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * Arᵀ + Ar * Pr + Br * Brᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + Ar * Xᵀ + Br * full.Bᵀ = 0) :
    HasFDerivAt (fun Ar' : Matrix r r ℝ ↦ costJ full τ Ar' Br Cr)
      (frobeniusInnerCLM (gradCostA full ⟨Ar, Br, Cr⟩ τ Pr X)) Ar := by
  let red : LtiRealization r m p := ⟨Ar, Br, Cr⟩
  let Y : Matrix r r ℝ → Matrix n r ℝ :=
    fun M ↦ crossObservabilityGramianTau full ⟨M, Br, Cr⟩ τ
  let Qr : Matrix r r ℝ → Matrix r r ℝ :=
    fun M ↦ observabilityGramianTau ⟨M, Br, Cr⟩ τ
  let E : Matrix r r ℝ → Matrix r r ℝ := fun M ↦ NormedSpace.exp (τ • M)
  let Et : Matrix r r ℝ → Matrix r r ℝ := fun M ↦ NormedSpace.exp (τ • Mᵀ)
  have hY_diff : DifferentiableAt ℝ Y Ar :=
    differentiable_crossObservabilityGramianTau full Br Cr τ Ar
  have hQr_diff : DifferentiableAt ℝ Qr Ar :=
    differentiable_observabilityGramianTau Br Cr τ Ar
  let DY : OpCLM (Matrix r r ℝ) (Matrix n r ℝ) := fderiv ℝ Y Ar
  let DQr : OpCLM (Matrix r r ℝ) (Matrix r r ℝ) := fderiv ℝ Qr Ar
  have hY_fderiv : HasFDerivAt Y DY Ar := hY_diff.hasFDerivAt
  have hQr_fderiv : HasFDerivAt Qr DQr Ar := hQr_diff.hasFDerivAt
  let smulTauCLM : OpCLM (Matrix r r ℝ) (Matrix r r ℝ) := τ • idMatCLM r r
  have hE_fderiv : HasFDerivAt E ((TauCeti.expFDeriv ℝ (τ • Ar)).comp smulTauCLM) Ar :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (τ • Ar)).comp Ar smulTauCLM.hasFDerivAt
  have hEt_eq : Et = fun M ↦ (E M)ᵀ := by
    funext M; dsimp only [E, Et]; rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  have hEt_fderiv : HasFDerivAt Et
      ((transposeCLM r r).comp ((TauCeti.expFDeriv ℝ (τ • Ar)).comp smulTauCLM)) Ar := by
    rw [hEt_eq]; exact (transposeCLM r r).hasFDerivAt.comp Ar hE_fderiv
  have hsylv_Y : ∀ Δ : Matrix r r ℝ,
      full.Aᵀ * DY Δ + DY Δ * Ar +
        (Y Ar * Δ + NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr) *
          (τ • matrixExpFrechetDeriv (τ • Ar) Δ)) = 0 := by
    intro Δ
    let ΦY : Matrix r r ℝ → Matrix n r ℝ := fun M ↦
      full.Aᵀ * Y M + (Y M * M + (-full.Cᵀ * Cr +
        NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr) * E M))
    have hΦY_zero : ΦY = 0 := by
      funext M
      have hs := cross_observability_sylvester full ⟨M, Br, Cr⟩ τ
      dsimp only [ΦY, Pi.zero_apply]; rw [← hs]; simp only [Matrix.neg_mul]; abel
    have h_mul1 := (mulLeftCLM full.Aᵀ).hasFDerivAt.comp Ar hY_fderiv
    have h_mul2 := (mulBilinCLM n r r).hasFDerivAt_of_bilinear hY_fderiv (idMatCLM r r).hasFDerivAt
    have h_mul3 := (mulLeftCLM (NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr))).hasFDerivAt.comp
      Ar hE_fderiv
    have hΦY_fderiv := h_mul1.add (h_mul2.add (h_mul3.const_add (-full.Cᵀ * Cr)))
    have hzero_fderiv : HasFDerivAt ΦY (0 : OpCLM (Matrix r r ℝ) (Matrix n r ℝ)) Ar := by
      rw [hΦY_zero]; exact hasFDerivAt_const (0 : Matrix n r ℝ) Ar
    have huniq := congrArg (fun L : OpCLM (Matrix r r ℝ) (Matrix n r ℝ) ↦ L Δ)
      (hΦY_fderiv.unique hzero_fderiv)
    simp only [smulTauCLM, add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply,
      mulLeftCLM_apply, mulBilinCLM_apply, idMatCLM_apply] at huniq
    rw [map_smul, ← matrixExpFrechetDeriv_eq_expFDeriv] at huniq
    rw [← huniq]; simp only [Matrix.mul_assoc]; abel
  have hlyap_Q : ∀ Δ : Matrix r r ℝ,
      Arᵀ * DQr Δ + DQr Δ * Ar +
        (Δᵀ * Qr Ar + Qr Ar * Δ -
          (τ • matrixExpFrechetDeriv (τ • Ar) Δ)ᵀ * (Crᵀ * Cr) * E Ar -
          Et Ar * (Crᵀ * Cr) * (τ • matrixExpFrechetDeriv (τ • Ar) Δ)) = 0 := by
    intro Δ
    let ΦQ : Matrix r r ℝ → Matrix r r ℝ := fun M ↦
      Mᵀ * Qr M + Qr M * M + Crᵀ * Cr - Et M * (Crᵀ * Cr) * E M
    have hΦQ_zero : ΦQ = 0 := funext fun M ↦ reduced_observability_lyapunov ⟨M, Br, Cr⟩ τ
    have h_t1 := (mulBilinCLM r r r).hasFDerivAt_of_bilinear
      (transposeCLM r r).hasFDerivAt hQr_fderiv
    have h_t2 := (mulBilinCLM r r r).hasFDerivAt_of_bilinear hQr_fderiv (idMatCLM r r).hasFDerivAt
    have h_t3 := (mulBilinCLM r r r).hasFDerivAt_of_bilinear
      ((mulRightCLM (Crᵀ * Cr)).hasFDerivAt.comp Ar hEt_fderiv) hE_fderiv
    have hΦQ_fderiv := ((h_t1.add h_t2).add_const (Crᵀ * Cr)).sub h_t3
    have hzero_fderiv : HasFDerivAt ΦQ (0 : OpCLM (Matrix r r ℝ) (Matrix r r ℝ)) Ar := by
      rw [hΦQ_zero]; exact hasFDerivAt_const (0 : Matrix r r ℝ) Ar
    have huniq := congrArg (fun L : OpCLM (Matrix r r ℝ) (Matrix r r ℝ) ↦ L Δ)
      (hΦQ_fderiv.unique hzero_fderiv)
    simp only [smulTauCLM, sub_apply, add_apply, zero_apply, smul_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      mulRightCLM_apply, transposeCLM_apply, mulBilinCLM_apply, idMatCLM_apply] at huniq
    rw [map_smul, ← matrixExpFrechetDeriv_eq_expFDeriv] at huniq
    rw [← huniq]; simp only [Matrix.mul_assoc]; abel
  have hJ_eq : (fun Ar' : Matrix r r ℝ ↦ costJ full τ Ar' Br Cr) =
      fun Ar' : Matrix r r ℝ ↦
        (full.Bᵀ * observabilityGramianTau full τ * full.B).trace +
          ((2 : ℝ) * (full.Bᵀ * Y Ar' * Br).trace + (Brᵀ * Qr Ar' * Br).trace) := by
    funext Ar'
    rw [costJ_eq_trace_observability, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hJ_eq]
  let LY : OpCLM (Matrix n r ℝ) ℝ :=
    (2 : ℝ) • ((traceCLM m).comp ((mulRightCLM Br).comp (mulLeftCLM full.Bᵀ)))
  have h2 : HasFDerivAt (fun Ar' : Matrix r r ℝ ↦ (2 : ℝ) * (full.Bᵀ * Y Ar' * Br).trace)
      (LY.comp DY) Ar := LY.hasFDerivAt.comp Ar hY_fderiv
  let LQr : OpCLM (Matrix r r ℝ) ℝ :=
    (traceCLM m).comp ((mulRightCLM Br).comp (mulLeftCLM Brᵀ))
  have h3 : HasFDerivAt (fun Ar' : Matrix r r ℝ ↦ (Brᵀ * Qr Ar' * Br).trace)
      (LQr.comp DQr) Ar := LQr.hasFDerivAt.comp Ar hQr_fderiv
  refine ((h2.add h3).const_add
    ((full.Bᵀ * observabilityGramianTau full τ * full.B).trace : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [LY, LQr, add_apply, smul_apply, ContinuousLinearMap.comp_apply, traceCLM_apply,
    mulLeftCLM_apply, mulRightCLM_apply, smul_eq_mul]
  have hdual1 := trace_sylvester_duality (hsylv_Y Δ) hX
  have hdual2 := trace_sylvester_duality (hlyap_Q Δ) hPr
  have htr_Y : (full.Bᵀ * DY Δ * Br).trace = (Br * full.Bᵀ * DY Δ).trace := by
    rw [Matrix.trace_mul_comm (full.Bᵀ * DY Δ) Br, ← Matrix.mul_assoc]
  have htr_Q : (Brᵀ * DQr Δ * Br).trace = (Br * Brᵀ * DQr Δ).trace := by
    rw [Matrix.trace_mul_comm (Brᵀ * DQr Δ) Br, ← Matrix.mul_assoc]
  rw [htr_Y, htr_Q, ← hdual1, ← hdual2]
  set DE : Matrix r r ℝ := τ • matrixExpFrechetDeriv (τ • Ar) Δ
  have hQsym : (Qr Ar)ᵀ = Qr Ar := isSymm_observabilityGramianTau red τ
  have htermA : ((Y Ar * Δ + NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr) * DE) * Xᵀ).trace =
      ((Xᵀ * Y Ar) * Δ).trace +
        ((Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr) * DE).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
    have ha : (Y Ar * Δ * Xᵀ).trace = (Xᵀ * Y Ar * Δ).trace := by
      rw [Matrix.trace_mul_comm (Y Ar * Δ) Xᵀ, ← Matrix.mul_assoc]
    have hb : (NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr) * DE * Xᵀ).trace =
        (Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr * DE).trace := by
      rw [Matrix.trace_mul_comm (NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * Cr) * DE) Xᵀ]
      simp only [Matrix.mul_assoc]
    rw [ha, hb]
  have htermB : ((Δᵀ * Qr Ar + Qr Ar * Δ - DEᵀ * (Crᵀ * Cr) * E Ar -
        Et Ar * (Crᵀ * Cr) * DE) * Pr).trace =
      (2 : ℝ) * ((Pr * Qr Ar) * Δ).trace -
        (2 : ℝ) * ((Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr) * DE).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add]
    have hq1 : (Δᵀ * Qr Ar * Pr).trace = (Pr * Qr Ar * Δ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hQsym, hPr_symm, Matrix.mul_assoc]
    have hq2 : (Qr Ar * Δ * Pr).trace = (Pr * Qr Ar * Δ).trace := by
      rw [Matrix.trace_mul_comm (Qr Ar * Δ) Pr, ← Matrix.mul_assoc]
    have he1 : (DEᵀ * (Crᵀ * Cr) * E Ar * Pr).trace =
        (Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr * DE).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPr_symm]
      have hEtE : (E Ar)ᵀ = NormedSpace.exp (τ • Arᵀ) := by
        dsimp only [E]; rw [← Matrix.transpose_smul, Matrix.exp_transpose]
      rw [hEtE]; simp only [Matrix.mul_assoc]
    have he2 : (Et Ar * (Crᵀ * Cr) * DE * Pr).trace =
        (Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr * DE).trace := by
      rw [Matrix.trace_mul_comm (Et Ar * (Crᵀ * Cr) * DE) Pr]
      simp only [Et, Matrix.mul_assoc]
    rw [hq1, hq2, he1, he2]; ring
  rw [htermA, htermB]
  have hS : (2 : ℝ) * ((Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr) * DE).trace -
      (2 : ℝ) * ((Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr) * DE).trace =
      (2 : ℝ) *
        (τ * ((matrixExpFrechetDeriv (τ • Ar) (matrixS_tau full red τ Pr X)) * Δ).trace) := by
    have hS_eq : Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr -
        Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr = matrixS_tau full red τ Pr X := rfl
    rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, hS_eq]
    dsimp only [DE]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_matrixExpFrechetDeriv (τ • Ar) (matrixS_tau full red τ Pr X) Δ]
  have hrearr :
      (2 : ℝ) * (((Xᵀ * Y Ar) * Δ).trace +
          ((Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr) * DE).trace) +
        ((2 : ℝ) * ((Pr * Qr Ar) * Δ).trace -
          (2 : ℝ) * ((Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr) * DE).trace) =
      (2 : ℝ) * ((Xᵀ * Y Ar) * Δ).trace + (2 : ℝ) * ((Pr * Qr Ar) * Δ).trace +
        ((2 : ℝ) * ((Xᵀ * NormedSpace.exp (τ • full.Aᵀ) * full.Cᵀ * Cr) * DE).trace -
          (2 : ℝ) * ((Pr * NormedSpace.exp (τ • Arᵀ) * Crᵀ * Cr) * DE).trace) := by ring
  change _ = ((gradCostA full red τ Pr X)ᵀ * Δ).trace
  rw [hrearr, hS]
  simp only [gradCostA_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hYeq : crossObservabilityGramianTau full red τ = Y Ar := rfl
  have hQeq : observabilityGramianTau red τ = Qr Ar := rfl
  rw [hYeq, hQeq, hQsym, hPr_symm.eq]; ring

/-- Canonical Hurwitz specialization of Theorem 1 (`\ref{GradA}`): when `full.A` and `Ar` are
Hurwitz stable, `P_r = lyapunovGramian Ar Br` and `X = sylvesterCrossGramian full.A Ar full.B Br`
are constructed canonically without extra matrix hypotheses. -/
theorem hasFDerivAt_costJ_A_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable) (τ : ℝ)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    HasFDerivAt (fun Ar' : Matrix r r ℝ ↦ costJ full τ Ar' Br Cr)
      (frobeniusInnerCLM
        (gradCostA full ⟨Ar, Br, Cr⟩ τ (lyapunovGramian Ar Br)
          (sylvesterCrossGramian full.A Ar full.B Br)))
      Ar :=
  hasFDerivAt_costJ_A full τ Ar Br Cr
    (lyapunovGramian_eq_zero hAr Br)
    (isSymm_lyapunovGramian Ar Br)
    (sylvesterCrossGramian_eq_zero hA hAr full.B Br)

private lemma hasFDerivAt_prod_of_partial {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E × F → G} {x₀ : E} {y₀ : F}
    {Dx : E →L[ℝ] G} {Dy : F →L[ℝ] G}
    (hdiff : DifferentiableAt ℝ φ (x₀, y₀))
    (hx : HasFDerivAt (fun x ↦ φ (x, y₀)) Dx x₀)
    (hy : HasFDerivAt (fun y ↦ φ (x₀, y)) Dy y₀) :
    HasFDerivAt φ
      (Dx.comp (ContinuousLinearMap.fst ℝ E F) + Dy.comp (ContinuousLinearMap.snd ℝ E F))
      (x₀, y₀) := by
  set D := fderiv ℝ φ (x₀, y₀)
  have hD : HasFDerivAt φ D (x₀, y₀) := hdiff.hasFDerivAt
  have hinl : HasFDerivAt (fun x : E ↦ (x, y₀)) (ContinuousLinearMap.inl ℝ E F) x₀ := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
  have hinr : HasFDerivAt (fun y : F ↦ (x₀, y)) (ContinuousLinearMap.inr ℝ E F) y₀ := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)
  have hDx : D.comp (ContinuousLinearMap.inl ℝ E F) = Dx := (hD.comp x₀ hinl).unique hx
  have hDy : D.comp (ContinuousLinearMap.inr ℝ E F) = Dy := (hD.comp y₀ hinr).unique hy
  refine hD.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have huv : p = ContinuousLinearMap.inl ℝ E F p.1 + ContinuousLinearMap.inr ℝ E F p.2 := by
    ext <;> simp
  conv_lhs => rw [huv]
  rw [map_add]
  simp [← hDx, ← hDy]

private lemma differentiable_mul_mat {E a b c : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite a] [Fintype b] [Finite c]
    {f : E → Matrix a b ℝ} {g : E → Matrix b c ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x ↦ f x * g x) := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite c
  exact ((contDiff_mul_matrix a b c).differentiable one_ne_zero).comp (hf.prodMk hg)

private lemma differentiable_crossObservabilityGramianTau_joint {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Finite m]
    (full : LtiRealization n m p) (τ : ℝ) :
    Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      crossObservabilityGramianTau full ⟨θ.1, θ.2.1, θ.2.2⟩ τ) := by
  let _ := Fintype.ofFinite m
  have hC : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      full.Cᵀ * q.1.2.2) :=
    (mulLeftCLM full.Cᵀ).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have h1 : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      NormedSpace.exp (q.2 • full.Aᵀ) * (full.Cᵀ * q.1.2.2)) :=
    (contDiff_mul_matrix n n r).comp
      (((contDiff_exp_matrix n).comp (contDiff_snd.smul contDiff_const)).prodMk hC)
  have h2 : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      NormedSpace.exp (q.2 • q.1.1)) :=
    (contDiff_exp_matrix r).comp (contDiff_snd.smul (contDiff_fst.comp contDiff_fst))
  have hmat : ContDiff ℝ 1 (Function.uncurry fun
      (θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) (t : ℝ) ↦
      NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * θ.2.2) * NormedSpace.exp (t • θ.1)) :=
    (contDiff_mul_matrix n r r).comp (h1.prodMk h2)
  exact (differentiable_parametric_intervalIntegral hmat 0 τ).neg

private lemma differentiable_observabilityGramianTau_joint {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype p] [Finite m] (τ : ℝ) :
    Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      observabilityGramianTau ⟨θ.1, θ.2.1, θ.2.2⟩ τ) := by
  let _ := Fintype.ofFinite m
  have hAr : ContDiff ℝ 1
      (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hCr : ContDiff ℝ 1
      (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦ q.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have htr : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      NormedSpace.exp (q.2 • q.1.1ᵀ)) :=
    (contDiff_exp_matrix r).comp (contDiff_snd.smul ((transposeCLM r r).contDiff.comp hAr))
  have hCC : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      q.1.2.2ᵀ * q.1.2.2) :=
    (contDiff_mul_matrix r p r).comp (((transposeCLM p r).contDiff.comp hCr).prodMk hCr)
  have hmid : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      NormedSpace.exp (q.2 • q.1.1ᵀ) * (q.1.2.2ᵀ * q.1.2.2)) :=
    (contDiff_mul_matrix r r r).comp (htr.prodMk hCC)
  have hright : ContDiff ℝ 1 (fun q : (Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) × ℝ ↦
      NormedSpace.exp (q.2 • q.1.1)) :=
    (contDiff_exp_matrix r).comp (contDiff_snd.smul hAr)
  have hmat : ContDiff ℝ 1 (Function.uncurry fun
      (θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ) (t : ℝ) ↦
      NormedSpace.exp (t • θ.1ᵀ) * (θ.2.2ᵀ * θ.2.2) * NormedSpace.exp (t • θ.1)) :=
    (contDiff_mul_matrix r r r).comp (hmid.prodMk hright)
  have heq : (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      observabilityGramianTau ⟨θ.1, θ.2.1, θ.2.2⟩ τ) =
      fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
        ∫ t in (0 : ℝ)..τ,
          NormedSpace.exp (t • θ.1ᵀ) * (θ.2.2ᵀ * θ.2.2) * NormedSpace.exp (t • θ.1) :=
    funext fun θ ↦ observabilityGramianTau_eq_opIntegral θ.1 θ.2.1 θ.2.2 τ
  rw [heq]
  exact differentiable_parametric_intervalIntegral hmat 0 τ

private lemma differentiable_costJ_joint {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ) :
    Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      costJ full τ θ.1 θ.2.1 θ.2.2) := by
  have heq : (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      costJ full τ θ.1 θ.2.1 θ.2.2) =
      fun θ ↦ (full.Bᵀ * observabilityGramianTau full τ * full.B).trace +
        ((2 : ℝ) *
          (full.Bᵀ * crossObservabilityGramianTau full ⟨θ.1, θ.2.1, θ.2.2⟩ τ * θ.2.1).trace +
          (θ.2.1ᵀ * observabilityGramianTau ⟨θ.1, θ.2.1, θ.2.2⟩ τ * θ.2.1).trace) := by
    funext θ
    rw [costJ_eq_trace_observability, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq]
  have hBr : Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ θ.2.1) :=
    differentiable_fst.comp differentiable_snd
  have hY : Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      crossObservabilityGramianTau full ⟨θ.1, θ.2.1, θ.2.2⟩ τ) :=
    differentiable_crossObservabilityGramianTau_joint full τ
  have hQ : Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      observabilityGramianTau ⟨θ.1, θ.2.1, θ.2.2⟩ τ) :=
    differentiable_observabilityGramianTau_joint τ
  have hterm1 : Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      (2 : ℝ) * (full.Bᵀ * crossObservabilityGramianTau full ⟨θ.1, θ.2.1, θ.2.2⟩ τ *
        θ.2.1).trace) := by
    refine Differentiable.const_mul ?_ 2
    refine (traceCLM m).differentiable.comp ?_
    exact differentiable_mul_mat ((mulLeftCLM full.Bᵀ).differentiable.comp hY) hBr
  have hterm2 : Differentiable ℝ (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦
      (θ.2.1ᵀ * observabilityGramianTau ⟨θ.1, θ.2.1, θ.2.2⟩ τ * θ.2.1).trace) := by
    refine (traceCLM m).differentiable.comp ?_
    exact differentiable_mul_mat
      (differentiable_mul_mat ((transposeCLM r m).differentiable.comp hBr) hQ) hBr
  exact (differentiable_const _).add (hterm1.add hterm2)

/-- Joint Fréchet differentiability of `(Ar, Br, Cr) ↦ costJ full τ Ar Br Cr` on the product
parameter space `Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ` (Theorem 1). -/
theorem hasFDerivAt_costJ_joint {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * Arᵀ + Ar * Pr + Br * Brᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + Ar * Xᵀ + Br * full.Bᵀ = 0) :
    HasFDerivAt
      (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ costJ full τ θ.1 θ.2.1 θ.2.2)
      ((frobeniusInnerCLM (gradCostA full ⟨Ar, Br, Cr⟩ τ Pr X)).comp
          (ContinuousLinearMap.fst ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ)) +
        ((frobeniusInnerCLM (gradCostB full ⟨Ar, Br, Cr⟩ τ)).comp
            ((ContinuousLinearMap.fst ℝ (Matrix r m ℝ) (Matrix p r ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ))) +
          (frobeniusInnerCLM (gradCostC full ⟨Ar, Br, Cr⟩ τ)).comp
            ((ContinuousLinearMap.snd ℝ (Matrix r m ℝ) (Matrix p r ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ)))))
      (Ar, Br, Cr) := by
  have hdiff_all := differentiable_costJ_joint (r := r) full τ
  have hconstAr : Differentiable ℝ (fun _ : Matrix r m ℝ × Matrix p r ℝ ↦ Ar) :=
    differentiable_const Ar
  have hBC := hasFDerivAt_prod_of_partial
    ((hdiff_all.comp (hconstAr.prodMk differentiable_id)) (Br, Cr))
    (hasFDerivAt_costJ_B full τ Ar Br Cr) (hasFDerivAt_costJ_C full τ Ar Br Cr)
  refine (hasFDerivAt_prod_of_partial (hdiff_all (Ar, (Br, Cr)))
    (hasFDerivAt_costJ_A full τ Ar Br Cr hPr hPr_symm hX) hBC).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dA, dB, dC⟩ ↦ ?_)
  simp only [add_apply]; rfl

/-- Canonical Hurwitz specialization of `hasFDerivAt_costJ_joint`. -/
theorem hasFDerivAt_costJ_joint_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable) (τ : ℝ)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    HasFDerivAt
      (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ costJ full τ θ.1 θ.2.1 θ.2.2)
      ((frobeniusInnerCLM
          (gradCostA full ⟨Ar, Br, Cr⟩ τ (lyapunovGramian Ar Br)
            (sylvesterCrossGramian full.A Ar full.B Br))).comp
          (ContinuousLinearMap.fst ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ)) +
        ((frobeniusInnerCLM (gradCostB full ⟨Ar, Br, Cr⟩ τ)).comp
            ((ContinuousLinearMap.fst ℝ (Matrix r m ℝ) (Matrix p r ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ))) +
          (frobeniusInnerCLM (gradCostC full ⟨Ar, Br, Cr⟩ τ)).comp
            ((ContinuousLinearMap.snd ℝ (Matrix r m ℝ) (Matrix p r ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Matrix r r ℝ) (Matrix r m ℝ × Matrix p r ℝ)))))
      (Ar, Br, Cr) :=
  hasFDerivAt_costJ_joint full τ Ar Br Cr
    (lyapunovGramian_eq_zero hAr Br)
    (isSymm_lyapunovGramian Ar Br)
    (sylvesterCrossGramian_eq_zero hA hAr full.B Br)

/-- Nondegeneracy of the Frobenius inner product functional: `frobeniusInnerCLM G = 0 → G = 0`. -/
theorem eq_zero_of_frobeniusInnerCLM_eq_zero {a b : Type*} [Fintype a] [Fintype b]
    {G : Matrix a b ℝ} (hG : frobeniusInnerCLM G = 0) : G = 0 := by
  have htr : (Gᵀ * G).trace = 0 := by
    have h0 := congrArg (fun L : Matrix a b ℝ →L[ℝ] ℝ ↦ L G) hG
    simpa [frobeniusInnerCLM_apply] using h0
  change (∑ j : b, (Gᵀ * G) j j) = 0 at htr
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at htr
  have hsum_j : ∀ j ∈ (Finset.univ : Finset b), (∑ i : a, G i j * G i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (G i j)).mp htr
  ext i j
  have hsum_i : ∀ i ∈ (Finset.univ : Finset a), G i j * G i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ mul_self_nonneg (G i' j)).mp
      (hsum_j j (Finset.mem_univ j))
  exact mul_self_eq_zero.mp (hsum_i i (Finset.mem_univ i))

/-- **First-order necessary conditions without diagonalizability** (Remark 1, `\ref{Remark 1}`):
at any local minimizer `(Ar, Br, Cr)` of `costJ` — with no diagonalizability assumption on `Ar` —
all three gradients `gradCostA`, `gradCostB`, and `gradCostC` vanish. -/
theorem gradCost_eq_zero_of_isLocalMin {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} {τ : ℝ}
    {Ar : Matrix r r ℝ} {Br : Matrix r m ℝ} {Cr : Matrix p r ℝ}
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hmin : IsLocalMin
      (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ costJ full τ θ.1 θ.2.1 θ.2.2)
      (Ar, Br, Cr))
    (hPr : Pr * Arᵀ + Ar * Pr + Br * Brᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + Ar * Xᵀ + Br * full.Bᵀ = 0) :
    gradCostA full ⟨Ar, Br, Cr⟩ τ Pr X = 0 ∧
      gradCostB full ⟨Ar, Br, Cr⟩ τ = 0 ∧
      gradCostC full ⟨Ar, Br, Cr⟩ τ = 0 := by
  have hzero := hmin.hasFDerivAt_eq_zero (hasFDerivAt_costJ_joint full τ Ar Br Cr hPr hPr_symm hX)
  have hzero_apply : ∀ θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ,
      frobeniusInnerCLM (gradCostA full ⟨Ar, Br, Cr⟩ τ Pr X) θ.1 +
        (frobeniusInnerCLM (gradCostB full ⟨Ar, Br, Cr⟩ τ) θ.2.1 +
          frobeniusInnerCLM (gradCostC full ⟨Ar, Br, Cr⟩ τ) θ.2.2) = 0 :=
    fun θ ↦ ContinuousLinearMap.ext_iff.mp hzero θ
  refine ⟨eq_zero_of_frobeniusInnerCLM_eq_zero ?_, eq_zero_of_frobeniusInnerCLM_eq_zero ?_,
    eq_zero_of_frobeniusInnerCLM_eq_zero ?_⟩
  · ext dA; simpa using hzero_apply (dA, 0, 0)
  · ext dB; simpa using hzero_apply (0, dB, 0)
  · ext dC; simpa using hzero_apply (0, 0, dC)

/-- Canonical Hurwitz specialization of Remark 1 (`\ref{Remark 1}`): at any local minimizer
`(Ar, Br, Cr)` with `full.A` and `Ar` Hurwitz stable, `gradCostA` (with canonical Gramians),
`gradCostB`, and `gradCostC` vanish without diagonalizability of `Ar`. -/
theorem gradCost_eq_zero_of_isLocalMin_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable) {τ : ℝ}
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable) {Br : Matrix r m ℝ} {Cr : Matrix p r ℝ}
    (hmin : IsLocalMin
      (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ costJ full τ θ.1 θ.2.1 θ.2.2)
      (Ar, Br, Cr)) :
    gradCostA full ⟨Ar, Br, Cr⟩ τ (lyapunovGramian Ar Br)
        (sylvesterCrossGramian full.A Ar full.B Br) = 0 ∧
      gradCostB full ⟨Ar, Br, Cr⟩ τ = 0 ∧
      gradCostC full ⟨Ar, Br, Cr⟩ τ = 0 :=
  gradCost_eq_zero_of_isLocalMin hmin
    (lyapunovGramian_eq_zero hAr Br)
    (isSymm_lyapunovGramian Ar Br)
    (sylvesterCrossGramian_eq_zero hA hAr full.B Br)

/-- Global `H_{2,\tau}` optimality implies vanishing of all three closed-form gradients (Remark 1),
without assuming diagonalizability of `red.A`. -/
theorem gradCost_eq_zero_of_isH2TauOptimal {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} {τ : ℝ} (hτ : 0 ≤ τ) {red : LtiRealization r m p}
    (hopt : IsH2TauOptimal full τ red)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0) :
    gradCostA full red τ Pr X = 0 ∧
      gradCostB full red τ = 0 ∧
      gradCostC full red τ = 0 := by
  have hle := (isH2TauOptimal_iff_forall_costJ_le full red hτ).mp hopt
  have hmin : IsLocalMin
      (fun θ : Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ ↦ costJ full τ θ.1 θ.2.1 θ.2.2)
      (red.A, red.B, red.C) :=
    Filter.Eventually.of_forall fun θ ↦ hle θ.1 θ.2.1 θ.2.2
  exact gradCost_eq_zero_of_isLocalMin hmin hPr hPr_symm hX

end GradientTheorems

/-! ### 4. State-Space Similarity Invariance and Overparametrization Gauge (Remark 2) -/

section SimilarityInvariance

/-- State-space `GL_n(ℝ)` similarity invariance of the impulse response:
`impulseResponse (sys.transform T) t = impulseResponse sys t`. -/
theorem impulseResponse_transform {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) (t : ℝ) :
    impulseResponse (sys.transform T) t = impulseResponse sys t := by
  rw [impulseResponse_def, impulseResponse_def, LtiRealization.transform_A,
    LtiRealization.transform_B, LtiRealization.transform_C]
  have hsmul : t • ((T : Matrix n n ℝ) * sys.A * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)) =
      (T : Matrix n n ℝ) * (t • sys.A) * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hexp : NormedSpace.exp
      ((T : Matrix n n ℝ) * (t • sys.A) * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)) =
      (T : Matrix n n ℝ) * NormedSpace.exp (t • sys.A) *
        ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) :=
    NormedSpace.exp_units_conj T (t • sys.A)
  rw [hsmul, hexp]
  have hinvL : ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) * (T : Matrix n n ℝ) = 1 :=
    Units.inv_mul T
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ), hinvL, Matrix.one_mul,
    ← Matrix.mul_assoc ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ), hinvL, Matrix.one_mul]

/-- State-space `GL_r(ℝ)` similarity invariance of `h2TauNormSq (full.errorRealization red) τ`. -/
theorem h2TauNormSq_errorRealization_transform {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    (T : (Matrix r r ℝ)ˣ) (τ : ℝ) :
    h2TauNormSq (full.errorRealization (red.transform T)) τ =
      h2TauNormSq (full.errorRealization red) τ := by
  rw [h2TauNormSq_def, h2TauNormSq_def, fnH2TauNormSq_def, fnH2TauNormSq_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [impulseResponse_errorRealization, impulseResponse_errorRealization,
    impulseResponse_transform]

/-- State-space `GL_r(ℝ)` similarity invariance of `h2TauNorm (full.errorRealization red) τ`. -/
theorem h2TauNorm_errorRealization_transform {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    (T : (Matrix r r ℝ)ˣ) (τ : ℝ) :
    h2TauNorm (full.errorRealization (red.transform T)) τ =
      h2TauNorm (full.errorRealization red) τ := by
  rw [h2TauNorm_def, h2TauNorm_def, fnH2TauNorm_def, fnH2TauNorm_def, ← h2TauNormSq_def,
    ← h2TauNormSq_def, h2TauNormSq_errorRealization_transform]

/-- State-space `GL_r(ℝ)` similarity invariance of the optimization objective `costJ`
(Remark 2, `\ref{Remark 2}`). -/
theorem costJ_transform {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    (T : (Matrix r r ℝ)ˣ) (τ : ℝ) :
    costJ full τ (red.transform T).A (red.transform T).B (red.transform T).C =
      costJ full τ red.A red.B red.C := by
  rw [costJ_def, costJ_def]
  exact h2TauNormSq_errorRealization_transform full red T τ

/-- Global `H_{2,\tau}` optimality is invariant under state-space `GL_r(ℝ)` similarity
transformations `red.transform T` (Remark 2). -/
theorem isH2TauOptimal_transform_iff {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    (T : (Matrix r r ℝ)ˣ) (τ : ℝ) :
    IsH2TauOptimal full τ (red.transform T) ↔ IsH2TauOptimal full τ red := by
  simp only [IsH2TauOptimal_def, h2TauNorm_errorRealization_transform]

private def expUnit {r : Type*} [Fintype r] [DecidableEq r] (K : Matrix r r ℝ) :
    (Matrix r r ℝ)ˣ where
  val := NormedSpace.exp K
  inv := NormedSpace.exp (-K)
  val_inv := by
    let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
    rw [← Matrix.exp_add_of_commute K (-K) (Commute.refl K).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
    rw [← Matrix.exp_add_of_commute (-K) K (Commute.refl K).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

private lemma hasDerivAt_exp_line_op (r : Type*) [Fintype r] [DecidableEq r]
    (K : Matrix r r ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K)) K 0 := by
  simpa using hasDerivAt_exp_smul_op r K 0

/-- **Overparametrization / commutator gauge identity** (Remark 2, `\ref{Remark 2}`):
for every reduced realization `red` and Lyapunov/Sylvester solutions `(Pr, X)`, the
`r²`-dimensional `GL_r(ℝ)` gauge symmetry enforces the exact commutator identity
`A_r (∇_{A_r} J)ᵀ - (∇_{A_r} J)ᵀ A_r + B_r (∇_{B_r} J)ᵀ - (∇_{C_r} J)ᵀ C_r = 0`,
reducing the independent stationarity equations from `r² + r(m + p)` to `r(m + p)`. -/
theorem gradCost_commutator_gauge {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0) :
    red.A * (gradCostA full red τ Pr X)ᵀ - (gradCostA full red τ Pr X)ᵀ * red.A +
      red.B * (gradCostB full red τ)ᵀ - (gradCostC full red τ)ᵀ * red.C = 0 := by
  set GA := gradCostA full red τ Pr X
  set GB := gradCostB full red τ
  set GC := gradCostC full red τ
  set M : Matrix r r ℝ := red.A * GAᵀ - GAᵀ * red.A + red.B * GBᵀ - GCᵀ * red.C
  suffices hM : Mᵀ = 0 by
    have htr := congrArg Matrix.transpose hM
    simpa [M] using htr
  refine eq_zero_of_frobeniusInnerCLM_eq_zero ?_
  ext K
  change ((Mᵀ)ᵀ * K).trace = (0 : ℝ)
  rw [Matrix.transpose_transpose]
  let γ : ℝ → Matrix r r ℝ × Matrix r m ℝ × Matrix p r ℝ := fun s ↦
    ((red.transform (expUnit (s • K))).A,
      (red.transform (expUnit (s • K))).B,
      (red.transform (expUnit (s • K))).C)
  have hconst : (fun s : ℝ ↦ costJ full τ (γ s).1 (γ s).2.1 (γ s).2.2) =
      fun _ : ℝ ↦ costJ full τ red.A red.B red.C := by
    funext s
    exact costJ_transform full red (expUnit (s • K)) τ
  have hderiv_zero : HasDerivAt
      (fun s : ℝ ↦ costJ full τ (γ s).1 (γ s).2.1 (γ s).2.2) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 (costJ full τ red.A red.B red.C)
  have hpos : HasDerivAt (fun s : ℝ ↦ (expUnit (s • K) : Matrix r r ℝ)) K 0 :=
    hasDerivAt_exp_line_op r K
  have hneg : HasDerivAt
      (fun s : ℝ ↦ (((expUnit (s • K))⁻¹ : (Matrix r r ℝ)ˣ) : Matrix r r ℝ)) (-K) 0 := by
    rw [show (fun s : ℝ ↦ (((expUnit (s • K))⁻¹ : (Matrix r r ℝ)ˣ) : Matrix r r ℝ)) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-K)) from funext fun s ↦ by rw [smul_neg]; rfl]
    exact hasDerivAt_exp_line_op r (-K)
  have hγA : HasDerivAt (fun s : ℝ ↦ (γ s).1) (K * red.A - red.A * K) 0 := by
    have hleft : HasDerivAt (fun s : ℝ ↦ (expUnit (s • K) : Matrix r r ℝ) * red.A)
        (K * red.A) 0 :=
      (hasDerivAt_mul_mat hpos (hasDerivAt_const 0 red.A)).congr_deriv (by simp)
    rw [show (fun s : ℝ ↦ (γ s).1) = fun s : ℝ ↦
      ((expUnit (s • K) : Matrix r r ℝ) * red.A) *
        (((expUnit (s • K))⁻¹ : (Matrix r r ℝ)ˣ) : Matrix r r ℝ)
      from funext fun s ↦ LtiRealization.transform_A red (expUnit (s • K))]
    exact (hasDerivAt_mul_mat hleft hneg).congr_deriv (by simp [expUnit, sub_eq_add_neg])
  have hγB : HasDerivAt (fun s : ℝ ↦ (γ s).2.1) (K * red.B) 0 := by
    rw [show (fun s : ℝ ↦ (γ s).2.1) = fun s : ℝ ↦ (expUnit (s • K) : Matrix r r ℝ) * red.B
      from funext fun s ↦ LtiRealization.transform_B red (expUnit (s • K))]
    exact (hasDerivAt_mul_mat hpos (hasDerivAt_const 0 red.B)).congr_deriv (by simp [expUnit])
  have hγC : HasDerivAt (fun s : ℝ ↦ (γ s).2.2) (-(red.C * K)) 0 := by
    rw [show (fun s : ℝ ↦ (γ s).2.2) =
      fun s : ℝ ↦ red.C * (((expUnit (s • K))⁻¹ : (Matrix r r ℝ)ˣ) : Matrix r r ℝ)
      from funext fun s ↦ LtiRealization.transform_C red (expUnit (s • K))]
    exact (hasDerivAt_mul_mat (hasDerivAt_const 0 red.C) hneg).congr_deriv
      (by simp [expUnit, Matrix.mul_neg])
  have hγ : HasDerivAt γ (K * red.A - red.A * K, K * red.B, -(red.C * K)) 0 :=
    hγA.prodMk (hγB.prodMk hγC)
  have hγ0 : γ 0 = (red.A, red.B, red.C) := by
    simp [γ, expUnit]
  have hJ0 := hasFDerivAt_costJ_joint full τ red.A red.B red.C hPr hPr_symm hX
  rw [← hγ0] at hJ0
  have hcomp := hJ0.comp_hasDerivAt 0 hγ
  have hval := hcomp.unique hderiv_zero
  change frobeniusInnerCLM GA (K * red.A - red.A * K) +
    (frobeniusInnerCLM GB (K * red.B) + frobeniusInnerCLM GC (-(red.C * K))) = 0 at hval
  simp only [frobeniusInnerCLM_apply] at hval
  have htrA : (GAᵀ * (K * red.A - red.A * K)).trace =
      (red.A * GAᵀ * K).trace - (GAᵀ * red.A * K).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm GAᵀ (K * red.A),
      Matrix.mul_assoc K red.A GAᵀ, Matrix.trace_mul_comm K (red.A * GAᵀ),
      Matrix.mul_assoc GAᵀ red.A K]
  have htrB : (GBᵀ * (K * red.B)).trace = (red.B * GBᵀ * K).trace := by
    rw [Matrix.trace_mul_comm GBᵀ (K * red.B), Matrix.mul_assoc K red.B GBᵀ,
      Matrix.trace_mul_comm K (red.B * GBᵀ)]
  have htrC : (GCᵀ * (-(red.C * K))).trace = -((GCᵀ * red.C * K).trace) := by
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  rw [htrA, htrB, htrC] at hval
  simpa [M, GA, GB, GC, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hval

/-- Canonical Hurwitz specialization of the commutator gauge identity
(`gradCost_commutator_gauge`). -/
theorem gradCost_commutator_gauge_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ) :
    red.A *
        (gradCostA full red τ (lyapunovGramian red.A red.B)
          (sylvesterCrossGramian full.A red.A full.B red.B))ᵀ -
      (gradCostA full red τ (lyapunovGramian red.A red.B)
        (sylvesterCrossGramian full.A red.A full.B red.B))ᵀ * red.A +
      red.B * (gradCostB full red τ)ᵀ - (gradCostC full red τ)ᵀ * red.C = 0 :=
  gradCost_commutator_gauge full red τ
    (lyapunovGramian_eq_zero hAr red.B)
    (isSymm_lyapunovGramian red.A red.B)
    (sylvesterCrossGramian_eq_zero hA hAr full.B red.B)

end SimilarityInvariance

end Papers.arxiv_2201_00662
