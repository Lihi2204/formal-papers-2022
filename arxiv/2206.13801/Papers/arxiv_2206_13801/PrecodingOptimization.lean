module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xie Xie, Chen He, Feifei Gao, Zhu Han, and Z. Jane Wang, "Joint Precoding for Active Intelligent
Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks",
arXiv:2206.13801 (v1), https://arxiv.org/abs/2206.13801. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2206_13801.ChannelAndSystem

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Linear Precoding Matrix Optimization for Active-ITS Downlink

Formalizes the linear precoding subproblem at the base station (BS) with fixed transmissive
coefficient matrix `Φ`, decoding matrices `U_k`, and auxiliary weight matrices `F_k`: the positive
semidefinite quadratic matrix `Q`, the convex WMMSE precoding objective `J(W)` and its equivalence
to the expanded MSE trace sum up to additive constants, the residual active-ITS power budget and
dual problem with combined power constraint, weak and strong duality under Slater's condition via
hyperplane separation, the Lagrangian `L(W, ε)` and augmented positive-definite matrix `Q̂(ε)`, the
closed-form KKT precoder `W_k(ε)`, antitone monotonicity of the bisection residual in `ε`, and the
supergradient property of the dual power residuals.

## Main declarations

* `precodingQuadMatrix`, `precodingQuadMatrix_isHermitian`, `precodingQuadMatrix_posSemidef`:
  positive semidefinite quadratic matrix `Q`.
* `precodingSubproblemObj`, `precodingSubproblemObj_convex`,
  `precodingSubproblemObj_eq_sum_mmse_trace_sub_const`, `precodingSubproblemObj_bddBelow_on_ball`,
  `precodingSubproblemObj_ge_neg_sum_trace`: WMMSE precoding objective `J(W)`.
* `itsResidualBudget`, `combinedPowerBudget`, `combinedPowerConstraint`: residual active-ITS
  budget and combined linear power bound.
* `precodingPrimalOptVal`, `precodingDualFn`, `precoding_weak_duality`,
  `precoding_strong_duality`: primal and dual value functions, weak duality, and strong duality
  under Slater's condition.
* `precodingAugQuadMatrix`, `precodingLagrangian`, `optPrecoder`,
  `optPrecoder_minimizes_lagrangian`, `optPrecoder_optimal_for_combined`: augmented matrix `Q̂(ε)`,
  Lagrangian `L(W, ε)`, closed-form KKT precoder `W_k(ε)`, and optimality.
* `combinedResidual`, `combinedResidual_antitone_in_eps`: bisection residual monotonicity.
* `dualSubgradientBs`, `dualSubgradientIts`, `precodingLagrangianDualFn`,
  `precodingLagrangianDualFn_supergradient`, `precodingDualFn_kkt_dual_bound`,
  `precodingDualFn_quasiconcave_supergradient`: dual power residuals and supergradients.

## Source correspondence

Corresponds to `2022June11Arxiv.tex` (`arXiv:2206.13801v1`),
Section III (`\label{sec3}`), Subsection III.B (*Linear Precoding Matrix Optimization*, lines
343--450): `\mathcal{P}_{3\mbox{-}1}` (`\eqref{p21}`--`\eqref{p212}`), `\mathcal{P}_{3\text{-}2}`
and Lemma 1 (`\eqref{p22wa}`, `\eqref{p22}`), Lagrangian and KKT precoder
`\mathbf{W}_k(\varepsilon)` (`\eqref{lar1}`, `\eqref{lar2}`, lines 380--407), and Algorithms 1--2
(`\label{a1}`, `\label{a2}`, lines 408--450).
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2206_13801

variable {M_t M_r N K s : ℕ}

/-! ### 1. Private helper lemmas for complex matrix traces, convexity, and positivity -/

section Helpers

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private theorem ofReal_pos_complex {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) :=
  Complex.pos_iff.mpr ⟨by simpa using hr, by simp⟩

private theorem isHermitian_ofReal_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum_fin {n ι : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero hf

private theorem re_trace_posSemidef_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1

private theorem real_smul_matrix {m n : Type*} (r : ℝ) (X : Matrix m n ℂ) :
    r • X = (r : ℂ) • X := by ext i j; simp [Complex.real_smul]

private theorem re_trace_ofReal_smul {n : Type*} [Fintype n] (r : ℝ) (A : Matrix n n ℂ) :
    (((r : ℝ) : ℂ) • A).trace.re = r * A.trace.re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem conj_channel_gram_eq (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) : Gᴴ * Φᴴ * Φ * G = (Φ * G)ᴴ * (Φ * G) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem trace_conj_quad (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (F_k : Matrix (Fin s) (Fin s) ℂ) (W_i : Matrix (Fin M_t) (Fin s) ℂ) :
    (W_iᴴ * (Gᴴ * Φᴴ * H_k * U_k * F_k * U_kᴴ * H_kᴴ * Φ * G) * W_i).trace =
      (F_k * (U_kᴴ * H_kᴴ * Φ * G * W_i * W_iᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace := by
  rw [show W_iᴴ * (Gᴴ * Φᴴ * H_k * U_k * F_k * U_kᴴ * H_kᴴ * Φ * G) * W_i =
      (W_iᴴ * Gᴴ * Φᴴ * H_k * U_k) * (F_k * (U_kᴴ * H_kᴴ * Φ * G * W_i)) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private theorem trace_linear_comm (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U_k : Matrix (Fin M_r) (Fin s) ℂ) (F_k : Matrix (Fin s) (Fin s) ℂ)
    (X : Matrix (Fin s) (Fin M_t) ℂ) :
    (F_k * X * Gᴴ * Φᴴ * H_k * U_k).trace = (X * (Gᴴ * Φᴴ * H_k * U_k * F_k)).trace := by
  rw [show F_k * X * Gᴴ * Φᴴ * H_k * U_k = F_k * (X * (Gᴴ * Φᴴ * H_k * U_k)) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private theorem posDef_mul_inv_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private theorem posDef_inv_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private theorem posDef_inv_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A⁻¹ᴴ = A⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]

private theorem quad_convex_combination_identity {m s : Type*} [Fintype m]
    (Q : Matrix m m ℂ) (X Y : Matrix m s ℂ) {a b : ℝ} (hab : a + b = 1) :
    ((a • X + b • Y)ᴴ * Q * (a • X + b • Y)) + ((a * b : ℝ) : ℂ) • ((X - Y)ᴴ * Q * (X - Y)) =
      (a : ℂ) • (Xᴴ * Q * X) + (b : ℂ) • (Yᴴ * Q * Y) := by
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  rw [real_smul_matrix a X, real_smul_matrix b Y, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal, Matrix.conjTranspose_sub]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  linear_combination ((Xᴴ * Q * X) i j * (a : ℂ) + (Yᴴ * Q * Y) i j * (b : ℂ)) * hab_c

private theorem re_trace_quad_convex {m s : Type*} [Fintype m] [Fintype s]
    {Q : Matrix m m ℂ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun X : Matrix m s ℂ ↦ (Xᴴ * Q * X).trace.re) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hid := congrArg (fun M : Matrix s s ℂ ↦ M.trace.re)
    (quad_convex_combination_identity Q X Y hab)
  simp only [Matrix.trace_add, re_trace_ofReal_smul, Complex.add_re] at hid
  have hdiff : 0 ≤ a * b * ((X - Y)ᴴ * Q * (X - Y)).trace.re :=
    mul_nonneg (mul_nonneg ha hb) (re_trace_posSemidef_nonneg (hQ.conjTranspose_mul_mul_same _))
  simp only [smul_eq_mul]; linarith

private theorem re_trace_conjTranspose_mul_abs_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : |(Aᴴ * B).trace.re| ≤ (frobeniusNormSq A + frobeniusNormSq B) / 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def]
  have hterm (i : n) (j : m) :
      |((starRingEnd ℂ) (A j i) * B j i).re| ≤ (‖A j i‖ ^ 2 + ‖B j i‖ ^ 2) / 2 := by
    have h1 := Complex.abs_re_le_norm ((starRingEnd ℂ) (A j i) * B j i)
    rw [norm_mul, Complex.norm_conj] at h1; nlinarith [sq_nonneg (‖A j i‖ - ‖B j i‖)]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j))).trans_eq ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib, frobeniusNormSq_def]
  exact congrArg (· / 2) (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm)

private theorem re_trace_quad_abs_le {m s : Type*} [Fintype m] [Fintype s]
    (Q : Matrix m m ℂ) (X : Matrix m s ℂ) :
    |(Xᴴ * Q * X).trace.re| ≤ ((1 + frobeniusNormSq Q) / 2) * frobeniusNormSq X := by
  rw [Matrix.mul_assoc]; have h1 := re_trace_conjTranspose_mul_abs_le X (Q * X)
  nlinarith [frobeniusNormSq_mul_le Q X, frobeniusNormSq_nonneg X]

private theorem nonpos_of_forall_pos_mul_lt {w c B : ℝ}
    (h : ∀ s : ℝ, 0 < s → s * w + c < B) : w ≤ 0 := by
  by_contra! hw
  have hlt := h ((|B - c| + 1) / w) (by positivity)
  rw [div_mul_cancel₀ _ hw.ne'] at hlt; linarith [le_abs_self (B - c)]

private theorem strongDual_fin3_apply (f : StrongDual ℝ (Fin 3 → ℝ)) (y : Fin 3 → ℝ) :
    f y = y 0 * f ![1, 0, 0] + y 1 * f ![0, 1, 0] + y 2 * f ![0, 0, 1] := by
  conv_lhs => rw [show y = y 0 • ![1, 0, 0] + y 1 • ![0, 1, 0] + y 2 • ![0, 0, 1] by
    ext i; fin_cases i <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem convex_combination_lt {x₁ x₂ y₁ y₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x₁ < y₁) (hy : x₂ < y₂) :
    a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]

end Helpers

/-! ### 2. Quadratic matrix `Q` and precoding subproblem objective `J(W)` -/

section SubproblemObjective

/-- Positive semidefinite quadratic matrix `Q = ∑_k α_k κ^2 Gᴴ Φᴴ H_k U_k F_k U_kᴴ H_kᴴ Φ G`
for the linear precoding subproblem. -/
noncomputable def precodingQuadMatrix (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin M_t) (Fin M_t) ℂ :=
  ∑ k : Fin K, ((α k * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * F k * (U k)ᴴ * (H k)ᴴ * Φ * G)

/-- Definitional equation for `ActiveITS.precodingQuadMatrix`. -/
theorem precodingQuadMatrix_def (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) :
    precodingQuadMatrix κ α G H Φ U F = ∑ k : Fin K,
      ((α k * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * F k * (U k)ᴴ * (H k)ᴴ * Φ * G) := rfl

private theorem quad_summand_eq_conj
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (F_k : Matrix (Fin s) (Fin s) ℂ) :
    Gᴴ * Φᴴ * H_k * U_k * F_k * U_kᴴ * H_kᴴ * Φ * G =
      (Gᴴ * Φᴴ * H_k * U_k) * F_k * (Gᴴ * Φᴴ * H_k * U_k)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The quadratic matrix `Q` is Hermitian whenever each auxiliary weight matrix `F_k` is
Hermitian. -/
theorem precodingQuadMatrix_isHermitian (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).IsHermitian) :
    (precodingQuadMatrix κ α G H Φ U F).IsHermitian := by
  rw [precodingQuadMatrix_def]
  refine isHermitian_sum_fin Finset.univ _ fun k _ ↦ ?_
  rw [quad_summand_eq_conj]
  exact isHermitian_ofReal_smul (α k * κ ^ 2)
    (Matrix.isHermitian_mul_mul_conjTranspose (Gᴴ * Φᴴ * H k * U k) (hF k))

/-- The quadratic matrix `Q` is positive semidefinite whenever `0 ≤ α_k` and `F_k` is positive
semidefinite for all `k`. -/
theorem precodingQuadMatrix_posSemidef (κ : ℝ) (α : Fin K → ℝ)
    (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) :
    (precodingQuadMatrix κ α G H Φ U F).PosSemidef := by
  rw [precodingQuadMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  rw [quad_summand_eq_conj]
  exact ((hF k).mul_mul_conjTranspose_same (Gᴴ * Φᴴ * H k * U k)).smul
    (ofReal_nonneg_complex (mul_nonneg (hα k) (sq_nonneg κ)))

/-- Objective function `J(W)` of the linear precoding subproblem after dropping terms independent
of `W`. -/
noncomputable def precodingSubproblemObj (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  (∑ k : Fin K, ((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re) -
    (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re) -
    (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re)

/-- Definitional equation for `ActiveITS.precodingSubproblemObj`. -/
theorem precodingSubproblemObj_def (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    precodingSubproblemObj κ α G H Φ U F W =
      (∑ k : Fin K, ((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re) -
        (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re) -
        (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) :=
  rfl

/-- Exact algebraic equivalence between `precodingSubproblemObj` and the expanded WMMSE trace
objective `∑_k α_k Re Tr(F_k E_k)` up to the additive constant independent of `W`. -/
theorem precodingSubproblemObj_eq_sum_mmse_trace_sub_const
    (κ δ : ℝ) (σSq α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    precodingSubproblemObj κ α G H Φ U F W =
      (∑ k : Fin K, α k * (F k * ((∑ i : Fin K,
          ((κ ^ 2 : ℝ) : ℂ) •
            ((U k)ᴴ * (H k)ᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H k * U k)) +
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k) +
        ((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + (1 : Matrix (Fin s) (Fin s) ℂ) -
        (κ : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
        (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H k * U k))).trace.re) -
      (∑ k : Fin K, α k * (F k *
        (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k) +
          ((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + (1 : Matrix (Fin s) (Fin s) ℂ))).trace.re) := by
  rw [precodingSubproblemObj_def]
  have hquad :
      (∑ k : Fin K, ((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re) =
        ∑ k : Fin K, ∑ i : Fin K, α k * (((κ ^ 2 : ℝ) : ℂ) •
          (F k * ((U k)ᴴ * (H k)ᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H k * U k))).trace.re := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [precodingQuadMatrix_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, re_trace_ofReal_smul, re_trace_ofReal_smul, mul_assoc,
      trace_conj_quad G (H k) Φ (U k) (F k) (W i)]
  rw [hquad, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set C_k : Matrix (Fin s) (Fin s) ℂ :=
    ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k) +
      ((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + (1 : Matrix (Fin s) (Fin s) ℂ)
  set S_k : Matrix (Fin s) (Fin s) ℂ :=
    ∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) •
      ((U k)ᴴ * (H k)ᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H k * U k)
  have hexp :
      F k * (S_k + C_k - (κ : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
          (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H k * U k)) - F k * C_k =
        (∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) •
          (F k * ((U k)ᴴ * (H k)ᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H k * U k))) -
        (κ : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
        (κ : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k) := by
    rw [← Matrix.mul_sub, show (S_k + C_k - (κ : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
        (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H k * U k)) - C_k =
        S_k - (κ : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
        (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H k * U k) by abel,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sum]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have htr := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M.trace.re) hexp
  simp only [Matrix.trace_sub, Matrix.trace_sum, re_trace_ofReal_smul, Complex.sub_re,
    Complex.re_sum] at htr
  rw [show S_k + ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k) +
      ((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + (1 : Matrix (Fin s) (Fin s) ℂ) = S_k + C_k by
    dsimp only [C_k]; abel, ← mul_sub, htr]
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc, re_trace_ofReal_smul]

/-- The subproblem objective `J(W)` is convex over `ℝ` whenever `0 ≤ α_k` and `F_k` is positive
semidefinite for all `k`. -/
theorem precodingSubproblemObj_convex (κ : ℝ) (α : Fin K → ℝ)
    (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) :
    ConvexOn ℝ Set.univ (precodingSubproblemObj κ α G H Φ U F) := by
  have hQ := precodingQuadMatrix_posSemidef κ α hα G H Φ U F hF
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp only [precodingSubproblemObj_def]
  have hquad_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    (re_trace_quad_convex hQ).2 (Set.mem_univ (W₁ k)) (Set.mem_univ (W₂ k)) ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hquad_le
  change (∑ k : Fin K, (((a • W₁ + b • W₂) k)ᴴ * precodingQuadMatrix κ α G H Φ U F *
    (a • W₁ + b • W₂) k).trace.re) ≤ _ at hquad_le
  have hlin1 :
      (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * (a • W₁ + b • W₂) k)).trace.re) =
        a * (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W₁ k)).trace.re) +
        b * (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W₂ k)).trace.re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, real_smul_matrix, Matrix.mul_add, Matrix.mul_smul,
      smul_add, smul_smul, Matrix.trace_add, Complex.add_re, ← Complex.ofReal_mul,
      re_trace_ofReal_smul]; ring
  have hlin2 :
      (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * ((a • W₁ + b • W₂) k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) =
        a * (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * (W₁ k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) +
        b * (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) •
          (F k * (W₂ k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, real_smul_matrix, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, Matrix.trace_add,
      Complex.add_re, ← Complex.ofReal_mul, re_trace_ofReal_smul]; ring
  simp only [smul_eq_mul]; linarith

/-- The subproblem objective `J(W)` is bounded below on every BS transmit power ball
`{W | bsPowerUsed W ≤ P_BS_max}`. -/
theorem precodingSubproblemObj_bddBelow_on_ball (κ P_BS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ) :
    BddBelow (precodingSubproblemObj κ α G H Φ U F ''
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ | bsPowerUsed W ≤ P_BS_max}) := by
  let Q := precodingQuadMatrix κ α G H Φ U F
  let C : Fin K → Matrix (Fin M_t) (Fin s) ℂ :=
    fun k ↦ ((α k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * (F k)ᴴ)
  let D : Fin K → Matrix (Fin M_t) (Fin s) ℂ :=
    fun k ↦ ((α k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * F k)
  refine ⟨-(∑ k : Fin K, (((1 + frobeniusNormSq Q) / 2) * P_BS_max +
    (frobeniusNormSq (C k) + P_BS_max) / 2 + (P_BS_max + frobeniusNormSq (D k)) / 2)), ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  rw [Set.mem_ofPred_eq, bsPowerUsed_def] at hW
  have hk_le (k : Fin K) : frobeniusNormSq (W k) ≤ P_BS_max :=
    (Finset.single_le_sum (fun i _ ↦ frobeniusNormSq_nonneg (W i)) (Finset.mem_univ k)).trans hW
  rw [precodingSubproblemObj_def]
  have hterm (k : Fin K) :
      -(((1 + frobeniusNormSq Q) / 2) * P_BS_max + (frobeniusNormSq (C k) + P_BS_max) / 2 +
          (P_BS_max + frobeniusNormSq (D k)) / 2) ≤
        ((W k)ᴴ * Q * W k).trace.re -
          (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re -
          (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re := by
    have hq_bound : -((1 + frobeniusNormSq Q) / 2) * P_BS_max ≤ ((W k)ᴴ * Q * W k).trace.re := by
      have h1 := (abs_le.mp (re_trace_quad_abs_le Q (W k))).1
      nlinarith [hk_le k, frobeniusNormSq_nonneg Q]
    have hC_bound : (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re ≤
        (frobeniusNormSq (C k) + P_BS_max) / 2 := by
      rw [show ((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k) = (C k)ᴴ * W k by
        simp only [C, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
          Matrix.mul_assoc]]
      linarith [(abs_le.mp (re_trace_conjTranspose_mul_abs_le (C k) (W k))).2, hk_le k]
    have hD_bound : (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re ≤
        (P_BS_max + frobeniusNormSq (D k)) / 2 := by
      rw [show (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace =
        ((W k)ᴴ * D k).trace by dsimp only [D]; rw [Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, trace_linear_comm G (H k) Φ (U k) (F k) (W k)ᴴ]]
      linarith [(abs_le.mp (re_trace_conjTranspose_mul_abs_le (W k) (D k))).2, hk_le k]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hterm k
  dsimp only [Q] at hsum ⊢
  rwa [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum

private theorem cfc_sqrt_channel_mul (κ α_k : ℝ) (hα : 0 ≤ α_k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (F_k : Matrix (Fin s) (Fin s) ℂ) (hF : F_k.PosSemidef) :
    let M_k := ((Real.sqrt α_k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H_k * U_k * CFC.sqrt F_k);
    M_k * M_kᴴ = ((α_k * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * H_k * U_k * F_k * U_kᴴ * H_kᴴ * Φ * G) := by
  intro M_k
  have hR_herm : (CFC.sqrt F_k)ᴴ = CFC.sqrt F_k :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg F_k)).isHermitian.eq
  rw [show M_kᴴ = ((Real.sqrt α_k * κ : ℝ) : ℂ) • (CFC.sqrt F_k * U_kᴴ * H_kᴴ * Φ * G) by
    simp only [M_k, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_herm, Matrix.mul_assoc]]
  simp only [M_k, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscal :
      ((Real.sqrt α_k * κ : ℝ) : ℂ) * ((Real.sqrt α_k * κ : ℝ) : ℂ) = ((α_k * κ ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [show (Real.sqrt α_k * κ) * (Real.sqrt α_k * κ) = Real.sqrt α_k ^ 2 * κ ^ 2 by ring,
      Real.sq_sqrt hα]
  rw [hscal, show Gᴴ * Φᴴ * H_k * U_k * CFC.sqrt F_k * (CFC.sqrt F_k * U_kᴴ * H_kᴴ * Φ * G) =
    Gᴴ * Φᴴ * H_k * U_k * (CFC.sqrt F_k * CFC.sqrt F_k) * U_kᴴ * H_kᴴ * Φ * G by
    simp only [Matrix.mul_assoc], CFC.sqrt_mul_sqrt_self F_k hF.nonneg]

private theorem re_trace_sq_bound_term (κ α_k : ℝ) (hα : 0 ≤ α_k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (F_k : Matrix (Fin s) (Fin s) ℂ) (hF : F_k.PosSemidef)
    (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    let M_k := ((Real.sqrt α_k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H_k * U_k * CFC.sqrt F_k);
    -(α_k * F_k.trace.re) ≤
      (W_kᴴ * (M_k * M_kᴴ) * W_k).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * W_k)).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * W_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re := by
  intro M_k
  let R_k := CFC.sqrt F_k
  have hR_herm : R_kᴴ = R_k :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg F_k)).isHermitian.eq
  have hR_sq : R_k * R_k = F_k := CFC.sqrt_mul_sqrt_self F_k hF.nonneg
  let Z := M_kᴴ * W_k - ((Real.sqrt α_k : ℝ) : ℂ) • R_k
  have hZ_nonneg := re_trace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self Z)
  have hscal_ak :
      ((Real.sqrt α_k : ℝ) : ℂ) * ((Real.sqrt α_k * κ : ℝ) : ℂ) = ((α_k * κ : ℝ) : ℂ) := by
    norm_cast
    rw [show Real.sqrt α_k * (Real.sqrt α_k * κ) = Real.sqrt α_k ^ 2 * κ by ring, Real.sq_sqrt hα]
  have hterm1 : ((Real.sqrt α_k : ℝ) : ℂ) • (R_k * (M_kᴴ * W_k)) =
      ((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * W_k) := by
    rw [show M_kᴴ = ((Real.sqrt α_k * κ : ℝ) : ℂ) • (R_k * U_kᴴ * H_kᴴ * Φ * G) by
      simp only [M_k, R_k, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_herm, Matrix.mul_assoc]]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscal_ak]; congr 1
    rw [show R_k * (R_k * U_kᴴ * H_kᴴ * Φ * G * W_k) =
      (R_k * R_k) * U_kᴴ * H_kᴴ * Φ * G * W_k by simp only [Matrix.mul_assoc], hR_sq]
  have hterm2_tr : (((Real.sqrt α_k : ℝ) : ℂ) • (W_kᴴ * M_k * R_k)).trace =
      (((α_k * κ : ℝ) : ℂ) • (F_k * W_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace := by
    rw [show ((Real.sqrt α_k : ℝ) : ℂ) • (W_kᴴ * M_k * R_k) =
        ((α_k * κ : ℝ) : ℂ) • (W_kᴴ * (Gᴴ * Φᴴ * H_k * U_k * F_k)) by
      simp only [M_k, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscal_ak]; congr 1
      rw [show W_kᴴ * (Gᴴ * Φᴴ * H_k * U_k * CFC.sqrt F_k) * R_k =
        W_kᴴ * (Gᴴ * Φᴴ * H_k * U_k * (R_k * R_k)) by simp only [R_k, Matrix.mul_assoc], hR_sq],
      Matrix.trace_smul, Matrix.trace_smul, trace_linear_comm G H_k Φ U_k F_k W_kᴴ]
  have hterm3 : ((Real.sqrt α_k : ℝ) : ℂ) • (((Real.sqrt α_k : ℝ) : ℂ) • (R_k * R_k)) =
      ((α_k : ℝ) : ℂ) • F_k := by
    rw [smul_smul, hR_sq]; congr 1; norm_cast; rw [← sq, Real.sq_sqrt hα]
  have hZ_expand : Zᴴ * Z = W_kᴴ * (M_k * M_kᴴ) * W_k -
      ((Real.sqrt α_k : ℝ) : ℂ) • (W_kᴴ * M_k * R_k) -
      ((Real.sqrt α_k : ℝ) : ℂ) • (R_k * (M_kᴴ * W_k)) +
      ((Real.sqrt α_k : ℝ) : ℂ) • (((Real.sqrt α_k : ℝ) : ℂ) • (R_k * R_k)) := by
    simp only [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hR_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, show (W_kᴴ * M_k) * (M_kᴴ * W_k) = W_kᴴ * (M_k * M_kᴴ) * W_k by
        simp only [Matrix.mul_assoc]]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hZ_expand, hterm1, hterm3] at hZ_nonneg
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re] at hZ_nonneg
  rw [hterm2_tr] at hZ_nonneg; simp only [re_trace_ofReal_smul] at hZ_nonneg ⊢; linarith

/-- Global lower bound on `J(W)`: when `0 ≤ α_k` and `F_k` is positive semidefinite for all `k`,
`J(W) ≥ -∑_k α_k Re Tr(F_k)` for every unconstrained precoder `W`. -/
theorem precodingSubproblemObj_ge_neg_sum_trace (κ : ℝ)
    (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    -(∑ k : Fin K, α k * (F k).trace.re) ≤ precodingSubproblemObj κ α G H Φ U F W := by
  let M : Fin K → Matrix (Fin M_t) (Fin s) ℂ :=
    fun k ↦ ((Real.sqrt (α k) * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * CFC.sqrt (F k))
  have hQ_ge (k : Fin K) : ((W k)ᴴ * (M k * (M k)ᴴ) * W k).trace.re ≤
      ((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re := by
    have hQ_eq : precodingQuadMatrix κ α G H Φ U F = ∑ i : Fin K, M i * (M i)ᴴ := by
      rw [precodingQuadMatrix_def]
      exact Finset.sum_congr rfl fun i _ ↦
        (cfc_sqrt_channel_mul κ (α i) (hα i) G (H i) Φ (U i) (F i) (hF i)).symm
    have hsub_psd : (precodingQuadMatrix κ α G H Φ U F - M k * (M k)ᴴ).PosSemidef := by
      rw [hQ_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
      exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose (M i)
    have hnonneg := re_trace_posSemidef_nonneg (hsub_psd.conjTranspose_mul_mul_same (W k))
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnonneg; linarith
  rw [precodingSubproblemObj_def]
  have hsum : (∑ k : Fin K, -(α k * (F k).trace.re)) ≤
      ∑ k : Fin K, (((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re -
        (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re -
        (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) :=
    Finset.sum_le_sum fun k _ ↦
      (re_trace_sq_bound_term κ (α k) (hα k) G (H k) Φ (U k) (F k) (hF k) (W k)).trans
        (by linarith [hQ_ge k])
  rwa [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum

/-- When `0 ≤ α_k` and `F_k` is positive semidefinite for all `k`, `J '' S` is bounded below for
any set `S` of precoding matrices. -/
theorem precodingSubproblemObj_bddBelow_image (κ : ℝ)
    (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) (S : Set (Fin K → Matrix (Fin M_t) (Fin s) ℂ)) :
    BddBelow (precodingSubproblemObj κ α G H Φ U F '' S) :=
  ⟨-(∑ k : Fin K, α k * (F k).trace.re), by
    rintro _ ⟨W, _, rfl⟩; exact precodingSubproblemObj_ge_neg_sum_trace κ α hα G H Φ U F hF W⟩

end SubproblemObjective

/-! ### 3. Power budgets, dual problem, and weak/strong duality -/

section Duality

/-- Residual active-ITS amplification power budget `P̂_ITS^max = P_ITS^max - Tr(δ^2 κ^2 Φᴴ Φ)`. -/
noncomputable def itsResidualBudget (δ κ P_ITS_max : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  P_ITS_max - (((δ ^ 2 * κ ^ 2 : ℝ) : ℂ) • (Φᴴ * Φ)).trace.re

/-- Definitional equation for `ActiveITS.itsResidualBudget`. -/
theorem itsResidualBudget_def (δ κ P_ITS_max : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    itsResidualBudget δ κ P_ITS_max Φ =
      P_ITS_max - (((δ ^ 2 * κ ^ 2 : ℝ) : ℂ) • (Φᴴ * Φ)).trace.re := rfl

/-- The active-ITS power constraint `itsPowerUsed κ δ G Φ W ≤ P_ITS_max` is equivalent to the
quadratic trace bound `∑_k Re Tr(κ^2 W_kᴴ Gᴴ Φᴴ Φ G W_k) ≤ P̂_ITS^max`. -/
theorem itsPowerUsed_le_iff_trace_le (κ δ P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    itsPowerUsed κ δ G Φ W ≤ P_ITS_max ↔
      (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) ≤
        itsResidualBudget δ κ P_ITS_max Φ := by
  rw [itsPowerUsed_eq_re_trace, itsResidualBudget_def, le_sub_iff_add_le]

/-- Combined BS and active-ITS power budget `P_sum^max = λ P_BS^max + μ P̂_ITS^max`. -/
noncomputable def combinedPowerBudget (lam mu P_BS_max P_ITS_hat : ℝ) : ℝ :=
  lam * P_BS_max + mu * P_ITS_hat

/-- Definitional equation for `ActiveITS.combinedPowerBudget`. -/
theorem combinedPowerBudget_def (lam mu P_BS_max P_ITS_hat : ℝ) :
    combinedPowerBudget lam mu P_BS_max P_ITS_hat = lam * P_BS_max + mu * P_ITS_hat := rfl

/-- Combined linear power constraint for the dual subproblem with multipliers `λ, μ`. -/
noncomputable def combinedPowerConstraint (κ δ P_BS_max P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : Prop :=
  lam * bsPowerUsed W +
    mu * (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) ≤
    combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ)

/-- Definitional equation for `ActiveITS.combinedPowerConstraint`. -/
theorem combinedPowerConstraint_def (κ δ P_BS_max P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W =
      (lam * bsPowerUsed W +
        mu * (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) ≤
        combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ)) := rfl

/-- Primal optimal value of the linear precoding subproblem under separate BS and active-ITS
power constraints. -/
noncomputable def precodingPrimalOptVal (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ) : ℝ :=
  sInf (precodingSubproblemObj κ α G H Φ U F ''
    {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
      bsPowerUsed W ≤ P_BS_max ∧ itsPowerUsed κ δ G Φ W ≤ P_ITS_max})

/-- Definitional equation for `ActiveITS.precodingPrimalOptVal`. -/
theorem precodingPrimalOptVal_def (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ) :
    precodingPrimalOptVal κ δ P_BS_max P_ITS_max α G H Φ U F =
      sInf (precodingSubproblemObj κ α G H Φ U F ''
        {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
          bsPowerUsed W ≤ P_BS_max ∧ itsPowerUsed κ δ G Φ W ≤ P_ITS_max}) := rfl

/-- Dual function `g(λ, μ)` of the linear precoding subproblem under the combined power
constraint. -/
noncomputable def precodingDualFn (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu : ℝ) : ℝ :=
  sInf (precodingSubproblemObj κ α G H Φ U F ''
    {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
      combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W})

/-- Definitional equation for `ActiveITS.precodingDualFn`. -/
theorem precodingDualFn_def (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu : ℝ) :
    precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu =
      sInf (precodingSubproblemObj κ α G H Φ U F ''
        {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
          combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W}) := rfl

private theorem zero_mem_primal_feasible {κ δ P_BS_max P_ITS_max : ℝ}
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hPBS : 0 ≤ P_BS_max) (hPITS : 0 ≤ itsResidualBudget δ κ P_ITS_max Φ) :
    (0 : Fin K → Matrix (Fin M_t) (Fin s) ℂ) ∈
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
        bsPowerUsed W ≤ P_BS_max ∧ itsPowerUsed κ δ G Φ W ≤ P_ITS_max} := by
  rw [Set.mem_ofPred_eq]; refine ⟨by simpa [bsPowerUsed_def] using hPBS, ?_⟩
  rw [itsPowerUsed_le_iff_trace_le]; simpa using hPITS

private theorem zero_mem_combined_feasible {κ δ P_BS_max P_ITS_max lam mu : ℝ}
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hPBS : 0 ≤ P_BS_max)
    (hPITS : 0 ≤ itsResidualBudget δ κ P_ITS_max Φ) :
    (0 : Fin K → Matrix (Fin M_t) (Fin s) ℂ) ∈
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
        combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W} := by
  rw [Set.mem_ofPred_eq, combinedPowerConstraint_def, combinedPowerBudget_def]
  simp only [bsPowerUsed_def, frobeniusNormSq_def, Pi.zero_apply, Matrix.zero_apply, norm_zero,
    sq, mul_zero, Finset.sum_const_zero, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.trace_zero, smul_zero, Complex.zero_re, add_zero]
  nlinarith

/-- **Weak duality**: for any `λ ≥ 0` and `μ ≥ 0`, the dual optimal value `g(λ, μ)` is a lower
bound on the primal optimal value of the linear precoding subproblem. -/
theorem precoding_weak_duality (κ δ P_BS_max P_ITS_max lam mu : ℝ)
    (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hPBS : 0 ≤ P_BS_max) (hPITS : 0 ≤ itsResidualBudget δ κ P_ITS_max Φ) :
    precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu ≤
      precodingPrimalOptVal κ δ P_BS_max P_ITS_max α G H Φ U F := by
  rw [precodingDualFn_def, precodingPrimalOptVal_def]
  have hsub :
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
          bsPowerUsed W ≤ P_BS_max ∧ itsPowerUsed κ δ G Φ W ≤ P_ITS_max} ⊆
        {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
          combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W} := by
    rintro W ⟨h1, h2⟩; rw [itsPowerUsed_le_iff_trace_le] at h2
    rw [Set.mem_ofPred_eq, combinedPowerConstraint_def, combinedPowerBudget_def]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hlam) (mul_le_mul_of_nonneg_left h2 hmu)
  exact csInf_le_csInf (precodingSubproblemObj_bddBelow_image κ α hα G H Φ U F hF _)
    (Set.Nonempty.image (precodingSubproblemObj κ α G H Φ U F)
      ⟨0, zero_mem_primal_feasible G Φ hPBS hPITS⟩)
    (Set.image_mono hsub)

private theorem slater_strong_duality_aux {X : Type*} [AddCommGroup X] [Module ℝ X]
    (g₁ g₂ J : X → ℝ) (hg₁ : ConvexOn ℝ Set.univ g₁) (hg₂ : ConvexOn ℝ Set.univ g₂)
    (hJ : ConvexOn ℝ Set.univ J) (hg₁_zero : g₁ 0 < 0) (hg₂_zero : g₂ 0 < 0)
    (hJ_bdd : BddBelow (J '' {W | g₁ W ≤ 0 ∧ g₂ W ≤ 0})) :
    ∃ lamStar ≥ 0, ∃ muStar ≥ 0,
      sInf (J '' {W | g₁ W ≤ 0 ∧ g₂ W ≤ 0}) ≤
        sInf (J '' {W | lamStar * g₁ W + muStar * g₂ W ≤ 0}) := by
  let pStar := sInf (J '' {W | g₁ W ≤ 0 ∧ g₂ W ≤ 0})
  let E : Set (Fin 3 → ℝ) := {p | ∃ W, g₁ W < p 0 ∧ g₂ W < p 1 ∧ J W < p 2}
  have hE_conv : Convex ℝ E := by
    rintro p ⟨W₁, hp0, hp1, hp2⟩ q ⟨W₂, hq0, hq1, hq2⟩ a b ha hb hab
    exact ⟨a • W₁ + b • W₂,
      (hg₁.2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab).trans_lt
        (convex_combination_lt ha hb hab hp0 hq0),
      (hg₂.2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab).trans_lt
        (convex_combination_lt ha hb hab hp1 hq1),
      (hJ.2 (Set.mem_univ W₁) (Set.mem_univ W₂) ha hb hab).trans_lt
        (convex_combination_lt ha hb hab hp2 hq2)⟩
  have hE_open : IsOpen E := by
    rw [show E = ⋃ W, ({p : Fin 3 → ℝ | g₁ W < p 0} ∩ {p : Fin 3 → ℝ | g₂ W < p 1} ∩
        {p : Fin 3 → ℝ | J W < p 2}) by
      ext p; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]]
    exact isOpen_iUnion fun W ↦ ((isOpen_Ioi.preimage (continuous_apply 0)).inter
      (isOpen_Ioi.preimage (continuous_apply 1))).inter (isOpen_Ioi.preimage (continuous_apply 2))
  let x₀ : Fin 3 → ℝ := ![0, 0, pStar]
  have hx₀_notMem : x₀ ∉ E := by
    rintro ⟨W, h0, h1, h2⟩
    change g₁ W < 0 at h0; change g₂ W < 0 at h1; change J W < pStar at h2
    linarith [csInf_le hJ_bdd (Set.mem_image_of_mem J ⟨h0.le, h1.le⟩) (a := J W)]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hE_conv hE_open hx₀_notMem
  let w₀ := f ![1, 0, 0]; let w₁ := f ![0, 1, 0]; let w₂ := f ![0, 0, 1]
  have hf_eval (y : Fin 3 → ℝ) : f y = y 0 * w₀ + y 1 * w₁ + y 2 * w₂ := strongDual_fin3_apply f y
  have hfx₀ : f x₀ = pStar * w₂ := by rw [hf_eval]; simp [x₀]
  have hw_nonpos (a b c : ℝ) (h : ∀ s : ℝ, 0 < s →
      ![a * s, b * s, J 0 + 1 + c * s] ∈ E) : a * w₀ + b * w₁ + c * w₂ ≤ 0 := by
    refine nonpos_of_forall_pos_mul_lt (c := (J 0 + 1) * w₂) (B := f x₀) fun s hs ↦ ?_
    have hlt := hf _ (h s hs); rw [hf_eval] at hlt
    change (a * s) * w₀ + (b * s) * w₁ + (J 0 + 1 + c * s) * w₂ < f x₀ at hlt; linarith
  have hw₀_nonpos : w₀ ≤ 0 := by
    simpa using hw_nonpos 1 0 0 fun s hs ↦ ⟨0, by simp; linarith, by simp; linarith, by simp⟩
  have hw₁_nonpos : w₁ ≤ 0 := by
    simpa using hw_nonpos 0 1 0 fun s hs ↦ ⟨0, by simp; linarith, by simp; linarith, by simp⟩
  have hw₂_nonpos : w₂ ≤ 0 := by
    simpa using hw_nonpos 0 0 1 fun s hs ↦
      ⟨0, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hw₂_neg : w₂ < 0 := by
    refine lt_of_le_of_ne hw₂_nonpos fun hw₂_zero ↦ ?_
    have hlt := hf ![g₁ 0 / 2, g₂ 0 / 2, J 0 + 1]
      ⟨0, by simp; linarith, by simp; linarith, by simp⟩
    rw [hf_eval, hfx₀, hw₂_zero] at hlt
    change (g₁ 0 / 2) * w₀ + (g₂ 0 / 2) * w₁ + (J 0 + 1) * 0 < pStar * 0 at hlt
    linarith [mul_nonneg_of_nonpos_of_nonpos (a := g₁ 0 / 2) (by linarith) hw₀_nonpos,
      mul_nonneg_of_nonpos_of_nonpos (a := g₂ 0 / 2) (by linarith) hw₁_nonpos]
  have hlag_ineq (W : X) : g₁ W * w₀ + g₂ W * w₁ + J W * w₂ ≤ pStar * w₂ := by
    have hw_sum_pos : 0 < -(w₀ + w₁ + w₂) := by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ₀ := ε / (-(w₀ + w₁ + w₂))
    have hδ₀_pos : 0 < δ₀ := div_pos hε hw_sum_pos
    have hlt := hf ![g₁ W + δ₀, g₂ W + δ₀, J W + δ₀]
      ⟨W, by simp [hδ₀_pos], by simp [hδ₀_pos], by simp [hδ₀_pos]⟩
    rw [hf_eval, hfx₀] at hlt
    change (g₁ W + δ₀) * w₀ + (g₂ W + δ₀) * w₁ + (J W + δ₀) * w₂ < pStar * w₂ at hlt
    have hmul : δ₀ * (w₀ + w₁ + w₂) = -ε := by
      rw [show δ₀ * (w₀ + w₁ + w₂) = -(δ₀ * (-(w₀ + w₁ + w₂))) by ring,
        div_mul_cancel₀ ε hw_sum_pos.ne']
    linarith
  let lamStar := w₀ / w₂; let muStar := w₁ / w₂
  have hlamStar := div_nonneg_of_nonpos hw₀_nonpos hw₂_neg.le
  have hmuStar := div_nonneg_of_nonpos hw₁_nonpos hw₂_neg.le
  refine ⟨lamStar, hlamStar, muStar, hmuStar, ?_⟩
  refine le_csInf (Set.Nonempty.image J ⟨0, by rw [Set.mem_ofPred_eq]; nlinarith⟩) ?_
  rintro _ ⟨W, hW, rfl⟩; change lamStar * g₁ W + muStar * g₂ W ≤ 0 at hW
  have hdiv : pStar ≤ (g₁ W * w₀ + g₂ W * w₁ + J W * w₂) / w₂ :=
    (le_div_iff_of_neg hw₂_neg).mpr (hlag_ineq W)
  rw [show (g₁ W * w₀ + g₂ W * w₁ + J W * w₂) / w₂ = lamStar * g₁ W + muStar * g₂ W + J W by
    simp only [lamStar, muStar, div_eq_mul_inv]; field_simp [hw₂_neg.ne]] at hdiv
  linarith

private theorem re_trace_quad_sum_sub_convex {m s K : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.PosSemidef) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun W : Fin K → Matrix (Fin m) (Fin s) ℂ ↦
      (∑ k : Fin K, ((W k)ᴴ * Q * W k).trace.re) - c) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    (re_trace_quad_convex hQ).2 (Set.mem_univ (W₁ k)) (Set.mem_univ (W₂ k)) ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

/-- **Strong duality** under Slater's condition (`P_BS^max > 0` and `P̂_ITS^max > 0`): there exist
nonnegative multipliers `(λ⋆, μ⋆)` achieving `g(λ⋆, μ⋆) = p⋆`, and `sup_{λ ≥ 0, μ ≥ 0} g(λ, μ)`
equals the primal optimal value `p⋆`. -/
theorem precoding_strong_duality (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef)
    (hPBS : 0 < P_BS_max) (hPITS : 0 < itsResidualBudget δ κ P_ITS_max Φ) :
    (∃ lamStar ≥ 0, ∃ muStar ≥ 0,
        precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lamStar muStar =
          precodingPrimalOptVal κ δ P_BS_max P_ITS_max α G H Φ U F) ∧
      sSup {r : ℝ | ∃ lam ≥ 0, ∃ mu ≥ 0,
          r = precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu} =
        precodingPrimalOptVal κ δ P_BS_max P_ITS_max α G H Φ U F := by
  let pStar := precodingPrimalOptVal κ δ P_BS_max P_ITS_max α G H Φ U F
  let K_mat : Matrix (Fin M_t) (Fin M_t) ℂ := ((κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)
  have hK_psd : K_mat.PosSemidef := by
    dsimp only [K_mat]; rw [conj_channel_gram_eq]
    exact (Matrix.posSemidef_conjTranspose_mul_self (Φ * G)).smul
      (ofReal_nonneg_complex (sq_nonneg κ))
  let g₁ : (Fin K → Matrix (Fin M_t) (Fin s) ℂ) → ℝ := fun W ↦
    (∑ k : Fin K, ((W k)ᴴ * (1 : Matrix (Fin M_t) (Fin M_t) ℂ) * W k).trace.re) - P_BS_max
  let g₂ : (Fin K → Matrix (Fin M_t) (Fin s) ℂ) → ℝ := fun W ↦
    (∑ k : Fin K, ((W k)ᴴ * K_mat * W k).trace.re) - itsResidualBudget δ κ P_ITS_max Φ
  let J := precodingSubproblemObj κ α G H Φ U F
  have hg₁_eq (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : g₁ W = bsPowerUsed W - P_BS_max := by
    simp only [g₁, bsPowerUsed_def, frobeniusNormSq_eq_re_trace_conjTranspose_mul, Matrix.mul_one]
  have hg₂_eq (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
      g₂ W = (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) -
        itsResidualBudget δ κ P_ITS_max Φ := by
    simp only [g₂, K_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hset_eq : {W | g₁ W ≤ 0 ∧ g₂ W ≤ 0} =
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
        bsPowerUsed W ≤ P_BS_max ∧ itsPowerUsed κ δ G Φ W ≤ P_ITS_max} := by
    ext W; simp only [Set.mem_ofPred_eq, hg₁_eq, hg₂_eq, sub_nonpos, itsPowerUsed_le_iff_trace_le]
  obtain ⟨lamStar, hlamStar, muStar, hmuStar, hdual_ge⟩ := slater_strong_duality_aux g₁ g₂ J
    (re_trace_quad_sum_sub_convex Matrix.PosSemidef.one P_BS_max)
    (re_trace_quad_sum_sub_convex hK_psd _)
    (precodingSubproblemObj_convex κ α hα G H Φ U F hF)
    (by simp [g₁, hPBS]) (by simp [g₂, hPITS])
    (by rw [hset_eq]; exact precodingSubproblemObj_bddBelow_image κ α hα G H Φ U F hF _)
  have hcomb_eq : {W | lamStar * g₁ W + muStar * g₂ W ≤ 0} =
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
        combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lamStar muStar W} := by
    ext W; simp only [Set.mem_ofPred_eq, combinedPowerConstraint_def, combinedPowerBudget_def,
      hg₁_eq, hg₂_eq]; constructor <;> intro h <;> linarith
  have hattain : precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lamStar muStar = pStar :=
    le_antisymm (precoding_weak_duality κ δ P_BS_max P_ITS_max lamStar muStar α hα G H Φ U F hF
      hlamStar hmuStar hPBS.le hPITS.le)
      (by change sInf (J '' _) ≤ _; rw [precodingDualFn_def, ← hset_eq, ← hcomb_eq]; exact hdual_ge)
  refine ⟨⟨lamStar, hlamStar, muStar, hmuStar, hattain⟩, ?_⟩
  have hp_mem : pStar ∈ {r : ℝ | ∃ lam ≥ 0, ∃ mu ≥ 0,
      r = precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu} :=
    ⟨lamStar, hlamStar, muStar, hmuStar, hattain.symm⟩
  have hub : ∀ r ∈ {r : ℝ | ∃ lam ≥ 0, ∃ mu ≥ 0,
      r = precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu}, r ≤ pStar := by
    rintro r ⟨lam, hlam, mu, hmu, rfl⟩
    exact precoding_weak_duality κ δ P_BS_max P_ITS_max lam mu α hα G H Φ U F hF
      hlam hmu hPBS.le hPITS.le
  exact le_antisymm (csSup_le ⟨pStar, hp_mem⟩ hub) (le_csSup ⟨pStar, hub⟩ hp_mem)

end Duality

/-! ### 4. Lagrangian, KKT closed-form precoder, bisection monotonicity, and subgradients -/

section KKTAndSubgradient

/-- Augmented quadratic matrix `Q̂(ε) = Q + ε (λ I_{M_t} + μ κ^2 Gᴴ Φᴴ Φ G)`. -/
noncomputable def precodingAugQuadMatrix (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu ε : ℝ) : Matrix (Fin M_t) (Fin M_t) ℂ :=
  precodingQuadMatrix κ α G H Φ U F + ((ε : ℝ) : ℂ) •
    ((lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
      ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G))

/-- Definitional equation for `ActiveITS.precodingAugQuadMatrix`. -/
theorem precodingAugQuadMatrix_def (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu ε : ℝ) :
    precodingAugQuadMatrix κ α G H Φ U F lam mu ε =
      precodingQuadMatrix κ α G H Φ U F + ((ε : ℝ) : ℂ) •
        ((lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
          ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)) := rfl

/-- The augmented quadratic matrix `Q̂(ε)` is Hermitian whenever each `F_k` is Hermitian. -/
theorem precodingAugQuadMatrix_isHermitian (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).IsHermitian) (lam mu ε : ℝ) :
    (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).IsHermitian := by
  rw [precodingAugQuadMatrix_def]
  have hGF : (Gᴴ * Φᴴ * Φ * G).IsHermitian := by
    rw [conj_channel_gram_eq]; exact Matrix.isHermitian_conjTranspose_mul_self (Φ * G)
  exact (precodingQuadMatrix_isHermitian κ α G H Φ U F hF).add
    (isHermitian_ofReal_smul ε ((isHermitian_ofReal_smul lam Matrix.isHermitian_one).add
      (isHermitian_ofReal_smul (mu * κ ^ 2) hGF)))

private theorem weighted_gram_posDef (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    ((lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
      ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)).PosDef := by
  rw [conj_channel_gram_eq]
  exact (Matrix.PosDef.one.smul (ofReal_pos_complex hlam)).add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self (Φ * G)).smul
      (ofReal_nonneg_complex (mul_nonneg hmu (sq_nonneg κ))))

private theorem re_trace_weighted_gram (κ lam mu : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    (W_kᴴ * ((lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
        ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)) * W_k).trace.re =
      lam * frobeniusNormSq W_k +
        mu * (((κ ^ 2 : ℝ) : ℂ) • (W_kᴴ * Gᴴ * Φᴴ * Φ * G * W_k)).trace.re := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul,
    show W_kᴴ * ((lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
        ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)) * W_k =
      (lam : ℂ) • (W_kᴴ * W_k) + (mu : ℂ) • (((κ ^ 2 : ℝ) : ℂ) • (W_kᴴ * Gᴴ * Φᴴ * Φ * G * W_k)) by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        smul_smul, Complex.ofReal_mul, Matrix.mul_assoc]]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

/-- The augmented quadratic matrix `Q̂(ε)` is positive definite whenever `ε > 0`, `λ > 0`,
`μ ≥ 0`, `α_k ≥ 0`, and `F_k` is positive semidefinite for all `k`. -/
theorem precodingAugQuadMatrix_posDef (κ : ℝ) (α : Fin K → ℝ)
    (hα : ∀ k, 0 ≤ α k) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) {lam mu ε : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hε : 0 < ε) :
    (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef := by
  rw [precodingAugQuadMatrix_def]
  exact Matrix.PosDef.posSemidef_add (precodingQuadMatrix_posSemidef κ α hα G H Φ U F hF)
    ((weighted_gram_posDef κ G Φ hlam hmu).smul (ofReal_pos_complex hε))

/-- Lagrangian `L(W, ε)` associated with the combined power constraint of the dual precoding
subproblem. -/
noncomputable def precodingLagrangian (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (ε : ℝ) : ℝ :=
  (∑ k : Fin K, ((W k)ᴴ * precodingAugQuadMatrix κ α G H Φ U F lam mu ε * W k).trace.re) -
    (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re) -
    (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) -
    ε * combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ)

/-- Definitional equation for `ActiveITS.precodingLagrangian`. -/
theorem precodingLagrangian_def (κ δ P_BS_max P_ITS_max : ℝ)
    (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (ε : ℝ) :
    precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W ε =
      (∑ k : Fin K, ((W k)ᴴ * precodingAugQuadMatrix κ α G H Φ U F lam mu ε * W k).trace.re) -
        (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k)).trace.re) -
        (∑ k : Fin K, (((α k * κ : ℝ) : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k)).trace.re) -
        ε * combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ) := rfl

/-- Combined power residual `f(W)` appearing in the complementary slackness KKT condition and
bisection search. -/
noncomputable def combinedResidual (κ δ P_BS_max P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  lam * bsPowerUsed W +
    mu * (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) -
    combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ)

/-- Definitional equation for `ActiveITS.combinedResidual`. -/
theorem combinedResidual_def (κ δ P_BS_max P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W =
      lam * bsPowerUsed W +
        mu * (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) -
        combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ) := rfl

/-- Decomposition `L(W, ε) = J(W) + ε f(W)` relating the Lagrangian to the objective and combined
power residual. -/
theorem precodingLagrangian_eq_obj_add_mul_residual
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (ε : ℝ) :
    precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W ε =
      precodingSubproblemObj κ α G H Φ U F W +
        ε * combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W := by
  rw [precodingLagrangian_def, precodingSubproblemObj_def, combinedResidual_def]
  have hquad :
      (∑ k : Fin K, ((W k)ᴴ * precodingAugQuadMatrix κ α G H Φ U F lam mu ε * W k).trace.re) =
        (∑ k : Fin K, ((W k)ᴴ * precodingQuadMatrix κ α G H Φ U F * W k).trace.re) +
          ε * (lam * bsPowerUsed W + mu * (∑ k : Fin K,
            (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re)) := by
    rw [bsPowerUsed_def, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [precodingAugQuadMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Complex.add_re, re_trace_ofReal_smul,
      re_trace_weighted_gram κ lam mu G Φ (W k)]; ring
  rw [hquad]; ring

/-- Closed-form KKT precoding matrix `W_k(ε) = α_k κ Q̂(ε)⁻¹ Gᴴ Φᴴ H_k U_k F_k`. -/
noncomputable def optPrecoder (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu ε : ℝ) :
    Fin K → Matrix (Fin M_t) (Fin s) ℂ :=
  fun k ↦ ((α k * κ : ℝ) : ℂ) •
    ((precodingAugQuadMatrix κ α G H Φ U F lam mu ε)⁻¹ * Gᴴ * Φᴴ * H k * U k * F k)

/-- Definitional equation for `ActiveITS.optPrecoder`. -/
theorem optPrecoder_def (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu ε : ℝ) (k : Fin K) :
    optPrecoder κ α G H Φ U F lam mu ε k = ((α k * κ : ℝ) : ℂ) •
      ((precodingAugQuadMatrix κ α G H Φ U F lam mu ε)⁻¹ * Gᴴ * Φᴴ * H k * U k * F k) := rfl

/-- Specialization of `optPrecoder` at `ε = 0`, reducing `Q̂(0)⁻¹` to `Q⁻¹`. -/
theorem optPrecoder_zero (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (lam mu : ℝ) (k : Fin K) :
    optPrecoder κ α G H Φ U F lam mu 0 k = ((α k * κ : ℝ) : ℂ) •
      ((precodingQuadMatrix κ α G H Φ U F)⁻¹ * Gᴴ * Φᴴ * H k * U k * F k) := by
  rw [optPrecoder_def, precodingAugQuadMatrix_def]; simp

private theorem lagrangian_summand_complete_square (κ α_k : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (F_k : Matrix (Fin s) (Fin s) ℂ) (hF : F_k.IsHermitian)
    {Qhat : Matrix (Fin M_t) (Fin M_t) ℂ} (hQhat : Qhat.PosDef)
    (W_k : Matrix (Fin M_t) (Fin s) ℂ) :
    let Wopt_k := ((α_k * κ : ℝ) : ℂ) • (Qhat⁻¹ * Gᴴ * Φᴴ * H_k * U_k * F_k);
    (W_kᴴ * Qhat * W_k).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * W_k)).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * W_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re =
      (Wopt_kᴴ * Qhat * Wopt_k).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * Wopt_k)).trace.re -
        (((α_k * κ : ℝ) : ℂ) • (F_k * Wopt_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re +
        ((W_k - Wopt_k)ᴴ * Qhat * (W_k - Wopt_k)).trace.re := by
  intro Wopt_k
  let D := W_k - Wopt_k; let B := ((α_k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H_k * U_k * F_k)
  have hWopt_eq : Wopt_k = Qhat⁻¹ * B := by simp only [Wopt_k, B, Matrix.mul_smul, Matrix.mul_assoc]
  have hW_split : W_k = Wopt_k + D := by simp [D]
  have hquad_exp : W_kᴴ * Qhat * W_k =
      Wopt_kᴴ * Qhat * Wopt_k + Wopt_kᴴ * Qhat * D + Dᴴ * Qhat * Wopt_k + Dᴴ * Qhat * D := by
    rw [hW_split, Matrix.conjTranspose_add]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hcross1 : Wopt_kᴴ * Qhat * D = ((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * D) := by
    rw [show Wopt_kᴴ * Qhat * D = Bᴴ * (Qhat⁻¹ * Qhat) * D by
      rw [hWopt_eq, Matrix.conjTranspose_mul, posDef_inv_conjTranspose hQhat]
      simp only [Matrix.mul_assoc], posDef_inv_mul_self hQhat, Matrix.mul_one]
    simp only [B, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF.eq,
      Matrix.smul_mul, Matrix.mul_assoc]
  have hcross2_tr : (Dᴴ * Qhat * Wopt_k).trace =
      (((α_k * κ : ℝ) : ℂ) • (F_k * Dᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace := by
    rw [show Dᴴ * Qhat * Wopt_k = Dᴴ * B by
      rw [show Dᴴ * Qhat * Wopt_k = Dᴴ * (Qhat * Qhat⁻¹) * B by
        rw [hWopt_eq]; simp only [Matrix.mul_assoc], posDef_mul_inv_self hQhat, Matrix.mul_one]]
    simp only [B, Matrix.mul_smul, Matrix.trace_smul, trace_linear_comm G H_k Φ U_k F_k Dᴴ]
  have hlin1 : (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * W_k)).trace.re =
      (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * Wopt_k)).trace.re +
        (((α_k * κ : ℝ) : ℂ) • (F_k * U_kᴴ * H_kᴴ * Φ * G * D)).trace.re := by
    rw [hW_split, Matrix.mul_add, smul_add, Matrix.trace_add, Complex.add_re]
  have hlin2 : (((α_k * κ : ℝ) : ℂ) • (F_k * W_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re =
      (((α_k * κ : ℝ) : ℂ) • (F_k * Wopt_kᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re +
        (((α_k * κ : ℝ) : ℂ) • (F_k * Dᴴ * Gᴴ * Φᴴ * H_k * U_k)).trace.re := by
    rw [hW_split, Matrix.conjTranspose_add]
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.trace_add, Complex.add_re]
  rw [hquad_exp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
    Complex.add_re, Complex.add_re, hcross1, congrArg Complex.re hcross2_tr, hlin1, hlin2]; ring

/-- Exact completing-the-square identity for the Lagrangian around `optPrecoder`. -/
theorem precodingLagrangian_eq_opt_add_quad
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).IsHermitian) (lam mu ε : ℝ)
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W ε =
      precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu
          (optPrecoder κ α G H Φ U F lam mu ε) ε +
        ∑ k : Fin K, ((W k - optPrecoder κ α G H Φ U F lam mu ε k)ᴴ *
          precodingAugQuadMatrix κ α G H Φ U F lam mu ε *
          (W k - optPrecoder κ α G H Φ U F lam mu ε k)).trace.re := by
  let Qhat := precodingAugQuadMatrix κ α G H Φ U F lam mu ε
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦
    lagrangian_summand_complete_square κ (α k) G (H k) Φ (U k) (F k) (hF k) hQhat (W k)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [precodingLagrangian_def, precodingLagrangian_def]; dsimp only [optPrecoder] at *; linarith

/-- **Global Lagrangian optimality of `W_k(ε)`**: whenever `Q̂(ε)` is positive definite and each
`F_k` is Hermitian, `optPrecoder ... ε` globally minimizes `L(W, ε)` over all `W`. -/
theorem optPrecoder_minimizes_lagrangian
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).IsHermitian) (lam mu ε : ℝ)
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu
        (optPrecoder κ α G H Φ U F lam mu ε) ε ≤
      precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W ε := by
  rw [precodingLagrangian_eq_opt_add_quad κ δ P_BS_max P_ITS_max α G H Φ U F hF lam mu ε hQhat W]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    re_trace_posSemidef_nonneg (hQhat.posSemidef.conjTranspose_mul_mul_same
      (W k - optPrecoder κ α G H Φ U F lam mu ε k))]

/-- **KKT sufficiency for the dual subproblem**: if `ε ≥ 0`, `Q̂(ε)` is positive definite,
`f(W(ε)) ≤ 0`, and complementary slackness `ε f(W(ε)) = 0` holds (covering both `ε = 0` when
`Q ≻ 0` and `ε > 0` when `f(W(ε)) = 0`), then `W(ε)` is globally optimal for the combined
power-constrained subproblem and attains `g(λ, μ)`. -/
theorem optPrecoder_optimal_for_combined
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).IsHermitian) (lam mu ε : ℝ) (hε : 0 ≤ ε)
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (hfeas : combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) ≤ 0)
    (hcomp : ε * combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) = 0) :
    combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu
        (optPrecoder κ α G H Φ U F lam mu ε) ∧
      (∀ W : Fin K → Matrix (Fin M_t) (Fin s) ℂ,
        combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W →
          precodingSubproblemObj κ α G H Φ U F (optPrecoder κ α G H Φ U F lam mu ε) ≤
            precodingSubproblemObj κ α G H Φ U F W) ∧
      precodingSubproblemObj κ α G H Φ U F (optPrecoder κ α G H Φ U F lam mu ε) =
        precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu := by
  let Wopt := optPrecoder κ α G H Φ U F lam mu ε
  have hcons : combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu Wopt := by
    rw [combinedPowerConstraint_def]; rw [combinedResidual_def] at hfeas; exact sub_nonpos.mp hfeas
  have hmin (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
      (hW : combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W) :
      precodingSubproblemObj κ α G H Φ U F Wopt ≤ precodingSubproblemObj κ α G H Φ U F W := by
    have hW_res : combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W ≤ 0 := by
      rw [combinedPowerConstraint_def] at hW; rw [combinedResidual_def]; exact sub_nonpos.mpr hW
    have hlag :=
      optPrecoder_minimizes_lagrangian κ δ P_BS_max P_ITS_max α G H Φ U F hF lam mu ε hQhat W
    rw [precodingLagrangian_eq_obj_add_mul_residual,
      precodingLagrangian_eq_obj_add_mul_residual, hcomp, add_zero] at hlag
    linarith [mul_nonpos_of_nonneg_of_nonpos hε hW_res]
  refine ⟨hcons, hmin, ?_⟩
  rw [precodingDualFn_def]
  have hub : ∀ r ∈ precodingSubproblemObj κ α G H Φ U F ''
      {W : Fin K → Matrix (Fin M_t) (Fin s) ℂ |
        combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam mu W},
      precodingSubproblemObj κ α G H Φ U F Wopt ≤ r := by
    rintro _ ⟨W, hW, rfl⟩; exact hmin W hW
  exact le_antisymm (le_csInf ⟨_, ⟨Wopt, hcons, rfl⟩⟩ hub) (csInf_le ⟨_, hub⟩ ⟨Wopt, hcons, rfl⟩)

private theorem posDef_add_smul_inv_quad_antitone {m : ℕ}
    {Q M : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.PosSemidef) (hM : M.PosDef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    ((Q + ((ε₁ : ℝ) : ℂ) • M)⁻¹ * M * (Q + ((ε₁ : ℝ) : ℂ) • M)⁻¹ -
      (Q + ((ε₂ : ℝ) : ℂ) • M)⁻¹ * M * (Q + ((ε₂ : ℝ) : ℂ) • M)⁻¹).PosSemidef := by
  let S := CFC.sqrt M
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS1 {p : ℕ} (Y : Matrix (Fin m) (Fin p) ℂ) : S⁻¹ * (S * Y) = Y := by
    rw [← Matrix.mul_assoc, hS_inv_mul, Matrix.one_mul]
  have hS2 {p : ℕ} (Y : Matrix (Fin m) (Fin p) ℂ) : S * (S⁻¹ * Y) = Y := by
    rw [← Matrix.mul_assoc, hS_mul_inv, Matrix.one_mul]
  have hS_inv_herm : S⁻¹ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]
  let A := S⁻¹ * Q * S⁻¹
  have hA_psd : A.PosSemidef := by
    simpa only [A, hS_inv_herm] using hQ.conjTranspose_mul_mul_same S⁻¹
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  let U_A : Matrix (Fin m) (Fin m) ℂ := (hA_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU_mul : U_A * U_Aᴴ = 1 := by
    simpa [U_A, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hA_herm.eigenvectorUnitary.2
  have hU_hmul : U_Aᴴ * U_A = 1 := by
    simpa [U_A, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA_herm.eigenvectorUnitary.2
  have hA_diag : A = U_A * Matrix.diagonal (fun i ↦ (hA_herm.eigenvalues i : ℂ)) * U_Aᴴ := by
    simpa [U_A, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA_herm.spectral_theorem
  let D_inv : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun ε ↦ Matrix.diagonal (fun i ↦ (((hA_herm.eigenvalues i + ε)⁻¹ : ℝ) : ℂ))
  have hinv_quad {ε : ℝ} (hε_pos : 0 < ε) :
      (Q + ((ε : ℝ) : ℂ) • M)⁻¹ * M * (Q + ((ε : ℝ) : ℂ) • M)⁻¹ =
        S⁻¹ * (U_A * (D_inv ε * D_inv ε) * U_Aᴴ) * S⁻¹ := by
    let D := Matrix.diagonal (fun i ↦ ((hA_herm.eigenvalues i + ε : ℝ) : ℂ))
    have hD_mul : D_inv ε * D = 1 := by
      dsimp only [D_inv, D]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
        rw [inv_mul_cancel₀ (by linarith [hA_psd.eigenvalues_nonneg i] :
          hA_herm.eigenvalues i + ε ≠ 0), Complex.ofReal_one]
      · simp [hij]
    have hfac : Q + ((ε : ℝ) : ℂ) • M = S * (U_A * D * U_Aᴴ) * S := by
      have hD_split : D = Matrix.diagonal (fun i ↦ (hA_herm.eigenvalues i : ℂ)) +
          ((ε : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij]
      rw [hD_split, Matrix.mul_add, Matrix.add_mul, ← hA_diag, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU_mul]
      dsimp only [A]
      rw [show Q + ((ε : ℝ) : ℂ) • M =
          (S * S⁻¹) * Q * (S⁻¹ * S) + ((ε : ℝ) : ℂ) • (S * 1 * S) by
        rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hS_sq]]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hinv : (Q + ((ε : ℝ) : ℂ) • M)⁻¹ = S⁻¹ * (U_A * D_inv ε * U_Aᴴ) * S⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hfac, show (S⁻¹ * (U_A * D_inv ε * U_Aᴴ) * S⁻¹) * (S * (U_A * D * U_Aᴴ) * S) =
        S⁻¹ * (U_A * (D_inv ε * (U_Aᴴ * U_A) * D) * U_Aᴴ) * S by
          simp only [Matrix.mul_assoc, hS1],
        hU_hmul, Matrix.mul_one, hD_mul, Matrix.mul_one, hU_mul, Matrix.mul_one, hS_inv_mul]
    rw [hinv, ← hS_sq, show (S⁻¹ * (U_A * D_inv ε * U_Aᴴ) * S⁻¹) * (S * S) *
        (S⁻¹ * (U_A * D_inv ε * U_Aᴴ) * S⁻¹) =
      S⁻¹ * (U_A * (D_inv ε * (U_Aᴴ * U_A) * D_inv ε) * U_Aᴴ) * S⁻¹ by
        simp only [Matrix.mul_assoc, hS1, hS2],
      hU_hmul, Matrix.mul_one]
  rw [hinv_quad hε₁, hinv_quad (lt_of_lt_of_le hε₁ hε)]
  have hdiag_diff_psd : (D_inv ε₁ * D_inv ε₁ - D_inv ε₂ * D_inv ε₂).PosSemidef := by
    rw [show D_inv ε₁ * D_inv ε₁ - D_inv ε₂ * D_inv ε₂ =
      Matrix.diagonal (fun i ↦ ((((hA_herm.eigenvalues i + ε₁)⁻¹) ^ 2 -
        ((hA_herm.eigenvalues i + ε₂)⁻¹) ^ 2 : ℝ) : ℂ)) by
      dsimp only [D_inv]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, sq]]
    refine Matrix.PosSemidef.diagonal fun i ↦ ofReal_nonneg_complex ?_
    have h1 : 0 < hA_herm.eigenvalues i + ε₁ := by linarith [hA_psd.eigenvalues_nonneg i]
    have h2 : hA_herm.eigenvalues i + ε₁ ≤ hA_herm.eigenvalues i + ε₂ := by linarith
    linarith [pow_le_pow_left₀ (inv_nonneg.mpr (h1.le.trans h2)) (inv_anti₀ h1 h2) 2]
  rw [show S⁻¹ * (U_A * (D_inv ε₁ * D_inv ε₁) * U_Aᴴ) * S⁻¹ -
      S⁻¹ * (U_A * (D_inv ε₂ * D_inv ε₂) * U_Aᴴ) * S⁻¹ =
    S⁻¹ᴴ * (U_A * (D_inv ε₁ * D_inv ε₁ - D_inv ε₂ * D_inv ε₂) * U_Aᴴ) * S⁻¹ by
    rw [hS_inv_herm]; simp only [Matrix.mul_sub, Matrix.sub_mul]]
  exact (hdiag_diff_psd.mul_mul_conjTranspose_same U_A).conjTranspose_mul_mul_same S⁻¹

/-- **Antitone monotonicity of the bisection residual**: for `0 < ε₁ ≤ ε₂`, `λ > 0`, `μ ≥ 0`,
`α_k ≥ 0`, and `F_k succeq 0`, the combined power residual satisfies `f(W(ε₂)) ≤ f(W(ε₁))`. -/
theorem combinedResidual_antitone_in_eps
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu ε₁ ε₂ : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu (optPrecoder κ α G H Φ U F lam mu ε₂) ≤
      combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu (optPrecoder κ α G H Φ U F lam mu ε₁) := by
  let Q := precodingQuadMatrix κ α G H Φ U F
  let M : Matrix (Fin M_t) (Fin M_t) ℂ := (lam : ℂ) • (1 : Matrix (Fin M_t) (Fin M_t) ℂ) +
    ((mu * κ ^ 2 : ℝ) : ℂ) • (Gᴴ * Φᴴ * Φ * G)
  have hdiff_psd := posDef_add_smul_inv_quad_antitone
    (precodingQuadMatrix_posSemidef κ α hα G H Φ U F hF)
    (weighted_gram_posDef κ G Φ hlam hmu) hε₁ hε
  have hres_eq (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
      combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W =
        (∑ k : Fin K, ((W k)ᴴ * M * W k).trace.re) -
          combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ) := by
    rw [combinedResidual_def, bsPowerUsed_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact congrArg (· - _) (Finset.sum_congr rfl fun k _ ↦
      (re_trace_weighted_gram κ lam mu G Φ (W k)).symm)
  rw [hres_eq, hres_eq]; refine sub_le_sub_right (Finset.sum_le_sum fun k _ ↦ ?_) _
  let B_k := ((α k * κ : ℝ) : ℂ) • (Gᴴ * Φᴴ * H k * U k * F k)
  have hopt_quad {ε : ℝ} (hε_pos : 0 < ε) :
      (optPrecoder κ α G H Φ U F lam mu ε k)ᴴ * M * optPrecoder κ α G H Φ U F lam mu ε k =
        B_kᴴ * ((Q + ((ε : ℝ) : ℂ) • M)⁻¹ * M * (Q + ((ε : ℝ) : ℂ) • M)⁻¹) * B_k := by
    have hinv_herm : (Q + ((ε : ℝ) : ℂ) • M)⁻¹ᴴ = (Q + ((ε : ℝ) : ℂ) • M)⁻¹ := by
      simpa only [precodingAugQuadMatrix_def, Q, M] using
        posDef_inv_conjTranspose (precodingAugQuadMatrix_posDef κ α hα G H Φ U F hF hlam hmu hε_pos)
    rw [show optPrecoder κ α G H Φ U F lam mu ε k = (Q + ((ε : ℝ) : ℂ) • M)⁻¹ * B_k by
      simp only [optPrecoder_def, precodingAugQuadMatrix_def, Q, M, B_k, Matrix.mul_smul,
        Matrix.mul_assoc], Matrix.conjTranspose_mul, hinv_herm]; simp only [Matrix.mul_assoc]
  rw [hopt_quad hε₁, hopt_quad (lt_of_lt_of_le hε₁ hε)]
  have hcong := re_trace_posSemidef_nonneg (hdiff_psd.conjTranspose_mul_mul_same B_k)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hcong; linarith

/-- Dual subgradient component `f_{P_BS}(W) = ∑_k Tr(W_kᴴ W_k) - P_BS^max` with respect to `λ`. -/
noncomputable def dualSubgradientBs (P_BS_max : ℝ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  bsPowerUsed W - P_BS_max

/-- Definitional equation for `ActiveITS.dualSubgradientBs`. -/
theorem dualSubgradientBs_def (P_BS_max : ℝ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    dualSubgradientBs P_BS_max W = bsPowerUsed W - P_BS_max := rfl

/-- Dual subgradient component `f_{P_ITS}(W) = ∑_k Tr(κ^2 W_kᴴ Gᴴ Φᴴ Φ G W_k) - P̂_ITS^max`
with respect to `μ`. -/
noncomputable def dualSubgradientIts (κ δ P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : ℝ :=
  (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) -
    itsResidualBudget δ κ P_ITS_max Φ

/-- Definitional equation for `ActiveITS.dualSubgradientIts`. -/
theorem dualSubgradientIts_def (κ δ P_ITS_max : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    dualSubgradientIts κ δ P_ITS_max G Φ W =
      (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) -
        itsResidualBudget δ κ P_ITS_max Φ := rfl

/-- Decomposition of `combinedResidual` in terms of `dualSubgradientBs` and
`dualSubgradientIts`. -/
theorem combinedResidual_eq_linear_subgradients
    (κ δ P_BS_max P_ITS_max : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (lam mu : ℝ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W =
      lam * dualSubgradientBs P_BS_max W + mu * dualSubgradientIts κ δ P_ITS_max G Φ W := by
  rw [combinedResidual_def, combinedPowerBudget_def, dualSubgradientBs_def,
    dualSubgradientIts_def]; ring

/-- Standard Lagrangian dual function `d(λ, μ) = inf_W (J(W) + λ f_{P_BS}(W) + μ f_{P_ITS}(W))`
obtained by evaluating the unconstrained infimum of `precodingLagrangian` at `ε = 1`. -/
noncomputable def precodingLagrangianDualFn
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (lam mu : ℝ) : ℝ :=
  sInf (Set.range fun W : Fin K → Matrix (Fin M_t) (Fin s) ℂ ↦
    precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W 1)

/-- Definitional equation for `ActiveITS.precodingLagrangianDualFn`. -/
theorem precodingLagrangianDualFn_def
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (lam mu : ℝ) :
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu =
      sInf (Set.range fun W : Fin K → Matrix (Fin M_t) (Fin s) ℂ ↦
        precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W 1) := rfl

private theorem lagrangian_one_bddBelow
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    BddBelow (Set.range fun W : Fin K → Matrix (Fin M_t) (Fin s) ℂ ↦
      precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu W 1) := by
  refine ⟨-(∑ k : Fin K, α k * (F k).trace.re) -
      combinedPowerBudget lam mu P_BS_max (itsResidualBudget δ κ P_ITS_max Φ), ?_⟩
  rintro _ ⟨W, rfl⟩; dsimp only
  rw [precodingLagrangian_eq_obj_add_mul_residual, one_mul, combinedResidual_def]
  have hJ := precodingSubproblemObj_ge_neg_sum_trace κ α hα G H Φ U F hF W
  have hbs : 0 ≤ lam * bsPowerUsed W := mul_nonneg hlam (by
    rw [bsPowerUsed_def]; exact Finset.sum_nonneg fun k _ ↦ frobeniusNormSq_nonneg (W k))
  have hits : 0 ≤ mu * (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) •
      ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) :=
    mul_nonneg hmu (Finset.sum_nonneg fun k _ ↦ by
      rw [re_trace_ofReal_smul,
        show (W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k = (Φ * G * W k)ᴴ * (Φ * G * W k) by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
        ← frobeniusNormSq_eq_re_trace_conjTranspose_mul]
      exact mul_nonneg (sq_nonneg κ) (frobeniusNormSq_nonneg _))
  linarith

private theorem lagrangianDualFn_le_eval
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu ≤
      precodingSubproblemObj κ α G H Φ U F W +
        combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W := by
  rw [precodingLagrangianDualFn_def, ← one_mul (combinedResidual _ _ _ _ _ _ _ _ W),
    ← precodingLagrangian_eq_obj_add_mul_residual]
  exact csInf_le (lagrangian_one_bddBelow κ δ P_BS_max P_ITS_max α hα G H Φ U F hF hlam hmu)
    ⟨W, rfl⟩

/-- For any `λ ≥ 0` and `μ ≥ 0`, the Lagrangian dual function `d(λ, μ)` is bounded above by the
constrained dual function `g(λ, μ)`. -/
theorem precodingLagrangianDualFn_le_dualFn
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hPBS : 0 ≤ P_BS_max) (hPITS : 0 ≤ itsResidualBudget δ κ P_ITS_max Φ) :
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu ≤
      precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu := by
  rw [precodingDualFn_def]
  refine le_csInf (Set.Nonempty.image (precodingSubproblemObj κ α G H Φ U F)
    ⟨0, zero_mem_combined_feasible G Φ hlam hmu hPBS hPITS⟩) ?_
  rintro _ ⟨W, hW, rfl⟩
  have hle := lagrangianDualFn_le_eval κ δ P_BS_max P_ITS_max α hα G H Φ U F hF hlam hmu W
  rw [Set.mem_ofPred_eq, combinedPowerConstraint_def] at hW
  linarith [show combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu W ≤ 0 by
    rw [combinedResidual_def]; exact sub_nonpos.mpr hW]

/-- **Supergradient inequality for `(f_{P_BS}, f_{P_ITS})`**: at the unconstrained Lagrangian
minimizer `W⋆ = W(1)` for `(λ, μ)` (`λ > 0`, `μ ≥ 0`), `(f_{P_BS}(W⋆), f_{P_ITS}(W⋆))` is a
supergradient of the concave Lagrangian dual function `d(λ, μ)`. -/
theorem precodingLagrangianDualFn_supergradient
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu lam' mu' : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hlam' : 0 ≤ lam') (hmu' : 0 ≤ mu') :
    let Wstar := optPrecoder κ α G H Φ U F lam mu 1
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam' mu' ≤
      precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu +
        (lam' - lam) * dualSubgradientBs P_BS_max Wstar +
        (mu' - mu) * dualSubgradientIts κ δ P_ITS_max G Φ Wstar := by
  intro Wstar
  have hd_val : precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu =
      precodingLagrangian κ δ P_BS_max P_ITS_max α G H Φ U F lam mu Wstar 1 := by
    rw [precodingLagrangianDualFn_def]
    exact le_antisymm
      (csInf_le (lagrangian_one_bddBelow κ δ P_BS_max P_ITS_max α hα G H Φ U F hF hlam.le hmu)
        ⟨Wstar, rfl⟩)
      (le_csInf ⟨_, ⟨Wstar, rfl⟩⟩ fun _ ⟨W, hr⟩ ↦ hr ▸ optPrecoder_minimizes_lagrangian κ δ
        P_BS_max P_ITS_max α G H Φ U F (fun k ↦ (hF k).isHermitian) lam mu 1
        (precodingAugQuadMatrix_posDef κ α hα G H Φ U F hF hlam hmu zero_lt_one) W)
  have hd'_le := lagrangianDualFn_le_eval κ δ P_BS_max P_ITS_max α hα G H Φ U F hF hlam' hmu' Wstar
  rw [hd_val, precodingLagrangian_eq_obj_add_mul_residual, one_mul,
    combinedResidual_eq_linear_subgradients]
  rw [combinedResidual_eq_linear_subgradients] at hd'_le; linarith

/-- **KKT supergradient bound for `g(λ, μ)`**: at any KKT solution `W⋆ = W(ε)` of the dual
subproblem (`ε ≥ 0`, `Q̂(ε)` positive definite, `f(W(ε)) ≤ 0`, `ε f(W(ε)) = 0`), the Lagrangian
dual function at any `(λ', μ') ≥ 0` satisfies the scaled supergradient upper bound in terms of
`g(λ, μ)` and `(f_{P_BS}(W⋆), f_{P_ITS}(W⋆))`. -/
theorem precodingDualFn_kkt_dual_bound
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu ε lam' mu' : ℝ} (hε : 0 ≤ ε) (hlam' : 0 ≤ lam') (hmu' : 0 ≤ mu')
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (hfeas : combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) ≤ 0)
    (hcomp : ε * combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) = 0) :
    let Wstar := optPrecoder κ α G H Φ U F lam mu ε
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam' mu' ≤
      precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu +
        (lam' - ε * lam) * dualSubgradientBs P_BS_max Wstar +
        (mu' - ε * mu) * dualSubgradientIts κ δ P_ITS_max G Φ Wstar := by
  intro Wstar
  have hkkt := optPrecoder_optimal_for_combined κ δ P_BS_max P_ITS_max α G H Φ U F
    (fun k ↦ (hF k).isHermitian) lam mu ε hε hQhat hfeas hcomp
  have hd'_le := lagrangianDualFn_le_eval κ δ P_BS_max P_ITS_max α hα G H Φ U F hF hlam' hmu' Wstar
  have hcomp_expanded : ε * (lam * dualSubgradientBs P_BS_max Wstar +
      mu * dualSubgradientIts κ δ P_ITS_max G Φ Wstar) = 0 := by
    rwa [← combinedResidual_eq_linear_subgradients]
  rw [hkkt.2.2.symm]; rw [combinedResidual_eq_linear_subgradients] at hd'_le; linarith

/-- **Quasiconcave supergradient property of `(f_{P_BS}, f_{P_ITS})` for `g(λ, μ)`**: at any KKT
solution `W⋆ = W(ε)` of the dual subproblem, any `(λ', μ')` achieving `g(λ, μ) < g(λ', μ')`
satisfies `(λ' - λ) f_{P_BS}(W⋆) + (μ' - μ) f_{P_ITS}(W⋆) > 0`. -/
theorem precodingDualFn_quasiconcave_supergradient
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu ε lam' mu' : ℝ} (hε : 0 ≤ ε)
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (hfeas : combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) ≤ 0)
    (hcomp : ε * combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) = 0)
    (hgt : precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu <
      precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam' mu') :
    let Wstar := optPrecoder κ α G H Φ U F lam mu ε
    0 < (lam' - lam) * dualSubgradientBs P_BS_max Wstar +
      (mu' - mu) * dualSubgradientIts κ δ P_ITS_max G Φ Wstar := by
  intro Wstar
  have hkkt := optPrecoder_optimal_for_combined κ δ P_BS_max P_ITS_max α G H Φ U F
    (fun k ↦ (hF k).isHermitian) lam mu ε hε hQhat hfeas hcomp
  have hnot_feas : ¬ combinedPowerConstraint κ δ P_BS_max P_ITS_max G Φ lam' mu' Wstar := by
    intro hW'
    have hle := csInf_le (precodingSubproblemObj_bddBelow_image κ α hα G H Φ U F hF _)
      ⟨Wstar, Set.mem_ofPred_eq.mpr hW', rfl⟩
    rw [← precodingDualFn_def, hkkt.2.2] at hle; linarith
  rw [combinedPowerConstraint_def, not_le] at hnot_feas
  have hres' : 0 < combinedResidual κ δ P_BS_max P_ITS_max G Φ lam' mu' Wstar := by
    rw [combinedResidual_def]; linarith
  rw [combinedResidual_eq_linear_subgradients] at hres' hfeas; linarith

/-- **Subgradient ascent direction property**: for any primal feasible precoder `W_feas` and any
`(λ', μ') ≥ 0`, the inner product of `(λ' - ε λ, μ' - ε μ)` with the subgradient vector
`(f_{P_BS}(W(ε)), f_{P_ITS}(W(ε)))` dominates the duality gap `d(λ', μ') - J(W_feas)`. -/
theorem dualSubgradient_ascent_direction
    (κ δ P_BS_max P_ITS_max : ℝ) (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    {lam mu ε lam' mu' : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hε : 0 ≤ ε)
    (hlam' : 0 ≤ lam') (hmu' : 0 ≤ mu')
    (hQhat : (precodingAugQuadMatrix κ α G H Φ U F lam mu ε).PosDef)
    (hfeas : combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) ≤ 0)
    (hcomp : ε * combinedResidual κ δ P_BS_max P_ITS_max G Φ lam mu
      (optPrecoder κ α G H Φ U F lam mu ε) = 0)
    {W_feas : Fin K → Matrix (Fin M_t) (Fin s) ℂ}
    (hBS_feas : bsPowerUsed W_feas ≤ P_BS_max)
    (hITS_feas : itsPowerUsed κ δ G Φ W_feas ≤ P_ITS_max) :
    let Wstar := optPrecoder κ α G H Φ U F lam mu ε
    precodingLagrangianDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam' mu' -
        precodingSubproblemObj κ α G H Φ U F W_feas ≤
      (lam' - ε * lam) * dualSubgradientBs P_BS_max Wstar +
        (mu' - ε * mu) * dualSubgradientIts κ δ P_ITS_max G Φ Wstar := by
  intro Wstar
  have hbound := precodingDualFn_kkt_dual_bound κ δ P_BS_max P_ITS_max α hα G H Φ U F hF
    hε hlam' hmu' hQhat hfeas hcomp
  have hkkt := optPrecoder_optimal_for_combined κ δ P_BS_max P_ITS_max α G H Φ U F
    (fun k ↦ (hF k).isHermitian) lam mu ε hε hQhat hfeas hcomp
  have hg_le : precodingDualFn κ δ P_BS_max P_ITS_max α G H Φ U F lam mu ≤
      precodingSubproblemObj κ α G H Φ U F W_feas := by
    rw [← hkkt.2.2, itsPowerUsed_le_iff_trace_le] at *
    refine hkkt.2.1 W_feas ?_
    rw [combinedPowerConstraint_def, combinedPowerBudget_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hBS_feas hlam)
      (mul_le_mul_of_nonneg_left hITS_feas hmu)
  linarith

end KKTAndSubgradient

end Papers.arxiv_2206_13801
