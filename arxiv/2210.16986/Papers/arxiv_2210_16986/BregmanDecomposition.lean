module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Feng Qi, Zhigang Hua, Daohong
   Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang, "A Practical Distributed ADMM Solver for
   Billion-Scale Generalized Assignment Problems", arXiv:2210.16986,
   https://arxiv.org/abs/2210.16986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2210_16986.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bregman Divergence Decomposition and Convexity of the Proximal Generator

Formalizes Section 3.2 of Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian, Ziqi Liu, Hua Wu,
Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for Billion-Scale
Generalized Assignment Problems"* (`arXiv:2210.16986`, `main.tex:394–438`).

Reuses the Frobenius inner product space `Matrix.frobeniusInnerProductSpace` from
`TauCeti.Analysis.Matrix.Frobenius`, `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` from
`CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`, and first-order convexity
lemmas from `CslibFrontier.Foundations.Analysis.Convex.FirstOrder`.

## Main results

* `Papers.arxiv_2210_16986.hadamardSum_eq_frobenius_inner`,
  `Papers.arxiv_2210_16986.matrixBregmanDiv_eq_hadamard`,
  `Papers.arxiv_2210_16986.matrixBregmanDiv_nonneg_of_convex`: equivalence of the paper's
  Hadamard-sum Bregman divergence (Eq. `BregmanDivergence`, `main.tex:407`) with `bregmanDiv`
  under the Frobenius inner product and nonnegativity for convex differentiable generators.
* `Papers.arxiv_2210_16986.hasGradientAt_omega2`: exact Frobenius Fréchet gradient of
  `Ω₂(X) = β tr(Xᵀ X) - (ρ / 2) ∑_s w_sᵀ X Xᵀ w_s` (Eq. `Omega2`, `main.tex:413`).
* `Papers.arxiv_2210_16986.bregmanStep1SmoothObj_eq_decomposed_add_const`,
  `Papers.arxiv_2210_16986.bregmanStep1_isMin_iff_decomposed`: exact cancellation of `f(X)`
  and the non-separable quadratic terms (Eq. `ADMMS1c` ↔ Eq. `ADMMS1z`, `main.tex:398–424`).
* `Papers.arxiv_2210_16986.decomposedStep1_separable_iff`: exact decomposition of
  Eq. (`ADMMS1z`) into independent per-cluster subproblems (Eq. `ADMMS1y`, `main.tex:427–437`).
* `Papers.arxiv_2210_16986.omega2_convexOn_iff_quadForm`,
  `Papers.arxiv_2210_16986.omega2_convexOn_of_abs_le_one`,
  `Papers.arxiv_2210_16986.omega2_not_convex_of_unbounded_features`: exact quadratic-form
  criterion for convexity of `Ω₂`, sufficiency of `β ≥ (ρ / 2) I (M + N)` when `|w_{s,i}| ≤ 1`,
  and counterexample showing that without a feature-magnitude bound `β = (ρ / 2) I (M + N)`
  (`main.tex:425`) does not suffice.
-/

public section

namespace Papers.arxiv_2210_16986

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Cslib.MachineLearning.OnlineLearning.OCO

/-! ### Matrix Bregman Divergence via Frobenius Inner Product and Hadamard Sum -/

/-- The paper's matrix inner-product notation `1ᵀ (A ∘ B) 1 = ∑_{i,j} (A ⊙ B)_{i,j}`
(`main.tex:405–408`). -/
def hadamardSum {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, (A ⊙ B) i j

/-- Explicit double-sum formula `hadamardSum A B = ∑ i, ∑ j, A i j * B i j`. -/
theorem hadamardSum_eq_sum_mul {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    hadamardSum A B = ∑ i : I, ∑ j : J, A i j * B i j := by
  rfl

/-- `hadamardSum A B` equals the Frobenius inner product `⟪A, B⟫` from
`TauCeti.Analysis.Matrix.Frobenius`. -/
theorem hadamardSum_eq_frobenius_inner {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℝ) :
    hadamardSum A B = ⟪A, B⟫ := by
  rw [hadamardSum, Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- `hadamardSum A B` equals `tr(Aᵀ B)`. -/
theorem hadamardSum_eq_trace_transpose_mul {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℝ) :
    hadamardSum A B = (Aᵀ * B).trace := by
  rw [hadamardSum_eq_frobenius_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- Squared Frobenius norm of a real matrix equals `tr(Xᵀ X)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- `tr(Xᵀ X) = ∑ i, ∑ j, (X i j) ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J ℝ) :
    (Xᵀ * X).trace = ∑ i : I, ∑ j : J, (X i j) ^ 2 := by
  rw [← frobenius_norm_sq_eq_trace_transpose_mul, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- Matrix Bregman divergence `B_Ω(X, Y)` (Eq. `BregmanDivergence`, `main.tex:407`), directly
instantiating `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` on `Matrix I J ℝ` with the
Frobenius inner product space. -/
noncomputable abbrev matrixBregmanDiv {I J : Type*} [Fintype I] [Fintype J]
    (Ω : Matrix I J ℝ → ℝ) (gradΩ : Matrix I J ℝ → Matrix I J ℝ)
    (X Y : Matrix I J ℝ) : ℝ :=
  bregmanDiv Ω gradΩ X Y

/-- Formula for `matrixBregmanDiv` in the paper's Hadamard-sum notation (Eq. `BregmanDivergence`,
`main.tex:407`). -/
theorem matrixBregmanDiv_eq_hadamard {I J : Type*} [Fintype I] [Fintype J]
    (Ω : Matrix I J ℝ → ℝ) (gradΩ : Matrix I J ℝ → Matrix I J ℝ)
    (X Y : Matrix I J ℝ) :
    matrixBregmanDiv Ω gradΩ X Y = Ω X - Ω Y - hadamardSum (gradΩ Y) (X - Y) := by
  rw [matrixBregmanDiv, bregmanDiv, hadamardSum_eq_frobenius_inner]

/-- Additivity of the matrix Bregman divergence in its generator `(Ω, gradΩ)`. -/
theorem matrixBregmanDiv_add {I J : Type*} [Fintype I] [Fintype J]
    (Ω₁ Ω₂ : Matrix I J ℝ → ℝ) (grad₁ grad₂ : Matrix I J ℝ → Matrix I J ℝ)
    (X Y : Matrix I J ℝ) :
    matrixBregmanDiv (fun Z ↦ Ω₁ Z + Ω₂ Z) (fun Z ↦ grad₁ Z + grad₂ Z) X Y =
      matrixBregmanDiv Ω₁ grad₁ X Y + matrixBregmanDiv Ω₂ grad₂ X Y := by
  simp only [matrixBregmanDiv, bregmanDiv, inner_add_left]
  ring

private lemma smul_eq_of_smul_eq {R E : Type*} {s₁ s₂ : SMul R E}
    (hsmul : ∀ (r : R) (x : E), @SMul.smul R E s₁ r x = @SMul.smul R E s₂ r x) : s₁ = s₂ := by
  cases s₁; cases s₂
  congr
  funext r x
  exact hsmul r x

private lemma convexOn_cast {E : Type*} {K : Set E} {Ω : E → ℝ}
    {m₁ m₂ : AddCommMonoid E} {s₁ s₂ : SMul ℝ E}
    (hm : m₁ = m₂) (hs : s₁ = s₂)
    (h : @ConvexOn ℝ E ℝ _ _ m₁ _ _ s₁ _ K Ω) :
    @ConvexOn ℝ E ℝ _ _ m₂ _ _ s₂ _ K Ω := by
  subst hm; subst hs; exact h

/-- Nonnegativity of `matrixBregmanDiv` for any convex differentiable generator `Ω` on a set `K`,
via `CslibFrontier.Foundations.Analysis.Convex.FirstOrder.ConvexOn.add_inner_le_of_hasGradientAt`.
-/
theorem matrixBregmanDiv_nonneg_of_convex {I J : Type*} [Fintype I] [Fintype J]
    {K : Set (Matrix I J ℝ)} {Ω : Matrix I J ℝ → ℝ} {gradΩ : Matrix I J ℝ → Matrix I J ℝ}
    (hconv : ConvexOn ℝ K Ω) {X Y : Matrix I J ℝ} (hX : X ∈ K) (hY : Y ∈ K)
    (hgrad : HasGradientAt Ω (gradΩ Y) Y) :
    0 ≤ matrixBregmanDiv Ω gradΩ X Y := by
  have hle := ConvexOn.add_inner_le_of_hasGradientAt
    (convexOn_cast (AddCommMonoid.ext rfl) (smul_eq_of_smul_eq fun r A ↦ by
      apply ext_inner_right ℝ
      intro B
      have h1 : ⟪r • A, B⟫ = (starRingEnd ℝ) r * ⟪A, B⟫ :=
        Matrix.frobenius_inner_smul_left r A B
      have h2 := @inner_smul_left ℝ (Matrix I J ℝ) _ _ Matrix.frobeniusInnerProductSpace A B r
      exact h1.trans h2.symm) hconv)
    hY hX hgrad
  rw [matrixBregmanDiv, bregmanDiv]
  linarith

/-! ### The Two-Component Bregman Generator `Ω = Ω₁ + Ω₂` -/

/-- First Bregman generator component `Ω₁(X) = g(X) - f(X)` (Eq. `Omega1`, `main.tex:412`). -/
def omega1 {I J : Type*} (f g : Matrix I J ℝ → ℝ) (X : Matrix I J ℝ) : ℝ :=
  g X - f X

/-- Outer-product matrix `w (Yᵀ w)ᵀ` whose `(i, j)`-th entry is `w_i * (Yᵀ w)_j`. -/
def featureOuter {I J : Type*} [Fintype I] (w : I → ℝ) (Y : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ w i * (Yᵀ *ᵥ w) j

/-- Quadratic form identity `wᵀ X Xᵀ w = ‖Xᵀ w‖₂² = vecNormSq (Xᵀ *ᵥ w)`. -/
theorem dotProduct_mul_transpose_mulVec_eq_vecNormSq {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (X : Matrix I J ℝ) :
    dotProduct w ((X * Xᵀ) *ᵥ w) = vecNormSq (Xᵀ *ᵥ w) := by
  rw [vecNormSq_eq_sum_sq]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc ∑ i : I, w i * ∑ k : I, (∑ j : J, X i j * X k j) * w k
      = ∑ i : I, ∑ k : I, ∑ j : J, w i * X i j * (X k j * w k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ j : J, (∑ i : I, X i j * w i) * ∑ k : I, X k j * w k := by
          rw [Finset.sum_comm]
          trans (∑ k : I, ∑ j : J, ∑ i : I, w i * X i j * (X k j * w k))
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring

/-- Frobenius inner product with `featureOuter w Y` equals `⟨Yᵀ w, Hᵀ w⟩`. -/
theorem frobenius_inner_featureOuter {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (Y H : Matrix I J ℝ) :
    ⟪featureOuter w Y, H⟫ = ∑ j : J, (Yᵀ *ᵥ w) j * (Hᵀ *ᵥ w) j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [featureOuter, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Second Bregman generator component `Ω₂(X) = β tr(Xᵀ X) - (ρ / 2) ∑_s w_sᵀ X Xᵀ w_s`
(Eq. `Omega2`, `main.tex:413`). -/
noncomputable def omega2 {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (X : Matrix I J ℝ) : ℝ :=
  β * (Xᵀ * X).trace - (ρ / 2) * ∑ s : S, vecNormSq (Xᵀ *ᵥ C.coeff s)

/-- Explicit formula for `omega2` written in terms of `w_sᵀ X Xᵀ w_s` matching Eq. (`Omega2`). -/
theorem omega2_eq_trace_sub_quad {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (X : Matrix I J ℝ) :
    omega2 C ρ β X =
      β * (Xᵀ * X).trace - (ρ / 2) * ∑ s : S, dotProduct (C.coeff s) ((X * Xᵀ) *ᵥ C.coeff s) := by
  unfold omega2
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ (dotProduct_mul_transpose_mulVec_eq_vecNormSq _ _).symm

/-- Explicit gradient `∇ Ω₂(Y) = 2 β Y - ρ ∑_s w_s (Yᵀ w_s)ᵀ`. -/
def omega2Grad {I J S : Type*} [Fintype I] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (Y : Matrix I J ℝ) : Matrix I J ℝ :=
  (2 * β) • Y - ρ • ∑ s : S, featureOuter (C.coeff s) Y

/-- Exact quadratic expansion of `Ω₂`: `Ω₂(Y + H) - Ω₂(Y) - ⟪∇ Ω₂(Y), H⟫ = Ω₂(H)`. -/
theorem omega2_taylor_exact {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (Y H : Matrix I J ℝ) :
    omega2 C ρ β (Y + H) - omega2 C ρ β Y - ⟪omega2Grad C ρ β Y, H⟫ = omega2 C ρ β H := by
  unfold omega2 omega2Grad
  rw [inner_sub_left, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
    sum_inner]
  simp only [conj_trivial, frobenius_inner_featureOuter]
  rw [← frobenius_norm_sq_eq_trace_transpose_mul, ← frobenius_norm_sq_eq_trace_transpose_mul,
    ← frobenius_norm_sq_eq_trace_transpose_mul, norm_add_sq_real]
  have hsum :
      ∑ s : S, vecNormSq ((Y + H)ᵀ *ᵥ C.coeff s) - ∑ s : S, vecNormSq (Yᵀ *ᵥ C.coeff s) -
        2 * ∑ s : S, ∑ j : J, (Yᵀ *ᵥ C.coeff s) j * (Hᵀ *ᵥ C.coeff s) j =
      ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [vecNormSq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin : ((Y + H)ᵀ *ᵥ C.coeff s) j = (Yᵀ *ᵥ C.coeff s) j + (Hᵀ *ᵥ C.coeff s) j := by
      rw [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
    rw [hlin]
    ring
  linear_combination -(ρ / 2) * hsum

/-- Quadratic upper bound `|Ω₂(H)| ≤ (|β| + (|ρ| / 2) * ∑_s ‖w_s‖₂²) * ‖H‖_F²`. -/
theorem abs_omega2_le {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (H : Matrix I J ℝ) :
    |omega2 C ρ β H| ≤
      (|β| + |ρ| / 2 * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ‖H‖ ^ 2 := by
  unfold omega2
  rw [← frobenius_norm_sq_eq_trace_transpose_mul]
  have hquad_le :
      ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s) ≤
        (∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ‖H‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [vecNormSq_eq_sum_sq, frobenius_norm_sq_eq_trace_transpose_mul,
      trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun i ↦ C.coeff s i) (fun i ↦ H i j)
    simpa only [mul_comm] using hcs
  have hquad_nonneg : 0 ≤ ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s) :=
    Finset.sum_nonneg fun s _ ↦ vecNormSq_nonneg _
  calc |β * ‖H‖ ^ 2 - ρ / 2 * ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s)|
      ≤ |β * ‖H‖ ^ 2| + |ρ / 2 * ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s)| := abs_sub _ _
    _ = |β| * ‖H‖ ^ 2 + |ρ| / 2 * ∑ s : S, vecNormSq (Hᵀ *ᵥ C.coeff s) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖H‖), abs_mul, abs_div,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hquad_nonneg]
    _ ≤ |β| * ‖H‖ ^ 2 + |ρ| / 2 * ((∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ‖H‖ ^ 2) := by
          gcongr
    _ = (|β| + |ρ| / 2 * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ‖H‖ ^ 2 := by ring

private lemma hasGradientAt_of_isLittleO {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {g Y : E}
    (h : (fun X ↦ φ X - φ Y - ⟪g, X - Y⟫) =o[nhds Y] (fun X ↦ X - Y)) :
    HasGradientAt φ g Y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO]
  exact h

/-- `omega2Grad C ρ β Y` is the exact Frobenius Fréchet gradient of `omega2 C ρ β` at `Y`. -/
theorem hasGradientAt_omega2 {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (Y : Matrix I J ℝ) :
    HasGradientAt (omega2 C ρ β) (omega2Grad C ρ β Y) Y := by
  refine hasGradientAt_of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := |β| + |ρ| / 2 * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2 with hK_def
  have hK_nonneg : 0 ≤ K := by
    rw [hK_def]
    exact add_nonneg (abs_nonneg _)
      (mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num))
        (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have hδ : 0 < c / (K + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds Y hδ] with X hX
  rw [Metric.mem_ball, dist_eq_norm] at hX
  change ‖omega2 C ρ β X - omega2 C ρ β Y - ⟪omega2Grad C ρ β Y, X - Y⟫‖ ≤ c * ‖X - Y‖
  have hdiff := omega2_taylor_exact C ρ β Y (X - Y)
  rw [add_sub_cancel] at hdiff
  rw [hdiff, Real.norm_eq_abs]
  calc |omega2 C ρ β (X - Y)|
      ≤ K * ‖X - Y‖ ^ 2 := abs_omega2_le C ρ β (X - Y)
    _ = (K * ‖X - Y‖) * ‖X - Y‖ := by ring
    _ ≤ c * ‖X - Y‖ := by
          gcongr
          have h1 : K * ‖X - Y‖ ≤ K * (c / (K + 1)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hX) hK_nonneg
          have h2 : K * (c / (K + 1)) ≤ c := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < K + 1)]
            nlinarith
          exact h1.trans h2

/-! ### Exact Bregman Cancellation and Decomposition (`ADMMS1c` ↔ `ADMMS1z` ↔ `ADMMS1y`) -/

/-- Smooth Bregman-regularized Step 1 objective (Eq. `ADMMS1c`, `main.tex:400–402`), with
`Ω = Ω₁ + Ω₂`. -/
noncomputable def bregmanStep1SmoothObj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) : ℝ :=
  step1SmoothObj f C ρ X +
    matrixBregmanDiv
      (fun Z ↦ omega1 f g Z + omega2 C ρ β Z)
      (fun Z ↦ (gradG Z - gradF Z) + omega2Grad C ρ β Z)
      X Xt

/-- Extended-real Bregman-regularized Step 1 objective including `Φ` and `Ψ` (Eq. `ADMMS1c`,
`main.tex:400–402`). -/
noncomputable def bregmanStep1Obj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) : EReal :=
  (bregmanStep1SmoothObj f g gradF gradG C ρ β Xt X : EReal) +
    (∑ i : I, nonposIndicator (h i (X i))) +
    (∑ i : I, ∑ j : J, entryIndicator mode (X i j))

/-- Linear coefficient matrix `B` in Eq. (`ADMMS1y`), `main.tex:434`:
`B = -g'(X^{(t)}) + f'(X^{(t)}) + ρ ∑_s w_s (X^{(t)T} w_s - d_s + ν_s / ρ)ᵀ`. -/
noncomputable def bregmanLinearCoeff {I J S : Type*} [Fintype I] [Fintype S]
    (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ : ℝ) (Xt : Matrix I J ℝ) : Matrix I J ℝ :=
  -gradG Xt + gradF Xt +
    ρ • ∑ s : S, Matrix.of fun i j ↦
      C.coeff s i * ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ)

/-- Smooth decomposed Step 1 objective (Eq. `ADMMS1z`, `main.tex:419–422`):
`g(X) - 1ᵀ (g'(X^{(t)}) - f'(X^{(t)})) ∘ X 1 + β tr((X - X^{(t)})ᵀ (X - X^{(t)}))
  + ρ 1ᵀ (∑_s w_s (X^{(t)T} w_s - d_s + ν_s / ρ)ᵀ) ∘ X 1`. -/
noncomputable def decomposedStep1SmoothObj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) : ℝ :=
  g X - hadamardSum (gradG Xt - gradF Xt) X +
    β * ((X - Xt)ᵀ * (X - Xt)).trace +
    ρ * hadamardSum
      (∑ s : S, Matrix.of fun i j ↦
        C.coeff s i * ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ)) X

/-- Extended-real decomposed Step 1 objective including `Φ` and `Ψ` (Eq. `ADMMS1z`,
`main.tex:419–422`). -/
noncomputable def decomposedStep1Obj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) : EReal :=
  (decomposedStep1SmoothObj g gradF gradG C ρ β Xt X : EReal) +
    (∑ i : I, nonposIndicator (h i (X i))) +
    (∑ i : I, ∑ j : J, entryIndicator mode (X i j))

/-- The `X`-independent constant dropped when simplifying Eq. (`ADMMS1c`) to Eq. (`ADMMS1z`). -/
noncomputable def bregmanCancelConst {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ : ℝ) (Xt : Matrix I J ℝ) : ℝ :=
  f Xt - g Xt + ⟪gradG Xt - gradF Xt, Xt⟫ +
    (ρ / 2) * ∑ s : S, vecNormSq (fun j ↦ -C.target s j + C.dual s j / ρ) -
    (ρ / 2) * ∑ s : S, vecNormSq (Xtᵀ *ᵥ C.coeff s)

/-- Exact algebraic cancellation identity (Section 3.2, Eq. `ADMMS1c` → Eq. `ADMMS1z`,
`main.tex:398–424`): adding `B_{Ω₁ + Ω₂}(X, X^{(t)})` cancels both `f(X)` and the non-separable
quadratic terms `(ρ / 2) ∑_s ‖Xᵀ w_s‖₂²`, yielding `decomposedStep1SmoothObj` plus an exact
`X`-independent constant. -/
theorem bregmanStep1SmoothObj_eq_decomposed_add_const {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) :
    bregmanStep1SmoothObj f g gradF gradG C ρ β Xt X =
      decomposedStep1SmoothObj g gradF gradG C ρ β Xt X +
        bregmanCancelConst f g gradF gradG C ρ Xt := by
  unfold bregmanStep1SmoothObj decomposedStep1SmoothObj bregmanCancelConst
  rw [step1SmoothObj_eq, matrixBregmanDiv_add]
  simp only [matrixBregmanDiv, bregmanDiv, omega1, omega2, omega2Grad,
    hadamardSum_eq_frobenius_inner, inner_sub_left, inner_sub_right,
    Matrix.frobenius_inner_smul_left, sum_inner, conj_trivial, frobenius_inner_featureOuter]
  rw [← frobenius_norm_sq_eq_trace_transpose_mul, ← frobenius_norm_sq_eq_trace_transpose_mul,
    ← frobenius_norm_sq_eq_trace_transpose_mul, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_comm X Xt]
  have hinner_shift :
      ∀ s : S,
        ⟪Matrix.of fun i j ↦
            C.coeff s i * ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ), X⟫ =
          ∑ j : J, ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) *
            (Xᵀ *ᵥ C.coeff s) j := by
    intro s
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [hinner_shift]
  have hquad_cancel :
      (ρ / 2) * ∑ s : S, vecNormSq (fun j ↦ (Xᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) -
        (ρ / 2) * ∑ s : S, vecNormSq (Xᵀ *ᵥ C.coeff s) +
        (ρ / 2) * ∑ s : S, vecNormSq (Xtᵀ *ᵥ C.coeff s) +
        ρ * (∑ s : S, ∑ j : J, (Xtᵀ *ᵥ C.coeff s) j * (Xᵀ *ᵥ C.coeff s) j -
          ∑ s : S, ∑ j : J, (Xtᵀ *ᵥ C.coeff s) j * (Xtᵀ *ᵥ C.coeff s) j) =
      ρ * ∑ s : S, ∑ j : J,
          ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) * (Xᵀ *ᵥ C.coeff s) j +
        (ρ / 2) * ∑ s : S, vecNormSq (fun j ↦ -C.target s j + C.dual s j / ρ) -
        (ρ / 2) * ∑ s : S, vecNormSq (Xtᵀ *ᵥ C.coeff s) := by
    have h1 :
        ∑ s : S, ∑ j : J, (Xtᵀ *ᵥ C.coeff s) j * (Xtᵀ *ᵥ C.coeff s) j =
          ∑ s : S, vecNormSq (Xtᵀ *ᵥ C.coeff s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [vecNormSq_eq_sum_sq]
      simp only [sq]
    rw [h1]
    have h2 :
        ∑ s : S, vecNormSq (fun j ↦ (Xᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) -
          ∑ s : S, vecNormSq (Xᵀ *ᵥ C.coeff s) -
          ∑ s : S, vecNormSq (fun j ↦ -C.target s j + C.dual s j / ρ) =
        2 * ∑ s : S, ∑ j : J, (-C.target s j + C.dual s j / ρ) * (Xᵀ *ᵥ C.coeff s) j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [vecNormSq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h3 :
        ∑ s : S, ∑ j : J,
            ((Xtᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) * (Xᵀ *ᵥ C.coeff s) j =
          ∑ s : S, ∑ j : J, (Xtᵀ *ᵥ C.coeff s) j * (Xᵀ *ᵥ C.coeff s) j +
            ∑ s : S, ∑ j : J, (-C.target s j + C.dual s j / ρ) * (Xᵀ *ᵥ C.coeff s) j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linear_combination (ρ / 2) * h2 - ρ * h3
  linarith

private lemma ereal_add_coe_le_add_coe_iff (a b : EReal) (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  induction a <;> induction b <;> simp [← EReal.coe_add]

/-- Constant-shift identity between extended-real objectives `bregmanStep1Obj` (Eq. `ADMMS1c`)
and `decomposedStep1Obj` (Eq. `ADMMS1z`). -/
theorem bregmanStep1Obj_eq_decomposed_add_const {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) :
    bregmanStep1Obj f g gradF gradG h mode C ρ β Xt X =
      decomposedStep1Obj g gradF gradG h mode C ρ β Xt X +
        (bregmanCancelConst f g gradF gradG C ρ Xt : EReal) := by
  unfold bregmanStep1Obj decomposedStep1Obj
  rw [bregmanStep1SmoothObj_eq_decomposed_add_const, EReal.coe_add]
  ac_rfl

/-- When `X` satisfies all local and mode constraints, `decomposedStep1Obj` equals its real smooth
part coerced to `EReal`. -/
theorem decomposedStep1Obj_eq_coe_of_valid {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ)
    (hloc : ∀ i, h i (X i) ≤ 0) (hmode : MatrixSatisfiesMode mode X) :
    decomposedStep1Obj g gradF gradG h mode C ρ β Xt X =
      (decomposedStep1SmoothObj g gradF gradG C ρ β Xt X : EReal) := by
  unfold decomposedStep1Obj
  have h1 : ∑ i : I, nonposIndicator (h i (X i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ nonposIndicator_of_le (hloc i)
  have h2 : ∑ i : I, ∑ j : J, entryIndicator mode (X i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      entryIndicator_of_satisfies (matrixSatisfiesMode_iff.mp hmode i j)
  rw [h1, h2, add_zero, add_zero]

/-- When `X` violates any local or mode constraint, `decomposedStep1Obj` equals `⊤`. -/
theorem decomposedStep1Obj_eq_top_of_invalid {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ)
    (hinv : ¬ ((∀ i, h i (X i) ≤ 0) ∧ MatrixSatisfiesMode mode X)) :
    decomposedStep1Obj g gradF gradG h mode C ρ β Xt X = ⊤ := by
  unfold decomposedStep1Obj
  have h2_nn : (0 : EReal) ≤ ∑ i : I, ∑ j : J, entryIndicator mode (X i j) :=
    sum_entryIndicator_nonneg mode X
  have h2_ne_bot : (∑ i : I, ∑ j : J, entryIndicator mode (X i j)) ≠ ⊥ := fun hb ↦ by
    rw [hb] at h2_nn; exact not_le_of_gt EReal.bot_lt_zero h2_nn
  push Not at hinv
  by_cases h1 : ∀ i, h i (X i) ≤ 0
  · have h2 : ¬ MatrixSatisfiesMode mode X := hinv h1
    have houter_top : (∑ i : I, ∑ j : J, entryIndicator mode (X i j)) = ⊤ := by
      by_contra hnt
      exact h2 ((sum_entryIndicator_ne_top_iff mode X).mp hnt)
    have h10 : ∑ i : I, nonposIndicator (h i (X i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ nonposIndicator_of_le (h1 i)
    rw [h10, add_zero, houter_top, EReal.coe_add_top]
  · have h1top : (∑ i : I, nonposIndicator (h i (X i))) = ⊤ := by
      by_contra hnt
      exact h1 ((sum_nonposIndicator_ne_top_iff fun i ↦ h i (X i)).mp hnt)
    rw [h1top, EReal.coe_add_top, EReal.top_add_of_ne_bot h2_ne_bot]

/-- Global minimizers of the Bregman-regularized Step 1 subproblem (Eq. `ADMMS1c`) coincide
identically with global minimizers of the decomposed subproblem (Eq. `ADMMS1z`,
`main.tex:398–424`). -/
theorem bregmanStep1_isMin_iff_decomposed {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (f g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt Xstar : Matrix I J ℝ) :
    (∀ X, bregmanStep1Obj f g gradF gradG h mode C ρ β Xt Xstar ≤
        bregmanStep1Obj f g gradF gradG h mode C ρ β Xt X) ↔
      (∀ X, decomposedStep1Obj g gradF gradG h mode C ρ β Xt Xstar ≤
        decomposedStep1Obj g gradF gradG h mode C ρ β Xt X) := by
  simp only [bregmanStep1Obj_eq_decomposed_add_const, ereal_add_coe_le_add_coe_iff]

/-- Rewriting `decomposedStep1SmoothObj` using the combined linear coefficient matrix `B` from
Eq. (`ADMMS1y`), `main.tex:431–434`. -/
theorem decomposedStep1SmoothObj_eq_linearCoeff {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (g : Matrix I J ℝ → ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) :
    decomposedStep1SmoothObj g gradF gradG C ρ β Xt X =
      g X + hadamardSum (bregmanLinearCoeff gradF gradG C ρ Xt) X +
        β * ((X - Xt)ᵀ * (X - Xt)).trace := by
  unfold decomposedStep1SmoothObj bregmanLinearCoeff
  simp only [hadamardSum_eq_frobenius_inner, inner_add_left, inner_sub_left, inner_neg_left,
    Matrix.frobenius_inner_smul_left, conj_trivial]
  ring

/-- Cluster-level feasibility predicate for the `k`-th subproblem in Eq. (`ADMMS1y`,
`main.tex:432–433`). -/
def ClusterFeasible {I J K : Type*} (cluster : I → K)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode) (k : K)
    (Xk : Matrix {i : I // cluster i = k} J ℝ) : Prop :=
  (∀ i : {i : I // cluster i = k}, h i.1 (Xk i) ≤ 0) ∧
    MatrixSatisfiesMode mode Xk

/-- Cluster-level smooth objective for the `k`-th subproblem in Eq. (`ADMMS1y`,
`main.tex:431`): `g_k(X_k) + 1ᵀ (B_k ∘ X_k) 1 + β tr((X_k - X_k^{(t)})ᵀ (X_k - X_k^{(t)}))`. -/
def clusterSubproblemObj {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq K]
    (cluster : I → K)
    (gCluster : (k : K) → Matrix {i : I // cluster i = k} J ℝ → ℝ)
    (B Xt : Matrix I J ℝ) (β : ℝ) (k : K)
    (Xk : Matrix {i : I // cluster i = k} J ℝ) : ℝ :=
  gCluster k Xk +
    hadamardSum (Matrix.of fun (i : {i : I // cluster i = k}) j ↦ B i.1 j) Xk +
    β * (((Xk - Matrix.of fun (i : {i : I // cluster i = k}) j ↦ Xt i.1 j)ᵀ *
      (Xk - Matrix.of fun (i : {i : I // cluster i = k}) j ↦ Xt i.1 j)).trace)

/-- Restriction of `X : Matrix I J ℝ` to the rows in cluster `k`. -/
def restrictCluster {I J K : Type*} (cluster : I → K) (k : K) (X : Matrix I J ℝ) :
    Matrix {i : I // cluster i = k} J ℝ :=
  Matrix.of fun i j ↦ X i.1 j

/-- Sum of cluster objectives equals the full decomposed objective (Eq. `ADMMS1z` → `ADMMS1y`,
`main.tex:427–436`) whenever `g(X) = ∑_k g_k(X_k)`. -/
theorem decomposedStep1SmoothObj_eq_sum_cluster {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K] [DecidableEq K]
    (cluster : I → K)
    (g : Matrix I J ℝ → ℝ)
    (gCluster : (k : K) → Matrix {i : I // cluster i = k} J ℝ → ℝ)
    (hg : ∀ X, g X = ∑ k : K, gCluster k (restrictCluster cluster k X))
    (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt X : Matrix I J ℝ) :
    decomposedStep1SmoothObj g gradF gradG C ρ β Xt X =
      ∑ k : K, clusterSubproblemObj cluster gCluster
        (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k (restrictCluster cluster k X) := by
  rw [decomposedStep1SmoothObj_eq_linearCoeff, hg X]
  unfold clusterSubproblemObj restrictCluster
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    simp only [hadamardSum, Matrix.hadamard_apply, Matrix.of_apply]
    exact (Fintype.sum_fiberwise cluster (fun i ↦ ∑ j : J,
      bregmanLinearCoeff gradF gradG C ρ Xt i j * X i j)).symm
  · congr 1
    simp only [trace_transpose_mul_self_eq_sum_sq, Matrix.sub_apply, Matrix.of_apply]
    exact (Fintype.sum_fiberwise cluster (fun i ↦ ∑ j : J, (X i j - Xt i j) ^ 2)).symm

/-- Exact block-cluster separability theorem (Section 3.2, Eq. `ADMMS1z` ↔ Eq. `ADMMS1y`,
`main.tex:427–437`): when `g(X) = ∑_k g_k(X_k)`, a feasible matrix `X*` minimizes the global
decomposed Step 1 objective iff every cluster block `X*_k` independently minimizes the `k`-th
cluster subproblem `clusterSubproblemObj`. -/
theorem decomposedStep1_separable_iff {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K] [DecidableEq K]
    (cluster : I → K)
    (g : Matrix I J ℝ → ℝ)
    (gCluster : (k : K) → Matrix {i : I // cluster i = k} J ℝ → ℝ)
    (hg : ∀ X, g X = ∑ k : K, gCluster k (restrictCluster cluster k X))
    (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt Xstar : Matrix I J ℝ)
    (hfeas : (∀ i, h i (Xstar i) ≤ 0) ∧ MatrixSatisfiesMode mode Xstar) :
    IsMinOn (decomposedStep1SmoothObj g gradF gradG C ρ β Xt)
        {X | (∀ i, h i (X i) ≤ 0) ∧ MatrixSatisfiesMode mode X} Xstar ↔
      ∀ k : K,
        IsMinOn
          (clusterSubproblemObj cluster gCluster (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k)
          {Xk | ClusterFeasible cluster h mode k Xk}
          (restrictCluster cluster k Xstar) := by
  simp only [isMinOn_iff]
  constructor
  · intro hmin k Xk hXk
    -- Patch `Xstar` on cluster `k` with `Xk` and leave all other clusters unchanged.
    let X : Matrix I J ℝ := Matrix.of fun i j ↦
      if hi : cluster i = k then Xk ⟨i, hi⟩ j else Xstar i j
    have hXfeas : X ∈ {X | (∀ i, h i (X i) ≤ 0) ∧ MatrixSatisfiesMode mode X} := by
      refine ⟨fun i ↦ ?_, matrixSatisfiesMode_iff.mpr fun i j ↦ ?_⟩
      · by_cases hi : cluster i = k
        · have hrow : X i = Xk ⟨i, hi⟩ := by
            funext j; simp [X, hi]
          rw [hrow]; exact hXk.1 ⟨i, hi⟩
        · have hrow : X i = Xstar i := by
            funext j; simp [X, hi]
          rw [hrow]; exact hfeas.1 i
      · by_cases hi : cluster i = k
        · simp only [X, Matrix.of_apply, hi, ↓reduceDIte]
          exact matrixSatisfiesMode_iff.mp hXk.2 ⟨i, hi⟩ j
        · simp only [X, Matrix.of_apply, hi, ↓reduceDIte]
          exact matrixSatisfiesMode_iff.mp hfeas.2 i j
    have hle := hmin X hXfeas
    rw [decomposedStep1SmoothObj_eq_sum_cluster cluster g gCluster hg,
      decomposedStep1SmoothObj_eq_sum_cluster cluster g gCluster hg] at hle
    have hrest_eq : restrictCluster cluster k X = Xk := by
      ext ⟨i, hi⟩ j
      simp [restrictCluster, X, hi]
    have hrest_ne : ∀ k' : K, k' ≠ k →
        restrictCluster cluster k' X = restrictCluster cluster k' Xstar := by
      intro k' hk'
      ext ⟨i, hi⟩ j
      have hne : cluster i ≠ k := by rw [hi]; exact hk'
      simp [restrictCluster, X, hne]
    have hsub :
        ∑ k' : K,
          (clusterSubproblemObj cluster gCluster (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k'
              (restrictCluster cluster k' X) -
            clusterSubproblemObj cluster gCluster (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k'
              (restrictCluster cluster k' Xstar)) =
        clusterSubproblemObj cluster gCluster (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k Xk -
          clusterSubproblemObj cluster gCluster (bregmanLinearCoeff gradF gradG C ρ Xt) Xt β k
            (restrictCluster cluster k Xstar) := by
      rw [Finset.sum_eq_single k]
      · rw [hrest_eq]
      · intro k' _ hk'
        rw [hrest_ne k' hk', sub_self]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_sub_distrib] at hsub
    linarith
  · intro hall X hX
    rw [decomposedStep1SmoothObj_eq_sum_cluster cluster g gCluster hg,
      decomposedStep1SmoothObj_eq_sum_cluster cluster g gCluster hg]
    refine Finset.sum_le_sum fun k _ ↦ hall k _ ?_
    refine ⟨fun i ↦ ?_, matrixSatisfiesMode_iff.mpr fun i j ↦ ?_⟩
    · exact hX.1 i.1
    · exact matrixSatisfiesMode_iff.mp hX.2 i.1 j

/-! ### Convexity Criterion for `Ω₂` and Counterexample for Unbounded Features (`main.tex:425`) -/

private lemma omega2_neg {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (X : Matrix I J ℝ) :
    omega2 C ρ β (-X) = omega2 C ρ β X := by
  unfold omega2
  rw [trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [vecNormSq_eq_sum_sq, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply, neg_sq]

private lemma omega2_convex_comb_identity {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) (ρ β : ℝ) (X Y : Matrix I J ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * omega2 C ρ β X + b * omega2 C ρ β Y - omega2 C ρ β (a • X + b • Y) =
      a * b * omega2 C ρ β (X - Y) := by
  have hb : b = 1 - a := by linarith
  unfold omega2
  simp only [trace_transpose_mul_self_eq_sum_sq, vecNormSq_eq_sum_sq]
  have h1 :
      a * (∑ i : I, ∑ j : J, (X i j) ^ 2) + b * (∑ i : I, ∑ j : J, (Y i j) ^ 2) -
        ∑ i : I, ∑ j : J, ((a • X + b • Y) i j) ^ 2 =
      a * b * ∑ i : I, ∑ j : J, ((X - Y) i j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hb]; ring
  have h2 :
      a * (∑ s : S, ∑ j : J, ((Xᵀ *ᵥ C.coeff s) j) ^ 2) +
        b * (∑ s : S, ∑ j : J, ((Yᵀ *ᵥ C.coeff s) j) ^ 2) -
        ∑ s : S, ∑ j : J, (((a • X + b • Y)ᵀ *ᵥ C.coeff s) j) ^ 2 =
      a * b * ∑ s : S, ∑ j : J, (((X - Y)ᵀ *ᵥ C.coeff s) j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hlin1 :
        ((a • X + b • Y)ᵀ *ᵥ C.coeff s) j =
          a * (Xᵀ *ᵥ C.coeff s) j + b * (Yᵀ *ᵥ C.coeff s) j := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hlin2 :
        ((X - Y)ᵀ *ᵥ C.coeff s) j = (Xᵀ *ᵥ C.coeff s) j - (Yᵀ *ᵥ C.coeff s) j := by
      rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
    rw [hlin1, hlin2, hb]
    ring
  linear_combination β * h1 - (ρ / 2) * h2

/-- Exact necessary and sufficient quadratic-form criterion for convexity of `Ω₂` on `Matrix I J ℝ`
(for nonempty owner set `J`): `Ω₂` is convex iff `β I_I - (ρ / 2) ∑_s w_s w_sᵀ ⪰ 0`. -/
theorem omega2_convexOn_iff_quadForm {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Nonempty J]
    (C : MergedConstraints I J S) (ρ β : ℝ) :
    ConvexOn ℝ Set.univ (omega2 C ρ β) ↔
      ∀ v : I → ℝ, (ρ / 2) * ∑ s : S, (dotProduct (C.coeff s) v) ^ 2 ≤ β * ∑ i : I, (v i) ^ 2 := by
  constructor
  · intro hconv v
    obtain ⟨j₀⟩ := ‹Nonempty J›
    classical
    let X : Matrix I J ℝ := Matrix.of fun i j ↦ if j = j₀ then v i else 0
    have hmid := hconv.2 (Set.mem_univ X) (Set.mem_univ (-X))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero_mat : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (-X) = 0 := by
      ext i j; simp
    have hval0 : omega2 C ρ β 0 = 0 := by
      unfold omega2
      simp [vecNormSq_eq_sum_sq]
    rw [hzero_mat, hval0, omega2_neg] at hmid
    simp only [smul_eq_mul] at hmid
    have hXval : omega2 C ρ β X =
        β * (∑ i : I, (v i) ^ 2) - (ρ / 2) * ∑ s : S, (dotProduct (C.coeff s) v) ^ 2 := by
      unfold omega2
      rw [trace_transpose_mul_self_eq_sum_sq]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [X]
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [vecNormSq_eq_sum_sq, Finset.sum_eq_single j₀]
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, Matrix.of_apply,
            ↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · intro j _ hj
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, hj]
        · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    linarith
  · intro hquad
    refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
    have hdiff := omega2_convex_comb_identity C ρ β X Y hab
    have hnonneg : 0 ≤ omega2 C ρ β (X - Y) := by
      unfold omega2
      rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
      have hcol :
          ∑ s : S, vecNormSq ((X - Y)ᵀ *ᵥ C.coeff s) =
            ∑ j : J, ∑ s : S, (dotProduct (C.coeff s) (fun i ↦ (X - Y) i j)) ^ 2 := by
        simp only [vecNormSq_eq_sum_sq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcol, Finset.mul_sum, Finset.mul_sum]
      have hle :
          ∑ j : J, (ρ / 2) * ∑ s : S, (dotProduct (C.coeff s) (fun i ↦ (X - Y) i j)) ^ 2 ≤
            ∑ j : J, β * ∑ i : I, ((X - Y) i j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hquad (fun i ↦ (X - Y) i j)
      linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg ha hb]

/-- Sharp sufficient condition for convexity of `Ω₂`: `β ≥ (ρ / 2) * ∑_s ‖w_s‖₂²` (with `ρ ≥ 0`)
implies `Ω₂` is convex on `Matrix I J ℝ`. -/
theorem omega2_convexOn_of_sum_norm_sq_le {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hβ : (ρ / 2) * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2 ≤ β) :
    ConvexOn ℝ Set.univ (omega2 C ρ β) := by
  by_cases hJ : Nonempty J
  · rw [omega2_convexOn_iff_quadForm]
    intro v
    have hcs :
        ∑ s : S, (dotProduct (C.coeff s) v) ^ 2 ≤
          (∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ∑ i : I, (v i) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C.coeff s) v
    have hsum_nonneg : 0 ≤ ∑ i : I, (v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (ρ / 2) * ∑ s : S, (dotProduct (C.coeff s) v) ^ 2
        ≤ (ρ / 2) * ((∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ∑ i : I, (v i) ^ 2) := by
            gcongr
      _ = ((ρ / 2) * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2) * ∑ i : I, (v i) ^ 2 := by ring
      _ ≤ β * ∑ i : I, (v i) ^ 2 := by gcongr
  · have hEmpty : IsEmpty J := not_nonempty_iff.mp hJ
    refine ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ ?_⟩
    have hzero : ∀ Z : Matrix I J ℝ, omega2 C ρ β Z = 0 := fun Z ↦ by
      unfold omega2
      simp [vecNormSq_eq_sum_sq, Matrix.trace]
    simp [hzero]

/-- Repaired convexity guarantee matching the paper's parameter choice `β ≥ (ρ / 2) * I * (M + N)`
(`main.tex:425`): when every feature entry satisfies `|w_{s,i}| ≤ 1` (as in Section 4.2,
`main.tex:588`) and `ρ ≥ 0`, `β ≥ (ρ / 2) * |I| * |S|` implies `Ω₂` is convex. -/
theorem omega2_convexOn_of_abs_le_one {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hw : ∀ s i, |C.coeff s i| ≤ 1)
    (hβ : (ρ / 2) * (Fintype.card I : ℝ) * (Fintype.card S : ℝ) ≤ β) :
    ConvexOn ℝ Set.univ (omega2 C ρ β) := by
  apply omega2_convexOn_of_sum_norm_sq_le C hρ
  have hsum_le : ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2 ≤
      (Fintype.card S : ℝ) * (Fintype.card I : ℝ) := by
    calc ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2
        ≤ ∑ _s : S, ∑ _i : I, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            have h := hw s i
            have habs : 0 ≤ |C.coeff s i| := abs_nonneg _
            rw [← sq_abs]
            nlinarith
      _ = (Fintype.card S : ℝ) * (Fintype.card I : ℝ) := by simp
  calc (ρ / 2) * ∑ s : S, ∑ i : I, (C.coeff s i) ^ 2
      ≤ (ρ / 2) * ((Fintype.card S : ℝ) * (Fintype.card I : ℝ)) := by gcongr
    _ = (ρ / 2) * (Fintype.card I : ℝ) * (Fintype.card S : ℝ) := by ring
    _ ≤ β := hβ

/-- Formalization Note 1 counterexample (`main.tex:425`): without a feature-magnitude bound such
as `|w_{s,i}| ≤ 1`, the paper's stated condition `β = (ρ / 2) * I * (M + N)` does NOT guarantee
convexity of `Ω₂`. Here `I = Fin 2`, `J = Fin 2`, `S = Fin 1`, `ρ = 1`, `w₀ = (2, 2)`, and
`β = (1 / 2) * 2 * 1 = 1`, yet `Ω₂` fails to be convex. -/
theorem omega2_not_convex_of_unbounded_features :
    ∃ (C : MergedConstraints (Fin 2) (Fin 2) (Fin 1)) (ρ β : ℝ),
      0 < ρ ∧
      β = (ρ / 2) * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 1) : ℝ) ∧
      ¬ ConvexOn ℝ Set.univ (omega2 C ρ β) := by
  let C : MergedConstraints (Fin 2) (Fin 2) (Fin 1) := {
    coeff := fun _ _ ↦ 2
    target := fun _ _ ↦ 0
    dual := fun _ _ ↦ 0
  }
  refine ⟨C, 1, 1, by norm_num, by norm_num, ?_⟩
  rw [omega2_convexOn_iff_quadForm]
  push Not
  refine ⟨fun _ ↦ 1, ?_⟩
  simp only [C, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2210_16986
