module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Agafonov, Brahim Erraji, Martin
   Takáč, "FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching
   with Compressed Gradient Differences", arXiv:2210.09626 (v1),
   https://arxiv.org/abs/2210.09626. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.Hessian

/-!
# Preliminaries for FLECS-CGD

This module formalizes the foundational definitions, regularity and statistical assumptions,
second-order Hessian bridges, and Hilbert-space / conditional-expectation identities from
Section 2, Section 4, and Appendix C.1 of Agafonov, Erraji, and Takáč (arXiv:2210.09626v1).

## Main declarations

* **Federated finite-sum problem**:
  `Papers.arxiv_2210_09626.fedAvgObj`, `Papers.arxiv_2210_09626.fedAvgGrad`,
  `Papers.arxiv_2210_09626.hasGradientAt_fedAvgObj`,
  `Papers.arxiv_2210_09626.gradient_fedAvgObj`.
* **Strong convexity and `L`-smoothness**:
  `Papers.arxiv_2210_09626.IsStronglyConvexDiff`,
  `Papers.arxiv_2210_09626.isStronglyConvexDiff_iff_strongConvexOn`,
  `Papers.arxiv_2210_09626.IsStronglyConvexDiff.two_mul_sub_le_norm_grad_sq`,
  `Papers.arxiv_2210_09626.IsStronglyConvexDiff.existsUnique_isMinOn`,
  `Papers.arxiv_2210_09626.IsStronglyConvexDiff.fedAvgObj`,
  `Papers.arxiv_2210_09626.IsLSmoothDiff`,
  `Papers.arxiv_2210_09626.isLSmoothDiff_of_hasLipschitzGrad`,
  `Papers.arxiv_2210_09626.IsLSmoothDiff.hasLipschitzGrad_of_convexOn`,
  `Papers.arxiv_2210_09626.IsLSmoothDiff.bregman_lower_bound`,
  `Papers.arxiv_2210_09626.IsLSmoothDiff.fedAvgObj`,
  `Papers.arxiv_2210_09626.fedAvgObj_sub_ge_avg_norm_grad_sub_sq`.
* **Unbiased compression operators**:
  `Papers.arxiv_2210_09626.IsPaperUnbiasedCompressor`,
  `Papers.arxiv_2210_09626.isPaperUnbiasedCompressor_iff_isUnbiasedCompressor`.
* **Hessian bridges and standing assumptions**:
  `Papers.arxiv_2210_09626.hessianMatrix`,
  `Papers.arxiv_2210_09626.toEuclideanCLM_hessianMatrix`,
  `Papers.arxiv_2210_09626.isStronglyConvexDiff_of_hessian_lower_bound`,
  `Papers.arxiv_2210_09626.isLSmoothDiff_of_hessian_upper_bound`,
  `Papers.arxiv_2210_09626.isStronglyConvexDiff_and_isLSmoothDiff_of_hessian_bounds`,
  `Papers.arxiv_2210_09626.HasBoundedDissimilarity`,
  `Papers.arxiv_2210_09626.avg_norm_sq_eq_norm_avg_sq_add_avg_sub_sq`,
  `Papers.arxiv_2210_09626.avg_norm_sq_le_add_of_hasBoundedDissimilarity`,
  `Papers.arxiv_2210_09626.avg_norm_sq_le_of_hasBoundedDissimilarity`,
  `Papers.arxiv_2210_09626.HasBoundedGradVariance`,
  `Papers.arxiv_2210_09626.HasBoundedGradVarianceExpectation`,
  `Papers.arxiv_2210_09626.HasBoundedGradVariance.expectation`,
  `Papers.arxiv_2210_09626.avgVarBound`.
* **Basic identities (Appendix C.1) and operator bounds**:
  `Papers.arxiv_2210_09626.norm_convex_comb_sq`,
  `Papers.arxiv_2210_09626.integral_norm_sub_sq_eq_variance_add`,
  `Papers.arxiv_2210_09626.condExp_norm_sub_sq_eq`,
  `Papers.arxiv_2210_09626.condExp_norm_avg_sub_sq_of_pairwise_ortho`,
  `Papers.arxiv_2210_09626.integral_norm_avg_sub_sq_of_pairwise_ortho`,
  `Papers.arxiv_2210_09626.le_inner_toEuclideanLin_of_smul_one_le`,
  `Papers.arxiv_2210_09626.inner_toEuclideanLin_le_of_le_smul_one`,
  `Papers.arxiv_2210_09626.norm_toEuclideanLin_sq_le_of_nonneg_of_le_smul_one`.

## Source correspondence

From `main.tex` (arXiv:2210.09626v1):

* Equation `eq:problem` (line 114): `fedAvgObj`, `fedAvgGrad`, `hasGradientAt_fedAvgObj`.
* Section 2, Definition 1 (lines 150–155): `IsStronglyConvexDiff`,
  `isStronglyConvexDiff_iff_strongConvexOn`,
  `IsStronglyConvexDiff.two_mul_sub_le_norm_grad_sq`,
  `IsStronglyConvexDiff.existsUnique_isMinOn`.
* Section 2, Definition 2 (lines 157–162): `IsLSmoothDiff`,
  `isLSmoothDiff_of_hasLipschitzGrad`,
  `IsLSmoothDiff.hasLipschitzGrad_of_convexOn`, `IsLSmoothDiff.bregman_lower_bound`.
* Section 2, Definition 3 (`eq:quantization_def`, lines 164–170):
  `IsPaperUnbiasedCompressor`, `isPaperUnbiasedCompressor_iff_isUnbiasedCompressor`.
* Section 4, Assumptions 1–2 (`assum:diff`, `assum:strong_conv`, lines 265–276):
  `hessianMatrix`, `isStronglyConvexDiff_and_isLSmoothDiff_of_hessian_bounds`.
* Section 4, Assumption 3 (`assum:variance`, lines 279–285):
  `HasBoundedGradVariance`, `HasBoundedGradVarianceExpectation`, `avgVarBound`.
* Section 4, Assumptions 4–5 (`assum:Lsmooth`, `asymmetry`, lines 302–312):
  `IsLSmoothDiff`, `HasBoundedDissimilarity`, `avg_norm_sq_le_of_hasBoundedDissimilarity`.
* Appendix C.1, Equations (7)–(9) (lines 488–503):
  `norm_convex_comb_sq`, `integral_norm_sub_sq_eq_variance_add`,
  `condExp_norm_sub_sq_eq`, `condExp_norm_avg_sub_sq_of_pairwise_ortho`,
  `integral_norm_avg_sub_sq_of_pairwise_ortho`.

## Formalization Notes

* In `main.tex` line 151 (Definition 1), the prose states $F : \mathbb{R}^d \to \mathbb{R}^d$,
  whereas $F$ is a scalar objective $\mathbb{R}^d \to \mathbb{R}$ as in the inequality on line 153.
* In `main.tex` line 282 (Assumption 3), the displayed condition writes
  $\mathbb{E}[\|g_k^i - \nabla f_i(w_k)\|] \le \sigma_i^2$ without the square on the norm;
  throughout the proofs (lines 589–594, 634, 836, 844), the squared second-moment bound
  $\mathbb{E}[\|g_k^i - \nabla f_i(w_k)\|^2 \mid \mathcal{H}_k] \le \sigma_i^2$ is used, which is
  formalized in `HasBoundedGradVariance` and `HasBoundedGradVarianceExpectation`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2210_09626

/-! ### 1. Federated finite-sum objective and gradient -/

section FedAvg

/-- Empirical average objective $F(w) = \frac{1}{n} \sum_{i=1}^n f_i(w)$ across $n$ workers. -/
@[expose] def fedAvgObj {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i w

/-- Definitional unfolding of `fedAvgObj`. -/
theorem fedAvgObj_def {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) :
    fedAvgObj f w = (n : ℝ)⁻¹ * ∑ i : Fin n, f i w :=
  rfl

/-- Evaluation of `fedAvgObj` at a point `w`. -/
@[simp, grind =]
theorem fedAvgObj_apply {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) :
    fedAvgObj f w = (n : ℝ)⁻¹ * ∑ i : Fin n, f i w :=
  rfl

/-- For zero workers, `fedAvgObj` vanishes identically. -/
theorem fedAvgObj_zero {E : Type*} (f : Fin 0 → E → ℝ) (w : E) :
    fedAvgObj f w = 0 := by
  simp

/-- For `0 < n` workers with identical constant objectives `c`, `fedAvgObj` equals `c`. -/
theorem fedAvgObj_const {n : ℕ} {E : Type*} (hn : 0 < n) (c : ℝ) (w : E) :
    fedAvgObj (fun (_ : Fin n) (_ : E) ↦ c) w = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [fedAvgObj_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Empirical average gradient $\frac{1}{n} \sum_{i=1}^n g_i(w)$ across $n$ workers. -/
@[expose] def fedAvgGrad {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w

/-- Definitional unfolding of `fedAvgGrad`. -/
theorem fedAvgGrad_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) :
    fedAvgGrad gradF w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w :=
  rfl

/-- Evaluation of `fedAvgGrad` at a point `w`. -/
@[simp, grind =]
theorem fedAvgGrad_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) :
    fedAvgGrad gradF w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w :=
  rfl

/-- For zero workers, `fedAvgGrad` vanishes identically. -/
theorem fedAvgGrad_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin 0 → E → E) (w : E) :
    fedAvgGrad gradF w = 0 := by
  simp

/-- Linearity of the gradient for the federated average objective `fedAvgObj`. -/
theorem hasGradientAt_fedAvgObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Fin n → E → ℝ} {gradF : Fin n → E → E} {w : E}
    (hf : ∀ i : Fin n, HasGradientAt (f i) (gradF i w) w) :
    HasGradientAt (fedAvgObj f) (fedAvgGrad gradF w) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : HasFDerivAt (fun x : E ↦ ∑ i : Fin n, f i x)
      (∑ i : Fin n, innerSL ℝ (gradF i w)) w := by
    have h1 := HasFDerivAt.sum (u := Finset.univ)
      fun i _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i)
    convert h1 using 1
    ext x
    simp
  have hsmul : HasFDerivAt (fun x : E ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f i x)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradF i w)) w :=
    hsum.const_smul (n : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  ext v
  simp

/-- Exact formula for `gradient (fedAvgObj f)` when each worker objective is differentiable. -/
theorem gradient_fedAvgObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, ∀ w : E, HasGradientAt (f i) (gradF i w) w) (w : E) :
    gradient (fedAvgObj f) w = fedAvgGrad gradF w :=
  (hasGradientAt_fedAvgObj fun i ↦ hf i w).gradient

end FedAvg

/-! ### 2. Differentiable strong convexity and `L`-smoothness -/

section SmoothAndStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Differentiable `μ`-strong convexity on a real Hilbert space: `0 < μ`, `g x` is a gradient
of `F` at every `x`, and `F x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ F y` for all `x, y`. -/
@[expose] def IsStronglyConvexDiff (μ : ℝ) (F : E → ℝ) (g : E → E) : Prop :=
  0 < μ ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
    ∀ x y : E, F x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ F y

/-- Definitional unfolding of `IsStronglyConvexDiff`. -/
theorem isStronglyConvexDiff_def (μ : ℝ) (F : E → ℝ) (g : E → E) :
    IsStronglyConvexDiff μ F g =
      (0 < μ ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
        ∀ x y : E, F x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ F y) :=
  rfl

/-- Characterization of `IsStronglyConvexDiff`. -/
@[grind =]
theorem isStronglyConvexDiff_iff {μ : ℝ} {F : E → ℝ} {g : E → E} :
    IsStronglyConvexDiff μ F g ↔
      0 < μ ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
        ∀ x y : E, F x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ F y :=
  Iff.rfl

namespace IsStronglyConvexDiff

/-- Positivity of the strong-convexity modulus `μ`. -/
theorem pos {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) : 0 < μ :=
  h.1

/-- Gradient witness at every point `x`. -/
theorem hasGradientAt {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) (x : E) :
    HasGradientAt F (g x) x :=
  h.2.1 x

/-- Fréchet derivative witness at every point `x`. -/
theorem hasFDerivAt {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) (x : E) :
    HasFDerivAt F (innerSL ℝ (g x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt x)

/-- First-order tangent paraboloid lower bound for `IsStronglyConvexDiff`. -/
theorem tangent_le {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) (x y : E) :
    F x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ F y :=
  h.2.2 x y

end IsStronglyConvexDiff

/-- Equivalence between `IsStronglyConvexDiff μ F g` and `StrongConvexOn Set.univ μ F` with
positive `μ` and gradient field `g`. -/
theorem isStronglyConvexDiff_iff_strongConvexOn {μ : ℝ} {F : E → ℝ} {g : E → E} :
    IsStronglyConvexDiff μ F g ↔
      0 < μ ∧ (∀ x : E, HasGradientAt F (g x) x) ∧ StrongConvexOn Set.univ μ F := by
  refine ⟨fun h ↦ ⟨h.pos, h.hasGradientAt, ?_⟩, fun ⟨hμ, hg, hsc⟩ ↦ ⟨hμ, hg, ?_⟩⟩
  · rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun x _ ↦ h.hasGradientAt x)]
    intro x _ y _
    simpa only [norm_sub_rev] using h.tangent_le x y
  · have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hg x)).mp hsc
    intro x y
    simpa only [norm_sub_rev] using htan x (mem_univ x) y (mem_univ y)

namespace IsStronglyConvexDiff

/-- Extracting `StrongConvexOn Set.univ μ F` from `IsStronglyConvexDiff μ F g`. -/
theorem strongConvexOn {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) :
    StrongConvexOn Set.univ μ F :=
  (isStronglyConvexDiff_iff_strongConvexOn.mp h).2.2

/-- Extracting `ConvexOn ℝ Set.univ F` from `IsStronglyConvexDiff μ F g`. -/
theorem convexOn {μ : ℝ} {F : E → ℝ} {g : E → E} (h : IsStronglyConvexDiff μ F g) :
    ConvexOn ℝ Set.univ F := by
  have hμ := h.pos
  exact h.strongConvexOn.convexOn fun _ ↦ by positivity

/-- At any global minimizer `wStar`, the gradient `g wStar` vanishes. -/
theorem grad_eq_zero_of_isMinOn {μ : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsStronglyConvexDiff μ F g) {wStar : E} (hmin : IsMinOn F Set.univ wStar) :
    g wStar = 0 :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn h.convexOn h.hasGradientAt wStar).mp hmin

/-- Polyak–Łojasiewicz suboptimality bound `2 * μ * (F w - F wStar) ≤ ‖g w‖ ^ 2` for a
differentiable `μ`-strongly convex function at a global minimizer `wStar`. -/
theorem two_mul_sub_le_norm_grad_sq {μ : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsStronglyConvexDiff μ F g) {wStar : E} (hmin : IsMinOn F Set.univ wStar) (w : E) :
    2 * μ * (F w - F wStar) ≤ ‖g w‖ ^ 2 := by
  have htan := h.tangent_le w wStar
  have hmin_le : F wStar ≤ F w := hmin (mem_univ w)
  have hcs : -(‖g w‖ * ‖w - wStar‖) ≤ ⟪g w, wStar - w⟫_ℝ := by
    rw [← norm_sub_rev wStar w]
    exact neg_le_of_abs_le (abs_real_inner_le_norm (g w) (wStar - w))
  have hsq : 0 ≤ (‖g w‖ - μ * ‖w - wStar‖) ^ 2 := sq_nonneg _
  have hμ := h.pos
  nlinarith

/-- Existence and uniqueness of the global minimizer of a differentiable `μ`-strongly convex
function on a real Hilbert space. -/
theorem existsUnique_isMinOn {μ : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsStronglyConvexDiff μ F g) :
    ∃! wStar : E, IsMinOn F Set.univ wStar := by
  have hμ : 0 < μ := h.pos
  have hbdd : BddBelow (Set.range F) := by
    refine ⟨F 0 - (1 / (2 * μ)) * ‖g 0‖ ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have htan := h.tangent_le 0 y
    simp only [sub_zero, zero_sub, norm_neg] at htan
    have hcs : -(‖g 0‖ * ‖y‖) ≤ ⟪g 0, y⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm (g 0) y)
    have hsq : 0 ≤ (‖g 0‖ - μ * ‖y‖) ^ 2 := sq_nonneg _
    have h2μ : 0 < 2 * μ := by linarith
    have hamgm : 0 ≤ (1 / (2 * μ)) * ‖g 0‖ ^ 2 - ‖g 0‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2 := by
      have hmul : 0 ≤ 2 * μ * ((1 / (2 * μ)) * ‖g 0‖ ^ 2 - ‖g 0‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2) := by
        have hid : 2 * μ * ((1 / (2 * μ)) * ‖g 0‖ ^ 2 - ‖g 0‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2) =
            (‖g 0‖ - μ * ‖y‖) ^ 2 := by
          field_simp
          ring
        linarith
      exact nonneg_of_mul_nonneg_right hmul h2μ
    linarith
  set m : ℝ := ⨅ y : E, F y
  have hmid_bound : ∀ x y : E, (μ / 4) * ‖x - y‖ ^ 2 ≤ (F x - m) + (F y - m) := by
    intro x y
    let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hxz : x - z = (1 / 2 : ℝ) • (x - y) := by
      dsimp only [z]
      rw [smul_sub]
      module
    have hyz : y - z = -((1 / 2 : ℝ) • (x - y)) := by
      dsimp only [z]
      rw [smul_sub]
      module
    have hzx_norm : ‖z - x‖ ^ 2 = (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hxz, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      ring
    have hzy_norm : ‖z - y‖ ^ 2 = (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hyz, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      ring
    have hx_tan := h.tangent_le z x
    have hy_tan := h.tangent_le z y
    rw [hzx_norm] at hx_tan
    rw [hzy_norm] at hy_tan
    have hin : ⟪g z, x - z⟫_ℝ + ⟪g z, y - z⟫_ℝ = 0 := by
      rw [← inner_add_right, hxz, hyz, add_neg_cancel, inner_zero_right]
    have hm_le : m ≤ F z := ciInf_le hbdd z
    linarith
  obtain ⟨r, _, hr_lim, hr_mem⟩ := exists_seq_tendsto_sInf (Set.range_nonempty F) hbdd
  choose u hu_eq using fun n ↦ hr_mem n
  have hr_lim' : Tendsto r atTop (𝓝 m) := hr_lim
  have hu : Tendsto (fun n : ℕ ↦ F (u n)) atTop (𝓝 m) := by
    simpa only [funext hu_eq] using hr_lim'
  have hu_tendsto : Tendsto (fun n : ℕ ↦ F (u n) - m) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := m))
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < (μ / 8) * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto ((μ / 8) * ε ^ 2) hδ
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hi' : F (u i) - m < (μ / 8) * ε ^ 2 := by
      have hdist := hN i hi
      rw [Real.dist_eq, sub_zero] at hdist
      exact (abs_lt.mp hdist).2
    have hj' : F (u j) - m < (μ / 8) * ε ^ 2 := by
      have hdist := hN j hj
      rw [Real.dist_eq, sub_zero] at hdist
      exact (abs_lt.mp hdist).2
    have hbound := hmid_bound (u i) (u j)
    have hlt : (μ / 4) * ‖u i - u j‖ ^ 2 < (μ / 4) * ε ^ 2 := by linarith
    have hsq_lt : ‖u i - u j‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hlt (by positivity)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u i - u j)]
  obtain ⟨wStar, hwStar⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hF_lim : Tendsto (fun n : ℕ ↦ F (u n)) atTop (𝓝 (F wStar)) :=
    (h.hasGradientAt wStar).continuousAt.tendsto.comp hwStar
  have hFw_eq : F wStar = m := tendsto_nhds_unique hF_lim hu
  have hmin : IsMinOn F Set.univ wStar := fun y _ ↦ by
    rw [hFw_eq]
    exact ciInf_le hbdd y
  refine ⟨wStar, hmin, fun y hy ↦ ?_⟩
  have hFy_eq : F y = m := le_antisymm ((hy (mem_univ wStar)).trans hFw_eq.le) (ciInf_le hbdd y)
  have hbound := hmid_bound wStar y
  rw [hFw_eq, hFy_eq, sub_self, add_zero] at hbound
  have hnorm0 : ‖wStar - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hbound (by positivity)
  have heq0 : ‖wStar - y‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp heq0)).symm

/-- Finite average of `μ`-strongly convex differentiable functions is `μ`-strongly convex
differentiable when `0 < n`. -/
theorem fedAvgObj {n : ℕ} (hn : 0 < n) {μ : ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsStronglyConvexDiff μ (f i) (gradF i)) :
    IsStronglyConvexDiff μ (Papers.arxiv_2210_09626.fedAvgObj f) (fedAvgGrad gradF) := by
  have hμ : 0 < μ := (hf ⟨0, hn⟩).pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨hμ, fun x ↦ hasGradientAt_fedAvgObj fun i ↦ (hf i).hasGradientAt x, fun x y ↦ ?_⟩
  have hsum : ∑ i : Fin n, (f i x + ⟪gradF i x, y - x⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2) ≤
      ∑ i : Fin n, f i y :=
    Finset.sum_le_sum fun i _ ↦ (hf i).tangent_le x y
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
  have hinv_n : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn0
  simp only [fedAvgObj_def, fedAvgGrad_def, real_inner_smul_left, sum_inner]
  linarith [show (n : ℝ)⁻¹ * (∑ i : Fin n, f i x + ∑ i : Fin n, ⟪gradF i x, y - x⟫_ℝ +
      (n : ℝ) * (μ / 2 * ‖x - y‖ ^ 2)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i x + (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradF i x, y - x⟫_ℝ +
      μ / 2 * ‖x - y‖ ^ 2 by
    rw [mul_add, mul_add, ← mul_assoc, hinv_n, one_mul]]

end IsStronglyConvexDiff

/-- Differentiable `L`-smoothness on a real Hilbert space: `0 < L`, `g x` is a gradient of `F` at
every `x`, and `F y ≤ F x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2` for all `x, y`. -/
@[expose] def IsLSmoothDiff (L : ℝ) (F : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
    ∀ x y : E, F y ≤ F x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2

/-- Definitional unfolding of `IsLSmoothDiff`. -/
theorem isLSmoothDiff_def (L : ℝ) (F : E → ℝ) (g : E → E) :
    IsLSmoothDiff L F g =
      (0 < L ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
        ∀ x y : E, F y ≤ F x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2) :=
  rfl

/-- Characterization of `IsLSmoothDiff`. -/
@[grind =]
theorem isLSmoothDiff_iff {L : ℝ} {F : E → ℝ} {g : E → E} :
    IsLSmoothDiff L F g ↔
      0 < L ∧ (∀ x : E, HasGradientAt F (g x) x) ∧
        ∀ x y : E, F y ≤ F x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 :=
  Iff.rfl

namespace IsLSmoothDiff

/-- Positivity of the smoothness constant `L`. -/
theorem pos {L : ℝ} {F : E → ℝ} {g : E → E} (h : IsLSmoothDiff L F g) : 0 < L :=
  h.1

/-- Gradient witness at every point `x`. -/
theorem hasGradientAt {L : ℝ} {F : E → ℝ} {g : E → E} (h : IsLSmoothDiff L F g) (x : E) :
    HasGradientAt F (g x) x :=
  h.2.1 x

/-- Fréchet derivative witness at every point `x`. -/
theorem hasFDerivAt {L : ℝ} {F : E → ℝ} {g : E → E} (h : IsLSmoothDiff L F g) (x : E) :
    HasFDerivAt F (innerSL ℝ (g x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt x)

/-- Quadratic upper bound (`Descent Lemma`) for `IsLSmoothDiff`. -/
theorem quad_upper_bound {L : ℝ} {F : E → ℝ} {g : E → E} (h : IsLSmoothDiff L F g) (x y : E) :
    F y ≤ F x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 :=
  h.2.2 x y

/-- At any global minimizer `wStar`, the gradient `g wStar` vanishes. -/
theorem grad_eq_zero_of_isMinOn {L : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsLSmoothDiff L F g) {wStar : E} (hmin : IsMinOn F Set.univ wStar) :
    g wStar = 0 := by
  have hloc : IsLocalMin F wStar := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (h.hasFDerivAt wStar)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

end IsLSmoothDiff

/-- Converting `TauCeti.HasLipschitzGrad L F g` (with `0 < L`) into `IsLSmoothDiff L F g`. -/
theorem isLSmoothDiff_of_hasLipschitzGrad {L : ℝ} {F : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) :
    IsLSmoothDiff L F g :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (h.hasFDerivAt x), fun x y ↦ by
    simpa only [norm_sub_rev] using h.apply_le_add_inner_add_div_norm_sq x y⟩

namespace IsLSmoothDiff

/-- On convex functions, `IsLSmoothDiff L F g` implies `TauCeti.HasLipschitzGrad L F g` via
Baillon–Haddad cocoercivity. -/
theorem hasLipschitzGrad_of_convexOn {L : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsLSmoothDiff L F g) (hconv : ConvexOn ℝ Set.univ F) :
    TauCeti.HasLipschitzGrad L F g := by
  refine ⟨h.pos.le, h.hasFDerivAt, fun x y ↦ ?_⟩
  have hub : ∀ u v : E, F v ≤ F u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    simpa only [norm_sub_rev] using h.quad_upper_bound u v
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound
    h.pos hconv h.hasFDerivAt hub x y
  by_cases h0 : ‖g x - g y‖ = 0
  · rw [h0]
    exact mul_nonneg h.pos.le (norm_nonneg _)
  · have hpos : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : ‖g x - g y‖ ^ 2 ≤ L * (‖g x - g y‖ * ‖x - y‖) :=
      hbh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm (g x - g y) (x - y)) h.pos.le)
    have hmul : ‖g x - g y‖ * ‖g x - g y‖ ≤ ‖g x - g y‖ * (L * ‖x - y‖) := by nlinarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Bregman cocoercivity lower bound `(1 / (2 * L)) * ‖g y - g x‖ ^ 2 ≤ F y - F x - ⟪g x, y - x⟫_ℝ`
for convex `L`-smooth functions. -/
theorem bregman_lower_bound {L : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsLSmoothDiff L F g) (hconv : ConvexOn ℝ Set.univ F) (x y : E) :
    (1 / (2 * L)) * ‖g y - g x‖ ^ 2 ≤ F y - F x - ⟪g x, y - x⟫_ℝ := by
  have hub : ∀ u v : E, F v ≤ F u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    simpa only [norm_sub_rev] using h.quad_upper_bound u v
  exact TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman h.pos hconv h.hasFDerivAt hub x y

/-- Finite average of `L`-smooth differentiable functions is `L`-smooth differentiable when
`0 < n`. -/
theorem fedAvgObj {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i)) :
    IsLSmoothDiff L (Papers.arxiv_2210_09626.fedAvgObj f) (fedAvgGrad gradF) := by
  have hL : 0 < L := (hf ⟨0, hn⟩).pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨hL, fun x ↦ hasGradientAt_fedAvgObj fun i ↦ (hf i).hasGradientAt x, fun x y ↦ ?_⟩
  have hsum : ∑ i : Fin n, f i y ≤
      ∑ i : Fin n, (f i x + ⟪gradF i x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ (hf i).quad_upper_bound x y
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
  have hinv_n : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn0
  simp only [fedAvgObj_def, fedAvgGrad_def, real_inner_smul_left, sum_inner]
  linarith [show (n : ℝ)⁻¹ * (∑ i : Fin n, f i x + ∑ i : Fin n, ⟪gradF i x, y - x⟫_ℝ +
      (n : ℝ) * (L / 2 * ‖x - y‖ ^ 2)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i x + (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradF i x, y - x⟫_ℝ +
      L / 2 * ‖x - y‖ ^ 2 by
    rw [mul_add, mul_add, ← mul_assoc, hinv_n, one_mul]]

end IsLSmoothDiff

/-- Suboptimality lower bound in terms of average squared worker gradient differences at a global
minimizer `wStar` of `fedAvgObj f` when each `f i` is convex and `L`-smooth. -/
theorem fedAvgObj_sub_ge_avg_norm_grad_sub_sq {n : ℕ} {L : ℝ} {f : Fin n → E → ℝ}
    {gradF : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    {wStar : E} (hmin : IsMinOn (fedAvgObj f) Set.univ wStar) (w : E) :
    (1 / (2 * L)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i w - gradF i wStar‖ ^ 2) ≤
      fedAvgObj f w - fedAvgObj f wStar := by
  have hgrad_avg : HasGradientAt (fedAvgObj f) (fedAvgGrad gradF wStar) wStar :=
    hasGradientAt_fedAvgObj fun i ↦ (hsmooth i).hasGradientAt wStar
  have hloc : IsLocalMin (fedAvgObj f) wStar :=
    Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad_avg)
  have hg0 : fedAvgGrad gradF wStar = 0 :=
    innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hsum : ∑ i : Fin n, (⟪gradF i wStar, w - wStar⟫_ℝ +
      (1 / (2 * L)) * ‖gradF i w - gradF i wStar‖ ^ 2) ≤
      ∑ i : Fin n, (f i w - f i wStar) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb := (hsmooth i).bregman_lower_bound (hconv i) wStar w
    linarith
  have hin0 : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradF i wStar, w - wStar⟫_ℝ = 0 := by
    have heq : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradF i wStar, w - wStar⟫_ℝ =
        ⟪fedAvgGrad gradF wStar, w - wStar⟫_ℝ := by
      rw [fedAvgGrad_def, real_inner_smul_left, sum_inner]
    rw [heq, hg0, inner_zero_left]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [fedAvgObj_def]
  linarith [show (n : ℝ)⁻¹ * (∑ i : Fin n, ⟪gradF i wStar, w - wStar⟫_ℝ +
      (1 / (2 * L)) * ∑ i : Fin n, ‖gradF i w - gradF i wStar‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradF i wStar, w - wStar⟫_ℝ +
      (1 / (2 * L)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i w - gradF i wStar‖ ^ 2) by ring,
    show (n : ℝ)⁻¹ * (∑ i : Fin n, f i w - ∑ i : Fin n, f i wStar) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i w - (n : ℝ)⁻¹ * ∑ i : Fin n, f i wStar by ring]

end SmoothAndStrongConvex

/-! ### 3. Unbiased compression operators (`\mathcal{U}(\omega)`) -/

section Compression

variable {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Class `\mathcal{U}(\omega)` of unbiased stochastic compression operators `Q : Ξ → E → E` with
second-moment bound `∫ ‖Q ξ x‖^2 dP_Q ≤ (ω + 1) * ‖x‖^2`. -/
@[expose] def IsPaperUnbiasedCompressor (Q : Ξ → E → E) (P_Q : Measure Ξ) (ω : ℝ) : Prop :=
  (∀ x : E, MemLp (fun ξ ↦ Q ξ x) 2 P_Q) ∧
    (∀ x : E, ∫ ξ, Q ξ x ∂P_Q = x) ∧
    (∀ x : E, ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q ≤ (ω + 1) * ‖x‖ ^ 2)

/-- Definitional unfolding of `IsPaperUnbiasedCompressor`. -/
theorem isPaperUnbiasedCompressor_def (Q : Ξ → E → E) (P_Q : Measure Ξ) (ω : ℝ) :
    IsPaperUnbiasedCompressor Q P_Q ω =
      ((∀ x : E, MemLp (fun ξ ↦ Q ξ x) 2 P_Q) ∧
        (∀ x : E, ∫ ξ, Q ξ x ∂P_Q = x) ∧
        (∀ x : E, ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q ≤ (ω + 1) * ‖x‖ ^ 2)) :=
  rfl

/-- Characterization of `IsPaperUnbiasedCompressor`. -/
@[grind =]
theorem isPaperUnbiasedCompressor_iff {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ} :
    IsPaperUnbiasedCompressor Q P_Q ω ↔
      (∀ x : E, MemLp (fun ξ ↦ Q ξ x) 2 P_Q) ∧
        (∀ x : E, ∫ ξ, Q ξ x ∂P_Q = x) ∧
        (∀ x : E, ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q ≤ (ω + 1) * ‖x‖ ^ 2) :=
  Iff.rfl

/-- Equivalence between `IsPaperUnbiasedCompressor` (second-moment form) and
`Optimization.IsUnbiasedCompressor` (variance form) on a probability space over a Hilbert space. -/
theorem isPaperUnbiasedCompressor_iff_isUnbiasedCompressor {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    [IsProbabilityMeasure P_Q] [CompleteSpace E] :
    IsPaperUnbiasedCompressor Q P_Q ω ↔ Optimization.IsUnbiasedCompressor Q P_Q ω := by
  refine ⟨fun ⟨hmem, hexp, hsec⟩ ↦ ⟨hmem, hexp, fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · have hsub_mem : MemLp (fun ξ ↦ Q ξ x - x) 2 P_Q := (hmem x).sub (memLp_const x)
    have hint_sub : Integrable (fun ξ ↦ Q ξ x - x) P_Q := hsub_mem.integrable one_le_two
    have hint_q : Integrable (fun ξ ↦ Q ξ x) P_Q := (hmem x).integrable one_le_two
    have h_expand : ∀ ξ : Ξ, ‖Q ξ x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * ⟪x, Q ξ x - x⟫_ℝ + ‖Q ξ x - x‖ ^ 2 := by
      intro ξ
      have hnorm := norm_add_sq_real x (Q ξ x - x)
      rwa [add_sub_cancel] at hnorm
    have hint1 : Integrable (fun _ : Ξ ↦ ‖x‖ ^ 2) P_Q := integrable_const _
    have hint2 : Integrable (fun ξ : Ξ ↦ 2 * ⟪x, Q ξ x - x⟫_ℝ) P_Q :=
      (hint_sub.const_inner x).const_mul 2
    have hint3 : Integrable (fun ξ : Ξ ↦ ‖Q ξ x - x‖ ^ 2) P_Q :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
    have hortho : ∫ ξ, ⟪x, Q ξ x - x⟫_ℝ ∂P_Q = 0 := by
      rw [integral_inner hint_sub x, integral_sub hint_q (integrable_const x),
        hexp x, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
    have hident : ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q = ‖x‖ ^ 2 + ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂P_Q := by
      simp_rw [h_expand]
      rw [integral_add (f := fun ξ ↦ ‖x‖ ^ 2 + 2 * ⟪x, Q ξ x - x⟫_ℝ)
        (g := fun ξ ↦ ‖Q ξ x - x‖ ^ 2) (hint1.add hint2) hint3,
        integral_add hint1 hint2, integral_const, probReal_univ, one_smul, integral_const_mul,
        hortho, mul_zero, add_zero]
    linarith [hsec x]
  · refine ⟨h.memLp_apply, h.integral_eq, fun x ↦ ?_⟩
    linarith [h.integral_norm_sq_le x]

namespace IsPaperUnbiasedCompressor

/-- `L^2` membership of `ξ ↦ Q ξ x`. -/
theorem memLp_apply {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    (h : IsPaperUnbiasedCompressor Q P_Q ω) (x : E) :
    MemLp (fun ξ ↦ Q ξ x) 2 P_Q :=
  h.1 x

/-- Unbiasedness `∫ ξ, Q ξ x ∂P_Q = x`. -/
theorem integral_eq {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    (h : IsPaperUnbiasedCompressor Q P_Q ω) (x : E) :
    ∫ ξ, Q ξ x ∂P_Q = x :=
  h.2.1 x

/-- Second-moment upper bound `∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q ≤ (ω + 1) * ‖x‖ ^ 2`. -/
theorem integral_norm_sq_le {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    (h : IsPaperUnbiasedCompressor Q P_Q ω) (x : E) :
    ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q ≤ (ω + 1) * ‖x‖ ^ 2 :=
  h.2.2 x

/-- Relative variance bound `∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂P_Q ≤ ω * ‖x‖ ^ 2`. -/
theorem integral_norm_sub_sq_le {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    [IsProbabilityMeasure P_Q] [CompleteSpace E]
    (h : IsPaperUnbiasedCompressor Q P_Q ω) (x : E) :
    ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂P_Q ≤ ω * ‖x‖ ^ 2 :=
  (isPaperUnbiasedCompressor_iff_isUnbiasedCompressor.mp h).integral_norm_sub_sq_le x

/-- Exact second-moment decomposition
`∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q = ‖x‖ ^ 2 + ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂P_Q`. -/
theorem integral_norm_sq_eq {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    [IsProbabilityMeasure P_Q] [CompleteSpace E]
    (h : IsPaperUnbiasedCompressor Q P_Q ω) (x : E) :
    ∫ ξ, ‖Q ξ x‖ ^ 2 ∂P_Q = ‖x‖ ^ 2 + ∫ ξ, ‖Q ξ x - x‖ ^ 2 ∂P_Q :=
  (isPaperUnbiasedCompressor_iff_isUnbiasedCompressor.mp h).integral_norm_sq_eq x

/-- Nonnegativity of `ω` on a nontrivial Hilbert space. -/
theorem nonneg {Q : Ξ → E → E} {P_Q : Measure Ξ} {ω : ℝ}
    [IsProbabilityMeasure P_Q] [CompleteSpace E] [Nontrivial E]
    (h : IsPaperUnbiasedCompressor Q P_Q ω) :
    0 ≤ ω :=
  (isPaperUnbiasedCompressor_iff_isUnbiasedCompressor.mp h).nonneg

end IsPaperUnbiasedCompressor

end Compression

/-! ### 4. Hessian matrix bridges and standing assumptions -/

section HessianAndAssumptions

/-- Hessian matrix of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `w` in the standard orthonormal
basis `EuclideanSpace.single i 1`. -/
@[expose] def hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient f) w (EuclideanSpace.single j 1)⟫_ℝ

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f w = Matrix.of fun i j ↦
      ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient f) w (EuclideanSpace.single j 1)⟫_ℝ :=
  rfl

/-- Entry formula for `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix f w i j =
      ⟪EuclideanSpace.single i 1, fderiv ℝ (gradient f) w (EuclideanSpace.single j 1)⟫_ℝ :=
  rfl

/-- The continuous linear map associated with `hessianMatrix f w` is `fderiv ℝ (gradient f) w`. -/
theorem toEuclideanCLM_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix f w) = fderiv ℝ (gradient f) w := by
  have heq : hessianMatrix f w =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℝ)
        (fderiv ℝ (gradient f) w :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    ext i j
    rw [hessianMatrix_apply, LinearMap.toMatrixOrthonormal_apply_apply]
    simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  ext x
  simp only [Matrix.toEuclideanCLM, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
  rfl

/-- The linear map associated with `hessianMatrix f w` agrees with `fderiv ℝ (gradient f) w`. -/
theorem toEuclideanLin_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (hessianMatrix f w) =
      (fderiv ℝ (gradient f) w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_hessianMatrix]

/-- Lower Loewner bound `μ • 1 ≤ A` implies quadratic form lower bound
`μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ`. -/
theorem le_inner_toEuclideanLin_of_smul_one_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) (x : EuclideanSpace ℝ (Fin d)) :
    μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have hpsd : (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hA
  have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x.ofLp := by
    simpa using hpsd.re_dotProduct_nonneg x.ofLp
  have hlin : ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hid : x.ofLp ⬝ᵥ (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x.ofLp =
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp - μ * (x.ofLp ⬝ᵥ x.ofLp) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hnorm] at hid
  linarith

/-- Upper Loewner bound `A ≤ L • 1` implies quadratic form upper bound
`⟪x, A.toEuclideanLin x⟫_ℝ ≤ L * ‖x‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_of_le_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hA : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ L * ‖x‖ ^ 2 := by
  have hpsd : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef := Matrix.le_iff.mp hA
  have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (L • (1 : Matrix (Fin d) (Fin d) ℝ) - A) *ᵥ x.ofLp := by
    simpa using hpsd.re_dotProduct_nonneg x.ofLp
  have hlin : ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hid : x.ofLp ⬝ᵥ (L • (1 : Matrix (Fin d) (Fin d) ℝ) - A) *ᵥ x.ofLp =
      L * (x.ofLp ⬝ᵥ x.ofLp) - x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hnorm] at hid
  linarith

/-- Loewner sandwich `0 ≤ A` and `A ≤ μ₂ • 1` (with `0 ≤ μ₂`) implies the squared Euclidean
operator bound `‖A.toEuclideanLin x‖ ^ 2 ≤ μ₂ ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_toEuclideanLin_sq_le_of_nonneg_of_le_smul_one {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (h0 : 0 ≤ A) (hA : A ≤ μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ μ₂ ^ 2 * ‖x‖ ^ 2 := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_sq : S * S = A := by simpa [sq] using CFC.sq_sqrt A
  have hquad_S : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖S.toEuclideanLin z‖ ^ 2 = ⟪z, A.toEuclideanLin z⟫_ℝ := by
    intro z
    rw [← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin S (1 : Matrix (Fin d) (Fin d) ℝ) z
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (S.toEuclideanLin z) =
        S.toEuclideanLin z := by
      rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]
    rw [hone, hS_herm, Matrix.mul_one, hS_sq] at h1
    exact h1
  let y : EuclideanSpace ℝ (Fin d) := S.toEuclideanLin x
  have hA_eq : A.toEuclideanLin x = S.toEuclideanLin y := by
    dsimp only [y]
    rw [← hS_sq, ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
  have hy_norm : ‖y‖ ^ 2 ≤ μ₂ * ‖x‖ ^ 2 := by
    rw [hquad_S x]
    exact inner_toEuclideanLin_le_of_le_smul_one hA x
  have hAy_norm : ‖A.toEuclideanLin x‖ ^ 2 ≤ μ₂ * ‖y‖ ^ 2 := by
    rw [hA_eq, hquad_S y]
    exact inner_toEuclideanLin_le_of_le_smul_one hA y
  nlinarith

/-- If `f : EuclideanSpace ℝ (Fin d) → ℝ` is `C^2` and `μ • 1 ≤ hessianMatrix f w` everywhere
with `0 < μ`, then `IsStronglyConvexDiff μ f (gradient f)`. -/
theorem isStronglyConvexDiff_of_hessian_lower_bound {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ) (hf : ContDiff ℝ 2 f)
    (hlow : ∀ w : EuclideanSpace ℝ (Fin d),
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix f w) :
    IsStronglyConvexDiff μ f (gradient f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hdiff_f : ∀ w, DifferentiableAt ℝ f w := (hf1.differentiable one_ne_zero)
  have hgrad_f : ∀ w, HasGradientAt f (gradient f w) w := fun w ↦ (hdiff_f w).hasGradientAt
  have hcont_grad : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hdiff_grad : ∀ w, DifferentiableAt ℝ (gradient f) w :=
    hcont_grad.differentiable one_ne_zero
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f w - μ / 2 * ‖w‖ ^ 2
  have hgrad_φ : ∀ w, HasGradientAt φ (gradient f w - μ • w) w := by
    intro w
    have hq := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d)) μ 0 w
    have hq' : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ μ / 2 * ‖y‖ ^ 2) (μ • w) w := by
      simpa using hq
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad_f w)).sub
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp hq')).congr_fderiv ?_
    ext v
    simp
  have hgrad_φ_eq : gradient φ = fun w ↦ gradient f w - μ • w :=
    funext fun w ↦ (hgrad_φ w).gradient
  have hH_φ : ∀ w, HasFDerivAt (gradient φ)
      (fderiv ℝ (gradient f) w - μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w := by
    intro w
    rw [hgrad_φ_eq]
    exact (hdiff_grad w).hasFDerivAt.sub ((hasFDerivAt_id w).const_smul μ)
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun w _ ↦ (hgrad_φ w).differentiableAt) (fun w _ ↦ hH_φ w) (fun w _ v ↦ ?_)
    have hinner : ⟪(fderiv ℝ (gradient f) w -
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) v, v⟫_ℝ =
        ⟪v, (hessianMatrix f w).toEuclideanLin v⟫_ℝ - μ * ‖v‖ ^ 2 := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix]
    rw [hinner]
    linarith [le_inner_toEuclideanLin_of_smul_one_le (hlow w) v]
  have hstrong : StrongConvexOn Set.univ μ f := strongConvexOn_iff_convex.2 hconv_φ
  exact isStronglyConvexDiff_iff_strongConvexOn.2 ⟨hμ, hgrad_f, hstrong⟩

/-- If `f : EuclideanSpace ℝ (Fin d) → ℝ` is `C^2` and `hessianMatrix f w ≤ L • 1` everywhere
with `0 < L`, then `IsLSmoothDiff L f (gradient f)`. -/
theorem isLSmoothDiff_of_hessian_upper_bound {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 < L) (hf : ContDiff ℝ 2 f)
    (hupp : ∀ w : EuclideanSpace ℝ (Fin d),
      hessianMatrix f w ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    IsLSmoothDiff L f (gradient f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hdiff_f : ∀ w, DifferentiableAt ℝ f w := (hf1.differentiable one_ne_zero)
  have hgrad_f : ∀ w, HasGradientAt f (gradient f w) w := fun w ↦ (hdiff_f w).hasGradientAt
  have hcont_grad : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hdiff_grad : ∀ w, DifferentiableAt ℝ (gradient f) w :=
    hcont_grad.differentiable one_ne_zero
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ L / 2 * ‖w‖ ^ 2 - f w
  have hgrad_ψ : ∀ w, HasGradientAt ψ (L • w - gradient f w) w := by
    intro w
    have hq := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d)) L 0 w
    have hq' : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ L / 2 * ‖y‖ ^ 2) (L • w) w := by
      simpa using hq
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp hq').sub
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad_f w))).congr_fderiv ?_
    ext v
    simp
  have hgrad_ψ_eq : gradient ψ = fun w ↦ L • w - gradient f w :=
    funext fun w ↦ (hgrad_ψ w).gradient
  have hH_ψ : ∀ w, HasFDerivAt (gradient ψ)
      (L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - fderiv ℝ (gradient f) w) w := by
    intro w
    rw [hgrad_ψ_eq]
    exact ((hasFDerivAt_id w).const_smul L).sub (hdiff_grad w).hasFDerivAt
  have hconv_ψ : ConvexOn ℝ Set.univ ψ := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun w _ ↦ (hgrad_ψ w).differentiableAt) (fun w _ ↦ hH_ψ w) (fun w _ v ↦ ?_)
    have hinner : ⟪(L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        fderiv ℝ (gradient f) w) v, v⟫_ℝ =
        L * ‖v‖ ^ 2 - ⟪v, (hessianMatrix f w).toEuclideanLin v⟫_ℝ := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix]
    rw [hinner]
    linarith [inner_toEuclideanLin_le_of_le_smul_one (hupp w) v]
  refine ⟨hL, hgrad_f, fun x y ↦ ?_⟩
  have hfd_x : HasFDerivAt ψ (innerSL ℝ (L • x - gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad_ψ x)
  have htan := hconv_ψ.add_inner_le_of_hasFDerivAt (g := fun z ↦ L • z - gradient f z) hfd_x y
  have hnsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖x - y‖ ^ 2 := by
    have h1 := norm_add_sq_real x (y - x)
    rw [add_sub_cancel, norm_sub_rev y x] at h1
    exact h1
  have hin : ⟪L • x - gradient f x, y - x⟫_ℝ = L * ⟪x, y - x⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  dsimp only [ψ] at htan
  rw [hnsq, hin] at htan
  linarith

/-- Second-order Hessian sandwich bridge: if `f : EuclideanSpace ℝ (Fin d) → ℝ` is `C^2` and
`μ • 1 ≤ hessianMatrix f w` and `hessianMatrix f w ≤ L • 1` everywhere (with `0 < μ` and
`0 < L`), then `IsStronglyConvexDiff μ f (gradient f)` and `IsLSmoothDiff L f (gradient f)`. -/
theorem isStronglyConvexDiff_and_isLSmoothDiff_of_hessian_bounds {d : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ) (hL : 0 < L) (hf : ContDiff ℝ 2 f)
    (hbnd : ∀ w : EuclideanSpace ℝ (Fin d),
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix f w ∧
        hessianMatrix f w ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    IsStronglyConvexDiff μ f (gradient f) ∧ IsLSmoothDiff L f (gradient f) :=
  ⟨isStronglyConvexDiff_of_hessian_lower_bound hμ hf fun w ↦ (hbnd w).1,
    isLSmoothDiff_of_hessian_upper_bound hL hf fun w ↦ (hbnd w).2⟩

/-- Bounded data dissimilarity across `n` worker gradient fields `gradF`: `0 ≤ ζ` and
`(1 / n) * ∑ i, ‖gradF i x - fedAvgGrad gradF x‖ ^ 2 ≤ ζ ^ 2` for all `x`. -/
@[expose] def HasBoundedDissimilarity {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : Fin n → E → E) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ ∀ x : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - fedAvgGrad gradF x‖ ^ 2 ≤ ζ ^ 2

/-- Definitional unfolding of `HasBoundedDissimilarity`. -/
theorem hasBoundedDissimilarity_def {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : Fin n → E → E) (ζ : ℝ) :
    HasBoundedDissimilarity gradF ζ =
      (0 ≤ ζ ∧ ∀ x : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - fedAvgGrad gradF x‖ ^ 2 ≤ ζ ^ 2) :=
  rfl

/-- Characterization of `HasBoundedDissimilarity`. -/
@[grind =]
theorem hasBoundedDissimilarity_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradF : Fin n → E → E} {ζ : ℝ} :
    HasBoundedDissimilarity gradF ζ ↔
      0 ≤ ζ ∧ ∀ x : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - fedAvgGrad gradF x‖ ^ 2 ≤ ζ ^ 2 :=
  Iff.rfl

/-- Nonnegativity of the dissimilarity constant `ζ`. -/
theorem HasBoundedDissimilarity.nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradF : Fin n → E → E} {ζ : ℝ}
    (h : HasBoundedDissimilarity gradF ζ) : 0 ≤ ζ :=
  h.1

/-- Pointwise dissimilarity bound from `HasBoundedDissimilarity`. -/
theorem HasBoundedDissimilarity.bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradF : Fin n → E → E} {ζ : ℝ}
    (h : HasBoundedDissimilarity gradF ζ) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - fedAvgGrad gradF x‖ ^ 2 ≤ ζ ^ 2 :=
  h.2 x

/-- Exact empirical variance decomposition around the finite average `(n : ℝ)⁻¹ • ∑ i, v i`. -/
theorem avg_norm_sq_eq_norm_avg_sq_add_avg_sub_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 =
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let m : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
    have hsum_zero : ∑ i : Fin n, (v i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ n m]
      dsimp only [m]
      rw [← mul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
    have hpoint : ∀ i : Fin n, ‖v i‖ ^ 2 = ‖m‖ ^ 2 + 2 * ⟪m, v i - m⟫_ℝ + ‖v i - m‖ ^ 2 := by
      intro i
      have h1 := norm_add_sq_real m (v i - m)
      rwa [add_sub_cancel] at h1
    have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 =
        (n : ℝ) * ‖m‖ ^ 2 + ∑ i : Fin n, ‖v i - m‖ ^ 2 := by
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum_zero,
        inner_zero_right, mul_zero, add_zero]
    rw [hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Tight second-moment bound under bounded data dissimilarity:
`(n : ℝ)⁻¹ * ∑ i, ‖gradF i x‖ ^ 2 ≤ ‖fedAvgGrad gradF x‖ ^ 2 + ζ ^ 2`. -/
theorem avg_norm_sq_le_add_of_hasBoundedDissimilarity {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradF : Fin n → E → E} {ζ : ℝ}
    (h : HasBoundedDissimilarity gradF ζ) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x‖ ^ 2 ≤ ‖fedAvgGrad gradF x‖ ^ 2 + ζ ^ 2 := by
  have hid := avg_norm_sq_eq_norm_avg_sq_add_avg_sub_sq (fun i : Fin n ↦ gradF i x)
  have hb := h.bound x
  simp only [fedAvgGrad_def] at hb ⊢
  exact hid.trans_le (add_le_add_right hb _)

/-- Factor-of-two second-moment bound under bounded data dissimilarity:
`(n : ℝ)⁻¹ * ∑ i, ‖gradF i x‖ ^ 2 ≤ 2 * ‖fedAvgGrad gradF x‖ ^ 2 + 2 * ζ ^ 2`. -/
theorem avg_norm_sq_le_of_hasBoundedDissimilarity {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradF : Fin n → E → E} {ζ : ℝ}
    (h : HasBoundedDissimilarity gradF ζ) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x‖ ^ 2 ≤ 2 * ‖fedAvgGrad gradF x‖ ^ 2 + 2 * ζ ^ 2 := by
  have htight := avg_norm_sq_le_add_of_hasBoundedDissimilarity h x
  nlinarith [sq_nonneg ‖fedAvgGrad gradF x‖, sq_nonneg ζ]

/-- Conditional bounded gradient variance across iterations `k` and workers `i`:
`P[‖g k i - gradF i (w k)‖ ^ 2 | ℋ k] ≤ᵐ[P] (σ i) ^ 2`. -/
@[expose] def HasBoundedGradVariance {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ}
    (P : Measure Ω) (ℋ : ℕ → MeasurableSpace Ω)
    (g : ℕ → Fin n → Ω → E) (gradF : Fin n → E → E)
    (w : ℕ → Ω → E) (σ : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin n,
    P[fun ω ↦ ‖g k i ω - gradF i (w k ω)‖ ^ 2 | ℋ k] ≤ᵐ[P] fun _ ↦ (σ i) ^ 2

/-- Definitional unfolding of `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ}
    (P : Measure Ω) (ℋ : ℕ → MeasurableSpace Ω)
    (g : ℕ → Fin n → Ω → E) (gradF : Fin n → E → E)
    (w : ℕ → Ω → E) (σ : Fin n → ℝ) :
    HasBoundedGradVariance P ℋ g gradF w σ =
      (∀ k : ℕ, ∀ i : Fin n,
        P[fun ω ↦ ‖g k i ω - gradF i (w k ω)‖ ^ 2 | ℋ k] ≤ᵐ[P] fun _ ↦ (σ i) ^ 2) :=
  rfl

/-- Characterization of `HasBoundedGradVariance`. -/
@[grind =]
theorem hasBoundedGradVariance_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ} {P : Measure Ω} {ℋ : ℕ → MeasurableSpace Ω}
    {g : ℕ → Fin n → Ω → E} {gradF : Fin n → E → E} {w : ℕ → Ω → E} {σ : Fin n → ℝ} :
    HasBoundedGradVariance P ℋ g gradF w σ ↔
      ∀ k : ℕ, ∀ i : Fin n,
        P[fun ω ↦ ‖g k i ω - gradF i (w k ω)‖ ^ 2 | ℋ k] ≤ᵐ[P] fun _ ↦ (σ i) ^ 2 :=
  Iff.rfl

/-- Unconditional expectation bounded gradient variance across iterations `k` and workers `i`:
`∫ ω, ‖g k i ω - gradF i (w k ω)‖ ^ 2 ∂P ≤ (σ i) ^ 2`. -/
@[expose] def HasBoundedGradVarianceExpectation {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ}
    (P : Measure Ω) (g : ℕ → Fin n → Ω → E) (gradF : Fin n → E → E)
    (w : ℕ → Ω → E) (σ : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin n,
    ∫ ω, ‖g k i ω - gradF i (w k ω)‖ ^ 2 ∂P ≤ (σ i) ^ 2

/-- Definitional unfolding of `HasBoundedGradVarianceExpectation`. -/
theorem hasBoundedGradVarianceExpectation_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ}
    (P : Measure Ω) (g : ℕ → Fin n → Ω → E) (gradF : Fin n → E → E)
    (w : ℕ → Ω → E) (σ : Fin n → ℝ) :
    HasBoundedGradVarianceExpectation P g gradF w σ =
      (∀ k : ℕ, ∀ i : Fin n, ∫ ω, ‖g k i ω - gradF i (w k ω)‖ ^ 2 ∂P ≤ (σ i) ^ 2) :=
  rfl

/-- Characterization of `HasBoundedGradVarianceExpectation`. -/
@[grind =]
theorem hasBoundedGradVarianceExpectation_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ} {P : Measure Ω}
    {g : ℕ → Fin n → Ω → E} {gradF : Fin n → E → E} {w : ℕ → Ω → E} {σ : Fin n → ℝ} :
    HasBoundedGradVarianceExpectation P g gradF w σ ↔
      ∀ k : ℕ, ∀ i : Fin n, ∫ ω, ‖g k i ω - gradF i (w k ω)‖ ^ 2 ∂P ≤ (σ i) ^ 2 :=
  Iff.rfl

/-- Conditional bounded gradient variance implies unconditional bounded gradient variance on a
probability space. -/
theorem HasBoundedGradVariance.expectation {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ : ∀ k : ℕ, ℋ k ≤ mΩ)
    {g : ℕ → Fin n → Ω → E} {gradF : Fin n → E → E} {w : ℕ → Ω → E} {σ : Fin n → ℝ}
    (hvar : HasBoundedGradVariance P ℋ g gradF w σ) :
    HasBoundedGradVarianceExpectation P g gradF w σ := by
  intro k i
  calc
    ∫ ω, ‖g k i ω - gradF i (w k ω)‖ ^ 2 ∂P
      = ∫ ω, P[fun ω' ↦ ‖g k i ω' - gradF i (w k ω')‖ ^ 2 | ℋ k] ω ∂P :=
        (integral_condExp (hℋ k)).symm
    _ ≤ ∫ _ : Ω, (σ i) ^ 2 ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) (hvar k i)
    _ = (σ i) ^ 2 := by simp [probReal_univ]

/-- Average gradient variance bound $\sigma^2 = \frac{1}{n} \sum_{i=1}^n \sigma_i^2$. -/
@[expose] def avgVarBound {n : ℕ} (σ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2

/-- Definitional unfolding of `avgVarBound`. -/
theorem avgVarBound_def {n : ℕ} (σ : Fin n → ℝ) :
    avgVarBound σ = (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 :=
  rfl

/-- Evaluation of `avgVarBound`. -/
@[simp, grind =]
theorem avgVarBound_apply {n : ℕ} (σ : Fin n → ℝ) :
    avgVarBound σ = (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 :=
  rfl

/-- Nonnegativity of `avgVarBound σ`. -/
theorem avgVarBound_nonneg {n : ℕ} (σ : Fin n → ℝ) : 0 ≤ avgVarBound σ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i))

end HessianAndAssumptions

/-! ### 5. Basic Hilbert-space and conditional-expectation identities (Appendix C.1) -/

section BasicIdentities

/-- Norm of an affine/convex combination:
`‖α • x + (1 - α) • y‖ ^ 2 = α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem norm_convex_comb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (x y : E) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have hcomb : α • x + (1 - α) • y = y + α • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have h1 : ‖y + α • (x - y)‖ ^ 2 =
      ‖y‖ ^ 2 + 2 * α * ⟪y, x - y⟫_ℝ + α ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    have hxy := norm_add_sq_real y (x - y)
    rwa [add_sub_cancel] at hxy
  rw [hcomb, h1, h2]
  ring

/-- Parallelogram upper bound `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

/-- Parallelogram upper bound for differences `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_sub_sq_le_two_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a + b‖]

/-- Jensen's inequality for the squared norm of a finite average:
`‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2`. -/
theorem norm_avg_sq_le_avg_norm_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hid := avg_norm_sq_eq_norm_avg_sq_add_avg_sub_sq v
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Variance decomposition for an `L^2` Hilbert-space random vector `X` and deterministic vector
`h`: `E[‖X - h‖ ^ 2] = E[‖X - E[X]‖ ^ 2] + ‖E[X] - h‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq_variance_add {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} (hX : MemLp X 2 P) (h : E) :
    ∫ ω, ‖X ω - h‖ ^ 2 ∂P =
      (∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P) + ‖(∫ ω', X ω' ∂P) - h‖ ^ 2 := by
  let m : E := ∫ ω', X ω' ∂P
  have hXm : MemLp (fun ω ↦ X ω - m) 2 P := hX.sub (memLp_const m)
  have hXm_int : Integrable (fun ω ↦ X ω - m) P := hXm.integrable one_le_two
  have hint1 : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hXm.aestronglyMeasurable).mp hXm
  have hint2 : Integrable (fun ω ↦ 2 * ⟪m - h, X ω - m⟫_ℝ) P :=
    (hXm_int.const_inner (m - h)).const_mul 2
  have hint3 : Integrable (fun _ : Ω ↦ ‖m - h‖ ^ 2) P := integrable_const _
  have h_expand : ∀ ω : Ω,
      ‖X ω - h‖ ^ 2 = ‖X ω - m‖ ^ 2 + 2 * ⟪m - h, X ω - m⟫_ℝ + ‖m - h‖ ^ 2 := by
    intro ω
    have hnorm := norm_add_sq_real (X ω - m) (m - h)
    rw [sub_add_sub_cancel, real_inner_comm (m - h) (X ω - m)] at hnorm
    exact hnorm
  have hortho : ∫ ω, ⟪m - h, X ω - m⟫_ℝ ∂P = 0 := by
    rw [integral_inner hXm_int (m - h),
      integral_sub (hX.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul]
    simp [m]
  simp_rw [h_expand]
  rw [integral_add (f := fun ω ↦ ‖X ω - m‖ ^ 2 + 2 * ⟪m - h, X ω - m⟫_ℝ)
    (g := fun _ ↦ ‖m - h‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, integral_const_mul, hortho, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

/-- Conditional variance decomposition for an `L^2` Hilbert-space random vector `X` and an
`ℱ`-measurable `L^2` random vector `Y`:
`P[‖X - Y‖ ^ 2 | ℱ] =ᵐ[P] P[‖X - P[X | ℱ]‖ ^ 2 | ℱ] + ‖P[X | ℱ] - Y‖ ^ 2`. -/
theorem condExp_norm_sub_sq_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hY_meas : AEStronglyMeasurable[ℱ] Y P) :
    P[fun ω ↦ ‖X ω - Y ω‖ ^ 2 | ℱ] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ‖X ω' - P[X | ℱ] ω'‖ ^ 2 | ℱ] ω + ‖P[X | ℱ] ω - Y ω‖ ^ 2 := by
  let M : Ω → E := P[X | ℱ]
  have hM : MemLp M 2 P := hX.condExp one_le_two
  have hM_meas : AEStronglyMeasurable[ℱ] M P := stronglyMeasurable_condExp.aestronglyMeasurable
  have hMY_meas : AEStronglyMeasurable[ℱ] (fun ω ↦ M ω - Y ω) P := hM_meas.sub hY_meas
  have hMY : MemLp (fun ω ↦ M ω - Y ω) 2 P := hM.sub hY
  have hXM : MemLp (fun ω ↦ X ω - M ω) 2 P := hX.sub hM
  let f₁ : Ω → ℝ := fun ω ↦ ‖X ω - M ω‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ 2 * ⟪M ω - Y ω, X ω - M ω⟫_ℝ
  let f₃ : Ω → ℝ := fun ω ↦ ‖M ω - Y ω‖ ^ 2
  have hint1 : Integrable f₁ P :=
    (memLp_two_iff_integrable_sq_norm hXM.aestronglyMeasurable).mp hXM
  have hint_in : Integrable (fun ω ↦ ⟪M ω - Y ω, X ω - M ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hMY hXM)
  have hint2 : Integrable f₂ P := hint_in.const_mul 2
  have hint3 : Integrable f₃ P :=
    (memLp_two_iff_integrable_sq_norm hMY.aestronglyMeasurable).mp hMY
  have h_expand : (fun ω ↦ ‖X ω - Y ω‖ ^ 2) = (f₁ + f₂) + f₃ := by
    ext ω
    simp only [Pi.add_apply, f₁, f₂, f₃]
    have hnorm := norm_add_sq_real (X ω - M ω) (M ω - Y ω)
    rw [sub_add_sub_cancel, real_inner_comm (M ω - Y ω) (X ω - M ω)] at hnorm
    exact hnorm
  have h_cross : P[f₂ | ℱ] =ᵐ[P] 0 := by
    have hsmul : P[f₂ | ℱ] =ᵐ[P]
        (2 : ℝ) • P[fun ω ↦ ⟪M ω - Y ω, X ω - M ω⟫_ℝ | ℱ] :=
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪M ω - Y ω, X ω - M ω⟫_ℝ) ℱ
    have hpull : P[fun ω ↦ ⟪M ω - Y ω, X ω - M ω⟫_ℝ | ℱ] =ᵐ[P]
        fun ω ↦ ⟪M ω - Y ω, P[fun ω' ↦ X ω' - M ω' | ℱ] ω⟫_ℝ :=
      condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hMY_meas hint_in
        (hXM.integrable one_le_two)
    have hXM_cond : P[fun ω ↦ X ω - M ω | ℱ] =ᵐ[P] 0 := by
      have hsub := condExp_sub (hX.integrable one_le_two) (hM.integrable one_le_two) ℱ
      have hMM : P[M | ℱ] = M := condExp_of_stronglyMeasurable (m := ℱ) (m₀ := mΩ) (μ := P) hℱ
        (stronglyMeasurable_condExp (f := X) (m := ℱ))
        (integrable_condExp (f := X) (m := ℱ) (μ := P))
      filter_upwards [hsub] with ω hω
      change P[X - M | ℱ] ω = 0
      rw [hω, Pi.sub_apply, hMM]
      exact sub_self (M ω)
    filter_upwards [hsmul, hpull, hXM_cond] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, Pi.zero_apply, inner_zero_right, smul_zero, Pi.zero_apply]
  have hf₃_meas : AEStronglyMeasurable[ℱ] f₃ P :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hMY_meas
  have h_self : P[f₃ | ℱ] =ᵐ[P] f₃ :=
    condExp_of_aestronglyMeasurable' (m := ℱ) (m₀ := mΩ) (μ := P) hℱ hf₃_meas hint3
  rw [h_expand]
  have hadd1 := condExp_add (hint1.add hint2) hint3 ℱ
  have hadd2 := condExp_add hint1 hint2 ℱ
  filter_upwards [hadd1, hadd2, h_cross, h_self] with ω ha1 ha2 hc hs
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hc, Pi.zero_apply, add_zero, hs]

/-- Helper for conditional orthogonality: if `U` is `ℱ`-measurable and `P[V | ℱ] =ᵐ[P] 0`, then
`P[fun ω ↦ ⟪U ω, V ω⟫_ℝ | ℱ] =ᵐ[P] 0`. -/
theorem condExp_inner_eq_zero_of_aestronglyMeasurable_left {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : MeasurableSpace Ω} (P : @Measure Ω mΩ) [IsFiniteMeasure P] {U V : Ω → E}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hU_meas : AEStronglyMeasurable[ℱ] U P) (hV_zero : P[V | ℱ] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪U ω, V ω⟫_ℝ | ℱ] =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)
  have hpull : P[fun ω ↦ ⟪U ω, V ω⟫_ℝ | ℱ] =ᵐ[P] fun ω ↦ ⟪U ω, P[V | ℱ] ω⟫_ℝ :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hU_meas hint
      (hV.integrable one_le_two)
  filter_upwards [hpull, hV_zero] with ω h1 h2
  rw [h1, h2, Pi.zero_apply, inner_zero_right, Pi.zero_apply]

/-- Squared norm of a finite average of pairwise conditionally orthogonal random vectors:
`P[‖n⁻¹ • ∑ i, (X i - m i)‖ ^ 2 | ℱ] =ᵐ[P] ((n : ℝ) ^ 2)⁻¹ * ∑ i, P[‖X i - m i‖ ^ 2 | ℱ]`. -/
theorem condExp_norm_avg_sub_sq_of_pairwise_ortho {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) (ℱ : MeasurableSpace Ω) {n : ℕ} (X m : Fin n → Ω → E)
    (hXm : ∀ i : Fin n, MemLp (fun ω ↦ X i ω - m i ω) 2 P)
    (hortho : ∀ i j : Fin n, i ≠ j →
      P[fun ω ↦ ⟪X i ω - m i ω, X j ω - m j ω⟫_ℝ | ℱ] =ᵐ[P] 0) :
    P[fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (X i ω - m i ω)‖ ^ 2 | ℱ] =ᵐ[P]
      fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, P[fun ω' ↦ ‖X i ω' - m i ω'‖ ^ 2 | ℱ] ω := by
  classical
  let U : Fin n → Ω → E := fun i ω ↦ X i ω - m i ω
  let diag : Fin n → Ω → ℝ := fun i ω ↦ ‖U i ω‖ ^ 2
  let off : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, ⟪U i ω, U j ω⟫_ℝ
  have h_expand : (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, U i ω‖ ^ 2) =
      ((n : ℝ) ^ 2)⁻¹ • ((∑ i : Fin n, diag i) + (∑ i : Fin n, off i)) := by
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, diag, off]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_pow, inv_pow]
    congr 1
    have hinner_sum : ∀ i : Fin n,
        ⟪U i ω, ∑ j : Fin n, U j ω⟫_ℝ =
          ‖U i ω‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪U i ω, U j ω⟫_ℝ := by
      intro i
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [hinner_sum, Finset.sum_add_distrib]
  have hint_diag : ∀ i : Fin n, Integrable (diag i) P := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hXm i).aestronglyMeasurable).mp (hXm i)
  have hint_off_pair : ∀ i j : Fin n, Integrable (fun ω ↦ ⟪U i ω, U j ω⟫_ℝ) P := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hXm i) (hXm j))
  have hint_off_row : ∀ i : Fin n, Integrable (off i) P := fun i ↦
    integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_off_pair i j
  have hint_sum_diag : Integrable (∑ i : Fin n, diag i) P :=
    integrable_finsetSum' Finset.univ fun i _ ↦ hint_diag i
  have hint_sum_off : Integrable (∑ i : Fin n, off i) P :=
    integrable_finsetSum' Finset.univ fun i _ ↦ hint_off_row i
  have h_off_zero : P[∑ i : Fin n, off i | ℱ] =ᵐ[P] 0 := by
    have houter := condExp_finsetSum (s := Finset.univ) (f := off) (fun i _ ↦ hint_off_row i) ℱ
    have hinner : ∀ i : Fin n, P[off i | ℱ] =ᵐ[P] 0 := by
      intro i
      have hoff_eq : off i = ∑ j ∈ Finset.univ.erase i, (fun ω ↦ ⟪U i ω, U j ω⟫_ℝ : Ω → ℝ) := by
        ext ω
        simp [off]
      have hrow := condExp_finsetSum (s := Finset.univ.erase i)
        (f := fun j ω ↦ ⟪U i ω, U j ω⟫_ℝ) (fun j _ ↦ hint_off_pair i j) ℱ
      have hzero : ∀ j ∈ Finset.univ.erase i,
          P[fun ω ↦ ⟪U i ω, U j ω⟫_ℝ | ℱ] =ᵐ[P] 0 := fun j hj ↦
        hortho i j (Finset.ne_of_mem_erase hj).symm
      have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.univ.erase i,
          P[fun ω' ↦ ⟪U i ω', U j ω'⟫_ℝ | ℱ] ω = 0 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr hzero
      rw [hoff_eq]
      filter_upwards [hrow, hall] with ω hr ha
      rw [hr, Finset.sum_apply, Finset.sum_eq_zero ha, Pi.zero_apply]
    have hall_i : ∀ᵐ ω ∂P, ∀ i : Fin n, P[off i | ℱ] ω = 0 :=
      ae_all_iff.mpr hinner
    filter_upwards [houter, hall_i] with ω ho ha
    rw [ho, Finset.sum_apply, Finset.sum_eq_zero (fun i _ ↦ ha i), Pi.zero_apply]
  change P[fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, U i ω‖ ^ 2 | ℱ] =ᵐ[P]
    fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, P[diag i | ℱ] ω
  rw [h_expand]
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) ((n : ℝ) ^ 2)⁻¹
    ((∑ i : Fin n, diag i) + (∑ i : Fin n, off i)) ℱ
  have hadd := condExp_add hint_sum_diag hint_sum_off ℱ
  have hdiag := condExp_finsetSum (s := Finset.univ) (f := diag) (fun i _ ↦ hint_diag i) ℱ
  filter_upwards [hsmul, hadd, hdiag, h_off_zero] with ω hs ha hd ho
  rw [hs, Pi.smul_apply, ha, Pi.add_apply, hd, ho, Pi.zero_apply, add_zero, Finset.sum_apply,
    smul_eq_mul]

/-- Unconditional expectation of the squared norm of a finite average of pairwise orthogonal
random vectors:
`∫ ω, ‖n⁻¹ • ∑ i, (X i ω - m i ω)‖ ^ 2 ∂P = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P`. -/
theorem integral_norm_avg_sub_sq_of_pairwise_ortho {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) {n : ℕ} (X m : Fin n → Ω → E)
    (hXm : ∀ i : Fin n, MemLp (fun ω ↦ X i ω - m i ω) 2 P)
    (hortho : ∀ i j : Fin n, i ≠ j → ∫ ω, ⟪X i ω - m i ω, X j ω - m j ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (X i ω - m i ω)‖ ^ 2 ∂P =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P := by
  classical
  let U : Fin n → Ω → E := fun i ω ↦ X i ω - m i ω
  let diag : Fin n → Ω → ℝ := fun i ω ↦ ‖U i ω‖ ^ 2
  let off : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, ⟪U i ω, U j ω⟫_ℝ
  have h_expand : ∀ ω : Ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, U i ω‖ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ((∑ i : Fin n, diag i ω) + (∑ i : Fin n, off i ω)) := by
    intro ω
    simp only [diag, off]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_pow, inv_pow]
    congr 1
    have hinner_sum : ∀ i : Fin n,
        ⟪U i ω, ∑ j : Fin n, U j ω⟫_ℝ =
          ‖U i ω‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪U i ω, U j ω⟫_ℝ := by
      intro i
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [hinner_sum, Finset.sum_add_distrib]
  have hint_diag : ∀ i : Fin n, Integrable (diag i) P := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hXm i).aestronglyMeasurable).mp (hXm i)
  have hint_off_pair : ∀ i j : Fin n, Integrable (fun ω ↦ ⟪U i ω, U j ω⟫_ℝ) P := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hXm i) (hXm j))
  have hint_off_row : ∀ i : Fin n, Integrable (off i) P := fun i ↦
    integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_off_pair i j
  have hint_sum_diag : Integrable (fun ω ↦ ∑ i : Fin n, diag i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_diag i
  have hint_sum_off : Integrable (fun ω ↦ ∑ i : Fin n, off i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_off_row i
  have h_off_zero : ∫ ω, (∑ i : Fin n, off i ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_off_row i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ∫ ω, ∑ j ∈ Finset.univ.erase i, ⟪U i ω, U j ω⟫_ℝ ∂P = 0
    rw [integral_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_off_pair i j]
    exact Finset.sum_eq_zero fun j hj ↦ hortho i j (Finset.ne_of_mem_erase hj).symm
  change ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, U i ω‖ ^ 2 ∂P =
    ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω, diag i ω ∂P
  simp_rw [h_expand]
  rw [integral_const_mul, integral_add hint_sum_diag hint_sum_off,
    integral_finsetSum Finset.univ fun i _ ↦ hint_diag i, h_off_zero, add_zero]

end BasicIdentities

end Papers.arxiv_2210_09626

end
