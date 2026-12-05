module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2210_12573.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Global Convergence of Inexact-Newton `nlTGCR` with Line Search (`arXiv:2210.12573v1`)

Formalization of the global convergence analysis in Section 3.2.2 and Appendix B.3 of
`arXiv:2210.12573v1` under standard Lean axioms, including the merit-function Fréchet derivative
and smoothness transfer, the inexact-Newton residual-check descent lemma, finite Armijo
backtracking termination and step-length lower bounds, global iterate and merit convergence on
`EuclideanSpace ℝ I` under `ContDiff ℝ 1 (meritPhi F)` (without assuming globally Lipschitz
gradients on `meritPhi F`), a general Hilbert-space geometric contraction theorem under
`TauCeti.HasLipschitzGrad`, the undamped full-step divergence counterexample, and the
Eisenstat–Walker cluster-point convergence lemma.

## Main declarations

- `Papers.«arxiv-2210.12573».hasFDerivAt_meritPhi`,
  `Papers.«arxiv-2210.12573».hasFDerivAt_meritPhi_matrix`,
  `Papers.«arxiv-2210.12573».contDiff_meritPhi`,
  `Papers.«arxiv-2210.12573».inner_fderiv_le_of_residualCheck`,
  `Papers.«arxiv-2210.12573».isDescentDirection_of_residualCheck`
- `Papers.«arxiv-2210.12573».exists_isBacktrackingStep_of_hasLipschitzGrad`,
  `Papers.«arxiv-2210.12573».backtrackingStep_mul_norm_ge`
- `Papers.«arxiv-2210.12573».global_merit_tendsto_zero_of_hasLipschitzGrad`,
  `Papers.«arxiv-2210.12573».global_convergence_with_bounded_jacobian`,
  `Papers.«arxiv-2210.12573».global_merit_tendsto_zero`,
  `Papers.«arxiv-2210.12573».global_convergence_linearized_nlTgcr`,
  `Papers.«arxiv-2210.12573».exists_global_convergence_linearized_nlTgcr_witness`,
  `Papers.«arxiv-2210.12573».inexact_newton_undamped_diverges_counterexample`,
  `Papers.«arxiv-2210.12573».inexact_newton_linesearch_singular_limit_counterexample`
- `Papers.«arxiv-2210.12573».tendsto_of_mapClusterPt_isUnit_fderiv`

## Source correspondence

- `method.tex` §3.2.2 (`\label{thm:inexact-Newton-globalmain}`):
  `global_convergence_with_bounded_jacobian`, `inexact_newton_undamped_diverges_counterexample`.
- `supplement.tex` Appendix B.3 (`\label{alg:linesearch}`, `\label{lemma: backtracking property}`,
  `\label{thm:Newton-Krylov}`, `\label{thm:linearizedtgcr}`, `\label{thm:inexact-Newton-global}`,
  `\label{Jacobi-nonsingular-implies-Gradient-zero}`):
  `exists_isBacktrackingStep_of_hasLipschitzGrad`, `backtrackingStep_mul_norm_ge`,
  `global_merit_tendsto_zero_of_hasLipschitzGrad`, `global_merit_tendsto_zero`,
  `global_convergence_linearized_nlTgcr`, `global_convergence_with_bounded_jacobian`,
  `inexact_newton_linesearch_singular_limit_counterexample`,
  `tendsto_of_mapClusterPt_isUnit_fderiv`.

## Formalization notes

- `inexact_newton_undamped_diverges_counterexample` shows that in `method.tex`
  `\label{thm:inexact-Newton-globalmain}` (`arXiv:2210.12573v1`), omitting line search and uniform
  inverse-Jacobian boundedness allows exact Newton steps (`η_n = 0`) on the smooth `1`-Lipschitz
  map `F(x) = x₀ / √(1 + x₀²)` with bounded nonsingular Jacobian (`‖J(x)‖ ≤ 1`) to diverge with
  `φ(x_n) ≥ 2 / 5` for all `n`.
- `inexact_newton_linesearch_singular_limit_counterexample` shows that even when Armijo
  backtracking line search (`IsBacktrackingStep`) and `TauCeti.HasLipschitzGrad` on `meritPhi F`
  are active at every step (as in `supplement.tex` Theorems B.7 and B.8), bounding `‖J(x_n)‖ ≤ 1`
  rather than `‖J(x_n)⁻¹‖ ≤ M` allows linearized `nlTGCR` iterates on
  `F(y) = 3 + y₀ / √(1 + y₀²)` to satisfy `meritPhi F (x n) ≥ 2` for all `n` (refuting
  `meritPhi F (x n) → 0`).
-/

@[expose] public section

namespace Papers.arxiv_2210_12573

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal RealInnerProductSpace

/-! ### 1. Merit Function Derivative and Inexact-Newton Descent Lemma -/

section DescentLemma

/-- Fréchet derivative of the least-squares merit function `φ(x) = (1 / 2) ‖F(x)‖ ^ 2`:
if `HasFDerivAt F J x`, then `HasFDerivAt (meritPhi F) ((innerSL ℝ (F x)).comp J) x`. -/
theorem hasFDerivAt_meritPhi {E Fsp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Fsp] [InnerProductSpace ℝ Fsp]
    {F : E → Fsp} {J : E →L[ℝ] Fsp} {x : E} (hF : HasFDerivAt F J x) :
    HasFDerivAt (meritPhi F) ((innerSL ℝ (F x)).comp J) x := by
  have hsq : HasFDerivAt (fun y : Fsp ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ (F x)) (F x) :=
    (((hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [nsmul_eq_mul])
  exact hsq.comp x hF

private lemma inner_transpose_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) A
  simpa [hadj, Matrix.toEuclideanCLM_apply] using
    ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v u

/-- Matrix-Jacobian Fréchet derivative of `meritPhi F` on `EuclideanSpace ℝ I`:
`∇φ(x) = J(x)ᵀ F(x)`. -/
theorem hasFDerivAt_meritPhi_matrix {I : Type*} [Fintype I] [DecidableEq I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {A : Matrix I I ℝ} {x : EuclideanSpace ℝ I}
    (hF : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x) :
    HasFDerivAt (meritPhi F) (innerSL ℝ (Aᵀ.toEuclideanLin (F x))) x :=
  (hasFDerivAt_meritPhi hF).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [inner_transpose_toEuclideanLin])

/-- Smoothness transfer to the least-squares merit function: if `F` is `C^k`, then
`meritPhi F` is `C^k`. -/
theorem contDiff_meritPhi {E Fsp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Fsp] [InnerProductSpace ℝ Fsp] {k : WithTop ℕ∞} {F : E → Fsp}
    (hF : ContDiff ℝ k F) : ContDiff ℝ k (meritPhi F) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).comp hF

/-- Inexact-Newton directional derivative upper bound: whenever `‖J p + F x‖ ≤ η_n * ‖F x‖` with
`η_n ≤ η`, we have `⟪F x, J p⟫_ℝ ≤ -2 * (1 - η) * meritPhi F x`. -/
theorem inner_fderiv_le_of_residualCheck {E Fsp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Fsp] [InnerProductSpace ℝ Fsp]
    {F : E → Fsp} {J : E →ₗ[ℝ] Fsp} {η_n η : ℝ} {x p : E}
    (hres : SatisfiesResidualCheck F J η_n x p) (hη : η_n ≤ η) :
    ⟪F x, J p⟫_ℝ ≤ -2 * (1 - η) * meritPhi F x := by
  have hr := hres.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg (F x)))
  have hsplit : J p = (J p + F x) - F x := by abel
  have hcs : ⟪F x, J p + F x⟫_ℝ ≤ η * ‖F x‖ ^ 2 :=
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg (F x)))).trans_eq
      (by ring)
  rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq, meritPhi_def]; linarith

/-- Inexact-Newton descent direction lemma: if `SatisfiesResidualCheck F J η_n x p` with
`η_n ≤ η < 1`, `F x ≠ 0`, and `⟪g, p⟫_ℝ = ⟪F x, J p⟫_ℝ`, then `p` is a strict descent direction
(`⟪g, p⟫_ℝ < 0`) and `p ≠ 0`. -/
theorem isDescentDirection_of_residualCheck {E Fsp : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup Fsp] [InnerProductSpace ℝ Fsp]
    {F : E → Fsp} {J : E →ₗ[ℝ] Fsp} {g : E} {η_n η : ℝ} {x p : E}
    (hres : SatisfiesResidualCheck F J η_n x p) (hη : η_n ≤ η) (hη1 : η < 1)
    (hFx : F x ≠ 0) (hg : ⟪g, p⟫_ℝ = ⟪F x, J p⟫_ℝ) :
    IsDescentDirection g p ∧ p ≠ 0 := by
  have hle := inner_fderiv_le_of_residualCheck hres hη
  have hphi_pos : 0 < meritPhi F x := by
    rw [meritPhi_def]; have hnorm : 0 < ‖F x‖ := norm_pos_iff.mpr hFx; positivity
  have hneg : ⟪g, p⟫_ℝ < 0 := by rw [hg]; nlinarith
  exact ⟨hneg, fun hp ↦ by simp [hp] at hneg⟩

end DescentLemma

/-! ### 2. Backtracking Line Search Existence and Step-Length Lower Bound -/

section BacktrackingLineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lineSearchInitStep_pos {g p : E} {εStar : ℝ} :
    0 < lineSearchInitStep g p εStar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma backtrackingStep_seq_pos {φ : E → ℝ} {g x p : E} {α εStar θMin θMax : ℝ}
    {k : ℕ} {βSeq : ℕ → ℝ} (hθ0 : 0 < θMin)
    (h0 : βSeq 0 = lineSearchInitStep g p εStar)
    (hstep : ∀ t < k, φ (x + βSeq t • p) > φ x + α * βSeq t * ⟪g, p⟫_ℝ ∧
      θMin * βSeq t ≤ βSeq (t + 1) ∧ βSeq (t + 1) ≤ θMax * βSeq t) :
    ∀ t ≤ k, 0 < βSeq t := by
  intro t ht
  induction t with
  | zero => rw [h0]; exact lineSearchInitStep_pos
  | succ t ih =>
    exact (mul_pos hθ0 (ih (Nat.le_of_succ_le ht))).trans_le (hstep t (Nat.lt_of_succ_le ht)).2.1

/-- Finite backtracking termination: for any `L`-smooth function `φ` (`0 < L`), Armijo parameter
`α < 1`, shrinkage bounds `0 < θMin ≤ θMax < 1`, and strict descent direction `p`, there exists
`βOut > 0` accepted in finitely many Armijo backtracking steps. -/
theorem exists_isBacktrackingStep_of_hasLipschitzGrad {L α εStar θMin θMax : ℝ}
    {φ : E → ℝ} {g : E → E} {x p : E}
    (hφ : TauCeti.HasLipschitzGrad L φ g) (hL : 0 < L) (hα1 : α < 1)
    (hθ0 : 0 < θMin) (hθle : θMin ≤ θMax) (hθ1 : θMax < 1)
    (hdesc : IsDescentDirection (g x) p) :
    ∃ βOut > 0, IsBacktrackingStep φ (g x) x p α εStar θMin θMax βOut := by
  classical
  let β0 : ℝ := lineSearchInitStep (g x) p εStar
  let βSeq : ℕ → ℝ := fun t ↦ θMin ^ t * β0
  have hβ0_pos : 0 < β0 := lineSearchInitStep_pos
  have hp2_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hp0 ↦ by simp [hp0] at hdesc)
  have hthresh_pos : 0 < 2 * (1 - α) * (-⟪g x, p⟫_ℝ) / (L * ‖p‖ ^ 2) :=
    div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hα1)) (neg_pos.mpr hdesc)) (mul_pos hL hp2_pos)
  have htend : Tendsto βSeq atTop (𝓝 0) := by
    simpa [βSeq] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le (lt_of_le_of_lt hθle hθ1)).mul_const β0
  have hex : ∃ t : ℕ, φ (x + βSeq t • p) ≤ φ x + α * βSeq t * ⟪g x, p⟫_ℝ := by
    obtain ⟨t, ht⟩ := (htend.eventually (Iio_mem_nhds hthresh_pos)).exists
    refine ⟨t, ?_⟩
    have hβt_pos : 0 < βSeq t := mul_pos (pow_pos hθ0 t) hβ0_pos
    have hquad := hφ.apply_le_add_inner_add_div_norm_sq x (x + βSeq t • p)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβt_pos.le] at hquad
    have hmul := (lt_div_iff₀ (mul_pos hL hp2_pos)).mp ht
    nlinarith
  let k : ℕ := Nat.find hex
  refine ⟨βSeq k, mul_pos (pow_pos hθ0 k) hβ0_pos, k, βSeq, by simp [βSeq, β0], rfl, fun t ht ↦ ?_,
    Nat.find_spec hex⟩
  have hβt_pos : 0 < βSeq t := mul_pos (pow_pos hθ0 t) hβ0_pos
  have hnext : βSeq (t + 1) = θMin * βSeq t := by simp only [βSeq, pow_succ']; ring
  exact ⟨lt_of_not_ge (Nat.find_min hex ht), by linarith,
    hnext ▸ mul_le_mul_of_nonneg_right hθle hβt_pos.le⟩

/-- Backtracking step-length lower bound: every step size `βOut` accepted by `IsBacktrackingStep`
along a strict descent direction `p` for an `L`-smooth function `φ` satisfies `0 < βOut` and
`(-⟪g x, p⟫_ℝ / ‖p‖) * min εStar ((1 - α) / L * θMin) ≤ βOut * ‖p‖`. -/
theorem backtrackingStep_mul_norm_ge {L α εStar θMin θMax βOut : ℝ}
    {φ : E → ℝ} {g : E → E} {x p : E}
    (hφ : TauCeti.HasLipschitzGrad L φ g) (hL : 0 < L) (hα1 : α < 1)
    (hε : 0 < εStar) (hθ0 : 0 < θMin) (hdesc : IsDescentDirection (g x) p)
    (hbt : IsBacktrackingStep φ (g x) x p α εStar θMin θMax βOut) :
    0 < βOut ∧ (-⟪g x, p⟫_ℝ / ‖p‖) * min εStar ((1 - α) / L * θMin) ≤ βOut * ‖p‖ := by
  rcases hbt with ⟨k, βSeq, h0, hk, hstep, _⟩
  refine ⟨hk ▸ backtrackingStep_seq_pos hθ0 h0 hstep k le_rfl, ?_⟩
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (fun hp0 ↦ by simp [hp0] at hdesc)
  have hneg_pos : 0 < -⟪g x, p⟫_ℝ := neg_pos.mpr hdesc
  cases k with
  | zero =>
    have hge_init : εStar * (-⟪g x, p⟫_ℝ) / ‖p‖ ^ 2 ≤ βOut := by
      rw [← hk, h0, lineSearchInitStep_def, ← abs_of_neg hdesc]; exact le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left (min_le_left εStar ((1 - α) / L * θMin))
      (div_nonneg hneg_pos.le hp_pos.le)
    have h2 : (-⟪g x, p⟫_ℝ / ‖p‖) * εStar = (εStar * (-⟪g x, p⟫_ℝ) / ‖p‖ ^ 2) * ‖p‖ := by
      field_simp [hp_pos.ne']
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hge_init hp_pos.le)
  | succ m =>
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hβm_pos : 0 < βSeq m := backtrackingStep_seq_pos hθ0 h0 hstep m hm_lt.le
    have hfail := (hstep m hm_lt).1
    have hshrink := (hstep m hm_lt).2.1
    have hquad := hφ.apply_le_add_inner_add_div_norm_sq x (x + βSeq m • p)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβm_pos.le] at hquad
    have hβm_gt : (1 - α) / L * (-⟪g x, p⟫_ℝ / ‖p‖ ^ 2) < βSeq m := by
      have h2 : (1 - α) * (-⟪g x, p⟫_ℝ) * βSeq m < L * ‖p‖ ^ 2 * βSeq m * βSeq m := by
        have : 0 < L / 2 * (βSeq m * ‖p‖) ^ 2 := by positivity
        nlinarith
      rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hL (sq_pos_of_pos hp_pos))]
      linarith [lt_of_mul_lt_mul_right h2 hβm_pos.le]
    have hβout_ge : θMin * ((1 - α) / L * (-⟪g x, p⟫_ℝ / ‖p‖ ^ 2)) ≤ βOut :=
      hk ▸ (mul_le_mul_of_nonneg_left hβm_gt.le hθ0.le).trans hshrink
    have h1 := mul_le_mul_of_nonneg_left (min_le_right εStar ((1 - α) / L * θMin))
      (div_nonneg hneg_pos.le hp_pos.le)
    have h2 : (-⟪g x, p⟫_ℝ / ‖p‖) * ((1 - α) / L * θMin) =
        (θMin * ((1 - α) / L * (-⟪g x, p⟫_ℝ / ‖p‖ ^ 2))) * ‖p‖ := by
      field_simp [hp_pos.ne', hL.ne']
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hβout_ge hp_pos.le)

end BacktrackingLineSearch

/-! ### 3. Global Convergence of Inexact-Newton `nlTGCR` and Undamped Counterexample -/

section GlobalConvergenceHilbert

/-- Coordinate-free Hilbert-space global merit convergence under `TauCeti.HasLipschitzGrad`: on any
real inner product space `E`, if `meritPhi F` has `L`-Lipschitz gradient `g` (`0 < L`), each step
has invertible Fréchet derivative `J n : E ≃L[ℝ] E` with `‖(J n).symm‖ ≤ M`, satisfies the residual
check `ηSeq n ≤ η < 1` (`0 ≤ η`), and updates via `IsBacktrackingStep`, then every nonzero residual
yields a strict descent direction and `meritPhi F (x n)` converges geometrically to `0`. -/
theorem global_merit_tendsto_zero_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L α εStar θMin θMax η M : ℝ}
    {F g : E → E} {J : ℕ → E ≃L[ℝ] E} {x p : ℕ → E} {ηSeq : ℕ → ℝ}
    (hφ : TauCeti.HasLipschitzGrad L (meritPhi F) g) (hL : 0 < L)
    (hDeriv : ∀ n, HasFDerivAt F (J n : E →L[ℝ] E) (x n))
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < εStar) (hθ0 : 0 < θMin)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη : ∀ n, ηSeq n ≤ η)
    (hres : ∀ n, SatisfiesResidualCheck F (J n : E →L[ℝ] E).toLinearMap (ηSeq n) (x n) (p n))
    (hinv : ∀ n, ‖((J n).symm : E →L[ℝ] E)‖ ≤ M)
    (hupd : ∀ n, (F (x n) = 0 ∧ x (n + 1) = x n) ∨
      (F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) (g (x n)) (x n) (p n) α εStar θMin θMax β_n ∧
        x (n + 1) = x n + β_n • p n)) :
    (∀ n, F (x n) ≠ 0 → IsDescentDirection (g (x n)) (p n)) ∧
      Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
  have hg_inner : ∀ n, ⟪g (x n), p n⟫_ℝ = ⟪F (x n), J n (p n)⟫_ℝ := fun n ↦ by
    have hu := (hφ.hasFDerivAt (x n)).unique (hasFDerivAt_meritPhi (hDeriv n))
    simpa using congrArg (fun T : E →L[ℝ] ℝ ↦ T (p n)) hu
  refine ⟨fun n hne ↦ (isDescentDirection_of_residualCheck (hres n) (hη n) hη1 hne
    (hg_inner n)).1, ?_⟩
  let M1 : ℝ := max M 1
  have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1η_pos : 0 < 1 + η := by linarith
  have hM1η_pos : 0 < M1 * (1 + η) := mul_pos hM1 h1η_pos
  let C : ℝ := min εStar ((1 - α) / L * θMin)
  have hC_pos : 0 < C := lt_min hε (mul_pos (div_pos (sub_pos.mpr hα1) hL) hθ0)
  let q : ℝ := max 0 (1 - 2 * α * C * ((1 - η) / (M1 * (1 + η))) ^ 2)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt zero_lt_one (by
    have h1mη : 0 < 1 - η := sub_pos.mpr hη1
    have : 0 < 2 * α * C * ((1 - η) / (M1 * (1 + η))) ^ 2 := by positivity
    linarith)
  have hstep : ∀ n, meritPhi F (x (n + 1)) ≤ q * meritPhi F (x n) := fun n ↦ by
    rcases hupd n with ⟨hFx0, hxEq⟩ | ⟨hFx_ne, β_n, hbt, hxEq⟩
    · simp [hxEq, hFx0, meritPhi_def]
    · have hdesc := isDescentDirection_of_residualCheck (hres n) (hη n) hη1 hFx_ne (hg_inner n)
      have hbt_lb := backtrackingStep_mul_norm_ge hφ hL hα1 hε hθ0 hdesc.1 hbt
      have hp_pos : 0 < ‖p n‖ := norm_pos_iff.mpr hdesc.2
      have hFx_pos : 0 < ‖F (x n)‖ := norm_pos_iff.mpr hFx_ne
      have hp_le : ‖p n‖ ≤ M1 * (1 + η) * ‖F (x n)‖ := by
        have hr : ‖J n (p n) + F (x n)‖ ≤ η * ‖F (x n)‖ :=
          (hres n).trans (mul_le_mul_of_nonneg_right (hη n) hFx_pos.le)
        have hp_eq : p n = ((J n).symm : E →L[ℝ] E) ((J n (p n) + F (x n)) - F (x n)) := by
          rw [show (J n (p n) + F (x n)) - F (x n) = J n (p n) by abel]; simp
        have hdiff : ‖(J n (p n) + F (x n)) - F (x n)‖ ≤ (1 + η) * ‖F (x n)‖ := by
          linarith [norm_sub_le (J n (p n) + F (x n)) (F (x n))]
        have hinv1 : ‖((J n).symm : E →L[ℝ] E)‖ ≤ M1 := (hinv n).trans (le_max_left _ _)
        calc
          ‖p n‖ = ‖((J n).symm : E →L[ℝ] E) ((J n (p n) + F (x n)) - F (x n))‖ :=
            congrArg norm hp_eq
          _ ≤ ‖((J n).symm : E →L[ℝ] E)‖ * ‖(J n (p n) + F (x n)) - F (x n)‖ :=
            ((J n).symm : E →L[ℝ] E).le_opNorm _
          _ ≤ M1 * ((1 + η) * ‖F (x n)‖) :=
            mul_le_mul hinv1 hdiff (norm_nonneg _) hM1.le
          _ = M1 * (1 + η) * ‖F (x n)‖ := by ring
      have hneg_ge : (1 - η) * ‖F (x n)‖ ^ 2 ≤ -⟪g (x n), p n⟫_ℝ := by
        have hle : ⟪F (x n), J n (p n)⟫_ℝ ≤ -2 * (1 - η) * meritPhi F (x n) :=
          inner_fderiv_le_of_residualCheck (hres n) (hη n)
        rw [← hg_inner n, meritPhi_def] at hle; linarith
      have hratio : (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ ≤ -⟪g (x n), p n⟫_ℝ / ‖p n‖ := by
        rw [le_div_iff₀ hp_pos]
        have hmul := mul_le_mul_of_nonneg_left hp_le
          (show 0 ≤ (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ by positivity)
        have hsimp : (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ * (M1 * (1 + η) * ‖F (x n)‖) =
            (1 - η) * ‖F (x n)‖ ^ 2 := by field_simp [hM1.ne', h1η_pos.ne']
        linarith
      have hβ_inner : C * ((1 - η) / (M1 * (1 + η)) * ‖F (x n)‖) ^ 2 ≤
          β_n * (-⟪g (x n), p n⟫_ℝ) := by
        have hsq := sq_le_sq'
          (by nlinarith [div_nonneg (sub_nonneg.mpr hη1.le) hM1η_pos.le, hFx_pos]) hratio
        have h1 := mul_le_mul_of_nonneg_left hbt_lb.2
          (div_nonneg (neg_pos.mpr hdesc.1).le hp_pos.le)
        have h2 : (-⟪g (x n), p n⟫_ℝ / ‖p n‖) * (β_n * ‖p n‖) =
            β_n * (-⟪g (x n), p n⟫_ℝ) := by field_simp [hp_pos.ne']
        nlinarith [hsq, h1, h2]
      rcases hbt with ⟨_, _, _, _, _, harm⟩
      have hphi_eq : ‖F (x n)‖ ^ 2 = 2 * meritPhi F (x n) := by rw [meritPhi_def]; ring
      rw [mul_pow, hphi_eq] at hβ_inner
      rw [hxEq]
      have hdec : meritPhi F (x n + β_n • p n) ≤
          (1 - 2 * α * C * ((1 - η) / (M1 * (1 + η))) ^ 2) * meritPhi F (x n) := by nlinarith
      exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (meritPhi_nonneg F (x n)))
  have hpow_le : ∀ n, meritPhi F (x n) ≤ q ^ n * meritPhi F (x 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ((hstep n).trans (mul_le_mul_of_nonneg_left ih hq0)).trans_eq
        (by rw [pow_succ']; ring)
  exact squeeze_zero (fun n ↦ meritPhi_nonneg F (x n)) hpow_le
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (meritPhi F (x 0)))

end GlobalConvergenceHilbert

section GlobalConvergenceEuclidean

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma norm_step_le_of_residualCheck_matrix
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {A : Matrix I I ℝ}
    {η_n η M : ℝ} {x p : EuclideanSpace ℝ I}
    (hres : SatisfiesResidualCheck F A.toEuclideanLin η_n x p)
    (hη : η_n ≤ η) (hunit : IsUnit A)
    (hinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ M) :
    ‖p‖ ≤ M * (1 + η) * ‖F x‖ := by
  have hinv_apply : A⁻¹.toEuclideanLin (A.toEuclideanLin p) = p := WithLp.ofLp_injective 2 <| by
    change A⁻¹ *ᵥ (A *ᵥ p.ofLp) = p.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hr := hres.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg (F x)))
  have hp_eq : p = (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ((A.toEuclideanLin p + F x) - F x) := by
    rw [Matrix.toEuclideanCLM_apply, show (A.toEuclideanLin p + F x) - F x = A.toEuclideanLin p
      by abel, hinv_apply]
  have hnorm_diff : ‖(A.toEuclideanLin p + F x) - F x‖ ≤ (1 + η) * ‖F x‖ := by
    linarith [norm_sub_le (A.toEuclideanLin p + F x) (F x)]
  calc
    ‖p‖ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ((A.toEuclideanLin p + F x) - F x)‖ :=
      congrArg norm hp_eq
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ * ‖(A.toEuclideanLin p + F x) - F x‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _
    _ ≤ M * ((1 + η) * ‖F x‖) :=
      mul_le_mul hinv hnorm_diff (norm_nonneg _) ((norm_nonneg _).trans hinv)
    _ = M * (1 + η) * ‖F x‖ := by ring

private lemma armijo_telescoping_step
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {A : Matrix I I ℝ}
    {α η M β_n : ℝ} {x p : EuclideanSpace ℝ I} {η_n : ℝ}
    (hα0 : 0 < α) (hη0 : 0 ≤ η) (hη1 : η < 1) (hM : 0 ≤ M) (hβ : 0 < β_n)
    (hres : SatisfiesResidualCheck F A.toEuclideanLin η_n x p) (hη : η_n ≤ η)
    (hunit : IsUnit A) (hinv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ M)
    (hFx_ne : F x ≠ 0)
    (harm : meritPhi F (x + β_n • p) ≤ meritPhi F x + α * β_n * ⟪Aᵀ.toEuclideanLin (F x), p⟫_ℝ) :
    ‖F (x + β_n • p)‖ ≤ ‖F x‖ ∧
      meritPhi F (x + β_n • p) ≤ meritPhi F x ∧
      ‖(x + β_n • p) - x‖ ≤
        (M * (1 + η) / (α * (1 - η))) * (‖F x‖ - ‖F (x + β_n • p)‖) := by
  have hg := inner_transpose_toEuclideanLin A (F x) p
  have hle := inner_fderiv_le_of_residualCheck hres hη
  rw [← hg] at hle
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx_ne
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hα1mη_pos : 0 < α * (1 - η) := mul_pos hα0 h1mη_pos
  have hphi_dec : meritPhi F (x + β_n • p) ≤
      meritPhi F x - α * β_n * (2 * (1 - η) * meritPhi F x) := by
    have := mul_le_mul_of_nonneg_left hle (mul_pos hα0 hβ).le
    linarith
  have hphi_le : meritPhi F (x + β_n • p) ≤ meritPhi F x := by
    have : 0 ≤ α * β_n * (2 * (1 - η) * meritPhi F x) := by
      have := meritPhi_nonneg F x; positivity
    linarith
  have hsq_dec : α * (1 - η) * β_n * ‖F x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖F x‖ ^ 2 - ‖F (x + β_n • p)‖ ^ 2) := by
    rw [meritPhi_def, meritPhi_def] at hphi_dec; linarith
  have hnorm_le : ‖F (x + β_n • p)‖ ≤ ‖F x‖ := by
    have hsq : ‖F (x + β_n • p)‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
      have : 0 ≤ α * (1 - η) * β_n * ‖F x‖ ^ 2 := by positivity
      linarith
    nlinarith [norm_nonneg (F (x + β_n • p)), hFx_pos]
  have hprod : α * (1 - η) * β_n * ‖F x‖ ^ 2 ≤ ‖F x‖ * (‖F x‖ - ‖F (x + β_n • p)‖) := by
    have h1 : (1 / 2 : ℝ) * (‖F x‖ ^ 2 - ‖F (x + β_n • p)‖ ^ 2) =
        (1 / 2 : ℝ) * (‖F x‖ + ‖F (x + β_n • p)‖) * (‖F x‖ - ‖F (x + β_n • p)‖) := by ring
    have h2 : (1 / 2 : ℝ) * (‖F x‖ + ‖F (x + β_n • p)‖) ≤ ‖F x‖ := by linarith
    exact hsq_dec.trans (h1 ▸ mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hnorm_le))
  have hβF_le : α * (1 - η) * (β_n * ‖F x‖) ≤ ‖F x‖ - ‖F (x + β_n • p)‖ := by
    nlinarith [hFx_pos]
  have hp_le := norm_step_le_of_residualCheck_matrix hres hη hunit hinv
  refine ⟨hnorm_le, hphi_le, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ.le]
  have hstep1 : β_n * ‖p‖ ≤ M * (1 + η) * (β_n * ‖F x‖) := by
    have := mul_le_mul_of_nonneg_left hp_le hβ.le; linarith
  have hstep2 : β_n * ‖F x‖ ≤ (‖F x‖ - ‖F (x + β_n • p)‖) / (α * (1 - η)) :=
    (le_div_iff₀ hα1mη_pos).mpr (by linarith)
  have h1η_nn : 0 ≤ M * (1 + η) := mul_nonneg hM (by linarith)
  exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 h1η_nn)).trans_eq (by ring)

/-- Global iterate and merit convergence of inexact-Newton with Armijo backtracking line search on
`EuclideanSpace ℝ I`: under `C^1` smoothness of `meritPhi F` (without assuming a globally Lipschitz
gradient), residual checks `ηSeq n ≤ η < 1` (`0 ≤ η`), uniformly bounded inverse Jacobians
`‖(J n)⁻¹‖ ≤ M`, and `IsBacktrackingStep` updates (`0 < α < 1`, `0 < εStar`, `0 < θMin`), every
nonzero residual produces a strict descent direction, the iterates `x n` converge to a root `xStar`
satisfying `F xStar = 0` and `meritPhi F xStar = 0`, and `meritPhi F (x n) → 0`. -/
theorem global_convergence_with_bounded_jacobian {α εStar θMin θMax η M : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : ℕ → Matrix I I ℝ}
    {x p : ℕ → EuclideanSpace ℝ I} {ηSeq : ℕ → ℝ}
    (hPhi : ContDiff ℝ 1 (meritPhi F))
    (hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n))
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < εStar) (hθ0 : 0 < θMin)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη : ∀ n, ηSeq n ≤ η)
    (hres : ∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n) (p n))
    (hunit : ∀ n, IsUnit (J n))
    (hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M)
    (hupd : ∀ n, (F (x n) = 0 ∧ x (n + 1) = x n) ∨
      (F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) ((J n)ᵀ.toEuclideanLin (F (x n))) (x n) (p n)
          α εStar θMin θMax β_n ∧
        x (n + 1) = x n + β_n • p n)) :
    (∀ n, F (x n) ≠ 0 → IsDescentDirection ((J n)ᵀ.toEuclideanLin (F (x n))) (p n)) ∧
      ∃ xStar : EuclideanSpace ℝ I,
        F xStar = 0 ∧ meritPhi F xStar = 0 ∧
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
  have hdesc_all : ∀ n, F (x n) ≠ 0 →
      IsDescentDirection ((J n)ᵀ.toEuclideanLin (F (x n))) (p n) ∧ p n ≠ 0 :=
    fun n hne ↦ isDescentDirection_of_residualCheck (hres n) (hη n) hη1 hne
      (inner_transpose_toEuclideanLin (J n) (F (x n)) (p n))
  refine ⟨fun n hne ↦ (hdesc_all n hne).1, ?_⟩
  let M1 : ℝ := max M 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinv1 : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M1 :=
    fun n ↦ (hinv n).trans (le_max_left _ _)
  have h1η_pos : 0 < 1 + η := by linarith
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη1
  let C : ℝ := M1 * (1 + η) / (α * (1 - η))
  have hC_pos : 0 < C := div_pos (mul_pos hM1_pos h1η_pos) (mul_pos hα0 h1mη_pos)
  have htele : ∀ n, ‖F (x (n + 1))‖ ≤ ‖F (x n)‖ ∧
      meritPhi F (x (n + 1)) ≤ meritPhi F (x n) ∧
      ‖x (n + 1) - x n‖ ≤ C * (‖F (x n)‖ - ‖F (x (n + 1))‖) := fun n ↦ by
    rcases hupd n with ⟨hFx0, hxEq⟩ | ⟨hFx_ne, β_n, hbt, hxEq⟩
    · rw [hxEq]; simp
    · rcases hbt with ⟨k, βTrial, h0, hk, hstep, harm⟩
      have hβ_pos : 0 < β_n := hk ▸ backtrackingStep_seq_pos hθ0 h0 hstep k le_rfl
      rw [hxEq]
      exact armijo_telescoping_step hα0 hη0 hη1 hM1_pos.le hβ_pos (hres n) (hη n) (hunit n)
        (hinv1 n) hFx_ne harm
  have hsum_le : ∀ N, ∑ k ∈ Finset.range N, dist (x k) (x (k + 1)) ≤ C * ‖F (x 0)‖ := fun N ↦ by
    calc
      ∑ k ∈ Finset.range N, dist (x k) (x (k + 1))
          = ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ :=
        Finset.sum_congr rfl fun k _ ↦ dist_comm (x k) (x (k + 1)) ▸ dist_eq_norm _ _
      _ ≤ ∑ k ∈ Finset.range N, C * (‖F (x k)‖ - ‖F (x (k + 1))‖) :=
        Finset.sum_le_sum fun k _ ↦ (htele k).2.2
      _ = C * ∑ k ∈ Finset.range N, (‖F (x k)‖ - ‖F (x (k + 1))‖) := (Finset.mul_sum ..).symm
      _ = C * (‖F (x 0)‖ - ‖F (x N)‖) := by rw [Finset.sum_range_sub']
      _ ≤ C * ‖F (x 0)‖ := mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hC_pos.le
  have hsum : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hstep_zero : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    simpa using ((hxStar.comp (tendsto_add_atTop_nat 1)).sub hxStar).norm
  have hx_ball : ∀ n, ‖x n - x 0‖ ≤ C * ‖F (x 0)‖ := by
    have haux : ∀ n, ‖x n - x 0‖ ≤ C * (‖F (x 0)‖ - ‖F (x n)‖) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have htri : ‖x (n + 1) - x 0‖ ≤ ‖x (n + 1) - x n‖ + ‖x n - x 0‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x (n + 1) - x n) (x n - x 0)
        linarith [(htele n).2.2, ih]
    exact fun n ↦ (haux n).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (norm_nonneg _)) hC_pos.le)
  have hphi_antitone : Antitone (fun n ↦ meritPhi F (x n)) :=
    antitone_nat_of_succ_le fun n ↦ (htele n).2.1
  have hphi_zero : Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε0 hε0
    by_contra hnot
    push Not at hnot
    have hphi_ge : ∀ n, ε0 ≤ meritPhi F (x n) := fun n ↦ by
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hmn, hm⟩ := hnot n
      have hle_m := hphi_antitone hmn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (meritPhi_nonneg F (x m))] at hm
      linarith
    let δ : ℝ := Real.sqrt (2 * ε0)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hF_ge : ∀ n, δ ≤ ‖F (x n)‖ := fun n ↦ by
      have h1 := hphi_ge n
      rw [meritPhi_def] at h1
      have hsq : δ ^ 2 ≤ ‖F (x n)‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
      nlinarith [norm_nonneg (F (x n)), hδ_pos]
    have hFx_ne : ∀ n, F (x n) ≠ 0 := fun n h0 ↦ by
      have hle := hF_ge n; simp only [h0, norm_zero] at hle; linarith
    let R : ℝ := C * ‖F (x 0)‖ + 1
    let K : Set (EuclideanSpace ℝ I) := closedBall (x 0) R
    have hK_compact : IsCompact K := isCompact_closedBall (x 0) R
    have hcont_fderiv : Continuous (fderiv ℝ (meritPhi F)) := (contDiff_one_iff_fderiv.mp hPhi).2
    have hdiff_phi : Differentiable ℝ (meritPhi F) := hPhi.differentiable one_ne_zero
    have huc := Metric.uniformContinuousOn_iff.mp
      (hK_compact.uniformContinuousOn_of_continuous hcont_fderiv.continuousOn)
    let γ : ℝ := (1 - α) * ((1 - η) / (2 * M1 * (1 + η))) * δ
    have hγ_pos : 0 < γ :=
      mul_pos (mul_pos (sub_pos.mpr hα1) (div_pos h1mη_pos (by positivity))) hδ_pos
    obtain ⟨δ_uc, hδ_uc_pos, huc_ball⟩ := huc γ hγ_pos
    let c0 : ℝ := εStar * ((1 - η) / (M1 * (1 + η))) * δ
    have hc0_pos : 0 < c0 :=
      mul_pos (mul_pos hε (div_pos h1mη_pos (mul_pos hM1_pos h1η_pos))) hδ_pos
    let thresh : ℝ := min c0 (θMin * min 1 (δ_uc / 2))
    have hthresh_pos : 0 < thresh :=
      lt_min hc0_pos (mul_pos hθ0 (lt_min zero_lt_one (half_pos hδ_uc_pos)))
    obtain ⟨n, hn_lt⟩ := (hstep_zero.eventually (Iio_mem_nhds hthresh_pos)).exists
    rcases hupd n with ⟨h0, _⟩ | ⟨_, β_n, hbt, hxEq⟩
    · exact hFx_ne n h0
    · rcases hbt with ⟨k, βTrial, h0, hk, hstep, _⟩
      have hβ_pos : 0 < β_n := hk ▸ backtrackingStep_seq_pos hθ0 h0 hstep k le_rfl
      have hstep_n : β_n * ‖p n‖ < thresh := by
        rwa [hxEq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ_pos.le] at hn_lt
      set g_n : EuclideanSpace ℝ I := (J n)ᵀ.toEuclideanLin (F (x n))
      have hdesc := hdesc_all n (hFx_ne n)
      have hp_pos : 0 < ‖p n‖ := norm_pos_iff.mpr hdesc.2
      have hp_le := norm_step_le_of_residualCheck_matrix (hres n) (hη n) (hunit n) (hinv1 n)
      have hneg_ge : (1 - η) * ‖F (x n)‖ ^ 2 ≤ -⟪g_n, p n⟫_ℝ := by
        have hle := inner_fderiv_le_of_residualCheck (hres n) (hη n)
        rw [← inner_transpose_toEuclideanLin (J n) (F (x n)) (p n), meritPhi_def] at hle
        dsimp only [g_n]; linarith
      have hratio : (1 - η) / (M1 * (1 + η)) * δ ≤ -⟪g_n, p n⟫_ℝ / ‖p n‖ := by
        have hr1 : (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ ≤ -⟪g_n, p n⟫_ℝ / ‖p n‖ := by
          rw [le_div_iff₀ hp_pos]
          have hmul := mul_le_mul_of_nonneg_left hp_le
            (show 0 ≤ (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ by positivity)
          have hsimp : (1 - η) / (M1 * (1 + η)) * ‖F (x n)‖ * (M1 * (1 + η) * ‖F (x n)‖) =
              (1 - η) * ‖F (x n)‖ ^ 2 := by field_simp [hM1_pos.ne', h1η_pos.ne']
          linarith
        exact (mul_le_mul_of_nonneg_left (hF_ge n) (by positivity)).trans hr1
      cases k with
      | zero =>
        have hinit_ge : εStar * (-⟪g_n, p n⟫_ℝ) / ‖p n‖ ^ 2 ≤ β_n := by
          rw [← hk, h0, lineSearchInitStep_def, ← abs_of_neg hdesc.1]; exact le_max_right _ _
        have hc0_le : c0 ≤ β_n * ‖p n‖ := by
          have h1 := mul_le_mul_of_nonneg_left hratio hε.le
          have h2 := mul_le_mul_of_nonneg_right hinit_ge hp_pos.le
          have h3 : εStar * (-⟪g_n, p n⟫_ℝ) / ‖p n‖ ^ 2 * ‖p n‖ =
              εStar * (-⟪g_n, p n⟫_ℝ / ‖p n‖) := by field_simp [hp_pos.ne']
          dsimp only [c0]; linarith
        linarith [hstep_n.trans_le (min_le_left _ _)]
      | succ m =>
        have hm_lt : m < m + 1 := Nat.lt_succ_self m
        set β_prev : ℝ := βTrial m
        have hβprev_pos : 0 < β_prev := backtrackingStep_seq_pos hθ0 h0 hstep m hm_lt.le
        have hfail : meritPhi F (x n + β_prev • p n) >
            meritPhi F (x n) + α * β_prev * ⟪g_n, p n⟫_ℝ := (hstep m hm_lt).1
        have hshrink : θMin * β_prev ≤ β_n := hk ▸ (hstep m hm_lt).2.1
        set r_n : ℝ := β_prev * ‖p n‖
        have hr_n_pos : 0 < r_n := mul_pos hβprev_pos hp_pos
        have hr_n_lt : r_n < min 1 (δ_uc / 2) := by
          have h1 : θMin * r_n ≤ β_n * ‖p n‖ := by
            dsimp only [r_n]; nlinarith [mul_le_mul_of_nonneg_right hshrink hp_pos.le]
          have h2 : θMin * r_n < θMin * min 1 (δ_uc / 2) :=
            h1.trans_lt (hstep_n.trans_le (min_le_right _ _))
          exact lt_of_mul_lt_mul_left h2 hθ0.le
        have hr_n_le1 : r_n ≤ 1 := (lt_of_lt_of_le hr_n_lt (min_le_left _ _)).le
        have hr_n_lt_uc : r_n < δ_uc :=
          (lt_of_lt_of_le hr_n_lt (min_le_right _ _)).trans (half_lt_self hδ_uc_pos)
        have hBn_sub : closedBall (x n) r_n ⊆ K := fun z hz ↦ by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          have htri : ‖z - x 0‖ ≤ ‖z - x n‖ + ‖x n - x 0‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (z - x n) (x n - x 0)
          dsimp only [R]; linarith [hx_ball n]
        have hfderiv_xn : fderiv ℝ (meritPhi F) (x n) = innerSL ℝ g_n :=
          (hasFDerivAt_meritPhi_matrix (hDeriv n)).fderiv
        let Φ : EuclideanSpace ℝ I → ℝ :=
          fun z ↦ meritPhi F z - fderiv ℝ (meritPhi F) (x n) (z - x n)
        have hΦd : ∀ z ∈ closedBall (x n) r_n,
            HasFDerivWithinAt Φ (fderiv ℝ (meritPhi F) z - fderiv ℝ (meritPhi F) (x n))
              (closedBall (x n) r_n) z := fun z _ ↦
          (((hdiff_phi z).hasFDerivAt).sub (by
            simpa [Function.comp_def] using
              (fderiv ℝ (meritPhi F) (x n)).hasFDerivAt.comp z
                ((hasFDerivAt_id z).sub_const (x n)))).hasFDerivWithinAt
        have hΦbd : ∀ z ∈ closedBall (x n) r_n,
            ‖fderiv ℝ (meritPhi F) z - fderiv ℝ (meritPhi F) (x n)‖ ≤ γ := fun z hz ↦ by
          have hdist : dist z (x n) < δ_uc := (mem_closedBall.mp hz).trans_lt hr_n_lt_uc
          have huc_z := huc_ball z (hBn_sub hz) (x n)
            (hBn_sub (mem_closedBall_self hr_n_pos.le)) hdist
          rw [dist_eq_norm] at huc_z; exact huc_z.le
        have hxnp_mem : x n + β_prev • p n ∈ closedBall (x n) r_n := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hβprev_pos.le]
        have hmvt := (convex_closedBall (x n) r_n).norm_image_sub_le_of_norm_hasFDerivWithin_le
          hΦd hΦbd (mem_closedBall_self hr_n_pos.le) hxnp_mem
        have hΦ_diff : Φ (x n + β_prev • p n) - Φ (x n) =
            meritPhi F (x n + β_prev • p n) - meritPhi F (x n) - β_prev * ⟪g_n, p n⟫_ℝ := by
          simp only [Φ, hfderiv_xn, add_sub_cancel_left, sub_self,
            innerSL_apply_apply, real_inner_smul_right, inner_zero_right]
          ring
        have hmvt_le : meritPhi F (x n + β_prev • p n) - meritPhi F (x n) -
            β_prev * ⟪g_n, p n⟫_ℝ ≤ γ * r_n := by
          rw [hΦ_diff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβprev_pos.le,
            Real.norm_eq_abs] at hmvt
          exact (le_abs_self _).trans hmvt
        have hfail_lb : (1 - α) * (β_prev * (-⟪g_n, p n⟫_ℝ)) < γ * r_n := by linarith
        have hinner_lb : 2 * γ * r_n ≤ (1 - α) * (β_prev * (-⟪g_n, p n⟫_ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hratio hr_n_pos.le) (sub_pos.mpr hα1).le
          have h2 : (-⟪g_n, p n⟫_ℝ / ‖p n‖) * r_n = β_prev * (-⟪g_n, p n⟫_ℝ) := by
            dsimp only [r_n]; field_simp [hp_pos.ne']
          have h3 : 2 * γ * r_n = (1 - α) * ((1 - η) / (M1 * (1 + η)) * δ * r_n) := by
            dsimp only [γ]
            field_simp [hM1_pos.ne', h1η_pos.ne']
          rw [h2] at h1
          linarith
        linarith [mul_pos hγ_pos hr_n_pos]
  have hphi_xStar : meritPhi F xStar = 0 :=
    tendsto_nhds_unique ((hPhi.continuous.tendsto xStar).comp hxStar) hphi_zero
  exact ⟨xStar, (meritPhi_eq_zero_iff F xStar).mp hphi_xStar, hphi_xStar, hxStar, hphi_zero⟩

/-- Global merit convergence of inexact-Newton-Krylov with Armijo backtracking line search on
`EuclideanSpace ℝ I`: under `ContDiff ℝ 1 (meritPhi F)`, residual checks `ηSeq n ≤ η < 1`
(`0 ≤ η`), and uniformly bounded inverse Jacobians, every nonzero residual produces a strict
descent direction and `meritPhi F (x n) → 0`. -/
theorem global_merit_tendsto_zero {α εStar θMin θMax η M : ℝ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : ℕ → Matrix I I ℝ}
    {x p : ℕ → EuclideanSpace ℝ I} {ηSeq : ℕ → ℝ}
    (hPhi : ContDiff ℝ 1 (meritPhi F))
    (hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n))
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < εStar) (hθ0 : 0 < θMin)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη : ∀ n, ηSeq n ≤ η)
    (hres : ∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n) (p n))
    (hunit : ∀ n, IsUnit (J n))
    (hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M)
    (hupd : ∀ n, (F (x n) = 0 ∧ x (n + 1) = x n) ∨
      (F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) ((J n)ᵀ.toEuclideanLin (F (x n))) (x n) (p n)
          α εStar θMin θMax β_n ∧
        x (n + 1) = x n + β_n • p n)) :
    (∀ n, F (x n) ≠ 0 → IsDescentDirection ((J n)ᵀ.toEuclideanLin (F (x n))) (p n)) ∧
      Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
  obtain ⟨hdesc, _, _, _, _, hphi⟩ := global_convergence_with_bounded_jacobian hPhi hDeriv hα0 hα1
    hε hθ0 hη0 hη1 hη hres hunit hinv hupd
  exact ⟨hdesc, hphi⟩

/-- Global iterate and merit convergence of linearized `nlTGCR(m)` with Armijo backtracking line
search on `EuclideanSpace ℝ I`: specialization of `global_convergence_with_bounded_jacobian` when
each inexact-Newton direction is the displacement `linNlTgcrX F (J n) (x n) m (k n) - x n`
produced by `k n` inner steps starting at `x n`. -/
theorem global_convergence_linearized_nlTgcr {α εStar θMin θMax η M : ℝ} {m : ℕ}
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : ℕ → Matrix I I ℝ}
    {x : ℕ → EuclideanSpace ℝ I} {k : ℕ → ℕ} {ηSeq : ℕ → ℝ}
    (hPhi : ContDiff ℝ 1 (meritPhi F))
    (hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n))
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < εStar) (hθ0 : 0 < θMin)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη : ∀ n, ηSeq n ≤ η)
    (hres : ∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n)
      (linNlTgcrX F (J n) (x n) m (k n) - x n))
    (hunit : ∀ n, IsUnit (J n))
    (hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ M)
    (hupd : ∀ n, (F (x n) = 0 ∧ x (n + 1) = x n) ∨
      (F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) ((J n)ᵀ.toEuclideanLin (F (x n))) (x n)
          (linNlTgcrX F (J n) (x n) m (k n) - x n) α εStar θMin θMax β_n ∧
        x (n + 1) = x n + β_n • (linNlTgcrX F (J n) (x n) m (k n) - x n))) :
    (∀ n, F (x n) ≠ 0 →
      IsDescentDirection ((J n)ᵀ.toEuclideanLin (F (x n)))
        (linNlTgcrX F (J n) (x n) m (k n) - x n)) ∧
      ∃ xStar : EuclideanSpace ℝ I,
        F xStar = 0 ∧ meritPhi F xStar = 0 ∧
        Tendsto x atTop (𝓝 xStar) ∧ Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) :=
  global_convergence_with_bounded_jacobian hPhi hDeriv hα0 hα1 hε hθ0 hη0 hη1 hη hres hunit hinv
    hupd

private lemma nonneg_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < a + b)
  linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma diag24_inner (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪w₁, w₂⟫_ℝ = w₁.ofLp 0 * w₂.ofLp 0 + w₁.ofLp 1 * w₂.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma diag24_norm_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, diag24_inner]; ring

private lemma diag24_apply0 (w : EuclideanSpace ℝ (Fin 2)) :
    ((Matrix.diagonal ![(2 : ℝ), 4]).toEuclideanLin w).ofLp 0 = 2 * w.ofLp 0 := by
  change (Matrix.diagonal ![(2 : ℝ), 4] *ᵥ w.ofLp) 0 = 2 * w.ofLp 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma diag24_apply1 (w : EuclideanSpace ℝ (Fin 2)) :
    ((Matrix.diagonal ![(2 : ℝ), 4]).toEuclideanLin w).ofLp 1 = 4 * w.ofLp 1 := by
  change (Matrix.diagonal ![(2 : ℝ), 4] *ᵥ w.ofLp) 1 = 4 * w.ofLp 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma linNlTgcr_diag24_sub (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ A.toEuclideanLin y
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let c : ℝ := (u ^ 2 + 8 * v ^ 2) / (2 * u ^ 2 + 32 * v ^ 2)
    (linNlTgcrX F A y 2 1 - y).ofLp 0 = -2 * c * u ∧
      (linNlTgcrX F A y 2 1 - y).ofLp 1 = -4 * c * v := by
  intro A F y c
  let r₀ := -F y; let vInit := A.toEuclideanLin r₀
  let p₀ := ‖vInit‖⁻¹ • r₀; let v₀ := ‖vInit‖⁻¹ • vInit
  let PMat : Matrix (Fin 2) (Fin 1) ℝ :=
    nlTgcrWindowMat (fun j ↦ if j = 0 then p₀ else 0) 2 0
  let VMat : Matrix (Fin 2) (Fin 1) ℝ :=
    nlTgcrWindowMat (fun j ↦ if j = 0 then v₀ else 0) 2 0
  have hcoord (i : Fin 2) : (linNlTgcrX F A y 2 1 - y).ofLp i =
      p₀.ofLp i * (v₀.ofLp 0 * r₀.ofLp 0 + v₀.ofLp 1 * r₀.ofLp 1) := by
    change (y + PMat.toEuclideanLin (VMatᵀ.toEuclideanLin r₀) - y).ofLp i = _
    rw [add_sub_cancel_left y _]
    change (PMat *ᵥ (VMatᵀ *ᵥ r₀.ofLp)) i = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]; rfl
  have hy0 : y.ofLp 0 = u := rfl; have hy1 : y.ofLp 1 = v := rfl
  have hr0 : r₀.ofLp 0 = -2 * u := by
    dsimp only [r₀, F]; rw [WithLp.ofLp_neg, Pi.neg_apply, diag24_apply0, hy0]; ring
  have hr1 : r₀.ofLp 1 = -4 * v := by
    dsimp only [r₀, F]; rw [WithLp.ofLp_neg, Pi.neg_apply, diag24_apply1, hy1]; ring
  have hv0 : vInit.ofLp 0 = -4 * u := by dsimp only [vInit]; rw [diag24_apply0, hr0]; ring
  have hv1 : vInit.ofLp 1 = -16 * v := by dsimp only [vInit]; rw [diag24_apply1, hr1]; ring
  have hvnorm2 : ‖vInit‖ ^ 2 = 16 * u ^ 2 + 256 * v ^ 2 := by
    rw [diag24_norm_sq, hv0, hv1]; ring
  have hp_gen (i : Fin 2) : (linNlTgcrX F A y 2 1 - y).ofLp i = c * r₀.ofLp i := by
    rw [hcoord i]; simp only [p₀, v₀, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [show ‖vInit‖⁻¹ * r₀.ofLp i *
        (‖vInit‖⁻¹ * vInit.ofLp 0 * r₀.ofLp 0 + ‖vInit‖⁻¹ * vInit.ofLp 1 * r₀.ofLp 1) =
        ((vInit.ofLp 0 * r₀.ofLp 0 + vInit.ofLp 1 * r₀.ofLp 1) / ‖vInit‖ ^ 2) * r₀.ofLp i by ring,
      hv0, hv1, hr0, hr1, hvnorm2]
    congr 1; dsimp only [c]; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  exact ⟨by rw [hp_gen 0, hr0]; ring, by rw [hp_gen 1, hr1]; ring⟩

private lemma diag24_residual_check (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ A.toEuclideanLin y
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    SatisfiesResidualCheck F A.toEuclideanLin (1 / 3 : ℝ) y (linNlTgcrX F A y 2 1 - y) := by
  intro A F y
  rw [satisfiesResidualCheck_iff]
  obtain ⟨hp0, hp1⟩ := linNlTgcr_diag24_sub u v hu hv
  set p := linNlTgcrX F A y 2 1 - y
  set D : ℝ := 2 * u ^ 2 + 32 * v ^ 2
  have hD : 0 < D := by positivity
  set c : ℝ := (u ^ 2 + 8 * v ^ 2) / D
  have hy0 : y.ofLp 0 = u := rfl; have hy1 : y.ofLp 1 = v := rfl
  refine nonneg_le_of_sq_le (by positivity) ?_
  rw [mul_pow, diag24_norm_sq, diag24_norm_sq]
  change (A.toEuclideanLin p + A.toEuclideanLin y).ofLp 0 ^ 2 +
      (A.toEuclideanLin p + A.toEuclideanLin y).ofLp 1 ^ 2 ≤
    (1 / 3 : ℝ) ^ 2 * ((A.toEuclideanLin y).ofLp 0 ^ 2 + (A.toEuclideanLin y).ofLp 1 ^ 2)
  dsimp only [A]
  simp only [WithLp.ofLp_add, Pi.add_apply, diag24_apply0, diag24_apply1, hp0, hp1, hy0, hy1]
  have hsimp : (2 * (-2 * c * u) + 2 * u) ^ 2 + (4 * (-4 * c * v) + 4 * v) ^ 2 =
      16 * u ^ 2 * v ^ 2 / (u ^ 2 + 16 * v ^ 2) := by
    dsimp only [c]; field_simp [hD.ne', (by positivity : (u ^ 2 + 16 * v ^ 2 : ℝ) ≠ 0)]; ring
  rw [hsimp, div_le_iff₀ (by positivity)]
  linarith [show (0 : ℝ) ≤ (4 / 9) * (u ^ 2 - 8 * v ^ 2) ^ 2 by positivity,
    show (1 / 3 : ℝ) ^ 2 * ((2 * u) ^ 2 + (4 * v) ^ 2) * (u ^ 2 + 16 * v ^ 2) -
      16 * u ^ 2 * v ^ 2 = (4 / 9 : ℝ) * (u ^ 2 - 8 * v ^ 2) ^ 2 by ring]

private lemma diag24_backtracking_step (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (huv : 9 * v ^ 2 ≤ u ^ 2) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ A.toEuclideanLin y
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let yNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ) * u, (1 / 5 : ℝ) * v]
    ∃ β_n,
      IsBacktrackingStep (meritPhi F) (Aᵀ.toEuclideanLin (F y)) y
        (linNlTgcrX F A y 2 1 - y) (1 / 4) 1 (1 / 16) (1 / 8) β_n ∧
      yNext = y + β_n • (linNlTgcrX F A y 2 1 - y) := by
  intro A F y yNext
  obtain ⟨hp0, hp1⟩ := linNlTgcr_diag24_sub u v hu hv
  set p := linNlTgcrX F A y 2 1 - y
  set D : ℝ := 2 * u ^ 2 + 32 * v ^ 2
  have hD : 0 < D := by positivity
  set c : ℝ := (u ^ 2 + 8 * v ^ 2) / D
  have hc_pos : 0 < c := by positivity
  have hc_gt : 1 / 4 < c := by
    dsimp only [c, D]; rw [lt_div_iff₀ (by positivity)]; linarith [sq_pos_of_pos hu]
  have hAT : Aᵀ = A := (Matrix.isSymm_diagonal _).eq
  set g : EuclideanSpace ℝ (Fin 2) := Aᵀ.toEuclideanLin (F y)
  have hy0 : y.ofLp 0 = u := rfl; have hy1 : y.ofLp 1 = v := rfl
  have hg0 : g.ofLp 0 = 4 * u := by
    change (Aᵀ.toEuclideanLin (A.toEuclideanLin y)).ofLp 0 = _
    rw [hAT, diag24_apply0, diag24_apply0, hy0]; ring
  have hg1 : g.ofLp 1 = 16 * v := by
    change (Aᵀ.toEuclideanLin (A.toEuclideanLin y)).ofLp 1 = _
    rw [hAT, diag24_apply1, diag24_apply1, hy1]; ring
  have hgp : ⟪g, p⟫_ℝ = -8 * c * (u ^ 2 + 8 * v ^ 2) := by
    rw [diag24_inner, hg0, hg1, hp0, hp1]; ring
  have hp2 : ‖p‖ ^ 2 = 4 * c ^ 2 * (u ^ 2 + 4 * v ^ 2) := by
    rw [diag24_norm_sq, hp0, hp1]; ring
  let β_n : ℝ := 1 / (5 * c)
  let β0 : ℝ := lineSearchInitStep g p 1
  let βSeq : ℕ → ℝ := fun t ↦ if t = 0 then β0 else β_n
  have hβ0_eq : β0 = (u ^ 2 + 16 * v ^ 2) * (4 / (u ^ 2 + 4 * v ^ 2)) := by
    change lineSearchInitStep g p 1 = _
    rw [lineSearchInitStep_def, one_mul, hgp, hp2,
      abs_of_neg (by linarith [show 0 < 8 * c * (u ^ 2 + 8 * v ^ 2) by positivity])]
    have hdiv : -(-8 * c * (u ^ 2 + 8 * v ^ 2)) / (4 * c ^ 2 * (u ^ 2 + 4 * v ^ 2)) =
        (u ^ 2 + 16 * v ^ 2) * (4 / (u ^ 2 + 4 * v ^ 2)) := by
      dsimp only [c, D]; field_simp [hc_pos.ne']; ring
    rw [hdiv, max_eq_right
      (by rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith [sq_pos_of_pos hu,
        sq_pos_of_pos hv])]
  have hβ_eq : β_n = (u ^ 2 + 16 * v ^ 2) * (2 / (5 * (u ^ 2 + 8 * v ^ 2))) := by
    dsimp only [β_n, c, D]; field_simp; ring
  have harm_diff : ∀ β : ℝ,
      meritPhi F (y + β • p) - (meritPhi F y + (1 / 4 : ℝ) * β * ⟪g, p⟫_ℝ) =
        8 * c ^ 2 * (u ^ 2 + 16 * v ^ 2) * β * (β - 3 / 2) := fun β ↦ by
    rw [meritPhi_def, meritPhi_def, diag24_norm_sq, diag24_norm_sq, hgp]
    change (1 / 2 : ℝ) * ((A.toEuclideanLin (y + β • p)).ofLp 0 ^ 2 +
        (A.toEuclideanLin (y + β • p)).ofLp 1 ^ 2) -
      ((1 / 2 : ℝ) * ((A.toEuclideanLin y).ofLp 0 ^ 2 + (A.toEuclideanLin y).ofLp 1 ^ 2) +
        (1 / 4 : ℝ) * β * (-8 * c * (u ^ 2 + 8 * v ^ 2))) = _
    dsimp only [A]
    simp only [diag24_apply0, diag24_apply1, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hy0, hy1, hp0, hp1]
    dsimp only [c]; field_simp [hD.ne']; ring
  have hfail : meritPhi F (y + β0 • p) > meritPhi F y + (1 / 4 : ℝ) * β0 * ⟪g, p⟫_ℝ := by
    have hβ0_gt : (3 / 2 : ℝ) < β0 := by
      rw [hβ0_eq, mul_div_assoc', lt_div_iff₀ (by positivity)]
      linarith [sq_pos_of_pos hu, sq_pos_of_pos hv]
    have hpos : 0 < 8 * c ^ 2 * (u ^ 2 + 16 * v ^ 2) * β0 * (β0 - 3 / 2) := by positivity
    linarith [harm_diff β0]
  have hshrink1 : (1 / 16 : ℝ) * β0 ≤ β_n := by
    rw [hβ0_eq, hβ_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [huv, sq_nonneg v]) (by positivity)
  have hshrink2 : β_n ≤ (1 / 8 : ℝ) * β0 := by
    rw [hβ0_eq, hβ_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [sq_nonneg u, sq_nonneg v]) (by positivity)
  have hsucc : meritPhi F (y + β_n • p) ≤ meritPhi F y + (1 / 4 : ℝ) * β_n * ⟪g, p⟫_ℝ := by
    have hβ_pos : 0 < β_n := by positivity
    have hβ_lt : β_n < 3 / 2 := by
      dsimp only [β_n]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hle0 : 8 * c ^ 2 * (u ^ 2 + 16 * v ^ 2) * β_n * (β_n - 3 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith [harm_diff β_n]
  refine ⟨β_n, ⟨1, βSeq, rfl, rfl, fun t ht ↦ ?_, hsucc⟩, ?_⟩
  · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    exact ⟨hfail, hshrink1, hshrink2⟩
  · apply WithLp.ofLp_injective 2; ext i
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, yNext, y, Matrix.cons_val_zero, hp0, β_n]
      field_simp [hc_pos.ne']; ring
    · simp only [Fin.mk_one, Fin.isValue, yNext, y, Matrix.cons_val_one, hp1, β_n]
      change (1 / 5 : ℝ) * v = v + 1 / (5 * c) * (-4 * c * v)
      field_simp [hc_pos.ne']; ring

/-- Intended-domain non-vacuity witness for `global_convergence_linearized_nlTgcr` on
`EuclideanSpace ℝ (Fin 2)` with `F 0 = 0`, non-root iterates `F (x n) ≠ 0`, `m = 2`, `k n = 1`,
`ηSeq n = 1 / 3`, and active 1-step Armijo backtracking at every step `n`. -/
theorem exists_global_convergence_linearized_nlTgcr_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (k : ℕ → ℕ) (ηSeq : ℕ → ℝ),
      F 0 = 0 ∧ (∀ n, F (x n) ≠ 0) ∧ (∀ n, k n = 1) ∧ ContDiff ℝ 1 (meritPhi F) ∧
      (∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n)) ∧
      (∀ n, ηSeq n ≤ (1 / 3 : ℝ)) ∧
      (∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n)
        (linNlTgcrX F (J n) (x n) 2 (k n) - x n)) ∧
      (∀ n, IsUnit (J n)) ∧ (∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ n, F (x n) ≠ 0 ∧ ∃ β_n,
        IsBacktrackingStep (meritPhi F) ((J n)ᵀ.toEuclideanLin (F (x n))) (x n)
          (linNlTgcrX F (J n) (x n) 2 (k n) - x n) (1 / 4) 1 (1 / 16) (1 / 8) β_n ∧
        x (n + 1) = x n + β_n • (linNlTgcrX F (J n) (x n) 2 (k n) - x n)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ A.toEuclideanLin y
  let J : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
  let u : ℕ → ℝ := fun n ↦ (3 / 5 : ℝ) ^ (n + 1)
  let v : ℕ → ℝ := fun n ↦ (1 / 5 : ℝ) ^ (n + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![u n, v n]
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by positivity
  have hv_pos : ∀ n, 0 < v n := fun n ↦ by positivity
  have huv_rel : ∀ n, 9 * v n ^ 2 ≤ u n ^ 2 := fun n ↦ by
    have hpow : (3 : ℝ) ≤ 3 ^ (n + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
    have hmul : 3 * v n ≤ u n := by
      rw [show u n = (3 : ℝ) ^ (n + 1) * v n from by dsimp only [u, v]; rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right hpow (hv_pos n).le
    calc 9 * v n ^ 2 = (3 * v n) ^ 2 := by ring
      _ ≤ u n ^ 2 := pow_le_pow_left₀ (by positivity [hv_pos n]) hmul 2
  have hF_ne : ∀ n, F (x n) ≠ 0 := fun n h0 ↦ by
    have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
    have hpos : (0 : ℝ) < (F (x n)).ofLp 0 := by
      change (A.toEuclideanLin (x n)).ofLp 0 > 0
      rw [diag24_apply0]; exact mul_pos two_pos (hu_pos n)
    simp at h00; linarith
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hFT : F = T := by ext w i; simp [F, T, Matrix.toEuclideanCLM_apply]
  have hPhi : ContDiff ℝ 1 (meritPhi F) := by rw [hFT]; exact contDiff_meritPhi T.contDiff
  have hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n) :=
    fun n ↦ by change HasFDerivAt F T (x n); rw [hFT]; exact T.hasFDerivAt
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]; norm_num
  have hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ (1 / 2 : ℝ) := fun _ ↦ by
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 4]
    have hAB : A * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hA_inv : A⁻¹ = B := by
      rw [← one_mul B, ← Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA_unit),
        Matrix.mul_assoc, hAB, mul_one]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ (1 / 2 : ℝ)
    rw [hA_inv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦
      nonneg_le_of_sq_le (by positivity) ?_
    rw [mul_pow, diag24_norm_sq, diag24_norm_sq]
    have hB0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) B w).ofLp 0 = (1 / 2 : ℝ) * w.ofLp 0 := by
      change (B *ᵥ w.ofLp) 0 = _; simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) B w).ofLp 1 = (1 / 4 : ℝ) * w.ofLp 1 := by
      change (B *ᵥ w.ofLp) 1 = _; simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hB0, hB1]; linarith [sq_nonneg (w.ofLp 1)]
  refine ⟨F, J, x, fun _ ↦ 1, fun _ ↦ 1 / 3, map_zero _, hF_ne, fun _ ↦ rfl, hPhi, hDeriv,
    fun _ ↦ le_rfl, fun n ↦ diag24_residual_check (u n) (v n) (hu_pos n) (hv_pos n),
    fun _ ↦ hA_unit, hinv, fun n ↦ ⟨hF_ne n, ?_⟩⟩
  have hx_succ : x (n + 1) = WithLp.toLp 2 ![(3 / 5 : ℝ) * u n, (1 / 5 : ℝ) * v n] :=
    WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp [x, u, v, pow_succ] <;> ring
  rw [hx_succ]
  exact diag24_backtracking_step (u n) (v n) (hu_pos n) (hv_pos n) (huv_rel n)

/-- Counterexample showing that undamped exact-Newton steps without line search or uniform
inverse-Jacobian boundedness can diverge: on `EuclideanSpace ℝ (Fin 1)`, the smooth `1`-Lipschitz
map `F(x) = x₀ / √(1 + x₀²)` has `F 0 = 0`, `C^2` merit function, and nonsingular Jacobian with
`‖J(x)‖ ≤ 1`, yet undamped exact-Newton iterates (`η_n = 0`) from `x₀ = 2 e₀` satisfy
`x_{n+1} = -x_n³` and `φ(x_n) ≥ 2 / 5`, refuting `meritPhi F (x n) → 0`. -/
theorem inexact_newton_undamped_diverges_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (x p : ℕ → EuclideanSpace ℝ (Fin 1)),
      F 0 = 0 ∧ ContDiff ℝ 2 (meritPhi F) ∧ LipschitzWith 1 F ∧
      (∀ y, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)) y) ∧
      (∀ y, IsUnit (J y) ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)‖ ≤ 1) ∧
      (∀ n, SatisfiesResidualCheck F (J (x n)).toEuclideanLin 0 (x n) (p n)) ∧
      (∀ n, p n = nlTgcrX F J (x n) 1 1 - x n) ∧
      (∀ n, x (n + 1) = x n + p n) ∧
      (∀ n, (2 : ℝ) / 5 ≤ meritPhi F (x n)) ∧
      ¬ Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
  let f1 : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  let df1 : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ f1 (y.ofLp 0)
  let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y ↦ Matrix.diagonal fun _ : Fin 1 ↦ df1 (y.ofLp 0)
  let s : ℕ → ℝ := Nat.rec (2 : ℝ) (fun _ prev ↦ -(prev ^ 3))
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s n
  let p : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ -(s n * (1 + (s n) ^ 2))
  have h1pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2) := fun t ↦ Real.sqrt_pos.mpr (h1pos t)
  have hderiv_f1 : ∀ t : ℝ, HasDerivAt f1 (df1 t) t := fun t ↦ by
    have hsq := (by simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t).sqrt (h1pos t).ne'
    refine ((hasDerivAt_id t).div hsq (hsqrt_pos t).ne').congr_deriv ?_
    have hpow : (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (1 + t ^ 2) * (1 + t ^ 2))⁻¹ := by
      rw [Real.rpow_neg (h1pos t).le, Real.sqrt_eq_rpow]
      congr 1; rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (h1pos t), Real.rpow_one]
    dsimp only [df1]; rw [hpow, id_eq]
    field_simp [(hsqrt_pos t).ne', (h1pos t).ne']; nlinarith [Real.sq_sqrt (h1pos t).le]
  have hdf1_pos : ∀ t : ℝ, 0 < df1 t := fun t ↦ Real.rpow_pos_of_pos (h1pos t) _
  have hdf1_le1 : ∀ t : ℝ, df1 t ≤ 1 := fun t ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
  have hnorm_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v.ofLp 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hF0 : F 0 = 0 := WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [F, f1])
  have hphi_eq : meritPhi F = fun y ↦ (1 / 2 : ℝ) * ((y.ofLp 0) ^ 2 / (1 + (y.ofLp 0) ^ 2)) := by
    ext y; rw [meritPhi_def, hnorm_fin1]
    simp only [F, f1, sq_abs, div_pow, Real.sq_sqrt (h1pos (y.ofLp 0)).le]
  have hcoord_smooth : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hphi_c2 : ContDiff ℝ 2 (meritPhi F) := by
    rw [hphi_eq]; exact contDiff_const.mul ((hcoord_smooth.pow 2).div
      (contDiff_const.add (hcoord_smooth.pow 2)) fun y ↦ (h1pos (y.ofLp 0)).ne')
  have hF_lip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hnorm_fin1, hnorm_fin1]
    have hf1_lip : LipschitzWith 1 f1 :=
      lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv_f1 t).differentiableAt) fun t ↦ by
        rw [(hderiv_f1 t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
          Real.norm_of_nonneg (hdf1_pos t).le, NNReal.coe_one]; exact hdf1_le1 t
    simpa [F, Real.dist_eq] using hf1_lip.dist_le_mul (y.ofLp 0) (z.ofLp 0)
  have hF_fderiv : ∀ y, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)) y := fun y ↦ by
    let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let u0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    have hcomp := ((hderiv_f1 (e0 y)).comp_hasFDerivAt y e0.hasFDerivAt).smul_const u0
    have hFeq : F = fun z ↦ f1 (e0 z) • u0 := by ext z i; fin_cases i; simp [F, e0, u0]
    rw [hFeq]; refine hcomp.congr_fderiv ?_
    ext v i; fin_cases i; simp [J, e0, u0, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hJ_props : ∀ y, IsUnit (J y) ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)‖ ≤ 1 := fun y ↦ by
    refine ⟨by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]; simp [(hdf1_pos _).ne'],
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_⟩
    rw [one_mul, hnorm_fin1, hnorm_fin1]
    have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y) v).ofLp 0 = df1 (y.ofLp 0) * v.ofLp 0 := by
      simp [J, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    rw [happly, abs_mul, abs_of_nonneg (hdf1_pos (y.ofLp 0)).le]
    exact mul_le_of_le_one_left (abs_nonneg _) (hdf1_le1 (y.ofLp 0))
  have hres : ∀ n, SatisfiesResidualCheck F (J (x n)).toEuclideanLin 0 (x n) (p n) := fun n ↦ by
    rw [satisfiesResidualCheck_iff, zero_mul, norm_le_zero_iff]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hpow : (1 + s n ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + s n ^ 2) = (Real.sqrt (1 + s n ^ 2))⁻¹ := by
      rw [Real.rpow_neg (h1pos (s n)).le, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (h1pos (s n)), Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos (h1pos (s n)) _).ne', (h1pos (s n)).ne']
    have hmul : (1 + s n ^ 2) ^ (-(3 / 2 : ℝ)) * -(s n * (1 + s n ^ 2)) =
        -(s n / Real.sqrt (1 + s n ^ 2)) := by
      rw [show (1 + s n ^ 2) ^ (-(3 / 2 : ℝ)) * -(s n * (1 + s n ^ 2)) =
        -(s n * ((1 + s n ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + s n ^ 2))) by ring, hpow, div_eq_mul_inv]
    have hlhs : ((Matrix.toEuclideanLin (J (x n))) (p n) + F (x n)).ofLp 0 =
        df1 (s n) * -(s n * (1 + s n ^ 2)) + f1 (s n) := by simp [J, x, p, F, Matrix.toLpLin_apply]
    change ((Matrix.toEuclideanLin (J (x n))) (p n) + F (x n)).ofLp 0 = 0
    rw [hlhs]; dsimp only [df1, f1]; linarith
  have hs_ge2 : ∀ n, 2 ≤ |s n| := fun n ↦ by
    induction n with
    | zero => norm_num [s]
    | succ n ih => change 2 ≤ |-(s n ^ 3)|; rw [abs_neg, abs_pow]; nlinarith [sq_nonneg |s n|]
  have hp_nl : ∀ n, p n = nlTgcrX F J (x n) 1 1 - x n := fun n ↦ by
    set c := df1 (s n); set g := f1 (s n)
    have hc_pos : 0 < c := hdf1_pos (s n)
    have hs_ne : s n ≠ 0 := fun h0 ↦ by
      have hge := hs_ge2 n; rw [h0, abs_zero] at hge; norm_num at hge
    have hg_ne : g ≠ 0 := div_ne_zero hs_ne (hsqrt_pos (s n)).ne'
    let r₀ := -F (x n); let vInit := (J (x n)).toEuclideanLin r₀
    let p₀ := ‖vInit‖⁻¹ • r₀; let v₀ := ‖vInit‖⁻¹ • vInit
    let PMat : Matrix (Fin 1) (Fin 1) ℝ :=
      nlTgcrWindowMat (fun k ↦ if k = 0 then p₀ else 0) 1 0
    let VMat : Matrix (Fin 1) (Fin 1) ℝ :=
      nlTgcrWindowMat (fun k ↦ if k = 0 then v₀ else 0) 1 0
    have hPV : (PMat.toEuclideanLin (VMatᵀ.toEuclideanLin r₀)).ofLp 0 =
        p₀.ofLp 0 * (v₀.ofLp 0 * r₀.ofLp 0) := by
      change (PMat *ᵥ (VMatᵀ *ᵥ r₀.ofLp)) 0 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; rfl
    have hr0 : r₀.ofLp 0 = -g := rfl
    have hv0 : vInit.ofLp 0 = -(g * c) := by
      simp [vInit, r₀, J, x, F, g, c, Matrix.toLpLin_apply]; ring
    have hvnorm2 : ‖vInit‖ ^ 2 = (g * c) ^ 2 := by rw [hnorm_fin1, hv0, sq_abs]; ring
    have hc_inv : c⁻¹ = Real.sqrt (1 + s n ^ 2) * (1 + s n ^ 2) := by
      dsimp only [c, df1]
      rw [Real.rpow_neg (h1pos (s n)).le, inv_inv, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (h1pos (s n)), Real.rpow_one]
    apply WithLp.ofLp_injective 2; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change (p n).ofLp 0 = (x n + PMat.toEuclideanLin (VMatᵀ.toEuclideanLin r₀) - x n).ofLp 0
    rw [add_sub_cancel_left (x n) _, hPV]
    simp only [p₀, v₀, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hr0, hv0]
    rw [show ‖vInit‖⁻¹ * -g * (‖vInit‖⁻¹ * -(g * c) * -g) =
        -(g ^ 3 * c / ‖vInit‖ ^ 2) by ring, hvnorm2,
      show -(g ^ 3 * c / (g * c) ^ 2) = -(g / c) by field_simp [hg_ne, hc_pos.ne'],
      div_eq_mul_inv, hc_inv]
    change -(s n * (1 + s n ^ 2)) = -(f1 (s n) * (Real.sqrt (1 + s n ^ 2) * (1 + s n ^ 2)))
    dsimp only [f1]; field_simp [(hsqrt_pos (s n)).ne']
  have hupd : ∀ n, x (n + 1) = x n + p n := fun n ↦ WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i; change s (n + 1) = s n + -(s n * (1 + s n ^ 2)); simp only [s]; ring
  have hphi_ge : ∀ n, (2 : ℝ) / 5 ≤ meritPhi F (x n) := fun n ↦ by
    rw [hphi_eq]; dsimp only; change (2 : ℝ) / 5 ≤ 1 / 2 * (s n ^ 2 / (1 + s n ^ 2))
    have hs2 : (4 : ℝ) ≤ (s n) ^ 2 := by nlinarith [hs_ge2 n, sq_abs (s n)]
    rw [show (2 : ℝ) / 5 ≤ 1 / 2 * (s n ^ 2 / (1 + s n ^ 2)) ↔
      (4 : ℝ) / 5 ≤ s n ^ 2 / (1 + s n ^ 2) by constructor <;> intro h <;> linarith,
      le_div_iff₀ (h1pos (s n))]
    linarith
  exact ⟨F, J, x, p, hF0, hphi_c2, hF_lip, hF_fderiv, hJ_props, hres, hp_nl, hupd, hphi_ge,
    fun hlim ↦ by have h := ge_of_tendsto' hlim hphi_ge; norm_num at h⟩

/-- Counterexample showing that even when Armijo backtracking line search (`IsBacktrackingStep`),
`TauCeti.HasLipschitzGrad` on `meritPhi F`, and `linNlTgcrX` inner directions are active at every
step (as in `supplement.tex` Theorems B.7 and B.8), bounding `‖J(x_n)‖ ≤ 1` rather than
`‖J(x_n)⁻¹‖ ≤ M` fails to force `meritPhi F (x n) → 0`: on `EuclideanSpace ℝ (Fin 1)`, the smooth
`1`-Lipschitz map `F(y) = 3 + y₀ / √(1 + y₀²)` satisfies `ContDiff ℝ 2 (meritPhi F)`,
`TauCeti.HasLipschitzGrad 13 (meritPhi F) (fun y ↦ (J y)ᵀ.toEuclideanLin (F y))`, symmetric
nonsingular `J(y)` with `‖J(y)‖ ≤ 1`, and `SatisfiesResidualCheck` with `η = 0 < 1` for
`p n = linNlTgcrX F (J (x n)) (x n) 1 1 - x n`, yet `meritPhi F (x n) ≥ 2` for all `n`. -/
theorem inexact_newton_linesearch_singular_limit_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (βSeq : ℕ → ℝ),
      ContDiff ℝ 2 (meritPhi F) ∧ LipschitzWith 1 F ∧
      TauCeti.HasLipschitzGrad 13 (meritPhi F) (fun y ↦ (J y)ᵀ.toEuclideanLin (F y)) ∧
      (∀ y, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)) y) ∧
      (∀ y, (J y).IsSymm ∧ IsUnit (J y) ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)‖ ≤ 1) ∧
      (∀ n, SatisfiesResidualCheck F (J (x n)).toEuclideanLin 0 (x n)
        (linNlTgcrX F (J (x n)) (x n) 1 1 - x n)) ∧
      (∀ n, F (x n) ≠ 0 ∧
        IsBacktrackingStep (meritPhi F) ((J (x n))ᵀ.toEuclideanLin (F (x n))) (x n)
          (linNlTgcrX F (J (x n)) (x n) 1 1 - x n) (1 / 4) 1 (1 / 2) (3 / 4) (βSeq n) ∧
        x (n + 1) = x n + βSeq n • (linNlTgcrX F (J (x n)) (x n) 1 1 - x n)) ∧
      (∀ n, (2 : ℝ) ≤ meritPhi F (x n)) ∧
      ¬ Tendsto (fun n ↦ meritPhi F (x n)) atTop (𝓝 0) := by
  classical
  let g1 : ℝ → ℝ := fun t ↦ 3 + t / Real.sqrt (1 + t ^ 2)
  let df1 : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ g1 (y.ofLp 0)
  let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y ↦ Matrix.diagonal fun _ : Fin 1 ↦ df1 (y.ofLp 0)
  have h1pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hsqrt_ge1 : ∀ t : ℝ, 1 ≤ Real.sqrt (1 + t ^ 2) := fun t ↦ by
    rw [Real.le_sqrt zero_le_one (h1pos t).le]; nlinarith [sq_nonneg t]
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2) := fun t ↦ zero_lt_one.trans_le (hsqrt_ge1 t)
  have habs_le_sqrt : ∀ t : ℝ, |t| ≤ Real.sqrt (1 + t ^ 2) := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hfrac_abs : ∀ t : ℝ, |t / Real.sqrt (1 + t ^ 2)| ≤ 1 := fun t ↦ by
    rw [abs_div, abs_of_pos (hsqrt_pos t), div_le_one (hsqrt_pos t)]; exact habs_le_sqrt t
  have hg1_bounds : ∀ t : ℝ, 2 ≤ g1 t ∧ g1 t ≤ 4 := fun t ↦ by
    have h := abs_le.mp (hfrac_abs t); dsimp only [g1]; constructor <;> linarith
  have hdf1_eq : ∀ t : ℝ, df1 t = (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ := fun t ↦ by
    dsimp only [df1]
    rw [Real.rpow_neg (h1pos t).le, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3]
    congr 1; rw [← Real.rpow_mul (h1pos t).le]; norm_num
  have hderiv_g1 : ∀ t : ℝ, HasDerivAt g1 (df1 t) t := fun t ↦ by
    have hsq := (by simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t).sqrt (h1pos t).ne'
    refine (((hasDerivAt_id t).div hsq (hsqrt_pos t).ne').const_add 3).congr_deriv ?_
    rw [hdf1_eq t, id_eq]; field_simp [(hsqrt_pos t).ne', (h1pos t).ne']
    nlinarith [Real.sq_sqrt (h1pos t).le]
  have hdf1_pos : ∀ t : ℝ, 0 < df1 t := fun t ↦ Real.rpow_pos_of_pos (h1pos t) _
  have hdf1_le1 : ∀ t : ℝ, df1 t ≤ 1 := fun t ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
  have hnorm_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v.ofLp 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hphi_eq : meritPhi F = fun y ↦ (1 / 2 : ℝ) * (g1 (y.ofLp 0)) ^ 2 := by
    ext y; rw [meritPhi_def, hnorm_fin1]; simp [F, sq_abs]
  have hcoord_smooth : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hphi_c2 : ContDiff ℝ 2 (meritPhi F) := by
    have hg1_c2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ g1 (y.ofLp 0)) :=
      contDiff_const.add (hcoord_smooth.div
        ((contDiff_const.add (hcoord_smooth.pow 2)).sqrt fun y ↦ (h1pos (y.ofLp 0)).ne')
        fun y ↦ (hsqrt_pos (y.ofLp 0)).ne')
    rw [hphi_eq]; exact contDiff_const.mul (hg1_c2.pow 2)
  have hg1_lip : ∀ t s : ℝ, |g1 t - g1 s| ≤ |t - s| := by
    have hlip : LipschitzWith 1 g1 :=
      lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv_g1 t).differentiableAt) fun t ↦ by
        rw [(hderiv_g1 t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
          Real.norm_of_nonneg (hdf1_pos t).le, NNReal.coe_one]; exact hdf1_le1 t
    intro t s; simpa [Real.dist_eq] using hlip.dist_le_mul t s
  have hF_lip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hnorm_fin1, hnorm_fin1]
    simpa [F] using hg1_lip (y.ofLp 0) (z.ofLp 0)
  have hF_fderiv : ∀ y, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)) y := fun y ↦ by
    let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let u0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    have hcomp := ((hderiv_g1 (e0 y)).comp_hasFDerivAt y e0.hasFDerivAt).smul_const u0
    have hFeq : F = fun z ↦ g1 (e0 z) • u0 := by ext z i; fin_cases i; simp [F, e0, u0]
    rw [hFeq]; refine hcomp.congr_fderiv ?_
    ext v i; fin_cases i; simp [J, e0, u0, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hdf1_lip : ∀ t s : ℝ, |df1 t - df1 s| ≤ 3 * |t - s| := fun t s ↦ by
    set a := Real.sqrt (1 + t ^ 2)
    set b := Real.sqrt (1 + s ^ 2)
    have ha1 : 1 ≤ a := hsqrt_ge1 t
    have hb1 : 1 ≤ b := hsqrt_ge1 s
    have ha_pos : 0 < a := zero_lt_one.trans_le ha1
    have hb_pos : 0 < b := zero_lt_one.trans_le hb1
    have hab_diff : |b - a| * (a + b) ≤ |t - s| * (a + b) := by
      have hsq : (b - a) * (a + b) = (s + t) * (s - t) := by
        nlinarith [Real.sq_sqrt (h1pos t).le, Real.sq_sqrt (h1pos s).le]
      have h1 : |(b - a) * (a + b)| = |s + t| * |t - s| := by
        rw [hsq, abs_mul, abs_sub_comm]
      rw [abs_mul, abs_of_pos (show 0 < a + b by linarith)] at h1
      have hst : |s + t| ≤ a + b :=
        (abs_add_le s t).trans (by linarith [habs_le_sqrt t, habs_le_sqrt s])
      rw [h1, mul_comm |t - s|]
      exact mul_le_mul_of_nonneg_right hst (abs_nonneg _)
    have hba_le : |b - a| ≤ |t - s| := le_of_mul_le_mul_right hab_diff (by linarith)
    rw [hdf1_eq t, hdf1_eq s]
    have hdiv : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| = |b - a| * (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) := by
      have hsub : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hsub, abs_div, abs_mul, abs_of_pos (show 0 < a ^ 2 + a * b + b ^ 2 by positivity),
        abs_of_pos (show 0 < a ^ 3 * b ^ 3 by positivity)]
    rw [hdiv, div_le_iff₀ (by positivity)]
    have hpoly : a ^ 2 + a * b + b ^ 2 ≤ 3 * (a ^ 3 * b ^ 3) := by
      have ha3 : a ^ 2 ≤ a ^ 3 * b ^ 3 := by
        nlinarith [pow_le_pow_right₀ ha1 (by decide : 2 ≤ 3), one_le_pow₀ hb1 (n := 3)]
      have hb3 : b ^ 2 ≤ a ^ 3 * b ^ 3 := by
        nlinarith [pow_le_pow_right₀ hb1 (by decide : 2 ≤ 3), one_le_pow₀ ha1 (n := 3)]
      have hab3 : a * b ≤ a ^ 3 * b ^ 3 := by
        have ha_le : a ≤ a ^ 3 := by nlinarith [sq_nonneg (a - 1)]
        have hb_le : b ≤ b ^ 3 := by nlinarith [sq_nonneg (b - 1)]
        nlinarith
      linarith
    nlinarith [abs_nonneg (b - a)]
  have hPhi_lipGrad :
      TauCeti.HasLipschitzGrad 13 (meritPhi F) (fun y ↦ (J y)ᵀ.toEuclideanLin (F y)) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun y ↦ hasFDerivAt_meritPhi_matrix (hF_fderiv y), fun y z ↦ ?_⟩
    rw [hnorm_fin1, hnorm_fin1]
    have hgrad_coord : ∀ w, (((J w)ᵀ.toEuclideanLin (F w)).ofLp 0) =
        g1 (w.ofLp 0) * df1 (w.ofLp 0) := fun w ↦ by
      simp [J, F, Matrix.toLpLin_apply]; ring
    rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, hgrad_coord y, hgrad_coord z]
    set ty := y.ofLp 0; set tz := z.ofLp 0
    have hsplit : g1 ty * df1 ty - g1 tz * df1 tz =
        (g1 ty - g1 tz) * df1 ty + g1 tz * (df1 ty - df1 tz) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hdf1_pos ty),
      abs_of_pos (show 0 < g1 tz by linarith [(hg1_bounds tz).1])]
    nlinarith [hg1_lip ty tz, hdf1_lip ty tz, hdf1_le1 ty, (hdf1_pos ty).le, (hg1_bounds tz).1,
      (hg1_bounds tz).2, abs_nonneg (g1 ty - g1 tz), abs_nonneg (df1 ty - df1 tz),
      abs_nonneg (ty - tz)]
  have hJ_props : ∀ y, (J y).IsSymm ∧ IsUnit (J y) ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)‖ ≤ 1 :=
    fun y ↦ ⟨Matrix.isSymm_diagonal _, by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]; simp [(hdf1_pos _).ne'],
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul, hnorm_fin1, hnorm_fin1]
        have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y) v).ofLp 0 =
            df1 (y.ofLp 0) * v.ofLp 0 := by
          simp [J, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
        rw [happly, abs_mul, abs_of_pos (hdf1_pos (y.ofLp 0))]
        exact mul_le_of_le_one_left (abs_nonneg _) (hdf1_le1 (y.ofLp 0))⟩
  have hp_coord : ∀ y, (linNlTgcrX F (J y) y 1 1 - y).ofLp 0 = -(g1 (y.ofLp 0) / df1 (y.ofLp 0)) :=
    fun y ↦ by
      set c := df1 (y.ofLp 0)
      set g := g1 (y.ofLp 0)
      have hc_pos : 0 < c := hdf1_pos (y.ofLp 0)
      have hg_pos : 0 < g := by linarith [(hg1_bounds (y.ofLp 0)).1]
      have h0 : ((J y).toEuclideanLin (-F y)).ofLp 0 = -(g * c) := by
        simp [J, F, g, c, Matrix.toLpLin_apply]; ring
      have hnorm_vInit : ‖(J y).toEuclideanLin (-F y)‖ = g * c := by
        rw [hnorm_fin1, h0, abs_neg, abs_of_pos (by positivity)]
      have h11 (A : Matrix (Fin 1) (Fin 1) ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
          (A.toEuclideanLin v).ofLp 0 = A 0 0 * v.ofLp 0 := by
        change (A *ᵥ v.ofLp) 0 = A 0 0 * v.ofLp 0; simp [Matrix.mulVec, dotProduct]
      let p₀ : EuclideanSpace ℝ (Fin 1) := (g * c)⁻¹ • (-F y)
      let v₀ : EuclideanSpace ℝ (Fin 1) := (g * c)⁻¹ • (J y).toEuclideanLin (-F y)
      let PMat : Matrix (Fin 1) (Fin 1) ℝ := nlTgcrWindowMat (fun k ↦ if k = 0 then p₀ else 0) 1 0
      let VMat : Matrix (Fin 1) (Fin 1) ℝ := nlTgcrWindowMat (fun k ↦ if k = 0 then v₀ else 0) 1 0
      have hP00 : PMat 0 0 = p₀.ofLp 0 := by
        have hcol := nlTgcrWindowMat_apply (fun k ↦ if k = 0 then p₀ else 0) 1 0 0
          ⟨0, by rw [nlTgcrWinLen_def]; decide⟩
        rw [nlTgcrWinStart_def] at hcol
        exact hcol
      have hV00 : VMatᵀ 0 0 = v₀.ofLp 0 := by
        have hcol := nlTgcrWindowMat_apply (fun k ↦ if k = 0 then v₀ else 0) 1 0 0
          ⟨0, by rw [nlTgcrWinLen_def]; decide⟩
        rw [nlTgcrWinStart_def] at hcol
        exact (Matrix.transpose_apply _ 0 0).trans hcol
      have hlin_eq : linNlTgcrX F (J y) y 1 1 =
          y + PMat.toEuclideanLin (VMatᵀ.toEuclideanLin (-F y)) := by
        change (linNlTgcrHistory F (J y) y 1 1).x = _
        exact congrArg (fun nrm : ℝ ↦ y +
          (nlTgcrWindowMat (fun k ↦ if k = 0 then nrm⁻¹ • (-F y) else 0) 1 0).toEuclideanLin
            ((nlTgcrWindowMat (fun k ↦ if k = 0 then nrm⁻¹ • (J y).toEuclideanLin (-F y) else 0)
              1 0)ᵀ.toEuclideanLin (-F y))) hnorm_vInit
      rw [WithLp.ofLp_sub, Pi.sub_apply, hlin_eq, WithLp.ofLp_add, Pi.add_apply,
        add_sub_cancel_left, h11, h11, hP00, hV00]
      have hFy : (-F y).ofLp 0 = -g := rfl
      rw [hFy, show p₀.ofLp 0 = (g * c)⁻¹ * (-g) from by
          dsimp only [p₀]; rw [WithLp.ofLp_smul, Pi.smul_apply, hFy, smul_eq_mul],
        show v₀.ofLp 0 = (g * c)⁻¹ * -(g * c) from by
          dsimp only [v₀]; rw [WithLp.ofLp_smul, Pi.smul_apply, h0, smul_eq_mul]]
      field_simp [hc_pos.ne', hg_pos.ne']
  have hres_all : ∀ y, SatisfiesResidualCheck F (J y).toEuclideanLin 0 y
      (linNlTgcrX F (J y) y 1 1 - y) := fun y ↦ by
    rw [satisfiesResidualCheck_iff, zero_mul, norm_le_zero_iff]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hc_ne : df1 (y.ofLp 0) ≠ 0 := (hdf1_pos (y.ofLp 0)).ne'
    have h1 : ((J y).toEuclideanLin (linNlTgcrX F (J y) y 1 1 - y)).ofLp 0 =
        df1 (y.ofLp 0) * (linNlTgcrX F (J y) y 1 1 - y).ofLp 0 := by
      simp [J, Matrix.toLpLin_apply]
    change ((J y).toEuclideanLin (linNlTgcrX F (J y) y 1 1 - y) + F y).ofLp 0 = 0
    rw [WithLp.ofLp_add, Pi.add_apply, h1, hp_coord y]
    change df1 (y.ofLp 0) * -(g1 (y.ofLp 0) / df1 (y.ofLp 0)) + g1 (y.ofLp 0) = 0
    field_simp [hc_ne]; ring
  have hF_ne : ∀ y, F y ≠ 0 := fun y h0 ↦ by
    have h := congrArg (fun v ↦ v.ofLp 0) h0
    change g1 (y.ofLp 0) = 0 at h; linarith [(hg1_bounds (y.ofLp 0)).1]
  have hbt_all : ∀ y, ∃ βOut > 0,
      IsBacktrackingStep (meritPhi F) ((J y)ᵀ.toEuclideanLin (F y)) y
        (linNlTgcrX F (J y) y 1 1 - y) (1 / 4) 1 (1 / 2) (3 / 4) βOut := fun y ↦
    exists_isBacktrackingStep_of_hasLipschitzGrad hPhi_lipGrad (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) <|
      (isDescentDirection_of_residualCheck (hres_all y) le_rfl (by norm_num : (0 : ℝ) < 1)
        (hF_ne y) (by
          rw [(hJ_props y).1.eq, EuclideanSpace.inner_eq_star_dotProduct,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp [J, Matrix.toLpLin_apply, dotProduct]; ring)).1
  let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec 0 fun _ cur ↦ cur + (hbt_all cur).choose • (linNlTgcrX F (J cur) cur 1 1 - cur)
  let βSeq : ℕ → ℝ := fun n ↦ (hbt_all (x n)).choose
  have hphi_ge : ∀ n, (2 : ℝ) ≤ meritPhi F (x n) := fun n ↦ by
    rw [hphi_eq]; dsimp only
    nlinarith [(hg1_bounds ((x n).ofLp 0)).1]
  refine ⟨F, J, x, βSeq, hphi_c2, hF_lip, hPhi_lipGrad, hF_fderiv, hJ_props,
    fun n ↦ hres_all (x n), fun n ↦ ⟨hF_ne (x n), (hbt_all (x n)).choose_spec.2, rfl⟩,
    hphi_ge, fun hlim ↦ ?_⟩
  have h := ge_of_tendsto' hlim hphi_ge; norm_num at h

end GlobalConvergenceEuclidean

/-! ### 4. Cluster-Point Convergence under Nonsingular Limit Jacobian (Eisenstat–Walker) -/

section ClusterPointLemma

variable {I : Type*} [Fintype I]

/-- Cluster-point convergence lemma for inexact-Newton sequences: if `F` is `C^1`, `F (x k) → 0`,
residuals are nonincreasing `‖F (x (k + 1))‖ ≤ ‖F (x k)‖`, each step satisfies
`‖F (x k) + (fderiv ℝ F (x k)) (x (k + 1) - x k)‖ ≤ η * ‖F (x k)‖` (`0 < η`, without requiring
`η < 1`), and `xStar` is a cluster point of `x` with invertible `fderiv ℝ F xStar`, then
`F xStar = 0` and `x k → xStar`. -/
theorem tendsto_of_mapClusterPt_isUnit_fderiv {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {x : ℕ → EuclideanSpace ℝ I} {xStar : EuclideanSpace ℝ I} {η : ℝ}
    (hF : ContDiff ℝ 1 F) (hF0 : Tendsto (fun k ↦ F (x k)) atTop (𝓝 0))
    (hη : 0 < η)
    (hmono : ∀ k, ‖F (x (k + 1))‖ ≤ ‖F (x k)‖)
    (hres : ∀ k, ‖F (x k) + fderiv ℝ F (x k) (x (k + 1) - x k)‖ ≤ η * ‖F (x k)‖)
    (hclust : MapClusterPt xStar atTop x)
    (hunit : ∃ e : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ I,
      (e : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = fderiv ℝ F xStar) :
    F xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcontF : Continuous F := hdiff.continuous
  have hcontJ : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF).2
  have hFxStar : F xStar = 0 := by
    have hcl : ClusterPt (F xStar) (𝓝 (0 : EuclideanSpace ℝ I)) :=
      (mapClusterPt_def.mp hclust).map hcontF.continuousAt hF0
    exact eq_of_nhds_neBot hcl
  refine ⟨hFxStar, ?_⟩
  rcases hunit with ⟨e, he⟩
  set Jstar : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I := fderiv ℝ F xStar
  let M : ℝ := ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)‖
  have hM_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hM_lb : ∀ v : EuclideanSpace ℝ I, ‖v‖ ≤ (M + 1) * ‖Jstar v‖ := by
    intro v
    have h1 : ‖v‖ = ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (Jstar v)‖ := by
      rw [← he]; simp
    calc
      ‖v‖ = ‖(e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (Jstar v)‖ := h1
      _ ≤ M * ‖Jstar v‖ := (e.symm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I).le_opNorm _
      _ ≤ (M + 1) * ‖Jstar v‖ := by nlinarith [norm_nonneg (Jstar v)]
  have hlip_ball : ∃ r0 > 0, ∀ y ∈ closedBall xStar r0,
      ‖fderiv ℝ F y - Jstar‖ ≤ 1 / (2 * (M + 1)) := by
    have hsub : Tendsto (fun y ↦ ‖fderiv ℝ F y - Jstar‖) (𝓝 xStar) (𝓝 0) := by
      simpa [Jstar] using ((hcontJ.tendsto xStar).sub_const Jstar).norm
    obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.mp
      (hsub.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * (M + 1)) by positivity)))
    exact ⟨r0 / 2, half_pos hr0, fun y hy ↦
      (hball (lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr0))).le⟩
  rcases hlip_ball with ⟨r0, hr0, hJclose⟩
  have hF_lb : ∀ y ∈ closedBall xStar r0, (1 / (2 * (M + 1))) * ‖y - xStar‖ ≤ ‖F y‖ := by
    intro y hy
    let G : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun z ↦ F z - F xStar - Jstar (z - xStar)
    have hGd : ∀ z ∈ closedBall xStar r0,
        HasFDerivWithinAt G (fderiv ℝ F z - Jstar) (closedBall xStar r0) z := fun z _ ↦
      (((hdiff z).hasFDerivAt.sub_const (F xStar)).sub (by
        simpa [Function.comp_def] using
          Jstar.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const xStar))).hasFDerivWithinAt
    have hmvt := (convex_closedBall xStar r0).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hGd hJclose (mem_closedBall_self hr0.le) hy
    rw [show G xStar = 0 by simp [G], sub_zero] at hmvt
    have hrem : ‖F y - Jstar (y - xStar)‖ ≤ (1 / (2 * (M + 1))) * ‖y - xStar‖ := by
      simpa [G, hFxStar] using hmvt
    have hlin : (1 / (M + 1)) * ‖y - xStar‖ ≤ ‖Jstar (y - xStar)‖ := by
      rw [one_div, inv_mul_le_iff₀ hM_pos]; exact hM_lb (y - xStar)
    have htri : ‖Jstar (y - xStar)‖ ≤ ‖F y‖ + ‖F y - Jstar (y - xStar)‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le (F y) (Jstar (y - xStar) - F y)
    have hhalf : 1 / (M + 1) - 1 / (2 * (M + 1)) = 1 / (2 * (M + 1)) := by
      field_simp [hM_pos.ne']; ring
    nlinarith [hrem, hlin, htri, hhalf, norm_nonneg (y - xStar)]
  have hstep_bd : ∀ k, x k ∈ closedBall xStar r0 →
      ‖x (k + 1) - x k‖ ≤ 2 * (M + 1) * (1 + η) * ‖F (x k)‖ := fun k hxk ↦ by
    set d : EuclideanSpace ℝ I := x (k + 1) - x k
    have hJd : ‖fderiv ℝ F (x k) d‖ ≤ (1 + η) * ‖F (x k)‖ := by
      have htri : ‖fderiv ℝ F (x k) d‖ ≤ ‖F (x k) + fderiv ℝ F (x k) d‖ + ‖F (x k)‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (F (x k) + fderiv ℝ F (x k) d) (F (x k))
      linarith [hres k]
    have hJstar_d : ‖Jstar d‖ ≤ ‖fderiv ℝ F (x k) d‖ + (1 / (2 * (M + 1))) * ‖d‖ := by
      have htri : ‖Jstar d‖ ≤ ‖fderiv ℝ F (x k) d‖ + ‖(fderiv ℝ F (x k) - Jstar) d‖ := by
        simpa [sub_apply] using norm_sub_le (fderiv ℝ F (x k) d) ((fderiv ℝ F (x k) - Jstar) d)
      have hop := ((fderiv ℝ F (x k) - Jstar).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right (hJclose (x k) hxk) (norm_nonneg d))
      linarith
    have h1 := mul_le_mul_of_nonneg_left (show ‖Jstar d‖ ≤
      (1 + η) * ‖F (x k)‖ + (1 / (2 * (M + 1))) * ‖d‖ by linarith) hM_pos.le
    have h2 : (M + 1) * ((1 + η) * ‖F (x k)‖ + (1 / (2 * (M + 1))) * ‖d‖) =
        (M + 1) * (1 + η) * ‖F (x k)‖ + (1 / 2 : ℝ) * ‖d‖ := by field_simp [hM_pos.ne']
    linarith [hM_lb d]
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (r0 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr0) (half_pos hε)
  have hδ_le_r0 : δ ≤ r0 / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / 2 := min_le_right _ _
  let cF : ℝ := min (δ / (4 * (M + 1) * (1 + η))) (δ / (2 * (M + 1)))
  have hcF_pos : 0 < cF := lt_min (div_pos hδ_pos (by positivity)) (div_pos hδ_pos (by positivity))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((show Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) by simpa using hF0.norm).eventually
      (Iio_mem_nhds hcF_pos))
  obtain ⟨N, hN_ge, hN_ball⟩ := (Filter.frequently_atTop.mp
    ((mapClusterPt_iff_frequently.mp hclust) (Metric.ball xStar δ)
      (Metric.ball_mem_nhds xStar hδ_pos))) N0
  have hstay : ∀ k ≥ N, ‖x k - xStar‖ < 2 * δ := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      have hlt : ‖x N - xStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hN_ball
      linarith
    | succ k hk ih =>
      have hxk_r0 : x k ∈ closedBall xStar r0 := by rw [mem_closedBall, dist_eq_norm]; linarith
      have hFk_lt : ‖F (x k)‖ < cF := hN0 k (le_trans hN_ge hk)
      have hstep_lt : ‖x (k + 1) - x k‖ < δ / 2 := by
        have h2 := mul_lt_mul_of_pos_left (hFk_lt.trans_le (min_le_left _ _))
          (show 0 < 2 * (M + 1) * (1 + η) by positivity)
        have h3 : 2 * (M + 1) * (1 + η) * (δ / (4 * (M + 1) * (1 + η))) = δ / 2 := by
          field_simp [hM_pos.ne', (show (0 : ℝ) < 1 + η by linarith).ne']; ring
        linarith [hstep_bd k hxk_r0]
      have hpos2 : 0 < 2 * (M + 1) := by positivity
      have hball_of_F : ∀ y ∈ closedBall xStar r0, ‖F y‖ < δ / (2 * (M + 1)) → ‖y - xStar‖ < δ :=
        fun y hy hFy ↦ by
          have h2 := mul_lt_mul_of_pos_left ((hF_lb y hy).trans_lt hFy) hpos2
          have h3 : 2 * (M + 1) * (1 / (2 * (M + 1)) * ‖y - xStar‖) = ‖y - xStar‖ := by
            field_simp [hpos2.ne']
          have h4 := mul_div_cancel₀ δ hpos2.ne'
          linarith
      have hxk_lt := hball_of_F (x k) hxk_r0 (hFk_lt.trans_le (min_le_right _ _))
      have hxk1_r0 : x (k + 1) ∈ closedBall xStar r0 := by
        rw [mem_closedBall, dist_eq_norm]
        have htri : ‖x (k + 1) - xStar‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - xStar‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (x (k + 1) - x k) (x k - xStar)
        linarith
      have hxk1_lt := hball_of_F (x (k + 1)) hxk1_r0
        ((hmono k).trans_lt (hFk_lt.trans_le (min_le_right _ _)))
      linarith
  exact ⟨N, fun k hk ↦ by rw [dist_eq_norm]; linarith [hstay k hk]⟩

end ClusterPointLemma

end Papers.arxiv_2210_12573
