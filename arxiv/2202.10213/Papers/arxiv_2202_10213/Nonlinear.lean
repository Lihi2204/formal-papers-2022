module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs
public import PaperLib.Optimization.FirstOrder.NonmonotoneLineSearch.Basic
public import PaperLib.Optimization.SelfConcordant.Defs

public import Papers.arxiv_2202_10213.AdaptiveBB
public import Papers.arxiv_2202_10213.Convergence
import Papers.arxiv_2202_10213.CotangentStep
import Papers.arxiv_2202_10213.SecantRegularization
import Papers.arxiv_2202_10213.TargetConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear TBB Method, Average Hessian Secant Identity, and Non-Vacuity

This module formalizes Section 6 ("Extension to general nonlinear functions") of Ferrandi,
Hochstenbach, and Krejić (`arXiv:2202.10213`) together with non-vacuity witnesses on a
two-dimensional strictly convex quadratic system:

1. **Average Hessian secant identity**: for a `C²` objective `f : EuclideanSpace ℝ (Fin n) → ℝ`,
   the gradient difference `y = ∇f(x_{curr}) - ∇f(x_{prev})` satisfies the exact secant relation
   `y = H̄ s` where `H̄ = ∫₀¹ ∇²f(x_{prev} + t (x_{curr} - x_{prev})) dt` is the symmetric
   segment-averaged Hessian (`Optimization.averageHessianMat`), identifying `tbbStep`, `tbbInvStep`,
   `bb1Step`, `bb1InvStep`, `bb2Step`, and `bb2InvStep` with their quadratic counterparts for `H̄`.
2. **Algorithm 2 (Nonlinear TBB with safeguarding and nonmonotone GLL line search)**:
   safeguarding projection onto `[βMin, βMax]`, Grippo–Lampariello–Lucidi (GLL) nonmonotone
   reference window `max_{0 ≤ j ≤ min(k, M - 1)} f(x_{k - j})`, minimal backtracking stepsize
   `ν_k = β_k σ_{ls}^{h_k}`, the coupled state transition `nonlinTBBState`, safeguarding
   invariance, uniform backtracking step lower bounds, level-set containment, and global
   stationarity `liminf_{k → ∞} ‖∇f(x_k)‖ = 0` (Raydan, 1997, Theorem 2.1).
3. **Intended-domain non-vacuity witnesses and source discrepancy counterexamples**: explicit
   verification on `EuclideanSpace ℝ (Fin 2)` with `A = diag(1, 4)`, `s = (1, 1)ᵀ`, and
   `f(x) = (1/2) ⟪x, A x⟫ - ⟪b, x⟫` that `A.PosDef`, `NotEigenvector A s`,
   `quadBB2Step A s < quadTBBStep A s (-1) < quadBB1Step A s`, `ContDiff ℝ 2 f`,
   `gradient f x = quadGrad A b x`, `Optimization.averageHessianMat f x y = A`, Algorithm 1
   (`quadTBBState`) and Algorithm 2 (`nonlinTBBState`) convergence/stopping properties hold
   jointly, `abb_cos_sandwich_nhds` holds around the simple eigenpair `(1, (1, 0)ᵀ)`, `cotTarget`
   refutes the literal reversed inequality in Section 4.3 (`harmstep.tex:691`),
   `convexCombStep_inv_secant_source_erratum_counterexample` refutes the literal Section 3.6
   secant-combination remark (`harmstep.tex:496–499`),
   `shiftedCondNumber_source_erratum_counterexample` refutes the Section 3.5 literal decreasing
   claim (`harmstep.tex:459`) and scalar-SPD strict monotonicity (`harmstep.tex:459, 475`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2202_10213

/-! ### 1. Average Hessian Secant Identity -/

section AverageHessianSecant

variable {n : ℕ}

/-- Exact segment-averaged Hessian secant identity
`∇f(x_{curr}) - ∇f(x_{prev}) = H̄ (x_{curr} - x_{prev})` for `C²` objectives
`f : EuclideanSpace ℝ (Fin n) → ℝ` (Section 6). -/
theorem gradient_sub_eq_matOp_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    gradient f xCurr - gradient f xPrev =
      matOp (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) := by
  ext i
  have hftc := congr_fun
    (Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf xPrev xCurr) i
  simp only [PiLp.sub_apply, WithLp.ofLp_sub, matOp_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Pi.add_apply] at hftc ⊢
  linarith

/-- Identification of the secant TBB stepsize `tbbStep` with `quadTBBStep` applied to the
segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem tbbStep_eq_quadTBBStep_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    tbbStep (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) τ =
      quadTBBStep (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) τ := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

/-- Identification of the secant TBB inverse stepsize `tbbInvStep` with `quadTBBInvStep` applied to
the segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem tbbInvStep_eq_quadTBBInvStep_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    tbbInvStep (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) τ =
      quadTBBInvStep (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) τ := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

/-- Identification of the secant BB1 stepsize `bb1Step` with `quadBB1Step` applied to the
segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem bb1Step_eq_quadBB1Step_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    bb1Step (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) =
      quadBB1Step (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

/-- Identification of the secant BB1 inverse stepsize `bb1InvStep` with `quadBB1InvStep` applied to
the segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem bb1InvStep_eq_quadBB1InvStep_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    bb1InvStep (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) =
      quadBB1InvStep (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

/-- Identification of the secant BB2 stepsize `bb2Step` with `quadBB2Step` applied to the
segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem bb2Step_eq_quadBB2Step_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    bb2Step (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) =
      quadBB2Step (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

/-- Identification of the secant BB2 inverse stepsize `bb2InvStep` with `quadBB2InvStep` applied to
the segment-averaged Hessian `Optimization.averageHessianMat f xPrev xCurr` (Section 6). -/
theorem bb2InvStep_eq_quadBB2InvStep_averageHessianMat {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    bb2InvStep (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) =
      quadBB2InvStep (Optimization.averageHessianMat f xPrev xCurr) (xCurr - xPrev) := by
  rw [gradient_sub_eq_matOp_averageHessianMat hf xPrev xCurr]
  rfl

end AverageHessianSecant

/-! ### 2. Algorithm 2: Nonmonotone GLL Line Search, Safeguarding, and Global Stationarity -/

section NonlinearTBB

/-- Safeguarding projection `min (max β βMin) βMax` onto `[βMin, βMax]` (Algorithm 2, Line 2). -/
def safeguardStep (βMin βMax β : ℝ) : ℝ :=
  min (max β βMin) βMax

theorem safeguardStep_def (βMin βMax β : ℝ) :
    safeguardStep βMin βMax β = min (max β βMin) βMax := by
  unfold safeguardStep
  rfl

theorem safeguardStep_le_max (βMin βMax β : ℝ) :
    safeguardStep βMin βMax β ≤ βMax :=
  min_le_right _ _

theorem min_le_safeguardStep {βMin βMax : ℝ} (hβ : βMin ≤ βMax) (β : ℝ) :
    βMin ≤ safeguardStep βMin βMax β :=
  le_min (le_max_right _ _) hβ

theorem safeguardStep_mem_Icc {βMin βMax : ℝ} (hβ : βMin ≤ βMax) (β : ℝ) :
    safeguardStep βMin βMax β ∈ Icc βMin βMax :=
  ⟨min_le_safeguardStep hβ β, safeguardStep_le_max βMin βMax β⟩

theorem safeguardStep_pos {βMin βMax : ℝ} (hβMin : 0 < βMin) (hβ : βMin ≤ βMax) (β : ℝ) :
    0 < safeguardStep βMin βMax β :=
  hβMin.trans_le (min_le_safeguardStep hβ β)

theorem safeguardStep_eq_self {βMin βMax β : ℝ} (h1 : βMin ≤ β) (h2 : β ≤ βMax) :
    safeguardStep βMin βMax β = β := by
  rw [safeguardStep_def, max_eq_left h1, min_eq_left h2]

variable {n : ℕ}

/-- Nonmonotone Grippo–Lampariello–Lucidi (GLL) reference objective level
`max_{0 ≤ j ≤ min(k, M - 1)} f(x_{k - j})` (Algorithm 2, Line 3). -/
noncomputable def nonlinWindowRef (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) : ℝ :=
  PaperLib.Optimization.windowMax f x (M - 1) k

theorem nonlinWindowRef_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) :
    nonlinWindowRef f x M k = PaperLib.Optimization.windowMax f x (M - 1) k := by
  unfold nonlinWindowRef
  rfl

theorem le_nonlinWindowRef_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) :
    f (x k) ≤ nonlinWindowRef f x M k :=
  PaperLib.Optimization.le_windowMax_self f x (M - 1) k

/-- Minimal backtracking exponent `h_k : ℕ` for the nonmonotone Armijo condition
`f(x - β σLS^h g) ≤ W - cLS * β * σLS^h * ‖g‖^2` (Algorithm 2, Line 3). -/
noncomputable def nonlinArmijoExp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W σLS cLS β : ℝ) (x g : EuclideanSpace ℝ (Fin n)) : ℕ :=
  PaperLib.Optimization.nonmonotoneBacktrackExp f W σLS cLS 0 x g (-(β • g))

theorem nonlinArmijoExp_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W σLS cLS β : ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    nonlinArmijoExp f W σLS cLS β x g =
      PaperLib.Optimization.nonmonotoneBacktrackExp f W σLS cLS 0 x g (-(β • g)) := by
  unfold nonlinArmijoExp
  rfl

/-- Accepted nonmonotone Armijo stepsize `ν_k = β * σLS ^ h_k` (Algorithm 2, Line 3). -/
noncomputable def nonlinArmijoStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W σLS cLS β : ℝ) (x g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  β * PaperLib.Optimization.nonmonotoneBacktrackStep f W σLS cLS 0 x g (-(β • g))

theorem nonlinArmijoStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W σLS cLS β : ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    nonlinArmijoStep f W σLS cLS β x g =
      β * PaperLib.Optimization.nonmonotoneBacktrackStep f W σLS cLS 0 x g (-(β • g)) := by
  unfold nonlinArmijoStep
  rfl

theorem nonlinArmijoStep_eq_mul_pow (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W σLS cLS β : ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    nonlinArmijoStep f W σLS cLS β x g =
      β * σLS ^ nonlinArmijoExp f W σLS cLS β x g := by
  rw [nonlinArmijoStep_def, PaperLib.Optimization.nonmonotoneBacktrackStep_def,
    nonlinArmijoExp_def]

private lemma step_add_neg_smul (x g : EuclideanSpace ℝ (Fin n)) (β α : ℝ) :
    x + α • (-(β • g)) = x - (β * α) • g := by
  rw [smul_neg, smul_smul, mul_comm α β, sub_eq_add_neg]

private lemma armijo_rhs_neg_smul (W cLS β α : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    W + cLS * α * ⟪g, -(β • g)⟫_ℝ + 0 = W - cLS * (β * α) * ‖g‖ ^ 2 := by
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma exists_nonlinArmijo_exp_aux {L σLS cLS β W : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (hc1 : cLS < 1) (hβ : 0 < β) (hfW : f x ≤ W) :
    ∃ h : ℕ,
      f (x + (σLS ^ h) • (-(β • gradient f x))) ≤
        W + cLS * (σLS ^ h) * ⟪gradient f x, -(β • gradient f x)⟫_ℝ + 0 := by
  have hquad : ∀ p, |f (x + p) - f x - ⟪gradient f x, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2 := fun p ↦ by
    simpa only [add_sub_cancel_left] using hsmooth.abs_sub_sub_inner_le x (x + p)
  have hdesc : ⟪gradient f x, -(β • gradient f x)⟫_ℝ < 0 ∨ -(β • gradient f x) = 0 := by
    by_cases hg : gradient f x = 0
    · exact Or.inr (by simp [hg])
    · refine Or.inl ?_
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hg_pos : 0 < ‖gradient f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
      nlinarith
  obtain ⟨h, hh⟩ := PaperLib.Optimization.exists_pow_satisfiesNonmonotoneStep_of_quad_bound
    hσ0 hσ1 hfW hquad hc1 le_rfl hdesc
  exact ⟨h, hh.2⟩

/-- Existence of a finite nonmonotone Armijo backtracking exponent `h : ℕ` (Algorithm 2, Line 3). -/
theorem exists_nonlinArmijo_exp {L σLS cLS β W : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (hc1 : cLS < 1) (hβ : 0 < β) (hfW : f x ≤ W) :
    ∃ h : ℕ, f (x - (β * σLS ^ h) • gradient f x) ≤
      W - cLS * (β * σLS ^ h) * ‖gradient f x‖ ^ 2 := by
  obtain ⟨h, hh⟩ := exists_nonlinArmijo_exp_aux hsmooth hσ0 hσ1 hc1 hβ hfW
  rw [step_add_neg_smul, armijo_rhs_neg_smul] at hh
  exact ⟨h, hh⟩

/-- Positivity and nonmonotone Armijo decrease of `nonlinArmijoStep` (Algorithm 2, Line 3). -/
theorem nonlinArmijoStep_spec {L σLS cLS β W : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (hc1 : cLS < 1) (hβ : 0 < β) (hfW : f x ≤ W) :
    0 < nonlinArmijoStep f W σLS cLS β x (gradient f x) ∧
      f (x - nonlinArmijoStep f W σLS cLS β x (gradient f x) • gradient f x) ≤
        W - cLS * nonlinArmijoStep f W σLS cLS β x (gradient f x) *
          ‖gradient f x‖ ^ 2 := by
  have hex := exists_nonlinArmijo_exp_aux hsmooth hσ0 hσ1 hc1 hβ hfW
  have hspec := PaperLib.Optimization.nonmonotoneBacktrackStep_spec hσ0 hex
  refine ⟨mul_pos hβ hspec.1, ?_⟩
  have hdec := hspec.2
  rw [step_add_neg_smul, armijo_rhs_neg_smul] at hdec
  exact hdec

/-- Uniform positive lower bound on the accepted nonmonotone Armijo stepsize `ν_k`:
`min β (2 * σLS * (1 - cLS) / L) ≤ nonlinArmijoStep f W σLS cLS β x (gradient f x)`. -/
theorem nonlinArmijoStep_ge_min {L σLS cLS β W : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (hc1 : cLS < 1) (hβ : 0 < β) (hfW : f x ≤ W) :
    min β (2 * σLS * (1 - cLS) / L) ≤ nonlinArmijoStep f W σLS cLS β x (gradient f x) := by
  have hex := exists_nonlinArmijo_exp_aux hsmooth hσ0 hσ1 hc1 hβ hfW
  have hmin := PaperLib.Optimization.nonmonotoneBacktrackExp_spec hex
  have hquad : ∀ p, |f (x + p) - f x - ⟪gradient f x, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2 := fun p ↦ by
    simpa only [add_sub_cancel_left] using hsmooth.abs_sub_sub_inner_le x (x + p)
  have hor :=
    PaperLib.Optimization.one_or_ge_of_isMinimalBacktrackExp hσ0 hL le_rfl hfW hquad hmin
  rw [nonlinArmijoStep_eq_mul_pow, nonlinArmijoExp_def]
  rcases hor with hone | hlow
  · rw [hone, mul_one]
    exact min_le_left _ _
  · by_cases hg : gradient f x = 0
    · have hh0 : PaperLib.Optimization.nonmonotoneBacktrackExp f W σLS cLS 0 x (gradient f x)
          (-(β • gradient f x)) = 0 := by
        refine hmin.unique ⟨?_, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
        simp [hg, hfW]
      rw [hh0, pow_zero, mul_one]
      exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have hg_sq : ‖gradient f x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hg)).ne'
      have hquot : ⟪gradient f x, -(β • gradient f x)⟫_ℝ / ‖-(β • gradient f x)‖ ^ 2 =
          -(1 / β) := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
          norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
        field_simp [hβ.ne', hg_sq]
      rw [hquot] at hlow
      have hscaled := mul_le_mul_of_nonneg_left hlow hβ.le
      have hident : β * (2 * σLS * (cLS - 1) / L * -(1 / β)) = 2 * σLS * (1 - cLS) / L := by
        field_simp [hL.ne', hβ.ne']
        ring
      linarith

/-- Coupled Algorithm 2 state sequence `(x_k, β_k)` for nonlinear TBB with safeguarding onto
`[βMin, βMax]`, nonmonotone GLL line search with window size `M`, fallback rule `altStep`, and
target sequence `τ` (Section 6, Algorithm 2). -/
noncomputable def nonlinTBBState (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ βMin βMax cLS σLS : ℝ) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, β₀)
  | k + 1 =>
    let st := nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k
    let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
      if j ≤ k then
        (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).1
      else st.1
    let gk := gradient f st.1
    let wk := nonlinWindowRef f xSeq M k
    let νk := nonlinArmijoStep f wk σLS cLS st.2 st.1 gk
    let sk := -νk • gk
    let xnext := st.1 + sk
    let yk := gradient f xnext - gk
    let βcand := if 0 < ⟪sk, yk⟫_ℝ then tbbStep sk yk (τ (k + 1)) else altStep sk yk
    let βnext := safeguardStep βMin βMax βcand
    (xnext, βnext)
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · omega

@[simp]
theorem nonlinTBBState_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ βMin βMax cLS σLS : ℝ) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : ℕ → ℝ) :
    nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ 0 = (x₀, β₀) := by
  simp [nonlinTBBState]

private lemma nonlinWindowRef_eq_prefix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xAlt : EuclideanSpace ℝ (Fin n)) (M k : ℕ) :
    nonlinWindowRef f (fun j ↦ if j ≤ k then x j else xAlt) M k =
      nonlinWindowRef f x M k := by
  rw [nonlinWindowRef_def, nonlinWindowRef_def]
  refine le_antisymm ?_ ?_ <;> rw [PaperLib.Optimization.windowMax_le_iff] <;> intro j hj <;>
    have hkj : k - j ≤ k := Nat.sub_le k j
  · simpa [hkj] using PaperLib.Optimization.le_windowMax_of_le f x hj
  · simpa [hkj] using
      PaperLib.Optimization.le_windowMax_of_le f (fun j ↦ if j ≤ k then x j else xAlt) hj

theorem nonlinTBBState_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (β₀ βMin βMax cLS σLS : ℝ) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : ℕ → ℝ) (k : ℕ) :
    nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ (k + 1) =
      let st := nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k
      let xSeq := fun j ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).1
      let gk := gradient f st.1
      let wk := nonlinWindowRef f xSeq M k
      let νk := nonlinArmijoStep f wk σLS cLS st.2 st.1 gk
      let sk := -νk • gk
      let xnext := st.1 + sk
      let yk := gradient f xnext - gk
      let βcand := if 0 < ⟪sk, yk⟫_ℝ then tbbStep sk yk (τ (k + 1)) else altStep sk yk
      (xnext, safeguardStep βMin βMax βcand) := by
  conv_lhs => rw [nonlinTBBState]
  simp only [nonlinWindowRef_eq_prefix]

/-- Safeguarding invariance for Algorithm 2: if `β₀ ∈ [βMin, βMax]`, then every safeguarded
stepsize `β_k` stays in `[βMin, βMax]` (Algorithm 2, Line 2). -/
theorem nonlinTBBState_snd_mem_Icc (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {β₀ βMin βMax : ℝ} (cLS σLS : ℝ) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : ℕ → ℝ) (hβ₀_lo : βMin ≤ β₀) (hβ₀_hi : β₀ ≤ βMax) (k : ℕ) :
    (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).2 ∈ Icc βMin βMax := by
  cases k with
  | zero =>
    rw [nonlinTBBState_zero]
    exact ⟨hβ₀_lo, hβ₀_hi⟩
  | succ m =>
    rw [nonlinTBBState_succ]
    exact safeguardStep_mem_Icc (hβ₀_lo.trans hβ₀_hi) _

theorem nonlinTBBState_snd_pos (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {β₀ βMin βMax : ℝ} (cLS σLS : ℝ) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : ℕ → ℝ) (hβMin : 0 < βMin) (hβ₀_lo : βMin ≤ β₀) (hβ₀_hi : β₀ ≤ βMax) (k : ℕ) :
    0 < (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).2 :=
  hβMin.trans_le
    (nonlinTBBState_snd_mem_Icc f x₀ cLS σLS M altStep τ hβ₀_lo hβ₀_hi k).1

/-- Per-iteration nonmonotone Armijo decrease and uniform step lower bound along Algorithm 2. -/
theorem nonlinTBBState_armijo_step {L β₀ βMin βMax cLS σLS : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℕ → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hβMin : 0 < βMin) (hβ₀_lo : βMin ≤ β₀) (hβ₀_hi : β₀ ≤ βMax)
    (hc1 : cLS < 1) (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (k : ℕ) :
    let x := fun j ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).1
    let β := fun j ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).2
    let ν := nonlinArmijoStep f (nonlinWindowRef f x M k) σLS cLS (β k) (x k) (gradient f (x k))
    x (k + 1) = x k - ν • gradient f (x k) ∧
      min βMin (2 * σLS * (1 - cLS) / L) ≤ ν ∧
      f (x (k + 1)) ≤ nonlinWindowRef f x M k - cLS * ν * ‖gradient f (x k)‖ ^ 2 := by
  intro x β ν
  have hβ_mem := nonlinTBBState_snd_mem_Icc f x₀ cLS σLS M altStep τ hβ₀_lo hβ₀_hi k
  have hβ_pos : 0 < β k := hβMin.trans_le hβ_mem.1
  have hfW : f (x k) ≤ nonlinWindowRef f x M k := le_nonlinWindowRef_self f x M k
  have hstep : x (k + 1) = x k - ν • gradient f (x k) := by
    dsimp only [x, β, ν]
    rw [nonlinTBBState_succ]
    simp [sub_eq_add_neg]
  have hν_lb : min βMin (2 * σLS * (1 - cLS) / L) ≤ ν :=
    (min_le_min_right _ hβ_mem.1).trans
      (nonlinArmijoStep_ge_min hsmooth hL hσ0 hσ1 hc1 hβ_pos hfW)
  have harm := (nonlinArmijoStep_spec hsmooth hσ0 hσ1 hc1 hβ_pos hfW).2
  rw [← hstep] at harm
  exact ⟨hstep, hν_lb, harm⟩

/-- Every iterate of Algorithm 2 remains inside the initial sublevel set `{z | f z ≤ f x₀}`. -/
theorem nonlinTBBState_sublevel {L β₀ βMin βMax cLS σLS : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℕ → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hβMin : 0 < βMin) (hβ₀_lo : βMin ≤ β₀) (hβ₀_hi : β₀ ≤ βMax)
    (hc0 : 0 ≤ cLS) (hc1 : cLS < 1) (hσ0 : 0 < σLS) (hσ1 : σLS < 1) (k : ℕ) :
    f (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).1 ≤ f x₀ := by
  let x := fun j ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).1
  let β := fun j ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ j).2
  have hwin : ∀ j : ℕ, PaperLib.Optimization.windowMax f x (M - 1) j ≤ f x₀ := by
    intro j
    induction j with
    | zero =>
      rw [PaperLib.Optimization.windowMax_le_iff]
      intro i _
      simp [x, nonlinTBBState_zero]
    | succ i ih =>
      obtain ⟨_, hν_lb, harm⟩ := nonlinTBBState_armijo_step x₀ M altStep τ hsmooth hL
        hβMin hβ₀_lo hβ₀_hi hc1 hσ0 hσ1 i
      have hν_nn : 0 ≤ nonlinArmijoStep f (nonlinWindowRef f x M i) σLS cLS (β i) (x i)
          (gradient f (x i)) :=
        (le_min hβMin.le (by positivity)).trans hν_lb
      have hdec : f (x (i + 1)) ≤ PaperLib.Optimization.windowMax f x (M - 1) i := by
        have hterm : 0 ≤ cLS * nonlinArmijoStep f (nonlinWindowRef f x M i) σLS cLS (β i) (x i)
            (gradient f (x i)) * ‖gradient f (x i)‖ ^ 2 := by positivity
        linarith [show nonlinWindowRef f x M i =
          PaperLib.Optimization.windowMax f x (M - 1) i from rfl]
      exact (PaperLib.Optimization.windowMax_succ_le f x (M - 1) i).trans
        (max_le ih (hdec.trans ih))
  exact (PaperLib.Optimization.le_windowMax_self f x (M - 1) k).trans (hwin k)

/-- **Global stationarity of Algorithm 2 (Raydan, 1997, Theorem 2.1)**: for an `L`-smooth
objective `f : EuclideanSpace ℝ (Fin n) → ℝ` (`0 < L`) bounded below on `{z | f z ≤ f x₀}`,
safeguarded TBB with nonmonotone GLL line search satisfies `liminf_{k → ∞} ‖∇f(x_k)‖ = 0` in both
`ℝ` and `ℝ≥0∞` (Section 6). -/
theorem nonlinTBBState_liminf_norm_gradient_eq_zero {L C β₀ βMin βMax cLS σLS : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (altStep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℕ → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hC : ∀ z, f z ≤ f x₀ → C ≤ f z)
    (hβMin : 0 < βMin) (hβ₀_lo : βMin ≤ β₀) (hβ₀_hi : β₀ ≤ βMax)
    (hc0 : 0 < cLS) (hc1 : cLS < 1) (hσ0 : 0 < σLS) (hσ1 : σLS < 1) :
    let x := fun k ↦ (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).1
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖gradient f (x k)‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖gradient f (x k)‖)) ∧
      liminf (fun k ↦ ‖gradient f (x k)‖) atTop = 0 ∧
      liminf (fun k ↦ (‖gradient f (x k)‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖gradient f (x k)‖ < δ := by
  intro x
  have hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖gradient f (x k)‖ < δ := by
    intro δ hδ N₀
    by_contra! hge
    set νMin : ℝ := min βMin (2 * σLS * (1 - cLS) / L)
    have h1c : 0 < 1 - cLS := sub_pos.mpr hc1
    have hνMin : 0 < νMin := lt_min hβMin (by positivity)
    set c : ℝ := cLS * νMin * δ ^ 2
    have hc_pos : 0 < c := by positivity
    have hstep_dec : ∀ k ≥ N₀,
        f (x (k + 1)) ≤ PaperLib.Optimization.windowMax f x (M - 1) k - c := fun k hk ↦ by
      obtain ⟨_, hν_lb, harm⟩ := nonlinTBBState_armijo_step x₀ M altStep τ hsmooth hL
        hβMin hβ₀_lo hβ₀_hi hc1 hσ0 hσ1 k
      have hg_sq : δ ^ 2 ≤ ‖gradient f (x k)‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_of_nonneg (norm_nonneg _)]; exact hge k hk)
      have hc_le : c ≤ cLS * nonlinArmijoStep f (nonlinWindowRef f x M k) σLS cLS
          (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).2 (x k)
          (gradient f (x k)) * ‖gradient f (x k)‖ ^ 2 := by
        have h1 : cLS * νMin ≤ cLS * nonlinArmijoStep f (nonlinWindowRef f x M k) σLS cLS
            (nonlinTBBState f x₀ β₀ βMin βMax cLS σLS M altStep τ k).2 (x k)
            (gradient f (x k)) :=
          mul_le_mul_of_nonneg_left hν_lb hc0.le
        exact mul_le_mul h1 hg_sq (sq_nonneg _)
          (mul_nonneg hc0.le (hνMin.le.trans hν_lb))
      dsimp only [x] at hc_le
      rw [nonlinWindowRef_def] at harm hc_le
      linarith
    set B : ℕ := (M - 1) + 1
    have hiter : ∀ m : ℕ,
        PaperLib.Optimization.windowMax f x (M - 1) (N₀ + m * B) ≤
          PaperLib.Optimization.windowMax f x (M - 1) N₀ - (m : ℝ) * c := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        have hblk := PaperLib.Optimization.windowMax_add_block_le (f := f) (x := x) (M := M - 1)
          (K := N₀ + r * B) hc_pos.le fun k hk1 _ ↦ hstep_dec k (by omega)
        rw [show N₀ + (r + 1) * B = (N₀ + r * B) + (M - 1) + 1 by dsimp [B]; ring,
          Nat.cast_add, Nat.cast_one]
        linarith
    obtain ⟨m, hm⟩ :=
      exists_nat_gt ((PaperLib.Optimization.windowMax f x (M - 1) N₀ - C) / c)
    have hlow_m : C ≤ PaperLib.Optimization.windowMax f x (M - 1) (N₀ + m * B) :=
      (PaperLib.Optimization.forall_ge_of_sublevel_ge hC _).trans
        (PaperLib.Optimization.le_windowMax_self f x (M - 1) _)
    linarith [hiter m, (div_lt_iff₀ hc_pos).mp hm]
  have hu_le : ∀ k, ‖gradient f (x k)‖ ≤ Real.sqrt (2 * L * (f x₀ - C)) := fun k ↦ by
    have hf_xk := nonlinTBBState_sublevel x₀ M altStep τ hsmooth hL
      hβMin hβ₀_lo hβ₀_hi hc0.le hc1 hσ0 hσ1 k
    have hf_C : C ≤ f (x k) := hC (x k) hf_xk
    have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq (x k)
      (x k - (1 / L) • gradient f (x k))
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hquad
    have hC_step : C ≤ f (x k - (1 / L) • gradient f (x k)) :=
      PaperLib.Optimization.forall_ge_of_sublevel_ge hC _
    have hsq_le : ‖gradient f (x k)‖ ^ 2 ≤ 2 * L * (f x₀ - C) := by
      have hsimp : (1 / L) * ‖gradient f (x k)‖ ^ 2 -
          L / 2 * ((1 / L) ^ 2 * ‖gradient f (x k)‖ ^ 2) =
          ‖gradient f (x k)‖ ^ 2 / (2 * L) := by
        field_simp [hL.ne']
        ring
      have hdiv : ‖gradient f (x k)‖ ^ 2 / (2 * L) ≤ f x₀ - C := by linarith
      rw [mul_comm (2 * L)]
      exact (div_le_iff₀ (by positivity)).mp hdiv
    exact (Real.sqrt_sq (norm_nonneg (gradient f (x k)))) ▸ Real.sqrt_le_sqrt hsq_le
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖gradient f (x k)‖) :=
    ⟨Real.sqrt (2 * L * (f x₀ - C)), eventually_map.mpr (Eventually.of_forall hu_le)⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖gradient f (x k)‖) :=
    hbdd_le.isCobounded_ge
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖gradient f (x k)‖) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ norm_nonneg _)⟩
  have hliminf_real : liminf (fun k ↦ ‖gradient f (x k)‖) atTop = 0 := by
    refine le_antisymm ?_ (le_liminf_of_le hcobdd_ge (Eventually.of_forall fun k ↦ norm_nonneg _))
    rw [liminf_le_iff hcobdd_ge hbdd_ge]
    exact fun y hy ↦ frequently_atTop.mpr (hfreq y hy)
  have hliminf_enn : liminf (fun k ↦ (‖gradient f (x k)‖₊ : ℝ≥0∞)) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    rw [liminf_le_iff]
    intro y hy
    rw [frequently_atTop]
    intro N
    by_cases hy_top : y = ⊤
    · subst hy_top
      exact ⟨N, le_rfl, ENNReal.coe_lt_top⟩
    · set y₀ : ℝ≥0 := y.toNNReal
      have hy_coe : (y₀ : ℝ≥0∞) = y := ENNReal.coe_toNNReal hy_top
      have hy₀_pos : (0 : ℝ) < y₀ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (by rwa [hy_coe]))
      obtain ⟨k, hkN, hku⟩ := hfreq (y₀ : ℝ) hy₀_pos N
      exact ⟨k, hkN, by rw [← hy_coe]; exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hku)⟩
  exact ⟨⟨hbdd_le, hcobdd_ge⟩, hliminf_real, hliminf_enn, hfreq⟩

end NonlinearTBB

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Non-degenerate `2 × 2` SPD diagonal matrix `A = diag(1, 4)` for joint non-vacuity checks. -/
noncomputable def witnessMat2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 4]

theorem witnessMat2D_def :
    witnessMat2D = Matrix.diagonal ![1, 4] := by
  unfold witnessMat2D
  rfl

/-- Non-eigenvector `s = (1, 1)ᵀ` of `witnessMat2D` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessVec2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

theorem witnessVec2D_def :
    witnessVec2D = WithLp.toLp 2 ![1, 1] := by
  unfold witnessVec2D
  rfl

/-- Strictly convex quadratic objective `f(x) = (1/2) ⟪x, A x⟫ - ⟪b, x⟫` for `A = diag(1, 4)`. -/
noncomputable def witnessQuad2D (b x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, matOp witnessMat2D x⟫_ℝ - ⟪b, x⟫_ℝ

theorem witnessQuad2D_def (b x : EuclideanSpace ℝ (Fin 2)) :
    witnessQuad2D b x = (1 / 2 : ℝ) * ⟪x, matOp witnessMat2D x⟫_ℝ - ⟪b, x⟫_ℝ := by
  unfold witnessQuad2D
  rfl

private lemma matOp_witnessMat2D_ofLp (v : EuclideanSpace ℝ (Fin 2)) :
    (matOp witnessMat2D v).ofLp 0 = v.ofLp 0 ∧
      (matOp witnessMat2D v).ofLp 1 = 4 * v.ofLp 1 := by
  simp [witnessMat2D_def, matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal]

private lemma inner_witnessMat2D (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, matOp witnessMat2D v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + 4 * u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  have hv := matOp_witnessMat2D_ofLp v
  rw [hv.1, hv.2]
  ring

private lemma witnessQuad2D_eq_coords (b x : EuclideanSpace ℝ (Fin 2)) :
    witnessQuad2D b x =
      (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + 4 * x.ofLp 1 ^ 2) -
        (b.ofLp 0 * x.ofLp 0 + b.ofLp 1 * x.ofLp 1) := by
  rw [witnessQuad2D_def, inner_witnessMat2D, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  ring

/-- `witnessMat2D = diag(1, 4)` is positive definite. -/
theorem witnessMat2D_posDef : witnessMat2D.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessMat2D_def, Matrix.conjTranspose_apply]
  · rw [star_trivial, witnessMat2D_def, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · have : 0 < w 0 ^ 2 := sq_pos_iff.mpr h0
      nlinarith [sq_nonneg (w 1)]
    · have : 0 < w 1 ^ 2 := sq_pos_iff.mpr h1
      nlinarith [sq_nonneg (w 0)]

/-- `witnessVec2D = (1, 1)ᵀ` is not an eigenvector of `witnessMat2D = diag(1, 4)`. -/
theorem witnessVec2D_notEigenvector : NotEigenvector witnessMat2D witnessVec2D := by
  intro μ hμ
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hμ
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hμ
  have hv := matOp_witnessMat2D_ofLp witnessVec2D
  simp only [witnessVec2D_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv h0 h1
  linarith

/-- Exact values and strict ordering `β^{BB2} < β(-1) < β^{BB1}` on
`(witnessMat2D, witnessVec2D)`. -/
theorem witness2D_steps_strict_order :
    quadBB2Step witnessMat2D witnessVec2D = 5 / 17 ∧
      quadTBBStep witnessMat2D witnessVec2D (-1) = 7 / 22 ∧
      quadBB1Step witnessMat2D witnessVec2D = 2 / 5 ∧
      quadBB2Step witnessMat2D witnessVec2D < quadTBBStep witnessMat2D witnessVec2D (-1) ∧
      quadTBBStep witnessMat2D witnessVec2D (-1) < quadBB1Step witnessMat2D witnessVec2D := by
  have hss : ⟪witnessVec2D, witnessVec2D⟫_ℝ = 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [witnessVec2D_def]
    norm_num
  have hsAs : ⟪witnessVec2D, matOp witnessMat2D witnessVec2D⟫_ℝ = 5 := by
    rw [inner_witnessMat2D]
    simp [witnessVec2D_def]
    norm_num
  have hAsAs : ⟪matOp witnessMat2D witnessVec2D, matOp witnessMat2D witnessVec2D⟫_ℝ = 17 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    have hv := matOp_witnessMat2D_ofLp witnessVec2D
    rw [hv.1, hv.2]
    simp [witnessVec2D_def]
    norm_num
  have hAs_s : ⟪matOp witnessMat2D witnessVec2D, witnessVec2D⟫_ℝ = 5 := by
    rw [real_inner_comm]; exact hsAs
  have hbb2 : quadBB2Step witnessMat2D witnessVec2D = 5 / 17 := by
    rw [quadBB2Step_def, hsAs, hAsAs]
  have htbb : quadTBBStep witnessMat2D witnessVec2D (-1) = 7 / 22 := by
    rw [quadTBBStep_eq_shifted_quad, hsAs, hss, hAsAs, hAs_s]
    norm_num
  have hbb1 : quadBB1Step witnessMat2D witnessVec2D = 2 / 5 := by
    rw [quadBB1Step_def, hss, hsAs]
  refine ⟨hbb2, htbb, hbb1, ?_, ?_⟩ <;> linarith

/-- `witnessQuad2D b` is globally `C²` (`ContDiff ℝ 2`). -/
theorem contDiff_witnessQuad2D (b : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (witnessQuad2D b) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
  have heq : witnessQuad2D b = fun x ↦
      (1 / 2 : ℝ) * ((x.ofLp 0) ^ 2 + 4 * (x.ofLp 1) ^ 2) -
        (b.ofLp 0 * x.ofLp 0 + b.ofLp 1 * x.ofLp 1) :=
    funext (witnessQuad2D_eq_coords b)
  rw [heq]
  exact (contDiff_const.mul (((hcoord 0).pow 2).add (contDiff_const.mul ((hcoord 1).pow 2)))).sub
    ((contDiff_const.mul (hcoord 0)).add (contDiff_const.mul (hcoord 1)))

/-- Exact gradient `gradient (witnessQuad2D b) x = quadGrad witnessMat2D b x = A x - b`. -/
theorem gradient_witnessQuad2D (b x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witnessQuad2D b) x = quadGrad witnessMat2D b x := by
  have hadj : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, matOp witnessMat2D v⟫_ℝ = ⟪matOp witnessMat2D u, v⟫_ℝ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (matOp_isSelfAdjoint witnessMat2D_posDef.isHermitian).adjoint_eq]
  have hgrad : HasGradientAt (witnessQuad2D b) (quadGrad witnessMat2D b x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hnormA : ∀ h : EuclideanSpace ℝ (Fin 2),
        |⟪h, matOp witnessMat2D h⟫_ℝ| ≤ 4 * ‖h‖ ^ 2 := fun h ↦ by
      have hnn : 0 ≤ h.ofLp 0 * h.ofLp 0 + 4 * h.ofLp 1 * h.ofLp 1 := by
        nlinarith [sq_nonneg (h.ofLp 0), sq_nonneg (h.ofLp 1)]
      rw [inner_witnessMat2D, abs_of_nonneg hnn]
      have hnorm_sq : ‖h‖ ^ 2 = h.ofLp 0 ^ 2 + h.ofLp 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_two]
        ring
      nlinarith [sq_nonneg (h.ofLp 0)]
    filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < c / 2)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set h : EuclideanSpace ℝ (Fin 2) := y - x
    have hyx : y = x + h := (add_sub_cancel x y).symm
    have hdiff : witnessQuad2D b y - witnessQuad2D b x -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (quadGrad witnessMat2D b x)) h =
        (1 / 2 : ℝ) * ⟪h, matOp witnessMat2D h⟫_ℝ := by
      rw [hyx, witnessQuad2D_def, witnessQuad2D_def, InnerProductSpace.toDual_apply_apply,
        quadGrad_def]
      simp only [map_add, inner_add_left, inner_add_right, inner_sub_left]
      rw [hadj x h, real_inner_comm (matOp witnessMat2D x) h]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := mul_le_mul_of_nonneg_left (hnormA h) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : 2 * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
      have hh_lt : ‖h‖ ≤ c / 2 := hy.le
      nlinarith [norm_nonneg h]
    linarith
  exact hgrad.gradient

/-- `witnessQuad2D b` is globally `4`-smooth (`TauCeti.HasLipschitzGrad 4`). -/
theorem hasLipschitzGrad_witnessQuad2D (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 4 (witnessQuad2D b) (gradient (witnessQuad2D b)) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_witnessQuad2D]
    have hgrad : HasGradientAt (witnessQuad2D b) (quadGrad witnessMat2D b x) x := by
      rw [← gradient_witnessQuad2D]
      exact ((contDiff_witnessQuad2D b).differentiable (by norm_num) x).hasGradientAt
    exact hasGradientAt_iff_hasFDerivAt.mp hgrad
  · rw [gradient_witnessQuad2D, gradient_witnessQuad2D, quadGrad_def, quadGrad_def,
      sub_sub_sub_cancel_right, ← map_sub]
    set v : EuclideanSpace ℝ (Fin 2) := x - y
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    have hv := matOp_witnessMat2D_ofLp v
    rw [hv.1, hv.2]
    nlinarith [sq_nonneg (v.ofLp 0)]

/-- Exact segment-averaged Hessian
`Optimization.averageHessianMat (witnessQuad2D b) x y = witnessMat2D`. -/
theorem averageHessianMat_witnessQuad2D (b x y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.averageHessianMat (witnessQuad2D b) x y = witnessMat2D := by
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 2), Optimization.hessianMat (witnessQuad2D b) z =
      witnessMat2D := fun z ↦ by
    have hop : TauCeti.hessianOperator (witnessQuad2D b) z = matOp witnessMat2D := by
      rw [← TauCeti.fderiv_gradient]
      have hgrad_fn : gradient (witnessQuad2D b) = fun w ↦ matOp witnessMat2D w - b :=
        funext fun w ↦ by rw [gradient_witnessQuad2D, quadGrad_def]
      rw [hgrad_fn]
      exact ((matOp witnessMat2D).hasFDerivAt.sub_const b).fderiv
    rw [Optimization.hessianMat_def, TauCeti.hessianMatrix_def, hop, matOp_def]
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, Matrix.mulVec_single]
  ext i j
  rw [Optimization.averageHessianMat_apply (contDiff_witnessQuad2D b) x y i j]
  simp_rw [hhess]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- Joint non-vacuity witness for Algorithm 2 on `witnessQuad2D`: safeguarding bounds and global
stationarity `liminf_{k → ∞} ‖∇f(x_k)‖ = 0` hold on a non-degenerate `n = 2` objective. -/
theorem witnessNonlinTBBState_props :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let st := nonlinTBBState (witnessQuad2D b) x₀ (1 / 3) (1 / 10) 10 (1 / 4) (1 / 2) 3
      (fun _ _ ↦ 1) (fun _ ↦ -1)
    (∀ k : ℕ, (st k).2 ∈ Icc ((1 : ℝ) / 10) 10) ∧
      liminf (fun k ↦ ‖gradient (witnessQuad2D b) (st k).1‖) atTop = 0 := by
  intro b x₀ st
  refine ⟨fun k ↦ nonlinTBBState_snd_mem_Icc (witnessQuad2D b) x₀ (1 / 4) (1 / 2) 3
    (fun _ _ ↦ 1) (fun _ ↦ -1) (by norm_num) (by norm_num) k, ?_⟩
  have hC : ∀ z : EuclideanSpace ℝ (Fin 2),
      witnessQuad2D b z ≤ witnessQuad2D b x₀ → (-2 : ℝ) ≤ witnessQuad2D b z := fun z _ ↦ by
    rw [witnessQuad2D_eq_coords]
    have hb0 : b.ofLp 0 = 1 := by simp [b]
    have hb1 : b.ofLp 1 = 2 := by simp [b]
    rw [hb0, hb1]
    nlinarith [sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 1 / 2)]
  exact (nonlinTBBState_liminf_norm_gradient_eq_zero x₀ 3 (fun _ _ ↦ 1) (fun _ ↦ -1)
    (hasLipschitzGrad_witnessQuad2D b) (by norm_num) hC
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1

/-- Explicit finite-dimensional counterexample to the literal reversed inequality
`β_k^{BB1} ≤ β_k(τ_k) ≤ β_k^{BB2}` stated in Section 4.3 (`harmstep.tex:691`) for the
cotangent target `τ = -cos^q ∠(s, A s) / sin^r ∠(s, A s)` (`q, r > 0`).
On `(witnessMat2D, witnessVec2D)` with `q = r = 1`, all standing SPD and non-eigenvector
hypotheses hold, `τ = -5 / 3 < 0`, `β(τ) = 25 / 76`, and strictly
`β^{BB2} = 5 / 17 < 25 / 76 < 2 / 5 = β^{BB1}` holds. -/
theorem cotTarget_bounds_source_erratum_counterexample :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) (q r : ℝ),
      A.PosDef ∧ NotEigenvector A s ∧ 0 < q ∧ 0 < r ∧
        cotTarget s (matOp A s) q r = -5 / 3 ∧
        quadTBBStep A s (cotTarget s (matOp A s) q r) = 25 / 76 ∧
        cotTarget s (matOp A s) q r < 0 ∧
        (quadBB2Step A s < quadTBBStep A s (cotTarget s (matOp A s) q r) ∧
          quadTBBStep A s (cotTarget s (matOp A s) q r) < quadBB1Step A s) ∧
        ¬ (quadBB1Step A s ≤ quadTBBStep A s (cotTarget s (matOp A s) q r) ∧
            quadTBBStep A s (cotTarget s (matOp A s) q r) ≤ quadBB2Step A s) := by
  have hss : ⟪witnessVec2D, witnessVec2D⟫_ℝ = 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [witnessVec2D_def]
    norm_num
  have hsAs : ⟪witnessVec2D, matOp witnessMat2D witnessVec2D⟫_ℝ = 5 := by
    rw [inner_witnessMat2D]
    simp [witnessVec2D_def]
    norm_num
  have hAsAs : ⟪matOp witnessMat2D witnessVec2D, matOp witnessMat2D witnessVec2D⟫_ℝ = 17 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    have hv := matOp_witnessMat2D_ofLp witnessVec2D
    rw [hv.1, hv.2]
    simp [witnessVec2D_def]
    norm_num
  have hcos : Real.cos (InnerProductGeometry.angle witnessVec2D
      (matOp witnessMat2D witnessVec2D)) = 5 / Real.sqrt 34 := by
    rw [InnerProductGeometry.cos_angle, hsAs]
    have hn1 : ‖witnessVec2D‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hss]
    have hn2 : ‖matOp witnessMat2D witnessVec2D‖ = Real.sqrt 17 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hAsAs]
    rw [hn1, hn2, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hsin_sq : Real.sin (InnerProductGeometry.angle witnessVec2D
      (matOp witnessMat2D witnessVec2D)) ^ 2 = (3 / Real.sqrt 34) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq
      (InnerProductGeometry.angle witnessVec2D (matOp witnessMat2D witnessVec2D))
    rw [hcos, div_pow, Real.sq_sqrt (by norm_num)] at h1
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle witnessVec2D
      (matOp witnessMat2D witnessVec2D)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsin : Real.sin (InnerProductGeometry.angle witnessVec2D
      (matOp witnessMat2D witnessVec2D)) = 3 / Real.sqrt 34 :=
    (sq_eq_sq₀ hsin_nn (by positivity)).mp hsin_sq
  have hcot : cotTarget witnessVec2D (matOp witnessMat2D witnessVec2D) 1 1 = -5 / 3 := by
    rw [cotTarget_def, hcos, hsin, Real.rpow_one, Real.rpow_one]
    have hsqrt_ne : Real.sqrt 34 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt_ne]
  have hAs_s : ⟪matOp witnessMat2D witnessVec2D, witnessVec2D⟫_ℝ = 5 := by
    rw [real_inner_comm]; exact hsAs
  have hstep : quadTBBStep witnessMat2D witnessVec2D
      (cotTarget witnessVec2D (matOp witnessMat2D witnessVec2D) 1 1) = 25 / 76 := by
    rw [hcot, quadTBBStep_eq_shifted_quad, hsAs, hss, hAsAs, hAs_s]
    norm_num
  refine ⟨2, witnessMat2D, witnessVec2D, 1, 1, witnessMat2D_posDef,
    witnessVec2D_notEigenvector, one_pos, one_pos, hcot, hstep, ?_, ?_, ?_⟩
  · rw [hcot]; norm_num
  · exact quadTBBStep_cotTarget_bounds witnessMat2D_posDef witnessVec2D_notEigenvector 1 1
  · have hbounds :=
      quadTBBStep_cotTarget_bounds witnessMat2D_posDef witnessVec2D_notEigenvector 1 1
    rintro ⟨h1, _⟩
    linarith [hbounds.1, hbounds.2]

/-- Explicit finite-dimensional counterexample to the Section 3.6 remark (`harmstep.tex:496–499`)
claiming that `(β^{CON}(ζ))⁻¹` minimizes `‖ζ (α s - y) + (1 - ζ) (s - α⁻¹ y)‖`.
On `(witnessMat2D, witnessVec2D)` with `y = A s` and `ζ = 1 / 2`, all standing hypotheses hold,
`α_* = (convexCombStep s y (1 / 2))⁻¹ = 170 / 59 > 0`, and `α = 11 / 4 > 0` yields a strictly
smaller objective norm than `α_*`. -/
theorem convexCombStep_inv_secant_source_erratum_counterexample :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) (ζ α : ℝ),
      A.PosDef ∧ NotEigenvector A s ∧ 0 < ζ ∧ ζ < 1 ∧ 0 < α ∧
        let y := matOp A s
        let αStar := (convexCombStep s y ζ)⁻¹
        0 < αStar ∧
          ‖ζ • (α • s - y) + (1 - ζ) • (s - α⁻¹ • y)‖ <
            ‖ζ • (αStar • s - y) + (1 - ζ) • (s - αStar⁻¹ • y)‖ := by
  refine ⟨2, witnessMat2D, witnessVec2D, 1 / 2, 11 / 4, witnessMat2D_posDef,
    witnessVec2D_notEigenvector, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  set s := witnessVec2D
  set y := matOp witnessMat2D s
  set αStar := (convexCombStep s y (1 / 2))⁻¹
  have hbb1 : quadBB1Step witnessMat2D witnessVec2D = 2 / 5 :=
    witness2D_steps_strict_order.2.2.1
  have hbb2 : quadBB2Step witnessMat2D witnessVec2D = 5 / 17 :=
    witness2D_steps_strict_order.1
  have hconv : convexCombStep s y (1 / 2) = 59 / 170 := by
    rw [convexCombStep_def]
    change (1 / 2 : ℝ) * quadBB1Step witnessMat2D witnessVec2D +
        (1 - 1 / 2 : ℝ) * quadBB2Step witnessMat2D witnessVec2D = 59 / 170
    rw [hbb1, hbb2]
    norm_num
  have hαStar : αStar = 170 / 59 := by
    dsimp [αStar]
    rw [hconv]
    norm_num
  refine ⟨by rw [hαStar]; norm_num, ?_⟩
  have hss : ⟪s, s⟫_ℝ = 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [s, witnessVec2D_def]
    norm_num
  have hsy : ⟪s, y⟫_ℝ = 5 := by
    change ⟪witnessVec2D, matOp witnessMat2D witnessVec2D⟫_ℝ = 5
    rw [inner_witnessMat2D]
    simp [witnessVec2D_def]
    norm_num
  have hyy : ⟪y, y⟫_ℝ = 17 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    have hv := matOp_witnessMat2D_ofLp witnessVec2D
    change (matOp witnessMat2D witnessVec2D).ofLp 0 * (matOp witnessMat2D witnessVec2D).ofLp 0 +
      (matOp witnessMat2D witnessVec2D).ofLp 1 * (matOp witnessMat2D witnessVec2D).ofLp 1 = 17
    rw [hv.1, hv.2]
    simp [witnessVec2D_def]
    norm_num
  have hnorm_sq : ∀ t : ℝ,
      ‖(1 / 2 : ℝ) • (t • s - y) + (1 - 1 / 2 : ℝ) • (s - t⁻¹ • y)‖ ^ 2 =
        (1 / 4 : ℝ) * ((t + 1) ^ 2 * 2 - 2 * (t + 1) * (1 + t⁻¹) * 5 + (1 + t⁻¹) ^ 2 * 17) := by
    intro t
    have hvec : (1 / 2 : ℝ) • (t • s - y) + (1 - 1 / 2 : ℝ) • (s - t⁻¹ • y) =
        (1 / 2 : ℝ) • ((t + 1) • s - (1 + t⁻¹) • y) := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hys : ⟪y, s⟫_ℝ = 5 := by rw [real_inner_comm, hsy]
    rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hss, hyy, hsy, hys]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq (11 / 4), hnorm_sq αStar, hαStar]
  norm_num

/-- Identification `witnessQuad2D b x = quadObj witnessMat2D b x` with
`Optimization.quadraticEnergy`. -/
theorem witnessQuad2D_eq_quadObj (b x : EuclideanSpace ℝ (Fin 2)) :
    witnessQuad2D b x = quadObj witnessMat2D b x := by
  rw [witnessQuad2D_def, quadObj_def, real_inner_comm b x]

private lemma witnessMat2D_quadBB1InvStep_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    1 ≤ quadBB1InvStep witnessMat2D z ∧ quadBB1InvStep witnessMat2D z ≤ 4 := by
  have hzz : 0 < ⟪z, z⟫_ℝ := real_inner_self_pos.mpr hz
  have hzz_eq : ⟪z, z⟫_ℝ = z.ofLp 0 * z.ofLp 0 + z.ofLp 1 * z.ofLp 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  have hlow : ⟪z, z⟫_ℝ ≤ ⟪z, matOp witnessMat2D z⟫_ℝ := by
    rw [hzz_eq, inner_witnessMat2D]
    nlinarith [sq_nonneg (z.ofLp 1)]
  have hhigh : ⟪z, matOp witnessMat2D z⟫_ℝ ≤ 4 * ⟪z, z⟫_ℝ := by
    rw [hzz_eq, inner_witnessMat2D]
    nlinarith [sq_nonneg (z.ofLp 0)]
  rw [quadBB1InvStep_def]
  exact ⟨(one_le_div hzz).mpr hlow, (div_le_iff₀ hzz).mpr hhigh⟩

private lemma witnessMat2D_eigenvalues_exact :
    lambdaMin witnessMat2D_posDef = 1 ∧ lambdaMax witnessMat2D_posDef = 4 := by
  have hA := witnessMat2D_posDef
  have hv_eig : ∀ i : Fin 2,
      quadBB1InvStep witnessMat2D (sortedEigenvectorBasis hA.isHermitian i) =
        sortedEigenvalues hA.isHermitian i := fun i ↦ by
    have hne : sortedEigenvectorBasis hA.isHermitian i ≠ 0 :=
      (sortedEigenvectorBasis hA.isHermitian).orthonormal.ne_zero i
    have hvv : ⟪sortedEigenvectorBasis hA.isHermitian i,
        sortedEigenvectorBasis hA.isHermitian i⟫_ℝ ≠ 0 :=
      (real_inner_self_pos.mpr hne).ne'
    rw [quadBB1InvStep_def, matOp_sortedEigenvectorBasis, inner_smul_right,
      mul_div_cancel_right₀ _ hvv]
  have he0_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    simp at h
  have he0_rq : quadBB1InvStep witnessMat2D (WithLp.toLp 2 ![1, 0]) = 1 := by
    rw [quadBB1InvStep_def, inner_witnessMat2D,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp
  have he1_ne : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0
    simp at h
  have he1_rq : quadBB1InvStep witnessMat2D (WithLp.toLp 2 ![0, 1]) = 4 := by
    rw [quadBB1InvStep_def, inner_witnessMat2D,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp
  have hmin_ge : 1 ≤ lambdaMin hA := by
    rw [lambdaMin_eq_sortedEigenvalues, ← hv_eig ⟨0, by decide⟩]
    exact (witnessMat2D_quadBB1InvStep_bounds
      ((sortedEigenvectorBasis hA.isHermitian).orthonormal.ne_zero _)).1
  have hmin_le : lambdaMin hA ≤ 1 := by
    rw [← he0_rq]
    exact lambdaMin_le_quadBB1InvStep hA he0_ne
  have hmax_le : lambdaMax hA ≤ 4 := by
    rw [lambdaMax_eq_sortedEigenvalues, ← hv_eig ⟨1, by decide⟩]
    exact (witnessMat2D_quadBB1InvStep_bounds
      ((sortedEigenvectorBasis hA.isHermitian).orthonormal.ne_zero _)).2
  have hmax_ge : 4 ≤ lambdaMax hA := by
    rw [← he1_rq]
    exact quadBB1InvStep_le_lambdaMax hA he1_ne
  exact ⟨le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

/-- Joint non-vacuity witness for Algorithm 1 (`quadTBBState`) on `witnessMat2D`: R-linear gradient
convergence, R-linear error convergence, convergence to `quadUniqueMin`, and eventual relative
stopping all hold jointly on `n = 2` for an initial stepsize `β₀ = 2` outside `[λₙ⁻¹, λ₁⁻¹]`. -/
theorem witnessQuadTBBState_props :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let τ : ℕ → ℝ := fun _ ↦ -1
    let st := quadTBBState witnessMat2D b x₀ 2 τ
    Optimization.ConvergesRLinearlyTo (fun k ↦ quadGrad witnessMat2D b (st k).1) 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ (st k).1) (quadUniqueMin witnessMat2D b) ∧
      Tendsto (fun k ↦ (st k).1) atTop (nhds (quadUniqueMin witnessMat2D b)) ∧
      ∀ᶠ k in atTop, quadStoppingPred witnessMat2D b x₀ (fun j ↦ (st j).2) (1 / 10) k := by
  intro b x₀ τ st
  have hβ₀ : (0 : ℝ) < 2 := by norm_num
  exact ⟨quadTBBState_rLinear_convergence_of_nonpos witnessMat2D_posDef b x₀ hβ₀
      (fun _ ↦ by norm_num),
    quadTBBState_err_rLinear_convergence_of_nonpos witnessMat2D_posDef b x₀ hβ₀
      (fun _ ↦ by norm_num),
    quadTBBState_tendsto_uniqueMin_of_nonpos witnessMat2D_posDef b x₀ hβ₀
      (fun _ ↦ by norm_num),
    quadTBBState_stopping_eventually witnessMat2D_posDef b x₀ hβ₀
      (fun _ ↦ by norm_num) (by norm_num)⟩

/-- Joint non-vacuity witness for simple-eigenpair sensitivity (`abb_cos_sandwich_nhds` and
`quadTBBStep_rel_err_bound_nhds`) on `witnessMat2D = diag(1, 4)` at `(1, (1, 0)ᵀ)`. -/
theorem witness_abb_cos_sandwich_nhds :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsSimpleEigenpair witnessMat2D_posDef.isHermitian 1 x ∧
      (∃ C > 0, ∀ᶠ s in nhds x,
        (1 / eigengapMax witnessMat2D_posDef.isHermitian 1) *
            Real.sin (InnerProductGeometry.angle s (matOp witnessMat2D s)) -
          C * Real.tan (InnerProductGeometry.angle s x) ^ 3 ≤
            Real.tan (InnerProductGeometry.angle s x) ∧
        Real.tan (InnerProductGeometry.angle s x) ≤
          (1 / eigengapMin witnessMat2D_posDef.isHermitian 1) *
            Real.sin (InnerProductGeometry.angle s (matOp witnessMat2D s)) +
          C * Real.tan (InnerProductGeometry.angle s x) ^ 3) ∧
      (∃ C > 0, ∀ᶠ s in nhds x,
        |(quadTBBStep witnessMat2D s (-1) - 1⁻¹) / 1⁻¹| ≤
          maxTargetSensitivity witnessMat2D_posDef.isHermitian 1 (-1) *
            Real.tan (InnerProductGeometry.angle s x) ^ 2 +
          C * Real.tan (InnerProductGeometry.angle s x) ^ 4) := by
  intro x
  have hx0 : x ≠ 0 := by
    intro h0
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    simp [x] at h
  have heig : matOp witnessMat2D x = (1 : ℝ) • x := by
    ext i
    have hv := matOp_witnessMat2D_ofLp x
    fin_cases i
    · simpa [x] using hv.1
    · simpa [x] using hv.2
  have hsimple_eig : IsSimpleEigenvalue witnessMat2D_posDef.isHermitian 1 := by
    refine ⟨⟨0, by decide⟩, ?_, fun j hj ↦ ?_⟩
    · rw [← lambdaMin_eq_sortedEigenvalues witnessMat2D_posDef, witnessMat2D_eigenvalues_exact.1]
    · fin_cases j
      · rfl
      · have hmax : sortedEigenvalues witnessMat2D_posDef.isHermitian ⟨1, by decide⟩ = 4 := by
          rw [← lambdaMax_eq_sortedEigenvalues witnessMat2D_posDef,
            witnessMat2D_eigenvalues_exact.2]
        rw [hmax] at hj
        norm_num at hj
  have hx : IsSimpleEigenpair witnessMat2D_posDef.isHermitian 1 x := ⟨hx0, heig, hsimple_eig⟩
  exact ⟨hx, abb_cos_sandwich_nhds witnessMat2D_posDef (by decide) hx,
    quadTBBStep_rel_err_bound_nhds witnessMat2D_posDef hx (by norm_num)⟩

/-- Explicit finite-dimensional counterexamples to the Section 3.5 condition-number monotonicity
assertions (`harmstep.tex:459, 475`):
1. For non-scalar SPD `A = diag(1, 4)` (`λ₁ = 1 < 4 = λₙ`), `τ ↦ κ(A - τ I)` is strictly
   increasing (`StrictMonoOn`), not strictly decreasing (`¬ StrictAntiOn`), on `(-∞, 0]`.
2. For scalar SPD `I₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ)` (`λ₁ = λₙ = 1`), `κ(I₁ - τ I₁) = 1 = κ(I₁)`
   for all `τ ≠ 1`, so strict monotonicity (`StrictAntiOn` on `(-∞, 0]` and `(λₙ, ∞)`) and strict
   reduction `κ(I₁ - τ I₁) < κ(I₁)` (`τ = -1 < 0` at `459`, `τ = 3 > λₙ + λ₁` at `475`) fail. -/
theorem shiftedCondNumber_source_erratum_counterexample :
    (∃ (n : ℕ) (_ : NeZero n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
      lambdaMin hA < lambdaMax hA ∧
        StrictMonoOn (shiftedCondNumber hA) (Set.Iic 0) ∧
        ¬ StrictAntiOn (shiftedCondNumber hA) (Set.Iic 0)) ∧
    (∃ (m : ℕ) (_ : NeZero m) (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.PosDef),
      ((-1 : ℝ) < 0 ∧ ¬ (shiftedCondNumber hB (-1) < B.l2CondNumber)) ∧
        ¬ StrictAntiOn (shiftedCondNumber hB) (Set.Iic 0) ∧
        (lambdaMax hB + lambdaMin hB < 3 ∧
          ¬ (shiftedCondNumber hB 3 < B.l2CondNumber)) ∧
        ¬ StrictAntiOn (shiftedCondNumber hB) (Set.Ioi (lambdaMax hB))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨2, inferInstance, witnessMat2D, witnessMat2D_posDef, ?_, ?_, ?_⟩
    · rw [witnessMat2D_eigenvalues_exact.1, witnessMat2D_eigenvalues_exact.2]
      norm_num
    · refine (shiftedCondNumber_strictMonoOn_Iio witnessMat2D_posDef ?_).mono fun τ hτ ↦ ?_
      · rw [witnessMat2D_eigenvalues_exact.1, witnessMat2D_eigenvalues_exact.2]
        norm_num
      · rw [Set.mem_Iic] at hτ
        rw [Set.mem_Iio, witnessMat2D_eigenvalues_exact.1]
        linarith
    · intro hanti
      have hm1 : (-1 : ℝ) ∈ Set.Iic (0 : ℝ) := by norm_num
      have h0 : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := by norm_num
      have hlt : shiftedCondNumber witnessMat2D_posDef 0 <
          shiftedCondNumber witnessMat2D_posDef (-1) := hanti hm1 h0 (by norm_num)
      have hlt1 : (-1 : ℝ) < lambdaMin witnessMat2D_posDef := by
        rw [witnessMat2D_eigenvalues_exact.1]; norm_num
      have hlt0 : (0 : ℝ) < lambdaMin witnessMat2D_posDef := lambdaMin_pos witnessMat2D_posDef
      rw [shiftedCondNumber_of_lt witnessMat2D_posDef hlt0,
        shiftedCondNumber_of_lt witnessMat2D_posDef hlt1,
        witnessMat2D_eigenvalues_exact.1, witnessMat2D_eigenvalues_exact.2] at hlt
      norm_num at hlt
  · have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_one]
      · rw [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
        exact mul_self_pos.mpr fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
    have he0 : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h0
      have hz := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
      simp at hz
    have hrq : quadBB1InvStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) = 1 := by
      rw [quadBB1InvStep_def]
      have hop : matOp (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1]) =
          WithLp.toLp 2 ![1] := by
        ext i
        simp [matOp_apply, Matrix.toEuclideanLin]
      rw [hop, div_self (real_inner_self_pos.mpr he0).ne']
    have hminmax : lambdaMin h1 = lambdaMax h1 := by
      rw [lambdaMin_eq_sortedEigenvalues, lambdaMax_eq_sortedEigenvalues]
    have hmin_eq : lambdaMin h1 = 1 := by
      have hle : lambdaMin h1 ≤ 1 := hrq ▸ lambdaMin_le_quadBB1InvStep h1 he0
      have hge : 1 ≤ lambdaMin h1 := by
        rw [hminmax, ← hrq]
        exact quadBB1InvStep_le_lambdaMax h1 he0
      exact le_antisymm hle hge
    have hmax_eq : lambdaMax h1 = 1 := hminmax.symm.trans hmin_eq
    have hcond : (1 : Matrix (Fin 1) (Fin 1) ℝ).l2CondNumber = 1 := by
      rw [l2CondNumber_eq_lambdaMax_div_lambdaMin h1, hmin_eq, hmax_eq, div_one]
    have hsc_lt : ∀ {t : ℝ}, t < 1 → shiftedCondNumber h1 t = 1 := fun {t} ht ↦ by
      have ht' : t < lambdaMin h1 := by rw [hmin_eq]; exact ht
      rw [shiftedCondNumber_of_lt h1 ht', hmin_eq, hmax_eq, div_self (sub_ne_zero.mpr ht.ne')]
    have hsc_gt : ∀ {t : ℝ}, 1 < t → shiftedCondNumber h1 t = 1 := fun {t} ht ↦ by
      have ht' : lambdaMax h1 < t := by rw [hmax_eq]; exact ht
      rw [shiftedCondNumber_of_gt h1 ht', hmin_eq, hmax_eq, div_self (sub_ne_zero.mpr ht.ne')]
    refine ⟨1, inferInstance, 1, h1, ?_, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, ?_⟩
      rw [hsc_lt (by norm_num), hcond]
      norm_num
    · intro hanti
      have hlt : shiftedCondNumber h1 0 < shiftedCondNumber h1 (-1) :=
        hanti (by norm_num : (-1 : ℝ) ∈ Set.Iic 0) (by norm_num : (0 : ℝ) ∈ Set.Iic 0) (by norm_num)
      rw [hsc_lt (by norm_num), hsc_lt (by norm_num)] at hlt
      norm_num at hlt
    · refine ⟨by rw [hmax_eq, hmin_eq]; norm_num, ?_⟩
      rw [hsc_gt (by norm_num), hcond]
      norm_num
    · intro hanti
      have hm2 : (2 : ℝ) ∈ Set.Ioi (lambdaMax h1) := by rw [Set.mem_Ioi, hmax_eq]; norm_num
      have hm3 : (3 : ℝ) ∈ Set.Ioi (lambdaMax h1) := by rw [Set.mem_Ioi, hmax_eq]; norm_num
      have hlt : shiftedCondNumber h1 3 < shiftedCondNumber h1 2 := hanti hm2 hm3 (by norm_num)
      rw [hsc_gt (by norm_num), hsc_gt (by norm_num)] at hlt
      norm_num at hlt

end Witnesses

end Papers.arxiv_2202_10213

end
