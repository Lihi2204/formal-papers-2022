module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12707.NumericalEfficiency
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Benchmark Multiobjective Problems and End-to-End Joint Non-Vacuity

This module formalizes Section 8 of Sonntag and Peitz (2022) and provides an intended-domain
joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms: the smooth
convex log-sum-exp multiobjective benchmark (Section 8.1), Witting's nonconvex biobjective
benchmark with its exact Pareto set (Section 8.2), and a strongly convex conflicting quadratic
biobjective problem verifying all standing, domination, fiber-boundedness, constant-step, and
backtracking $\mathcal{O}(k^{-2})$ convergence theorems jointly.

## Main definitions and results

* `Papers.arxiv_2207_12707.logSumExpShiftObj`, `logSumExpObj`, `sum_exp_inner_add_pos`,
  `sum_exp_inner_pos`, `logSumExpShiftGrad`, `hasFDerivAt_logSumExpShiftObj`,
  `hasLipschitzGrad_logSumExpShiftObj_component`, `differentiable_and_gradient_logSumExpShiftObj`,
  `gradient_logSumExpObj`, `convexOn_logSumExpShiftObj`, `convexOn_logSumExpObj`,
  `hasLipschitzGrad_logSumExpShiftObj`, `hasLipschitzGrad_logSumExpObj`,
  `logSumExpObj_benchmark_20_3_50`: strict positivity guarding `Real.log`, exact softmax-weighted
  gradient formula, convexity, uniform global Lipschitz gradient regularity, and the
  $(n, m, p) = (20, 3, 50)$ benchmark specialization.
* `Papers.arxiv_2207_12707.wittingParamObj`, `wittingObj`, `paretoSet_wittingParamObj`,
  `paretoSet_wittingObj`, `weakParetoSet_wittingObj`, `not_convexOn_wittingObj`: Witting's
  nonconvex biobjective problem at $\lambda = 3 / 5$, exact Pareto and weak-Pareto set
  $\{x \in \mathbb{R}^2 \mid x_0 + x_1 = 0\}$, and explicit nonconvexity witness.
* `Papers.arxiv_2207_12707.biobjQuadAnchor`, `biobjQuadObj`, `paretoSet_biobjQuadObj`,
  `joint_nonvacuity_biobjQuadObj`: non-degenerate conflicting quadratic biobjective problem on
  `EuclideanSpace ℝ (Fin 2)` with non-singleton Pareto segment $[-e_0, e_0]$ verifying all standing
  and $\mathcal{O}(k^{-2})$ convergence hypotheses end-to-end.

## Source correspondence

* Section 8.1 and Section 8.2
  (Witting's nonconvex biobjective problem) in `paper_arXiv.tex`
  (`arXiv:2207.12707`).
-/

public section

namespace Papers.arxiv_2207_12707

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Section 8.1: Smooth convex log-sum-exp multiobjective benchmark -/

section LogSumExp

/-- Shifted log-sum-exp multiobjective map `x ↦ (i ↦ log (∑ j, exp (⟪A i j, x⟫_ℝ + b i j)))` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def logSumExpShiftObj {n p m : ℕ} (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  Real.log (∑ j : Fin p, Real.exp (⟪A i j, x⟫_ℝ + b i j))

/-- Unapplied definitional equality for `logSumExpShiftObj`. -/
theorem logSumExpShiftObj_def {n p m : ℕ} (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin p → ℝ) :
    logSumExpShiftObj A b = fun x i ↦ Real.log (∑ j : Fin p, Real.exp (⟪A i j, x⟫_ℝ + b i j)) := by
  rfl

/-- Pointwise evaluation of `logSumExpShiftObj`. -/
@[simp, grind =] theorem logSumExpShiftObj_apply {n p m : ℕ}
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    logSumExpShiftObj A b x i = Real.log (∑ j : Fin p, Real.exp (⟪A i j, x⟫_ℝ + b i j)) := by rfl

/-- Unshifted log-sum-exp multiobjective map `x ↦ (i ↦ log (∑ j, exp ⟪A i j, x⟫_ℝ))`. -/
noncomputable def logSumExpObj {n p m : ℕ} (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  Real.log (∑ j : Fin p, Real.exp ⟪A i j, x⟫_ℝ)

/-- Unapplied definitional equality for `logSumExpObj`. -/
theorem logSumExpObj_def {n p m : ℕ} (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) :
    logSumExpObj A = fun x i ↦ Real.log (∑ j : Fin p, Real.exp ⟪A i j, x⟫_ℝ) := by rfl

/-- Pointwise evaluation of `logSumExpObj`. -/
@[simp, grind =] theorem logSumExpObj_apply {n p m : ℕ}
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    logSumExpObj A x i = Real.log (∑ j : Fin p, Real.exp ⟪A i j, x⟫_ℝ) := by rfl

/-- At zero shift `b = 0`, `logSumExpShiftObj A 0` coincides with `logSumExpObj A`. -/
@[simp] theorem logSumExpShiftObj_zero {n p m : ℕ}
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) :
    logSumExpShiftObj A 0 = logSumExpObj A := by
  ext x i; simp [logSumExpShiftObj_apply, logSumExpObj_apply]

/-- Strict positivity of `∑ j : Fin p, exp (⟪A i j, x⟫_ℝ + b i j)` when `p > 0` (`[NeZero p]`),
guarding `Real.log` away from its nonpositive fallback locus. -/
theorem sum_exp_inner_add_pos {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    0 < ∑ j : Fin p, Real.exp (⟪A i j, x⟫_ℝ + b i j) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Strict positivity of `∑ j : Fin p, exp ⟪A i j, x⟫_ℝ` when `[NeZero p]`. -/
theorem sum_exp_inner_pos {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    0 < ∑ j : Fin p, Real.exp ⟪A i j, x⟫_ℝ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Softmax-weighted gradient map of `logSumExpShiftObj A b`. -/
noncomputable def logSumExpShiftGrad {n p m : ℕ} (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n))
    (b : Fin m → Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin p, (Real.exp (⟪A i j, x⟫_ℝ + b i j) /
    ∑ l : Fin p, Real.exp (⟪A i l, x⟫_ℝ + b i l)) • A i j

/-- Pointwise evaluation of `logSumExpShiftGrad`. -/
@[simp, grind =] theorem logSumExpShiftGrad_apply {n p m : ℕ}
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    logSumExpShiftGrad A b x i = ∑ j : Fin p, (Real.exp (⟪A i j, x⟫_ℝ + b i j) /
      ∑ l : Fin p, Real.exp (⟪A i l, x⟫_ℝ + b i l)) • A i j := by rfl

/-- Fréchet derivative of `logSumExpShiftObj A b · i` represented by `logSumExpShiftGrad`. -/
theorem hasFDerivAt_logSumExpShiftObj {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    HasFDerivAt (fun y ↦ logSumExpShiftObj A b y i)
      (innerSL ℝ (logSumExpShiftGrad A b x i)) x := by
  have hpos := sum_exp_inner_add_pos A b x i
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin p, Real.exp (⟪A i j, y⟫_ℝ + b i j))
      (∑ j : Fin p, Real.exp (⟪A i j, x⟫_ℝ + b i j) • innerSL ℝ (A i j)) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      (((innerSL ℝ (A i j)).hasFDerivAt).add_const (b i j)).exp
  refine (hsum.log hpos.ne').congr_fderiv ?_
  ext v
  simp only [logSumExpShiftGrad_apply, smul_apply, sum_apply, innerSL_apply_apply, sum_inner,
    real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_inner_logSumExpShiftGrad {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ)
    (x d u : EuclideanSpace ℝ (Fin n)) (i : Fin m) (t : ℝ) :
    let w : Fin p → ℝ := fun j ↦ Real.exp (⟪A i j, x + t • d⟫_ℝ + b i j) /
      ∑ l : Fin p, Real.exp (⟪A i l, x + t • d⟫_ℝ + b i l)
    let cBar : ℝ := ∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ
    HasDerivAt (fun τ ↦ ⟪logSumExpShiftGrad A b (x + τ • d) i, u⟫_ℝ)
      (∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) * ⟪A i j, u⟫_ℝ) t := by
  dsimp only
  set e : Fin p → ℝ → ℝ := fun j τ ↦ Real.exp (⟪A i j, x⟫_ℝ + b i j + τ * ⟪A i j, d⟫_ℝ)
  have he_lin : ∀ (j : Fin p) (τ : ℝ),
      Real.exp (⟪A i j, x + τ • d⟫_ℝ + b i j) = e j τ := fun j τ ↦ by
    simp only [e, inner_add_right, real_inner_smul_right]; ring_nf
  have hfn_eq : (fun τ ↦ ⟪logSumExpShiftGrad A b (x + τ • d) i, u⟫_ℝ) =
      fun τ ↦ (∑ j : Fin p, ⟪A i j, u⟫_ℝ * e j τ) / (∑ l : Fin p, e l τ) := by
    ext τ
    simp only [logSumExpShiftGrad_apply, he_lin, sum_inner, real_inner_smul_left, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn_eq]
  have he_deriv : ∀ j : Fin p, HasDerivAt (e j) (e j t * ⟪A i j, d⟫_ℝ) t := fun j ↦ by
    have hlin : HasDerivAt (fun τ ↦ ⟪A i j, x⟫_ℝ + b i j + τ * ⟪A i j, d⟫_ℝ) ⟪A i j, d⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪A i j, d⟫_ℝ).const_add (⟪A i j, x⟫_ℝ + b i j)
    exact (Real.hasDerivAt_exp _).comp t hlin
  have hN : HasDerivAt (fun τ ↦ ∑ j : Fin p, ⟪A i j, u⟫_ℝ * e j τ)
      (∑ j : Fin p, ⟪A i j, u⟫_ℝ * (e j t * ⟪A i j, d⟫_ℝ)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (he_deriv j).const_mul _
  have hS : HasDerivAt (fun τ ↦ ∑ l : Fin p, e l τ) (∑ l : Fin p, e l t * ⟪A i l, d⟫_ℝ) t :=
    HasDerivAt.fun_sum fun l _ ↦ he_deriv l
  set St : ℝ := ∑ l : Fin p, e l t
  have hSt_pos : 0 < St := Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty
  set w : Fin p → ℝ := fun j ↦ e j t / St
  have he_eq : ∀ j : Fin p, e j t = w j * St := fun j ↦ (div_mul_cancel₀ _ hSt_pos.ne').symm
  convert hN.div hS hSt_pos.ne' using 1
  simp only [he_lin _ t]
  change ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - ∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ) * ⟪A i j, u⟫_ℝ = _
  have hnum : ((∑ j : Fin p, ⟪A i j, u⟫_ℝ * (e j t * ⟪A i j, d⟫_ℝ)) * St -
        (∑ j : Fin p, ⟪A i j, u⟫_ℝ * e j t) * (∑ l : Fin p, e l t * ⟪A i l, d⟫_ℝ)) / St ^ 2 =
      (∑ j : Fin p, w j * ⟪A i j, d⟫_ℝ * ⟪A i j, u⟫_ℝ) -
        (∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ) * (∑ j : Fin p, w j * ⟪A i j, u⟫_ℝ) := by
    have h1 : ∑ j : Fin p, ⟪A i j, u⟫_ℝ * (e j t * ⟪A i j, d⟫_ℝ) =
        (∑ j : Fin p, w j * ⟪A i j, d⟫_ℝ * ⟪A i j, u⟫_ℝ) * St := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [he_eq j]; ring
    have h2 : ∑ j : Fin p, ⟪A i j, u⟫_ℝ * e j t = (∑ j : Fin p, w j * ⟪A i j, u⟫_ℝ) * St := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [he_eq j]; ring
    have h3 : ∑ l : Fin p, e l t * ⟪A i l, d⟫_ℝ = (∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ) * St := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [he_eq l]; ring
    rw [h1, h2, h3]; field_simp [hSt_pos.ne']
  rw [hnum]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (_ - ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Componentwise global `HasLipschitzGrad` bound for `logSumExpShiftObj A b · i` with constant
`sup_j ‖A i j‖ ^ 2`. -/
theorem hasLipschitzGrad_logSumExpShiftObj_component {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ) (i : Fin m) :
    TauCeti.HasLipschitzGrad (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A i j‖ ^ 2)
      (fun x ↦ logSumExpShiftObj A b x i) (fun x ↦ logSumExpShiftGrad A b x i) := by
  set Li : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A i j‖ ^ 2
  have hLi_nn : 0 ≤ Li := (sq_nonneg ‖A i 0‖).trans
    (Finset.le_sup' (fun j ↦ ‖A i j‖ ^ 2) (Finset.mem_univ 0))
  refine TauCeti.hasLipschitzGrad_iff.mpr
    ⟨hLi_nn, fun x ↦ hasFDerivAt_logSumExpShiftObj A b x i, fun x y ↦ ?_⟩
  set d := x - y
  set u := logSumExpShiftGrad A b x i - logSumExpShiftGrad A b y i
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0]; positivity
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    simp [u, d, hxy]
  set ψ : ℝ → ℝ := fun τ ↦ ⟪logSumExpShiftGrad A b (y + τ • d) i, u⟫_ℝ
  set ψ' : ℝ → ℝ := fun τ ↦
    let w : Fin p → ℝ := fun j ↦ Real.exp (⟪A i j, y + τ • d⟫_ℝ + b i j) /
      ∑ l : Fin p, Real.exp (⟪A i l, y + τ • d⟫_ℝ + b i l)
    ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - ∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ) * ⟪A i j, u⟫_ℝ
  have hderiv : ∀ τ : ℝ, HasDerivAt ψ (ψ' τ) τ :=
    fun τ ↦ hasDerivAt_inner_logSumExpShiftGrad A b y d u i τ
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun τ _ ↦ (hderiv τ).continuousAt.continuousWithinAt) fun τ _ ↦ hderiv τ
  have hψ_diff : ψ 1 - ψ 0 = ‖u‖ ^ 2 := by
    have hy1 : y + (1 : ℝ) • d = x := by simp [d]
    have hy0 : y + (0 : ℝ) • d = y := by simp
    simp only [ψ, hy1, hy0, ← inner_sub_left]
    exact real_inner_self_eq_norm_sq u
  rw [hψ_diff, sub_zero, div_one] at hslope
  set w : Fin p → ℝ := fun j ↦ Real.exp (⟪A i j, y + ξ • d⟫_ℝ + b i j) /
    ∑ l : Fin p, Real.exp (⟪A i l, y + ξ • d⟫_ℝ + b i l)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦
    div_nonneg (Real.exp_pos _).le (sum_exp_inner_add_pos A b (y + ξ • d) i).le
  have hw_sum : ∑ j : Fin p, w j = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self (sum_exp_inner_add_pos A b (y + ξ • d) i).ne'
  set cBar : ℝ := ∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ
  have hcs_sq : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ j : Fin p, w j * ⟪A i j, v⟫_ℝ ^ 2 ≤ Li * ‖v‖ ^ 2 := fun v ↦ by
    calc ∑ j : Fin p, w j * ⟪A i j, v⟫_ℝ ^ 2
        ≤ ∑ j : Fin p, w j * (Li * ‖v‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn j)
          have h1 : ⟪A i j, v⟫_ℝ ^ 2 ≤ (‖A i j‖ * ‖v‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          have h2 : ‖A i j‖ ^ 2 ≤ Li := Finset.le_sup' (fun l ↦ ‖A i l‖ ^ 2) (Finset.mem_univ j)
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      _ = Li * ‖v‖ ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hvar_le : ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 ≤ Li * ‖d‖ ^ 2 := by
    have hvar_id : ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 =
        (∑ j : Fin p, w j * ⟪A i j, d⟫_ℝ ^ 2) - cBar ^ 2 := by
      have hexp : ∀ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 =
          w j * ⟪A i j, d⟫_ℝ ^ 2 - 2 * cBar * (w j * ⟪A i j, d⟫_ℝ) + w j * cBar ^ 2 :=
        fun _ ↦ by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hw_sum, one_mul, cBar]
      ring
    linarith [hcs_sq d, sq_nonneg cBar]
  have hprod_le : 2 * ‖d‖ * ‖u‖ * ψ' ξ ≤ 2 * ‖d‖ * ‖u‖ * (Li * ‖d‖ * ‖u‖) := by
    have hsum_am : ∑ j : Fin p, 2 * ‖d‖ * ‖u‖ * (w j * (⟪A i j, d⟫_ℝ - cBar) * ⟪A i j, u⟫_ℝ) ≤
        ∑ j : Fin p, (w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 * ‖u‖ ^ 2 +
          w j * ⟪A i j, u⟫_ℝ ^ 2 * ‖d‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg ((⟪A i j, d⟫_ℝ - cBar) * ‖u‖ - ⟪A i j, u⟫_ℝ * ‖d‖), hw_nn j]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_am
    have h1 := mul_le_mul_of_nonneg_right hvar_le (sq_nonneg ‖u‖)
    have h2 := mul_le_mul_of_nonneg_right (hcs_sq u) (sq_nonneg ‖d‖)
    change 2 * ‖d‖ * ‖u‖ * ψ' ξ ≤ _ at hsum_am
    nlinarith
  have hξ_le : ψ' ξ ≤ Li * ‖d‖ * ‖u‖ :=
    le_of_mul_le_mul_left hprod_le (by positivity : 0 < 2 * ‖d‖ * ‖u‖)
  rw [hslope] at hξ_le
  exact le_of_mul_le_mul_right (by nlinarith : ‖u‖ * ‖u‖ ≤ (Li * ‖d‖) * ‖u‖) hu_pos

/-- Differentiability and exact gradient formula for `logSumExpShiftObj A b · i`. -/
theorem differentiable_and_gradient_logSumExpShiftObj {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ) (i : Fin m) :
    Differentiable ℝ (fun x ↦ logSumExpShiftObj A b x i) ∧
      ∀ x, gradient (fun y ↦ logSumExpShiftObj A b y i) x = logSumExpShiftGrad A b x i := by
  have hLip := hasLipschitzGrad_logSumExpShiftObj_component A b i
  exact ⟨fun x ↦ (hLip.hasFDerivAt x).differentiableAt,
    fun x ↦ gradient_eq_of_hasLipschitzGrad hLip x⟩

/-- Differentiability and exact softmax gradient formula for `logSumExpObj A · i`. -/
theorem gradient_logSumExpObj {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Differentiable ℝ (fun x ↦ logSumExpObj A x i) ∧
      ∀ x, gradient (fun y ↦ logSumExpObj A y i) x =
        ∑ j : Fin p, (Real.exp ⟪A i j, x⟫_ℝ / ∑ l : Fin p, Real.exp ⟪A i l, x⟫_ℝ) • A i j := by
  have h := differentiable_and_gradient_logSumExpShiftObj A 0 i
  simp only [logSumExpShiftObj_zero, logSumExpShiftGrad_apply, Pi.zero_apply, add_zero] at h
  exact h

/-- Convexity of each component `x ↦ logSumExpShiftObj A b x i` on `Set.univ`. -/
theorem convexOn_logSumExpShiftObj {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ) (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x ↦ logSumExpShiftObj A b x i) := by
  have hsubgrad : ∀ z y : EuclideanSpace ℝ (Fin n),
      logSumExpShiftObj A b z i + ⟪logSumExpShiftGrad A b z i, y - z⟫_ℝ ≤
        logSumExpShiftObj A b y i := fun z y ↦ by
    set d := y - z
    set φ : ℝ → ℝ := fun τ ↦ logSumExpShiftObj A b (z + τ • d) i
    set ψ : ℝ → ℝ := fun τ ↦ ⟪logSumExpShiftGrad A b (z + τ • d) i, d⟫_ℝ
    have hφ : ∀ τ : ℝ, HasDerivAt φ (ψ τ) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ z + s • d) d τ := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const d).const_add z
      refine ((hasFDerivAt_logSumExpShiftObj A b (z + τ • d) i).comp_hasDerivAt
        τ hlin).congr_deriv ?_
      simp only [ψ, innerSL_apply_apply]
    have hψ_mono : Monotone ψ := by
      refine monotone_of_deriv_nonneg
        (fun τ ↦ (hasDerivAt_inner_logSumExpShiftGrad A b z d d i τ).differentiableAt)
        fun τ ↦ ?_
      have hd := hasDerivAt_inner_logSumExpShiftGrad A b z d d i τ
      rw [hd.deriv]
      set w : Fin p → ℝ := fun j ↦ Real.exp (⟪A i j, z + τ • d⟫_ℝ + b i j) /
        ∑ l : Fin p, Real.exp (⟪A i l, z + τ • d⟫_ℝ + b i l)
      set cBar : ℝ := ∑ l : Fin p, w l * ⟪A i l, d⟫_ℝ
      have hw_nn : ∀ j, 0 ≤ w j := fun j ↦
        div_nonneg (Real.exp_pos _).le (sum_exp_inner_add_pos A b (z + τ • d) i).le
      have hw_sum : ∑ j : Fin p, w j = 1 := by
        simp only [w, ← Finset.sum_div]
        exact div_self (sum_exp_inner_add_pos A b (z + τ • d) i).ne'
      have hid : ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) * ⟪A i j, d⟫_ℝ =
          ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 := by
        have hzero : ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) * cBar = 0 := by
          simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum,
            one_mul, cBar]
          ring
        have hpt : ∀ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) ^ 2 =
            w j * (⟪A i j, d⟫_ℝ - cBar) * ⟪A i j, d⟫_ℝ -
              w j * (⟪A i j, d⟫_ℝ - cBar) * cBar := fun _ ↦ by ring
        simp only [hpt, Finset.sum_sub_distrib, hzero, sub_zero]
      change 0 ≤ ∑ j : Fin p, w j * (⟪A i j, d⟫_ℝ - cBar) * ⟪A i j, d⟫_ℝ
      rw [hid]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ zero_lt_one
      (fun τ _ ↦ (hφ τ).continuousAt.continuousWithinAt) fun τ _ ↦ hφ τ
    have h0ξ : ψ 0 ≤ ψ ξ := hψ_mono hξ.1.le
    have hφ1 : φ 1 = logSumExpShiftObj A b y i := by simp [φ, d]
    have hφ0 : φ 0 = logSumExpShiftObj A b z i := by simp [φ]
    have hψ0 : ψ 0 = ⟪logSumExpShiftGrad A b z i, y - z⟫_ℝ := by simp [ψ, d]
    rw [hφ1, hφ0, sub_zero, div_one] at hslope
    linarith
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  set z := a • x + c • y
  have h1 := mul_le_mul_of_nonneg_left (hsubgrad z x) ha
  have h2 := mul_le_mul_of_nonneg_left (hsubgrad z y) hc
  have hzero : a • (x - z) + c • (y - z) = 0 := by
    simp only [z]
    calc a • (x - (a • x + c • y)) + c • (y - (a • x + c • y))
        = (a * (1 - (a + c))) • x + (c * (1 - (a + c))) • y := by module
      _ = 0 := by rw [hac, sub_self, mul_zero, mul_zero, zero_smul, zero_smul, add_zero]
  have hin : a * ⟪logSumExpShiftGrad A b z i, x - z⟫_ℝ +
      c * ⟪logSumExpShiftGrad A b z i, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  change logSumExpShiftObj A b z i ≤
    a * logSumExpShiftObj A b x i + c * logSumExpShiftObj A b y i
  have hadd : (a + c) * logSumExpShiftObj A b z i ≤
      a * logSumExpShiftObj A b x i + c * logSumExpShiftObj A b y i := by linarith
  rwa [hac, one_mul] at hadd

/-- Convexity of each component `x ↦ logSumExpObj A x i` on `Set.univ`. -/
theorem convexOn_logSumExpObj {n p m : ℕ} [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x ↦ logSumExpObj A x i) := by
  simpa only [logSumExpShiftObj_zero] using convexOn_logSumExpShiftObj A 0 i

/-- Uniform global `HasLipschitzGrad` bound `sup_i sup_j ‖A i j‖ ^ 2` across all components of
`logSumExpShiftObj A b`. -/
theorem hasLipschitzGrad_logSumExpShiftObj {n p m : ℕ} [NeZero m] [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin m → Fin p → ℝ) (i : Fin m) :
    TauCeti.HasLipschitzGrad
      (Finset.univ.sup' Finset.univ_nonempty fun l ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A l j‖ ^ 2)
      (fun x ↦ logSumExpShiftObj A b x i)
      (gradient (fun x ↦ logSumExpShiftObj A b x i)) := by
  have hcomp := hasLipschitzGrad_logSumExpShiftObj_component A b i
  have hg_eq : gradient (fun x ↦ logSumExpShiftObj A b x i) =
      fun x ↦ logSumExpShiftGrad A b x i :=
    funext (differentiable_and_gradient_logSumExpShiftObj A b i).2
  rw [hg_eq]
  rcases TauCeti.hasLipschitzGrad_iff.mp hcomp with ⟨hLi_nn, hfderiv, hlip⟩
  have hLi_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A i j‖ ^ 2) ≤
      Finset.univ.sup' Finset.univ_nonempty fun l ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A l j‖ ^ 2 :=
    Finset.le_sup' (fun l ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A l j‖ ^ 2)
      (Finset.mem_univ i)
  exact TauCeti.hasLipschitzGrad_iff.mpr ⟨hLi_nn.trans hLi_le, hfderiv, fun x y ↦
    (hlip x y).trans (mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _))⟩

/-- Uniform global `HasLipschitzGrad` bound across all components of `logSumExpObj A`. -/
theorem hasLipschitzGrad_logSumExpObj {n p m : ℕ} [NeZero m] [NeZero p]
    (A : Fin m → Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    TauCeti.HasLipschitzGrad
      (Finset.univ.sup' Finset.univ_nonempty fun l ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖A l j‖ ^ 2)
      (fun x ↦ logSumExpObj A x i)
      (gradient (fun x ↦ logSumExpObj A x i)) := by
  simpa only [logSumExpShiftObj_zero] using hasLipschitzGrad_logSumExpShiftObj A 0 i

/-- Concrete `(n, m, p) = (20, 3, 50)` benchmark specialization of `logSumExpObj`, confirming
positivity, convexity, global Lipschitz gradient, and bounded-set Lipschitz regularity. -/
theorem logSumExpObj_benchmark_20_3_50
    (A : Fin 3 → Fin 50 → EuclideanSpace ℝ (Fin 20)) :
    (∀ (x : EuclideanSpace ℝ (Fin 20)) (i : Fin 3), 0 < ∑ j : Fin 50, Real.exp ⟪A i j, x⟫_ℝ) ∧
    (∀ i : Fin 3, ConvexOn ℝ Set.univ (fun x ↦ logSumExpObj A x i)) ∧
    HasBoundedSetLipschitzGrad (logSumExpObj A) ∧
    ∃ L ≥ 0, ∀ i : Fin 3,
      TauCeti.HasLipschitzGrad L (fun x ↦ logSumExpObj A x i)
        (gradient (fun x ↦ logSumExpObj A x i)) := by
  have hL : ∀ i : Fin 3, _ := hasLipschitzGrad_logSumExpObj A
  exact ⟨sum_exp_inner_pos A, convexOn_logSumExpObj A,
    hasBoundedSetLipschitzGrad_of_hasLipschitzGrad hL,
    _, (TauCeti.hasLipschitzGrad_iff.mp (hL 0)).1, hL⟩

end LogSumExp

/-! ### Section 8.2: Witting's nonconvex biobjective benchmark -/

section WittingExample

/-- Parametric Witting biobjective map on `EuclideanSpace ℝ (Fin 2)` with parameter `lam : ℝ`. -/
noncomputable def wittingParamObj (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ
  | 0 => (1 / 2 : ℝ) * (Real.sqrt (1 + (x 0 + x 1) ^ 2) +
          Real.sqrt (1 + (x 0 - x 1) ^ 2) + x 0 - x 1) +
        lam * Real.exp (-((x 0 - x 1) ^ 2))
  | 1 => (1 / 2 : ℝ) * (Real.sqrt (1 + (x 0 + x 1) ^ 2) +
          Real.sqrt (1 + (x 0 - x 1) ^ 2) - x 0 + x 1) +
        lam * Real.exp (-((x 0 - x 1) ^ 2))

/-- First component of `wittingParamObj`. -/
@[simp, grind =] theorem wittingParamObj_zero (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wittingParamObj lam x 0 =
      (1 / 2 : ℝ) * (Real.sqrt (1 + (x 0 + x 1) ^ 2) +
        Real.sqrt (1 + (x 0 - x 1) ^ 2) + x 0 - x 1) +
      lam * Real.exp (-((x 0 - x 1) ^ 2)) := by rfl

/-- Second component of `wittingParamObj`. -/
@[simp, grind =] theorem wittingParamObj_one (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wittingParamObj lam x 1 =
      (1 / 2 : ℝ) * (Real.sqrt (1 + (x 0 + x 1) ^ 2) +
        Real.sqrt (1 + (x 0 - x 1) ^ 2) - x 0 + x 1) +
      lam * Real.exp (-((x 0 - x 1) ^ 2)) := by rfl

/-- Witting's nonconvex biobjective test problem at `λ = 3 / 5` (`0.6`). -/
noncomputable abbrev wittingObj : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
  wittingParamObj (3 / 5 : ℝ)

private noncomputable def wittingAuxPsi (lam v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (1 + v ^ 2) + v) + lam * Real.exp (-(v ^ 2))

private lemma strictMono_wittingAuxPsi {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    StrictMono (wittingAuxPsi lam) := by
  rcases hlam with ⟨hlam0, hlam1⟩
  have hderiv : ∀ v : ℝ, HasDerivAt (wittingAuxPsi lam)
      ((1 / 2 : ℝ) * (v / Real.sqrt (1 + v ^ 2) + 1) - 2 * lam * v * Real.exp (-(v ^ 2))) v :=
    fun v ↦ by
      have hv_pos : (0 : ℝ) < 1 + v ^ 2 := by positivity
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * v) v := by
        simpa using ((hasDerivAt_pow 2 v).const_add 1)
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
          (v / Real.sqrt (1 + v ^ 2)) v := by
        refine (hsq.sqrt hv_pos.ne').congr_deriv ?_
        have hsr : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
        field_simp [hsr]
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
          (Real.exp (-(v ^ 2)) * -(2 * v)) v := by
        refine ((hasDerivAt_pow 2 v).fun_neg.exp).congr_deriv ?_
        simp
      have hlin := ((hsqrt.fun_add (hasDerivAt_id v)).const_mul (1 / 2 : ℝ)).fun_add
        (hexp.const_mul lam)
      refine hlin.congr_deriv ?_
      ring
  refine strictMono_of_deriv_pos fun v ↦ ?_
  rw [(hderiv v).deriv]
  have hv1_pos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hsr_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr hv1_pos
  have hsr_sq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hv1_pos.le
  rcases le_or_gt v 0 with hv_le0 | hv_pos
  · have hlt : -v < Real.sqrt (1 + v ^ 2) := by nlinarith
    have hdiv : -1 < v / Real.sqrt (1 + v ^ 2) := (lt_div_iff₀ hsr_pos).mpr (by linarith)
    have hexp_term : 0 ≤ -2 * lam * v * Real.exp (-(v ^ 2)) :=
      mul_nonneg (by nlinarith) (Real.exp_pos _).le
    linarith
  · rcases le_or_gt v (2 / 5 : ℝ) with hv_mid | hv_hi
    · have hdiv_pos : 0 < v / Real.sqrt (1 + v ^ 2) := div_pos hv_pos hsr_pos
      have hexp_le1 : Real.exp (-(v ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hprod : 2 * lam * v * Real.exp (-(v ^ 2)) ≤ 12 / 25 := by
        calc 2 * lam * v * Real.exp (-(v ^ 2))
            ≤ 2 * lam * v * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ ≤ 12 / 25 := by nlinarith
      linarith
    · have hlt : Real.sqrt (1 + v ^ 2) < 3 * v := by nlinarith
      have hdiv : (1 / 3 : ℝ) < v / Real.sqrt (1 + v ^ 2) :=
        (div_lt_div_iff₀ (by norm_num) hsr_pos).mpr (by linarith)
      have hexp_inv : (1 + v ^ 2) * Real.exp (-(v ^ 2)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v ^ 2))
          (Real.exp_pos (-(v ^ 2))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
        linarith
      have hv_am : 2 * v * Real.exp (-(v ^ 2)) ≤ 1 := by
        have h2v : 2 * v ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
        exact (mul_le_mul_of_nonneg_right h2v (Real.exp_pos _).le).trans hexp_inv
      have hprod : 2 * lam * v * Real.exp (-(v ^ 2)) ≤ 3 / 5 := by
        calc 2 * lam * v * Real.exp (-(v ^ 2))
            = lam * (2 * v * Real.exp (-(v ^ 2))) := by ring
          _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hv_am hlam0
          _ ≤ 3 / 5 := by linarith
      linarith

/-- Exact Pareto and weak-Pareto set characterization `{x | x 0 + x 1 = 0}` for
`wittingParamObj lam` throughout `lam ∈ Set.Icc 0 (3 / 5)`. -/
theorem paretoSet_wittingParamObj {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    Multiobjective.paretoSet Set.univ (wittingParamObj lam) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} ∧
    Multiobjective.weakParetoSet Set.univ (wittingParamObj lam) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  have hmono := strictMono_wittingAuxPsi hlam
  have hdecomp0 : ∀ z : EuclideanSpace ℝ (Fin 2), wittingParamObj lam z 0 =
      (1 / 2 : ℝ) * Real.sqrt (1 + (z 0 + z 1) ^ 2) + wittingAuxPsi lam (z 0 - z 1) :=
    fun z ↦ by simp only [wittingParamObj_zero, wittingAuxPsi]; ring
  have hdecomp1 : ∀ z : EuclideanSpace ℝ (Fin 2), wittingParamObj lam z 1 =
      (1 / 2 : ℝ) * Real.sqrt (1 + (z 0 + z 1) ^ 2) + wittingAuxPsi lam (-(z 0 - z 1)) :=
    fun z ↦ by simp only [wittingParamObj_one, wittingAuxPsi, even_two.neg_pow]; ring
  have hsub1 : {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} ⊆
      Multiobjective.paretoSet Set.univ (wittingParamObj lam) := by
    intro x hx
    change x 0 + x 1 = 0 at hx
    refine Multiobjective.mem_paretoSet_iff.mpr
      (Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨Set.mem_univ x, fun y _ hle ↦ ?_⟩)
    have h0 := hle 0; have h1 := hle 1
    rw [hdecomp0 y, hdecomp0 x, hx] at h0
    rw [hdecomp1 y, hdecomp1 x, hx] at h1
    have hsr_x : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsr_x] at h0 h1
    have hsr_y : 1 ≤ Real.sqrt (1 + (y 0 + y 1) ^ 2) := by
      have hs := Real.sqrt_le_sqrt
        (show (1 : ℝ) ≤ 1 + (y 0 + y 1) ^ 2 by nlinarith [sq_nonneg (y 0 + y 1)])
      rwa [Real.sqrt_one] at hs
    have hv_le : y 0 - y 1 ≤ x 0 - x 1 := hmono.le_iff_le.mp (by linarith)
    have hv_ge : -(y 0 - y 1) ≤ -(x 0 - x 1) := hmono.le_iff_le.mp (by linarith)
    have hv_eq : y 0 - y 1 = x 0 - x 1 := by linarith
    rw [hv_eq] at h0
    have hsr_eq1 : Real.sqrt (1 + (y 0 + y 1) ^ 2) ≤ 1 := by linarith
    have hy_sum_sq : 1 + (y 0 + y 1) ^ 2 ≤ 1 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + (y 0 + y 1) ^ 2)
      nlinarith [Real.sqrt_nonneg (1 + (y 0 + y 1) ^ 2)]
    have hy_sum : y 0 + y 1 = 0 := by nlinarith
    have hyx : y = x := by
      ext j; fin_cases j
      · change y 0 = x 0; linarith
      · change y 1 = x 1; linarith
    rw [hyx]
  have hsub2 : Multiobjective.weakParetoSet Set.univ (wittingParamObj lam) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
    intro x hx
    change x 0 + x 1 = 0
    by_contra hne
    rcases Multiobjective.isWeaklyEfficient_iff.mp (Multiobjective.mem_weakParetoSet_iff.mp hx)
      with ⟨_, hndom⟩
    set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(x 0 - x 1) / 2, -(x 0 - x 1) / 2]
    have hy0 : y 0 = (x 0 - x 1) / 2 := rfl
    have hy1 : y 1 = -(x 0 - x 1) / 2 := rfl
    have hy_sum : y 0 + y 1 = 0 := by rw [hy0, hy1]; ring
    have hy_diff : y 0 - y 1 = x 0 - x 1 := by rw [hy0, hy1]; ring
    have hsr_lt : Real.sqrt (1 + (y 0 + y 1) ^ 2) < Real.sqrt (1 + (x 0 + x 1) ^ 2) := by
      rw [hy_sum]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      nlinarith [sq_pos_iff.mpr hne]
    refine hndom y (Set.mem_univ y) (Multiobjective.stronglyDominates_iff.mpr fun j ↦ ?_)
    fin_cases j
    · change wittingParamObj lam y 0 < wittingParamObj lam x 0
      rw [hdecomp0 y, hdecomp0 x, hy_diff]; linarith
    · change wittingParamObj lam y 1 < wittingParamObj lam x 1
      rw [hdecomp1 y, hdecomp1 x, hy_diff]; linarith
  have hsub_pw := Multiobjective.paretoSet_subset_weakParetoSet Set.univ (wittingParamObj lam)
  exact ⟨Set.Subset.antisymm (hsub_pw.trans hsub2) hsub1,
    Set.Subset.antisymm hsub2 (hsub1.trans hsub_pw)⟩

/-- Exact Pareto set `{x | x 0 + x 1 = 0}` for Witting's benchmark `wittingObj` (`λ = 3 / 5`). -/
theorem paretoSet_wittingObj :
    Multiobjective.paretoSet Set.univ wittingObj =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} :=
  (paretoSet_wittingParamObj ⟨by norm_num, by norm_num⟩).1

/-- Exact weak-Pareto set `{x | x 0 + x 1 = 0}` for Witting's benchmark `wittingObj`. -/
theorem weakParetoSet_wittingObj :
    Multiobjective.weakParetoSet Set.univ wittingObj =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} :=
  (paretoSet_wittingParamObj ⟨by norm_num, by norm_num⟩).2

/-- Explicit nonconvexity of both components of `wittingObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_wittingObj (i : Fin 2) :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ wittingObj x i) := by
  intro hconv
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -(1 / 2 : ℝ)]
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = 0 := by
    ext j; fin_cases j <;> simp [u, w]
  have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ w) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  have hsr2 : Real.sqrt 2 < 3 / 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos (-1)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have hu0 : u 0 = 1 / 2 := rfl
  have hu1 : u 1 = -(1 / 2) := rfl
  have hw0 : w 0 = -(1 / 2) := rfl
  have hw1 : w 1 = 1 / 2 := rfl
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have hz1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  fin_cases i
  · change wittingParamObj (3 / 5 : ℝ) 0 0 ≤
      (1 / 2 : ℝ) * wittingParamObj (3 / 5 : ℝ) u 0 +
        (1 / 2 : ℝ) * wittingParamObj (3 / 5 : ℝ) w 0 at hineq
    rw [wittingParamObj_zero, wittingParamObj_zero, wittingParamObj_zero,
      hu0, hu1, hw0, hw1, hz0, hz1] at hineq
    norm_num at hineq
    linarith
  · change wittingParamObj (3 / 5 : ℝ) 0 1 ≤
      (1 / 2 : ℝ) * wittingParamObj (3 / 5 : ℝ) u 1 +
        (1 / 2 : ℝ) * wittingParamObj (3 / 5 : ℝ) w 1 at hineq
    rw [wittingParamObj_one, wittingParamObj_one, wittingParamObj_one,
      hu0, hu1, hw0, hw1, hz0, hz1] at hineq
    norm_num at hineq
    linarith

end WittingExample

/-! ### Intended-domain joint non-vacuity on `EuclideanSpace ℝ (Fin 2)` -/

section JointNonVacuity

/-- Unit horizontal anchor `e₀ = (1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def biobjQuadAnchor : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Conflicting strongly convex quadratic biobjective map
`x ↦ ![(1 / 2) * ‖x - e₀‖ ^ 2, (1 / 2) * ‖x + e₀‖ ^ 2]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def biobjQuadObj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ
  | 0 => (1 / 2 : ℝ) * ‖x - biobjQuadAnchor‖ ^ 2
  | 1 => (1 / 2 : ℝ) * ‖x + biobjQuadAnchor‖ ^ 2

/-- First component of `biobjQuadObj`. -/
@[simp, grind =] theorem biobjQuadObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    biobjQuadObj x 0 = (1 / 2 : ℝ) * ‖x - biobjQuadAnchor‖ ^ 2 := by rfl

/-- Second component of `biobjQuadObj`. -/
@[simp, grind =] theorem biobjQuadObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    biobjQuadObj x 1 = (1 / 2 : ℝ) * ‖x + biobjQuadAnchor‖ ^ 2 := by rfl

private lemma biobjQuadObj_coord (x : EuclideanSpace ℝ (Fin 2)) :
    biobjQuadObj x 0 = (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + x 1 ^ 2) ∧
    biobjQuadObj x 1 = (1 / 2 : ℝ) * ((x 0 + 1) ^ 2 + x 1 ^ 2) := by
  have hAnchor0 : biobjQuadAnchor 0 = 1 := rfl
  have hAnchor1 : biobjQuadAnchor 1 = 0 := rfl
  constructor
  · rw [biobjQuadObj_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hAnchor0, hAnchor1]
  · rw [biobjQuadObj_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hAnchor0, hAnchor1]

private lemma half_norm_sub_sq_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (fun x ↦ x - c) ∧
    StrongConvexOn Set.univ 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) ∧
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  have hLip : TauCeti.HasLipschitzGrad 1
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (fun x ↦ x - c) := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hf := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)).comp x
        ((hasFDerivAt_id x).sub_const c)
      have hfn : (fun y : E ↦ ‖y - c‖ ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2 := by
        ext y; ring
      convert hf using 1
      · exact hfn.symm
      · ext v; simp
    · rw [one_mul]; exact le_of_eq (by congr 1; abel)
  have hStrong : StrongConvexOn Set.univ 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
    rw [Multiobjective.strongConvexOn_iff_convex_sub_half_norm_sq]
    have hlin : (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ -⟪x, c⟫_ℝ + (1 / 2 : ℝ) * ‖c‖ ^ 2 := by
      ext x; rw [norm_sub_sq_real]; ring
    rw [hlin]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    nlinarith [hab]
  have hConv : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hsub : ∀ w : E, (1 / 2 : ℝ) * ‖z - c‖ ^ 2 + ⟪z - c, w - z⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖w - c‖ ^ 2 := fun w ↦ by
      have hid : (1 / 2 : ℝ) * ‖w - c‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖z - c‖ ^ 2 + ⟪z - c, w - z⟫_ℝ) = (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
        have hwz : w - c = (z - c) + (w - z) := by abel
        rw [hwz, norm_add_sq_real]; ring
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖w - z‖ ^ 2 by positivity]
    have h1 := mul_le_mul_of_nonneg_left (hsub x) ha
    have h2 := mul_le_mul_of_nonneg_left (hsub y) hb
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      simp only [z]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (a * (1 - (a + b))) • x + (b * (1 - (a + b))) • y := by module
        _ = 0 := by rw [hab, sub_self, mul_zero, mul_zero, zero_smul, zero_smul, add_zero]
    have hin : a * ⟪z - c, x - z⟫_ℝ + b * ⟪z - c, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
        inner_zero_right]
    change (1 / 2 : ℝ) * ‖z - c‖ ^ 2 ≤ a * ((1 / 2 : ℝ) * ‖x - c‖ ^ 2) +
      b * ((1 / 2 : ℝ) * ‖y - c‖ ^ 2)
    nlinarith
  exact ⟨hLip, hStrong, hConv⟩

/-- Exact characterization `paretoSet = weakParetoSet = paretoCriticalSet = segment ℝ (-e₀) e₀`
(a non-singleton compact segment) for `biobjQuadObj`. -/
theorem paretoSet_biobjQuadObj :
    Multiobjective.paretoSet Set.univ biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor ∧
    Multiobjective.weakParetoSet Set.univ biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor ∧
    Multiobjective.paretoCriticalSet biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor ∧
    -biobjQuadAnchor ∈ Multiobjective.paretoSet Set.univ biobjQuadObj ∧
    biobjQuadAnchor ∈ Multiobjective.paretoSet Set.univ biobjQuadObj ∧
    -biobjQuadAnchor ≠ biobjQuadAnchor := by
  have hseg_eq : segment ℝ (-biobjQuadAnchor) biobjQuadAnchor =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} := by
    ext x; rw [segment_eq_image]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hx0 : ((1 - t) • -biobjQuadAnchor + t • biobjQuadAnchor) 0 = 2 * t - 1 := by
        change (1 - t) * -(1 : ℝ) + t * 1 = 2 * t - 1; ring
      have hx1 : ((1 - t) • -biobjQuadAnchor + t • biobjQuadAnchor) 1 = 0 := by
        change (1 - t) * -(0 : ℝ) + t * 0 = 0; ring
      exact ⟨⟨by linarith, by linarith⟩, hx1⟩
    · rintro ⟨⟨hx_lo, hx_hi⟩, hx1⟩
      refine ⟨(1 + x 0) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext j; fin_cases j
      · change (1 - (1 + x 0) / 2) * -(1 : ℝ) + (1 + x 0) / 2 * 1 = x 0; ring
      · change (1 - (1 + x 0) / 2) * -(0 : ℝ) + (1 + x 0) / 2 * 0 = x 1; linarith
  have hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ biobjQuadObj y i) := fun i ↦ by
    fin_cases i
    · exact (half_norm_sub_sq_props biobjQuadAnchor).2.2
    · simpa [sub_neg_eq_add] using (half_norm_sub_sq_props (-biobjQuadAnchor)).2.2
  have hdiff : ∀ i, Differentiable ℝ (fun y ↦ biobjQuadObj y i) := fun i ↦ by
    fin_cases i
    · exact fun y ↦ ((half_norm_sub_sq_props biobjQuadAnchor).1.hasFDerivAt y).differentiableAt
    · exact fun y ↦ by
        simpa [sub_neg_eq_add] using
          ((half_norm_sub_sq_props (-biobjQuadAnchor)).1.hasFDerivAt y).differentiableAt
  have hg0 : ∀ y, gradient (fun z ↦ biobjQuadObj z 0) y = y - biobjQuadAnchor :=
    gradient_eq_of_hasLipschitzGrad (half_norm_sub_sq_props biobjQuadAnchor).1
  have hg1 : ∀ y, gradient (fun z ↦ biobjQuadObj z 1) y = y + biobjQuadAnchor := by
    have hL : TauCeti.HasLipschitzGrad 1 (fun z ↦ biobjQuadObj z 1) (fun z ↦ z + biobjQuadAnchor) :=
      by simpa [sub_neg_eq_add] using (half_norm_sub_sq_props (-biobjQuadAnchor)).1
    exact gradient_eq_of_hasLipschitzGrad hL
  have hpw_eq := paretoSet_subset_weakParetoSet_and_eq_paretoCriticalSet hconv hdiff
  have hsub1 : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} ⊆
      Multiobjective.paretoSet Set.univ biobjQuadObj := by
    rintro x ⟨⟨hx_lo, hx_hi⟩, hx1⟩
    refine Multiobjective.mem_paretoSet_iff.mpr
      (Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨Set.mem_univ x, fun y _ hle ↦ ?_⟩)
    have h0 := hle 0; have h1 := hle 1
    rw [(biobjQuadObj_coord y).1, (biobjQuadObj_coord x).1, hx1] at h0
    rw [(biobjQuadObj_coord y).2, (biobjQuadObj_coord x).2, hx1] at h1
    have hcomb : (y 0 - x 0) ^ 2 + y 1 ^ 2 ≤ 0 := by
      have hid : (y 0 - x 0) ^ 2 + y 1 ^ 2 =
          (1 + x 0) * ((1 / 2 : ℝ) * ((y 0 - 1) ^ 2 + y 1 ^ 2) -
              (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + 0 ^ 2)) +
            (1 - x 0) * ((1 / 2 : ℝ) * ((y 0 + 1) ^ 2 + y 1 ^ 2) -
              (1 / 2 : ℝ) * ((x 0 + 1) ^ 2 + 0 ^ 2)) := by ring
      rw [hid]; nlinarith
    have hyx : y = x := by
      ext j; fin_cases j
      · change y 0 = x 0; nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1)]
      · change y 1 = x 1; nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1)]
    rw [hyx]
  have hsub2 : Multiobjective.paretoCriticalSet biobjQuadObj ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} := by
    intro x hx
    have hzero := (zero_mem_gradHull_iff_isParetoCritical (J := biobjQuadObj) (x := x)).mpr
      (Multiobjective.mem_paretoCriticalSet_iff.mp hx)
    rcases mem_gradHull_iff_simplex.mp hzero with ⟨θ, hθ, hsum⟩
    rcases mem_unitSimplex_iff.mp hθ with ⟨hθ0, hθ1⟩
    rw [Fin.sum_univ_two] at hθ1 hsum
    rw [hg0 x, hg1 x] at hsum
    have hc0 : θ 0 * (x 0 - 1) + θ 1 * (x 0 + 1) = 0 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
      simp [biobjQuadAnchor] at h0; linarith
    have hc1 : θ 0 * x 1 + θ 1 * x 1 = 0 := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
      simp [biobjQuadAnchor] at h1; linarith
    have hx0_eq : x 0 = θ 0 - θ 1 := by
      calc x 0 = (θ 0 + θ 1) * x 0 := by rw [hθ1, one_mul]
        _ = θ 0 - θ 1 := by linarith
    have hx1_eq : x 1 = 0 := by
      calc x 1 = (θ 0 + θ 1) * x 1 := by rw [hθ1, one_mul]
        _ = 0 := by linarith
    exact ⟨⟨by linarith [hθ0 0, hθ0 1], by linarith [hθ0 0, hθ0 1]⟩, hx1_eq⟩
  have hP_eq : Multiobjective.paretoSet Set.univ biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor := by
    rw [hseg_eq]
    exact Set.Subset.antisymm (hpw_eq.1.trans (hpw_eq.2 ▸ hsub2)) hsub1
  have hW_eq : Multiobjective.weakParetoSet Set.univ biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor := by
    rw [hseg_eq]
    exact Set.Subset.antisymm (hpw_eq.2 ▸ hsub2) (hsub1.trans hpw_eq.1)
  have hC_eq : Multiobjective.paretoCriticalSet biobjQuadObj =
      segment ℝ (-biobjQuadAnchor) biobjQuadAnchor := hpw_eq.2.symm.trans hW_eq
  have hne : -biobjQuadAnchor ≠ biobjQuadAnchor := by
    intro heq
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    change -(1 : ℝ) = 1 at this
    norm_num at this
  exact ⟨hP_eq, hW_eq, hC_eq, hP_eq ▸ left_mem_segment ℝ _ _, hP_eq ▸ right_mem_segment ℝ _ _, hne⟩

/-- Intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with genuine
multiobjective conflict (`paretoSet = segment ℝ (-e₀) e₀` non-singleton) and non-optimal initial
state `x₀ = (0, 2)`, verifying all standing, sublevel-domination, fiber-boundedness, constant-step,
and backtracking `O(k⁻²)` merit-convergence hypotheses jointly end-to-end. -/
theorem joint_nonvacuity_biobjQuadObj :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    x₀ ∉ Multiobjective.weakParetoSet Set.univ biobjQuadObj ∧
    Multiobjective.IsStronglyConvexMap Set.univ biobjQuadObj ∧
    (∀ i, ConvexOn ℝ Set.univ (fun y ↦ biobjQuadObj y i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 1 (fun y ↦ biobjQuadObj y i)
      (gradient (fun y ↦ biobjQuadObj y i))) ∧
    HasBoundedSetLipschitzGrad biobjQuadObj ∧
    (∀ y ∈ objSublevelSet biobjQuadObj x₀,
      ∃ xStar ∈ optSublevelSet biobjQuadObj x₀, ∀ i, biobjQuadObj xStar i ≤ biobjQuadObj y i) ∧
    (∃ B ≥ 0, ∀ xStar ∈ optSublevelSet biobjQuadObj x₀,
      Metric.infDist x₀ (biobjQuadObj ⁻¹' {biobjQuadObj xStar}) ≤ B) ∧
    (∃ R ≥ 0, ∀ k : ℕ,
      mopMerit biobjQuadObj (accGradSeq biobjQuadObj 1 x₀ k) ≤
        ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      (⨆ z, sigmaSeq biobjQuadObj (accGradSeq biobjQuadObj 1 x₀) k z) ≤ R / ((k : ℝ) + 1) ^ 2) ∧
    (∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ : ℕ → Fin 2 → ℝ) (sSeq : ℕ → ℝ) (R : ℝ),
      x 0 = x₀ ∧ IsBacktrackAccMOGSeq biobjQuadObj (1 / 2) 4 x θ sSeq ∧ 0 ≤ R ∧
      ∀ k : ℕ,
        mopMerit biobjQuadObj (x k) ≤ ((R / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
        (⨆ z, sigmaSeq biobjQuadObj x k z) ≤ R / ((k : ℝ) + 1) ^ 2) := by
  intro x₀
  rcases paretoSet_biobjQuadObj with ⟨hP_eq, hW_eq, _, _, _, _⟩
  have hx₀_not : x₀ ∉ Multiobjective.weakParetoSet Set.univ biobjQuadObj := by
    rw [hW_eq, segment_eq_image]
    rintro ⟨t, _, ht_eq⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht_eq
    change (1 - t) * -(0 : ℝ) + t * 0 = 2 at h1
    norm_num at h1
  have hStrong : Multiobjective.IsStronglyConvexMap Set.univ biobjQuadObj := by
    refine Multiobjective.isStronglyConvexMap_iff.mpr fun i ↦ ⟨1, zero_lt_one, ?_⟩
    fin_cases i
    · exact (half_norm_sub_sq_props biobjQuadAnchor).2.1
    · simpa [sub_neg_eq_add] using (half_norm_sub_sq_props (-biobjQuadAnchor)).2.1
  have hConv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ biobjQuadObj y i) := fun i ↦ by
    fin_cases i
    · exact (half_norm_sub_sq_props biobjQuadAnchor).2.2
    · simpa [sub_neg_eq_add] using (half_norm_sub_sq_props (-biobjQuadAnchor)).2.2
  have hLip : ∀ i, TauCeti.HasLipschitzGrad 1 (fun y ↦ biobjQuadObj y i)
      (gradient (fun y ↦ biobjQuadObj y i)) := fun i ↦ by
    fin_cases i
    · change TauCeti.HasLipschitzGrad 1 (fun y ↦ biobjQuadObj y 0)
        (gradient (fun y ↦ biobjQuadObj y 0))
      have hf0 : (fun y ↦ biobjQuadObj y 0) = fun y ↦ (1 / 2 : ℝ) * ‖y - biobjQuadAnchor‖ ^ 2 :=
        funext biobjQuadObj_zero
      rw [hf0]
      have hL := (half_norm_sub_sq_props biobjQuadAnchor).1
      rwa [funext (gradient_eq_of_hasLipschitzGrad hL)]
    · change TauCeti.HasLipschitzGrad 1 (fun y ↦ biobjQuadObj y 1)
        (gradient (fun y ↦ biobjQuadObj y 1))
      have hL : TauCeti.HasLipschitzGrad 1 (fun z ↦ biobjQuadObj z 1)
          (fun z ↦ z + biobjQuadAnchor) := by
        simpa [sub_neg_eq_add] using (half_norm_sub_sq_props (-biobjQuadAnchor)).1
      rwa [funext (gradient_eq_of_hasLipschitzGrad hL)]
  have hdom_all : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∃ xStar ∈ Multiobjective.weakParetoSet Set.univ biobjQuadObj,
        ∀ i, biobjQuadObj xStar i ≤ biobjQuadObj y i := fun y ↦ by
    set t : ℝ := max (-1 : ℝ) (min 1 (y 0))
    have ht_lo : -1 ≤ t := le_max_left _ _
    have ht_hi : t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hxStar_mem : xStar ∈ Multiobjective.weakParetoSet Set.univ biobjQuadObj := by
      rw [hW_eq, segment_eq_image]
      refine ⟨(1 + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext j; fin_cases j
      · change (1 - (1 + t) / 2) * -(1 : ℝ) + (1 + t) / 2 * 1 = t; ring
      · change (1 - (1 + t) / 2) * -(0 : ℝ) + (1 + t) / 2 * 0 = 0; ring
    refine ⟨xStar, hxStar_mem, fun i ↦ ?_⟩
    have h0_sq : (t - 1) ^ 2 ≤ (y 0 - 1) ^ 2 := by
      rcases lt_or_ge (y 0) (-1) with hlt | hge
      · have ht_eq : t = -1 := max_eq_left (by linarith [min_le_right 1 (y 0)])
        rw [ht_eq]; nlinarith
      · rcases le_or_gt (y 0) 1 with hle1 | hgt1
        · have ht_eq : t = y 0 := by simp [t, min_eq_right hle1, max_eq_right hge]
          rw [ht_eq]
        · have ht_eq : t = 1 := by simp [t, min_eq_left hgt1.le]
          rw [ht_eq]; norm_num; positivity
    have h1_sq : (t + 1) ^ 2 ≤ (y 0 + 1) ^ 2 := by
      rcases lt_or_ge (y 0) (-1) with hlt | hge
      · have ht_eq : t = -1 := max_eq_left (by linarith [min_le_right 1 (y 0)])
        rw [ht_eq]; norm_num; positivity
      · rcases le_or_gt (y 0) 1 with hle1 | hgt1
        · have ht_eq : t = y 0 := by simp [t, min_eq_right hle1, max_eq_right hge]
          rw [ht_eq]
        · have ht_eq : t = 1 := by simp [t, min_eq_left hgt1.le]
          rw [ht_eq]; nlinarith
    have hxS0 : xStar 0 = t := rfl
    have hxS1 : xStar 1 = 0 := rfl
    fin_cases i
    · change biobjQuadObj xStar 0 ≤ biobjQuadObj y 0
      rw [(biobjQuadObj_coord xStar).1, (biobjQuadObj_coord y).1, hxS0, hxS1]
      nlinarith [sq_nonneg (y 1)]
    · change biobjQuadObj xStar 1 ≤ biobjQuadObj y 1
      rw [(biobjQuadObj_coord xStar).2, (biobjQuadObj_coord y).2, hxS0, hxS1]
      nlinarith [sq_nonneg (y 1)]
  have hdom_sub : ∀ y ∈ objSublevelSet biobjQuadObj x₀,
      ∃ xStar ∈ optSublevelSet biobjQuadObj x₀,
        ∀ i, biobjQuadObj xStar i ≤ biobjQuadObj y i := fun y hy ↦ by
    obtain ⟨xStar, hxStarW, hle⟩ := hdom_all y
    exact ⟨xStar, mem_optSublevelSet_iff.mpr ⟨hxStarW, mem_objSublevelSet_iff.mpr fun i ↦
      (hle i).trans (mem_objSublevelSet_iff.mp hy i)⟩, hle⟩
  have hbdd_global : ∀ xStar ∈ Multiobjective.weakParetoSet Set.univ biobjQuadObj,
      Metric.infDist x₀ (biobjQuadObj ⁻¹' {biobjQuadObj xStar}) ≤ ‖x₀‖ + 1 := fun xStar hxStar ↦ by
    rw [hW_eq, segment_eq_image] at hxStar
    rcases hxStar with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hnorm_le : ‖(1 - t) • -biobjQuadAnchor + t • biobjQuadAnchor‖ ≤ 1 := by
      calc ‖(1 - t) • -biobjQuadAnchor + t • biobjQuadAnchor‖
          ≤ ‖(1 - t) • -biobjQuadAnchor‖ + ‖t • biobjQuadAnchor‖ := norm_add_le _ _
        _ = |1 - t| * ‖biobjQuadAnchor‖ + |t| * ‖biobjQuadAnchor‖ := by
            rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 := by
            have he0 : ‖biobjQuadAnchor‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
              simp [biobjQuadAnchor]
            rw [he0, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
            linarith
    exact (Metric.infDist_le_dist_of_mem rfl).trans
      ((dist_eq_norm _ _).trans_le ((norm_sub_le _ _).trans (by linarith)))
  have hbdd_opt : ∃ B ≥ 0, ∀ xStar ∈ optSublevelSet biobjQuadObj x₀,
      Metric.infDist x₀ (biobjQuadObj ⁻¹' {biobjQuadObj xStar}) ≤ B :=
    ⟨‖x₀‖ + 1, by positivity, fun xStar hxStar ↦
      hbdd_global xStar (mem_optSublevelSet_iff.mp hxStar).1⟩
  obtain ⟨θAcc, hθAcc⟩ := exists_isAccMOGSeq_accGradSeq biobjQuadObj 1 x₀
  have hAcc0 : accGradSeq biobjQuadObj 1 x₀ 0 = x₀ := accGradSeq_zero _ _ _
  have hdom_acc : ∀ y ∈ objSublevelSet biobjQuadObj (accGradSeq biobjQuadObj 1 x₀ 0),
      ∃ xStar ∈ optSublevelSet biobjQuadObj (accGradSeq biobjQuadObj 1 x₀ 0),
        ∀ i, biobjQuadObj xStar i ≤ biobjQuadObj y i := by
    simpa only [hAcc0] using hdom_sub
  have hbdd_acc : ∃ B ≥ 0,
      ∀ xStar ∈ optSublevelSet biobjQuadObj (accGradSeq biobjQuadObj 1 x₀ 0),
        Metric.infDist (accGradSeq biobjQuadObj 1 x₀ 0)
          (biobjQuadObj ⁻¹' {biobjQuadObj xStar}) ≤ B := by
    simpa only [hAcc0] using hbdd_opt
  obtain ⟨RAcc, hRAcc0, hRAcc⟩ := exists_meritU0_rate_accGrad hConv hLip zero_lt_one
    (by norm_num) hθAcc hdom_acc hbdd_acc
  obtain ⟨xBt, θBt, sBt, hxBt0, hxBt⟩ :=
    exists_isBacktrackAccMOGSeq biobjQuadObj (1 / 2) 4 x₀
  obtain ⟨RBt, hRBt0, hRBt⟩ := exists_meritU0_rate_backtrackAccMOG hConv hLip zero_lt_one
    ⟨by norm_num, by norm_num⟩ (by norm_num) hxBt hdom_all
    (fun _ ↦ ⟨‖xBt 0‖ + 1, by positivity, fun xStar hxStar _ ↦ hxBt0 ▸ hbdd_global xStar hxStar⟩)
  exact ⟨hx₀_not, hStrong, hConv, hLip, hasBoundedSetLipschitzGrad_of_hasLipschitzGrad hLip,
    hdom_sub, hbdd_opt,
    ⟨RAcc, hRAcc0, fun k ↦ ⟨(hRAcc k).1, (hRAcc k).2.2.2⟩⟩,
    ⟨xBt, θBt, sBt, RBt, hxBt0, hxBt, hRBt0, fun k ↦ ⟨(hRBt k).1, (hRBt k).2.2.2⟩⟩⟩

end JointNonVacuity

end Papers.arxiv_2207_12707
