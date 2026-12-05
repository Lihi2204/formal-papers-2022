module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2203_00342.Algorithms
public import Papers.arxiv_2203_00342.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic Growth, Scaling, and Gradient Descent Convergence Rates

This module formalizes minimum-value quadratic growth, positive scalar homogeneity of
$\mathcal{F}$, $\mathrm{RSI}^-(\mu)$, and $\mathrm{EB}^+(L)$, constant-step and two-phase
gradient descent linear convergence rates under $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$
(, `\eqref{prop:eq1}`, `\eqref{prop:eq2}`), the classical
$(1 - 2\mu / (\mu + L))^{2i}$ rate under strong convexity and smoothness, and the geometric
radius schedule `Papers.arxiv_2203_00342.adversarialSphereRadius` from Sections 2 and 5 of
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_globalMinSet`,
  `Papers.arxiv_2203_00342.globalMinSet_const_mul`,
  `Papers.arxiv_2203_00342.const_mul_mem_convexMinClass`,
  `Papers.arxiv_2203_00342.const_mul_mem_lowerRSI`,
  `Papers.arxiv_2203_00342.const_mul_mem_upperEB`,
  `Papers.arxiv_2203_00342.norm_gradDescentStep_sub_projGlobalMin_sq_le`,
  `Papers.arxiv_2203_00342.norm_gradDescentStep_div_sq_sub_projGlobalMin_sq_le`,
  `Papers.arxiv_2203_00342.norm_gradDescentStep_one_div_two_mul_sub_projGlobalMin_sq_le`,
  `Papers.arxiv_2203_00342.norm_gradDescentIter_sub_projGlobalMin_sq_le`,
  `Papers.arxiv_2203_00342.norm_twoPhaseGradDescent_sub_projGlobalMin_sq_le`,
  `Papers.arxiv_2203_00342.norm_firstOrderOrbit_gradDescentAlg_sq_le`,
  `Papers.arxiv_2203_00342.norm_firstOrderOrbit_twoPhase_sq_le`,
  `Papers.arxiv_2203_00342.norm_gradDescentIter_sub_projGlobalMin_sq_le_of_strongConvexOn`,
  `Papers.arxiv_2203_00342.norm_firstOrderOrbit_gradDescentAlg_sq_le_of_strongConvexOn`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_def`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_apply`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_zero`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_pos`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_nonneg`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_sq`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_succ_sq`,
  `Papers.arxiv_2203_00342.adversarialSphereRadius_antitone`.

## Source correspondence

- `sections/RSI_EB.tex` (, , `\eqref{prop:eq1}`,
  `\eqref{prop:eq2}`): quadratic growth, scaling, and gradient descent convergence rates.
- `sections/lower_bound.tex`:
  `Papers.arxiv_2203_00342.adversarialSphereRadius` and its basic properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Quadratic Growth, Scaling, and Non-Convex $\mathrm{RSI}^- \cap \mathrm{EB}^+$ Witnesses -/

section QuadraticGrowthAndScaling

/-- Positive scalar homogeneity of `Papers.arxiv_2203_00342.globalMinSet`: for `0 < c`, scaling an
objective
`f : E → ℝ` by `c` preserves its global minimizer set. -/
theorem globalMinSet_const_mul {E : Type*} {c : ℝ} (hc : 0 < c) (f : E → ℝ) :
    globalMinSet (fun x ↦ c * f x) = globalMinSet f := by
  ext x; simp only [mem_globalMinSet_iff, mul_le_mul_iff_right₀ hc]

section InnerProductScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive scalar closure of `Papers.arxiv_2203_00342.convexMinClass`: if `0 < c` and
`f ∈ convexMinClass E`, then `(fun x ↦ c * f x) ∈ convexMinClass E`. -/
theorem const_mul_mem_convexMinClass {c : ℝ} (hc : 0 < c) {f : E → ℝ}
    (hf : f ∈ convexMinClass E) :
    (fun x ↦ c * f x) ∈ convexMinClass E := by
  rw [mem_convexMinClass_iff] at hf ⊢
  rw [globalMinSet_const_mul hc]
  exact ⟨hf.1.const_mul c, hf.2.1, hf.2.2⟩

end InnerProductScaling

section HilbertScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quadratic growth of `f ∈ lowerRSI μ` relative to any global minimizer `xStar ∈ globalMinSet f`:
`(μ / 2) * ‖x - projGlobalMin _ x‖ ^ 2 ≤ f x - f xStar` for all `x : E`. -/
theorem half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_globalMinSet {μ : ℝ} {f : E → ℝ}
    (h : f ∈ lowerRSI μ) {xStar : E} (hxStar : xStar ∈ globalMinSet f) (x : E) :
    (μ / 2) * ‖x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x‖ ^ 2 ≤
      f x - f xStar := by
  rw [apply_eq_of_mem_globalMinSet hxStar (projGlobalMin_mem (mem_convexMinClass_of_mem_lowerRSI h)
    x)]
  exact half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_lowerRSI h x

private lemma projGlobalMin_const_mul {c : ℝ} (hc : 0 < c) {f : E → ℝ}
    (hf : f ∈ convexMinClass E) (x : E) :
    projGlobalMin (const_mul_mem_convexMinClass hc hf) x = projGlobalMin hf x := by
  refine eq_comm.mp ((eq_projGlobalMin_iff (const_mul_mem_convexMinClass hc hf)).mpr ⟨?_, ?_⟩)
  · rw [globalMinSet_const_mul hc]; exact projGlobalMin_mem hf x
  · intro y hy
    rw [globalMinSet_const_mul hc] at hy
    exact ((eq_projGlobalMin_iff hf).mp rfl).2 y hy

private lemma gradient_const_mul {c : ℝ} {f : E → ℝ} (hf : Differentiable ℝ f) (x : E) :
    gradient (fun z ↦ c * f z) x = c • gradient f x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hf x).hasGradientAt.hasFDerivAt.const_mul c

/-- Positive scalar homogeneity of `Papers.arxiv_2203_00342.lowerRSI`: if `0 < c` and `f ∈
lowerRSI μ`, then
`(fun x ↦ c * f x) ∈ lowerRSI (c * μ)`. -/
theorem const_mul_mem_lowerRSI {c μ : ℝ} (hc : 0 < c) {f : E → ℝ} (hf : f ∈ lowerRSI μ) :
    (fun x ↦ c * f x) ∈ lowerRSI (c * μ) := by
  have hfc := mem_convexMinClass_of_mem_lowerRSI hf
  rw [mem_lowerRSI_iff]
  refine ⟨mul_pos hc (pos_of_mem_lowerRSI hf), const_mul_mem_convexMinClass hc hfc, fun x ↦ ?_⟩
  rw [projGlobalMin_const_mul hc hfc x,
    gradient_const_mul (differentiable_of_mem_convexMinClass hfc) x, real_inner_smul_left,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf x) hc.le

/-- Positive scalar homogeneity of `Papers.arxiv_2203_00342.upperEB`: if `0 < c` and `f ∈ upperEB
L`, then
`(fun x ↦ c * f x) ∈ upperEB (c * L)`. -/
theorem const_mul_mem_upperEB {c L : ℝ} (hc : 0 < c) {f : E → ℝ} (hf : f ∈ upperEB L) :
    (fun x ↦ c * f x) ∈ upperEB (c * L) := by
  have hfc := mem_convexMinClass_of_mem_upperEB hf
  rw [mem_upperEB_iff]
  refine ⟨mul_pos hc (pos_of_mem_upperEB hf), const_mul_mem_convexMinClass hc hfc, fun x ↦ ?_⟩
  rw [projGlobalMin_const_mul hc hfc x,
    gradient_const_mul (differentiable_of_mem_convexMinClass hfc) x, norm_smul,
    Real.norm_of_nonneg hc.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf x) hc.le

end HilbertScaling

end QuadraticGrowthAndScaling

/-! ### GD Convergence under $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ -/

section RSIEBConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step squared-distance contraction for gradient descent on `f ∈ lowerRSI μ ∩ upperEB L` with
any nonnegative step size `0 ≤ α`:
`‖(x - α • gradient f x) - projGlobalMin _ (x - α • gradient f x)‖ ^ 2 ≤
  (1 - 2 * α * μ + L ^ 2 * α ^ 2) * ‖x - projGlobalMin _ x‖ ^ 2`. -/
theorem norm_gradDescentStep_sub_projGlobalMin_sq_le {f : E → ℝ} {μ L α : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (hα : 0 ≤ α) (x : E) :
    ‖(x - α • gradient f x) -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) (x - α • gradient f x)‖ ^ 2 ≤
      (1 - 2 * α * μ + L ^ 2 * α ^ 2) *
        ‖x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x‖ ^ 2 := by
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
  set xStar := projGlobalMin hfc x
  set xNext := x - α • gradient f x
  have hproj_le : ‖xNext - projGlobalMin hfc xNext‖ ^ 2 ≤ ‖xNext - xStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projGlobalMin_le hfc xNext (projGlobalMin_mem hfc x))
      2
  have hexp : ‖xNext - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * inner ℝ (gradient f x) (x - xStar) +
        α ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [show xNext - xStar = (x - xStar) - α • gradient f x by dsimp only [xNext]; abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hα, mul_pow]
    ring
  have hsec := mul_le_mul_of_nonneg_left
    (mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf.1 x) (show 0 ≤ 2 * α by positivity)
  have heb_sq : α ^ 2 * ‖gradient f x‖ ^ 2 ≤ α ^ 2 * (L ^ 2 * ‖x - xStar‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf.2 x) 2).trans_eq
      (mul_pow L _ 2)
  linarith

/-- One-step squared-distance contraction for gradient descent on `f ∈ lowerRSI μ ∩ upperEB L` at
the optimal constant step size `α = μ / L ^ 2`:
`‖(x - (μ / L ^ 2) • gradient f x) - projGlobalMin _ _‖ ^ 2 ≤
  (1 - μ ^ 2 / L ^ 2) * ‖x - projGlobalMin _ x‖ ^ 2`. -/
theorem norm_gradDescentStep_div_sq_sub_projGlobalMin_sq_le {f : E → ℝ} {μ L : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (x : E) :
    ‖(x - (μ / L ^ 2) • gradient f x) -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (x - (μ / L ^ 2) • gradient f x)‖ ^ 2 ≤
      (1 - μ ^ 2 / L ^ 2) *
        ‖x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x‖ ^ 2 := by
  have hμ := pos_of_mem_lowerRSI hf.1
  have hL := pos_of_mem_upperEB hf.2
  have hstep := norm_gradDescentStep_sub_projGlobalMin_sq_le hf (div_nonneg hμ.le (sq_nonneg L)) x
  have hcoef : 1 - 2 * (μ / L ^ 2) * μ + L ^ 2 * (μ / L ^ 2) ^ 2 = 1 - μ ^ 2 / L ^ 2 := by
    have : L ≠ 0 := hL.ne'; field_simp; ring
  rwa [hcoef] at hstep

/-- Initial-step squared-distance bound for step size `α₀ = 1 / (2 * μ)` under `f ∈ lowerRSI μ`:
`‖(x₀ - (1 / (2 * μ)) • gradient f x₀) - projGlobalMin _ _‖ ^ 2 ≤
  ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2)`. -/
theorem norm_gradDescentStep_one_div_two_mul_sub_projGlobalMin_sq_le {f : E → ℝ} {μ : ℝ}
    (hf : f ∈ lowerRSI μ) (x₀ : E) :
    ‖(x₀ - (1 / (2 * μ)) • gradient f x₀) -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf)
          (x₀ - (1 / (2 * μ)) • gradient f x₀)‖ ^ 2 ≤
      ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2) := by
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf
  have hμ := pos_of_mem_lowerRSI hf
  set xStar := projGlobalMin hfc x₀
  set x₁ := x₀ - (1 / (2 * μ)) • gradient f x₀
  have hproj_le : ‖x₁ - projGlobalMin hfc x₁‖ ^ 2 ≤ ‖x₁ - xStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projGlobalMin_le hfc x₁ (projGlobalMin_mem hfc x₀)) 2
  have hexp : ‖x₁ - xStar‖ ^ 2 =
      ‖x₀ - xStar‖ ^ 2 - (1 / μ) * inner ℝ (gradient f x₀) (x₀ - xStar) +
        ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2) := by
    rw [show x₁ - xStar = (x₀ - xStar) - (1 / (2 * μ)) • gradient f x₀ by dsimp only [x₁]; abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]
    have : μ ≠ 0 := hμ.ne'; field_simp; ring
  have hsec : ‖x₀ - xStar‖ ^ 2 ≤ (1 / μ) * inner ℝ (gradient f x₀) (x₀ - xStar) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf x₀) (one_div_nonneg.mpr hμ.le)
    rwa [← mul_assoc, one_div_mul_cancel hμ.ne', one_mul] at hmul
  linarith

/-- Linear convergence rate of constant-step gradient descent with step size `α = μ / L ^ 2` on
`f ∈ lowerRSI μ ∩ upperEB L`:
`‖x_i - projGlobalMin _ x_i‖ ^ 2 ≤ (1 - μ ^ 2 / L ^ 2) ^ i * ‖x₀ - projGlobalMin _ x₀‖ ^ 2`. -/
theorem norm_gradDescentIter_sub_projGlobalMin_sq_le {f : E → ℝ} {μ L : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (x₀ : E) (i : ℕ) :
    ‖gradDescentIter (μ / L ^ 2) f x₀ i -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (gradDescentIter (μ / L ^ 2) f x₀ i)‖ ^ 2 ≤
      (1 - μ ^ 2 / L ^ 2) ^ i *
        ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ^ 2 := by
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
  rcases le_or_gt μ L with hle | hlt
  · have hrate_nonneg : 0 ≤ 1 - μ ^ 2 / L ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos (pos_of_mem_upperEB hf.2))]
      exact pow_le_pow_left₀ (pos_of_mem_lowerRSI hf.1).le hle 2
    induction i with
    | zero => simp
    | succ k ih =>
      rw [gradDescentIter_succ]
      exact (norm_gradDescentStep_div_sq_sub_projGlobalMin_sq_le hf _).trans
        ((mul_le_mul_of_nonneg_left ih hrate_nonneg).trans_eq (by ring))
  · obtain ⟨huniv, _⟩ := globalMinSet_eq_univ_of_mem_lowerRSI_inter_upperEB_of_lt hlt hf
    have hself : ∀ z : E, projGlobalMin hfc z = z := fun z ↦
      projGlobalMin_eq_self hfc (huniv ▸ Set.mem_univ z)
    simp [hself]

/-- Convergence rate of two-phase gradient descent (`α₀ = 1 / (2 * μ)` on step `0` and
`α = μ / L ^ 2` thereafter) on `f ∈ lowerRSI μ ∩ upperEB L` for `1 ≤ i`:
`‖x_i - projGlobalMin _ x_i‖ ^ 2 ≤
  ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (i - 1)`. -/
theorem norm_twoPhaseGradDescent_sub_projGlobalMin_sq_le {f : E → ℝ} {μ L : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (x₀ : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖varStepGradDescentIter (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)) f x₀ i -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (varStepGradDescentIter (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2)) f x₀ i)‖ ^ 2 ≤
      ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (i - 1) := by
  let hfc := mem_convexMinClass_of_mem_lowerRSI hf.1
  rcases le_or_gt μ L with hle | hlt
  · have hrate_nonneg : 0 ≤ 1 - μ ^ 2 / L ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos (pos_of_mem_upperEB hf.2))]
      exact pow_le_pow_left₀ (pos_of_mem_lowerRSI hf.1).le hle 2
    rw [(Nat.sub_add_cancel hi).symm, varStepGradDescentIter_twoPhaseStep_succ, Nat.add_sub_cancel]
    exact (norm_gradDescentIter_sub_projGlobalMin_sq_le hf _ (i - 1)).trans
      ((mul_le_mul_of_nonneg_left
        (norm_gradDescentStep_one_div_two_mul_sub_projGlobalMin_sq_le hf.1 x₀)
        (pow_nonneg hrate_nonneg _)).trans_eq (mul_comm _ _))
  · obtain ⟨huniv, hgrad0⟩ := globalMinSet_eq_univ_of_mem_lowerRSI_inter_upperEB_of_lt hlt hf
    have hself : ∀ z : E, projGlobalMin hfc z = z := fun z ↦
      projGlobalMin_eq_self hfc (huniv ▸ Set.mem_univ z)
    simp [hself, hgrad0 x₀]

/-- `FirstOrderAlg` orbit formulation of constant-step gradient descent convergence under
`f ∈ lowerRSI μ ∩ upperEB L` with step size `μ / L ^ 2`. -/
theorem norm_firstOrderOrbit_gradDescentAlg_sq_le {f : E → ℝ} {μ L : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (x₀ : E) (i : ℕ) :
    ‖firstOrderOrbit (gradDescentAlg (μ / L ^ 2)) f x₀ i -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (firstOrderOrbit (gradDescentAlg (μ / L ^ 2)) f x₀ i)‖ ^ 2 ≤
      (1 - μ ^ 2 / L ^ 2) ^ i *
        ‖x₀ - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x₀‖ ^ 2 := by
  rw [firstOrderOrbit_gradDescentAlg]
  exact norm_gradDescentIter_sub_projGlobalMin_sq_le hf x₀ i

/-- `FirstOrderAlg` orbit formulation of two-phase gradient descent convergence under
`f ∈ lowerRSI μ ∩ upperEB L` for `1 ≤ i`. -/
theorem norm_firstOrderOrbit_twoPhase_sq_le {f : E → ℝ} {μ L : ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (x₀ : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖firstOrderOrbit (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))) f x₀ i -
        projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1)
          (firstOrderOrbit
            (varStepGradDescentAlg (twoPhaseStep (1 / (2 * μ)) (μ / L ^ 2))) f x₀ i)‖ ^ 2 ≤
      ‖gradient f x₀‖ ^ 2 / (4 * μ ^ 2) * (1 - μ ^ 2 / L ^ 2) ^ (i - 1) := by
  rw [firstOrderOrbit_varStepGradDescentAlg]
  exact norm_twoPhaseGradDescent_sub_projGlobalMin_sq_le hf x₀ hi

end RSIEBConvergence

/-! ### Classical Gradient Descent Rate under Strong Convexity and Smoothness -/

section ClassicalStrongSmoothRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical worst-case linear convergence rate of constant-step gradient descent with step size
`α = 2 / (μ + L)` on a `μ`-strongly convex (`0 < μ`) and `L`-smooth (`0 < L`) objective
`f ∈ convexMinClass E`:
`‖x_i - projGlobalMin hf x_i‖ ^ 2 ≤
  (1 - 2 * μ / (μ + L)) ^ (2 * i) * ‖x₀ - projGlobalMin hf x₀‖ ^ 2`. -/
theorem norm_gradDescentIter_sub_projGlobalMin_sq_le_of_strongConvexOn {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 < L) {f : E → ℝ} (hf : f ∈ convexMinClass E) (hsc : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (x₀ : E) (i : ℕ) :
    ‖gradDescentIter (2 / (μ + L)) f x₀ i -
        projGlobalMin hf (gradDescentIter (2 / (μ + L)) f x₀ i)‖ ^ 2 ≤
      (1 - 2 * μ / (μ + L)) ^ (2 * i) * ‖x₀ - projGlobalMin hf x₀‖ ^ 2 := by
  have hα0 : 0 ≤ 2 / (μ + L) := by positivity
  have hstep_one : ∀ x : E,
      ‖(x - (2 / (μ + L)) • gradient f x) -
          projGlobalMin hf (x - (2 / (μ + L)) • gradient f x)‖ ^ 2 ≤
        (1 - 2 * μ / (μ + L)) ^ 2 * ‖x - projGlobalMin hf x‖ ^ 2 := fun x ↦ by
    set xStar := projGlobalMin hf x
    set xNext := x - (2 / (μ + L)) • gradient f x
    have hproj_le : ‖xNext - projGlobalMin hf xNext‖ ^ 2 ≤ ‖xNext - xStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projGlobalMin_le hf xNext (projGlobalMin_mem hf x))
        2
    have hzero := gradient_eq_zero_of_mem_globalMinSet (differentiable_of_mem_convexMinClass hf)
      (projGlobalMin_mem hf x)
    have hcontr := TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad hμ hL hsc
      hsmooth hα0 le_rfl x xStar
    rw [hzero, smul_zero, sub_zero, show μ * (2 / (μ + L)) = 2 * μ / (μ + L) by ring] at hcontr
    exact hproj_le.trans hcontr
  induction i with
  | zero => simp
  | succ k ih =>
    rw [gradDescentIter_succ]
    refine (hstep_one _).trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]

/-- `FirstOrderAlg` orbit formulation of the classical `(1 - 2 * μ / (μ + L)) ^ (2 * i)` gradient
descent rate under `μ`-strong convexity and `L`-smoothness. -/
theorem norm_firstOrderOrbit_gradDescentAlg_sq_le_of_strongConvexOn {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 < L) {f : E → ℝ} (hf : f ∈ convexMinClass E) (hsc : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (x₀ : E) (i : ℕ) :
    ‖firstOrderOrbit (gradDescentAlg (2 / (μ + L))) f x₀ i -
        projGlobalMin hf (firstOrderOrbit (gradDescentAlg (2 / (μ + L))) f x₀ i)‖ ^ 2 ≤
      (1 - 2 * μ / (μ + L)) ^ (2 * i) * ‖x₀ - projGlobalMin hf x₀‖ ^ 2 := by
  rw [firstOrderOrbit_gradDescentAlg]
  exact norm_gradDescentIter_sub_projGlobalMin_sq_le_of_strongConvexOn hμ hL hf hsc hsmooth x₀ i

end ClassicalStrongSmoothRate

/-! ### Adversarial Sphere Radius and Parameter Estimates -/

section AdversarialSphereRadius

/-- Radius schedule $r_i = \sqrt{\alpha_0 / \mu - \alpha_0^2}\,\|g_0\|_2\,(1 - \mu^2 / L^2)^{i/2}$
of the $(d - i - 2)$-dimensional adversarial spheres in $\mathbb{R}^d$. -/
noncomputable def adversarialSphereRadius (μ L α₀ gNorm : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (α₀ / μ - α₀ ^ 2) * gNorm * (1 - μ ^ 2 / L ^ 2) ^ ((i : ℝ) / 2)

/-- Definitional unfolding of `Papers.arxiv_2203_00342.adversarialSphereRadius`. -/
theorem adversarialSphereRadius_def (μ L α₀ gNorm : ℝ) (i : ℕ) :
    adversarialSphereRadius μ L α₀ gNorm i =
      Real.sqrt (α₀ / μ - α₀ ^ 2) * gNorm * (1 - μ ^ 2 / L ^ 2) ^ ((i : ℝ) / 2) :=
  rfl

@[simp, grind =]
theorem adversarialSphereRadius_apply (μ L α₀ gNorm : ℝ) (i : ℕ) :
    adversarialSphereRadius μ L α₀ gNorm i =
      Real.sqrt (α₀ / μ - α₀ ^ 2) * gNorm * (1 - μ ^ 2 / L ^ 2) ^ ((i : ℝ) / 2) :=
  rfl

/-- Initial sphere radius `r_0 = √(α₀ / μ - α₀ ^ 2) * gNorm` at step `i = 0`. -/
theorem adversarialSphereRadius_zero (μ L α₀ gNorm : ℝ) :
    adversarialSphereRadius μ L α₀ gNorm 0 = Real.sqrt (α₀ / μ - α₀ ^ 2) * gNorm := by
  rw [adversarialSphereRadius_def, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]

/-- Parameter admissibility bounds for `Papers.arxiv_2203_00342.adversarialSphereRadius`. -/
theorem alpha_pos_and_sub_sq_pos {μ L α₀ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ)))) :
    0 < α₀ ∧ 0 < α₀ / μ - α₀ ^ 2 ∧ 0 < 1 - μ ^ 2 / L ^ 2 ∧ 1 - μ ^ 2 / L ^ 2 < 1 := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos (hμ.trans hμL)
  have hμ2_lt : μ ^ 2 < L ^ 2 := pow_lt_pow_left₀ hμL hμ.le two_ne_zero
  have hα_pos : 0 < α₀ := (div_pos hμ hL2).trans_le hα₀.1
  have hleft_lt : μ / L ^ 2 < 1 / μ := by rw [div_lt_div_iff₀ hL2 hμ]; linarith
  have hright_lt : 1 / (2 * μ) < 1 / μ := by rw [div_lt_div_iff₀ (by positivity) hμ]; linarith
  have hα_lt : α₀ < 1 / μ := hα₀.2.trans_lt (max_lt hleft_lt hright_lt)
  have hdiff_pos : 0 < α₀ / μ - α₀ ^ 2 := by
    have hmul : 0 < α₀ * (1 / μ - α₀) := mul_pos hα_pos (sub_pos.mpr hα_lt)
    linarith [show α₀ * (1 / μ - α₀) = α₀ / μ - α₀ ^ 2 by ring]
  have hrate_pos : 0 < 1 - μ ^ 2 / L ^ 2 := sub_pos.mpr ((div_lt_one hL2).mpr hμ2_lt)
  have hrate_lt : 1 - μ ^ 2 / L ^ 2 < 1 := by
    linarith [div_pos (sq_pos_of_pos hμ) hL2]
  exact ⟨hα_pos, hdiff_pos, hrate_pos, hrate_lt⟩

/-- Strict positivity of `Papers.arxiv_2203_00342.adversarialSphereRadius` when `0 < μ < L`,
`α₀ ∈ [μ / L ^ 2, max (μ / L ^ 2) (1 / (2 * μ))]`, and `0 < gNorm`. -/
theorem adversarialSphereRadius_pos {μ L α₀ gNorm : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ)))) (hg : 0 < gNorm) (i : ℕ) :
    0 < adversarialSphereRadius μ L α₀ gNorm i := by
  obtain ⟨_, hdiff, hrate, _⟩ := alpha_pos_and_sub_sq_pos hμ hμL hα₀
  rw [adversarialSphereRadius_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr hdiff) hg) (Real.rpow_pos_of_pos hrate _)

/-- Nonnegativity of `Papers.arxiv_2203_00342.adversarialSphereRadius` when `0 < μ < L` and `0 ≤
gNorm`. -/
theorem adversarialSphereRadius_nonneg {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (α₀ : ℝ)
    {gNorm : ℝ} (hg : 0 ≤ gNorm) (i : ℕ) :
    0 ≤ adversarialSphereRadius μ L α₀ gNorm i := by
  have hrate : 0 ≤ 1 - μ ^ 2 / L ^ 2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (hμ.trans hμL))).mpr
      (pow_le_pow_left₀ hμ.le hμL.le 2))
  rw [adversarialSphereRadius_def]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg) (Real.rpow_nonneg hrate _)

/-- Exact squared-radius formula
`adversarialSphereRadius μ L α₀ gNorm i ^ 2 =
  (α₀ / μ - α₀ ^ 2) * gNorm ^ 2 * (1 - μ ^ 2 / L ^ 2) ^ i`
under `0 < μ < L` and `α₀ ∈ [μ / L ^ 2, max (μ / L ^ 2) (1 / (2 * μ))]`. -/
theorem adversarialSphereRadius_sq {μ L α₀ gNorm : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ)))) (i : ℕ) :
    adversarialSphereRadius μ L α₀ gNorm i ^ 2 =
      (α₀ / μ - α₀ ^ 2) * gNorm ^ 2 * (1 - μ ^ 2 / L ^ 2) ^ i := by
  obtain ⟨_, hdiff, hrate, _⟩ := alpha_pos_and_sub_sq_pos hμ hμL hα₀
  rw [adversarialSphereRadius_def, mul_pow, mul_pow, Real.sq_sqrt hdiff.le]
  congr 1
  rw [← Real.rpow_natCast ((1 - μ ^ 2 / L ^ 2) ^ ((i : ℝ) / 2)) 2,
    ← Real.rpow_mul hrate.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- One-step squared contraction of `Papers.arxiv_2203_00342.adversarialSphereRadius`:
`r_{i+1} ^ 2 = (1 - μ ^ 2 / L ^ 2) * r_i ^ 2`. -/
theorem adversarialSphereRadius_succ_sq {μ L α₀ gNorm : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ)))) (i : ℕ) :
    adversarialSphereRadius μ L α₀ gNorm (i + 1) ^ 2 =
      (1 - μ ^ 2 / L ^ 2) * adversarialSphereRadius μ L α₀ gNorm i ^ 2 := by
  rw [adversarialSphereRadius_sq hμ hμL hα₀ (i + 1), adversarialSphereRadius_sq hμ hμL hα₀ i,
    pow_succ]; ring

/-- Antitone dependence of `Papers.arxiv_2203_00342.adversarialSphereRadius` on the step index `i`
when
`0 < μ < L`, `α₀ ∈ [μ / L ^ 2, max (μ / L ^ 2) (1 / (2 * μ))]`, and `0 ≤ gNorm`. -/
theorem adversarialSphereRadius_antitone {μ L α₀ gNorm : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ)))) (hg : 0 ≤ gNorm) :
    Antitone (adversarialSphereRadius μ L α₀ gNorm) := by
  obtain ⟨_, _, hrate_pos, hrate_lt⟩ := alpha_pos_and_sub_sq_pos hμ hμL hα₀
  intro i j hij
  rw [adversarialSphereRadius_def, adversarialSphereRadius_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) hg)
  exact Real.rpow_le_rpow_of_exponent_ge hrate_pos hrate_lt.le
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) two_pos.le)

end AdversarialSphereRadius

end Papers.arxiv_2203_00342
