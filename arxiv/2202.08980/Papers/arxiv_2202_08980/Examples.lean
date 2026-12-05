module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2202_08980.PointwiseEstimates
public import Papers.arxiv_2202_08980.StrongConvergence
public import Papers.arxiv_2202_08980.WeakConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Parameter-Regime Specializations, Planar Quadratic Experiments, and Infinite-Dimensional Benchmark

This module formalizes the parameter-regime specializations, planar non-strongly-convex quadratic
benchmark, and infinite-dimensional $\ell^2(\mathbb{N})$ non-vacuity benchmark for the
Tikhonov-regularized damped second-order dynamical system studied in `arXiv:2202.08980v1`,
verified under standard Lean axioms:

1. **Parameter-regime specializations**:
   - The choice $p = 2q$ ($0 < q < 1$), recovering strong convergence $x(t) \to x^*$, tracking
     rate $\|x(t) - x_t\| = O(t^{-(1 - q)/2})$, velocity decay $\|\dot{x}(t)\| = O(t^{-(q + 1)/2})$,
     and objective-gap decay $g(x(t)) - \min g = O(t^{-2q})$.
   - The optimal objective-decay choice $p = \frac{4q + 2}{3}$ ($0 < q < 1$), strictly improving
     the objective-gap decay exponent from $2q$ to $\frac{4q + 2}{3} > 2q$ alongside strong
     convergence $x(t) \to x^*$ and velocity decay $O(t^{-(2q + 1)/3})$.
   - The fixed-regularization family $p \in (0, 2)$ with $q \in (\max(0, \frac{2p - 1}{3}), 1)$,
     achieving strong convergence $x(t) \to x^*$ and objective-gap decay $O(t^{-p})$ across an
     open interval of damping exponents, plus the critical separator $p = q + 1$ pointwise rates.
2. **Planar non-strongly-convex quadratic benchmark**: the objective
   $g(x_0, x_1) = (m x_0 + n x_1)^2$ on `EuclideanSpace ℝ (Fin 2)` with minimizer line
   $\{(x_0, -(m/n) x_0) : x_0 \in \mathbb{R}\}$, $\min g = 0$, and $x^* = (0, 0)$, instantiated at
   $m = 5, n = 1, t_0 = 1, \alpha = 7/2, x(1) = (1, 1), \dot{x}(1) = (-1, -1)$ across the strong,
   weak, and boundary parameter regimes.
3. **Infinite-dimensional $\ell^2(\mathbb{N})$ non-zero minimum-norm benchmark**: joint
   verification of all standing hypotheses on `lp (fun _ : ℕ ↦ ℝ) 2` for
   `InnerProductSpace.shiftedHyperplaneSqL2` ($g(x) = (\langle e_0, x\rangle - 1)^2$), where the
   ambient space is infinite-dimensional, $g$ is convex and smooth with globally Lipschitz gradient
   but not strongly convex, $\mathrm{argmin}\, g$ is infinite, and the minimum-norm minimizer
   $x^* = e_0$ has $\|x^*\| = 1 > 0$.

## Main declarations

* `Papers.arxiv_2202_08980.strong_convergence_of_p_eq_two_mul_q`,
  `Papers.arxiv_2202_08980.strong_convergence_of_p_eq_optimal`,
  `Papers.arxiv_2202_08980.strong_convergence_of_fixed_p_damping_range`,
  `Papers.arxiv_2202_08980.pointwise_isBigO_critical_p_eq_q_add_one`: parameter-regime
  specializations for $p = 2q$, optimal $p = \frac{4q + 2}{3}$, fixed $p \in (0, 2)$ over
  $q \in (\max(0, \frac{2p - 1}{3}), 1)$, and critical $p = q + 1$.
* `Papers.arxiv_2202_08980.planarQuadraticObj` and its convexity, $C^1$ smoothness, gradient
  Lipschitzness, failure of strong convexity, minimizer line `argminSet_planarQuadraticObj`,
  minimum value `minVal_planarQuadraticObj`, and minimum-norm minimizer
  `minNormMinimizer_planarQuadraticObj`.
* `Papers.arxiv_2202_08980.planar_experiment1_q03`,
  `Papers.arxiv_2202_08980.planar_experiment1_q099`,
  `Papers.arxiv_2202_08980.planar_experiment2_weak_and_boundary`: concrete planar dynamical
  system instantiations for $m = 5, n = 1$.
* `Papers.arxiv_2202_08980.not_finiteDimensional_lp_nat_two`,
  `Papers.arxiv_2202_08980.shiftedHyperplaneSqL2_standing_assumptions`,
  `Papers.arxiv_2202_08980.shiftedHyperplaneSqL2_strong_convergence_benchmark`,
  `Papers.arxiv_2202_08980.shiftedHyperplaneSqL2_weak_convergence_benchmark`,
  `Papers.arxiv_2202_08980.shiftedHyperplaneSqL2_boundary_p_eq_two`: infinite-dimensional
  $\ell^2(\mathbb{N})$ non-vacuity and end-to-end trajectory benchmarks.

## Source correspondence

* Recovery of the $p = 2q$ (TRIGS) convergence and tracking rates (`arXiv:2202.08980v1`,
  Section 1, `strconv1.tex` L186–192, L224): `strong_convergence_of_p_eq_two_mul_q`.
* Optimal objective-decay exponent $p = \frac{4q + 2}{3} > 2q$, fixed-$p$ damping interval
  $q \in (\max(0, \frac{2p - 1}{3}), 1)$, and critical separator $p = q + 1$ (`strconv1.tex`
  L221, L224–225, L849–850): `strong_convergence_of_p_eq_optimal`,
  `strong_convergence_of_fixed_p_damping_range`, `pointwise_isBigO_critical_p_eq_q_add_one`.
* Section 4 planar quadratic objective $g(x, y) = (m x + n y)^2$ and Experiments 1–2
  (`strconv1.tex` L856–903): `planarQuadraticObj`, `convexOn_planarQuadraticObj`,
  `contDiff_planarQuadraticObj`, `lipschitzOnWith_gradient_planarQuadraticObj`,
  `not_strongConvexOn_planarQuadraticObj`, `argminSet_planarQuadraticObj`,
  `minVal_planarQuadraticObj`, `minNormMinimizer_planarQuadraticObj`, `planar_experiment1_q03`,
  `planar_experiment1_q099`, `planar_experiment2_weak_and_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Gradient NNReal Topology

/-! ### 1. Optimal-Exponent and TRIGS Parameter-Regime Specializations -/

section ParameterSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Specialization of the strong-convergence regime to the regularization exponent $p = 2q$ with
$0 < q < 1$: every classical trajectory converges strongly to the minimum-norm global minimizer
$x^*$, tracks the Tikhonov curve $x_t$ at rate $O(t^{-(1 - q)/2})$, and achieves velocity decay
$O(t^{-(q + 1)/2})$ and objective-gap decay $O(t^{-2q})$. -/
theorem strong_convergence_of_p_eq_two_mul_q {g : H → ℝ} {α q a t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α q a (2 * q) t₀ u₀ v₀ x) :
    Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((fun t ↦ ‖x t - tikhonovApprox g a (2 * q) t‖) =O[atTop] fun t ↦ 1 / t ^ ((1 - q) / 2)) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((q + 1) / 2)) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  have hp0 : 0 < 2 * q := by linarith
  have hp_hi : 2 * q < (3 * q + 1) / 2 := by linarith
  have htrack := isBigO_sub_tikhonovApprox_case_two hg_conv hg_smooth hg_argmin
    ht₀ hα hq0 hq1 ha hp0 hp_hi hx
  obtain ⟨htend, hvel, hgap⟩ := strong_convergence_case_two hg_conv hg_smooth hg_argmin
    ht₀ hα hq0 hq1 ha hp0 hp_hi hx
  have hexp : (2 * q + 1 - max q (2 * q - q)) / 2 = (q + 1) / 2 := by
    have hsub : 2 * q - q = q := by ring
    rw [hsub, max_self]
    ring
  rw [hexp] at hvel
  exact ⟨htend, htrack, hvel, hgap⟩

/-- Optimal objective-decay exponent $p = \frac{4q + 2}{3}$ for fixed damping $0 < q < 1$:
the exponent $\frac{4q + 2}{3}$ strictly exceeds $2q$, and every classical trajectory converges
strongly to the minimum-norm global minimizer $x^*$ with velocity decay
$\|\dot{x}(t)\| = O(t^{-(2q + 1)/3})$ and objective-gap decay
$g(x(t)) - \min g = O(t^{-(4q + 2)/3})$. -/
theorem strong_convergence_of_p_eq_optimal {g : H → ℝ} {α q a t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α q a ((4 * q + 2) / 3) t₀ u₀ v₀ x) :
    2 * q < (4 * q + 2) / 3 ∧
      Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((2 * q + 1) / 3)) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ ((4 * q + 2) / 3)) := by
  have hgt : 2 * q < (4 * q + 2) / 3 := by linarith
  have hp_lo : (3 * q + 1) / 2 ≤ (4 * q + 2) / 3 := by linarith
  have hpq : (4 * q + 2) / 3 < q + 1 := by linarith
  obtain ⟨htend, hvel, hgap_le, _⟩ := strong_convergence_case_one hg_conv hg_smooth hg_argmin
    ht₀ hα hq0 hq1 ha hp_lo hpq hx
  have hexp : 2 * q - (4 * q + 2) / 3 + 1 = (2 * q + 1) / 3 := by ring
  rw [hexp] at hvel
  exact ⟨hgt, htend, hvel, hgap_le le_rfl⟩

/-- For any fixed regularization exponent $p \in (0, 2)$, the admissible damping interval
$(\max(0, \frac{2p - 1}{3}), 1)$ contains $p / 2$ and is infinite. -/
theorem infinite_damping_interval_of_fixed_p {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    p / 2 ∈ Set.Ioo (max 0 ((2 * p - 1) / 3)) 1 ∧
      (Set.Ioo (max 0 ((2 * p - 1) / 3)) 1).Infinite := by
  set a₀ : ℝ := max 0 ((2 * p - 1) / 3)
  have ha₀_lt_half : a₀ < p / 2 := max_lt (by linarith) (by linarith)
  have hhalf_lt_one : p / 2 < 1 := by linarith
  have ha₀_lt_one : a₀ < 1 := ha₀_lt_half.trans hhalf_lt_one
  refine ⟨⟨ha₀_lt_half, hhalf_lt_one⟩, ?_⟩
  let f : ℕ → ℝ := fun n ↦ a₀ + (1 - a₀) / (n + 2 : ℝ)
  have hgap_pos : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt_one
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hdiv : (1 - a₀) / (m + 2 : ℝ) = (1 - a₀) / (n + 2 : ℝ) := add_left_cancel hmn
    have hm_pos : (0 : ℝ) < m + 2 := by positivity
    have hn_pos : (0 : ℝ) < n + 2 := by positivity
    have hmn_real : (m + 2 : ℝ) = n + 2 := by
      field_simp [hm_pos.ne', hn_pos.ne', hgap_pos.ne'] at hdiv
      exact hdiv.symm
    exact Nat.add_right_cancel (by exact_mod_cast hmn_real)
  have hf_mem : ∀ n : ℕ, f n ∈ Set.Ioo a₀ 1 := fun n ↦ by
    have hn_gt_one : (1 : ℝ) < n + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine ⟨?_, ?_⟩
    · dsimp [f]
      linarith [div_pos hgap_pos ( zero_lt_one.trans hn_gt_one )]
    · dsimp [f]
      linarith [div_lt_self hgap_pos hn_gt_one]
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Fixed regularization exponent $p > 0$ across the open damping interval
$q \in (\max(0, \frac{2p - 1}{3}), 1)$: automatically $p < 2$, and every classical trajectory
converges strongly to the minimum-norm global minimizer $x^*$ with velocity decay
$O(t^{-(p + 1 - \max(q, p - q))/2})$ and objective-gap decay $g(x(t)) - \min g = O(t^{-p})$. -/
theorem strong_convergence_of_fixed_p_damping_range {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (ha : 0 < a)
    (hp0 : 0 < p) (hq_lo : max 0 ((2 * p - 1) / 3) < q) (hq1 : q < 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    p < 2 ∧
      Tendsto
        (fun t ↦ ‖x t - InnerProductSpace.minNormMinimizer g hg_conv hg_smooth.continuous
          (argminSet_def g ▸ hg_argmin)‖)
        atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((p + 1 - max q (p - q)) / 2)) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p) := by
  have hq0 : 0 < q := (le_max_left 0 ((2 * p - 1) / 3)).trans_lt hq_lo
  have h2p : (2 * p - 1) / 3 < q := (le_max_right 0 ((2 * p - 1) / 3)).trans_lt hq_lo
  have hp_hi : p < (3 * q + 1) / 2 := by linarith
  exact ⟨by linarith,
    strong_convergence_case_two hg_conv hg_smooth hg_argmin ht₀ hα hq0 hq1 ha hp0 hp_hi hx⟩

/-- Critical separator $p = q + 1$ with $0 < q < 1$: along any classical trajectory, the objective
gap decays at rate $O(1 / t^{2q})$ and the velocity norm decays at rate $O(1 / t^q)$. -/
theorem pointwise_isBigO_critical_p_eq_q_add_one {g : H → ℝ} {α q a t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α q a (q + 1) t₀ u₀ v₀ x) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) :=
  isBigO_of_lt_half_p hg_conv hg_diff hg_argmin ht₀ hα hq0 (by linarith) (by linarith) ha
    (fun h2 ↦ absurd h2 (by linarith)) hx

end ParameterSpecializations

/-! ### 2. Planar Non-Strongly-Convex Quadratic Benchmark -/

section SharedHelpers

private lemma not_strongConvexOn_univ_of_flat_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ) {x y : E} (hxy : x ≠ y)
    (hx : f x = 0) (hy : f y = 0) (hmid : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 0) :
    ¬ StrongConvexOn Set.univ μ f := by
  intro hsc
  have hineq := hsc.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hx, hy, hmid] at hineq
  simp only [smul_eq_mul, mul_zero, add_zero, zero_sub] at hineq
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpos : 0 < (1 / 2 : ℝ) * (1 / 2) * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  linarith

end SharedHelpers

section PlanarQuadratic

/-- Planar convex quadratic objective $g(x_0, x_1) = (m x_0 + n x_1)^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarQuadraticObj (m n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (m * x 0 + n * x 1) ^ 2

theorem planarQuadraticObj_def (m n : ℝ) :
    planarQuadraticObj m n = fun x : EuclideanSpace ℝ (Fin 2) ↦ (m * x 0 + n * x 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem planarQuadraticObj_apply (m n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticObj m n x = (m * x 0 + n * x 1) ^ 2 := by
  rfl

private noncomputable def planarNormal (m n : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![m, n]

private lemma inner_planarNormal_eq (m n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarNormal m n, x⟫_ℝ = m * x 0 + n * x 1 := by
  rw [planarNormal, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two]
  simp [mul_comm]

private lemma planarQuadraticObj_eq_inner_sq (m n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticObj m n x = ⟪planarNormal m n, x⟫_ℝ ^ 2 := by
  rw [planarQuadraticObj_apply, inner_planarNormal_eq]

/-- The planar quadratic objective `planarQuadraticObj m n` is convex on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_planarQuadraticObj (m n : ℝ) :
    ConvexOn ℝ Set.univ (planarQuadraticObj m n) := by
  let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    (innerSL ℝ (planarNormal m n)).toLinearMap.toAffineMap
  have hsq : ConvexOn ℝ Set.univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
  exact (hsq.comp_affineMap A).congr fun x _ ↦ (planarQuadraticObj_eq_inner_sq m n x).symm

/-- The planar quadratic objective `planarQuadraticObj m n` is continuously differentiable ($C^1$)
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarQuadraticObj (m n : ℝ) :
    ContDiff ℝ 1 (planarQuadraticObj m n) := by
  have heq : planarQuadraticObj m n =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪planarNormal m n, x⟫_ℝ ^ 2 :=
    funext (planarQuadraticObj_eq_inner_sq m n)
  rw [heq]
  exact (innerSL ℝ (planarNormal m n)).contDiff.pow 2

private lemma hasGradientAt_planarQuadraticObj (m n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (planarQuadraticObj m n)
      ((2 * ⟪planarNormal m n, x⟫_ℝ) • planarNormal m n) x := by
  let w := planarNormal m n
  have heq : planarQuadraticObj m n = fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, y⟫_ℝ ^ 2 :=
    funext (planarQuadraticObj_eq_inner_sq m n)
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, y⟫_ℝ) (innerSL ℝ w) x :=
    (innerSL ℝ w).hasFDerivAt
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ⟪w, x⟫_ℝ) ⟪w, x⟫_ℝ := by
    simpa using hasDerivAt_pow 2 ⟪w, x⟫_ℝ
  have hcomp := hsq.comp_hasFDerivAt x hf
  rw [map_smul]
  exact hcomp

private lemma gradient_planarQuadraticObj_eq_clm (m n : ℝ) :
    gradient (planarQuadraticObj m n) =
      ((2 : ℝ) • (innerSL ℝ (planarNormal m n)).smulRight (planarNormal m n) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  ext x : 1
  rw [(hasGradientAt_planarQuadraticObj m n x).gradient]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

/-- The gradient of `planarQuadraticObj m n` is globally Lipschitz, and hence Lipschitz on every
subset `B` of `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzOnWith_gradient_planarQuadraticObj (m n : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ K : NNReal, LipschitzOnWith K (gradient (planarQuadraticObj m n)) B := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • (innerSL ℝ (planarNormal m n)).smulRight (planarNormal m n)
  refine ⟨‖L‖₊, ?_⟩
  rw [gradient_planarQuadraticObj_eq_clm m n]
  exact L.lipschitzWith.lipschitzOnWith

/-- When $n \ne 0$, the planar quadratic objective `planarQuadraticObj m n` fails to be
$\mu$-strongly convex on `EuclideanSpace ℝ (Fin 2)` for every $\mu > 0$, since it vanishes
identically along the line $m x_0 + n x_1 = 0$. -/
theorem not_strongConvexOn_planarQuadraticObj {m n μ : ℝ} (hn : n ≠ 0) (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (planarQuadraticObj m n) := by
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -m / n]
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = -m / n := by simp [v]
  have hv_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v := by
    intro h0
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = v 0 := congrArg (fun z ↦ z 0) h0
    simp [hv0] at h00
  have hf0 : planarQuadraticObj m n 0 = 0 := by simp
  have hfv : planarQuadraticObj m n v = 0 := by
    rw [planarQuadraticObj_apply, hv0, hv1]
    field_simp
    ring
  have hfmid : planarQuadraticObj m n ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • v) = 0 := by
    simp only [smul_zero, zero_add, planarQuadraticObj_apply, PiLp.smul_apply, smul_eq_mul,
      hv0, hv1]
    field_simp
    ring
  exact not_strongConvexOn_univ_of_flat_segment hμ hv_ne hf0 hfv hfmid

/-- The global minimizer set `argminSet (planarQuadraticObj m n)` is nonempty because `0` is a
global minimizer. -/
theorem nonempty_argminSet_planarQuadraticObj (m n : ℝ) :
    (argminSet (planarQuadraticObj m n)).Nonempty :=
  ⟨0, mem_argminSet_iff.mpr fun y ↦ by simp [sq_nonneg]⟩

/-- The global minimum value of `planarQuadraticObj m n` is `0`. -/
@[simp, grind =]
theorem minVal_planarQuadraticObj (m n : ℝ) :
    minVal (planarQuadraticObj m n) = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminSet (planarQuadraticObj m n) :=
    mem_argminSet_iff.mpr fun y ↦ by simp [sq_nonneg]
  simpa using minVal_eq_of_mem_argminSet h0

/-- When $n \ne 0$, the global minimizer set of `planarQuadraticObj m n` is the line
$\{x \in \mathbb{R}^2 \mid x_1 = -(m / n) x_0\}$. -/
theorem argminSet_planarQuadraticObj {m n : ℝ} (hn : n ≠ 0) :
    argminSet (planarQuadraticObj m n) =
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = -(m / n) * x 0} := by
  ext x
  rw [mem_argminSet_iff_eq_minVal (nonempty_argminSet_planarQuadraticObj m n),
    minVal_planarQuadraticObj, planarQuadraticObj_apply, sq_eq_zero_iff, Set.mem_ofPred_eq]
  constructor
  · intro hlin
    have hnx : n * x 1 = -(m * x 0) := by linarith
    calc x 1 = (n * x 1) / n := by field_simp
      _ = -(m * x 0) / n := by rw [hnx]
      _ = -(m / n) * x 0 := by ring
  · intro hx1
    rw [hx1]
    field_simp
    ring

/-- The unique minimum-norm global minimizer of `planarQuadraticObj m n` is `0`. -/
@[simp, grind =]
theorem minNormMinimizer_planarQuadraticObj (m n : ℝ) :
    InnerProductSpace.minNormMinimizer (planarQuadraticObj m n)
      (convexOn_planarQuadraticObj m n) (contDiff_planarQuadraticObj m n).continuous
      (argminSet_def _ ▸ nonempty_argminSet_planarQuadraticObj m n) = 0 := by
  symm
  rw [InnerProductSpace.eq_minNormMinimizer_iff]
  refine ⟨fun y _ ↦ ?_, fun z _ ↦ by simp⟩
  simp [sq_nonneg]

private lemma planarQuadraticObj_5_1_tikhonovTrajectory_sol_unique
    (q a p : ℝ) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2)) :
    let x := tikhonovTrajectory (planarQuadraticObj 5 1) (7 / 2) q a p 1 u₀ v₀
    IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) q a p 1 u₀ v₀ x ∧
      ∀ y, IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) q a p 1 u₀ v₀ y →
        Set.EqOn y x (Set.Ici 1) := by
  intro x
  have hg_conv := convexOn_planarQuadraticObj 5 1
  have hg_smooth := contDiff_planarQuadraticObj 5 1
  have hg_argmin := nonempty_argminSet_planarQuadraticObj 5 1
  have hg_lip : ∀ B : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBounded B →
      ∃ K : NNReal, LipschitzOnWith K (gradient (planarQuadraticObj 5 1)) B :=
    fun B _ ↦ lipschitzOnWith_gradient_planarQuadraticObj 5 1 B
  exact ⟨isTikhonovDynSysSolution_tikhonovTrajectory hg_conv hg_smooth hg_argmin hg_lip
      one_pos (by norm_num) hq ha hp u₀ v₀,
    fun _ hy ↦ eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution hg_smooth hg_lip one_pos hy⟩

/-- Planar quadratic numerical setup ($m = 5, n = 1, t_0 = 1, \alpha = 7 / 2, a = 1$,
$u_0 = (1, 1), v_0 = (-1, -1)$) at $p = 6 / 5$ and $q = 3 / 10$: there is a unique global
classical trajectory on $[1, \infty)$, and it converges strongly to $(0, 0)$ with velocity decay
$O(1 / t^{2 / 5})$ and objective decay $O(1 / t^{4 / 5})$. -/
theorem planar_experiment1_q03 :
    let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    let x := tikhonovTrajectory (planarQuadraticObj 5 1) (7 / 2) (3 / 10) 1 (6 / 5) 1 u₀ v₀
    IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (3 / 10) 1 (6 / 5) 1 u₀ v₀ x ∧
      (∀ y,
        IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (3 / 10) 1 (6 / 5) 1 u₀ v₀ y →
          Set.EqOn y x (Set.Ici 1)) ∧
      Tendsto x atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 / 5 : ℝ)) ∧
      ((fun t ↦ planarQuadraticObj 5 1 (x t)) =O[atTop] fun t ↦ 1 / t ^ (4 / 5 : ℝ)) := by
  intro u₀ v₀ x
  obtain ⟨hx_sol, hx_uniq⟩ :=
    planarQuadraticObj_5_1_tikhonovTrajectory_sol_unique (3 / 10) 1 (6 / 5)
      (by norm_num) one_pos (by norm_num) u₀ v₀
  obtain ⟨htend, hvel, _, hgap_hi⟩ := strong_convergence_case_one
    (convexOn_planarQuadraticObj 5 1) (contDiff_planarQuadraticObj 5 1)
    (nonempty_argminSet_planarQuadraticObj 5 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) hx_sol
  rw [minNormMinimizer_planarQuadraticObj] at htend
  have hx0 : Tendsto x atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr htend
  have hvel' : (fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 / 5 : ℝ) := by
    simpa [show (2 * (3 / 10 : ℝ) - 6 / 5 + 1) = 2 / 5 by norm_num] using hvel
  have hgap' : (fun t ↦ planarQuadraticObj 5 1 (x t)) =O[atTop] fun t ↦ 1 / t ^ (4 / 5 : ℝ) := by
    have hg := hgap_hi (by norm_num)
    simpa [minVal_planarQuadraticObj,
      show (4 * (3 / 10 : ℝ) - 2 * (6 / 5) + 2) = 4 / 5 by norm_num] using hg
  exact ⟨hx_sol, hx_uniq, hx0, hvel', hgap'⟩

/-- Planar quadratic numerical setup ($m = 5, n = 1, t_0 = 1, \alpha = 7 / 2, a = 1$,
$u_0 = (1, 1), v_0 = (-1, -1)$) at $p = 6 / 5$ and $q = 99 / 100$: there is a unique global
classical trajectory on $[1, \infty)$, and it converges strongly to $(0, 0)$ with velocity decay
$O(1 / t^{121 / 200})$ and objective decay $O(1 / t^{6 / 5})$. -/
theorem planar_experiment1_q099 :
    let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    let x := tikhonovTrajectory (planarQuadraticObj 5 1) (7 / 2) (99 / 100) 1 (6 / 5) 1 u₀ v₀
    IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (99 / 100) 1 (6 / 5) 1 u₀ v₀ x ∧
      (∀ y,
        IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (99 / 100) 1 (6 / 5) 1
          u₀ v₀ y → Set.EqOn y x (Set.Ici 1)) ∧
      Tendsto x atTop (𝓝 0) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (121 / 200 : ℝ)) ∧
      ((fun t ↦ planarQuadraticObj 5 1 (x t)) =O[atTop] fun t ↦ 1 / t ^ (6 / 5 : ℝ)) := by
  intro u₀ v₀ x
  obtain ⟨hx_sol, hx_uniq⟩ :=
    planarQuadraticObj_5_1_tikhonovTrajectory_sol_unique (99 / 100) 1 (6 / 5)
      (by norm_num) one_pos (by norm_num) u₀ v₀
  obtain ⟨htend, hvel, hgap⟩ := strong_convergence_case_two
    (convexOn_planarQuadraticObj 5 1) (contDiff_planarQuadraticObj 5 1)
    (nonempty_argminSet_planarQuadraticObj 5 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) hx_sol
  rw [minNormMinimizer_planarQuadraticObj] at htend
  have hx0 : Tendsto x atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr htend
  have hexp : ((6 / 5 : ℝ) + 1 - max (99 / 100 : ℝ) ((6 / 5 : ℝ) - 99 / 100)) / 2 = 121 / 200 := by
    rw [max_eq_left (by norm_num)]
    norm_num
  rw [hexp] at hvel
  have hgap' : (fun t ↦ planarQuadraticObj 5 1 (x t)) =O[atTop] fun t ↦ 1 / t ^ (6 / 5 : ℝ) := by
    simpa only [minVal_planarQuadraticObj, sub_zero] using hgap
  exact ⟨hx_sol, hx_uniq, hx0, hvel, hgap'⟩

/-- Planar quadratic numerical setup ($m = 5, n = 1, t_0 = 1, \alpha = 7 / 2, q = 7 / 10$,
$u_0 = (1, 1), v_0 = (-1, -1)$) in the weak-convergence regime ($a = 1, p = 9 / 5$) and at the
critical boundary ($a = 21 / 100, p = 2$): there is a unique global classical trajectory on
$[1, \infty)$, which is bounded, satisfies the $L^1([1, \infty))$ energy integrals, achieves the
rates $\|\dot{x}(t)\| = o(1 / t^{7 / 10})$ and $g(x(t)) = o(1 / t^{7 / 5})$, and converges weakly
to a unique minimizer on the line $x_1 = -5 x_0$. -/
theorem planar_experiment2_weak_and_boundary {a p : ℝ}
    (h_param : (a = 1 ∧ p = (9 / 5 : ℝ)) ∨ (a = (21 / 100 : ℝ) ∧ p = 2)) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
    let x := tikhonovTrajectory (planarQuadraticObj 5 1) (7 / 2) (7 / 10) a p 1 u₀ v₀
    IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (7 / 10) a p 1 u₀ v₀ x ∧
      (∀ y,
        IsTikhonovDynSysSolution (planarQuadraticObj 5 1) (7 / 2) (7 / 10) a p 1 u₀ v₀ y →
          Set.EqOn y x (Set.Ici 1)) ∧
      Bornology.IsBounded (x '' Set.Ici 1) ∧
      IntegrableOn (fun t ↦ t ^ (7 / 10 : ℝ) * ‖deriv x t‖ ^ 2) (Set.Ici 1)
        MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ (7 / 10 : ℝ) * planarQuadraticObj 5 1 (x t)) (Set.Ici 1)
        MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ (7 / 10 : ℝ)) ∧
      ((fun t ↦ planarQuadraticObj 5 1 (x t)) =o[atTop] fun t ↦ 1 / t ^ (7 / 5 : ℝ)) ∧
      (∃! x_star : EuclideanSpace ℝ (Fin 2),
        x_star 1 = -5 * x_star 0 ∧
          Filter.Tendsto (fun t ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (x t)) Filter.atTop
            (nhds (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) x_star))) := by
  intro u₀ v₀ x
  have ha_pos : 0 < a := by rcases h_param with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hp_pos : 0 < p := by rcases h_param with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hp_reg : ((7 / 10 : ℝ) + 1 < p ∧ p < 2) ∨ (p = 2 ∧ (7 / 10 : ℝ) * (1 - 7 / 10) ≤ a) := by
    rcases h_param with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; norm_num
    · right; norm_num
  obtain ⟨hx_sol, hx_uniq⟩ :=
    planarQuadraticObj_5_1_tikhonovTrajectory_sol_unique (7 / 10) a p
      (by norm_num) ha_pos hp_pos u₀ v₀
  obtain ⟨hbdd, hint_vel, hint_gap, ho_vel, ho_gap, _, hweak⟩ :=
    weak_convergence_regime_summary
      (convexOn_planarQuadraticObj 5 1)
      ((contDiff_planarQuadraticObj 5 1).differentiable one_ne_zero)
      (nonempty_argminSet_planarQuadraticObj 5 1)
      one_pos (by norm_num) ha_pos (by norm_num) (by norm_num) hp_reg hx_sol
  have harg : argminSet (planarQuadraticObj 5 1) =
      {z : EuclideanSpace ℝ (Fin 2) | z 1 = -5 * z 0} := by
    simpa using argminSet_planarQuadraticObj (m := 5) (n := 1) one_ne_zero
  rw [harg] at hweak
  simp only [minVal_planarQuadraticObj, sub_zero,
    show (2 * (7 / 10 : ℝ)) = 7 / 5 by norm_num] at hint_gap ho_gap
  exact ⟨hx_sol, hx_uniq, hbdd, hint_vel, hint_gap, ho_vel, ho_gap, hweak⟩

end PlanarQuadratic

/-! ### 3. Infinite-Dimensional `ℓ²(ℕ)` Non-Zero Minimum-Norm Benchmark -/

section L2Benchmark

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have horth : Orthonormal ℝ e := by
    refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
    · dsimp [e]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    · dsimp [e]
      rw [lp.inner_single_left,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) hmn,
        inner_zero_right]
  exact Module.Finite.not_linearIndependent_of_infinite e horth.linearIndependent

/-- `InnerProductSpace.shiftedHyperplaneSqL2` is convex on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convexOn_shiftedHyperplaneSqL2 :
    ConvexOn ℝ Set.univ InnerProductSpace.shiftedHyperplaneSqL2 := by
  obtain ⟨hg_conv, _⟩ := InnerProductSpace.convexTikhonov_shiftedHyperplaneSqL2_witness
  exact hg_conv

/-- `InnerProductSpace.shiftedHyperplaneSqL2` is continuously differentiable ($C^1$) on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem contDiff_shiftedHyperplaneSqL2 :
    ContDiff ℝ 1 InnerProductSpace.shiftedHyperplaneSqL2 := by
  rw [InnerProductSpace.shiftedHyperplaneSqL2_def]
  exact ((innerSL ℝ (lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)).contDiff.sub
    contDiff_const).pow 2

private lemma hasGradientAt_shiftedHyperplaneSqL2_eq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    HasGradientAt InnerProductSpace.shiftedHyperplaneSqL2 ((2 * (⟪e₀, x⟫_ℝ - 1)) • e₀) x := by
  intro e₀
  rw [InnerProductSpace.shiftedHyperplaneSqL2_def, hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪e₀, y⟫_ℝ - 1) (innerSL ℝ e₀) x :=
    (innerSL ℝ e₀).hasFDerivAt.sub_const 1
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (⟪e₀, x⟫_ℝ - 1)) (⟪e₀, x⟫_ℝ - 1) := by
    simpa using hasDerivAt_pow 2 (⟪e₀, x⟫_ℝ - 1)
  have hcomp := hsq.comp_hasFDerivAt x hf
  rw [map_smul]
  exact hcomp

private lemma gradient_shiftedHyperplaneSqL2_eq :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    gradient InnerProductSpace.shiftedHyperplaneSqL2 =
      fun x ↦ ((2 : ℝ) • (innerSL ℝ e₀).smulRight e₀) x - (2 : ℝ) • e₀ := by
  intro e₀
  ext x : 1
  rw [(hasGradientAt_shiftedHyperplaneSqL2_eq x).gradient]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [mul_sub, mul_one, sub_smul, smul_smul]

/-- The gradient of `InnerProductSpace.shiftedHyperplaneSqL2` is globally Lipschitz, and hence
Lipschitz on every subset `B` of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lipschitzOnWith_gradient_shiftedHyperplaneSqL2
    (B : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :
    ∃ K : NNReal, LipschitzOnWith K (gradient InnerProductSpace.shiftedHyperplaneSqL2) B := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  let L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (2 : ℝ) • (innerSL ℝ e₀).smulRight e₀
  refine ⟨‖L‖₊, ?_⟩
  rw [gradient_shiftedHyperplaneSqL2_eq]
  refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
  rw [dist_sub_right]
  exact L.lipschitzWith.dist_le_mul x y

/-- `InnerProductSpace.shiftedHyperplaneSqL2` is not $\mu$-strongly convex on
`lp (fun _ : ℕ ↦ ℝ) 2` for any $\mu > 0$. -/
theorem not_strongConvexOn_shiftedHyperplaneSqL2 {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ InnerProductSpace.shiftedHyperplaneSqL2 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (1 : ℕ) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he₀_self : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀_e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]
    rw [lp.inner_single_left,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) (by decide),
      inner_zero_right]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hn : ‖e₁‖ = 1 := by
      dsimp [e₁]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hxy : e₀ ≠ e₀ + e₁ := fun h ↦ he₁_ne (add_left_cancel (h.symm.trans (add_zero e₀).symm))
  have hx : InnerProductSpace.shiftedHyperplaneSqL2 e₀ = 0 := by
    rw [InnerProductSpace.shiftedHyperplaneSqL2_apply, he₀_self]
    norm_num
  have hy : InnerProductSpace.shiftedHyperplaneSqL2 (e₀ + e₁) = 0 := by
    rw [InnerProductSpace.shiftedHyperplaneSqL2_apply, inner_add_right, he₀_self, he₀_e₁]
    norm_num
  have hmid : InnerProductSpace.shiftedHyperplaneSqL2
      ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (e₀ + e₁)) = 0 := by
    rw [InnerProductSpace.shiftedHyperplaneSqL2_apply, inner_add_right, inner_smul_right,
      inner_smul_right, inner_add_right, he₀_self, he₀_e₁]
    norm_num
  exact not_strongConvexOn_univ_of_flat_segment hμ hxy hx hy hmid

/-- The global minimizer set `argminSet InnerProductSpace.shiftedHyperplaneSqL2` is infinite. -/
theorem infinite_argminSet_shiftedHyperplaneSqL2 :
    (argminSet InnerProductSpace.shiftedHyperplaneSqL2).Infinite := by
  obtain ⟨_, _, _, _, hinf, _⟩ := InnerProductSpace.convexTikhonov_shiftedHyperplaneSqL2_witness
  rwa [argminSet_def]

/-- The global minimum value of `InnerProductSpace.shiftedHyperplaneSqL2` is `0`. -/
@[simp, grind =]
theorem minVal_shiftedHyperplaneSqL2 :
    minVal InnerProductSpace.shiftedHyperplaneSqL2 = 0 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he₀_val : InnerProductSpace.shiftedHyperplaneSqL2 e₀ = 0 := by
    rw [InnerProductSpace.shiftedHyperplaneSqL2_apply, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have he₀_mem : e₀ ∈ argminSet InnerProductSpace.shiftedHyperplaneSqL2 := by
    rw [mem_argminSet_iff]
    intro y
    rw [he₀_val, InnerProductSpace.shiftedHyperplaneSqL2_apply]
    exact sq_nonneg _
  rw [minVal_eq_of_mem_argminSet he₀_mem, he₀_val]

/-- The minimum-norm global minimizer of `InnerProductSpace.shiftedHyperplaneSqL2` is the unit
basis vector `lp.single 2 0 1`, which is strictly nonzero of norm `1`. -/
theorem minNormMinimizer_shiftedHyperplaneSqL2 :
    InnerProductSpace.minNormMinimizer InnerProductSpace.shiftedHyperplaneSqL2
      convexOn_shiftedHyperplaneSqL2 contDiff_shiftedHyperplaneSqL2.continuous
      (argminSet_def _ ▸ infinite_argminSet_shiftedHyperplaneSqL2.nonempty) =
        lp.single 2 (0 : ℕ) (1 : ℝ) ∧
      (lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 ∧
      ‖(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  obtain ⟨hg_conv, hg_diff, hne, he₀_ne, _, hmin, _⟩ :=
    InnerProductSpace.convexTikhonov_shiftedHyperplaneSqL2_witness
  have hnorm : ‖(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  exact ⟨hmin, he₀_ne, hnorm⟩

/-- Simultaneous verification of all standing assumptions on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2` for `InnerProductSpace.shiftedHyperplaneSqL2`. -/
theorem shiftedHyperplaneSqL2_standing_assumptions :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ConvexOn ℝ Set.univ InnerProductSpace.shiftedHyperplaneSqL2 ∧
      ContDiff ℝ 1 InnerProductSpace.shiftedHyperplaneSqL2 ∧
      (∀ B : Set (lp (fun _ : ℕ ↦ ℝ) 2), Bornology.IsBounded B →
        ∃ K : NNReal, LipschitzOnWith K (gradient InnerProductSpace.shiftedHyperplaneSqL2) B) ∧
      (∀ μ > 0, ¬ StrongConvexOn Set.univ μ InnerProductSpace.shiftedHyperplaneSqL2) ∧
      (argminSet InnerProductSpace.shiftedHyperplaneSqL2).Infinite ∧
      minVal InnerProductSpace.shiftedHyperplaneSqL2 = 0 :=
  ⟨not_finiteDimensional_lp_nat_two,
    convexOn_shiftedHyperplaneSqL2,
    contDiff_shiftedHyperplaneSqL2,
    fun B _ ↦ lipschitzOnWith_gradient_shiftedHyperplaneSqL2 B,
    fun _ hμ ↦ not_strongConvexOn_shiftedHyperplaneSqL2 hμ,
    infinite_argminSet_shiftedHyperplaneSqL2,
    minVal_shiftedHyperplaneSqL2⟩

/-- End-to-end strong-convergence benchmark on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`: for
`0 < q < 1`, `0 < p < q + 1`, and arbitrary initial data `(u₀, v₀)`, the Cauchy problem for
`InnerProductSpace.shiftedHyperplaneSqL2` admits a unique classical solution on `[t₀, ∞)` that
converges strongly in `ℓ²(ℕ)` to the nonzero minimum-norm minimizer `lp.single 2 0 1` together with
all subregime velocity and objective decay rates. -/
theorem shiftedHyperplaneSqL2_strong_convergence_benchmark {α q a p t₀ : ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (u₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    let x := tikhonovTrajectory InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀
    e₀ ≠ 0 ∧
      IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ x ∧
      (∀ y,
        IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ y →
          Set.EqOn y x (Set.Ici t₀)) ∧
      Tendsto (fun t ↦ ‖x t - e₀‖) atTop (𝓝 0) ∧
      ((3 * q + 1) / 2 ≤ p →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (2 * q - p + 1)) ∧
        (p ≤ (4 * q + 2) / 3 →
          ((fun t ↦ InnerProductSpace.shiftedHyperplaneSqL2 (x t)) =O[atTop]
            fun t ↦ 1 / t ^ p)) ∧
        ((4 * q + 2) / 3 < p →
          ((fun t ↦ InnerProductSpace.shiftedHyperplaneSqL2 (x t)) =O[atTop]
            fun t ↦ 1 / t ^ (4 * q - 2 * p + 2)))) ∧
      (p < (3 * q + 1) / 2 →
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((p + 1 - max q (p - q)) / 2)) ∧
        ((fun t ↦ InnerProductSpace.shiftedHyperplaneSqL2 (x t)) =O[atTop]
          fun t ↦ 1 / t ^ p)) := by
  intro e₀ x
  have hg_conv := convexOn_shiftedHyperplaneSqL2
  have hg_smooth := contDiff_shiftedHyperplaneSqL2
  have hg_argmin := infinite_argminSet_shiftedHyperplaneSqL2.nonempty
  have hg_lip : ∀ B : Set (lp (fun _ : ℕ ↦ ℝ) 2), Bornology.IsBounded B →
      ∃ K : NNReal, LipschitzOnWith K (gradient InnerProductSpace.shiftedHyperplaneSqL2) B :=
    fun B _ ↦ lipschitzOnWith_gradient_shiftedHyperplaneSqL2 B
  obtain ⟨hmin_eq, he₀_ne, _⟩ := minNormMinimizer_shiftedHyperplaneSqL2
  have hx_sol := isTikhonovDynSysSolution_tikhonovTrajectory
    hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp0 u₀ v₀
  have hx_uniq : ∀ y,
      IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ y →
        Set.EqOn y x (Set.Ici t₀) :=
    fun _ hy ↦ eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution hg_smooth hg_lip ht₀ hy
  obtain ⟨htend, hcase1, hcase2⟩ := tikhonovTrajectory_strong_convergence_and_rates
    hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 hq1 ha hp0 hpq u₀ v₀
  rw [hmin_eq] at htend
  simp only [minVal_shiftedHyperplaneSqL2, sub_zero] at hcase1 hcase2
  exact ⟨he₀_ne, hx_sol, hx_uniq, htend, hcase1, hcase2⟩

/-- End-to-end weak-convergence benchmark on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`: when
`0 < q < 1` and either `q + 1 < p < 2` or `p = 2` with `q * (1 - q) ≤ a`, for arbitrary initial
data `(u₀, v₀)` the unique classical trajectory is bounded, satisfies the $L^1([t_0, \infty))$
energy integrals and $o$-rates, admits anchor-distance limits against every global minimizer, and
converges weakly in `ℓ²(ℕ)` to a unique global minimizer. -/
theorem shiftedHyperplaneSqL2_weak_convergence_benchmark {α q a p t₀ : ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (ha : 0 < a) (hq0 : 0 < q) (hq1 : q < 1)
    (hp_regime : (q + 1 < p ∧ p < 2) ∨ (p = 2 ∧ q * (1 - q) ≤ a))
    (u₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    let x := tikhonovTrajectory InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀
    IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ x ∧
      (∀ y,
        IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ y →
          Set.EqOn y x (Set.Ici t₀)) ∧
      Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ q * InnerProductSpace.shiftedHyperplaneSqL2 (x t)) (Set.Ici t₀)
        MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ InnerProductSpace.shiftedHyperplaneSqL2 (x t)) =o[atTop]
        fun t ↦ 1 / t ^ (2 * q)) ∧
      (∀ x_star ∈ argminSet InnerProductSpace.shiftedHyperplaneSqL2,
        ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - x_star‖) Filter.atTop (nhds l)) ∧
      (∃! x_star : lp (fun _ : ℕ ↦ ℝ) 2,
        x_star ∈ argminSet InnerProductSpace.shiftedHyperplaneSqL2 ∧
          Filter.Tendsto (fun t ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x t)) Filter.atTop
            (nhds (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x_star))) := by
  intro x
  have hg_conv := convexOn_shiftedHyperplaneSqL2
  have hg_smooth := contDiff_shiftedHyperplaneSqL2
  have hg_argmin := infinite_argminSet_shiftedHyperplaneSqL2.nonempty
  have hg_lip : ∀ B : Set (lp (fun _ : ℕ ↦ ℝ) 2), Bornology.IsBounded B →
      ∃ K : NNReal, LipschitzOnWith K (gradient InnerProductSpace.shiftedHyperplaneSqL2) B :=
    fun B _ ↦ lipschitzOnWith_gradient_shiftedHyperplaneSqL2 B
  have hp0 : 0 < p := by rcases hp_regime with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hx_sol := isTikhonovDynSysSolution_tikhonovTrajectory
    hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp0 u₀ v₀
  have hx_uniq : ∀ y,
      IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q a p t₀ u₀ v₀ y →
        Set.EqOn y x (Set.Ici t₀) :=
    fun _ hy ↦ eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution hg_smooth hg_lip ht₀ hy
  obtain ⟨hbdd, hint_vel, hint_gap, ho_vel, ho_gap, hlim, hweak⟩ :=
    weak_convergence_regime_summary hg_conv (hg_smooth.differentiable one_ne_zero) hg_argmin
      ht₀ hα ha hq0 hq1 hp_regime hx_sol
  simp only [minVal_shiftedHyperplaneSqL2, sub_zero] at hint_gap ho_gap
  exact ⟨hx_sol, hx_uniq, hbdd, hint_vel, hint_gap, ho_vel, ho_gap, hlim, hweak⟩

/-- Explicit boundary specialization $p = 2, a = q(1 - q)$ ($0 < q < 1$) of
`shiftedHyperplaneSqL2_weak_convergence_benchmark` on infinite-dimensional
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem shiftedHyperplaneSqL2_boundary_p_eq_two {α q t₀ : ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (u₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    let x :=
      tikhonovTrajectory InnerProductSpace.shiftedHyperplaneSqL2 α q (q * (1 - q)) 2 t₀ u₀ v₀
    IsTikhonovDynSysSolution InnerProductSpace.shiftedHyperplaneSqL2 α q (q * (1 - q)) 2 t₀
        u₀ v₀ x ∧
      Bornology.IsBounded (x '' Set.Ici t₀) ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ InnerProductSpace.shiftedHyperplaneSqL2 (x t)) =o[atTop]
        fun t ↦ 1 / t ^ (2 * q)) ∧
      (∃! x_star : lp (fun _ : ℕ ↦ ℝ) 2,
        x_star ∈ argminSet InnerProductSpace.shiftedHyperplaneSqL2 ∧
          Filter.Tendsto (fun t ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x t)) Filter.atTop
            (nhds (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x_star))) := by
  have ha : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  obtain ⟨hx_sol, _, hbdd, _, _, ho_vel, ho_gap, _, hweak⟩ :=
    shiftedHyperplaneSqL2_weak_convergence_benchmark ht₀ hα ha hq0 hq1 (Or.inr ⟨rfl, le_rfl⟩)
      u₀ v₀
  exact ⟨hx_sol, hbdd, ho_vel, ho_gap, hweak⟩

end L2Benchmark

end Papers.arxiv_2202_08980
