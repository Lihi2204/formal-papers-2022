module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09571.Problem
public import Papers.arxiv_2205_09571.Drift
public import Papers.arxiv_2205_09571.Analysis
public import Papers.arxiv_2205_09571.Models
public import Papers.arxiv_2205_09571.Examples
public import Papers.arxiv_2205_09571.LogisticRegression

import Mathlib.Tactic

/-!
# Convergence Guarantees, Applications, and Model-Domination Counterexample

Formalizes the main regret and constraint-violation convergence theorems for the delayed and
zero-delay Model-based Augmented Lagrangian Method (MALM), time-average `O(1 / √T)` convergence
rates, concrete intended-domain instantiations on all three Section 4 applications (network
resource allocation, online logistic regression, and delayed online QCQP), and a counterexample
demonstrating why global rather than domain-restricted lower-model domination is needed, from Liu,
Xiao, and Zhang, *Augmented Lagrangian Methods for Time-varying Constrained Online Convex
Optimization* (`arXiv:2205.09571`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_09571.delayed_malm_regret_le`,
  `Papers.arxiv_2205_09571.delayed_malm_canonical_regret_le`,
  `Papers.arxiv_2205_09571.delayed_malm_timeAvg_regret_le`:
  `O(√((τ + 1) T))` static regret and `O(√((τ + 1) / T))` time-average regret bounds for delayed
  MALM and its canonical rollout.
- `Papers.arxiv_2205_09571.delayed_malm_violation_le`,
  `Papers.arxiv_2205_09571.delayed_malm_canonical_violation_le`,
  `Papers.arxiv_2205_09571.delayed_malm_timeAvg_violation_le`,
  `Papers.arxiv_2205_09571.delayed_malm_dynamicViolation_le`:
  `O((τ + 1)^(3/2) √T)` coordinatewise and dynamic constraint-violation bounds and `O(1 / √T)`
  time-average violation bounds for delayed MALM when `T > (τ + 1) p κg^2`.
- `Papers.arxiv_2205_09571.malm_regret_le`, `Papers.arxiv_2205_09571.malm_violation_le`,
  `Papers.arxiv_2205_09571.malm_dynamicViolation_le`,
  `Papers.arxiv_2205_09571.malm_canonical_regret_and_violation_le`,
  `Papers.arxiv_2205_09571.malm_timeAvg_regret_le`,
  `Papers.arxiv_2205_09571.malm_timeAvg_violation_le`:
  `O(√T)` cumulative and `O(1 / √T)` time-average zero-delay (`τ = 0`) specializations.
- `Papers.arxiv_2205_09571.oqcqp_delayed_malm_witness`,
  `Papers.arxiv_2205_09571.nra_zero_delay_malm_witness`,
  `Papers.arxiv_2205_09571.olg_zero_delay_malm_witness`:
  jointly inhabited intended-domain witnesses on delayed OQCQP (`τ = 1`, plain model), undelayed
  network resource allocation (`τ = 0`, plain model), and undelayed online logistic regression
  (`τ = 0`, linearized model).
- `Papers.arxiv_2205_09571.erratum_local_model_refutes_recur_and_regret`:
  concrete counterexample showing that domain-restricted model domination (`IsLocalLowerModel`)
  satisfies all standing problem assumptions (including closedness of `C`) yet violates the
  subgradient lower bound, the dual recurrence inequality, and the `O(√T)` regret bound.

## Source correspondence

- `delayed_malm_regret_le`, `delayed_malm_canonical_regret_le`: Section 3.3, `\label{th:regret}`.
- `delayed_malm_violation_le`, `delayed_malm_canonical_violation_le`:
  Section 3.3, `\label{th:constraint}`.
- `delayed_malm_timeAvg_regret_le`, `delayed_malm_timeAvg_violation_le`,
  `malm_timeAvg_regret_le`, `malm_timeAvg_violation_le`, `delayed_malm_dynamicViolation_le`,
  `malm_dynamicViolation_le`: Section 2.1, `\label{rem:1}`.
- `malm_regret_le`, `malm_violation_le`, `malm_canonical_regret_and_violation_le`:
  Section 2.2, `\label{th:MALM}`.
- `nra_zero_delay_malm_witness`, `olg_zero_delay_malm_witness`, `oqcqp_delayed_malm_witness`:
  Section 4.1, Section 4.2, and
  Section 4.3.
- `erratum_local_model_refutes_recur_and_regret`: Section 3.2, and `\label{lem:recur}`.

## Formalization Notes

Assumption 4 in `TVOCO_LXZ_arxiv.tex` requires lower-model domination
$F_{t,x}(y) \leq f_t(y)$ only for $y \in \mathcal{C}$ (`IsLocalLowerModel`), whereas the proof in
Section 3.2 requires ambient-space domination to deduce
$\partial F_{t,x}(x) \subseteq \partial f_t(x)$ at boundary points of $\mathcal{C}$.
`erratum_local_model_refutes_recur_and_regret` provides a concrete bounded one-dimensional instance
with $\mathcal{C} = [0, 1]$, $T = 100$, $\tau = 0$, $\alpha = 10$, $\sigma = 1/10$, and
$x_0 = 0$ satisfying `IsLocalLowerModel` and all standing assumptions, for which the model lower
bound, the dual-norm recurrence inequality, and the static regret bound all fail.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_09571

/-! ### Delayed MALM regret guarantees -/

section DelayedRegret

private lemma inner_nonneg_nonpos_le_zero {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)}
    (hu : ∀ i : Fin p, 0 ≤ u i) (hv : ∀ i : Fin p, v i ≤ 0) :
    ⟪u, v⟫_ℝ ≤ 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hv i) (hu i)

private lemma quad_linear_complete_square {α κ d : ℝ} (hα : 0 < α) :
    κ * d - (α / 2) * d ^ 2 ≤ κ ^ 2 / (2 * α) := by
  have hsq : 0 ≤ (α * d - κ) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ (2 * α) * (κ ^ 2 / (2 * α) - (κ * d - (α / 2) * d ^ 2)) := by
    have heq : (2 * α) * (κ ^ 2 / (2 * α) - (κ * d - (α / 2) * d ^ 2)) = (α * d - κ) ^ 2 := by
      field_simp
      ring
    linarith
  have hnonneg : 0 ≤ κ ^ 2 / (2 * α) - (κ * d - (α / 2) * d ^ 2) :=
    nonneg_of_mul_nonneg_right hmul (by positivity)
  linarith

/-- Static regret bound for any delayed MALM trajectory with stepsizes
`α = √(T / (τ + 1))` and `σ = √((τ + 1) / T)`. -/
theorem delayed_malm_regret_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg νg : ℝ}
    {x₀ xStar : E} {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C)
    (hxStar : IsOfflineOpt C f g T xStar) :
    regret f x xStar T ≤ (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hτ_pos : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hσ_pos : 0 < σ := by rw [hσ]; positivity
  have hxStar_mem : xStar ∈ C := ((isOfflineOpt_def C f g T xStar).mp hxStar).1
  have hxStar_feas : ∀ t < T, ∀ i : Fin p, g t xStar i ≤ 0 :=
    ((isOfflineOpt_def C f g T xStar).mp hxStar).2.1
  have hBd := (hasBoundedDiam_def C D).mp hD
  have hstep_sum : ∀ l ∈ Finset.range T,
      f l (x l) - f l xStar + (1 / (2 * σ)) * (‖lam (τ + l + 1)‖ ^ 2 - ‖lam (τ + l)‖ ^ 2) ≤
        κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2 +
          (α / 2) * (‖xStar - x l‖ ^ 2 - ‖xStar - x (τ + l + 1)‖ ^ 2) := by
    intro l hl
    have hlT : l < T := Finset.mem_range.mp hl
    have hcomp := malm_step_comparison_ineq hC hSub hModel hσ_pos hα_pos htraj hx₀
      (t := τ + l) (Nat.le_add_right τ l) (by omega) hxStar_mem
    rw [Nat.add_sub_cancel_left] at hcomp
    have hlam_nn : ∀ i : Fin p, 0 ≤ lam (τ + l) i :=
      malmDual_nonneg_of_traj htraj (τ + l) (by omega)
    have hinner_le : ⟪lam (τ + l), g l xStar⟫_ℝ ≤ 0 :=
      inner_nonneg_nonpos_le_zero hlam_nn (hxStar_feas l hlT)
    have hquad : κf * ‖x (τ + l + 1) - x l‖ - (α / 2) * ‖x (τ + l + 1) - x l‖ ^ 2 ≤
        κf ^ 2 / (2 * α) :=
      quad_linear_complete_square hα_pos
    linarith
  have hsum_le := Finset.sum_le_sum hstep_sum
  have hlhs_lam :
      ∑ l ∈ Finset.range T, (1 / (2 * σ)) * (‖lam (τ + l + 1)‖ ^ 2 - ‖lam (τ + l)‖ ^ 2) =
        (1 / (2 * σ)) * (‖lam (τ + T)‖ ^ 2 - ‖lam τ‖ ^ 2) := by
    have hidx : ∀ l, τ + l + 1 = τ + (l + 1) := fun l ↦ by omega
    simp_rw [hidx]
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun l ↦ ‖lam (τ + l)‖ ^ 2) T, add_zero]
  have hlamτ : lam τ = 0 := (((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).1 τ le_rfl).2
  have hlhs_lam_nn :
      0 ≤ ∑ l ∈ Finset.range T,
        (1 / (2 * σ)) * (‖lam (τ + l + 1)‖ ^ 2 - ‖lam (τ + l)‖ ^ 2) := by
    rw [hlhs_lam, hlamτ, norm_zero, zero_pow two_ne_zero, sub_zero]
    positivity
  have hdelay_le :
      ∑ l ∈ Finset.range T, (‖xStar - x l‖ ^ 2 - ‖xStar - x (τ + l + 1)‖ ^ 2) ≤
        ((τ : ℝ) + 1) * D ^ 2 := by
    have hdel := delayed_diff_sum_le_on (w := fun m ↦ ‖xStar - x m‖ ^ 2) (W := D ^ 2)
      (t := τ) (s := T) le_rfl (fun _ _ _ ↦ sq_nonneg _) fun m _ hm2 ↦ by
        have hxm : x m ∈ C := malmPrimal_mem_of_traj htraj hx₀ m hm2
        exact (sq_le_sq₀ (norm_nonneg _) hBd.1.le).mpr (hBd.2 xStar hxStar_mem (x m) hxm)
    simpa only [Nat.sub_self, Nat.zero_add] using hdel
  have hrhs_bound :
      regret f x xStar T ≤
        (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) * (T : ℝ) +
          (α / 2) * (((τ : ℝ) + 1) * D ^ 2) := by
    rw [regret_def]
    rw [Finset.sum_add_distrib] at hsum_le
    rw [hlhs_lam] at hsum_le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_le
    have hlhs_lam_nn' : 0 ≤ (1 / (2 * σ)) * (‖lam (τ + T)‖ ^ 2 - ‖lam τ‖ ^ 2) := by
      rw [← hlhs_lam]
      exact hlhs_lam_nn
    have hmul_delay :
        (α / 2) * ∑ l ∈ Finset.range T, (‖xStar - x l‖ ^ 2 - ‖xStar - x (τ + l + 1)‖ ^ 2) ≤
          (α / 2) * (((τ : ℝ) + 1) * D ^ 2) :=
      mul_le_mul_of_nonneg_left hdelay_le (by positivity)
    linarith
  have hT_div_α : (T : ℝ) / α = √(((τ : ℝ) + 1) * (T : ℝ)) := by
    rw [hα, Real.sqrt_div hT_pos.le]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      (T : ℝ) / (√(T : ℝ) / √((τ : ℝ) + 1))
          = (√(T : ℝ) * √(T : ℝ)) / (√(T : ℝ) / √((τ : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hT_pos.le]
      _ = √((τ : ℝ) + 1) * √(T : ℝ) := by field_simp [hsqrt_T, hsqrt_τ]
      _ = √(((τ : ℝ) + 1) * (T : ℝ)) := (Real.sqrt_mul hτ_pos.le (T : ℝ)).symm
  have hσ_mul_T : σ * (T : ℝ) = √(((τ : ℝ) + 1) * (T : ℝ)) := by
    rw [hσ, Real.sqrt_div hτ_pos.le]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc
      (√((τ : ℝ) + 1) / √(T : ℝ)) * (T : ℝ)
          = (√((τ : ℝ) + 1) / √(T : ℝ)) * (√(T : ℝ) * √(T : ℝ)) := by
            rw [Real.mul_self_sqrt hT_pos.le]
      _ = √((τ : ℝ) + 1) * √(T : ℝ) := by field_simp [hsqrt_T]
      _ = √(((τ : ℝ) + 1) * (T : ℝ)) := (Real.sqrt_mul hτ_pos.le (T : ℝ)).symm
  have hα_mul_τ : α * ((τ : ℝ) + 1) = √(((τ : ℝ) + 1) * (T : ℝ)) := by
    rw [hα, Real.sqrt_div hT_pos.le]
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      (√(T : ℝ) / √((τ : ℝ) + 1)) * ((τ : ℝ) + 1)
          = (√(T : ℝ) / √((τ : ℝ) + 1)) * (√((τ : ℝ) + 1) * √((τ : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hτ_pos.le]
      _ = √((τ : ℝ) + 1) * √(T : ℝ) := by field_simp [hsqrt_τ]
      _ = √(((τ : ℝ) + 1) * (T : ℝ)) := (Real.sqrt_mul hτ_pos.le (T : ℝ)).symm
  have hrhs_eq :
      (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) * (T : ℝ) + (α / 2) * (((τ : ℝ) + 1) * D ^ 2) =
        (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) * (T : ℝ)) := by
    calc
      (κf ^ 2 / (2 * α) + (σ / 2) * νg ^ 2) * (T : ℝ) + (α / 2) * (((τ : ℝ) + 1) * D ^ 2)
          = κf ^ 2 / 2 * ((T : ℝ) / α) + νg ^ 2 / 2 * (σ * (T : ℝ)) +
              D ^ 2 / 2 * (α * ((τ : ℝ) + 1)) := by ring
      _ = (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) * (T : ℝ)) := by
            rw [hT_div_α, hσ_mul_T, hα_mul_τ]
            ring
  linarith

/-- Existence of an offline optimum and `O(√((τ + 1) T))` static regret guarantee for the
canonical delayed MALM rollout on a closed bounded convex domain under Slater's condition. -/
theorem delayed_malm_canonical_regret_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {τ T : ℕ}
    (hT : 0 < T) (hC_closed : IsClosed C) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hSlater : HasSlaterPoint C g T ε₀ xHat)
    (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (hx₀ : x₀ ∈ C) :
    ∃ xStar, IsOfflineOpt C f g T xStar ∧
      regret f (malmPrimal C F G σ α τ x₀) xStar T ≤
        (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) * (T : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := exists_offlineOpt hC_closed hD hSub hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have htraj := malmState_isMalmDelayTraj F G σ α τ T hC_closed hD.isBounded hx₀
    (fun t ht x hx ↦ (hM.2 t ht x hx).1)
    (fun t ht x hx i ↦ ((hM.2 t ht x hx).2.2.2.1 i).1)
  exact ⟨xStar, hxStar, delayed_malm_regret_le hT hC hD hSub hModel hα hσ htraj hx₀ hxStar⟩

/-- Time-average static regret bound `O(√((τ + 1) / T))` for delayed MALM (`Remark 1`). -/
theorem delayed_malm_timeAvg_regret_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg νg : ℝ}
    {x₀ xStar : E} {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C)
    (hxStar : IsOfflineOpt C f g T xStar) :
    regret f x xStar T / (T : ℝ) ≤
      (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hτ_nn : (0 : ℝ) ≤ (τ : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right
    (delayed_malm_regret_le hT hC hD hSub hModel hα hσ htraj hx₀ hxStar) hT_pos.le
  have hsqrt_eq : √(((τ : ℝ) + 1) * (T : ℝ)) / (T : ℝ) = √(((τ : ℝ) + 1) / (T : ℝ)) := by
    rw [Real.sqrt_mul hτ_nn, Real.sqrt_div hτ_nn]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc
      (√((τ : ℝ) + 1) * √(T : ℝ)) / (T : ℝ)
          = (√((τ : ℝ) + 1) * √(T : ℝ)) / (√(T : ℝ) * √(T : ℝ)) := by
            rw [Real.mul_self_sqrt hT_pos.le]
      _ = √((τ : ℝ) + 1) / √(T : ℝ) := by field_simp [hsqrt_T]
  calc
    regret f x xStar T / (T : ℝ)
        ≤ ((κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) * (T : ℝ))) / (T : ℝ) := hdiv
    _ = (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * (√(((τ : ℝ) + 1) * (T : ℝ)) / (T : ℝ)) := by ring
    _ = (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(((τ : ℝ) + 1) / (T : ℝ)) := by rw [hsqrt_eq]

end DelayedRegret

/-! ### Delayed MALM constraint violation guarantees -/

section DelayedViolation

private lemma horizon_pos_of_large {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {T τ : ℕ} {κf κg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg)
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ)) :
    0 < T := by
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hκg_pos : 0 < κg := hS.2.1
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := by
    have hprod_pos : 0 < ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 := by positivity
    linarith
  exact Nat.cast_pos.mp hT_real_pos

private lemma delayed_violation_rhs_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {D κf κg ε₀ νg : ℝ} {xHat : E} {τ T : ℕ}
    (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ)) :
    0 ≤ (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) +
      (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
      (2 * kappa3 ε₀ νg + 2 * κg * κf +
        2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
        ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
      4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
  have hBd := (hasBoundedDiam_def C D).mp hD
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hSl := (hasSlaterPoint_def C g T ε₀ xHat).mp hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hT : 0 < T := horizon_pos_of_large hSub hT_large
  have hεν : ε₀ ≤ νg := (eps0_le_model_bound hT hSlater hModel).2
  have hk0 := (kappa0_pos hBd.1 hS.1 hSl.1).le
  have hk1 := (kappa1_pos hBd.1 hSl.1).le
  have hk2 := kappa2_nonneg hSl.1 hεν
  have hk3 := (kappa3_pos hSl.1 hM.1 hεν).le
  have hτ_nn : (0 : ℝ) ≤ (τ : ℝ) + 1 := by positivity
  have hr1 : 0 ≤ ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ_nn _
  have hr2 : 0 ≤ ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hτ_nn _
  have hr3 : 0 ≤ ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hτ_nn _
  have hκf := hS.1.le
  have hκg := hS.2.1.le
  have hνg := hM.1.le
  positivity

private lemma primal_step_displacement_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α κf κg νg : ℝ} {τ T : ℕ}
    {x₀ : E} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hModel : IsGlobalLowerModel C f g F G T νg) (hσ : 0 < σ) (hα : 0 < α)
    (hασ : α < 2 * α - (p : ℝ) * κg ^ 2 * σ)
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C)
    {t : ℕ} (htτ : τ ≤ t) (htT : t < τ + T) :
    ‖x (t + 1) - x (t - τ)‖ ≤
      (2 / α) * (κf + √(p : ℝ) * κg * ‖lam t‖ + √(p : ℝ) * κg * νg * σ) := by
  set t' : ℕ := t - τ
  have ht'T : t' < T := by omega
  set xRef : E := x t'
  set w : E := x (t + 1)
  have hxRef : xRef ∈ C := malmPrimal_mem_of_traj htraj hx₀ t' (by omega)
  have hlam_nn : ∀ j : Fin p, 0 ≤ lam t j := malmDual_nonneg_of_traj htraj t (by omega)
  have hstep := ((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).2 t htτ htT
  have hw : w ∈ C := hstep.1
  have hmin : IsMinOn (augLagProxObj (F t' xRef) (G t' xRef) σ α xRef (lam t)) C w := hstep.2.1
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hm := hM.2 t' ht'T xRef hxRef
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hκf_nn : 0 ≤ κf := hS.1.le
  have hκg_nn : 0 ≤ κg := hS.2.1.le
  have hνg_nn : 0 ≤ νg := hM.1.le
  set a : EuclideanSpace ℝ (Fin p) := posPartVec (lam t + σ • G t' xRef xRef)
  set b : EuclideanSpace ℝ (Fin p) := posPartVec (lam t + σ • G t' xRef w)
  have hvar := augLagProxStep_variational_le hC hσ.le hα hm.1 (fun j ↦ (hm.2.2.2.1 j).1)
    hw hxRef hmin
  rw [augLag_apply, augLag_apply, sub_self, norm_zero, zero_pow two_ne_zero, zero_sub,
    norm_sub_rev xRef w] at hvar
  have hobj_sub : F t' xRef xRef - F t' xRef w ≤ κf * ‖w - xRef‖ := by
    have hlow := model_obj_lower_bound hSub hModel ht'T hxRef w
    linarith [hm.2.2.1]
  have hcoord_diff : ∀ j : Fin p, a j - b j ≤ σ * κg * ‖w - xRef‖ := by
    intro j
    have ha_eq : a j = max (lam t j + σ * G t' xRef xRef j) 0 := by
      simp [a, posPartVec_apply]
    have hb_ge1 : 0 ≤ b j := posPartVec_nonneg _ j
    have hb_ge2 : lam t j + σ * G t' xRef w j ≤ b j := by
      simp [b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have habs_G : |G t' xRef xRef j - G t' xRef w j| ≤ κg * ‖w - xRef‖ :=
      abs_model_constraint_sub_le hSub hModel ht'T hxRef hw j
    have hG_diff : G t' xRef xRef j - G t' xRef w j ≤ κg * ‖w - xRef‖ :=
      (le_abs_self _).trans habs_G
    rcases le_total (lam t j + σ * G t' xRef xRef j) 0 with hle | hge
    · rw [ha_eq, max_eq_right hle]
      have hnonneg : 0 ≤ σ * κg * ‖w - xRef‖ := by positivity
      linarith
    · rw [ha_eq, max_eq_left hge]
      have hmul : σ * (G t' xRef xRef j - G t' xRef w j) ≤ σ * (κg * ‖w - xRef‖) :=
        mul_le_mul_of_nonneg_left hG_diff hσ.le
      linarith
  have hcoord_sq : ∀ j : Fin p,
      a j ^ 2 - b j ^ 2 ≤ (σ * κg * ‖w - xRef‖) ^ 2 + 2 * b j * (σ * κg * ‖w - xRef‖) := by
    intro j
    have ha_nn : 0 ≤ a j := posPartVec_nonneg _ j
    have hb_nn : 0 ≤ b j := posPartVec_nonneg _ j
    rcases le_or_gt (a j) (b j) with hab | hba
    · have h1 : a j ^ 2 - b j ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (a j), sq_nonneg (b j)]
      have h2 : 0 ≤ (σ * κg * ‖w - xRef‖) ^ 2 + 2 * b j * (σ * κg * ‖w - xRef‖) := by
        positivity
      linarith
    · have hd_nn : 0 ≤ a j - b j := by linarith
      have hdiff := hcoord_diff j
      have hsq : (a j - b j) ^ 2 ≤ (σ * κg * ‖w - xRef‖) ^ 2 :=
        (sq_le_sq₀ hd_nn (by positivity)).mpr hdiff
      have hlin : 2 * b j * (a j - b j) ≤ 2 * b j * (σ * κg * ‖w - xRef‖) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      have hid : a j ^ 2 - b j ^ 2 = (a j - b j) ^ 2 + 2 * b j * (a j - b j) := by ring
      linarith
  have hb_sum : ∑ j : Fin p, b j ≤ √(p : ℝ) * (‖lam t‖ + σ * νg) := by
    have hcoord_le : ∀ j : Fin p, b j ≤ |(lam t + σ • G t' xRef w) j| := by
      intro j
      simp only [b, posPartVec_apply]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hsum1 : ∑ j : Fin p, b j ≤ ∑ j : Fin p, |(lam t + σ • G t' xRef w) j| :=
      Finset.sum_le_sum fun j _ ↦ hcoord_le j
    have hcs := sum_abs_le_sqrt_mul_norm (lam t + σ • G t' xRef w)
    have hnorm : ‖lam t + σ • G t' xRef w‖ ≤ ‖lam t‖ + σ * νg := by
      calc
        ‖lam t + σ • G t' xRef w‖
            ≤ ‖lam t‖ + ‖σ • G t' xRef w‖ := norm_add_le _ _
        _ = ‖lam t‖ + σ * ‖G t' xRef w‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
        _ ≤ ‖lam t‖ + σ * νg := by
            linarith [mul_le_mul_of_nonneg_left (hm.2.2.2.2 w hw) hσ.le]
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (p : ℝ))
    linarith
  have hpen_diff :
      (1 / (2 * σ)) * (‖a‖ ^ 2 - ‖b‖ ^ 2) ≤
        ((p : ℝ) * κg ^ 2 * σ / 2) * ‖w - xRef‖ ^ 2 +
          √(p : ℝ) * κg * (‖lam t‖ + σ * νg) * ‖w - xRef‖ := by
    have hnorm_sq :
        ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤
          (p : ℝ) * (σ * κg * ‖w - xRef‖) ^ 2 +
            2 * (√(p : ℝ) * (‖lam t‖ + σ * νg)) * (σ * κg * ‖w - xRef‖) := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) ↦ hcoord_sq j
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum] at h1
      have h2 : 2 * (∑ j : Fin p, b j) * (σ * κg * ‖w - xRef‖) ≤
          2 * (√(p : ℝ) * (‖lam t‖ + σ * νg)) * (σ * κg * ‖w - xRef‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_sum zero_le_two) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ 1 / (2 * σ))
    have heq :
        (1 / (2 * σ)) * ((p : ℝ) * (σ * κg * ‖w - xRef‖) ^ 2 +
            2 * (√(p : ℝ) * (‖lam t‖ + σ * νg)) * (σ * κg * ‖w - xRef‖)) =
          ((p : ℝ) * κg ^ 2 * σ / 2) * ‖w - xRef‖ ^ 2 +
            √(p : ℝ) * κg * (‖lam t‖ + σ * νg) * ‖w - xRef‖ := by
      field_simp
    linarith
  have hlag_sub :
      (1 / (2 * σ)) * (‖b‖ ^ 2 - ‖lam t‖ ^ 2) - (1 / (2 * σ)) * (‖a‖ ^ 2 - ‖lam t‖ ^ 2) =
        -((1 / (2 * σ)) * (‖a‖ ^ 2 - ‖b‖ ^ 2)) := by
    ring
  have hquad_w :
      (α / 2) * ‖w - xRef‖ ^ 2 ≤
        (κf + √(p : ℝ) * κg * ‖lam t‖ + √(p : ℝ) * κg * νg * σ) * ‖w - xRef‖ := by
    have hstep_ineq :
        α * ‖w - xRef‖ ^ 2 ≤
          F t' xRef xRef - F t' xRef w + (1 / (2 * σ)) * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
      linarith
    have hcomb :
        (α - (p : ℝ) * κg ^ 2 * σ / 2) * ‖w - xRef‖ ^ 2 ≤
          (κf + √(p : ℝ) * κg * ‖lam t‖ + √(p : ℝ) * κg * νg * σ) * ‖w - xRef‖ := by
      linarith
    have hcoeff : α / 2 ≤ α - (p : ℝ) * κg ^ 2 * σ / 2 := by linarith
    have hleft : (α / 2) * ‖w - xRef‖ ^ 2 ≤ (α - (p : ℝ) * κg ^ 2 * σ / 2) * ‖w - xRef‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (w - xRef)) with hw0 | hw_pos
  · rw [← hw0]
    have h_lam_nn : 0 ≤ ‖lam t‖ := norm_nonneg _
    positivity
  · have hlin : α / 2 * ‖w - xRef‖ ≤ κf + √(p : ℝ) * κg * ‖lam t‖ + √(p : ℝ) * κg * νg * σ := by
      have h1 : (α / 2 * ‖w - xRef‖) * ‖w - xRef‖ ≤
          (κf + √(p : ℝ) * κg * ‖lam t‖ + √(p : ℝ) * κg * νg * σ) * ‖w - xRef‖ := by
        linarith
      exact le_of_mul_le_mul_right h1 hw_pos
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / α)
    have hlhs : (2 / α) * (α / 2 * ‖w - xRef‖) = ‖w - xRef‖ := by
      field_simp
    linarith

/-- Coordinatewise cumulative constraint-violation bound for delayed MALM when
`((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ)` and stepsizes are `α = √(T / (τ + 1))`,
`σ = √((τ + 1) / T)`. -/
theorem delayed_malm_violation_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C) (i : Fin p) :
    violation g x T i ≤
      (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) +
        (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
        (2 * kappa3 ε₀ νg + 2 * κg * κf +
          2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
          ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
        4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
  have hBd := (hasBoundedDiam_def C D).mp hD
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hSl := (hasSlaterPoint_def C g T ε₀ xHat).mp hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hτ_pos : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
  have hκg_pos : 0 < κg := hS.2.1
  have hT : 0 < T := horizon_pos_of_large hSub hT_large
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hσ_pos : 0 < σ := by rw [hσ]; positivity
  have hεν : ε₀ ≤ νg := (eps0_le_model_bound hT hSlater hModel).2
  set s : ℕ := Nat.ceil (√((T : ℝ) * ((τ : ℝ) + 1)))
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (mul_pos hT_real_pos hτ_pos))
  have hs_real_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_ge : √((T : ℝ) * ((τ : ℝ) + 1)) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < √((T : ℝ) * ((τ : ℝ) + 1)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
    linarith
  have hsqrt_ge1 : 1 ≤ √((T : ℝ) * ((τ : ℝ) + 1)) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hT_ge1 hτ_ge1)
  have hs_le : (s : ℝ) ≤ 2 * √((T : ℝ) * ((τ : ℝ) + 1)) := by linarith
  have hτ_α_eq : ((τ : ℝ) + 1) * α = √((T : ℝ) * ((τ : ℝ) + 1)) := by
    rw [hα, Real.sqrt_div hT_real_pos.le]
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      ((τ : ℝ) + 1) * (√(T : ℝ) / √((τ : ℝ) + 1))
          = (√((τ : ℝ) + 1) * √((τ : ℝ) + 1)) * (√(T : ℝ) / √((τ : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hτ_pos.le]
      _ = √(T : ℝ) * √((τ : ℝ) + 1) := by field_simp [hsqrt_τ]
      _ = √((T : ℝ) * ((τ : ℝ) + 1)) := (Real.sqrt_mul hT_real_pos.le ((τ : ℝ) + 1)).symm
  have hα_s_le : ((τ : ℝ) + 1) * (α / (s : ℝ)) ≤ 1 := by
    have h1 : ((τ : ℝ) + 1) * α ≤ (s : ℝ) := by linarith [hτ_α_eq, hs_ge]
    calc
      ((τ : ℝ) + 1) * (α / (s : ℝ)) = (((τ : ℝ) + 1) * α) / (s : ℝ) := by ring
      _ ≤ (s : ℝ) / (s : ℝ) := div_le_div_of_nonneg_right h1 hs_real_pos.le
      _ = 1 := div_self hs_real_pos.ne'
  have hσ_sqrt_eq : σ * √((T : ℝ) * ((τ : ℝ) + 1)) = (τ : ℝ) + 1 := by
    rw [hσ, Real.sqrt_div hτ_pos.le, Real.sqrt_mul hT_real_pos.le ((τ : ℝ) + 1)]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    calc
      (√((τ : ℝ) + 1) / √(T : ℝ)) * (√(T : ℝ) * √((τ : ℝ) + 1))
          = √((τ : ℝ) + 1) * √((τ : ℝ) + 1) := by field_simp [hsqrt_T]
      _ = (τ : ℝ) + 1 := Real.mul_self_sqrt hτ_pos.le
  have hσ_s_le : σ * (s : ℝ) ≤ 2 * ((τ : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hs_le hσ_pos.le
    calc
      σ * (s : ℝ) ≤ 2 * (σ * √((T : ℝ) * ((τ : ℝ) + 1))) := by linarith
      _ = 2 * ((τ : ℝ) + 1) := by rw [hσ_sqrt_eq]
  set B_lam : ℝ :=
    kappa0 D κf ε₀ + kappa1 D ε₀ + kappa2 ε₀ νg * σ + 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1)
  have hlam_bound : ∀ t, τ ≤ t → t ≤ τ + T → ‖lam t‖ ≤ B_lam := by
    intro t htτ htT
    have hpsi := dual_norm_le_psi hT hC hD hSub hSlater hModel hσ_pos hα_pos htraj hx₀ hs_pos
      t htτ htT
    rw [psiBound_def] at hpsi
    have hk1_nn : 0 ≤ kappa1 D ε₀ := (kappa1_pos hBd.1 hSl.1).le
    have hk3_nn : 0 ≤ kappa3 ε₀ νg := (kappa3_pos hSl.1 hM.1 hεν).le
    have h1 : ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) ≤ kappa1 D ε₀ := by
      have hmul := mul_le_mul_of_nonneg_left hα_s_le hk1_nn
      linarith
    have h2 : kappa3 ε₀ νg * σ * (s : ℝ) ≤ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hσ_s_le hk3_nn
      linarith
    dsimp only [B_lam]
    linarith
  have hα_div_σ : α = ((T : ℝ) / ((τ : ℝ) + 1)) * σ := by
    rw [hα, hσ, Real.sqrt_div hT_real_pos.le, Real.sqrt_div hτ_pos.le]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      √(T : ℝ) / √((τ : ℝ) + 1)
          = ((√(T : ℝ) * √(T : ℝ)) / (√((τ : ℝ) + 1) * √((τ : ℝ) + 1))) *
              (√((τ : ℝ) + 1) / √(T : ℝ)) := by field_simp [hsqrt_T, hsqrt_τ]
      _ = ((T : ℝ) / ((τ : ℝ) + 1)) * (√((τ : ℝ) + 1) / √(T : ℝ)) := by
            rw [Real.mul_self_sqrt hT_real_pos.le, Real.mul_self_sqrt hτ_pos.le]
  have hασ : α < 2 * α - (p : ℝ) * κg ^ 2 * σ := by
    have hlt : (p : ℝ) * κg ^ 2 < (T : ℝ) / ((τ : ℝ) + 1) := by
      rw [lt_div_iff₀ hτ_pos]
      linarith
    have hmul : (p : ℝ) * κg ^ 2 * σ < ((T : ℝ) / ((τ : ℝ) + 1)) * σ :=
      mul_lt_mul_of_pos_right hlt hσ_pos
    linarith [hα_div_σ]
  have hdisp : ∀ l < T,
      ‖x (τ + l + 1) - x l‖ ≤
        (2 / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ) := by
    intro l hlT
    have hd := primal_step_displacement_le hC hSub hModel hσ_pos hα_pos hασ htraj hx₀
      (t := τ + l) (Nat.le_add_right τ l) (by omega)
    rw [Nat.add_sub_cancel_left] at hd
    have hlam_l : ‖lam (τ + l)‖ ≤ B_lam := hlam_bound (τ + l) (Nat.le_add_right τ l) (by omega)
    have hmono : √(p : ℝ) * κg * ‖lam (τ + l)‖ ≤ √(p : ℝ) * κg * B_lam :=
      mul_le_mul_of_nonneg_left hlam_l (by positivity)
    have hmul :
        (2 / α) * (κf + √(p : ℝ) * κg * ‖lam (τ + l)‖ + √(p : ℝ) * κg * νg * σ) ≤
          (2 / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hd.trans hmul
  have hstep_g : ∀ l ∈ Finset.range T,
      g l (x l) i ≤ (lam (τ + l + 1) i - lam (τ + l) i) / σ + κg * ‖x (τ + l + 1) - x l‖ := by
    intro l hl
    have hlT : l < T := Finset.mem_range.mp hl
    have hxl : x l ∈ C := malmPrimal_mem_of_traj htraj hx₀ l (by omega)
    have hst := ((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).2 (τ + l)
      (Nat.le_add_right τ l) (by omega)
    have hdual_eq : lam (τ + l + 1) =
        posPartVec (lam (τ + l) + σ • G l (x l) (x (τ + l + 1))) := by
      simpa only [Nat.add_sub_cancel_left] using hst.2.2
    have hdual_ge : lam (τ + l) i + σ * G l (x l) (x (τ + l + 1)) i ≤ lam (τ + l + 1) i := by
      rw [hdual_eq]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        le_posPartVec (lam (τ + l) + σ • G l (x l) (x (τ + l + 1))) i
    have hlow := model_constraint_lower_bound hSub hModel hlT hxl (x (τ + l + 1)) i
    have hσ_mul : σ * (g l (x l) i - κg * ‖x (τ + l + 1) - x l‖) ≤
        lam (τ + l + 1) i - lam (τ + l) i := by
      have h1 := mul_le_mul_of_nonneg_left hlow hσ_pos.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hσ_mul hσ_pos.le
    have hlhs_eq :
        σ * (g l (x l) i - κg * ‖x (τ + l + 1) - x l‖) / σ =
          g l (x l) i - κg * ‖x (τ + l + 1) - x l‖ := by
      field_simp [hσ_pos.ne']
    linarith
  have hsum_g := Finset.sum_le_sum hstep_g
  have htel_lam :
      ∑ l ∈ Finset.range T, (lam (τ + l + 1) i - lam (τ + l) i) / σ =
        lam (τ + T) i / σ := by
    have hidx : ∀ l, τ + l + 1 = τ + (l + 1) := fun l ↦ by omega
    simp_rw [hidx, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_range_sub (fun l ↦ lam (τ + l) i) T, add_zero]
    have hlamτ : lam τ = 0 :=
      (((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).1 τ le_rfl).2
    rw [hlamτ, PiLp.zero_apply, sub_zero]
  have hlam_T_bound : lam (τ + T) i / σ ≤ B_lam / σ := by
    have h1 : lam (τ + T) i ≤ ‖lam (τ + T)‖ := apply_le_norm_euclidean (lam (τ + T)) i
    have h2 : ‖lam (τ + T)‖ ≤ B_lam := hlam_bound (τ + T) (Nat.le_add_right τ T) le_rfl
    exact div_le_div_of_nonneg_right (h1.trans h2) hσ_pos.le
  have hsum_disp :
      κg * ∑ l ∈ Finset.range T, ‖x (τ + l + 1) - x l‖ ≤
        κg * (T : ℝ) * ((2 / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ)) := by
    have h1 := Finset.sum_le_sum fun l hl ↦ hdisp l (Finset.mem_range.mp hl)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hκg_pos.le
    linarith
  have hvio_raw :
      violation g x T i ≤
        B_lam / σ +
          2 * κg * ((T : ℝ) / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ) := by
    rw [violation_def]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_lam] at hsum_g
    have h1 :
        B_lam / σ +
            κg * (T : ℝ) * ((2 / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ)) =
          B_lam / σ +
            2 * κg * ((T : ℝ) / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ) := by
      ring
    linarith
  have hinv_σ : 1 / σ = ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) := by
    rw [hσ, Real.sqrt_div hτ_pos.le, Real.rpow_neg hτ_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    field_simp [hsqrt_T, hsqrt_τ]
  have hτ_div_σ : ((τ : ℝ) + 1) / σ = ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) := by
    rw [hσ, Real.sqrt_div hτ_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      ((τ : ℝ) + 1) / (√((τ : ℝ) + 1) / √(T : ℝ))
          = (√((τ : ℝ) + 1) * √((τ : ℝ) + 1)) / (√((τ : ℝ) + 1) / √(T : ℝ)) := by
            rw [Real.mul_self_sqrt hτ_pos.le]
      _ = √((τ : ℝ) + 1) * √(T : ℝ) := by field_simp [hsqrt_T, hsqrt_τ]
  have hT_div_α : (T : ℝ) / α = ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) := by
    rw [hα, Real.sqrt_div hT_real_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    have hsqrt_τ : √((τ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    calc
      (T : ℝ) / (√(T : ℝ) / √((τ : ℝ) + 1))
          = (√(T : ℝ) * √(T : ℝ)) / (√(T : ℝ) / √((τ : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hT_real_pos.le]
      _ = √((τ : ℝ) + 1) * √(T : ℝ) := by field_simp [hsqrt_T, hsqrt_τ]
  have hT_div_α_mul_σ : ((T : ℝ) / α) * σ = (τ : ℝ) + 1 := by
    rw [hT_div_α, hσ, Real.sqrt_div hτ_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    calc
      (√((τ : ℝ) + 1) * √(T : ℝ)) * (√((τ : ℝ) + 1) / √(T : ℝ))
          = √((τ : ℝ) + 1) * √((τ : ℝ) + 1) := by field_simp [hsqrt_T]
      _ = (τ : ℝ) + 1 := Real.mul_self_sqrt hτ_pos.le
  have hτ_mul_rpow : ((τ : ℝ) + 1) * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) = ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    calc
      ((τ : ℝ) + 1) * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ)
          = ((τ : ℝ) + 1) ^ (1 : ℝ) * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = ((τ : ℝ) + 1) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hτ_pos 1 (1 / 2 : ℝ)).symm
      _ = ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) := by norm_num
  have hB_div_σ :
      B_lam / σ =
        kappa2 ε₀ νg +
          (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
          2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) := by
    calc
      B_lam / σ
          = (kappa0 D κf ε₀ + kappa1 D ε₀) * (1 / σ) + kappa2 ε₀ νg * (σ / σ) +
              2 * kappa3 ε₀ νg * (((τ : ℝ) + 1) / σ) := by
            dsimp only [B_lam]
            ring
      _ = (kappa0 D κf ε₀ + kappa1 D ε₀) * (((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ)) +
            kappa2 ε₀ νg * 1 + 2 * kappa3 ε₀ νg * (((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ)) := by
            rw [hinv_σ, div_self hσ_pos.ne', hτ_div_σ]
      _ = kappa2 ε₀ νg +
            (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
            2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) := by ring
  have hsecond_eq :
      2 * κg * ((T : ℝ) / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ) =
        2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1) +
          (2 * κg * κf + 2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
            ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
          4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
    calc
      2 * κg * ((T : ℝ) / α) * (κf + √(p : ℝ) * κg * B_lam + √(p : ℝ) * κg * νg * σ)
          = 2 * κg * κf * ((T : ℝ) / α) +
              2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀) * ((T : ℝ) / α) +
              2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * (((T : ℝ) / α) * σ) +
              4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * (((τ : ℝ) + 1) * ((T : ℝ) / α)) := by
            dsimp only [B_lam]
            ring
      _ = 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1) +
            (2 * κg * κf + 2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
              ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
            4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg *
              (((τ : ℝ) + 1) * ((τ : ℝ) + 1) ^ (1 / 2 : ℝ)) * √(T : ℝ) := by
            rw [hT_div_α_mul_σ, hT_div_α]
            ring
      _ = 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1) +
            (2 * κg * κf + 2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
              ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
            4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
            rw [hτ_mul_rpow]
  rw [hB_div_σ, hsecond_eq] at hvio_raw
  linarith

/-- Dynamic constraint violation bound for delayed MALM derived from coordinatewise cumulative
violation bounds. -/
theorem delayed_malm_dynamicViolation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C) :
    dynamicViolation g x T ≤
      √(p : ℝ) *
        ((kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) +
          (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
          (2 * kappa3 ε₀ νg + 2 * κg * κf +
            2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
            ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
          4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ)) :=
  dynamicViolation_le_of_violation_le
    (delayed_violation_rhs_nonneg hD hSub hSlater hModel hT_large) fun i ↦
      delayed_malm_violation_le hC hD hSub hSlater hModel hα hσ hT_large htraj hx₀ i

/-- Coordinatewise cumulative constraint-violation bound for the canonical delayed MALM rollout
when `((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ)` and stepsizes are `α = √(T / (τ + 1))`,
`σ = √((τ + 1) / T)`. -/
theorem delayed_malm_canonical_violation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {τ T : ℕ}
    (hC_closed : IsClosed C) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hSlater : HasSlaterPoint C g T ε₀ xHat)
    (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ))
    (hx₀ : x₀ ∈ C) (i : Fin p) :
    violation g (malmPrimal C F G σ α τ x₀) T i ≤
      (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) +
        (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
        (2 * kappa3 ε₀ νg + 2 * κg * κf +
          2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
          ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
        4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have htraj := malmState_isMalmDelayTraj F G σ α τ T hC_closed hD.isBounded hx₀
    (fun t ht x hx ↦ (hM.2 t ht x hx).1)
    (fun t ht x hx i ↦ ((hM.2 t ht x hx).2.2.2.1 i).1)
  exact delayed_malm_violation_le hC hD hSub hSlater hModel hα hσ hT_large htraj hx₀ i

/-- Time-average coordinatewise constraint-violation bound `O(1 / √T)` for delayed MALM
(`Remark 1`) when `((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ)`. -/
theorem delayed_malm_timeAvg_violation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √((T : ℝ) / ((τ : ℝ) + 1))) (hσ : σ = √(((τ : ℝ) + 1) / (T : ℝ)))
    (hT_large : ((τ : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C) (i : Fin p) :
    violation g x T i / (T : ℝ) ≤
      (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) / (T : ℝ) +
        (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / √(T : ℝ) +
        (2 * kappa3 ε₀ νg + 2 * κg * κf +
          2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
          ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) / √(T : ℝ) +
        4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) / √(T : ℝ) := by
  have hT : 0 < T := horizon_pos_of_large hSub hT_large
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdiv := div_le_div_of_nonneg_right
    (delayed_malm_violation_le hC hD hSub hSlater hModel hα hσ hT_large htraj hx₀ i) hT_pos.le
  have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsqrt_div : ∀ c : ℝ, c * √(T : ℝ) / (T : ℝ) = c / √(T : ℝ) := fun c ↦ by
    calc
      c * √(T : ℝ) / (T : ℝ)
          = c * √(T : ℝ) / (√(T : ℝ) * √(T : ℝ)) := by rw [Real.mul_self_sqrt hT_pos.le]
      _ = c / √(T : ℝ) := by field_simp [hsqrt_T]
  calc
    violation g x T i / (T : ℝ)
        ≤ ((kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) +
            (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
            (2 * kappa3 ε₀ νg + 2 * κg * κf +
              2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
              ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) +
            4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ)) /
            (T : ℝ) := hdiv
    _ = (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg) * ((τ : ℝ) + 1)) / (T : ℝ) +
          (kappa0 D κf ε₀ + kappa1 D ε₀) * ((τ : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) / (T : ℝ) +
          (2 * kappa3 ε₀ νg + 2 * κg * κf +
            2 * √(p : ℝ) * κg ^ 2 * (kappa0 D κf ε₀ + kappa1 D ε₀)) *
            ((τ : ℝ) + 1) ^ (1 / 2 : ℝ) * √(T : ℝ) / (T : ℝ) +
          4 * √(p : ℝ) * κg ^ 2 * kappa3 ε₀ νg * ((τ : ℝ) + 1) ^ (3 / 2 : ℝ) * √(T : ℝ) /
            (T : ℝ) := by ring
    _ = _ := by rw [hsqrt_div, hsqrt_div, hsqrt_div]

end DelayedViolation

/-! ### Zero-delay MALM guarantees (`τ = 0`) -/

section ZeroDelay

/-- Static regret bound `O(√T)` for zero-delay MALM (`τ = 0`) with stepsizes `α = √T` and
`σ = 1 / √T`. -/
theorem malm_regret_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg νg : ℝ}
    {x₀ xStar : E} {T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α 0 T x₀ x lam) (hx₀ : x₀ ∈ C)
    (hxStar : IsOfflineOpt C f g T xStar) :
    regret f x xStar T ≤ (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(T : ℝ) := by
  have hα' : α = √((T : ℝ) / (((0 : ℕ) : ℝ) + 1)) := by simpa using hα
  have hσ' : σ = √((((0 : ℕ) : ℝ) + 1) / (T : ℝ)) := by
    rw [hσ, Nat.cast_zero, zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hreg := delayed_malm_regret_le hT hC hD hSub hModel hα' hσ' htraj hx₀ hxStar
  simpa using hreg

/-- Coordinatewise cumulative constraint-violation bound `O(√T)` for zero-delay MALM (`τ = 0`)
when `p * κg^2 < T` and stepsizes are `α = √T`, `σ = 1 / √T`. -/
theorem malm_violation_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (hT_large : (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α 0 T x₀ x lam) (hx₀ : x₀ ∈ C) (i : Fin p) :
    violation g x T i ≤
      (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) +
        ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
          2 * κg * κf) * √(T : ℝ) := by
  have hα' : α = √((T : ℝ) / (((0 : ℕ) : ℝ) + 1)) := by simpa using hα
  have hσ' : σ = √((((0 : ℕ) : ℝ) + 1) / (T : ℝ)) := by
    rw [hσ, Nat.cast_zero, zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hT_large' : (((0 : ℕ) : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ) := by
    simpa using hT_large
  have hvio := delayed_malm_violation_le hC hD hSub hSlater hModel hα' hσ' hT_large' htraj hx₀ i
  simp only [Nat.cast_zero, zero_add, mul_one, Real.one_rpow] at hvio
  linarith

/-- Dynamic constraint violation bound `O(√T)` for zero-delay MALM (`τ = 0`). -/
theorem malm_dynamicViolation_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (hT_large : (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α 0 T x₀ x lam) (hx₀ : x₀ ∈ C) :
    dynamicViolation g x T ≤
      √(p : ℝ) *
        ((kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) +
          ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
            2 * κg * κf) * √(T : ℝ)) := by
  have hα' : α = √((T : ℝ) / (((0 : ℕ) : ℝ) + 1)) := by simpa using hα
  have hσ' : σ = √((((0 : ℕ) : ℝ) + 1) / (T : ℝ)) := by
    rw [hσ, Nat.cast_zero, zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hT_large' : (((0 : ℕ) : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ) := by
    simpa using hT_large
  have hdyn := delayed_malm_dynamicViolation_le hC hD hSub hSlater hModel
    hα' hσ' hT_large' htraj hx₀
  simp only [Nat.cast_zero, zero_add, mul_one, Real.one_rpow] at hdyn
  exact hdyn.trans_eq (by ring)

/-- Existence of an offline optimum, `O(√T)` static regret, and `O(√T)` coordinatewise
constraint-violation guarantees for the canonical zero-delay MALM rollout (`τ = 0`) when
`p * κg^2 < T` and stepsizes are `α = √T`, `σ = 1 / √T`. -/
theorem malm_canonical_regret_and_violation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {T : ℕ}
    (hC_closed : IsClosed C) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hSlater : HasSlaterPoint C g T ε₀ xHat)
    (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (hT_large : (p : ℝ) * κg ^ 2 < (T : ℝ))
    (hx₀ : x₀ ∈ C) :
    ∃ xStar, IsOfflineOpt C f g T xStar ∧
      regret f (malmPrimal C F G σ α 0 x₀) xStar T ≤ (κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(T : ℝ) ∧
      ∀ i : Fin p, violation g (malmPrimal C F G σ α 0 x₀) T i ≤
        (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) +
          ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
            2 * κg * κf) * √(T : ℝ) := by
  have hT_large' : (((0 : ℕ) : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ) := by simpa using hT_large
  have hT : 0 < T := horizon_pos_of_large hSub hT_large'
  obtain ⟨xStar, hxStar⟩ := exists_offlineOpt hC_closed hD hSub hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have htraj := malmState_isMalmDelayTraj F G σ α 0 T hC_closed hD.isBounded hx₀
    (fun t ht x hx ↦ (hM.2 t ht x hx).1)
    (fun t ht x hx i ↦ ((hM.2 t ht x hx).2.2.2.1 i).1)
  exact ⟨xStar, hxStar,
    malm_regret_le hT hC hD hSub hModel hα hσ htraj hx₀ hxStar,
    fun i ↦ malm_violation_le hC hD hSub hSlater hModel hα hσ hT_large htraj hx₀ i⟩

/-- Time-average static regret bound `O(1 / √T)` for zero-delay MALM (`Remark 1`). -/
theorem malm_timeAvg_regret_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg νg : ℝ}
    {x₀ xStar : E} {T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α 0 T x₀ x lam) (hx₀ : x₀ ∈ C)
    (hxStar : IsOfflineOpt C f g T xStar) :
    regret f x xStar T / (T : ℝ) ≤ (κf ^ 2 + νg ^ 2 + D ^ 2) / (2 * √(T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdiv := div_le_div_of_nonneg_right
    (malm_regret_le hT hC hD hSub hModel hα hσ htraj hx₀ hxStar) hT_pos.le
  have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  calc
    regret f x xStar T / (T : ℝ)
        ≤ ((κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(T : ℝ)) / (T : ℝ) := hdiv
    _ = ((κf ^ 2 + νg ^ 2 + D ^ 2) / 2 * √(T : ℝ)) / (√(T : ℝ) * √(T : ℝ)) := by
          rw [Real.mul_self_sqrt hT_pos.le]
    _ = (κf ^ 2 + νg ^ 2 + D ^ 2) / (2 * √(T : ℝ)) := by field_simp [hsqrt_T]

/-- Time-average coordinatewise constraint-violation bound `O(1 / √T)` for zero-delay MALM
(`Remark 1`) when `p * κg^2 < T`. -/
theorem malm_timeAvg_violation_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ}
    {xHat x₀ : E} {T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hα : α = √(T : ℝ)) (hσ : σ = 1 / √(T : ℝ))
    (hT_large : (p : ℝ) * κg ^ 2 < (T : ℝ))
    (htraj : IsMalmDelayTraj C F G σ α 0 T x₀ x lam) (hx₀ : x₀ ∈ C) (i : Fin p) :
    violation g x T i / (T : ℝ) ≤
      (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) / (T : ℝ) +
        ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
          2 * κg * κf) / √(T : ℝ) := by
  have hT_large' : (((0 : ℕ) : ℝ) + 1) * (p : ℝ) * κg ^ 2 < (T : ℝ) := by simpa using hT_large
  have hT : 0 < T := horizon_pos_of_large hSub hT_large'
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdiv := div_le_div_of_nonneg_right
    (malm_violation_le hC hD hSub hSlater hModel hα hσ hT_large htraj hx₀ i) hT_pos.le
  have hsqrt_T : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  calc
    violation g x T i / (T : ℝ)
        ≤ ((kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) +
            ((2 * √(p : ℝ) * κg ^ 2 + 1) *
              (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
              2 * κg * κf) * √(T : ℝ)) / (T : ℝ) := hdiv
    _ = (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) / (T : ℝ) +
          ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
            2 * κg * κf) * √(T : ℝ) / (√(T : ℝ) * √(T : ℝ)) := by
          rw [Real.mul_self_sqrt hT_pos.le]; ring
    _ = (kappa2 ε₀ νg + 2 * √(p : ℝ) * κg ^ 2 * (νg + kappa2 ε₀ νg)) / (T : ℝ) +
          ((2 * √(p : ℝ) * κg ^ 2 + 1) * (kappa0 D κf ε₀ + kappa1 D ε₀ + 2 * kappa3 ε₀ νg) +
            2 * κg * κf) / √(T : ℝ) := by field_simp [hsqrt_T]

end ZeroDelay

/-! ### Concrete intended-domain joint non-vacuity witnesses -/

section ConcreteWitnesses

/-- Jointly inhabited delayed MALM witness (`τ = 1`, `x₀ = 0`) on the concrete online QCQP model
for any horizon `T > 64`: verifies trajectory admissibility, existence of an offline optimum,
static regret bound, and coordinatewise constraint violation bound. -/
theorem oqcqp_delayed_malm_witness (T : ℕ) (hT : 64 < T) :
    let α : ℝ := √((T : ℝ) / ((1 : ℕ) + 1))
    let σ : ℝ := √(((1 : ℕ) + 1 : ℝ) / (T : ℝ))
    let x := malmPrimal oqcqpBall (plainModelF oqcqpF) (plainModelG oqcqpG) σ α 1 0
    let lam := malmDual oqcqpBall (plainModelF oqcqpF) (plainModelG oqcqpG) σ α 1 0
    IsMalmDelayTraj oqcqpBall (plainModelF oqcqpF) (plainModelG oqcqpG) σ α 1 T 0 x lam ∧
      (∃ xStar, IsOfflineOpt oqcqpBall oqcqpF oqcqpG T xStar ∧
        regret oqcqpF x xStar T ≤ (6 ^ 2 + 12 ^ 2 + 4 ^ 2) / 2 * √(2 * (T : ℝ))) ∧
      ∀ i : Fin 2, violation oqcqpG x T i ≤
        (kappa2 1 12 + 2 * √(2 : ℝ) * 4 ^ 2 * (12 + kappa2 1 12) * 2) +
          (kappa0 4 6 1 + kappa1 4 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
          (2 * kappa3 1 12 + 2 * 4 * 6 +
            2 * √(2 : ℝ) * 4 ^ 2 * (kappa0 4 6 1 + kappa1 4 1)) *
            (2 : ℝ) ^ (1 / 2 : ℝ) * √(T : ℝ) +
          4 * √(2 : ℝ) * 4 ^ 2 * kappa3 1 12 * (2 : ℝ) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
  intro α σ x lam
  have hSub := hasBoundedSubgrad_oqcqp T
  have hSlater := hasSlaterPoint_oqcqp T
  have hModel := isGlobalLowerModel_oqcqp_plain T
  have hM := (isGlobalLowerModel_def oqcqpBall oqcqpF oqcqpG
    (plainModelF oqcqpF) (plainModelG oqcqpG) T 12).mp hModel
  have htraj :
      IsMalmDelayTraj oqcqpBall (plainModelF oqcqpF) (plainModelG oqcqpG) σ α 1 T 0 x lam :=
    malmState_isMalmDelayTraj (plainModelF oqcqpF) (plainModelG oqcqpG) σ α 1 T
      isClosed_oqcqpBall hasBoundedDiam_oqcqpBall.isBounded zero_mem_oqcqpBall
      (fun t ht y hy ↦ (hM.2 t ht y hy).1)
      (fun t ht y hy i ↦ ((hM.2 t ht y hy).2.2.2.1 i).1)
  obtain ⟨xStar, hxStar⟩ :=
    exists_offlineOpt isClosed_oqcqpBall hasBoundedDiam_oqcqpBall hSub hSlater
  have hT_pos : 0 < T := by omega
  have hT_large : (((1 : ℕ) : ℝ) + 1) * (2 : ℝ) * 4 ^ 2 < (T : ℝ) := by
    have hT' : (64 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    norm_num
    linarith
  have hreg := delayed_malm_regret_le hT_pos convex_oqcqpBall hasBoundedDiam_oqcqpBall hSub hModel
    (rfl : α = _) (rfl : σ = _) htraj zero_mem_oqcqpBall hxStar
  have hvio : ∀ i : Fin 2, violation oqcqpG x T i ≤
      (kappa2 1 12 + 2 * √(2 : ℝ) * 4 ^ 2 * (12 + kappa2 1 12) * 2) +
        (kappa0 4 6 1 + kappa1 4 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * √(T : ℝ) +
        (2 * kappa3 1 12 + 2 * 4 * 6 +
          2 * √(2 : ℝ) * 4 ^ 2 * (kappa0 4 6 1 + kappa1 4 1)) *
          (2 : ℝ) ^ (1 / 2 : ℝ) * √(T : ℝ) +
        4 * √(2 : ℝ) * 4 ^ 2 * kappa3 1 12 * (2 : ℝ) ^ (3 / 2 : ℝ) * √(T : ℝ) := by
    intro i
    have h1 := delayed_malm_violation_le convex_oqcqpBall hasBoundedDiam_oqcqpBall
      hSub hSlater hModel (rfl : α = _) (rfl : σ = _) hT_large htraj zero_mem_oqcqpBall i
    simpa only [Nat.cast_one, Nat.cast_ofNat, show (1 : ℝ) + 1 = 2 by norm_num] using h1
  refine ⟨htraj, ⟨xStar, hxStar, ?_⟩, hvio⟩
  simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using hreg

/-- Jointly inhabited zero-delay MALM witness (`τ = 0`, `x₀ = 0`) on the concrete online network
resource allocation model for any horizon `T > 16`: verifies trajectory admissibility, existence
of an offline optimum, `O(√T)` static regret bound, and `O(√T)` constraint violation bound. -/
theorem nra_zero_delay_malm_witness (T : ℕ) (hT : 16 < T) :
    let α : ℝ := √(T : ℝ)
    let σ : ℝ := 1 / √(T : ℝ)
    let x := malmPrimal nraBox (plainModelF nraObj) (plainModelG nraConstr) σ α 0 0
    let lam := malmDual nraBox (plainModelF nraObj) (plainModelG nraConstr) σ α 0 0
    IsMalmDelayTraj nraBox (plainModelF nraObj) (plainModelG nraConstr) σ α 0 T 0 x lam ∧
      (∃ xStar, IsOfflineOpt nraBox nraObj nraConstr T xStar ∧
        regret nraObj x xStar T ≤ (90 ^ 2 + 30 ^ 2 + 20 ^ 2) / 2 * √(T : ℝ)) ∧
      ∀ i : Fin 4, violation nraConstr x T i ≤
        (kappa2 1 30 + 2 * √(4 : ℝ) * 2 ^ 2 * (30 + kappa2 1 30)) +
          ((2 * √(4 : ℝ) * 2 ^ 2 + 1) *
            (kappa0 20 90 1 + kappa1 20 1 + 2 * kappa3 1 30) + 2 * 2 * 90) * √(T : ℝ) := by
  intro α σ x lam
  have hSub := hasBoundedSubgrad_nra T
  have hSlater := hasSlaterPoint_nra T
  have hModel := isGlobalLowerModel_nra_plain T
  have hM := (isGlobalLowerModel_def nraBox nraObj nraConstr
    (plainModelF nraObj) (plainModelG nraConstr) T 30).mp hModel
  have htraj :
      IsMalmDelayTraj nraBox (plainModelF nraObj) (plainModelG nraConstr) σ α 0 T 0 x lam :=
    malmState_isMalmDelayTraj (plainModelF nraObj) (plainModelG nraConstr) σ α 0 T
      isClosed_nraBox hasBoundedDiam_nraBox.isBounded zero_mem_nraBox
      (fun t ht y hy ↦ (hM.2 t ht y hy).1)
      (fun t ht y hy i ↦ ((hM.2 t ht y hy).2.2.2.1 i).1)
  obtain ⟨xStar, hxStar⟩ :=
    exists_offlineOpt isClosed_nraBox hasBoundedDiam_nraBox hSub hSlater
  have hT_pos : 0 < T := by omega
  have hT_large : (4 : ℝ) * 2 ^ 2 < (T : ℝ) := by
    have hT' : (16 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    linarith
  have hreg := malm_regret_le hT_pos convex_nraBox hasBoundedDiam_nraBox hSub hModel
    (rfl : α = _) (rfl : σ = _) htraj zero_mem_nraBox hxStar
  have hvio : ∀ i : Fin 4, violation nraConstr x T i ≤
      (kappa2 1 30 + 2 * √(4 : ℝ) * 2 ^ 2 * (30 + kappa2 1 30)) +
        ((2 * √(4 : ℝ) * 2 ^ 2 + 1) *
          (kappa0 20 90 1 + kappa1 20 1 + 2 * kappa3 1 30) + 2 * 2 * 90) * √(T : ℝ) := by
    intro i
    simpa only [Nat.cast_ofNat] using malm_violation_le convex_nraBox hasBoundedDiam_nraBox
      hSub hSlater hModel (rfl : α = _) (rfl : σ = _) hT_large htraj zero_mem_nraBox i
  exact ⟨htraj, ⟨xStar, hxStar, hreg⟩, hvio⟩

/-- Jointly inhabited zero-delay MALM witness (`τ = 0`, `x₀ = 0`) with linearized lower models on
the concrete 2D online logistic regression model for any horizon `T > 9`: verifies trajectory
admissibility, existence of an offline optimum, `O(√T)` static regret bound, and `O(√T)`
constraint violation bound. -/
theorem olg_zero_delay_malm_witness (T : ℕ) (hT : 9 < T) :
    let α : ℝ := √(T : ℝ)
    let σ : ℝ := 1 / √(T : ℝ)
    let x := malmPrimal olgBox2 (linModelF olgObj olgObjGrad)
      (linModelG olgConstr olgConstrSubgrad) σ α 0 0
    let lam := malmDual olgBox2 (linModelF olgObj olgObjGrad)
      (linModelG olgConstr olgConstrSubgrad) σ α 0 0
    IsMalmDelayTraj olgBox2 (linModelF olgObj olgObjGrad)
        (linModelG olgConstr olgConstrSubgrad) σ α 0 T 0 x lam ∧
      (∃ xStar, IsOfflineOpt olgBox2 olgObj olgConstr T xStar ∧
        regret olgObj x xStar T ≤ (5 ^ 2 + 16 ^ 2 + 6 ^ 2) / 2 * √(T : ℝ)) ∧
      ∀ i : Fin 1, violation olgConstr x T i ≤
        (kappa2 (1 / 2) 16 + 2 * √(1 : ℝ) * 3 ^ 2 * (16 + kappa2 (1 / 2) 16)) +
          ((2 * √(1 : ℝ) * 3 ^ 2 + 1) *
            (kappa0 6 5 (1 / 2) + kappa1 6 (1 / 2) + 2 * kappa3 (1 / 2) 16) +
            2 * 3 * 5) * √(T : ℝ) := by
  intro α σ x lam
  have hSub := hasBoundedSubgrad_olg2 T
  have hSlater := hasSlaterPoint_olg2 T
  have hModel := isGlobalLowerModel_olg2_lin T
  have hM := (isGlobalLowerModel_def olgBox2 olgObj olgConstr
    (linModelF olgObj olgObjGrad) (linModelG olgConstr olgConstrSubgrad) T 16).mp hModel
  have htraj :
      IsMalmDelayTraj olgBox2 (linModelF olgObj olgObjGrad)
        (linModelG olgConstr olgConstrSubgrad) σ α 0 T 0 x lam :=
    malmState_isMalmDelayTraj (linModelF olgObj olgObjGrad)
      (linModelG olgConstr olgConstrSubgrad) σ α 0 T
      isClosed_olgBox2 hasBoundedDiam_olgBox2.isBounded zero_mem_olgBox2
      (fun t ht y hy ↦ (hM.2 t ht y hy).1)
      (fun t ht y hy i ↦ ((hM.2 t ht y hy).2.2.2.1 i).1)
  have hT_large : ((1 : ℕ) : ℝ) * 3 ^ 2 < (T : ℝ) := by
    have hT' : (9 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    norm_num
    linarith
  obtain ⟨xStar, hxStar, hreg, hvio⟩ :=
    malm_canonical_regret_and_violation_le isClosed_olgBox2 convex_olgBox2
      hasBoundedDiam_olgBox2 hSub hSlater hModel (rfl : α = _) (rfl : σ = _)
      hT_large zero_mem_olgBox2
  refine ⟨htraj, ⟨xStar, hxStar, hreg⟩, fun i ↦ ?_⟩
  simpa only [Nat.cast_one] using hvio i

end ConcreteWitnesses

/-! ### Counterexample to domain-restricted lower-model domination -/

section LocalModelErratum

private lemma sum_alt_mul_even (k : ℕ) (y : ℝ) :
    ∑ t ∈ Finset.range (2 * k), (-1 : ℝ) ^ (t + 1) * y = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [h1, h2]
    ring

private lemma sum_indicator_odd_even (k : ℕ) :
    ∑ t ∈ Finset.range (2 * k), (if t % 2 = 0 then (0 : ℝ) else 1) = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left h0, ite_eq_right h1]
    push_cast
    ring

private lemma convexOn_real_affine (a b : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ a * y + b) := by
  refine ⟨convex_univ, fun x _ y _ c d _ _ hcd ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
  linarith

/-- Concrete 1D counterexample on `C = [0, 1]` with `T = 100`, `τ = 0`, `α = 10`, `σ = 1/10`,
and `x₀ = 0` satisfying all standing assumptions and domain-restricted lower-model domination
(`IsLocalLowerModel`), yet refuting the subgradient lower bound, the dual-norm recurrence
inequality, and the `O(√T)` static regret bound. -/
theorem erratum_local_model_refutes_recur_and_regret :
    ∃ (C : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ → EuclideanSpace ℝ (Fin 1))
      (F : ℕ → ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (x : ℕ → ℝ) (lam : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsClosed C ∧
      Convex ℝ C ∧
      HasBoundedDiam C 1 ∧
      HasBoundedSubgrad C f g 100 1 1 ∧
      HasSlaterPoint C g 100 1 0 ∧
      IsLocalLowerModel C f g F G 100 1 ∧
      IsMalmDelayTraj C F G (1 / 10) 10 0 100 0 x lam ∧
      IsOfflineOpt C f g 100 0 ∧
      F 0 0 1 < f 0 0 - 1 * ‖(1 : ℝ) - 0‖ ∧
      2 * 1 * 1 + (1 / 10 / 2) * 1 ^ 2 +
        (10 / 2) * (‖(0 : ℝ) - x 0‖ ^ 2 - ‖(0 : ℝ) - x 1‖ ^ 2) - 1 * ‖lam 0‖ <
        (1 / (2 * (1 / 10))) * (‖lam 1‖ ^ 2 - ‖lam 0‖ ^ 2) ∧
      ((1 ^ 2 + 1 ^ 2 + 1 ^ 2) / 2) * √(100 : ℝ) < regret f x 0 100 := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let f : ℕ → ℝ → ℝ := fun t y ↦ (-1 : ℝ) ^ (t + 1) * y
  let g : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  let F : ℕ → ℝ → ℝ → ℝ := fun t x y ↦
    if t % 2 = 0 then (if x = 0 then -10 * y else f t y)
    else (if x = 1 then 1 + 10 * (y - 1) else f t y)
  let G : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t _ y ↦ g t y
  let x : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 0 else 1
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨C, f, g, F, G, x, lam, isClosed_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasBoundedDiam_def]
    refine ⟨one_pos, fun u hu v hv ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    rcases hu with ⟨hu0, hu1⟩
    rcases hv with ⟨hv0, hv1⟩
    constructor <;> linarith
  · rw [hasBoundedSubgrad_def]
    refine ⟨one_pos, one_pos, fun t _ ↦ ⟨?_, fun _ ↦ ?_, fun z _ ↦ ⟨?_, ?_⟩⟩⟩
    · simpa only [add_zero] using convexOn_real_affine ((-1 : ℝ) ^ (t + 1)) 0
    · exact convexOn_const (-1 : ℝ) convex_univ
    · intro u hu
      rw [Optimization.mem_hilbertSubdiff_iff] at hu
      have h1 := hu (z + 1)
      have h2 := hu (z - 1)
      simp only [f, add_sub_cancel_left, sub_sub_cancel_left, RCLike.inner_apply,
        conj_trivial] at h1 h2
      have hu_eq : u = (-1 : ℝ) ^ (t + 1) := by linarith
      rw [hu_eq, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
    · intro _ v hv
      rw [Optimization.mem_hilbertSubdiff_iff] at hv
      have h1 := hv (z + 1)
      have h2 := hv (z - 1)
      simp only [g, add_sub_cancel_left, sub_sub_cancel_left, RCLike.inner_apply,
        conj_trivial] at h1 h2
      have hv_eq : v = 0 := by linarith
      rw [hv_eq, norm_zero]
      exact zero_le_one
  · rw [hasSlaterPoint_def]
    refine ⟨one_pos, ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl⟩
  · rw [isLocalLowerModel_def]
    refine ⟨one_pos, fun t _ z hz ↦ ⟨?_, ?_, ?_, fun _ ↦ ?_, ?_⟩⟩
    · dsimp only [F]
      split_ifs
      · simpa only [add_zero] using convexOn_real_affine (-10 : ℝ) 0
      · simpa only [add_zero] using convexOn_real_affine ((-1 : ℝ) ^ (t + 1)) 0
      · have hfun : (fun y : ℝ ↦ 1 + 10 * (y - 1)) = fun y : ℝ ↦ 10 * y + (-9) := by
          ext y
          ring
        rw [hfun]
        exact convexOn_real_affine 10 (-9)
      · simpa only [add_zero] using convexOn_real_affine ((-1 : ℝ) ^ (t + 1)) 0
    · intro y hy
      rcases hy with ⟨hy0, hy1⟩
      dsimp only [F]
      split_ifs with ht hx0 hx1
      · have hpow : (-1 : ℝ) ^ (t + 1) = -1 := by
          obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
          rw [hk, pow_add, pow_mul]
          norm_num
        dsimp only [f]
        rw [hpow]
        linarith
      · exact le_rfl
      · have hpow : (-1 : ℝ) ^ (t + 1) = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
          norm_num
        dsimp only [f]
        rw [hpow]
        linarith
      · exact le_rfl
    · dsimp only [F]
      split_ifs with ht hx0 hx1
      · simp [f, hx0]
      · rfl
      · have hpow : (-1 : ℝ) ^ (t + 1) = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
          norm_num
        simp [f, hx1, hpow]
      · rfl
    · exact ⟨convexOn_const (-1 : ℝ) convex_univ, fun _ _ ↦ le_rfl, rfl⟩
    · intro _ _
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      simp [G, g]
  · rw [isMalmDelayTraj_def]
    refine ⟨fun t ht ↦ ?_, fun t _ _ ↦ ⟨?_, ?_, ?_⟩⟩
    · obtain rfl : t = 0 := by omega
      exact ⟨rfl, rfl⟩
    · dsimp only [x, C]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    · rw [isMinOn_iff]
      intro y _
      have hpos_zero :
          posPartVec (lam t + (1 / 10 : ℝ) • G (t - 0) (x (t - 0)) (x (t + 1))) = 0 := by
        ext j
        simp only [lam, G, g, posPartVec_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
          zero_add]
        norm_num
      rw [augLagProxObj_apply, augLagProxObj_apply, augLag_apply, augLag_apply, hpos_zero]
      simp only [Nat.sub_zero, lam, norm_zero, zero_pow two_ne_zero, sub_self, mul_zero, add_zero]
      rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
      · have hsucc : (t + 1) % 2 ≠ 0 := by omega
        have hx_t : x t = 0 := ite_eq_left ht0
        have hx_succ : x (t + 1) = 1 := ite_eq_right hsucc
        rw [hx_t, hx_succ]
        simp only [F, ite_eq_left ht0, ite_true, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y - 1)]
      · have hsucc : (t + 1) % 2 = 0 := by omega
        have hne : t % 2 ≠ 0 := by omega
        have hx_t : x t = 1 := ite_eq_right hne
        have hx_succ : x (t + 1) = 0 := ite_eq_left hsucc
        rw [hx_t, hx_succ]
        simp only [F, ite_eq_right hne, ite_true, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg y]
    · ext j
      simp only [lam, G, g, posPartVec_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
        zero_add]
      norm_num
  · rw [isOfflineOpt_def]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ by norm_num [g], fun y _ _ ↦ ?_⟩
    have hsum0 : ∑ t ∈ Finset.range 100, f t 0 = 0 := by
      simp [f]
    have hsumy : ∑ t ∈ Finset.range 100, f t y = 0 := by
      simpa only [f, show (100 : ℕ) = 2 * 50 by norm_num] using sum_alt_mul_even 50 y
    linarith
  · simp only [F, f]
    rw [Real.norm_eq_abs]
    norm_num
  · have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 := by simp [x]
    rw [hx0, hx1]
    simp only [lam, norm_zero, zero_pow two_ne_zero, sub_zero, mul_zero, sub_self, Real.norm_eq_abs]
    norm_num
  · rw [regret_def]
    have hterm : ∀ t : ℕ, f t (x t) - f t 0 = if t % 2 = 0 then (0 : ℝ) else 1 := fun t ↦ by
      dsimp only [f, x]
      split_ifs with ht
      · simp
      · have hpow : (-1 : ℝ) ^ (t + 1) = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
          norm_num
        rw [hpow, mul_one, mul_zero, sub_zero]
    simp_rw [hterm]
    have hsum : ∑ t ∈ Finset.range 100, (if t % 2 = 0 then (0 : ℝ) else 1) = 50 := by
      simpa only [show (100 : ℕ) = 2 * 50 by norm_num, Nat.cast_ofNat] using
        sum_indicator_odd_even 50
    have hsqrt : √(100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum, hsqrt]
    norm_num

end LocalModelErratum

end Papers.arxiv_2205_09571
