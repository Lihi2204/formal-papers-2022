module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Segovia, L. C. Vestal, Z. E.
   Musielak, "Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in
   Dynamics", arXiv:2202.02447, https://arxiv.org/abs/2202.02447, DOI:
   https://doi.org/10.1016/j.physleta.2022.128457. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02447.DissipativeForces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Galilean Invariance of Nonstandard Inertia Lagrangians and Dissipative Forces

Formalization of Galilean boost transformations, kinematics, null-Lagrangian gauge invariance of
the standard inertia Lagrangian, Galilean invariance and parameter classification of the first
nonstandard inertia Lagrangian, non-invariance of the second nonstandard inertia Lagrangian,
non-invariance of the generalized forcing and dissipative forces $F_1$ and $F_2$, and the
statement discrepancy in the transformed first nonstandard Lagrangian.

## Main declarations

* `Papers.arxiv_2202_02447.galileanBoostPos`, `galileanBoostVel`,
  `galileanBoostTrajectory`: one-dimensional Galilean boosts (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.galileanStandardGauge`: gauge function
  $\Phi_G(t, q) = -V_0 q + \frac{1}{2} V_0^2 t$ (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.writtenTransformedFirstNSL`: verbatim printed transformed
  Lagrangian $L'_{ns}$ from Section 6 (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.galileanBoostPos_zero`, `galileanBoostVel_zero`,
  `galileanBoostPos_add`, `galileanBoostVel_add`, `galileanBoostTrajectory_zero`,
  `galileanBoostTrajectory_add`: additive group laws for Galilean boosts.
* `Papers.arxiv_2202_02447.hasDerivAt_galileanBoostTrajectory`,
  `contDiffAt_galileanBoostTrajectory`, `deriv_galileanBoostTrajectory`,
  `secondDeriv_galileanBoostTrajectory`, `inertia_galileanInvariant`,
  `isActionStationary_standardInertiaLagrangian_galileanBoost_iff`: trajectory kinematics and
  Galilean invariance of Newton's first law and standard stationary action.
* `Papers.arxiv_2202_02447.gaugeTimeDeriv_galileanStandardGauge`,
  `gaugePosDeriv_galileanStandardGauge`, `totalTimeDeriv_galileanStandardGauge`,
  `standardInertiaLagrangian_galileanBoost_eq`,
  `eulerLagrange_standardInertiaLagrangian_galileanBoost`,
  `standardInertiaLagrangian_not_galileanInvariant`: standard Lagrangian null-Lagrangian shift
  and pointwise non-invariance.
* `Papers.arxiv_2202_02447.firstNSL_galileanBoost_eq`,
  `eulerLagrange_firstNSL_galileanBoost_eq`, `isActionStationary_firstNSL_galileanBoost_iff`,
  `firstNSL_galileanBoost_sameForm_iff`, `firstNSL_galileanBoost_scaling_eq`,
  `firstNSL_galileanBoost_params_iff`, `firstNSL_galileanBoost_params_of_C₁_eq_iff`,
  `firstNSL_galileanBoost_params_of_a₀_eq_iff`, `firstNSL_galileanBoost_params_nonunique`:
  Galilean invariance of `firstNSL`, parameter uniqueness, and scaling classification.
* `Papers.arxiv_2202_02447.secondNSL_galileanBoost_eq`,
  `secondNSL_not_galileanInvariant`: Galilean non-invariance of `secondNSL`.
* `Papers.arxiv_2202_02447.writtenTransformedFirstNSL_eq_firstNSL`,
  `writtenTransformedFirstNSL_erratum`: identity and counterexample for Eq. (17).
* `Papers.arxiv_2202_02447.generalizedForcing_eq_zero_of_shift_invariant`,
  `generalizedForcing_not_galileanInvariant`, `modifiedSecondForce_not_galileanInvariant`,
  `modifiedFirstForce_not_galileanInvariant_same_C₂`,
  `modifiedFirstForce_not_galileanInvariant_transformed_C₂`: non-invariance of
  `generalizedForcing`, $F_1$, and $F_2$.
* `Papers.arxiv_2202_02447.exists_galilean_invariance_and_breaking_witness`: integrated
  smooth witness exhibiting action invariance alongside Lagrangian and force non-invariance.

## Source correspondence

Formalizes Section 6 of A. L. Segovia, L. C. Vestal, and Z. E. Musielak,
*Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics*,
Phys. Lett. A **453** (2022), 128457 (`arXiv:2202.02447v2`):
* Galilean boost transformation $x' = x - V_0 t$, $t' = t$, invariance of $\ddot{x} = 0$, and
  non-invariance of the standard Lagrangian up to a null Lagrangian.
* Eqs. (16)–(17): Galilean invariance of `firstNSL` under $C'_2 = C_2 + v_0 V_0$ and verbatim
  transformed formula `writtenTransformedFirstNSL`.
* Non-invariance of the dissipative forces $F_1$ and $F_2$.

## Formalization notes

* Eq. (17) and condition (iii): substituting $x = x' + V_0 t$ and $\dot{x} = \dot{x}' + V_0$ into
  Eq. (16) yields `firstNSL` at $(q', v')$ with $C'_2 = C_2 + v_0 V_0$ (matching the subsequent
  prose, which adds $v_0 V_0$ to $C_2$). However, Eq. (17) (`writtenTransformedFirstNSL`) primes
  $(C'_1, C'_2, a'_0, v'_0)$ while retaining $+v'_0 V_0$, and condition (iii) is stated as
  $C'_2 + v_0 V_0 = C_2$. When $C'_1 = C_1$, $a'_0 = a_0$, $v'_0 = v_0$, and
  $C'_2 + v_0 V_0 = C_2$, `writtenTransformedFirstNSL` collapses to the unboosted `firstNSL`
  (`writtenTransformedFirstNSL_eq_firstNSL`) and disagrees with `firstNSL` on boosted
  coordinates (`writtenTransformedFirstNSL_erratum`).
* Conditions (i)–(ii): functional equality of `firstNSL` across a Galilean boost only determines
  $(a'_0, v'_0, C'_1, C'_2)$ up to the one-parameter scaling
  $(r a_0, r v_0, C_1 / r^3, r(C_2 + v_0 V_0))$ for $r \neq 0$ (assuming $(a'_0, v'_0) \neq (0, 0)$
  so the denominator does not vanish identically; see `firstNSL_galileanBoost_params_iff` and
  `firstNSL_galileanBoost_params_nonunique`). Fixing $C'_1 = C_1$ or $a'_0 = a_0$ forces $r = 1$.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2202_02447

/-! ### Definitions: Galilean boosts, standard gauge, and written transformed Lagrangian -/

/-- Galilean boost on position: $q' = q - V_0 t$. -/
noncomputable def galileanBoostPos (V₀ t q : ℝ) : ℝ := q - V₀ * t

/-- Definitional unfolding of `galileanBoostPos`. -/
theorem galileanBoostPos_def : galileanBoostPos = fun V₀ t q ↦ q - V₀ * t := rfl

/-- Evaluation lemma for `galileanBoostPos`. -/
@[simp, grind =]
theorem galileanBoostPos_apply (V₀ t q : ℝ) : galileanBoostPos V₀ t q = q - V₀ * t := rfl

/-- Galilean boost on velocity: $v' = v - V_0$. -/
noncomputable def galileanBoostVel (V₀ v : ℝ) : ℝ := v - V₀

/-- Definitional unfolding of `galileanBoostVel`. -/
theorem galileanBoostVel_def : galileanBoostVel = fun V₀ v ↦ v - V₀ := rfl

/-- Evaluation lemma for `galileanBoostVel`. -/
@[simp, grind =]
theorem galileanBoostVel_apply (V₀ v : ℝ) : galileanBoostVel V₀ v = v - V₀ := rfl

/-- Galilean boost acting on a trajectory: $x'(t) = x(t) - V_0 t$. -/
noncomputable def galileanBoostTrajectory (V₀ : ℝ) (x : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ galileanBoostPos V₀ t (x t)

/-- Definitional unfolding of `galileanBoostTrajectory`. -/
theorem galileanBoostTrajectory_def (V₀ : ℝ) (x : ℝ → ℝ) :
    galileanBoostTrajectory V₀ x = fun t ↦ galileanBoostPos V₀ t (x t) := rfl

/-- Evaluation lemma for `galileanBoostTrajectory`. -/
@[simp, grind =]
theorem galileanBoostTrajectory_apply (V₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    galileanBoostTrajectory V₀ x t = galileanBoostPos V₀ t (x t) := rfl

/-- Gauge function $\Phi_G(t, q) = -V_0 q + \frac{1}{2} V_0^2 t$ whose total time derivative
gives the null-Lagrangian shift of `standardInertiaLagrangian` under a Galilean boost. -/
noncomputable def galileanStandardGauge (V₀ : ℝ) : ℝ → ℝ → ℝ :=
  fun t q ↦ -V₀ * q + (1 / 2) * V₀ ^ 2 * t

/-- Definitional unfolding of `galileanStandardGauge`. -/
theorem galileanStandardGauge_def (V₀ : ℝ) :
    galileanStandardGauge V₀ = fun t q ↦ -V₀ * q + (1 / 2) * V₀ ^ 2 * t := rfl

/-- Evaluation lemma for `galileanStandardGauge`. -/
@[simp, grind =]
theorem galileanStandardGauge_apply (V₀ t q : ℝ) :
    galileanStandardGauge V₀ t q = -V₀ * q + (1 / 2) * V₀ ^ 2 * t := rfl

/-- Verbatim printed transformed first nonstandard Lagrangian
$(C'_1 f'(t)^2 (f'(t) v - a'_0 q + C'_2 + v'_0 V_0))^{-1}$ from Section 6. -/
noncomputable def writtenTransformedFirstNSL (C₁' C₂' a₀' v₀' V₀ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦
    1 / (C₁' * inertiaFactor a₀' v₀' t ^ 2 *
      (inertiaFactor a₀' v₀' t * pv.2 - a₀' * pv.1 + C₂' + v₀' * V₀))

/-- Definitional unfolding of `writtenTransformedFirstNSL`. -/
theorem writtenTransformedFirstNSL_def (C₁' C₂' a₀' v₀' V₀ : ℝ) :
    writtenTransformedFirstNSL C₁' C₂' a₀' v₀' V₀ = fun t pv ↦
      1 / (C₁' * inertiaFactor a₀' v₀' t ^ 2 *
        (inertiaFactor a₀' v₀' t * pv.2 - a₀' * pv.1 + C₂' + v₀' * V₀)) := rfl

/-- Evaluation lemma for `writtenTransformedFirstNSL`. -/
@[simp, grind =]
theorem writtenTransformedFirstNSL_apply (C₁' C₂' a₀' v₀' V₀ t : ℝ) (pv : ℝ × ℝ) :
    writtenTransformedFirstNSL C₁' C₂' a₀' v₀' V₀ t pv =
      1 / (C₁' * inertiaFactor a₀' v₀' t ^ 2 *
        (inertiaFactor a₀' v₀' t * pv.2 - a₀' * pv.1 + C₂' + v₀' * V₀)) := rfl

/-! ### Boost algebra, trajectory kinematics, and invariance of Newton's first law -/

/-- A zero-velocity Galilean boost acts as the identity on position. -/
theorem galileanBoostPos_zero (t q : ℝ) : galileanBoostPos 0 t q = q := by
  rw [galileanBoostPos_apply, zero_mul, sub_zero]

/-- A zero-velocity Galilean boost acts as the identity on velocity. -/
theorem galileanBoostVel_zero (v : ℝ) : galileanBoostVel 0 v = v := by
  rw [galileanBoostVel_apply, sub_zero]

/-- Composition of Galilean position boosts is additive in the boost velocity. -/
theorem galileanBoostPos_add (V₁ V₂ t q : ℝ) :
    galileanBoostPos (V₁ + V₂) t q = galileanBoostPos V₂ t (galileanBoostPos V₁ t q) := by
  simp only [galileanBoostPos_apply]; ring

/-- Composition of Galilean velocity boosts is additive in the boost velocity. -/
theorem galileanBoostVel_add (V₁ V₂ v : ℝ) :
    galileanBoostVel (V₁ + V₂) v = galileanBoostVel V₂ (galileanBoostVel V₁ v) := by
  simp only [galileanBoostVel_apply]; ring

/-- A zero-velocity Galilean boost acts as the identity on trajectories. -/
theorem galileanBoostTrajectory_zero (x : ℝ → ℝ) : galileanBoostTrajectory 0 x = x := by
  funext t; rw [galileanBoostTrajectory_apply, galileanBoostPos_zero]

/-- Composition of Galilean trajectory boosts is additive in the boost velocity. -/
theorem galileanBoostTrajectory_add (V₁ V₂ : ℝ) (x : ℝ → ℝ) :
    galileanBoostTrajectory (V₁ + V₂) x =
      galileanBoostTrajectory V₂ (galileanBoostTrajectory V₁ x) := by
  funext t; simp only [galileanBoostTrajectory_apply, galileanBoostPos_add]

/-- Where `x` has derivative `v` at `t`, the boosted trajectory `galileanBoostTrajectory V₀ x` has
derivative `galileanBoostVel V₀ v` at `t`. -/
theorem hasDerivAt_galileanBoostTrajectory {V₀ : ℝ} {x : ℝ → ℝ} {v t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (galileanBoostTrajectory V₀ x) (galileanBoostVel V₀ v) t := by
  have hfun : galileanBoostTrajectory V₀ x = fun s ↦ x s - V₀ * s := by
    funext s; rw [galileanBoostTrajectory_apply, galileanBoostPos_apply]
  rw [hfun, galileanBoostVel_apply]
  exact (hx.sub ((hasDerivAt_id' t).const_mul V₀)).congr_deriv (by ring)

/-- A Galilean boost preserves `ContDiffAt ℝ n` regularity along trajectories. -/
theorem contDiffAt_galileanBoostTrajectory {n : ℕ∞ω} {V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ n x t) :
    ContDiffAt ℝ n (galileanBoostTrajectory V₀ x) t := by
  have hfun : galileanBoostTrajectory V₀ x = fun s ↦ x s - V₀ * s := by
    funext s; rw [galileanBoostTrajectory_apply, galileanBoostPos_apply]
  rw [hfun]
  exact hx.sub (contDiffAt_const.mul contDiffAt_id)

/-- Where `x` is differentiable at `t`, the derivative of `galileanBoostTrajectory V₀ x` at `t`
equals `galileanBoostVel V₀ (deriv x t)`. -/
theorem deriv_galileanBoostTrajectory {V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) :
    deriv (galileanBoostTrajectory V₀ x) t = galileanBoostVel V₀ (deriv x t) :=
  (hasDerivAt_galileanBoostTrajectory hx.hasDerivAt).deriv

/-- Along a `C²` curve `x`, the second derivative of `galileanBoostTrajectory V₀ x` at `t`
equals `deriv (deriv x) t`. -/
theorem secondDeriv_galileanBoostTrajectory {V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    deriv (deriv (galileanBoostTrajectory V₀ x)) t = deriv (deriv x) t := by
  have hnear : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s :=
    ((hx.of_le one_le_two).eventually (by simp)).mono fun s hs ↦ hs.differentiableAt one_ne_zero
  have hd_eq : deriv (galileanBoostTrajectory V₀ x) =ᶠ[𝓝 t] fun s ↦ deriv x s - V₀ := by
    filter_upwards [hnear] with s hs
    rw [deriv_galileanBoostTrajectory hs, galileanBoostVel_apply]
  have hdx : DifferentiableAt ℝ (deriv x) t :=
    (hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [hd_eq.deriv_eq]
  exact (hdx.hasDerivAt.sub_const V₀).deriv

/-- Along a `C²` curve `x`, Newton's first law $\ddot{x}(t) = 0$ is invariant under Galilean
boosts. -/
theorem inertia_galileanInvariant {V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    deriv (deriv (galileanBoostTrajectory V₀ x)) t = 0 ↔ deriv (deriv x) t = 0 := by
  rw [secondDeriv_galileanBoostTrajectory hx]

private lemma contDiffAt_standardInertiaLagrangian (t q v : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry standardInertiaLagrangian) (t, (q, v)) := by
  have hfun : Function.uncurry standardInertiaLagrangian = fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / 2 := by
    funext z; rw [Function.uncurry_apply_pair, standardInertiaLagrangian_apply]
  rw [hfun]; fun_prop

/-- For `2 ≤ n ≤ ∞` and a curve `x` that is `C^n` on `[a, b]`, stationary action for
`standardInertiaLagrangian` is invariant under Galilean boosts. -/
theorem isActionStationary_standardInertiaLagrangian_galileanBoost_iff
    {n : WithTop ℕ∞} {V₀ : ℝ} {x : ℝ → ℝ} {a b : ℝ} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hx : ∀ t ∈ uIcc a b, ContDiffAt ℝ n x t) :
    TauCeti.IsActionStationary n standardInertiaLagrangian
        (galileanBoostTrajectory V₀ x) a b ↔
      TauCeti.IsActionStationary n standardInertiaLagrangian x a b := by
  have hx' : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (galileanBoostTrajectory V₀ x) t :=
    fun t ht ↦ contDiffAt_galileanBoostTrajectory (hx t ht)
  rw [isActionStationary_iff_eulerLagrange_eq_zero hn hn' hx'
      (fun t _ ↦ contDiffAt_standardInertiaLagrangian _ _ _),
    isActionStationary_iff_eulerLagrange_eq_zero hn hn' hx
      (fun t _ ↦ contDiffAt_standardInertiaLagrangian _ _ _)]
  refine forall₂_congr fun t ht ↦ ?_
  have hx2 : ContDiffAt ℝ 2 x t := (hx t (uIoo_subset_uIcc_self ht)).of_le hn
  have hdx : DifferentiableAt ℝ (deriv x) t :=
    (hx2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdx' : DifferentiableAt ℝ (deriv (galileanBoostTrajectory V₀ x)) t :=
    ((contDiffAt_galileanBoostTrajectory hx2).derivWithin (m := 1) le_rfl).differentiableAt
      one_ne_zero
  rw [eulerLagrange_standardInertiaLagrangian hdx', eulerLagrange_standardInertiaLagrangian hdx,
    secondDeriv_galileanBoostTrajectory hx2]

/-! ### Standard Lagrangian non-invariance and null-Lagrangian shift -/

/-- The partial time derivative of `galileanStandardGauge V₀` equals `(1 / 2) * V₀ ^ 2`. -/
theorem gaugeTimeDeriv_galileanStandardGauge (V₀ t q : ℝ) :
    gaugeTimeDeriv (galileanStandardGauge V₀) t q = (1 / 2) * V₀ ^ 2 := by
  rw [gaugeTimeDeriv_apply, show (fun s ↦ galileanStandardGauge V₀ s q) =
      fun s ↦ -V₀ * q + (1 / 2) * V₀ ^ 2 * s from funext fun _ ↦ galileanStandardGauge_apply ..]
  exact ((((hasDerivAt_id' t).const_mul ((1 / 2) * V₀ ^ 2)).const_add (-V₀ * q)).congr_deriv
    (by ring)).deriv

/-- The partial position derivative of `galileanStandardGauge V₀` equals `-V₀`. -/
theorem gaugePosDeriv_galileanStandardGauge (V₀ t q : ℝ) :
    gaugePosDeriv (galileanStandardGauge V₀) t q = -V₀ := by
  rw [gaugePosDeriv_apply, show (fun y ↦ galileanStandardGauge V₀ t y) =
      fun y ↦ -V₀ * y + (1 / 2) * V₀ ^ 2 * t from funext fun _ ↦ galileanStandardGauge_apply ..]
  exact ((((hasDerivAt_id' q).const_mul (-V₀)).add_const ((1 / 2) * V₀ ^ 2 * t)).congr_deriv
    (by ring)).deriv

/-- The total time derivative of `galileanStandardGauge V₀` equals `-V₀ * v + (1 / 2) * V₀ ^ 2`. -/
theorem totalTimeDeriv_galileanStandardGauge (V₀ t q v : ℝ) :
    totalTimeDeriv (galileanStandardGauge V₀) t (q, v) = -V₀ * v + (1 / 2) * V₀ ^ 2 := by
  rw [totalTimeDeriv_apply, gaugeTimeDeriv_galileanStandardGauge,
    gaugePosDeriv_galileanStandardGauge]; ring

/-- **Null-Lagrangian shift of the standard inertia Lagrangian.** A Galilean boost shifts
`standardInertiaLagrangian` by `totalTimeDeriv (galileanStandardGauge V₀)`. -/
theorem standardInertiaLagrangian_galileanBoost_eq (V₀ t q v : ℝ) :
    standardInertiaLagrangian t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
      standardInertiaLagrangian t (q, v) +
        totalTimeDeriv (galileanStandardGauge V₀) t (q, v) := by
  rw [standardInertiaLagrangian_apply, standardInertiaLagrangian_apply, galileanBoostVel_apply,
    totalTimeDeriv_galileanStandardGauge]; ring

/-- Along a `C²` curve `x`, the Euler–Lagrange expression of `standardInertiaLagrangian` is
invariant under Galilean boosts. -/
theorem eulerLagrange_standardInertiaLagrangian_galileanBoost {V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange standardInertiaLagrangian (galileanBoostTrajectory V₀ x) t =
      eulerLagrange standardInertiaLagrangian x t := by
  have hdx := (hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdx' := ((contDiffAt_galileanBoostTrajectory (V₀ := V₀) hx).derivWithin
    (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [eulerLagrange_standardInertiaLagrangian hdx', eulerLagrange_standardInertiaLagrangian hdx,
    secondDeriv_galileanBoostTrajectory hx]

/-- For every nonzero boost velocity `V₀ ≠ 0`, `standardInertiaLagrangian` fails to be pointwise
Galilean invariant. -/
theorem standardInertiaLagrangian_not_galileanInvariant {V₀ : ℝ} (hV₀ : V₀ ≠ 0) :
    ∃ q v t,
      standardInertiaLagrangian t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) ≠
        standardInertiaLagrangian t (q, v) := by
  refine ⟨0, 0, 0, ?_⟩
  rw [standardInertiaLagrangian_apply, standardInertiaLagrangian_apply, galileanBoostVel_apply]
  simpa using div_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr hV₀)) two_ne_zero

/-! ### Galilean invariance of `firstNSL`, parameter classification, and `secondNSL` -/

private lemma firstNSLDenom_galileanBoost_eq (C₁ C₂ a₀ v₀ V₀ t q v : ℝ) :
    firstNSLDenom C₁ (C₂ + v₀ * V₀) a₀ v₀ t (galileanBoostPos V₀ t q)
        (galileanBoostVel V₀ v) =
      firstNSLDenom C₁ C₂ a₀ v₀ t q v := by
  simp only [firstNSLDenom_apply, galileanBoostPos_apply, galileanBoostVel_apply,
    inertiaFactor_apply]
  ring

/-- **Exact Galilean invariance of `firstNSL`.** Under a Galilean boost of `(q, v)` together with
the constant shift `C₂ ↦ C₂ + v₀ * V₀`, `firstNSL` is invariant on its nonvanishing domain
`firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0`. -/
theorem firstNSL_galileanBoost_eq {C₁ C₂ a₀ v₀ V₀ t q v : ℝ}
    (hD : firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0) :
    firstNSL C₁ (C₂ + v₀ * V₀) a₀ v₀ t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
      firstNSL C₁ C₂ a₀ v₀ t (q, v) := by
  have hD' : firstNSLDenom C₁ (C₂ + v₀ * V₀) a₀ v₀ t
      (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 := by
    rwa [firstNSLDenom_galileanBoost_eq]
  rw [firstNSL_apply, firstNSL_apply, div_eq_div_iff hD' hD, one_mul, one_mul,
    firstNSLDenom_galileanBoost_eq]

/-- Along a `C²` curve `x` where `C₁ ≠ 0`, `inertiaFactor a₀ v₀ t ≠ 0`, and
`inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0`, the Euler–Lagrange expression of
`firstNSL` is preserved under boosting `x` and shifting `C₂` to `C₂ + v₀ * V₀`. -/
theorem eulerLagrange_firstNSL_galileanBoost_eq {C₁ C₂ a₀ v₀ V₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0) :
    eulerLagrange (firstNSL C₁ (C₂ + v₀ * V₀) a₀ v₀) (galileanBoostTrajectory V₀ x) t =
      eulerLagrange (firstNSL C₁ C₂ a₀ v₀) x t := by
  have hx_d := hx.differentiableAt two_ne_zero
  have hdx_d := (hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hx' := contDiffAt_galileanBoostTrajectory (V₀ := V₀) hx
  have hdx'_d := (hx'.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hlin_eq : inertiaFactor a₀ v₀ t * deriv (galileanBoostTrajectory V₀ x) t -
        a₀ * galileanBoostTrajectory V₀ x t + (C₂ + v₀ * V₀) =
      inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ := by
    rw [deriv_galileanBoostTrajectory hx_d, galileanBoostTrajectory_apply, galileanBoostPos_apply,
      galileanBoostVel_apply, inertiaFactor_apply]; ring
  rw [eulerLagrange_firstNSL (hx'.differentiableAt two_ne_zero) hdx'_d hC₁ hf (hlin_eq ▸ hlin),
    eulerLagrange_firstNSL hx_d hdx_d hC₁ hf hlin, secondDeriv_galileanBoostTrajectory hx, hlin_eq]

private lemma contDiffAt_firstNSL {C₁ C₂ a₀ v₀ t q v : ℝ} (hC₁ : C₁ ≠ 0)
    (hf : inertiaFactor a₀ v₀ t ≠ 0) (hlin : inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (firstNSL C₁ C₂ a₀ v₀)) (t, (q, v)) := by
  have huncurry : Function.uncurry (firstNSL C₁ C₂ a₀ v₀) =
      fun z : ℝ × ℝ × ℝ ↦
        1 / (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂)) := by
    funext z; rw [Function.uncurry_apply_pair, firstNSL_apply, firstNSLDenom_apply,
      inertiaFactor_apply]
  have hden : C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * v - a₀ * q + C₂) ≠ 0 := by
    rw [← inertiaFactor_apply a₀ v₀ t]
    exact mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) hlin
  rw [huncurry]; exact contDiffAt_const.div (by fun_prop) hden

/-- For `2 ≤ n ≤ ∞` and a `C^n` curve `x` on `[a, b]` with nonvanishing `C₁`, `inertiaFactor`,
and linear denominator factor along `[a, b]`, stationary action for `firstNSL` is invariant under
boosting `x` and shifting `C₂` to `C₂ + v₀ * V₀`. -/
theorem isActionStationary_firstNSL_galileanBoost_iff {n : WithTop ℕ∞}
    {C₁ C₂ a₀ v₀ V₀ : ℝ} {x : ℝ → ℝ} {a b : ℝ} (hn : 2 ≤ n) (hn' : n ≤ ∞) (hC₁ : C₁ ≠ 0)
    (hx : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ n x t ∧ inertiaFactor a₀ v₀ t ≠ 0 ∧
        inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0) :
    TauCeti.IsActionStationary n (firstNSL C₁ (C₂ + v₀ * V₀) a₀ v₀)
        (galileanBoostTrajectory V₀ x) a b ↔
      TauCeti.IsActionStationary n (firstNSL C₁ C₂ a₀ v₀) x a b := by
  have hL' : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry (firstNSL C₁ (C₂ + v₀ * V₀) a₀ v₀))
        (t, (galileanBoostTrajectory V₀ x t, deriv (galileanBoostTrajectory V₀ x) t)) := by
    intro t ht
    have hxd := ((hx t ht).1.of_le hn).differentiableAt two_ne_zero
    have hlin' : inertiaFactor a₀ v₀ t * deriv (galileanBoostTrajectory V₀ x) t -
        a₀ * galileanBoostTrajectory V₀ x t + (C₂ + v₀ * V₀) ≠ 0 := by
      rw [deriv_galileanBoostTrajectory hxd, galileanBoostTrajectory_apply, galileanBoostPos_apply,
        galileanBoostVel_apply, inertiaFactor_apply]
      have hlin0 := (hx t ht).2.2; rw [inertiaFactor_apply] at hlin0
      rwa [show (a₀ * t + v₀) * (deriv x t - V₀) - a₀ * (x t - V₀ * t) + (C₂ + v₀ * V₀) =
        (a₀ * t + v₀) * deriv x t - a₀ * x t + C₂ by ring]
    exact contDiffAt_firstNSL hC₁ (hx t ht).2.1 hlin'
  rw [isActionStationary_iff_eulerLagrange_eq_zero hn hn'
      (fun t ht ↦ contDiffAt_galileanBoostTrajectory (hx t ht).1) hL',
    isActionStationary_iff_eulerLagrange_eq_zero hn hn' (fun t ht ↦ (hx t ht).1)
      (fun t ht ↦ contDiffAt_firstNSL hC₁ (hx t ht).2.1 (hx t ht).2.2)]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' := uIoo_subset_uIcc_self ht
  rw [eulerLagrange_firstNSL_galileanBoost_eq ((hx t ht').1.of_le hn) hC₁
    (hx t ht').2.1 (hx t ht').2.2]

/-- With fixed `C₁, a₀, v₀` and nonzero denominators on both sides, `firstNSL` takes the same
value at boosted coordinates `(q', v')` as at `(q, v)` if and only if `C₂' = C₂ + v₀ * V₀`. -/
theorem firstNSL_galileanBoost_sameForm_iff {C₁ C₂ C₂' a₀ v₀ V₀ t q v : ℝ}
    (hD : firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0)
    (hD' : firstNSLDenom C₁ C₂' a₀ v₀ t (galileanBoostPos V₀ t q)
      (galileanBoostVel V₀ v) ≠ 0) :
    firstNSL C₁ C₂' a₀ v₀ t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
      firstNSL C₁ C₂ a₀ v₀ t (q, v) ↔ C₂' = C₂ + v₀ * V₀ := by
  constructor
  · intro heq
    rw [firstNSL_apply, firstNSL_apply, div_eq_div_iff hD' hD, one_mul, one_mul] at heq
    rw [firstNSLDenom_apply] at hD
    have hmul := mul_ne_zero_iff.mp hD
    have hcoeff : C₁ * inertiaFactor a₀ v₀ t ^ 2 ≠ 0 := hmul.1
    simp only [firstNSLDenom_apply, galileanBoostPos_apply, galileanBoostVel_apply,
      inertiaFactor_apply] at heq hcoeff
    have hlin := mul_left_cancel₀ hcoeff heq.symm
    linarith
  · intro hC₂
    rw [hC₂, firstNSL_galileanBoost_eq hD]

/-- Scaling invariance of `firstNSL` under
`(a₀, v₀, C₁, C₂) ↦ (r a₀, r v₀, C₁ / r³, r (C₂ + v₀ V₀))`
for any `r ≠ 0` combined with a Galilean boost on the nonvanishing domain
`firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0`. -/
theorem firstNSL_galileanBoost_scaling_eq {C₁ C₂ a₀ v₀ V₀ r t q v : ℝ} (hr : r ≠ 0)
    (hD : firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0) :
    firstNSL (C₁ / r ^ 3) (r * (C₂ + v₀ * V₀)) (r * a₀) (r * v₀) t
        (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
      firstNSL C₁ C₂ a₀ v₀ t (q, v) := by
  have hDeq : firstNSLDenom (C₁ / r ^ 3) (r * (C₂ + v₀ * V₀)) (r * a₀) (r * v₀) t
      (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) =
      firstNSLDenom C₁ C₂ a₀ v₀ t q v := by
    simp only [firstNSLDenom_apply, galileanBoostPos_apply, galileanBoostVel_apply,
      inertiaFactor_apply]
    field_simp [hr]
    ring
  have hD' : firstNSLDenom (C₁ / r ^ 3) (r * (C₂ + v₀ * V₀)) (r * a₀) (r * v₀) t
      (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 :=
    hDeq ▸ hD
  rw [firstNSL_apply, firstNSL_apply, div_eq_div_iff hD' hD, one_mul, one_mul, hDeq]

private lemma firstNSLDenom_eq_of_forall_vel {C₁ C₂ a₀ v₀ C₁' C₂' a₀' v₀' V₀ t q : ℝ}
    (hC₁ : C₁ ≠ 0) (hC₁' : C₁' ≠ 0)
    (hf : inertiaFactor a₀ v₀ t ≠ 0) (hf' : inertiaFactor a₀' v₀' t ≠ 0)
    (h : ∀ v, firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0 →
      firstNSLDenom C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 →
      firstNSL C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
        firstNSL C₁ C₂ a₀ v₀ t (q, v)) :
    ∀ v, firstNSLDenom C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) =
      firstNSLDenom C₁ C₂ a₀ v₀ t q v := by
  let v₁ : ℝ := (a₀ * q - C₂) / inertiaFactor a₀ v₀ t
  let v₂ : ℝ := V₀ + (a₀' * galileanBoostPos V₀ t q - C₂') / inertiaFactor a₀' v₀' t
  let u₁ : ℝ := |v₁| + |v₂| + 1
  let u₂ : ℝ := |v₁| + |v₂| + 2
  have hu_good : ∀ u : ℝ, u = u₁ ∨ u = u₂ →
      firstNSLDenom C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ u) =
        firstNSLDenom C₁ C₂ a₀ v₀ t q u := by
    intro u hu
    have hlt1 : v₁ < u := by
      have h1 := le_abs_self v₁; have h2 := abs_nonneg v₂
      rcases hu with rfl | rfl <;> linarith
    have hlt2 : v₂ < u := by
      have h1 := abs_nonneg v₁; have h2 := le_abs_self v₂
      rcases hu with rfl | rfl <;> linarith
    have hD : firstNSLDenom C₁ C₂ a₀ v₀ t q u ≠ 0 := by
      rw [firstNSLDenom_apply]
      refine mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) fun hzero ↦ hlt1.ne' ?_
      dsimp only [v₁]; rw [eq_div_iff hf]; linarith
    have hD' : firstNSLDenom C₁' C₂' a₀' v₀' t
        (galileanBoostPos V₀ t q) (galileanBoostVel V₀ u) ≠ 0 := by
      rw [firstNSLDenom_apply]
      refine mul_ne_zero (mul_ne_zero hC₁' (pow_ne_zero 2 hf')) fun hzero ↦ hlt2.ne' ?_
      rw [galileanBoostVel_apply] at hzero; dsimp only [v₂]
      have hsub : u - V₀ = (a₀' * galileanBoostPos V₀ t q - C₂') / inertiaFactor a₀' v₀' t := by
        rw [eq_div_iff hf']; linarith
      linarith
    have hval := h u hD hD'
    rw [firstNSL_apply, firstNSL_apply, div_eq_div_iff hD' hD, one_mul, one_mul] at hval
    exact hval.symm
  have heq1 := hu_good u₁ (Or.inl rfl)
  have heq2 := hu_good u₂ (Or.inr rfl)
  simp only [firstNSLDenom_apply, galileanBoostPos_apply, galileanBoostVel_apply,
    inertiaFactor_apply] at heq1 heq2 ⊢
  have hdiff : C₁' * (a₀' * t + v₀') ^ 3 - C₁ * (a₀ * t + v₀) ^ 3 = 0 := by
    have hsub : (C₁' * (a₀' * t + v₀') ^ 3 - C₁ * (a₀ * t + v₀) ^ 3) * (u₂ - u₁) = 0 := by
      calc _ = (C₁' * (a₀' * t + v₀') ^ 2 * ((a₀' * t + v₀') * (u₂ - V₀) -
              a₀' * (q - V₀ * t) + C₂') -
            C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * u₂ - a₀ * q + C₂)) -
            (C₁' * (a₀' * t + v₀') ^ 2 * ((a₀' * t + v₀') * (u₁ - V₀) -
              a₀' * (q - V₀ * t) + C₂') -
            C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * u₁ - a₀ * q + C₂)) := by ring
        _ = 0 := by rw [heq2, heq1]; ring
    exact (mul_eq_zero.mp hsub).resolve_right (by dsimp only [u₁, u₂]; norm_num)
  intro v
  have h3 : C₁' * (a₀' * t + v₀') ^ 3 = C₁ * (a₀ * t + v₀) ^ 3 := sub_eq_zero.mp hdiff
  calc _ = C₁' * (a₀' * t + v₀') ^ 2 * ((a₀' * t + v₀') * (u₁ - V₀) -
            a₀' * (q - V₀ * t) + C₂') + (v - u₁) * C₁' * (a₀' * t + v₀') ^ 3 := by ring
    _ = C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * u₁ - a₀ * q + C₂) +
          (v - u₁) * C₁ * (a₀ * t + v₀) ^ 3 := by rw [heq1]; linear_combination (v - u₁) * h3
    _ = _ := by ring

/-- **Full parameter characterization under Galilean boosts.** Provided `C₁ ≠ 0`, `C₁' ≠ 0`,
`a₀ ≠ 0`, and `(a₀', v₀') ≠ (0, 0)`, `firstNSL C₁' C₂' a₀' v₀'` equals `firstNSL C₁ C₂ a₀ v₀`
across a Galilean boost on their common nonvanishing domain if and only if
`(a₀', v₀', C₁', C₂') = (r a₀, r v₀, C₁ / r³, r (C₂ + v₀ V₀))` for some `r ≠ 0`. -/
theorem firstNSL_galileanBoost_params_iff {C₁ C₂ a₀ v₀ C₁' C₂' a₀' v₀' V₀ : ℝ}
    (hC₁ : C₁ ≠ 0) (hC₁' : C₁' ≠ 0) (ha₀ : a₀ ≠ 0) (ha₀v₀' : a₀' ≠ 0 ∨ v₀' ≠ 0) :
    (∀ t q v,
      firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0 →
      firstNSLDenom C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 →
      firstNSL C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
        firstNSL C₁ C₂ a₀ v₀ t (q, v)) ↔
    (∃ r : ℝ, r ≠ 0 ∧ a₀' = r * a₀ ∧ v₀' = r * v₀ ∧
      C₁' = C₁ / r ^ 3 ∧ C₂' = r * (C₂ + v₀ * V₀)) := by
  constructor
  · intro h
    let t₁ : ℝ := -v₀ / a₀
    let t₂ : ℝ := if a₀' = 0 then 0 else -v₀' / a₀'
    let t : ℝ := |t₁| + |t₂| + 1
    have hf : inertiaFactor a₀ v₀ t ≠ 0 := by
      rw [inertiaFactor_apply]; intro hzero
      have ht : t = t₁ := by dsimp [t₁]; field_simp [ha₀]; linarith
      have h1 := le_abs_self t₁; have h2 := abs_nonneg t₂; dsimp [t] at ht; linarith
    have hf' : inertiaFactor a₀' v₀' t ≠ 0 := by
      rw [inertiaFactor_apply]
      rcases eq_or_ne a₀' 0 with ha0 | ha0
      · simpa [ha0] using ha₀v₀'.resolve_left (not_not.mpr ha0)
      · intro hzero
        have ht : t = t₂ := by
          dsimp [t₂]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc ha0]; field_simp [ha0]; linarith
        have h1 := abs_nonneg t₁; have h2 := le_abs_self t₂; dsimp [t] at ht; linarith
    have hq0 := firstNSLDenom_eq_of_forall_vel (q := 0) hC₁ hC₁' hf hf' (h t 0)
    have hq1 := firstNSLDenom_eq_of_forall_vel (q := 1) hC₁ hC₁' hf hf' (h t 1)
    have h00 := hq0 0; have h01 := hq0 1; have h10 := hq1 0
    simp only [firstNSLDenom_apply, galileanBoostPos_apply, galileanBoostVel_apply,
      inertiaFactor_apply] at h00 h01 h10
    have heq_v : C₁' * (a₀' * t + v₀') ^ 3 = C₁ * (a₀ * t + v₀) ^ 3 := by
      linear_combination h01 - h00
    have heq_q : C₁' * a₀' * (a₀' * t + v₀') ^ 2 = C₁ * a₀ * (a₀ * t + v₀) ^ 2 := by
      linear_combination h00 - h10
    have heq_c : C₁' * (a₀' * t + v₀') ^ 2 * (C₂' - v₀' * V₀) = C₁ * (a₀ * t + v₀) ^ 2 * C₂ := by
      linear_combination h00
    have ha₀' : a₀' ≠ 0 := by
      intro h0; rw [h0, zero_mul, mul_zero, zero_mul] at heq_q
      rw [inertiaFactor_apply] at hf
      exact mul_ne_zero (mul_ne_zero hC₁ ha₀) (pow_ne_zero 2 hf) heq_q.symm
    let r : ℝ := a₀' / a₀
    have hr : r ≠ 0 := div_ne_zero ha₀' ha₀
    have ha₀'_eq : a₀' = r * a₀ := by dsimp [r]; field_simp [ha₀]
    rw [inertiaFactor_apply] at hf hf'
    have hcross : (a₀' * t + v₀') * a₀ = (a₀ * t + v₀) * a₀' := by
      have hmul : C₁' * (a₀' * t + v₀') ^ 2 * (a₀ * t + v₀) ^ 2 *
          ((a₀' * t + v₀') * a₀ - (a₀ * t + v₀) * a₀') = 0 := by
        calc _ = (C₁' * (a₀' * t + v₀') ^ 3) * (a₀ * (a₀ * t + v₀) ^ 2) -
              (C₁' * a₀' * (a₀' * t + v₀') ^ 2) * (a₀ * t + v₀) ^ 3 := by ring
          _ = (C₁ * (a₀ * t + v₀) ^ 3) * (a₀ * (a₀ * t + v₀) ^ 2) -
              (C₁ * a₀ * (a₀ * t + v₀) ^ 2) * (a₀ * t + v₀) ^ 3 := by rw [heq_v, heq_q]
          _ = 0 := by ring
      have hnz := mul_ne_zero (mul_ne_zero hC₁' (pow_ne_zero 2 hf')) (pow_ne_zero 2 hf)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
    have hv₀'_eq : v₀' = r * v₀ := by dsimp [r]; field_simp [ha₀]; linarith [hcross]
    have hfac' : a₀' * t + v₀' = r * (a₀ * t + v₀) := by rw [ha₀'_eq, hv₀'_eq]; ring
    have hC₁'_eq : C₁' = C₁ / r ^ 3 := by
      rw [hfac'] at heq_v; field_simp [hr]
      exact mul_right_cancel₀ (pow_ne_zero 3 hf) (by linear_combination heq_v)
    have hC₂'_eq : C₂' = r * (C₂ + v₀ * V₀) := by
      rw [hfac', hC₁'_eq, hv₀'_eq] at heq_c
      have hnz : C₁ * (a₀ * t + v₀) ^ 2 ≠ 0 := mul_ne_zero hC₁ (pow_ne_zero 2 hf)
      have hstep : C₁ * (a₀ * t + v₀) ^ 2 * ((C₂' - r * v₀ * V₀) / r - C₂) = 0 := by
        have h1 : C₁ * (a₀ * t + v₀) ^ 2 * ((C₂' - r * v₀ * V₀) / r) =
            C₁ / r ^ 3 * (r * (a₀ * t + v₀)) ^ 2 * (C₂' - r * v₀ * V₀) := by field_simp [hr]
        linarith
      have hzero := (mul_eq_zero.mp hstep).resolve_left hnz
      field_simp [hr] at hzero; linarith
    exact ⟨r, hr, ha₀'_eq, hv₀'_eq, hC₁'_eq, hC₂'_eq⟩
  · rintro ⟨r, hr, rfl, rfl, rfl, rfl⟩ t q v hD _
    exact firstNSL_galileanBoost_scaling_eq hr hD

/-- When `C₁' = C₁` is fixed (and `(a₀', v₀') ≠ (0, 0)`), boost invariance of `firstNSL` uniquely
determines `a₀' = a₀`, `v₀' = v₀`, and `C₂' = C₂ + v₀ * V₀`. -/
theorem firstNSL_galileanBoost_params_of_C₁_eq_iff {C₁ C₂ a₀ v₀ C₂' a₀' v₀' V₀ : ℝ}
    (hC₁ : C₁ ≠ 0) (ha₀ : a₀ ≠ 0) (ha₀v₀' : a₀' ≠ 0 ∨ v₀' ≠ 0) :
    (∀ t q v,
      firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0 →
      firstNSLDenom C₁ C₂' a₀' v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 →
      firstNSL C₁ C₂' a₀' v₀' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
        firstNSL C₁ C₂ a₀ v₀ t (q, v)) ↔
    (a₀' = a₀ ∧ v₀' = v₀ ∧ C₂' = C₂ + v₀ * V₀) := by
  rw [firstNSL_galileanBoost_params_iff hC₁ hC₁ ha₀ ha₀v₀']
  constructor
  · rintro ⟨r, hr, rfl, rfl, hC₁_eq, rfl⟩
    have hr3 : r ^ 3 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      have h1 : C₁ * r ^ 3 = C₁ := by
        calc _ = (C₁ / r ^ 3) * r ^ 3 := by rw [← hC₁_eq]
          _ = C₁ := div_mul_cancel₀ C₁ (pow_ne_zero 3 hr)
      linarith : C₁ * (r ^ 3 - 1) = 0)).resolve_left hC₁)
    have hr1 : r = 1 := (by decide : Odd 3).strictMono_pow.injective (by simpa using hr3)
    subst hr1; simp
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨1, one_ne_zero, by ring, by ring, by ring, by ring⟩

/-- When `a₀' = a₀` is fixed (`a₀ ≠ 0`), boost invariance of `firstNSL` uniquely determines
`v₀' = v₀`, `C₁' = C₁`, and `C₂' = C₂ + v₀ * V₀`. -/
theorem firstNSL_galileanBoost_params_of_a₀_eq_iff {C₁ C₂ a₀ v₀ C₁' C₂' v₀' V₀ : ℝ}
    (hC₁ : C₁ ≠ 0) (hC₁' : C₁' ≠ 0) (ha₀ : a₀ ≠ 0) :
    (∀ t q v,
      firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0 →
      firstNSLDenom C₁' C₂' a₀ v₀' t (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠ 0 →
      firstNSL C₁' C₂' a₀ v₀' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
        firstNSL C₁ C₂ a₀ v₀ t (q, v)) ↔
    (v₀' = v₀ ∧ C₁' = C₁ ∧ C₂' = C₂ + v₀ * V₀) := by
  rw [firstNSL_galileanBoost_params_iff hC₁ hC₁' ha₀ (Or.inl ha₀)]
  constructor
  · rintro ⟨r, _, ha₀_eq, rfl, rfl, rfl⟩
    have hr1 : r = 1 := mul_right_cancel₀ ha₀ (by simpa using ha₀_eq.symm)
    subst hr1; simp
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨1, one_ne_zero, by ring, by ring, by ring, by ring⟩

/-- **Scaling non-uniqueness witness.** Without fixing `C₁' = C₁` or `a₀' = a₀`, distinct
parameter tuples (`r = 2`) yield identical boosted values of `firstNSL` across their nonvanishing
domain (nonempty, e.g., at `(0, 0, 1)`). -/
theorem firstNSL_galileanBoost_params_nonunique :
    ∃ (C₁ C₂ a₀ v₀ C₁' C₂' a₀' v₀' V₀ : ℝ),
      C₁ ≠ 0 ∧ C₁' ≠ 0 ∧ a₀ ≠ 0 ∧ a₀' ≠ 0 ∧
      firstNSLDenom C₁ C₂ a₀ v₀ 0 0 1 ≠ 0 ∧
      (∀ t q v, firstNSLDenom C₁ C₂ a₀ v₀ t q v ≠ 0 →
        firstNSL C₁' C₂' a₀' v₀' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) =
          firstNSL C₁ C₂ a₀ v₀ t (q, v)) ∧
      a₀' ≠ a₀ ∧ v₀' ≠ v₀ ∧ C₁' ≠ C₁ ∧ C₂' ≠ C₂ + v₀ * V₀ := by
  refine ⟨8, 1, 1, 1, 1, 4, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, fun t q v hD ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp only [firstNSLDenom_apply, inertiaFactor_apply]; norm_num
  · have h := firstNSL_galileanBoost_scaling_eq (C₁ := (8 : ℝ)) (C₂ := 1) (a₀ := 1)
      (v₀ := 1) (V₀ := 1) (r := 2) (by norm_num) hD
    rwa [show (8 : ℝ) / 2 ^ 3 = 1 by norm_num, show (2 : ℝ) * (1 + 1 * 1) = 4 by norm_num,
      mul_one] at h

/-- Explicit evaluation of `secondNSL C₃` under a Galilean boost. -/
theorem secondNSL_galileanBoost_eq (C₃ V₀ t q v : ℝ) :
    secondNSL C₃ t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) = 1 / (C₃ * (v - V₀)) := by
  rw [secondNSL_apply, galileanBoostVel_apply]

/-- When `C₃ ≠ 0` and `V₀ ≠ 0`, `secondNSL` fails to be Galilean invariant for every nonzero
choice of the transformed constant `C₃' ≠ 0`. -/
theorem secondNSL_not_galileanInvariant {C₃ V₀ : ℝ} (hC₃ : C₃ ≠ 0) (hV₀ : V₀ ≠ 0) :
    ∀ C₃' : ℝ, C₃' ≠ 0 → ∃ t q v, v ≠ 0 ∧ v ≠ V₀ ∧
      secondNSL C₃' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) ≠
        secondNSL C₃ t (q, v) := by
  intro C₃' hC₃'
  by_cases h1 : secondNSL C₃' 0 (galileanBoostPos V₀ 0 0, galileanBoostVel V₀ (-V₀)) =
      secondNSL C₃ 0 (0, -V₀)
  · refine ⟨0, 0, 2 * V₀, mul_ne_zero two_ne_zero hV₀, fun h ↦ hV₀ (by linarith), fun h2 ↦ ?_⟩
    rw [secondNSL_galileanBoost_eq, secondNSL_apply] at h1 h2
    have hv1 : (-V₀ : ℝ) - V₀ ≠ 0 := by intro h; apply hV₀; linarith
    have hv2 : (2 * V₀ : ℝ) - V₀ ≠ 0 := by intro h; apply hV₀; linarith
    have hd1' : C₃' * (-V₀ - V₀) ≠ 0 := mul_ne_zero hC₃' hv1
    have hd1 : C₃ * (-V₀) ≠ 0 := mul_ne_zero hC₃ (neg_ne_zero.mpr hV₀)
    have hd2' : C₃' * (2 * V₀ - V₀) ≠ 0 := mul_ne_zero hC₃' hv2
    have hd2 : C₃ * (2 * V₀) ≠ 0 := mul_ne_zero hC₃ (mul_ne_zero two_ne_zero hV₀)
    rw [div_eq_div_iff hd1' hd1, one_mul, one_mul] at h1
    rw [div_eq_div_iff hd2' hd2, one_mul, one_mul] at h2
    exact mul_ne_zero (mul_ne_zero (by norm_num) hC₃) hV₀ (by linarith : 3 * C₃ * V₀ = 0)
  · exact ⟨0, 0, -V₀, neg_ne_zero.mpr hV₀, fun h ↦ hV₀ (by linarith), h1⟩

/-- Under the parameter relations `C₁' = C₁`, `a₀' = a₀`, `v₀' = v₀`, and `C₂' + v₀ * V₀ = C₂`,
the verbatim formula `writtenTransformedFirstNSL` reduces to the unboosted `firstNSL`. -/
theorem writtenTransformedFirstNSL_eq_firstNSL {C₁ C₂ a₀ v₀ C₁' C₂' a₀' v₀' V₀ : ℝ}
    (hC₁ : C₁' = C₁) (ha₀ : a₀' = a₀) (hv₀ : v₀' = v₀) (hC₂ : C₂' + v₀ * V₀ = C₂)
    (t : ℝ) (pv : ℝ × ℝ) :
    writtenTransformedFirstNSL C₁' C₂' a₀' v₀' V₀ t pv = firstNSL C₁ C₂ a₀ v₀ t pv := by
  subst hC₁ ha₀ hv₀; rw [writtenTransformedFirstNSL_apply, firstNSL_apply, firstNSLDenom_apply]
  congr 2; linear_combination hC₂

/-- **Erratum witness for the verbatim transformed Lagrangian in Section 6.** Exhibits parameters
satisfying `C₁' = C₁`, `a₀' = a₀`, `v₀' = v₀`, and `C₂' + v₀ * V₀ = C₂` with strictly positive
denominators on both sides, where `writtenTransformedFirstNSL` at boosted coordinates disagrees
with `firstNSL` at unboosted coordinates. -/
theorem writtenTransformedFirstNSL_erratum :
    ∃ (C₁ C₂ a₀ v₀ V₀ C₁' C₂' a₀' v₀' t q v : ℝ),
      C₁ ≠ 0 ∧ C₁' = C₁ ∧ a₀ ≠ 0 ∧ a₀' = a₀ ∧ v₀' = v₀ ∧ V₀ ≠ 0 ∧ C₂' + v₀ * V₀ = C₂ ∧
      0 < C₁' * inertiaFactor a₀' v₀' t ^ 2 *
        (inertiaFactor a₀' v₀' t * galileanBoostVel V₀ v -
          a₀' * galileanBoostPos V₀ t q + C₂' + v₀' * V₀) ∧
      0 < firstNSLDenom C₁ C₂ a₀ v₀ t q v ∧
      writtenTransformedFirstNSL C₁' C₂' a₀' v₀' V₀ t
          (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) ≠
        firstNSL C₁ C₂ a₀ v₀ t (q, v) := by
  refine ⟨1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1,
    one_ne_zero, rfl, one_ne_zero, rfl, rfl, one_ne_zero, by norm_num, ?_, ?_, ?_⟩
  · simp only [galileanBoostPos_apply, galileanBoostVel_apply, inertiaFactor_apply]; norm_num
  · simp only [firstNSLDenom_apply, inertiaFactor_apply]; norm_num
  · rw [writtenTransformedFirstNSL_eq_firstNSL (C₂ := 1) rfl rfl rfl (by norm_num)]
    simp only [firstNSL_apply, firstNSLDenom_apply, galileanBoostPos_apply,
      galileanBoostVel_apply, inertiaFactor_apply]; norm_num

/-! ### Galilean non-invariance of `generalizedForcing`, $F_1$, and $F_2$ -/

/-- If `generalizedForcing h₁ h₂ h₄ t` is invariant under a nonzero spatial shift `Δ ≠ 0` on all
points where both `q` and `q - Δ` lie in the nonvanishing domain `h₂ t * (·) + h₄ t ≠ 0`, then
`generalizedForcing h₁ h₂ h₄ t` vanishes identically on that domain. -/
theorem generalizedForcing_eq_zero_of_shift_invariant {h₁ h₂ h₄ : ℝ → ℝ} {t Δ : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hΔ : Δ ≠ 0)
    (hinv : ∀ q, h₂ t * q + h₄ t ≠ 0 → h₂ t * (q - Δ) + h₄ t ≠ 0 →
      generalizedForcing h₁ h₂ h₄ t (q - Δ) = generalizedForcing h₁ h₂ h₄ t q) :
    ∀ q, h₂ t * q + h₄ t ≠ 0 → generalizedForcing h₁ h₂ h₄ t q = 0 := by
  let a := h₂ t; let b := h₄ t; let d := a * Δ
  let W₁ := h₁ t * deriv h₂ t - deriv h₁ t * h₂ t
  let W₂ := h₁ t * deriv h₄ t - deriv h₁ t * h₄ t
  let α := W₁ / a; let β := W₂ - W₁ * b / a
  have ha : a ≠ 0 := h₂nz; have hd : d ≠ 0 := mul_ne_zero ha hΔ
  have hlin : ∀ q, W₁ * q + W₂ = α * (a * q + b) + β := fun q ↦ by
    dsimp only [α, β]; field_simp [ha]; ring
  have hmatch : ∀ u : ℝ, u ≠ 0 → u - d ≠ 0 →
      (α * (u - d) + β) * u ^ 2 = (α * u + β) * (u - d) ^ 2 := by
    intro u hu0 hud; let q := (u - b) / a
    have hq_den : h₂ t * q + h₄ t = u := by
      change a * q + b = u; dsimp only [q]; field_simp [ha]; ring
    have hqd_den : h₂ t * (q - Δ) + h₄ t = u - d := by
      change a * (q - Δ) + b = u - d; dsimp only [q, d]; field_simp [ha]; ring
    have hF := hinv q (hq_den ▸ hu0) (hqd_den ▸ hud)
    rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz (hqd_den ▸ hud),
      generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz (hq_den ▸ hu0), hq_den, hqd_den] at hF
    change (W₁ * (q - Δ) + W₂) / (u - d) ^ 2 = (W₁ * q + W₂) / u ^ 2 at hF
    rw [hlin (q - Δ), hlin q, show a * (q - Δ) + b = u - d from hqd_den, hq_den] at hF
    rwa [div_eq_div_iff (pow_ne_zero 2 hud) (pow_ne_zero 2 hu0)] at hF
  have hm1 := hmatch (-d) (neg_ne_zero.mpr hd) (by intro h; apply hd; linarith)
  have hp2 := hmatch (2 * d) (mul_ne_zero two_ne_zero hd) (by intro h; apply hd; linarith)
  have h1z : 2 * α * d - 3 * β = 0 := (mul_eq_zero.mp (by
    calc (2 * α * d - 3 * β) * d ^ 2
        = (α * (-d - d) + β) * (-d) ^ 2 - (α * -d + β) * (-d - d) ^ 2 := by ring
      _ = 0 := by rw [hm1]; ring)).resolve_right (pow_ne_zero 2 hd)
  have h2z : 2 * α * d + 3 * β = 0 := (mul_eq_zero.mp (by
    calc (2 * α * d + 3 * β) * d ^ 2
        = (α * (2 * d - d) + β) * (2 * d) ^ 2 - (α * (2 * d) + β) * (2 * d - d) ^ 2 := by ring
      _ = 0 := by rw [hp2]; ring)).resolve_right (pow_ne_zero 2 hd)
  have hβ : β = 0 := by linarith
  have hα : α = 0 := (mul_eq_zero.mp (by linarith : 4 * d * α = 0)).resolve_left
    (mul_ne_zero (by norm_num) hd)
  intro q hq; rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq]
  change (W₁ * q + W₂) / (a * q + b) ^ 2 = 0; rw [hlin q, hα, hβ]; ring

/-- Whenever `t ≠ 0`, `V₀ ≠ 0`, `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, and
`generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0` at some valid point `q₀`, `generalizedForcing` is not
invariant under the Galilean position boost `galileanBoostPos V₀ t`. -/
theorem generalizedForcing_not_galileanInvariant {h₁ h₂ h₄ : ℝ → ℝ} {t V₀ q₀ : ℝ}
    (ht : t ≠ 0) (hV₀ : V₀ ≠ 0)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0)
    (hq₀ : h₂ t * q₀ + h₄ t ≠ 0) (hF : generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0) :
    ∃ q, h₂ t * q + h₄ t ≠ 0 ∧ h₂ t * galileanBoostPos V₀ t q + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t (galileanBoostPos V₀ t q) ≠
        generalizedForcing h₁ h₂ h₄ t q := by
  by_contra hno; push Not at hno
  exact hF (generalizedForcing_eq_zero_of_shift_invariant hh₁ hh₂ hh₄ h₂nz (mul_ne_zero hV₀ ht)
    (fun q h1 h2 ↦ by simpa only [galileanBoostPos_apply] using hno q h1 h2) q₀ hq₀)

/-- Whenever `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, `h₂ t * q₀ + h₄ t ≠ 0`,
`h₂ t * galileanBoostPos V₀ t q₀ + h₄ t ≠ 0`, `C₃ ≠ 0`, `V₀ ≠ 0`, and
`generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0`, `modifiedSecondForce` fails to be invariant under a
Galilean boost at velocity `v = -V₀` or `v = 2 * V₀`. -/
theorem modifiedSecondForce_not_galileanInvariant {C₃ V₀ t q₀ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0)
    (hq₀ : h₂ t * q₀ + h₄ t ≠ 0) (hq₀' : h₂ t * galileanBoostPos V₀ t q₀ + h₄ t ≠ 0)
    (hC₃ : C₃ ≠ 0) (hV₀ : V₀ ≠ 0) (hF : generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0) :
    ∃ v, v ≠ 0 ∧ v ≠ V₀ ∧
      modifiedSecondForce C₃ h₁ h₂ h₄ t (galileanBoostPos V₀ t q₀) (galileanBoostVel V₀ v) ≠
        modifiedSecondForce C₃ h₁ h₂ h₄ t q₀ v := by
  by_cases h1 : modifiedSecondForce C₃ h₁ h₂ h₄ t (galileanBoostPos V₀ t q₀)
      (galileanBoostVel V₀ (-V₀)) = modifiedSecondForce C₃ h₁ h₂ h₄ t q₀ (-V₀)
  · refine ⟨2 * V₀, mul_ne_zero two_ne_zero hV₀, fun h ↦ hV₀ (by linarith), fun h2 ↦ ?_⟩
    simp only [modifiedSecondForce_apply, galileanBoostVel_apply,
      generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀,
      generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀'] at h1 h2
    rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀] at hF
    let A := (1 / 2) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q₀ +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q₀ + h₄ t) ^ 2) * C₃
    let A' := (1 / 2) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * galileanBoostPos V₀ t q₀ +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) /
        (h₂ t * galileanBoostPos V₀ t q₀ + h₄ t) ^ 2) * C₃
    have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hF) hC₃
    have hcontr : 63 * A * V₀ ^ 3 = 0 := by
      calc _ = 8 * (A * (2 * V₀) ^ 3 - A' * (2 * V₀ - V₀) ^ 3) +
              (A * (-V₀) ^ 3 - A' * (-V₀ - V₀) ^ 3) := by ring
        _ = 0 := by rw [h2, h1]; ring
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 3 hV₀) hcontr
  · exact ⟨-V₀, neg_ne_zero.mpr hV₀, fun h ↦ hV₀ (by linarith), h1⟩

/-- Whenever `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, `h₂ t * q₀ + h₄ t ≠ 0`,
`h₂ t * galileanBoostPos V₀ t q₀ + h₄ t ≠ 0`, `C₁ ≠ 0`, `v₀ * V₀ ≠ 0`,
`inertiaFactor a₀ v₀ t ≠ 0`, and `generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0`, `modifiedFirstForce`
with the unshifted constant `C₂` fails to be Galilean invariant. -/
theorem modifiedFirstForce_not_galileanInvariant_same_C₂ {C₁ C₂ a₀ v₀ V₀ t q₀ : ℝ}
    {h₁ h₂ h₄ : ℝ → ℝ} (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hq₀ : h₂ t * q₀ + h₄ t ≠ 0)
    (hq₀' : h₂ t * galileanBoostPos V₀ t q₀ + h₄ t ≠ 0)
    (hC₁ : C₁ ≠ 0) (hvV : v₀ * V₀ ≠ 0)
    (hf : inertiaFactor a₀ v₀ t ≠ 0) (hF : generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0) :
    ∃ v,
      (inertiaFactor a₀ v₀ t * v - a₀ * q₀ + C₂ ≠ 0) ∧
      (inertiaFactor a₀ v₀ t * galileanBoostVel V₀ v -
        a₀ * galileanBoostPos V₀ t q₀ + C₂ ≠ 0) ∧
      modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t
          (galileanBoostPos V₀ t q₀) (galileanBoostVel V₀ v) ≠
        modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q₀ v := by
  let f := inertiaFactor a₀ v₀ t; let δ := v₀ * V₀
  let v₁ := (-δ + a₀ * q₀ - C₂) / f; let v₂ := (2 * δ + a₀ * q₀ - C₂) / f
  have hshift : ∀ v, f * galileanBoostVel V₀ v - a₀ * galileanBoostPos V₀ t q₀ + C₂ =
      (f * v - a₀ * q₀ + C₂) - δ := fun v ↦ by
    rw [galileanBoostVel_apply, galileanBoostPos_apply]; dsimp only [f, δ]
    rw [inertiaFactor_apply]; ring
  have hlin1 : f * v₁ - a₀ * q₀ + C₂ = -δ := by dsimp only [v₁]; rw [mul_div_cancel₀ _ hf]; ring
  have hlin1' : f * galileanBoostVel V₀ v₁ - a₀ * galileanBoostPos V₀ t q₀ + C₂ = -2 * δ := by
    rw [hshift, hlin1]; ring
  have hlin2 : f * v₂ - a₀ * q₀ + C₂ = 2 * δ := by dsimp only [v₂]; rw [mul_div_cancel₀ _ hf]; ring
  have hlin2' : f * galileanBoostVel V₀ v₂ - a₀ * galileanBoostPos V₀ t q₀ + C₂ = δ := by
    rw [hshift, hlin2]; ring
  by_cases h1 : modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t
      (galileanBoostPos V₀ t q₀) (galileanBoostVel V₀ v₁) =
      modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q₀ v₁
  · refine ⟨v₂, by change f * v₂ - a₀ * q₀ + C₂ ≠ 0; rw [hlin2]; exact mul_ne_zero two_ne_zero hvV,
      by change f * galileanBoostVel V₀ v₂ - a₀ * galileanBoostPos V₀ t q₀ + C₂ ≠ 0
         rw [hlin2']; exact hvV, fun h2 ↦ ?_⟩
    simp only [modifiedFirstForce_apply,
      generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀,
      generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀'] at h1 h2
    rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hq₀] at hF
    change _ * (f * galileanBoostVel V₀ v₁ - a₀ * galileanBoostPos V₀ t q₀ + C₂) ^ 3 =
      _ * (f * v₁ - a₀ * q₀ + C₂) ^ 3 at h1
    change _ * (f * galileanBoostVel V₀ v₂ - a₀ * galileanBoostPos V₀ t q₀ + C₂) ^ 3 =
      _ * (f * v₂ - a₀ * q₀ + C₂) ^ 3 at h2
    rw [hlin1', hlin1] at h1; rw [hlin2', hlin2] at h2
    let A := (1 / 2) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q₀ +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q₀ + h₄ t) ^ 2) * C₁
    let A' := (1 / 2) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * galileanBoostPos V₀ t q₀ +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) /
        (h₂ t * galileanBoostPos V₀ t q₀ + h₄ t) ^ 2) * C₁
    have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hF) hC₁
    have hcontr : 63 * A * δ ^ 3 = 0 := by
      calc _ = 8 * (A * (2 * δ) ^ 3 - A' * δ ^ 3) + (A * (-δ) ^ 3 - A' * (-2 * δ) ^ 3) := by ring
        _ = 0 := by rw [h2, h1]; ring
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 3 hvV) hcontr
  · exact ⟨v₁, by change f * v₁ - a₀ * q₀ + C₂ ≠ 0; rw [hlin1]; exact neg_ne_zero.mpr hvV,
      by change f * galileanBoostVel V₀ v₁ - a₀ * galileanBoostPos V₀ t q₀ + C₂ ≠ 0
         rw [hlin1']; exact mul_ne_zero (by norm_num) hvV, h1⟩

/-- Even when `C₂` is shifted to `C₂ + v₀ * V₀`, if `t ≠ 0`, `V₀ ≠ 0`, `C₁ ≠ 0`,
`inertiaFactor a₀ v₀ t ≠ 0`, `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, and
`generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0` at a valid point `q₀`, then `modifiedFirstForce` still fails
to be Galilean invariant. -/
theorem modifiedFirstForce_not_galileanInvariant_transformed_C₂
    {C₁ C₂ a₀ v₀ V₀ t q₀ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ}
    (ht : t ≠ 0) (hV₀ : V₀ ≠ 0) (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0)
    (hq₀ : h₂ t * q₀ + h₄ t ≠ 0) (hF : generalizedForcing h₁ h₂ h₄ t q₀ ≠ 0) :
    ∃ q v,
      h₂ t * q + h₄ t ≠ 0 ∧ h₂ t * galileanBoostPos V₀ t q + h₄ t ≠ 0 ∧
      (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ ≠ 0) ∧
      modifiedFirstForce C₁ (C₂ + v₀ * V₀) a₀ v₀ h₁ h₂ h₄ t
          (galileanBoostPos V₀ t q) (galileanBoostVel V₀ v) ≠
        modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q v := by
  obtain ⟨q, hq, hq', hFne⟩ :=
    generalizedForcing_not_galileanInvariant ht hV₀ hh₁ hh₂ hh₄ h₂nz hq₀ hF
  let v : ℝ := (1 + a₀ * q - C₂) / inertiaFactor a₀ v₀ t
  have hlin : inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ = 1 := by
    dsimp only [v]; rw [mul_div_cancel₀ _ hf]; ring
  have hlin' : inertiaFactor a₀ v₀ t * galileanBoostVel V₀ v -
      a₀ * galileanBoostPos V₀ t q + (C₂ + v₀ * V₀) = 1 := by
    rw [galileanBoostVel_apply, galileanBoostPos_apply]
    have hshift : inertiaFactor a₀ v₀ t * (v - V₀) - a₀ * (q - V₀ * t) + (C₂ + v₀ * V₀) =
        inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ := by rw [inertiaFactor_apply]; ring
    rw [hshift, hlin]
  refine ⟨q, v, hq, hq', by rw [hlin]; exact one_ne_zero, ?_⟩
  simp only [modifiedFirstForce_apply, hlin, hlin']
  intro heq
  apply hFne
  have hcoeff : (1 / 2 : ℝ) * C₁ ≠ 0 := mul_ne_zero (by norm_num) hC₁
  exact mul_left_cancel₀ hcoeff (by linarith :
    (1 / 2 : ℝ) * C₁ * generalizedForcing h₁ h₂ h₄ t (galileanBoostPos V₀ t q) =
      (1 / 2 : ℝ) * C₁ * generalizedForcing h₁ h₂ h₄ t q)

/-! ### Integrated non-vacuity witness -/

/-- **Integrated non-vacuity witness.** With $C_1 = 1$, $C_2 = 5$, $C_3 = 1$, $a_0 = 1$, $v_0 = 1$,
$V_0 = 1$, $h_1(t) = t + 1$, $h_2(t) = 1$, $h_4(t) = 0$, and $x(t) = 2t + 1$ on $[0, 2]$, all
functions are smooth, all denominators remain nonzero on $[0, 2]$, stationary action for
`standardInertiaLagrangian` and `firstNSL` (with $C'_2 = C_2 + v_0 V_0$) is preserved under the
Galilean boost, while pointwise invariance fails for `standardInertiaLagrangian`, `secondNSL` (for
all $C'_3 \neq 0$), `modifiedFirstForce` (with both $C_2$ and $C_2 + v_0 V_0$), and
`modifiedSecondForce`. -/
theorem exists_galilean_invariance_and_breaking_witness :
    ∃ (C₁ C₂ C₃ a₀ v₀ V₀ : ℝ) (h₁ h₂ h₄ x : ℝ → ℝ),
      C₁ ≠ 0 ∧ C₃ ≠ 0 ∧ a₀ ≠ 0 ∧ V₀ ≠ 0 ∧ v₀ * V₀ ≠ 0 ∧
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t ∈ uIcc (0 : ℝ) 2,
        inertiaFactor a₀ v₀ t ≠ 0 ∧
        firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧
        firstNSLDenom C₁ (C₂ + v₀ * V₀) a₀ v₀ t (galileanBoostTrajectory V₀ x t)
          (deriv (galileanBoostTrajectory V₀ x) t) ≠ 0 ∧
        C₃ * deriv x t ≠ 0 ∧
        C₃ * deriv (galileanBoostTrajectory V₀ x) t ≠ 0 ∧
        h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
        h₂ t * galileanBoostPos V₀ t (x t) + h₄ t ≠ 0) ∧
      TauCeti.IsActionStationary ∞ standardInertiaLagrangian x 0 2 ∧
      TauCeti.IsActionStationary ∞ standardInertiaLagrangian
        (galileanBoostTrajectory V₀ x) 0 2 ∧
      TauCeti.IsActionStationary ∞ (firstNSL C₁ C₂ a₀ v₀) x 0 2 ∧
      TauCeti.IsActionStationary ∞ (firstNSL C₁ (C₂ + v₀ * V₀) a₀ v₀)
        (galileanBoostTrajectory V₀ x) 0 2 ∧
      standardInertiaLagrangian 1 (galileanBoostPos V₀ 1 (x 1),
          galileanBoostVel V₀ (deriv x 1)) ≠
        standardInertiaLagrangian 1 (x 1, deriv x 1) ∧
      secondNSL C₃ 1 (galileanBoostPos V₀ 1 (x 1), galileanBoostVel V₀ (deriv x 1)) ≠
        secondNSL C₃ 1 (x 1, deriv x 1) ∧
      (∀ C₃' : ℝ, C₃' ≠ 0 → ∃ t q v, v ≠ 0 ∧ v ≠ V₀ ∧
        secondNSL C₃' t (galileanBoostPos V₀ t q, galileanBoostVel V₀ v) ≠
          secondNSL C₃ t (q, v)) ∧
      modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ 1 (galileanBoostPos V₀ 1 (x 1))
          (galileanBoostVel V₀ (deriv x 1)) ≠
        modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ 1 (x 1) (deriv x 1) ∧
      modifiedFirstForce C₁ (C₂ + v₀ * V₀) a₀ v₀ h₁ h₂ h₄ 1 (galileanBoostPos V₀ 1 (x 1))
          (galileanBoostVel V₀ (deriv x 1)) ≠
        modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ 1 (x 1) (deriv x 1) ∧
      modifiedSecondForce C₃ h₁ h₂ h₄ 1 (galileanBoostPos V₀ 1 (x 1))
          (galileanBoostVel V₀ (deriv x 1)) ≠
        modifiedSecondForce C₃ h₁ h₂ h₄ 1 (x 1) (deriv x 1) := by
  let h₁ : ℝ → ℝ := fun t ↦ t + 1
  let h₂ : ℝ → ℝ := fun _ ↦ 1
  let h₄ : ℝ → ℝ := fun _ ↦ 0
  let x : ℝ → ℝ := fun t ↦ 2 * t + 1
  have hh₁ : ContDiff ℝ ⊤ h₁ := by dsimp [h₁]; fun_prop
  have hh₂ : ContDiff ℝ ⊤ h₂ := by dsimp [h₂]; fun_prop
  have hh₄ : ContDiff ℝ ⊤ h₄ := by dsimp [h₄]; fun_prop
  have hx : ContDiff ℝ ⊤ x := by dsimp [x]; fun_prop
  have hx_inf : ∀ t, ContDiffAt ℝ ∞ x t := fun _ ↦ hx.contDiffAt.of_le (by simp)
  have hx_deriv : ∀ t, deriv x t = 2 := fun t ↦
    ((((hasDerivAt_id' t).const_mul 2).add_const 1).congr_deriv (by ring) :
      HasDerivAt x 2 t).deriv
  have hx_dderiv : ∀ t, deriv (deriv x) t = 0 := fun t ↦ by
    rw [show deriv x = fun _ ↦ (2 : ℝ) from funext hx_deriv, deriv_const]
  have hx'_deriv : ∀ t, deriv (galileanBoostTrajectory 1 x) t = 1 := fun t ↦ by
    rw [deriv_galileanBoostTrajectory (hx.differentiable (by simp) t), galileanBoostVel_apply,
      hx_deriv t]; norm_num
  have hlin_nz : ∀ t, inertiaFactor 1 1 t * deriv x t - 1 * x t + 5 ≠ 0 := fun t ↦ by
    rw [inertiaFactor_apply, hx_deriv]; dsimp [x]; linarith
  have hdom : ∀ t ∈ uIcc (0 : ℝ) 2,
      inertiaFactor 1 1 t ≠ 0 ∧ firstNSLDenom 1 5 1 1 t (x t) (deriv x t) ≠ 0 ∧
      firstNSLDenom 1 (5 + 1 * 1) 1 1 t (galileanBoostTrajectory 1 x t)
        (deriv (galileanBoostTrajectory 1 x) t) ≠ 0 ∧
      (1 : ℝ) * deriv x t ≠ 0 ∧ (1 : ℝ) * deriv (galileanBoostTrajectory 1 x) t ≠ 0 ∧
      h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧ h₂ t * galileanBoostPos 1 t (x t) + h₄ t ≠ 0 := by
    intro t ht; rw [uIcc_of_le (by norm_num)] at ht
    have hf : inertiaFactor 1 1 t ≠ 0 := by rw [inertiaFactor_apply]; linarith [ht.1]
    have hden : firstNSLDenom 1 5 1 1 t (x t) (deriv x t) ≠ 0 := by
      rw [firstNSLDenom_apply]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 hf)) (hlin_nz t)
    have hden' : firstNSLDenom 1 (5 + 1 * 1) 1 1 t (galileanBoostTrajectory 1 x t)
        (deriv (galileanBoostTrajectory 1 x) t) ≠ 0 := by
      rw [galileanBoostTrajectory_apply,
        deriv_galileanBoostTrajectory (hx.differentiable (by simp) t),
        firstNSLDenom_galileanBoost_eq]
      exact hden
    refine ⟨hf, hden, hden', by rw [hx_deriv]; norm_num, by rw [hx'_deriv]; norm_num,
      one_ne_zero, by dsimp [h₂, h₄, x]; linarith [ht.1],
      by rw [galileanBoostPos_apply]; dsimp [h₂, h₄, x]; linarith [ht.1]⟩
  have hdx_const : ∀ t, DifferentiableAt ℝ (deriv x) t := fun _ ↦ by
    rw [show deriv x = fun _ ↦ (2 : ℝ) from funext hx_deriv]; exact differentiableAt_const 2
  have hstat_std : TauCeti.IsActionStationary ∞ standardInertiaLagrangian x 0 2 :=
    (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
      (fun t _ ↦ hx_inf t) (fun _ _ ↦ contDiffAt_standardInertiaLagrangian _ _ _)).mpr
      fun t _ ↦ by rw [eulerLagrange_standardInertiaLagrangian (hdx_const t), hx_dderiv t]
  have hstat_first : TauCeti.IsActionStationary ∞ (firstNSL 1 5 1 1) x 0 2 :=
    (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
      (fun t _ ↦ hx_inf t) fun t ht ↦ contDiffAt_firstNSL one_ne_zero (hdom t ht).1
        (hlin_nz t)).mpr fun t ht ↦ by
      rw [eulerLagrange_firstNSL (hx.differentiable (by simp) t) (hdx_const t) one_ne_zero
        (hdom t (uIoo_subset_uIcc_self ht)).1 (hlin_nz t), hx_dderiv t]; ring
  have hF_eq : ∀ q : ℝ, q ≠ 0 → generalizedForcing h₁ h₂ h₄ 1 q = -1 / q := fun q hq ↦ by
    rw [generalizedForcing_eq (hh₁.contDiffAt.differentiableAt (by simp))
      (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
      one_ne_zero (by dsimp [h₂, h₄]; simpa using hq),
      show deriv h₁ 1 = 1 by dsimp only [h₁]; simp,
      show deriv h₂ 1 = 0 by exact deriv_const 1 1, show deriv h₄ 1 = 0 by exact deriv_const 1 0]
    dsimp [h₁, h₂, h₄]; field_simp [hq]; ring
  have hF3 : generalizedForcing h₁ h₂ h₄ 1 (x 1) = -1 / 3 := by
    rw [hF_eq (x 1) (by dsimp [x]; norm_num)]; dsimp [x]; norm_num
  have hF2 : generalizedForcing h₁ h₂ h₄ 1 (galileanBoostPos 1 1 (x 1)) = -1 / 2 := by
    rw [hF_eq _ (by rw [galileanBoostPos_apply]; dsimp [x]; norm_num), galileanBoostPos_apply]
    dsimp [x]; norm_num
  refine ⟨1, 5, 1, 1, 1, 1, h₁, h₂, h₄, x, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    by norm_num, hh₁, hh₂, hh₄, hx, hdom, hstat_std,
    (isActionStationary_standardInertiaLagrangian_galileanBoost_iff (by simp) le_rfl
      (fun t _ ↦ hx_inf t)).mpr hstat_std, hstat_first,
    (isActionStationary_firstNSL_galileanBoost_iff (by simp) le_rfl one_ne_zero
      fun t ht ↦ ⟨hx_inf t, (hdom t ht).1, hlin_nz t⟩).mpr hstat_first,
    ?_, ?_, secondNSL_not_galileanInvariant one_ne_zero one_ne_zero, ?_, ?_, ?_⟩
  · simp only [standardInertiaLagrangian_apply, galileanBoostVel_apply, hx_deriv]; norm_num
  · simp only [secondNSL_apply, galileanBoostVel_apply, hx_deriv]; norm_num
  · rw [modifiedFirstForce_apply, modifiedFirstForce_apply, hF2, hF3]
    simp only [galileanBoostPos_apply, galileanBoostVel_apply, inertiaFactor_apply, hx_deriv, x]
    norm_num
  · rw [modifiedFirstForce_apply, modifiedFirstForce_apply, hF2, hF3]
    simp only [galileanBoostPos_apply, galileanBoostVel_apply, inertiaFactor_apply, hx_deriv, x]
    norm_num
  · rw [modifiedSecondForce_apply, modifiedSecondForce_apply, hF2, hF3]
    simp only [galileanBoostVel_apply, hx_deriv]; norm_num

end Papers.arxiv_2202_02447
