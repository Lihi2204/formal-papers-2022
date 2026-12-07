module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521v1,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2201_04521.ParetoFront

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Phase-$G$ Characteristics & Example 1

Formalizes the Pontryagin / method-of-characteristics three-stage structure, strong-convexity
optimality, almost-everywhere uniqueness, and analytical Example 1 instantiations (including global
Phase-$G$ optimality and $\mathcal{J}_3$-constrained Pareto efficiency on the speed-limit-saturated
arc) from Section 5 (`examples.tex:13–33`) of Mallory E. Gaspard and Alexander Vladimirsky,
*"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521v1`, CC BY 4.0), building on
the constituent-cost and Pareto-front infrastructure in `Papers.arxiv_2201_04521.ParetoFront`.

## Main declarations

* `Papers.arxiv_2201_04521.phaseGOptAccel`, `unique_minimizer_phaseGHamiltonian_nonneg`,
  `phaseGHamiltonian_strong_convexity_controlSet`: unique pointwise Hamiltonian minimizer via
  `Dynamics.quadControlObjective` and `Dynamics.quadControlMinimizer` on $[-\alpha, \beta]$.
* `Papers.arxiv_2201_04521.characteristicAccel`, `characteristic_costate_ode_solution`,
  `characteristicAccel_three_stages_of_pos`, `characteristicAccel_three_stages`,
  `hjb_characteristic_control_three_stages`: characteristic costate evolution ($\dot{p}_d = 0$,
  $\dot{p}_v = p_d \ge 0$) and decomposition of optimal Phase-$G$ controls into at most three
  stages ((1) $a = \beta$, (2) linearly decreasing acceleration to $0$, and (3) coasting $a = 0$).
* `Papers.arxiv_2201_04521.characteristicControl`, `phaseGCost_sub_characteristicControl_ge`,
  `phaseGCost_le_of_characteristicControl_fixed_horizon`,
  `ae_eq_characteristicControl_of_phaseGCost_eq`, `isEfficient_fuelComfort_characteristicControl`:
  global optimality, $L^2$ almost-everywhere uniqueness, and $\mathcal{J}_3$-constrained Pareto
  efficiency over all measurable controls in `controlSet S`.
* `Papers.arxiv_2201_04521.example1Signal`, `example1Start`, `example1ControlA`,
  `example1HorizonA`, `example1ControlA_admissible_and_costs`,
  `isEfficient_example1CharacteristicB`: analytical Example 1 instantiations from
  $(d_0, v_0) = (80, 0)$ under $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$.

## Source correspondence

* `examples.tex` lines 13–33 (Section 5, Example 1 and Figure 2):
  `phaseGOptAccel`, `characteristicAccel`, `characteristicAccel_three_stages`,
  `hjb_characteristic_control_three_stages`, `characteristicControl`,
  `phaseGCost_le_of_characteristicControl_fixed_horizon`,
  `ae_eq_characteristicControl_of_phaseGCost_eq`, `isEfficient_fuelComfort_characteristicControl`,
  `example1ControlA_admissible_and_costs`, `isEfficient_example1CharacteristicB`.

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Pointwise Hamiltonian Minimization and 3-Stage Characteristics (`examples.tex:16–18`) -/

section Characteristics

/-- Canonical Phase-$G$ optimal acceleration $a^*(p_v) = \mathrm{proj}_{[0, \beta]}(-(c_1 + p_v) /
(2 c_2))$ expressed via `Dynamics.quadControlMinimizer`. -/
def phaseGOptAccel (S : TrafficSignal) (pv : ℝ) : ℝ :=
  Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv))

lemma phaseGOptAccel_def (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv = Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv)) := by
  have _ := S; rw [phaseGOptAccel]
@[simp, grind =] lemma phaseGOptAccel_apply (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv = Dynamics.quadControlMinimizer S.beta_pos.le S.c2 (-(S.c1 + pv)) := by
  rw [phaseGOptAccel]

theorem phaseGOptAccel_mem_Icc (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv ∈ Set.Icc 0 S.beta := by
  rw [phaseGOptAccel_apply]
  exact Dynamics.quadControlMinimizer_mem_Icc S.beta_pos.le S.c2 (-(S.c1 + pv))

theorem phaseGOptAccel_mem_controlSet (S : TrafficSignal) (pv : ℝ) :
    phaseGOptAccel S pv ∈ controlSet S := by
  have h := phaseGOptAccel_mem_Icc S pv
  exact mem_controlSet_iff.mpr ⟨(neg_nonpos.mpr S.alpha_pos.le).trans h.1, h.2⟩

/-- On $[0, \beta]$, the Phase-$G$ Pontryagin Hamiltonian coincides with
`Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u`. -/
theorem pontryaginHamiltonian_nonneg_eq_quadControlObjective (S : TrafficSignal) (s : ℝ)
    (x p : StateVec) {u : ℝ} (hu : 0 ≤ u) :
    Dynamics.pontryaginHamiltonian (fun _ y w ↦ dynField y w)
        (fun _ y w ↦ runningCost S y w) s x p u =
      Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u := by
  have hp_inner : ⟪p, dynField x u⟫_ℝ = -dCoord p * vCoord x + vCoord p * u := by
    rw [dynField_apply, ← stateVec_eta p, inner_stateVec, dCoord_stateVec, vCoord_stateVec]; ring
  rw [Dynamics.pontryaginHamiltonian_apply, Dynamics.quadControlObjective_apply,
    runningCost_apply S, max_eq_left hu, hp_inner]
  ring

/-- **Unique Pointwise Hamiltonian Minimizer on $[0, \beta]$**: when $c_2 > 0$, `a ∈ [0, β]`
minimizes $u \mapsto K(\mathbf{x}, u) + \langle \mathbf{p}, \boldsymbol{f}(\mathbf{x}, u)\rangle$
over $[0, \beta]$ if and only if `a = phaseGOptAccel S (vCoord p)`. -/
theorem unique_minimizer_phaseGHamiltonian_nonneg {S : TrafficSignal} (hc2 : 0 < S.c2)
    (x p : StateVec) {a : ℝ} (ha : a ∈ Set.Icc 0 S.beta) :
    IsMinOn (fun u ↦ runningCost S x u + ⟪p, dynField x u⟫_ℝ) (Set.Icc 0 S.beta) a ↔
      a = phaseGOptAccel S (vCoord p) := by
  have hcongr : ∀ u ∈ Set.Icc 0 S.beta, runningCost S x u + ⟪p, dynField x u⟫_ℝ =
      Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p)) (S.c3 - dCoord p * vCoord x) u :=
    fun u hu ↦ pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p hu.1
  have hiff : IsMinOn (fun u ↦ runningCost S x u + ⟪p, dynField x u⟫_ℝ) (Set.Icc 0 S.beta) a ↔
      IsMinOn (Dynamics.quadControlObjective S.c2 (-(S.c1 + vCoord p))
        (S.c3 - dCoord p * vCoord x)) (Set.Icc 0 S.beta) a := by
    rw [isMinOn_iff, isMinOn_iff]
    exact ⟨fun h u hu ↦ by rw [← hcongr a ha, ← hcongr u hu]; exact h u hu,
      fun h u hu ↦ by rw [hcongr a ha, hcongr u hu]; exact h u hu⟩
  rw [hiff, Dynamics.isMinOn_quadControlObjective_iff S.beta_pos.le hc2 ha, phaseGOptAccel_apply]

/-- **Strong-Convexity Variational Gap over the Full Control Set $[-\alpha, \beta]$**: whenever
$c_2 > 0$ and $p_v \le 0$, `phaseGOptAccel S (vCoord p)` satisfies the $c_2$-strongly convex
Pontryagin optimality inequality against *every* signed control $u \in [-\alpha, \beta]$, including
braking controls $u < 0$. -/
theorem phaseGHamiltonian_strong_convexity_controlSet {S : TrafficSignal} (hc2 : 0 < S.c2)
    (x p : StateVec) (hpv : vCoord p ≤ 0) {u : ℝ} (hu : u ∈ controlSet S) :
    runningCost S x (phaseGOptAccel S (vCoord p)) + ⟪p, dynField x (phaseGOptAccel S (vCoord p))⟫_ℝ
        + S.c2 * (u - phaseGOptAccel S (vCoord p)) ^ 2 ≤
      runningCost S x u + ⟪p, dynField x u⟫_ℝ := by
  let aStar := phaseGOptAccel S (vCoord p)
  have haStar_Icc : aStar ∈ Set.Icc 0 S.beta := phaseGOptAccel_mem_Icc S (vCoord p)
  have hp_inner : ∀ w, ⟪p, dynField x w⟫_ℝ = -dCoord p * vCoord x + vCoord p * w := fun w ↦ by
    rw [dynField_apply, ← stateVec_eta p, inner_stateVec, dCoord_stateVec, vCoord_stateVec]; ring
  rcases le_or_gt 0 u with hu_nn | hu_neg
  · have hu_Icc : u ∈ Set.Icc 0 S.beta := ⟨hu_nn, (mem_controlSet_iff.mp hu).2⟩
    have hgap := Dynamics.quadControlObjective_minimizer_add_sq_le S.beta_pos.le hc2 hu_Icc
      (a := -(S.c1 + vCoord p)) (c := S.c3 - dCoord p * vCoord x)
    have h1 := pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p haStar_Icc.1
    have h2 := pontryaginHamiltonian_nonneg_eq_quadControlObjective S 0 x p hu_nn
    simp only [Dynamics.pontryaginHamiltonian_apply, Dynamics.quadControlObjective_apply]
      at hgap h1 h2
    dsimp [aStar] at h1; rw [phaseGOptAccel_apply] at h1 ⊢; linarith
  · have hexpand : (runningCost S x u + ⟪p, dynField x u⟫_ℝ) -
        (runningCost S x aStar + ⟪p, dynField x aStar⟫_ℝ + S.c2 * (u - aStar) ^ 2) =
        u * (vCoord p + 2 * S.c2 * aStar) - aStar * (S.c1 + 2 * S.c2 * aStar + vCoord p) := by
      rw [runningCost_apply, runningCost_apply, max_eq_right hu_neg.le, max_eq_left haStar_Icc.1,
        hp_inner u, hp_inner aStar]; ring
    change runningCost S x aStar + ⟪p, dynField x aStar⟫_ℝ + S.c2 * (u - aStar) ^ 2 ≤
      runningCost S x u + ⟪p, dynField x u⟫_ℝ
    rcases le_or_gt 0 (S.c1 + vCoord p) with hsum | hsum
    · have ha0 : aStar = 0 := by
        dsimp [aStar]; rw [phaseGOptAccel_apply]
        exact Dynamics.quadControlMinimizer_eq_left_of_le S.beta_pos.le hc2 (by linarith)
      rw [ha0] at hexpand ⊢; linarith [mul_nonneg_of_nonpos_of_nonpos hu_neg.le hpv]
    · have ha_ub : aStar ≤ -(S.c1 + vCoord p) / (2 * S.c2) := by
        dsimp [aStar]
        rw [phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply, Set.coe_projIcc]
        exact max_le (div_nonneg (by linarith) (by linarith)) (min_le_right _ _)
      have h2c2 : 2 * S.c2 * aStar ≤ -(S.c1 + vCoord p) := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * S.c2)).mp ha_ub; linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos hu_neg.le
        (by linarith [S.c1_nonneg] : vCoord p + 2 * S.c2 * aStar ≤ 0),
        mul_nonneg_of_nonpos_of_nonpos (by linarith [haStar_Icc.1] : -aStar ≤ 0)
        (by linarith : S.c1 + 2 * S.c2 * aStar + vCoord p ≤ 0)]

/-- Characteristic acceleration profile $\max(0, \min(\beta, a_0 - m (s - t_0)))$ generated by
projecting an affine decreasing switching function onto $[0, \beta]$ (`examples.tex:16–17`). -/
def characteristicAccel (beta a₀ m t₀ s : ℝ) : ℝ :=
  max 0 (min beta (a₀ - m * (s - t₀)))

lemma characteristicAccel_def (beta a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s = max 0 (min beta (a₀ - m * (s - t₀))) := by
  rw [characteristicAccel]
@[simp, grind =] lemma characteristicAccel_apply (beta a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s = max 0 (min beta (a₀ - m * (s - t₀))) := by
  rw [characteristicAccel]

theorem continuous_characteristicAccel (beta a₀ m t₀ : ℝ) :
    Continuous (characteristicAccel beta a₀ m t₀) := by
  rw [show characteristicAccel beta a₀ m t₀ =
      fun s ↦ max 0 (min beta (a₀ - m * (s - t₀))) from funext (characteristicAccel_def _ _ _ _)]
  fun_prop

theorem measurable_characteristicAccel (beta a₀ m t₀ : ℝ) :
    Measurable (characteristicAccel beta a₀ m t₀) :=
  (continuous_characteristicAccel beta a₀ m t₀).measurable

theorem characteristicAccel_mem_Icc {beta : ℝ} (hbeta : 0 ≤ beta) (a₀ m t₀ s : ℝ) :
    characteristicAccel beta a₀ m t₀ s ∈ Set.Icc 0 beta := by
  rw [characteristicAccel_apply]; exact ⟨le_max_left _ _, max_le hbeta (min_le_left _ _)⟩

theorem antitone_characteristicAccel (beta a₀ : ℝ) {m : ℝ} (hm : 0 ≤ m) (t₀ : ℝ) :
    Antitone (characteristicAccel beta a₀ m t₀) := fun s₁ s₂ hs ↦ by
  simp only [characteristicAccel_apply]
  exact max_le_max_left 0 (min_le_min_left beta
    (by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hs t₀) hm]))

/-- Evaluating `phaseGOptAccel` along an affine velocity costate $p_v(s) = p_{v,0} + p_d (s - t_0)$
yields `characteristicAccel`. -/
theorem phaseGOptAccel_affine_eq_characteristicAccel {S : TrafficSignal} (hc2 : 0 < S.c2)
    (pv₀ pd t₀ s : ℝ) :
    phaseGOptAccel S (pv₀ + pd * (s - t₀)) =
      characteristicAccel S.beta (-(S.c1 + pv₀) / (2 * S.c2)) (pd / (2 * S.c2)) t₀ s := by
  rw [phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply, Set.coe_projIcc,
    characteristicAccel_apply]
  congr 2; field_simp [hc2.ne']; ring

/-- **Phase-$G$ Characteristic Costate Evolution (`eqn:hjb_stationary`, `examples.tex:16`)**:
along any continuous costate curve `p : ℝ → StateVec` satisfying the stationary HJB / Pontryagin
adjoint ODE $\dot{p}_d = 0$ and $\dot{p}_v = p_d$ on $(t_0, T)$, $p_d$ is constant and $p_v$ grows
affinely with slope $p_d(t_0)$. -/
theorem characteristic_costate_ode_solution {t₀ T : ℝ} {p : ℝ → StateVec}
    (hp_cont : ContinuousOn p (Set.Icc t₀ T))
    (hpd_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ dCoord (p u)) 0 s)
    (hpv_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ vCoord (p u)) (dCoord (p s)) s) :
    ∀ s ∈ Set.Icc t₀ T,
      dCoord (p s) = dCoord (p t₀) ∧
      vCoord (p s) = vCoord (p t₀) + dCoord (p t₀) * (s - t₀) := by
  have hpd_const : ∀ s ∈ Set.Icc t₀ T, dCoord (p s) = dCoord (p t₀) := fun s hs ↦ by
    have hc := (continuous_dCoord.comp_continuousOn hp_cont).mono (Set.Icc_subset_Icc_right hs.2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc
      (fun u hu ↦ hpd_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_zero, Function.comp_apply] at hint; linarith
  intro s hs; refine ⟨hpd_const s hs, ?_⟩
  have hc := (continuous_vCoord.comp_continuousOn hp_cont).mono (Set.Icc_subset_Icc_right hs.2)
  have hd : ∀ u ∈ Set.Ioo t₀ s, HasDerivAt (fun w ↦ vCoord (p w)) (dCoord (p t₀)) u := fun u hu ↦ by
    have h1 := hpv_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩
    rwa [hpd_const u ⟨hu.1.le, hu.2.le.trans hs.2⟩] at h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc hd
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply] at hint
  linarith [mul_comm (s - t₀) (dCoord (p t₀))]

/-- **Global Three-Stage Switching Formula for `0 < m` (`examples.tex:16–17`)**: when $\beta > 0$
and $m > 0$, the exact switching instants $t_1 = t_0 + (a_0 - \beta)/m < t_2 = t_0 + a_0/m$
partition $\mathbb{R}$ into Stage (1) $a = \beta$ on $(-\infty, t_1]$, Stage (2) linearly
decreasing acceleration $m (t_2 - s)$ on $[t_1, t_2]$, and Stage (3) coasting $a = 0$ on
$[t_2, \infty)$. -/
theorem characteristicAccel_three_stages_of_pos {beta : ℝ} (hbeta : 0 < beta) (a₀ : ℝ)
    {m : ℝ} (hm : 0 < m) (t₀ : ℝ) :
    let t₁ := t₀ + (a₀ - beta) / m
    let t₂ := t₀ + a₀ / m
    t₁ < t₂ ∧
      (∀ s ≤ t₁, characteristicAccel beta a₀ m t₀ s = beta) ∧
      (∀ s ∈ Set.Icc t₁ t₂,
        characteristicAccel beta a₀ m t₀ s = a₀ - m * (s - t₀) ∧
          a₀ - m * (s - t₀) = m * (t₂ - s)) ∧
      (∀ s, t₂ ≤ s → characteristicAccel beta a₀ m t₀ s = 0) := by
  intro t₁ t₂
  have ht₁₂ : t₁ < t₂ := by
    dsimp [t₁, t₂]; linarith [(div_lt_div_iff_of_pos_right hm).mpr (by linarith : a₀ - beta < a₀)]
  refine ⟨ht₁₂, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [characteristicAccel_apply]
    have hst : s - t₀ ≤ (a₀ - beta) / m := by dsimp [t₁] at hs; linarith
    have hm_le := (le_div_iff₀ hm).mp hst
    rw [min_eq_left (by linarith), max_eq_right hbeta.le]
  · have hlo : (a₀ - beta) / m ≤ s - t₀ := by dsimp [t₁] at hs; linarith [hs.1]
    have hhi : s - t₀ ≤ a₀ / m := by dsimp [t₂] at hs; linarith [hs.2]
    have hm_lo := (div_le_iff₀ hm).mp hlo
    have hm_hi := (le_div_iff₀ hm).mp hhi
    refine ⟨?_, by dsimp [t₂]; field_simp [hm.ne']; ring⟩
    rw [characteristicAccel_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [characteristicAccel_apply]
    have hhi : a₀ / m ≤ s - t₀ := by dsimp [t₂] at hs; linarith
    have hm_hi := (div_le_iff₀ hm).mp hhi
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- **Clamped Three-Stage Partition of `[t₀, T]` (`examples.tex:16–17`)**: for any $\beta > 0$,
$m \ge 0$, and $t_0 \le T$, there exist clamped switching instants $t_0 \le \tau_1 \le \tau_2 \le T$
such that every active stage holds on its entire closed subinterval:
(1) $t_0 < \tau_1 \implies a \equiv \beta$ on $[t_0, \tau_1]$,
(2) $\tau_1 < \tau_2 \implies a(s) = a_0 - m(s - t_0)$ on $[\tau_1, \tau_2]$, and
(3) $\tau_2 < T \implies a \equiv 0$ on $[\tau_2, T]$ (including at $\tau_2$). -/
theorem characteristicAccel_three_stages {beta : ℝ} (hbeta : 0 < beta) (a₀ : ℝ) {m : ℝ}
    (hm : 0 ≤ m) {t₀ T : ℝ} (ht₀T : t₀ ≤ T) :
    ∃ τ₁ τ₂ : ℝ, t₀ ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ T ∧
      (t₀ < τ₁ → ∀ s ∈ Set.Icc t₀ τ₁, characteristicAccel beta a₀ m t₀ s = beta) ∧
      (τ₁ < τ₂ → ∀ s ∈ Set.Icc τ₁ τ₂, characteristicAccel beta a₀ m t₀ s = a₀ - m * (s - t₀)) ∧
      (τ₂ < T → ∀ s ∈ Set.Icc τ₂ T, characteristicAccel beta a₀ m t₀ s = 0) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · by_cases ha_hi : beta ≤ a₀
    · refine ⟨T, T, ht₀T, le_rfl, le_rfl, fun _ s _ ↦ ?_, fun h ↦ absurd h (lt_irrefl T),
        fun h ↦ absurd h (lt_irrefl T)⟩
      rw [characteristicAccel_apply]; simp [min_eq_left ha_hi, max_eq_right hbeta.le]
    · push Not at ha_hi
      by_cases ha_lo : 0 < a₀
      · refine ⟨t₀, T, le_rfl, ht₀T, le_rfl, fun h ↦ absurd h (lt_irrefl t₀), fun _ s _ ↦ ?_,
          fun h ↦ absurd h (lt_irrefl T)⟩
        rw [characteristicAccel_apply]; simp [min_eq_right ha_hi.le, max_eq_right ha_lo.le]
      · push Not at ha_lo
        refine ⟨t₀, t₀, le_rfl, le_rfl, ht₀T, fun h ↦ absurd h (lt_irrefl t₀),
          fun h ↦ absurd h (lt_irrefl t₀), fun _ s _ ↦ ?_⟩
        rw [characteristicAccel_apply]; simpa using max_eq_left ((min_le_right _ _).trans ha_lo)
  · obtain ⟨ht₁₂, h1, h2, h3⟩ := characteristicAccel_three_stages_of_pos hbeta a₀ hm_pos t₀
    let t₁ := t₀ + (a₀ - beta) / m
    let t₂ := t₀ + a₀ / m
    let τ₁ := max t₀ (min T t₁)
    let τ₂ := max t₀ (min T t₂)
    refine ⟨τ₁, τ₂, le_max_left _ _, max_le_max_left t₀ (min_le_min_left T ht₁₂.le),
      max_le ht₀T (min_le_left _ _), fun hgt s hs ↦ ?_, fun hlt s hs ↦ ?_, fun hltT s hs ↦ ?_⟩
    · have ht₀_le_t₁ : t₀ ≤ t₁ := by
        by_contra h; linarith [max_le le_rfl ((min_le_right T t₁).trans (not_le.mp h).le)]
      exact h1 s (hs.2.trans (max_le ht₀_le_t₁ (min_le_right T t₁)))
    · have ht₀_le_t₂ : t₀ ≤ t₂ := by
        by_contra h
        linarith [le_max_left t₀ (min T t₁),
          max_le le_rfl ((min_le_right T t₂).trans (not_le.mp h).le)]
      have ht₁_le_τ₁ : t₁ ≤ τ₁ := by
        by_contra h
        have hT : T ≤ t₁ := by
          by_contra hT; linarith [(le_min (not_le.mp hT).le le_rfl).trans (le_max_right t₀ _)]
        have hτ₁_T : τ₁ = T := by dsimp [τ₁]; rw [min_eq_left hT, max_eq_right ht₀T]
        linarith [max_le ht₀T (min_le_left T t₂) (a := t₀)]
      exact (h2 s ⟨ht₁_le_τ₁.trans hs.1, hs.2.trans (max_le ht₀_le_t₂ (min_le_right T t₂))⟩).1
    · have ht₂_le_T : t₂ ≤ T := by
        by_contra h
        exact hltT.ne (by dsimp [τ₂]; rw [min_eq_left (not_le.mp h).le, max_eq_right ht₀T])
      exact h3 s (((min_eq_right ht₂_le_T).symm.le.trans (le_max_right t₀ _)).trans hs.1)

/-- **Method-of-Characteristics Three-Stage Theorem for Stationary Phase-$G$ HJB
(`eqn:hjb_stationary`, `examples.tex:16–17`)**: along any continuous costate curve `p` solving the
Phase-$G$ characteristic ODE ($\dot{p}_d = 0$, $\dot{p}_v = p_d$) with $c_2 > 0$ and
$p_d(t_0) \ge 0$, the unique $[0, \beta]$-Hamiltonian-minimizing control `s ↦ phaseGOptAccel S
(vCoord (p s))` coincides on $[t_0, T]$ with `characteristicAccel` and decomposes into at most the
three stages (1) $a = \beta$, (2) linearly decreasing acceleration to $0$, and (3) coasting
$a = 0$. -/
theorem hjb_characteristic_control_three_stages {S : TrafficSignal} (hc2 : 0 < S.c2)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {p : ℝ → StateVec}
    (hp_cont : ContinuousOn p (Set.Icc t₀ T)) (hpd_nn : 0 ≤ dCoord (p t₀))
    (hpd_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ dCoord (p u)) 0 s)
    (hpv_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt (fun u ↦ vCoord (p u)) (dCoord (p s)) s) :
    let a₀ := -(S.c1 + vCoord (p t₀)) / (2 * S.c2)
    let m := dCoord (p t₀) / (2 * S.c2)
    (∀ s ∈ Set.Icc t₀ T,
      phaseGOptAccel S (vCoord (p s)) = characteristicAccel S.beta a₀ m t₀ s) ∧
    ∃ τ₁ τ₂ : ℝ, t₀ ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ T ∧
      (t₀ < τ₁ → ∀ s ∈ Set.Icc t₀ τ₁, phaseGOptAccel S (vCoord (p s)) = S.beta) ∧
      (τ₁ < τ₂ → ∀ s ∈ Set.Icc τ₁ τ₂,
        phaseGOptAccel S (vCoord (p s)) = a₀ - m * (s - t₀)) ∧
      (τ₂ < T → ∀ s ∈ Set.Icc τ₂ T, phaseGOptAccel S (vCoord (p s)) = 0) := by
  intro a₀ m
  have hsol := characteristic_costate_ode_solution hp_cont hpd_deriv hpv_deriv
  have heq : ∀ s ∈ Set.Icc t₀ T,
      phaseGOptAccel S (vCoord (p s)) = characteristicAccel S.beta a₀ m t₀ s := fun s hs ↦ by
    rw [(hsol s hs).2, phaseGOptAccel_affine_eq_characteristicAccel hc2]
  obtain ⟨τ₁, τ₂, h1, h2, h3, hs1, hs2, hs3⟩ :=
    characteristicAccel_three_stages S.beta_pos a₀ (m := m) (div_nonneg hpd_nn (by linarith)) ht₀T
  exact ⟨heq, τ₁, τ₂, h1, h2, h3,
    fun hgt s hs ↦ (heq s ⟨hs.1, hs.2.trans (h2.trans h3)⟩).trans (hs1 hgt s hs),
    fun hlt s hs ↦ (heq s ⟨h1.trans hs.1, hs.2.trans h3⟩).trans (hs2 hlt s hs),
    fun hltT s hs ↦ (heq s ⟨(h1.trans h2).trans hs.1, hs.2⟩).trans (hs3 hltT s hs)⟩

end Characteristics

/-! ### Global Optimality, Uniqueness, and Example 1 Instantiations (`examples.tex:16–32`) -/

section OptimalityAndExamples

/-- Canonical fixed-horizon Phase-$G$ characteristic control
$a^*(s) = \mathrm{proj}_{[0, \beta]}((p_d (T - s) - c_1) / (2 c_2))$ associated with costate
$p(s) = (p_d, -p_d (T - s))$ satisfying terminal velocity transversality $p_v(T) = 0$. -/
def characteristicControl (S : TrafficSignal) (pd T s : ℝ) : ℝ :=
  phaseGOptAccel S (-pd * (T - s))

lemma characteristicControl_def (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s = phaseGOptAccel S (-pd * (T - s)) := by
  have _ := S; rw [characteristicControl]
@[simp, grind =] lemma characteristicControl_apply (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s = phaseGOptAccel S (-pd * (T - s)) := by
  rw [characteristicControl]

/-- `characteristicControl` is an instance of `characteristicAccel` at any reference time $t_0$. -/
theorem characteristicControl_eq_characteristicAccel {S : TrafficSignal} (hc2 : 0 < S.c2)
    (pd T t₀ s : ℝ) :
    characteristicControl S pd T s =
      characteristicAccel S.beta ((pd * (T - t₀) - S.c1) / (2 * S.c2))
        (pd / (2 * S.c2)) t₀ s := by
  have hlin : -pd * (T - s) = (-pd * (T - t₀)) + pd * (s - t₀) := by ring
  rw [characteristicControl_apply, hlin, phaseGOptAccel_affine_eq_characteristicAccel hc2]
  congr 2; ring

theorem continuous_characteristicControl (S : TrafficSignal) (pd T : ℝ) :
    Continuous (characteristicControl S pd T) := by
  have hfun : characteristicControl S pd T =
      fun s ↦ (Set.projIcc 0 S.beta S.beta_pos.le
        ((-(S.c1 + -pd * (T - s))) / (2 * S.c2)) : ℝ) := by
    ext s
    rw [characteristicControl_apply, phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply]
  rw [hfun]; exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

theorem measurable_characteristicControl (S : TrafficSignal) (pd T : ℝ) :
    Measurable (characteristicControl S pd T) :=
  (continuous_characteristicControl S pd T).measurable

theorem characteristicControl_mem_Icc (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s ∈ Set.Icc 0 S.beta := by
  rw [characteristicControl_apply]; exact phaseGOptAccel_mem_Icc S (-pd * (T - s))

theorem characteristicControl_mem_controlSet (S : TrafficSignal) (pd T s : ℝ) :
    characteristicControl S pd T s ∈ controlSet S := by
  rw [characteristicControl_apply]; exact phaseGOptAccel_mem_controlSet S (-pd * (T - s))

private lemma integral_affine_costate_mul_accel {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (t₀ T d₀ v₀ pd pv₀ : ℝ) :
    let pv : ℝ → ℝ := fun s ↦ pv₀ + pd * (s - t₀)
    IntervalIntegrable (fun s ↦ pv s * a s) volume t₀ T ∧
      (∫ s in t₀..T, pv s * a s) =
        (pd * odePos t₀ d₀ v₀ a T + pv T * odeVel t₀ v₀ a T) - (pd * d₀ + pv₀ * v₀) := by
  intro pv
  let V : ℝ → ℝ := odeVel t₀ v₀ a
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have ha_bdd' : ∀ s, ‖a s‖ ≤ max M 0 := fun s ↦ (ha_bdd s).trans (le_max_left M 0)
  have ha_int : IntervalIntegrable a volume t₀ T :=
    intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t₀ T
  have hV_Lip : LipschitzWith (Real.toNNReal (max M 0)) V := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.coe_toNNReal _ hM0, Real.dist_eq, Real.dist_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t₀ r₁)
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' r₁ r₂)
    have hdiff : V r₁ - V r₂ = -(∫ s in r₁..r₂, a s) := by simp only [V, odeVel_def]; linarith
    rw [hdiff, abs_neg]
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := r₁) (b := r₂) (C := max M 0) fun s _ ↦ ha_bdd' s
  have hpv_Lip : LipschitzWith (Real.toNNReal |pd|) pv := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.coe_toNNReal _ (abs_nonneg pd), Real.dist_eq, Real.dist_eq]
    have heq : pv r₁ - pv r₂ = pd * (r₁ - r₂) := by dsimp [pv]; ring
    rw [heq, abs_mul]
  have hV_AC : AbsolutelyContinuousOnInterval V t₀ T :=
    hV_Lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hpv_AC : AbsolutelyContinuousOnInterval pv t₀ T :=
    hpv_Lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hpv_deriv : ∀ s, deriv pv s = pd := fun s ↦ by
    rw [((((hasDerivAt_id' s).sub_const t₀).const_mul pd).const_add pv₀).deriv]; ring
  have hae_V : ∀ᵐ s ∂volume, s ∈ Set.uIcc t₀ T → deriv V s = a s := by
    filter_upwards [ha_int.ae_hasDerivAt_integral] with s hs hmem
    have hd : HasDerivAt V (a s) s := by
      rw [show V = fun x ↦ v₀ + ∫ u in t₀..x, a u from funext (odeVel_def t₀ v₀ a)]
      exact (hs hmem t₀ Set.left_mem_uIcc).const_add v₀
    exact hd.deriv
  have hv_cont : Continuous V := continuous_odeVel_of_bounded ha_meas ha_bdd'
  have hpv_cont : Continuous pv := by dsimp [pv]; fun_prop
  have hint_prod : IntervalIntegrable (fun s ↦ pv s * a s) volume t₀ T := by
    let Bp : ℝ := |pv₀| + |pd| * |T - t₀|
    refine (intervalIntegrable_const (c := Bp * max M 0)).mono_fun'
      (hpv_cont.measurable.mul ha_meas).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
    have hs_Icc : s ∈ Set.uIcc t₀ T := Set.uIoc_subset_uIcc hs
    have hst : |s - t₀| ≤ |T - t₀| := by
      rcases le_total t₀ T with htr | hrt
      · rw [Set.uIcc_of_le htr] at hs_Icc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_Icc.1), abs_of_nonneg (sub_nonneg.mpr htr)]
        linarith [hs_Icc.2]
      · rw [Set.uIcc_of_ge hrt] at hs_Icc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_Icc.2), abs_of_nonpos (sub_nonpos.mpr hrt)]
        linarith [hs_Icc.1]
    have hp_le : ‖pv s‖ ≤ Bp := by
      rw [Real.norm_eq_abs]
      calc |pv₀ + pd * (s - t₀)| ≤ |pv₀| + |pd * (s - t₀)| := abs_add_le _ _
        _ = |pv₀| + |pd| * |s - t₀| := by rw [abs_mul]
        _ ≤ Bp := by dsimp [Bp]; linarith [mul_le_mul_of_nonneg_left hst (abs_nonneg pd)]
    dsimp only; rw [norm_mul]
    exact mul_le_mul hp_le (ha_bdd' s) (norm_nonneg _) ((norm_nonneg _).trans hp_le)
  refine ⟨hint_prod, ?_⟩
  have hibp := hpv_AC.integral_deriv_mul_eq_sub hV_AC
  have hcongr : (∫ s in t₀..T, deriv pv s * V s + pv s * deriv V s) =
      ∫ s in t₀..T, pd * V s + pv s * a s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_V] with s hs hmem
    rw [hpv_deriv s, hs (Set.uIoc_subset_uIcc hmem)]
  have hint_pdV : IntervalIntegrable (fun s ↦ pd * V s) volume t₀ T :=
    (hv_cont.const_mul pd).intervalIntegrable t₀ T
  rw [hcongr, intervalIntegral.integral_add hint_pdV hint_prod,
    intervalIntegral.integral_const_mul] at hibp
  have hpos_eq : odePos t₀ d₀ v₀ a T = d₀ - ∫ s in t₀..T, V s := odePos_def t₀ d₀ v₀ a T
  dsimp [V, pv] at hibp hpos_eq ⊢
  rw [odeVel_self t₀ v₀ a] at hibp
  simp only [sub_self, mul_zero, add_zero] at hibp
  rw [hpos_eq, mul_sub]
  linarith

private lemma diff_control_bdd {S : TrafficSignal} {a b : ℝ → ℝ}
    (ha : ∀ s, a s ∈ controlSet S) (hb : ∀ s, b s ∈ controlSet S) (s : ℝ) :
    ‖a s - b s‖ ≤ 2 * max S.alpha S.beta := by
  linarith [norm_sub_le (a s) (b s), control_norm_bound ha s, control_norm_bound hb s]

/-- **$L^2$ Strong-Convexity Variational Gap for `characteristicControl`**: if $c_2 > 0$,
$p_d \ge 0$, $t_0 \le T$, and `characteristicControl S pd T` reaches $d^*$ at time $T$, then for
*every* measurable control $a : \mathbb{R} \to [-\alpha, \beta]$,
$p_d (d^* - d(T)) + c_2 \int_{t_0}^T (a(s) - a^*(s))^2\,ds \le \mathcal{J}_G(a) -
\mathcal{J}_G(a^*)$. -/
theorem phaseGCost_sub_characteristicControl_ge {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) +
        S.c2 * (∫ s in t₀..T, (a s - characteristicControl S pd T s) ^ 2) ≤
      phaseGCost S x₀ t₀ T a - phaseGCost S x₀ t₀ T (characteristicControl S pd T) := by
  let aStar := characteristicControl S pd T
  have haStar_meas : Measurable aStar := measurable_characteristicControl S pd T
  have haStar_mem : ∀ s, aStar s ∈ controlSet S := characteristicControl_mem_controlSet S pd T
  let pv : ℝ → ℝ := fun s ↦ (-pd * (T - t₀)) + pd * (s - t₀)
  have hpv_eq : ∀ s, pv s = -pd * (T - s) := fun s ↦ by dsimp [pv]; ring
  obtain ⟨hint_pv_a, hibp_a⟩ := integral_affine_costate_mul_accel ha_meas
    (control_norm_bound ha_mem) t₀ T (dCoord x₀) (vCoord x₀) pd (-pd * (T - t₀))
  obtain ⟨hint_pv_star, hibp_star⟩ := integral_affine_costate_mul_accel haStar_meas
    (control_norm_bound haStar_mem) t₀ T (dCoord x₀) (vCoord x₀) pd (-pd * (T - t₀))
  dsimp only at hibp_a hibp_star
  have hpv_T : -pd * (T - t₀) + pd * (T - t₀) = 0 := by ring
  rw [hpv_T, zero_mul, add_zero] at hibp_a hibp_star
  have hd_star : odePos t₀ (dCoord x₀) (vCoord x₀) aStar T = S.dStar := by
    simpa [dCoord_odeTraj] using hhit_star
  rw [hd_star] at hibp_star; rw [← dCoord_odeTraj t₀ x₀ a T] at hibp_a
  have hsq_int : IntervalIntegrable (fun s ↦ S.c2 * (a s - aStar s) ^ 2) volume t₀ T := by
    have hi := intervalIntegrable_comfortRunningCost (ha_meas.sub haStar_meas)
      (diff_control_bdd ha_mem haStar_mem) t₀ T
    simpa [comfortRunningCost_apply] using hi.const_mul S.c2
  have hK_a := intervalIntegrable_runningCost (t := t₀) (x := x₀) ha_meas ha_mem t₀ T
  have hK_star := intervalIntegrable_runningCost (t := t₀) (x := x₀) haStar_meas haStar_mem t₀ T
  have hpt : ∀ s ∈ Set.Icc t₀ T,
      runningCost S (odeTraj t₀ x₀ aStar s) (aStar s) + pv s * aStar s +
          S.c2 * (a s - aStar s) ^ 2 ≤
        runningCost S (odeTraj t₀ x₀ a s) (a s) + pv s * a s := by
    intro s hs
    let p : StateVec := stateVec pd (pv s)
    have hpv_nonpos : vCoord p ≤ 0 := by
      rw [vCoord_stateVec, hpv_eq s]; nlinarith [sub_nonneg.mpr hs.2]
    have hsc := phaseGHamiltonian_strong_convexity_controlSet hc2 (stateVec 0 0) p hpv_nonpos
      (ha_mem s)
    have hinner : ∀ w, ⟪p, dynField (stateVec 0 0) w⟫_ℝ = pv s * w := fun w ↦ by
      simp [p, dynField_apply, inner_stateVec]
    have haStar_s : phaseGOptAccel S (vCoord p) = aStar s := by
      simp [p, hpv_eq s, aStar, characteristicControl_apply]
    have hK_indep : ∀ y w, runningCost S y w = runningCost S (stateVec 0 0) w := fun _ _ ↦ by
      rw [runningCost_apply, runningCost_apply]
    rw [hinner, hinner, haStar_s] at hsc
    rwa [hK_indep (odeTraj t₀ x₀ aStar s), hK_indep (odeTraj t₀ x₀ a s)]
  have hint_le := intervalIntegral.integral_mono_on ht₀T
    ((hK_star.add hint_pv_star).add hsq_int) (hK_a.add hint_pv_a) hpt
  rw [intervalIntegral.integral_add (hK_star.add hint_pv_star) hsq_int,
    intervalIntegral.integral_add hK_star hint_pv_star,
    intervalIntegral.integral_add hK_a hint_pv_a,
    intervalIntegral.integral_const_mul, ← phaseGCost_apply, ← phaseGCost_apply] at hint_le
  change (∫ s in t₀..T, pv s * a s) = _ at hibp_a
  change (∫ s in t₀..T, pv s * aStar s) = _ at hibp_star
  linarith

/-- **Fixed-Horizon Global Optimality of Three-Stage `characteristicControl`
(`examples.tex:16–17`)**: whenever $c_2 > 0$, $p_d \ge 0$, $t_0 \le T$, and
`characteristicControl S pd T` reaches $d^*$ at time $T$, it globally minimizes `phaseGCost` over
all measurable controls $a : \mathbb{R} \to [-\alpha, \beta]$ reaching $d(T) \le d^*$. -/
theorem phaseGCost_le_of_characteristicControl_fixed_horizon {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hhit : dCoord (odeTraj t₀ x₀ a T) ≤ S.dStar) :
    phaseGCost S x₀ t₀ T (characteristicControl S pd T) ≤ phaseGCost S x₀ t₀ T a := by
  have hgap := phaseGCost_sub_characteristicControl_ge hc2 hpd ht₀T hhit_star ha_meas ha_mem
  have hnn1 : 0 ≤ pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) :=
    mul_nonneg hpd (sub_nonneg.mpr hhit)
  have hnn2 : 0 ≤ S.c2 * ∫ s in t₀..T, (a s - characteristicControl S pd T s) ^ 2 :=
    mul_nonneg hc2.le (intervalIntegral.integral_nonneg ht₀T fun s _ ↦ sq_nonneg _)
  linarith

/-- **Almost-Everywhere Uniqueness of Optimal Fixed-Horizon Control**: any measurable control
$a : \mathbb{R} \to [-\alpha, \beta]$ reaching $d(T) \le d^*$ with the same `phaseGCost` as
`characteristicControl S pd T` ($c_2 > 0$, $p_d \ge 0$) agrees with `characteristicControl S pd T`
almost everywhere on $(t_0, T]$. -/
theorem ae_eq_characteristicControl_of_phaseGCost_eq {S : TrafficSignal} (hc2 : 0 < S.c2)
    {pd t₀ T : ℝ} (hpd : 0 ≤ pd) (ht₀T : t₀ ≤ T) {x₀ : StateVec}
    (hhit_star : dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar)
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hhit : dCoord (odeTraj t₀ x₀ a T) ≤ S.dStar)
    (heq : phaseGCost S x₀ t₀ T a = phaseGCost S x₀ t₀ T (characteristicControl S pd T)) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ T)), a s = characteristicControl S pd T s := by
  let aStar := characteristicControl S pd T
  have hgap := phaseGCost_sub_characteristicControl_ge hc2 hpd ht₀T hhit_star ha_meas ha_mem
  have hnn1 : 0 ≤ pd * (S.dStar - dCoord (odeTraj t₀ x₀ a T)) :=
    mul_nonneg hpd (sub_nonneg.mpr hhit)
  have hnn_int : 0 ≤ ∫ s in t₀..T, (a s - aStar s) ^ 2 :=
    intervalIntegral.integral_nonneg ht₀T fun s _ ↦ sq_nonneg _
  have hint_zero : ∫ s in t₀..T, (a s - aStar s) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc2) hnn_int
  rw [intervalIntegral.integral_of_le ht₀T] at hint_zero
  have hint_sq : Integrable (fun s ↦ (a s - aStar s) ^ 2) (volume.restrict (Set.Ioc t₀ T)) := by
    have hm : Measurable (fun s ↦ a s - aStar s) :=
      ha_meas.sub (measurable_characteristicControl S pd T)
    have hi := intervalIntegrable_comfortRunningCost hm
      (diff_control_bdd ha_mem (characteristicControl_mem_controlSet S pd T)) t₀ T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀T] at hi
    simpa only [comfortRunningCost_apply] using hi.integrable
  have hae_zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun s ↦ sq_nonneg (a s - aStar s)) hint_sq).mp hint_zero
  filter_upwards [hae_zero] with s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

private lemma integral_splice_zero_tail {f : ℝ → ℝ} (hf0 : f 0 = 0) {t₀ T' T : ℝ}
    (ht₀T' : t₀ ≤ T') (hT'T : T' ≤ T) {a : ℝ → ℝ}
    (hi1 : IntervalIntegrable (fun r ↦ f (if r < T' then a r else 0)) volume t₀ T')
    (hi2 : IntervalIntegrable (fun r ↦ f (if r < T' then a r else 0)) volume T' T) :
    (∫ r in t₀..T, f (if r < T' then a r else 0)) = ∫ r in t₀..T', f (a r) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have htail : ∫ r in T'..T, f (if r < T' then a r else 0) = 0 := by
    have hc : ∫ r in T'..T, f (if r < T' then a r else 0) = ∫ _ in T'..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
      rw [Set.uIoc_of_le hT'T] at hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le), hf0]
    rw [hc, intervalIntegral.integral_zero]
  have hhead : ∫ r in t₀..T', f (if r < T' then a r else 0) = ∫ r in t₀..T', f (a r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton T')] with s hsT' hs
    rw [Set.uIoc_of_le ht₀T'] at hs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.lt_of_ne hsT') h]
  linarith

/-- **Three-Stage `characteristicControl` Lies on the $\mathcal{J}_3$-Constrained Pareto Front
(`numerics.tex:154–157`, `examples.tex:19, 32`)**: whenever $\gamma, c_1, c_2 > 0$, $p_d \ge 0$,
and `(characteristicControl S pd T, T)` is Phase-$G$ admissible from `(t₀, x₀)`, it globally
minimizes $(c_1 / \gamma)\mathcal{J}_1 + c_2 \mathcal{J}_2$ over *all* `(a, T') ∈ admTd S x₀ t₀
(T - t₀)` and hence satisfies `Multiobjective.IsEfficient`. -/
theorem isEfficient_fuelComfort_characteristicControl {S : TrafficSignal} {gamma : ℝ}
    (hgamma : 0 < gamma) (hc1 : 0 < S.c1) (hc2 : 0 < S.c2) {pd t₀ T : ℝ} (hpd : 0 ≤ pd)
    {x₀ : StateVec} (hadm_star : IsAdmissiblePhaseG S t₀ x₀ (characteristicControl S pd T) T) :
    Multiobjective.IsEfficient (admTd S x₀ t₀ (T - t₀))
      (fun p ↦ fuelComfortPair gamma t₀ p.2 p.1) (characteristicControl S pd T, T) := by
  classical
  rcases isAdmissiblePhaseG_iff.mp hadm_star with ⟨hm_star, hctrl_star, ht₀T, _, hhit_star, _⟩
  let S₀ : TrafficSignal := { S with c3 := 0, c3_nonneg := le_rfl }
  have hchar_eq : characteristicControl S₀ pd T = characteristicControl S pd T := by
    ext s
    simp [characteristicControl_apply, phaseGOptAccel_apply, Dynamics.quadControlMinimizer_apply,
      S₀]
  have hctrl_eq : controlSet S₀ = controlSet S := by rw [controlSet_def, controlSet_def]
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![S.c1 / gamma, S.c2])
    (mem_admTd_iff.mpr ⟨hadm_star, by simp [cumTimeCost_apply]⟩)
    (fun i ↦ by fin_cases i <;> [exact div_pos hc1 hgamma; exact hc2]) ?_
  rw [isMinOn_iff]
  rintro ⟨a, T'⟩ hp
  rcases mem_admTd_iff.mp hp with ⟨hadm, hT'_le⟩
  rw [cumTimeCost_apply] at hT'_le
  have hT'_le_T : T' ≤ T := by linarith
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨ha_meas, ha_mem, ht₀T', hdom, hhit, _⟩
  obtain ⟨haExt_meas, haExt_mem, _, hsecond⟩ :=
    odeTraj_splice ht₀T' ha_meas measurable_const ha_mem (fun _ ↦ zero_mem_controlSet S)
  let aExt : ℝ → ℝ := fun s ↦ if s < T' then a s else 0
  have hv_T' : 0 ≤ vCoord (odeTraj t₀ x₀ a T') :=
    (mem_spatialDomain_iff.mp (hdom T' ⟨ht₀T', le_rfl⟩)).2.1
  have hd_Ext : dCoord (odeTraj t₀ x₀ aExt T) ≤ S₀.dStar := by
    rw [hsecond T hT'_le_T, ← stateVec_eta (odeTraj t₀ x₀ a T'), odeTraj_const, dCoord_stateVec,
      hhit]
    have hstep : 0 ≤ vCoord (odeTraj t₀ x₀ a T') * (T - T') :=
      mul_nonneg hv_T' (sub_nonneg.mpr hT'_le_T)
    change S.dStar - vCoord (odeTraj t₀ x₀ a T') * (T - T') - 0 / 2 * (T - T') ^ 2 ≤ S.dStar
    linarith
  have haExt_mem₀ : ∀ s, aExt s ∈ controlSet S₀ := fun s ↦ hctrl_eq ▸ haExt_mem s
  have hle₀ := phaseGCost_le_of_characteristicControl_fixed_horizon (S := S₀) hc2 hpd ht₀T
    (by rwa [hchar_eq]) haExt_meas haExt_mem₀ hd_Ext
  rw [hchar_eq] at hle₀
  have hcost_star := phaseGCost_eq_weightedObj_fuelComfort_add_time S₀ x₀ t₀ T hgamma.ne'
    hm_star (fun s ↦ hctrl_eq ▸ hctrl_star s)
  have hcost_ext := phaseGCost_eq_weightedObj_fuelComfort_add_time S₀ x₀ t₀ T hgamma.ne'
    haExt_meas haExt_mem₀
  have hS₀_c : S₀.c1 = S.c1 ∧ S₀.c2 = S.c2 ∧ S₀.c3 = 0 := ⟨rfl, rfl, rfl⟩
  rw [hS₀_c.1, hS₀_c.2.1, hS₀_c.2.2, zero_mul, add_zero] at hcost_star hcost_ext
  have hfuel_eq : cumFuelCost gamma t₀ T aExt = cumFuelCost gamma t₀ T' a := by
    rw [cumFuelCost_apply, cumFuelCost_apply]
    exact integral_splice_zero_tail (by simp [fuelRunningCost_apply]) ht₀T' hT'_le_T
      (intervalIntegrable_fuelRunningCost haExt_meas (control_norm_bound haExt_mem) gamma t₀ T')
      (intervalIntegrable_fuelRunningCost haExt_meas (control_norm_bound haExt_mem) gamma T' T)
  have hcomf_eq : cumComfortCost t₀ T aExt = cumComfortCost t₀ T' a := by
    rw [cumComfortCost_apply, cumComfortCost_apply]
    exact integral_splice_zero_tail (by simp [comfortRunningCost_apply]) ht₀T' hT'_le_T
      (intervalIntegrable_comfortRunningCost haExt_meas (control_norm_bound haExt_mem) t₀ T')
      (intervalIntegrable_comfortRunningCost haExt_meas (control_norm_bound haExt_mem) T' T)
  have hpair_eq : Multiobjective.weightedObj ![S.c1 / gamma, S.c2]
        (fun p : (ℝ → ℝ) × ℝ ↦ fuelComfortPair gamma t₀ p.2 p.1) (aExt, T) =
      Multiobjective.weightedObj ![S.c1 / gamma, S.c2]
        (fun p : (ℝ → ℝ) × ℝ ↦ fuelComfortPair gamma t₀ p.2 p.1) (a, T') := by
    simp only [Multiobjective.weightedObj_fin_two, fuelComfortPair_zero, fuelComfortPair_one,
      hfuel_eq, hcomf_eq]
  linarith

private lemma integral_quad_shift (t r q₀ q₁ q₂ : ℝ) :
    (∫ s in t..r, q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) =
      q₀ * (r - t) + (q₁ / 2) * (r - t) ^ 2 + (q₂ / 3) * (r - t) ^ 3 := by
  have hd : ∀ s ∈ Set.uIcc t r, HasDerivAt
      (fun w ↦ q₀ * (w - t) + (q₁ / 2) * (w - t) ^ 2 + (q₂ / 3) * (w - t) ^ 3)
      (q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun w ↦ w - t) 1 s := (hasDerivAt_id' s).sub_const t
    convert ((h1.const_mul q₀).add ((h1.pow 2).const_mul (q₁ / 2))).add
      ((h1.pow 3).const_mul (q₂ / 3)) using 1; push_cast; ring
  have hint : IntervalIntegrable (fun s ↦ q₀ + q₁ * (s - t) + q₂ * (s - t) ^ 2) volume t r := by
    refine Continuous.intervalIntegrable ?_ t r; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma odeTraj_affine (t d₀ v₀ c₀ c₁ r : ℝ) :
    odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) r =
      v₀ + c₀ * (r - t) + (c₁ / 2) * (r - t) ^ 2 ∧
    odePos t d₀ v₀ (fun s ↦ c₀ + c₁ * (s - t)) r =
      d₀ - v₀ * (r - t) - (c₀ / 2) * (r - t) ^ 2 - (c₁ / 6) * (r - t) ^ 3 ∧
    (∫ s in t..r, comfortRunningCost (c₀ + c₁ * (s - t))) =
      c₀ ^ 2 * (r - t) + c₀ * c₁ * (r - t) ^ 2 + (c₁ ^ 2 / 3) * (r - t) ^ 3 := by
  have hv_all : ∀ u, odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) u =
      v₀ + c₀ * (u - t) + (c₁ / 2) * (u - t) ^ 2 := fun u ↦ by
    rw [odeVel_def, show (fun s ↦ c₀ + c₁ * (s - t)) =
      fun s ↦ c₀ + c₁ * (s - t) + 0 * (s - t) ^ 2 from funext fun _ ↦ by ring,
      integral_quad_shift]; ring
  refine ⟨hv_all r, ?_, ?_⟩
  · rw [odePos_def, show (fun s ↦ odeVel t v₀ (fun s ↦ c₀ + c₁ * (s - t)) s) =
      fun s ↦ v₀ + c₀ * (s - t) + (c₁ / 2) * (s - t) ^ 2 from funext hv_all,
      integral_quad_shift]; ring
  · rw [show (fun s ↦ comfortRunningCost (c₀ + c₁ * (s - t))) =
      fun s ↦ c₀ ^ 2 + (2 * c₀ * c₁) * (s - t) + c₁ ^ 2 * (s - t) ^ 2 from
      funext fun s ↦ by rw [comfortRunningCost_apply]; ring, integral_quad_shift]; ring

private lemma cumFuelCost_of_nonneg {a : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (ha_nn : ∀ s ∈ Set.Icc t T, 0 ≤ a s) (gamma v₀ : ℝ) :
    cumFuelCost gamma t T a = gamma * (odeVel t v₀ a T - v₀) := by
  rw [cumFuelCost_apply, odeVel_def]
  have hcongr : ∫ r in t..T, fuelRunningCost gamma (a r) = ∫ r in t..T, gamma * a r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le htT] at hr; rw [fuelRunningCost_apply, max_eq_left (ha_nn r hr)]
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

private lemma admissible_of_coasting_tail {S : TrafficSignal} {x₀ : StateVec}
    (hx₀_hi : dCoord x₀ ≤ S.dBar) {a : ℝ → ℝ} {t₂ T : ℝ}
    (hmeas : Measurable a) (hmem : ∀ s, a s ∈ controlSet S)
    (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (hv_bounds : ∀ r ∈ Set.Icc 0 T, vCoord (odeTraj 0 x₀ a r) ∈ Set.Icc 0 S.vBar)
    (hhit : dCoord (odeTraj 0 x₀ a T) = S.dStar)
    (hd_t₂ : S.dStar < dCoord (odeTraj 0 x₀ a t₂))
    (hpre_tail : ∀ r ∈ Set.Ioo t₂ T, S.dStar < dCoord (odeTraj 0 x₀ a r)) :
    IsAdmissiblePhaseG S 0 x₀ a T := by
  rw [isAdmissiblePhaseG_iff]
  have hT_nn : 0 ≤ T := ht₂.trans ht₂T
  refine ⟨hmeas, hmem, hT_nn, fun r hr ↦ ?_, hhit, fun r hr ↦ ?_⟩
  · rw [mem_spatialDomain_iff]
    have hd_hi := odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
      (fun s hs ↦ (hv_bounds s hs).1) ⟨le_rfl, hT_nn⟩ hr hr.1
    rw [odeTraj_self] at hd_hi
    have hd_lo := odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
      (fun s hs ↦ (hv_bounds s hs).1) hr ⟨hT_nn, le_rfl⟩ hr.2
    exact ⟨⟨by linarith [hhit], hd_hi.trans hx₀_hi⟩, hv_bounds r hr⟩
  · by_cases hr2 : r ≤ t₂
    · exact hd_t₂.trans_le (odePos_antitoneOn hmeas hmem (t := 0) (t₁ := 0) (t₂ := T) (x := x₀)
        (fun s hs ↦ (hv_bounds s hs).1) ⟨hr.1, hr.2.le⟩ ⟨ht₂, ht₂T⟩ hr2)
    · exact hpre_tail r ⟨not_le.mp hr2, hr.2⟩

/-- Section 5 Example 1 traffic-signal configuration with $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$
(`examples.tex:30`). -/
def example1Signal : TrafficSignal :=
  benchmarkSignal (25 / 1000) (25 / 1000) (95 / 100) (by norm_num) (by norm_num) (by norm_num)

/-- Section 5 Example 1 initial state $(d_0, v_0) = (80, 0)$ (`examples.tex:18, 29`). -/
def example1Start : StateVec := stateVec 80 0

/-- Analytical three-stage optimal control for Example 1A (`examples.tex:17–18, 30–31`, Figure 2A),
switching from Stage (1) $a = 3.8$ at $t_1 = 15593 / 4750$ to Stage (2) linear ramp-down and
entering Stage (3) coasting $a = 0$ at $t_2 = 34707 / 4750$. -/
def example1ControlA : ℝ → ℝ :=
  characteristicAccel (38 / 10) (34707 / 5030) (475 / 503) 0

/-- Exact analytical arrival time $T^* = 8401403749 / 716775000 \approx 11.721\,\mathrm{s}$ of
`example1ControlA` at $d^* = -100$ (`examples.tex:31`). -/
def example1HorizonA : ℝ := 8401403749 / 716775000

lemma example1Signal_def :
    example1Signal =
      benchmarkSignal (25 / 1000) (25 / 1000) (95 / 100)
        (by norm_num) (by norm_num) (by norm_num) := by rw [example1Signal]
lemma example1Start_def : example1Start = stateVec 80 0 := by rw [example1Start]
lemma example1ControlA_def :
    example1ControlA = characteristicAccel (38 / 10) (34707 / 5030) (475 / 503) 0 := by
  rw [example1ControlA]
lemma example1HorizonA_def : example1HorizonA = 8401403749 / 716775000 := by
  rw [example1HorizonA]

private lemma example1ControlA_min_time {a : ℝ → ℝ} {T : ℝ}
    (hadm : IsAdmissiblePhaseG example1Signal 0 example1Start a T) : (10 : ℝ) < T := by
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨ha_meas, ha_mem, hT_nn, hdom, hhit, _⟩
  by_contra hle
  push Not at hle
  have hv_cont : Continuous (fun r ↦ vCoord (odeTraj 0 example1Start a r)) := by
    simp only [vCoord_odeTraj, example1Start_def, vCoord_stateVec]
    exact continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
  have hv_bdd_acc : ∀ r ∈ Set.Icc (0 : ℝ) 5,
      vCoord (odeTraj 0 example1Start a r) ≤ (38 / 10 : ℝ) * r := by
    intro r hr
    rw [vCoord_odeTraj, example1Start_def, vCoord_stateVec, odeVel_def, zero_add]
    have ha_int : IntervalIntegrable a volume 0 r :=
      intervalIntegrable_of_measurable_bounded ha_meas (control_norm_bound ha_mem) 0 r
    have hle_int := intervalIntegral.integral_mono_on hr.1 ha_int intervalIntegrable_const
      fun s _ ↦ by
        have hs := (mem_controlSet_iff.mp (ha_mem s)).2
        rw [example1Signal_def, benchmarkSignal_beta] at hs; exact hs
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hle_int
  have hv_bdd_vBar : ∀ r ∈ Set.Icc (0 : ℝ) T,
      vCoord (odeTraj 0 example1Start a r) ≤ 2012 / 100 := fun r hr ↦ by
    have hv := (mem_spatialDomain_iff.mp (hdom r hr)).2.2
    rwa [example1Signal_def, benchmarkSignal_vBar] at hv
  have hint_v_ub : (∫ r in (0 : ℝ)..T, vCoord (odeTraj 0 example1Start a r)) ≤ 1481 / 10 := by
    have hint_lin : ∀ b : ℝ, IntervalIntegrable (fun r : ℝ ↦ (38 / 10 : ℝ) * r) volume 0 b :=
      fun b ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 b
    have hint_id_eval : ∀ b : ℝ, (∫ r in (0 : ℝ)..b, r) = b ^ 2 / 2 := fun b ↦ by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ r ^ 2 / 2) (f' := id)
        (fun x _ ↦ by
          have hd := (hasDerivAt_pow 2 x).div_const 2
          simpa [Nat.cast_ofNat] using hd)
        (continuous_id.intervalIntegrable 0 b)
      simpa using h
    by_cases hT5 : T ≤ 5
    · have hle1 := intervalIntegral.integral_mono_on hT_nn
        (hv_cont.intervalIntegrable 0 T) (hint_lin T)
        fun r hr ↦ hv_bdd_acc r ⟨hr.1, hr.2.trans hT5⟩
      have h1 : (∫ r in (0 : ℝ)..T, (38 / 10 : ℝ) * r) = (19 / 10) * T ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hint_id_eval T]; ring
      rw [h1] at hle1
      have hsq : T ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ hT_nn hT5 2
      linarith
    · push Not at hT5
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hv_cont.intervalIntegrable 0 5) (hv_cont.intervalIntegrable 5 T)
      have hle1 := intervalIntegral.integral_mono_on (by norm_num)
        (hv_cont.intervalIntegrable 0 5) (hint_lin 5) hv_bdd_acc
      have h1 : (∫ r in (0 : ℝ)..5, (38 / 10 : ℝ) * r) = 475 / 10 := by
        rw [intervalIntegral.integral_const_mul, hint_id_eval 5]; norm_num
      have hle2 := intervalIntegral.integral_mono_on hT5.le
        (hv_cont.intervalIntegrable 5 T) (intervalIntegrable_const (μ := volume))
        fun r hr ↦ hv_bdd_vBar r ⟨by linarith [hr.1], hr.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
      linarith
  have hd_pos : dCoord (odeTraj 0 example1Start a T) =
      80 - ∫ r in (0 : ℝ)..T, vCoord (odeTraj 0 example1Start a r) := by
    rw [dCoord_odeTraj, example1Start_def, dCoord_stateVec, vCoord_stateVec, odePos_def]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [vCoord_odeTraj, vCoord_stateVec]
  rw [example1Signal_def, benchmarkSignal_dStar] at hhit
  linarith

private lemma example1ControlA_phaseGCost_le
    (hadm_star :
      IsAdmissiblePhaseG example1Signal 0 example1Start example1ControlA example1HorizonA)
    {a : ℝ → ℝ} {T : ℝ} (hadm : IsAdmissiblePhaseG example1Signal 0 example1Start a T) :
    phaseGCost example1Signal example1Start 0 example1HorizonA example1ControlA ≤
      phaseGCost example1Signal example1Start 0 T a := by
  let t₂ : ℝ := 34707 / 4750
  let t₃ : ℝ := 10
  let pd : ℝ := 95 / 2012
  let lam : ℝ := 475 / 51172
  let pv₁ : ℝ → ℝ := fun s ↦ (-25 / 1000 - pd * t₂) + pd * s
  let pv₂ : ℝ → ℝ := fun s ↦ (-25 / 1000) + lam * (s - t₂)
  have hT_gt : t₃ < T := example1ControlA_min_time hadm
  have hTstar_gt : t₃ < example1HorizonA := by rw [example1HorizonA_def]; dsimp [t₃]; norm_num
  have ht₂_nn : (0 : ℝ) ≤ t₂ := by dsimp [t₂]; norm_num
  have ht₂₃ : t₂ ≤ t₃ := by dsimp [t₂, t₃]; norm_num
  have hc2 : 0 < example1Signal.c2 := by rw [example1Signal_def, benchmarkSignal_c2]; norm_num
  rcases isAdmissiblePhaseG_iff.mp hadm with ⟨ha_meas, ha_mem, _, hdom, hhit, _⟩
  rcases isAdmissiblePhaseG_iff.mp hadm_star with
    ⟨hstar_meas, hstar_mem, _, hdom_star, hhit_star, _⟩
  have hst_star : ∀ s, t₂ ≤ s → example1ControlA s = 0 := fun s hs ↦ by
    rw [example1ControlA_def]
    obtain ⟨_, _, _, hs3⟩ := characteristicAccel_three_stages_of_pos
      (by norm_num : (0 : ℝ) < 38 / 10) (34707 / 5030) (by norm_num : (0 : ℝ) < 475 / 503) 0
    have ht₂_eq : 0 + (34707 / 5030 : ℝ) / (475 / 503) = t₂ := by dsimp [t₂]; norm_num
    rw [ht₂_eq] at hs3; exact hs3 s hs
  have hv_star_tail : ∀ r, t₂ ≤ r →
      vCoord (odeTraj 0 example1Start example1ControlA r) = 2012 / 100 := by
    intro r hr
    have hconcat := odeTraj_concat hstar_meas hstar_mem (t₀ := 0) (t₁ := t₂) (r := r)
      (x := example1Start)
    have h02 : vCoord (odeTraj 0 example1Start example1ControlA t₂) = 2012 / 100 := by
      obtain ⟨_, hs1, hs2, _⟩ := characteristicAccel_three_stages_of_pos
        (by norm_num : (0 : ℝ) < 38 / 10) (34707 / 5030) (by norm_num : (0 : ℝ) < 475 / 503) 0
      let t₁ : ℝ := 15593 / 4750
      have ht₁_eq : 0 + (34707 / 5030 - 38 / 10 : ℝ) / (475 / 503) = t₁ := by
        dsimp [t₁]; norm_num
      have ht₂_eq : 0 + (34707 / 5030 : ℝ) / (475 / 503) = t₂ := by dsimp [t₂]; norm_num
      rw [ht₁_eq] at hs1 hs2; rw [ht₂_eq] at hs2
      have hst1 : ∀ s ≤ t₁, example1ControlA s = 38 / 10 := fun s hs ↦ by
        rw [example1ControlA_def]; exact hs1 s hs
      have hst2 : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = (475 / 503) * (t₂ - s) :=
        fun s hs ↦ by rw [example1ControlA_def]; exact (hs2 s hs).1.trans (hs2 s hs).2
      have hx1 : odeTraj 0 example1Start example1ControlA t₁ =
          stateVec (706858351 / 11875000) (15593 / 1250) := by
        rw [odeTraj_congr_Ico (b := t₁) (a₂ := fun _ ↦ (38 / 10 : ℝ))
          (fun s hs ↦ hst1 s hs.2.le) t₁ ⟨by dsimp [t₁]; norm_num, le_rfl⟩,
          example1Start_def, odeTraj_const]
        congr 1 <;> dsimp [t₁] <;> norm_num
      let f₂ : ℝ → ℝ := fun s ↦ (38 / 10) + (-475 / 503) * (s - t₁)
      have hf₂_eq : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = f₂ s := fun s hs ↦ by
        rw [hst2 s hs]; dsimp [f₂, t₁, t₂]; ring
      rw [← odeTraj_concat hstar_meas hstar_mem (t₁ := t₁), hx1,
        odeTraj_congr_Ico (b := t₂) (a₂ := f₂) (fun s hs ↦ hf₂_eq s ⟨hs.1, hs.2.le⟩) t₂
          ⟨by dsimp [t₁, t₂]; norm_num, le_rfl⟩]
      obtain ⟨hv, _, _⟩ := odeTraj_affine t₁ (706858351 / 11875000) (15593 / 1250)
        (38 / 10) (-475 / 503) t₂
      rw [vCoord_odeTraj, vCoord_stateVec]
      change odeVel t₁ (15593 / 1250) (fun s ↦ (38 / 10) + (-475 / 503) * (s - t₁)) t₂ =
        2012 / 100
      rw [hv]; dsimp [t₁, t₂]; norm_num
    rw [← hconcat, odeTraj_congr_Ico (b := r) (a₂ := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ hst_star s hs.1) r ⟨hr, le_rfl⟩, ← stateVec_eta (odeTraj 0 example1Start _ t₂),
      odeTraj_const, vCoord_stateVec, h02]; ring
  have hpt1 : ∀ s ∈ Set.Icc (0 : ℝ) t₂,
      runningCost example1Signal (odeTraj 0 example1Start example1ControlA s)
          (example1ControlA s) + pv₁ s * example1ControlA s ≤
        runningCost example1Signal (odeTraj 0 example1Start a s) (a s) + pv₁ s * a s := by
    intro s hs
    let p : StateVec := stateVec pd (pv₁ s)
    have hpv_nonpos : vCoord p ≤ 0 := by
      rw [vCoord_stateVec]; dsimp [pv₁, pd, t₂] at hs ⊢; linarith [hs.2]
    have hsc := phaseGHamiltonian_strong_convexity_controlSet hc2 (stateVec 0 0) p hpv_nonpos
      (ha_mem s)
    have hinner : ∀ w, ⟪p, dynField (stateVec 0 0) w⟫_ℝ = pv₁ s * w := fun w ↦ by
      simp [p, dynField_apply, inner_stateVec]
    have haStar_s : phaseGOptAccel example1Signal (vCoord p) = example1ControlA s := by
      rw [vCoord_stateVec, show pv₁ s = (-25 / 1000 - pd * t₂) + pd * (s - 0) by
        dsimp [pv₁]; ring,
        phaseGOptAccel_affine_eq_characteristicAccel hc2, example1ControlA_def]
      have hbeta : example1Signal.beta = 38 / 10 := by
        rw [example1Signal_def, benchmarkSignal_beta]
      have hc1 : example1Signal.c1 = 25 / 1000 := by
        rw [example1Signal_def, benchmarkSignal_c1]
      have hc2_eq : example1Signal.c2 = 25 / 1000 := by
        rw [example1Signal_def, benchmarkSignal_c2]
      rw [hbeta, hc1, hc2_eq]
      congr 1 <;> dsimp [pd, t₂] <;> norm_num
    have hK_indep : ∀ y w, runningCost example1Signal y w =
        runningCost example1Signal (stateVec 0 0) w := fun _ _ ↦ by
      rw [runningCost_apply, runningCost_apply]
    rw [hinner, hinner, haStar_s] at hsc
    have hsq : 0 ≤ example1Signal.c2 * (a s - example1ControlA s) ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    rw [hK_indep (odeTraj 0 example1Start example1ControlA s),
      hK_indep (odeTraj 0 example1Start a s)]
    linarith
  have hpt2 : ∀ s ∈ Set.Icc t₂ t₃,
      runningCost example1Signal (odeTraj 0 example1Start example1ControlA s)
          (example1ControlA s) + pv₂ s * example1ControlA s ≤
        runningCost example1Signal (odeTraj 0 example1Start a s) (a s) + pv₂ s * a s := by
    intro s hs
    let p : StateVec := stateVec pd (pv₂ s)
    have hpv_nonpos : vCoord p ≤ 0 := by
      rw [vCoord_stateVec]; dsimp [pv₂, lam, t₂, t₃] at hs ⊢; linarith [hs.2]
    have hsc := phaseGHamiltonian_strong_convexity_controlSet hc2 (stateVec 0 0) p hpv_nonpos
      (ha_mem s)
    have hinner : ∀ w, ⟪p, dynField (stateVec 0 0) w⟫_ℝ = pv₂ s * w := fun w ↦ by
      simp [p, dynField_apply, inner_stateVec]
    have haStar_s : phaseGOptAccel example1Signal (vCoord p) = example1ControlA s := by
      rw [vCoord_stateVec, phaseGOptAccel_apply, hst_star s hs.1,
        Dynamics.quadControlMinimizer_eq_left_of_le example1Signal.beta_pos.le hc2]
      rw [example1Signal_def, benchmarkSignal_c1]
      dsimp [pv₂, lam, t₂] at hs ⊢
      have hmul : 0 ≤ (475 / 51172 : ℝ) * (s - 34707 / 4750) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr hs.1)
      linarith
    have hK_indep : ∀ y w, runningCost example1Signal y w =
        runningCost example1Signal (stateVec 0 0) w := fun _ _ ↦ by
      rw [runningCost_apply, runningCost_apply]
    rw [hinner, hinner, haStar_s] at hsc
    have hsq : 0 ≤ example1Signal.c2 * (a s - example1ControlA s) ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    rw [hK_indep (odeTraj 0 example1Start example1ControlA s),
      hK_indep (odeTraj 0 example1Start a s)]
    linarith
  have hK_a_int : ∀ s₁ s₂, IntervalIntegrable
      (fun s ↦ runningCost example1Signal (odeTraj 0 example1Start a s) (a s)) volume s₁ s₂ :=
    intervalIntegrable_runningCost ha_meas ha_mem
  have hK_star_int : ∀ s₁ s₂, IntervalIntegrable
      (fun s ↦ runningCost example1Signal (odeTraj 0 example1Start example1ControlA s)
        (example1ControlA s)) volume s₁ s₂ :=
    intervalIntegrable_runningCost hstar_meas hstar_mem
  have hibp_sum : ∀ {b : ℝ → ℝ}, Measurable b → (∀ s, b s ∈ controlSet example1Signal) →
      ∀ {Tb : ℝ}, t₃ < Tb → dCoord (odeTraj 0 example1Start b Tb) = -100 →
        IntervalIntegrable (fun s ↦ pv₁ s * b s) volume 0 t₂ ∧
        IntervalIntegrable (fun s ↦ pv₂ s * b s) volume t₂ t₃ ∧
        (∫ s in (0 : ℝ)..t₂, pv₁ s * b s) + (∫ s in t₂..t₃, pv₂ s * b s) =
          -180 * pd + (pd - lam) * (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start b r)) +
            pd * (∫ r in t₃..Tb, vCoord (odeTraj 0 example1Start b r)) := by
    intro b hb_meas hb_mem Tb hTb hhit_b
    obtain ⟨hint1, hibp1⟩ := integral_affine_costate_mul_accel hb_meas (control_norm_bound hb_mem)
      0 t₂ 80 0 pd (-25 / 1000 - pd * t₂)
    let x₂ := odeTraj 0 example1Start b t₂
    obtain ⟨hint2, hibp2⟩ := integral_affine_costate_mul_accel hb_meas (control_norm_bound hb_mem)
      t₂ t₃ (dCoord x₂) (vCoord x₂) lam (-25 / 1000)
    have hpv₁_eq : (fun s ↦ (-25 / 1000 - pd * t₂) + pd * (s - 0)) = pv₁ := by
      ext s; dsimp [pv₁]; ring
    have hpv₂_eq : (fun s ↦ (-25 / 1000) + lam * (s - t₂)) = pv₂ := rfl
    rw [hpv₁_eq] at hint1 hibp1
    rw [hpv₂_eq] at hint2 hibp2
    have hpv₁_t₂ : pv₁ t₂ = -25 / 1000 := by dsimp [pv₁]; ring
    have hpv₂_t₃ : pv₂ t₃ = 0 := by dsimp [pv₂, lam, t₂, t₃]; norm_num
    have hd₂ : odePos 0 80 0 b t₂ = dCoord x₂ := by
      dsimp [x₂]; rw [dCoord_odeTraj, example1Start_def, dCoord_stateVec, vCoord_stateVec]
    have hv₂ : odeVel 0 0 b t₂ = vCoord x₂ := by
      dsimp [x₂]; rw [vCoord_odeTraj, example1Start_def, vCoord_stateVec]
    have hd₃ : odePos t₂ (dCoord x₂) (vCoord x₂) b t₃ =
        dCoord (odeTraj 0 example1Start b t₃) := by
      have hcat := odeTraj_concat hb_meas hb_mem (t₀ := 0) (t₁ := t₂) (r := t₃) (x := example1Start)
      conv_rhs => rw [← hcat, dCoord_odeTraj]
    rw [hpv₁_t₂, hd₂, hv₂] at hibp1
    rw [hpv₂_t₃, hd₃] at hibp2
    simp only [zero_mul, mul_zero, add_zero] at hibp1 hibp2
    have hv_b_cont : Continuous (fun r ↦ vCoord (odeTraj 0 example1Start b r)) := by
      simp only [vCoord_odeTraj, example1Start_def, vCoord_stateVec]
      exact continuous_odeVel_of_bounded hb_meas (control_norm_bound hb_mem)
    have hdiff_d : ∀ r₁ r₂, dCoord (odeTraj 0 example1Start b r₁) -
        dCoord (odeTraj 0 example1Start b r₂) =
        ∫ r in r₁..r₂, vCoord (odeTraj 0 example1Start b r) := by
      intro r₁ r₂
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hv_b_cont.intervalIntegrable 0 r₁) (hv_b_cont.intervalIntegrable r₁ r₂)
      have hid : ∀ u, dCoord (odeTraj 0 example1Start b u) =
          80 - ∫ r in (0 : ℝ)..u, vCoord (odeTraj 0 example1Start b r) := fun u ↦ by
        rw [dCoord_odeTraj, example1Start_def, dCoord_stateVec, vCoord_stateVec, odePos_def]
        congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [vCoord_odeTraj, vCoord_stateVec]
      rw [hid r₁, hid r₂]; linarith
    have hd_split1 : dCoord x₂ - dCoord (odeTraj 0 example1Start b t₃) =
        ∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start b r) := hdiff_d t₂ t₃
    have hd_split2 : dCoord (odeTraj 0 example1Start b t₃) - (-100) =
        ∫ r in t₃..Tb, vCoord (odeTraj 0 example1Start b r) := by
      rw [← hhit_b]; exact hdiff_d t₃ Tb
    refine ⟨hint1, hint2, ?_⟩
    rw [hibp1, hibp2, ← hd_split1, ← hd_split2]; ring
  obtain ⟨hint1_a, hint2_a, hibp_a⟩ := hibp_sum ha_meas ha_mem hT_gt
    (by rw [example1Signal_def, benchmarkSignal_dStar] at hhit; exact hhit)
  obtain ⟨hint1_star, hint2_star, hibp_star⟩ := hibp_sum hstar_meas hstar_mem hTstar_gt
    (by rw [example1Signal_def, benchmarkSignal_dStar] at hhit_star; exact hhit_star)
  have hle1 := intervalIntegral.integral_mono_on ht₂_nn
    ((hK_star_int 0 t₂).add hint1_star) ((hK_a_int 0 t₂).add hint1_a) hpt1
  have hle2 := intervalIntegral.integral_mono_on ht₂₃
    ((hK_star_int t₂ t₃).add hint2_star) ((hK_a_int t₂ t₃).add hint2_a) hpt2
  rw [intervalIntegral.integral_add (hK_star_int 0 t₂) hint1_star,
    intervalIntegral.integral_add (hK_a_int 0 t₂) hint1_a] at hle1
  rw [intervalIntegral.integral_add (hK_star_int t₂ t₃) hint2_star,
    intervalIntegral.integral_add (hK_a_int t₂ t₃) hint2_a] at hle2
  have htail_a : (95 / 100 : ℝ) * (T - t₃) ≤
      ∫ s in t₃..T, runningCost example1Signal (odeTraj 0 example1Start a s) (a s) := by
    have hle := intervalIntegral.integral_mono_on hT_gt.le
      (intervalIntegrable_const (c := (95 / 100 : ℝ))) (hK_a_int t₃ T) fun s _ ↦ by
        rw [runningCost_apply, example1Signal_def, benchmarkSignal_c1, benchmarkSignal_c2,
          benchmarkSignal_c3]
        nlinarith [le_max_right (a s) (0 : ℝ), sq_nonneg (a s)]
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  have htail_star : (∫ s in t₃..example1HorizonA,
      runningCost example1Signal (odeTraj 0 example1Start example1ControlA s)
        (example1ControlA s)) = (95 / 100 : ℝ) * (example1HorizonA - t₃) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (95 / 100 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le hTstar_gt.le] at hs
      rw [runningCost_apply, hst_star s (ht₂₃.trans hs.1), max_self,
        example1Signal_def, benchmarkSignal_c3]
      ring, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsplit_a : phaseGCost example1Signal example1Start 0 T a =
      (∫ s in (0 : ℝ)..t₂, runningCost example1Signal (odeTraj 0 example1Start a s) (a s)) +
      (∫ s in t₂..t₃, runningCost example1Signal (odeTraj 0 example1Start a s) (a s)) +
      (∫ s in t₃..T, runningCost example1Signal (odeTraj 0 example1Start a s) (a s)) := by
    rw [phaseGCost_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (hK_a_int 0 t₃) (hK_a_int t₃ T), ← intervalIntegral.integral_add_adjacent_intervals
      (hK_a_int 0 t₂) (hK_a_int t₂ t₃)]
  have hsplit_star : phaseGCost example1Signal example1Start 0 example1HorizonA example1ControlA =
      (∫ s in (0 : ℝ)..t₂, runningCost example1Signal
        (odeTraj 0 example1Start example1ControlA s) (example1ControlA s)) +
      (∫ s in t₂..t₃, runningCost example1Signal
        (odeTraj 0 example1Start example1ControlA s) (example1ControlA s)) +
      (∫ s in t₃..example1HorizonA, runningCost example1Signal
        (odeTraj 0 example1Start example1ControlA s) (example1ControlA s)) := by
    rw [phaseGCost_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (hK_star_int 0 t₃) (hK_star_int t₃ example1HorizonA),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hK_star_int 0 t₂) (hK_star_int t₂ t₃)]
  have hv_a_cont : Continuous (fun r ↦ vCoord (odeTraj 0 example1Start a r)) := by
    simp only [vCoord_odeTraj, example1Start_def, vCoord_stateVec]
    exact continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
  have hv_int_23 : (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start a r)) ≤
      (2012 / 100 : ℝ) * (t₃ - t₂) := by
    have hle := intervalIntegral.integral_mono_on ht₂₃ (hv_a_cont.intervalIntegrable t₂ t₃)
      (intervalIntegrable_const (μ := volume) (c := (2012 / 100 : ℝ))) fun r hr ↦ by
        have hv := (mem_spatialDomain_iff.mp (hdom r ⟨ht₂_nn.trans hr.1,
          hr.2.trans hT_gt.le⟩)).2.2
        rwa [example1Signal_def, benchmarkSignal_vBar] at hv
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  have hv_int_3T : (∫ r in t₃..T, vCoord (odeTraj 0 example1Start a r)) ≤
      (2012 / 100 : ℝ) * (T - t₃) := by
    have hle := intervalIntegral.integral_mono_on hT_gt.le (hv_a_cont.intervalIntegrable t₃ T)
      (intervalIntegrable_const (μ := volume) (c := (2012 / 100 : ℝ))) fun r hr ↦ by
        have hv := (mem_spatialDomain_iff.mp (hdom r ⟨ht₂_nn.trans (ht₂₃.trans hr.1),
          hr.2⟩)).2.2
        rwa [example1Signal_def, benchmarkSignal_vBar] at hv
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  have hv_star_23 : (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start example1ControlA r)) =
      (2012 / 100 : ℝ) * (t₃ - t₂) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (2012 / 100 : ℝ)) fun r hr ↦ by
      rw [Set.uIcc_of_le ht₂₃] at hr; exact hv_star_tail r hr.1,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hv_star_3T : (∫ r in t₃..example1HorizonA,
      vCoord (odeTraj 0 example1Start example1ControlA r)) =
      (2012 / 100 : ℝ) * (example1HorizonA - t₃) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (2012 / 100 : ℝ)) fun r hr ↦ by
      rw [Set.uIcc_of_le hTstar_gt.le] at hr; exact hv_star_tail r (ht₂₃.trans hr.1),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hpd_nn : (0 : ℝ) ≤ pd - lam := by dsimp [pd, lam]; norm_num
  have hpd_pos : (0 : ℝ) ≤ pd := by dsimp [pd]; norm_num
  have hgap23 : (pd - lam) * (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start a r)) ≤
      (pd - lam) * ((2012 / 100 : ℝ) * (t₃ - t₂)) := mul_le_mul_of_nonneg_left hv_int_23 hpd_nn
  have hgap3T : pd * (∫ r in t₃..T, vCoord (odeTraj 0 example1Start a r)) ≤
      pd * ((2012 / 100 : ℝ) * (T - t₃)) := mul_le_mul_of_nonneg_left hv_int_3T hpd_pos
  have hpd_vBar : pd * (2012 / 100 : ℝ) = 95 / 100 := by dsimp [pd]; norm_num
  have hmul_eq : (pd - lam) * ((2012 / 100 : ℝ) * (t₃ - t₂)) +
      pd * ((2012 / 100 : ℝ) * (T - t₃)) -
      ((pd - lam) * ((2012 / 100 : ℝ) * (t₃ - t₂)) +
        pd * ((2012 / 100 : ℝ) * (example1HorizonA - t₃))) =
      (95 / 100 : ℝ) * (T - t₃) - (95 / 100 : ℝ) * (example1HorizonA - t₃) := by
    rw [← hpd_vBar]; ring
  have hsum_star : phaseGCost example1Signal example1Start 0 example1HorizonA example1ControlA +
      ((∫ s in (0 : ℝ)..t₂, pv₁ s * example1ControlA s) +
        (∫ s in t₂..t₃, pv₂ s * example1ControlA s)) ≤
      phaseGCost example1Signal example1Start 0 T a -
        (95 / 100 : ℝ) * (T - t₃) + (95 / 100 : ℝ) * (example1HorizonA - t₃) +
      ((∫ s in (0 : ℝ)..t₂, pv₁ s * a s) + (∫ s in t₂..t₃, pv₂ s * a s)) := by
    linarith [hle1, hle2, htail_a, htail_star, hsplit_a, hsplit_star]
  have hpd_gap : (pd - lam) * (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start a r)) +
      pd * (∫ r in t₃..T, vCoord (odeTraj 0 example1Start a r)) -
      ((pd - lam) * (∫ r in t₂..t₃, vCoord (odeTraj 0 example1Start example1ControlA r)) +
        pd * (∫ r in t₃..example1HorizonA,
          vCoord (odeTraj 0 example1Start example1ControlA r))) ≤
      (95 / 100 : ℝ) * (T - t₃) - (95 / 100 : ℝ) * (example1HorizonA - t₃) := by
    rw [hv_star_23, hv_star_3T]
    linarith [hgap23, hgap3T, hmul_eq]
  rw [hibp_a, hibp_star] at hsum_star
  linarith [hsum_star, hpd_gap]

/-- **Example 1A Three-Stage Admissibility, Exact Costs, Global Optimality, and Pareto Efficiency
(`examples.tex:18, 30–31`, Figure 2A)**: starting from $(80, 0)$ under $(c_1, c_2, c_3) =
(0.025, 0.025, 0.95)$, `example1ControlA` exhibits all three strictly positive stages
(`0 < t₁ < t₂ < T*`), is Phase-$G$ admissible, achieves exact constituent costs
$\mathcal{J}_1 = 2012/100 = 20.12$,
$\mathcal{J}_2 = 1251967/18750 \approx 66.77$, and $\mathcal{J}_3 = 8401403749/716775000 \approx
11.72\,\mathrm{s}$, globally minimizes `phaseGCost` over `admPhaseGSet` (attaining `phaseGValue`),
and lies on the $\mathcal{J}_3$-constrained Pareto front `Multiobjective.IsEfficient` of `admTd`.
-/
theorem example1ControlA_admissible_and_costs :
    let t₁ : ℝ := 15593 / 4750
    let t₂ : ℝ := 34707 / 4750
    0 < t₁ ∧ t₁ < t₂ ∧ t₂ < example1HorizonA ∧
      (∀ s ≤ t₁, example1ControlA s = 38 / 10) ∧
      (∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = (475 / 503) * (t₂ - s)) ∧
      (∀ s, t₂ ≤ s → example1ControlA s = 0) ∧
      IsAdmissiblePhaseG example1Signal 0 example1Start example1ControlA example1HorizonA ∧
      cumFuelCost 1 0 example1HorizonA example1ControlA = 2012 / 100 ∧
      cumComfortCost 0 example1HorizonA example1ControlA = 1251967 / 18750 ∧
      cumTimeCost 0 example1HorizonA = 8401403749 / 716775000 ∧
      phaseGCost example1Signal example1Start 0 example1HorizonA example1ControlA =
        phaseGValue example1Signal example1Start ∧
      IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost example1Signal example1Start 0 p.2 p.1)
        (admPhaseGSet example1Signal example1Start 0) (example1ControlA, example1HorizonA) ∧
      Multiobjective.IsEfficient (admTd example1Signal example1Start 0 example1HorizonA)
        (fun p ↦ fuelComfortPair 1 0 p.2 p.1) (example1ControlA, example1HorizonA) := by
  intro t₁ t₂
  obtain ⟨_, hs1, hs2, hs3⟩ := characteristicAccel_three_stages_of_pos
    (by norm_num : (0 : ℝ) < 38 / 10) (34707 / 5030) (by norm_num : (0 : ℝ) < 475 / 503) 0
  have ht₁_eq : 0 + (34707 / 5030 - 38 / 10 : ℝ) / (475 / 503) = t₁ := by dsimp [t₁]; norm_num
  have ht₂_eq : 0 + (34707 / 5030 : ℝ) / (475 / 503) = t₂ := by dsimp [t₂]; norm_num
  rw [ht₁_eq] at hs1 hs2; rw [ht₂_eq] at hs2 hs3
  have hst1 : ∀ s ≤ t₁, example1ControlA s = 38 / 10 := fun s hs ↦ by
    rw [example1ControlA_def]; exact hs1 s hs
  have hst2 : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = (475 / 503) * (t₂ - s) := fun s hs ↦ by
    rw [example1ControlA_def]; exact (hs2 s hs).1.trans (hs2 s hs).2
  have hst3 : ∀ s, t₂ ≤ s → example1ControlA s = 0 := fun s hs ↦ by
    rw [example1ControlA_def]; exact hs3 s hs
  have hmeas : Measurable example1ControlA := by
    rw [example1ControlA_def]; exact measurable_characteristicAccel _ _ _ _
  have hIcc : ∀ s, example1ControlA s ∈ Set.Icc 0 (38 / 10) := fun s ↦ by
    rw [example1ControlA_def]; exact characteristicAccel_mem_Icc (by norm_num) _ _ _ s
  have hmem : ∀ s, example1ControlA s ∈ controlSet example1Signal := fun s ↦ by
    rw [mem_controlSet_iff, example1Signal_def, benchmarkSignal_alpha, benchmarkSignal_beta]
    exact ⟨by linarith [(hIcc s).1], (hIcc s).2⟩
  have htraj1 : ∀ r ∈ Set.Icc 0 t₁, odeTraj 0 example1Start example1ControlA r =
      stateVec (80 - (19 / 10) * r ^ 2) ((38 / 10) * r) := fun r hr ↦ by
    rw [odeTraj_congr_Ico (b := t₁) (a₂ := fun _ ↦ (38 / 10 : ℝ))
      (fun s hs ↦ hst1 s hs.2.le) r hr, example1Start_def, odeTraj_const]
    congr 1 <;> ring
  have hx1 : odeTraj 0 example1Start example1ControlA t₁ =
      stateVec (706858351 / 11875000) (15593 / 1250) := by
    rw [htraj1 t₁ ⟨by dsimp [t₁]; norm_num, le_rfl⟩]; congr 1 <;> dsimp [t₁] <;> norm_num
  let f₂ : ℝ → ℝ := fun s ↦ (38 / 10) + (-475 / 503) * (s - t₁)
  have hf₂_eq : ∀ s ∈ Set.Icc t₁ t₂, example1ControlA s = f₂ s := fun s hs ↦ by
    rw [hst2 s hs]; dsimp [f₂, t₁, t₂]; ring
  have htraj2 : ∀ r ∈ Set.Icc t₁ t₂, odeTraj 0 example1Start example1ControlA r =
      stateVec (706858351 / 11875000 - (15593 / 1250) * (r - t₁) -
        (19 / 10) * (r - t₁) ^ 2 + (475 / 3018) * (r - t₁) ^ 3)
        (15593 / 1250 + (38 / 10) * (r - t₁) - (475 / 1006) * (r - t₁) ^ 2) := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := t₁), hx1,
      odeTraj_congr_Ico (b := t₂) (a₂ := f₂) (fun s hs ↦ hf₂_eq s ⟨hs.1, hs.2.le⟩) r hr]
    obtain ⟨hv, hp, _⟩ := odeTraj_affine t₁ (706858351 / 11875000) (15593 / 1250)
      (38 / 10) (-475 / 503) r
    rw [odeTraj_def, dCoord_stateVec, vCoord_stateVec, hp, hv]; congr 1 <;> ring
  have hx2 : odeTraj 0 example1Start example1ControlA t₂ =
      stateVec (-398382551 / 35625000) (2012 / 100) := by
    rw [htraj2 t₂ ⟨by dsimp [t₁, t₂]; norm_num, le_rfl⟩]; congr 1 <;> dsimp [t₁, t₂] <;> norm_num
  have htraj3 : ∀ r, t₂ ≤ r → odeTraj 0 example1Start example1ControlA r =
      stateVec (-398382551 / 35625000 - (2012 / 100) * (r - t₂)) (2012 / 100) := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := t₂), hx2,
      odeTraj_congr_Ico (b := r) (a₂ := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hst3 s hs.1) r ⟨hr, le_rfl⟩,
      odeTraj_const]
    congr 1 <;> ring
  have hv_bounds : ∀ r ∈ Set.Icc 0 example1HorizonA,
      vCoord (odeTraj 0 example1Start example1ControlA r) ∈
        Set.Icc 0 example1Signal.vBar := fun r hr ↦ by
    rw [example1Signal_def, benchmarkSignal_vBar]
    by_cases hr1 : r ≤ t₁
    · rw [htraj1 r ⟨hr.1, hr1⟩, vCoord_stateVec]; dsimp [t₁] at hr1
      exact ⟨by linarith [hr.1], by linarith⟩
    · push Not at hr1
      by_cases hr2 : r ≤ t₂
      · rw [htraj2 r ⟨hr1.le, hr2⟩, vCoord_stateVec]
        have hrew : 15593 / 1250 + (38 / 10) * (r - t₁) - (475 / 1006) * (r - t₁) ^ 2 =
            2012 / 100 - (475 / 1006) * (t₂ - r) ^ 2 := by dsimp [t₁, t₂]; ring
        rw [hrew]
        have hsq_le : (t₂ - r) ^ 2 ≤ (t₂ - t₁) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hmul_le := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 475 / 1006)
        have hval_lo : (475 / 1006 : ℝ) * (t₂ - t₁) ^ 2 ≤ 2012 / 100 := by dsimp [t₁, t₂]; norm_num
        exact ⟨by linarith, by nlinarith [sq_nonneg (t₂ - r)]⟩
      · rw [htraj3 r (not_le.mp hr2).le, vCoord_stateVec]; exact ⟨by norm_num, le_rfl⟩
  have hhit : dCoord (odeTraj 0 example1Start example1ControlA example1HorizonA) =
      example1Signal.dStar := by
    rw [htraj3 example1HorizonA (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num),
      dCoord_stateVec, example1HorizonA_def, example1Signal_def, benchmarkSignal_dStar]
    dsimp [t₂]; norm_num
  have hadm := admissible_of_coasting_tail (t₂ := t₂) (T := example1HorizonA)
    (by rw [example1Start_def, dCoord_stateVec, example1Signal_def, benchmarkSignal_dBar]; norm_num)
    hmeas hmem (by dsimp [t₂]; norm_num)
    (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num) hv_bounds hhit
    (by rw [hx2, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]; norm_num)
    (fun r hr ↦ by
      rw [htraj3 r hr.1.le, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
      have hr_lt : r < 8401403749 / 716775000 := by rw [← example1HorizonA_def]; exact hr.2
      dsimp [t₂]; linarith)
  have hfuel : cumFuelCost 1 0 example1HorizonA example1ControlA = 2012 / 100 := by
    rw [cumFuelCost_of_nonneg (by rw [example1HorizonA_def]; norm_num)
      (fun s _ ↦ (hIcc s).1) 1 (vCoord example1Start), ← vCoord_odeTraj,
      htraj3 example1HorizonA (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num),
      vCoord_stateVec, example1Start_def, vCoord_stateVec]; ring
  have hcomf : cumComfortCost 0 example1HorizonA example1ControlA = 1251967 / 18750 := by
    have hi := intervalIntegrable_comfortRunningCost hmeas (control_norm_bound hmem)
    rw [cumComfortCost_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t₂)
      (hi t₂ example1HorizonA), ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t₁)
      (hi t₁ t₂)]
    have hc1 : ∫ r in (0 : ℝ)..t₁, comfortRunningCost (example1ControlA r) =
        (38 / 10) ^ 2 * t₁ := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (38 / 10 : ℝ) ^ 2) fun s hs ↦ by
        rw [Set.uIcc_of_le (by dsimp [t₁]; norm_num)] at hs
        rw [comfortRunningCost_apply, hst1 s hs.2]]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hc2 : ∫ r in t₁..t₂, comfortRunningCost (example1ControlA r) =
        (38 / 10) ^ 2 * (t₂ - t₁) + (38 / 10) * (-475 / 503) * (t₂ - t₁) ^ 2 +
          ((-475 / 503) ^ 2 / 3) * (t₂ - t₁) ^ 3 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ comfortRunningCost (f₂ s)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by dsimp [t₁, t₂]; norm_num)] at hs; rw [hf₂_eq s hs]]
      exact (odeTraj_affine t₁ 0 0 (38 / 10) (-475 / 503) t₂).2.2
    have hc3 : ∫ r in t₂..example1HorizonA, comfortRunningCost (example1ControlA r) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by rw [example1HorizonA_def]; dsimp [t₂]; norm_num)] at hs
        rw [comfortRunningCost_apply, hst3 s hs.1, zero_pow (by decide : 2 ≠ 0)]]
      exact intervalIntegral.integral_zero
    rw [hc1, hc2, hc3]; dsimp [t₁, t₂]; norm_num
  have hmin : IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦ phaseGCost example1Signal example1Start 0 p.2 p.1)
      (admPhaseGSet example1Signal example1Start 0) (example1ControlA, example1HorizonA) :=
    fun _ hp ↦ example1ControlA_phaseGCost_le hadm (mem_admPhaseGSet_iff.mp hp)
  have hval : phaseGCost example1Signal example1Start 0 example1HorizonA example1ControlA =
      phaseGValue example1Signal example1Start :=
    (phaseGCost_eq_phaseGValue_iff_isMinOn hadm).mpr hmin
  have heff : Multiobjective.IsEfficient (admTd example1Signal example1Start 0 example1HorizonA)
      (fun p ↦ fuelComfortPair 1 0 p.2 p.1) (example1ControlA, example1HorizonA) :=
    isEfficient_fuelComfort_of_phaseGOptimal zero_lt_one
      (by rw [example1Signal_def, benchmarkSignal_c1]; norm_num)
      (by rw [example1Signal_def, benchmarkSignal_c2]; norm_num)
      hadm (by rw [cumTimeCost_apply, sub_zero]) hmin
  refine ⟨by dsimp [t₁]; norm_num, by dsimp [t₁, t₂]; norm_num,
    by rw [example1HorizonA_def]; dsimp [t₂]; norm_num, hst1, hst2, hst3, hadm, hfuel, hcomf, ?_,
    hval, hmin, heff⟩
  rw [cumTimeCost_apply, example1HorizonA_def]; ring

/-- **Example 1B Concrete `characteristicControl` Pareto Front & Global Optimality Instantiation
(`examples.tex:18–19, 32`, Figure 2B)**: starting from $(80, 0)$ under `example1Signal` with
costate $p_d = 3 / 2000$ and travel horizon $T = 110 / 3 \approx 36.67\,\mathrm{s}$
($p_v(T) = 0$), `characteristicControl example1Signal (3 / 2000) (110 / 3)` is Phase-$G$
admissible, achieves $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3) = (6, 12 / 5, 110 / 3)$,
globally minimizes `phaseGCost` at horizon $110 / 3$, and lies on the $\mathcal{J}_3$-constrained
Pareto front `Multiobjective.IsEfficient` of `admTd`. -/
theorem isEfficient_example1CharacteristicB :
    let aStar := characteristicControl example1Signal (3 / 2000) (110 / 3)
    IsAdmissiblePhaseG example1Signal 0 example1Start aStar (110 / 3) ∧
      cumFuelCost 1 0 (110 / 3) aStar = 6 ∧
      cumComfortCost 0 (110 / 3) aStar = 12 / 5 ∧
      (∀ a, Measurable a → (∀ s, a s ∈ controlSet example1Signal) →
        dCoord (odeTraj 0 example1Start a (110 / 3)) ≤ -100 →
        phaseGCost example1Signal example1Start 0 (110 / 3) aStar ≤
          phaseGCost example1Signal example1Start 0 (110 / 3) a) ∧
      Multiobjective.IsEfficient (admTd example1Signal example1Start 0 (110 / 3))
        (fun p ↦ fuelComfortPair 1 0 p.2 p.1) (aStar, 110 / 3) := by
  intro aStar
  have hc2 : 0 < example1Signal.c2 := by rw [example1Signal_def, benchmarkSignal_c2]; norm_num
  have hc1 : 0 < example1Signal.c1 := by rw [example1Signal_def, benchmarkSignal_c1]; norm_num
  have haStar_char : ∀ s, aStar s = characteristicAccel (38 / 10) (3 / 5) (3 / 100) 0 s := by
    intro s; dsimp [aStar]
    rw [characteristicControl_eq_characteristicAccel hc2 (3 / 2000) (110 / 3) 0 s]
    simp only [example1Signal_def, benchmarkSignal_beta, benchmarkSignal_c1, benchmarkSignal_c2]
    have ha0 : ((3 / 2000 : ℝ) * (110 / 3 - 0) - 25 / 1000) / (2 * (25 / 1000)) = 3 / 5 := by
      norm_num
    have hm0 : (3 / 2000 : ℝ) / (2 * (25 / 1000)) = 3 / 100 := by norm_num
    rw [ha0, hm0]
  obtain ⟨_, _, hs2, hs3⟩ := characteristicAccel_three_stages_of_pos
    (by norm_num : (0 : ℝ) < 38 / 10) (3 / 5) (by norm_num : (0 : ℝ) < 3 / 100) 0
  have ht₁_eq : 0 + (3 / 5 - 38 / 10 : ℝ) / (3 / 100) = -320 / 3 := by norm_num
  have ht₂_eq : 0 + (3 / 5 : ℝ) / (3 / 100) = 20 := by norm_num
  rw [ht₁_eq] at hs2; rw [ht₂_eq] at hs2 hs3
  let fB : ℝ → ℝ := fun s ↦ (3 / 5) + (-3 / 100) * (s - 0)
  have hst2 : ∀ s ∈ Set.Icc (0 : ℝ) 20, aStar s = fB s := fun s hs ↦ by
    rw [haStar_char s, (hs2 s ⟨by linarith [hs.1], hs.2⟩).1]; dsimp [fB]; ring
  have hst3 : ∀ s, (20 : ℝ) ≤ s → aStar s = 0 := fun s hs ↦ by rw [haStar_char s]; exact hs3 s hs
  have hmeas : Measurable aStar := measurable_characteristicControl _ _ _
  have hmem : ∀ s, aStar s ∈ controlSet example1Signal := characteristicControl_mem_controlSet _ _ _
  have hIcc : ∀ s, aStar s ∈ Set.Icc 0 example1Signal.beta := characteristicControl_mem_Icc _ _ _
  have htraj2 : ∀ r ∈ Set.Icc (0 : ℝ) 20, odeTraj 0 example1Start aStar r =
      stateVec (80 - (3 / 10) * r ^ 2 + (1 / 200) * r ^ 3) ((3 / 5) * r - (3 / 200) * r ^ 2) :=
    fun r hr ↦ by
      rw [odeTraj_congr_Ico (b := 20) (a₂ := fB) (fun s hs ↦ hst2 s ⟨hs.1, hs.2.le⟩) r hr]
      obtain ⟨hv, hp, _⟩ := odeTraj_affine 0 80 0 (3 / 5) (-3 / 100) r
      rw [example1Start_def, odeTraj_def, dCoord_stateVec, vCoord_stateVec, hp, hv]
      congr 1 <;> ring
  have hx20 : odeTraj 0 example1Start aStar 20 = stateVec 0 6 := by
    rw [htraj2 20 ⟨by norm_num, le_rfl⟩]; congr 1 <;> norm_num
  have htraj3 : ∀ r, (20 : ℝ) ≤ r → odeTraj 0 example1Start aStar r =
      stateVec (-(6 : ℝ) * (r - 20)) 6 := fun r hr ↦ by
    rw [← odeTraj_concat hmeas hmem (t₁ := 20), hx20,
      odeTraj_congr_Ico (b := r) (a₂ := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hst3 s hs.1) r ⟨hr, le_rfl⟩,
      odeTraj_const]
    congr 1 <;> ring
  have hv_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (110 / 3),
      vCoord (odeTraj 0 example1Start aStar r) ∈ Set.Icc 0 example1Signal.vBar := fun r hr ↦ by
    rw [example1Signal_def, benchmarkSignal_vBar]
    by_cases hr20 : r ≤ 20
    · rw [htraj2 r ⟨hr.1, hr20⟩, vCoord_stateVec]
      have hrew : (3 / 5 : ℝ) * r - (3 / 200) * r ^ 2 = 6 - (3 / 200) * (20 - r) ^ 2 := by ring
      rw [hrew]
      have hsq_le : (20 - r) ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hr.1]) 2
      have hmul_le := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 3 / 200)
      exact ⟨by norm_num at hmul_le; linarith, by nlinarith [sq_nonneg (20 - r)]⟩
    · rw [htraj3 r (not_le.mp hr20).le, vCoord_stateVec]; exact ⟨by norm_num, by norm_num⟩
  have hhit : dCoord (odeTraj 0 example1Start aStar (110 / 3)) = example1Signal.dStar := by
    rw [htraj3 (110 / 3) (by norm_num), dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
    norm_num
  have hadm := admissible_of_coasting_tail (t₂ := 20) (T := 110 / 3)
    (by rw [example1Start_def, dCoord_stateVec, example1Signal_def, benchmarkSignal_dBar]; norm_num)
    hmeas hmem (by norm_num) (by norm_num) hv_bounds hhit
    (by rw [hx20, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]; norm_num)
    (fun r hr ↦ by
      rw [htraj3 r hr.1.le, dCoord_stateVec, example1Signal_def, benchmarkSignal_dStar]
      linarith [hr.2])
  have hfuel : cumFuelCost 1 0 (110 / 3) aStar = 6 := by
    rw [cumFuelCost_of_nonneg (by norm_num) (fun s _ ↦ (hIcc s).1) 1 (vCoord example1Start),
      ← vCoord_odeTraj, htraj3 (110 / 3) (by norm_num), vCoord_stateVec, example1Start_def,
      vCoord_stateVec]; ring
  have hcomf : cumComfortCost 0 (110 / 3) aStar = 12 / 5 := by
    have hi := intervalIntegrable_comfortRunningCost hmeas (control_norm_bound hmem)
    rw [cumComfortCost_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 20)
      (hi 20 (110 / 3))]
    have hc2_int : ∫ r in (0 : ℝ)..20, comfortRunningCost (aStar r) = 12 / 5 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ comfortRunningCost (fB s)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs; rw [hst2 s hs]]
      rw [(odeTraj_affine 0 0 0 (3 / 5) (-3 / 100) 20).2.2]; norm_num
    have hc3_int : ∫ r in (20 : ℝ)..(110 / 3), comfortRunningCost (aStar r) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hs
        rw [comfortRunningCost_apply, hst3 s hs.1, zero_pow (by decide : 2 ≠ 0)]]
      exact intervalIntegral.integral_zero
    rw [hc2_int, hc3_int]; ring
  refine ⟨hadm, hfuel, hcomf, fun a ha_m ha_c ha_d ↦ ?_, ?_⟩
  · exact phaseGCost_le_of_characteristicControl_fixed_horizon hc2 (by norm_num) (by norm_num)
      hhit ha_m ha_c (by rw [example1Signal_def, benchmarkSignal_dStar]; exact ha_d)
  · have heff := isEfficient_fuelComfort_characteristicControl (gamma := 1) zero_lt_one hc1 hc2
      (by norm_num : (0 : ℝ) ≤ 3 / 2000) hadm
    rwa [sub_zero] at heff

end OptimalityAndExamples

end Papers.arxiv_2201_04521
