module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2204_10692.TrinomialPricing
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Independence.InfinitePi

/-!
# Trinomial Random Walk Moments and One-Dimensional Central Limit Theorem

This module formalizes the discrete-time trinomial random walk on the infinite product word space
`ℕ → Fin 3`, exact log-return mean and variance identities, iterated price representations, and
one-dimensional Central Limit Theorem convergence to geometric Brownian motion from Section 4.1
(Steps 1--3) and Section 6 of Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni,
"Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing
Financial Derivatives" (`arXiv:2204.10692v1`):

1. **Infinite product trinomial probability space and finite-horizon consistency**:
   step sign random variables `trinomialSignRV`, log-return increments `trinomialLogIncrement`,
   single-step and infinite product measures `trinomialStepMeasure`, `trinomialInfMeasure`,
   `stepMeasure`, and `P_inf`, and prefix projection consistency (`map_prefix_P_inf`) onto
   `trinomialMeasure n c`.
2. **Exact IID log-return moments (`\eqref{mu}`, `\eqref{sigma}`)**:
   mutual independence (`iIndepFun_trinomialSignRV_P_inf`), identical distribution, and exact
   expectations and variances (`integral_trinomialLogIncrement`, `variance_trinomialLogIncrement`,
   `integral_trinomialLogIncrement_P_inf`, `variance_trinomialLogIncrement_P_inf`).
3. **Iterated price representation and one-dimensional Central Limit Theorem (`\eqref{eq:iterated}`,
   `\eqref{S(T)_GBM}`)**:
   `trinomialDiscretePrice`, `trinomialStandardizedSum`, standard normal CLT convergence
   `tendstoInDistribution_trinomialStandardizedSum`, and terminal stock price convergence in
   distribution `tendstoInDistribution_trinomialDiscretePrice_gbm` to
   `TauCeti.Probability.geometricBrownianMotion`.

## Main declarations

* `Papers.arxiv_2204_10692.trinomialSignRV`,
  `Papers.arxiv_2204_10692.trinomialLogIncrement`,
  `Papers.arxiv_2204_10692.trinomialStepMeasure`,
  `Papers.arxiv_2204_10692.trinomialInfMeasure`,
  `Papers.arxiv_2204_10692.stepMeasure`, `Papers.arxiv_2204_10692.P_inf`,
  `Papers.arxiv_2204_10692.map_prefix_P_inf`.
* `Papers.arxiv_2204_10692.integral_trinomialLogIncrement`,
  `Papers.arxiv_2204_10692.variance_trinomialLogIncrement`,
  `Papers.arxiv_2204_10692.integral_trinomialLogIncrement_P_inf`,
  `Papers.arxiv_2204_10692.variance_trinomialLogIncrement_P_inf`.
* `Papers.arxiv_2204_10692.trinomialDiscretePrice`,
  `Papers.arxiv_2204_10692.trinomialStandardizedSum`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_trinomialStandardizedSum`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_trinomialDiscretePrice_gbm`.

## Source correspondence

* Section 4.1 (`\eqref{u1m1d1}`, `\eqref{gen1}`, `\eqref{mu}`, `\eqref{sigma}`,
  `\eqref{eq:iterated}`, `\eqref{S(T)_GBM}`) and Section 6 (`c ≥ 1` extension) in
  `Nohrouzianetal.tex`:
  `trinomialSignRV`, `trinomialLogIncrement`, `P_inf`, `map_prefix_P_inf`,
  `integral_trinomialLogIncrement`, `variance_trinomialLogIncrement`,
  `trinomialDiscretePrice`, `trinomialStandardizedSum`,
  `tendstoInDistribution_trinomialStandardizedSum`,
  `tendstoInDistribution_trinomialDiscretePrice_gbm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section DiscreteWalkAndCLT

/-- Trinomial step sign random variable `X_i : (ℕ → Fin 3) → ℝ` (`stepUp ↦ 1`, `stepMid ↦ 0`,
`stepDown ↦ -1`). -/
def trinomialSignRV (i : ℕ) (w : ℕ → Fin 3) : ℝ :=
  if w i = stepUp then 1 else if w i = stepMid then 0 else -1

/-- Definitional formula for `trinomialSignRV`. -/
theorem trinomialSignRV_def (i : ℕ) (w : ℕ → Fin 3) :
    trinomialSignRV i w = if w i = stepUp then 1 else if w i = stepMid then 0 else -1 := by rfl

private theorem stepMid_ne_stepUp : stepMid ≠ stepUp := by decide
private theorem stepDown_ne_stepUp : stepDown ≠ stepUp := by decide
private theorem stepDown_ne_stepMid : stepDown ≠ stepMid := by decide

/-- Evaluation of `trinomialSignRV` at `stepUp`. -/
@[simp, grind =] theorem trinomialSignRV_stepUp {i : ℕ} {w : ℕ → Fin 3} (h : w i = stepUp) :
    trinomialSignRV i w = 1 := by
  rw [trinomialSignRV_def, ite_eq_left h]

/-- Evaluation of `trinomialSignRV` at `stepMid`. -/
@[simp, grind =] theorem trinomialSignRV_stepMid {i : ℕ} {w : ℕ → Fin 3} (h : w i = stepMid) :
    trinomialSignRV i w = 0 := by
  rw [trinomialSignRV_def, h, ite_eq_right stepMid_ne_stepUp, ite_eq_left rfl]

/-- Evaluation of `trinomialSignRV` at `stepDown`. -/
@[simp, grind =] theorem trinomialSignRV_stepDown {i : ℕ} {w : ℕ → Fin 3} (h : w i = stepDown) :
    trinomialSignRV i w = -1 := by
  rw [trinomialSignRV_def, h, ite_eq_right stepDown_ne_stepUp, ite_eq_right stepDown_ne_stepMid]

/-- Uniform bound `|trinomialSignRV i w| ≤ 1`. -/
theorem abs_trinomialSignRV_le_one (i : ℕ) (w : ℕ → Fin 3) : |trinomialSignRV i w| ≤ 1 := by
  rcases fin3_eq_step (w i) with h | h | h <;> simp [h]

/-- Measurability of `trinomialSignRV i`. -/
@[fun_prop] theorem measurable_trinomialSignRV (i : ℕ) : Measurable (trinomialSignRV i) := by
  change Measurable fun w : ℕ → Fin 3 ↦
    if w i = stepUp then (1 : ℝ) else if w i = stepMid then 0 else -1
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const)

/-- Trinomial logarithmic return increment at step `i`. -/
noncomputable def trinomialLogIncrement (r σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) : ℝ :=
  (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
    ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) * trinomialSignRV i w

/-- Definitional formula for `trinomialLogIncrement`. -/
theorem trinomialLogIncrement_def (r σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) :
    trinomialLogIncrement r σ h c i w =
      (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
        ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) * trinomialSignRV i w := by rfl

/-- Explicit drift-plus-diffusion expansion of `trinomialLogIncrement`. -/
theorem trinomialLogIncrement_eq (r σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) :
    trinomialLogIncrement r σ h c i w =
      (r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h) * trinomialSignRV i w := by
  rw [trinomialLogIncrement_def, trinomialUpLog_def, trinomialDownLog_def]; ring

/-- Evaluation of `trinomialLogIncrement` at `stepUp`. -/
@[simp] theorem trinomialLogIncrement_stepUp (r σ h c : ℝ) {i : ℕ} {w : ℕ → Fin 3}
    (hw : w i = stepUp) : trinomialLogIncrement r σ h c i w = trinomialUpLog r σ h c := by
  rw [trinomialLogIncrement_def, trinomialSignRV_stepUp hw]; ring

/-- Evaluation of `trinomialLogIncrement` at `stepMid`. -/
@[simp] theorem trinomialLogIncrement_stepMid (r σ h c : ℝ) {i : ℕ} {w : ℕ → Fin 3}
    (hw : w i = stepMid) : trinomialLogIncrement r σ h c i w = trinomialMidLog r σ h := by
  rw [trinomialLogIncrement_def, trinomialSignRV_stepMid hw, mul_zero, add_zero,
    ← trinomialMidLog_eq_avg r σ h c]

/-- Evaluation of `trinomialLogIncrement` at `stepDown`. -/
@[simp] theorem trinomialLogIncrement_stepDown (r σ h c : ℝ) {i : ℕ} {w : ℕ → Fin 3}
    (hw : w i = stepDown) : trinomialLogIncrement r σ h c i w = trinomialDownLog r σ h c := by
  rw [trinomialLogIncrement_def, trinomialSignRV_stepDown hw]; ring

/-- Exponential of `trinomialLogIncrement` equals `trinomialStepFactor` of the step factors. -/
theorem exp_trinomialLogIncrement_eq_stepFactor (r σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) :
    Real.exp (trinomialLogIncrement r σ h c i w) =
      trinomialStepFactor (trinomialUpFactor r σ h c) (trinomialMidFactor r σ h)
        (trinomialDownFactor r σ h c) (w i) := by
  rcases fin3_eq_step (w i) with hw | hw | hw <;>
    simp [hw, trinomialUpFactor_def, trinomialMidFactor_def, trinomialDownFactor_def]

/-- Uniform deterministic bound on `|trinomialLogIncrement r σ h c i w|`. -/
theorem abs_trinomialLogIncrement_le (r σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) :
    |trinomialLogIncrement r σ h c i w| ≤ |(r - σ ^ 2 / 2) * h| + |σ * Real.sqrt (c * h)| := by
  rw [trinomialLogIncrement_eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_trinomialSignRV_le_one i w)

/-- Measurability of `trinomialLogIncrement r σ h c i`. -/
@[fun_prop] theorem measurable_trinomialLogIncrement (r σ h c : ℝ) (i : ℕ) :
    Measurable (trinomialLogIncrement r σ h c i) := by
  change Measurable fun w : ℕ → Fin 3 ↦
    (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
      ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) * trinomialSignRV i w
  fun_prop

/-- Single-step trinomial measure on `Fin 3` with step weights `(p_u, p_m, p_d)`. -/
noncomputable def trinomialStepMeasure (p_u p_m p_d : ℝ) : Measure (Fin 3) :=
  ProbabilityTheory.finiteWeightMeasure (trinomialStepFactor p_u p_m p_d)

/-- Definitional formula for `trinomialStepMeasure`. -/
theorem trinomialStepMeasure_def (p_u p_m p_d : ℝ) :
    trinomialStepMeasure p_u p_m p_d =
      ProbabilityTheory.finiteWeightMeasure (trinomialStepFactor p_u p_m p_d) := by rfl

/-- Nonnegativity of `trinomialStepFactor p_u p_m p_d` for nonnegative weights. -/
theorem trinomialStepFactor_nonneg {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (s : Fin 3) :
    0 ≤ trinomialStepFactor p_u p_m p_d s := by
  rcases fin3_eq_step s with hs | hs | hs <;> simp [hs, hu, hm, hd]

/-- Probability measure instance for `trinomialStepMeasure p_u p_m p_d`. -/
theorem isProbabilityMeasure_trinomialStepMeasure {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    IsProbabilityMeasure (trinomialStepMeasure p_u p_m p_d) := by
  refine ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure
    (trinomialStepFactor_nonneg hu hm hd) ?_
  rw [Fin.sum_univ_three]
  change trinomialStepFactor p_u p_m p_d 0 + trinomialStepFactor p_u p_m p_d 1 +
      trinomialStepFactor p_u p_m p_d 2 = 1
  rw [← stepDown_def, ← stepMid_def, ← stepUp_def]
  simp only [trinomialStepFactor_down, trinomialStepFactor_mid, trinomialStepFactor_up]; linarith

/-- Infinite product trinomial measure on `ℕ → Fin 3` with step weights `(p_u, p_m, p_d)`. -/
noncomputable def trinomialInfMeasure (p_u p_m p_d : ℝ) : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ ↦ trinomialStepMeasure p_u p_m p_d)

/-- Definitional formula for `trinomialInfMeasure`. -/
theorem trinomialInfMeasure_def (p_u p_m p_d : ℝ) :
    trinomialInfMeasure p_u p_m p_d =
      Measure.infinitePi (fun _ : ℕ ↦ trinomialStepMeasure p_u p_m p_d) := by rfl

/-- Probability measure instance for `trinomialInfMeasure p_u p_m p_d`. -/
theorem isProbabilityMeasure_trinomialInfMeasure {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    IsProbabilityMeasure (trinomialInfMeasure p_u p_m p_d) := by
  let _ := isProbabilityMeasure_trinomialStepMeasure hu hm hd hsum
  rw [trinomialInfMeasure_def]; infer_instance

/-- Single-step trinomial measure on `Fin 3` for parameter `c : ℝ`. -/
noncomputable def stepMeasure (c : ℝ) : Measure (Fin 3) :=
  trinomialStepMeasure (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c)

/-- Definitional formula for `stepMeasure`. -/
theorem stepMeasure_def (c : ℝ) :
    stepMeasure c =
      trinomialStepMeasure (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) := by rfl

/-- Probability measure instance for `stepMeasure c` (`1 ≤ c`). -/
theorem isProbabilityMeasure_stepMeasure {c : ℝ} (hc : 1 ≤ c) :
    IsProbabilityMeasure (stepMeasure c) :=
  isProbabilityMeasure_trinomialStepMeasure (trinomialUpProb_pos hc).le
    (trinomialMidProb_nonneg hc) (trinomialDownProb_pos hc).le
    (trinomialUpProb_add_mid_add_down_of_one_le hc)

/-- Infinite product trinomial probability measure `P_inf c hc` on `ℕ → Fin 3` for `1 ≤ c`. -/
noncomputable def P_inf (c : ℝ) (_hc : 1 ≤ c) : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure c)

/-- Definitional formula for `P_inf`. -/
theorem P_inf_def (c : ℝ) (hc : 1 ≤ c) :
    P_inf c hc = Measure.infinitePi (fun _ : ℕ ↦ stepMeasure c) := by rfl

/-- Equality `P_inf c hc = trinomialInfMeasure (trinomialUpProb c) ...`. -/
theorem P_inf_eq_trinomialInfMeasure (c : ℝ) (hc : 1 ≤ c) :
    P_inf c hc =
      trinomialInfMeasure (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) := by rfl

/-- Probability measure instance for `P_inf c hc`. -/
instance isProbabilityMeasure_P_inf (c : ℝ) (hc : 1 ≤ c) : IsProbabilityMeasure (P_inf c hc) := by
  let _ := isProbabilityMeasure_stepMeasure hc; rw [P_inf_def]; infer_instance

/-- Pushing `trinomialInfMeasure p_u p_m p_d` forward along prefix projection recovers
`trinomialPathMeasure n p_u p_m p_d`. -/
theorem map_prefix_trinomialInfMeasure {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (n : ℕ) :
    (trinomialInfMeasure p_u p_m p_d).map (fun (w : ℕ → Fin 3) (i : Fin n) ↦ w i) =
      trinomialPathMeasure n p_u p_m p_d := by
  classical
  let _ := isProbabilityMeasure_trinomialStepMeasure hu hm hd hsum
  refine Measure.ext_of_singleton fun w₀ ↦ ?_
  let t : ℕ → Set (Fin 3) := fun i ↦ if hi : i < n then {w₀ ⟨i, hi⟩} else Set.univ
  have hpre : (fun (w : ℕ → Fin 3) (i : Fin n) ↦ w i) ⁻¹' {w₀} = Set.pi (Finset.range n) t := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, t]
    refine ⟨fun hw i hi ↦ ?_, fun hw ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
    · have hin := Finset.mem_range.mp hi
      rw [dite_eq_left hin, Set.mem_singleton_iff]
      exact congrFun hw ⟨i, hin⟩
    · have hmem := hw i (Finset.mem_range.mpr hi)
      rwa [dite_eq_left hi, Set.mem_singleton_iff] at hmem
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w₀), hpre, trinomialInfMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), trinomialPathMeasure_def,
    ProbabilityTheory.finiteWeightMeasure_singleton, wordProb_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ trinomialStepFactor_nonneg hu hm hd (w₀ i),
    ← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ trinomialStepMeasure p_u p_m p_d (t i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [t, dite_eq_left i.2, trinomialStepMeasure_def,
    ProbabilityTheory.finiteWeightMeasure_singleton]

/-- Pushing `P_inf c hc` forward along prefix projection recovers `trinomialMeasure n c`. -/
theorem map_prefix_P_inf {c : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    (P_inf c hc).map (fun (w : ℕ → Fin 3) (i : Fin n) ↦ w i) = trinomialMeasure n c := by
  rw [P_inf_eq_trinomialInfMeasure, trinomialMeasure_def]
  exact map_prefix_trinomialInfMeasure (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
    (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) n

/-- Measure under `P_inf c hc` of the constant cylinder `{w | ∀ i : Fin n, w i = s}`. -/
theorem P_inf_cylinder_const {c : ℝ} (hc : 1 ≤ c) (n : ℕ) (s : Fin 3) :
    P_inf c hc {w : ℕ → Fin 3 | ∀ i : Fin n, w i = s} =
      ENNReal.ofReal
        ((trinomialStepFactor (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) s) ^
          n) := by
  let _ := isProbabilityMeasure_stepMeasure hc
  have hset : {w : ℕ → Fin 3 | ∀ i : Fin n, w i = s} =
      Set.pi (Finset.range n) (fun _ ↦ {s}) := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_singleton_iff]
    exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_range.mp hi⟩,
      fun h ⟨i, hi⟩ ↦ h i (Finset.mem_range.mpr hi)⟩
  rw [hset, P_inf_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton s),
    Finset.prod_const, Finset.card_range, stepMeasure_def, trinomialStepMeasure_def,
    ProbabilityTheory.finiteWeightMeasure_singleton, ← ENNReal.ofReal_pow
      (trinomialStepFactor_nonneg (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
        (trinomialDownProb_pos hc).le s)]

/-- Independence of `trinomialSignRV` under `trinomialInfMeasure p_u p_m p_d`. -/
theorem iIndepFun_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    iIndepFun trinomialSignRV (trinomialInfMeasure p_u p_m p_d) := by
  let _ := isProbabilityMeasure_trinomialStepMeasure hu hm hd hsum
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ trinomialStepMeasure p_u p_m p_d)).comp
    (fun _ s ↦ if s = stepUp then (1 : ℝ) else if s = stepMid then 0 else -1)
    (fun _ ↦ Measurable.of_discrete)

/-- Independence of `trinomialSignRV` under `P_inf c hc`. -/
theorem iIndepFun_trinomialSignRV_P_inf {c : ℝ} (hc : 1 ≤ c) :
    iIndepFun trinomialSignRV (P_inf c hc) :=
  iIndepFun_trinomialSignRV (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
    (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc)

/-- Identical distribution of `trinomialSignRV i` and `trinomialSignRV 0` under
`trinomialInfMeasure`. -/
theorem identDistrib_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i : ℕ) :
    IdentDistrib (trinomialSignRV i) (trinomialSignRV 0)
      (trinomialInfMeasure p_u p_m p_d) (trinomialInfMeasure p_u p_m p_d) := by
  let _ := isProbabilityMeasure_trinomialStepMeasure hu hm hd hsum
  exact (Measure.identDistrib_eval_infinitePi (trinomialStepMeasure p_u p_m p_d) i 0).comp
    (Measurable.of_discrete :
      Measurable fun s : Fin 3 ↦ if s = stepUp then (1 : ℝ) else if s = stepMid then 0 else -1)

/-- Identical distribution of `trinomialSignRV i` and `trinomialSignRV 0` under `P_inf c hc`. -/
theorem identDistrib_trinomialSignRV_P_inf {c : ℝ} (hc : 1 ≤ c) (i : ℕ) :
    IdentDistrib (trinomialSignRV i) (trinomialSignRV 0) (P_inf c hc) (P_inf c hc) :=
  identDistrib_trinomialSignRV (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
    (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) i

/-- `MemLp (trinomialSignRV i) 2 (trinomialInfMeasure p_u p_m p_d)`. -/
theorem memLp_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i : ℕ) :
    MemLp (trinomialSignRV i) 2 (trinomialInfMeasure p_u p_m p_d) := by
  let _ := isProbabilityMeasure_trinomialInfMeasure hu hm hd hsum
  exact MemLp.of_bound (measurable_trinomialSignRV i).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by simpa using abs_trinomialSignRV_le_one i w)

/-- `MemLp (trinomialLogIncrement r σ h c i) 2 (trinomialInfMeasure p_u p_m p_d)`. -/
theorem memLp_trinomialLogIncrement {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (r σ h c : ℝ) (i : ℕ) :
    MemLp (trinomialLogIncrement r σ h c i) 2 (trinomialInfMeasure p_u p_m p_d) := by
  let _ := isProbabilityMeasure_trinomialInfMeasure hu hm hd hsum
  exact MemLp.of_bound (measurable_trinomialLogIncrement r σ h c i).aestronglyMeasurable
    (|(r - σ ^ 2 / 2) * h| + |σ * Real.sqrt (c * h)|)
    (ae_of_all _ fun w ↦ by simpa using abs_trinomialLogIncrement_le r σ h c i w)

private theorem integral_trinomialSignRV_pow {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i k : ℕ) :
    ∫ w, trinomialSignRV i w ^ k ∂trinomialInfMeasure p_u p_m p_d =
      p_d * (-1 : ℝ) ^ k + p_m * (0 : ℝ) ^ k + p_u * (1 : ℝ) ^ k := by
  let _ := isProbabilityMeasure_trinomialStepMeasure hu hm hd hsum
  let g : Fin 3 → ℝ := fun s ↦ (if s = stepUp then (1 : ℝ) else if s = stepMid then 0 else -1) ^ k
  change ∫ w, g (w i) ∂trinomialInfMeasure p_u p_m p_d = _
  rw [trinomialInfMeasure_def, ← integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ trinomialStepMeasure p_u p_m p_d) i,
    trinomialStepMeasure_def,
    ProbabilityTheory.integral_finiteWeightMeasure (trinomialStepFactor_nonneg hu hm hd),
    dotProduct, Fin.sum_univ_three]
  change trinomialStepFactor p_u p_m p_d 0 * g 0 + trinomialStepFactor p_u p_m p_d 1 * g 1 +
      trinomialStepFactor p_u p_m p_d 2 * g 2 = _
  rw [← stepDown_def, ← stepMid_def, ← stepUp_def]
  simp only [trinomialStepFactor_down, trinomialStepFactor_mid, trinomialStepFactor_up, g,
    ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h stepMid_ne_stepUp,
    ite_eq_right_iff.mpr fun h ↦ absurd h stepDown_ne_stepUp,
    ite_eq_right_iff.mpr fun h ↦ absurd h stepDown_ne_stepMid]

/-- Mean of `trinomialSignRV i` under `trinomialInfMeasure p_u p_m p_d`: `E[X_i] = p_u - p_d`. -/
theorem integral_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i : ℕ) :
    ∫ w, trinomialSignRV i w ∂trinomialInfMeasure p_u p_m p_d = p_u - p_d := by
  simpa [pow_one] using (integral_trinomialSignRV_pow hu hm hd hsum i 1).trans (by ring)

/-- Second raw moment of `trinomialSignRV i` under `trinomialInfMeasure p_u p_m p_d`. -/
theorem integral_sq_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i : ℕ) :
    ∫ w, trinomialSignRV i w ^ 2 ∂trinomialInfMeasure p_u p_m p_d = p_u + p_d := by
  simpa using (integral_trinomialSignRV_pow hu hm hd hsum i 2).trans (by ring)

/-- Variance of `trinomialSignRV i` under `trinomialInfMeasure p_u p_m p_d`. -/
theorem variance_trinomialSignRV {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (i : ℕ) :
    Var[trinomialSignRV i; trinomialInfMeasure p_u p_m p_d] = p_u + p_d - (p_u - p_d) ^ 2 := by
  let _ := isProbabilityMeasure_trinomialInfMeasure hu hm hd hsum
  rw [variance_eq_sub (memLp_trinomialSignRV hu hm hd hsum i)]
  change (∫ w, trinomialSignRV i w ^ 2 ∂trinomialInfMeasure p_u p_m p_d) -
      (∫ w, trinomialSignRV i w ∂trinomialInfMeasure p_u p_m p_d) ^ 2 = _
  rw [integral_sq_trinomialSignRV hu hm hd hsum i, integral_trinomialSignRV hu hm hd hsum i]

/-- General trinomial log-return mean under `trinomialInfMeasure p_u p_m p_d`. -/
theorem integral_trinomialLogIncrement {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (r σ h c : ℝ) (i : ℕ) :
    ∫ w, trinomialLogIncrement r σ h c i w ∂trinomialInfMeasure p_u p_m p_d =
      (trinomialUpLog r σ h c + trinomialDownLog r σ h c +
        (trinomialUpLog r σ h c - trinomialDownLog r σ h c) * (p_u - p_d)) / 2 := by
  let _ := isProbabilityMeasure_trinomialInfMeasure hu hm hd hsum
  simp_rw [trinomialLogIncrement_def]
  rw [integral_add (integrable_const _)
      ((memLp_trinomialSignRV hu hm hd hsum i).integrable one_le_two |>.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_trinomialSignRV hu hm hd hsum i]; ring

/-- General trinomial log-return variance under `trinomialInfMeasure p_u p_m p_d`. -/
theorem variance_trinomialLogIncrement {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (r σ h c : ℝ) (i : ℕ) :
    Var[trinomialLogIncrement r σ h c i; trinomialInfMeasure p_u p_m p_d] =
      (p_u + p_d - (p_u - p_d) ^ 2) *
        (trinomialUpLog r σ h c - trinomialDownLog r σ h c) ^ 2 / 4 := by
  let _ := isProbabilityMeasure_trinomialInfMeasure hu hm hd hsum
  have hfun : trinomialLogIncrement r σ h c i = fun w ↦
      (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
        ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) * trinomialSignRV i w := by rfl
  rw [hfun, variance_const_add (by fun_prop),
    variance_const_mul ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2)
      (trinomialSignRV i) (trinomialInfMeasure p_u p_m p_d),
    variance_trinomialSignRV hu hm hd hsum i]; ring

/-- Mean of `trinomialSignRV i` under `P_inf c hc` is `0`. -/
@[simp] theorem integral_trinomialSignRV_P_inf {c : ℝ} (hc : 1 ≤ c) (i : ℕ) :
    ∫ w, trinomialSignRV i w ∂P_inf c hc = 0 := by
  rw [P_inf_eq_trinomialInfMeasure,
    integral_trinomialSignRV (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
      (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) i,
    trinomialUpProb_def, trinomialDownProb_def, sub_self]

/-- Variance of `trinomialSignRV i` under `P_inf c hc` is `1 / c`. -/
@[simp] theorem variance_trinomialSignRV_P_inf {c : ℝ} (hc : 1 ≤ c) (i : ℕ) :
    Var[trinomialSignRV i; P_inf c hc] = 1 / c := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  rw [P_inf_eq_trinomialInfMeasure,
    variance_trinomialSignRV (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
      (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) i,
    trinomialUpProb_def, trinomialDownProb_def, sub_self, sq, zero_mul, sub_zero]
  field_simp; ring

/-- Mean of `trinomialLogIncrement r σ h c i` under `P_inf c hc` is `(r - σ ^ 2 / 2) * h`. -/
@[simp] theorem integral_trinomialLogIncrement_P_inf {c : ℝ} (hc : 1 ≤ c) (r σ h : ℝ) (i : ℕ) :
    ∫ w, trinomialLogIncrement r σ h c i w ∂P_inf c hc = (r - σ ^ 2 / 2) * h := by
  rw [P_inf_eq_trinomialInfMeasure,
    integral_trinomialLogIncrement (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
      (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) r σ h c i,
    trinomialUpProb_def, trinomialDownProb_def, sub_self, mul_zero, add_zero, trinomialUpLog_def,
    trinomialDownLog_def]; ring

/-- Variance of `trinomialLogIncrement r σ h c i` under `P_inf c hc` is `σ ^ 2 * h` (`0 ≤ h`). -/
theorem variance_trinomialLogIncrement_P_inf {c : ℝ} (hc : 1 ≤ c) (r σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (i : ℕ) : Var[trinomialLogIncrement r σ h c i; P_inf c hc] = σ ^ 2 * h := by
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans_le hc
  rw [P_inf_eq_trinomialInfMeasure,
    variance_trinomialLogIncrement (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
      (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc) r σ h c i,
    trinomialUpProb_def, trinomialDownProb_def, sub_self, sq, zero_mul, sub_zero,
    trinomialUpLog_def, trinomialDownLog_def,
    show ((r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h) -
      ((r - σ ^ 2 / 2) * h - σ * Real.sqrt (c * h))) ^ 2 = 4 * σ ^ 2 * (Real.sqrt (c * h)) ^ 2 by
      ring, Real.sq_sqrt (mul_nonneg hc0.le hh)]
  field_simp; ring

/-- Discrete trinomial stock price at step `k` along `w : ℕ → Fin 3`. -/
noncomputable def trinomialDiscretePrice (S₀ r σ h c : ℝ) (k : ℕ) (w : ℕ → Fin 3) : ℝ :=
  S₀ * ∏ i ∈ Finset.range k, Real.exp (trinomialLogIncrement r σ h c i w)

/-- Definitional formula for `trinomialDiscretePrice`. -/
theorem trinomialDiscretePrice_def (S₀ r σ h c : ℝ) (k : ℕ) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ h c k w =
      S₀ * ∏ i ∈ Finset.range k, Real.exp (trinomialLogIncrement r σ h c i w) := by rfl

/-- At step `0`, `trinomialDiscretePrice` equals `S₀`. -/
@[simp, grind =] theorem trinomialDiscretePrice_zero (S₀ r σ h c : ℝ) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ h c 0 w = S₀ := by simp [trinomialDiscretePrice_def]

/-- One-step multiplicative recurrence for `trinomialDiscretePrice`. -/
theorem trinomialDiscretePrice_succ (S₀ r σ h c : ℝ) (k : ℕ) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ h c (k + 1) w =
      trinomialDiscretePrice S₀ r σ h c k w *
        Real.exp ((trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
          ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) * trinomialSignRV k w) := by
  rw [trinomialDiscretePrice_def, Finset.prod_range_succ, ← mul_assoc, ← trinomialDiscretePrice_def,
    trinomialLogIncrement_def]

/-- Agreement of `trinomialDiscretePrice` at step `n` with `trinomialPathPrice`. -/
theorem trinomialDiscretePrice_eq_trinomialPathPrice (S₀ r σ h c : ℝ) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ h c n w =
      trinomialPathPrice S₀ (trinomialUpFactor r σ h c) (trinomialMidFactor r σ h)
        (trinomialDownFactor r σ h c) (fun i : Fin n ↦ w i) := by
  rw [trinomialDiscretePrice_def, trinomialPathPrice_def,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦
      trinomialStepFactor (trinomialUpFactor r σ h c) (trinomialMidFactor r σ h)
        (trinomialDownFactor r σ h c) (w i))]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ exp_trinomialLogIncrement_eq_stepFactor r σ h c i w

/-- Iterated exponential-sum identity for `trinomialDiscretePrice`. -/
theorem trinomialDiscretePrice_eq_exp_sum (S₀ r σ h c : ℝ) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ h c n w =
      S₀ * Real.exp ((n : ℝ) * ((trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2) +
        ((trinomialUpLog r σ h c - trinomialDownLog r σ h c) / 2) *
          ∑ i ∈ Finset.range n, trinomialSignRV i w) := by
  rw [trinomialDiscretePrice_def, ← Real.exp_sum]
  congr 2; simp_rw [trinomialLogIncrement_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

/-- Standardized sum `Z_n = (∑ i < n, X_i) / √(n / c)` of the centered trinomial sign walk. -/
noncomputable def trinomialStandardizedSum (c : ℝ) (n : ℕ) (w : ℕ → Fin 3) : ℝ :=
  (∑ i ∈ Finset.range n, trinomialSignRV i w) / Real.sqrt ((n : ℝ) / c)

/-- Definitional formula for `trinomialStandardizedSum`. -/
theorem trinomialStandardizedSum_def (c : ℝ) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialStandardizedSum c n w =
      (∑ i ∈ Finset.range n, trinomialSignRV i w) / Real.sqrt ((n : ℝ) / c) := by rfl

/-- At `n = 0`, `trinomialStandardizedSum c 0 w = 0`. -/
@[simp, grind =] theorem trinomialStandardizedSum_zero (c : ℝ) (w : ℕ → Fin 3) :
    trinomialStandardizedSum c 0 w = 0 := by simp [trinomialStandardizedSum_def]

/-- Exact representation of `trinomialDiscretePrice` in terms of `trinomialStandardizedSum`. -/
theorem trinomialDiscretePrice_eq_exp_standardizedSum (S₀ r σ : ℝ) {T c : ℝ}
    (hT : 0 ≤ T) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) (w : ℕ → Fin 3) :
    trinomialDiscretePrice S₀ r σ (T / n) c n w =
      S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * trinomialStandardizedSum c n w) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans_le hc
  rw [trinomialDiscretePrice_eq_exp_sum, trinomialStandardizedSum_def]
  congr 2
  rw [show (trinomialUpLog r σ (T / n) c + trinomialDownLog r σ (T / n) c) / 2 =
      (r - σ ^ 2 / 2) * (T / n) by rw [trinomialUpLog_def, trinomialDownLog_def]; ring,
    show (trinomialUpLog r σ (T / n) c - trinomialDownLog r σ (T / n) c) / 2 =
      σ * Real.sqrt (c * (T / n)) by rw [trinomialUpLog_def, trinomialDownLog_def]; ring,
    show (n : ℝ) * ((r - σ ^ 2 / 2) * (T / n)) = (r - σ ^ 2 / 2) * T by field_simp,
    show Real.sqrt (c * (T / n)) = Real.sqrt T / Real.sqrt ((n : ℝ) / c) by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hc_pos.le, Real.sqrt_div hT]; field_simp]
  ring

/-- **One-dimensional Central Limit Theorem** for `trinomialStandardizedSum c` under
`P_inf c hc`. -/
theorem tendstoInDistribution_trinomialStandardizedSum {c : ℝ} (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution (trinomialStandardizedSum c) atTop Y (fun _ ↦ P_inf c hc) P' := by
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans_le hc
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun i w ↦ Real.sqrt c * trinomialSignRV i w
  have hX_memLp : MemLp (X 0) 2 (P_inf c hc) :=
    MemLp.of_bound ((measurable_trinomialSignRV 0).const_mul _).aestronglyMeasurable (Real.sqrt c)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg c) (abs_trinomialSignRV_le_one 0 w))
  have hX_mean : (P_inf c hc)[X 0] = 0 := by
    change ∫ w, Real.sqrt c * trinomialSignRV 0 w ∂P_inf c hc = 0
    rw [integral_const_mul, integral_trinomialSignRV_P_inf hc 0, mul_zero]
  have hX_var : Var[X 0; P_inf c hc] = 1 := by
    change Var[fun w ↦ Real.sqrt c * trinomialSignRV 0 w; P_inf c hc] = 1
    rw [variance_const_mul (Real.sqrt c) (trinomialSignRV 0) (P_inf c hc),
      variance_trinomialSignRV_P_inf hc 0, Real.sq_sqrt hc_pos.le, mul_one_div_cancel hc_pos.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (by simpa [hX_var] using hY) hX_memLp
    ((iIndepFun_trinomialSignRV_P_inf hc).comp (fun _ x ↦ Real.sqrt c * x) (fun _ ↦ by fun_prop))
    (fun i ↦ (identDistrib_trinomialSignRV_P_inf hc i).comp (by fun_prop))
  have hfun : (fun (n : ℕ) (w : ℕ → Fin 3) ↦
      (Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k w - (n : ℝ) * (P_inf c hc)[X 0])) =
      trinomialStandardizedSum c := by
    ext n w
    rw [hX_mean, mul_zero, sub_zero, trinomialStandardizedSum_def,
      Real.sqrt_div (Nat.cast_nonneg n)]
    simp only [X, ← Finset.mul_sum, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rwa [hfun] at hclt

/-- Exact log-return identity `\ln(S(t_n) / S_0) = (r - \sigma^2 / 2) T + \sigma \sqrt{T} Z_n`
for `S₀ > 0` (`Nohrouzianetal.tex:535-538, 576`). -/
theorem log_trinomialDiscretePrice_div_eq_standardizedSum {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ : ℝ)
    {T c : ℝ} (hT : 0 ≤ T) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) (w : ℕ → Fin 3) :
    Real.log (trinomialDiscretePrice S₀ r σ (T / n) c n w / S₀) =
      (r - σ ^ 2 / 2) * T + σ * Real.sqrt T * trinomialStandardizedSum c n w := by
  rw [trinomialDiscretePrice_eq_exp_standardizedSum S₀ r σ hT hc hn w,
    mul_div_cancel_left₀ _ hS₀.ne', Real.log_exp]

/-- **One-dimensional terminal stock price convergence** to `geometricBrownianMotion`. -/
theorem tendstoInDistribution_trinomialDiscretePrice_gbm (S₀ r σ : ℝ) {T c : ℝ}
    (hT : 0 ≤ T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P') :
    TendstoInDistribution (fun (n : ℕ) w ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w)
      atTop (fun ω' ↦ TauCeti.Probability.geometricBrownianMotion S₀ r σ B (NNReal.mk T hT) ω')
      (fun _ ↦ P_inf c hc) P' := by
  let g : ℝ → ℝ := fun z ↦ S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z)
  refine ⟨fun n ↦ (by simp only [trinomialDiscretePrice_def]; fun_prop :
      Measurable (fun w ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w)).aemeasurable, ?_, ?_⟩
  · simp_rw [TauCeti.Probability.geometricBrownianMotion_def]
    exact ((hB.aemeasurable (NNReal.mk T hT)).const_mul σ |>.const_add _).exp.const_mul S₀
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have h_disc : ∀ n : ℕ, (fun w : ℕ → Fin 3 ↦
        trinomialDiscretePrice S₀ r σ (0 / (n : ℝ)) c n w) = fun _ ↦ S₀ := fun n ↦ by
      ext w; rw [trinomialDiscretePrice_eq_exp_sum, trinomialUpLog_def, trinomialDownLog_def]; simp
    have h_gbm : (fun ω' ↦
        TauCeti.Probability.geometricBrownianMotion S₀ r σ B (NNReal.mk 0 hT) ω') =ᵐ[P']
        fun _ ↦ S₀ := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω' hω'
      rw [TauCeti.Probability.geometricBrownianMotion_def]
      have h0 : (NNReal.mk 0 hT : ℝ≥0) = 0 := by rfl
      simp [h0, hω']
    refine tendsto_const_nhds.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_congr h_gbm, h_disc n, Measure.map_const, Measure.map_const,
      measure_univ, measure_univ]
  · let T_nn : ℝ≥0 := NNReal.mk T hT
    let Z : Ω' → ℝ := fun ω' ↦ (Real.sqrt T)⁻¹ * B T_nn ω'
    have hZ_law : HasLaw Z (gaussianReal 0 1) P' := by
      have hmul := gaussianReal_mul_const (hB.hasLaw_eval T_nn) (Real.sqrt T)⁻¹
      have hvar : NNReal.mk ((Real.sqrt T)⁻¹ ^ 2) (sq_nonneg _) * T_nn = 1 := by
        ext; change (Real.sqrt T)⁻¹ ^ 2 * T = 1
        rw [inv_pow, Real.sq_sqrt hT, inv_mul_cancel₀ hT_pos.ne']
      rw [mul_zero, hvar, (show (fun ω' ↦ B T_nn ω' * (Real.sqrt T)⁻¹) = Z from
        funext fun ω' ↦ mul_comm _ _)] at hmul
      exact hmul
    have hgZ : g ∘ Z = fun ω' ↦ TauCeti.Probability.geometricBrownianMotion S₀ r σ B T_nn ω' := by
      ext ω'; rw [Function.comp_apply, TauCeti.Probability.geometricBrownianMotion_def]
      dsimp only [g, Z]
      have hT_coe : (T_nn : ℝ) = T := by rfl
      rw [hT_coe]
      congr 1; congr 1
      have hsqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
      field_simp [hsqrt_ne]
    have htend := ((tendstoInDistribution_trinomialStandardizedSum hc hZ_law).continuous_comp
      (by fun_prop : Continuous g)).tendsto
    rw [hgZ] at htend
    refine htend.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    refine congrArg (Measure.map · (P_inf c hc)) (funext fun w ↦ ?_)
    exact (trinomialDiscretePrice_eq_exp_standardizedSum S₀ r σ hT hc hn w).symm

end DiscreteWalkAndCLT

end Papers.arxiv_2204_10692
