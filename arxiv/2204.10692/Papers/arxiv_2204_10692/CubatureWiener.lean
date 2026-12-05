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

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.FunctionalLimit.BrokenLine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.Finance.BlackScholes.Basic

import TauCeti.Probability.BrownianMotion.CubicVariation
import TauCeti.Probability.Finance.BlackScholes.GeometricBrownianMotion

/-!
# Degree-5 Wiener Cubature and Black--Scholes / Black's Pricing

This module formalizes the degree-5 Wiener space cubature construction and one-step option
pricing formulas from Section 2 of Nohrouzian, Malyarenko, and Ni (arXiv:2204.10692v1):

1. **Degree-5 Wiener cubature weights and paths on `[0, 1]`**:
   * `Papers.arxiv_2204_10692.cubatureWeight`: cubature weights `(1/6, 2/3, 1/6)` summing to `1`.
   * `Papers.arxiv_2204_10692.cubatureTheta`: piecewise-constant slope parameters on the
     uniform three-interval partition `0 < 1/3 < 2/3 < 1` for both sign branches.
   * `Papers.arxiv_2204_10692.cubatureTerminalNode` and
     `Papers.arxiv_2204_10692.cubatureTrajectory`: continuous broken-line cubature paths in
     `C(unitInterval, ℝ)` collapsing to `(-√3, 0, √3)` at `t = 1` for both sign branches,
     matching standard Gaussian and Brownian moments up to order `5`.
2. **Stratonovich-cubature ODE and Black--Scholes / Black's trajectories**:
   * `Papers.arxiv_2204_10692.cubatureTrajectorySpot`: spot trajectories on `[0, 1]`, stepwise
     recurrence on `[j/3, (j+1)/3]`, open-subinterval ODE `HasDerivAt` solution, and terminal
     collapse at `t = 1`.
   * `Papers.arxiv_2204_10692.cubatureHorizonSpot` and
     `Papers.arxiv_2204_10692.cubatureHorizonForward`: time-scaled horizon spot and forward
     prices for maturity `T`.
3. **One-step cubature option pricing and analytical formulas**:
   * `Papers.arxiv_2204_10692.cubatureEuropeanCallPrice`,
     `Papers.arxiv_2204_10692.cubatureEuropeanPutPrice`,
     `Papers.arxiv_2204_10692.cubatureFuturesCallPrice`,
     `Papers.arxiv_2204_10692.cubatureFuturesPutPrice`, and put--call parity.
   * Bridges from canonical `TauCeti.BlackScholes.callPrice` and `TauCeti.BlackScholes.putPrice`
     to discounted `ProbabilityTheory.callPayoff` expectations under geometric Brownian motion,
     together with `Papers.arxiv_2204_10692.blackFuturesCallPrice`,
     `Papers.arxiv_2204_10692.blackFuturesPutPrice`, their discounted risk-neutral expectation
     identities, and put--call parity.

## Main declarations

* `Papers.arxiv_2204_10692.cubatureWeight`, `Papers.arxiv_2204_10692.cubatureTheta`,
  `Papers.arxiv_2204_10692.cubatureTerminalNode`,
  `Papers.arxiv_2204_10692.cubatureTrajectory`.
* `Papers.arxiv_2204_10692.cubature_moment_gaussianReal`,
  `Papers.arxiv_2204_10692.cubature_moment_brownian`.
* `Papers.arxiv_2204_10692.cubatureTrajectorySpot`,
  `Papers.arxiv_2204_10692.hasDerivAt_cubatureTrajectorySpot`,
  `Papers.arxiv_2204_10692.cubatureHorizonSpot`,
  `Papers.arxiv_2204_10692.cubatureHorizonForward`.
* `Papers.arxiv_2204_10692.cubatureEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.cubatureEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.cubatureEuropean_put_call_parity`,
  `Papers.arxiv_2204_10692.cubatureFuturesCallPrice`,
  `Papers.arxiv_2204_10692.cubatureFuturesPutPrice`,
  `Papers.arxiv_2204_10692.cubatureFutures_put_call_parity`.
* `Papers.arxiv_2204_10692.blackScholes_callPrice_eq_discounted_integral`,
  `Papers.arxiv_2204_10692.blackScholes_putPrice_eq_discounted_integral`,
  `Papers.arxiv_2204_10692.blackFuturesCallPrice`,
  `Papers.arxiv_2204_10692.blackFuturesPutPrice`,
  `Papers.arxiv_2204_10692.blackFuturesCallPrice_eq_discounted_integral`,
  `Papers.arxiv_2204_10692.blackFuturesPutPrice_eq_discounted_integral`,
  `Papers.arxiv_2204_10692.blackFutures_put_call_parity`.

## Source correspondence

* `Nohrouzianetal.tex`, Section 2:
  * : `cubatureWeight`, `cubatureTheta`, `cubatureTerminalNode`.
  * `\eqref{generalized cubature of O5}`: `cubatureTrajectory`, `cubatureTrajectory_node_succ`,
    `cubatureTrajectory_eq_on_subinterval`, `cubatureTrajectory_apply_one`.
  * `\eqref{Generalized stratonovich}` and `\eqref{simplified stratonovich}`:
    `cubatureTrajectorySpot`, `cubatureTrajectorySpot_step`, `hasDerivAt_cubatureTrajectorySpot`,
    `cubatureTrajectorySpot_one`.
  * `\eqref{modified stratonovich}` and `\eqref{modified stratonovich for forward rate}`:
    `cubatureHorizonSpot`, `cubatureHorizonForward`, `cubatureEuropeanCallPrice`,
    `cubatureEuropeanPutPrice`, `cubatureFuturesCallPrice`, `cubatureFuturesPutPrice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! ### Degree-5 Wiener cubature weights, slopes, and trajectories -/

/-- Degree-5 Wiener cubature weights `(1 / 6, 2 / 3, 1 / 6)` on the three sample paths. -/
noncomputable def cubatureWeight (k : Fin 3) : ℝ :=
  ![1 / 6, 2 / 3, 1 / 6] k

/-- Definitional unfolding of `cubatureWeight`. -/
theorem cubatureWeight_def : cubatureWeight = ![1 / 6, 2 / 3, 1 / 6] := by rfl

/-- First cubature weight `cubatureWeight 0 = 1 / 6`. -/
@[simp, grind =]
theorem cubatureWeight_zero : cubatureWeight 0 = 1 / 6 := by rfl

/-- Second cubature weight `cubatureWeight 1 = 2 / 3`. -/
@[simp, grind =]
theorem cubatureWeight_one : cubatureWeight 1 = 2 / 3 := by rfl

/-- Third cubature weight `cubatureWeight 2 = 1 / 6`. -/
@[simp, grind =]
theorem cubatureWeight_two : cubatureWeight 2 = 1 / 6 := by rfl

/-- Every degree-5 cubature weight is strictly positive. -/
theorem cubatureWeight_pos (k : Fin 3) : 0 < cubatureWeight k := by
  fin_cases k <;> norm_num

/-- Every degree-5 cubature weight is nonnegative. -/
theorem cubatureWeight_nonneg (k : Fin 3) : 0 ≤ cubatureWeight k :=
  (cubatureWeight_pos k).le

/-- The degree-5 cubature weights sum to `1`. -/
@[simp]
theorem sum_cubatureWeight : ∑ k : Fin 3, cubatureWeight k = 1 := by
  rw [Fin.sum_univ_three]
  norm_num

/-- Increment parameters `θ_{k, j}` for the degree-5 Wiener cubature trajectories on `[0, 1]`
under sign choice `sgn : Bool`. -/
noncomputable def cubatureTheta (sgn : Bool) (k j : Fin 3) : ℝ :=
  let s : ℝ := if sgn then 1 else -1
  ![![(-2 * √3 - s * √6) / 6, (-√3 + s * √6) / 3, (-2 * √3 - s * √6) / 6],
    ![(s * √6) / 6, (-s * √6) / 3, (s * √6) / 6],
    ![(2 * √3 + s * √6) / 6, (√3 - s * √6) / 3, (2 * √3 + s * √6) / 6]] k j

/-- Definitional unfolding of `cubatureTheta`. -/
theorem cubatureTheta_def (sgn : Bool) (k j : Fin 3) :
    cubatureTheta sgn k j =
      let s : ℝ := if sgn then 1 else -1
      ![![(-2 * √3 - s * √6) / 6, (-√3 + s * √6) / 3, (-2 * √3 - s * √6) / 6],
        ![(s * √6) / 6, (-s * √6) / 3, (s * √6) / 6],
        ![(2 * √3 + s * √6) / 6, (√3 - s * √6) / 3, (2 * √3 + s * √6) / 6]] k j := by rfl

/-- Evaluation of `cubatureTheta` at `k = 0, j = 0`. -/
@[simp]
theorem cubatureTheta_zero_zero (sgn : Bool) :
    cubatureTheta sgn 0 0 = (-2 * √3 - (if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 0, j = 1`. -/
@[simp]
theorem cubatureTheta_zero_one (sgn : Bool) :
    cubatureTheta sgn 0 1 = (-√3 + (if sgn then (1 : ℝ) else -1) * √6) / 3 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 0, j = 2`. -/
@[simp]
theorem cubatureTheta_zero_two (sgn : Bool) :
    cubatureTheta sgn 0 2 = (-2 * √3 - (if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 1, j = 0`. -/
@[simp]
theorem cubatureTheta_one_zero (sgn : Bool) :
    cubatureTheta sgn 1 0 = ((if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 1, j = 1`. -/
@[simp]
theorem cubatureTheta_one_one (sgn : Bool) :
    cubatureTheta sgn 1 1 = (-(if sgn then (1 : ℝ) else -1) * √6) / 3 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 1, j = 2`. -/
@[simp]
theorem cubatureTheta_one_two (sgn : Bool) :
    cubatureTheta sgn 1 2 = ((if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 2, j = 0`. -/
@[simp]
theorem cubatureTheta_two_zero (sgn : Bool) :
    cubatureTheta sgn 2 0 = (2 * √3 + (if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 2, j = 1`. -/
@[simp]
theorem cubatureTheta_two_one (sgn : Bool) :
    cubatureTheta sgn 2 1 = (√3 - (if sgn then (1 : ℝ) else -1) * √6) / 3 := by rfl

/-- Evaluation of `cubatureTheta` at `k = 2, j = 2`. -/
@[simp]
theorem cubatureTheta_two_two (sgn : Bool) :
    cubatureTheta sgn 2 2 = (2 * √3 + (if sgn then (1 : ℝ) else -1) * √6) / 6 := by rfl

/-- Symmetry `θ_{k, 2} = θ_{k, 0}` of the degree-5 cubature step increments. -/
theorem cubatureTheta_two_eq_zero (sgn : Bool) (k : Fin 3) :
    cubatureTheta sgn k 2 = cubatureTheta sgn k 0 := by
  fin_cases k <;> rfl

/-- Terminal nodes `(-√3, 0, √3)` of the degree-5 Wiener cubature trajectories at `t = 1`. -/
noncomputable def cubatureTerminalNode : Fin 3 → ℝ :=
  ![-√3, 0, √3]

/-- Definitional unfolding of `cubatureTerminalNode`. -/
theorem cubatureTerminalNode_def : cubatureTerminalNode = ![-√3, 0, √3] := by rfl

/-- First terminal cubature node `cubatureTerminalNode 0 = -√3`. -/
@[simp, grind =]
theorem cubatureTerminalNode_zero : cubatureTerminalNode 0 = -√3 := by rfl

/-- Second terminal cubature node `cubatureTerminalNode 1 = 0`. -/
@[simp, grind =]
theorem cubatureTerminalNode_one : cubatureTerminalNode 1 = 0 := by rfl

/-- Third terminal cubature node `cubatureTerminalNode 2 = √3`. -/
@[simp, grind =]
theorem cubatureTerminalNode_two : cubatureTerminalNode 2 = √3 := by rfl

/-- For each path `k` and sign branch `sgn`, the three increment parameters sum to
`cubatureTerminalNode k`. -/
@[simp]
theorem sum_cubatureTheta (sgn : Bool) (k : Fin 3) :
    ∑ j : Fin 3, cubatureTheta sgn k j = cubatureTerminalNode k := by
  fin_cases k <;> cases sgn <;> simp [Fin.sum_univ_three] <;> ring

/-- Continuous piecewise-linear degree-5 Wiener cubature trajectory on `[0, 1]` for sign branch
`sgn` and path index `k`. -/
noncomputable def cubatureTrajectory (sgn : Bool) (k : Fin 3) : C(unitInterval, ℝ) :=
  ProbabilityTheory.brokenLine 3
    (fun j : ℕ ↦ if hj : j < 3 then cubatureTheta sgn k ⟨j, hj⟩ else 0)

/-- Definitional unfolding of `cubatureTrajectory`. -/
theorem cubatureTrajectory_def (sgn : Bool) (k : Fin 3) :
    cubatureTrajectory sgn k =
      ProbabilityTheory.brokenLine 3
        (fun j : ℕ ↦ if hj : j < 3 then cubatureTheta sgn k ⟨j, hj⟩ else 0) := by rfl

/-- Every cubature trajectory starts at `0` at `t = 0`. -/
@[simp, grind =]
theorem cubatureTrajectory_apply_zero (sgn : Bool) (k : Fin 3) :
    cubatureTrajectory sgn k 0 = 0 := by
  rw [cubatureTrajectory_def, ProbabilityTheory.brokenLine_apply_zero]

/-- Node value of `cubatureTrajectory` at `t = 3⁻¹`. -/
@[simp]
theorem cubatureTrajectory_apply_one_third (sgn : Bool) (k : Fin 3) :
    cubatureTrajectory sgn k ⟨3⁻¹, by norm_num⟩ = cubatureTheta sgn k 0 := by
  rw [cubatureTrajectory_def,
    ProbabilityTheory.brokenLine_of_coe_eq_div (n := 3) (k := 1) (by decide) _ (by norm_num)]
  simp

/-- Node value of `cubatureTrajectory` at `t = 2 / 3`. -/
@[simp]
theorem cubatureTrajectory_apply_two_thirds (sgn : Bool) (k : Fin 3) :
    cubatureTrajectory sgn k ⟨2 / 3, by norm_num⟩ =
      cubatureTheta sgn k 0 + cubatureTheta sgn k 1 := by
  rw [cubatureTrajectory_def,
    ProbabilityTheory.brokenLine_of_coe_eq_div (n := 3) (k := 2) (by decide) _ (by norm_num)]
  simp [Finset.sum_range_succ]

/-- Endpoint collapse: at `t = 1`, `cubatureTrajectory sgn k 1` equals `cubatureTerminalNode k`
independently of `sgn`. -/
@[simp, grind =]
theorem cubatureTrajectory_apply_one (sgn : Bool) (k : Fin 3) :
    cubatureTrajectory sgn k 1 = cubatureTerminalNode k := by
  rw [cubatureTrajectory_def, ProbabilityTheory.brokenLine_apply_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
  simpa [Fin.sum_univ_three, add_assoc] using sum_cubatureTheta sgn k

/-- Node recurrence along the partition `0 < 1 / 3 < 2 / 3 < 1`. -/
theorem cubatureTrajectory_node_succ (sgn : Bool) (k j : Fin 3)
    (h₀ : (j : ℝ) / 3 ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : ((j : ℝ) + 1) / 3 ∈ Set.Icc (0 : ℝ) 1) :
    cubatureTrajectory sgn k ⟨((j : ℝ) + 1) / 3, h₁⟩ =
      cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ + cubatureTheta sgn k j := by
  rw [cubatureTrajectory_def,
    ProbabilityTheory.brokenLine_of_coe_eq_div (n := 3) (k := (j : ℕ) + 1) (by decide) _
      (by push_cast; rfl),
    ProbabilityTheory.brokenLine_of_coe_eq_div (n := 3) (k := (j : ℕ)) (by decide) _
      (by push_cast; rfl),
    Finset.sum_range_succ, dite_eq_left j.isLt]

/-- Piecewise-linear representation of `cubatureTrajectory sgn k` on each subinterval
`[j / 3, (j + 1) / 3]`. -/
theorem cubatureTrajectory_eq_on_subinterval (sgn : Bool) (k j : Fin 3)
    (h₀ : (j : ℝ) / 3 ∈ Set.Icc (0 : ℝ) 1) {t : unitInterval}
    (ht₁ : (j : ℝ) / 3 ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((j : ℝ) + 1) / 3) :
    cubatureTrajectory sgn k t =
      cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ +
        3 * cubatureTheta sgn k j * ((t : ℝ) - (j : ℝ) / 3) := by
  rw [cubatureTrajectory_def,
    ProbabilityTheory.brokenLine_eq_affine_on_subinterval j.isLt _ ht₁ ht₂,
    ProbabilityTheory.brokenLine_of_coe_eq_div (n := 3) (k := (j : ℕ)) (by decide) _
      (t := ⟨(j : ℝ) / 3, h₀⟩) (by push_cast; rfl),
    dite_eq_left j.isLt, smul_eq_mul]
  ring

/-! ### Degree-5 Gaussian and Brownian moment exactness -/

private lemma integral_pow_gaussianReal_zero_one {m : ℕ} (hm : m ≤ 5) :
    ∫ x : ℝ, x ^ m ∂ProbabilityTheory.gaussianReal 0 1 =
      ![1, 0, 1, 0, 3, 0] ⟨m, Nat.lt_succ_of_le hm⟩ := by
  interval_cases m
  · simp
  · simp
  · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [ProbabilityTheory.centralMoment] using h
  · simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  · have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 2
    simpa [ProbabilityTheory.centralMoment] using h

/-- **Degree-5 Gaussian moment exactness**: the three-point cubature rule with weights
`cubatureWeight` and nodes `cubatureTerminalNode` matches all moments of `N(0, 1)` up to
degree `5`. -/
theorem cubature_moment_gaussianReal {m : ℕ} (hm : m ≤ 5) :
    ∑ k : Fin 3, cubatureWeight k * (cubatureTerminalNode k) ^ m =
      ∫ x : ℝ, x ^ m ∂ProbabilityTheory.gaussianReal 0 1 := by
  rw [integral_pow_gaussianReal_zero_one hm, Fin.sum_univ_three]
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  interval_cases m <;> simp <;> nlinarith

/-- **Degree-5 Wiener cubature moment exactness**: for any pre-Brownian motion `B`, the
cubature expectation of `(ω_k(1)) ^ m` equals `E[(B 1) ^ m]` for all `m ≤ 5`. -/
theorem cubature_moment_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (sgn : Bool) {m : ℕ} (hm : m ≤ 5) :
    ∑ k : Fin 3, cubatureWeight k * (cubatureTrajectory sgn k 1) ^ m =
      ∫ ω, (B 1 ω) ^ m ∂P := by
  have hlaw : HasLaw (B 1) (ProbabilityTheory.gaussianReal 0 1) P := by
    simpa using hB.hasLaw_eval 1
  have hint : ∫ ω, (B 1 ω) ^ m ∂P = ∫ x : ℝ, x ^ m ∂ProbabilityTheory.gaussianReal 0 1 := by
    simpa using hlaw.integral_comp (f := fun x : ℝ ↦ x ^ m) (by fun_prop)
  rw [hint, ← cubature_moment_gaussianReal hm]
  simp

/-! ### Stratonovich-cubature ODE and Black--Scholes / Black's trajectories -/

/-- Spot price trajectory along the `k`-th degree-5 cubature path on `[0, 1]`. -/
noncomputable def cubatureTrajectorySpot (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3)
    (t : unitInterval) : ℝ :=
  S₀ * Real.exp ((r - σ ^ 2 / 2) * (t : ℝ) + σ * cubatureTrajectory sgn k t)

/-- Definitional unfolding of `cubatureTrajectorySpot`. -/
theorem cubatureTrajectorySpot_def (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3) (t : unitInterval) :
    cubatureTrajectorySpot S₀ r σ sgn k t =
      S₀ * Real.exp ((r - σ ^ 2 / 2) * (t : ℝ) + σ * cubatureTrajectory sgn k t) := by rfl

/-- Initial value `cubatureTrajectorySpot S₀ r σ sgn k 0 = S₀`. -/
@[simp]
theorem cubatureTrajectorySpot_zero (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3) :
    cubatureTrajectorySpot S₀ r σ sgn k 0 = S₀ := by
  simp [cubatureTrajectorySpot_def]

/-- Terminal collapse of the cubature spot trajectory at `t = 1`, independent of `sgn`. -/
@[simp]
theorem cubatureTrajectorySpot_one (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3) :
    cubatureTrajectorySpot S₀ r σ sgn k 1 =
      S₀ * Real.exp ((r - σ ^ 2 / 2) + σ * cubatureTerminalNode k) := by
  simp [cubatureTrajectorySpot_def]

/-- Continuity of `cubatureTrajectorySpot S₀ r σ sgn k` on `unitInterval`. -/
theorem continuous_cubatureTrajectorySpot (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3) :
    Continuous (cubatureTrajectorySpot S₀ r σ sgn k) := by
  unfold cubatureTrajectorySpot
  fun_prop

/-- Multiplicative increment identity for `cubatureTrajectorySpot` between any two times in
`[0, 1]`. -/
theorem cubatureTrajectorySpot_eq_mul (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3)
    (s t : unitInterval) :
    cubatureTrajectorySpot S₀ r σ sgn k t =
      cubatureTrajectorySpot S₀ r σ sgn k s *
        Real.exp ((r - σ ^ 2 / 2) * ((t : ℝ) - (s : ℝ)) +
          σ * (cubatureTrajectory sgn k t - cubatureTrajectory sgn k s)) := by
  rw [cubatureTrajectorySpot_def, cubatureTrajectorySpot_def, mul_assoc, ← Real.exp_add]
  ring_nf

/-- Stepwise Stratonovich-cubature recurrence across each subinterval `[j / 3, (j + 1) / 3]`. -/
theorem cubatureTrajectorySpot_step (S₀ r σ : ℝ) (sgn : Bool) (k j : Fin 3)
    (h₀ : (j : ℝ) / 3 ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : ((j : ℝ) + 1) / 3 ∈ Set.Icc (0 : ℝ) 1) :
    cubatureTrajectorySpot S₀ r σ sgn k ⟨((j : ℝ) + 1) / 3, h₁⟩ =
      cubatureTrajectorySpot S₀ r σ sgn k ⟨(j : ℝ) / 3, h₀⟩ *
        Real.exp ((r - σ ^ 2 / 2) * (1 / 3) + σ * cubatureTheta sgn k j) := by
  rw [cubatureTrajectorySpot_eq_mul S₀ r σ sgn k ⟨(j : ℝ) / 3, h₀⟩ ⟨((j : ℝ) + 1) / 3, h₁⟩,
    cubatureTrajectory_node_succ sgn k j h₀ h₁]
  ring_nf

/-- On each open subinterval `((j : ℝ) / 3, ((j : ℝ) + 1) / 3)`, the continuous extension of
`cubatureTrajectorySpot` solves the linear ODE `S_k'(t) = ((r - σ² / 2) + 3 σ θ_{k, j}) S_k(t)`. -/
theorem hasDerivAt_cubatureTrajectorySpot (S₀ r σ : ℝ) (sgn : Bool) (k j : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Ioo ((j : ℝ) / 3) (((j : ℝ) + 1) / 3)) :
    HasDerivAt (Set.IccExtend zero_le_one (cubatureTrajectorySpot S₀ r σ sgn k))
      (((r - σ ^ 2 / 2) + σ * 3 * cubatureTheta sgn k j) *
        Set.IccExtend zero_le_one (cubatureTrajectorySpot S₀ r σ sgn k) t) t := by
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) / 3 := by positivity
  have hj_le_one : ((j : ℝ) + 1) / 3 ≤ 1 := by
    have : (j : ℝ) + 1 ≤ 3 := by exact_mod_cast j.isLt
    linarith
  have h₀ : (j : ℝ) / 3 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hj_nonneg, by linarith⟩
  have hsub : Set.Ioo ((j : ℝ) / 3) (((j : ℝ) + 1) / 3) ⊆ unitInterval := fun u hu ↦
    ⟨hj_nonneg.trans hu.1.le, hu.2.le.trans hj_le_one⟩
  let g : ℝ → ℝ := fun u ↦
    S₀ * Real.exp ((r - σ ^ 2 / 2) * u +
      σ * (cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ +
        3 * cubatureTheta sgn k j * (u - (j : ℝ) / 3)))
  have heq : Set.IccExtend zero_le_one (cubatureTrajectorySpot S₀ r σ sgn k) =ᶠ[nhds t] g := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hu_mem : u ∈ unitInterval := hsub hu
    rw [Set.IccExtend_of_mem zero_le_one (cubatureTrajectorySpot S₀ r σ sgn k) hu_mem,
      cubatureTrajectorySpot_def,
      cubatureTrajectory_eq_on_subinterval sgn k j h₀ hu.1.le hu.2.le]
  have hg : HasDerivAt g
      (((r - σ ^ 2 / 2) + σ * 3 * cubatureTheta sgn k j) * g t) t := by
    have hexp_arg : HasDerivAt
        (fun u : ℝ ↦ (r - σ ^ 2 / 2) * u +
          σ * (cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ +
            3 * cubatureTheta sgn k j * (u - (j : ℝ) / 3)))
        ((r - σ ^ 2 / 2) + σ * 3 * cubatureTheta sgn k j) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (r - σ ^ 2 / 2) * u) (r - σ ^ 2 / 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (r - σ ^ 2 / 2)
      have h2 : HasDerivAt
          (fun u : ℝ ↦ σ * (cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ +
            3 * cubatureTheta sgn k j * (u - (j : ℝ) / 3)))
          (σ * (3 * cubatureTheta sgn k j)) t := by
        have h3 : HasDerivAt
            (fun u : ℝ ↦ cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩ +
              3 * cubatureTheta sgn k j * (u - (j : ℝ) / 3))
            (3 * cubatureTheta sgn k j) t := by
          simpa using ((hasDerivAt_id' t).sub_const ((j : ℝ) / 3)).const_mul
            (3 * cubatureTheta sgn k j) |>.const_add (cubatureTrajectory sgn k ⟨(j : ℝ) / 3, h₀⟩)
        exact h3.const_mul σ
      convert h1.add h2 using 1
      ring
    convert (hexp_arg.exp).const_mul S₀ using 1
    ring
  rw [heq.eq_of_nhds]
  exact hg.congr_of_eventuallyEq heq

/-- Time-rescaled terminal spot price at horizon `T` along the `k`-th degree-5 cubature path. -/
noncomputable def cubatureHorizonSpot (S₀ r σ T : ℝ) (k : Fin 3) : ℝ :=
  S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * cubatureTerminalNode k)

/-- Definitional unfolding of `cubatureHorizonSpot`. -/
theorem cubatureHorizonSpot_def (S₀ r σ T : ℝ) (k : Fin 3) :
    cubatureHorizonSpot S₀ r σ T k =
      S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * cubatureTerminalNode k) := by rfl

/-- At zero maturity `T = 0`, `cubatureHorizonSpot S₀ r σ 0 k` equals `S₀`. -/
@[simp]
theorem cubatureHorizonSpot_zero (S₀ r σ : ℝ) (k : Fin 3) :
    cubatureHorizonSpot S₀ r σ 0 k = S₀ := by
  simp [cubatureHorizonSpot_def]

/-- At unit maturity `T = 1`, `cubatureHorizonSpot` agrees with `cubatureTrajectorySpot` at `1`. -/
theorem cubatureHorizonSpot_one_eq (S₀ r σ : ℝ) (sgn : Bool) (k : Fin 3) :
    cubatureHorizonSpot S₀ r σ 1 k = cubatureTrajectorySpot S₀ r σ sgn k 1 := by
  simp [cubatureHorizonSpot_def]

/-- Positivity of `cubatureHorizonSpot` for positive initial spot `S₀ > 0`. -/
theorem cubatureHorizonSpot_pos {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ T : ℝ) (k : Fin 3) :
    0 < cubatureHorizonSpot S₀ r σ T k := by
  rw [cubatureHorizonSpot_def]
  positivity

/-- Time-rescaled Black's model forward rate at horizon `T` along the `k`-th degree-5 cubature
path. -/
noncomputable def cubatureHorizonForward (F₀ σ T : ℝ) (k : Fin 3) : ℝ :=
  F₀ * Real.exp (-(σ ^ 2 / 2) * T + σ * Real.sqrt T * cubatureTerminalNode k)

/-- Definitional unfolding of `cubatureHorizonForward`. -/
theorem cubatureHorizonForward_def (F₀ σ T : ℝ) (k : Fin 3) :
    cubatureHorizonForward F₀ σ T k =
      F₀ * Real.exp (-(σ ^ 2 / 2) * T + σ * Real.sqrt T * cubatureTerminalNode k) := by rfl

/-- Black's model forward trajectory coincides with the zero-drift Black--Scholes spot
trajectory. -/
theorem cubatureHorizonForward_eq (F₀ σ T : ℝ) (k : Fin 3) :
    cubatureHorizonForward F₀ σ T k = cubatureHorizonSpot F₀ 0 σ T k := by
  simp [cubatureHorizonForward_def, cubatureHorizonSpot_def]

/-! ### One-step cubature option pricing and analytical formulas -/

/-- One-step degree-5 cubature European call option price. -/
noncomputable def cubatureEuropeanCallPrice (S₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ k : Fin 3, cubatureWeight k * ProbabilityTheory.callPayoff K (cubatureHorizonSpot S₀ r σ T k)

/-- Definitional unfolding of `cubatureEuropeanCallPrice`. -/
theorem cubatureEuropeanCallPrice_def (S₀ r σ T K : ℝ) :
    cubatureEuropeanCallPrice S₀ r σ T K =
      Real.exp (-r * T) *
        ∑ k : Fin 3, cubatureWeight k *
          ProbabilityTheory.callPayoff K (cubatureHorizonSpot S₀ r σ T k) := by rfl

/-- Nonnegativity of `cubatureEuropeanCallPrice`. -/
theorem cubatureEuropeanCallPrice_nonneg (S₀ r σ T K : ℝ) :
    0 ≤ cubatureEuropeanCallPrice S₀ r σ T K := by
  rw [cubatureEuropeanCallPrice_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (cubatureWeight_nonneg k) (ProbabilityTheory.callPayoff_nonneg _ _)

/-- One-step degree-5 cubature European put option price. -/
noncomputable def cubatureEuropeanPutPrice (S₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ k : Fin 3, cubatureWeight k * ProbabilityTheory.callPayoff (cubatureHorizonSpot S₀ r σ T k) K

/-- Definitional unfolding of `cubatureEuropeanPutPrice`. -/
theorem cubatureEuropeanPutPrice_def (S₀ r σ T K : ℝ) :
    cubatureEuropeanPutPrice S₀ r σ T K =
      Real.exp (-r * T) *
        ∑ k : Fin 3, cubatureWeight k *
          ProbabilityTheory.callPayoff (cubatureHorizonSpot S₀ r σ T k) K := by rfl

/-- Nonnegativity of `cubatureEuropeanPutPrice`. -/
theorem cubatureEuropeanPutPrice_nonneg (S₀ r σ T K : ℝ) :
    0 ≤ cubatureEuropeanPutPrice S₀ r σ T K := by
  rw [cubatureEuropeanPutPrice_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (cubatureWeight_nonneg k) (ProbabilityTheory.callPayoff_nonneg _ _)

private lemma callPayoff_sub_putPayoff (x K : ℝ) :
    ProbabilityTheory.callPayoff K x - ProbabilityTheory.callPayoff x K = x - K := by
  simp only [ProbabilityTheory.callPayoff_apply]
  rcases le_total x K with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- Put--call parity for the one-step degree-5 cubature European option prices. -/
theorem cubatureEuropean_put_call_parity (S₀ r σ T K : ℝ) :
    cubatureEuropeanCallPrice S₀ r σ T K - cubatureEuropeanPutPrice S₀ r σ T K =
      Real.exp (-r * T) * (∑ k : Fin 3, cubatureWeight k * cubatureHorizonSpot S₀ r σ T k - K) := by
  rw [cubatureEuropeanCallPrice_def, cubatureEuropeanPutPrice_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  simp_rw [← mul_sub, callPayoff_sub_putPayoff, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_cubatureWeight, one_mul]

/-- One-step degree-5 cubature futures call option price in Black's model. -/
noncomputable def cubatureFuturesCallPrice (F₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ k : Fin 3,
      cubatureWeight k * ProbabilityTheory.callPayoff K (cubatureHorizonForward F₀ σ T k)

/-- Definitional unfolding of `cubatureFuturesCallPrice`. -/
theorem cubatureFuturesCallPrice_def (F₀ r σ T K : ℝ) :
    cubatureFuturesCallPrice F₀ r σ T K =
      Real.exp (-r * T) *
        ∑ k : Fin 3,
          cubatureWeight k * ProbabilityTheory.callPayoff K (cubatureHorizonForward F₀ σ T k) := by
  rfl

/-- Nonnegativity of `cubatureFuturesCallPrice`. -/
theorem cubatureFuturesCallPrice_nonneg (F₀ r σ T K : ℝ) :
    0 ≤ cubatureFuturesCallPrice F₀ r σ T K := by
  rw [cubatureFuturesCallPrice_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (cubatureWeight_nonneg k) (ProbabilityTheory.callPayoff_nonneg _ _)

/-- One-step degree-5 cubature futures put option price in Black's model. -/
noncomputable def cubatureFuturesPutPrice (F₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ k : Fin 3,
      cubatureWeight k * ProbabilityTheory.callPayoff (cubatureHorizonForward F₀ σ T k) K

/-- Definitional unfolding of `cubatureFuturesPutPrice`. -/
theorem cubatureFuturesPutPrice_def (F₀ r σ T K : ℝ) :
    cubatureFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) *
        ∑ k : Fin 3,
          cubatureWeight k * ProbabilityTheory.callPayoff (cubatureHorizonForward F₀ σ T k) K := by
  rfl

/-- Nonnegativity of `cubatureFuturesPutPrice`. -/
theorem cubatureFuturesPutPrice_nonneg (F₀ r σ T K : ℝ) :
    0 ≤ cubatureFuturesPutPrice F₀ r σ T K := by
  rw [cubatureFuturesPutPrice_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (cubatureWeight_nonneg k) (ProbabilityTheory.callPayoff_nonneg _ _)

/-- Relation between Black's model cubature futures call price and zero-rate European call price. -/
theorem cubatureFuturesCallPrice_eq_discounted_zero_rate (F₀ r σ T K : ℝ) :
    cubatureFuturesCallPrice F₀ r σ T K =
      Real.exp (-r * T) * cubatureEuropeanCallPrice F₀ 0 σ T K := by
  simp [cubatureFuturesCallPrice_def, cubatureEuropeanCallPrice_def, cubatureHorizonForward_eq]

/-- Relation between Black's model cubature futures put price and zero-rate European put price. -/
theorem cubatureFuturesPutPrice_eq_discounted_zero_rate (F₀ r σ T K : ℝ) :
    cubatureFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) * cubatureEuropeanPutPrice F₀ 0 σ T K := by
  simp [cubatureFuturesPutPrice_def, cubatureEuropeanPutPrice_def, cubatureHorizonForward_eq]

/-- Put--call parity for the one-step degree-5 cubature futures option prices in Black's model. -/
theorem cubatureFutures_put_call_parity (F₀ r σ T K : ℝ) :
    cubatureFuturesCallPrice F₀ r σ T K - cubatureFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) *
        (∑ k : Fin 3, cubatureWeight k * cubatureHorizonForward F₀ σ T k - K) := by
  simp_rw [cubatureFuturesCallPrice_eq_discounted_zero_rate,
    cubatureFuturesPutPrice_eq_discounted_zero_rate, cubatureHorizonForward_eq, ← mul_sub,
    cubatureEuropean_put_call_parity]
  simp

/-- For positive parameters `S₀, K, σ, T > 0`, `TauCeti.BlackScholes.callPrice` equals the
discounted risk-neutral expected `ProbabilityTheory.callPayoff` under geometric Brownian motion. -/
theorem blackScholes_callPrice_eq_discounted_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    {S₀ r σ T K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    TauCeti.BlackScholes.callPrice S₀ r σ K T =
      Real.exp (-r * T) *
        ∫ ω, ProbabilityTheory.callPayoff K
          (TauCeti.Probability.geometricBrownianMotion S₀ r σ B ⟨T, hT.le⟩ ω) ∂P := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  have hT_pos : (0 : ℝ≥0) < T_nn := Subtype.mk_lt_mk.mpr hT
  have hT_coe : (T_nn : ℝ) = T := by rfl
  have h := hB.callPrice_eq_integral_geometricBrownianMotion (r := r) hS₀ hσ hK hT_pos
  rw [hT_coe] at h
  simpa only [ProbabilityTheory.callPayoff_apply, posPart_def] using h

/-- For positive parameters `S₀, K, σ, T > 0`, `TauCeti.BlackScholes.putPrice` equals the
discounted risk-neutral expected `ProbabilityTheory.callPayoff` under geometric Brownian motion. -/
theorem blackScholes_putPrice_eq_discounted_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    {S₀ r σ T K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    TauCeti.BlackScholes.putPrice S₀ r σ K T =
      Real.exp (-r * T) *
        ∫ ω, ProbabilityTheory.callPayoff
          (TauCeti.Probability.geometricBrownianMotion S₀ r σ B ⟨T, hT.le⟩ ω) K ∂P := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  have hT_pos : (0 : ℝ≥0) < T_nn := Subtype.mk_lt_mk.mpr hT
  have hT_coe : (T_nn : ℝ) = T := by rfl
  have h := hB.putPrice_eq_integral_geometricBrownianMotion (r := r) hS₀ hσ hK hT_pos
  rw [hT_coe] at h
  simpa only [ProbabilityTheory.callPayoff_apply, posPart_def] using h

/-- Analytical Black's model futures call option price `e^{-r T} (F₀ Φ(d₁) - K Φ(d₂))`,
defined via `TauCeti.BlackScholes.callPrice` at zero drift. -/
noncomputable def blackFuturesCallPrice (F₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) * TauCeti.BlackScholes.callPrice F₀ 0 σ K T

/-- Definitional unfolding of `blackFuturesCallPrice`. -/
theorem blackFuturesCallPrice_def (F₀ r σ T K : ℝ) :
    blackFuturesCallPrice F₀ r σ T K =
      Real.exp (-r * T) * TauCeti.BlackScholes.callPrice F₀ 0 σ K T := by rfl

/-- Explicit Black-76 analytical formula for `blackFuturesCallPrice`. -/
theorem blackFuturesCallPrice_eq_formula (F₀ r σ T K : ℝ) :
    blackFuturesCallPrice F₀ r σ T K =
      let Φ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      let d₁ := (Real.log (F₀ / K) + (σ ^ 2 / 2) * T) / (σ * Real.sqrt T)
      let d₂ := d₁ - σ * Real.sqrt T
      Real.exp (-r * T) * (F₀ * Φ d₁ - K * Φ d₂) := by
  simp [blackFuturesCallPrice_def, TauCeti.BlackScholes.callPrice_def,
    TauCeti.BlackScholes.dPlus_def, TauCeti.BlackScholes.dMinus_def]

/-- Analytical Black's model futures put option price `e^{-r T} (K Φ(-d₂) - F₀ Φ(-d₁))`,
defined via `TauCeti.BlackScholes.putPrice` at zero drift. -/
noncomputable def blackFuturesPutPrice (F₀ r σ T K : ℝ) : ℝ :=
  Real.exp (-r * T) * TauCeti.BlackScholes.putPrice F₀ 0 σ K T

/-- Definitional unfolding of `blackFuturesPutPrice`. -/
theorem blackFuturesPutPrice_def (F₀ r σ T K : ℝ) :
    blackFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) * TauCeti.BlackScholes.putPrice F₀ 0 σ K T := by rfl

/-- Explicit Black-76 analytical formula for `blackFuturesPutPrice`. -/
theorem blackFuturesPutPrice_eq_formula (F₀ r σ T K : ℝ) :
    blackFuturesPutPrice F₀ r σ T K =
      let Φ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      let d₁ := (Real.log (F₀ / K) + (σ ^ 2 / 2) * T) / (σ * Real.sqrt T)
      let d₂ := d₁ - σ * Real.sqrt T
      Real.exp (-r * T) * (K * Φ (-d₂) - F₀ * Φ (-d₁)) := by
  simp [blackFuturesPutPrice_def, TauCeti.BlackScholes.putPrice_def,
    TauCeti.BlackScholes.dPlus_def, TauCeti.BlackScholes.dMinus_def]

/-- Zero-rate (`r = 0`) specialization of `blackFuturesCallPrice`. -/
theorem blackFuturesCallPrice_zero_rate (F₀ σ T K : ℝ) :
    blackFuturesCallPrice F₀ 0 σ T K = TauCeti.BlackScholes.callPrice F₀ 0 σ K T := by
  simp [blackFuturesCallPrice_def]

/-- Zero-rate (`r = 0`) specialization of `blackFuturesPutPrice`. -/
theorem blackFuturesPutPrice_zero_rate (F₀ σ T K : ℝ) :
    blackFuturesPutPrice F₀ 0 σ T K = TauCeti.BlackScholes.putPrice F₀ 0 σ K T := by
  simp [blackFuturesPutPrice_def]

/-- For positive parameters `F₀, K, σ, T > 0`, `blackFuturesCallPrice` equals the discounted
risk-neutral expected call payoff of the zero-drift geometric Brownian motion. -/
theorem blackFuturesCallPrice_eq_discounted_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    {F₀ r σ T K : ℝ} (hF₀ : 0 < F₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    blackFuturesCallPrice F₀ r σ T K =
      Real.exp (-r * T) *
        ∫ ω, ProbabilityTheory.callPayoff K
          (TauCeti.Probability.geometricBrownianMotion F₀ 0 σ B ⟨T, hT.le⟩ ω) ∂P := by
  rw [blackFuturesCallPrice_def,
    blackScholes_callPrice_eq_discounted_integral hB hF₀ hK hσ hT]
  simp

/-- For positive parameters `F₀, K, σ, T > 0`, `blackFuturesPutPrice` equals the discounted
risk-neutral expected put payoff of the zero-drift geometric Brownian motion. -/
theorem blackFuturesPutPrice_eq_discounted_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    {F₀ r σ T K : ℝ} (hF₀ : 0 < F₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    blackFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) *
        ∫ ω, ProbabilityTheory.callPayoff
          (TauCeti.Probability.geometricBrownianMotion F₀ 0 σ B ⟨T, hT.le⟩ ω) K ∂P := by
  rw [blackFuturesPutPrice_def,
    blackScholes_putPrice_eq_discounted_integral hB hF₀ hK hσ hT]
  simp

/-- Analytical Black's model futures put--call parity `C_F - P_F = e^{-r T} (F₀ - K)`. -/
theorem blackFutures_put_call_parity (F₀ r σ T K : ℝ) :
    blackFuturesCallPrice F₀ r σ T K - blackFuturesPutPrice F₀ r σ T K =
      Real.exp (-r * T) * (F₀ - K) := by
  rw [blackFuturesCallPrice_def, blackFuturesPutPrice_def, ← mul_sub,
    TauCeti.BlackScholes.callPrice_sub_putPrice]
  simp

end Papers.arxiv_2204_10692
