module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09350.IntraPairConcavity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Section III-B: Successive Convex Approximation for Power and WPT Time Allocation

Formalization of subproblem $\mathbf{P3}$ (`equP3`), the difference-of-logarithms throughput
decomposition (`equPT3`), the base-2 logarithmic tangent minorizer (eq. (30)), the printed SCA
surrogate subproblem $\mathbf{P4}$ (`equPT4`), and the repaired $(T - \tau)$-scaled SCA variant
together with Algorithm 2 monotonicity (`arXiv:2204.09350v1`, Section III-B).

## Main declarations

* `Papers.arxiv_2204_09350.IsFeasibleP3`, `Papers.arxiv_2204_09350.IsOptimalP3`,
  `Papers.arxiv_2204_09350.IsFeasibleP1.to_isFeasibleP3`,
  `Papers.arxiv_2204_09350.isFeasibleP1_iff_isFeasibleP3_and`: feasibility and optimality
  predicates for subproblem $\mathbf{P3}$ and exact decomposition of $\mathbf{P1}$ feasibility.
* `Papers.arxiv_2204_09350.sumThroughput_eq_diff_of_logs`,
  `Papers.arxiv_2204_09350.energyEfficiency_eq_diff_of_logs`,
  `Papers.arxiv_2204_09350.neg_log2_ceInterference_ge`,
  `Papers.arxiv_2204_09350.neg_log2_ceInterference_eq_iff`: difference-of-logarithms throughput
  identity (`equPT3`) and base-2 logarithmic tangent lower bound with exact equality
  characterization (eq. (30)).
* `Papers.arxiv_2204_09350.scaMajorantP4`, `Papers.arxiv_2204_09350.scaMinorantP4`,
  `Papers.arxiv_2204_09350.IsOptimalP4`, `Papers.arxiv_2204_09350.scaMinorantP4_self`,
  `Papers.arxiv_2204_09350.energyEfficiency_ge_scaMinorantP4_of_tau_eq`,
  `Papers.arxiv_2204_09350.algorithm2Step_mono_ee_of_tau_eq`: printed SCA objective (`equPT4`),
  self-touching identity, and monotonicity when $\tau = \tau_{\mathrm{ref}}$.
* `Papers.arxiv_2204_09350.scaMajorantP4Exact`, `Papers.arxiv_2204_09350.scaMinorantP4Exact`,
  `Papers.arxiv_2204_09350.IsOptimalP4Exact`,
  `Papers.arxiv_2204_09350.energyEfficiency_ge_scaMinorantP4Exact`,
  `Papers.arxiv_2204_09350.algorithm2StepExact_mono_ee`: repaired $(T - \tau)$-scaled SCA
  surrogate and unconditional monotonicity across both $p$ and $\tau$.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-B (`ll. 640–667`, `equP3`, `equPT3`): `IsFeasibleP3`, `IsOptimalP3`,
    `sumThroughput_eq_diff_of_logs`, `energyEfficiency_eq_diff_of_logs`.
  * Section III-B (`ll. 668–680`, eq. (30)): `neg_log2_ceInterference_ge`,
    `neg_log2_ceInterference_eq_iff`.
  * Section III-B & Appendix C (`ll. 681–723`, `ll. 1174–1187`, eq. (31), `equPT4`, Algorithm 2,
    `EQ:AP4-2`): `scaMajorantP4`, `scaMinorantP4`, `IsOptimalP4`, `scaMinorantP4Exact`,
    `algorithm2StepExact_mono_ee`.

## Formalization Notes

See `Papers/arxiv_2204_09350/PowerTimeErrata.lean` for the counterexamples demonstrating that
freezing $(T - \tau[j])$ in the third and fourth sums of `equPT4` violates eq. (31) and
`EQ:AP4-2` step `(b)`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section ProblemP3AndDecomposition

/-- Feasibility predicate for the WPT time and inter-pair power allocation subproblem
$\mathbf{P3}$ (`equP3`, constraints `C1`–`C4` and `C8`). -/
def IsFeasibleP3 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧
    (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
    (0 ≤ τ ∧ τ < net.cycleTime) ∧
    (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
    (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
    (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsFeasibleP3`. -/
theorem isFeasibleP3_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    IsFeasibleP3 net x₀ y₀ wPU q α p τ =
      ((∀ n, 0 ≤ p n) ∧
        (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
        (0 ≤ τ ∧ τ < net.cycleTime) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower)) :=
  rfl

@[simp, grind =]
theorem isFeasibleP3_iff (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    IsFeasibleP3 net x₀ y₀ wPU q α p τ ↔
      (∀ n, 0 ≤ p n) ∧
        (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
        (0 ≤ τ ∧ τ < net.cycleTime) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower) :=
  Iff.rfl

/-- Global optimality predicate for subproblem $\mathbf{P3}$ (`equP3`). -/
def IsOptimalP3 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : Prop :=
  IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
    ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
      energyEfficiency net x₀ y₀ τ' wPU q p' α ≤ energyEfficiency net x₀ y₀ τ wPU q p α

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP3`. -/
theorem isOptimalP3_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    IsOptimalP3 net x₀ y₀ wPU q α p τ =
      (IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
        ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
          energyEfficiency net x₀ y₀ τ' wPU q p' α ≤
            energyEfficiency net x₀ y₀ τ wPU q p α) :=
  rfl

/-- Projection of $\mathbf{P1}$ feasibility onto the $(p, \tau)$-subproblem $\mathbf{P3}$. -/
theorem IsFeasibleP1.to_isFeasibleP3 {net : NomaNetwork} {x₀ y₀ τ : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p : Fin net.numPairs → ℝ} {α : Fin net.numPairs → Fin 2 → ℝ}
    (h : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    IsFeasibleP3 net x₀ y₀ wPU q α p τ := by
  rcases h with ⟨hp, hpt, htau, hcc, hce, _, _, _, _, _, hpac⟩
  exact ⟨hp, hpt, htau, hcc, hce, hpac⟩

/-- Exact equivalence between joint $\mathbf{P1}$ feasibility and $\mathbf{P3}$ feasibility
combined with the UAV placement box and intra-pair NOMA simplex constraints. -/
theorem isFeasibleP1_iff_isFeasibleP3_and (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsFeasibleP1 net x₀ y₀ τ wPU q p α ↔
      IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
        (net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧
        (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax) ∧
        (∀ n k, 0 ≤ α n k) ∧
        (∀ n, α n 0 + α n 1 = 1) ∧
        (∀ n, α n 0 ≤ α n 1) := by
  rw [isFeasibleP1_def, isFeasibleP3_def]
  tauto

/-- Difference-of-logarithms throughput decomposition (`equPT3` numerator): for nonnegative pair
powers and allocation coefficients,
$$R_{\mathrm{sum}} = (T - \tau) B \sum_{n=1}^N \Big( \log_2(1 + \alpha_{n,0} p_n |h_{n,0}|^2)
  + \log_2(1 + \alpha_{n,0} p_n |h_{n,1}|^2 + \alpha_{n,1} p_n |h_{n,1}|^2)
  - \log_2(1 + \alpha_{n,0} p_n |h_{n,1}|^2) \Big).$$ -/
theorem sumThroughput_eq_diff_of_logs (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k) :
    sumThroughput net x₀ y₀ τ q p α =
      (net.cycleTime - τ) * net.bandwidth *
        ∑ n : Fin net.numPairs,
          (Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) +
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) -
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1)) := by
  rw [sumThroughput_apply, Finset.mul_sum]
  have hterm : ∀ n : Fin net.numPairs,
      (net.cycleTime - τ) *
          (userRate net.bandwidth (ccSnr net x₀ y₀ q p α n) +
            userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) =
        (net.cycleTime - τ) * net.bandwidth *
          (Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) +
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) -
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1)) := by
    intro n
    rw [userRate_apply, userRate_apply, ccSnr_apply, ceSinr_apply,
      ← beamformedGain_apply net x₀ y₀ q n 0, ← beamformedGain_apply net x₀ y₀ q n 1]
    have hg1 : 0 ≤ beamformedGain net x₀ y₀ q n 1 := beamformedGain_nonneg net x₀ y₀ q n 1
    have hx : 0 ≤ α n 0 * p n := mul_nonneg (hα n 0) (hp n)
    have hy : 0 ≤ α n 1 * p n := mul_nonneg (hα n 1) (hp n)
    have hlog := log_one_add_mul_div_eq hg1 hx hy
    rw [show beamformedGain net x₀ y₀ q n 1 * (α n 1 * p n) =
        α n 1 * p n * beamformedGain net x₀ y₀ q n 1 by ring,
      show beamformedGain net x₀ y₀ q n 1 * (α n 0 * p n) =
        α n 0 * p n * beamformedGain net x₀ y₀ q n 1 by ring] at hlog
    rw [Real.logb, Real.logb, Real.logb, Real.logb, hlog]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Difference-of-logarithms decomposition of system energy efficiency (`equPT3`). -/
theorem energyEfficiency_eq_diff_of_logs (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k) :
    energyEfficiency net x₀ y₀ τ wPU q p α =
      ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU := by
  rw [energyEfficiency_apply, sumThroughput_eq_diff_of_logs net x₀ y₀ τ q p α hp hα,
    Finset.mul_sum, Finset.sum_div]
  have hterm : ∀ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
          (Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) +
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) -
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1)) /
          totalEnergy net x₀ y₀ τ wPU =
        (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
          totalEnergy net x₀ y₀ τ wPU +
        (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
          totalEnergy net x₀ y₀ τ wPU -
        (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) /
          totalEnergy net x₀ y₀ τ wPU := by
    intro n
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- First-order base-2 logarithmic tangent lower bound (eq. (30)): for nonnegative
$p_{\mathrm{ref},n}$, $p_n$, and $\alpha_{n,0}$,
$$-\log_2(1 + \alpha_{n,0} p_n |h_{n,1}|^2) \ge -\log_2(1 + \alpha_{n,0} p_{\mathrm{ref},n}
  |h_{n,1}|^2) - \frac{\alpha_{n,0} |h_{n,1}|^2}{\ln 2 \cdot (1 + \alpha_{n,0} p_{\mathrm{ref},n}
  |h_{n,1}|^2)} (p_n - p_{\mathrm{ref},n}).$$ -/
theorem neg_log2_ceInterference_ge (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ) (pRef p : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (hα : 0 ≤ α n 0) (hpRef : 0 ≤ pRef n) (hp : 0 ≤ p n) :
    -Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) ≥
      -Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) -
        α n 0 * beamformedGain net x₀ y₀ q n 1 /
          (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
          (p n - pRef n) := by
  set g₁ := beamformedGain net x₀ y₀ q n 1
  have hg₁ : 0 ≤ g₁ := beamformedGain_nonneg net x₀ y₀ q n 1
  have hu : -1 < α n 0 * p n * g₁ := by
    have h : 0 ≤ α n 0 * p n * g₁ := by positivity
    linarith
  have hu₀ : -1 < α n 0 * pRef n * g₁ := by
    have h : 0 ≤ α n 0 * pRef n * g₁ := by positivity
    linarith
  have hge := neg_log2_one_add_ge hu hu₀
  rw [Real.logb, Real.logb, ← neg_div, ← neg_div]
  have hdiff : (α n 0 * p n * g₁ - α n 0 * pRef n * g₁) /
      (Real.log 2 * (1 + α n 0 * pRef n * g₁)) =
      α n 0 * g₁ / (Real.log 2 * (1 + α n 0 * pRef n * g₁)) * (p n - pRef n) := by
    ring
  linarith

/-- Exact equality characterization in eq. (30)
(`Papers.arxiv_2204_09350.neg_log2_ceInterference_ge`) when $\alpha_{n,0} > 0$ and
$|h_{n,1}|^2 > 0$. -/
theorem neg_log2_ceInterference_eq_iff (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ) (pRef p : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (hα : 0 < α n 0) (hg : 0 < beamformedGain net x₀ y₀ q n 1)
    (hpRef : 0 ≤ pRef n) (hp : 0 ≤ p n) :
    -Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) =
        -Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) -
          α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            (p n - pRef n) ↔
      p n = pRef n := by
  set g₁ := beamformedGain net x₀ y₀ q n 1
  have hu : -1 < α n 0 * p n * g₁ := by
    have h : 0 ≤ α n 0 * p n * g₁ := by positivity
    linarith
  have hu₀ : -1 < α n 0 * pRef n * g₁ := by
    have h : 0 ≤ α n 0 * pRef n * g₁ := by positivity
    linarith
  have heq := neg_log2_one_add_eq_iff hu hu₀
  have hdiff : (α n 0 * p n * g₁ - α n 0 * pRef n * g₁) /
      (Real.log 2 * (1 + α n 0 * pRef n * g₁)) =
      α n 0 * g₁ / (Real.log 2 * (1 + α n 0 * pRef n * g₁)) * (p n - pRef n) := by
    ring
  rw [Real.logb, Real.logb, ← neg_div, ← neg_div, ← hdiff, heq]
  have hag : α n 0 * g₁ ≠ 0 := (mul_pos hα hg).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmul : (p n - pRef n) * (α n 0 * g₁) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hsub | h0
  · exact sub_eq_zero.mp hsub
  · exact absurd h0 hag

end ProblemP3AndDecomposition

section PrintedSCAAndRepairedVariant

/-- Printed objective function of subproblem $\mathbf{P4}$ (`equPT4`) around reference point
$(p_{\mathrm{ref}}, \tau_{\mathrm{ref}})$, which keeps $(T - \tau_{\mathrm{ref}})$ in the
third and fourth sums while varying $(T - \tau)$ in the first two sums. -/
noncomputable def scaMajorantP4 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : ℝ :=
  -∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
        totalEnergy net x₀ y₀ τ wPU -
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
          α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU +
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τRef) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU +
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τRef) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
        (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
        ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU)

/-- Definitional equation for `Papers.arxiv_2204_09350.scaMajorantP4`. -/
theorem scaMajorantP4_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ =
      -∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU) :=
  rfl

/-- Negated printed SCA objective `scaMinorantP4 = -scaMajorantP4` corresponding to the EE lower
bound expression in eq. (31) and `EQ:AP4-2`. -/
noncomputable def scaMinorantP4 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : ℝ :=
  -scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ

/-- Definitional equation for `Papers.arxiv_2204_09350.scaMinorantP4`. -/
theorem scaMinorantP4_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMinorantP4 net x₀ y₀ wPU q α pRef τRef p τ =
      -scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ :=
  rfl

@[simp]
theorem neg_scaMinorantP4 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    -scaMinorantP4 net x₀ y₀ wPU q α pRef τRef p τ =
      scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ :=
  neg_neg _

/-- Expanded formula for `Papers.arxiv_2204_09350.scaMinorantP4`. -/
theorem scaMinorantP4_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMinorantP4 net x₀ y₀ wPU q α pRef τRef p τ =
      ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU) := by
  rw [scaMinorantP4_def, scaMajorantP4_def]
  ring

/-- Global optimality predicate for the printed SCA subproblem $\mathbf{P4}$ (`equPT4`). -/
def IsOptimalP4 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : Prop :=
  IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
    ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
      scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ ≤
        scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p' τ'

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP4`. -/
theorem isOptimalP4_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    IsOptimalP4 net x₀ y₀ wPU q α pRef τRef p τ =
      (IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
        ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
          scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p τ ≤
            scaMajorantP4 net x₀ y₀ wPU q α pRef τRef p' τ') :=
  rfl

/-- Self-touching identity: at $(p, \tau) = (p_{\mathrm{ref}}, \tau_{\mathrm{ref}})$,
`scaMinorantP4` agrees with the exact energy efficiency $\Xi_{\mathrm{EE}}$. -/
@[simp]
theorem scaMinorantP4_self (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (hp : ∀ n, 0 ≤ pRef n) (hα : ∀ n k, 0 ≤ α n k) :
    scaMinorantP4 net x₀ y₀ wPU q α pRef τRef pRef τRef =
      energyEfficiency net x₀ y₀ τRef wPU q pRef α := by
  rw [scaMinorantP4_apply, energyEfficiency_eq_diff_of_logs net x₀ y₀ τRef wPU q pRef α hp hα]
  simp

/-- Repaired lower-bound inequality when $\tau = \tau_{\mathrm{ref}}$: for fixed WPT time
$\tau = \tau_{\mathrm{ref}} \in [0, T)$, `scaMinorantP4` is a global minorizer of
$\Xi_{\mathrm{EE}}$ with respect to $p \ge 0$. -/
theorem energyEfficiency_ge_scaMinorantP4_of_tau_eq (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τ : ℝ) (p : Fin net.numPairs → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpRef : ∀ n, 0 ≤ pRef n) (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k) :
    scaMinorantP4 net x₀ y₀ wPU q α pRef τ p τ ≤
      energyEfficiency net x₀ y₀ τ wPU q p α := by
  rw [scaMinorantP4_apply, energyEfficiency_eq_diff_of_logs net x₀ y₀ τ wPU q p α hp hα]
  have hE : 0 < totalEnergy net x₀ y₀ τ wPU := totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT
  have hTτ : 0 ≤ net.cycleTime - τ := (sub_pos.mpr hτT).le
  have hB : 0 ≤ net.bandwidth := net.bandwidth_pos.le
  have hterm : ∀ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) /
          totalEnergy net x₀ y₀ τ wPU ≤
        (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
          (net.cycleTime - τ) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU) := by
    intro n
    have hge := neg_log2_ceInterference_ge net x₀ y₀ q α pRef p n (hα n 0) (hpRef n) (hp n)
    have hle : Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) ≤
        Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) +
          α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            (p n - pRef n) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg hTτ hB)
    have hdiv := div_le_div_of_nonneg_right hmul hE.le
    have hid : ((net.cycleTime - τ) * net.bandwidth *
        (Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) +
          α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            (p n - pRef n))) / totalEnergy net x₀ y₀ τ wPU =
        (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
          (net.cycleTime - τ) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU) := by
      ring
    linarith
  have hsum : ∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) /
          totalEnergy net x₀ y₀ τ wPU ≤
      ∑ n : Fin net.numPairs,
        ((net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
          (net.cycleTime - τ) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU)) :=
    Finset.sum_le_sum fun n _ ↦ hterm n
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Repaired Algorithm 2 monotonicity when $\tau$ is held fixed ($\tau = \tau_{\mathrm{ref}}$). -/
theorem algorithm2Step_mono_ee_of_tau_eq (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef p : Fin net.numPairs → ℝ) (τ : ℝ)
    (hα : ∀ n k, 0 ≤ α n k)
    (hRef : IsFeasibleP3 net x₀ y₀ wPU q α pRef τ)
    (hp : IsFeasibleP3 net x₀ y₀ wPU q α p τ)
    (hmin : scaMajorantP4 net x₀ y₀ wPU q α pRef τ p τ ≤
      scaMajorantP4 net x₀ y₀ wPU q α pRef τ pRef τ) :
    energyEfficiency net x₀ y₀ τ wPU q pRef α ≤
      energyEfficiency net x₀ y₀ τ wPU q p α := by
  have hself : energyEfficiency net x₀ y₀ τ wPU q pRef α =
      scaMinorantP4 net x₀ y₀ wPU q α pRef τ pRef τ :=
    (scaMinorantP4_self net x₀ y₀ wPU q α pRef τ hRef.1 hα).symm
  have hstep : scaMinorantP4 net x₀ y₀ wPU q α pRef τ pRef τ ≤
      scaMinorantP4 net x₀ y₀ wPU q α pRef τ p τ := by
    rw [scaMinorantP4_def, scaMinorantP4_def]
    exact neg_le_neg hmin
  have hlb := energyEfficiency_ge_scaMinorantP4_of_tau_eq net x₀ y₀ wPU q α pRef τ p
    hp.2.2.1.1 hp.2.2.1.2 hRef.1 hp.1 hα
  exact hself.trans_le (hstep.trans hlb)

/-- Exact $(T - \tau)$-scaled SCA majorant for $\mathbf{P4}$, retaining $(T - \tau)$ in all
four sums so that the tangent minorizer inequality holds globally across both $p$ and $\tau$. -/
noncomputable def scaMajorantP4Exact (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : ℝ :=
  -∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
        totalEnergy net x₀ y₀ τ wPU -
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
          α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU +
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU +
    ∑ n : Fin net.numPairs,
      (net.cycleTime - τ) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
        (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
        ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU)

/-- Definitional equation for `Papers.arxiv_2204_09350.scaMajorantP4Exact`. -/
theorem scaMajorantP4Exact_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ =
      -∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
              α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth *
            Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
            totalEnergy net x₀ y₀ τ wPU +
        ∑ n : Fin net.numPairs,
          (net.cycleTime - τ) * net.bandwidth * α n 0 * beamformedGain net x₀ y₀ q n 1 /
            (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) *
            ((p n - pRef n) / totalEnergy net x₀ y₀ τ wPU) :=
  rfl

/-- Negation `scaMinorantP4Exact = -scaMajorantP4Exact` of the exact $(T - \tau)$-scaled
surrogate. -/
noncomputable def scaMinorantP4Exact (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : ℝ :=
  -scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ

/-- Definitional equation for `Papers.arxiv_2204_09350.scaMinorantP4Exact`. -/
theorem scaMinorantP4Exact_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ =
      -scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ :=
  rfl

@[simp]
theorem neg_scaMinorantP4Exact (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    -scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ =
      scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ :=
  neg_neg _

/-- Exact equality `scaMinorantP4Exact ... pRef p τ = scaMinorantP4 ... pRef τ p τ` when the
reference time parameter matches the evaluated time $\tau$. -/
theorem scaMinorantP4Exact_eq_scaMinorantP4 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ =
      scaMinorantP4 net x₀ y₀ wPU q α pRef τ p τ :=
  rfl

/-- Self-touching identity for `Papers.arxiv_2204_09350.scaMinorantP4Exact` at
$p = p_{\mathrm{ref}}$. -/
@[simp]
theorem scaMinorantP4Exact_self (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τ : ℝ)
    (hp : ∀ n, 0 ≤ pRef n) (hα : ∀ n k, 0 ≤ α n k) :
    scaMinorantP4Exact net x₀ y₀ wPU q α pRef pRef τ =
      energyEfficiency net x₀ y₀ τ wPU q pRef α := by
  rw [scaMinorantP4Exact_eq_scaMinorantP4]
  exact scaMinorantP4_self net x₀ y₀ wPU q α pRef τ hp hα

/-- Global lower-bound theorem for the exact $(T - \tau)$-scaled SCA minorizer across all
$0 \le \tau < T$ and $p \ge 0$. -/
theorem energyEfficiency_ge_scaMinorantP4Exact (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpRef : ∀ n, 0 ≤ pRef n) (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k) :
    scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ ≤
      energyEfficiency net x₀ y₀ τ wPU q p α := by
  rw [scaMinorantP4Exact_eq_scaMinorantP4]
  exact energyEfficiency_ge_scaMinorantP4_of_tau_eq net x₀ y₀ wPU q α pRef τ p
    hτ0 hτT hpRef hp hα

/-- Optimality predicate for the exact $(T - \tau)$-scaled SCA subproblem. -/
def IsOptimalP4Exact (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) : Prop :=
  IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
    ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
      scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ ≤
        scaMajorantP4Exact net x₀ y₀ wPU q α pRef p' τ'

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP4Exact`. -/
theorem isOptimalP4Exact_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ) :
    IsOptimalP4Exact net x₀ y₀ wPU q α pRef p τ =
      (IsFeasibleP3 net x₀ y₀ wPU q α p τ ∧
        ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' →
          scaMajorantP4Exact net x₀ y₀ wPU q α pRef p τ ≤
            scaMajorantP4Exact net x₀ y₀ wPU q α pRef p' τ') :=
  rfl

/-- Unconditional monotonicity of $\Xi_{\mathrm{EE}}$ across any optimal update
`IsOptimalP4Exact` of the exact $(T - \tau)$-scaled SCA subproblem (`EQ:AP4-2` repaired). -/
theorem algorithm2StepExact_mono_ee (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ)
    (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
    (p : Fin net.numPairs → ℝ) (τ : ℝ)
    (hα : ∀ n k, 0 ≤ α n k)
    (hRef : IsFeasibleP3 net x₀ y₀ wPU q α pRef τRef)
    (hOpt : IsOptimalP4Exact net x₀ y₀ wPU q α pRef p τ) :
    energyEfficiency net x₀ y₀ τRef wPU q pRef α ≤
      energyEfficiency net x₀ y₀ τ wPU q p α := by
  have hself : energyEfficiency net x₀ y₀ τRef wPU q pRef α =
      scaMinorantP4Exact net x₀ y₀ wPU q α pRef pRef τRef :=
    (scaMinorantP4Exact_self net x₀ y₀ wPU q α pRef τRef hRef.1 hα).symm
  have hstep : scaMinorantP4Exact net x₀ y₀ wPU q α pRef pRef τRef ≤
      scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ := by
    rw [scaMinorantP4Exact_def, scaMinorantP4Exact_def]
    exact neg_le_neg (hOpt.2 pRef τRef hRef)
  have hlb := energyEfficiency_ge_scaMinorantP4Exact net x₀ y₀ wPU q α pRef p τ
    hOpt.1.2.2.1.1 hOpt.1.2.2.1.2 hRef.1 hOpt.1.1 hα
  exact hself.trans_le (hstep.trans hlb)

end PrintedSCAAndRepairedVariant

end Papers.arxiv_2204_09350

end
