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

public import PaperLib.Optimization.GameTheory.SupermodularGame
public import Papers.arxiv_2204_09350.LogRatioSupermodularity
public import Papers.arxiv_2204_09350.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Section III-A: Intra-Pair Utilities, Concavity, and Supermodularity

Formalization of the intra-pair NOMA power allocation subproblem $\mathbf{P2}$ (`equP2`),
noncooperative game $\mathcal{G}_n = [\mathcal{U}_n, \mathcal{P}_n, \mathcal{F}_n]$, strict
concavity theorem and sharpness counterexample (Theorem 1 and Appendix A), and exact
supermodularity threshold characterization (Theorem 2 and Appendix B) from Section III-A of
`arXiv:2204.09350v1`.

## Main declarations

* `Papers.arxiv_2204_09350.beamformedGain`, `Papers.arxiv_2204_09350.systemCircuitPower`:
  effective beamformed channel power gain
  $|h_{n,k}|^2 = |\langle \mathbf{h}_{n,k}, \mathbf{q}_n \rangle|^2$ and non-pair power offset
  $P_s = P_{\mathrm{uav}} + 2 N P_{\mathrm{user}}$.
* `Papers.arxiv_2204_09350.intraPairEE`, `Papers.arxiv_2204_09350.IsFeasibleP2`,
  `Papers.arxiv_2204_09350.IsOptimalP2`: pair energy-efficiency objective $\Pi$ and subproblem
  $\mathbf{P2}$.
* `Papers.arxiv_2204_09350.intraPairUtility`: exponential-penalized player utilities
  $f_{n,0}, f_{n,1}$ and exact bridges to `logDivSubExp` and `logRatioDivSubExp`.
* `Papers.arxiv_2204_09350.deriv2_intraPairUtility_zero_eq`,
  `Papers.arxiv_2204_09350.strictConcaveOn_intraPairUtility_zero`,
  `Papers.arxiv_2204_09350.strictConcaveOn_intraPairUtility_one`,
  `Papers.arxiv_2204_09350.exists_not_concaveOn_intraPairUtility`: Theorem 1 exact second
  derivative, strict concavity under $|h_{n,k}|^2 (p_n^{\max})^3 \le P_s^2$, and non-concavity
  counterexample when the threshold is violated.
* `Papers.arxiv_2204_09350.hasDerivAt_intraPairUtility_one_right`,
  `Papers.arxiv_2204_09350.hasDerivAt_mixed_intraPairUtility_zero`,
  `Papers.arxiv_2204_09350.hasDerivAt_mixed_intraPairUtility_one`,
  `Papers.arxiv_2204_09350.hasDerivAt_mixed_intraPairUtility_one_symm`,
  `Papers.arxiv_2204_09350.mixedDeriv_intraPairUtility_one_nonneg_iff`,
  `Papers.arxiv_2204_09350.isSupermodularGameOn_intraPair_iff`: Theorem 2 exact first and mixed
  partial derivatives and `iff` characterization of supermodularity on rectangular strategy boxes.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-A (`ll. 471–526`, `equP2`, eqs. (18)–(26)): `intraPairEE`, `IsFeasibleP2`,
    `IsOptimalP2`, `intraPairUtility`.
  * Section III-A Theorem 1 & Appendix A (`ll. 527–534`, `ll. 1100–1118`, eqs. (39)–(40)):
    `deriv2_intraPairUtility_zero_eq`, `strictConcaveOn_intraPairUtility_zero`,
    `strictConcaveOn_intraPairUtility_one`, `exists_not_concaveOn_intraPairUtility`.
  * Section III-A Definitions 1–2, Theorem 2 & Appendix B (`ll. 540–571`, `ll. 1121–1158`,
    eqs. (27), (41)–(43)): `hasDerivAt_intraPairUtility_one_right`,
    `mixedDeriv_intraPairUtility_one_nonneg_iff`, `isSupermodularGameOn_intraPair_iff`.

## Formalization Notes

* **Theorem 1 (`l. 528`) & Appendix A eq. (40) (`ll. 1106–1110`)**: $f_{n,k}$ is concave on
  $[0, p_n^{\max}]$ only when the effective channel gain satisfies
  $|h_{n,k}|^2 (p_n^{\max})^3 \le (P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})^2$;
  `exists_not_concaveOn_intraPairUtility` constructs a $\mathbf{P1}$-feasible network violating
  this bound where $f_{n,0}$ has strictly positive second derivative and fails concavity.
* **Theorem 2 eq. (27) (`ll. 560–567`) & Appendix B eq. (42) (`ll. 1121–1158`)**: although
  `IEEE_TWC_Final.tex:566` assumes $|h_{n,1}| > |h_{n,2}|$, eq. (27) omits the rectangular-box
  endpoint threshold $\sqrt{P_s (p_{n,0}^{\max} |h_{n,1}|^2 + 1) / |h_{n,1}|^2} \le p_{n,1}^{\min}$
  on $[p_{n,0}^{\min}, p_{n,0}^{\max}] \times [p_{n,1}^{\min}, p_{n,1}^{\max}]$, Appendix B
  eq. (42) squares the linear mixed-partial numerator factor, and Appendix B (`ll. 1121, 1128,
  1157`) mislabels Theorem 2 / Definition 2 as Theorem 3 / Definition 3.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section IntraPairDefinitions

/-- Effective beamformed channel power gain
$|h_{n,k}|^2 = |\langle \mathbf{h}_{n,k}, \mathbf{q}_n \rangle|^2$ for pair $n$ and user
$k \in \{0, 1\}$. -/
noncomputable def beamformedGain (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2) : ℝ :=
  ‖inner ℂ (userChannelVec net x₀ y₀ n k) (q n)‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2204_09350.beamformedGain`. -/
theorem beamformedGain_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2) :
    beamformedGain net x₀ y₀ q n k =
      ‖inner ℂ (userChannelVec net x₀ y₀ n k) (q n)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem beamformedGain_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2) :
    beamformedGain net x₀ y₀ q n k =
      ‖inner ℂ (userChannelVec net x₀ y₀ n k) (q n)‖ ^ 2 :=
  rfl

/-- Nonnegativity $0 \le |h_{n,k}|^2$ of the effective beamformed channel power gain. -/
theorem beamformedGain_nonneg (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2) :
    0 ≤ beamformedGain net x₀ y₀ q n k :=
  sq_nonneg _

/-- Non-pair system circuit and hovering power offset
$P_s = P_{\mathrm{uav}} + 2 N P_{\mathrm{user}}$. -/
noncomputable def systemCircuitPower (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) : ℝ :=
  uavHoverPower net x₀ y₀ τ wPU + 2 * (net.numPairs : ℝ) * net.userCircuitPower

/-- Definitional equation for `Papers.arxiv_2204_09350.systemCircuitPower`. -/
theorem systemCircuitPower_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    systemCircuitPower net x₀ y₀ τ wPU =
      uavHoverPower net x₀ y₀ τ wPU + 2 * (net.numPairs : ℝ) * net.userCircuitPower :=
  rfl

@[simp, grind =]
theorem systemCircuitPower_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    systemCircuitPower net x₀ y₀ τ wPU =
      uavHoverPower net x₀ y₀ τ wPU + 2 * (net.numPairs : ℝ) * net.userCircuitPower :=
  rfl

/-- Strict positivity $0 < P_{\mathrm{uav}} + 2 N P_{\mathrm{user}}$ whenever
$0 \le \tau < T$. -/
theorem systemCircuitPower_pos (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) :
    0 < systemCircuitPower net x₀ y₀ τ wPU := by
  rw [systemCircuitPower_apply, uavHoverPower_apply, propulsionPower_zero, wptHarvestedPower_apply]
  have hTτ : 0 < net.cycleTime - τ := sub_pos.mpr hτT
  have hM : (0 : ℝ) < net.numAntennas := Nat.cast_pos.mpr net.numAntennas_pos
  have hN : (0 : ℝ) < net.numPairs := Nat.cast_pos.mpr net.numPairs_pos
  have hpa : 0 < net.rfChainPower := net.rfChainPower_pos
  have hpu : 0 < net.userCircuitPower := net.userCircuitPower_pos
  have hb : 0 < net.beaconPower := net.beaconPower_pos
  have hxi : 0 < net.harvestEff := net.harvestEff_pos
  have hp0 : 0 < net.rotaryWing.p0 := net.rotaryWing.p0_pos
  have hpi : 0 < net.rotaryWing.pi := net.rotaryWing.pi_pos
  have hpt : 0 ≤ τ * ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
      EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 *
      net.beaconPower * net.harvestEff / (net.cycleTime - τ) := by positivity
  have hrest : 0 < (net.numAntennas : ℝ) * net.rfChainPower +
      (net.rotaryWing.p0 + net.rotaryWing.pi) +
      2 * (net.numPairs : ℝ) * net.userCircuitPower := by positivity
  linarith

/-- Pair energy-efficiency objective $\Pi$ in problem $\mathbf{P2}$ (`equP2`) for intra-pair
power allocation $p_{\mathrm{pair}} = (p_{n,0}, p_{n,1})$. -/
noncomputable def intraPairEE (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) : ℝ :=
  net.bandwidth * Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
      (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) +
    net.bandwidth * Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
        (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
      (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU)

/-- Definitional equation for `Papers.arxiv_2204_09350.intraPairEE`. -/
theorem intraPairEE_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairEE net x₀ y₀ τ wPU q n pPair =
      net.bandwidth * Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) +
        net.bandwidth * Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
            (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
          (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) :=
  rfl

@[simp, grind =]
theorem intraPairEE_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairEE net x₀ y₀ τ wPU q n pPair =
      net.bandwidth * Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) +
        net.bandwidth * Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
            (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
          (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) :=
  rfl

/-- Feasibility predicate for the intra-pair NOMA power allocation coefficient subproblem
$\mathbf{P2}$ (`equP2`) in pair $n$. -/
def IsFeasibleP2 (net : NomaNetwork) (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (αPair : Fin 2 → ℝ) : Prop :=
  0 ≤ p n ∧ (∀ k, 0 ≤ αPair k) ∧ αPair 0 + αPair 1 = 1 ∧ αPair 0 ≤ αPair 1

/-- Definitional equation for `Papers.arxiv_2204_09350.IsFeasibleP2`. -/
theorem isFeasibleP2_def (net : NomaNetwork) (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (αPair : Fin 2 → ℝ) :
    IsFeasibleP2 net p n αPair =
      (0 ≤ p n ∧ (∀ k, 0 ≤ αPair k) ∧ αPair 0 + αPair 1 = 1 ∧ αPair 0 ≤ αPair 1) :=
  rfl

@[simp, grind =]
theorem isFeasibleP2_iff (net : NomaNetwork) (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (αPair : Fin 2 → ℝ) :
    IsFeasibleP2 net p n αPair ↔
      0 ≤ p n ∧ (∀ k, 0 ≤ αPair k) ∧ αPair 0 + αPair 1 = 1 ∧ αPair 0 ≤ αPair 1 :=
  Iff.rfl

/-- Optimality predicate for the intra-pair subproblem $\mathbf{P2}$ (`equP2`) in pair $n$. -/
def IsOptimalP2 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs) (αPair : Fin 2 → ℝ) : Prop :=
  IsFeasibleP2 net p n αPair ∧
    ∀ αPair', IsFeasibleP2 net p n αPair' →
      intraPairEE net x₀ y₀ τ wPU q n (fun k ↦ αPair' k * p n) ≤
        intraPairEE net x₀ y₀ τ wPU q n (fun k ↦ αPair k * p n)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP2`. -/
theorem isOptimalP2_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs) (αPair : Fin 2 → ℝ) :
    IsOptimalP2 net x₀ y₀ τ wPU q p n αPair =
      (IsFeasibleP2 net p n αPair ∧
        ∀ αPair', IsFeasibleP2 net p n αPair' →
          intraPairEE net x₀ y₀ τ wPU q n (fun k ↦ αPair' k * p n) ≤
            intraPairEE net x₀ y₀ τ wPU q n (fun k ↦ αPair k * p n)) :=
  rfl

/-- Exponential-penalized player utility functions $f_{n,0}$ (CC user) and $f_{n,1}$ (CE user)
in the noncooperative intra-pair power allocation game $\mathcal{G}_n$. -/
noncomputable def intraPairUtility (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (k : Fin 2) (pPair : Fin 2 → ℝ) : ℝ :=
  if k = 0 then
    Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
        (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 0)
  else
    Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
        (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
        (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 1)

/-- Definitional equation for `Papers.arxiv_2204_09350.intraPairUtility`. -/
theorem intraPairUtility_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (k : Fin 2) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n k pPair =
      if k = 0 then
        Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
            (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 0)
      else
        Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
            (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
            (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 1) :=
  rfl

@[simp, grind =]
theorem intraPairUtility_zero (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 0 pPair =
      Real.logb 2 (1 + pPair 0 * beamformedGain net x₀ y₀ q n 0) /
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 0) :=
  rfl

@[simp, grind =]
theorem intraPairUtility_one (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 1 pPair =
      Real.logb 2 (1 + pPair 1 * beamformedGain net x₀ y₀ q n 1 /
          (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1)) /
          (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * pPair 1) :=
  rfl

/-- Bridge from the CC player utility $f_{n,0}$ to `logDivSubExp`. -/
theorem intraPairUtility_zero_eq_logDivSubExp (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 0 pPair =
      logDivSubExp (beamformedGain net x₀ y₀ q n 0)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ (pPair 0) := by
  rw [intraPairUtility_zero, logDivSubExp_apply, Real.logb, div_div, one_mul,
    mul_comm (pPair 0)]

/-- Bridge from the CE player utility $f_{n,1}$ to `logRatioDivSubExp`. -/
theorem intraPairUtility_one_eq_logRatioDivSubExp (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 1 pPair =
      logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ (pPair 0) (pPair 1) := by
  rw [intraPairUtility_one, logRatioDivSubExp_apply, Real.logb, div_div, one_mul,
    mul_comm (pPair 1), mul_comm (pPair 0)]

/-- Effective-channel reduction of the CE player utility $f_{n,1}$ (Appendix A, eq. (39)) for
fixed CC power $p_{n,0}$: $f_{n,1}(p_{n,0}, p_{n,1})$ has the exact same univariate form as
$f_{n,0}$ with effective channel gain
$|\hbar_{n,2}|^2 = \frac{|h_{n,2}|^2}{1 + p_{n,0} |h_{n,2}|^2}$. -/
theorem intraPairUtility_one_eq_logDivSubExp (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 1 pPair =
      logDivSubExp
        (beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1))
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ (pPair 1) := by
  rw [intraPairUtility_one, logDivSubExp_apply, Real.logb, div_div, one_mul,
    mul_div_assoc (pPair 1), mul_comm (pPair 1)]

end IntraPairDefinitions

section Theorem1Concavity

/-- Closed-form second derivative $\frac{\partial^2 f_{n,0}}{\partial p_{n,0}^2}$ (Theorem 1 /
Appendix A eq. (40)) at $p_{n,0} \ge 0$ when $0 < |h_{n,0}|^2$ and $0 \le \tau < T$. -/
theorem deriv2_intraPairUtility_zero_eq (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 0) (hp0 : 0 ≤ pPair 0) :
    deriv^[2] (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x))
        (pPair 0) =
      (2 * (1 + beamformedGain net x₀ y₀ q n 0 * pPair 0) ^ 2 *
          Real.log (1 + beamformedGain net x₀ y₀ q n 0 * pPair 0) -
        beamformedGain net x₀ y₀ q n 0 ^ 2 *
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) ^ 2 -
        2 * beamformedGain net x₀ y₀ q n 0 *
          (1 + beamformedGain net x₀ y₀ q n 0 * pPair 0) *
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU)) /
        (Real.log 2 * (1 + beamformedGain net x₀ y₀ q n 0 * pPair 0) ^ 2 *
          (pPair 0 + systemCircuitPower net x₀ y₀ τ wPU) ^ 3) -
        κ ^ 2 * Real.exp (κ * pPair 0) := by
  have heq : (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x)) =
      logDivSubExp (beamformedGain net x₀ y₀ q n 0)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ := by
    ext x
    rw [intraPairUtility_zero_eq_logDivSubExp, Function.update_self]
  rw [heq,
    deriv2_logDivSubExp_eq 1 κ hg (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) hp0,
    one_mul]

/-- **Theorem 1 (CC User Strict Concavity)**: for fixed $p_{n,1}$, the CC user's utility
$p_{n,0} \mapsto f_{n,0}(p_{n,0}, p_{n,1})$ is strictly concave on $[0, p_n^{\max}]$ whenever
$0 < |h_{n,0}|^2$ and
$|h_{n,0}|^2 (p_n^{\max})^3 \le (P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})^2$. -/
theorem strictConcaveOn_intraPairUtility_zero (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ pMax : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 0)
    (hcube : beamformedGain net x₀ y₀ q n 0 * pMax ^ 3 ≤
      systemCircuitPower net x₀ y₀ τ wPU ^ 2) :
    StrictConcaveOn ℝ (Set.Icc 0 pMax)
      (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x)) := by
  have heq : (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x)) =
      logDivSubExp (beamformedGain net x₀ y₀ q n 0)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ := by
    ext x
    rw [intraPairUtility_zero_eq_logDivSubExp, Function.update_self]
  rw [heq]
  exact strictConcaveOn_Icc_logDivSubExp hg
    (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) zero_le_one hcube

/-- **Theorem 1 (CE User Strict Concavity)**: for fixed $p_{n,0} \ge 0$, the CE user's utility
$p_{n,1} \mapsto f_{n,1}(p_{n,0}, p_{n,1})$ is strictly concave on $[0, p_n^{\max}]$ whenever
$0 < |h_{n,1}|^2$ and
$|h_{n,1}|^2 (p_n^{\max})^3 \le (P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})^2$. -/
theorem strictConcaveOn_intraPairUtility_one (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ pMax : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) (hp0 : 0 ≤ pPair 0)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1)
    (hcube : beamformedGain net x₀ y₀ q n 1 * pMax ^ 3 ≤
      systemCircuitPower net x₀ y₀ τ wPU ^ 2) :
    StrictConcaveOn ℝ (Set.Icc 0 pMax)
      (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1 (Function.update pPair 1 y)) := by
  have heq : (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1 (Function.update pPair 1 y)) =
      logDivSubExp
        (beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1))
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ := by
    ext y
    rw [intraPairUtility_one_eq_logDivSubExp,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  rw [heq]
  have hden : 1 ≤ 1 + pPair 0 * beamformedGain net x₀ y₀ q n 1 := by nlinarith
  have heff_pos :
      0 < beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1) := by
    positivity
  have heff_le :
      beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1) ≤
        beamformedGain net x₀ y₀ q n 1 :=
    div_le_self hg.le hden
  rcases le_total 0 pMax with hpMax | _
  · have hcube_eff :
        beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1) *
          pMax ^ 3 ≤ systemCircuitPower net x₀ y₀ τ wPU ^ 2 := by
      have hmul :
          beamformedGain net x₀ y₀ q n 1 / (1 + pPair 0 * beamformedGain net x₀ y₀ q n 1) *
            pMax ^ 3 ≤ beamformedGain net x₀ y₀ q n 1 * pMax ^ 3 :=
        mul_le_mul_of_nonneg_right heff_le (pow_nonneg hpMax 3)
      exact hmul.trans hcube
    exact strictConcaveOn_Icc_logDivSubExp heff_pos
      (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) zero_le_one hcube_eff
  · refine ⟨convex_Icc 0 pMax, fun x hx y hy hxy _ _ _ _ _ ↦ ?_⟩
    exact absurd (by linarith [hx.1, hx.2, hy.1, hy.2] : x = y) hxy

/-- **Errata Counterexample for Unconditional Theorem 1**: when the cubic-quadratic condition
$|h_{n,0}|^2 (p_n^{\max})^3 \le (P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})^2$ is violated, the
utility $f_{n,0}$ can fail concavity even on a $\mathbf{P1}$-feasible 1-pair, 2-antenna
`NomaNetwork` with $0 < \tau < T$, unit-norm precoder, $|h_{n,1}| < |h_{n,0}|$, and
$p_n \le p^{\max}$ (`0 < deriv^[2]` and midpoint non-concavity). -/
theorem exists_not_concaveOn_intraPairUtility :
    ∃ (net : NomaNetwork) (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
      (κ pMax : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ),
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
      0 < τ ∧ τ < net.cycleTime ∧ 0 < κ ∧ (∀ m, ‖q m‖ = 1) ∧ 0 < pMax ∧ p n ≤ pMax ∧
      beamformedGain net x₀ y₀ q n 1 < beamformedGain net x₀ y₀ q n 0 ∧
      0 < deriv^[2] (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0
        (Function.update pPair 0 x)) 1 ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 pMax)
        (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x)) := by
  let rw : RotaryWingRotor :=
    { p0 := 1 / 8
      pi := 1 / 8
      uTip := 200
      v0 := 36 / 5
      d0 := 3 / 10
      solidity := 1 / 20
      airDensity := 49 / 40
      discArea := 79 / 100
      p0_pos := by norm_num
      pi_pos := by norm_num
      uTip_pos := by norm_num
      v0_pos := by norm_num
      d0_pos := by norm_num
      solidity_pos := by norm_num
      airDensity_pos := by norm_num
      discArea_pos := by norm_num }
  let net : NomaNetwork :=
    { numPairs := 1
      numAntennas := 2
      radius := 1
      altitude := 1
      beaconX := 2
      beaconY := 0
      userPos := fun _ k ↦ WithLp.toLp 2 ![if k = 0 then 0 else 1, 0, 0]
      cycleTime := 1
      bandwidth := 1
      refPathLoss := 2 ^ 30
      pathLossExp := 2
      wavelength := 1 / 8
      antennaSpacing := 1 / 16
      beaconPower := 5 / (2 * 2 ^ 30)
      harvestEff := 1
      rfChainPower := 1 / 16
      userCircuitPower := 1 / 16
      rotaryWing := rw
      minRate := 1 / 10
      perAntennaMaxPower := 2
      xMin := -1
      xMax := 1
      yMin := -1
      yMax := 1
      numPairs_pos := by decide
      numAntennas_pos := by decide
      radius_pos := by norm_num
      altitude_pos := by norm_num
      beacon_outside := by norm_num
      cycleTime_pos := by norm_num
      bandwidth_pos := by norm_num
      refPathLoss_pos := by norm_num
      pathLossExp_pos := by norm_num
      wavelength_pos := by norm_num
      antennaSpacing_pos := by norm_num
      beaconPower_pos := by norm_num
      harvestEff_pos := by norm_num
      harvestEff_le := by norm_num
      rfChainPower_pos := by norm_num
      userCircuitPower_pos := by norm_num
      minRate_nonneg := by norm_num
      perAntennaMaxPower_pos := by norm_num
      xBounds_lt := by norm_num
      yBounds_lt := by norm_num }
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  let e0 : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 fun m : Fin net.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
  let wPU := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net 0 0)
  let q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) := fun _ ↦ e0
  let p : Fin net.numPairs → ℝ := fun _ ↦ 2
  let α : Fin net.numPairs → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp n.isLt)
  have he0_norm_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin net.numAntennas, ‖e0 i‖ ^ 2) = ‖e0 i0‖ ^ 2 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
      simp [e0, hm]
    rw [hsum]
    simp [e0]
  have hq_norm : ∀ m, ‖q m‖ = 1 := fun _ ↦
    (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp (by simpa only [one_pow] using he0_norm_sq)
  have hdistPB_sq : distPB net 0 0 ^ 2 = 5 := by
    rw [distPB_sq_eq]
    change (0 - (2 : ℝ)) ^ 2 + (0 - 0) ^ 2 + 1 ^ 2 = 5
    norm_num
  have hplPB : pathLossPB net 0 0 = 2 ^ 30 / 5 := by
    rw [pathLossPB_apply]
    have hd_pos : 0 < distPB net 0 0 := distPB_pos net 0 0
    have href : net.refPathLoss = 2 ^ 30 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
      Real.rpow_natCast, hdistPB_sq]
    ring
  have hwpt : wptHarvestedPower net 0 0 (1 / 2) wPU = 2 := by
    rw [wptHarvestedPower_eq_of_steering]
    have hM : (net.numAntennas : ℝ) = 2 := by norm_num [net]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 5 / (2 * 2 ^ 30) := rfl
    have hxi : net.harvestEff = 1 := rfl
    rw [hM, hplPB, hT, hP, hxi]
    norm_num
  have hPs : systemCircuitPower net 0 0 (1 / 2) wPU = 5 / 2 := by
    rw [systemCircuitPower_apply, uavHoverPower_apply, propulsionPower_zero, hwpt]
    have hM : (net.numAntennas : ℝ) = 2 := by norm_num [net]
    have hN : (net.numPairs : ℝ) = 1 := by norm_num [net]
    have hpa : net.rfChainPower = 1 / 16 := rfl
    have hpu : net.userCircuitPower = 1 / 16 := rfl
    have hp0 : net.rotaryWing.p0 = 1 / 8 := rfl
    have hpi : net.rotaryWing.pi = 1 / 8 := rfl
    rw [hM, hN, hpa, hpu, hp0, hpi]
    norm_num
  have hgain_eq : ∀ k : Fin 2,
      beamformedGain net 0 0 q n0 k = pathLossUser net 0 0 n0 k := by
    intro k
    rw [beamformedGain_apply]
    have hinner : inner ℂ (userChannelVec net 0 0 n0 k) (q n0) =
        star (userChannelVec net 0 0 n0 k i0) := by
      rw [PiLp.inner_apply]
      have hsum : (∑ m : Fin net.numAntennas,
          inner ℂ (userChannelVec net 0 0 n0 k m) (q n0 m)) =
          inner ℂ (userChannelVec net 0 0 n0 k i0) (q n0 i0) := by
        refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
          (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
        simp [q, e0, hm]
      rw [hsum]
      simp [q, e0]
    have hd_pos : 0 < distUser net 0 0 n0 k := by
      refine distUser_pos net 0 0 n0 k ?_
      fin_cases k <;> simp [net]
    have hpl_pos : 0 < pathLossUser net 0 0 n0 k := pathLossUser_pos net 0 0 n0 k hd_pos
    let ang : ℝ := 2 * Real.pi * ((i0 : ℕ) : ℝ) * net.antennaSpacing /
      net.wavelength * Real.cos (aodUser net 0 0 n0 k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hM : (net.numAntennas : ℝ) = 2 := by norm_num [net]
    have hentry : ‖userChannelVec net 0 0 n0 k i0‖ =
        Real.sqrt (2 * pathLossUser net 0 0 n0 k) * (1 / Real.sqrt 2) := by
      change ‖((Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net 0 0 n0 k) : ℝ) : ℂ) *
        (((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ang : ℂ)))‖ = _
      rw [hM, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_star, hentry, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hpl_pos.le),
      one_div, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  have hd_pos : ∀ k : Fin 2, 0 < distUser net 0 0 n0 k := fun k ↦
    distUser_pos net 0 0 n0 k (by fin_cases k <;> simp [net])
  have hdist0 : distUser net 0 0 n0 0 ^ 2 = 1 := by
    rw [distUser_sq_eq]; change (0 - (0 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 1; norm_num
  have hdist1 : distUser net 0 0 n0 1 ^ 2 = 2 := by
    rw [distUser_sq_eq]; change (0 - (1 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 2; norm_num
  have hg0 : beamformedGain net 0 0 q n0 0 = 2 ^ 30 := by
    rw [hgain_eq 0, pathLossUser_apply]
    have hexp : net.pathLossExp = 2 := rfl
    have href : net.refPathLoss = 2 ^ 30 := rfl
    rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 0).le,
      Real.rpow_natCast, hdist0]
    norm_num
  have hg1 : beamformedGain net 0 0 q n0 1 = 2 ^ 29 := by
    rw [hgain_eq 1, pathLossUser_apply]
    have hexp : net.pathLossExp = 2 := rfl
    have href : net.refPathLoss = 2 ^ 30 := rfl
    rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 1).le,
      Real.rpow_natCast, hdist1]
    norm_num
  have hfeas : IsFeasibleP1 net 0 0 (1 / 2) wPU q p α := by
    have hsum1 : ∀ f : Fin net.numPairs → ℝ, ∑ n : Fin net.numPairs, f n = f n0 := fun f ↦
      Finset.sum_eq_single n0 (fun m _ hm ↦ absurd (hn_eq m) hm)
        (fun h0 ↦ absurd (Finset.mem_univ n0) h0)
    have hlog_ge : ∀ {x : ℝ}, (1 : ℝ) / 2 ≤ x → (1 : ℝ) / 10 ≤ Real.logb 2 (1 + x) := by
      intro x hx
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
      refine Real.log_le_log (by positivity) ?_
      have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (3 / 2 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 3 / 2 :=
        le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow
      linarith
    refine ⟨fun _ ↦ by norm_num, ?_, ⟨by norm_num, by change (1 : ℝ) / 2 < 1; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
    · rw [hsum1, hwpt]
    · rw [hn_eq n, userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine hlog_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hg0]
      change (1 : ℝ) / 2 ≤ (1 / 2) * 2 * (2 ^ 30)
      norm_num
    · rw [hn_eq n, userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine hlog_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hg1]
      change (1 : ℝ) / 2 ≤ ((1 / 2 : ℝ) * 2 * 2 ^ 29) / (1 + (1 / 2 : ℝ) * 2 * 2 ^ 29)
      rw [le_div_iff₀ (by positivity)]
      norm_num
    · rw [hsum1, hq_norm n0, one_pow, mul_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have h1 : (3 : ℝ) / 4 ≤ (Real.exp (1 / 4))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
      rw [inv_inv] at hi
      linarith
    have hsq : Real.exp (1 / 2) = Real.exp (1 / 4) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 4)]
  have hexp1_lt : Real.exp 1 < 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2)]
  have hlog2_gt_half : 1 / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_half_lt
  let f : ℝ → ℝ :=
    fun x ↦ intraPairUtility net 0 0 (1 / 2) wPU q (1 / 20) n0 0 (Function.update (fun _ ↦ 0) 0 x)
  have hf_eq : f = logDivSubExp (2 ^ 30) (5 / 2) 1 (1 / 20) := by
    ext x
    simp only [f]
    rw [intraPairUtility_zero_eq_logDivSubExp, Function.update_self, hg0, hPs]
  have hd2_pos : 0 < deriv^[2] f 1 := by
    rw [hf_eq, deriv2_logDivSubExp_eq (1 : ℝ) (1 / 20) (by positivity) (by norm_num) zero_le_one]
    let u : ℝ := 1 + (2 : ℝ) ^ 30 * 1
    have hu_gt : (2 : ℝ) ^ 30 < u := by dsimp [u]; linarith
    have hlog_u : 15 < Real.log u := by
      have h1 : (30 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 30) := by
        rw [Real.log_pow]
        norm_num
      have h2 : Real.log ((2 : ℝ) ^ 30) < Real.log u := Real.log_lt_log (by positivity) hu_gt
      linarith
    have hu_pos : 0 < u := by positivity
    have hnum_gt : (43 / 4 : ℝ) * u ^ 2 <
        2 * u ^ 2 * Real.log u - (2 ^ 30) ^ 2 * (1 + 5 / 2) ^ 2 -
          2 * 2 ^ 30 * u * (1 + 5 / 2) := by
      have h1 : (2 ^ 30 : ℝ) ^ 2 * (1 + 5 / 2 : ℝ) ^ 2 < 49 / 4 * u ^ 2 := by nlinarith
      have h2 : 2 * (2 ^ 30 : ℝ) * u * (1 + 5 / 2 : ℝ) < 7 * u ^ 2 := by nlinarith
      have h3 : 30 * u ^ 2 < 2 * u ^ 2 * Real.log u := by nlinarith [sq_pos_of_pos hu_pos]
      calc (43 / 4 : ℝ) * u ^ 2
          = 30 * u ^ 2 - 49 / 4 * u ^ 2 - 7 * u ^ 2 := by ring
        _ < 2 * u ^ 2 * Real.log u - (2 ^ 30) ^ 2 * (1 + 5 / 2) ^ 2 -
              2 * 2 ^ 30 * u * (1 + 5 / 2) :=
            sub_lt_sub (sub_lt_sub h3 h1) h2
    have hden_lt : Real.log 2 * u ^ 2 * (1 + 5 / 2 : ℝ) ^ 3 < u ^ 2 * (343 / 8) := by
      nlinarith [sq_pos_of_pos hu_pos]
    have hden_pos : 0 < Real.log 2 * u ^ 2 * (1 + 5 / 2 : ℝ) ^ 3 := by positivity
    have hfrac : (1 / 4 : ℝ) < (2 * u ^ 2 * Real.log u - (2 ^ 30) ^ 2 * (1 + 5 / 2) ^ 2 -
        2 * 2 ^ 30 * u * (1 + 5 / 2)) / (Real.log 2 * u ^ 2 * (1 + 5 / 2) ^ 3) := by
      calc (1 / 4 : ℝ) < (43 / 4 * u ^ 2) / (u ^ 2 * (343 / 8)) := by
            have hu2 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu_pos).ne'
            field_simp
            norm_num
        _ < (43 / 4 * u ^ 2) / (Real.log 2 * u ^ 2 * (1 + 5 / 2 : ℝ) ^ 3) :=
            div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
        _ < _ := div_lt_div_of_pos_right hnum_gt hden_pos
    have hexp_ub : Real.exp ((1 / 20 : ℝ) * 1) < 4 := by
      have h1 : Real.exp ((1 / 20 : ℝ) * 1) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      exact h1.trans_lt hexp1_lt
    change 0 < (2 * u ^ 2 * Real.log u - (2 ^ 30) ^ 2 * (1 + 5 / 2) ^ 2 -
        2 * 2 ^ 30 * u * (1 + 5 / 2)) / (Real.log 2 * u ^ 2 * (1 + 5 / 2) ^ 3) -
      1 * (1 / 20) ^ 2 * Real.exp ((1 / 20) * 1)
    linarith
  have hnot_conc : ¬ ConcaveOn ℝ (Set.Icc 0 2) f := by
    intro hconc
    have hexp_bound : ∀ m : ℝ, m < 40 → Real.exp (m / 40) ≤ 40 / (40 - m) := by
      intro m hm
      have h1 : (40 - m) / 40 ≤ (Real.exp (m / 40))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(m / 40))]
      have h2 := inv_anti₀ (by linarith : (0 : ℝ) < (40 - m) / 40) h1
      rw [inv_inv] at h2
      have h3 : ((40 - m) / 40)⁻¹ = 40 / (40 - m) := by
        have hne : 40 - m ≠ 0 := by linarith
        field_simp
      linarith
    have hlog_ub1 : Real.log (1 + (2 : ℝ) ^ 30 * 1) / Real.log 2 ≤ 30 + 1 / 2 ^ 29 := by
      have hmul : (1 : ℝ) + 2 ^ 30 * 1 = 2 ^ 30 * (1 + 1 / 2 ^ 30) := by ring
      rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog_rem : Real.log (1 + 1 / (2 : ℝ) ^ 30) ≤ 1 / 2 ^ 30 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 30)]
      have hrem_div : Real.log (1 + 1 / (2 : ℝ) ^ 30) / Real.log 2 ≤ (1 / 2 ^ 29 : ℝ) := by
        calc Real.log (1 + 1 / (2 : ℝ) ^ 30) / Real.log 2
            ≤ (1 / 2 ^ 30 : ℝ) / Real.log 2 := div_le_div_of_nonneg_right hlog_rem hlog2_pos.le
          _ ≤ (1 / 2 ^ 30 : ℝ) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_gt_half.le
          _ = 1 / 2 ^ 29 := by norm_num
      have hmain : ((30 : ℕ) : ℝ) * Real.log 2 / Real.log 2 = 30 := by
        have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        field_simp
        norm_num
      rw [add_div, hmain]
      linarith
    have hlog_lb_half : (29 : ℝ) < Real.log (1 + (2 : ℝ) ^ 30 * (1 / 2)) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      have h29 : (29 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 29) := by
        rw [Real.log_pow]
        norm_num
      rw [h29]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hlog_lb_three_half :
        (30 : ℝ) < Real.log (1 + (2 : ℝ) ^ 30 * (3 / 2)) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      have h30 : (30 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 30) := by
        rw [Real.log_pow]
        norm_num
      rw [h30]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hexp_1 : (21 : ℝ) / 20 ≤ Real.exp (1 / 20 * 1) := by
      linarith [Real.add_one_le_exp (1 / 20 * 1 : ℝ)]
    have hexp_half : Real.exp ((1 / 20 : ℝ) * (1 / 2)) ≤ 40 / 39 := by
      convert hexp_bound 1 (by norm_num) using 2 <;> norm_num
    have hexp_three_half : Real.exp ((1 / 20 : ℝ) * (3 / 2)) ≤ 40 / 37 := by
      convert hexp_bound 3 (by norm_num) using 2 <;> norm_num
    have hf1_ub : f 1 ≤ 1053 / 140 + 1 / (7 * 2 ^ 28) := by
      rw [hf_eq, logDivSubExp_apply, ← div_div]
      have hdiv : (Real.log (1 + (2 : ℝ) ^ 30 * 1) / Real.log 2) / (1 + 5 / 2 : ℝ) ≤
          (30 + 1 / 2 ^ 29) / (1 + 5 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hlog_ub1 (by norm_num)
      linarith
    have hf_half_lb : (337 : ℝ) / 39 < f (1 / 2) := by
      rw [hf_eq, logDivSubExp_apply, ← div_div]
      have hdiv : (29 : ℝ) / (1 / 2 + 5 / 2) <
          (Real.log (1 + (2 : ℝ) ^ 30 * (1 / 2)) / Real.log 2) / (1 / 2 + 5 / 2 : ℝ) :=
        div_lt_div_of_pos_right hlog_lb_half (by norm_num)
      linarith
    have hf_three_half_lb : (475 : ℝ) / 74 < f (3 / 2) := by
      rw [hf_eq, logDivSubExp_apply, ← div_div]
      have hdiv : (30 : ℝ) / (3 / 2 + 5 / 2) <
          (Real.log (1 + (2 : ℝ) ^ 30 * (3 / 2)) / Real.log 2) / (3 / 2 + 5 / 2 : ℝ) :=
        div_lt_div_of_pos_right hlog_lb_three_half (by norm_num)
      linarith
    have hineq := hconc.2
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by constructor <;> norm_num)
      (show (3 / 2 : ℝ) ∈ Set.Icc 0 2 by constructor <;> norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    rw [show (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (3 / 2) = 1 by norm_num] at hineq
    norm_num at hf1_ub hf_half_lb hf_three_half_lb
    linarith
  exact ⟨net, 0, 0, 1 / 2, wPU, q, p, α, 1 / 20, 2, n0, fun _ ↦ 0, hfeas,
    by norm_num, by change (1 : ℝ) / 2 < 1; norm_num, by norm_num, hq_norm, by norm_num,
    by change (2 : ℝ) ≤ 2; exact le_rfl, by rw [hg0, hg1]; norm_num, hd2_pos, hnot_conc⟩

end Theorem1Concavity

section Theorem2Supermodularity

/-- Coordinate-update rewrite for the CE player utility $f_{n,1}$ into `logRatioDivSubExp`
with player $1$ updated first and player $0$ updated second. -/
theorem intraPairUtility_one_update_eq (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) (x y : ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 1
        (Function.update (Function.update pPair 1 y) 0 x) =
      logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ x y := by
  rw [intraPairUtility_one_eq_logRatioDivSubExp, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]

/-- Coordinate-update rewrite for the CE player utility $f_{n,1}$ into `logRatioDivSubExp`
with player $0$ updated first and player $1$ updated second. -/
theorem intraPairUtility_one_update_swap_eq (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) (x y : ℝ) :
    intraPairUtility net x₀ y₀ τ wPU q κ n 1
        (Function.update (Function.update pPair 0 x) 1 y) =
      logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ x y := by
  rw [intraPairUtility_one_eq_logRatioDivSubExp,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
    Function.update_self]

/-- Exact first-order partial derivative $\frac{\partial f_{n,1}}{\partial p_{n,1}}$ of the CE
player's utility (Appendix B eq. (41)) at $(p_{n,0}, p_{n,1}) \ge 0$ when $0 < |h_{n,1}|^2$ and
$0 \le \tau < T$. -/
theorem hasDerivAt_intraPairUtility_one_right (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1) (hp0 : 0 ≤ pPair 0) (hp1 : 0 ≤ pPair 1) :
    HasDerivAt
      (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1 (Function.update pPair 1 y))
      ((beamformedGain net x₀ y₀ q n 1 * (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) /
          (beamformedGain net x₀ y₀ q n 1 * (pPair 0 + pPair 1) + 1) -
          Real.log (1 + beamformedGain net x₀ y₀ q n 1 * pPair 1 /
            (1 + beamformedGain net x₀ y₀ q n 1 * pPair 0))) /
        (Real.log 2 * (systemCircuitPower net x₀ y₀ τ wPU + pPair 1) ^ 2) -
        κ * Real.exp (κ * pPair 1)) (pPair 1) := by
  set g₁ := beamformedGain net x₀ y₀ q n 1
  set P_s := systemCircuitPower net x₀ y₀ τ wPU
  have hPs : 0 < P_s := systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT
  have hden0 : 0 < 1 + g₁ * pPair 0 := by positivity
  have heff : 0 < g₁ / (1 + g₁ * pPair 0) := by positivity
  have heq : (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1 (Function.update pPair 1 y)) =
      logDivSubExp (g₁ / (1 + g₁ * pPair 0)) P_s 1 κ := by
    ext y
    rw [intraPairUtility_one, logDivSubExp_apply, Real.logb, div_div, one_mul,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
      mul_div_assoc y, mul_comm y, mul_comm (pPair 0)]
  rw [heq]
  refine (hasDerivAt_logDivSubExp 1 κ heff hPs hp1).congr_deriv ?_
  have h1 : 1 + g₁ * pPair 0 ≠ 0 := hden0.ne'
  have h2 : g₁ * (pPair 0 + pPair 1) + 1 ≠ 0 := by positivity
  have h3 : P_s + pPair 1 ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have harg : 1 + g₁ / (1 + g₁ * pPair 0) * pPair 1 =
      1 + g₁ * pPair 1 / (1 + g₁ * pPair 0) := by
    ring
  rw [harg]
  field_simp
  ring

/-- Vanishing mixed partial derivative
$\frac{\partial^2 f_{n,0}}{\partial p_{n,1} \partial p_{n,0}} = 0$ of the CC player's utility
(Appendix B). -/
theorem hasDerivAt_mixed_intraPairUtility_zero (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ) :
    HasDerivAt
      (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0
        (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0))
      0 (pPair 1) := by
  have heq : (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0
      (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0)) =
      fun _ ↦ deriv (fun x ↦ logDivSubExp (beamformedGain net x₀ y₀ q n 0)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ x) (pPair 0) := by
    ext y
    congr 1
    ext x
    rw [intraPairUtility_zero_eq_logDivSubExp, Function.update_self]
  rw [heq]
  exact hasDerivAt_const (pPair 1) _

/-- Closed-form mixed partial derivative
$\frac{\partial^2 f_{n,1}}{\partial p_{n,1} \partial p_{n,0}}$ of the CE player's utility
(Theorem 2 / Appendix B eq. (42) repaired) at $(p_{n,0}, p_{n,1}) \ge 0$ when $0 < |h_{n,1}|^2$
and $0 \le \tau < T$. -/
theorem hasDerivAt_mixed_intraPairUtility_one (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1) (hp0 : 0 ≤ pPair 0) (hp1 : 0 ≤ pPair 1) :
    HasDerivAt
      (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
        (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0))
      (beamformedGain net x₀ y₀ q n 1 ^ 2 *
          (beamformedGain net x₀ y₀ q n 1 * pPair 1 ^ 2 -
            systemCircuitPower net x₀ y₀ τ wPU *
              (beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1)) /
        (Real.log 2 * (pPair 1 + systemCircuitPower net x₀ y₀ τ wPU) ^ 2 *
          (beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1) *
          (beamformedGain net x₀ y₀ q n 1 * pPair 1 +
            beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1) ^ 2)) (pPair 1) := by
  have heq : (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
      (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0)) =
      fun y ↦ deriv (fun x ↦ logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ x y) (pPair 0) := by
    ext y
    congr 1
    ext x
    exact intraPairUtility_one_update_eq net x₀ y₀ τ wPU q κ n pPair x y
  rw [heq]
  exact hasDerivAt_mixed_logRatioDivSubExp 1 κ hg
    (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) hp0 hp1

/-- Closed-form symmetric mixed partial derivative
$\frac{\partial^2 f_{n,1}}{\partial p_{n,0} \partial p_{n,1}}$ of the CE player's utility
(Appendix B eq. (42) repaired in the $\partial_{p_{n,0}} \partial_{p_{n,1}}$ differentiation
order). -/
theorem hasDerivAt_mixed_intraPairUtility_one_symm (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1) (hp0 : 0 ≤ pPair 0) (hp1 : 0 ≤ pPair 1) :
    HasDerivAt
      (fun x ↦ deriv (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
        (Function.update (Function.update pPair 0 x) 1 y)) (pPair 1))
      (beamformedGain net x₀ y₀ q n 1 ^ 2 *
          (beamformedGain net x₀ y₀ q n 1 * pPair 1 ^ 2 -
            systemCircuitPower net x₀ y₀ τ wPU *
              (beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1)) /
        (Real.log 2 * (systemCircuitPower net x₀ y₀ τ wPU + pPair 1) ^ 2 *
          (beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1) *
          (beamformedGain net x₀ y₀ q n 1 * pPair 1 +
            beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1) ^ 2)) (pPair 0) := by
  set g₁ := beamformedGain net x₀ y₀ q n 1
  set P_s := systemCircuitPower net x₀ y₀ τ wPU
  have hPs : 0 < P_s := systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT
  let φ : ℝ → ℝ := fun x ↦
    (g₁ * (pPair 1 + P_s) / (g₁ * (x + pPair 1) + 1) -
      (Real.log (g₁ * (x + pPair 1) + 1) - Real.log (1 + g₁ * x))) /
      (Real.log 2 * (P_s + pPair 1) ^ 2) - κ * Real.exp (κ * pPair 1)
  have hU : IsOpen {x : ℝ | 0 < 1 + g₁ * x ∧ 0 < g₁ * (x + pPair 1) + 1} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop)).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop))
  have hev : (fun x ↦ deriv (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
      (Function.update (Function.update pPair 0 x) 1 y)) (pPair 1)) =ᶠ[nhds (pPair 0)] φ := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨by positivity, by positivity⟩) fun x hx ↦ ?_
    have heff : 0 < g₁ / (1 + g₁ * x) := div_pos hg hx.1
    have hsub : (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
        (Function.update (Function.update pPair 0 x) 1 y)) =
        logDivSubExp (g₁ / (1 + g₁ * x)) P_s 1 κ := by
      ext y
      rw [intraPairUtility_one, logDivSubExp_apply, Real.logb, div_div, one_mul,
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_self, mul_div_assoc y, mul_comm y, mul_comm x]
    rw [hsub, (hasDerivAt_logDivSubExp 1 κ heff hPs hp1).deriv]
    have h1 : 1 + g₁ * x ≠ 0 := hx.1.ne'
    have h2 : g₁ * (x + pPair 1) + 1 ≠ 0 := hx.2.ne'
    have h3 : P_s + pPair 1 ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have harg : 1 + g₁ / (1 + g₁ * x) * pPair 1 =
        (g₁ * (x + pPair 1) + 1) / (1 + g₁ * x) := by
      field_simp
      ring
    simp only [φ]
    rw [harg, Real.log_div h2 h1]
    field_simp
    ring
  have h1_pos : 0 < g₁ * (pPair 0 + pPair 1) + 1 := by positivity
  have h2_pos : 0 < 1 + g₁ * pPair 0 := by positivity
  have hlin1 : HasDerivAt (fun x ↦ g₁ * (x + pPair 1) + 1) g₁ (pPair 0) := by
    have h := ((hasDerivAt_id (pPair 0)).add_const (pPair 1)).const_mul g₁ |>.add_const 1
    simpa using h
  have hlin2 : HasDerivAt (fun x ↦ 1 + g₁ * x) g₁ (pPair 0) := by
    have h := ((hasDerivAt_id (pPair 0)).const_mul g₁).const_add 1
    simpa using h
  have hinv : HasDerivAt (fun x ↦ g₁ * (pPair 1 + P_s) * (g₁ * (x + pPair 1) + 1)⁻¹)
      (g₁ * (pPair 1 + P_s) * (-g₁ / (g₁ * (pPair 0 + pPair 1) + 1) ^ 2)) (pPair 0) :=
    (hlin1.inv h1_pos.ne').const_mul (g₁ * (pPair 1 + P_s))
  have hlog1 : HasDerivAt (fun x ↦ Real.log (g₁ * (x + pPair 1) + 1))
      (g₁ / (g₁ * (pPair 0 + pPair 1) + 1)) (pPair 0) :=
    hlin1.log h1_pos.ne'
  have hlog2_d : HasDerivAt (fun x ↦ Real.log (1 + g₁ * x))
      (g₁ / (1 + g₁ * pPair 0)) (pPair 0) :=
    hlin2.log h2_pos.ne'
  have hφ : HasDerivAt φ
      ((g₁ * (pPair 1 + P_s) * (-g₁ / (g₁ * (pPair 0 + pPair 1) + 1) ^ 2) -
          (g₁ / (g₁ * (pPair 0 + pPair 1) + 1) - g₁ / (1 + g₁ * pPair 0))) /
        (Real.log 2 * (P_s + pPair 1) ^ 2)) (pPair 0) := by
    have hnum := hinv.sub (hlog1.sub hlog2_d)
    have hdiv := (hnum.div_const (Real.log 2 * (P_s + pPair 1) ^ 2)).sub_const
      (κ * Real.exp (κ * pPair 1))
    refine (hdiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
    simp only [φ, div_eq_mul_inv, Pi.sub_apply]
  refine (hφ.congr_of_eventuallyEq hev).congr_deriv ?_
  have ha : g₁ * (pPair 0 + pPair 1) + 1 ≠ 0 := h1_pos.ne'
  have hb : 1 + g₁ * pPair 0 ≠ 0 := h2_pos.ne'
  have hc : P_s + pPair 1 ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show g₁ * pPair 1 + g₁ * pPair 0 + 1 = g₁ * (pPair 0 + pPair 1) + 1 by ring,
    show g₁ * pPair 0 + 1 = 1 + g₁ * pPair 0 by ring]
  field_simp
  ring

/-- **Theorem 2 (Mixed-Partial Threshold Characterization, eq. (27))**: at any nonnegative power
profile $(p_{n,0}, p_{n,1})$ with $0 < |h_{n,1}|^2$ and $0 \le \tau < T$, the CE user's mixed
partial derivative satisfies
$\frac{\partial^2 f_{n,1}}{\partial p_{n,1} \partial p_{n,0}} \ge 0$ if and only if
$$p_{n,1} \ge \sqrt{\frac{(P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})(p_{n,0} |h_{n,1}|^2 + 1)}
{|h_{n,1}|^2}}.$$ -/
theorem mixedDeriv_intraPairUtility_one_nonneg_iff (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (κ : ℝ) (n : Fin net.numPairs) (pPair : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1) (hp0 : 0 ≤ pPair 0) (hp1 : 0 ≤ pPair 1) :
    0 ≤ deriv (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
      (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0)) (pPair 1) ↔
      Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
        (beamformedGain net x₀ y₀ q n 1 * pPair 0 + 1) / beamformedGain net x₀ y₀ q n 1) ≤
        pPair 1 := by
  have heq : (fun y ↦ deriv (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1
      (Function.update (Function.update pPair 1 y) 0 x)) (pPair 0)) =
      fun y ↦ deriv (fun x ↦ logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ x y) (pPair 0) := by
    ext y
    congr 1
    ext x
    exact intraPairUtility_one_update_eq net x₀ y₀ τ wPU q κ n pPair x y
  rw [heq]
  exact mixedDeriv_logRatioDivSubExp_nonneg_iff 1 κ hg
    (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) hp0 hp1

/-- Rectangular strategy space $\mathcal{P}_n(p^{\min}, p^{\max}) = \prod_{k \in \{0, 1\}}
[p_k^{\min}, p_k^{\max}]$ for the two-player intra-pair NOMA power allocation game. -/
def intraPairBox (pMin pMax : Fin 2 → ℝ) : Fin 2 → Set ℝ :=
  fun k ↦ Set.Icc (pMin k) (pMax k)

/-- Definitional equation for `Papers.arxiv_2204_09350.intraPairBox`. -/
theorem intraPairBox_def (pMin pMax : Fin 2 → ℝ) :
    intraPairBox pMin pMax = fun k ↦ Set.Icc (pMin k) (pMax k) :=
  rfl

@[simp, grind =]
theorem intraPairBox_apply (pMin pMax : Fin 2 → ℝ) (k : Fin 2) :
    intraPairBox pMin pMax k = Set.Icc (pMin k) (pMax k) :=
  rfl

private lemma not_increasingDifferences_logRatioDivSubExp_of_lt {a c : ℝ} (d κ : ℝ)
    {x₁ x₂ y₁ y₂ : ℝ} (ha : 0 < a) (hc : 0 < c) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂)
    (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ < y₂) (hlt : y₁ < Real.sqrt (c * (a * x₂ + 1) / a)) :
    ¬ GameTheory.HasIncreasingDifferencesOn (logRatioDivSubExp a c d κ)
        (Set.Icc x₁ x₂) (Set.Icc y₁ y₂) := by
  intro hid
  have hx₂ : 0 ≤ x₂ := hx₁.trans hx₁₂.le
  have hsq : y₁ ^ 2 < c * (a * x₂ + 1) / a := by
    calc y₁ ^ 2 < (Real.sqrt (c * (a * x₂ + 1) / a)) ^ 2 := pow_lt_pow_left₀ hlt hy₁ two_ne_zero
      _ = c * (a * x₂ + 1) / a := Real.sq_sqrt (by positivity)
  have hca_pos : 0 < c * a := mul_pos hc ha
  have hbound : (a * y₁ ^ 2 - c) / (c * a) < x₂ := by
    rw [div_lt_iff₀ hca_pos]
    have hay : a * y₁ ^ 2 < c * (a * x₂ + 1) := (lt_div_iff₀' ha).mp hsq
    linarith
  let x₀ : ℝ := (max x₁ ((a * y₁ ^ 2 - c) / (c * a)) + x₂) / 2
  have hx₁₀ : x₁ ≤ x₀ := by
    have hmax : x₁ ≤ max x₁ ((a * y₁ ^ 2 - c) / (c * a)) := le_max_left _ _
    have hmax_lt : max x₁ ((a * y₁ ^ 2 - c) / (c * a)) < x₂ := max_lt hx₁₂ hbound
    dsimp only [x₀]
    linarith
  have hx₀₂ : x₀ < x₂ := by
    have hmax_lt : max x₁ ((a * y₁ ^ 2 - c) / (c * a)) < x₂ := max_lt hx₁₂ hbound
    dsimp only [x₀]
    linarith
  have hx₀_nonneg : 0 ≤ x₀ := hx₁.trans hx₁₀
  have hx₀_r : y₁ < Real.sqrt (c * (a * x₀ + 1) / a) := by
    have hmax_lt : (a * y₁ ^ 2 - c) / (c * a) < x₀ := by
      have hle : (a * y₁ ^ 2 - c) / (c * a) ≤ max x₁ ((a * y₁ ^ 2 - c) / (c * a)) :=
        le_max_right _ _
      have hmax_lt' : max x₁ ((a * y₁ ^ 2 - c) / (c * a)) < x₂ := max_lt hx₁₂ hbound
      dsimp only [x₀]
      linarith
    have hay0 : y₁ ^ 2 < c * (a * x₀ + 1) / a := by
      rw [lt_div_iff₀' ha]
      nlinarith [(div_lt_iff₀ hca_pos).mp hmax_lt]
    simpa [Real.sqrt_sq hy₁] using Real.sqrt_lt_sqrt (sq_nonneg y₁) hay0
  let r₀ : ℝ := Real.sqrt (c * (a * x₀ + 1) / a)
  let y₀ : ℝ := min y₂ ((y₁ + r₀) / 2)
  have hy₁₀ : y₁ < y₀ := lt_min hy₁₂ (by dsimp only [r₀]; linarith)
  have hy₀₂ : y₀ ≤ y₂ := min_le_left _ _
  have hy₀_r : y₀ < r₀ := (min_le_right _ _).trans_lt (by dsimp only [r₀]; linarith)
  have hy₀_nonneg : 0 ≤ y₀ := hy₁.trans hy₁₀.le
  have hderiv_lt : ∀ x ∈ Set.Icc x₀ x₂,
      deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₀) x <
        deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₁) x := by
    intro x hx
    let ψ : ℝ → ℝ := fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x
    have hcont : ContinuousOn ψ (Set.Icc y₁ y₀) := fun y' hy' ↦
      (hasDerivAt_mixed_logRatioDivSubExp d κ ha hc
        (hx₀_nonneg.trans hx.1) (hy₁.trans hy'.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ y' ∈ interior (Set.Icc y₁ y₀), HasDerivWithinAt ψ (deriv ψ y')
        (interior (Set.Icc y₁ y₀)) y' := by
      intro y' hy'
      rw [interior_Icc] at hy'
      have hd := hasDerivAt_mixed_logRatioDivSubExp d κ ha hc
        (hx₀_nonneg.trans hx.1) (hy₁.trans hy'.1.le)
      exact hd.deriv ▸ hd.hasDerivWithinAt
    have hneg : ∀ y' ∈ interior (Set.Icc y₁ y₀), deriv ψ y' < 0 := by
      intro y' hy'
      rw [interior_Icc] at hy'
      have hy'r : y' < Real.sqrt (c * (a * x + 1) / a) := by
        have hr_mono : r₀ ≤ Real.sqrt (c * (a * x + 1) / a) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith [hx.1]) hc.le) ha.le)
        exact (hy'.2.trans hy₀_r).trans_le hr_mono
      exact not_le.mp ((mixedDeriv_logRatioDivSubExp_nonneg_iff d κ ha hc
        (hx₀_nonneg.trans hx.1) (hy₁.trans hy'.1.le)).not.mpr (not_le.mpr hy'r))
    exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc y₁ y₀) hcont hderiv hneg
      ⟨le_rfl, hy₁₀.le⟩ ⟨hy₁₀.le, le_rfl⟩ hy₁₀
  let h : ℝ → ℝ := fun x ↦
    logRatioDivSubExp a c d κ x y₀ - logRatioDivSubExp a c d κ x y₁
  have hcont_h : ContinuousOn h (Set.Icc x₀ x₂) := fun x hx ↦
    ((hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₀_nonneg.trans hx.1)
        hy₀_nonneg).continuousAt.sub
      (hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₀_nonneg.trans hx.1)
        hy₁).continuousAt).continuousWithinAt
  have hderiv_h : ∀ x ∈ interior (Set.Icc x₀ x₂),
      HasDerivWithinAt h (deriv h x) (interior (Set.Icc x₀ x₂)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hd := (hasDerivAt_logRatioDivSubExp_left d κ ha hc
      (hx₀_nonneg.trans hx.1.le) hy₀_nonneg).sub
      (hasDerivAt_logRatioDivSubExp_left d κ ha hc
        (hx₀_nonneg.trans hx.1.le) hy₁)
    exact hd.deriv ▸ hd.hasDerivWithinAt
  have hneg_h : ∀ x ∈ interior (Set.Icc x₀ x₂), deriv h x < 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc x₀ x₂ := interior_subset hx
    have hd2 := hasDerivAt_logRatioDivSubExp_left d κ ha hc
      (hx₀_nonneg.trans hxIcc.1) hy₀_nonneg
    have hd1 := hasDerivAt_logRatioDivSubExp_left d κ ha hc
      (hx₀_nonneg.trans hxIcc.1) hy₁
    have hsub : deriv h x =
        deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₀) x -
          deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₁) x :=
      deriv_fun_sub hd2.differentiableAt hd1.differentiableAt
    rw [hsub]
    exact sub_neg.mpr (hderiv_lt x hxIcc)
  have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x₀ x₂) hcont_h hderiv_h hneg_h
    ⟨le_rfl, hx₀₂.le⟩ ⟨hx₀₂.le, le_rfl⟩ hx₀₂
  have hineq := hid x₀ ⟨hx₁₀, hx₀₂.le⟩ x₂ ⟨hx₁₀.trans hx₀₂.le, le_rfl⟩ hx₀₂.le
    y₁ ⟨le_rfl, hy₁₀.le.trans hy₀₂⟩ y₀ ⟨hy₁₀.le, hy₀₂⟩ hy₁₀.le
  dsimp only [h] at hanti
  linarith

/-- Sufficient condition for rectangular-box supermodularity of $\mathcal{G}_n$ on
$\prod_{k \in \{0, 1\}} [p_k^{\min}, p_k^{\max}]$. -/
theorem isSupermodularGameOn_intraPair_of_le (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1)
    (hpMin0 : 0 ≤ pMin 0)
    (hle : Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
      (beamformedGain net x₀ y₀ q n 1 * pMax 0 + 1) / beamformedGain net x₀ y₀ q n 1) ≤
      pMin 1) :
    GameTheory.IsSupermodularGameOn (intraPairBox pMin pMax)
      (intraPairUtility net x₀ y₀ τ wPU q κ n) := by
  refine (GameTheory.isSupermodularGameOn_iff (X := fun _ : Fin 2 ↦ ℝ)).mpr
    ⟨fun k ↦ by rw [intraPairBox_apply]; exact GameTheory.isSublatticeOn_Icc _ _,
      fun k _ _ ↦ GameTheory.isSupermodularOn_of_linearOrder _ _, fun i j hij x _ ↦ ?_⟩
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩ <;>
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
  · exact absurd rfl hij
  · intro y₀₁ _ y₀₂ _ _ y₁₁ _ y₁₂ _ _
    dsimp only
    rw [intraPairUtility_zero, intraPairUtility_zero, intraPairUtility_zero, intraPairUtility_zero,
      Function.update_self, Function.update_self, Function.update_self, Function.update_self]
    exact (add_comm _ _).le
  · have hPs := systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT
    have hid : GameTheory.HasIncreasingDifferencesOn
        (logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
          (systemCircuitPower net x₀ y₀ τ wPU) 1 κ)
        (Set.Icc (pMin 0) (pMax 0)) (Set.Icc (pMin 1) (pMax 1)) := by
      intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
      have hle' : Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
          (beamformedGain net x₀ y₀ q n 1 * x₂ + 1) / beamformedGain net x₀ y₀ q n 1) ≤
          pMin 1 :=
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith [hx₂.2]) hPs.le) hg.le)).trans hle
      rw [add_comm]
      exact increasingDifferences_logRatioDivSubExp 1 κ hg hPs
        (hpMin0.trans hx₁.1) hx hle' hy₁.1 hy
    have hswap := hid.swap
    intro y₁₁ hy₁₁ y₁₂ hy₁₂ hy₁ y₀₁ hy₀₁ y₀₂ hy₀₂ hy₀
    rw [intraPairBox_apply] at hy₁₁ hy₁₂ hy₀₁ hy₀₂
    dsimp only
    rw [intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n x y₀₂ y₁₁,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n x y₀₁ y₁₂,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n x y₀₁ y₁₁,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n x y₀₂ y₁₂]
    exact hswap y₁₁ hy₁₁ y₁₂ hy₁₂ hy₁ y₀₁ hy₀₁ y₀₂ hy₀₂ hy₀
  · exact absurd rfl hij

/-- **Theorem 2 (Rectangular-Box Supermodularity Characterization)**: on any nondegenerate
compact power box $\prod_{k \in \{0, 1\}} [p_k^{\min}, p_k^{\max}]$ with
$0 \le p_k^{\min} < p_k^{\max}$, $0 \le \tau < T$, and $0 < |h_{n,1}|^2$, the intra-pair NOMA
game $\mathcal{G}_n$ is a supermodular game if and only if
$$\sqrt{\frac{(P_{\mathrm{uav}} + 2 N P_{\mathrm{user}})(p_0^{\max} |h_{n,1}|^2 + 1)}
{|h_{n,1}|^2}} \le p_1^{\min}.$$ -/
theorem isSupermodularGameOn_intraPair_iff (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1)
    (hpMin0 : 0 ≤ pMin 0) (hp0 : pMin 0 < pMax 0)
    (hpMin1 : 0 ≤ pMin 1) (hp1 : pMin 1 < pMax 1) :
    GameTheory.IsSupermodularGameOn (intraPairBox pMin pMax)
        (intraPairUtility net x₀ y₀ τ wPU q κ n) ↔
      Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
        (beamformedGain net x₀ y₀ q n 1 * pMax 0 + 1) / beamformedGain net x₀ y₀ q n 1) ≤
        pMin 1 := by
  refine ⟨fun hgame ↦ ?_, fun hle ↦
    isSupermodularGameOn_intraPair_of_le net x₀ y₀ τ κ wPU q n pMin pMax
      hτ0 hτT hg hpMin0 hle⟩
  have hpMin_mem : pMin ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax) := by
    intro k _
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩
    · exact ⟨le_rfl, hp0.le⟩
    · exact ⟨le_rfl, hp1.le⟩
  have hid := hgame.increasingDifferences (by decide : (1 : Fin 2) ≠ 0) hpMin_mem
  have hlog_id : GameTheory.HasIncreasingDifferencesOn
      (logRatioDivSubExp (beamformedGain net x₀ y₀ q n 1)
        (systemCircuitPower net x₀ y₀ τ wPU) 1 κ)
      (Set.Icc (pMin 0) (pMax 0)) (Set.Icc (pMin 1) (pMax 1)) := by
    have hswap := hid.swap
    intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
    have h := hswap x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
    dsimp only at h
    rw [intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n pMin x₂ y₁,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n pMin x₁ y₂,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n pMin x₁ y₁,
      intraPairUtility_one_update_swap_eq net x₀ y₀ τ wPU q κ n pMin x₂ y₂] at h
    exact h
  by_contra! hlt
  exact not_increasingDifferences_logRatioDivSubExp_of_lt 1 κ hg
    (systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT) hpMin0 hp0 hpMin1 hp1 hlt hlog_id

end Theorem2Supermodularity

end Papers.arxiv_2204_09350

end
