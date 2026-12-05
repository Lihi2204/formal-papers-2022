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

public import Papers.arxiv_2204_09350.UAVPlacementDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Section III-C: UAV Placement Subproblem, KKT Conditions, and Dual Updates

Formalization of the UAV horizontal placement subproblem $\mathbf{P5}$ (`equP5`), the corrected
maximization Lagrangian and KKT conditions, the dual subgradient multiplier updates (`multi1`–
`multi4`), the printed Lagrangian derivative formulas (`eqn_long1`, `eqn_long2`), and an
intended-domain witness on `tableNomaNetwork` (`arXiv:2204.09350v1`, Section III-C).

## Main declarations

* `Papers.arxiv_2204_09350.IsFeasibleP5`, `Papers.arxiv_2204_09350.IsOptimalP5`,
  `Papers.arxiv_2204_09350.IsFeasibleP1.to_isFeasibleP5`,
  `Papers.arxiv_2204_09350.isFeasibleP1_iff_isFeasibleP5_and`: feasibility and global optimality
  predicates for the UAV placement box subproblem $\mathbf{P5}$ and exact decomposition of
  $\mathbf{P1}$ feasibility.
* `Papers.arxiv_2204_09350.uavLagrangianPrinted`, `Papers.arxiv_2204_09350.uavLagrangian`,
  `Papers.arxiv_2204_09350.IsKKTP5`, `Papers.arxiv_2204_09350.interior_kkt_multipliers_zero`:
  printed vs repaired maximization Lagrangians, KKT optimality conditions, and vanishing interior
  Lagrange multipliers.
* `Papers.arxiv_2204_09350.uavDualUpdate1`, `Papers.arxiv_2204_09350.uavDualUpdate2`,
  `Papers.arxiv_2204_09350.uavDualUpdate3`, `Papers.arxiv_2204_09350.uavDualUpdate4`,
  `Papers.arxiv_2204_09350.uavDualFixedPoint_iff_kkt_dual`: projected dual subgradient updates
  (`multi1`–`multi4`) and fixed-point equivalence with primal box feasibility and complementary
  slackness.
* `Papers.arxiv_2204_09350.uavLagrangianDerivPrintedX`,
  `Papers.arxiv_2204_09350.uavLagrangianDerivPrintedY`: printed derivative formulas (`eqn_long1`,
  `eqn_long2`).
* `Papers.arxiv_2204_09350.exists_feasibleP5_tableNomaNetwork`: non-degenerate $\mathbf{P5}$
  witness on `tableNomaNetwork`.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-C (`ll. 724–755`, `equP5`): `IsFeasibleP5`, `IsOptimalP5`,
    `uavLagrangianPrinted`, `uavLagrangian`, `IsKKTP5`, `interior_kkt_multipliers_zero`.
  * Section III-C (`ll. 756–794`, `eqn_long1`, `eqn_long2`):
    `uavLagrangianDerivPrintedX`, `uavLagrangianDerivPrintedY`.
  * Section III-C (`ll. 795–822`, `multi1`–`multi4`, Algorithm 3):
    `uavDualUpdate1`–`uavDualUpdate4`, `uavDualFixedPoint_iff_kkt_dual`.

## Formalization Notes

See `Papers/arxiv_2204_09350/UAVPlacementErrata.lean` for concrete $\mathbf{P1}$-feasible
counterexamples documenting non-concavity of $\mathbf{P5}$, multiplier sign reversal in
`uavLagrangianPrinted`, and discrepancies in `eqn_long1`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section ProblemP5AndKKT

/-- Feasibility predicate for the UAV horizontal placement subproblem $\mathbf{P5}$ (`equP5`,
box constraints `C5` and `C6`): $x_{\min} \le x_0 \le x_{\max}$ and
$y_{\min} \le y_0 \le y_{\max}$. -/
def IsFeasibleP5 (net : NomaNetwork) (x₀ y₀ : ℝ) : Prop :=
  (net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧ (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsFeasibleP5`. -/
theorem isFeasibleP5_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    IsFeasibleP5 net x₀ y₀ =
      ((net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧ (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax)) :=
  rfl

@[simp, grind =]
theorem isFeasibleP5_iff (net : NomaNetwork) (x₀ y₀ : ℝ) :
    IsFeasibleP5 net x₀ y₀ ↔
      (net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧ (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax) :=
  Iff.rfl

/-- Global optimality predicate for the UAV horizontal placement subproblem $\mathbf{P5}$
(`equP5`). -/
def IsOptimalP5 (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ : ℝ) : Prop :=
  IsFeasibleP5 net x₀ y₀ ∧
    ∀ x₀' y₀', IsFeasibleP5 net x₀' y₀' →
      energyEfficiency net x₀' y₀' τ wPU q p α ≤ energyEfficiency net x₀ y₀ τ wPU q p α

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP5`. -/
theorem isOptimalP5_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ : ℝ) :
    IsOptimalP5 net τ wPU q p α x₀ y₀ =
      (IsFeasibleP5 net x₀ y₀ ∧
        ∀ x₀' y₀', IsFeasibleP5 net x₀' y₀' →
          energyEfficiency net x₀' y₀' τ wPU q p α ≤
            energyEfficiency net x₀ y₀ τ wPU q p α) :=
  rfl

/-- Projection of $\mathbf{P1}$ feasibility onto the UAV placement subproblem $\mathbf{P5}$. -/
theorem IsFeasibleP1.to_isFeasibleP5 {net : NomaNetwork} {x₀ y₀ τ : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p : Fin net.numPairs → ℝ} {α : Fin net.numPairs → Fin 2 → ℝ}
    (h : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    IsFeasibleP5 net x₀ y₀ := by
  rcases h with ⟨_, _, _, _, _, hx, hy, _, _, _, _⟩
  exact ⟨hx, hy⟩

/-- Exact equivalence between joint $\mathbf{P1}$ feasibility and $\mathbf{P5}$ feasibility
combined with power, WPT time, rate QoS, and intra-pair NOMA simplex constraints. -/
theorem isFeasibleP1_iff_isFeasibleP5_and (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsFeasibleP1 net x₀ y₀ τ wPU q p α ↔
      IsFeasibleP5 net x₀ y₀ ∧
        (∀ n, 0 ≤ p n) ∧
        (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
        (0 ≤ τ ∧ τ < net.cycleTime) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (∀ n k, 0 ≤ α n k) ∧
        (∀ n, α n 0 + α n 1 = 1) ∧
        (∀ n, α n 0 ≤ α n 1) ∧
        (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower) := by
  rw [isFeasibleP1_def, isFeasibleP5_def]
  tauto

/-- Printed Lagrangian function in Section III-C of `arXiv:2204.09350v1`:
$$\mathcal{L}_{\mathrm{printed}} = \Xi_{\mathrm{EE}} + \gamma_1(x_{\min} - x_0) +
\gamma_2(x_0 - x_{\max}) + \gamma_3(y_{\min} - y_0) + \gamma_4(y_0 - y_{\max}).$$ -/
noncomputable def uavLagrangianPrinted (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) : ℝ :=
  energyEfficiency net x₀ y₀ τ wPU q p α +
    γ₁ * (net.xMin - x₀) + γ₂ * (x₀ - net.xMax) +
    γ₃ * (net.yMin - y₀) + γ₄ * (y₀ - net.yMax)

/-- Definitional equation for `Papers.arxiv_2204_09350.uavLagrangianPrinted`. -/
theorem uavLagrangianPrinted_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    uavLagrangianPrinted net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ =
      energyEfficiency net x₀ y₀ τ wPU q p α +
        γ₁ * (net.xMin - x₀) + γ₂ * (x₀ - net.xMax) +
        γ₃ * (net.yMin - y₀) + γ₄ * (y₀ - net.yMax) :=
  rfl

@[simp, grind =]
theorem uavLagrangianPrinted_apply (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    uavLagrangianPrinted net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ =
      energyEfficiency net x₀ y₀ τ wPU q p α +
        γ₁ * (net.xMin - x₀) + γ₂ * (x₀ - net.xMax) +
        γ₃ * (net.yMin - y₀) + γ₄ * (y₀ - net.yMax) :=
  rfl

/-- Repaired maximization Lagrangian for subproblem $\mathbf{P5}$:
$$\mathcal{L}(x_0, y_0, \boldsymbol{\gamma}) = \Xi_{\mathrm{EE}}(x_0, y_0) -
\gamma_1(x_{\min} - x_0) - \gamma_2(x_0 - x_{\max}) -
\gamma_3(y_{\min} - y_0) - \gamma_4(y_0 - y_{\max}),$$
so that $\gamma_i \ge 0$ enters with positive sign when penalizing constraint violations. -/
noncomputable def uavLagrangian (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) : ℝ :=
  energyEfficiency net x₀ y₀ τ wPU q p α -
    γ₁ * (net.xMin - x₀) - γ₂ * (x₀ - net.xMax) -
    γ₃ * (net.yMin - y₀) - γ₄ * (y₀ - net.yMax)

/-- Definitional equation for `Papers.arxiv_2204_09350.uavLagrangian`. -/
theorem uavLagrangian_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    uavLagrangian net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ =
      energyEfficiency net x₀ y₀ τ wPU q p α -
        γ₁ * (net.xMin - x₀) - γ₂ * (x₀ - net.xMax) -
        γ₃ * (net.yMin - y₀) - γ₄ * (y₀ - net.yMax) :=
  rfl

@[simp, grind =]
theorem uavLagrangian_apply (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    uavLagrangian net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ =
      energyEfficiency net x₀ y₀ τ wPU q p α -
        γ₁ * (net.xMin - x₀) - γ₂ * (x₀ - net.xMax) -
        γ₃ * (net.yMin - y₀) - γ₄ * (y₀ - net.yMax) :=
  rfl

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for maximization problem $\mathbf{P5}$:
stationarity of the repaired Lagrangian `uavLagrangian`, primal box feasibility, dual
nonnegativity $\gamma_i \ge 0$, and complementary slackness. -/
def IsKKTP5 (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) : Prop :=
  HasDerivAt (fun x ↦ uavLagrangian net τ wPU q p α x y₀ γ₁ γ₂ γ₃ γ₄) 0 x₀ ∧
    HasDerivAt (fun y ↦ uavLagrangian net τ wPU q p α x₀ y γ₁ γ₂ γ₃ γ₄) 0 y₀ ∧
    IsFeasibleP5 net x₀ y₀ ∧
    (0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ γ₃ ∧ 0 ≤ γ₄) ∧
    (γ₁ * (net.xMin - x₀) = 0 ∧ γ₂ * (x₀ - net.xMax) = 0 ∧
      γ₃ * (net.yMin - y₀) = 0 ∧ γ₄ * (y₀ - net.yMax) = 0)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsKKTP5`. -/
theorem isKKTP5_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    IsKKTP5 net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ =
      (HasDerivAt (fun x ↦ uavLagrangian net τ wPU q p α x y₀ γ₁ γ₂ γ₃ γ₄) 0 x₀ ∧
        HasDerivAt (fun y ↦ uavLagrangian net τ wPU q p α x₀ y γ₁ γ₂ γ₃ γ₄) 0 y₀ ∧
        IsFeasibleP5 net x₀ y₀ ∧
        (0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ γ₃ ∧ 0 ≤ γ₄) ∧
        (γ₁ * (net.xMin - x₀) = 0 ∧ γ₂ * (x₀ - net.xMax) = 0 ∧
          γ₃ * (net.yMin - y₀) = 0 ∧ γ₄ * (y₀ - net.yMax) = 0)) :=
  rfl

@[simp, grind =]
theorem isKKTP5_iff (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ) :
    IsKKTP5 net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄ ↔
      HasDerivAt (fun x ↦ uavLagrangian net τ wPU q p α x y₀ γ₁ γ₂ γ₃ γ₄) 0 x₀ ∧
        HasDerivAt (fun y ↦ uavLagrangian net τ wPU q p α x₀ y γ₁ γ₂ γ₃ γ₄) 0 y₀ ∧
        IsFeasibleP5 net x₀ y₀ ∧
        (0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ γ₃ ∧ 0 ≤ γ₄) ∧
        (γ₁ * (net.xMin - x₀) = 0 ∧ γ₂ * (x₀ - net.xMax) = 0 ∧
          γ₃ * (net.yMin - y₀) = 0 ∧ γ₄ * (y₀ - net.yMax) = 0) :=
  Iff.rfl

/-- Strict interior complementarity (`ll. 754–755`): whenever the UAV lies strictly inside the
placement box $x_{\min} < x_0 < x_{\max}$ and $y_{\min} < y_0 < y_{\max}$, all four KKT Lagrange
multipliers vanish ($\gamma_1 = \gamma_2 = \gamma_3 = \gamma_4 = 0$). -/
theorem interior_kkt_multipliers_zero (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ)
    (hkkt : IsKKTP5 net τ wPU q p α x₀ y₀ γ₁ γ₂ γ₃ γ₄)
    (hxMin : net.xMin < x₀) (hxMax : x₀ < net.xMax)
    (hyMin : net.yMin < y₀) (hyMax : y₀ < net.yMax) :
    γ₁ = 0 ∧ γ₂ = 0 ∧ γ₃ = 0 ∧ γ₄ = 0 := by
  rcases hkkt with ⟨_, _, _, _, hcs1, hcs2, hcs3, hcs4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp hcs1).resolve_right (sub_ne_zero.mpr hxMin.ne)
  · exact (mul_eq_zero.mp hcs2).resolve_right (sub_ne_zero.mpr hxMax.ne)
  · exact (mul_eq_zero.mp hcs3).resolve_right (sub_ne_zero.mpr hyMin.ne)
  · exact (mul_eq_zero.mp hcs4).resolve_right (sub_ne_zero.mpr hyMax.ne)

/-- Projected dual subgradient update for $\gamma_1$ (`multi1`, `l. 798`):
$\gamma_1(\omega + 1) = [\gamma_1(\omega) - \psi_{\gamma_1}(x_0 - x_{\min})]^+$. -/
def uavDualUpdate1 (γ₁ ψ₁ xMin x₀ : ℝ) : ℝ :=
  max 0 (γ₁ - ψ₁ * (x₀ - xMin))

/-- Definitional equation for `Papers.arxiv_2204_09350.uavDualUpdate1`. -/
theorem uavDualUpdate1_def (γ₁ ψ₁ xMin x₀ : ℝ) :
    uavDualUpdate1 γ₁ ψ₁ xMin x₀ = max 0 (γ₁ - ψ₁ * (x₀ - xMin)) :=
  rfl

@[simp, grind =]
theorem uavDualUpdate1_apply (γ₁ ψ₁ xMin x₀ : ℝ) :
    uavDualUpdate1 γ₁ ψ₁ xMin x₀ = max 0 (γ₁ - ψ₁ * (x₀ - xMin)) :=
  rfl

/-- Projected dual subgradient update for $\gamma_2$ (`multi2`, `l. 799`):
$\gamma_2(\omega + 1) = [\gamma_2(\omega) - \psi_{\gamma_2}(x_{\max} - x_0)]^+$. -/
def uavDualUpdate2 (γ₂ ψ₂ xMax x₀ : ℝ) : ℝ :=
  max 0 (γ₂ - ψ₂ * (xMax - x₀))

/-- Definitional equation for `Papers.arxiv_2204_09350.uavDualUpdate2`. -/
theorem uavDualUpdate2_def (γ₂ ψ₂ xMax x₀ : ℝ) :
    uavDualUpdate2 γ₂ ψ₂ xMax x₀ = max 0 (γ₂ - ψ₂ * (xMax - x₀)) :=
  rfl

@[simp, grind =]
theorem uavDualUpdate2_apply (γ₂ ψ₂ xMax x₀ : ℝ) :
    uavDualUpdate2 γ₂ ψ₂ xMax x₀ = max 0 (γ₂ - ψ₂ * (xMax - x₀)) :=
  rfl

/-- Projected dual subgradient update for $\gamma_3$ (`multi3`, `l. 800`):
$\gamma_3(\omega + 1) = [\gamma_3(\omega) - \psi_{\gamma_3}(y_0 - y_{\min})]^+$. -/
def uavDualUpdate3 (γ₃ ψ₃ yMin y₀ : ℝ) : ℝ :=
  max 0 (γ₃ - ψ₃ * (y₀ - yMin))

/-- Definitional equation for `Papers.arxiv_2204_09350.uavDualUpdate3`. -/
theorem uavDualUpdate3_def (γ₃ ψ₃ yMin y₀ : ℝ) :
    uavDualUpdate3 γ₃ ψ₃ yMin y₀ = max 0 (γ₃ - ψ₃ * (y₀ - yMin)) :=
  rfl

@[simp, grind =]
theorem uavDualUpdate3_apply (γ₃ ψ₃ yMin y₀ : ℝ) :
    uavDualUpdate3 γ₃ ψ₃ yMin y₀ = max 0 (γ₃ - ψ₃ * (y₀ - yMin)) :=
  rfl

/-- Projected dual subgradient update for $\gamma_4$ (`multi4`, `l. 801`):
$\gamma_4(\omega + 1) = [\gamma_4(\omega) - \psi_{\gamma_4}(y_{\max} - y_0)]^+$. -/
def uavDualUpdate4 (γ₄ ψ₄ yMax y₀ : ℝ) : ℝ :=
  max 0 (γ₄ - ψ₄ * (yMax - y₀))

/-- Definitional equation for `Papers.arxiv_2204_09350.uavDualUpdate4`. -/
theorem uavDualUpdate4_def (γ₄ ψ₄ yMax y₀ : ℝ) :
    uavDualUpdate4 γ₄ ψ₄ yMax y₀ = max 0 (γ₄ - ψ₄ * (yMax - y₀)) :=
  rfl

@[simp, grind =]
theorem uavDualUpdate4_apply (γ₄ ψ₄ yMax y₀ : ℝ) :
    uavDualUpdate4 γ₄ ψ₄ yMax y₀ = max 0 (γ₄ - ψ₄ * (yMax - y₀)) :=
  rfl

/-- Exact equivalence between fixed points of the four projected dual subgradient updates
(`multi1`–`multi4`) with positive step sizes $\psi_i > 0$ and $\gamma_i \ge 0$ and the
primal box feasibility + complementary slackness conditions of $\mathbf{P5}$. -/
theorem uavDualFixedPoint_iff_kkt_dual (net : NomaNetwork)
    (x₀ y₀ γ₁ γ₂ γ₃ γ₄ ψ₁ ψ₂ ψ₃ ψ₄ : ℝ)
    (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (hψ₃ : 0 < ψ₃) (hψ₄ : 0 < ψ₄)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₄ : 0 ≤ γ₄) :
    (uavDualUpdate1 γ₁ ψ₁ net.xMin x₀ = γ₁ ∧
      uavDualUpdate2 γ₂ ψ₂ net.xMax x₀ = γ₂ ∧
      uavDualUpdate3 γ₃ ψ₃ net.yMin y₀ = γ₃ ∧
      uavDualUpdate4 γ₄ ψ₄ net.yMax y₀ = γ₄) ↔
      IsFeasibleP5 net x₀ y₀ ∧
        (γ₁ * (net.xMin - x₀) = 0 ∧ γ₂ * (x₀ - net.xMax) = 0 ∧
          γ₃ * (net.yMin - y₀) = 0 ∧ γ₄ * (y₀ - net.yMax) = 0) := by
  rw [uavDualUpdate1_apply, uavDualUpdate2_apply, uavDualUpdate3_apply, uavDualUpdate4_apply,
    max_zero_sub_eq_self_iff hψ₁ hγ₁, max_zero_sub_eq_self_iff hψ₂ hγ₂,
    max_zero_sub_eq_self_iff hψ₃ hγ₃, max_zero_sub_eq_self_iff hψ₄ hγ₄,
    isFeasibleP5_iff]
  constructor
  · rintro ⟨⟨hx1, hcs1⟩, ⟨hx2, hcs2⟩, ⟨hy1, hcs3⟩, ⟨hy2, hcs4⟩⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hcs1, hcs2, hcs3, hcs4⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Verbatim printed $x_0$-derivative expression `eqn_long1` (`ll. 757–781`) of the Lagrangian in
Section III-C of `arXiv:2204.09350v1` evaluated at pair index $n$, retaining the steering-vector
norms $|\mathbf{a}(\theta_{n,k})|^2$, distinct precoder norms $|\mathbf{q}_{n,1}|^2$ and
$|\mathbf{q}_{n,2}|^2$, and the WPT beamforming gain $\|\mathbf{H}_{PU} \mathbf{W}_{PU}\|^2$
(with $d_{PU}^{-\beta}$ compensated against the explicit $\mathcal{R}_7^\beta$ factors). -/
noncomputable def uavLagrangianDerivPrintedX (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q₁ q₂ : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (n : Fin net.numPairs) (x₀ y₀ γ₁ γ₂ : ℝ) : ℝ :=
  let M : ℝ := (net.numAntennas : ℝ)
  let N : ℝ := (net.numPairs : ℝ)
  let B : ℝ := net.bandwidth
  let T : ℝ := net.cycleTime
  let β : ℝ := net.pathLossExp
  let β₀ : ℝ := net.refPathLoss
  let steer0Sq : ℝ :=
    ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
      (aodUser net x₀ y₀ n 0)‖ ^ 2
  let steer1Sq : ℝ :=
    ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
      (aodUser net x₀ y₀ n 1)‖ ^ 2
  let q1Sq : ℝ := ‖q₁ n‖ ^ 2
  let q2Sq : ℝ := ‖q₂ n‖ ^ 2
  let Q₁ : ℝ := M * α n 0 * β * β₀ * p n * steer0Sq * q1Sq
  let Q₂ : ℝ := M * α n 1 * β * β₀ * p n * steer1Sq * q2Sq
  let R₁ : ℝ := 2 * x₀ - 2 * net.userPos n 1 0
  let R₇ : ℝ := distPB net x₀ y₀
  let R₈ : ℝ := distUser net x₀ y₀ n 0
  let R₉ : ℝ := distUser net x₀ y₀ n 1
  let R₅ : ℝ := R₉ ^ (β + 1)
  let R₆ : ℝ := 1 + Q₁ * q2Sq / (q1Sq * R₉ ^ β)
  let R₂ : ℝ := Q₂ / (R₆ * R₉ ^ β) + 1
  let R₄ : ℝ := Q₁ / R₈ ^ β + 1
  let hpuSq : ℝ :=
    ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
      EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 * R₇ ^ β
  let R₃ : ℝ := τ * (net.beaconPower + M * net.rfChainPower) +
    T * (net.rotaryWing.p0 + net.rotaryWing.pi + M * net.rfChainPower +
      hpuSq * net.beaconPower * net.harvestEff * τ / ((T - τ) * R₇ ^ β)) +
    2 * N * T * net.userCircuitPower
  let R₁₀ : ℝ := hpuSq * N * net.beaconPower * T * β * net.harvestEff * τ
  R₁₀ * (2 * x₀ - 2 * net.beaconX) * (B * Real.log (R₂ * R₄) / Real.log 2) /
      (2 * R₇ ^ (β + 2) * R₃ ^ 2) -
    N * (T - τ) *
      (B * (Q₂ * R₁ / (2 * R₆ * R₅ * R₉) -
        Q₁ * Q₂ * R₁ * q2Sq / (2 * β * q1Sq * R₆ ^ 2 * R₅ * R₉ ^ (β + 1))) /
        (Real.log 2 * R₂) +
      B * Q₁ * (2 * x₀ - 2 * net.userPos n 0 0) /
        (2 * Real.log 2 * R₄ * R₈ ^ (β + 2))) / R₃ - γ₁ + γ₂

/-- Definitional equation for `Papers.arxiv_2204_09350.uavLagrangianDerivPrintedX`. -/
theorem uavLagrangianDerivPrintedX_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q₁ q₂ : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (n : Fin net.numPairs) (x₀ y₀ γ₁ γ₂ : ℝ) :
    uavLagrangianDerivPrintedX net τ wPU q₁ q₂ p α n x₀ y₀ γ₁ γ₂ =
      let M : ℝ := (net.numAntennas : ℝ)
      let N : ℝ := (net.numPairs : ℝ)
      let B : ℝ := net.bandwidth
      let T : ℝ := net.cycleTime
      let β : ℝ := net.pathLossExp
      let β₀ : ℝ := net.refPathLoss
      let steer0Sq : ℝ :=
        ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y₀ n 0)‖ ^ 2
      let steer1Sq : ℝ :=
        ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y₀ n 1)‖ ^ 2
      let q1Sq : ℝ := ‖q₁ n‖ ^ 2
      let q2Sq : ℝ := ‖q₂ n‖ ^ 2
      let Q₁ : ℝ := M * α n 0 * β * β₀ * p n * steer0Sq * q1Sq
      let Q₂ : ℝ := M * α n 1 * β * β₀ * p n * steer1Sq * q2Sq
      let R₁ : ℝ := 2 * x₀ - 2 * net.userPos n 1 0
      let R₇ : ℝ := distPB net x₀ y₀
      let R₈ : ℝ := distUser net x₀ y₀ n 0
      let R₉ : ℝ := distUser net x₀ y₀ n 1
      let R₅ : ℝ := R₉ ^ (β + 1)
      let R₆ : ℝ := 1 + Q₁ * q2Sq / (q1Sq * R₉ ^ β)
      let R₂ : ℝ := Q₂ / (R₆ * R₉ ^ β) + 1
      let R₄ : ℝ := Q₁ / R₈ ^ β + 1
      let hpuSq : ℝ :=
        ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
          EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 * R₇ ^ β
      let R₃ : ℝ := τ * (net.beaconPower + M * net.rfChainPower) +
        T * (net.rotaryWing.p0 + net.rotaryWing.pi + M * net.rfChainPower +
          hpuSq * net.beaconPower * net.harvestEff * τ / ((T - τ) * R₇ ^ β)) +
        2 * N * T * net.userCircuitPower
      let R₁₀ : ℝ := hpuSq * N * net.beaconPower * T * β * net.harvestEff * τ
      R₁₀ * (2 * x₀ - 2 * net.beaconX) * (B * Real.log (R₂ * R₄) / Real.log 2) /
          (2 * R₇ ^ (β + 2) * R₃ ^ 2) -
        N * (T - τ) *
          (B * (Q₂ * R₁ / (2 * R₆ * R₅ * R₉) -
            Q₁ * Q₂ * R₁ * q2Sq / (2 * β * q1Sq * R₆ ^ 2 * R₅ * R₉ ^ (β + 1))) /
            (Real.log 2 * R₂) +
          B * Q₁ * (2 * x₀ - 2 * net.userPos n 0 0) /
            (2 * Real.log 2 * R₄ * R₈ ^ (β + 2))) / R₃ - γ₁ + γ₂ :=
  rfl

/-- Verbatim printed $y_0$-derivative expression `eqn_long2` (`ll. 784–787`) of the Lagrangian in
Section III-C of `arXiv:2204.09350v1` evaluated at pair index $n$, retaining the steering-vector
norms $|\mathbf{a}(\theta_{n,k})|^2$, distinct precoder norms $|\mathbf{q}_{n,1}|^2$ and
$|\mathbf{q}_{n,2}|^2$, and the WPT beamforming gain $\|\mathbf{H}_{PU} \mathbf{W}_{PU}\|^2$
(with $d_{PU}^{-\beta}$ compensated against the explicit $\mathcal{R}_7^\beta$ factors). -/
noncomputable def uavLagrangianDerivPrintedY (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q₁ q₂ : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (n : Fin net.numPairs) (x₀ y₀ γ₃ γ₄ : ℝ) : ℝ :=
  let M : ℝ := (net.numAntennas : ℝ)
  let N : ℝ := (net.numPairs : ℝ)
  let B : ℝ := net.bandwidth
  let T : ℝ := net.cycleTime
  let β : ℝ := net.pathLossExp
  let β₀ : ℝ := net.refPathLoss
  let steer0Sq : ℝ :=
    ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
      (aodUser net x₀ y₀ n 0)‖ ^ 2
  let steer1Sq : ℝ :=
    ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
      (aodUser net x₀ y₀ n 1)‖ ^ 2
  let q1Sq : ℝ := ‖q₁ n‖ ^ 2
  let q2Sq : ℝ := ‖q₂ n‖ ^ 2
  let Q₁ : ℝ := M * α n 0 * β * β₀ * p n * steer0Sq * q1Sq
  let Q₂ : ℝ := M * α n 1 * β * β₀ * p n * steer1Sq * q2Sq
  let R₁tilde : ℝ := 2 * y₀ - 2 * net.userPos n 1 1
  let R₇ : ℝ := distPB net x₀ y₀
  let R₈ : ℝ := distUser net x₀ y₀ n 0
  let R₉ : ℝ := distUser net x₀ y₀ n 1
  let R₅ : ℝ := R₉ ^ (β + 1)
  let R₆ : ℝ := 1 + Q₁ * q2Sq / (q1Sq * R₉ ^ β)
  let R₂ : ℝ := Q₂ / (R₆ * R₉ ^ β) + 1
  let R₄ : ℝ := Q₁ / R₈ ^ β + 1
  let hpuSq : ℝ :=
    ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
      EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 * R₇ ^ β
  let R₃ : ℝ := τ * (net.beaconPower + M * net.rfChainPower) +
    T * (net.rotaryWing.p0 + net.rotaryWing.pi + M * net.rfChainPower +
      hpuSq * net.beaconPower * net.harvestEff * τ / ((T - τ) * R₇ ^ β)) +
    2 * N * T * net.userCircuitPower
  let R₁₀ : ℝ := hpuSq * N * net.beaconPower * T * β * net.harvestEff * τ
  R₁₀ * (2 * y₀ - 2 * net.beaconY) * (B * Real.log (R₂ * R₄) / Real.log 2) /
      (2 * R₇ ^ (β + 2) * R₃ ^ 2) -
    N * (T - τ) *
      (B * (Q₂ * R₁tilde / (2 * R₆ * R₅ * R₉) -
        Q₁ * Q₂ * R₁tilde * q2Sq / (2 * β * q1Sq * R₆ ^ 2 * R₅ * R₉ ^ (β + 1))) /
        (Real.log 2 * R₂) +
      B * Q₁ * (2 * y₀ - 2 * net.userPos n 0 1) /
        (2 * Real.log 2 * R₄ * R₈ ^ (β + 2))) / R₃ - γ₃ + γ₄

/-- Definitional equation for `Papers.arxiv_2204_09350.uavLagrangianDerivPrintedY`. -/
theorem uavLagrangianDerivPrintedY_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q₁ q₂ : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (n : Fin net.numPairs) (x₀ y₀ γ₃ γ₄ : ℝ) :
    uavLagrangianDerivPrintedY net τ wPU q₁ q₂ p α n x₀ y₀ γ₃ γ₄ =
      let M : ℝ := (net.numAntennas : ℝ)
      let N : ℝ := (net.numPairs : ℝ)
      let B : ℝ := net.bandwidth
      let T : ℝ := net.cycleTime
      let β : ℝ := net.pathLossExp
      let β₀ : ℝ := net.refPathLoss
      let steer0Sq : ℝ :=
        ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y₀ n 0)‖ ^ 2
      let steer1Sq : ℝ :=
        ‖ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y₀ n 1)‖ ^ 2
      let q1Sq : ℝ := ‖q₁ n‖ ^ 2
      let q2Sq : ℝ := ‖q₂ n‖ ^ 2
      let Q₁ : ℝ := M * α n 0 * β * β₀ * p n * steer0Sq * q1Sq
      let Q₂ : ℝ := M * α n 1 * β * β₀ * p n * steer1Sq * q2Sq
      let R₁tilde : ℝ := 2 * y₀ - 2 * net.userPos n 1 1
      let R₇ : ℝ := distPB net x₀ y₀
      let R₈ : ℝ := distUser net x₀ y₀ n 0
      let R₉ : ℝ := distUser net x₀ y₀ n 1
      let R₅ : ℝ := R₉ ^ (β + 1)
      let R₆ : ℝ := 1 + Q₁ * q2Sq / (q1Sq * R₉ ^ β)
      let R₂ : ℝ := Q₂ / (R₆ * R₉ ^ β) + 1
      let R₄ : ℝ := Q₁ / R₈ ^ β + 1
      let hpuSq : ℝ :=
        ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
          EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 * R₇ ^ β
      let R₃ : ℝ := τ * (net.beaconPower + M * net.rfChainPower) +
        T * (net.rotaryWing.p0 + net.rotaryWing.pi + M * net.rfChainPower +
          hpuSq * net.beaconPower * net.harvestEff * τ / ((T - τ) * R₇ ^ β)) +
        2 * N * T * net.userCircuitPower
      let R₁₀ : ℝ := hpuSq * N * net.beaconPower * T * β * net.harvestEff * τ
      R₁₀ * (2 * y₀ - 2 * net.beaconY) * (B * Real.log (R₂ * R₄) / Real.log 2) /
          (2 * R₇ ^ (β + 2) * R₃ ^ 2) -
        N * (T - τ) *
          (B * (Q₂ * R₁tilde / (2 * R₆ * R₅ * R₉) -
            Q₁ * Q₂ * R₁tilde * q2Sq /
              (2 * β * q1Sq * R₆ ^ 2 * R₅ * R₉ ^ (β + 1))) /
            (Real.log 2 * R₂) +
          B * Q₁ * (2 * y₀ - 2 * net.userPos n 0 1) /
            (2 * Real.log 2 * R₄ * R₈ ^ (β + 2))) / R₃ - γ₃ + γ₄ :=
  rfl

end ProblemP5AndKKT

section IntendedDomainWitness

/-- Non-degenerate intended-domain witness for subproblem $\mathbf{P5}$ on `tableNomaNetwork`:
the origin $(0, 0)$ lies strictly inside the placement box $[-50, 50]^2$, all ground users lie
strictly below the UAV altitude $h = 20$, and `tableNomaNetwork` admits a feasible $\mathbf{P1}$
allocation with strictly positive energy efficiency. -/
theorem exists_feasibleP5_tableNomaNetwork :
    IsFeasibleP5 tableNomaNetwork 0 0 ∧
      tableNomaNetwork.xMin < (0 : ℝ) ∧ (0 : ℝ) < tableNomaNetwork.xMax ∧
      tableNomaNetwork.yMin < (0 : ℝ) ∧ (0 : ℝ) < tableNomaNetwork.yMax ∧
      (∀ n k, tableNomaNetwork.userPos n k 2 < tableNomaNetwork.altitude) ∧
      ∃ (x₀ y₀ τ : ℝ)
        (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
        (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
        (p : Fin tableNomaNetwork.numPairs → ℝ)
        (α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
        IsFeasibleP1 tableNomaNetwork x₀ y₀ τ wPU q p α ∧
          IsFeasibleP5 tableNomaNetwork x₀ y₀ ∧
          0 < energyEfficiency tableNomaNetwork x₀ y₀ τ wPU q p α := by
  obtain ⟨x₀, y₀, τ, wPU, q, p, α, hfeas1, hee_pos⟩ := exists_feasibleP1_tableNomaNetwork
  refine ⟨⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩,
    by simp, by simp, by simp, by simp, fun n k ↦ ?_,
    x₀, y₀, τ, wPU, q, p, α, hfeas1, hfeas1.to_isFeasibleP5, hee_pos⟩
  fin_cases k <;> simp

end IntendedDomainWitness

end Papers.arxiv_2204_09350

end
