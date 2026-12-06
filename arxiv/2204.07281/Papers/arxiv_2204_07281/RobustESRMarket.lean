module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Philip A. Tominac, Victor M.
   Zavala, "Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links",
   arXiv:2204.07281 (v1), https://arxiv.org/abs/2204.07281. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07281.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternative Market Formulation with Robust SOC Upper Bound

Formalization of Section 3.4 (`main_v4.tex:272-316`) and the Appendix proof of Theorem 2
(`main_v4.tex:613-629`) of Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala, *Pricing and
Remunerating Electricity Storage Flexibility Using Virtual Links* (`arXiv:2204.07281v1`).

## Main declarations

- `Papers.arxiv_2204_07281.robustSOCUpper`: conservative upper-bound function `(3.14)` for
  cumulative net state-of-charge change.
- `Papers.arxiv_2204_07281.netSOCChange_le_robustSOCUpper`,
  `Papers.arxiv_2204_07281.netSOCChange_eq_robustSOCUpper_of_ideal`,
  `Papers.arxiv_2204_07281.netSOCChange_lt_robustSOCUpper_of_etaC_lt_one`: exact dominance and
  strict conservativeness properties of `(3.14)`.
- `Papers.arxiv_2204_07281.IsFeasibleRobustESR.energy_upper_exact`,
  `Papers.arxiv_2204_07281.IsFeasibleRobustESR.isFeasibleESR`,
  `Papers.arxiv_2204_07281.esrMarketObj_le_of_isFeasibleRobustESR`: feasible-region inclusion
  showing every feasible allocation of `(3.15)` satisfies the exact SOC upper bound of `(3.9)`.
- `Papers.arxiv_2204_07281.robustESRLagrangian`,
  `Papers.arxiv_2204_07281.IsFeasibleRobustESRRelaxed`,
  `Papers.arxiv_2204_07281.IsLagrangianSaddleRobustESR`,
  `Papers.arxiv_2204_07281.exists_piStar_isLagrangianSaddleRobustESR_of_isOptimalRobustESR`:
  partial Lagrangian of `(3.15)` and LP strong-duality saddle-point existence via
  `Matrix.farkas_affine`.
- `Papers.arxiv_2204_07281.IsFeasibleRobustESRProfitMax`,
  `Papers.arxiv_2204_07281.robustESRProfitObj`,
  `Papers.arxiv_2204_07281.IsOptimalRobustESRProfitMax`,
  `Papers.arxiv_2204_07281.IsLagrangianSaddleRobustESR.isOptimalRobustESRProfitMax`:
  individual robust ESR profit maximization problem `(3.16)` and dual decomposition.
- `Papers.arxiv_2204_07281.robustESRProfitMax_complementarity`,
  `Papers.arxiv_2204_07281.exists_isOptimalRobustESRProfitMax_compl`,
  `Papers.arxiv_2204_07281.robustESR_complementarity`,
  `Papers.arxiv_2204_07281.exists_isOptimalRobustESR_compl`,
  `Papers.arxiv_2204_07281.counterexample_robust_complementarity_zero_bid`:
  Theorem 2 establishing charge/discharge complementarity
  without explicit nonconvex complementarity constraints whenever $\alpha^{sc}_{b,t} +
  \alpha^{sd}_{b,t} > 0$, existence of a complementary optimum whenever $\alpha^{sc}_{b,t} +
  \alpha^{sd}_{b,t} \ge 0$, and a zero-bid sharpness example.

## Source correspondence

- Equation `(3.14)` (`main_v4.tex:275-278`):
  `robustSOCUpper`, `robustSOCUpper_sub_netSOCChange`, `netSOCChange_le_robustSOCUpper`.
- Formulation `(3.15)` (`main_v4.tex:281-293`):
  `IsFeasibleRobustESR` (in `Defs.lean`), `IsFeasibleRobustESR.energy_upper_exact`,
  `esrMarketObj_le_of_isFeasibleRobustESR`.
- Formulation `(3.16)` (`main_v4.tex:298-306`):
  `robustESRLagrangian`, `IsFeasibleRobustESRRelaxed`, `IsLagrangianSaddleRobustESR`,
  `exists_piStar_isLagrangianSaddleRobustESR_of_isOptimalRobustESR`,
  `IsFeasibleRobustESRProfitMax`, `robustESRProfitObj`, `IsOptimalRobustESRProfitMax`,
  `IsLagrangianSaddleRobustESR.isOptimalRobustESRProfitMax`.
- Theorem 2 (`main_v4.tex:308-314` and Appendix `main_v4.tex:613-629`):
  `robustESRProfitMax_complementarity`,
  `exists_isOptimalRobustESRProfitMax_compl`, `robustESR_complementarity`,
  `exists_isOptimalRobustESR_compl`.

## Formalization Notes

- At `main_v4.tex:293`, the prose states that `(3.14)` implies "the feasible region of `(3.9)` is a
  subset of the feasible region of `(3.15)`", reversing the direction of inclusion: because
  `netSOCChange ≤ robustSOCUpper`, the robust upper bound `robustSOCUpper ≤ deltaSUb` in `(3.15e)`
  is tighter than `netSOCChange ≤ deltaSUb` in `(3.9d)`, so the feasible region of `(3.15)` is a
  subset of the feasible region of `(3.9)` (matching the next sentence at `main_v4.tex:293` that
  `(3.15)` compromises the optimal total welfare value).
- In Theorem 2 (`main_v4.tex:308-311`) and its Appendix proof
  (`main_v4.tex:620-628`), the nodal price $\pi^*_{b,t}$ cancels from the objective difference
  $\psi(p^c_b - \epsilon, p^d_b - \epsilon) - \psi(p^c_b, p^d_b) = \sum_{t} (\alpha^{sd}_{b,t} +
  \alpha^{sc}_{b,t}) \epsilon_t$. Strict improvement whenever $\epsilon_t > 0$ requires
  $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$; when $\alpha^{sc}_{b,t} = \alpha^{sd}_{b,t} = 0$,
  an optimal solution satisfying complementarity still exists (`exists_isOptimalRobustESR_compl`),
  while simultaneous charging and discharging can also be optimal
  (`counterexample_robust_complementarity_zero_bid`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_07281

/-! ### Conservative Robust SOC Upper Bound `(3.14)` -/

/-- Conservative robust state-of-charge upper bound `(3.14)` (`main_v4.tex:277`):
$\frac{\eta^c_b}{\eta^d_b} \sum_{t' \le t} (p^c_{b,t'} - p^d_{b,t'})$. -/
@[expose] noncomputable def robustSOCUpper (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) : ℝ :=
  P.netChargeEff * (∑ t' ∈ prefixTimes t, (pC t' - pD t'))

theorem robustSOCUpper_def (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    robustSOCUpper P pC pD t =
      P.netChargeEff * (∑ t' ∈ prefixTimes t, (pC t' - pD t')) :=
  rfl

@[simp]
theorem robustSOCUpper_apply (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    robustSOCUpper P pC pD t =
      P.netChargeEff * (∑ t' ∈ prefixTimes t, (pC t' - pD t')) :=
  rfl

/-- Exact algebraic gap between the conservative robust SOC upper bound `(3.14)` and the true
cumulative net SOC change `(2.2)`:
$\frac{\eta^c_b}{\eta^d_b}\sum_{t'\le t}(p^c_{b,t'} - p^d_{b,t'}) -
\left(\eta^c_b\sum_{t'\le t} p^c_{b,t'} - \frac{1}{\eta^d_b}\sum_{t'\le t} p^d_{b,t'}\right)
= \frac{\eta^c_b(1 - \eta^d_b)}{\eta^d_b}\sum_{t'\le t} p^c_{b,t'} +
\frac{1 - \eta^c_b}{\eta^d_b}\sum_{t'\le t} p^d_{b,t'}$. -/
theorem robustSOCUpper_sub_netSOCChange {P : ESRParams} (hηD : P.etaD ≠ 0) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) :
    robustSOCUpper P pC pD t - netSOCChange P pC pD t =
      (P.etaC * (1 - P.etaD) / P.etaD) * (∑ t' ∈ prefixTimes t, pC t') +
        ((1 - P.etaC) / P.etaD) * (∑ t' ∈ prefixTimes t, pD t') := by
  rw [robustSOCUpper_def, netSOCChange_def, ESRParams.netChargeEff_def, Finset.sum_sub_distrib]
  field_simp [hηD]
  ring

/-- Conservative robust SOC upper bound `(3.14)` (`main_v4.tex:275-278`): for any well-posed ESR
parameters and non-negative charging and discharging powers, the true cumulative net SOC change
never exceeds `robustSOCUpper`. -/
theorem netSOCChange_le_robustSOCUpper {P : ESRParams} (hP : P.WellPosed) {T : ℕ}
    {pC pD : Fin T → ℝ} (hpC : ∀ t, 0 ≤ pC t) (hpD : ∀ t, 0 ≤ pD t) (t : Fin T) :
    netSOCChange P pC pD t ≤ robustSOCUpper P pC pD t := by
  have hgap := robustSOCUpper_sub_netSOCChange hP.etaD_ne_zero pC pD t
  have h1 : 0 ≤ P.etaC * (1 - P.etaD) / P.etaD :=
    div_nonneg (mul_nonneg hP.etaC_nonneg (sub_nonneg.mpr hP.etaD_le_one)) hP.etaD_nonneg
  have h2 : 0 ≤ (1 - P.etaC) / P.etaD :=
    div_nonneg (sub_nonneg.mpr hP.etaC_le_one) hP.etaD_nonneg
  have hsumC : 0 ≤ ∑ t' ∈ prefixTimes t, pC t' := Finset.sum_nonneg fun t' _ ↦ hpC t'
  have hsumD : 0 ≤ ∑ t' ∈ prefixTimes t, pD t' := Finset.sum_nonneg fun t' _ ↦ hpD t'
  have hnonneg : 0 ≤ robustSOCUpper P pC pD t - netSOCChange P pC pD t := by
    rw [hgap]
    exact add_nonneg (mul_nonneg h1 hsumC) (mul_nonneg h2 hsumD)
  linarith

/-- For an ideal lossless ESR ($\eta^c_b = \eta^d_b = 1$), the robust SOC upper bound `(3.14)`
coincides identically with the true cumulative net SOC change. -/
theorem netSOCChange_eq_robustSOCUpper_of_ideal {P : ESRParams}
    (hηC : P.etaC = 1) (hηD : P.etaD = 1) {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    netSOCChange P pC pD t = robustSOCUpper P pC pD t := by
  have hgap := robustSOCUpper_sub_netSOCChange (P := P) (by simp [hηD]) pC pD t
  rw [hηC, hηD] at hgap
  simp only [sub_self, mul_zero, zero_div, zero_mul, add_zero] at hgap
  linarith

/-- Whenever $\eta^c_b < 1$ and cumulative discharging up to $t$ is strictly positive, the robust
SOC upper bound `(3.14)` is strictly conservative (`netSOCChange < robustSOCUpper`). -/
theorem netSOCChange_lt_robustSOCUpper_of_etaC_lt_one {P : ESRParams} (hP : P.WellPosed)
    (hηC : P.etaC < 1) {T : ℕ} {pC pD : Fin T → ℝ}
    (hpC : ∀ t, 0 ≤ pC t) {t : Fin T}
    (hposD : 0 < ∑ t' ∈ prefixTimes t, pD t') :
    netSOCChange P pC pD t < robustSOCUpper P pC pD t := by
  have hgap := robustSOCUpper_sub_netSOCChange hP.etaD_ne_zero pC pD t
  have h1 : 0 ≤ (P.etaC * (1 - P.etaD) / P.etaD) * (∑ t' ∈ prefixTimes t, pC t') :=
    mul_nonneg
      (div_nonneg (mul_nonneg hP.etaC_nonneg (sub_nonneg.mpr hP.etaD_le_one)) hP.etaD_nonneg)
      (Finset.sum_nonneg fun t' _ ↦ hpC t')
  have h2 : 0 < ((1 - P.etaC) / P.etaD) * (∑ t' ∈ prefixTimes t, pD t') :=
    mul_pos (div_pos (sub_pos.mpr hηC) hP.etaD_pos) hposD
  linarith

/-! ### Feasible Region Inclusion (`(3.15)` vs `(3.9)`) -/

/-- Every feasible allocation of the robust ESR market `(3.15)` satisfies the exact cumulative SOC
upper bound `netSOCChange ≤ deltaSUb` of `(3.9)` whenever all ESR parameters are well-posed. -/
theorem IsFeasibleRobustESR.energy_upper_exact {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {x : ESRAllocation N L S D B T}
    (hx : IsFeasibleRobustESR M x) (hP : ∀ b, (M.esrParams b).WellPosed) (b : B) (t : Fin T) :
    netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t ≤ (M.esrParams b).deltaSUb :=
  (netSOCChange_le_robustSOCUpper (hP b) (hx.pC_nonneg b) (hx.pD_nonneg b) t).trans
    (hx.energy_upper_robust b t)

/-- Any feasible allocation of `(3.15)` that additionally satisfies charge/discharge
complementarity delivers a physically feasible ESR schedule in `(2.3)` (and hence `(2.1)`). -/
theorem IsFeasibleRobustESR.isFeasibleESR {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {x : ESRAllocation N L S D B T}
    (hx : IsFeasibleRobustESR M x) {b : B} (hP : (M.esrParams b).WellPosed)
    (hcompl : ∀ t : Fin T, x.pC b t * x.pD b t = 0) :
    IsFeasibleESR (M.esrParams b) (x.pC b) (x.pD b) where
  energy_lower := hx.energy_lower b
  energy_upper _ :=
    (netSOCChange_le_robustSOCUpper hP (hx.pC_nonneg b) (hx.pD_nonneg b) _).trans
      (hx.energy_upper_robust b _)
  power_cap := hx.power_cap b
  pC_nonneg := hx.pC_nonneg b
  pD_nonneg := hx.pD_nonneg b
  compl := hcompl

/-- Optimal value comparison between `(3.9)` and `(3.15)` (`main_v4.tex:293`): if `xBase`
minimizes `esrMarketObj M` over all allocations satisfying the constraints of `(3.9)` (with exact
upper SOC bound `netSOCChange ≤ deltaSUb`), then `esrMarketObj M xBase ≤ esrMarketObj M xRob` for
every allocation `xRob` feasible in `(3.15)`. -/
theorem esrMarketObj_le_of_isFeasibleRobustESR {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xBase xRob : ESRAllocation N L S D B T}
    (hP : ∀ b, (M.esrParams b).WellPosed)
    (hBaseOpt : ∀ x',
      (∀ n t,
        (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x'.f k t) +
            (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x'.p i t) +
            (∑ b ∈ M.esrsAt n, x'.pD b t) =
          (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x'.f k t) +
            (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x'.d j t) +
            (∑ b ∈ M.esrsAt n, x'.pC b t)) →
      M.toSpaceTimeMarket.SatisfiesDCFlow x'.f x'.theta →
      (∀ b t, (M.esrParams b).deltaSLb t ≤ netSOCChange (M.esrParams b) (x'.pC b) (x'.pD b) t) →
      (∀ b t, netSOCChange (M.esrParams b) (x'.pC b) (x'.pD b) t ≤ (M.esrParams b).deltaSUb) →
      (∀ b t, x'.pC b t + x'.pD b t ≤ (M.esrParams b).pMax) →
      (∀ b t, 0 ≤ x'.pC b t) →
      (∀ b t, 0 ≤ x'.pD b t) →
      M.toSpaceTimeMarket.InGridCap x'.d x'.p x'.theta →
      esrMarketObj M xBase ≤ esrMarketObj M x')
    (hxRob : IsFeasibleRobustESR M xRob) :
    esrMarketObj M xBase ≤ esrMarketObj M xRob :=
  hBaseOpt xRob hxRob.nodal_balance hxRob.dc_flow hxRob.energy_lower
    (hxRob.energy_upper_exact hP) hxRob.power_cap hxRob.pC_nonneg hxRob.pD_nonneg hxRob.grid_cap

/-! ### Partial Lagrangian and Robust ESR Profit Maximization `(3.16)` -/

/-- Partial Lagrange function of `(3.15)` obtained by dualizing the nodal power balance constraints
`(3.15b)` with multipliers $\pi_{n,t}$ (`main_v4.tex:226-229, 296`). -/
@[expose] def robustESRLagrangian {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) : ℝ :=
  esrMarketObj M x -
    ∑ n : N, ∑ t : Fin T, pi n t *
      (((∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
          (∑ b ∈ M.esrsAt n, x.pD b t)) -
        ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
          (∑ b ∈ M.esrsAt n, x.pC b t)))

theorem robustESRLagrangian_def {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) :
    robustESRLagrangian M x pi =
      esrMarketObj M x -
        ∑ n : N, ∑ t : Fin T, pi n t *
          (((∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
              (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
              (∑ b ∈ M.esrsAt n, x.pD b t)) -
            ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
              (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
              (∑ b ∈ M.esrsAt n, x.pC b t))) :=
  rfl

/-- At any allocation satisfying nodal power balance `(3.15b)`, the partial Lagrangian equals the
market objective `esrMarketObj M x`. -/
theorem robustESRLagrangian_eq_esrMarketObj_of_nodal_balance {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {x : ESRAllocation N L S D B T}
    (hbal : ∀ n t,
      (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
          (∑ b ∈ M.esrsAt n, x.pD b t) =
        (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
          (∑ b ∈ M.esrsAt n, x.pC b t))
    (pi : N → Fin T → ℝ) :
    robustESRLagrangian M x pi = esrMarketObj M x := by
  rw [robustESRLagrangian_def]
  have hzero :
      (∑ n : N, ∑ t : Fin T, pi n t *
        (((∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
            (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
            (∑ b ∈ M.esrsAt n, x.pD b t)) -
          ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
            (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
            (∑ b ∈ M.esrsAt n, x.pC b t)))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hbal n t, sub_self, mul_zero]
  rw [hzero, sub_zero]

/-- Feasible region of the Lagrangian subproblem for `(3.15)`, retaining `(3.15c)`--`(3.15h)` and
relaxing the nodal power balance `(3.15b)`. -/
structure IsFeasibleRobustESRRelaxed {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : Prop where
  /-- DC power flow equation `(3.15c)`. -/
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  /-- Lower cumulative SOC bound `(3.15d)`. -/
  energy_lower : ∀ b t,
    (M.esrParams b).deltaSLb t ≤ netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  /-- Conservative robust SOC upper bound `(3.15e)`. -/
  energy_upper_robust : ∀ b t,
    robustSOCUpper (M.esrParams b) (x.pC b) (x.pD b) t ≤ (M.esrParams b).deltaSUb
  /-- Power capacity `(3.15f)`. -/
  power_cap : ∀ b t, x.pC b t + x.pD b t ≤ (M.esrParams b).pMax
  /-- Charging power non-negativity `(3.15g)`. -/
  pC_nonneg : ∀ b t, 0 ≤ x.pC b t
  /-- Discharging power non-negativity `(3.15g)`. -/
  pD_nonneg : ∀ b t, 0 ≤ x.pD b t
  /-- Grid capacity constraints `(3.15h)`. -/
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Every feasible allocation of `(3.15)` belongs to the relaxed feasible region. -/
theorem IsFeasibleRobustESR.toIsFeasibleRobustESRRelaxed {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {x : ESRAllocation N L S D B T}
    (hx : IsFeasibleRobustESR M x) : IsFeasibleRobustESRRelaxed M x where
  dc_flow := hx.dc_flow
  energy_lower := hx.energy_lower
  energy_upper_robust := hx.energy_upper_robust
  power_cap := hx.power_cap
  pC_nonneg := hx.pC_nonneg
  pD_nonneg := hx.pD_nonneg
  grid_cap := hx.grid_cap

/-- Primal-dual saddle-point optimality for the robust ESR market `(3.15)`: `xStar` is primal
feasible and minimizes `robustESRLagrangian M · piStar` over `IsFeasibleRobustESRRelaxed M`. -/
@[expose] def IsLagrangianSaddleRobustESR {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T)
    (piStar : N → Fin T → ℝ) : Prop :=
  IsFeasibleRobustESR M xStar ∧
    ∀ x', IsFeasibleRobustESRRelaxed M x' →
      robustESRLagrangian M xStar piStar ≤ robustESRLagrangian M x' piStar

/-- Definitional characterization of `IsLagrangianSaddleRobustESR`. -/
theorem isLagrangianSaddleRobustESR_iff {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T)
    (piStar : N → Fin T → ℝ) :
    IsLagrangianSaddleRobustESR M xStar piStar ↔
      IsFeasibleRobustESR M xStar ∧
        ∀ x', IsFeasibleRobustESRRelaxed M x' →
          robustESRLagrangian M xStar piStar ≤ robustESRLagrangian M x' piStar := by rfl

/-! #### LP Partial-Lagrangian Saddle-Point Existence via Affine Farkas Duality -/

private lemma exists_pi_partial_lagrangian_saddle
    {Var EqIdx IneqIdx : Type*} [Fintype Var] [Fintype EqIdx] [Finite IneqIdx]
    (obj : Var → ℝ) (Aeq : Matrix EqIdx Var ℝ)
    (Aineq : Matrix IneqIdx Var ℝ) (bineq : IneqIdx → ℝ)
    (xStar : Var → ℝ)
    (hxStarEq : Aeq *ᵥ xStar = 0)
    (hxStarIneq : Aineq *ᵥ xStar ≤ bineq)
    (hopt : ∀ x' : Var → ℝ, Aeq *ᵥ x' = 0 → Aineq *ᵥ x' ≤ bineq → obj ⬝ᵥ xStar ≤ obj ⬝ᵥ x') :
    ∃ piStar : EqIdx → ℝ,
      ∀ x' : Var → ℝ, Aineq *ᵥ x' ≤ bineq →
        obj ⬝ᵥ xStar - piStar ⬝ᵥ (Aeq *ᵥ xStar) ≤ obj ⬝ᵥ x' - piStar ⬝ᵥ (Aeq *ᵥ x') := by
  classical
  let _ : Fintype IneqIdx := Fintype.ofFinite IneqIdx
  let M : Matrix ((EqIdx ⊕ EqIdx) ⊕ IneqIdx) Var ℝ := Matrix.of fun r v ↦
    match r with
    | .inl (.inl e) => Aeq e v
    | .inl (.inr e) => -Aeq e v
    | .inr i => Aineq i v
  let rhs : (EqIdx ⊕ EqIdx) ⊕ IneqIdx → ℝ := Sum.elim (Sum.elim 0 0) bineq
  have hM : ∀ x : Var → ℝ, M *ᵥ x ≤ rhs ↔ Aeq *ᵥ x = 0 ∧ Aineq *ᵥ x ≤ bineq := by
    intro x
    refine ⟨fun hMx ↦ ⟨funext fun e ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩, ?_⟩
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hMx (.inl (.inl e))
    · have h := hMx (.inl (.inr e))
      simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at h
      exact neg_nonpos.mp h
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hMx (.inr i)
    · rintro ⟨hEq, hIneq⟩ ((e | e) | i)
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using (congrFun hEq e).le
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, neg_mul, Finset.sum_neg_distrib]
        exact neg_nonpos.mpr (congrFun hEq e).ge
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hIneq i
  have hne : ∃ x : Var → ℝ, M *ᵥ x ≤ rhs := ⟨xStar, (hM xStar).mpr ⟨hxStarEq, hxStarIneq⟩⟩
  have hval : ∀ x : Var → ℝ, M *ᵥ x ≤ rhs → (-obj) ⬝ᵥ x ≤ -(obj ⬝ᵥ xStar) := by
    intro x hx
    rw [neg_dotProduct]
    obtain ⟨hEq, hIneq⟩ := (hM x).mp hx
    exact neg_le_neg (hopt x hEq hIneq)
  obtain ⟨u, hu0, hMu, hurhs⟩ := (M.farkas_affine hne (-obj) (-(obj ⬝ᵥ xStar))).mp hval
  let piStar : EqIdx → ℝ := fun e ↦ u (.inl (.inr e)) - u (.inl (.inl e))
  refine ⟨piStar, fun x' hx' ↦ ?_⟩
  rw [hxStarEq, dotProduct_zero, sub_zero]
  have hcoord : ∀ v : Var,
      obj v - (Aeqᵀ *ᵥ piStar) v = - ∑ i : IneqIdx, Aineq i v * u (.inr i) := by
    intro v
    have hv := congrFun hMu v
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, neg_mul, Pi.neg_apply, Finset.sum_neg_distrib] at hv
    have hAe : (Aeqᵀ *ᵥ piStar) v =
        (∑ e : EqIdx, Aeq e v * u (.inl (.inr e))) -
          ∑ e : EqIdx, Aeq e v * u (.inl (.inl e)) := by
      simp [piStar, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdot :
      obj ⬝ᵥ x' - piStar ⬝ᵥ (Aeq *ᵥ x') =
        - ∑ i : IneqIdx, u (.inr i) * (Aineq *ᵥ x') i := by
    have h1 : piStar ⬝ᵥ (Aeq *ᵥ x') = (Aeqᵀ *ᵥ piStar) ⬝ᵥ x' := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := EqIdx)) (t := Finset.univ (α := Var))]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    rw [h1]
    calc
      obj ⬝ᵥ x' - (Aeqᵀ *ᵥ piStar) ⬝ᵥ x'
          = ∑ v : Var, (obj v - (Aeqᵀ *ᵥ piStar) v) * x' v := by
            simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      _ = ∑ v : Var, (- ∑ i : IneqIdx, Aineq i v * u (.inr i)) * x' v := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [hcoord v]
      _ = - ∑ v : Var, ∑ i : IneqIdx, u (.inr i) * (Aineq i v * x' v) := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
            refine congrArg Neg.neg
              (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
            ring
      _ = - ∑ i : IneqIdx, u (.inr i) * (Aineq *ᵥ x') i := by
            rw [Finset.sum_comm]
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hrhsBound : (∑ i : IneqIdx, u (.inr i) * bineq i) ≤ -(obj ⬝ᵥ xStar) := by
    simpa [rhs, dotProduct, Fintype.sum_sum_type] using hurhs
  have hsumLe :
      (∑ i : IneqIdx, u (.inr i) * (Aineq *ᵥ x') i) ≤ ∑ i : IneqIdx, u (.inr i) * bineq i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hu0 (.inr i))
  linarith

private abbrev AllocVar (N L S D B : Type*) (T : ℕ) :=
  (((D × Fin T) ⊕ (S × Fin T)) ⊕ ((DirectedEdge L × Fin T) ⊕ (N × Fin T))) ⊕
    ((B × Fin T) ⊕ (B × Fin T))

private def toVar {N L S D B : Type*} {T : ℕ} (x : ESRAllocation N L S D B T) :
    AllocVar N L S D B T → ℝ
  | .inl (.inl (.inl (j, t))) => x.d j t
  | .inl (.inl (.inr (i, t))) => x.p i t
  | .inl (.inr (.inl (k, t))) => x.f k t
  | .inl (.inr (.inr (n, t))) => x.theta n t
  | .inr (.inl (b, t)) => x.pC b t
  | .inr (.inr (b, t)) => x.pD b t

private def ofVar {N L S D B : Type*} {T : ℕ} (v : AllocVar N L S D B T → ℝ) :
    ESRAllocation N L S D B T where
  d j t := v (.inl (.inl (.inl (j, t))))
  p i t := v (.inl (.inl (.inr (i, t))))
  f k t := v (.inl (.inr (.inl (k, t))))
  theta n t := v (.inl (.inr (.inr (n, t))))
  pC b t := v (.inr (.inl (b, t)))
  pD b t := v (.inr (.inr (b, t)))

private lemma toVar_ofVar {N L S D B : Type*} {T : ℕ} (v : AllocVar N L S D B T → ℝ) :
    toVar (ofVar v) = v := by
  ext (((⟨j, t⟩ | ⟨i, t⟩) | (⟨k, t⟩ | ⟨n, t⟩)) | (⟨b, t⟩ | ⟨b, t⟩)) <;> rfl

private def objVec {N L S D B : Type*} {T : ℕ} (M : ESRMarket N L S D B T) :
    AllocVar N L S D B T → ℝ
  | .inl (.inl (.inl (j, t))) => -M.alphaD j t
  | .inl (.inl (.inr (i, t))) => M.alphaP i t
  | .inl (.inr (.inl (k, t))) => M.alphaF k t
  | .inl (.inr (.inr _)) => 0
  | .inr (.inl (b, t)) => M.alphaSC b t
  | .inr (.inr (b, t)) => M.alphaSD b t

private lemma objVec_dot_toVar {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    objVec M ⬝ᵥ toVar x = esrMarketObj M x := by
  simp only [objVec, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [esrMarketObj_def, baseMarketObj_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := S)),
    Finset.sum_comm (s := Finset.univ (α := DirectedEdge L)),
    Finset.sum_comm (s := Finset.univ (α := D)),
    Finset.sum_comm (s := Finset.univ (α := B)),
    Finset.sum_comm (s := Finset.univ (α := B))]
  simp only [neg_mul, Finset.sum_neg_distrib]
  abel

private lemma consumersAt_eq {N L S D : Type*} [Fintype D] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.consumersAt n = Finset.univ.filter (fun j ↦ M.conNode j = n) :=
  rfl

private lemma suppliersAt_eq {N L S D : Type*} [Fintype S] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.suppliersAt n = Finset.univ.filter (fun i ↦ M.supNode i = n) :=
  rfl

private lemma edgesRecAt_eq {N L S D : Type*} [Fintype L] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.edgesRecAt n = Finset.univ.filter (fun k ↦ M.edgeRec k = n) :=
  rfl

private lemma edgesSndAt_eq {N L S D : Type*} [Fintype L] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.edgesSndAt n = Finset.univ.filter (fun k ↦ M.edgeSnd k = n) :=
  rfl

private lemma esrsAt_eq {N L S D B : Type*} [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (n : N) :
    M.esrsAt n = Finset.univ.filter (fun b ↦ M.esrNode b = n) :=
  rfl

private def eqMat {N L S D B : Type*} [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T) :
    Matrix (N × Fin T) (AllocVar N L S D B T) ℝ :=
  Matrix.of fun (n, t) v ↦
    match v with
    | .inl (.inl (.inl (j, t'))) => if t' = t ∧ M.conNode j = n then -1 else 0
    | .inl (.inl (.inr (i, t'))) => if t' = t ∧ M.supNode i = n then 1 else 0
    | .inl (.inr (.inl (k, t'))) =>
        if t' = t then
          (if M.edgeRec k = n then 1 else 0) - (if M.edgeSnd k = n then 1 else 0)
        else 0
    | .inl (.inr (.inr _)) => 0
    | .inr (.inl (b, t')) => if t' = t ∧ M.esrNode b = n then -1 else 0
    | .inr (.inr (b, t')) => if t' = t ∧ M.esrNode b = n then 1 else 0

private lemma eqMat_mulVec_toVar_apply {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (n : N) (t : Fin T) :
    (eqMat M *ᵥ toVar x) (n, t) =
      ((∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
          (∑ b ∈ M.esrsAt n, x.pD b t)) -
        ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
          (∑ b ∈ M.esrsAt n, x.pC b t)) := by
  simp only [eqMat, toVar, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero]
  have hd :
      (∑ j : D, ∑ t' : Fin T, (if t' = t ∧ M.conNode j = n then (-1 : ℝ) else 0) * x.d j t') =
        - ∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t := by
    rw [consumersAt_eq]
    simp only [ite_and, ite_mul, zero_mul, neg_one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.sum_neg_distrib]
  have hp :
      (∑ i : S, ∑ t' : Fin T, (if t' = t ∧ M.supNode i = n then (1 : ℝ) else 0) * x.p i t') =
        ∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t := by
    rw [suppliersAt_eq]
    simp only [Finset.sum_filter, ite_and, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hf :
      (∑ k : DirectedEdge L, ∑ t' : Fin T,
        (if t' = t then (if M.edgeRec k = n then (1 : ℝ) else 0) -
          (if M.edgeSnd k = n then 1 else 0) else 0) * x.f k t') =
        (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) -
          ∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t := by
    rw [edgesRecAt_eq, edgesSndAt_eq]
    simp only [Finset.sum_filter, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sub_mul, one_mul, Finset.sum_sub_distrib]
  have hpC :
      (∑ b : B, ∑ t' : Fin T, (if t' = t ∧ M.esrNode b = n then (-1 : ℝ) else 0) * x.pC b t') =
        - ∑ b ∈ M.esrsAt n, x.pC b t := by
    rw [esrsAt_eq]
    simp only [ite_and, ite_mul, zero_mul, neg_one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.sum_neg_distrib]
  have hpD :
      (∑ b : B, ∑ t' : Fin T, (if t' = t ∧ M.esrNode b = n then (1 : ℝ) else 0) * x.pD b t') =
        ∑ b ∈ M.esrsAt n, x.pD b t := by
    rw [esrsAt_eq]
    simp only [Finset.sum_filter, ite_and, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hd, hp, hf, hpC, hpD]
  ring

private structure LinCon (N L S D B : Type*) (T : ℕ) where
  coeff : AllocVar N L S D B T → ℝ
  rhs : ℝ

private def dcFlowCon {N L S D B : Type*} [DecidableEq L] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (sgn : ℝ) (l : L) (t : Fin T) : LinCon N L S D B T where
  coeff
    | .inl (.inr (.inl (k, t'))) =>
        if t' = t then
          (if k = .pos l then sgn else 0) + (if k = .neg l then -sgn else 0)
        else 0
    | .inl (.inr (.inr (n, t'))) =>
        if t' = t then
          (if n = M.lineSnd l then -sgn * M.susceptance l else 0) +
            (if n = M.lineRec l then sgn * M.susceptance l else 0)
        else 0
    | _ => 0
  rhs := 0

private lemma dcFlowCon_dot {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq L] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (sgn : ℝ) (l : L) (t : Fin T) :
    (dcFlowCon M sgn l t).coeff ⬝ᵥ toVar x =
      sgn * (x.f (.pos l) t - x.f (.neg l) t -
        M.susceptance l * (x.theta (M.lineSnd l) t - x.theta (M.lineRec l) t)) := by
  simp only [dcFlowCon, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib]
  ring

private noncomputable def energyLowerCon {N L S D B : Type*} [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (b : B) (t : Fin T) : LinCon N L S D B T where
  coeff
    | .inr (.inl (b', t')) =>
        if b' = b then (if t' ∈ prefixTimes t then -(M.esrParams b).etaC else 0) else 0
    | .inr (.inr (b', t')) =>
        if b' = b then (if t' ∈ prefixTimes t then 1 / (M.esrParams b).etaD else 0) else 0
    | _ => 0
  rhs := -(M.esrParams b).deltaSLb t

private lemma energyLowerCon_dot {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (b : B) (t : Fin T) :
    (energyLowerCon M b t).coeff ⬝ᵥ toVar x =
      -netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t := by
  simp only [energyLowerCon, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, zero_add, ite_mul]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp only [↓reduceIte, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun t' : Fin T ↦ t' ∈ prefixTimes t) = prefixTimes t := by
    ext t'
    simp
  rw [hfilt, netSOCChange_def, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private noncomputable def energyUpperCon {N L S D B : Type*} [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (b : B) (t : Fin T) : LinCon N L S D B T where
  coeff
    | .inr (.inl (b', t')) =>
        if b' = b then (if t' ∈ prefixTimes t then (M.esrParams b).netChargeEff else 0) else 0
    | .inr (.inr (b', t')) =>
        if b' = b then (if t' ∈ prefixTimes t then -(M.esrParams b).netChargeEff else 0) else 0
    | _ => 0
  rhs := (M.esrParams b).deltaSUb

private lemma energyUpperCon_dot {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (b : B) (t : Fin T) :
    (energyUpperCon M b t).coeff ⬝ᵥ toVar x =
      robustSOCUpper (M.esrParams b) (x.pC b) (x.pD b) t := by
  simp only [energyUpperCon, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, zero_add, ite_mul]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp only [↓reduceIte, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun t' : Fin T ↦ t' ∈ prefixTimes t) = prefixTimes t := by
    ext t'
    simp
  rw [hfilt, robustSOCUpper_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private def powerCapCon {N L S D B : Type*} [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (b : B) (t : Fin T) : LinCon N L S D B T where
  coeff
    | .inr (.inl (b', t')) => if b' = b then (if t' = t then 1 else 0) else 0
    | .inr (.inr (b', t')) => if b' = b then (if t' = t then 1 else 0) else 0
    | _ => 0
  rhs := (M.esrParams b).pMax

private lemma powerCapCon_dot {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (b : B) (t : Fin T) :
    (powerCapCon M b t).coeff ⬝ᵥ toVar x = x.pC b t + x.pD b t := by
  simp only [powerCapCon, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single t (fun t' _ ht' ↦ by simp [ht'])
        (fun ht ↦ absurd (Finset.mem_univ t) ht),
      Finset.sum_eq_single t (fun t' _ ht' ↦ by simp [ht'])
        (fun ht ↦ absurd (Finset.mem_univ t) ht)]
  simp

private def varBoundCoeff {Var : Type*} [DecidableEq Var] (v0 : Var) (sgn : ℝ) (v : Var) : ℝ :=
  if v = v0 then sgn else 0

private lemma varBoundCoeff_dot {Var : Type*} [Fintype Var] [DecidableEq Var]
    (v0 : Var) (sgn : ℝ) (x : Var → ℝ) :
    varBoundCoeff v0 sgn ⬝ᵥ x = sgn * x v0 := by
  simp [varBoundCoeff, dotProduct]

private def angleCon {N L S D B : Type*} [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (sgn : ℝ) (k : DirectedEdge L) (t : Fin T) :
    LinCon N L S D B T where
  coeff
    | .inl (.inr (.inr (n, t'))) =>
        if t' = t then
          (if n = M.edgeRec k then sgn else 0) + (if n = M.edgeSnd k then -sgn else 0)
        else 0
    | _ => 0
  rhs := M.deltaThetaBar k t

private lemma angleCon_dot {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T)
    (sgn : ℝ) (k : DirectedEdge L) (t : Fin T) :
    (angleCon M sgn k t).coeff ⬝ᵥ toVar x =
      sgn * (x.theta (M.edgeRec k) t - x.theta (M.edgeSnd k) t) := by
  simp only [angleCon, toVar, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib]
  ring

private abbrev IneqIdx (_N L S D B : Type*) (T : ℕ) :=
  (((L × Fin T) ⊕ (L × Fin T)) ⊕ ((B × Fin T) ⊕ (B × Fin T))) ⊕
    (((B × Fin T) ⊕ ((B × Fin T) ⊕ (B × Fin T))) ⊕
      (((D × Fin T) ⊕ (D × Fin T)) ⊕
        (((S × Fin T) ⊕ (S × Fin T)) ⊕
          ((DirectedEdge L × Fin T) ⊕ (DirectedEdge L × Fin T)))))

private noncomputable def conOf {N L S D B : Type*} [DecidableEq N] [DecidableEq L]
    [DecidableEq B] {T : ℕ}
    [DecidableEq (AllocVar N L S D B T)] (M : ESRMarket N L S D B T) :
    IneqIdx N L S D B T → LinCon N L S D B T
  | .inl (.inl (.inl (l, t))) => dcFlowCon M 1 l t
  | .inl (.inl (.inr (l, t))) => dcFlowCon M (-1) l t
  | .inl (.inr (.inl (b, t))) => energyLowerCon M b t
  | .inl (.inr (.inr (b, t))) => energyUpperCon M b t
  | .inr (.inl (.inl (b, t))) => powerCapCon M b t
  | .inr (.inl (.inr (.inl (b, t)))) => ⟨varBoundCoeff (.inr (.inl (b, t))) (-1), 0⟩
  | .inr (.inl (.inr (.inr (b, t)))) => ⟨varBoundCoeff (.inr (.inr (b, t))) (-1), 0⟩
  | .inr (.inr (.inl (.inl (j, t)))) => ⟨varBoundCoeff (.inl (.inl (.inl (j, t)))) (-1), 0⟩
  | .inr (.inr (.inl (.inr (j, t)))) =>
      ⟨varBoundCoeff (.inl (.inl (.inl (j, t)))) 1, M.dBar j t⟩
  | .inr (.inr (.inr (.inl (.inl (i, t))))) =>
      ⟨varBoundCoeff (.inl (.inl (.inr (i, t)))) (-1), 0⟩
  | .inr (.inr (.inr (.inl (.inr (i, t))))) =>
      ⟨varBoundCoeff (.inl (.inl (.inr (i, t)))) 1, M.pBar i t⟩
  | .inr (.inr (.inr (.inr (.inl (k, t))))) => angleCon M (-1) k t
  | .inr (.inr (.inr (.inr (.inr (k, t))))) => angleCon M 1 k t

private lemma conOf_iff_isFeasibleRobustESRRelaxed {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] [DecidableEq L] [DecidableEq B] {T : ℕ}
    [DecidableEq (AllocVar N L S D B T)]
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    (∀ idx : IneqIdx N L S D B T, (conOf M idx).coeff ⬝ᵥ toVar x ≤ (conOf M idx).rhs) ↔
      IsFeasibleRobustESRRelaxed M x := by
  constructor
  · intro h
    refine
      { dc_flow := fun l t ↦ ?_
        energy_lower := fun b t ↦ ?_
        energy_upper_robust := fun b t ↦ ?_
        power_cap := fun b t ↦ ?_
        pC_nonneg := fun b t ↦ ?_
        pD_nonneg := fun b t ↦ ?_
        grid_cap := ⟨fun j t ↦ ⟨?_, ?_⟩, fun i t ↦ ⟨?_, ?_⟩, fun k t ↦ ⟨?_, ?_⟩⟩ }
    · have h1 := h (.inl (.inl (.inl (l, t))))
      have h2 := h (.inl (.inl (.inr (l, t))))
      simp only [conOf, dcFlowCon_dot] at h1 h2
      change 1 * _ ≤ 0 at h1
      change (-1) * _ ≤ 0 at h2
      linarith
    · have h1 := h (.inl (.inr (.inl (b, t))))
      simp only [conOf, energyLowerCon_dot] at h1
      change -netSOCChange _ _ _ _ ≤ -(M.esrParams b).deltaSLb t at h1
      linarith
    · have h1 := h (.inl (.inr (.inr (b, t))))
      simp only [conOf, energyUpperCon_dot] at h1
      exact h1
    · have h1 := h (.inr (.inl (.inl (b, t))))
      simp only [conOf, powerCapCon_dot] at h1
      exact h1
    · have h1 := h (.inr (.inl (.inr (.inl (b, t)))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      linarith
    · have h1 := h (.inr (.inl (.inr (.inr (b, t)))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      linarith
    · have h1 := h (.inr (.inr (.inl (.inl (j, t)))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      linarith
    · have h1 := h (.inr (.inr (.inl (.inr (j, t)))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      change 1 * x.d j t ≤ M.dBar j t at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inl (.inl (i, t))))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inl (.inr (i, t))))))
      simp only [conOf, varBoundCoeff_dot, toVar] at h1
      change 1 * x.p i t ≤ M.pBar i t at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inl (k, t))))))
      simp only [conOf, angleCon_dot] at h1
      change (-1) * _ ≤ M.deltaThetaBar k t at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (k, t))))))
      simp only [conOf, angleCon_dot] at h1
      change 1 * _ ≤ M.deltaThetaBar k t at h1
      linarith
  · intro hx idx
    rcases idx with
      ((⟨l, t⟩ | ⟨l, t⟩) | (⟨b, t⟩ | ⟨b, t⟩)) |
      ((⟨b, t⟩ | (⟨b, t⟩ | ⟨b, t⟩)) |
        ((⟨j, t⟩ | ⟨j, t⟩) | ((⟨i, t⟩ | ⟨i, t⟩) | (⟨k, t⟩ | ⟨k, t⟩))))
    · simp only [conOf, dcFlowCon_dot]
      change 1 * _ ≤ 0
      linarith [hx.dc_flow l t]
    · simp only [conOf, dcFlowCon_dot]
      change (-1) * _ ≤ 0
      linarith [hx.dc_flow l t]
    · simp only [conOf, energyLowerCon_dot]
      change -netSOCChange _ _ _ _ ≤ -(M.esrParams b).deltaSLb t
      linarith [hx.energy_lower b t]
    · simp only [conOf, energyUpperCon_dot]
      exact hx.energy_upper_robust b t
    · simp only [conOf, powerCapCon_dot]
      exact hx.power_cap b t
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [hx.pC_nonneg b t]
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [hx.pD_nonneg b t]
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [(hx.grid_cap.1 j t).1]
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [(hx.grid_cap.1 j t).2]
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [(hx.grid_cap.2.1 i t).1]
    · simp only [conOf, varBoundCoeff_dot, toVar]
      linarith [(hx.grid_cap.2.1 i t).2]
    · simp only [conOf, angleCon_dot]
      change (-1) * _ ≤ M.deltaThetaBar k t
      linarith [(hx.grid_cap.2.2 k t).1]
    · simp only [conOf, angleCon_dot]
      change 1 * _ ≤ M.deltaThetaBar k t
      linarith [(hx.grid_cap.2.2 k t).2]

/-- **LP strong-duality partial-Lagrangian saddle theorem for `(3.15)`**: any primal optimal
allocation `xStar` of `(3.15)` admits nodal electricity prices `piStar : N → Fin T → ℝ` such that
`(xStar, piStar)` is a partial-Lagrangian saddle point. -/
theorem exists_piStar_isLagrangianSaddleRobustESR_of_isOptimalRobustESR
    {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T}
    (hopt : IsOptimalRobustESR M xStar) :
    ∃ piStar : N → Fin T → ℝ, IsLagrangianSaddleRobustESR M xStar piStar := by
  classical
  let Aineq : Matrix (IneqIdx N L S D B T) (AllocVar N L S D B T) ℝ :=
    Matrix.of fun idx v ↦ (conOf M idx).coeff v
  let bineq : IneqIdx N L S D B T → ℝ := fun idx ↦ (conOf M idx).rhs
  have hEqIff : ∀ x : ESRAllocation N L S D B T,
      eqMat M *ᵥ toVar x = 0 ↔
        ∀ n t,
          (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
              (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
              (∑ b ∈ M.esrsAt n, x.pD b t) =
            (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
              (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
              (∑ b ∈ M.esrsAt n, x.pC b t) := by
    intro x
    refine ⟨fun h n t ↦ sub_eq_zero.mp ?_, fun h ↦ funext fun p ↦ ?_⟩
    · have h0 := congrFun h (n, t)
      rwa [eqMat_mulVec_toVar_apply] at h0
    · rcases p with ⟨n, t⟩
      rw [Pi.zero_apply, eqMat_mulVec_toVar_apply, h n t, sub_self]
  have hIneqIff : ∀ x : ESRAllocation N L S D B T,
      Aineq *ᵥ toVar x ≤ bineq ↔ IsFeasibleRobustESRRelaxed M x := fun x ↦
    conOf_iff_isFeasibleRobustESRRelaxed M x
  have hLag : ∀ (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ),
      robustESRLagrangian M x pi =
        objVec M ⬝ᵥ toVar x - (Function.uncurry pi) ⬝ᵥ (eqMat M *ᵥ toVar x) := by
    intro x pi
    rw [robustESRLagrangian_def, objVec_dot_toVar]
    congr 1
    simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [eqMat_mulVec_toVar_apply]
  obtain ⟨piVec, hpi⟩ :=
    exists_pi_partial_lagrangian_saddle (objVec M) (eqMat M) Aineq bineq (toVar xStar)
      ((hEqIff xStar).mpr hopt.1.nodal_balance)
      ((hIneqIff xStar).mpr hopt.1.toIsFeasibleRobustESRRelaxed)
      fun v' hvEq hvIneq ↦ by
        have hv' : toVar (ofVar v') = v' := toVar_ofVar v'
        rw [← hv'] at hvEq hvIneq
        have hfeas' : IsFeasibleRobustESR M (ofVar v') :=
          { nodal_balance := (hEqIff (ofVar v')).mp hvEq
            dc_flow := ((hIneqIff (ofVar v')).mp hvIneq).dc_flow
            energy_lower := ((hIneqIff (ofVar v')).mp hvIneq).energy_lower
            energy_upper_robust := ((hIneqIff (ofVar v')).mp hvIneq).energy_upper_robust
            power_cap := ((hIneqIff (ofVar v')).mp hvIneq).power_cap
            pC_nonneg := ((hIneqIff (ofVar v')).mp hvIneq).pC_nonneg
            pD_nonneg := ((hIneqIff (ofVar v')).mp hvIneq).pD_nonneg
            grid_cap := ((hIneqIff (ofVar v')).mp hvIneq).grid_cap }
        have hle := hopt.2 (ofVar v') hfeas'
        rwa [← objVec_dot_toVar M xStar, ← objVec_dot_toVar M (ofVar v'), hv'] at hle
  refine ⟨Function.curry piVec, hopt.1, fun x' hx' ↦ ?_⟩
  rw [hLag xStar (Function.curry piVec), hLag x' (Function.curry piVec)]
  have hcur : Function.uncurry (Function.curry piVec) = piVec := Function.uncurry_curry piVec
  rw [hcur]
  exact hpi (toVar x') ((hIneqIff x').mpr hx')

/-! #### Individual Robust ESR Profit Maximization `(3.16)` -/

/-- Feasible region of the individual robust ESR profit maximization problem `(3.16b)`--`(3.16e)`
(`main_v4.tex:301-305`). -/
structure IsFeasibleRobustESRProfitMax (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) : Prop where
  /-- Lower cumulative SOC bound `(3.16b)` including terminal restoration at $t = T$. -/
  energy_lower : ∀ t : Fin T, P.deltaSLb t ≤ netSOCChange P pC pD t
  /-- Conservative robust SOC upper bound `(3.16c)`. -/
  energy_upper_robust : ∀ t : Fin T, robustSOCUpper P pC pD t ≤ P.deltaSUb
  /-- Power capacity `(3.16d)`. -/
  power_cap : ∀ t : Fin T, pC t + pD t ≤ P.pMax
  /-- Charging power non-negativity `(3.16e)`. -/
  pC_nonneg : ∀ t : Fin T, 0 ≤ pC t
  /-- Discharging power non-negativity `(3.16e)`. -/
  pD_nonneg : ∀ t : Fin T, 0 ≤ pD t

/-- Objective function `(3.16a)` (`main_v4.tex:300`) of
an individual ESR under nodal prices $\pi_{b,t}$:
$\sum_{t \in \mathcal{T}} \big((\pi_{b,t} - \alpha^{sd}_{b,t}) p^d_{b,t} -
(\pi_{b,t} + \alpha^{sc}_{b,t}) p^c_{b,t}\big)$. -/
@[expose] def robustESRProfitObj {T : ℕ} (alphaSC alphaSD piB pC pD : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ((piB t - alphaSD t) * pD t - (piB t + alphaSC t) * pC t)

theorem robustESRProfitObj_def {T : ℕ} (alphaSC alphaSD piB pC pD : Fin T → ℝ) :
    robustESRProfitObj alphaSC alphaSD piB pC pD =
      ∑ t : Fin T, ((piB t - alphaSD t) * pD t - (piB t + alphaSC t) * pC t) :=
  rfl

/-- Primal optimality for the individual robust ESR profit maximization problem `(3.16)`. -/
@[expose] def IsOptimalRobustESRProfitMax (P : ESRParams) {T : ℕ}
    (alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ) : Prop :=
  IsFeasibleRobustESRProfitMax P pCStar pDStar ∧
    ∀ pC' pD', IsFeasibleRobustESRProfitMax P pC' pD' →
      robustESRProfitObj alphaSC alphaSD piB pC' pD' ≤
        robustESRProfitObj alphaSC alphaSD piB pCStar pDStar

/-- Definitional characterization of `IsOptimalRobustESRProfitMax`. -/
theorem isOptimalRobustESRProfitMax_def (P : ESRParams) {T : ℕ}
    (alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ) :
    IsOptimalRobustESRProfitMax P alphaSC alphaSD piB pCStar pDStar ↔
      IsFeasibleRobustESRProfitMax P pCStar pDStar ∧
        ∀ pC' pD', IsFeasibleRobustESRProfitMax P pC' pD' →
          robustESRProfitObj alphaSC alphaSD piB pC' pD' ≤
            robustESRProfitObj alphaSC alphaSD piB pCStar pDStar := by rfl

private lemma consumerProfit_eq {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (d : D → Fin T → ℝ) (j : D) (t : Fin T) :
    consumerProfit M pi d j t = (M.alphaD j t - pi (M.conNode j) t) * d j t :=
  rfl

private lemma supplierProfit_eq {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (p : S → Fin T → ℝ) (i : S) (t : Fin T) :
    supplierProfit M pi p i t = (pi (M.supNode i) t - M.alphaP i t) * p i t :=
  rfl

private lemma lineProfit_eq {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (f : DirectedEdge L → Fin T → ℝ) (k : DirectedEdge L) (t : Fin T) :
    lineProfit M pi f k t = (pi (M.edgeRec k) t - pi (M.edgeSnd k) t - M.alphaF k t) * f k t :=
  rfl

/-- Decomposed form `(3.10)` of the partial Lagrangian `robustESRLagrangian` into individual
consumer, supplier, transmission-line, and robust ESR profit objectives. -/
theorem robustESRLagrangian_eq_neg_sum_profits {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) :
    robustESRLagrangian M x pi =
      - ((∑ t : Fin T,
          ((∑ j : D, consumerProfit M.toSpaceTimeMarket pi x.d j t) +
           (∑ i : S, supplierProfit M.toSpaceTimeMarket pi x.p i t) +
           (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket pi x.f k t))) +
        (∑ b : B, robustESRProfitObj (M.alphaSC b) (M.alphaSD b)
          (fun t ↦ pi (M.esrNode b) t) (x.pC b) (x.pD b))) := by
  rw [robustESRLagrangian_def, esrMarketObj_def, baseMarketObj_def]
  have hbal :
      (∑ n : N, ∑ t : Fin T, pi n t *
        (((∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
            (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
            (∑ b ∈ M.esrsAt n, x.pD b t)) -
          ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
            (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
            (∑ b ∈ M.esrsAt n, x.pC b t)))) =
      ∑ t : Fin T,
        ((∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeRec k) t * x.f k t) +
          (∑ i : S, pi (M.toSpaceTimeMarket.supNode i) t * x.p i t) +
          (∑ b : B, pi (M.esrNode b) t * x.pD b t) -
          (∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeSnd k) t * x.f k t) -
          (∑ j : D, pi (M.toSpaceTimeMarket.conNode j) t * x.d j t) -
          (∑ b : B, pi (M.esrNode b) t * x.pC b t)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [edgesRecAt_eq, edgesSndAt_eq, suppliersAt_eq, consumersAt_eq, esrsAt_eq]
    have hRec := sum_fiber_eq M.toSpaceTimeMarket.edgeRec (fun n k ↦ pi n t * x.f k t)
    have hSnd := sum_fiber_eq M.toSpaceTimeMarket.edgeSnd (fun n k ↦ pi n t * x.f k t)
    have hSup := sum_fiber_eq M.toSpaceTimeMarket.supNode (fun n i ↦ pi n t * x.p i t)
    have hCon := sum_fiber_eq M.toSpaceTimeMarket.conNode (fun n j ↦ pi n t * x.d j t)
    have hEsrD := sum_fiber_eq M.esrNode (fun n b ↦ pi n t * x.pD b t)
    have hEsrC := sum_fiber_eq M.esrNode (fun n b ↦ pi n t * x.pC b t)
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hRec, hSnd, hSup, hCon, hEsrD, hEsrC]
    ring
  rw [hbal]
  simp only [consumerProfit_eq, supplierProfit_eq, lineProfit_eq, robustESRProfitObj_def]
  rw [Finset.sum_comm (s := Finset.univ (α := B))]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-- **Dual decomposition of `(3.15)` into `(3.16)` (`main_v4.tex:296-306`)**: at any partial
Lagrangian saddle point `(xStar, piStar)` of `(3.15)`, each ESR $b \in \mathcal{B}$ maximizes its
individual robust profit `(3.16)` at nodal prices $\pi^*_{n(b), t}$. -/
theorem IsLagrangianSaddleRobustESR.isOptimalRobustESRProfitMax
    {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} {M : ESRMarket N L S D B T}
    {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (hsaddle : IsLagrangianSaddleRobustESR M xStar piStar) (b : B) :
    IsOptimalRobustESRProfitMax (M.esrParams b) (M.alphaSC b) (M.alphaSD b)
      (fun t ↦ piStar (M.esrNode b) t) (xStar.pC b) (xStar.pD b) := by
  classical
  refine ⟨⟨hsaddle.1.energy_lower b, hsaddle.1.energy_upper_robust b,
    hsaddle.1.power_cap b, hsaddle.1.pC_nonneg b, hsaddle.1.pD_nonneg b⟩, fun pC' pD' hfeas' ↦ ?_⟩
  let x' : ESRAllocation N L S D B T :=
    { toBaseAllocation := xStar.toBaseAllocation
      pC := Function.update xStar.pC b pC'
      pD := Function.update xStar.pD b pD' }
  have hx'Rel : IsFeasibleRobustESRRelaxed M x' :=
    { dc_flow := hsaddle.1.dc_flow
      energy_lower := fun b' t ↦ by
        by_cases hbb : b' = b
        · subst hbb
          simpa [x'] using hfeas'.energy_lower t
        · simpa [x', hbb] using hsaddle.1.energy_lower b' t
      energy_upper_robust := fun b' t ↦ by
        by_cases hbb : b' = b
        · subst hbb
          simpa [x'] using hfeas'.energy_upper_robust t
        · simpa [x', hbb] using hsaddle.1.energy_upper_robust b' t
      power_cap := fun b' t ↦ by
        by_cases hbb : b' = b
        · subst hbb
          simpa [x'] using hfeas'.power_cap t
        · simpa [x', hbb] using hsaddle.1.power_cap b' t
      pC_nonneg := fun b' t ↦ by
        by_cases hbb : b' = b
        · subst hbb
          simpa [x'] using hfeas'.pC_nonneg t
        · simpa [x', hbb] using hsaddle.1.pC_nonneg b' t
      pD_nonneg := fun b' t ↦ by
        by_cases hbb : b' = b
        · subst hbb
          simpa [x'] using hfeas'.pD_nonneg t
        · simpa [x', hbb] using hsaddle.1.pD_nonneg b' t
      grid_cap := hsaddle.1.grid_cap }
  have hlag := hsaddle.2 x' hx'Rel
  rw [robustESRLagrangian_eq_neg_sum_profits, robustESRLagrangian_eq_neg_sum_profits] at hlag
  have hsub :
      (∑ b' : B, robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
        (fun t ↦ piStar (M.esrNode b') t) (x'.pC b') (x'.pD b')) ≤
      (∑ b' : B, robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
        (fun t ↦ piStar (M.esrNode b') t) (xStar.pC b') (xStar.pD b')) := by
    change _ ≤ _ at hlag
    linarith
  have hsplit1 := Finset.add_sum_erase Finset.univ
    (fun b' ↦ robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
      (fun t ↦ piStar (M.esrNode b') t) (x'.pC b') (x'.pD b'))
    (Finset.mem_univ b)
  have hsplit2 := Finset.add_sum_erase Finset.univ
    (fun b' ↦ robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
      (fun t ↦ piStar (M.esrNode b') t) (xStar.pC b') (xStar.pD b'))
    (Finset.mem_univ b)
  have herase :
      (∑ b' ∈ Finset.univ.erase b, robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
        (fun t ↦ piStar (M.esrNode b') t) (x'.pC b') (x'.pD b')) =
      (∑ b' ∈ Finset.univ.erase b, robustESRProfitObj (M.alphaSC b') (M.alphaSD b')
        (fun t ↦ piStar (M.esrNode b') t) (xStar.pC b') (xStar.pD b')) := by
    refine Finset.sum_congr rfl fun b' hb' ↦ ?_
    have hne : b' ≠ b := (Finset.mem_erase.mp hb').1
    simp [x', hne]
  rw [← hsplit1, ← hsplit2, herase] at hsub
  simp only [x', Function.update_self] at hsub
  linarith

/-! ### Theorem 2: Charge/Discharge Complementarity under Robust Bound -/

/-- Subtracting $\epsilon_t := \min\{p^c_{b,t}, p^d_{b,t}\}$ simultaneously from charging and
discharging powers preserves feasibility in `(3.16)` and enforces complementarity
$(p^c_{b,t} - \epsilon_t)(p^d_{b,t} - \epsilon_t) = 0$ (`main_v4.tex:614-620`). -/
theorem IsFeasibleRobustESRProfitMax.sub_min {P : ESRParams} (hP : P.WellPosed) {T : ℕ}
    {pC pD : Fin T → ℝ} (hfeas : IsFeasibleRobustESRProfitMax P pC pD) :
    IsFeasibleRobustESRProfitMax P
        (fun t ↦ pC t - min (pC t) (pD t)) (fun t ↦ pD t - min (pC t) (pD t)) ∧
      ∀ t : Fin T, (pC t - min (pC t) (pD t)) * (pD t - min (pC t) (pD t)) = 0 := by
  let eps : Fin T → ℝ := fun t ↦ min (pC t) (pD t)
  have heps_nonneg : ∀ t : Fin T, 0 ≤ eps t :=
    fun t ↦ le_min (hfeas.pC_nonneg t) (hfeas.pD_nonneg t)
  refine ⟨?_, fun t ↦ ?_⟩
  · refine
      { energy_lower := fun t ↦ ?_
        energy_upper_robust := fun t ↦ ?_
        power_cap := fun t ↦ ?_
        pC_nonneg := fun t ↦ sub_nonneg.mpr (min_le_left _ _)
        pD_nonneg := fun t ↦ sub_nonneg.mpr (min_le_right _ _) }
    · have hnet :
          netSOCChange P (fun t ↦ pC t - eps t) (fun t ↦ pD t - eps t) t =
            netSOCChange P pC pD t + (1 / P.etaD - P.etaC) * (∑ t' ∈ prefixTimes t, eps t') := by
        simp only [netSOCChange_def, Finset.sum_sub_distrib]
        ring
      have hcoeff : 0 ≤ 1 / P.etaD - P.etaC := sub_nonneg.mpr hP.etaC_le_inv_etaD
      have hsum : 0 ≤ ∑ t' ∈ prefixTimes t, eps t' := Finset.sum_nonneg fun t' _ ↦ heps_nonneg t'
      rw [hnet]
      linarith [hfeas.energy_lower t, mul_nonneg hcoeff hsum]
    · have hrob :
          robustSOCUpper P (fun t ↦ pC t - eps t) (fun t ↦ pD t - eps t) t =
            robustSOCUpper P pC pD t := by
        simp only [robustSOCUpper_def]
        congr 1
        refine Finset.sum_congr rfl fun t' _ ↦ by ring
      rw [hrob]
      exact hfeas.energy_upper_robust t
    · have heps_t : 0 ≤ eps t := heps_nonneg t
      linarith [hfeas.power_cap t]
  · rcases le_total (pC t) (pD t) with hle | hle
    · simp [min_eq_left hle]
    · simp [min_eq_right hle]

/-- Exact objective change `(main_v4.tex:621-626)` when subtracting
$\epsilon_t := \min\{p^c_{b,t}, p^d_{b,t}\}$ from both charging and discharging powers:
$\psi(p^c_b - \epsilon, p^d_b - \epsilon) - \psi(p^c_b, p^d_b) =
\sum_{t \in \mathcal{T}} (\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t}) \epsilon_t$. -/
theorem robustESRProfitObj_sub_min_sub {T : ℕ} (alphaSC alphaSD piB pC pD : Fin T → ℝ) :
    robustESRProfitObj alphaSC alphaSD piB
        (fun t ↦ pC t - min (pC t) (pD t)) (fun t ↦ pD t - min (pC t) (pD t)) -
      robustESRProfitObj alphaSC alphaSD piB pC pD =
    ∑ t : Fin T, (alphaSC t + alphaSD t) * min (pC t) (pD t) := by
  simp only [robustESRProfitObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Theorem 2 (individual ESR form, `main_v4.tex:308-314, 613-629`)**: whenever an ESR has
well-posed physical parameters and strictly positive combined service bid
$\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, every optimal solution `(pCStar, pDStar)` of `(3.16)`
satisfies charge/discharge complementarity $p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0$ for every
$t \in \mathcal{T}$ (independently of the nodal price $\pi_{b,t}$). -/
theorem robustESRProfitMax_complementarity {P : ESRParams} (hP : P.WellPosed) {T : ℕ}
    {alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ}
    (hbid : ∀ t : Fin T, 0 < alphaSC t + alphaSD t)
    (hopt : IsOptimalRobustESRProfitMax P alphaSC alphaSD piB pCStar pDStar) :
    ∀ t : Fin T, pCStar t * pDStar t = 0 := by
  let eps : Fin T → ℝ := fun t ↦ min (pCStar t) (pDStar t)
  have heps_nonneg : ∀ t : Fin T, 0 ≤ eps t :=
    fun t ↦ le_min (hopt.1.pC_nonneg t) (hopt.1.pD_nonneg t)
  obtain ⟨hfeas', _⟩ := hopt.1.sub_min hP
  have hobj_le :
      robustESRProfitObj alphaSC alphaSD piB
          (fun t ↦ pCStar t - eps t) (fun t ↦ pDStar t - eps t) ≤
        robustESRProfitObj alphaSC alphaSD piB pCStar pDStar :=
    hopt.2 _ _ hfeas'
  have hdiff := robustESRProfitObj_sub_min_sub alphaSC alphaSD piB pCStar pDStar
  have hsum_nonpos : (∑ t : Fin T, (alphaSC t + alphaSD t) * eps t) ≤ 0 := by
    linarith [hobj_le, hdiff]
  have hterm_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin T)), 0 ≤ (alphaSC t + alphaSD t) * eps t :=
    fun t _ ↦ mul_nonneg (hbid t).le (heps_nonneg t)
  have hsum_zero : (∑ t : Fin T, (alphaSC t + alphaSD t) * eps t) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nonneg)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  intro t
  have ht0 : (alphaSC t + alphaSD t) * eps t = 0 := hall_zero t (Finset.mem_univ t)
  have heps0 : eps t = 0 := (mul_eq_zero.mp ht0).resolve_left (hbid t).ne'
  rcases le_total (pCStar t) (pDStar t) with hle | hle
  · have hpC0 : pCStar t = 0 := by simpa [eps, min_eq_left hle] using heps0
    simp [hpC0]
  · have hpD0 : pDStar t = 0 := by simpa [eps, min_eq_right hle] using heps0
    simp [hpD0]

/-- Even when $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} \ge 0$ is allowed to vanish, subtracting
$\epsilon_t := \min\{p^{c*}_{b,t}, p^{d*}_{b,t}\}$ from any optimal solution `(pCStar, pDStar)` of
`(3.16)` yields an optimal solution satisfying complementarity. -/
theorem exists_isOptimalRobustESRProfitMax_compl {P : ESRParams} (hP : P.WellPosed) {T : ℕ}
    {alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ}
    (hbid : ∀ t : Fin T, 0 ≤ alphaSC t + alphaSD t)
    (hopt : IsOptimalRobustESRProfitMax P alphaSC alphaSD piB pCStar pDStar) :
    ∃ pC' pD' : Fin T → ℝ,
      IsOptimalRobustESRProfitMax P alphaSC alphaSD piB pC' pD' ∧
        ∀ t : Fin T, pC' t * pD' t = 0 := by
  let pC' : Fin T → ℝ := fun t ↦ pCStar t - min (pCStar t) (pDStar t)
  let pD' : Fin T → ℝ := fun t ↦ pDStar t - min (pCStar t) (pDStar t)
  obtain ⟨hfeas', hcompl'⟩ := hopt.1.sub_min hP
  have hdiff := robustESRProfitObj_sub_min_sub alphaSC alphaSD piB pCStar pDStar
  have hsum_nonneg : 0 ≤ ∑ t : Fin T, (alphaSC t + alphaSD t) * min (pCStar t) (pDStar t) :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hbid t) (le_min (hopt.1.pC_nonneg t) (hopt.1.pD_nonneg t))
  refine ⟨pC', pD', ⟨hfeas', fun pC'' pD'' hfeas'' ↦ ?_⟩, hcompl'⟩
  have h1 := hopt.2 pC'' pD'' hfeas''
  change robustESRProfitObj alphaSC alphaSD piB pC' pD' - _ = _ at hdiff
  linarith

/-- **Theorem 2 (`main_v4.tex:308-311`)**: whenever all ESRs
have well-posed physical parameters and strictly positive combined service bids
$\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, every optimal market-clearing allocation `xStar` of
the robust-bound ESR market `(3.15)` satisfies charge/discharge complementarity
$p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0$ for all $b \in \mathcal{B}$ and $t \in \mathcal{T}$ (even
when nodal electricity prices $\pi^*_{n,t}$ are negative). -/
theorem robustESR_complementarity {N L S D B : Type*}
    [Finite N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T}
    (hP : ∀ b : B, (M.esrParams b).WellPosed)
    (hbid : ∀ (b : B) (t : Fin T), 0 < M.alphaSC b t + M.alphaSD b t)
    (hopt : IsOptimalRobustESR M xStar) (b : B) (t : Fin T) :
    xStar.pC b t * xStar.pD b t = 0 := by
  let _ : Fintype N := Fintype.ofFinite N
  obtain ⟨piStar, hsaddle⟩ := exists_piStar_isLagrangianSaddleRobustESR_of_isOptimalRobustESR hopt
  exact robustESRProfitMax_complementarity (hP b) (hbid b)
    (hsaddle.isOptimalRobustESRProfitMax b) t

/-- Under non-negative combined service bids $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} \ge 0$, every
optimal allocation `xStar` of `(3.15)` yields an optimal allocation `x'` of `(3.15)` satisfying
charge/discharge complementarity $p'^c_{b,t} \cdot p'^d_{b,t} = 0$ for all $b, t$. -/
theorem exists_isOptimalRobustESR_compl {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T}
    (hP : ∀ b : B, (M.esrParams b).WellPosed)
    (hbid : ∀ (b : B) (t : Fin T), 0 ≤ M.alphaSC b t + M.alphaSD b t)
    (hopt : IsOptimalRobustESR M xStar) :
    ∃ x' : ESRAllocation N L S D B T,
      IsOptimalRobustESR M x' ∧ ∀ (b : B) (t : Fin T), x'.pC b t * x'.pD b t = 0 := by
  let eps : B → Fin T → ℝ := fun b t ↦ min (xStar.pC b t) (xStar.pD b t)
  let x' : ESRAllocation N L S D B T :=
    { toBaseAllocation := xStar.toBaseAllocation
      pC := fun b t ↦ xStar.pC b t - eps b t
      pD := fun b t ↦ xStar.pD b t - eps b t }
  have hsub : ∀ b : B,
      IsFeasibleRobustESRProfitMax (M.esrParams b) (x'.pC b) (x'.pD b) ∧
        ∀ t : Fin T, x'.pC b t * x'.pD b t = 0 := by
    intro b
    exact IsFeasibleRobustESRProfitMax.sub_min (hP b)
      ⟨hopt.1.energy_lower b, hopt.1.energy_upper_robust b,
       hopt.1.power_cap b, hopt.1.pC_nonneg b, hopt.1.pD_nonneg b⟩
  have hx'Feas : IsFeasibleRobustESR M x' :=
    { nodal_balance := fun n t ↦ by
        have hbal := hopt.1.nodal_balance n t
        have heqD : (∑ b ∈ M.esrsAt n, x'.pD b t) =
            (∑ b ∈ M.esrsAt n, xStar.pD b t) - ∑ b ∈ M.esrsAt n, eps b t := by
          simp [x', Finset.sum_sub_distrib]
        have heqC : (∑ b ∈ M.esrsAt n, x'.pC b t) =
            (∑ b ∈ M.esrsAt n, xStar.pC b t) - ∑ b ∈ M.esrsAt n, eps b t := by
          simp [x', Finset.sum_sub_distrib]
        rw [heqD, heqC]
        linarith
      dc_flow := hopt.1.dc_flow
      energy_lower := fun b t ↦ (hsub b).1.energy_lower t
      energy_upper_robust := fun b t ↦ (hsub b).1.energy_upper_robust t
      power_cap := fun b t ↦ (hsub b).1.power_cap t
      pC_nonneg := fun b t ↦ (hsub b).1.pC_nonneg t
      pD_nonneg := fun b t ↦ (hsub b).1.pD_nonneg t
      grid_cap := hopt.1.grid_cap }
  have hobj_le : esrMarketObj M x' ≤ esrMarketObj M xStar := by
    rw [esrMarketObj_def, esrMarketObj_def]
    have hsum_le :
        (∑ t : Fin T, ((∑ b : B, M.alphaSC b t * x'.pC b t) +
          (∑ b : B, M.alphaSD b t * x'.pD b t))) ≤
        (∑ t : Fin T, ((∑ b : B, M.alphaSC b t * xStar.pC b t) +
          (∑ b : B, M.alphaSD b t * xStar.pD b t))) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hdiff :
          ((∑ b : B, M.alphaSC b t * xStar.pC b t) + (∑ b : B, M.alphaSD b t * xStar.pD b t)) -
            ((∑ b : B, M.alphaSC b t * x'.pC b t) + (∑ b : B, M.alphaSD b t * x'.pD b t)) =
          ∑ b : B, (M.alphaSC b t + M.alphaSD b t) * eps b t := by
        simp only [x', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hnonneg : 0 ≤ ∑ b : B, (M.alphaSC b t + M.alphaSD b t) * eps b t :=
        Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hbid b t) (le_min (hopt.1.pC_nonneg b t) (hopt.1.pD_nonneg b t))
      linarith
    linarith
  exact ⟨x', ⟨hx'Feas, fun x'' hx'' ↦ hobj_le.trans (hopt.2 x'' hx'')⟩, fun b t ↦ (hsub b).2 t⟩

/-- **Sharpness counterexample for zero service bids**: when $\alpha^{sc} = \alpha^{sd} = 0$, a
well-posed ESR can admit an optimal schedule in `(3.16)` with $p^{c*}_0 \cdot p^{d*}_0 > 0$. -/
theorem counterexample_robust_complementarity_zero_bid :
    ∃ (P : ESRParams) (pCStar pDStar : Fin 1 → ℝ),
      P.WellPosed ∧
      IsOptimalRobustESRProfitMax P (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pCStar pDStar ∧
      0 < pCStar 0 * pDStar 0 := by
  let P : ESRParams :=
    { etaC := 1 / 2
      etaD := 1
      sMin := 0
      sMax := 2
      s0 := 1
      pMax := 2 }
  let pCStar : Fin 1 → ℝ := fun _ ↦ 1
  let pDStar : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hP : P.WellPosed :=
    { etaC_nonneg := by norm_num [P]
      etaC_le_one := by norm_num [P]
      etaD_pos := by norm_num [P]
      etaD_le_one := by norm_num [P]
      sMin_nonneg := by norm_num [P]
      sMin_le_s0 := by norm_num [P]
      s0_le_sMax := by norm_num [P]
      pMax_nonneg := by norm_num [P] }
  have hfeas : IsFeasibleRobustESRProfitMax P pCStar pDStar :=
    { energy_lower := fun t ↦ by
        fin_cases t
        simp [P, pCStar, pDStar, netSOCChange_def]
      energy_upper_robust := fun t ↦ by
        fin_cases t
        simp [P, pCStar, pDStar, ESRParams.netChargeEff_def, ESRParams.deltaSUb_def]
        norm_num
      power_cap := fun t ↦ by
        fin_cases t
        norm_num [P, pCStar, pDStar]
      pC_nonneg := fun t ↦ by
        fin_cases t
        norm_num [pCStar]
      pD_nonneg := fun t ↦ by
        fin_cases t
        norm_num [pDStar] }
  refine ⟨P, pCStar, pDStar, hP, ⟨hfeas, fun pC' pD' _ ↦ ?_⟩, ?_⟩
  · simp [robustESRProfitObj_def]
  · norm_num [pCStar, pDStar]

end Papers.arxiv_2204_07281
