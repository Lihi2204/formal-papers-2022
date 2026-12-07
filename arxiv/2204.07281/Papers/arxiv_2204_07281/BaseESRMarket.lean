module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Philip A. Tominac, Victor M.
   Zavala, "Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links",
   arXiv:2204.07281 (v3), https://arxiv.org/abs/2204.07281. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2204_07281.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Space-Time Electricity Market with Electricity Storage Resources

Formalization of Section 3.3 (`Base Market Formulation with ESR`) and the Appendix proof of
Theorem 1 of Weiqi Zhang, Philip A. Tominac, and
Victor M. Zavala, *Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links*
(`arXiv:2204.07281v3`).

## Main declarations

- `Papers.arxiv_2204_07281.IsFeasibleBaseESR`,
  `Papers.arxiv_2204_07281.IsOptimalBaseESR`,
  `Papers.arxiv_2204_07281.IsFeasibleBaseESRRelaxed`: primal feasibility, optimality, and
  nodal-balance-relaxed local feasibility for the base ESR market `(3.9)`.
- `Papers.arxiv_2204_07281.baseESRLagrangian`,
  `Papers.arxiv_2204_07281.baseESRLagrangian_eq_neg_sum_profits`,
  `Papers.arxiv_2204_07281.baseESRDualObj`,
  `Papers.arxiv_2204_07281.IsLagrangianSaddleBaseESR`: partial Lagrangian `(3.10)`, dual function
  `(3.11)`, and primal-dual saddle-point optimality.
- `Papers.arxiv_2204_07281.exists_piStar_isLagrangianSaddleBaseESR_of_isOptimalBaseESR`,
  `Papers.arxiv_2204_07281.isOptimalBaseESR_iff_exists_isLagrangianSaddleBaseESR`: strong LP
  duality existence of locational marginal prices at any primal optimum via affine Farkas duality.
- `Papers.arxiv_2204_07281.esrProfitObj`,
  `Papers.arxiv_2204_07281.IsFeasibleESRProfitMax`,
  `Papers.arxiv_2204_07281.IsOptimalESRProfitMax`,
  `Papers.arxiv_2204_07281.IsLagrangianSaddleBaseESR.isOptimalESRProfitMax`: individual ESR
  profit maximization problem `(3.12)` and Lagrangian decomposition.
- `Papers.arxiv_2204_07281.esrProfitMax_complementarity_of_strict`,
  `Papers.arxiv_2204_07281.exists_optimalESRProfitMax_compl_of_ge`,
  `Papers.arxiv_2204_07281.esrProfitMax_complementarity_ideal`,
  `Papers.arxiv_2204_07281.baseESR_complementarity_of_strict`,
  `Papers.arxiv_2204_07281.baseESR_complementarity_of_nonneg_prices`,
  `Papers.arxiv_2204_07281.baseESR_complementarity_ideal`: sufficient price conditions for
  charging/discharging complementarity and the ideal
  storage remark (`\eta_b = 1`).

## Source correspondence

- Formulation `(3.9)` (`(3.9a)`--`(3.9g)`, `main_v4.tex:206-216`): `IsFeasibleBaseESR`,
  `IsOptimalBaseESR`, `IsFeasibleBaseESRRelaxed`.
- Equations `(3.10)` and `(3.11)` (`main_v4.tex:224-243`): `baseESRLagrangian`,
  `baseESRLagrangian_eq_neg_sum_profits`, `baseESRDualObj`, `IsLagrangianSaddleBaseESR`,
  `IsLagrangianSaddleBaseESR.isOptimalBaseESR`,
  `exists_piStar_isLagrangianSaddleBaseESR_of_isOptimalBaseESR`.
- Formulation `(3.12)` (`(3.12a)`--`(3.12e)`, `main_v4.tex:246-254`): `esrProfitObj`,
  `IsFeasibleESRProfitMax`, `IsOptimalESRProfitMax`,
  `IsLagrangianSaddleBaseESR.isOptimalESRProfitMax`.
- Theorem 1, Equation `(3.13)`, and Appendix proof (`main_v4.tex:259-270`, `596-611`):
  `esrProfitMax_complementarity_of_strict`,
  `exists_optimalESRProfitMax_compl_of_ge`, `esrProfitMax_complementarity_ideal`,
  `baseESR_complementarity_of_strict`, `baseESR_complementarity_of_nonneg_prices`,
  `baseESR_complementarity_ideal`.

## Formalization Notes

- In `(3.10)` (`main_v4.tex:228-229`), the intermediate displayed rearrangement writes
  `(\pi_{\textrm{rec}(k)} + \pi_{\textrm{snd}(k)} + \alpha^f_{k,t}) f_{k,t}` and omits time
  indices on `\pi_{n(j)}`, `\alpha^p_i`, `\pi_{\textrm{rec}(k)}`, and `\pi_{\textrm{snd}(k)}`.
  Expanding `(3.10)` yields `(-\pi_{\textrm{rec}(k),t} + \pi_{\textrm{snd}(k),t} + \alpha^f_{k,t})
  f_{k,t} = -(\pi_{\textrm{rec}(k),t} - \pi_{\textrm{snd}(k),t} - \alpha^f_{k,t}) f_{k,t}`, which
  matches `lineProfit` in `(3.8c)`; `baseESRLagrangian_eq_neg_sum_profits` proves the exact
  identity.
- In Theorem 1 (`(3.13)`, `main_v4.tex:261-265`), the Appendix proof
  defines `\epsilon_t := \min\{p^c_{b,t}, \frac{1}{\eta_b} p^d_{b,t}\}`, requiring `\eta_b > 0`
  (i.e. `\eta^c_b > 0` alongside `\eta^d_b > 0`). Moreover, at exact equality
  `\pi^*_{b,t} = -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t})`, the objective
  change `\psi(p^c - \epsilon, p^d - \eta_b \epsilon) - \psi(p^c, p^d)` equals `0` rather than
  being strictly positive, so an optimal schedule of `(3.12)` admits an equal-profit
  complementary optimal schedule (`exists_optimalESRProfitMax_compl_of_ge`), whereas strict
  inequality in `(3.13)` forces `p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0` directly
  (`baseESR_complementarity_of_strict`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_07281

/-! ### Base Market Formulation with ESR -/

/-- Feasibility of an allocation in the base space-time electricity market with electricity storage
resources (without explicit charging/discharging complementarity constraints). -/
structure IsFeasibleBaseESR {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : Prop where
  /-- Nodal power balance at every node and time interval. -/
  nodal_balance : ∀ n t,
    (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
        (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
        (∑ b ∈ M.esrsAt n, x.pD b t) =
      (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
        (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
        (∑ b ∈ M.esrsAt n, x.pC b t)
  /-- DC power flow equation on every transmission line and time interval. -/
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  /-- Lower cumulative state-of-charge bound including terminal restoration at the end of the
  horizon. -/
  energy_lower : ∀ b t,
    (M.esrParams b).deltaSLb t ≤ netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  /-- Upper cumulative state-of-charge bound for every ESR and time interval. -/
  energy_upper : ∀ b t,
    netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t ≤ (M.esrParams b).deltaSUb
  /-- Charging and discharging power capacity bound for every ESR and time interval. -/
  power_cap : ∀ b t, x.pC b t + x.pD b t ≤ (M.esrParams b).pMax
  /-- Charging power non-negativity. -/
  pC_nonneg : ∀ b t, 0 ≤ x.pC b t
  /-- Discharging power non-negativity. -/
  pD_nonneg : ∀ b t, 0 ≤ x.pD b t
  /-- Grid capacity constraints on demand, supply, and phase angles. -/
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Primal optimality for the base electricity market with ESRs. -/
def IsOptimalBaseESR {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : Prop :=
  IsFeasibleBaseESR M x ∧
    ∀ x', IsFeasibleBaseESR M x' → esrMarketObj M x ≤ esrMarketObj M x'

/-- Definitional characterization of `IsOptimalBaseESR`. -/
theorem isOptimalBaseESR_def {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    IsOptimalBaseESR M x ↔
      IsFeasibleBaseESR M x ∧
        ∀ x', IsFeasibleBaseESR M x' → esrMarketObj M x ≤ esrMarketObj M x' := by rfl

/-- Local operational and grid feasibility for the base ESR market when nodal power balance is
relaxed into the partial Lagrangian. -/
structure IsFeasibleBaseESRRelaxed {N L S D B : Type*} {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : Prop where
  /-- DC power flow equation on every transmission line and time interval. -/
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  /-- Lower cumulative state-of-charge bound including terminal restoration. -/
  energy_lower : ∀ b t,
    (M.esrParams b).deltaSLb t ≤ netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  /-- Upper cumulative state-of-charge bound. -/
  energy_upper : ∀ b t,
    netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t ≤ (M.esrParams b).deltaSUb
  /-- Charging and discharging power capacity bound. -/
  power_cap : ∀ b t, x.pC b t + x.pD b t ≤ (M.esrParams b).pMax
  /-- Charging power non-negativity. -/
  pC_nonneg : ∀ b t, 0 ≤ x.pC b t
  /-- Discharging power non-negativity. -/
  pD_nonneg : ∀ b t, 0 ≤ x.pD b t
  /-- Grid capacity constraints on demand, supply, and phase angles. -/
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Every primal feasible allocation of the base ESR market satisfies the relaxed local
operational and grid constraints. -/
theorem IsFeasibleBaseESR.toIsFeasibleBaseESRRelaxed {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {x : ESRAllocation N L S D B T}
    (hx : IsFeasibleBaseESR M x) : IsFeasibleBaseESRRelaxed M x where
  dc_flow := hx.dc_flow
  energy_lower := hx.energy_lower
  energy_upper := hx.energy_upper
  power_cap := hx.power_cap
  pC_nonneg := hx.pC_nonneg
  pD_nonneg := hx.pD_nonneg
  grid_cap := hx.grid_cap

/-- Primal feasibility in the base ESR market decomposes into nodal power balance and local
operational and grid feasibility. -/
theorem isFeasibleBaseESR_iff_nodal_balance_and_relaxed {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    IsFeasibleBaseESR M x ↔
      (∀ n t,
        (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
            (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
            (∑ b ∈ M.esrsAt n, x.pD b t) =
          (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
            (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
            (∑ b ∈ M.esrsAt n, x.pC b t)) ∧
        IsFeasibleBaseESRRelaxed M x := by
  refine ⟨fun hx ↦ ⟨hx.nodal_balance, hx.toIsFeasibleBaseESRRelaxed⟩, fun ⟨hbal, hrel⟩ ↦ ?_⟩
  exact ⟨hbal, hrel.dc_flow, hrel.energy_lower, hrel.energy_upper, hrel.power_cap,
    hrel.pC_nonneg, hrel.pD_nonneg, hrel.grid_cap⟩

/-! ### Partial Lagrangian, Dual Function, and Saddle-Point Optimality -/

/-- Net nodal power injection residual (inflow minus outflow) at node `n` and time `t`. -/
@[expose] def nodalBalanceResidual {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (n : N) (t : Fin T) : ℝ :=
  (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
      (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
      (∑ b ∈ M.esrsAt n, x.pD b t) -
    ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
      (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
      (∑ b ∈ M.esrsAt n, x.pC b t))

/-- Definitional equation for `nodalBalanceResidual`. -/
theorem nodalBalanceResidual_def {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (n : N) (t : Fin T) :
    nodalBalanceResidual M x n t =
      (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
          (∑ b ∈ M.esrsAt n, x.pD b t) -
        ((∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
          (∑ b ∈ M.esrsAt n, x.pC b t)) :=
  rfl

/-- Partial Lagrangian of the base ESR market obtained by dualizing nodal power balance with
locational marginal prices $\pi_{n,t}$. -/
@[expose] def baseESRLagrangian {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) : ℝ :=
  esrMarketObj M x - ∑ n : N, ∑ t : Fin T, pi n t * nodalBalanceResidual M x n t

/-- Definitional equation for `baseESRLagrangian`. -/
theorem baseESRLagrangian_def {N L S D B : Type*} [Fintype N] [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) :
    baseESRLagrangian M x pi =
      esrMarketObj M x - ∑ n : N, ∑ t : Fin T, pi n t * nodalBalanceResidual M x n t :=
  rfl

/-- On any allocation satisfying nodal power balance, the partial Lagrangian equals the primal
objective for every price profile $\pi$. -/
theorem baseESRLagrangian_eq_of_nodal_balance {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ)
    (hbal : ∀ n t, nodalBalanceResidual M x n t = 0) :
    baseESRLagrangian M x pi = esrMarketObj M x := by
  rw [baseESRLagrangian_def]
  have hzero : (∑ n : N, ∑ t : Fin T, pi n t * nodalBalanceResidual M x n t) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hbal n t, mul_zero]
  rw [hzero, sub_zero]

/-- Decomposed form of the partial Lagrangian as the negated sum of consumer, supplier,
transmission-line, and ESR profits. -/
theorem baseESRLagrangian_eq_neg_sum_profits {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ) :
    baseESRLagrangian M x pi =
      - ∑ t : Fin T,
        ((∑ j : D, consumerProfit M.toSpaceTimeMarket pi x.d j t) +
          (∑ i : S, supplierProfit M.toSpaceTimeMarket pi x.p i t) +
          (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket pi x.f k t) +
          (∑ b : B, ((pi (M.esrNode b) t - M.alphaSD b t) * x.pD b t -
            (pi (M.esrNode b) t + M.alphaSC b t) * x.pC b t))) := by
  rw [baseESRLagrangian_def, esrMarketObj_def, baseMarketObj_def, Finset.sum_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hRec : (∑ n : N, ∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, pi n t * x.f k t) =
      ∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeRec k) t * x.f k t :=
    sum_fiber_eq M.toSpaceTimeMarket.edgeRec (fun n k ↦ pi n t * x.f k t)
  have hSnd : (∑ n : N, ∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, pi n t * x.f k t) =
      ∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeSnd k) t * x.f k t :=
    sum_fiber_eq M.toSpaceTimeMarket.edgeSnd (fun n k ↦ pi n t * x.f k t)
  have hSup : (∑ n : N, ∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, pi n t * x.p i t) =
      ∑ i : S, pi (M.toSpaceTimeMarket.supNode i) t * x.p i t :=
    sum_fiber_eq M.toSpaceTimeMarket.supNode (fun n i ↦ pi n t * x.p i t)
  have hCon : (∑ n : N, ∑ j ∈ M.toSpaceTimeMarket.consumersAt n, pi n t * x.d j t) =
      ∑ j : D, pi (M.toSpaceTimeMarket.conNode j) t * x.d j t :=
    sum_fiber_eq M.toSpaceTimeMarket.conNode (fun n j ↦ pi n t * x.d j t)
  have hEsrD : (∑ n : N, ∑ b ∈ M.esrsAt n, pi n t * x.pD b t) =
      ∑ b : B, pi (M.esrNode b) t * x.pD b t :=
    sum_fiber_eq M.esrNode (fun n b ↦ pi n t * x.pD b t)
  have hEsrC : (∑ n : N, ∑ b ∈ M.esrsAt n, pi n t * x.pC b t) =
      ∑ b : B, pi (M.esrNode b) t * x.pC b t :=
    sum_fiber_eq M.esrNode (fun n b ↦ pi n t * x.pC b t)
  have hLagNode :
      (∑ n : N, pi n t * nodalBalanceResidual M x n t) =
        (∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeRec k) t * x.f k t) +
          (∑ i : S, pi (M.toSpaceTimeMarket.supNode i) t * x.p i t) +
          (∑ b : B, pi (M.esrNode b) t * x.pD b t) -
          ((∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeSnd k) t * x.f k t) +
            (∑ j : D, pi (M.toSpaceTimeMarket.conNode j) t * x.d j t) +
            (∑ b : B, pi (M.esrNode b) t * x.pC b t)) := by
    simp only [nodalBalanceResidual_def, mul_sub, mul_add, Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hRec, hSnd, hSup, hCon, hEsrD, hEsrC]
  rw [hLagNode]
  change (∑ i : S, M.alphaP i t * x.p i t) + (∑ k : DirectedEdge L, M.alphaF k t * x.f k t) -
      (∑ j : D, M.alphaD j t * x.d j t) +
      ((∑ b : B, M.alphaSC b t * x.pC b t) + (∑ b : B, M.alphaSD b t * x.pD b t)) -
      ((∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeRec k) t * x.f k t) +
        (∑ i : S, pi (M.toSpaceTimeMarket.supNode i) t * x.p i t) +
        (∑ b : B, pi (M.esrNode b) t * x.pD b t) -
        ((∑ k : DirectedEdge L, pi (M.toSpaceTimeMarket.edgeSnd k) t * x.f k t) +
          (∑ j : D, pi (M.toSpaceTimeMarket.conNode j) t * x.d j t) +
          (∑ b : B, pi (M.esrNode b) t * x.pC b t))) =
    -((∑ j : D, (M.alphaD j t - pi (M.toSpaceTimeMarket.conNode j) t) * x.d j t) +
      (∑ i : S, (pi (M.toSpaceTimeMarket.supNode i) t - M.alphaP i t) * x.p i t) +
      (∑ k : DirectedEdge L,
        (pi (M.toSpaceTimeMarket.edgeRec k) t - pi (M.toSpaceTimeMarket.edgeSnd k) t -
          M.alphaF k t) * x.f k t) +
      (∑ b : B, ((pi (M.esrNode b) t - M.alphaSD b t) * x.pD b t -
        (pi (M.esrNode b) t + M.alphaSC b t) * x.pC b t)))
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Partial Lagrangian dual function $\mathcal{D}(\pi)$ obtained by minimizing the partial
Lagrangian over the local grid and ESR operational constraints. -/
@[expose] noncomputable def baseESRDualObj {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (pi : N → Fin T → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x : ESRAllocation N L S D B T,
    IsFeasibleBaseESRRelaxed M x ∧ baseESRLagrangian M x pi = v}

/-- Definitional equation for `baseESRDualObj`. -/
theorem baseESRDualObj_def {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (pi : N → Fin T → ℝ) :
    baseESRDualObj M pi =
      sInf {v : ℝ | ∃ x : ESRAllocation N L S D B T,
        IsFeasibleBaseESRRelaxed M x ∧ baseESRLagrangian M x pi = v} :=
  rfl

/-- Primal-dual saddle-point optimality for the base ESR market: $x^*$ is primal feasible and
minimizes the partial Lagrangian at $\pi^*$ over all locally feasible allocations. -/
def IsLagrangianSaddleBaseESR {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T) (piStar : N → Fin T → ℝ) :
    Prop :=
  IsFeasibleBaseESR M xStar ∧
    ∀ x', IsFeasibleBaseESRRelaxed M x' →
      baseESRLagrangian M xStar piStar ≤ baseESRLagrangian M x' piStar

/-- Definitional characterization of `IsLagrangianSaddleBaseESR`. -/
theorem isLagrangianSaddleBaseESR_iff {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T) (piStar : N → Fin T → ℝ) :
    IsLagrangianSaddleBaseESR M xStar piStar ↔
      IsFeasibleBaseESR M xStar ∧
        ∀ x', IsFeasibleBaseESRRelaxed M x' →
          baseESRLagrangian M xStar piStar ≤ baseESRLagrangian M x' piStar := by rfl

/-- Weak duality: whenever the dual set is bounded below, the partial Lagrangian dual objective at
any $\pi$ is at most the primal objective of any primal feasible allocation $x$. -/
theorem baseESRDualObj_le_esrMarketObj {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) (pi : N → Fin T → ℝ)
    (hx : IsFeasibleBaseESR M x)
    (hbdd : BddBelow {v : ℝ | ∃ x' : ESRAllocation N L S D B T,
      IsFeasibleBaseESRRelaxed M x' ∧ baseESRLagrangian M x' pi = v}) :
    baseESRDualObj M pi ≤ esrMarketObj M x := by
  have hEq : baseESRLagrangian M x pi = esrMarketObj M x :=
    baseESRLagrangian_eq_of_nodal_balance M x pi fun n t ↦ sub_eq_zero.mpr (hx.nodal_balance n t)
  rw [← hEq, baseESRDualObj_def]
  exact csInf_le hbdd ⟨x, hx.toIsFeasibleBaseESRRelaxed, rfl⟩

/-- Any primal-dual saddle point $(x^*, \pi^*)$ of the partial Lagrangian yields a primal optimal
allocation $x^*$ of the base ESR market. -/
theorem IsLagrangianSaddleBaseESR.isOptimalBaseESR {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) :
    IsOptimalBaseESR M xStar := by
  refine ⟨h.1, fun x' hx' ↦ ?_⟩
  have hStarEq : baseESRLagrangian M xStar piStar = esrMarketObj M xStar :=
    baseESRLagrangian_eq_of_nodal_balance M xStar piStar fun n t ↦
      sub_eq_zero.mpr (h.1.nodal_balance n t)
  have hPrimeEq : baseESRLagrangian M x' piStar = esrMarketObj M x' :=
    baseESRLagrangian_eq_of_nodal_balance M x' piStar fun n t ↦
      sub_eq_zero.mpr (hx'.nodal_balance n t)
  rw [← hStarEq, ← hPrimeEq]
  exact h.2 x' hx'.toIsFeasibleBaseESRRelaxed

/-- Zero duality gap at a primal-dual saddle point $(x^*, \pi^*)$. -/
theorem IsLagrangianSaddleBaseESR.baseESRDualObj_eq_esrMarketObj {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) :
    baseESRDualObj M piStar = esrMarketObj M xStar := by
  have hStarEq : baseESRLagrangian M xStar piStar = esrMarketObj M xStar :=
    baseESRLagrangian_eq_of_nodal_balance M xStar piStar fun n t ↦
      sub_eq_zero.mpr (h.1.nodal_balance n t)
  have hbdd : BddBelow {v : ℝ | ∃ x' : ESRAllocation N L S D B T,
      IsFeasibleBaseESRRelaxed M x' ∧ baseESRLagrangian M x' piStar = v} := by
    refine ⟨baseESRLagrangian M xStar piStar, ?_⟩
    rintro v ⟨x', hx', rfl⟩
    exact h.2 x' hx'
  refine le_antisymm (baseESRDualObj_le_esrMarketObj M xStar piStar h.1 hbdd) ?_
  rw [baseESRDualObj_def, ← hStarEq]
  refine le_csInf
    (s := {v : ℝ | ∃ x' : ESRAllocation N L S D B T,
      IsFeasibleBaseESRRelaxed M x' ∧ baseESRLagrangian M x' piStar = v})
    ⟨baseESRLagrangian M xStar piStar, ⟨xStar, h.1.toIsFeasibleBaseESRRelaxed, rfl⟩⟩ ?_
  rintro v ⟨x', hx', rfl⟩
  exact h.2 x' hx'

/-! ### Strong LP Duality for Partial-Lagrangian Saddle-Point Prices -/

section LPDuality

private abbrev BaseVar (N L S D B : Type*) (T : ℕ) :=
  (D × Fin T) ⊕ (S × Fin T) ⊕ (DirectedEdge L × Fin T) ⊕
    (N × Fin T) ⊕ (B × Fin T) ⊕ (B × Fin T)

private abbrev BaseRelRow (L S D B : Type*) (T : ℕ) :=
  (L × Fin T) ⊕ (L × Fin T) ⊕ (B × Fin T) ⊕ (B × Fin T) ⊕ (B × Fin T) ⊕
    (B × Fin T) ⊕ (B × Fin T) ⊕ (D × Fin T) ⊕ (D × Fin T) ⊕ (S × Fin T) ⊕
    (S × Fin T) ⊕ (DirectedEdge L × Fin T) ⊕ (DirectedEdge L × Fin T)

private def baseToVec {N L S D B : Type*} {T : ℕ}
    (x : ESRAllocation N L S D B T) : BaseVar N L S D B T → ℝ
  | .inl (j, t) => x.d j t
  | .inr (.inl (i, t)) => x.p i t
  | .inr (.inr (.inl (k, t))) => x.f k t
  | .inr (.inr (.inr (.inl (n, t)))) => x.theta n t
  | .inr (.inr (.inr (.inr (.inl (b, t))))) => x.pC b t
  | .inr (.inr (.inr (.inr (.inr (b, t))))) => x.pD b t

private def baseOfVec {N L S D B : Type*} {T : ℕ}
    (z : BaseVar N L S D B T → ℝ) : ESRAllocation N L S D B T where
  d j t := z (.inl (j, t))
  p i t := z (.inr (.inl (i, t)))
  f k t := z (.inr (.inr (.inl (k, t))))
  theta n t := z (.inr (.inr (.inr (.inl (n, t)))))
  pC b t := z (.inr (.inr (.inr (.inr (.inl (b, t))))))
  pD b t := z (.inr (.inr (.inr (.inr (.inr (b, t))))))

private noncomputable def baseRowEval {N L S D B : Type*} {T : ℕ}
    (M : ESRMarket N L S D B T) (r : BaseRelRow L S D B T)
    (x : ESRAllocation N L S D B T) : ℝ :=
  match r with
  | .inl (l, t) =>
    x.f (.pos l) t - x.f (.neg l) t -
      M.toSpaceTimeMarket.susceptance l *
        (x.theta (M.toSpaceTimeMarket.lineSnd l) t - x.theta (M.toSpaceTimeMarket.lineRec l) t)
  | .inr (.inl (l, t)) =>
    -(x.f (.pos l) t - x.f (.neg l) t -
      M.toSpaceTimeMarket.susceptance l *
        (x.theta (M.toSpaceTimeMarket.lineSnd l) t - x.theta (M.toSpaceTimeMarket.lineRec l) t))
  | .inr (.inr (.inl (b, t))) =>
    -netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  | .inr (.inr (.inr (.inl (b, t)))) =>
    netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  | .inr (.inr (.inr (.inr (.inl (b, t))))) =>
    x.pC b t + x.pD b t
  | .inr (.inr (.inr (.inr (.inr (.inl (b, t)))))) =>
    -x.pC b t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, t))))))) =>
    -x.pD b t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, t)))))))) =>
    -x.d j t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, t))))))))) =>
    x.d j t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t)))))))))) =>
    -x.p i t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))))))) =>
    x.p i t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, t)))))))))))) =>
    -(x.theta (M.toSpaceTimeMarket.edgeRec k) t - x.theta (M.toSpaceTimeMarket.edgeSnd k) t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k, t)))))))))))) =>
    x.theta (M.toSpaceTimeMarket.edgeRec k) t - x.theta (M.toSpaceTimeMarket.edgeSnd k) t

private def baseRowRhs {N L S D B : Type*} {T : ℕ}
    (M : ESRMarket N L S D B T) (r : BaseRelRow L S D B T) : ℝ :=
  match r with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (b, t))) => -(M.esrParams b).deltaSLb t
  | .inr (.inr (.inr (.inl (b, _)))) => (M.esrParams b).deltaSUb
  | .inr (.inr (.inr (.inr (.inl (b, _))))) => (M.esrParams b).pMax
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, t))))))))) =>
    M.toSpaceTimeMarket.dBar j t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))))))) =>
    M.toSpaceTimeMarket.pBar i t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, t)))))))))))) =>
    M.toSpaceTimeMarket.deltaThetaBar k t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k, t)))))))))))) =>
    M.toSpaceTimeMarket.deltaThetaBar k t

private lemma baseRowEval_le_baseRowRhs_iff {N L S D B : Type*} {T : ℕ}
    (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    (∀ r : BaseRelRow L S D B T, baseRowEval M r x ≤ baseRowRhs M r) ↔
      IsFeasibleBaseESRRelaxed M x := by
  constructor
  · intro h
    refine ⟨fun l t ↦ ?_, fun b t ↦ ?_, fun b t ↦ ?_, fun b t ↦ ?_,
      fun b t ↦ ?_, fun b t ↦ ?_, ⟨fun j t ↦ ⟨?_, ?_⟩, fun i t ↦ ⟨?_, ?_⟩, fun k t ↦ ⟨?_, ?_⟩⟩⟩
    · have h1 : baseRowEval M (.inl (l, t)) x ≤ 0 := h (.inl (l, t))
      have h2 : baseRowEval M (.inr (.inl (l, t))) x ≤ 0 := h (.inr (.inl (l, t)))
      dsimp [baseRowEval] at h1 h2
      linarith
    · have h1 := h (.inr (.inr (.inl (b, t))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · exact h (.inr (.inr (.inr (.inl (b, t)))))
    · exact h (.inr (.inr (.inr (.inr (.inl (b, t))))))
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inl (b, t)))))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, t))))))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, t)))))))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · exact h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, t))))))))))
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t)))))))))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · exact h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))))))))
    · have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (k, t)))))))))))))
      dsimp [baseRowEval, baseRowRhs] at h1
      linarith
    · exact h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (k, t)))))))))))))
  · intro hx r
    rcases r with ⟨l, t⟩ | ⟨l, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ |
      ⟨j, t⟩ | ⟨j, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨k, t⟩ | ⟨k, t⟩
    · dsimp [baseRowEval, baseRowRhs]; rw [hx.dc_flow l t]; ring_nf; exact le_rfl
    · dsimp [baseRowEval, baseRowRhs]; rw [hx.dc_flow l t]; ring_nf; exact le_rfl
    · dsimp [baseRowEval, baseRowRhs]; linarith [hx.energy_lower b t]
    · exact hx.energy_upper b t
    · exact hx.power_cap b t
    · dsimp [baseRowEval, baseRowRhs]; linarith [hx.pC_nonneg b t]
    · dsimp [baseRowEval, baseRowRhs]; linarith [hx.pD_nonneg b t]
    · dsimp [baseRowEval, baseRowRhs]; linarith [(hx.grid_cap.1 j t).1]
    · exact (hx.grid_cap.1 j t).2
    · dsimp [baseRowEval, baseRowRhs]; linarith [(hx.grid_cap.2.1 i t).1]
    · exact (hx.grid_cap.2.1 i t).2
    · dsimp [baseRowEval, baseRowRhs]; linarith [(hx.grid_cap.2.2 k t).1]
    · exact (hx.grid_cap.2.2 k t).2

private lemma linear_pi_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (hf0 : f 0 = 0)
    (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hfsmul : ∀ (a : ℝ) x, f (a • x) = a * f x)
    (z : ι → ℝ) :
    (∑ v : ι, f (Pi.single v 1) * z v) = f z := by
  have hz : (∑ v : ι, z v • Pi.single v (1 : ℝ)) = z := by
    ext w
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hz]
  have hsum : ∀ s : Finset ι,
      f (∑ v ∈ s, z v • Pi.single v (1 : ℝ)) = ∑ v ∈ s, f (Pi.single v 1) * z v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hf0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hfadd, hfsmul, ih, Finset.sum_insert ha, mul_comm]
  exact (hsum Finset.univ).symm

private lemma baseRowEval_linear {N L S D B : Type*} {T : ℕ}
    (M : ESRMarket N L S D B T) (r : BaseRelRow L S D B T) :
    baseRowEval M r (baseOfVec 0) = 0 ∧
      (∀ z₁ z₂, baseRowEval M r (baseOfVec (z₁ + z₂)) =
        baseRowEval M r (baseOfVec z₁) + baseRowEval M r (baseOfVec z₂)) ∧
      (∀ (a : ℝ) z, baseRowEval M r (baseOfVec (a • z)) =
        a * baseRowEval M r (baseOfVec z)) := by
  rcases r with ⟨l, t⟩ | ⟨l, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ |
    ⟨j, t⟩ | ⟨j, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨k, t⟩ | ⟨k, t⟩
  all_goals
    refine ⟨by simp [baseRowEval, baseOfVec, netSOCChange_def], fun z₁ z₂ ↦ ?_, fun a z ↦ ?_⟩
    all_goals
      simp only [baseRowEval, baseOfVec, netSOCChange_def, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      first | done | ring

private lemma nodalBalanceResidual_linear {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (n : N) (t : Fin T) :
    nodalBalanceResidual M (baseOfVec 0) n t = 0 ∧
      (∀ z₁ z₂, nodalBalanceResidual M (baseOfVec (z₁ + z₂)) n t =
        nodalBalanceResidual M (baseOfVec z₁) n t + nodalBalanceResidual M (baseOfVec z₂) n t) ∧
      (∀ (a : ℝ) z, nodalBalanceResidual M (baseOfVec (a • z)) n t =
        a * nodalBalanceResidual M (baseOfVec z) n t) := by
  refine ⟨?_, fun z₁ z₂ ↦ ?_, fun a z ↦ ?_⟩
  all_goals
    simp only [nodalBalanceResidual_def, baseOfVec, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_const_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private lemma esrMarketObj_linear {N L S D B : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype B] {T : ℕ}
    (M : ESRMarket N L S D B T) :
    esrMarketObj M (baseOfVec 0) = 0 ∧
      (∀ z₁ z₂, esrMarketObj M (baseOfVec (z₁ + z₂)) =
        esrMarketObj M (baseOfVec z₁) + esrMarketObj M (baseOfVec z₂)) ∧
      (∀ (a : ℝ) z, esrMarketObj M (baseOfVec (a • z)) =
        a * esrMarketObj M (baseOfVec z)) := by
  refine ⟨?_, fun z₁ z₂ ↦ ?_, fun a z ↦ ?_⟩
  · simp [esrMarketObj_def, baseMarketObj_def, baseOfVec]
  · simp only [esrMarketObj_def, baseMarketObj_def, baseOfVec, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  · simp only [esrMarketObj_def, baseMarketObj_def, baseOfVec, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm]

/-- **Strong LP partial-Lagrangian saddle-point existence**: every primal optimal allocation $x^*$
of the base ESR market admits locational marginal prices $\pi^* : \mathcal{N} \times \mathcal{T}
\to \mathbb{R}$ such that $(x^*, \pi^*)$ is a saddle point of the partial Lagrangian. -/
theorem exists_piStar_isLagrangianSaddleBaseESR_of_isOptimalBaseESR {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T)
    (hOpt : IsOptimalBaseESR M xStar) :
    ∃ piStar : N → Fin T → ℝ, IsLagrangianSaddleBaseESR M xStar piStar := by
  classical
  let RowAll := BaseRelRow L S D B T ⊕ (N × Fin T) ⊕ (N × Fin T)
  let A : Matrix RowAll (BaseVar N L S D B T) ℝ := Matrix.of fun r v ↦
    match r with
    | .inl rRel => baseRowEval M rRel (baseOfVec (Pi.single v 1))
    | .inr (.inl (n, t)) => nodalBalanceResidual M (baseOfVec (Pi.single v 1)) n t
    | .inr (.inr (n, t)) => -nodalBalanceResidual M (baseOfVec (Pi.single v 1)) n t
  let rhs : RowAll → ℝ := fun r ↦
    match r with
    | .inl rRel => baseRowRhs M rRel
    | .inr (.inl _) => 0
    | .inr (.inr _) => 0
  let c : BaseVar N L S D B T → ℝ := fun v ↦ esrMarketObj M (baseOfVec (Pi.single v 1))
  have hA_rel : ∀ (rRel : BaseRelRow L S D B T) (z : BaseVar N L S D B T → ℝ),
      (A *ᵥ z) (.inl rRel) = baseRowEval M rRel (baseOfVec z) := by
    intro rRel z
    obtain ⟨h0, hadd, hsmul⟩ := baseRowEval_linear M rRel
    simpa [A, Matrix.mulVec, dotProduct] using
      linear_pi_eq_sum (fun w ↦ baseRowEval M rRel (baseOfVec w)) h0 hadd hsmul z
  have hA_balPos : ∀ (n : N) (t : Fin T) (z : BaseVar N L S D B T → ℝ),
      (A *ᵥ z) (.inr (.inl (n, t))) = nodalBalanceResidual M (baseOfVec z) n t := by
    intro n t z
    obtain ⟨h0, hadd, hsmul⟩ := nodalBalanceResidual_linear M n t
    simpa [A, Matrix.mulVec, dotProduct] using
      linear_pi_eq_sum (fun w ↦ nodalBalanceResidual M (baseOfVec w) n t) h0 hadd hsmul z
  have hA_balNeg : ∀ (n : N) (t : Fin T) (z : BaseVar N L S D B T → ℝ),
      (A *ᵥ z) (.inr (.inr (n, t))) = -nodalBalanceResidual M (baseOfVec z) n t := by
    intro n t z
    obtain ⟨h0, hadd, hsmul⟩ := nodalBalanceResidual_linear M n t
    have hlin := linear_pi_eq_sum (fun w ↦ nodalBalanceResidual M (baseOfVec w) n t) h0 hadd hsmul z
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hlin]
  have hc_dot : ∀ z : BaseVar N L S D B T → ℝ, c ⬝ᵥ z = esrMarketObj M (baseOfVec z) := by
    intro z
    obtain ⟨h0, hadd, hsmul⟩ := esrMarketObj_linear M
    simpa [c, dotProduct] using
      linear_pi_eq_sum (fun w ↦ esrMarketObj M (baseOfVec w)) h0 hadd hsmul z
  have hFeasIff : ∀ z : BaseVar N L S D B T → ℝ,
      A *ᵥ z ≤ rhs ↔ IsFeasibleBaseESR M (baseOfVec z) := by
    intro z
    rw [isFeasibleBaseESR_iff_nodal_balance_and_relaxed, ← baseRowEval_le_baseRowRhs_iff]
    constructor
    · intro hAz
      refine ⟨fun n t ↦ ?_, fun rRel ↦ ?_⟩
      · have hp : (A *ᵥ z) (.inr (.inl (n, t))) ≤ 0 := hAz (.inr (.inl (n, t)))
        have hn : (A *ᵥ z) (.inr (.inr (n, t))) ≤ 0 := hAz (.inr (.inr (n, t)))
        rw [hA_balPos] at hp
        rw [hA_balNeg] at hn
        rw [nodalBalanceResidual_def] at hp hn
        linarith
      · have hr : (A *ᵥ z) (.inl rRel) ≤ baseRowRhs M rRel := hAz (.inl rRel)
        rwa [hA_rel] at hr
    · rintro ⟨hbal, hrel⟩ (rRel | ⟨n, t⟩ | ⟨n, t⟩)
      · rw [hA_rel]; exact hrel rRel
      · rw [hA_balPos, nodalBalanceResidual_def, hbal n t, sub_self]
      · rw [hA_balNeg, nodalBalanceResidual_def, hbal n t, sub_self, neg_zero]
  have hne : ∃ z : BaseVar N L S D B T → ℝ, A *ᵥ z ≤ rhs :=
    ⟨baseToVec xStar, (hFeasIff (baseToVec xStar)).mpr hOpt.1⟩
  have hValid : ∀ z : BaseVar N L S D B T → ℝ,
      A *ᵥ z ≤ rhs → (-c) ⬝ᵥ z ≤ (-c) ⬝ᵥ baseToVec xStar := by
    intro z hz
    rw [neg_dotProduct, neg_dotProduct, hc_dot, hc_dot]
    exact neg_le_neg (hOpt.2 (baseOfVec z) ((hFeasIff z).mp hz))
  obtain ⟨u, hu0, hAu, hurhs⟩ := (A.farkas_affine hne (-c) ((-c) ⬝ᵥ baseToVec xStar)).mp hValid
  let piStar : N → Fin T → ℝ := fun n t ↦ u (.inr (.inr (n, t))) - u (.inr (.inl (n, t)))
  refine ⟨piStar, hOpt.1, fun x' hx' ↦ ?_⟩
  have hpair : ∀ z : BaseVar N L S D B T → ℝ,
      u ⬝ᵥ (A *ᵥ z) = -esrMarketObj M (baseOfVec z) := by
    intro z
    have htrans : (Aᵀ *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (A *ᵥ z) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← htrans, hAu, neg_dotProduct, hc_dot]
  have hRowAllSum : ∀ f : RowAll → ℝ,
      (∑ r : RowAll, f r) =
        (∑ rRel : BaseRelRow L S D B T, f (.inl rRel)) +
          (∑ n : N, ∑ t : Fin T, f (.inr (.inl (n, t)))) +
          ∑ n : N, ∑ t : Fin T, f (.inr (.inr (n, t))) := by
    intro f
    rw [Fintype.sum_sum_type (f := f), Fintype.sum_sum_type (f := fun x ↦ f (.inr x)),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    ring
  have hudot : ∀ z : BaseVar N L S D B T → ℝ,
      u ⬝ᵥ (A *ᵥ z) =
        (∑ rRel : BaseRelRow L S D B T, u (.inl rRel) * baseRowEval M rRel (baseOfVec z)) -
          ∑ n : N, ∑ t : Fin T, piStar n t * nodalBalanceResidual M (baseOfVec z) n t := by
    intro z
    rw [dotProduct, hRowAllSum]
    simp only [hA_rel, hA_balPos, hA_balNeg]
    have hnode :
        ((∑ n : N, ∑ t : Fin T,
            u (.inr (.inl (n, t))) * nodalBalanceResidual M (baseOfVec z) n t) +
          ∑ n : N, ∑ t : Fin T,
            u (.inr (.inr (n, t))) * -nodalBalanceResidual M (baseOfVec z) n t) =
        - ∑ n : N, ∑ t : Fin T, piStar n t * nodalBalanceResidual M (baseOfVec z) n t := by
      simp only [piStar, sub_mul, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    linarith
  have hurhs_rel :
      u ⬝ᵥ rhs = ∑ rRel : BaseRelRow L S D B T, u (.inl rRel) * baseRowRhs M rRel := by
    rw [dotProduct, hRowAllSum]
    simp [rhs]
  have hStarEq : baseESRLagrangian M xStar piStar = esrMarketObj M xStar :=
    baseESRLagrangian_eq_of_nodal_balance M xStar piStar fun n t ↦
      sub_eq_zero.mpr (hOpt.1.nodal_balance n t)
  have hPrimeBound :
      (∑ rRel : BaseRelRow L S D B T, u (.inl rRel) * baseRowEval M rRel x') ≤
        ∑ rRel : BaseRelRow L S D B T, u (.inl rRel) * baseRowRhs M rRel := by
    refine Finset.sum_le_sum fun rRel _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((baseRowEval_le_baseRowRhs_iff M x').mpr hx' rRel)
      (hu0 (.inl rRel))
  have hPrimeLag :
      - (∑ rRel : BaseRelRow L S D B T, u (.inl rRel) * baseRowRhs M rRel) ≤
        baseESRLagrangian M x' piStar := by
    have hp := hpair (baseToVec x')
    have hu := hudot (baseToVec x')
    have hx'eq : baseOfVec (baseToVec x') = x' := rfl
    rw [hx'eq] at hp hu
    have hbaldiff :
        baseESRLagrangian M x' piStar =
          esrMarketObj M x' - ∑ n : N, ∑ t : Fin T, piStar n t * nodalBalanceResidual M x' n t :=
      baseESRLagrangian_def M x' piStar
    linarith
  rw [neg_dotProduct, hc_dot, hurhs_rel] at hurhs
  have hStarOf : baseOfVec (baseToVec xStar) = xStar := rfl
  rw [hStarOf] at hurhs
  linarith

/-- Characterization of primal optimality in the base ESR market by existence of locational
marginal prices forming a partial-Lagrangian saddle point. -/
theorem isOptimalBaseESR_iff_exists_isLagrangianSaddleBaseESR {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (xStar : ESRAllocation N L S D B T) :
    IsOptimalBaseESR M xStar ↔
      ∃ piStar : N → Fin T → ℝ, IsLagrangianSaddleBaseESR M xStar piStar :=
  ⟨exists_piStar_isLagrangianSaddleBaseESR_of_isOptimalBaseESR M xStar,
    fun ⟨_, hSaddle⟩ ↦ hSaddle.isOptimalBaseESR⟩

end LPDuality

/-! ### Individual ESR Profit Maximization and Lagrangian Decomposition -/

/-- Objective function of the individual ESR profit maximization problem at node price profile
$\pi_b : \mathrm{Fin}\,T \to \mathbb{R}$. -/
@[expose] def esrProfitObj {T : ℕ} (alphaSC alphaSD piB pC pD : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ((piB t - alphaSD t) * pD t - (piB t + alphaSC t) * pC t)

/-- Definitional equation for `esrProfitObj`. -/
theorem esrProfitObj_def {T : ℕ} (alphaSC alphaSD piB pC pD : Fin T → ℝ) :
    esrProfitObj alphaSC alphaSD piB pC pD =
      ∑ t : Fin T, ((piB t - alphaSD t) * pD t - (piB t + alphaSC t) * pC t) :=
  rfl

/-- Feasibility of charging and discharging schedules $(p^c, p^d)$ in the individual ESR profit
maximization problem (without explicit complementarity constraints). -/
structure IsFeasibleESRProfitMax (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) : Prop where
  /-- Lower cumulative state-of-charge bound including terminal restoration at the end of the
  horizon. -/
  energy_lower : ∀ t : Fin T, P.deltaSLb t ≤ netSOCChange P pC pD t
  /-- Upper cumulative state-of-charge bound. -/
  energy_upper : ∀ t : Fin T, netSOCChange P pC pD t ≤ P.deltaSUb
  /-- Power capacity bound. -/
  power_cap : ∀ t : Fin T, pC t + pD t ≤ P.pMax
  /-- Charging power non-negativity. -/
  pC_nonneg : ∀ t : Fin T, 0 ≤ pC t
  /-- Discharging power non-negativity. -/
  pD_nonneg : ∀ t : Fin T, 0 ≤ pD t

/-- Optimality of charging and discharging schedules $(p^{c*}, p^{d*})$ in the individual ESR
profit maximization problem. -/
def IsOptimalESRProfitMax (P : ESRParams) {T : ℕ}
    (alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ) : Prop :=
  IsFeasibleESRProfitMax P pCStar pDStar ∧
    ∀ pC pD, IsFeasibleESRProfitMax P pC pD →
      esrProfitObj alphaSC alphaSD piB pC pD ≤ esrProfitObj alphaSC alphaSD piB pCStar pDStar

/-- Definitional characterization of `IsOptimalESRProfitMax`. -/
theorem isOptimalESRProfitMax_def (P : ESRParams) {T : ℕ}
    (alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ) :
    IsOptimalESRProfitMax P alphaSC alphaSD piB pCStar pDStar ↔
      IsFeasibleESRProfitMax P pCStar pDStar ∧
        ∀ pC pD, IsFeasibleESRProfitMax P pC pD →
          esrProfitObj alphaSC alphaSD piB pC pD ≤
            esrProfitObj alphaSC alphaSD piB pCStar pDStar := by rfl

/-- **Lagrangian decomposition to individual ESR profit maximization**: at any primal-dual
saddle point $(x^*, \pi^*)$ of the base ESR market, each storage unit $b \in \mathcal{B}$ maximizes
its individual operating profit at the nodal price trajectory $\pi^*_{n(b),\cdot}$. -/
theorem IsLagrangianSaddleBaseESR.isOptimalESRProfitMax {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) (b0 : B) :
    IsOptimalESRProfitMax (M.esrParams b0) (M.alphaSC b0) (M.alphaSD b0)
      (fun t ↦ piStar (M.esrNode b0) t) (xStar.pC b0) (xStar.pD b0) := by
  classical
  refine ⟨⟨h.1.energy_lower b0, h.1.energy_upper b0, h.1.power_cap b0,
    h.1.pC_nonneg b0, h.1.pD_nonneg b0⟩, fun pC pD hfeas ↦ ?_⟩
  let x' : ESRAllocation N L S D B T :=
    { toBaseAllocation := xStar.toBaseAllocation
      pC := Function.update xStar.pC b0 pC
      pD := Function.update xStar.pD b0 pD }
  have hx' : IsFeasibleBaseESRRelaxed M x' := by
    refine ⟨h.1.dc_flow, fun b t ↦ ?_, fun b t ↦ ?_, fun b t ↦ ?_,
      fun b t ↦ ?_, fun b t ↦ ?_, h.1.grid_cap⟩
    · by_cases hb : b = b0
      · subst hb; simp only [x', Function.update_self]; exact hfeas.energy_lower t
      · simp only [x', Function.update_of_ne hb]; exact h.1.energy_lower b t
    · by_cases hb : b = b0
      · subst hb; simp only [x', Function.update_self]; exact hfeas.energy_upper t
      · simp only [x', Function.update_of_ne hb]; exact h.1.energy_upper b t
    · by_cases hb : b = b0
      · subst hb; simp only [x', Function.update_self]; exact hfeas.power_cap t
      · simp only [x', Function.update_of_ne hb]; exact h.1.power_cap b t
    · by_cases hb : b = b0
      · subst hb; simp only [x', Function.update_self]; exact hfeas.pC_nonneg t
      · simp only [x', Function.update_of_ne hb]; exact h.1.pC_nonneg b t
    · by_cases hb : b = b0
      · subst hb; simp only [x', Function.update_self]; exact hfeas.pD_nonneg t
      · simp only [x', Function.update_of_ne hb]; exact h.1.pD_nonneg b t
  have hLag := h.2 x' hx'
  rw [baseESRLagrangian_eq_neg_sum_profits, baseESRLagrangian_eq_neg_sum_profits] at hLag
  have hSumLe :
      (∑ t : Fin T, ∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * x'.pD b t -
        (piStar (M.esrNode b) t + M.alphaSC b t) * x'.pC b t)) ≤
      ∑ t : Fin T, ∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * xStar.pD b t -
        (piStar (M.esrNode b) t + M.alphaSC b t) * xStar.pC b t) := by
    have h1 :
        (∑ t : Fin T,
          ((∑ j : D, consumerProfit M.toSpaceTimeMarket piStar x'.d j t) +
            (∑ i : S, supplierProfit M.toSpaceTimeMarket piStar x'.p i t) +
            (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket piStar x'.f k t) +
            (∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * x'.pD b t -
              (piStar (M.esrNode b) t + M.alphaSC b t) * x'.pC b t)))) ≤
        ∑ t : Fin T,
          ((∑ j : D, consumerProfit M.toSpaceTimeMarket piStar xStar.d j t) +
            (∑ i : S, supplierProfit M.toSpaceTimeMarket piStar xStar.p i t) +
            (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket piStar xStar.f k t) +
            (∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * xStar.pD b t -
              (piStar (M.esrNode b) t + M.alphaSC b t) * xStar.pC b t))) :=
      neg_le_neg_iff.mp hLag
    have hBaseEq :
        (∑ t : Fin T,
          ((∑ j : D, consumerProfit M.toSpaceTimeMarket piStar x'.d j t) +
            (∑ i : S, supplierProfit M.toSpaceTimeMarket piStar x'.p i t) +
            (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket piStar x'.f k t))) =
        ∑ t : Fin T,
          ((∑ j : D, consumerProfit M.toSpaceTimeMarket piStar xStar.d j t) +
            (∑ i : S, supplierProfit M.toSpaceTimeMarket piStar xStar.p i t) +
            (∑ k : DirectedEdge L, lineProfit M.toSpaceTimeMarket piStar xStar.f k t)) := rfl
    simp only [Finset.sum_add_distrib] at h1 hBaseEq
    linarith
  have hDiff :
      ((∑ t : Fin T, ∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * x'.pD b t -
          (piStar (M.esrNode b) t + M.alphaSC b t) * x'.pC b t)) -
        ∑ t : Fin T, ∑ b : B, ((piStar (M.esrNode b) t - M.alphaSD b t) * xStar.pD b t -
          (piStar (M.esrNode b) t + M.alphaSC b t) * xStar.pC b t)) =
      esrProfitObj (M.alphaSC b0) (M.alphaSD b0) (fun t ↦ piStar (M.esrNode b0) t) pC pD -
        esrProfitObj (M.alphaSC b0) (M.alphaSD b0)
          (fun t ↦ piStar (M.esrNode b0) t) (xStar.pC b0) (xStar.pD b0) := by
    rw [← Finset.sum_sub_distrib, esrProfitObj_def, esrProfitObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b0]
    · simp only [x', Function.update_self]
    · intro b _ hb
      simp only [x', Function.update_of_ne hb, sub_self]
    · intro hb0
      exact absurd (Finset.mem_univ b0) hb0
  linarith

/-! ### Charging/Discharging Complementarity Condition -/

/-- Simultaneous-dispatch elimination perturbation
$\epsilon_t := \min\{p^c_t, p^d_t / \eta_b\}$. -/
@[expose] noncomputable def esrComplPerturb (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) : ℝ :=
  min (pC t) (pD t / P.roundTripEff)

/-- Perturbed charging schedule $p^c_t - \epsilon_t$ eliminating simultaneous charging and
discharging. -/
@[expose] noncomputable def esrComplPC (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) : ℝ :=
  pC t - esrComplPerturb P pC pD t

/-- Perturbed discharging schedule $p^d_t - \eta_b \epsilon_t$ preserving cumulative state of
charge while eliminating simultaneous charging and discharging. -/
@[expose] noncomputable def esrComplPD (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) : ℝ :=
  pD t - P.roundTripEff * esrComplPerturb P pC pD t

private lemma esrComplPerturb_nonneg {P : ESRParams} (hEtaPos : 0 < P.roundTripEff)
    {T : ℕ} {pC pD : Fin T → ℝ} (hfeas : IsFeasibleESRProfitMax P pC pD) (t : Fin T) :
    0 ≤ esrComplPerturb P pC pD t :=
  le_min (hfeas.pC_nonneg t) (div_nonneg (hfeas.pD_nonneg t) hEtaPos.le)

private lemma netSOCChange_sub_perturb {P : ESRParams} (hP : P.WellPosed) {T : ℕ}
    (pC pD eps : Fin T → ℝ) (t : Fin T) :
    netSOCChange P (fun s ↦ pC s - eps s) (fun s ↦ pD s - P.roundTripEff * eps s) t =
      netSOCChange P pC pD t := by
  simp only [netSOCChange_def, ESRParams.roundTripEff_def, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hEtaD : P.etaD ≠ 0 := hP.etaD_ne_zero
  calc
    P.etaC * ((∑ s ∈ prefixTimes t, pC s) - ∑ s ∈ prefixTimes t, eps s) -
        (1 / P.etaD) *
          ((∑ s ∈ prefixTimes t, pD s) - P.etaC * P.etaD * ∑ s ∈ prefixTimes t, eps s)
      = P.etaC * (∑ s ∈ prefixTimes t, pC s) - (1 / P.etaD) * (∑ s ∈ prefixTimes t, pD s) -
          (P.etaC - P.etaC * (P.etaD / P.etaD)) * ∑ s ∈ prefixTimes t, eps s := by ring
    _ = P.etaC * (∑ s ∈ prefixTimes t, pC s) - (1 / P.etaD) * (∑ s ∈ prefixTimes t, pD s) := by
      rw [div_self hEtaD]; ring

/-- Applying the simultaneous-dispatch elimination perturbation preserves feasibility in the
individual ESR profit maximization problem. -/
theorem isFeasibleESRProfitMax_esrCompl {P : ESRParams} (hP : P.WellPosed)
    (hEtaPos : 0 < P.roundTripEff) {T : ℕ} {pC pD : Fin T → ℝ}
    (hfeas : IsFeasibleESRProfitMax P pC pD) :
    IsFeasibleESRProfitMax P (esrComplPC P pC pD) (esrComplPD P pC pD) where
  energy_lower t := by
    change P.deltaSLb t ≤ netSOCChange P
      (fun s ↦ pC s - esrComplPerturb P pC pD s)
      (fun s ↦ pD s - P.roundTripEff * esrComplPerturb P pC pD s) t
    rw [netSOCChange_sub_perturb hP]; exact hfeas.energy_lower t
  energy_upper t := by
    change netSOCChange P
      (fun s ↦ pC s - esrComplPerturb P pC pD s)
      (fun s ↦ pD s - P.roundTripEff * esrComplPerturb P pC pD s) t ≤ P.deltaSUb
    rw [netSOCChange_sub_perturb hP]; exact hfeas.energy_upper t
  power_cap t := by
    have heps : 0 ≤ esrComplPerturb P pC pD t := esrComplPerturb_nonneg hEtaPos hfeas t
    have hEtaNonneg : 0 ≤ P.roundTripEff := hEtaPos.le
    dsimp only [esrComplPC, esrComplPD]
    nlinarith [hfeas.power_cap t, mul_nonneg hEtaNonneg heps]
  pC_nonneg t :=
    sub_nonneg.mpr (min_le_left _ _)
  pD_nonneg t := by
    have hle : esrComplPerturb P pC pD t ≤ pD t / P.roundTripEff := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hEtaPos.le
    rw [mul_div_cancel₀ _ hEtaPos.ne'] at hmul
    exact sub_nonneg.mpr hmul

/-- The perturbed schedule $(p^c - \epsilon, p^d - \eta_b \epsilon)$ satisfies charging/discharging
complementarity at every time interval. -/
theorem esrCompl_complementarity {P : ESRParams} (hEtaPos : 0 < P.roundTripEff)
    {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    esrComplPC P pC pD t * esrComplPD P pC pD t = 0 := by
  dsimp only [esrComplPC, esrComplPD, esrComplPerturb]
  rcases le_total (pC t) (pD t / P.roundTripEff) with hle | hle
  · rw [min_eq_left hle, sub_self, zero_mul]
  · rw [min_eq_right hle, mul_div_cancel₀ _ hEtaPos.ne', sub_self, mul_zero]

/-- Exact objective gain from eliminating simultaneous charging and discharging. -/
theorem esrProfitObj_esrCompl_sub (P : ESRParams) {T : ℕ}
    (alphaSC alphaSD piB pC pD : Fin T → ℝ) :
    esrProfitObj alphaSC alphaSD piB (esrComplPC P pC pD) (esrComplPD P pC pD) -
        esrProfitObj alphaSC alphaSD piB pC pD =
      ∑ t : Fin T, esrComplPerturb P pC pD t *
        (P.roundTripEff * alphaSD t + alphaSC t + (1 - P.roundTripEff) * piB t) := by
  simp only [esrProfitObj_def, esrComplPC, esrComplPD, ESRParams.roundTripEff_def P,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [esrComplPerturb]; rw [ESRParams.roundTripEff_def P]; ring

private lemma isFeasibleESRProfitMax_single_perturb {P : ESRParams} (hP : P.WellPosed)
    (hEtaPos : 0 < P.roundTripEff) {T : ℕ} {pC pD : Fin T → ℝ}
    (hfeas : IsFeasibleESRProfitMax P pC pD) (t0 : Fin T) :
    let eps : Fin T → ℝ := fun t ↦ if t = t0 then esrComplPerturb P pC pD t0 else 0
    IsFeasibleESRProfitMax P (fun t ↦ pC t - eps t) (fun t ↦ pD t - P.roundTripEff * eps t) := by
  classical
  intro eps
  have hall := isFeasibleESRProfitMax_esrCompl hP hEtaPos hfeas
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [netSOCChange_sub_perturb hP]; exact hfeas.energy_lower t
  · rw [netSOCChange_sub_perturb hP]; exact hfeas.energy_upper t
  · by_cases ht : t = t0
    · subst ht
      have hcap := hall.power_cap t
      dsimp only [esrComplPC, esrComplPD] at hcap
      simpa only [eps, ↓reduceIte] using hcap
    · simp only [eps, ht, ↓reduceIte, mul_zero, sub_zero]
      exact hfeas.power_cap t
  · by_cases ht : t = t0
    · subst ht
      have hpc := hall.pC_nonneg t
      dsimp only [esrComplPC] at hpc
      simpa only [eps, ↓reduceIte] using hpc
    · simp only [eps, ht, ↓reduceIte, sub_zero]
      exact hfeas.pC_nonneg t
  · by_cases ht : t = t0
    · subst ht
      have hpd := hall.pD_nonneg t
      dsimp only [esrComplPD] at hpd
      simpa only [eps, ↓reduceIte] using hpd
    · simp only [eps, ht, ↓reduceIte, mul_zero, sub_zero]
      exact hfeas.pD_nonneg t

private lemma price_margin_pos_of_gt {eta alphaSC alphaSD piB : ℝ}
    (hEtaLt : eta < 1)
    (hPrice : piB > -(1 / (1 - eta)) * (eta * alphaSD + alphaSC)) :
    0 < eta * alphaSD + alphaSC + (1 - eta) * piB := by
  have h1 : 0 < 1 - eta := sub_pos.mpr hEtaLt
  have hmul := mul_lt_mul_of_pos_left hPrice h1
  have hcancel : (1 - eta) * (-(1 / (1 - eta)) * (eta * alphaSD + alphaSC)) =
      -(eta * alphaSD + alphaSC) := by
    field_simp [h1.ne']
  linarith

private lemma price_margin_nonneg_of_ge {eta alphaSC alphaSD piB : ℝ}
    (hEtaLt : eta < 1)
    (hPrice : piB ≥ -(1 / (1 - eta)) * (eta * alphaSD + alphaSC)) :
    0 ≤ eta * alphaSD + alphaSC + (1 - eta) * piB := by
  have h1 : 0 < 1 - eta := sub_pos.mpr hEtaLt
  have hmul := mul_le_mul_of_nonneg_left hPrice h1.le
  have hcancel : (1 - eta) * (-(1 / (1 - eta)) * (eta * alphaSD + alphaSC)) =
      -(eta * alphaSD + alphaSC) := by
    field_simp [h1.ne']
  linarith

/-- **Sufficient complementarity condition for individual ESR profit maximization (strict
bound)**: when $0 < \eta_b < 1$, any optimal dispatch $(p^{c*}, p^{d*})$ satisfies
$p^{c*}_t \cdot p^{d*}_t = 0$ at every time $t$ where
$\pi_{b,t} > -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t})$. -/
theorem esrProfitMax_complementarity_of_strict {P : ESRParams} (hP : P.WellPosed)
    (hEtaPos : 0 < P.roundTripEff) (hEtaLt : P.roundTripEff < 1) {T : ℕ}
    {alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ}
    (hOpt : IsOptimalESRProfitMax P alphaSC alphaSD piB pCStar pDStar) (t : Fin T)
    (hPrice : piB t >
      -(1 / (1 - P.roundTripEff)) * (P.roundTripEff * alphaSD t + alphaSC t)) :
    pCStar t * pDStar t = 0 := by
  classical
  by_contra hne
  have hpC_pos : 0 < pCStar t :=
    lt_of_le_of_ne (hOpt.1.pC_nonneg t) fun h0 ↦ hne (by rw [← h0, zero_mul])
  have hpD_pos : 0 < pDStar t :=
    lt_of_le_of_ne (hOpt.1.pD_nonneg t) fun h0 ↦ hne (by rw [← h0, mul_zero])
  let eps : Fin T → ℝ := fun t' ↦ if t' = t then esrComplPerturb P pCStar pDStar t else 0
  let pC' : Fin T → ℝ := fun t' ↦ pCStar t' - eps t'
  let pD' : Fin T → ℝ := fun t' ↦ pDStar t' - P.roundTripEff * eps t'
  have heps_pos : 0 < eps t := by
    simp only [eps, ↓reduceIte, esrComplPerturb]
    exact lt_min hpC_pos (div_pos hpD_pos hEtaPos)
  have hfeas' : IsFeasibleESRProfitMax P pC' pD' :=
    isFeasibleESRProfitMax_single_perturb hP hEtaPos hOpt.1 t
  have hDiff :
      esrProfitObj alphaSC alphaSD piB pC' pD' -
        esrProfitObj alphaSC alphaSD piB pCStar pDStar =
      eps t * (P.roundTripEff * alphaSD t + alphaSC t + (1 - P.roundTripEff) * piB t) := by
    simp only [esrProfitObj_def, pC', pD', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single t]
    · ring
    · intro t' _ ht'
      simp only [eps, ht', ↓reduceIte, mul_zero, sub_zero, sub_self]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hGain : 0 < esrProfitObj alphaSC alphaSD piB pC' pD' -
      esrProfitObj alphaSC alphaSD piB pCStar pDStar := by
    rw [hDiff]
    exact mul_pos heps_pos (price_margin_pos_of_gt hEtaLt hPrice)
  linarith [hOpt.2 pC' pD' hfeas']

/-- **Non-strict price threshold existence of complementary optimal dispatch**: when
$0 < \eta_b < 1$ and $\pi_{b,t} \ge -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} +
\alpha^{sc}_{b,t})$ for all $t$, any optimal dispatch $(p^{c*}, p^{d*})$ admits an optimal
dispatch $(p^{c\prime}, p^{d\prime})$ with identical profit satisfying
$p^{c\prime}_t \cdot p^{d\prime}_t = 0$ for all $t$. -/
theorem exists_optimalESRProfitMax_compl_of_ge {P : ESRParams} (hP : P.WellPosed)
    (hEtaPos : 0 < P.roundTripEff) (hEtaLt : P.roundTripEff < 1) {T : ℕ}
    {alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ}
    (hOpt : IsOptimalESRProfitMax P alphaSC alphaSD piB pCStar pDStar)
    (hPrice : ∀ t : Fin T, piB t ≥
      -(1 / (1 - P.roundTripEff)) * (P.roundTripEff * alphaSD t + alphaSC t)) :
    ∃ pC' pD' : Fin T → ℝ,
      IsOptimalESRProfitMax P alphaSC alphaSD piB pC' pD' ∧
        esrProfitObj alphaSC alphaSD piB pC' pD' =
          esrProfitObj alphaSC alphaSD piB pCStar pDStar ∧
        ∀ t : Fin T, pC' t * pD' t = 0 := by
  let pC' := esrComplPC P pCStar pDStar
  let pD' := esrComplPD P pCStar pDStar
  have hfeas' : IsFeasibleESRProfitMax P pC' pD' :=
    isFeasibleESRProfitMax_esrCompl hP hEtaPos hOpt.1
  have hge : esrProfitObj alphaSC alphaSD piB pCStar pDStar ≤
      esrProfitObj alphaSC alphaSD piB pC' pD' := by
    have hsub := esrProfitObj_esrCompl_sub P alphaSC alphaSD piB pCStar pDStar
    have hnonneg : 0 ≤ ∑ t : Fin T, esrComplPerturb P pCStar pDStar t *
        (P.roundTripEff * alphaSD t + alphaSC t + (1 - P.roundTripEff) * piB t) := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      exact mul_nonneg (esrComplPerturb_nonneg hEtaPos hOpt.1 t)
        (price_margin_nonneg_of_ge hEtaLt (hPrice t))
    linarith
  have heq : esrProfitObj alphaSC alphaSD piB pC' pD' =
      esrProfitObj alphaSC alphaSD piB pCStar pDStar :=
    le_antisymm (hOpt.2 pC' pD' hfeas') hge
  refine ⟨pC', pD', ⟨hfeas', fun pC pD hf ↦ ?_⟩, heq,
    esrCompl_complementarity hEtaPos pCStar pDStar⟩
  rw [heq]
  exact hOpt.2 pC pD hf

/-- **Ideal ESR complementarity remark**: for an ideal storage unit ($\eta_b = 1$) with strictly
positive combined service bid $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, any optimal dispatch
satisfies $p^{c*}_t \cdot p^{d*}_t = 0$ for every price $\pi_{b,t} \in \mathbb{R}$. -/
theorem esrProfitMax_complementarity_ideal {P : ESRParams} (hP : P.WellPosed)
    (hEtaOne : P.roundTripEff = 1) {T : ℕ}
    {alphaSC alphaSD piB pCStar pDStar : Fin T → ℝ}
    (hOpt : IsOptimalESRProfitMax P alphaSC alphaSD piB pCStar pDStar) (t : Fin T)
    (hAlphaPos : 0 < alphaSC t + alphaSD t) :
    pCStar t * pDStar t = 0 := by
  classical
  have hEtaPos : 0 < P.roundTripEff := by linarith
  by_contra hne
  have hpC_pos : 0 < pCStar t :=
    lt_of_le_of_ne (hOpt.1.pC_nonneg t) fun h0 ↦ hne (by rw [← h0, zero_mul])
  have hpD_pos : 0 < pDStar t :=
    lt_of_le_of_ne (hOpt.1.pD_nonneg t) fun h0 ↦ hne (by rw [← h0, mul_zero])
  let eps : Fin T → ℝ := fun t' ↦ if t' = t then esrComplPerturb P pCStar pDStar t else 0
  let pC' : Fin T → ℝ := fun t' ↦ pCStar t' - eps t'
  let pD' : Fin T → ℝ := fun t' ↦ pDStar t' - P.roundTripEff * eps t'
  have heps_pos : 0 < eps t := by
    simp only [eps, ↓reduceIte, esrComplPerturb, hEtaOne, div_one]
    exact lt_min hpC_pos hpD_pos
  have hfeas' : IsFeasibleESRProfitMax P pC' pD' :=
    isFeasibleESRProfitMax_single_perturb hP hEtaPos hOpt.1 t
  have hDiff :
      esrProfitObj alphaSC alphaSD piB pC' pD' -
        esrProfitObj alphaSC alphaSD piB pCStar pDStar =
      eps t * (alphaSC t + alphaSD t) := by
    simp only [esrProfitObj_def, pC', pD', hEtaOne, one_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single t]
    · ring
    · intro t' _ ht'
      simp only [eps, ht', ↓reduceIte, sub_zero, sub_self]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hGain : 0 < esrProfitObj alphaSC alphaSD piB pC' pD' -
      esrProfitObj alphaSC alphaSD piB pCStar pDStar := by
    rw [hDiff]
    exact mul_pos heps_pos hAlphaPos
  linarith [hOpt.2 pC' pD' hfeas']

/-- **Sufficient complementarity condition for the base ESR market**: at any primal-dual
saddle point $(x^*, \pi^*)$ of the base ESR market, if ESR $b$ satisfies $0 < \eta_b < 1$ and the
locational marginal price at $(n(b), t)$ satisfies
$\pi^*_{n(b),t} > -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t})$, then
$p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0$. -/
theorem baseESR_complementarity_of_strict {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) (b : B) (t : Fin T)
    (hP : (M.esrParams b).WellPosed)
    (hEtaPos : 0 < (M.esrParams b).roundTripEff)
    (hEtaLt : (M.esrParams b).roundTripEff < 1)
    (hPrice : piStar (M.esrNode b) t >
      -(1 / (1 - (M.esrParams b).roundTripEff)) *
        ((M.esrParams b).roundTripEff * M.alphaSD b t + M.alphaSC b t)) :
    xStar.pC b t * xStar.pD b t = 0 :=
  esrProfitMax_complementarity_of_strict hP hEtaPos hEtaLt (h.isOptimalESRProfitMax b) t hPrice

/-- **Non-negative price complementarity corollary for the base ESR market**: when $0 < \eta_b < 1$,
service bids are non-negative with $\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t} > 0$, and the
locational price $\pi^*_{n(b),t} \ge 0$ is non-negative, optimal dispatch satisfies
$p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0$. -/
theorem baseESR_complementarity_of_nonneg_prices {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) (b : B) (t : Fin T)
    (hP : (M.esrParams b).WellPosed)
    (hEtaPos : 0 < (M.esrParams b).roundTripEff)
    (hEtaLt : (M.esrParams b).roundTripEff < 1)
    (hBidPos : 0 < (M.esrParams b).roundTripEff * M.alphaSD b t + M.alphaSC b t)
    (hPiNonneg : 0 ≤ piStar (M.esrNode b) t) :
    xStar.pC b t * xStar.pD b t = 0 := by
  have h1 : 0 < 1 - (M.esrParams b).roundTripEff := sub_pos.mpr hEtaLt
  have hNeg : -(1 / (1 - (M.esrParams b).roundTripEff)) *
      ((M.esrParams b).roundTripEff * M.alphaSD b t + M.alphaSC b t) < 0 := by
    have hpos : 0 < (1 / (1 - (M.esrParams b).roundTripEff)) *
        ((M.esrParams b).roundTripEff * M.alphaSD b t + M.alphaSC b t) :=
      mul_pos (one_div_pos.mpr h1) hBidPos
    linarith
  exact baseESR_complementarity_of_strict h b t hP hEtaPos hEtaLt (lt_of_lt_of_le hNeg hPiNonneg)

/-- **Ideal ESR complementarity corollary for the base ESR market**: for an ideal ESR
($\eta_b = 1$) with $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, any primal-dual saddle-point
allocation satisfies $p^{c*}_{b,t} \cdot p^{d*}_{b,t} = 0$ regardless of the sign of
$\pi^*_{n(b),t}$. -/
theorem baseESR_complementarity_ideal {N L S D B : Type*}
    [Fintype N] [Fintype L] [Fintype S] [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ}
    {M : ESRMarket N L S D B T} {xStar : ESRAllocation N L S D B T} {piStar : N → Fin T → ℝ}
    (h : IsLagrangianSaddleBaseESR M xStar piStar) (b : B) (t : Fin T)
    (hP : (M.esrParams b).WellPosed)
    (hEtaOne : (M.esrParams b).roundTripEff = 1)
    (hAlphaPos : 0 < M.alphaSC b t + M.alphaSD b t) :
    xStar.pC b t * xStar.pD b t = 0 :=
  esrProfitMax_complementarity_ideal hP hEtaOne (h.isOptimalESRProfitMax b) t hAlphaPos

end Papers.arxiv_2204_07281
