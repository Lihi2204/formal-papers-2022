module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ogun Yurdakul, Farhad Billimoria,
   "Risk-Averse Self-Scheduling of Storage in Decentralized Markets", arXiv:2212.00209,
   https://arxiv.org/abs/2212.00209. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00209.StorageModel
public import Papers.arxiv_2212_00209.ScenarioCVaR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Risk-Averse Self-Scheduling of Electricity Storage and Shrinking-Horizon Rolling Windows

Formalization under standard Lean axioms of the Risk-Averse Self-Scheduling (`RASS`)
mixed-integer linear programming formulation, its Rockafellar–Uryasev epigraph reduction to
charging-cost Conditional Value-at-Risk ($\mathrm{CVaR}$), global attainment on the compact
single-binary storage feasible set, deterministic reduction in the risk-neutral regime $\beta = 0$,
and coherent multi-window execution under a shrinking-horizon rolling-window procedure
(`arXiv:2212.00209`).

## Main declarations

- **Expected profit functional**: `expectedProfit`, `expectedProfit_def`, `expectedProfit_apply`,
  `expectedProfit_zero_zero`, `expectedProfit_eq_sum_expectedPrice`,
  `expectedProfit_eq_sub_chargingCost`, `expectedProfit_add`, `expectedProfit_smul`,
  `continuous_expectedProfit`, `expectedProfit_congr_expectedPrice`, `expectedProfit_const_price`,
  `expectedProfit_scenarioPrice_of_zero_mean`.
- **Full RASS decision vector, feasibility, and reduced objective**: `RASSSchedule`,
  `RASSSchedule.idle`, `RASSSchedule.ofStorage`, `IsRASSFeasible`, `isRASSFeasible_idle`,
  `isRASSFeasible_ofStorage`, `rassObj`, `reducedRASSObj`, `continuous_reducedRASSObj`,
  `convexOn_reducedRASSObj`, `IsRASSOptimal`, `IsReducedRASSOptimal`.
- **Exact Rockafellar–Uryasev epigraph reduction and idle baseline bounds**:
  `reducedRASSObj_le_rassObj`, `rassObj_ofStorage_eq_reducedRASSObj`,
  `isRASSOptimal_ofStorage_iff`, `IsRASSOptimal.reducedOptimal`,
  `IsRASSOptimal.rassObj_eq_reducedRASSObj`, `IsRASSOptimal.cvarLPObj_eq_scenarioCVaR`,
  `IsRASSOptimal.rassObj_nonpos`, `IsRASSOptimal.beta_mul_cvar_le_expectedProfit`,
  `IsRASSOptimal.expectedProfit_nonneg`.
- **Global MILP attainment and optimal value function**: `exists_isReducedRASSOptimal`,
  `exists_isRASSOptimal`, `rassOptVal`, `isLeast_rassFeasibleObj`,
  `IsRASSOptimal.rassObj_eq_rassOptVal`, `isRASSOptimal_iff_rassObj_eq_rassOptVal`,
  `rassOptVal_le_of_feasible`, `rassOptVal_nonpos`.
- **Risk-neutral $\beta = 0$ deterministic reduction**: `rassObj_zero_beta`,
  `reducedRASSObj_zero_beta`, `isRASSOptimal_zero_beta_iff_max_expectedProfit`,
  `isReducedRASSOptimal_zero_beta_iff_max_expectedProfit`,
  `isReducedRASSOptimal_zero_beta_congr_expectedPrice`,
  `isReducedRASSOptimal_zero_beta_scenarioPrice_iff`.
- **Shrinking-horizon rolling-window RASS**: `rollingWindowInitEnergy`, `IsRollingWindowRASS`,
  `rollingCharge`, `rollingDischarge`, `rollingMode`, `rollingEnergy`,
  `isStorageFeasible_rollingTrajectory_of_stepFeasible`, `isStorageFeasible_rollingTrajectory`,
  `exists_isRollingWindowRASS`, `suffixPrices`, `exists_isRollingWindowRASS_suffix`.

## Source correspondence

Corresponds to `ms.tex`:

- `\label{sec3}`, `\label{profit}` (`ms.tex:84–90`): full decision vector
  $\boldsymbol{x} = (p^c, p^d, u, E, \zeta, z)$ (`RASSSchedule`) and expected profit
  $\mathcal{P}(\boldsymbol{x})$ (`expectedProfit`).
- `RASS` (`ms.tex:91–96`): weighted risk-averse objective $-\mathcal{P}(\boldsymbol{x}) + \beta
  \mathcal{R}_\alpha(\boldsymbol{x})$ (`rassObj`, `reducedRASSObj`), joint storage and
  $\mathrm{CVaR}$ LP constraints (`IsRASSFeasible`), optimality (`IsRASSOptimal`,
  `IsReducedRASSOptimal`), global MILP attainment (`exists_isRASSOptimal`, `rassOptVal`), and
  risk-neutral profit maximization at $\beta = 0$ (`ms.tex:96, 101`).
- Rolling-window shrinking-horizon procedure (`ms.tex:97`): sequential state-of-charge handoff
  (`rollingWindowInitEnergy`), window-by-window optimality (`IsRollingWindowRASS`), binding
  implemented dispatch trajectory (`rollingCharge`, `rollingDischarge`, `rollingMode`,
  `rollingEnergy`), global physical feasibility (`isStorageFeasible_rollingTrajectory`), and
  recursive existence (`exists_isRollingWindowRASS`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00209

/-! ### 1. Expected profit functional -/

section ExpectedProfit

/-- Expected market profit $\sum_{\omega \in \Omega} \pi^\omega \sum_{k=1}^K \lambda_k^\omega
(p_k^d - p_k^c)$ over a finite scenario set `Ω` and horizon `Fin K`. -/
def expectedProfit {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (pC pD : Fin K → ℝ) : ℝ :=
  ∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * (pD k - pC k)

/-- Function-level definitional equality for `expectedProfit`. -/
lemma expectedProfit_def {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) :
    expectedProfit pi lam =
      fun pC pD ↦ ∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * (pD k - pC k) := by
  rfl

/-- Pointwise evaluation of `expectedProfit`. -/
@[simp, grind =]
lemma expectedProfit_apply {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (pC pD : Fin K → ℝ) :
    expectedProfit pi lam pC pD =
      ∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * (pD k - pC k) := by
  rfl

/-- Remaining idle (`pC = 0`, `pD = 0`) yields zero expected profit. -/
theorem expectedProfit_zero_zero {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) :
    expectedProfit pi lam 0 0 = 0 := by
  simp [expectedProfit_apply]

/-- Fubini identity expressing `expectedProfit` as the inner product of `expectedPrice pi lam`
with the net discharging vector `pD - pC`. -/
theorem expectedProfit_eq_sum_expectedPrice {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) :
    expectedProfit pi lam pC pD = ∑ k : Fin K, expectedPrice pi lam k * (pD k - pC k) := by
  rw [expectedProfit_apply, ← sum_mul_expectedPrice pi lam (fun k ↦ pD k - pC k)]

/-- Decomposition of `expectedProfit` into expected discharging revenue minus expected
`scenarioChargingCost`. -/
theorem expectedProfit_eq_sub_chargingCost {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) :
    expectedProfit pi lam pC pD =
      (∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * pD k) -
        ∑ ω : Ω, pi ω * scenarioChargingCost lam pC ω := by
  rw [expectedProfit_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [scenarioChargingCost_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (pi ω * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- Joint additivity of `expectedProfit` in the pair `(pC, pD)`. -/
theorem expectedProfit_add {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (pC₁ pC₂ pD₁ pD₂ : Fin K → ℝ) :
    expectedProfit pi lam (pC₁ + pC₂) (pD₁ + pD₂) =
      expectedProfit pi lam pC₁ pD₁ + expectedProfit pi lam pC₂ pD₂ := by
  simp only [expectedProfit_eq_sum_expectedPrice, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Joint scalar homogeneity of `expectedProfit` in the pair `(pC, pD)`. -/
theorem expectedProfit_smul {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (c : ℝ) (pC pD : Fin K → ℝ) :
    expectedProfit pi lam (c • pC) (c • pD) = c * expectedProfit pi lam pC pD := by
  simp only [expectedProfit_eq_sum_expectedPrice, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Joint continuity of `(pC, pD) ↦ expectedProfit pi lam pC pD` on the product space. -/
theorem continuous_expectedProfit {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) :
    Continuous (fun pq : (Fin K → ℝ) × (Fin K → ℝ) ↦ expectedProfit pi lam pq.1 pq.2) := by
  simp only [expectedProfit_eq_sum_expectedPrice]
  fun_prop

/-- Two scenario models with identical `expectedPrice` vectors induce the same `expectedProfit` on
every dispatch pair `(pC, pD)`. -/
theorem expectedProfit_congr_expectedPrice {K : ℕ} {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {pi₁ : Ω₁ → ℝ} {lam₁ : Ω₁ → Fin K → ℝ} {pi₂ : Ω₂ → ℝ} {lam₂ : Ω₂ → Fin K → ℝ}
    (hPrice : expectedPrice pi₁ lam₁ = expectedPrice pi₂ lam₂) (pC pD : Fin K → ℝ) :
    expectedProfit pi₁ lam₁ pC pD = expectedProfit pi₂ lam₂ pC pD := by
  rw [expectedProfit_eq_sum_expectedPrice, expectedProfit_eq_sum_expectedPrice, hPrice]

/-- Under probability weights, the expected profit for a deterministic price profile `lamBar`
equals the deterministic profit `∑ k, lamBar k * (pD k - pC k)`. -/
theorem expectedProfit_const_price {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (lamBar pC pD : Fin K → ℝ) :
    expectedProfit pi (fun _ ↦ lamBar) pC pD = ∑ k : Fin K, lamBar k * (pD k - pC k) := by
  simp only [expectedProfit_eq_sum_expectedPrice, expectedPrice_const hpi]

/-- Under probability weights and zero-mean forecast errors, `expectedProfit` for
`scenarioPrice lamBar eps` reduces to the deterministic pre-dispatch profit
`∑ k, lamBar k * (pD k - pC k)`. -/
theorem expectedProfit_scenarioPrice_of_zero_mean {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (hMean : ∀ k : Fin K, ∑ ω : Ω, pi ω * eps ω k = 0) (pC pD : Fin K → ℝ) :
    expectedProfit pi (scenarioPrice lamBar eps) pC pD =
      ∑ k : Fin K, lamBar k * (pD k - pC k) := by
  rw [expectedProfit_eq_sum_expectedPrice,
    expectedPrice_scenarioPrice_of_zero_mean hpi lamBar eps hMean]

end ExpectedProfit

/-! ### 2. Full RASS decision vector, feasibility, objective, and epigraph reduction -/

section RASSFormulation

/-- Full decision vector of the Risk-Averse Self-Scheduling (`RASS`) mixed-integer linear program
over horizon `Fin K` and scenario space `Ω`, bundling the physical storage trajectories
`(pC, pD, u, e)` with the Rockafellar–Uryasev auxiliary variables `(zeta, z)`. -/
@[ext]
structure RASSSchedule (K : ℕ) (Ω : Type*) where
  /-- Charging power schedule across `Fin K` (MW). -/
  pC : Fin K → ℝ
  /-- Discharging power schedule across `Fin K` (MW). -/
  pD : Fin K → ℝ
  /-- Single-binary operating-mode commitment schedule across `Fin K`. -/
  u : Fin K → ℝ
  /-- End-of-period stored energy trajectory across `Fin K` (MWh). -/
  e : Fin K → ℝ
  /-- Auxiliary Rockafellar–Uryasev Value-at-Risk threshold variable `ζ`. -/
  zeta : ℝ
  /-- Scenario auxiliary excess-charging-cost variables `z^ω`. -/
  z : Ω → ℝ

/-- Idle RASS decision vector holding zero charging/discharging power, mode `0`, constant stored
energy `S.eInit`, and zero auxiliary risk variables `(zeta, z) = (0, 0)`. -/
def RASSSchedule.idle (K : ℕ) (Ω : Type*) (S : StorageParams) : RASSSchedule K Ω :=
  ⟨0, 0, 0, fun _ ↦ S.eInit, 0, 0⟩

/-- Definitional expansion of `RASSSchedule.idle`. -/
lemma RASSSchedule.idle_def (K : ℕ) (Ω : Type*) (S : StorageParams) :
    RASSSchedule.idle K Ω S = ⟨0, 0, 0, fun _ ↦ S.eInit, 0, 0⟩ := by
  rfl

@[simp, grind =]
lemma RASSSchedule.idle_pC (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).pC = 0 := by rfl

@[simp, grind =]
lemma RASSSchedule.idle_pD (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).pD = 0 := by rfl

@[simp, grind =]
lemma RASSSchedule.idle_u (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).u = 0 := by rfl

@[simp, grind =]
lemma RASSSchedule.idle_e (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).e = fun _ ↦ S.eInit := by rfl

@[simp, grind =]
lemma RASSSchedule.idle_zeta (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).zeta = 0 := by rfl

@[simp, grind =]
lemma RASSSchedule.idle_z (K : ℕ) (Ω : Type*) (S : StorageParams) :
    (RASSSchedule.idle K Ω S).z = 0 := by rfl

/-- Canonical lift of a physical storage schedule `(pC, pD, u, e)` to a full `RASSSchedule`
attaining the Rockafellar–Uryasev charging-cost LP minimum via `zeta = scenarioVaR` and
`z = tightCVaRAux`. -/
noncomputable def RASSSchedule.ofStorage {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) : RASSSchedule K Ω :=
  let zetaStar := scenarioVaR α pi (scenarioChargingCost lam pC)
  ⟨pC, pD, u, e, zetaStar, tightCVaRAux lam pC zetaStar⟩

/-- Definitional expansion of `RASSSchedule.ofStorage`. -/
lemma RASSSchedule.ofStorage_def {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    RASSSchedule.ofStorage α pi lam pC pD u e =
      let zetaStar := scenarioVaR α pi (scenarioChargingCost lam pC)
      ⟨pC, pD, u, e, zetaStar, tightCVaRAux lam pC zetaStar⟩ := by
  rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_pC {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).pC = pC := by rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_pD {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).pD = pD := by rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_u {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).u = u := by rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_e {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).e = e := by rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_zeta {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).zeta =
      scenarioVaR α pi (scenarioChargingCost lam pC) := by rfl

@[simp, grind =]
lemma RASSSchedule.ofStorage_z {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    (RASSSchedule.ofStorage α pi lam pC pD u e).z =
      tightCVaRAux lam pC (scenarioVaR α pi (scenarioChargingCost lam pC)) := by rfl

/-- Joint feasibility predicate of the `RASS` problem, combining physical storage constraints
`IsStorageFeasible` with Rockafellar–Uryasev charging-cost LP constraints `IsCVaRLPFeasible`. -/
def IsRASSFeasible {K : ℕ} {Ω : Type*} (S : StorageParams) (lam : Ω → Fin K → ℝ)
    (x : RASSSchedule K Ω) : Prop :=
  IsStorageFeasible S x.pC x.pD x.u x.e ∧ IsCVaRLPFeasible lam x.pC x.zeta x.z

/-- Definitional equality for `IsRASSFeasible`. -/
lemma isRASSFeasible_def {K : ℕ} {Ω : Type*} (S : StorageParams) (lam : Ω → Fin K → ℝ)
    (x : RASSSchedule K Ω) :
    IsRASSFeasible S lam x =
      (IsStorageFeasible S x.pC x.pD x.u x.e ∧ IsCVaRLPFeasible lam x.pC x.zeta x.z) := by
  rfl

/-- Equivalence characterization of `IsRASSFeasible`. -/
@[simp, grind =]
lemma isRASSFeasible_iff {K : ℕ} {Ω : Type*} {S : StorageParams} {lam : Ω → Fin K → ℝ}
    {x : RASSSchedule K Ω} :
    IsRASSFeasible S lam x ↔
      IsStorageFeasible S x.pC x.pD x.u x.e ∧ IsCVaRLPFeasible lam x.pC x.zeta x.z := by
  rfl

/-- Physical storage feasibility projection from `IsRASSFeasible`. -/
theorem IsRASSFeasible.storageFeasible {K : ℕ} {Ω : Type*} {S : StorageParams}
    {lam : Ω → Fin K → ℝ} {x : RASSSchedule K Ω} (h : IsRASSFeasible S lam x) :
    IsStorageFeasible S x.pC x.pD x.u x.e :=
  h.1

/-- Rockafellar–Uryasev charging-cost LP feasibility projection from `IsRASSFeasible`. -/
theorem IsRASSFeasible.cvarLPFeasible {K : ℕ} {Ω : Type*} {S : StorageParams}
    {lam : Ω → Fin K → ℝ} {x : RASSSchedule K Ω} (h : IsRASSFeasible S lam x) :
    IsCVaRLPFeasible lam x.pC x.zeta x.z :=
  h.2

/-- Increasing maximum stored-energy capacity from `S.eMax` to `eM ≥ S.eMax` preserves
`IsRASSFeasible`. -/
theorem IsRASSFeasible.mono_eMax {K : ℕ} {Ω : Type*} {S : StorageParams} {lam : Ω → Fin K → ℝ}
    {x : RASSSchedule K Ω} (h : IsRASSFeasible S lam x) {eM : ℝ} (heM : S.eMax ≤ eM) :
    IsRASSFeasible (S.withMaxEnergy eM) lam x :=
  ⟨h.storageFeasible.mono_eMax heM, h.cvarLPFeasible⟩

/-- For any physically admissible storage resource, `RASSSchedule.idle` satisfies `IsRASSFeasible`.
-/
theorem isRASSFeasible_idle {K : ℕ} {Ω : Type*} {S : StorageParams} (hS : IsAdmissibleStorage S)
    (lam : Ω → Fin K → ℝ) :
    IsRASSFeasible S lam (RASSSchedule.idle K Ω S) := by
  rw [isRASSFeasible_iff]
  simp only [RASSSchedule.idle_pC, RASSSchedule.idle_pD, RASSSchedule.idle_u, RASSSchedule.idle_e,
    RASSSchedule.idle_zeta, RASSSchedule.idle_z]
  exact ⟨isStorageFeasible_idle hS, isCVaRLPFeasible_zero_zero lam⟩

/-- Lifting any physically feasible storage schedule via `RASSSchedule.ofStorage` produces a
feasible `RASS` decision vector. -/
theorem isRASSFeasible_ofStorage {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} (α : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) {pC pD u e : Fin K → ℝ}
    (hFeas : IsStorageFeasible S pC pD u e) :
    IsRASSFeasible S lam (RASSSchedule.ofStorage α pi lam pC pD u e) := by
  rw [isRASSFeasible_iff]
  simp only [RASSSchedule.ofStorage_pC, RASSSchedule.ofStorage_pD, RASSSchedule.ofStorage_u,
    RASSSchedule.ofStorage_e, RASSSchedule.ofStorage_zeta, RASSSchedule.ofStorage_z]
  exact ⟨hFeas, isCVaRLPFeasible_tightCVaRAux lam pC _⟩

/-- Exact characterization of `IsRASSFeasible` on `RASSSchedule.ofStorage`. -/
theorem isRASSFeasible_ofStorage_iff {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} (α : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) {pC pD u e : Fin K → ℝ} :
    IsRASSFeasible S lam (RASSSchedule.ofStorage α pi lam pC pD u e) ↔
      IsStorageFeasible S pC pD u e :=
  ⟨fun h ↦ by simpa using h.storageFeasible, isRASSFeasible_ofStorage α pi lam⟩

/-- Full `RASS` minimization objective $-\mathcal{P}(\boldsymbol{x}) + \beta
\mathcal{R}_\alpha(\boldsymbol{x})$ combining negated expected profit with risk-weighted
Rockafellar–Uryasev LP charging risk. -/
noncomputable def rassObj {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (x : RASSSchedule K Ω) : ℝ :=
  -expectedProfit pi lam x.pC x.pD + β * cvarLPObj α pi x.zeta x.z

/-- Function-level definitional equality for `rassObj`. -/
lemma rassObj_def {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) :
    rassObj α β pi lam =
      fun x ↦ -expectedProfit pi lam x.pC x.pD + β * cvarLPObj α pi x.zeta x.z := by
  rfl

/-- Pointwise evaluation of `rassObj`. -/
@[simp, grind =]
lemma rassObj_apply {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (x : RASSSchedule K Ω) :
    rassObj α β pi lam x =
      -expectedProfit pi lam x.pC x.pD + β * cvarLPObj α pi x.zeta x.z := by
  rfl

/-- On the idle schedule `RASSSchedule.idle`, `rassObj` evaluates to `0`. -/
theorem rassObj_idle {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (S : StorageParams) :
    rassObj α β pi lam (RASSSchedule.idle K Ω S) = 0 := by
  simp [rassObj_apply]

/-- Reduced `RASS` objective $-\mathcal{P}(p^c, p^d) + \beta \phi_\alpha(\text{cost}(p^c))$ on
dispatch pairs `(pC, pD)` after minimizing out the auxiliary Rockafellar–Uryasev variables
`(zeta, z)`. -/
noncomputable def reducedRASSObj {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) : ℝ :=
  -expectedProfit pi lam pC pD + β * scenarioCVaR α pi (scenarioChargingCost lam pC)

/-- Function-level definitional equality for `reducedRASSObj`. -/
lemma reducedRASSObj_def {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) :
    reducedRASSObj α β pi lam =
      fun pC pD ↦
        -expectedProfit pi lam pC pD + β * scenarioCVaR α pi (scenarioChargingCost lam pC) := by
  rfl

/-- Pointwise evaluation of `reducedRASSObj`. -/
@[simp, grind =]
lemma reducedRASSObj_apply {K : ℕ} {Ω : Type*} [Fintype Ω] (α β : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) :
    reducedRASSObj α β pi lam pC pD =
      -expectedProfit pi lam pC pD + β * scenarioCVaR α pi (scenarioChargingCost lam pC) := by
  rfl

/-- Under probability weights `pi` and confidence level `α ∈ (0, 1)`, `reducedRASSObj` vanishes on
`(0, 0)`. -/
theorem reducedRASSObj_zero_zero {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} (β : ℝ) {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    reducedRASSObj α β pi lam 0 0 = 0 := by
  rw [reducedRASSObj_apply, expectedProfit_zero_zero, scenarioChargingCost_zero,
    scenarioCVaR_zero hpi hα]
  ring

/-- Joint continuity of `(pC, pD) ↦ reducedRASSObj α β pi lam pC pD` for probability weights `pi`
and `α ∈ (0, 1)`. -/
theorem continuous_reducedRASSObj {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} (β : ℝ) {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    Continuous (fun pq : (Fin K → ℝ) × (Fin K → ℝ) ↦ reducedRASSObj α β pi lam pq.1 pq.2) := by
  simp only [reducedRASSObj_apply]
  exact (continuous_expectedProfit pi lam).neg.add
    (continuous_const.mul ((continuous_scenarioCVaR_chargingCost hpi hα lam).comp continuous_fst))

/-- Joint convexity of `(pC, pD) ↦ reducedRASSObj α β pi lam pC pD` on `Set.univ` for probability
weights `pi`, confidence level `α ∈ (0, 1)`, and nonnegative risk-aversion weight `0 ≤ β`. -/
theorem convexOn_reducedRASSObj {K : ℕ} {Ω : Type*} [Fintype Ω] {α β : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (lam : Ω → Fin K → ℝ) :
    ConvexOn ℝ Set.univ
      (fun pq : (Fin K → ℝ) × (Fin K → ℝ) ↦ reducedRASSObj α β pi lam pq.1 pq.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [reducedRASSObj_apply, smul_eq_mul]
  change -expectedProfit pi lam (a • x.1 + b • y.1) (a • x.2 + b • y.2) +
      β * scenarioCVaR α pi (scenarioChargingCost lam (a • x.1 + b • y.1)) ≤
    a * (-expectedProfit pi lam x.1 x.2 + β * scenarioCVaR α pi (scenarioChargingCost lam x.1)) +
      b * (-expectedProfit pi lam y.1 y.2 + β * scenarioCVaR α pi (scenarioChargingCost lam y.1))
  have hP : expectedProfit pi lam (a • x.1 + b • y.1) (a • x.2 + b • y.2) =
      a * expectedProfit pi lam x.1 x.2 + b * expectedProfit pi lam y.1 y.2 := by
    rw [expectedProfit_add, expectedProfit_smul, expectedProfit_smul]
  have hC : scenarioCVaR α pi (scenarioChargingCost lam (a • x.1 + b • y.1)) ≤
      a * scenarioCVaR α pi (scenarioChargingCost lam x.1) +
        b * scenarioCVaR α pi (scenarioChargingCost lam y.1) := by
    simpa only [smul_eq_mul] using
      (convexOn_scenarioCVaR_chargingCost hpi hα lam).2 trivial trivial ha hb hab
  linarith [mul_le_mul_of_nonneg_left hC hβ]

/-- Global optimality predicate for the full `RASS` problem over `RASSSchedule K Ω`. -/
def IsRASSOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) (xStar : RASSSchedule K Ω) : Prop :=
  IsRASSFeasible S lam xStar ∧
    ∀ x : RASSSchedule K Ω, IsRASSFeasible S lam x →
      rassObj α β pi lam xStar ≤ rassObj α β pi lam x

/-- Definitional equality for `IsRASSOptimal`. -/
lemma isRASSOptimal_def {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) (xStar : RASSSchedule K Ω) :
    IsRASSOptimal S α β pi lam xStar =
      (IsRASSFeasible S lam xStar ∧
        ∀ x : RASSSchedule K Ω, IsRASSFeasible S lam x →
          rassObj α β pi lam xStar ≤ rassObj α β pi lam x) := by
  rfl

/-- Equivalence characterization of `IsRASSOptimal`. -/
@[simp, grind =]
lemma isRASSOptimal_iff {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω} :
    IsRASSOptimal S α β pi lam xStar ↔
      IsRASSFeasible S lam xStar ∧
        ∀ x : RASSSchedule K Ω, IsRASSFeasible S lam x →
          rassObj α β pi lam xStar ≤ rassObj α β pi lam x := by
  rfl

/-- Feasibility projection from `IsRASSOptimal`. -/
theorem IsRASSOptimal.feasible {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (h : IsRASSOptimal S α β pi lam xStar) :
    IsRASSFeasible S lam xStar :=
  h.1

/-- Physical storage feasibility projection from `IsRASSOptimal`. -/
theorem IsRASSOptimal.storageFeasible {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (h : IsRASSOptimal S α β pi lam xStar) :
    IsStorageFeasible S xStar.pC xStar.pD xStar.u xStar.e :=
  h.feasible.storageFeasible

/-- Rockafellar–Uryasev LP feasibility projection from `IsRASSOptimal`. -/
theorem IsRASSOptimal.cvarLPFeasible {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (h : IsRASSOptimal S α β pi lam xStar) :
    IsCVaRLPFeasible lam xStar.pC xStar.zeta xStar.z :=
  h.feasible.cvarLPFeasible

/-- Objective minimality comparison from `IsRASSOptimal`. -/
theorem IsRASSOptimal.le {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar x : RASSSchedule K Ω}
    (h : IsRASSOptimal S α β pi lam xStar) (hx : IsRASSFeasible S lam x) :
    rassObj α β pi lam xStar ≤ rassObj α β pi lam x :=
  h.2 x hx

/-- Global optimality predicate for the reduced `RASS` problem over physical storage schedules
`(pC, pD, u, e)` with objective `reducedRASSObj`. -/
def IsReducedRASSOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) : Prop :=
  IsStorageFeasible S pC pD u e ∧
    ∀ pC' pD' u' e' : Fin K → ℝ, IsStorageFeasible S pC' pD' u' e' →
      reducedRASSObj α β pi lam pC pD ≤ reducedRASSObj α β pi lam pC' pD'

/-- Definitional equality for `IsReducedRASSOptimal`. -/
lemma isReducedRASSOptimal_def {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    IsReducedRASSOptimal S α β pi lam pC pD u e =
      (IsStorageFeasible S pC pD u e ∧
        ∀ pC' pD' u' e' : Fin K → ℝ, IsStorageFeasible S pC' pD' u' e' →
          reducedRASSObj α β pi lam pC pD ≤ reducedRASSObj α β pi lam pC' pD') := by
  rfl

/-- Equivalence characterization of `IsReducedRASSOptimal`. -/
@[simp, grind =]
lemma isReducedRASSOptimal_iff {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {pC pD u e : Fin K → ℝ} :
    IsReducedRASSOptimal S α β pi lam pC pD u e ↔
      IsStorageFeasible S pC pD u e ∧
        ∀ pC' pD' u' e' : Fin K → ℝ, IsStorageFeasible S pC' pD' u' e' →
          reducedRASSObj α β pi lam pC pD ≤ reducedRASSObj α β pi lam pC' pD' := by
  rfl

/-- Storage-feasibility projection from `IsReducedRASSOptimal`. -/
theorem IsReducedRASSOptimal.storageFeasible {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {pC pD u e : Fin K → ℝ}
    (h : IsReducedRASSOptimal S α β pi lam pC pD u e) :
    IsStorageFeasible S pC pD u e :=
  h.1

/-- Reduced-objective minimality comparison from `IsReducedRASSOptimal`. -/
theorem IsReducedRASSOptimal.le {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {pC pD u e : Fin K → ℝ}
    (h : IsReducedRASSOptimal S α β pi lam pC pD u e)
    {pC' pD' u' e' : Fin K → ℝ} (hFeas : IsStorageFeasible S pC' pD' u' e') :
    reducedRASSObj α β pi lam pC pD ≤ reducedRASSObj α β pi lam pC' pD' :=
  h.2 pC' pD' u' e' hFeas

/-- **Epigraph lower bound**: for `0 ≤ β`, `reducedRASSObj` bounds `rassObj` from below on every
`RASS`-feasible schedule. -/
theorem reducedRASSObj_le_rassObj {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {x : RASSSchedule K Ω}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hx : IsRASSFeasible S lam x) :
    reducedRASSObj α β pi lam x.pC x.pD ≤ rassObj α β pi lam x := by
  rw [reducedRASSObj_apply, rassObj_apply]
  linarith [mul_le_mul_of_nonneg_left (scenarioCVaR_le_cvarLPObj hpi hα hx.cvarLPFeasible) hβ]

/-- **Exact epigraph attainment**: evaluating `rassObj` on `RASSSchedule.ofStorage` recovers
`reducedRASSObj` exactly. -/
theorem rassObj_ofStorage_eq_reducedRASSObj {K : ℕ} {Ω : Type*} [Fintype Ω] {α β : ℝ}
    {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (lam : Ω → Fin K → ℝ) (pC pD u e : Fin K → ℝ) :
    rassObj α β pi lam (RASSSchedule.ofStorage α pi lam pC pD u e) =
      reducedRASSObj α β pi lam pC pD := by
  simp only [rassObj_apply, reducedRASSObj_apply, RASSSchedule.ofStorage_pC,
    RASSSchedule.ofStorage_pD, RASSSchedule.ofStorage_zeta, RASSSchedule.ofStorage_z,
    cvarLPObj_scenarioVaR_tightCVaRAux hpi hα lam pC]

/-- **Epigraph optimality equivalence**: for `0 ≤ β`, `RASSSchedule.ofStorage α pi lam pC pD u e`
is `RASS`-optimal if and only if `(pC, pD, u, e)` is optimal for the reduced `RASS` problem. -/
theorem isRASSOptimal_ofStorage_iff {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {pC pD u e : Fin K → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) :
    IsRASSOptimal S α β pi lam (RASSSchedule.ofStorage α pi lam pC pD u e) ↔
      IsReducedRASSOptimal S α β pi lam pC pD u e := by
  constructor
  · intro hOpt
    refine ⟨by simpa using hOpt.storageFeasible, fun pC' pD' u' e' hFeas' ↦ ?_⟩
    rw [← rassObj_ofStorage_eq_reducedRASSObj hpi hα lam pC pD u e,
      ← rassObj_ofStorage_eq_reducedRASSObj hpi hα lam pC' pD' u' e']
    exact hOpt.le (isRASSFeasible_ofStorage α pi lam hFeas')
  · intro hRed
    refine ⟨isRASSFeasible_ofStorage α pi lam hRed.storageFeasible, fun x hx ↦ ?_⟩
    rw [rassObj_ofStorage_eq_reducedRASSObj hpi hα]
    exact (hRed.le hx.storageFeasible).trans (reducedRASSObj_le_rassObj hpi hα hβ hx)

/-- At any `RASS`-optimal schedule `xStar` with `0 ≤ β`, the full objective `rassObj` coincides
with `reducedRASSObj` evaluated on `(xStar.pC, xStar.pD)`. -/
theorem IsRASSOptimal.rassObj_eq_reducedRASSObj {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {xStar : RASSSchedule K Ω} (hOpt : IsRASSOptimal S α β pi lam xStar)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) :
    rassObj α β pi lam xStar = reducedRASSObj α β pi lam xStar.pC xStar.pD := by
  refine le_antisymm ?_ (reducedRASSObj_le_rassObj hpi hα hβ hOpt.feasible)
  rw [← rassObj_ofStorage_eq_reducedRASSObj hpi hα lam xStar.pC xStar.pD xStar.u xStar.e]
  exact hOpt.le (isRASSFeasible_ofStorage α pi lam hOpt.storageFeasible)

/-- Projecting any `RASS`-optimal schedule `xStar` (`0 ≤ β`) to its physical storage components
`(xStar.pC, xStar.pD, xStar.u, xStar.e)` yields a minimizer of the reduced `RASS` problem. -/
theorem IsRASSOptimal.reducedOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (hOpt : IsRASSOptimal S α β pi lam xStar)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) :
    IsReducedRASSOptimal S α β pi lam xStar.pC xStar.pD xStar.u xStar.e := by
  refine ⟨hOpt.storageFeasible, fun pC' pD' u' e' hFeas' ↦ ?_⟩
  rw [← hOpt.rassObj_eq_reducedRASSObj hpi hα hβ,
    ← rassObj_ofStorage_eq_reducedRASSObj hpi hα lam pC' pD' u' e']
  exact hOpt.le (isRASSFeasible_ofStorage α pi lam hFeas')

/-- When the risk-aversion weight is strictly positive (`0 < β`), any `RASS`-optimal schedule
`xStar` must achieve the exact charging-cost `scenarioCVaR` in its Rockafellar–Uryasev LP term. -/
theorem IsRASSOptimal.cvarLPObj_eq_scenarioCVaR {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {xStar : RASSSchedule K Ω} (hOpt : IsRASSOptimal S α β pi lam xStar)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 < β) :
    cvarLPObj α pi xStar.zeta xStar.z = scenarioCVaR α pi (scenarioChargingCost lam xStar.pC) := by
  have hEq := hOpt.rassObj_eq_reducedRASSObj hpi hα hβ.le
  rw [rassObj_apply, reducedRASSObj_apply] at hEq
  exact mul_left_cancel₀ hβ.ne' (add_left_cancel hEq)

/-- **Idle baseline upper bound**: for admissible storage parameters `S`, any `RASS`-optimal
schedule achieves nonpositive objective value `rassObj ≤ 0`. -/
theorem IsRASSOptimal.rassObj_nonpos {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (hS : IsAdmissibleStorage S) (hOpt : IsRASSOptimal S α β pi lam xStar) :
    rassObj α β pi lam xStar ≤ 0 :=
  (hOpt.le (isRASSFeasible_idle hS lam)).trans_eq (rassObj_idle α β pi lam S)

/-- **Risk-adjusted profit dominance over idle**: for admissible storage parameters `S`, any
`RASS`-optimal schedule satisfies `β * cvarLPObj ≤ expectedProfit`. -/
theorem IsRASSOptimal.beta_mul_cvar_le_expectedProfit {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {xStar : RASSSchedule K Ω} (hS : IsAdmissibleStorage S)
    (hOpt : IsRASSOptimal S α β pi lam xStar) :
    β * cvarLPObj α pi xStar.zeta xStar.z ≤ expectedProfit pi lam xStar.pC xStar.pD := by
  have h0 := hOpt.rassObj_nonpos hS
  rw [rassObj_apply] at h0
  linarith

/-- **Nonnegativity of optimal expected profit under nonnegative prices**: when scenario prices are
nonnegative (`0 ≤ lam`) and `0 ≤ β`, any `RASS`-optimal schedule for an admissible storage resource
achieves nonnegative expected profit `0 ≤ expectedProfit`. -/
theorem IsRASSOptimal.expectedProfit_nonneg {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hOpt : IsRASSOptimal S α β pi lam xStar) :
    0 ≤ expectedProfit pi lam xStar.pC xStar.pD := by
  have hCVaRNonneg : 0 ≤ scenarioCVaR α pi (scenarioChargingCost lam xStar.pC) :=
    scenarioCVaR_chargingCost_nonneg hpi hα hlam hOpt.storageFeasible.pCharge_nonneg
  have hLPNonneg : 0 ≤ cvarLPObj α pi xStar.zeta xStar.z :=
    hCVaRNonneg.trans (scenarioCVaR_le_cvarLPObj hpi hα hOpt.cvarLPFeasible)
  exact (mul_nonneg hβ hLPNonneg).trans (hOpt.beta_mul_cvar_le_expectedProfit hS)

end RASSFormulation

/-! ### 3. Global MILP attainment and optimal value function -/

section GlobalAttainment

private lemma isCompact_proj_pair {K : ℕ} {R : Type*} [TopologicalSpace R]
    {s : Set ((Fin K → R) × (Fin K → R) × (Fin K → R) × (Fin K → R))}
    (hs : IsCompact s) :
    IsCompact ((fun y ↦ (y.1, y.2.1)) '' s) :=
  hs.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- **Existence of a global reduced-RASS optimizer**: on the nonempty compact single-binary storage
feasible set of any admissible storage resource `S`, the continuous objective `reducedRASSObj`
attains its global minimum. -/
theorem exists_isReducedRASSOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} (hS : IsAdmissibleStorage S)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    ∃ pC pD u e : Fin K → ℝ, IsReducedRASSOptimal S α β pi lam pC pD u e := by
  let feasSet : Set ((Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) :=
    {y | IsStorageFeasible S y.1 y.2.1 y.2.2.1 y.2.2.2}
  let proj : ((Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)) →
      (Fin K → ℝ) × (Fin K → ℝ) := fun y ↦ (y.1, y.2.1)
  have hCompPair : IsCompact (proj '' feasSet) :=
    isCompact_proj_pair (isCompact_storageFeasibleSet hS)
  have hNonempty : (proj '' feasSet).Nonempty :=
    ⟨(0, 0), ⟨(0, 0, 0, fun _ ↦ S.eInit), isStorageFeasible_idle hS, rfl⟩⟩
  obtain ⟨_, ⟨⟨pC, pD, u, e⟩, hMem, rfl⟩, hMin⟩ :=
    hCompPair.exists_isMinOn hNonempty (continuous_reducedRASSObj β hpi hα lam).continuousOn
  rw [isMinOn_iff] at hMin
  exact ⟨pC, pD, u, e, hMem,
    fun pC' pD' u' e' hFeas' ↦ hMin (pC', pD') ⟨(pC', pD', u', e'), hFeas', rfl⟩⟩

/-- **Global MILP attainment for `RASS`**: for any admissible storage resource `S`, probability
weights `pi`, confidence level `α ∈ (0, 1)`, risk-aversion weight `0 ≤ β`, and scenario prices
`lam`, there exists a globally optimal schedule `xStar : RASSSchedule K Ω`. -/
theorem exists_isRASSOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} (hS : IsAdmissibleStorage S)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (lam : Ω → Fin K → ℝ) :
    ∃ xStar : RASSSchedule K Ω, IsRASSOptimal S α β pi lam xStar := by
  obtain ⟨pC, pD, u, e, hRed⟩ := exists_isReducedRASSOptimal (β := β) hS hpi hα lam
  exact ⟨RASSSchedule.ofStorage α pi lam pC pD u e,
    (isRASSOptimal_ofStorage_iff hpi hα hβ).mpr hRed⟩

/-- Optimal value function of the `RASS` problem, defined as the infimum of `rassObj` over all
`RASS`-feasible schedules. -/
noncomputable def rassOptVal {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) : ℝ :=
  sInf (rassObj α β pi lam '' {x : RASSSchedule K Ω | IsRASSFeasible S lam x})

/-- Definitional expansion of `rassOptVal`. -/
lemma rassOptVal_def {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) :
    rassOptVal S α β pi lam =
      sInf (rassObj α β pi lam '' {x : RASSSchedule K Ω | IsRASSFeasible S lam x}) := by
  rfl

/-- Every `RASS`-optimal schedule `xStar` achieves objective value `rassOptVal`. -/
theorem IsRASSOptimal.rassObj_eq_rassOptVal {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {xStar : RASSSchedule K Ω}
    (hOpt : IsRASSOptimal S α β pi lam xStar) :
    rassObj α β pi lam xStar = rassOptVal S α β pi lam := by
  have hLeast : IsLeast (rassObj α β pi lam '' {x : RASSSchedule K Ω | IsRASSFeasible S lam x})
      (rassObj α β pi lam xStar) := by
    refine ⟨⟨xStar, hOpt.feasible, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hOpt.le hx
  rw [rassOptVal_def, hLeast.csInf_eq]

/-- `rassOptVal` is the attained least element of the set of feasible `RASS` objective values. -/
theorem isLeast_rassFeasibleObj {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} (hS : IsAdmissibleStorage S)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (lam : Ω → Fin K → ℝ) :
    IsLeast (rassObj α β pi lam '' {x : RASSSchedule K Ω | IsRASSFeasible S lam x})
      (rassOptVal S α β pi lam) := by
  obtain ⟨xStar, hOpt⟩ := exists_isRASSOptimal hS hpi hα hβ lam
  rw [← hOpt.rassObj_eq_rassOptVal]
  refine ⟨⟨xStar, hOpt.feasible, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hOpt.le hx

/-- Lower bound `rassOptVal ≤ rassObj x` for every feasible `RASS` schedule `x`. -/
theorem rassOptVal_le_of_feasible {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {x : RASSSchedule K Ω}
    (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ : 0 ≤ β) (hx : IsRASSFeasible S lam x) :
    rassOptVal S α β pi lam ≤ rassObj α β pi lam x :=
  (isLeast_rassFeasibleObj hS hpi hα hβ lam).2 ⟨x, hx, rfl⟩

/-- Characterization of `IsRASSOptimal` via attainment of `rassOptVal`. -/
theorem isRASSOptimal_iff_rassObj_eq_rassOptVal {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {xStar : RASSSchedule K Ω} (hS : IsAdmissibleStorage S)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) :
    IsRASSOptimal S α β pi lam xStar ↔
      IsRASSFeasible S lam xStar ∧ rassObj α β pi lam xStar = rassOptVal S α β pi lam := by
  constructor
  · exact fun hOpt ↦ ⟨hOpt.feasible, hOpt.rassObj_eq_rassOptVal⟩
  · rintro ⟨hFeas, hEq⟩
    exact ⟨hFeas, fun x hx ↦ hEq.trans_le (rassOptVal_le_of_feasible hS hpi hα hβ hx)⟩

/-- Nonpositivity `rassOptVal ≤ 0` of the optimal `RASS` value for admissible storage parameters.
-/
theorem rassOptVal_nonpos {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {pi : Ω → ℝ} (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi)
    (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) (lam : Ω → Fin K → ℝ) :
    rassOptVal S α β pi lam ≤ 0 :=
  (rassOptVal_le_of_feasible hS hpi hα hβ (isRASSFeasible_idle hS lam)).trans_eq
    (rassObj_idle α β pi lam S)

/-- Lower bound `rassOptVal ≤ reducedRASSObj pC pD` for every physically feasible storage schedule
`(pC, pD, u, e)`. -/
theorem rassOptVal_le_reducedRASSObj_of_storageFeasible {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {pC pD u e : Fin K → ℝ} (hS : IsAdmissibleStorage S)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hFeas : IsStorageFeasible S pC pD u e) :
    rassOptVal S α β pi lam ≤ reducedRASSObj α β pi lam pC pD :=
  (rassOptVal_le_of_feasible hS hpi hα hβ (isRASSFeasible_ofStorage α pi lam hFeas)).trans_eq
    (rassObj_ofStorage_eq_reducedRASSObj hpi hα lam pC pD u e)

/-- Every reduced-`RASS` optimal schedule `(pC, pD, u, e)` achieves `reducedRASSObj = rassOptVal`.
-/
theorem IsReducedRASSOptimal.reducedRASSObj_eq_rassOptVal {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {pC pD u e : Fin K → ℝ} (hRed : IsReducedRASSOptimal S α β pi lam pC pD u e)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) :
    reducedRASSObj α β pi lam pC pD = rassOptVal S α β pi lam :=
  (rassObj_ofStorage_eq_reducedRASSObj hpi hα lam pC pD u e).symm.trans
    ((isRASSOptimal_ofStorage_iff hpi hα hβ).mpr hRed).rassObj_eq_rassOptVal

end GlobalAttainment

/-! ### 4. Risk-neutral `β = 0` deterministic reduction -/

section RiskNeutralReduction

/-- At `β = 0`, `rassObj` reduces to negated `expectedProfit`. -/
theorem rassObj_zero_beta {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (x : RASSSchedule K Ω) :
    rassObj α 0 pi lam x = -expectedProfit pi lam x.pC x.pD := by
  simp [rassObj_apply]

/-- At `β = 0`, `reducedRASSObj` reduces to negated `expectedProfit`. -/
theorem reducedRASSObj_zero_beta {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) :
    reducedRASSObj α 0 pi lam pC pD = -expectedProfit pi lam pC pD := by
  simp [reducedRASSObj_apply]

/-- **Risk-neutral RASS characterization**: at `β = 0`, `xStar` is `RASS`-optimal if and only if
`xStar` is `RASS`-feasible and maximizes `expectedProfit` over all physically feasible storage
schedules `(pC, pD, u, e)`. -/
theorem isRASSOptimal_zero_beta_iff_max_expectedProfit {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {xStar : RASSSchedule K Ω} :
    IsRASSOptimal S α 0 pi lam xStar ↔
      IsRASSFeasible S lam xStar ∧
        ∀ pC pD u e : Fin K → ℝ, IsStorageFeasible S pC pD u e →
          expectedProfit pi lam pC pD ≤ expectedProfit pi lam xStar.pC xStar.pD := by
  rw [isRASSOptimal_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hLe pC pD u e hFeas
    have hCmp := hLe (RASSSchedule.ofStorage α pi lam pC pD u e)
      (isRASSFeasible_ofStorage α pi lam hFeas)
    simp only [rassObj_zero_beta, RASSSchedule.ofStorage_pC, RASSSchedule.ofStorage_pD,
      neg_le_neg_iff] at hCmp
    exact hCmp
  · intro hMax x hx
    simp only [rassObj_zero_beta, neg_le_neg_iff]
    exact hMax x.pC x.pD x.u x.e hx.storageFeasible

/-- At `β = 0`, `(pC, pD, u, e)` is reduced-`RASS` optimal if and only if it is storage-feasible
and maximizes `expectedProfit`. -/
theorem isReducedRASSOptimal_zero_beta_iff_max_expectedProfit {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {pC pD u e : Fin K → ℝ} :
    IsReducedRASSOptimal S α 0 pi lam pC pD u e ↔
      IsStorageFeasible S pC pD u e ∧
        ∀ pC' pD' u' e' : Fin K → ℝ, IsStorageFeasible S pC' pD' u' e' →
          expectedProfit pi lam pC' pD' ≤ expectedProfit pi lam pC pD := by
  simp only [isReducedRASSOptimal_iff, reducedRASSObj_zero_beta, neg_le_neg_iff]

/-- **Mean-price invariance at `β = 0`**: two scenario price models sharing the same `expectedPrice`
vector have identical risk-neutral reduced-`RASS` optimal schedules. -/
theorem isReducedRASSOptimal_zero_beta_congr_expectedPrice {K : ℕ} {Ω₁ Ω₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] {S : StorageParams} {α : ℝ}
    {pi₁ : Ω₁ → ℝ} {lam₁ : Ω₁ → Fin K → ℝ} {pi₂ : Ω₂ → ℝ} {lam₂ : Ω₂ → Fin K → ℝ}
    (hPrice : expectedPrice pi₁ lam₁ = expectedPrice pi₂ lam₂) {pC pD u e : Fin K → ℝ} :
    IsReducedRASSOptimal S α 0 pi₁ lam₁ pC pD u e ↔
      IsReducedRASSOptimal S α 0 pi₂ lam₂ pC pD u e := by
  simp only [isReducedRASSOptimal_zero_beta_iff_max_expectedProfit,
    expectedProfit_congr_expectedPrice hPrice]

/-- **Unbiased pre-dispatch certainty equivalence at `β = 0`**: under probability weights `pi` and
zero-mean forecast errors `eps`, risk-neutral `RASS` under `scenarioPrice lamBar eps` has the exact
same optimal schedules as deterministic self-scheduling against the pre-dispatch price profile
`lamBar`. -/
theorem isReducedRASSOptimal_zero_beta_scenarioPrice_iff {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α : ℝ} {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi)
    (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (hMean : ∀ k : Fin K, ∑ ω : Ω, pi ω * eps ω k = 0) {pC pD u e : Fin K → ℝ} :
    IsReducedRASSOptimal S α 0 pi (scenarioPrice lamBar eps) pC pD u e ↔
      IsReducedRASSOptimal S α 0 pi (fun _ ↦ lamBar) pC pD u e := by
  refine isReducedRASSOptimal_zero_beta_congr_expectedPrice ?_
  rw [expectedPrice_scenarioPrice_of_zero_mean hpi lamBar eps hMean]
  exact (funext (expectedPrice_const hpi lamBar)).symm

end RiskNeutralReduction

/-! ### 5. Shrinking-horizon rolling-window RASS -/

section RollingWindow

/-- Initial stored energy handed off to rolling window `t : Fin K` of a shrinking-horizon family
`w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω`: equal to `S.eInit` at `(t : ℕ) = 0`, and equal
to the binding first-period end-of-interval stored energy `(w (t - 1)).e 0` of the preceding
window for `0 < (t : ℕ)`. -/
def rollingWindowInitEnergy {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) : ℝ :=
  if ht : (t : ℕ) = 0 then S.eInit else
    (w ⟨(t : ℕ) - 1, by have := ht; omega⟩).e ⟨0, by omega⟩

/-- Definitional expansion of `rollingWindowInitEnergy`. -/
lemma rollingWindowInitEnergy_def {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) :
    rollingWindowInitEnergy S w t =
      if ht : (t : ℕ) = 0 then S.eInit else
        (w ⟨(t : ℕ) - 1, by have := ht; omega⟩).e ⟨0, by omega⟩ := by
  rfl

/-- At any period `t` with `(t : ℕ) = 0`, `rollingWindowInitEnergy` equals `S.eInit`. -/
theorem rollingWindowInitEnergy_of_val_eq_zero {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) {t : Fin K} (ht : (t : ℕ) = 0) :
    rollingWindowInitEnergy S w t = S.eInit := by
  rw [rollingWindowInitEnergy_def, dite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- At the initial window `0 : Fin (K + 1)`, `rollingWindowInitEnergy` equals `S.eInit`. -/
@[simp, grind =]
theorem rollingWindowInitEnergy_zero {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin (K + 1)) → RASSSchedule (K + 1 - (t : ℕ)) Ω) :
    rollingWindowInitEnergy S w 0 = S.eInit :=
  rollingWindowInitEnergy_of_val_eq_zero S w rfl

/-- At any period `t` with `0 < (t : ℕ)`, `rollingWindowInitEnergy` equals the binding stored
energy `(w ⟨t - 1, _⟩).e ⟨0, _⟩` from the preceding window. -/
theorem rollingWindowInitEnergy_of_pos {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) {t : Fin K} (ht : 0 < (t : ℕ)) :
    rollingWindowInitEnergy S w t = (w ⟨(t : ℕ) - 1, by omega⟩).e ⟨0, by omega⟩ := by
  rw [rollingWindowInitEnergy_def]
  split_ifs with h0
  · omega
  · rfl

/-- At window `j.succ : Fin (K + 1)`, `rollingWindowInitEnergy` hands off `(w j.castSucc).e 0`. -/
@[simp, grind =]
theorem rollingWindowInitEnergy_succ {K : ℕ} {Ω : Type*} (S : StorageParams)
    (w : (t : Fin (K + 1)) → RASSSchedule (K + 1 - (t : ℕ)) Ω) (j : Fin K) :
    rollingWindowInitEnergy S w j.succ = (w j.castSucc).e ⟨0, by omega⟩ :=
  rollingWindowInitEnergy_of_pos S w (Nat.succ_pos j)

/-- Shrinking-horizon rolling-window `RASS` optimality predicate: at every step `t : Fin K`,
`w t` solves the `(K - t)`-period `RASS` problem starting from initial stored energy
`rollingWindowInitEnergy S w t` under window scenario weights `piW t` and window prices `lamW t`.
-/
def IsRollingWindowRASS {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (piW : Fin K → Ω → ℝ) (lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) : Prop :=
  ∀ t : Fin K,
    IsRASSOptimal (S.withInit (rollingWindowInitEnergy S w t)) α β (piW t) (lamW t) (w t)

/-- Definitional equality for `IsRollingWindowRASS`. -/
lemma isRollingWindowRASS_def {K : ℕ} {Ω : Type*} [Fintype Ω] (S : StorageParams) (α β : ℝ)
    (piW : Fin K → Ω → ℝ) (lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ)
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) :
    IsRollingWindowRASS S α β piW lamW w =
      (∀ t : Fin K,
        IsRASSOptimal (S.withInit (rollingWindowInitEnergy S w t)) α β (piW t) (lamW t) (w t)) := by
  rfl

/-- Equivalence characterization of `IsRollingWindowRASS`. -/
@[simp, grind =]
lemma isRollingWindowRASS_iff {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams} {α β : ℝ}
    {piW : Fin K → Ω → ℝ} {lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ}
    {w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω} :
    IsRollingWindowRASS S α β piW lamW w ↔
      ∀ t : Fin K,
        IsRASSOptimal (S.withInit (rollingWindowInitEnergy S w t)) α β (piW t) (lamW t) (w t) := by
  rfl

/-- Window-`t` optimality projection from `IsRollingWindowRASS`. -/
theorem IsRollingWindowRASS.stepOptimal {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {piW : Fin K → Ω → ℝ} {lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ}
    {w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω}
    (hw : IsRollingWindowRASS S α β piW lamW w) (t : Fin K) :
    IsRASSOptimal (S.withInit (rollingWindowInitEnergy S w t)) α β (piW t) (lamW t) (w t) :=
  hw t

/-- Implemented full-horizon charging schedule extracted from the binding first period of each
rolling window `w t`. -/
def rollingCharge {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) : ℝ :=
  (w t).pC ⟨0, by omega⟩

/-- Function-level definitional equality for `rollingCharge`. -/
lemma rollingCharge_def {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) :
    rollingCharge w = fun t ↦ (w t).pC ⟨0, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `rollingCharge`. -/
@[simp, grind =]
lemma rollingCharge_apply {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) :
    rollingCharge w t = (w t).pC ⟨0, by omega⟩ := by
  rfl

/-- Implemented full-horizon discharging schedule extracted from the binding first period of each
rolling window `w t`. -/
def rollingDischarge {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) : ℝ :=
  (w t).pD ⟨0, by omega⟩

/-- Function-level definitional equality for `rollingDischarge`. -/
lemma rollingDischarge_def {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) :
    rollingDischarge w = fun t ↦ (w t).pD ⟨0, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `rollingDischarge`. -/
@[simp, grind =]
lemma rollingDischarge_apply {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) :
    rollingDischarge w t = (w t).pD ⟨0, by omega⟩ := by
  rfl

/-- Implemented full-horizon binary mode commitment extracted from the binding first period of each
rolling window `w t`. -/
def rollingMode {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) : ℝ :=
  (w t).u ⟨0, by omega⟩

/-- Function-level definitional equality for `rollingMode`. -/
lemma rollingMode_def {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) :
    rollingMode w = fun t ↦ (w t).u ⟨0, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `rollingMode`. -/
@[simp, grind =]
lemma rollingMode_apply {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) :
    rollingMode w t = (w t).u ⟨0, by omega⟩ := by
  rfl

/-- Implemented full-horizon end-of-period stored energy trajectory extracted from the binding
first period of each rolling window `w t`. -/
def rollingEnergy {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) : ℝ :=
  (w t).e ⟨0, by omega⟩

/-- Function-level definitional equality for `rollingEnergy`. -/
lemma rollingEnergy_def {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) :
    rollingEnergy w = fun t ↦ (w t).e ⟨0, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `rollingEnergy`. -/
@[simp, grind =]
lemma rollingEnergy_apply {K : ℕ} {Ω : Type*}
    (w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω) (t : Fin K) :
    rollingEnergy w t = (w t).e ⟨0, by omega⟩ := by
  rfl

/-- **Global feasibility of rolling-window dispatch**: whenever every rolling window `w t` is
physically storage-feasible from initial state-of-charge `rollingWindowInitEnergy S w t`, the
implemented binding full-horizon trajectory `(rollingCharge w, rollingDischarge w, rollingMode w,
rollingEnergy w)` satisfies `IsStorageFeasible S` across the entire horizon `Fin K`. -/
theorem isStorageFeasible_rollingTrajectory_of_stepFeasible {K : ℕ} {Ω : Type*}
    {S : StorageParams} {w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω}
    (hw : ∀ t : Fin K,
      IsStorageFeasible (S.withInit (rollingWindowInitEnergy S w t))
        (w t).pC (w t).pD (w t).u (w t).e) :
    IsStorageFeasible S (rollingCharge w) (rollingDischarge w)
      (rollingMode w) (rollingEnergy w) := by
  rw [isStorageFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isPowerLimitFeasible_iff]
    intro t
    refine ⟨?_, ?_⟩
    · simpa only [rollingDischarge_apply, rollingMode_apply,
        StorageParams.withInit_pDischargeMax] using
        (hw t).powerLimit.discharge_sub_nonpos ⟨0, by omega⟩
    · simpa only [rollingCharge_apply, rollingMode_apply,
        StorageParams.withInit_pChargeMax] using
        (hw t).powerLimit.charge_sub_nonpos ⟨0, by omega⟩
  · rw [isBinaryPowerNonneg_iff, PaperLib.UnitCommitment.isBinaryVec_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [rollingMode_apply]
      exact (PaperLib.UnitCommitment.isBinaryVec_iff _).mp (hw t).binaryVec ⟨0, by omega⟩
    · rw [rollingCharge_apply]
      exact (hw t).pCharge_nonneg ⟨0, by omega⟩
    · rw [rollingDischarge_apply]
      exact (hw t).pDischarge_nonneg ⟨0, by omega⟩
  · rw [isInitialEnergyBalance_iff]
    intro t ht
    have hBal := (hw t).initialBalance.eq_at_zero ⟨0, by omega⟩ rfl
    simpa only [rollingEnergy_apply, rollingDischarge_apply, rollingCharge_apply,
      StorageParams.withInit_eInit, StorageParams.withInit_eta, StorageParams.withInit_kappa,
      rollingWindowInitEnergy_of_val_eq_zero S w ht] using hBal
  · rw [isStepEnergyBalance_iff]
    intro t ht
    have hBal := (hw t).initialBalance.eq_at_zero ⟨0, by omega⟩ rfl
    simpa only [rollingEnergy_apply, rollingDischarge_apply, rollingCharge_apply,
      StorageParams.withInit_eInit, StorageParams.withInit_eta, StorageParams.withInit_kappa,
      rollingWindowInitEnergy_of_pos S w ht] using hBal
  · rw [isEnergyBounded_iff]
    intro t
    refine ⟨?_, ?_⟩
    · simpa only [rollingEnergy_apply, StorageParams.withInit_eMin] using
        (hw t).eMin_le ⟨0, by omega⟩
    · simpa only [rollingEnergy_apply, StorageParams.withInit_eMax] using
        (hw t).le_eMax ⟨0, by omega⟩

/-- **Global feasibility of rolling-window RASS**: every rolling-window `RASS` solution family `w`
induces a physically feasible full-horizon storage trajectory. -/
theorem isStorageFeasible_rollingTrajectory {K : ℕ} {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α β : ℝ} {piW : Fin K → Ω → ℝ}
    {lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ}
    {w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω}
    (hw : IsRollingWindowRASS S α β piW lamW w) :
    IsStorageFeasible S (rollingCharge w) (rollingDischarge w)
      (rollingMode w) (rollingEnergy w) :=
  isStorageFeasible_rollingTrajectory_of_stepFeasible fun t ↦ (hw.stepOptimal t).storageFeasible

/-- Reindexing of `RASSSchedule` along a horizon-length equality `M = N`. -/
private def castRASSSchedule {M N : ℕ} {Ω : Type*} (h : M = N) (x : RASSSchedule M Ω) :
    RASSSchedule N Ω where
  pC i := x.pC (Fin.cast h.symm i)
  pD i := x.pD (Fin.cast h.symm i)
  u i := x.u (Fin.cast h.symm i)
  e i := x.e (Fin.cast h.symm i)
  zeta := x.zeta
  z := x.z

private lemma castRASSSchedule_e_zero {M N : ℕ} {Ω : Type*} (h : M = N) (hM : 0 < M)
    (x : RASSSchedule M Ω) :
    (castRASSSchedule h x).e ⟨0, h ▸ hM⟩ = x.e ⟨0, hM⟩ := by
  subst h
  rfl

private lemma isRASSOptimal_castRASSSchedule {M N : ℕ} {Ω : Type*} [Fintype Ω]
    (h : M = N) {S : StorageParams} {α β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin N → ℝ}
    {x : RASSSchedule M Ω}
    (hOpt : IsRASSOptimal S α β pi (fun ω i ↦ lam ω (Fin.cast h i)) x) :
    IsRASSOptimal S α β pi lam (castRASSSchedule h x) := by
  subst h
  exact hOpt

/-- **Coherent recursive existence of shrinking-horizon rolling-window `RASS` schedules**: for any
horizon length `K`, admissible storage parameters `S`, confidence level `α ∈ (0, 1)`, risk-aversion
weight `0 ≤ β`, window probability weights `piW`, and shrinking-horizon scenario prices `lamW`,
there exists a coherent family `w` solving every rolling-window `RASS` problem sequentially. -/
theorem exists_isRollingWindowRASS {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {piW : Fin K → Ω → ℝ}
    (hS : IsAdmissibleStorage S) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hpi : ∀ t : Fin K, Optimization.IsProbWeights (piW t))
    (lamW : (t : Fin K) → Ω → Fin (K - (t : ℕ)) → ℝ) :
    ∃ w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω,
      IsRollingWindowRASS S α β piW lamW w := by
  induction K generalizing S with
  | zero =>
    exact ⟨fun t ↦ Fin.elim0 t, isRollingWindowRASS_iff.mpr fun t ↦ Fin.elim0 t⟩
  | succ K ih =>
    obtain ⟨w₀, hw₀⟩ := exists_isRASSOptimal hS (hpi 0) hα hβ (lamW 0)
    let idx0 : Fin (K + 1 - ((0 : Fin (K + 1)) : ℕ)) := ⟨0, by simp⟩
    have hS' : IsAdmissibleStorage (S.withInit (w₀.e idx0)) :=
      hS.withInit (hw₀.storageFeasible.eMin_le idx0) (hw₀.storageFeasible.le_eMax idx0)
    let hSub : ∀ j : Fin K, K - (j : ℕ) = K + 1 - (j.succ : ℕ) :=
      fun j ↦ (Nat.succ_sub_succ K j).symm
    let lamW' : (j : Fin K) → Ω → Fin (K - (j : ℕ)) → ℝ :=
      fun j ω i ↦ lamW j.succ ω (Fin.cast (hSub j) i)
    obtain ⟨w', hw'⟩ := ih hS' (fun j ↦ hpi j.succ) lamW'
    let w : (t : Fin (K + 1)) → RASSSchedule (K + 1 - (t : ℕ)) Ω :=
      Fin.cases w₀ (fun j ↦ castRASSSchedule (hSub j) (w' j))
    refine ⟨w, isRollingWindowRASS_iff.mpr ?_⟩
    intro t
    refine Fin.cases ?_ ?_ t
    · simp only [w, rollingWindowInitEnergy_zero, StorageParams.withInit_self, Fin.cases_zero]
      exact hw₀
    · intro j
      have hInitEq :
          rollingWindowInitEnergy S w j.succ =
            rollingWindowInitEnergy (S.withInit (w₀.e idx0)) w' j := by
        rw [rollingWindowInitEnergy_succ, ← rollingEnergy_apply w j.castSucc]
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjPos
        · have hjCast : j.castSucc = (0 : Fin (K + 1)) :=
            Fin.ext (by simp [Fin.val_castSucc, hj0])
          rw [hjCast, rollingEnergy_apply, rollingWindowInitEnergy_of_val_eq_zero _ _ hj0]
          simp [w, idx0]
        · let jPrev : Fin K := ⟨(j : ℕ) - 1, by omega⟩
          have hjCast : j.castSucc = jPrev.succ := by
            ext
            simp [Fin.val_castSucc, jPrev]
            omega
          rw [hjCast, rollingEnergy_apply, rollingWindowInitEnergy_of_pos _ _ hjPos]
          simp only [w, Fin.cases_succ]
          exact castRASSSchedule_e_zero (hSub jPrev) (by omega) (w' jPrev)
      rw [hInitEq, ← StorageParams.withInit_withInit S (w₀.e idx0)]
      simp only [w, Fin.cases_succ]
      exact isRASSOptimal_castRASSSchedule (hSub j) (hw'.stepOptimal j)

/-- Remaining-horizon suffix slice `lam ω (t + j)` of a full-horizon scenario price profile
`lam : Ω → Fin K → ℝ` starting from period `t : Fin K`. -/
def suffixPrices {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (t : Fin K) (ω : Ω)
    (j : Fin (K - (t : ℕ))) : ℝ :=
  lam ω ⟨(t : ℕ) + (j : ℕ), by omega⟩

/-- Function-level definitional equality for `suffixPrices`. -/
lemma suffixPrices_def {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    suffixPrices lam =
      fun (t : Fin K) (ω : Ω) (j : Fin (K - (t : ℕ))) ↦
        lam ω ⟨(t : ℕ) + (j : ℕ), by omega⟩ := by
  rfl

/-- Pointwise evaluation of `suffixPrices`. -/
@[simp, grind =]
lemma suffixPrices_apply {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (t : Fin K) (ω : Ω)
    (j : Fin (K - (t : ℕ))) :
    suffixPrices lam t ω j = lam ω ⟨(t : ℕ) + (j : ℕ), by omega⟩ := by
  rfl

/-- At the initial window `0 : Fin (K + 1)`, `suffixPrices lam 0` evaluates `lam ω` at `j`. -/
theorem suffixPrices_zero {K : ℕ} {Ω : Type*} (lam : Ω → Fin (K + 1) → ℝ) (ω : Ω)
    (j : Fin (K + 1 - ((0 : Fin (K + 1)) : ℕ))) :
    suffixPrices lam 0 ω j = lam ω ⟨(j : ℕ), by omega⟩ := by
  rw [suffixPrices_apply]
  congr 1
  ext
  simp

/-- Specialization of `exists_isRollingWindowRASS` to suffix slices `suffixPrices lam` of a
full-horizon scenario price profile, producing both rolling-window optimality and global storage
feasibility of the implemented trajectory. -/
theorem exists_isRollingWindowRASS_suffix {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β : ℝ} {piW : Fin K → Ω → ℝ}
    (hS : IsAdmissibleStorage S) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hpi : ∀ t : Fin K, Optimization.IsProbWeights (piW t)) (lam : Ω → Fin K → ℝ) :
    ∃ w : (t : Fin K) → RASSSchedule (K - (t : ℕ)) Ω,
      IsRollingWindowRASS S α β piW (suffixPrices lam) w ∧
        IsStorageFeasible S (rollingCharge w) (rollingDischarge w)
          (rollingMode w) (rollingEnergy w) := by
  obtain ⟨w, hw⟩ := exists_isRollingWindowRASS hS hα hβ hpi (suffixPrices lam)
  exact ⟨w, hw, isStorageFeasible_rollingTrajectory hw⟩

end RollingWindow

end Papers.arxiv_2212_00209
