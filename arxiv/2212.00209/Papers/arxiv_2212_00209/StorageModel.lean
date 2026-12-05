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

public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.Compact

/-!
# Price-Taking Electricity Storage Model in Decentralized Real-Time Markets

Formalization under standard Lean axioms of the physical storage dynamics, single-binary power
complementarity formulation, pre-dispatch and scenario price structure, and case-study battery
parametrizations for a price-taking electricity storage resource operating in a decentralized
real-time market (`arXiv:2212.00209`).

## Main declarations

- **Scenario and expected prices**: `scenarioPrice`, `scenarioPrice_def`, `scenarioPrice_apply`,
  `expectedPrice`, `expectedPrice_def`, `expectedPrice_apply`, `expectedPrice_add`,
  `expectedPrice_sub`, `expectedPrice_const_mul`, `expectedPrice_const`, `expectedPrice_nonneg`,
  `expectedPrice_mono`, `expectedPrice_eq_scenarioExpectation`, `sum_mul_expectedPrice`,
  `expectedPrice_scenarioPrice`, `expectedPrice_scenarioPrice_of_zero_mean`.
- **Storage parameters and case-study instances**: `StorageParams`, `StorageParams.withInit`,
  `StorageParams.withMaxEnergy`, `IsAdmissibleStorage`, `isAdmissibleStorage_def`,
  `isAdmissibleStorage_iff`, `victorianBigBattery`, `isAdmissibleStorage_victorianBigBattery`,
  `escriBattery`, `isAdmissibleStorage_escriBattery`.
- **Single-binary power constraints and Chen--Baldick complementarity**: `IsPowerLimitFeasible`,
  `IsBinaryPowerNonneg`, `IsLiteralEqTwoFeasible`, `pCharge_le_pChargeMax`,
  `pDischarge_le_pDischargeMax`, `mutually_exclusive_of_single_binary`,
  `mul_eq_zero_of_single_binary`, `exists_binary_mode_iff_complementarity`.
- **Intertemporal state-of-charge dynamics and trajectory characterization**: `stepEnergyDelta`,
  `IsInitialEnergyBalance`, `IsStepEnergyBalance`, `IsEnergyBounded`, `IsStorageFeasible`,
  `energyTrajectory`, `isInitialEnergyBalance_energyTrajectory`,
  `isStepEnergyBalance_energyTrajectory`, `energyBalance_iff_eq_energyTrajectory`,
  `continuous_energyTrajectory`, `IsStorageFeasible.tail_withInit`.
- **Energy conservation, capacity bottleneck, and compactness**:
  `exists_literalEqTwo_not_mutually_exclusive_victorianBigBattery`,
  `sum_pDischarge_le_of_isStorageFeasible`, `sum_pDischarge_le_eta_sq_mul_sum_pCharge`,
  `pCharge_le_capacity_swing`, `pDischarge_le_capacity_swing`,
  `pCharge_lt_pChargeMax_of_capacity_bottleneck`,
  `pDischarge_lt_pDischargeMax_of_capacity_bottleneck`, `escriBattery_pCharge_lt_max`,
  `escriBattery_pDischarge_lt_max`, `isStorageFeasible_idle`, `isClosed_storageFeasibleSet`,
  `isCompact_storageFeasibleSet`.

## Source correspondence

Corresponds to `ms.tex`:

- `\label{sec2}` (`ms.tex:50–70`): market horizon `K`, period duration `κ`, pre-dispatch prices
  and scenario forecast errors (`scenarioPrice`, `expectedPrice`), single-binary storage power
  limits `\label{plim}` (`IsPowerLimitFeasible`) and binary nonnegativity `\label{bin}`
  (`IsBinaryPowerNonneg`), intertemporal state-of-charge balance `\label{intertempgen}`
  (`IsStepEnergyBalance`) and `\label{intertempini}` (`IsInitialEnergyBalance`), and stored-energy
  bounds `\label{enl}` (`IsEnergyBounded`, `IsStorageFeasible`).
- `\label{sec4a}` (`ms.tex:99–101`): Victorian Big Battery parameters (`victorianBigBattery`).
- `\label{sec4b}` (`ms.tex:99, 130, 149`): ESCRI South Australia battery parameters (`escriBattery`)
  and the power-duration capacity bottleneck (`pCharge_lt_pChargeMax_of_capacity_bottleneck`,
  `escriBattery_pCharge_lt_max`, `escriBattery_pDischarge_lt_max`).

## Formalization Notes

In `ms.tex` line 58, the nonnegativity condition is
printed with a typographical repetition `p^c_k, p^c_k \ge 0` instead of `p^c_k, p^d_k \ge 0`.
Without `p^d_k \ge 0`, setting `u_k = 0` leaves `p^d_k` unbounded below while charging via the
state-of-charge balance; `exists_literalEqTwo_not_mutually_exclusive_victorianBigBattery` exhibits
an explicit 48-period schedule on `victorianBigBattery 0` satisfying the literal printed constraint
(`IsLiteralEqTwoFeasible`) together with `\label{plim}`--`\label{enl}` for which `p^c_0 > 0`,
`p^d_0 < 0`, and `p^c_0 p^d_0 \ne 0`. The intended formulation `p^c_k, p^d_k \ge 0` is formalized
as `IsBinaryPowerNonneg` and proved equivalent to complementarity in
`exists_binary_mode_iff_complementarity`.
-/

public section

namespace Papers.arxiv_2212_00209

/-! ### 1. Scenario and pre-dispatch prices -/

/-- Scenario energy price `λ^ω_k = λ̄_k + ε^ω_k` in scenario `ω` and period `k`, decomposing the
real-time market price into the published pre-dispatch price `lamBar k` and the scenario forecast
error `eps ω k`. -/
def scenarioPrice {K : ℕ} {Ω : Type*} (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (ω : Ω) (k : Fin K) : ℝ :=
  lamBar k + eps ω k

lemma scenarioPrice_def {K : ℕ} {Ω : Type*} (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ) :
    scenarioPrice lamBar eps = fun ω k ↦ lamBar k + eps ω k := by rfl

@[simp, grind =]
lemma scenarioPrice_apply {K : ℕ} {Ω : Type*} (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (ω : Ω) (k : Fin K) :
    scenarioPrice lamBar eps ω k = lamBar k + eps ω k := by rfl

/-- When the forecast error is identically zero, every scenario price equals the pre-dispatch
price. -/
lemma scenarioPrice_zero_error {K : ℕ} {Ω : Type*} (lamBar : Fin K → ℝ) (ω : Ω) (k : Fin K) :
    scenarioPrice lamBar (0 : Ω → Fin K → ℝ) ω k = lamBar k := by
  simp [scenarioPrice_apply]

/-- Probability-weighted expected energy price `∑ ω, π^ω * λ^ω_k` in period `k` across a finite
scenario set `Ω`. -/
def expectedPrice {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (k : Fin K) : ℝ :=
  ∑ ω : Ω, pi ω * lam ω k

lemma expectedPrice_def {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) :
    expectedPrice pi lam = fun k ↦ ∑ ω : Ω, pi ω * lam ω k := by rfl

@[simp, grind =]
lemma expectedPrice_apply {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ)
    (k : Fin K) :
    expectedPrice pi lam k = ∑ ω : Ω, pi ω * lam ω k := by rfl

/-- The expected price of the zero price profile is zero. -/
lemma expectedPrice_zero {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (k : Fin K) :
    expectedPrice pi (0 : Ω → Fin K → ℝ) k = 0 := by
  simp [expectedPrice_apply]

/-- Additivity of `expectedPrice` in the scenario price profile. -/
theorem expectedPrice_add {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam₁ lam₂ : Ω → Fin K → ℝ) (k : Fin K) :
    expectedPrice pi (fun ω j ↦ lam₁ ω j + lam₂ ω j) k =
      expectedPrice pi lam₁ k + expectedPrice pi lam₂ k := by
  simp [expectedPrice_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction of scenario price profiles under `expectedPrice`. -/
theorem expectedPrice_sub {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam₁ lam₂ : Ω → Fin K → ℝ) (k : Fin K) :
    expectedPrice pi (fun ω j ↦ lam₁ ω j - lam₂ ω j) k =
      expectedPrice pi lam₁ k - expectedPrice pi lam₂ k := by
  simp [expectedPrice_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `expectedPrice` in the scenario price profile. -/
theorem expectedPrice_const_mul {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (c : ℝ)
    (lam : Ω → Fin K → ℝ) (k : Fin K) :
    expectedPrice pi (fun ω j ↦ c * lam ω j) k = c * expectedPrice pi lam k := by
  simp only [expectedPrice_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring

/-- Under probability weights `Optimization.IsProbWeights pi`, the expected price of a
deterministic profile `lamBar` equals `lamBar`. -/
theorem expectedPrice_const {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (lamBar : Fin K → ℝ) (k : Fin K) :
    expectedPrice pi (fun _ ↦ lamBar) k = lamBar k := by
  simp only [expectedPrice_apply, ← Finset.sum_mul, hpi.sum_eq_one, one_mul]

/-- Nonnegativity of `expectedPrice` under nonnegative scenario weights and nonnegative prices. -/
theorem expectedPrice_nonneg {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    {lam : Ω → Fin K → ℝ} {k : Fin K}
    (hpi : ∀ ω : Ω, 0 ≤ pi ω) (hlam : ∀ ω : Ω, 0 ≤ lam ω k) :
    0 ≤ expectedPrice pi lam k := by
  rw [expectedPrice_apply]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hpi ω) (hlam ω)

/-- Monotonicity of `expectedPrice` under nonnegative scenario weights. -/
theorem expectedPrice_mono {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    {lam₁ lam₂ : Ω → Fin K → ℝ} {k : Fin K}
    (hpi : ∀ ω : Ω, 0 ≤ pi ω) (hlam : ∀ ω : Ω, lam₁ ω k ≤ lam₂ ω k) :
    expectedPrice pi lam₁ k ≤ expectedPrice pi lam₂ k := by
  rw [expectedPrice_apply, expectedPrice_apply]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hlam ω) (hpi ω)

/-- Bridge identifying `expectedPrice` with `Optimization.scenarioExpectation` on the vector space
`Fin K → ℝ`. -/
theorem expectedPrice_eq_scenarioExpectation {K : ℕ} {Ω : Type*} [Fintype Ω]
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) :
    expectedPrice pi lam = Optimization.scenarioExpectation pi lam := by
  ext k
  simp [expectedPrice_apply, Optimization.scenarioExpectation_apply]

/-- Fubini identity exchanging scenario expectation and horizon summation for any deterministic
dispatch vector `v : Fin K → ℝ`. -/
theorem sum_mul_expectedPrice {K : ℕ} {Ω : Type*} [Fintype Ω]
    (pi : Ω → ℝ) (lam : Ω → Fin K → ℝ) (v : Fin K → ℝ) :
    ∑ k : Fin K, expectedPrice pi lam k * v k =
      ∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * v k := by
  calc
    ∑ k : Fin K, expectedPrice pi lam k * v k
        = ∑ k : Fin K, ∑ ω : Ω, pi ω * (lam ω k * v k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [expectedPrice_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          ring
    _ = ∑ ω : Ω, ∑ k : Fin K, pi ω * (lam ω k * v k) := Finset.sum_comm
    _ = ∑ ω : Ω, pi ω * ∑ k : Fin K, lam ω k * v k := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.mul_sum]

/-- Under probability weights, the expected scenario price equals the pre-dispatch price plus the
expected forecast error. -/
theorem expectedPrice_scenarioPrice {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (k : Fin K) :
    expectedPrice pi (scenarioPrice lamBar eps) k = lamBar k + ∑ ω : Ω, pi ω * eps ω k := by
  simp only [expectedPrice_apply, scenarioPrice_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hpi.sum_eq_one, one_mul]

/-- Under probability weights and zero-mean forecast errors, the expected scenario price vector
coincides with the pre-dispatch price vector `lamBar`. -/
theorem expectedPrice_scenarioPrice_of_zero_mean {K : ℕ} {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (lamBar : Fin K → ℝ) (eps : Ω → Fin K → ℝ)
    (hMean : ∀ k : Fin K, ∑ ω : Ω, pi ω * eps ω k = 0) :
    expectedPrice pi (scenarioPrice lamBar eps) = lamBar := by
  ext k
  rw [expectedPrice_scenarioPrice hpi lamBar eps k, hMean k, add_zero]

/-! ### 2. Storage parameters and Case Study I/II instances -/

/-- Technical and operational parameters of a price-taking electricity storage resource:
maximum charging power `pChargeMax`, maximum discharging power `pDischargeMax`, symmetric
charging/discharging efficiency `eta`, time-step duration `kappa` (in minutes), initial stored
energy `eInit`, minimum stored energy `eMin`, and maximum energy storage capacity `eMax`. -/
@[ext]
structure StorageParams where
  /-- Maximum charging power limit (MW). -/
  pChargeMax : ℝ
  /-- Maximum discharging power limit (MW). -/
  pDischargeMax : ℝ
  /-- Symmetric charging and discharging efficiency. -/
  eta : ℝ
  /-- Duration of each market clearing period in minutes. -/
  kappa : ℝ
  /-- Initial stored energy level (MWh) at the beginning of the horizon. -/
  eInit : ℝ
  /-- Minimum stored energy bound (MWh). -/
  eMin : ℝ
  /-- Maximum stored energy capacity (MWh). -/
  eMax : ℝ

/-- Copy of storage parameters `S` with initial stored energy updated to `e0`, modeling the
rolling-window state-of-charge handoff between consecutive scheduling horizons. -/
def StorageParams.withInit (S : StorageParams) (e0 : ℝ) : StorageParams :=
  { S with eInit := e0 }

lemma StorageParams.withInit_def (S : StorageParams) (e0 : ℝ) :
    S.withInit e0 = { S with eInit := e0 } := by rfl

@[simp, grind =]
lemma StorageParams.withInit_pChargeMax (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).pChargeMax = S.pChargeMax := by rfl

@[simp, grind =]
lemma StorageParams.withInit_pDischargeMax (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).pDischargeMax = S.pDischargeMax := by rfl

@[simp, grind =]
lemma StorageParams.withInit_eta (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).eta = S.eta := by rfl

@[simp, grind =]
lemma StorageParams.withInit_kappa (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).kappa = S.kappa := by rfl

@[simp, grind =]
lemma StorageParams.withInit_eInit (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).eInit = e0 := by rfl

@[simp, grind =]
lemma StorageParams.withInit_eMin (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).eMin = S.eMin := by rfl

@[simp, grind =]
lemma StorageParams.withInit_eMax (S : StorageParams) (e0 : ℝ) :
    (S.withInit e0).eMax = S.eMax := by rfl

@[simp, grind =]
lemma StorageParams.withInit_withInit (S : StorageParams) (e0 e1 : ℝ) :
    (S.withInit e0).withInit e1 = S.withInit e1 := by rfl

@[simp, grind =]
lemma StorageParams.withInit_self (S : StorageParams) :
    S.withInit S.eInit = S := by rfl

/-- Copy of storage parameters `S` with maximum energy capacity updated to `eM`, modeling storage
duration and capacity sensitivity experiments. -/
def StorageParams.withMaxEnergy (S : StorageParams) (eM : ℝ) : StorageParams :=
  { S with eMax := eM }

lemma StorageParams.withMaxEnergy_def (S : StorageParams) (eM : ℝ) :
    S.withMaxEnergy eM = { S with eMax := eM } := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_pChargeMax (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).pChargeMax = S.pChargeMax := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_pDischargeMax (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).pDischargeMax = S.pDischargeMax := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_eta (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).eta = S.eta := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_kappa (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).kappa = S.kappa := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_eInit (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).eInit = S.eInit := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_eMin (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).eMin = S.eMin := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_eMax (S : StorageParams) (eM : ℝ) :
    (S.withMaxEnergy eM).eMax = eM := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_withMaxEnergy (S : StorageParams) (eM1 eM2 : ℝ) :
    (S.withMaxEnergy eM1).withMaxEnergy eM2 = S.withMaxEnergy eM2 := by rfl

@[simp, grind =]
lemma StorageParams.withMaxEnergy_self (S : StorageParams) :
    S.withMaxEnergy S.eMax = S := by rfl

/-- Physical admissibility predicate on storage parameters `S`: nonnegative maximum charging and
discharging limits, efficiency `eta ∈ (0, 1]`, positive time-step duration `kappa > 0`, and initial
stored energy `eInit ∈ [eMin, eMax]`. -/
def IsAdmissibleStorage (S : StorageParams) : Prop :=
  0 ≤ S.pChargeMax ∧ 0 ≤ S.pDischargeMax ∧ 0 < S.eta ∧ S.eta ≤ 1 ∧
    0 < S.kappa ∧ S.eMin ≤ S.eInit ∧ S.eInit ≤ S.eMax

lemma isAdmissibleStorage_def (S : StorageParams) :
    IsAdmissibleStorage S =
      (0 ≤ S.pChargeMax ∧ 0 ≤ S.pDischargeMax ∧ 0 < S.eta ∧ S.eta ≤ 1 ∧
        0 < S.kappa ∧ S.eMin ≤ S.eInit ∧ S.eInit ≤ S.eMax) := by rfl

@[simp, grind =]
lemma isAdmissibleStorage_iff {S : StorageParams} :
    IsAdmissibleStorage S ↔
      0 ≤ S.pChargeMax ∧ 0 ≤ S.pDischargeMax ∧ 0 < S.eta ∧ S.eta ≤ 1 ∧
        0 < S.kappa ∧ S.eMin ≤ S.eInit ∧ S.eInit ≤ S.eMax := by rfl

/-- Nonnegativity of `pChargeMax` for admissible storage parameters. -/
theorem IsAdmissibleStorage.pChargeMax_nonneg {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 ≤ S.pChargeMax := hS.1

/-- Nonnegativity of `pDischargeMax` for admissible storage parameters. -/
theorem IsAdmissibleStorage.pDischargeMax_nonneg {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 ≤ S.pDischargeMax := hS.2.1

/-- Strict positivity of the efficiency `eta` for admissible storage parameters. -/
theorem IsAdmissibleStorage.eta_pos {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 < S.eta := hS.2.2.1

/-- Nonnegativity of the efficiency `eta` for admissible storage parameters. -/
theorem IsAdmissibleStorage.eta_nonneg {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 ≤ S.eta := hS.eta_pos.le

/-- Nonvanishing of the efficiency `eta` for admissible storage parameters. -/
theorem IsAdmissibleStorage.eta_ne_zero {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eta ≠ 0 := hS.eta_pos.ne'

/-- Upper bound `eta ≤ 1` on efficiency for admissible storage parameters. -/
theorem IsAdmissibleStorage.eta_le_one {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eta ≤ 1 := hS.2.2.2.1

/-- Round-trip efficiency bound `eta ^ 2 ≤ 1` for admissible storage parameters. -/
theorem IsAdmissibleStorage.eta_sq_le_one {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eta ^ 2 ≤ 1 := by
  nlinarith [hS.eta_pos, hS.eta_le_one]

/-- Strict positivity of the interval duration `kappa` for admissible storage parameters. -/
theorem IsAdmissibleStorage.kappa_pos {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 < S.kappa := hS.2.2.2.2.1

/-- Nonnegativity of the interval duration `kappa` for admissible storage parameters. -/
theorem IsAdmissibleStorage.kappa_nonneg {S : StorageParams} (hS : IsAdmissibleStorage S) :
    0 ≤ S.kappa := hS.kappa_pos.le

/-- Nonvanishing of the interval duration `kappa` for admissible storage parameters. -/
theorem IsAdmissibleStorage.kappa_ne_zero {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.kappa ≠ 0 := hS.kappa_pos.ne'

/-- Lower bound `eMin ≤ eInit` on initial stored energy for admissible storage parameters. -/
theorem IsAdmissibleStorage.eMin_le_eInit {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eMin ≤ S.eInit := hS.2.2.2.2.2.1

/-- Upper bound `eInit ≤ eMax` on initial stored energy for admissible storage parameters. -/
theorem IsAdmissibleStorage.eInit_le_eMax {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eInit ≤ S.eMax := hS.2.2.2.2.2.2

/-- Ordering `eMin ≤ eMax` between minimum and maximum energy bounds for admissible storage. -/
theorem IsAdmissibleStorage.eMin_le_eMax {S : StorageParams} (hS : IsAdmissibleStorage S) :
    S.eMin ≤ S.eMax :=
  hS.eMin_le_eInit.trans hS.eInit_le_eMax

/-- Updating `eInit` to any `e0 ∈ [S.eMin, S.eMax]` preserves `IsAdmissibleStorage`. -/
theorem IsAdmissibleStorage.withInit {S : StorageParams} (hS : IsAdmissibleStorage S) {e0 : ℝ}
    (heMin : S.eMin ≤ e0) (heMax : e0 ≤ S.eMax) :
    IsAdmissibleStorage (S.withInit e0) :=
  ⟨hS.pChargeMax_nonneg, hS.pDischargeMax_nonneg, hS.eta_pos, hS.eta_le_one,
    hS.kappa_pos, heMin, heMax⟩

/-- Exact characterization of admissibility of `S.withInit e0` when `S` is admissible. -/
theorem isAdmissibleStorage_withInit_iff {S : StorageParams} (hS : IsAdmissibleStorage S)
    {e0 : ℝ} :
    IsAdmissibleStorage (S.withInit e0) ↔ S.eMin ≤ e0 ∧ e0 ≤ S.eMax :=
  ⟨fun h ↦ ⟨h.eMin_le_eInit, h.eInit_le_eMax⟩, fun h ↦ hS.withInit h.1 h.2⟩

/-- Updating `eMax` to any `eM ≥ S.eInit` preserves `IsAdmissibleStorage`. -/
theorem IsAdmissibleStorage.withMaxEnergy {S : StorageParams} (hS : IsAdmissibleStorage S)
    {eM : ℝ} (heM : S.eInit ≤ eM) :
    IsAdmissibleStorage (S.withMaxEnergy eM) :=
  ⟨hS.pChargeMax_nonneg, hS.pDischargeMax_nonneg, hS.eta_pos, hS.eta_le_one,
    hS.kappa_pos, hS.eMin_le_eInit, heM⟩

/-- Exact characterization of admissibility of `S.withMaxEnergy eM` when `S` is admissible. -/
theorem isAdmissibleStorage_withMaxEnergy_iff {S : StorageParams} (hS : IsAdmissibleStorage S)
    {eM : ℝ} :
    IsAdmissibleStorage (S.withMaxEnergy eM) ↔ S.eInit ≤ eM :=
  ⟨fun h ↦ h.eInit_le_eMax, fun h ↦ hS.withMaxEnergy h⟩

/-- Storage parameters of the Victorian Big Battery in Victoria, Australia (`300` MW charging and
discharging limits, `85%` symmetric efficiency, `30`-minute intervals, `[0, 450]` MWh stored-energy
bounds). -/
noncomputable def victorianBigBattery (eInit : ℝ) : StorageParams :=
  ⟨300, 300, 85 / 100, 30, eInit, 0, 450⟩

lemma victorianBigBattery_def (eInit : ℝ) :
    victorianBigBattery eInit = ⟨300, 300, 85 / 100, 30, eInit, 0, 450⟩ := by rfl

@[simp, grind =]
lemma victorianBigBattery_pChargeMax (eInit : ℝ) :
    (victorianBigBattery eInit).pChargeMax = 300 := by rfl

@[simp, grind =]
lemma victorianBigBattery_pDischargeMax (eInit : ℝ) :
    (victorianBigBattery eInit).pDischargeMax = 300 := by rfl

@[simp, grind =]
lemma victorianBigBattery_eta (eInit : ℝ) :
    (victorianBigBattery eInit).eta = 85 / 100 := by rfl

@[simp, grind =]
lemma victorianBigBattery_kappa (eInit : ℝ) :
    (victorianBigBattery eInit).kappa = 30 := by rfl

@[simp, grind =]
lemma victorianBigBattery_eInit (eInit : ℝ) :
    (victorianBigBattery eInit).eInit = eInit := by rfl

@[simp, grind =]
lemma victorianBigBattery_eMin (eInit : ℝ) :
    (victorianBigBattery eInit).eMin = 0 := by rfl

@[simp, grind =]
lemma victorianBigBattery_eMax (eInit : ℝ) :
    (victorianBigBattery eInit).eMax = 450 := by rfl

/-- The Victorian Big Battery parameters are physically admissible whenever `0 ≤ eInit ≤ 450`. -/
theorem isAdmissibleStorage_victorianBigBattery {eInit : ℝ}
    (h0 : 0 ≤ eInit) (h450 : eInit ≤ 450) :
    IsAdmissibleStorage (victorianBigBattery eInit) := by
  rw [isAdmissibleStorage_iff]
  simp only [victorianBigBattery_pChargeMax, victorianBigBattery_pDischargeMax,
    victorianBigBattery_eta, victorianBigBattery_kappa, victorianBigBattery_eInit,
    victorianBigBattery_eMin, victorianBigBattery_eMax]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h0, h450⟩

/-- Storage parameters of the ESCRI battery in South Australia (`30` MW charging and discharging
limits, `85%` symmetric efficiency, `30`-minute intervals, `[0, 8]` MWh stored-energy bounds). -/
noncomputable def escriBattery (eInit : ℝ) : StorageParams :=
  ⟨30, 30, 85 / 100, 30, eInit, 0, 8⟩

lemma escriBattery_def (eInit : ℝ) :
    escriBattery eInit = ⟨30, 30, 85 / 100, 30, eInit, 0, 8⟩ := by rfl

@[simp, grind =]
lemma escriBattery_pChargeMax (eInit : ℝ) :
    (escriBattery eInit).pChargeMax = 30 := by rfl

@[simp, grind =]
lemma escriBattery_pDischargeMax (eInit : ℝ) :
    (escriBattery eInit).pDischargeMax = 30 := by rfl

@[simp, grind =]
lemma escriBattery_eta (eInit : ℝ) :
    (escriBattery eInit).eta = 85 / 100 := by rfl

@[simp, grind =]
lemma escriBattery_kappa (eInit : ℝ) :
    (escriBattery eInit).kappa = 30 := by rfl

@[simp, grind =]
lemma escriBattery_eInit (eInit : ℝ) :
    (escriBattery eInit).eInit = eInit := by rfl

@[simp, grind =]
lemma escriBattery_eMin (eInit : ℝ) :
    (escriBattery eInit).eMin = 0 := by rfl

@[simp, grind =]
lemma escriBattery_eMax (eInit : ℝ) :
    (escriBattery eInit).eMax = 8 := by rfl

/-- The ESCRI battery parameters are physically admissible whenever `0 ≤ eInit ≤ 8`. -/
theorem isAdmissibleStorage_escriBattery {eInit : ℝ}
    (h0 : 0 ≤ eInit) (h8 : eInit ≤ 8) :
    IsAdmissibleStorage (escriBattery eInit) := by
  rw [isAdmissibleStorage_iff]
  simp only [escriBattery_pChargeMax, escriBattery_pDischargeMax, escriBattery_eta,
    escriBattery_kappa, escriBattery_eInit, escriBattery_eMin, escriBattery_eMax]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h0, h8⟩

/-! ### 3. Single-binary power constraints and Chen--Baldick complementarity -/

open PaperLib

/-- Single-binary charging and discharging upper-limit constraints across `Fin K`:
`pD k - S.pDischargeMax * u k ≤ 0` and `pC k - S.pChargeMax * (1 - u k) ≤ 0` for every period `k`.
-/
def IsPowerLimitFeasible {K : ℕ} (S : StorageParams) (pC pD u : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, pD k - S.pDischargeMax * u k ≤ 0 ∧ pC k - S.pChargeMax * (1 - u k) ≤ 0

lemma isPowerLimitFeasible_def {K : ℕ} (S : StorageParams) (pC pD u : Fin K → ℝ) :
    IsPowerLimitFeasible S pC pD u =
      (∀ k : Fin K, pD k - S.pDischargeMax * u k ≤ 0 ∧ pC k - S.pChargeMax * (1 - u k) ≤ 0) := by
  rfl

@[simp, grind =]
lemma isPowerLimitFeasible_iff {K : ℕ} {S : StorageParams} {pC pD u : Fin K → ℝ} :
    IsPowerLimitFeasible S pC pD u ↔
      ∀ k : Fin K, pD k - S.pDischargeMax * u k ≤ 0 ∧ pC k - S.pChargeMax * (1 - u k) ≤ 0 := by
  rfl

/-- Discharging power limit `pD k ≤ S.pDischargeMax * u k` at period `k`. -/
theorem IsPowerLimitFeasible.pDischarge_le_mul {K : ℕ} {S : StorageParams}
    {pC pD u : Fin K → ℝ} (h : IsPowerLimitFeasible S pC pD u) (k : Fin K) :
    pD k ≤ S.pDischargeMax * u k :=
  sub_nonpos.mp (h k).1

/-- Charging power limit `pC k ≤ S.pChargeMax * (1 - u k)` at period `k`. -/
theorem IsPowerLimitFeasible.pCharge_le_mul {K : ℕ} {S : StorageParams}
    {pC pD u : Fin K → ℝ} (h : IsPowerLimitFeasible S pC pD u) (k : Fin K) :
    pC k ≤ S.pChargeMax * (1 - u k) :=
  sub_nonpos.mp (h k).2

/-- Raw discharging inequality `pD k - S.pDischargeMax * u k ≤ 0` at period `k`. -/
theorem IsPowerLimitFeasible.discharge_sub_nonpos {K : ℕ} {S : StorageParams}
    {pC pD u : Fin K → ℝ} (h : IsPowerLimitFeasible S pC pD u) (k : Fin K) :
    pD k - S.pDischargeMax * u k ≤ 0 := (h k).1

/-- Raw charging inequality `pC k - S.pChargeMax * (1 - u k) ≤ 0` at period `k`. -/
theorem IsPowerLimitFeasible.charge_sub_nonpos {K : ℕ} {S : StorageParams}
    {pC pD u : Fin K → ℝ} (h : IsPowerLimitFeasible S pC pD u) (k : Fin K) :
    pC k - S.pChargeMax * (1 - u k) ≤ 0 := (h k).2

/-- Binary mode commitment `u k ∈ {0, 1}` together with nonnegativity of both charging power
`0 ≤ pC k` and discharging power `0 ≤ pD k` across `Fin K`. -/
def IsBinaryPowerNonneg {K : ℕ} (pC pD u : Fin K → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec u ∧ (∀ k : Fin K, 0 ≤ pC k) ∧ (∀ k : Fin K, 0 ≤ pD k)

lemma isBinaryPowerNonneg_def {K : ℕ} (pC pD u : Fin K → ℝ) :
    IsBinaryPowerNonneg pC pD u =
      (UnitCommitment.IsBinaryVec u ∧ (∀ k : Fin K, 0 ≤ pC k) ∧ (∀ k : Fin K, 0 ≤ pD k)) := by
  rfl

@[simp, grind =]
lemma isBinaryPowerNonneg_iff {K : ℕ} {pC pD u : Fin K → ℝ} :
    IsBinaryPowerNonneg pC pD u ↔
      UnitCommitment.IsBinaryVec u ∧ (∀ k : Fin K, 0 ≤ pC k) ∧ (∀ k : Fin K, 0 ≤ pD k) := by
  rfl

/-- Binary-vector projection from `IsBinaryPowerNonneg`. -/
theorem IsBinaryPowerNonneg.binaryVec {K : ℕ} {pC pD u : Fin K → ℝ}
    (h : IsBinaryPowerNonneg pC pD u) :
    UnitCommitment.IsBinaryVec u := h.1

/-- Charging-power nonnegativity projection from `IsBinaryPowerNonneg`. -/
theorem IsBinaryPowerNonneg.pCharge_nonneg {K : ℕ} {pC pD u : Fin K → ℝ}
    (h : IsBinaryPowerNonneg pC pD u) (k : Fin K) :
    0 ≤ pC k := h.2.1 k

/-- Discharging-power nonnegativity projection from `IsBinaryPowerNonneg`. -/
theorem IsBinaryPowerNonneg.pDischarge_nonneg {K : ℕ} {pC pD u : Fin K → ℝ}
    (h : IsBinaryPowerNonneg pC pD u) (k : Fin K) :
    0 ≤ pD k := h.2.2 k

/-- Literal printed form of the binary and power-sign constraint in which charging nonnegativity
`0 ≤ pC k` is stated twice and discharging nonnegativity `0 ≤ pD k` is omitted. -/
def IsLiteralEqTwoFeasible {K : ℕ} (pC u : Fin K → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec u ∧ ∀ k : Fin K, 0 ≤ pC k

lemma isLiteralEqTwoFeasible_def {K : ℕ} (pC u : Fin K → ℝ) :
    IsLiteralEqTwoFeasible pC u = (UnitCommitment.IsBinaryVec u ∧ ∀ k : Fin K, 0 ≤ pC k) := by
  rfl

@[simp, grind =]
lemma isLiteralEqTwoFeasible_iff {K : ℕ} {pC u : Fin K → ℝ} :
    IsLiteralEqTwoFeasible pC u ↔ UnitCommitment.IsBinaryVec u ∧ ∀ k : Fin K, 0 ≤ pC k := by
  rfl

/-- Binary-vector projection from `IsLiteralEqTwoFeasible`. -/
theorem IsLiteralEqTwoFeasible.binaryVec {K : ℕ} {pC u : Fin K → ℝ}
    (h : IsLiteralEqTwoFeasible pC u) :
    UnitCommitment.IsBinaryVec u := h.1

/-- Charging-power nonnegativity projection from `IsLiteralEqTwoFeasible`. -/
theorem IsLiteralEqTwoFeasible.pCharge_nonneg {K : ℕ} {pC u : Fin K → ℝ}
    (h : IsLiteralEqTwoFeasible pC u) (k : Fin K) :
    0 ≤ pC k := h.2 k

/-- Every schedule satisfying `IsBinaryPowerNonneg` also satisfies `IsLiteralEqTwoFeasible`. -/
theorem IsBinaryPowerNonneg.isLiteralEqTwoFeasible {K : ℕ} {pC pD u : Fin K → ℝ}
    (h : IsBinaryPowerNonneg pC pD u) :
    IsLiteralEqTwoFeasible pC u :=
  ⟨h.binaryVec, h.pCharge_nonneg⟩

/-- Under single-binary power limits and binary mode commitment, charging power never exceeds
`S.pChargeMax`. -/
theorem pCharge_le_pChargeMax {K : ℕ} {S : StorageParams} {pC pD u : Fin K → ℝ}
    (hLim : IsPowerLimitFeasible S pC pD u) (hBin : IsBinaryPowerNonneg pC pD u)
    (hMax : 0 ≤ S.pChargeMax) (k : Fin K) :
    pC k ≤ S.pChargeMax := by
  have hC := hLim.pCharge_le_mul k
  rcases (UnitCommitment.isBinaryVec_iff _).mp hBin.binaryVec k with hu0 | hu1
  · rw [hu0] at hC
    linarith
  · rw [hu1] at hC
    linarith

/-- Under single-binary power limits and binary mode commitment, discharging power never exceeds
`S.pDischargeMax`. -/
theorem pDischarge_le_pDischargeMax {K : ℕ} {S : StorageParams} {pC pD u : Fin K → ℝ}
    (hLim : IsPowerLimitFeasible S pC pD u) (hBin : IsBinaryPowerNonneg pC pD u)
    (hMax : 0 ≤ S.pDischargeMax) (k : Fin K) :
    pD k ≤ S.pDischargeMax := by
  have hD := hLim.pDischarge_le_mul k
  rcases (UnitCommitment.isBinaryVec_iff _).mp hBin.binaryVec k with hu0 | hu1
  · rw [hu0] at hD
    linarith
  · rw [hu1] at hD
    linarith

/-- Single-binary power limits together with binary mode commitment and nonnegative powers enforce
mutual exclusivity of charging and discharging in every period `k`. -/
theorem mutually_exclusive_of_single_binary {K : ℕ} {S : StorageParams} {pC pD u : Fin K → ℝ}
    (hLim : IsPowerLimitFeasible S pC pD u) (hBin : IsBinaryPowerNonneg pC pD u) (k : Fin K) :
    pC k = 0 ∨ pD k = 0 := by
  rcases (UnitCommitment.isBinaryVec_iff _).mp hBin.binaryVec k with hu0 | hu1
  · right
    have hD := hLim.pDischarge_le_mul k
    have hD0 := hBin.pDischarge_nonneg k
    rw [hu0, mul_zero] at hD
    linarith
  · left
    have hC := hLim.pCharge_le_mul k
    have hC0 := hBin.pCharge_nonneg k
    rw [hu1, sub_self, mul_zero] at hC
    linarith

/-- Complementarity identity `pC k * pD k = 0` induced by the single-binary power constraints. -/
theorem mul_eq_zero_of_single_binary {K : ℕ} {S : StorageParams} {pC pD u : Fin K → ℝ}
    (hLim : IsPowerLimitFeasible S pC pD u) (hBin : IsBinaryPowerNonneg pC pD u) (k : Fin K) :
    pC k * pD k = 0 :=
  mul_eq_zero.mpr (mutually_exclusive_of_single_binary hLim hBin k)

/-- Chen--Baldick equivalence: for nonnegative power limits `0 ≤ S.pChargeMax` and
`0 ≤ S.pDischargeMax`, there exists a binary mode schedule `u : Fin K → ℝ` satisfying the
single-binary constraints if and only if `(pC, pD)` lies in the box
`[0, S.pChargeMax] × [0, S.pDischargeMax]` and satisfies complementarity `pC k * pD k = 0` in
every period `k`. -/
theorem exists_binary_mode_iff_complementarity {K : ℕ} {S : StorageParams}
    (hcMax : 0 ≤ S.pChargeMax) (hdMax : 0 ≤ S.pDischargeMax) (pC pD : Fin K → ℝ) :
    (∃ u : Fin K → ℝ, IsPowerLimitFeasible S pC pD u ∧ IsBinaryPowerNonneg pC pD u) ↔
      ∀ k : Fin K, 0 ≤ pC k ∧ pC k ≤ S.pChargeMax ∧
        0 ≤ pD k ∧ pD k ≤ S.pDischargeMax ∧ pC k * pD k = 0 := by
  constructor
  · rintro ⟨u, hLim, hBin⟩ k
    exact ⟨hBin.pCharge_nonneg k, pCharge_le_pChargeMax hLim hBin hcMax k,
      hBin.pDischarge_nonneg k, pDischarge_le_pDischargeMax hLim hBin hdMax k,
      mul_eq_zero_of_single_binary hLim hBin k⟩
  · intro h
    classical
    refine ⟨fun k ↦ if pD k = 0 then 0 else 1, ?_, ?_⟩
    · intro k
      rcases h k with ⟨_, hcHi, _, hdHi, hComp⟩
      dsimp only
      split_ifs with hd0
      · exact ⟨by linarith, by linarith⟩
      · have hc0 : pC k = 0 := (mul_eq_zero.mp hComp).resolve_right hd0
        exact ⟨by linarith, by linarith⟩
    · refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun k ↦ ?_,
        fun k ↦ (h k).1, fun k ↦ (h k).2.2.1⟩
      split_ifs <;> simp

/-! ### 4. Intertemporal state-of-charge dynamics, closed-form trajectory, and capacity bounds -/

/-- Net single-period stored-energy increment (in MWh) generated by charging power `pC_k` and
discharging power `pD_k` over an interval of `S.kappa` minutes at efficiency `S.eta`. -/
noncomputable def stepEnergyDelta (S : StorageParams) (pC_k pD_k : ℝ) : ℝ :=
  -(1 / S.eta) * pD_k * S.kappa * (1 / 60) + S.eta * pC_k * S.kappa * (1 / 60)

lemma stepEnergyDelta_def (S : StorageParams) (pC_k pD_k : ℝ) :
    stepEnergyDelta S pC_k pD_k =
      -(1 / S.eta) * pD_k * S.kappa * (1 / 60) + S.eta * pC_k * S.kappa * (1 / 60) := by rfl

@[simp, grind =]
lemma stepEnergyDelta_zero (S : StorageParams) :
    stepEnergyDelta S 0 0 = 0 := by
  rw [stepEnergyDelta_def]
  ring

/-- Continuity of `stepEnergyDelta S` in the pair `(pC_k, pD_k)`. -/
theorem continuous_stepEnergyDelta (S : StorageParams) :
    Continuous (fun pq : ℝ × ℝ ↦ stepEnergyDelta S pq.1 pq.2) := by
  simp only [stepEnergyDelta_def]
  fun_prop

/-- Initial-period intertemporal energy balance constraint at `(k : ℕ) = 0`:
`e k = S.eInit - (1 / S.eta) * pD k * S.kappa * (1 / 60) + S.eta * pC k * S.kappa * (1 / 60)`. -/
def IsInitialEnergyBalance {K : ℕ} (S : StorageParams) (pC pD e : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, (k : ℕ) = 0 →
    e k = S.eInit - (1 / S.eta) * pD k * S.kappa * (1 / 60) + S.eta * pC k * S.kappa * (1 / 60)

lemma isInitialEnergyBalance_def {K : ℕ} (S : StorageParams) (pC pD e : Fin K → ℝ) :
    IsInitialEnergyBalance S pC pD e =
      (∀ k : Fin K, (k : ℕ) = 0 →
        e k = S.eInit - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
          S.eta * pC k * S.kappa * (1 / 60)) := by rfl

@[simp, grind =]
lemma isInitialEnergyBalance_iff {K : ℕ} {S : StorageParams} {pC pD e : Fin K → ℝ} :
    IsInitialEnergyBalance S pC pD e ↔
      ∀ k : Fin K, (k : ℕ) = 0 →
        e k = S.eInit - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
          S.eta * pC k * S.kappa * (1 / 60) := by rfl

/-- Pointwise initial energy balance equation at `(k : ℕ) = 0`. -/
theorem IsInitialEnergyBalance.eq_at_zero {K : ℕ} {S : StorageParams} {pC pD e : Fin K → ℝ}
    (h : IsInitialEnergyBalance S pC pD e) (k : Fin K) (hk : (k : ℕ) = 0) :
    e k = S.eInit - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
      S.eta * pC k * S.kappa * (1 / 60) :=
  h k hk

/-- Reformulation of `IsInitialEnergyBalance` in terms of `stepEnergyDelta`. -/
lemma isInitialEnergyBalance_iff_stepEnergyDelta {K : ℕ} {S : StorageParams}
    {pC pD e : Fin K → ℝ} :
    IsInitialEnergyBalance S pC pD e ↔
      ∀ k : Fin K, (k : ℕ) = 0 → e k = S.eInit + stepEnergyDelta S (pC k) (pD k) := by
  simp only [isInitialEnergyBalance_iff, stepEnergyDelta_def]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Multi-period intertemporal energy balance constraint for periods `0 < (k : ℕ)`:
`e k = e ⟨k - 1, _⟩ - (1 / S.eta) * pD k * S.kappa * (1 / 60) + S.eta * pC k * S.kappa * (1 / 60)`.
-/
def IsStepEnergyBalance {K : ℕ} (S : StorageParams) (pC pD e : Fin K → ℝ) : Prop :=
  ∀ (k : Fin K) (hk : 0 < (k : ℕ)),
    e k = e ⟨(k : ℕ) - 1, by omega⟩ - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
      S.eta * pC k * S.kappa * (1 / 60)

lemma isStepEnergyBalance_def {K : ℕ} (S : StorageParams) (pC pD e : Fin K → ℝ) :
    IsStepEnergyBalance S pC pD e =
      (∀ (k : Fin K) (hk : 0 < (k : ℕ)),
        e k = e ⟨(k : ℕ) - 1, by omega⟩ - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
          S.eta * pC k * S.kappa * (1 / 60)) := by rfl

@[simp, grind =]
lemma isStepEnergyBalance_iff {K : ℕ} {S : StorageParams} {pC pD e : Fin K → ℝ} :
    IsStepEnergyBalance S pC pD e ↔
      ∀ (k : Fin K) (hk : 0 < (k : ℕ)),
        e k = e ⟨(k : ℕ) - 1, by omega⟩ - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
          S.eta * pC k * S.kappa * (1 / 60) := by rfl

/-- Pointwise step energy balance equation at any period with `0 < (k : ℕ)`. -/
theorem IsStepEnergyBalance.eq_of_pos {K : ℕ} {S : StorageParams} {pC pD e : Fin K → ℝ}
    (h : IsStepEnergyBalance S pC pD e) (k : Fin K) (hk : 0 < (k : ℕ)) :
    e k = e ⟨(k : ℕ) - 1, by omega⟩ - (1 / S.eta) * pD k * S.kappa * (1 / 60) +
      S.eta * pC k * S.kappa * (1 / 60) :=
  h k hk

/-- Reformulation of `IsStepEnergyBalance` in terms of `stepEnergyDelta`. -/
lemma isStepEnergyBalance_iff_stepEnergyDelta {K : ℕ} {S : StorageParams}
    {pC pD e : Fin K → ℝ} :
    IsStepEnergyBalance S pC pD e ↔
      ∀ (k : Fin K) (hk : 0 < (k : ℕ)),
        e k = e ⟨(k : ℕ) - 1, by omega⟩ + stepEnergyDelta S (pC k) (pD k) := by
  simp only [isStepEnergyBalance_iff, stepEnergyDelta_def]
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Stored-energy capacity bounds `S.eMin ≤ e k ∧ e k ≤ S.eMax` across `Fin K`. -/
def IsEnergyBounded {K : ℕ} (S : StorageParams) (e : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, S.eMin ≤ e k ∧ e k ≤ S.eMax

lemma isEnergyBounded_def {K : ℕ} (S : StorageParams) (e : Fin K → ℝ) :
    IsEnergyBounded S e = (∀ k : Fin K, S.eMin ≤ e k ∧ e k ≤ S.eMax) := by rfl

@[simp, grind =]
lemma isEnergyBounded_iff {K : ℕ} {S : StorageParams} {e : Fin K → ℝ} :
    IsEnergyBounded S e ↔ ∀ k : Fin K, S.eMin ≤ e k ∧ e k ≤ S.eMax := by rfl

/-- Lower energy bound `S.eMin ≤ e k` at period `k`. -/
theorem IsEnergyBounded.eMin_le {K : ℕ} {S : StorageParams} {e : Fin K → ℝ}
    (h : IsEnergyBounded S e) (k : Fin K) :
    S.eMin ≤ e k := (h k).1

/-- Upper energy bound `e k ≤ S.eMax` at period `k`. -/
theorem IsEnergyBounded.le_eMax {K : ℕ} {S : StorageParams} {e : Fin K → ℝ}
    (h : IsEnergyBounded S e) (k : Fin K) :
    e k ≤ S.eMax := (h k).2

/-- Expanding the maximum capacity `S.eMax` to `eM ≥ S.eMax` preserves `IsEnergyBounded`. -/
theorem IsEnergyBounded.mono_eMax {K : ℕ} {S : StorageParams} {e : Fin K → ℝ}
    (h : IsEnergyBounded S e) {eM : ℝ} (heM : S.eMax ≤ eM) :
    IsEnergyBounded (S.withMaxEnergy eM) e :=
  fun k ↦ ⟨h.eMin_le k, (h.le_eMax k).trans heM⟩

/-- Complete physical feasibility predicate for a storage dispatch schedule `(pC, pD, u, e)` over
`Fin K`: single-binary power limits, binary mode commitment with nonnegative powers, initial and
multi-period intertemporal energy balance, and stored-energy bounds. -/
def IsStorageFeasible {K : ℕ} (S : StorageParams) (pC pD u e : Fin K → ℝ) : Prop :=
  IsPowerLimitFeasible S pC pD u ∧ IsBinaryPowerNonneg pC pD u ∧
    IsInitialEnergyBalance S pC pD e ∧ IsStepEnergyBalance S pC pD e ∧
    IsEnergyBounded S e

lemma isStorageFeasible_def {K : ℕ} (S : StorageParams) (pC pD u e : Fin K → ℝ) :
    IsStorageFeasible S pC pD u e =
      (IsPowerLimitFeasible S pC pD u ∧ IsBinaryPowerNonneg pC pD u ∧
        IsInitialEnergyBalance S pC pD e ∧ IsStepEnergyBalance S pC pD e ∧
        IsEnergyBounded S e) := by rfl

@[simp, grind =]
lemma isStorageFeasible_iff {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ} :
    IsStorageFeasible S pC pD u e ↔
      IsPowerLimitFeasible S pC pD u ∧ IsBinaryPowerNonneg pC pD u ∧
        IsInitialEnergyBalance S pC pD e ∧ IsStepEnergyBalance S pC pD e ∧
        IsEnergyBounded S e := by rfl

/-- Power-limit projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.powerLimit {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    IsPowerLimitFeasible S pC pD u := h.1

/-- Binary-mode and power-nonnegativity projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.binaryPowerNonneg {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    IsBinaryPowerNonneg pC pD u := h.2.1

/-- Binary-vector projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.binaryVec {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    UnitCommitment.IsBinaryVec u := h.binaryPowerNonneg.binaryVec

/-- Charging-power nonnegativity projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.pCharge_nonneg {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    0 ≤ pC k := h.binaryPowerNonneg.pCharge_nonneg k

/-- Discharging-power nonnegativity projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.pDischarge_nonneg {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    0 ≤ pD k := h.binaryPowerNonneg.pDischarge_nonneg k

/-- Upper bound `pC k ≤ S.pChargeMax` for any storage-feasible schedule. -/
theorem IsStorageFeasible.pCharge_le_max {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (hcMax : 0 ≤ S.pChargeMax) (k : Fin K) :
    pC k ≤ S.pChargeMax :=
  pCharge_le_pChargeMax h.powerLimit h.binaryPowerNonneg hcMax k

/-- Upper bound `pD k ≤ S.pDischargeMax` for any storage-feasible schedule. -/
theorem IsStorageFeasible.pDischarge_le_max {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (hdMax : 0 ≤ S.pDischargeMax) (k : Fin K) :
    pD k ≤ S.pDischargeMax :=
  pDischarge_le_pDischargeMax h.powerLimit h.binaryPowerNonneg hdMax k

/-- Mutual exclusivity `pC k = 0 ∨ pD k = 0` for any storage-feasible schedule. -/
theorem IsStorageFeasible.mutually_exclusive {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    pC k = 0 ∨ pD k = 0 :=
  mutually_exclusive_of_single_binary h.powerLimit h.binaryPowerNonneg k

/-- Complementarity `pC k * pD k = 0` for any storage-feasible schedule. -/
theorem IsStorageFeasible.mul_eq_zero {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    pC k * pD k = 0 :=
  mul_eq_zero_of_single_binary h.powerLimit h.binaryPowerNonneg k

/-- Initial energy balance projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.initialBalance {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    IsInitialEnergyBalance S pC pD e := h.2.2.1

/-- Step energy balance projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.stepBalance {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    IsStepEnergyBalance S pC pD e := h.2.2.2.1

/-- Energy-bounds projection from `IsStorageFeasible`. -/
theorem IsStorageFeasible.energyBounded {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    IsEnergyBounded S e := h.2.2.2.2

/-- Lower energy bound `S.eMin ≤ e k` for any storage-feasible schedule. -/
theorem IsStorageFeasible.eMin_le {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    S.eMin ≤ e k := h.energyBounded.eMin_le k

/-- Upper energy bound `e k ≤ S.eMax` for any storage-feasible schedule. -/
theorem IsStorageFeasible.le_eMax {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) (k : Fin K) :
    e k ≤ S.eMax := h.energyBounded.le_eMax k

/-- Increasing the maximum energy capacity from `S.eMax` to `eM ≥ S.eMax` preserves storage
feasibility of every schedule `(pC, pD, u, e)`. -/
theorem IsStorageFeasible.mono_eMax {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) {eM : ℝ} (heM : S.eMax ≤ eM) :
    IsStorageFeasible (S.withMaxEnergy eM) pC pD u e :=
  ⟨h.powerLimit, h.binaryPowerNonneg, h.initialBalance, h.stepBalance,
    h.energyBounded.mono_eMax heM⟩

/-- Monotonicity of storage feasibility in the capacity parameter `eM` of `S.withMaxEnergy eM`. -/
theorem isStorageFeasible_withMaxEnergy_mono {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    {eM₁ eM₂ : ℝ} (h12 : eM₁ ≤ eM₂)
    (h : IsStorageFeasible (S.withMaxEnergy eM₁) pC pD u e) :
    IsStorageFeasible (S.withMaxEnergy eM₂) pC pD u e := by
  simpa using h.mono_eMax (by simpa using h12)

/-- Rolling-window admissibility handoff: after implementing period `0` of any feasible schedule on
`Fin (K + 1)`, updating `S.eInit` to `e 0` preserves `IsAdmissibleStorage`. -/
theorem IsStorageFeasible.admissible_withInit_zero {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin (K + 1) → ℝ} (hS : IsAdmissibleStorage S)
    (h : IsStorageFeasible S pC pD u e) :
    IsAdmissibleStorage (S.withInit (e 0)) :=
  hS.withInit (h.eMin_le 0) (h.le_eMax 0)

/-- Rolling-window feasibility handoff: restricting any feasible `(K + 1)`-period schedule to its
remaining `K` periods yields a feasible schedule for `S.withInit (e 0)`. -/
theorem IsStorageFeasible.tail_withInit {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin (K + 1) → ℝ} (h : IsStorageFeasible S pC pD u e) :
    IsStorageFeasible (S.withInit (e 0))
      (fun k : Fin K ↦ pC k.succ) (fun k : Fin K ↦ pD k.succ)
      (fun k : Fin K ↦ u k.succ) (fun k : Fin K ↦ e k.succ) := by
  refine ⟨fun k ↦ h.powerLimit k.succ,
    ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun k ↦
      (UnitCommitment.isBinaryVec_iff _).mp h.binaryVec k.succ,
      fun k ↦ h.pCharge_nonneg k.succ, fun k ↦ h.pDischarge_nonneg k.succ⟩,
    ?_, ?_, fun k ↦ h.energyBounded k.succ⟩
  · intro k hk
    have h1 := h.stepBalance k.succ (Nat.succ_pos k)
    have hIdx : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (K + 1)) = 0 := by
      ext
      simp [hk]
    rw [hIdx] at h1
    simpa using h1
  · intro k hk
    have h1 := h.stepBalance k.succ (Nat.succ_pos k)
    have hIdx : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (K + 1)) =
        (⟨(k : ℕ) - 1, by omega⟩ : Fin K).succ := by
      ext
      simp
      omega
    rw [hIdx] at h1
    exact h1

/-- Closed-form stored-energy trajectory at the end of period `k`, obtained by accumulating the
net single-period increments `stepEnergyDelta S (pC j) (pD j)` over all `j ≤ k`. -/
noncomputable def energyTrajectory {K : ℕ} (S : StorageParams) (pC pD : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  S.eInit + ∑ j ∈ Finset.univ.filter (· ≤ k), stepEnergyDelta S (pC j) (pD j)

lemma energyTrajectory_def {K : ℕ} (S : StorageParams) (pC pD : Fin K → ℝ) :
    energyTrajectory S pC pD =
      fun k ↦ S.eInit + ∑ j ∈ Finset.univ.filter (· ≤ k), stepEnergyDelta S (pC j) (pD j) := by
  rfl

@[simp, grind =]
lemma energyTrajectory_apply {K : ℕ} (S : StorageParams) (pC pD : Fin K → ℝ) (k : Fin K) :
    energyTrajectory S pC pD k =
      S.eInit + ∑ j ∈ Finset.univ.filter (· ≤ k), stepEnergyDelta S (pC j) (pD j) := by
  rfl

/-- The closed-form `energyTrajectory` satisfies `IsInitialEnergyBalance`. -/
theorem isInitialEnergyBalance_energyTrajectory {K : ℕ} (S : StorageParams)
    (pC pD : Fin K → ℝ) :
    IsInitialEnergyBalance S pC pD (energyTrajectory S pC pD) := by
  rw [isInitialEnergyBalance_iff_stepEnergyDelta]
  intro k hk
  have hFilter : Finset.univ.filter (· ≤ k) = ({k} : Finset (Fin K)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      have hj0 : (j : ℕ) ≤ 0 := hk ▸ (Fin.le_def.mp hj)
      exact Fin.ext (Nat.eq_zero_of_le_zero hj0 ▸ hk.symm)
    · rintro rfl
      exact le_rfl
  rw [energyTrajectory_apply, hFilter, Finset.sum_singleton]

/-- The closed-form `energyTrajectory` satisfies `IsStepEnergyBalance`. -/
theorem isStepEnergyBalance_energyTrajectory {K : ℕ} (S : StorageParams)
    (pC pD : Fin K → ℝ) :
    IsStepEnergyBalance S pC pD (energyTrajectory S pC pD) := by
  rw [isStepEnergyBalance_iff_stepEnergyDelta]
  intro k hk
  let kPrev : Fin K := ⟨(k : ℕ) - 1, by omega⟩
  have hkNotMem : k ∉ Finset.univ.filter (· ≤ kPrev) := by
    rw [Finset.mem_filter]
    rintro ⟨_, hle⟩
    have hVal : (k : ℕ) ≤ (k : ℕ) - 1 := Fin.le_def.mp hle
    omega
  have hFilter : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· ≤ kPrev)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    rw [Fin.le_def, Fin.le_def]
    change (j : ℕ) ≤ (k : ℕ) ↔ (j : ℕ) = (k : ℕ) ∨ (j : ℕ) ≤ (k : ℕ) - 1
    omega
  rw [energyTrajectory_apply, energyTrajectory_apply, hFilter, Finset.sum_insert hkNotMem]
  ring

/-- Unique determination of the stored-energy profile: `e` satisfies the initial and multi-period
intertemporal balance equations if and only if `e = energyTrajectory S pC pD`. -/
theorem energyBalance_iff_eq_energyTrajectory {K : ℕ} {S : StorageParams}
    {pC pD e : Fin K → ℝ} :
    (IsInitialEnergyBalance S pC pD e ∧ IsStepEnergyBalance S pC pD e) ↔
      e = energyTrajectory S pC pD := by
  constructor
  · rintro ⟨hInit, hStep⟩
    have hInit' := isInitialEnergyBalance_iff_stepEnergyDelta.mp hInit
    have hStep' := isStepEnergyBalance_iff_stepEnergyDelta.mp hStep
    have hTrajInit := isInitialEnergyBalance_iff_stepEnergyDelta.mp
      (isInitialEnergyBalance_energyTrajectory S pC pD)
    have hTrajStep := isStepEnergyBalance_iff_stepEnergyDelta.mp
      (isStepEnergyBalance_energyTrajectory S pC pD)
    have hNat : ∀ (n : ℕ) (hn : n < K),
        e ⟨n, hn⟩ = energyTrajectory S pC pD ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        rw [hInit' ⟨0, hn⟩ rfl, hTrajInit ⟨0, hn⟩ rfl]
      | succ n ih =>
        intro hn
        have hn' : n < K := Nat.lt_of_succ_lt hn
        rw [hStep' ⟨n + 1, hn⟩ (Nat.succ_pos n), hTrajStep ⟨n + 1, hn⟩ (Nat.succ_pos n)]
        simp only [Nat.add_sub_cancel]
        rw [ih hn']
    ext k
    exact hNat k.1 k.2
  · rintro rfl
    exact ⟨isInitialEnergyBalance_energyTrajectory S pC pD,
      isStepEnergyBalance_energyTrajectory S pC pD⟩

/-- Every storage-feasible schedule has stored-energy profile equal to `energyTrajectory S pC pD`.
-/
theorem IsStorageFeasible.eq_energyTrajectory {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (h : IsStorageFeasible S pC pD u e) :
    e = energyTrajectory S pC pD :=
  energyBalance_iff_eq_energyTrajectory.mp ⟨h.initialBalance, h.stepBalance⟩

/-- At the final period `⟨K - 1, _⟩` of a nonempty horizon `0 < K`, `energyTrajectory` sums all
single-period increments across `Fin K`. -/
theorem energyTrajectory_last {K : ℕ} (hK : 0 < K) (S : StorageParams) (pC pD : Fin K → ℝ) :
    energyTrajectory S pC pD ⟨K - 1, by omega⟩ =
      S.eInit + ∑ j : Fin K, stepEnergyDelta S (pC j) (pD j) := by
  have hFilter : Finset.univ.filter (· ≤ (⟨K - 1, by omega⟩ : Fin K)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Fin.le_def]
    change (j : ℕ) ≤ K - 1
    omega
  rw [energyTrajectory_apply, hFilter]

/-- Continuity of `energyTrajectory S` as a map `(Fin K → ℝ) × (Fin K → ℝ) → (Fin K → ℝ)`. -/
theorem continuous_energyTrajectory {K : ℕ} (S : StorageParams) :
    Continuous (fun pq : (Fin K → ℝ) × (Fin K → ℝ) ↦ energyTrajectory S pq.1 pq.2) := by
  refine continuous_pi fun k ↦ ?_
  simp only [energyTrajectory_apply, stepEnergyDelta_def]
  fun_prop

/-- Explicit 48-period witness on `victorianBigBattery 0` demonstrating that the literal printed
constraint `IsLiteralEqTwoFeasible` (repeating `0 ≤ pC k` while omitting `0 ≤ pD k`) permits
simultaneous positive charging and negative discharging (`pC 0 * pD 0 ≠ 0`) while satisfying all
power-limit, intertemporal balance, and energy-capacity constraints. -/
theorem exists_literalEqTwo_not_mutually_exclusive_victorianBigBattery :
    ∃ pC pD u e : Fin 48 → ℝ,
      IsPowerLimitFeasible (victorianBigBattery 0) pC pD u ∧
      IsLiteralEqTwoFeasible pC u ∧
      IsInitialEnergyBalance (victorianBigBattery 0) pC pD e ∧
      IsStepEnergyBalance (victorianBigBattery 0) pC pD e ∧
      IsEnergyBounded (victorianBigBattery 0) e ∧
      0 < pC ⟨0, by decide⟩ ∧ pD ⟨0, by decide⟩ < 0 ∧
      pC ⟨0, by decide⟩ * pD ⟨0, by decide⟩ ≠ 0 := by
  let k0 : Fin 48 := ⟨0, by decide⟩
  let pC : Fin 48 → ℝ := fun k ↦ if k = k0 then 100 else 0
  let pD : Fin 48 → ℝ := fun k ↦ if k = k0 then -100 else 0
  let u : Fin 48 → ℝ := 0
  let e : Fin 48 → ℝ := energyTrajectory (victorianBigBattery 0) pC pD
  refine ⟨pC, pD, u, e, ?_, ?_,
    isInitialEnergyBalance_energyTrajectory _ pC pD,
    isStepEnergyBalance_energyTrajectory _ pC pD, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [pC, pD, u, Pi.zero_apply, victorianBigBattery_pChargeMax,
      victorianBigBattery_pDischargeMax]
    split_ifs <;> norm_num
  · refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ Or.inl rfl, fun k ↦ ?_⟩
    simp only [pC]
    split_ifs <;> norm_num
  · intro k
    have hk0Mem : k0 ∈ Finset.univ.filter (· ≤ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le k⟩
    have hSum : ∑ j ∈ Finset.univ.filter (· ≤ k),
        stepEnergyDelta (victorianBigBattery 0) (pC j) (pD j) =
          stepEnergyDelta (victorianBigBattery 0) 100 (-100) := by
      rw [Finset.sum_eq_single k0]
      · simp [pC, pD]
      · intro j _ hjNe
        simp [pC, pD, hjNe]
      · intro hNotMem
        exact absurd hk0Mem hNotMem
    simp only [e, energyTrajectory_apply, victorianBigBattery_eInit, victorianBigBattery_eMin,
      victorianBigBattery_eMax]
    rw [hSum, stepEnergyDelta_def, victorianBigBattery_eta, victorianBigBattery_kappa]
    norm_num
  · simp [pC, k0]
  · simp [pD, k0]
  · simp [pC, pD, k0]

/-- General horizon-wide energy conservation bound for any admissible storage resource and feasible
schedule: total efficiency-adjusted energy withdrawn by discharging cannot exceed the available
initial stored energy `S.eInit - S.eMin` plus total efficiency-adjusted energy added by charging. -/
theorem sum_pDischarge_le_of_isStorageFeasible {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin K → ℝ} (hS : IsAdmissibleStorage S)
    (hFeas : IsStorageFeasible S pC pD u e) :
    (1 / S.eta) * (S.kappa / 60) * ∑ k : Fin K, pD k ≤
      (S.eInit - S.eMin) + S.eta * (S.kappa / 60) * ∑ k : Fin K, pC k := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    linarith [hS.eMin_le_eInit]
  · have hEq := hFeas.eq_energyTrajectory
    have hMin : S.eMin ≤ energyTrajectory S pC pD ⟨K - 1, by omega⟩ := by
      rw [← hEq]
      exact hFeas.eMin_le ⟨K - 1, by omega⟩
    rw [energyTrajectory_last hK] at hMin
    have hSum : ∑ j : Fin K, stepEnergyDelta S (pC j) (pD j) =
        -(1 / S.eta) * (S.kappa / 60) * ∑ k : Fin K, pD k +
          S.eta * (S.kappa / 60) * ∑ k : Fin K, pC k := by
      calc
        ∑ j : Fin K, stepEnergyDelta S (pC j) (pD j)
            = ∑ j : Fin K, (-(1 / S.eta) * (S.kappa / 60) * pD j +
                S.eta * (S.kappa / 60) * pC j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [stepEnergyDelta_def]
              ring
        _ = ∑ j : Fin K, (-(1 / S.eta) * (S.kappa / 60) * pD j) +
              ∑ j : Fin K, (S.eta * (S.kappa / 60) * pC j) := Finset.sum_add_distrib
        _ = -(1 / S.eta) * (S.kappa / 60) * ∑ k : Fin K, pD k +
              S.eta * (S.kappa / 60) * ∑ k : Fin K, pC k := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    linarith

/-- Round-trip energy conservation inequality: when a storage resource begins at its minimum
stored energy (`S.eInit = S.eMin`), cumulative discharging over any horizon `Fin K` is bounded by
`S.eta ^ 2` times cumulative charging. -/
theorem sum_pDischarge_le_eta_sq_mul_sum_pCharge {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin K → ℝ} (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hFeas : IsStorageFeasible S pC pD u e) :
    ∑ k : Fin K, pD k ≤ S.eta ^ 2 * ∑ k : Fin K, pC k := by
  have hGen := sum_pDischarge_le_of_isStorageFeasible hS hFeas
  rw [hInit, sub_self, zero_add] at hGen
  have hPos : 0 < S.eta * (60 / S.kappa) := by
    have hEta := hS.eta_pos
    have hKap := hS.kappa_pos
    positivity
  have hMul := mul_le_mul_of_nonneg_right hGen hPos.le
  have hEtaNe := hS.eta_ne_zero
  have hKapNe := hS.kappa_ne_zero
  have hLHS : (1 / S.eta) * (S.kappa / 60) * (∑ k : Fin K, pD k) * (S.eta * (60 / S.kappa)) =
      ∑ k : Fin K, pD k := by
    field_simp
  have hRHS : S.eta * (S.kappa / 60) * (∑ k : Fin K, pC k) * (S.eta * (60 / S.kappa)) =
      S.eta ^ 2 * ∑ k : Fin K, pC k := by
    field_simp
  linarith

/-- Single-period charging power is bounded above by the power required to traverse the entire
usable energy capacity `S.eMax - S.eMin` in one interval of duration `S.kappa` minutes. -/
theorem pCharge_le_capacity_swing {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hFeas : IsStorageFeasible S pC pD u e) (k : Fin K) :
    pC k ≤ 60 / (S.eta * S.kappa) * (S.eMax - S.eMin) := by
  have hEta := hS.eta_pos
  have hKap := hS.kappa_pos
  have hSpan : 0 ≤ S.eMax - S.eMin := sub_nonneg.mpr hS.eMin_le_eMax
  rcases mutually_exclusive_of_single_binary hFeas.powerLimit hFeas.binaryPowerNonneg k with
    hc0 | hd0
  · rw [hc0]
    positivity
  · have hStepBound : S.eta * pC k * S.kappa * (1 / 60) ≤ S.eMax - S.eMin := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkPos
      · have hBal := hFeas.initialBalance k hk0
        rw [hd0] at hBal
        linarith [hS.eMin_le_eInit, hFeas.le_eMax k]
      · have hBal := hFeas.stepBalance k hkPos
        rw [hd0] at hBal
        linarith [hFeas.eMin_le ⟨(k : ℕ) - 1, by omega⟩, hFeas.le_eMax k]
    have hFactorPos : 0 < 60 / (S.eta * S.kappa) := by positivity
    have hMul := mul_le_mul_of_nonneg_left hStepBound hFactorPos.le
    have hEtaNe := hS.eta_ne_zero
    have hKapNe := hS.kappa_ne_zero
    have hCancel : 60 / (S.eta * S.kappa) * (S.eta * pC k * S.kappa * (1 / 60)) = pC k := by
      field_simp
    linarith

/-- Single-period discharging power is bounded above by the power delivered when depleting the
entire usable energy capacity `S.eMax - S.eMin` in one interval of duration `S.kappa` minutes. -/
theorem pDischarge_le_capacity_swing {K : ℕ} {S : StorageParams} {pC pD u e : Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hFeas : IsStorageFeasible S pC pD u e) (k : Fin K) :
    pD k ≤ 60 * S.eta / S.kappa * (S.eMax - S.eMin) := by
  have hEta := hS.eta_pos
  have hKap := hS.kappa_pos
  have hSpan : 0 ≤ S.eMax - S.eMin := sub_nonneg.mpr hS.eMin_le_eMax
  rcases mutually_exclusive_of_single_binary hFeas.powerLimit hFeas.binaryPowerNonneg k with
    hc0 | hd0
  · have hStepBound : (1 / S.eta) * pD k * S.kappa * (1 / 60) ≤ S.eMax - S.eMin := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkPos
      · have hBal := hFeas.initialBalance k hk0
        rw [hc0] at hBal
        linarith [hS.eInit_le_eMax, hFeas.eMin_le k]
      · have hBal := hFeas.stepBalance k hkPos
        rw [hc0] at hBal
        linarith [hFeas.le_eMax ⟨(k : ℕ) - 1, by omega⟩, hFeas.eMin_le k]
    have hFactorPos : 0 < 60 * S.eta / S.kappa := by positivity
    have hMul := mul_le_mul_of_nonneg_left hStepBound hFactorPos.le
    have hEtaNe := hS.eta_ne_zero
    have hKapNe := hS.kappa_ne_zero
    have hCancel : 60 * S.eta / S.kappa * ((1 / S.eta) * pD k * S.kappa * (1 / 60)) = pD k := by
      field_simp
    linarith
  · rw [hd0]
    positivity

/-- Power-duration charging bottleneck: if sustaining `S.pChargeMax` for a single interval of
`S.kappa` minutes would store strictly more energy than `S.eMax - S.eMin`, then no feasible
schedule can ever reach `S.pChargeMax` in any period `k`. -/
theorem pCharge_lt_pChargeMax_of_capacity_bottleneck {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin K → ℝ} (hS : IsAdmissibleStorage S)
    (hFeas : IsStorageFeasible S pC pD u e)
    (hCap : S.eMax - S.eMin < S.eta * S.pChargeMax * (S.kappa / 60)) (k : Fin K) :
    pC k < S.pChargeMax := by
  have hSwing := pCharge_le_capacity_swing hS hFeas k
  have hEta := hS.eta_pos
  have hKap := hS.kappa_pos
  have hFactorPos : 0 < 60 / (S.eta * S.kappa) := by positivity
  have hMul := mul_lt_mul_of_pos_left hCap hFactorPos
  have hEtaNe := hS.eta_ne_zero
  have hKapNe := hS.kappa_ne_zero
  have hCancel : 60 / (S.eta * S.kappa) * (S.eta * S.pChargeMax * (S.kappa / 60)) =
      S.pChargeMax := by
    field_simp
  linarith

/-- Power-duration discharging bottleneck: if sustaining `S.pDischargeMax` for a single interval of
`S.kappa` minutes would withdraw strictly more stored energy than `S.eMax - S.eMin`, then no
feasible schedule can ever reach `S.pDischargeMax` in any period `k`. -/
theorem pDischarge_lt_pDischargeMax_of_capacity_bottleneck {K : ℕ} {S : StorageParams}
    {pC pD u e : Fin K → ℝ} (hS : IsAdmissibleStorage S)
    (hFeas : IsStorageFeasible S pC pD u e)
    (hCap : S.eMax - S.eMin < (1 / S.eta) * S.pDischargeMax * (S.kappa / 60)) (k : Fin K) :
    pD k < S.pDischargeMax := by
  have hSwing := pDischarge_le_capacity_swing hS hFeas k
  have hEta := hS.eta_pos
  have hKap := hS.kappa_pos
  have hFactorPos : 0 < 60 * S.eta / S.kappa := by positivity
  have hMul := mul_lt_mul_of_pos_left hCap hFactorPos
  have hEtaNe := hS.eta_ne_zero
  have hKapNe := hS.kappa_ne_zero
  have hCancel : 60 * S.eta / S.kappa * ((1 / S.eta) * S.pDischargeMax * (S.kappa / 60)) =
      S.pDischargeMax := by
    field_simp
  linarith

/-- For the South Australian ESCRI battery (`30` MW power limit, `8` MWh capacity, `30`-minute
periods, `85%` efficiency), no feasible schedule can reach the maximum charging power limit in any
period `k`. -/
theorem escriBattery_pCharge_lt_max {K : ℕ} {eInit : ℝ} {pC pD u e : Fin K → ℝ}
    (h0 : 0 ≤ eInit) (h8 : eInit ≤ 8)
    (hFeas : IsStorageFeasible (escriBattery eInit) pC pD u e) (k : Fin K) :
    pC k < (escriBattery eInit).pChargeMax := by
  refine pCharge_lt_pChargeMax_of_capacity_bottleneck
    (isAdmissibleStorage_escriBattery h0 h8) hFeas ?_ k
  norm_num

/-- For the South Australian ESCRI battery (`30` MW power limit, `8` MWh capacity, `30`-minute
periods, `85%` efficiency), no feasible schedule can reach the maximum discharging power limit in
any period `k`. -/
theorem escriBattery_pDischarge_lt_max {K : ℕ} {eInit : ℝ} {pC pD u e : Fin K → ℝ}
    (h0 : 0 ≤ eInit) (h8 : eInit ≤ 8)
    (hFeas : IsStorageFeasible (escriBattery eInit) pC pD u e) (k : Fin K) :
    pD k < (escriBattery eInit).pDischargeMax := by
  refine pDischarge_lt_pDischargeMax_of_capacity_bottleneck
    (isAdmissibleStorage_escriBattery h0 h8) hFeas ?_ k
  norm_num

/-- For any physically admissible storage resource, remaining completely idle (`pC = 0`, `pD = 0`,
`u = 0`) while holding stored energy constant at `S.eInit` is feasible. -/
theorem isStorageFeasible_idle {K : ℕ} {S : StorageParams} (hS : IsAdmissibleStorage S) :
    IsStorageFeasible S (0 : Fin K → ℝ) 0 0 (fun _ ↦ S.eInit) := by
  have hBal : IsInitialEnergyBalance S 0 0 (fun _ : Fin K ↦ S.eInit) ∧
      IsStepEnergyBalance S 0 0 (fun _ : Fin K ↦ S.eInit) := by
    rw [energyBalance_iff_eq_energyTrajectory]
    ext k
    simp [energyTrajectory_apply]
  refine ⟨fun k ↦ ⟨by simp, ?_⟩,
    ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ Or.inl rfl,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    hBal.1, hBal.2, fun _ ↦ ⟨hS.eMin_le_eInit, hS.eInit_le_eMax⟩⟩
  simp only [Pi.zero_apply, sub_zero, mul_one, zero_sub, Left.neg_nonpos_iff]
  exact hS.pChargeMax_nonneg

/-- The set of storage-feasible schedules `(pC, pD, u, e)` is closed in the product space. -/
theorem isClosed_storageFeasibleSet {K : ℕ} (S : StorageParams) :
    IsClosed {x : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) |
      IsStorageFeasible S x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  have hEq : {x : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) |
      IsStorageFeasible S x.1 x.2.1 x.2.2.1 x.2.2.2} =
      (⋂ k : Fin K, {x | x.2.1 k - S.pDischargeMax * x.2.2.1 k ≤ 0} ∩
        {x | x.1 k - S.pChargeMax * (1 - x.2.2.1 k) ≤ 0}) ∩
      ((⋂ k : Fin K, ({x | x.2.2.1 k = 0} ∪ {x | x.2.2.1 k = 1})) ∩
        (⋂ k : Fin K, {x | 0 ≤ x.1 k} ∩ {x | 0 ≤ x.2.1 k})) ∩
      ({x | x.2.2.2 = energyTrajectory S x.1 x.2.1} ∩
        (⋂ k : Fin K, {x | S.eMin ≤ x.2.2.2 k} ∩ {x | x.2.2.2 k ≤ S.eMax})) := by
    ext x
    simp only [Set.mem_ofPred_eq, isStorageFeasible_iff, isPowerLimitFeasible_iff,
      isBinaryPowerNonneg_iff, UnitCommitment.isBinaryVec_iff, isEnergyBounded_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, forall_and]
    have hBal := @energyBalance_iff_eq_energyTrajectory K S x.1 x.2.1 x.2.2.2
    tauto
  rw [hEq]
  refine (((isClosed_iInter fun k ↦ ?_).inter
      ((isClosed_iInter fun k ↦ ?_).inter (isClosed_iInter fun k ↦ ?_))).inter
    ((isClosed_eq ?_ ?_).inter (isClosed_iInter fun k ↦ ?_)))
  · exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  · exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  · fun_prop
  · exact (continuous_energyTrajectory S).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))
  · exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)

/-- For any admissible storage parameters `S`, the physical storage feasible set is compact. -/
theorem isCompact_storageFeasibleSet {K : ℕ} {S : StorageParams} (hS : IsAdmissibleStorage S) :
    IsCompact {x : (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) |
      IsStorageFeasible S x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  let boxC : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 S.pChargeMax
  let boxD : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 S.pDischargeMax
  let boxU : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  let boxE : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc S.eMin S.eMax
  have hCompactBox : IsCompact (boxC ×ˢ (boxD ×ˢ (boxU ×ˢ boxE))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  refine hCompactBox.of_isClosed_subset (isClosed_storageFeasibleSet S) ?_
  intro x hx
  refine ⟨fun k _ ↦ ⟨hx.pCharge_nonneg k, hx.pCharge_le_max hS.pChargeMax_nonneg k⟩,
    fun k _ ↦ ⟨hx.pDischarge_nonneg k, hx.pDischarge_le_max hS.pDischargeMax_nonneg k⟩,
    fun k _ ↦ (UnitCommitment.isUnitBoxVec_iff _).mp hx.binaryVec.isUnitBoxVec k,
    fun k _ ↦ ⟨hx.eMin_le k, hx.le_eMax k⟩⟩

end Papers.arxiv_2212_00209
