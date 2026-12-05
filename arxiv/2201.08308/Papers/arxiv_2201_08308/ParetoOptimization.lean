module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Shang and Vasilis Friderikos,
"The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets",
arXiv:2201.08308 (v1), https://arxiv.org/abs/2201.08308.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Papers.arxiv_2201_08308.EnergyDelay
public import Papers.arxiv_2201_08308.QoSConstraints

/-!
# Multi-Objective Energy–Delay Scalarization, Pareto Efficiency, and Global Attainment

This module formalizes the joint bandwidth-partitioning and edge-caching bi-objective optimization
problem, normalized weighted-sum scalarization, Pareto efficiency, Geoffrion proper efficiency,
convex-relaxation scalarization completeness, closed-form hyperbolic bandwidth partitioning, and
mixed-integer global minimum attainment from Wen Shang and Vasilis Friderikos,
*The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*,
arXiv:2201.08308v1.

## Main declarations

- **Bi-objective energy–delay map and normalized weighted-sum scalarization**:
  - `Papers.arxiv_2201_08308.energyDelayVec`: two-criterion objective vector `Fin 2 → ℝ` pairing
    `totalEnergyClosedForm` (index `0`) and `aggregatedDelayClosedForm` (index `1`), with raw-rate
    reduction `energyDelayVec_eq_raw_of_mem_relaxedFeasibleSet` and
    `energyDelayVec_eq_raw_of_mem_feasibleSet`.
  - `Papers.arxiv_2201_08308.scalarizedObj`: normalized weighted-sum objective
    $\alpha \delta_e E + (1 - \alpha) \delta_d D$, with endpoint specializations
    `scalarizedObj_zero_alpha` (delay-only, $\alpha = 0$), `scalarizedObj_one_alpha` (energy-only,
    $\alpha = 1$), `scalarizedObj_half_alpha` ($\alpha = 1 / 2$), and multiobjective bridges
    `scalarizedObj_eq_weightedObj` and `scalarizedObj_eq_normalizedWeightedObj`.
- **Pareto optimality, Geoffrion proper efficiency, and convex-relaxation completeness**:
  - `Papers.arxiv_2201_08308.isEfficient_of_isMinOn_scalarizedObj`,
    `Papers.arxiv_2201_08308.mem_paretoSet_of_isMinOn_scalarizedObj`,
    `Papers.arxiv_2201_08308.mem_paretoFront_of_isMinOn_scalarizedObj`, and
    `Papers.arxiv_2201_08308.isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj`: Pareto and
    Geoffrion proper efficiency for scalarized minimizers at $\alpha \in (0, 1)$ over any feasible
    subset $S$ (including both `feasibleSet` and `relaxedFeasibleSet`).
  - `Papers.arxiv_2201_08308.isWeaklyEfficient_of_isMinOn_delayOnly`,
    `Papers.arxiv_2201_08308.isEfficient_of_unique_isMinOn_delayOnly`,
    `Papers.arxiv_2201_08308.isWeaklyEfficient_of_isMinOn_energyOnly`, and
    `Papers.arxiv_2201_08308.isEfficient_of_unique_isMinOn_energyOnly`: weak and unique-minimizer
    Pareto efficiency of the $\alpha = 0$ delay-only and $\alpha = 1$ energy-only baselines.
  - `Papers.arxiv_2201_08308.relaxedFeasibleSet_subset_ioo_of_lt_capacity` and
    `Papers.arxiv_2201_08308.isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha`: interior
    spectrum-split containment $\eta \in (0, 1)$ under $N < K$ and exact necessity-and-sufficiency
    characterization of Geoffrion proper efficiency on `relaxedFeasibleSet` via minimization of
    `scalarizedObj` for $\alpha \in (0, 1)$.
- **Closed-form bandwidth partitioning $\eta^*(x)$ and mixed-integer global attainment**:
  - `Papers.arxiv_2201_08308.accessScalarCoeff`,
    `Papers.arxiv_2201_08308.backhaulScalarCoeff`, and
    `Papers.arxiv_2201_08308.scalarizedObj_eq_decomp`: decomposition of `scalarizedObj` for fixed
    caching placement $x$ into caching energy plus $A / \eta + B_c(x) / (1 - \eta)$.
  - `Papers.arxiv_2201_08308.optEtaUnconstrained`,
    `Papers.arxiv_2201_08308.div_add_div_one_sub_eq_sq_add`,
    `Papers.arxiv_2201_08308.isMinOn_optEtaUnconstrained`,
    `Papers.arxiv_2201_08308.optEtaClamped`,
    `Papers.arxiv_2201_08308.isMinOn_optEtaClamped`, and
    `Papers.arxiv_2201_08308.optEtaForCache`: exact Cauchy–Schwarz square completion and
    closed-form unconstrained and QoS-clamped optimal bandwidth fractions.
  - `Papers.arxiv_2201_08308.exists_isMinOn_scalarizedObj_feasibleSet`,
    `Papers.arxiv_2201_08308.exists_paretoOptimal_scalarizedObj`, and
    `Papers.arxiv_2201_08308.exists_paretoOptimal_concrete_hetnet`: global minimum attainment of
    `scalarizedObj` over the mixed-integer `feasibleSet` for every $\alpha \in [0, 1]$, existence of
    Pareto-efficient and Geoffrion properly efficient solutions for $\alpha \in (0, 1)$, and
    non-vacuity on the concrete 2D Euclidean HetNet with Table I parameters.

## Source correspondence

Source file: `EDPareto.tex` (arXiv:2201.08308v1):

- Section III (`\label{problem}`, lines 190–226), Eq. (13) (`\label{con:objective}`), and Section IV
  (lines 308, 310, 378): `Papers.arxiv_2201_08308.energyDelayVec`,
  `Papers.arxiv_2201_08308.energyDelayVec_eq_raw_of_mem_relaxedFeasibleSet`,
  `Papers.arxiv_2201_08308.energyDelayVec_eq_raw_of_mem_feasibleSet`,
  `Papers.arxiv_2201_08308.scalarizedObj`, `Papers.arxiv_2201_08308.scalarizedObj_zero_alpha`,
  `Papers.arxiv_2201_08308.scalarizedObj_one_alpha`,
  `Papers.arxiv_2201_08308.scalarizedObj_half_alpha`,
  `Papers.arxiv_2201_08308.scalarizedObj_eq_weightedObj`,
  `Papers.arxiv_2201_08308.scalarizedObj_eq_normalizedWeightedObj`.
- Section I (lines 53–57), Section III (`\label{problem}`, lines 191, 220), and Section IV-2
  (line 308): `Papers.arxiv_2201_08308.isEfficient_of_isMinOn_scalarizedObj`,
  `Papers.arxiv_2201_08308.mem_paretoSet_of_isMinOn_scalarizedObj`,
  `Papers.arxiv_2201_08308.mem_paretoFront_of_isMinOn_scalarizedObj`,
  `Papers.arxiv_2201_08308.isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj`,
  `Papers.arxiv_2201_08308.isWeaklyEfficient_of_isMinOn_delayOnly`,
  `Papers.arxiv_2201_08308.isEfficient_of_unique_isMinOn_delayOnly`,
  `Papers.arxiv_2201_08308.isWeaklyEfficient_of_isMinOn_energyOnly`,
  `Papers.arxiv_2201_08308.isEfficient_of_unique_isMinOn_energyOnly`,
  `Papers.arxiv_2201_08308.relaxedFeasibleSet_subset_ioo_of_lt_capacity`,
  `Papers.arxiv_2201_08308.isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha`.
- Section III (`\label{problem}`, Eq. `\label{con:objective}` and Constraints
  `\label{con:a}`–`\label{con:e}`, lines 194–225):
  `Papers.arxiv_2201_08308.accessScalarCoeff`,
  `Papers.arxiv_2201_08308.backhaulScalarCoeff`,
  `Papers.arxiv_2201_08308.scalarizedObj_eq_decomp`,
  `Papers.arxiv_2201_08308.optEtaUnconstrained`,
  `Papers.arxiv_2201_08308.div_add_div_one_sub_eq_sq_add`,
  `Papers.arxiv_2201_08308.isMinOn_optEtaUnconstrained`,
  `Papers.arxiv_2201_08308.optEtaClamped`,
  `Papers.arxiv_2201_08308.isMinOn_optEtaClamped`,
  `Papers.arxiv_2201_08308.optEtaForCache`,
  `Papers.arxiv_2201_08308.exists_isMinOn_scalarizedObj_feasibleSet`,
  `Papers.arxiv_2201_08308.exists_paretoOptimal_scalarizedObj`,
  `Papers.arxiv_2201_08308.exists_paretoOptimal_concrete_hetnet`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_08308

/-! ### 1. Bi-Objective Energy–Delay Map and Normalized Weighted-Sum Scalarization -/

section ScalarizationAndBridges

/-- Bi-objective energy–delay vector map $u = (\eta, x) \mapsto (E(\eta, x), D(\eta, x))$ indexed by
`Fin 2` (`0` for `totalEnergyClosedForm`, `1` for `aggregatedDelayClosedForm`). -/
noncomputable def energyDelayVec {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) : Fin 2 → ℝ :=
  ![totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2,
    aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2]

theorem energyDelayVec_def {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh =
      fun u ↦ ![totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2,
        aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2] :=
  rfl

@[simp, grind =]
theorem energyDelayVec_zero {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh u 0 =
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 :=
  rfl

@[simp, grind =]
theorem energyDelayVec_one {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh u 1 =
      aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 :=
  rfl

/-- On `relaxedFeasibleSet`, under positive system bandwidth, nonnegative user associations,
unit-mass nonnegative file popularities, and positive link SINR/SNR, `energyDelayVec` coincides
pointwise with the raw rate-based vector `![totalEnergy ..., aggregatedDelay ...]`. -/
theorem energyDelayVec_eq_raw_of_mem_relaxedFeasibleSet {B U K N : ℕ}
    {w_ca T Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hu : u ∈ relaxedFeasibleSet N a p sinr snr W γ τ)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh u =
      ![totalEnergy w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2,
        aggregatedDelay Q W a p sinr snr u.1 u.2] := by
  obtain ⟨hrel, _, _, hact, _, _⟩ := mem_relaxedFeasibleSet_iff.mp hu
  obtain ⟨hη0, hη1⟩ := isBandwidthActive_iff.mp hact
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, energyDelayVec_zero, Matrix.cons_val_zero]
    exact (totalEnergy_eq_totalEnergyClosedForm hη0 hη1 hW ha hp_nonneg hp_sum
      hsinr hsnr hrel.le_one).symm
  · simp only [Fin.mk_one, energyDelayVec_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (aggregatedDelay_eq_aggregatedDelayClosedForm hη0 hη1 hW ha hp_nonneg hp_sum
      hsinr hsnr hrel.le_one).symm

/-- On the mixed-integer `feasibleSet`, `energyDelayVec` coincides with
`![totalEnergy ..., aggregatedDelay ...]` under positive bandwidth, nonnegative associations,
unit-mass nonnegative popularities, and positive link SINR/SNR. -/
theorem energyDelayVec_eq_raw_of_mem_feasibleSet {B U K N : ℕ}
    {w_ca T Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hu : u ∈ feasibleSet N a p sinr snr W γ τ)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh u =
      ![totalEnergy w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2,
        aggregatedDelay Q W a p sinr snr u.1 u.2] :=
  energyDelayVec_eq_raw_of_mem_relaxedFeasibleSet (feasibleSet_subset_relaxedFeasibleSet hu)
    hW ha hp_nonneg hp_sum hsinr hsnr

/-- Normalized weighted-sum scalarized objective
$\alpha \delta_e E(\eta, x) + (1 - \alpha) \delta_d D(\eta, x)$ combining closed-form total energy
consumption and aggregated delivery delay with preference coefficient $\alpha$ and magnitude
normalization factors $\delta_e, \delta_d$. -/
noncomputable def scalarizedObj {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) : ℝ :=
  α * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
    (1 - α) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2

theorem scalarizedObj_def {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh =
      fun u ↦ α * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
        (1 - α) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 :=
  rfl

@[simp, grind =]
theorem scalarizedObj_apply {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      α * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
        (1 - α) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 :=
  rfl

/-- At preference coefficient $\alpha = 0$, `scalarizedObj` reduces to the delay-only objective
$\delta_d D(\eta, x)$. -/
@[simp high]
theorem scalarizedObj_zero_alpha {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 := by
  rw [scalarizedObj_apply]
  ring

/-- At preference coefficient $\alpha = 1$, `scalarizedObj` reduces to the energy-only objective
$\delta_e E(\eta, x)$. -/
@[simp high]
theorem scalarizedObj_one_alpha {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj 1 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 := by
  rw [scalarizedObj_apply]
  ring

/-- At equal preference $\alpha = 1 / 2$, `scalarizedObj` equals half the normalized sum
$\frac{1}{2}(\delta_e E(\eta, x) + \delta_d D(\eta, x))$. -/
theorem scalarizedObj_half_alpha {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      (1 / 2) * (δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
        δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2) := by
  rw [scalarizedObj_apply]
  ring

/-- Bridge identifying `scalarizedObj` with `Multiobjective.weightedObj` applied to `energyDelayVec`
with effective weight vector `![α * δ_e, (1 - α) * δ_d]`. -/
theorem scalarizedObj_eq_weightedObj {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      Multiobjective.weightedObj ![α * δ_e, (1 - α) * δ_d]
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) u := by
  rw [scalarizedObj_apply, Multiobjective.weightedObj_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    energyDelayVec_zero, energyDelayVec_one]

/-- Bridge identifying `scalarizedObj` with `Multiobjective.normalizedWeightedObj` applied to
`energyDelayVec` with preference weights `![α, 1 - α]` and scale normalizers `![δ_e⁻¹, δ_d⁻¹]`. -/
theorem scalarizedObj_eq_normalizedWeightedObj {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      Multiobjective.normalizedWeightedObj ![α, 1 - α] ![δ_e⁻¹, δ_d⁻¹]
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) u := by
  rw [scalarizedObj_apply, Multiobjective.normalizedWeightedObj_fin_two,
    energyDelayVec_zero, energyDelayVec_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_inv_eq_mul]
  ring

end ScalarizationAndBridges

/-! ### 2. Pareto Optimality, Geoffrion Proper Efficiency, and Convex-Relaxation Completeness -/

section ParetoAndGeoffrion

private lemma effective_weights_pos {α δ_e δ_d : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hδe : 0 < δ_e) (hδd : 0 < δ_d) :
    ∀ i : Fin 2, 0 < (![α * δ_e, (1 - α) * δ_d] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact mul_pos hα.1 hδe
  · exact mul_pos (sub_pos.mpr hα.2) hδd

private lemma scalarizedObj_fun_eq_weightedObj {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh =
      Multiobjective.weightedObj ![α * δ_e, (1 - α) * δ_d]
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) :=
  funext (scalarizedObj_eq_weightedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)

/-- For $\alpha \in (0, 1)$ and strictly positive normalization factors $\delta_e, \delta_d > 0$,
any minimizer of `scalarizedObj` over an arbitrary decision subset $S$ (such as `feasibleSet` or
`relaxedFeasibleSet`) is Pareto efficient for `energyDelayVec` on $S$. -/
theorem isEfficient_of_isMinOn_scalarizedObj {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    Multiobjective.IsEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj huStar
    (effective_weights_pos hα hδe hδd) hmin

/-- For $\alpha \in (0, 1)$ and $\delta_e, \delta_d > 0$, any minimizer of `scalarizedObj` on $S$
belongs to the Pareto set `Multiobjective.paretoSet S (energyDelayVec ...)`. -/
theorem mem_paretoSet_of_isMinOn_scalarizedObj {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    uStar ∈ Multiobjective.paretoSet S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) := by
  rw [Multiobjective.mem_paretoSet_iff]
  exact isEfficient_of_isMinOn_scalarizedObj hα hδe hδd huStar hmin

/-- For $\alpha \in (0, 1)$ and $\delta_e, \delta_d > 0$, the objective image `energyDelayVec uStar`
of any minimizer of `scalarizedObj` on $S$ lies on `Multiobjective.paretoFront S`. -/
theorem mem_paretoFront_of_isMinOn_scalarizedObj {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh uStar ∈
      Multiobjective.paretoFront S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) := by
  rw [Multiobjective.mem_paretoFront_iff]
  exact ⟨uStar, isEfficient_of_isMinOn_scalarizedObj hα hδe hδd huStar hmin, rfl⟩

/-- For $\alpha \in (0, 1)$ and $\delta_e, \delta_d > 0$, any minimizer of `scalarizedObj` on $S$ is
Geoffrion properly efficient (bounded energy–delay marginal trade-off ratio) without requiring
convexity of $S$. -/
theorem isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    Multiobjective.IsGeoffrionProperlyEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin
  exact Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj huStar
    (effective_weights_pos hα hδe hδd) hmin

/-- Every feasible minimizer of the $\alpha = 0$ delay-only objective ($\delta_d > 0$) is weakly
Pareto efficient for `energyDelayVec`. -/
theorem isWeaklyEfficient_of_isMinOn_delayOnly {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hδd : 0 < δ_d) (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    Multiobjective.IsWeaklyEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj huStar ?_ ⟨1, ?_⟩ hmin
  · intro i
    fin_cases i
    · simp
    · simp [hδd.le]
  · simp [hδd]

/-- A unique feasible minimizer of the $\alpha = 0$ delay-only objective ($\delta_d \ge 0$) is
Pareto efficient for `energyDelayVec`. -/
theorem isEfficient_of_unique_isMinOn_delayOnly {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hδd : 0 ≤ δ_d) (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar)
    (huniq : ∀ u ∈ S,
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u → u = uStar) :
    Multiobjective.IsEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin huniq
  refine Multiobjective.isEfficient_of_unique_isMinOn_weightedObj huStar ?_ hmin huniq
  intro i
  fin_cases i
  · simp
  · simp [hδd]

/-- Every feasible minimizer of the $\alpha = 1$ energy-only objective ($\delta_e > 0$) is weakly
Pareto efficient for `energyDelayVec`. -/
theorem isWeaklyEfficient_of_isMinOn_energyOnly {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hδe : 0 < δ_e) (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj 1 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar) :
    Multiobjective.IsWeaklyEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj huStar ?_ ⟨0, ?_⟩ hmin
  · intro i
    fin_cases i
    · simp [hδe.le]
    · simp
  · simp [hδe]

/-- A unique feasible minimizer of the $\alpha = 1$ energy-only objective ($\delta_e \ge 0$) is
Pareto efficient for `energyDelayVec`. -/
theorem isEfficient_of_unique_isMinOn_energyOnly {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hδe : 0 ≤ δ_e) (huStar : uStar ∈ S)
    (hmin : IsMinOn (scalarizedObj 1 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar)
    (huniq : ∀ u ∈ S,
      IsMinOn (scalarizedObj 1 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u → u = uStar) :
    Multiobjective.IsEfficient S
      (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  rw [scalarizedObj_fun_eq_weightedObj] at hmin huniq
  refine Multiobjective.isEfficient_of_unique_isMinOn_weightedObj huStar ?_ hmin huniq
  intro i
  fin_cases i
  · simp [hδe]
  · simp

/-- When per-SBS cache storage capacity is strictly smaller than the catalog size ($N < K$), every
file has positive popularity ($p_m > 0$), user associations are nonnegative, and at least one user
associates with an SBS ($j_0 \ne 0$ with $a_{i_0 j_0} > 0$), every point in `relaxedFeasibleSet` has
an interior spectrum split $\eta \in (0, 1)$. -/
theorem relaxedFeasibleSet_subset_ioo_of_lt_capacity {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (hNK : N < K) (ha_pos : ∃ i, ∃ j ≠ 0, 0 < a i j)
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 < p m) :
    relaxedFeasibleSet N a p sinr snr W γ τ ⊆
      {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1} := by
  intro u hu
  obtain ⟨hrel, hcap, _, hact, _, _⟩ := mem_relaxedFeasibleSet_iff.mp hu
  obtain ⟨hact0, hact1⟩ := isBandwidthActive_iff.mp hact
  obtain ⟨i₀, j₀, hj₀, hai₀j₀⟩ := ha_pos
  refine ⟨hact0 i₀ j₀ hai₀j₀, hact1 j₀ hj₀ ?_⟩
  have hsum_miss : 0 < ∑ m : Fin K, (1 - u.2 j₀ m) := by
    have hsub : ∑ m : Fin K, (1 - u.2 j₀ m) = (K : ℝ) - ∑ m : Fin K, u.2 j₀ m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hcap_j₀ : ∑ m : Fin K, u.2 j₀ m ≤ (N : ℝ) := isCapacityFeasible_iff.mp hcap j₀ hj₀
    have hNK_real : (N : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hNK
    linarith
  have hex_m : ∃ m₀ : Fin K, 0 < 1 - u.2 j₀ m₀ := by
    by_contra! hall
    have hle0 : ∑ m : Fin K, (1 - u.2 j₀ m) ≤ 0 :=
      Finset.sum_nonpos fun m _ ↦ hall m
    linarith
  obtain ⟨m₀, hm₀⟩ := hex_m
  rw [backhaulTrafficLoad_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (sub_nonneg.mpr (hrel.le_one j₀ m))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp m).le (ha i j₀)))
    ⟨m₀, Finset.mem_univ m₀, mul_pos hm₀ ?_⟩
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp m₀).le (ha i j₀))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hp m₀) hai₀j₀⟩

/-- **Convex-relaxation Geoffrion scalarization completeness**: under positive normalization factors
$\delta_e, \delta_d > 0$, nonnegative file size, positive bandwidth, nonnegative user associations
with at least one active SBS association, strictly positive file popularities, positive link
SINR/SNR, nonnegative transmit powers, and $N < K$, a feasible point
$u^* \in \mathrm{relaxedFeasibleSet}$ is Geoffrion properly efficient for `energyDelayVec` if and
only if it minimizes `scalarizedObj` on `relaxedFeasibleSet` for some $\alpha \in (0, 1)$. -/
theorem isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha {B U K N : ℕ}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hδe : 0 < δ_e) (hδd : 0 < δ_d) (hQ : 0 ≤ Q) (hW : 0 < W)
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 < p m)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 ≤ P_ue i j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j)
    (hNK : N < K) (ha_pos : ∃ i, ∃ j ≠ 0, 0 < a i j)
    (huStar : uStar ∈ relaxedFeasibleSet N a p sinr snr W γ τ) :
    Multiobjective.IsGeoffrionProperlyEfficient
        (relaxedFeasibleSet N a p sinr snr W γ τ)
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1,
        IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
          (relaxedFeasibleSet N a p sinr snr W γ τ) uStar := by
  let S := relaxedFeasibleSet N a p sinr snr W γ τ
  constructor
  · intro hG
    have hS_conv : Convex ℝ S :=
      convex_relaxedFeasibleSet N hW ha (fun m ↦ (hp m).le) hsnr
    have hS_sub : S ⊆ {u | u.1 ∈ Set.Ioo (0 : ℝ) 1} :=
      relaxedFeasibleSet_subset_ioo_of_lt_capacity hNK ha_pos ha hp
    have hJ_conv : ∀ k : Fin 2, ConvexOn ℝ S
        (fun u ↦ energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh u k) := by
      intro k
      fin_cases k
      · simpa only [Fin.zero_eta, energyDelayVec_zero] using
          (convexOn_totalEnergyClosedForm hQ hW ha hsinr hsnr hP_ue hP_bh).subset hS_sub hS_conv
      · simpa only [Fin.mk_one, energyDelayVec_one] using
          (convexOn_aggregatedDelayClosedForm hQ hW ha hsinr hsnr).subset hS_sub hS_conv
    obtain ⟨w, hw, hmin⟩ :=
      Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient
        hS_conv hJ_conv hG
    have hw0 : 0 < w 0 / δ_e := div_pos (hw 0) hδe
    have hw1 : 0 < w 1 / δ_d := div_pos (hw 1) hδd
    let s : ℝ := w 0 / δ_e + w 1 / δ_d
    have hs : 0 < s := add_pos hw0 hw1
    let α : ℝ := (w 0 / δ_e) / s
    have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hw0 hs, (div_lt_one hs).mpr (by dsimp [s]; linarith)⟩
    have hw_eq : (![α * δ_e, (1 - α) * δ_d] : Fin 2 → ℝ) = fun i ↦ s⁻¹ * w i := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, α]
        field_simp [hδe.ne', hs.ne']
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1α : 1 - α = (w 1 / δ_d) / s := by
          dsimp only [α]
          rw [one_sub_div hs.ne']
          dsimp only [s]
          ring
        rw [h1α]
        field_simp [hδd.ne', hs.ne']
    refine ⟨α, hα_mem, ?_⟩
    rw [scalarizedObj_fun_eq_weightedObj, hw_eq]
    exact (Multiobjective.isMinOn_weightedObj_smul_iff (inv_pos.mpr hs)).mpr hmin
  · rintro ⟨α, hα, hmin⟩
    exact isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj hα hδe hδd huStar hmin

end ParetoAndGeoffrion

/-! ### 3. Closed-Form Bandwidth Partitioning and Mixed-Integer Global Attainment -/

section BandwidthPartitioningAndAttainment

/-- Scalarized access-link bandwidth numerator coefficient
$A = \sum_{j \in \mathcal{B}} \sum_{i \in \mathcal{U}}
(\alpha \delta_e P_{ij}^t + (1 - \alpha)\delta_d)
\frac{Q \sum_{i'} a_{i'j}}{W \log_2(1 + \mathrm{SINR}_{ij})} a_{ij}$ multiplying $\eta^{-1}$ in
`scalarizedObj`. -/
noncomputable def accessScalarCoeff {B U : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (sinr : Fin U → Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) : ℝ :=
  ∑ j : Fin (B + 1), ∑ i : Fin U,
    (α * δ_e * P_ue i j + (1 - α) * δ_d) *
      ((Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j)

theorem accessScalarCoeff_def {B U : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (sinr : Fin U → Fin (B + 1) → ℝ) :
    accessScalarCoeff α δ_e δ_d Q W a sinr =
      fun P_ue ↦ ∑ j : Fin (B + 1), ∑ i : Fin U,
        (α * δ_e * P_ue i j + (1 - α) * δ_d) *
          ((Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j) :=
  rfl

@[simp, grind =]
theorem accessScalarCoeff_apply {B U : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (sinr : Fin U → Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) :
    accessScalarCoeff α δ_e δ_d Q W a sinr P_ue =
      ∑ j : Fin (B + 1), ∑ i : Fin U,
        (α * δ_e * P_ue i j + (1 - α) * δ_d) *
          ((Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j) :=
  rfl

/-- Nonnegativity of `accessScalarCoeff` under $\alpha \in [0, 1]$ and nonnegative physical and
normalization parameters. -/
theorem accessScalarCoeff_nonneg {B U : ℕ} {α δ_e δ_d Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 ≤ δ_e) (hδd : 0 ≤ δ_d)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (ha : ∀ i j, 0 ≤ a i j)
    (hsinr : ∀ i j, 0 ≤ sinr i j) (hP_ue : ∀ i j, 0 ≤ P_ue i j) :
    0 ≤ accessScalarCoeff α δ_e δ_d Q W a sinr P_ue := by
  rw [accessScalarCoeff_apply]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
  have hlog : 0 ≤ Real.logb 2 (1 + sinr i j) :=
    Real.logb_nonneg one_lt_two (by linarith [hsinr i j])
  have haij : 0 ≤ a i j := ha i j
  have hPij : 0 ≤ P_ue i j := hP_ue i j
  positivity

private lemma convex_weight_combo_pos {α δ_e δ_d P : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδe : 0 < δ_e) (hδd : 0 < δ_d) (hP : 0 < P) :
    0 < α * δ_e * P + (1 - α) * δ_d := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · simp [hδd]
  · have h1 : 0 < α * δ_e * P := mul_pos (mul_pos hα_pos hδe) hP
    have h2 : 0 ≤ (1 - α) * δ_d := mul_nonneg (sub_nonneg.mpr hα.2) hδd.le
    linarith

/-- Strict positivity of `accessScalarCoeff` when $\alpha \in [0, 1]$,
$\delta_e, \delta_d, Q, W > 0$, link SINRs and transmit powers are positive, associations are
nonnegative, and at least one active association $a_{i_0 j_0} > 0$ exists. -/
theorem accessScalarCoeff_pos {B U : ℕ} {α δ_e δ_d Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hQ : 0 < Q) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (ha_pos : ∃ i j, 0 < a i j)
    (hsinr : ∀ i j, 0 < sinr i j) (hP_ue : ∀ i j, 0 < P_ue i j) :
    0 < accessScalarCoeff α δ_e δ_d Q W a sinr P_ue := by
  obtain ⟨i₀, j₀, hai₀j₀⟩ := ha_pos
  rw [accessScalarCoeff_apply]
  refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
  · have hw := (convex_weight_combo_pos hα hδe hδd (hP_ue i j)).le
    have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
    have hlog : 0 ≤ Real.logb 2 (1 + sinr i j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsinr i j])
    have haij : 0 ≤ a i j := ha i j
    positivity
  · have hw := (convex_weight_combo_pos hα hδe hδd (hP_ue i j₀)).le
    have hsum : 0 ≤ ∑ i' : Fin U, a i' j₀ := Finset.sum_nonneg fun i' _ ↦ ha i' j₀
    have hlog : 0 ≤ Real.logb 2 (1 + sinr i j₀) :=
      Real.logb_nonneg one_lt_two (by linarith [hsinr i j₀])
    have haij : 0 ≤ a i j₀ := ha i j₀
    positivity
  · have hw := convex_weight_combo_pos hα hδe hδd (hP_ue i₀ j₀)
    have hsum : 0 < ∑ i' : Fin U, a i' j₀ :=
      Finset.sum_pos' (fun i' _ ↦ ha i' j₀) ⟨i₀, Finset.mem_univ i₀, hai₀j₀⟩
    have hlog : 0 < Real.logb 2 (1 + sinr i₀ j₀) :=
      Real.logb_pos one_lt_two (by linarith [hsinr i₀ j₀])
    positivity

/-- Scalarized wireless backhaul bandwidth numerator coefficient
$B_c(x) = \sum_{j \in \mathcal{B} \setminus \{0\}} (\alpha \delta_e P_{j0}^t + (1 - \alpha)\delta_d)
\frac{Q B (\mathrm{backhaulTrafficLoad}(x)_j)^2}{W \log_2(1 + \mathrm{SNR}_{j0})}$ multiplying
$(1 - \eta)^{-1}$ in `scalarizedObj`. -/
noncomputable def backhaulScalarCoeff {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  ∑ j ∈ sbsFinset B,
    (α * δ_e * P_bh j + (1 - α) * δ_d) *
      (Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
        (W * Real.logb 2 (1 + snr j)))

theorem backhaulScalarCoeff_def {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) :
    backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh =
      fun x ↦ ∑ j ∈ sbsFinset B,
        (α * δ_e * P_bh j + (1 - α) * δ_d) *
          (Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            (W * Real.logb 2 (1 + snr j))) :=
  rfl

@[simp, grind =]
theorem backhaulScalarCoeff_apply {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x =
      ∑ j ∈ sbsFinset B,
        (α * δ_e * P_bh j + (1 - α) * δ_d) *
          (Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            (W * Real.logb 2 (1 + snr j))) :=
  rfl

/-- Nonnegativity of `backhaulScalarCoeff` under $\alpha \in [0, 1]$ and nonnegative physical and
normalization parameters. -/
theorem backhaulScalarCoeff_nonneg {B U K : ℕ} {α δ_e δ_d Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {snr : Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {x : Fin (B + 1) → Fin K → ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 ≤ δ_e) (hδd : 0 ≤ δ_d)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hsnr : ∀ j ≠ 0, 0 ≤ snr j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j) :
    0 ≤ backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x := by
  rw [backhaulScalarCoeff_apply]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjne : j ≠ 0 := mem_sbsFinset_iff.mp hj
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
    Real.logb_nonneg one_lt_two (by linarith [hsnr j hjne])
  have hPj : 0 ≤ P_bh j := hP_bh j hjne
  positivity

private lemma backhaulScalarCoeff_eq_zero_of_zero_load {B U K : ℕ}
    (α δ_e δ_d Q W : ℝ) (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    {x : Fin (B + 1) → Fin K → ℝ}
    (hzero : ∀ j ≠ 0, backhaulTrafficLoad a p x j = 0) :
    backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x = 0 := by
  rw [backhaulScalarCoeff_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hzero j (mem_sbsFinset_iff.mp hj)]
  simp

private lemma backhaulScalarCoeff_pos_of_pos_load {B U K : ℕ}
    {α δ_e δ_d Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {snr : Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {x : Fin (B + 1) → Fin K → ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hQ : 0 < Q) (hW : 0 < W)
    (hsnr : ∀ j ≠ 0, 0 < snr j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hload : ∃ j ≠ 0, 0 < backhaulTrafficLoad a p x j) :
    0 < backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x := by
  obtain ⟨j₀, hj₀, hL₀⟩ := hload
  have hj₀_mem : j₀ ∈ sbsFinset B := mem_sbsFinset_iff.mpr hj₀
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (sbsFinset_nonempty_iff.mp ⟨j₀, hj₀_mem⟩)
  rw [backhaulScalarCoeff_apply]
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₀, hj₀_mem, ?_⟩
  · have hjne : j ≠ 0 := mem_sbsFinset_iff.mp hj
    have hw := (convex_weight_combo_pos hα hδe hδd (hP_bh j hjne)).le
    have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsnr j hjne])
    positivity
  · have hw := convex_weight_combo_pos hα hδe hδd (hP_bh j₀ hj₀)
    have hlog : 0 < Real.logb 2 (1 + snr j₀) :=
      Real.logb_pos one_lt_two (by linarith [hsnr j₀ hj₀])
    positivity

/-- **Exact $\eta$-decomposition of `scalarizedObj`**: for any caching placement $x$ and spectrum
fraction $\eta$, `scalarizedObj` separates into caching energy plus the 1D hyperbolic bandwidth
subproblem $A / \eta + B_c(x) / (1 - \eta)$. -/
theorem scalarizedObj_eq_decomp {B U K : ℕ} (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, x) =
      α * δ_e * cachingEnergy w_ca T Q x +
        accessScalarCoeff α δ_e δ_d Q W a sinr P_ue / η +
        backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x / (1 - η) := by
  rw [scalarizedObj_apply, totalEnergyClosedForm_apply, aggregatedDelayClosedForm_apply,
    cachingEnergy_apply, accessScalarCoeff_apply, backhaulScalarCoeff_apply]
  have hce : ∑ j ∈ sbsFinset B, sbsCachingEnergy w_ca T Q x j =
      ∑ j ∈ sbsFinset B, ∑ m : Fin K, w_ca * x j m * T * Q :=
    Finset.sum_congr rfl fun j _ ↦ sbsCachingEnergy_apply w_ca T Q x j
  have hload_comm : ∀ j : Fin (B + 1),
      (∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - x j m)) = backhaulTrafficLoad a p x j := by
    intro j
    rw [backhaulTrafficLoad_apply]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simp_rw [hce, hload_comm]
  have hac :
      α * δ_e * (∑ j : Fin (B + 1), ∑ i : Fin U,
          P_ue i j * ((Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j)) +
        (1 - α) * δ_d * (∑ j : Fin (B + 1), ∑ i : Fin U,
          (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j) =
      (∑ j : Fin (B + 1), ∑ i : Fin U,
        (α * δ_e * P_ue i j + (1 - α) * δ_d) *
          ((Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j)) / η := by
    rw [Finset.sum_div]
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hbh :
      α * δ_e * (∑ j ∈ sbsFinset B,
          P_bh j * (Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            ((1 - η) * W * Real.logb 2 (1 + snr j)))) +
        (1 - α) * δ_d * (∑ j ∈ sbsFinset B,
          Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            ((1 - η) * W * Real.logb 2 (1 + snr j))) =
      (∑ j ∈ sbsFinset B,
        (α * δ_e * P_bh j + (1 - α) * δ_d) *
          (Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            (W * Real.logb 2 (1 + snr j)))) / (1 - η) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  linarith

/-- Unconstrained closed-form optimal bandwidth split $\eta^* = \sqrt{A} / (\sqrt{A} + \sqrt{B_c})$
for the 1D hyperbolic objective $A / \eta + B_c / (1 - \eta)$ on $(0, 1)$. -/
noncomputable def optEtaUnconstrained (A B_c : ℝ) : ℝ :=
  √A / (√A + √B_c)

theorem optEtaUnconstrained_def : optEtaUnconstrained = fun A B_c ↦ √A / (√A + √B_c) :=
  rfl

@[simp, grind =]
theorem optEtaUnconstrained_apply (A B_c : ℝ) :
    optEtaUnconstrained A B_c = √A / (√A + √B_c) :=
  rfl

/-- When both access and backhaul coefficients are strictly positive ($A > 0$, $B_c > 0$),
`optEtaUnconstrained A B_c` lies strictly in $(0, 1)$. -/
theorem optEtaUnconstrained_mem_Ioo {A B_c : ℝ} (hA : 0 < A) (hB : 0 < B_c) :
    optEtaUnconstrained A B_c ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [optEtaUnconstrained_apply]
  have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsqB : 0 < √B_c := Real.sqrt_pos.mpr hB
  exact ⟨div_pos hsqA (add_pos hsqA hsqB), (div_lt_one (add_pos hsqA hsqB)).mpr (by linarith)⟩

/-- When $A > 0$ and the wireless backhaul load vanishes ($B_c = 0$), `optEtaUnconstrained A 0`
allocates the full spectrum $1$ to access links. -/
@[simp high]
theorem optEtaUnconstrained_zero_right {A : ℝ} (hA : 0 < A) :
    optEtaUnconstrained A 0 = 1 := by
  rw [optEtaUnconstrained_apply, Real.sqrt_zero, add_zero,
    div_self (Real.sqrt_pos.mpr hA).ne']

/-- **Cauchy–Schwarz / Sedrakyan square-completion identity** for the hyperbolic bandwidth objective
on $\eta \in (0, 1)$ with $A, B_c \ge 0$:
$A / \eta + B_c / (1 - \eta) = (\sqrt{A} + \sqrt{B_c})^2 +
(\sqrt{A}(1 - \eta) - \sqrt{B_c}\eta)^2 / (\eta (1 - \eta))$. -/
theorem div_add_div_one_sub_eq_sq_add {A B_c η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B_c) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    A / η + B_c / (1 - η) =
      (√A + √B_c) ^ 2 + (√A * (1 - η) - √B_c * η) ^ 2 / (η * (1 - η)) := by
  have hη0 : η ≠ 0 := hη.1.ne'
  have hη1 : 1 - η ≠ 0 := (sub_pos.mpr hη.2).ne'
  conv_lhs => rw [← Real.sq_sqrt hA, ← Real.sq_sqrt hB]
  field_simp [hη0, hη1]
  ring

/-- At $\eta = \mathrm{optEtaUnconstrained}\,A\,B_c$ ($A > 0, B_c > 0$), the hyperbolic objective
attains $(\sqrt{A} + \sqrt{B_c})^2$. -/
theorem eval_optEtaUnconstrained {A B_c : ℝ} (hA : 0 < A) (hB : 0 < B_c) :
    A / optEtaUnconstrained A B_c + B_c / (1 - optEtaUnconstrained A B_c) =
      (√A + √B_c) ^ 2 := by
  have hmem := optEtaUnconstrained_mem_Ioo hA hB
  rw [div_add_div_one_sub_eq_sq_add hA.le hB.le hmem]
  have hden : √A + √B_c ≠ 0 := (add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)).ne'
  have hzero : √A * (1 - optEtaUnconstrained A B_c) - √B_c * optEtaUnconstrained A B_c = 0 := by
    rw [optEtaUnconstrained_apply]
    field_simp [hden]
    ring
  rw [hzero, zero_pow two_ne_zero, zero_div, add_zero]

/-- For $A > 0$ and $B_c > 0$, `optEtaUnconstrained A B_c` is the global minimizer of
$\eta \mapsto A / \eta + B_c / (1 - \eta)$ on $(0, 1)$, and is the unique minimizer on $(0, 1)$. -/
theorem isMinOn_optEtaUnconstrained {A B_c : ℝ} (hA : 0 < A) (hB : 0 < B_c) :
    IsMinOn (fun η ↦ A / η + B_c / (1 - η)) (Set.Ioo (0 : ℝ) 1) (optEtaUnconstrained A B_c) ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) 1,
        A / η + B_c / (1 - η) ≤ (√A + √B_c) ^ 2 → η = optEtaUnconstrained A B_c := by
  refine ⟨fun η hη ↦ ?_, fun η hη hle ↦ ?_⟩
  · change A / optEtaUnconstrained A B_c + B_c / (1 - optEtaUnconstrained A B_c) ≤
      A / η + B_c / (1 - η)
    rw [eval_optEtaUnconstrained hA hB, div_add_div_one_sub_eq_sq_add hA.le hB.le hη]
    have hη1 : 0 < 1 - η := sub_pos.mpr hη.2
    have hη0 : 0 < η := hη.1
    have hnonneg : 0 ≤ (√A * (1 - η) - √B_c * η) ^ 2 / (η * (1 - η)) := by positivity
    linarith
  · rw [div_add_div_one_sub_eq_sq_add hA.le hB.le hη] at hle
    have hden_pos : 0 < η * (1 - η) := mul_pos hη.1 (sub_pos.mpr hη.2)
    have hsq_nonneg : 0 ≤ (√A * (1 - η) - √B_c * η) ^ 2 := sq_nonneg _
    have hdiv_le : (√A * (1 - η) - √B_c * η) ^ 2 / (η * (1 - η)) ≤ 0 := by linarith
    have hdiv_eq : (√A * (1 - η) - √B_c * η) ^ 2 / (η * (1 - η)) = 0 :=
      le_antisymm hdiv_le (div_nonneg hsq_nonneg hden_pos.le)
    have hnum_zero : √A * (1 - η) - √B_c * η = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv_eq).resolve_right hden_pos.ne')
    have hsum_pos : 0 < √A + √B_c := add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
    rw [optEtaUnconstrained_apply, eq_div_iff hsum_pos.ne']
    linarith

/-- Closed-form QoS-clamped optimal bandwidth split
$\min(\eta_{\mathrm{hi}}, \max(\eta_{\mathrm{lo}}, \mathrm{optEtaUnconstrained}\,A\,B_c))$ on a
closed interval $[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$. -/
noncomputable def optEtaClamped (η_lo η_hi A B_c : ℝ) : ℝ :=
  min η_hi (max η_lo (optEtaUnconstrained A B_c))

theorem optEtaClamped_def (η_lo η_hi : ℝ) :
    optEtaClamped η_lo η_hi =
      fun A B_c ↦ min η_hi (max η_lo (optEtaUnconstrained A B_c)) :=
  rfl

@[simp, grind =]
theorem optEtaClamped_apply (η_lo η_hi A B_c : ℝ) :
    optEtaClamped η_lo η_hi A B_c = min η_hi (max η_lo (optEtaUnconstrained A B_c)) :=
  rfl

/-- Whenever $\eta_{\mathrm{lo}} \le \eta_{\mathrm{hi}}$, `optEtaClamped η_lo η_hi A B_c` lies in
$[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$. -/
theorem optEtaClamped_mem_Icc {η_lo η_hi A B_c : ℝ} (hlo_hi : η_lo ≤ η_hi) :
    optEtaClamped η_lo η_hi A B_c ∈ Set.Icc η_lo η_hi := by
  rw [optEtaClamped_apply, Set.mem_Icc]
  exact ⟨le_min hlo_hi (le_max_left _ _), min_le_left _ _⟩

private lemma hyperbolic_sub_eq {A B_c η₁ η₂ : ℝ}
    (hη₁ : η₁ ∈ Set.Ioo (0 : ℝ) 1) (hη₂ : η₂ ∈ Set.Ioo (0 : ℝ) 1) :
    (A / η₂ + B_c / (1 - η₂)) - (A / η₁ + B_c / (1 - η₁)) =
      (η₂ - η₁) * (B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂)) /
        (η₁ * η₂ * (1 - η₁) * (1 - η₂)) := by
  have h10 : η₁ ≠ 0 := hη₁.1.ne'
  have h20 : η₂ ≠ 0 := hη₂.1.ne'
  have h11 : 1 - η₁ ≠ 0 := (sub_pos.mpr hη₁.2).ne'
  have h21 : 1 - η₂ ≠ 0 := (sub_pos.mpr hη₂.2).ne'
  field_simp [h10, h20, h11, h21]
  ring

private lemma le_optEtaUnconstrained_iff {A B_c η : ℝ} (hA : 0 < A) (hB : 0 < B_c) :
    η ≤ optEtaUnconstrained A B_c ↔ √B_c * η ≤ √A * (1 - η) := by
  have hsum : 0 < √A + √B_c := add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
  rw [optEtaUnconstrained_apply, le_div_iff₀ hsum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma optEtaUnconstrained_le_iff {A B_c η : ℝ} (hA : 0 < A) (hB : 0 < B_c) :
    optEtaUnconstrained A B_c ≤ η ↔ √A * (1 - η) ≤ √B_c * η := by
  have hsum : 0 < √A + √B_c := add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
  rw [optEtaUnconstrained_apply, div_le_iff₀ hsum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hyperbolic_antitone_left {A B_c η₁ η₂ : ℝ} (hA : 0 < A) (hB : 0 < B_c)
    (hη₁ : η₁ ∈ Set.Ioo (0 : ℝ) 1) (hη₂ : η₂ ∈ Set.Ioo (0 : ℝ) 1)
    (h12 : η₁ ≤ η₂) (h2u : η₂ ≤ optEtaUnconstrained A B_c) :
    A / η₂ + B_c / (1 - η₂) ≤ A / η₁ + B_c / (1 - η₁) := by
  have h1u : η₁ ≤ optEtaUnconstrained A B_c := h12.trans h2u
  have hb1 : √B_c * η₁ ≤ √A * (1 - η₁) := (le_optEtaUnconstrained_iff hA hB).mp h1u
  have hb2 : √B_c * η₂ ≤ √A * (1 - η₂) := (le_optEtaUnconstrained_iff hA hB).mp h2u
  have hprod : (√B_c * η₁) * (√B_c * η₂) ≤ (√A * (1 - η₁)) * (√A * (1 - η₂)) :=
    mul_le_mul hb1 hb2 (mul_nonneg (Real.sqrt_nonneg _) hη₂.1.le)
      (mul_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hη₁.2).le)
  have hnum_le : B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂) ≤ 0 := by
    have heq : B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂) =
        (√B_c * η₁) * (√B_c * η₂) - (√A * (1 - η₁)) * (√A * (1 - η₂)) := by
      conv_lhs => rw [← Real.sq_sqrt hB.le, ← Real.sq_sqrt hA.le]
      ring
    linarith
  have hden_pos : 0 < η₁ * η₂ * (1 - η₁) * (1 - η₂) := by
    have := hη₁.1; have := hη₂.1
    have : 0 < 1 - η₁ := sub_pos.mpr hη₁.2
    have : 0 < 1 - η₂ := sub_pos.mpr hη₂.2
    positivity
  have hdiff := hyperbolic_sub_eq (A := A) (B_c := B_c) hη₁ hη₂
  have hquot_nonpos :
      (η₂ - η₁) * (B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂)) /
        (η₁ * η₂ * (1 - η₁) * (1 - η₂)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h12) hnum_le) hden_pos.le
  linarith

private lemma hyperbolic_monotone_right {A B_c η₁ η₂ : ℝ} (hA : 0 < A) (hB : 0 < B_c)
    (hη₁ : η₁ ∈ Set.Ioo (0 : ℝ) 1) (hη₂ : η₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hu1 : optEtaUnconstrained A B_c ≤ η₁) (h12 : η₁ ≤ η₂) :
    A / η₁ + B_c / (1 - η₁) ≤ A / η₂ + B_c / (1 - η₂) := by
  have hu2 : optEtaUnconstrained A B_c ≤ η₂ := hu1.trans h12
  have hb1 : √A * (1 - η₁) ≤ √B_c * η₁ := (optEtaUnconstrained_le_iff hA hB).mp hu1
  have hb2 : √A * (1 - η₂) ≤ √B_c * η₂ := (optEtaUnconstrained_le_iff hA hB).mp hu2
  have hprod : (√A * (1 - η₁)) * (√A * (1 - η₂)) ≤ (√B_c * η₁) * (√B_c * η₂) :=
    mul_le_mul hb1 hb2 (mul_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hη₂.2).le)
      (mul_nonneg (Real.sqrt_nonneg _) hη₁.1.le)
  have hnum_nonneg : 0 ≤ B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂) := by
    have heq : B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂) =
        (√B_c * η₁) * (√B_c * η₂) - (√A * (1 - η₁)) * (√A * (1 - η₂)) := by
      conv_lhs => rw [← Real.sq_sqrt hB.le, ← Real.sq_sqrt hA.le]
      ring
    linarith
  have hden_pos : 0 < η₁ * η₂ * (1 - η₁) * (1 - η₂) := by
    have := hη₁.1; have := hη₂.1
    have : 0 < 1 - η₁ := sub_pos.mpr hη₁.2
    have : 0 < 1 - η₂ := sub_pos.mpr hη₂.2
    positivity
  have hdiff := hyperbolic_sub_eq (A := A) (B_c := B_c) hη₁ hη₂
  have hquot_nonneg :
      0 ≤ (η₂ - η₁) * (B_c * η₁ * η₂ - A * (1 - η₁) * (1 - η₂)) /
        (η₁ * η₂ * (1 - η₁) * (1 - η₂)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr h12) hnum_nonneg) hden_pos.le
  linarith

private lemma optEtaClamped_mem_Ioo_and_le {η_lo η_hi A B_c η : ℝ}
    (hA : 0 < A) (hB : 0 < B_c) (hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1)
    (hη_icc : η ∈ Set.Icc η_lo η_hi) :
    optEtaClamped η_lo η_hi A B_c ∈ Set.Ioo (0 : ℝ) 1 ∧
      optEtaClamped η_lo η_hi A B_c ∈ Set.Icc η_lo η_hi ∧
      A / optEtaClamped η_lo η_hi A B_c + B_c / (1 - optEtaClamped η_lo η_hi A B_c) ≤
        A / η + B_c / (1 - η) := by
  have hlo_hi : η_lo ≤ η_hi := hη_icc.1.trans hη_icc.2
  have hu_ioo := optEtaUnconstrained_mem_Ioo hA hB
  have hclamp_icc := optEtaClamped_mem_Icc (A := A) (B_c := B_c) hlo_hi
  have hhi_pos : 0 < η_hi := hη_ioo.1.trans_le hη_icc.2
  have hlo_lt1 : η_lo < 1 := hη_icc.1.trans_lt hη_ioo.2
  have hclamp_ioo : optEtaClamped η_lo η_hi A B_c ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [optEtaClamped_apply]
    exact ⟨lt_min hhi_pos (hu_ioo.1.trans_le (le_max_right _ _)),
      (min_le_right _ _).trans_lt (max_lt hlo_lt1 hu_ioo.2)⟩
  refine ⟨hclamp_ioo, hclamp_icc, ?_⟩
  rcases lt_or_ge (optEtaUnconstrained A B_c) η_lo with h_left | h_ge_lo
  · have hclamp_eq : optEtaClamped η_lo η_hi A B_c = η_lo := by
      rw [optEtaClamped_apply, max_eq_left h_left.le, min_eq_right hlo_hi]
    rw [hclamp_eq] at hclamp_ioo ⊢
    exact hyperbolic_monotone_right hA hB hclamp_ioo hη_ioo h_left.le hη_icc.1
  · rcases le_or_gt (optEtaUnconstrained A B_c) η_hi with h_le_hi | h_right
    · have hclamp_eq : optEtaClamped η_lo η_hi A B_c = optEtaUnconstrained A B_c := by
        rw [optEtaClamped_apply, max_eq_right h_ge_lo, min_eq_right h_le_hi]
      rw [hclamp_eq]
      exact (isMinOn_optEtaUnconstrained hA hB).1 hη_ioo
    · have hclamp_eq : optEtaClamped η_lo η_hi A B_c = η_hi := by
        rw [optEtaClamped_apply, max_eq_right h_ge_lo, min_eq_left h_right.le]
      rw [hclamp_eq] at hclamp_ioo ⊢
      exact hyperbolic_antitone_left hA hB hη_ioo hclamp_ioo hη_icc.2 h_right.le

/-- **Closed-form constrained bandwidth optimality**: for $A > 0$, $B_c \ge 0$, and any nonempty
closed interval $[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}] \subseteq (0, 1]$ satisfying
$\eta_{\mathrm{hi}} < 1$ whenever $B_c > 0$, `optEtaClamped η_lo η_hi A B_c` minimizes
$\eta \mapsto A / \eta + B_c / (1 - \eta)$ over $[\eta_{\mathrm{lo}}, \eta_{\mathrm{hi}}]$. -/
theorem isMinOn_optEtaClamped {η_lo η_hi A B_c : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B_c) (hlo_pos : 0 < η_lo) (hlo_hi : η_lo ≤ η_hi)
    (hhi_one : η_hi ≤ 1) (hhi_lt : 0 < B_c → η_hi < 1) :
    IsMinOn (fun η ↦ A / η + B_c / (1 - η)) (Set.Icc η_lo η_hi)
      (optEtaClamped η_lo η_hi A B_c) := by
  intro η hη
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hclamp_eq : optEtaClamped η_lo η_hi A 0 = η_hi := by
      rw [optEtaClamped_apply, optEtaUnconstrained_zero_right hA,
        max_eq_right (hlo_hi.trans hhi_one), min_eq_left hhi_one]
    rw [hclamp_eq]
    simp only [zero_div, add_zero]
    exact div_le_div_of_nonneg_left hA.le (hlo_pos.trans_le hη.1) hη.2
  · have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hlo_pos.trans_le hη.1, hη.2.trans_lt (hhi_lt hB_pos)⟩
    exact (optEtaClamped_mem_Ioo_and_le hA hB_pos hη_ioo hη).2.2

/-- Closed-form optimal access bandwidth fraction $\eta^*(x)$ associated with a caching placement
$x$, clamping `optEtaUnconstrained` of `accessScalarCoeff` and `backhaulScalarCoeff` onto the QoS
interval $[\eta_{\min}, \eta_{\max}(x)]$. -/
noncomputable def optEtaForCache {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  optEtaClamped (etaMinQoS a p sinr W γ) (etaMaxQoS a p snr W τ x)
    (accessScalarCoeff α δ_e δ_d Q W a sinr P_ue)
    (backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x)

theorem optEtaForCache_def {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ) :
    optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ =
      fun x ↦ optEtaClamped (etaMinQoS a p sinr W γ) (etaMaxQoS a p snr W τ x)
        (accessScalarCoeff α δ_e δ_d Q W a sinr P_ue)
        (backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x) :=
  rfl

@[simp, grind =]
theorem optEtaForCache_apply {B U K : ℕ} (α δ_e δ_d Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ x =
      optEtaClamped (etaMinQoS a p sinr W γ) (etaMaxQoS a p snr W τ x)
        (accessScalarCoeff α δ_e δ_d Q W a sinr P_ue)
        (backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x) :=
  rfl

/-- For any feasible pair $(\eta, x) \in \mathrm{feasibleSet}$, replacing $\eta$ by the closed-form
split `optEtaForCache ... x` preserves feasibility in `feasibleSet` and never increases
`scalarizedObj`. -/
theorem optEtaForCache_mem_and_le_of_mem_feasibleSet {B U K N : ℕ}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (ha : IsSingleAssociation a) (hU : 0 < U) (hQ : 0 < Q) (hW : 0 < W)
    (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 < P_ue i j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hmem : (η, x) ∈ feasibleSet N a p sinr snr W γ τ) :
    (optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ x, x) ∈
        feasibleSet N a p sinr snr W γ τ ∧
      scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh
          (optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ x, x) ≤
        scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, x) := by
  obtain ⟨hbin, hcap, hbw, hact, hacc, hbh⟩ := mem_feasibleSet_iff.mp hmem
  obtain ⟨hact0, hact1⟩ := isBandwidthActive_iff.mp hact
  let i₀ : Fin U := ⟨0, hU⟩
  obtain ⟨j₀, hj₀, _⟩ := ha.existsUnique_eq_one i₀
  have hai₀j₀ : 0 < a i₀ j₀ := by linarith
  have hη_pos : 0 < η := hact0 i₀ j₀ hai₀j₀
  have hη_icc : η ∈ Set.Icc (etaMinQoS a p sinr W γ) (etaMaxQoS a p snr W τ x) :=
    (isAccessQoS_and_isBackhaulQoS_iff_mem_Icc ha hbw hbin.isRelaxedCache
      hW hp0 hp1 hsinr hsnr).mp ⟨hacc, hbh⟩
  have hA_pos : 0 < accessScalarCoeff α δ_e δ_d Q W a sinr P_ue :=
    accessScalarCoeff_pos hα hδe hδd hQ hW ha.nonneg ⟨i₀, j₀, hai₀j₀⟩ hsinr hP_ue
  have hmax_le_one : etaMaxQoS a p snr W τ x ≤ 1 := etaMaxQoS_le_one a p snr W τ x
  by_cases hload : ∃ j ≠ 0, 0 < backhaulTrafficLoad a p x j
  · obtain ⟨j₁, hj₁, hLj₁⟩ := hload
    have hη_lt1 : η < 1 := hact1 j₁ hj₁ hLj₁
    have hB_pos : 0 < backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x :=
      backhaulScalarCoeff_pos_of_pos_load hα hδe hδd hQ hW hsnr hP_bh ⟨j₁, hj₁, hLj₁⟩
    obtain ⟨hopt_ioo, hopt_icc, hopt_le⟩ :=
      optEtaClamped_mem_Ioo_and_le hA_pos hB_pos ⟨hη_pos, hη_lt1⟩ hη_icc
    rw [← optEtaForCache_apply] at hopt_ioo hopt_icc hopt_le
    have hbw_opt : IsBandwidthFraction
        (optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ x) :=
      isBandwidthFraction_iff.mpr ⟨hopt_ioo.1.le, hopt_ioo.2.le⟩
    have hqos_opt :=
      (isAccessQoS_and_isBackhaulQoS_iff_mem_Icc ha hbw_opt hbin.isRelaxedCache
        hW hp0 hp1 hsinr hsnr).mpr hopt_icc
    refine ⟨mem_feasibleSet_iff.mpr ⟨hbin, hcap, hbw_opt,
      isBandwidthActive_iff.mpr ⟨fun _ _ _ ↦ hopt_ioo.1, fun _ _ _ ↦ hopt_ioo.2⟩,
      hqos_opt.1, hqos_opt.2⟩, ?_⟩
    rw [scalarizedObj_eq_decomp, scalarizedObj_eq_decomp]
    linarith
  · push Not at hload
    have hzero : ∀ j ≠ 0, backhaulTrafficLoad a p x j = 0 := fun j hj ↦
      le_antisymm (hload j hj)
        (backhaulTrafficLoad_nonneg (fun i ↦ ha.nonneg i j) hp0 (hbin.le_one j))
    have hB_zero : backhaulScalarCoeff α δ_e δ_d Q W a p snr P_bh x = 0 :=
      backhaulScalarCoeff_eq_zero_of_zero_load α δ_e δ_d Q W a p snr P_bh hzero
    have hlo_le_one : etaMinQoS a p sinr W γ ≤ 1 := hη_icc.1.trans hbw.le_one
    have hopt_eq : optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ x =
        etaMaxQoS a p snr W τ x := by
      rw [optEtaForCache_apply, hB_zero, optEtaClamped_apply,
        optEtaUnconstrained_zero_right hA_pos, max_eq_right hlo_le_one, min_eq_left hmax_le_one]
    have hmax_pos : 0 < etaMaxQoS a p snr W τ x := hη_pos.trans_le hη_icc.2
    have hbw_opt : IsBandwidthFraction (etaMaxQoS a p snr W τ x) :=
      isBandwidthFraction_iff.mpr ⟨hmax_pos.le, hmax_le_one⟩
    have hqos_opt :=
      (isAccessQoS_and_isBackhaulQoS_iff_mem_Icc ha hbw_opt hbin.isRelaxedCache
        hW hp0 hp1 hsinr hsnr).mpr ⟨hη_icc.1.trans hη_icc.2, le_rfl⟩
    have hact_opt : IsBandwidthActive a p (etaMaxQoS a p snr W τ x) x :=
      isBandwidthActive_iff.mpr
        ⟨fun _ _ _ ↦ hmax_pos, fun j hj hpos ↦ absurd (hzero j hj ▸ hpos) (lt_irrefl 0)⟩
    rw [hopt_eq]
    refine ⟨mem_feasibleSet_iff.mpr ⟨hbin, hcap, hbw_opt, hact_opt, hqos_opt.1, hqos_opt.2⟩, ?_⟩
    rw [scalarizedObj_eq_decomp, scalarizedObj_eq_decomp, hB_zero]
    simp only [zero_div, add_zero]
    have hdiv : accessScalarCoeff α δ_e δ_d Q W a sinr P_ue / etaMaxQoS a p snr W τ x ≤
        accessScalarCoeff α δ_e δ_d Q W a sinr P_ue / η :=
      div_le_div_of_nonneg_left hA_pos.le hη_pos hη_icc.2
    linarith

/-- **Mixed-integer global minimum attainment**: under single-BS user association, at least one
user ($U > 0$), positive file size and bandwidth, unit-mass nonnegative file popularities, positive
link SINR/SNR and transmit powers, $\alpha \in [0, 1]$, and $\delta_e, \delta_d > 0$, whenever
`feasibleSet` is nonempty, `scalarizedObj` attains a global minimum on `feasibleSet`. -/
theorem exists_isMinOn_scalarizedObj_feasibleSet {B U K N : ℕ}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (hU : 0 < U) (hQ : 0 < Q) (hW : 0 < W)
    (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 < P_ue i j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hfeas : (feasibleSet N a p sinr snr W γ τ).Nonempty) :
    ∃ uStar ∈ feasibleSet N a p sinr snr W γ τ,
      IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
        (feasibleSet N a p sinr snr W γ τ) uStar := by
  classical
  let XSet : Set (Fin (B + 1) → Fin K → ℝ) :=
    {x | ∃ η, (η, x) ∈ feasibleSet N a p sinr snr W γ τ}
  have hX_fin : XSet.Finite :=
    finite_setOf_isBinaryCache.subset fun _ ⟨_, hmem⟩ ↦ (mem_feasibleSet_iff.mp hmem).1
  let XF : Finset (Fin (B + 1) → Fin K → ℝ) := hX_fin.toFinset
  obtain ⟨⟨η₀, x₀⟩, h0⟩ := hfeas
  have hXF_ne : XF.Nonempty := ⟨x₀, hX_fin.mem_toFinset.mpr ⟨η₀, h0⟩⟩
  let ηOpt := optEtaForCache α δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image XF
    (fun x ↦ scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (ηOpt x, x)) hXF_ne
  obtain ⟨η₁, hη₁⟩ := hX_fin.mem_toFinset.mp hxStar_mem
  have hStar_feas : (ηOpt xStar, xStar) ∈ feasibleSet N a p sinr snr W γ τ :=
    (optEtaForCache_mem_and_le_of_mem_feasibleSet (w_ca := w_ca) (T := T)
      ha hU hQ hW hp0 hp1 hsinr hsnr hP_ue hP_bh hα hδe hδd hη₁).1
  refine ⟨(ηOpt xStar, xStar), hStar_feas, fun ⟨η, x⟩ hmem ↦ ?_⟩
  have hx_mem : x ∈ XF := hX_fin.mem_toFinset.mpr ⟨η, hmem⟩
  have h1 := hxStar_min x hx_mem
  have h2 := (optEtaForCache_mem_and_le_of_mem_feasibleSet (w_ca := w_ca) (T := T)
    ha hU hQ hW hp0 hp1 hsinr hsnr hP_ue hP_bh hα hδe hδd hmem).2
  exact h1.trans h2

/-- **Existence of Pareto-efficient and Geoffrion properly efficient decisions** on the
mixed-integer `feasibleSet` for every interior preference weight $\alpha \in (0, 1)$. -/
theorem exists_paretoOptimal_scalarizedObj {B U K N : ℕ}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (hU : 0 < U) (hQ : 0 < Q) (hW : 0 < W)
    (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 < P_ue i j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hfeas : (feasibleSet N a p sinr snr W γ τ).Nonempty) :
    ∃ uStar ∈ feasibleSet N a p sinr snr W γ τ,
      IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
        (feasibleSet N a p sinr snr W γ τ) uStar ∧
      Multiobjective.IsEfficient (feasibleSet N a p sinr snr W γ τ)
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar ∧
      Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet N a p sinr snr W γ τ)
        (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh) uStar := by
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_isMinOn_scalarizedObj_feasibleSet (w_ca := w_ca) (T := T)
      ha hU hQ hW hp0 hp1 hsinr hsnr hP_ue hP_bh ⟨hα.1.le, hα.2.le⟩ hδe hδd hfeas
  exact ⟨uStar, huStar, hmin,
    isEfficient_of_isMinOn_scalarizedObj hα hδe hδd huStar hmin,
    isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj hα hδe hδd huStar hmin⟩

/-- Concrete 2D Euclidean HetNet non-vacuity check: on the geometric two-tier network (`erratum14d`)
with Table I channel, file-size, caching-power, and transmit-power parameters, Zipf popularity
`zipfProb 2 1`, and $N = 1 < K = 2$, every $\alpha \in (0, 1)$ admits a Geoffrion properly
efficient mixed-integer optimal pair $(\eta^*, x^*)$ on `feasibleSet` whose Pareto front is
therefore nonempty. -/
theorem exists_paretoOptimal_concrete_hetnet
    {α δ_e δ_d T : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d) :
    ∃ uStar ∈ feasibleSet 1 erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
        table1BandwidthHz erratum14dGamma erratum14dTau,
      IsMinOn
        (scalarizedObj α δ_e δ_d table1CachePowerPerBit T table1FileBits table1BandwidthHz
          erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
          (fun _ j ↦ erratum14dPower j) (fun _ ↦ table1MbsPowerWatt))
        (feasibleSet 1 erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
          table1BandwidthHz erratum14dGamma erratum14dTau) uStar ∧
      Multiobjective.IsGeoffrionProperlyEfficient
        (feasibleSet 1 erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
          table1BandwidthHz erratum14dGamma erratum14dTau)
        (energyDelayVec table1CachePowerPerBit T table1FileBits table1BandwidthHz
          erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
          (fun _ j ↦ erratum14dPower j) (fun _ ↦ table1MbsPowerWatt)) uStar := by
  have hsa : IsSingleAssociation erratum14dAssoc := by
    rw [erratum14dAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos
  have hP_ue : ∀ (_ : Fin 1) (j : Fin 2), 0 < erratum14dPower j := by
    intro _ j
    rw [erratum14dPower_def]
    split_ifs
    · exact table1MbsPowerWatt_pos
    · exact table1SbsPowerWatt_pos 23
  obtain ⟨uStar, huStar, hmin, _, hGeoff⟩ :=
    exists_paretoOptimal_scalarizedObj (w_ca := table1CachePowerPerBit) (T := T)
      hsa Nat.zero_lt_one table1FileBits_pos table1BandwidthHz_pos
      (zipfProb_nonneg 1) (sum_zipfProb 1) erratum14dSINR_pos
      (fun _ hj ↦ erratum14dSNR_pos hj) hP_ue (fun _ _ ↦ table1MbsPowerWatt_pos)
      hα hδe hδd ⟨_, erratum14d_feasibleSet_mem⟩
  exact ⟨uStar, huStar, hmin, hGeoff⟩

end BandwidthPartitioningAndAttainment

end Papers.arxiv_2201_08308
