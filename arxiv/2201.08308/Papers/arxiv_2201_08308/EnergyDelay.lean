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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2201_08308.NetworkChannel

/-!
# Energy Consumption, Aggregated Delay, and Second-Order Cone Convexity

This module formalizes the content caching energy consumption, fractional power control, access and
backhaul wireless transmission energy consumption, closed-form total energy identity, per-request
and aggregated content delivery delay, closed-form delay identity, joint convexity over continuous
spectrum-split and caching variables, and rotated second-order cone epigraph characterizations from
Wen Shang and Vasilis Friderikos,
*The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*,
arXiv:2201.08308v1.

## Main declarations

- **Caching energy and total cached files**:
  - `Papers.arxiv_2201_08308.totalCachedFiles`,
    `Papers.arxiv_2201_08308.sbsCachingEnergy`, and
    `Papers.arxiv_2201_08308.cachingEnergy`, together with factorization
    `Papers.arxiv_2201_08308.cachingEnergy_eq_mul_totalCachedFiles`, nonnegativity
    (`totalCachedFiles_nonneg`, `cachingEnergy_nonneg`), and caching-time monotonicity
    (`cachingEnergy_mono_time`).
- **Fractional power control and wireless transmission energy**:
  - `Papers.arxiv_2201_08308.fractionalPowerAlloc` (`fractionalPowerAlloc_zero_exp`,
    `fractionalPowerAlloc_pos`, `fractionalPowerAlloc_nonneg`).
  - `Papers.arxiv_2201_08308.accessTxEnergyBS`,
    `Papers.arxiv_2201_08308.backhaulTxEnergy`,
    `Papers.arxiv_2201_08308.wirelessTxEnergy`,
    `Papers.arxiv_2201_08308.totalEnergy`, and
    `Papers.arxiv_2201_08308.totalEnergyClosedForm` (`wirelessTxEnergy_nonneg`,
    `totalEnergy_nonneg`, `totalEnergyClosedForm_nonneg`).
  - `Papers.arxiv_2201_08308.totalEnergy_eq_totalEnergyClosedForm` and
    `Papers.arxiv_2201_08308.totalEnergy_eq_totalEnergyClosedForm_of_mem_Ioo`: exact reduction
    of total energy consumption to its closed-form expression.
- **Per-request and aggregated content delivery delay**:
  - `Papers.arxiv_2201_08308.requestDelay` (`requestDelay_zero`, `requestDelay_of_ne_zero`,
    `requestDelay_eq_printed_of_mbs_full_cache`, `requestDelay_nonneg`),
    `Papers.arxiv_2201_08308.aggregatedDelay` (`aggregatedDelay_nonneg`), and
    `Papers.arxiv_2201_08308.aggregatedDelayClosedForm` (`aggregatedDelayClosedForm_nonneg`).
  - `Papers.arxiv_2201_08308.aggregatedDelay_eq_aggregatedDelayClosedForm` and
    `Papers.arxiv_2201_08308.aggregatedDelay_eq_aggregatedDelayClosedForm_of_mem_Ioo`: exact
    reduction of aggregated delivery delay to its closed-form expression.
- **Joint convexity and rotated second-order cone epigraph reformulation**:
  - `Papers.arxiv_2201_08308.quadOverLin`,
    `Papers.arxiv_2201_08308.strictConvexOn_inv_Ioi`,
    `Papers.arxiv_2201_08308.convexOn_inv_Ioi`, and
    `Papers.arxiv_2201_08308.convexOn_quadOverLin`.
  - `Papers.arxiv_2201_08308.quadOverLin_le_iff_mem_rotatedSecondOrderCone` and
    `Papers.arxiv_2201_08308.inv_le_iff_mem_rotatedSecondOrderCone`: conic membership
    reformulations in `ProperCone.rotatedSecondOrderCone ℝ`.
  - `Papers.arxiv_2201_08308.convexOn_totalEnergyClosedForm` and
    `Papers.arxiv_2201_08308.convexOn_aggregatedDelayClosedForm`: joint convexity of the
    closed-form energy and delay objectives in $(\eta, x)$ over $\eta \in (0, 1)$.

## Source correspondence

Source file: `EDPareto.tex` (arXiv:2201.08308v1):

- Subsection II-E-1 (lines 128–171), Eq. (5), Eq. (6), Eq. (7), Eq. (8), Eq. (9)
  (`\label{con:9}`), and Eq. (10) (derived from `\label{con:3}`–`\label{con:9}`), plus
  Section IV-2 (lines 276–312) and Section IV-4 (line 374):
  `Papers.arxiv_2201_08308.totalCachedFiles`, `Papers.arxiv_2201_08308.sbsCachingEnergy`,
  `Papers.arxiv_2201_08308.cachingEnergy`,
  `Papers.arxiv_2201_08308.cachingEnergy_eq_mul_totalCachedFiles`,
  `Papers.arxiv_2201_08308.cachingEnergy_mono_time`,
  `Papers.arxiv_2201_08308.fractionalPowerAlloc`,
  `Papers.arxiv_2201_08308.fractionalPowerAlloc_zero_exp`,
  `Papers.arxiv_2201_08308.accessTxEnergyBS`, `Papers.arxiv_2201_08308.backhaulTxEnergy`,
  `Papers.arxiv_2201_08308.wirelessTxEnergy`, `Papers.arxiv_2201_08308.totalEnergy`,
  `Papers.arxiv_2201_08308.totalEnergyClosedForm`,
  `Papers.arxiv_2201_08308.totalEnergy_eq_totalEnergyClosedForm`,
  `Papers.arxiv_2201_08308.totalEnergy_eq_totalEnergyClosedForm_of_mem_Ioo`.
- Subsection II-E-2 (lines 174–188), Eq. (11) and Eq. (12):
  `Papers.arxiv_2201_08308.requestDelay`,
  `Papers.arxiv_2201_08308.requestDelay_eq_printed_of_mbs_full_cache`,
  `Papers.arxiv_2201_08308.aggregatedDelay`,
  `Papers.arxiv_2201_08308.aggregatedDelayClosedForm`,
  `Papers.arxiv_2201_08308.aggregatedDelay_eq_aggregatedDelayClosedForm`,
  `Papers.arxiv_2201_08308.aggregatedDelay_eq_aggregatedDelayClosedForm_of_mem_Ioo`.
- Section III (`\label{problem}`, line 225, MOSEK/CVX second-order cone formulation):
  `Papers.arxiv_2201_08308.quadOverLin`,
  `Papers.arxiv_2201_08308.strictConvexOn_inv_Ioi`,
  `Papers.arxiv_2201_08308.convexOn_inv_Ioi`,
  `Papers.arxiv_2201_08308.convexOn_quadOverLin`,
  `Papers.arxiv_2201_08308.quadOverLin_le_iff_mem_rotatedSecondOrderCone`,
  `Papers.arxiv_2201_08308.inv_le_iff_mem_rotatedSecondOrderCone`,
  `Papers.arxiv_2201_08308.convexOn_totalEnergyClosedForm`,
  `Papers.arxiv_2201_08308.convexOn_aggregatedDelayClosedForm`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_08308

/-! ### 1. Caching Energy and Total Cached Files -/

section CachingEnergy

/-- Total number of cached files
$\sum_{j \in \mathcal{B} \setminus \{0\}} \sum_{m \in \mathcal{K}} x_{jm}$ across all $B$ small cell
base stations. -/
def totalCachedFiles (B : ℕ) {K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  ∑ j ∈ sbsFinset B, ∑ m : Fin K, x j m

/-- Unfolding formula for `totalCachedFiles`. -/
theorem totalCachedFiles_def (B : ℕ) {K : ℕ} :
    totalCachedFiles B (K := K) = fun x ↦ ∑ j ∈ sbsFinset B, ∑ m : Fin K, x j m :=
  rfl

/-- Evaluation formula for `totalCachedFiles`. -/
@[simp, grind =]
theorem totalCachedFiles_apply (B : ℕ) {K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) :
    totalCachedFiles B x = ∑ j ∈ sbsFinset B, ∑ m : Fin K, x j m :=
  rfl

/-- Nonnegativity of `totalCachedFiles` when SBS caching variables satisfy $0 \le x_{jm}$ for
$j \ne 0$. -/
theorem totalCachedFiles_nonneg {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : ∀ j ≠ 0, ∀ m, 0 ≤ x j m) :
    0 ≤ totalCachedFiles B x := by
  rw [totalCachedFiles_apply]
  exact Finset.sum_nonneg fun j hj ↦
    Finset.sum_nonneg fun m _ ↦ hx j (mem_sbsFinset_iff.mp hj) m

/-- Caching energy $\mathrm{CE}_j = \sum_{m \in \mathcal{K}} w^{ca} x_{jm} T Q$ expended at base
station $j$ over caching duration $T$ for files of size $Q$ bits at caching power efficiency
$w^{ca}$. -/
def sbsCachingEnergy {B K : ℕ} (w_ca T Q : ℝ) (x : Fin (B + 1) → Fin K → ℝ)
    (j : Fin (B + 1)) : ℝ :=
  ∑ m : Fin K, w_ca * x j m * T * Q

/-- Unfolding formula for `sbsCachingEnergy`. -/
theorem sbsCachingEnergy_def {B K : ℕ} (w_ca T Q : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    sbsCachingEnergy w_ca T Q x = fun j ↦ ∑ m : Fin K, w_ca * x j m * T * Q :=
  rfl

/-- Evaluation formula for `sbsCachingEnergy`. -/
@[simp, grind =]
theorem sbsCachingEnergy_apply {B K : ℕ} (w_ca T Q : ℝ) (x : Fin (B + 1) → Fin K → ℝ)
    (j : Fin (B + 1)) :
    sbsCachingEnergy w_ca T Q x j = ∑ m : Fin K, w_ca * x j m * T * Q :=
  rfl

/-- Total edge caching energy consumption
$\mathrm{CE} = \sum_{j \in \mathcal{B} \setminus \{0\}} \mathrm{CE}_j$ across all small cell base
stations. -/
def cachingEnergy {B K : ℕ} (w_ca T Q : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  ∑ j ∈ sbsFinset B, sbsCachingEnergy w_ca T Q x j

/-- Unfolding formula for `cachingEnergy`. -/
theorem cachingEnergy_def {B K : ℕ} (w_ca T Q : ℝ) :
    cachingEnergy (B := B) (K := K) w_ca T Q =
      fun x ↦ ∑ j ∈ sbsFinset B, sbsCachingEnergy w_ca T Q x j :=
  rfl

/-- Evaluation formula for `cachingEnergy`. -/
@[simp, grind =]
theorem cachingEnergy_apply {B K : ℕ} (w_ca T Q : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    cachingEnergy w_ca T Q x = ∑ j ∈ sbsFinset B, sbsCachingEnergy w_ca T Q x j :=
  rfl

/-- Factorization of `cachingEnergy` into per-file caching energy $w^{ca} T Q$ times
`totalCachedFiles B x`. -/
theorem cachingEnergy_eq_mul_totalCachedFiles {B K : ℕ} (w_ca T Q : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    cachingEnergy w_ca T Q x = w_ca * T * Q * totalCachedFiles B x := by
  rw [cachingEnergy_apply, totalCachedFiles_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sbsCachingEnergy_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Nonnegativity of `cachingEnergy` under nonnegative caching power efficiency, caching duration,
file size, and SBS caching variables. -/
theorem cachingEnergy_nonneg {B K : ℕ} {w_ca T Q : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hw_ca : 0 ≤ w_ca) (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hx : ∀ j ≠ 0, ∀ m, 0 ≤ x j m) :
    0 ≤ cachingEnergy w_ca T Q x := by
  rw [cachingEnergy_eq_mul_totalCachedFiles]
  have htot : 0 ≤ totalCachedFiles B x := totalCachedFiles_nonneg hx
  positivity

/-- Monotonicity of `cachingEnergy` with respect to caching duration $T_1 \le T_2$ under
nonnegative caching power efficiency, file size, and SBS caching variables. -/
theorem cachingEnergy_mono_time {B K : ℕ} {w_ca T₁ T₂ Q : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hw_ca : 0 ≤ w_ca) (hQ : 0 ≤ Q) (hx : ∀ j ≠ 0, ∀ m, 0 ≤ x j m) (hT : T₁ ≤ T₂) :
    cachingEnergy w_ca T₁ Q x ≤ cachingEnergy w_ca T₂ Q x := by
  rw [cachingEnergy_eq_mul_totalCachedFiles, cachingEnergy_eq_mul_totalCachedFiles]
  have hfac : 0 ≤ w_ca * Q * totalCachedFiles B x :=
    mul_nonneg (mul_nonneg hw_ca hQ) (totalCachedFiles_nonneg hx)
  nlinarith

end CachingEnergy

/-! ### 2. Fractional Power Control and Wireless Transmission Energy -/

section WirelessEnergy

/-- Fractional power control transmit power allocation
$P_{ij}^t = P_{\max, j} \cdot L_{ij}^{-\theta}$ assigning transmit power from base station $j$ to
user $i$ as a function of link path-loss factor `pathLoss i j` and compensation exponent
$\theta \in \mathbb{R}$. -/
noncomputable def fractionalPowerAlloc {B U : ℕ} (P_max : Fin (B + 1) → ℝ)
    (pathLoss : Fin U → Fin (B + 1) → ℝ) (θ : ℝ) (i : Fin U) (j : Fin (B + 1)) : ℝ :=
  P_max j * (pathLoss i j) ^ (-θ)

/-- Unfolding formula for `fractionalPowerAlloc`. -/
theorem fractionalPowerAlloc_def {B U : ℕ} (P_max : Fin (B + 1) → ℝ)
    (pathLoss : Fin U → Fin (B + 1) → ℝ) (θ : ℝ) :
    fractionalPowerAlloc P_max pathLoss θ = fun i j ↦ P_max j * (pathLoss i j) ^ (-θ) :=
  rfl

/-- Pointwise evaluation formula for `fractionalPowerAlloc`. -/
@[simp, grind =]
theorem fractionalPowerAlloc_apply {B U : ℕ} (P_max : Fin (B + 1) → ℝ)
    (pathLoss : Fin U → Fin (B + 1) → ℝ) (θ : ℝ) (i : Fin U) (j : Fin (B + 1)) :
    fractionalPowerAlloc P_max pathLoss θ i j = P_max j * (pathLoss i j) ^ (-θ) :=
  rfl

/-- At compensation exponent $\theta = 0$, fractional power control reduces to the full-power
baseline $P_{\max, j}$ (no power control). -/
@[simp high]
theorem fractionalPowerAlloc_zero_exp {B U : ℕ} (P_max : Fin (B + 1) → ℝ)
    (pathLoss : Fin U → Fin (B + 1) → ℝ) (i : Fin U) (j : Fin (B + 1)) :
    fractionalPowerAlloc P_max pathLoss 0 i j = P_max j := by
  rw [fractionalPowerAlloc_apply, neg_zero, Real.rpow_zero, mul_one]

/-- Strict positivity of `fractionalPowerAlloc` for positive maximum transmit power and positive
path-loss factor. -/
theorem fractionalPowerAlloc_pos {B U : ℕ} {P_max : Fin (B + 1) → ℝ}
    {pathLoss : Fin U → Fin (B + 1) → ℝ} {θ : ℝ} {i : Fin U} {j : Fin (B + 1)}
    (hP : 0 < P_max j) (hPL : 0 < pathLoss i j) :
    0 < fractionalPowerAlloc P_max pathLoss θ i j := by
  rw [fractionalPowerAlloc_apply]
  exact mul_pos hP (Real.rpow_pos_of_pos hPL (-θ))

/-- Nonnegativity of `fractionalPowerAlloc` for nonnegative maximum transmit power and nonnegative
path-loss factor. -/
theorem fractionalPowerAlloc_nonneg {B U : ℕ} {P_max : Fin (B + 1) → ℝ}
    {pathLoss : Fin U → Fin (B + 1) → ℝ} {θ : ℝ} {i : Fin U} {j : Fin (B + 1)}
    (hP : 0 ≤ P_max j) (hPL : 0 ≤ pathLoss i j) :
    0 ≤ fractionalPowerAlloc P_max pathLoss θ i j := by
  rw [fractionalPowerAlloc_apply]
  exact mul_nonneg hP (Real.rpow_nonneg hPL (-θ))

/-- Access-link wireless transmission energy consumption
$\mathrm{TE}_j^a = \sum_{i \in \mathcal{U}} P_{ij}^t (Q / r_{ij}^a)
\sum_{m \in \mathcal{K}} a_{ij} p_m$ at base station $j$. -/
noncomputable def accessTxEnergyBS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (P_ue : Fin U → Fin (B + 1) → ℝ) (W Q η : ℝ)
    (j : Fin (B + 1)) : ℝ :=
  ∑ i : Fin U, P_ue i j * ((Q / accessRate a p sinr W η i j) * ∑ m : Fin K, a i j * p m)

/-- Unfolding formula for `accessTxEnergyBS`. -/
theorem accessTxEnergyBS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (P_ue : Fin U → Fin (B + 1) → ℝ) (W Q η : ℝ) :
    accessTxEnergyBS a p sinr P_ue W Q η =
      fun j ↦ ∑ i : Fin U,
        P_ue i j * ((Q / accessRate a p sinr W η i j) * ∑ m : Fin K, a i j * p m) :=
  rfl

/-- Evaluation formula for `accessTxEnergyBS`. -/
@[simp, grind =]
theorem accessTxEnergyBS_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (P_ue : Fin U → Fin (B + 1) → ℝ) (W Q η : ℝ)
    (j : Fin (B + 1)) :
    accessTxEnergyBS a p sinr P_ue W Q η j =
      ∑ i : Fin U, P_ue i j * ((Q / accessRate a p sinr W η i j) * ∑ m : Fin K, a i j * p m) :=
  rfl

/-- Wireless backhaul transmission energy consumption
$\mathrm{TE}_0^b = \sum_{j \in \mathcal{B} \setminus \{0\}} P_{j0}^t (Q / r_{j0}^b)
\sum_{i \in \mathcal{U}} \sum_{m \in \mathcal{K}} a_{ij} p_m (1 - x_{jm})$ expended by the MBS when
serving cache misses at small cell base stations. -/
noncomputable def backhaulTxEnergy {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  ∑ j ∈ sbsFinset B,
    P_bh j * (Q / backhaulRate a p snr W η x j) *
      (∑ i : Fin U, ∑ m : Fin K, a i j * p m * (1 - x j m))

/-- Unfolding formula for `backhaulTxEnergy`. -/
theorem backhaulTxEnergy_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ) :
    backhaulTxEnergy a p snr P_bh W Q η =
      fun x ↦ ∑ j ∈ sbsFinset B,
        P_bh j * (Q / backhaulRate a p snr W η x j) *
          (∑ i : Fin U, ∑ m : Fin K, a i j * p m * (1 - x j m)) :=
  rfl

/-- Evaluation formula for `backhaulTxEnergy`. -/
@[simp, grind =]
theorem backhaulTxEnergy_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    backhaulTxEnergy a p snr P_bh W Q η x =
      ∑ j ∈ sbsFinset B,
        P_bh j * (Q / backhaulRate a p snr W η x j) *
          (∑ i : Fin U, ∑ m : Fin K, a i j * p m * (1 - x j m)) :=
  rfl

/-- Total wireless transmission energy consumption
$\mathrm{TE} = \sum_{j \in \mathcal{B}} \mathrm{TE}_j^a + \mathrm{TE}_0^b$ across all access and
backhaul links. -/
noncomputable def wirelessTxEnergy {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  (∑ j : Fin (B + 1), accessTxEnergyBS a p sinr P_ue W Q η j) +
    backhaulTxEnergy a p snr P_bh W Q η x

/-- Unfolding formula for `wirelessTxEnergy`. -/
theorem wirelessTxEnergy_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ) :
    wirelessTxEnergy a p sinr snr P_ue P_bh W Q η =
      fun x ↦ (∑ j : Fin (B + 1), accessTxEnergyBS a p sinr P_ue W Q η j) +
        backhaulTxEnergy a p snr P_bh W Q η x :=
  rfl

/-- Evaluation formula for `wirelessTxEnergy`. -/
@[simp, grind =]
theorem wirelessTxEnergy_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    wirelessTxEnergy a p sinr snr P_ue P_bh W Q η x =
      (∑ j : Fin (B + 1), accessTxEnergyBS a p sinr P_ue W Q η j) +
        backhaulTxEnergy a p snr P_bh W Q η x :=
  rfl

/-- Nonnegativity of `wirelessTxEnergy` under nonnegative file size, bandwidth, spectrum split
$\eta \in [0, 1]$, associations, popularities, link SINR/SNR, transmit powers, and SBS caching
variables bounded above by $1$. -/
theorem wirelessTxEnergy_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ} {W Q η : ℝ}
    {x : Fin (B + 1) → Fin K → ℝ}
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsinr : ∀ i j, 0 ≤ sinr i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j)
    (hP_ue : ∀ i j, 0 ≤ P_ue i j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j)
    (hx : ∀ j ≠ 0, ∀ m, x j m ≤ 1) :
    0 ≤ wirelessTxEnergy a p sinr snr P_ue P_bh W Q η x := by
  rw [wirelessTxEnergy_apply]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
  · rw [accessTxEnergyBS_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hr : 0 ≤ accessRate a p sinr W η i j :=
      accessRate_nonneg hη0 hW (accessTrafficLoad_nonneg (fun i' ↦ ha i' j) hp) (hsinr i j)
    have hsum : 0 ≤ ∑ m : Fin K, a i j * p m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (ha i j) (hp m)
    exact mul_nonneg (hP_ue i j) (mul_nonneg (div_nonneg hQ hr) hsum)
  · rw [backhaulTxEnergy_apply]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjne : j ≠ 0 := mem_sbsFinset_iff.mp hj
    have hL : 0 ≤ backhaulTrafficLoad a p x j :=
      backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp (hx j hjne)
    have hr : 0 ≤ backhaulRate a p snr W η x j :=
      backhaulRate_nonneg hη1 hW hL (hsnr j hjne)
    rw [← backhaulTrafficLoad_eq_sum_ue]
    exact mul_nonneg (mul_nonneg (hP_bh j hjne) (div_nonneg hQ hr)) hL

/-- Total system energy consumption $E = \mathrm{CE} + \mathrm{TE}$ combining SBS content caching
energy and wireless access and backhaul transmission energy. -/
noncomputable def totalEnergy {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  cachingEnergy w_ca T Q x + wirelessTxEnergy a p sinr snr P_ue P_bh W Q η x

/-- Unfolding formula for `totalEnergy`. -/
theorem totalEnergy_def {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (η : ℝ) :
    totalEnergy w_ca T Q W a p sinr snr P_ue P_bh η =
      fun x ↦ cachingEnergy w_ca T Q x + wirelessTxEnergy a p sinr snr P_ue P_bh W Q η x :=
  rfl

/-- Evaluation formula for `totalEnergy`. -/
@[simp, grind =]
theorem totalEnergy_apply {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    totalEnergy w_ca T Q W a p sinr snr P_ue P_bh η x =
      cachingEnergy w_ca T Q x + wirelessTxEnergy a p sinr snr P_ue P_bh W Q η x :=
  rfl

/-- Nonnegativity of `totalEnergy` under nonnegative physical parameters, spectrum split
$\eta \in [0, 1]$, and SBS caching variables $x_{jm} \in [0, 1]$ for $j \ne 0$. -/
theorem totalEnergy_nonneg {B U K : ℕ} {w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hw_ca : 0 ≤ w_ca) (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsinr : ∀ i j, 0 ≤ sinr i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j)
    (hP_ue : ∀ i j, 0 ≤ P_ue i j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j)
    (hx0 : ∀ j ≠ 0, ∀ m, 0 ≤ x j m) (hx1 : ∀ j ≠ 0, ∀ m, x j m ≤ 1) :
    0 ≤ totalEnergy w_ca T Q W a p sinr snr P_ue P_bh η x := by
  rw [totalEnergy_apply]
  exact add_nonneg (cachingEnergy_nonneg hw_ca hT hQ hx0)
    (wirelessTxEnergy_nonneg hQ hW hη0 hη1 ha hp hsinr hsnr hP_ue hP_bh hx1)

/-- Closed-form expression for total system energy consumption obtained by substituting the access
and wireless backhaul Shannon rate formulas into `totalEnergy`. -/
noncomputable def totalEnergyClosedForm {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  (∑ j ∈ sbsFinset B, ∑ m : Fin K, w_ca * x j m * T * Q) +
    (∑ j : Fin (B + 1), ∑ i : Fin U,
      P_ue i j *
        ((Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j)) +
    (∑ j ∈ sbsFinset B,
      P_bh j *
        (Q * (B : ℝ) * (∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - x j m)) ^ 2 /
          ((1 - η) * W * Real.logb 2 (1 + snr j))))

/-- Unfolding formula for `totalEnergyClosedForm`. -/
theorem totalEnergyClosedForm_def {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) (η : ℝ) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh η =
      fun x ↦
        (∑ j ∈ sbsFinset B, ∑ m : Fin K, w_ca * x j m * T * Q) +
          (∑ j : Fin (B + 1), ∑ i : Fin U,
            P_ue i j *
              ((Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j)) +
          (∑ j ∈ sbsFinset B,
            P_bh j *
              (Q * (B : ℝ) * (∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - x j m)) ^ 2 /
                ((1 - η) * W * Real.logb 2 (1 + snr j)))) :=
  rfl

/-- Evaluation formula for `totalEnergyClosedForm`. -/
@[simp, grind =]
theorem totalEnergyClosedForm_apply {B U K : ℕ} (w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh η x =
      (∑ j ∈ sbsFinset B, ∑ m : Fin K, w_ca * x j m * T * Q) +
        (∑ j : Fin (B + 1), ∑ i : Fin U,
          P_ue i j *
            ((Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j)) +
        (∑ j ∈ sbsFinset B,
          P_bh j *
            (Q * (B : ℝ) * (∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - x j m)) ^ 2 /
              ((1 - η) * W * Real.logb 2 (1 + snr j)))) :=
  rfl

/-- Nonnegativity of `totalEnergyClosedForm` under nonnegative caching parameters, file size,
bandwidth, spectrum split $\eta \in [0, 1]$, associations, SINR/SNR, transmit powers, and SBS
caching variables. -/
theorem totalEnergyClosedForm_nonneg {B U K : ℕ} {w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hw_ca : 0 ≤ w_ca) (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i j, 0 ≤ a i j) (hsinr : ∀ i j, 0 ≤ sinr i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j)
    (hP_ue : ∀ i j, 0 ≤ P_ue i j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j)
    (hx : ∀ j ≠ 0, ∀ m, 0 ≤ x j m) :
    0 ≤ totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh η x := by
  rw [totalEnergyClosedForm_apply]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun m _ ↦ ?_
    have hxj : 0 ≤ x j m := hx j (mem_sbsFinset_iff.mp hj) m
    positivity
  · refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
    have hlog : 0 ≤ Real.logb 2 (1 + sinr i j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsinr i j])
    have haij : 0 ≤ a i j := ha i j
    have hPij : 0 ≤ P_ue i j := hP_ue i j
    positivity
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjne : j ≠ 0 := mem_sbsFinset_iff.mp hj
    have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsnr j hjne])
    have hPj : 0 ≤ P_bh j := hP_bh j hjne
    positivity

private lemma access_delay_mul_assoc_eq {B U K : ℕ} (Q : ℝ) {W η : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ}
    (hη0 : ∀ i j, 0 < a i j → 0 < η) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_sum : ∑ m : Fin K, p m = 1) (hsinr : ∀ i j, 0 < sinr i j)
    (i : Fin U) (j : Fin (B + 1)) :
    (Q / accessRate a p sinr W η i j) * a i j =
      (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j := by
  rcases (ha i j).eq_or_lt with h0 | haij
  · rw [← h0, mul_zero, mul_zero]
  · have hη_pos : 0 < η := hη0 i j haij
    have hp_pos : 0 < ∑ m : Fin K, p m := by rw [hp_sum]; exact zero_lt_one
    have hL_pos : 0 < accessTrafficLoad a p j :=
      accessTrafficLoad_pos_of_pos (fun i' ↦ ha i' j) ⟨i, haij⟩ hp_pos
    have hr_pos : 0 < accessRate a p sinr W η i j :=
      accessRate_pos hη_pos hW hL_pos (hsinr i j)
    have hlog_pos : 0 < Real.logb 2 (1 + sinr i j) :=
      Real.logb_pos one_lt_two (by linarith [hsinr i j])
    have hL_eq : accessTrafficLoad a p j = ∑ i' : Fin U, a i' j :=
      accessTrafficLoad_eq_sum_assoc a hp_sum j
    have hL_ne : accessTrafficLoad a p j ≠ 0 := hL_pos.ne'
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hW_ne : W ≠ 0 := hW.ne'
    have hlog_ne : Real.logb 2 (1 + sinr i j) ≠ 0 := hlog_pos.ne'
    have hdiv :
        Q / accessRate a p sinr W η i j =
          (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) := by
      have hr_ne : accessRate a p sinr W η i j ≠ 0 := hr_pos.ne'
      rw [accessRate_apply] at hr_ne ⊢
      rw [← hL_eq]
      field_simp
    rw [hdiv]

private lemma backhaul_delay_mul_load_eq {B U K : ℕ} (Q : ℝ) {W η : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ} {snr : Fin (B + 1) → ℝ}
    {x : Fin (B + 1) → Fin K → ℝ}
    (hη1 : ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j) (hp_nonneg : ∀ m, 0 ≤ p m)
    (hsnr : ∀ j ≠ 0, 0 < snr j) (hx : ∀ j m, x j m ≤ 1)
    {j : Fin (B + 1)} (hj_mem : j ∈ sbsFinset B) :
    (Q / backhaulRate a p snr W η x j) * backhaulTrafficLoad a p x j =
      Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
        ((1 - η) * W * Real.logb 2 (1 + snr j)) := by
  have hj : j ≠ 0 := mem_sbsFinset_iff.mp hj_mem
  have hB : 0 < B := sbsFinset_nonempty_iff.mp ⟨j, hj_mem⟩
  have hL_nonneg : 0 ≤ backhaulTrafficLoad a p x j :=
    backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp_nonneg (fun m ↦ hx j m)
  rcases hL_nonneg.eq_or_lt with h0 | hL_pos
  · rw [← h0]
    simp
  · have hη_lt : η < 1 := hη1 j hj hL_pos
    have hr_pos : 0 < backhaulRate a p snr W η x j :=
      backhaulRate_pos hB hη_lt hW hL_pos (hsnr j hj)
    have h1η_ne : 1 - η ≠ 0 := (sub_pos.mpr hη_lt).ne'
    have hW_ne : W ≠ 0 := hW.ne'
    have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
    have hL_ne : backhaulTrafficLoad a p x j ≠ 0 := hL_pos.ne'
    have hlog_ne : Real.logb 2 (1 + snr j) ≠ 0 :=
      (Real.logb_pos one_lt_two (by linarith [hsnr j hj])).ne'
    have hr_ne : backhaulRate a p snr W η x j ≠ 0 := hr_pos.ne'
    rw [backhaulRate_apply] at hr_ne ⊢
    field_simp

/-- **Closed-form identity for total system energy consumption**: under positive system bandwidth,
normalized file popularities, positive link SINR/SNR, and active spectrum shares ($\eta > 0$ when
an access link has positive association weight, and $\eta < 1$ when an SBS has positive cache-miss
backhaul load), `totalEnergy` equals `totalEnergyClosedForm`. -/
theorem totalEnergy_eq_totalEnergyClosedForm {B U K : ℕ} {w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη0 : ∀ i j, 0 < a i j → 0 < η)
    (hη1 : ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hx : ∀ j m, x j m ≤ 1) :
    totalEnergy w_ca T Q W a p sinr snr P_ue P_bh η x =
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh η x := by
  rw [totalEnergy_apply, cachingEnergy_apply, wirelessTxEnergy_apply, totalEnergyClosedForm_apply,
    add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sbsCachingEnergy_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [accessTxEnergyBS_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_p : ∑ m : Fin K, a i j * p m = a i j := by
      rw [← Finset.mul_sum, hp_sum, mul_one]
    rw [hsum_p, access_delay_mul_assoc_eq Q hη0 hW ha hp_sum hsinr i j]
  · rw [backhaulTxEnergy_apply]
    refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
    rw [← backhaulTrafficLoad_eq_sum_ue, mul_assoc,
      backhaul_delay_mul_load_eq Q hη1 hW ha hp_nonneg hsnr hx hj_mem]
    have hload_comm :
        backhaulTrafficLoad a p x j =
          ∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - x j m) := by
      rw [backhaulTrafficLoad_apply]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hload_comm]

/-- Specialization of `totalEnergy_eq_totalEnergyClosedForm` to interior spectrum splits
$\eta \in (0, 1)$. -/
theorem totalEnergy_eq_totalEnergyClosedForm_of_mem_Ioo {B U K : ℕ} {w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hx : ∀ j m, x j m ≤ 1) :
    totalEnergy w_ca T Q W a p sinr snr P_ue P_bh η x =
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh η x :=
  totalEnergy_eq_totalEnergyClosedForm (fun _ _ _ ↦ hη.1) (fun _ _ _ ↦ hη.2)
    hW ha hp_nonneg hp_sum hsinr hsnr hx

end WirelessEnergy

/-! ### 3. Per-Request and Aggregated Delivery Delay -/

section DeliveryDelay

/-- Per-request content delivery delay $d_{ij}^m$ when user $i$ associated with base station $j$
requests file $m$: equal to the wireless access delay $Q / r_{ij}^a$ at the fiber-backhauled center
MBS ($j = 0$), plus the cache-miss wireless backhaul delay $(Q / r_{j0}^b)(1 - x_{jm})$ at any SBS
($j \ne 0$). -/
noncomputable def requestDelay {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (i : Fin U) (j : Fin (B + 1)) (m : Fin K) : ℝ :=
  Q / accessRate a p sinr W η i j +
    if j = 0 then 0 else (Q / backhaulRate a p snr W η x j) * (1 - x j m)

/-- Unfolding formula for `requestDelay`. -/
theorem requestDelay_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    requestDelay a p sinr snr W Q η x =
      fun i j m ↦ Q / accessRate a p sinr W η i j +
        if j = 0 then 0 else (Q / backhaulRate a p snr W η x j) * (1 - x j m) :=
  rfl

/-- Evaluation formula for `requestDelay`. -/
@[simp, grind =]
theorem requestDelay_apply {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (i : Fin U) (j : Fin (B + 1)) (m : Fin K) :
    requestDelay a p sinr snr W Q η x i j m =
      Q / accessRate a p sinr W η i j +
        if j = 0 then 0 else (Q / backhaulRate a p snr W η x j) * (1 - x j m) :=
  rfl

/-- At the fiber-connected center MBS ($j = 0$), `requestDelay` equals the access transmission
delay $Q / r_{i0}^a$. -/
theorem requestDelay_zero {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W Q η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) (i : Fin U) (m : Fin K) :
    requestDelay a p sinr snr W Q η x i 0 m = Q / accessRate a p sinr W η i 0 := by
  simp [requestDelay_apply]

/-- At any small cell base station ($j \ne 0$), `requestDelay` adds the wireless backhaul cache-miss
delay $(Q / r_{j0}^b)(1 - x_{jm})$ to the access delay $Q / r_{ij}^a$. -/
theorem requestDelay_of_ne_zero {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ} {W Q η : ℝ}
    {x : Fin (B + 1) → Fin K → ℝ} {i : Fin U} {j : Fin (B + 1)} {m : Fin K}
    (hj : j ≠ 0) :
    requestDelay a p sinr snr W Q η x i j m =
      Q / accessRate a p sinr W η i j + (Q / backhaulRate a p snr W η x j) * (1 - x j m) := by
  rw [requestDelay_apply, ite_eq_right hj]

/-- When all catalog files are stored at the MBS core data center ($x_{0m} = 1$ for every $m$),
`requestDelay` coincides across all base stations $j \in \mathcal{B}$ with the printed two-term
formula $Q / r_{ij}^a + (Q / r_{j0}^b)(1 - x_{jm})$. -/
theorem requestDelay_eq_printed_of_mbs_full_cache {B U K : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ} {W Q η : ℝ}
    {x : Fin (B + 1) → Fin K → ℝ} (hx0 : ∀ m, x 0 m = 1)
    (i : Fin U) (j : Fin (B + 1)) (m : Fin K) :
    requestDelay a p sinr snr W Q η x i j m =
      Q / accessRate a p sinr W η i j + (Q / backhaulRate a p snr W η x j) * (1 - x j m) := by
  rw [requestDelay_apply]
  split_ifs with hj
  · subst hj
    simp [hx0 m]
  · rfl

/-- Nonnegativity of `requestDelay` under nonnegative file size, bandwidth, spectrum split
$\eta \in [0, 1]$, associations, popularities, SINR/SNR, and SBS caching variables bounded above
by $1$. -/
theorem requestDelay_nonneg {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ} {W Q η : ℝ}
    {x : Fin (B + 1) → Fin K → ℝ} {i : Fin U} {j : Fin (B + 1)} {m : Fin K}
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i' j', 0 ≤ a i' j') (hp : ∀ m', 0 ≤ p m')
    (hsinr : 0 ≤ sinr i j) (hsnr : j ≠ 0 → 0 ≤ snr j)
    (hx : j ≠ 0 → ∀ m', x j m' ≤ 1) :
    0 ≤ requestDelay a p sinr snr W Q η x i j m := by
  rw [requestDelay_apply]
  have hr_a : 0 ≤ accessRate a p sinr W η i j :=
    accessRate_nonneg hη0 hW (accessTrafficLoad_nonneg (fun i' ↦ ha i' j) hp) hsinr
  refine add_nonneg (div_nonneg hQ hr_a) ?_
  split_ifs with hj
  · exact le_rfl
  · have hL : 0 ≤ backhaulTrafficLoad a p x j :=
      backhaulTrafficLoad_nonneg (fun i' ↦ ha i' j) hp (hx hj)
    have hr_b : 0 ≤ backhaulRate a p snr W η x j :=
      backhaulRate_nonneg hη1 hW hL (hsnr hj)
    exact mul_nonneg (div_nonneg hQ hr_b) (sub_nonneg.mpr (hx hj m))

/-- Aggregated expected content delivery delay
$D = \sum_{j \in \mathcal{B}} \sum_{i \in \mathcal{U}} \sum_{m \in \mathcal{K}} p_m a_{ij} d_{ij}^m$
across all base stations, users, and catalog files. -/
noncomputable def aggregatedDelay {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  ∑ j : Fin (B + 1), ∑ i : Fin U, ∑ m : Fin K,
    p m * a i j * requestDelay a p sinr snr W Q η x i j m

/-- Unfolding formula for `aggregatedDelay`. -/
theorem aggregatedDelay_def {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (η : ℝ) :
    aggregatedDelay Q W a p sinr snr η =
      fun x ↦ ∑ j : Fin (B + 1), ∑ i : Fin U, ∑ m : Fin K,
        p m * a i j * requestDelay a p sinr snr W Q η x i j m :=
  rfl

/-- Evaluation formula for `aggregatedDelay`. -/
@[simp, grind =]
theorem aggregatedDelay_apply {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    aggregatedDelay Q W a p sinr snr η x =
      ∑ j : Fin (B + 1), ∑ i : Fin U, ∑ m : Fin K,
        p m * a i j * requestDelay a p sinr snr W Q η x i j m :=
  rfl

/-- Nonnegativity of `aggregatedDelay` under nonnegative file size, bandwidth, spectrum split
$\eta \in [0, 1]$, associations, popularities, SINR/SNR, and SBS caching variables bounded above
by $1$. -/
theorem aggregatedDelay_nonneg {B U K : ℕ} {Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsinr : ∀ i j, 0 ≤ sinr i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j)
    (hx : ∀ j ≠ 0, ∀ m, x j m ≤ 1) :
    0 ≤ aggregatedDelay Q W a p sinr snr η x := by
  rw [aggregatedDelay_apply]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hp m) (ha i j))
    (requestDelay_nonneg hQ hW hη0 hη1 ha hp (hsinr i j) (hsnr j) (hx j))

/-- Closed-form expression for aggregated delivery delay obtained by substituting the access and
wireless backhaul Shannon rate formulas into `aggregatedDelay`. -/
noncomputable def aggregatedDelayClosedForm {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  (∑ j : Fin (B + 1), ∑ i : Fin U,
      (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j) +
    (∑ j ∈ sbsFinset B,
      Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
        ((1 - η) * W * Real.logb 2 (1 + snr j)))

/-- Unfolding formula for `aggregatedDelayClosedForm`. -/
theorem aggregatedDelayClosedForm_def {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (η : ℝ) :
    aggregatedDelayClosedForm Q W a p sinr snr η =
      fun x ↦
        (∑ j : Fin (B + 1), ∑ i : Fin U,
            (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j) +
          (∑ j ∈ sbsFinset B,
            Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
              ((1 - η) * W * Real.logb 2 (1 + snr j))) :=
  rfl

/-- Evaluation formula for `aggregatedDelayClosedForm`. -/
@[simp, grind =]
theorem aggregatedDelayClosedForm_apply {B U K : ℕ} (Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    aggregatedDelayClosedForm Q W a p sinr snr η x =
      (∑ j : Fin (B + 1), ∑ i : Fin U,
          (Q * ∑ i' : Fin U, a i' j) / (η * W * Real.logb 2 (1 + sinr i j)) * a i j) +
        (∑ j ∈ sbsFinset B,
          Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 /
            ((1 - η) * W * Real.logb 2 (1 + snr j))) :=
  rfl

/-- Nonnegativity of `aggregatedDelayClosedForm` under nonnegative file size, bandwidth, spectrum
split $\eta \in [0, 1]$, associations, and link SINR/SNR. -/
theorem aggregatedDelayClosedForm_nonneg {B U K : ℕ} {Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ i j, 0 ≤ a i j) (hsinr : ∀ i j, 0 ≤ sinr i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j) :
    0 ≤ aggregatedDelayClosedForm Q W a p sinr snr η x := by
  rw [aggregatedDelayClosedForm_apply]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
    have hlog : 0 ≤ Real.logb 2 (1 + sinr i j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsinr i j])
    have haij : 0 ≤ a i j := ha i j
    positivity
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjne : j ≠ 0 := mem_sbsFinset_iff.mp hj
    have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsnr j hjne])
    positivity

/-- **Closed-form identity for aggregated delivery delay**: under positive system bandwidth,
normalized file popularities, positive link SINR/SNR, and active spectrum shares ($\eta > 0$ when
an access link has positive association weight, and $\eta < 1$ when an SBS has positive cache-miss
backhaul load), `aggregatedDelay` equals `aggregatedDelayClosedForm`. -/
theorem aggregatedDelay_eq_aggregatedDelayClosedForm {B U K : ℕ} {Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη0 : ∀ i j, 0 < a i j → 0 < η)
    (hη1 : ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hx : ∀ j m, x j m ≤ 1) :
    aggregatedDelay Q W a p sinr snr η x =
      aggregatedDelayClosedForm Q W a p sinr snr η x := by
  rw [aggregatedDelay_apply, aggregatedDelayClosedForm_apply]
  simp_rw [requestDelay_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_m :
        ∑ m : Fin K, p m * a i j * (Q / accessRate a p sinr W η i j) =
          (∑ m : Fin K, p m) * ((Q / accessRate a p sinr W η i j) * a i j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsum_m, hp_sum, one_mul, access_delay_mul_assoc_eq Q hη0 hW ha hp_sum hsinr i j]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (B + 1))), ← sbsFinset_def B]
    have hzero :
        (∑ i : Fin U, ∑ m : Fin K,
          p m * a i 0 *
            (if (0 : Fin (B + 1)) = 0 then 0
              else (Q / backhaulRate a p snr W η x 0) * (1 - x 0 m))) = 0 := by
      simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
    have hj : j ≠ 0 := mem_sbsFinset_iff.mp hj_mem
    have hpull :
        (∑ i : Fin U, ∑ m : Fin K,
          p m * a i j *
            (if j = 0 then 0 else (Q / backhaulRate a p snr W η x j) * (1 - x j m))) =
          (Q / backhaulRate a p snr W η x j) *
            ∑ i : Fin U, ∑ m : Fin K, a i j * p m * (1 - x j m) := by
      simp_rw [ite_eq_right hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hpull, ← backhaulTrafficLoad_eq_sum_ue,
      backhaul_delay_mul_load_eq Q hη1 hW ha hp_nonneg hsnr hx hj_mem]

/-- Specialization of `aggregatedDelay_eq_aggregatedDelayClosedForm` to interior spectrum splits
$\eta \in (0, 1)$. -/
theorem aggregatedDelay_eq_aggregatedDelayClosedForm_of_mem_Ioo {B U K : ℕ} {Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hx : ∀ j m, x j m ≤ 1) :
    aggregatedDelay Q W a p sinr snr η x =
      aggregatedDelayClosedForm Q W a p sinr snr η x :=
  aggregatedDelay_eq_aggregatedDelayClosedForm (fun _ _ _ ↦ hη.1) (fun _ _ _ ↦ hη.2)
    hW ha hp_nonneg hp_sum hsinr hsnr hx

end DeliveryDelay

/-! ### 4. Joint Convexity and Rotated Second-Order Cone Epigraph Reformulation -/

section SecondOrderConeConvexity

/-- The quadratic-over-linear perspective function $(u, t) \mapsto u^2 / t$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def quadOverLin (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 / z.2

/-- Unfolding formula for `quadOverLin`. -/
theorem quadOverLin_def : quadOverLin = fun z : ℝ × ℝ ↦ z.1 ^ 2 / z.2 :=
  rfl

/-- Evaluation formula for `quadOverLin`. -/
@[simp, grind =]
theorem quadOverLin_apply (z : ℝ × ℝ) : quadOverLin z = z.1 ^ 2 / z.2 :=
  rfl

/-- Strict convexity of the reciprocal function $\eta \mapsto \eta^{-1}$ on the open positive ray
$(0, \infty)$. -/
theorem strictConvexOn_inv_Ioi : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun η : ℝ ↦ η⁻¹) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  have haxby : 0 < a * x + b * y := by positivity
  have hxy_pos : 0 < x * y := mul_pos hx hy
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, mul_one_div, mul_one_div,
    div_add_div _ _ hx.ne' hy.ne', div_lt_div_iff₀ haxby hxy_pos]
  have hid :
      (a * x + b * y) * (a * y + x * b) - (a + b) ^ 2 * (x * y) =
        a * b * (x - y) ^ 2 := by
    ring
  rw [hab, one_pow] at hid
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- Convexity of the reciprocal function $\eta \mapsto \eta^{-1}$ on $(0, \infty)$. -/
theorem convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun η : ℝ ↦ η⁻¹) :=
  strictConvexOn_inv_Ioi.convexOn

/-- Joint convexity of `quadOverLin` $(u, t) \mapsto u^2 / t$ on the upper half-plane
$\mathbb{R} \times (0, \infty)$. -/
theorem convexOn_quadOverLin :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) quadOverLin := by
  refine ⟨convex_univ.prod (convex_Ioi (0 : ℝ)), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  rcases z₁ with ⟨u₁, t₁⟩
  rcases z₂ with ⟨u₂, t₂⟩
  have ht₁ : 0 < t₁ := hz₁.2
  have ht₂ : 0 < t₂ := hz₂.2
  have hatb : 0 < a * t₁ + b * t₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · have hat₁ : 0 < a * t₁ := mul_pos ha_pos ht₁
      have hbt₂ : 0 ≤ b * t₂ := mul_nonneg hb ht₂.le
      linarith
  change quadOverLin (a * u₁ + b * u₂, a * t₁ + b * t₂) ≤
    a * quadOverLin (u₁, t₁) + b * quadOverLin (u₂, t₂)
  rw [quadOverLin_apply, quadOverLin_apply, quadOverLin_apply]
  have hrhs :
      a * (u₁ ^ 2 / t₁) + b * (u₂ ^ 2 / t₂) =
        (a * u₁ ^ 2 * t₂ + b * u₂ ^ 2 * t₁) / (t₁ * t₂) := by
    field_simp [ht₁.ne', ht₂.ne']
  rw [hrhs, div_le_div_iff₀ hatb (mul_pos ht₁ ht₂)]
  have hid :
      (a * u₁ ^ 2 * t₂ + b * u₂ ^ 2 * t₁) * (a * t₁ + b * t₂) -
          (a * u₁ + b * u₂) ^ 2 * (t₁ * t₂) =
        a * b * (u₁ * t₂ - u₂ * t₁) ^ 2 := by
    ring
  have hnonneg : 0 ≤ a * b * (u₁ * t₂ - u₂ * t₁) ^ 2 := by positivity
  linarith

/-- **Rotated second-order cone characterization of the quadratic-over-linear epigraph**: for
$t > 0$ and $s \ge 0$, the epigraph inequality $u^2 / t \le s$ holds if and only if
$((t / 2, s), u)$ belongs to `ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem quadOverLin_le_iff_mem_rotatedSecondOrderCone {u t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    quadOverLin (u, t) ≤ s ↔
      WithLp.toLp 2 (WithLp.toLp 2 (t / 2, s), u) ∈ ProperCone.rotatedSecondOrderCone ℝ := by
  rw [quadOverLin_apply, ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  rw [div_le_iff₀ ht]
  refine ⟨fun h ↦ ⟨by positivity, hs, by linarith⟩, fun ⟨_, _, h⟩ ↦ by linarith⟩

/-- **Rotated second-order cone characterization of the reciprocal epigraph**: for $\eta > 0$ and
$s \ge 0$, the hyperbolic inequality $\eta^{-1} \le s$ holds if and only if $((\eta / 2, s), 1)$
belongs to `ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem inv_le_iff_mem_rotatedSecondOrderCone {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) :
    η⁻¹ ≤ s ↔
      WithLp.toLp 2 (WithLp.toLp 2 (η / 2, s), (1 : ℝ)) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  rw [← quadOverLin_le_iff_mem_rotatedSecondOrderCone hη hs, quadOverLin_apply, one_pow,
    inv_eq_one_div]

private lemma convexOn_add_fun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f g : E → ℝ} (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (fun u ↦ f u + g u) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h₁ := hf.2 hx hy ha hb hab
  have h₂ := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  linarith

private lemma convexOn_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun u ↦ ∑ i ∈ t, f i u) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hs
  | insert i₀ t' hi₀ ih =>
    have hhead : ConvexOn ℝ s (f i₀) := hf i₀ (Finset.mem_insert_self i₀ t')
    have htail : ConvexOn ℝ s (fun u ↦ ∑ i ∈ t', f i u) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hi₀] using convexOn_add_fun hhead htail

private lemma convex_ioo_fst_domain (B K : ℕ) :
    Convex ℝ {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1} :=
  (convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ (Fin (B + 1) → Fin K → ℝ))

private lemma convexOn_inv_fst_ioo (B K : ℕ) :
    ConvexOn ℝ {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1}
      (fun u ↦ (u.1)⁻¹) := by
  have hcomp :
      ConvexOn ℝ ((LinearMap.fst ℝ ℝ (Fin (B + 1) → Fin K → ℝ)).toAffineMap ⁻¹' Set.Ioi (0 : ℝ))
        ((fun η : ℝ ↦ η⁻¹) ∘ (LinearMap.fst ℝ ℝ (Fin (B + 1) → Fin K → ℝ)).toAffineMap) :=
    convexOn_inv_Ioi.comp_affineMap _
  exact hcomp.subset (fun _ hu ↦ hu.1) (convex_ioo_fst_domain B K)

private lemma convexOn_backhaul_quad_ioo {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ)
    (p : Fin K → ℝ) (j : Fin (B + 1)) :
    ConvexOn ℝ {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1}
      (fun u ↦ (backhaulTrafficLoad a p u.2 j) ^ 2 / (1 - u.1)) := by
  refine ⟨convex_ioo_fst_domain B K, fun u hu v hv α β hα hβ hαβ ↦ ?_⟩
  have htu : 0 < 1 - u.1 := sub_pos.mpr hu.2
  have htv : 0 < 1 - v.1 := sub_pos.mpr hv.2
  have hload_aff :
      backhaulTrafficLoad a p (α • u + β • v).2 j =
        α * backhaulTrafficLoad a p u.2 j + β * backhaulTrafficLoad a p v.2 j := by
    rw [backhaulTrafficLoad_apply, backhaulTrafficLoad_apply, backhaulTrafficLoad_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (1 - (α * u.2 j m + β * v.2 j m)) * ∑ i : Fin U, p m * a i j
          = ((α + β) - (α * u.2 j m + β * v.2 j m)) * ∑ i : Fin U, p m * a i j := by
            rw [hαβ]
      _ = α * ((1 - u.2 j m) * ∑ i : Fin U, p m * a i j) +
            β * ((1 - v.2 j m) * ∑ i : Fin U, p m * a i j) := by
            ring
  have ht_aff : 1 - (α • u + β • v).1 = α * (1 - u.1) + β * (1 - v.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  have hq :=
    convexOn_quadOverLin.2
      (x := (backhaulTrafficLoad a p u.2 j, 1 - u.1)) ⟨ trivial, htu ⟩
      (y := (backhaulTrafficLoad a p v.2 j, 1 - v.1)) ⟨ trivial, htv ⟩
      hα hβ hαβ
  simpa only [quadOverLin_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hload_aff, ht_aff]
    using hq

/-- **Joint convexity of the closed-form energy objective**: for nonnegative file size, positive
bandwidth, nonnegative user associations, positive link SINR/SNR, and nonnegative access and
backhaul transmit powers, $(\eta, x) \mapsto \mathrm{totalEnergyClosedForm}\cdots \eta\, x$ is
jointly convex on $\{(\eta, x) \mid \eta \in (0, 1)\}$. -/
theorem convexOn_totalEnergyClosedForm {B U K : ℕ} {w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    (hQ : 0 ≤ Q) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 ≤ P_ue i j) (hP_bh : ∀ j ≠ 0, 0 ≤ P_bh j) :
    ConvexOn ℝ {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1}
      (fun u ↦ totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2) := by
  let dom : Set (ℝ × (Fin (B + 1) → Fin K → ℝ)) :=
    {u | u.1 ∈ Set.Ioo (0 : ℝ) 1}
  have hdom : Convex ℝ dom := convex_ioo_fst_domain B K
  have hca : ConvexOn ℝ dom
      (fun u ↦ ∑ j ∈ sbsFinset B, ∑ m : Fin K, w_ca * u.2 j m * T * Q) := by
    refine ⟨hdom, fun u _ v _ α β _ _ _ ↦ ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hac : ConvexOn ℝ dom
      (fun u ↦ ∑ j : Fin (B + 1), ∑ i : Fin U,
        P_ue i j *
          ((Q * ∑ i' : Fin U, a i' j) / (u.1 * W * Real.logb 2 (1 + sinr i j)) * a i j)) := by
    refine convexOn_finset_sum hdom Finset.univ fun j _ ↦
      convexOn_finset_sum hdom Finset.univ fun i _ ↦ ?_
    let c : ℝ :=
      P_ue i j * ((Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j)
    have hc : 0 ≤ c := by
      have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
      have hlog : 0 < Real.logb 2 (1 + sinr i j) :=
        Real.logb_pos one_lt_two (by linarith [hsinr i j])
      have haij : 0 ≤ a i j := ha i j
      have hPij : 0 ≤ P_ue i j := hP_ue i j
      dsimp only [c]
      positivity
    have hsmul : ConvexOn ℝ dom (fun u ↦ c • (u.1)⁻¹) :=
      (convexOn_inv_fst_ioo B K).smul hc
    refine hsmul.congr fun u _ ↦ ?_
    dsimp only [c]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have hbh : ConvexOn ℝ dom
      (fun u ↦ ∑ j ∈ sbsFinset B,
        P_bh j *
          (Q * (B : ℝ) * (∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - u.2 j m)) ^ 2 /
            ((1 - u.1) * W * Real.logb 2 (1 + snr j)))) := by
    refine convexOn_finset_sum hdom (sbsFinset B) fun j hj_mem ↦ ?_
    have hj : j ≠ 0 := mem_sbsFinset_iff.mp hj_mem
    let d : ℝ := P_bh j * (Q * (B : ℝ) / (W * Real.logb 2 (1 + snr j)))
    have hd : 0 ≤ d := by
      have hlog : 0 < Real.logb 2 (1 + snr j) :=
        Real.logb_pos one_lt_two (by linarith [hsnr j hj])
      have hPj : 0 ≤ P_bh j := hP_bh j hj
      dsimp only [d]
      positivity
    have hsmul : ConvexOn ℝ dom (fun u ↦ d • ((backhaulTrafficLoad a p u.2 j) ^ 2 / (1 - u.1))) :=
      (convexOn_backhaul_quad_ioo a p j).smul hd
    refine hsmul.congr fun u _ ↦ ?_
    have hload_comm :
        backhaulTrafficLoad a p u.2 j =
          ∑ m : Fin K, (∑ i : Fin U, p m * a i j) * (1 - u.2 j m) := by
      rw [backhaulTrafficLoad_apply]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    dsimp only [d]
    rw [hload_comm]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  simpa only [totalEnergyClosedForm_apply] using
    convexOn_add_fun (convexOn_add_fun hca hac) hbh

/-- **Joint convexity of the closed-form aggregated delay objective**: for nonnegative file size,
positive bandwidth, nonnegative user associations, and positive link SINR/SNR,
$(\eta, x) \mapsto \mathrm{aggregatedDelayClosedForm}\cdots \eta\, x$ is jointly convex on
$\{(\eta, x) \mid \eta \in (0, 1)\}$. -/
theorem convexOn_aggregatedDelayClosedForm {B U K : ℕ} {Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    (hQ : 0 ≤ Q) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j) :
    ConvexOn ℝ {u : ℝ × (Fin (B + 1) → Fin K → ℝ) | u.1 ∈ Set.Ioo (0 : ℝ) 1}
      (fun u ↦ aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2) := by
  let dom : Set (ℝ × (Fin (B + 1) → Fin K → ℝ)) :=
    {u | u.1 ∈ Set.Ioo (0 : ℝ) 1}
  have hdom : Convex ℝ dom := convex_ioo_fst_domain B K
  have hac : ConvexOn ℝ dom
      (fun u ↦ ∑ j : Fin (B + 1), ∑ i : Fin U,
        (Q * ∑ i' : Fin U, a i' j) / (u.1 * W * Real.logb 2 (1 + sinr i j)) * a i j) := by
    refine convexOn_finset_sum hdom Finset.univ fun j _ ↦
      convexOn_finset_sum hdom Finset.univ fun i _ ↦ ?_
    let c : ℝ := (Q * ∑ i' : Fin U, a i' j) / (W * Real.logb 2 (1 + sinr i j)) * a i j
    have hc : 0 ≤ c := by
      have hsum : 0 ≤ ∑ i' : Fin U, a i' j := Finset.sum_nonneg fun i' _ ↦ ha i' j
      have hlog : 0 < Real.logb 2 (1 + sinr i j) :=
        Real.logb_pos one_lt_two (by linarith [hsinr i j])
      have haij : 0 ≤ a i j := ha i j
      dsimp only [c]
      positivity
    have hsmul : ConvexOn ℝ dom (fun u ↦ c • (u.1)⁻¹) :=
      (convexOn_inv_fst_ioo B K).smul hc
    refine hsmul.congr fun u _ ↦ ?_
    dsimp only [c]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have hbh : ConvexOn ℝ dom
      (fun u ↦ ∑ j ∈ sbsFinset B,
        Q * (B : ℝ) * (backhaulTrafficLoad a p u.2 j) ^ 2 /
          ((1 - u.1) * W * Real.logb 2 (1 + snr j))) := by
    refine convexOn_finset_sum hdom (sbsFinset B) fun j hj_mem ↦ ?_
    have hj : j ≠ 0 := mem_sbsFinset_iff.mp hj_mem
    let d : ℝ := Q * (B : ℝ) / (W * Real.logb 2 (1 + snr j))
    have hd : 0 ≤ d := by
      have hlog : 0 < Real.logb 2 (1 + snr j) :=
        Real.logb_pos one_lt_two (by linarith [hsnr j hj])
      dsimp only [d]
      positivity
    have hsmul : ConvexOn ℝ dom (fun u ↦ d • ((backhaulTrafficLoad a p u.2 j) ^ 2 / (1 - u.1))) :=
      (convexOn_backhaul_quad_ioo a p j).smul hd
    refine hsmul.congr fun u _ ↦ ?_
    dsimp only [d]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  simpa only [aggregatedDelayClosedForm_apply] using convexOn_add_fun hac hbh

end SecondOrderConeConvexity

end Papers.arxiv_2201_08308
