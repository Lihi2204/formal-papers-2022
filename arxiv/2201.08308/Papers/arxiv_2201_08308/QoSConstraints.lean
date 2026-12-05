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

public import Papers.arxiv_2201_08308.NetworkChannel

/-!
# Optimization Constraints, QoS Characterizations, and Feasible Sets

This module formalizes the caching placement, per-SBS storage capacity, mmWave bandwidth
partitioning, active-link positivity, access-link user Quality-of-Service (QoS), and wireless
backhaul QoS constraints from Wen Shang and Vasilis Friderikos,
*The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*,
arXiv:2201.08308v1, together with their continuous relaxations, affine cleared-denominator
equivalences, closed-form bandwidth interval bounds, mixed-integer and convex-relaxed feasible
sets, baseline cache matrices, and greedy Zipf cache optimality.

## Main declarations

- **Caching, storage capacity, and bandwidth-split constraints**:
  - `Papers.arxiv_2201_08308.IsBinaryCache` and `Papers.arxiv_2201_08308.IsRelaxedCache`:
    binary $\{0, 1\}$ caching constraint and its continuous $[0, 1]$ box relaxation, with
    `IsBinaryCache.isRelaxedCache`, `finite_setOf_isBinaryCache`, and
    `convex_setOf_isRelaxedCache`.
  - `Papers.arxiv_2201_08308.IsCapacityFeasible`: per-SBS file-count capacity bound
    $\sum_{m \in \mathcal{K}} x_{jm} \le N$ for $j \ne 0$, with `IsCapacityFeasible.mono` and
    `convex_setOf_isCapacityFeasible`.
  - `Papers.arxiv_2201_08308.IsBandwidthFraction` and
    `Papers.arxiv_2201_08308.IsBandwidthActive`: spectrum fraction bound $\eta \in [0, 1]$ and
    active-link positivity guard ensuring nonzero access bandwidth when user associations exist and
    nonzero backhaul bandwidth whenever an SBS experiences positive cache-miss backhaul load.
- **Access-link QoS constraint, literal-reading infeasibility, and lower bound `etaMinQoS`**:
  - `Papers.arxiv_2201_08308.IsLiteralAccessQoS` and
    `Papers.arxiv_2201_08308.not_isLiteralAccessQoS_of_singleAssociation`: universal
    $(i, j)$-pair reading $r_{ij}^a a_{ij} \ge \gamma_i$ and proof of its infeasibility on any
    two-tier HetNet ($B > 0$) under single-BS association with at least one positive user rate
    demand $\gamma_i > 0$.
  - `Papers.arxiv_2201_08308.IsAccessQoS`,
    `Papers.arxiv_2201_08308.isAccessQoS_iff_forall_eq_one`, and
    `Papers.arxiv_2201_08308.isAccessQoS_iff_mul_le`: per-user access QoS constraint
    $\sum_{j \in \mathcal{B}} r_{ij}^a a_{ij} \ge \gamma_i$ and its equivalences with the
    serving-link form ($a_{ij} = 1 \implies r_{ij}^a \ge \gamma_i$) and indicator-scaled form
    ($r_{ij}^a a_{ij} \ge \gamma_i a_{ij}$) under `IsSingleAssociation`.
  - `Papers.arxiv_2201_08308.etaMinQoS` and
    `Papers.arxiv_2201_08308.isAccessQoS_iff_etaMinQoS_le`: explicit nonnegative lower bound on
    the access bandwidth fraction $\eta$ characterizing `IsAccessQoS`.
  - `Papers.arxiv_2201_08308.erratum14dBsPos`, `Papers.arxiv_2201_08308.erratum14dUePos`,
    `Papers.arxiv_2201_08308.erratum14dAssoc`, `Papers.arxiv_2201_08308.erratum14dSINR`,
    `Papers.arxiv_2201_08308.erratum14dSNR`, `Papers.arxiv_2201_08308.erratum14dGamma`,
    `Papers.arxiv_2201_08308.erratum14d_literal_infeasible`, and
    `Papers.arxiv_2201_08308.erratum14d_repaired_feasible`: concrete 2D Euclidean HetNet witness
    satisfying all Table I physical assumptions on which `IsLiteralAccessQoS` is infeasible for
    every $\eta \in \mathbb{R}$ while `IsAccessQoS` holds at $\eta = 1 / 2$.
- **Wireless backhaul QoS constraint, affine equivalence, and upper bound `etaMaxQoS`**:
  - `Papers.arxiv_2201_08308.IsBackhaulQoS`,
    `Papers.arxiv_2201_08308.isBackhaulQoS_iff_affine`,
    `Papers.arxiv_2201_08308.etaMaxQoS`, and
    `Papers.arxiv_2201_08308.isBackhaulQoS_iff_le_etaMaxQoS`: active-backhaul QoS constraint
    $r_{j0}^b \ge \tau_j$ for SBSs $j \ne 0$ with positive cache-miss load, its exact equivalence
    with the cleared-denominator affine inequality across both positive-load and full-cache-hit
    regimes, and the explicit bandwidth upper bound `etaMaxQoS`.
  - `Papers.arxiv_2201_08308.isAccessQoS_and_isBackhaulQoS_iff_mem_Icc` and
    `Papers.arxiv_2201_08308.isBandwidthActive_of_pos_qos`: closed-interval characterization
    $\eta \in [\eta_{\min}, \eta_{\max}]$ and automatic satisfaction of `IsBandwidthActive` under
    strictly positive QoS thresholds.
- **Feasible sets, convexity of continuous relaxation, and baseline cache matrices**:
  - `Papers.arxiv_2201_08308.feasibleSet` and
    `Papers.arxiv_2201_08308.relaxedFeasibleSet`: mixed-integer feasible set and its continuous
    relaxation over $(\eta, x)$, with `feasibleSet_mono_capacity`,
    `feasibleSet_subset_relaxedFeasibleSet`, `convex_relaxedFeasibleSet`, and concrete non-vacuity
    witness `erratum14d_feasibleSet_mem`.
  - `Papers.arxiv_2201_08308.noCacheMatrix`, `Papers.arxiv_2201_08308.topNCache`,
    `Papers.arxiv_2201_08308.backhaulTrafficLoad_topNCache_le`, and
    `Papers.arxiv_2201_08308.backhaulTrafficLoad_topNCache_le_zipf`: empty-cache and top-$N$
    popularity-rank cache matrices, binary/capacity feasibility, and proof that `topNCache`
    minimizes wireless backhaul traffic load at every SBS among all relaxed capacity-feasible cache
    placements for any nonincreasing popularity distribution (including `zipfProb` with $r \ge 0$).

## Source correspondence

Source file: `EDPareto.tex` (arXiv:2201.08308v1):

- Section III (`\label{problem}`), Constraints `\label{con:a}`–`\label{con:c}` (lines 198–211,
  221–222): `Papers.arxiv_2201_08308.IsBinaryCache`,
  `Papers.arxiv_2201_08308.IsRelaxedCache`, `Papers.arxiv_2201_08308.IsCapacityFeasible`,
  `Papers.arxiv_2201_08308.IsBandwidthFraction`, `Papers.arxiv_2201_08308.IsBandwidthActive`.
- Section III (`\label{problem}`), Constraint `\label{con:d}` and per-user QoS specification
  (lines 212–214, 223): `Papers.arxiv_2201_08308.IsLiteralAccessQoS`,
  `Papers.arxiv_2201_08308.not_isLiteralAccessQoS_of_singleAssociation`,
  `Papers.arxiv_2201_08308.IsAccessQoS`,
  `Papers.arxiv_2201_08308.isAccessQoS_iff_forall_eq_one`,
  `Papers.arxiv_2201_08308.isAccessQoS_iff_mul_le`, `Papers.arxiv_2201_08308.etaMinQoS`,
  `Papers.arxiv_2201_08308.isAccessQoS_iff_etaMinQoS_le`,
  `Papers.arxiv_2201_08308.erratum14d_literal_infeasible`,
  `Papers.arxiv_2201_08308.erratum14d_repaired_feasible`.
- Section III (`\label{problem}`), Constraint `\label{con:e}` and backhaul threshold specification
  (lines 215–217, 224): `Papers.arxiv_2201_08308.IsBackhaulQoS`,
  `Papers.arxiv_2201_08308.isBackhaulQoS_iff_affine`, `Papers.arxiv_2201_08308.etaMaxQoS`,
  `Papers.arxiv_2201_08308.isBackhaulQoS_iff_le_etaMaxQoS`,
  `Papers.arxiv_2201_08308.isBandwidthActive_of_pos_qos`.
- Section III (`\label{problem}`, lines 194–225) and Section IV baseline schemes (lines 56, 308,
  372): `Papers.arxiv_2201_08308.feasibleSet`, `Papers.arxiv_2201_08308.relaxedFeasibleSet`,
  `Papers.arxiv_2201_08308.convex_relaxedFeasibleSet`,
  `Papers.arxiv_2201_08308.noCacheMatrix`, `Papers.arxiv_2201_08308.topNCache`,
  `Papers.arxiv_2201_08308.backhaulTrafficLoad_topNCache_le`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_08308

/-! ### 1. Caching, Storage Capacity, and Bandwidth Constraints -/

section CachingCapacityBandwidth

/-- Binary caching placement constraint requiring $x_{jm} \in \{0, 1\}$ for every base station $j$
and catalog file $m$. -/
def IsBinaryCache {B K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) : Prop :=
  ∀ j m, x j m = 0 ∨ x j m = 1

theorem isBinaryCache_def {B K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) :
    IsBinaryCache x = ∀ j m, x j m = 0 ∨ x j m = 1 :=
  rfl

@[simp, grind =]
theorem isBinaryCache_iff {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ} :
    IsBinaryCache x ↔ ∀ j m, x j m = 0 ∨ x j m = 1 :=
  Iff.rfl

/-- Every entry of a binary cache matrix is nonnegative. -/
theorem IsBinaryCache.nonneg {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsBinaryCache x) (j : Fin (B + 1)) (m : Fin K) : 0 ≤ x j m := by
  rcases hx j m with h | h <;> simp [h]

/-- Every entry of a binary cache matrix is at most $1$. -/
theorem IsBinaryCache.le_one {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsBinaryCache x) (j : Fin (B + 1)) (m : Fin K) : x j m ≤ 1 := by
  rcases hx j m with h | h <;> simp [h]

/-- The set of binary cache matrices of size $(B + 1) \times K$ is finite. -/
theorem finite_setOf_isBinaryCache {B K : ℕ} :
    {x : Fin (B + 1) → Fin K → ℝ | IsBinaryCache x}.Finite := by
  classical
  refine ((Set.finite_univ : (Set.univ : Set (Fin (B + 1) → Fin K → Bool)).Finite).image
    (fun b j m ↦ if b j m then (1 : ℝ) else 0)).subset ?_
  intro x hx
  refine ⟨fun j m ↦ decide (x j m = 1), Set.mem_univ _, ?_⟩
  ext j m
  rcases hx j m with h | h <;> simp [h]

/-- Continuous box relaxation of binary caching, requiring $x_{jm} \in [0, 1]$ for every base
station $j$ and catalog file $m$. -/
def IsRelaxedCache {B K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) : Prop :=
  ∀ j m, x j m ∈ Set.Icc (0 : ℝ) 1

theorem isRelaxedCache_def {B K : ℕ} (x : Fin (B + 1) → Fin K → ℝ) :
    IsRelaxedCache x = ∀ j m, x j m ∈ Set.Icc (0 : ℝ) 1 :=
  rfl

@[simp, grind =]
theorem isRelaxedCache_iff {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ} :
    IsRelaxedCache x ↔ ∀ j m, x j m ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Every entry of a relaxed cache matrix is nonnegative. -/
theorem IsRelaxedCache.nonneg {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsRelaxedCache x) (j : Fin (B + 1)) (m : Fin K) : 0 ≤ x j m :=
  (hx j m).1

/-- Every entry of a relaxed cache matrix is at most $1$. -/
theorem IsRelaxedCache.le_one {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsRelaxedCache x) (j : Fin (B + 1)) (m : Fin K) : x j m ≤ 1 :=
  (hx j m).2

/-- Every binary cache matrix satisfies the continuous $[0, 1]$ cache relaxation. -/
theorem IsBinaryCache.isRelaxedCache {B K : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsBinaryCache x) : IsRelaxedCache x :=
  fun j m ↦ ⟨hx.nonneg j m, hx.le_one j m⟩

/-- The set of relaxed cache matrices $x \in [0, 1]^{(B + 1) \times K}$ is convex over
$\mathbb{R}$. -/
theorem convex_setOf_isRelaxedCache {B K : ℕ} :
    Convex ℝ {x : Fin (B + 1) → Fin K → ℝ | IsRelaxedCache x} := by
  intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha j m
  have h1 := hx₁ j m
  have h2 := hx₂ j m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at h1 h2 ⊢
  refine ⟨add_nonneg (mul_nonneg ha₁ h1.1) (mul_nonneg ha₂ h2.1), ?_⟩
  calc a₁ * x₁ j m + a₂ * x₂ j m
      ≤ a₁ * 1 + a₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left h1.2 ha₁)
          (mul_le_mul_of_nonneg_left h2.2 ha₂)
    _ = 1 := by linarith

/-- Per-SBS cache storage capacity constraint requiring $\sum_{m \in \mathcal{K}} x_{jm} \le N$ at
every small cell base station $j \ne 0$. -/
def IsCapacityFeasible {B K : ℕ} (N : ℕ) (x : Fin (B + 1) → Fin K → ℝ) : Prop :=
  ∀ j ≠ 0, ∑ m : Fin K, x j m ≤ (N : ℝ)

theorem isCapacityFeasible_def {B K : ℕ} (N : ℕ) (x : Fin (B + 1) → Fin K → ℝ) :
    IsCapacityFeasible N x = ∀ j ≠ 0, ∑ m : Fin K, x j m ≤ (N : ℝ) :=
  rfl

@[simp, grind =]
theorem isCapacityFeasible_iff {B K : ℕ} {N : ℕ} {x : Fin (B + 1) → Fin K → ℝ} :
    IsCapacityFeasible N x ↔ ∀ j ≠ 0, ∑ m : Fin K, x j m ≤ (N : ℝ) :=
  Iff.rfl

/-- Increasing the per-SBS file capacity $N_1 \le N_2$ preserves `IsCapacityFeasible`. -/
theorem IsCapacityFeasible.mono {B K N₁ N₂ : ℕ} {x : Fin (B + 1) → Fin K → ℝ}
    (hx : IsCapacityFeasible N₁ x) (hN : N₁ ≤ N₂) :
    IsCapacityFeasible N₂ x :=
  fun j hj ↦ (hx j hj).trans (Nat.cast_le.mpr hN)

/-- For any file budget $N$, the set of capacity-feasible cache matrices is convex over
$\mathbb{R}$. -/
theorem convex_setOf_isCapacityFeasible {B K : ℕ} (N : ℕ) :
    Convex ℝ {x : Fin (B + 1) → Fin K → ℝ | IsCapacityFeasible N x} := by
  intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a₁ * ∑ m : Fin K, x₁ j m + a₂ * ∑ m : Fin K, x₂ j m
      ≤ a₁ * (N : ℝ) + a₂ * (N : ℝ) := add_le_add
          (mul_le_mul_of_nonneg_left (hx₁ j hj) ha₁)
          (mul_le_mul_of_nonneg_left (hx₂ j hj) ha₂)
    _ = (N : ℝ) := by linear_combination (N : ℝ) * ha

/-- Spectrum-split bound requiring the access bandwidth fraction $\eta$ to lie in $[0, 1]$. -/
def IsBandwidthFraction (η : ℝ) : Prop :=
  η ∈ Set.Icc (0 : ℝ) 1

theorem isBandwidthFraction_def (η : ℝ) :
    IsBandwidthFraction η = (η ∈ Set.Icc (0 : ℝ) 1) :=
  rfl

@[simp, grind =]
theorem isBandwidthFraction_iff {η : ℝ} :
    IsBandwidthFraction η ↔ η ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- A valid bandwidth fraction $\eta$ is nonnegative. -/
theorem IsBandwidthFraction.nonneg {η : ℝ} (hη : IsBandwidthFraction η) : 0 ≤ η :=
  hη.1

/-- A valid bandwidth fraction $\eta$ is at most $1$. -/
theorem IsBandwidthFraction.le_one {η : ℝ} (hη : IsBandwidthFraction η) : η ≤ 1 :=
  hη.2

/-- The set of feasible bandwidth fractions $[0, 1]$ is convex over $\mathbb{R}$. -/
theorem convex_setOf_isBandwidthFraction :
    Convex ℝ {η : ℝ | IsBandwidthFraction η} :=
  convex_Icc 0 1

/-- Active-bandwidth domain guard requiring strictly positive access bandwidth share $\eta > 0$
whenever an active user-BS association exists ($a_{ij} > 0$) and strictly positive backhaul
bandwidth share $\eta < 1$ whenever a small cell $j \ne 0$ carries positive cache-miss backhaul
traffic load, while allowing $\eta = 1$ under complete local cache hits. -/
def IsBandwidthActive {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) : Prop :=
  (∀ i j, 0 < a i j → 0 < η) ∧
    (∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1)

theorem isBandwidthActive_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (η : ℝ) (x : Fin (B + 1) → Fin K → ℝ) :
    IsBandwidthActive a p η x =
      ((∀ i j, 0 < a i j → 0 < η) ∧
        (∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1)) :=
  rfl

@[simp, grind =]
theorem isBandwidthActive_iff {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ} :
    IsBandwidthActive a p η x ↔
      (∀ i j, 0 < a i j → 0 < η) ∧
        (∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → η < 1) :=
  Iff.rfl

end CachingCapacityBandwidth

/-! ### 2. Access-Link QoS Constraint, Literal-Reading Discrepancy, and Lower Bound `etaMinQoS` -/

section AccessQoS

/-- Literal universal $(i, j)$-pair reading $\forall i, j,\; \gamma_i \le r_{ij}^a a_{ij}$ of the
printed access-link QoS inequality. -/
def IsLiteralAccessQoS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) (η : ℝ) : Prop :=
  ∀ i : Fin U, ∀ j : Fin (B + 1), γ i ≤ accessRate a p sinr W η i j * a i j

theorem isLiteralAccessQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) (η : ℝ) :
    IsLiteralAccessQoS a p sinr W γ η =
      ∀ i : Fin U, ∀ j : Fin (B + 1), γ i ≤ accessRate a p sinr W η i j * a i j :=
  rfl

@[simp, grind =]
theorem isLiteralAccessQoS_iff {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {W : ℝ} {γ : Fin U → ℝ} {η : ℝ} :
    IsLiteralAccessQoS a p sinr W γ η ↔
      ∀ i : Fin U, ∀ j : Fin (B + 1), γ i ≤ accessRate a p sinr W η i j * a i j :=
  Iff.rfl

/-- In any two-tier HetNet with $B > 0$ small cells, single-BS user association, and at least one
user requiring a strictly positive rate $\gamma_{i_0} > 0$, the literal universal condition
`IsLiteralAccessQoS` fails for every $\eta \in \mathbb{R}$ because $a_{i_0 j_1} = 0$ on any
non-serving base station $j_1 \ne j_0$. -/
theorem not_isLiteralAccessQoS_of_singleAssociation {B U K : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {η : ℝ}
    (hB : 0 < B) (ha : IsSingleAssociation a) (hγ : ∃ i : Fin U, 0 < γ i) :
    ¬ IsLiteralAccessQoS a p sinr W γ η := by
  obtain ⟨i₀, hi₀⟩ := hγ
  obtain ⟨j₀, hj₀, _⟩ := ha.existsUnique_eq_one i₀
  let j₁ : Fin (B + 1) := if j₀ = 0 then ⟨1, by omega⟩ else 0
  have hj₁ne : j₁ ≠ j₀ := by
    by_cases h0 : j₀ = 0
    · simp [j₁, h0, Fin.ext_iff]
    · simp [j₁, h0, Ne.symm h0]
  have ha0 : a i₀ j₁ = 0 := ha.eq_zero_of_ne hj₀ hj₁ne
  intro hlit
  have hle := isLiteralAccessQoS_iff.mp hlit i₀ j₁
  rw [ha0, mul_zero] at hle
  linarith

/-- Per-user access-link QoS constraint requiring user $i$'s total received access data rate
$\sum_{j \in \mathcal{B}} r_{ij}^a a_{ij}$ to meet or exceed $\gamma_i$ for every $i$. -/
def IsAccessQoS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) (η : ℝ) : Prop :=
  ∀ i : Fin U, γ i ≤ ∑ j : Fin (B + 1), accessRate a p sinr W η i j * a i j

theorem isAccessQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) (η : ℝ) :
    IsAccessQoS a p sinr W γ η =
      ∀ i : Fin U, γ i ≤ ∑ j : Fin (B + 1), accessRate a p sinr W η i j * a i j :=
  rfl

@[simp, grind =]
theorem isAccessQoS_iff {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {W : ℝ} {γ : Fin U → ℝ} {η : ℝ} :
    IsAccessQoS a p sinr W γ η ↔
      ∀ i : Fin U, γ i ≤ ∑ j : Fin (B + 1), accessRate a p sinr W η i j * a i j :=
  Iff.rfl

private lemma sum_mul_assoc_eq_of_eq_one {B U : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    (ha : IsSingleAssociation a) (f : Fin (B + 1) → ℝ) {i : Fin U} {j₀ : Fin (B + 1)}
    (hj₀ : a i j₀ = 1) :
    ∑ j : Fin (B + 1), f j * a i j = f j₀ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, mul_one]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, f j * a i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [ha.eq_zero_of_ne hj₀ (Finset.mem_erase.mp hj).1, mul_zero]
  rw [hrest, add_zero]

/-- Under single-BS association, `IsAccessQoS` holds if and only if $\gamma_i \le r_{ij}^a$ on every
associated user-BS pair ($a_{ij} = 1$). -/
theorem isAccessQoS_iff_forall_eq_one {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {W : ℝ} {γ : Fin U → ℝ} {η : ℝ}
    (ha : IsSingleAssociation a) :
    IsAccessQoS a p sinr W γ η ↔
      ∀ i j, a i j = 1 → γ i ≤ accessRate a p sinr W η i j := by
  rw [isAccessQoS_iff]
  constructor
  · intro h i j hij
    have hi := h i
    rwa [sum_mul_assoc_eq_of_eq_one ha _ hij] at hi
  · intro h i
    obtain ⟨j₀, hj₀, _⟩ := ha.existsUnique_eq_one i
    rw [sum_mul_assoc_eq_of_eq_one ha _ hj₀]
    exact h i j₀ hj₀

/-- Under single-BS association, `IsAccessQoS` holds if and only if the indicator-scaled inequality
$\gamma_i a_{ij} \le r_{ij}^a a_{ij}$ holds for all $i$ and $j$. -/
theorem isAccessQoS_iff_mul_le {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {W : ℝ} {γ : Fin U → ℝ} {η : ℝ}
    (ha : IsSingleAssociation a) :
    IsAccessQoS a p sinr W γ η ↔
      ∀ i j, γ i * a i j ≤ accessRate a p sinr W η i j * a i j := by
  rw [isAccessQoS_iff_forall_eq_one ha]
  constructor
  · intro h i j
    rcases (isSingleAssociation_iff.mp ha).1 i j with h0 | h1
    · simp [h0]
    · simpa [h1] using h i j h1
  · intro h i j hij
    have hij' := h i j
    simpa [hij] using hij'

/-- Closed-form nonnegative lower bound on the access bandwidth share $\eta$ induced by the
per-user access QoS thresholds $\gamma$:
$\max(0, \max_{i, j} a_{ij} \gamma_i L_j^a / (W \log_2(1 + \mathrm{SINR}_{ij})))$. -/
noncomputable def etaMinQoS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun ij : Fin U × Fin (B + 1) ↦
    a ij.1 ij.2 * γ ij.1 * accessTrafficLoad a p ij.2 /
      (W * Real.logb 2 (1 + sinr ij.1 ij.2))

theorem etaMinQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) :
    etaMinQoS a p sinr W γ =
      Finset.univ.fold max 0 fun ij : Fin U × Fin (B + 1) ↦
        a ij.1 ij.2 * γ ij.1 * accessTrafficLoad a p ij.2 /
          (W * Real.logb 2 (1 + sinr ij.1 ij.2)) :=
  rfl

/-- The access QoS bandwidth lower bound `etaMinQoS` is unconditionally nonnegative. -/
theorem etaMinQoS_nonneg {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (W : ℝ) (γ : Fin U → ℝ) :
    0 ≤ etaMinQoS a p sinr W γ := by
  rw [etaMinQoS_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Under single-BS association, positive system bandwidth $W > 0$, unit-mass file popularity
$\sum_m p_m = 1$, strictly positive SINRs, and $\eta \ge 0$, the access QoS constraint
`IsAccessQoS` is equivalent to the linear lower bound `etaMinQoS a p sinr W γ ≤ η`. -/
theorem isAccessQoS_iff_etaMinQoS_le {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {W : ℝ} {γ : Fin U → ℝ} {η : ℝ}
    (ha : IsSingleAssociation a) (hW : 0 < W) (hp : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hη : 0 ≤ η) :
    IsAccessQoS a p sinr W γ η ↔ etaMinQoS a p sinr W γ ≤ η := by
  rw [isAccessQoS_iff_forall_eq_one ha, etaMinQoS_def, Finset.fold_max_le]
  constructor
  · intro h
    refine ⟨hη, fun ⟨i, j⟩ _ ↦ ?_⟩
    rcases (isSingleAssociation_iff.mp ha).1 i j with h0 | h1
    · simpa [h0] using hη
    · have hL : 0 < accessTrafficLoad a p j := by
        rw [accessTrafficLoad_eq_sum_assoc a hp j]
        exact Finset.sum_pos' (fun i' _ ↦ ha.nonneg i' j) ⟨i, Finset.mem_univ i, by linarith⟩
      have hlog : 0 < Real.logb 2 (1 + sinr i j) :=
        Real.logb_pos one_lt_two (by linarith [hsinr i j])
      have hC : 0 < W * Real.logb 2 (1 + sinr i j) := mul_pos hW hlog
      have hr := h i j h1
      rw [accessRate_apply, div_mul_eq_mul_div, le_div_iff₀ hL] at hr
      rw [h1, one_mul, div_le_iff₀ hC]
      linarith
  · rintro ⟨_, h⟩ i j h1
    have hij := h (i, j) (Finset.mem_univ _)
    have hL : 0 < accessTrafficLoad a p j := by
      rw [accessTrafficLoad_eq_sum_assoc a hp j]
      exact Finset.sum_pos' (fun i' _ ↦ ha.nonneg i' j) ⟨i, Finset.mem_univ i, by linarith⟩
    have hlog : 0 < Real.logb 2 (1 + sinr i j) :=
      Real.logb_pos one_lt_two (by linarith [hsinr i j])
    have hC : 0 < W * Real.logb 2 (1 + sinr i j) := mul_pos hW hlog
    rw [h1, one_mul, div_le_iff₀ hC] at hij
    rw [accessRate_apply, div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith

end AccessQoS

/-! ### 3. Concrete 2D Euclidean HetNet Witness for the Access QoS Discrepancy -/

section ConcreteHetNetWitness

/-- Concrete 2D Euclidean base-station placement with center MBS `0` at $(0, 0)$ and one SBS `1` at
$(100, 0)$, well inside the macro coverage radius `table1MbsRadius` ($400\,\mathrm{m}$). -/
noncomputable def erratum14dBsPos (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![100, 0]

theorem erratum14dBsPos_def (j : Fin 2) :
    erratum14dBsPos j =
      if j = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
      else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![100, 0] :=
  rfl

/-- Concrete 2D Euclidean user placement with single UE `0` at $(90, 0)$, at distance
$10\,\mathrm{m} \le 40\,\mathrm{m}$ from SBS `1` and $90\,\mathrm{m} \le 400\,\mathrm{m}$ from
MBS `0`. -/
noncomputable def erratum14dUePos (_ : Fin 1) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![90, 0]

theorem erratum14dUePos_def (i : Fin 1) :
    erratum14dUePos i = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![90, 0] :=
  rfl

/-- Every base station in `erratum14dBsPos` lies within macro coverage radius `table1MbsRadius` of
the center MBS `0`. -/
theorem dist_erratum14dBsPos_le_mbsRadius (j : Fin 2) :
    dist (erratum14dBsPos j) (erratum14dBsPos 0) ≤ table1MbsRadius := by
  have hRm : table1MbsRadius = 400 := rfl
  rw [← sq_le_sq₀ dist_nonneg table1MbsRadius_pos.le, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, hRm]
  fin_cases j <;> simp [erratum14dBsPos_def]; norm_num

/-- User `0` in `erratum14dUePos` lies at Euclidean distance $10\,\mathrm{m}$ from SBS `1`, within
the SBS coverage radius `table1SbsRadius` ($40\,\mathrm{m}$). -/
theorem dist_erratum14dUePos_sbs_le_sbsRadius :
    dist (erratum14dUePos 0) (erratum14dBsPos 1) ≤ table1SbsRadius := by
  have hRs : table1SbsRadius = 40 := rfl
  rw [← sq_le_sq₀ dist_nonneg table1SbsRadius_pos.le, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, hRs]
  simp [erratum14dUePos_def, erratum14dBsPos_def, Real.dist_eq]
  norm_num

private lemma erratum14dUePos_ne_bsPos (i : Fin 1) (j : Fin 2) :
    erratum14dUePos i ≠ erratum14dBsPos j := by
  intro h
  have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
  fin_cases i
  fin_cases j <;> simp [erratum14dUePos_def, erratum14dBsPos_def] at h0

private lemma erratum14dBsPos_one_ne_zero :
    erratum14dBsPos 1 ≠ erratum14dBsPos 0 := by
  intro h
  have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
  simp [erratum14dBsPos_def] at h0

/-- Geometric nearest-SBS / MBS-fallback user association matrix on the concrete 2D HetNet
(`erratum14dBsPos`, `erratum14dUePos`) with SBS coverage radius `table1SbsRadius`. -/
noncomputable def erratum14dAssoc : Fin 1 → Fin 2 → ℝ :=
  geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos

theorem erratum14dAssoc_def :
    erratum14dAssoc = geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos :=
  rfl

/-- Under `erratum14dAssoc`, UE `0` associates with SBS `1` (`erratum14dAssoc 0 1 = 1`) and not
with MBS `0` (`erratum14dAssoc 0 0 = 0`). -/
theorem erratum14dAssoc_values : erratum14dAssoc 0 0 = 0 ∧ erratum14dAssoc 0 1 = 1 := by
  have hsa := isSingleAssociation_geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos
  rw [← erratum14dAssoc_def] at hsa
  have hnot0 : erratum14dAssoc 0 0 ≠ 1 := by
    rw [erratum14dAssoc_def, Ne, geomAssoc_zero_eq_one_iff]
    intro hout
    exact (hout 1 (by decide)).not_ge dist_erratum14dUePos_sbs_le_sbsRadius
  have ha0 : erratum14dAssoc 0 0 = 0 :=
    ((isSingleAssociation_iff.mp hsa).1 0 0).resolve_right hnot0
  have hsum := (isSingleAssociation_iff.mp hsa).2 0
  rw [Fin.sum_univ_two, ha0, zero_add] at hsum
  exact ⟨ha0, hsum⟩

/-- Concrete base-station transmit powers in watts (`table1MbsPowerWatt` for MBS `0` and
`table1SbsPowerWatt 23` for SBS `1`). -/
noncomputable def erratum14dPower (j : Fin 2) : ℝ :=
  if j = 0 then table1MbsPowerWatt else table1SbsPowerWatt 23

theorem erratum14dPower_def (j : Fin 2) :
    erratum14dPower j = if j = 0 then table1MbsPowerWatt else table1SbsPowerWatt 23 :=
  rfl

private lemma erratum14dPower_pos (j : Fin 2) : 0 < erratum14dPower j := by
  rw [erratum14dPower_def]
  split_ifs
  · exact table1MbsPowerWatt_pos
  · exact table1SbsPowerWatt_pos 23

/-- Concrete 2D Euclidean access-link SINR matrix computed from `accessSINR` under the physical
channel parameters (`table1AntennaGain`, Friis reference loss at `table1CarrierFreqHz`,
`table1NoisePsdWattPerHz`, `table1BandwidthHz`, unit-mean fading, and `table1LosExp`). -/
noncomputable def erratum14dSINR : Fin 1 → Fin 2 → ℝ :=
  accessSINR erratum14dPower table1AntennaGain
    (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
    table1NoisePsdWattPerHz table1BandwidthHz
    (fun _ _ ↦ 1) (fun _ _ ↦ table1LosExp)
    erratum14dBsPos erratum14dUePos

theorem erratum14dSINR_def :
    erratum14dSINR =
      accessSINR erratum14dPower table1AntennaGain
        (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
        table1NoisePsdWattPerHz table1BandwidthHz
        (fun _ _ ↦ 1) (fun _ _ ↦ table1LosExp)
        erratum14dBsPos erratum14dUePos :=
  rfl

/-- Strict positivity of `erratum14dSINR` across every user-BS link. -/
theorem erratum14dSINR_pos (i : Fin 1) (j : Fin 2) : 0 < erratum14dSINR i j := by
  rw [erratum14dSINR_def]
  exact accessSINR_pos (erratum14dPower_pos j) (fun j' ↦ (erratum14dPower_pos j').le)
    zero_lt_one (fun _ ↦ zero_le_one) table1AntennaGain_pos
    (friisRefLoss_pos (by positivity) table1CarrierFreqHz_pos)
    table1NoisePsdWattPerHz_pos table1BandwidthHz_pos (erratum14dUePos_ne_bsPos i j)

/-- Concrete wireless backhaul SNR vector computed from `backhaulSNR` on `erratum14dBsPos`. -/
noncomputable def erratum14dSNR : Fin 2 → ℝ :=
  backhaulSNR table1MbsPowerWatt table1AntennaGain
    (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
    table1NoisePsdWattPerHz table1BandwidthHz
    (fun _ ↦ 1) (fun _ ↦ table1LosExp)
    erratum14dBsPos

theorem erratum14dSNR_def :
    erratum14dSNR =
      backhaulSNR table1MbsPowerWatt table1AntennaGain
        (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
        table1NoisePsdWattPerHz table1BandwidthHz
        (fun _ ↦ 1) (fun _ ↦ table1LosExp)
        erratum14dBsPos :=
  rfl

/-- Strict positivity of the wireless backhaul SNR `erratum14dSNR` at every SBS $j \ne 0$. -/
theorem erratum14dSNR_pos {j : Fin 2} (hj : j ≠ 0) : 0 < erratum14dSNR j := by
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  rw [erratum14dSNR_def]
  exact backhaulSNR_pos table1MbsPowerWatt_pos zero_lt_one table1AntennaGain_pos
    (friisRefLoss_pos (by positivity) table1CarrierFreqHz_pos)
    table1NoisePsdWattPerHz_pos table1BandwidthHz_pos erratum14dBsPos_one_ne_zero

/-- Strictly positive user access QoS rate demand set to half of the serving-link rate at
$\eta = 1 / 2$ under Zipf file popularity `zipfProb 2 1`. -/
noncomputable def erratum14dGamma (i : Fin 1) : ℝ :=
  (1 / 2) * accessRate erratum14dAssoc (zipfProb 2 1) erratum14dSINR table1BandwidthHz (1 / 2) i 1

theorem erratum14dGamma_def (i : Fin 1) :
    erratum14dGamma i =
      (1 / 2) *
        accessRate erratum14dAssoc (zipfProb 2 1) erratum14dSINR table1BandwidthHz (1 / 2) i 1 :=
  rfl

/-- Strict positivity of the user QoS rate requirement `erratum14dGamma 0`. -/
theorem erratum14dGamma_pos : 0 < erratum14dGamma 0 := by
  rw [erratum14dGamma_def]
  have hL : 0 < accessTrafficLoad erratum14dAssoc (zipfProb 2 1) 1 := by
    rw [accessTrafficLoad_eq_sum_assoc erratum14dAssoc (sum_zipfProb 1) 1, Fin.sum_univ_one,
      erratum14dAssoc_values.2]
    exact zero_lt_one
  have hr : 0 < accessRate erratum14dAssoc (zipfProb 2 1) erratum14dSINR
      table1BandwidthHz (1 / 2) 0 1 :=
    accessRate_pos (by norm_num) table1BandwidthHz_pos hL (erratum14dSINR_pos 0 1)
  positivity

/-- On the concrete 2D Euclidean HetNet witness satisfying all physical topology and channel
assumptions, the literal universal reading `IsLiteralAccessQoS` is infeasible for every
$\eta \in \mathbb{R}$. -/
theorem erratum14d_literal_infeasible (η : ℝ) :
    ¬ IsLiteralAccessQoS erratum14dAssoc (zipfProb 2 1) erratum14dSINR
        table1BandwidthHz erratum14dGamma η :=
  not_isLiteralAccessQoS_of_singleAssociation (by decide)
    (isSingleAssociation_geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos)
    ⟨0, erratum14dGamma_pos⟩

/-- On the same concrete 2D Euclidean HetNet witness, the per-user access QoS constraint
`IsAccessQoS` is satisfied at $\eta = 1 / 2$. -/
theorem erratum14d_repaired_feasible :
    IsAccessQoS erratum14dAssoc (zipfProb 2 1) erratum14dSINR
      table1BandwidthHz erratum14dGamma (1 / 2) := by
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Fin.sum_univ_two, erratum14dAssoc_values.1, erratum14dAssoc_values.2, mul_zero, zero_add,
    mul_one, erratum14dGamma_def]
  have hpos := erratum14dGamma_pos
  rw [erratum14dGamma_def] at hpos
  linarith

end ConcreteHetNetWitness

/-! ### 4. Wireless Backhaul QoS Constraint, Affine Equivalence, and Upper Bound `etaMaxQoS` -/

section BackhaulQoS

/-- Wireless backhaul QoS constraint requiring $r_{j0}^b \ge \tau_j$ at every small cell base
station $j \ne 0$ that carries strictly positive cache-miss wireless backhaul traffic load. -/
def IsBackhaulQoS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W : ℝ) (τ : Fin (B + 1) → ℝ) (η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : Prop :=
  ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → τ j ≤ backhaulRate a p snr W η x j

theorem isBackhaulQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W : ℝ) (τ : Fin (B + 1) → ℝ) (η : ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    IsBackhaulQoS a p snr W τ η x =
      ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → τ j ≤ backhaulRate a p snr W η x j :=
  rfl

@[simp, grind =]
theorem isBackhaulQoS_iff {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {snr : Fin (B + 1) → ℝ} {W : ℝ} {τ : Fin (B + 1) → ℝ} {η : ℝ}
    {x : Fin (B + 1) → Fin K → ℝ} :
    IsBackhaulQoS a p snr W τ η x ↔
      ∀ j ≠ 0, 0 < backhaulTrafficLoad a p x j → τ j ≤ backhaulRate a p snr W η x j :=
  Iff.rfl

/-- Under $\eta \le 1$, positive bandwidth $W > 0$, nonnegative associations and popularities,
positive SBS backhaul SNRs, and cache entries $x_{jm} \le 1$, `IsBackhaulQoS` is equivalent to the
cleared-denominator affine inequality
$\tau_j B \cdot \mathrm{backhaulTrafficLoad} \le (1 - \eta) W \log_2(1 + \mathrm{SNR}_{j0})$ across
all SBSs $j \ne 0$, uniformly handling both positive-load and full-cache-hit regimes. -/
theorem isBackhaulQoS_iff_affine {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {snr : Fin (B + 1) → ℝ} {W : ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη1 : η ≤ 1) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsnr : ∀ j ≠ 0, 0 < snr j) (hx : ∀ j m, x j m ≤ 1) :
    IsBackhaulQoS a p snr W τ η x ↔
      ∀ j ≠ 0,
        τ j * (B : ℝ) * backhaulTrafficLoad a p x j ≤
          (1 - η) * W * Real.logb 2 (1 + snr j) := by
  rw [isBackhaulQoS_iff]
  constructor
  · intro h j hj
    have hL0 : 0 ≤ backhaulTrafficLoad a p x j :=
      backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp (hx j)
    rcases hL0.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
      have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
        Real.logb_nonneg one_lt_two (by linarith [hsnr j hj])
      positivity
    · have hBpos : 0 < (B : ℝ) := by
        have hB : 0 < B := by
          by_contra hB0
          have hB0' : B = 0 := by omega
          subst hB0'
          exact hj (Fin.ext (by omega))
        exact_mod_cast hB
      have hD : 0 < (B : ℝ) * backhaulTrafficLoad a p x j := mul_pos hBpos hpos
      have hr := h j hj hpos
      rw [backhaulRate_apply, div_mul_eq_mul_div, le_div_iff₀ hD] at hr
      linarith
  · intro h j hj hpos
    have hBpos : 0 < (B : ℝ) := by
      have hB : 0 < B := by
        by_contra hB0
        have hB0' : B = 0 := by omega
        subst hB0'
        exact hj (Fin.ext (by omega))
      exact_mod_cast hB
    have hD : 0 < (B : ℝ) * backhaulTrafficLoad a p x j := mul_pos hBpos hpos
    rw [backhaulRate_apply, div_mul_eq_mul_div, le_div_iff₀ hD]
    have hj' := h j hj
    linarith

/-- Closed-form upper bound on the access bandwidth share $\eta$ induced by the wireless backhaul
QoS thresholds $\tau$ at caching placement $x$:
$\min(1, \min_{j \ne 0} (1 - \tau_j B L_j^b(x) / (W \log_2(1 + \mathrm{SNR}_{j0}))))$. -/
noncomputable def etaMaxQoS {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W : ℝ) (τ : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) : ℝ :=
  (sbsFinset B).fold min 1 fun j ↦
    1 - τ j * (B : ℝ) * backhaulTrafficLoad a p x j / (W * Real.logb 2 (1 + snr j))

theorem etaMaxQoS_def {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W : ℝ) (τ : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    etaMaxQoS a p snr W τ x =
      (sbsFinset B).fold min 1 fun j ↦
        1 - τ j * (B : ℝ) * backhaulTrafficLoad a p x j / (W * Real.logb 2 (1 + snr j)) :=
  rfl

/-- The wireless backhaul QoS bandwidth upper bound `etaMaxQoS` never exceeds $1$. -/
theorem etaMaxQoS_le_one {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (snr : Fin (B + 1) → ℝ) (W : ℝ) (τ : Fin (B + 1) → ℝ)
    (x : Fin (B + 1) → Fin K → ℝ) :
    etaMaxQoS a p snr W τ x ≤ 1 := by
  rw [etaMaxQoS_def, Finset.fold_min_le]
  exact Or.inl le_rfl

/-- Under $\eta \le 1$, positive bandwidth $W > 0$, nonnegative associations and popularities,
positive SBS backhaul SNRs, and cache entries $x_{jm} \le 1$, `IsBackhaulQoS` is equivalent to the
linear upper bound `η ≤ etaMaxQoS a p snr W τ x`. -/
theorem isBackhaulQoS_iff_le_etaMaxQoS {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {snr : Fin (B + 1) → ℝ} {W : ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη1 : η ≤ 1) (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsnr : ∀ j ≠ 0, 0 < snr j) (hx : ∀ j m, x j m ≤ 1) :
    IsBackhaulQoS a p snr W τ η x ↔ η ≤ etaMaxQoS a p snr W τ x := by
  rw [isBackhaulQoS_iff_affine hη1 hW ha hp hsnr hx, etaMaxQoS_def, Finset.le_fold_min]
  constructor
  · intro h
    refine ⟨hη1, fun j hj ↦ ?_⟩
    have hj0 : j ≠ 0 := mem_sbsFinset_iff.mp hj
    have hlog : 0 < Real.logb 2 (1 + snr j) :=
      Real.logb_pos one_lt_two (by linarith [hsnr j hj0])
    have hC : 0 < W * Real.logb 2 (1 + snr j) := mul_pos hW hlog
    rw [le_sub_comm, div_le_iff₀ hC]
    have hj' := h j hj0
    linarith
  · rintro ⟨_, h⟩ j hj0
    have hj : j ∈ sbsFinset B := mem_sbsFinset_iff.mpr hj0
    have hlog : 0 < Real.logb 2 (1 + snr j) :=
      Real.logb_pos one_lt_two (by linarith [hsnr j hj0])
    have hC : 0 < W * Real.logb 2 (1 + snr j) := mul_pos hW hlog
    have hj' := h j hj
    rw [le_sub_comm, div_le_iff₀ hC] at hj'
    linarith

/-- For $\eta \in [0, 1]$ and $x \in [0, 1]^{(B+1)\times K}$ under single-BS association, unit-mass
nonnegative file popularities, $W > 0$, and positive SINR/SNR, the joint access and backhaul QoS
constraints reduce to the closed interval $\eta \in [\eta_{\min}, \eta_{\max}(x)]$. -/
theorem isAccessQoS_and_isBackhaulQoS_iff_mem_Icc {B U K : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (ha : IsSingleAssociation a) (hη : IsBandwidthFraction η) (hx : IsRelaxedCache x)
    (hW : 0 < W) (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m : Fin K, p m = 1)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j) :
    (IsAccessQoS a p sinr W γ η ∧ IsBackhaulQoS a p snr W τ η x) ↔
      η ∈ Set.Icc (etaMinQoS a p sinr W γ) (etaMaxQoS a p snr W τ x) := by
  rw [Set.mem_Icc, isAccessQoS_iff_etaMinQoS_le ha hW hp1 hsinr hη.nonneg,
    isBackhaulQoS_iff_le_etaMaxQoS hη.le_one hW ha.nonneg hp0 hsnr hx.le_one]

/-- When $\eta \in [0, 1]$, at least one user has a strictly positive access QoS requirement
$\gamma_{i_0} > 0$, and every SBS $j \ne 0$ has a strictly positive backhaul QoS threshold
$\tau_j > 0$, satisfaction of `IsAccessQoS` and `IsBackhaulQoS` automatically implies the
active-bandwidth guard `IsBandwidthActive`. -/
theorem isBandwidthActive_of_pos_qos {B U K : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hη : IsBandwidthFraction η) (hγ : ∃ i, 0 < γ i) (hτ : ∀ j ≠ 0, 0 < τ j)
    (hacc : IsAccessQoS a p sinr W γ η) (hbh : IsBackhaulQoS a p snr W τ η x) :
    IsBandwidthActive a p η x := by
  refine ⟨fun _ _ _ ↦ ?_, fun j hj hload ↦ ?_⟩
  · rcases hη.nonneg.eq_or_lt with rfl | hpos
    · obtain ⟨i₀, hi₀⟩ := hγ
      have h0 := isAccessQoS_iff.mp hacc i₀
      have hsum : ∑ j : Fin (B + 1), accessRate a p sinr W 0 i₀ j * a i₀ j = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [accessRate_apply]
      linarith
    · exact hpos
  · rcases hη.le_one.eq_or_lt with rfl | hlt
    · have h1 := isBackhaulQoS_iff.mp hbh j hj hload
      simp [backhaulRate_apply] at h1
      linarith [hτ j hj]
    · exact hlt

end BackhaulQoS

/-! ### 5. Feasible Sets, Convexity of Continuous Relaxation, and Greedy Top-`N` Cache -/

section FeasibleSetsAndTopNCache

/-- Mixed-integer feasible decision set of pairs $u = (\eta, x)$ satisfying binary caching,
per-SBS storage capacity, bandwidth fraction bounds, active-link bandwidth guards, and access and
wireless backhaul QoS constraints. -/
def feasibleSet {B U K : ℕ} (N : ℕ) (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W : ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ) :
    Set (ℝ × (Fin (B + 1) → Fin K → ℝ)) :=
  {u | IsBinaryCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
    IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
    IsBackhaulQoS a p snr W τ u.1 u.2}

theorem feasibleSet_def {B U K : ℕ} (N : ℕ) (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W : ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ) :
    feasibleSet N a p sinr snr W γ τ =
      {u | IsBinaryCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
        IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
        IsBackhaulQoS a p snr W τ u.1 u.2} :=
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {B U K N : ℕ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ} {W : ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u : ℝ × (Fin (B + 1) → Fin K → ℝ)} :
    u ∈ feasibleSet N a p sinr snr W γ τ ↔
      IsBinaryCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
        IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
        IsBackhaulQoS a p snr W τ u.1 u.2 :=
  Iff.rfl

/-- Increasing per-SBS cache storage capacity $N_1 \le N_2$ enlarges `feasibleSet`. -/
theorem feasibleSet_mono_capacity {B U K N₁ N₂ : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ} (hN : N₁ ≤ N₂) :
    feasibleSet N₁ a p sinr snr W γ τ ⊆ feasibleSet N₂ a p sinr snr W γ τ :=
  fun _ ⟨hbin, hcap, hbw, hact, hacc, hbh⟩ ↦
    ⟨hbin, hcap.mono hN, hbw, hact, hacc, hbh⟩

/-- Continuous-relaxation feasible decision set obtained from `feasibleSet` by relaxing
$x_{jm} \in \{0, 1\}$ to $x_{jm} \in [0, 1]$. -/
def relaxedFeasibleSet {B U K : ℕ} (N : ℕ) (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W : ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ) :
    Set (ℝ × (Fin (B + 1) → Fin K → ℝ)) :=
  {u | IsRelaxedCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
    IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
    IsBackhaulQoS a p snr W τ u.1 u.2}

theorem relaxedFeasibleSet_def {B U K : ℕ} (N : ℕ) (a : Fin U → Fin (B + 1) → ℝ)
    (p : Fin K → ℝ) (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ) (W : ℝ)
    (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ) :
    relaxedFeasibleSet N a p sinr snr W γ τ =
      {u | IsRelaxedCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
        IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
        IsBackhaulQoS a p snr W τ u.1 u.2} :=
  rfl

@[simp, grind =]
theorem mem_relaxedFeasibleSet_iff {B U K N : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ} {W : ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u : ℝ × (Fin (B + 1) → Fin K → ℝ)} :
    u ∈ relaxedFeasibleSet N a p sinr snr W γ τ ↔
      IsRelaxedCache u.2 ∧ IsCapacityFeasible N u.2 ∧ IsBandwidthFraction u.1 ∧
        IsBandwidthActive a p u.1 u.2 ∧ IsAccessQoS a p sinr W γ u.1 ∧
        IsBackhaulQoS a p snr W τ u.1 u.2 :=
  Iff.rfl

/-- Increasing per-SBS cache storage capacity $N_1 \le N_2$ enlarges `relaxedFeasibleSet`. -/
theorem relaxedFeasibleSet_mono_capacity {B U K N₁ N₂ : ℕ} {a : Fin U → Fin (B + 1) → ℝ}
    {p : Fin K → ℝ} {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ} (hN : N₁ ≤ N₂) :
    relaxedFeasibleSet N₁ a p sinr snr W γ τ ⊆ relaxedFeasibleSet N₂ a p sinr snr W γ τ :=
  fun _ ⟨hrel, hcap, hbw, hact, hacc, hbh⟩ ↦
    ⟨hrel, hcap.mono hN, hbw, hact, hacc, hbh⟩

/-- Every mixed-integer feasible point belongs to the continuous relaxation `relaxedFeasibleSet`. -/
theorem feasibleSet_subset_relaxedFeasibleSet {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ} :
    feasibleSet N a p sinr snr W γ τ ⊆ relaxedFeasibleSet N a p sinr snr W γ τ :=
  fun _ ⟨hbin, hcap, hbw, hact, hacc, hbh⟩ ↦
    ⟨hbin.isRelaxedCache, hcap, hbw, hact, hacc, hbh⟩

/-- Along an affine combination $a_1 x_1 + a_2 x_2$ with $a_1 + a_2 = 1$, `backhaulTrafficLoad`
is affine in the caching matrix $x$. -/
theorem backhaulTrafficLoad_affine_combo {B U K : ℕ} (a : Fin U → Fin (B + 1) → ℝ)
    (p : Fin K → ℝ) (x₁ x₂ : Fin (B + 1) → Fin K → ℝ) {a₁ a₂ : ℝ} (ha₁₂ : a₁ + a₂ = 1)
    (j : Fin (B + 1)) :
    backhaulTrafficLoad a p (a₁ • x₁ + a₂ • x₂) j =
      a₁ * backhaulTrafficLoad a p x₁ j + a₂ * backhaulTrafficLoad a p x₂ j := by
  rw [backhaulTrafficLoad_apply, backhaulTrafficLoad_apply, backhaulTrafficLoad_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(∑ i : Fin U, p m * a i j) * ha₁₂

/-- Under positive bandwidth $W > 0$, nonnegative user associations and file popularities, and
positive SBS backhaul SNRs, the continuous-relaxation feasible set `relaxedFeasibleSet` is convex
over $\mathbb{R}$. -/
theorem convex_relaxedFeasibleSet {B U K : ℕ} (N : ℕ)
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j) (hp : ∀ m, 0 ≤ p m)
    (hsnr : ∀ j ≠ 0, 0 < snr j) :
    Convex ℝ (relaxedFeasibleSet N a p sinr snr W γ τ) := by
  intro u₁ hu₁ u₂ hu₂ a₁ a₂ ha₁ ha₂ ha₁₂
  obtain ⟨hrel₁, hcap₁, hbw₁, hact₁, hacc₁, hbh₁⟩ := mem_relaxedFeasibleSet_iff.mp hu₁
  obtain ⟨hrel₂, hcap₂, hbw₂, hact₂, hacc₂, hbh₂⟩ := mem_relaxedFeasibleSet_iff.mp hu₂
  have hrel : IsRelaxedCache (a₁ • u₁.2 + a₂ • u₂.2) :=
    convex_setOf_isRelaxedCache hrel₁ hrel₂ ha₁ ha₂ ha₁₂
  have hcap : IsCapacityFeasible N (a₁ • u₁.2 + a₂ • u₂.2) :=
    convex_setOf_isCapacityFeasible N hcap₁ hcap₂ ha₁ ha₂ ha₁₂
  have hbw : IsBandwidthFraction (a₁ * u₁.1 + a₂ * u₂.1) :=
    convex_setOf_isBandwidthFraction hbw₁ hbw₂ ha₁ ha₂ ha₁₂
  refine mem_relaxedFeasibleSet_iff.mpr ⟨hrel, hcap, hbw, ?_, ?_, ?_⟩
  · refine ⟨fun i j haij ↦ ?_, fun j hj hload ↦ ?_⟩
    · have hη₁ : 0 < u₁.1 := (isBandwidthActive_iff.mp hact₁).1 i j haij
      have hη₂ : 0 < u₂.1 := (isBandwidthActive_iff.mp hact₂).1 i j haij
      change 0 < a₁ * u₁.1 + a₂ * u₂.1
      rcases ha₁.eq_or_lt with rfl | ha₁pos
      · have ha₂1 : a₂ = 1 := by linarith
        simpa [ha₂1] using hη₂
      · have : 0 < a₁ * u₁.1 := mul_pos ha₁pos hη₁
        have : 0 ≤ a₂ * u₂.1 := mul_nonneg ha₂ hη₂.le
        linarith
    · change 0 < backhaulTrafficLoad a p (a₁ • u₁.2 + a₂ • u₂.2) j at hload
      rw [backhaulTrafficLoad_affine_combo a p u₁.2 u₂.2 ha₁₂ j] at hload
      have hL₁ : 0 ≤ backhaulTrafficLoad a p u₁.2 j :=
        backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp (hrel₁.le_one j)
      have hL₂ : 0 ≤ backhaulTrafficLoad a p u₂.2 j :=
        backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp (hrel₂.le_one j)
      by_cases h1 : 0 < a₁ * backhaulTrafficLoad a p u₁.2 j
      · have ha₁pos : 0 < a₁ := by nlinarith
        have hL₁pos : 0 < backhaulTrafficLoad a p u₁.2 j := by nlinarith
        have hη₁lt : u₁.1 < 1 := (isBandwidthActive_iff.mp hact₁).2 j hj hL₁pos
        have hη₂le : u₂.1 ≤ 1 := hbw₂.le_one
        change a₁ * u₁.1 + a₂ * u₂.1 < 1
        nlinarith
      · have h2 : 0 < a₂ * backhaulTrafficLoad a p u₂.2 j := by linarith
        have ha₂pos : 0 < a₂ := by nlinarith
        have hL₂pos : 0 < backhaulTrafficLoad a p u₂.2 j := by nlinarith
        have hη₂lt : u₂.1 < 1 := (isBandwidthActive_iff.mp hact₂).2 j hj hL₂pos
        have hη₁le : u₁.1 ≤ 1 := hbw₁.le_one
        change a₁ * u₁.1 + a₂ * u₂.1 < 1
        nlinarith
  · rw [isAccessQoS_iff]
    intro i
    have hsum : ∑ j : Fin (B + 1),
          accessRate a p sinr W (a₁ * u₁.1 + a₂ * u₂.1) i j * a i j =
        a₁ * (∑ j : Fin (B + 1), accessRate a p sinr W u₁.1 i j * a i j) +
          a₂ * (∑ j : Fin (B + 1), accessRate a p sinr W u₂.1 i j * a i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [accessRate_apply, accessRate_apply, accessRate_apply]
      ring
    change γ i ≤ ∑ j : Fin (B + 1),
      accessRate a p sinr W (a₁ * u₁.1 + a₂ * u₂.1) i j * a i j
    rw [hsum]
    have hi₁ := isAccessQoS_iff.mp hacc₁ i
    have hi₂ := isAccessQoS_iff.mp hacc₂ i
    calc γ i = a₁ * γ i + a₂ * γ i := by linear_combination γ i * ha₁₂.symm
      _ ≤ a₁ * (∑ j : Fin (B + 1), accessRate a p sinr W u₁.1 i j * a i j) +
            a₂ * (∑ j : Fin (B + 1), accessRate a p sinr W u₂.1 i j * a i j) :=
          add_le_add (mul_le_mul_of_nonneg_left hi₁ ha₁) (mul_le_mul_of_nonneg_left hi₂ ha₂)
  · change IsBackhaulQoS a p snr W τ (a₁ * u₁.1 + a₂ * u₂.1) (a₁ • u₁.2 + a₂ • u₂.2)
    rw [isBackhaulQoS_iff_affine hbw.le_one hW ha hp hsnr hrel.le_one]
    have haff₁ := (isBackhaulQoS_iff_affine hbw₁.le_one hW ha hp hsnr hrel₁.le_one).mp hbh₁
    have haff₂ := (isBackhaulQoS_iff_affine hbw₂.le_one hW ha hp hsnr hrel₂.le_one).mp hbh₂
    intro j hj
    rw [backhaulTrafficLoad_affine_combo a p u₁.2 u₂.2 ha₁₂ j]
    have hj₁ := haff₁ j hj
    have hj₂ := haff₂ j hj
    calc τ j * (B : ℝ) * (a₁ * backhaulTrafficLoad a p u₁.2 j +
            a₂ * backhaulTrafficLoad a p u₂.2 j)
        = a₁ * (τ j * (B : ℝ) * backhaulTrafficLoad a p u₁.2 j) +
            a₂ * (τ j * (B : ℝ) * backhaulTrafficLoad a p u₂.2 j) := by ring
      _ ≤ a₁ * ((1 - u₁.1) * W * Real.logb 2 (1 + snr j)) +
            a₂ * ((1 - u₂.1) * W * Real.logb 2 (1 + snr j)) :=
          add_le_add (mul_le_mul_of_nonneg_left hj₁ ha₁) (mul_le_mul_of_nonneg_left hj₂ ha₂)
      _ = (1 - (a₁ * u₁.1 + a₂ * u₂.1)) * W * Real.logb 2 (1 + snr j) := by
          linear_combination W * Real.logb 2 (1 + snr j) * ha₁₂

/-- Baseline empty-cache matrix $x_{jm} = 0$ storing zero files at every base station. -/
def noCacheMatrix (B K : ℕ) : Fin (B + 1) → Fin K → ℝ :=
  0

theorem noCacheMatrix_def (B K : ℕ) : noCacheMatrix B K = 0 :=
  rfl

@[simp, grind =]
theorem noCacheMatrix_apply (B K : ℕ) (j : Fin (B + 1)) (m : Fin K) :
    noCacheMatrix B K j m = 0 :=
  rfl

/-- The empty-cache matrix `noCacheMatrix B K` satisfies `IsBinaryCache`. -/
theorem isBinaryCache_noCacheMatrix (B K : ℕ) : IsBinaryCache (noCacheMatrix B K) :=
  fun _ _ ↦ Or.inl rfl

/-- The empty-cache matrix `noCacheMatrix B K` satisfies `IsCapacityFeasible N` for every $N$. -/
theorem isCapacityFeasible_noCacheMatrix (B K N : ℕ) :
    IsCapacityFeasible N (noCacheMatrix B K) := by
  intro j _
  simp [noCacheMatrix_apply]

/-- Greedy popularity-rank cache matrix caching up to $N$ lowest-index (highest-popularity) files
at every small cell base station $j \ne 0$ and zero files at the macro base station `0`. -/
def topNCache (B K N : ℕ) (j : Fin (B + 1)) (m : Fin K) : ℝ :=
  if j = 0 then 0 else if m.val < N then 1 else 0

theorem topNCache_def (B K N : ℕ) :
    topNCache B K N = fun j m ↦ if j = 0 then 0 else if m.val < N then 1 else 0 :=
  rfl

@[simp, grind =]
theorem topNCache_apply (B K N : ℕ) (j : Fin (B + 1)) (m : Fin K) :
    topNCache B K N j m = if j = 0 then 0 else if m.val < N then 1 else 0 :=
  rfl

/-- The greedy top-$N$ cache matrix `topNCache B K N` satisfies `IsBinaryCache`. -/
theorem isBinaryCache_topNCache (B K N : ℕ) : IsBinaryCache (topNCache B K N) := by
  intro j m
  rw [topNCache_apply]
  split_ifs <;> simp

private lemma card_filter_val_lt_eq {K N : ℕ} (hNK : N ≤ K) :
    (Finset.univ.filter (fun m : Fin K ↦ m.val < N)).card = N := by
  have himg : (Finset.univ.filter (fun m : Fin K ↦ m.val < N)).image Fin.val =
      Finset.range N := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma card_filter_val_lt_le (K N : ℕ) :
    (Finset.univ.filter (fun m : Fin K ↦ m.val < N)).card ≤ N := by
  have hsub : (Finset.univ.filter (fun m : Fin K ↦ m.val < N)).image Fin.val ⊆
      Finset.range N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  calc (Finset.univ.filter (fun m : Fin K ↦ m.val < N)).card
      = ((Finset.univ.filter (fun m : Fin K ↦ m.val < N)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

/-- The greedy top-$N$ cache matrix `topNCache B K N` satisfies `IsCapacityFeasible N`. -/
theorem isCapacityFeasible_topNCache (B K N : ℕ) :
    IsCapacityFeasible N (topNCache B K N) := by
  intro j hj
  simp only [topNCache_apply, hj, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_filter_val_lt_le K N

/-- For any nonincreasing nonnegative file popularity vector $p$, nonnegative user associations $a$,
and relaxed capacity-feasible cache matrix $x$, the greedy placement `topNCache B K N` minimizes
wireless backhaul traffic load simultaneously at every small cell base station $j \ne 0$. -/
theorem backhaulTrafficLoad_topNCache_le {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ m, 0 ≤ p m) (ha : ∀ i j, 0 ≤ a i j)
    (hx : IsRelaxedCache x) (hcap : IsCapacityFeasible N x) {j : Fin (B + 1)} (hj : j ≠ 0) :
    backhaulTrafficLoad a p (topNCache B K N) j ≤ backhaulTrafficLoad a p x j := by
  have hfac : ∀ y : Fin (B + 1) → Fin K → ℝ,
      backhaulTrafficLoad a p y j =
        (∑ i : Fin U, a i j) * ∑ m : Fin K, p m * (1 - y j m) := by
    intro y
    rw [backhaulTrafficLoad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hfac, hfac]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ ↦ ha i j)
  suffices hhit : ∑ m : Fin K, p m * x j m ≤ ∑ m : Fin K, p m * topNCache B K N j m by
    have hexp : ∀ y : Fin (B + 1) → Fin K → ℝ,
        ∑ m : Fin K, p m * (1 - y j m) =
          (∑ m : Fin K, p m) - ∑ m : Fin K, p m * y j m := by
      intro y
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hexp, hexp]
    linarith
  rcases le_or_gt K N with hKN | hNK
  · refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm : m.val < N := lt_of_lt_of_le m.isLt hKN
    simp only [topNCache_apply, hj, hm, ↓reduceIte, mul_one]
    exact mul_le_of_le_one_right (hp_nonneg m) (hx.le_one j m)
  · let S₁ : Finset (Fin K) := Finset.univ.filter (fun m : Fin K ↦ m.val < N)
    let S₂ : Finset (Fin K) := Finset.univ.filter (fun m : Fin K ↦ ¬ m.val < N)
    have hsplit : ∀ f : Fin K → ℝ,
        ∑ m : Fin K, f m = (∑ m ∈ S₁, f m) + ∑ m ∈ S₂, f m := fun f ↦
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin K ↦ m.val < N) f).symm
    rw [hsplit, hsplit]
    have htop₁ : ∑ m ∈ S₁, p m * topNCache B K N j m = ∑ m ∈ S₁, p m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m.val < N := (Finset.mem_filter.mp hm).2
      simp [topNCache_apply, hj, hlt]
    have htop₂ : ∑ m ∈ S₂, p m * topNCache B K N j m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hnlt : ¬ m.val < N := (Finset.mem_filter.mp hm).2
      simp [topNCache_apply, hj, hnlt]
    rw [htop₁, htop₂, add_zero]
    suffices hexch : ∑ m ∈ S₂, p m * x j m ≤ ∑ m ∈ S₁, p m * (1 - x j m) by
      have hsub : ∑ m ∈ S₁, p m * (1 - x j m) =
          (∑ m ∈ S₁, p m) - ∑ m ∈ S₁, p m * x j m := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    let m₀ : Fin K := ⟨N, hNK⟩
    have hS₂ : ∑ m ∈ S₂, p m * x j m ≤ p m₀ * ∑ m ∈ S₂, x j m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm₀le : m₀ ≤ m := Fin.le_iff_val_le_val.mpr (Nat.not_lt.mp (Finset.mem_filter.mp hm).2)
      exact mul_le_mul_of_nonneg_right (hp_anti hm₀le) (hx.nonneg j m)
    have hS₁ : p m₀ * ∑ m ∈ S₁, (1 - x j m) ≤ ∑ m ∈ S₁, p m * (1 - x j m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmlem₀ : m ≤ m₀ := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hm).2.le
      exact mul_le_mul_of_nonneg_right (hp_anti hmlem₀) (sub_nonneg.mpr (hx.le_one j m))
    have hcap' : (∑ m ∈ S₁, x j m) + ∑ m ∈ S₂, x j m ≤ (N : ℝ) := by
      rw [← hsplit]
      exact hcap j hj
    have hcard : ∑ m ∈ S₁, (1 - x j m) = (N : ℝ) - ∑ m ∈ S₁, x j m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_val_lt_eq hNK.le,
        nsmul_eq_mul, mul_one]
    have hmass : ∑ m ∈ S₂, x j m ≤ ∑ m ∈ S₁, (1 - x j m) := by linarith
    exact hS₂.trans ((mul_le_mul_of_nonneg_left hmass (hp_nonneg m₀)).trans hS₁)

/-- Under Zipf file popularity `zipfProb K r` with nonnegative skewness $r \ge 0$, `topNCache`
minimizes wireless backhaul traffic load at every SBS $j \ne 0$ among all relaxed capacity-feasible
cache matrices. -/
theorem backhaulTrafficLoad_topNCache_le_zipf {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {r : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hr : 0 ≤ r) (ha : ∀ i j, 0 ≤ a i j) (hx : IsRelaxedCache x)
    (hcap : IsCapacityFeasible N x) {j : Fin (B + 1)} (hj : j ≠ 0) :
    backhaulTrafficLoad a (zipfProb K r) (topNCache B K N) j ≤
      backhaulTrafficLoad a (zipfProb K r) x j :=
  backhaulTrafficLoad_topNCache_le (antitone_zipfProb hr) (zipfProb_nonneg r) ha hx hcap hj

/-- Strictly positive wireless backhaul QoS threshold vector on the concrete 2D Euclidean HetNet
witness, set to half the achievable backhaul rate of SBS `1` at $\eta = 1 / 2$ under `topNCache`. -/
noncomputable def erratum14dTau (j : Fin 2) : ℝ :=
  if j = 0 then 0
  else (1 / 2) *
    backhaulRate erratum14dAssoc (zipfProb 2 1) erratum14dSNR table1BandwidthHz
      (1 / 2) (topNCache 1 2 1) j

theorem erratum14dTau_def (j : Fin 2) :
    erratum14dTau j =
      if j = 0 then 0
      else (1 / 2) *
        backhaulRate erratum14dAssoc (zipfProb 2 1) erratum14dSNR table1BandwidthHz
          (1 / 2) (topNCache 1 2 1) j :=
  rfl

/-- Intended-domain joint non-vacuity check: on the concrete 2D Euclidean HetNet witness with
Table I parameters, Zipf popularity `zipfProb 2 1`, cache capacity $N = 1 < K = 2$ (exhibiting both
a local cache hit and a positive wireless backhaul cache-miss load), and positive QoS thresholds,
the pair $(1 / 2, \mathrm{topNCache}\,1\,2\,1)$ belongs to `feasibleSet`. -/
theorem erratum14d_feasibleSet_mem :
    ((1 / 2 : ℝ), topNCache 1 2 1) ∈
      feasibleSet 1 erratum14dAssoc (zipfProb 2 1) erratum14dSINR erratum14dSNR
        table1BandwidthHz erratum14dGamma erratum14dTau := by
  have hload1 : 0 < backhaulTrafficLoad erratum14dAssoc (zipfProb 2 1) (topNCache 1 2 1) 1 := by
    rw [backhaulTrafficLoad_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [topNCache_apply, one_ne_zero, ↓reduceIte, Fin.val_zero, Nat.zero_lt_one,
      Fin.val_one, lt_self_iff_false, sub_self, zero_mul, zero_add, sub_zero, one_mul,
      erratum14dAssoc_values.2, mul_one]
    exact zipfProb_pos 1 1
  have hr1 : 0 < backhaulRate erratum14dAssoc (zipfProb 2 1) erratum14dSNR table1BandwidthHz
      (1 / 2) (topNCache 1 2 1) 1 :=
    backhaulRate_pos (by decide) (by norm_num) table1BandwidthHz_pos hload1
      (erratum14dSNR_pos one_ne_zero)
  have hbw : IsBandwidthFraction (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hbh : IsBackhaulQoS erratum14dAssoc (zipfProb 2 1) erratum14dSNR table1BandwidthHz
      erratum14dTau (1 / 2) (topNCache 1 2 1) := by
    intro j hj _
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    rw [erratum14dTau_def, ite_eq_right one_ne_zero]
    linarith
  have hτpos : ∀ j ≠ 0, 0 < erratum14dTau j := by
    intro j hj
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    rw [erratum14dTau_def, ite_eq_right one_ne_zero]
    positivity
  refine mem_feasibleSet_iff.mpr
    ⟨isBinaryCache_topNCache 1 2 1, isCapacityFeasible_topNCache 1 2 1, hbw,
      isBandwidthActive_of_pos_qos hbw ⟨0, erratum14dGamma_pos⟩ hτpos
        erratum14d_repaired_feasible hbh,
      erratum14d_repaired_feasible, hbh⟩

end FeasibleSetsAndTopNCache

end Papers.arxiv_2201_08308
