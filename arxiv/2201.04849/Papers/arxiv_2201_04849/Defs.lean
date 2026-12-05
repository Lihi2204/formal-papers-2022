module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Han, Dachuan Xu, Yicheng Xu, Ping Yang,
   "Approximate the individually fair k-center with outliers", arXiv:2201.04849,
   https://arxiv.org/abs/2201.04849. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import CslibFrontier.Foundations.Data.Fintype.OrderStatistic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Individually Fair k-Center with Outliers (IFkCO)

This module formalizes Section 2.1 ("Problem descriptions") of Lu Han, Dachuan Xu, Yicheng Xu,
and Ping Yang, *Approximate the individually fair k-center with outliers* (`arXiv:2201.04849`,
`main.tex`, lines 206–237).

## Main definitions

* `outlierRank`: the 1-indexed neighborhood rank `⌈(n - q) / k⌉` in `ℕ`.
* `neighborBall`: the closed neighborhood `V(i, r) = {j ∈ V | dist i j ≤ r}`.
* `outlierNeighborhoodRadius`: the outlier-related neighborhood radius `NR_q(i)`, defined via
  `Fintype.orderStatistic` from `CslibFrontier.Foundations.Data.Fintype.OrderStatistic`.
* `neighborhoodRadius`: the IFkC neighborhood radius `NR(i) = NR_0(i)`.
* `Solution`: an IFkCO solution `(S, O, σ)` together with its feasibility predicate `IsFeasible`,
  nearest-center assignment predicate `IsNearestAssign`, and fairness ratio `fairnessRatio`.
* `IFkCSolution`: an IFkC solution `(S, σ)` and its fairness ratio `ifkcFairnessRatio`, together
  with its canonical reduction to IFkCO at `q = 0`.
* `optFairnessRatio`, `IsOptimal`: the optimal fairness ratio `OPT` over all feasible solutions.

## Main results

* `outlierRank_eq_natCeil`: `outlierRank n k q = ⌈((n - q : ℕ) : ℝ) / k⌉₊` for `0 < k`.
* `outlierNeighborhoodRadius_le_iff`: `NR_q(i) ≤ r ↔ outlierRank n k q ≤ |V(i, r)|`.
* `outlierNeighborhoodRadius_pos`: on a `MetricSpace`, `0 < NR_q(i)` whenever `0 < k` and
  `k + q < |V|`.
* `coe_dist_eq_centerDist_of_isNearestAssign`: bridges nearest-center assignments to
  `Cslib.Algorithms.Lean.KCenter.centerDist`.
* `exists_isOptimal`, `optFairnessRatio_le`, `le_optFairnessRatio`: attainment and universal
  characterization of `OPT`.
-/

public section

namespace Papers.arxiv_2201_04849

open Finset

section NeighborhoodRadius

/-- The 1-indexed outlier-adjusted neighborhood rank `⌈(n - q) / k⌉` computed in `ℕ`.
For `0 < k` and `q ≤ n`, this equals `⌈((n - q : ℕ) : ℝ) / (k : ℝ)⌉₊`. -/
def outlierRank (n k q : ℕ) : ℕ :=
  (n - q + k - 1) / k

/-- For `k = 0`, `outlierRank` evaluates to `0`. -/
@[simp]
theorem outlierRank_zero_right (n q : ℕ) : outlierRank n 0 q = 0 := by
  simp only [outlierRank, Nat.div_zero]

/-- For `k = 1`, `outlierRank n 1 q = n - q`. -/
@[simp]
theorem outlierRank_one_right (n q : ℕ) : outlierRank n 1 q = n - q := by
  simp only [outlierRank, Nat.add_sub_cancel, Nat.div_one]

/-- `outlierRank n k q` is at least `1` whenever `0 < k` and `q < n`. -/
theorem one_le_outlierRank {n k q : ℕ} (hk : 0 < k) (hq : q < n) :
    1 ≤ outlierRank n k q := by
  unfold outlierRank
  exact (Nat.le_div_iff_mul_le hk).2 (by omega)

/-- `outlierRank n k q` is at least `2` whenever `0 < k` and `k + q < n`. -/
theorem two_le_outlierRank {n k q : ℕ} (hk : 0 < k) (hkq : k + q < n) :
    2 ≤ outlierRank n k q := by
  unfold outlierRank
  exact (Nat.le_div_iff_mul_le hk).2 (by omega)

/-- `outlierRank n k q` never exceeds `n` when `0 < k`. -/
theorem outlierRank_le_card {n k q : ℕ} (hk : 0 < k) :
    outlierRank n k q ≤ n := by
  unfold outlierRank
  have h1 : n - q ≤ n := Nat.sub_le n q
  have h2 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have h : n - q + k - 1 < (n + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n k]
    omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hk).2 h)

/-- Multiplicative lower bound: `n - q ≤ k * outlierRank n k q` whenever `0 < k`. -/
theorem sub_le_mul_outlierRank {n k q : ℕ} (hk : 0 < k) :
    n - q ≤ k * outlierRank n k q := by
  unfold outlierRank
  have hmod := Nat.div_add_mod (n - q + k - 1) k
  have hlt : (n - q + k - 1) % k < k := Nat.mod_lt _ hk
  omega

/-- Multiplicative equivalence: `outlierRank n k q ≤ m ↔ n - q ≤ k * m` whenever `0 < k`. -/
theorem outlierRank_le_iff {n k q m : ℕ} (hk : 0 < k) :
    outlierRank n k q ≤ m ↔ n - q ≤ k * m := by
  constructor
  · intro h
    exact (sub_le_mul_outlierRank hk).trans (Nat.mul_le_mul_left k h)
  · intro h
    unfold outlierRank
    have hlt : n - q + k - 1 < (m + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m k]
      omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hk).2 hlt)

/-- Real lower bound: `((n : ℝ) - q) / k ≤ outlierRank n k q` whenever `0 < k` and `q ≤ n`. -/
theorem sub_div_le_outlierRank {n k q : ℕ} (hk : 0 < k) (hq : q ≤ n) :
    ((n : ℝ) - (q : ℝ)) / (k : ℝ) ≤ (outlierRank n k q : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  rw [div_le_iff₀ hkR]
  have hnat : ((n - q : ℕ) : ℝ) ≤ (k : ℝ) * (outlierRank n k q : ℝ) := by
    exact_mod_cast sub_le_mul_outlierRank (n := n) (q := q) hk
  rw [Nat.cast_sub hq] at hnat
  linarith

/-- `outlierRank n k q` agrees with the real ceiling `⌈((n - q : ℕ) : ℝ) / k⌉₊`. -/
theorem outlierRank_eq_natCeil {n k q : ℕ} (hk : 0 < k) :
    outlierRank n k q = ⌈((n - q : ℕ) : ℝ) / (k : ℝ)⌉₊ := by
  by_cases hq : n ≤ q
  · have hsub : n - q = 0 := Nat.sub_eq_zero_of_le hq
    have hrank : outlierRank n k q = 0 := by
      unfold outlierRank
      rw [hsub, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [hrank, hsub]
    simp only [Nat.cast_zero, zero_div, Nat.ceil_zero]
  · have hql : q < n := Nat.lt_of_not_ge hq
    have hpos : 1 ≤ outlierRank n k q := one_le_outlierRank hk hql
    have hne : outlierRank n k q ≠ 0 := by omega
    symm
    refine (Nat.ceil_eq_iff hne).2 ?_
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hkR]
      have hnot : ¬ outlierRank n k q ≤ outlierRank n k q - 1 := by omega
      have hgt : k * (outlierRank n k q - 1) < n - q :=
        Nat.lt_of_not_ge fun h => hnot ((outlierRank_le_iff hk).2 h)
      have hcast : ((k * (outlierRank n k q - 1) : ℕ) : ℝ) < ((n - q : ℕ) : ℝ) :=
        Nat.cast_lt.2 hgt
      rw [Nat.cast_mul] at hcast
      linarith
    · rw [div_le_iff₀ hkR]
      have hnat : ((n - q : ℕ) : ℝ) ≤ (k : ℝ) * (outlierRank n k q : ℝ) := by
        exact_mod_cast sub_le_mul_outlierRank (n := n) (q := q) hk
      linarith

/-- `outlierRank` is antitone in the outlier budget `q`. -/
theorem outlierRank_antitone_q {n k q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    outlierRank n k q₂ ≤ outlierRank n k q₁ := by
  unfold outlierRank
  exact Nat.div_le_div_right (by omega)

/-- The closed neighborhood ball `V(i, r) = {j ∈ V | dist i j ≤ r}` in a finite pseudometric
space. -/
noncomputable def neighborBall {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (i : V) (r : ℝ) : Finset V :=
  @Finset.filter V (fun j ↦ dist i j ≤ r) (Classical.decPred _) Finset.univ

/-- Membership in `neighborBall i r` is equivalent to `dist i j ≤ r`. -/
@[simp]
theorem mem_neighborBall {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {i j : V} {r : ℝ} : j ∈ neighborBall i r ↔ dist i j ≤ r := by
  classical
  simp only [neighborBall, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Monotonicity of `neighborBall i r` in the radius `r`. -/
@[gcongr]
theorem neighborBall_subset_neighborBall {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {i : V} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : neighborBall i r₁ ⊆ neighborBall i r₂ := fun _ hj =>
  mem_neighborBall.2 ((mem_neighborBall.1 hj).trans h)

/-- A vertex belongs to its own closed ball of any nonnegative radius. -/
theorem self_mem_neighborBall {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {i : V} {r : ℝ} (hr : 0 ≤ r) : i ∈ neighborBall i r := by
  rw [mem_neighborBall, dist_self]
  exact hr

/-- In a metric space, the closed ball of radius `0` around `i` is the singleton `{i}`. -/
@[simp]
theorem neighborBall_zero_metric {V : Type*} [Fintype V] [MetricSpace V] (i : V) :
    neighborBall i 0 = {i} := by
  ext j
  simp only [mem_neighborBall, Finset.mem_singleton]
  constructor
  · intro h
    exact (dist_eq_zero.1 (le_antisymm h dist_nonneg)).symm
  · rintro rfl
    simp only [dist_self, le_refl]

/-- The outlier-related neighborhood radius `NR_q(i)`: the distance from `i` to its
`⌈(n - q) / k⌉`-th nearest neighbor in `V`, where `i` itself is its 1st nearest neighbor. -/
noncomputable def outlierNeighborhoodRadius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k q : ℕ) (i : V) : ℝ :=
  Fintype.orderStatistic (fun j : V ↦ dist i j) (outlierRank (Fintype.card V) k q - 1)

/-- The IFkC neighborhood radius `NR(i)`: the distance from `i` to its `⌈n / k⌉`-th nearest
neighbor in `V`, equal to `outlierNeighborhoodRadius k 0 i`. -/
noncomputable def neighborhoodRadius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k : ℕ) (i : V) : ℝ :=
  outlierNeighborhoodRadius k 0 i

/-- `neighborhoodRadius` is the `q = 0` specialization of `outlierNeighborhoodRadius`. -/
theorem neighborhoodRadius_eq_outlierNeighborhoodRadius_zero {V : Type*} [Fintype V]
    [Nonempty V] [PseudoMetricSpace V] (k : ℕ) (i : V) :
    neighborhoodRadius k i = outlierNeighborhoodRadius k 0 i := by
  unfold neighborhoodRadius
  rfl

/-- Threshold characterization of `NR_q(i)`: `NR_q(i) ≤ r` if and only if at least
`outlierRank |V| k q` vertices lie within distance `r` of `i`. -/
theorem outlierNeighborhoodRadius_le_iff {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V) (i : V) (r : ℝ) :
    outlierNeighborhoodRadius k q i ≤ r ↔
      outlierRank (Fintype.card V) k q ≤ (neighborBall i r).card := by
  classical
  have h1 : 1 ≤ outlierRank (Fintype.card V) k q := one_le_outlierRank hk hq
  have hle : outlierRank (Fintype.card V) k q ≤ Fintype.card V := outlierRank_le_card hk
  have hlt : outlierRank (Fintype.card V) k q - 1 < Fintype.card V := by omega
  have hiff := Fintype.lt_orderStatistic_iff (fun j : V ↦ dist i j) hlt r
  have hball : (Finset.univ.filter fun j : V ↦ dist i j ≤ r) = neighborBall i r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborBall]
  rw [hball] at hiff
  rw [← not_lt, outlierNeighborhoodRadius, hiff, not_le]
  omega

/-- Threshold characterization of `NR(i)`: `NR(i) ≤ r` if and only if at least `⌈|V| / k⌉`
vertices lie within distance `r` of `i`. -/
theorem neighborhoodRadius_le_iff {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} (hk : 0 < k) (i : V) (r : ℝ) :
    neighborhoodRadius k i ≤ r ↔
      outlierRank (Fintype.card V) k 0 ≤ (neighborBall i r).card := by
  rw [neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  exact outlierNeighborhoodRadius_le_iff hk Fintype.card_pos i r

/-- `NR_q(i)` is always attained as a distance `dist i j` for some `j ∈ V`. -/
theorem exists_dist_eq_outlierNeighborhoodRadius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k q : ℕ) (i : V) :
    ∃ j : V, dist i j = outlierNeighborhoodRadius k q i := by
  unfold outlierNeighborhoodRadius
  rw [Fintype.orderStatistic_eq_min]
  have hlt : min (outlierRank (Fintype.card V) k q - 1) (Fintype.card V - 1) < Fintype.card V :=
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
  exact (Fintype.orderStatistic_isOrderStatistic (fun j : V ↦ dist i j) hlt).1

/-- `NR_q(i)` is nonnegative. -/
theorem outlierNeighborhoodRadius_nonneg {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k q : ℕ) (i : V) :
    0 ≤ outlierNeighborhoodRadius k q i := by
  obtain ⟨j, hj⟩ := exists_dist_eq_outlierNeighborhoodRadius k q i
  rw [← hj]
  exact dist_nonneg

/-- `NR(i)` is nonnegative. -/
theorem neighborhoodRadius_nonneg {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k : ℕ) (i : V) :
    0 ≤ neighborhoodRadius k i := by
  rw [neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  exact outlierNeighborhoodRadius_nonneg k 0 i

/-- The closed ball `V(i, NR_q(i))` contains at least `⌈(|V| - q) / k⌉` vertices. -/
theorem outlierRank_le_card_neighborBall {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V) (i : V) :
    outlierRank (Fintype.card V) k q ≤ (neighborBall i (outlierNeighborhoodRadius k q i)).card :=
  (outlierNeighborhoodRadius_le_iff hk hq i _).1 le_rfl

/-- Real cardinality lower bound on `V(i, NR_q(i))`: `(|V| - q) / k ≤ |V(i, NR_q(i))|`. -/
theorem sub_div_le_card_neighborBall {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V) (i : V) :
    ((Fintype.card V : ℝ) - (q : ℝ)) / (k : ℝ) ≤
      ((neighborBall i (outlierNeighborhoodRadius k q i)).card : ℝ) :=
  (sub_div_le_outlierRank hk hq.le).trans (Nat.cast_le.2 (outlierRank_le_card_neighborBall hk hq i))

/-- Real cardinality lower bound on `V(i, NR(i))`: `|V| / k ≤ |V(i, NR(i))|`. -/
theorem card_div_le_card_neighborBall {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} (hk : 0 < k) (i : V) :
    (Fintype.card V : ℝ) / (k : ℝ) ≤
      ((neighborBall i (neighborhoodRadius k i)).card : ℝ) := by
  rw [neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  simpa only [Nat.cast_zero, sub_zero] using sub_div_le_card_neighborBall hk Fintype.card_pos i

/-- On a metric space with `0 < k` and `k + q < |V|`, every outlier-related neighborhood radius
`NR_q(i)` is strictly positive. -/
theorem outlierNeighborhoodRadius_pos {V : Type*} [Fintype V] [Nonempty V]
    [MetricSpace V] {k q : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V) (i : V) :
    0 < outlierNeighborhoodRadius k q i := by
  have hq : q < Fintype.card V := by omega
  by_contra hle
  push Not at hle
  have hcard := (outlierNeighborhoodRadius_le_iff hk hq i 0).1 hle
  rw [neighborBall_zero_metric, Finset.card_singleton] at hcard
  have h2 := two_le_outlierRank hk hkq
  omega

/-- `NR_q(i)` is antitone in `q` (for `q₁ ≤ q₂ < |V|`). -/
theorem outlierNeighborhoodRadius_antitone_q {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q₁ q₂ : ℕ} (hk : 0 < k) (hq : q₁ ≤ q₂) (hq₂ : q₂ < Fintype.card V)
    (i : V) :
    outlierNeighborhoodRadius k q₂ i ≤ outlierNeighborhoodRadius k q₁ i := by
  rw [outlierNeighborhoodRadius_le_iff hk hq₂]
  exact (outlierRank_antitone_q hq).trans
    (outlierRank_le_card_neighborBall hk (lt_of_le_of_lt hq hq₂) i)

/-- `NR_q(i) ≤ NR(i)` for any `q < |V|` and `0 < k`. -/
theorem outlierNeighborhoodRadius_le_neighborhoodRadius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V) (i : V) :
    outlierNeighborhoodRadius k q i ≤ neighborhoodRadius k i := by
  rw [neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  exact outlierNeighborhoodRadius_antitone_q hk (Nat.zero_le q) hq i

end NeighborhoodRadius

section Solutions

/-- A solution `(S, O, σ)` to an IFkCO instance on vertex set `V`:
a set of selected centers `S`, a set of selected outliers `O`, and an assignment `σ`
mapping every served vertex `i ∉ O` into `S`. -/
@[ext]
structure Solution (V : Type*) where
  /-- The set `S ⊆ V` of selected centers. -/
  centers : Finset V
  /-- The set `O ⊆ V` of selected outliers. -/
  outliers : Finset V
  /-- The assignment `σ : V → V`, restricted to served vertices `V \ O`. -/
  assign : V → V
  /-- Every served vertex `i ∉ O` is assigned to a selected center in `S`. -/
  assign_mem : ∀ i, i ∉ outliers → assign i ∈ centers

/-- The set `V \ O` of served (non-outlier) vertices of a solution. -/
noncomputable def Solution.served {V : Type*} [Fintype V] (sol : Solution V) : Finset V :=
  @Finset.filter V (fun i ↦ i ∉ sol.outliers) (Classical.decPred _) Finset.univ

/-- Membership in `sol.served` is equivalent to `i ∉ sol.outliers`. -/
@[simp]
theorem Solution.mem_served {V : Type*} [Fintype V]
    {sol : Solution V} {i : V} : i ∈ sol.served ↔ i ∉ sol.outliers := by
  classical
  simp only [Solution.served, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A solution `(S, O, σ)` is feasible for budgets `(k, q)` if `|S| ≤ k` and `|O| ≤ q`. -/
def Solution.IsFeasible {V : Type*} (sol : Solution V) (k q : ℕ) : Prop :=
  sol.centers.card ≤ k ∧ sol.outliers.card ≤ q

/-- Characterization of feasibility without `@[simp]`. -/
theorem Solution.isFeasible_iff {V : Type*} (sol : Solution V) (k q : ℕ) :
    sol.IsFeasible k q ↔ sol.centers.card ≤ k ∧ sol.outliers.card ≤ q := Iff.rfl

/-- Cardinality identity `|V \ O| = |V| - |O|` for served vertices. -/
theorem Solution.card_served {V : Type*} [Fintype V] (sol : Solution V) :
    sol.served.card = Fintype.card V - sol.outliers.card := by
  classical
  have heq : sol.served = Finset.univ \ sol.outliers := by
    ext i
    simp only [Solution.mem_served, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Any feasible solution with `q < |V|` serves at least `|V| - q` vertices. -/
theorem Solution.sub_le_card_served {V : Type*} [Fintype V]
    {sol : Solution V} {k q : ℕ} (hfeas : sol.IsFeasible k q) :
    Fintype.card V - q ≤ sol.served.card := by
  rw [sol.card_served]
  exact Nat.sub_le_sub_left hfeas.2 _

/-- Any feasible solution with `q < |V|` has a nonempty served vertex set. -/
theorem Solution.served_nonempty {V : Type*} [Fintype V]
    {sol : Solution V} {k q : ℕ} (hfeas : sol.IsFeasible k q) (hq : q < Fintype.card V) :
    sol.served.Nonempty := by
  rw [← Finset.card_pos]
  have h := sol.sub_le_card_served hfeas
  omega

/-- Any feasible solution with `q < |V|` selects at least one center. -/
theorem Solution.centers_nonempty {V : Type*} [Fintype V]
    {sol : Solution V} {k q : ℕ} (hfeas : sol.IsFeasible k q) (hq : q < Fintype.card V) :
    sol.centers.Nonempty := by
  obtain ⟨i, hi⟩ := sol.served_nonempty hfeas hq
  exact ⟨sol.assign i, sol.assign_mem i (Solution.mem_served.1 hi)⟩

/-- `IsNearestAssign S O σ` asserts that for every served vertex `i ∉ O`, `σ i` belongs to `S`
and attains the minimum distance `min_{h ∈ S} dist i h`. -/
def IsNearestAssign {V : Type*} [PseudoMetricSpace V] (S O : Finset V) (σ : V → V) : Prop :=
  ∀ i, i ∉ O → σ i ∈ S ∧ ∀ h ∈ S, dist i (σ i) ≤ dist i h

/-- Characterization of `IsNearestAssign` without `@[simp]`. -/
theorem isNearestAssign_iff {V : Type*} [PseudoMetricSpace V] {S O : Finset V} {σ : V → V} :
    IsNearestAssign S O σ ↔ ∀ i, i ∉ O → σ i ∈ S ∧ ∀ h ∈ S, dist i (σ i) ≤ dist i h :=
  Iff.rfl

/-- Under a nearest-center assignment, every served vertex is assigned to a center in `S`. -/
theorem IsNearestAssign.mem {V : Type*} [PseudoMetricSpace V] {S O : Finset V} {σ : V → V}
    (hσ : IsNearestAssign S O σ) {i : V} (hi : i ∉ O) : σ i ∈ S :=
  (hσ i hi).1

/-- Under a nearest-center assignment, `σ i` is at least as close to `i` as any center `h ∈ S`. -/
theorem IsNearestAssign.le {V : Type*} [PseudoMetricSpace V] {S O : Finset V} {σ : V → V}
    (hσ : IsNearestAssign S O σ) {i : V} (hi : i ∉ O) {h : V} (hh : h ∈ S) :
    dist i (σ i) ≤ dist i h :=
  (hσ i hi).2 h hh

/-- Bridge to `Cslib.Algorithms.Lean.KCenter.centerDist`: a nearest-center assignment attains
`centerDist dist S i` at every served vertex `i ∉ O`. -/
theorem coe_dist_eq_centerDist_of_isNearestAssign {V : Type*} [PseudoMetricSpace V]
    {S O : Finset V} {σ : V → V} (hσ : IsNearestAssign S O σ) {i : V} (hi : i ∉ O) :
    (dist i (σ i) : WithTop ℝ) = Cslib.Algorithms.Lean.KCenter.centerDist dist S i := by
  obtain ⟨hmem, hmin⟩ := hσ i hi
  refine le_antisymm ?_ (Cslib.Algorithms.Lean.KCenter.centerDist_le_of_mem hmem)
  exact le_of_not_gt fun hlt => by
    obtain ⟨c, hc, hlt'⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_lt_coe_iff.1 hlt
    exact not_lt_of_ge (hmin c hc) hlt'

/-- Noncomputable nearest-center assignment `σ(i) = arg min_{h ∈ S} dist i h` for nonempty `S`. -/
noncomputable def nearestAssign {V : Type*} [PseudoMetricSpace V] (S : Finset V)
    (hS : S.Nonempty) : V → V := fun i ↦
  (Finset.exists_min_image S (fun h ↦ dist i h) hS).choose

/-- `nearestAssign S hS` satisfies `IsNearestAssign S O` for every outlier set `O`. -/
theorem isNearestAssign_nearestAssign {V : Type*} [PseudoMetricSpace V] (S O : Finset V)
    (hS : S.Nonempty) : IsNearestAssign S O (nearestAssign S hS) := fun i _ =>
  (Finset.exists_min_image S (fun h ↦ dist i h) hS).choose_spec

/-- Canonical solution built from a center set `S`, outlier set `O`, and proof that `S` is
nonempty whenever `V \ O` is nonempty. -/
noncomputable def mkNearestSolution {V : Type*} [PseudoMetricSpace V] (S O : Finset V)
    (hSO : (∃ i : V, i ∉ O) → S.Nonempty) : Solution V where
  centers := S
  outliers := O
  assign := fun i ↦
    if h : S.Nonempty then nearestAssign S h i else i
  assign_mem := fun i hi => by
    have hS : S.Nonempty := hSO ⟨i, hi⟩
    simp only [hS, ↓reduceDIte]
    exact (isNearestAssign_nearestAssign S O hS i hi).1

/-- `mkNearestSolution` has center set `S`. -/
@[simp]
theorem mkNearestSolution_centers {V : Type*} [PseudoMetricSpace V] (S O : Finset V)
    (hSO : (∃ i : V, i ∉ O) → S.Nonempty) :
    (mkNearestSolution S O hSO).centers = S := by
  unfold mkNearestSolution
  rfl

/-- `mkNearestSolution` has outlier set `O`. -/
@[simp]
theorem mkNearestSolution_outliers {V : Type*} [PseudoMetricSpace V] (S O : Finset V)
    (hSO : (∃ i : V, i ∉ O) → S.Nonempty) :
    (mkNearestSolution S O hSO).outliers = O := by
  unfold mkNearestSolution
  rfl

/-- `mkNearestSolution` uses a nearest-center assignment on all served vertices. -/
theorem isNearestAssign_mkNearestSolution {V : Type*} [PseudoMetricSpace V] (S O : Finset V)
    (hSO : (∃ i : V, i ∉ O) → S.Nonempty) :
    IsNearestAssign S O (mkNearestSolution S O hSO).assign := fun i hi => by
  have hS : S.Nonempty := hSO ⟨i, hi⟩
  simp only [mkNearestSolution, hS, ↓reduceDIte]
  exact isNearestAssign_nearestAssign S O hS i hi

/-- The outlier-related fairness ratio of a solution `(S, O, σ)`:
`α(S, O, σ) = max_{i ∈ V \ O} d(σ(i), i) / NR_q(i)` (and `0` when `V \ O` is empty). -/
noncomputable def fairnessRatio {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (sol : Solution V) : ℝ :=
  if h : sol.served.Nonempty then
    sol.served.sup' h fun i ↦ dist (sol.assign i) i / outlierNeighborhoodRadius k q i
  else 0

/-- Every served vertex's individual fairness ratio is bounded above by `fairnessRatio`. -/
theorem div_outlierNeighborhoodRadius_le_fairnessRatio {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} {sol : Solution V} {i : V} (hi : i ∉ sol.outliers) :
    dist (sol.assign i) i / outlierNeighborhoodRadius k q i ≤ fairnessRatio k q sol := by
  have his : i ∈ sol.served := Solution.mem_served.2 hi
  have hne : sol.served.Nonempty := ⟨i, his⟩
  unfold fairnessRatio
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun v ↦ dist (sol.assign v) v / outlierNeighborhoodRadius k q v) his

/-- Upper-bound characterization of `fairnessRatio` when at least one vertex is served. -/
theorem fairnessRatio_le_iff {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hne : ∃ i : V, i ∉ sol.outliers) {r : ℝ} :
    fairnessRatio k q sol ≤ r ↔
      ∀ i, i ∉ sol.outliers → dist (sol.assign i) i / outlierNeighborhoodRadius k q i ≤ r := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hne' : sol.served.Nonempty := ⟨i₀, Solution.mem_served.2 hi₀⟩
  unfold fairnessRatio
  simp only [hne', ↓reduceDIte, Finset.sup'_le_iff, Solution.mem_served]

/-- `fairnessRatio` is always nonnegative. -/
theorem fairnessRatio_nonneg {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (sol : Solution V) : 0 ≤ fairnessRatio k q sol := by
  unfold fairnessRatio
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    have hterm : 0 ≤ dist (sol.assign i) i / outlierNeighborhoodRadius k q i :=
      div_nonneg dist_nonneg (outlierNeighborhoodRadius_nonneg k q i)
    exact hterm.trans
      (Finset.le_sup' (f := fun v ↦ dist (sol.assign v) v / outlierNeighborhoodRadius k q v) hi)
  · exact le_rfl

/-- If `dist (sol.assign i) i ≤ c * NR_q(i)` for every served vertex `i ∉ O` and `0 ≤ c`,
then `fairnessRatio k q sol ≤ c`. -/
theorem fairnessRatio_le_of_dist_le {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i, i ∉ sol.outliers → dist (sol.assign i) i ≤ c * outlierNeighborhoodRadius k q i) :
    fairnessRatio k q sol ≤ c := by
  by_cases hne : ∃ i : V, i ∉ sol.outliers
  · rw [fairnessRatio_le_iff hne]
    intro i hi
    have hnr := outlierNeighborhoodRadius_nonneg k q i
    rcases eq_or_lt_of_le hnr with hzero | hpos
    · rw [← hzero, div_zero]
      exact hc
    · exact (div_le_iff₀ hpos).2 (hbound i hi)
  · unfold fairnessRatio
    have hemp : ¬ sol.served.Nonempty := by
      rintro ⟨i, hi⟩
      exact hne ⟨i, Solution.mem_served.1 hi⟩
    simp only [hemp, ↓reduceDIte]
    exact hc

/-- An IFkC solution `(S, σ)` (no outliers): selected centers `S ⊆ V` and assignment `σ : V → S`. -/
@[ext]
structure IFkCSolution (V : Type*) where
  /-- Selected center set `S ⊆ V`. -/
  centers : Finset V
  /-- Center assignment `σ : V → V`. -/
  assign : V → V
  /-- Every vertex is assigned to a selected center. -/
  assign_mem : ∀ i, assign i ∈ centers

/-- Feasibility of an IFkC solution: `|S| ≤ k`. -/
def IFkCSolution.IsFeasible {V : Type*} (sol : IFkCSolution V) (k : ℕ) : Prop :=
  sol.centers.card ≤ k

/-- Embedding an IFkC solution `(S, σ)` into IFkCO with `O = ∅`. -/
def IFkCSolution.toIFkCO {V : Type*} (sol : IFkCSolution V) : Solution V where
  centers := sol.centers
  outliers := ∅
  assign := sol.assign
  assign_mem := fun i _ => sol.assign_mem i

/-- The fairness ratio `α(S, σ) = max_{i ∈ V} d(σ(i), i) / NR(i)` of an IFkC solution. -/
noncomputable def ifkcFairnessRatio {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (sol : IFkCSolution V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (sol.assign i) i / neighborhoodRadius k i

/-- Setting `q = 0` reduces IFkCO fairness ratio to IFkC fairness ratio (`main.tex:228`). -/
theorem ifkcFairnessRatio_eq_fairnessRatio_zero {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k : ℕ) (sol : IFkCSolution V) :
    ifkcFairnessRatio k sol = fairnessRatio k 0 sol.toIFkCO := by
  have hserv : sol.toIFkCO.served = Finset.univ := by
    ext i
    simp only [Solution.mem_served, IFkCSolution.toIFkCO, Finset.notMem_empty, not_false_eq_true,
      Finset.mem_univ]
  unfold ifkcFairnessRatio fairnessRatio
  simp only [hserv, Finset.univ_nonempty, ↓reduceDIte]
  simp only [IFkCSolution.toIFkCO, neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]

/-- The optimal outlier-related fairness ratio `OPT` over all feasible IFkCO solutions on `V`. -/
noncomputable def optFairnessRatio (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ sol : Solution V, sol.IsFeasible k q ∧ fairnessRatio k q sol = r}

/-- A solution `(S*, O*, σ*)` is optimal for budgets `(k, q)` if it is feasible and minimizes
`fairnessRatio k q` among all feasible solutions. -/
def IsOptimal {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (sol : Solution V) : Prop :=
  sol.IsFeasible k q ∧ ∀ sol' : Solution V, sol'.IsFeasible k q →
    fairnessRatio k q sol ≤ fairnessRatio k q sol'

/-- Characterization of `IsOptimal` without `@[simp]`. -/
theorem isOptimal_iff {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} :
    IsOptimal k q sol ↔
      sol.IsFeasible k q ∧ ∀ sol' : Solution V, sol'.IsFeasible k q →
        fairnessRatio k q sol ≤ fairnessRatio k q sol' :=
  Iff.rfl

/-- An optimal solution is feasible. -/
theorem IsOptimal.isFeasible {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hopt : IsOptimal k q sol) : sol.IsFeasible k q :=
  hopt.1

/-- An optimal solution has fairness ratio at most that of any feasible solution. -/
theorem IsOptimal.le {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol sol' : Solution V} (hopt : IsOptimal k q sol) (hfeas : sol'.IsFeasible k q) :
    fairnessRatio k q sol ≤ fairnessRatio k q sol' :=
  hopt.2 sol' hfeas

private theorem achievable_fairnessRatios_finite (V : Type*) [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] (k q : ℕ) :
    ({r : ℝ | ∃ sol : Solution V, sol.IsFeasible k q ∧ fairnessRatio k q sol = r}).Finite := by
  classical
  let possible : Finset ℝ :=
    insert 0 ((Finset.univ ×ˢ Finset.univ : Finset (V × V)).image fun p ↦
      dist p.1 p.2 / outlierNeighborhoodRadius k q p.2)
  refine possible.finite_toSet.subset ?_
  rintro r ⟨sol, -, rfl⟩
  unfold fairnessRatio
  split_ifs with hne
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne
      (fun v ↦ dist (sol.assign v) v / outlierNeighborhoodRadius k q v)
    rw [heq]
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(sol.assign i, i), Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_coe.2 (Finset.mem_insert_self 0 _)

private theorem achievable_fairnessRatios_nonempty (V : Type*) [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ({r : ℝ | ∃ sol : Solution V, sol.IsFeasible k q ∧ fairnessRatio k q sol = r}).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let sol : Solution V :=
    { centers := {v₀}
      outliers := ∅
      assign := fun _ ↦ v₀
      assign_mem := fun _ _ => Finset.mem_singleton_self v₀ }
  refine ⟨fairnessRatio k q sol, sol, ?_, rfl⟩
  exact ⟨by simpa only [sol, Finset.card_singleton] using Nat.succ_le_of_lt hk,
    by simp only [sol, Finset.card_empty, Nat.zero_le]⟩

/-- For any `0 < k`, an optimal feasible solution `(S*, O*, σ*)` exists. -/
theorem exists_isOptimal (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ∃ sol : Solution V, IsOptimal k q sol := by
  classical
  have hfin := achievable_fairnessRatios_finite V k q
  have hne := achievable_fairnessRatios_nonempty V hk q
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hfin.mem_toFinset.2 hr⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image hfin.toFinset id hne'
  obtain ⟨sol, hfeas, rfl⟩ := hfin.mem_toFinset.1 hr
  refine ⟨sol, hfeas, fun sol' hfeas' => ?_⟩
  exact hmin (fairnessRatio k q sol') (hfin.mem_toFinset.2 ⟨sol', hfeas', rfl⟩)

/-- `OPT` is bounded above by the fairness ratio of any feasible solution. -/
theorem optFairnessRatio_le {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hfeas : sol.IsFeasible k q) :
    optFairnessRatio V k q ≤ fairnessRatio k q sol :=
  csInf_le (achievable_fairnessRatios_finite V k q).bddBelow ⟨sol, hfeas, rfl⟩

/-- Any lower bound valid for every feasible solution is a lower bound on `OPT`. -/
theorem le_optFairnessRatio (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} (hk : 0 < k) {r : ℝ}
    (h : ∀ sol : Solution V, sol.IsFeasible k q → r ≤ fairnessRatio k q sol) :
    r ≤ optFairnessRatio V k q := by
  refine le_csInf (achievable_fairnessRatios_nonempty V hk q) ?_
  rintro x ⟨sol, hfeas, rfl⟩
  exact h sol hfeas

/-- Every optimal solution achieves `optFairnessRatio V k q`. -/
theorem IsOptimal.fairnessRatio_eq_opt {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hopt : IsOptimal k q sol) :
    fairnessRatio k q sol = optFairnessRatio V k q := by
  refine le_antisymm ?_ (optFairnessRatio_le hopt.1)
  refine le_csInf ⟨fairnessRatio k q sol, sol, hopt.1, rfl⟩ ?_
  rintro x ⟨sol', hfeas', rfl⟩
  exact hopt.2 sol' hfeas'

end Solutions

end Papers.arxiv_2201_04849
