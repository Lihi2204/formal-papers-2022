module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.NetworkModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# User Equilibria and Efficiency of Market-Clearing Tolls

This module formalizes atomic and non-atomic user routing equilibria, unconditional existence of
atomic equilibria for arbitrary edge tolls, market-clearing tolls, and the efficiency theorem
establishing that market-clearing equilibrium flows solve the system-optimum binary integer program
from Sections 3.1–3.2 of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning for
Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.IsEquilibrium`,
  `Papers.arxiv_2203_17150.IsNonAtomicEquilibrium`,
  `Papers.arxiv_2203_17150.IsEquilibrium.to_isNonAtomicEquilibrium`,
  `Papers.arxiv_2203_17150.IsNonAtomicEquilibrium.cost_eq_minUserCost`,
  `Papers.arxiv_2203_17150.exists_isEquilibrium`: atomic and non-atomic user routing equilibria
  and existence for arbitrary edge tolls.
* `Papers.arxiv_2203_17150.IsMarketClearing`,
  `Papers.arxiv_2203_17150.sum_minUserCost_le`,
  `Papers.arxiv_2203_17150.assignmentCost_le_capacity_of_isLPFeasible`,
  `Papers.arxiv_2203_17150.systemCost_le_of_isMarketClearing`,
  `Papers.arxiv_2203_17150.isIPOptimal_of_isMarketClearing`: market-clearing tolls and their
  system-optimum efficiency guarantee.

## Source correspondence

Formalizes Sections 3.1–3.2 of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Section 3.1 (, Definition 1 ): `IsEquilibrium`,
  `IsNonAtomicEquilibrium`, `IsEquilibrium.to_isNonAtomicEquilibrium`,
  `IsNonAtomicEquilibrium.cost_eq_minUserCost`, `exists_isEquilibrium`.
* Section 3.2 (, Theorem 1 ): `IsMarketClearing`,
  `sum_minUserCost_le`, `assignmentCost_le_capacity_of_isLPFeasible`,
  `systemCost_le_of_isMarketClearing`, `isIPOptimal_of_isMarketClearing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### User equilibria and efficiency of market-clearing tolls -/

section Equilibria

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]

/-- Atomic user equilibrium under edge tolls `τ`: a binary unit-sum flow `(f, f₀)` in which every
selected path (`f u P = 1`) and every selected outside option (`f₀ u = 1`) achieves the minimum
user cost `minUserCost l τ (v u) (lam u) (od u)`. -/
@[expose]
def IsEquilibrium (l : TauCeti.Assignment Q ℝ) {U : Type*} (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsBinaryFlow od f f₀ ∧
    IsUnitSumFlow od f f₀ ∧
    (∀ u P, f u P = 1 → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
    (∀ u, f₀ u = 1 → lam u ≤ minUserCost l τ (v u) (lam u) (od u))

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def (l : TauCeti.Assignment Q ℝ) {U : Type*} (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsEquilibrium l od v lam τ f f₀ =
      (IsBinaryFlow od f f₀ ∧ IsUnitSumFlow od f f₀ ∧
        (∀ u P, f u P = 1 → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
        (∀ u, f₀ u = 1 → lam u ≤ minUserCost l τ (v u) (lam u) (od u))) := rfl

/-- Characterization of `IsEquilibrium`. -/
@[grind =]
theorem isEquilibrium_iff {l : TauCeti.Assignment Q ℝ} {U : Type*} {od : U → V × V}
    {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsEquilibrium l od v lam τ f f₀ ↔
      IsBinaryFlow od f f₀ ∧ IsUnitSumFlow od f f₀ ∧
        (∀ u P, f u P = 1 → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
        (∀ u, f₀ u = 1 → lam u ≤ minUserCost l τ (v u) (lam u) (od u)) := Iff.rfl

section EquilibriumProj
variable {l : TauCeti.Assignment Q ℝ} {U : Type*} {od : U → V × V}
  {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ}
  {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Every atomic equilibrium flow is binary-valued. -/
theorem IsEquilibrium.to_isBinaryFlow (h : IsEquilibrium l od v lam τ f f₀) :
    IsBinaryFlow od f f₀ := h.1

/-- Every atomic equilibrium flow satisfies unit-demand conservation. -/
theorem IsEquilibrium.to_isUnitSumFlow (h : IsEquilibrium l od v lam τ f f₀) :
    IsUnitSumFlow od f f₀ := h.2.1

/-- Any path selected at atomic equilibrium achieves cost at most `minUserCost`. -/
theorem IsEquilibrium.pathCost_le (h : IsEquilibrium l od v lam τ f f₀) {u : U}
    {P : TauCeti.SimplePath Q (od u).1 (od u).2} (hP : f u P = 1) :
    pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u) := h.2.2.1 u P hP

/-- Any outside option selected at atomic equilibrium achieves cost at most `minUserCost`. -/
theorem IsEquilibrium.outside_le (h : IsEquilibrium l od v lam τ f f₀) {u : U} (hu : f₀ u = 1) :
    lam u ≤ minUserCost l τ (v u) (lam u) (od u) := h.2.2.2 u hu
end EquilibriumProj

/-- Non-atomic user equilibrium under edge tolls `τ`: a nonnegative unit-sum flow `(f, f₀)` in
which every positively used path (`0 < f u P`) and positively used outside option (`0 < f₀ u`)
attains `minUserCost l τ (v u) (lam u) (od u)`. -/
@[expose]
def IsNonAtomicEquilibrium (l : TauCeti.Assignment Q ℝ) {U : Type*} (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsUnitSumFlow od f f₀ ∧
    (∀ u P, 0 ≤ f u P) ∧
    (∀ u, 0 ≤ f₀ u) ∧
    (∀ u P, 0 < f u P → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
    (∀ u, 0 < f₀ u → lam u ≤ minUserCost l τ (v u) (lam u) (od u))

/-- Definitional unfolding of `IsNonAtomicEquilibrium`. -/
theorem isNonAtomicEquilibrium_def (l : TauCeti.Assignment Q ℝ) {U : Type*} (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsNonAtomicEquilibrium l od v lam τ f f₀ =
      (IsUnitSumFlow od f f₀ ∧ (∀ u P, 0 ≤ f u P) ∧ (∀ u, 0 ≤ f₀ u) ∧
        (∀ u P, 0 < f u P → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
        (∀ u, 0 < f₀ u → lam u ≤ minUserCost l τ (v u) (lam u) (od u))) := rfl

/-- Characterization of `IsNonAtomicEquilibrium`. -/
@[grind =]
theorem isNonAtomicEquilibrium_iff {l : TauCeti.Assignment Q ℝ} {U : Type*} {od : U → V × V}
    {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsNonAtomicEquilibrium l od v lam τ f f₀ ↔
      IsUnitSumFlow od f f₀ ∧ (∀ u P, 0 ≤ f u P) ∧ (∀ u, 0 ≤ f₀ u) ∧
        (∀ u P, 0 < f u P → pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u)) ∧
        (∀ u, 0 < f₀ u → lam u ≤ minUserCost l τ (v u) (lam u) (od u)) := Iff.rfl

section NonAtomicEquilibriumProj
variable {l : TauCeti.Assignment Q ℝ} {U : Type*} {od : U → V × V}
  {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ}
  {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Unit-demand conservation projection from `IsNonAtomicEquilibrium`. -/
theorem IsNonAtomicEquilibrium.unitSum (h : IsNonAtomicEquilibrium l od v lam τ f f₀) :
    IsUnitSumFlow od f f₀ := h.1

/-- Path-flow nonnegativity projection from `IsNonAtomicEquilibrium`. -/
theorem IsNonAtomicEquilibrium.nonneg (h : IsNonAtomicEquilibrium l od v lam τ f f₀) :
    ∀ u P, 0 ≤ f u P := h.2.1

/-- Outside-option nonnegativity projection from `IsNonAtomicEquilibrium`. -/
theorem IsNonAtomicEquilibrium.outside_nonneg (h : IsNonAtomicEquilibrium l od v lam τ f f₀) :
    ∀ u, 0 ≤ f₀ u := h.2.2.1

/-- Positively weighted paths in a non-atomic equilibrium attain `minUserCost`. -/
theorem IsNonAtomicEquilibrium.pathCost_le (h : IsNonAtomicEquilibrium l od v lam τ f f₀)
    {u : U} {P : TauCeti.SimplePath Q (od u).1 (od u).2} (hP : 0 < f u P) :
    pathCost l τ (v u) P ≤ minUserCost l τ (v u) (lam u) (od u) := h.2.2.2.1 u P hP

/-- A positively weighted outside option in a non-atomic equilibrium attains `minUserCost`. -/
theorem IsNonAtomicEquilibrium.outside_le (h : IsNonAtomicEquilibrium l od v lam τ f f₀)
    {u : U} (hu : 0 < f₀ u) :
    lam u ≤ minUserCost l τ (v u) (lam u) (od u) := h.2.2.2.2 u hu
end NonAtomicEquilibriumProj

/-- Every atomic user equilibrium is in particular a non-atomic user equilibrium. -/
theorem IsEquilibrium.to_isNonAtomicEquilibrium {l : TauCeti.Assignment Q ℝ}
    {U : Type*} {od : U → V × V} {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (heq : IsEquilibrium l od v lam τ f f₀) :
    IsNonAtomicEquilibrium l od v lam τ f f₀ := by
  refine ⟨heq.to_isUnitSumFlow, heq.to_isBinaryFlow.nonneg,
    heq.to_isBinaryFlow.outside_nonneg, ?_, ?_⟩
  · intro u P hpos
    have h1 : f u P = 1 := (heq.to_isBinaryFlow.1 u P).resolve_left hpos.ne'
    exact heq.pathCost_le h1
  · intro u hpos
    have h1 : f₀ u = 1 := (heq.to_isBinaryFlow.2 u).resolve_left hpos.ne'
    exact heq.outside_le h1

/-- In any non-atomic equilibrium `(f, f₀)` under tolls `τ`, the system cost plus total toll
payments equals the sum of minimum user costs across all users. -/
theorem IsNonAtomicEquilibrium.cost_eq_minUserCost
    {l : TauCeti.Assignment Q ℝ} {U : Type*} [Fintype U] {od : U → V × V}
    {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (heq : IsNonAtomicEquilibrium l od v lam τ f f₀) :
    systemCost l v lam f f₀ + TauCeti.assignmentCost τ (edgeFlow f) =
      ∑ u : U, minUserCost l τ (v u) (lam u) (od u) := by
  rw [systemCost_add_toll_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hpaths :
      ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, pathCost l τ (v u) P * f u P =
      ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        minUserCost l τ (v u) (lam u) (od u) * f u P := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rcases lt_or_eq_of_le (heq.nonneg u P) with hpos | h0
    · have heqP : pathCost l τ (v u) P = minUserCost l τ (v u) (lam u) (od u) :=
        le_antisymm (heq.pathCost_le hpos) (minUserCost_le_path l τ (v u) (lam u) (od u) P)
      rw [heqP]
    · rw [← h0, mul_zero, mul_zero]
  have hout : lam u * f₀ u = minUserCost l τ (v u) (lam u) (od u) * f₀ u := by
    rcases lt_or_eq_of_le (heq.outside_nonneg u) with hpos | h0
    · have heq0 : lam u = minUserCost l τ (v u) (lam u) (od u) :=
        le_antisymm (heq.outside_le hpos) (minUserCost_le_outside l τ (v u) (lam u) (od u))
      conv_lhs => rw [heq0]
    · rw [← h0, mul_zero, mul_zero]
  rw [hpaths, hout, ← Finset.mul_sum, ← mul_add, heq.unitSum u, mul_one]

/-- Every toll vector `τ` admits an atomic user equilibrium `(f, f₀)`. -/
theorem exists_isEquilibrium (l : TauCeti.Assignment Q ℝ) {U : Type*} (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ) :
    ∃ (f : PathFlow V Q U od) (f₀ : U → ℝ), IsEquilibrium l od v lam τ f f₀ := by
  classical
  let hasOptPath : U → Prop := fun u ↦
    ∃ P : TauCeti.SimplePath Q (od u).1 (od u).2,
      pathCost l τ (v u) P = minUserCost l τ (v u) (lam u) (od u)
  let f : PathFlow V Q U od := fun u P ↦
    if h : hasOptPath u then if P = Classical.choose h then 1 else 0 else 0
  let f₀ : U → ℝ := fun u ↦ if hasOptPath u then 0 else 1
  refine ⟨f, f₀, ⟨⟨fun u P ↦ ?_, fun u ↦ ?_⟩, fun u ↦ ?_, fun u P hP ↦ ?_, fun u hu ↦ ?_⟩⟩
  · by_cases h : hasOptPath u
    · by_cases hP : P = Classical.choose h <;> simp [f, h, hP]
    · simp [f, h]
  · by_cases h : hasOptPath u <;> simp [f₀, h]
  · by_cases h : hasOptPath u
    · simp [f, f₀, h, TauCeti.mem_simplePathFinset (Classical.choose h)]
    · simp [f, f₀, h]
  · by_cases h : hasOptPath u
    · simp only [f, h, ↓reduceDIte] at hP
      split_ifs at hP with hPeq
      · rw [hPeq]
        exact (Classical.choose_spec h).le
      · norm_num at hP
    · simp [f, h] at hP
  · by_cases h : hasOptPath u
    · simp [f₀, h] at hu
    · exact ((exists_eq_minUserCost l τ (v u) (lam u) (od u)).resolve_left h).le

/-- Market-clearing tolls and equilibrium flows on a road network `N`: `(f, f₀)` is an atomic
equilibrium under latencies `N.latency` and tolls `τ`, tolls are nonnegative on every edge,
aggregate edge flows respect `N.capacity`, and every under-capacity edge carries zero toll. -/
@[expose]
def IsMarketClearing {U : Type*} [Fintype U] (N : RoadNetwork V Q) (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsEquilibrium N.latency od v lam τ f f₀ ∧
    (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
    (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) ∧
    (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0)

/-- Definitional unfolding of `IsMarketClearing`. -/
theorem isMarketClearing_def {U : Type*} [Fintype U] (N : RoadNetwork V Q) (od : U → V × V)
    (v lam : U → ℝ) (τ : TauCeti.Assignment Q ℝ) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsMarketClearing N od v lam τ f f₀ =
      (IsEquilibrium N.latency od v lam τ f f₀ ∧ (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0)) := rfl

/-- Characterization of `IsMarketClearing`. -/
@[grind =]
theorem isMarketClearing_iff {U : Type*} [Fintype U] {N : RoadNetwork V Q} {od : U → V × V}
    {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsMarketClearing N od v lam τ f f₀ ↔
      IsEquilibrium N.latency od v lam τ f f₀ ∧ (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0) := Iff.rfl

section MarketClearingProj
variable {U : Type*} [Fintype U] {N : RoadNetwork V Q} {od : U → V × V}
  {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ}
  {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Atomic equilibrium projection from `IsMarketClearing`. -/
theorem IsMarketClearing.to_isEquilibrium (hmc : IsMarketClearing N od v lam τ f f₀) :
    IsEquilibrium N.latency od v lam τ f f₀ := hmc.1

/-- Edge-toll nonnegativity projection from `IsMarketClearing`. -/
theorem IsMarketClearing.toll_nonneg (hmc : IsMarketClearing N od v lam τ f f₀) :
    ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e := hmc.2.1

/-- Edge-capacity feasibility projection from `IsMarketClearing`. -/
theorem IsMarketClearing.capacity_le (hmc : IsMarketClearing N od v lam τ f f₀) :
    ∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e := hmc.2.2.1

/-- Complementary-slackness zero-toll condition on strictly under-capacity edges. -/
theorem IsMarketClearing.toll_eq_zero_of_lt (hmc : IsMarketClearing N od v lam τ f f₀)
    {a b : V} (e : Q a b) (hlt : edgeFlow f e < N.capacity e) : τ e = 0 := hmc.2.2.2 e hlt

/-- Every market-clearing equilibrium flow is IP-feasible. -/
theorem IsMarketClearing.to_isIPFeasible (hmc : IsMarketClearing N od v lam τ f f₀) :
    IsIPFeasible N od f f₀ :=
  ⟨⟨hmc.to_isEquilibrium.to_isUnitSumFlow, hmc.to_isEquilibrium.to_isBinaryFlow.nonneg,
    hmc.to_isEquilibrium.to_isBinaryFlow.outside_nonneg, hmc.capacity_le⟩,
    hmc.to_isEquilibrium.to_isBinaryFlow⟩

/-- Complementary-slackness toll identity: under market-clearing tolls `τ` and flow `f`, total
toll payments equal total capacity-weighted tolls `TauCeti.assignmentCost τ N.capacity`. -/
theorem IsMarketClearing.assignmentCost_eq_capacity (hmc : IsMarketClearing N od v lam τ f f₀) :
    TauCeti.assignmentCost τ (edgeFlow f) = TauCeti.assignmentCost τ N.capacity := by
  simp only [TauCeti.assignmentCost_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  rcases lt_or_eq_of_le (hmc.capacity_le e) with hlt | heq
  · rw [hmc.toll_eq_zero_of_lt e hlt, mul_zero, mul_zero]
  · rw [heq]
end MarketClearingProj

/-- Weak-duality lower bound: for any nonnegative unit-sum flow `(f, f₀)` and any toll vector
`τ`, the sum of minimum user costs is at most `systemCost l v lam f f₀` plus total toll
payments. -/
theorem sum_minUserCost_le {U : Type*} [Fintype U]
    (l : TauCeti.Assignment Q ℝ) {od : U → V × V} (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hunit : IsUnitSumFlow od f f₀) (hf : ∀ u P, 0 ≤ f u P) (hf₀ : ∀ u, 0 ≤ f₀ u) :
    ∑ u : U, minUserCost l τ (v u) (lam u) (od u) ≤
      systemCost l v lam f f₀ + TauCeti.assignmentCost τ (edgeFlow f) := by
  rw [systemCost_add_toll_eq]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  calc
    minUserCost l τ (v u) (lam u) (od u)
      = minUserCost l τ (v u) (lam u) (od u) *
          ((∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P) + f₀ u) := by
        rw [hunit u, mul_one]
    _ = (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
          minUserCost l τ (v u) (lam u) (od u) * f u P) +
          minUserCost l τ (v u) (lam u) (od u) * f₀ u := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
          pathCost l τ (v u) P * f u P) + lam u * f₀ u := by
        refine add_le_add (Finset.sum_le_sum fun P _ ↦ ?_) ?_
        · exact mul_le_mul_of_nonneg_right
            (minUserCost_le_path l τ (v u) (lam u) (od u) P) (hf u P)
        · exact mul_le_mul_of_nonneg_right
            (minUserCost_le_outside l τ (v u) (lam u) (od u)) (hf₀ u)

/-- For any LP-feasible flow `(f, f₀)` and nonnegative toll vector `τ`, total toll payments are
bounded above by capacity-weighted tolls `TauCeti.assignmentCost τ N.capacity`. -/
theorem assignmentCost_le_capacity_of_isLPFeasible {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {τ : TauCeti.Assignment Q ℝ}
    (hτ : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e)
    {f : PathFlow V Q U od} {f₀ : U → ℝ} (hfeas : IsLPFeasible N od f f₀) :
    TauCeti.assignmentCost τ (edgeFlow f) ≤ TauCeti.assignmentCost τ N.capacity := by
  simp only [TauCeti.assignmentCost_def, smul_eq_mul]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    Finset.sum_le_sum fun e _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hfeas.capacity_le e) (hτ e)

/-- Efficiency of market-clearing tolls against the LP relaxation: any market-clearing equilibrium
`(f, f₀)` achieves system cost at most that of any LP-feasible flow `(f', f₀')`. -/
theorem systemCost_le_of_isMarketClearing {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hmc : IsMarketClearing N od v lam τ f f₀)
    {f' : PathFlow V Q U od} {f₀' : U → ℝ}
    (hfeas : IsLPFeasible N od f' f₀') :
    systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀' := by
  have h1 : systemCost N.latency v lam f f₀ + TauCeti.assignmentCost τ (edgeFlow f) =
      ∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u) :=
    hmc.to_isEquilibrium.to_isNonAtomicEquilibrium.cost_eq_minUserCost
  have h2 : ∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u) ≤
      systemCost N.latency v lam f' f₀' + TauCeti.assignmentCost τ (edgeFlow f') :=
    sum_minUserCost_le N.latency v lam τ hfeas.unitSum hfeas.nonneg hfeas.outside_nonneg
  have h3 : TauCeti.assignmentCost τ (edgeFlow f') ≤ TauCeti.assignmentCost τ (edgeFlow f) :=
    hmc.assignmentCost_eq_capacity ▸
      assignmentCost_le_capacity_of_isLPFeasible hmc.toll_nonneg hfeas
  linarith

/-- Efficiency of market-clearing tolls: any equilibrium flow `(f, f₀)` induced by market-clearing
tolls `τ` is an optimal solution to the system-optimum integer program. -/
theorem isIPOptimal_of_isMarketClearing {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hmc : IsMarketClearing N od v lam τ f f₀) :
    IsIPOptimal N od v lam f f₀ :=
  ⟨hmc.to_isIPFeasible, fun _ _ hf' ↦ systemCost_le_of_isMarketClearing hmc hf'.to_isLPFeasible⟩

end Equilibria

/-! ### Non-degenerate intended-domain witness for market-clearing tolls -/

section MarketClearingWitness

/-- Directed two-edge parallel network from `false` (origin) to `true` (destination) with a fast
express edge and a higher-capacity local edge. -/
inductive TwoParallelEdge : Bool → Bool → Type
  /-- Fast capacity-`1` express road from `false` to `true`. -/
  | express : TwoParallelEdge false true
  /-- Slower capacity-`2` local road from `false` to `true`. -/
  | localRd : TwoParallelEdge false true
  deriving DecidableEq

/-- Finite enumeration of `TwoParallelEdge a b` for every pair of vertices `(a, b)`. -/
instance instFintypeTwoParallelEdge : ∀ a b : Bool, Fintype (TwoParallelEdge a b)
  | false, true => ⟨{.express, .localRd}, by rintro (_ | _) <;> simp⟩
  | false, false => ⟨∅, fun e ↦ nomatch e⟩
  | true, false => ⟨∅, fun e ↦ nomatch e⟩
  | true, true => ⟨∅, fun e ↦ nomatch e⟩

private def expressPath : TauCeti.SimplePath TwoParallelEdge false true :=
  TauCeti.SimplePath.single .express Bool.false_ne_true

private def localPath : TauCeti.SimplePath TwoParallelEdge false true :=
  TauCeti.SimplePath.single .localRd Bool.false_ne_true

private lemma expressPath_ne_localPath : expressPath ≠ localPath := by
  intro h
  have h1 : expressPath.1 = localPath.1 := congrArg Subtype.val h
  simp [expressPath, localPath] at h1

private lemma twoParallelEdge_simplePath_eq
    (P : TauCeti.SimplePath TwoParallelEdge false true) :
    P = expressPath ∨ P = localPath := by
  rcases P with ⟨w, hw⟩
  cases w with
  | @cons x _ p' e' =>
    cases e' with
    | express =>
      cases p' with
      | nil => exact Or.inl (Subtype.ext rfl)
      | cons _ e'' => nomatch e''
    | localRd =>
      cases p' with
      | nil => exact Or.inr (Subtype.ext rfl)
      | cons _ e'' => nomatch e''

/-- Non-degenerate intended-domain inhabitation of `IsMarketClearing`: on the two-edge parallel
network with capacities `(1, 2)` and latencies `(1, 3)` and two heterogeneous users with values of
time `(2, 1)` and outside-option cost `10`, setting toll `3` on the saturated express edge and toll
`0` on the under-capacity local edge induces an atomic market-clearing equilibrium routing both
users in the network with optimal system cost `5`. -/
theorem exists_twoParallelEdge_isMarketClearing :
    ∃ (N : RoadNetwork Bool TwoParallelEdge)
      (od : Bool → Bool × Bool) (v lam : Bool → ℝ)
      (τ : TauCeti.Assignment TwoParallelEdge ℝ)
      (f : PathFlow Bool TwoParallelEdge Bool od) (f₀ : Bool → ℝ),
      IsMarketClearing N od v lam τ f f₀ ∧
        v false > v true ∧ v true > 0 ∧
        0 < τ TwoParallelEdge.express ∧ τ TwoParallelEdge.localRd = 0 ∧
        edgeFlow f TwoParallelEdge.express = N.capacity TwoParallelEdge.express ∧
        edgeFlow f TwoParallelEdge.localRd < N.capacity TwoParallelEdge.localRd ∧
        systemCost N.latency v lam f f₀ = 5 := by
  classical
  let cap : TauCeti.Assignment TwoParallelEdge ℝ := fun a b e ↦
    match a, b, e with
    | false, true, .express => 1
    | false, true, .localRd => 2
  let lat : TauCeti.Assignment TwoParallelEdge ℝ := fun a b e ↦
    match a, b, e with
    | false, true, .express => 1
    | false, true, .localRd => 3
  let N : RoadNetwork Bool TwoParallelEdge :=
    ⟨cap, lat, by rintro (_ | _) (_ | _) (_ | _) <;> norm_num [cap],
      by rintro (_ | _) (_ | _) (_ | _) <;> norm_num [lat]⟩
  let od : Bool → Bool × Bool := fun _ ↦ (false, true)
  let v : Bool → ℝ := fun u ↦ if u = false then 2 else 1
  let lam : Bool → ℝ := fun _ ↦ 10
  let τ : TauCeti.Assignment TwoParallelEdge ℝ := fun a b e ↦
    match a, b, e with
    | false, true, .express => 3
    | false, true, .localRd => 0
  let f : PathFlow Bool TwoParallelEdge Bool od := fun u P ↦
    if u = false then (if P = expressPath then 1 else 0)
    else (if P = localPath then 1 else 0)
  let f₀ : Bool → ℝ := fun _ ↦ 0
  have hfinset :
      TauCeti.simplePathFinset TwoParallelEdge false true = {expressPath, localPath} := by
    ext P
    simp [twoParallelEdge_simplePath_eq P]
  have hcost_exp : ∀ u, pathCost N.latency τ (v u) expressPath = v u * 1 + 3 := fun u ↦ by
    simp [pathCost_def, expressPath, N, lat, τ]
  have hcost_loc : ∀ u, pathCost N.latency τ (v u) localPath = v u * 3 := fun u ↦ by
    simp [pathCost_def, localPath, N, lat, τ]
  have hedge_exp : edgeFlow f TwoParallelEdge.express = 1 := by
    have hf1 : f true expressPath = 0 := by
      simp only [f, Bool.true_eq_false, ↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ absurd h expressPath_ne_localPath
    rw [edgeFlow_apply_eq_sum_filter, Fintype.sum_bool]
    dsimp only [od]
    rw [hfinset, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_pair expressPath_ne_localPath, Finset.sum_pair expressPath_ne_localPath]
    rw [hf1]
    simp [f, expressPath, localPath]
  have hedge_loc : edgeFlow f TwoParallelEdge.localRd = 1 := by
    rw [edgeFlow_apply_eq_sum_filter, Fintype.sum_bool]
    dsimp only [od]
    rw [hfinset, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_pair expressPath_ne_localPath, Finset.sum_pair expressPath_ne_localPath]
    simp only [f, expressPath_ne_localPath.symm, ↓reduceIte, Bool.true_eq_false]
    simp [expressPath, localPath]
  have heq : IsEquilibrium N.latency od v lam τ f f₀ := by
    refine ⟨⟨fun u P ↦ ?_, fun _ ↦ Or.inl rfl⟩, fun u ↦ ?_, fun u P hP ↦ ?_, fun u hu ↦ ?_⟩
    · cases u <;> dsimp only [f] <;> split_ifs <;> simp
    · cases u <;> dsimp only [od, f, f₀] <;>
        rw [hfinset, Finset.sum_pair expressPath_ne_localPath] <;>
        simp [expressPath_ne_localPath, expressPath_ne_localPath.symm]
    · rw [le_minUserCost_iff]
      cases u
      · simp only [f, ↓reduceIte] at hP
        split_ifs at hP with hPe
        · subst hPe
          refine ⟨fun Q' ↦ ?_, by rw [hcost_exp]; dsimp only [v, lam]; norm_num⟩
          rcases twoParallelEdge_simplePath_eq Q' with rfl | rfl
          · exact le_rfl
          · rw [hcost_exp, hcost_loc]; dsimp only [v]; norm_num
        · norm_num at hP
      · simp only [f, Bool.true_eq_false, ↓reduceIte] at hP
        split_ifs at hP with hPl
        · subst hPl
          refine ⟨fun Q' ↦ ?_, by rw [hcost_loc]; dsimp only [v, lam]; norm_num⟩
          rcases twoParallelEdge_simplePath_eq Q' with rfl | rfl
          · rw [hcost_loc, hcost_exp]; dsimp only [v]; norm_num
          · exact le_rfl
        · norm_num at hP
    · simp [f₀] at hu
  have hmc : IsMarketClearing N od v lam τ f f₀ := by
    refine ⟨heq, ?_, ?_, ?_⟩
    · rintro (_ | _) (_ | _) (_ | _) <;> norm_num [τ]
    · rintro (_ | _) (_ | _) (_ | _)
      · exact hedge_exp.le
      · rw [hedge_loc]; change (1 : ℝ) ≤ 2; norm_num
    · rintro (_ | _) (_ | _) (_ | _) hlt
      · exact absurd hlt (by rw [hedge_exp]; exact lt_irrefl _)
      · rfl
  refine ⟨N, od, v, lam, τ, f, f₀, hmc, by simp [v], by simp [v], by simp [τ], rfl,
    hedge_exp, by rw [hedge_loc]; change (1 : ℝ) < 2; norm_num, ?_⟩
  rw [systemCost_def, Fintype.sum_bool]
  dsimp only [od, f, f₀, v, lam, N, lat]
  rw [hfinset, Finset.sum_pair expressPath_ne_localPath, Finset.sum_pair expressPath_ne_localPath]
  simp only [expressPath_ne_localPath, expressPath_ne_localPath.symm, ↓reduceIte]
  simp [expressPath, localPath]
  norm_num

end MarketClearingWitness

end Papers.arxiv_2203_17150
