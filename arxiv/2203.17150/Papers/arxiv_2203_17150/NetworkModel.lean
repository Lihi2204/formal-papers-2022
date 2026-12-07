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

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Network.MultiCommodity

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Network.MinCostFlow

/-!
# Traffic Routing Network Model and System-Optimum Integer Program

This module formalizes the capacity-constrained directed road-network routing model, linear user
travel costs across simple directed paths and the outside option, multi-commodity path and edge
flows, and the system-optimum binary integer program together with its linear programming
relaxation from Sections 3.1–3.2 of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online
Learning for Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.RoadNetwork`,
  `Papers.arxiv_2203_17150.RoadNetwork.capacity_mk`,
  `Papers.arxiv_2203_17150.RoadNetwork.latency_mk`: directed road network with nonnegative edge
  capacities and travel-time latencies.
* `Papers.arxiv_2203_17150.pathCost`, `Papers.arxiv_2203_17150.minPathCostTop`,
  `Papers.arxiv_2203_17150.minUserCost`: linear path travel cost and minimum achievable user cost
  across simple directed paths and the outside option.
* `Papers.arxiv_2203_17150.PathFlow`, `Papers.arxiv_2203_17150.edgeFlow`,
  `Papers.arxiv_2203_17150.systemCost`,
  `Papers.arxiv_2203_17150.assignmentCost_edgeFlow`,
  `Papers.arxiv_2203_17150.systemCost_add_toll_eq`: multi-commodity simple-path flows, induced
  aggregate edge flows, value-of-time weighted system cost, and path-to-edge toll accounting.
* `Papers.arxiv_2203_17150.IsUnitSumFlow`, `Papers.arxiv_2203_17150.IsLPFeasible`,
  `Papers.arxiv_2203_17150.IsBinaryFlow`, `Papers.arxiv_2203_17150.IsIPFeasible`,
  `Papers.arxiv_2203_17150.IsIPOptimal`, `Papers.arxiv_2203_17150.exists_isIPFeasible`,
  `Papers.arxiv_2203_17150.exists_isIPOptimal`: feasibility and optimality for the
  system-optimum integer program and its LP relaxation, together with unconditional attainment.

## Source correspondence

Formalizes Sections 3.1–3.2 of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Section 3.1: `RoadNetwork`, `pathCost`, `minPathCostTop`,
  `minUserCost`, `PathFlow`, `edgeFlow`, `IsUnitSumFlow`, `IsBinaryFlow`.
* Section 3.2 (System Optimization IP, Problem (1a)–(1d)): `systemCost`, `IsLPFeasible`,
  `IsIPFeasible`, `IsIPOptimal`, `exists_isIPFeasible`, `exists_isIPOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### Road networks -/

section RoadNetwork

/-- A capacity-constrained directed road network on vertex type `V` with directed edge family `Q`,
recording nonnegative capacities and nonnegative travel-time latencies on every directed edge. -/
@[ext]
structure RoadNetwork (V : Type*) (Q : V → V → Type*) where
  /-- Fixed capacity `c_e ≥ 0` on each directed edge `e`. -/
  capacity : TauCeti.Assignment Q ℝ
  /-- Fixed travel time (latency) `l_e ≥ 0` on each directed edge `e`. -/
  latency : TauCeti.Assignment Q ℝ
  /-- Every edge capacity is nonnegative. -/
  capacity_nonneg : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ capacity e
  /-- Every edge latency is nonnegative. -/
  latency_nonneg : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ latency e

namespace RoadNetwork

/-- Projection of `capacity` from `RoadNetwork.mk`. -/
@[simp]
theorem capacity_mk {V : Type*} {Q : V → V → Type*}
    (c l : TauCeti.Assignment Q ℝ)
    (hc : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ c e)
    (hl : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ l e) :
    (RoadNetwork.mk c l hc hl).capacity = c := rfl

/-- Projection of `latency` from `RoadNetwork.mk`. -/
@[simp]
theorem latency_mk {V : Type*} {Q : V → V → Type*}
    (c l : TauCeti.Assignment Q ℝ)
    (hc : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ c e)
    (hl : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ l e) :
    (RoadNetwork.mk c l hc hl).latency = l := rfl

end RoadNetwork

end RoadNetwork

/-! ### Path costs and minimum user costs -/

section PathCost

variable {V : Type*} {Q : V → V → Type*}

/-- Linear travel cost `vᵤ * l_P + τ_P` of a simple directed path `P` for a user with value of
time `vᵤ` under edge latencies `l` and edge tolls `τ`. -/
@[expose] def pathCost (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ)
    {s t : V} (P : TauCeti.SimplePath Q s t) : ℝ :=
  vᵤ * TauCeti.walkCost l P.1 + TauCeti.walkCost τ P.1

/-- Definitional unfolding of `pathCost`. -/
theorem pathCost_def (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ)
    {s t : V} (P : TauCeti.SimplePath Q s t) :
    pathCost l τ vᵤ P = vᵤ * TauCeti.walkCost l P.1 + TauCeti.walkCost τ P.1 := rfl

/-- Path travel cost equals the walk cost of the combined edge cost `vᵤ * l_e + τ_e`. -/
theorem pathCost_eq_walkCost (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ)
    {s t : V} (P : TauCeti.SimplePath Q s t) :
    pathCost l τ vᵤ P = TauCeti.walkCost (fun _ _ e ↦ vᵤ * l e + τ e) P.1 := by
  rw [pathCost_def]
  rcases P with ⟨p, hp⟩
  dsimp only
  clear hp
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_cons, ← ih]
    ring

/-- Under zero edge tolls, `pathCost` reduces to value-of-time weighted travel latency. -/
@[simp, grind =]
theorem pathCost_zero_toll (l : TauCeti.Assignment Q ℝ) (vᵤ : ℝ)
    {s t : V} (P : TauCeti.SimplePath Q s t) :
    pathCost l 0 vᵤ P = vᵤ * TauCeti.walkCost l P.1 := by
  simp [pathCost_def]

/-- Monotonicity of `pathCost` with respect to edgewise toll increases. -/
@[gcongr]
theorem pathCost_mono_toll (l : TauCeti.Assignment Q ℝ) {τ₁ τ₂ : TauCeti.Assignment Q ℝ}
    (hτ : ∀ ⦃a b : V⦄ (e : Q a b), τ₁ e ≤ τ₂ e) (vᵤ : ℝ)
    {s t : V} (P : TauCeti.SimplePath Q s t) :
    pathCost l τ₁ vᵤ P ≤ pathCost l τ₂ vᵤ P := by
  rw [pathCost_def, pathCost_def]
  refine add_le_add_right ?_ _
  rcases P with ⟨p, hp⟩
  dsimp only
  clear hp
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons]
    exact add_le_add ih (hτ e)

/-- Nonnegativity of `pathCost` when latencies, tolls, and value of time are nonnegative. -/
theorem pathCost_nonneg {l τ : TauCeti.Assignment Q ℝ}
    (hl : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ l e)
    (hτ : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e)
    {vᵤ : ℝ} (hv : 0 ≤ vᵤ) {s t : V} (P : TauCeti.SimplePath Q s t) :
    0 ≤ pathCost l τ vᵤ P := by
  rw [pathCost_def]
  exact add_nonneg
    (mul_nonneg hv (TauCeti.walkCost_nonneg fun a _ ↦ hl a.2.2))
    (TauCeti.walkCost_nonneg fun a _ ↦ hτ a.2.2)

end PathCost

section MinUserCost

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]

/-- Minimum travel cost over all simple directed paths from `s` to `t` in `WithTop ℝ`, taking
value `⊤` when no simple path connects `s` to `t`. -/
@[expose]
noncomputable def minPathCostTop (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ) (s t : V) : WithTop ℝ :=
  Finset.inf (TauCeti.simplePathFinset Q s t) (fun P ↦ (pathCost l τ vᵤ P : WithTop ℝ))

/-- Definitional unfolding of `minPathCostTop`. -/
theorem minPathCostTop_def (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ) (s t : V) :
    minPathCostTop l τ vᵤ s t =
      Finset.inf (TauCeti.simplePathFinset Q s t) (fun P ↦ (pathCost l τ vᵤ P : WithTop ℝ)) := rfl

/-- Minimum achievable user cost across all simple paths connecting `od` and the outside option
with cost `lamᵤ`. -/
@[expose]
noncomputable def minUserCost (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) : ℝ :=
  ((minPathCostTop l τ vᵤ od.1 od.2) ⊓ (lamᵤ : WithTop ℝ)).untopD lamᵤ

/-- Definitional unfolding of `minUserCost`. -/
theorem minUserCost_def (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) :
    minUserCost l τ vᵤ lamᵤ od =
      ((minPathCostTop l τ vᵤ od.1 od.2) ⊓ (lamᵤ : WithTop ℝ)).untopD lamᵤ := rfl

/-- Coercing `minUserCost` into `WithTop ℝ` recovers `minPathCostTop ⊓ lamᵤ`. -/
@[simp, norm_cast]
theorem coe_minUserCost (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) :
    (minUserCost l τ vᵤ lamᵤ od : WithTop ℝ) =
      minPathCostTop l τ vᵤ od.1 od.2 ⊓ (lamᵤ : WithTop ℝ) := by
  rw [minUserCost_def]
  cases minPathCostTop l τ vᵤ od.1 od.2 with
  | top => simp
  | coe r =>
    have hcoe : ((r : WithTop ℝ) ⊓ (lamᵤ : WithTop ℝ)) = ((min r lamᵤ : ℝ) : WithTop ℝ) := rfl
    rw [hcoe]
    rfl

/-- Minimum user cost never exceeds the outside-option cost `lamᵤ`. -/
theorem minUserCost_le_outside (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) :
    minUserCost l τ vᵤ lamᵤ od ≤ lamᵤ := by
  rw [← WithTop.coe_le_coe, coe_minUserCost]
  exact inf_le_right

/-- Minimum user cost never exceeds the travel cost of any simple path `P` connecting `od`. -/
theorem minUserCost_le_path (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V)
    (P : TauCeti.SimplePath Q od.1 od.2) :
    minUserCost l τ vᵤ lamᵤ od ≤ pathCost l τ vᵤ P := by
  rw [← WithTop.coe_le_coe, coe_minUserCost, minPathCostTop_def]
  exact inf_le_of_left_le (Finset.inf_le (TauCeti.mem_simplePathFinset P))

/-- Lower-bound characterization of `minUserCost`: `c ≤ minUserCost l τ vᵤ lamᵤ od` holds if and
only if `c` bounds every simple path cost and the outside-option cost `lamᵤ` from below. -/
theorem le_minUserCost_iff (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) (c : ℝ) :
    c ≤ minUserCost l τ vᵤ lamᵤ od ↔
      (∀ P : TauCeti.SimplePath Q od.1 od.2, c ≤ pathCost l τ vᵤ P) ∧ c ≤ lamᵤ := by
  rw [← WithTop.coe_le_coe, coe_minUserCost, le_inf_iff, minPathCostTop_def, Finset.le_inf_iff]
  simp only [TauCeti.mem_simplePathFinset, forall_const, WithTop.coe_le_coe]

/-- Outside-option optimality characterization: `lamᵤ ≤ minUserCost l τ vᵤ lamᵤ od` holds if and
only if `lamᵤ` is at most the travel cost of every simple path connecting `od`. -/
theorem outside_le_minUserCost_iff (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) :
    lamᵤ ≤ minUserCost l τ vᵤ lamᵤ od ↔
      ∀ P : TauCeti.SimplePath Q od.1 od.2, lamᵤ ≤ pathCost l τ vᵤ P := by
  rw [le_minUserCost_iff]
  exact and_iff_left le_rfl

/-- Attainment of `minUserCost`: either some simple path connecting `od` attains `minUserCost`, or
the outside-option cost `lamᵤ` equals `minUserCost`. -/
theorem exists_eq_minUserCost (l τ : TauCeti.Assignment Q ℝ) (vᵤ lamᵤ : ℝ) (od : V × V) :
    (∃ P : TauCeti.SimplePath Q od.1 od.2,
      pathCost l τ vᵤ P = minUserCost l τ vᵤ lamᵤ od) ∨
      lamᵤ = minUserCost l τ vᵤ lamᵤ od := by
  by_cases hne : (TauCeti.simplePathFinset Q od.1 od.2).Nonempty
  · obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf
      (TauCeti.simplePathFinset Q od.1 od.2) hne (fun Q' ↦ (pathCost l τ vᵤ Q' : WithTop ℝ))
    have hmin : minPathCostTop l τ vᵤ od.1 od.2 = (pathCost l τ vᵤ P : WithTop ℝ) := hP
    rcases le_total (pathCost l τ vᵤ P) lamᵤ with hle | hle
    · refine Or.inl ⟨P, le_antisymm ?_ (minUserCost_le_path l τ vᵤ lamᵤ od P)⟩
      rw [← WithTop.coe_le_coe, coe_minUserCost, hmin]
      exact le_inf le_rfl (WithTop.coe_le_coe.mpr hle)
    · refine Or.inr (le_antisymm ?_ (minUserCost_le_outside l τ vᵤ lamᵤ od))
      rw [← WithTop.coe_le_coe, coe_minUserCost, hmin]
      exact le_inf (WithTop.coe_le_coe.mpr hle) le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have htop : minPathCostTop l τ vᵤ od.1 od.2 = ⊤ := by
      rw [minPathCostTop_def, hne, Finset.inf_empty]
    refine Or.inr (le_antisymm ?_ (minUserCost_le_outside l τ vᵤ lamᵤ od))
    rw [← WithTop.coe_le_coe, coe_minUserCost, htop]
    exact le_inf le_top le_rfl

/-- Monotonicity of `minUserCost` with respect to edgewise toll increases. -/
@[gcongr]
theorem minUserCost_mono_toll (l : TauCeti.Assignment Q ℝ) {τ₁ τ₂ : TauCeti.Assignment Q ℝ}
    (hτ : ∀ ⦃a b : V⦄ (e : Q a b), τ₁ e ≤ τ₂ e) (vᵤ lamᵤ : ℝ) (od : V × V) :
    minUserCost l τ₁ vᵤ lamᵤ od ≤ minUserCost l τ₂ vᵤ lamᵤ od := by
  rw [le_minUserCost_iff]
  exact ⟨fun P ↦ (minUserCost_le_path l τ₁ vᵤ lamᵤ od P).trans (pathCost_mono_toll l hτ vᵤ P),
    minUserCost_le_outside l τ₁ vᵤ lamᵤ od⟩

/-- Nonnegativity of `minUserCost` under nonnegative latencies, tolls, value of time, and outside
option cost. -/
theorem minUserCost_nonneg {l τ : TauCeti.Assignment Q ℝ}
    (hl : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ l e)
    (hτ : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e)
    {vᵤ lamᵤ : ℝ} (hv : 0 ≤ vᵤ) (hlam : 0 ≤ lamᵤ) (od : V × V) :
    0 ≤ minUserCost l τ vᵤ lamᵤ od :=
  (le_minUserCost_iff l τ vᵤ lamᵤ od 0).mpr ⟨fun P ↦ pathCost_nonneg hl hτ hv P, hlam⟩

end MinUserCost

/-! ### Path flows, edge flows, system cost, feasibility, and optimality -/

section FlowsAndOptimization

/-- A multi-commodity path flow assigning a real weight `f u P` to each user `u : U` and each
simple directed path `P` connecting user `u`'s origin-destination pair `od u`. -/
abbrev PathFlow (V : Type*) (Q : V → V → Type*) (U : Type*) (od : U → V × V) : Type _ :=
  ∀ u : U, TauCeti.SimplePath Q (od u).1 (od u).2 → ℝ

section EdgeAndSystemCost

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  {U : Type*} [Fintype U]

/-- Aggregate edge flow induced by a multi-commodity simple-path flow `f`, summing path weights
over all users and all simple paths traversing each directed edge. -/
@[expose]
noncomputable def edgeFlow {od : U → V × V} (f : PathFlow V Q U od) : TauCeti.Assignment Q ℝ :=
  TauCeti.totalArcFlow (TauCeti.pathFlowToArc f)

/-- Definitional unfolding of `edgeFlow`. -/
theorem edgeFlow_def {od : U → V × V} (f : PathFlow V Q U od) :
    edgeFlow f = TauCeti.totalArcFlow (TauCeti.pathFlowToArc f) := rfl

/-- Pointwise evaluation of `edgeFlow` on a directed edge `e`. -/
@[simp, grind =]
theorem edgeFlow_apply {od : U → V × V} (f : PathFlow V Q U od) {a b : V} (e : Q a b) :
    edgeFlow f e =
      ∑ u : U, ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        TauCeti.walkAssignment P.1 (f u P) e := by
  simp only [edgeFlow_def, TauCeti.totalArcFlow_apply, TauCeti.pathFlowToArc_apply]

/-- Filtered-sum characterization of `edgeFlow`, summing `f u P` over all users `u` and all simple
paths `P` traversing edge `e`. -/
theorem edgeFlow_apply_eq_sum_filter {od : U → V × V} (f : PathFlow V Q U od)
    {a b : V} (e : Q a b) :
    edgeFlow f e =
      (by classical
        exact ∑ u : U, ∑ P ∈ (TauCeti.simplePathFinset Q (od u).1 (od u).2).filter
          (fun P ↦ ⟨a, b, e⟩ ∈ P.1.arrows), f u P) := by
  classical
  rw [edgeFlow_def, TauCeti.totalArcFlow_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [TauCeti.pathFlowToArc_apply_eq_sum_filter]

/-- Nonnegative path flows induce nonnegative aggregate edge flows. -/
theorem edgeFlow_nonneg {od : U → V × V} {f : PathFlow V Q U od} (hf : ∀ u P, 0 ≤ f u P) :
    ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ edgeFlow f e := by
  intro a b e
  rw [edgeFlow_def]
  exact TauCeti.totalArcFlow_nonneg (TauCeti.pathFlowToArc_nonneg hf) a b e

/-- When each user routes at most one unit of nonnegative path flow, the aggregate flow on any
directed edge is bounded above by the number of users `Fintype.card U`. -/
theorem edgeFlow_le_card {od : U → V × V} {f : PathFlow V Q U od} (hf : ∀ u P, 0 ≤ f u P)
    (hsum : ∀ u, ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P ≤ 1)
    {a b : V} (e : Q a b) :
    edgeFlow f e ≤ Fintype.card U := by
  classical
  rw [edgeFlow_apply_eq_sum_filter]
  calc
    ∑ u : U, ∑ P ∈ (TauCeti.simplePathFinset Q (od u).1 (od u).2).filter
        (fun P ↦ ⟨a, b, e⟩ ∈ P.1.arrows), f u P
      ≤ ∑ u : U, ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P :=
        Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ ↦ hf u P
    _ ≤ ∑ _u : U, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hsum u
    _ = Fintype.card U := by simp

/-- Total system cost `∑ u, (v u * ∑ P, l_P * f u P + lam u * f₀ u)` combining value-of-time
weighted travel latencies and outside-option costs. -/
@[expose]
noncomputable def systemCost (l : TauCeti.Assignment Q ℝ) (v lam : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) (f₀ : U → ℝ) : ℝ :=
  ∑ u : U, (v u * ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
    TauCeti.walkCost l P.1 * f u P + lam u * f₀ u)

/-- Definitional unfolding of `systemCost`. -/
theorem systemCost_def (l : TauCeti.Assignment Q ℝ) (v lam : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    systemCost l v lam f f₀ =
      ∑ u : U, (v u * ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        TauCeti.walkCost l P.1 * f u P + lam u * f₀ u) := rfl

end EdgeAndSystemCost

section AssignmentCostBridge

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  {U : Type*} [Fintype U]

/-- Pairing an edge cost assignment `c` with `edgeFlow f` equals the sum over all users and paths
of `walkCost c P.1 * f u P`. -/
theorem assignmentCost_edgeFlow (c : TauCeti.Assignment Q ℝ) {od : U → V × V}
    (f : PathFlow V Q U od) :
    TauCeti.assignmentCost c (edgeFlow f) =
      ∑ u : U, ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        TauCeti.walkCost c P.1 * f u P := by
  have hsum : TauCeti.assignmentCost c (edgeFlow f) =
      ∑ u : U, TauCeti.assignmentCost c (TauCeti.pathFlowToArc f u) := by
    simp only [edgeFlow_def, TauCeti.assignmentCost_def, TauCeti.totalArcFlow_apply,
      smul_eq_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Q _ _)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset U))]
  rw [hsum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [TauCeti.assignmentCost_pathFlowToArc]
  simp only [smul_eq_mul, mul_comm]

/-- Adding edge toll payments `TauCeti.assignmentCost τ (edgeFlow f)` to `systemCost l v lam f f₀`
equals the total user travel cost evaluated at `pathCost l τ (v u)`. -/
theorem systemCost_add_toll_eq (l τ : TauCeti.Assignment Q ℝ) (v lam : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    systemCost l v lam f f₀ + TauCeti.assignmentCost τ (edgeFlow f) =
      ∑ u : U, (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        pathCost l τ (v u) P * f u P + lam u * f₀ u) := by
  rw [systemCost_def, assignmentCost_edgeFlow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  have hpath :
      (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        v u * (TauCeti.walkCost l P.1 * f u P)) +
      (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        TauCeti.walkCost τ P.1 * f u P) =
      ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        pathCost l τ (v u) P * f u P := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [pathCost_def]
    ring
  linarith

end AssignmentCostBridge

section Feasibility

variable {V : Type*} {Q : V → V → Type*}

/-- Unit-demand allocation constraint: every user's total flow across all simple paths connecting
`od u` plus their outside-option flow `f₀ u` equals `1`. -/
@[expose]
def IsUnitSumFlow [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} (od : U → V × V)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  ∀ u : U, (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P) + f₀ u = 1

/-- Definitional unfolding of `IsUnitSumFlow`. -/
theorem isUnitSumFlow_def [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} (od : U → V × V)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsUnitSumFlow od f f₀ =
      (∀ u : U, (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P) + f₀ u = 1) := rfl

/-- Characterization of `IsUnitSumFlow`. -/
@[simp, grind =]
theorem isUnitSumFlow_iff [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} {od : U → V × V}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsUnitSumFlow od f f₀ ↔
      ∀ u : U, (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P) + f₀ u = 1 := Iff.rfl

/-- Feasibility for the linear programming relaxation of the system-optimum problem: unit-sum user
allocation, nonnegativity of path and outside-option flows, and edge capacity constraints. -/
@[expose]
def IsLPFeasible [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsUnitSumFlow od f f₀ ∧ (∀ u P, 0 ≤ f u P) ∧ (∀ u, 0 ≤ f₀ u) ∧
    (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e)

/-- Definitional unfolding of `IsLPFeasible`. -/
theorem isLPFeasible_def [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsLPFeasible N od f f₀ = (IsUnitSumFlow od f f₀ ∧ (∀ u P, 0 ≤ f u P) ∧
      (∀ u, 0 ≤ f₀ u) ∧ (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e)) := rfl

/-- Characterization of `IsLPFeasible`. -/
@[grind =]
theorem isLPFeasible_iff [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsLPFeasible N od f f₀ ↔ IsUnitSumFlow od f f₀ ∧ (∀ u P, 0 ≤ f u P) ∧
      (∀ u, 0 ≤ f₀ u) ∧ (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) := Iff.rfl

section LPFeasibleProj
variable [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
  {N : RoadNetwork V Q} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Unit-sum projection from `IsLPFeasible`. -/
theorem IsLPFeasible.unitSum (h : IsLPFeasible N od f f₀) : IsUnitSumFlow od f f₀ := h.1

/-- Path-flow nonnegativity projection from `IsLPFeasible`. -/
theorem IsLPFeasible.nonneg (h : IsLPFeasible N od f f₀) : ∀ u P, 0 ≤ f u P := h.2.1

/-- Outside-option nonnegativity projection from `IsLPFeasible`. -/
theorem IsLPFeasible.outside_nonneg (h : IsLPFeasible N od f f₀) : ∀ u, 0 ≤ f₀ u := h.2.2.1

/-- Edge capacity projection from `IsLPFeasible`. -/
theorem IsLPFeasible.capacity_le (h : IsLPFeasible N od f f₀) :
    ∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e := h.2.2.2
end LPFeasibleProj

/-- Binary integrality constraint requiring every path flow and outside-option variable to take
values in `{0, 1}`. -/
@[expose]
def IsBinaryFlow {U : Type*} (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  (∀ u P, f u P = 0 ∨ f u P = 1) ∧ (∀ u, f₀ u = 0 ∨ f₀ u = 1)

/-- Definitional unfolding of `IsBinaryFlow`. -/
theorem isBinaryFlow_def {U : Type*} (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsBinaryFlow od f f₀ =
      ((∀ u P, f u P = 0 ∨ f u P = 1) ∧ (∀ u, f₀ u = 0 ∨ f₀ u = 1)) := rfl

/-- Characterization of `IsBinaryFlow`. -/
@[simp, grind =]
theorem isBinaryFlow_iff {U : Type*} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsBinaryFlow od f f₀ ↔
      (∀ u P, f u P = 0 ∨ f u P = 1) ∧ (∀ u, f₀ u = 0 ∨ f₀ u = 1) := Iff.rfl

/-- Every binary path flow is entrywise nonnegative. -/
theorem IsBinaryFlow.nonneg {U : Type*} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (h : IsBinaryFlow od f f₀) : ∀ u P, 0 ≤ f u P := fun u P ↦ by
  rcases h.1 u P with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every binary outside-option flow is entrywise nonnegative. -/
theorem IsBinaryFlow.outside_nonneg {U : Type*} {od : U → V × V}
    {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (h : IsBinaryFlow od f f₀) : ∀ u, 0 ≤ f₀ u := fun u ↦ by
  rcases h.2 u with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Under a binary unit-sum flow, if user `u` selects the outside option (`f₀ u = 1`), then all
path flows for user `u` vanish. -/
theorem IsBinaryFlow.eq_zero_of_outside_eq_one [Finite V] [∀ a b, Finite (Q a b)]
    {U : Type*} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hbin : IsBinaryFlow od f f₀) (hunit : IsUnitSumFlow od f f₀)
    {u : U} (hu : f₀ u = 1) (P : TauCeti.SimplePath Q (od u).1 (od u).2) :
    f u P = 0 := by
  have hsum : ∑ P' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P' = 0 := by
    have h1 := hunit u
    rw [hu] at h1
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun P' _ ↦ hbin.nonneg u P').mp hsum
    P (TauCeti.mem_simplePathFinset P)

/-- Under a binary unit-sum flow, if user `u` does not select the outside option (`f₀ u = 0`),
then user `u` routes unit flow on a unique simple path `P` and zero flow on all other paths. -/
theorem IsBinaryFlow.existsUnique_of_outside_eq_zero [Finite V] [∀ a b, Finite (Q a b)]
    {U : Type*} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hbin : IsBinaryFlow od f f₀) (hunit : IsUnitSumFlow od f f₀)
    {u : U} (hu : f₀ u = 0) :
    ∃! P : TauCeti.SimplePath Q (od u).1 (od u).2, f u P = 1 ∧ ∀ P' ≠ P, f u P' = 0 := by
  classical
  let S : Finset (TauCeti.SimplePath Q (od u).1 (od u).2) :=
    (TauCeti.simplePathFinset Q (od u).1 (od u).2).filter (fun P ↦ f u P = 1)
  have hsum1 : ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P = 1 := by
    have h1 := hunit u
    rw [hu, add_zero] at h1
    exact h1
  have hcard1 : S.card = 1 := by
    have hcast : (S.card : ℝ) = 1 := by
      rw [← hsum1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rcases hbin.1 u P with h0 | _
      · have hne : f u P ≠ 1 := by linarith
        simp [h0]
      · simp_all
    exact Nat.cast_eq_one.mp hcast
  obtain ⟨P, hS⟩ := Finset.card_eq_one.mp hcard1
  have hP1 : f u P = 1 := by
    have hmem : P ∈ S := hS ▸ Finset.mem_singleton_self P
    exact (Finset.mem_filter.mp hmem).2
  have hne0 : ∀ P', P' ≠ P → f u P' = 0 := by
    intro P' hne
    have hnot : P' ∉ S := by rw [hS]; exact Finset.notMem_singleton.mpr hne
    have hne1 : f u P' ≠ 1 := fun h1 ↦
      hnot (Finset.mem_filter.mpr ⟨TauCeti.mem_simplePathFinset P', h1⟩)
    exact (hbin.1 u P').resolve_right hne1
  exact ⟨P, ⟨hP1, hne0⟩, fun Q' ⟨hQ1, _⟩ ↦ by_contra fun hne ↦ by linarith [hne0 Q' hne]⟩

/-- Dichotomy for binary unit-sum flows: each user `u` either uses the outside option (`f₀ u = 1`
and `f u P = 0` for all `P`) or uses a unique simple path `P` (`f₀ u = 0`, `f u P = 1`, and
`f u P' = 0` for all `P' ≠ P`). -/
theorem IsBinaryFlow.eq_outside_or_existsUnique_path [Finite V] [∀ a b, Finite (Q a b)]
    {U : Type*} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (hbin : IsBinaryFlow od f f₀) (hunit : IsUnitSumFlow od f f₀) (u : U) :
    (f₀ u = 1 ∧ ∀ P, f u P = 0) ∨
      (f₀ u = 0 ∧ ∃! P, f u P = 1 ∧ ∀ P' ≠ P, f u P' = 0) := by
  rcases hbin.2 u with h0 | h1
  · exact Or.inr ⟨h0, hbin.existsUnique_of_outside_eq_zero hunit h0⟩
  · exact Or.inl ⟨h1, hbin.eq_zero_of_outside_eq_one hunit h1⟩

/-- Feasibility for the system-optimum integer program: LP feasibility together with binary
integrality of all path and outside-option flows. -/
@[expose]
def IsIPFeasible [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsLPFeasible N od f f₀ ∧ IsBinaryFlow od f f₀

/-- Definitional unfolding of `IsIPFeasible`. -/
theorem isIPFeasible_def [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsIPFeasible N od f f₀ = (IsLPFeasible N od f f₀ ∧ IsBinaryFlow od f f₀) := rfl

/-- Characterization of `IsIPFeasible`. -/
@[grind =]
theorem isIPFeasible_iff [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsIPFeasible N od f f₀ ↔ IsLPFeasible N od f f₀ ∧ IsBinaryFlow od f f₀ := Iff.rfl

section IPFeasibleProj
variable [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
  {N : RoadNetwork V Q} {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Every IP-feasible flow is LP-feasible. -/
theorem IsIPFeasible.to_isLPFeasible (h : IsIPFeasible N od f f₀) : IsLPFeasible N od f f₀ := h.1

/-- Every IP-feasible flow is binary-valued. -/
theorem IsIPFeasible.to_isBinaryFlow (h : IsIPFeasible N od f f₀) : IsBinaryFlow od f f₀ := h.2
end IPFeasibleProj

/-- Optimality for the system-optimum integer program: `(f, f₀)` is IP-feasible and minimizes
`systemCost N.latency v lam` among all IP-feasible flows. -/
@[expose]
def IsIPOptimal [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsIPFeasible N od f f₀ ∧
    ∀ f' f₀', IsIPFeasible N od f' f₀' →
      systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀'

/-- Definitional unfolding of `IsIPOptimal`. -/
theorem isIPOptimal_def [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsIPOptimal N od v lam f f₀ =
      (IsIPFeasible N od f f₀ ∧
        ∀ f' f₀', IsIPFeasible N od f' f₀' →
          systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀') := rfl

/-- Characterization of `IsIPOptimal`. -/
@[grind =]
theorem isIPOptimal_iff [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsIPOptimal N od v lam f f₀ ↔
      IsIPFeasible N od f f₀ ∧
        ∀ f' f₀', IsIPFeasible N od f' f₀' →
          systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀' := Iff.rfl

section IPOptimalProj
variable [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
  {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
  {f : PathFlow V Q U od} {f₀ : U → ℝ}

/-- Every IP-optimal flow is IP-feasible. -/
theorem IsIPOptimal.to_isIPFeasible (h : IsIPOptimal N od v lam f f₀) :
    IsIPFeasible N od f f₀ := h.1

/-- Every IP-optimal flow achieves system cost at most that of any IP-feasible flow. -/
theorem IsIPOptimal.systemCost_le (h : IsIPOptimal N od v lam f f₀)
    {f' : PathFlow V Q U od} {f₀' : U → ℝ} (hf' : IsIPFeasible N od f' f₀') :
    systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀' := h.2 f' f₀' hf'
end IPOptimalProj

/-- Existence of an IP-feasible flow via the all-outside-option witness (`f = 0`, `f₀ = 1`). -/
theorem exists_isIPFeasible [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) :
    ∃ (f : PathFlow V Q U od) (f₀ : U → ℝ), IsIPFeasible N od f f₀ := by
  refine ⟨fun _ _ ↦ 0, fun _ ↦ 1, ⟨⟨fun u ↦ ?_, fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one,
    fun a b e ↦ ?_⟩, ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ Or.inr rfl⟩⟩⟩
  · simp
  · simpa [edgeFlow_apply] using N.capacity_nonneg e

/-- Existence of an optimal solution to the system-optimum integer program for any road network,
user O-D assignment, values of time, and outside-option costs. -/
theorem exists_isIPOptimal [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ) :
    ∃ (f : PathFlow V Q U od) (f₀ : U → ℝ), IsIPOptimal N od v lam f f₀ := by
  classical
  let S : Set (PathFlow V Q U od × (U → ℝ)) := {p | IsIPFeasible N od p.1 p.2}
  have hSne : S.Nonempty := by
    obtain ⟨f, f₀, hfeas⟩ := exists_isIPFeasible N od
    exact ⟨(f, f₀), hfeas⟩
  let decode :
      (∀ u : U, TauCeti.SimplePath Q (od u).1 (od u).2 → Bool) × (U → Bool) →
        PathFlow V Q U od × (U → ℝ) :=
    fun b ↦ (fun u P ↦ if b.1 u P then 1 else 0, fun u ↦ if b.2 u then 1 else 0)
  have hSsub : S ⊆ Set.range decode := by
    intro p hfeas
    rcases p with ⟨f, f₀⟩
    change IsIPFeasible N od f f₀ at hfeas
    refine ⟨(fun u P ↦ decide (f u P = 1), fun u ↦ decide (f₀ u = 1)), ?_⟩
    ext u P
    · rcases hfeas.to_isBinaryFlow.1 u P with h0 | h1
      · simp [decode, h0]
      · simp [decode, h1]
    · rcases hfeas.to_isBinaryFlow.2 u with h0 | h1
      · simp [decode, h0]
      · simp [decode, h1]
  have hSfin : S.Finite := (Set.finite_range decode).subset hSsub
  obtain ⟨⟨f, f₀⟩, hmem, hmin⟩ :=
    Set.exists_min_image S (fun p ↦ systemCost N.latency v lam p.1 p.2) hSfin hSne
  exact ⟨f, f₀, hmem, fun f' f₀' hf' ↦ hmin (f', f₀') hf'⟩

end Feasibility

end FlowsAndOptimization

end Papers.arxiv_2203_17150
