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

public import Papers.arxiv_2203_17150.Duality

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No-Outside-Option Routing and the VCG Clarke Pivot Mechanism

This module formalizes the no-outside-option traffic routing setting, the Vickrey-Clarke-Groves
(VCG) Clarke pivot payment rule, dominant-strategy incentive compatibility (truthful preference
elicitation), and the path-latency externality characterization of VCG payments in general road
networks from Appendix B of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning
for Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.IsNoOutsideFeasible`,
  `Papers.arxiv_2203_17150.noOutsideCost`,
  `Papers.arxiv_2203_17150.IsNoOutsideOptimal`,
  `Papers.arxiv_2203_17150.exists_isNoOutsideOptimal`: capacity-constrained binary routing
  without an outside option and attainment of system-optimal assignments.
* `Papers.arxiv_2203_17150.IsNoOutsideEquilibrium`,
  `Papers.arxiv_2203_17150.IsNoOutsideMarketClearing`,
  `Papers.arxiv_2203_17150.isNoOutsideOptimal_of_isNoOutsideMarketClearing`: user equilibria and
  efficiency of market-clearing tolls without an outside option.
* `Papers.arxiv_2203_17150.selectedPath`, `Papers.arxiv_2203_17150.odWithout`,
  `Papers.arxiv_2203_17150.vWithout`, `Papers.arxiv_2203_17150.noOutsideOptVal`,
  `Papers.arxiv_2203_17150.vcgPayment`: unique routed path extraction, user-removal subproblems,
  and the Clarke pivot VCG payment formula.
* `Papers.arxiv_2203_17150.vcgPayment_nonneg`,
  `Papers.arxiv_2203_17150.vcg_dominant_strategy_truthful`: individual externality nonnegativity
  and dominant-strategy truthfulness of the VCG mechanism.
* `Papers.arxiv_2203_17150.vcgPayment_eq_sum_latency_diff`,
  `Papers.arxiv_2203_17150.exists_counterexample_printed_vcgPayment_sign`: sharp repaired
  externality-sum formula for VCG payments and compiling counterexample to the sign-flipped
  expression printed in Appendix B.2.

## Source correspondence

Formalizes Appendix B and Appendix B.2 (, Lemma 5
) of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`).

## Formalization Notes

In Lemma 5 (, `Arxiv_March_2022.tex` line 1018 and line 1029), expanding the
Clarke pivot payment formula `p_u = -[U*(v_{-u}) - (U*(v) - v_u l_{P*_u(v)})]` (line 1024) drops the
outer minus sign and prints `∑_{ū ≠ u} v_ū (l_{P*_ū(v_{-u})} - l_{P*_ū(v)})` instead of
`∑_{ū ≠ u} v_ū (l_{P*_ū(v)} - l_{P*_ū(v_{-u})})` (which is the nonnegative sign used in Theorem 4
line 990 and in the Figure 7 calculation at lines 1053–1054). Both the compiling counterexample
`exists_counterexample_printed_vcgPayment_sign` and the repaired identity
`vcgPayment_eq_sum_latency_diff` are proved here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### No-outside-option feasibility, system cost, and optimality -/

section NoOutsideModel

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  {U : Type*} [Fintype U]

/-- Feasibility for the system-optimum integer program without an outside option: `(f, 0)` is
IP-feasible, so every user routes unit binary flow on a simple path in `N` while respecting
`N.capacity`. -/
@[expose]
def IsNoOutsideFeasible (N : RoadNetwork V Q) (od : U → V × V) (f : PathFlow V Q U od) : Prop :=
  IsIPFeasible N od f 0

/-- Definitional unfolding of `IsNoOutsideFeasible`. -/
theorem isNoOutsideFeasible_def (N : RoadNetwork V Q) (od : U → V × V)
    (f : PathFlow V Q U od) :
    IsNoOutsideFeasible N od f = IsIPFeasible N od f 0 := rfl

/-- Characterization of `IsNoOutsideFeasible`. -/
@[simp, grind =]
theorem isNoOutsideFeasible_iff {N : RoadNetwork V Q} {od : U → V × V}
    {f : PathFlow V Q U od} :
    IsNoOutsideFeasible N od f ↔ IsIPFeasible N od f 0 := Iff.rfl

/-- Every no-outside-option feasible flow is binary-valued with zero outside-option flow. -/
theorem IsNoOutsideFeasible.to_isBinaryFlow {N : RoadNetwork V Q} {od : U → V × V}
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) :
    IsBinaryFlow od f 0 := hf.2

/-- Every no-outside-option feasible flow satisfies unit-demand conservation on network paths. -/
theorem IsNoOutsideFeasible.to_isUnitSumFlow {N : RoadNetwork V Q} {od : U → V × V}
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) :
    IsUnitSumFlow od f 0 := hf.to_isLPFeasible.unitSum

/-- Every no-outside-option feasible flow respects all edge capacities. -/
theorem IsNoOutsideFeasible.capacity_le {N : RoadNetwork V Q} {od : U → V × V}
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) :
    ∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e := hf.to_isLPFeasible.capacity_le

omit [Fintype U] in
/-- Value-of-time weighted travel latency cost of user `u` under path flow `f`. -/
@[expose]
noncomputable def userLatencyCost (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) (u : U) : ℝ :=
  v u * ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, TauCeti.walkCost l P.1 * f u P

omit [Fintype U] in
/-- Definitional unfolding of `userLatencyCost`. -/
theorem userLatencyCost_def (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) (u : U) :
    userLatencyCost l v f u =
      v u * ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        TauCeti.walkCost l P.1 * f u P := rfl

/-- Total system cost without an outside option, equal to `systemCost l v 0 f 0`. -/
@[expose]
noncomputable def noOutsideCost (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) : ℝ :=
  systemCost l v 0 f 0

/-- Definitional unfolding of `noOutsideCost`. -/
theorem noOutsideCost_def (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) :
    noOutsideCost l v f = systemCost l v 0 f 0 := rfl

/-- Expansion of `noOutsideCost` as the sum of `userLatencyCost` across all users. -/
theorem noOutsideCost_eq_sum (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od) :
    noOutsideCost l v f = ∑ u : U, userLatencyCost l v f u := by
  simp [noOutsideCost_def, systemCost_def, userLatencyCost_def]

/-- Optimality for the system-optimum integer program without an outside option: `f` is feasible
and minimizes `noOutsideCost N.latency v` over all `IsNoOutsideFeasible N od` assignments. -/
@[expose]
def IsNoOutsideOptimal (N : RoadNetwork V Q) (od : U → V × V) (v : U → ℝ)
    (f : PathFlow V Q U od) : Prop :=
  IsNoOutsideFeasible N od f ∧
    ∀ f', IsNoOutsideFeasible N od f' → noOutsideCost N.latency v f ≤ noOutsideCost N.latency v f'

/-- Definitional unfolding of `IsNoOutsideOptimal`. -/
theorem isNoOutsideOptimal_def (N : RoadNetwork V Q) (od : U → V × V) (v : U → ℝ)
    (f : PathFlow V Q U od) :
    IsNoOutsideOptimal N od v f =
      (IsNoOutsideFeasible N od f ∧
        ∀ f', IsNoOutsideFeasible N od f' →
          noOutsideCost N.latency v f ≤ noOutsideCost N.latency v f') := rfl

/-- Characterization of `IsNoOutsideOptimal`. -/
@[simp, grind =]
theorem isNoOutsideOptimal_iff {N : RoadNetwork V Q} {od : U → V × V} {v : U → ℝ}
    {f : PathFlow V Q U od} :
    IsNoOutsideOptimal N od v f ↔
      IsNoOutsideFeasible N od f ∧
        ∀ f', IsNoOutsideFeasible N od f' →
          noOutsideCost N.latency v f ≤ noOutsideCost N.latency v f' := Iff.rfl

/-- Every no-outside-option optimal flow is feasible. -/
theorem IsNoOutsideOptimal.to_isNoOutsideFeasible {N : RoadNetwork V Q} {od : U → V × V}
    {v : U → ℝ} {f : PathFlow V Q U od} (h : IsNoOutsideOptimal N od v f) :
    IsNoOutsideFeasible N od f := h.1

/-- Every no-outside-option optimal flow achieves cost at most that of any feasible flow. -/
theorem IsNoOutsideOptimal.noOutsideCost_le {N : RoadNetwork V Q} {od : U → V × V}
    {v : U → ℝ} {f f' : PathFlow V Q U od} (h : IsNoOutsideOptimal N od v f)
    (hf' : IsNoOutsideFeasible N od f') :
    noOutsideCost N.latency v f ≤ noOutsideCost N.latency v f' := h.2 f' hf'

/-- Whenever at least one no-outside-option feasible flow exists, a system-optimal assignment
`IsNoOutsideOptimal N od v f` exists. -/
theorem exists_isNoOutsideOptimal {N : RoadNetwork V Q} {od : U → V × V} (v : U → ℝ)
    (hfeas : ∃ f : PathFlow V Q U od, IsNoOutsideFeasible N od f) :
    ∃ f : PathFlow V Q U od, IsNoOutsideOptimal N od v f := by
  classical
  let S : Set (PathFlow V Q U od) := {f | IsNoOutsideFeasible N od f}
  let decode : (∀ u : U, TauCeti.SimplePath Q (od u).1 (od u).2 → Bool) → PathFlow V Q U od :=
    fun b u P ↦ if b u P then 1 else 0
  have hSsub : S ⊆ Set.range decode := by
    intro f hf
    refine ⟨fun u P ↦ decide (f u P = 1), ?_⟩
    ext u P
    rcases hf.to_isBinaryFlow.1 u P with h0 | h1
    · simp [decode, h0]
    · simp [decode, h1]
  have hSfin : S.Finite := (Set.finite_range decode).subset hSsub
  obtain ⟨f, hf, hmin⟩ := Set.exists_min_image S (noOutsideCost N.latency v) hSfin hfeas
  exact ⟨f, hf, fun f' hf' ↦ hmin f' hf'⟩

omit [Fintype U] in
/-- Unique simple path selected by user `u` under a binary unit-sum flow `(f, 0)`. -/
noncomputable def selectedPath {od : U → V × V} (f : PathFlow V Q U od)
    (hbin : IsBinaryFlow od f 0) (hunit : IsUnitSumFlow od f 0) (u : U) :
    TauCeti.SimplePath Q (od u).1 (od u).2 :=
  (hbin.existsUnique_of_outside_eq_zero hunit rfl).choose

omit [Fintype U] in
/-- Under `(f, 0)`, user `u` assigns unit flow to `selectedPath f hbin hunit u` and zero flow to
all other paths. -/
theorem selectedPath_spec {od : U → V × V} (f : PathFlow V Q U od)
    (hbin : IsBinaryFlow od f 0) (hunit : IsUnitSumFlow od f 0) (u : U) :
    f u (selectedPath f hbin hunit u) = 1 ∧
      ∀ P' ≠ selectedPath f hbin hunit u, f u P' = 0 :=
  (hbin.existsUnique_of_outside_eq_zero hunit rfl).choose_spec.1

omit [Fintype U] in
/-- Any simple path carrying unit flow for user `u` under `(f, 0)` equals `selectedPath`. -/
theorem eq_selectedPath_of_eq_one {od : U → V × V} {f : PathFlow V Q U od}
    (hbin : IsBinaryFlow od f 0) (hunit : IsUnitSumFlow od f 0) {u : U}
    {P : TauCeti.SimplePath Q (od u).1 (od u).2} (hP : f u P = 1) :
    P = selectedPath f hbin hunit u := by
  by_contra hne
  have h0 := (selectedPath_spec f hbin hunit u).2 P hne
  linarith

omit [Fintype U] in
/-- Under a binary unit-sum flow `(f, 0)`, `userLatencyCost l v f u` equals `v u` times the latency
of `selectedPath f hbin hunit u`. -/
theorem userLatencyCost_eq_selectedPath (l : TauCeti.Assignment Q ℝ) (v : U → ℝ)
    {od : U → V × V} (f : PathFlow V Q U od)
    (hbin : IsBinaryFlow od f 0) (hunit : IsUnitSumFlow od f 0) (u : U) :
    userLatencyCost l v f u =
      v u * TauCeti.walkCost l (selectedPath f hbin hunit u).1 := by
  classical
  rw [userLatencyCost_def]
  congr 1
  have hspec := selectedPath_spec f hbin hunit u
  rw [Finset.sum_eq_single (selectedPath f hbin hunit u)]
  · rw [hspec.1, mul_one]
  · intro P _ hne; rw [hspec.2 P hne, mul_zero]
  · intro hnot; exact absurd (TauCeti.mem_simplePathFinset _) hnot

end NoOutsideModel

/-! ### User equilibria and market-clearing tolls without an outside option -/

section NoOutsideEquilibrium

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]

omit [Fintype V] [∀ a b, Fintype (Q a b)] in
/-- Atomic user routing equilibrium without an outside option: `(f, 0)` is a binary unit-sum flow
in which every user's chosen path minimizes `pathCost l τ (v u)` across all simple paths connecting
`od u`. -/
@[expose]
def IsNoOutsideEquilibrium [Finite V] [∀ a b, Finite (Q a b)] (l : TauCeti.Assignment Q ℝ)
    {U : Type*} (od : U → V × V) (v : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) : Prop :=
  IsBinaryFlow od f 0 ∧
    IsUnitSumFlow od f 0 ∧
    ∀ u P, f u P = 1 →
      ∀ (Q' : TauCeti.SimplePath Q (od u).1 (od u).2),
        pathCost l τ (v u) P ≤ pathCost l τ (v u) Q'

omit [Fintype V] [∀ a b, Fintype (Q a b)] in
/-- Definitional unfolding of `IsNoOutsideEquilibrium`. -/
theorem isNoOutsideEquilibrium_def [Finite V] [∀ a b, Finite (Q a b)] (l : TauCeti.Assignment Q ℝ)
    {U : Type*} (od : U → V × V) (v : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) :
    IsNoOutsideEquilibrium l od v τ f =
      (IsBinaryFlow od f 0 ∧ IsUnitSumFlow od f 0 ∧
        ∀ u P, f u P = 1 →
          ∀ (Q' : TauCeti.SimplePath Q (od u).1 (od u).2),
            pathCost l τ (v u) P ≤ pathCost l τ (v u) Q') := rfl

omit [Fintype V] [∀ a b, Fintype (Q a b)] in
/-- Characterization of `IsNoOutsideEquilibrium`. -/
@[simp, grind =]
theorem isNoOutsideEquilibrium_iff [Finite V] [∀ a b, Finite (Q a b)]
    {l : TauCeti.Assignment Q ℝ} {U : Type*} {od : U → V × V}
    {v : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} :
    IsNoOutsideEquilibrium l od v τ f ↔
      IsBinaryFlow od f 0 ∧ IsUnitSumFlow od f 0 ∧
        ∀ u P, f u P = 1 →
          ∀ (Q' : TauCeti.SimplePath Q (od u).1 (od u).2),
            pathCost l τ (v u) P ≤ pathCost l τ (v u) Q' := Iff.rfl

/-- Bridge to `IsEquilibrium`: whenever the outside-option cost `lam` is at least every user's
chosen path cost, `IsNoOutsideEquilibrium l od v τ f` is equivalent to
`IsEquilibrium l od v lam τ f 0`. -/
theorem isNoOutsideEquilibrium_iff_isEquilibrium {l : TauCeti.Assignment Q ℝ} {U : Type*}
    {od : U → V × V} {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od}
    (hlam : ∀ u P, f u P = 1 → pathCost l τ (v u) P ≤ lam u) :
    IsNoOutsideEquilibrium l od v τ f ↔ IsEquilibrium l od v lam τ f 0 := by
  rw [isNoOutsideEquilibrium_iff, isEquilibrium_iff]
  refine ⟨fun ⟨hbin, hunit, hopt⟩ ↦ ⟨hbin, hunit, fun u P hP ↦ ?_, fun u hu ↦ by norm_num at hu⟩,
    fun ⟨hbin, hunit, hopt, _⟩ ↦ ⟨hbin, hunit, fun u P hP Q' ↦ ?_⟩⟩
  · exact (le_minUserCost_iff l τ (v u) (lam u) (od u) _).mpr ⟨hopt u P hP, hlam u P hP⟩
  · exact ((le_minUserCost_iff l τ (v u) (lam u) (od u) _).mp (hopt u P hP)).1 Q'

/-- Market-clearing tolls and equilibrium flows without an outside option. -/
@[expose]
def IsNoOutsideMarketClearing {U : Type*} [Fintype U] (N : RoadNetwork V Q)
    (od : U → V × V) (v : U → ℝ) (τ : TauCeti.Assignment Q ℝ)
    (f : PathFlow V Q U od) : Prop :=
  IsNoOutsideEquilibrium N.latency od v τ f ∧
    (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
    (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) ∧
    (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0)

/-- Definitional unfolding of `IsNoOutsideMarketClearing`. -/
theorem isNoOutsideMarketClearing_def {U : Type*} [Fintype U] (N : RoadNetwork V Q)
    (od : U → V × V) (v : U → ℝ) (τ : TauCeti.Assignment Q ℝ) (f : PathFlow V Q U od) :
    IsNoOutsideMarketClearing N od v τ f =
      (IsNoOutsideEquilibrium N.latency od v τ f ∧
        (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e ≤ N.capacity e) ∧
        (∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0)) := rfl

/-- Efficiency of market-clearing tolls without an outside option: any no-outside-option
market-clearing equilibrium flow `f` is system-optimal (`IsNoOutsideOptimal N od v f`). -/
theorem isNoOutsideOptimal_of_isNoOutsideMarketClearing {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od}
    (hmc : IsNoOutsideMarketClearing N od v τ f) :
    IsNoOutsideOptimal N od v f := by
  rcases hmc with ⟨⟨hbin, hunit, hopt⟩, hτ, hcap, hslack⟩
  have hfeas : IsNoOutsideFeasible N od f :=
    ⟨⟨hunit, hbin.nonneg, hbin.outside_nonneg, hcap⟩, hbin⟩
  refine ⟨hfeas, fun f' hf' ↦ ?_⟩
  let P_star := selectedPath f hbin hunit
  have huser_le : ∀ u, pathCost N.latency τ (v u) (P_star u) ≤
      ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        pathCost N.latency τ (v u) Q' * f' u Q' := fun u ↦ by
    have hsum1 : ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f' u Q' = 1 := by
      simpa using hf'.to_isUnitSumFlow u
    calc pathCost N.latency τ (v u) (P_star u)
        = pathCost N.latency τ (v u) (P_star u) *
            ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f' u Q' := by
          rw [hsum1, mul_one]
      _ = ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
            pathCost N.latency τ (v u) (P_star u) * f' u Q' := Finset.mul_sum _ _ _
      _ ≤ ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
            pathCost N.latency τ (v u) Q' * f' u Q' :=
          Finset.sum_le_sum fun Q' _ ↦ mul_le_mul_of_nonneg_right
            (hopt u (P_star u) (selectedPath_spec f hbin hunit u).1 Q')
            (hf'.to_isLPFeasible.nonneg u Q')
  have hcost_f : noOutsideCost N.latency v f + TauCeti.assignmentCost τ (edgeFlow f) =
      ∑ u : U, pathCost N.latency τ (v u) (P_star u) := by
    rw [noOutsideCost_def, systemCost_add_toll_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.zero_apply, mul_zero, add_zero]
    have hspec := selectedPath_spec f hbin hunit u
    classical
    rw [Finset.sum_eq_single (P_star u)]
    · rw [hspec.1, mul_one]
    · intro Q' _ hne; rw [hspec.2 Q' hne, mul_zero]
    · intro hnot; exact absurd (TauCeti.mem_simplePathFinset _) hnot
  have hcost_f' : noOutsideCost N.latency v f' + TauCeti.assignmentCost τ (edgeFlow f') =
      ∑ u : U, ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        pathCost N.latency τ (v u) Q' * f' u Q' := by
    rw [noOutsideCost_def, systemCost_add_toll_eq]
    simp only [Pi.zero_apply, mul_zero, add_zero]
  have hcap_eq : TauCeti.assignmentCost τ (edgeFlow f) = TauCeti.assignmentCost τ N.capacity := by
    simp only [TauCeti.assignmentCost_def, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rcases lt_or_eq_of_le (hcap e) with hlt | heq
    · rw [hslack e hlt, mul_zero, mul_zero]
    · rw [heq]
  have hcap_le := assignmentCost_le_capacity_of_isLPFeasible hτ hf'.to_isLPFeasible
  have hsum_le : ∑ u : U, pathCost N.latency τ (v u) (P_star u) ≤
      ∑ u : U, ∑ Q' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        pathCost N.latency τ (v u) Q' * f' u Q' := Finset.sum_le_sum fun u _ ↦ huser_le u
  linarith

end NoOutsideEquilibrium

/-! ### VCG Clarke pivot payment rule, truthfulness, and Lemma 5 -/

section VCGPayments

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  {U : Type*} [Fintype U]

omit [Finite V] [∀ a b, Finite (Q a b)] [Fintype U] in
/-- O-D pair assignment restricted to the user set `{u' : U // u' ≠ u}` obtained by removing `u`. -/
abbrev odWithout (od : U → V × V) (u : U) : {u' : U // u' ≠ u} → V × V :=
  fun u' ↦ od u'.1

omit [Finite V] [∀ a b, Finite (Q a b)] [Fintype U] in
/-- Value-of-time vector restricted to `{u' : U // u' ≠ u}`. -/
abbrev vWithout (v : U → ℝ) (u : U) : {u' : U // u' ≠ u} → ℝ :=
  fun u' ↦ v u'.1

/-- Optimal system cost `U^*(v)` without an outside option, taking value `0` only if infeasible. -/
noncomputable def noOutsideOptVal (N : RoadNetwork V Q) (od : U → V × V) (v : U → ℝ) : ℝ := by
  classical
  exact if h : ∃ f : PathFlow V Q U od, IsNoOutsideFeasible N od f then
    noOutsideCost N.latency v (Classical.choose (exists_isNoOutsideOptimal v h))
  else 0

/-- Specification of `noOutsideOptVal`: for any optimal flow `f`, `noOutsideOptVal N od v` equals
`noOutsideCost N.latency v f`. -/
theorem IsNoOutsideOptimal.noOutsideCost_eq_optVal {N : RoadNetwork V Q} {od : U → V × V}
    {v : U → ℝ} {f : PathFlow V Q U od} (hopt : IsNoOutsideOptimal N od v f) :
    noOutsideCost N.latency v f = noOutsideOptVal N od v := by
  classical
  have hfeas : ∃ f' : PathFlow V Q U od, IsNoOutsideFeasible N od f' :=
    ⟨f, hopt.to_isNoOutsideFeasible⟩
  simp only [noOutsideOptVal, hfeas, ↓reduceDIte]
  have hch := Classical.choose_spec (exists_isNoOutsideOptimal v hfeas)
  exact le_antisymm (hopt.noOutsideCost_le hch.to_isNoOutsideFeasible)
    (hch.noOutsideCost_le hopt.to_isNoOutsideFeasible)

/-- Every feasible flow `f` has `noOutsideCost N.latency v f ≥ noOutsideOptVal N od v`. -/
theorem noOutsideOptVal_le {N : RoadNetwork V Q} {od : U → V × V} (v : U → ℝ)
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) :
    noOutsideOptVal N od v ≤ noOutsideCost N.latency v f := by
  obtain ⟨f_opt, hopt⟩ := exists_isNoOutsideOptimal v ⟨f, hf⟩
  rw [← hopt.noOutsideCost_eq_optVal]
  exact hopt.noOutsideCost_le hf

/-- Restricting any no-outside-option feasible flow `f` to `{u' : U // u' ≠ u}` yields a feasible
flow for the user-removed subproblem. -/
theorem isNoOutsideFeasible_without {N : RoadNetwork V Q} {od : U → V × V}
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) (u : U)
    [Fintype {u' : U // u' ≠ u}] :
    IsNoOutsideFeasible N (odWithout od u) (fun u' ↦ f u'.1) := by
  classical
  refine ⟨⟨fun u' ↦ hf.to_isUnitSumFlow u'.1, fun u' P ↦ hf.to_isLPFeasible.nonneg u'.1 P,
    fun _ ↦ le_rfl, fun a b e ↦ ?_⟩,
    ⟨fun u' P ↦ hf.to_isBinaryFlow.1 u'.1 P, fun _ ↦ Or.inl rfl⟩⟩
  refine le_trans ?_ (hf.capacity_le e)
  rw [edgeFlow_apply_eq_sum_filter, edgeFlow_apply_eq_sum_filter]
  have hsub :
      ∑ u' : {x : U // x ≠ u},
        ∑ P ∈ (TauCeti.simplePathFinset Q (od u'.1).1 (od u'.1).2).filter
          (fun P ↦ ⟨a, b, e⟩ ∈ P.1.arrows), f u'.1 P =
      ∑ x ∈ Finset.univ.erase u,
        ∑ P ∈ (TauCeti.simplePathFinset Q (od x).1 (od x).2).filter
          (fun P ↦ ⟨a, b, e⟩ ∈ P.1.arrows), f x P := by
    symm
    exact Finset.sum_subtype (Finset.univ.erase u) (p := fun x ↦ x ≠ u) (fun x ↦ by simp) _
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u Finset.univ) fun x _ _ ↦
    Finset.sum_nonneg fun P _ ↦ hf.to_isLPFeasible.nonneg x P

/-- Clarke pivot VCG payment `p_u = (U*(v) - v_u l_{P*_u}) - U*(v_{-u})` imposed on user `u` under
allocation `f`. -/
@[expose]
noncomputable def vcgPayment (N : RoadNetwork V Q) (od : U → V × V) (v : U → ℝ)
    (f : PathFlow V Q U od) (u : U) : ℝ :=
  (noOutsideCost N.latency v f - userLatencyCost N.latency v f u) -
    @noOutsideOptVal V Q _ _ {u' : U // u' ≠ u} (Fintype.ofFinite _) N
      (odWithout od u) (vWithout v u)

/-- Definitional unfolding of `vcgPayment`. -/
theorem vcgPayment_def (N : RoadNetwork V Q) (od : U → V × V) (v : U → ℝ)
    (f : PathFlow V Q U od) (u : U) :
    vcgPayment N od v f u =
      (noOutsideCost N.latency v f - userLatencyCost N.latency v f u) -
        @noOutsideOptVal V Q _ _ {u' : U // u' ≠ u} (Fintype.ofFinite _) N
          (odWithout od u) (vWithout v u) := rfl

private lemma noOutsideCost_sub_userLatencyCost_eq [DecidableEq U] (l : TauCeti.Assignment Q ℝ)
    (v : U → ℝ) {od : U → V × V} (f : PathFlow V Q U od) (u : U) :
    noOutsideCost l v f - userLatencyCost l v f u =
      ∑ x ∈ Finset.univ.erase u, userLatencyCost l v f x := by
  rw [noOutsideCost_eq_sum, ← Finset.add_sum_erase Finset.univ (userLatencyCost l v f)
    (Finset.mem_univ u)]
  ring

/-- Every feasible allocation `f` induces nonnegative Clarke pivot VCG payments `0 ≤ vcgPayment`. -/
theorem vcgPayment_nonneg {N : RoadNetwork V Q} {od : U → V × V} (v : U → ℝ)
    {f : PathFlow V Q U od} (hf : IsNoOutsideFeasible N od f) (u : U) :
    0 ≤ vcgPayment N od v f u := by
  classical
  let _ : Fintype {u' : U // u' ≠ u} := Fintype.ofFinite _
  rw [vcgPayment_def]
  have hf_rem : IsNoOutsideFeasible N (odWithout od u) (fun u' ↦ f u'.1) :=
    isNoOutsideFeasible_without hf u
  have hle := noOutsideOptVal_le (vWithout v u) hf_rem
  have hcost_eq : noOutsideCost N.latency (vWithout v u) (fun u' ↦ f u'.1) =
      noOutsideCost N.latency v f - userLatencyCost N.latency v f u := by
    rw [noOutsideCost_sub_userLatencyCost_eq, noOutsideCost_eq_sum]
    have h1 :
        ∑ u' : {x : U // x ≠ u}, userLatencyCost N.latency (vWithout v u) (fun x ↦ f x.1) u' =
        ∑ u' : {x : U // x ≠ u}, userLatencyCost N.latency v f u'.1 := rfl
    rw [h1, ← Finset.sum_subtype (Finset.univ.erase u) (p := fun x ↦ x ≠ u) (fun x ↦ by simp)]
  linarith

/-- Dominant-strategy incentive compatibility (truthfulness) of the VCG mechanism: if `alloc v'`
selects a system-optimal assignment for every reported value-of-time vector `v'`, then no user `u`
can strictly reduce their true total cost `userLatencyCost + vcgPayment` by misreporting `v_rep`. -/
theorem vcg_dominant_strategy_truthful [DecidableEq U] {N : RoadNetwork V Q} {od : U → V × V}
    (alloc : (U → ℝ) → PathFlow V Q U od)
    (halloc : ∀ v', IsNoOutsideOptimal N od v' (alloc v'))
    (v : U → ℝ) (u : U) (v_rep : ℝ) :
    userLatencyCost N.latency v (alloc v) u + vcgPayment N od v (alloc v) u ≤
      userLatencyCost N.latency v (alloc (Function.update v u v_rep)) u +
        vcgPayment N od (Function.update v u v_rep) (alloc (Function.update v u v_rep)) u := by
  let v' := Function.update v u v_rep
  have hv_without : vWithout v' u = vWithout v u := by
    funext u'; simp [vWithout, v', u'.2]
  have hother :
      noOutsideCost N.latency v' (alloc v') - userLatencyCost N.latency v' (alloc v') u =
      noOutsideCost N.latency v (alloc v') - userLatencyCost N.latency v (alloc v') u := by
    rw [noOutsideCost_sub_userLatencyCost_eq, noOutsideCost_sub_userLatencyCost_eq]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ u := (Finset.mem_erase.mp hx).1
    simp [userLatencyCost_def, v', hne]
  rw [vcgPayment_def, vcgPayment_def, hv_without, hother]
  have hopt := (halloc v).noOutsideCost_le (halloc v').to_isNoOutsideFeasible
  linarith

/-- Sharp repaired VCG payment externality formula: for any system-optimal assignment `f` under `v`
and any system-optimal assignment `f_minus` for the subproblem without user `u`, user `u`'s VCG
payment equals `∑_{ū ≠ u} v_ū * (l_{P*_ū(v)} - l_{P*_ū(v_{-u})})`. -/
theorem vcgPayment_eq_sum_latency_diff {N : RoadNetwork V Q} {od : U → V × V} {v : U → ℝ}
    {f : PathFlow V Q U od} (hf : IsNoOutsideOptimal N od v f) (u : U)
    [inst : Fintype {u' : U // u' ≠ u}]
    {f_minus : PathFlow V Q {u' : U // u' ≠ u} (odWithout od u)}
    (hf_minus : IsNoOutsideOptimal N (odWithout od u) (vWithout v u) f_minus) :
    vcgPayment N od v f u =
      ∑ u' : {x : U // x ≠ u}, v u'.1 *
        (TauCeti.walkCost N.latency
          (selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
            hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1).1 -
        TauCeti.walkCost N.latency
          (selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
            hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u').1) := by
  classical
  rw [vcgPayment_def]
  have hsub_inst : Fintype.ofFinite {u' : U // u' ≠ u} = inst := Subsingleton.elim _ _
  rw [hsub_inst, ← hf_minus.noOutsideCost_eq_optVal, noOutsideCost_sub_userLatencyCost_eq,
    noOutsideCost_eq_sum]
  have h1 :
      ∑ x ∈ Finset.univ.erase u, userLatencyCost N.latency v f x =
      ∑ u' : {x : U // x ≠ u}, v u'.1 *
        TauCeti.walkCost N.latency
          (selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
            hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1).1 := by
    rw [Finset.sum_subtype (Finset.univ.erase u) (p := fun x ↦ x ≠ u) (fun x ↦ by simp)]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    exact userLatencyCost_eq_selectedPath N.latency v f
      hf.to_isNoOutsideFeasible.to_isBinaryFlow hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1
  have h2 :
      ∑ u' : {x : U // x ≠ u}, userLatencyCost N.latency (vWithout v u) f_minus u' =
      ∑ u' : {x : U // x ≠ u}, v u'.1 *
        TauCeti.walkCost N.latency
          (selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
            hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u').1 := by
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    exact userLatencyCost_eq_selectedPath N.latency (vWithout v u) f_minus
      hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u'
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  ring

end VCGPayments

/-! ### Compiling counterexample to the sign-flipped expression printed in Lemma 5 -/

section VCGPaymentSignCounterexample

private def scExpressPath : TauCeti.SimplePath TwoParallelEdge false true :=
  TauCeti.SimplePath.single .express Bool.false_ne_true

private def scLocalPath : TauCeti.SimplePath TwoParallelEdge false true :=
  TauCeti.SimplePath.single .localRd Bool.false_ne_true

private lemma scExpressPath_ne_scLocalPath : scExpressPath ≠ scLocalPath := by
  intro h
  have h1 : scExpressPath.1 = scLocalPath.1 := congrArg Subtype.val h
  simp [scExpressPath, scLocalPath] at h1

private lemma sc_simplePath_eq (P : TauCeti.SimplePath TwoParallelEdge false true) :
    P = scExpressPath ∨ P = scLocalPath := by
  rcases P with ⟨w, _⟩
  cases w with
  | @cons _ _ p' e' =>
    cases e' with
    | express =>
      cases p' with
      | nil => exact Or.inl (Subtype.ext rfl)
      | cons _ e'' => nomatch e''
    | localRd =>
      cases p' with
      | nil => exact Or.inr (Subtype.ext rfl)
      | cons _ e'' => nomatch e''

/-- Compiling counterexample to the sign-flipped payment formula printed in Lemma 5
(`Arxiv_March_2022.tex` line 1018): on a two-edge parallel network with unit capacities, edge
latencies `1` and `3`, and two users with positive values of time `v = (2, 1)`, the unique
system-optimal assignment `f` and unique single-user optimal assignment `f_minus` yield true Clarke
pivot payment `vcgPayment N od v f false = 2 > 0`, whereas the sign-flipped sum
`∑_{ū ≠ u} v_ū * (l_{P*_ū(v_{-u})} - l_{P*_ū(v)})` evaluates to `-2`. -/
theorem exists_counterexample_printed_vcgPayment_sign :
    ∃ (N : RoadNetwork Bool TwoParallelEdge)
      (od : Bool → Bool × Bool) (v : Bool → ℝ)
      (f : PathFlow Bool TwoParallelEdge Bool od)
      (hf : IsNoOutsideOptimal N od v f)
      (f_minus : PathFlow Bool TwoParallelEdge {u' : Bool // u' ≠ false} (odWithout od false))
      (hf_minus : IsNoOutsideOptimal N (odWithout od false) (vWithout v false) f_minus),
      (∀ u, 0 < v u) ∧
      vcgPayment N od v f false = 2 ∧
      (∑ u' : {x : Bool // x ≠ false}, v u'.1 *
        (TauCeti.walkCost N.latency
          (selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
            hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u').1 -
        TauCeti.walkCost N.latency
          (selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
            hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1).1)) = -2 ∧
      vcgPayment N od v f false ≠
        ∑ u' : {x : Bool // x ≠ false}, v u'.1 *
          (TauCeti.walkCost N.latency
            (selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
              hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u').1 -
          TauCeti.walkCost N.latency
            (selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
              hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1).1) := by
  classical
  let cap : TauCeti.Assignment TwoParallelEdge ℝ := fun _ _ _ ↦ 1
  let lat : TauCeti.Assignment TwoParallelEdge ℝ := fun a b e ↦
    match a, b, e with
    | false, true, .express => 1
    | false, true, .localRd => 3
  let N : RoadNetwork Bool TwoParallelEdge :=
    ⟨cap, lat, by rintro (_ | _) (_ | _) (_ | _) <;> norm_num [cap],
      by rintro (_ | _) (_ | _) (_ | _) <;> norm_num [lat]⟩
  let od : Bool → Bool × Bool := fun _ ↦ (false, true)
  let v : Bool → ℝ := fun u ↦ if u = false then 2 else 1
  let τ : TauCeti.Assignment TwoParallelEdge ℝ := fun a b e ↦
    match a, b, e with
    | false, true, .express => 2
    | false, true, .localRd => 0
  let f : PathFlow Bool TwoParallelEdge Bool od := fun u P ↦
    if u = false then (if P = scExpressPath then 1 else 0)
    else (if P = scLocalPath then 1 else 0)
  have hfinset :
      TauCeti.simplePathFinset TwoParallelEdge false true = {scExpressPath, scLocalPath} := by
    ext P; simp [sc_simplePath_eq P]
  have hcost_exp : ∀ u, pathCost N.latency τ (v u) scExpressPath = v u * 1 + 2 := fun u ↦ by
    simp [pathCost_def, scExpressPath, N, lat, τ]
  have hcost_loc : ∀ u, pathCost N.latency τ (v u) scLocalPath = v u * 3 := fun u ↦ by
    simp [pathCost_def, scLocalPath, N, lat, τ]
  have hedge_exp : edgeFlow f TwoParallelEdge.express = 1 := by
    have hf1 : f true scExpressPath = 0 := by
      simp only [f, Bool.true_eq_false, ↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ absurd h scExpressPath_ne_scLocalPath
    rw [edgeFlow_apply_eq_sum_filter, Fintype.sum_bool]
    dsimp only [od]
    rw [hfinset, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_pair scExpressPath_ne_scLocalPath, Finset.sum_pair scExpressPath_ne_scLocalPath,
      hf1]
    simp [f, scExpressPath, scLocalPath]
  have hedge_loc : edgeFlow f TwoParallelEdge.localRd = 1 := by
    rw [edgeFlow_apply_eq_sum_filter, Fintype.sum_bool]
    dsimp only [od]
    rw [hfinset, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_pair scExpressPath_ne_scLocalPath, Finset.sum_pair scExpressPath_ne_scLocalPath]
    simp only [f, scExpressPath_ne_scLocalPath.symm, ↓reduceIte, Bool.true_eq_false]
    simp [scExpressPath, scLocalPath]
  have hmc : IsNoOutsideMarketClearing N od v τ f := by
    rw [isNoOutsideMarketClearing_def, isNoOutsideEquilibrium_def, isBinaryFlow_def,
      isUnitSumFlow_def]
    refine ⟨⟨⟨fun u P ↦ ?_, fun _ ↦ Or.inl rfl⟩, fun u ↦ ?_, fun u P hP Q' ↦ ?_⟩, ?_, ?_, ?_⟩
    · cases u <;> dsimp only [f] <;> split_ifs <;> simp
    · cases u <;> dsimp only [od, f, Pi.zero_apply] <;>
        rw [hfinset, Finset.sum_pair scExpressPath_ne_scLocalPath] <;>
        simp [scExpressPath_ne_scLocalPath, scExpressPath_ne_scLocalPath.symm]
    · cases u
      · simp only [f, ↓reduceIte] at hP
        split_ifs at hP with hPe
        · subst hPe
          rcases sc_simplePath_eq Q' with rfl | rfl
          · exact le_rfl
          · rw [hcost_exp, hcost_loc]; dsimp only [v]; norm_num
        · norm_num at hP
      · simp only [f, Bool.true_eq_false, ↓reduceIte] at hP
        split_ifs at hP with hPl
        · subst hPl
          rcases sc_simplePath_eq Q' with rfl | rfl
          · rw [hcost_loc, hcost_exp]; dsimp only [v]; norm_num
          · exact le_rfl
        · norm_num at hP
    · rintro (_ | _) (_ | _) (_ | _) <;> norm_num [τ]
    · rintro (_ | _) (_ | _) (_ | _)
      · exact hedge_exp.le
      · exact hedge_loc.le
    · rintro (_ | _) (_ | _) (_ | _) hlt
      · exact absurd hlt (by rw [hedge_exp]; exact lt_irrefl _)
      · exact absurd hlt (by rw [hedge_loc]; exact lt_irrefl _)
  have hf : IsNoOutsideOptimal N od v f := isNoOutsideOptimal_of_isNoOutsideMarketClearing hmc
  let uTrue : {x : Bool // x ≠ false} := ⟨true, by decide⟩
  have huniv_sub : (Finset.univ : Finset {x : Bool // x ≠ false}) = {uTrue} := by
    ext ⟨x, hx⟩; cases x
    · exact absurd rfl hx
    · simp [uTrue]
  let f_minus : PathFlow Bool TwoParallelEdge {u' : Bool // u' ≠ false} (odWithout od false) :=
    fun _ P ↦ if P = scExpressPath then 1 else 0
  have hmc_minus :
      IsNoOutsideMarketClearing N (odWithout od false) (vWithout v false) 0 f_minus := by
    rw [isNoOutsideMarketClearing_def, isNoOutsideEquilibrium_def, isBinaryFlow_def,
      isUnitSumFlow_def]
    refine ⟨⟨⟨fun _ P ↦ by dsimp only [f_minus]; split_ifs <;> simp, fun _ ↦ Or.inl rfl⟩,
      fun u' ↦ ?_, fun u' P hP Q' ↦ ?_⟩, fun _ _ _ ↦ le_rfl, ?_, fun _ _ _ _ ↦ rfl⟩
    · dsimp only [odWithout, od, f_minus, Pi.zero_apply]
      rw [hfinset, Finset.sum_pair scExpressPath_ne_scLocalPath]
      simp [scExpressPath_ne_scLocalPath.symm]
    · dsimp only [f_minus] at hP
      split_ifs at hP with hPe
      · subst hPe
        rcases sc_simplePath_eq Q' with rfl | rfl
        · exact le_rfl
        · dsimp only [odWithout, od]
          simp [pathCost_def, scExpressPath, scLocalPath, vWithout, v, u'.2, N, lat]
      · norm_num at hP
    · rintro (_ | _) (_ | _) (_ | _)
      · rw [edgeFlow_apply_eq_sum_filter (od := odWithout od false), huniv_sub,
          Finset.sum_singleton]
        dsimp only [odWithout, od]
        rw [hfinset, Finset.sum_filter, Finset.sum_pair scExpressPath_ne_scLocalPath]
        simp [f_minus, scExpressPath, scLocalPath, N, cap]
      · rw [edgeFlow_apply_eq_sum_filter (od := odWithout od false), huniv_sub,
          Finset.sum_singleton]
        dsimp only [odWithout, od]
        rw [hfinset, Finset.sum_filter, Finset.sum_pair scExpressPath_ne_scLocalPath]
        simp only [f_minus, scExpressPath_ne_scLocalPath.symm, ↓reduceIte]
        simp [scExpressPath, scLocalPath, N, cap]
  have hf_minus : IsNoOutsideOptimal N (odWithout od false) (vWithout v false) f_minus :=
    isNoOutsideOptimal_of_isNoOutsideMarketClearing hmc_minus
  have hsel_true : selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
      hf.to_isNoOutsideFeasible.to_isUnitSumFlow true = scLocalPath :=
    (eq_selectedPath_of_eq_one hf.to_isNoOutsideFeasible.to_isBinaryFlow
      hf.to_isNoOutsideFeasible.to_isUnitSumFlow (by simp [f])).symm
  have hsel_minus : selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow uTrue = scExpressPath :=
    (eq_selectedPath_of_eq_one hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow
      (by dsimp only [f_minus]; simp only [↓reduceIte])).symm
  have hwalk_loc : TauCeti.walkCost N.latency scLocalPath.1 = 3 := by
    simp [scLocalPath, N, lat]
  have hwalk_exp : TauCeti.walkCost N.latency scExpressPath.1 = 1 := by
    simp [scExpressPath, N, lat]
  have hvcg : vcgPayment N od v f false = 2 := by
    rw [vcgPayment_eq_sum_latency_diff hf false hf_minus, huniv_sub, Finset.sum_singleton]
    change v true * (TauCeti.walkCost N.latency _ - TauCeti.walkCost N.latency _) = 2
    rw [hsel_true, hsel_minus, hwalk_loc, hwalk_exp]
    dsimp only [v]
    norm_num
  have hprinted :
      (∑ u' : {x : Bool // x ≠ false}, v u'.1 *
        (TauCeti.walkCost N.latency
          (selectedPath f_minus hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
            hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow u').1 -
        TauCeti.walkCost N.latency
          (selectedPath f hf.to_isNoOutsideFeasible.to_isBinaryFlow
            hf.to_isNoOutsideFeasible.to_isUnitSumFlow u'.1).1)) = -2 := by
    rw [huniv_sub, Finset.sum_singleton]
    change v true * (TauCeti.walkCost N.latency _ - TauCeti.walkCost N.latency _) = -2
    rw [hsel_true, hsel_minus, hwalk_exp, hwalk_loc]
    dsimp only [v]
    norm_num
  exact ⟨N, od, v, f, hf, f_minus, hf_minus, fun u ↦ by cases u <;> simp [v],
    hvcg, hprinted, by linarith⟩

end VCGPaymentSignCounterexample

end Papers.arxiv_2203_17150
