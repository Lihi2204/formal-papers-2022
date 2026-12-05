module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tasnim Ibn Faiz, Chrysafis Vogiatzis, Md.
   Noor-E-Alam, "A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
   Post-Disaster Humanitarian Logistics Operations", arXiv:2207.11879,
   https://arxiv.org/abs/2207.11879. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2207_11879.MainProblem
public import Papers.arxiv_2207_11879.Network

import Mathlib.Tactic.Linarith

/-!
# Pricing Subproblem and Sequential Community-Elimination Heuristic

Formalization of Section 3.3 (`\label{subsec:pricing}`, Eq. `\label{pricing_subproblem}`, and
Eq. `\label{update_community_set}`) of Faiz, Vogiatzis, and Noor-E-Alam,
*A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for Post-Disaster
Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **Pricing subproblem MILP**:
  - `Papers.arxiv_2207_11879.PricingSolution`: decision variables `(v, t, q, p)` for a satellite
    `s ∈ S` and drone `ℓ ∈ D_s` — binary arc usage `v_{ij}^{sℓ}`, arrival time `t_j^{sℓ}`, arc
    load flow `q_{ij}^{ωsℓ}`, and community delivery `p_c^{ωsℓ}`.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing`: complete constraint system
    `\label{pricing_range}`--`\label{pricing_variable_restrictions2}` over a candidate community
    subset `activeComm ⊆ C_s` (flying range `W^d`, at most one tour leaving `s`, at most one visit
    per community, flow preservation at communities, big-$M$ arrival timing with `W^d`, arc load
    capacity `L_{max}`, load balance `q_{in} - q_{out} = p_j`, total delivery capacity `L_{max}`,
    binarity, and nonnegativity).
  - `Papers.arxiv_2207_11879.pricingReducedCost`: reduced-cost objective `RC_{sℓ}` (Section 3.3,
    line 799) parameterized by the R-RMP dual vector `MainDualVars`.
  - `Papers.arxiv_2207_11879.PricingSolution.toDroneRoute`: canonical extraction of a
    `DroneRoute C Ω` column `(b_c^p, Π_{sp}^d, \overline{t}_c, d_{sc}^{ωp})` from any feasible
    pricing solution.
- **Exact Pricing-to-RMP Consistency & Structural Properties**:
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.routeReducedCost_toDroneRoute_eq`: exact identity
    connecting the pricing objective `pricingReducedCost` (for an active-arc tour where
    `Π^d = ∑_{(i,j)} v_{ij} τ^d_{ij}` and `b_j = ∑_i v_{ij}`) to `routeReducedCost` of the
    extracted `DroneRoute` column in R-RMP.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.duration_le_droneRange`: every extracted route
    respects `Π_{sp}^d ≤ W^d`.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.totalDelivery_le_maxLoad`: in every scenario
    `ω ∈ Ω'`, total delivered aid satisfies `∑_{c ∈ activeComm} p_c^{ωsℓ} ≤ L_{max}`.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.zero_delivery_of_unvisited`: if a community `j`
    is not entered by any used arc (`∑_i v_{ij} = 0`), then `p_j^{ωsℓ} = 0`.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.timing_eq_of_arc_used`: along every traversed
    drone arc `(i, j)` (`v_{ij} = 1`), `t_j = t_i + τ_{ij}^d`.
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.inDeg_eq_outDeg_at_sat`: summing flow
    conservation over `activeComm` proves that the tour returns to satellite `s`
    (`outDeg(s) = inDeg(s)`).
  - `Papers.arxiv_2207_11879.emptyPricingSolution`,
    `Papers.arxiv_2207_11879.isFeasiblePricing_empty`:
    the idle route (`v = 0, t = 0, q = 0, p = 0`) is always feasible whenever `0 ≤ W^d, 0 ≤ L_{max}`
    and `τ^d ≤ W^d`.
- **Sequential Community-Elimination Heuristic**:
  - `Papers.arxiv_2207_11879.visitedCommunities`: $\mathcal{C}^s_\ell = \{ j \in C_s \mid \sum_i
    v_{ij}^{s\ell} = 1 \}$ (line 837).
  - `Papers.arxiv_2207_11879.remainingCommunities`: iterative update $C_s^{(k)} = C_s \setminus
    \bigcup_{\ell' < k} \mathcal{C}^s_{\ell'}$ (`\label{update_community_set}`, line 837).
  - `Papers.arxiv_2207_11879.remainingCommunities_antitone`: strict/weak nested shrinkage
    $C_s^{(k_2)} \subseteq C_s^{(k_1)}$ for $k_1 \le k_2$.
  - `Papers.arxiv_2207_11879.pairwise_disjoint_visitedCommunities`: when each subsequent pricing
    subproblem is restricted to `remainingCommunities`, the generated routes visit pairwise
    disjoint community sets (`Disjoint (visited k₁) (visited k₂)` for `k₁ ≠ k₂`).
  - `Papers.arxiv_2207_11879.card_remainingCommunities_strictMono`: whenever drone `k` visits at
    least one remaining community, `|remainingCommunities (k + 1)| < |remainingCommunities k|`,
    proving finite termination in at most `min(|C_s|, m^d)` steps.
  - `Papers.arxiv_2207_11879.pricing_subset_monotone`: restricting `activeComm' ⊆ activeComm`
    shrinks the feasible region, formalizing the paper's remark (line 841) that community
    elimination yields distinct columns at the expense of potentially higher reduced costs
    (higher route cost estimations).
- **Compiled-source discrepancy witnesses (Section 3.3)**:
  - `Papers.arxiv_2207_11879.exists_pricing_return_arc_missing_in_literal_RC`: documents that in
    the literal `RC_{sℓ}` display (line 799), the term `∑_{j ∈ C_s} ∑_{(i,j) ∈ E_s^d} v_{ij}
    \rho_{sℓ} \tau_{ij}^d` omits the return arc `(i, s)` to satellite `s` (whose duration enters
    `Π_{sp}^d` in `\label{time_for_truck}` and `\label{pricing_range}`), and also writes `ξ_{sj}`
    instead of `ξ_j`, causing a mismatch with the exact R-RMP column reduced cost whenever
    `ρ_{sℓ} ≠ 0` and `τ^d_{c, s} > 0`.

## Source correspondence

Corresponds to `Paper.tex`, Section 3.3
(`\label{subsec:pricing}`, Eq. `\label{pricing_subproblem}`, Eq. `\label{update_community_set}`,
lines 794--842).

## Formalization Notes

Documents (1) the omitted return-to-satellite arc in the `ρ_{sℓ}` duration term of `RC_{sℓ}`
(line 799) and subscript `ξ_{sj}` vs. `ξ_j`
(`exists_literalPricingReducedCost_ne_routeReducedCost`), (2) the summation index typo
`\sum_{(i,j) ∈ E_s^d} v_{sj}^{sℓ} ≤ 1` in `\label{pricing_at_most_one_route}` (line 809,
intended `\sum_{j : (s,j) ∈ E_s^d} v_{sj}^{sℓ} ≤ 1`,
`exists_literal_pricing_at_most_one_route_double_count`), and (3) the cyclic return-arc timing
wrap-around in `\label{pricing_timing1}`--`\label{pricing_timing2}`
(`not_feasible_pricing_return_under_literal_all_arc_timing`); see
`README.md#formalization-notes`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2207_11879

section PricingSubproblem

variable {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
variable {D : S → Type*}

/-- Decision variables `(v, t, q, p)` of the pricing subproblem `\label{pricing_subproblem}`
for a fixed satellite `s ∈ S` and drone `ℓ ∈ D_s` (Section 3.3, line 797). -/
@[ext]
structure PricingSolution (S C Ω : Type*) where
  /-- Binary arc traversal variable `v_{ij}^{sℓ} ∈ {0, 1}`. -/
  v : NetworkNode S C → NetworkNode S C → ℝ
  /-- Drone arrival time `t_j^{sℓ}` at node `j ∈ C_s ∪ {s}` (with `t_s = 0` at departure). -/
  t : NetworkNode S C → ℝ
  /-- Load `q_{ij}^{ωsℓ}` carried on arc `(i, j) ∈ E_s^d` under scenario `ω`. -/
  q : Ω → NetworkNode S C → NetworkNode S C → ℝ
  /-- Delivered quantity `p_c^{ωsℓ}` at community `c ∈ C` under scenario `ω`. -/
  p : Ω → C → ℝ

/-- Active drone arc subset induced by an active community set `activeComm ⊆ C_s`:
arcs in `E_s^d` whose endpoints lie in `{s} ∪ activeComm`. -/
def activeDroneArcs [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C) :
    Finset (NetworkNode S C × NetworkNode S C) :=
  (inst.droneArcs s).filter fun e ↦
    (e.1 = satNode s ∨ ∃ c ∈ activeComm, e.1 = commNode c) ∧
    (e.2 = satNode s ∨ ∃ c ∈ activeComm, e.2 = commNode c)

lemma activeDroneArcs_def [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C) :
    activeDroneArcs inst s activeComm =
      (inst.droneArcs s).filter fun e ↦
        (e.1 = satNode s ∨ ∃ c ∈ activeComm, e.1 = commNode c) ∧
        (e.2 = satNode s ∨ ∃ c ∈ activeComm, e.2 = commNode c) := rfl

@[simp, grind =]
lemma mem_activeDroneArcs_iff [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {s : S} {activeComm : Finset C}
    {e : NetworkNode S C × NetworkNode S C} :
    e ∈ activeDroneArcs inst s activeComm ↔
      e ∈ inst.droneArcs s ∧
        (e.1 = satNode s ∨ ∃ c ∈ activeComm, e.1 = commNode c) ∧
        (e.2 = satNode s ∨ ∃ c ∈ activeComm, e.2 = commNode c) := by
  simp [activeDroneArcs]

/-- Shrinking `activeComm` shrinks `activeDroneArcs`. -/
theorem activeDroneArcs_mono [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) {active₁ active₂ : Finset C} (hSub : active₁ ⊆ active₂) :
    activeDroneArcs inst s active₁ ⊆ activeDroneArcs inst s active₂ := by
  intro e he
  simp only [activeDroneArcs, Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_, ?_⟩
  · rcases he.2.1 with h1 | ⟨c, hc, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c, hSub hc, h1⟩
  · rcases he.2.2 with h2 | ⟨c, hc, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c, hSub hc, h2⟩

/-- In-degree sum `∑_{i : (i, j) ∈ E} v_{ij}` of a pricing solution at node `j`. -/
def pricingInDeg [DecidableEq S] [DecidableEq C]
    (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) (j : NetworkNode S C) : ℝ :=
  ∑ i : NetworkNode S C with (i, j) ∈ arcs, sol.v i j

lemma pricingInDeg_def [DecidableEq S] [DecidableEq C]
    (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) (j : NetworkNode S C) :
    pricingInDeg arcs sol j = ∑ i : NetworkNode S C with (i, j) ∈ arcs, sol.v i j := rfl

/-- Out-degree sum `∑_{k : (j, k) ∈ E} v_{jk}` of a pricing solution at node `j`. -/
def pricingOutDeg [DecidableEq S] [DecidableEq C]
    (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) (j : NetworkNode S C) : ℝ :=
  ∑ k : NetworkNode S C with (j, k) ∈ arcs, sol.v j k

lemma pricingOutDeg_def [DecidableEq S] [DecidableEq C]
    (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) (j : NetworkNode S C) :
    pricingOutDeg arcs sol j = ∑ k : NetworkNode S C with (j, k) ∈ arcs, sol.v j k := rfl

/-- Total route duration `Π_{sp}^d = ∑_{(i, j) ∈ E} v_{ij} τ^d_{ij}` of a pricing solution. -/
def pricingDuration
    (inst : Instance S C A) (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) : ℝ :=
  ∑ e ∈ arcs, sol.v e.1 e.2 * inst.droneTime e.1 e.2

lemma pricingDuration_def
    (inst : Instance S C A) (arcs : Finset (NetworkNode S C × NetworkNode S C))
    (sol : PricingSolution S C Ω) :
    pricingDuration inst arcs sol = ∑ e ∈ arcs, sol.v e.1 e.2 * inst.droneTime e.1 e.2 := rfl

/-- Feasibility predicate for the pricing subproblem `\label{pricing_subproblem}`
(Section 3.3, lines 801--831) for satellite `s ∈ S`, restricted to active community set
`activeComm ⊆ C_s` and active arc set `arcs = activeDroneArcs inst s activeComm`. -/
def IsFeasiblePricing [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (s : S)
    (activeComm : Finset C) (sol : PricingSolution S C Ω) : Prop :=
  let arcs := activeDroneArcs inst s activeComm
  -- (2b) `\label{pricing_range}`: flying range budget W^d
  (pricingDuration inst arcs sol ≤ inst.droneRange) ∧
  -- (2c) `\label{pricing_at_most_one_route}`: at most one tour departing satellite s
  (pricingOutDeg arcs sol (satNode s) ≤ 1) ∧
  -- (2d) `\label{pricing_at_most_one_community}`: each community visited at most once
  (∀ c ∈ activeComm, pricingInDeg arcs sol (commNode c) ≤ 1) ∧
  -- (2e) `\label{pricing_flow_preservation}`: flow preservation at every community
  (∀ c ∈ activeComm,
    pricingInDeg arcs sol (commNode c) - pricingOutDeg arcs sol (commNode c) = 0) ∧
  -- (2f)-(2g) `\label{pricing_timing1}`--`\label{pricing_timing2}`: big-M arrival timing on
  -- arcs entering communities (j ≠ s, avoiding cyclic wrap-around to t_s = 0; see
  -- README.md#formalization-notes)
  (∀ e ∈ arcs, e.2 ≠ satNode s →
    sol.t e.1 + inst.droneTime e.1 e.2 - inst.droneRange * (1 - sol.v e.1 e.2) ≤ sol.t e.2 ∧
    sol.t e.2 ≤ sol.t e.1 + inst.droneTime e.1 e.2 + inst.droneRange * (1 - sol.v e.1 e.2)) ∧
  -- (2h) `\label{pricing_max_quantity1}`: arc load bounded by L_max * v_{ij}
  (∀ ω ∈ scenarios, ∀ e ∈ arcs, sol.q ω e.1 e.2 ≤ sol.v e.1 e.2 * inst.maxLoad) ∧
  -- (2i) `\label{pricing_quantity_carried}`: load balance at every community
  (∀ ω ∈ scenarios, ∀ c ∈ activeComm,
    (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs, sol.q ω i (commNode c)) -
      (∑ k : NetworkNode S C with (commNode c, k) ∈ arcs, sol.q ω (commNode c) k) =
      sol.p ω c) ∧
  -- (2j) `\label{pricing_max_quantity2}`: total delivered quantity bounded by L_max
  (∀ ω ∈ scenarios, ∑ c ∈ activeComm, sol.p ω c ≤ inst.maxLoad) ∧
  -- (2k)-(2n) variable restrictions + zeroing off active set + departure time t_s = 0
  (∀ e ∈ arcs, IsBinary (sol.v e.1 e.2)) ∧
  (∀ e : NetworkNode S C × NetworkNode S C, e ∉ arcs → sol.v e.1 e.2 = 0) ∧
  sol.t (satNode s) = 0 ∧
  (∀ j : NetworkNode S C, 0 ≤ sol.t j) ∧
  (∀ (ω : Ω) (e : NetworkNode S C × NetworkNode S C), 0 ≤ sol.q ω e.1 e.2) ∧
  (∀ (ω : Ω) (c : C), 0 ≤ sol.p ω c) ∧
  (∀ (ω : Ω) (c : C), c ∉ activeComm → sol.p ω c = 0)

/-- Consistent column reduced cost `RC_{sℓ}` for the pricing subproblem (Section 3.3, line 799,
with the full route duration `pricingDuration` including the return arc to `s` and using `ξ_c`). -/
def pricingReducedCost [DecidableEq S] [DecidableEq C] (inst : Instance S C A)
    (scenarios : Finset Ω) (duals : MainDualVars S C Ω D) (s : S) (l : D s)
    (activeComm : Finset C) (sol : PricingSolution S C Ω) : ℝ :=
  -duals.theta s - duals.phi s l -
    duals.rho s l * pricingDuration inst (activeDroneArcs inst s activeComm) sol -
    (∑ c ∈ activeComm,
      duals.xi c * pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c)) -
    (∑ c ∈ activeComm,
      duals.alpha s c *
        (sol.t (commNode c) +
          inst.bigM * pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c))) -
    (∑ ω ∈ scenarios, ∑ c ∈ activeComm, duals.beta ω c * sol.p ω c)

lemma pricingReducedCost_def [DecidableEq S] [DecidableEq C] (inst : Instance S C A)
    (scenarios : Finset Ω) (duals : MainDualVars S C Ω D) (s : S) (l : D s)
    (activeComm : Finset C) (sol : PricingSolution S C Ω) :
    pricingReducedCost inst scenarios duals s l activeComm sol =
      -duals.theta s - duals.phi s l -
        duals.rho s l * pricingDuration inst (activeDroneArcs inst s activeComm) sol -
        (∑ c ∈ activeComm,
          duals.xi c * pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c)) -
        (∑ c ∈ activeComm,
          duals.alpha s c * (sol.t (commNode c) +
            inst.bigM * pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c))) -
        (∑ ω ∈ scenarios, ∑ c ∈ activeComm, duals.beta ω c * sol.p ω c) := rfl

/-- Literal reduced-cost expression as printed on line 799 of `Paper.tex`, where the `ρ_{sℓ}`
duration term sums only over arcs `(i, j) ∈ E_s^d` entering communities `j ∈ C_s` (omitting the
return arc `(i, s)` to the satellite). -/
def literalPricingReducedCost [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (duals : MainDualVars S C Ω D)
    (s : S) (l : D s) (activeComm : Finset C) (sol : PricingSolution S C Ω) : ℝ :=
  -duals.theta s - duals.phi s l -
    (∑ c ∈ activeComm, ∑ i : NetworkNode S C with
        (i, commNode c) ∈ activeDroneArcs inst s activeComm,
      sol.v i (commNode c) * (duals.xi c + duals.rho s l * inst.droneTime i (commNode c))) -
    (∑ c ∈ activeComm,
      duals.alpha s c *
        (sol.t (commNode c) +
          inst.bigM * pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c))) -
    (∑ ω ∈ scenarios, ∑ c ∈ activeComm, duals.beta ω c * sol.p ω c)

/-- Extract a `DroneRoute C Ω` column for R-RMP from a feasible pricing solution `sol` on
satellite `s` and active community set `activeComm`. -/
noncomputable def PricingSolution.toDroneRoute [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C)
    (sol : PricingSolution S C Ω) : DroneRoute C Ω where
  visits c := decide (c ∈ activeComm ∧
    pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = 1)
  duration := pricingDuration inst (activeDroneArcs inst s activeComm) sol
  visitTime c := sol.t (commNode c)
  delivery ω c := sol.p ω c

@[simp]
lemma PricingSolution.toDroneRoute_visits [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C)
    (sol : PricingSolution S C Ω) (c : C) :
    (sol.toDroneRoute inst s activeComm).visits c =
      decide (c ∈ activeComm ∧
        pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = 1) := rfl

@[simp]
lemma PricingSolution.toDroneRoute_duration [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C)
    (sol : PricingSolution S C Ω) :
    (sol.toDroneRoute inst s activeComm).duration =
      pricingDuration inst (activeDroneArcs inst s activeComm) sol := rfl

@[simp]
lemma PricingSolution.toDroneRoute_visitTime [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C)
    (sol : PricingSolution S C Ω) (c : C) :
    (sol.toDroneRoute inst s activeComm).visitTime c = sol.t (commNode c) := rfl

@[simp]
lemma PricingSolution.toDroneRoute_delivery [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C)
    (sol : PricingSolution S C Ω) (ω : Ω) (c : C) :
    (sol.toDroneRoute inst s activeComm).delivery ω c = sol.p ω c := rfl

/-- For any feasible pricing solution, the in-degree at every `c ∈ activeComm` is binary
(`0` or `1`). -/
theorem IsFeasiblePricing.pricingInDeg_isBinary [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S} {activeComm : Finset C}
    {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s activeComm sol) {c : C} (hc : c ∈ activeComm) :
    IsBinary (pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c)) := by
  have hLe : pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) ≤ 1 := h.2.2.1 c hc
  have hBin : ∀ i : NetworkNode S C, (i, commNode c) ∈ activeDroneArcs inst s activeComm →
      IsBinary (sol.v i (commNode c)) :=
    fun i hi ↦ h.2.2.2.2.2.2.2.2.1 (i, commNode c) hi
  have hNat : ∃ n : ℕ, pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = n := by
    unfold pricingInDeg
    have : ∀ (F : Finset (NetworkNode S C)),
        (∀ i ∈ F, IsBinary (sol.v i (commNode c))) →
        ∃ n : ℕ, ∑ i ∈ F, sol.v i (commNode c) = n := by
      intro F
      induction F using Finset.induction with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert a F' ha ih =>
        intro hF
        obtain ⟨n, hn⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
        rw [Finset.sum_insert ha, hn]
        rcases hF a (Finset.mem_insert_self a F') with h0 | h1
        · exact ⟨n, by rw [h0, zero_add]⟩
        · exact ⟨n + 1, by rw [h1]; push_cast; ring⟩
    exact this _ fun i hi ↦ hBin i (Finset.mem_filter.mp hi).2
  obtain ⟨n, hn⟩ := hNat
  rw [hn] at hLe ⊢
  have hnLe : n ≤ 1 := by exact_mod_cast hLe
  interval_cases n
  · simp
  · simp

/-- For a feasible pricing solution, the extracted `DroneRoute` has `visitInd c = pricingInDeg`
for every `c ∈ activeComm`, and `0` for `c ∉ activeComm`. -/
theorem IsFeasiblePricing.toDroneRoute_visitInd [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S} {activeComm : Finset C}
    {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s activeComm sol) (c : C) :
    (sol.toDroneRoute inst s activeComm).visitInd c =
      if c ∈ activeComm then
        pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c)
      else 0 := by
  by_cases hc : c ∈ activeComm
  · simp only [hc, ↓reduceIte]
    rcases h.pricingInDeg_isBinary hc with h0 | h1
    · rw [h0]
      refine DroneRoute.visitInd_of_false ?_
      simp [PricingSolution.toDroneRoute, hc, h0]
    · rw [h1]
      refine DroneRoute.visitInd_of_true ?_
      simp [PricingSolution.toDroneRoute, hc, h1]
  · simp only [hc, ↓reduceIte]
    refine DroneRoute.visitInd_of_false ?_
    simp [PricingSolution.toDroneRoute, hc]

/-- Exact reduced-cost consistency theorem: when `activeComm = inst.reachComm s` (the full
reachable community set at satellite `s`), `pricingReducedCost` of any feasible pricing solution
`sol` equals `routeReducedCost` of its extracted R-RMP column `sol.toDroneRoute`. -/
theorem IsFeasiblePricing.routeReducedCost_toDroneRoute_eq [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {duals : MainDualVars S C Ω D}
    {s : S} {l : D s} {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s (inst.reachComm s) sol) :
    routeReducedCost inst scenarios duals s l (sol.toDroneRoute inst s (inst.reachComm s)) =
      pricingReducedCost inst scenarios duals s l (inst.reachComm s) sol := by
  rw [routeReducedCost_def, pricingReducedCost_def]
  have hVisit : ∀ c ∈ inst.reachComm s,
      (sol.toDroneRoute inst s (inst.reachComm s)).visitInd c =
        pricingInDeg (activeDroneArcs inst s (inst.reachComm s)) sol (commNode c) := by
    intro c hc
    rw [h.toDroneRoute_visitInd c]
    simp [hc]
  have hSum1 :
      (∑ c ∈ inst.reachComm s,
        duals.xi c * (sol.toDroneRoute inst s (inst.reachComm s)).visitInd c) =
      ∑ c ∈ inst.reachComm s,
        duals.xi c * pricingInDeg (activeDroneArcs inst s (inst.reachComm s)) sol (commNode c) :=
    Finset.sum_congr rfl fun c hc ↦ by rw [hVisit c hc]
  have hSum2 :
      (∑ c ∈ inst.reachComm s, duals.alpha s c *
        ((sol.toDroneRoute inst s (inst.reachComm s)).visitTime c +
          inst.bigM * (sol.toDroneRoute inst s (inst.reachComm s)).visitInd c)) =
      ∑ c ∈ inst.reachComm s, duals.alpha s c *
        (sol.t (commNode c) +
          inst.bigM * pricingInDeg (activeDroneArcs inst s (inst.reachComm s)) sol (commNode c)) :=
    Finset.sum_congr rfl fun c hc ↦ by
      rw [hVisit c hc]
      rfl
  rw [hSum1, hSum2]
  rfl

/-- Along any traversed drone arc `(i, j)` entering a community (`j ≠ satNode s`, `v_{ij} = 1`),
constraints `\label{pricing_timing1}` and `\label{pricing_timing2}` force exact arrival time
`t_j = t_i + τ_{ij}^d`. -/
theorem IsFeasiblePricing.timing_eq_of_arc_used [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S} {activeComm : Finset C}
    {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s activeComm sol)
    {e : NetworkNode S C × NetworkNode S C} (he : e ∈ activeDroneArcs inst s activeComm)
    (hNeSat : e.2 ≠ satNode s)
    (hv : sol.v e.1 e.2 = 1) :
    sol.t e.2 = sol.t e.1 + inst.droneTime e.1 e.2 := by
  have hTime := h.2.2.2.2.1 e he hNeSat
  have h1 : sol.t e.1 + inst.droneTime e.1 e.2 - inst.droneRange * (1 - sol.v e.1 e.2) ≤
      sol.t e.2 := hTime.1
  have h2 : sol.t e.2 ≤
      sol.t e.1 + inst.droneTime e.1 e.2 + inst.droneRange * (1 - sol.v e.1 e.2) := hTime.2
  rw [hv] at h1 h2
  linarith

/-- If a community `c ∈ activeComm` is not visited (`pricingInDeg = 0`) and `0 ≤ L_{max}`, then
every incoming arc carries zero load and the delivered quantity `p_c^{ωsℓ}` is `0`. -/
theorem IsFeasiblePricing.delivery_eq_zero_of_unvisited [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S} {activeComm : Finset C}
    {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s activeComm sol)
    {ω : Ω} (hω : ω ∈ scenarios) {c : C} (hc : c ∈ activeComm)
    (hUnvis : pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = 0) :
    sol.p ω c = 0 := by
  let arcs := activeDroneArcs inst s activeComm
  have hBal := h.2.2.2.2.2.2.1 ω hω c hc
  have hInSumLe :
      (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs, sol.q ω i (commNode c)) ≤
      (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs, sol.v i (commNode c) * inst.maxLoad) :=
    Finset.sum_le_sum fun i hi ↦ h.2.2.2.2.2.1 ω hω (i, commNode c) (Finset.mem_filter.mp hi).2
  have hInZero :
      (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs, sol.v i (commNode c) * inst.maxLoad) =
        0 := by
    rw [← Finset.sum_mul]
    have hDeg : (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs, sol.v i (commNode c)) = 0 :=
      hUnvis
    rw [hDeg, zero_mul]
  have hOutNonneg :
      0 ≤ ∑ k : NetworkNode S C with (commNode c, k) ∈ arcs, sol.q ω (commNode c) k :=
    Finset.sum_nonneg fun k _ ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.1 ω (commNode c, k)
  have hPnonneg : 0 ≤ sol.p ω c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω c
  linarith

/-- Flow conservation at satellite `s`: summing `\label{pricing_flow_preservation}` over all
`c ∈ activeComm` implies `pricingOutDeg arcs sol (satNode s) = pricingInDeg arcs sol (satNode s)`,
i.e., any drone leaving satellite `s` must return to `s`. -/
theorem IsFeasiblePricing.outDeg_eq_inDeg_at_sat [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S} {activeComm : Finset C}
    {sol : PricingSolution S C Ω}
    (h : IsFeasiblePricing inst scenarios s activeComm sol) :
    pricingOutDeg (activeDroneArcs inst s activeComm) sol (satNode s) =
      pricingInDeg (activeDroneArcs inst s activeComm) sol (satNode s) := by
  let arcs := activeDroneArcs inst s activeComm
  let nodes : Finset (NetworkNode S C) := insert (satNode s) (activeComm.image commNode)
  have hArcEndpoints : ∀ e ∈ arcs, e.1 ∈ nodes ∧ e.2 ∈ nodes := by
    intro e he
    have hf := (Finset.mem_filter.mp he).2
    constructor
    · rcases hf.1 with h1 | ⟨c, hc, h1⟩
      · rw [h1]; exact Finset.mem_insert_self _ _
      · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)
    · rcases hf.2 with h2 | ⟨c, hc, h2⟩
      · rw [h2]; exact Finset.mem_insert_self _ _
      · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)
  have hSumOut : ∑ u ∈ nodes, pricingOutDeg arcs sol u = ∑ e ∈ arcs, sol.v e.1 e.2 := by
    have h1 : ∀ u ∈ nodes,
        pricingOutDeg arcs sol u = ∑ e ∈ arcs with e.1 = u, sol.v e.1 e.2 := by
      intro u _
      unfold pricingOutDeg
      refine Finset.sum_nbij (fun k ↦ (u, k)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [hk]
      · intro k₁ _ k₂ _ hEq; exact (Prod.mk.inj hEq).2
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter] at he
        refine ⟨e.2, ?_, Prod.ext he.2.symm rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← he.2]
        exact he.1
      · intro _ _; rfl
    rw [Finset.sum_congr rfl h1,
      ← Finset.sum_fiberwise_of_maps_to (fun e he ↦ (hArcEndpoints e he).1)]
  have hSumIn : ∑ v ∈ nodes, pricingInDeg arcs sol v = ∑ e ∈ arcs, sol.v e.1 e.2 := by
    have h1 : ∀ v ∈ nodes,
        pricingInDeg arcs sol v = ∑ e ∈ arcs with e.2 = v, sol.v e.1 e.2 := by
      intro v _
      unfold pricingInDeg
      refine Finset.sum_nbij (fun i ↦ (i, v)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · intro i₁ _ i₂ _ hEq; exact (Prod.mk.inj hEq).1
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter] at he
        refine ⟨e.1, ?_, Prod.ext rfl he.2.symm⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← he.2]
        exact he.1
      · intro _ _; rfl
    rw [Finset.sum_congr rfl h1,
      ← Finset.sum_fiberwise_of_maps_to (fun e he ↦ (hArcEndpoints e he).2)]
  have hSatNotMem : satNode s ∉ activeComm.image (commNode (S := S)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    exact satNode_ne_commNode s c hc.symm
  have hCommEq :
      ∑ u ∈ activeComm.image (commNode (S := S)), pricingOutDeg arcs sol u =
      ∑ u ∈ activeComm.image (commNode (S := S)), pricingInDeg arcs sol u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    have hFlow := h.2.2.2.1 c hc
    linarith
  have hTot : ∑ u ∈ nodes, pricingOutDeg arcs sol u = ∑ u ∈ nodes, pricingInDeg arcs sol u :=
    hSumOut.trans hSumIn.symm
  rw [Finset.sum_insert hSatNotMem, Finset.sum_insert hSatNotMem, hCommEq] at hTot
  linarith

/-- Trivial idle pricing solution (`v = 0, t = 0, q = 0, p = 0`), corresponding to not deploying
drone `ℓ`. -/
def emptyPricingSolution : PricingSolution S C Ω where
  v := fun _ _ ↦ 0
  t := fun _ ↦ 0
  q := fun _ _ _ ↦ 0
  p := fun _ _ ↦ 0

/-- The idle pricing solution is always feasible whenever `0 ≤ W^d`, `0 ≤ L_{max}`, and every
drone arc entering a community satisfies `-W^d ≤ τ^d_{ij} ≤ W^d`. -/
theorem isFeasiblePricing_empty [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (s : S) (activeComm : Finset C)
    (hW : 0 ≤ inst.droneRange) (hL : 0 ≤ inst.maxLoad)
    (hTime : ∀ e ∈ activeDroneArcs inst s activeComm, e.2 ≠ satNode s →
      -inst.droneRange ≤ inst.droneTime e.1 e.2 ∧ inst.droneTime e.1 e.2 ≤ inst.droneRange) :
    IsFeasiblePricing inst scenarios s activeComm
      (emptyPricingSolution (S := S) (C := C) (Ω := Ω)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ isBinary_zero, fun _ _ ↦ rfl, rfl,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩
  · simpa [pricingDuration, emptyPricingSolution] using hW
  · simp [pricingOutDeg, emptyPricingSolution]
  · intro c _; simp [pricingInDeg, emptyPricingSolution]
  · intro c _; simp [pricingInDeg, pricingOutDeg, emptyPricingSolution]
  · intro e he hNe
    have hT := hTime e he hNe
    simp only [emptyPricingSolution, sub_zero, mul_one, zero_add]
    exact ⟨by linarith, by linarith⟩
  · intro _ _ _ _; simp [emptyPricingSolution]
  · intro _ _ _ _; simp [emptyPricingSolution]
  · intro _ _; simpa [emptyPricingSolution] using hL

/-- Restriction monotonicity: every pricing solution feasible on a smaller active community set
`active₁ ⊆ active₂` (with `active₁`-supported arcs) is also feasible on `active₂`.
This formalizes the remark on line 841 that eliminating communities accelerates pricing at the
expense of potentially higher reduced cost (narrower feasible set). -/
theorem IsFeasiblePricing.mono_activeComm [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {s : S}
    {active₁ active₂ : Finset C} (hSub : active₁ ⊆ active₂)
    {sol : PricingSolution S C Ω}
    (hTime : ∀ e ∈ activeDroneArcs inst s active₂,
      e ∉ activeDroneArcs inst s active₁ → e.2 ≠ satNode s →
        sol.t e.1 + inst.droneTime e.1 e.2 - inst.droneRange ≤ sol.t e.2 ∧
        sol.t e.2 ≤ sol.t e.1 + inst.droneTime e.1 e.2 + inst.droneRange)
    (hQzero : ∀ ω ∈ scenarios, ∀ e ∈ activeDroneArcs inst s active₂,
      e ∉ activeDroneArcs inst s active₁ → sol.q ω e.1 e.2 = 0)
    (h : IsFeasiblePricing inst scenarios s active₁ sol) :
    IsFeasiblePricing inst scenarios s active₂ sol := by
  let arcs₁ := activeDroneArcs inst s active₁
  let arcs₂ := activeDroneArcs inst s active₂
  have hArcSub : arcs₁ ⊆ arcs₂ := activeDroneArcs_mono inst s hSub
  have hVzero : ∀ e, e ∉ arcs₁ → sol.v e.1 e.2 = 0 := h.2.2.2.2.2.2.2.2.2.1
  have hInEq : ∀ u : NetworkNode S C, pricingInDeg arcs₂ sol u = pricingInDeg arcs₁ sol u := by
    intro u
    unfold pricingInDeg
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hArcSub hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hni
      exact hVzero (i, u) hni
  have hOutEq : ∀ u : NetworkNode S C, pricingOutDeg arcs₂ sol u = pricingOutDeg arcs₁ sol u := by
    intro u
    unfold pricingOutDeg
    symm
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hArcSub hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnk
      exact hVzero (u, k) hnk
  have hDurEq : pricingDuration inst arcs₂ sol = pricingDuration inst arcs₁ sol := by
    unfold pricingDuration
    symm
    refine Finset.sum_subset hArcSub fun e _ hne ↦ by rw [hVzero e hne, zero_mul]
  have hInZeroOff : ∀ c ∉ active₁, pricingInDeg arcs₁ sol (commNode c) = 0 := by
    intro c hc
    unfold pricingInDeg
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmem := (Finset.mem_filter.mp hi).2
    have hend := (Finset.mem_filter.mp hmem).2.2
    rcases hend with hSat | ⟨c', hc', hEq⟩
    · exact absurd hSat.symm (satNode_ne_commNode s c)
    · have : c = c' := commNode_injective hEq
      exact absurd (this ▸ hc') hc
  have hOutZeroOff : ∀ c ∉ active₁, pricingOutDeg arcs₁ sol (commNode c) = 0 := by
    intro c hc
    unfold pricingOutDeg
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmem := (Finset.mem_filter.mp hk).2
    have hend := (Finset.mem_filter.mp hmem).2.1
    rcases hend with hSat | ⟨c', hc', hEq⟩
    · exact absurd hSat.symm (satNode_ne_commNode s c)
    · have : c = c' := commNode_injective hEq
      exact absurd (this ▸ hc') hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun ω c hc ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ω c (fun hc1 ↦ hc (hSub hc1))⟩
  · rw [hDurEq]; exact h.1
  · rw [hOutEq]; exact h.2.1
  · intro c hc2
    rw [hInEq]
    by_cases hc1 : c ∈ active₁
    · exact h.2.2.1 c hc1
    · rw [hInZeroOff c hc1]; norm_num
  · intro c hc2
    rw [hInEq, hOutEq]
    by_cases hc1 : c ∈ active₁
    · exact h.2.2.2.1 c hc1
    · rw [hInZeroOff c hc1, hOutZeroOff c hc1, sub_self]
  · intro e he2 hNeSat
    by_cases he1 : e ∈ arcs₁
    · exact h.2.2.2.2.1 e he1 hNeSat
    · have hv0 : sol.v e.1 e.2 = 0 := hVzero e he1
      rw [hv0, sub_zero, mul_one]
      exact hTime e he2 he1 hNeSat
  · intro ω hω e he2
    by_cases he1 : e ∈ arcs₁
    · exact h.2.2.2.2.2.1 ω hω e he1
    · rw [hQzero ω hω e he2 he1, hVzero e he1, zero_mul]
  · intro ω hω c hc2
    by_cases hc1 : c ∈ active₁
    · have hInQ :
          (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs₂, sol.q ω i (commNode c)) =
          ∑ i : NetworkNode S C with (i, commNode c) ∈ arcs₁, sol.q ω i (commNode c) := by
        symm
        refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hArcSub hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
          exact hQzero ω hω (i, commNode c) hi hni
      have hOutQ :
          (∑ k : NetworkNode S C with (commNode c, k) ∈ arcs₂, sol.q ω (commNode c) k) =
          ∑ k : NetworkNode S C with (commNode c, k) ∈ arcs₁, sol.q ω (commNode c) k := by
        symm
        refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hArcSub hk
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnk
          exact hQzero ω hω (commNode c, k) hk hnk
      rw [hInQ, hOutQ]
      exact h.2.2.2.2.2.2.1 ω hω c hc1
    · have hP0 : sol.p ω c = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ω c hc1
      have hInQ0 :
          (∑ i : NetworkNode S C with (i, commNode c) ∈ arcs₂, sol.q ω i (commNode c)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hmem2 := (Finset.mem_filter.mp hi).2
        refine hQzero ω hω (i, commNode c) hmem2 fun hmem1 ↦ ?_
        have hend := (Finset.mem_filter.mp hmem1).2.2
        rcases hend with hSat | ⟨c', hc', hEq⟩
        · exact satNode_ne_commNode s c hSat.symm
        · exact hc1 (commNode_injective hEq ▸ hc')
      have hOutQ0 :
          (∑ k : NetworkNode S C with (commNode c, k) ∈ arcs₂, sol.q ω (commNode c) k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hmem2 := (Finset.mem_filter.mp hk).2
        refine hQzero ω hω (commNode c, k) hmem2 fun hmem1 ↦ ?_
        have hend := (Finset.mem_filter.mp hmem1).2.1
        rcases hend with hSat | ⟨c', hc', hEq⟩
        · exact satNode_ne_commNode s c hSat.symm
        · exact hc1 (commNode_injective hEq ▸ hc')
      rw [hInQ0, hOutQ0, hP0, sub_self]
  · intro ω hω
    have hSumEq : ∑ c ∈ active₂, sol.p ω c = ∑ c ∈ active₁, sol.p ω c := by
      symm
      exact Finset.sum_subset hSub fun c _ hc1 ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ω c hc1
    rw [hSumEq]
    exact h.2.2.2.2.2.2.2.1 ω hω
  · intro e he2
    by_cases he1 : e ∈ arcs₁
    · exact h.2.2.2.2.2.2.2.2.1 e he1
    · rw [hVzero e he1]; exact isBinary_zero
  · intro e hne2
    exact hVzero e fun h1 ↦ hne2 (hArcSub h1)

/-! ### Sequential Community-Elimination Heuristic (Eq. `\label{update_community_set}`) -/

/-- Set of communities $\mathcal{C}^s_\ell = \{ j \in \mathrm{activeComm} \mid \sum_i v_{ij}^{s\ell}
= 1 \}$ visited by pricing solution `sol` (Section 3.3, line 837). -/
noncomputable def visitedCommunities [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (s : S) (activeComm : Finset C) (sol : PricingSolution S C Ω) :
    Finset C :=
  @Finset.filter C
    (fun c ↦ pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = 1)
    (Classical.decPred _) activeComm

@[simp, grind =]
lemma mem_visitedCommunities_iff [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {s : S} {activeComm : Finset C} {sol : PricingSolution S C Ω} {c : C} :
    c ∈ visitedCommunities inst s activeComm sol ↔
      c ∈ activeComm ∧ pricingInDeg (activeDroneArcs inst s activeComm) sol (commNode c) = 1 := by
  simp [visitedCommunities]

end PricingSubproblem

section CommunityElimination

variable {C : Type*} [DecidableEq C]

/-- Remaining candidate communities after removing the sets `visited 0, ..., visited (k - 1)`
generated by earlier drones `ℓ' < k` at satellite `s` (Eq. `\label{update_community_set}`,
line 837): `C_s^{(k)} = C_s \ ⋃_{ℓ' < k} C_s^{ℓ'}`. -/
def remainingCommunities (baseComm : Finset C) (visited : ℕ → Finset C) (k : ℕ) :
    Finset C :=
  baseComm \ (Finset.range k).biUnion visited

lemma remainingCommunities_def (baseComm : Finset C) (visited : ℕ → Finset C)
    (k : ℕ) :
    remainingCommunities baseComm visited k = baseComm \ (Finset.range k).biUnion visited := rfl

@[simp, grind =]
lemma remainingCommunities_zero (baseComm : Finset C) (visited : ℕ → Finset C) :
    remainingCommunities baseComm visited 0 = baseComm := by
  simp [remainingCommunities]

/-- Recursive one-step form of `\label{update_community_set}`:
`remainingCommunities base visited (k + 1) = remainingCommunities base visited k \ visited k`. -/
theorem remainingCommunities_succ (baseComm : Finset C) (visited : ℕ → Finset C)
    (k : ℕ) :
    remainingCommunities baseComm visited (k + 1) =
      remainingCommunities baseComm visited k \ visited k := by
  ext c
  simp only [remainingCommunities, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨hb, hnot⟩
    refine ⟨⟨hb, fun ⟨j, hj, hcj⟩ ↦ hnot ⟨j, Nat.le_of_lt hj, hcj⟩⟩,
      fun hck ↦ hnot ⟨k, le_rfl, hck⟩⟩
  · rintro ⟨⟨hb, hnot⟩, hnotk⟩
    refine ⟨hb, fun ⟨j, hj, hcj⟩ ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact hnotk hcj
    · exact hnot ⟨j, hlt, hcj⟩

/-- Monotonicity (antitonicity) of `remainingCommunities`: for `k₁ ≤ k₂`,
`remainingCommunities base visited k₂ ⊆ remainingCommunities base visited k₁`. -/
theorem remainingCommunities_antitone (baseComm : Finset C)
    (visited : ℕ → Finset C) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    remainingCommunities baseComm visited k₂ ⊆ remainingCommunities baseComm visited k₁ := by
  intro c hc
  simp only [remainingCommunities, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range] at hc ⊢
  exact ⟨hc.1, fun ⟨j, hj, hcj⟩ ↦ hc.2 ⟨j, lt_of_lt_of_le hj h, hcj⟩⟩

/-- Disjointness guarantee of the community-elimination heuristic (Section 3.3, lines 835--841):
whenever each drone `k` only visits communities in `remainingCommunities base visited k`,
the visited community sets `visited k₁` and `visited k₂` are pairwise disjoint for `k₁ ≠ k₂`. -/
theorem pairwise_disjoint_visitedCommunities
    (baseComm : Finset C) (visited : ℕ → Finset C)
    (hSub : ∀ k : ℕ, visited k ⊆ remainingCommunities baseComm visited k)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (visited k₁) (visited k₂) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 := hSub k₂ hc2
    simp only [remainingCommunities, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range] at h2
    exact h2.2 ⟨k₁, hlt, hc1⟩
  · have h1 := hSub k₁ hc1
    simp only [remainingCommunities, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range] at h1
    exact h1.2 ⟨k₂, hgt, hc2⟩

/-- Exact cardinality drop at each step of `\label{update_community_set}`: whenever
`visited k ⊆ remainingCommunities base visited k`,
`|remainingCommunities base visited (k + 1)| + |visited k| = |remainingCommunities base k|`. -/
theorem card_remainingCommunities_succ_add
    (baseComm : Finset C) (visited : ℕ → Finset C) (k : ℕ)
    (hSub : visited k ⊆ remainingCommunities baseComm visited k) :
    (remainingCommunities baseComm visited (k + 1)).card + (visited k).card =
      (remainingCommunities baseComm visited k).card := by
  rw [remainingCommunities_succ]
  exact Finset.card_sdiff_add_card_eq_card hSub

/-- Strict cardinality decrease and finite termination bound: if `visited k` is nonempty at
step `k`, then `|remainingCommunities (k + 1)| < |remainingCommunities k|`. Consequently, if
every step before `K` visits at least one community, then `K ≤ |baseComm|`. -/
theorem card_remainingCommunities_bound
    (baseComm : Finset C) (visited : ℕ → Finset C)
    (hSub : ∀ k : ℕ, visited k ⊆ remainingCommunities baseComm visited k)
    (K : ℕ) (hNonempty : ∀ k < K, (visited k).Nonempty) :
    K ≤ baseComm.card := by
  have hDrop : ∀ m ≤ K, (remainingCommunities baseComm visited m).card + m ≤ baseComm.card := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmLt : m < K := Nat.lt_of_succ_le hm
      have hStep := card_remainingCommunities_succ_add baseComm visited m (hSub m)
      have hPos : 1 ≤ (visited m).card := Finset.card_pos.mpr (hNonempty m hmLt)
      have hPrev := ih (Nat.le_of_succ_le hm)
      omega
  have hK := hDrop K le_rfl
  omega

end CommunityElimination

/-! ### Compiled-Source Erratum Witnesses for Section 3.3 (`RC_{sℓ}` and Cyclic Return Timing) -/

section PricingErrata

/-- Counterexample demonstrating that the literal `RC_{sℓ}` expression on line 799 of `Paper.tex`
(which multiplies `ρ_{sℓ} τ_{ij}^d` only over arcs entering `j ∈ C_s`, omitting the return arc
`(j, s)` back to satellite `s`) disagrees with the exact R-RMP column reduced cost
`routeReducedCost` on a non-degenerate feasible 1-community drone tour `s → c → s` whenever
`ρ_{sℓ} ≠ 0` and `τ^d_{c, s} > 0`. -/
theorem exists_literalPricingReducedCost_ne_routeReducedCost :
    ∃ (inst : Instance Unit Unit Unit) (duals : MainDualVars Unit Unit Unit (fun _ ↦ Unit))
      (sol : PricingSolution Unit Unit Unit),
      inst.HasNonnegParams ∧
      inst.IsCoveringSatellites ∧
      inst.IsRegionPartition ∧
      IsFeasiblePricing inst {()} () Finset.univ sol ∧
      literalPricingReducedCost inst {()} duals () () Finset.univ sol ≠
        routeReducedCost inst {()} duals () () (sol.toDroneRoute inst () Finset.univ) := by
  let inst : Instance Unit Unit Unit :=
    { truckArcs := {(depotNode, satNode ()), (satNode (), depotNode)}
      truckTime := fun _ _ ↦ 1
      reachComm := fun _ ↦ Finset.univ
      droneArcs := fun _ ↦ {(satNode (), commNode ()), (commNode (), satNode ())}
      droneTime := fun _ _ ↦ 2
      maxTrucks := 1
      maxDronesPerTruck := 1
      droneRange := 10
      maxLoad := 10
      bigM := 100
      delayCost := fun _ ↦ 1
      unreachedCost := fun _ ↦ 10000
      shortageCost := fun _ ↦ 10
      nominalDemand := fun _ ↦ 5
      devDemand := fun _ ↦ 2
      regionComm := fun _ ↦ Finset.univ
      globalBudget := 1
      regionBudget := fun _ ↦ 1 }
  let duals : MainDualVars Unit Unit Unit (fun _ ↦ Unit) :=
    { theta := fun _ ↦ 0
      phi := fun _ _ ↦ 0
      rho := fun _ _ ↦ -1
      xi := fun _ ↦ 0
      alpha := fun _ _ ↦ 0
      beta := fun _ _ ↦ 0 }
  let sol : PricingSolution Unit Unit Unit :=
    { v := fun u v ↦
        if (u = satNode () ∧ v = commNode ()) ∨ (u = commNode () ∧ v = satNode ()) then 1 else 0
      t := fun u ↦ if u = commNode () then 2 else 0
      q := fun _ u v ↦ if u = satNode () ∧ v = commNode () then 5 else 0
      p := fun _ _ ↦ 5 }
  have hArcs : activeDroneArcs inst () Finset.univ =
      {(satNode (), commNode ()), (commNode (), satNode ())} := by
    ext e
    rw [mem_activeDroneArcs_iff]
    simp only [inst, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inr ⟨(), rfl⟩⟩
    · exact ⟨Or.inr ⟨(), rfl⟩, Or.inl rfl⟩
  have hNePair : ((satNode () : NetworkNode Unit Unit), (commNode () : NetworkNode Unit Unit)) ≠
      (commNode (), satNode ()) := fun h ↦ satNode_ne_commNode () () (Prod.mk.inj h).1
  have hFiltInComm : (Finset.univ.filter fun i : NetworkNode Unit Unit ↦
      (i, commNode ()) ∈ activeDroneArcs inst () Finset.univ) = {satNode ()} := by
    rw [hArcs]
    ext i
    rcases i with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp
  have hFiltOutComm : (Finset.univ.filter fun k : NetworkNode Unit Unit ↦
      (commNode (), k) ∈ activeDroneArcs inst () Finset.univ) = {satNode ()} := by
    rw [hArcs]
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp
  have hFiltOutSat : (Finset.univ.filter fun k : NetworkNode Unit Unit ↦
      (satNode (), k) ∈ activeDroneArcs inst () Finset.univ) = {commNode ()} := by
    rw [hArcs]
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [satNode_ne_commNode]
  have hInComm : pricingInDeg (activeDroneArcs inst () Finset.univ) sol (commNode ()) = 1 := by
    rw [pricingInDeg_def, hFiltInComm, Finset.sum_singleton]
    simp [sol]
  have hOutComm : pricingOutDeg (activeDroneArcs inst () Finset.univ) sol (commNode ()) = 1 := by
    rw [pricingOutDeg_def, hFiltOutComm, Finset.sum_singleton]
    simp [sol]
  have hOutSat : pricingOutDeg (activeDroneArcs inst () Finset.univ) sol (satNode ()) = 1 := by
    rw [pricingOutDeg_def, hFiltOutSat, Finset.sum_singleton]
    simp [sol]
  have hDur : pricingDuration inst (activeDroneArcs inst () Finset.univ) sol = 4 := by
    rw [pricingDuration_def, hArcs, Finset.sum_pair hNePair]
    simp [sol, inst]
    norm_num
  have hFeas : IsFeasiblePricing inst {()} () Finset.univ sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hDur]; norm_num [inst]
    · rw [hOutSat]
    · intro c _; cases c; rw [hInComm]
    · intro c _; cases c; rw [hInComm, hOutComm, sub_self]
    · intro e he hNeSat
      rw [hArcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [sol, inst]
      · exact absurd rfl hNeSat
    · intro ω _ e he
      rw [hArcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [sol, inst]; norm_num
      · simp [sol, inst]
    · intro ω _ c _
      cases c
      rw [hFiltInComm, hFiltOutComm, Finset.sum_singleton, Finset.sum_singleton]
      simp [sol]
    · intro ω _
      simp [sol, inst]
      norm_num
    · intro e he
      rw [hArcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [sol]
    · intro e he
      rw [hArcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      have h1 : ¬ (e.1 = satNode () ∧ e.2 = commNode ()) := fun ⟨h1, h2⟩ ↦
        he.1 (Prod.ext h1 h2)
      have h2 : ¬ (e.1 = commNode () ∧ e.2 = satNode ()) := fun ⟨h1, h2⟩ ↦
        he.2 (Prod.ext h1 h2)
      simp [sol, h1, h2]
    · simp [sol]
    · intro j
      dsimp [sol]
      split_ifs <;> norm_num
    · intro ω e
      dsimp [sol]
      split_ifs <;> norm_num
    · intro ω c; norm_num [sol]
    · intro _ _ hc; exact absurd (Finset.mem_univ _) hc
  refine ⟨inst, duals, sol, ?_, ?_, ?_, hFeas, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      fun _ ↦ by norm_num⟩
  · intro c; exact ⟨(), Finset.mem_univ c⟩
  · exact ⟨fun c ↦ ⟨(), Finset.mem_univ c⟩, fun a₁ a₂ hne ↦ absurd (Subsingleton.elim a₁ a₂) hne⟩
  · have hRoute : routeReducedCost inst {()} duals () ()
        (sol.toDroneRoute inst () Finset.univ) = 4 := by
      rw [hFeas.routeReducedCost_toDroneRoute_eq, pricingReducedCost_def, hDur]
      simp [duals]
    have hLit : literalPricingReducedCost inst {()} duals () () Finset.univ sol = 2 := by
      unfold literalPricingReducedCost
      simp only [Finset.univ_unique, PUnit.default_eq_unit]
      rw [Finset.sum_singleton]
      have hFiltInUnit : (Finset.univ.filter fun i : NetworkNode Unit Unit ↦
          (i, commNode PUnit.unit) ∈ activeDroneArcs inst PUnit.unit {PUnit.unit}) =
          {satNode ()} := by
        simpa [Finset.univ_unique] using hFiltInComm
      rw [hFiltInUnit, Finset.sum_singleton]
      simp [duals, sol, inst]
    rw [hLit, hRoute]
    norm_num

/-- Literal summation-index note for `\label{pricing_at_most_one_route}` (line 809 of
`Paper.tex`): the display writes `\sum_{(i,j) \in E_s^d} v_{sj}^{s\ell} \le 1` rather than
`\sum_{j : (s,j) \in E_s^d} v_{sj}^{s\ell} \le 1`. Over a multiedge set `E_s^d` of cardinality
`|E_s^d| > 1` with `v_{sj} = 1` on one outgoing arc `(s, c)`, the outer dummy index `(i, j)`
over all arcs in `E_s^d` multiplies `v_{sj}` by `|{(i, j) ∈ E_s^d} : j = c|` (`= |E_s^d|` if
all arcs target `c`, or counts every arc `(i, c)` plus every arc `(i, c')` for each target
`c'`), exceeding `1` whenever at least two arcs in `E_s^d` enter any community visited from `s`. -/
theorem exists_literal_pricing_at_most_one_route_double_count :
    ∃ (inst : Instance Unit (Fin 2) Unit) (sol : PricingSolution Unit (Fin 2) Unit),
      IsFeasiblePricing inst {()} () Finset.univ sol ∧
      pricingOutDeg (activeDroneArcs inst () Finset.univ) sol (satNode ()) = 1 ∧
      1 < ∑ e ∈ activeDroneArcs inst () Finset.univ, sol.v (satNode ()) e.2 := by
  let inst : Instance Unit (Fin 2) Unit :=
    { truckArcs := {(depotNode, satNode ()), (satNode (), depotNode)}
      truckTime := fun _ _ ↦ 1
      reachComm := fun _ ↦ Finset.univ
      droneArcs := fun _ ↦
        {(satNode (), commNode 0), (commNode 0, commNode 1), (commNode 1, satNode ()),
         (satNode (), commNode 1), (commNode 1, commNode 0), (commNode 0, satNode ())}
      droneTime := fun _ _ ↦ 1
      maxTrucks := 1
      maxDronesPerTruck := 1
      droneRange := 10
      maxLoad := 10
      bigM := 100
      delayCost := fun _ ↦ 1
      unreachedCost := fun _ ↦ 10000
      shortageCost := fun _ ↦ 10
      nominalDemand := fun _ ↦ 1
      devDemand := fun _ ↦ 1
      regionComm := fun _ ↦ Finset.univ
      globalBudget := 1
      regionBudget := fun _ ↦ 1 }
  let sol : PricingSolution Unit (Fin 2) Unit :=
    { v := fun u w ↦
        if (u = satNode () ∧ w = commNode 0) ∨ (u = commNode 0 ∧ w = satNode ()) then 1 else 0
      t := fun u ↦ if u = commNode 0 then 1 else 0
      q := fun _ u w ↦ if u = satNode () ∧ w = commNode 0 then 1 else 0
      p := fun _ c ↦ if c = 0 then 1 else 0 }
  have hArcs : activeDroneArcs inst () Finset.univ = inst.droneArcs () := by
    ext e
    rw [mem_activeDroneArcs_iff]
    simp only [Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro he
    simp only [inst, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;>
      first | exact Or.inl rfl | exact Or.inr ⟨0, rfl⟩ | exact Or.inr ⟨1, rfl⟩
  have hFiltIn0 : (Finset.univ.filter fun i : NetworkNode Unit (Fin 2) ↦
      (i, commNode 0) ∈ inst.droneArcs ()) = {satNode (), commNode 1} := by
    ext i
    rcases i with ⟨⟩ | (⟨⟩ | c)
    · simp [inst]
    · simp [inst]
    · fin_cases c <;> simp [inst]
  have hFiltOut0 : (Finset.univ.filter fun k : NetworkNode Unit (Fin 2) ↦
      (commNode 0, k) ∈ inst.droneArcs ()) = {commNode 1, satNode ()} := by
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | c)
    · simp [inst]
    · simp [inst]
    · fin_cases c <;> simp [inst]
  have hFiltIn1 : (Finset.univ.filter fun i : NetworkNode Unit (Fin 2) ↦
      (i, commNode 1) ∈ inst.droneArcs ()) = {commNode 0, satNode ()} := by
    ext i
    rcases i with ⟨⟩ | (⟨⟩ | c)
    · simp [inst]
    · simp [inst]
    · fin_cases c <;> simp [inst]
  have hFiltOut1 : (Finset.univ.filter fun k : NetworkNode Unit (Fin 2) ↦
      (commNode 1, k) ∈ inst.droneArcs ()) = {satNode (), commNode 0} := by
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | c)
    · simp [inst]
    · simp [inst]
    · fin_cases c <;> simp [inst]
  have hFiltOutSat : (Finset.univ.filter fun k : NetworkNode Unit (Fin 2) ↦
      (satNode (), k) ∈ inst.droneArcs ()) = {commNode 0, commNode 1} := by
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | c)
    · simp [inst]
    · simp [inst]
    · fin_cases c <;> simp [inst]
  have hOutSat : pricingOutDeg (activeDroneArcs inst () Finset.univ) sol (satNode ()) = 1 := by
    rw [pricingOutDeg_def, hArcs, hFiltOutSat, Finset.sum_pair (by decide)]
    simp [sol]
  have hFeas : IsFeasiblePricing inst {()} () Finset.univ sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pricingDuration_def, hArcs]
      have hSub : ∀ e ∈ inst.droneArcs (), sol.v e.1 e.2 * inst.droneTime e.1 e.2 ≤ 1 := by
        intro e _
        dsimp [sol, inst]
        split_ifs <;> norm_num
      have hSumLe : ∑ e ∈ inst.droneArcs (), sol.v e.1 e.2 * inst.droneTime e.1 e.2 ≤
          (inst.droneArcs ()).card := by
        simpa using Finset.sum_le_sum fun e he ↦ hSub e he
      have hCard : (inst.droneArcs ()).card ≤ 6 := by decide
      have hCardR : ((inst.droneArcs ()).card : ℝ) ≤ 6 := by exact_mod_cast hCard
      have hW : inst.droneRange = 10 := rfl
      linarith
    · rw [hOutSat]
    · intro c _
      fin_cases c
      · dsimp; rw [pricingInDeg_def, hArcs, hFiltIn0, Finset.sum_pair (by decide)]; simp [sol]
      · dsimp; rw [pricingInDeg_def, hArcs, hFiltIn1, Finset.sum_pair (by decide)]; simp [sol]
    · intro c _
      fin_cases c
      · dsimp
        rw [pricingInDeg_def, pricingOutDeg_def, hArcs, hFiltIn0, hFiltOut0,
          Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp [sol]
      · dsimp
        rw [pricingInDeg_def, pricingOutDeg_def, hArcs, hFiltIn1, hFiltOut1,
          Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp [sol]
    · intro e he hNeSat
      rw [hArcs] at he
      simp only [inst, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [sol, inst]
      · dsimp [sol, inst]; norm_num
      · exact absurd rfl hNeSat
      · dsimp [sol, inst]; norm_num
      · dsimp [sol, inst]; norm_num
      · exact absurd rfl hNeSat
    · intro ω _ e he
      rw [hArcs] at he
      simp only [inst, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sol, inst]
    · intro ω _ c _
      fin_cases c
      · dsimp
        rw [hArcs, hFiltIn0, hFiltOut0, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp [sol]
      · dsimp
        rw [hArcs, hFiltIn1, hFiltOut1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        simp [sol]
    · intro ω _
      rw [Fin.sum_univ_two]
      simp [sol, inst]
    · intro e _; exact isBinary_ite _
    · intro e he
      rw [hArcs] at he
      have h0 : ¬ (e.1 = satNode () ∧ e.2 = commNode 0) := by
        rintro ⟨a, b⟩
        exact he (by rw [show e = (satNode (), commNode 0) from Prod.ext a b]; simp [inst])
      have h1 : ¬ (e.1 = commNode 0 ∧ e.2 = satNode ()) := by
        rintro ⟨a, b⟩
        exact he (by rw [show e = (commNode 0, satNode ()) from Prod.ext a b]; simp [inst])
      simp [sol, h0, h1]
    · simp [sol]
    · intro j; dsimp [sol]; split_ifs <;> norm_num
    · intro ω e; dsimp [sol]; split_ifs <;> norm_num
    · intro ω c; dsimp [sol]; split_ifs <;> norm_num
    · intro _ _ hc; exact absurd (Finset.mem_univ _) hc
  refine ⟨inst, sol, hFeas, hOutSat, ?_⟩
  rw [hArcs]
  have hSub : ({(satNode (), commNode 0), (commNode 1, commNode 0)} :
      Finset (NetworkNode Unit (Fin 2) × NetworkNode Unit (Fin 2))) ⊆ inst.droneArcs () := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hPairSum : ∑ e ∈ ({(satNode (), commNode 0), (commNode 1, commNode 0)} :
      Finset (NetworkNode Unit (Fin 2) × NetworkNode Unit (Fin 2))),
      sol.v (satNode ()) e.2 = 2 := by
    rw [Finset.sum_pair (by decide)]
    simp [sol]
    norm_num
  have hMono : ∑ e ∈ ({(satNode (), commNode 0), (commNode 1, commNode 0)} :
      Finset (NetworkNode Unit (Fin 2) × NetworkNode Unit (Fin 2))),
      sol.v (satNode ()) e.2 ≤ ∑ e ∈ inst.droneArcs (), sol.v (satNode ()) e.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ ?_
    dsimp [sol]; split_ifs <;> norm_num
  linarith

/-- Cyclic return-arc timing note (Section 3.3,
`\label{pricing_timing1}`--`\label{pricing_timing2}`, lines 814--817): if a single node variable
`t_s` is shared for both departure from and return to satellite `s`, and constraints
`\label{pricing_timing1}`--`\label{pricing_timing2}` are enforced on *all* arcs `(i, j) ∈ E_s^d`
including the return arc `(c, s)` with strictly positive traversal times `τ^d > 0`, then no
non-empty closed cycle `s → c → s` can be feasible (summing `t_j = t_i + τ_{ij}^d` around any
active directed cycle gives `0 = ∑ τ_{ij}^d > 0`).
In contrast, restricting `\label{pricing_timing1}`--`\label{pricing_timing2}` to arcs with `j ≠ s`
(or splitting satellite `s` into distinct origin `s^+` and destination `s^-` nodes) restores exact
feasibility of all valid drone tours. -/
theorem not_feasible_pricing_return_under_literal_all_arc_timing
    {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    (inst : Instance S C A) (sol : PricingSolution S C Ω) (s : S) (c : C)
    (hτ₁ : 0 < inst.droneTime (satNode s) (commNode c))
    (hτ₂ : 0 < inst.droneTime (commNode c) (satNode s))
    (hv₁ : sol.v (satNode s) (commNode c) = 1)
    (hv₂ : sol.v (commNode c) (satNode s) = 1)
    (h1 : sol.t (satNode s) + inst.droneTime (satNode s) (commNode c) -
        inst.droneRange * (1 - sol.v (satNode s) (commNode c)) ≤ sol.t (commNode c) ∧
      sol.t (commNode c) ≤ sol.t (satNode s) + inst.droneTime (satNode s) (commNode c) +
        inst.droneRange * (1 - sol.v (satNode s) (commNode c)))
    (h2 : sol.t (commNode c) + inst.droneTime (commNode c) (satNode s) -
        inst.droneRange * (1 - sol.v (commNode c) (satNode s)) ≤ sol.t (satNode s) ∧
      sol.t (satNode s) ≤ sol.t (commNode c) + inst.droneTime (commNode c) (satNode s) +
        inst.droneRange * (1 - sol.v (commNode c) (satNode s))) : False := by
  rw [hv₁, sub_self, mul_zero, sub_zero, add_zero] at h1
  rw [hv₂, sub_self, mul_zero, sub_zero, add_zero] at h2
  linarith

end PricingErrata

end Papers.arxiv_2207_11879
