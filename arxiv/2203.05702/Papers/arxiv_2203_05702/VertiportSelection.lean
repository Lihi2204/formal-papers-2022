module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Mengyuan Wang, Mehran Mesbahi, Ufuk
   Topcu, "Vertiport Selection in Hybrid Air-Ground Transportation Networks via Mathematical
   Programs with Equilibrium Constraints", arXiv:2203.05702 (v1),
   https://arxiv.org/abs/2203.05702. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05702.NetworkEquilibrium
public import Papers.arxiv_2203_05702.BilinearLinearization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vertiport Selection via MPEC, Equivalent MILP Reformulation, and Knapsack Comparison

This module formalizes under standard Lean axioms the bilevel vertiport location and capacity
selection problem in hybrid air-ground transportation networks, its Mathematical Program with
Equilibrium Constraints (MPEC) formulation, its equivalent Mixed-Integer Linear Program (MILP)
reformulation, the demand-weighted Knapsack benchmark, and an analytical hybrid air-ground network
comparison demonstrating strict ground-loading reduction and strict MPEC superiority over the
Knapsack heuristic.

## Main declarations

- **Feasibility, automatic boundedness, and ground-baseline monotonicity**:
  `IsFeasibleBoundedFlowLP`, `bddBelow_flowPrimalObj`, `isFeasibleBoundedFlowLP_iff_feasible`,
  `IsFeasibleBoundedFlowLP.exists_isStaticEquilibrium`, `IsFlowLPFeasible.mono_capacity`,
  `isFeasibleBoundedFlowLP_of_zero_capacity`,
  `isFeasibleBoundedFlowLP_selectedCapacity_of_zero_capacity`.
- **Link loading, ground/air decomposition, and linear equilibrium identity**:
  `linkLoading`, `networkLoading`, `networkLoading_eq_sum_linkLoading`,
  `groundNetworkLoading`, `airNetworkLoading`, `networkLoading_eq_ground_add_air`,
  `networkLoading_eq_linear_of_complementarySlack`, `networkLoading_eq_linear_of_zeroDualityGap`,
  `networkLoading_eq_trace_of_zeroDualityGap`.
- **Vertiport selection via MPEC and global attainment**:
  `VertiportProblem`, `mpecObj`, `IsDesignFeasible`, `finite_setOf_isDesignFeasible`,
  `IsMPECFeasible`, `IsMPECCompFeasible`, `isMPECFeasible_iff_isMPECCompFeasible`,
  `IsMPECFeasible.isStaticEquilibrium`, `IsMPECFeasible.isFlowDualOptimal`,
  `IsMPECFeasible.mpecObj_eq_linear`, `IsMPECFeasible.mpecObj_eq_trace`,
  `IsMPECOptimal`, `exists_isMPECOptimal_of_feasible`.
- **Equivalent MILP reformulation and Big-$M$ optimality transfer**:
  `milpObj`, `IsMILPFeasible`, `IsMILPFeasible.isLinearizedProductEq`,
  `IsMILPFeasible.to_isMPECFeasible`, `IsMILPFeasible.milpObj_eq_mpecObj`,
  `IsMPECFeasible.to_isMILPFeasible`, `IsMILPOptimal`,
  `isMPECOptimal_and_isMILPOptimal_of_bound`,
  `isMPECOptimal_of_isMILPOptimal_empiricalBigM`,
  `isMILPOptimal_of_isMPECOptimal_empiricalBigM`,
  `exists_pos_mu_milp_optimal_equiv`,
  `exists_pos_mu_mpec_milp_design_flow_equiv`.
- **Knapsack benchmark and destination-demand heuristic**:
  `knapsackObj`, `IsKnapsackFeasible`, `IsKnapsackOptimal`,
  `exists_isKnapsackOptimal_of_feasible`, `totalDestinationDemand`,
  `totalDestinationDemand_nonneg`, `demand_dest_eq_neg_totalDestinationDemand`,
  `IsVertiportDestMatch`, `vertiportDemandHeuristic`, `vertiportDemandHeuristic_nonneg`,
  `vertiportDemandHeuristic_eq_neg_demand`.

## Source correspondence

Formalizes Section IV (`mixed/mpec.tex`, `mixed/mixed.tex`) and Section V
(`experiment/experiment.tex`) of `arXiv:2203.05702v1`:
- Section IV, Assumption 1 and ground-network baseline feasibility:
  `IsFeasibleBoundedFlowLP`, `bddBelow_flowPrimalObj`, `isFeasibleBoundedFlowLP_iff_feasible`,
  `IsFlowLPFeasible.mono_capacity`, `isFeasibleBoundedFlowLP_selectedCapacity_of_zero_capacity`.
- Section IV-A.2, Eq. (15) and Section V-C, Eq. (25):
  `linkLoading`, `networkLoading`, `networkLoading_eq_sum_linkLoading`, `groundNetworkLoading`,
  `airNetworkLoading`, `networkLoading_eq_ground_add_air`.
- Section IV-A.4, Eq. (20):
  `VertiportProblem`, `mpecObj`, `IsDesignFeasible`, `IsMPECFeasible`, `IsMPECCompFeasible`,
  `isMPECFeasible_iff_isMPECCompFeasible`, `IsMPECFeasible.isStaticEquilibrium`, `IsMPECOptimal`,
  `exists_isMPECOptimal_of_feasible`.
- Section IV-B, bilinear-to-linear objective reduction and Eq. (23):
  `networkLoading_eq_linear_of_zeroDualityGap`, `milpObj`, `IsMILPFeasible`, `IsMILPOptimal`,
  `IsMILPFeasible.to_isMPECFeasible`, `IsMPECFeasible.to_isMILPFeasible`,
  `exists_pos_mu_milp_optimal_equiv`, `exists_pos_mu_mpec_milp_design_flow_equiv`.
- Section V-B--C, Eq. (24), demand-based heuristic `w`:
  `knapsackObj`, `IsKnapsackFeasible`, `IsKnapsackOptimal`, `exists_isKnapsackOptimal_of_feasible`,
  `totalDestinationDemand`, `IsVertiportDestMatch`, `vertiportDemandHeuristic`.

## Formalization Notes

1. **Transpose on `D` in link loading and MPEC (`arXiv:2203.05702v1`, `mixed/mpec.tex` Eqs. (15)
   and (20), `experiment/experiment.tex` Eq. (25))**: as established in `NetworkEquilibrium.lean`,
   since `D ∈ ℝ^{n_v × n_l}` and `q ∈ ℝ^{n_v}`, the equilibrium link travel-time vector is
   `c + p + Dᵀ q ∈ ℝ^{n_l}` (matching Proposition 1 Eq. (9b) and the final MILP Eq. (23) in
   `mixed/mixed.tex` line 53). Accordingly, `linkLoading`, `networkLoading`, and `IsMPECFeasible`
   use `equilibriumLinkTime D c p q = c + p + Dᵀ *ᵥ q`.
2. **Sign convention in destination-demand Knapsack weight (`experiment/experiment.tex`, line 52)**:
   Section V-B defines the nonnegative value vector `w ∈ ℝ_+^{n_v}` as the total traffic demand at
   candidate vertiport `v(k) = s(d)` and writes `[w]_k = S(s(d), d)`. Under Section III-A.3,
   `S(s(d), d) = -∑_{i ≠ s(d)} S(i, d) ≤ 0`, so the nonnegative total incoming demand at destination
   `d` is `-S(s(d), d) = ∑_{i ≠ s(d)} S(i, d)` (`totalDestinationDemand`, related to `S(s(d), d)`
   by `demand_dest_eq_neg_totalDestinationDemand`).
3. **Minor subscript typos in boxed programs (`mixed/mixed.tex` line 56, `experiment/experiment.tex`
   lines 45--47)**: `\mathbf{1}_m^\top` in `mixed/mixed.tex` line 56 and `n_m` / `\mathbf{1}_m` in
   `experiment/experiment.tex` Eq. (24) denote the capacity-option count `n_c` and all-ones vector
   `\mathbf{1}_c`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2203_05702

/-! ### 1. Feasibility, automatic boundedness, and ground-network baseline monotonicity -/

section FlowLPFeasibility

variable {n_n n_v n_l n_d : ℕ}

/-- Feasibility and boundedness below of the static traffic equilibrium linear program for demand
matrix `S`, incidence matrices `E` and `D`, free travel time `c`, link capacity `f`, and vertiport
capacity `g`. -/
def IsFeasibleBoundedFlowLP (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ) : Prop :=
  (∃ X, IsFlowLPFeasible S E D f g X) ∧
    BddBelow (flowPrimalObj c '' {X | IsFlowLPFeasible S E D f g X})

lemma isFeasibleBoundedFlowLP_def (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ) :
    IsFeasibleBoundedFlowLP S E D c f g =
      ((∃ X, IsFlowLPFeasible S E D f g X) ∧
        BddBelow (flowPrimalObj c '' {X | IsFlowLPFeasible S E D f g X})) := by rfl

@[grind =]
lemma isFeasibleBoundedFlowLP_iff {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ} :
    IsFeasibleBoundedFlowLP S E D c f g ↔
      (∃ X, IsFlowLPFeasible S E D f g X) ∧
        BddBelow (flowPrimalObj c '' {X | IsFlowLPFeasible S E D f g X}) := .rfl

/-- Because every flow-LP-feasible matrix `X` has nonnegative entries satisfying
`linkTotalFlow X ≤ f`, the primal objective `flowPrimalObj c` is automatically bounded below on the
feasible region by `∑ k, -|c k| * f k`. -/
theorem bddBelow_flowPrimalObj (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ) :
    BddBelow (flowPrimalObj c '' {X | IsFlowLPFeasible S E D f g X}) := by
  refine ⟨∑ k : Fin n_l, -|c k| * f k, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  replace hX := isFlowLPFeasible_iff.mp hX
  rw [flowPrimalObj_def, dotProduct]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hflow_nn : 0 ≤ linkTotalFlow X k := by
    rw [linkTotalFlow_apply]
    exact Finset.sum_nonneg fun j _ ↦ hX.2.1 k j
  calc -|c k| * f k
      ≤ -|c k| * linkTotalFlow X k :=
        mul_le_mul_of_nonpos_left (hX.2.2.1 k) (neg_nonpos.mpr (abs_nonneg (c k)))
    _ ≤ c k * linkTotalFlow X k :=
        mul_le_mul_of_nonneg_right (neg_abs_le (c k)) hflow_nn

/-- `IsFeasibleBoundedFlowLP` holds if and only if the flow LP admits at least one feasible flow
matrix `X`. -/
theorem isFeasibleBoundedFlowLP_iff_feasible {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ} :
    IsFeasibleBoundedFlowLP S E D c f g ↔ ∃ X, IsFlowLPFeasible S E D f g X :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, bddBelow_flowPrimalObj S E D c f g⟩⟩

/-- Under `IsFeasibleBoundedFlowLP`, the static traffic equilibrium LP attains an optimal static
equilibrium flow matrix `X`. -/
theorem IsFeasibleBoundedFlowLP.exists_isStaticEquilibrium {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    (h : IsFeasibleBoundedFlowLP S E D c f g) :
    ∃ X, IsStaticEquilibrium S E D c f g X :=
  exists_isStaticEquilibrium_of_feasible h.1

/-- Monotonicity of flow-LP feasibility with respect to vertiport capacity: increasing `g₁ ≤ g₂`
preserves feasibility of any flow matrix `X`. -/
theorem IsFlowLPFeasible.mono_capacity {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {f : Fin n_l → ℝ} {g₁ g₂ : Fin n_v → ℝ} {X : Matrix (Fin n_l) (Fin n_d) ℝ}
    (hX : IsFlowLPFeasible S E D f g₁ X) (hg : g₁ ≤ g₂) :
    IsFlowLPFeasible S E D f g₂ X := by
  rw [isFlowLPFeasible_iff] at hX ⊢
  exact ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.trans hg⟩

/-- Ground-network baseline sufficiency: if the network accommodates demand with zero vertiport
capacity (`g = 0`), then `IsFeasibleBoundedFlowLP` holds for every nonnegative capacity vector
`0 ≤ g`. -/
theorem isFeasibleBoundedFlowLP_of_zero_capacity {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    (c : Fin n_l → ℝ) {f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    (h0 : ∃ X₀, IsFlowLPFeasible S E D f 0 X₀) (hg : 0 ≤ g) :
    IsFeasibleBoundedFlowLP S E D c f g := by
  obtain ⟨X₀, hX₀⟩ := h0
  exact isFeasibleBoundedFlowLP_iff_feasible.mpr ⟨X₀, hX₀.mono_capacity hg⟩

/-- Entrywise nonnegativity of `selectedCapacity G B` whenever `G` and `B` have nonnegative
entries. -/
theorem selectedCapacity_nonneg {n_c : ℕ} {G B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ selectedCapacity G B := fun i ↦ by
  rw [selectedCapacity_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG i j) (hB i j)

/-- Ground-network baseline sufficiency across all discrete vertiport selections: if the ground
network alone (`g = 0`) is feasible and `G` has nonnegative entries, then `IsFeasibleBoundedFlowLP`
holds for `selectedCapacity G B` for every selection matrix `B`. -/
theorem isFeasibleBoundedFlowLP_selectedCapacity_of_zero_capacity {n_c : ℕ}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
    {D : Matrix (Fin n_v) (Fin n_l) ℝ} (c : Fin n_l → ℝ) {f : Fin n_l → ℝ}
    {G B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (h0 : ∃ X₀, IsFlowLPFeasible S E D f 0 X₀)
    (hG : ∀ i j, 0 ≤ G i j) (hB : IsSelectionMatrix B) :
    IsFeasibleBoundedFlowLP S E D c f (selectedCapacity G B) :=
  isFeasibleBoundedFlowLP_of_zero_capacity c h0
    (selectedCapacity_nonneg hG hB.isBinaryMatrix.nonneg)

end FlowLPFeasibility

/-! ### 2. Link loading, ground/air decomposition, and linear equilibrium identity -/

section NetworkLoading

variable {n_n n_v n_l n_d : ℕ}

/-- Equilibrium loading `[c + p + Dᵀ q]_k [X 1_d]_k` on an individual link `k`, equal to the
product of equilibrium link travel time and total link flow. -/
def linkLoading (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (k : Fin n_l) : ℝ :=
  equilibriumLinkTime D c p q k * linkTotalFlow X k

lemma linkLoading_def (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (k : Fin n_l) :
    linkLoading D c X p q k = equilibriumLinkTime D c p q k * linkTotalFlow X k := by rfl

@[grind =] lemma linkLoading_apply (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (k : Fin n_l) :
    linkLoading D c X p q k = (c k + p k + (Dᵀ *ᵥ q) k) * linkTotalFlow X k := by
  rw [linkLoading_def, equilibriumLinkTime_apply]

/-- Total network loading `(c + p + Dᵀ q) ⬝ᵥ linkTotalFlow X` aggregating travel time weighted by
flow across all links in the hybrid network. -/
def networkLoading (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : ℝ :=
  equilibriumLinkTime D c p q ⬝ᵥ linkTotalFlow X

lemma networkLoading_def (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    networkLoading D c X p q = equilibriumLinkTime D c p q ⬝ᵥ linkTotalFlow X := by rfl

@[grind =] lemma networkLoading_eq_dotProduct (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    networkLoading D c X p q = equilibriumLinkTime D c p q ⬝ᵥ linkTotalFlow X := by rfl

/-- Total network loading equals the sum of individual link loadings `∑ k, linkLoading D c X p q k`.
-/
theorem networkLoading_eq_sum_linkLoading (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    networkLoading D c X p q = ∑ k : Fin n_l, linkLoading D c X p q k := by rfl

/-- Total link loading restricted to the `n_g` ground links `Fin.castAdd n_a k` of a hybrid
network with `n_g + n_a` total links. -/
def groundNetworkLoading (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) : ℝ :=
  ∑ k : Fin n_g, linkLoading D c X p q (Fin.castAdd n_a k)

lemma groundNetworkLoading_def (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) :
    groundNetworkLoading n_g n_a D c X p q =
      ∑ k : Fin n_g, linkLoading D c X p q (Fin.castAdd n_a k) := by rfl

@[grind =]
lemma groundNetworkLoading_eq_sum (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) :
    groundNetworkLoading n_g n_a D c X p q =
      ∑ k : Fin n_g, linkLoading D c X p q (Fin.castAdd n_a k) := by rfl

/-- Total link loading restricted to the `n_a` air links `Fin.natAdd n_g k` of a hybrid network
with `n_g + n_a` total links. -/
def airNetworkLoading (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) : ℝ :=
  ∑ k : Fin n_a, linkLoading D c X p q (Fin.natAdd n_g k)

lemma airNetworkLoading_def (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) :
    airNetworkLoading n_g n_a D c X p q =
      ∑ k : Fin n_a, linkLoading D c X p q (Fin.natAdd n_g k) := by rfl

@[grind =] lemma airNetworkLoading_eq_sum (n_g n_a : ℕ) (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ)
    (c : Fin (n_g + n_a) → ℝ) (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ)
    (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) :
    airNetworkLoading n_g n_a D c X p q =
      ∑ k : Fin n_a, linkLoading D c X p q (Fin.natAdd n_g k) := by rfl

/-- Exact ground-plus-air decomposition of total network loading on `Fin (n_g + n_a)`. -/
theorem networkLoading_eq_ground_add_air (n_g n_a : ℕ)
    (D : Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ) (c : Fin (n_g + n_a) → ℝ)
    (X : Matrix (Fin (n_g + n_a)) (Fin n_d) ℝ) (p : Fin (n_g + n_a) → ℝ) (q : Fin n_v → ℝ) :
    networkLoading D c X p q =
      groundNetworkLoading n_g n_a D c X p q + airNetworkLoading n_g n_a D c X p q := by
  rw [networkLoading_eq_sum_linkLoading, Fin.sum_univ_add, groundNetworkLoading_def,
    airNetworkLoading_def]

/-- Algebraic expansion of `networkLoading`:
`networkLoading D c X p q = flowPrimalObj c X + p ⬝ᵥ linkTotalFlow X + q ⬝ᵥ (D *ᵥ linkTotalFlow X)`.
-/
theorem networkLoading_expand (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    networkLoading D c X p q =
      flowPrimalObj c X + p ⬝ᵥ linkTotalFlow X + q ⬝ᵥ (D *ᵥ linkTotalFlow X) := by
  rw [networkLoading_def, equilibriumLinkTime_def, add_dotProduct, add_dotProduct,
    ← flowPrimalObj_def, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- Under complementary slackness, the bilinear terms `p ⬝ᵥ linkTotalFlow X` and
`q ⬝ᵥ (D *ᵥ linkTotalFlow X)` equal `f ⬝ᵥ p` and `g ⬝ᵥ q`, reducing `networkLoading` to
`flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q`. -/
theorem networkLoading_eq_linear_of_complementarySlack {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hCS : IsComplementarySlack D f g X U p q) :
    p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p ∧
      q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q ∧
      networkLoading D c X p q = flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q := by
  rw [isComplementarySlack_iff] at hCS
  refine ⟨hCS.2.1, hCS.2.2, ?_⟩
  rw [networkLoading_expand, hCS.2.1, hCS.2.2]

/-- Under primal-dual feasibility and zero duality gap, `p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p`,
`q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q`, and `networkLoading D c X p q` equals
`flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q`. -/
theorem networkLoading_eq_linear_of_zeroDualityGap {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hGap : IsZeroDualityGap S c f g X V p q) :
    p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p ∧
      q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q ∧
      networkLoading D c X p q = flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q :=
  networkLoading_eq_linear_of_complementarySlack
    ((isComplementarySlack_iff_isZeroDualityGap hPD).mpr hGap)

/-- Under primal-dual feasibility and zero duality gap, `networkLoading D c X p q` also equals the
dual potential pairing `(Vᵀ * S).trace`. -/
theorem networkLoading_eq_trace_of_zeroDualityGap {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hGap : IsZeroDualityGap S c f g X V p q) :
    networkLoading D c X p q = (Vᵀ * S).trace := by
  rw [(networkLoading_eq_linear_of_zeroDualityGap hPD hGap).2.2,
    isZeroDualityGap_iff.mp hGap]

end NetworkLoading

/-! ### 3. Vertiport selection via MPEC and global attainment -/

/-- Fixed parameters of a bilevel vertiport location and capacity selection problem on a hybrid
air-ground network with `n_n` nodes, `n_v` candidate vertiports, `n_l` links, `n_d` destinations,
`n_c` nonzero capacity options per vertiport, and `n_b` linear logical constraints. -/
structure VertiportProblem (n_n n_v n_l n_d n_c n_b : ℕ) where
  /-- Origin-destination demand matrix `S ∈ ℝ^{n_n × n_d}`. -/
  S : Matrix (Fin n_n) (Fin n_d) ℝ
  /-- Signed node-link incidence matrix `E ∈ ℝ^{n_n × n_l}`. -/
  E : Matrix (Fin n_n) (Fin n_l) ℝ
  /-- Unsigned vertiport-air-link incidence matrix `D ∈ ℝ^{n_v × n_l}`. -/
  D : Matrix (Fin n_v) (Fin n_l) ℝ
  /-- Free travel-time vector `c ∈ ℝ^{n_l}`. -/
  c : Fin n_l → ℝ
  /-- Link flow capacity vector `f ∈ ℝ^{n_l}`. -/
  f : Fin n_l → ℝ
  /-- Candidate vertiport capacity grid `G ∈ ℝ^{n_v × n_c}`. -/
  G : Matrix (Fin n_v) (Fin n_c) ℝ
  /-- Vertiport construction and maintenance cost matrix `K ∈ ℝ^{n_v × n_c}`. -/
  K : Matrix (Fin n_v) (Fin n_c) ℝ
  /-- Linear logical constraint matrix `A ∈ ℝ^{n_b × (n_v * n_c)}`. -/
  A : Matrix (Fin n_b) (Fin (n_v * n_c)) ℝ
  /-- Right-hand side vector `b ∈ ℝ^{n_b}` for logical constraints. -/
  b : Fin n_b → ℝ
  /-- Total vertiport construction budget `γ ∈ ℝ`. -/
  γ : ℝ
  /-- Weighting scalar `ω ∈ ℝ` on vertiport selection cost in the upper-level objective. -/
  ω : ℝ

section MPEC

variable {n_n n_v n_l n_d n_c n_b : ℕ}

/-- MPEC objective function `networkLoading P.D P.c X p q + P.ω * selectionCost P.K B` combining
equilibrium network loading and weighted vertiport construction cost. -/
def mpecObj (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) : ℝ :=
  networkLoading P.D P.c X p q + P.ω * selectionCost P.K B

lemma mpecObj_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    mpecObj P B p q X = networkLoading P.D P.c X p q + P.ω * selectionCost P.K B := by rfl

@[grind =] lemma mpecObj_eq (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    mpecObj P B p q X =
      equilibriumLinkTime P.D P.c p q ⬝ᵥ linkTotalFlow X + P.ω * selectionCost P.K B := by rfl

/-- Upper-level discrete design feasibility of selection matrix `B`: binary single-option selection
`IsSelectionMatrix B`, budget feasibility `IsBudgetFeasible P.K P.γ B`, and logical feasibility
`IsLogicalFeasible P.A P.b B`. -/
def IsDesignFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  IsSelectionMatrix B ∧ IsBudgetFeasible P.K P.γ B ∧ IsLogicalFeasible P.A P.b B

lemma isDesignFeasible_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsDesignFeasible P B =
      (IsSelectionMatrix B ∧ IsBudgetFeasible P.K P.γ B ∧ IsLogicalFeasible P.A P.b B) := by rfl

@[grind =] lemma isDesignFeasible_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsDesignFeasible P B ↔
      IsSelectionMatrix B ∧ IsBudgetFeasible P.K P.γ B ∧ IsLogicalFeasible P.A P.b B := .rfl

/-- The set of design-feasible selection matrices `{B | IsDesignFeasible P B}` is finite. -/
theorem finite_setOf_isDesignFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b) :
    {B : Matrix (Fin n_v) (Fin n_c) ℝ | IsDesignFeasible P B}.Finite :=
  (finite_setOf_isSelectionMatrix n_v n_c).subset fun _ hB ↦ hB.1

/-- Feasibility for the vertiport-selection MPEC (zero-duality-gap formulation): primal-dual
feasibility and zero duality gap of `(X, U, V, p, q)` for capacity `g`, capacity selection
`g = selectedCapacity P.G B`, and discrete design feasibility `IsDesignFeasible P B`. -/
def IsMPECFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
    IsZeroDualityGap P.S P.c P.f g X V p q ∧
    g = selectedCapacity P.G B ∧
    IsDesignFeasible P B

lemma isMPECFeasible_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsMPECFeasible P g B p q X U V =
      (IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
        IsZeroDualityGap P.S P.c P.f g X V p q ∧
        g = selectedCapacity P.G B ∧
        IsDesignFeasible P B) := by rfl

@[grind =]
lemma isMPECFeasible_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMPECFeasible P g B p q X U V ↔
      IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
        IsZeroDualityGap P.S P.c P.f g X V p q ∧
        g = selectedCapacity P.G B ∧
        IsDesignFeasible P B := .rfl

/-- Expanded constraint-by-constraint characterization of `IsMPECFeasible` matching every equation
and inequality of the MPEC formulation. -/
theorem isMPECFeasible_expanded_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMPECFeasible P g B p q X U V ↔
      P.E * X = P.S ∧ linkTotalFlow X ≤ P.f ∧ P.D *ᵥ linkTotalFlow X ≤ g ∧
        Matrix.vecMulVec (equilibriumLinkTime P.D P.c p q) (1 : Fin n_d → ℝ) = P.Eᵀ * V + U ∧
        (∀ k j, 0 ≤ X k j) ∧ (∀ k j, 0 ≤ U k j) ∧ 0 ≤ p ∧ 0 ≤ q ∧
        flowPrimalObj P.c X + P.f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * P.S).trace ∧
        g = (P.G ⊙ B) *ᵥ (1 : Fin n_c → ℝ) ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 ∧
        selectionCost P.K B ≤ P.γ ∧ P.A *ᵥ vecMat B ≤ P.b ∧ IsBinaryMatrix B := by
  rw [isMPECFeasible_iff, isPrimalDualFeasible_iff, isFlowLPFeasible_iff, isFlowDualFeasible_iff,
    isZeroDualityGap_iff, selectedCapacity_def, isDesignFeasible_iff, isSelectionMatrix_iff,
    isBudgetFeasible_iff, isLogicalFeasible_iff]
  tauto

/-- Alternative complementarity-based MPEC feasibility replacing `IsZeroDualityGap` by
`IsComplementarySlack`. -/
def IsMPECCompFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
    IsComplementarySlack P.D P.f g X U p q ∧
    g = selectedCapacity P.G B ∧
    IsDesignFeasible P B

lemma isMPECCompFeasible_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsMPECCompFeasible P g B p q X U V =
      (IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
        IsComplementarySlack P.D P.f g X U p q ∧
        g = selectedCapacity P.G B ∧
        IsDesignFeasible P B) := by rfl

@[grind =]
lemma isMPECCompFeasible_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMPECCompFeasible P g B p q X U V ↔
      IsPrimalDualFeasible P.S P.E P.D P.c P.f g X U V p q ∧
        IsComplementarySlack P.D P.f g X U p q ∧
        g = selectedCapacity P.G B ∧
        IsDesignFeasible P B := .rfl

/-- Exact equivalence between the zero-duality-gap and complementary-slackness formulations of the
MPEC feasible set. -/
theorem isMPECFeasible_iff_isMPECCompFeasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMPECFeasible P g B p q X U V ↔ IsMPECCompFeasible P g B p q X U V := by
  rw [isMPECFeasible_iff, isMPECCompFeasible_iff]
  exact ⟨fun ⟨hPD, hGap, hg, hB⟩ ↦
      ⟨hPD, (isComplementarySlack_iff_isZeroDualityGap hPD).mpr hGap, hg, hB⟩,
    fun ⟨hPD, hCS, hg, hB⟩ ↦
      ⟨hPD, (isComplementarySlack_iff_isZeroDualityGap hPD).mp hCS, hg, hB⟩⟩

/-- Every MPEC-feasible solution certifies that `X` is a static traffic equilibrium flow matrix for
the selected vertiport capacity vector `g`. -/
theorem IsMPECFeasible.isStaticEquilibrium {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (h : IsMPECFeasible P g B p q X U V) :
    IsStaticEquilibrium P.S P.E P.D P.c P.f g X :=
  isStaticEquilibrium_iff_zeroDualityGap.mpr ⟨V, U, p, q, h.1, h.2.1⟩

/-- Every MPEC-feasible solution certifies that `(U, V, p, q)` is optimal for the dual static
traffic equilibrium LP at capacity `g`. -/
theorem IsMPECFeasible.isFlowDualOptimal {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (h : IsMPECFeasible P g B p q X U V) :
    IsFlowDualOptimal P.S P.E P.D P.c P.f g U V p q :=
  isFlowDualOptimal_of_isZeroDualityGap h.1 h.2.1

/-- At any MPEC-feasible solution, `mpecObj P B p q X` equals
`flowPrimalObj P.c X + P.f ⬝ᵥ p + g ⬝ᵥ q + P.ω * selectionCost P.K B`. -/
theorem IsMPECFeasible.mpecObj_eq_linear {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (h : IsMPECFeasible P g B p q X U V) :
    mpecObj P B p q X =
      flowPrimalObj P.c X + P.f ⬝ᵥ p + g ⬝ᵥ q + P.ω * selectionCost P.K B := by
  rw [mpecObj_def, (networkLoading_eq_linear_of_zeroDualityGap h.1 h.2.1).2.2]

/-- At any MPEC-feasible solution, `mpecObj P B p q X` also equals
`(Vᵀ * P.S).trace + P.ω * selectionCost P.K B`. -/
theorem IsMPECFeasible.mpecObj_eq_trace {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (h : IsMPECFeasible P g B p q X U V) :
    mpecObj P B p q X = (Vᵀ * P.S).trace + P.ω * selectionCost P.K B := by
  rw [mpecObj_def, networkLoading_eq_trace_of_zeroDualityGap h.1 h.2.1]

/-- Global optimality for the vertiport-selection MPEC. -/
def IsMPECOptimal (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  IsMPECFeasible P g B p q X U V ∧
    ∀ g' B' p' q' X' U' V', IsMPECFeasible P g' B' p' q' X' U' V' →
      mpecObj P B p q X ≤ mpecObj P B' p' q' X'

lemma isMPECOptimal_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsMPECOptimal P g B p q X U V =
      (IsMPECFeasible P g B p q X U V ∧
        ∀ g' B' p' q' X' U' V', IsMPECFeasible P g' B' p' q' X' U' V' →
          mpecObj P B p q X ≤ mpecObj P B' p' q' X') := by rfl

@[grind =]
lemma isMPECOptimal_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMPECOptimal P g B p q X U V ↔
      IsMPECFeasible P g B p q X U V ∧
        ∀ g' B' p' q' X' U' V', IsMPECFeasible P g' B' p' q' X' U' V' →
          mpecObj P B p q X ≤ mpecObj P B' p' q' X' := .rfl

private abbrev MPECDualStdVar (n_n n_v n_l n_d : ℕ) :=
  (Fin n_l × Fin n_d) ⊕ (Fin n_n × Fin n_d) ⊕ (Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v

private def mpecDualStdMatrix (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (f : Fin n_l → ℝ) (g : Fin n_v → ℝ) :
    Matrix ((Fin n_l × Fin n_d) ⊕ Unit) (MPECDualStdVar n_n n_v n_l n_d) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl (k, j), .inl (k', j') => if k = k' ∧ j = j' then 1 else 0
    | .inl (k, j), .inr (.inl (i, j')) => if j = j' then E i k else 0
    | .inl (k, j), .inr (.inr (.inl (i, j'))) => if j = j' then -E i k else 0
    | .inl (k, _), .inr (.inr (.inr (.inl k'))) => if k = k' then -1 else 0
    | .inl (k, _), .inr (.inr (.inr (.inr i))) => -D i k
    | .inr (), .inl _ => 0
    | .inr (), .inr (.inl (i, j)) => S i j
    | .inr (), .inr (.inr (.inl (i, j))) => -S i j
    | .inr (), .inr (.inr (.inr (.inl k))) => -f k
    | .inr (), .inr (.inr (.inr (.inr i))) => -g i

private def mpecDualStdRHS (c : Fin n_l → ℝ) (vStar : ℝ) :
    (Fin n_l × Fin n_d) ⊕ Unit → ℝ :=
  Sum.elim (fun kj ↦ c kj.1) (fun _ ↦ vStar)

private def mpecDualStdCost (f : Fin n_l → ℝ) (g : Fin n_v → ℝ) :
    MPECDualStdVar n_n n_v n_l n_d → ℝ :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim f g)))

private def toMPECDualStdVar (U : Matrix (Fin n_l) (Fin n_d) ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    MPECDualStdVar n_n n_v n_l n_d → ℝ :=
  Sum.elim (fun kj ↦ U kj.1 kj.2)
    (Sum.elim (fun ij ↦ max (V ij.1 ij.2) 0)
      (Sum.elim (fun ij ↦ max (-V ij.1 ij.2) 0) (Sum.elim p q)))

private lemma mpecDualStdMatrix_mulVec_inl (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (z : MPECDualStdVar n_n n_v n_l n_d → ℝ) (k : Fin n_l) (j : Fin n_d) :
    (mpecDualStdMatrix S E D f g *ᵥ z) (.inl (k, j)) =
      z (.inl (k, j)) +
        (Eᵀ * Matrix.of fun i j' ↦ z (.inr (.inl (i, j'))) - z (.inr (.inr (.inl (i, j'))))) k j -
        z (.inr (.inr (.inr (.inl k)))) -
        (Dᵀ *ᵥ fun i ↦ z (.inr (.inr (.inr (.inr i))))) k := by
  simp only [mpecDualStdMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, neg_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_neg_distrib]
  have hU : (∑ k' : Fin n_l, ∑ j' : Fin n_d,
      if k = k' ∧ j = j' then z (.inl (k', j')) else 0) = z (.inl (k, j)) := by
    rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro k' _ hk'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [Ne.symm hk']
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hVp : (∑ i : Fin n_n, ∑ j' : Fin n_d,
      if j = j' then E i k * z (.inr (.inl (i, j'))) else 0) =
      ∑ i : Fin n_n, E i k * z (.inr (.inl (i, j))) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hVm : (∑ i : Fin n_n, ∑ j' : Fin n_d,
      if j = j' then -(E i k * z (.inr (.inr (.inl (i, j'))))) else 0) =
      -∑ i : Fin n_n, E i k * z (.inr (.inr (.inl (i, j)))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hp : (∑ k' : Fin n_l, if k = k' then -z (.inr (.inr (.inr (.inl k')))) else 0) =
      -z (.inr (.inr (.inr (.inl k)))) := by simp
  have hEV : (∑ i : Fin n_n, E i k *
      (z (.inr (.inl (i, j))) - z (.inr (.inr (.inl (i, j)))))) =
      (∑ i : Fin n_n, E i k * z (.inr (.inl (i, j)))) -
        ∑ i : Fin n_n, E i k * z (.inr (.inr (.inl (i, j)))) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hU, hVp, hVm, hp, hEV]
  ring

private lemma mpecDualStdMatrix_mulVec_inr (S : Matrix (Fin n_n) (Fin n_d) ℝ)
    (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (z : MPECDualStdVar n_n n_v n_l n_d → ℝ) :
    (mpecDualStdMatrix S E D f g *ᵥ z) (.inr ()) =
      ((Matrix.of fun i j ↦
          z (.inr (.inl (i, j))) - z (.inr (.inr (.inl (i, j)))))ᵀ * S).trace -
        f ⬝ᵥ (fun k ↦ z (.inr (.inr (.inr (.inl k))))) -
        g ⬝ᵥ (fun i ↦ z (.inr (.inr (.inr (.inr i))))) := by
  simp only [mpecDualStdMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, neg_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_neg_distrib, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have htr : (∑ j : Fin n_d, ∑ i : Fin n_n,
      (z (.inr (.inl (i, j))) - z (.inr (.inr (.inl (i, j))))) * S i j) =
      (∑ i : Fin n_n, ∑ j : Fin n_d, S i j * z (.inr (.inl (i, j)))) -
        ∑ i : Fin n_n, ∑ j : Fin n_d, S i j * z (.inr (.inr (.inl (i, j)))) := by
    rw [Finset.sum_comm]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm]
  rw [htr]
  ring

private lemma mpecDualStdCost_dotProduct (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (z : MPECDualStdVar n_n n_v n_l n_d → ℝ) :
    mpecDualStdCost (n_n := n_n) (n_d := n_d) f g ⬝ᵥ z =
      f ⬝ᵥ (fun k ↦ z (.inr (.inr (.inr (.inl k))))) +
        g ⬝ᵥ (fun i ↦ z (.inr (.inr (.inr (.inr i))))) := by
  simp [mpecDualStdCost, dotProduct, Fintype.sum_sum_type]

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma isPrimalFeasible_toMPECDualStdVar {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ} {vStar : ℝ}
    {U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hD : IsFlowDualFeasible E D c U V p q)
    (hGap : vStar + f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * S).trace) :
    LinearProgramming.IsPrimalFeasible (mpecDualStdMatrix S E D f g)
      (mpecDualStdRHS (n_d := n_d) c vStar) (toMPECDualStdVar U V p q) := by
  replace hD := isFlowDualFeasible_iff.mp hD
  have hV_split : (Matrix.of fun i j ↦
      toMPECDualStdVar U V p q (.inr (.inl (i, j))) -
        toMPECDualStdVar U V p q (.inr (.inr (.inl (i, j))))) = V := by
    ext i j
    exact max_sub_max_neg (V i j)
  have hp_id : (fun k ↦ toMPECDualStdVar U V p q (.inr (.inr (.inr (.inl k))))) = p := rfl
  have hq_id : (fun i ↦ toMPECDualStdVar U V p q (.inr (.inr (.inr (.inr i))))) = q := rfl
  refine ⟨funext fun row ↦ ?_, ?_⟩
  · rcases row with ⟨k, j⟩ | ⟨⟩
    · rw [mpecDualStdMatrix_mulVec_inl, hV_split, hq_id]
      change U k j + (Eᵀ * V) k j - p k - (Dᵀ *ᵥ q) k = c k
      have hstat := congr_arg (fun M ↦ M k j) hD.1
      simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, equilibriumLinkTime_apply,
        Matrix.add_apply] at hstat
      linarith
    · rw [mpecDualStdMatrix_mulVec_inr, hV_split, hp_id, hq_id]
      change (Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q = vStar
      linarith
  · rintro (⟨k, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | k | i)
    · exact hD.2.1 k j
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hD.2.2.1 k
    · exact hD.2.2.2 i

/-- For a fixed design-feasible selection matrix `B` under nonnegative candidate capacities
`∀ i j, 0 ≤ P.G i j`, if `B` admits at least one MPEC-feasible completion, then `B` admits an
MPEC-feasible completion minimizing `mpecObj P B p q X` among all MPEC-feasible completions of `B`.
-/
theorem exists_mpec_fiber_optimal_of_feasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : ∀ i j, 0 ≤ P.G i j) {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hfeas : ∃ g p q X U V, IsMPECFeasible P g B p q X U V) :
    ∃ g p q X U V, IsMPECFeasible P g B p q X U V ∧
      ∀ g' p' q' X' U' V', IsMPECFeasible P g' B p' q' X' U' V' →
        mpecObj P B p q X ≤ mpecObj P B p' q' X' := by
  obtain ⟨g₀, p₀, q₀, X₀, U₀, V₀, h₀⟩ := hfeas
  have hg₀_eq : g₀ = selectedCapacity P.G B := h₀.2.2.1
  have hB_des : IsDesignFeasible P B := h₀.2.2.2
  have hg₀_nn : 0 ≤ g₀ :=
    hg₀_eq ▸ selectedCapacity_nonneg hG hB_des.1.isBinaryMatrix.nonneg
  have hf_nn : 0 ≤ P.f := fun k ↦ by
    have hX₀ := isFlowLPFeasible_iff.mp (isPrimalDualFeasible_iff.mp h₀.1).1
    have hflow_nn : 0 ≤ linkTotalFlow X₀ k := by
      rw [linkTotalFlow_apply]
      exact Finset.sum_nonneg fun j _ ↦ hX₀.2.1 k j
    exact hflow_nn.trans (hX₀.2.2.1 k)
  let A_std := mpecDualStdMatrix P.S P.E P.D P.f g₀
  let b_std := mpecDualStdRHS (n_d := n_d) P.c (flowPrimalObj P.c X₀)
  let c_std := mpecDualStdCost (n_n := n_n) (n_d := n_d) P.f g₀
  have hStd₀ : LinearProgramming.IsPrimalFeasible A_std b_std (toMPECDualStdVar U₀ V₀ p₀ q₀) :=
    isPrimalFeasible_toMPECDualStdVar (isPrimalDualFeasible_iff.mp h₀.1).2
      (isZeroDualityGap_iff.mp h₀.2.1)
  have hbdd : BddBelow
      ((c_std ⬝ᵥ ·) '' {z | LinearProgramming.IsPrimalFeasible A_std b_std z}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ c_std ⬝ᵥ z
    rw [mpecDualStdCost_dotProduct]
    exact add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hf_nn k) (hz.2 (.inr (.inr (.inr (.inl k))))))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg₀_nn i) (hz.2 (.inr (.inr (.inr (.inr i))))))
  obtain ⟨z, _, hzOpt, -, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨toMPECDualStdVar U₀ V₀ p₀ q₀, hStd₀⟩ hbdd
  let U : Matrix (Fin n_l) (Fin n_d) ℝ := Matrix.of fun k j ↦ z (.inl (k, j))
  let V : Matrix (Fin n_n) (Fin n_d) ℝ :=
    Matrix.of fun i j ↦ z (.inr (.inl (i, j))) - z (.inr (.inr (.inl (i, j))))
  let p : Fin n_l → ℝ := fun k ↦ z (.inr (.inr (.inr (.inl k))))
  let q : Fin n_v → ℝ := fun i ↦ z (.inr (.inr (.inr (.inr i))))
  have hzFeas := hzOpt.1
  have hD : IsFlowDualFeasible P.E P.D P.c U V p q := by
    rw [isFlowDualFeasible_iff]
    refine ⟨Matrix.ext fun k j ↦ ?_, fun k j ↦ hzFeas.2 (.inl (k, j)),
      fun k ↦ hzFeas.2 (.inr (.inr (.inr (.inl k)))),
      fun i ↦ hzFeas.2 (.inr (.inr (.inr (.inr i))))⟩
    have hkj := congrFun hzFeas.1 (.inl (k, j))
    rw [mpecDualStdMatrix_mulVec_inl] at hkj
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, equilibriumLinkTime_apply,
      Matrix.add_apply]
    change U k j + (P.Eᵀ * V) k j - p k - (P.Dᵀ *ᵥ q) k = P.c k at hkj
    linarith
  have hGap : IsZeroDualityGap P.S P.c P.f g₀ X₀ V p q := by
    rw [isZeroDualityGap_iff]
    have hunit := congrFun hzFeas.1 (.inr ())
    rw [mpecDualStdMatrix_mulVec_inr] at hunit
    change (Vᵀ * P.S).trace - P.f ⬝ᵥ p - g₀ ⬝ᵥ q = flowPrimalObj P.c X₀ at hunit
    linarith
  have hMPEC : IsMPECFeasible P g₀ B p q X₀ U V :=
    ⟨isPrimalDualFeasible_iff.mpr ⟨(isPrimalDualFeasible_iff.mp h₀.1).1, hD⟩,
      hGap, hg₀_eq, hB_des⟩
  refine ⟨g₀, p, q, X₀, U, V, hMPEC, fun g' p' q' X' U' V' h' ↦ ?_⟩
  have hg'_eq : g' = g₀ := h'.2.2.1.trans hg₀_eq.symm
  rw [hg'_eq] at h'
  have hEqX : flowPrimalObj P.c X' = flowPrimalObj P.c X₀ :=
    le_antisymm
      ((isStaticEquilibrium_iff.mp h'.isStaticEquilibrium).2 X₀
        (isPrimalDualFeasible_iff.mp h₀.1).1)
      ((isStaticEquilibrium_iff.mp h₀.isStaticEquilibrium).2 X'
        (isPrimalDualFeasible_iff.mp h'.1).1)
  have hGap' : flowPrimalObj P.c X₀ + P.f ⬝ᵥ p' + g₀ ⬝ᵥ q' = (V'ᵀ * P.S).trace := by
    linarith [isZeroDualityGap_iff.mp h'.2.1, hEqX]
  have hStd' : LinearProgramming.IsPrimalFeasible A_std b_std (toMPECDualStdVar U' V' p' q') :=
    isPrimalFeasible_toMPECDualStdVar (isPrimalDualFeasible_iff.mp h'.1).2 hGap'
  have hle := hzOpt.2 (toMPECDualStdVar U' V' p' q') hStd'
  rw [mpecDualStdCost_dotProduct, mpecDualStdCost_dotProduct] at hle
  change P.f ⬝ᵥ p + g₀ ⬝ᵥ q ≤ P.f ⬝ᵥ p' + g₀ ⬝ᵥ q' at hle
  rw [hMPEC.mpecObj_eq_linear, h'.mpecObj_eq_linear, hEqX]
  linarith

private structure MPECFiberWitness (n_n n_v n_l n_d : ℕ) where
  g : Fin n_v → ℝ
  p : Fin n_l → ℝ
  q : Fin n_v → ℝ
  X : Matrix (Fin n_l) (Fin n_d) ℝ
  U : Matrix (Fin n_l) (Fin n_d) ℝ
  V : Matrix (Fin n_n) (Fin n_d) ℝ

/-- Global MPEC attainment: whenever `∀ i j, 0 ≤ P.G i j` and the vertiport-selection MPEC admits
at least one feasible solution, it attains a global optimal solution. -/
theorem exists_isMPECOptimal_of_feasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : ∀ i j, 0 ≤ P.G i j)
    (hfeas : ∃ g B p q X U V, IsMPECFeasible P g B p q X U V) :
    ∃ g B p q X U V, IsMPECOptimal P g B p q X U V := by
  classical
  let FeasB : Finset {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} :=
    Finset.univ.filter fun B ↦ ∃ g p q X U V, IsMPECFeasible P g B.1 p q X U V
  obtain ⟨g₀, B₀, p₀, q₀, X₀, U₀, V₀, h₀⟩ := hfeas
  have hFeasB_ne : FeasB.Nonempty :=
    ⟨⟨B₀, h₀.2.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₀, p₀, q₀, X₀, U₀, V₀, h₀⟩⟩
  have hFiber : ∀ B ∈ FeasB, ∃ w : MPECFiberWitness n_n n_v n_l n_d,
      IsMPECFeasible P w.g B.1 w.p w.q w.X w.U w.V ∧
        ∀ g' p' q' X' U' V', IsMPECFeasible P g' B.1 p' q' X' U' V' →
          mpecObj P B.1 w.p w.q w.X ≤ mpecObj P B.1 p' q' X' := fun B hB ↦ by
    obtain ⟨g, p, q, X, U, V, h1, h2⟩ :=
      exists_mpec_fiber_optimal_of_feasible hG (Finset.mem_filter.mp hB).2
    exact ⟨⟨g, p, q, X, U, V⟩, h1, h2⟩
  let valB (B : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B}) : ℝ :=
    if hB : B ∈ FeasB then mpecObj P B.1 (hFiber B hB).choose.p (hFiber B hB).choose.q
      (hFiber B hB).choose.X else 0
  obtain ⟨BStar, hBStar_mem, hBStar_min⟩ := Finset.exists_min_image FeasB valB hFeasB_ne
  let wStar := (hFiber BStar hBStar_mem).choose
  have hwStar := (hFiber BStar hBStar_mem).choose_spec
  refine ⟨wStar.g, BStar.1, wStar.p, wStar.q, wStar.X, wStar.U, wStar.V, hwStar.1,
    fun g' B' p' q' X' U' V' h' ↦ ?_⟩
  let B'Sub : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} := ⟨B', h'.2.2.2.1⟩
  have hB'Sub_mem : B'Sub ∈ FeasB :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g', p', q', X', U', V', h'⟩
  have h1 : mpecObj P BStar.1 wStar.p wStar.q wStar.X = valB BStar := by
    simp [valB, hBStar_mem, wStar]
  have h2 : valB BStar ≤ valB B'Sub := hBStar_min B'Sub hB'Sub_mem
  have h3 : valB B'Sub ≤ mpecObj P B' p' q' X' := by
    simp only [valB, hB'Sub_mem, ↓reduceDIte]
    exact (hFiber B'Sub hB'Sub_mem).choose_spec.2 g' p' q' X' U' V' h'
  linarith

end MPEC

/-! ### 4. Equivalent MILP reformulation and Big-$M$ optimality transfer -/

section MILP

variable {n_n n_v n_l n_d n_c n_b : ℕ}

/-- Linearized MILP objective
`flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y + P.ω * selectionCost P.K B`. -/
def milpObj (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) : ℝ :=
  flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y + P.ω * selectionCost P.K B

lemma milpObj_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    milpObj P B p Y X =
      flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y + P.ω * selectionCost P.K B := by rfl

@[grind =] lemma milpObj_eq (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    milpObj P B p Y X =
      flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y + P.ω * selectionCost P.K B := by rfl

/-- Feasibility for the Big-$M$ Mixed-Integer Linear Program reformulation with scalar parameter
`μ : ℝ`. -/
def IsMILPFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (μ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X U : Matrix (Fin n_l) (Fin n_d) ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  IsPrimalDualFeasible P.S P.E P.D P.c P.f (selectedCapacity P.G B) X U V p q ∧
    flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y = (Vᵀ * P.S).trace ∧
    (∀ i j, 0 ≤ P.G i j * q i - Y i j) ∧
    (∀ i j, P.G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧
    (∀ i j, 0 ≤ Y i j) ∧
    (∀ i j, Y i j ≤ μ * B i j) ∧
    IsDesignFeasible P B

lemma isMILPFeasible_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (μ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X U : Matrix (Fin n_l) (Fin n_d) ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsMILPFeasible P μ B p q Y X U V =
      (IsPrimalDualFeasible P.S P.E P.D P.c P.f (selectedCapacity P.G B) X U V p q ∧
        flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y = (Vᵀ * P.S).trace ∧
        (∀ i j, 0 ≤ P.G i j * q i - Y i j) ∧
        (∀ i j, P.G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧
        (∀ i j, 0 ≤ Y i j) ∧
        (∀ i j, Y i j ≤ μ * B i j) ∧
        IsDesignFeasible P B) := by rfl

@[grind =]
lemma isMILPFeasible_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b} {μ : ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMILPFeasible P μ B p q Y X U V ↔
      IsPrimalDualFeasible P.S P.E P.D P.c P.f (selectedCapacity P.G B) X U V p q ∧
        flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y = (Vᵀ * P.S).trace ∧
        (∀ i j, 0 ≤ P.G i j * q i - Y i j) ∧
        (∀ i j, P.G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧
        (∀ i j, 0 ≤ Y i j) ∧
        (∀ i j, Y i j ≤ μ * B i j) ∧
        IsDesignFeasible P B := .rfl

/-- Expanded constraint-by-constraint characterization of `IsMILPFeasible` matching every linear
and binary constraint of the MILP formulation. -/
theorem isMILPFeasible_expanded_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b} {μ : ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMILPFeasible P μ B p q Y X U V ↔
      P.E * X = P.S ∧ linkTotalFlow X ≤ P.f ∧
        P.D *ᵥ linkTotalFlow X ≤ (P.G ⊙ B) *ᵥ (1 : Fin n_c → ℝ) ∧
        Matrix.vecMulVec (equilibriumLinkTime P.D P.c p q) (1 : Fin n_d → ℝ) = P.Eᵀ * V + U ∧
        (∀ k j, 0 ≤ X k j) ∧ (∀ k j, 0 ≤ U k j) ∧ 0 ≤ p ∧ 0 ≤ q ∧
        flowPrimalObj P.c X + P.f ⬝ᵥ p + matrixSum Y = (Vᵀ * P.S).trace ∧
        (∀ i j, 0 ≤ P.G i j * q i - Y i j) ∧
        (∀ i j, P.G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧
        B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 ∧ selectionCost P.K B ≤ P.γ ∧
        (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, Y i j ≤ μ * B i j) ∧
        P.A *ᵥ vecMat B ≤ P.b ∧ IsBinaryMatrix B := by
  rw [isMILPFeasible_iff, isPrimalDualFeasible_iff, isFlowLPFeasible_iff, isFlowDualFeasible_iff,
    selectedCapacity_def, isDesignFeasible_iff, isSelectionMatrix_iff, isBudgetFeasible_iff,
    isLogicalFeasible_iff]
  tauto

/-- Every MILP-feasible solution satisfies `IsLinearizedProductEq P.G μ (matrixSum Y) q B Y`. -/
theorem IsMILPFeasible.isLinearizedProductEq {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V) :
    IsLinearizedProductEq P.G μ (matrixSum Y) q B Y := by
  rw [isMILPFeasible_iff] at h
  have hD := isFlowDualFeasible_iff.mp (isPrimalDualFeasible_iff.mp h.1).2
  rw [isLinearizedProductEq_iff]
  exact ⟨rfl, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1, hD.2.2.2⟩

/-- In any MILP-feasible solution, `Y` is uniquely determined as `bilinearAuxMatrix P.G q B`. -/
theorem IsMILPFeasible.eq_bilinearAuxMatrix {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V) :
    Y = bilinearAuxMatrix P.G q B :=
  h.isLinearizedProductEq.eq_bilinearAuxMatrix

/-- Every MILP-feasible solution enforces the elementwise Big-$M$ bound `P.G i j * q i ≤ μ`. -/
theorem IsMILPFeasible.mul_le_mu {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V)
    (i : Fin n_v) (j : Fin n_c) :
    P.G i j * q i ≤ μ :=
  h.isLinearizedProductEq.mul_le_mu i j

/-- Unconditional soundness from MILP to MPEC: for any `μ : ℝ` (with no assumptions on `μ` or
`P.G`), every MILP-feasible solution projects via `g := selectedCapacity P.G B` to an MPEC-feasible
solution. -/
theorem IsMILPFeasible.to_isMPECFeasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V) :
    IsMPECFeasible P (selectedCapacity P.G B) B p q X U V := by
  have hbil := isBilinearProductEq_iff.mp h.isLinearizedProductEq.to_isBilinearProductEq
  rw [isMILPFeasible_iff] at h
  refine ⟨h.1, ?_, rfl, h.2.2.2.2.2.2⟩
  rw [isZeroDualityGap_iff, ← hbil.1, h.2.1]

/-- At every MILP-feasible solution, the linearized objective `milpObj P B p Y X` equals the
bilinear MPEC objective `mpecObj P B p q X`. -/
theorem IsMILPFeasible.milpObj_eq_mpecObj {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V) :
    milpObj P B p Y X = mpecObj P B p q X := by
  have hbil := isBilinearProductEq_iff.mp h.isLinearizedProductEq.to_isBilinearProductEq
  rw [milpObj_def, h.to_isMPECFeasible.mpecObj_eq_linear, hbil.1]

/-- Every MILP-feasible flow matrix `X` is a static traffic equilibrium for
`selectedCapacity P.G B`. -/
theorem IsMILPFeasible.isStaticEquilibrium {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {μ : ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} (h : IsMILPFeasible P μ B p q Y X U V) :
    IsStaticEquilibrium P.S P.E P.D P.c P.f (selectedCapacity P.G B) X :=
  h.to_isMPECFeasible.isStaticEquilibrium

/-- Lifting MPEC feasibility to MILP feasibility: under `IsPositiveMatrix P.G`, any MPEC-feasible
solution satisfying `∀ i j, P.G i j * q i ≤ μ` lifts via `Y := bilinearAuxMatrix P.G q B` to a
MILP-feasible solution with equal objective value. -/
theorem IsMPECFeasible.to_isMILPFeasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : IsPositiveMatrix P.G) {μ : ℝ}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (h : IsMPECFeasible P g B p q X U V)
    (hbound : ∀ i j, P.G i j * q i ≤ μ) :
    IsMILPFeasible P μ B p q (bilinearAuxMatrix P.G q B) X U V := by
  have hMPEC := isMPECFeasible_iff.mp h
  have hD := isFlowDualFeasible_iff.mp (isPrimalDualFeasible_iff.mp hMPEC.1).2
  have hbil : IsBilinearProductEq P.G (g ⬝ᵥ q) q B g :=
    isBilinearProductEq_iff.mpr ⟨rfl, hMPEC.2.2.1, hMPEC.2.2.2.1, hD.2.2.2⟩
  obtain ⟨Y, hY⟩ :=
    (exists_linearized_iff_bilinear_and_bound hG μ (g ⬝ᵥ q) q B).mpr ⟨⟨g, hbil⟩, hbound⟩
  have hY_eq := hY.eq_bilinearAuxMatrix
  rw [hY_eq] at hY
  have hLin := isLinearizedProductEq_iff.mp hY
  rw [isMILPFeasible_iff, ← hMPEC.2.2.1]
  refine ⟨hMPEC.1, ?_, hLin.2.2.2.2.1, hLin.2.2.2.2.2.1, hLin.2.1, hLin.2.2.1, hMPEC.2.2.2⟩
  rw [← hLin.1, isZeroDualityGap_iff.mp hMPEC.2.1]

/-- Global optimality for the Big-$M$ MILP reformulation at parameter `μ`. -/
def IsMILPOptimal (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (μ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X U : Matrix (Fin n_l) (Fin n_d) ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  IsMILPFeasible P μ B p q Y X U V ∧
    ∀ B' p' q' Y' X' U' V', IsMILPFeasible P μ B' p' q' Y' X' U' V' →
      milpObj P B p Y X ≤ milpObj P B' p' Y' X'

lemma isMILPOptimal_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (μ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ)
    (Y : Matrix (Fin n_v) (Fin n_c) ℝ) (X U : Matrix (Fin n_l) (Fin n_d) ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsMILPOptimal P μ B p q Y X U V =
      (IsMILPFeasible P μ B p q Y X U V ∧
        ∀ B' p' q' Y' X' U' V', IsMILPFeasible P μ B' p' q' Y' X' U' V' →
          milpObj P B p Y X ≤ milpObj P B' p' Y' X') := by rfl

@[grind =] lemma isMILPOptimal_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b} {μ : ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsMILPOptimal P μ B p q Y X U V ↔
      IsMILPFeasible P μ B p q Y X U V ∧
        ∀ B' p' q' Y' X' U' V', IsMILPFeasible P μ B' p' q' Y' X' U' V' →
          milpObj P B p Y X ≤ milpObj P B' p' Y' X' := .rfl

/-- Bidirectional MPEC--MILP global optimality transfer under a Big-$M$ bound on an MPEC global
optimizer: if `(g*, B*, p*, q*, X*, U*, V*)` is MPEC-optimal with `∀ i j, P.G i j * q* i ≤ μ` and
`IsPositiveMatrix P.G`, then `(B*, p*, q*, bilinearAuxMatrix P.G q* B*, X*, U*, V*)` is
MILP-optimal at `μ`, and conversely every MILP-optimal solution at `μ` projects to an MPEC-optimal
solution with identical optimal objective value. -/
theorem isMPECOptimal_and_isMILPOptimal_of_bound {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : IsPositiveMatrix P.G) {μ : ℝ}
    {gStar : Fin n_v → ℝ} {BStar : Matrix (Fin n_v) (Fin n_c) ℝ}
    {pStar : Fin n_l → ℝ} {qStar : Fin n_v → ℝ}
    {XStar UStar : Matrix (Fin n_l) (Fin n_d) ℝ} {VStar : Matrix (Fin n_n) (Fin n_d) ℝ}
    (hOpt : IsMPECOptimal P gStar BStar pStar qStar XStar UStar VStar)
    (hbound : ∀ i j, P.G i j * qStar i ≤ μ) :
    IsMILPOptimal P μ BStar pStar qStar (bilinearAuxMatrix P.G qStar BStar) XStar UStar VStar ∧
      ∀ B p q Y X U V, IsMILPOptimal P μ B p q Y X U V →
        IsMPECOptimal P (selectedCapacity P.G B) B p q X U V ∧
          milpObj P B p Y X = mpecObj P BStar pStar qStar XStar := by
  have hMILPStar :
      IsMILPFeasible P μ BStar pStar qStar (bilinearAuxMatrix P.G qStar BStar) XStar UStar VStar :=
    hOpt.1.to_isMILPFeasible hG hbound
  refine ⟨⟨hMILPStar, fun B' p' q' Y' X' U' V' h' ↦ ?_⟩, fun B p q Y X U V hMILPOpt ↦ ?_⟩
  · rw [hMILPStar.milpObj_eq_mpecObj, h'.milpObj_eq_mpecObj]
    exact hOpt.2 _ B' p' q' X' U' V' h'.to_isMPECFeasible
  · have hMPEC : IsMPECFeasible P (selectedCapacity P.G B) B p q X U V :=
      hMILPOpt.1.to_isMPECFeasible
    have hle1 : milpObj P B p Y X ≤
        milpObj P BStar pStar (bilinearAuxMatrix P.G qStar BStar) XStar :=
      hMILPOpt.2 BStar pStar qStar _ XStar UStar VStar hMILPStar
    rw [hMILPStar.milpObj_eq_mpecObj] at hle1
    have hle2 : mpecObj P BStar pStar qStar XStar ≤ mpecObj P B p q X :=
      hOpt.2 _ B p q X U V hMPEC
    have hEqVal : milpObj P B p Y X = mpecObj P BStar pStar qStar XStar :=
      le_antisymm hle1 (hle2.trans_eq hMILPOpt.1.milpObj_eq_mpecObj.symm)
    refine ⟨⟨hMPEC, fun g' B' p' q' X' U' V' h' ↦ ?_⟩, hEqVal⟩
    calc mpecObj P B p q X
        = milpObj P B p Y X := hMILPOpt.1.milpObj_eq_mpecObj.symm
      _ = mpecObj P BStar pStar qStar XStar := hEqVal
      _ ≤ mpecObj P B' p' q' X' := hOpt.2 g' B' p' q' X' U' V' h'

/-- Soundness of the empirical Big-$M$ choice `μ = empiricalBigM hn_v hn_c P.G qBar` from MILP
optimality to MPEC optimality whenever some MPEC global optimizer has vertiport delays bounded by
`qBar`. -/
theorem isMPECOptimal_of_isMILPOptimal_empiricalBigM {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hn_v : 0 < n_v) (hn_c : 0 < n_c) (hG : IsOrderedCapacityGrid P.G)
    {qBar : ℝ} (hqBar : 0 ≤ qBar)
    {gStar : Fin n_v → ℝ} {BStar : Matrix (Fin n_v) (Fin n_c) ℝ}
    {pStar : Fin n_l → ℝ} {qStar : Fin n_v → ℝ}
    {XStar UStar : Matrix (Fin n_l) (Fin n_d) ℝ} {VStar : Matrix (Fin n_n) (Fin n_d) ℝ}
    (hOpt : IsMPECOptimal P gStar BStar pStar qStar XStar UStar VStar)
    (hq_ub : ∀ i, qStar i ≤ qBar)
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {Y : Matrix (Fin n_v) (Fin n_c) ℝ} {X U : Matrix (Fin n_l) (Fin n_d) ℝ}
    {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (hMILP : IsMILPOptimal P (empiricalBigM hn_v hn_c P.G qBar) B p q Y X U V) :
    IsMPECOptimal P (selectedCapacity P.G B) B p q X U V ∧
      milpObj P B p Y X = mpecObj P BStar pStar qStar XStar := by
  have hbound : ∀ i j, P.G i j * qStar i ≤ empiricalBigM hn_v hn_c P.G qBar := fun i j ↦ by
    rw [empiricalBigM_def]
    calc P.G i j * qStar i
        ≤ P.G i j * qBar :=
          mul_le_mul_of_nonneg_left (hq_ub i) (hG.to_isPositiveMatrix.nonneg i j)
      _ ≤ P.G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ * qBar :=
          mul_le_mul_of_nonneg_right (hG.le_last hn_c i j) hqBar
      _ = qBar * P.G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ := mul_comm _ _
      _ ≤ qBar * Finset.univ.sup' ⟨⟨0, hn_v⟩, Finset.mem_univ _⟩
            (fun i' : Fin n_v ↦ P.G i' ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i' : Fin n_v ↦ P.G i' ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
              (Finset.mem_univ i)) hqBar
  exact (isMPECOptimal_and_isMILPOptimal_of_bound hG.to_isPositiveMatrix hOpt hbound).2
    B p q Y X U V hMILP

/-- Lifting an MPEC global optimizer with delays bounded by `qBar` directly to a MILP global
optimizer at `μ = empiricalBigM hn_v hn_c P.G qBar`. -/
theorem isMILPOptimal_of_isMPECOptimal_empiricalBigM {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hn_v : 0 < n_v) (hn_c : 0 < n_c) (hG : IsOrderedCapacityGrid P.G)
    {qBar : ℝ} (hqBar : 0 ≤ qBar)
    {gStar : Fin n_v → ℝ} {BStar : Matrix (Fin n_v) (Fin n_c) ℝ}
    {pStar : Fin n_l → ℝ} {qStar : Fin n_v → ℝ}
    {XStar UStar : Matrix (Fin n_l) (Fin n_d) ℝ} {VStar : Matrix (Fin n_n) (Fin n_d) ℝ}
    (hOpt : IsMPECOptimal P gStar BStar pStar qStar XStar UStar VStar)
    (hq_ub : ∀ i, qStar i ≤ qBar) :
    IsMILPOptimal P (empiricalBigM hn_v hn_c P.G qBar) BStar pStar qStar
      (bilinearAuxMatrix P.G qStar BStar) XStar UStar VStar := by
  have hbound : ∀ i j, P.G i j * qStar i ≤ empiricalBigM hn_v hn_c P.G qBar := fun i j ↦ by
    rw [empiricalBigM_def]
    calc P.G i j * qStar i
        ≤ P.G i j * qBar :=
          mul_le_mul_of_nonneg_left (hq_ub i) (hG.to_isPositiveMatrix.nonneg i j)
      _ ≤ P.G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ * qBar :=
          mul_le_mul_of_nonneg_right (hG.le_last hn_c i j) hqBar
      _ = qBar * P.G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ := mul_comm _ _
      _ ≤ qBar * Finset.univ.sup' ⟨⟨0, hn_v⟩, Finset.mem_univ _⟩
            (fun i' : Fin n_v ↦ P.G i' ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i' : Fin n_v ↦ P.G i' ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
              (Finset.mem_univ i)) hqBar
  exact (isMPECOptimal_and_isMILPOptimal_of_bound hG.to_isPositiveMatrix hOpt hbound).1

/-- Main MPEC--MILP global optimality equivalence theorem: under `IsPositiveMatrix P.G` and MPEC
feasibility, there exists a positive threshold `μ₀ > 0` such that for every `μ ≥ μ₀`, the MILP
attains a global optimum and every MILP global optimum maps directly to an MPEC global optimum with
identical objective value. -/
theorem exists_pos_mu_milp_optimal_equiv {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : IsPositiveMatrix P.G)
    (hfeas : ∃ g B p q X U V, IsMPECFeasible P g B p q X U V) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
      (∃ B p q Y X U V, IsMILPOptimal P μ B p q Y X U V) ∧
      (∀ B p q Y X U V, IsMILPOptimal P μ B p q Y X U V →
        IsMPECOptimal P (selectedCapacity P.G B) B p q X U V ∧
          milpObj P B p Y X = mpecObj P B p q X) := by
  obtain ⟨gStar, BStar, pStar, qStar, XStar, UStar, VStar, hOpt⟩ :=
    exists_isMPECOptimal_of_feasible hG.nonneg hfeas
  have hqStar_nn : 0 ≤ qStar :=
    (isFlowDualFeasible_iff.mp (isPrimalDualFeasible_iff.mp hOpt.1.1).2).2.2.2
  let μ₀ : ℝ := 1 + ∑ i : Fin n_v, ∑ j : Fin n_c, P.G i j * qStar i
  have hsum_nn : 0 ≤ ∑ i : Fin n_v, ∑ j : Fin n_c, P.G i j * qStar i :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hG.nonneg i j) (hqStar_nn i)
  refine ⟨μ₀, by linarith, fun μ hμ ↦ ?_⟩
  have hbound : ∀ i j, P.G i j * qStar i ≤ μ := fun i j ↦ by
    have hij_row : P.G i j * qStar i ≤ ∑ j' : Fin n_c, P.G i j' * qStar i :=
      Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hG.nonneg i j') (hqStar_nn i))
        (Finset.mem_univ j)
    have hrow_all : ∑ j' : Fin n_c, P.G i j' * qStar i ≤
        ∑ i' : Fin n_v, ∑ j' : Fin n_c, P.G i' j' * qStar i' :=
      Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hG.nonneg i' j') (hqStar_nn i'))
        (Finset.mem_univ i)
    linarith
  have hTransfer := isMPECOptimal_and_isMILPOptimal_of_bound hG hOpt hbound
  exact ⟨⟨BStar, pStar, qStar, bilinearAuxMatrix P.G qStar BStar, XStar, UStar, VStar,
    hTransfer.1⟩, fun B p q Y X U V hMILP ↦
      ⟨(hTransfer.2 B p q Y X U V hMILP).1, hMILP.1.milpObj_eq_mpecObj⟩⟩

/-- Full two-way `(B, X)` optimal design-and-equilibrium bijection between MPEC and MILP:
under `IsPositiveMatrix P.G` and MPEC feasibility, there exists a positive threshold `μ₀ > 0` such
that for every `μ ≥ μ₀`, a pair `(B, X)` extends to a global MPEC optimum iff it extends to a
global MILP optimum at `μ`. -/
theorem exists_pos_mu_mpec_milp_design_flow_equiv {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (hG : IsPositiveMatrix P.G)
    (hfeas : ∃ g B p q X U V, IsMPECFeasible P g B p q X U V) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
      ∀ (B : Matrix (Fin n_v) (Fin n_c) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ),
        (∃ g p q U V, IsMPECOptimal P g B p q X U V) ↔
          (∃ p q Y U V, IsMILPOptimal P μ B p q Y X U V) := by
  classical
  let FeasB : Finset {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} :=
    Finset.univ.filter fun B ↦ ∃ g p q X U V, IsMPECFeasible P g B.1 p q X U V
  obtain ⟨g₀, B₀, p₀, q₀, X₀, U₀, V₀, h₀⟩ := hfeas
  have hFeasB_ne : FeasB.Nonempty :=
    ⟨⟨B₀, h₀.2.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₀, p₀, q₀, X₀, U₀, V₀, h₀⟩⟩
  have hFiber : ∀ B ∈ FeasB, ∃ w : MPECFiberWitness n_n n_v n_l n_d,
      IsMPECFeasible P w.g B.1 w.p w.q w.X w.U w.V ∧
        ∀ g' p' q' X' U' V', IsMPECFeasible P g' B.1 p' q' X' U' V' →
          mpecObj P B.1 w.p w.q w.X ≤ mpecObj P B.1 p' q' X' := fun B hB ↦ by
    obtain ⟨g, p, q, X, U, V, h1, h2⟩ :=
      exists_mpec_fiber_optimal_of_feasible hG.nonneg (Finset.mem_filter.mp hB).2
    exact ⟨⟨g, p, q, X, U, V⟩, h1, h2⟩
  let fiberBound (B : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B}) : ℝ :=
    if hB : B ∈ FeasB then ∑ i : Fin n_v, ∑ j : Fin n_c, P.G i j * (hFiber B hB).choose.q i
    else 0
  have hfiberBound_nn : ∀ B, 0 ≤ fiberBound B := fun B ↦ by
    by_cases hB : B ∈ FeasB
    · simp only [fiberBound, hB, ↓reduceDIte]
      have hq_nn : 0 ≤ (hFiber B hB).choose.q :=
        (isFlowDualFeasible_iff.mp
          (isPrimalDualFeasible_iff.mp (hFiber B hB).choose_spec.1.1).2).2.2.2
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hG.nonneg i j) (hq_nn i)
    · simp [fiberBound, hB]
  let valB (B : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B}) : ℝ :=
    if hB : B ∈ FeasB then mpecObj P B.1 (hFiber B hB).choose.p (hFiber B hB).choose.q
      (hFiber B hB).choose.X else 0
  obtain ⟨BStar, hBStar_mem, hBStar_min⟩ := Finset.exists_min_image FeasB valB hFeasB_ne
  let wStar := (hFiber BStar hBStar_mem).choose
  have hwStar := (hFiber BStar hBStar_mem).choose_spec
  have hStarOpt : IsMPECOptimal P wStar.g BStar.1 wStar.p wStar.q wStar.X wStar.U wStar.V := by
    refine ⟨hwStar.1, fun g' B' p' q' X' U' V' h' ↦ ?_⟩
    let B'Sub : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} := ⟨B', h'.2.2.2.1⟩
    have hB'Sub_mem : B'Sub ∈ FeasB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g', p', q', X', U', V', h'⟩
    have h1 : mpecObj P BStar.1 wStar.p wStar.q wStar.X = valB BStar := by
      simp [valB, hBStar_mem, wStar]
    have h2 : valB BStar ≤ valB B'Sub := hBStar_min B'Sub hB'Sub_mem
    have h3 : valB B'Sub ≤ mpecObj P B' p' q' X' := by
      simp only [valB, hB'Sub_mem, ↓reduceDIte]
      exact (hFiber B'Sub hB'Sub_mem).choose_spec.2 g' p' q' X' U' V' h'
    linarith
  let μ₀ : ℝ := 1 + ∑ B ∈ FeasB, fiberBound B
  have hsum_nn : 0 ≤ ∑ B ∈ FeasB, fiberBound B :=
    Finset.sum_nonneg fun B _ ↦ hfiberBound_nn B
  have hbound_mem : ∀ (B) (hB : B ∈ FeasB), ∀ μ : ℝ, μ₀ ≤ μ →
      ∀ i j, P.G i j * (hFiber B hB).choose.q i ≤ μ := fun B hB μ hμ i j ↦ by
    have hq_nn : 0 ≤ (hFiber B hB).choose.q :=
      (isFlowDualFeasible_iff.mp
        (isPrimalDualFeasible_iff.mp (hFiber B hB).choose_spec.1.1).2).2.2.2
    have hij_row : P.G i j * (hFiber B hB).choose.q i ≤
        ∑ j' : Fin n_c, P.G i j' * (hFiber B hB).choose.q i :=
      Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hG.nonneg i j') (hq_nn i)) (Finset.mem_univ j)
    have hrow_all : ∑ j' : Fin n_c, P.G i j' * (hFiber B hB).choose.q i ≤ fiberBound B := by
      simp only [fiberBound, hB, ↓reduceDIte]
      exact Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hG.nonneg i' j') (hq_nn i'))
        (Finset.mem_univ i)
    have hB_sum : fiberBound B ≤ ∑ B' ∈ FeasB, fiberBound B' :=
      Finset.single_le_sum (fun B' _ ↦ hfiberBound_nn B') hB
    linarith
  refine ⟨μ₀, by linarith, fun μ hμ B X ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨g, p, q, U, V, hOpt⟩
    let BSub : {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} := ⟨B, hOpt.1.2.2.2.1⟩
    have hBSub_mem : BSub ∈ FeasB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, p, q, X, U, V, hOpt.1⟩
    let w := (hFiber BSub hBSub_mem).choose
    have hw := (hFiber BSub hBSub_mem).choose_spec
    have hwg : w.g = g := hw.1.2.2.1.trans hOpt.1.2.2.1.symm
    have hEqX : flowPrimalObj P.c X = flowPrimalObj P.c w.X := by
      have hw1 := isStaticEquilibrium_iff.mp (hwg ▸ hw.1.isStaticEquilibrium)
      have hX1 := isStaticEquilibrium_iff.mp hOpt.1.isStaticEquilibrium
      have hwgX : IsFlowLPFeasible P.S P.E P.D P.f g w.X :=
        hwg ▸ (isPrimalDualFeasible_iff.mp hw.1.1).1
      exact le_antisymm (hX1.2 w.X hwgX) (hw1.2 X (isPrimalDualFeasible_iff.mp hOpt.1.1).1)
    have hGap_wX : IsZeroDualityGap P.S P.c P.f g X w.V w.p w.q := by
      rw [isZeroDualityGap_iff]
      have hGap_w := isZeroDualityGap_iff.mp hw.1.2.1
      rw [hwg] at hGap_w
      linarith [hEqX]
    have hFeas_wX : IsMPECFeasible P g B w.p w.q X w.U w.V :=
      ⟨isPrimalDualFeasible_iff.mpr
        ⟨(isPrimalDualFeasible_iff.mp hOpt.1.1).1, (isPrimalDualFeasible_iff.mp hw.1.1).2⟩,
        hGap_wX, hOpt.1.2.2.1, hOpt.1.2.2.2⟩
    have hObjEq : mpecObj P B w.p w.q X = mpecObj P B w.p w.q w.X := by
      rw [hFeas_wX.mpecObj_eq_linear, hw.1.mpecObj_eq_linear, hwg, hEqX]
    have hOpt_wX : IsMPECOptimal P g B w.p w.q X w.U w.V := by
      refine ⟨hFeas_wX, fun g' B' p' q' X' U' V' h' ↦ ?_⟩
      have hle_fiber : mpecObj P B w.p w.q w.X ≤ mpecObj P B p q X :=
        hw.2 g p q X U V hOpt.1
      have hle_opt : mpecObj P B p q X ≤ mpecObj P B' p' q' X' :=
        hOpt.2 g' B' p' q' X' U' V' h'
      linarith
    have hMILP_wX := (isMPECOptimal_and_isMILPOptimal_of_bound hG hOpt_wX
      (hbound_mem BSub hBSub_mem μ hμ)).1
    exact ⟨w.p, w.q, bilinearAuxMatrix P.G w.q B, w.U, w.V, hMILP_wX⟩
  · rintro ⟨p, q, Y, U, V, hMILP⟩
    have hTransfer := isMPECOptimal_and_isMILPOptimal_of_bound hG hStarOpt
      (hbound_mem BStar hBStar_mem μ hμ)
    exact ⟨selectedCapacity P.G B, p, q, U, V, (hTransfer.2 B p q Y X U V hMILP).1⟩

end MILP

/-! ### 5. Knapsack benchmark problem and destination-demand heuristic -/

section Knapsack

variable {n_n n_v n_l n_d n_c n_b : ℕ}

/-- Linear value objective `w ⬝ᵥ g` (`wᵀ g`) of the Knapsack vertiport-selection benchmark. -/
def knapsackObj (w g : Fin n_v → ℝ) : ℝ := w ⬝ᵥ g

lemma knapsackObj_def (w g : Fin n_v → ℝ) : knapsackObj w g = w ⬝ᵥ g := by rfl

@[grind =] lemma knapsackObj_eq (w g : Fin n_v → ℝ) : knapsackObj w g = w ⬝ᵥ g := by rfl

/-- Feasibility of `(g, B)` for the Knapsack vertiport-selection benchmark:
`g = selectedCapacity P.G B` and `IsDesignFeasible P B`. -/
def IsKnapsackFeasible (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  g = selectedCapacity P.G B ∧ IsDesignFeasible P B

lemma isKnapsackFeasible_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsKnapsackFeasible P g B = (g = selectedCapacity P.G B ∧ IsDesignFeasible P B) := by rfl

@[grind =] lemma isKnapsackFeasible_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsKnapsackFeasible P g B ↔ g = selectedCapacity P.G B ∧ IsDesignFeasible P B := .rfl

/-- Expanded constraint-by-constraint characterization of `IsKnapsackFeasible` matching the
discrete capacity, budget, and logical constraints of the Knapsack formulation. -/
theorem isKnapsackFeasible_expanded_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsKnapsackFeasible P g B ↔
      g = (P.G ⊙ B) *ᵥ (1 : Fin n_c → ℝ) ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 ∧
        selectionCost P.K B ≤ P.γ ∧ P.A *ᵥ vecMat B ≤ P.b ∧ IsBinaryMatrix B := by
  rw [isKnapsackFeasible_iff, selectedCapacity_def, isDesignFeasible_iff, isSelectionMatrix_iff,
    isBudgetFeasible_iff, isLogicalFeasible_iff]
  tauto

/-- Global optimality (maximization of `knapsackObj w g`) for the Knapsack vertiport-selection
benchmark. -/
def IsKnapsackOptimal (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (w : Fin n_v → ℝ)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  IsKnapsackFeasible P g B ∧
    ∀ g' B', IsKnapsackFeasible P g' B' → knapsackObj w g' ≤ knapsackObj w g

lemma isKnapsackOptimal_def (P : VertiportProblem n_n n_v n_l n_d n_c n_b) (w : Fin n_v → ℝ)
    (g : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsKnapsackOptimal P w g B =
      (IsKnapsackFeasible P g B ∧
        ∀ g' B', IsKnapsackFeasible P g' B' → knapsackObj w g' ≤ knapsackObj w g) := by rfl

@[grind =]
lemma isKnapsackOptimal_iff {P : VertiportProblem n_n n_v n_l n_d n_c n_b} {w : Fin n_v → ℝ}
    {g : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsKnapsackOptimal P w g B ↔
      IsKnapsackFeasible P g B ∧
        ∀ g' B', IsKnapsackFeasible P g' B' → knapsackObj w g' ≤ knapsackObj w g := .rfl

/-- Finite attainment for the Knapsack vertiport-selection problem: whenever the design constraints
are feasible, `knapsackObj w` attains a global maximum. -/
theorem exists_isKnapsackOptimal_of_feasible {P : VertiportProblem n_n n_v n_l n_d n_c n_b}
    (w : Fin n_v → ℝ) (hfeas : ∃ g B, IsKnapsackFeasible P g B) :
    ∃ g B, IsKnapsackOptimal P w g B := by
  classical
  let FeasB : Finset {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} :=
    Finset.univ.filter fun B ↦ IsDesignFeasible P B.1
  obtain ⟨_, B₀, rfl, hB₀⟩ := hfeas
  have hne : FeasB.Nonempty := ⟨⟨B₀, hB₀.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀⟩⟩
  obtain ⟨BStar, hBStar_mem, hmax⟩ :=
    Finset.exists_max_image FeasB (fun B ↦ knapsackObj w (selectedCapacity P.G B.1)) hne
  refine ⟨selectedCapacity P.G BStar.1, BStar.1, ⟨rfl, (Finset.mem_filter.mp hBStar_mem).2⟩,
    fun g' B' ⟨hg', hB'⟩ ↦ ?_⟩
  rw [hg']
  exact hmax ⟨B', hB'.1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)

/-- Total nonnegative incoming traffic demand `∑_{i ≠ dest d} S i d` destined for destination `d`.
-/
def totalDestinationDemand (dest : Fin n_d → Fin n_n)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (d : Fin n_d) : ℝ :=
  ∑ i ∈ Finset.univ.erase (dest d), S i d

lemma totalDestinationDemand_def (dest : Fin n_d → Fin n_n)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (d : Fin n_d) :
    totalDestinationDemand dest S d = ∑ i ∈ Finset.univ.erase (dest d), S i d := by rfl

@[grind =] lemma totalDestinationDemand_apply (dest : Fin n_d → Fin n_n)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (d : Fin n_d) :
    totalDestinationDemand dest S d = ∑ i ∈ Finset.univ.erase (dest d), S i d := by rfl

/-- Under `IsDemandMatrix dest S`, `totalDestinationDemand dest S d` is nonnegative for every
destination `d`. -/
theorem totalDestinationDemand_nonneg {dest : Fin n_d → Fin n_n}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} (hS : IsDemandMatrix dest S) (d : Fin n_d) :
    0 ≤ totalDestinationDemand dest S d := by
  rw [totalDestinationDemand_def]
  exact Finset.sum_nonneg fun i hi ↦
    (isDemandMatrix_iff.mp hS).1 i d (Finset.mem_erase.mp hi).1

/-- Under `IsDemandMatrix dest S`, the sink entry `S (dest d) d` equals
`-totalDestinationDemand dest S d`. -/
theorem demand_dest_eq_neg_totalDestinationDemand {dest : Fin n_d → Fin n_n}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} (hS : IsDemandMatrix dest S) (d : Fin n_d) :
    S (dest d) d = -totalDestinationDemand dest S d :=
  (isDemandMatrix_iff.mp hS).2 d

/-- Node-matching condition from Section V-B: each candidate vertiport `k` at node `vertiportNode k`
is chosen from `{dest d}` with `vertiportNode k = dest (vertiportDest k)` (`v(k) = s(d)`). -/
def IsVertiportDestMatch (vertiportNode : Fin n_v → Fin n_n) (dest : Fin n_d → Fin n_n)
    (vertiportDest : Fin n_v → Fin n_d) : Prop :=
  ∀ k : Fin n_v, vertiportNode k = dest (vertiportDest k)

lemma isVertiportDestMatch_def (v : Fin n_v → Fin n_n) (d : Fin n_d → Fin n_n)
    (vd : Fin n_v → Fin n_d) :
    IsVertiportDestMatch v d vd = (∀ k : Fin n_v, v k = d (vd k)) := by rfl

@[grind =] lemma isVertiportDestMatch_iff {v : Fin n_v → Fin n_n} {d : Fin n_d → Fin n_n}
    {vd : Fin n_v → Fin n_d} :
    IsVertiportDestMatch v d vd ↔ ∀ k : Fin n_v, v k = d (vd k) := .rfl

/-- Demand-based Knapsack heuristic value vector `w ∈ ℝ^{n_v}_+` assigning to each candidate
vertiport `k` (matched via `hmatch : IsVertiportDestMatch vertiportNode dest vertiportDest`) the
total traffic demand destined for `vertiportNode k = dest (vertiportDest k)`. -/
def vertiportDemandHeuristic {vertiportNode : Fin n_v → Fin n_n} (dest : Fin n_d → Fin n_n)
    (vertiportDest : Fin n_v → Fin n_d)
    (_hmatch : IsVertiportDestMatch vertiportNode dest vertiportDest)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) : Fin n_v → ℝ :=
  fun k ↦ totalDestinationDemand dest S (vertiportDest k)

lemma vertiportDemandHeuristic_def {v : Fin n_v → Fin n_n} (d : Fin n_d → Fin n_n)
    (vd : Fin n_v → Fin n_d) (hm : IsVertiportDestMatch v d vd) (S : Matrix (Fin n_n) (Fin n_d) ℝ) :
    vertiportDemandHeuristic d vd hm S = fun k ↦ totalDestinationDemand d S (vd k) := by rfl

@[grind =] lemma vertiportDemandHeuristic_apply {v : Fin n_v → Fin n_n}
    (d : Fin n_d → Fin n_n) (vd : Fin n_v → Fin n_d) (hm : IsVertiportDestMatch v d vd)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (k : Fin n_v) :
    vertiportDemandHeuristic d vd hm S k = totalDestinationDemand d S (vd k) := by rfl

/-- Under `IsDemandMatrix dest S`, `vertiportDemandHeuristic` is entrywise nonnegative (`0 ≤ w`).
-/
theorem vertiportDemandHeuristic_nonneg {vertiportNode : Fin n_v → Fin n_n}
    {dest : Fin n_d → Fin n_n} (vertiportDest : Fin n_v → Fin n_d)
    (hmatch : IsVertiportDestMatch vertiportNode dest vertiportDest)
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} (hS : IsDemandMatrix dest S) :
    0 ≤ vertiportDemandHeuristic dest vertiportDest hmatch S :=
  fun k ↦ totalDestinationDemand_nonneg hS (vertiportDest k)

/-- Under `IsDemandMatrix dest S` and `hmatch`, entry `k` of `vertiportDemandHeuristic` equals
`-S (vertiportNode k) (vertiportDest k)`. -/
theorem vertiportDemandHeuristic_eq_neg_demand {vertiportNode : Fin n_v → Fin n_n}
    {dest : Fin n_d → Fin n_n} {vertiportDest : Fin n_v → Fin n_d}
    (hmatch : IsVertiportDestMatch vertiportNode dest vertiportDest)
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} (hS : IsDemandMatrix dest S) (k : Fin n_v) :
    vertiportDemandHeuristic dest vertiportDest hmatch S k =
      -S (vertiportNode k) (vertiportDest k) := by
  rw [vertiportDemandHeuristic_apply, hmatch k,
    demand_dest_eq_neg_totalDestinationDemand hS, neg_neg]

end Knapsack

end Papers.arxiv_2203_05702
