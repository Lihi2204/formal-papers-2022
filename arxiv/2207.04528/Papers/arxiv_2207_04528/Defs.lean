module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir and Mads Almassalkhi,
   "Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks",
   arXiv:2207.04528 (v1, 2022-07-10), https://arxiv.org/abs/2207.04528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Carriers for Grid-Aware Aggregator Market Dispatch

Core carrier structures and base power-flow predicates for Nawaf Nazir and Mads Almassalkhi,
*"Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks"*
(`arXiv:2207.04528v1`, `bare_conf.tex`).
-/

namespace Papers.arxiv_2207_04528

open scoped BigOperators

public section

/-- A balanced radial distribution network with `N` non-substation nodes `Fin N` and substation
root `none : Option (Fin N)`, topologically ordered with `parent j = some i → i < j`, positive
squared substation voltage `v0`, and branch resistances `r ≥ 0` and reactances `x`. -/
@[ext]
structure RadialNetwork (N : ℕ) where
  /-- Unique upstream parent (`none` denotes substation node `0`). -/
  parent : Fin N → Option (Fin N)
  /-- Topological ordering: every non-substation parent has strictly smaller index. -/
  parent_lt : ∀ j i, parent j = some i → i < j
  /-- Fixed squared voltage magnitude `v₀ = |V₀|²` at substation node `0`. -/
  v0 : ℝ
  /-- Positivity `v₀ > 0`. -/
  v0_pos : 0 < v0
  /-- Branch resistance `r_{ij}` on the unique branch entering node `j`. -/
  r : Fin N → ℝ
  /-- Branch reactance `x_{ij}` on the unique branch entering node `j`. -/
  x : Fin N → ℝ
  /-- Nonnegativity `r_{ij} ≥ 0`. -/
  r_nonneg : ∀ j, 0 ≤ r j

namespace RadialNetwork

/-- Operational squared-voltage and squared-current limits of a radial feeder. -/
@[ext]
structure NetworkLimits (N : ℕ) where
  /-- Lower squared nodal voltage limit `v̲_i`. -/
  vMin : Fin N → ℝ
  /-- Upper squared nodal voltage limit `v̄_i`. -/
  vMax : Fin N → ℝ
  /-- Lower squared branch current limit `l̲_{ij}`. -/
  lMin : Fin N → ℝ
  /-- Upper squared branch current limit `l̄_{ij}`. -/
  lMax : Fin N → ℝ
  /-- Positivity `0 < v̲_i`. -/
  vMin_pos : ∀ i, 0 < vMin i
  /-- Ordering `v̲_i ≤ v̄_i`. -/
  v_le : ∀ i, vMin i ≤ vMax i
  /-- Nonnegativity `0 ≤ l̲_{ij}`. -/
  lMin_nonneg : ∀ j, 0 ≤ lMin j
  /-- Ordering `l̲_{ij} ≤ l̄_{ij}`. -/
  l_le : ∀ j, lMin j ≤ lMax j

variable {N : ℕ} (net : RadialNetwork N)

/-- Complex branch impedance `z_{ij} = r_{ij} + i x_{ij}` on branch `j`. -/
def impedance (j : Fin N) : ℂ := ⟨net.r j, net.x j⟩
theorem impedance_def (j : Fin N) : net.impedance j = ⟨net.r j, net.x j⟩ := by rfl

/-- Squared magnitude `|z_{ij}|² = r_{ij}² + x_{ij}²` of branch impedance on branch `j`. -/
def impedanceNormSq (j : Fin N) : ℝ := (net.r j) ^ 2 + (net.x j) ^ 2
theorem impedanceNormSq_def (j : Fin N) :
    net.impedanceNormSq j = (net.r j) ^ 2 + (net.x j) ^ 2 := by rfl

/-- Downstream children `h` whose unique upstream parent is `j`. -/
def children (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun h ↦ net.parent h = some j

@[simp]
theorem mem_children {j h : Fin N} : h ∈ net.children j ↔ net.parent h = some j := by
  simp [children]

/-- Undirected graph `𝒢 = (𝒩 ∪ {0}, ℒ)` on `Option (Fin N)` joining each `some j` to
`net.parent j`. -/
def toSimpleGraph : SimpleGraph (Option (Fin N)) where
  Adj u v :=
    (∃ j : Fin N, u = some j ∧ v = net.parent j) ∨
    (∃ j : Fin N, v = some j ∧ u = net.parent j)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨j, rfl, hp⟩ | ⟨j, rfl, hp⟩
    · exact absurd (net.parent_lt j j hp.symm) (lt_irrefl j)
    · exact absurd (net.parent_lt j j hp.symm) (lt_irrefl j)⟩

theorem toSimpleGraph_adj (u v : Option (Fin N)) :
    net.toSimpleGraph.Adj u v ↔
      (∃ j : Fin N, u = some j ∧ v = net.parent j) ∨
      (∃ j : Fin N, v = some j ∧ u = net.parent j) := by rfl

/-- Squared voltage magnitude at any vertex `u : Option (Fin N)`. -/
def nodeVoltage (v : Fin N → ℝ) : Option (Fin N) → ℝ
  | none => net.v0
  | some i => v i

@[simp] theorem nodeVoltage_none (v : Fin N → ℝ) : net.nodeVoltage v none = net.v0 := by rfl
@[simp] theorem nodeVoltage_some (v : Fin N →
  ℝ) (i : Fin N) : net.nodeVoltage v (some i) = v i := by rfl

/-- Voltage drop relation of *DistFlow*:
`v_j = v_{parent(j)} + 2 r_j P_j + 2 x_j Q_j - |z_j|² l_j`. -/
def SatisfiesVoltRel (v P Q l : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    v j = net.nodeVoltage v (net.parent j) +
      2 * net.r j * P j + 2 * net.x j * Q j - net.impedanceNormSq j * l j

theorem satisfiesVoltRel_iff (v P Q l : Fin N → ℝ) :
    net.SatisfiesVoltRel v P Q l ↔
      ∀ j : Fin N,
        v j = net.nodeVoltage v (net.parent j) +
          2 * net.r j * P j + 2 * net.x j * Q j - net.impedanceNormSq j * l j := by rfl

/-- Active power flow balance: `P_j = p_j + ∑_{h : parent(h) = j} (P_h - r_h l_h)`. -/
def SatisfiesRealPowerRel (p P l : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, P j = p j + ∑ h ∈ net.children j, (P h - net.r h * l h)

theorem satisfiesRealPowerRel_iff (p P l : Fin N → ℝ) :
    net.SatisfiesRealPowerRel p P l ↔
      ∀ j : Fin N, P j = p j + ∑ h ∈ net.children j, (P h - net.r h * l h) := by rfl

/-- Reactive power flow balance: `Q_j = q_j + ∑_{h : parent(h) = j} (Q_h - x_h l_h)`. -/
def SatisfiesReacPowerRel (q Q l : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, Q j = q j + ∑ h ∈ net.children j, (Q h - net.x h * l h)

theorem satisfiesReacPowerRel_iff (q Q l : Fin N → ℝ) :
    net.SatisfiesReacPowerRel q Q l ↔
      ∀ j : Fin N, Q j = q j + ∑ h ∈ net.children j, (Q h - net.x h * l h) := by rfl

/-- Nonlinear squared branch current relation: `0 < v_j` and `l_j = (P_j² + Q_j²) / v_j`. -/
def SatisfiesCurrRel (v P Q l : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, 0 < v j ∧ l j = ((P j) ^ 2 + (Q j) ^ 2) / v j

theorem satisfiesCurrRel_iff (v P Q l : Fin N → ℝ) :
    SatisfiesCurrRel v P Q l ↔
      ∀ j : Fin N, 0 < v j ∧ l j = ((P j) ^ 2 + (Q j) ^ 2) / v j := by rfl

/-- Exact nonlinear AC *DistFlow* solution for `(p, q)` and state `(v, P, Q, l)`. -/
def IsDistFlowSolution (p q v P Q l : Fin N → ℝ) : Prop :=
  net.SatisfiesVoltRel v P Q l ∧
  net.SatisfiesRealPowerRel p P l ∧
  net.SatisfiesReacPowerRel q Q l ∧
  SatisfiesCurrRel v P Q l

theorem isDistFlowSolution_iff (p q v P Q l : Fin N → ℝ) :
    net.IsDistFlowSolution p q v P Q l ↔
      net.SatisfiesVoltRel v P Q l ∧
      net.SatisfiesRealPowerRel p P l ∧
      net.SatisfiesReacPowerRel q Q l ∧
      SatisfiesCurrRel v P Q l := by rfl

/-- The *LinDist* linear power-flow approximation (`l = 0`). -/
def IsLinDistSolution (p q v P Q : Fin N → ℝ) : Prop :=
  net.SatisfiesVoltRel v P Q 0 ∧
  net.SatisfiesRealPowerRel p P 0 ∧
  net.SatisfiesReacPowerRel q Q 0

theorem isLinDistSolution_iff (p q v P Q : Fin N → ℝ) :
    net.IsLinDistSolution p q v P Q ↔
      net.SatisfiesVoltRel v P Q 0 ∧
      net.SatisfiesRealPowerRel p P 0 ∧
      net.SatisfiesReacPowerRel q Q 0 := by rfl

/-- The second-order cone (SOCP) convex relaxation of *DistFlow*. -/
def IsSOCPRelaxationSolution (p q v P Q l : Fin N → ℝ) : Prop :=
  net.SatisfiesVoltRel v P Q l ∧
  net.SatisfiesRealPowerRel p P l ∧
  net.SatisfiesReacPowerRel q Q l ∧
  ∀ j : Fin N, 0 < v j ∧ ((P j) ^ 2 + (Q j) ^ 2) / v j ≤ l j

theorem isSOCPRelaxationSolution_iff (p q v P Q l : Fin N → ℝ) :
    net.IsSOCPRelaxationSolution p q v P Q l ↔
      net.SatisfiesVoltRel v P Q l ∧
      net.SatisfiesRealPowerRel p P l ∧
      net.SatisfiesReacPowerRel q Q l ∧
      ∀ j : Fin N, 0 < v j ∧ ((P j) ^ 2 + (Q j) ^ 2) / v j ≤ l j := by rfl

/-- Feasibility predicate for the non-convex upper-flexibility problem `(NLP)`. -/
def IsNLPFeasible (lim : NetworkLimits N) (pgMax pLoad q : Fin N → ℝ)
    (s v P Q l : Fin N → ℝ) : Prop :=
  net.IsDistFlowSolution (pgMax - pLoad - s) q v P Q l ∧
  (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
  (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) ∧
  (∀ i : Fin N, 0 ≤ s i)

theorem isNLPFeasible_iff (lim : NetworkLimits N) (pgMax pLoad q s v P Q l : Fin N → ℝ) :
    net.IsNLPFeasible lim pgMax pLoad q s v P Q l ↔
      net.IsDistFlowSolution (pgMax - pLoad - s) q v P Q l ∧
      (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) ∧
      (∀ i : Fin N, 0 ≤ s i) := by rfl

/-- Total nodal slack objective function `∑_{i=1}^N s_i⁺`. -/
def slackObjective (s : Fin N → ℝ) : ℝ := ∑ i : Fin N, s i

theorem slackObjective_def (s : Fin N → ℝ) : slackObjective s = ∑ i : Fin N, s i := by rfl

end RadialNetwork

/-- Nominal branch operating point `x⁰_{ij} = (P⁰_{ij}, Q⁰_{ij}, v⁰_j)` with `v⁰_j > 0`. -/
@[ext]
structure NominalBranchPoint where
  /-- Nominal branch active power flow `P⁰_{ij}`. -/
  P0 : ℝ
  /-- Nominal branch reactive power flow `Q⁰_{ij}`. -/
  Q0 : ℝ
  /-- Nominal receiving-node squared voltage `v⁰_j`. -/
  v0 : ℝ
  /-- Positivity `v⁰_j > 0`. -/
  v0_pos : 0 < v0

/-- Multi-aggregator flexibility market on an `N`-node radial feeder with `M` aggregators. -/
@[ext]
structure AggregatorMarket (N M : ℕ) where
  /-- Flexible capacity bid `p^{bid}_{m,i}` (MW) of aggregator `m` at node `i`. -/
  pBid : Fin M → Fin N → ℝ
  /-- Nonnegativity `p^{bid}_{m,i} ≥ 0`. -/
  pBid_nonneg : ∀ m i, 0 ≤ pBid m i
  /-- Price bid `k_{m,i}` (\$/MW) of aggregator `m` at node `i`. -/
  priceBid : Fin M → Fin N → ℝ
  /-- Background uncontrollable active demand `P_{L,i}` at node `i`. -/
  pLoad : Fin N → ℝ
  /-- Net nodal reactive power injection `q_i` at node `i`. -/
  q : Fin N → ℝ

end

end Papers.arxiv_2207_04528
