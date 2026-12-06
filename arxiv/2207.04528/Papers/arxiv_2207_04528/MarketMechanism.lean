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

public import Papers.arxiv_2207_04528.ConvexInnerApprox

/-!
# Two-Step Grid-Aware Aggregator Market Mechanism

Formalization of the deterministic two-step day-ahead market-clearing mechanism `(P1)` and `(P2)`,
the uniform nodal clearing-price rule (Definition 2.1), nodal price prioritization, uniform-price
auction equilibrium characterization, and DNO revenue formula `(eq:revenue)` from Sections II and IV
of Nazir and Almassalkhi, *"Market mechanism to enable grid-aware dispatch of Aggregators in radial
distribution networks"* (`arXiv:2207.04528v1`, `bare_conf.tex`). The robust counterparts `(ROB-P1)`
and `(ROB-P2)` live in `Papers/arxiv_2207_04528/RobustMarket.lean`.

## Main declarations

- `Papers.arxiv_2207_04528.AggregatorMarket.totalBidAtNode`, `nodalAllocation`, `p2Objective`,
  `p1NetInjection`, `p2NetInjection`: Aggregate upper flexibility bid
  $p_{g,i}^+ := \sum_{m \in \mathcal{M}} p_{m,i}^{\mathrm{bid}}$, allocated nodal flexibility,
  Step 2 bid-weighted objective, and net nodal active power injections.
- `Papers.arxiv_2207_04528.AggregatorMarket.IsP1Feasible`, `IsP1SoundFeasible`,
  `IsP1Feasible.toIsNLPFeasible`, `IsP1SoundFeasible.toIsNLPFeasible`,
  `IsP1SoundFeasible.exists_isNLPFeasible`, `P1Tuple`,
  `convex_isP1Feasible`, `convex_isP1SoundFeasible`: Step 1 feasibility `(P1)`, `(NLP)` enclosure
  and Brouwer fixed-point existence bridges, and convexity proofs.
- `Papers.arxiv_2207_04528.AggregatorMarket.IsP2Feasible`, `IsP2NonnegFeasible`,
  `IsP2SoundFeasible`, `IsP2SoundNonnegFeasible`, `IsP2Feasible.distFlow_admissible`,
  `IsP2SoundFeasible.exists_distFlow_admissible`, `P2Tuple`,
  `convex_isP2Feasible`, `convex_isP2NonnegFeasible`, `convex_isP2SoundFeasible`,
  `convex_isP2SoundNonnegFeasible`: Step 2 feasibility `(P2)`, *DistFlow* admissibility and
  existence bridges, and convexity proofs.
- `Papers.arxiv_2207_04528.AggregatorMarket.zero_slack_p1_iff_full_bid_p2`,
  `zero_slack_p1Sound_iff_full_bid_p2Sound`, `zero_slack_p1_implies_full_bid_p2Optimal`,
  `zero_slack_p1Sound_implies_full_bid_p2SoundOptimal`, `p2_optimal_prioritizes_higher_price`,
  `p2Sound_optimal_prioritizes_higher_price`: Two-step optimality and nodal price prioritization.
- `Papers.arxiv_2207_04528.AggregatorMarket.nodalClearingPrice`, `totalDNORevenue`,
  `totalDNORevenue_eq_sum_nodal`, `totalDNORevenue_le_p2Objective`,
  `nodalClearingPrice_antitone_active`, `p2_optimal_uniform_price_equilibrium`,
  `p2Sound_optimal_uniform_price_equilibrium`: Nodal clearing price $k_{c,i}$, DNO revenue
  `(eq:revenue)`, and uniform-price auction equilibrium theorems (`bare_conf.tex:579–581, 838`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for compiled-TeX discrepancies in `(P1)` and `(P2)`.
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

namespace AggregatorMarket

variable {N M : ℕ} (mkt : AggregatorMarket N M)

/-- Aggregate upper flexibility bid `p_{g,i}^+ := ∑_{m ∈ ℳ} p^{bid}_{m,i}` at node `i`. -/
def totalBidAtNode (i : Fin N) : ℝ :=
  ∑ m : Fin M, mkt.pBid m i

theorem totalBidAtNode_def (i : Fin N) :
    mkt.totalBidAtNode i = ∑ m : Fin M, mkt.pBid m i := by rfl

/-- Aggregate upper flexibility bid `totalBidAtNode i` is nonnegative at every node `i`. -/
theorem totalBidAtNode_nonneg (i : Fin N) : 0 ≤ mkt.totalBidAtNode i :=
  Finset.sum_nonneg fun m _ ↦ mkt.pBid_nonneg m i

/-- Aggregate allocated flexibility `∑_{m ∈ ℳ} p_{m,i}` at node `i`. -/
def nodalAllocation (alloc : Fin M → Fin N → ℝ) (i : Fin N) : ℝ := ∑ m : Fin M, alloc m i

theorem nodalAllocation_def (alloc : Fin M → Fin N → ℝ) (i : Fin N) :
    nodalAllocation alloc i = ∑ m : Fin M, alloc m i := by rfl

/-- Step 2 objective function `∑_m ∑_i k_{m,i} p_{m,i}`. -/
def p2Objective (alloc : Fin M → Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ i : Fin N, mkt.priceBid m i * alloc m i

theorem p2Objective_def (alloc : Fin M → Fin N → ℝ) :
    mkt.p2Objective alloc = ∑ m : Fin M, ∑ i : Fin N, mkt.priceBid m i * alloc m i := by rfl

/-- Net active power injection `p_i = p_{g,i}^+ - P_{L,i} - s_i^+` in Step 1. -/
def p1NetInjection (s : Fin N → ℝ) : Fin N → ℝ := mkt.totalBidAtNode - mkt.pLoad - s

theorem p1NetInjection_def (s : Fin N → ℝ) :
    mkt.p1NetInjection s = mkt.totalBidAtNode - mkt.pLoad - s := by rfl

/-- Net active power injection `p_i = ∑_m p_{m,i} - P_{L,i}` in Step 2. -/
def p2NetInjection (alloc : Fin M → Fin N → ℝ) : Fin N → ℝ := nodalAllocation alloc - mkt.pLoad

theorem p2NetInjection_def (alloc : Fin M → Fin N → ℝ) :
    mkt.p2NetInjection alloc = nodalAllocation alloc - mkt.pLoad := by rfl

/-- Step 1 network feasibility certificate `(P1)` using the CIA voltage envelope `v̲ ≤ V⁻`,
`V⁺ ≤ v̄`, `l_ub ≤ l̄`, and `s⁺ ≥ 0`. -/
def IsP1Feasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (s lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.p1NetInjection s
  net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
  (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i)

/-- Sound Step 1 network feasibility certificate using `IsCIASoundFeasible`. -/
def IsP1SoundFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (s lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.p1NetInjection s
  net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
  (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isP1Feasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (s lLb lUb : Fin N → ℝ) :
    mkt.IsP1Feasible net lim x0 s lLb lUb ↔
      net.IsCIAFeasible x0 (mkt.p1NetInjection s) mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV (mkt.p1NetInjection s) mkt.q lLb lUb i ∧
        net.ciaUpperV (mkt.p1NetInjection s) mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i) := by rfl

theorem isP1SoundFeasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (s lLb lUb : Fin N → ℝ) :
    mkt.IsP1SoundFeasible net lim x0 s lLb lUb ↔
      net.IsCIASoundFeasible x0 (mkt.p1NetInjection s) mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV (mkt.p1NetInjection s) mkt.q lLb lUb i ∧
        net.ciaUpperV (mkt.p1NetInjection s) mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i) := by rfl

/-- Every `IsP1SoundFeasible` certificate is also `IsP1Feasible`. -/
theorem IsP1SoundFeasible.toIsP1Feasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {s lLb lUb : Fin N → ℝ} (h : mkt.IsP1SoundFeasible net lim x0 s lLb lUb) :
    mkt.IsP1Feasible net lim x0 s lLb lUb := ⟨h.1.toIsCIAFeasible, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Inner-approximation bridge from Step 1 `IsP1Feasible` to exact non-convex `IsNLPFeasible` when
`lim.lMin = 0` and `lLb ≤ l ≤ lUb`. -/
theorem IsP1Feasible.toIsNLPFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {s lLb lUb v P Q l : Fin N → ℝ} (hp1 : mkt.IsP1Feasible net lim x0 s lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hsol : net.IsDistFlowSolution (mkt.p1NetInjection s) mkt.q v P Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    net.IsNLPFeasible lim mkt.totalBidAtNode mkt.pLoad mkt.q s v P Q l := by
  have hl_nn := hsol.l_nonneg net
  rw [net.isDistFlowSolution_iff] at hsol
  have henc := net.cia_encloses_distFlow ⟨hsol.1, hsol.2.1, hsol.2.2.1⟩ hlo hhi
  rw [net.isNLPFeasible_iff, net.isDistFlowSolution_iff]
  refine ⟨hsol, fun i ↦ ⟨le_trans (hp1.2.1 i).1 (henc.2.2 i).1,
    le_trans (henc.2.2 i).2 (hp1.2.1 i).2⟩, fun j ↦ ⟨?_, le_trans (hhi j) (hp1.2.2.1 j)⟩,
    hp1.2.2.2⟩
  rw [hlMin j]; exact hl_nn j

/-- Inner-approximation bridge from `IsP1SoundFeasible` to exact non-convex `IsNLPFeasible`. -/
theorem IsP1SoundFeasible.toIsNLPFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {s lLb lUb v P Q l : Fin N → ℝ} (hp1 : mkt.IsP1SoundFeasible net lim x0 s lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hsol : net.IsDistFlowSolution (mkt.p1NetInjection s) mkt.q v P Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    net.IsNLPFeasible lim mkt.totalBidAtNode mkt.pLoad mkt.q s v P Q l :=
  hp1.toIsP1Feasible.toIsNLPFeasible mkt hlMin hsol hlo hhi

/-- Exact nonlinear `(NLP)` existence bridge from `IsP1SoundFeasible`: when `lim.lMin = 0` and
`(x0 j).v0 ≤ V⁻` on every branch, any sound Step 1 certificate admits an exact nonlinear AC
*DistFlow* state `(v, P, Q, l)` satisfying `IsNLPFeasible` without assuming `lLb ≤ l ≤ lUb`. -/
theorem IsP1SoundFeasible.exists_isNLPFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {s lLb lUb : Fin N → ℝ} (hp1 : mkt.IsP1SoundFeasible net lim x0 s lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hv0 : ∀ j, (x0 j).v0 ≤ net.ciaLowerV (mkt.p1NetInjection s) mkt.q lLb lUb j) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsNLPFeasible lim mkt.totalBidAtNode mkt.pLoad mkt.q s v P Q l := by
  obtain ⟨v, P, Q, l, hsol, hl_box, _, _, _⟩ :=
    RadialNetwork.IsCIASoundFeasible.exists_distFlowSolution net hp1.1 hv0
  exact ⟨v, P, Q, l,
    hp1.toIsNLPFeasible mkt hlMin hsol (fun j ↦ (hl_box j).1) (fun j ↦ (hl_box j).2)⟩

/-- Decision tuple `(s, l_lb, l_ub)` for Step 1 and robust Step 1. -/
abbrev P1Tuple (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)

private theorem p1NetInjection_combo {a b : ℝ} (hab : a + b = 1) (s₁ s₂ : Fin N → ℝ) :
    mkt.p1NetInjection (a • s₁ + b • s₂) =
      a • mkt.p1NetInjection s₁ + b • mkt.p1NetInjection s₂ := by
  ext i
  simp only [p1NetInjection, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(mkt.totalBidAtNode i - mkt.pLoad i) * hab

private theorem ciaLowerV_combo_fixedQ (net : RadialNetwork N) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (i : Fin N) :
    net.ciaLowerV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) i =
      a * net.ciaLowerV p₁ q lb₁ ub₁ i + b * net.ciaLowerV p₂ q lb₂ ub₂ i := by
  simp only [RadialNetwork.ciaLowerV_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(net.v0 + (net.matrixMq *ᵥ q) i) * hab

private theorem ciaUpperV_combo_fixedQ (net : RadialNetwork N) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (i : Fin N) :
    net.ciaUpperV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) i =
      a * net.ciaUpperV p₁ q lb₁ ub₁ i + b * net.ciaUpperV p₂ q lb₂ ub₂ i := by
  simp only [RadialNetwork.ciaUpperV_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(net.v0 + (net.matrixMq *ᵥ q) i) * hab

private theorem affine_le_combo {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ≤ c) (hx₂ : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c := by
  have hc : c = a * c + b * c := by linear_combination -c * hab
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

private theorem affine_ge_combo {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : c ≤ x₁) (hx₂ : c ≤ x₂) : c ≤ a * x₁ + b * x₂ := by
  have hc : c = a * c + b * c := by linear_combination -c * hab
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

private theorem envelope_limits_combo (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    {p₁ p₂ q lb₁ ub₁ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hv₁ : ∀ i, lim.vMin i ≤ net.ciaLowerV p₁ q lb₁ ub₁ i ∧
      net.ciaUpperV p₁ q lb₁ ub₁ i ≤ lim.vMax i)
    (hv₂ : ∀ i, lim.vMin i ≤ net.ciaLowerV p₂ q lb₂ ub₂ i ∧
      net.ciaUpperV p₂ q lb₂ ub₂ i ≤ lim.vMax i)
    (hl₁ : ∀ j, ub₁ j ≤ lim.lMax j) (hl₂ : ∀ j, ub₂ j ≤ lim.lMax j) :
    (∀ i, lim.vMin i ≤ net.ciaLowerV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂)
        (a • ub₁ + b • ub₂) i ∧
      net.ciaUpperV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂)
        (a • ub₁ + b • ub₂) i ≤ lim.vMax i) ∧
    (∀ j, (a • ub₁ + b • ub₂) j ≤ lim.lMax j) :=
  ⟨fun i ↦
    ⟨by rw [ciaLowerV_combo_fixedQ net hab]; exact affine_ge_combo ha hb hab (hv₁ i).1 (hv₂ i).1,
     by rw [ciaUpperV_combo_fixedQ net hab]; exact affine_le_combo ha hb hab (hv₁ i).2 (hv₂ i).2⟩,
   fun j ↦ affine_le_combo ha hb hab (hl₁ j) (hl₂ j)⟩

private theorem fixed_vec_combo (v : Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    v = a • v + b • v := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -v i * hab

private theorem convex_of_combo {α : Type*} [AddCommMonoid α] [Module ℝ α] {S : Set α}
    (hcombo : ∀ (x y : α), x ∈ S → y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ S) : Convex ℝ S :=
  fun x hx y hy _ _ ha hb hab ↦ hcombo x y hx hy ha hb hab

/-- Direct convex-combination closure for `IsP1Feasible`. -/
theorem IsP1Feasible.convex_combo {net : RadialNetwork N} {lim : RadialNetwork.NetworkLimits N}
    {x0 : Fin N → NominalBranchPoint} {s₁ lb₁ ub₁ s₂ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : mkt.IsP1Feasible net lim x0 s₁ lb₁ ub₁)
    (h₂ : mkt.IsP1Feasible net lim x0 s₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mkt.IsP1Feasible net lim x0 (a • s₁ + b • s₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  have hp := mkt.p1NetInjection_combo hab s₁ s₂
  have hcia := RadialNetwork.IsCIAFeasible.convex_combo net h₁.1 h₂.1 ha hb hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim ha hb hab h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
  rw [← hp] at henv
  exact ⟨hcia, henv.1, henv.2, fun i ↦
    add_nonneg (mul_nonneg ha (h₁.2.2.2 i)) (mul_nonneg hb (h₂.2.2.2 i))⟩

/-- Direct convex-combination closure for `IsP1SoundFeasible`. -/
theorem IsP1SoundFeasible.convex_combo {net : RadialNetwork N} {lim : RadialNetwork.NetworkLimits N}
    {x0 : Fin N → NominalBranchPoint} {s₁ lb₁ ub₁ s₂ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : mkt.IsP1SoundFeasible net lim x0 s₁ lb₁ ub₁)
    (h₂ : mkt.IsP1SoundFeasible net lim x0 s₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mkt.IsP1SoundFeasible net lim x0 (a • s₁ + b • s₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  have hp := mkt.p1NetInjection_combo hab s₁ s₂
  have hcia := RadialNetwork.IsCIASoundFeasible.convex_combo net h₁.1 h₂.1 ha hb hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim ha hb hab h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
  rw [← hp] at henv
  exact ⟨hcia, henv.1, henv.2, fun i ↦
    add_nonneg (mul_nonneg ha (h₁.2.2.2 i)) (mul_nonneg hb (h₂.2.2.2 i))⟩

/-- Step 1 is a convex optimization problem: its feasible set in `(s⁺, l_lb, l_ub)` is convex. -/
theorem convex_isP1Feasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P1Tuple N | mkt.IsP1Feasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦ IsP1Feasible.convex_combo mkt h₁ h₂ ha hb hab

/-- Sound Step 1 also has a convex feasible set. -/
theorem convex_isP1SoundFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P1Tuple N | mkt.IsP1SoundFeasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦
    IsP1SoundFeasible.convex_combo mkt h₁ h₂ ha hb hab

/-! ### Step 2: Network-Aware Optimal Allocation -/

/-- Literal Step 2 feasibility: `p_{m,i} ≤ p^{bid}_{m,i}`, nodal power balance, literal CIA
constraints, voltage envelope `v̲ ≤ V⁻`, `V⁺ ≤ v̄`, and `l_ub ≤ l̄`. -/
def IsP2Feasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.p2NetInjection alloc
  (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧ (∀ j : Fin N, lUb j ≤ lim.lMax j)

/-- Repaired Step 2 feasibility incorporating `0 ≤ p_{m,i} ≤ p^{bid}_{m,i}`. -/
def IsP2NonnegFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) : Prop :=
  mkt.IsP2Feasible net lim x0 alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i

/-- Sound Step 2 feasibility using `IsCIASoundFeasible`. -/
def IsP2SoundFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.p2NetInjection alloc
  (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧ (∀ j : Fin N, lUb j ≤ lim.lMax j)

/-- Sound nonnegative Step 2 feasibility combining `IsCIASoundFeasible` and `0 ≤ p_{m,i}`. -/
def IsP2SoundNonnegFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) : Prop :=
  mkt.IsP2SoundFeasible net lim x0 alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i

theorem isP2Feasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsP2Feasible net lim x0 alloc lLb lUb ↔
      (∀ m i, alloc m i ≤ mkt.pBid m i) ∧
      net.IsCIAFeasible x0 (mkt.p2NetInjection alloc) mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV (mkt.p2NetInjection alloc) mkt.q lLb lUb i ∧
        net.ciaUpperV (mkt.p2NetInjection alloc) mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) := by rfl

theorem isP2NonnegFeasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsP2NonnegFeasible net lim x0 alloc lLb lUb ↔
      mkt.IsP2Feasible net lim x0 alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i := by rfl

theorem isP2SoundFeasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsP2SoundFeasible net lim x0 alloc lLb lUb ↔
      (∀ m i, alloc m i ≤ mkt.pBid m i) ∧
      net.IsCIASoundFeasible x0 (mkt.p2NetInjection alloc) mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV (mkt.p2NetInjection alloc) mkt.q lLb lUb i ∧
        net.ciaUpperV (mkt.p2NetInjection alloc) mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) := by rfl

theorem isP2SoundNonnegFeasible_iff (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsP2SoundNonnegFeasible net lim x0 alloc lLb lUb ↔
      mkt.IsP2SoundFeasible net lim x0 alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i := by rfl

/-- Every `IsP2SoundFeasible` tuple is also `IsP2Feasible`. -/
theorem IsP2SoundFeasible.toIsP2Feasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (h : mkt.IsP2SoundFeasible net lim x0 alloc lLb lUb) :
    mkt.IsP2Feasible net lim x0 alloc lLb lUb := ⟨h.1, h.2.1.toIsCIAFeasible, h.2.2.1, h.2.2.2⟩

/-- Every `IsP2SoundNonnegFeasible` tuple is also `IsP2NonnegFeasible`. -/
theorem IsP2SoundNonnegFeasible.toIsP2NonnegFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (h : mkt.IsP2SoundNonnegFeasible net lim x0 alloc lLb lUb) :
    mkt.IsP2NonnegFeasible net lim x0 alloc lLb lUb := ⟨h.1.toIsP2Feasible mkt, h.2⟩

/-- Exact *DistFlow* voltage/current admissibility of any `IsP2Feasible` allocation when
`lim.lMin = 0` and `lLb ≤ l ≤ lUb`. -/
theorem IsP2Feasible.distFlow_admissible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {alloc : Fin M → Fin N → ℝ} {lLb lUb v P Q l : Fin N → ℝ}
    (hp2 : mkt.IsP2Feasible net lim x0 alloc lLb lUb) (hlMin : ∀ j, lim.lMin j = 0)
    (hsol : net.IsDistFlowSolution (mkt.p2NetInjection alloc) mkt.q v P Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
    (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  have hl_nn := hsol.l_nonneg net
  rw [net.isDistFlowSolution_iff] at hsol
  have henc := net.cia_encloses_distFlow ⟨hsol.1, hsol.2.1, hsol.2.2.1⟩ hlo hhi
  refine ⟨fun i ↦ ⟨le_trans (hp2.2.2.1 i).1 (henc.2.2 i).1,
    le_trans (henc.2.2 i).2 (hp2.2.2.1 i).2⟩, fun j ↦ ⟨?_, le_trans (hhi j) (hp2.2.2.2 j)⟩⟩
  rw [hlMin j]; exact hl_nn j

/-- Exact nonlinear *DistFlow* existence and admissibility of any `IsP2SoundFeasible` allocation
when `lim.lMin = 0` and `(x0 j).v0 ≤ V⁻`: constructs `(v, P, Q, l)` solving exact AC *DistFlow*
within all operational voltage and branch-current limits without assuming `lLb ≤ l ≤ lUb`. -/
theorem IsP2SoundFeasible.exists_distFlow_admissible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hp2 : mkt.IsP2SoundFeasible net lim x0 alloc lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hv0 : ∀ j, (x0 j).v0 ≤ net.ciaLowerV (mkt.p2NetInjection alloc) mkt.q lLb lUb j) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsDistFlowSolution (mkt.p2NetInjection alloc) mkt.q v P Q l ∧
      (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  obtain ⟨v, P, Q, l, hsol, hl_box, _, _, _⟩ :=
    RadialNetwork.IsCIASoundFeasible.exists_distFlowSolution net hp2.2.1 hv0
  exact ⟨v, P, Q, l, hsol,
    (hp2.toIsP2Feasible mkt).distFlow_admissible mkt hlMin hsol
      (fun j ↦ (hl_box j).1) (fun j ↦ (hl_box j).2)⟩

/-- Decision tuple `(alloc, l_lb, l_ub)` for Step 2 and robust Step 2. -/
abbrev P2Tuple (N M : ℕ) := (Fin M → Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)

private theorem p2NetInjection_combo {a b : ℝ} (hab : a + b = 1)
    (alloc₁ alloc₂ : Fin M → Fin N → ℝ) :
    mkt.p2NetInjection (a • alloc₁ + b • alloc₂) =
      a • mkt.p2NetInjection alloc₁ + b • mkt.p2NetInjection alloc₂ := by
  ext i
  simp only [p2NetInjection, nodalAllocation, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination mkt.pLoad i * hab

/-- Direct convex-combination closure for `IsP2Feasible`. -/
theorem IsP2Feasible.convex_combo {net : RadialNetwork N} {lim : RadialNetwork.NetworkLimits N}
    {x0 : Fin N → NominalBranchPoint}
    {al₁ al₂ : Fin M → Fin N → ℝ} {lb₁ ub₁ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : mkt.IsP2Feasible net lim x0 al₁ lb₁ ub₁)
    (h₂ : mkt.IsP2Feasible net lim x0 al₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mkt.IsP2Feasible net lim x0 (a • al₁ + b • al₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  have hp := mkt.p2NetInjection_combo hab al₁ al₂
  have hcia := RadialNetwork.IsCIAFeasible.convex_combo net h₁.2.1 h₂.2.1 ha hb hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim ha hb hab h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 h₂.2.2.2
  rw [← hp] at henv
  exact ⟨fun m i ↦ affine_le_combo ha hb hab (h₁.1 m i) (h₂.1 m i), hcia, henv.1, henv.2⟩

/-- Direct convex-combination closure for `IsP2SoundFeasible`. -/
theorem IsP2SoundFeasible.convex_combo {net : RadialNetwork N} {lim : RadialNetwork.NetworkLimits N}
    {x0 : Fin N → NominalBranchPoint}
    {al₁ al₂ : Fin M → Fin N → ℝ} {lb₁ ub₁ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : mkt.IsP2SoundFeasible net lim x0 al₁ lb₁ ub₁)
    (h₂ : mkt.IsP2SoundFeasible net lim x0 al₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mkt.IsP2SoundFeasible net lim x0 (a • al₁ + b • al₂)
      (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  have hp := mkt.p2NetInjection_combo hab al₁ al₂
  have hcia := RadialNetwork.IsCIASoundFeasible.convex_combo net h₁.2.1 h₂.2.1 ha hb hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim ha hb hab h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 h₂.2.2.2
  rw [← hp] at henv
  exact ⟨fun m i ↦ affine_le_combo ha hb hab (h₁.1 m i) (h₂.1 m i), hcia, henv.1, henv.2⟩

/-- Step 2 has a convex feasible set in `(p_{m,i}, l_lb, l_ub)`. -/
theorem convex_isP2Feasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P2Tuple N M | mkt.IsP2Feasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦ IsP2Feasible.convex_combo mkt h₁ h₂ ha hb hab

/-- Repaired Step 2 with `0 ≤ p_{m,i} ≤ p^{bid}_{m,i}` has a convex feasible set. -/
theorem convex_isP2NonnegFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P2Tuple N M | mkt.IsP2NonnegFeasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦
    ⟨IsP2Feasible.convex_combo mkt h₁.1 h₂.1 ha hb hab, fun m i ↦
      add_nonneg (mul_nonneg ha (h₁.2 m i)) (mul_nonneg hb (h₂.2 m i))⟩

/-- Sound Step 2 has a convex feasible set. -/
theorem convex_isP2SoundFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P2Tuple N M | mkt.IsP2SoundFeasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦
    IsP2SoundFeasible.convex_combo mkt h₁ h₂ ha hb hab

/-- Sound nonnegative Step 2 has a convex feasible set. -/
theorem convex_isP2SoundNonnegFeasible (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : P2Tuple N M | mkt.IsP2SoundNonnegFeasible net lim x0 t.1 t.2.1 t.2.2} :=
  convex_of_combo fun _ _ h₁ h₂ _ _ ha hb hab ↦
    ⟨IsP2SoundFeasible.convex_combo mkt h₁.1 h₂.1 ha hb hab, fun m i ↦
      add_nonneg (mul_nonneg ha (h₁.2 m i)) (mul_nonneg hb (h₂.2 m i))⟩

/-- Equivalence between Step 1 zero-slack feasibility (`s⁺ = 0`) and full-bid Step 2
feasibility (`p_{m,i} = p^{bid}_{m,i}`). -/
theorem zero_slack_p1_iff_full_bid_p2 (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    (x0 : Fin N → NominalBranchPoint) (lLb lUb : Fin N → ℝ) :
    mkt.IsP1Feasible net lim x0 0 lLb lUb ↔
      mkt.IsP2NonnegFeasible net lim x0 mkt.pBid lLb lUb := by
  have hp : mkt.p1NetInjection 0 = mkt.p2NetInjection mkt.pBid := by
    ext i; simp [p1NetInjection, p2NetInjection, totalBidAtNode, nodalAllocation]
  simp only [IsP1Feasible, IsP2NonnegFeasible, IsP2Feasible, hp, Pi.zero_apply, le_refl,
    implies_true, true_and, and_true, mkt.pBid_nonneg]

/-- Equivalence between sound Step 1 zero-slack feasibility (`s⁺ = 0`) and full-bid sound
Step 2 feasibility (`p_{m,i} = p^{bid}_{m,i}`). -/
theorem zero_slack_p1Sound_iff_full_bid_p2Sound (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint) (lLb lUb : Fin N → ℝ) :
    mkt.IsP1SoundFeasible net lim x0 0 lLb lUb ↔
      mkt.IsP2SoundNonnegFeasible net lim x0 mkt.pBid lLb lUb := by
  have hp : mkt.p1NetInjection 0 = mkt.p2NetInjection mkt.pBid := by
    ext i; simp [p1NetInjection, p2NetInjection, totalBidAtNode, nodalAllocation]
  simp only [IsP1SoundFeasible, IsP2SoundNonnegFeasible, IsP2SoundFeasible, hp, Pi.zero_apply,
    le_refl, implies_true, true_and, and_true, mkt.pBid_nonneg]

/-- Two-step market optimality theorem: if Step 1 certifies zero slack (`s⁺ = 0`) and all price
bids are nonnegative, full-bid `p_{m,i} = p^{bid}_{m,i}` is `IsP2NonnegFeasible` and maximizes
`p2Objective` over all `IsP2Feasible` allocations. -/
theorem zero_slack_p1_implies_full_bid_p2Optimal (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {lLb lUb : Fin N → ℝ} (hp1 : mkt.IsP1Feasible net lim x0 0 lLb lUb)
    (hk : ∀ m i, 0 ≤ mkt.priceBid m i) :
    mkt.IsP2NonnegFeasible net lim x0 mkt.pBid lLb lUb ∧
    ∀ alloc lLb' lUb', mkt.IsP2Feasible net lim x0 alloc lLb' lUb' →
      mkt.p2Objective alloc ≤ mkt.p2Objective mkt.pBid := by
  refine ⟨(mkt.zero_slack_p1_iff_full_bid_p2 net lim x0 lLb lUb).mp hp1,
    fun alloc lLb' lUb' hfeas ↦ ?_⟩
  simp only [p2Objective_def]
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hfeas.1 m i) (hk m i)

/-- Sound two-step market optimality theorem: if `IsP1SoundFeasible` certifies zero slack
(`s⁺ = 0`) and all price bids are nonnegative, `mkt.pBid` is `IsP2SoundNonnegFeasible` and
maximizes `p2Objective` over all `IsP2SoundFeasible` allocations. -/
theorem zero_slack_p1Sound_implies_full_bid_p2SoundOptimal (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {lLb lUb : Fin N → ℝ} (hp1 : mkt.IsP1SoundFeasible net lim x0 0 lLb lUb)
    (hk : ∀ m i, 0 ≤ mkt.priceBid m i) :
    mkt.IsP2SoundNonnegFeasible net lim x0 mkt.pBid lLb lUb ∧
    ∀ alloc lLb' lUb', mkt.IsP2SoundFeasible net lim x0 alloc lLb' lUb' →
      mkt.p2Objective alloc ≤ mkt.p2Objective mkt.pBid :=
  ⟨(mkt.zero_slack_p1Sound_iff_full_bid_p2Sound net lim x0 lLb lUb).mp hp1,
   fun alloc lLb' lUb' hfeas ↦
     (mkt.zero_slack_p1_implies_full_bid_p2Optimal net lim x0 hp1.toIsP1Feasible hk).2
       alloc lLb' lUb' (hfeas.toIsP2Feasible mkt)⟩

private def swapAllocation (alloc : Fin M → Fin N → ℝ) (m₁ m₂ : Fin M) (i : Fin N) (ε : ℝ) :
    Fin M → Fin N → ℝ := fun m j ↦
  if j = i then
    if m = m₁ then alloc m j + ε else if m = m₂ then alloc m j - ε else alloc m j
  else alloc m j

private theorem swapAllocation_ite_split {m₁ m₂ : Fin M} (hmne : m₁ ≠ m₂) (f : Fin M → ℝ) (ε : ℝ) :
    (∑ m : Fin M, (if m = m₁ then f m * ε else if m = m₂ then -(f m * ε) else 0)) =
      (f m₁ - f m₂) * ε := by
  have hsplit : (∑ m : Fin M, (if m = m₁ then f m * ε else if m = m₂ then -(f m * ε) else 0)) =
      ∑ m : Fin M, ((if m = m₁ then f m * ε else 0) + (if m = m₂ then -(f m * ε) else 0)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases h1 : m = m₁
      · subst h1; simp [hmne]
      · by_cases h2 : m = m₂
        · subst h2; simp [h1]
        · simp [h1, h2]
  rw [hsplit, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  ring

private theorem swapAllocation_nodalAllocation {alloc : Fin M → Fin N → ℝ} {m₁ m₂ : Fin M}
    (hmne : m₁ ≠ m₂) (i : Fin N) (ε : ℝ) :
    nodalAllocation (swapAllocation alloc m₁ m₂ i ε) = nodalAllocation alloc := by
  ext j
  simp only [nodalAllocation]
  by_cases hj : j = i
  · subst hj
    have hsum : ∑ m : Fin M, swapAllocation alloc m₁ m₂ j ε m j =
        (∑ m : Fin M, alloc m j) +
          ∑ m : Fin M, (if m = m₁ then (1 : ℝ) * ε else if m = m₂ then -((1 : ℝ) * ε) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [swapAllocation]
      simp only [↓reduceIte, one_mul]
      by_cases h1 : m = m₁
      · subst h1; simp
      · by_cases h2 : m = m₂
        · subst h2; simp [h1, sub_eq_add_neg]
        · simp [h1, h2]
    rw [hsum, swapAllocation_ite_split hmne (fun _ ↦ 1) ε]
    ring
  · exact Finset.sum_congr rfl fun m _ ↦ by simp [swapAllocation, hj]

private theorem swapAllocation_bounds {alloc : Fin M → Fin N → ℝ} {m₁ m₂ : Fin M} {i : Fin N}
    {ε : ℝ} (hnn : ∀ m j, 0 ≤ alloc m j) (hub : ∀ m j, alloc m j ≤ mkt.pBid m j)
    (hε_nonneg : 0 ≤ ε) (hε_le₁ : ε ≤ mkt.pBid m₁ i - alloc m₁ i) (hε_le₂ : ε ≤ alloc m₂ i) :
    (∀ m j, swapAllocation alloc m₁ m₂ i ε m j ≤ mkt.pBid m j) ∧
    (∀ m j, 0 ≤ swapAllocation alloc m₁ m₂ i ε m j) :=
  ⟨fun m j ↦ by
    dsimp only [swapAllocation]
    split_ifs with hj h1 h2 <;> simp_all <;> linarith [hub m₂ i],
   fun m j ↦ by
    dsimp only [swapAllocation]
    split_ifs with hj h1 h2 <;> simp_all; linarith [hnn m₁ i]⟩

private theorem swapAllocation_p2Objective_sub {alloc : Fin M → Fin N → ℝ} {m₁ m₂ : Fin M}
    (hmne : m₁ ≠ m₂) (i : Fin N) (ε : ℝ) :
    mkt.p2Objective (swapAllocation alloc m₁ m₂ i ε) - mkt.p2Objective alloc =
      ε * (mkt.priceBid m₁ i - mkt.priceBid m₂ i) := by
  simp only [p2Objective_def, ← Finset.sum_sub_distrib]
  have hinner : ∀ m : Fin M,
      ∑ j : Fin N,
          (mkt.priceBid m j * swapAllocation alloc m₁ m₂ i ε m j - mkt.priceBid m j * alloc m j) =
        if m = m₁ then mkt.priceBid m i * ε
        else if m = m₂ then -(mkt.priceBid m i * ε) else 0 := by
    intro m
    rw [Finset.sum_eq_single i]
    · dsimp only [swapAllocation]
      simp only [↓reduceIte]
      by_cases h1 : m = m₁
      · subst h1; simp [mul_add]
      · by_cases h2 : m = m₂
        · subst h2; simp [h1, mul_sub]
        · simp [h1, h2]
    · intro j _ hji; simp [swapAllocation, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  rw [swapAllocation_ite_split hmne (fun m ↦ mkt.priceBid m i) ε]
  ring

private theorem prioritizes_higher_price_aux
    {P : (Fin M → Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → Prop}
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hub : ∀ m j, alloc m j ≤ mkt.pBid m j) (hnn : ∀ m j, 0 ≤ alloc m j)
    (hpres : ∀ alloc', (∀ m j, alloc' m j ≤ mkt.pBid m j) → (∀ m j, 0 ≤ alloc' m j) →
      mkt.p2NetInjection alloc' = mkt.p2NetInjection alloc → P alloc' lLb lUb)
    (hopt : ∀ alloc' lLb' lUb', P alloc' lLb' lUb' → mkt.p2Objective alloc' ≤ mkt.p2Objective alloc)
    {m₁ m₂ : Fin M} {i : Fin N}
    (hprice : mkt.priceBid m₂ i < mkt.priceBid m₁ i) (hpos : 0 < alloc m₂ i) :
    alloc m₁ i = mkt.pBid m₁ i := by
  by_contra hne
  have hlt : alloc m₁ i < mkt.pBid m₁ i := lt_of_le_of_ne (hub m₁ i) hne
  have hmne : m₁ ≠ m₂ := fun h ↦ by subst h; exact lt_irrefl _ hprice
  set ε : ℝ := min (mkt.pBid m₁ i - alloc m₁ i) (alloc m₂ i)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt) hpos
  let alloc' := swapAllocation alloc m₁ m₂ i ε
  have hnet_eq : mkt.p2NetInjection alloc' = mkt.p2NetInjection alloc := by
    dsimp only [alloc']; simp only [p2NetInjection, swapAllocation_nodalAllocation hmne i ε]
  have hbnds := mkt.swapAllocation_bounds hnn hub (le_of_lt hε_pos)
    (min_le_left _ _) (min_le_right _ _)
  have hfeas' : P alloc' lLb lUb := hpres alloc' hbnds.1 hbnds.2 hnet_eq
  have hdiff := mkt.swapAllocation_p2Objective_sub (alloc := alloc) hmne i ε
  have hstrict : mkt.p2Objective alloc < mkt.p2Objective alloc' := by
    have : 0 < ε * (mkt.priceBid m₁ i - mkt.priceBid m₂ i) :=
      mul_pos hε_pos (sub_pos.mpr hprice)
    linarith
  exact not_lt_of_ge (hopt alloc' lLb lUb hfeas') hstrict

/-- **Nodal price-prioritization theorem for Step 2**: In any globally optimal solution of
`IsP2NonnegFeasible`, if `priceBid m₂ i < priceBid m₁ i` and `0 < alloc m₂ i`, then
`alloc m₁ i = pBid m₁ i`. -/
theorem p2_optimal_prioritizes_higher_price (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hfeas : mkt.IsP2NonnegFeasible net lim x0 alloc lLb lUb)
    (hopt : ∀ alloc' lLb' lUb', mkt.IsP2NonnegFeasible net lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ mkt.p2Objective alloc)
    {m₁ m₂ : Fin M} {i : Fin N}
    (hprice : mkt.priceBid m₂ i < mkt.priceBid m₁ i) (hpos : 0 < alloc m₂ i) :
    alloc m₁ i = mkt.pBid m₁ i :=
  mkt.prioritizes_higher_price_aux hfeas.1.1 hfeas.2
    (fun _ hub' hnn' hnet ↦ ⟨⟨hub', hnet ▸ hfeas.1.2.1, hnet ▸ hfeas.1.2.2.1, hfeas.1.2.2.2⟩, hnn'⟩)
    hopt hprice hpos

/-- **Nodal price-prioritization theorem for sound Step 2**: In any globally optimal solution of
`IsP2SoundNonnegFeasible`, if `priceBid m₂ i < priceBid m₁ i` and `0 < alloc m₂ i`, then
`alloc m₁ i = pBid m₁ i`. -/
theorem p2Sound_optimal_prioritizes_higher_price (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hfeas : mkt.IsP2SoundNonnegFeasible net lim x0 alloc lLb lUb)
    (hopt : ∀ alloc' lLb' lUb', mkt.IsP2SoundNonnegFeasible net lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ mkt.p2Objective alloc)
    {m₁ m₂ : Fin M} {i : Fin N}
    (hprice : mkt.priceBid m₂ i < mkt.priceBid m₁ i) (hpos : 0 < alloc m₂ i) :
    alloc m₁ i = mkt.pBid m₁ i :=
  mkt.prioritizes_higher_price_aux hfeas.1.1 hfeas.2
    (fun _ hub' hnn' hnet ↦ ⟨⟨hub', hnet ▸ hfeas.1.2.1, hnet ▸ hfeas.1.2.2.1, hfeas.1.2.2.2⟩, hnn'⟩)
    hopt hprice hpos

/-! ### Uniform Nodal Clearing Price, Equilibrium, and Total DNO Revenue -/

/-- Set of aggregators receiving strictly positive allocation at node `i`. -/
noncomputable def activeAggregators (alloc : Fin M → Fin N → ℝ) (i : Fin N) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun m ↦ 0 < alloc m i

@[simp]
theorem mem_activeAggregators (alloc : Fin M → Fin N → ℝ) (i : Fin N) (m : Fin M) :
    m ∈ activeAggregators alloc i ↔ 0 < alloc m i := by
  classical
  simp [activeAggregators]

/-- Nodal market-clearing price `k_{c,i}`: lowest price bid among positively allocated
aggregators at node `i` (and `0` if none). -/
noncomputable def nodalClearingPrice (alloc : Fin M → Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : (activeAggregators alloc i).Nonempty then
    (activeAggregators alloc i).inf' h fun m ↦ mkt.priceBid m i else 0

theorem nodalClearingPrice_def (alloc : Fin M → Fin N → ℝ) (i : Fin N) :
    mkt.nodalClearingPrice alloc i = if h : (activeAggregators alloc i).Nonempty then
      (activeAggregators alloc i).inf' h fun m ↦ mkt.priceBid m i else 0 := by rfl

/-- Individual rationality: every positively allocated aggregator faces `k_{c,i} ≤ k_{m,i}`. -/
theorem nodalClearingPrice_le_of_pos (alloc : Fin M → Fin N → ℝ) {m : Fin M} {i : Fin N}
    (hpos : 0 < alloc m i) : mkt.nodalClearingPrice alloc i ≤ mkt.priceBid m i := by
  have hmem : m ∈ activeAggregators alloc i := (mem_activeAggregators alloc i m).mpr hpos
  have hne : (activeAggregators alloc i).Nonempty := ⟨m, hmem⟩
  simp only [nodalClearingPrice, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun m' ↦ mkt.priceBid m' i) hmem

/-- Total DNO revenue `∑_i ∑_m k_{c,i} p_{m,i}`. -/
noncomputable def totalDNORevenue (alloc : Fin M → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ m : Fin M, mkt.nodalClearingPrice alloc i * alloc m i

theorem totalDNORevenue_def (alloc : Fin M → Fin N → ℝ) :
    mkt.totalDNORevenue alloc =
      ∑ i : Fin N, ∑ m : Fin M, mkt.nodalClearingPrice alloc i * alloc m i := by rfl

/-- Total DNO revenue factors through nodal totals: `∑_i k_{c,i} (∑_m p_{m,i})`. -/
theorem totalDNORevenue_eq_sum_nodal (alloc : Fin M → Fin N → ℝ) :
    mkt.totalDNORevenue alloc =
      ∑ i : Fin N, mkt.nodalClearingPrice alloc i * nodalAllocation alloc i := by
  simp only [totalDNORevenue_def, nodalAllocation_def, Finset.mul_sum]

/-- Uniform-price revenue bound: for `p_{m,i} ≥ 0`, `totalDNORevenue alloc ≤ p2Objective alloc`. -/
theorem totalDNORevenue_le_p2Objective {alloc : Fin M → Fin N → ℝ} (hnn : ∀ m i, 0 ≤ alloc m i) :
    mkt.totalDNORevenue alloc ≤ mkt.p2Objective alloc := by
  rw [totalDNORevenue_def, p2Objective_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hnn m i) with hzero | hpos
  · rw [← hzero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (mkt.nodalClearingPrice_le_of_pos alloc hpos) (le_of_lt hpos)

/-- Monotonicity of nodal clearing price when active aggregators shrink. -/
theorem nodalClearingPrice_antitone_active {alloc₁ alloc₂ : Fin M → Fin N → ℝ} {i : Fin N}
    (hsub : activeAggregators alloc₂ i ⊆ activeAggregators alloc₁ i)
    (hne₂ : (activeAggregators alloc₂ i).Nonempty) :
    mkt.nodalClearingPrice alloc₁ i ≤ mkt.nodalClearingPrice alloc₂ i := by
  have hne₁ : (activeAggregators alloc₁ i).Nonempty := hne₂.mono hsub
  simp only [nodalClearingPrice, hne₁, hne₂, ↓reduceDIte]
  rw [Finset.le_inf'_iff]
  exact fun m hm ↦ Finset.inf'_le (fun m' ↦ mkt.priceBid m' i) (hsub hm)

private theorem uniform_price_equilibrium_aux {alloc : Fin M → Fin N → ℝ} {i : Fin N}
    (hnn : ∀ m j, 0 ≤ alloc m j)
    (hprio : ∀ {m₁ m₂ : Fin M},
      mkt.priceBid m₂ i < mkt.priceBid m₁ i → 0 < alloc m₂ i → alloc m₁ i = mkt.pBid m₁ i)
    (hne : (activeAggregators alloc i).Nonempty) (m : Fin M) :
    (mkt.nodalClearingPrice alloc i < mkt.priceBid m i → alloc m i = mkt.pBid m i) ∧
    (mkt.priceBid m i < mkt.nodalClearingPrice alloc i → alloc m i = 0) ∧
    (0 < alloc m i → mkt.nodalClearingPrice alloc i ≤ mkt.priceBid m i) := by
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun hpos ↦ mkt.nodalClearingPrice_le_of_pos alloc hpos⟩
  · obtain ⟨m₂, hm₂_mem, hm₂_eq⟩ := Finset.exists_mem_eq_inf' hne (fun m' ↦ mkt.priceBid m' i)
    have hclear : mkt.nodalClearingPrice alloc i = mkt.priceBid m₂ i := by
      simp only [nodalClearingPrice_def, hne, ↓reduceDIte]; exact hm₂_eq
    exact hprio (hclear ▸ hgt) ((mem_activeAggregators alloc i m₂).mp hm₂_mem)
  · by_contra hne0
    exact not_lt_of_ge (mkt.nodalClearingPrice_le_of_pos alloc
      (lt_of_le_of_ne (hnn m i) (Ne.symm hne0))) hlt

/-- **Uniform-price auction equilibrium characterization for Step 2** (Definition 2.1): at any
globally optimal solution of `IsP2NonnegFeasible` with `(activeAggregators alloc i).Nonempty`,
bids above `k_{c,i}` are fully allocated, bids below `k_{c,i}` receive `0`, and positively
allocated bids satisfy `k_{c,i} ≤ priceBid m i`. -/
theorem p2_optimal_uniform_price_equilibrium (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hfeas : mkt.IsP2NonnegFeasible net lim x0 alloc lLb lUb)
    (hopt : ∀ alloc' lLb' lUb', mkt.IsP2NonnegFeasible net lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ mkt.p2Objective alloc)
    {i : Fin N} (hne : (activeAggregators alloc i).Nonempty) (m : Fin M) :
    (mkt.nodalClearingPrice alloc i < mkt.priceBid m i → alloc m i = mkt.pBid m i) ∧
    (mkt.priceBid m i < mkt.nodalClearingPrice alloc i → alloc m i = 0) ∧
    (0 < alloc m i → mkt.nodalClearingPrice alloc i ≤ mkt.priceBid m i) :=
  mkt.uniform_price_equilibrium_aux hfeas.2
    (fun hp hpos ↦ mkt.p2_optimal_prioritizes_higher_price net lim x0 hfeas hopt hp hpos) hne m

/-- **Uniform-price auction equilibrium characterization for sound Step 2** (Definition 2.1):
identical separation at any globally optimal solution of `IsP2SoundNonnegFeasible`. -/
theorem p2Sound_optimal_uniform_price_equilibrium (net : RadialNetwork N)
    (lim : RadialNetwork.NetworkLimits N) (x0 : Fin N → NominalBranchPoint)
    {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hfeas : mkt.IsP2SoundNonnegFeasible net lim x0 alloc lLb lUb)
    (hopt : ∀ alloc' lLb' lUb', mkt.IsP2SoundNonnegFeasible net lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ mkt.p2Objective alloc)
    {i : Fin N} (hne : (activeAggregators alloc i).Nonempty) (m : Fin M) :
    (mkt.nodalClearingPrice alloc i < mkt.priceBid m i → alloc m i = mkt.pBid m i) ∧
    (mkt.priceBid m i < mkt.nodalClearingPrice alloc i → alloc m i = 0) ∧
    (0 < alloc m i → mkt.nodalClearingPrice alloc i ≤ mkt.priceBid m i) :=
  mkt.uniform_price_equilibrium_aux hfeas.2
    (fun hp hpos ↦ mkt.p2Sound_optimal_prioritizes_higher_price net lim x0 hfeas hopt hp hpos) hne m

end AggregatorMarket

end

end Papers.arxiv_2207_04528
