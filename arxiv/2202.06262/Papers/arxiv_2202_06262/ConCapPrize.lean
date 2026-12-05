module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.ConCapCombine
public import Papers.arxiv_2202_06262.Defs
public import Papers.arxiv_2202_06262.Steiner

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Combining Connectivity, Capacities, and Penalties (Section 3: Theorem 3)

Formalizes Section 3 (, Theorem 3 ) of Dabas and
Gupta (`arXiv:2202.06262`): combining a connected prize-collecting solution (`ConPFL`) and a
capacitated prize-collecting solution (`CPFL` / `CPkM` / `CPkFL`) into a connected, capacitated,
prize-collecting solution preserving capacity and cardinality violations.

## Main definitions

- `Papers.arxiv_2202_06262.combineConCapPrize`: sets the penalty-paying clients to
  `S₁.penaltyClients ∪ S₂.penaltyClients` and applies `combineConCap` to the jointly served
  clients `𝒞 \ (𝒞_{p1} ∪ 𝒞_{p2})`.

## Main results

- `Papers.arxiv_2202_06262.combineConCapPrize_cost_le`: total combined prize-collecting cost
  is bounded by `Cost(S₁) + 2 · Cost(S₂)`.
- `Papers.arxiv_2202_06262.thm_ConCPFL`, `Papers.arxiv_2202_06262.thm_ConCPkFL`,
  `Papers.arxiv_2202_06262.thm_ConCPkM`: Theorem 3, establishing
  `(\alpha + 2\beta)`-approximations for `ConCPFL`, `ConCPkFL`, and `ConCPkM` preserving
  capacity and cardinality violations.
-/

public section

namespace Papers.arxiv_2202_06262

section PrizeCombine

variable {V : Type*}

/-- Combine a connected prize-collecting solution `S₁` (`ConPFL`) and a capacitated
prize-collecting solution `S₂` (`CPFL` / `CPkM` / `CPkFL`) on client set `clients`
(Section 3, ):
- pay penalty for `𝒞_p = S₁.penaltyClients ∪ S₂.penaltyClients`,
- serve the remaining clients `𝒞_r = clients \ 𝒞_p` using `S₂.assign`, opening only facilities
  serving at least one client in `𝒞_r`, and connect them to `S₁.tree` via `combineConCap`. -/
noncomputable def combineConCapPrize (clients : Finset V) (S₁ : ConPFLSolution V)
    (S₂ : PFLSolution V)
    (hassign₁ : ∀ j ∈ clients, j ∉ S₁.penaltyClients → S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) : ConPFLSolution V := by
  classical
  let pen := S₁.penaltyClients ∪ S₂.penaltyClients
  let served := servedClients clients pen
  have hassign₁' : ∀ j ∈ served, S₁.assign j ∈ S₁.opened := by
    intro j hj
    obtain ⟨hjC, hjPen⟩ := mem_servedClients_iff.1 hj
    exact hassign₁ j hjC fun h => hjPen (Finset.mem_union_left _ h)
  let base := combineConCap served
    ⟨⟨S₁.opened, S₁.assign⟩, S₁.tree⟩ ⟨S₂.opened, S₂.assign⟩ hassign₁' hT₁
  exact
    { opened := base.opened
      penaltyClients := pen
      assign := base.assign
      tree := base.tree }

theorem combineConCapPrize_penaltyClients [DecidableEq V] (clients : Finset V)
    (S₁ : ConPFLSolution V) (S₂ : PFLSolution V)
    (hassign₁ : ∀ j ∈ clients, j ∉ S₁.penaltyClients → S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    (combineConCapPrize clients S₁ S₂ hassign₁ hT₁).penaltyClients =
      S₁.penaltyClients ∪ S₂.penaltyClients := by
  classical
  ext j
  unfold combineConCapPrize
  simp

theorem combineConCapPrize_assign (clients : Finset V) (S₁ : ConPFLSolution V)
    (S₂ : PFLSolution V)
    (hassign₁ : ∀ j ∈ clients, j ∉ S₁.penaltyClients → S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    (combineConCapPrize clients S₁ S₂ hassign₁ hT₁).assign = S₂.assign := by
  classical
  unfold combineConCapPrize
  exact combineConCap_assign _ _ _ _ _

theorem combineConCapPrize_opened_subset {clients : Finset V} {S₁ : ConPFLSolution V}
    {S₂ : PFLSolution V}
    {hassign₁ : ∀ j ∈ clients, j ∉ S₁.penaltyClients → S₁.assign j ∈ S₁.opened}
    {hT₁ : IsSteinerTree S₁.opened S₁.tree}
    (hassign₂ : ∀ j ∈ clients, j ∉ S₂.penaltyClients → S₂.assign j ∈ S₂.opened) :
    (combineConCapPrize clients S₁ S₂ hassign₁ hT₁).opened ⊆ S₂.opened := by
  classical
  unfold combineConCapPrize
  dsimp only
  apply combineConCap_opened_subset
  intro j hj
  obtain ⟨hjC, hjPen⟩ := mem_servedClients_iff.1 hj
  exact hassign₂ j hjC fun h => hjPen (Finset.mem_union_right _ h)

theorem combineConCapPrize_isPFLFeasible {I : PFLInstance V} {S₁ : ConPFLSolution V}
    {S₂ : PFLSolution V} (h₁ : S₁.IsConPFLFeasible I) (h₂ : S₂.IsPFLFeasible I) :
    (combineConCapPrize I.clients S₁ S₂
      h₁.toPFL.assign_mem h₁.isSteinerTree).toPFLSolution.IsPFLFeasible I := by
  classical
  have hsub := combineConCapPrize_opened_subset (hassign₁ := h₁.toPFL.assign_mem)
    (hT₁ := h₁.isSteinerTree) h₂.assign_mem
  refine ⟨hsub.trans h₂.opened_subset, ?_, ?_⟩
  · rw [combineConCapPrize_penaltyClients]
    exact Finset.union_subset h₁.toPFL.penalty_subset h₂.penalty_subset
  · intro j hjC hjPen
    rw [combineConCapPrize_penaltyClients] at hjPen
    unfold combineConCapPrize
    dsimp only
    exact combineConCap_assign_mem (mem_servedClients_iff.2 ⟨hjC, by simpa using hjPen⟩)

theorem combineConCapPrize_isSteinerTree (clients : Finset V) (S₁ : ConPFLSolution V)
    (S₂ : PFLSolution V)
    (hassign₁ : ∀ j ∈ clients, j ∉ S₁.penaltyClients → S₁.assign j ∈ S₁.opened)
    (hT₁ : IsSteinerTree S₁.opened S₁.tree) :
    IsSteinerTree (combineConCapPrize clients S₁ S₂ hassign₁ hT₁).opened
      (combineConCapPrize clients S₁ S₂ hassign₁ hT₁).tree := by
  classical
  unfold combineConCapPrize
  exact combineConCap_isSteinerTree _ _ _ _ _

/-- Section 3 cost bound: the combined connected prize-collecting solution has cost at most
`Cost(S₁) + 2 · Cost(S₂)`. -/
theorem combineConCapPrize_cost_le [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V)
    (S₁ : ConPFLSolution V) (S₂ : PFLSolution V)
    (h₁ : S₁.IsConPFLFeasible I) (h₂ : S₂.IsPFLFeasible I) :
    (combineConCapPrize I.clients S₁ S₂ h₁.toPFL.assign_mem h₁.isSteinerTree).cost I ≤
      S₁.cost I + 2 * S₂.cost I := by
  classical
  set S := combineConCapPrize I.clients S₁ S₂ h₁.toPFL.assign_mem h₁.isSteinerTree
  have hsub_open : S.opened ⊆ S₂.opened :=
    combineConCapPrize_opened_subset (hassign₁ := h₁.toPFL.assign_mem)
      (hT₁ := h₁.isSteinerTree) h₂.assign_mem
  have hpen_eq : S.penaltyClients = S₁.penaltyClients ∪ S₂.penaltyClients :=
    combineConCapPrize_penaltyClients _ _ _ _ _
  have hassign_eq : S.assign = S₂.assign :=
    combineConCapPrize_assign _ _ _ _ _
  have hserved_sub₁ : servedClients I.clients S.penaltyClients ⊆
      servedClients I.clients S₁.penaltyClients := by
    intro j hj
    obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hj
    rw [hpen_eq] at hjP
    exact mem_servedClients_iff.2 ⟨hjC, fun h => hjP (Finset.mem_union_left _ h)⟩
  have hserved_sub₂ : servedClients I.clients S.penaltyClients ⊆
      servedClients I.clients S₂.penaltyClients := by
    intro j hj
    obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hj
    rw [hpen_eq] at hjP
    exact mem_servedClients_iff.2 ⟨hjC, fun h => hjP (Finset.mem_union_right _ h)⟩
  have hfac_le : facilityCost I.openCost S.opened ≤ facilityCost I.openCost S₂.opened :=
    facilityCost_mono hsub_open fun i hi => I.openCost_nonneg i (h₂.opened_subset hi)
  have hfac₁_nonneg : 0 ≤ facilityCost I.openCost S₁.opened :=
    facilityCost_nonneg fun i hi => I.openCost_nonneg i (h₁.toPFL.opened_subset hi)
  have hfac₂_nonneg : 0 ≤ facilityCost I.openCost S₂.opened :=
    facilityCost_nonneg fun i hi => I.openCost_nonneg i (h₂.opened_subset hi)
  have hpen_le : penaltyCost I.penalty S.penaltyClients ≤
      penaltyCost I.penalty S₁.penaltyClients + penaltyCost I.penalty S₂.penaltyClients := by
    rw [hpen_eq]
    exact penaltyCost_union_le fun j hj => I.penalty_nonneg j (h₁.toPFL.penalty_subset hj)
  have hpen₂_nonneg : 0 ≤ penaltyCost I.penalty S₂.penaltyClients :=
    penaltyCost_nonneg fun j hj => I.penalty_nonneg j (h₂.penalty_subset hj)
  have hserv₁_le : serviceCost (servedClients I.clients S.penaltyClients) S₁.assign ≤
      serviceCost (servedClients I.clients S₁.penaltyClients) S₁.assign :=
    serviceCost_mono hserved_sub₁ S₁.assign
  have hserv₂_le : serviceCost (servedClients I.clients S.penaltyClients) S₂.assign ≤
      serviceCost (servedClients I.clients S₂.penaltyClients) S₂.assign :=
    serviceCost_mono hserved_sub₂ S₂.assign
  have htree_le : steinerSumCost S.tree ≤
      steinerSumCost S₁.tree +
        serviceCost (servedClients I.clients S.penaltyClients) S₁.assign +
        serviceCost (servedClients I.clients S.penaltyClients) S₂.assign := by
    have hserved_eq : servedClients I.clients S.penaltyClients =
        servedClients I.clients (S₁.penaltyClients ∪ S₂.penaltyClients) := by
      rw [hpen_eq]
    rw [hserved_eq]
    unfold S combineConCapPrize
    dsimp only
    exact combineConCap_steinerSumCost_le _
      ⟨⟨S₁.opened, S₁.assign⟩, S₁.tree⟩ ⟨S₂.opened, S₂.assign⟩ _ h₁.isSteinerTree
  rw [ConPFLSolution.cost_eq, ConPFLSolution.cost_eq, PFLSolution.cost_eq, PFLSolution.cost_eq,
    PFLSolution.cost_eq, hassign_eq]
  linarith

end PrizeCombine

/-! ### Theorem 3: ConCPFL, ConCPkFL, and ConCPkM -/

section Theorem3

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- **Theorem 3 (, ConCPFL case)**:
Given an `α`-approximate solution `S₁` for `ConPFL` and a `β`-approximate solution `S₂` for `CPFL`
with capacity violation `γ_u`, `combineConCapPrize` produces a `ConCPFL` solution preserving
capacity violation `γ_u` with approximation factor `α + 2β`. -/
theorem thm_ConCPFL (I : CPFLInstance V) {α β γ_u : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConPFLSolution V) (S₂ : PFLSolution V)
    (hS₁_feas : S₁.IsConPFLFeasible I.toPFLInstance)
    (hS₁_approx : ∀ T : ConPFLSolution V, T.IsConPFLFeasible I.toPFLInstance →
      S₁.cost I.toPFLInstance ≤ α * T.cost I.toPFLInstance)
    (hS₂_feas : S₂.IsCPFLFeasibleWith I γ_u)
    (hS₂_approx : ∀ T : PFLSolution V, T.IsCPFLFeasible I →
      S₂.cost I.toPFLInstance ≤ β * T.cost I.toPFLInstance) :
    let S := combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCPFLFeasibleWith I γ_u ∧
      ∀ opt : ConPFLSolution V, opt.IsConCPFLFeasible I →
        S.cost I.toPFLInstance ≤ (α + 2 * β) * opt.cost I.toPFLInstance := by
  classical
  dsimp only
  set S := combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree
  have hsub : S.opened ⊆ S₂.opened :=
    combineConCapPrize_opened_subset hS₂_feas.toPFL.assign_mem
  have hserved_sub : servedClients I.clients S.penaltyClients ⊆
      servedClients I.clients S₂.penaltyClients := by
    intro j hj
    obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hj
    rw [combineConCapPrize_penaltyClients] at hjP
    exact mem_servedClients_iff.2 ⟨hjC, fun h => hjP (Finset.mem_union_right _ h)⟩
  refine ⟨⟨⟨combineConCapPrize_isPFLFeasible hS₁_feas hS₂_feas.toPFL, ?_⟩,
      combineConCapPrize_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCapPrize_assign]
    exact le_trans (by exact_mod_cast clientLoad_mono_served hserved_sub S₂.assign i)
      (hS₂_feas.cap_le i (hsub hi))
  · intro opt hopt
    have hopt_conpfl : opt.IsConPFLFeasible I.toPFLInstance :=
      ⟨hopt.toCPFL.toPFL, hopt.isSteinerTree⟩
    have h1 := hS₁_approx opt hopt_conpfl
    have h2 := hS₂_approx opt.toPFLSolution hopt.toCPFL
    have h2_le : opt.toPFLSolution.cost I.toPFLInstance ≤ opt.cost I.toPFLInstance := by
      rw [ConPFLSolution.cost_eq]
      linarith [steinerSumCost_nonneg opt.tree]
    have hcomb := combineConCapPrize_cost_le I.toPFLInstance S₁ S₂ hS₁_feas hS₂_feas.toPFL
    have h2' := h2.trans (mul_le_mul_of_nonneg_left h2_le hβ)
    nlinarith

/-- **Theorem 3 (, ConCPkFL case)**:
Given an `α`-approximate solution `S₁` for `ConPFL` and a `β`-approximate solution `S₂` for `CPkFL`
with capacity violation `γ_u` and cardinality violation `γ_k`, `combineConCapPrize` produces a
`ConCPkFL` solution preserving both violations with approximation factor `α + 2β`. -/
theorem thm_ConCPkFL (I : CPkFLInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConPFLSolution V) (S₂ : PFLSolution V)
    (hS₁_feas : S₁.IsConPFLFeasible I.toPFLInstance)
    (hS₁_approx : ∀ T : ConPFLSolution V, T.IsConPFLFeasible I.toPFLInstance →
      S₁.cost I.toPFLInstance ≤ α * T.cost I.toPFLInstance)
    (hS₂_feas : S₂.IsCPkFLFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : PFLSolution V, T.IsCPkFLFeasible I →
      S₂.cost I.toPFLInstance ≤ β * T.cost I.toPFLInstance) :
    let S := combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCPkFLFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConPFLSolution V, opt.IsConCPkFLFeasible I →
        S.cost I.toPFLInstance ≤ (α + 2 * β) * opt.cost I.toPFLInstance := by
  classical
  dsimp only
  set S := combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree
  have hsub : S.opened ⊆ S₂.opened :=
    combineConCapPrize_opened_subset hS₂_feas.toCPFL.toPFL.assign_mem
  have hserved_sub : servedClients I.clients S.penaltyClients ⊆
      servedClients I.clients S₂.penaltyClients := by
    intro j hj
    obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hj
    rw [combineConCapPrize_penaltyClients] at hjP
    exact mem_servedClients_iff.2 ⟨hjC, fun h => hjP (Finset.mem_union_right _ h)⟩
  refine ⟨⟨⟨⟨combineConCapPrize_isPFLFeasible hS₁_feas hS₂_feas.toCPFL.toPFL, ?_⟩, ?_⟩,
      combineConCapPrize_isSteinerTree _ _ _ _ _⟩, ?_⟩
  · intro i hi
    rw [combineConCapPrize_assign]
    exact le_trans (by exact_mod_cast clientLoad_mono_served hserved_sub S₂.assign i)
      (hS₂_feas.toCPFL.cap_le i (hsub hi))
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hS₂_feas.card_le
  · intro opt hopt
    have hopt_conpfl : opt.IsConPFLFeasible I.toPFLInstance :=
      ⟨hopt.toCPkFL.toCPFL.toPFL, hopt.isSteinerTree⟩
    have h1 := hS₁_approx opt hopt_conpfl
    have h2 := hS₂_approx opt.toPFLSolution hopt.toCPkFL
    have h2_le : opt.toPFLSolution.cost I.toPFLInstance ≤ opt.cost I.toPFLInstance := by
      rw [ConPFLSolution.cost_eq]
      linarith [steinerSumCost_nonneg opt.tree]
    have hcomb := combineConCapPrize_cost_le I.toPFLInstance S₁ S₂ hS₁_feas hS₂_feas.toCPFL.toPFL
    have h2' := h2.trans (mul_le_mul_of_nonneg_left h2_le hβ)
    nlinarith

/-- **Theorem 3 (, ConCPkM case)**:
Given an `α`-approximate solution `S₁` for `ConPFL` (with zero opening costs) and a `β`-approximate
solution `S₂` for `CPkM` with capacity violation `γ_u` and cardinality violation `γ_k`,
`combineConCapPrize` produces a `ConCPkM` solution preserving both violations with approximation
factor `α + 2β`. -/
theorem thm_ConCPkM (I : CPkMInstance V) {α β γ_u γ_k : ℝ} (hβ : 0 ≤ β)
    (S₁ : ConPFLSolution V) (S₂ : PFLSolution V)
    (hS₁_feas : S₁.IsConPFLFeasible I.toPFLInstance)
    (hS₁_approx : ∀ T : ConPFLSolution V, T.IsConPFLFeasible I.toPFLInstance →
      S₁.medianCost I ≤ α * T.medianCost I)
    (hS₂_feas : S₂.IsCPkMFeasibleWith I γ_u γ_k)
    (hS₂_approx : ∀ T : PFLSolution V, T.IsCPkMFeasible I →
      S₂.medianCost I ≤ β * T.medianCost I) :
    let S := combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree
    S.IsConCPkMFeasibleWith I γ_u γ_k ∧
      ∀ opt : ConPFLSolution V, opt.IsConCPkMFeasible I →
        S.medianCost I ≤ (α + 2 * β) * opt.medianCost I := by
  have h := thm_ConCPkFL I.toCPkFLInstance hβ S₁ S₂ hS₁_feas
    (fun T hT => by
      change S₁.cost I.toPFLInstance ≤ α * T.cost I.toPFLInstance
      rw [← ConPFLSolution.medianCost_eq_cost, ← ConPFLSolution.medianCost_eq_cost]
      exact hS₁_approx T hT)
    hS₂_feas
    (fun T hT => by
      change S₂.cost I.toPFLInstance ≤ β * T.cost I.toPFLInstance
      rw [← PFLSolution.medianCost_eq_cost, ← PFLSolution.medianCost_eq_cost]
      exact hS₂_approx T hT)
  refine ⟨h.1, fun opt hopt => ?_⟩
  rw [ConPFLSolution.medianCost_eq_cost, ConPFLSolution.medianCost_eq_cost]
  exact h.2 opt hopt

end Theorem3

end Papers.arxiv_2202_06262
