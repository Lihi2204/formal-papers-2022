module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14779.MarkovExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SDDP Subproblem Parameterization and Policy Graphs (`Section 3.1.1`)

This module formalizes the SDDP subproblem parameterization and policy-graph structure of
Section 3.1.1 (including Example 2 and Figure 2) of Castro, Bodur, and Song (`arXiv:2207.14779v2`)
under standard Lean axioms:

1. **Markov stage-data invariance** (`IsMarkovStageData`, `IsMarkovStageData.cont_congr`): non-root
   nodes in the same stage sharing the same MC state share identical continuous-recourse dimensions,
   costs, and constraint matrices/vectors.
2. **SDDP subproblem keys and policy graphs** (`SDDPSubproblemKey`, `sddpSubproblemKey`,
   `sddpStageSubproblems`, `sddpSubproblemNodes`, `sddpChildSubproblems`,
   `MarkovScenarioTree.mcState_injOn_children`, `card_sddpStageSubproblems_stage_two`): stage-2
   identity $|\mathcal{S}_2| = |\mathcal{N}_2|$ for every stage aggregation.
3. **Policy-graph consistency and Example 2 / Figure 2 subproblem counts**
   (`IsPolicyGraphConsistent`, `isPolicyGraphConsistent_hnAgg`, `isPolicyGraphConsistent_maAgg`,
   `isPolicyGraphConsistent_pmAgg`, `isPolicyGraphConsistent_mmAgg`,
   `isPolicyGraphConsistent_fhAgg`, `card_sddpStageSubproblems_hnAgg_eq_maAgg`,
   `example1MarkovTree_sddpStageSubproblems_hn_ma`,
   `example1MarkovTree_sddpStageSubproblems_mm`): unconditional policy-graph consistency for all
   five Table 1 aggregations and exact stage-(2, 3, 4) subproblem counts `(2, 2, 2)` for `HN`/`MA`
   and `(2, 4, 4)` for `MM` on `example1MarkovTree`.

Local-copy SDDP subproblems, Benders optimality and Farkas feasibility cuts, and the `S-LB`/`S-UB`
bounding and exactness theorems are developed in `Papers.arxiv_2207_14779.SDDPBounding`.

## Main declarations

* `Papers.arxiv_2207_14779.IsMarkovStageData`,
  `Papers.arxiv_2207_14779.IsMarkovStageData.cont_congr`: Markov stage-data condition and
  continuous cost/feasibility congruence.
* `Papers.arxiv_2207_14779.sddpSubproblemKey`,
  `Papers.arxiv_2207_14779.sddpStageSubproblems`,
  `Papers.arxiv_2207_14779.sddpSubproblemNodes`,
  `Papers.arxiv_2207_14779.sddpChildSubproblems`,
  `Papers.arxiv_2207_14779.card_sddpStageSubproblems_stage_two`: policy-graph parameterization
  and stage-2 count identity.
* `Papers.arxiv_2207_14779.IsPolicyGraphConsistent`,
  `Papers.arxiv_2207_14779.card_sddpStageSubproblems_hnAgg_eq_maAgg`,
  `Papers.arxiv_2207_14779.example1MarkovTree_sddpStageSubproblems_hn_ma`,
  `Papers.arxiv_2207_14779.example1MarkovTree_sddpStageSubproblems_mm`.

## Source correspondence

* `\label{sec:sddp}`, `\label{fig:sddp_sub}` (`sec-methodology.tex`,
  Section 3.1.1, and `figures/drawings/{ma_sddp,mm_sddp}.tex` of `arXiv:2207.14779v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. SDDP Subproblem Parameterization, Policy Graphs, and Example 2 -/

section PolicyGraph

variable {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}

/-- Markov stage-data condition (`sec-methodology.tex`, Section 3.1.1): any two non-root nodes in
the same stage sharing the same MC state share identical continuous-recourse dimensions, costs, and
constraint matrices/vectors. -/
def IsMarkovStageData (M : MarkovScenarioTree N s) {k r ℓ : ℕ}
    (P : MSILP N M.tree k r ℓ) : Prop :=
  ∀ n₁ n₂ : N, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
    M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
    P.mX n₁ = P.mX n₂ ∧ P.mAll n₁ = P.mAll n₂ ∧
      P.d n₁ = P.d n₂ ∧ P.h n₁ = P.h n₂ ∧
      HEq (P.J n₁) (P.J n₂) ∧ HEq (P.F n₁) (P.F n₂) ∧ HEq (P.f n₁) (P.f n₂) ∧
      HEq (P.C n₁) (P.C n₂) ∧ HEq (P.A n₁) (P.A n₂) ∧ HEq (P.D n₁) (P.D n₂) ∧
      HEq (P.B n₁) (P.B n₂) ∧ HEq (P.E n₁) (P.E n₂) ∧ HEq (P.b n₁) (P.b n₂)

theorem isMarkovStageData_def (M : MarkovScenarioTree N s) {k r ℓ : ℕ}
    (P : MSILP N M.tree k r ℓ) :
    IsMarkovStageData M P ↔
      ∀ n₁ n₂ : N, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
        M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
        P.mX n₁ = P.mX n₂ ∧ P.mAll n₁ = P.mAll n₂ ∧
          P.d n₁ = P.d n₂ ∧ P.h n₁ = P.h n₂ ∧
          HEq (P.J n₁) (P.J n₂) ∧ HEq (P.F n₁) (P.F n₂) ∧ HEq (P.f n₁) (P.f n₂) ∧
          HEq (P.C n₁) (P.C n₂) ∧ HEq (P.A n₁) (P.A n₂) ∧ HEq (P.D n₁) (P.D n₂) ∧
          HEq (P.B n₁) (P.B n₂) ∧ HEq (P.E n₁) (P.E n₂) ∧ HEq (P.b n₁) (P.b n₂) := Iff.rfl

@[simp, grind =]
theorem isMarkovStageData_iff {M : MarkovScenarioTree N s} {k r ℓ : ℕ}
    {P : MSILP N M.tree k r ℓ} :
    IsMarkovStageData M P ↔
      ∀ n₁ n₂ : N, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
        M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
        P.mX n₁ = P.mX n₂ ∧ P.mAll n₁ = P.mAll n₂ ∧
          P.d n₁ = P.d n₂ ∧ P.h n₁ = P.h n₂ ∧
          HEq (P.J n₁) (P.J n₂) ∧ HEq (P.F n₁) (P.F n₂) ∧ HEq (P.f n₁) (P.f n₂) ∧
          HEq (P.C n₁) (P.C n₂) ∧ HEq (P.A n₁) (P.A n₂) ∧ HEq (P.D n₁) (P.D n₂) ∧
          HEq (P.B n₁) (P.B n₂) ∧ HEq (P.E n₁) (P.E n₂) ∧ HEq (P.b n₁) (P.b n₂) := Iff.rfl

private theorem cont_congr_aux {k r ℓ mX₁ mX₂ mAll₁ mAll₂ : ℕ} (hmX : mX₁ = mX₂)
    (hmAll : mAll₁ = mAll₂) {d₁ d₂ : Fin k → ℝ} (hd : d₁ = d₂) {h₁ h₂ : Fin r → ℝ}
    (hh : h₁ = h₂) {J₁ : Matrix (Fin mX₁) (Fin k) ℝ} {J₂ : Matrix (Fin mX₂) (Fin k) ℝ}
    (hJ : HEq J₁ J₂) {F₁ : Matrix (Fin mX₁) (Fin k) ℝ} {F₂ : Matrix (Fin mX₂) (Fin k) ℝ}
    (hF : HEq F₁ F₂) {f₁ : Fin mX₁ → ℝ} {f₂ : Fin mX₂ → ℝ} (hf : HEq f₁ f₂)
    {C₁ : Matrix (Fin mAll₁) (Fin k) ℝ} {C₂ : Matrix (Fin mAll₂) (Fin k) ℝ} (hC : HEq C₁ C₂)
    {A₁ : Matrix (Fin mAll₁) (Fin k) ℝ} {A₂ : Matrix (Fin mAll₂) (Fin k) ℝ} (hA : HEq A₁ A₂)
    {D₁ : Matrix (Fin mAll₁) (Fin ℓ) ℝ} {D₂ : Matrix (Fin mAll₂) (Fin ℓ) ℝ} (hD : HEq D₁ D₂)
    {B₁ : Matrix (Fin mAll₁) (Fin ℓ) ℝ} {B₂ : Matrix (Fin mAll₂) (Fin ℓ) ℝ} (hB : HEq B₁ B₂)
    {E₁ : Matrix (Fin mAll₁) (Fin r) ℝ} {E₂ : Matrix (Fin mAll₂) (Fin r) ℝ} (hE : HEq E₁ E₂)
    {b₁ : Fin mAll₁ → ℝ} {b₂ : Fin mAll₂ → ℝ} (hb : HEq b₁ b₂)
    (xPar : Fin k → ℝ) (zPar zNode : Fin ℓ → ℝ) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) :
    d₁ ⬝ᵥ xNode + h₁ ⬝ᵥ yNode = d₂ ⬝ᵥ xNode + h₂ ⬝ᵥ yNode ∧
      ((F₁ *ᵥ xPar + f₁ ≤ J₁ *ᵥ xNode ∧
          A₁ *ᵥ xPar + B₁ *ᵥ zPar + b₁ ≤ C₁ *ᵥ xNode + D₁ *ᵥ zNode + E₁ *ᵥ yNode) ↔
        (F₂ *ᵥ xPar + f₂ ≤ J₂ *ᵥ xNode ∧
          A₂ *ᵥ xPar + B₂ *ᵥ zPar + b₂ ≤ C₂ *ᵥ xNode + D₂ *ᵥ zNode + E₂ *ᵥ yNode)) := by
  subst hmX; subst hmAll; subst hd; subst hh
  cases eq_of_heq hJ; cases eq_of_heq hF; cases eq_of_heq hf
  cases eq_of_heq hC; cases eq_of_heq hA; cases eq_of_heq hD
  cases eq_of_heq hB; cases eq_of_heq hE; cases eq_of_heq hb
  exact ⟨rfl, Iff.rfl⟩

/-- Under `IsMarkovStageData`, non-root nodes in the same stage with equal MC states have equal
continuous stage costs and equivalent continuous node-feasibility predicates. -/
theorem IsMarkovStageData.cont_congr {M : MarkovScenarioTree N s} {k r ℓ : ℕ}
    {P : MSILP N M.tree k r ℓ} (hM : IsMarkovStageData M P) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hst : M.tree.stage n₁ = M.tree.stage n₂) (hmc : M.mcState n₁ = M.mcState n₂)
    (xPar : Fin k → ℝ) (zPar zNode : Fin ℓ → ℝ) (xNode : Fin k → ℝ) (yNode : Fin r → ℝ) :
    P.nodeContCost n₁ xNode yNode = P.nodeContCost n₂ xNode yNode ∧
      (P.IsNodeContFeasible n₁ xPar zPar zNode xNode yNode ↔
        P.IsNodeContFeasible n₂ xPar zPar zNode xNode yNode) := by
  obtain ⟨hmX, hmAll, hd, hh, hJ, hF, hf, hC, hA, hD, hB, hE, hb⟩ :=
    hM n₁ n₂ hn₁ hn₂ hst hmc
  rw [P.nodeContCost_def, P.nodeContCost_def, P.isNodeContFeasible_def, P.isNodeContFeasible_def]
  exact cont_congr_aux hmX hmAll hd hh hJ hF hf hC hA hD hB hE hb xPar zPar zNode xNode yNode

/-- Parameter tuple $(t, m_t, \phi_t)$ indexing SDDP subproblems (`sec-methodology.tex`, line 85).
-/
abbrev SDDPSubproblemKey (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree) : Type :=
  Fin M.tree.horizon × (Fin s → ℝ) × agg.VarIdx

/-- SDDP subproblem parameterization $\sigma(n) := (t(n), m_t(n), \phi_t(n))$ of node `n`. -/
def sddpSubproblemKey (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree) (n : N) :
    SDDPSubproblemKey M agg :=
  (M.tree.stage n, M.mcState n, agg.phi n)

theorem sddpSubproblemKey_def (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (n : N) : sddpSubproblemKey M agg n = (M.tree.stage n, M.mcState n, agg.phi n) := rfl

@[simp, grind =]
theorem sddpSubproblemKey_apply (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (n : N) : sddpSubproblemKey M agg n = (M.tree.stage n, M.mcState n, agg.phi n) := rfl

theorem sddpSubproblemKey_eq_iff {M : MarkovScenarioTree N s} {agg : StageAggregation M.tree}
    {n₁ n₂ : N} :
    sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂ ↔
      M.tree.stage n₁ = M.tree.stage n₂ ∧ M.mcState n₁ = M.mcState n₂ ∧
        agg.phi n₁ = agg.phi n₂ := by
  simp only [sddpSubproblemKey_apply, Prod.mk.injEq]

/-- Finite set $\mathcal{S}_t$ of all SDDP subproblems defined at stage `t`
(`sec-methodology.tex`, line 85). -/
noncomputable def sddpStageSubproblems (M : MarkovScenarioTree N s)
    (agg : StageAggregation M.tree) (t : Fin M.tree.horizon) :
    Finset (SDDPSubproblemKey M agg) :=
  @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg) (M.tree.stageNodes t)

theorem sddpStageSubproblems_def (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (t : Fin M.tree.horizon) :
    sddpStageSubproblems M agg t =
      @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg) (M.tree.stageNodes t) := rfl

@[simp, grind =]
theorem mem_sddpStageSubproblems_iff {M : MarkovScenarioTree N s}
    {agg : StageAggregation M.tree} {t : Fin M.tree.horizon} {σ : SDDPSubproblemKey M agg} :
    σ ∈ sddpStageSubproblems M agg t ↔
      ∃ n ∈ M.tree.stageNodes t, sddpSubproblemKey M agg n = σ := by
  change σ ∈ @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg)
    (M.tree.stageNodes t) ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Scenario-tree node fiber $\mathcal{N}^S_t(\sigma) = \{n \in \mathcal{N}_t \mid \sigma(n) =
\sigma\}$ associated with SDDP subproblem `σ` (`sec-methodology.tex`, line 85). -/
noncomputable def sddpSubproblemNodes (M : MarkovScenarioTree N s)
    (agg : StageAggregation M.tree) (σ : SDDPSubproblemKey M agg) : Finset N :=
  @Finset.filter _ (fun n ↦ sddpSubproblemKey M agg n = σ) (Classical.decPred _)
    (M.tree.stageNodes σ.1)

theorem sddpSubproblemNodes_def (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (σ : SDDPSubproblemKey M agg) :
    sddpSubproblemNodes M agg σ =
      @Finset.filter _ (fun n ↦ sddpSubproblemKey M agg n = σ) (Classical.decPred _)
        (M.tree.stageNodes σ.1) := rfl

@[simp, grind =]
theorem mem_sddpSubproblemNodes_iff {M : MarkovScenarioTree N s} {agg : StageAggregation M.tree}
    {σ : SDDPSubproblemKey M agg} {n : N} :
    n ∈ sddpSubproblemNodes M agg σ ↔ sddpSubproblemKey M agg n = σ := by
  change n ∈ @Finset.filter _ (fun n ↦ sddpSubproblemKey M agg n = σ) (Classical.decPred _)
    (M.tree.stageNodes σ.1) ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _), M.tree.mem_stageNodes]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← h]; rfl, h⟩⟩

/-- Policy-graph children $\mathcal{C}^S(\sigma)$ of SDDP subproblem `σ` (`sec-methodology.tex`,
line 87). -/
noncomputable def sddpChildSubproblems (M : MarkovScenarioTree N s)
    (agg : StageAggregation M.tree) (σ : SDDPSubproblemKey M agg) :
    Finset (SDDPSubproblemKey M agg) :=
  @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg)
    ((sddpSubproblemNodes M agg σ).biUnion M.tree.children)

theorem sddpChildSubproblems_def (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (σ : SDDPSubproblemKey M agg) :
    sddpChildSubproblems M agg σ =
      @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg)
        ((sddpSubproblemNodes M agg σ).biUnion M.tree.children) := rfl

@[simp, grind =]
theorem mem_sddpChildSubproblems_iff {M : MarkovScenarioTree N s}
    {agg : StageAggregation M.tree} {σ σ' : SDDPSubproblemKey M agg} :
    σ' ∈ sddpChildSubproblems M agg σ ↔
      ∃ n ∈ sddpSubproblemNodes M agg σ, ∃ n' ∈ M.tree.children n,
        sddpSubproblemKey M agg n' = σ' := by
  change σ' ∈ @Finset.image _ _ (Classical.decEq _) (sddpSubproblemKey M agg)
    ((sddpSubproblemNodes M agg σ).biUnion M.tree.children) ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨n', ⟨n, hn, hn'⟩, hσ'⟩ ↦ ⟨n, hn, n', hn', hσ'⟩,
    fun ⟨n, hn, n', hn', hσ'⟩ ↦ ⟨n', ⟨n, hn, hn'⟩, hσ'⟩⟩

/-- Distinct children of the same scenario-tree node always have distinct MC states (and hence
distinct SDDP subproblem keys under every aggregation). -/
theorem MarkovScenarioTree.mcState_injOn_children (M : MarkovScenarioTree N s) (n : N) :
    Set.InjOn M.mcState (M.tree.children n) := by
  intro c₁ hc₁ c₂ hc₂ hmc
  rw [Finset.mem_coe] at hc₁ hc₂
  have hst₁ := M.tree.stage_of_mem_children hc₁
  have hst₂ := M.tree.stage_of_mem_children hc₂
  obtain ⟨hne₁, hpar₁⟩ := M.tree.mem_children.mp hc₁
  obtain ⟨hne₂, hpar₂⟩ := M.tree.mem_children.mp hc₂
  refine M.history_inj c₁ c₂ (Fin.ext (hst₁.trans hst₂.symm)) fun τ hτ ↦ ?_
  rcases Nat.eq_or_lt_of_le hτ with hτ_eq | hτ_lt
  · have hτ₂ : τ = (M.tree.stage c₂).val := hτ_eq.trans (hst₁.trans hst₂.symm)
    rw [hτ_eq, M.tree.ancAt_stage_eq_self, ← hτ_eq, hτ₂, M.tree.ancAt_stage_eq_self]
    exact hmc
  · have hle₁ : τ ≤ (M.tree.stage (M.tree.parent c₁)).val := by rw [hpar₁]; omega
    have hle₂ : τ ≤ (M.tree.stage (M.tree.parent c₂)).val := by rw [hpar₂]; omega
    rw [← M.tree.ancAt_parent hne₁ hle₁, ← M.tree.ancAt_parent hne₂ hle₂, hpar₁, hpar₂]

/-- Stage-2 SDDP subproblem count identity $|\mathcal{S}_2| = |\mathcal{N}_2|$
(`sec-methodology.tex`, line 85): in stage $2$ (`t.val = 1`), every node is a child of the root and
hence has a distinct MC state, so $|\mathcal{S}_2| = |\mathcal{N}_2|$ for every aggregation `agg`.
-/
theorem card_sddpStageSubproblems_stage_two (M : MarkovScenarioTree N s)
    (agg : StageAggregation M.tree) {t : Fin M.tree.horizon} (ht : t.val = 1) :
    (sddpStageSubproblems M agg t).card = (M.tree.stageNodes t).card := by
  classical
  have hEq : sddpStageSubproblems M agg t = (M.tree.stageNodes t).image (sddpSubproblemKey M agg) :=
    by ext σ; simp
  rw [hEq]
  refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ hkey ↦ ?_
  rw [Finset.mem_coe, M.tree.mem_stageNodes] at hn₁ hn₂
  have hchild : ∀ u : N, M.tree.stage u = t → u ∈ M.tree.children M.tree.root := fun u hu ↦ by
    have hu_val : (M.tree.stage u).val = 1 := hu ▸ ht
    have hne : u ≠ M.tree.root := fun hr ↦ by rw [hr, M.tree.stage_root_val] at hu_val; omega
    have hpar_val : (M.tree.stage (M.tree.parent u)).val = 0 := by
      have hp := M.tree.stage_parent u hne; omega
    exact M.tree.mem_children.mpr ⟨hne, M.tree.stage_val_eq_zero_iff.mp hpar_val⟩
  exact M.mcState_injOn_children M.tree.root (hchild n₁ hn₁) (hchild n₂ hn₂)
    (sddpSubproblemKey_eq_iff.mp hkey).2.1

/-- Policy-graph consistency (`sec-methodology.tex`, lines 87–88): nodes mapped to the same SDDP
subproblem key have matching child subproblem keys with identical conditional transition
probabilities. -/
def IsPolicyGraphConsistent (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree) : Prop :=
  ∀ n₁ n₂ n₁' : N, sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂ →
    n₁' ∈ M.tree.children n₁ →
    ∃ n₂' ∈ M.tree.children n₂,
      sddpSubproblemKey M agg n₂' = sddpSubproblemKey M agg n₁' ∧
        M.tree.transProb n₁ n₁' = M.tree.transProb n₂ n₂'

theorem isPolicyGraphConsistent_def (M : MarkovScenarioTree N s)
    (agg : StageAggregation M.tree) :
    IsPolicyGraphConsistent M agg ↔
      ∀ n₁ n₂ n₁' : N, sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂ →
        n₁' ∈ M.tree.children n₁ →
        ∃ n₂' ∈ M.tree.children n₂,
          sddpSubproblemKey M agg n₂' = sddpSubproblemKey M agg n₁' ∧
            M.tree.transProb n₁ n₁' = M.tree.transProb n₂ n₂' := Iff.rfl

@[simp, grind =]
theorem isPolicyGraphConsistent_iff {M : MarkovScenarioTree N s}
    {agg : StageAggregation M.tree} :
    IsPolicyGraphConsistent M agg ↔
      ∀ n₁ n₂ n₁' : N, sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂ →
        n₁' ∈ M.tree.children n₁ →
        ∃ n₂' ∈ M.tree.children n₂,
          sddpSubproblemKey M agg n₂' = sddpSubproblemKey M agg n₁' ∧
            M.tree.transProb n₁ n₁' = M.tree.transProb n₂ n₂' := Iff.rfl

private theorem isPolicyGraphConsistent_of_child_phi {M : MarkovScenarioTree N s}
    {agg : StageAggregation M.tree}
    (hphi : ∀ {n₁ n₂ n₁' n₂' : N}, M.tree.stage n₁ = M.tree.stage n₂ →
      M.mcState n₁ = M.mcState n₂ → agg.phi n₁ = agg.phi n₂ →
      n₁' ∈ M.tree.children n₁ → n₂' ∈ M.tree.children n₂ →
      M.mcState n₂' = M.mcState n₁' → agg.phi n₂' = agg.phi n₁') :
    IsPolicyGraphConsistent M agg := by
  intro n₁ n₂ n₁' hkey hn₁'
  obtain ⟨hst, hmc, hp⟩ := sddpSubproblemKey_eq_iff.mp hkey
  obtain ⟨n₂', hn₂', hmc'⟩ := M.markov_children_state n₁ n₂ n₁' hst hmc hn₁'
  have hst' : M.tree.stage n₂' = M.tree.stage n₁' := Fin.ext <| by
    rw [M.tree.stage_of_mem_children hn₂', M.tree.stage_of_mem_children hn₁',
      congrArg Fin.val hst]
  exact ⟨n₂', hn₂', sddpSubproblemKey_eq_iff.mpr ⟨hst', hmc', hphi hst hmc hp hn₁' hn₂' hmc'⟩,
    M.markov_transProb n₁ n₂ n₁' n₂' hst hmc hn₁' hn₂' hmc'.symm⟩

/-- Here-and-Now (`HN`) aggregation satisfies `IsPolicyGraphConsistent` unconditionally. -/
theorem isPolicyGraphConsistent_hnAgg (M : MarkovScenarioTree N s) :
    IsPolicyGraphConsistent M M.hnAgg :=
  isPolicyGraphConsistent_of_child_phi fun hst _ _ hn₁' hn₂' _ ↦
    M.hnAgg_phi_eq_iff.mpr <| Fin.ext <| by
      rw [M.tree.stage_of_mem_children hn₂', M.tree.stage_of_mem_children hn₁',
        congrArg Fin.val hst]

/-- Markovian (`MA`) aggregation satisfies `IsPolicyGraphConsistent` unconditionally. -/
theorem isPolicyGraphConsistent_maAgg (M : MarkovScenarioTree N s) :
    IsPolicyGraphConsistent M M.maAgg :=
  isPolicyGraphConsistent_of_child_phi fun {_ _ n₁' n₂'} hst _ _ hn₁' hn₂' hmc' ↦ by
    have hst' : M.tree.stage n₂' = M.tree.stage n₁' := Fin.ext <| by
      rw [M.tree.stage_of_mem_children hn₂', M.tree.stage_of_mem_children hn₁',
        congrArg Fin.val hst]
    exact (M.maAgg_phi_eq_iff rfl hst'.symm).mpr hmc'

/-- Partial Markovian (`PM`) aggregation satisfies `IsPolicyGraphConsistent` unconditionally. -/
theorem isPolicyGraphConsistent_pmAgg (M : MarkovScenarioTree N s) {sBar : ℕ} (hsBar : sBar ≤ s) :
    IsPolicyGraphConsistent M (M.pmAgg sBar hsBar) :=
  isPolicyGraphConsistent_of_child_phi fun {_ _ n₁' n₂'} hst hmc _ hn₁' hn₂' hmc' ↦ by
    have hst' : M.tree.stage n₂' = M.tree.stage n₁' := Fin.ext <| by
      rw [M.tree.stage_of_mem_children hn₂', M.tree.stage_of_mem_children hn₁',
        congrArg Fin.val hst]
    rw [(M.pmAgg_phi_eq_iff hsBar rfl hst'.symm), (M.tree.mem_children.mp hn₂').2,
      (M.tree.mem_children.mp hn₁').2, hmc]
    exact ⟨hmc', rfl⟩

/-- Double Markovian (`MM`) aggregation satisfies `IsPolicyGraphConsistent` unconditionally. -/
theorem isPolicyGraphConsistent_mmAgg (M : MarkovScenarioTree N s) :
    IsPolicyGraphConsistent M M.mmAgg :=
  isPolicyGraphConsistent_of_child_phi fun {_ _ n₁' n₂'} hst hmc _ hn₁' hn₂' hmc' ↦ by
    have hst' : M.tree.stage n₂' = M.tree.stage n₁' := Fin.ext <| by
      rw [M.tree.stage_of_mem_children hn₂', M.tree.stage_of_mem_children hn₁',
        congrArg Fin.val hst]
    rw [(M.mmAgg_phi_eq_iff rfl hst'.symm), (M.tree.mem_children.mp hn₂').2,
      (M.tree.mem_children.mp hn₁').2]
    exact ⟨hmc', hmc.symm⟩

/-- Full History (`FH`) aggregation satisfies `IsPolicyGraphConsistent` unconditionally. -/
theorem isPolicyGraphConsistent_fhAgg (M : MarkovScenarioTree N s) :
    IsPolicyGraphConsistent M M.fhAgg := by
  intro n₁ n₂ n₁' hkey hn₁'
  have heq : n₁ = n₂ := M.fhAgg_phi_eq_iff.mp (sddpSubproblemKey_eq_iff.mp hkey).2.2
  subst heq
  exact ⟨n₁', hn₁', rfl, rfl⟩

private theorem card_sddpStageSubproblems_eq_numGroups_of_refines_ma
    (M : MarkovScenarioTree N s) {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (href : (M.matrixAggregation Φ).Refines M.maAgg) (t : Fin M.tree.horizon) :
    (sddpStageSubproblems M (M.matrixAggregation Φ) t).card =
      (M.matrixAggregation Φ).numGroups t := by
  classical
  let agg := M.matrixAggregation Φ
  have hEq : sddpStageSubproblems M agg t =
      (M.tree.stageNodes t).image (sddpSubproblemKey M agg) := by ext σ; simp
  rw [hEq, M.matrixAggregation_numGroups]
  let _ : DecidableEq (Fin (d t) → ℝ) := Classical.decEq _
  let g : ↥(M.tree.stageNodes t) → Fin (d t) → ℝ :=
    fun ⟨u, hu⟩ ↦ M.applyStageMatrix Φ t u (M.tree.mem_stageNodes.mp hu)
  let img := @Finset.image _ _ (Classical.decEq _) g (M.tree.stageNodes t).attach
  change ((M.tree.stageNodes t).image (sddpSubproblemKey M agg)).card = img.card
  symm
  refine Finset.card_bij
    (fun v hv ↦ sddpSubproblemKey M agg
      (Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)).1)
    (fun v hv ↦ Finset.mem_image_of_mem _
      (Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)).2)
    (fun v₁ hv₁ v₂ hv₂ hk ↦ ?_) (fun σ hσ ↦ ?_)
  · let x₁ := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v₁ |>.mp hv₁)
    let x₂ := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v₂ |>.mp hv₂)
    obtain ⟨_, h1⟩ := Classical.choose_spec
      (@Finset.mem_image _ _ (Classical.decEq _) g _ v₁ |>.mp hv₁)
    obtain ⟨_, h2⟩ := Classical.choose_spec
      (@Finset.mem_image _ _ (Classical.decEq _) g _ v₂ |>.mp hv₂)
    have hp := (sddpSubproblemKey_eq_iff.mp hk).2.2
    have happ := (M.matrixAggregation_phi_eq_iff Φ (M.tree.mem_stageNodes.mp x₁.2)
      (M.tree.mem_stageNodes.mp x₂.2)).mp hp
    exact h1.symm.trans (happ.trans h2)
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hσ
    let v := M.applyStageMatrix Φ t n (M.tree.mem_stageNodes.mp hn)
    have hv : v ∈ img := @Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mpr
      ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨v, hv, ?_⟩
    let x := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)
    obtain ⟨_, hx⟩ := Classical.choose_spec
      (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)
    have hp : agg.phi x.1 = agg.phi n := (M.matrixAggregation_phi_eq_iff Φ
      (M.tree.mem_stageNodes.mp x.2) (M.tree.mem_stageNodes.mp hn)).mpr hx
    have hst : M.tree.stage x.1 = M.tree.stage n :=
      (M.tree.mem_stageNodes.mp x.2).trans (M.tree.mem_stageNodes.mp hn).symm
    have hmc : M.mcState x.1 = M.mcState n :=
      (M.maAgg_phi_eq_iff (M.tree.mem_stageNodes.mp x.2) (M.tree.mem_stageNodes.mp hn)).mp
        (href x.1 n hp)
    exact sddpSubproblemKey_eq_iff.mpr ⟨hst, hmc, hp⟩

/-- Under `HN` and `MA`, every stage `t` produces the exact same number of SDDP subproblems, equal
to `M.maAgg.numGroups t`. -/
theorem card_sddpStageSubproblems_hnAgg_eq_maAgg (M : MarkovScenarioTree N s)
    (t : Fin M.tree.horizon) :
    (sddpStageSubproblems M M.hnAgg t).card = (sddpStageSubproblems M M.maAgg t).card ∧
      (sddpStageSubproblems M M.maAgg t).card = M.maAgg.numGroups t := by
  classical
  have hma : (sddpStageSubproblems M M.maAgg t).card = M.maAgg.numGroups t :=
    card_sddpStageSubproblems_eq_numGroups_of_refines_ma M (maMatrix s)
      (StageAggregation.Refines.refl _) t
  refine ⟨?_, hma⟩
  have h1 : sddpStageSubproblems M M.hnAgg t =
      (M.tree.stageNodes t).image (sddpSubproblemKey M M.hnAgg) := by ext σ; simp
  have h2 : sddpStageSubproblems M M.maAgg t =
      (M.tree.stageNodes t).image (sddpSubproblemKey M M.maAgg) := by ext σ; simp
  rw [h1, h2]
  refine Finset.card_bij
    (fun σ hσ ↦ sddpSubproblemKey M M.maAgg (Classical.choose (Finset.mem_image.mp hσ)))
    (fun σ hσ ↦ Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.mp hσ)).1)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨_, hEq₁⟩ := Classical.choose_spec (Finset.mem_image.mp hσ₁)
    obtain ⟨_, hEq₂⟩ := Classical.choose_spec (Finset.mem_image.mp hσ₂)
    obtain ⟨hst, hmc, _⟩ := sddpSubproblemKey_eq_iff.mp heq
    rw [← hEq₁, ← hEq₂]
    exact sddpSubproblemKey_eq_iff.mpr ⟨hst, hmc, M.hnAgg_phi_eq_iff.mpr hst⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hσ
    have hmem : sddpSubproblemKey M M.hnAgg n ∈
        (M.tree.stageNodes t).image (sddpSubproblemKey M M.hnAgg) :=
      Finset.mem_image_of_mem _ hn
    refine ⟨sddpSubproblemKey M M.hnAgg n, hmem, ?_⟩
    obtain ⟨hx, hkey⟩ := Classical.choose_spec (Finset.mem_image.mp hmem)
    obtain ⟨hst, hmc, _⟩ := sddpSubproblemKey_eq_iff.mp hkey
    exact sddpSubproblemKey_eq_iff.mpr ⟨hst, hmc,
      (M.maAgg_phi_eq_iff (M.tree.mem_stageNodes.mp hx) (M.tree.mem_stageNodes.mp hn)).mpr hmc⟩

/-- Example 2 & Figure 2 (`ma_sddp.tex`): on `example1MarkovTree`, both `HN` and `MA` define
`(2, 2, 2)` SDDP subproblems across stages $t = 2, 3, 4$ ($6$ non-root subproblems in total). -/
theorem example1MarkovTree_sddpStageSubproblems_hn_ma :
    (sddpStageSubproblems example1MarkovTree example1MarkovTree.hnAgg ⟨1, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.hnAgg ⟨2, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.hnAgg ⟨3, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.maAgg ⟨1, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.maAgg ⟨2, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.maAgg ⟨3, by decide⟩).card = 2 :=
  by
  obtain ⟨_, hm1, hm2, hm3⟩ := example1MarkovTree_maAgg_numGroups
  obtain ⟨eh1, em1⟩ := card_sddpStageSubproblems_hnAgg_eq_maAgg example1MarkovTree ⟨1, by decide⟩
  obtain ⟨eh2, em2⟩ := card_sddpStageSubproblems_hnAgg_eq_maAgg example1MarkovTree ⟨2, by decide⟩
  obtain ⟨eh3, em3⟩ := card_sddpStageSubproblems_hnAgg_eq_maAgg example1MarkovTree ⟨3, by decide⟩
  exact ⟨eh1.trans (em1.trans hm1), eh2.trans (em2.trans hm2), eh3.trans (em3.trans hm3),
    em1.trans hm1, em2.trans hm2, em3.trans hm3⟩

/-- Example 2 & Figure 2 (`mm_sddp.tex`): on `example1MarkovTree`, `MM` defines `(2, 4, 4)` SDDP
subproblems across stages $t = 2, 3, 4$ ($10$ non-root subproblems in total). -/
theorem example1MarkovTree_sddpStageSubproblems_mm :
    (sddpStageSubproblems example1MarkovTree example1MarkovTree.mmAgg ⟨1, by decide⟩).card = 2 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.mmAgg ⟨2, by decide⟩).card = 4 ∧
      (sddpStageSubproblems example1MarkovTree example1MarkovTree.mmAgg ⟨3, by decide⟩).card = 4 :=
  by
  obtain ⟨_, h1, h2, h3⟩ := example1MarkovTree_mmAgg_numGroups
  have href : example1MarkovTree.mmAgg.Refines example1MarkovTree.maAgg :=
    (example1MarkovTree.mmAgg_refines_pmAgg le_rfl).trans
      (example1MarkovTree.pmAgg_refines_maAgg le_rfl)
  exact ⟨(card_sddpStageSubproblems_eq_numGroups_of_refines_ma example1MarkovTree (mmMatrix 1) href
      ⟨1, by decide⟩).trans h1,
    (card_sddpStageSubproblems_eq_numGroups_of_refines_ma example1MarkovTree (mmMatrix 1) href
      ⟨2, by decide⟩).trans h2,
    (card_sddpStageSubproblems_eq_numGroups_of_refines_ma example1MarkovTree (mmMatrix 1) href
      ⟨3, by decide⟩).trans h3⟩

end PolicyGraph

end Papers.arxiv_2207_14779
