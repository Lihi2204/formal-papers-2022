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

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2207_14779.SDDPBranchCut
public import Papers.arxiv_2207_14779.TwoStageLDR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SDDP Subproblems, Policy-Graph Invariance, and Local-Copy Formulation

This module formalizes Sections 3.1.1–3.1.2 and 3.2.2 (including Example 3 / Figure 3) of Castro,
Bodur, and Song (`arXiv:2207.14779v2`) under standard Lean axioms:

1. **Parent-separated Bellman value function and policy-graph invariance**:
   `MSILP.aggParentCostToGo`, unconditional invariance across `SDDPSubproblemKey`
   (`HN`/`MA`/`PM`/`MM`/`FH`), sharp `LDR-T`/`LDR-M` node-subproblem congruence
   (`MSILP.ldrNodeVal_eq_of_sddpKey_and_parent`), and the counterexample
   (`exists_ldrT_ldrM_mismatch_of_same_sddpSubproblemKey`) showing $\sigma(n_1) = \sigma(n_2)$ alone
   does not equate `LDR-T`/`LDR-M` subproblems at stage $t \ge 3$.
2. **Local-copy SDDP subproblems, Example 3, and printed-cut counterexample**: `SDDPCut`,
   `sddpTransProb`, `MSILP.IsSDDPSubproblemCut`, `MSILP.IsSDDPSubproblemFeasible`,
   `MSILP.sddpSubproblemVal`, forward-pass copy propagation (`MSILP.sddp_forward_local_copy_eq`,
   `example3_ma_forward_backward`), and `exists_printedSDDPCut_invalid`.

Repaired Benders optimality cuts, Farkas feasibility cuts, and `S-LB`/`S-UB` bounding are in
`Papers.arxiv_2207_14779.SDDPBounding`.

## Main declarations

* `Papers.arxiv_2207_14779.MSILP.aggParentCostToGo`,
  `Papers.arxiv_2207_14779.MSILP.aggParentCostToGo_eq_of_sddpSubproblemKey_eq`: parent-separated
  Bellman value function and unconditional policy-graph node-invariance across `HN`/`MA`/`PM`/`MM`/
  `FH`.
* `Papers.arxiv_2207_14779.MSILP.ldrNodeVal_eq_of_sddpKey_and_parent`,
  `Papers.arxiv_2207_14779.exists_ldrT_ldrM_mismatch_of_same_sddpSubproblemKey`: sharp congruence
  and counterexample for `LDR-T`/`LDR-M` node subproblems sharing $\sigma(n)$.
* `Papers.arxiv_2207_14779.SDDPCut`, `Papers.arxiv_2207_14779.sddpTransProb`,
  `Papers.arxiv_2207_14779.MSILP.IsSDDPSubproblemCut`,
  `Papers.arxiv_2207_14779.MSILP.sddpSubproblemVal`,
  `Papers.arxiv_2207_14779.example3_ma_forward_backward`,
  `Papers.arxiv_2207_14779.exists_printedSDDPCut_invalid`: local-copy SDDP subproblem LP,
  Example 3 propagation, and printed-cut counterexample.

## Source correspondence

* `\label{sec:sddp}`, `\label{eq:sub_zcopy}`–`\label{eq:sddp_cut}`, and Section 3.2.2
  (`sec-methodology.tex`, `arXiv:2207.14779v2`).

## Formalization Notes

* `sec-methodology.tex` lines 142–144 (`arXiv:2207.14779v2`) omit $-D_{\sigma'}^\top
  \pi^{\eqref{eq:sub_allvars}}$ on $\zeta_{\phi(n')}$ and child-cut $\beta$ dual terms in the
  displayed SDDP Benders cut (`exists_printedSDDPCut_invalid`).
* `sec-methodology.tex` line 244 (`arXiv:2207.14779v2`) states that $\sigma(n) = \sigma(n')$
  implies identical `LDR-T`/`LDR-M` cost-to-go functions; at stage $t \ge 3$ with $A_n \neq 0$ (or
  $B_n \neq 0$), differing parents cause unequal `ldrNodeVal`
  (`exists_ldrT_ldrM_mismatch_of_same_sddpSubproblemKey`; sharp repair in
  `MSILP.ldrNodeVal_eq_of_sddpKey_and_parent`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Parent-Separated Bellman Value Function and Policy-Graph Invariance -/

private theorem upperSum_bij {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → EReal} {g : β → EReal} (i : ∀ a ∈ s, β) (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a ha, i a ha = b) (h : ∀ a ha, f a = g (i a ha)) :
    upperSum s f = upperSum t g := by
  by_cases htop : ∃ a ∈ s, f a = ⊤
  · obtain ⟨a, ha, hfa⟩ := htop
    rw [upperSum_eq_top_iff.mpr ⟨a, ha, hfa⟩,
      upperSum_eq_top_iff.mpr ⟨i a ha, hi a ha, (h a ha).symm.trans hfa⟩]
  · have htop' : ¬∃ b ∈ t, g b = ⊤ := fun ⟨b, hb, hgb⟩ ↦
      let ⟨a, ha, hab⟩ := i_surj b hb; htop ⟨a, ha, (h a ha).trans (hab.symm ▸ hgb)⟩
    push Not at htop htop'
    rw [upperSum_of_forall_ne_top htop, upperSum_of_forall_ne_top htop']
    exact Finset.sum_bij i hi i_inj i_surj h

private theorem example1_ne_root {n : Example1Node} (h : n.1.1.val ≠ 0) :
    n ≠ example1MarkovTree.tree.root := fun hr ↦
  h ((congrArg (fun u ↦ (example1MarkovTree.tree.stage u).val) hr).trans
    example1MarkovTree.tree.stage_root_val)

namespace MSILP

section ParentCostToGo

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ) (agg : StageAggregation T)

/-- Parent-separated Bellman value function
$Q^{\mathrm{par}}_n(x_{\mathrm{par}}, z_{\mathrm{par}}, z^A) \in [-\infty, +\infty]$. -/
noncomputable def aggParentCostToGo (n : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) : EReal :=
  sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
    P.IsNodeContFeasible n xPar zPar (zAReal (agg.phi n)) xNode yNode ∧
    v = upperAdd (P.nodeContCost n xNode yNode : EReal)
      (upperSum (T.children n) (fun n' ↦
        (T.transProb n n' : EReal) * P.aggCostToGo agg n' xNode zAReal)) }

theorem aggParentCostToGo_def (n : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo agg n xPar zPar zAReal =
      sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
        P.IsNodeContFeasible n xPar zPar (zAReal (agg.phi n)) xNode yNode ∧
        v = upperAdd (P.nodeContCost n xNode yNode : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * P.aggCostToGo agg n' xNode zAReal)) } := by rfl

/-- Evaluating `aggParentCostToGo` at $z_{\mathrm{par}} = z^A_{\phi(a(n))}$ recovers `aggCostToGo`.
-/
theorem aggCostToGo_eq_aggParentCostToGo (n : N) (xPar : Fin k → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggCostToGo agg n xPar zAReal =
      P.aggParentCostToGo agg n xPar (zAReal (agg.phi (T.parent n))) zAReal := by
  rw [P.aggCostToGo_def, P.aggParentCostToGo_def]

/-- Self-contained Bellman recursion for `aggParentCostToGo`. -/
theorem aggParentCostToGo_bellman (n : N) (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo agg n xPar zPar zAReal =
      sInf { v : EReal | ∃ (xNode : Fin k → ℝ) (yNode : Fin r → ℝ),
        P.IsNodeContFeasible n xPar zPar (zAReal (agg.phi n)) xNode yNode ∧
        v = upperAdd (P.nodeContCost n xNode yNode : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) *
              P.aggParentCostToGo agg n' xNode (zAReal (agg.phi n)) zAReal)) } := by
  rw [P.aggParentCostToGo_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine exists₂_congr fun xNode yNode ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_congr rfl fun n' hn' ↦ by
    rw [P.aggCostToGo_eq_aggParentCostToGo, (T.mem_children.mp hn').2]]

end ParentCostToGo

section MarkovInvariance

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
  {M : MarkovScenarioTree N s} {P : MSILP N M.tree k r ℓ}

/-- Unconditional policy-graph node-invariance across `sddpSubproblemNodes`: under
`IsMarkovStageData` and `IsPolicyGraphConsistent`, any two non-root nodes sharing $\sigma(n_1) =
\sigma(n_2)$ have identical parent-separated Bellman value functions `aggParentCostToGo`. -/
theorem aggParentCostToGo_eq_of_sddpSubproblemKey_eq {agg : StageAggregation M.tree}
    (hM : IsMarkovStageData M P) (hPG : IsPolicyGraphConsistent M agg) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo agg n₁ xPar zPar zAReal =
      P.aggParentCostToGo agg n₂ xPar zPar zAReal := by
  suffices ∀ d : ℕ, ∀ m₁ m₂ : N, M.tree.horizon - 1 - (M.tree.stage m₁).val = d →
      m₁ ≠ M.tree.root → m₂ ≠ M.tree.root →
      sddpSubproblemKey M agg m₁ = sddpSubproblemKey M agg m₂ →
      ∀ (xP : Fin k → ℝ) (zP : Fin ℓ → ℝ),
        P.aggParentCostToGo agg m₁ xP zP zAReal =
          P.aggParentCostToGo agg m₂ xP zP zAReal from
    this _ n₁ n₂ rfl hn₁ hn₂ hkey xPar zPar
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m₁ m₂ hd hm₁ hm₂ hkm xP zP
    obtain ⟨hst, hmc, hphi⟩ := sddpSubproblemKey_eq_iff.mp hkm
    rw [P.aggParentCostToGo_bellman, P.aggParentCostToGo_bellman]
    congr 1; ext v; simp only [Set.mem_ofPred_eq]
    refine exists₂_congr fun xNode yNode ↦ ?_
    obtain ⟨hcost, hfeas⟩ :=
      hM.cont_congr hm₁ hm₂ hst hmc xP zP (zAReal (agg.phi m₁)) xNode yNode
    have hfeas' : P.IsNodeContFeasible m₁ xP zP (zAReal (agg.phi m₁)) xNode yNode ↔
        P.IsNodeContFeasible m₂ xP zP (zAReal (agg.phi m₂)) xNode yNode := by
      simpa only [hphi] using hfeas
    refine and_congr hfeas' (by
      rw [hcost, hphi]
      have hsum : upperSum (M.tree.children m₁) (fun c₁ ↦ (M.tree.transProb m₁ c₁ : EReal) *
            P.aggParentCostToGo agg c₁ xNode (zAReal (agg.phi m₂)) zAReal) =
          upperSum (M.tree.children m₂) (fun c₂ ↦ (M.tree.transProb m₂ c₂ : EReal) *
            P.aggParentCostToGo agg c₂ xNode (zAReal (agg.phi m₂)) zAReal) := by
        refine upperSum_bij (fun c₁ hc₁ ↦ (hPG m₁ m₂ c₁ hkm hc₁).choose)
          (fun c₁ hc₁ ↦ (hPG m₁ m₂ c₁ hkm hc₁).choose_spec.1)
          (fun c₁ hc₁ c₁' hc₁' heq ↦ M.mcState_injOn_children m₁ hc₁ hc₁'
            (sddpSubproblemKey_eq_iff.mp ((hPG m₁ m₂ c₁ hkm hc₁).choose_spec.2.1.symm.trans
              (heq ▸ (hPG m₁ m₂ c₁' hkm hc₁').choose_spec.2.1))).2.1)
          (fun c₂ hc₂ ↦ let ⟨c₁, hc₁, hkc₁, _⟩ := hPG m₂ m₁ c₂ hkm.symm hc₂
            ⟨c₁, hc₁, M.mcState_injOn_children m₂ (hPG m₁ m₂ c₁ hkm hc₁).choose_spec.1 hc₂
              (sddpSubproblemKey_eq_iff.mp
                ((hPG m₁ m₂ c₁ hkm hc₁).choose_spec.2.1.trans hkc₁)).2.1⟩) fun c₁ hc₁ ↦ ?_
        obtain ⟨hc₂, hkc, hprob⟩ := (hPG m₁ m₂ c₁ hkm hc₁).choose_spec
        have hlt : M.tree.horizon - 1 - (M.tree.stage c₁).val < d := by
          have := M.tree.stage_of_mem_children hc₁
          have := M.tree.stage_lt_horizon_of_mem_children hc₁; omega
        exact congrArg₂ (· * ·) (congrArg Real.toEReal hprob)
          (ih _ hlt c₁ _ rfl (M.tree.mem_children.mp hc₁).1 (M.tree.mem_children.mp hc₂).1
            hkc.symm _ _)
      rw [hsum])

/-- Node-invariance of `aggParentCostToGo` under `HN` aggregation. -/
theorem aggParentCostToGo_eq_hnAgg (hM : IsMarkovStageData M P) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M M.hnAgg n₁ = sddpSubproblemKey M M.hnAgg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : M.hnAgg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo M.hnAgg n₁ xPar zPar zAReal =
      P.aggParentCostToGo M.hnAgg n₂ xPar zPar zAReal :=
  P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM (isPolicyGraphConsistent_hnAgg M)
    hn₁ hn₂ hkey xPar zPar zAReal

/-- Node-invariance of `aggParentCostToGo` under `MA` aggregation. -/
theorem aggParentCostToGo_eq_maAgg (hM : IsMarkovStageData M P) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M M.maAgg n₁ = sddpSubproblemKey M M.maAgg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : M.maAgg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo M.maAgg n₁ xPar zPar zAReal =
      P.aggParentCostToGo M.maAgg n₂ xPar zPar zAReal :=
  P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM (isPolicyGraphConsistent_maAgg M)
    hn₁ hn₂ hkey xPar zPar zAReal

/-- Node-invariance of `aggParentCostToGo` under `PM` aggregation. -/
theorem aggParentCostToGo_eq_pmAgg {sBar : ℕ} (hsBar : sBar ≤ s) (hM : IsMarkovStageData M P)
    {n₁ n₂ : N} (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M (M.pmAgg sBar hsBar) n₁ =
      sddpSubproblemKey M (M.pmAgg sBar hsBar) n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : (M.pmAgg sBar hsBar).VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo (M.pmAgg sBar hsBar) n₁ xPar zPar zAReal =
      P.aggParentCostToGo (M.pmAgg sBar hsBar) n₂ xPar zPar zAReal :=
  P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM (isPolicyGraphConsistent_pmAgg M hsBar)
    hn₁ hn₂ hkey xPar zPar zAReal

/-- Node-invariance of `aggParentCostToGo` under `MM` aggregation. -/
theorem aggParentCostToGo_eq_mmAgg (hM : IsMarkovStageData M P) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M M.mmAgg n₁ = sddpSubproblemKey M M.mmAgg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : M.mmAgg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo M.mmAgg n₁ xPar zPar zAReal =
      P.aggParentCostToGo M.mmAgg n₂ xPar zPar zAReal :=
  P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM (isPolicyGraphConsistent_mmAgg M)
    hn₁ hn₂ hkey xPar zPar zAReal

/-- Node-invariance of `aggParentCostToGo` under `FH` aggregation. -/
theorem aggParentCostToGo_eq_fhAgg (hM : IsMarkovStageData M P) {n₁ n₂ : N}
    (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M M.fhAgg n₁ = sddpSubproblemKey M M.fhAgg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (zAReal : M.fhAgg.VarIdx → Fin ℓ → ℝ) :
    P.aggParentCostToGo M.fhAgg n₁ xPar zPar zAReal =
      P.aggParentCostToGo M.fhAgg n₂ xPar zPar zAReal :=
  P.aggParentCostToGo_eq_of_sddpSubproblemKey_eq hM (isPolicyGraphConsistent_fhAgg M)
    hn₁ hn₂ hkey xPar zPar zAReal

private theorem ldrNodeSubproblem_congr_aux {mAll₁ mAll₂ : ℕ} (hmAll : mAll₁ = mAll₂)
    {h₁ h₂ : Fin r → ℝ} (hh : h₁ = h₂)
    {C₁ : Matrix (Fin mAll₁) (Fin k) ℝ} {C₂ : Matrix (Fin mAll₂) (Fin k) ℝ} (hC : HEq C₁ C₂)
    {A₁ : Matrix (Fin mAll₁) (Fin k) ℝ} {A₂ : Matrix (Fin mAll₂) (Fin k) ℝ} (hA : HEq A₁ A₂)
    {D₁ : Matrix (Fin mAll₁) (Fin ℓ) ℝ} {D₂ : Matrix (Fin mAll₂) (Fin ℓ) ℝ} (hD : HEq D₁ D₂)
    {B₁ : Matrix (Fin mAll₁) (Fin ℓ) ℝ} {B₂ : Matrix (Fin mAll₂) (Fin ℓ) ℝ} (hB : HEq B₁ B₂)
    {E₁ : Matrix (Fin mAll₁) (Fin r) ℝ} {E₂ : Matrix (Fin mAll₂) (Fin r) ℝ} (hE : HEq E₁ E₂)
    {b₁ : Fin mAll₁ → ℝ} {b₂ : Fin mAll₂ → ℝ} (hb : HEq b₁ b₂)
    {xPar₁ xPar₂ x₁ x₂ : Fin k → ℝ} (hx : x₁ = x₂) (hxPar : A₁ = 0 ∨ xPar₁ = xPar₂)
    {zPar₁ zPar₂ z₁ z₂ : Fin ℓ → ℝ} (hz : z₁ = z₂) (hzPar : B₁ = 0 ∨ zPar₁ = zPar₂)
    (yNode : Fin r → ℝ) :
    h₁ ⬝ᵥ yNode = h₂ ⬝ᵥ yNode ∧
      ((A₁ *ᵥ xPar₁ + B₁ *ᵥ zPar₁ + b₁ ≤ C₁ *ᵥ x₁ + D₁ *ᵥ z₁ + E₁ *ᵥ yNode) ↔
        (A₂ *ᵥ xPar₂ + B₂ *ᵥ zPar₂ + b₂ ≤ C₂ *ᵥ x₂ + D₂ *ᵥ z₂ + E₂ *ᵥ yNode)) := by
  subst hmAll hh hx hz
  cases eq_of_heq hC; cases eq_of_heq hA; cases eq_of_heq hD
  cases eq_of_heq hB; cases eq_of_heq hE; cases eq_of_heq hb
  have hAx : A₁ *ᵥ xPar₁ = A₁ *ᵥ xPar₂ := by rcases hxPar with rfl | rfl <;> simp
  have hBz : B₁ *ᵥ zPar₁ = B₁ *ᵥ zPar₂ := by rcases hzPar with rfl | rfl <;> simp
  rw [hAx, hBz]; exact ⟨rfl, Iff.rfl⟩

private theorem evalLDRT_congr {lStage : Fin M.tree.horizon → ℕ} (μ : LDRTParam M.tree lStage k)
    {t₁ t₂ : Fin M.tree.horizon} (ht : t₁ = t₂)
    {ξ₁ : Fin (lStage t₁) → ℝ} {ξ₂ : Fin (lStage t₂) → ℝ} (hξ : HEq ξ₁ ξ₂) :
    (μ t₁)ᵀ *ᵥ ξ₁ = (μ t₂)ᵀ *ᵥ ξ₂ := by subst ht; cases eq_of_heq hξ; rfl

private theorem evalLDRM_congr {lStage : Fin M.tree.horizon → ℕ} (μ : LDRMParam M lStage k)
    {i₁ i₂ : M.maAgg.VarIdx} (hi : i₁ = i₂)
    {ξ₁ : Fin (lStage i₁.1) → ℝ} {ξ₂ : Fin (lStage i₂.1) → ℝ} (hξ : HEq ξ₁ ξ₂) :
    (μ i₁)ᵀ *ᵥ ξ₁ = (μ i₂)ᵀ *ᵥ ξ₂ := by subst hi; cases eq_of_heq hξ; rfl

/-- Sharp node-subproblem congruence for `LDR-T` and `LDR-M` (Section 3.2.2): under
`IsMarkovStageData` and Markovian realizations, two non-root nodes sharing $\sigma(n_1) =
\sigma(n_2)$ have identical `LDR-T` and `LDR-M` recourse values `ldrNodeVal` whenever parent inputs
match across active $(A_{n_1}, B_{n_1})$ couplings. -/
theorem ldrNodeVal_eq_of_sddpKey_and_parent {agg : StageAggregation M.tree}
    {lStage : Fin M.tree.horizon → ℕ} {data : StageRandomData M.tree lStage}
    (hM : IsMarkovStageData M P)
    (hXi : ∀ u₁ u₂ : N, M.tree.stage u₁ = M.tree.stage u₂ →
      M.mcState u₁ = M.mcState u₂ → HEq (data.ξ u₁) (data.ξ u₂))
    {n₁ n₂ : N} (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂)
    (hParX : P.A n₁ = 0 ∨ M.mcState (M.tree.parent n₁) = M.mcState (M.tree.parent n₂))
    (hParZ : P.B n₁ = 0 ∨ agg.phi (M.tree.parent n₁) = agg.phi (M.tree.parent n₂))
    (μT : LDRTParam M.tree lStage k) (μM : LDRMParam M lStage k)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrNodeVal agg (evalLDRT data) n₁ μT zAReal =
      P.ldrNodeVal agg (evalLDRT data) n₂ μT zAReal ∧
    P.ldrNodeVal agg (evalLDRM M data) n₁ μM zAReal =
      P.ldrNodeVal agg (evalLDRM M data) n₂ μM zAReal := by
  obtain ⟨hst, hmc, hphi⟩ := sddpSubproblemKey_eq_iff.mp hkey
  obtain ⟨_, hmAll, _, hh, _, _, _, hC, hA, hD, hB, hE, hb⟩ := hM n₁ n₂ hn₁ hn₂ hst hmc
  have hstP : M.tree.stage (M.tree.parent n₁) = M.tree.stage (M.tree.parent n₂) := Fin.ext <| by
    have := M.tree.stage_parent n₁ hn₁; have := M.tree.stage_parent n₂ hn₂
    have := congrArg Fin.val hst; omega
  have hT {u₁ u₂} (hs : M.tree.stage u₁ = M.tree.stage u₂) (hm : M.mcState u₁ = M.mcState u₂) :
      evalLDRT data μT u₁ = evalLDRT data μT u₂ := evalLDRT_congr μT hs (hXi u₁ u₂ hs hm)
  have hM' {u₁ u₂} (hs : M.tree.stage u₁ = M.tree.stage u₂) (hm : M.mcState u₁ = M.mcState u₂) :
      evalLDRM M data μM u₁ = evalLDRM M data μM u₂ :=
    evalLDRM_congr μM ((M.maAgg_phi_eq_iff rfl hs.symm).mpr hm) (hXi u₁ u₂ hs hm)
  have hzP := hParZ.imp_right (congrArg zAReal)
  refine ⟨?_, ?_⟩
  · rw [P.ldrNodeVal_def, P.ldrNodeVal_def]; congr 2; ext val; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun yNode ↦ ?_
    obtain ⟨hc, hf⟩ := ldrNodeSubproblem_congr_aux hmAll hh hC hA hD hB hE hb
      (hT hst hmc) (hParX.imp_right (hT hstP)) (congrArg zAReal hphi) hzP yNode
    rw [P.isLDRNodeSubproblemFeasible_def, P.isLDRNodeSubproblemFeasible_def, hc]
    exact and_congr hf Iff.rfl
  · rw [P.ldrNodeVal_def, P.ldrNodeVal_def]; congr 2; ext val; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun yNode ↦ ?_
    obtain ⟨hc, hf⟩ := ldrNodeSubproblem_congr_aux hmAll hh hC hA hD hB hE hb
      (hM' hst hmc) (hParX.imp_right (hM' hstP)) (congrArg zAReal hphi) hzP yNode
    rw [P.isLDRNodeSubproblemFeasible_def, P.isLDRNodeSubproblemFeasible_def, hc]
    exact and_congr hf Iff.rfl

end MarkovInvariance

end MSILP

private theorem example1_parent_trajLD :
    example1MarkovTree.tree.parent trajLD = example1MarkovTree.tree.root :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j; rfl)))

private theorem example1_parent_trajLDD : example1MarkovTree.tree.parent trajLDD = trajLD :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> rfl)))

private theorem example1_parent_trajLLD : example1MarkovTree.tree.parent trajLLD = trajLL :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> rfl)))

private theorem example1_parent_trajLDDD : example1MarkovTree.tree.parent trajLDDD = trajLDD :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> rfl)))

/-- Counterexample to Section 3.2.2 (`sec-methodology.tex` line 244): on `example1MarkovTree` under
`MA`, stage-3 nodes `trajLDD` and `trajLLD` share $\sigma(\mathrm{LDD}) = \sigma(\mathrm{LLD})$
with `IsMarkovStageData` and Markovian realizations, yet their `LDR-T` and `LDR-M` recourse values
differ because $m_2(\mathrm{LD}) \neq m_2(\mathrm{LL})$. -/
theorem exists_ldrT_ldrM_mismatch_of_same_sddpSubproblemKey :
    ∃ (P : MSILP Example1Node example1MarkovTree.tree 1 1 1)
      (data : StageRandomData example1MarkovTree.tree (fun _ ↦ 1))
      (μT : LDRTParam example1MarkovTree.tree (fun _ ↦ 1) 1)
      (μM : LDRMParam example1MarkovTree (fun _ ↦ 1) 1)
      (zA : example1MarkovTree.maAgg.VarIdx → Fin 1 → ℤ) (n₁ n₂ : Example1Node),
      IsMarkovStageData example1MarkovTree P ∧
      (∀ u₁ u₂ : Example1Node, example1MarkovTree.tree.stage u₁ =
        example1MarkovTree.tree.stage u₂ →
        example1MarkovTree.mcState u₁ = example1MarkovTree.mcState u₂ →
        data.ξ u₁ = data.ξ u₂) ∧
      P.IsLDRFirstStageFeasible example1MarkovTree.maAgg (evalLDRT data) 0 μT zA ∧
      P.IsLDRFirstStageFeasible example1MarkovTree.maAgg
        (evalLDRM example1MarkovTree data) 0 μM zA ∧
      n₁ ≠ example1MarkovTree.tree.root ∧ n₂ ≠ example1MarkovTree.tree.root ∧
      sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg n₁ =
        sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg n₂ ∧
      P.ldrNodeVal example1MarkovTree.maAgg (evalLDRT data) n₁ μT
        (fun idx ↦ intVecToReal (zA idx)) ≠
        P.ldrNodeVal example1MarkovTree.maAgg (evalLDRT data) n₂ μT
          (fun idx ↦ intVecToReal (zA idx)) ∧
      P.ldrNodeVal example1MarkovTree.maAgg (evalLDRM example1MarkovTree data) n₁ μM
        (fun idx ↦ intVecToReal (zA idx)) ≠
        P.ldrNodeVal example1MarkovTree.maAgg (evalLDRM example1MarkovTree data) n₂ μM
          (fun idx ↦ intVecToReal (zA idx)) := by
  let M := example1MarkovTree
  let P : MSILP Example1Node M.tree 1 1 1 :=
    { mZ := fun _ ↦ 0, mX := fun _ ↦ 0, mAll := fun _ ↦ 1
      c := fun _ _ ↦ 0, d := fun _ _ ↦ 0, h := fun _ _ ↦ 1
      H := fun _ ↦ 0, G := fun _ ↦ 0, g := fun _ ↦ Fin.elim0
      J := fun _ ↦ 0, F := fun _ ↦ 0, f := fun _ ↦ Fin.elim0
      C := fun _ ↦ 0, A := fun _ ↦ 1, D := fun _ ↦ 0, B := fun _ ↦ 0
      E := fun _ ↦ 1, b := fun _ _ ↦ 0 }
  let data : StageRandomData M.tree (fun _ ↦ 1) := ⟨fun n ↦ M.mcState n⟩
  let μT : LDRTParam M.tree (fun _ ↦ 1) 1 := fun _ ↦ 1
  let μM : LDRMParam M (fun _ ↦ 1) 1 := fun _ ↦ 1
  have hfs {Param : Type} (xOfμ : Param → Example1Node → Fin 1 → ℝ) (μ : Param) :
      P.IsLDRFirstStageFeasible M.maAgg xOfμ 0 μ 0 := by
    rw [P.isLDRFirstStageFeasible_def, P.isAggFirstStageFeasible_def, P.isRootFeasible_def,
      P.isRootFeasibleReal_def]
    exact ⟨⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp [P]⟩,
      fun _ _ ↦ by rw [P.isNodeZFeasibleReal_def]; exact fun i ↦ i.elim0⟩, fun _ _ i ↦ i.elim0⟩
  have hval {Param : Type} (xOfμ : Param → Example1Node → Fin 1 → ℝ) (μ : Param)
      (n : Example1Node) :
      P.ldrNodeVal M.maAgg xOfμ n μ (fun idx ↦ intVecToReal ((0 : M.maAgg.VarIdx → Fin 1 → ℤ) idx))
        = ((xOfμ μ (M.tree.parent n) 0 : ℝ) : EReal) := by
    rw [P.ldrNodeVal_def]
    refine le_antisymm (sInf_le ⟨xOfμ μ (M.tree.parent n) 0, ⟨xOfμ μ (M.tree.parent n), ?_, ?_⟩,
      rfl⟩) (le_sInf ?_)
    · rw [P.isLDRNodeSubproblemFeasible_def]; intro i; fin_cases i; simp [P]
    · simp [P, dotProduct]
    · rintro _ ⟨_, ⟨yNode, hy, rfl⟩, rfl⟩
      rw [P.isLDRNodeSubproblemFeasible_def] at hy; have hy0 := hy (0 : Fin 1)
      simp only [P, Matrix.one_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero,
        zero_add, dotProduct, Fin.sum_univ_one, one_mul] at hy0 ⊢
      exact EReal.coe_le_coe_iff.mpr hy0
  refine ⟨P, data, μT, μM, 0, trajLDD, trajLLD,
    fun _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩,
    fun _ _ _ hmc ↦ hmc, hfs _ μT, hfs _ μM, example1_ne_root (by decide),
    example1_ne_root (by decide),
    sddpSubproblemKey_eq_iff.mpr ⟨rfl, rfl, example1_trajLLD_trajLDD_ma_eq_mm_ne.2.1.symm⟩, ?_, ?_⟩
  · rw [hval _ μT trajLDD, hval _ μT trajLLD, example1_parent_trajLDD, example1_parent_trajLLD]
    intro hEq; have hR := EReal.coe_eq_coe_iff.mp hEq
    simp only [evalLDRT_apply, μT, Matrix.transpose_one, Matrix.one_mulVec, data] at hR
    have hEmb : lightDarkEmbed .dark = lightDarkEmbed .light :=
      funext fun i ↦ by fin_cases i; exact hR
    exact nomatch lightDarkEmbed_injective hEmb
  · rw [hval _ μM trajLDD, hval _ μM trajLLD, example1_parent_trajLDD, example1_parent_trajLLD]
    intro hEq; have hR := EReal.coe_eq_coe_iff.mp hEq
    simp only [evalLDRM_apply, μM, Matrix.transpose_one, Matrix.one_mulVec, data] at hR
    have hEmb : lightDarkEmbed .dark = lightDarkEmbed .light :=
      funext fun i ↦ by fin_cases i; exact hR
    exact nomatch lightDarkEmbed_injective hEmb

/-! ### 2. Local-Copy SDDP Subproblems, Example 3, and Printed-Cut Counterexample -/

/-- Affine SDDP cut functional separating parent continuous state `xPar`, parent integer-group
vector `zPar`, and full local copy `ζ`. -/
@[ext]
structure SDDPCut {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    (agg : StageAggregation T) (k ℓ : ℕ) where
  /-- Slope vector $\alpha \in \mathbb{R}^k$ on $x_{a(n)}$. -/
  α : Fin k → ℝ
  /-- Slope vector $\beta_{\mathrm{par}} \in \mathbb{R}^\ell$ on $\zeta_{\phi(a(n))}$. -/
  βPar : Fin ℓ → ℝ
  /-- Slope family $\beta_{\mathrm{full}} \in \prod_{\mathrm{idx}} \mathbb{R}^\ell$ on $\zeta$. -/
  βFull : agg.VarIdx → Fin ℓ → ℝ
  /-- Scalar intercept $\gamma \in \mathbb{R}$. -/
  γ : ℝ

/-- Evaluates an `SDDPCut` at `(xPar, zPar, ζ)`. -/
def SDDPCut.eval {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {agg : StageAggregation T} {k ℓ : ℕ} (c : SDDPCut agg k ℓ)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ) : ℝ :=
  c.α ⬝ᵥ xPar + c.βPar ⬝ᵥ zPar + (∑ idx : agg.VarIdx, c.βFull idx ⬝ᵥ ζ idx) + c.γ

theorem SDDPCut.eval_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {agg : StageAggregation T} {k ℓ : ℕ} (c : SDDPCut agg k ℓ) :
    c.eval = fun xPar zPar ζ ↦
      c.α ⬝ᵥ xPar + c.βPar ⬝ᵥ zPar + (∑ idx : agg.VarIdx, c.βFull idx ⬝ᵥ ζ idx) + c.γ := by rfl

@[simp, grind =]
theorem SDDPCut.eval_apply {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {agg : StageAggregation T} {k ℓ : ℕ} (c : SDDPCut agg k ℓ)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ) :
    c.eval xPar zPar ζ =
      c.α ⬝ᵥ xPar + c.βPar ⬝ᵥ zPar + (∑ idx : agg.VarIdx, c.βFull idx ⬝ᵥ ζ idx) + c.γ := by rfl

/-- Policy-graph transition probability $\bar{p}_{\sigma \sigma'}$. -/
noncomputable def sddpTransProb {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (σ σ' : SDDPSubproblemKey M agg) : ℝ :=
  @dite ℝ (∃ n ∈ sddpSubproblemNodes M agg σ, ∃ n' ∈ M.tree.children n,
      sddpSubproblemKey M agg n' = σ') (Classical.propDecidable _)
    (fun h ↦ M.tree.transProb h.choose h.choose_spec.2.choose) (fun _ ↦ 0)

theorem sddpTransProb_def {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    (σ σ' : SDDPSubproblemKey M agg) :
    sddpTransProb M agg σ σ' =
      @dite ℝ (∃ n ∈ sddpSubproblemNodes M agg σ, ∃ n' ∈ M.tree.children n,
          sddpSubproblemKey M agg n' = σ') (Classical.propDecidable _)
        (fun h ↦ M.tree.transProb h.choose h.choose_spec.2.choose) (fun _ ↦ 0) := by rfl

/-- Policy-graph transition probabilities agree with scenario-tree transition probabilities. -/
theorem sddpTransProb_eq_transProb {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree) {n n' : N}
    (hn' : n' ∈ M.tree.children n) :
    sddpTransProb M agg (sddpSubproblemKey M agg n) (sddpSubproblemKey M agg n') =
      M.tree.transProb n n' := by
  classical
  rw [sddpTransProb_def]; split_ifs with h
  · obtain ⟨hm, hm'⟩ := h.choose_spec; obtain ⟨hm'_mem, hm'_key⟩ := hm'.choose_spec
    obtain ⟨hst, hmc, _⟩ := sddpSubproblemKey_eq_iff.mp (mem_sddpSubproblemNodes_iff.mp hm)
    exact M.markov_transProb h.choose n hm'.choose n' hst hmc hm'_mem hn'
      (sddpSubproblemKey_eq_iff.mp hm'_key).2.1
  · exact (h ⟨n, mem_sddpSubproblemNodes_iff.mpr rfl, n', hn', rfl⟩).elim

/-- Every policy-graph child edge carries strictly positive transition probability. -/
theorem sddpTransProb_pos {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (agg : StageAggregation M.tree)
    {σ σ' : SDDPSubproblemKey M agg} (hσ' : σ' ∈ sddpChildSubproblems M agg σ) :
    0 < sddpTransProb M agg σ σ' := by
  obtain ⟨n, hn, n', hn', rfl⟩ := mem_sddpChildSubproblems_iff.mp hσ'
  rw [← mem_sddpSubproblemNodes_iff.mp hn, sddpTransProb_eq_transProb M agg hn']
  exact M.tree.transProb_pos n n'

namespace MSILP

section LocalCopySubproblem

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
  (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)

/-- Validity of an `SDDPCut` on SDDP subproblem `σ`: underestimates `aggParentCostToGo` at every
node `n ∈ sddpSubproblemNodes M agg σ` and all `(xPar, zPar, ζ)`. -/
def IsSDDPSubproblemCut (σ : SDDPSubproblemKey M agg) (c : SDDPCut agg k ℓ) : Prop :=
  ∀ n ∈ sddpSubproblemNodes M agg σ,
    ∀ (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ),
      (c.eval xPar zPar ζ : EReal) ≤ P.aggParentCostToGo agg n xPar zPar ζ

@[simp, grind =]
theorem isSDDPSubproblemCut_iff {σ : SDDPSubproblemKey M agg} {c : SDDPCut agg k ℓ} :
    P.IsSDDPSubproblemCut M agg σ c ↔
      ∀ n ∈ sddpSubproblemNodes M agg σ,
        ∀ (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζ : agg.VarIdx → Fin ℓ → ℝ),
          (c.eval xPar zPar ζ : EReal) ≤ P.aggParentCostToGo agg n xPar zPar ζ := Iff.rfl

/-- Bridge from `IsSDDPSubproblemCut` to `Optimization.IsBendersCut` on any finite domain. -/
theorem IsSDDPSubproblemCut.isBendersCut {M : MarkovScenarioTree N s} {P : MSILP N M.tree k r ℓ}
    {agg : StageAggregation M.tree} {σ : SDDPSubproblemKey M agg} {c : SDDPCut agg k ℓ}
    (hc : P.IsSDDPSubproblemCut M agg σ c) {n : N} (hn : n ∈ sddpSubproblemNodes M agg σ)
    {Dom : Set ((Fin k → ℝ) × (Fin ℓ → ℝ) × (agg.VarIdx → Fin ℓ → ℝ))}
    (hFin : ∀ p ∈ Dom, P.aggParentCostToGo agg n p.1 p.2.1 p.2.2 ≠ ⊤ ∧
      P.aggParentCostToGo agg n p.1 p.2.1 p.2.2 ≠ ⊥) :
    Optimization.IsBendersCut Dom
      (fun p ↦ (P.aggParentCostToGo agg n p.1 p.2.1 p.2.2).toReal)
      (fun p ↦ c.eval p.1 p.2.1 p.2.2) := by
  rw [Optimization.isBendersCut_iff]; intro p hp
  obtain ⟨q, hq⟩ := EReal.canLift.prf _ (hFin p hp)
  have hle := hc n hn p.1 p.2.1 p.2.2; rw [← hq, EReal.coe_le_coe_iff] at hle
  simpa only [← hq, EReal.toReal_coe] using hle

/-- Feasibility of `(xSub, ySub, ζSub, θChild)` in the local-copy SDDP subproblem at representative
node `n` (`\eqref{eq:st_onlyx}`, `\eqref{eq:sub_zcopy}`, `\eqref{eq:sub_allvars}`,
`\eqref{eq:sddp_cut}`). -/
def IsSDDPSubproblemFeasible {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (n : N)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ)
    (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ) : Prop :=
  P.F n *ᵥ xPar + P.f n ≤ P.J n *ᵥ xSub ∧ ζSub = ζPar ∧
    P.A n *ᵥ xPar + P.B n *ᵥ zPar + P.b n ≤
      P.C n *ᵥ xSub + P.D n *ᵥ ζSub (agg.phi n) + P.E n *ᵥ ySub ∧
    ∀ (σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n))) (i : CutIdx σ'.1),
      (cuts σ'.1 i).eval xSub (ζSub (agg.phi n)) ζSub ≤ θChild σ'

theorem isSDDPSubproblemFeasible_def {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (n : N)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ)
    (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ) :
    P.IsSDDPSubproblemFeasible M agg cuts n xPar zPar ζPar xSub ySub ζSub θChild ↔
      P.F n *ᵥ xPar + P.f n ≤ P.J n *ᵥ xSub ∧ ζSub = ζPar ∧
        P.A n *ᵥ xPar + P.B n *ᵥ zPar + P.b n ≤
          P.C n *ᵥ xSub + P.D n *ᵥ ζSub (agg.phi n) + P.E n *ᵥ ySub ∧
        ∀ (σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n))) (i : CutIdx σ'.1),
          (cuts σ'.1 i).eval xSub (ζSub (agg.phi n)) ζSub ≤ θChild σ' := Iff.rfl

theorem isSDDPSubproblemFeasible_iff_nodeContFeasible {CutIdx : SDDPSubproblemKey M agg → Type*}
    {cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ} {n : N}
    {xPar : Fin k → ℝ} {zPar : Fin ℓ → ℝ} {ζPar : agg.VarIdx → Fin ℓ → ℝ}
    {xSub : Fin k → ℝ} {ySub : Fin r → ℝ} {ζSub : agg.VarIdx → Fin ℓ → ℝ}
    {θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ} :
    P.IsSDDPSubproblemFeasible M agg cuts n xPar zPar ζPar xSub ySub ζSub θChild ↔
      ζSub = ζPar ∧ P.IsNodeContFeasible n xPar zPar (ζPar (agg.phi n)) xSub ySub ∧
        ∀ (σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n))) (i : CutIdx σ'.1),
          (cuts σ'.1 i).eval xSub (ζPar (agg.phi n)) ζPar ≤ θChild σ' := by
  rw [P.isSDDPSubproblemFeasible_def, P.isNodeContFeasible_def]
  exact ⟨fun ⟨hx, heq, hall, hcut⟩ ↦ by subst heq; exact ⟨rfl, ⟨hx, hall⟩, hcut⟩,
    fun ⟨heq, ⟨hx, hall⟩, hcut⟩ ↦ by subst heq; exact ⟨hx, rfl, hall, hcut⟩⟩

/-- Objective function of the local-copy SDDP subproblem at representative node `n`. -/
noncomputable def sddpSubproblemObj (n : N) (xSub : Fin k → ℝ) (ySub : Fin r → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ) : ℝ :=
  P.nodeContCost n xSub ySub +
    ∑ σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)),
      sddpTransProb M agg (sddpSubproblemKey M agg n) σ'.1 * θChild σ'

@[simp, grind =]
theorem sddpSubproblemObj_apply (n : N) (xSub : Fin k → ℝ) (ySub : Fin r → ℝ)
    (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ) :
    P.sddpSubproblemObj M agg n xSub ySub θChild =
      P.nodeContCost n xSub ySub +
        ∑ σ' : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)),
          sddpTransProb M agg (sddpSubproblemKey M agg n) σ'.1 * θChild σ' := by rfl

/-- Extended-real optimal value of the local-copy SDDP subproblem at representative node `n`. -/
noncomputable def sddpSubproblemVal {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (n : N)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ) : EReal :=
  sInf (Real.toEReal '' { val : ℝ |
    ∃ (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
      (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ),
      P.IsSDDPSubproblemFeasible M agg cuts n xPar zPar ζPar xSub ySub ζSub θChild ∧
      val = P.sddpSubproblemObj M agg n xSub ySub θChild })

theorem sddpSubproblemVal_def {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (n : N)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ) :
    P.sddpSubproblemVal M agg cuts n xPar zPar ζPar =
      sInf (Real.toEReal '' { val : ℝ |
        ∃ (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
          (θChild : ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg n)) → ℝ),
          P.IsSDDPSubproblemFeasible M agg cuts n xPar zPar ζPar xSub ySub ζSub θChild ∧
          val = P.sddpSubproblemObj M agg n xSub ySub θChild }) := by rfl

private theorem sddpSubproblem_set_congr {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) {σ₁ σ₂ : SDDPSubproblemKey M agg} (hσ : σ₁ = σ₂)
    {c₁ c₂ : (Fin k → ℝ) → (Fin r → ℝ) → ℝ} (hc : c₁ = c₂)
    {F₁ F₂ : (Fin k → ℝ) → (Fin r → ℝ) → Prop} (hF : F₁ = F₂)
    {z₁ z₂ : Fin ℓ → ℝ} (hz : z₁ = z₂) (ζPar : agg.VarIdx → Fin ℓ → ℝ) :
    { val : ℝ | ∃ (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
        (θChild : ↥(sddpChildSubproblems M agg σ₁) → ℝ),
        (ζSub = ζPar ∧ F₁ xSub ySub ∧ ∀ σ' i, (cuts σ'.1 i).eval xSub z₁ ζPar ≤ θChild σ') ∧
        val = c₁ xSub ySub + ∑ σ', sddpTransProb M agg σ₁ σ'.1 * θChild σ' } =
    { val : ℝ | ∃ (xSub : Fin k → ℝ) (ySub : Fin r → ℝ) (ζSub : agg.VarIdx → Fin ℓ → ℝ)
        (θChild : ↥(sddpChildSubproblems M agg σ₂) → ℝ),
        (ζSub = ζPar ∧ F₂ xSub ySub ∧ ∀ σ' i, (cuts σ'.1 i).eval xSub z₂ ζPar ≤ θChild σ') ∧
        val = c₂ xSub ySub + ∑ σ', sddpTransProb M agg σ₂ σ'.1 * θChild σ' } := by
  subst hσ hc hF hz; rfl

/-- Node-invariance of `sddpSubproblemVal` across non-root nodes sharing $\sigma(n_1) =
\sigma(n_2)$. -/
theorem sddpSubproblemVal_eq_of_sddpSubproblemKey_eq {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) (hM : IsMarkovStageData M P)
    {n₁ n₂ : N} (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hkey : sddpSubproblemKey M agg n₁ = sddpSubproblemKey M agg n₂)
    (xPar : Fin k → ℝ) (zPar : Fin ℓ → ℝ) (ζPar : agg.VarIdx → Fin ℓ → ℝ) :
    P.sddpSubproblemVal M agg cuts n₁ xPar zPar ζPar =
      P.sddpSubproblemVal M agg cuts n₂ xPar zPar ζPar := by
  obtain ⟨hst, hmc, hphi⟩ := sddpSubproblemKey_eq_iff.mp hkey
  rw [P.sddpSubproblemVal_def, P.sddpSubproblemVal_def]
  simp only [P.isSDDPSubproblemFeasible_iff_nodeContFeasible, P.sddpSubproblemObj_apply]
  congr 2
  exact sddpSubproblem_set_congr M agg cuts hkey
    (funext₂ fun xN yN ↦ (hM.cont_congr hn₁ hn₂ hst hmc xPar zPar (ζPar (agg.phi n₁)) xN yN).1)
    (funext₂ fun xN yN ↦ propext <| by
      simpa only [hphi] using (hM.cont_congr hn₁ hn₂ hst hmc xPar zPar (ζPar (agg.phi n₁)) xN yN).2)
    (congrArg ζPar hphi) ζPar

/-- Forward-pass local-copy propagation: along any sample path initialized at `ζHat 0 = zAReal`,
`\eqref{eq:sub_zcopy}` forces $\hat{\zeta}_t = z^A$ and node feasibility at every stage $t \ge 2$.
-/
theorem sddp_forward_local_copy_eq {CutIdx : SDDPSubproblemKey M agg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut agg k ℓ) {L : ℕ} (hL : 0 < L)
    (path : Fin L → N) (zAReal : agg.VarIdx → Fin ℓ → ℝ)
    (xHat : Fin L → Fin k → ℝ) (yHat : Fin L → Fin r → ℝ)
    (ζHat : Fin L → agg.VarIdx → Fin ℓ → ℝ)
    (θHat : ∀ t : Fin L, ↥(sddpChildSubproblems M agg (sddpSubproblemKey M agg (path t))) → ℝ)
    (hInit : ζHat ⟨0, hL⟩ = zAReal)
    (hStep : ∀ (t : ℕ) (ht : t + 1 < L),
      P.IsSDDPSubproblemFeasible M agg cuts (path ⟨t + 1, ht⟩)
        (xHat ⟨t, Nat.lt_of_succ_lt ht⟩)
        (ζHat ⟨t, Nat.lt_of_succ_lt ht⟩ (agg.phi (path ⟨t, Nat.lt_of_succ_lt ht⟩)))
        (ζHat ⟨t, Nat.lt_of_succ_lt ht⟩)
        (xHat ⟨t + 1, ht⟩) (yHat ⟨t + 1, ht⟩) (ζHat ⟨t + 1, ht⟩) (θHat ⟨t + 1, ht⟩)) :
    (∀ t : Fin L, ζHat t = zAReal) ∧
      ∀ (t : ℕ) (ht : t + 1 < L),
        P.IsNodeContFeasible (path ⟨t + 1, ht⟩) (xHat ⟨t, Nat.lt_of_succ_lt ht⟩)
          (zAReal (agg.phi (path ⟨t, Nat.lt_of_succ_lt ht⟩)))
          (zAReal (agg.phi (path ⟨t + 1, ht⟩))) (xHat ⟨t + 1, ht⟩) (yHat ⟨t + 1, ht⟩) := by
  have hζ : ∀ (t : ℕ) (ht : t < L), ζHat ⟨t, ht⟩ = zAReal := by
    intro t; induction t with
    | zero => intro _; exact hInit
    | succ t ih =>
      intro ht
      exact ((P.isSDDPSubproblemFeasible_iff_nodeContFeasible M agg).mp (hStep t ht)).1.trans
        (ih (Nat.lt_of_succ_lt ht))
  refine ⟨fun ⟨t, ht⟩ ↦ hζ t ht, fun t ht ↦ ?_⟩
  simpa only [hζ t (Nat.lt_of_succ_lt ht)] using
    ((P.isSDDPSubproblemFeasible_iff_nodeContFeasible M agg).mp (hStep t ht)).2.1

end LocalCopySubproblem

end MSILP

/-- Concrete Example 3 / Figure 3 theorem on `example1MarkovTree` under `MA`: along
`root → trajLD → trajLDD → trajLDDD`, local copies satisfy $z^A = \hat{\zeta}_{\mathrm{LD}} =
\hat{\zeta}_{\mathrm{LDD}} = \hat{\zeta}_{\mathrm{LDDD}}$, while in the backward pass
$\sigma(\mathrm{LDD})$ is a child of both $\sigma(\mathrm{LD})$ and $\sigma(\mathrm{LL})$, and
$\sigma(\mathrm{LDDD})$ is a child of both $\sigma(\mathrm{LDD})$ and $\sigma(\mathrm{LDL})$. -/
theorem example3_ma_forward_backward {k r ℓ : ℕ}
    (P : MSILP Example1Node example1MarkovTree.tree k r ℓ)
    {CutIdx : SDDPSubproblemKey example1MarkovTree example1MarkovTree.maAgg → Type*}
    (cuts : ∀ σ', CutIdx σ' → SDDPCut example1MarkovTree.maAgg k ℓ)
    (zAReal : example1MarkovTree.maAgg.VarIdx → Fin ℓ → ℝ)
    (xR xLD xLDD xLDDD : Fin k → ℝ) (yLD yLDD yLDDD : Fin r → ℝ)
    (ζLD ζLDD ζLDDD : example1MarkovTree.maAgg.VarIdx → Fin ℓ → ℝ)
    (θLD : ↥(sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
      (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLD)) → ℝ)
    (θLDD : ↥(sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
      (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDD)) → ℝ)
    (θLDDD : ↥(sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
      (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDDD)) → ℝ)
    (hLD : P.IsSDDPSubproblemFeasible example1MarkovTree example1MarkovTree.maAgg cuts trajLD
      xR (zAReal (example1MarkovTree.maAgg.phi example1MarkovTree.tree.root)) zAReal
      xLD yLD ζLD θLD)
    (hLDD : P.IsSDDPSubproblemFeasible example1MarkovTree example1MarkovTree.maAgg cuts trajLDD
      xLD (ζLD (example1MarkovTree.maAgg.phi trajLD)) ζLD xLDD yLDD ζLDD θLDD)
    (hLDDD : P.IsSDDPSubproblemFeasible example1MarkovTree example1MarkovTree.maAgg cuts trajLDDD
      xLDD (ζLDD (example1MarkovTree.maAgg.phi trajLDD)) ζLDD xLDDD yLDDD ζLDDD θLDDD) :
    (trajLD ∈ example1MarkovTree.tree.children example1MarkovTree.tree.root ∧
      trajLDD ∈ example1MarkovTree.tree.children trajLD ∧
      trajLDDD ∈ example1MarkovTree.tree.children trajLDD) ∧
    (ζLD = zAReal ∧ ζLDD = zAReal ∧ ζLDDD = zAReal) ∧
    (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDD ∈
      sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
        (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLD) ∧
      sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDD ∈
      sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
        (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLL)) ∧
    (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDDD ∈
      sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
        (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDD) ∧
      sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDDD ∈
      sddpChildSubproblems example1MarkovTree example1MarkovTree.maAgg
        (sddpSubproblemKey example1MarkovTree example1MarkovTree.maAgg trajLDL)) := by
  let M := example1MarkovTree
  have hc_LD := M.tree.mem_children.mpr ⟨example1_ne_root (by decide), example1_parent_trajLD⟩
  have hc_LDD := M.tree.mem_children.mpr ⟨example1_ne_root (by decide), example1_parent_trajLDD⟩
  have hc_LLD := M.tree.mem_children.mpr ⟨example1_ne_root (by decide), example1_parent_trajLLD⟩
  have hc_LDDD := M.tree.mem_children.mpr ⟨example1_ne_root (by decide), example1_parent_trajLDDD⟩
  let trajLDLD : Example1Node :=
    mkExample1Node ⟨3, by decide⟩ (fun i ↦ if i.val = 1 then .light else .dark)
  have hc_LDLD : trajLDLD ∈ M.tree.children trajLDL := M.tree.mem_children.mpr
    ⟨example1_ne_root (by decide),
      Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j ↦ by fin_cases j <;> rfl)))⟩
  have h1 : ζLD = zAReal := (P.isSDDPSubproblemFeasible_def M M.maAgg _ _ _ _ _ _ _ _ _).mp hLD
    |>.2.1
  have h2 : ζLDD = zAReal := ((P.isSDDPSubproblemFeasible_def M M.maAgg _ _ _ _ _ _ _ _ _).mp
    hLDD |>.2.1).trans h1
  have h3 : ζLDDD = zAReal := ((P.isSDDPSubproblemFeasible_def M M.maAgg _ _ _ _ _ _ _ _ _).mp
    hLDDD |>.2.1).trans h2
  refine ⟨⟨hc_LD, hc_LDD, hc_LDDD⟩, ⟨h1, h2, h3⟩,
    ⟨mem_sddpChildSubproblems_iff.mpr
        ⟨trajLD, mem_sddpSubproblemNodes_iff.mpr rfl, trajLDD, hc_LDD, rfl⟩,
      mem_sddpChildSubproblems_iff.mpr ⟨trajLL, mem_sddpSubproblemNodes_iff.mpr rfl, trajLLD,
        hc_LLD, sddpSubproblemKey_eq_iff.mpr ⟨rfl, rfl, example1_trajLLD_trajLDD_ma_eq_mm_ne.2.1⟩⟩⟩,
    ⟨mem_sddpChildSubproblems_iff.mpr
        ⟨trajLDD, mem_sddpSubproblemNodes_iff.mpr rfl, trajLDDD, hc_LDDD, rfl⟩,
      mem_sddpChildSubproblems_iff.mpr ⟨trajLDL, mem_sddpSubproblemNodes_iff.mpr rfl, trajLDLD,
        hc_LDLD, sddpSubproblemKey_eq_iff.mpr
          ⟨rfl, rfl, (M.maAgg_phi_eq_iff (t := ⟨3, by decide⟩) rfl rfl).mpr rfl⟩⟩⟩⟩

/-- Printed SDDP Benders cut formula (`sec-methodology.tex` lines 142–144) retaining only
$\alpha = F^\top \pi_X + A^\top \pi_{\mathrm{all}}$ and $\beta_{\mathrm{par}} = B^\top
\pi_{\mathrm{all}}$ with $\beta_{\mathrm{full}} = 0$. -/
def printedSDDPCut {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
    (P : MSILP N T k r ℓ) (agg : StageAggregation T) (n' : N)
    (πX : Fin (P.mX n') → ℝ) (πAll : Fin (P.mAll n') → ℝ)
    (xHat : Fin k → ℝ) (zParHat : Fin ℓ → ℝ) (qHat : ℝ) : SDDPCut agg k ℓ :=
  let α := (P.F n')ᵀ *ᵥ πX + (P.A n')ᵀ *ᵥ πAll
  let β := (P.B n')ᵀ *ᵥ πAll
  { α := α, βPar := β, βFull := 0, γ := qHat - (α ⬝ᵥ xHat + β ⬝ᵥ zParHat) }

/-- Counterexample to `printedSDDPCut` (`sec-methodology.tex` lines 142–144): on
`twoStageMarkovTree` with $B_1 = 0$ and $D_1 \neq 0$, an optimal dual solution at binary
$\hat{z}^A = 0$ produces a cut strictly overestimating `aggParentCostToGo` at binary $z^A = 1$,
failing both `IsSDDPSubproblemCut` and `Optimization.IsBendersCut`. -/
theorem exists_printedSDDPCut_invalid :
    ∃ (M : MarkovScenarioTree (Fin 3) 1) (P : MSILP (Fin 3) M.tree 1 1 1)
      (zAHat zA₁ : M.maAgg.VarIdx → Fin 1 → ℤ)
      (πX : Fin (P.mX 1) → ℝ) (πAll : Fin (P.mAll 1) → ℝ),
      IsMarkovStageData M P ∧ P.B 1 = 0 ∧ P.D 1 ≠ 0 ∧
      P.IsAggFirstStageFeasible M.maAgg 0 0 zAHat ∧
      P.IsAggFirstStageFeasible M.maAgg 0 0 zA₁ ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal (P.E 1)
        (P.b 1 - P.D 1 *ᵥ intVecToReal (zAHat (M.maAgg.phi 1))) (P.h 1) πAll ∧
      P.aggParentCostToGo M.maAgg 1 0
        (intVecToReal (zAHat (M.maAgg.phi M.tree.root)))
        (fun idx ↦ intVecToReal (zAHat idx)) = ((1 : ℝ) : EReal) ∧
      P.aggParentCostToGo M.maAgg 1 0
        (intVecToReal (zA₁ (M.maAgg.phi M.tree.root)))
        (fun idx ↦ intVecToReal (zA₁ idx)) <
        ((printedSDDPCut P M.maAgg 1 πX πAll 0
            (intVecToReal (zAHat (M.maAgg.phi M.tree.root))) 1).eval 0
          (intVecToReal (zA₁ (M.maAgg.phi M.tree.root)))
          (fun idx ↦ intVecToReal (zA₁ idx)) : EReal) ∧
      ¬ P.IsSDDPSubproblemCut M M.maAgg (sddpSubproblemKey M M.maAgg 1)
          (printedSDDPCut P M.maAgg 1 πX πAll 0
            (intVecToReal (zAHat (M.maAgg.phi M.tree.root))) 1) ∧
      ¬ Optimization.IsBendersCut Set.univ
          (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (M.maAgg.VarIdx → Fin 1 → ℝ) ↦
            (P.aggParentCostToGo M.maAgg 1 p.1 p.2.1 p.2.2).toReal)
          (fun p ↦ (printedSDDPCut P M.maAgg 1 πX πAll 0
              (intVecToReal (zAHat (M.maAgg.phi M.tree.root))) 1).eval p.1 p.2.1 p.2.2) := by
  let M := twoStageMarkovTree
  let P : MSILP (Fin 3) M.tree 1 1 1 :=
    { mZ := fun _ ↦ 2, mX := fun _ ↦ 0, mAll := fun _ ↦ 1
      c := fun _ _ ↦ 0, d := fun _ _ ↦ 0, h := fun n _ ↦ if n = 0 then 0 else 1
      H := fun _ ↦ Matrix.of fun i _ ↦ if i.val = 0 then 1 else -1
      G := fun _ ↦ 0, g := fun _ i ↦ if i.val = 0 then 0 else -1
      J := fun _ ↦ 0, F := fun _ ↦ 0, f := fun _ ↦ Fin.elim0
      C := fun _ ↦ 0, A := fun _ ↦ 0, D := fun n ↦ if n = 0 then 0 else 1, B := fun _ ↦ 0
      E := fun _ ↦ 1, b := fun n _ ↦ if n = 0 then 0 else 1 }
  let zAHat : M.maAgg.VarIdx → Fin 1 → ℤ := 0
  let zA₁ : M.maAgg.VarIdx → Fin 1 → ℤ := fun _ _ ↦ 1
  let πX : Fin (P.mX 1) → ℝ := Fin.elim0
  let πAll : Fin (P.mAll 1) → ℝ := fun _ ↦ 1
  have hM : IsMarkovStageData M P := fun n₁ n₂ hn₁ hn₂ _ _ ↦ by
    have h1 : n₁ ≠ 0 := hn₁; have h2 : n₂ ≠ 0 := hn₂
    exact ⟨rfl, rfl, rfl, by simp [P, h1, h2], .rfl, .rfl, .rfl, .rfl, .rfl,
      heq_of_eq (by simp [P, h1, h2]), .rfl, .rfl, heq_of_eq (by simp [P, h1, h2])⟩
  have hDne : P.D 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h; norm_num [P] at h0
  have hbox : ∀ z : M.maAgg.VarIdx → Fin 1 → ℤ, (∀ idx, 0 ≤ z idx 0 ∧ z idx 0 ≤ 1) →
      P.IsAggFirstStageFeasible M.maAgg 0 0 z := fun z hz ↦ by
    rw [P.isAggFirstStageFeasible_def, P.isRootFeasible_def, P.isRootFeasibleReal_def]
    have hb : ∀ idx : M.maAgg.VarIdx, ∀ i : Fin 2,
        (if i.val = 0 then (0 : ℝ) else -1) ≤
          ((Matrix.of fun i (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else -1) *ᵥ
            intVecToReal (z idx)) i := fun idx i ↦ by
      have h0 : (0 : ℝ) ≤ (z idx 0 : ℝ) := by exact_mod_cast (hz idx).1
      have h1 : (z idx 0 : ℝ) ≤ (1 : ℝ) := by exact_mod_cast (hz idx).2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
        intVecToReal_apply] <;> linarith
    refine ⟨⟨hb _, fun i ↦ i.elim0, fun i ↦ by fin_cases i; simp [P, M]⟩, fun n _ ↦ ?_⟩
    rw [P.isNodeZFeasibleReal_def]; intro i; simpa [P] using hb (M.maAgg.phi n) i
  have hchild1 : M.tree.children 1 = ∅ := M.tree.children_eq_empty_of_terminal (by decide)
  have hQ1 : ∀ (xPar : Fin 1 → ℝ) (zPar : Fin 1 → ℝ) (ζ : M.maAgg.VarIdx → Fin 1 → ℝ),
      P.aggParentCostToGo M.maAgg 1 xPar zPar ζ =
        ((1 - ζ (M.maAgg.phi 1) 0 : ℝ) : EReal) := fun xPar zPar ζ ↦ by
    rw [P.aggParentCostToGo_def, hchild1]; simp only [upperSum_empty, upperAdd_zero_right]
    refine le_antisymm (sInf_le ⟨0, fun _ ↦ 1 - ζ (M.maAgg.phi 1) 0, ?_, ?_⟩) (le_sInf ?_)
    · rw [P.isNodeContFeasible_def]; exact ⟨fun i ↦ i.elim0, fun i ↦ by fin_cases i; simp [P]⟩
    · simp [P, MSILP.nodeContCost_def, dotProduct]
    · rintro _ ⟨xN, yN, hfeas, rfl⟩
      rw [P.isNodeContFeasible_def] at hfeas; have hy := hfeas.2 (0 : Fin 1)
      simp only [P, MSILP.nodeContCost_def, Matrix.zero_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.zero_apply, zero_add, dotProduct, Fin.sum_univ_one, one_mul, zero_mul, ↓reduceIte,
        one_ne_zero] at hy ⊢
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hdOpt : LinearProgramming.IsUnrestrictedIneqDualOptimal (P.E 1)
      (P.b 1 - P.D 1 *ᵥ intVecToReal (zAHat (M.maAgg.phi 1))) (P.h 1) πAll := by
    have hDual : LinearProgramming.IsUnrestrictedIneqDualFeasible (P.E 1) (P.h 1) πAll :=
      LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mpr
        ⟨by ext j; simp [P, πAll], fun _ ↦ by norm_num [πAll]⟩
    have hPrim : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (P.E 1)
        (P.b 1 - P.D 1 *ᵥ intVecToReal (zAHat (M.maAgg.phi 1))) (fun _ ↦ 1) := by
      rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]; intro i
      fin_cases i; simp [P, zAHat, intVecToReal_apply]
    have hEq : (P.b 1 - P.D 1 *ᵥ intVecToReal (zAHat (M.maAgg.phi 1))) ⬝ᵥ πAll =
        P.h 1 ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
      simp [P, πAll, zAHat, intVecToReal_apply, dotProduct]
    rw [LinearProgramming.isUnrestrictedIneqDualOptimal_iff]
    exact ⟨hDual, fun y' hy' ↦ hEq ▸ (LinearProgramming.unrestrictedIneq_weak_duality hPrim hy')⟩
  have hQ_hat : P.aggParentCostToGo M.maAgg 1 0 (intVecToReal (zAHat (M.maAgg.phi M.tree.root)))
      (fun idx ↦ intVecToReal (zAHat idx)) = ((1 : ℝ) : EReal) := by
    rw [hQ1]; simp [zAHat, intVecToReal_apply]
  have hQ_one : P.aggParentCostToGo M.maAgg 1 0 (intVecToReal (zA₁ (M.maAgg.phi M.tree.root)))
      (fun idx ↦ intVecToReal (zA₁ idx)) = ((0 : ℝ) : EReal) := by
    rw [hQ1]; simp [zA₁, intVecToReal_apply]
  have hCutEval : ∀ (xPar : Fin 1 → ℝ) (zPar : Fin 1 → ℝ) (ζ : M.maAgg.VarIdx → Fin 1 → ℝ),
      (printedSDDPCut P M.maAgg 1 πX πAll 0
        (intVecToReal (zAHat (M.maAgg.phi M.tree.root))) 1).eval xPar zPar ζ = 1 :=
    fun _ _ _ ↦ by simp [printedSDDPCut, SDDPCut.eval_apply, P]
  have hlt : P.aggParentCostToGo M.maAgg 1 0 (intVecToReal (zA₁ (M.maAgg.phi M.tree.root)))
      (fun idx ↦ intVecToReal (zA₁ idx)) <
      ((printedSDDPCut P M.maAgg 1 πX πAll 0
          (intVecToReal (zAHat (M.maAgg.phi M.tree.root))) 1).eval 0
        (intVecToReal (zA₁ (M.maAgg.phi M.tree.root)))
        (fun idx ↦ intVecToReal (zA₁ idx)) : EReal) := by
    rw [hQ_one, hCutEval]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  refine ⟨M, P, zAHat, zA₁, πX, πAll, hM, rfl, hDne, hbox zAHat (fun _ ↦ ⟨le_rfl, zero_le_one⟩),
    hbox zA₁ (fun _ ↦ ⟨zero_le_one, le_rfl⟩), hdOpt, hQ_hat, hlt,
    fun hValid ↦ not_le_of_gt hlt (hValid 1 (mem_sddpSubproblemNodes_iff.mpr rfl) _ _ _),
    fun hBenders ↦ ?_⟩
  have hle := (Optimization.isBendersCut_iff.mp hBenders)
    (0, intVecToReal (zA₁ (M.maAgg.phi M.tree.root)), fun idx ↦ intVecToReal (zA₁ idx))
    (Set.mem_univ _)
  dsimp only at hle; rw [hCutEval, hQ_one, EReal.toReal_coe] at hle; linarith

end Papers.arxiv_2207_14779
