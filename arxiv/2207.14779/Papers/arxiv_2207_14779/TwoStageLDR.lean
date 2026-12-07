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

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2207_14779.MarkovAggregation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Stage Linear Decision Rule Approximation (`P^L`, `Section 3.2`)

This module formalizes Section 3.2 (including Table 2) of Castro, Bodur, and Song
(`arXiv:2207.14779v2`) under standard Lean axioms: stage random realizations (`StageRandomData`,
`lHist`, `HistIdx`, `xiHistory`), Table 2 linear decision rules (`LDRRule`, `evalBasisLDR`,
`evalLDRTH`, `evalLDRT`, `evalLDRM`), the two-stage LDR model `(P^L)` (`ldrRootVal`,
`ldrExtensiveVal`, `ldrRootVal_eq_ldrExtensiveVal`, `aggRootVal_le_ldrRootVal`), the Table 2
dominance inequalities (`ldrTH_le_ldrT`, `ldrM_le_ldrT`), the counterexample for
`\eqref{eq:ldr-constr2}` without $+ f_n$ (`exists_printedLDR_infeasible_for_aggMSILP`), and strict
pairwise incomparability between `LDR-M` and `LDR-TH` (`exists_ldrM_lt_ldrTH`,
`exists_ldrTH_lt_ldrM`).

## Main declarations

* `Papers.arxiv_2207_14779.StageRandomData`, `Papers.arxiv_2207_14779.LDRRule`,
  `Papers.arxiv_2207_14779.evalLDRTH`, `Papers.arxiv_2207_14779.evalLDRT`,
  `Papers.arxiv_2207_14779.evalLDRM`.
* `Papers.arxiv_2207_14779.MSILP.ldrRootVal_eq_ldrExtensiveVal`,
  `Papers.arxiv_2207_14779.MSILP.aggRootVal_le_ldrRootVal`,
  `Papers.arxiv_2207_14779.MSILP.ldrTH_le_ldrT`, `Papers.arxiv_2207_14779.MSILP.ldrM_le_ldrT`.
* `Papers.arxiv_2207_14779.exists_printedLDR_infeasible_for_aggMSILP`,
  `Papers.arxiv_2207_14779.exists_ldrM_lt_ldrTH`,
  `Papers.arxiv_2207_14779.exists_ldrTH_lt_ldrM`.

## Source correspondence

* `\label{sec:ldr}`,
  `\label{eq:ldr-constr0}`–`\label{eq:ldr-constr2}` (`sec-methodology.tex`, Section 3.2 of
  `arXiv:2207.14779v2`).

## Formalization Notes

* `\label{eq:ldr-constr2}` (`sec-methodology.tex` line 231, `arXiv:2207.14779v2`) omits $+ f_n$
  from `\eqref{eq:st_onlyx}`, allowing infeasible `(P^A)` solutions and underestimation of
  $Q^A_{\mathsf{r}}$ (`exists_printedLDR_infeasible_for_aggMSILP`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Stage Random Realizations, Basis Functions, and Table 2 LDR Variants -/

/-- Node-indexed realizations $\xi_{t(n), n} \in \mathbb{R}^{l_{t(n)}}$ across scenario tree `T`. -/
@[ext]
structure StageRandomData {N : Type*} [Fintype N] [DecidableEq N]
    (T : ScenarioTree N) (lStage : Fin T.horizon → ℕ) where
  /-- Realization vector $\xi_{t(n), n} \in \mathbb{R}^{l_{t(n)}}$ at node `n`. -/
  ξ : ∀ n : N, Fin (lStage (T.stage n)) → ℝ

/-- Cumulative trajectory dimension $l^t = \sum_{i=1}^t l_i$ up to $0$-based stage `t`. -/
def lHist {horizon : ℕ} (lStage : Fin horizon → ℕ) (t : Fin horizon) : ℕ :=
  ∑ τ : Fin horizon, if τ.val ≤ t.val then lStage τ else 0

theorem lHist_def {horizon : ℕ} (lStage : Fin horizon → ℕ) (t : Fin horizon) :
    lHist lStage t = ∑ τ : Fin horizon, if τ.val ≤ t.val then lStage τ else 0 := rfl

/-- Coordinate index type $\bigsqcup_{\tau \le t} [l_\tau]$ of $\xi^t_n$ up to stage `t`. -/
abbrev HistIdx {horizon : ℕ} (lStage : Fin horizon → ℕ) (t : Fin horizon) : Type :=
  Σ τ : {τ : Fin horizon // τ.val ≤ t.val}, Fin (lStage τ.1)

/-- Cardinality of `HistIdx lStage t` equals $l^t = \sum_{i=1}^t l_i$. -/
theorem card_histIdx {horizon : ℕ} (lStage : Fin horizon → ℕ) (t : Fin horizon) :
    Fintype.card (HistIdx lStage t) = lHist lStage t := by
  simp only [HistIdx, lHist, Fintype.card_sigma, Fintype.card_fin, ← Finset.sum_filter]
  exact (Finset.sum_subtype _
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) lStage).symm

namespace StageRandomData

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
  {lStage : Fin T.horizon → ℕ} (data : StageRandomData T lStage)

/-- Realization history vector $\xi^{t(n)}_n$ at node `n` (`sec-methodology.tex`, Section 3.2). -/
def xiHistory (n : N) : HistIdx lStage (T.stage n) → ℝ := fun idx ↦
  data.ξ (T.ancAt n idx.1.1.val)
    ⟨idx.2.val, by rw [Fin.ext (T.stage_ancAt idx.1.2)]; exact idx.2.isLt⟩

theorem xiHistory_def (n : N) (idx : HistIdx lStage (T.stage n)) :
    data.xiHistory n idx = data.ξ (T.ancAt n idx.1.1.val)
      ⟨idx.2.val, by rw [Fin.ext (T.stage_ancAt idx.1.2)]; exact idx.2.isLt⟩ := rfl

@[simp, grind =]
theorem xiHistory_apply (n : N) (τ : Fin T.horizon) (hτ : τ.val ≤ (T.stage n).val)
    (j : Fin (lStage τ)) :
    data.xiHistory n ⟨⟨τ, hτ⟩, j⟩ =
      data.ξ (T.ancAt n τ.val) ⟨j.val, by rw [Fin.ext (T.stage_ancAt hτ)]; exact j.isLt⟩ := rfl

private theorem xi_congr {m₁ m₂ : N} (hm : m₁ = m₂) {c : ℕ}
    (h₁ : c < lStage (T.stage m₁)) (h₂ : c < lStage (T.stage m₂)) :
    data.ξ m₁ ⟨c, h₁⟩ = data.ξ m₂ ⟨c, h₂⟩ := by subst hm; rfl

theorem xiHistory_curr (n : N) (j : Fin (lStage (T.stage n))) :
    data.xiHistory n ⟨⟨T.stage n, le_rfl⟩, j⟩ = data.ξ n j :=
  xi_congr data (T.ancAt_stage_eq_self n) _ _

theorem xiHistory_parent {n : N} (hn : n ≠ T.root) (τ : Fin T.horizon)
    (hτ : τ.val ≤ (T.stage (T.parent n)).val) (j : Fin (lStage τ)) :
    data.xiHistory n ⟨⟨τ, hτ.trans (by have := T.stage_parent n hn; omega)⟩, j⟩ =
      data.xiHistory (T.parent n) ⟨⟨τ, hτ⟩, j⟩ :=
  xi_congr data (T.ancAt_parent hn hτ).symm _ _

end StageRandomData

/-- Linear decision rule (LDR) parameterizing state trajectories $x_n(\mu) \in \mathbb{R}^k$
linearly in `μ : Param` (`sec-methodology.tex`, Section 3.2). -/
@[ext]
structure LDRRule (N : Type*) (k : ℕ) (Param : Type*) [AddCommGroup Param] [Module ℝ Param] where
  /-- Linear map sending LDR parameters `μ` to node state trajectories `n ↦ x_n(μ)`. -/
  evalX : Param →ₗ[ℝ] (N → Fin k → ℝ)

section LDRVariants

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Stage-indexed matrix parameter space for basis LDR $x_n = \mu_{t(n)}^\top \Psi_{t(n)}(\xi)$. -/
abbrev BasisLDRParam (T : ScenarioTree N) (bDim : Fin T.horizon → Type*) (k : ℕ) : Type _ :=
  ∀ t : Fin T.horizon, Matrix (bDim t) (Fin k) ℝ

/-- Evaluates a basis-function LDR $x_n = \mu_{t(n)}^\top \Psi_{t(n)}(\xi^{t(n)}_n)$. -/
def evalBasisLDR {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ}
    {bDim : Fin T.horizon → Type*} [∀ t, Fintype (bDim t)] {k : ℕ}
    (data : StageRandomData T lStage)
    (Ψ : ∀ t : Fin T.horizon, (HistIdx lStage t → ℝ) → (bDim t → ℝ))
    (μ : BasisLDRParam T bDim k) (n : N) : Fin k → ℝ :=
  (μ (T.stage n))ᵀ *ᵥ Ψ (T.stage n) (data.xiHistory n)

@[simp, grind =]
theorem evalBasisLDR_apply {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ}
    {bDim : Fin T.horizon → Type*} [∀ t, Fintype (bDim t)] {k : ℕ}
    (data : StageRandomData T lStage)
    (Ψ : ∀ t : Fin T.horizon, (HistIdx lStage t → ℝ) → (bDim t → ℝ))
    (μ : BasisLDRParam T bDim k) (n : N) :
    evalBasisLDR data Ψ μ n = (μ (T.stage n))ᵀ *ᵥ Ψ (T.stage n) (data.xiHistory n) := rfl

alias evalBasisLDR_def := evalBasisLDR_apply

/-- Bundles `evalBasisLDR data Ψ` as a linear `LDRRule`. -/
def basisLDRRule {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ}
    {bDim : Fin T.horizon → Type*} [∀ t, Fintype (bDim t)] {k : ℕ}
    (data : StageRandomData T lStage)
    (Ψ : ∀ t : Fin T.horizon, (HistIdx lStage t → ℝ) → (bDim t → ℝ)) :
    LDRRule N k (BasisLDRParam T bDim k) where
  evalX :=
    { toFun := evalBasisLDR data Ψ
      map_add' := fun μ₁ μ₂ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_add (μ₁ _) (μ₂ _))).trans
          (Matrix.add_mulVec (μ₁ _)ᵀ (μ₂ _)ᵀ _)
      map_smul' := fun c μ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_smul c (μ _))).trans
          (Matrix.smul_mulVec c (μ _)ᵀ _) }

/-- Stage-history LDR (`LDR-TH`) parameter space $\prod_{t \in [T]} \mathbb{R}^{l^t \times k}$. -/
abbrev LDRTHParam (T : ScenarioTree N) (lStage : Fin T.horizon → ℕ) (k : ℕ) : Type :=
  ∀ t : Fin T.horizon, Matrix (HistIdx lStage t) (Fin k) ℝ

/-- Evaluates `LDR-TH`: $x_n = \mu_{t(n)}^\top \xi^{t(n)}_n$. -/
def evalLDRTH {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTHParam T lStage k) (n : N) : Fin k → ℝ :=
  (μ (T.stage n))ᵀ *ᵥ data.xiHistory n

@[simp, grind =]
theorem evalLDRTH_apply {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTHParam T lStage k) (n : N) :
    evalLDRTH data μ n = (μ (T.stage n))ᵀ *ᵥ data.xiHistory n := rfl
alias evalLDRTH_def := evalLDRTH_apply

/-- Linear `LDRRule` associated with `LDR-TH`. -/
def ldrTHRule {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) : LDRRule N k (LDRTHParam T lStage k) :=
  basisLDRRule data (fun _ ↦ id)

@[simp]
theorem ldrTHRule_evalX {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTHParam T lStage k) :
    (ldrTHRule data).evalX μ = evalLDRTH data μ := rfl

/-- Current-stage LDR (`LDR-T`) parameter space $\prod_{t \in [T]} \mathbb{R}^{l_t \times k}$. -/
abbrev LDRTParam (T : ScenarioTree N) (lStage : Fin T.horizon → ℕ) (k : ℕ) : Type :=
  ∀ t : Fin T.horizon, Matrix (Fin (lStage t)) (Fin k) ℝ

/-- Evaluates `LDR-T`: $x_n = \mu_{t(n)}^\top \xi_{t(n), n}$. -/
def evalLDRT {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTParam T lStage k) (n : N) : Fin k → ℝ :=
  (μ (T.stage n))ᵀ *ᵥ data.ξ n

@[simp, grind =]
theorem evalLDRT_apply {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTParam T lStage k) (n : N) :
    evalLDRT data μ n = (μ (T.stage n))ᵀ *ᵥ data.ξ n := rfl
alias evalLDRT_def := evalLDRT_apply

/-- Linear `LDRRule` associated with `LDR-T`. -/
def ldrTRule {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) : LDRRule N k (LDRTParam T lStage k) where
  evalX :=
    { toFun := evalLDRT data
      map_add' := fun μ₁ μ₂ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_add (μ₁ _) (μ₂ _))).trans
          (Matrix.add_mulVec (μ₁ _)ᵀ (μ₂ _)ᵀ _)
      map_smul' := fun c μ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_smul c (μ _))).trans
          (Matrix.smul_mulVec c (μ _)ᵀ _) }

@[simp]
theorem ldrTRule_evalX {T : ScenarioTree N} {lStage : Fin T.horizon → ℕ} {k : ℕ}
    (data : StageRandomData T lStage) (μ : LDRTParam T lStage k) :
    (ldrTRule data).evalX μ = evalLDRT data μ := rfl

/-- Markov-chain LDR (`LDR-M`) parameter space indexed by `M.maAgg.VarIdx`. -/
abbrev LDRMParam {s : ℕ} (M : MarkovScenarioTree N s)
    (lStage : Fin M.tree.horizon → ℕ) (k : ℕ) : Type :=
  ∀ idx : M.maAgg.VarIdx, Matrix (Fin (lStage idx.1)) (Fin k) ℝ

/-- Evaluates `LDR-M`: $x_n = \mu_{t(n), m(n)}^\top \xi_{t(n), n}$. -/
noncomputable def evalLDRM {s : ℕ} (M : MarkovScenarioTree N s)
    {lStage : Fin M.tree.horizon → ℕ} {k : ℕ}
    (data : StageRandomData M.tree lStage) (μ : LDRMParam M lStage k) (n : N) : Fin k → ℝ :=
  (μ (M.maAgg.phi n))ᵀ *ᵥ data.ξ n

@[simp, grind =]
theorem evalLDRM_apply {s : ℕ} (M : MarkovScenarioTree N s)
    {lStage : Fin M.tree.horizon → ℕ} {k : ℕ}
    (data : StageRandomData M.tree lStage) (μ : LDRMParam M lStage k) (n : N) :
    evalLDRM M data μ n = (μ (M.maAgg.phi n))ᵀ *ᵥ data.ξ n := rfl
alias evalLDRM_def := evalLDRM_apply

/-- Linear `LDRRule` associated with `LDR-M`. -/
noncomputable def ldrMRule {s : ℕ} (M : MarkovScenarioTree N s)
    {lStage : Fin M.tree.horizon → ℕ} {k : ℕ}
    (data : StageRandomData M.tree lStage) : LDRRule N k (LDRMParam M lStage k) where
  evalX :=
    { toFun := evalLDRM M data
      map_add' := fun μ₁ μ₂ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_add (μ₁ _) (μ₂ _))).trans
          (Matrix.add_mulVec (μ₁ _)ᵀ (μ₂ _)ᵀ _)
      map_smul' := fun c μ ↦ funext fun _ ↦
        (congrArg (· *ᵥ _) (Matrix.transpose_smul c (μ _))).trans
          (Matrix.smul_mulVec c (μ _)ᵀ _) }

@[simp]
theorem ldrMRule_evalX {s : ℕ} (M : MarkovScenarioTree N s)
    {lStage : Fin M.tree.horizon → ℕ} {k : ℕ}
    (data : StageRandomData M.tree lStage) (μ : LDRMParam M lStage k) :
    (ldrMRule M data).evalX μ = evalLDRM M data μ := rfl

end LDRVariants

/-! ### 2. Two-Stage LDR Model `(P^L)`, Primal Upper Bounds, and Table 2 Dominance -/

namespace MSILP

section LDRDefs

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
  (P : MSILP N T k r ℓ) (agg : StageAggregation T) {Param : Type*}
  (xOfμ : Param → N → Fin k → ℝ)

/-- Printed first-stage `(P^L)` feasibility omitting $+ f_n$ in `\eqref{eq:ldr-constr2}`. -/
def IsPrintedLDRFirstStageFeasible (yRoot : Fin r → ℝ) (μ : Param)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : Prop :=
  P.IsAggFirstStageFeasible agg (xOfμ μ T.root) yRoot zA ∧
    ∀ n, n ≠ T.root → P.F n *ᵥ xOfμ μ (T.parent n) ≤ P.J n *ᵥ xOfμ μ n

theorem isPrintedLDRFirstStageFeasible_def (yRoot : Fin r → ℝ) (μ : Param)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.IsPrintedLDRFirstStageFeasible agg xOfμ yRoot μ zA ↔
      P.IsAggFirstStageFeasible agg (xOfμ μ T.root) yRoot zA ∧
        ∀ n, n ≠ T.root → P.F n *ᵥ xOfμ μ (T.parent n) ≤ P.J n *ᵥ xOfμ μ n := Iff.rfl

/-- Repaired first-stage `(P^L)` feasibility `\eqref{eq:ldr-constr0}`–`\eqref{eq:ldr-constr2}`
restoring $+ f_n$ in $J_n x_n(\mu) \ge F_n x_{a(n)}(\mu) + f_n$. -/
def IsLDRFirstStageFeasible (yRoot : Fin r → ℝ) (μ : Param)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : Prop :=
  P.IsAggFirstStageFeasible agg (xOfμ μ T.root) yRoot zA ∧
    ∀ n, n ≠ T.root → P.F n *ᵥ xOfμ μ (T.parent n) + P.f n ≤ P.J n *ᵥ xOfμ μ n

theorem isLDRFirstStageFeasible_def (yRoot : Fin r → ℝ) (μ : Param)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.IsLDRFirstStageFeasible agg xOfμ yRoot μ zA ↔
      P.IsAggFirstStageFeasible agg (xOfμ μ T.root) yRoot zA ∧
        ∀ n, n ≠ T.root → P.F n *ᵥ xOfμ μ (T.parent n) + P.f n ≤ P.J n *ᵥ xOfμ μ n := Iff.rfl

/-- Right-hand side of node-`n` second-stage LP $E_n y_n \ge \mathrm{rhs}_n(\mu, z^A)$. -/
def ldrNodeRHS (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) : Fin (P.mAll n) → ℝ :=
  P.A n *ᵥ xOfμ μ (T.parent n) + P.B n *ᵥ zAReal (agg.phi (T.parent n)) + P.b n -
    (P.C n *ᵥ xOfμ μ n + P.D n *ᵥ zAReal (agg.phi n))

theorem ldrNodeRHS_def (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrNodeRHS agg xOfμ n μ zAReal =
      P.A n *ᵥ xOfμ μ (T.parent n) + P.B n *ᵥ zAReal (agg.phi (T.parent n)) + P.b n -
        (P.C n *ᵥ xOfμ μ n + P.D n *ᵥ zAReal (agg.phi n)) := rfl

@[simp, grind =]
theorem ldrNodeRHS_apply (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ)
    (i : Fin (P.mAll n)) :
    P.ldrNodeRHS agg xOfμ n μ zAReal i =
      (P.A n *ᵥ xOfμ μ (T.parent n)) i + (P.B n *ᵥ zAReal (agg.phi (T.parent n))) i + P.b n i -
        ((P.C n *ᵥ xOfμ μ n) i + (P.D n *ᵥ zAReal (agg.phi n)) i) := rfl

/-- Feasibility of $y_n \in \mathbb{R}^r$ in the node-`n` second-stage subproblem of `(P^L)`. -/
def IsLDRNodeSubproblemFeasible (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ)
    (yNode : Fin r → ℝ) : Prop :=
  P.A n *ᵥ xOfμ μ (T.parent n) + P.B n *ᵥ zAReal (agg.phi (T.parent n)) + P.b n ≤
    P.C n *ᵥ xOfμ μ n + P.D n *ᵥ zAReal (agg.phi n) + P.E n *ᵥ yNode

theorem isLDRNodeSubproblemFeasible_def (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ)
    (yNode : Fin r → ℝ) :
    P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode ↔
      P.A n *ᵥ xOfμ μ (T.parent n) + P.B n *ᵥ zAReal (agg.phi (T.parent n)) + P.b n ≤
        P.C n *ᵥ xOfμ μ n + P.D n *ᵥ zAReal (agg.phi n) + P.E n *ᵥ yNode := Iff.rfl

@[simp]
theorem isLDRNodeSubproblemFeasible_iff_isUnrestrictedIneqPrimalFeasible (n : N) (μ : Param)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) (yNode : Fin r → ℝ) :
    P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (P.E n)
        (P.ldrNodeRHS agg xOfμ n μ zAReal) yNode := by
  rw [isLDRNodeSubproblemFeasible_def, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp only [ldrNodeRHS_apply, Pi.add_apply]; constructor <;> intro h <;> linarith

/-- First-stage objective cost of `(P^L)`. -/
def ldrFirstStageCost (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ) : ℝ :=
  (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)) + P.d n ⬝ᵥ xOfμ μ n)) +
    P.h T.root ⬝ᵥ yRoot

theorem ldrFirstStageCost_def (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.ldrFirstStageCost agg xOfμ yRoot μ zA =
      (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)) + P.d n ⬝ᵥ xOfμ μ n)) +
        P.h T.root ⬝ᵥ yRoot := rfl

/-- Extended-real second-stage recourse value $Q^L_n(\mu, z^A) \in [-\infty, +\infty]$ at `n`. -/
noncomputable def ldrNodeVal (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) : EReal :=
  sInf (Real.toEReal '' { val : ℝ | ∃ yNode : Fin r → ℝ,
    P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode ∧ val = P.h n ⬝ᵥ yNode })

theorem ldrNodeVal_def (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrNodeVal agg xOfμ n μ zAReal =
      sInf (Real.toEReal '' { val : ℝ | ∃ yNode : Fin r → ℝ,
        P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode ∧ val = P.h n ⬝ᵥ yNode }) := rfl

/-- Real-valued second-stage recourse value at node `n`. -/
noncomputable def ldrNodeValReal (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) : ℝ :=
  sInf ((P.h n ⬝ᵥ ·) '' { yNode : Fin r → ℝ |
    P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode })

theorem ldrNodeValReal_def (n : N) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrNodeValReal agg xOfμ n μ zAReal =
      sInf ((P.h n ⬝ᵥ ·) '' { yNode : Fin r → ℝ |
        P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode }) := rfl

/-- Optimal root value $Q^L_{\mathsf{r}}$ of the repaired two-stage LDR model `(P^L)`. -/
noncomputable def ldrRootVal : EReal :=
  sInf { v : EReal | ∃ (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ),
    P.IsLDRFirstStageFeasible agg xOfμ yRoot μ zA ∧
    v = upperAdd (P.ldrFirstStageCost agg xOfμ yRoot μ zA : EReal)
      (upperSum (Finset.univ.erase T.root) (fun n ↦
        (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)))) }

theorem ldrRootVal_def : P.ldrRootVal agg xOfμ =
    sInf { v : EReal | ∃ (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ),
      P.IsLDRFirstStageFeasible agg xOfμ yRoot μ zA ∧
      v = upperAdd (P.ldrFirstStageCost agg xOfμ yRoot μ zA : EReal)
        (upperSum (Finset.univ.erase T.root) (fun n ↦
          (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)))) } :=
  rfl

/-- Optimal value of the printed `(P^L)` model omitting $+ f_n$ in `\eqref{eq:ldr-constr2}`. -/
noncomputable def printedLDRRootVal : EReal :=
  sInf { v : EReal | ∃ (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ),
    P.IsPrintedLDRFirstStageFeasible agg xOfμ yRoot μ zA ∧
    v = upperAdd (P.ldrFirstStageCost agg xOfμ yRoot μ zA : EReal)
      (upperSum (Finset.univ.erase T.root) (fun n ↦
        (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)))) }

theorem printedLDRRootVal_def : P.printedLDRRootVal agg xOfμ =
    sInf { v : EReal | ∃ (yRoot : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ),
      P.IsPrintedLDRFirstStageFeasible agg xOfμ yRoot μ zA ∧
      v = upperAdd (P.ldrFirstStageCost agg xOfμ yRoot μ zA : EReal)
        (upperSum (Finset.univ.erase T.root) (fun n ↦
          (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)))) } :=
  rfl

/-- Extensive two-stage feasibility of `(μ, y, zA)` for `(P^L)`. -/
def IsLDRExtensiveFeasible (μ : Param) (y : N → Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) : Prop :=
  P.IsLDRFirstStageFeasible agg xOfμ (y T.root) μ zA ∧
    ∀ n, n ≠ T.root →
      P.IsLDRNodeSubproblemFeasible agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)) (y n)

theorem isLDRExtensiveFeasible_def (μ : Param) (y : N → Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.IsLDRExtensiveFeasible agg xOfμ μ y zA ↔
      P.IsLDRFirstStageFeasible agg xOfμ (y T.root) μ zA ∧
        ∀ n, n ≠ T.root →
          P.IsLDRNodeSubproblemFeasible agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)) (y n) :=
  Iff.rfl

/-- Extensive-form optimal value of `(P^L)`. -/
noncomputable def ldrExtensiveVal : EReal :=
  sInf { v : EReal | ∃ (μ : Param) (y : N → Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
    P.IsLDRExtensiveFeasible agg xOfμ μ y zA ∧ v = (P.aggExtensiveObj agg ⟨xOfμ μ, y, zA⟩ : EReal) }

theorem ldrExtensiveVal_def : P.ldrExtensiveVal agg xOfμ =
    sInf { v : EReal | ∃ (μ : Param) (y : N → Fin r → ℝ) (zA : agg.VarIdx → Fin ℓ → ℤ),
      P.IsLDRExtensiveFeasible agg xOfμ μ y zA ∧
      v = (P.aggExtensiveObj agg ⟨xOfμ μ, y, zA⟩ : EReal) } := rfl

@[simp]
theorem isLDRExtensiveFeasible_iff_isAggExtensiveFeasible (μ : Param) (y : N → Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.IsLDRExtensiveFeasible agg xOfμ μ y zA ↔ P.IsAggExtensiveFeasible agg ⟨xOfμ μ, y, zA⟩ := by
  rw [isLDRExtensiveFeasible_def, isLDRFirstStageFeasible_def, P.isAggExtensiveFeasible_def]
  simp only [isLDRNodeSubproblemFeasible_def, P.isNodeContFeasible_def]
  exact ⟨fun ⟨⟨hfs, hx⟩, hy⟩ ↦ ⟨hfs, fun n hn ↦ ⟨hx n hn, hy n hn⟩⟩,
    fun ⟨hfs, hxy⟩ ↦ ⟨⟨hfs, fun n hn ↦ (hxy n hn).1⟩, fun n hn ↦ (hxy n hn).2⟩⟩

private theorem ldrFirstStageCost_add_nonRoot_eq_aggExtensiveObj (μ : Param) (y : N → Fin r → ℝ)
    (zA : agg.VarIdx → Fin ℓ → ℤ) :
    P.ldrFirstStageCost agg xOfμ (y T.root) μ zA +
        ∑ n ∈ Finset.univ.erase T.root, T.prob n * (P.h n ⬝ᵥ y n) =
      P.aggExtensiveObj agg ⟨xOfμ μ, y, zA⟩ := by
  rw [ldrFirstStageCost_def, P.aggExtensiveObj_def]
  simp only [P.nodeStageCost_def, P.nodeContCost_def]
  have hsplit : ∑ n : N, T.prob n * (P.h n ⬝ᵥ y n) =
      P.h T.root ⬝ᵥ y T.root + ∑ n ∈ Finset.univ.erase T.root, T.prob n * (P.h n ⬝ᵥ y n) := by
    rw [← Finset.add_sum_erase Finset.univ (fun n ↦ T.prob n * (P.h n ⬝ᵥ y n))
      (Finset.mem_univ T.root), T.prob_root, one_mul]
  have hlin : ∑ n : N, T.prob n *
        (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)) + (P.d n ⬝ᵥ xOfμ μ n + P.h n ⬝ᵥ y n)) =
      (∑ n : N, T.prob n * (P.c n ⬝ᵥ intVecToReal (zA (agg.phi n)) + P.d n ⬝ᵥ xOfμ μ n)) +
        ∑ n : N, T.prob n * (P.h n ⬝ᵥ y n) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Two-stage recourse equivalence: $Q^L_{\mathsf{r}}$ equals `ldrExtensiveVal`.
-/
theorem ldrRootVal_eq_ldrExtensiveVal : P.ldrRootVal agg xOfμ = P.ldrExtensiveVal agg xOfμ := by
  classical
  let F (p : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) : Set EReal :=
    { w : EReal | ∃ ySub : N → Fin r → ℝ,
      (∀ n, n ≠ T.root → P.IsLDRNodeSubproblemFeasible agg xOfμ n p.2.1
        (fun idx ↦ intVecToReal (p.2.2 idx)) (ySub n)) ∧
      w = ((P.ldrFirstStageCost agg xOfμ p.1 p.2.1 p.2.2 +
        ∑ n ∈ Finset.univ.erase T.root, T.prob n * (P.h n ⬝ᵥ ySub n) : ℝ) : EReal) }
  have hrec : ∀ (yR : Fin r → ℝ) (μ : Param) (zA : agg.VarIdx → Fin ℓ → ℤ),
      upperAdd (P.ldrFirstStageCost agg xOfμ yR μ zA : EReal)
        (upperSum (Finset.univ.erase T.root) (fun n ↦
          (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)))) =
        sInf (F (yR, μ, zA)) := fun yR μ zA ↦ by
    let A (n : N) : Set ℝ := { val : ℝ | ∃ yNode : Fin r → ℝ,
      P.IsLDRNodeSubproblemFeasible agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)) yNode ∧
      val = T.prob n * (P.h n ⬝ᵥ yNode) }
    have hmul : ∀ n ∈ Finset.univ.erase T.root,
        (T.prob n : EReal) * P.ldrNodeVal agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)) =
          sInf (Real.toEReal '' A n) := fun n _ ↦ by
      rw [ldrNodeVal_def, mul_sInf_coe_image_of_pos (T.prob_pos n)]
      congr 1; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨_, ⟨yN, hyN, rfl⟩, hz⟩ ↦ ⟨_, ⟨yN, hyN, rfl⟩, hz⟩,
        fun ⟨_, ⟨yN, hyN, rfl⟩, hz⟩ ↦ ⟨_, ⟨yN, hyN, rfl⟩, hz⟩⟩
    rw [upperSum_congr rfl hmul, upperSum_sInf_coe_image, upperAdd_coe_left, coe_add_sInf]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, A, F]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hsel : ∀ n : N, ∃ yN : Fin r → ℝ, n ≠ T.root →
          P.IsLDRNodeSubproblemFeasible agg xOfμ n μ (fun idx ↦ intVecToReal (zA idx)) yN ∧
            g n = T.prob n * (P.h n ⬝ᵥ yN) := fun n ↦
        if hn : n ≠ T.root then
          let ⟨yN, hp, heq⟩ := hg n (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)
          ⟨yN, fun _ ↦ ⟨hp, heq⟩⟩
        else ⟨0, fun h ↦ (hn h).elim⟩
      choose ySub hySub using hsel
      refine ⟨ySub, fun n hn ↦ (hySub n hn).1, ?_⟩
      rw [← EReal.coe_add]; congr 2
      exact Finset.sum_congr rfl fun n hn ↦ (hySub n (Finset.mem_erase.mp hn).1).2
    · rintro ⟨ySub, hySub, rfl⟩
      refine ⟨_, ⟨fun n ↦ T.prob n * (P.h n ⬝ᵥ ySub n),
        fun n hn ↦ ⟨ySub n, hySub n (Finset.mem_erase.mp hn).1, rfl⟩, rfl⟩, ?_⟩
      rw [← EReal.coe_add]
  have h1 : P.ldrRootVal agg xOfμ = sInf { v : EReal |
      ∃ p : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ),
        P.IsLDRFirstStageFeasible agg xOfμ p.1 p.2.1 p.2.2 ∧ v = sInf (F p) } := by
    rw [ldrRootVal_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨yR, μ, zA, hfs, hv⟩ ↦ ⟨yR, μ, zA, hfs, hv.trans (hrec yR μ zA)⟩,
      fun ⟨yR, μ, zA, hfs, hv⟩ ↦ ⟨yR, μ, zA, hfs, hv.trans (hrec yR μ zA).symm⟩⟩
  rw [h1, sInf_nested, ldrExtensiveVal_def]
  congr 1; ext w; simp only [Set.mem_ofPred_eq, Prod.exists, F]
  constructor
  · rintro ⟨yR, μ, zA, hfs, ySub, hySub, rfl⟩
    let y : N → Fin r → ℝ := Function.update ySub T.root yR
    refine ⟨μ, y, zA, ⟨by simpa [y] using hfs, fun n hn ↦ by simpa [y, hn] using hySub n hn⟩, ?_⟩
    congr 1
    have hsum : ∑ n ∈ Finset.univ.erase T.root, T.prob n * (P.h n ⬝ᵥ ySub n) =
        ∑ n ∈ Finset.univ.erase T.root, T.prob n * (P.h n ⬝ᵥ y n) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [y, (Finset.mem_erase.mp hn).1]
    have hyR : yR = y T.root := by simp [y]
    rw [hyR, hsum, P.ldrFirstStageCost_add_nonRoot_eq_aggExtensiveObj agg xOfμ μ y zA]
  · rintro ⟨μ, y, zA, ⟨hfs, hy⟩, rfl⟩
    exact ⟨y T.root, μ, zA, hfs, y, hy,
      congrArg Real.toEReal (P.ldrFirstStageCost_add_nonRoot_eq_aggExtensiveObj _ _ _ _ _).symm⟩

/-- Primal upper bound $Q^A_{\mathsf{r}} \le Q^L_{\mathsf{r}}$ (`sec-methodology.tex`). -/
theorem aggRootVal_le_ldrRootVal : P.aggRootVal agg ≤ P.ldrRootVal agg xOfμ := by
  rw [P.aggRootVal_eq_aggExtensiveVal agg, P.ldrRootVal_eq_ldrExtensiveVal agg xOfμ,
    P.aggExtensiveVal_def, ldrExtensiveVal_def]
  refine le_sInf ?_; rintro _ ⟨μ, y, zA, hfeas, rfl⟩
  exact sInf_le ⟨⟨xOfμ μ, y, zA⟩,
    (P.isLDRExtensiveFeasible_iff_isAggExtensiveFeasible agg xOfμ μ y zA).mp hfeas, rfl⟩

end LDRDefs

/-- Monotonicity of `ldrRootVal` under policy-space inclusion. -/
theorem ldrRootVal_mono_map {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) {Param₁ Param₂ : Type*}
    (xOfμ₁ : Param₁ → N → Fin k → ℝ) (xOfμ₂ : Param₂ → N → Fin k → ℝ)
    (hSub : ∀ μ₂ : Param₂, ∃ μ₁ : Param₁, xOfμ₁ μ₁ = xOfμ₂ μ₂) :
    P.ldrRootVal agg xOfμ₁ ≤ P.ldrRootVal agg xOfμ₂ := by
  rw [P.ldrRootVal_eq_ldrExtensiveVal agg xOfμ₁, P.ldrRootVal_eq_ldrExtensiveVal agg xOfμ₂,
    ldrExtensiveVal_def, ldrExtensiveVal_def]
  refine le_sInf ?_; rintro _ ⟨μ₂, y, zA, hfeas, rfl⟩
  obtain ⟨μ₁, hμ⟩ := hSub μ₂
  refine sInf_le ⟨μ₁, y, zA, ?_, by rw [hμ]⟩
  rw [isLDRExtensiveFeasible_iff_isAggExtensiveFeasible, hμ,
    ← isLDRExtensiveFeasible_iff_isAggExtensiveFeasible]
  exact hfeas

/-- Table 2 dominance (`LDR-TH` vs `LDR-T`): $Q^L_{\mathsf{r}}(\text{LDR-TH}) \le
Q^L_{\mathsf{r}}(\text{LDR-T})$ (`sec-methodology.tex`, Section 3.2.1). -/
theorem ldrTH_le_ldrT {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {k r ℓ : ℕ}
    (P : MSILP N T k r ℓ) (agg : StageAggregation T) {lStage : Fin T.horizon → ℕ}
    (data : StageRandomData T lStage) :
    P.ldrRootVal agg (evalLDRTH data) ≤ P.ldrRootVal agg (evalLDRT data) := by
  refine P.ldrRootVal_mono_map agg (evalLDRTH data) (evalLDRT data) fun μT ↦
    ⟨fun t ↦ Matrix.of fun idx c ↦ if h : idx.1.1 = t then
      μT t ⟨idx.2.val, Nat.lt_of_lt_of_eq idx.2.isLt (congrArg lStage h)⟩ c else 0, ?_⟩
  ext n c
  simp only [evalLDRTH_apply, evalLDRT_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨T.stage n, le_rfl⟩]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [↓reduceDIte, Fin.eta, StageRandomData.xiHistory_curr]
  · intro τ _ hne
    have hτ : τ.1 ≠ T.stage n := fun hEq ↦ hne (Subtype.ext hEq)
    simp [hτ]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Table 2 dominance (`LDR-M` vs `LDR-T`): $Q^L_{\mathsf{r}}(\text{LDR-M}) \le
Q^L_{\mathsf{r}}(\text{LDR-T})$ (`sec-methodology.tex`, Section 3.2.1). -/
theorem ldrM_le_ldrT {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
    {lStage : Fin M.tree.horizon → ℕ} (data : StageRandomData M.tree lStage) :
    P.ldrRootVal agg (evalLDRM M data) ≤ P.ldrRootVal agg (evalLDRT data) :=
  P.ldrRootVal_mono_map agg (evalLDRM M data) (evalLDRT data) fun μT ↦
    ⟨fun idx ↦ μT idx.1, by ext n c; rfl⟩

end MSILP

/-! ### 3. Source Discrepancy Witness (Erratum 2a) and Table 2 Strict Incomparability -/

/-- Canonical 2-stage binary scenario tree on `Fin 3` (`0` root, `1` and `2` equal-probability
children). -/
noncomputable def twoStageTree : ScenarioTree (Fin 3) where
  horizon := 2
  horizon_pos := by decide
  root := 0
  stage n := if n = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  parent _ := 0
  prob n := if n = 0 then 1 else (1 / 2 : ℝ)
  stage_root := rfl
  eq_root_of_stage_zero := fun n hn ↦ by fin_cases n <;> simp_all
  parent_root := rfl
  stage_parent := fun n hn ↦ by fin_cases n <;> simp_all
  prob_pos := fun n ↦ by fin_cases n <;> norm_num
  prob_root := by norm_num
  prob_eq_sum_children := fun n hlt ↦ by
    (fin_cases n <;> simp [Finset.sum_filter, Fin.sum_univ_three] at hlt ⊢); norm_num

/-- Canonical 2-stage binary Markov scenario tree on `Fin 3` with distinct child MC states `0` and
`1`. -/
noncomputable def twoStageMarkovTree : MarkovScenarioTree (Fin 3) 1 where
  tree := twoStageTree
  mcState n _ := if n = 2 then 1 else 0
  history_inj := fun n n' hst hhist ↦ by
    have hcur := congrFun (hhist (twoStageTree.stage n).val le_rfl) 0
    rw [twoStageTree.ancAt_stage_eq_self, congrArg Fin.val hst,
      twoStageTree.ancAt_stage_eq_self] at hcur
    fin_cases n <;> fin_cases n' <;> simp_all [twoStageTree]
  markov_children_state := fun n₁ n₂ n₁' _ _ hn₁' ↦ by
    have hlt := twoStageTree.stage_lt_horizon_of_mem_children hn₁'
    have h1 : n₁ = 0 := by fin_cases n₁ <;> simp_all [twoStageTree]
    have h2 : n₂ = 0 := by fin_cases n₂ <;> simp_all [twoStageTree]
    subst h1 h2; exact ⟨n₁', hn₁', rfl⟩
  markov_transProb := fun n₁ n₂ n₁' n₂' _ _ hn₁' hn₂' _ ↦ by
    have hlt₁ := twoStageTree.stage_lt_horizon_of_mem_children hn₁'
    have hlt₂ := twoStageTree.stage_lt_horizon_of_mem_children hn₂'
    have h1 : n₁ = 0 := by fin_cases n₁ <;> simp_all [twoStageTree]
    have h2 : n₂ = 0 := by fin_cases n₂ <;> simp_all [twoStageTree]
    obtain ⟨hne₁, _⟩ := twoStageTree.mem_children.mp hn₁'
    obtain ⟨hne₂, _⟩ := twoStageTree.mem_children.mp hn₂'
    subst h1 h2; rw [ScenarioTree.transProb_apply, ScenarioTree.transProb_apply]
    dsimp [twoStageTree] at hne₁ hne₂ ⊢; simp [hne₁, hne₂]

@[simp] theorem twoStageTree_horizon : twoStageTree.horizon = 2 := rfl
@[simp] theorem twoStageTree_root : twoStageTree.root = 0 := rfl
@[simp] theorem twoStageTree_stage (n : Fin 3) :
    twoStageTree.stage n = if n = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := rfl
@[simp] theorem twoStageTree_parent (n : Fin 3) : twoStageTree.parent n = 0 := rfl
@[simp] theorem twoStageTree_prob (n : Fin 3) :
    twoStageTree.prob n = if n = 0 then 1 else (1 / 2 : ℝ) := rfl
@[simp] theorem twoStageMarkovTree_tree : twoStageMarkovTree.tree = twoStageTree := rfl
@[simp] theorem twoStageMarkovTree_mcState (n : Fin 3) (i : Fin 1) :
    twoStageMarkovTree.mcState n i = if n = 2 then 1 else 0 := rfl

/-- Counterexample for `\eqref{eq:ldr-constr2}` without $+ f_n$: on a branching 2-stage
`MarkovScenarioTree` MSILP with $f_n > 0$, a printed-`(P^L)` feasible solution violates `(P^A)`
feasibility and makes `printedLDRRootVal` strictly smaller than `aggRootVal`. -/
theorem exists_printedLDR_infeasible_for_aggMSILP :
    ∃ (M : MarkovScenarioTree (Fin 3) 1) (P : MSILP (Fin 3) M.tree 1 1 1)
      (data : StageRandomData M.tree (fun _ ↦ 1))
      (μ : LDRTHParam M.tree (fun _ ↦ 1) 1) (y : Fin 3 → Fin 1 → ℝ)
      (zA : M.maAgg.VarIdx → Fin 1 → ℤ),
      (∀ n : Fin 3, n ≠ M.tree.root → ∃ i : Fin (P.mX n), 0 < P.f n i) ∧
      P.IsPrintedLDRFirstStageFeasible M.maAgg (evalLDRTH data) (y M.tree.root) μ zA ∧
      (∀ n, n ≠ M.tree.root →
        P.IsLDRNodeSubproblemFeasible M.maAgg (evalLDRTH data) n μ
          (fun idx ↦ intVecToReal (zA idx)) (y n)) ∧
      ¬ P.IsAggExtensiveFeasible M.maAgg ⟨evalLDRTH data μ, y, zA⟩ ∧
      P.printedLDRRootVal M.maAgg (evalLDRTH data) < P.aggRootVal M.maAgg := by
  let M := twoStageMarkovTree
  let P : MSILP (Fin 3) M.tree 1 1 1 :=
    { mZ := fun _ ↦ 0, mX := fun _ ↦ 1, mAll := fun _ ↦ 0, c := fun _ _ ↦ 0
      d := fun n _ ↦ if n = 0 then 0 else 1, h := fun _ _ ↦ 0, H := fun _ ↦ 0, G := fun _ ↦ 0
      g := fun _ ↦ Fin.elim0, J := fun _ ↦ 1, F := fun n ↦ if n = 0 then 0 else 1
      f := fun n _ ↦ if n = 0 then 0 else 1, C := fun _ ↦ 0, A := fun _ ↦ 0, D := fun _ ↦ 0
      B := fun _ ↦ 0, E := fun _ ↦ 0, b := fun _ ↦ Fin.elim0 }
  let data : StageRandomData M.tree (fun _ ↦ 1) := ⟨fun _ _ ↦ 1⟩
  have hpFeas : P.IsPrintedLDRFirstStageFeasible M.maAgg (evalLDRTH data) 0 0 0 := by
    rw [P.isPrintedLDRFirstStageFeasible_def, P.isAggFirstStageFeasible_def, P.isRootFeasible_def,
      P.isRootFeasibleReal_def]
    refine ⟨⟨⟨fun i ↦ i.elim0, fun i ↦ ?_, fun i ↦ i.elim0⟩, fun n _ ↦ ?_⟩, fun n _ i ↦ ?_⟩
    · change P.f M.tree.root i ≤ (P.J M.tree.root *ᵥ evalLDRTH data 0 M.tree.root) i
      simp only [evalLDRTH_apply, Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mulVec]
      dsimp [M, twoStageMarkovTree, twoStageTree, P]; norm_num
    · rw [P.isNodeZFeasibleReal_def]; exact fun i ↦ i.elim0
    · simp [evalLDRTH_apply, P]
  refine ⟨M, P, data, 0, 0, 0, ?_, hpFeas, ?_, ?_, ?_⟩
  · intro n hn; refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    fin_cases n <;> simp_all [M, twoStageMarkovTree, twoStageTree, P]
  · intro n _; rw [P.isLDRNodeSubproblemFeasible_def]; exact fun i ↦ i.elim0
  · intro hfeas; rw [P.isAggExtensiveFeasible_def] at hfeas
    have h1 := (P.isNodeContFeasible_def _ _ _ _ _ _).mp (hfeas.2 1 (by decide))
    have h10 := h1.1 ⟨0, Nat.zero_lt_one⟩
    change (P.F 1 *ᵥ evalLDRTH data 0 (M.tree.parent 1) + P.f 1) ⟨0, Nat.zero_lt_one⟩ ≤
      (P.J 1 *ᵥ evalLDRTH data 0 1) ⟨0, Nat.zero_lt_one⟩ at h10
    simp only [evalLDRTH_apply, Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mulVec,
      Pi.add_apply] at h10
    dsimp [P] at h10; norm_num at h10
  · have hp_le : P.printedLDRRootVal M.maAgg (evalLDRTH data) ≤ (0 : EReal) := by
      rw [P.printedLDRRootVal_def]; refine sInf_le ⟨0, 0, 0, hpFeas, ?_⟩
      have hnode : ∀ n ∈ Finset.univ.erase M.tree.root,
          (M.tree.prob n : EReal) * P.ldrNodeVal M.maAgg (evalLDRTH data) n 0
            (fun idx ↦ intVecToReal ((0 : M.maAgg.VarIdx → Fin 1 → ℤ) idx)) = (0 : EReal) := by
        intro n _
        have hset : { val : ℝ | ∃ yNode : Fin 1 → ℝ,
            P.IsLDRNodeSubproblemFeasible M.maAgg (evalLDRTH data) n 0
              (fun idx ↦ intVecToReal ((0 : M.maAgg.VarIdx → Fin 1 → ℤ) idx)) yNode ∧
            val = P.h n ⬝ᵥ yNode } = {0} := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            P.isLDRNodeSubproblemFeasible_def]
          exact ⟨fun ⟨_, _, hv⟩ ↦ hv.trans (by simp [P]),
            fun hv ↦ ⟨0, fun i ↦ i.elim0, hv.trans (by simp [P])⟩⟩
        rw [P.ldrNodeVal_def, hset, Set.image_singleton, sInf_singleton]
        change (M.tree.prob n : EReal) * ((0 : ℝ) : EReal) = 0; rw [EReal.coe_zero, mul_zero]
      rw [upperSum_congr rfl hnode]
      have hz : upperSum (Finset.univ.erase M.tree.root) (fun _ ↦ (0 : EReal)) = 0 := by
        simpa using upperSum_coe (Finset.univ.erase M.tree.root) (fun _ ↦ (0 : ℝ))
      have hcost : P.ldrFirstStageCost M.maAgg (evalLDRTH data) 0 0 0 = 0 := by
        rw [P.ldrFirstStageCost_def]; simp [evalLDRTH_apply, P]
      rw [hz, hcost, EReal.coe_zero, upperAdd_zero_right]
    have hagg_ge : (1 : EReal) ≤ P.aggRootVal M.maAgg := by
      rw [P.aggRootVal_eq_aggExtensiveVal, P.aggExtensiveVal_def]
      refine le_sInf ?_; rintro _ ⟨pol, hfeas, rfl⟩
      rw [P.isAggExtensiveFeasible_def, P.isAggFirstStageFeasible_def, P.isRootFeasible_def,
        P.isRootFeasibleReal_def] at hfeas
      have hroot : 0 ≤ pol.x 0 0 := by
        simpa [M, twoStageMarkovTree, twoStageTree, P] using hfeas.1.1.2.1 ⟨0, Nat.zero_lt_one⟩
      have hc1 : pol.x 0 0 + 1 ≤ pol.x 1 0 := by
        have h1 := (P.isNodeContFeasible_def _ _ _ _ _ _).mp (hfeas.2 1 (by decide))
        simpa [M, twoStageMarkovTree, twoStageTree, P] using h1.1 ⟨0, Nat.zero_lt_one⟩
      have hc2 : pol.x 0 0 + 1 ≤ pol.x 2 0 := by
        have h2 := (P.isNodeContFeasible_def _ _ _ _ _ _).mp (hfeas.2 2 (by decide))
        simpa [M, twoStageMarkovTree, twoStageTree, P] using h2.1 ⟨0, Nat.zero_lt_one⟩
      have hobj : (1 : ℝ) ≤ P.aggExtensiveObj M.maAgg pol := by
        rw [P.aggExtensiveObj_def, Fin.sum_univ_three]
        simp only [P.nodeStageCost_def, P.nodeContCost_def]
        dsimp [M, twoStageMarkovTree, twoStageTree, P, dotProduct]; norm_num; linarith
      exact_mod_cast hobj
    exact lt_of_le_of_lt hp_le (lt_of_lt_of_le (by norm_num) hagg_ge)

private def trackingMSILP {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)
    (active : N → Bool) (target : N → ℝ) : MSILP N T 1 1 1 :=
  { mZ := fun _ ↦ 0, mX := fun _ ↦ 0, mAll := fun _ ↦ 2
    c := fun _ _ ↦ 0, d := fun _ _ ↦ 0, h := fun n _ ↦ if active n then 1 else 0
    H := fun _ ↦ 0, G := fun _ ↦ 0, g := fun _ ↦ Fin.elim0
    J := fun _ ↦ 0, F := fun _ ↦ 0, f := fun _ ↦ Fin.elim0
    C := fun n ↦ if active n then Matrix.of (fun i _ ↦ if i.val = 0 then 1 else -1) else 0
    A := fun _ ↦ 0, D := fun _ ↦ 0, B := fun _ ↦ 0, E := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
    b := fun n i ↦ if active n then (if i.val = 0 then target n else -target n) else 0 }

private theorem trackingMSILP_ldrRootVal_le_zero {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} (agg : StageAggregation T) (active : N → Bool) (target : N → ℝ)
    {Param : Type*} (xOfμ : Param → N → Fin 1 → ℝ) (μ₀ : Param)
    (hroot : active T.root = false) (hhit : ∀ n, active n = true → xOfμ μ₀ n 0 = target n) :
    (trackingMSILP T active target).ldrRootVal agg xOfμ ≤ (0 : EReal) := by
  let P := trackingMSILP T active target
  rw [P.ldrRootVal_eq_ldrExtensiveVal, P.ldrExtensiveVal_def]
  refine sInf_le ⟨μ₀, 0, 0, ?_, ?_⟩
  · rw [P.isLDRExtensiveFeasible_def, P.isLDRFirstStageFeasible_def, P.isAggFirstStageFeasible_def,
      P.isRootFeasible_def, P.isRootFeasibleReal_def]
    refine ⟨⟨⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩, fun n _ ↦ ?_⟩,
        fun _ _ i ↦ i.elim0⟩, fun n _ ↦ ?_⟩
    · intro i; simp only [Pi.add_apply]; dsimp [P, trackingMSILP] at i ⊢; rw [hroot]; simp
    · rw [P.isNodeZFeasibleReal_def]; exact fun i ↦ i.elim0
    · rw [P.isLDRNodeSubproblemFeasible_def]; intro i
      simp only [Pi.add_apply]; dsimp [P, trackingMSILP] at i ⊢
      cases hact : active n
      · simp
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, hhit n hact]
  · rw [P.aggExtensiveObj_def]
    simp [P, trackingMSILP, MSILP.nodeStageCost_def, MSILP.nodeContCost_def]

private theorem trackingMSILP_lower_bounds {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {agg : StageAggregation T} {active : N → Bool} {target : N → ℝ}
    {Param : Type*} {xOfμ : Param → N → Fin 1 → ℝ} {μ : Param} {y : N → Fin 1 → ℝ}
    {zA : agg.VarIdx → Fin 1 → ℤ}
    (hfeas : (trackingMSILP T active target).IsLDRExtensiveFeasible agg xOfμ μ y zA)
    {n : N} (hn : n ≠ T.root) (hact : active n = true) :
    target n - xOfμ μ n 0 ≤ y n 0 ∧ xOfμ μ n 0 - target n ≤ y n 0 := by
  let P := trackingMSILP T active target
  have h := (P.isLDRNodeSubproblemFeasible_def _ _ _ _ _ _).mp
    ((P.isLDRExtensiveFeasible_def _ _ _ _ _).mp hfeas |>.2 n hn)
  have h0 := h ⟨0, Nat.zero_lt_two⟩
  have h1 := h ⟨1, Nat.one_lt_two⟩
  simp only [Pi.add_apply] at h0 h1
  dsimp [P, trackingMSILP] at h0 h1
  simp only [hact, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply] at h0 h1
  norm_num at h0 h1; exact ⟨by linarith, by linarith⟩

/-- Strict Table 2 separation (`LDR-M < LDR-TH`) (`sec-methodology.tex`, Section 3.2.1). -/
theorem exists_ldrM_lt_ldrTH :
    ∃ (M : MarkovScenarioTree (Fin 3) 1) (P : MSILP (Fin 3) M.tree 1 1 1)
      (data : StageRandomData M.tree (fun _ ↦ 1)),
      P.ldrRootVal M.maAgg (evalLDRM M data) < P.ldrRootVal M.maAgg (evalLDRTH data) := by
  classical
  let M := twoStageMarkovTree
  let P := trackingMSILP M.tree (fun n ↦ decide (n ≠ 0)) (fun n ↦ if n = 2 then 2 else 0)
  let data : StageRandomData M.tree (fun _ ↦ 1) := ⟨fun _ _ ↦ 1⟩
  refine ⟨M, P, data, ?_⟩
  have hne12 : M.maAgg.phi 1 ≠ M.maAgg.phi 2 := fun hEq ↦ by
    have hmc := congrFun ((M.maAgg_phi_eq_iff (t := ⟨1, by decide⟩) rfl rfl).mp hEq) 0
    dsimp [M, twoStageMarkovTree] at hmc; norm_num at hmc
  let μM : LDRMParam M (fun _ ↦ 1) 1 :=
    fun idx ↦ if idx = M.maAgg.phi 2 then Matrix.of (fun _ _ ↦ 2) else 0
  have hM_le : P.ldrRootVal M.maAgg (evalLDRM M data) ≤ (0 : EReal) :=
    trackingMSILP_ldrRootVal_le_zero M.maAgg _ _ (evalLDRM M data) μM (by decide) fun n hn ↦ by
      fin_cases n
      · simp at hn
      · simp [evalLDRM_apply, μM, hne12, data, Matrix.mulVec, dotProduct]
      · simp [evalLDRM_apply, μM, data, Matrix.mulVec, dotProduct]
  have hTH_ge : (1 : EReal) ≤ P.ldrRootVal M.maAgg (evalLDRTH data) := by
    rw [P.ldrRootVal_eq_ldrExtensiveVal, P.ldrExtensiveVal_def]
    refine le_sInf ?_; rintro _ ⟨μ, y, zA, hfeas, rfl⟩
    have heqX : evalLDRTH data μ 1 0 = evalLDRTH data μ 2 0 := rfl
    have hb1 := (trackingMSILP_lower_bounds hfeas (n := 1) (by decide) (by decide)).2
    have hb2 := (trackingMSILP_lower_bounds hfeas (n := 2) (by decide) (by decide)).1
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h12, ↓reduceIte, sub_zero] at hb1; simp only [↓reduceIte] at hb2; rw [heqX] at hb1
    have hobj : (1 : ℝ) ≤ P.aggExtensiveObj M.maAgg ⟨evalLDRTH data μ, y, zA⟩ := by
      rw [P.aggExtensiveObj_def, Fin.sum_univ_three]
      simp only [P.nodeStageCost_def, P.nodeContCost_def]
      dsimp [P, trackingMSILP, M, twoStageMarkovTree, twoStageTree, dotProduct]
      norm_num; linarith
    exact_mod_cast hobj
  exact lt_of_le_of_lt hM_le (lt_of_lt_of_le (by norm_num) hTH_ge)

private noncomputable def diamondTree : ScenarioTree (Fin 5) where
  horizon := 3
  horizon_pos := by decide
  root := 0
  stage n := if n = 0 then ⟨0, by decide⟩
    else if n = 1 ∨ n = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  parent n := if n = 3 then 1 else if n = 4 then 2 else 0
  prob n := if n = 0 then 1 else (1 / 2 : ℝ)
  stage_root := rfl
  eq_root_of_stage_zero := fun n hn ↦ by fin_cases n <;> simp_all
  parent_root := rfl
  stage_parent := fun n hn ↦ by fin_cases n <;> simp_all
  prob_pos := fun n ↦ by fin_cases n <;> norm_num
  prob_root := by norm_num
  prob_eq_sum_children := fun n hlt ↦ by
    (fin_cases n <;> simp [Finset.sum_filter, Fin.sum_univ_five] at hlt ⊢); norm_num

private noncomputable def diamondMarkovTree : MarkovScenarioTree (Fin 5) 1 where
  tree := diamondTree
  mcState n _ := if n = 2 then 1 else 0
  history_inj := fun n n' hst hhist ↦ by
    have hcur := congrFun (hhist (diamondTree.stage n).val le_rfl) 0
    rw [diamondTree.ancAt_stage_eq_self, congrArg Fin.val hst,
      diamondTree.ancAt_stage_eq_self] at hcur
    by_cases h2 : (diamondTree.stage n).val = 2
    · have hp := congrFun (hhist 1 (by omega)) 0
      fin_cases n <;> fin_cases n' <;> simp_all [diamondTree, ScenarioTree.ancAt_def]
    · fin_cases n <;> fin_cases n' <;> simp_all [diamondTree]
  markov_children_state := fun n₁ n₂ n₁' hst hmc hn₁' ↦ by
    have hlt := diamondTree.stage_lt_horizon_of_mem_children hn₁'
    have hmc0 := congrFun hmc 0
    have heq : n₁ = n₂ := by fin_cases n₁ <;> fin_cases n₂ <;> simp_all [diamondTree]
    subst heq; exact ⟨n₁', hn₁', rfl⟩
  markov_transProb := fun n₁ n₂ n₁' n₂' hst hmc hn₁' hn₂' _ ↦ by
    have hlt₁ := diamondTree.stage_lt_horizon_of_mem_children hn₁'
    have hmc0 := congrFun hmc 0
    have heq : n₁ = n₂ := by fin_cases n₁ <;> fin_cases n₂ <;> simp_all [diamondTree]
    subst heq
    obtain ⟨hne₁, _⟩ := diamondTree.mem_children.mp hn₁'
    obtain ⟨hne₂, _⟩ := diamondTree.mem_children.mp hn₂'
    rw [ScenarioTree.transProb_apply, ScenarioTree.transProb_apply]
    dsimp [diamondTree] at hne₁ hne₂ ⊢; simp [hne₁, hne₂]

/-- Strict Table 2 separation (`LDR-TH < LDR-M`) (`sec-methodology.tex`, Section 3.2.1). -/
theorem exists_ldrTH_lt_ldrM :
    ∃ (M : MarkovScenarioTree (Fin 5) 1) (P : MSILP (Fin 5) M.tree 1 1 1)
      (data : StageRandomData M.tree (fun _ ↦ 1)),
      P.ldrRootVal M.maAgg (evalLDRTH data) < P.ldrRootVal M.maAgg (evalLDRM M data) := by
  let M := diamondMarkovTree
  let P := trackingMSILP M.tree (fun n ↦ decide (n = 3 ∨ n = 4)) (fun n ↦ if n = 4 then 2 else 0)
  let data : StageRandomData M.tree (fun _ ↦ 1) :=
    ⟨fun n _ ↦ if n = 1 then 0 else if n = 2 then 2 else 1⟩
  refine ⟨M, P, data, ?_⟩
  let μTH : LDRTHParam M.tree (fun _ ↦ 1) 1 := fun t ↦
    if t.val = 2 then Matrix.of fun idx _ ↦ if idx.1.1.val = 1 then 1 else 0 else 0
  have hevalLeaf : ∀ n : Fin 5, n = 3 ∨ n = 4 →
      evalLDRTH data μTH n 0 = data.ξ (M.tree.ancAt n 1) 0 := fun n hn ↦ by
    have hst : (M.tree.stage n).val = 2 := by rcases hn with rfl | rfl <;> rfl
    let τ₁ : {τ : Fin M.tree.horizon // τ.val ≤ (M.tree.stage n).val} :=
      ⟨⟨1, by decide⟩, by rw [hst]; decide⟩
    simp only [evalLDRTH_apply, μTH, hst, ↓reduceIte, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sigma, Fin.sum_univ_one]
    rw [Finset.sum_eq_single τ₁]
    · simp [τ₁, StageRandomData.xiHistory_apply]
    · intro τ _ hne
      have hval : τ.1.val ≠ 1 := fun h1 ↦ hne (Subtype.ext (Fin.ext h1))
      simp [hval]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hTH_le : P.ldrRootVal M.maAgg (evalLDRTH data) ≤ (0 : EReal) :=
    trackingMSILP_ldrRootVal_le_zero M.maAgg _ _ (evalLDRTH data) μTH (by decide) fun n hn ↦ by
      simp only [decide_eq_true_eq] at hn
      rcases hn with rfl | rfl
      · rw [hevalLeaf 3 (Or.inl rfl)]; rfl
      · rw [hevalLeaf 4 (Or.inr rfl)]; rfl
  have hM_ge : (1 : EReal) ≤ P.ldrRootVal M.maAgg (evalLDRM M data) := by
    rw [P.ldrRootVal_eq_ldrExtensiveVal, P.ldrExtensiveVal_def]
    refine le_sInf ?_; rintro _ ⟨μ, y, zA, hfeas, rfl⟩
    have hphi34 : M.maAgg.phi 3 = M.maAgg.phi 4 :=
      (M.maAgg_phi_eq_iff (t := ⟨2, by decide⟩) rfl rfl).mpr rfl
    have heqX : evalLDRM M data μ 3 0 = evalLDRM M data μ 4 0 := by
      rw [evalLDRM_apply, evalLDRM_apply, hphi34]; rfl
    have hb3 := (trackingMSILP_lower_bounds hfeas (n := 3) (by decide) (by decide)).2
    have hb4 := (trackingMSILP_lower_bounds hfeas (n := 4) (by decide) (by decide)).1
    have h34 : (3 : Fin 5) ≠ 4 := by decide
    simp only [h34, ↓reduceIte, sub_zero] at hb3; simp only [↓reduceIte] at hb4; rw [heqX] at hb3
    have hobj : (1 : ℝ) ≤ P.aggExtensiveObj M.maAgg ⟨evalLDRM M data μ, y, zA⟩ := by
      rw [P.aggExtensiveObj_def, Fin.sum_univ_five]
      simp only [P.nodeStageCost_def, P.nodeContCost_def]
      dsimp [P, trackingMSILP, M, diamondMarkovTree, diamondTree, dotProduct]
      norm_num; linarith
    exact_mod_cast hobj
  exact lt_of_le_of_lt hTH_le (lt_of_lt_of_le (by norm_num) hM_ge)


end Papers.arxiv_2207_14779
