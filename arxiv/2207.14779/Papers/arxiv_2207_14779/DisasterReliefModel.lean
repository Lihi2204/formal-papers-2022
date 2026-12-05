module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v1),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2207_14779.SDDPBranchCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hurricane Disaster Relief Multi-Stage Model (`Section 4.1`)

This module formalizes Section 4.1 (and the multi-stage relatively complete recourse property noted
in Section 4.3) of Castro, Bodur, and Song (`arXiv:2207.14779v1`) under standard Lean axioms:

1. **Multi-stage `(HDR)` formulation** (`HDRProgram`, `HDRPolicy`, `HDRProgram.IsHDRRootFeasible`,
   `HDRProgram.IsHDRNodeFeasible`, `HDRProgram.IsHDRExtensiveFeasible`,
   `HDRProgram.hdrNodeContCost`, `HDRProgram.hdrNodeStageCost`, `HDRProgram.hdrExtensiveObj`,
   `HDRProgram.hdrExtensiveVal`, `HDRProgram.hdrNestedCostToGo`, `HDRProgram.hdrNestedRootVal`):
   domain-level multi-period hurricane disaster relief logistics planning problem with inventory,
   capacity, production, shipment, unsatisfied-demand shortage, and one-leg delayed binary
   contingency modalities.
2. **Canonical `MSILP` embedding and Markov stage-data invariance** (`HDRProgram.toMSILP`,
   `HDRPolicy.toMSILPPolicy`, `HDRPolicy.ofMSILPPolicy`,
   `HDRProgram.isHDRRootFeasible_iff_toMSILP`, `HDRProgram.isHDRNodeFeasible_iff_toMSILP`,
   `HDRProgram.isHDRExtensiveFeasible_iff_toMSILP`, `HDRProgram.hdrNodeStageCost_eq_toMSILP`,
   `HDRProgram.hdrExtensiveObj_eq_toMSILP`, `HDRProgram.hdrExtensiveVal_eq_toMSILP`,
   `HDRProgram.hdrNestedCostToGo_eq_toMSILP`, `HDRProgram.hdrNestedRootVal_eq_toMSILP`,
   `HDRProgram.hdrNestedRootVal_eq_hdrExtensiveVal`, `HDRProgram.isMarkovStageData`).
3. **Relatively complete recourse and optimal-value finiteness**
   (`HDRProgram.exists_nodeContinuation`, `HDRProgram.exists_hdrPolicy_of_modality`,
   `HDRProgram.hdrNestedRootVal_ne_top`, `HDRProgram.aggRootVal_ne_top`,
   `HDRProgram.hdrNestedRootVal_nonneg`, `HDRProgram.aggRootVal_nonneg`,
   `HDRProgram.aggRootVal_ne_bot`).

The reduced stage-aggregated model `(HDR^A)` of Section 4.2 and its discrepancy counterexamples are
developed in `Papers.arxiv_2207_14779.DisasterReliefAggregated`.

## Main declarations

* `Papers.arxiv_2207_14779.HDRProgram`, `Papers.arxiv_2207_14779.HDRPolicy`: multi-stage
  disaster relief problem parameters and scenario-tree policies.
* `Papers.arxiv_2207_14779.HDRProgram.toMSILP`,
  `Papers.arxiv_2207_14779.HDRProgram.hdrNestedRootVal_eq_toMSILP`,
  `Papers.arxiv_2207_14779.HDRProgram.hdrNestedRootVal_eq_hdrExtensiveVal`,
  `Papers.arxiv_2207_14779.HDRProgram.isMarkovStageData`.
* `Papers.arxiv_2207_14779.HDRProgram.exists_nodeContinuation`,
  `Papers.arxiv_2207_14779.HDRProgram.exists_hdrPolicy_of_modality`,
  `Papers.arxiv_2207_14779.HDRProgram.aggRootVal_ne_top`,
  `Papers.arxiv_2207_14779.HDRProgram.aggRootVal_nonneg`.

## Source correspondence

* `\label{sec:application}`,
  `\label{dr_root:demand}`–`\label{dr_root:modality}`,
  `\label{dr_node:demand}`–`\label{dr_node:modality2}` (`sec-application.tex`, Section 4.1 and
  line 107 of `arXiv:2207.14779v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Multi-Stage Hurricane Disaster Relief Formulation `(HDR)` (`Section 4.1`) -/

private theorem isBinary_intCast_iff {z : ℤ} :
    Optimization.IsBinary (z : ℝ) ↔ 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 := by
  rw [Optimization.isBinary_iff]
  norm_cast
  omega

/-- An integer vector `z : Fin ℓ → ℤ` casts to a binary real vector iff every entry lies in
`[0, 1]`. -/
theorem isBinaryVec_intVecToReal_iff {ℓ : ℕ} {z : Fin ℓ → ℤ} :
    Optimization.IsBinaryVec (intVecToReal z) ↔
      ∀ i : Fin ℓ, 0 ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ 1 :=
  forall_congr' fun _ ↦ isBinary_intCast_iff

/-- Multi-period Hurricane Disaster Relief (`HDR`) planning instance over scenario tree `T` with
`nI` shelters, `nJ` distribution centers (DCs), and `nL` contingency modalities
(`\label{sec:application}`, `sec-application.tex`, Section 4.1). -/
@[ext]
structure HDRProgram (N : Type*) [Fintype N] [DecidableEq N] (T : ScenarioTree N)
    (nI nJ nL : ℕ) where
  /-- Initial capacity $C_j$ at each DC `j`. -/
  initCap : Fin nJ → ℝ
  /-- Initial relief commodity inventory $I_j$ at each DC `j`. -/
  initInv : Fin nJ → ℝ
  /-- Unit inventory holding cost $g_j$ at each DC `j`. -/
  invCost : Fin nJ → ℝ
  /-- Contingency modality activation cost $c_\ell$ for modality `ℓ`. -/
  modCost : Fin nL → ℝ
  /-- Unit unsatisfied-demand penalty cost $b_i$ at shelter `i`. -/
  shortageCost : Fin nI → ℝ
  /-- Per-stage capacity increment $K_{j\ell}$ at DC `j` when modality `ℓ` is active in the
  preceding stage. -/
  capInc : Matrix (Fin nJ) (Fin nL) ℝ
  /-- Shelter demand realization $d_{ni}$ at node `n` and shelter `i`. -/
  demand : N → Fin nI → ℝ
  /-- Unit production cost $q_{nj}$ at node `n` and DC `j`. -/
  prodCost : N → Fin nJ → ℝ
  /-- Unit transportation cost $f_{nij}$ at node `n` from DC `j` to shelter `i`. -/
  transCost : N → Matrix (Fin nI) (Fin nJ) ℝ

/-- Full scenario-tree decision policy `(xInv, xCap, v, y, w, z)` for `(HDR)`. -/
@[ext]
structure HDRPolicy (N : Type*) (nI nJ nL : ℕ) where
  /-- Inventory state $x^I_{nj}$ at node `n` and DC `j`. -/
  xInv : N → Fin nJ → ℝ
  /-- Capacity state $x^C_{nj}$ at node `n` and DC `j`. -/
  xCap : N → Fin nJ → ℝ
  /-- Relief commodity production $v_{nj}$ at node `n` and DC `j`. -/
  v : N → Fin nJ → ℝ
  /-- Relief commodity shipment $y_{nij}$ at node `n` to shelter `i` from DC `j`. -/
  y : N → Matrix (Fin nI) (Fin nJ) ℝ
  /-- Unsatisfied demand $w_{ni}$ at node `n` and shelter `i`. -/
  w : N → Fin nI → ℝ
  /-- Binary contingency modality state $z_{n\ell} \in \{0, 1\}$ at node `n` and modality `ℓ`. -/
  z : N → Fin nL → ℤ

namespace HDRProgram

section DomainFormulation

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}
  (H : HDRProgram N T nI nJ nL)

/-- Root-node feasibility constraints `\eqref{dr_root:demand}`–`\eqref{dr_root:modality}` of
`(HDR)`. -/
def IsHDRRootFeasible (xInvR xCapR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
    (wR : Fin nI → ℝ) (zR : Fin nL → ℤ) : Prop :=
  (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
    (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
    (∀ j, vR j ≤ xCapR j) ∧
    (∀ j, xCapR j = H.initCap j) ∧
    (∑ ℓ, (zR ℓ : ℝ) ≤ 1) ∧
    (∀ j, 0 ≤ xInvR j) ∧ (∀ j, 0 ≤ xCapR j) ∧ (∀ j, 0 ≤ vR j) ∧
    (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) ∧
    Optimization.IsBinaryVec (intVecToReal zR)

/-- Definitional unfolding of `IsHDRRootFeasible`. -/
theorem isHDRRootFeasible_def (xInvR xCapR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
    (wR : Fin nI → ℝ) (zR : Fin nL → ℤ) :
    H.IsHDRRootFeasible xInvR xCapR vR yR wR zR ↔
      (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
        (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
        (∀ j, vR j ≤ xCapR j) ∧
        (∀ j, xCapR j = H.initCap j) ∧
        (∑ ℓ, (zR ℓ : ℝ) ≤ 1) ∧
        (∀ j, 0 ≤ xInvR j) ∧ (∀ j, 0 ≤ xCapR j) ∧ (∀ j, 0 ≤ vR j) ∧
        (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) ∧
        Optimization.IsBinaryVec (intVecToReal zR) := Iff.rfl

/-- Non-root node feasibility constraints `\eqref{dr_node:demand}`–`\eqref{dr_node:modality2}` of
`(HDR)` at node `n`. -/
def IsHDRNodeFeasible (n : N) (xInvPar xCapPar : Fin nJ → ℝ) (zPar : Fin nL → ℤ)
    (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) : Prop :=
  (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
    (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
    (∀ j, vN j ≤ xCapN j) ∧
    (∀ j, xCapN j = xCapPar j + (H.capInc *ᵥ intVecToReal zPar) j) ∧
    (∑ ℓ, (zN ℓ : ℝ) ≤ 1) ∧
    (∀ ℓ, zPar ℓ ≤ zN ℓ) ∧
    (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ xCapN j) ∧ (∀ j, 0 ≤ vN j) ∧
    (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) ∧
    Optimization.IsBinaryVec (intVecToReal zN)

/-- Definitional unfolding of `IsHDRNodeFeasible`. -/
theorem isHDRNodeFeasible_def (n : N) (xInvPar xCapPar : Fin nJ → ℝ) (zPar : Fin nL → ℤ)
    (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) :
    H.IsHDRNodeFeasible n xInvPar xCapPar zPar xInvN xCapN vN yN wN zN ↔
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
        (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
        (∀ j, vN j ≤ xCapN j) ∧
        (∀ j, xCapN j = xCapPar j + (H.capInc *ᵥ intVecToReal zPar) j) ∧
        (∑ ℓ, (zN ℓ : ℝ) ≤ 1) ∧
        (∀ ℓ, zPar ℓ ≤ zN ℓ) ∧
        (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ xCapN j) ∧ (∀ j, 0 ≤ vN j) ∧
        (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) ∧
        Optimization.IsBinaryVec (intVecToReal zN) := Iff.rfl

/-- Extensive-form feasibility of a policy `pol` for `(HDR)`. -/
def IsHDRExtensiveFeasible (pol : HDRPolicy N nI nJ nL) : Prop :=
  H.IsHDRRootFeasible (pol.xInv T.root) (pol.xCap T.root) (pol.v T.root) (pol.y T.root)
      (pol.w T.root) (pol.z T.root) ∧
    ∀ n, n ≠ T.root →
      H.IsHDRNodeFeasible n (pol.xInv (T.parent n)) (pol.xCap (T.parent n)) (pol.z (T.parent n))
        (pol.xInv n) (pol.xCap n) (pol.v n) (pol.y n) (pol.w n) (pol.z n)

/-- Definitional unfolding of `IsHDRExtensiveFeasible`. -/
theorem isHDRExtensiveFeasible_def (pol : HDRPolicy N nI nJ nL) :
    H.IsHDRExtensiveFeasible pol ↔
      H.IsHDRRootFeasible (pol.xInv T.root) (pol.xCap T.root) (pol.v T.root) (pol.y T.root)
          (pol.w T.root) (pol.z T.root) ∧
        ∀ n, n ≠ T.root →
          H.IsHDRNodeFeasible n (pol.xInv (T.parent n)) (pol.xCap (T.parent n))
            (pol.z (T.parent n)) (pol.xInv n) (pol.xCap n) (pol.v n) (pol.y n) (pol.w n)
            (pol.z n) := Iff.rfl

/-- Continuous operational stage cost $\sum_j (g_j x^I_{nj} + q_{nj} v_{nj} + \sum_i f_{nij}
y_{nij}) + \sum_i b_i w_{ni}$ at node `n`. -/
def hdrNodeContCost (n : N) (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) : ℝ :=
  (∑ j, (H.invCost j * xInvN j + H.prodCost n j * vN j + ∑ i, H.transCost n i j * yN i j)) +
    ∑ i, H.shortageCost i * wN i

/-- Definitional unfolding of `hdrNodeContCost`. -/
theorem hdrNodeContCost_def (n : N) (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) :
    H.hdrNodeContCost n xInvN vN yN wN =
      (∑ j, (H.invCost j * xInvN j + H.prodCost n j * vN j + ∑ i, H.transCost n i j * yN i j)) +
        ∑ i, H.shortageCost i * wN i := by rfl

/-- Total stage cost at node `n` in `\eqref{dr_root}` and `\eqref{dr_node:demand}`. -/
def hdrNodeStageCost (n : N) (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) : ℝ :=
  H.hdrNodeContCost n xInvN vN yN wN + ∑ ℓ, (zN ℓ : ℝ) * H.modCost ℓ

/-- Definitional unfolding of `hdrNodeStageCost`. -/
theorem hdrNodeStageCost_def (n : N) (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) :
    H.hdrNodeStageCost n xInvN vN yN wN zN =
      H.hdrNodeContCost n xInvN vN yN wN + ∑ ℓ, (zN ℓ : ℝ) * H.modCost ℓ := by rfl

/-- Expected total cost of `pol` across scenario tree `T` in `(HDR)`. -/
def hdrExtensiveObj (pol : HDRPolicy N nI nJ nL) : ℝ :=
  ∑ n : N, T.prob n * H.hdrNodeStageCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n) (pol.z n)

/-- Definitional unfolding of `hdrExtensiveObj`. -/
theorem hdrExtensiveObj_def (pol : HDRPolicy N nI nJ nL) :
    H.hdrExtensiveObj pol =
      ∑ n : N, T.prob n *
        H.hdrNodeStageCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n) (pol.z n) := by rfl

/-- Extensive-form optimal value of `(HDR)` in `EReal`. -/
noncomputable def hdrExtensiveVal : EReal :=
  sInf { val : EReal | ∃ pol : HDRPolicy N nI nJ nL,
    H.IsHDRExtensiveFeasible pol ∧ val = (H.hdrExtensiveObj pol : EReal) }

/-- Definitional unfolding of `hdrExtensiveVal`. -/
theorem hdrExtensiveVal_def :
    H.hdrExtensiveVal = sInf { val : EReal | ∃ pol : HDRPolicy N nI nJ nL,
      H.IsHDRExtensiveFeasible pol ∧ val = (H.hdrExtensiveObj pol : EReal) } := by rfl

end DomainFormulation

/-- Nested Bellman cost-to-go $Q_n(x_{a(n)}, z_{a(n)})$ of `(HDR)` (`sec-application.tex`,
lines 44–54). -/
noncomputable def hdrNestedCostToGo {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) (n : N) (xInvPar xCapPar : Fin nJ → ℝ)
    (zPar : Fin nL → ℤ) : EReal :=
  sInf { val : EReal | ∃ (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
      (wN : Fin nI → ℝ) (zN : Fin nL → ℤ),
    H.IsHDRNodeFeasible n xInvPar xCapPar zPar xInvN xCapN vN yN wN zN ∧
    val = upperAdd (H.hdrNodeStageCost n xInvN vN yN wN zN : EReal)
      (upperSum (T.children n).attach (fun ⟨n', hn'⟩ ↦
        have : T.horizon - 1 - (T.stage n').val < T.horizon - 1 - (T.stage n).val := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        (T.transProb n n' : EReal) * H.hdrNestedCostToGo n' xInvN xCapN zN)) }
termination_by T.horizon - 1 - (T.stage n).val

/-- Bellman recursion equation for `hdrNestedCostToGo`. -/
theorem hdrNestedCostToGo_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) (n : N) (xInvPar xCapPar : Fin nJ → ℝ)
    (zPar : Fin nL → ℤ) :
    H.hdrNestedCostToGo n xInvPar xCapPar zPar =
      sInf { val : EReal | ∃ (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
          (wN : Fin nI → ℝ) (zN : Fin nL → ℤ),
        H.IsHDRNodeFeasible n xInvPar xCapPar zPar xInvN xCapN vN yN wN zN ∧
        val = upperAdd (H.hdrNodeStageCost n xInvN vN yN wN zN : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * H.hdrNestedCostToGo n' xInvN xCapN zN)) } := by
  rw [hdrNestedCostToGo]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun xInvN ↦ exists_congr fun xCapN ↦ exists_congr fun vN ↦
    exists_congr fun yN ↦ exists_congr fun wN ↦ exists_congr fun zN ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_attach (s := T.children n)
    (f := fun n' ↦ (T.transProb n n' : EReal) * H.hdrNestedCostToGo n' xInvN xCapN zN)]

/-- Nested Bellman root value of `(HDR)`. -/
noncomputable def hdrNestedRootVal {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) : EReal :=
  sInf { val : EReal | ∃ (xInvR xCapR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
      (wR : Fin nI → ℝ) (zR : Fin nL → ℤ),
    H.IsHDRRootFeasible xInvR xCapR vR yR wR zR ∧
    val = upperAdd (H.hdrNodeStageCost T.root xInvR vR yR wR zR : EReal)
      (upperSum (T.children T.root) (fun n ↦
        (T.transProb T.root n : EReal) * H.hdrNestedCostToGo n xInvR xCapR zR)) }

/-- Definitional unfolding of `hdrNestedRootVal`. -/
theorem hdrNestedRootVal_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) :
    H.hdrNestedRootVal =
      sInf { val : EReal | ∃ (xInvR xCapR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
          (wR : Fin nI → ℝ) (zR : Fin nL → ℤ),
        H.IsHDRRootFeasible xInvR xCapR vR yR wR zR ∧
        val = upperAdd (H.hdrNodeStageCost T.root xInvR vR yR wR zR : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) * H.hdrNestedCostToGo n xInvR xCapR zR)) } := by rfl

end HDRProgram

/-! ### 2. Canonical Embedding `HDRProgram.toMSILP` and Exact Equivalence -/

private lemma comp_symm_dotProduct {α : Type*} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
    (u v : α → ℝ) : (u ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ u a * v a)

private lemma reindex_mulVec_comp_symm {ρ κ : Type*} [Fintype κ] {m k : ℕ}
    (eR : ρ ≃ Fin m) (eC : κ ≃ Fin k) (M : Matrix ρ κ ℝ) (v : κ → ℝ) :
    (Matrix.reindex eR eC M) *ᵥ (v ∘ eC.symm) = (M *ᵥ v) ∘ eR.symm := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp eC.symm (fun c ↦ M (eR.symm r) c * v c)

private lemma le_comp_symm_iff {ρ : Type*} {m : ℕ} (eR : ρ ≃ Fin m) {u v : ρ → ℝ} :
    u ∘ eR.symm ≤ v ∘ eR.symm ↔ ∀ r : ρ, u r ≤ v r := by
  rw [Pi.le_def]
  exact ⟨fun h r ↦ by simpa using h (eR r), fun h i ↦ h (eR.symm i)⟩

/-- Block index equivalence `(Fin nJ ⊕ Fin nJ) ≃ Fin (2 * nJ)` for `(xInv, xCap)`. -/
def hdrStateEquiv (nJ : ℕ) : (Fin nJ ⊕ Fin nJ) ≃ Fin (2 * nJ) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul nJ).symm)

/-- Block index sum type `(Fin nJ ⊕ (Fin nI × Fin nJ)) ⊕ Fin nI` for local decisions `(v, y, w)`. -/
abbrev HDRLocalIdx (nI nJ : ℕ) : Type := (Fin nJ ⊕ (Fin nI × Fin nJ)) ⊕ Fin nI

/-- Block index equivalence for local variables `(v, y, w)` into `Fin (nJ + nI * nJ + nI)`. -/
def hdrLocalEquiv (nI nJ : ℕ) : HDRLocalIdx nI nJ ≃ Fin (nJ + nI * nJ + nI) :=
  (((Equiv.refl (Fin nJ)).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
    (Equiv.refl (Fin nI)) |>.trans finSumFinEquiv

/-- Packs `(xInv, xCap)` into a single continuous-state vector in `Fin (2 * nJ) → ℝ`. -/
def packHDRState {nJ : ℕ} (xInv xCap : Fin nJ → ℝ) : Fin (2 * nJ) → ℝ :=
  Sum.elim xInv xCap ∘ (hdrStateEquiv nJ).symm

/-- Definitional unfolding of `packHDRState`. -/
theorem packHDRState_def {nJ : ℕ} (xInv xCap : Fin nJ → ℝ) :
    packHDRState xInv xCap = Sum.elim xInv xCap ∘ (hdrStateEquiv nJ).symm := by rfl

/-- Extracts `xInv` from a packed continuous-state vector in `Fin (2 * nJ) → ℝ`. -/
def unpackHDRInv {nJ : ℕ} (x : Fin (2 * nJ) → ℝ) : Fin nJ → ℝ :=
  fun j ↦ x (hdrStateEquiv nJ (Sum.inl j))

/-- Extracts `xCap` from a packed continuous-state vector in `Fin (2 * nJ) → ℝ`. -/
def unpackHDRCap {nJ : ℕ} (x : Fin (2 * nJ) → ℝ) : Fin nJ → ℝ :=
  fun j ↦ x (hdrStateEquiv nJ (Sum.inr j))

@[simp]
theorem unpackHDRInv_packHDRState {nJ : ℕ} (xInv xCap : Fin nJ → ℝ) :
    unpackHDRInv (packHDRState xInv xCap) = xInv := by
  ext j; simp [packHDRState, unpackHDRInv]

@[simp]
theorem unpackHDRCap_packHDRState {nJ : ℕ} (xInv xCap : Fin nJ → ℝ) :
    unpackHDRCap (packHDRState xInv xCap) = xCap := by
  ext j; simp [packHDRState, unpackHDRCap]

@[simp]
theorem packHDRState_unpack {nJ : ℕ} (x : Fin (2 * nJ) → ℝ) :
    packHDRState (unpackHDRInv x) (unpackHDRCap x) = x := by
  ext idx
  simp only [packHDRState, Function.comp_apply]
  rcases h : (hdrStateEquiv nJ).symm idx with j | j
  · have := congrArg (hdrStateEquiv nJ) h; simp [unpackHDRInv, ← this]
  · have := congrArg (hdrStateEquiv nJ) h; simp [unpackHDRCap, ← this]

/-- Packs local decisions `(v, y, w)` into `Fin (nJ + nI * nJ + nI) → ℝ`. -/
def packHDRLocal {nI nJ : ℕ} (v : Fin nJ → ℝ) (y : Matrix (Fin nI) (Fin nJ) ℝ)
    (w : Fin nI → ℝ) : Fin (nJ + nI * nJ + nI) → ℝ :=
  Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w ∘ (hdrLocalEquiv nI nJ).symm

/-- Definitional unfolding of `packHDRLocal`. -/
theorem packHDRLocal_def {nI nJ : ℕ} (v : Fin nJ → ℝ) (y : Matrix (Fin nI) (Fin nJ) ℝ)
    (w : Fin nI → ℝ) :
    packHDRLocal v y w =
      Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w ∘ (hdrLocalEquiv nI nJ).symm := by rfl

/-- Extracts production `v` from a packed local decision vector. -/
def unpackHDRProd {nI nJ : ℕ} (loc : Fin (nJ + nI * nJ + nI) → ℝ) : Fin nJ → ℝ :=
  fun j ↦ loc (hdrLocalEquiv nI nJ (Sum.inl (Sum.inl j)))

/-- Extracts shipment matrix `y` from a packed local decision vector. -/
def unpackHDRTrans {nI nJ : ℕ} (loc : Fin (nJ + nI * nJ + nI) → ℝ) :
    Matrix (Fin nI) (Fin nJ) ℝ :=
  Matrix.of fun i j ↦ loc (hdrLocalEquiv nI nJ (Sum.inl (Sum.inr (i, j))))

/-- Extracts unsatisfied demand `w` from a packed local decision vector. -/
def unpackHDRShort {nI nJ : ℕ} (loc : Fin (nJ + nI * nJ + nI) → ℝ) : Fin nI → ℝ :=
  fun i ↦ loc (hdrLocalEquiv nI nJ (Sum.inr i))

@[simp]
theorem unpackHDRProd_packHDRLocal {nI nJ : ℕ} (v : Fin nJ → ℝ)
    (y : Matrix (Fin nI) (Fin nJ) ℝ) (w : Fin nI → ℝ) :
    unpackHDRProd (packHDRLocal v y w) = v := by
  ext j; simp [packHDRLocal, unpackHDRProd]

@[simp]
theorem unpackHDRTrans_packHDRLocal {nI nJ : ℕ} (v : Fin nJ → ℝ)
    (y : Matrix (Fin nI) (Fin nJ) ℝ) (w : Fin nI → ℝ) :
    unpackHDRTrans (packHDRLocal v y w) = y := by
  ext i j; simp [packHDRLocal, unpackHDRTrans]

@[simp]
theorem unpackHDRShort_packHDRLocal {nI nJ : ℕ} (v : Fin nJ → ℝ)
    (y : Matrix (Fin nI) (Fin nJ) ℝ) (w : Fin nI → ℝ) :
    unpackHDRShort (packHDRLocal v y w) = w := by
  ext i; simp [packHDRLocal, unpackHDRShort]

@[simp]
theorem packHDRLocal_unpack {nI nJ : ℕ} (loc : Fin (nJ + nI * nJ + nI) → ℝ) :
    packHDRLocal (unpackHDRProd loc) (unpackHDRTrans loc) (unpackHDRShort loc) = loc := by
  ext idx
  simp only [packHDRLocal, Function.comp_apply]
  rcases h : (hdrLocalEquiv nI nJ).symm idx with (j | ⟨i, j⟩) | i
  · have := congrArg (hdrLocalEquiv nI nJ) h; simp [unpackHDRProd, ← this]
  · have := congrArg (hdrLocalEquiv nI nJ) h; simp [unpackHDRTrans, ← this]
  · have := congrArg (hdrLocalEquiv nI nJ) h; simp [unpackHDRShort, ← this]

@[simp]
theorem packHDRLocal_zero {nI nJ : ℕ} :
    packHDRLocal (0 : Fin nJ → ℝ) (0 : Matrix (Fin nI) (Fin nJ) ℝ) (0 : Fin nI → ℝ) = 0 := by
  ext idx
  simp only [packHDRLocal, Function.comp_apply, Pi.zero_apply]
  rcases (hdrLocalEquiv nI nJ).symm idx with (j | ⟨i, j⟩) | i <;> rfl

namespace HDRPolicy

variable {N : Type*} {nI nJ nL : ℕ}

/-- Converts an `HDRPolicy` into an `MSILPPolicy` with packed state `(xInv, xCap)` and local
`(v, y, w)` vectors. -/
def toMSILPPolicy (pol : HDRPolicy N nI nJ nL) :
    MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL where
  x n := packHDRState (pol.xInv n) (pol.xCap n)
  y n := packHDRLocal (pol.v n) (pol.y n) (pol.w n)
  z := pol.z

@[simp]
theorem toMSILPPolicy_x (pol : HDRPolicy N nI nJ nL) (n : N) :
    pol.toMSILPPolicy.x n = packHDRState (pol.xInv n) (pol.xCap n) := by rfl

@[simp]
theorem toMSILPPolicy_y (pol : HDRPolicy N nI nJ nL) (n : N) :
    pol.toMSILPPolicy.y n = packHDRLocal (pol.v n) (pol.y n) (pol.w n) := by rfl

@[simp]
theorem toMSILPPolicy_z (pol : HDRPolicy N nI nJ nL) :
    pol.toMSILPPolicy.z = pol.z := by rfl

/-- Unpacks an `MSILPPolicy` into an `HDRPolicy`. -/
def ofMSILPPolicy (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) :
    HDRPolicy N nI nJ nL where
  xInv n := unpackHDRInv (pol.x n)
  xCap n := unpackHDRCap (pol.x n)
  v n := unpackHDRProd (pol.y n)
  y n := unpackHDRTrans (pol.y n)
  w n := unpackHDRShort (pol.y n)
  z := pol.z

@[simp]
theorem ofMSILPPolicy_xInv (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofMSILPPolicy pol).xInv n = unpackHDRInv (pol.x n) := by rfl

@[simp]
theorem ofMSILPPolicy_xCap (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofMSILPPolicy pol).xCap n = unpackHDRCap (pol.x n) := by rfl

@[simp]
theorem ofMSILPPolicy_v (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofMSILPPolicy pol).v n = unpackHDRProd (pol.y n) := by rfl

@[simp]
theorem ofMSILPPolicy_y (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofMSILPPolicy pol).y n = unpackHDRTrans (pol.y n) := by rfl

@[simp]
theorem ofMSILPPolicy_w (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofMSILPPolicy pol).w n = unpackHDRShort (pol.y n) := by rfl

@[simp]
theorem ofMSILPPolicy_z (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) :
    (ofMSILPPolicy pol).z = pol.z := by rfl

@[simp]
theorem ofMSILPPolicy_toMSILPPolicy (pol : HDRPolicy N nI nJ nL) :
    ofMSILPPolicy pol.toMSILPPolicy = pol := by
  ext n <;> simp [toMSILPPolicy, ofMSILPPolicy]

@[simp]
theorem toMSILPPolicy_ofMSILPPolicy (pol : MSILPPolicy N (2 * nJ) (nJ + nI * nJ + nI) nL) :
    (ofMSILPPolicy pol).toMSILPPolicy = pol := by
  ext n <;> simp [toMSILPPolicy, ofMSILPPolicy]

end HDRPolicy

private abbrev HDRZRowIdx (nL : ℕ) : Type := (Fin nL ⊕ Fin nL) ⊕ (Fin 1 ⊕ Fin nL)

private def hdrZRowEquiv (nL : ℕ) : HDRZRowIdx nL ≃ Fin ((nL + nL) + (1 + nL)) :=
  (finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv

private abbrev HDRLinkRowIdx (nI nJ : ℕ) : Type :=
  ((Fin nI ⊕ Fin nJ) ⊕ HDRLocalIdx nI nJ) ⊕ ((Fin nJ ⊕ Fin nJ) ⊕ (Fin nJ ⊕ Fin nJ))

private def hdrLinkRowEquiv (nI nJ : ℕ) :
    HDRLinkRowIdx nI nJ ≃
      Fin (((nI + nJ) + (nJ + nI * nJ + nI)) + ((nJ + nJ) + (nJ + nJ))) :=
  (((finSumFinEquiv.sumCongr (hdrLocalEquiv nI nJ)).trans finSumFinEquiv).sumCongr
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def sgnPair {α : Type*} : α ⊕ α → ℝ × α
  | Sum.inl a => (1, a)
  | Sum.inr a => (-1, a)

namespace HDRProgram

section ToMSILP

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

private def zHMat : Matrix (HDRZRowIdx nL) (Fin nL) ℝ :=
  Matrix.of fun r ℓ ↦ match r with
    | Sum.inl (Sum.inl ℓ') => if ℓ' = ℓ then 1 else 0
    | Sum.inl (Sum.inr ℓ') => if ℓ' = ℓ then -1 else 0
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr ℓ') => if ℓ' = ℓ then 1 else 0

private def zGMat (isRoot : Bool) : Matrix (HDRZRowIdx nL) (Fin nL) ℝ :=
  Matrix.of fun r ℓ ↦ match r with
    | Sum.inr (Sum.inr ℓ') => if isRoot then 0 else if ℓ' = ℓ then 1 else 0
    | _ => 0

private def zgVec : HDRZRowIdx nL → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => -1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => 0

private def linkCMat : Matrix (HDRLinkRowIdx nI nJ) (Fin nJ ⊕ Fin nJ) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl (Sum.inl (Sum.inl _)) => 0
    | Sum.inl (Sum.inl (Sum.inr j)) => match c with
      | Sum.inr j' => if j = j' then 1 else 0
      | _ => 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr eqRow =>
      let (s, inner) := sgnPair eqRow
      match inner, c with
      | Sum.inl j, Sum.inl j' => if j = j' then s else 0
      | Sum.inr j, Sum.inr j' => if j = j' then s else 0
      | _, _ => 0

private def linkAMat (isRoot : Bool) : Matrix (HDRLinkRowIdx nI nJ) (Fin nJ ⊕ Fin nJ) ℝ :=
  if isRoot then 0
  else Matrix.of fun r c ↦ match r with
    | Sum.inr eqRow =>
      let (s, inner) := sgnPair eqRow
      match inner, c with
      | Sum.inl j, Sum.inl j' => if j = j' then s else 0
      | Sum.inr j, Sum.inr j' => if j = j' then s else 0
      | _, _ => 0
    | _ => 0

private def linkBMat (H : HDRProgram N T nI nJ nL) (isRoot : Bool) :
    Matrix (HDRLinkRowIdx nI nJ) (Fin nL) ℝ :=
  if isRoot then 0
  else Matrix.of fun r ℓ ↦ match r with
    | Sum.inr eqRow =>
      let (s, inner) := sgnPair eqRow
      match inner with
      | Sum.inr j => s * H.capInc j ℓ
      | Sum.inl _ => 0
    | _ => 0

private def linkEMat : Matrix (HDRLinkRowIdx nI nJ) (HDRLocalIdx nI nJ) ℝ :=
  Matrix.of fun r u ↦ match r with
    | Sum.inl (Sum.inl (Sum.inl i)) => match u with
      | Sum.inl (Sum.inr (i', _)) => if i = i' then 1 else 0
      | Sum.inr i' => if i = i' then 1 else 0
      | _ => 0
    | Sum.inl (Sum.inl (Sum.inr j)) => match u with
      | Sum.inl (Sum.inl j') => if j = j' then -1 else 0
      | _ => 0
    | Sum.inl (Sum.inr u₀) => if u₀ = u then 1 else 0
    | Sum.inr eqRow =>
      let (s, inner) := sgnPair eqRow
      match inner, u with
      | Sum.inl j, Sum.inl (Sum.inl j') => if j = j' then -s else 0
      | Sum.inl j, Sum.inl (Sum.inr (_, j')) => if j = j' then s else 0
      | _, _ => 0

private def linkbVec (H : HDRProgram N T nI nJ nL) (n : N) : HDRLinkRowIdx nI nJ → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) => H.demand n i
  | Sum.inl (Sum.inl (Sum.inr _)) => 0
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr eqRow =>
    if n = T.root then
      let (s, inner) := sgnPair eqRow
      match inner with
      | Sum.inl j => s * H.initInv j
      | Sum.inr j => s * H.initCap j
    else 0

/-- Canonical `MSILP` embedding of `(HDR)` with continuous state `(xInv, xCap) ∈ ℝ^{2 nJ}`,
local variables `(v, y, w) ∈ ℝ^{nJ + nI * nJ + nI}`, and binary state `z ∈ ℤ^{nL}`. -/
def toMSILP (H : HDRProgram N T nI nJ nL) :
    MSILP N T (2 * nJ) (nJ + nI * nJ + nI) nL where
  mZ _ := (nL + nL) + (1 + nL)
  mX _ := 2 * nJ
  mAll _ := ((nI + nJ) + (nJ + nI * nJ + nI)) + ((nJ + nJ) + (nJ + nJ))
  c _ := H.modCost
  d _ := packHDRState H.invCost 0
  h n := packHDRLocal (H.prodCost n) (H.transCost n) H.shortageCost
  H _ := Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) zHMat
  G n := Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) (zGMat (n = T.root))
  g _ := zgVec ∘ (hdrZRowEquiv nL).symm
  J _ := 1
  F _ := 0
  f _ := 0
  C _ := Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat
  A n := Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) (linkAMat (n = T.root))
  D _ := 0
  B n := Matrix.reindex (hdrLinkRowEquiv nI nJ) (Equiv.refl (Fin nL)) (H.linkBMat (n = T.root))
  E _ := Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat
  b n := H.linkbVec n ∘ (hdrLinkRowEquiv nI nJ).symm

@[simp]
theorem toMSILP_c (H : HDRProgram N T nI nJ nL) (n : N) :
    H.toMSILP.c n = H.modCost := by rfl

@[simp]
theorem toMSILP_d (H : HDRProgram N T nI nJ nL) (n : N) :
    H.toMSILP.d n = packHDRState H.invCost 0 := by rfl

@[simp]
theorem toMSILP_h (H : HDRProgram N T nI nJ nL) (n : N) :
    H.toMSILP.h n = packHDRLocal (H.prodCost n) (H.transCost n) H.shortageCost := by rfl

private lemma z_rows_root_iff (zR : Fin nL → ℤ) :
    zgVec ∘ (hdrZRowEquiv nL).symm ≤
      (Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) zHMat) *ᵥ intVecToReal zR ↔
      (∑ ℓ, (zR ℓ : ℝ) ≤ 1) ∧ Optimization.IsBinaryVec (intVecToReal zR) := by
  have hm := reindex_mulVec_comp_symm (hdrZRowEquiv nL) (Equiv.refl (Fin nL))
    zHMat (intVecToReal zR)
  change zgVec ∘ (hdrZRowEquiv nL).symm ≤
    (Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) zHMat) *ᵥ
      (intVecToReal zR ∘ (Equiv.refl (Fin nL)).symm) ↔ _
  rw [hm, le_comp_symm_iff, isBinaryVec_intVecToReal_iff]
  simp only [Sum.forall, Fin.forall_fin_one, zgVec, Matrix.mulVec, dotProduct, zHMat,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_neg_distrib, intVecToReal_apply]
  exact ⟨fun ⟨⟨h0, h1⟩, hsum, _⟩ ↦ ⟨by linarith, fun ℓ ↦ ⟨h0 ℓ, by linarith [h1 ℓ]⟩⟩,
    fun ⟨hsum, hbin⟩ ↦ ⟨⟨fun ℓ ↦ (hbin ℓ).1, fun ℓ ↦ by linarith [(hbin ℓ).2]⟩,
      by linarith, fun ℓ ↦ (hbin ℓ).1⟩⟩

private lemma z_rows_node_iff (H : HDRProgram N T nI nJ nL) {n : N} (hn : n ≠ T.root)
    (zP zN : Fin nL → ℤ) :
    H.toMSILP.IsNodeZFeasibleReal n (intVecToReal zP) (intVecToReal zN) ↔
      (∑ ℓ, (zN ℓ : ℝ) ≤ 1) ∧ (∀ ℓ, zP ℓ ≤ zN ℓ) ∧
        Optimization.IsBinaryVec (intVecToReal zN) := by
  rw [MSILP.isNodeZFeasibleReal_def]
  dsimp only [toMSILP]
  have hG := reindex_mulVec_comp_symm (hdrZRowEquiv nL) (Equiv.refl (Fin nL))
    (zGMat (n = T.root)) (intVecToReal zP)
  have hH := reindex_mulVec_comp_symm (hdrZRowEquiv nL) (Equiv.refl (Fin nL))
    zHMat (intVecToReal zN)
  change (Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) (zGMat (n = T.root))) *ᵥ
      (intVecToReal zP ∘ (Equiv.refl (Fin nL)).symm) + zgVec ∘ (hdrZRowEquiv nL).symm ≤
    (Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) zHMat) *ᵥ
      (intVecToReal zN ∘ (Equiv.refl (Fin nL)).symm) ↔ _
  rw [hG, hH]
  have hadd : (zGMat (n = T.root) *ᵥ intVecToReal zP) ∘ (hdrZRowEquiv nL).symm +
      zgVec ∘ (hdrZRowEquiv nL).symm =
      (zGMat (n = T.root) *ᵥ intVecToReal zP + zgVec) ∘ (hdrZRowEquiv nL).symm := rfl
  rw [hadd, le_comp_symm_iff, isBinaryVec_intVecToReal_iff]
  simp only [Sum.forall, Fin.forall_fin_one, Pi.add_apply, zgVec, Matrix.mulVec, dotProduct,
    zGMat, zHMat, Matrix.of_apply, hn, decide_false, Bool.false_eq_true, ↓reduceIte, ite_mul,
    one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero,
    Finset.sum_neg_distrib, intVecToReal_apply, add_zero, zero_add]
  exact ⟨fun ⟨⟨h0, h1⟩, hsum, hmon⟩ ↦
      ⟨by linarith, fun ℓ ↦ Int.cast_le.mp (hmon ℓ), fun ℓ ↦ ⟨h0 ℓ, by linarith [h1 ℓ]⟩⟩,
    fun ⟨hsum, hmon, hbin⟩ ↦
      ⟨⟨fun ℓ ↦ (hbin ℓ).1, fun ℓ ↦ by linarith [(hbin ℓ).2]⟩, by linarith,
        fun ℓ ↦ Int.cast_le.mpr (hmon ℓ)⟩⟩

private lemma linkEMat_demand (i : Fin nI) (v : Fin nJ → ℝ) (y : Matrix (Fin nI) (Fin nJ) ℝ)
    (w : Fin nI → ℝ) :
    (linkEMat *ᵥ Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w)
      (Sum.inl (Sum.inl (Sum.inl i))) = (∑ j, y i j) + w i := by
  simp only [Matrix.mulVec, dotProduct, linkEMat, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private lemma linkEMat_inv (s : ℝ) (j : Fin nJ) (v : Fin nJ → ℝ)
    (y : Matrix (Fin nI) (Fin nJ) ℝ) (w : Fin nI → ℝ)
    (eqRow : (Fin nJ ⊕ Fin nJ) ⊕ (Fin nJ ⊕ Fin nJ))
    (hs : sgnPair eqRow = (s, Sum.inl j)) :
    (linkEMat *ᵥ Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w) (Sum.inr eqRow) =
      -s * v j + s * ∑ i, y i j := by
  simp only [Matrix.mulVec, dotProduct, linkEMat, Matrix.of_apply, hs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

private lemma linkCE_eval (xI xC v : Fin nJ → ℝ) (y : Matrix (Fin nI) (Fin nJ) ℝ)
    (w : Fin nI → ℝ) :
    let rhs := linkCMat *ᵥ Sum.elim xI xC +
      linkEMat *ᵥ Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w
    (∀ i, rhs (Sum.inl (Sum.inl (Sum.inl i))) = (∑ j, y i j) + w i) ∧
    (∀ j, rhs (Sum.inl (Sum.inl (Sum.inr j))) = xC j - v j) ∧
    (∀ u, rhs (Sum.inl (Sum.inr u)) = Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w u) ∧
    (∀ j, rhs (Sum.inr (Sum.inl (Sum.inl j))) = xI j - v j + ∑ i, y i j) ∧
    (∀ j, rhs (Sum.inr (Sum.inr (Sum.inl j))) = -(xI j - v j + ∑ i, y i j)) ∧
    (∀ j, rhs (Sum.inr (Sum.inl (Sum.inr j))) = xC j) ∧
    (∀ j, rhs (Sum.inr (Sum.inr (Sum.inr j))) = -xC j) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun u ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, linkEMat_demand]
    have hc : (linkCMat *ᵥ Sum.elim xI xC) (Sum.inl (Sum.inl (Sum.inl i))) = 0 := by
      simp [Matrix.mulVec, dotProduct, linkCMat]
    rw [hc, zero_add]
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkCMat, linkEMat, Fintype.sum_sum_type,
      sub_eq_add_neg]
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkCMat, linkEMat, Finset.sum_ite_eq]
  · simp only [Pi.add_apply]
    rw [linkEMat_inv 1 j v y w (Sum.inl (Sum.inl j)) rfl]
    simp [Matrix.mulVec, dotProduct, linkCMat, sgnPair, Fintype.sum_sum_type]; ring
  · simp only [Pi.add_apply]
    rw [linkEMat_inv (-1) j v y w (Sum.inr (Sum.inl j)) rfl]
    simp [Matrix.mulVec, dotProduct, linkCMat, sgnPair, Fintype.sum_sum_type]; ring
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkCMat, linkEMat, sgnPair,
      Fintype.sum_sum_type]
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkCMat, linkEMat, sgnPair,
      Fintype.sum_sum_type]

/-- Exact root-feasibility equivalence between `(HDR)` and `H.toMSILP`. -/
theorem isHDRRootFeasible_iff_toMSILP (H : HDRProgram N T nI nJ nL)
    (xInvR xCapR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
    (wR : Fin nI → ℝ) (zR : Fin nL → ℤ) :
    H.IsHDRRootFeasible xInvR xCapR vR yR wR zR ↔
      H.toMSILP.IsRootFeasible (packHDRState xInvR xCapR) (packHDRLocal vR yR wR) zR := by
  have hz := z_rows_root_iff (nL := nL) zR
  have hx : (0 : Fin (2 * nJ) → ℝ) ≤
      (1 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvR xCapR ↔
      (∀ j, 0 ≤ xInvR j) ∧ (∀ j, 0 ≤ xCapR j) := by
    change (0 : Fin nJ ⊕ Fin nJ → ℝ) ∘ (hdrStateEquiv nJ).symm ≤
      1 *ᵥ (Sum.elim xInvR xCapR ∘ (hdrStateEquiv nJ).symm) ↔ _
    rw [Matrix.one_mulVec, le_comp_symm_iff]
    simp [Sum.forall]
  have hlink : H.linkbVec T.root ∘ (hdrLinkRowEquiv nI nJ).symm ≤
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat) *ᵥ
        packHDRState xInvR xCapR +
      (0 : Matrix _ (Fin nL) ℝ) *ᵥ intVecToReal zR +
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat) *ᵥ
        packHDRLocal vR yR wR ↔
      (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
      (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
      (∀ j, vR j ≤ xCapR j) ∧
      (∀ j, xCapR j = H.initCap j) ∧
      (∀ j, 0 ≤ vR j) ∧ (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) := by
    dsimp only [packHDRState, packHDRLocal]
    have hC := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ)
      linkCMat (Sum.elim xInvR xCapR)
    have hE := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ)
      linkEMat (Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR)
    rw [Matrix.zero_mulVec, add_zero, hC, hE]
    have hadd : (linkCMat *ᵥ Sum.elim xInvR xCapR) ∘ (hdrLinkRowEquiv nI nJ).symm +
        (linkEMat *ᵥ Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR) ∘
          (hdrLinkRowEquiv nI nJ).symm =
        (linkCMat *ᵥ Sum.elim xInvR xCapR +
          linkEMat *ᵥ Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR) ∘
          (hdrLinkRowEquiv nI nJ).symm := rfl
    rw [hadd, le_comp_symm_iff]
    obtain ⟨hdem, hprod, hloc, heq1p, heq1n, heq2p, heq2n⟩ :=
      linkCE_eval xInvR xCapR vR yR wR
    simp only [Sum.forall, Prod.forall, linkbVec, ↓reduceIte, hdem, hprod, hloc, heq1p, heq1n,
      heq2p, heq2n, sgnPair, one_mul, neg_one_mul, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨⟨hd, hp⟩, ⟨hv, hy⟩, hw⟩, ⟨hi1, hc1⟩, ⟨hi2, hc2⟩⟩
      exact ⟨hd, fun j ↦ by linarith [hi1 j, hi2 j], fun j ↦ by linarith [hp j],
        fun j ↦ by linarith [hc1 j, hc2 j], hv, hw, hy⟩
    · rintro ⟨hd, hi, hp, hc, hv, hw, hy⟩
      exact ⟨⟨⟨hd, fun j ↦ by linarith [hp j]⟩, ⟨hv, hy⟩, hw⟩,
        ⟨fun j ↦ by linarith [hi j], fun j ↦ by linarith [hc j]⟩,
        ⟨fun j ↦ by linarith [hi j], fun j ↦ by linarith [hc j]⟩⟩
  have hdef : H.toMSILP.IsRootFeasible (packHDRState xInvR xCapR) (packHDRLocal vR yR wR) zR ↔
      (zgVec ∘ (hdrZRowEquiv nL).symm ≤
        (Matrix.reindex (hdrZRowEquiv nL) (Equiv.refl (Fin nL)) zHMat) *ᵥ intVecToReal zR) ∧
      ((0 : Fin (2 * nJ) → ℝ) ≤
        (1 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvR xCapR) ∧
      (H.linkbVec T.root ∘ (hdrLinkRowEquiv nI nJ).symm ≤
        (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat) *ᵥ
          packHDRState xInvR xCapR +
        (0 : Matrix _ (Fin nL) ℝ) *ᵥ intVecToReal zR +
        (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat) *ᵥ
          packHDRLocal vR yR wR) := Iff.rfl
  rw [H.isHDRRootFeasible_def, hdef, hz, hx, hlink]
  tauto

/-- Exact non-root node-feasibility equivalence between `(HDR)` and `H.toMSILP`. -/
theorem isHDRNodeFeasible_iff_toMSILP (H : HDRProgram N T nI nJ nL) {n : N} (hn : n ≠ T.root)
    (xInvP xCapP : Fin nJ → ℝ) (zP : Fin nL → ℤ)
    (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) :
    H.IsHDRNodeFeasible n xInvP xCapP zP xInvN xCapN vN yN wN zN ↔
      H.toMSILP.IsNodeFeasible n (packHDRState xInvP xCapP) zP (packHDRState xInvN xCapN)
        (packHDRLocal vN yN wN) zN := by
  have hx : (0 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvP xCapP + 0 ≤
      (1 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvN xCapN ↔
      (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ xCapN j) := by
    rw [Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
    change (0 : Fin nJ ⊕ Fin nJ → ℝ) ∘ (hdrStateEquiv nJ).symm ≤
      Sum.elim xInvN xCapN ∘ (hdrStateEquiv nJ).symm ↔ _
    rw [le_comp_symm_iff]
    simp [Sum.forall]
  have hlink :
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) (linkAMat (n = T.root))) *ᵥ
        packHDRState xInvP xCapP +
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (Equiv.refl (Fin nL)) (H.linkBMat (n = T.root))) *ᵥ
        intVecToReal zP +
      H.linkbVec n ∘ (hdrLinkRowEquiv nI nJ).symm ≤
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat) *ᵥ
        packHDRState xInvN xCapN +
      (0 : Matrix _ (Fin nL) ℝ) *ᵥ intVecToReal zN +
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat) *ᵥ
        packHDRLocal vN yN wN ↔
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
      (∀ j, xInvN j = xInvP j - (∑ i, yN i j) + vN j) ∧
      (∀ j, vN j ≤ xCapN j) ∧
      (∀ j, xCapN j = xCapP j + (H.capInc *ᵥ intVecToReal zP) j) ∧
      (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) := by
    dsimp only [packHDRState, packHDRLocal]
    have hA := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ)
      (linkAMat (n = T.root)) (Sum.elim xInvP xCapP)
    have hB := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (Equiv.refl (Fin nL))
      (H.linkBMat (n = T.root)) (intVecToReal zP)
    have hC := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ)
      linkCMat (Sum.elim xInvN xCapN)
    have hE := reindex_mulVec_comp_symm (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ)
      linkEMat (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN)
    change (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) (linkAMat (n = T.root))) *ᵥ
        (Sum.elim xInvP xCapP ∘ (hdrStateEquiv nJ).symm) +
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (Equiv.refl (Fin nL)) (H.linkBMat (n = T.root))) *ᵥ
        (intVecToReal zP ∘ (Equiv.refl (Fin nL)).symm) +
      H.linkbVec n ∘ (hdrLinkRowEquiv nI nJ).symm ≤
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat) *ᵥ
        (Sum.elim xInvN xCapN ∘ (hdrStateEquiv nJ).symm) +
      (0 : Matrix _ (Fin nL) ℝ) *ᵥ intVecToReal zN +
      (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat) *ᵥ
        (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN ∘ (hdrLocalEquiv nI nJ).symm) ↔ _
    rw [Matrix.zero_mulVec, add_zero, hA, hB, hC, hE]
    have hL : (linkAMat (n = T.root) *ᵥ Sum.elim xInvP xCapP) ∘ (hdrLinkRowEquiv nI nJ).symm +
        (H.linkBMat (n = T.root) *ᵥ intVecToReal zP) ∘ (hdrLinkRowEquiv nI nJ).symm +
        H.linkbVec n ∘ (hdrLinkRowEquiv nI nJ).symm =
        (linkAMat (n = T.root) *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat (n = T.root) *ᵥ intVecToReal zP + H.linkbVec n) ∘
          (hdrLinkRowEquiv nI nJ).symm := rfl
    have hR : (linkCMat *ᵥ Sum.elim xInvN xCapN) ∘ (hdrLinkRowEquiv nI nJ).symm +
        (linkEMat *ᵥ Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN) ∘
          (hdrLinkRowEquiv nI nJ).symm =
        (linkCMat *ᵥ Sum.elim xInvN xCapN +
          linkEMat *ᵥ Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN) ∘
          (hdrLinkRowEquiv nI nJ).symm := rfl
    rw [hL, hR, le_comp_symm_iff]
    have hdec : decide (n = T.root) = false := decide_eq_false hn
    rw [hdec]
    obtain ⟨hdem, hprod, hloc, hrhs1p, hrhs1n, hrhs2p, hrhs2n⟩ :=
      linkCE_eval xInvN xCapN vN yN wN
    have hlhs_inl : ∀ r : (Fin nI ⊕ Fin nJ) ⊕ HDRLocalIdx nI nJ,
        (linkAMat (nI := nI) false *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat false *ᵥ intVecToReal zP) (Sum.inl r) = 0 := fun r ↦ by
      simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkAMat, linkBMat]
    have hlhs1p : ∀ j, (linkAMat (nI := nI) false *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat false *ᵥ intVecToReal zP) (Sum.inr (Sum.inl (Sum.inl j))) =
        xInvP j := fun j ↦ by
      simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkAMat, linkBMat, sgnPair,
        Fintype.sum_sum_type]
    have hlhs1n : ∀ j, (linkAMat (nI := nI) false *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat false *ᵥ intVecToReal zP) (Sum.inr (Sum.inr (Sum.inl j))) =
        -xInvP j := fun j ↦ by
      simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkAMat, linkBMat, sgnPair,
        Fintype.sum_sum_type]
    have hlhs2p : ∀ j, (linkAMat (nI := nI) false *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat false *ᵥ intVecToReal zP) (Sum.inr (Sum.inl (Sum.inr j))) =
        xCapP j + (H.capInc *ᵥ intVecToReal zP) j := fun j ↦ by
      simp [Pi.add_apply, Matrix.mulVec, dotProduct, linkAMat, linkBMat, sgnPair,
        Fintype.sum_sum_type]
    have hlhs2n : ∀ j, (linkAMat (nI := nI) false *ᵥ Sum.elim xInvP xCapP +
          H.linkBMat false *ᵥ intVecToReal zP) (Sum.inr (Sum.inr (Sum.inr j))) =
        -(xCapP j + (H.capInc *ᵥ intVecToReal zP) j) := fun j ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, linkAMat, linkBMat,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, sgnPair, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
        Finset.sum_ite_eq, Finset.mem_univ, neg_mul, Finset.sum_neg_distrib]
      ring
    simp only [Sum.forall, Prod.forall, Pi.add_apply, linkbVec, hn, ↓reduceIte, add_zero]
    simp only [← Pi.add_apply, hlhs_inl, zero_add, hlhs1p, hlhs1n, hlhs2p, hlhs2n, hdem, hprod,
      hloc, hrhs1p, hrhs1n, hrhs2p, hrhs2n, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨⟨hd, hp⟩, ⟨hv, hy⟩, hw⟩, ⟨hi1, hc1⟩, ⟨hi2, hc2⟩⟩
      exact ⟨hd, fun j ↦ by linarith [hi1 j, hi2 j], fun j ↦ by linarith [hp j],
        fun j ↦ by linarith [hc1 j, hc2 j], hv, hw, hy⟩
    · rintro ⟨hd, hi, hp, hc, hv, hw, hy⟩
      exact ⟨⟨⟨hd, fun j ↦ by linarith [hp j]⟩, ⟨hv, hy⟩, hw⟩,
        ⟨fun j ↦ by linarith [hi j], fun j ↦ by linarith [hc j]⟩,
        ⟨fun j ↦ by linarith [hi j], fun j ↦ by linarith [hc j]⟩⟩
  have hdef : H.toMSILP.IsNodeFeasible n (packHDRState xInvP xCapP) zP
      (packHDRState xInvN xCapN) (packHDRLocal vN yN wN) zN ↔
      H.toMSILP.IsNodeZFeasibleReal n (intVecToReal zP) (intVecToReal zN) ∧
      ((0 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvP xCapP + 0 ≤
        (1 : Matrix (Fin (2 * nJ)) (Fin (2 * nJ)) ℝ) *ᵥ packHDRState xInvN xCapN) ∧
      ((Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) (linkAMat (n = T.root))) *ᵥ
          packHDRState xInvP xCapP +
        (Matrix.reindex (hdrLinkRowEquiv nI nJ) (Equiv.refl (Fin nL))
          (H.linkBMat (n = T.root))) *ᵥ intVecToReal zP +
        H.linkbVec n ∘ (hdrLinkRowEquiv nI nJ).symm ≤
        (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrStateEquiv nJ) linkCMat) *ᵥ
          packHDRState xInvN xCapN +
        (0 : Matrix _ (Fin nL) ℝ) *ᵥ intVecToReal zN +
        (Matrix.reindex (hdrLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) linkEMat) *ᵥ
          packHDRLocal vN yN wN) := Iff.rfl
  rw [H.isHDRNodeFeasible_def, hdef, H.z_rows_node_iff hn, hx, hlink]
  tauto

/-- Extensive-form feasibility of `pol` in `(HDR)` matches `H.toMSILP.IsExtensiveFeasible`. -/
theorem isHDRExtensiveFeasible_iff_toMSILP (H : HDRProgram N T nI nJ nL)
    (pol : HDRPolicy N nI nJ nL) :
    H.IsHDRExtensiveFeasible pol ↔ H.toMSILP.IsExtensiveFeasible pol.toMSILPPolicy := by
  rw [H.isHDRExtensiveFeasible_def, MSILP.isExtensiveFeasible_def, H.isHDRRootFeasible_iff_toMSILP]
  exact and_congr_right' (forall_congr' fun n ↦ imp_congr_right fun hn ↦
    H.isHDRNodeFeasible_iff_toMSILP hn _ _ _ _ _ _ _ _ _)

/-- Continuous stage cost equality between `(HDR)` and packed local/inventory vectors. -/
theorem hdrNodeContCost_eq_dot (H : HDRProgram N T nI nJ nL) (n : N)
    (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) :
    H.hdrNodeContCost n xInvN vN yN wN =
      H.invCost ⬝ᵥ xInvN +
        packHDRLocal (H.prodCost n) (H.transCost n) H.shortageCost ⬝ᵥ packHDRLocal vN yN wN := by
  rw [hdrNodeContCost_def]
  have hloc := comp_symm_dotProduct (hdrLocalEquiv nI nJ)
    (Sum.elim (Sum.elim (H.prodCost n) (fun p ↦ H.transCost n p.1 p.2)) H.shortageCost)
    (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN)
  change _ = H.invCost ⬝ᵥ xInvN +
    (Sum.elim (Sum.elim (H.prodCost n) (fun p ↦ H.transCost n p.1 p.2)) H.shortageCost ∘
      (hdrLocalEquiv nI nJ).symm) ⬝ᵥ
    (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN ∘ (hdrLocalEquiv nI nJ).symm)
  rw [hloc]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  have hcomm : ∑ i : Fin nI, ∑ j : Fin nJ, H.transCost n i j * yN i j =
      ∑ j : Fin nJ, ∑ i : Fin nI, H.transCost n i j * yN i j := Finset.sum_comm
  linarith

/-- Continuous stage cost of `H.toMSILP` equals `H.hdrNodeContCost`. -/
theorem hdrNodeContCost_eq_toMSILP (H : HDRProgram N T nI nJ nL) (n : N)
    (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) :
    H.hdrNodeContCost n xInvN vN yN wN =
      H.toMSILP.nodeContCost n (packHDRState xInvN xCapN) (packHDRLocal vN yN wN) := by
  rw [H.hdrNodeContCost_eq_dot, MSILP.nodeContCost_def, toMSILP_d, toMSILP_h]
  have hx : packHDRState H.invCost 0 ⬝ᵥ packHDRState xInvN xCapN = H.invCost ⬝ᵥ xInvN := by
    have hc := comp_symm_dotProduct (hdrStateEquiv nJ) (Sum.elim H.invCost 0)
      (Sum.elim xInvN xCapN)
    simpa [packHDRState, dotProduct, Fintype.sum_sum_type] using hc
  rw [hx]

/-- Stage-cost equality between `(HDR)` and `H.toMSILP`. -/
theorem hdrNodeStageCost_eq_toMSILP (H : HDRProgram N T nI nJ nL) (n : N)
    (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zN : Fin nL → ℤ) :
    H.hdrNodeStageCost n xInvN vN yN wN zN =
      H.toMSILP.nodeStageCost n (packHDRState xInvN xCapN) (packHDRLocal vN yN wN) zN := by
  rw [hdrNodeStageCost_def, H.hdrNodeContCost_eq_toMSILP n xInvN xCapN, MSILP.nodeStageCost_def,
    toMSILP_c]
  have hz : H.modCost ⬝ᵥ intVecToReal zN = ∑ ℓ, (zN ℓ : ℝ) * H.modCost ℓ := by
    simp [dotProduct, mul_comm]
  linarith

/-- Extensive objective equality between `(HDR)` and `H.toMSILP`. -/
theorem hdrExtensiveObj_eq_toMSILP (H : HDRProgram N T nI nJ nL)
    (pol : HDRPolicy N nI nJ nL) :
    H.hdrExtensiveObj pol = H.toMSILP.extensiveObj pol.toMSILPPolicy := by
  rw [hdrExtensiveObj_def, MSILP.extensiveObj_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [H.hdrNodeStageCost_eq_toMSILP n (pol.xInv n) (pol.xCap n)]; rfl

/-- Extensive optimal value equality between `(HDR)` and `H.toMSILP`. -/
theorem hdrExtensiveVal_eq_toMSILP (H : HDRProgram N T nI nJ nL) :
    H.hdrExtensiveVal = H.toMSILP.extensiveVal := by
  rw [hdrExtensiveVal_def, MSILP.extensiveVal_def]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨pol, hf, hv⟩ ↦ ⟨pol.toMSILPPolicy, (H.isHDRExtensiveFeasible_iff_toMSILP pol).mp hf,
      hv.trans (congrArg Real.toEReal (H.hdrExtensiveObj_eq_toMSILP pol))⟩,
    fun ⟨polM, hf, hv⟩ ↦ ⟨HDRPolicy.ofMSILPPolicy polM,
      by rw [H.isHDRExtensiveFeasible_iff_toMSILP, HDRPolicy.toMSILPPolicy_ofMSILPPolicy]; exact hf,
      hv.trans (congrArg Real.toEReal (by
        have heq := (H.hdrExtensiveObj_eq_toMSILP (HDRPolicy.ofMSILPPolicy polM)).symm
        rwa [HDRPolicy.toMSILPPolicy_ofMSILPPolicy] at heq))⟩⟩

/-- Nested Bellman cost-to-go equality between `(HDR)` and `H.toMSILP` at non-root nodes. -/
theorem hdrNestedCostToGo_eq_toMSILP (H : HDRProgram N T nI nJ nL) {n : N} (hn : n ≠ T.root)
    (xInvPar xCapPar : Fin nJ → ℝ) (zPar : Fin nL → ℤ) :
    H.hdrNestedCostToGo n xInvPar xCapPar zPar =
      H.toMSILP.nestedCostToGo n (packHDRState xInvPar xCapPar) zPar := by
  suffices ∀ d : ℕ, ∀ m : N, m ≠ T.root → T.horizon - 1 - (T.stage m).val = d →
      ∀ (xIP xCP : Fin nJ → ℝ) (zP : Fin nL → ℤ),
        H.hdrNestedCostToGo m xIP xCP zP =
          H.toMSILP.nestedCostToGo m (packHDRState xIP xCP) zP from
    this _ n hn rfl xInvPar xCapPar zPar
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm hd xIP xCP zP
    rw [H.hdrNestedCostToGo_def, H.toMSILP.nestedCostToGo_def]
    congr 1; ext val; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨xIN, xCN, vN, yN, wN, zN, hf, rfl⟩
      refine ⟨packHDRState xIN xCN, packHDRLocal vN yN wN, zN,
        (H.isHDRNodeFeasible_iff_toMSILP hm _ _ _ _ _ _ _ _ _).mp hf, ?_⟩
      rw [H.hdrNodeStageCost_eq_toMSILP m xIN xCN]
      congr 1
      refine upperSum_congr rfl fun n' hn' ↦ ?_
      have hlt : T.horizon - 1 - (T.stage n').val < d := by
        have h1 := T.stage_of_mem_children hn'
        have h2 := T.stage_lt_horizon_of_mem_children hn'
        omega
      rw [ih _ hlt n' (T.mem_children.mp hn').1 rfl xIN xCN zN]
    · rintro ⟨xM, yM, zN, hf, rfl⟩
      refine ⟨unpackHDRInv xM, unpackHDRCap xM, unpackHDRProd yM, unpackHDRTrans yM,
        unpackHDRShort yM, zN, ?_, ?_⟩
      · rw [H.isHDRNodeFeasible_iff_toMSILP hm, packHDRState_unpack, packHDRLocal_unpack]
        exact hf
      · rw [H.hdrNodeStageCost_eq_toMSILP m (unpackHDRInv xM) (unpackHDRCap xM),
          packHDRState_unpack, packHDRLocal_unpack]
        congr 1
        refine upperSum_congr rfl fun n' hn' ↦ ?_
        have hlt : T.horizon - 1 - (T.stage n').val < d := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        rw [ih _ hlt n' (T.mem_children.mp hn').1 rfl, packHDRState_unpack]

/-- Nested Bellman root value equality between `(HDR)` and `H.toMSILP`. -/
theorem hdrNestedRootVal_eq_toMSILP (H : HDRProgram N T nI nJ nL) :
    H.hdrNestedRootVal = H.toMSILP.nestedRootVal := by
  rw [H.hdrNestedRootVal_def, H.toMSILP.nestedRootVal_def]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨xIR, xCR, vR, yR, wR, zR, hf, rfl⟩
    refine ⟨packHDRState xIR xCR, packHDRLocal vR yR wR, zR,
      (H.isHDRRootFeasible_iff_toMSILP _ _ _ _ _ _).mp hf, ?_⟩
    rw [H.hdrNodeStageCost_eq_toMSILP T.root xIR xCR]
    congr 1
    exact upperSum_congr rfl fun n hn ↦ by
      rw [H.hdrNestedCostToGo_eq_toMSILP (T.mem_children.mp hn).1]
  · rintro ⟨xM, yM, zR, hf, rfl⟩
    refine ⟨unpackHDRInv xM, unpackHDRCap xM, unpackHDRProd yM, unpackHDRTrans yM,
      unpackHDRShort yM, zR, ?_, ?_⟩
    · rw [H.isHDRRootFeasible_iff_toMSILP, packHDRState_unpack, packHDRLocal_unpack]; exact hf
    · rw [H.hdrNodeStageCost_eq_toMSILP T.root (unpackHDRInv xM) (unpackHDRCap xM),
        packHDRState_unpack, packHDRLocal_unpack]
      congr 1
      exact upperSum_congr rfl fun n hn ↦ by
        rw [H.hdrNestedCostToGo_eq_toMSILP (T.mem_children.mp hn).1, packHDRState_unpack]

/-- Bellman-extensive equivalence for `(HDR)`. -/
theorem hdrNestedRootVal_eq_hdrExtensiveVal (H : HDRProgram N T nI nJ nL) :
    H.hdrNestedRootVal = H.hdrExtensiveVal :=
  H.hdrNestedRootVal_eq_toMSILP.trans
    (H.toMSILP.nestedRootVal_eq_extensiveVal.trans H.hdrExtensiveVal_eq_toMSILP.symm)

/-- When `demand`, `prodCost`, and `transCost` at non-root nodes in the same stage depend solely on
`M.mcState` (`sec-application.tex`, line 25), `H.toMSILP` satisfies `IsMarkovStageData`. -/
theorem isMarkovStageData {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL)
    (hDem : ∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
      M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
      H.demand n₁ = H.demand n₂)
    (hProd : ∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
      M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
      H.prodCost n₁ = H.prodCost n₂)
    (hTrans : ∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
      M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
      H.transCost n₁ = H.transCost n₂) :
    IsMarkovStageData M H.toMSILP := by
  intro n₁ n₂ hn₁ hn₂ hst hmc
  have hd := hDem n₁ n₂ hn₁ hn₂ hst hmc
  have hp := hProd n₁ n₂ hn₁ hn₂ hst hmc
  have ht := hTrans n₁ n₂ hn₁ hn₂ hst hmc
  dsimp only [toMSILP]
  refine ⟨rfl, rfl, rfl, ?_, heq_of_eq rfl, heq_of_eq rfl, heq_of_eq rfl, heq_of_eq rfl,
    heq_of_eq ?_, heq_of_eq rfl, heq_of_eq ?_, heq_of_eq rfl, heq_of_eq ?_⟩
  · simp [hp, ht]
  · simp [hn₁, hn₂]
  · simp [hn₁, hn₂]
  · ext idx; simp only [Function.comp_apply, linkbVec, hn₁, hn₂, ↓reduceIte]
    rcases (hdrLinkRowEquiv nI nJ).symm idx with ((i | _) | _) | _ <;> simp [hd]

end ToMSILP

/-! ### 3. Relatively Complete Recourse and Optimal-Value Finiteness (`Sections 4.1 & 4.3`) -/

section RecourseAndFiniteness

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Relatively complete recourse (`sec-application.tex`, line 107): for any node `n` with
`0 ≤ H.demand n` and nonnegative modality increments `0 ≤ H.capInc`, any nonnegative parent state
`(xInvPar, xCapPar)` and valid binary parent modality `zPar` admits a feasible `(HDR)` node
continuation. -/
theorem exists_nodeContinuation (H : HDRProgram N T nI nJ nL) (n : N)
    (hDem : 0 ≤ H.demand n) (hInc : ∀ j ℓ, 0 ≤ H.capInc j ℓ)
    {xInvPar xCapPar : Fin nJ → ℝ} (hxInv : 0 ≤ xInvPar) (hxCap : 0 ≤ xCapPar)
    {zPar : Fin nL → ℤ} (hzBin : Optimization.IsBinaryVec (intVecToReal zPar))
    (hzSum : ∑ ℓ, (zPar ℓ : ℝ) ≤ 1) :
    ∃ (xInvN xCapN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
      (wN : Fin nI → ℝ) (zN : Fin nL → ℤ),
      H.IsHDRNodeFeasible n xInvPar xCapPar zPar xInvN xCapN vN yN wN zN := by
  refine ⟨xInvPar, fun j ↦ xCapPar j + (H.capInc *ᵥ intVecToReal zPar) j, 0, 0, H.demand n, zPar,
    ?_⟩
  have hcap_nn : ∀ j, 0 ≤ xCapPar j + (H.capInc *ᵥ intVecToReal zPar) j := fun j ↦
    add_nonneg (hxCap j) (by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hInc j ℓ) (hzBin ℓ).nonneg)
  rw [H.isHDRNodeFeasible_def]
  exact ⟨fun i ↦ by simp, fun j ↦ by simp, hcap_nn, fun _ ↦ rfl, hzSum, fun _ ↦ le_rfl,
    fun j ↦ hxInv j, hcap_nn, fun _ ↦ le_rfl, fun i ↦ hDem i, fun _ _ ↦ le_rfl, hzBin⟩

/-- Full-tree recourse extension: under nonnegative initial capacities, initial inventories,
modality capacity increments, and shelter demands, any binary monotone at-most-one modality
trajectory `z : N → Fin nL → ℤ` extends to an extensive-feasible `HDRPolicy`. -/
theorem exists_hdrPolicy_of_modality (H : HDRProgram N T nI nJ nL)
    (hCap : 0 ≤ H.initCap) (hInv : 0 ≤ H.initInv)
    (hInc : ∀ j ℓ, 0 ≤ H.capInc j ℓ) (hDem : ∀ n i, 0 ≤ H.demand n i)
    {z : N → Fin nL → ℤ}
    (hzBin : ∀ n, Optimization.IsBinaryVec (intVecToReal (z n)))
    (hzSum : ∀ n, ∑ ℓ, (z n ℓ : ℝ) ≤ 1)
    (hzMon : ∀ n, n ≠ T.root → ∀ ℓ, z (T.parent n) ℓ ≤ z n ℓ) :
    ∃ pol : HDRPolicy N nI nJ nL, pol.z = z ∧ H.IsHDRExtensiveFeasible pol := by
  let xCap : N → Fin nJ → ℝ := fun n j ↦
    H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ intVecToReal (z n')) j
  have hxCap_nn : ∀ n j, 0 ≤ xCap n j := fun n j ↦
    add_nonneg (hCap j) (Finset.sum_nonneg fun n' _ ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hInc j ℓ) (hzBin n' ℓ).nonneg)
  refine ⟨{ xInv := fun _ ↦ H.initInv, xCap := xCap, v := 0, y := 0, w := H.demand, z := z },
    rfl, ?_⟩
  rw [H.isHDRExtensiveFeasible_def]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [H.isHDRRootFeasible_def]
    have hroot : ∀ j, xCap T.root j = H.initCap j := fun j ↦ by simp [xCap]
    exact ⟨fun i ↦ by simp, fun j ↦ by simp, hxCap_nn T.root, hroot, hzSum T.root,
      fun j ↦ hInv j, hxCap_nn T.root, fun _ ↦ le_rfl, hDem T.root, fun _ _ ↦ le_rfl,
      hzBin T.root⟩
  · rw [H.isHDRNodeFeasible_def]
    have hstep :
        ∀ j, xCap n j = xCap (T.parent n) j + (H.capInc *ᵥ intVecToReal (z (T.parent n))) j :=
      fun j ↦ by
        simp only [xCap]
        have herase : (T.pathNodes n).erase n = T.pathNodes (T.parent n) := by
          rw [Finset.erase_eq, T.pathNodes_parent_eq_sdiff hn]
        rw [herase, ← Finset.add_sum_erase _ _ (T.self_mem_pathNodes (T.parent n))]
        ring
    exact ⟨fun i ↦ by simp, fun j ↦ by simp, hxCap_nn n, hstep, hzSum n, hzMon n hn,
      fun j ↦ hInv j, hxCap_nn n, fun _ ↦ le_rfl, hDem n, fun _ _ ↦ le_rfl, hzBin n⟩

/-- Under nonnegative initial capacities, initial inventories, and shelter demands, `(P^A)` for
`H.toMSILP` is feasible (`aggRootVal ≠ ⊤`) under every stage aggregation `agg`. -/
theorem aggRootVal_ne_top (H : HDRProgram N T nI nJ nL)
    (hCap : 0 ≤ H.initCap) (hInv : 0 ≤ H.initInv) (hDem : ∀ n i, 0 ≤ H.demand n i)
    (agg : StageAggregation T) :
    H.toMSILP.aggRootVal agg ≠ ⊤ := by
  let polH : HDRPolicy N nI nJ nL :=
    { xInv := fun _ ↦ H.initInv, xCap := fun _ ↦ H.initCap, v := 0, y := 0,
      w := H.demand, z := 0 }
  have hfeasH : H.IsHDRExtensiveFeasible polH := by
    rw [H.isHDRExtensiveFeasible_def]
    refine ⟨?_, fun n _ ↦ ?_⟩
    · rw [H.isHDRRootFeasible_def]
      exact ⟨fun i ↦ by simp [polH], fun j ↦ by simp [polH], fun j ↦ hCap j, fun _ ↦ rfl,
        by simp [polH], fun j ↦ hInv j, fun j ↦ hCap j, fun _ ↦ le_rfl, hDem T.root,
        fun _ _ ↦ le_rfl, fun _ ↦ by simp [polH, intVecToReal_apply]⟩
    · rw [H.isHDRNodeFeasible_def]
      exact ⟨fun i ↦ by simp [polH], fun j ↦ by simp [polH], fun j ↦ hCap j,
        fun j ↦ by simp [polH, Matrix.mulVec, dotProduct], by simp [polH], fun _ ↦ le_rfl,
        fun j ↦ hInv j, fun j ↦ hCap j, fun _ ↦ le_rfl, hDem n, fun _ _ ↦ le_rfl,
        fun _ ↦ by simp [polH, intVecToReal_apply]⟩
  let polA : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL :=
    { x := polH.toMSILPPolicy.x, y := polH.toMSILPPolicy.y, zA := 0 }
  have hto : polA.toMSILPPolicy = polH.toMSILPPolicy := by ext n <;> rfl
  have hfeasA : H.toMSILP.IsAggExtensiveFeasible agg polA := by
    rw [MSILP.isAggExtensiveFeasible_iff_toMSILPPolicy, hto, ← H.isHDRExtensiveFeasible_iff_toMSILP]
    exact hfeasH
  rw [H.toMSILP.aggRootVal_eq_aggExtensiveVal, MSILP.aggExtensiveVal_def]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨polA, hfeasA, rfl⟩)

/-- Under nonnegative initial capacities, initial inventories, and shelter demands, `(HDR)` is
feasible (`H.hdrNestedRootVal ≠ ⊤`). -/
theorem hdrNestedRootVal_ne_top (H : HDRProgram N T nI nJ nL)
    (hCap : 0 ≤ H.initCap) (hInv : 0 ≤ H.initInv) (hDem : ∀ n i, 0 ≤ H.demand n i) :
    H.hdrNestedRootVal ≠ ⊤ := by
  let agg0 : StageAggregation T :=
    { numGroups := fun _ ↦ 1, groupIdx := fun _ ↦ ⟨0, Nat.zero_lt_one⟩ }
  rw [H.hdrNestedRootVal_eq_toMSILP]
  exact ne_top_of_le_ne_top (H.aggRootVal_ne_top hCap hInv hDem agg0)
    (H.toMSILP.nestedRootVal_le_aggRootVal agg0)

/-- Under nonnegative unit costs, `(0 : EReal) ≤ H.hdrNestedRootVal` (and hence `(HDR)` is bounded
below). -/
theorem hdrNestedRootVal_nonneg (H : HDRProgram N T nI nJ nL)
    (hInvC : 0 ≤ H.invCost) (hModC : 0 ≤ H.modCost) (hShortC : 0 ≤ H.shortageCost)
    (hProdC : ∀ n, 0 ≤ H.prodCost n) (hTransC : ∀ n i j, 0 ≤ H.transCost n i j) :
    (0 : EReal) ≤ H.hdrNestedRootVal := by
  rw [H.hdrNestedRootVal_eq_hdrExtensiveVal, H.hdrExtensiveVal_def]
  refine le_sInf ?_; rintro _ ⟨pol, hfeas, rfl⟩
  rw [EReal.coe_nonneg, H.hdrExtensiveObj_def]
  refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (T.prob_pos n).le ?_
  obtain ⟨hroot, hnodes⟩ := H.isHDRExtensiveFeasible_def pol |>.mp hfeas
  have hbds : (∀ j, 0 ≤ pol.xInv n j) ∧ (∀ j, 0 ≤ pol.v n j) ∧ (∀ i, 0 ≤ pol.w n i) ∧
      (∀ i j, 0 ≤ pol.y n i j) ∧ Optimization.IsBinaryVec (intVecToReal (pol.z n)) := by
    by_cases hn : n = T.root
    · subst hn; obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5⟩ := hroot; exact ⟨h1, h2, h3, h4, h5⟩
    · obtain ⟨_, _, _, _, _, _, h1, _, h2, h3, h4, h5⟩ := hnodes n hn; exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨hxI, hv, hw, hy, hz⟩ := hbds
  rw [H.hdrNodeStageCost_def, H.hdrNodeContCost_def]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg
    (add_nonneg (mul_nonneg (hInvC j) (hxI j)) (mul_nonneg (hProdC n j) (hv j)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hTransC n i j) (hy i j)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hShortC i) (hw i)))
    (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hz ℓ).nonneg (hModC ℓ))

/-- Under nonnegative unit costs, `(0 : EReal) ≤ H.toMSILP.aggRootVal agg` for every stage
aggregation `agg`. -/
theorem aggRootVal_nonneg (H : HDRProgram N T nI nJ nL)
    (hInvC : 0 ≤ H.invCost) (hModC : 0 ≤ H.modCost) (hShortC : 0 ≤ H.shortageCost)
    (hProdC : ∀ n, 0 ≤ H.prodCost n) (hTransC : ∀ n i j, 0 ≤ H.transCost n i j)
    (agg : StageAggregation T) :
    (0 : EReal) ≤ H.toMSILP.aggRootVal agg :=
  (H.hdrNestedRootVal_nonneg hInvC hModC hShortC hProdC hTransC).trans
    (by rw [H.hdrNestedRootVal_eq_toMSILP]; exact H.toMSILP.nestedRootVal_le_aggRootVal agg)

/-- Under nonnegative unit costs, `H.toMSILP.aggRootVal agg ≠ ⊥` for every stage aggregation `agg`.
-/
theorem aggRootVal_ne_bot (H : HDRProgram N T nI nJ nL)
    (hInvC : 0 ≤ H.invCost) (hModC : 0 ≤ H.modCost) (hShortC : 0 ≤ H.shortageCost)
    (hProdC : ∀ n, 0 ≤ H.prodCost n) (hTransC : ∀ n i j, 0 ≤ H.transCost n i j)
    (agg : StageAggregation T) :
    H.toMSILP.aggRootVal agg ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
    (H.aggRootVal_nonneg hInvC hModC hShortC hProdC hTransC agg))

end RecourseAndFiniteness

end HDRProgram

end Papers.arxiv_2207_14779
