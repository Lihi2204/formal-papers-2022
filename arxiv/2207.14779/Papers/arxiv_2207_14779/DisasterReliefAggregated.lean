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

public import Papers.arxiv_2207_14779.DisasterReliefModel
public import Papers.arxiv_2207_14779.TwoStageLDR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced Aggregated Hurricane Disaster Relief Model `(HDR^A)` (`Section 4.2`)

This module formalizes Section 4.2 of Castro, Bodur, and Song (`arXiv:2207.14779v1`) under
standard Lean axioms:

1. **One-leg delay capacity unrolling** (`HDRProgram.unrolledCapacityReal`,
   `HDRProgram.unrolledCapacityReal_root`, `HDRProgram.unrolledCapacityReal_of_ne_root`,
   `HDRProgram.xCap_eq_unrolledCapacity`): in every feasible `(HDR)` policy,
   $x^C_{nj} = C_j + \sum_{n' \in \mathcal{P}(n) \setminus \{n\}} (K z_{n'})_j$.
2. **Reduced aggregated model `(HDR^A)`** (`HDRAggPolicy`,
   `HDRProgram.IsRepairedHDRAggFirstStageFeasible`, `HDRProgram.IsRepairedHDRAggNodeFeasible`,
   `HDRProgram.IsRepairedHDRAggFeasible`, `HDRProgram.repairedHDRAggObj`,
   `HDRProgram.repairedHDRAggExtensiveVal`, `HDRProgram.repairedHDRAggCostToGo`,
   `HDRProgram.repairedHDRAggVal`): eliminates continuous capacity variables $x^C_n$, restores
   node probability weights $p_n$ on relocated modality costs and the one-leg delay index set
   $\mathcal{P}(n) \setminus \{n\}$, and bridges reduced policies with `AggMSILPPolicy` for
   `H.toMSILP`. The Bellman and Table 1 equivalences via `toReducedAggMSILP` live in
   `Papers.arxiv_2207_14779.DisasterReliefReduced`.
3. **Source discrepancy counterexamples** (`exists_printedHDRAgg_prob_mismatch`,
   `exists_printedHDRAgg_capacity_delay_invalid`): genuine nonnegative `(HDR)` instances on
   `twoStageMarkovTree` demonstrating that omitting $p_n$ in `\label{dr_aggre}` or summing over
   $\mathcal{P}(n)$ instead of $\mathcal{P}(n) \setminus \{n\}$ in `\label{dr_aggre:capacity2}`
   breaks equivalence with `(HDR)` even under injective `FH` aggregation.

## Main declarations

* `Papers.arxiv_2207_14779.HDRProgram.unrolledCapacityReal`,
  `Papers.arxiv_2207_14779.HDRProgram.xCap_eq_unrolledCapacity`.
* `Papers.arxiv_2207_14779.HDRAggPolicy`,
  `Papers.arxiv_2207_14779.HDRProgram.repairedHDRAggVal`,
  `Papers.arxiv_2207_14779.HDRProgram.repairedHDRAggExtensiveVal_eq_aggExtensiveVal`.
* `Papers.arxiv_2207_14779.exists_printedHDRAgg_prob_mismatch`,
  `Papers.arxiv_2207_14779.exists_printedHDRAgg_capacity_delay_invalid`.

## Source correspondence

* `\label{aggregated-HDR}`,
  `\label{dr_aggre:capacity}`–`\label{dr_aggre:capacity2}` (`sec-application.tex`, Section 4.2 of
  `arXiv:2207.14779v1`).

## Formalization Notes

* In `\label{dr_aggre}` (`sec-application.tex` lines 69–70, `arXiv:2207.14779v1`), the relocated
  modality-cost sum prints $\sum_{n \in \mathcal{N}} \sum_{\ell \in \mathcal{L}}
  z^A_{\phi_t(n)\ell} c_\ell$ without the unconditional node probabilities $p_n$, causing the
  unweighted objective to diverge from `(HDR)` even under injective `FH` aggregation
  (`exists_printedHDRAgg_prob_mismatch`).
* In `\label{dr_aggre:capacity2}` (`sec-application.tex` line 84, `arXiv:2207.14779v1`), the
  unrolled capacity sum ranges over $n' \in \mathcal{P}(n)$ (which includes $n$ by Section 2.1)
  rather than $\mathcal{P}(n) \setminus \{n\}$, omitting the one-leg modality delay of
  `\label{dr_node:capacity}` (`exists_printedHDRAgg_capacity_delay_invalid`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. One-Leg Delay Capacity Unrolling (`Section 4.2`) -/

namespace HDRProgram

section CapacityUnrolling

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}
  (H : HDRProgram N T nI nJ nL)

/-- Unrolled DC capacity $C_j + \sum_{n' \in \mathcal{P}(n) \setminus \{n\}} (K z_{n'})_j$ at node
`n`, reflecting the one-leg modality delay (`\label{dr_node:capacity}` and repaired
`\label{dr_aggre:capacity2}`). -/
def unrolledCapacityReal (zReal : N → Fin nL → ℝ) (n : N) (j : Fin nJ) : ℝ :=
  H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ zReal n') j

/-- Definitional unfolding of `unrolledCapacityReal`. -/
theorem unrolledCapacityReal_def (zReal : N → Fin nL → ℝ) (n : N) (j : Fin nJ) :
    H.unrolledCapacityReal zReal n j =
      H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ zReal n') j := by rfl

@[simp]
theorem unrolledCapacityReal_root (zReal : N → Fin nL → ℝ) (j : Fin nJ) :
    H.unrolledCapacityReal zReal T.root j = H.initCap j := by
  simp [unrolledCapacityReal_def]

/-- One-step recursion for `unrolledCapacityReal` along a non-root tree edge. -/
theorem unrolledCapacityReal_of_ne_root (zReal : N → Fin nL → ℝ) {n : N} (hn : n ≠ T.root)
    (j : Fin nJ) :
    H.unrolledCapacityReal zReal n j =
      H.unrolledCapacityReal zReal (T.parent n) j + (H.capInc *ᵥ zReal (T.parent n)) j := by
  simp only [unrolledCapacityReal_def]
  have herase : (T.pathNodes n).erase n = T.pathNodes (T.parent n) := by
    rw [Finset.erase_eq, T.pathNodes_parent_eq_sdiff hn]
  rw [herase, ← Finset.add_sum_erase _ _ (T.self_mem_pathNodes (T.parent n))]
  ring

/-- Nonnegativity of `unrolledCapacityReal` under nonnegative initial capacities, increments, and
modality entries. -/
theorem unrolledCapacityReal_nonneg (hCap : 0 ≤ H.initCap) (hInc : ∀ j ℓ, 0 ≤ H.capInc j ℓ)
    {zReal : N → Fin nL → ℝ} (hz : ∀ n ℓ, 0 ≤ zReal n ℓ) (n : N) (j : Fin nJ) :
    0 ≤ H.unrolledCapacityReal zReal n j := by
  rw [unrolledCapacityReal_def]
  refine add_nonneg (hCap j) (Finset.sum_nonneg fun n' _ ↦ ?_)
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hInc j ℓ) (hz n' ℓ)

/-- One-leg delay capacity unrolling: in any feasible `(HDR)` policy `pol`, the capacity state
`pol.xCap n j` equals $C_j + \sum_{n' \in \mathcal{P}(n) \setminus \{n\}} (K z_{n'})_j$ at every
node `n`. -/
theorem xCap_eq_unrolledCapacity {pol : HDRPolicy N nI nJ nL}
    (hfeas : H.IsHDRExtensiveFeasible pol) (n : N) (j : Fin nJ) :
    pol.xCap n j =
      H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ intVecToReal (pol.z n')) j := by
  suffices ∀ s : ℕ, ∀ m : N, (T.stage m).val = s →
      pol.xCap m j = H.unrolledCapacityReal (fun u ↦ intVecToReal (pol.z u)) m j from
    (this (T.stage n).val n rfl).trans (H.unrolledCapacityReal_def _ n j)
  obtain ⟨hroot, hnodes⟩ := (H.isHDRExtensiveFeasible_def pol).mp hfeas
  intro s
  induction s with
  | zero =>
    intro m hm
    rcases T.stage_val_eq_zero_iff.mp hm with rfl
    rw [H.unrolledCapacityReal_root]
    exact ((H.isHDRRootFeasible_def _ _ _ _ _ _).mp hroot).2.2.2.1 j
  | succ s ih =>
    intro m hm
    have hne : m ≠ T.root := fun hr ↦ by rw [hr, T.stage_root_val] at hm; omega
    have hpar_s : (T.stage (T.parent m)).val = s := by have := T.stage_parent m hne; omega
    rw [H.unrolledCapacityReal_of_ne_root _ hne, ← ih (T.parent m) hpar_s]
    exact ((H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes m hne)).2.2.2.1 j

end CapacityUnrolling

end HDRProgram

/-! ### 2. Reduced Aggregated Model `(HDR^A)` and Extensive Equivalence (`Section 4.2`) -/

/-- Reduced policy `(xInv, v, y, w, zA)` for the aggregated model `(HDR^A)` omitting `xCap`
(`sec-application.tex`, Section 4.2). -/
@[ext]
structure HDRAggPolicy (N : Type*) [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    (agg : StageAggregation T) (nI nJ nL : ℕ) where
  /-- Inventory state $x^I_{nj}$ at node `n` and DC `j`. -/
  xInv : N → Fin nJ → ℝ
  /-- Relief commodity production $v_{nj}$ at node `n` and DC `j`. -/
  v : N → Fin nJ → ℝ
  /-- Relief commodity shipment $y_{nij}$ at node `n` to shelter `i` from DC `j`. -/
  y : N → Matrix (Fin nI) (Fin nJ) ℝ
  /-- Unsatisfied demand $w_{ni}$ at node `n` and shelter `i`. -/
  w : N → Fin nI → ℝ
  /-- Aggregated binary modality state $z^A_{\phi_t(n)\ell} \in \{0, 1\}$. -/
  zA : agg.VarIdx → Fin nL → ℤ

namespace HDRProgram

section AggregatedHDR

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}
  (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)

/-- First-stage root and binary modality feasibility of repaired `(HDR^A)` (`\eqref{dr_aggre}`,
enforcing binary `z^A` at all nodes including the root and nonnegative unrolled capacities). -/
def IsRepairedHDRAggFirstStageFeasible (xInvR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
    (wR : Fin nI → ℝ) (zA : agg.VarIdx → Fin nL → ℤ) : Prop :=
  (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
    (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
    (∀ j, vR j ≤ H.initCap j) ∧
    (∀ j, 0 ≤ xInvR j) ∧ (∀ j, 0 ≤ vR j) ∧ (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) ∧
    (∀ n : N, ∑ ℓ, (zA (agg.phi n) ℓ : ℝ) ≤ 1) ∧
    (∀ n : N, n ≠ T.root → ∀ ℓ, zA (agg.phi (T.parent n)) ℓ ≤ zA (agg.phi n) ℓ) ∧
    (∀ n : N, Optimization.IsBinaryVec (intVecToReal (zA (agg.phi n))))

/-- Definitional unfolding of `IsRepairedHDRAggFirstStageFeasible`. -/
theorem isRepairedHDRAggFirstStageFeasible_def (xInvR vR : Fin nJ → ℝ)
    (yR : Matrix (Fin nI) (Fin nJ) ℝ) (wR : Fin nI → ℝ) (zA : agg.VarIdx → Fin nL → ℤ) :
    H.IsRepairedHDRAggFirstStageFeasible agg xInvR vR yR wR zA ↔
      (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
        (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
        (∀ j, vR j ≤ H.initCap j) ∧
        (∀ j, 0 ≤ xInvR j) ∧ (∀ j, 0 ≤ vR j) ∧ (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) ∧
        (∀ n : N, ∑ ℓ, (zA (agg.phi n) ℓ : ℝ) ≤ 1) ∧
        (∀ n : N, n ≠ T.root → ∀ ℓ, zA (agg.phi (T.parent n)) ℓ ≤ zA (agg.phi n) ℓ) ∧
        (∀ n : N, Optimization.IsBinaryVec (intVecToReal (zA (agg.phi n)))) := Iff.rfl

/-- Non-root node continuous feasibility of repaired `(HDR^A)` with one-leg delayed unrolled
capacity `\eqref{dr_aggre:capacity2}` over `(T.pathNodes n).erase n`. -/
def IsRepairedHDRAggNodeFeasible (n : N) (xInvPar : Fin nJ → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) (xInvN vN : Fin nJ → ℝ)
    (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) : Prop :=
  (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
    (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
    (∀ j, vN j ≤
      H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ zAReal (agg.phi n')) j) ∧
    (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j)

/-- Definitional unfolding of `IsRepairedHDRAggNodeFeasible`. -/
theorem isRepairedHDRAggNodeFeasible_def (n : N) (xInvPar : Fin nJ → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) (xInvN vN : Fin nJ → ℝ)
    (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) :
    H.IsRepairedHDRAggNodeFeasible agg n xInvPar zAReal xInvN vN yN wN ↔
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
        (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
        (∀ j, vN j ≤
          H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ zAReal (agg.phi n')) j) ∧
        (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) := Iff.rfl

/-- Extensive feasibility of a reduced policy `pol : HDRAggPolicy N agg nI nJ nL` for repaired
`(HDR^A)`. -/
def IsRepairedHDRAggFeasible (pol : HDRAggPolicy N agg nI nJ nL) : Prop :=
  H.IsRepairedHDRAggFirstStageFeasible agg (pol.xInv T.root) (pol.v T.root) (pol.y T.root)
      (pol.w T.root) pol.zA ∧
    ∀ n, n ≠ T.root →
      H.IsRepairedHDRAggNodeFeasible agg n (pol.xInv (T.parent n))
        (fun idx ↦ intVecToReal (pol.zA idx)) (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)

/-- Definitional unfolding of `IsRepairedHDRAggFeasible`. -/
theorem isRepairedHDRAggFeasible_def (pol : HDRAggPolicy N agg nI nJ nL) :
    H.IsRepairedHDRAggFeasible agg pol ↔
      H.IsRepairedHDRAggFirstStageFeasible agg (pol.xInv T.root) (pol.v T.root) (pol.y T.root)
          (pol.w T.root) pol.zA ∧
        ∀ n, n ≠ T.root →
          H.IsRepairedHDRAggNodeFeasible agg n (pol.xInv (T.parent n))
            (fun idx ↦ intVecToReal (pol.zA idx)) (pol.xInv n) (pol.v n) (pol.y n) (pol.w n) :=
  Iff.rfl

/-- Probability-weighted expected objective of repaired `(HDR^A)`. -/
def repairedHDRAggObj (pol : HDRAggPolicy N agg nI nJ nL) : ℝ :=
  (∑ n : N, T.prob n * H.hdrNodeContCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)) +
    ∑ n : N, T.prob n * ∑ ℓ, (pol.zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ

/-- Definitional unfolding of `repairedHDRAggObj`. -/
theorem repairedHDRAggObj_def (pol : HDRAggPolicy N agg nI nJ nL) :
    H.repairedHDRAggObj agg pol =
      (∑ n : N, T.prob n * H.hdrNodeContCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)) +
        ∑ n : N, T.prob n * ∑ ℓ, (pol.zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ := by rfl

/-- Extensive-form optimal value of repaired `(HDR^A)` in `EReal`. -/
noncomputable def repairedHDRAggExtensiveVal : EReal :=
  sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
    H.IsRepairedHDRAggFeasible agg pol ∧ val = (H.repairedHDRAggObj agg pol : EReal) }

/-- Definitional unfolding of `repairedHDRAggExtensiveVal`. -/
theorem repairedHDRAggExtensiveVal_def :
    H.repairedHDRAggExtensiveVal agg =
      sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
        H.IsRepairedHDRAggFeasible agg pol ∧ val = (H.repairedHDRAggObj agg pol : EReal) } := by rfl

/-- Lifts a reduced `HDRAggPolicy` to an `AggMSILPPolicy` for `H.toMSILP` by reconstructing
`xCap` via `unrolledCapacityReal`. -/
def toAggMSILPPolicy (pol : HDRAggPolicy N agg nI nJ nL) :
    AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL where
  x n := packHDRState (pol.xInv n)
    (H.unrolledCapacityReal (fun u ↦ intVecToReal (pol.zA (agg.phi u))) n)
  y n := packHDRLocal (pol.v n) (pol.y n) (pol.w n)
  zA := pol.zA

@[simp]
theorem toAggMSILPPolicy_x (pol : HDRAggPolicy N agg nI nJ nL) (n : N) :
    (H.toAggMSILPPolicy agg pol).x n = packHDRState (pol.xInv n)
      (H.unrolledCapacityReal (fun u ↦ intVecToReal (pol.zA (agg.phi u))) n) := by rfl

@[simp]
theorem toAggMSILPPolicy_y (pol : HDRAggPolicy N agg nI nJ nL) (n : N) :
    (H.toAggMSILPPolicy agg pol).y n = packHDRLocal (pol.v n) (pol.y n) (pol.w n) := by rfl

@[simp]
theorem toAggMSILPPolicy_zA (pol : HDRAggPolicy N agg nI nJ nL) :
    (H.toAggMSILPPolicy agg pol).zA = pol.zA := by rfl

end AggregatedHDR

section AggPolicyProjection

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Projects an `AggMSILPPolicy` for `H.toMSILP` down to a reduced `HDRAggPolicy`, dropping
`xCap`. -/
def ofAggMSILPPolicy (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) :
    HDRAggPolicy N agg nI nJ nL where
  xInv n := unpackHDRInv (pol.x n)
  v n := unpackHDRProd (pol.y n)
  y n := unpackHDRTrans (pol.y n)
  w n := unpackHDRShort (pol.y n)
  zA := pol.zA

@[simp]
theorem ofAggMSILPPolicy_xInv (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofAggMSILPPolicy agg pol).xInv n = unpackHDRInv (pol.x n) := by rfl

@[simp]
theorem ofAggMSILPPolicy_v (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofAggMSILPPolicy agg pol).v n = unpackHDRProd (pol.y n) := by rfl

@[simp]
theorem ofAggMSILPPolicy_y (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofAggMSILPPolicy agg pol).y n = unpackHDRTrans (pol.y n) := by rfl

@[simp]
theorem ofAggMSILPPolicy_w (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) (n : N) :
    (ofAggMSILPPolicy agg pol).w n = unpackHDRShort (pol.y n) := by rfl

@[simp]
theorem ofAggMSILPPolicy_zA (agg : StageAggregation T)
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) :
    (ofAggMSILPPolicy agg pol).zA = pol.zA := by rfl

end AggPolicyProjection

section AggregatedHDR

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}
  (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)

/-- Lifting a feasible reduced policy `pol : HDRAggPolicy` preserves feasibility in
`H.toMSILP.IsAggExtensiveFeasible`. -/
theorem isAggExtensiveFeasible_toAggMSILPPolicy {pol : HDRAggPolicy N agg nI nJ nL}
    (hfeas : H.IsRepairedHDRAggFeasible agg pol) :
    H.toMSILP.IsAggExtensiveFeasible agg (H.toAggMSILPPolicy agg pol) := by
  let polH : HDRPolicy N nI nJ nL :=
    { xInv := pol.xInv
      xCap := H.unrolledCapacityReal (fun u ↦ intVecToReal (pol.zA (agg.phi u)))
      v := pol.v, y := pol.y, w := pol.w, z := fun n ↦ pol.zA (agg.phi n) }
  have hto : (H.toAggMSILPPolicy agg pol).toMSILPPolicy = polH.toMSILPPolicy := by
    ext n <;> simp [AggMSILPPolicy.toMSILPPolicy_x, AggMSILPPolicy.toMSILPPolicy_y,
      AggMSILPPolicy.toMSILPPolicy_z, HDRPolicy.toMSILPPolicy_x, HDRPolicy.toMSILPPolicy_y,
      HDRPolicy.toMSILPPolicy_z, polH]
  rw [MSILP.isAggExtensiveFeasible_iff_toMSILPPolicy, hto, ← H.isHDRExtensiveFeasible_iff_toMSILP,
    H.isHDRExtensiveFeasible_def]
  obtain ⟨hfs, hnodes⟩ := (H.isRepairedHDRAggFeasible_def agg pol).mp hfeas
  obtain ⟨hdR, hiR, hpR, hxIR, hvR, hwR, hyR, hzSum, hzMon, hzBin⟩ :=
    (H.isRepairedHDRAggFirstStageFeasible_def agg _ _ _ _ _).mp hfs
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [H.isHDRRootFeasible_def]
    have hcapR : ∀ j, polH.xCap T.root j = H.initCap j := fun j ↦
      H.unrolledCapacityReal_root _ j
    refine ⟨hdR, hiR, fun j ↦ by rw [hcapR j]; exact hpR j, hcapR, hzSum T.root, hxIR,
      fun j ↦ by rw [hcapR j]; exact (hvR j).trans (hpR j), hvR, hwR, hyR, hzBin T.root⟩
  · obtain ⟨hdN, hiN, hpN, hxIN, hvN, hwN, hyN⟩ :=
      (H.isRepairedHDRAggNodeFeasible_def agg n _ _ _ _ _ _).mp (hnodes n hn)
    rw [H.isHDRNodeFeasible_def]
    have hcapN : ∀ j, polH.xCap n j =
        H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
          (H.capInc *ᵥ intVecToReal (pol.zA (agg.phi n'))) j :=
      fun j ↦ H.unrolledCapacityReal_def _ n j
    refine ⟨hdN, hiN, fun j ↦ by rw [hcapN j]; exact hpN j,
      fun j ↦ H.unrolledCapacityReal_of_ne_root _ hn j, hzSum n, hzMon n hn, hxIN,
      fun j ↦ by rw [hcapN j]; exact (hvN j).trans (hpN j), hvN, hwN, hyN, hzBin n⟩

/-- Projecting a feasible aggregated policy `pol` for `H.toMSILP` yields a feasible reduced
policy for repaired `(HDR^A)`. -/
theorem isRepairedHDRAggFeasible_ofAggMSILPPolicy
    {pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL}
    (hfeas : H.toMSILP.IsAggExtensiveFeasible agg pol) :
    H.IsRepairedHDRAggFeasible agg (ofAggMSILPPolicy agg pol) := by
  have hfeasH : H.IsHDRExtensiveFeasible (HDRPolicy.ofMSILPPolicy pol.toMSILPPolicy) := by
    rw [H.isHDRExtensiveFeasible_iff_toMSILP, HDRPolicy.toMSILPPolicy_ofMSILPPolicy,
      ← MSILP.isAggExtensiveFeasible_iff_toMSILPPolicy]
    exact hfeas
  have hxCap := fun n j ↦ H.xCap_eq_unrolledCapacity hfeasH n j
  obtain ⟨hroot, hnodes⟩ := (H.isHDRExtensiveFeasible_def _).mp hfeasH
  obtain ⟨hdR, hiR, hpR, hcR, hzSumR, hxIR, _, hvR, hwR, hyR, hzBinR⟩ :=
    (H.isHDRRootFeasible_def _ _ _ _ _ _).mp hroot
  simp only [HDRPolicy.ofMSILPPolicy_xInv, HDRPolicy.ofMSILPPolicy_xCap, HDRPolicy.ofMSILPPolicy_v,
    HDRPolicy.ofMSILPPolicy_y, HDRPolicy.ofMSILPPolicy_w, HDRPolicy.ofMSILPPolicy_z,
    AggMSILPPolicy.toMSILPPolicy_x, AggMSILPPolicy.toMSILPPolicy_y,
    AggMSILPPolicy.toMSILPPolicy_z] at hdR hiR hpR hcR hzSumR hxIR hvR hwR hyR hzBinR hxCap
  rw [H.isRepairedHDRAggFeasible_def]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [H.isRepairedHDRAggFirstStageFeasible_def]
    simp only [ofAggMSILPPolicy_xInv, ofAggMSILPPolicy_v, ofAggMSILPPolicy_y, ofAggMSILPPolicy_w,
      ofAggMSILPPolicy_zA]
    refine ⟨hdR, hiR, fun j ↦ by simpa [hcR j] using hpR j, hxIR, hvR, hwR, hyR, fun n ↦ ?_,
      fun n hn ↦ ?_, fun n ↦ ?_⟩
    · by_cases hn : n = T.root
      · subst hn; exact hzSumR
      · obtain ⟨_, _, _, _, hzSumN, _⟩ :=
          (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes n hn)
        simpa [HDRPolicy.ofMSILPPolicy_z, AggMSILPPolicy.toMSILPPolicy_z] using hzSumN
    · obtain ⟨_, _, _, _, _, hzMonN, _⟩ :=
        (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes n hn)
      simpa [HDRPolicy.ofMSILPPolicy_z, AggMSILPPolicy.toMSILPPolicy_z] using hzMonN
    · by_cases hn : n = T.root
      · subst hn; exact hzBinR
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hzBinN⟩ :=
          (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes n hn)
        simpa [HDRPolicy.ofMSILPPolicy_z, AggMSILPPolicy.toMSILPPolicy_z] using hzBinN
  · obtain ⟨hdN, hiN, hpN, _, _, _, hxIN, _, hvN, hwN, hyN, _⟩ :=
      (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes n hn)
    simp only [HDRPolicy.ofMSILPPolicy_xInv, HDRPolicy.ofMSILPPolicy_xCap,
      HDRPolicy.ofMSILPPolicy_v, HDRPolicy.ofMSILPPolicy_y, HDRPolicy.ofMSILPPolicy_w,
      AggMSILPPolicy.toMSILPPolicy_x, AggMSILPPolicy.toMSILPPolicy_y] at hdN hiN hpN hxIN hvN hwN
    simp only [HDRPolicy.ofMSILPPolicy_y, AggMSILPPolicy.toMSILPPolicy_y] at hyN
    rw [H.isRepairedHDRAggNodeFeasible_def]
    simp only [ofAggMSILPPolicy_xInv, ofAggMSILPPolicy_v, ofAggMSILPPolicy_y, ofAggMSILPPolicy_w,
      ofAggMSILPPolicy_zA]
    refine ⟨hdN, hiN, fun j ↦ ?_, hxIN, hvN, hwN, hyN⟩
    have hj := hpN j
    rw [hxCap n j] at hj
    exact hj

/-- Objective preservation under `toAggMSILPPolicy`. -/
theorem aggExtensiveObj_toAggMSILPPolicy (pol : HDRAggPolicy N agg nI nJ nL) :
    H.toMSILP.aggExtensiveObj agg (H.toAggMSILPPolicy agg pol) = H.repairedHDRAggObj agg pol := by
  rw [MSILP.aggExtensiveObj_def, H.repairedHDRAggObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hst := H.hdrNodeStageCost_eq_toMSILP n (pol.xInv n)
    (H.unrolledCapacityReal (fun u ↦ intVecToReal (pol.zA (agg.phi u))) n)
    (pol.v n) (pol.y n) (pol.w n) (pol.zA (agg.phi n))
  simp only [toAggMSILPPolicy_x, toAggMSILPPolicy_y, toAggMSILPPolicy_zA]
  rw [← hst, H.hdrNodeStageCost_def, mul_add]

/-- Objective preservation under `ofAggMSILPPolicy`. -/
theorem repairedHDRAggObj_ofAggMSILPPolicy
    (pol : AggMSILPPolicy N agg (2 * nJ) (nJ + nI * nJ + nI) nL) :
    H.repairedHDRAggObj agg (ofAggMSILPPolicy agg pol) = H.toMSILP.aggExtensiveObj agg pol := by
  rw [H.repairedHDRAggObj_def, MSILP.aggExtensiveObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hst := H.hdrNodeStageCost_eq_toMSILP n (unpackHDRInv (pol.x n)) (unpackHDRCap (pol.x n))
    (unpackHDRProd (pol.y n)) (unpackHDRTrans (pol.y n)) (unpackHDRShort (pol.y n))
    (pol.zA (agg.phi n))
  rw [packHDRState_unpack, packHDRLocal_unpack] at hst
  simp only [ofAggMSILPPolicy_xInv, ofAggMSILPPolicy_v, ofAggMSILPPolicy_y, ofAggMSILPPolicy_w,
    ofAggMSILPPolicy_zA]
  rw [← mul_add, ← H.hdrNodeStageCost_def, hst]

/-- Exact extensive-form optimal value equivalence between repaired `(HDR^A)` and
`H.toMSILP.aggExtensiveVal agg`. -/
theorem repairedHDRAggExtensiveVal_eq_aggExtensiveVal :
    H.repairedHDRAggExtensiveVal agg = H.toMSILP.aggExtensiveVal agg := by
  rw [H.repairedHDRAggExtensiveVal_def, MSILP.aggExtensiveVal_def]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨pol, hf, hv⟩ ↦ ⟨H.toAggMSILPPolicy agg pol,
      H.isAggExtensiveFeasible_toAggMSILPPolicy agg hf,
      hv.trans (congrArg Real.toEReal (H.aggExtensiveObj_toAggMSILPPolicy agg pol).symm)⟩,
    fun ⟨polM, hf, hv⟩ ↦ ⟨ofAggMSILPPolicy agg polM,
      H.isRepairedHDRAggFeasible_ofAggMSILPPolicy agg hf,
      hv.trans (congrArg Real.toEReal (H.repairedHDRAggObj_ofAggMSILPPolicy agg polM).symm)⟩⟩

end AggregatedHDR

/-- Nested Bellman cost-to-go $Q^A_n(x^I_{a(n)}, z^A)$ of repaired `(HDR^A)` (`sec-application.tex`,
lines 82–86). -/
noncomputable def repairedHDRAggCostToGo {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) (n : N) (xInvPar : Fin nJ → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) : EReal :=
  sInf { val : EReal | ∃ (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
      (wN : Fin nI → ℝ),
    H.IsRepairedHDRAggNodeFeasible agg n xInvPar zAReal xInvN vN yN wN ∧
    val = upperAdd (H.hdrNodeContCost n xInvN vN yN wN : EReal)
      (upperSum (T.children n).attach (fun ⟨n', hn'⟩ ↦
        have : T.horizon - 1 - (T.stage n').val < T.horizon - 1 - (T.stage n).val := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        (T.transProb n n' : EReal) * H.repairedHDRAggCostToGo agg n' xInvN zAReal)) }
termination_by T.horizon - 1 - (T.stage n).val

/-- Bellman recursion equation for `repairedHDRAggCostToGo`. -/
theorem repairedHDRAggCostToGo_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N)
    (xInvPar : Fin nJ → ℝ) (zAReal : agg.VarIdx → Fin nL → ℝ) :
    H.repairedHDRAggCostToGo agg n xInvPar zAReal =
      sInf { val : EReal | ∃ (xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
          (wN : Fin nI → ℝ),
        H.IsRepairedHDRAggNodeFeasible agg n xInvPar zAReal xInvN vN yN wN ∧
        val = upperAdd (H.hdrNodeContCost n xInvN vN yN wN : EReal)
          (upperSum (T.children n) (fun n' ↦
            (T.transProb n n' : EReal) * H.repairedHDRAggCostToGo agg n' xInvN zAReal)) } := by
  rw [repairedHDRAggCostToGo]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun xInvN ↦ exists_congr fun vN ↦ exists_congr fun yN ↦
    exists_congr fun wN ↦ and_congr_right fun _ ↦ ?_
  rw [upperSum_attach (s := T.children n)
    (f := fun n' ↦ (T.transProb n n' : EReal) * H.repairedHDRAggCostToGo agg n' xInvN zAReal)]

/-- Nested Bellman root value of repaired `(HDR^A)`. -/
noncomputable def repairedHDRAggVal {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) : EReal :=
  sInf { val : EReal | ∃ (xInvR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
      (wR : Fin nI → ℝ) (zA : agg.VarIdx → Fin nL → ℤ),
    H.IsRepairedHDRAggFirstStageFeasible agg xInvR vR yR wR zA ∧
    val = upperAdd
      (((∑ n : N, T.prob n * ∑ ℓ, (zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ) +
        H.hdrNodeContCost T.root xInvR vR yR wR : ℝ) : EReal)
      (upperSum (T.children T.root) (fun n ↦
        (T.transProb T.root n : EReal) *
          H.repairedHDRAggCostToGo agg n xInvR (fun idx ↦ intVecToReal (zA idx)))) }

/-- Definitional unfolding of `repairedHDRAggVal`. -/
theorem repairedHDRAggVal_def {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    H.repairedHDRAggVal agg =
      sInf { val : EReal | ∃ (xInvR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ)
          (wR : Fin nI → ℝ) (zA : agg.VarIdx → Fin nL → ℤ),
        H.IsRepairedHDRAggFirstStageFeasible agg xInvR vR yR wR zA ∧
        val = upperAdd
          (((∑ n : N, T.prob n * ∑ ℓ, (zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ) +
            H.hdrNodeContCost T.root xInvR vR yR wR : ℝ) : EReal)
          (upperSum (T.children T.root) (fun n ↦
            (T.transProb T.root n : EReal) *
              H.repairedHDRAggCostToGo agg n xInvR (fun idx ↦ intVecToReal (zA idx)))) } := by rfl

/-! ### 3. Printed `(HDR^A)` Discrepancy Formulations and Counterexamples (`Section 4.2`) -/

section PrintedDiscrepancies

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}
  (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)

/-- Printed unweighted `(HDR^A)` objective (`\label{dr_aggre}`, `sec-application.tex` lines 69–70),
omitting unconditional node probabilities $p_n$ on the relocated modality-cost sum
$\sum_{n \in \mathcal{N}} \sum_{\ell \in \mathcal{L}} z^A_{\phi_t(n)\ell} c_\ell$. -/
def printedUnweightedHDRAggObj (pol : HDRAggPolicy N agg nI nJ nL) : ℝ :=
  (∑ n : N, T.prob n * H.hdrNodeContCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)) +
    ∑ n : N, ∑ ℓ, (pol.zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ

/-- Definitional unfolding of `printedUnweightedHDRAggObj`. -/
theorem printedUnweightedHDRAggObj_def (pol : HDRAggPolicy N agg nI nJ nL) :
    H.printedUnweightedHDRAggObj agg pol =
      (∑ n : N, T.prob n * H.hdrNodeContCost n (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)) +
        ∑ n : N, ∑ ℓ, (pol.zA (agg.phi n) ℓ : ℝ) * H.modCost ℓ := by rfl

/-- Optimal value of printed `(HDR^A)` with unweighted modality costs. -/
noncomputable def printedUnweightedHDRAggVal : EReal :=
  sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
    H.IsRepairedHDRAggFeasible agg pol ∧ val = (H.printedUnweightedHDRAggObj agg pol : EReal) }

/-- Definitional unfolding of `printedUnweightedHDRAggVal`. -/
theorem printedUnweightedHDRAggVal_def :
    H.printedUnweightedHDRAggVal agg =
      sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
        H.IsRepairedHDRAggFeasible agg pol ∧
          val = (H.printedUnweightedHDRAggObj agg pol : EReal) } := by rfl

/-- Printed zero-delay non-root node feasibility (`\label{dr_aggre:capacity2}`, line 84), summing
capacity increments over $n' \in \mathcal{P}(n)$ (including $n$) rather than
$\mathcal{P}(n) \setminus \{n\}$. -/
def IsPrintedZeroDelayHDRAggNodeFeasible (n : N) (xInvPar : Fin nJ → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) (xInvN vN : Fin nJ → ℝ)
    (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) : Prop :=
  (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
    (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
    (∀ j, vN j ≤
      H.initCap j + ∑ n' ∈ T.pathNodes n, (H.capInc *ᵥ zAReal (agg.phi n')) j) ∧
    (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j)

/-- Definitional unfolding of `IsPrintedZeroDelayHDRAggNodeFeasible`. -/
theorem isPrintedZeroDelayHDRAggNodeFeasible_def (n : N) (xInvPar : Fin nJ → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) (xInvN vN : Fin nJ → ℝ)
    (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ) :
    H.IsPrintedZeroDelayHDRAggNodeFeasible agg n xInvPar zAReal xInvN vN yN wN ↔
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
        (∀ j, xInvN j = xInvPar j - (∑ i, yN i j) + vN j) ∧
        (∀ j, vN j ≤
          H.initCap j + ∑ n' ∈ T.pathNodes n, (H.capInc *ᵥ zAReal (agg.phi n')) j) ∧
        (∀ j, 0 ≤ xInvN j) ∧ (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) :=
  Iff.rfl

/-- Extensive feasibility of printed zero-delay `(HDR^A)`. -/
def IsPrintedZeroDelayHDRAggFeasible (pol : HDRAggPolicy N agg nI nJ nL) : Prop :=
  H.IsRepairedHDRAggFirstStageFeasible agg (pol.xInv T.root) (pol.v T.root) (pol.y T.root)
      (pol.w T.root) pol.zA ∧
    ∀ n, n ≠ T.root →
      H.IsPrintedZeroDelayHDRAggNodeFeasible agg n (pol.xInv (T.parent n))
        (fun idx ↦ intVecToReal (pol.zA idx)) (pol.xInv n) (pol.v n) (pol.y n) (pol.w n)

/-- Definitional unfolding of `IsPrintedZeroDelayHDRAggFeasible`. -/
theorem isPrintedZeroDelayHDRAggFeasible_def (pol : HDRAggPolicy N agg nI nJ nL) :
    H.IsPrintedZeroDelayHDRAggFeasible agg pol ↔
      H.IsRepairedHDRAggFirstStageFeasible agg (pol.xInv T.root) (pol.v T.root) (pol.y T.root)
          (pol.w T.root) pol.zA ∧
        ∀ n, n ≠ T.root →
          H.IsPrintedZeroDelayHDRAggNodeFeasible agg n (pol.xInv (T.parent n))
            (fun idx ↦ intVecToReal (pol.zA idx)) (pol.xInv n) (pol.v n) (pol.y n) (pol.w n) :=
  Iff.rfl

/-- Optimal value of printed zero-delay `(HDR^A)` (with probability-weighted objective). -/
noncomputable def printedZeroDelayHDRAggVal : EReal :=
  sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
    H.IsPrintedZeroDelayHDRAggFeasible agg pol ∧ val = (H.repairedHDRAggObj agg pol : EReal) }

/-- Definitional unfolding of `printedZeroDelayHDRAggVal`. -/
theorem printedZeroDelayHDRAggVal_def :
    H.printedZeroDelayHDRAggVal agg =
      sInf { val : EReal | ∃ pol : HDRAggPolicy N agg nI nJ nL,
        H.IsPrintedZeroDelayHDRAggFeasible agg pol ∧
          val = (H.repairedHDRAggObj agg pol : EReal) } := by rfl

end PrintedDiscrepancies

end HDRProgram

private lemma twoStage_pathNodes_1 : twoStageMarkovTree.tree.pathNodes 1 = {0, 1} := by
  ext u
  rw [ScenarioTree.mem_pathNodes]
  fin_cases u
  · simp [ScenarioTree.ancAt_def]
  · simp [ScenarioTree.ancAt_def]
  · simp [ScenarioTree.ancAt_def]

private lemma twoStage_pathNodes_2 : twoStageMarkovTree.tree.pathNodes 2 = {0, 2} := by
  ext u
  rw [ScenarioTree.mem_pathNodes]
  fin_cases u
  · simp [ScenarioTree.ancAt_def]
  · simp [ScenarioTree.ancAt_def]
  · simp [ScenarioTree.ancAt_def]

/-- Counterexample for `\label{dr_aggre}` (`sec-application.tex` lines 69–70): omitting node
probabilities $p_n$ in the relocated modality-cost sum makes `printedUnweightedHDRAggVal` strictly
larger than `hdrNestedRootVal` on a nonnegative 2-stage `MarkovScenarioTree` `(HDR)` instance even
under injective `FH` aggregation. -/
theorem exists_printedHDRAgg_prob_mismatch :
    ∃ H : HDRProgram (Fin 3) twoStageMarkovTree.tree 1 1 1,
      0 ≤ H.initCap ∧ 0 ≤ H.initInv ∧ (∀ j ℓ, 0 ≤ H.capInc j ℓ) ∧ (∀ n i, 0 ≤ H.demand n i) ∧
      0 ≤ H.invCost ∧ 0 ≤ H.modCost ∧ 0 ≤ H.shortageCost ∧
      (∀ n, 0 ≤ H.prodCost n) ∧ (∀ n i j, 0 ≤ H.transCost n i j) ∧
      H.hdrNestedRootVal < H.printedUnweightedHDRAggVal twoStageMarkovTree.fhAgg := by
  let M := twoStageMarkovTree
  let H : HDRProgram (Fin 3) M.tree 1 1 1 :=
    { initCap := 0, initInv := 0, invCost := 0, modCost := fun _ ↦ 1, shortageCost := fun _ ↦ 10
      capInc := Matrix.of fun _ _ ↦ 1, demand := fun n _ ↦ if n = 0 then 0 else 1
      prodCost := 0, transCost := 0 }
  refine ⟨H, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [H],
    fun n _ ↦ by fin_cases n <;> norm_num [H], fun _ ↦ le_rfl, fun _ ↦ by norm_num [H],
    fun _ ↦ by norm_num [H], fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
  have hHDR_le : H.hdrNestedRootVal ≤ (2 : EReal) := by
    rw [H.hdrNestedRootVal_eq_hdrExtensiveVal, H.hdrExtensiveVal_def]
    let pol : HDRPolicy (Fin 3) 1 1 1 :=
      { xInv := 0, xCap := fun n _ ↦ if n = 0 then 0 else 1
        v := fun n _ ↦ if n = 0 then 0 else 1
        y := fun n _ _ ↦ if n = 0 then 0 else 1
        w := 0, z := fun _ _ ↦ 1 }
    refine sInf_le ⟨pol, ?_, ?_⟩
    · rw [H.isHDRExtensiveFeasible_def]
      refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [H.isHDRRootFeasible_def]
        exact ⟨fun i ↦ by fin_cases i; norm_num [H, pol, M],
          fun j ↦ by fin_cases j; norm_num [H, pol, M],
          fun j ↦ by fin_cases j; norm_num [pol, M],
          fun j ↦ by fin_cases j; norm_num [H, pol, M],
          by norm_num [pol], fun _ ↦ le_rfl, fun _ ↦ by norm_num [pol, M],
          fun _ ↦ by norm_num [pol, M], fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [pol, M],
          fun _ ↦ by simp [pol, intVecToReal_apply]⟩
      · rw [H.isHDRNodeFeasible_def]
        have hn0 : n ≠ 0 := hn
        refine ⟨fun i ↦ by fin_cases i; simp [H, pol, hn0],
          fun j ↦ by fin_cases j; simp [pol, hn0],
          fun j ↦ by fin_cases j; simp [pol, hn0],
          fun j ↦ by fin_cases j; simp [H, pol, M, hn0, Matrix.mulVec, dotProduct],
          by norm_num [pol], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
          fun _ ↦ by simp [pol, hn0], fun _ ↦ by simp [pol, hn0], fun _ ↦ le_rfl,
          fun _ _ ↦ by simp [pol, hn0], fun _ ↦ by simp [pol, intVecToReal_apply]⟩
    · have hobj : H.hdrExtensiveObj pol = 2 := by
        rw [H.hdrExtensiveObj_def, Fin.sum_univ_three]
        simp only [H.hdrNodeStageCost_def, H.hdrNodeContCost_def, Fin.sum_univ_one]
        norm_num [H, pol, M]
      rw [hobj]; rfl
  have hPrint_ge : (3 : EReal) ≤ H.printedUnweightedHDRAggVal M.fhAgg := by
    rw [H.printedUnweightedHDRAggVal_def]
    refine le_sInf ?_; rintro _ ⟨pol, hf, rfl⟩
    obtain ⟨hfs, hnodes⟩ := (H.isRepairedHDRAggFeasible_def M.fhAgg pol).mp hf
    obtain ⟨_, hi0, hp0, hx0, hv0, hw0, hy0, _, hzMon, hzBin⟩ :=
      (H.isRepairedHDRAggFirstStageFeasible_def M.fhAgg _ _ _ _ _).mp hfs
    have hbin0 := (Optimization.isBinary_iff _).mp (hzBin 0 0)
    simp only [intVecToReal_apply] at hbin0
    have hz0_cases : pol.zA (M.fhAgg.phi 0) 0 = 0 ∨ pol.zA (M.fhAgg.phi 0) 0 = 1 := by
      rcases hbin0 with h0 | h1
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast h1)
    have hobj_ge : (3 : ℝ) ≤ H.printedUnweightedHDRAggObj M.fhAgg pol := by
      rw [H.printedUnweightedHDRAggObj_def, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [H.hdrNodeContCost_def, Fin.sum_univ_one]
      have hpath1 : (M.tree.pathNodes 1).erase 1 = {0} := by
        rw [twoStage_pathNodes_1]; decide
      have hpath2 : (M.tree.pathNodes 2).erase 2 = {0} := by
        rw [twoStage_pathNodes_2]; decide
      rcases hz0_cases with hz0 | hz0
      · obtain ⟨hd1f, hi1f, _, _, _, hw1f, _⟩ :=
          (H.isRepairedHDRAggNodeFeasible_def M.fhAgg 1 _ _ _ _ _ _).mp (hnodes 1 (by decide))
        obtain ⟨hd2f, hi2f, _, _, _, hw2f, _⟩ :=
          (H.isRepairedHDRAggNodeFeasible_def M.fhAgg 2 _ _ _ _ _ _).mp (hnodes 2 (by decide))
        have hp1 := ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 1 _ _ _ _ _ _).mp
          (hnodes 1 (by decide))).2.2.1 0
        have hp2 := ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 2 _ _ _ _ _ _).mp
          (hnodes 2 (by decide))).2.2.1 0
        have hd1 := hd1f 0; have hi1 := hi1f 0; have hw1 := hw1f 0
        have hd2 := hd2f 0; have hi2 := hi2f 0; have hw2 := hw2f 0
        have hi0' := hi0 0; have hp0' := hp0 0; have hy0' := hy0 0 0; have hw0' := hw0 0
        rw [hpath1, Finset.sum_singleton] at hp1
        rw [hpath2, Finset.sum_singleton] at hp2
        have hp0'' : pol.v 0 0 ≤ 0 := hp0'
        have hv1_le : pol.v 1 0 ≤ (pol.zA (M.fhAgg.phi 0) 0 : ℝ) := by
          simpa [H, M, Matrix.mulVec, dotProduct, intVecToReal_apply] using hp1
        have hv2_le : pol.v 2 0 ≤ (pol.zA (M.fhAgg.phi 0) 0 : ℝ) := by
          simpa [H, M, Matrix.mulVec, dotProduct, intVecToReal_apply] using hp2
        have hz0_r : (pol.zA (M.fhAgg.phi 0) 0 : ℝ) = 0 := by exact_mod_cast hz0
        rw [hz0_r] at hv1_le hv2_le
        have hx0_le : pol.xInv 0 0 ≤ 0 := by
          have h0 : pol.xInv 0 0 = -pol.y 0 0 0 + pol.v 0 0 := by
            simpa [H, M, twoStageMarkovTree_tree, twoStageTree_root] using hi0'
          have hy0_nn : 0 ≤ pol.y 0 0 0 := hy0'
          linarith
        have hx1 :=
          ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 1 _ _ _ _ _ _).mp
            (hnodes 1 (by decide))).2.2.2.1 0
        have hx2 :=
          ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 2 _ _ _ _ _ _).mp
            (hnodes 2 (by decide))).2.2.2.1 0
        have hw1_ge : 1 ≤ pol.w 1 0 := by
          have hd1' : 1 ≤ pol.y 1 0 0 + pol.w 1 0 := by simpa [H] using hd1
          have hi1' : pol.xInv 1 0 = pol.xInv 0 0 - pol.y 1 0 0 + pol.v 1 0 := by
            simpa [M, twoStageMarkovTree_tree, twoStageTree_parent] using hi1
          linarith
        have hw2_ge : 1 ≤ pol.w 2 0 := by
          have hd2' : 1 ≤ pol.y 2 0 0 + pol.w 2 0 := by simpa [H] using hd2
          have hi2' : pol.xInv 2 0 = pol.xInv 0 0 - pol.y 2 0 0 + pol.v 2 0 := by
            simpa [M, twoStageMarkovTree_tree, twoStageTree_parent] using hi2
          linarith
        have hz1_nn : (0 : ℝ) ≤ (pol.zA (M.fhAgg.phi 1) 0 : ℝ) := by
          have := (hzBin 1 0).nonneg; simpa [intVecToReal_apply] using this
        have hz2_nn : (0 : ℝ) ≤ (pol.zA (M.fhAgg.phi 2) 0 : ℝ) := by
          have := (hzBin 2 0).nonneg; simpa [intVecToReal_apply] using this
        have hw0_nn : 0 ≤ pol.w 0 0 := hw0'
        have hpr0 : M.tree.prob 0 = 1 := rfl
        have hpr1 : M.tree.prob 1 = 1 / 2 := rfl
        have hpr2 : M.tree.prob 2 = 1 / 2 := rfl
        have hinv : ∀ j, H.invCost j = 0 := fun _ ↦ rfl
        have hprod : ∀ n j, H.prodCost n j = 0 := fun _ _ ↦ rfl
        have htrans : ∀ n i j, H.transCost n i j = 0 := fun _ _ _ ↦ rfl
        have hshort : H.shortageCost 0 = 10 := rfl
        have hmod : H.modCost 0 = 1 := rfl
        simp only [hpr0, hpr1, hpr2, hinv, hprod, htrans, hshort, hmod, zero_mul, zero_add,
          mul_one, one_mul]
        linarith
      · have hz0_r : (pol.zA (M.fhAgg.phi 0) 0 : ℝ) = 1 := by exact_mod_cast hz0
        have hz1 : (1 : ℝ) ≤ (pol.zA (M.fhAgg.phi 1) 0 : ℝ) := by
          have := hzMon 1 (by decide) 0
          have hpar : M.tree.parent 1 = 0 := rfl
          rw [hpar, hz0] at this; exact_mod_cast this
        have hz2 : (1 : ℝ) ≤ (pol.zA (M.fhAgg.phi 2) 0 : ℝ) := by
          have := hzMon 2 (by decide) 0
          have hpar : M.tree.parent 2 = 0 := rfl
          rw [hpar, hz0] at this; exact_mod_cast this
        have hw0' : 0 ≤ pol.w 0 0 := hw0 0
        have hw1' : 0 ≤ pol.w 1 0 :=
          ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 1 _ _ _ _ _ _).mp
            (hnodes 1 (by decide))).2.2.2.2.2.1 0
        have hw2' : 0 ≤ pol.w 2 0 :=
          ((H.isRepairedHDRAggNodeFeasible_def M.fhAgg 2 _ _ _ _ _ _).mp
            (hnodes 2 (by decide))).2.2.2.2.2.1 0
        have hpr0 : M.tree.prob 0 = 1 := rfl
        have hpr1 : M.tree.prob 1 = 1 / 2 := rfl
        have hpr2 : M.tree.prob 2 = 1 / 2 := rfl
        have hinv : ∀ j, H.invCost j = 0 := fun _ ↦ rfl
        have hprod : ∀ n j, H.prodCost n j = 0 := fun _ _ ↦ rfl
        have htrans : ∀ n i j, H.transCost n i j = 0 := fun _ _ _ ↦ rfl
        have hshort : H.shortageCost 0 = 10 := rfl
        have hmod : H.modCost 0 = 1 := rfl
        simp only [hpr0, hpr1, hpr2, hinv, hprod, htrans, hshort, hmod, zero_mul, zero_add,
          mul_one, one_mul]
        linarith
    exact EReal.coe_le_coe_iff.mpr hobj_ge
  exact lt_of_le_of_lt hHDR_le
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hPrint_ge)

/-- Counterexample for `\label{dr_aggre:capacity2}` (`sec-application.tex` line 84): summing
capacity increments over $\mathcal{P}(n)$ instead of $\mathcal{P}(n) \setminus \{n\}$ allows a
stage-2 modality activation to expand stage-2 capacity immediately without the one-leg delay of
`\label{dr_node:capacity}`, yielding `printedZeroDelayHDRAggVal < hdrNestedRootVal` on a
nonnegative 2-stage `MarkovScenarioTree` `(HDR)` instance even under `FH` aggregation. -/
theorem exists_printedHDRAgg_capacity_delay_invalid :
    ∃ H : HDRProgram (Fin 3) twoStageMarkovTree.tree 1 1 1,
      0 ≤ H.initCap ∧ 0 ≤ H.initInv ∧ (∀ j ℓ, 0 ≤ H.capInc j ℓ) ∧ (∀ n i, 0 ≤ H.demand n i) ∧
      0 ≤ H.invCost ∧ 0 ≤ H.modCost ∧ 0 ≤ H.shortageCost ∧
      (∀ n, 0 ≤ H.prodCost n) ∧ (∀ n i j, 0 ≤ H.transCost n i j) ∧
      H.printedZeroDelayHDRAggVal twoStageMarkovTree.fhAgg < H.hdrNestedRootVal := by
  let M := twoStageMarkovTree
  let H : HDRProgram (Fin 3) M.tree 1 1 1 :=
    { initCap := 0, initInv := 0, invCost := 0, modCost := fun _ ↦ 2, shortageCost := fun _ ↦ 10
      capInc := Matrix.of fun _ _ ↦ 1, demand := fun n _ ↦ if n = 0 then 0 else 1
      prodCost := 0, transCost := 0 }
  refine ⟨H, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [H],
    fun n _ ↦ by fin_cases n <;> norm_num [H], fun _ ↦ le_rfl, fun _ ↦ by norm_num [H],
    fun _ ↦ by norm_num [H], fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
  have hZero_le : H.printedZeroDelayHDRAggVal M.fhAgg ≤ (2 : EReal) := by
    rw [H.printedZeroDelayHDRAggVal_def]
    classical
    let zA : M.fhAgg.VarIdx → Fin 1 → ℤ :=
      fun idx _ ↦ if idx = M.fhAgg.phi 0 then 0 else 1
    have hz0 : zA (M.fhAgg.phi 0) 0 = 0 := by simp [zA]
    have hz1 : zA (M.fhAgg.phi 1) 0 = 1 := by
      have hne : M.fhAgg.phi 1 ≠ M.fhAgg.phi 0 := fun h ↦ by
        have := M.fhAgg_phi_injective h; norm_num at this
      simp [zA, hne]
    have hz2 : zA (M.fhAgg.phi 2) 0 = 1 := by
      have hne : M.fhAgg.phi 2 ≠ M.fhAgg.phi 0 := fun h ↦ by
        have := M.fhAgg_phi_injective h; norm_num at this
      simp [zA, hne]
    let pol : HDRAggPolicy (Fin 3) M.fhAgg 1 1 1 :=
      { xInv := 0, v := fun n _ ↦ if n = 0 then 0 else 1
        y := fun n _ _ ↦ if n = 0 then 0 else 1, w := 0, zA := zA }
    refine sInf_le ⟨pol, ?_, ?_⟩
    · rw [H.isPrintedZeroDelayHDRAggFeasible_def]
      refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [H.isRepairedHDRAggFirstStageFeasible_def]
        refine ⟨fun i ↦ by fin_cases i; norm_num [H, pol, M],
          fun j ↦ by fin_cases j; norm_num [H, pol, M],
          fun j ↦ by fin_cases j; norm_num [H, pol, M],
          fun _ ↦ le_rfl, fun _ ↦ by norm_num [pol, M], fun _ ↦ le_rfl,
          fun _ _ ↦ by norm_num [pol, M],
          fun n ↦ by fin_cases n <;> simp [pol, hz0, hz1, hz2],
          fun n hn ℓ ↦ ?_,
          fun n ℓ ↦ by fin_cases ℓ; fin_cases n <;> simp [pol, hz0, hz1, hz2, intVecToReal_apply]⟩
        fin_cases ℓ; fin_cases n
        · exact (hn rfl).elim
        · change zA (M.fhAgg.phi 0) 0 ≤ zA (M.fhAgg.phi 1) 0
          rw [hz0, hz1]; norm_num
        · change zA (M.fhAgg.phi 0) 0 ≤ zA (M.fhAgg.phi 2) 0
          rw [hz0, hz2]; norm_num
      · rw [H.isPrintedZeroDelayHDRAggNodeFeasible_def]
        have hn0 : n ≠ 0 := hn
        refine ⟨fun i ↦ by fin_cases i; simp [H, pol, hn0],
          fun j ↦ by fin_cases j; simp [pol, hn0], fun j ↦ ?_,
          fun _ ↦ le_rfl, fun _ ↦ by fin_cases n <;> norm_num [pol],
          fun _ ↦ le_rfl, fun _ _ ↦ by fin_cases n <;> norm_num [pol]⟩
        fin_cases j
        fin_cases n
        · exact (hn0 rfl).elim
        · change pol.v 1 0 ≤ H.initCap 0 +
            ∑ n' ∈ M.tree.pathNodes 1, (H.capInc *ᵥ intVecToReal (pol.zA (M.fhAgg.phi n'))) 0
          rw [twoStage_pathNodes_1, Finset.sum_pair (by decide)]
          simp [H, pol, Matrix.mulVec, dotProduct, intVecToReal_apply, hz0, hz1]
        · change pol.v 2 0 ≤ H.initCap 0 +
            ∑ n' ∈ M.tree.pathNodes 2, (H.capInc *ᵥ intVecToReal (pol.zA (M.fhAgg.phi n'))) 0
          rw [twoStage_pathNodes_2, Finset.sum_pair (by decide)]
          simp [H, pol, Matrix.mulVec, dotProduct, intVecToReal_apply, hz0, hz2]
    · have hobj : H.repairedHDRAggObj M.fhAgg pol = 2 := by
        rw [H.repairedHDRAggObj_def, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [H.hdrNodeContCost_def, Fin.sum_univ_one]
        norm_num [H, pol, M, hz0, hz1, hz2]
      rw [hobj]; rfl
  have hHDR_ge : (4 : EReal) ≤ H.hdrNestedRootVal := by
    rw [H.hdrNestedRootVal_eq_hdrExtensiveVal, H.hdrExtensiveVal_def]
    refine le_sInf ?_; rintro _ ⟨pol, hf, rfl⟩
    obtain ⟨hroot, hnodes⟩ := (H.isHDRExtensiveFeasible_def pol).mp hf
    obtain ⟨_, hi0, hp0, hc0, _, hx0, _, hv0, hw0, hy0, hzBin0⟩ :=
      (H.isHDRRootFeasible_def _ _ _ _ _ _).mp hroot
    obtain ⟨hd1f, hi1f, hp1f, hc1f, _, hzMon1f, hx1f, _, hv1f, hw1f, _, hzBin1⟩ :=
      (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes 1 (by decide))
    obtain ⟨hd2f, hi2f, hp2f, hc2f, _, hzMon2f, hx2f, _, hv2f, hw2f, _, hzBin2⟩ :=
      (H.isHDRNodeFeasible_def _ _ _ _ _ _ _ _ _ _).mp (hnodes 2 (by decide))
    have hbin0 := (Optimization.isBinary_iff _).mp (hzBin0 0)
    simp only [intVecToReal_apply] at hbin0
    have hz0_cases : pol.z 0 0 = 0 ∨ pol.z 0 0 = 1 := by
      rcases hbin0 with h0 | h1'
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast h1')
    have hobj : (4 : ℝ) ≤ H.hdrExtensiveObj pol := by
      rw [H.hdrExtensiveObj_def, Fin.sum_univ_three]
      simp only [H.hdrNodeStageCost_def, H.hdrNodeContCost_def, Fin.sum_univ_one]
      have hpr0 : M.tree.prob 0 = 1 := rfl
      have hpr1 : M.tree.prob 1 = 1 / 2 := rfl
      have hpr2 : M.tree.prob 2 = 1 / 2 := rfl
      have hinv : ∀ j, H.invCost j = 0 := fun _ ↦ rfl
      have hprod : ∀ n j, H.prodCost n j = 0 := fun _ _ ↦ rfl
      have htrans : ∀ n i j, H.transCost n i j = 0 := fun _ _ _ ↦ rfl
      have hshort : H.shortageCost 0 = 10 := rfl
      have hmod : H.modCost 0 = 2 := rfl
      have hw0' : 0 ≤ pol.w 0 0 := hw0 0
      have hw1' : 0 ≤ pol.w 1 0 := hw1f 0
      have hw2' : 0 ≤ pol.w 2 0 := hw2f 0
      simp only [hpr0, hpr1, hpr2, hinv, hprod, htrans, hshort, hmod, zero_mul, zero_add,
        one_mul]
      rcases hz0_cases with hz0 | hz0
      · have hz0_r : (pol.z 0 0 : ℝ) = 0 := by exact_mod_cast hz0
        have hz1_nn : (0 : ℝ) ≤ (pol.z 1 0 : ℝ) := by
          have := (hzBin1 0).nonneg; simpa [intVecToReal_apply] using this
        have hz2_nn : (0 : ℝ) ≤ (pol.z 2 0 : ℝ) := by
          have := (hzBin2 0).nonneg; simpa [intVecToReal_apply] using this
        have hc0' : pol.xCap 0 0 = 0 := hc0 0
        have hp0' : pol.v 0 0 ≤ pol.xCap 0 0 := hp0 0
        have hx0' : 0 ≤ pol.xInv 0 0 := hx0 0
        have hy0' : 0 ≤ pol.y 0 0 0 := hy0 0 0
        have hi0' : pol.xInv 0 0 = -pol.y 0 0 0 + pol.v 0 0 := by
          simpa [H, M, twoStageMarkovTree_tree, twoStageTree_root] using hi0 0
        have hc1' : pol.xCap 1 0 = pol.xCap 0 0 + (pol.z 0 0 : ℝ) := by
          simpa [H, M, Matrix.mulVec, dotProduct, intVecToReal_apply] using hc1f 0
        have hc2' : pol.xCap 2 0 = pol.xCap 0 0 + (pol.z 0 0 : ℝ) := by
          simpa [H, M, Matrix.mulVec, dotProduct, intVecToReal_apply] using hc2f 0
        have hp1' : pol.v 1 0 ≤ pol.xCap 1 0 := hp1f 0
        have hp2' : pol.v 2 0 ≤ pol.xCap 2 0 := hp2f 0
        have hd1' : 1 ≤ pol.y 1 0 0 + pol.w 1 0 := by simpa [H] using hd1f 0
        have hd2' : 1 ≤ pol.y 2 0 0 + pol.w 2 0 := by simpa [H] using hd2f 0
        have hi1' : pol.xInv 1 0 = pol.xInv 0 0 - pol.y 1 0 0 + pol.v 1 0 := by
          simpa [M, twoStageMarkovTree_tree, twoStageTree_parent] using hi1f 0
        have hi2' : pol.xInv 2 0 = pol.xInv 0 0 - pol.y 2 0 0 + pol.v 2 0 := by
          simpa [M, twoStageMarkovTree_tree, twoStageTree_parent] using hi2f 0
        have hx1' : 0 ≤ pol.xInv 1 0 := hx1f 0
        have hx2' : 0 ≤ pol.xInv 2 0 := hx2f 0
        linarith
      · have hz0_r : (pol.z 0 0 : ℝ) = 1 := by exact_mod_cast hz0
        have hz1_ge : (1 : ℝ) ≤ (pol.z 1 0 : ℝ) := by
          have := hzMon1f 0; rw [show M.tree.parent 1 = 0 from rfl, hz0] at this
          exact_mod_cast this
        have hz2_ge : (1 : ℝ) ≤ (pol.z 2 0 : ℝ) := by
          have := hzMon2f 0; rw [show M.tree.parent 2 = 0 from rfl, hz0] at this
          exact_mod_cast this
        linarith
    exact EReal.coe_le_coe_iff.mpr hobj
  exact lt_of_le_of_lt hZero_le
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hHDR_ge)

end Papers.arxiv_2207_14779
