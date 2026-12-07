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
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2207_14779.TwoStageLDR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hybrid MC-Aggregated Benders Decomposition for `2SLDR` (`Appendix A`)

This module formalizes Appendix A of Castro, Bodur, and Song (`arXiv:2207.14779v2`) under standard
Lean axioms:

1. **Stage/MC-state node partition and Farkas feasibility cuts** (`mcStageNodes`, `NonRootMCIdx`,
   `sum_nonRootMCIdx_mcStageNodes`, `MSILP.ldrNodeVal_eq_top_iff_exists_farkas_ray`,
   `MSILP.ldrNode_farkas_cut_valid`, `MSILP.ldrMCRecourseVal`).
2. **Repaired MC-aggregated Benders optimality cuts and printed-cut counterexample**
   (`ldrCutAlpha`, `ldrCutBeta`, `ldrCutGamma`, `ldrRepairedCut`, `isBendersCut_ldrRepairedCut`,
   `exists_tight_ldrRepairedCut_of_primalOptimal`, `printedAppendixALDRCut`,
   `exists_printedAppendixALDRCut_invalid`).
3. **Hybrid multi-cut Benders master problem and exactness** (`HybridBendersMasterFeasible`,
   `hybridBendersMasterObj`, `hybridBendersMasterVal`,
   `hybridBendersMasterVal_eq_bendersMasterLowerBound`, `hybridBendersMasterVal_le_true_obj`,
   `hybridBendersMasterVal_mono_cuts`, `hybridBenders_exact_of_tight_cuts`).

## Main declarations

* `Papers.arxiv_2207_14779.mcStageNodes`, `Papers.arxiv_2207_14779.NonRootMCIdx`,
  `Papers.arxiv_2207_14779.sum_nonRootMCIdx_mcStageNodes`.
* `Papers.arxiv_2207_14779.MSILP.ldrNodeVal_eq_top_iff_exists_farkas_ray`,
  `Papers.arxiv_2207_14779.MSILP.ldrMCRecourseVal`.
* `Papers.arxiv_2207_14779.ldrRepairedCut`,
  `Papers.arxiv_2207_14779.isBendersCut_ldrRepairedCut`,
  `Papers.arxiv_2207_14779.exists_tight_ldrRepairedCut_of_primalOptimal`,
  `Papers.arxiv_2207_14779.exists_printedAppendixALDRCut_invalid`.
* `Papers.arxiv_2207_14779.HybridBendersMasterFeasible`,
  `Papers.arxiv_2207_14779.hybridBendersMasterVal`,
  `Papers.arxiv_2207_14779.hybridBendersMasterVal_eq_bendersMasterLowerBound`,
  `Papers.arxiv_2207_14779.hybridBenders_exact_of_tight_cuts`.

## Source correspondence

* `\label{app:2sldr_benders}`, `\label{eq:ldr_benderscut}`
  (`sec-appendix.tex`, Appendix A of `arXiv:2207.14779v2`).

## Formalization Notes

* Appendix A (`sec-appendix.tex` lines 60–61, `arXiv:2207.14779v2`) omits $-C_n x_n(\mu)$,
  $-D_n z^A_{\phi_t(n)}$, and $\xi^{t(n)-1}_{a(n)}$ from the displayed Benders cut coefficients,
  failing `Optimization.IsBendersCut` (`exists_printedAppendixALDRCut_invalid`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Stage/MC-State Partition and Farkas Feasibility Cuts -/

/-- Set $\mathcal{N}_t(m)$ of scenario-tree nodes in stage/MC-state group `idx` (Appendix A). -/
noncomputable def mcStageNodes {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (idx : M.maAgg.VarIdx) : Finset N :=
  Finset.univ.filter (fun n ↦ M.maAgg.phi n = idx)

theorem mcStageNodes_def {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (idx : M.maAgg.VarIdx) :
    mcStageNodes M idx = Finset.univ.filter (fun n ↦ M.maAgg.phi n = idx) := rfl

@[simp, grind =]
theorem mem_mcStageNodes {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    {M : MarkovScenarioTree N s} {idx : M.maAgg.VarIdx} {n : N} :
    n ∈ mcStageNodes M idx ↔ M.maAgg.phi n = idx := by simp [mcStageNodes]

/-- Index type $\bigsqcup_{t=2}^T \mathcal{M}_t$ of non-initial stage/MC-state pairs $(t, m)$. -/
abbrev NonRootMCIdx {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) : Type :=
  {idx : M.maAgg.VarIdx // idx.1.val ≠ 0}

/-- Non-initial stage/MC-state node sets partition $\mathcal{N} \setminus \{\mathsf{r}\}$. -/
theorem sum_nonRootMCIdx_mcStageNodes {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    {β : Type*} [AddCommMonoid β] (M : MarkovScenarioTree N s) (f : N → β) :
    ∑ idx : NonRootMCIdx M, ∑ n ∈ mcStageNodes M idx.1, f n =
      ∑ n ∈ Finset.univ.erase M.tree.root, f n := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (NonRootMCIdx M))
      (fun idx : NonRootMCIdx M ↦ mcStageNodes M idx.1) := fun i₁ _ i₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Subtype.ext ((mem_mcStageNodes.mp h₁).symm.trans (mem_mcStageNodes.mp h₂)))
  have hunion : (Finset.univ : Finset (NonRootMCIdx M)).biUnion
      (fun idx : NonRootMCIdx M ↦ mcStageNodes M idx.1) = Finset.univ.erase M.tree.root := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_mcStageNodes,
      Finset.mem_erase]
    refine ⟨fun ⟨⟨_, hne0⟩, hEq⟩ ↦ ⟨fun hr ↦ ?_, trivial⟩,
      fun ⟨hn, _⟩ ↦ ⟨⟨M.maAgg.phi n, (M.tree.stage_pos_of_ne_root hn).ne'⟩, rfl⟩⟩
    dsimp only at hEq
    rw [← hEq, hr, StageAggregation.phi_fst, M.tree.stage_root] at hne0
    exact hne0 rfl
  rw [← Finset.sum_biUnion hdisj, hunion]

namespace MSILP

/-- Farkas feasibility cut characterization for `(P^L)` node subproblems via
`Matrix.exists_mulVec_le_iff_not_exists_dual` (`sec-appendix.tex`, Appendix A). -/
theorem ldrNodeVal_eq_top_iff_exists_farkas_ray {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T)
    {Param : Type*} (xOfμ : Param → N → Fin k → ℝ) (n : N) (μ : Param)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrNodeVal agg xOfμ n μ zAReal = ⊤ ↔
      ∃ w : Fin (P.mAll n) → ℝ, 0 ≤ w ∧ (P.E n)ᵀ *ᵥ w = 0 ∧
        0 < P.ldrNodeRHS agg xOfμ n μ zAReal ⬝ᵥ w := by
  have htop : P.ldrNodeVal agg xOfμ n μ zAReal = ⊤ ↔
      ¬ ∃ yNode : Fin r → ℝ, P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode := by
    refine ⟨fun htop ⟨yNode, hy⟩ ↦ ?_, fun hno ↦ ?_⟩
    · have hle : P.ldrNodeVal agg xOfμ n μ zAReal ≤ ((P.h n ⬝ᵥ yNode : ℝ) : EReal) := by
        rw [ldrNodeVal_def]; exact sInf_le ⟨P.h n ⬝ᵥ yNode, ⟨yNode, hy, rfl⟩, rfl⟩
      rw [htop] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    · rw [ldrNodeVal_def]
      have hemp : { val : ℝ | ∃ yNode : Fin r → ℝ,
          P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode ∧ val = P.h n ⬝ᵥ yNode } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨yNode, hy, _⟩ ↦ hno ⟨yNode, hy⟩
      rw [hemp, Set.image_empty, sInf_empty]
  have hprim : (∃ yNode : Fin r → ℝ, P.IsLDRNodeSubproblemFeasible agg xOfμ n μ zAReal yNode) ↔
      (∃ yNode : Fin r → ℝ, (-P.E n) *ᵥ yNode ≤ -P.ldrNodeRHS agg xOfμ n μ zAReal) := by
    refine exists_congr fun yNode ↦ ?_
    rw [isLDRNodeSubproblemFeasible_iff_isUnrestrictedIneqPrimalFeasible,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    simp only [Matrix.neg_mulVec, Pi.neg_apply]; constructor <;> intro h <;> linarith
  rw [htop, hprim, Matrix.exists_mulVec_le_iff_not_exists_dual, not_not]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero]
  · rw [dotProduct_neg, dotProduct_comm, neg_lt_zero]

/-- Any Farkas dual ray $w \ge 0$ with $E_n^\top w = 0$ defines a valid linear feasibility cut. -/
theorem ldrNode_farkas_cut_valid {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {k r ℓ : ℕ} (P : MSILP N T k r ℓ) (agg : StageAggregation T) {Param : Type*}
    (xOfμ : Param → N → Fin k → ℝ) (n : N) {w : Fin (P.mAll n) → ℝ} (hw : 0 ≤ w)
    (hEw : (P.E n)ᵀ *ᵥ w = 0) {μ : Param} {zAReal : agg.VarIdx → Fin ℓ → ℝ}
    (hfeas : P.ldrNodeVal agg xOfμ n μ zAReal ≠ ⊤) :
    P.ldrNodeRHS agg xOfμ n μ zAReal ⬝ᵥ w ≤ 0 := by
  by_contra hlt; push Not at hlt
  exact hfeas
    ((P.ldrNodeVal_eq_top_iff_exists_farkas_ray agg xOfμ n μ zAReal).mpr ⟨w, hw, hEw, hlt⟩)

/-- Aggregated recourse value $\hat{Q}^L_{t,m}(\mu, z^A) = \sum_{n \in \mathcal{N}_t(m)} p_n Q^L_n$
(`sec-appendix.tex` line 38). -/
noncomputable def ldrMCRecourseVal {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    {Param : Type*} (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ)
    (agg : StageAggregation M.tree) (xOfμ : Param → N → Fin k → ℝ)
    (idx : M.maAgg.VarIdx) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) : ℝ :=
  ∑ n ∈ mcStageNodes M idx, M.tree.prob n * P.ldrNodeValReal agg xOfμ n μ zAReal

theorem ldrMCRecourseVal_def {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    {Param : Type*} (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ)
    (agg : StageAggregation M.tree) (xOfμ : Param → N → Fin k → ℝ)
    (idx : M.maAgg.VarIdx) (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    P.ldrMCRecourseVal M agg xOfμ idx μ zAReal =
      ∑ n ∈ mcStageNodes M idx, M.tree.prob n * P.ldrNodeValReal agg xOfμ n μ zAReal := rfl

end MSILP

/-! ### 2. Repaired MC-Aggregated Benders Optimality Cuts and Printed-Cut Counterexample -/

section RepairedBendersCuts

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
  (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
  {Param : Type*} [AddCommGroup Param] [Module ℝ Param] (rule : LDRRule N k Param)

/-- Linear $\mu$-functional $\alpha^L_{t,m}(\mu)$ of the repaired Appendix A Benders cut. -/
noncomputable def ldrCutAlpha (idx : M.maAgg.VarIdx)
    (π : ∀ n : N, Fin (P.mAll n) → ℝ) : Param →ₗ[ℝ] ℝ where
  toFun μ := ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
    (((P.A n)ᵀ *ᵥ π n) ⬝ᵥ rule.evalX μ (M.tree.parent n) - ((P.C n)ᵀ *ᵥ π n) ⬝ᵥ rule.evalX μ n)
  map_add' _ _ := by
    simp only [map_add, Pi.add_apply, dotProduct_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    simp only [map_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem ldrCutAlpha_apply (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ) (μ : Param) :
    ldrCutAlpha M P rule idx π μ = ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
      (((P.A n)ᵀ *ᵥ π n) ⬝ᵥ rule.evalX μ (M.tree.parent n) -
        ((P.C n)ᵀ *ᵥ π n) ⬝ᵥ rule.evalX μ n) := rfl

/-- Linear $z^A$-functional $\beta^L_{t,m}(z^A)$ of the repaired Appendix A Benders cut. -/
noncomputable def ldrCutBeta (idx : M.maAgg.VarIdx)
    (π : ∀ n : N, Fin (P.mAll n) → ℝ) : (agg.VarIdx → Fin ℓ → ℝ) →ₗ[ℝ] ℝ where
  toFun zAReal := ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
    (((P.B n)ᵀ *ᵥ π n) ⬝ᵥ zAReal (agg.phi (M.tree.parent n)) -
      ((P.D n)ᵀ *ᵥ π n) ⬝ᵥ zAReal (agg.phi n))
  map_add' _ _ := by
    simp only [Pi.add_apply, dotProduct_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem ldrCutBeta_apply (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ)
    (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    ldrCutBeta M P agg idx π zAReal = ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
      (((P.B n)ᵀ *ᵥ π n) ⬝ᵥ zAReal (agg.phi (M.tree.parent n)) -
        ((P.D n)ᵀ *ᵥ π n) ⬝ᵥ zAReal (agg.phi n)) := rfl

/-- Constant intercept $\gamma^L_{t,m} = \sum_{n \in \mathcal{N}_t(m)} p_n (b_n^\top \pi^n)$. -/
noncomputable def ldrCutGamma (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ) : ℝ :=
  ∑ n ∈ mcStageNodes M idx, M.tree.prob n * (P.b n ⬝ᵥ π n)

theorem ldrCutGamma_def (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ) :
    ldrCutGamma M P idx π = ∑ n ∈ mcStageNodes M idx, M.tree.prob n * (P.b n ⬝ᵥ π n) := rfl

/-- Repaired affine MC-aggregated Benders optimality cut. -/
noncomputable def ldrRepairedCut (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ)
    (mz : Param × (agg.VarIdx → Fin ℓ → ℤ)) : ℝ :=
  ldrCutAlpha M P rule idx π mz.1 +
    ldrCutBeta M P agg idx π (fun i ↦ intVecToReal (mz.2 i)) + ldrCutGamma M P idx π

theorem ldrRepairedCut_def (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ)
    (mz : Param × (agg.VarIdx → Fin ℓ → ℤ)) :
    ldrRepairedCut M P agg rule idx π mz = ldrCutAlpha M P rule idx π mz.1 +
      ldrCutBeta M P agg idx π (fun i ↦ intVecToReal (mz.2 i)) + ldrCutGamma M P idx π := rfl

private theorem transpose_mulVec_dotProduct_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : α → ℝ) (x : β → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ u := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

theorem ldrRepairedCut_eq_sum_rhs (idx : M.maAgg.VarIdx) (π : ∀ n : N, Fin (P.mAll n) → ℝ)
    (μ : Param) (zAReal : agg.VarIdx → Fin ℓ → ℝ) :
    ldrCutAlpha M P rule idx π μ + ldrCutBeta M P agg idx π zAReal + ldrCutGamma M P idx π =
      ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
        (P.ldrNodeRHS agg rule.evalX n μ zAReal ⬝ᵥ π n) := by
  rw [ldrCutAlpha_apply, ldrCutBeta_apply, ldrCutGamma_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [P.ldrNodeRHS_def, transpose_mulVec_dotProduct_eq, transpose_mulVec_dotProduct_eq,
    transpose_mulVec_dotProduct_eq, transpose_mulVec_dotProduct_eq]
  simp only [sub_dotProduct, add_dotProduct]; ring

/-- Validity of `ldrRepairedCut` (`Optimization.IsBendersCut`) via LP weak duality. -/
theorem isBendersCut_ldrRepairedCut (idx : M.maAgg.VarIdx)
    {Dom : Set (Param × (agg.VarIdx → Fin ℓ → ℤ))}
    (hDom : ∀ mz ∈ Dom, ∀ n ∈ mcStageNodes M idx,
      ∃ yNode : Fin r → ℝ, P.IsLDRNodeSubproblemFeasible agg rule.evalX n mz.1
        (fun i ↦ intVecToReal (mz.2 i)) yNode)
    {π : ∀ n : N, Fin (P.mAll n) → ℝ}
    (hDual : ∀ n ∈ mcStageNodes M idx,
      LinearProgramming.IsUnrestrictedIneqDualFeasible (P.E n) (P.h n) (π n)) :
    Optimization.IsBendersCut Dom
      (fun mz ↦ P.ldrMCRecourseVal M agg rule.evalX idx mz.1 (fun i ↦ intVecToReal (mz.2 i)))
      (ldrRepairedCut M P agg rule idx π) := by
  rw [Optimization.isBendersCut_iff]; intro mz hmz
  rw [ldrRepairedCut_def, ldrRepairedCut_eq_sum_rhs, P.ldrMCRecourseVal_def]
  refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (M.tree.prob_pos n).le
  rw [P.ldrNodeValReal_def]
  obtain ⟨y₀, hy₀⟩ := hDom mz hmz n hn
  refine le_csInf ⟨P.h n ⬝ᵥ y₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨yNode, hy, rfl⟩
  rw [Set.mem_ofPred_eq, P.isLDRNodeSubproblemFeasible_iff_isUnrestrictedIneqPrimalFeasible] at hy
  exact LinearProgramming.unrestrictedIneq_weak_duality hy (hDual n hn)

/-- Tightness and dual-optimality existence for repaired MC-aggregated Benders cuts via
`LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal`. -/
theorem exists_tight_ldrRepairedCut_of_primalOptimal (idx : M.maAgg.VarIdx)
    {Dom : Set (Param × (agg.VarIdx → Fin ℓ → ℤ))}
    (hDom : ∀ mz ∈ Dom, ∀ n ∈ mcStageNodes M idx,
      ∃ yNode : Fin r → ℝ, P.IsLDRNodeSubproblemFeasible agg rule.evalX n mz.1
        (fun i ↦ intVecToReal (mz.2 i)) yNode)
    (mzHat : Param × (agg.VarIdx → Fin ℓ → ℤ)) (yHat : N → Fin r → ℝ)
    (hOpt : ∀ n ∈ mcStageNodes M idx,
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (P.E n)
        (P.ldrNodeRHS agg rule.evalX n mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i)))
        (P.h n) (yHat n)) :
    ∃ π : ∀ n : N, Fin (P.mAll n) → ℝ,
      (∀ n ∈ mcStageNodes M idx,
        LinearProgramming.IsUnrestrictedIneqDualOptimal (P.E n)
          (P.ldrNodeRHS agg rule.evalX n mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i)))
          (P.h n) (π n)) ∧
      Optimization.IsBendersCut Dom
        (fun mz ↦ P.ldrMCRecourseVal M agg rule.evalX idx mz.1 (fun i ↦ intVecToReal (mz.2 i)))
        (ldrRepairedCut M P agg rule idx π) ∧
      ldrRepairedCut M P agg rule idx π mzHat =
        P.ldrMCRecourseVal M agg rule.evalX idx mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i)) := by
  classical
  have hsel : ∀ n : N, ∃ πn : Fin (P.mAll n) → ℝ, n ∈ mcStageNodes M idx →
      LinearProgramming.IsUnrestrictedIneqDualOptimal (P.E n)
        (P.ldrNodeRHS agg rule.evalX n mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i))) (P.h n) πn ∧
      P.ldrNodeRHS agg rule.evalX n mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i)) ⬝ᵥ πn =
        P.h n ⬝ᵥ yHat n := fun n ↦
    if hn : n ∈ mcStageNodes M idx then
      let ⟨πn, hdOpt, hEq⟩ :=
        LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
          (hOpt n hn)
      ⟨πn, fun _ ↦ ⟨hdOpt, hEq⟩⟩
    else ⟨0, fun h ↦ (hn h).elim⟩
  choose π hπ using hsel
  refine ⟨π, fun n hn ↦ (hπ n hn).1, isBendersCut_ldrRepairedCut M P agg rule idx hDom
    (fun n hn ↦ (hπ n hn).1.isUnrestrictedIneqDualFeasible), ?_⟩
  rw [ldrRepairedCut_def, ldrRepairedCut_eq_sum_rhs, P.ldrMCRecourseVal_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  congr 1; rw [(hπ n hn).2, (hOpt n hn).dotProduct_eq_sInf, P.ldrNodeValReal_def]
  congr 1; ext yNode; simp

end RepairedBendersCuts

/-- Printed Appendix A cut functional (`sec-appendix.tex` lines 60–61) omitting $-C_n x_n(\mu)$
and $-D_n z^A_{\phi_t(n)}$. -/
noncomputable def printedAppendixALDRCut {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ}
    (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
    (data : StageRandomData M.tree (fun _ ↦ 1)) (idx : M.maAgg.VarIdx)
    (mzHat : LDRTHParam M.tree (fun _ ↦ 1) k × (agg.VarIdx → Fin ℓ → ℤ))
    (π : ∀ n : N, Fin (P.mAll n) → ℝ)
    (mz : LDRTHParam M.tree (fun _ ↦ 1) k × (agg.VarIdx → Fin ℓ → ℤ)) : ℝ :=
  let histRoot : HistIdx (fun _ : Fin M.tree.horizon ↦ 1) ⟨0, M.tree.horizon_pos⟩ :=
    ⟨⟨⟨0, M.tree.horizon_pos⟩, le_rfl⟩, ⟨0, Nat.one_pos⟩⟩
  let μRoot (μ : LDRTHParam M.tree (fun _ ↦ 1) k) : Fin k → ℝ :=
    fun j ↦ μ ⟨0, M.tree.horizon_pos⟩ histRoot j
  ∑ n ∈ mcStageNodes M idx, M.tree.prob n *
    (P.ldrNodeValReal agg (evalLDRTH data) n mzHat.1 (fun i ↦ intVecToReal (mzHat.2 i)) +
      ((P.A n)ᵀ *ᵥ π n) ⬝ᵥ (μRoot mz.1 - μRoot mzHat.1) +
      ((P.B n)ᵀ *ᵥ π n) ⬝ᵥ (intVecToReal (mz.2 (agg.phi (M.tree.parent n))) -
        intVecToReal (mzHat.2 (agg.phi (M.tree.parent n)))))

/-- Counterexample for the printed Appendix A Benders cut (`sec-appendix.tex` lines 60–61):
omitting $-C_n x_n(\mu)$ and $-D_n z^A_{\phi_t(n)}$ fails `Optimization.IsBendersCut`. -/
theorem exists_printedAppendixALDRCut_invalid :
    ∃ (M : MarkovScenarioTree (Fin 3) 1) (P : MSILP (Fin 3) M.tree 1 1 1)
      (data : StageRandomData M.tree (fun _ ↦ 1)) (idx : M.maAgg.VarIdx)
      (mzHat : LDRTHParam M.tree (fun _ ↦ 1) 1 × (M.maAgg.VarIdx → Fin 1 → ℤ))
      (π : ∀ n : Fin 3, Fin (P.mAll n) → ℝ),
      idx.1.val ≠ 0 ∧
      (∀ mz : LDRTHParam M.tree (fun _ ↦ 1) 1 × (M.maAgg.VarIdx → Fin 1 → ℤ),
        ∀ n ∈ mcStageNodes M idx,
          ∃ yNode : Fin 1 → ℝ, P.IsLDRNodeSubproblemFeasible M.maAgg (evalLDRTH data) n mz.1
            (fun i ↦ intVecToReal (mz.2 i)) yNode) ∧
      (∀ n ∈ mcStageNodes M idx,
        LinearProgramming.IsUnrestrictedIneqDualOptimal (P.E n)
          (P.ldrNodeRHS M.maAgg (evalLDRTH data) n mzHat.1
            (fun i ↦ intVecToReal (mzHat.2 i))) (P.h n) (π n)) ∧
      ¬ Optimization.IsBendersCut Set.univ
          (fun mz ↦ P.ldrMCRecourseVal M M.maAgg (evalLDRTH data) idx mz.1
            (fun i ↦ intVecToReal (mz.2 i)))
          (printedAppendixALDRCut M P M.maAgg data idx mzHat π) := by
  let M := twoStageMarkovTree
  let P : MSILP (Fin 3) M.tree 1 1 1 :=
    { mZ := fun _ ↦ 0, mX := fun _ ↦ 0, mAll := fun _ ↦ 1, c := fun _ _ ↦ 0, d := fun _ _ ↦ 0
      h := fun _ _ ↦ 1, H := fun _ ↦ 0, G := fun _ ↦ 0, g := fun _ ↦ Fin.elim0
      J := fun _ ↦ 0, F := fun _ ↦ 0, f := fun _ ↦ Fin.elim0
      C := fun n ↦ if n = 0 then 0 else -1, A := fun _ ↦ 0, D := fun _ ↦ 0, B := fun _ ↦ 0
      E := fun _ ↦ 1, b := fun _ _ ↦ 0 }
  let data : StageRandomData M.tree (fun _ ↦ 1) := ⟨fun _ _ ↦ 1⟩
  let idx : M.maAgg.VarIdx := M.maAgg.phi 1
  let μHat : LDRTHParam M.tree (fun _ ↦ 1) 1 := fun t ↦
    if t.val = 1 then Matrix.of (fun _ _ ↦ 1) else 0
  let π : ∀ n : Fin 3, Fin (P.mAll n) → ℝ := fun _ _ ↦ 1
  have hmcNodes : mcStageNodes M idx = {1} := by
    ext n; rw [mem_mcStageNodes, Finset.mem_singleton]
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
    have hst : M.tree.stage n = M.tree.stage 1 := (StageAggregation.phi_eq_iff.mp hEq).1
    have hmc0 := congrFun ((M.maAgg_phi_eq_iff (t := ⟨1, by decide⟩) hst rfl).mp hEq) 0
    (fin_cases n <;> simp [M] at hst hmc0); rfl
  have hrhs : ∀ (μ : LDRTHParam M.tree (fun _ ↦ 1) 1) (z : M.maAgg.VarIdx → Fin 1 → ℝ),
      P.ldrNodeRHS M.maAgg (evalLDRTH data) 1 μ z = evalLDRTH data μ 1 := fun μ z ↦ by
    rw [P.ldrNodeRHS_def, show P.A 1 = 0 from rfl, show P.B 1 = 0 from rfl,
      show P.b 1 = 0 from rfl, show P.C 1 = -1 from rfl, show P.D 1 = 0 from rfl]
    simp [Matrix.neg_mulVec]
  have hDualFeas1 : LinearProgramming.IsUnrestrictedIneqDualFeasible (P.E 1) (P.h 1) (π 1) :=
    LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mpr
      ⟨by ext j; simp [P, π], fun _ ↦ by norm_num [π]⟩
  have hPrimalFeas1 : ∀ (μ : LDRTHParam M.tree (fun _ ↦ 1) 1) (z : M.maAgg.VarIdx → Fin 1 → ℝ),
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (P.E 1)
        (P.ldrNodeRHS M.maAgg (evalLDRTH data) 1 μ z) (evalLDRTH data μ 1) := fun μ z ↦ by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, hrhs]; simp [P]
  have hVal : ∀ (μ : LDRTHParam M.tree (fun _ ↦ 1) 1) (z : M.maAgg.VarIdx → Fin 1 → ℝ),
      P.ldrNodeValReal M.maAgg (evalLDRTH data) 1 μ z = evalLDRTH data μ 1 0 := fun μ z ↦ by
    have hpOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (P.E 1)
        (P.ldrNodeRHS M.maAgg (evalLDRTH data) 1 μ z) (P.h 1) (evalLDRTH data μ 1) :=
      LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq
        |>.mpr ⟨hPrimalFeas1 μ z, π 1, hDualFeas1, by rw [hrhs]; simp [P, π, dotProduct]⟩
    have hEq := hpOpt.dotProduct_eq_sInf
    rw [P.ldrNodeValReal_def]
    have hset : {yNode | P.IsLDRNodeSubproblemFeasible M.maAgg (evalLDRTH data) 1 μ z yNode} =
        {yNode | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (P.E 1)
          (P.ldrNodeRHS M.maAgg (evalLDRTH data) 1 μ z) yNode} := by ext; simp
    rw [hset, ← hEq]; simp [P, dotProduct]
  refine ⟨M, P, data, idx, (μHat, 0), π, by decide, ?_, ?_, ?_⟩
  · intro mz n hn; rw [hmcNodes, Finset.mem_singleton] at hn; subst hn
    exact ⟨evalLDRTH data mz.1 1,
      (P.isLDRNodeSubproblemFeasible_iff_isUnrestrictedIneqPrimalFeasible _ _ _ _ _ _).mpr
        (hPrimalFeas1 _ _)⟩
  · intro n hn; rw [hmcNodes, Finset.mem_singleton] at hn; subst hn
    exact
      LinearProgramming.isUnrestrictedIneqDualOptimal_iff_exists_isUnrestrictedIneqPrimalFeasible_eq
        |>.mpr ⟨hDualFeas1, evalLDRTH data μHat 1, hPrimalFeas1 _ _,
          by rw [hrhs]; simp [P, π, dotProduct]⟩
  · intro hCut
    have h0 := (Optimization.isBendersCut_iff.mp hCut) (0, 0) (Set.mem_univ _)
    have hxHat : evalLDRTH data μHat 1 0 = 2 := by
      have hst : M.tree.stage 1 = ⟨1, by decide⟩ := rfl
      have hcard : Fintype.card (HistIdx (fun _ : Fin M.tree.horizon ↦ 1) ⟨1, by decide⟩) = 2 := by
        rw [card_histIdx]; decide
      simp [evalLDRTH_apply, hst, μHat, data, StageRandomData.xiHistory_def, Matrix.mulVec,
        dotProduct, hcard]
    have hCutVal : printedAppendixALDRCut M P M.maAgg data idx (μHat, 0) π (0, 0) = 1 := by
      dsimp only [printedAppendixALDRCut]
      rw [hmcNodes, Finset.sum_singleton, hVal, hxHat]
      simp [P, M]
    have hRecZero : P.ldrMCRecourseVal M M.maAgg (evalLDRTH data) idx 0
        (fun i ↦ intVecToReal ((0 : M.maAgg.VarIdx → Fin 1 → ℤ) i)) = 0 := by
      rw [P.ldrMCRecourseVal_def, hmcNodes, Finset.sum_singleton, hVal]; simp [evalLDRTH_apply]
    change printedAppendixALDRCut M P M.maAgg data idx (μHat, 0) π (0, 0) ≤
      P.ldrMCRecourseVal M M.maAgg (evalLDRTH data) idx 0
        (fun i ↦ intVecToReal ((0 : M.maAgg.VarIdx → Fin 1 → ℤ) i)) at h0
    linarith

/-! ### 3. Hybrid Multi-Cut Benders Master Problem -/

section HybridBendersMaster

variable {N : Type*} [Fintype N] [DecidableEq N] {s k r ℓ : ℕ} {Param : Type*}
  (M : MarkovScenarioTree N s) (P : MSILP N M.tree k r ℓ) (agg : StageAggregation M.tree)
  (xOfμ : Param → N → Fin k → ℝ)
  (Dom : Set ((Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)))

/-- Feasibility of a hybrid Benders master tuple `(w, θ)` via `Optimization.BendersMasterFeasible`.
-/
def HybridBendersMasterFeasible {CutIdx : NonRootMCIdx M → Type*}
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ)
    (w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) (θ : NonRootMCIdx M → ℝ) : Prop :=
  w ∈ Dom ∧ ∀ idx : NonRootMCIdx M,
    Optimization.BendersMasterFeasible (Prod.snd '' Dom) (cuts idx) w.2 (θ idx)

theorem hybridBendersMasterFeasible_def {CutIdx : NonRootMCIdx M → Type*}
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ)
    (w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) (θ : NonRootMCIdx M → ℝ) :
    HybridBendersMasterFeasible M agg Dom cuts w θ ↔
      w ∈ Dom ∧ ∀ idx : NonRootMCIdx M,
        Optimization.BendersMasterFeasible (Prod.snd '' Dom) (cuts idx) w.2 (θ idx) := Iff.rfl

/-- Objective value of the hybrid Benders master problem (`sec-appendix.tex` lines 12–13). -/
noncomputable def hybridBendersMasterObj (w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ))
    (θ : NonRootMCIdx M → ℝ) : ℝ :=
  P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 + ∑ idx : NonRootMCIdx M, θ idx

theorem hybridBendersMasterObj_def (w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ))
    (θ : NonRootMCIdx M → ℝ) :
    hybridBendersMasterObj M P agg xOfμ w θ =
      P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 + ∑ idx : NonRootMCIdx M, θ idx := rfl

/-- Optimal value $\bar{Q}^L_{\mathsf{r}}$ of the hybrid MC-aggregated Benders master problem. -/
noncomputable def hybridBendersMasterVal {CutIdx : NonRootMCIdx M → Type*}
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ) : ℝ :=
  sInf { z : ℝ | ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts w θ ∧
    z = hybridBendersMasterObj M P agg xOfμ w θ }

theorem hybridBendersMasterVal_def {CutIdx : NonRootMCIdx M → Type*}
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ) :
    hybridBendersMasterVal M P agg xOfμ Dom cuts =
      sInf { z : ℝ | ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts w θ ∧
        z = hybridBendersMasterObj M P agg xOfμ w θ } := rfl

/-- Product-indexed single-cut family obtained by summing one cut from each `(t, m)` cut pool. -/
noncomputable def summedMCRecourseCuts {CutIdx : NonRootMCIdx M → Type*}
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ)
    (sel : ∀ idx : NonRootMCIdx M, CutIdx idx)
    (w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) : ℝ :=
  ∑ idx : NonRootMCIdx M, cuts idx (sel idx) w.2

section MasterProperties

variable {Dom}

/-- `summedMCRecourseCuts` forms a valid `Optimization.IsBendersCutFamily` for total recourse. -/
theorem isBendersCutFamily_summedMCRecourseCuts {CutIdx : NonRootMCIdx M → Type*}
    {cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ}
    (hCuts : ∀ idx : NonRootMCIdx M,
      Optimization.IsBendersCutFamily (Prod.snd '' Dom)
        (fun mz ↦ P.ldrMCRecourseVal M agg xOfμ idx.1 mz.1 (fun i ↦ intVecToReal (mz.2 i)))
        (cuts idx)) :
    Optimization.IsBendersCutFamily Dom
      (fun w ↦ ∑ idx : NonRootMCIdx M,
        P.ldrMCRecourseVal M agg xOfμ idx.1 w.2.1 (fun i ↦ intVecToReal (w.2.2 i)))
      (summedMCRecourseCuts M agg cuts) := by
  rw [Optimization.isBendersCutFamily_iff]; intro sel
  rw [Optimization.isBendersCut_iff]; intro w hw
  exact Finset.sum_le_sum fun idx _ ↦ (Optimization.isBendersCut_iff.mp
    ((Optimization.isBendersCutFamily_iff.mp (hCuts idx)) (sel idx))) w.2 ⟨w, hw, rfl⟩

/-- Exact equality between `hybridBendersMasterVal` and `Optimization.bendersMasterLowerBound`. -/
theorem hybridBendersMasterVal_eq_bendersMasterLowerBound {CutIdx : NonRootMCIdx M → Type*}
    [∀ idx, Finite (CutIdx idx)] [∀ idx, Nonempty (CutIdx idx)]
    (cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ)
    (hNe : Dom.Nonempty)
    (hBdd : BddBelow { z : ℝ | ∃ w α,
      Optimization.BendersMasterFeasible Dom (summedMCRecourseCuts M agg cuts) w α ∧
      z = P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 + α }) :
    hybridBendersMasterVal M P agg xOfμ Dom cuts =
      Optimization.bendersMasterLowerBound Dom
        (fun w ↦ P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2)
        (summedMCRecourseCuts M agg cuts) := by
  let _ := fun idx ↦ Fintype.ofFinite (CutIdx idx)
  rw [hybridBendersMasterVal_def, Optimization.bendersMasterLowerBound_apply]
  have hmax : ∀ w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ),
      ∃ sel : ∀ idx : NonRootMCIdx M, CutIdx idx,
        ∀ (idx : NonRootMCIdx M) (c : CutIdx idx), cuts idx c w.2 ≤ cuts idx (sel idx) w.2 := by
    intro w
    have hidx : ∀ idx : NonRootMCIdx M, ∃ c₀ : CutIdx idx,
        ∀ c : CutIdx idx, cuts idx c w.2 ≤ cuts idx c₀ w.2 := fun idx ↦ by
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ (fun c ↦ cuts idx c w.2)
        Finset.univ_nonempty
      exact ⟨c₀, fun c ↦ hc₀ c (Finset.mem_univ c)⟩
    choose sel hsel using hidx; exact ⟨sel, hsel⟩
  obtain ⟨w₀, hw₀⟩ := hNe
  obtain ⟨sel₀, hsel₀⟩ := hmax w₀
  have hHyb₀ : HybridBendersMasterFeasible M agg Dom cuts w₀
      (fun idx ↦ cuts idx (sel₀ idx) w₀.2) :=
    ⟨hw₀, fun idx ↦ Optimization.bendersMasterFeasible_iff.mpr ⟨⟨w₀, hw₀, rfl⟩, hsel₀ idx⟩⟩
  have hSub : { z : ℝ | ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts w θ ∧
        z = hybridBendersMasterObj M P agg xOfμ w θ } ⊆
      { z : ℝ | ∃ w α,
        Optimization.BendersMasterFeasible Dom (summedMCRecourseCuts M agg cuts) w α ∧
        z = P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 + α } := by
    rintro z ⟨w, θ, ⟨hw, hθ⟩, rfl⟩
    exact ⟨w, ∑ idx, θ idx, Optimization.bendersMasterFeasible_iff.mpr
      ⟨hw, fun sel ↦ Finset.sum_le_sum fun idx _ ↦
        (Optimization.bendersMasterFeasible_iff.mp (hθ idx)).2 (sel idx)⟩, rfl⟩
  apply le_antisymm
  · refine le_csInf ⟨_, hSub ⟨w₀, _, hHyb₀, rfl⟩⟩ ?_
    rintro _ ⟨w, α, hfeas, rfl⟩
    obtain ⟨hw, hAll⟩ := Optimization.bendersMasterFeasible_iff.mp hfeas
    obtain ⟨sel, hsel⟩ := hmax w
    have hHyb : HybridBendersMasterFeasible M agg Dom cuts w
        (fun idx ↦ cuts idx (sel idx) w.2) :=
      ⟨hw, fun idx ↦ Optimization.bendersMasterFeasible_iff.mpr ⟨⟨w, hw, rfl⟩, hsel idx⟩⟩
    have h1 := hAll sel
    dsimp only [summedMCRecourseCuts] at h1
    exact le_trans (csInf_le (hBdd.mono hSub) ⟨w, _, hHyb, rfl⟩)
      (by rw [hybridBendersMasterObj_def]; linarith)
  · exact csInf_le_csInf hBdd ⟨_, w₀, _, hHyb₀, rfl⟩ hSub

/-- `hybridBendersMasterVal` lower-bounds the true two-stage objective on `Dom`. -/
theorem hybridBendersMasterVal_le_true_obj {CutIdx : NonRootMCIdx M → Type*}
    {cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ}
    (hCuts : ∀ idx : NonRootMCIdx M,
      Optimization.IsBendersCutFamily (Prod.snd '' Dom)
        (fun mz ↦ P.ldrMCRecourseVal M agg xOfμ idx.1 mz.1 (fun i ↦ intVecToReal (mz.2 i)))
        (cuts idx))
    (hBdd : BddBelow { z : ℝ | ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts w θ ∧
      z = hybridBendersMasterObj M P agg xOfμ w θ })
    {w : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)} (hw : w ∈ Dom) :
    hybridBendersMasterVal M P agg xOfμ Dom cuts ≤
      P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 +
        ∑ idx : NonRootMCIdx M,
          P.ldrMCRecourseVal M agg xOfμ idx.1 w.2.1 (fun i ↦ intVecToReal (w.2.2 i)) := by
  rw [hybridBendersMasterVal_def]
  refine csInf_le hBdd ⟨w, fun idx ↦
    P.ldrMCRecourseVal M agg xOfμ idx.1 w.2.1 (fun i ↦ intVecToReal (w.2.2 i)), ?_, rfl⟩
  refine ⟨hw, fun idx ↦ Optimization.bendersMasterFeasible_iff.mpr ⟨⟨w, hw, rfl⟩, fun c ↦ ?_⟩⟩
  exact (Optimization.isBendersCut_iff.mp
    ((Optimization.isBendersCutFamily_iff.mp (hCuts idx)) c)) w.2 ⟨w, hw, rfl⟩

/-- Adding cuts to each `(t, m)` block pool monotonically raises `hybridBendersMasterVal`. -/
theorem hybridBendersMasterVal_mono_cuts {CutIdx₁ CutIdx₂ : NonRootMCIdx M → Type*}
    {cuts₁ : ∀ idx : NonRootMCIdx M, CutIdx₁ idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ}
    {cuts₂ : ∀ idx : NonRootMCIdx M, CutIdx₂ idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ}
    (φ : ∀ idx : NonRootMCIdx M, CutIdx₁ idx → CutIdx₂ idx)
    (hSub : ∀ idx c, cuts₂ idx (φ idx c) = cuts₁ idx c)
    (hNe : ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts₂ w θ)
    (hBdd : BddBelow { z : ℝ | ∃ w θ, HybridBendersMasterFeasible M agg Dom cuts₁ w θ ∧
      z = hybridBendersMasterObj M P agg xOfμ w θ }) :
    hybridBendersMasterVal M P agg xOfμ Dom cuts₁ ≤
      hybridBendersMasterVal M P agg xOfμ Dom cuts₂ := by
  rw [hybridBendersMasterVal_def, hybridBendersMasterVal_def]
  obtain ⟨w₀, θ₀, h₀⟩ := hNe
  refine csInf_le_csInf hBdd ⟨_, w₀, θ₀, h₀, rfl⟩ ?_
  rintro _ ⟨w, θ, ⟨hw, hθ⟩, rfl⟩
  refine ⟨w, θ, ⟨hw, fun idx ↦ Optimization.bendersMasterFeasible_iff.mpr
    ⟨⟨w, hw, rfl⟩, fun c ↦ ?_⟩⟩, rfl⟩
  rw [← hSub idx c]; exact (Optimization.bendersMasterFeasible_iff.mp (hθ idx)).2 (φ idx c)

/-- Exactness of the hybrid MC-aggregated Benders master problem at zero tolerance via
`Optimization.benders_exact_of_tight_cut`. -/
theorem hybridBenders_exact_of_tight_cuts {CutIdx : NonRootMCIdx M → Type*}
    [∀ idx, Finite (CutIdx idx)] [∀ idx, Nonempty (CutIdx idx)]
    {cuts : ∀ idx : NonRootMCIdx M, CutIdx idx → (Param × (agg.VarIdx → Fin ℓ → ℤ)) → ℝ}
    {wStar : (Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)} {θStar : NonRootMCIdx M → ℝ}
    (hCuts : ∀ idx : NonRootMCIdx M,
      Optimization.IsBendersCutFamily (Prod.snd '' Dom)
        (fun mz ↦ P.ldrMCRecourseVal M agg xOfμ idx.1 mz.1 (fun i ↦ intVecToReal (mz.2 i)))
        (cuts idx))
    (hFeas : HybridBendersMasterFeasible M agg Dom cuts wStar θStar)
    (hMin : IsMinOn (fun p : ((Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) ×
        (NonRootMCIdx M → ℝ) ↦ hybridBendersMasterObj M P agg xOfμ p.1 p.2)
      { p | HybridBendersMasterFeasible M agg Dom cuts p.1 p.2 } (wStar, θStar))
    (hTight : ∀ idx : NonRootMCIdx M, ∃ c : CutIdx idx,
      cuts idx c wStar.2 =
        P.ldrMCRecourseVal M agg xOfμ idx.1 wStar.2.1 (fun i ↦ intVecToReal (wStar.2.2 i))) :
    (∀ idx : NonRootMCIdx M, θStar idx =
      P.ldrMCRecourseVal M agg xOfμ idx.1 wStar.2.1 (fun i ↦ intVecToReal (wStar.2.2 i))) ∧
    IsMinOn (fun w ↦ P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2 +
      ∑ idx : NonRootMCIdx M,
        P.ldrMCRecourseVal M agg xOfμ idx.1 w.2.1 (fun i ↦ intVecToReal (w.2.2 i))) Dom wStar := by
  let _ := fun idx ↦ Fintype.ofFinite (CutIdx idx)
  choose selTight hselTight using hTight
  have hSumCuts := isBendersCutFamily_summedMCRecourseCuts M P agg xOfμ hCuts
  have hSumFeas : Optimization.BendersMasterFeasible Dom (summedMCRecourseCuts M agg cuts)
      wStar (∑ idx : NonRootMCIdx M, θStar idx) :=
    Optimization.bendersMasterFeasible_iff.mpr ⟨hFeas.1, fun sel ↦ Finset.sum_le_sum fun idx _ ↦
      (Optimization.bendersMasterFeasible_iff.mp (hFeas.2 idx)).2 (sel idx)⟩
  have hSumMin : IsMinOn
      (fun p : ((Fin r → ℝ) × Param × (agg.VarIdx → Fin ℓ → ℤ)) × ℝ ↦
        Optimization.bendersMasterObj
          (fun w ↦ P.ldrFirstStageCost agg xOfμ w.1 w.2.1 w.2.2) p.1 p.2)
      (Optimization.bendersMasterFeasibleSet Dom (summedMCRecourseCuts M agg cuts))
      (wStar, ∑ idx : NonRootMCIdx M, θStar idx) := by
    rw [isMinOn_iff]; rintro ⟨w, α⟩ hmem
    obtain ⟨hw, hAll⟩ := Optimization.bendersMasterFeasible_iff.mp
      (Optimization.mem_bendersMasterFeasibleSet_iff.mp hmem)
    dsimp only at hw hAll
    have hidx : ∀ idx : NonRootMCIdx M, ∃ c₀ : CutIdx idx,
        ∀ c : CutIdx idx, cuts idx c w.2 ≤ cuts idx c₀ w.2 := fun idx ↦ by
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ (fun c ↦ cuts idx c w.2)
        Finset.univ_nonempty
      exact ⟨c₀, fun c ↦ hc₀ c (Finset.mem_univ c)⟩
    choose selMax hselMax using hidx
    have hHyb : HybridBendersMasterFeasible M agg Dom cuts w
        (fun idx ↦ cuts idx (selMax idx) w.2) :=
      ⟨hw, fun idx ↦ Optimization.bendersMasterFeasible_iff.mpr ⟨⟨w, hw, rfl⟩, hselMax idx⟩⟩
    have h1 := isMinOn_iff.mp hMin (w, fun idx ↦ cuts idx (selMax idx) w.2) hHyb
    have h2 := hAll selMax
    simp only [Optimization.bendersMasterObj_apply, hybridBendersMasterObj_def,
      summedMCRecourseCuts] at h1 h2 ⊢
    linarith
  obtain ⟨hSumEq, hGlobalMin⟩ := Optimization.benders_exact_of_tight_cut hSumCuts hSumFeas hSumMin
    ⟨selTight, by simp [summedMCRecourseCuts, hselTight]⟩
  refine ⟨fun idx ↦ ?_, hGlobalMin⟩
  have hle : ∀ i : NonRootMCIdx M,
      P.ldrMCRecourseVal M agg xOfμ i.1 wStar.2.1 (fun j ↦ intVecToReal (wStar.2.2 j)) ≤
        θStar i := fun i ↦ by
    rw [← hselTight i]
    exact (Optimization.bendersMasterFeasible_iff.mp (hFeas.2 i)).2 (selTight i)
  have hdiff : ∑ i : NonRootMCIdx M,
      (θStar i - P.ldrMCRecourseVal M agg xOfμ i.1 wStar.2.1
        (fun j ↦ intVecToReal (wStar.2.2 j))) = 0 := by
    rw [Finset.sum_sub_distrib, hSumEq, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hdiff
    idx (Finset.mem_univ idx)
  linarith

end MasterProperties

end HybridBendersMaster

end Papers.arxiv_2207_14779
