module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications",
   arXiv:2210.12040 (v1), https://arxiv.org/abs/2210.12040. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12040.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal Reasoning, LNN Formula Evaluation, GFlowNets, and SHAPES (`arXiv:2210.12040v1`)

Formalization of the causal structural model, neuro-symbolic logical formula evaluation, semantic
distortion and message space, causal influence and semantic effectiveness, GFlowNet flow-matching
loss and weight non-convexity refutation, and SHAPES state-space counting from Sections II.A,
IV.C-F, and V.A of Thomas and Saad (`arXiv:2210.12040v1`), under standard Lean axioms:

1. **Causal SCMs and interventions** (`causalSCM_joint_isProbDist`,
   `causalSCM_joint_globalMarkov`, `causalSCM_intervene_isProbDist`, `causalSCM_intervene_joint_eq`,
   `causalSCM_intervene_marginal_eq_of_isAncestral`,
   `functionalCausalSCM_toCausalSCM_joint_isProbDist`,
   `functionalCausalSCM_toCausalSCM_globalMarkov`, `main.tex:367-381`).
2. **LNN logical formula evaluation** (`enrichedHornFormula_eq_one_iff`,
   `enrichedHornFormula_mono`, `lnnHornFormula_mem_Ioo`, `lnnHornFormula_mono`,
   `lnnPairCombine_mem_Ioo`, `lnnPairCombine_mono`, `lnnTreeEval4`, `lnnTreeEval4_eq_logistic`,
   `lnnTreeEval4_mem_Ioo`, `lnnTreeEval4_mono`, `main.tex:397, 781`,
   `LogicalFormulas.eps.png`), built directly on Mathlib's `Real.sigmoid`.
3. **Semantic distortion and semantic message space** (`semanticDistortion_nonneg`,
   `semanticDistortion_symm`, `semanticDistortion_self`, `semanticDistortion_eq_zero_iff`,
   `semanticMessageSpace_refl`, `semanticMessageSpace_symm`, `semanticMessageSpace_trans`,
   `semanticDistortion_eq_zero_of_mem_semanticMessageSpace`,
   `semanticMessageSpace_subset_deltaSemanticMessageSpace`, `main.tex:807, 815-817`).
4. **Causal influence, semantic effectiveness, and semantic reliability**
   (`channelInducedActionDist`, `isProbDist_channelInducedActionDist`,
   `dnnChannelInducedActionDist`, `isProbDist_dnnChannelInducedActionDist`,
   `causalInfluence_nonneg`, `causalInfluence_dnnChannel_nonneg`,
   `causalInfluence_eq_zero_of_eq`, `semanticEffectiveness_pos`,
   `semanticEffectiveness_le_one`, `semanticEffectiveness_eq_one_iff`,
   `semanticEffectiveness_strictAntiOn`, `semanticReliability`,
   `semanticReliability_eq_one_of_mem_semanticMessageSpace`, `main.tex:773, 830-852`).
5. **GFlowNet loss convexity and weight non-convexity refutation** (`gflowNetLoss_nonneg`,
   `gflowNetLoss_eq_zero_iff`, `exists_zero_gflowNetLoss_of_path_superposition`,
   `exists_zero_gflowNetLoss`, `gflowNetLoss_convex_in_flow`, `gflowNetLoss_not_convex_in_weights`,
   `gflowNetLoss_not_convex_on_pos_weights`, `listenerObjective_not_convex_in_weights`,
   `main.tex:863, 868`).
6. **SHAPES illustrative counting and branching** (`ShapesState`, `ShapesRelevant`,
   `ShapesTwoObjLevel1`, `ShapesTwoObjBranching`, `card_shapesState`, `card_shapesRelevant`,
   `card_shapesConclusion`, `card_shapesTwoObjLevel1`, `card_shapesTwoObjBranching`,
   `main.tex:919`, `Shape_color_style.eps.png`, `LogicalReasoning.eps.png`).

## Source correspondence

- `main.tex` (`arXiv:2210.12040v1`): Section II.A
  (`main.tex:360-403`), Section IV.C-F (`main.tex:777-909`), and Section V.A
  (`main.tex:916-962`), together with `LogicalFormulas.eps.png`, `LogicalReasoning.eps.png`,
  and `Shape_color_style.eps.png`.

## Formalization notes

See `Papers/arxiv_2210_12040/README.md` (`## Formalization Notes`) for the formal refutation of
weight-space convexity in `main.tex:868` (`gflowNetLoss_not_convex_in_weights`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2210_12040

open InformationTheory MeasureTheory ProbabilityTheory

/-! ### 1. Causal SCMs, Factorization, Markov Property, and Interventions -/

section CausalSCM

/-- The joint distribution `bayesianJointDist M.dag M.cpt` of any finite structural causal model
`M` over nonempty coordinate spaces is a valid probability distribution (`main.tex:371`). -/
theorem causalSCM_joint_isProbDist {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (M : CausalSCM V α) :
    IsProbDist (bayesianJointDist M.dag M.cpt) :=
  isProbDist_bayesianJointDist M.acyclic M.hcpt

/-- Any structural causal model `M` satisfies Bayesian network factorization and the directed
global Markov property with respect to `M.dag` (`main.tex:371`). -/
theorem causalSCM_joint_globalMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (M : CausalSCM V α) :
    HasBayesianFactorization M.dag (bayesianJointDist M.dag M.cpt) ∧
      IsDirectedGlobalMarkov M.dag (configCondIndep (causalSCM_joint_isProbDist M)) := by
  have hfac : HasBayesianFactorization M.dag (bayesianJointDist M.dag M.cpt) :=
    hasBayesianFactorization_iff.mpr ⟨M.cpt, M.hcpt, rfl⟩
  exact ⟨hfac, hfac.isDirectedGlobalMarkov (causalSCM_joint_isProbDist M) M.acyclic⟩

/-- The joint distribution induced by intervening on nodes `I_G` in a structural causal model `M`
is a valid probability distribution (`main.tex:381`). -/
theorem causalSCM_intervene_isProbDist {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (M : CausalSCM V α) (I_G : Set V) [DecidablePred (· ∈ I_G)]
    (newCpt : ∀ v : V, (∀ w : M.dag.inNeighborSet v, α w.1) → α v → ℝ)
    (hNew : IsCondProbTableFamily M.dag newCpt) :
    IsProbDist
      (bayesianJointDist (M.intervene I_G newCpt hNew).dag (M.intervene I_G newCpt hNew).cpt) :=
  causalSCM_joint_isProbDist (M.intervene I_G newCpt hNew)

/-- Explicit factorization of the intervened SCM joint distribution into non-intervened factors
over `I \ I_G` and intervened factors over `I_G` (`main.tex:381`, Eq. (2)). -/
theorem causalSCM_intervene_joint_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] (M : CausalSCM V α) (I_G : Set V) [DecidablePred (· ∈ I_G)]
    (newCpt : ∀ v : V, (∀ w : M.dag.inNeighborSet v, α w.1) → α v → ℝ)
    (hNew : IsCondProbTableFamily M.dag newCpt) (x : ∀ v, α v) :
    bayesianJointDist (M.intervene I_G newCpt hNew).dag (M.intervene I_G newCpt hNew).cpt x =
      (∏ v ∈ Finset.univ.filter (· ∉ I_G), M.cpt v (fun w ↦ x w.1) (x v)) *
        (∏ v ∈ Finset.univ.filter (· ∈ I_G), newCpt v (fun w ↦ x w.1) (x v)) := by
  rw [bayesianJointDist_apply,
    ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset V)) (p := (· ∈ I_G))]
  rw [mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v hv ↦ ?_)
      (Finset.prod_congr rfl fun v hv ↦ ?_)
  · have hv' : v ∉ I_G := (Finset.mem_filter.mp hv).2
    simp only [CausalSCM.intervene_cpt, hv', ↓reduceIte]
    rfl
  · have hv' : v ∈ I_G := (Finset.mem_filter.mp hv).2
    simp only [CausalSCM.intervene_cpt, hv', ↓reduceIte]
    rfl

/-- Interventions on `I_G` leave the cylinder marginal unchanged on every ancestral set `U`
disjoint from `I_G` (`main.tex:381`). -/
theorem causalSCM_intervene_marginal_eq_of_isAncestral {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] (M : CausalSCM V α) (I_G : Set V) [DecidablePred (· ∈ I_G)]
    (newCpt : ∀ v : V, (∀ w : M.dag.inNeighborSet v, α w.1) → α v → ℝ)
    (hNew : IsCondProbTableFamily M.dag newCpt)
    {U : Set V} (hU : M.dag.IsAncestral U) (hDisj : Disjoint U I_G)
    (x : ∀ v, α v) :
    cylinderMarginal
        (bayesianJointDist (M.intervene I_G newCpt hNew).dag (M.intervene I_G newCpt hNew).cpt)
        U x =
      cylinderMarginal (bayesianJointDist M.dag M.cpt) U x := by
  classical
  have : Fintype U := Fintype.ofFinite U
  rw [cylinderMarginal_bayesianJointDist_of_isAncestral
      (M.intervene I_G newCpt hNew).acyclic (M.intervene I_G newCpt hNew).hcpt hU x,
    cylinderMarginal_bayesianJointDist_of_isAncestral M.acyclic M.hcpt hU x]
  refine Fintype.prod_congr _ _ fun v ↦ ?_
  have hvNot : v.1 ∉ I_G := Set.disjoint_left.mp hDisj v.2
  simp only [CausalSCM.intervene_cpt, hvNot, ↓reduceIte]
  rfl

/-- The joint distribution of a functional structural causal model `s_i = f_i(pa(s_i), v_i)`
pushed forward through `M.toCausalSCM` is a valid probability distribution (`main.tex:367-371`). -/
theorem functionalCausalSCM_toCausalSCM_joint_isProbDist {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (M : FunctionalCausalSCM V α) :
    IsProbDist (bayesianJointDist M.toCausalSCM.dag M.toCausalSCM.cpt) :=
  causalSCM_joint_isProbDist M.toCausalSCM

/-- Any functional structural causal model `M` satisfies Bayesian network factorization and the
directed global Markov property with respect to `M.toCausalSCM.dag` (`main.tex:367-371`). -/
theorem functionalCausalSCM_toCausalSCM_globalMarkov {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (M : FunctionalCausalSCM V α) :
    HasBayesianFactorization M.toCausalSCM.dag
        (bayesianJointDist M.toCausalSCM.dag M.toCausalSCM.cpt) ∧
      IsDirectedGlobalMarkov M.toCausalSCM.dag
        (configCondIndep (functionalCausalSCM_toCausalSCM_joint_isProbDist M)) :=
  causalSCM_joint_globalMarkov M.toCausalSCM

end CausalSCM

/-! ### 2. LNN Logical Formula Evaluation -/

section LNNEvaluation

/-- In the `[0, 1]`-enriched poset model, a Horn implication evaluates to `1` iff the tensor
product of the antecedents is at most the consequent (Eq. (4), `main.tex:397`). -/
theorem enrichedHornFormula_eq_one_iff {K : ℕ} (antecedents : Fin K → unitInterval)
    (consequent : unitInterval) :
    enrichedHornFormula antecedents consequent = 1 ↔ Finset.univ.prod antecedents ≤ consequent := by
  rw [enrichedHornFormula_def, ← Subtype.coe_inj, unitIntervalSMC_ihom_coe, Set.Icc.coe_one]
  split_ifs with hle
  · exact ⟨fun _ ↦ hle, fun _ ↦ rfl⟩
  · refine ⟨fun hdiv ↦ False.elim ?_, fun hle' ↦ False.elim (hle hle')⟩
    have hlt : (consequent : ℝ) < ((Finset.univ.prod antecedents : unitInterval) : ℝ) :=
      not_le.mp hle
    exact ne_of_lt ((div_lt_one (lt_of_le_of_lt (unitInterval.nonneg consequent) hlt)).mpr hlt) hdiv

/-- Enriched Horn formula evaluation is antitone in antecedents and monotone in consequent
(Eq. (4), `main.tex:397`). -/
theorem enrichedHornFormula_mono {K : ℕ} {antecedents antecedents' : Fin K → unitInterval}
    {consequent consequent' : unitInterval}
    (hAnt : ∀ k, antecedents' k ≤ antecedents k) (hConcl : consequent ≤ consequent') :
    enrichedHornFormula antecedents consequent ≤ enrichedHornFormula antecedents' consequent' := by
  rw [enrichedHornFormula_def, enrichedHornFormula_def, ← Subtype.coe_le_coe,
    unitIntervalSMC_ihom_coe, unitIntervalSMC_ihom_coe]
  have hProd : Finset.univ.prod antecedents' ≤ Finset.univ.prod antecedents :=
    Finset.prod_le_prod fun k _ ↦ hAnt k
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ ((hProd.trans h₁).trans hConcl))
  · have hlt : (consequent : ℝ) < ((Finset.univ.prod antecedents : unitInterval) : ℝ) :=
      not_le.mp h₁
    exact (div_le_one (lt_of_le_of_lt (unitInterval.nonneg consequent) hlt)).mpr hlt.le
  · have hlt' : (consequent' : ℝ) < ((Finset.univ.prod antecedents' : unitInterval) : ℝ) :=
      not_le.mp h₂
    exact div_le_div₀ (unitInterval.nonneg consequent') hConcl
      (lt_of_le_of_lt (unitInterval.nonneg consequent') hlt') hProd

/-- Smooth LNN Horn implication always lies in `(0, 1)` (Eq. (4), `main.tex:397`). -/
theorem lnnHornFormula_mem_Ioo {K : ℕ} (β : ℝ) (wAnt : Fin K → ℝ) (wConcl : ℝ)
    (antecedents : Fin K → ℝ) (consequent : ℝ) :
    lnnHornFormula β wAnt wConcl antecedents consequent ∈ Set.Ioo 0 1 := by
  rw [lnnHornFormula_def]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Smooth LNN Horn implication is antitone in antecedents and monotone in consequent under
nonnegative weights (Eq. (4), `main.tex:397`). -/
theorem lnnHornFormula_mono {K : ℕ} (β : ℝ) {wAnt : Fin K → ℝ} {wConcl : ℝ}
    {antecedents antecedents' : Fin K → ℝ} {consequent consequent' : ℝ}
    (hwAnt : ∀ k, 0 ≤ wAnt k) (hwConcl : 0 ≤ wConcl)
    (hAnt : ∀ k, antecedents' k ≤ antecedents k) (hConcl : consequent ≤ consequent') :
    lnnHornFormula β wAnt wConcl antecedents consequent ≤
      lnnHornFormula β wAnt wConcl antecedents' consequent' := by
  rw [lnnHornFormula_def, lnnHornFormula_def]
  refine Real.sigmoid_le ?_
  have hsAnt : ∑ k : Fin K, wAnt k * antecedents' k ≤ ∑ k : Fin K, wAnt k * antecedents k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hAnt k) (hwAnt k)
  have hsConcl : wConcl * (1 - consequent') ≤ wConcl * (1 - consequent) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hConcl 1) hwConcl
  linarith

/-- Pairwise LNN conjunction activation always lies in the open unit interval `(0, 1)`
(`main.tex:781`). -/
theorem lnnPairCombine_mem_Ioo {d : Type*} [Fintype d] (β : ℝ) (w₁ w₂ z₁ z₂ : d → ℝ) :
    lnnPairCombine β w₁ w₂ z₁ z₂ ∈ Set.Ioo 0 1 := by
  rw [lnnPairCombine_def]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Monotonicity of pairwise LNN conjunction with respect to input truth values under nonnegative
weights. -/
theorem lnnPairCombine_mono {d : Type*} [Fintype d] (β : ℝ) {w₁ w₂ z₁ z₁' z₂ z₂' : d → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i)
    (hz₁ : ∀ i, z₁ i ≤ z₁' i) (hz₂ : ∀ i, z₂ i ≤ z₂' i) :
    lnnPairCombine β w₁ w₂ z₁ z₂ ≤ lnnPairCombine β w₁ w₂ z₁' z₂' := by
  rw [lnnPairCombine_def, lnnPairCombine_def]
  refine Real.sigmoid_le ?_
  have hs₁ : ∑ i, w₁ i * (1 - z₁' i) ≤ ∑ i, w₁ i * (1 - z₁ i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (hz₁ i) 1) (hw₁ i)
  have hs₂ : ∑ i, w₂ i * (1 - z₂' i) ≤ ∑ i, w₂ i * (1 - z₂ i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (hz₂ i) 1) (hw₂ i)
  linarith

/-- Two-level binary LNN-GFlowNet formula evaluation tree over four entity states
`(z₀, z₁) ↦ l₀`, `(z₂, z₃) ↦ l₁`, `(l₀, l₁) ↦ l₂` (`LogicalFormulas.eps.png`,
`main.tex:781`). -/
noncomputable def lnnTreeEval4 {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) (w₀ w₁ w₂ w₃ : d → ℝ) (u₀ u₁ : ℝ)
    (z₀ z₁ z₂ z₃ : d → ℝ) : ℝ :=
  let l₀ := lnnPairCombine β₀ w₀ w₁ z₀ z₁
  let l₁ := lnnPairCombine β₁ w₂ w₃ z₂ z₃
  lnnPairCombine β₂ (fun _ : Unit ↦ u₀) (fun _ : Unit ↦ u₁)
    (fun _ : Unit ↦ l₀) (fun _ : Unit ↦ l₁)

/-- Definitional unfolding of `lnnTreeEval4`. -/
lemma lnnTreeEval4_def {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) (w₀ w₁ w₂ w₃ : d → ℝ) (u₀ u₁ : ℝ) :
    lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ = fun z₀ z₁ z₂ z₃ ↦
      lnnPairCombine β₂ (fun _ : Unit ↦ u₀) (fun _ : Unit ↦ u₁)
        (fun _ : Unit ↦ lnnPairCombine β₀ w₀ w₁ z₀ z₁)
        (fun _ : Unit ↦ lnnPairCombine β₁ w₂ w₃ z₂ z₃) := by
  rfl

/-- Applied evaluation identity for `lnnTreeEval4`. -/
@[simp] lemma lnnTreeEval4_apply {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) (w₀ w₁ w₂ w₃ : d → ℝ) (u₀ u₁ : ℝ) (z₀ z₁ z₂ z₃ : d → ℝ) :
    lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ z₀ z₁ z₂ z₃ =
      lnnPairCombine β₂ (fun _ : Unit ↦ u₀) (fun _ : Unit ↦ u₁)
        (fun _ : Unit ↦ lnnPairCombine β₀ w₀ w₁ z₀ z₁)
        (fun _ : Unit ↦ lnnPairCombine β₁ w₂ w₃ z₂ z₃) := by
  rfl

/-- Explicit logistic expansion of the two-level binary LNN evaluation tree. -/
theorem lnnTreeEval4_eq_logistic {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) (w₀ w₁ w₂ w₃ : d → ℝ) (u₀ u₁ : ℝ) (z₀ z₁ z₂ z₃ : d → ℝ) :
    lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ z₀ z₁ z₂ z₃ =
      Real.sigmoid
        (β₂ - u₀ * (1 - lnnPairCombine β₀ w₀ w₁ z₀ z₁) -
          u₁ * (1 - lnnPairCombine β₁ w₂ w₃ z₂ z₃)) := by
  rw [lnnTreeEval4_apply, lnnPairCombine_def]
  simp

/-- The output of the two-level LNN evaluation tree always lies in `(0, 1)`. -/
theorem lnnTreeEval4_mem_Ioo {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) (w₀ w₁ w₂ w₃ : d → ℝ) (u₀ u₁ : ℝ) (z₀ z₁ z₂ z₃ : d → ℝ) :
    lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ z₀ z₁ z₂ z₃ ∈ Set.Ioo 0 1 := by
  rw [lnnTreeEval4_apply]
  exact lnnPairCombine_mem_Ioo _ _ _ _ _

/-- Monotonicity of `lnnTreeEval4` under nonnegative weights at both tree levels. -/
theorem lnnTreeEval4_mono {d : Type*} [Fintype d]
    (β₀ β₁ β₂ : ℝ) {w₀ w₁ w₂ w₃ : d → ℝ} {u₀ u₁ : ℝ}
    {z₀ z₀' z₁ z₁' z₂ z₂' z₃ z₃' : d → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₂ : ∀ i, 0 ≤ w₂ i) (hw₃ : ∀ i, 0 ≤ w₃ i)
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (hz₀ : ∀ i, z₀ i ≤ z₀' i) (hz₁ : ∀ i, z₁ i ≤ z₁' i)
    (hz₂ : ∀ i, z₂ i ≤ z₂' i) (hz₃ : ∀ i, z₃ i ≤ z₃' i) :
    lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ z₀ z₁ z₂ z₃ ≤
      lnnTreeEval4 β₀ β₁ β₂ w₀ w₁ w₂ w₃ u₀ u₁ z₀' z₁' z₂' z₃' := by
  rw [lnnTreeEval4_apply, lnnTreeEval4_apply]
  refine lnnPairCombine_mono β₂ (fun _ ↦ hu₀) (fun _ ↦ hu₁) ?_ ?_
  · intro _
    exact lnnPairCombine_mono β₀ hw₀ hw₁ hz₀ hz₁
  · intro _
    exact lnnPairCombine_mono β₁ hw₂ hw₃ hz₂ hz₃

end LNNEvaluation

/-! ### 3. Semantic Distortion and Semantic Message Space -/

section SemanticDistortionSpace

/-- Semantic distortion `E_t(z, ẑ)` is always nonnegative (`main.tex:807`). -/
theorem semanticDistortion_nonneg {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z zHat : W) :
    0 ≤ semanticDistortion L Φ z zHat := by
  rw [semanticDistortion_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Semantic distortion `E_t(z, ẑ)` is symmetric in `z` and `ẑ`. -/
theorem semanticDistortion_symm {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z zHat : W) :
    semanticDistortion L Φ z zHat = semanticDistortion L Φ zHat z := by
  rw [semanticDistortion_def, semanticDistortion_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Semantic distortion vanishes on identical state descriptions. -/
@[simp] theorem semanticDistortion_self {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z : W) :
    semanticDistortion L Φ z z = 0 := by
  rw [semanticDistortion_def]
  simp

/-- Semantic distortion vanishes if and only if all `L` logical formulas agree on `z` and `ẑ`. -/
theorem semanticDistortion_eq_zero_iff {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z zHat : W) :
    semanticDistortion L Φ z zHat = 0 ↔ ∀ i : Fin L, Φ z i = Φ zHat i := by
  rw [semanticDistortion_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Membership in `semanticMessageSpace` is reflexive (`main.tex:817`). -/
theorem semanticMessageSpace_refl {W : Type*} (H : W → Finset W) (z : W) :
    z ∈ semanticMessageSpace H z := by
  simp

/-- Membership in `semanticMessageSpace` is symmetric. -/
theorem semanticMessageSpace_symm {W : Type*} (H : W → Finset W) {z zHat : W}
    (h : zHat ∈ semanticMessageSpace H z) :
    z ∈ semanticMessageSpace H zHat := by
  simp only [mem_semanticMessageSpace_iff] at h ⊢
  exact h.symm

/-- Membership in `semanticMessageSpace` is transitive. -/
theorem semanticMessageSpace_trans {W : Type*} (H : W → Finset W) {z₀ z₁ z₂ : W}
    (h₁ : z₁ ∈ semanticMessageSpace H z₀) (h₂ : z₂ ∈ semanticMessageSpace H z₁) :
    z₂ ∈ semanticMessageSpace H z₀ := by
  simp only [mem_semanticMessageSpace_iff] at h₁ h₂ ⊢
  exact h₂.trans h₁

/-- Membership in `semanticMessageSpace H` induces an equivalence relation on `W`. -/
theorem equivalence_semanticMessageSpace {W : Type*} (H : W → Finset W) :
    Equivalence (fun z zHat : W ↦ zHat ∈ semanticMessageSpace H z) where
  refl := semanticMessageSpace_refl H
  symm := @fun _ _ h ↦ semanticMessageSpace_symm H h
  trans := @fun _ _ _ h₁ h₂ ↦ semanticMessageSpace_trans H h₁ h₂

/-- When logical conclusions `Φ` factor through the semantic support `H`, every state `ẑ` in the
semantic message space of `z` incurs zero semantic distortion (`main.tex:817`). -/
theorem semanticDistortion_eq_zero_of_mem_semanticMessageSpace {W : Type*}
    (H : W → Finset W) (L : ℕ) (Φ : W → Fin L → ℝ)
    (hFactor : ∃ ψ : Finset W → Fin L → ℝ, ∀ w : W, Φ w = ψ (H w))
    {z zHat : W} (hz : zHat ∈ semanticMessageSpace H z) :
    semanticDistortion L Φ z zHat = 0 := by
  rcases hFactor with ⟨ψ, hψ⟩
  rw [mem_semanticMessageSpace_iff] at hz
  rw [semanticDistortion_eq_zero_iff]
  intro i
  rw [hψ z, hψ zHat, hz]

/-- Whenever logical conclusions `Φ` and semantic information `S` factor through the copresheaf
support `H`, the exact semantic message space is contained in the `δ`-thresholded semantic message
space for every `δ ≥ 0` (`main.tex:815-817`). -/
theorem semanticMessageSpace_subset_deltaSemanticMessageSpace {W : Type*}
    (H : W → Finset W) (L : ℕ) (Φ : W → Fin L → ℝ) (S : W → ℝ)
    (hPhi : ∃ ψ : Finset W → Fin L → ℝ, ∀ w : W, Φ w = ψ (H w))
    (hS : ∃ σ : Finset W → ℝ, ∀ w : W, S w = σ (H w))
    {δ : ℝ} (hδ : 0 ≤ δ) (z : W) :
    semanticMessageSpace H z ⊆ deltaSemanticMessageSpace L Φ S δ z := by
  intro zHat hz
  rw [mem_deltaSemanticMessageSpace_iff]
  refine ⟨?_, ?_⟩
  · rw [semanticDistortion_eq_zero_of_mem_semanticMessageSpace H L Φ hPhi hz]
    exact hδ
  · rcases hS with ⟨σ, hσ⟩
    rw [mem_semanticMessageSpace_iff] at hz
    rw [hσ z, hσ zHat, hz]
    ring

end SemanticDistortionSpace

/-! ### 4. Causal Influence and Semantic Effectiveness -/

section CausalInfluenceAndEffectiveness

/-- Channel-induced action distribution `∑ x, ∑ ẑ, p(x | u) * p(ẑ | x) * p(a | ẑ)` obtained by
marginalizing over the noisy channel output `x` and reconstructed state `ẑ` (`main.tex:830`). -/
def channelInducedActionDist {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (pDec : X → W → ℝ) (pAct : W → A → ℝ) (u : U) (a : A) : ℝ :=
  ∑ x : X, ∑ zHat : W, pChan u x * pDec x zHat * pAct zHat a

/-- Definitional unfolding of `channelInducedActionDist`. -/
lemma channelInducedActionDist_def {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (pDec : X → W → ℝ) (pAct : W → A → ℝ) :
    channelInducedActionDist pChan pDec pAct =
      fun u a ↦ ∑ x : X, ∑ zHat : W, pChan u x * pDec x zHat * pAct zHat a := by
  rfl

/-- Applied evaluation identity for `channelInducedActionDist`. -/
@[simp] lemma channelInducedActionDist_apply {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (pDec : X → W → ℝ) (pAct : W → A → ℝ) (u : U) (a : A) :
    channelInducedActionDist pChan pDec pAct u a =
      ∑ x : X, ∑ zHat : W, pChan u x * pDec x zHat * pAct zHat a := by
  rfl

/-- Marginalizing valid channel, decoder, and action transition kernels yields a valid probability
distribution over actions `A` (`main.tex:830`). -/
theorem isProbDist_channelInducedActionDist {U X W A : Type*}
    [Fintype X] [Fintype W] [Fintype A]
    {pChan : U → X → ℝ} {pDec : X → W → ℝ} {pAct : W → A → ℝ}
    (hChan : ∀ u, IsProbDist (pChan u)) (hDec : ∀ x, IsProbDist (pDec x))
    (hAct : ∀ zHat, IsProbDist (pAct zHat)) (u : U) :
    IsProbDist (channelInducedActionDist pChan pDec pAct u) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun zHat _ ↦ ?_
    exact mul_nonneg (mul_nonneg ((hChan u).nonneg x) ((hDec x).nonneg zHat))
      ((hAct zHat).nonneg a)
  · simp only [channelInducedActionDist_apply]
    rw [Finset.sum_comm]
    calc
      ∑ x : X, ∑ a : A, ∑ zHat : W, pChan u x * pDec x zHat * pAct zHat a
        = ∑ x : X, ∑ zHat : W, ∑ a : A, (pChan u x * pDec x zHat) * pAct zHat a := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x : X, ∑ zHat : W, (pChan u x * pDec x zHat) * ∑ a : A, pAct zHat a := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun zHat _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ x : X, pChan u x * ∑ zHat : W, pDec x zHat := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [fun zHat ↦ (hAct zHat).sum_eq_one, mul_one, ← Finset.mul_sum]
      _ = ∑ x : X, pChan u x := by
          simp_rw [fun x ↦ (hDec x).sum_eq_one, mul_one]
      _ = 1 := (hChan u).sum_eq_one

/-- Action distribution induced by passing signal `u` through channel `pChan`, decoding `x`
via DNN decoder `gEta : X → U` (`main.tex:773`), and inferring state via `pInf` (`main.tex:830`). -/
def dnnChannelInducedActionDist {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (gEta : X → U) (pInf : U → W → ℝ) (pAct : W → A → ℝ)
    (u : U) (a : A) : ℝ :=
  channelInducedActionDist pChan (fun x zHat ↦ pInf (gEta x) zHat) pAct u a

/-- Definitional unfolding of `dnnChannelInducedActionDist`. -/
lemma dnnChannelInducedActionDist_def {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (gEta : X → U) (pInf : U → W → ℝ) (pAct : W → A → ℝ) :
    dnnChannelInducedActionDist pChan gEta pInf pAct =
      channelInducedActionDist pChan (fun x zHat ↦ pInf (gEta x) zHat) pAct := by
  rfl

/-- Applied evaluation identity for `dnnChannelInducedActionDist`. -/
@[simp] lemma dnnChannelInducedActionDist_apply {U X W A : Type*} [Fintype X] [Fintype W]
    (pChan : U → X → ℝ) (gEta : X → U) (pInf : U → W → ℝ) (pAct : W → A → ℝ)
    (u : U) (a : A) :
    dnnChannelInducedActionDist pChan gEta pInf pAct u a =
      ∑ x : X, ∑ zHat : W, pChan u x * pInf (gEta x) zHat * pAct zHat a := by
  rfl

/-- Composing valid channel, DNN decoder `gEta`, inference kernel `pInf`, and action policy `pAct`
yields a valid probability distribution over actions `A` (`main.tex:773, 830`). -/
theorem isProbDist_dnnChannelInducedActionDist {U X W A : Type*}
    [Fintype X] [Fintype W] [Fintype A]
    {pChan : U → X → ℝ} (gEta : X → U) {pInf : U → W → ℝ} {pAct : W → A → ℝ}
    (hChan : ∀ u, IsProbDist (pChan u)) (hInf : ∀ uHat, IsProbDist (pInf uHat))
    (hAct : ∀ zHat, IsProbDist (pAct zHat)) (u : U) :
    IsProbDist (dnnChannelInducedActionDist pChan gEta pInf pAct u) :=
  isProbDist_channelInducedActionDist hChan (fun x ↦ hInf (gEta x)) hAct u

/-- Causal influence `C_t = D_KL(pIdeal || pRec)` is nonnegative whenever `pIdeal` and `pRec`
are probability distributions with `supp pIdeal ⊆ supp pRec` (`main.tex:830`). -/
theorem causalInfluence_nonneg {A : Type*} [Fintype A] {pIdeal pRec : A → ℝ}
    (hpIdeal : IsProbDist pIdeal) (hpRec : IsProbDist pRec)
    (hsupp : ∀ a, pRec a = 0 → pIdeal a = 0) :
    0 ≤ causalInfluence pIdeal pRec := by
  rw [causalInfluence_def]
  exact discreteKLDiv_nonneg hpIdeal.nonneg hpRec.nonneg
    hpIdeal.sum_eq_one hpRec.sum_eq_one hsupp

/-- Nonnegativity of causal influence against a channel-induced reconstructed action distribution.
-/
theorem causalInfluence_channelInduced_nonneg {U X W A : Type*}
    [Fintype X] [Fintype W] [Fintype A]
    {pIdeal : A → ℝ} {pChan : U → X → ℝ} {pDec : X → W → ℝ} {pAct : W → A → ℝ}
    (hpIdeal : IsProbDist pIdeal) (hChan : ∀ u, IsProbDist (pChan u))
    (hDec : ∀ x, IsProbDist (pDec x)) (hAct : ∀ zHat, IsProbDist (pAct zHat)) (u : U)
    (hsupp : ∀ a, channelInducedActionDist pChan pDec pAct u a = 0 → pIdeal a = 0) :
    0 ≤ causalInfluence pIdeal (channelInducedActionDist pChan pDec pAct u) :=
  causalInfluence_nonneg hpIdeal (isProbDist_channelInducedActionDist hChan hDec hAct u) hsupp

/-- Nonnegativity of causal influence against the DNN-decoded channel action distribution
(`main.tex:830`). -/
theorem causalInfluence_dnnChannel_nonneg {U X W A : Type*}
    [Fintype X] [Fintype W] [Fintype A]
    {pIdeal : A → ℝ} {pChan : U → X → ℝ} (gEta : X → U) {pInf : U → W → ℝ} {pAct : W → A → ℝ}
    (hpIdeal : IsProbDist pIdeal) (hChan : ∀ u, IsProbDist (pChan u))
    (hInf : ∀ uHat, IsProbDist (pInf uHat)) (hAct : ∀ zHat, IsProbDist (pAct zHat)) (u : U)
    (hsupp : ∀ a, dnnChannelInducedActionDist pChan gEta pInf pAct u a = 0 → pIdeal a = 0) :
    0 ≤ causalInfluence pIdeal (dnnChannelInducedActionDist pChan gEta pInf pAct u) :=
  causalInfluence_nonneg hpIdeal
    (isProbDist_dnnChannelInducedActionDist gEta hChan hInf hAct u) hsupp

/-- Causal influence vanishes when the reconstructed action distribution equals the ideal action
policy. -/
theorem causalInfluence_eq_zero_of_eq {A : Type*} [Fintype A] (p : A → ℝ) :
    causalInfluence p p = 0 := by
  rw [causalInfluence_def, discreteKLDiv_self]

/-- Semantic effectiveness `C'_t = 1 / (1 + C_t)` is strictly positive for `c_t ≥ 0`
(`main.tex:834`). -/
theorem semanticEffectiveness_pos {c_t : ℝ} (hc : 0 ≤ c_t) : 0 < semanticEffectiveness c_t := by
  rw [semanticEffectiveness_def]
  positivity

/-- Semantic effectiveness `C'_t = 1 / (1 + C_t)` is bounded above by `1` for `c_t ≥ 0`. -/
theorem semanticEffectiveness_le_one {c_t : ℝ} (hc : 0 ≤ c_t) : semanticEffectiveness c_t ≤ 1 := by
  rw [semanticEffectiveness_def]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- Semantic effectiveness achieves its maximum `1` if and only if causal influence `c_t = 0`. -/
theorem semanticEffectiveness_eq_one_iff (c_t : ℝ) :
    semanticEffectiveness c_t = 1 ↔ c_t = 0 := by
  rw [semanticEffectiveness_def]
  constructor
  · intro h
    have hne : 1 + c_t ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      norm_num at h
    have h1 : 1 = 1 + c_t := (div_eq_one_iff_eq hne).mp h
    linarith
  · intro h
    subst h
    norm_num

/-- Semantic effectiveness is strictly decreasing in causal influence on `[0, ∞)`
(`main.tex:834`). -/
theorem semanticEffectiveness_strictAntiOn : StrictAntiOn semanticEffectiveness (Set.Ici 0) := by
  intro a ha b hb hab
  rw [semanticEffectiveness_def, semanticEffectiveness_def]
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Semantic reliability `P(E_t(z, ẑ) < δ)` (`main.tex:845, 852`). -/
noncomputable def semanticReliability {Ω W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ) (Φ : W → Fin L → ℝ) (Z ZHat : Ω → W) (δ : ℝ) : ℝ :=
  P.real {ω | semanticDistortion L Φ (Z ω) (ZHat ω) < δ}

/-- Definitional unfolding of `semanticReliability`. -/
lemma semanticReliability_def {Ω W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ) (Φ : W → Fin L → ℝ) (Z ZHat : Ω → W) (δ : ℝ) :
    semanticReliability P L Φ Z ZHat δ =
      P.real {ω | semanticDistortion L Φ (Z ω) (ZHat ω) < δ} := by
  rfl

/-- Semantic reliability equals `1` for `δ > 0` when `Φ` factors through `H` and reconstructions
stay in `semanticMessageSpace H (Z ω)` (`main.tex:819, 852`). -/
theorem semanticReliability_eq_one_of_mem_semanticMessageSpace {Ω W : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : W → Finset W) (L : ℕ) (Φ : W → Fin L → ℝ)
    (hFactor : ∃ ψ : Finset W → Fin L → ℝ, ∀ w : W, Φ w = ψ (H w))
    (Z ZHat : Ω → W) (hMem : ∀ ω : Ω, ZHat ω ∈ semanticMessageSpace H (Z ω))
    {δ : ℝ} (hδ : 0 < δ) :
    semanticReliability P L Φ Z ZHat δ = 1 := by
  rw [semanticReliability_def]
  have huniv : {ω | semanticDistortion L Φ (Z ω) (ZHat ω) < δ} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [semanticDistortion_eq_zero_of_mem_semanticMessageSpace H L Φ hFactor (hMem ω)]
    exact hδ
  rw [huniv]
  exact MeasureTheory.probReal_univ

/-- Semantic reliability constraint `P(E_t(z, ẑ) < δ) ≥ 1 - ε` in Eq. (19c) (`main.tex:852`). -/
theorem one_sub_le_semanticReliability_of_mem_semanticMessageSpace {Ω W : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : W → Finset W)
    (L : ℕ) (Φ : W → Fin L → ℝ)
    (hFactor : ∃ ψ : Finset W → Fin L → ℝ, ∀ w : W, Φ w = ψ (H w))
    (Z ZHat : Ω → W) (hMem : ∀ ω : Ω, ZHat ω ∈ semanticMessageSpace H (Z ω))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) :
    1 - ε ≤ semanticReliability P L Φ Z ZHat δ := by
  rw [semanticReliability_eq_one_of_mem_semanticMessageSpace P H L Φ hFactor Z ZHat hMem hδ]
  linarith

end CausalInfluenceAndEffectiveness

/-! ### 5. GFlowNet Loss, Convexity in Flow, and Refutation of Convexity in Weights -/

section GFlowNetLossSection

/-- GFlowNet flow-matching loss `L_θ(τ)` is always nonnegative (`main.tex:863`). -/
theorem gflowNetLoss_nonneg {S A : Type*} [DecidableEq S]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (F : S → A → ℝ) (R : S → ℝ) :
    0 ≤ gflowNetLoss τ trans incomingAct availAct F R := by
  rw [gflowNetLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- GFlowNet loss vanishes if and only if the flow-matching equation holds at every state
`s' ∈ τ`. -/
theorem gflowNetLoss_eq_zero_iff {S A : Type*} [DecidableEq S]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (F : S → A → ℝ) (R : S → ℝ) :
    gflowNetLoss τ trans incomingAct availAct F R = 0 ↔
      ∀ s' ∈ τ,
        ∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'), F p.1 p.2 =
          R s' + ∑ a' ∈ availAct s', F s' a' := by
  rw [gflowNetLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h s' hs' ↦ ?_, fun h s' hs' ↦ ?_⟩
  · have hsq := h s' hs'
    rw [sq_eq_zero_iff] at hsq
    linarith
  · have heq := h s' hs'
    rw [sq_eq_zero_iff]
    linarith

private lemma sum_ite_eq_ite_exists {α : Type*}
    (s : Finset α) (P : α → Prop) [DecidablePred P] (x : ℝ)
    (huniq : ∀ a₁ ∈ s, P a₁ → ∀ a₂ ∈ s, P a₂ → a₁ = a₂) :
    (∑ a ∈ s, if P a then x else 0) = if ∃ a ∈ s, P a then x else 0 := by
  split_ifs with hex
  · rcases hex with ⟨a₀, ha₀s, ha₀P⟩
    rw [Finset.sum_eq_single a₀]
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha₀P)
    · exact fun a ha hne ↦ ite_eq_right_iff.mpr fun haP ↦
        False.elim (hne (huniq a ha haP a₀ ha₀s ha₀P))
    · exact fun ha₀ ↦ False.elim (ha₀ ha₀s)
  · exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun haP ↦
      False.elim (hex ⟨a, ha, haP⟩)

/-- Trajectory-superposition flow construction (`main.tex:863`, Bengio et al. 2021): summing
trajectory weights `w i` over balanced simple paths `edges i` yields a flow `F` with zero
GFlowNet flow-matching loss `L_θ(τ) = 0`. -/
theorem exists_zero_gflowNetLoss_of_path_superposition {ι S A : Type*}
    [DecidableEq S] [DecidableEq A]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (R : S → ℝ) (T : Finset ι) (w : ι → ℝ) (edges : ι → Finset (S × A))
    (hSub : ∀ i ∈ T, edges i ⊆ incomingAct)
    (hInAtMostOne : ∀ i ∈ T, ∀ s' ∈ τ, ∀ p₁ ∈ edges i, trans p₁.1 p₁.2 = s' →
      ∀ p₂ ∈ edges i, trans p₂.1 p₂.2 = s' → p₁ = p₂)
    (hOutAtMostOne : ∀ i ∈ T, ∀ s' ∈ τ, ∀ a₁ ∈ availAct s', (s', a₁) ∈ edges i →
      ∀ a₂ ∈ availAct s', (s', a₂) ∈ edges i → a₁ = a₂)
    (hBal : ∀ s' ∈ τ, (∑ i ∈ T, if ∃ p ∈ edges i, trans p.1 p.2 = s' then w i else 0) =
      R s' + ∑ i ∈ T, if ∃ a' ∈ availAct s', (s', a') ∈ edges i then w i else 0) :
    let F : S → A → ℝ := fun s a ↦ ∑ i ∈ T, if (s, a) ∈ edges i then w i else 0
    ((∀ i ∈ T, 0 ≤ w i) → ∀ s a, 0 ≤ F s a) ∧
      gflowNetLoss τ trans incomingAct availAct F R = 0 := by
  dsimp only
  refine ⟨fun hw s a ↦ Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
  · split_ifs
    · exact hw i hi
    · exact le_rfl
  · rw [gflowNetLoss_eq_zero_iff]
    intro s' hs'
    have hInEq :
        (∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'),
          ∑ i ∈ T, if p ∈ edges i then w i else 0) =
        ∑ i ∈ T, if ∃ p ∈ edges i, trans p.1 p.2 = s' then w i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [sum_ite_eq_ite_exists _ (fun p ↦ p ∈ edges i) (w i) fun p₁ hp₁ hp₁e p₂ hp₂ hp₂e ↦
        hInAtMostOne i hi s' hs' p₁ hp₁e (Finset.mem_filter.mp hp₁).2
          p₂ hp₂e (Finset.mem_filter.mp hp₂).2]
      exact ite_congr (propext ⟨fun ⟨p, hp, hpe⟩ ↦ ⟨p, hpe, (Finset.mem_filter.mp hp).2⟩,
        fun ⟨p, hpe, htr⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨hSub i hi hpe, htr⟩, hpe⟩⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hOutEq :
        (∑ a' ∈ availAct s', ∑ i ∈ T, if (s', a') ∈ edges i then w i else 0) =
        ∑ i ∈ T, if ∃ a' ∈ availAct s', (s', a') ∈ edges i then w i else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi ↦ sum_ite_eq_ite_exists _ (fun a' ↦ (s', a') ∈ edges i)
        (w i) (hOutAtMostOne i hi s' hs')
    rw [hInEq, hOutEq]
    exact hBal s' hs'

/-- Existence of a zero-loss GFlowNet flow from any balanced superposition of directed paths
(`main.tex:863`). -/
theorem exists_zero_gflowNetLoss {ι S A : Type*} [DecidableEq S] [DecidableEq A]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (R : S → ℝ) (T : Finset ι) (w : ι → ℝ) (edges : ι → Finset (S × A))
    (hSub : ∀ i ∈ T, edges i ⊆ incomingAct)
    (hInAtMostOne : ∀ i ∈ T, ∀ s' ∈ τ, ∀ p₁ ∈ edges i, trans p₁.1 p₁.2 = s' →
      ∀ p₂ ∈ edges i, trans p₂.1 p₂.2 = s' → p₁ = p₂)
    (hOutAtMostOne : ∀ i ∈ T, ∀ s' ∈ τ, ∀ a₁ ∈ availAct s', (s', a₁) ∈ edges i →
      ∀ a₂ ∈ availAct s', (s', a₂) ∈ edges i → a₁ = a₂)
    (hBal : ∀ s' ∈ τ, (∑ i ∈ T, if ∃ p ∈ edges i, trans p.1 p.2 = s' then w i else 0) =
      R s' + ∑ i ∈ T, if ∃ a' ∈ availAct s', (s', a') ∈ edges i then w i else 0) :
    ∃ F : S → A → ℝ, ((∀ i ∈ T, 0 ≤ w i) → ∀ s a, 0 ≤ F s a) ∧
      gflowNetLoss τ trans incomingAct availAct F R = 0 :=
  ⟨_, exists_zero_gflowNetLoss_of_path_superposition τ trans incomingAct availAct R T w edges
    hSub hInAtMostOne hOutAtMostOne hBal⟩

private lemma sq_convex_comb_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- GFlowNet flow-matching loss `F ↦ gflowNetLoss τ trans incomingAct availAct F R` is convex
with respect to the flow function `F : S → A → ℝ` (`main.tex:863`). -/
theorem gflowNetLoss_convex_in_flow {S A : Type*} [DecidableEq S]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (R : S → ℝ) :
    ConvexOn ℝ Set.univ (fun F : S → A → ℝ ↦ gflowNetLoss τ trans incomingAct availAct F R) := by
  refine ⟨convex_univ, fun F₁ _ F₂ _ a b ha hb hab ↦ ?_⟩
  simp only [gflowNetLoss_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  have hlin :
      (∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'),
          (a • F₁ + b • F₂) p.1 p.2) - R s' -
        ∑ a' ∈ availAct s', (a • F₁ + b • F₂) s' a' =
      a * ((∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'), F₁ p.1 p.2) - R s' -
        ∑ a' ∈ availAct s', F₁ s' a') +
      b * ((∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'), F₂ p.1 p.2) - R s' -
        ∑ a' ∈ availAct s', F₂ s' a') := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR : R s' = a * R s' + b * R s' := by
      calc R s' = (a + b) * R s' := by rw [hab, one_mul]
        _ = a * R s' + b * R s' := add_mul a b (R s')
    linarith
  rw [hlin]
  exact sq_convex_comb_le ha hb hab

private lemma gflowNetLoss_twoState_eval (c : ℝ) :
    gflowNetLoss ({(1 : Fin 2)} : Finset (Fin 2)) (fun _ (_ : Unit) ↦ (1 : Fin 2))
        ({((0 : Fin 2), ())} : Finset (Fin 2 × Unit)) (fun _ ↦ (∅ : Finset Unit))
        (fun _ _ ↦ c) (fun s ↦ if s = 1 then (1 : ℝ) else 0) = (c - 1) ^ 2 := by
  rw [gflowNetLoss_def]
  simp

/-- **Refutation of Weight-Space Convexity (`main.tex:868`)**: on a single-edge acyclic
2-state trajectory (`0 → 1`, initial state `0 ∉ τ`, `τ = {1}`, non-terminal reward `R 0 = 0`,
terminal reward `R 1 = 1`), bilinearly parameterizing the flow by two-layer neural weights
`F (w₁, w₂) _ _ := w₁ * w₂` makes the GFlowNet loss non-convex in weights `w : ℝ × ℝ`. Both
`w = (1, 1)` and `w = (-1, -1)` realize valid nonnegative flows with zero loss, whereas their
midpoint `(0, 0)` has loss `1 > 0`. -/
theorem gflowNetLoss_not_convex_in_weights :
    ¬ ConvexOn ℝ Set.univ
      (fun w : ℝ × ℝ ↦
        gflowNetLoss ({(1 : Fin 2)} : Finset (Fin 2))
          (fun _ (_ : Unit) ↦ (1 : Fin 2))
          ({((0 : Fin 2), ())} : Finset (Fin 2 × Unit))
          (fun _ ↦ (∅ : Finset Unit))
          (fun _ _ ↦ w.1 * w.2)
          (fun s ↦ if s = 1 then (1 : ℝ) else 0)) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ ((1 : ℝ), (1 : ℝ))) (Set.mem_univ ((-1 : ℝ), (-1 : ℝ)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (-1 : ℝ)) =
      ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
  rw [hcomb] at hmid
  dsimp only at hmid
  rw [gflowNetLoss_twoState_eval, gflowNetLoss_twoState_eval, gflowNetLoss_twoState_eval] at hmid
  simp only [smul_eq_mul] at hmid
  norm_num at hmid

/-- Even when restricted to the strictly positive convex weight orthant `(0, ∞) × (0, ∞)` (where
all weights and flows are strictly positive), the GFlowNet loss in bilinear weights fails
convexity via `(2, 1 / 2)` and `(1 / 2, 2)` and midpoint `(5 / 4, 5 / 4)` (`main.tex:868`). -/
theorem gflowNetLoss_not_convex_on_pos_weights :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun w : ℝ × ℝ ↦
        gflowNetLoss ({(1 : Fin 2)} : Finset (Fin 2))
          (fun _ (_ : Unit) ↦ (1 : Fin 2))
          ({((0 : Fin 2), ())} : Finset (Fin 2 × Unit))
          (fun _ ↦ (∅ : Finset Unit))
          (fun _ _ ↦ w.1 * w.2)
          (fun s ↦ if s = 1 then (1 : ℝ) else 0)) := by
  intro hconv
  have hx : ((2 : ℝ), (1 / 2 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  have hy : ((1 / 2 : ℝ), (2 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  have hmid := hconv.2 hx hy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((2 : ℝ), (1 / 2 : ℝ)) + (1 / 2 : ℝ) • ((1 / 2 : ℝ), (2 : ℝ)) =
      ((5 / 4 : ℝ), (5 / 4 : ℝ)) := by ext <;> norm_num
  rw [hcomb] at hmid
  dsimp only at hmid
  rw [gflowNetLoss_twoState_eval, gflowNetLoss_twoState_eval, gflowNetLoss_twoState_eval] at hmid
  simp only [smul_eq_mul] at hmid
  norm_num at hmid

/-- Full listener objective `C_t + L_ψ` (Eq. (19b), `main.tex:851`) with valid probability
distributions and positive terminal semantic reward is likewise non-convex in neural weights,
even on the positive weight orthant `(0, ∞) × (0, ∞)`. -/
theorem listenerObjective_not_convex_in_weights :
    ∃ (pIdeal : Bool → ℝ), IsProbDist pIdeal ∧
      ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun w : ℝ × ℝ ↦
          causalInfluence pIdeal pIdeal +
            gflowNetLoss ({(1 : Fin 2)} : Finset (Fin 2))
              (fun _ (_ : Unit) ↦ (1 : Fin 2))
              ({((0 : Fin 2), ())} : Finset (Fin 2 × Unit))
              (fun _ ↦ (∅ : Finset Unit))
              (fun _ _ ↦ w.1 * w.2)
              (fun s ↦ if s = 1 then (1 : ℝ) else 0)) := by
  refine ⟨fun _ ↦ 1 / 2, isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩, ?_⟩
  simp only [causalInfluence_eq_zero_of_eq, zero_add]
  exact gflowNetLoss_not_convex_on_pos_weights

end GFlowNetLossSection

/-! ### 6. SHAPES Illustrative State-Space Counting and Branching -/

section ShapesIllustrative

/-- Full SHAPES object state `(shape, color, style)` with `4` shapes, `4` colors, and `4` styles
(`Shape_color_style.eps.png`, `main.tex:919`). -/
abbrev ShapesState : Type := Fin 4 × Fin 4 × Fin 4

/-- Relevant `(shape, color)` projection for task `τ₁`, ignoring `style` (`main.tex:919`). -/
abbrev ShapesRelevant : Type := Fin 4 × Fin 4

/-- First-level two-object shape branching `z₀, ..., z₇` (`LogicalReasoning.eps.png`,
`main.tex:919`). -/
abbrev ShapesTwoObjLevel1 : Type := Fin 2 × Fin 4

/-- Two-object `(shape, color)` reasoning leaves `a₀, ..., a₃₁` (`LogicalReasoning.eps.png`). -/
abbrev ShapesTwoObjBranching : Type := Fin 2 × Fin 4 × Fin 4

/-- Projection forgetting the irrelevant `style` attribute in task `τ₁` (`main.tex:919`). -/
def shapesRelevantProj (s : ShapesState) : ShapesRelevant := (s.1, s.2.1)

/-- Definitional unfolding of `shapesRelevantProj`. -/
lemma shapesRelevantProj_def : shapesRelevantProj = fun s : ShapesState ↦ (s.1, s.2.1) := by rfl

/-- Applied evaluation identity for `shapesRelevantProj`. -/
@[simp] lemma shapesRelevantProj_apply (s : ShapesState) :
    shapesRelevantProj s = (s.1, s.2.1) := by rfl

/-- Four-conclusion semantic quotient partitioning the `16` relevant states into `4` fibers of
size `4` (`main.tex:919`). -/
def shapesSemanticQuotient (r : ShapesRelevant) : Fin 4 := r.1

/-- Definitional unfolding of `shapesSemanticQuotient`. -/
lemma shapesSemanticQuotient_def : shapesSemanticQuotient = fun r : ShapesRelevant ↦ r.1 := by rfl

/-- Applied evaluation identity for `shapesSemanticQuotient`. -/
@[simp] lemma shapesSemanticQuotient_apply (r : ShapesRelevant) :
    shapesSemanticQuotient r = r.1 := by rfl

/-- There are `64 = 2^6` full SHAPES state descriptions (`main.tex:919`). -/
theorem card_shapesState : Fintype.card ShapesState = 64 ∧ Fintype.card ShapesState = 2 ^ 6 := by
  simp

/-- There are `16 = 2^4` relevant `(shape, color)` state descriptions (`main.tex:919`). -/
theorem card_shapesRelevant :
    Fintype.card ShapesRelevant = 16 ∧ Fintype.card ShapesRelevant = 2 ^ 4 := by
  simp

/-- Forgetting `style` maps `ShapesState` surjectively onto `ShapesRelevant`. -/
theorem shapesRelevantProj_surjective : Function.Surjective shapesRelevantProj :=
  fun r ↦ ⟨(r.1, r.2, 0), rfl⟩

/-- Each relevant `(shape, color)` state corresponds to `4` full states differing in `style`. -/
theorem card_shapesRelevantProj_fiber (r : ShapesRelevant) :
    Fintype.card {s : ShapesState // shapesRelevantProj s = r} = 4 := by
  rcases r with ⟨r₁, r₂⟩
  let e : {s : ShapesState // shapesRelevantProj s = (r₁, r₂)} ≃ Fin 4 :=
    { toFun := fun s ↦ s.1.2.2
      invFun := fun st ↦ ⟨(r₁, r₂, st), rfl⟩
      left_inv := fun ⟨⟨sh, co, st⟩, h⟩ ↦ by
        simp only [shapesRelevantProj_apply, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr e

/-- The `4`-conclusion semantic quotient has `4 = 2^2` outputs, requiring `2` bits
(`main.tex:919`). -/
theorem card_shapesConclusion :
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 4) = 2 ^ 2 := by
  simp

/-- Each semantic conclusion corresponds to a fiber of `4` relevant `(shape, color)` states
(`main.tex:919`). -/
theorem card_shapesSemanticQuotient_fiber (q : Fin 4) :
    Fintype.card {r : ShapesRelevant // shapesSemanticQuotient r = q} = 4 := by
  let e : {r : ShapesRelevant // shapesSemanticQuotient r = q} ≃ Fin 4 :=
    { toFun := fun r ↦ r.1.2
      invFun := fun c ↦ ⟨(q, c), rfl⟩
      left_inv := fun ⟨⟨sh, co⟩, h⟩ ↦ by
        simp only [shapesSemanticQuotient_apply] at h
        cases h
        rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr e

/-- Level 1 of the two-object SHAPES reasoning tree has `8` states `z₀, ..., z₇`
(`LogicalReasoning.eps.png`, `main.tex:919`). -/
theorem card_shapesTwoObjLevel1 : Fintype.card ShapesTwoObjLevel1 = 8 := by simp

/-- The two-object `4 × 4` shape-color LNN branching tree has `32` leaf answers `a₀, ..., a₃₁`
(`LogicalReasoning.eps.png`). -/
theorem card_shapesTwoObjBranching : Fintype.card ShapesTwoObjBranching = 32 := by simp

end ShapesIllustrative

end Papers.arxiv_2210_12040
