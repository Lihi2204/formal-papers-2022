module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v3), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.TwoModuleSeparation
public import Papers.arxiv_2211_03274.TwoModuleCut
public import Papers.arxiv_2211_03274.ThreeModule

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Illustrative DAG and Cut-Posterior Examples

This module formalizes concrete DAG and Markov-density examples from Yang Liu and
Robert J. B. Goudie, *"A General Framework for Cutting Feedback within Modularised Bayesian
Inference"* (`arXiv:2211.03274v3`), under standard Lean axioms:

1. **Generic two-module model (Appendix B, Fig. 8)**: `genericTwoModDAG` on `GenericTwoModNode`,
Rule 1
   modules $\Psi_A = \{\varphi, Z\}$ and $\Psi_B = \{\theta, \varphi, Y\}$, mutual precedence,
   cut-sub-graphs Fig. 8(b,c), and Markov-density factorizations `jointDensity_genericTwoMod`,
   `cutAB_genericTwoMod_eq`, and `cutBA_genericTwoMod_eq`.
2. **Epidemiological measurement-error example (Sections 2.2–2.5, Fig. 1)**: dashed `epiDashedDAG`
   (`modulePosterior_epiDashed_eq`, `marginalize_modulePosterior_epiDashed_beta`,
   `withinModuleCut_epiDashed_eq`); full `epiDAG`, dashed-module minimal self-containment
   `isMinimallySelfContainedDAGModule_epiDashedModule`, support posterior
   `selfContainedSupportPosterior_epiSolid_eq`, Lemma 2 `condDensity_epiTwo_eq_standard`,
   Theorem 1 (`modulePosterior_epiTwoObsA_eq`, `modulePosterior_epiTwoObsB_eq`), Rule 4
   (`twoModuleCutBA_epiTwo_eq`, `twoModuleCutAB_epiTwo_eq_modulePosterior`), and three-module cut
   (`threeModPair_epi`, `threeModCutChain_epiThree_eq`, `threeModCutChain_epiThree_factors_eq`).
3. **Salmonella source attribution model (Section 3.1, Fig. 9)**: six-node DAG
   `salmonellaDAG` on `SalmonellaNode`, multiplicative scale non-identifiability of
   `salmonellaMeanCount`, and exact normalization `marginalize_salmonellaCombinedCut_eq_one` of
   `salmonellaCombinedCut`.
4. **Rule 3 4-node counterexample (`README.md#formalization-notes` Item 2)**:
   `exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior` on `Fin 4` satisfying strict
   precedence $A \rightharpoonup B$ and strict pruning `cutSubgraph G (ruleOneModule G X X_A)ᶜ ≠ G`.

## Main declarations

- `Papers.arxiv_2211_03274.GenericTwoModNode`, `Papers.arxiv_2211_03274.genericTwoModDAG`,
  `Papers.arxiv_2211_03274.jointDensity_genericTwoMod`,
  `Papers.arxiv_2211_03274.cutAB_genericTwoMod_eq`,
  `Papers.arxiv_2211_03274.cutBA_genericTwoMod_eq`
- `Papers.arxiv_2211_03274.EpiDashedNode`, `Papers.arxiv_2211_03274.epiDashedDAG`,
  `Papers.arxiv_2211_03274.isMinimallySelfContainedDAGModule_epiDashed`,
  `Papers.arxiv_2211_03274.modulePosterior_epiDashed_eq`,
  `Papers.arxiv_2211_03274.marginalize_modulePosterior_epiDashed_beta`,
  `Papers.arxiv_2211_03274.withinModuleCut_epiDashed_eq`,
  `Papers.arxiv_2211_03274.EpiNode`, `Papers.arxiv_2211_03274.epiDAG`,
  `Papers.arxiv_2211_03274.ruleOneModule_epiDashedModule`,
  `Papers.arxiv_2211_03274.isMinimallySelfContainedDAGModule_epiDashedModule`,
  `Papers.arxiv_2211_03274.isSelfContainedDAGModule_epiSolidSupportModule`,
  `Papers.arxiv_2211_03274.selfContainedSupportPosterior_epiSolid_eq`,
  `Papers.arxiv_2211_03274.condDensity_epiTwo_eq_standard`,
  `Papers.arxiv_2211_03274.modulePosterior_epiTwoObsA_eq`,
  `Papers.arxiv_2211_03274.modulePosterior_epiTwoObsB_eq`,
  `Papers.arxiv_2211_03274.twoModuleCutBA_epiTwo_eq`,
  `Papers.arxiv_2211_03274.twoModuleCutAB_epiTwo_eq_modulePosterior`,
  `Papers.arxiv_2211_03274.modulePrecedes_epiThree_A_BC`,
  `Papers.arxiv_2211_03274.threeModPair_epi`,
  `Papers.arxiv_2211_03274.threeModCutChain_epiThree_eq`,
  `Papers.arxiv_2211_03274.threeModCutChain_epiThree_factors_eq`
- `Papers.arxiv_2211_03274.SalmonellaNode`, `Papers.arxiv_2211_03274.salmonellaDAG`,
  `Papers.arxiv_2211_03274.salmonellaMeanCount`,
  `Papers.arxiv_2211_03274.salmonellaCombinedCut`,
  `Papers.arxiv_2211_03274.marginalize_salmonellaCombinedCut_eq_one`
- `Papers.arxiv_2211_03274.exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior`

## Formalization Notes

- **Item 2** (`README.md#formalization-notes`): in Rule 3 (`\label{Ar3}`, Section 2.3.3,
  line 597 of `arXiv:2211.03274v3`), `cutSubgraph G (ruleOneModule G X X_A)ᶜ` retains edges inside
  `ruleOneModule G X X_A` into boundary observables $X_A \setminus X_A^\ast$, so the standard
  conditional density under the cut-sub-graph can differ from `modulePosterior`
  (`exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior`, proved on `Fin 4` under strict
  precedence $A \rightharpoonup B$ and strict edge removal). See `TwoModuleCut.lean` for the exact
  boundary-disjointness repairs and `G.deleteInEdges (X \ X_A)` surgical-graph equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Finset Function MeasureTheory Relation
open scoped ENNReal

section DagAndDensityHelpers
private lemma isAcyclic_of_rank {V : Type*} {G : Digraph V} (r : V → ℕ)
    (hr : ∀ {u v : V}, G.Adj u v → r u < r v) : G.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen G.Adj u v → r u < r v := by
    intro u v huv; induction huv with
    | single h => exact hr h
    | tail _ h ih => exact ih.trans (hr h)
  exact fun _ hvv ↦ (hlt hvv).ne rfl
private lemma mem_ruleOneModule_iff_of_no_two_step {V : Type*} {G : Digraph V}
    (hno : ∀ {a b c : V}, G.Adj a b → ¬ G.Adj b c) (X X_star : Set V) (u : V) :
    u ∈ ruleOneModule G X X_star ↔ u ∈ X_star ∨ ∃ v ∈ X_star, G.Adj u v := by
  rw [mem_ruleOneModule_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, huv⟩; induction huv using ReflTransGen.head_induction_on with
    | refl => exact .inl hv
    | head hxy _ ih =>
      rcases ih with hy | ⟨w, _, hyw⟩
      · exact .inr ⟨_, hy, hxy.2⟩
      · exact (hno hxy.2 hyw).elim
  · rintro (hu | ⟨v, hv, huv⟩)
    · exact ⟨u, hu, .refl⟩
    · exact ⟨v, hv, .single ⟨fun h ↦ h.2 hv, huv⟩⟩
private lemma mem_ruleOneModule_iff_of_no_three_step {V : Type*} {G : Digraph V}
    (hno : ∀ {a b c d : V}, G.Adj a b → G.Adj b c → ¬ G.Adj c d) (X X_star : Set V) (u : V) :
    u ∈ ruleOneModule G X X_star ↔ u ∈ X_star ∨ (∃ v ∈ X_star, G.Adj u v) ∨
      (∃ w, w ∉ X \ X_star ∧ G.Adj u w ∧ ∃ v ∈ X_star, G.Adj w v) := by
  rw [mem_ruleOneModule_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, huv⟩; induction huv using ReflTransGen.head_induction_on with
    | refl => exact .inl hv
    | head hxy _ ih =>
      rcases ih with hy | ⟨z, hz, hyz⟩ | ⟨w, _, hyw, z, _, hwz⟩
      · exact .inr (.inl ⟨_, hy, hxy.2⟩)
      · exact .inr (.inr ⟨_, hxy.1, hxy.2, z, hz, hyz⟩)
      · exact (hno hxy.2 hyw hwz).elim
  · rintro (hu | ⟨v, hv, huv⟩ | ⟨w, hw, huw, v, hv, hwv⟩)
    · exact ⟨u, hu, .refl⟩
    · exact ⟨v, hv, .single ⟨fun h ↦ h.2 hv, huv⟩⟩
    · exact ⟨v, hv, .head ⟨hw, huw⟩ (.single ⟨fun h ↦ h.2 hv, hwv⟩)⟩
private lemma subFactorProd_insert {V : Type*} [Fintype V] {G : Digraph V} {Ω : V → Type*}
    [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel G Ω) {a : V} {S : Set V} (ha : a ∉ S)
    (x : ∀ v, Ω v) :
    M.subFactorProd (insert a S) x = M.factor a x * M.subFactorProd S x := by
  rw [← Set.singleton_union, M.subFactorProd_union_of_disjoint
    (Set.disjoint_singleton_left.mpr ha), M.subFactorProd_singleton]
private lemma measurable_updateSlice_prod {V : Type*} {Ω : V → Type*}
    [∀ v, MeasurableSpace (Ω v)] (S : Set V) :
    Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ updateSlice S p.1 p.2) := by
  rw [measurable_pi_iff]; intro v
  by_cases hv : v ∈ S
  · have hm : Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ p.2 ⟨v, hv⟩) :=
      (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_snd
    simpa [hv] using hm
  · have hm : Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ p.1 v) :=
      (measurable_pi_apply v).comp measurable_fst
    simpa [hv] using hm
private lemma measurable_marginalize_subFactorProd {V : Type*} [Fintype V]
    {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel G Ω) (S C : Set V) :
    Measurable (M.marginalize S (M.subFactorProd C)) := by
  have heq : M.marginalize S (M.subFactorProd C) = fun x ↦
      (∫⁻ w : (∀ v : S, Ω v.1),
        ENNReal.ofReal (M.subFactorProd C (updateSlice S x w))
        ∂(M.sliceMeasure S)).toReal := by
    ext x
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ M.subFactorProd_nonneg C _)
      ((M.subFactorProd_measurable C).comp (measurable_updateSlice S x)).aestronglyMeasurable
  rw [heq]
  exact (((M.subFactorProd_measurable C).comp
    (measurable_updateSlice_prod S)).ennreal_ofReal.lintegral_prod_right').ennreal_toReal
private lemma lintegral_div_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ z, 0 ≤ f z) (hI : ∫ z, f z ∂μ ≠ 0) :
    (∫⁻ z, ENNReal.ofReal (f z / ∫ w, f w ∂μ) ∂μ) = 1 := by
  have hint : Integrable f μ := by_contra fun h ↦ hI (integral_undef h)
  have hpos : 0 < ∫ w, f w ∂μ := lt_of_le_of_ne (integral_nonneg hf_nn) hI.symm
  have hfin : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mp hint.2
  have hlin : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = ENNReal.ofReal (∫ w, f w ∂μ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable,
      ENNReal.ofReal_toReal hfin.ne]
  have hpoint : ∀ z, ENNReal.ofReal (f z / ∫ w, f w ∂μ) =
      ENNReal.ofReal (f z) * (ENNReal.ofReal (∫ w, f w ∂μ))⁻¹ := fun z ↦ by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (hf_nn z), ENNReal.ofReal_inv_of_pos hpos]
  simp_rw [hpoint]
  rw [lintegral_mul_const _ hf_meas.ennreal_ofReal, hlin]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
end DagAndDensityHelpers

/-! ### 1. Generic Two-Module Model (Appendix B, Figure 8) -/
section GenericTwoModule
/-- Nodes $\theta$ (`theta`), $\varphi$ (`phi`), $Y$ (`obsY`), and $Z$ (`obsZ`) of Fig. 8. -/
inductive GenericTwoModNode : Type
  | theta | phi | obsY | obsZ
  deriving DecidableEq
instance instFintypeGenericTwoModNode : Fintype GenericTwoModNode :=
  ⟨{.theta, .phi, .obsY, .obsZ}, fun x ↦ by cases x <;> simp⟩
/-- Generic two-module DAG with edges $\theta \to Y$, $\varphi \to Y$, and $\varphi \to Z$. -/
def genericTwoModDAG : Digraph GenericTwoModNode where
  Adj u v := (u = .theta ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsZ)
lemma genericTwoModDAG_def : genericTwoModDAG =
    ⟨fun u v ↦ (u = .theta ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsZ)⟩ := rfl
@[simp, grind =] theorem genericTwoModDAG_adj (u v : GenericTwoModNode) :
    genericTwoModDAG.Adj u v ↔
      (u = .theta ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsZ) := .rfl
/-- Full observable set $X = \{Y, Z\}$ of the generic two-module model. -/
def genericTwoModObs : Set GenericTwoModNode := {.obsY, .obsZ}
lemma genericTwoModObs_def : genericTwoModObs = {.obsY, .obsZ} := rfl
@[simp, grind =] theorem mem_genericTwoModObs_iff (u : GenericTwoModNode) :
    u ∈ genericTwoModObs ↔ u = .obsY ∨ u = .obsZ := .rfl
/-- Primary observable set $X_A^\ast = \{Z\}$ for module $A$. -/
def genericObsA : Set GenericTwoModNode := {.obsZ}
lemma genericObsA_def : genericObsA = {.obsZ} := rfl
@[simp, grind =] theorem mem_genericObsA_iff (u : GenericTwoModNode) :
    u ∈ genericObsA ↔ u = .obsZ := .rfl
/-- Primary observable set $X_B^\ast = \{Y\}$ for module $B$. -/
def genericObsB : Set GenericTwoModNode := {.obsY}
lemma genericObsB_def : genericObsB = {.obsY} := rfl
@[simp, grind =] theorem mem_genericObsB_iff (u : GenericTwoModNode) :
    u ∈ genericObsB ↔ u = .obsY := .rfl
private lemma genericTwoModDAG_no_two_step {a b c : GenericTwoModNode}
    (hab : genericTwoModDAG.Adj a b) : ¬ genericTwoModDAG.Adj b c := by
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
/-- The generic two-module digraph `genericTwoModDAG` is acyclic. -/
theorem isAcyclic_genericTwoModDAG : genericTwoModDAG.IsAcyclic := by
  refine isAcyclic_of_rank (fun | .theta | .phi => 0 | .obsY | .obsZ => 1) ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
/-- Module $\Psi_A = \{\varphi, Z\}$ for $X_A^\ast = \{Z\}$. -/
theorem ruleOneModule_genericObsA :
    ruleOneModule genericTwoModDAG genericTwoModObs genericObsA = {.phi, .obsZ} := by
  ext u; rw [mem_ruleOneModule_iff_of_no_two_step genericTwoModDAG_no_two_step]; cases u <;> simp
/-- Module $\Psi_B = \{\theta, \varphi, Y\}$ for $X_B^\ast = \{Y\}$. -/
theorem ruleOneModule_genericObsB :
    ruleOneModule genericTwoModDAG genericTwoModObs genericObsB = {.theta, .phi, .obsY} := by
  ext u; rw [mem_ruleOneModule_iff_of_no_two_step genericTwoModDAG_no_two_step]; cases u <;> simp
/-- Parameter slice $\Theta_A = \{\varphi\}$ for module $A$. -/
theorem ruleOneParams_genericObsA :
    ruleOneParams genericTwoModDAG genericTwoModObs genericObsA = {.phi} := by
  rw [ruleOneParams_def, ruleOneModule_genericObsA]; ext u; cases u <;> simp
/-- Parameter slice $\Theta_B = \{\theta, \varphi\}$ for module $B$. -/
theorem ruleOneParams_genericObsB :
    ruleOneParams genericTwoModDAG genericTwoModObs genericObsB = {.theta, .phi} := by
  rw [ruleOneParams_def, ruleOneModule_genericObsB]; ext u; cases u <;> simp
/-- Rule 1 core $\Theta_A \cup X_A^\ast = \{\varphi, Z\}$ for module $A$. -/
theorem ruleOneCore_genericObsA :
    ruleOneCore genericTwoModDAG genericTwoModObs genericObsA = {.phi, .obsZ} := by
  have hA : genericObsA ⊆ genericTwoModObs := by rintro u rfl; simp
  rw [ruleOneCore_eq_params_union hA, ruleOneParams_genericObsA, genericObsA_def]
  ext u; cases u <;> simp
/-- Rule 1 core $\Theta_B \cup X_B^\ast = \{\theta, \varphi, Y\}$ for module $B$. -/
theorem ruleOneCore_genericObsB :
    ruleOneCore genericTwoModDAG genericTwoModObs genericObsB = {.theta, .phi, .obsY} := by
  have hB : genericObsB ⊆ genericTwoModObs := by rintro u rfl; simp
  rw [ruleOneCore_eq_params_union hB, ruleOneParams_genericObsB, genericObsB_def]
  ext u; cases u <;> simp
/-- Module intersection $\Psi_{A \cap B} = \{\varphi\}$. -/
theorem moduleInter_genericTwoMod :
    moduleInter genericTwoModDAG genericTwoModObs genericObsA genericObsB = {.phi} := by
  rw [moduleInter_def, ruleOneModule_genericObsA, ruleOneModule_genericObsB]
  ext u; cases u <;> simp
/-- Exclusive variables $\Psi_{A \setminus B} = \{Z\}$ of module $A$. -/
theorem moduleDiff_genericAB :
    moduleDiff genericTwoModDAG genericTwoModObs genericObsA genericObsB = {.obsZ} := by
  rw [moduleDiff_def, ruleOneModule_genericObsA, ruleOneModule_genericObsB]; ext u; cases u <;> simp
/-- Exclusive variables $\Psi_{B \setminus A} = \{\theta, Y\}$ of module $B$. -/
theorem moduleDiff_genericBA :
    moduleDiff genericTwoModDAG genericTwoModObs genericObsB genericObsA = {.theta, .obsY} := by
  rw [moduleDiff_def, ruleOneModule_genericObsB, ruleOneModule_genericObsA]; ext u; cases u <;> simp
/-- Module complement $\Psi_{(A \cup B)^\mathsf{c}} = \emptyset$. -/
theorem moduleCompl_genericTwoMod :
    moduleCompl genericTwoModDAG genericTwoModObs genericObsA genericObsB = ∅ := by
  rw [moduleCompl_def, moduleUnion_def, ruleOneModule_genericObsA, ruleOneModule_genericObsB]
  ext u; cases u <;> simp
/-- Module precedence $A \rightharpoonup B$ holds via $\varphi \to Y$. -/
theorem modulePrecedes_genericAB :
    ModulePrecedes genericTwoModDAG genericTwoModObs genericObsA genericObsB := by
  rw [modulePrecedes_iff, moduleInter_genericTwoMod, moduleDiff_genericBA]
  exact ⟨.phi, by simp, .obsY, by simp, by simp⟩
/-- Module precedence $B \rightharpoonup A$ holds via $\varphi \to Z$. -/
theorem modulePrecedes_genericBA :
    ModulePrecedes genericTwoModDAG genericTwoModObs genericObsB genericObsA := by
  rw [modulePrecedes_iff, moduleInter_comm, moduleInter_genericTwoMod, moduleDiff_genericAB]
  exact ⟨.phi, by simp, .obsZ, by simp, by simp⟩
/-- In $G_{\mathrm{cut}(\Psi_{B \setminus A})}$, the edge $\varphi \to Y$ is removed (Fig. 8(b)). -/
theorem cutSubgraph_generic_fig8b_adj (u v : GenericTwoModNode) :
    (cutSubgraph genericTwoModDAG {.theta, .obsY}).Adj u v ↔
      (u = .theta ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsZ) := by cases u <;> cases v <;> simp
/-- In $G_{\mathrm{cut}(\Psi_{A \setminus B})}$, the edge $\varphi \to Z$ is removed (Fig. 8(c)). -/
theorem cutSubgraph_generic_fig8c_adj (u v : GenericTwoModNode) :
    (cutSubgraph genericTwoModDAG {.obsZ}).Adj u v ↔
      (u = .theta ∧ v = .obsY) ∨ (u = .phi ∧ v = .obsY) := by cases u <;> cases v <;> simp
/-- **Equation (3)**: joint Markov density
$p(\theta, \varphi, Y, Z) = p(\theta) p(\varphi) p(Y \mid \theta, \varphi) p(Z \mid \varphi)$. -/
theorem jointDensity_genericTwoMod {Ω : GenericTwoModNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel genericTwoModDAG Ω) (x : ∀ v, Ω v) :
    M.jointDensity x =
      M.factor .theta x * M.factor .phi x * M.factor .obsY x * M.factor .obsZ x := by
  have huniv : (Set.univ : Set GenericTwoModNode) = {.theta, .phi, .obsY, .obsZ} := by
    ext u; cases u <;> simp
  rw [M.jointDensity_def, huniv, subFactorProd_insert M (by simp),
    subFactorProd_insert M (by simp), subFactorProd_insert M (by simp), M.subFactorProd_singleton]
  ring
/-- Removing $\{\varphi\}$ from `ruleOneCore` of module $B$ leaves $\{\theta, Y\}$. -/
theorem ruleOneCore_genericObsB_diff_phi :
    ruleOneCore genericTwoModDAG genericTwoModObs genericObsB \ {.phi} = {.theta, .obsY} := by
  rw [ruleOneCore_genericObsB]; ext u; cases u <;> simp
/-- **Equation (4a)**: $A \rightharpoonup B$ two-module cut posterior
factorization $p(\theta \mid \varphi, Y) \, p(\varphi \mid Z)$. -/
theorem cutAB_genericTwoMod_eq {Ω : GenericTwoModNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel genericTwoModDAG Ω) (x : ∀ v, Ω v) :
    M.moduleCondPosterior genericTwoModObs genericObsB {.phi} x *
        M.modulePosterior genericTwoModObs genericObsA x =
      ((M.factor .theta x * M.factor .obsY x) /
        M.moduleCondNorm genericTwoModObs genericObsB {.phi} x) *
      ((M.factor .phi x * M.factor .obsZ x) /
        M.moduleNorm genericTwoModObs genericObsA x) := by
  rw [M.moduleCondPosterior_def, M.modulePosterior_def, ruleOneCore_genericObsB_diff_phi,
    ruleOneCore_genericObsA, subFactorProd_insert M (by simp), M.subFactorProd_singleton,
    subFactorProd_insert M (by simp), M.subFactorProd_singleton]
/-- Removing $\{\varphi\}$ from `ruleOneCore` of module $A$ leaves $\{Z\}$. -/
theorem ruleOneCore_genericObsA_diff_phi :
    ruleOneCore genericTwoModDAG genericTwoModObs genericObsA \ {.phi} = {.obsZ} := by
  rw [ruleOneCore_genericObsA]; ext u; cases u <;> simp
/-- Removing $\{\varphi\}$ from `ruleOneParams` of module $A$ leaves $\emptyset$. -/
theorem ruleOneParams_genericObsA_diff_phi :
    ruleOneParams genericTwoModDAG genericTwoModObs genericObsA \ {.phi} = ∅ := by
  rw [ruleOneParams_genericObsA]; ext u; cases u <;> simp
/-- When $p(Z \mid \varphi) \neq 0$, `M.moduleCondPosterior genericTwoModObs genericObsA {.phi} x`
equals `1`. -/
theorem moduleCondPosterior_genericObsA_phi_eq_one {Ω : GenericTwoModNode → Type*}
    [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel genericTwoModDAG Ω) {x : ∀ v, Ω v}
    (hz : M.factor .obsZ x ≠ 0) :
    M.moduleCondPosterior genericTwoModObs genericObsA {.phi} x = 1 := by
  rw [M.moduleCondPosterior_def, M.moduleCondNorm_def, ruleOneCore_genericObsA_diff_phi,
    ruleOneParams_genericObsA_diff_phi, M.marginalize_empty, M.subFactorProd_singleton]
  exact div_self hz
/-- **Equation (4b)**: under $B \rightharpoonup A$, $\Theta_{A \setminus B}
= \emptyset$, so when $p(Z \mid \varphi) \neq 0$ the cut posterior collapses to
$p_B(\theta, \varphi \mid Y)$. -/
theorem cutBA_genericTwoMod_eq {Ω : GenericTwoModNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel genericTwoModDAG Ω) {x : ∀ v, Ω v} (hz : M.factor .obsZ x ≠ 0) :
    M.moduleCondPosterior genericTwoModObs genericObsA {.phi} x *
        M.modulePosterior genericTwoModObs genericObsB x =
      M.modulePosterior genericTwoModObs genericObsB x ∧
      M.modulePosterior genericTwoModObs genericObsB x =
        (M.factor .theta x * M.factor .phi x * M.factor .obsY x) /
          M.moduleNorm genericTwoModObs genericObsB x := by
  refine ⟨by rw [moduleCondPosterior_genericObsA_phi_eq_one M hz, one_mul], ?_⟩
  rw [M.modulePosterior_def, ruleOneCore_genericObsB, subFactorProd_insert M (by simp),
    subFactorProd_insert M (by simp), M.subFactorProd_singleton, mul_assoc]
end GenericTwoModule

/-! ### 2. Epidemiological Measurement-Error Running Example (Sections 2.2–2.5, Figure 1) -/
section EpidemiologicalExample
/-- Collapsed-plate nodes of the epidemiological DAG (Figure 1). -/
inductive EpiNode : Type
  | beta | piParam | lambdaParam | wMain | yMain | zMain | cMain | wVal | zVal | cVal
  deriving DecidableEq
instance instFintypeEpiNode : Fintype EpiNode :=
  ⟨{.beta, .piParam, .lambdaParam, .wMain, .yMain, .zMain, .cMain, .wVal, .zVal, .cVal},
    fun x ↦ by cases x <;> simp⟩
/-- Collapsed-plate DAG of the epidemiological measurement-error model (Figure 1). -/
def epiDAG : Digraph EpiNode where
  Adj u v :=
    (u = .cMain ∧ v = .wMain) ∨ (u = .piParam ∧ v = .wMain) ∨
    (u = .wMain ∧ v = .yMain) ∨ (u = .cMain ∧ v = .yMain) ∨ (u = .beta ∧ v = .yMain) ∨
    (u = .wMain ∧ v = .zMain) ∨ (u = .lambdaParam ∧ v = .zMain) ∨
    (u = .cVal ∧ v = .wVal) ∨ (u = .piParam ∧ v = .wVal) ∨
    (u = .wVal ∧ v = .zVal) ∨ (u = .lambdaParam ∧ v = .zVal)
lemma epiDAG_def : epiDAG = ⟨fun u v ↦
    (u = .cMain ∧ v = .wMain) ∨ (u = .piParam ∧ v = .wMain) ∨
    (u = .wMain ∧ v = .yMain) ∨ (u = .cMain ∧ v = .yMain) ∨ (u = .beta ∧ v = .yMain) ∨
    (u = .wMain ∧ v = .zMain) ∨ (u = .lambdaParam ∧ v = .zMain) ∨
    (u = .cVal ∧ v = .wVal) ∨ (u = .piParam ∧ v = .wVal) ∨
    (u = .wVal ∧ v = .zVal) ∨ (u = .lambdaParam ∧ v = .zVal)⟩ := rfl
@[simp, grind =] theorem epiDAG_adj (u v : EpiNode) :
    epiDAG.Adj u v ↔
      (u = .cMain ∧ v = .wMain) ∨ (u = .piParam ∧ v = .wMain) ∨
      (u = .wMain ∧ v = .yMain) ∨ (u = .cMain ∧ v = .yMain) ∨ (u = .beta ∧ v = .yMain) ∨
      (u = .wMain ∧ v = .zMain) ∨ (u = .lambdaParam ∧ v = .zMain) ∨
      (u = .cVal ∧ v = .wVal) ∨ (u = .piParam ∧ v = .wVal) ∨
      (u = .wVal ∧ v = .zVal) ∨ (u = .lambdaParam ∧ v = .zVal) := .rfl
/-- Observable set $X = \{Y_{1:m}, Z_{1:m}, C_{1:m}, W_{(m+1):n}, Z_{(m+1):n}, C_{(m+1):n}\}$. -/
def epiObs : Set EpiNode := {.yMain, .zMain, .cMain, .wVal, .zVal, .cVal}
lemma epiObs_def : epiObs = {.yMain, .zMain, .cMain, .wVal, .zVal, .cVal} := rfl
@[simp, grind =] theorem mem_epiObs_iff (u : EpiNode) :
    u ∈ epiObs ↔ u = .yMain ∨ u = .zMain ∨ u = .cMain ∨ u = .wVal ∨ u = .zVal ∨ u = .cVal := .rfl
/-- The epidemiological measurement-error digraph `epiDAG` is acyclic. -/
theorem isAcyclic_epiDAG : epiDAG.IsAcyclic := by
  refine isAcyclic_of_rank (fun
    | .beta | .piParam | .lambdaParam | .cMain | .cVal => 0
    | .wMain | .wVal => 1 | .yMain | .zMain | .zVal => 2) ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
private lemma epiDAG_no_three_step {a b c d : EpiNode}
    (hab : epiDAG.Adj a b) (hbc : epiDAG.Adj b c) : ¬ epiDAG.Adj c d := by
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  rcases hbc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
    ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp at h1 ⊢
private lemma epiDAG_two_step_mid {a b c : EpiNode}
    (hab : epiDAG.Adj a b) (hbc : epiDAG.Adj b c) : b = .wMain ∨ b = .wVal := by
  rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hab ⊢
private lemma mem_ruleOneModule_epiDAG_iff (X_star : Set EpiNode) (u : EpiNode) :
    u ∈ ruleOneModule epiDAG epiObs X_star ↔
      u ∈ X_star ∨ (∃ v ∈ X_star, epiDAG.Adj u v) ∨
        (epiDAG.Adj u .wMain ∧ ∃ v ∈ X_star, epiDAG.Adj .wMain v) := by
  rw [mem_ruleOneModule_iff_of_no_three_step epiDAG_no_three_step]; refine or_congr_right ⟨?_, ?_⟩
  · rintro (h | ⟨w, hw, huw, v, hv, hwv⟩)
    · exact .inl h
    · rcases epiDAG_two_step_mid huw hwv with rfl | rfl
      · exact .inr ⟨huw, v, hv, hwv⟩
      · exact .inl ⟨.wVal, by_contra fun hnot ↦ hw ⟨by simp, hnot⟩, huw⟩
  · rintro (h | ⟨huw, v, hv, hwv⟩)
    · exact .inl h
    · exact .inr ⟨.wMain, fun h ↦ by simp at h, huw, v, hv, hwv⟩
/-- Dashed module $\{\beta, \pi, W_{1:m}, Y_{1:m}, C_{1:m}\}$ enclosed in Figure 1. -/
def epiDashedModule : Set EpiNode := {.beta, .piParam, .wMain, .yMain, .cMain}
lemma epiDashedModule_def :
    epiDashedModule = {.beta, .piParam, .wMain, .yMain, .cMain} := rfl
@[simp, grind =] theorem mem_epiDashedModule_iff (u : EpiNode) :
    u ∈ epiDashedModule ↔
      u = .beta ∨ u = .piParam ∨ u = .wMain ∨ u = .yMain ∨ u = .cMain := .rfl
/-- Rule 1 module for $X^\ast = \{Y_{1:m}\}$ in `epiDAG` equals Figure 1's dashed module. -/
theorem ruleOneModule_epiDashedModule :
    ruleOneModule epiDAG epiObs {.yMain} = epiDashedModule := by
  ext u; rw [mem_ruleOneModule_epiDAG_iff]; cases u <;> simp
/-- **Minimal self-containment of the dashed module** (Figure 1, Section 2.2). -/
theorem isMinimallySelfContainedDAGModule_epiDashedModule :
    IsMinimallySelfContainedDAGModule epiDAG epiObs {.yMain} epiDashedModule :=
  (isMinimallySelfContainedDAGModule_iff_eq_ruleOneModule
    (show ({.yMain} : Set EpiNode) ⊆ epiObs by rintro u rfl; simp)).mpr
    ruleOneModule_epiDashedModule.symm
/-- Solid support module containing all ten nodes (`\label{E10}`, Section 2.2). -/
def epiSolidSupportModule : Set EpiNode := Set.univ
lemma epiSolidSupportModule_def : epiSolidSupportModule = Set.univ := rfl
/-- **Self-containment (non-minimal) of the solid support box** (`\label{E10}`, Section 2.2). -/
theorem isSelfContainedDAGModule_epiSolidSupportModule :
    IsSelfContainedDAGModule epiDAG epiObs {.yMain} epiSolidSupportModule ∧
      ¬ IsMinimallySelfContainedDAGModule epiDAG epiObs {.yMain} epiSolidSupportModule := by
  refine ⟨⟨by simp, {.yMain, .zMain, .wVal, .zVal}, by simp,
    fun u hu ↦ ⟨trivial, by rcases hu with rfl | rfl | rfl | rfl <;> simp⟩, ?_⟩, ?_⟩
  · ext u; simp only [mem_dagParents_iff, epiSolidSupportModule_def, Set.univ_inter]
    cases u <;> simp
  · intro hmin
    have hsub : .zVal ∈ epiDashedModule :=
      hmin.2 epiDashedModule isMinimallySelfContainedDAGModule_epiDashedModule.1
        (epiSolidSupportModule_def ▸ Set.mem_univ EpiNode.zVal)
    simp at hsub
/-- Main-study observables $X_A^\ast = \{Y_{1:m}, Z_{1:m}, C_{1:m}\}$ in the two-module split. -/
def epiTwoObsA : Set EpiNode := {.yMain, .zMain, .cMain}
lemma epiTwoObsA_def : epiTwoObsA = {.yMain, .zMain, .cMain} := rfl
@[simp, grind =] theorem mem_epiTwoObsA_iff (u : EpiNode) :
    u ∈ epiTwoObsA ↔ u = .yMain ∨ u = .zMain ∨ u = .cMain := .rfl
/-- Validation-study observables $X_B^\ast = \{Z_{(m+1):n}, W_{(m+1):n}, C_{(m+1):n}\}$. -/
def epiTwoObsB : Set EpiNode := {.zVal, .wVal, .cVal}
lemma epiTwoObsB_def : epiTwoObsB = {.zVal, .wVal, .cVal} := rfl
@[simp, grind =] theorem mem_epiTwoObsB_iff (u : EpiNode) :
    u ∈ epiTwoObsB ↔ u = .zVal ∨ u = .wVal ∨ u = .cVal := .rfl
/-- Full module $\Psi_A$ for the main study in the two-module split. -/
theorem ruleOneModule_epiTwoObsA : ruleOneModule epiDAG epiObs epiTwoObsA =
    {.beta, .wMain, .piParam, .lambdaParam, .yMain, .zMain, .cMain} := by
  ext u; rw [mem_ruleOneModule_epiDAG_iff]; cases u <;> simp
/-- Parameter slice $\Theta_A = \{\beta, W_{1:m}, \pi, \lambda\}$ for the main study. -/
theorem ruleOneParams_epiTwoObsA :
    ruleOneParams epiDAG epiObs epiTwoObsA = {.beta, .wMain, .piParam, .lambdaParam} := by
  rw [ruleOneParams_def, ruleOneModule_epiTwoObsA]; ext u; cases u <;> simp
/-- Observable slice $X_A = \{Y_{1:m}, Z_{1:m}, C_{1:m}\}$ for the main study. -/
theorem ruleOneObs_epiTwoObsA :
    ruleOneObs epiDAG epiObs epiTwoObsA = {.yMain, .zMain, .cMain} := by
  rw [ruleOneObs_def, ruleOneModule_epiTwoObsA]; ext u; cases u <;> simp
/-- Full module $\Psi_B$ for the validation study in the two-module split. -/
theorem ruleOneModule_epiTwoObsB :
    ruleOneModule epiDAG epiObs epiTwoObsB = {.piParam, .lambdaParam, .zVal, .wVal, .cVal} := by
  ext u; rw [mem_ruleOneModule_epiDAG_iff]; cases u <;> simp
/-- Parameter slice $\Theta_B = \{\pi, \lambda\}$ for the validation study. -/
theorem ruleOneParams_epiTwoObsB :
    ruleOneParams epiDAG epiObs epiTwoObsB = {.piParam, .lambdaParam} := by
  rw [ruleOneParams_def, ruleOneModule_epiTwoObsB]; ext u; cases u <;> simp
/-- Observable slice $X_B = \{Z_{(m+1):n}, W_{(m+1):n}, C_{(m+1):n}\}$ for the validation study. -/
theorem ruleOneObs_epiTwoObsB :
    ruleOneObs epiDAG epiObs epiTwoObsB = {.zVal, .wVal, .cVal} := by
  rw [ruleOneObs_def, ruleOneModule_epiTwoObsB]; ext u; cases u <;> simp
/-- Shared variables $\Psi_{A \cap B} = \{\pi, \lambda\}$ in the two-module split. -/
theorem moduleInter_epiTwo :
    moduleInter epiDAG epiObs epiTwoObsA epiTwoObsB = {.piParam, .lambdaParam} := by
  rw [moduleInter_def, ruleOneModule_epiTwoObsA, ruleOneModule_epiTwoObsB]; ext u; cases u <;> simp
/-- Module precedence $A \rightharpoonup B$ holds in the two-module split. -/
theorem modulePrecedes_epiTwoAB : ModulePrecedes epiDAG epiObs epiTwoObsA epiTwoObsB := by
  rw [modulePrecedes_iff, moduleInter_epiTwo, moduleDiff_def, ruleOneModule_epiTwoObsB,
    ruleOneModule_epiTwoObsA]
  exact ⟨.piParam, by simp, .wVal, by simp, by simp⟩
/-- Module precedence $B \rightharpoonup A$ holds in the two-module split. -/
theorem modulePrecedes_epiTwoBA : ModulePrecedes epiDAG epiObs epiTwoObsB epiTwoObsA := by
  rw [modulePrecedes_iff, moduleInter_comm, moduleInter_epiTwo, moduleDiff_def,
    ruleOneModule_epiTwoObsA, ruleOneModule_epiTwoObsB]
  exact ⟨.piParam, by simp, .wMain, by simp, by simp⟩
/-- **Section 2.4 within-module cut slice**: $\Theta_A \setminus \{W_{1:m}\} =
\{\beta, \pi, \lambda\}$. -/
theorem ruleOneParams_epiTwoObsA_diff_wMain :
    ruleOneParams epiDAG epiObs epiTwoObsA \ {.wMain} = {.beta, .piParam, .lambdaParam} := by
  rw [ruleOneParams_epiTwoObsA]; ext u; cases u <;> simp
/-- Primary observables $X_A^\ast = \{W_{(m+1):n}, C_{(m+1):n}\}$ in the three-module split. -/
def epiThreeObsA : Set EpiNode := {.wVal, .cVal}
lemma epiThreeObsA_def : epiThreeObsA = {.wVal, .cVal} := rfl
@[simp, grind =] theorem mem_epiThreeObsA_iff (u : EpiNode) :
    u ∈ epiThreeObsA ↔ u = .wVal ∨ u = .cVal := .rfl
/-- Primary observables $X_B^\ast = \{Z_{(m+1):n}\}$ in the three-module split. -/
def epiThreeObsB : Set EpiNode := {.zVal}
lemma epiThreeObsB_def : epiThreeObsB = {.zVal} := rfl
@[simp, grind =] theorem mem_epiThreeObsB_iff (u : EpiNode) :
    u ∈ epiThreeObsB ↔ u = .zVal := .rfl
/-- Primary observables $X_C^\ast = \{Y_{1:m}, Z_{1:m}, C_{1:m}\}$ in the three-module split. -/
def epiThreeObsC : Set EpiNode := {.yMain, .zMain, .cMain}
lemma epiThreeObsC_def : epiThreeObsC = {.yMain, .zMain, .cMain} := rfl
@[simp, grind =] theorem mem_epiThreeObsC_iff (u : EpiNode) :
    u ∈ epiThreeObsC ↔ u = .yMain ∨ u = .zMain ∨ u = .cMain := .rfl
/-- Full module $\Psi_A = \{\pi, W_{(m+1):n}, C_{(m+1):n}\}$ in the three-module split. -/
theorem ruleOneModule_epiThreeObsA :
    ruleOneModule epiDAG epiObs epiThreeObsA = {.piParam, .wVal, .cVal} := by
  ext u; rw [mem_ruleOneModule_epiDAG_iff]; cases u <;> simp
/-- Observable slice $X_A = \{W_{(m+1):n}, C_{(m+1):n}\}$ in the three-module split. -/
theorem ruleOneObs_epiThreeObsA : ruleOneObs epiDAG epiObs epiThreeObsA = {.wVal, .cVal} := by
  rw [ruleOneObs_def, ruleOneModule_epiThreeObsA]; ext u; cases u <;> simp
/-- Parameter slice $\Theta_A = \{\pi\}$ in the three-module split. -/
theorem ruleOneParams_epiThreeObsA : ruleOneParams epiDAG epiObs epiThreeObsA = {.piParam} := by
  rw [ruleOneParams_def, ruleOneModule_epiThreeObsA]; ext u; cases u <;> simp
/-- Full module $\Psi_B = \{\lambda, Z_{(m+1):n}, W_{(m+1):n}\}$ in the three-module split. -/
theorem ruleOneModule_epiThreeObsB :
    ruleOneModule epiDAG epiObs epiThreeObsB = {.lambdaParam, .zVal, .wVal} := by
  ext u; rw [mem_ruleOneModule_epiDAG_iff]; cases u <;> simp
/-- Observable slice $X_B = \{Z_{(m+1):n}, W_{(m+1):n}\}$ in the three-module split. -/
theorem ruleOneObs_epiThreeObsB : ruleOneObs epiDAG epiObs epiThreeObsB = {.zVal, .wVal} := by
  rw [ruleOneObs_def, ruleOneModule_epiThreeObsB]; ext u; cases u <;> simp
/-- Parameter slice $\Theta_B = \{\lambda\}$ in the three-module split. -/
theorem ruleOneParams_epiThreeObsB :
    ruleOneParams epiDAG epiObs epiThreeObsB = {.lambdaParam} := by
  rw [ruleOneParams_def, ruleOneModule_epiThreeObsB]; ext u; cases u <;> simp
/-- Full module $\Psi_C$ in the three-module split. -/
theorem ruleOneModule_epiThreeObsC : ruleOneModule epiDAG epiObs epiThreeObsC =
    {.beta, .wMain, .piParam, .lambdaParam, .yMain, .zMain, .cMain} := ruleOneModule_epiTwoObsA
/-- Observable slice $X_C = \{Y_{1:m}, Z_{1:m}, C_{1:m}\}$ in the three-module split. -/
theorem ruleOneObs_epiThreeObsC :
    ruleOneObs epiDAG epiObs epiThreeObsC = {.yMain, .zMain, .cMain} := ruleOneObs_epiTwoObsA
/-- Parameter slice $\Theta_C = \{\beta, W_{1:m}, \pi, \lambda\}$ in the three-module split. -/
theorem ruleOneParams_epiThreeObsC :
    ruleOneParams epiDAG epiObs epiThreeObsC = {.beta, .wMain, .piParam, .lambdaParam} :=
  ruleOneParams_epiTwoObsA
private lemma ruleOneModule_epiThreeObsBC :
    ruleOneModule epiDAG epiObs (epiThreeObsB ∪ epiThreeObsC) =
      {.beta, .wMain, .piParam, .lambdaParam, .yMain, .zMain, .cMain, .zVal, .wVal} := by
  have hB : epiThreeObsB ⊆ epiObs := by rintro u rfl; simp
  have hC : epiThreeObsC ⊆ epiObs := by rintro u (rfl | rfl | rfl) <;> simp
  rw [ruleOneModule_union hB hC, ruleOneModule_epiThreeObsB, ruleOneModule_epiThreeObsC]
  ext u; cases u <;> simp
/-- Module $A$ precedes $T = B \cup C$ ($A \rightharpoonup B \cup C$) in the three-module split. -/
theorem modulePrecedes_epiThree_A_BC :
    ModulePrecedes epiDAG epiObs epiThreeObsA (epiThreeObsB ∪ epiThreeObsC) := by
  rw [modulePrecedes_iff, moduleInter_def, moduleDiff_def, ruleOneModule_epiThreeObsA,
    ruleOneModule_epiThreeObsBC]
  exact ⟨.wVal, by simp, .zVal, by simp, by simp⟩
/-- The reverse precedence $B \cup C \rightharpoonup A$ does not hold in the three-module split. -/
theorem not_modulePrecedes_epiThree_BC_A :
    ¬ ModulePrecedes epiDAG epiObs (epiThreeObsB ∪ epiThreeObsC) epiThreeObsA := by
  rw [modulePrecedes_iff, moduleInter_def, moduleDiff_def, ruleOneModule_epiThreeObsA,
    ruleOneModule_epiThreeObsBC]
  rintro ⟨u, hu, v, hv, huv⟩; cases u <;> cases v <;> simp at hu hv huv
/-- Shared pair component $\Psi_{\underline{BC}} = (\Psi_B \cap \Psi_C) \setminus \Psi_A =
\{\lambda\}$. -/
theorem threeModPair_epi :
    (ruleOneModule epiDAG epiObs epiThreeObsB ∩ ruleOneModule epiDAG epiObs epiThreeObsC) \
      ruleOneModule epiDAG epiObs epiThreeObsA = {.lambdaParam} := by
  rw [ruleOneModule_epiThreeObsA, ruleOneModule_epiThreeObsB, ruleOneModule_epiThreeObsC]
  ext u; cases u <;> simp

-- Local API rewrites (avoiding cross-file unfold/simp on imported definitions)
section LocalAPIs
variable {V : Type*} [Fintype V] {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
  (M : DAGMarkovModel G Ω)
private lemma selfContainedFullPosterior_eq (X X_gen Ψ : Set V) (x : ∀ v, Ω v) :
    M.selfContainedFullPosterior X X_gen Ψ x = M.subFactorProd ((Ψ ∩ Xᶜ) ∪ X_gen) x /
      M.marginalize (Ψ ∩ Xᶜ) (M.subFactorProd ((Ψ ∩ Xᶜ) ∪ X_gen)) x := rfl
private lemma selfContainedSupportPosterior_eq (X X_gen Ψ Θ : Set V) (x : ∀ v, Ω v) :
    M.selfContainedSupportPosterior X X_gen Ψ Θ x =
      M.marginalize Θ (M.selfContainedFullPosterior X X_gen Ψ) x := rfl
private lemma complFactorProd_eq (X A B : Set V) (x : ∀ v, Ω v) :
    M.complFactorProd X A B x = M.subFactorProd (paramCompl G X A B) x := rfl
private lemma condChildPosterior_eq (X A B : Set V) (x : ∀ v, Ω v) :
    M.condChildPosterior X A B x = M.moduleCondPosterior X B (paramInter G X A B) x := rfl
private lemma withinModuleCut_eq (X B T : Set V) (x : ∀ v, Ω v) :
    M.withinModuleCut X B T x = M.moduleCondPosterior X B T x * M.subFactorProd T x := rfl
private lemma twoModuleCutAB_eq (X A B : Set V) (x : ∀ v, Ω v) : M.twoModuleCutAB X A B x =
    M.complFactorProd X A B x * M.condChildPosterior X A B x * M.modulePosterior X A x := rfl
private lemma twoModuleCutBA_eq (X A B : Set V) (x : ∀ v, Ω v) : M.twoModuleCutBA X A B x =
    M.complFactorProd X A B x * M.condChildPosterior X B A x * M.modulePosterior X B x := rfl
private lemma threeModCutChain_eq (X A B C : Set V) (x : ∀ v, Ω v) :
    M.threeModCutChain X A B C x = M.subFactorProd (threeParamCompl G X A B C) x *
      M.moduleCondPosterior X C (threeParamShared G X C A B) x *
      M.moduleCondPosterior X B (paramInter G X A B) x * M.modulePosterior X A x := rfl
private lemma marginalize_subFactorProd_insert_const {S C : Set V} {c : V} (hcC : c ∉ C)
    (hcS : c ∉ S) (hpa : ∀ u, G.Adj u c → u ∉ S) (x : ∀ v, Ω v) :
    M.marginalize S (M.subFactorProd (insert c C)) x =
      M.factor c x * M.marginalize S (M.subFactorProd C) x := by
  rw [show M.subFactorProd (insert c C) = fun z ↦ M.factor c z * M.subFactorProd C z from
      funext fun _ ↦ subFactorProd_insert M hcC _, M.marginalize_mul_left fun hab ↦
    M.factor_congr c (hab c hcS) fun u hu ↦ hab u (hpa u (Digraph.mem_inNeighborSet_iff.mp hu))]
end LocalAPIs

-- Dashed sub-model & Section 2.4 within-module cut
/-- Nodes of the dashed epidemiological sub-model (Figure 1). -/
inductive EpiDashedNode : Type | beta | piParam | wMain | yMain | cMain deriving DecidableEq
instance instFintypeEpiDashedNode : Fintype EpiDashedNode :=
  ⟨{.beta, .piParam, .wMain, .yMain, .cMain}, fun x ↦ by cases x <;> simp⟩
/-- Dashed sub-DAG (Figure 1): $C \to W, \pi \to W, W \to Y, C \to Y, \beta \to Y$. -/
def epiDashedDAG : Digraph EpiDashedNode where
  Adj u v := (u = .cMain ∧ v = .wMain) ∨ (u = .piParam ∧ v = .wMain) ∨
    (u = .wMain ∧ v = .yMain) ∨ (u = .cMain ∧ v = .yMain) ∨ (u = .beta ∧ v = .yMain)
lemma epiDashedDAG_def : epiDashedDAG = ⟨fun u v ↦ (u = .cMain ∧ v = .wMain) ∨
    (u = .piParam ∧ v = .wMain) ∨ (u = .wMain ∧ v = .yMain) ∨ (u = .cMain ∧ v = .yMain) ∨
    (u = .beta ∧ v = .yMain)⟩ := rfl
@[simp, grind =] theorem epiDashedDAG_adj (u v : EpiDashedNode) : epiDashedDAG.Adj u v ↔
    (u = .cMain ∧ v = .wMain) ∨ (u = .piParam ∧ v = .wMain) ∨ (u = .wMain ∧ v = .yMain) ∨
    (u = .cMain ∧ v = .yMain) ∨ (u = .beta ∧ v = .yMain) := .rfl
/-- Observable set $X = \{Y_{1:m}, C_{1:m}\}$ in `epiDashedDAG`. -/
def epiDashedObs : Set EpiDashedNode := {.yMain, .cMain}
lemma epiDashedObs_def : epiDashedObs = {.yMain, .cMain} := rfl
@[simp, grind =] theorem mem_epiDashedObs_iff (u : EpiDashedNode) :
    u ∈ epiDashedObs ↔ u = .yMain ∨ u = .cMain := .rfl
/-- Primary focus $X^\ast = \{Y_{1:m}\}$ in `epiDashedDAG`. -/
def epiDashedFocus : Set EpiDashedNode := {.yMain}
lemma epiDashedFocus_def : epiDashedFocus = {.yMain} := rfl
@[simp, grind =] theorem mem_epiDashedFocus_iff (u : EpiDashedNode) :
    u ∈ epiDashedFocus ↔ u = .yMain := .rfl
/-- The dashed epidemiological digraph `epiDashedDAG` is acyclic. -/
theorem isAcyclic_epiDashedDAG : epiDashedDAG.IsAcyclic := isAcyclic_of_rank
  (fun | .beta | .piParam | .cMain => 0 | .wMain => 1 | .yMain => 2)
  (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- Rule 1 module $\Psi_{X^\ast} = \mathrm{Set.univ}$ for `epiDashedFocus`. -/
theorem ruleOneModule_epiDashed :
    ruleOneModule epiDashedDAG epiDashedObs epiDashedFocus = Set.univ := by
  have hno : ∀ {a b c d : EpiDashedNode},
      epiDashedDAG.Adj a b → epiDashedDAG.Adj b c → ¬ epiDashedDAG.Adj c d := by
    rintro a b c d (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
      (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp at h ⊢
  ext u; rw [mem_ruleOneModule_iff_of_no_three_step hno]; cases u <;> simp
/-- Parameter slice $\Theta_{X^\ast} = \{\beta, \pi, W_{1:m}\}$ in `epiDashedDAG`. -/
theorem ruleOneParams_epiDashed :
    ruleOneParams epiDashedDAG epiDashedObs epiDashedFocus = {.beta, .piParam, .wMain} := by
  rw [ruleOneParams_def, ruleOneModule_epiDashed]; ext u; cases u <;> simp
/-- Rule 1 core $\{\beta, \pi, W_{1:m}, Y_{1:m}\}$ in `epiDashedDAG`. -/
theorem ruleOneCore_epiDashed : ruleOneCore epiDashedDAG epiDashedObs epiDashedFocus =
    {.beta, .piParam, .wMain, .yMain} := by
  rw [ruleOneCore_eq_params_union (by rintro u rfl; simp), ruleOneParams_epiDashed]
  ext u; cases u <;> simp
/-- `epiDashedDAG` is a minimally self-contained DAG module for `epiDashedFocus`. -/
theorem isMinimallySelfContainedDAGModule_epiDashed :
    IsMinimallySelfContainedDAGModule epiDashedDAG epiDashedObs epiDashedFocus Set.univ :=
  (isMinimallySelfContainedDAGModule_iff_eq_ruleOneModule
    (show epiDashedFocus ⊆ epiDashedObs by rintro u rfl; simp)).mpr ruleOneModule_epiDashed.symm
section EpiDashed
variable {Ω : EpiDashedNode → Type*} [∀ v, MeasurableSpace (Ω v)]
  (M : DAGMarkovModel epiDashedDAG Ω)
/-- **Equation (1) joint posterior** on `epiDashedDAG`. -/
theorem modulePosterior_epiDashed_eq (x : ∀ v, Ω v) :
    M.modulePosterior epiDashedObs epiDashedFocus x =
      (M.factor .beta x * M.factor .piParam x * M.factor .yMain x * M.factor .wMain x) /
        M.moduleNorm epiDashedObs epiDashedFocus x ∧
    M.modulePosterior epiDashedObs epiDashedFocus x =
      M.selfContainedFullPosterior epiDashedObs epiDashedFocus Set.univ x ∧
    (M.marginalDensity epiDashedObs x ≠ 0 → M.condDensity epiDashedObsᶜ epiDashedObs x =
      M.modulePosterior epiDashedObs epiDashedFocus x) := by
  have hsc : M.modulePosterior epiDashedObs epiDashedFocus x =
      M.selfContainedFullPosterior epiDashedObs epiDashedFocus Set.univ x := by
    rw [M.modulePosterior_def, M.moduleNorm_def, selfContainedFullPosterior_eq, Set.univ_inter,
      ruleOneCore_epiDashed, ruleOneParams_epiDashed]; congr <;> ext u <;> cases u <;> simp
  refine ⟨by
      rw [M.modulePosterior_def, ruleOneCore_epiDashed]
      classical simp [M.subFactorProd_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring,
    hsc, fun hden ↦ ?_⟩
  have hdisj : Disjoint ((Set.univ ∩ epiDashedObsᶜ) ∪ epiDashedFocus)
      (epiDashedDAG.ancestorSet ((Set.univ ∩ epiDashedObs) \ epiDashedFocus)) :=
    Set.disjoint_left.mpr fun u hu ⟨v, hv, huv⟩ ↦ by
      have : v = .cMain := by cases v <;> simp_all
      subst this; rcases ReflTransGen.cases_tail huv with rfl | ⟨w, _, hw⟩
      exacts [by simp at hu, by cases w <;> simp at hw]
  simpa [Set.univ_inter] using (M.condDensity_eq_selfContainedFullPosterior isAcyclic_epiDashedDAG
    (by rintro u rfl; simp) (fun u hu ↦ by rw [mem_dagParents_iff] at hu; cases u <;> simp_all)
    hdisj (by simpa using hden)).trans hsc.symm
/-- **Equation (1) $\beta$-marginal** over $\{W_{1:m}, \pi\}$. -/
theorem marginalize_modulePosterior_epiDashed_beta (x : ∀ v, Ω v) :
    M.marginalize {.wMain, .piParam} (M.modulePosterior epiDashedObs epiDashedFocus) x =
      (M.factor .beta x * M.marginalize {.wMain, .piParam}
        (fun z ↦ M.factor .piParam z * (M.factor .yMain z * M.factor .wMain z)) x) /
        M.moduleNorm epiDashedObs epiDashedFocus x := by
  rw [show M.modulePosterior epiDashedObs epiDashedFocus = fun z ↦ (M.factor .beta z *
      (M.factor .piParam z * (M.factor .yMain z * M.factor .wMain z))) *
      (M.moduleNorm epiDashedObs epiDashedFocus z)⁻¹ from funext fun z ↦ by
        rw [(modulePosterior_epiDashed_eq M z).1, div_eq_mul_inv]; ring_nf,
    M.marginalize_mul_right fun hab ↦ congrArg Inv.inv (M.moduleNorm_congr_obs
      (by rintro u rfl; simp) fun v hv ↦ hab v fun h ↦ by
        have hv' := hv.2; rcases h with rfl | rfl <;> simp at hv'),
    M.marginalize_mul_left fun hab ↦ M.factor_congr .beta (hab .beta (by simp))
      fun u hu ↦ by rw [Digraph.mem_inNeighborSet_iff] at hu; cases u <;> simp at hu,
    ← div_eq_mul_inv]
/-- **Section 2.4 within-module cut** fixing $\{W_{1:m}, \pi\}$ and its $\pi$-marginal. -/
theorem withinModuleCut_epiDashed_eq (x : ∀ v, Ω v) :
    M.withinModuleCut epiDashedObs epiDashedFocus {.wMain, .piParam} x =
      M.moduleCondPosterior epiDashedObs epiDashedFocus {.wMain, .piParam} x *
        (M.factor .wMain x * M.factor .piParam x) ∧
    M.marginalize {.piParam}
        (M.withinModuleCut epiDashedObs epiDashedFocus {.wMain, .piParam}) x =
      M.moduleCondPosterior epiDashedObs epiDashedFocus {.wMain, .piParam} x *
        M.marginalize {.piParam} (fun z ↦ M.factor .wMain z * M.factor .piParam z) x := by
  have h1 : M.withinModuleCut epiDashedObs epiDashedFocus {.wMain, .piParam} = fun z ↦
      M.moduleCondPosterior epiDashedObs epiDashedFocus {.wMain, .piParam} z *
        (M.factor .wMain z * M.factor .piParam z) := funext fun z ↦ by
    rw [withinModuleCut_eq, subFactorProd_insert M (by simp), M.subFactorProd_singleton]
  have hnum : ∀ {c d : ∀ v, Ω v}, (∀ v ∉ ({.piParam} : Set EpiDashedNode), c v = d v) →
      M.subFactorProd {.beta, .yMain} c = M.subFactorProd {.beta, .yMain} d := fun hcd ↦
    M.subFactorProd_congr (fun v hv ↦ hcd v fun h ↦ by rcases hv with rfl | rfl <;> simp at h)
      fun u hu ↦ hcd u fun h ↦ by rw [mem_dagParents_iff] at hu; cases u <;> simp_all
  refine ⟨congrFun h1 x, ?_⟩; rw [h1]; refine M.marginalize_mul_left (fun {a b} hab ↦ ?_) x
  rw [M.moduleCondPosterior_def, M.moduleCondNorm_def, M.moduleCondPosterior_def,
    M.moduleCondNorm_def, ruleOneCore_epiDashed, ruleOneParams_epiDashed,
    show ({.beta, .piParam, .wMain, .yMain} : Set EpiDashedNode) \ {.wMain, .piParam} =
      {.beta, .yMain} by ext u; cases u <;> simp,
    show ({.beta, .piParam, .wMain} : Set EpiDashedNode) \ {.wMain, .piParam} = {.beta} by
      ext u; cases u <;> simp, hnum hab, M.marginalize_def, M.marginalize_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ hnum fun v hv ↦ ?_)
  by_cases hvb : v = .beta
  · subst hvb; simp
  · rw [updateSlice_of_notMem hvb, updateSlice_of_notMem hvb]; exact hab v hv
end EpiDashed

section EpiDensities
variable {Ω : EpiNode → Type*} [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel epiDAG Ω)
-- Support posterior on epiDAG
/-- **Equation (2) support-variable posterior** on `epiDAG`. -/
theorem selfContainedSupportPosterior_epiSolid_eq (x : ∀ v, Ω v) :
    let X_gen : Set EpiNode := {.yMain, .zMain, .zVal, .wVal}
    let Θ_supp : Set EpiNode := {.wMain, .piParam, .lambdaParam}
    let C_supp : Set EpiNode :=
      {.beta, .piParam, .lambdaParam, .wMain, .yMain, .zMain, .zVal, .wVal}
    M.selfContainedFullPosterior epiObs X_gen epiSolidSupportModule x =
      (M.factor .beta x * M.factor .piParam x * M.factor .lambdaParam x * M.factor .yMain x *
        M.factor .zMain x * M.factor .wMain x * M.factor .zVal x * M.factor .wVal x) /
        M.marginalize epiObsᶜ (M.subFactorProd C_supp) x ∧
    M.selfContainedSupportPosterior epiObs X_gen epiSolidSupportModule Θ_supp x =
      (M.factor .beta x * M.marginalize Θ_supp (fun z ↦ M.factor .piParam z *
        M.factor .lambdaParam z * (M.factor .yMain z * M.factor .zMain z * M.factor .wMain z) *
        (M.factor .zVal z * M.factor .wVal z)) x) /
        M.marginalize epiObsᶜ (M.subFactorProd C_supp) x ∧
    (M.marginalDensity epiObs x ≠ 0 → M.condDensity {.beta} epiObs x =
      M.selfContainedSupportPosterior epiObs X_gen epiSolidSupportModule Θ_supp x) := by
  intro X_gen Θ_supp C_supp
  have hC : (epiSolidSupportModule ∩ epiObsᶜ) ∪ X_gen = C_supp := by
    rw [epiSolidSupportModule_def, Set.univ_inter]; ext u; cases u <;> simp [X_gen, C_supp]
  have hprod : M.subFactorProd C_supp = fun z ↦ M.factor .beta z * (M.factor .piParam z *
      M.factor .lambdaParam z * (M.factor .yMain z * M.factor .zMain z * M.factor .wMain z) *
      (M.factor .zVal z * M.factor .wVal z)) := funext fun z ↦ by
    classical simp [C_supp, M.subFactorProd_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    ring
  refine ⟨by rw [selfContainedFullPosterior_eq, hC, epiSolidSupportModule_def, Set.univ_inter,
    congrFun hprod x]; ring_nf, ?_, fun hden ↦ ?_⟩
  · have hfun : M.selfContainedFullPosterior epiObs X_gen epiSolidSupportModule = fun z ↦
        M.subFactorProd C_supp z * (M.marginalize epiObsᶜ (M.subFactorProd C_supp) z)⁻¹ :=
      funext fun z ↦ by
        rw [selfContainedFullPosterior_eq, hC, epiSolidSupportModule_def, Set.univ_inter,
          div_eq_mul_inv]
    rw [selfContainedSupportPosterior_eq, hfun,
      M.marginalize_mul_right fun hab ↦ congrArg Inv.inv (M.marginalize_congr_coord _
        fun v hv ↦ hab v fun h ↦ hv (by rcases h with rfl | rfl | rfl <;> simp)),
      hprod, M.marginalize_mul_left (fun hab ↦ M.factor_congr .beta (hab .beta (by simp [Θ_supp]))
        fun u hu ↦ by rw [Digraph.mem_inNeighborSet_iff] at hu; cases u <;> simp at hu) x,
      ← div_eq_mul_inv]
  · have h1 := M.condDensity_eq_selfContainedSupportPosterior isAcyclic_epiDAG (X := epiObs)
      (X_gen := X_gen) (Ψ_mod := Set.univ) (Θ_supp := Θ_supp)
      (by rintro u (rfl | rfl | rfl | rfl) <;> simp)
      (fun u hu ↦ by rw [mem_dagParents_iff] at hu; revert hu; cases u <;> simp [X_gen])
      (Set.disjoint_left.mpr fun u hu ⟨v, hv, huv⟩ ↦ by
        rcases (show v = .cMain ∨ v = .cVal by revert hv; cases v <;> simp [X_gen]) with
          rfl | rfl <;> rcases ReflTransGen.cases_tail huv with rfl | ⟨w, _, hw⟩ <;>
          first | (simp [X_gen] at hu; done) | (cases w <;> simp at hw))
      (by rintro u (rfl | rfl | rfl) <;> simp) (by simpa using hden)
    rw [Set.univ_inter, show epiObsᶜ \ Θ_supp = ({.beta} : Set EpiNode) by
      ext u; cases u <;> simp [Θ_supp]] at h1
    simpa [epiSolidSupportModule_def] using h1

-- Two-module Lemma 2, Theorem 1, & Rule 4 on epiDAG
private lemma ruleOneCore_epiTwoObsA : ruleOneCore epiDAG epiObs epiTwoObsA =
    {.cMain, .beta, .wMain, .piParam, .lambdaParam, .yMain, .zMain} := by
  rw [ruleOneCore_eq_params_union (by rintro u (rfl | rfl | rfl) <;> simp),
    ruleOneParams_epiTwoObsA, epiTwoObsA_def]; ext u; cases u <;> simp
private lemma ruleOneCore_epiTwoObsB : ruleOneCore epiDAG epiObs epiTwoObsB =
    {.cVal, .piParam, .lambdaParam, .zVal, .wVal} := by
  rw [ruleOneCore_eq_params_union (by rintro u (rfl | rfl | rfl) <;> simp),
    ruleOneParams_epiTwoObsB, epiTwoObsB_def]; ext u; cases u <;> simp
private lemma paramInter_epiTwo :
    paramInter epiDAG epiObs epiTwoObsA epiTwoObsB = {.piParam, .lambdaParam} := by
  rw [paramInter_def, moduleInter_epiTwo]; ext u; cases u <;> simp
private lemma paramCompl_epiTwo : paramCompl epiDAG epiObs epiTwoObsA epiTwoObsB = ∅ := by
  rw [paramCompl_def, moduleCompl_def, moduleUnion_def, ruleOneModule_epiTwoObsA,
    ruleOneModule_epiTwoObsB]; ext u; cases u <;> simp
/-- **Lemma 2** (`manuscript.tex:506-511`): two-module standard posterior factorization. -/
theorem condDensity_epiTwo_eq_standard {x : ∀ v, Ω v}
    (hZ : M.condChildNorm epiObs epiTwoObsB epiTwoObsA x ≠ 0) :
    M.condDensity epiObsᶜ epiObs x = M.condChildPosterior epiObs epiTwoObsB epiTwoObsA x *
      M.condDensity (ruleOneParams epiDAG epiObs epiTwoObsB) epiObs x ∧
    M.condDensity epiObsᶜ epiObs x =
      M.moduleCondPosterior epiObs epiTwoObsA {.piParam, .lambdaParam} x *
        M.condDensity {.piParam, .lambdaParam} epiObs x := by
  have hstd := M.condDensity_params_eq_twoModule_standard_symm
    (by rintro u (rfl | rfl | rfl) <;> simp) (by rintro u (rfl | rfl | rfl) <;> simp)
    (by ext u; cases u <;> simp) (Set.disjoint_left.mpr fun u hA hB ↦ by cases u <;> simp at hA hB)
    isAcyclic_epiDAG hZ
  rw [complFactorProd_eq, paramCompl_epiTwo, M.subFactorProd_empty, one_mul] at hstd
  exact ⟨hstd, by rwa [condChildPosterior_eq, paramInter_comm, paramInter_epiTwo,
    ruleOneParams_epiTwoObsB] at hstd⟩
/-- **Theorem 1 (Module A)** (`manuscript.tex:535-545`): 7-factor and $C_{1:m}$-cancelled forms. -/
theorem modulePosterior_epiTwoObsA_eq (x : ∀ v, Ω v) : M.modulePosterior epiObs epiTwoObsA x =
      ((M.factor .beta x * M.factor .wMain x) * (M.factor .piParam x * M.factor .lambdaParam x) *
        (M.factor .yMain x * M.factor .zMain x * M.factor .cMain x)) /
        M.moduleNorm epiObs epiTwoObsA x ∧
    (M.factor .cMain x ≠ 0 → M.modulePosterior epiObs epiTwoObsA x =
      ((M.factor .beta x * M.factor .wMain x) * (M.factor .piParam x * M.factor .lambdaParam x) *
        (M.factor .yMain x * M.factor .zMain x)) /
        M.marginalize {.beta, .wMain, .piParam, .lambdaParam} (fun z ↦
          (M.factor .beta z * M.factor .wMain z) * (M.factor .piParam z * M.factor .lambdaParam z) *
            (M.factor .yMain z * M.factor .zMain z)) x) := by
  have hp : M.subFactorProd {.beta, .wMain, .piParam, .lambdaParam, .yMain, .zMain} = fun z ↦
      (M.factor .beta z * M.factor .wMain z) * (M.factor .piParam z * M.factor .lambdaParam z) *
        (M.factor .yMain z * M.factor .zMain z) := funext fun z ↦ by
    classical simp [M.subFactorProd_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
  refine ⟨by rw [M.modulePosterior_def, ruleOneCore_epiTwoObsA, subFactorProd_insert M (by simp),
    congrFun hp x]; ring, fun hc ↦ by
    rw [M.modulePosterior_def, M.moduleNorm_def, ruleOneParams_epiTwoObsA, ruleOneCore_epiTwoObsA,
      subFactorProd_insert M (by simp), marginalize_subFactorProd_insert_const M (by simp) (by simp)
        (fun u hu ↦ by cases u <;> simp at hu), mul_div_mul_left _ _ hc, hp]⟩
/-- **Theorem 1 (Module B)** (`manuscript.tex:547-554`): 5-factor and $C_{(m+1):n}$-cancelled. -/
theorem modulePosterior_epiTwoObsB_eq (x : ∀ v, Ω v) : M.modulePosterior epiObs epiTwoObsB x =
      ((M.factor .piParam x * M.factor .lambdaParam x) *
        (M.factor .zVal x * M.factor .wVal x * M.factor .cVal x)) /
        M.moduleNorm epiObs epiTwoObsB x ∧
    (M.factor .cVal x ≠ 0 → M.modulePosterior epiObs epiTwoObsB x =
      ((M.factor .piParam x * M.factor .lambdaParam x) * (M.factor .zVal x * M.factor .wVal x)) /
        M.marginalize {.piParam, .lambdaParam} (fun z ↦ (M.factor .piParam z *
          M.factor .lambdaParam z) * (M.factor .zVal z * M.factor .wVal z)) x) := by
  have hp : M.subFactorProd {.piParam, .lambdaParam, .zVal, .wVal} = fun z ↦
      (M.factor .piParam z * M.factor .lambdaParam z) *
        (M.factor .zVal z * M.factor .wVal z) := funext fun z ↦ by
    classical simp [M.subFactorProd_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
  refine ⟨by rw [M.modulePosterior_def, ruleOneCore_epiTwoObsB, subFactorProd_insert M (by simp),
    congrFun hp x]; ring, fun hc ↦ by
    rw [M.modulePosterior_def, M.moduleNorm_def, ruleOneParams_epiTwoObsB, ruleOneCore_epiTwoObsB,
      subFactorProd_insert M (by simp), marginalize_subFactorProd_insert_const M (by simp) (by simp)
        (fun u hu ↦ by cases u <;> simp at hu), mul_div_mul_left _ _ hc, hp]⟩
/-- **Rule 4 ($B \rightharpoonup A$ cut)** (`manuscript.tex:647-652`): validation-led cut. -/
theorem twoModuleCutBA_epiTwo_eq (x : ∀ v, Ω v) :
    M.twoModuleCutBA epiObs epiTwoObsA epiTwoObsB x =
      M.moduleCondPosterior epiObs epiTwoObsA {.piParam, .lambdaParam} x *
        M.modulePosterior epiObs epiTwoObsB x := by
  rw [twoModuleCutBA_eq, complFactorProd_eq, paramCompl_epiTwo, M.subFactorProd_empty, one_mul,
    condChildPosterior_eq, paramInter_comm, paramInter_epiTwo]
/-- **Rule 4 ($A \rightharpoonup B$ cut)** (`manuscript.tex:654-658`): collapses to module $A$. -/
theorem twoModuleCutAB_epiTwo_eq_modulePosterior {x : ∀ v, Ω v}
    (hz : M.factor .zVal x * M.factor .wVal x * M.factor .cVal x ≠ 0) :
    M.condChildPosterior epiObs epiTwoObsA epiTwoObsB x = 1 ∧
    M.twoModuleCutAB epiObs epiTwoObsA epiTwoObsB x = M.modulePosterior epiObs epiTwoObsA x := by
  have hc1 : M.condChildPosterior epiObs epiTwoObsA epiTwoObsB x = 1 := by
    rw [condChildPosterior_eq, M.moduleCondPosterior_def, M.moduleCondNorm_def,
      show ruleOneCore epiDAG epiObs epiTwoObsB \
          paramInter epiDAG epiObs epiTwoObsA epiTwoObsB = {.zVal, .wVal, .cVal} by
        rw [ruleOneCore_epiTwoObsB, paramInter_epiTwo]; ext u; cases u <;> simp,
      show ruleOneParams epiDAG epiObs epiTwoObsB \
          paramInter epiDAG epiObs epiTwoObsA epiTwoObsB = ∅ by
        rw [ruleOneParams_epiTwoObsB, paramInter_epiTwo]; ext u; cases u <;> simp,
      M.marginalize_empty, subFactorProd_insert M (by simp), subFactorProd_insert M (by simp),
      M.subFactorProd_singleton, ← mul_assoc]; exact div_self hz
  exact ⟨hc1, by rw [twoModuleCutAB_eq, complFactorProd_eq, paramCompl_epiTwo,
    M.subFactorProd_empty, one_mul, hc1, one_mul]⟩

-- Section 2.5.4 three-module cut on epiDAG
private lemma paramInter_epiThree_AB : paramInter epiDAG epiObs epiThreeObsA epiThreeObsB = ∅ := by
  rw [paramInter_def, moduleInter_def, ruleOneModule_epiThreeObsA, ruleOneModule_epiThreeObsB]
  ext u; cases u <;> simp
private lemma threeParamShared_epiThree_CAB :
    threeParamShared epiDAG epiObs epiThreeObsC epiThreeObsA epiThreeObsB =
      {.piParam, .lambdaParam} := by
  rw [threeParamShared_def, threeModShared_eq_inter_union, ruleOneModule_epiThreeObsA,
    ruleOneModule_epiThreeObsB, ruleOneModule_epiThreeObsC]; ext u; cases u <;> simp
/-- **Section 2.5.4 three-module chain cut** (`manuscript.tex:906-916`). -/
theorem threeModCutChain_epiThree_eq (x : ∀ v, Ω v) :
    M.threeModCutChain epiObs epiThreeObsA epiThreeObsB epiThreeObsC x =
      M.moduleCondPosterior epiObs epiThreeObsC {.piParam, .lambdaParam} x *
        M.modulePosterior epiObs epiThreeObsB x * M.modulePosterior epiObs epiThreeObsA x := by
  rw [threeModCutChain_eq, show threeParamCompl epiDAG epiObs epiThreeObsA epiThreeObsB
      epiThreeObsC = ∅ by rw [threeParamCompl_def, threeModCompl_def, ruleOneModule_epiThreeObsA,
        ruleOneModule_epiThreeObsB, ruleOneModule_epiThreeObsC]; ext u; cases u <;> simp,
    M.subFactorProd_empty, one_mul, threeParamShared_epiThree_CAB, paramInter_epiThree_AB,
    M.moduleCondPosterior_empty]
/-- **Section 2.5.4 explicit factor cancellation** (`manuscript.tex:910-914`). -/
theorem threeModCutChain_epiThree_factors_eq {x : ∀ v, Ω v}
    (hcM : M.factor .cMain x ≠ 0) (hcV : M.factor .cVal x ≠ 0) :
    M.threeModCutChain epiObs epiThreeObsA epiThreeObsB epiThreeObsC x =
      ((M.factor .beta x * M.factor .wMain x * M.factor .yMain x * M.factor .zMain x) /
        M.marginalize {.beta, .wMain} (fun z ↦ M.factor .beta z * M.factor .wMain z *
          M.factor .yMain z * M.factor .zMain z) x) *
      ((M.factor .lambdaParam x * M.factor .zVal x) /
        M.marginalize {.lambdaParam} (fun z ↦ M.factor .lambdaParam z * M.factor .zVal z) x) *
      ((M.factor .piParam x * M.factor .wVal x) /
        M.marginalize {.piParam} (fun z ↦ M.factor .piParam z * M.factor .wVal z) x) := by
  have hAC : ruleOneCore epiDAG epiObs epiThreeObsA = {.cVal, .piParam, .wVal} := by
    rw [ruleOneCore_eq_params_union (by rintro u (rfl | rfl) <;> simp), ruleOneParams_epiThreeObsA,
      epiThreeObsA_def]; ext u; cases u <;> simp
  have hBC : ruleOneCore epiDAG epiObs epiThreeObsB = {.lambdaParam, .zVal} := by
    rw [ruleOneCore_eq_params_union (by rintro u rfl; simp), ruleOneParams_epiThreeObsB,
      epiThreeObsB_def]; ext u; cases u <;> simp
  have hCC : ruleOneCore epiDAG epiObs epiThreeObsC \ {.piParam, .lambdaParam} =
      {.cMain, .beta, .wMain, .yMain, .zMain} := by
    rw [ruleOneCore_eq_params_union (by rintro u (rfl | rfl | rfl) <;> simp),
      ruleOneParams_epiThreeObsC, epiThreeObsC_def]; ext u; cases u <;> simp
  have hCP : ruleOneParams epiDAG epiObs epiThreeObsC \ {.piParam, .lambdaParam} =
      {.beta, .wMain} := by rw [ruleOneParams_epiThreeObsC]; ext u; cases u <;> simp
  have hpC : M.subFactorProd {.beta, .wMain, .yMain, .zMain} = fun z ↦ M.factor .beta z *
      M.factor .wMain z * M.factor .yMain z * M.factor .zMain z := funext fun z ↦ by
    classical simp [M.subFactorProd_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
  rw [threeModCutChain_epiThree_eq M x, M.moduleCondPosterior_def, M.moduleCondNorm_def, hCC, hCP,
    subFactorProd_insert M (by simp), marginalize_subFactorProd_insert_const M (by simp) (by simp)
      (fun u hu ↦ by cases u <;> simp at hu), mul_div_mul_left _ _ hcM, hpC,
    M.modulePosterior_def, M.moduleNorm_def, hBC, ruleOneParams_epiThreeObsB,
    show M.subFactorProd {.lambdaParam, .zVal} = fun z ↦ M.factor .lambdaParam z * M.factor .zVal z
      from funext fun _ ↦ by rw [subFactorProd_insert M (by simp), M.subFactorProd_singleton],
    M.modulePosterior_def, M.moduleNorm_def, hAC, ruleOneParams_epiThreeObsA,
    subFactorProd_insert M (by simp), marginalize_subFactorProd_insert_const M (by simp) (by simp)
      (fun u hu ↦ by cases u <;> simp at hu), mul_div_mul_left _ _ hcV,
    show M.subFactorProd {.piParam, .wVal} = fun z ↦ M.factor .piParam z * M.factor .wVal z
      from funext fun _ ↦ by rw [subFactorProd_insert M (by simp), M.subFactorProd_singleton]]
end EpiDensities
end EpidemiologicalExample

/-! ### 3. Two-Module Salmonella Source Attribution Model (Section 3.1, Figure 9) -/
section SalmonellaModel
/-- Collapsed-plate nodes of the salmonella source attribution DAG (Figure 9). -/
inductive SalmonellaNode : Type
  | paramL | paramR | paramA | paramQ | obsX | obsC
  deriving DecidableEq
instance instFintypeSalmonellaNode : Fintype SalmonellaNode :=
  ⟨{.paramL, .paramR, .paramA, .paramQ, .obsX, .obsC}, fun x ↦ by cases x <;> simp⟩
/-- Salmonella source attribution DAG with edges $r \to X$ and $L, r, a, q \to C$ (Figure 9). -/
def salmonellaDAG : Digraph SalmonellaNode where
  Adj u v :=
    (u = .paramR ∧ v = .obsX) ∨ (u = .paramL ∧ v = .obsC) ∨
    (u = .paramR ∧ v = .obsC) ∨ (u = .paramA ∧ v = .obsC) ∨ (u = .paramQ ∧ v = .obsC)
lemma salmonellaDAG_def : salmonellaDAG = ⟨fun u v ↦
    (u = .paramR ∧ v = .obsX) ∨ (u = .paramL ∧ v = .obsC) ∨
    (u = .paramR ∧ v = .obsC) ∨ (u = .paramA ∧ v = .obsC) ∨ (u = .paramQ ∧ v = .obsC)⟩ := rfl
@[simp, grind =] theorem salmonellaDAG_adj (u v : SalmonellaNode) :
    salmonellaDAG.Adj u v ↔
      (u = .paramR ∧ v = .obsX) ∨ (u = .paramL ∧ v = .obsC) ∨
      (u = .paramR ∧ v = .obsC) ∨ (u = .paramA ∧ v = .obsC) ∨ (u = .paramQ ∧ v = .obsC) := .rfl
/-- Full observable set $X = \{X_{i,s,t}, C_{s,t}\}$ of the salmonella model. -/
def salmonellaObs : Set SalmonellaNode := {.obsX, .obsC}
lemma salmonellaObs_def : salmonellaObs = {.obsX, .obsC} := rfl
@[simp, grind =] theorem mem_salmonellaObs_iff (u : SalmonellaNode) :
    u ∈ salmonellaObs ↔ u = .obsX ∨ u = .obsC := .rfl
/-- Primary observable set $X_A^\ast = \{X_{i,s,t}\}$ for module $A$. -/
def salmonellaObsA : Set SalmonellaNode := {.obsX}
lemma salmonellaObsA_def : salmonellaObsA = {.obsX} := rfl
@[simp, grind =] theorem mem_salmonellaObsA_iff (u : SalmonellaNode) :
    u ∈ salmonellaObsA ↔ u = .obsX := .rfl
/-- Primary observable set $X_B^\ast = \{C_{s,t}\}$ for module $B$. -/
def salmonellaObsB : Set SalmonellaNode := {.obsC}
lemma salmonellaObsB_def : salmonellaObsB = {.obsC} := rfl
@[simp, grind =] theorem mem_salmonellaObsB_iff (u : SalmonellaNode) :
    u ∈ salmonellaObsB ↔ u = .obsC := .rfl
private lemma salmonellaDAG_no_two_step {a b c : SalmonellaNode}
    (hab : salmonellaDAG.Adj a b) : ¬ salmonellaDAG.Adj b c := by
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
/-- The salmonella source attribution digraph `salmonellaDAG` is acyclic. -/
theorem isAcyclic_salmonellaDAG : salmonellaDAG.IsAcyclic := by
  refine isAcyclic_of_rank
    (fun | .paramL | .paramR | .paramA | .paramQ => 0 | .obsX | .obsC => 1) ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
/-- Module $\Psi_A = \{r_{i,s,t}, X_{i,s,t}\}$ in the salmonella model. -/
theorem ruleOneModule_salmonellaObsA :
    ruleOneModule salmonellaDAG salmonellaObs salmonellaObsA = {.paramR, .obsX} := by
  ext u; rw [mem_ruleOneModule_iff_of_no_two_step salmonellaDAG_no_two_step]; cases u <;> simp
/-- Module $\Psi_B = \{L_{i,t}, a_i, q_s, r_{i,s,t}, C_{s,t}\}$ in the salmonella model. -/
theorem ruleOneModule_salmonellaObsB :
    ruleOneModule salmonellaDAG salmonellaObs salmonellaObsB =
      {.paramL, .paramA, .paramQ, .paramR, .obsC} := by
  ext u; rw [mem_ruleOneModule_iff_of_no_two_step salmonellaDAG_no_two_step]; cases u <;> simp
/-- Parameter slice $\Theta_A = \{r_{i,s,t}\}$ for module $A$. -/
theorem ruleOneParams_salmonellaObsA :
    ruleOneParams salmonellaDAG salmonellaObs salmonellaObsA = {.paramR} := by
  rw [ruleOneParams_def, ruleOneModule_salmonellaObsA]; ext u; cases u <;> simp
/-- Parameter slice $\Theta_B = \{L_{i,t}, a_i, q_s, r_{i,s,t}\}$ for module $B$. -/
theorem ruleOneParams_salmonellaObsB :
    ruleOneParams salmonellaDAG salmonellaObs salmonellaObsB =
      {.paramL, .paramA, .paramQ, .paramR} := by
  rw [ruleOneParams_def, ruleOneModule_salmonellaObsB]; ext u; cases u <;> simp
/-- Module intersection $\Psi_{A \cap B} = \{r_{i,s,t}\}$ in the salmonella model. -/
theorem moduleInter_salmonella :
    moduleInter salmonellaDAG salmonellaObs salmonellaObsA salmonellaObsB = {.paramR} := by
  rw [moduleInter_def, ruleOneModule_salmonellaObsA, ruleOneModule_salmonellaObsB]
  ext u; cases u <;> simp
/-- Module complement $\Psi_{(A \cup B)^\mathsf{c}} = \emptyset$ in the salmonella model. -/
theorem moduleCompl_salmonella :
    moduleCompl salmonellaDAG salmonellaObs salmonellaObsA salmonellaObsB = ∅ := by
  rw [moduleCompl_def, moduleUnion_def, ruleOneModule_salmonellaObsA, ruleOneModule_salmonellaObsB]
  ext u; cases u <;> simp
/-- Module precedence $A \rightharpoonup B$ holds via $r \to C$. -/
theorem modulePrecedes_salmonellaAB :
    ModulePrecedes salmonellaDAG salmonellaObs salmonellaObsA salmonellaObsB := by
  rw [modulePrecedes_iff, moduleInter_salmonella, moduleDiff_def, ruleOneModule_salmonellaObsB,
    ruleOneModule_salmonellaObsA]
  exact ⟨.paramR, by simp, .obsC, by simp, by simp⟩
/-- Module precedence $B \rightharpoonup A$ holds via $r \to X$. -/
theorem modulePrecedes_salmonellaBA :
    ModulePrecedes salmonellaDAG salmonellaObs salmonellaObsB salmonellaObsA := by
  rw [modulePrecedes_iff, moduleInter_comm, moduleInter_salmonella, moduleDiff_def,
    ruleOneModule_salmonellaObsA, ruleOneModule_salmonellaObsB]
  exact ⟨.paramR, by simp, .obsX, by simp, by simp⟩
/-- Single-source-subtype contribution $L a q r$ to the Poisson mean count. -/
def salmonellaMeanCount (L a q r : ℝ) : ℝ := L * a * q * r
lemma salmonellaMeanCount_def (L a q r : ℝ) : salmonellaMeanCount L a q r = L * a * q * r := rfl
/-- **Multiplicative scale non-identifiability between $a_i$ and $q_s$**. -/
theorem salmonellaMeanCount_scale_aq {L a q r c : ℝ} (hc : c ≠ 0) :
    salmonellaMeanCount L (c * a) (q / c) r = salmonellaMeanCount L a q r := by
  rw [salmonellaMeanCount_def, salmonellaMeanCount_def]; field_simp [hc]
/-- **Multiplicative scale non-identifiability between $L_{i,t}$ and $a_i$**. -/
theorem salmonellaMeanCount_scale_La {L a q r c : ℝ} (hc : c ≠ 0) :
    salmonellaMeanCount (c * L) (a / c) q r = salmonellaMeanCount L a q r := by
  rw [salmonellaMeanCount_def, salmonellaMeanCount_def]; field_simp [hc]
/-- **Combined two-module ($A \rightharpoonup B$) and within-module ($L_{i,t}$) cut posterior
density** $p_B(a, q \mid r, L, C) \, p(L) \, p_A(r \mid X)$ of Section 3.1. -/
noncomputable def salmonellaCombinedCut {Ω : SalmonellaNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel salmonellaDAG Ω) (x : ∀ v, Ω v) : ℝ :=
  M.moduleCondPosterior salmonellaObs salmonellaObsB {.paramR, .paramL} x *
    M.factor .paramL x * M.modulePosterior salmonellaObs salmonellaObsA x
lemma salmonellaCombinedCut_def {Ω : SalmonellaNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel salmonellaDAG Ω) (x : ∀ v, Ω v) :
    salmonellaCombinedCut M x =
      M.moduleCondPosterior salmonellaObs salmonellaObsB {.paramR, .paramL} x *
        M.factor .paramL x * M.modulePosterior salmonellaObs salmonellaObsA x := rfl
/-- `salmonellaCombinedCut M` is everywhere nonnegative. -/
theorem salmonellaCombinedCut_nonneg {Ω : SalmonellaNode → Type*} [∀ v, MeasurableSpace (Ω v)]
    (M : DAGMarkovModel salmonellaDAG Ω) (x : ∀ v, Ω v) :
    0 ≤ salmonellaCombinedCut M x := by
  rw [salmonellaCombinedCut_def, M.moduleCondPosterior_def, M.modulePosterior_def,
    M.moduleCondNorm_def, M.moduleNorm_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (M.subFactorProd_nonneg _ x)
    (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)) (M.factor_nonneg .paramL x))
    (div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x))
/-- **Exact probability normalization of the combined salmonella cut posterior** (Section 3.1):
integrating `salmonellaCombinedCut M` over `salmonellaObsᶜ` yields `1`. -/
theorem marginalize_salmonellaCombinedCut_eq_one {Ω : SalmonellaNode → Type*}
    [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel salmonellaDAG Ω) {x : ∀ v, Ω v}
    (hZA : M.moduleNorm salmonellaObs salmonellaObsA x ≠ 0)
    (hZB : ∀ y : (∀ v : ({.paramR, .paramL} : Set SalmonellaNode), Ω v.1),
      M.moduleCondNorm salmonellaObs salmonellaObsB {.paramR, .paramL}
        (updateSlice {.paramR, .paramL} x y) ≠ 0) :
    M.marginalize salmonellaObsᶜ (salmonellaCombinedCut M) x = 1 := by
  let S₁ : Set SalmonellaNode := {.paramR, .paramL}
  let S₂ : Set SalmonellaNode := ruleOneParams salmonellaDAG salmonellaObs salmonellaObsB \ S₁
  have hS₂_eq : S₂ = {.paramA, .paramQ} := by
    dsimp [S₁, S₂]; rw [ruleOneParams_salmonellaObsB]; ext u; cases u <;> simp
  have hdisj₁₂ : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hunion : S₁ ∪ S₂ = salmonellaObsᶜ := by rw [hS₂_eq]; ext u; cases u <;> simp [S₁]
  have hmCut : Measurable (salmonellaCombinedCut M) := by
    change Measurable fun z ↦ salmonellaCombinedCut M z
    simp_rw [salmonellaCombinedCut_def, M.moduleCondPosterior_def, M.modulePosterior_def,
      M.moduleCondNorm_def, M.moduleNorm_def]
    exact (((M.subFactorProd_measurable _).div (measurable_marginalize_subFactorProd M _ _)).mul
      (M.factor_measurable .paramL)).mul
      ((M.subFactorProd_measurable _).div (measurable_marginalize_subFactorProd M _ _))
  rw [M.marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ salmonellaCombinedCut_nonneg M _)
    (hmCut.comp (measurable_updateSlice salmonellaObsᶜ x)).aestronglyMeasurable]
  suffices hlin : (∫⁻ u : (∀ v : ↥salmonellaObsᶜ, Ω v.1),
      ENNReal.ofReal (salmonellaCombinedCut M (updateSlice salmonellaObsᶜ x u))
      ∂(M.sliceMeasure salmonellaObsᶜ)) = 1 by rw [hlin, ENNReal.toReal_one]
  rw [← hunion, M.lintegral_updateSlice_union hdisj₁₂ hmCut.ennreal_ofReal]
  have hAX : salmonellaObsA ⊆ salmonellaObs := by rintro u rfl; simp
  have hinner₂ : ∀ y : (∀ v : S₁, Ω v.1),
      (∫⁻ z : (∀ v : S₂, Ω v.1),
        ENNReal.ofReal (salmonellaCombinedCut M (updateSlice S₂ (updateSlice S₁ x y) z))
        ∂(M.sliceMeasure S₂)) =
      ENNReal.ofReal (M.factor .paramL (updateSlice S₁ x y) *
        M.modulePosterior salmonellaObs salmonellaObsA (updateSlice S₁ x y)) := by
    intro y; set x₁ := updateSlice S₁ x y
    have hsplit : ∀ z : (∀ v : S₂, Ω v.1),
        ENNReal.ofReal (salmonellaCombinedCut M (updateSlice S₂ x₁ z)) =
          ENNReal.ofReal (M.factor .paramL x₁ *
            M.modulePosterior salmonellaObs salmonellaObsA x₁) *
          ENNReal.ofReal (M.subFactorProd
              (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsB \ S₁)
              (updateSlice S₂ x₁ z) /
            ∫ w, M.subFactorProd (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsB \ S₁)
              (updateSlice S₂ x₁ w) ∂(M.sliceMeasure S₂)) := by
      intro z
      have hL : M.factor .paramL (updateSlice S₂ x₁ z) = M.factor .paramL x₁ := by
        refine M.factor_congr .paramL (updateSlice_of_notMem (by simp [hS₂_eq])) fun u hu ↦ ?_
        rw [Digraph.mem_inNeighborSet_iff] at hu; cases u <;> simp at hu
      have hA : M.modulePosterior salmonellaObs salmonellaObsA (updateSlice S₂ x₁ z) =
          M.modulePosterior salmonellaObs salmonellaObsA x₁ := by
        refine M.modulePosterior_congr hAX fun v hv ↦ updateSlice_of_notMem ?_
        rw [ruleOneModule_salmonellaObsA] at hv; rw [hS₂_eq]; rcases hv with rfl | rfl <;> simp
      have hN : M.moduleCondNorm salmonellaObs salmonellaObsB S₁ (updateSlice S₂ x₁ z) =
          M.moduleCondNorm salmonellaObs salmonellaObsB S₁ x₁ :=
        M.moduleCondNorm_congr_unfix fun v hv ↦ updateSlice_of_notMem hv
      have hpostA_nn : 0 ≤ M.modulePosterior salmonellaObs salmonellaObsA x₁ := by
        rw [M.modulePosterior_def, M.moduleNorm_def]
        exact div_nonneg (M.subFactorProd_nonneg _ _)
          (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) _)
      rw [salmonellaCombinedCut_def, mul_assoc, mul_comm (M.moduleCondPosterior _ _ _ _), hL, hA,
        ENNReal.ofReal_mul (mul_nonneg (M.factor_nonneg _ _) hpostA_nn),
        M.moduleCondPosterior_def, hN, M.moduleCondNorm_def, M.marginalize_def]
    simp_rw [hsplit]
    have hm_sub : Measurable (fun z : (∀ v : S₂, Ω v.1) ↦
        M.subFactorProd (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsB \ S₁)
          (updateSlice S₂ x₁ z)) :=
      (M.subFactorProd_measurable _).comp (measurable_updateSlice S₂ x₁)
    rw [lintegral_const_mul _ (hm_sub.div_const _).ennreal_ofReal,
      lintegral_div_integral_eq_one hm_sub (fun _ ↦ M.subFactorProd_nonneg _ _) (hZB y), mul_one]
  simp_rw [hinner₂]
  have hS₁_eq : ({.paramR} : Set SalmonellaNode) ∪ {.paramL} = S₁ := by ext u; cases u <;> simp [S₁]
  have hdisjRL : Disjoint ({.paramR} : Set SalmonellaNode) {.paramL} := by simp
  have hm_rem : Measurable (fun w : ∀ v, Ω v ↦ ENNReal.ofReal
      (M.factor .paramL w * M.modulePosterior salmonellaObs salmonellaObsA w)) := by
    simp_rw [M.modulePosterior_def, M.moduleNorm_def]
    exact ((M.factor_measurable .paramL).mul
      ((M.subFactorProd_measurable _).div
        (measurable_marginalize_subFactorProd M _ _))).ennreal_ofReal
  rw [← hS₁_eq, M.lintegral_updateSlice_union hdisjRL hm_rem]
  have hinnerL : ∀ yR : (∀ v : ({.paramR} : Set SalmonellaNode), Ω v.1),
      (∫⁻ yL : (∀ v : ({.paramL} : Set SalmonellaNode), Ω v.1),
        ENNReal.ofReal (M.factor .paramL (updateSlice {.paramL} (updateSlice {.paramR} x yR) yL) *
          M.modulePosterior salmonellaObs salmonellaObsA
            (updateSlice {.paramL} (updateSlice {.paramR} x yR) yL))
        ∂(M.sliceMeasure {.paramL})) =
      ENNReal.ofReal (M.subFactorProd (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsA)
          (updateSlice {.paramR} x yR) /
        ∫ w, M.subFactorProd (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsA)
          (updateSlice {.paramR} x w) ∂(M.sliceMeasure {.paramR})) := by
    intro yR; set xR := updateSlice {.paramR} x yR
    have hsplitL : ∀ yL : (∀ v : ({.paramL} : Set SalmonellaNode), Ω v.1),
        ENNReal.ofReal (M.factor .paramL (updateSlice {.paramL} xR yL) *
          M.modulePosterior salmonellaObs salmonellaObsA (updateSlice {.paramL} xR yL)) =
        ENNReal.ofReal (M.modulePosterior salmonellaObs salmonellaObsA xR) *
          ENNReal.ofReal (M.subFactorProd {.paramL} (updateSlice {.paramL} xR yL)) := by
      intro yL
      have hA : M.modulePosterior salmonellaObs salmonellaObsA (updateSlice {.paramL} xR yL) =
          M.modulePosterior salmonellaObs salmonellaObsA xR := by
        refine M.modulePosterior_congr hAX fun v hv ↦ updateSlice_of_notMem ?_
        rw [ruleOneModule_salmonellaObsA] at hv; rcases hv with rfl | rfl <;> simp
      have hpost_nn : 0 ≤ M.modulePosterior salmonellaObs salmonellaObsA xR := by
        rw [M.modulePosterior_def, M.moduleNorm_def]
        exact div_nonneg (M.subFactorProd_nonneg _ _)
          (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) _)
      rw [hA, mul_comm, ENNReal.ofReal_mul hpost_nn, M.subFactorProd_singleton]
    simp_rw [hsplitL]
    have hmL : Measurable (fun yL : (∀ v : ({.paramL} : Set SalmonellaNode), Ω v.1) ↦
        ENNReal.ofReal (M.subFactorProd {.paramL} (updateSlice {.paramL} xR yL))) :=
      ((M.subFactorProd_measurable _).comp (measurable_updateSlice _ _)).ennreal_ofReal
    rw [lintegral_const_mul _ hmL,
      M.lintegral_subFactorProd_eq_one isAcyclic_salmonellaDAG {.paramL} xR, mul_one,
      M.modulePosterior_def]
    have hN : M.moduleNorm salmonellaObs salmonellaObsA xR =
        M.moduleNorm salmonellaObs salmonellaObsA x := by
      refine M.moduleNorm_congr_obs hAX fun v hv ↦ updateSlice_of_notMem ?_
      rcases (mem_ruleOneObs_iff.mp hv).2 with rfl | rfl <;> simp
    rw [hN, M.moduleNorm_def, ruleOneParams_salmonellaObsA, M.marginalize_def]
  simp_rw [hinnerL]
  have hZA' : (∫ w, M.subFactorProd (ruleOneCore salmonellaDAG salmonellaObs salmonellaObsA)
      (updateSlice {.paramR} x w) ∂(M.sliceMeasure {.paramR})) ≠ 0 := by
    rwa [← M.marginalize_def, ← ruleOneParams_salmonellaObsA, ← M.moduleNorm_def]
  exact lintegral_div_integral_eq_one
    ((M.subFactorProd_measurable _).comp (measurable_updateSlice {.paramR} x))
    (fun _ ↦ M.subFactorProd_nonneg _ _) hZA'
end SalmonellaModel

-- Concrete 4-node counterexample for Rule 3
private lemma marginalize_bool_singleton {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (M : DAGMarkovModel G (fun _ ↦ Bool)) (hμ : M.μ = fun _ ↦ Measure.count) (i : V)
    (g : (V → Bool) → ℝ) (hg : ∀ z, 0 ≤ g z) (x : V → Bool) :
    M.marginalize {i} g x = g (Function.update x i true) + g (Function.update x i false) := by
  let α := ({i} : Set V)
  let _ : Unique α := ⟨⟨⟨i, rfl⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hv)⟩
  have := fun v ↦ M.sigmaFinite v
  have hμ1 (y : α → Bool) : M.sliceMeasure {i} {y} = 1 := by
    change (@Measure.pi ↥({i} : Set V) (fun _ ↦ Bool) (Fintype.ofFinite _) _
      (fun v ↦ M.μ v.1)) {y} = 1
    rw [@Measure.pi_singleton _ _ (Fintype.ofFinite _) _, hμ]; simp
  rw [M.marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hg _)
    Measurable.of_discrete.aestronglyMeasurable, lintegral_fintype]
  simp_rw [hμ1, mul_one]
  rw [← Fintype.sum_equiv (Equiv.funUnique α Bool).symm
    (fun b ↦ ENNReal.ofReal (g (updateSlice {i} x ((Equiv.funUnique α Bool).symm b))))
    (fun y ↦ ENNReal.ofReal (g (updateSlice {i} x y))) fun _ ↦ rfl, Fintype.sum_bool]
  have hupd (b : Bool) : updateSlice {i} x ((Equiv.funUnique α Bool).symm b) =
      Function.update x i b := by
    ext v; by_cases hv : v = i
    · subst hv; rw [updateSlice_of_mem (Set.mem_singleton _)]; simp
    · rw [updateSlice_of_notMem (by simpa), Function.update_of_ne hv]
  rw [hupd true, hupd false, ← ENNReal.ofReal_add (hg _) (hg _),
    ENNReal.toReal_ofReal (add_nonneg (hg _) (hg _))]

/-- Concrete 4-vertex acyclic digraph (`Fin 4`, edges `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`,
`X = {1, 2, 3}`, `X_A = {2}`, `X_B = {1, 3}`) satisfying strict precedence $A \rightharpoonup B$
and strict pruning `cutSubgraph G (ruleOneModule G X X_A)ᶜ ≠ G`, with a `cutSubgraph` model `M'`
matching `M` on `ruleOneModule G X X_A` (and unchanged `inNeighborSet` vertices) whose conditional
densities on `ruleOneObs G X X_A` and `X` equal `3 / 4 ≠ 1 / 2 = M.modulePosterior X X_A x`. -/
theorem exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior :
    ∃ (G : Digraph (Fin 4)) (X X_A X_B : Set (Fin 4)) (M : DAGMarkovModel G (fun _ ↦ Bool))
      (M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) (fun _ ↦ Bool))
      (x : Fin 4 → Bool),
      G.IsAcyclic ∧ X_A ⊆ X ∧ X_B ⊆ X ∧ X_A ∪ X_B = X ∧ Disjoint X_A X_B ∧
        X_A.Nonempty ∧ X_B.Nonempty ∧ ModulePrecedes G X X_A X_B ∧ ¬ ModulePrecedes G X X_B X_A ∧
        cutSubgraph G (ruleOneModule G X X_A)ᶜ ≠ G ∧ (∀ v z, 0 < M.factor v z) ∧
        (∀ v z, 0 < M'.factor v z) ∧ M'.μ = M.μ ∧
        (∀ v ∈ ruleOneModule G X X_A, M'.factor v = M.factor v) ∧
        (∀ v, (cutSubgraph G (ruleOneModule G X X_A)ᶜ).inNeighborSet v = G.inNeighborSet v →
          M'.factor v = M.factor v) ∧
        M'.marginalDensity (ruleOneObs G X X_A) x ≠ 0 ∧ M'.marginalDensity X x ≠ 0 ∧
        M'.condDensity (ruleOneParams G X X_A) (ruleOneObs G X X_A) x = 3 / 4 ∧
        M'.condDensity (ruleOneParams G X X_A) X x = 3 / 4 ∧ M.modulePosterior X X_A x = 1 / 2 ∧
        M'.condDensity (ruleOneParams G X X_A) (ruleOneObs G X X_A) x ≠
          M.modulePosterior X X_A x ∧
        M'.condDensity (ruleOneParams G X X_A) X x ≠ M.modulePosterior X X_A x := by
  let G : Digraph (Fin 4) :=
    ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)⟩
  have hadj_lt : ∀ i j : Fin 4, G.Adj i j → i < j := fun i j h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlt : ∀ {a b : Fin 4}, TransGen G.Adj a b → a < b := fun hab ↦ by
    induction hab with
    | single h => exact hadj_lt _ _ h
    | tail _ h ih => exact ih.trans (hadj_lt _ _ h)
  have hG : G.IsAcyclic := fun v hv ↦ lt_irrefl v (hlt hv)
  let X : Set (Fin 4) := {1, 2, 3}; let X_A : Set (Fin 4) := {2}; let X_B : Set (Fin 4) := {1, 3}
  have hAX : X_A ⊆ X := by simp [X, X_A]
  have hBX : X_B ⊆ X := by simp [X, X_B]
  have h2_core : (2 : Fin 4) ∈ ruleOneCore G X X_A :=
    (G.deleteOutEdges X).subset_ancestorSet X_A rfl
  have h0_core : (0 : Fin 4) ∈ ruleOneCore G X X_A :=
    mem_ruleOneCore_of_adj_mem_ruleOneCore (by simp [X]) (.inr (.inl ⟨rfl, rfl⟩)) h2_core
  have hcore : ruleOneCore G X X_A = {0, 2} := by
    have hnot : ∀ i ∈ ({1, 3} : Set (Fin 4)), i ∉ ruleOneCore G X X_A := fun i hi hc ↦ by
      have : i ∈ X_A := ruleOneCore_inter_eq hAX ▸ ⟨hc, by rcases hi with rfl | rfl <;> simp [X]⟩
      rcases hi with rfl | rfl <;> simp [X_A] at this
    ext v; fin_cases v <;> simp [h0_core, h2_core, hnot 1 (.inl rfl), hnot 3 (.inr rfl)]
  have hparams : ruleOneParams G X X_A = {0} := by
    rw [ruleOneParams_eq_ruleOneCore_diff hAX, hcore]; ext v; fin_cases v <;> simp [X]
  have hmodA : ruleOneModule G X X_A = {0, 1, 2} := by
    have h1_mod : (1 : Fin 4) ∈ ruleOneModule G X X_A :=
      mem_ruleOneModule_of_adj_mem_ruleOneCore hAX (.inr (.inr (.inl ⟨rfl, rfl⟩))) h2_core
    have h3_not : (3 : Fin 4) ∉ ruleOneModule G X X_A := fun h ↦ by
      obtain ⟨a, ha, h3a⟩ := mem_ruleOneModule_iff.mp h
      have hle : ∀ {u w : Fin 4}, ReflTransGen (G.deleteInEdges (X \ X_A)).Adj u w → u ≤ w := by
        intro u w huw; induction huw with
        | refl => exact le_rfl | tail _ hxy ih => exact ih.trans (hadj_lt _ _ hxy.2).le
      simp only [X_A, Set.mem_singleton_iff] at ha; subst ha; exact absurd (hle h3a) (by decide)
    ext v; fin_cases v <;> simp [ruleOneCore_subset_ruleOneModule hAX h0_core, h1_mod,
      ruleOneCore_subset_ruleOneModule hAX h2_core, h3_not]
  have hobsA : ruleOneObs G X X_A = {1, 2} := by
    ext v; rw [mem_ruleOneObs_iff, hmodA]; fin_cases v <;> simp [X]
  have hmodB : ruleOneModule G X X_B = Set.univ := by
    have h0_mod : (0 : Fin 4) ∈ ruleOneModule G X X_B :=
      mem_ruleOneModule_of_adj_mem_ruleOneCore hBX (.inl ⟨rfl, rfl⟩)
        ((G.deleteOutEdges X).subset_ancestorSet X_B (.inl rfl))
    have h2_mod : (2 : Fin 4) ∈ ruleOneModule G X X_B :=
      mem_ruleOneModule_of_adj_mem_ruleOneCore hBX (.inr (.inr (.inr ⟨rfl, rfl⟩)))
        ((G.deleteOutEdges X).subset_ancestorSet X_B (.inr rfl))
    have h1_mod : (1 : Fin 4) ∈ ruleOneModule G X X_B :=
      subset_ruleOneModule G X X_B (by simp [X_B])
    have h3_mod : (3 : Fin 4) ∈ ruleOneModule G X X_B :=
      subset_ruleOneModule G X X_B (by simp [X_B])
    ext v; fin_cases v <;> simp [h0_mod, h1_mod, h2_mod, h3_mod]
  have hcut_ne : cutSubgraph G (ruleOneModule G X X_A)ᶜ ≠ G := fun h ↦ by
    have h23 : (cutSubgraph G (ruleOneModule G X X_A)ᶜ).Adj 2 3 :=
      h.symm ▸ (Or.inr (.inr (.inr ⟨rfl, rfl⟩)) : G.Adj 2 3)
    rcases h23.2 with hnot | ⟨_, h2⟩
    · simp [hmodA] at hnot
    · simp [hmodA] at h2
  let fac (v : Fin 4) (z : Fin 4 → Bool) : ℝ := match v with
    | 0 | 2 => 1 / 2
    | 1 => if z 1 = z 0 then 3 / 4 else 1 / 4
    | 3 => if z 3 = z 2 then 3 / 4 else 1 / 4
  let fac' (v : Fin 4) (z : Fin 4 → Bool) : ℝ := match v with
    | 0 | 2 | 3 => 1 / 2
    | 1 => if z 1 = z 0 then 3 / 4 else 1 / 4
  have hbool : ∀ b : Bool, (∫⁻ a : Bool, ENNReal.ofReal (if a = b then (3 / 4 : ℝ) else 1 / 4)
      ∂Measure.count) = 1 := fun b ↦ by
    rw [lintegral_fintype, Fintype.sum_bool]
    cases b <;> simp only [Measure.count_singleton, mul_one, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat] <;>
      rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hhalf : (∫⁻ _ : Bool, ENNReal.ofReal (1 / 2 : ℝ) ∂Measure.count) = 1 := by
    rw [lintegral_fintype, Fintype.sum_bool]; simp only [Measure.count_singleton, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let M : DAGMarkovModel G (fun _ ↦ Bool) :=
    { μ := fun _ ↦ Measure.count, sigmaFinite := fun _ ↦ inferInstance, factor := fac
      factor_measurable := fun _ ↦ Measurable.of_discrete
      factor_nonneg := fun v z ↦ by
        match v with | 0 | 2 => norm_num | 1 | 3 => dsimp only [fac]; split_ifs <;> norm_num
      factor_congr := fun v {z₁ z₂} hv hpa ↦ by
        match v with
        | 0 | 2 => rfl
        | 1 =>
          dsimp only [fac]
          rw [hv, hpa 0 (Digraph.mem_inNeighborSet_iff.mpr (.inl ⟨rfl, rfl⟩))]
        | 3 => dsimp only [fac]; rw [hv, hpa 2 (Digraph.mem_inNeighborSet_iff.mpr
            (.inr (.inr (.inr ⟨rfl, rfl⟩))))]
      factor_lintegral_eq_one := fun v z ↦ by
        match v with
        | 0 | 2 => exact hhalf
        | 1 => simpa [fac] using hbool (z 0)
        | 3 => simpa [fac] using hbool (z 2) }
  let M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) (fun _ ↦ Bool) :=
    { μ := fun _ ↦ Measure.count, sigmaFinite := fun _ ↦ inferInstance, factor := fac'
      factor_measurable := fun _ ↦ Measurable.of_discrete
      factor_nonneg := fun v z ↦ by
        match v with | 0 | 2 | 3 => norm_num | 1 => dsimp only [fac']; split_ifs <;> norm_num
      factor_congr := fun v {z₁ z₂} hv hpa ↦ by
        match v with
        | 0 | 2 | 3 => rfl
        | 1 => dsimp only [fac']; rw [hv, hpa 0 (Digraph.mem_inNeighborSet_iff.mpr
            ⟨.inl ⟨rfl, rfl⟩, .inl (by simp [hmodA])⟩)]
      factor_lintegral_eq_one := fun v z ↦ by
        match v with
        | 0 | 2 | 3 => exact hhalf
        | 1 => simpa [fac'] using hbool (z 0) }
  let x : Fin 4 → Bool := fun _ ↦ true
  have hfin : IsFiniteMeasure (M'.sliceMeasure ({0} ∪ {3} : Set (Fin 4))) := ⟨by
    let _ : Fintype ↥({0} ∪ {3} : Set (Fin 4)) := Fintype.ofFinite _
    change (@Measure.pi _ (fun _ ↦ Bool) _ _ (fun _ ↦ Measure.count)) Set.univ < ⊤
    rw [Measure.pi_univ]; exact ENNReal.prod_lt_top fun _ _ ↦ by simp⟩
  have hpObs_eq : M'.marginalDensity (ruleOneObs G X X_A) x = 1 / 4 := by
    rw [M'.marginalDensity_def, hobsA,
      show ({1, 2} : Set (Fin 4))ᶜ = ({0} ∪ {3} : Set (Fin 4)) by ext v; fin_cases v <;> simp,
      M'.marginalize_union (by simp) Integrable.of_finite,
      marginalize_bool_singleton M' rfl 0 _
        (fun _ ↦ M'.marginalize_nonneg _ M'.jointDensity_nonneg _)]
    simp_rw [marginalize_bool_singleton M' rfl 3 _ M'.jointDensity_nonneg]
    simp [DAGMarkovModel.jointDensity_def, DAGMarkovModel.subFactorProd_def, M', fac', x,
      Function.update, Fin.prod_univ_four]; norm_num
  have hpObs_num : M'.marginalDensity (ruleOneParams G X X_A ∪ ruleOneObs G X X_A) x = 3 / 16 := by
    rw [M'.marginalDensity_def, hparams, hobsA,
      show ({0} ∪ {1, 2} : Set (Fin 4))ᶜ = ({3} : Set (Fin 4)) by ext v; fin_cases v <;> simp,
      marginalize_bool_singleton M' rfl 3 _ M'.jointDensity_nonneg]
    simp [DAGMarkovModel.jointDensity_def, DAGMarkovModel.subFactorProd_def, M', fac', x,
      Function.update, Fin.prod_univ_four]; norm_num
  have hpX_eq : M'.marginalDensity X x = 1 / 8 := by
    rw [M'.marginalDensity_def, show Xᶜ = ({0} : Set (Fin 4)) by ext v; fin_cases v <;> simp [X],
      marginalize_bool_singleton M' rfl 0 _ M'.jointDensity_nonneg]
    simp [DAGMarkovModel.jointDensity_def, DAGMarkovModel.subFactorProd_def, M', fac', x,
      Function.update, Fin.prod_univ_four]; norm_num
  have hpX_num : M'.marginalDensity (ruleOneParams G X X_A ∪ X) x = 3 / 32 := by
    rw [M'.marginalDensity_def, hparams,
      show ({0} ∪ X : Set (Fin 4)) = Set.univ by ext v; fin_cases v <;> simp [X],
      Set.compl_univ, M'.marginalize_empty]
    simp [DAGMarkovModel.jointDensity_def, DAGMarkovModel.subFactorProd_def, M', fac', x,
      Fin.prod_univ_four]; norm_num
  have hZA_eq : M.moduleNorm X X_A x = 1 / 2 := by
    rw [M.moduleNorm_def, hparams, hcore,
      marginalize_bool_singleton M rfl 0 _ (M.subFactorProd_nonneg _)]
    simp [DAGMarkovModel.subFactorProd_def, M, fac, x, Function.update]; norm_num
  have hcondObs : M'.condDensity (ruleOneParams G X X_A) (ruleOneObs G X X_A) x = 3 / 4 := by
    rw [M'.condDensity_def, hpObs_num, hpObs_eq]; norm_num
  have hcondX : M'.condDensity (ruleOneParams G X X_A) X x = 3 / 4 := by
    rw [M'.condDensity_def, hpX_num, hpX_eq]; norm_num
  have hmod_eq : M.modulePosterior X X_A x = 1 / 2 := by
    rw [M.modulePosterior_def, hcore, hZA_eq]; simp [DAGMarkovModel.subFactorProd_def, M, fac, x]
  refine ⟨G, X, X_A, X_B, M, M', x, hG, hAX, hBX, by ext v; fin_cases v <;> simp [X, X_A, X_B],
    by simp [X_A, X_B], ⟨2, rfl⟩, ⟨1, .inl rfl⟩,
    ⟨2, ⟨by simp [hmodA], by simp [hmodB]⟩, 3, ⟨by simp [hmodB], by simp [hmodA]⟩,
      .inr (.inr (.inr ⟨rfl, rfl⟩))⟩,
    by rintro ⟨_, v, _, hv, _⟩; exact hv.2 (hmodB ▸ trivial), hcut_ne,
    fun v z ↦ by match v with
      | 0 | 2 => norm_num [M, fac] | 1 | 3 => dsimp only [M, fac]; split_ifs <;> norm_num,
    fun v z ↦ by match v with
      | 0 | 2 | 3 => norm_num [M', fac'] | 1 => dsimp only [M', fac']; split_ifs <;> norm_num,
    rfl, fun v hv ↦ by rw [hmodA] at hv; fin_cases v <;> simp at hv ⊢ <;> rfl,
    fun v heq ↦ by
      match v with
      | 0 | 1 | 2 => rfl
      | 3 =>
        exfalso
        have hm : (2 : Fin 4) ∈ (cutSubgraph G (ruleOneModule G X X_A)ᶜ).inNeighborSet 3 :=
          heq ▸ Digraph.mem_inNeighborSet_iff.mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
        rcases ((Digraph.mem_inNeighborSet_iff.mp hm).2) with h | ⟨_, h⟩
        · simp [hmodA] at h
        · simp [hmodA] at h,
    by linarith, by linarith, hcondObs, hcondX, hmod_eq, by linarith, by linarith⟩

end Papers.arxiv_2211_03274
