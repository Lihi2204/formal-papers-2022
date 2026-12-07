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

public import Papers.arxiv_2207_14779.MarkovAggregation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Light/Dark Markov Scenario Tree and Strict Policy Suboptimality

This module formalizes the 4-stage Light/Dark Markov scenario tree of Section 2.4 and proves
strict suboptimality across the Markov policy
hierarchy in Section 2.5 of Castro, Bodur, and Song (`arXiv:2207.14779v2`) under standard Lean
axioms: $1, 2, 4, 8$ stage nodes ($15$ total), $4, 7, 11, 15$ variable groups under `HN`, `MA`,
`MM`, `FH`, concrete stage-3/4 node separations, and an explicit binary MSILP satisfying
$Q_{\mathsf{r}} = Q^R_{\mathsf{r}} = Q^A_{\mathsf{r}}(\mathrm{FH}) = -7/8 <
Q^A_{\mathsf{r}}(\mathrm{MM}) = -3/4 < Q^A_{\mathsf{r}}(\mathrm{MA}) = -1/2 <
Q^A_{\mathsf{r}}(\mathrm{HN}) = 0 < \top$.

## Main declarations

* `Papers.arxiv_2207_14779.LightDarkState`, `Papers.arxiv_2207_14779.lightDarkMatrix`,
  `Papers.arxiv_2207_14779.lightDarkEmbed`, `Papers.arxiv_2207_14779.example1MarkovTree`.
* `Papers.arxiv_2207_14779.card_example1Node`,
  `Papers.arxiv_2207_14779.example1MarkovTree_hnAgg_totalGroups`,
  `Papers.arxiv_2207_14779.example1MarkovTree_maAgg_totalGroups`,
  `Papers.arxiv_2207_14779.example1MarkovTree_mmAgg_totalGroups`,
  `Papers.arxiv_2207_14779.example1MarkovTree_fhAgg_totalGroups`.
* `Papers.arxiv_2207_14779.example1SuboptMSILP`,
  `Papers.arxiv_2207_14779.example1SuboptMSILP_strict_aggRootVal_chain`,
  `Papers.arxiv_2207_14779.example1SuboptMSILP_strict_suboptimal_of_coarse`.

## Source correspondence

* `\label{fig:example_aggregation}` (`sec-modeling.tex`, Section 2.4, and
  `figures/drawings/{scenario_tree,hn_tree,ma_tree,mm_tree}.tex` of `arXiv:2207.14779v2`).
* `\label{mod:aggregated}` (`sec-modeling.tex`, Section 2.5 of `arXiv:2207.14779v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Two-State Light/Dark Markov Chain and 4-Stage Scenario Tree -/

/-- Two-state Markov chain state space (`light` and `dark`). -/
inductive LightDarkState : Type
  | light : LightDarkState
  | dark : LightDarkState
  deriving DecidableEq

/-- Explicit finite enumeration `{light, dark}` of `LightDarkState`. -/
instance instFintypeLightDarkState : Fintype LightDarkState where
  elems := {.light, .dark}
  complete s := by cases s <;> simp

@[simp] theorem card_lightDarkState : Fintype.card LightDarkState = 2 := by decide

/-- Uniform positive transition matrix on `LightDarkState` with all entries $1/2$. -/
noncomputable def lightDarkMatrix : Matrix LightDarkState LightDarkState ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

@[simp] theorem lightDarkMatrix_apply (s₁ s₂ : LightDarkState) :
    lightDarkMatrix s₁ s₂ = (1 / 2 : ℝ) := rfl

theorem lightDarkMatrix_pos (s₁ s₂ : LightDarkState) : 0 < lightDarkMatrix s₁ s₂ := by
  rw [lightDarkMatrix_apply]; norm_num

/-- `lightDarkMatrix` is row-stochastic (`Matrix.rowStochastic ℝ LightDarkState`). -/
theorem lightDarkMatrix_mem_rowStochastic :
    lightDarkMatrix ∈ Matrix.rowStochastic ℝ LightDarkState := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ (lightDarkMatrix_pos _ _).le, fun _ ↦ ?_⟩
  simp only [lightDarkMatrix_apply, Finset.sum_const, Finset.card_univ, card_lightDarkState]
  norm_num

/-- One-dimensional real state encoding of `LightDarkState` (`light ↦ 0`, `dark ↦ 1`). -/
def lightDarkEmbed : LightDarkState → Fin 1 → ℝ
  | .light, _ => 0
  | .dark, _ => 1

/-- `lightDarkEmbed` is injective on `LightDarkState`. -/
theorem lightDarkEmbed_injective : Function.Injective lightDarkEmbed := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> first | rfl |
    exact absurd (congrFun h 0) (by norm_num [lightDarkEmbed])

/-- Node type of the 4-stage Light/Dark Markov chain scenario tree starting at `light`. -/
abbrev Example1Node : Type := TrajNode 4 LightDarkState.light (fun _ ↦ lightDarkMatrix)

/-- Four-stage Light/Dark Markov chain scenario tree starting in `light`
(`\label{fig:example_aggregation}`, `sec-modeling.tex`, Section 2.4). -/
noncomputable def example1MarkovTree : MarkovScenarioTree Example1Node 1 :=
  MarkovScenarioTree.ofRowStochastic 4 (by norm_num) LightDarkState.light lightDarkEmbed
    lightDarkEmbed_injective (fun _ ↦ lightDarkMatrix)
    (fun _ _ ↦ lightDarkMatrix_mem_rowStochastic)

@[simp] theorem example1MarkovTree_horizon : example1MarkovTree.tree.horizon = 4 := rfl

private theorem sum_example1_stages {M : Type*} [AddCommMonoid M]
    (f : Fin example1MarkovTree.tree.horizon → M) :
    ∑ t, f t = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
  Fin.sum_univ_four f

private theorem example1MarkovTree_mcState (n : Example1Node) :
    example1MarkovTree.mcState n = lightDarkEmbed (n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩) := rfl

private theorem example1MarkovTree_mcState_parent (n : Example1Node) :
    example1MarkovTree.mcState (example1MarkovTree.tree.parent n) =
      if n.1.1.val = 0 then lightDarkEmbed .light
      else lightDarkEmbed (n.1.2 ⟨n.1.1.val - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) := by
  simpa only [example1MarkovTree] using
    MarkovScenarioTree.ofRowStochastic_mcState_parent 4 (by norm_num) LightDarkState.light
      lightDarkEmbed lightDarkEmbed_injective (fun _ ↦ lightDarkMatrix)
      (fun _ _ ↦ lightDarkMatrix_mem_rowStochastic) n

private theorem example1MarkovTree_prob (n : Example1Node) :
    example1MarkovTree.tree.prob n = (1 / 2 : ℝ) ^ n.1.1.val := by
  have hp : example1MarkovTree.tree.prob n = trajProb n := rfl
  rw [hp]
  change (∏ i : Fin n.1.1.val, lightDarkMatrix (n.1.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    (n.1.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = (1 / 2 : ℝ) ^ n.1.1.val
  simp only [lightDarkMatrix_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Constructs the stage-`t` node in `Example1Node` with initial state `light` at stage `0` and
subsequent state sequence `tail : Fin t.val → LightDarkState`. -/
noncomputable def mkExample1Node (t : Fin 4) (tail : Fin t.val → LightDarkState) : Example1Node :=
  ⟨⟨t, fun j ↦ if hj : j.val = 0 then .light else tail ⟨j.val - 1, by omega⟩⟩,
    mem_admissibleTrajFinset.mpr
      ((isAdmissibleTraj_def 4 LightDarkState.light (fun _ ↦ lightDarkMatrix) _).mpr
        ⟨rfl, fun _ ↦ lightDarkMatrix_pos _ _⟩)⟩

private def getStateAt (n : Example1Node) (k : ℕ) : LightDarkState :=
  if hk : k ≤ n.1.1.val then n.1.2 ⟨k, Nat.lt_succ_of_le hk⟩ else .light

private theorem mkExample1Node_injective (t : Fin 4) :
    Function.Injective (mkExample1Node t) := by
  intro tail₁ tail₂ h; ext k
  have hk := congrArg (fun n ↦ getStateAt n (k.val + 1)) h
  have hle : k.val + 1 ≤ t.val := k.isLt
  simpa only [getStateAt, mkExample1Node, hle, Nat.succ_ne_zero, ↓reduceDIte,
    Nat.add_sub_cancel] using hk

private theorem mkExample1Node_mcState_succ {m : ℕ} (hm : m + 1 < 4)
    (tail : Fin (m + 1) → LightDarkState) :
    example1MarkovTree.mcState (mkExample1Node ⟨m + 1, hm⟩ tail) =
      lightDarkEmbed (tail ⟨m, Nat.lt_succ_self m⟩) := by
  rw [example1MarkovTree_mcState]
  simp only [mkExample1Node, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

private theorem mkExample1Node_mcState_parent_one (tail : Fin 1 → LightDarkState) :
    example1MarkovTree.mcState
      (example1MarkovTree.tree.parent (mkExample1Node ⟨1, by decide⟩ tail)) =
      lightDarkEmbed .light := by
  rw [example1MarkovTree_mcState_parent]
  simp only [mkExample1Node, one_ne_zero, ↓reduceIte, ↓reduceDIte]

private theorem mkExample1Node_mcState_parent_add_two {m : ℕ} (hm : m + 2 < 4)
    (tail : Fin (m + 2) → LightDarkState) :
    example1MarkovTree.mcState
      (example1MarkovTree.tree.parent (mkExample1Node ⟨m + 2, hm⟩ tail)) =
      lightDarkEmbed (tail ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) := by
  rw [example1MarkovTree_mcState_parent]
  have hne : m + 2 ≠ 0 := by omega
  have hne1 : m + 2 - 1 ≠ 0 := by omega
  simp only [mkExample1Node, hne, ↓reduceIte, hne1, ↓reduceDIte]; congr 2

/-- Stage `t` of `example1MarkovTree` contains exactly $2^t$ nodes ($t \in \{0, 1, 2, 3\}$). -/
theorem example1MarkovTree_card_stageNodes (t : Fin example1MarkovTree.tree.horizon) :
    (example1MarkovTree.tree.stageNodes t).card = 2 ^ t.val := by
  let t4 : Fin 4 := ⟨t.val, t.isLt⟩
  have hbij : (example1MarkovTree.tree.stageNodes t).card =
      (Finset.univ : Finset (Fin t.val → LightDarkState)).card := by
    symm
    refine Finset.card_bij (fun tail _ ↦ mkExample1Node t4 tail)
      (fun _ _ ↦ example1MarkovTree.tree.mem_stageNodes.mpr (Fin.ext rfl))
      (fun _ _ _ _ h ↦ mkExample1Node_injective t4 h) (fun n hn ↦ ?_)
    have hst : n.1.1 = t4 :=
      Fin.ext (congrArg Fin.val (example1MarkovTree.tree.mem_stageNodes.mp hn))
    rcases n with ⟨⟨s, f⟩, hf⟩; dsimp only at hst; subst hst
    have hf0 : f ⟨0, Nat.succ_pos _⟩ = .light :=
      ((isAdmissibleTraj_def 4 LightDarkState.light (fun _ ↦ lightDarkMatrix) _).mp
        (mem_admissibleTrajFinset.mp hf)).1
    refine ⟨fun k ↦ f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; dsimp only [mkExample1Node]
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    dsimp only; split_ifs with hj
    · exact ((congrArg f (Fin.ext hj)).trans hf0).symm
    · exact congrArg f (Fin.ext (by dsimp only; omega))
  rw [hbij, Finset.card_univ, Fintype.card_fun, card_lightDarkState, Fintype.card_fin]

/-- Stage 0 ($t = 1$ in 1-based paper indexing) of `example1MarkovTree` has $1$ node. -/
theorem example1MarkovTree_card_stageNodes_zero :
    (example1MarkovTree.tree.stageNodes ⟨0, by decide⟩).card = 1 := by
  rw [example1MarkovTree_card_stageNodes]; norm_num

/-- Stage 1 ($t = 2$ in 1-based paper indexing) of `example1MarkovTree` has $2$ nodes. -/
theorem example1MarkovTree_card_stageNodes_one :
    (example1MarkovTree.tree.stageNodes ⟨1, by decide⟩).card = 2 := by
  rw [example1MarkovTree_card_stageNodes]; norm_num

/-- Stage 2 ($t = 3$ in 1-based paper indexing) of `example1MarkovTree` has $4$ nodes. -/
theorem example1MarkovTree_card_stageNodes_two :
    (example1MarkovTree.tree.stageNodes ⟨2, by decide⟩).card = 4 := by
  rw [example1MarkovTree_card_stageNodes]; norm_num

/-- Stage 3 ($t = 4$ in 1-based paper indexing) of `example1MarkovTree` has $8$ nodes. -/
theorem example1MarkovTree_card_stageNodes_three :
    (example1MarkovTree.tree.stageNodes ⟨3, by decide⟩).card = 8 := by
  rw [example1MarkovTree_card_stageNodes]; norm_num

/-- The 4-stage Light/Dark scenario tree of Figure 1 has $1 + 2 + 4 + 8 = 15$ nodes in total. -/
theorem card_example1Node : Fintype.card Example1Node = 15 := by
  have hsum := example1MarkovTree.tree.sum_stageNodes (fun _ : Example1Node ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [← hsum, sum_example1_stages, example1MarkovTree_card_stageNodes_zero,
    example1MarkovTree_card_stageNodes_one, example1MarkovTree_card_stageNodes_two,
    example1MarkovTree_card_stageNodes_three]

/-! ### 2. Group Counts and Node Equivalences Under `HN`, `MA`, `MM`, and `FH` -/

private theorem card_stage_image_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (t : Fin example1MarkovTree.tree.horizon) (g : Example1Node → β) (e : α → β)
    (he : Function.Injective e)
    (hfwd : ∀ n, example1MarkovTree.tree.stage n = t → ∃ a, g n = e a)
    (hbwd : ∀ a, ∃ n, example1MarkovTree.tree.stage n = t ∧ g n = e a) :
    ((example1MarkovTree.tree.stageNodes t).image g).card = Fintype.card α := by
  have himg : (example1MarkovTree.tree.stageNodes t).image g = Finset.univ.image e := by
    ext b; simp only [Finset.mem_image, ScenarioTree.mem_stageNodes, Finset.mem_univ, true_and]
    exact ⟨fun ⟨n, hn, hb⟩ ↦ let ⟨a, ha⟩ := hfwd n hn; ⟨a, ha.symm.trans hb⟩,
      fun ⟨a, hb⟩ ↦ let ⟨n, hn, hg⟩ := hbwd a; ⟨n, hn, hg.trans hb⟩⟩
  rw [himg, Finset.card_image_of_injective _ he, Finset.card_univ]

/-- Under `HN`, every stage `0, 1, 2, 3` of `example1MarkovTree` has $1$ aggregated group. -/
theorem example1MarkovTree_hnAgg_numGroups :
    example1MarkovTree.hnAgg.numGroups ⟨0, by decide⟩ = 1 ∧
      example1MarkovTree.hnAgg.numGroups ⟨1, by decide⟩ = 1 ∧
      example1MarkovTree.hnAgg.numGroups ⟨2, by decide⟩ = 1 ∧
      example1MarkovTree.hnAgg.numGroups ⟨3, by decide⟩ = 1 :=
  ⟨example1MarkovTree.hnAgg_numGroups _, example1MarkovTree.hnAgg_numGroups _,
   example1MarkovTree.hnAgg_numGroups _, example1MarkovTree.hnAgg_numGroups _⟩

/-- Under `HN`, `example1MarkovTree` has $4$ aggregated integer-variable groups in total. -/
theorem example1MarkovTree_hnAgg_totalGroups : example1MarkovTree.hnAgg.totalGroups = 4 := by
  rw [example1MarkovTree.hnAgg_totalGroups, example1MarkovTree_horizon]

/-- Under `MA`, stage `0` of `example1MarkovTree` has $1$ group and stages `1, 2, 3` have $2$. -/
theorem example1MarkovTree_maAgg_numGroups_of_stage (t : Fin example1MarkovTree.tree.horizon) :
    example1MarkovTree.maAgg.numGroups t = if t.val = 0 then 1 else 2 := by
  classical
  rw [example1MarkovTree.maAgg_numGroups t]
  rcases t with ⟨_ | m, ht⟩
  · rw [example1MarkovTree.tree.stageNodes_zero, Finset.image_singleton, Finset.card_singleton]; rfl
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [card_stage_image_eq ⟨m + 1, ht⟩ example1MarkovTree.mcState lightDarkEmbed
      lightDarkEmbed_injective (fun n _ ↦ ⟨_, example1MarkovTree_mcState n⟩)
      (fun s ↦ ⟨mkExample1Node ⟨m + 1, ht⟩ (fun _ ↦ s), Fin.ext rfl,
        mkExample1Node_mcState_succ ht (fun _ ↦ s)⟩), card_lightDarkState]

/-- Explicit per-stage `MA` group counts $(1, 2, 2, 2)$ for `example1MarkovTree`. -/
theorem example1MarkovTree_maAgg_numGroups :
    example1MarkovTree.maAgg.numGroups ⟨0, by decide⟩ = 1 ∧
      example1MarkovTree.maAgg.numGroups ⟨1, by decide⟩ = 2 ∧
      example1MarkovTree.maAgg.numGroups ⟨2, by decide⟩ = 2 ∧
      example1MarkovTree.maAgg.numGroups ⟨3, by decide⟩ = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [example1MarkovTree_maAgg_numGroups_of_stage] <;> rfl

/-- Under `MA`, `example1MarkovTree` has $1 + 2 + 2 + 2 = 7$ aggregated variable groups in total. -/
theorem example1MarkovTree_maAgg_totalGroups : example1MarkovTree.maAgg.totalGroups = 7 := by
  obtain ⟨h0, h1, h2, h3⟩ := example1MarkovTree_maAgg_numGroups
  rw [StageAggregation.totalGroups_def, sum_example1_stages, h0, h1, h2, h3]

private theorem example1MarkovTree_mmAgg_numGroups_add_two {m : ℕ}
    (hm : m + 2 < example1MarkovTree.tree.horizon) :
    example1MarkovTree.mmAgg.numGroups ⟨m + 2, hm⟩ = 4 := by
  classical
  let pairFn := fun n ↦ (example1MarkovTree.mcState n,
    example1MarkovTree.mcState (example1MarkovTree.tree.parent n))
  rw [example1MarkovTree.mmAgg_numGroups ⟨m + 2, hm⟩, card_stage_image_eq ⟨m + 2, hm⟩ pairFn
    (Prod.map lightDarkEmbed lightDarkEmbed)
    (lightDarkEmbed_injective.prodMap lightDarkEmbed_injective), Fintype.card_prod,
    card_lightDarkState]
  · intro n hn
    have hst : n.1.1.val = m + 2 := congrArg Fin.val hn
    have hne0 : n.1.1.val ≠ 0 := by omega
    refine ⟨(n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩,
      n.1.2 ⟨n.1.1.val - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩), ?_⟩
    dsimp only [pairFn]; rw [example1MarkovTree_mcState_parent, example1MarkovTree_mcState]
    simp only [Prod.map_apply, hne0, ↓reduceIte]
  · rintro ⟨s₁, s₂⟩
    let tail : Fin (m + 2) → LightDarkState := fun i ↦ if i.val = m + 1 then s₁ else s₂
    refine ⟨mkExample1Node ⟨m + 2, hm⟩ tail, Fin.ext rfl, ?_⟩
    have hcur := mkExample1Node_mcState_succ (m := m + 1) hm tail
    have hpar := mkExample1Node_mcState_parent_add_two hm tail
    have hm_ne : m ≠ m + 1 := by omega
    simp only [tail, ↓reduceIte, hm_ne] at hcur hpar; exact Prod.ext hcur hpar

/-- Explicit per-stage `MM` group counts $(1, 2, 4, 4)$ for `example1MarkovTree`. -/
theorem example1MarkovTree_mmAgg_numGroups :
    example1MarkovTree.mmAgg.numGroups ⟨0, by decide⟩ = 1 ∧
      example1MarkovTree.mmAgg.numGroups ⟨1, by decide⟩ = 2 ∧
      example1MarkovTree.mmAgg.numGroups ⟨2, by decide⟩ = 4 ∧
      example1MarkovTree.mmAgg.numGroups ⟨3, by decide⟩ = 4 := by
  classical
  refine ⟨?_, ?_, example1MarkovTree_mmAgg_numGroups_add_two (m := 0) (by decide),
    example1MarkovTree_mmAgg_numGroups_add_two (m := 1) (by decide)⟩
  · rw [example1MarkovTree.mmAgg_numGroups ⟨0, by decide⟩, example1MarkovTree.tree.stageNodes_zero,
      Finset.image_singleton]; exact Finset.card_singleton _
  · let pairFn := fun n ↦ (example1MarkovTree.mcState n,
      example1MarkovTree.mcState (example1MarkovTree.tree.parent n))
    rw [example1MarkovTree.mmAgg_numGroups ⟨1, by decide⟩, card_stage_image_eq ⟨1, by decide⟩ pairFn
      (fun s ↦ (lightDarkEmbed s, lightDarkEmbed .light))
      (fun _ _ h ↦ lightDarkEmbed_injective (congrArg Prod.fst h)), card_lightDarkState]
    · intro n hn
      have hn1 : n.1.1.val = 1 := congrArg Fin.val hn
      have hf0 : n.1.2 ⟨0, Nat.succ_pos _⟩ = .light :=
        ((isAdmissibleTraj_def 4 LightDarkState.light (fun _ ↦ lightDarkMatrix) _).mp
          (mem_admissibleTrajFinset.mp n.2)).1
      refine ⟨n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩, ?_⟩
      dsimp only [pairFn]; rw [example1MarkovTree_mcState_parent, example1MarkovTree_mcState]
      simp only [hn1, one_ne_zero, ↓reduceIte]; congr 2
    · intro s
      exact ⟨mkExample1Node ⟨1, by decide⟩ (fun _ ↦ s), Fin.ext rfl,
        Prod.ext (mkExample1Node_mcState_succ (m := 0) (by decide) (fun _ ↦ s))
          (mkExample1Node_mcState_parent_one (fun _ ↦ s))⟩

/-- Under `MM`, `example1MarkovTree` has $1 + 2 + 4 + 4 = 11$ aggregated variable groups in total.
-/
theorem example1MarkovTree_mmAgg_totalGroups : example1MarkovTree.mmAgg.totalGroups = 11 := by
  obtain ⟨h0, h1, h2, h3⟩ := example1MarkovTree_mmAgg_numGroups
  rw [StageAggregation.totalGroups_def, sum_example1_stages, h0, h1, h2, h3]

/-- Explicit per-stage `FH` group counts $(1, 2, 4, 8)$ for `example1MarkovTree`. -/
theorem example1MarkovTree_fhAgg_numGroups :
    example1MarkovTree.fhAgg.numGroups ⟨0, by decide⟩ = 1 ∧
      example1MarkovTree.fhAgg.numGroups ⟨1, by decide⟩ = 2 ∧
      example1MarkovTree.fhAgg.numGroups ⟨2, by decide⟩ = 4 ∧
      example1MarkovTree.fhAgg.numGroups ⟨3, by decide⟩ = 8 := by
  simp only [example1MarkovTree.fhAgg_numGroups]
  exact ⟨example1MarkovTree_card_stageNodes_zero, example1MarkovTree_card_stageNodes_one,
    example1MarkovTree_card_stageNodes_two, example1MarkovTree_card_stageNodes_three⟩

/-- Under `FH`, `example1MarkovTree` has $15$ aggregated integer-variable groups in total. -/
theorem example1MarkovTree_fhAgg_totalGroups : example1MarkovTree.fhAgg.totalGroups = 15 := by
  rw [example1MarkovTree.fhAgg_totalGroups, card_example1Node]

/-- Stage-1 (`t = 2`) trajectory `(light, light)` (`n12` in `scenario_tree.tex`). -/
noncomputable def trajLL : Example1Node := mkExample1Node ⟨1, by decide⟩ (fun _ ↦ .light)

/-- Stage-1 (`t = 2`) trajectory `(light, dark)` (`n11` in `scenario_tree.tex`). -/
noncomputable def trajLD : Example1Node := mkExample1Node ⟨1, by decide⟩ (fun _ ↦ .dark)

/-- Stage-2 (`t = 3`) trajectory `(light, light, light)` (`n24` in `scenario_tree.tex`). -/
noncomputable def trajLLL : Example1Node := mkExample1Node ⟨2, by decide⟩ (fun _ ↦ .light)

/-- Stage-2 (`t = 3`) trajectory `(light, dark, light)` (`n22` in `scenario_tree.tex`). -/
noncomputable def trajLDL : Example1Node :=
  mkExample1Node ⟨2, by decide⟩ (fun i ↦ if i.val = 0 then .dark else .light)

/-- Stage-2 (`t = 3`) trajectory `(light, light, dark)` (`n23` in `scenario_tree.tex`). -/
noncomputable def trajLLD : Example1Node :=
  mkExample1Node ⟨2, by decide⟩ (fun i ↦ if i.val = 0 then .light else .dark)

/-- Stage-2 (`t = 3`) trajectory `(light, dark, dark)` (`n21` in `scenario_tree.tex`). -/
noncomputable def trajLDD : Example1Node := mkExample1Node ⟨2, by decide⟩ (fun _ ↦ .dark)

/-- Stage-3 (`t = 4`) trajectory `(light, light, dark, dark)` (`n35` in `mm_tree.tex`). -/
noncomputable def trajLLDD : Example1Node :=
  mkExample1Node ⟨3, by decide⟩ (fun i ↦ if i.val = 0 then .light else .dark)

/-- Stage-3 (`t = 4`) trajectory `(light, dark, dark, dark)` (`n31` in `mm_tree.tex`). -/
noncomputable def trajLDDD : Example1Node := mkExample1Node ⟨3, by decide⟩ (fun _ ↦ .dark)

private theorem ne_of_getStateAt_one {n₁ n₂ : Example1Node}
    (h : getStateAt n₁ 1 ≠ getStateAt n₂ 1) : n₁ ≠ n₂ :=
  fun heq ↦ h (congrArg (fun n ↦ getStateAt n 1) heq)

private theorem trajLL_ne_trajLD : trajLL ≠ trajLD :=
  ne_of_getStateAt_one (by simp [getStateAt, trajLL, trajLD, mkExample1Node])

private theorem trajLDL_ne_trajLLL : trajLDL ≠ trajLLL :=
  ne_of_getStateAt_one (by simp [getStateAt, trajLDL, trajLLL, mkExample1Node])

private theorem trajLLD_ne_trajLDD : trajLLD ≠ trajLDD :=
  ne_of_getStateAt_one (by simp [getStateAt, trajLLD, trajLDD, mkExample1Node])

private theorem trajLLDD_ne_trajLDDD : trajLLDD ≠ trajLDDD :=
  ne_of_getStateAt_one (by simp [getStateAt, trajLLDD, trajLDDD, mkExample1Node])

/-- Distinct stage-3 trajectories `(light, dark, light)` and `(light, light, light)` share the
same `MA` group (`m_3 = light`) but lie in distinct `MM` groups (`sec-modeling.tex`, Section 2.4).
-/
theorem example1_trajLDL_trajLLL_ma_eq_mm_ne :
    trajLDL ≠ trajLLL ∧
      example1MarkovTree.maAgg.phi trajLDL = example1MarkovTree.maAgg.phi trajLLL ∧
      example1MarkovTree.mmAgg.phi trajLDL ≠ example1MarkovTree.mmAgg.phi trajLLL := by
  refine ⟨trajLDL_ne_trajLLL, ?_, ?_⟩
  · rw [example1MarkovTree.maAgg_phi_eq_iff (t := ⟨2, by decide⟩) rfl rfl]
    simp only [trajLDL, trajLLL, mkExample1Node_mcState_succ (m := 1) (by decide), one_ne_zero,
      ↓reduceIte]
  · rw [ne_eq, example1MarkovTree.mmAgg_phi_eq_iff (t := ⟨2, by decide⟩) rfl rfl]; rintro ⟨_, hpar⟩
    simp only [trajLDL, trajLLL, mkExample1Node_mcState_parent_add_two (m := 0) (by decide),
      ↓reduceIte] at hpar
    exact absurd (lightDarkEmbed_injective hpar) (by decide)

/-- Distinct stage-3 trajectories `(light, light, dark)` and `(light, dark, dark)` share the same
`MA` group (`m_3 = dark`) but lie in distinct `MM` groups (`sec-modeling.tex`, Section 2.4). -/
theorem example1_trajLLD_trajLDD_ma_eq_mm_ne :
    trajLLD ≠ trajLDD ∧
      example1MarkovTree.maAgg.phi trajLLD = example1MarkovTree.maAgg.phi trajLDD ∧
      example1MarkovTree.mmAgg.phi trajLLD ≠ example1MarkovTree.mmAgg.phi trajLDD := by
  refine ⟨trajLLD_ne_trajLDD, ?_, ?_⟩
  · rw [example1MarkovTree.maAgg_phi_eq_iff (t := ⟨2, by decide⟩) rfl rfl]
    simp only [trajLLD, trajLDD, mkExample1Node_mcState_succ (m := 1) (by decide), one_ne_zero,
      ↓reduceIte]
  · rw [ne_eq, example1MarkovTree.mmAgg_phi_eq_iff (t := ⟨2, by decide⟩) rfl rfl]; rintro ⟨_, hpar⟩
    simp only [trajLLD, trajLDD, mkExample1Node_mcState_parent_add_two (m := 0) (by decide),
      ↓reduceIte] at hpar
    exact absurd (lightDarkEmbed_injective hpar) (by decide)

/-- Distinct stage-4 trajectories `(light, dark, dark, dark)` (`n31`) and
`(light, light, dark, dark)` (`n35` in `mm_tree.tex`) share the same `MM` group
(`(m_3, m_4) = (dark, dark)`) but lie in distinct `FH` groups (`sec-modeling.tex`, Section 2.4). -/
theorem example1_trajLDDD_trajLLDD_mm_eq_fh_ne :
    trajLDDD ≠ trajLLDD ∧
      example1MarkovTree.mmAgg.phi trajLDDD = example1MarkovTree.mmAgg.phi trajLLDD ∧
      example1MarkovTree.fhAgg.phi trajLDDD ≠ example1MarkovTree.fhAgg.phi trajLLDD := by
  refine ⟨trajLLDD_ne_trajLDDD.symm, ?_,
    example1MarkovTree.fhAgg_phi_eq_iff.not.mpr trajLLDD_ne_trajLDDD.symm⟩
  rw [example1MarkovTree.mmAgg_phi_eq_iff (t := ⟨3, by decide⟩) rfl rfl]
  simp only [trajLDDD, trajLLDD, mkExample1Node_mcState_succ (m := 2) (by decide),
    mkExample1Node_mcState_parent_add_two (m := 1) (by decide), OfNat.ofNat_ne_zero, one_ne_zero,
    ↓reduceIte, and_self]

/-! ### 3. Strict Suboptimality Across the Markov Policy Hierarchy (`Section 2.5`) -/

/-- Node integer-state cost coefficient $c_n \in \mathbb{R}$ for the binary strict-suboptimality
MSILP instance over `example1MarkovTree`. -/
noncomputable def example1Cost (n : Example1Node) : ℝ :=
  if n = trajLL then -1 else if n = trajLD then 2
  else if n = trajLLD then -1 else if n = trajLDD then 2
  else if n = trajLLDD then -1 else if n = trajLDDD then 2 else 0

/-- Pure-binary MSILP instance over `example1MarkovTree` (`k = 0`, `r = 0`, `ℓ = 1`) enforcing
$0 \le z_n \le 1$ ($z_n \in \{0, 1\}$) at every node with stage costs `example1Cost`. -/
noncomputable def example1SuboptMSILP : MSILP Example1Node example1MarkovTree.tree 0 0 1 :=
  { mZ := fun _ ↦ 2, mX := 0, mAll := 0, c := fun n _ ↦ example1Cost n, d := 0, h := 0
    H := fun _ ↦ Matrix.of fun i _ ↦ if i.val = 0 then 1 else -1
    G := 0, g := fun _ i ↦ if i.val = 0 then 0 else -1
    J := 0, F := 0, f := 0, C := 0, A := 0, D := 0, B := 0, E := 0, b := 0 }

private theorem stNe (n₁ n₂ : Example1Node)
    (h : (example1MarkovTree.tree.stage n₁).val ≠ (example1MarkovTree.tree.stage n₂).val) :
    n₁ ≠ n₂ :=
  fun heq ↦ h (heq ▸ rfl)

private theorem example1SuboptMSILP_box_iff (z : Fin 1 → ℤ) :
    (∀ i : Fin 2, (if i.val = 0 then (0 : ℝ) else -1) ≤
      ((Matrix.of fun i (_ : Fin 1) ↦ if i.val = 0 then (1 : ℝ) else -1) *ᵥ
        intVecToReal z) i) ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := by
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, intVecToReal_apply, ↓reduceIte, one_ne_zero] at h0 h1
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ (z 0 : ℝ)),
      by exact_mod_cast (by linarith : (z 0 : ℝ) ≤ (1 : ℝ))⟩
  · rintro ⟨hz0, hz1⟩ ⟨i, hi⟩
    have h0 : (0 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hz0
    have h1 : (z 0 : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hz1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, intVecToReal_apply, ↓reduceIte, one_ne_zero] <;>
      linarith

/-- Feasibility of an aggregated policy `pol` for `example1SuboptMSILP` holds if and only if
$z^A_{\phi(n), 0} \in \{0, 1\}$ at every node `n` of `example1MarkovTree`. -/
theorem example1SuboptMSILP_isAggExtensiveFeasible_iff
    (agg : StageAggregation example1MarkovTree.tree)
    (pol : AggMSILPPolicy Example1Node agg 0 0 1) :
    example1SuboptMSILP.IsAggExtensiveFeasible agg pol ↔
      ∀ n : Example1Node, 0 ≤ pol.zA (agg.phi n) 0 ∧ pol.zA (agg.phi n) 0 ≤ 1 := by
  rw [MSILP.isAggExtensiveFeasible_def, MSILP.isAggFirstStageFeasible_def,
    MSILP.isRootFeasible_def, MSILP.isRootFeasibleReal_def]
  constructor
  · rintro ⟨⟨⟨hroot, _, _⟩, hnodes⟩, _⟩ n
    rcases eq_or_ne n example1MarkovTree.tree.root with rfl | hne
    · exact (example1SuboptMSILP_box_iff _).mp hroot
    · refine (example1SuboptMSILP_box_iff _).mp fun i ↦ ?_
      have hi : ((0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ _ + _) i ≤ _ :=
        (MSILP.isNodeZFeasibleReal_def _ _ _ _).mp (hnodes n hne) i
      simpa only [example1SuboptMSILP, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
        using hi
  · intro hbox
    refine ⟨⟨⟨(example1SuboptMSILP_box_iff _).mpr (hbox _), fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩, fun n _ ↦ ?_⟩, fun _ _ ↦
        (MSILP.isNodeContFeasible_def _ _ _ _ _ _ _).mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [MSILP.isNodeZFeasibleReal_def]
    refine (show ∀ i : Fin 2, ((0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ _ + _) i ≤ _ from fun i ↦ ?_)
    simpa only [example1SuboptMSILP, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
      using (example1SuboptMSILP_box_iff _).mpr (hbox n) i

/-- Closed-form extensive objective value of any aggregated policy `pol` for
`example1SuboptMSILP`. -/
theorem example1SuboptMSILP_aggExtensiveObj_eq
    (agg : StageAggregation example1MarkovTree.tree)
    (pol : AggMSILPPolicy Example1Node agg 0 0 1) :
    example1SuboptMSILP.aggExtensiveObj agg pol =
      (1 / 2 : ℝ) * (-1 * (pol.zA (agg.phi trajLL) 0 : ℝ) +
          2 * (pol.zA (agg.phi trajLD) 0 : ℝ)) +
        (1 / 4 : ℝ) * (-1 * (pol.zA (agg.phi trajLLD) 0 : ℝ) +
          2 * (pol.zA (agg.phi trajLDD) 0 : ℝ)) +
        (1 / 8 : ℝ) * (-1 * (pol.zA (agg.phi trajLLDD) 0 : ℝ) +
          2 * (pol.zA (agg.phi trajLDDD) 0 : ℝ)) := by
  rw [MSILP.aggExtensiveObj_def]
  have hterm : ∀ n : Example1Node,
      example1SuboptMSILP.nodeStageCost n (pol.x n) (pol.y n) (pol.zA (agg.phi n)) =
        example1Cost n * (pol.zA (agg.phi n) 0 : ℝ) := fun n ↦ by
    rw [MSILP.nodeStageCost_def, MSILP.nodeContCost_def]
    simp only [example1SuboptMSILP, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, intVecToReal_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
  simp only [hterm]
  let supp : Finset Example1Node := {trajLL, trajLD, trajLLD, trajLDD, trajLLDD, trajLDDD}
  have hsub : ∑ n ∈ supp,
      example1MarkovTree.tree.prob n * (example1Cost n * (pol.zA (agg.phi n) 0 : ℝ)) =
    ∑ n : Example1Node,
      example1MarkovTree.tree.prob n * (example1Cost n * (pol.zA (agg.phi n) 0 : ℝ)) := by
    refine Finset.sum_subset (Finset.subset_univ supp) fun n _ hnot ↦ ?_
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnot
    simp only [example1Cost, h1, h2, h3, h4, h5, h6, ↓reduceIte, zero_mul, mul_zero]
  have hm1 : trajLL ∉ ({trajLD, trajLLD, trajLDD, trajLLDD, trajLDDD} : Finset Example1Node) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨trajLL_ne_trajLD, stNe _ _ (by decide), stNe _ _ (by decide), stNe _ _ (by decide),
      stNe _ _ (by decide)⟩
  have hm2 : trajLD ∉ ({trajLLD, trajLDD, trajLLDD, trajLDDD} : Finset Example1Node) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨stNe _ _ (by decide), stNe _ _ (by decide), stNe _ _ (by decide), stNe _ _ (by decide)⟩
  have hm3 : trajLLD ∉ ({trajLDD, trajLLDD, trajLDDD} : Finset Example1Node) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨trajLLD_ne_trajLDD, stNe _ _ (by decide), stNe _ _ (by decide)⟩
  have hm4 : trajLDD ∉ ({trajLLDD, trajLDDD} : Finset Example1Node) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨stNe _ _ (by decide), stNe _ _ (by decide)⟩
  have hm5 : trajLLDD ∉ ({trajLDDD} : Finset Example1Node) :=
    Finset.notMem_singleton.mpr trajLLDD_ne_trajLDDD
  rw [← hsub]; dsimp only [supp]
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_insert hm4,
    Finset.sum_insert hm5, Finset.sum_singleton]
  simp only [example1MarkovTree_prob, example1Cost, ↓reduceIte, trajLL_ne_trajLD.symm,
    trajLLD_ne_trajLDD.symm, trajLLDD_ne_trajLDDD.symm, stNe trajLLD trajLL (by decide),
    stNe trajLLD trajLD (by decide), stNe trajLDD trajLL (by decide),
    stNe trajLDD trajLD (by decide), stNe trajLLDD trajLL (by decide),
    stNe trajLLDD trajLD (by decide), stNe trajLLDD trajLLD (by decide),
    stNe trajLLDD trajLDD (by decide), stNe trajLDDD trajLL (by decide),
    stNe trajLDDD trajLD (by decide), stNe trajLDDD trajLLD (by decide),
    stNe trajLDDD trajLDD (by decide)]
  norm_num [trajLL, trajLD, trajLLD, trajLDD, trajLLDD, trajLDDD, mkExample1Node]; ring

private theorem merged_pair_nonneg {z : ℤ} (hz : 0 ≤ z ∧ z ≤ 1) :
    (0 : ℝ) ≤ -1 * (z : ℝ) + 2 * (z : ℝ) := by
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> norm_num

private theorem split_pair_ge_neg_one {z₁ z₂ : ℤ} (hz₁ : 0 ≤ z₁ ∧ z₁ ≤ 1) (hz₂ : 0 ≤ z₂ ∧ z₂ ≤ 1) :
    (-1 : ℝ) ≤ -1 * (z₁ : ℝ) + 2 * (z₂ : ℝ) := by
  rcases (show z₁ = 0 ∨ z₁ = 1 by omega) with rfl | rfl <;>
    rcases (show z₂ = 0 ∨ z₂ = 1 by omega) with rfl | rfl <;> norm_num

private theorem phiStNe (agg : StageAggregation example1MarkovTree.tree) (n₁ n₂ : Example1Node)
    (h : (example1MarkovTree.tree.stage n₁).val ≠ (example1MarkovTree.tree.stage n₂).val) :
    agg.phi n₁ ≠ agg.phi n₂ :=
  fun heq ↦ h (congrArg Fin.val (StageAggregation.phi_eq_iff.mp heq).1)

private noncomputable def binaryIndPolicy (agg : StageAggregation example1MarkovTree.tree)
    (S : Finset agg.VarIdx) : AggMSILPPolicy Example1Node agg 0 0 1 :=
  { x := 0, y := 0, zA := fun idx _ ↦ if idx ∈ S then 1 else 0 }

private theorem aggRootVal_eq_of_ind_and_lower (agg : StageAggregation example1MarkovTree.tree)
    (v : ℝ) (S : Finset agg.VarIdx)
    (hupper : example1SuboptMSILP.aggExtensiveObj agg (binaryIndPolicy agg S) = v)
    (hlower : ∀ pol : AggMSILPPolicy Example1Node agg 0 0 1,
      example1SuboptMSILP.IsAggExtensiveFeasible agg pol →
        v ≤ example1SuboptMSILP.aggExtensiveObj agg pol) :
    example1SuboptMSILP.aggRootVal agg = (v : EReal) := by
  rw [example1SuboptMSILP.aggRootVal_eq_aggExtensiveVal, MSILP.aggExtensiveVal_def]
  refine le_antisymm (sInf_le ⟨binaryIndPolicy agg S, ?_, by rw [hupper]⟩)
    (le_sInf fun _ ⟨pol, hfeas, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hlower pol hfeas))
  rw [example1SuboptMSILP_isAggExtensiveFeasible_iff]
  intro _; dsimp only [binaryIndPolicy]; split_ifs <;> omega

/-- Optimal root value of `example1SuboptMSILP` under Here-and-Now (`HN`) aggregation is $0$. -/
theorem example1SuboptMSILP_hnAgg_aggRootVal :
    example1SuboptMSILP.aggRootVal example1MarkovTree.hnAgg = ((0 : ℝ) : EReal) := by
  let agg := example1MarkovTree.hnAgg
  refine aggRootVal_eq_of_ind_and_lower agg 0 ∅ ?_ fun pol hfeas ↦ ?_
  · rw [example1SuboptMSILP_aggExtensiveObj_eq]; simp [binaryIndPolicy]
  · rw [example1SuboptMSILP_aggExtensiveObj_eq]
    have hbox := (example1SuboptMSILP_isAggExtensiveFeasible_iff _ _).mp hfeas
    have heq1 : agg.phi trajLL = agg.phi trajLD := example1MarkovTree.hnAgg_phi_eq_iff.mpr rfl
    have heq2 : agg.phi trajLLD = agg.phi trajLDD := example1MarkovTree.hnAgg_phi_eq_iff.mpr rfl
    have heq3 : agg.phi trajLLDD = agg.phi trajLDDD := example1MarkovTree.hnAgg_phi_eq_iff.mpr rfl
    rw [← heq1, ← heq2, ← heq3]
    linarith [merged_pair_nonneg (hbox trajLL), merged_pair_nonneg (hbox trajLLD),
      merged_pair_nonneg (hbox trajLLDD)]

/-- Optimal root value of `example1SuboptMSILP` under Markovian (`MA`) aggregation is $-1/2$. -/
theorem example1SuboptMSILP_maAgg_aggRootVal :
    example1SuboptMSILP.aggRootVal example1MarkovTree.maAgg = ((-1 / 2 : ℝ) : EReal) := by
  let agg := example1MarkovTree.maAgg
  refine aggRootVal_eq_of_ind_and_lower agg (-1 / 2) {agg.phi trajLL} ?_ fun pol hfeas ↦ ?_
  · have hne12 : agg.phi trajLD ≠ agg.phi trajLL := by
      rw [ne_eq, example1MarkovTree.maAgg_phi_eq_iff (t := ⟨1, by decide⟩) rfl rfl]; intro hmc
      simp only [trajLD, trajLL, mkExample1Node_mcState_succ (m := 0) (by decide)] at hmc
      exact absurd (lightDarkEmbed_injective hmc) (by decide)
    rw [example1SuboptMSILP_aggExtensiveObj_eq]
    simp only [binaryIndPolicy, Finset.mem_singleton, ↓reduceIte, hne12,
      phiStNe agg trajLLD trajLL (by decide), phiStNe agg trajLDD trajLL (by decide),
      phiStNe agg trajLLDD trajLL (by decide), phiStNe agg trajLDDD trajLL (by decide)]; norm_num
  · rw [example1SuboptMSILP_aggExtensiveObj_eq]
    have hbox := (example1SuboptMSILP_isAggExtensiveFeasible_iff _ _).mp hfeas
    have heq2 : agg.phi trajLLD = agg.phi trajLDD := example1_trajLLD_trajLDD_ma_eq_mm_ne.2.1
    have heq3 : agg.phi trajLLDD = agg.phi trajLDDD := by
      rw [example1MarkovTree.maAgg_phi_eq_iff (t := ⟨3, by decide⟩) rfl rfl]
      simp only [trajLLDD, trajLDDD, mkExample1Node_mcState_succ (m := 2) (by decide),
        OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [← heq2, ← heq3]
    linarith [split_pair_ge_neg_one (hbox trajLL) (hbox trajLD),
      merged_pair_nonneg (hbox trajLLD), merged_pair_nonneg (hbox trajLLDD)]

/-- Optimal root value of `example1SuboptMSILP` under Double Markovian (`MM`) aggregation is
$-3/4$. -/
theorem example1SuboptMSILP_mmAgg_aggRootVal :
    example1SuboptMSILP.aggRootVal example1MarkovTree.mmAgg = ((-3 / 4 : ℝ) : EReal) := by
  let agg := example1MarkovTree.mmAgg
  refine aggRootVal_eq_of_ind_and_lower agg (-3 / 4) {agg.phi trajLL, agg.phi trajLLD} ?_
    fun pol hfeas ↦ ?_
  · have hne12 : agg.phi trajLD ≠ agg.phi trajLL := by
      rw [ne_eq, example1MarkovTree.mmAgg_phi_eq_iff (t := ⟨1, by decide⟩) rfl rfl]; rintro ⟨hmc, _⟩
      simp only [trajLD, trajLL, mkExample1Node_mcState_succ (m := 0) (by decide)] at hmc
      exact absurd (lightDarkEmbed_injective hmc) (by decide)
    have hne34 : agg.phi trajLDD ≠ agg.phi trajLLD := example1_trajLLD_trajLDD_ma_eq_mm_ne.2.2.symm
    rw [example1SuboptMSILP_aggExtensiveObj_eq]
    simp only [binaryIndPolicy, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      ↓reduceIte, hne12, hne34, phiStNe agg trajLD trajLLD (by decide),
      phiStNe agg trajLDD trajLL (by decide), phiStNe agg trajLLDD trajLL (by decide),
      phiStNe agg trajLLDD trajLLD (by decide), phiStNe agg trajLDDD trajLL (by decide),
      phiStNe agg trajLDDD trajLLD (by decide), or_self]; norm_num
  · rw [example1SuboptMSILP_aggExtensiveObj_eq]
    have hbox := (example1SuboptMSILP_isAggExtensiveFeasible_iff _ _).mp hfeas
    have heq3 : agg.phi trajLLDD = agg.phi trajLDDD :=
      example1_trajLDDD_trajLLDD_mm_eq_fh_ne.2.1.symm
    rw [← heq3]
    linarith [split_pair_ge_neg_one (hbox trajLL) (hbox trajLD),
      split_pair_ge_neg_one (hbox trajLLD) (hbox trajLDD), merged_pair_nonneg (hbox trajLLDD)]

/-- Optimal root value of `example1SuboptMSILP` under Full History (`FH`) aggregation is $-7/8$. -/
theorem example1SuboptMSILP_fhAgg_aggRootVal :
    example1SuboptMSILP.aggRootVal example1MarkovTree.fhAgg = ((-7 / 8 : ℝ) : EReal) := by
  let agg := example1MarkovTree.fhAgg
  refine aggRootVal_eq_of_ind_and_lower agg (-7 / 8)
    {agg.phi trajLL, agg.phi trajLLD, agg.phi trajLLDD} ?_ fun pol hfeas ↦ ?_
  · have hne12 : agg.phi trajLD ≠ agg.phi trajLL :=
      example1MarkovTree.fhAgg_phi_eq_iff.not.mpr trajLL_ne_trajLD.symm
    have hne34 : agg.phi trajLDD ≠ agg.phi trajLLD :=
      example1MarkovTree.fhAgg_phi_eq_iff.not.mpr trajLLD_ne_trajLDD.symm
    have hne56 : agg.phi trajLDDD ≠ agg.phi trajLLDD := example1_trajLDDD_trajLLDD_mm_eq_fh_ne.2.2
    rw [example1SuboptMSILP_aggExtensiveObj_eq]
    simp only [binaryIndPolicy, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      ↓reduceIte, hne12, hne34, hne56, phiStNe agg trajLD trajLLD (by decide),
      phiStNe agg trajLD trajLLDD (by decide), phiStNe agg trajLDD trajLL (by decide),
      phiStNe agg trajLDD trajLLDD (by decide), phiStNe agg trajLDDD trajLL (by decide),
      phiStNe agg trajLDDD trajLLD (by decide), or_self]; norm_num
  · rw [example1SuboptMSILP_aggExtensiveObj_eq]
    have hbox := (example1SuboptMSILP_isAggExtensiveFeasible_iff _ _).mp hfeas
    linarith [split_pair_ge_neg_one (hbox trajLL) (hbox trajLD),
      split_pair_ge_neg_one (hbox trajLLD) (hbox trajLDD),
      split_pair_ge_neg_one (hbox trajLLDD) (hbox trajLDDD)]

/-- Exact optimal root value $-7/8$ of `(P)` and `(P^R)` for `example1SuboptMSILP`. -/
theorem example1SuboptMSILP_nestedRootVal :
    example1SuboptMSILP.nestedRootVal = ((-7 / 8 : ℝ) : EReal) ∧
      example1SuboptMSILP.partiallyExtendedRootVal = ((-7 / 8 : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := example1MarkovTree.fhAgg_aggRootVal_eq example1SuboptMSILP
  rw [example1SuboptMSILP_fhAgg_aggRootVal] at h1 h2; exact ⟨h1.symm, h2.symm⟩

/-- Strict optimal-value inequality hierarchy across `(P)`, `(P^R)`, `FH`, `MM`, `MA`, and `HN`
for `example1SuboptMSILP` (`sec-modeling.tex`, Section 2.5). -/
theorem example1SuboptMSILP_strict_aggRootVal_chain :
    example1SuboptMSILP.nestedRootVal = example1SuboptMSILP.partiallyExtendedRootVal ∧
      example1SuboptMSILP.partiallyExtendedRootVal =
        example1SuboptMSILP.aggRootVal example1MarkovTree.fhAgg ∧
      example1SuboptMSILP.aggRootVal example1MarkovTree.fhAgg <
        example1SuboptMSILP.aggRootVal example1MarkovTree.mmAgg ∧
      example1SuboptMSILP.aggRootVal example1MarkovTree.mmAgg <
        example1SuboptMSILP.aggRootVal example1MarkovTree.maAgg ∧
      example1SuboptMSILP.aggRootVal example1MarkovTree.maAgg <
        example1SuboptMSILP.aggRootVal example1MarkovTree.hnAgg ∧
      example1SuboptMSILP.aggRootVal example1MarkovTree.hnAgg < ⊤ := by
  obtain ⟨hnest, hpart⟩ := example1SuboptMSILP_nestedRootVal
  rw [hnest, hpart, example1SuboptMSILP_fhAgg_aggRootVal, example1SuboptMSILP_mmAgg_aggRootVal,
    example1SuboptMSILP_maAgg_aggRootVal, example1SuboptMSILP_hnAgg_aggRootVal]
  exact ⟨rfl, rfl, EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_coe_iff.mpr (by norm_num),
    EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_top 0⟩

/-- Every feasible aggregated policy of `example1SuboptMSILP` under a strictly coarser aggregation
`agg` ($Q_{\mathsf{r}} < Q^A_{\mathsf{r}}(\mathrm{agg})$, including `HN`, `MA`, and `MM`) lifts via
`AggMSILPPolicy.toMSILPPolicy` to a feasible policy of `(P)` that is strictly suboptimal for `(P)`
(`sec-modeling.tex`, Section 2.5). -/
theorem example1SuboptMSILP_strict_suboptimal_of_coarse
    {agg : StageAggregation example1MarkovTree.tree}
    (hstrict : example1SuboptMSILP.nestedRootVal < example1SuboptMSILP.aggRootVal agg)
    (pol : AggMSILPPolicy Example1Node agg 0 0 1)
    (hfeas : example1SuboptMSILP.IsAggExtensiveFeasible agg pol) :
    example1SuboptMSILP.IsExtensiveFeasible pol.toMSILPPolicy ∧
      example1SuboptMSILP.nestedRootVal <
        (example1SuboptMSILP.extensiveObj pol.toMSILPPolicy : EReal) := by
  refine ⟨(example1SuboptMSILP.isAggExtensiveFeasible_iff_toMSILPPolicy agg pol).mp hfeas,
    hstrict.trans_le ?_⟩
  rw [example1SuboptMSILP.aggRootVal_eq_aggExtensiveVal, MSILP.aggExtensiveVal_def,
    ← example1SuboptMSILP.aggExtensiveObj_eq_extensiveObj agg pol]
  exact sInf_le ⟨pol, hfeas, rfl⟩

end Papers.arxiv_2207_14779
