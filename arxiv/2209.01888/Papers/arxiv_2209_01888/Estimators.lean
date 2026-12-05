module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.PlantAndNetwork

/-!
# Distributed Estimators and Estimator Interchangeability for Polytopic LPV MAS

This module formalizes Section III-B (event-trigger reset and local availability), Section III-C
(zero-order hold, open-loop, and closed-loop estimation), and estimator interchangeability for
polytopic LPV multi-agent systems from Gebhardt, Saadabadi, and Werner (`arXiv:2209.01888v1`):

1. **Trigger reset and local information**:
   - `triggerViolated` and `postTriggerYhat` (single-round synchronous reset), together with
     `estFormationError_eq_on_closedNeighborhood` showing that $\hat{\eta}_k^i$ depends only on
     $\{i\} \cup \mathcal{N}_i$.
   - `triggerRound` and `cascadingTriggerYhat` (iterated multi-round trigger reset up to $|V|$
     rounds), proving `cascadingTriggerYhat_satisfiesEventTrigger` unconditionally for
     $\sigma \ge 0$, alongside `not_postTriggerYhat_satisfiesEventTrigger` documenting why
     single-round synchronous reset alone can violate the post-trigger inequality when a neighbor
     resets.
2. **Zero-order hold estimator (ZOH, Section III-C.1)**:
   - `ZOHMessage`, `ZOHState`, single-round `zohYhat` and cascading `zohCascadingYhat`,
     neighbor broadcast consistency `zoh_neighborConsistent`, and event-trigger satisfaction
     `zoh_satisfiesEventTrigger` / `zohCascading_satisfiesEventTrigger`.
3. **Open-loop estimator (OLE, Section III-C.2, eq. 16)**:
   - `OLEMessage`, `OLEState`, `olePredOutput`, `oleAgentPredict`, `oleYhat` /
     `oleCascadingYhat`, reset identity `ole_reset_estError_eq_zero`, neighbor consistency
     `ole_neighborConsistent`, and event-trigger satisfaction `ole_satisfiesEventTrigger` /
     `oleCascading_satisfiesEventTrigger`.
4. **Closed-loop estimator for fully connected networks (CLE, Section III-C.3, eq. 17, `e:CLE`)**:
   - `CLEMessage`, `CLEState`, `clePredictorStep` (repaired output
     $\hat{y}_k = \check{C}_y \hat{x}_k$), `cleLiteralMatrix` / `cleLiteralMatrixStep` (literal
     eq. 17 with third block row $\mathcal{L}_{(n_y)} \check{C}_y$), `cle_zeta_step_eq_etaHat`,
     `cleLiteralMatrixStep_secondRow_eq`, `cle_reset_all_estError_eq_zero`,
     `cle_completeGraph_broadcast_reaches_all`, `cle_allAgentsAgree`, and
     `cle_satisfiesEventTrigger`.
5. **Estimator interchangeability**:
   - `buildClosedLoopTrajectory`, `estimator_interchangeability`, and concrete trajectory
     constructors `ClosedLoopTrajectory.ofZOH`, `ClosedLoopTrajectory.ofOLE`, and
     `ClosedLoopTrajectory.ofCLE`.

## Main declarations

- `triggerViolated`, `postTriggerYhat`, `postTriggerYhat_satisfiesEventTrigger`,
  `estFormationError_eq_on_closedNeighborhood`, `cascadingTriggered`, `cascadingTriggerYhat`,
  `cascadingTriggerYhat_eq_ite`, `not_cascadingTriggered_of_satisfies`,
  `cascadingTriggerYhat_satisfiesEventTrigger`, `not_postTriggerYhat_satisfiesEventTrigger`.
- `neighborChannel`, `ZOHMessage`, `ZOHState`, `zohYhat`, `zohCascadingYhat`,
  `zoh_satisfiesEventTrigger`, `zohCascading_satisfiesEventTrigger`, `zoh_neighborConsistent`.
- `OLEMessage`, `OLEState`, `olePredOutput`, `oleAgentPredict`, `oleYhat`, `oleCascadingYhat`,
  `ole_reset_estError_eq_zero`, `ole_satisfiesEventTrigger`,
  `oleCascading_satisfiesEventTrigger`, `ole_neighborConsistent`.
- `CLEMessage`, `CLEState`, `clePredictorStep`, `cleLiteralMatrix`, `cleLiteralMatrixStep`,
  `cle_zeta_step_eq_etaHat`, `cleLiteralMatrixStep_secondRow_eq`,
  `cle_reset_all_estError_eq_zero`, `cle_satisfiesEventTrigger`,
  `cle_completeGraph_broadcast_reaches_all`, `cle_allAgentsAgree`.
- `buildClosedLoopTrajectory`, `estimator_interchangeability`, `ClosedLoopTrajectory.ofZOH`,
  `ClosedLoopTrajectory.ofOLE`, `ClosedLoopTrajectory.ofCLE`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section III-B
(lines 280–325) and Section III-C (lines 475–570).

## Formalization Notes

Two discrepancies in `arXiv:2209.01888v1` are formally captured and repaired in this module:
1. In Section III-C.3, eq. (17) (`e:CLE`) prints the third block row of the closed-loop estimator
   as $\hat{y}_k = \mathcal{L}_{(n_y)} \check{C}_y(\hat{\theta}_k) \hat{x}_k$ instead of
   $\hat{y}_k = \check{C}_y(\hat{\theta}_k) \hat{x}_k$; `cleLiteralMatrixStep` preserves the
   literal matrix while `clePredictorStep` provides the repaired output equation matching the
   second block row $\hat{\zeta}_{k+1} = \hat{\zeta}_k + \hat{\eta}_k$.
2. In Section III-B, evaluating the local trigger condition once synchronously from pre-trigger
   estimates $\hat{y}_{\mathrm{pred}, k}$ and resetting $e_k^i := 0$ for violating agents does
   not in general preserve the post-trigger inequality
   $\|e_k^i\|_2^2 \le \sigma \|\hat{\eta}_k^i\|_2^2$ when a neighbor resets and reduces
   $\|\hat{\eta}_k^i\|_2^2$ (`not_postTriggerYhat_satisfiesEventTrigger`). Iterating the local
   trigger check within the sampling step (`cascadingTriggerYhat`) resolves this unconditionally
   (`cascadingTriggerYhat_satisfiesEventTrigger`).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Trigger Reset, Cascading Stabilization, and Local Information Property -/

section TriggerAndLocality

/-- Local event-trigger violation predicate for agent $i$:
$\sigma \|\hat{\eta}_k^i\|_2^2 < \|e_k^i\|_2^2$, where $e_k^i = \hat{y}_{\mathrm{pred}}^i - y^i$.
-/
def triggerViolated {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V) : Prop :=
  σ * vecNormSq (estFormationError G r yhatPred i) < vecNormSq (estError yhatPred y i)

/-- Definitional unfolding of `triggerViolated`. -/
theorem triggerViolated_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V) :
    triggerViolated G σ r y yhatPred i ↔
      σ * vecNormSq (estFormationError G r yhatPred i) < vecNormSq (estError yhatPred y i) :=
  by rfl

/-- Single-round synchronous post-trigger output estimate: if agent $i$ violates the trigger
condition, its estimate resets to $y^i$; otherwise it retains $\hat{y}_{\mathrm{pred}}^i$. -/
noncomputable def postTriggerYhat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V) :
    Fin ny → ℝ := by
  classical
  exact if triggerViolated G σ r y yhatPred i then y i else yhatPred i

/-- Post-trigger estimate equals $y^i$ when `triggerViolated` holds at agent $i$. -/
theorem postTriggerYhat_eq_of_violated {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} {r y yhatPred : V → Fin ny → ℝ} {i : V}
    (h : triggerViolated G σ r y yhatPred i) :
    postTriggerYhat G σ r y yhatPred i = y i := by
  classical
  dsimp only [postTriggerYhat]
  split_ifs
  rfl

/-- Post-trigger estimate equals $\hat{y}_{\mathrm{pred}}^i$ when `triggerViolated` fails at $i$.
-/
theorem postTriggerYhat_eq_of_not_violated {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} {r y yhatPred : V → Fin ny → ℝ} {i : V}
    (h : ¬ triggerViolated G σ r y yhatPred i) :
    postTriggerYhat G σ r y yhatPred i = yhatPred i := by
  classical
  dsimp only [postTriggerYhat]
  split_ifs
  rfl

/-- Single-round post-trigger estimation error is bounded by $\sigma$ times the squared norm of
the pre-trigger estimated formation error. -/
theorem postTriggerYhat_estError_le_pre {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (r y yhatPred : V → Fin ny → ℝ) (i : V) :
    vecNormSq (estError (postTriggerYhat G σ r y yhatPred) y i) ≤
      σ * vecNormSq (estFormationError G r yhatPred i) := by
  by_cases h : triggerViolated G σ r y yhatPred i
  · have herr : estError (postTriggerYhat G σ r y yhatPred) y i = 0 := by
      ext c
      simp [estError_apply, postTriggerYhat_eq_of_violated G h]
    rw [herr, (vecNormSq_eq_zero_iff (0 : Fin ny → ℝ)).mpr rfl]
    exact mul_nonneg hσ (vecNormSq_nonneg _)
  · have heq : postTriggerYhat G σ r y yhatPred i = yhatPred i :=
      postTriggerYhat_eq_of_not_violated G h
    have herr : estError (postTriggerYhat G σ r y yhatPred) y i = estError yhatPred y i := by
      ext c
      simp [estError_apply, heq]
    rw [herr]
    exact le_of_not_gt h

/-- Local information property: $\hat{\eta}_k^i$ depends only on the reference $r$ and on the
output estimates $\hat{y}$ over the closed neighborhood $\{i\} \cup \mathcal{N}_i$. -/
theorem estFormationError_eq_on_closedNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ}
    {r r' yhat yhat' : V → Fin ny → ℝ} {i : V}
    (hr : r' = r)
    (hyhat : ∀ j ∈ ({i} : Set V) ∪ G.neighborSet i, yhat' j = yhat j) :
    estFormationError G r' yhat' i = estFormationError G r yhat i := by
  subst hr
  ext c
  simp only [estFormationError_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi_mem : i ∈ ({i} : Set V) ∪ G.neighborSet i := Set.mem_union_left _ rfl
  have hj_mem : j ∈ ({i} : Set V) ∪ G.neighborSet i :=
    Set.mem_union_right _ ((G.mem_neighborFinset i j).mp hj)
  rw [hyhat i hi_mem, hyhat j hj_mem]

/-- Single-round post-trigger satisfaction of the event-trigger condition when no non-triggering
agent's estimated formation error norm decreases below its pre-trigger value. -/
theorem postTriggerYhat_satisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {r y yhatPred : V → Fin ny → ℝ}
    (hmono : ∀ i : V, ¬ triggerViolated G σ r y yhatPred i →
      vecNormSq (estFormationError G r yhatPred i) ≤
        vecNormSq (estFormationError G r (postTriggerYhat G σ r y yhatPred) i)) :
    SatisfiesEventTrigger G σ r y (postTriggerYhat G σ r y yhatPred) := by
  intro i
  by_cases h : triggerViolated G σ r y yhatPred i
  · have herr : estError (postTriggerYhat G σ r y yhatPred) y i = 0 := by
      ext c
      simp [estError_apply, postTriggerYhat_eq_of_violated G h]
    rw [herr, (vecNormSq_eq_zero_iff (0 : Fin ny → ℝ)).mpr rfl]
    exact mul_nonneg hσ (vecNormSq_nonneg _)
  · calc
      vecNormSq (estError (postTriggerYhat G σ r y yhatPred) y i)
          ≤ σ * vecNormSq (estFormationError G r yhatPred i) :=
            postTriggerYhat_estError_le_pre G hσ r y yhatPred i
      _ ≤ σ * vecNormSq (estFormationError G r (postTriggerYhat G σ r y yhatPred) i) :=
            mul_le_mul_of_nonneg_left (hmono i h) hσ

/-- Single-round post-trigger satisfaction of the event-trigger condition when no neighbor of a
non-triggering agent triggers. -/
theorem postTriggerYhat_satisfiesEventTrigger_of_no_neighbor_trigger {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {r y yhatPred : V → Fin ny → ℝ}
    (hno : ∀ i : V, ¬ triggerViolated G σ r y yhatPred i →
      ∀ j ∈ G.neighborSet i, ¬ triggerViolated G σ r y yhatPred j) :
    SatisfiesEventTrigger G σ r y (postTriggerYhat G σ r y yhatPred) := by
  refine postTriggerYhat_satisfiesEventTrigger G hσ fun i hi ↦ ?_
  have heq : estFormationError G r (postTriggerYhat G σ r y yhatPred) i =
      estFormationError G r yhatPred i := by
    refine estFormationError_eq_on_closedNeighborhood G rfl fun j hj ↦ ?_
    rcases hj with rfl | hj
    · exact postTriggerYhat_eq_of_not_violated G hi
    · exact postTriggerYhat_eq_of_not_violated G (hno i hi j hj)
  rw [heq]

private lemma estFormationError_top_fin2 (r u : Fin 2 → Fin 1 → ℝ) :
    estFormationError (⊤ : SimpleGraph (Fin 2)) r u 0 0 =
      (r 0 0 - u 0 0) - (r 1 0 - u 1 0) ∧
    estFormationError (⊤ : SimpleGraph (Fin 2)) r u 1 0 =
      (r 1 0 - u 1 0) - (r 0 0 - u 0 0) := by
  have h0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have h1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  simp [estFormationError_def, h0, h1]

/-- Counterexample showing that a single synchronous round of `postTriggerYhat` does not
unconditionally satisfy `SatisfiesEventTrigger` on the post-trigger estimates, even on the
complete 2-vertex graph with strictly positive threshold $\sigma = 1 > 0$. -/
theorem not_postTriggerYhat_satisfiesEventTrigger :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (ny : ℕ) (σ : ℝ), 0 < σ → ∀ r y yhatPred : V → Fin ny → ℝ,
      SatisfiesEventTrigger G σ r y (postTriggerYhat G σ r y yhatPred)) := by
  intro h
  let G : SimpleGraph (Fin 2) := ⊤
  let r : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let y : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1 / 2
  let yhatPred : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  have hsat := h (Fin 2) G 1 1 zero_lt_one r y yhatPred 0
  have heta := estFormationError_top_fin2 r yhatPred
  have hnv0 : ¬ triggerViolated G 1 r y yhatPred 0 := by
    rw [triggerViolated_def, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
      Fin.sum_univ_one, Fin.sum_univ_one, heta.1]
    simp [estError_apply, r, yhatPred, y]
  have hv1 : triggerViolated G 1 r y yhatPred 1 := by
    rw [triggerViolated_def, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
      Fin.sum_univ_one, Fin.sum_univ_one, heta.2]
    simp [estError_apply, r, yhatPred, y]
    norm_num
  have hp0 : postTriggerYhat G 1 r y yhatPred 0 = yhatPred 0 :=
    postTriggerYhat_eq_of_not_violated G hnv0
  have hp1 : postTriggerYhat G 1 r y yhatPred 1 = y 1 :=
    postTriggerYhat_eq_of_violated G hv1
  have hetaPost := (estFormationError_top_fin2 r (postTriggerYhat G 1 r y yhatPred)).1
  rw [hp0, hp1] at hetaPost
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one] at hsat
  change (estError (postTriggerYhat G 1 r y yhatPred) y 0 0) ^ 2 ≤
    1 * (estFormationError G r (postTriggerYhat G 1 r y yhatPred) 0 0) ^ 2 at hsat
  rw [estError_apply, hp0, hetaPost] at hsat
  simp only [r, yhatPred, y] at hsat
  norm_num at hsat

/-- Iterated multi-round trigger evaluation within a single sampling instant. -/
noncomputable def triggerRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y : V → Fin ny → ℝ) :
    ℕ → (V → Fin ny → ℝ) → (V → Fin ny → ℝ)
  | 0, yhatPred => yhatPred
  | m + 1, yhatPred => postTriggerYhat G σ r y (triggerRound G σ r y m yhatPred)

/-- Cascading post-trigger output estimate obtained by iterating local trigger resets up to
$|V|$ rounds so that no agent violates the event-trigger condition. -/
noncomputable def cascadingTriggerYhat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) : V → Fin ny → ℝ :=
  triggerRound G σ r y (Fintype.card V) yhatPred

private lemma not_triggerViolated_of_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {r y u : V → Fin ny → ℝ} {i : V} (hui : u i = y i) :
    ¬ triggerViolated G σ r y u i := by
  rw [triggerViolated_def, not_lt]
  have herr : estError u y i = 0 := by
    ext c
    simp [estError_apply, hui]
  rw [herr, (vecNormSq_eq_zero_iff (0 : Fin ny → ℝ)).mpr rfl]
  exact mul_nonneg hσ (vecNormSq_nonneg _)

/-- Cascading multi-round trigger reset unconditionally satisfies `SatisfiesEventTrigger` for
any $\sigma \ge 0$ and any finite simple graph. -/
theorem cascadingTriggerYhat_satisfiesEventTrigger {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (r y yhatPred : V → Fin ny → ℝ) :
    SatisfiesEventTrigger G σ r y (cascadingTriggerYhat G σ r y yhatPred) := by
  classical
  let u : ℕ → V → Fin ny → ℝ := fun m ↦ triggerRound G σ r y m yhatPred
  let settled : ℕ → Finset V := fun m ↦ Finset.univ.filter (fun i : V ↦ u m i = y i)
  have hsub : ∀ m : ℕ, settled m ⊆ settled (m + 1) := by
    intro m i hi
    simp only [settled, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hnv : ¬ triggerViolated G σ r y (u m) i := not_triggerViolated_of_eq G hσ hi
    change postTriggerYhat G σ r y (u m) i = y i
    rw [postTriggerYhat_eq_of_not_violated G hnv, hi]
  have hinv : ∀ m : ℕ, SatisfiesEventTrigger G σ r y (u m) ∨ m ≤ (settled m).card := by
    intro m
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ih =>
      by_cases hsat : SatisfiesEventTrigger G σ r y (u m)
      · have hu : u (m + 1) = u m := by
          ext i c
          have hnv : ¬ triggerViolated G σ r y (u m) i := by
            rw [triggerViolated_def, not_lt]
            exact hsat i
          change postTriggerYhat G σ r y (u m) i c = u m i c
          rw [postTriggerYhat_eq_of_not_violated G hnv]
        rw [hu]
        exact Or.inl hsat
      · have hm : m ≤ (settled m).card := ih.resolve_left hsat
        have hex : ∃ i₀ : V, triggerViolated G σ r y (u m) i₀ := by
          by_contra hnone
          apply hsat
          intro i
          by_contra hlt
          exact hnone ⟨i, lt_of_not_ge hlt⟩
        rcases hex with ⟨i₀, hi₀⟩
        have hi₀_not : i₀ ∉ settled m := by
          simp only [settled, Finset.mem_filter, Finset.mem_univ, true_and]
          intro heq
          exact not_triggerViolated_of_eq G hσ heq hi₀
        have hi₀_mem : i₀ ∈ settled (m + 1) := by
          simp only [settled, Finset.mem_filter, Finset.mem_univ, true_and]
          exact postTriggerYhat_eq_of_violated G hi₀
        have hins : insert i₀ (settled m) ⊆ settled (m + 1) :=
          Finset.insert_subset_iff.mpr ⟨hi₀_mem, hsub m⟩
        have hcard : m + 1 ≤ (settled (m + 1)).card := by
          calc
            m + 1 ≤ (settled m).card + 1 := Nat.add_le_add_right hm 1
            _ = (insert i₀ (settled m)).card := (Finset.card_insert_of_notMem hi₀_not).symm
            _ ≤ (settled (m + 1)).card := Finset.card_le_card hins
        exact Or.inr hcard
  rcases hinv (Fintype.card V) with hsat | hcard
  · exact hsat
  · have huniv : settled (Fintype.card V) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    intro i
    have hi : u (Fintype.card V) i = y i := by
      have hmem : i ∈ settled (Fintype.card V) := huniv ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    have herr : estError (u (Fintype.card V)) y i = 0 := by
      ext c
      simp [estError_apply, hi]
    change vecNormSq (estError (u (Fintype.card V)) y i) ≤
      σ * vecNormSq (estFormationError G r (u (Fintype.card V)) i)
    rw [herr, (vecNormSq_eq_zero_iff (0 : Fin ny → ℝ)).mpr rfl]
    exact mul_nonneg hσ (vecNormSq_nonneg _)

/-- When single-round `postTriggerYhat` already satisfies `SatisfiesEventTrigger` on a nonempty
graph, `cascadingTriggerYhat` coincides with `postTriggerYhat`. -/
theorem cascadingTriggerYhat_eq_postTriggerYhat_of_satisfies {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ)
    (r y yhatPred : V → Fin ny → ℝ)
    (hsat : SatisfiesEventTrigger G σ r y (postTriggerYhat G σ r y yhatPred)) :
    cascadingTriggerYhat G σ r y yhatPred = postTriggerYhat G σ r y yhatPred := by
  have hstep : ∀ u : V → Fin ny → ℝ, SatisfiesEventTrigger G σ r y u →
      postTriggerYhat G σ r y u = u := by
    intro u hu
    ext i c
    have hnv : ¬ triggerViolated G σ r y u i := by
      rw [triggerViolated_def, not_lt]
      exact hu i
    rw [postTriggerYhat_eq_of_not_violated G hnv]
  have hround : ∀ m : ℕ, 1 ≤ m →
      triggerRound G σ r y m yhatPred = postTriggerYhat G σ r y yhatPred := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rfl
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [triggerRound, ih hm1, hstep _ hsat]
  exact hround (Fintype.card V) Fintype.card_pos

/-- Cumulative cascading-trigger predicate: agent $i$ actually violates the local event-trigger
condition during at least one round $m < |V|$ of `triggerRound`. -/
def cascadingTriggered {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V) : Prop :=
  ∃ m < Fintype.card V, triggerViolated G σ r y (triggerRound G σ r y m yhatPred) i

/-- Definitional unfolding of `cascadingTriggered`. -/
theorem cascadingTriggered_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V) :
    cascadingTriggered G σ r y yhatPred i ↔
      ∃ m < Fintype.card V, triggerViolated G σ r y (triggerRound G σ r y m yhatPred) i :=
  by rfl

private lemma triggerRound_eq_or {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) :
    ∀ (n : ℕ) (i : V),
      ((∃ m < n, triggerViolated G σ r y (triggerRound G σ r y m yhatPred) i) ∧
          triggerRound G σ r y n yhatPred i = y i) ∨
        ((¬ ∃ m < n, triggerViolated G σ r y (triggerRound G σ r y m yhatPred) i) ∧
          triggerRound G σ r y n yhatPred i = yhatPred i)
  | 0, i => Or.inr ⟨by simp, rfl⟩
  | n + 1, i => by
    by_cases hn : triggerViolated G σ r y (triggerRound G σ r y n yhatPred) i
    · exact Or.inl ⟨⟨n, Nat.lt_succ_self n, hn⟩, postTriggerYhat_eq_of_violated G hn⟩
    · rcases triggerRound_eq_or G σ r y yhatPred n i with ⟨hex, heq⟩ | ⟨hno, heq⟩
      · rcases hex with ⟨m, hm, htrig⟩
        exact Or.inl ⟨⟨m, Nat.lt_succ_of_lt hm, htrig⟩,
          (postTriggerYhat_eq_of_not_violated G hn).trans heq⟩
      · refine Or.inr ⟨?_, (postTriggerYhat_eq_of_not_violated G hn).trans heq⟩
        rintro ⟨m, hm, htrig⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hno ⟨m, hlt, htrig⟩
        · exact hn htrig

/-- Pointwise characterization of `cascadingTriggerYhat` via `cascadingTriggered`: agent $i$'s
estimate resets to $y^i$ if `cascadingTriggered` holds, and stays at $\hat{y}_{\mathrm{pred}}^i$
otherwise. -/
theorem cascadingTriggerYhat_eq_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y yhatPred : V → Fin ny → ℝ) (i : V)
    [Decidable (cascadingTriggered G σ r y yhatPred i)] :
    cascadingTriggerYhat G σ r y yhatPred i =
      if cascadingTriggered G σ r y yhatPred i then y i else yhatPred i := by
  rcases triggerRound_eq_or G σ r y yhatPred (Fintype.card V) i with ⟨h, heq⟩ | ⟨h, heq⟩ <;>
    simp [cascadingTriggerYhat, cascadingTriggered, h, heq]

/-- When the pre-trigger estimates already satisfy `SatisfiesEventTrigger`, no agent triggers in
any cascading round. -/
theorem not_cascadingTriggered_of_satisfies {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} {r y yhatPred : V → Fin ny → ℝ}
    (hsat : SatisfiesEventTrigger G σ r y yhatPred) (i : V) :
    ¬ cascadingTriggered G σ r y yhatPred i := by
  have hround : ∀ m : ℕ, triggerRound G σ r y m yhatPred = yhatPred := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [triggerRound, ih]; ext j c
      have hnv : ¬ triggerViolated G σ r y yhatPred j := not_lt.mpr (hsat j)
      rw [postTriggerYhat_eq_of_not_violated G hnv]
  rintro ⟨m, _, htrig⟩
  rw [hround m, triggerViolated_def] at htrig
  exact not_lt_of_ge (hsat i) htrig

/-- Graph-local broadcast channel from sender $i$ to receiver $j$: delivers `stream k` if and only
if $j$ is adjacent to $i$ in $G$. -/
def neighborChannel {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*}
    (i j : V) (stream : ℕ → Option α) (k : ℕ) : Option α :=
  if G.Adj i j then stream k else none

@[simp]
theorem neighborChannel_eq_of_mem_neighborSet {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : Type*} {i j : V} (hj : j ∈ G.neighborSet i)
    (stream : ℕ → Option α) :
    neighborChannel G i j stream = stream := by
  ext k
  have hadj : G.Adj i j := (G.mem_neighborSet i j).mp hj
  simp [neighborChannel, hadj]

end TriggerAndLocality

/-! ### 2. Zero-Order Hold Estimator (ZOH) -/

section ZeroOrderHold

/-- Broadcast message type $\kappa_k^i = y_k^i \in \mathbb{R}^{n_y}$ for zero-order hold
estimation. -/
abbrev ZOHMessage (ny : ℕ) := Fin ny → ℝ

/-- State of the zero-order hold (ZOH) estimator holding the previous output estimate
$\hat{y}_{\mathrm{pred}, k}^i \in \mathbb{R}^{n_y}$. -/
@[ext]
structure ZOHState (V : Type*) (ny : ℕ) where
  /-- Held output estimate prior to trigger evaluation at step $k$. -/
  yhatPred : V → Fin ny → ℝ

/-- Post-trigger output estimate of ZOH given an arbitrary trigger predicate `trig`. -/
def zohEvalYhat {V : Type*} {ny : ℕ} (s : ZOHState V ny) (trig : V → Prop) [DecidablePred trig]
    (y : V → Fin ny → ℝ) (i : V) : Fin ny → ℝ := if trig i then y i else s.yhatPred i

/-- One-step ZOH state update given a trigger predicate `trig` and current output `y`. -/
def zohStep {V : Type*} {ny : ℕ} (s : ZOHState V ny) (trig : V → Prop) [DecidablePred trig]
    (y : V → Fin ny → ℝ) : ZOHState V ny := ⟨zohEvalYhat s trig y⟩

/-- Single-round synchronous ZOH state trajectory. -/
noncomputable def zohStateSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) : ℕ → ZOHState V ny
  | 0 => s₀
  | k + 1 => ⟨postTriggerYhat G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred⟩

/-- Single-round synchronous ZOH output estimate trajectory $\hat{y}_k^i$. -/
noncomputable def zohYhat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) (k : ℕ) : V → Fin ny → ℝ :=
  postTriggerYhat G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred

/-- Cascading-trigger ZOH state trajectory. -/
noncomputable def zohCascadingStateSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) :
    ℕ → ZOHState V ny
  | 0 => s₀
  | k + 1 => ⟨cascadingTriggerYhat G σ (r k) (y k) (zohCascadingStateSeq G σ r y s₀ k).yhatPred⟩

/-- Cascading-trigger ZOH output estimate trajectory $\hat{y}_k^i$. -/
noncomputable def zohCascadingYhat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny)
    (k : ℕ) : V → Fin ny → ℝ :=
  cascadingTriggerYhat G σ (r k) (y k) (zohCascadingStateSeq G σ r y s₀ k).yhatPred

/-- ZOH post-trigger estimate equals $y_k^i$ when triggered at $(k, i)$. -/
theorem zohYhat_eq_of_triggered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) (k : ℕ) (i : V)
    (htrig : triggerViolated G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred i) :
    zohYhat G σ r y s₀ k i = y k i :=
  postTriggerYhat_eq_of_violated G htrig

/-- ZOH post-trigger estimate retains the held value when not triggered at $(k, i)$. -/
theorem zohYhat_eq_of_not_triggered {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) (k : ℕ)
    (i : V) (htrig : ¬ triggerViolated G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred i) :
    zohYhat G σ r y s₀ k i = (zohStateSeq G σ r y s₀ k).yhatPred i :=
  postTriggerYhat_eq_of_not_violated G htrig

/-- Single-round ZOH satisfies `SatisfiesEventTrigger` at step $k$ whenever no non-triggering
agent's estimated formation error norm decreases below its pre-trigger value. -/
theorem zoh_satisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) (k : ℕ)
    (hmono : ∀ i : V, ¬ triggerViolated G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred i →
      vecNormSq (estFormationError G (r k) (zohStateSeq G σ r y s₀ k).yhatPred i) ≤
        vecNormSq (estFormationError G (r k) (zohYhat G σ r y s₀ k) i)) :
    SatisfiesEventTrigger G σ (r k) (y k) (zohYhat G σ r y s₀ k) :=
  postTriggerYhat_satisfiesEventTrigger G hσ hmono

/-- Cascading-trigger ZOH unconditionally satisfies `SatisfiesEventTrigger` at every step $k$
for any $\sigma \ge 0$. -/
theorem zohCascading_satisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (r y : ℕ → V → Fin ny → ℝ)
    (s₀ : ZOHState V ny) (k : ℕ) :
    SatisfiesEventTrigger G σ (r k) (y k) (zohCascadingYhat G σ r y s₀ k) :=
  cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k) (y k)
    (zohCascadingStateSeq G σ r y s₀ k).yhatPred

/-- Broadcast stream emitted by agent $i$ under single-round ZOH: `some (y k i)` when
triggered at step $k$, and `none` otherwise. -/
noncomputable def zohBroadcastStream {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny)
    (i : V) (k : ℕ) : Option (ZOHMessage ny) := by
  classical
  exact if triggerViolated G σ (r k) (y k) (zohStateSeq G σ r y s₀ k).yhatPred i
    then some (y k i) else none

/-- Neighbor-side ZOH receiver reconstruction from an initial estimate `init` and a broadcast
stream `stream : ℕ → Option (ZOHMessage ny)`. -/
def zohReconstruct {ny : ℕ} (init : Fin ny → ℝ)
    (stream : ℕ → Option (ZOHMessage ny)) : ℕ → Fin ny → ℝ
  | 0 => (stream 0).getD init
  | k + 1 => (stream (k + 1)).getD (zohReconstruct init stream k)

/-- Neighbor consistency for ZOH: any neighbor $j \in \mathcal{N}_i$ receiving agent $i$'s
broadcast stream over the graph channel $(i, j)$ reconstructs the exact same estimate sequence
$\hat{y}_k^i$ as agent $i$. -/
theorem zoh_neighborConsistent {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y : ℕ → V → Fin ny → ℝ) (s₀ : ZOHState V ny) (i j : V)
    (hj : j ∈ G.neighborSet i) (k : ℕ) :
    zohReconstruct (s₀.yhatPred i)
      (neighborChannel G i j (zohBroadcastStream G σ r y s₀ i)) k =
      zohYhat G σ r y s₀ k i := by
  classical
  rw [neighborChannel_eq_of_mem_neighborSet G hj]
  induction k with
  | zero =>
    have hseq0 : zohStateSeq G σ r y s₀ 0 = s₀ := rfl
    by_cases h0 : triggerViolated G σ (r 0) (y 0) s₀.yhatPred i
    · simp [zohReconstruct, zohBroadcastStream, zohYhat, hseq0, h0,
        postTriggerYhat_eq_of_violated G h0]
    · simp [zohReconstruct, zohBroadcastStream, zohYhat, hseq0, h0,
        postTriggerYhat_eq_of_not_violated G h0]
  | succ k ih =>
    by_cases hk : triggerViolated G σ (r (k + 1)) (y (k + 1))
        (zohStateSeq G σ r y s₀ (k + 1)).yhatPred i
    · simp [zohReconstruct, zohBroadcastStream, zohYhat, hk, postTriggerYhat_eq_of_violated G hk]
    · have hb : zohBroadcastStream G σ r y s₀ i (k + 1) = none := by
        simp [zohBroadcastStream, hk]
      have hseq : (zohStateSeq G σ r y s₀ (k + 1)).yhatPred = zohYhat G σ r y s₀ k := rfl
      rw [zohReconstruct, hb, Option.getD_none, ih]
      symm
      rw [zohYhat, postTriggerYhat_eq_of_not_violated G hk, hseq]

end ZeroOrderHold

/-! ### 3. Open-Loop Estimator (OLE) -/

section OpenLoopEstimator

/-- Broadcast message type $\kappa_k^i = [(x_k^i)^\top, (\theta_k^i)^\top]^\top$ for open-loop
estimation. -/
abbrev OLEMessage (nx nθ : ℕ) := (Fin nx → ℝ) × (Fin nθ → ℝ)

/-- State of the open-loop estimator (OLE) storing the predicted agent state
$\hat{x}_k^i \in \mathbb{R}^{n_x}$ and predicted scheduling parameter
$\hat{\theta}_k^i \in \mathbb{R}^{n_\theta}$. -/
@[ext]
structure OLEState (V : Type*) (nx nθ : ℕ) where
  /-- Predicted agent state $\hat{x}_k^i$. -/
  xhat : V → Fin nx → ℝ
  /-- Predicted scheduling parameter $\hat{\theta}_k^i$. -/
  thetahat : V → Fin nθ → ℝ

/-- Pre-trigger output prediction $\hat{y}_{\mathrm{pred}, k}^i = C_y(\hat{\theta}_k^i)
\hat{x}_k^i$ for OLE. -/
def olePredOutput {V : Type*} {nθ nx ny : ℕ} (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (s : OLEState V nx nθ) (i : V) : Fin ny → ℝ := evalCyθ (s.thetahat i) *ᵥ s.xhat i

/-- Single-agent open-loop state and parameter prediction update
$(\hat{x}_{k+1}^i, \hat{\theta}_{k+1}^i) = (A(\theta_{\mathrm{post}}^i) x_{\mathrm{post}}^i,
f_{\mathrm{OLE}}(\theta_{\mathrm{post}}^i, x_{\mathrm{post}}^i))$. -/
def oleAgentPredict {nθ nx : ℕ} (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (xPost : Fin nx → ℝ) (θPost : Fin nθ → ℝ) : (Fin nx → ℝ) × (Fin nθ → ℝ) :=
  (evalAθ θPost *ᵥ xPost, schedPred θPost xPost)

/-- Parameter-evaluated state matrix $A(\theta)$ induced by a `PolytopicLPVAgent` and a simplex
coordinate map $\theta \mapsto \alpha(\theta)$. -/
def PolytopicLPVAgent.evalAOfCoord {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (θ : Fin nθ → ℝ) : Matrix (Fin nx) (Fin nx) ℝ := plant.evalA (coord θ)

/-- Parameter-evaluated output matrix $C_y(\theta)$ induced by a `PolytopicLPVAgent` and a
simplex coordinate map $\theta \mapsto \alpha(\theta)$. -/
def PolytopicLPVAgent.evalCyOfCoord {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (θ : Fin nθ → ℝ) : Matrix (Fin ny) (Fin nx) ℝ := plant.evalCy (coord θ)

/-- Single-round synchronous OLE state trajectory. -/
noncomputable def oleStateSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) : ℕ → OLEState V nx nθ
  | 0 => s₀
  | k + 1 => by
    classical
    let sk := oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k
    let yk := fun i ↦ evalCyθ (θ k i) *ᵥ x k i
    let yhatPred := olePredOutput evalCyθ sk
    let xPost := fun i ↦ if triggerViolated G σ (r k) yk yhatPred i then x k i else sk.xhat i
    let θPost := fun i ↦
      if triggerViolated G σ (r k) yk yhatPred i then θ k i else sk.thetahat i
    exact { xhat := fun i ↦ (oleAgentPredict evalAθ schedPred (xPost i) (θPost i)).1
            thetahat := fun i ↦ (oleAgentPredict evalAθ schedPred (xPost i) (θPost i)).2 }

/-- Single-round synchronous OLE output estimate trajectory $\hat{y}_k^i$. -/
noncomputable def oleYhat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (k : ℕ) : V → Fin ny → ℝ :=
  postTriggerYhat G σ (r k) (fun i ↦ evalCyθ (θ k i) *ᵥ x k i)
    (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k))

/-- Cascading-trigger OLE state trajectory. -/
noncomputable def oleCascadingStateSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) : ℕ → OLEState V nx nθ
  | 0 => s₀
  | k + 1 => by
    classical
    let sk := oleCascadingStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k
    let yk := fun i ↦ evalCyθ (θ k i) *ᵥ x k i
    let yhatPred := olePredOutput evalCyθ sk
    let xPost := fun i ↦ if cascadingTriggered G σ (r k) yk yhatPred i then x k i else sk.xhat i
    let θPost := fun i ↦
      if cascadingTriggered G σ (r k) yk yhatPred i then θ k i else sk.thetahat i
    exact { xhat := fun i ↦ (oleAgentPredict evalAθ schedPred (xPost i) (θPost i)).1
            thetahat := fun i ↦ (oleAgentPredict evalAθ schedPred (xPost i) (θPost i)).2 }

/-- Cascading-trigger OLE output estimate trajectory $\hat{y}_k^i$. -/
noncomputable def oleCascadingYhat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (k : ℕ) : V → Fin ny → ℝ :=
  cascadingTriggerYhat G σ (r k) (fun i ↦ evalCyθ (θ k i) *ᵥ x k i)
    (olePredOutput evalCyθ (oleCascadingStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k))

/-- When agent $i$ triggers at step $k$ in OLE, its state and scheduling parameter reset to
$(x_k^i, \theta_k^i)$, setting its output estimation error $e_k^i = \hat{y}_k^i - y_k^i$ to
zero. -/
theorem ole_reset_estError_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (k : ℕ) (i : V)
    (htrig : triggerViolated G σ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
      (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k)) i) :
    estError (oleYhat G σ evalAθ evalCyθ schedPred r x θ s₀ k)
      (fun j ↦ evalCyθ (θ k j) *ᵥ x k j) i = 0 := by
  ext c
  rw [estError_apply, oleYhat, postTriggerYhat_eq_of_violated G htrig, sub_self]; rfl

/-- Single-round OLE satisfies `SatisfiesEventTrigger` at step $k$ whenever no non-triggering
agent's estimated formation error norm decreases below its pre-trigger value. -/
theorem ole_satisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (k : ℕ)
    (hmono : ∀ i : V, ¬ triggerViolated G σ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
        (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k)) i →
      vecNormSq (estFormationError G (r k)
        (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k)) i) ≤
        vecNormSq (estFormationError G (r k) (oleYhat G σ evalAθ evalCyθ schedPred r x θ s₀ k) i)) :
    SatisfiesEventTrigger G σ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
      (oleYhat G σ evalAθ evalCyθ schedPred r x θ s₀ k) :=
  postTriggerYhat_satisfiesEventTrigger G hσ hmono

/-- Cascading-trigger OLE unconditionally satisfies `SatisfiesEventTrigger` at every step $k$
for any $\sigma \ge 0$. -/
theorem oleCascading_satisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx ny : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (k : ℕ) :
    SatisfiesEventTrigger G σ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
      (oleCascadingYhat G σ evalAθ evalCyθ schedPred r x θ s₀ k) :=
  cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
    (olePredOutput evalCyθ (oleCascadingStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k))

/-- Broadcast stream emitted by agent $i$ under single-round OLE:
`some (x k i, θ k i)` when triggered at step $k$, and `none` otherwise. -/
noncomputable def oleBroadcastStream {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (i : V) (k : ℕ) : Option (OLEMessage nx nθ) := by
  classical
  let sk := oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k
  exact if triggerViolated G σ (r k) (fun j ↦ evalCyθ (θ k j) *ᵥ x k j)
      (olePredOutput evalCyθ sk) i
    then some (x k i, θ k i) else none

/-- Neighbor-side OLE state reconstruction from initial state `(xInit, θInit)` and broadcast
stream `stream : ℕ → Option (OLEMessage nx nθ)`. -/
def oleReconstructState {nθ nx : ℕ} (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (xInit : Fin nx → ℝ) (θInit : Fin nθ → ℝ)
    (stream : ℕ → Option (OLEMessage nx nθ)) : ℕ → (Fin nx → ℝ) × (Fin nθ → ℝ)
  | 0 => (xInit, θInit)
  | k + 1 =>
    let post := (stream k).getD (oleReconstructState evalAθ schedPred xInit θInit stream k)
    oleAgentPredict evalAθ schedPred post.1 post.2

/-- Neighbor-side OLE output estimate reconstructed at step $k$ from `stream`. -/
def oleReconstructYhat {nθ nx ny : ℕ} (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (xInit : Fin nx → ℝ) (θInit : Fin nθ → ℝ)
    (stream : ℕ → Option (OLEMessage nx nθ)) (k : ℕ) : Fin ny → ℝ :=
  let post := (stream k).getD (oleReconstructState evalAθ schedPred xInit θInit stream k)
  evalCyθ post.2 *ᵥ post.1

/-- Neighbor consistency for OLE: any neighbor $j \in \mathcal{N}_i$ receiving agent $i$'s
broadcast stream over the graph channel $(i, j)$ reconstructs the exact same state and output
estimate sequence $\hat{y}_k^i$ as agent $i$. -/
theorem ole_neighborConsistent {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx ny : ℕ} (σ : ℝ) (evalAθ : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (evalCyθ : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (r : ℕ → V → Fin ny → ℝ) (x : ℕ → V → Fin nx → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (s₀ : OLEState V nx nθ) (i j : V) (hj : j ∈ G.neighborSet i) (k : ℕ) :
    oleReconstructYhat evalAθ evalCyθ schedPred (s₀.xhat i) (s₀.thetahat i)
      (neighborChannel G i j (oleBroadcastStream G σ evalAθ evalCyθ schedPred r x θ s₀ i)) k =
      oleYhat G σ evalAθ evalCyθ schedPred r x θ s₀ k i := by
  classical
  rw [neighborChannel_eq_of_mem_neighborSet G hj]
  let stream := oleBroadcastStream G σ evalAθ evalCyθ schedPred r x θ s₀ i
  have hstate : ∀ m : ℕ, oleReconstructState evalAθ schedPred (s₀.xhat i) (s₀.thetahat i) stream m =
      ((oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ m).xhat i,
       (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ m).thetahat i) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [oleReconstructState, ih]
      by_cases hm : triggerViolated G σ (r m) (fun u ↦ evalCyθ (θ m u) *ᵥ x m u)
          (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ m)) i <;>
        simp [stream, oleBroadcastStream, oleStateSeq, hm]
  dsimp only [oleReconstructYhat]; rw [hstate k]
  by_cases hk : triggerViolated G σ (r k) (fun u ↦ evalCyθ (θ k u) *ᵥ x k u)
      (olePredOutput evalCyθ (oleStateSeq G σ evalAθ evalCyθ schedPred r x θ s₀ k)) i
  · simp [oleBroadcastStream, hk, oleYhat, postTriggerYhat_eq_of_violated G hk]
  · simp [oleBroadcastStream, hk, oleYhat, postTriggerYhat_eq_of_not_violated G hk, olePredOutput]

end OpenLoopEstimator

/-! ### 4. Closed-Loop Estimator for Fully Connected Network (CLE) -/

section ClosedLoopEstimator

/-- Broadcast message type $\kappa_k^i = [(\theta_k^i)^\top, (x_k^i)^\top, (\zeta_k^i)^\top]^\top$
for closed-loop estimation over a fully connected network. -/
abbrev CLEMessage (nθ nx ny : ℕ) := (Fin nθ → ℝ) × (Fin nx → ℝ) × (Fin ny → ℝ)

/-- Network-wide state maintained by each agent in the closed-loop estimator (CLE), storing
estimates $(\hat{\theta}_k, \hat{x}_k, \hat{\zeta}_k)$ of all agents' scheduling parameters,
states, and integrator states. -/
@[ext]
structure CLEState (V : Type*) (nθ nx ny : ℕ) where
  /-- Estimated scheduling parameter $\hat{\theta}_k^i \in \mathbb{R}^{n_\theta}$. -/
  thetahat : V → Fin nθ → ℝ
  /-- Estimated agent state $\hat{x}_k^i \in \mathbb{R}^{n_x}$. -/
  xhat : V → Fin nx → ℝ
  /-- Estimated integrator state $\hat{\zeta}_k^i \in \mathbb{R}^{n_y}$. -/
  zetahat : V → Fin ny → ℝ

/-- Intended closed-loop predictor step for CLE producing $(\hat{x}_{k+1}, \hat{\zeta}_{k+1},
\hat{y}_k)$ with output $\hat{y}_k = \check{C}_y(\hat{\theta}_k) \hat{x}_k$, state prediction
$\hat{x}_{k+1} = (\check{A}(\hat{\theta}_k) +
\check{B}_u(\hat{\theta}_k)\check{F}_x(\hat{\theta}_k)) \hat{x}_k +
\check{B}_u(\hat{\theta}_k)\check{F}_\zeta(\hat{\theta}_k)\hat{\zeta}_k$, and integrator
prediction $\hat{\zeta}_{k+1} = -\mathcal{L}_{(n_y)} \check{C}_y(\hat{\theta}_k)\hat{x}_k +
\hat{\zeta}_k + \mathcal{L}_{(n_y)} r_k$. -/
def clePredictorStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (αhat : V → Fin s → ℝ) (xhat : V → Fin nx → ℝ)
    (zetahat : V → Fin ny → ℝ) (r : V → Fin ny → ℝ) :
    (V → Fin nx → ℝ) × (V → Fin ny → ℝ) × (V → Fin ny → ℝ) :=
  let xVec := Function.uncurry xhat
  let zetaVec := Function.uncurry zetahat
  let rVec := Function.uncurry r
  let aclHat := stackedA plant αhat +
    stackedBu plant αhat * blockDiagAgent (fun v ↦ ctrl.evalFx (αhat v))
  let bfzHat := stackedBu plant αhat * blockDiagAgent (fun v ↦ ctrl.evalFzeta (αhat v))
  let lCy := kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat
  let xhatNext := Function.curry (aclHat *ᵥ xVec + bfzHat *ᵥ zetaVec)
  let zetahatNext := Function.curry (-lCy *ᵥ xVec + zetaVec + kronEye (G.lapMatrix ℝ) ny *ᵥ rVec)
  let yhat := Function.curry (stackedCy plant αhat *ᵥ xVec)
  (xhatNext, zetahatNext, yhat)

private lemma kronEye_mul_stackedCy_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ)
    (x : V → Fin nx → ℝ) (v : V) (c : Fin ny) :
    ((kronEye (G.lapMatrix ℝ) ny * stackedCy plant α) *ᵥ Function.uncurry x) (v, c) =
      ∑ u : V, (G.lapMatrix ℝ) v u * (plant.evalCy (α u) *ᵥ x u) c := by
  rw [← Matrix.mulVec_mulVec]
  have h : stackedCy plant α *ᵥ Function.uncurry x =
      Function.uncurry (fun u ↦ plant.evalCy (α u) *ᵥ x u) := by
    ext ⟨u, j⟩
    rw [Function.uncurry_apply_pair, stackedCy_def, blockDiagAgent_mulVec_uncurry]
  rw [h, kronEye_mulVec_uncurry]

/-- Agentwise output of `clePredictorStep` equals $\hat{y}_k^v = C_y(\hat{\theta}_k^v)
\hat{x}_k^v$. -/
theorem clePredictorStep_yhat_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (αhat : V → Fin s → ℝ) (xhat : V → Fin nx → ℝ)
    (zetahat : V → Fin ny → ℝ) (r : V → Fin ny → ℝ) (v : V) :
    (clePredictorStep G plant ctrl αhat xhat zetahat r).2.2 v =
      plant.evalCy (αhat v) *ᵥ xhat v := by
  ext c
  dsimp only [clePredictorStep]
  rw [Function.curry_apply, stackedCy_def, blockDiagAgent_mulVec_uncurry]

/-- In `clePredictorStep`, the predicted integrator state satisfies
$\hat{\zeta}_{k+1} = \hat{\zeta}_k + \hat{\eta}_k$, where
$\hat{\eta}_k = \mathcal{L}_{(n_y)}(r_k - \hat{y}_k)$. -/
theorem cle_zeta_step_eq_etaHat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (αhat : V → Fin s → ℝ) (xhat : V → Fin nx → ℝ)
    (zetahat : V → Fin ny → ℝ) (r : V → Fin ny → ℝ) :
    let res := clePredictorStep G plant ctrl αhat xhat zetahat r
    res.2.1 = zetahat + estFormationError G r res.2.2 := by
  intro res
  ext v c
  have heta := congr_fun (estFormationError_eq_kronEye_mulVec G r res.2.2) (v, c)
  rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at heta
  have hLCy := kronEye_mul_stackedCy_mulVec G plant αhat xhat v c
  have hyhat : ∀ u : V, res.2.2 u c = (plant.evalCy (αhat u) *ᵥ xhat u) c := fun u ↦ by
    dsimp only [res]
    rw [clePredictorStep_yhat_apply]
  have hres1 : res.2.1 v c =
      -((kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat) *ᵥ Function.uncurry xhat) (v, c) +
        zetahat v c + (kronEye (G.lapMatrix ℝ) ny *ᵥ Function.uncurry r) (v, c) := by
    simp [res, clePredictorStep, Matrix.neg_mulVec]
  rw [Pi.add_apply, Pi.add_apply, hres1, heta, hLCy, kronEye_mulVec_uncurry]
  simp_rw [Pi.sub_apply, hyhat, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Literal block matrix from the source closed-loop estimator equation with third block row
$\mathcal{L}_{(n_y)} \check{C}_y(\hat{\theta}_k)$. -/
def cleLiteralMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αhat : V → Fin s → ℝ) :
    Matrix (StateIdx V nx ny) (StateIdx V nx ny) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl v, Sum.inl u =>
        (stackedA plant αhat +
          stackedBu plant αhat * blockDiagAgent (fun a ↦ ctrl.evalFx (αhat a))) v u
    | Sum.inl v, Sum.inr (Sum.inl u) =>
        (stackedBu plant αhat * blockDiagAgent (fun a ↦ ctrl.evalFzeta (αhat a))) v u
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl v), Sum.inl u =>
        -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat) v u
    | Sum.inr (Sum.inl v), Sum.inr (Sum.inl u) => if v = u then 1 else 0
    | Sum.inr (Sum.inl v), Sum.inr (Sum.inr u) => kronEye (G.lapMatrix ℝ) ny v u
    | Sum.inr (Sum.inr v), Sum.inl u =>
        (kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat) v u
    | Sum.inr (Sum.inr _), Sum.inr _ => 0

/-- Literal matrix-vector evaluation of the source closed-loop estimator equation. -/
def cleLiteralMatrixStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (αhat : V → Fin s → ℝ) (xhat : V → Fin nx → ℝ)
    (zetahat : V → Fin ny → ℝ) (r : V → Fin ny → ℝ) :
    (V → Fin nx → ℝ) × (V → Fin ny → ℝ) × (V → Fin ny → ℝ) :=
  let prod := cleLiteralMatrix G plant ctrl αhat *ᵥ packState xhat zetahat r
  (fun v c ↦ prod (Sum.inl (v, c)),
   fun v c ↦ prod (Sum.inr (Sum.inl (v, c))),
   fun v c ↦ prod (Sum.inr (Sum.inr (v, c))))

/-- In `cleLiteralMatrixStep`, the second block row updates
$\hat{\zeta}_{k+1} = \hat{\zeta}_k +
\mathcal{L}_{(n_y)}(r_k - \check{C}_y(\hat{\theta}_k)\hat{x}_k)$
while the third block row outputs $\mathcal{L}_{(n_y)} \check{C}_y(\hat{\theta}_k)\hat{x}_k$. -/
theorem cleLiteralMatrixStep_secondRow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (αhat : V → Fin s → ℝ) (xhat : V → Fin nx → ℝ)
    (zetahat : V → Fin ny → ℝ) (r : V → Fin ny → ℝ) :
    let res := cleLiteralMatrixStep G plant ctrl αhat xhat zetahat r
    let yhatIntended : V → Fin ny → ℝ := fun v ↦ plant.evalCy (αhat v) *ᵥ xhat v
    res.2.1 = zetahat + estFormationError G r yhatIntended ∧
      res.2.2 = Function.curry ((kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat) *ᵥ
        Function.uncurry xhat) := by
  intro res yhatIntended
  have hLCy := fun v c ↦ kronEye_mul_stackedCy_mulVec G plant αhat xhat v c
  refine ⟨?_, ?_⟩
  · ext v c
    have heta := congr_fun (estFormationError_eq_kronEye_mulVec G r yhatIntended) (v, c)
    rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at heta
    simp only [res, cleLiteralMatrixStep, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      cleLiteralMatrix, Matrix.of_apply, packState_def, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply]
    have h1 : (∑ x_1 : V × Fin nx,
        -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant αhat) (v, c) x_1 *
        Function.uncurry xhat x_1) =
        -(∑ u : V, (G.lapMatrix ℝ) v u * (plant.evalCy (αhat u) *ᵥ xhat u) c) := by
      rw [← hLCy v c, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
    have h2 : (∑ x_1 : V × Fin ny,
        (if (v, c) = x_1 then (1 : ℝ) else 0) * Function.uncurry zetahat x_1) =
        zetahat v c := by
      simp
    have h3 : (∑ x_1 : V × Fin ny,
        kronEye (G.lapMatrix ℝ) ny (v, c) x_1 * Function.uncurry r x_1) =
        ∑ u : V, (G.lapMatrix ℝ) v u * r u c :=
      kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny r v c
    rw [h1, h2, h3, heta]
    simp_rw [Pi.sub_apply, yhatIntended, mul_sub, Finset.sum_sub_distrib]
    ring
  · ext v c
    simp only [res, cleLiteralMatrixStep, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      cleLiteralMatrix, Matrix.of_apply, packState_def, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, Function.curry_apply]

/-- Post-trigger CLE network state given a trigger predicate `trig` and true network states
`(θ, x, ζ)`. -/
def clePostState {V : Type*} {nθ nx ny : ℕ} (s : CLEState V nθ nx ny) (trig : V → Prop)
    [DecidablePred trig] (θ : V → Fin nθ → ℝ) (x : V → Fin nx → ℝ)
    (ζ : V → Fin ny → ℝ) : CLEState V nθ nx ny where
  thetahat := fun i ↦ if trig i then θ i else s.thetahat i
  xhat := fun i ↦ if trig i then x i else s.xhat i
  zetahat := fun i ↦ if trig i then ζ i else s.zetahat i

/-- Network-level scheduling predictor type $\hat{\theta}_{k+1} = f(\hat{\theta}_k, \hat{x}_k,
\hat{\zeta}_k, r_k)$ for closed-loop estimation (CLE). -/
abbrev CLESchedPred (V : Type*) (nθ nx ny : ℕ) :=
  (V → Fin nθ → ℝ) → (V → Fin nx → ℝ) → (V → Fin ny → ℝ) → (V → Fin ny → ℝ) →
    (V → Fin nθ → ℝ)

/-- Cascading-trigger CLE state trajectory. -/
noncomputable def cleCascadingStateSeq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (x : ℕ → V → Fin nx → ℝ) (ζ : ℕ → V → Fin ny → ℝ)
    (s₀ : CLEState V nθ nx ny) : ℕ → CLEState V nθ nx ny
  | 0 => s₀
  | k + 1 => by
    classical
    let sk := cleCascadingStateSeq G σ plant ctrl schedPred coord r θ x ζ s₀ k
    let yk := fun i ↦ plant.evalCy (coord (θ k i)) *ᵥ x k i
    let yhatPred := fun i ↦ plant.evalCy (coord (sk.thetahat i)) *ᵥ sk.xhat i
    let sPost := clePostState sk (cascadingTriggered G σ (r k) yk yhatPred) (θ k) (x k) (ζ k)
    let pred := clePredictorStep G plant ctrl (fun i ↦ coord (sPost.thetahat i))
      sPost.xhat sPost.zetahat (r k)
    exact
      { thetahat := schedPred sPost.thetahat sPost.xhat sPost.zetahat (r k)
        xhat := pred.1
        zetahat := pred.2.1 }

/-- Cascading-trigger CLE output estimate trajectory $\hat{y}_k^i$. -/
noncomputable def cleCascadingYhat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (x : ℕ → V → Fin nx → ℝ) (ζ : ℕ → V → Fin ny → ℝ)
    (s₀ : CLEState V nθ nx ny) (k : ℕ) : V → Fin ny → ℝ :=
  let sk := cleCascadingStateSeq G σ plant ctrl schedPred coord r θ x ζ s₀ k
  let yk := fun i ↦ plant.evalCy (coord (θ k i)) *ᵥ x k i
  let yhatPred := fun i ↦ plant.evalCy (coord (sk.thetahat i)) *ᵥ sk.xhat i
  cascadingTriggerYhat G σ (r k) yk yhatPred

/-- When all agents trigger on $G = \top$ in CLE, the post-trigger output equals $y_k$
(`estError = 0`) and `SatisfiesEventTrigger` holds for any $\sigma \ge 0$. -/
theorem cle_reset_all_estError_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {nθ nx nw nu ny s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (sCur : CLEState V nθ nx ny) (trig : V → Prop) [DecidablePred trig]
    (hall : ∀ i : V, trig i)
    (r : V → Fin ny → ℝ) (θ : V → Fin nθ → ℝ)
    (x : V → Fin nx → ℝ) (ζ : V → Fin ny → ℝ) :
    let sPost := clePostState sCur trig θ x ζ
    let yhat := (clePredictorStep (⊤ : SimpleGraph V) plant ctrl
      (fun i ↦ coord (sPost.thetahat i)) sPost.xhat sPost.zetahat r).2.2
    let y := fun i ↦ plant.evalCy (coord (θ i)) *ᵥ x i
    yhat = y ∧ estError yhat y = 0 ∧ SatisfiesEventTrigger (⊤ : SimpleGraph V) σ r y yhat := by
  intro sPost yhat y
  have hyhat : yhat = y := by
    ext v c
    dsimp only [yhat]
    rw [clePredictorStep_yhat_apply]
    simp [sPost, clePostState, hall v, y]
  have herr : estError yhat y = 0 := by
    ext v c
    simp [estError_apply, hyhat]
  refine ⟨hyhat, herr, fun i ↦ ?_⟩
  rw [herr]
  change vecNormSq (0 : Fin ny → ℝ) ≤ σ * vecNormSq (estFormationError (⊤ : SimpleGraph V) r yhat i)
  rw [(vecNormSq_eq_zero_iff (0 : Fin ny → ℝ)).mpr rfl]
  exact mul_nonneg hσ (vecNormSq_nonneg _)

/-- CLE unconditionally satisfies `SatisfiesEventTrigger` at every step $k$ for any $\sigma \ge 0$.
-/
theorem cle_satisfiesEventTrigger {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (x : ℕ → V → Fin nx → ℝ) (ζ : ℕ → V → Fin ny → ℝ)
    (s₀ : CLEState V nθ nx ny) (k : ℕ) :
    SatisfiesEventTrigger G σ (r k) (fun i ↦ plant.evalCy (coord (θ k i)) *ᵥ x k i)
      (cleCascadingYhat G σ plant ctrl schedPred coord r θ x ζ s₀ k) :=
  cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k)
    (fun i ↦ plant.evalCy (coord (θ k i)) *ᵥ x k i)
    (fun i ↦ plant.evalCy (coord ((cleCascadingStateSeq G σ plant ctrl schedPred coord
      r θ x ζ s₀ k).thetahat i)) *ᵥ
      (cleCascadingStateSeq G σ plant ctrl schedPred coord r θ x ζ s₀ k).xhat i)

/-- On the complete communication graph $G = \top$, every pair of distinct agents $u \neq v$ is
adjacent, so every broadcast message reaches all agents in the network. -/
theorem cle_completeGraph_broadcast_reaches_all {V : Type*} (u v : V) (huv : u ≠ v) :
    (⊤ : SimpleGraph V).Adj u v :=
  huv

/-- Local CLE update step executed by agent `agent` on its full-network state estimate upon
receiving broadcasts from all adjacent senders (which on $G = \top$ includes every $i \neq
\mathrm{agent}$). -/
noncomputable def cleLocalAgentStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (agent : V) (sCur : CLEState V nθ nx ny) (trig : V → Prop) [DecidablePred trig]
    (r : V → Fin ny → ℝ) (θ : V → Fin nθ → ℝ)
    (x : V → Fin nx → ℝ) (ζ : V → Fin ny → ℝ) : CLEState V nθ nx ny :=
  let recv := fun i ↦ (i = agent ∨ G.Adj i agent) ∧ trig i
  let thetahatPost := fun i ↦ if recv i then θ i else sCur.thetahat i
  let xhatPost := fun i ↦ if recv i then x i else sCur.xhat i
  let zetahatPost := fun i ↦ if recv i then ζ i else sCur.zetahat i
  let pred := clePredictorStep G plant ctrl (fun i ↦ coord (thetahatPost i))
    xhatPost zetahatPost r
  { thetahat := schedPred thetahatPost xhatPost zetahatPost r
    xhat := pred.1
    zetahat := pred.2.1 }

/-- Trajectory of local CLE state copies maintained by each agent `agent : V`. -/
noncomputable def cleLocalAgentStateSeq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (init : V → CLEState V nθ nx ny)
    (trig : ℕ → V → Prop) [∀ k, DecidablePred (trig k)]
    (r : ℕ → V → Fin ny → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (x : ℕ → V → Fin nx → ℝ) (ζ : ℕ → V → Fin ny → ℝ)
    (agent : V) : ℕ → CLEState V nθ nx ny
  | 0 => init agent
  | k + 1 =>
    cleLocalAgentStep G plant ctrl schedPred coord agent
      (cleLocalAgentStateSeq G plant ctrl schedPred coord init trig r θ x ζ agent k)
      (trig k) (r k) (θ k) (x k) (ζ k)

private lemma cleLocalAgentStep_completeGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {nθ nx nw nu ny s : ℕ} (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (a b : V) (sCur : CLEState V nθ nx ny) (trig : V → Prop) [DecidablePred trig]
    (r : V → Fin ny → ℝ) (θ : V → Fin nθ → ℝ)
    (x : V → Fin nx → ℝ) (ζ : V → Fin ny → ℝ) :
    cleLocalAgentStep (⊤ : SimpleGraph V) plant ctrl schedPred coord a sCur trig r θ x ζ =
      cleLocalAgentStep (⊤ : SimpleGraph V) plant ctrl schedPred coord b sCur trig r θ x ζ := by
  have htop : ∀ i c : V, i = c ∨ (⊤ : SimpleGraph V).Adj i c := fun i c ↦ eq_or_ne i c
  have hrecv : ∀ i : V,
      ((i = a ∨ (⊤ : SimpleGraph V).Adj i a) ∧ trig i) ↔
        ((i = b ∨ (⊤ : SimpleGraph V).Adj i b) ∧ trig i) := by
    intro i
    exact ⟨fun h ↦ ⟨htop i b, h.2⟩, fun h ↦ ⟨htop i a, h.2⟩⟩
  dsimp only [cleLocalAgentStep]
  simp_rw [hrecv]

/-- On the complete graph $G = \top$, all agents maintain identical full-network CLE state
estimates at every step $k$ whenever they start from identical initial state estimates. -/
theorem cle_allAgentsAgree {V : Type*} [Fintype V] [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ)
    (init : V → CLEState V nθ nx ny) (hinit : ∀ a b : V, init a = init b)
    (trig : ℕ → V → Prop) [∀ k, DecidablePred (trig k)]
    (r : ℕ → V → Fin ny → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (x : ℕ → V → Fin nx → ℝ) (ζ : ℕ → V → Fin ny → ℝ)
    (a b : V) (k : ℕ) :
    cleLocalAgentStateSeq (⊤ : SimpleGraph V) plant ctrl schedPred coord init trig r θ x ζ a k =
      cleLocalAgentStateSeq (⊤ : SimpleGraph V) plant ctrl schedPred coord init trig
        r θ x ζ b k := by
  induction k with
  | zero => exact hinit a b
  | succ k ih =>
    rw [cleLocalAgentStateSeq, cleLocalAgentStateSeq, ih]
    exact cleLocalAgentStep_completeGraph_eq plant ctrl schedPred coord a b _ (trig k)
      (r k) (θ k) (x k) (ζ k)

end ClosedLoopEstimator

/-! ### 5. Estimator Interchangeability -/

section EstimatorInterchangeability

/-- Coupled discrete-time state recursion pairing plant dynamics with an arbitrary estimator state
type `Est`. -/
def coupledPlantEstSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ} (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ)
    {Est : Type*} (e0 : Est)
    (getYhat : ℕ → (V → Fin nx → ℝ) → (V → Fin ny → ℝ) → Est → (V → Fin ny → ℝ))
    (stepEst : ℕ → (V → Fin nx → ℝ) → (V → Fin ny → ℝ) → Est → (V → Fin ny → ℝ) → Est) :
    ℕ → (V → Fin nx → ℝ) × (V → Fin ny → ℝ) × (V → Fin ny → ℝ) × Est
  | 0 => (x0, zeta0, ztilde0, e0)
  | k + 1 =>
    let cur := coupledPlantEstSeq G plant ctrl αz βz alpha x0 zeta0 ztilde0 r w e0
      getYhat stepEst k
    let yk := fun v ↦ plant.evalCy (alpha k v) *ᵥ cur.1 v
    let yhatk := getYhat k cur.1 cur.2.1 cur.2.2.2
    let xNext := fun v ↦
      plant.evalA (alpha k v) *ᵥ cur.1 v + plant.evalBw (alpha k v) *ᵥ w k v +
        plant.evalBu (alpha k v) *ᵥ agentControlInput ctrl (alpha k v) (cur.1 v) (cur.2.1 v)
    let zetaNext := fun v ↦ cur.2.1 v + estFormationError G (r k) yhatk v
    let ztildeNext := filterStateNext αz βz cur.2.2.1 (r k) yk
    let eNext := stepEst k cur.1 cur.2.1 cur.2.2.2 yhatk
    (xNext, zetaNext, ztildeNext, eNext)

/-- Construct a `ClosedLoopTrajectory` from a coupled plant-estimator recursion. -/
def coupledTrajectory {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ} (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ)
    {Est : Type*} (e0 : Est)
    (getYhat : ℕ → (V → Fin nx → ℝ) → (V → Fin ny → ℝ) → Est → (V → Fin ny → ℝ))
    (stepEst : ℕ → (V → Fin nx → ℝ) → (V → Fin ny → ℝ) → Est → (V → Fin ny → ℝ) → Est) :
    ClosedLoopTrajectory V G plant ctrl αz βz where
  alpha := alpha
  alpha_simplex := alpha_simplex
  x := fun k ↦
    (coupledPlantEstSeq G plant ctrl αz βz alpha x0 zeta0 ztilde0 r w e0 getYhat stepEst k).1
  zeta := fun k ↦
    (coupledPlantEstSeq G plant ctrl αz βz alpha x0 zeta0 ztilde0 r w e0 getYhat stepEst k).2.1
  ztilde := fun k ↦
    (coupledPlantEstSeq G plant ctrl αz βz alpha x0 zeta0 ztilde0 r w e0 getYhat stepEst k).2.2.1
  yhat := fun k ↦
    let cur := coupledPlantEstSeq G plant ctrl αz βz alpha x0 zeta0 ztilde0 r w e0
      getYhat stepEst k
    getYhat k cur.1 cur.2.1 cur.2.2.2
  r := r
  w := w
  x_step := fun _ _ ↦ by rfl
  zeta_step := fun _ _ ↦ by rfl
  ztilde_step := fun _ _ ↦ by rfl

/-- Construct a `ClosedLoopTrajectory` from any output-estimator trajectory `yhat`. -/
def buildClosedLoopTrajectory {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ} (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ)
    (yhat : ℕ → V → Fin ny → ℝ) :
    ClosedLoopTrajectory V G plant ctrl αz βz :=
  coupledTrajectory G plant ctrl αz βz alpha alpha_simplex x0 zeta0 ztilde0 r w ()
    (fun k _ _ _ ↦ yhat k) (fun _ _ _ _ _ ↦ ())

/-- Estimator interchangeability: any output-estimator trajectory `yhat` satisfying
`SatisfiesEventTrigger` at every step yields a `ClosedLoopTrajectory` obeying the stacked
closed-loop block-matrix dynamics and the quadratic event-trigger inequality
$\|e_k\|_2^2 \le \sigma \|\hat{\eta}_k\|_2^2$ at every step $k$. -/
theorem estimator_interchangeability {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz σ : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ)
    (yhat : ℕ → V → Fin ny → ℝ)
    (het : ∀ k, SatisfiesEventTrigger G σ (r k)
      ((buildClosedLoopTrajectory G plant ctrl αz βz alpha alpha_simplex
        x0 zeta0 ztilde0 r w yhat).y k) (yhat k))
    (k : ℕ) :
    let traj := buildClosedLoopTrajectory G plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 r w yhat
    let ψ := packState (traj.x k) (traj.zeta k) (traj.ztilde k)
    let e := Function.uncurry (traj.err k)
    let f := packExog (traj.r k) (traj.w k)
    (packState (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) =
        stackedACL G plant ctrl (traj.alpha k) αz βz *ᵥ ψ +
          stackedBe G nx ny *ᵥ e +
          stackedBf G plant (traj.alpha k) βz *ᵥ f ∧
      Function.uncurry (traj.etaHat k) =
        stackedCeta G plant (traj.alpha k) *ᵥ ψ +
          stackedDetae G ny *ᵥ e +
          stackedDetaf G ny nw *ᵥ f ∧
      Function.uncurry (traj.z k) =
        stackedCz G nx ny *ᵥ ψ) ∧
      agentVecNormSq (traj.err k) ≤ σ * agentVecNormSq (traj.etaHat k) := by
  intro traj
  have het' : SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k) := het k
  exact ⟨closedLoopStep_eq_bigMatrix traj k, agentVecNormSq_estError_le G het'⟩

/-- Per-step local and stacked event-trigger satisfaction along a `ClosedLoopTrajectory`. -/
def ClosedLoopTrajectory.EventTriggerStep {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (σ : ℝ) (k : ℕ) : Prop :=
  SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k) ∧
    agentVecNormSq (traj.err k) ≤ σ * agentVecNormSq (traj.etaHat k)

/-- Definitional unfolding of `ClosedLoopTrajectory.EventTriggerStep`. -/
theorem ClosedLoopTrajectory.eventTriggerStep_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (σ : ℝ) (k : ℕ) :
    traj.EventTriggerStep σ k ↔
      SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k) ∧
        agentVecNormSq (traj.err k) ≤ σ * agentVecNormSq (traj.etaHat k) :=
  by rfl

private lemma coupledTrajectory_satisfiesEventTrigger {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz σ : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ)
    (het : SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k)) :
    traj.EventTriggerStep σ k :=
  ⟨het, agentVecNormSq_estError_le G het⟩

/-- Closed-loop trajectory driven by the zero-order hold (ZOH) estimator. -/
noncomputable def ClosedLoopTrajectory.ofZOH {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) :
    ClosedLoopTrajectory V G plant ctrl αz βz :=
  coupledTrajectory G plant ctrl αz βz alpha alpha_simplex x0 zeta0 ztilde0 r w s₀
    (fun k xk _ sk ↦
      cascadingTriggerYhat G σ (r k) (fun v ↦ plant.evalCy (alpha k v) *ᵥ xk v) sk.yhatPred)
    (fun _ _ _ _ yhatk ↦ ⟨yhatk⟩)

/-- Field projection identities `(alpha, x 0, zeta 0, r, w)` for `ClosedLoopTrajectory.ofZOH`. -/
theorem ClosedLoopTrajectory.ofZOH_alpha {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ)
    (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)) (x0 : V → Fin nx → ℝ)
    (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ)
    (w : ℕ → V → Fin nw → ℝ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).alpha = alpha := rfl

/-- Initial plant state `x 0` of `ClosedLoopTrajectory.ofZOH`. -/
theorem ClosedLoopTrajectory.ofZOH_x_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ)
    (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)) (x0 : V → Fin nx → ℝ)
    (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ)
    (w : ℕ → V → Fin nw → ℝ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).x 0 = x0 := rfl

/-- Initial integrator state `zeta 0` of `ClosedLoopTrajectory.ofZOH`. -/
theorem ClosedLoopTrajectory.ofZOH_zeta_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ)
    (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)) (x0 : V → Fin nx → ℝ)
    (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ)
    (w : ℕ → V → Fin nw → ℝ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).zeta 0 = zeta0 := rfl

/-- Reference trajectory `r` of `ClosedLoopTrajectory.ofZOH`. -/
theorem ClosedLoopTrajectory.ofZOH_r {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ)
    (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)) (x0 : V → Fin nx → ℝ)
    (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ)
    (w : ℕ → V → Fin nw → ℝ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).r = r := rfl

/-- Disturbance trajectory `w` of `ClosedLoopTrajectory.ofZOH`. -/
theorem ClosedLoopTrajectory.ofZOH_w {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) (alpha : ℕ → V → Fin s → ℝ)
    (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)) (x0 : V → Fin nx → ℝ)
    (zeta0 ztilde0 : V → Fin ny → ℝ) (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ)
    (w : ℕ → V → Fin nw → ℝ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).w = w := rfl

/-- Closed-loop trajectory driven by ZOH satisfies `EventTriggerStep` at every step $k$ for any
$\sigma \ge 0$. -/
theorem ClosedLoopTrajectory.ofZOH_satisfiesEventTrigger {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (alpha : ℕ → V → Fin s → ℝ) (alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : ZOHState V ny) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) (k : ℕ) :
    (ClosedLoopTrajectory.ofZOH G σ plant ctrl αz βz alpha alpha_simplex
      x0 zeta0 ztilde0 s₀ r w).EventTriggerStep σ k :=
  coupledTrajectory_satisfiesEventTrigger G _ k
    (cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k) _ _)

/-- Closed-loop trajectory driven by the open-loop estimator (OLE). -/
noncomputable def ClosedLoopTrajectory.ofOLE {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (coord : (Fin nθ → ℝ) → Fin s → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (hcoord : ∀ k v, IsSimplexCoord (coord (θ k v)))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : OLEState V nx nθ) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) :
    ClosedLoopTrajectory V G plant ctrl αz βz :=
  coupledTrajectory G plant ctrl αz βz (fun k v ↦ coord (θ k v)) hcoord x0 zeta0 ztilde0 r w s₀
    (fun k xk _ sk ↦
      let yk := fun v ↦ plant.evalCy (coord (θ k v)) *ᵥ xk v
      cascadingTriggerYhat G σ (r k) yk (olePredOutput (plant.evalCyOfCoord coord) sk))
    (fun k xk _ sk _ ↦ by
      classical
      let yk := fun v ↦ plant.evalCy (coord (θ k v)) *ᵥ xk v
      let yhatPred := olePredOutput (plant.evalCyOfCoord coord) sk
      let xPost := fun v ↦ if cascadingTriggered G σ (r k) yk yhatPred v then xk v else sk.xhat v
      let θPost := fun v ↦
        if cascadingTriggered G σ (r k) yk yhatPred v then θ k v else sk.thetahat v
      exact
        { xhat := fun v ↦
            (oleAgentPredict (plant.evalAOfCoord coord) schedPred (xPost v) (θPost v)).1
          thetahat := fun v ↦
            (oleAgentPredict (plant.evalAOfCoord coord) schedPred (xPost v) (θPost v)).2 })

/-- Closed-loop trajectory driven by OLE satisfies `EventTriggerStep` at every step $k$ for any
$\sigma \ge 0$. -/
theorem ClosedLoopTrajectory.ofOLE_satisfiesEventTrigger {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (schedPred : (Fin nθ → ℝ) → (Fin nx → ℝ) → (Fin nθ → ℝ))
    (coord : (Fin nθ → ℝ) → Fin s → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (hcoord : ∀ k v, IsSimplexCoord (coord (θ k v)))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : OLEState V nx nθ) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) (k : ℕ) :
    (ClosedLoopTrajectory.ofOLE G σ plant ctrl αz βz schedPred coord θ hcoord
      x0 zeta0 ztilde0 s₀ r w).EventTriggerStep σ k :=
  coupledTrajectory_satisfiesEventTrigger G _ k
    (cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k) _ _)

/-- Closed-loop trajectory driven by the closed-loop estimator (CLE). -/
noncomputable def ClosedLoopTrajectory.ofCLE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} (σ : ℝ)
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (hcoord : ∀ k v, IsSimplexCoord (coord (θ k v)))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : CLEState V nθ nx ny) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) :
    ClosedLoopTrajectory V G plant ctrl αz βz :=
  coupledTrajectory G plant ctrl αz βz (fun k v ↦ coord (θ k v)) hcoord x0 zeta0 ztilde0 r w s₀
    (fun k xk _ sk ↦
      let yk := fun v ↦ plant.evalCy (coord (θ k v)) *ᵥ xk v
      let yhatPred := fun v ↦ plant.evalCy (coord (sk.thetahat v)) *ᵥ sk.xhat v
      cascadingTriggerYhat G σ (r k) yk yhatPred)
    (fun k xk zetak sk _ ↦ by
      classical
      let yk := fun v ↦ plant.evalCy (coord (θ k v)) *ᵥ xk v
      let yhatPred := fun v ↦ plant.evalCy (coord (sk.thetahat v)) *ᵥ sk.xhat v
      let sPost := clePostState sk (cascadingTriggered G σ (r k) yk yhatPred) (θ k) xk zetak
      let pred := clePredictorStep G plant ctrl (fun v ↦ coord (sPost.thetahat v))
        sPost.xhat sPost.zetahat (r k)
      exact
        { thetahat := schedPred sPost.thetahat sPost.xhat sPost.zetahat (r k)
          xhat := pred.1
          zetahat := pred.2.1 })

/-- Closed-loop trajectory driven by CLE satisfies `EventTriggerStep` at every step $k$ for any
$\sigma \ge 0$. -/
theorem ClosedLoopTrajectory.ofCLE_satisfiesEventTrigger {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ)
    (schedPred : CLESchedPred V nθ nx ny)
    (coord : (Fin nθ → ℝ) → Fin s → ℝ) (θ : ℕ → V → Fin nθ → ℝ)
    (hcoord : ∀ k v, IsSimplexCoord (coord (θ k v)))
    (x0 : V → Fin nx → ℝ) (zeta0 ztilde0 : V → Fin ny → ℝ)
    (s₀ : CLEState V nθ nx ny) (r : ℕ → V → Fin ny → ℝ) (w : ℕ → V → Fin nw → ℝ) (k : ℕ) :
    (ClosedLoopTrajectory.ofCLE G σ plant ctrl αz βz schedPred coord θ hcoord
      x0 zeta0 ztilde0 s₀ r w).EventTriggerStep σ k :=
  coupledTrajectory_satisfiesEventTrigger G _ k
    (cascadingTriggerYhat_satisfiesEventTrigger G hσ (r k) _ _)

end EstimatorInterchangeability

end Papers.arxiv_2209_01888
