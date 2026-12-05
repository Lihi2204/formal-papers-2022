module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02301.GreedyEmbedProb
public import Papers.arxiv_2210_02301.GreedyEmbedProcess

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_02301.Defs
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Adaptive Supermartingale Bounds for `GREEDY_EMBED`

This module formalizes the exponential supermartingale and tail bounds for the stopped degree and
active-hit counters of `GREEDY_EMBED` under `greedyEmbedMeasure` from Section 2.2 of
`arXiv:2210.02301`:

1. **Good-step predicate and stopped counters (`goodStep`, `stoppedActiveHits`,
   `stoppedRevMinus`, `stoppedRevPlus`, `stoppedFoundPlus`)**: count increments of `activeHits`,
   `revMinus`, `revPlus`, and `foundPlus` only while every vertex satisfies
   `revPlus u < L ∧ revMinus u < L`.
2. **Right-peeling exponential MGF and Markov bounds**:
   - `stoppedActiveHits_mgf_le`, `measureReal_stoppedActiveHits_ge_le`:
     `E[exp (θ * stoppedActiveHits)] ≤ (1 + p * (exp θ - 1) / mMin) ^ k`.
   - `stoppedRevMinus_mgf_le`, `measureReal_stoppedRevMinus_ge_le`:
     `E[exp (θ * stoppedRevMinus)] ≤ (1 + (exp θ - 1) / mMin) ^ k`.
   - `stoppedRevPlus_foundPlus_mgf_le`, `measureReal_stoppedRevPlus_ge_and_foundPlus_le`:
     `E[exp ((p / 2) * stoppedRevPlus - stoppedFoundPlus)] ≤ 1`.
3. **Deterministic good-step persistence and finite-`n` union bound
   (`forall_goodStep_of_good_bounds`, `measureReal_not_forall_goodStep_le`)**: combines the
   stopped supermartingale tails with the `rootPicks` and `paddedFoundCount` Chernoff bounds to
   bound the failure probability of `∀ k ≤ N, goodStep L (greedyEmbedRunPrefix ... k)`.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 2.2 (lines 417–461):
  `goodStep`, `stoppedActiveHits`, `stoppedRevMinus`, `stoppedRevPlus`, `stoppedFoundPlus`,
  `measureReal_stoppedActiveHits_ge_le`, `measureReal_stoppedRevMinus_ge_le`,
  `measureReal_stoppedRevPlus_ge_and_foundPlus_le`, `forall_goodStep_of_good_bounds`,
  `measureReal_not_forall_goodStep_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Finset ProbabilityTheory unitInterval Papers.arxiv_2210_02301

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Good-Step Predicate, Stopped Counters, and Deterministic Invariants -/

section StoppedCounters

/-- Good-step predicate at threshold `L`: every vertex `u` has strictly fewer than `L` active
reveals and strictly fewer than `L` inactive reveals. -/
def goodStep {n t : ℕ} (L : ℕ) (cfg : GreedyEmbedConfig n t) : Prop :=
  ∀ u : Fin n, cfg.revPlus u < L ∧ cfg.revMinus u < L

/-- Definitional unfolding of `goodStep`. -/
theorem goodStep_def {n t : ℕ} (L : ℕ) (cfg : GreedyEmbedConfig n t) :
    goodStep L cfg ↔ ∀ u : Fin n, cfg.revPlus u < L ∧ cfg.revMinus u < L :=
  Iff.rfl

private noncomputable def activeStepPair {n t M : ℕ} (L : ℕ)
    (parent : Fin M → Fin (t - 1) → Fin t) (perm : Equiv.Perm (Fin n))
    (cfg : GreedyEmbedConfig n t) : Option (Fin n × Fin n) :=
  if hrun : goodStep L cfg ∧ cfg.failed = false ∧ cfg.treeIdx < M ∧
      1 ≤ cfg.curFilled ∧ cfg.curFilled < t then
    let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
    (firstInPerm perm (availCandidates w cfg.revealed cfg.curFilled cfg.curMap)).map (w, ·)
  else none

private lemma activeStepPair_props {n t M : ℕ} {L : ℕ} {parent : Fin M → Fin (t - 1) → Fin t}
    {perm : Equiv.Perm (Fin n)} {cfg : GreedyEmbedConfig n t} {w u : Fin n}
    (h : activeStepPair L parent perm cfg = some (w, u)) :
    goodStep L cfg ∧ cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧
      cfg.curFilled < t ∧ w ≠ u ∧ ¬ cfg.revealed.Adj w u ∧
      u ∈ availCandidates w cfg.revealed cfg.curFilled cfg.curMap := by
  rw [activeStepPair] at h
  split_ifs at h with hrun
  rcases Option.map_eq_some_iff.mp h with ⟨u', hu', hpair⟩
  injection hpair with hw hu
  subst hw; subst hu
  have hm := mem_of_firstInPerm_eq_some hu'
  have hv := mem_availCandidates.mp hm
  exact ⟨hrun.1, hrun.2.1, hrun.2.2.1, hrun.2.2.2.1, hrun.2.2.2.2, hv.1.symm, hv.2.1, hm⟩

private lemma activeStepPair_mem_revealed_succ {n t M N : ℕ} {L : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) {cfg : GreedyEmbedConfig n t} {w u : Fin n}
    (h : activeStepPair L parent perm cfg = some (w, u)) :
    s(w, u) ∈ (greedyEmbedStep G parent roots perm cfg).revealed.edgeSet := by
  rw [activeStepPair] at h; split_ifs at h with hrun
  rcases Option.map_eq_some_iff.mp h with ⟨u', hu', hpair⟩
  injection hpair with hw hu; subst hw; subst hu
  have hv := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hu')
  by_cases hG : G.Adj
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)) u'
  · rw [greedyEmbedStep_of_adj G parent roots perm hrun.2 hu' hG, greedyEmbedOnFound_revealed]
    exact (adj_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm).mpr (Or.inr rfl)
  · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun.2 hu' hG]
    exact (adj_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm).mpr (Or.inr rfl)

private noncomputable def stoppedCount {n t M N : ℕ} (L : ℕ)
    (inc : Fin n → Fin n → Bool → Bool) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    stoppedCount L inc G parent roots perms k +
      if hk : k < N then
        match activeStepPair L parent (perms ⟨k, hk⟩)
            (greedyEmbedRunPrefix G parent roots perms k) with
        | some (w, u) => if inc w u (decide (G.Adj w u)) then 1 else 0
        | none => 0
      else 0

private lemma stoppedCount_zero {n t M N : ℕ} (L : ℕ) (inc : Fin n → Fin n → Bool → Bool)
    (G : SimpleGraph (Fin n)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) :
    stoppedCount L inc G parent roots perms 0 = 0 := rfl

private lemma stoppedCount_succ {n t M N : ℕ} (L : ℕ) (inc : Fin n → Fin n → Bool → Bool)
    (G : SimpleGraph (Fin n)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k < N) :
    stoppedCount L inc G parent roots perms (k + 1) =
      stoppedCount L inc G parent roots perms k +
        match activeStepPair L parent (perms ⟨k, hk⟩)
            (greedyEmbedRunPrefix G parent roots perms k) with
        | some (w, u) => if inc w u (decide (G.Adj w u)) then 1 else 0
        | none => 0 := by
  rw [stoppedCount]; simp only [hk, ↓reduceDIte]

/-- Stopped active-hit counter for vertex `v` up to step `k`, incrementing only on steps where
`goodStep L` holds beforehand. -/
noncomputable def stoppedActiveHits {n t M N : ℕ} (L : ℕ) (v : Fin n) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  stoppedCount L (fun _ u adj ↦ decide (u = v) && adj) G parent roots perms k

/-- Stopped inactive-reveal counter for vertex `v` up to step `k`, incrementing only on steps
where `goodStep L` holds beforehand. -/
noncomputable def stoppedRevMinus {n t M N : ℕ} (L : ℕ) (v : Fin n) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  stoppedCount L (fun _ u _ ↦ decide (u = v)) G parent roots perms k

/-- Stopped active-reveal counter for vertex `v` up to step `k`, incrementing only on steps where
`goodStep L` holds beforehand. -/
noncomputable def stoppedRevPlus {n t M N : ℕ} (L : ℕ) (v : Fin n) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  stoppedCount L (fun w _ _ ↦ decide (w = v)) G parent roots perms k

/-- Stopped active-found-edge counter for vertex `v` up to step `k`, incrementing only on steps
where `goodStep L` holds beforehand. -/
noncomputable def stoppedFoundPlus {n t M N : ℕ} (L : ℕ) (v : Fin n) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  stoppedCount L (fun w _ adj ↦ decide (w = v) && adj) G parent roots perms k

private lemma greedyEmbedStep_revealed_le {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) :
    cfg.revealed ≤ (greedyEmbedStep G parent roots perm cfg).revealed := by
  by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  · cases hpick : firstInPerm perm _ with
    | none => rw [greedyEmbedStep_of_none G parent roots perm hrun hpick]
    | some v =>
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      by_cases hG : G.Adj w v
      · rw [greedyEmbedStep_of_adj G parent roots perm hrun hpick hG, greedyEmbedOnFound_revealed]
        exact le_sup_left
      · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun hpick hG]; exact le_sup_left
  · rw [greedyEmbedStep_of_not_run G parent roots perm hrun]

private lemma greedyEmbedRunPrefix_revealed_mono {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    (greedyEmbedRunPrefix G parent roots perms j).revealed ≤
      (greedyEmbedRunPrefix G parent roots perms k).revealed := by
  induction k with
  | zero => cases Nat.le_zero.mp hjk; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · rw [greedyEmbedRunPrefix_succ G parent roots perms hk]
      exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans
        (greedyEmbedStep_revealed_le G parent roots _ _)

private lemma greedyEmbedStep_counters_mono {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) (u : Fin n) :
    cfg.revPlus u ≤ (greedyEmbedStep G parent roots perm cfg).revPlus u ∧
      cfg.revMinus u ≤ (greedyEmbedStep G parent roots perm cfg).revMinus u ∧
      cfg.rootPicks u ≤ (greedyEmbedStep G parent roots perm cfg).rootPicks u := by
  have hupd : ∀ (f : Fin n → ℕ) (a : Fin n), f u ≤ Function.update f a (f a + 1) u := fun f a ↦ by
    by_cases h : u = a <;> simp [h]
  by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  · cases hpick : firstInPerm perm _ with
    | none =>
      rw [greedyEmbedStep_of_none G parent roots perm hrun hpick]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    | some v =>
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      by_cases hG : G.Adj w v
      · rw [greedyEmbedStep_of_adj G parent roots perm hrun hpick hG]
        refine ⟨?_, ?_, greedyEmbedOnFound_rootPicks_le M roots cfg hrun.2.2.2 w v u⟩
        · rw [greedyEmbedOnFound_revPlus]; exact hupd _ _
        · rw [greedyEmbedOnFound_revMinus]; exact hupd _ _
      · rw [greedyEmbedStep_of_not_adj G parent roots perm hrun hpick hG]
        exact ⟨hupd _ _, hupd _ _, le_rfl⟩
  · rw [greedyEmbedStep_of_not_run G parent roots perm hrun]; exact ⟨le_rfl, le_rfl, le_rfl⟩

private lemma greedyEmbedRunPrefix_counters_mono {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) (u : Fin n) :
    (greedyEmbedRunPrefix G parent roots perms j).revPlus u ≤
        (greedyEmbedRunPrefix G parent roots perms k).revPlus u ∧
      (greedyEmbedRunPrefix G parent roots perms j).revMinus u ≤
        (greedyEmbedRunPrefix G parent roots perms k).revMinus u ∧
      (greedyEmbedRunPrefix G parent roots perms j).rootPicks u ≤
        (greedyEmbedRunPrefix G parent roots perms k).rootPicks u := by
  induction k with
  | zero => cases Nat.le_zero.mp hjk; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact ⟨le_rfl, le_rfl, le_rfl⟩
    · have h1 := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)
      have h2 := greedyEmbedStep_counters_mono G parent roots (perms ⟨k, hk⟩)
        (greedyEmbedRunPrefix G parent roots perms k) u
      rw [greedyEmbedRunPrefix_succ G parent roots perms hk]
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma greedyEmbedRunPrefix_eq_of_agree {n t M N : ℕ} (G₁ G₂ : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms₁ perms₂ : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ N)
    (hp : ∀ j : Fin N, j.val < k → perms₁ j = perms₂ j)
    (hG : ∀ e ∈ (greedyEmbedRunPrefix G₁ parent roots perms₁ k).revealed.edgeSet,
      e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    ∀ m ≤ k, greedyEmbedRunPrefix G₁ parent roots perms₁ m =
      greedyEmbedRunPrefix G₂ parent roots perms₂ m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := lt_of_lt_of_le hm hk
    have hm_cfg := ih (Nat.le_of_succ_le hm)
    rw [greedyEmbedRunPrefix_succ G₁ parent roots perms₁ hm_lt,
      greedyEmbedRunPrefix_succ G₂ parent roots perms₂ hm_lt, hm_cfg, hp ⟨m, hm_lt⟩ hm]
    set cfg := greedyEmbedRunPrefix G₂ parent roots perms₂ m
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · cases hpick : firstInPerm (perms₂ ⟨m, hm_lt⟩) _ with
      | none =>
        rw [greedyEmbedStep_of_none G₁ _ _ _ hrun hpick,
          greedyEmbedStep_of_none G₂ _ _ _ hrun hpick]
      | some v =>
        set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
        have hv := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hpick)
        have hmem_succ : s(w, v) ∈
            (greedyEmbedRunPrefix G₁ parent roots perms₁ (m + 1)).revealed.edgeSet := by
          rw [greedyEmbedRunPrefix_succ G₁ parent roots perms₁ hm_lt, hm_cfg, hp ⟨m, hm_lt⟩ hm]
          by_cases hG1 : G₁.Adj w v
          · rw [greedyEmbedStep_of_adj G₁ _ _ _ hrun hpick hG1, greedyEmbedOnFound_revealed]
            exact (adj_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm).mpr (Or.inr rfl)
          · rw [greedyEmbedStep_of_not_adj G₁ _ _ _ hrun hpick hG1]
            exact (adj_sup_fromEdgeSet_singleton cfg.revealed hv.1.symm).mpr (Or.inr rfl)
        have hadj_iff : G₁.Adj w v ↔ G₂.Adj w v := by
          simpa only [mem_edgeSet] using
            hG s(w, v) (greedyEmbedRunPrefix_revealed_mono G₁ parent roots perms₁ hm hk hmem_succ)
        by_cases hG1 : G₁.Adj w v
        · rw [greedyEmbedStep_of_adj G₁ _ _ _ hrun hpick hG1,
            greedyEmbedStep_of_adj G₂ _ _ _ hrun hpick (hadj_iff.mp hG1)]
        · rw [greedyEmbedStep_of_not_adj G₁ _ _ _ hrun hpick hG1,
            greedyEmbedStep_of_not_adj G₂ _ _ _ hrun hpick fun h ↦ hG1 (hadj_iff.mpr h)]
    · rw [greedyEmbedStep_of_not_run G₁ _ _ _ hrun, greedyEmbedStep_of_not_run G₂ _ _ _ hrun]

private lemma stoppedCount_eq_of_agree {n t M N : ℕ} (L : ℕ)
    (inc : Fin n → Fin n → Bool → Bool) (G₁ G₂ : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms₁ perms₂ : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ N)
    (hp : ∀ j : Fin N, j.val < k → perms₁ j = perms₂ j)
    (hG : ∀ e ∈ (greedyEmbedRunPrefix G₁ parent roots perms₁ k).revealed.edgeSet,
      e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    stoppedCount L inc G₁ parent roots perms₁ k =
      stoppedCount L inc G₂ parent roots perms₂ k := by
  have hcfg := greedyEmbedRunPrefix_eq_of_agree G₁ G₂ parent roots perms₁ perms₂ hk hp hG
  suffices ∀ m ≤ k, stoppedCount L inc G₁ parent roots perms₁ m =
      stoppedCount L inc G₂ parent roots perms₂ m from this k le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < N := lt_of_lt_of_le hm hk
    have hcm := hcfg m (Nat.le_of_succ_le hm)
    have hpm := hp ⟨m, hm_lt⟩ hm
    rw [stoppedCount_succ L inc G₁ parent roots perms₁ hm_lt,
      stoppedCount_succ L inc G₂ parent roots perms₂ hm_lt, ih (Nat.le_of_succ_le hm), hcm, hpm]
    cases hpair : activeStepPair L parent (perms₂ ⟨m, hm_lt⟩)
        (greedyEmbedRunPrefix G₂ parent roots perms₂ m) with
    | none => rfl
    | some wu =>
      rcases wu with ⟨w, u⟩
      have hpair₁ : activeStepPair L parent (perms₁ ⟨m, hm_lt⟩)
          (greedyEmbedRunPrefix G₁ parent roots perms₁ m) = some (w, u) := by
        rw [hcm, hpm, hpair]
      have hmem := activeStepPair_mem_revealed_succ G₁ parent roots (perms₁ ⟨m, hm_lt⟩) hpair₁
      rw [← greedyEmbedRunPrefix_succ G₁ parent roots perms₁ hm_lt] at hmem
      have hadj_iff : G₁.Adj w u ↔ G₂.Adj w u := by
        simpa only [mem_edgeSet] using
          hG s(w, u) (greedyEmbedRunPrefix_revealed_mono G₁ parent roots perms₁ hm hk hmem)
      simp only [hadj_iff]

private lemma stoppedCount_eq_actual_of_forall_goodStep {n t M N : ℕ} (L : ℕ) (v : Fin n)
    (G : SimpleGraph (Fin n)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ N)
    (hgood : ∀ j < k, goodStep L (greedyEmbedRunPrefix G parent roots perms j)) :
    let cfg := greedyEmbedRunPrefix G parent roots perms k
    stoppedActiveHits L v G parent roots perms k = cfg.activeHits v ∧
      stoppedRevMinus L v G parent roots perms k = cfg.revMinus v ∧
      stoppedRevPlus L v G parent roots perms k = cfg.revPlus v ∧
      stoppedFoundPlus L v G parent roots perms k = cfg.foundPlus v := by
  induction k with
  | zero =>
    simp [stoppedActiveHits, stoppedRevMinus, stoppedRevPlus, stoppedFoundPlus,
      stoppedCount_zero, greedyEmbedRunPrefix_zero, greedyEmbedInit_def]
  | succ k ih =>
    have hk_lt : k < N := hk
    obtain ⟨ih1, ih2, ih3, ih4⟩ :=
      ih (Nat.le_of_succ_le hk) fun j hj ↦ hgood j (Nat.lt_succ_of_lt hj)
    have hgk : goodStep L (greedyEmbedRunPrefix G parent roots perms k) :=
      hgood k (Nat.lt_succ_self k)
    dsimp only
    rw [stoppedActiveHits, stoppedRevMinus, stoppedRevPlus, stoppedFoundPlus,
      stoppedCount_succ _ _ _ _ _ _ hk_lt, stoppedCount_succ _ _ _ _ _ _ hk_lt,
      stoppedCount_succ _ _ _ _ _ _ hk_lt, stoppedCount_succ _ _ _ _ _ _ hk_lt,
      greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
    change stoppedActiveHits L v G parent roots perms k + _ = _ ∧
      stoppedRevMinus L v G parent roots perms k + _ = _ ∧
      stoppedRevPlus L v G parent roots perms k + _ = _ ∧
      stoppedFoundPlus L v G parent roots perms k + _ = _
    rw [ih1, ih2, ih3, ih4]
    set cfg := greedyEmbedRunPrefix G parent roots perms k
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · have hrun' : goodStep L cfg ∧ cfg.failed = false ∧ cfg.treeIdx < M ∧
          1 ≤ cfg.curFilled ∧ cfg.curFilled < t := ⟨hgk, hrun⟩
      set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      cases hpick : firstInPerm (perms ⟨k, hk_lt⟩)
          (availCandidates w cfg.revealed cfg.curFilled cfg.curMap) with
      | none =>
        have hpair : activeStepPair L parent (perms ⟨k, hk_lt⟩) cfg = none := by
          rw [activeStepPair]; simp only [hrun', and_self, ↓reduceDIte]
          change (firstInPerm (perms ⟨k, hk_lt⟩)
            (availCandidates w cfg.revealed cfg.curFilled cfg.curMap)).map (w, ·) = none
          rw [hpick]; rfl
        rw [hpair, greedyEmbedStep_of_none G parent roots _ hrun hpick]; simp
      | some u =>
        have hpair : activeStepPair L parent (perms ⟨k, hk_lt⟩) cfg = some (w, u) := by
          rw [activeStepPair]; simp only [hrun', and_self, ↓reduceDIte]; dsimp only [w]
          rw [hpick]; rfl
        rw [hpair]
        by_cases hG : G.Adj w u
        · rw [greedyEmbedStep_of_adj G parent roots _ hrun hpick hG,
            greedyEmbedOnFound_activeHits, greedyEmbedOnFound_revMinus,
            greedyEmbedOnFound_revPlus, greedyEmbedOnFound_foundPlus]
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases huv : u = v
            · subst huv; simp [hG]
            · simp [huv, Ne.symm]
          · by_cases huv : u = v <;> simp [huv, Ne.symm]
          · change cfg.revPlus v + _ = Function.update cfg.revPlus w (cfg.revPlus w + 1) v
            by_cases hwv : w = v <;> simp [hwv, Ne.symm]
          · change cfg.foundPlus v + _ = Function.update cfg.foundPlus w (cfg.foundPlus w + 1) v
            by_cases hwv : w = v
            · rw [← hwv]; simp [hG]
            · simp [hwv, Ne.symm]
        · rw [greedyEmbedStep_of_not_adj G parent roots _ hrun hpick hG]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [hG]
          · by_cases huv : u = v <;> simp [huv, Ne.symm]
          · change cfg.revPlus v + _ = Function.update cfg.revPlus w (cfg.revPlus w + 1) v
            by_cases hwv : w = v <;> simp [hwv, Ne.symm]
          · simp [hG]
    · have hpair : activeStepPair L parent (perms ⟨k, hk_lt⟩) cfg = none := by
        rw [activeStepPair]
        have hnr : ¬ (goodStep L cfg ∧ cfg.failed = false ∧ cfg.treeIdx < M ∧
            1 ≤ cfg.curFilled ∧ cfg.curFilled < t) := fun h ↦ hrun h.2
        simp only [hnr, ↓reduceDIte]
      rw [hpair, greedyEmbedStep_of_not_run G parent roots _ hrun]
      exact ⟨rfl, rfl, rfl, rfl⟩

private lemma stoppedCount_eq_of_not_goodStep {n t M N : ℕ} (L : ℕ)
    (inc : Fin n → Fin n → Bool → Bool) (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ N)
    (hbad : ¬ goodStep L (greedyEmbedRunPrefix G parent roots perms k)) :
    stoppedCount L inc G parent roots perms m = stoppedCount L inc G parent roots perms k := by
  induction m with
  | zero => cases Nat.le_zero.mp hkm; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hbad_m : ¬ goodStep L (greedyEmbedRunPrefix G parent roots perms m) := by
        intro hgm; apply hbad; intro u
        have hmono := greedyEmbedRunPrefix_counters_mono G parent roots perms hkm'
          (Nat.le_of_succ_le hm) u
        exact ⟨lt_of_le_of_lt hmono.1 (hgm u).1, lt_of_le_of_lt hmono.2.1 (hgm u).2⟩
      have hpair : activeStepPair L parent (perms ⟨m, hm⟩)
          (greedyEmbedRunPrefix G parent roots perms m) = none := by
        rw [activeStepPair]
        have hnr : ¬ (goodStep L (greedyEmbedRunPrefix G parent roots perms m) ∧
            (greedyEmbedRunPrefix G parent roots perms m).failed = false ∧
            (greedyEmbedRunPrefix G parent roots perms m).treeIdx < M ∧
            1 ≤ (greedyEmbedRunPrefix G parent roots perms m).curFilled ∧
            (greedyEmbedRunPrefix G parent roots perms m).curFilled < t) := fun h ↦ hbad_m h.1
        simp only [hnr, ↓reduceDIte]
      rw [stoppedCount_succ L inc G parent roots perms hm, hpair, add_zero]
      exact ih hkm' (Nat.le_of_succ_le hm)

/-- **Deterministic good-step persistence**: if for every vertex `v` none of the four bad events
occur (`stoppedActiveHits < R_hit`, `stoppedRevMinus < L`, `rootPicks < R_root`, and not
simultaneously `L ≤ stoppedRevPlus` and `stoppedFoundPlus ≤ 3 * (R_root + R_hit)`), then
`goodStep L (greedyEmbedRunPrefix ... k)` holds for every `k ≤ N`. -/
theorem forall_goodStep_of_good_bounds {n t M N L : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ m : Fin M, ∀ u : Fin t, (T m).degree u ≤ 3) {R_root R_hit : ℝ}
    (hHits : ∀ v : Fin n, (stoppedActiveHits L v G parent roots perms N : ℝ) < R_hit)
    (hMinus : ∀ v : Fin n, (stoppedRevMinus L v G parent roots perms N : ℝ) < (L : ℝ))
    (hPlus : ∀ v : Fin n, ¬ ((L : ℝ) ≤ (stoppedRevPlus L v G parent roots perms N : ℝ) ∧
      (stoppedFoundPlus L v G parent roots perms N : ℝ) ≤ 3 * (R_root + R_hit)))
    (hRoots : ∀ v : Fin n, ((greedyEmbedRun G parent roots perms).rootPicks v : ℝ) < R_root) :
    ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix G parent roots perms k) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hbad
    have hgood_lt : ∀ j < k, goodStep L (greedyEmbedRunPrefix G parent roots perms j) :=
      fun j hj ↦ ih j hj (lt_of_lt_of_le hj hk).le
    rw [goodStep_def] at hbad; push Not at hbad
    obtain ⟨v, hv⟩ := hbad
    obtain ⟨hA, hM, hP, hF⟩ :=
      stoppedCount_eq_actual_of_forall_goodStep L v G parent roots perms hk hgood_lt
    have hng : ¬ goodStep L (greedyEmbedRunPrefix G parent roots perms k) := by
      rw [goodStep_def]; push Not; exact ⟨v, hv⟩
    have hA_eq : stoppedActiveHits L v G parent roots perms N =
        (greedyEmbedRunPrefix G parent roots perms k).activeHits v := by
      rw [stoppedActiveHits, stoppedCount_eq_of_not_goodStep L _ G parent roots perms hk le_rfl hng,
        ← stoppedActiveHits, hA]
    have hM_eq : stoppedRevMinus L v G parent roots perms N =
        (greedyEmbedRunPrefix G parent roots perms k).revMinus v := by
      rw [stoppedRevMinus, stoppedCount_eq_of_not_goodStep L _ G parent roots perms hk le_rfl hng,
        ← stoppedRevMinus, hM]
    have hP_eq : stoppedRevPlus L v G parent roots perms N =
        (greedyEmbedRunPrefix G parent roots perms k).revPlus v := by
      rw [stoppedRevPlus, stoppedCount_eq_of_not_goodStep L _ G parent roots perms hk le_rfl hng,
        ← stoppedRevPlus, hP]
    have hF_eq : stoppedFoundPlus L v G parent roots perms N =
        (greedyEmbedRunPrefix G parent roots perms k).foundPlus v := by
      rw [stoppedFoundPlus, stoppedCount_eq_of_not_goodStep L _ G parent roots perms hk le_rfl hng,
        ← stoppedFoundPlus, hF]
    have hm_lt : (greedyEmbedRunPrefix G parent roots perms k).revMinus v < L := by
      have := hMinus v; rw [hM_eq] at this; exact_mod_cast this
    have hp_ge : L ≤ (greedyEmbedRunPrefix G parent roots perms k).revPlus v := by
      by_contra hlt; push Not at hlt; exact absurd (hv hlt) (not_le_of_gt hm_lt)
    have hfound_le :=
      greedyEmbedRunPrefix_foundPlus_le_three_mul G T parent roots perms ht hparent hadj hdeg k hk v
    have hroot_mono : (greedyEmbedRunPrefix G parent roots perms k).rootPicks v ≤
        (greedyEmbedRun G parent roots perms).rootPicks v := by
      rw [greedyEmbedRun_def]
      exact (greedyEmbedRunPrefix_counters_mono G parent roots perms hk le_rfl v).2.2
    have hroot_lt : ((greedyEmbedRunPrefix G parent roots perms k).rootPicks v : ℝ) < R_root :=
      lt_of_le_of_lt (Nat.cast_le.mpr hroot_mono) (hRoots v)
    have hhit_lt : ((greedyEmbedRunPrefix G parent roots perms k).activeHits v : ℝ) < R_hit := by
      have := hHits v; rwa [hA_eq] at this
    have hfound_r : ((greedyEmbedRunPrefix G parent roots perms k).foundPlus v : ℝ) ≤
        3 * (R_root + R_hit) := by
      have h3 : ((greedyEmbedRunPrefix G parent roots perms k).foundPlus v : ℝ) ≤
          3 * (((greedyEmbedRunPrefix G parent roots perms k).rootPicks v : ℝ) +
            ((greedyEmbedRunPrefix G parent roots perms k).activeHits v : ℝ)) := by
        exact_mod_cast hfound_le
      linarith
    exact hPlus v ⟨by rw [hP_eq]; exact_mod_cast hp_ge, by rw [hF_eq]; exact hfound_r⟩

end StoppedCounters

/-! ### 2. Toggle Expectation, Pi-Update Disintegration, and Markov Helpers -/

section ProbabilityHelpers

private lemma measureReal_le_integral_div_of_nonneg {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (S : Set Ω) {c : ℝ} (hc : 0 < c)
    (hS : ∀ ω ∈ S, c ≤ f ω) :
    μ.real S ≤ (∫ ω, f ω ∂μ) / c := by
  have hmeas : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [le_div_iff₀ hc, mul_comm]
  calc
    c * μ.real S = ∫ ω, S.indicator (fun _ ↦ c) ω ∂μ := by
      rw [integral_indicator_const c hmeas, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, f ω ∂μ := by
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
      by_cases hω : ω ∈ S
      · simp [Set.indicator_of_mem hω, hS ω hω]
      · simp [Set.indicator_of_notMem hω, hf ω]

private lemma measureReal_ge_le_of_mgf_pow {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → ℝ) {θ r A : ℝ}
    {N : ℕ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hmgf : ∫ ω, Real.exp (θ * X ω) ∂μ ≤ (1 + r) ^ N) :
    μ.real {ω | A ≤ X ω} ≤ Real.exp ((N : ℝ) * r - θ * A) := by
  have hpow : (1 + r) ^ N ≤ Real.exp ((N : ℝ) * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) N
  have hmarkov := measureReal_le_integral_div_of_nonneg (μ := μ)
    (f := fun ω ↦ Real.exp (θ * X ω)) (fun _ ↦ (Real.exp_pos _).le) {ω | A ≤ X ω}
    (Real.exp_pos (θ * A)) (fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ))
  rw [Real.exp_sub]
  exact hmarkov.trans (div_le_div_of_nonneg_right (hmgf.trans hpow) (Real.exp_pos _).le)

private lemma measureReal_eq_integral_ite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (p : α → Prop) [DecidablePred p] :
    μ.real {x | p x} = ∫ x, (if p x then (1 : ℝ) else 0) ∂μ := by
  have hind : Set.indicator {x : α | p x} (1 : α → ℝ) = fun x ↦ if p x then 1 else 0 := by
    ext x; simp [Set.indicator_apply]
  rw [← hind, integral_indicator_one (Set.toFinite _).measurableSet]

private lemma integral_integral_swap_finite {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β → ℝ) :
    (∫ a, (∫ b, f a b ∂ν) ∂μ) = ∫ b, (∫ a, f a b ∂μ) ∂ν := by
  rw [← integral_prod (f := fun x : α × β ↦ f x.1 x.2) Integrable.of_finite,
    integral_prod_symm (f := fun x : α × β ↦ f x.1 x.2) Integrable.of_finite]

private lemma integral_pi_update_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (k : ι) (f : (ι → α) → ℝ) :
    ∫ x, f x ∂(Measure.pi μ) =
      ∫ x, (∫ y, f (Function.update x k y) ∂(μ k)) ∂(Measure.pi μ) := by
  let e : (ι → α) ≃ α × ({i : ι // i ≠ k} → α) := Equiv.piSplitAt k (fun _ : ι ↦ α)
  let ν : Measure ({i : ι // i ≠ k} → α) := Measure.pi (fun j : {i : ι // i ≠ k} ↦ μ j.1)
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ k).prod ν) :=
    TauCeti.measurePreserving_piSplitAt μ k
  have he_emb : MeasurableEmbedding e :=
    ⟨e.injective, fun _ _ ↦ (Set.toFinite _).measurableSet,
      fun _ _ ↦ (Set.toFinite _).measurableSet⟩
  have he_upd : ∀ (a y : α) (rest : {i : ι // i ≠ k} → α),
      Function.update (e.symm (a, rest)) k y = e.symm (y, rest) := by
    intro a y rest; funext j
    by_cases hjk : j = k
    · subst hjk; simp [e]
    · simp [e, hjk]
  have hL : ∫ x, f x ∂(Measure.pi μ) =
      ∫ rest, (∫ y, f (e.symm (y, rest)) ∂(μ k)) ∂ν := by
    have h1 : ∫ x, f x ∂(Measure.pi μ) = ∫ p, f (e.symm p) ∂((μ k).prod ν) := by
      simpa [Function.comp_def] using hmp.integral_comp he_emb (fun p ↦ f (e.symm p))
    rw [h1, integral_prod_symm _ Integrable.of_finite]
  have hR : ∫ x, (∫ y, f (Function.update x k y) ∂(μ k)) ∂(Measure.pi μ) =
      ∫ rest, (∫ y, f (e.symm (y, rest)) ∂(μ k)) ∂ν := by
    let g : (ι → α) → ℝ := fun x ↦ ∫ y, f (Function.update x k y) ∂(μ k)
    have h1 : ∫ x, g x ∂(Measure.pi μ) = ∫ p, g (e.symm p) ∂((μ k).prod ν) := by
      simpa [Function.comp_def] using hmp.integral_comp he_emb (fun p ↦ g (e.symm p))
    rw [h1, integral_prod_symm _ Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
    have hconst : ∀ a : α, g (e.symm (a, rest)) = ∫ y, f (e.symm (y, rest)) ∂(μ k) := fun a ↦ by
      simp only [g, he_upd]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  exact hL.trans hR.symm

private noncomputable def deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (G.edgeSet \ {e})

private noncomputable def insertEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (insert e G.edgeSet)

private noncomputable def toggleEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (symmDiff G.edgeSet {e})

private lemma edgeSet_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    (deleteEdge G e).edgeSet = G.edgeSet \ {e} := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y => simp [deleteEdge, SimpleGraph.mem_edgeSet]

private lemma edgeSet_insertEdge {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) : (insertEdge G e).edgeSet = insert e G.edgeSet := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y =>
    simp only [insertEdge, mem_edgeSet, fromEdgeSet_adj, Set.mem_insert_iff, ne_eq]
    refine ⟨And.left, fun h ↦ ⟨h, fun hxy ↦ ?_⟩⟩
    subst hxy; rcases h with he | hG
    · exact hnd (by rw [← he]; simp)
    · exact hG.ne rfl

private lemma edgeSet_toggleEdge {n : ℕ} (G : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) : (toggleEdge G e).edgeSet = symmDiff G.edgeSet {e} := by
  ext e'; induction e' using Sym2.inductionOn with
  | _ x y =>
    simp only [toggleEdge, mem_edgeSet, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_singleton_iff,
      ne_eq]
    refine ⟨And.left, fun h ↦ ⟨h, fun hxy ↦ ?_⟩⟩
    subst hxy; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.ne rfl
    · exact hnd (by rw [← h1]; simp)

private lemma expect_toggle_eq {n : ℕ} (p : unitInterval)
    (optPair : SimpleGraph (Fin n) → Option (Sym2 (Fin n)))
    (hnd : ∀ G e, optPair G = some e → ¬ e.IsDiag)
    (hinv : ∀ G e, optPair G = some e → optPair (toggleEdge G e) = some e)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂G(Fin n, p) =
      ∫ G, (match optPair G with
        | none => f G
        | some e => (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e))
        ∂G(Fin n, p) := by
  let τ : SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun G ↦
    match optPair G with | none => G | some e => toggleEdge G e
  have hτ_inv : Function.Involutive τ := fun G ↦ by
    cases hop : optPair G with
    | none => simp only [τ, hop]
    | some e =>
      have he_nd := hnd G e hop
      have h1 : τ G = toggleEdge G e := by dsimp only [τ]; rw [hop]
      rw [h1]; dsimp only [τ]; rw [hinv G e hop]
      exact edgeSet_injective (by
        rw [edgeSet_toggleEdge _ he_nd, edgeSet_toggleEdge _ he_nd, symmDiff_symmDiff_cancel_right])
  let g : SimpleGraph (Fin n) → ℝ := fun G ↦
    match optPair G with
    | none => f G
    | some e => (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e)
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    integral_inhomogeneousRandomMeasure, integral_inhomogeneousRandomMeasure]
  let w : SimpleGraph (Fin n) → ℝ := fun G ↦ inhomogeneousWeight (fun _ ↦ p) G
  have hsum_inv : ∑ G : SimpleGraph (Fin n), w (τ G) * f (τ G) =
      ∑ G : SimpleGraph (Fin n), w G * f G := Fintype.sum_equiv hτ_inv.toPerm _ _ fun _ ↦ rfl
  have hpair : ∀ G : SimpleGraph (Fin n),
      w G * f G + w (τ G) * f (τ G) = w G * g G + w (τ G) * g (τ G) := fun G ↦ by
    cases hop : optPair G with
    | none => simp only [τ, g, hop]
    | some e =>
      have he_nd := hnd G e hop
      have hdi1 : deleteEdge (toggleEdge G e) e = deleteEdge G e := edgeSet_injective (by
        rw [edgeSet_deleteEdge, edgeSet_deleteEdge, edgeSet_toggleEdge _ he_nd]
        ext x; simp [symmDiff_def]; tauto)
      have hdi2 : insertEdge (toggleEdge G e) e = insertEdge G e := edgeSet_injective (by
        rw [edgeSet_insertEdge _ he_nd, edgeSet_insertEdge _ he_nd, edgeSet_toggleEdge _ he_nd]
        ext x; simp [symmDiff_def]; tauto)
      have hτG : τ G = toggleEdge G e := by dsimp only [τ]; rw [hop]
      have hgG : g G = (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e) := by
        dsimp only [g]; rw [hop]
      have hgτ : g (toggleEdge G e) =
          (p : ℝ) * f (insertEdge G e) + (1 - (p : ℝ)) * f (deleteEdge G e) := by
        dsimp only [g]; rw [hinv G e hop]; dsimp only; rw [hdi1, hdi2]
      rw [hτG, hgG, hgτ]
      set W : ℝ := ∏ e' ∈ (nonDiagSym2Finset (Fin n)).erase e,
        if e' ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ)
      have he_mem : e ∈ nonDiagSym2Finset (Fin n) := mem_nonDiagSym2Finset_iff.mpr he_nd
      have hwG : w G = (if e ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ)) * W := by
        dsimp only [w]; rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he_mem]
      have hwτ : w (toggleEdge G e) =
          (if e ∈ (toggleEdge G e).edgeSet then (p : ℝ) else 1 - (p : ℝ)) * W := by
        dsimp only [w]; rw [inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he_mem]
        congr 1; refine Finset.prod_congr rfl fun e' he' ↦ ?_
        have hne : e' ≠ e := (Finset.mem_erase.mp he').1
        have heff : e' ∈ (toggleEdge G e).edgeSet ↔ e' ∈ G.edgeSet := by
          rw [edgeSet_toggleEdge _ he_nd]; simp [symmDiff_def, hne]
        simp only [heff]
      have hmem_τ : e ∈ (toggleEdge G e).edgeSet ↔ e ∉ G.edgeSet := by
        rw [edgeSet_toggleEdge _ he_nd]; simp [symmDiff_def]
      by_cases heG : e ∈ G.edgeSet
      · have hG1 : G = insertEdge G e := edgeSet_injective (by
          rw [edgeSet_insertEdge _ he_nd]; ext x; simp [heG])
        have hG0 : toggleEdge G e = deleteEdge G e := edgeSet_injective (by
          rw [edgeSet_toggleEdge _ he_nd, edgeSet_deleteEdge]; ext x; simp [symmDiff_def, heG])
        have hnot : e ∉ (toggleEdge G e).edgeSet := fun h ↦ hmem_τ.mp h heG
        rw [hwG, hwτ, congrArg f hG1, congrArg f hG0]; simp only [heG, hnot, ↓reduceIte]; ring
      · have hG0 : G = deleteEdge G e := edgeSet_injective (by
          rw [edgeSet_deleteEdge]; ext x; simp [heG])
        have hG1 : toggleEdge G e = insertEdge G e := edgeSet_injective (by
          rw [edgeSet_toggleEdge _ he_nd, edgeSet_insertEdge _ he_nd]
          ext x; simp [symmDiff_def, heG])
        have hyes : e ∈ (toggleEdge G e).edgeSet := hmem_τ.mpr heG
        rw [hwG, hwτ, congrArg f hG0, congrArg f hG1]; simp only [heG, hyes, ↓reduceIte]; ring
  have hsum_g : ∑ G : SimpleGraph (Fin n), w (τ G) * g (τ G) =
      ∑ G : SimpleGraph (Fin n), w G * g G := Fintype.sum_equiv hτ_inv.toPerm _ _ fun _ ↦ rfl
  have h2 : 2 * ∑ G : SimpleGraph (Fin n), w G * f G =
      2 * ∑ G : SimpleGraph (Fin n), w G * g G := by
    calc
      2 * ∑ G : SimpleGraph (Fin n), w G * f G
          = ∑ G, w G * f G + ∑ G, w (τ G) * f (τ G) := by rw [hsum_inv, two_mul]
      _ = ∑ G, (w G * f G + w (τ G) * f (τ G)) := (Finset.sum_add_distrib).symm
      _ = ∑ G, (w G * g G + w (τ G) * g (τ G)) := Finset.sum_congr rfl fun G _ ↦ hpair G
      _ = ∑ G, w G * g G + ∑ G, w (τ G) * g (τ G) := Finset.sum_add_distrib
      _ = 2 * ∑ G : SimpleGraph (Fin n), w G * g G := by rw [hsum_g, two_mul]
  linarith

private lemma expect_toggle_activeStepPair {n t M N : ℕ} (L : ℕ) (p : unitInterval)
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k < N)
    (P : Fin n → Fin n → Prop) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂G(Fin n, p) =
      ∫ G, (match activeStepPair L parent (perms ⟨k, hk⟩)
          (greedyEmbedRunPrefix G parent roots perms k) with
        | some (w, u) =>
          if P w u then
            (p : ℝ) * f (insertEdge G s(w, u)) + (1 - (p : ℝ)) * f (deleteEdge G s(w, u))
          else f G
        | none => f G) ∂G(Fin n, p) := by
  let optPair : SimpleGraph (Fin n) → Option (Sym2 (Fin n)) := fun G ↦
    match activeStepPair L parent (perms ⟨k, hk⟩)
        (greedyEmbedRunPrefix G parent roots perms k) with
    | some (w, u) => if P w u then some s(w, u) else none
    | none => none
  have hopt_props : ∀ G e, optPair G = some e →
      ¬ e.IsDiag ∧ e ∉ (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet := by
    intro G e he; dsimp only [optPair] at he
    cases hpair : activeStepPair L parent (perms ⟨k, hk⟩)
        (greedyEmbedRunPrefix G parent roots perms k) with
    | none => rw [hpair] at he; exact nomatch he
    | some wu =>
      rcases wu with ⟨w, u⟩; rw [hpair] at he; dsimp only at he; split_ifs at he with hP
      injection he with he'; subst he'
      have hp := activeStepPair_props hpair
      exact ⟨by simp [hp.2.2.2.2.2.1], by simpa [mem_edgeSet] using hp.2.2.2.2.2.2.1⟩
  have hinv : ∀ G e, optPair G = some e → optPair (toggleEdge G e) = some e := by
    intro G e he
    obtain ⟨hnd, hnrev⟩ := hopt_props G e he
    have hcfg_eq := (greedyEmbedRunPrefix_eq_of_agree G (toggleEdge G e) parent roots perms perms
      hk.le (fun _ _ ↦ rfl) (fun x hx ↦ by
        rw [edgeSet_toggleEdge _ hnd]
        simp [symmDiff_def, show x ≠ e from fun h ↦ hnrev (h ▸ hx)]) k le_rfl).symm
    dsimp only [optPair] at he ⊢; rw [hcfg_eq]; exact he
  rw [expect_toggle_eq p optPair (fun G e he ↦ (hopt_props G e he).1) hinv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  dsimp only [optPair]
  cases activeStepPair L parent (perms ⟨k, hk⟩) (greedyEmbedRunPrefix G parent roots perms k) with
  | none => rfl
  | some wu => rcases wu with ⟨w, u⟩; by_cases hP : P w u <;> simp [hP]

private lemma activeStepPair_insert_delete {n t M N : ℕ} {L : ℕ}
    {G : SimpleGraph (Fin n)} {parent : Fin M → Fin (t - 1) → Fin t}
    {roots : Fin (N + 1) → Fin n} {perms : Fin N → Equiv.Perm (Fin n)}
    {k : ℕ} (hk : k < N) {w u : Fin n}
    (hpair : activeStepPair L parent (perms ⟨k, hk⟩)
      (greedyEmbedRunPrefix G parent roots perms k) = some (w, u)) :
    greedyEmbedRunPrefix (insertEdge G s(w, u)) parent roots perms k =
      greedyEmbedRunPrefix G parent roots perms k ∧
    greedyEmbedRunPrefix (deleteEdge G s(w, u)) parent roots perms k =
      greedyEmbedRunPrefix G parent roots perms k ∧
    (∀ inc, stoppedCount L inc (insertEdge G s(w, u)) parent roots perms k =
      stoppedCount L inc G parent roots perms k) ∧
    (∀ inc, stoppedCount L inc (deleteEdge G s(w, u)) parent roots perms k =
      stoppedCount L inc G parent roots perms k) ∧
    (insertEdge G s(w, u)).Adj w u ∧ ¬ (deleteEdge G s(w, u)).Adj w u := by
  have hp := activeStepPair_props hpair
  have hnd : ¬ s(w, u).IsDiag := by simp [hp.2.2.2.2.2.1]
  have hnrev : s(w, u) ∉ (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet := by
    simpa [mem_edgeSet] using hp.2.2.2.2.2.2.1
  have hgi : ∀ x ∈ (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet,
      x ∈ G.edgeSet ↔ x ∈ (insertEdge G s(w, u)).edgeSet := fun x hx ↦ by
    rw [edgeSet_insertEdge _ hnd]; simp [show x ≠ s(w, u) from fun h ↦ hnrev (h ▸ hx)]
  have hgd : ∀ x ∈ (greedyEmbedRunPrefix G parent roots perms k).revealed.edgeSet,
      x ∈ G.edgeSet ↔ x ∈ (deleteEdge G s(w, u)).edgeSet := fun x hx ↦ by
    rw [edgeSet_deleteEdge]; simp [show x ≠ s(w, u) from fun h ↦ hnrev (h ▸ hx)]
  refine ⟨(greedyEmbedRunPrefix_eq_of_agree G _ parent roots perms perms hk.le (fun _ _ ↦ rfl)
      hgi k le_rfl).symm,
    (greedyEmbedRunPrefix_eq_of_agree G _ parent roots perms perms hk.le (fun _ _ ↦ rfl)
      hgd k le_rfl).symm,
    fun inc ↦ (stoppedCount_eq_of_agree L inc G _ parent roots perms perms hk.le
      (fun _ _ ↦ rfl) hgi).symm,
    fun inc ↦ (stoppedCount_eq_of_agree L inc G _ parent roots perms perms hk.le
      (fun _ _ ↦ rfl) hgd).symm,
    by rw [← mem_edgeSet, edgeSet_insertEdge _ hnd]; exact Set.mem_insert _ _,
    by rw [← mem_edgeSet, edgeSet_deleteEdge]; simp⟩

private lemma firstInPerm_prob_le {n : ℕ} {S : Finset (Fin n)} {mMin : ℕ} (hm : 0 < mMin)
    (hS : mMin ≤ S.card) (v : Fin n) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
      {perm | firstInPerm perm S = some v} ≤ (mMin : ℝ)⁻¹ := by
  by_cases hv : v ∈ S
  · rw [uniformOn_real_firstInPerm_eq hv]
    exact inv_anti₀ (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hS)
  · have hemp : {perm : Equiv.Perm (Fin n) | firstInPerm perm S = some v} = ∅ := by
      ext perm; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hp ↦ hv (mem_of_firstInPerm_eq_some hp)
    rw [hemp, measureReal_empty]
    exact inv_nonneg.mpr (Nat.cast_nonneg mMin)

private lemma avail_card_ge_of_goodStep {n t M N L : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    {k : ℕ} (hk : k ≤ N)
    (hgood : goodStep L (greedyEmbedRunPrefix G parent roots perms k))
    (hcf : (greedyEmbedRunPrefix G parent roots perms k).curFilled < t) (w : Fin n) :
    n - (1 + 2 * L + t) ≤
      (availCandidates w (greedyEmbedRunPrefix G parent roots perms k).revealed
        (greedyEmbedRunPrefix G parent roots perms k).curFilled
        (greedyEmbedRunPrefix G parent roots perms k).curMap).card := by
  have hinv := greedyEmbedRunPrefix_curFilled_and_found G T parent roots perms ht hparent hadj hk
  have hdeg := hinv.2.1 w
  have hw := hgood w
  have hge := availCandidates_card_ge w (greedyEmbedRunPrefix G parent roots perms k).revealed
    (greedyEmbedRunPrefix G parent roots perms k).curFilled
    (greedyEmbedRunPrefix G parent roots perms k).curMap
  omega

private lemma activeStepPair_snd_eq_prob_le {n t M N L : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n))
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) {k : ℕ} (hk : k ≤ N) (v : Fin n) :
    let cfg := greedyEmbedRunPrefix G parent roots perms k
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
      {perm | (activeStepPair L parent perm cfg).map Prod.snd = some v} ≤
      ((n - (1 + 2 * L + t) : ℕ) : ℝ)⁻¹ := by
  dsimp only
  set cfg := greedyEmbedRunPrefix G parent roots perms k
  set mMin : ℕ := n - (1 + 2 * L + t)
  have hmMin : 0 < mMin := by dsimp [mMin]; omega
  by_cases hrun : goodStep L cfg ∧ cfg.failed = false ∧ cfg.treeIdx < M ∧
      1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  · set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
    set avail := availCandidates w cfg.revealed cfg.curFilled cfg.curMap
    have hset : {perm : Equiv.Perm (Fin n) |
        (activeStepPair L parent perm cfg).map Prod.snd = some v} =
        {perm | firstInPerm perm avail = some v} := by
      ext perm; simp only [Set.mem_ofPred_eq, activeStepPair, hrun, and_self, ↓reduceDIte]
      change ((firstInPerm perm avail).map (w, ·)).map Prod.snd = some v ↔ _
      cases firstInPerm perm avail <;> simp
    rw [hset]
    exact firstInPerm_prob_le hmMin
      (avail_card_ge_of_goodStep G T parent roots perms ht hparent hadj hk hrun.1 hrun.2.2.2.2 w) v
  · have hset : {perm : Equiv.Perm (Fin n) |
        (activeStepPair L parent perm cfg).map Prod.snd = some v} = ∅ := by
      ext perm; simp [activeStepPair, hrun]
    rw [hset, measureReal_empty]
    exact inv_nonneg.mpr (Nat.cast_nonneg mMin)

private lemma integral_perm_peel_step {n t M N L : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) {k : ℕ} (hk : k < N) (v : Fin n)
    (inc : Fin n → Fin n → Bool → Bool) (θ c : ℝ) (hc : 0 ≤ c) :
    let μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
    ∫ perms, Real.exp (θ * (stoppedCount L inc G parent roots perms k : ℝ)) *
        (if (activeStepPair L parent (perms ⟨k, hk⟩)
            (greedyEmbedRunPrefix G parent roots perms k)).map Prod.snd = some v then
          1 + c
        else 1) ∂μP ≤
      (1 + c / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) *
        ∫ perms, Real.exp (θ * (stoppedCount L inc G parent roots perms k : ℝ)) ∂μP := by
  dsimp only
  set mMin : ℕ := n - (1 + 2 * L + t)
  rw [integral_pi_update_eq (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
    ⟨k, hk⟩, ← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun perms ↦ ?_
  set cfg := greedyEmbedRunPrefix G parent roots perms k
  have hinner : ∀ perm : Equiv.Perm (Fin n),
      Real.exp (θ * (stoppedCount L inc G parent roots
          (Function.update perms ⟨k, hk⟩ perm) k : ℝ)) *
        (if (activeStepPair L parent ((Function.update perms ⟨k, hk⟩ perm) ⟨k, hk⟩)
            (greedyEmbedRunPrefix G parent roots
              (Function.update perms ⟨k, hk⟩ perm) k)).map Prod.snd = some v then
          1 + c
        else 1) =
      Real.exp (θ * (stoppedCount L inc G parent roots perms k : ℝ)) *
        (1 + c * (if (activeStepPair L parent perm cfg).map Prod.snd = some v then 1 else 0)) := by
    intro perm
    have hp_lt : ∀ j : Fin N, j.val < k → Function.update perms ⟨k, hk⟩ perm j = perms j :=
      fun j hj ↦ Function.update_of_ne (show j ≠ ⟨k, hk⟩ from fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp at this; omega) perm perms
    have hc_eq := greedyEmbedRunPrefix_eq_of_agree G G parent roots _ perms hk.le hp_lt
      (fun _ _ ↦ Iff.rfl) k le_rfl
    have hs_eq := stoppedCount_eq_of_agree L inc G G parent roots _ perms hk.le hp_lt
      (fun _ _ ↦ Iff.rfl)
    rw [hs_eq, hc_eq, Function.update_self]; split_ifs <;> ring
  simp_rw [hinner]
  rw [integral_const_mul, mul_comm (1 + c / (mMin : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul, ← measureReal_eq_integral_ite]
  have hprob := activeStepPair_snd_eq_prob_le (L := L) G T parent roots perms ht hparent hadj
    hcap hk.le v
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left hprob hc]

end ProbabilityHelpers

/-! ### 3. Exponential Supermartingale and Markov Tail Bounds -/

section SupermartingaleBounds

private lemma stoppedActiveHits_mgf_fixed_roots {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ k ≤ N,
      let μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
      ∫ G, (∫ perms, Real.exp (θ * (stoppedActiveHits L v G parent roots perms k : ℝ)) ∂μP)
        ∂G(Fin n, p) ≤
        (1 + (p : ℝ) * (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k
  | 0, _ => by
    simp only [stoppedActiveHits, stoppedCount_zero, Nat.cast_zero, mul_zero, Real.exp_zero,
      integral_const, smul_eq_mul, probReal_univ, one_mul, pow_zero, le_refl]
  | k + 1, hk => by
    have hk_lt : k < N := hk
    set μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
    set mMin : ℕ := n - (1 + 2 * L + t)
    have hcoeff_nonneg : 0 ≤ (p : ℝ) * (Real.exp θ - 1) :=
      mul_nonneg (unitInterval.nonneg p) (sub_nonneg.mpr (Real.one_le_exp hθ))
    have ih := stoppedActiveHits_mgf_fixed_roots p T parent roots ht hparent hadj hcap v hθ k
      (Nat.le_of_succ_le hk)
    dsimp only at ih ⊢
    rw [integral_integral_swap_finite G(Fin n, p) μP]
    have hstep_G : ∀ perms : Fin N → Equiv.Perm (Fin n),
        (∫ G, Real.exp (θ * (stoppedActiveHits L v G parent roots perms (k + 1) : ℝ))
          ∂G(Fin n, p)) =
        ∫ G, Real.exp (θ * (stoppedActiveHits L v G parent roots perms k : ℝ)) *
          (if (activeStepPair L parent (perms ⟨k, hk_lt⟩)
              (greedyEmbedRunPrefix G parent roots perms k)).map Prod.snd = some v then
            1 + (p : ℝ) * (Real.exp θ - 1)
          else 1) ∂G(Fin n, p) := by
      intro perms
      rw [expect_toggle_activeStepPair L p parent roots perms hk_lt (fun _ u ↦ u = v)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
      cases hpair : activeStepPair L parent (perms ⟨k, hk_lt⟩)
          (greedyEmbedRunPrefix G parent roots perms k) with
      | none =>
        simp only [Option.map_none, reduceCtorEq, ↓reduceIte, mul_one, stoppedActiveHits,
          stoppedCount_succ _ _ _ _ _ _ hk_lt, hpair, add_zero]
      | some wu =>
        rcases wu with ⟨w, u⟩
        by_cases huv : u = v
        · subst huv
          obtain ⟨hgi, hgd, hsi, hsd, hadj_ins, hadj_del⟩ :=
            activeStepPair_insert_delete hk_lt hpair
          have hS_ins : stoppedActiveHits L u (insertEdge G s(w, u)) parent roots perms (k + 1) =
              stoppedActiveHits L u G parent roots perms k + 1 := by
            rw [stoppedActiveHits, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsi, hgi, hpair]
            simp [stoppedActiveHits, hadj_ins]
          have hS_del : stoppedActiveHits L u (deleteEdge G s(w, u)) parent roots perms (k + 1) =
              stoppedActiveHits L u G parent roots perms k := by
            rw [stoppedActiveHits, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsd, hgd, hpair]
            simp [stoppedActiveHits, hadj_del]
          simp only [hpair, ↓reduceIte, hS_ins, hS_del, Option.map_some, Nat.cast_add, Nat.cast_one,
            mul_add, mul_one, Real.exp_add]
          ring
        · simp only [huv, ↓reduceIte, Option.map_some, Option.some.injEq, mul_one,
            stoppedActiveHits, stoppedCount_succ _ _ _ _ _ _ hk_lt, hpair, decide_false,
            Bool.false_and, Bool.false_eq_true, add_zero]
    simp_rw [hstep_G]
    rw [integral_integral_swap_finite μP G(Fin n, p)]
    have hstep_P := fun G ↦ integral_perm_peel_step (L := L) G T parent roots ht hparent hadj hcap
      hk_lt v (fun _ u adj ↦ decide (u = v) && adj) θ ((p : ℝ) * (Real.exp θ - 1)) hcoeff_nonneg
    calc
      (∫ G, (∫ perms, _ ∂μP) ∂G(Fin n, p))
          ≤ ∫ G, ((1 + (p : ℝ) * (Real.exp θ - 1) / (mMin : ℝ)) *
              ∫ perms, Real.exp (θ * (stoppedActiveHits L v G parent roots perms k : ℝ)) ∂μP)
              ∂G(Fin n, p) := integral_mono Integrable.of_finite Integrable.of_finite hstep_P
      _ = (1 + (p : ℝ) * (Real.exp θ - 1) / (mMin : ℝ)) *
            ∫ G, (∫ perms, Real.exp (θ * (stoppedActiveHits L v G parent roots perms k : ℝ)) ∂μP)
              ∂G(Fin n, p) := integral_const_mul _ _
      _ ≤ (1 + (p : ℝ) * (Real.exp θ - 1) / (mMin : ℝ)) *
            (1 + (p : ℝ) * (Real.exp θ - 1) / (mMin : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one
              (div_nonneg hcoeff_nonneg (Nat.cast_nonneg _)))
      _ = (1 + (p : ℝ) * (Real.exp θ - 1) / (mMin : ℝ)) ^ (k + 1) := by rw [pow_succ']

/-- **Exponential MGF bound for `stoppedActiveHits`**: for `θ ≥ 0` and `1 + 2 * L + t < n`,
`E[exp (θ * stoppedActiveHits L v ... k)] ≤ (1 + p * (exp θ - 1) / (n - (1 + 2 * L + t))) ^ k`. -/
theorem stoppedActiveHits_mgf_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, Real.exp (θ * (stoppedActiveHits L v ω.1 parent ω.2.1 ω.2.2 k : ℝ))
      ∂(greedyEmbedMeasure n N p) ≤
      (1 + (p : ℝ) * (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k := by
  set μR := Measure.pi (fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n)))
  set μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
  rw [greedyEmbedMeasure_def, integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ Integrable.of_finite]
  rw [integral_integral_swap_finite G(Fin n, p) μR]
  calc
    (∫ roots, (∫ G, (∫ perms, _ ∂μP) ∂G(Fin n, p)) ∂μR)
        ≤ ∫ _roots, ((1 + (p : ℝ) * (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k)
            ∂μR := integral_mono Integrable.of_finite Integrable.of_finite fun roots ↦
              stoppedActiveHits_mgf_fixed_roots p T parent roots ht hparent hadj hcap v hθ k hk
    _ = (1 + (p : ℝ) * (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Exponential Markov tail bound for `stoppedActiveHits`** at `θ = Real.log 2`:
`P(stoppedActiveHits L v ... N ≥ A) ≤ exp (N * p / (n - (1 + 2 * L + t)) - Real.log 2 * A)`. -/
theorem measureReal_stoppedActiveHits_ge_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) (A : ℝ) :
    (greedyEmbedMeasure n N p).real
        {ω | A ≤ (stoppedActiveHits L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)} ≤
      Real.exp ((N : ℝ) * (p : ℝ) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) - Real.log 2 * A) := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hmgf := stoppedActiveHits_mgf_le (N := N) (L := L) p T parent ht hparent hadj hcap v hlog2
    le_rfl
  rw [Real.exp_log (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at hmgf
  simpa only [mul_div_assoc] using measureReal_ge_le_of_mgf_pow (μ := greedyEmbedMeasure n N p)
    (A := A) (fun ω ↦ (stoppedActiveHits L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)) hlog2
    (div_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg _)) hmgf

private lemma stoppedRevMinus_mgf_fixed {n t M N L : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ k ≤ N,
      let μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
      ∫ perms, Real.exp (θ * (stoppedRevMinus L v G parent roots perms k : ℝ)) ∂μP ≤
        (1 + (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k
  | 0, _ => by
    simp only [stoppedRevMinus, stoppedCount_zero, Nat.cast_zero, mul_zero, Real.exp_zero,
      integral_const, smul_eq_mul, probReal_univ, one_mul, pow_zero, le_refl]
  | k + 1, hk => by
    have hk_lt : k < N := hk
    set μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
    set mMin : ℕ := n - (1 + 2 * L + t)
    have hexp_nonneg : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
    have ih := stoppedRevMinus_mgf_fixed G T parent roots ht hparent hadj hcap v hθ k
      (Nat.le_of_succ_le hk)
    dsimp only at ih ⊢
    have hrew : ∀ perms : Fin N → Equiv.Perm (Fin n),
        Real.exp (θ * (stoppedRevMinus L v G parent roots perms (k + 1) : ℝ)) =
        Real.exp (θ * (stoppedRevMinus L v G parent roots perms k : ℝ)) *
          (if (activeStepPair L parent (perms ⟨k, hk_lt⟩)
              (greedyEmbedRunPrefix G parent roots perms k)).map Prod.snd = some v then
            1 + (Real.exp θ - 1)
          else 1) := by
      intro perms
      rw [stoppedRevMinus, stoppedCount_succ _ _ _ _ _ _ hk_lt]
      cases activeStepPair L parent (perms ⟨k, hk_lt⟩)
          (greedyEmbedRunPrefix G parent roots perms k) with
      | none => simp [stoppedRevMinus]
      | some wu =>
        rcases wu with ⟨w, u⟩
        by_cases huv : u = v
        · subst huv
          simp only [stoppedRevMinus, Option.map_some, ↓reduceIte, decide_true, Nat.cast_add,
            Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
        · simp [stoppedRevMinus, huv]
    simp_rw [hrew]
    calc
      (∫ perms, _ ∂μP)
          ≤ (1 + (Real.exp θ - 1) / (mMin : ℝ)) *
              ∫ perms, Real.exp (θ * (stoppedRevMinus L v G parent roots perms k : ℝ)) ∂μP :=
            integral_perm_peel_step (L := L) G T parent roots ht hparent hadj hcap hk_lt v
              (fun _ u _ ↦ decide (u = v)) θ (Real.exp θ - 1) hexp_nonneg
      _ ≤ (1 + (Real.exp θ - 1) / (mMin : ℝ)) * (1 + (Real.exp θ - 1) / (mMin : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + (Real.exp θ - 1) / (mMin : ℝ)) ^ (k + 1) := by rw [pow_succ']

/-- **Exponential MGF bound for `stoppedRevMinus`**: for `θ ≥ 0` and `1 + 2 * L + t < n`,
`E[exp (θ * stoppedRevMinus L v ... k)] ≤ (1 + (exp θ - 1) / (n - (1 + 2 * L + t))) ^ k`. -/
theorem stoppedRevMinus_mgf_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, Real.exp (θ * (stoppedRevMinus L v ω.1 parent ω.2.1 ω.2.2 k : ℝ))
      ∂(greedyEmbedMeasure n N p) ≤
      (1 + (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k := by
  set μR := Measure.pi (fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n)))
  set μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
  rw [greedyEmbedMeasure_def, integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ Integrable.of_finite]
  calc
    (∫ G, (∫ roots, (∫ perms, _ ∂μP) ∂μR) ∂G(Fin n, p))
        ≤ ∫ G, (∫ _roots, ((1 + (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k) ∂μR)
            ∂G(Fin n, p) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun G ↦
            integral_mono Integrable.of_finite Integrable.of_finite fun roots ↦
              stoppedRevMinus_mgf_fixed G T parent roots ht hparent hadj hcap v hθ k hk
    _ = (1 + (Real.exp θ - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ)) ^ k := by
          simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Exponential Markov tail bound for `stoppedRevMinus`** at `θ = 2`:
`P(stoppedRevMinus L v ... N ≥ A) ≤ exp (N * (exp 2 - 1) / (n - (1 + 2 * L + t)) - 2 * A)`. -/
theorem measureReal_stoppedRevMinus_ge_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hcap : 1 + 2 * L + t < n) (v : Fin n) (A : ℝ) :
    (greedyEmbedMeasure n N p).real
        {ω | A ≤ (stoppedRevMinus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)} ≤
      Real.exp ((N : ℝ) * (Real.exp 2 - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) - 2 * A) := by
  have hmgf := stoppedRevMinus_mgf_le (N := N) (L := L) p T parent ht hparent hadj hcap v
    (by norm_num : (0 : ℝ) ≤ 2) le_rfl
  simpa only [mul_div_assoc] using measureReal_ge_le_of_mgf_pow (μ := greedyEmbedMeasure n N p)
    (A := A) (fun ω ↦ (stoppedRevMinus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ))
    (by norm_num : (0 : ℝ) ≤ 2)
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) (Nat.cast_nonneg _)) hmgf

private lemma supermartingale_factor_le_one (p : unitInterval) :
    Real.exp ((p : ℝ) / 2) * ((p : ℝ) * Real.exp (-1) + (1 - (p : ℝ))) ≤ 1 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have heinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he2
  have hlin : (p : ℝ) * Real.exp (-1) + (1 - (p : ℝ)) ≤
      Real.exp (-(p : ℝ) * (1 - Real.exp (-1))) := by
    linarith [Real.add_one_le_exp (-(p : ℝ) * (1 - Real.exp (-1)))]
  have hprod : Real.exp ((p : ℝ) / 2) * Real.exp (-(p : ℝ) * (1 - Real.exp (-1))) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    nlinarith
  exact (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le).trans hprod

private lemma stoppedRevPlus_foundPlus_mgf_fixed {n t M N : ℕ} (L : ℕ) (p : unitInterval)
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) (v : Fin n) :
    ∀ k ≤ N,
      ∫ G, Real.exp (((p : ℝ) / 2) * (stoppedRevPlus L v G parent roots perms k : ℝ) -
          (stoppedFoundPlus L v G parent roots perms k : ℝ)) ∂G(Fin n, p) ≤ 1
  | 0, _ => by
    simp only [stoppedRevPlus, stoppedFoundPlus, stoppedCount_zero, Nat.cast_zero, mul_zero,
      sub_zero, Real.exp_zero, integral_const, smul_eq_mul, probReal_univ, one_mul, le_refl]
  | k + 1, hk => by
    have hk_lt : k < N := hk
    have ih := stoppedRevPlus_foundPlus_mgf_fixed L p parent roots perms v k (Nat.le_of_succ_le hk)
    rw [expect_toggle_activeStepPair L p parent roots perms hk_lt (fun w _ ↦ w = v)]
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_).trans ih
    cases hpair : activeStepPair L parent (perms ⟨k, hk_lt⟩)
        (greedyEmbedRunPrefix G parent roots perms k) with
    | none =>
      simp [stoppedRevPlus, stoppedFoundPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hpair]
    | some wu =>
      rcases wu with ⟨w, u⟩
      by_cases hwv : w = v
      · subst hwv
        obtain ⟨hgi, hgd, hsi, hsd, hadj_ins, hadj_del⟩ :=
          activeStepPair_insert_delete hk_lt hpair
        have hRP_ins : stoppedRevPlus L w (insertEdge G s(w, u)) parent roots perms (k + 1) =
            stoppedRevPlus L w G parent roots perms k + 1 := by
          rw [stoppedRevPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsi, hgi, hpair]
          simp [stoppedRevPlus]
        have hFP_ins : stoppedFoundPlus L w (insertEdge G s(w, u)) parent roots perms (k + 1) =
            stoppedFoundPlus L w G parent roots perms k + 1 := by
          rw [stoppedFoundPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsi, hgi, hpair]
          simp [stoppedFoundPlus, hadj_ins]
        have hRP_del : stoppedRevPlus L w (deleteEdge G s(w, u)) parent roots perms (k + 1) =
            stoppedRevPlus L w G parent roots perms k + 1 := by
          rw [stoppedRevPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsd, hgd, hpair]
          simp [stoppedRevPlus]
        have hFP_del : stoppedFoundPlus L w (deleteEdge G s(w, u)) parent roots perms (k + 1) =
            stoppedFoundPlus L w G parent roots perms k := by
          rw [stoppedFoundPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hsd, hgd, hpair]
          simp [stoppedFoundPlus, hadj_del]
        simp only [↓reduceIte, hRP_ins, hFP_ins, hRP_del, hFP_del]
        set z : ℝ := ((p : ℝ) / 2) * (stoppedRevPlus L w G parent roots perms k : ℝ) -
          (stoppedFoundPlus L w G parent roots perms k : ℝ)
        have h1 : Real.exp (((p : ℝ) / 2) *
            ((stoppedRevPlus L w G parent roots perms k + 1 : ℕ) : ℝ) -
            ((stoppedFoundPlus L w G parent roots perms k + 1 : ℕ) : ℝ)) =
            Real.exp z * Real.exp ((p : ℝ) / 2) * Real.exp (-1) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp [z]; ring
        have h2 : Real.exp (((p : ℝ) / 2) *
            ((stoppedRevPlus L w G parent roots perms k + 1 : ℕ) : ℝ) -
            (stoppedFoundPlus L w G parent roots perms k : ℝ)) =
            Real.exp z * Real.exp ((p : ℝ) / 2) := by
          rw [Nat.cast_add, Nat.cast_one, ← Real.exp_add]; congr 1; dsimp [z]; ring
        rw [h1, h2]
        calc
          (p : ℝ) * (Real.exp z * Real.exp ((p : ℝ) / 2) * Real.exp (-1)) +
              (1 - (p : ℝ)) * (Real.exp z * Real.exp ((p : ℝ) / 2))
              = Real.exp z * (Real.exp ((p : ℝ) / 2) *
                  ((p : ℝ) * Real.exp (-1) + (1 - (p : ℝ)))) := by ring
          _ ≤ Real.exp z * 1 :=
                mul_le_mul_of_nonneg_left (supermartingale_factor_le_one p) (Real.exp_pos _).le
          _ = Real.exp z := mul_one _
      · simp [hwv, stoppedRevPlus, stoppedFoundPlus, stoppedCount_succ _ _ _ _ _ _ hk_lt, hpair]

/-- **Supermartingale MGF bound for `(stoppedRevPlus, stoppedFoundPlus)`**:
`E[exp ((p / 2) * stoppedRevPlus L v ... k - stoppedFoundPlus L v ... k)] ≤ 1`. -/
theorem stoppedRevPlus_foundPlus_mgf_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (parent : Fin M → Fin (t - 1) → Fin t) (v : Fin n) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, Real.exp (((p : ℝ) / 2) * (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 k : ℝ) -
        (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 k : ℝ))
      ∂(greedyEmbedMeasure n N p) ≤ 1 := by
  set μR := Measure.pi (fun _ : Fin (N + 1) ↦ uniformOn (Set.univ : Set (Fin n)))
  set μP := Measure.pi (fun _ : Fin N ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
  rw [greedyEmbedMeasure_def, integral_prod_symm _ Integrable.of_finite]
  calc
    (∫ rp : (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n)),
        (∫ G, Real.exp (((p : ℝ) / 2) * (stoppedRevPlus L v G parent rp.1 rp.2 k : ℝ) -
            (stoppedFoundPlus L v G parent rp.1 rp.2 k : ℝ)) ∂G(Fin n, p)) ∂(μR.prod μP))
        ≤ ∫ _rp, (1 : ℝ) ∂(μR.prod μP) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun rp ↦
            stoppedRevPlus_foundPlus_mgf_fixed L p parent rp.1 rp.2 v k hk
    _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Exponential Markov tail bound for `(stoppedRevPlus, stoppedFoundPlus)`**:
`P(A ≤ stoppedRevPlus L v ... N ∧ stoppedFoundPlus L v ... N ≤ B) ≤ exp (B - (p / 2) * A)`. -/
theorem measureReal_stoppedRevPlus_ge_and_foundPlus_le {n t M N L : ℕ} [NeZero n] (p : unitInterval)
    (parent : Fin M → Fin (t - 1) → Fin t) (v : Fin n) (A B : ℝ) :
    (greedyEmbedMeasure n N p).real
        {ω | A ≤ (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ∧
          (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ≤ B} ≤
      Real.exp (B - ((p : ℝ) / 2) * A) := by
  have hmgf := stoppedRevPlus_foundPlus_mgf_le (N := N) (L := L) p parent v le_rfl
  have hmarkov := measureReal_le_integral_div_of_nonneg (μ := greedyEmbedMeasure n N p)
    (f := fun ω ↦ Real.exp (((p : ℝ) / 2) * (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) -
      (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)))
    (fun _ ↦ (Real.exp_pos _).le)
    {ω | A ≤ (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ∧
      (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ≤ B}
    (Real.exp_pos (((p : ℝ) / 2) * A - B))
    (fun _ hω ↦ Real.exp_le_exp.mpr (by
      have hp0 : 0 ≤ (p : ℝ) / 2 := div_nonneg (unitInterval.nonneg p) (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hω.1 hp0, hω.2]))
  calc
    (greedyEmbedMeasure n N p).real
        {ω | A ≤ (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ∧
          (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ≤ B}
        ≤ (∫ ω, Real.exp (((p : ℝ) / 2) * (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) -
            (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ))
            ∂(greedyEmbedMeasure n N p)) / Real.exp (((p : ℝ) / 2) * A - B) := hmarkov
    _ ≤ 1 / Real.exp (((p : ℝ) / 2) * A - B) :=
          div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (B - ((p : ℝ) / 2) * A) := by
          rw [one_div, ← Real.exp_neg, neg_sub]

end SupermartingaleBounds

/-! ### 4. Combined Finite-`n` Good-Step Probability Bound -/

section CombinedBound

private lemma measureReal_iUnion_fin_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ}
    (E : Fin n → Set Ω) (C : ℝ) (hE : ∀ v : Fin n, μ.real (E v) ≤ C) :
    μ.real (⋃ v : Fin n, E v) ≤ (n : ℝ) * C := by
  have hsub : μ.real (⋃ v : Fin n, E v) ≤ ∑ v : Fin n, μ.real (E v) := by
    have h1 := measureReal_biUnion_finset_le (μ := μ) (s := Finset.univ) (f := E)
    simpa only [Finset.mem_univ, Set.iUnion_true] using h1
  calc
    μ.real (⋃ v : Fin n, E v) ≤ ∑ v : Fin n, μ.real (E v) := hsub
    _ ≤ ∑ _v : Fin n, C := Finset.sum_le_sum fun v _ ↦ hE v
    _ = (n : ℝ) * C := by simp

/-- **Combined finite-`n` failure bound for `goodStep` persistence**: under `greedyEmbedMeasure`,
the probability that `∀ k ≤ N, goodStep L (greedyEmbedRunPrefix ... k)` fails is bounded by the
sum of the padded-found-edge upper tail and `n` times the four per-vertex exponential tails. -/
theorem measureReal_not_forall_goodStep_le {n t M N L b : ℕ} [NeZero n] (p : unitInterval)
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (ht : 2 ≤ t) (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ m : Fin M, ∀ u : Fin t, (T m).degree u ≤ 3)
    (hN : N ≤ n.choose 2) (hcap : 1 + 2 * L + t < n) (hb : b ≤ N + 1)
    {R_root R_hit : ℝ}
    (hb_found : ((3 / 2 : ℝ) * ((N : ℝ) * (p : ℝ))) < (b : ℝ) * ((t - 1 : ℕ) : ℝ))
    (hR_root : 2 * Real.exp 1 * ((b : ℝ) * (n : ℝ)⁻¹) ≤ R_root) :
    (greedyEmbedMeasure n N p).real
        {ω | ¬ ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix ω.1 parent ω.2.1 ω.2.2 k)} ≤
      Real.exp (-((N : ℝ) * (p : ℝ)) / 12) +
      (n : ℝ) * Real.exp ((N : ℝ) * (p : ℝ) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) -
        Real.log 2 * R_hit) +
      (n : ℝ) * Real.exp ((N : ℝ) * (Real.exp 2 - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) -
        2 * (L : ℝ)) +
      (n : ℝ) * Real.exp (3 * (R_root + R_hit) - ((p : ℝ) / 2) * (L : ℝ)) +
      (n : ℝ) * (2 : ℝ) ^ (-R_root) := by
  let Ω := SimpleGraph (Fin n) × (Fin (N + 1) → Fin n) × (Fin N → Equiv.Perm (Fin n))
  set μ : Measure Ω := greedyEmbedMeasure n N p
  set E_pad : Set Ω := {ω | (1 + (1 / 2 : ℝ)) * ((N : ℝ) * (p : ℝ)) ≤
    (paddedFoundCount ω.1 parent ω.2.1 ω.2.2 : ℝ)}
  set E_hit : Fin n → Set Ω := fun v ↦
    {ω | R_hit ≤ (stoppedActiveHits L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)}
  set E_min : Fin n → Set Ω := fun v ↦
    {ω | (L : ℝ) ≤ (stoppedRevMinus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ)}
  set E_plu : Fin n → Set Ω := fun v ↦
    {ω | (L : ℝ) ≤ (stoppedRevPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ∧
      (stoppedFoundPlus L v ω.1 parent ω.2.1 ω.2.2 N : ℝ) ≤ 3 * (R_root + R_hit)}
  set E_roo : Fin n → Set Ω := fun v ↦
    {ω | let cfg := greedyEmbedRun ω.1 parent ω.2.1 ω.2.2
      (cfg.treeIdx < b ∨ (cfg.treeIdx = M ∧ M ≤ b)) ∧ R_root ≤ (cfg.rootPicks v : ℝ)}
  have hsub :
      ({ω : Ω | ¬ ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix ω.1 parent ω.2.1 ω.2.2 k)} : Set Ω) ⊆
        E_pad ∪ (⋃ v, E_hit v) ∪ (⋃ v, E_min v) ∪ (⋃ v, E_plu v) ∪ (⋃ v, E_roo v) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    simp only [E_pad, E_hit, E_min, E_plu, E_roo, Set.mem_ofPred_eq] at h1 h2 h3 h4 h5
    have hpad_lt : (paddedFoundCount ω.1 parent ω.2.1 ω.2.2 : ℝ) <
        (3 / 2 : ℝ) * ((N : ℝ) * (p : ℝ)) := by
      have := not_le.mp h1; linarith
    have htree_lt : (greedyEmbedRun ω.1 parent ω.2.1 ω.2.2).treeIdx < b := by
      have hrf := greedyEmbedRun_revealed_and_found ω.1 T parent ω.2.1 ω.2.2 ht hparent hadj
      have hfp := greedyEmbedRun_found_le_paddedFoundCount ω.1 T parent ω.2.1 ω.2.2 ht hparent hadj
        hN
      have hmul : (((greedyEmbedRun ω.1 parent ω.2.1 ω.2.2).treeIdx : ℝ) * ((t - 1 : ℕ) : ℝ)) <
          (b : ℝ) * ((t - 1 : ℕ) : ℝ) := by
        have hle1 : ((greedyEmbedRun ω.1 parent ω.2.1 ω.2.2).treeIdx * (t - 1) : ℕ) ≤
            paddedFoundCount ω.1 parent ω.2.1 ω.2.2 := hrf.2.2.2.trans hfp.1
        have hle2 : (((greedyEmbedRun ω.1 parent ω.2.1 ω.2.2).treeIdx : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤
            (paddedFoundCount ω.1 parent ω.2.1 ω.2.2 : ℝ) := by exact_mod_cast hle1
        linarith
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact_mod_cast lt_of_mul_lt_mul_right hmul ht1_pos.le
    have hgood := forall_goodStep_of_good_bounds ω.1 T parent ω.2.1 ω.2.2 ht hparent hadj hdeg
      (fun v ↦ not_le.mp (h2 v)) (fun v ↦ not_le.mp (h3 v)) (fun v ↦ h4 v)
      (fun v ↦ not_le.mp fun hr ↦ h5 v ⟨Or.inl htree_lt, hr⟩)
    exact hω hgood
  have hpad_law := hasLaw_found_edges_adaptive_binomial p T parent ht hparent hadj hN
  have hpad_bound : μ.real E_pad ≤ Real.exp (-((N : ℝ) * (p : ℝ)) / 12) := by
    have hch := (chernoff_binomial_bounds hpad_law).1 (1 / 2) (by norm_num) (by norm_num)
    convert hch.1 using 2; ring
  have hhit_bound : μ.real (⋃ v, E_hit v) ≤
      (n : ℝ) * Real.exp ((N : ℝ) * (p : ℝ) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) -
        Real.log 2 * R_hit) :=
    measureReal_iUnion_fin_le E_hit _ fun v ↦
      measureReal_stoppedActiveHits_ge_le p T parent ht hparent hadj hcap v R_hit
  have hmin_bound : μ.real (⋃ v, E_min v) ≤
      (n : ℝ) * Real.exp ((N : ℝ) * (Real.exp 2 - 1) / ((n - (1 + 2 * L + t) : ℕ) : ℝ) -
        2 * (L : ℝ)) :=
    measureReal_iUnion_fin_le E_min _ fun v ↦
      measureReal_stoppedRevMinus_ge_le p T parent ht hparent hadj hcap v (L : ℝ)
  have hplu_bound : μ.real (⋃ v, E_plu v) ≤
      (n : ℝ) * Real.exp (3 * (R_root + R_hit) - ((p : ℝ) / 2) * (L : ℝ)) :=
    measureReal_iUnion_fin_le E_plu _ fun v ↦
      measureReal_stoppedRevPlus_ge_and_foundPlus_le p parent v (L : ℝ) (3 * (R_root + R_hit))
  have hroo_bound : μ.real (⋃ v, E_roo v) ≤ (n : ℝ) * (2 : ℝ) ^ (-R_root) := by
    refine measureReal_iUnion_fin_le E_roo _ fun v ↦ ?_
    refine (measureReal_rootPicks_ge_le_binomial p T parent ht hparent hadj hb v R_root).trans ?_
    have hlaw_id : HasLaw (id : ℕ → ℕ) Bin(b, rootProb n) Bin(b, rootProb n) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hch := (chernoff_binomial_bounds hlaw_id).2 R_root (by simpa [coe_rootProb] using hR_root)
    simpa only [id_eq] using hch
  have hunion :
      μ.real (E_pad ∪ (⋃ v, E_hit v) ∪ (⋃ v, E_min v) ∪ (⋃ v, E_plu v) ∪ (⋃ v, E_roo v)) ≤
        μ.real E_pad + μ.real (⋃ v, E_hit v) + μ.real (⋃ v, E_min v) +
          μ.real (⋃ v, E_plu v) + μ.real (⋃ v, E_roo v) := by
    have h1 := measureReal_union_le (μ := μ)
      (E_pad ∪ (⋃ v, E_hit v) ∪ (⋃ v, E_min v) ∪ (⋃ v, E_plu v)) (⋃ v, E_roo v)
    have h2 := measureReal_union_le (μ := μ)
      (E_pad ∪ (⋃ v, E_hit v) ∪ (⋃ v, E_min v)) (⋃ v, E_plu v)
    have h3 := measureReal_union_le (μ := μ) (E_pad ∪ (⋃ v, E_hit v)) (⋃ v, E_min v)
    have h4 := measureReal_union_le (μ := μ) E_pad (⋃ v, E_hit v)
    linarith
  calc
    μ.real {ω | ¬ ∀ k ≤ N, goodStep L (greedyEmbedRunPrefix ω.1 parent ω.2.1 ω.2.2 k)}
        ≤ μ.real (E_pad ∪ (⋃ v, E_hit v) ∪ (⋃ v, E_min v) ∪ (⋃ v, E_plu v) ∪ (⋃ v, E_roo v)) :=
          measureReal_mono hsub
    _ ≤ μ.real E_pad + μ.real (⋃ v, E_hit v) + μ.real (⋃ v, E_min v) +
          μ.real (⋃ v, E_plu v) + μ.real (⋃ v, E_roo v) := hunion
    _ ≤ _ := by linarith

end CombinedBound

end Papers.arxiv_2210_02301
