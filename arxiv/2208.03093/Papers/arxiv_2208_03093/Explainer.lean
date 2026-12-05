module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "A Gaze into the Internal Logic
   of Graph Neural Networks, with Logic", arXiv:2208.03093, https://arxiv.org/abs/2208.03093,
   DOI: https://doi.org/10.4204/EPTCS.364.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03093.Inference

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explainer Analysis and Structural Performance Limits

This module formalizes Section 6 (*The Explainer*) of Paul Tarau's *"A Gaze into the Internal
Logic of Graph Neural Networks, with Logic"* (`arXiv:2208.03093`, EPTCS 364, 2022), in Lean with
standard axioms. Building on `Inference.lean`, it formalizes peer-budget monotonicity, the
homophily vs. diversity trade-off on neighbor aggregation, the graph-structure guessability upper
bound (`explainer.pro`) with an attaining oracle, content-similarity threshold reachability vs.
false-positive vote dilution, and two-hop neighbor dilution.

## Main declarations

- **Peer diversity monotonicity**: `selectDiversePeers_sublist_of_le`,
  `peerCandidates_sublist_of_le`, `peerCandidates_nonempty_of_le`,
  `mem_selectDiversePeers_iff_mem_trainerFacts_of_le`.
- **Neighbor diversity vs. homophily**: `voteForBestLabel_dedupByKey_const`,
  `inferredLabel?_any_strict_weighted_majority`, `inferredLabel?_any_const_pos_plurality`,
  `inferredLabel?_diverse_const_ne_of_lt`, `diversityDb_accuracy_diverse_lt_any`.
- **Graph-structure limits**: `NodeDatabase.testable`, `NodeDatabase.testables`,
  `NodeDatabase.networkGuessable`, `NodeDatabase.networkGuessables`,
  `NodeDatabase.networkGuessableRatio`, `IsNeighborSupported`,
  `predAccuracy_le_networkGuessableRatio`, `oracleNeighborPred`,
  `predAccuracy_oracleNeighborPred_eq_networkGuessableRatio`,
  `inferredLabel?_neighbor_correct_imp_networkGuessable`,
  `accuracy_le_networkGuessableRatio_add_nonNeighbor`.
- **Content-threshold limits and dilution**: `contentPoolReachable`,
  `contentTrainerThresholdReachable`, `contentPeerThresholdReachable`,
  `contentThresholdGuessable`, `contentThresholdCount`, `contentThresholdRatio`,
  `contentThresholdRatio_antitone`,
  `peerCandidates_nonempty_imp_contentTrainerThresholdReachable`,
  `dilutionDb_accuracy_lt_contentThresholdRatio`, `peerCapDb_accuracy_improves`.
- **Two-hop dilution and isolated fallback**: `twoHopQualifyingNeighbors`,
  `twoHopInferredLabel?`, `twoHopAccuracy`, `twoHopDb_accuracy_drop`,
  `inferredLabel?_eq_mostFreqClass?_of_empty_candidates`,
  `inferredLabel?_isolated_congr_of_trainer_eq`.

## Source correspondence

- `nodeprop.tex` (`\section{The Explainer}`):
  `\subsubsection{Graph Structure vs. Node Content}` (`selectDiversePeers`/`peerCandidates`
  monotonicity), `\subsubsection{Diversity}` (`.any` homophily optimality vs. `.diverse`
  collapse), `\subsubsection{How much we can learn from graph's structure}` (`testable/1`,
  `testables/1`, `network_guessable/1`, `network_guessables/1`, `network_guessable_ratio/1`,
  `network_limits/0`), `\subsubsection{How much we can learn from the node content}` (content
  thresholds and vote dilution), and `\subsection{Discussion}` (two-hop dilution, fallback).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03093

section Helpers
variable {Node Label Term : Type*}

private theorem take_sublist_take_of_le {α : Type*} :
    ∀ {xs : List α} {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (xs.take k₁).Sublist (xs.take k₂)
  | [], _, _, _ | _ :: _, 0, _, _ => by simp
  | x :: _, k₁ + 1, k₂, h => by
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [List.take_succ_cons]
      exact List.Sublist.cons_cons x (take_sublist_take_of_le (Nat.le_of_succ_le_succ h))

private theorem sublist_flatMap_of_sublist {α β : Type*} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).Sublist (g x)) → (xs.flatMap f).Sublist (xs.flatMap g)
  | [], _ => List.Sublist.refl []
  | _ :: _, h => List.Sublist.append (h _ List.mem_cons_self)
      (sublist_flatMap_of_sublist fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sublist_filterMap_of_imp {α β : Type*} {f g : α → Option β}
    (himp : ∀ x y, f x = some y → g x = some y) :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → (l₁.filterMap f).Sublist (l₂.filterMap g)
  | _, _, .slnil => List.Sublist.refl []
  | _, _ :: _, .cons a h => by
    have ih := sublist_filterMap_of_imp himp h
    cases hg : g a with
    | none => simpa [List.filterMap_cons, hg] using ih
    | some b => simpa [List.filterMap_cons, hg] using List.Sublist.cons b ih
  | _ :: _, _ :: _, .cons_cons a h => by
    have ih := sublist_filterMap_of_imp himp h
    cases hf : f a with
    | none => cases hg : g a with
      | none => simpa [List.filterMap_cons, hf, hg] using ih
      | some b => simpa [List.filterMap_cons, hf, hg] using List.Sublist.cons b ih
    | some b => simpa [List.filterMap_cons, hf, himp a b hf] using List.Sublist.cons_cons b ih

private theorem length_filter_le_of_imp {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, hpq => by
    have ih := length_filter_le_of_imp (l := xs) fun y hy => hpq y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons]
    cases hp : p x with
    | false => cases q x <;> simp <;> omega
    | true => simp [hpq x List.mem_cons_self hp]; omega

private theorem filter_testerFacts_length_eq_card (db : NodeDatabase Node Label Term)
    (p : NodeFact Node Label Term → Bool) (q : Node → Bool)
    (hpq : ∀ f ∈ db.testerFacts, p f = q f.id) :
    (db.testerFacts.filter p).length = (db.testerNodes.filter fun n => q n = true).card := by
  classical
  have h1 : (db.testerFacts.filter p).length = (db.testerFacts.filter fun f => q f.id).length := by
    rw [List.filter_congr hpq]
  rw [h1, NodeDatabase.testerNodes_def]
  change _ = (Multiset.filter (fun n => q n = true) ↑(db.testerFacts.map NodeFact.id)).card
  rw [Multiset.filter_coe, Multiset.coe_card]
  simp only [Bool.decide_eq_true, List.filter_map, List.length_map]; rfl

private theorem inferredLabel?_eq_vote_neighbor [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term} {fc : Label}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (hfc : mostFreqClass? db = some fc)
    (hk : cfg.neighborKind ≠ .none) (hne : neighborCandidates db cfg sim f ≠ []) :
    inferredLabel? db cfg sim n = voteForBestLabel (neighborCandidates db cfg sim f) := by
  have hne_b : ¬ (neighborCandidates db cfg sim f).isEmpty = true := by
    simp [List.isEmpty_eq_false_iff.mpr hne]
  rw [inferredLabel?_def, hfind, hfc]; simp [hte, hk, hne_b]

private theorem correctPrediction_eq_false_of_ne [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hne : inferredLabel? db cfg sim n ≠ some f.label) :
    correctPrediction db cfg sim n = false := by
  by_contra htrue
  rcases correctPrediction_eq_true_iff.mp (Bool.eq_true_of_not_eq_false htrue) with ⟨g, hg, _, hi⟩
  rw [hfind] at hg; injection hg with heq; subst heq; exact hne hi

private theorem accuracy_of_singleton_testerFacts [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {f : NodeFact Node Label Term} (hte : db.testerFacts = [f]) :
    accuracy db cfg sim = if correctPrediction db cfg sim f.id then 1 else 0 := by
  have hcard : db.testerNodes.card = 1 := by rw [db.card_testerNodes, hte]; rfl
  rw [accuracy_eq_div cfg sim (by omega), testCorrectCount_def, hte, hcard]
  cases h : correctPrediction db cfg sim f.id <;> simp [h]

private theorem vote_fin2_eq {xs : List (Fin 2 × ℝ)} {b : Fin 2} (hb : b ∈ xs.map Prod.fst)
    (hlt : labelTotalWeight xs (1 - b) < labelTotalWeight xs b) :
    voteForBestLabel xs = some b := by
  rw [voteForBestLabel_eq_some_iff]; refine ⟨hb, fun y _ => ?_⟩
  fin_cases b <;> fin_cases y
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  · have h' : labelTotalWeight xs 1 < labelTotalWeight xs 0 := by simpa using hlt
    exact ⟨h'.le, fun heq => absurd heq h'.ne⟩
  · have h' : labelTotalWeight xs 0 < labelTotalWeight xs 1 := by simpa using hlt
    exact ⟨h'.le, fun heq => absurd heq h'.ne⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩

private theorem mostFreq_fin2_eq {db : NodeDatabase Node (Fin 2) Term} {b : Fin 2}
    (hb : b ∈ db.trainerFacts.map NodeFact.label)
    (hlt : (db.trainerFacts.map NodeFact.label).count (1 - b) <
      (db.trainerFacts.map NodeFact.label).count b) :
    mostFreqClass? db = some b := by
  rw [mostFreqClass?_def, mostFreqLabel?_def]
  refine vote_fin2_eq (by simpa [uniformVotes_def] using hb) ?_
  rw [labelTotalWeight_uniformVotes, labelTotalWeight_uniformVotes]
  exact Nat.cast_lt.mpr hlt

end Helpers

section PeerDiversityMonotonicity
variable {Node Label Term : Type*}

/-- Increasing the per-label peer budget `k` yields a sublist of preselected training peers. -/
theorem selectDiversePeers_sublist_of_le [DecidableEq Label]
    (db : NodeDatabase Node Label Term) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (selectDiversePeers db k₁).Sublist (selectDiversePeers db k₂) := by
  rw [selectDiversePeers_def, selectDiversePeers_def]
  exact sublist_flatMap_of_sublist fun _ _ => take_sublist_take_of_le hk

/-- Every preselected peer at budget `k₁` remains preselected at any larger budget `k₂`. -/
theorem mem_selectDiversePeers_of_le [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {fp : NodeFact Node Label Term} (h : fp ∈ selectDiversePeers db k₁) :
    fp ∈ selectDiversePeers db k₂ :=
  (selectDiversePeers_sublist_of_le db hk).mem h

/-- The total number of preselected peers is monotone in the per-label peer budget `k`. -/
theorem selectDiversePeers_length_le_of_le [DecidableEq Label]
    (db : NodeDatabase Node Label Term) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (selectDiversePeers db k₁).length ≤ (selectDiversePeers db k₂).length :=
  (selectDiversePeers_sublist_of_le db hk).length_le

/-- Once `k` reaches the frequency of every label in `db.trainerFacts`, `selectDiversePeers db k`
contains every algorithmic trainer fact. -/
theorem mem_selectDiversePeers_iff_mem_trainerFacts_of_le [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {k : ℕ}
    (hk : ∀ y ∈ db.trainerFacts.map NodeFact.label,
      (db.trainerFacts.filter fun f => decide (f.label = y)).length ≤ k)
    {fp : NodeFact Node Label Term} : fp ∈ selectDiversePeers db k ↔ fp ∈ db.trainerFacts := by
  refine ⟨mem_selectDiversePeers_trainer, fun hfp => ?_⟩
  rw [selectDiversePeers_def, List.mem_flatMap]
  refine ⟨fp.label, List.mem_dedup.mpr (List.mem_map.mpr ⟨fp, hfp, rfl⟩), ?_⟩
  have htake : (db.trainerFacts.filter fun f => decide (f.label = fp.label)).take k =
      db.trainerFacts.filter fun f => decide (f.label = fp.label) :=
    List.take_of_length_le (hk fp.label (List.mem_map.mpr ⟨fp, hfp, rfl⟩))
  rw [htake, List.mem_filter]; exact ⟨hfp, decide_eq_true rfl⟩

/-- Increasing `maxPeerNodes` and lowering `minSimilarity` expands `peerCandidates` as a list
sublist. -/
theorem peerCandidates_sublist_of_le [DecidableEq Label]
    (db : NodeDatabase Node Label Term) {cfg₁ cfg₂ : InferenceConfig}
    (hmax : cfg₁.maxPeerNodes ≤ cfg₂.maxPeerNodes)
    (hmin : cfg₂.minSimilarity ≤ cfg₁.minSimilarity)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    (peerCandidates db cfg₁ sim f).Sublist (peerCandidates db cfg₂ sim f) := by
  classical rw [peerCandidates_def, peerCandidates_def]
  refine sublist_filterMap_of_imp ?_ (selectDiversePeers_sublist_of_le db hmax)
  intro fp p hp; dsimp only at hp ⊢; split_ifs at hp with hcond
  injection hp with hpeq; subst hpeq
  have h2 : 0 < sim f.textTerm fp.textTerm ∧ cfg₂.minSimilarity ≤ sim f.textTerm fp.textTerm :=
    ⟨hcond.1, le_trans hmin hcond.2⟩
  simp [h2]

/-- Every peer candidate accepted under `(cfg₁.maxPeerNodes, cfg₁.minSimilarity)` remains accepted
when `maxPeerNodes` is increased or `minSimilarity` is lowered. -/
theorem mem_peerCandidates_of_le [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {cfg₁ cfg₂ : InferenceConfig}
    (hmax : cfg₁.maxPeerNodes ≤ cfg₂.maxPeerNodes)
    (hmin : cfg₂.minSimilarity ≤ cfg₁.minSimilarity)
    {sim : Term → Term → ℝ} {f : NodeFact Node Label Term} {p : Label × ℝ}
    (hp : p ∈ peerCandidates db cfg₁ sim f) : p ∈ peerCandidates db cfg₂ sim f :=
  (peerCandidates_sublist_of_le db hmax hmin sim f).mem hp

/-- Non-emptiness of `peerCandidates` is preserved under raising `maxPeerNodes` and lowering
`minSimilarity`. -/
theorem peerCandidates_nonempty_of_le [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {cfg₁ cfg₂ : InferenceConfig}
    (hmax : cfg₁.maxPeerNodes ≤ cfg₂.maxPeerNodes)
    (hmin : cfg₂.minSimilarity ≤ cfg₁.minSimilarity)
    {sim : Term → Term → ℝ} {f : NodeFact Node Label Term}
    (hne : peerCandidates db cfg₁ sim f ≠ []) : peerCandidates db cfg₂ sim f ≠ [] := by
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
  exact List.ne_nil_of_mem (mem_peerCandidates_of_le hmax hmin hp)

/-- The number of candidate peer votes is monotone in `maxPeerNodes` and antitone in
`minSimilarity`. -/
theorem peerCandidates_length_le_of_le [DecidableEq Label]
    (db : NodeDatabase Node Label Term) {cfg₁ cfg₂ : InferenceConfig}
    (hmax : cfg₁.maxPeerNodes ≤ cfg₂.maxPeerNodes)
    (hmin : cfg₂.minSimilarity ≤ cfg₁.minSimilarity)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    (peerCandidates db cfg₁ sim f).length ≤ (peerCandidates db cfg₂ sim f).length :=
  (peerCandidates_sublist_of_le db hmax hmin sim f).length_le

end PeerDiversityMonotonicity

section NeighborDiversityAnalysis
variable {Node Label Term : Type*}

/-- Key deduplication never increases the length of a vote list. -/
theorem dedupByKey_length_le {α : Type*} [DecidableEq Label] (xs : List (Label × α)) :
    (dedupByKey xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupByKey_def]
  | cons p ps ih =>
    rw [dedupByKey_def]; simp only [List.length_cons]
    have hfl := List.length_filter_le (fun q : Label × α => decide (q.1 ≠ p.1)) (dedupByKey ps)
    omega

/-- In a key-unique vote list, each key's total weight equals its entry's weight. -/
theorem labelTotalWeight_eq_of_nodup [DecidableEq Label]
    {pairs : List (Label × ℝ)} (hnodup : (pairs.map Prod.fst).Nodup)
    {y : Label} {w : ℝ} (hy : (y, w) ∈ pairs) : labelTotalWeight pairs y = w := by
  induction pairs with
  | nil => simp at hy
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; rw [labelTotalWeight_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · simp [labelTotalWeight_eq_zero_of_not_mem hnodup.1]
    · have hne : p.1 ≠ y := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨(y, w), hmem, rfl⟩)
      simp [hne, ih hnodup.2 hmem]

/-- Under uniform entry weights `c`, key-deduplicated voting collapses multiplicities completely and
picks the `≤`-largest label appearing in `xs`. -/
theorem voteForBestLabel_dedupByKey_const [LinearOrder Label]
    {xs : List (Label × ℝ)} {c : ℝ} (hconst : ∀ p ∈ xs, p.2 = c) {y₀ : Label} :
    voteForBestLabel (dedupByKey xs) = some y₀ ↔
      y₀ ∈ xs.map Prod.fst ∧ ∀ y ∈ xs.map Prod.fst, y ≤ y₀ := by
  rw [voteForBestLabel_eq_some_iff, mem_map_fst_dedupByKey_iff]
  have hwt : ∀ y ∈ xs.map Prod.fst, labelTotalWeight (dedupByKey xs) y = c := by
    intro y hy
    rcases List.mem_map.mp ((mem_map_fst_dedupByKey_iff xs y).mpr hy) with ⟨⟨y', w⟩, hmem, hfst⟩
    dsimp only at hfst; subst hfst
    have hw : w = c := hconst (y', w) (mem_dedupByKey_subset hmem); subst hw
    exact labelTotalWeight_eq_of_nodup (nodup_map_fst_dedupByKey xs) hmem
  constructor
  · rintro ⟨hy₀, hmax⟩
    refine ⟨hy₀, fun y hy => (hmax y ((mem_map_fst_dedupByKey_iff xs y).mpr hy)).2 ?_⟩
    rw [hwt y hy, hwt y₀ hy₀]
  · rintro ⟨hy₀, hmax⟩
    refine ⟨hy₀, fun y hy => ?_⟩
    have hy' : y ∈ xs.map Prod.fst := (mem_map_fst_dedupByKey_iff xs y).mp hy
    rw [hwt y hy', hwt y₀ hy₀]; exact ⟨le_rfl, fun _ => hmax y hy'⟩

/-- Under `NeighborKind.any` without neighbor truncation, if the true label `f.label` holds a
strict total weight advantage over every other label among qualifying neighbors, `inferredLabel?`
always predicts `f.label`. -/
theorem inferredLabel?_any_strict_weighted_majority [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (htr : db.trainerNodes.Nonempty) (hk : cfg.neighborKind = .any)
    (hlen : (qualifyingNeighbors db cfg sim f).length ≤ cfg.maxNeighborNodes)
    (hne : qualifyingNeighbors db cfg sim f ≠ [])
    (hmaj : ∀ y : Label, y ≠ f.label → labelTotalWeight (qualifyingNeighbors db cfg sim f) y <
      labelTotalWeight (qualifyingNeighbors db cfg sim f) f.label) :
    inferredLabel? db cfg sim n = some f.label := by
  rcases Option.isSome_iff_exists.mp ((mostFreqClass?_isSome_iff db).mpr htr) with ⟨fc, hfc⟩
  have hnc : neighborCandidates db cfg sim f = qualifyingNeighbors db cfg sim f := by
    rw [neighborCandidates_def, hk]; exact List.take_of_length_le hlen
  have hne' : neighborCandidates db cfg sim f ≠ [] := by rwa [hnc]
  rw [inferredLabel?_eq_vote_neighbor hfind hte hfc (by simp [hk]) hne', hnc]
  have hwpos : ∀ p ∈ qualifyingNeighbors db cfg sim f, 0 < p.2 := fun p hp =>
    (neighborCandidates_pos_weights db cfg sim f p (hnc ▸ hp)).1
  have hfmem : f.label ∈ (qualifyingNeighbors db cfg sim f).map Prod.fst := by
    rcases List.exists_mem_of_ne_nil _ hne with ⟨⟨y₀, w₀⟩, hy₀⟩
    by_cases heq : y₀ = f.label
    · subst heq; exact List.mem_map.mpr ⟨(f.label, w₀), hy₀, rfl⟩
    · by_contra hnot
      have hlt := hmaj y₀ heq; rw [labelTotalWeight_eq_zero_of_not_mem hnot] at hlt
      have hnn := labelTotalWeight_nonneg (fun p hp => (hwpos p hp).le) y₀
      linarith
  rw [voteForBestLabel_eq_some_iff]; refine ⟨hfmem, fun y _ => ?_⟩
  by_cases hyf : y = f.label
  · subst hyf; exact ⟨le_rfl, fun _ => le_rfl⟩
  · have hlt := hmaj y hyf; exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

/-- Under `NeighborKind.any` with uniform positive similarity weight `c > 0` and no truncation,
strict plurality of the true label among cited trainer neighbors guarantees exact prediction of
`f.label`. -/
theorem inferredLabel?_any_const_pos_plurality [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term} {c : ℝ} (hc : 0 < c)
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (htr : db.trainerNodes.Nonempty) (hk : cfg.neighborKind = .any)
    (hlen : (qualifyingNeighbors db cfg sim f).length ≤ cfg.maxNeighborNodes)
    (hconst : ∀ fm ∈ qualifyingNeighborFacts db cfg sim f, sim f.textTerm fm.textTerm = c)
    (hne : qualifyingNeighborFacts db cfg sim f ≠ [])
    (hplur : ∀ y : Label, y ≠ f.label →
      ((qualifyingNeighborFacts db cfg sim f).map NodeFact.label).count y <
        ((qualifyingNeighborFacts db cfg sim f).map NodeFact.label).count f.label) :
    inferredLabel? db cfg sim n = some f.label := by
  have hqn_eq : qualifyingNeighbors db cfg sim f =
      ((qualifyingNeighborFacts db cfg sim f).map NodeFact.label).map fun y => (y, c) := by
    rw [qualifyingNeighbors_def, List.map_map]
    exact List.map_congr_left fun fm hfm => by simp [hconst fm hfm]
  have hqn_ne : qualifyingNeighbors db cfg sim f ≠ [] := by rw [hqn_eq]; simp [hne]
  refine inferredLabel?_any_strict_weighted_majority hfind hte htr hk hlen hqn_ne ?_
  intro y hy; rw [hqn_eq, labelTotalWeight_const, labelTotalWeight_const]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hplur y hy)) hc

/-- Under `NeighborKind.diverse` with uniform weight `c` and no truncation, `inferredLabel?`
collapses all neighbor multiplicities and returns the `≤`-largest qualifying neighbor label. -/
theorem inferredLabel?_diverse_const_eq_some_iff [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term} {c : ℝ}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (htr : db.trainerNodes.Nonempty) (hk : cfg.neighborKind = .diverse)
    (hlen : (qualifyingNeighbors db cfg sim f).length ≤ cfg.maxNeighborNodes)
    (hconst : ∀ fm ∈ qualifyingNeighborFacts db cfg sim f, sim f.textTerm fm.textTerm = c)
    (hne : qualifyingNeighbors db cfg sim f ≠ []) {y₀ : Label} :
    inferredLabel? db cfg sim n = some y₀ ↔
      y₀ ∈ (qualifyingNeighborFacts db cfg sim f).map NodeFact.label ∧
        ∀ y ∈ (qualifyingNeighborFacts db cfg sim f).map NodeFact.label, y ≤ y₀ := by
  rcases Option.isSome_iff_exists.mp ((mostFreqClass?_isSome_iff db).mpr htr) with ⟨fc, hfc⟩
  have hnc : neighborCandidates db cfg sim f = dedupByKey (qualifyingNeighbors db cfg sim f) := by
    rw [neighborCandidates_def, hk]
    exact List.take_of_length_le (le_trans (dedupByKey_length_le _) hlen)
  have hne' : neighborCandidates db cfg sim f ≠ [] := by
    rw [hnc]; intro hnil; exact hne ((dedupByKey_eq_nil_iff _).mp hnil)
  rw [inferredLabel?_eq_vote_neighbor hfind hte hfc (by simp [hk]) hne', hnc]
  have hpc : ∀ p ∈ qualifyingNeighbors db cfg sim f, p.2 = c := by
    intro p hp; rw [qualifyingNeighbors_def, List.mem_map] at hp
    rcases hp with ⟨fm, hfm, rfl⟩; exact hconst fm hfm
  rw [voteForBestLabel_dedupByKey_const hpc]
  have hmap : (qualifyingNeighbors db cfg sim f).map Prod.fst =
      (qualifyingNeighborFacts db cfg sim f).map NodeFact.label := by
    rw [qualifyingNeighbors_def, List.map_map]; rfl
  rw [hmap]

/-- Whenever at least one qualifying neighbor carries a label strictly greater than `f.label`
under `≤`, `NeighborKind.diverse` with uniform weights misclassifies `n`, even if `f.label` holds
an overwhelming homophilic majority. -/
theorem inferredLabel?_diverse_const_ne_of_lt [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term} {c : ℝ}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (htr : db.trainerNodes.Nonempty) (hk : cfg.neighborKind = .diverse)
    (hlen : (qualifyingNeighbors db cfg sim f).length ≤ cfg.maxNeighborNodes)
    (hconst : ∀ fm ∈ qualifyingNeighborFacts db cfg sim f, sim f.textTerm fm.textTerm = c)
    (hne : qualifyingNeighbors db cfg sim f ≠ [])
    {fm : NodeFact Node Label Term} (hfm : fm ∈ qualifyingNeighborFacts db cfg sim f)
    (hlt : f.label < fm.label) : inferredLabel? db cfg sim n ≠ some f.label := by
  intro heq
  have hspec := (inferredLabel?_diverse_const_eq_some_iff hfind hte htr hk hlen hconst hne).mp heq
  exact not_le_of_gt hlt (hspec.2 fm.label (List.mem_map.mpr ⟨fm, hfm, rfl⟩))

/-- A minimal citation database whose test node `3` (label `0`) has homophilic majority neighbors
`[0, 1]` of label `0` and one dissenting neighbor `2` of label `1`. -/
def diversityDb : NodeDatabase (Fin 4) (Fin 2) ℕ where
  facts :=
    [ ⟨0, .tr, 0, 1, []⟩, ⟨1, .tr, 0, 1, []⟩, ⟨2, .tr, 1, 1, []⟩, ⟨3, .te, 0, 1, [0, 1, 2]⟩ ]
  nodupIds := by decide

/-- Under uniform weights, `NeighborKind.diverse` achieves strictly lower accuracy than
`NeighborKind.any` on `diversityDb`. -/
theorem diversityDb_accuracy_diverse_lt_any :
    let cfgAny : InferenceConfig := ⟨10, 1, .any, 1⟩
    let cfgDiv : InferenceConfig := ⟨10, 1, .diverse, 1⟩
    let sim : ℕ → ℕ → ℝ := fun _ _ => 1
    accuracy diversityDb cfgDiv sim = 0 ∧ accuracy diversityDb cfgAny sim = 1 ∧
      accuracy diversityDb cfgDiv sim < accuracy diversityDb cfgAny sim := by
  intro cfgAny cfgDiv sim
  have hf0 : diversityDb.findFact? 0 = some ⟨0, .tr, 0, 1, []⟩ := by decide
  have hf1 : diversityDb.findFact? 1 = some ⟨1, .tr, 0, 1, []⟩ := by decide
  have hf2 : diversityDb.findFact? 2 = some ⟨2, .tr, 1, 1, []⟩ := by decide
  have hf3 : diversityDb.findFact? 3 = some ⟨3, .te, 0, 1, [0, 1, 2]⟩ := by decide
  have hte : diversityDb.testerFacts = [⟨3, .te, 0, 1, [0, 1, 2]⟩] := by decide
  have htr : diversityDb.trainerNodes.Nonempty := ⟨0, by decide⟩
  have hqf_any : qualifyingNeighborFacts diversityDb cfgAny sim ⟨3, .te, 0, 1, [0, 1, 2]⟩ =
      [⟨0, .tr, 0, 1, []⟩, ⟨1, .tr, 0, 1, []⟩, ⟨2, .tr, 1, 1, []⟩] := by
    classical simp [qualifyingNeighborFacts_def, hf0, hf1, hf2, sim, cfgAny]
  have hqf_div : qualifyingNeighborFacts diversityDb cfgDiv sim ⟨3, .te, 0, 1, [0, 1, 2]⟩ =
      [⟨0, .tr, 0, 1, []⟩, ⟨1, .tr, 0, 1, []⟩, ⟨2, .tr, 1, 1, []⟩] := by
    classical simp [qualifyingNeighborFacts_def, hf0, hf1, hf2, sim, cfgDiv]
  have hinf_any : inferredLabel? diversityDb cfgAny sim 3 = some 0 := by
    refine inferredLabel?_any_const_pos_plurality (c := 1) one_pos hf3 rfl htr rfl ?_
      (fun _ _ => rfl) (by simp [hqf_any]) ?_
    · rw [qualifyingNeighbors_def, hqf_any]; simp [cfgAny]
    · intro y hy; fin_cases y
      · exact absurd rfl hy
      · simp [hqf_any]
  have hinf_div_ne : inferredLabel? diversityDb cfgDiv sim 3 ≠ some 0 := by
    refine inferredLabel?_diverse_const_ne_of_lt (c := 1) hf3 rfl htr rfl ?_
      (fun _ _ => rfl) ?_ (fm := ⟨2, .tr, 1, 1, []⟩) (by simp [hqf_div]) (by decide)
    · rw [qualifyingNeighbors_def, hqf_div]; simp [cfgDiv]
    · rw [qualifyingNeighbors_def, hqf_div]; simp
  have hcorr_any : correctPrediction diversityDb cfgAny sim 3 = true :=
    correctPrediction_eq_true_iff.mpr ⟨⟨3, .te, 0, 1, [0, 1, 2]⟩, hf3, rfl, hinf_any⟩
  have hcorr_div : correctPrediction diversityDb cfgDiv sim 3 = false :=
    correctPrediction_eq_false_of_ne hf3 hinf_div_ne
  have hacc_any : accuracy diversityDb cfgAny sim = 1 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr_any]; rfl
  have hacc_div : accuracy diversityDb cfgDiv sim = 0 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr_div]; rfl
  exact ⟨hacc_div, hacc_any, by linarith⟩

end NeighborDiversityAnalysis

section NetworkStructureLimits
variable {Node Label Term : Type*}

namespace NodeDatabase

/-- Testable node predicate (`testable/1`), holding iff `n` has a `te` fact in `db`. -/
def testable (db : NodeDatabase Node Label Term) (n : Node) : Prop :=
  ∃ y t ns, db.TesterAt n y t ns
lemma testable_def (db : NodeDatabase Node Label Term) (n : Node) :
    db.testable n = ∃ y t ns, db.TesterAt n y t ns := rfl
@[simp, grind =] theorem testable_iff_mem_testerNodes (db : NodeDatabase Node Label Term)
    {n : Node} : db.testable n ↔ n ∈ db.testerNodes :=
  (db.mem_testerNodes_iff_exists_testerAt).symm
theorem testable_iff_exists_fact (db : NodeDatabase Node Label Term) {n : Node} :
    db.testable n ↔ ∃ f ∈ db.testerFacts, f.id = n := by
  rw [testable_iff_mem_testerNodes, db.mem_testerNodes_iff]; constructor
  · rintro ⟨f, hf, rfl, hsp⟩; exact ⟨f, (db.mem_testerFacts_iff).mpr ⟨hf, hsp⟩, rfl⟩
  · rintro ⟨f, hf, rfl⟩; rcases (db.mem_testerFacts_iff).mp hf with ⟨hdb, hsp⟩
    exact ⟨f, hdb, rfl, hsp⟩

/-- Total number of testable nodes (`testables/1`). -/
def testables (db : NodeDatabase Node Label Term) : ℕ := db.testerNodes.card
lemma testables_def (db : NodeDatabase Node Label Term) : db.testables = db.testerNodes.card := rfl
theorem testables_eq_length_testerFacts (db : NodeDatabase Node Label Term) :
    db.testables = db.testerFacts.length := db.card_testerNodes

/-- A test node `n` is network-guessable (`network_guessable/1`) if it cites at least one trainer
node `m` carrying the same true label `y`. -/
def networkGuessable (db : NodeDatabase Node Label Term) (n : Node) : Prop :=
  ∃ y t ns m y' t' ns', db.TesterAt n y t ns ∧ m ∈ ns ∧ db.TrainerAt m y' t' ns' ∧ y' = y
lemma networkGuessable_def (db : NodeDatabase Node Label Term) (n : Node) :
    db.networkGuessable n = ∃ y t ns m y' t' ns',
      db.TesterAt n y t ns ∧ m ∈ ns ∧ db.TrainerAt m y' t' ns' ∧ y' = y := rfl
theorem networkGuessable_imp_testable {db : NodeDatabase Node Label Term} {n : Node}
    (h : db.networkGuessable n) : db.testable n := by
  rcases h with ⟨y, t, ns, _, _, _, _, hte, _⟩; exact ⟨y, t, ns, hte⟩
theorem networkGuessable_imp_mem_testerNodes {db : NodeDatabase Node Label Term} {n : Node}
    (h : db.networkGuessable n) : n ∈ db.testerNodes :=
  (db.testable_iff_mem_testerNodes).mp (networkGuessable_imp_testable h)

theorem networkGuessable_iff_exists_facts (db : NodeDatabase Node Label Term) {n : Node} :
    db.networkGuessable n ↔ ∃ f ∈ db.testerFacts, f.id = n ∧
      ∃ m ∈ f.neighbors, ∃ fm ∈ db.trainerFacts, fm.id = m ∧ fm.label = f.label := by
  constructor
  · rintro ⟨y, t, ns, m, y', t', ns', hte, hm, ⟨s, hsp, hmf⟩, hy⟩
    subst hy; rw [testerAt_def] at hte
    refine ⟨⟨n, .te, y', t, ns⟩, (db.mem_testerFacts_iff).mpr ⟨hte, rfl⟩, rfl, m, hm,
      ⟨m, s, y', t', ns'⟩, (db.mem_trainerFacts_iff).mpr ⟨hmf, hsp⟩, rfl, rfl⟩
  · rintro ⟨⟨fid, fsp, flab, ft, fns⟩, hf, hid, m, hm, ⟨mid, msp, mlab, mt, mns⟩, hfm, hmid, hlab⟩
    dsimp only at hid hmid hlab hm; subst hid; subst hmid
    rcases (db.mem_testerFacts_iff).mp hf with ⟨hfdb, hfsp⟩
    rcases (db.mem_trainerFacts_iff).mp hfm with ⟨hfmdb, hfmsp⟩
    have hte_sp : fsp = .te := by cases fsp <;> simp at hfsp; rfl
    subst hte_sp; exact ⟨flab, ft, fns, mid, mlab, mt, mns, hfdb, hm, ⟨msp, hfmsp, hfmdb⟩, hlab⟩

theorem networkGuessable_iff_toInferenceDigraph [DecidableEq Node]
    (db : NodeDatabase Node Label Term) {n : Node} :
    db.networkGuessable n ↔ n ∈ db.testerNodes ∧ ∃ g ∈ db.facts,
      db.toInferenceDigraph.Adj n g.id ∧ ∃ fn, db.findFact? n = some fn ∧ g.label = fn.label := by
  constructor
  · intro h; have hte_mem := networkGuessable_imp_mem_testerNodes h
    rcases (db.networkGuessable_iff_exists_facts).mp h with
      ⟨f, hf, hid, m, hm, fm, hfm, hmid, hlab⟩
    rcases (db.mem_testerFacts_iff).mp hf with ⟨hfdb, _⟩
    rcases (db.mem_trainerFacts_iff).mp hfm with ⟨hfmdb, hfmsp⟩
    have hfm_tr : fm.id ∈ db.trainerNodes := (db.mem_trainerNodes_iff).mpr ⟨fm, hfmdb, rfl, hfmsp⟩
    have hadj : db.toInferenceDigraph.Adj n fm.id := by
      rw [db.toInferenceDigraph_adj]
      exact ⟨(db.toDigraph_adj n fm.id).mpr ⟨f, hfdb, hid, hmid ▸ hm⟩, fun _ => hfm_tr⟩
    exact ⟨hte_mem, fm, hfmdb, hadj, f, (db.findFact?_eq_some_iff).mpr ⟨hfdb, hid⟩, hlab⟩
  · rintro ⟨hte_mem, g, hgdb, hadj, fn, hfind, hlab⟩
    rcases (db.mem_testerNodes_iff).mp hte_mem with ⟨f, hfdb, hid, hfsp⟩
    rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hfndb, hfnid⟩
    have hfeq : fn = f := db.eq_of_mem_of_id_eq hfndb hfdb (hfnid.trans hid.symm); subst hfeq
    rw [db.toInferenceDigraph_adj] at hadj
    rcases (db.mem_trainerNodes_iff).mp (hadj.2 hte_mem) with ⟨fm, hfmdb, hfmid, hfmsp⟩
    have hg_eq : fm = g := db.eq_of_mem_of_id_eq hfmdb hgdb hfmid; subst hg_eq
    rcases (db.toDigraph_adj n fm.id).mp hadj.1 with ⟨f', hf'db, hf'id, hm_mem⟩
    have hf'_eq : f' = fn := db.eq_of_mem_of_id_eq hf'db hfndb (hf'id.trans hfnid.symm)
    subst hf'_eq
    exact (db.networkGuessable_iff_exists_facts).mpr
      ⟨f', (db.mem_testerFacts_iff).mpr ⟨hf'db, hfsp⟩, hfnid, fm.id, hm_mem,
        fm, (db.mem_trainerFacts_iff).mpr ⟨hfmdb, hfmsp⟩, rfl, hlab⟩

end NodeDatabase

/-- Decidable check whether test fact `f` cites a trainer neighbor with the same true label. -/
def isNetworkGuessableFact [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (f : NodeFact Node Label Term) : Bool :=
  isTesterSplit f.split && f.neighbors.any fun m => match db.findFact? m with
    | some fm => isTrainerSplit fm.split && decide (fm.label = f.label) | none => false
lemma isNetworkGuessableFact_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (f : NodeFact Node Label Term) :
    isNetworkGuessableFact db f = (isTesterSplit f.split && f.neighbors.any fun m =>
      match db.findFact? m with
      | some fm => isTrainerSplit fm.split && decide (fm.label = f.label) | none => false) := rfl

/-- Decidable check whether node `n` is network-guessable in `db` (`network_guessable/1`). -/
def isNetworkGuessable [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (n : Node) : Bool :=
  match db.findFact? n with | some f => isNetworkGuessableFact db f | none => false
lemma isNetworkGuessable_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (n : Node) : isNetworkGuessable db n =
      match db.findFact? n with | some f => isNetworkGuessableFact db f | none => false := rfl

theorem isNetworkGuessableFact_eq_true_iff [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {f : NodeFact Node Label Term} (hf : f ∈ db.facts) :
    isNetworkGuessableFact db f = true ↔ db.networkGuessable f.id := by
  rw [isNetworkGuessableFact_def, Bool.and_eq_true, List.any_eq_true,
    db.networkGuessable_iff_exists_facts]
  constructor
  · rintro ⟨hsp, m, hm, hmatch⟩
    cases hfind : db.findFact? m with
    | none => simp [hfind] at hmatch
    | some fm =>
      rw [hfind] at hmatch; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hfmdb, rfl⟩
      exact ⟨f, (db.mem_testerFacts_iff).mpr ⟨hf, hsp⟩, rfl,
        fm.id, hm, fm, (db.mem_trainerFacts_iff).mpr ⟨hfmdb, hmatch.1⟩, rfl, hmatch.2⟩
  · rintro ⟨f', hf', hid, m, hm, fm, hfm, hmid, hlab⟩
    rcases (db.mem_testerFacts_iff).mp hf' with ⟨hf'db, hf'sp⟩
    have hfeq := db.eq_of_mem_of_id_eq hf hf'db hid.symm; subst hfeq
    rcases (db.mem_trainerFacts_iff).mp hfm with ⟨hfmdb, hfmsp⟩
    refine ⟨hf'sp, m, hm, ?_⟩
    rw [(db.findFact?_eq_some_iff).mpr ⟨hfmdb, hmid⟩]; simp [hfmsp, hlab]

theorem isNetworkGuessable_eq_true_iff [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {n : Node} :
    isNetworkGuessable db n = true ↔ db.networkGuessable n := by
  rw [isNetworkGuessable_def]
  cases hfind : db.findFact? n with
  | none =>
    simp only [Bool.false_eq_true, false_iff]; intro h
    rcases (db.networkGuessable_iff_exists_facts).mp h with ⟨f, hf, hid, _⟩
    exact ((db.findFact?_eq_none_iff).mp hfind)
      ((db.mem_nodeIds_iff).mpr ⟨f, ((db.mem_testerFacts_iff).mp hf).1, hid⟩)
  | some f =>
    rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hf, hid⟩
    simpa [← hid] using isNetworkGuessableFact_eq_true_iff hf

namespace NodeDatabase

/-- Number of network-guessable test nodes (`network_guessables/1`). -/
def networkGuessables [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : ℕ :=
  (db.testerFacts.filter fun f => isNetworkGuessableFact db f).length
lemma networkGuessables_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : db.networkGuessables =
      (db.testerFacts.filter fun f => isNetworkGuessableFact db f).length := rfl
theorem networkGuessables_eq_card_filter_testerNodes [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : db.networkGuessables =
      (db.testerNodes.filter fun n => isNetworkGuessable db n = true).card := by
  rw [networkGuessables_def]
  refine filter_testerFacts_length_eq_card db _ (isNetworkGuessable db) fun f hf => ?_
  rw [isNetworkGuessable_def,
    (db.findFact?_eq_some_iff).mpr ⟨((db.mem_testerFacts_iff).mp hf).1, rfl⟩]
theorem networkGuessables_le_testables [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : db.networkGuessables ≤ db.testables := by
  rw [networkGuessables_def, testables_eq_length_testerFacts]; exact List.length_filter_le _ _

/-- Structural upper-limit ratio (`network_guessable_ratio/1`), guarded to `0` when empty. -/
noncomputable def networkGuessableRatio [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : ℝ :=
  if db.testables = 0 then 0 else (db.networkGuessables : ℝ) / (db.testables : ℝ)
lemma networkGuessableRatio_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : db.networkGuessableRatio =
      if db.testables = 0 then 0 else (db.networkGuessables : ℝ) / (db.testables : ℝ) := rfl
theorem networkGuessableRatio_eq_div [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} (hne : 0 < db.testables) :
    db.networkGuessableRatio = (db.networkGuessables : ℝ) / (db.testables : ℝ) := by
  rw [networkGuessableRatio_def, ite_eq_right_iff.mpr (fun h => absurd h hne.ne')]
theorem networkGuessableRatio_nonneg [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : 0 ≤ db.networkGuessableRatio := by
  rw [networkGuessableRatio_def]; split_ifs <;> [exact le_rfl; positivity]
theorem networkGuessableRatio_le_one [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : db.networkGuessableRatio ≤ 1 := by
  rw [networkGuessableRatio_def]; split_ifs with hzero
  · norm_num
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))).mpr
      (Nat.cast_le.mpr db.networkGuessables_le_testables)

end NodeDatabase

/-- Test-set correctness indicator for an arbitrary label predictor `pred : Node → Option Label`.
-/
def predCorrect [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) (n : Node) : Bool :=
  match db.findFact? n, pred n with
  | some f, some y => isTesterSplit f.split && decide (f.label = y) | _, _ => false
lemma predCorrect_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) (n : Node) :
    predCorrect db pred n = match db.findFact? n, pred n with
      | some f, some y => isTesterSplit f.split && decide (f.label = y) | _, _ => false := rfl

theorem predCorrect_eq_true_iff [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {pred : Node → Option Label} {n : Node} :
    predCorrect db pred n = true ↔
      ∃ f, db.findFact? n = some f ∧ isTesterSplit f.split = true ∧ pred n = some f.label := by
  rw [predCorrect_def]; cases hfind : db.findFact? n with
  | none => simp
  | some f => cases hpred : pred n with
    | none => simp
    | some y =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor
      · rintro ⟨hsp, rfl⟩; exact ⟨f, rfl, hsp, rfl⟩
      · rintro ⟨g, hg, hsp, hp⟩; injection hg with hfg; subst hfg; injection hp with hl
        exact ⟨hsp, hl.symm⟩

/-- Count of test facts correctly predicted by `pred`. -/
def predCorrectCount [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) : ℕ :=
  (db.testerFacts.filter fun f => predCorrect db pred f.id).length
lemma predCorrectCount_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) : predCorrectCount db pred =
      (db.testerFacts.filter fun f => predCorrect db pred f.id).length := rfl

/-- Test accuracy achieved by an arbitrary predictor `pred`, guarded to `0` when empty. -/
noncomputable def predAccuracy [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) : ℝ :=
  if db.testables = 0 then 0 else (predCorrectCount db pred : ℝ) / (db.testables : ℝ)
lemma predAccuracy_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (pred : Node → Option Label) : predAccuracy db pred =
      if db.testables = 0 then 0 else (predCorrectCount db pred : ℝ) / (db.testables : ℝ) := rfl

/-- On `inferredLabel?`, `predAccuracy` coincides identically with `accuracy`. -/
theorem predAccuracy_inferredLabel?_eq_accuracy [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    predAccuracy db (inferredLabel? db cfg sim) = accuracy db cfg sim := by
  have hcnt : predCorrectCount db (inferredLabel? db cfg sim) = testCorrectCount db cfg sim := by
    rw [predCorrectCount_def, testCorrectCount_def]
    refine congrArg List.length (List.filter_congr fun f _ => Bool.eq_iff_iff.mpr ?_)
    rw [predCorrect_eq_true_iff, correctPrediction_eq_true_iff]
  rw [predAccuracy_def, accuracy_def, NodeDatabase.testables_def, hcnt]

/-- A predictor `pred` is neighbor-supported if every label it predicts at a test node is carried
by at least one cited trainer neighbor of that node. -/
def IsNeighborSupported (db : NodeDatabase Node Label Term) (pred : Node → Option Label) : Prop :=
  ∀ n f y, f ∈ db.testerFacts → f.id = n → pred n = some y →
    ∃ m ∈ f.neighbors, ∃ fm ∈ db.trainerFacts, fm.id = m ∧ fm.label = y
lemma isNeighborSupported_def (db : NodeDatabase Node Label Term)
    (pred : Node → Option Label) : IsNeighborSupported db pred =
      (∀ n f y, f ∈ db.testerFacts → f.id = n → pred n = some y →
        ∃ m ∈ f.neighbors, ∃ fm ∈ db.trainerFacts, fm.id = m ∧ fm.label = y) := rfl

/-- Pure neighbor-only upper limit (`network_limits/0`): any neighbor-supported predictor achieves
accuracy at most `db.networkGuessableRatio`. -/
theorem predAccuracy_le_networkGuessableRatio [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {pred : Node → Option Label}
    (hsupp : IsNeighborSupported db pred) : predAccuracy db pred ≤ db.networkGuessableRatio := by
  rw [predAccuracy_def, NodeDatabase.networkGuessableRatio_def]; split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [predCorrectCount_def, NodeDatabase.networkGuessables_def]
    refine length_filter_le_of_imp fun f hf hcorr => ?_
    rcases predCorrect_eq_true_iff.mp hcorr with ⟨g, hg, _, hpred⟩
    rcases (db.findFact?_eq_some_iff).mp hg with ⟨hgdb, hgid⟩
    have hf_db := ((db.mem_testerFacts_iff).mp hf).1
    have hfg := db.eq_of_mem_of_id_eq hgdb hf_db hgid; subst hfg
    rcases hsupp g.id g g.label hf rfl hpred with ⟨m, hm, fm, hfm, hmid, hlab⟩
    exact (isNetworkGuessableFact_eq_true_iff hf_db).mpr
      ((db.networkGuessable_iff_exists_facts).mpr ⟨g, hf, rfl, m, hm, fm, hfm, hmid, hlab⟩)

/-- An oracle neighbor-picking rule: whenever a test node has a trainer neighbor matching its true
label, it outputs that neighbor's label; otherwise `none`. -/
def oracleNeighborPred [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (n : Node) : Option Label :=
  match db.findFact? n with
  | some f => if isNetworkGuessableFact db f then some f.label else none
  | none => none
lemma oracleNeighborPred_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (n : Node) : oracleNeighborPred db n =
      match db.findFact? n with
      | some f => if isNetworkGuessableFact db f then some f.label else none
      | none => none := rfl

/-- `oracleNeighborPred` is neighbor-supported. -/
theorem oracleNeighborPred_isNeighborSupported [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) : IsNeighborSupported db (oracleNeighborPred db) := by
  intro n f y hf hid hpred
  have hfdb := ((db.mem_testerFacts_iff).mp hf).1
  have hfind := (db.findFact?_eq_some_iff).mpr ⟨hfdb, hid⟩
  rw [oracleNeighborPred_def, hfind] at hpred; dsimp only at hpred
  split_ifs at hpred with hng
  injection hpred with hy
  rcases (db.networkGuessable_iff_exists_facts).mp
    ((isNetworkGuessableFact_eq_true_iff hfdb).mp hng) with
    ⟨g, hg, hgid, m, hm, fm, hfm, hmid, hlab⟩
  have hfg := db.eq_of_mem_of_id_eq ((db.mem_testerFacts_iff).mp hg).1 hfdb hgid; subst hfg
  exact ⟨m, hm, fm, hfm, hmid, hlab.trans hy⟩

/-- Exact tightness: `oracleNeighborPred` achieves accuracy equal to `db.networkGuessableRatio`,
so `networkGuessableRatio` is the sharp upper bound over all neighbor-supported predictors. -/
theorem predAccuracy_oracleNeighborPred_eq_networkGuessableRatio
    [DecidableEq Node] [DecidableEq Label] (db : NodeDatabase Node Label Term) :
    predAccuracy db (oracleNeighborPred db) = db.networkGuessableRatio := by
  have hcnt : predCorrectCount db (oracleNeighborPred db) = db.networkGuessables := by
    rw [predCorrectCount_def, NodeDatabase.networkGuessables_def]; congr 1
    refine List.filter_congr fun f hf => ?_
    have hfdb := ((db.mem_testerFacts_iff).mp hf).1
    have hfsp := ((db.mem_testerFacts_iff).mp hf).2
    have hfind := (db.findFact?_eq_some_iff).mpr ⟨hfdb, rfl⟩
    rw [predCorrect_def, oracleNeighborPred_def, hfind]; dsimp only
    cases hng : isNetworkGuessableFact db f with
    | false => simp
    | true => simp [hfsp]
  rw [predAccuracy_def, NodeDatabase.networkGuessableRatio_def, hcnt]

/-- Any test node correctly classified by `inferredLabel?` via the neighbor-voting branch must
be `networkGuessable`. -/
theorem inferredLabel?_neighbor_correct_imp_networkGuessable [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (hk : cfg.neighborKind ≠ .none) (hne : neighborCandidates db cfg sim f ≠ [])
    (hinf : inferredLabel? db cfg sim n = some f.label) : db.networkGuessable n := by
  cases hfc : mostFreqClass? db with
  | none => rw [inferredLabel?_def, hfind, hfc] at hinf; simp at hinf
  | some fc =>
    rw [inferredLabel?_eq_vote_neighbor hfind hte hfc hk hne] at hinf
    rcases List.mem_map.mp (voteForBestLabel_mem hinf) with ⟨p, hp, hfst⟩
    rcases mem_neighborCandidates_exists_fact hp with ⟨fm, hfm, rfl⟩; dsimp only at hfst
    rcases mem_qualifyingNeighborFacts_spec hfm with ⟨htr, hneigh, _, _⟩
    rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hfdb, hfid⟩
    exact (db.networkGuessable_iff_exists_facts).mpr
      ⟨f, (db.mem_testerFacts_iff).mpr ⟨hfdb, hte⟩, hfid, fm.id, hneigh, fm, htr, rfl, hfst⟩

/-- Test facts correctly classified via the neighbor-voting branch of `inferredLabel?`. -/
noncomputable def neighborStageCorrectCount [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) : ℕ :=
  (db.testerFacts.filter fun f => correctPrediction db cfg sim f.id &&
    decide (cfg.neighborKind ≠ .none ∧ neighborCandidates db cfg sim f ≠ [])).length
lemma neighborStageCorrectCount_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    neighborStageCorrectCount db cfg sim = (db.testerFacts.filter fun f =>
      correctPrediction db cfg sim f.id &&
        decide (cfg.neighborKind ≠ .none ∧ neighborCandidates db cfg sim f ≠ [])).length := rfl

/-- Test facts correctly classified outside the neighbor branch (peer or default-class fallback).
-/
noncomputable def nonNeighborCorrectCount [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) : ℕ :=
  (db.testerFacts.filter fun f => correctPrediction db cfg sim f.id &&
    decide (cfg.neighborKind = .none ∨ neighborCandidates db cfg sim f = [])).length
lemma nonNeighborCorrectCount_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    nonNeighborCorrectCount db cfg sim = (db.testerFacts.filter fun f =>
      correctPrediction db cfg sim f.id &&
        decide (cfg.neighborKind = .none ∨ neighborCandidates db cfg sim f = [])).length := rfl

/-- Share of test nodes correctly predicted purely by the neighbor-voting stage of `inferredLabel?`.
-/
noncomputable def neighborStageAccuracy [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) : ℝ :=
  if db.testables = 0 then 0 else (neighborStageCorrectCount db cfg sim : ℝ) / (db.testables : ℝ)
lemma neighborStageAccuracy_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    neighborStageAccuracy db cfg sim = if db.testables = 0 then 0
      else (neighborStageCorrectCount db cfg sim : ℝ) / (db.testables : ℝ) := rfl

/-- Share of test nodes correctly predicted by peer or default fallback rather than neighbors. -/
noncomputable def nonNeighborCorrectRatio [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) : ℝ :=
  if db.testables = 0 then 0 else (nonNeighborCorrectCount db cfg sim : ℝ) / (db.testables : ℝ)
lemma nonNeighborCorrectRatio_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    nonNeighborCorrectRatio db cfg sim = if db.testables = 0 then 0
      else (nonNeighborCorrectCount db cfg sim : ℝ) / (db.testables : ℝ) := rfl

private theorem length_filter_split {α : Type*} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).length =
      (xs.filter fun x => p x && q x).length + (xs.filter fun x => p x && !q x).length
  | [] => by simp
  | x :: xs => by
    have ih := length_filter_split p q xs
    simp only [List.filter_cons]; cases p x <;> cases q x <;> simp <;> omega

/-- The neighbor-stage accuracy of `inferredLabel?` is bounded above by `networkGuessableRatio`.
-/
theorem neighborStageAccuracy_le_networkGuessableRatio [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    neighborStageAccuracy db cfg sim ≤ db.networkGuessableRatio := by
  rw [neighborStageAccuracy_def, NodeDatabase.networkGuessableRatio_def]; split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [neighborStageCorrectCount_def, NodeDatabase.networkGuessables_def]
    refine length_filter_le_of_imp fun f hf hcond => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases correctPrediction_eq_true_iff.mp hcond.1 with ⟨g, hg, hsp, hinf⟩
    have hfdb := ((db.mem_testerFacts_iff).mp hf).1
    rcases (db.findFact?_eq_some_iff).mp hg with ⟨hgdb, hgid⟩
    have hfg := db.eq_of_mem_of_id_eq hgdb hfdb hgid; subst hfg
    exact (isNetworkGuessableFact_eq_true_iff hfdb).mpr
      (inferredLabel?_neighbor_correct_imp_networkGuessable hg hsp hcond.2.1 hcond.2.2 hinf)

/-- Exact accuracy decomposition: `accuracy db cfg sim` is bounded by the graph-structure limit
`networkGuessableRatio db` plus the share of nodes rescued by peer or default fallback. -/
theorem accuracy_le_networkGuessableRatio_add_nonNeighbor [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    accuracy db cfg sim ≤ db.networkGuessableRatio + nonNeighborCorrectRatio db cfg sim := by
  have hsplit : testCorrectCount db cfg sim =
      neighborStageCorrectCount db cfg sim + nonNeighborCorrectCount db cfg sim := by
    rw [testCorrectCount_def, neighborStageCorrectCount_def, nonNeighborCorrectCount_def]
    have hq : ∀ f : NodeFact Node Label Term,
        (!decide (cfg.neighborKind ≠ .none ∧ neighborCandidates db cfg sim f ≠ [])) =
          decide (cfg.neighborKind = .none ∨ neighborCandidates db cfg sim f = []) := fun f => by
      by_cases hk : cfg.neighborKind = .none <;> by_cases hnc : neighborCandidates db cfg sim f = []
        <;> simp [hk, hnc]
    simpa [hq] using length_filter_split (fun f => correctPrediction db cfg sim f.id)
      (fun f => decide (cfg.neighborKind ≠ .none ∧ neighborCandidates db cfg sim f ≠ []))
      db.testerFacts
  have hadd : accuracy db cfg sim =
      neighborStageAccuracy db cfg sim + nonNeighborCorrectRatio db cfg sim := by
    rw [accuracy_def, neighborStageAccuracy_def, nonNeighborCorrectRatio_def,
      ← NodeDatabase.testables_def]
    split_ifs with hzero
    · norm_num
    · rw [hsplit, Nat.cast_add, add_div]
  rw [hadd]; linarith [neighborStageAccuracy_le_networkGuessableRatio db cfg sim]

/-- When no test node is correctly guessed by peer or default fallback, `inferredLabel?` cannot
exceed `db.networkGuessableRatio`. -/
theorem accuracy_le_networkGuessableRatio_of_no_nonNeighbor_correct
    [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    (hnone : ∀ f ∈ db.testerFacts,
      (cfg.neighborKind = .none ∨ neighborCandidates db cfg sim f = []) →
      inferredLabel? db cfg sim f.id ≠ some f.label) :
    accuracy db cfg sim ≤ db.networkGuessableRatio := by
  have hzero : nonNeighborCorrectCount db cfg sim = 0 := by
    rw [nonNeighborCorrectCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro f hf hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases correctPrediction_eq_true_iff.mp hcond.1 with ⟨g, hg, _, hinf⟩
    have hfdb := ((db.mem_testerFacts_iff).mp hf).1
    rcases (db.findFact?_eq_some_iff).mp hg with ⟨hgdb, hgid⟩
    have hfg := db.eq_of_mem_of_id_eq hgdb hfdb hgid; subst hfg
    exact hnone g hf hcond.2 hinf
  have hratio : nonNeighborCorrectRatio db cfg sim = 0 := by
    rw [nonNeighborCorrectRatio_def, hzero]; split_ifs <;> simp
  linarith [accuracy_le_networkGuessableRatio_add_nonNeighbor db cfg sim]

/-- On `sampleDb` from `Inference.lean`, only test node `5` has a label-matching trainer neighbor
(`3`), so `networkGuessableRatio sampleDb = 1 / 3`. -/
theorem sampleDb_networkGuessableRatio : sampleDb.networkGuessableRatio = (1 : ℝ) / 3 := by
  have hte : sampleDb.testerFacts =
      [⟨5, .te, 1, 20, [6, 3]⟩, ⟨6, .te, 0, 10, [5]⟩, ⟨7, .te, 1, 88, []⟩] := by decide
  have hcnt : sampleDb.networkGuessables = 1 := by
    rw [NodeDatabase.networkGuessables_def, hte]
    have h5 : isNetworkGuessableFact sampleDb ⟨5, .te, 1, 20, [6, 3]⟩ = true := by decide
    have h6 : isNetworkGuessableFact sampleDb ⟨6, .te, 0, 10, [5]⟩ = false := by decide
    have h7 : isNetworkGuessableFact sampleDb ⟨7, .te, 1, 88, []⟩ = false := by decide
    simp [h5, h6, h7]
  have htot : sampleDb.testables = 3 := by decide
  rw [NodeDatabase.networkGuessableRatio_eq_div (by omega), hcnt, htot]; norm_num

end NetworkStructureLimits

section ContentThresholdLimits
variable {Node Label Term : Type*}

/-- A test node `n` is content-threshold reachable from candidate pool `pool` under similarity
`sim` and threshold `minSim` if `pool` contains another node `m ≠ n` with similarity `≥ minSim`.
-/
def contentPoolReachable [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (pool : Finset Node) (sim : Term → Term → ℝ) (minSim : ℝ) (n : Node) : Prop :=
  ∃ fn fm, db.findFact? n = some fn ∧ isTesterSplit fn.split = true ∧
    fm ∈ db.facts ∧ fm.id ∈ pool ∧ fm.id ≠ n ∧ minSim ≤ sim fn.textTerm fm.textTerm
lemma contentPoolReachable_def [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (pool : Finset Node) (sim : Term → Term → ℝ) (minSim : ℝ) (n : Node) :
    contentPoolReachable db pool sim minSim n = (∃ fn fm, db.findFact? n = some fn ∧
      isTesterSplit fn.split = true ∧ fm ∈ db.facts ∧ fm.id ∈ pool ∧ fm.id ≠ n ∧
      minSim ≤ sim fn.textTerm fm.textTerm) := rfl

/-- Content-threshold reachability restricted to algorithmic trainer peers (`db.trainerNodes`). -/
abbrev contentTrainerThresholdReachable [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (sim : Term → Term → ℝ) (minSim : ℝ) (n : Node) : Prop :=
  contentPoolReachable db db.trainerNodes sim minSim n

/-- Content-threshold reachability over all other nodes in the database (`db.nodeIds`). -/
abbrev contentPeerThresholdReachable [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (sim : Term → Term → ℝ) (minSim : ℝ) (n : Node) : Prop :=
  contentPoolReachable db db.nodeIds sim minSim n

/-- Alias for full-database content-threshold guessability (`contentPeerThresholdReachable`). -/
abbrev contentThresholdGuessable [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (sim : Term → Term → ℝ) (minSim : ℝ) (n : Node) : Prop :=
  contentPeerThresholdReachable db sim minSim n

theorem contentPoolReachable_mono_pool [DecidableEq Node] {db : NodeDatabase Node Label Term}
    {pool₁ pool₂ : Finset Node} (hsub : pool₁ ⊆ pool₂) {sim : Term → Term → ℝ} {minSim : ℝ}
    {n : Node} (h : contentPoolReachable db pool₁ sim minSim n) :
    contentPoolReachable db pool₂ sim minSim n := by
  rcases h with ⟨fn, fm, hfn, hsp, hfmdb, hmem, hne, hsim⟩
  exact ⟨fn, fm, hfn, hsp, hfmdb, hsub hmem, hne, hsim⟩

theorem contentPoolReachable_antitone [DecidableEq Node] {db : NodeDatabase Node Label Term}
    {pool : Finset Node} {sim : Term → Term → ℝ} {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) {n : Node}
    (h : contentPoolReachable db pool sim θ₂ n) : contentPoolReachable db pool sim θ₁ n := by
  rcases h with ⟨fn, fm, hfn, hsp, hfmdb, hmem, hne, hsim⟩
  exact ⟨fn, fm, hfn, hsp, hfmdb, hmem, hne, le_trans hle hsim⟩

/-- Boolean indicator of `contentPoolReachable` on a node fact `f`. -/
noncomputable def isContentPoolReachable [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) (f : NodeFact Node Label Term) : Bool := by
  classical
  exact isTesterSplit f.split && db.facts.any fun fm =>
    decide (fm.id ∈ pool) && decide (fm.id ≠ f.id) && decide (minSim ≤ sim f.textTerm fm.textTerm)
lemma isContentPoolReachable_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) (f : NodeFact Node Label Term) :
    isContentPoolReachable db pool sim minSim f = (by
      classical exact isTesterSplit f.split && db.facts.any (fun fm =>
        decide (fm.id ∈ pool) && decide (fm.id ≠ f.id) &&
          decide (minSim ≤ sim f.textTerm fm.textTerm))) := rfl

theorem isContentPoolReachable_eq_true_iff [DecidableEq Node]
    {db : NodeDatabase Node Label Term} {pool : Finset Node}
    {sim : Term → Term → ℝ} {minSim : ℝ} {f : NodeFact Node Label Term} (hf : f ∈ db.facts) :
    isContentPoolReachable db pool sim minSim f = true ↔
      contentPoolReachable db pool sim minSim f.id := by
  classical
  rw [isContentPoolReachable_def, Bool.and_eq_true, List.any_eq_true, contentPoolReachable_def]
  constructor
  · rintro ⟨hsp, fm, hfmdb, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨f, fm, (db.findFact?_eq_some_iff).mpr ⟨hf, rfl⟩, hsp, hfmdb,
      hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨fn, fm, hfn, hsp, hfmdb, hmem, hne, hsim⟩
    rcases (db.findFact?_eq_some_iff).mp hfn with ⟨hfndb, hfnid⟩
    have heq := db.eq_of_mem_of_id_eq hf hfndb hfnid.symm; subst heq
    exact ⟨hsp, fm, hfmdb, by simp [hmem, hne, hsim]⟩

/-- Number of test nodes with a content-similar peer above `minSim` in `pool`. -/
noncomputable def contentThresholdCount [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) : ℕ :=
  (db.testerFacts.filter fun f => isContentPoolReachable db pool sim minSim f).length
lemma contentThresholdCount_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) : contentThresholdCount db pool sim minSim =
      (db.testerFacts.filter fun f => isContentPoolReachable db pool sim minSim f).length := rfl

/-- Fraction of test nodes with a content-similar peer above `minSim` in `pool`, guarded to `0`
when empty. -/
noncomputable def contentThresholdRatio [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) : ℝ :=
  if db.testables = 0 then 0
  else (contentThresholdCount db pool sim minSim : ℝ) / (db.testables : ℝ)
lemma contentThresholdRatio_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) : contentThresholdRatio db pool sim minSim =
      if db.testables = 0 then 0
      else (contentThresholdCount db pool sim minSim : ℝ) / (db.testables : ℝ) := rfl

/-- Share of test nodes reaching an algorithmic trainer peer above `minSim`. -/
noncomputable abbrev contentTrainerThresholdRatio [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (sim : Term → Term → ℝ) (minSim : ℝ) : ℝ :=
  contentThresholdRatio db db.trainerNodes sim minSim

/-- Share of test nodes reaching any other database node above `minSim`. -/
noncomputable abbrev contentPeerThresholdRatio [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (sim : Term → Term → ℝ) (minSim : ℝ) : ℝ :=
  contentThresholdRatio db db.nodeIds sim minSim

theorem contentThresholdCount_le_testables [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) (minSim : ℝ) :
    contentThresholdCount db pool sim minSim ≤ db.testables := by
  rw [contentThresholdCount_def, NodeDatabase.testables_eq_length_testerFacts]
  exact List.length_filter_le _ _
theorem contentThresholdRatio_nonneg [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (pool : Finset Node) (sim : Term → Term → ℝ) (minSim : ℝ) :
    0 ≤ contentThresholdRatio db pool sim minSim := by
  rw [contentThresholdRatio_def]; split_ifs <;> [exact le_rfl; positivity]
theorem contentThresholdRatio_le_one [DecidableEq Node] (db : NodeDatabase Node Label Term)
    (pool : Finset Node) (sim : Term → Term → ℝ) (minSim : ℝ) :
    contentThresholdRatio db pool sim minSim ≤ 1 := by
  rw [contentThresholdRatio_def]; split_ifs with hzero
  · norm_num
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))).mpr
      (Nat.cast_le.mpr (contentThresholdCount_le_testables db pool sim minSim))

theorem contentThresholdRatio_mono_pool [DecidableEq Node]
    (db : NodeDatabase Node Label Term) {pool₁ pool₂ : Finset Node} (hsub : pool₁ ⊆ pool₂)
    (sim : Term → Term → ℝ) (minSim : ℝ) :
    contentThresholdRatio db pool₁ sim minSim ≤ contentThresholdRatio db pool₂ sim minSim := by
  rw [contentThresholdRatio_def, contentThresholdRatio_def]; split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [contentThresholdCount_def, contentThresholdCount_def]
    refine length_filter_le_of_imp fun f hf h1 => ?_
    have hfdb := ((db.mem_testerFacts_iff).mp hf).1
    exact (isContentPoolReachable_eq_true_iff hfdb).mpr
      (contentPoolReachable_mono_pool hsub ((isContentPoolReachable_eq_true_iff hfdb).mp h1))

theorem contentTrainerThresholdRatio_le_contentPeerThresholdRatio [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (sim : Term → Term → ℝ) (minSim : ℝ) :
    contentTrainerThresholdRatio db sim minSim ≤ contentPeerThresholdRatio db sim minSim :=
  contentThresholdRatio_mono_pool db db.trainerNodes_subset_nodeIds sim minSim

/-- Antitonicity in the similarity threshold: raising `minSim` can only reduce
`contentThresholdRatio`. -/
theorem contentThresholdRatio_antitone [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (pool : Finset Node)
    (sim : Term → Term → ℝ) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) :
    contentThresholdRatio db pool sim θ₂ ≤ contentThresholdRatio db pool sim θ₁ := by
  rw [contentThresholdRatio_def, contentThresholdRatio_def]; split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [contentThresholdCount_def, contentThresholdCount_def]
    refine length_filter_le_of_imp fun f hf h2 => ?_
    have hfdb := ((db.mem_testerFacts_iff).mp hf).1
    exact (isContentPoolReachable_eq_true_iff hfdb).mpr
      (contentPoolReachable_antitone hle ((isContentPoolReachable_eq_true_iff hfdb).mp h2))

/-- Whenever `peerCandidates` is non-empty at test node `n`, `n` is content-threshold reachable
from `db.trainerNodes` at `cfg.minSimilarity`. -/
theorem peerCandidates_nonempty_imp_contentTrainerThresholdReachable
    [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (hne : peerCandidates db cfg sim f ≠ []) :
    contentTrainerThresholdReachable db sim cfg.minSimilarity n := by
  classical
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
  rw [peerCandidates_def, List.mem_filterMap] at hp
  rcases hp with ⟨fp, hfp_sel, hmatch⟩; dsimp only at hmatch; split_ifs at hmatch with hcond
  have hfp_tr := mem_selectDiversePeers_trainer hfp_sel
  rcases (db.mem_trainerFacts_iff).mp hfp_tr with ⟨hfmdb, hfmsp⟩
  have hfp_node : fp.id ∈ db.trainerNodes := (db.mem_trainerNodes_iff).mpr ⟨fp, hfmdb, rfl, hfmsp⟩
  rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hfdb, hfid⟩
  have hn_te : n ∈ db.testerNodes := (db.mem_testerNodes_iff).mpr ⟨f, hfdb, hfid, hte⟩
  have hne_id : fp.id ≠ n := fun heq =>
    Finset.disjoint_left.mp db.disjoint_trainerNodes_testerNodes hfp_node (heq ▸ hn_te)
  exact ⟨f, fp, hfind, hte, hfmdb, hfp_node, hne_id, hcond.2⟩

/-- A minimal citation database where test node `3` matches training peer `0` of its true label
`0`, yet two false-positive peers (`1`, `2`) of label `1` also match with equal similarity `1`. -/
def dilutionDb : NodeDatabase (Fin 4) (Fin 2) ℕ where
  facts := [ ⟨0, .tr, 0, 1, []⟩, ⟨1, .tr, 1, 1, []⟩, ⟨2, .tr, 1, 1, []⟩, ⟨3, .te, 0, 1, []⟩ ]
  nodupIds := by decide

/-- False-positive vote dilution: every test node reaches a same-content peer (`ratio = 1`), yet
content-only inference achieves `accuracy = 0 < 1`. -/
theorem dilutionDb_accuracy_lt_contentThresholdRatio :
    let cfg : InferenceConfig := ⟨10, 4, .none, 0.5⟩
    let sim : ℕ → ℕ → ℝ := fun a b => if a = b then 1 else 0
    contentTrainerThresholdRatio dilutionDb sim 0.5 = 1 ∧
      contentPeerThresholdRatio dilutionDb sim 0.5 = 1 ∧ accuracy dilutionDb cfg sim = 0 ∧
      accuracy dilutionDb cfg sim < contentTrainerThresholdRatio dilutionDb sim 0.5 := by
  intro cfg sim
  have hf3 : dilutionDb.findFact? 3 = some ⟨3, .te, 0, 1, []⟩ := by decide
  have hte : dilutionDb.testerFacts = [⟨3, .te, 0, 1, []⟩] := by decide
  have hcard : dilutionDb.testables = 1 := by decide
  have hreach : contentTrainerThresholdReachable dilutionDb sim 0.5 3 := by
    refine ⟨⟨3, .te, 0, 1, []⟩, ⟨0, .tr, 0, 1, []⟩, hf3, rfl, by decide, by decide, by decide, ?_⟩
    simp only [sim, ↓reduceIte]; norm_num
  have hbool : isContentPoolReachable dilutionDb dilutionDb.trainerNodes sim 0.5
      ⟨3, .te, 0, 1, []⟩ = true := (isContentPoolReachable_eq_true_iff (by decide)).mpr hreach
  have htr_ratio : contentTrainerThresholdRatio dilutionDb sim 0.5 = 1 := by
    rw [contentTrainerThresholdRatio, contentThresholdRatio_def,
      ite_eq_right_iff.mpr (by rw [hcard]; norm_num), contentThresholdCount_def, hte]
    simp [hbool, hcard]
  have hpeer_ratio : contentPeerThresholdRatio dilutionDb sim 0.5 = 1 :=
    le_antisymm (contentThresholdRatio_le_one _ _ _ _)
      (htr_ratio ▸ contentTrainerThresholdRatio_le_contentPeerThresholdRatio dilutionDb sim 0.5)
  have hfreq : mostFreqClass? dilutionDb = some 1 := mostFreq_fin2_eq (by decide) (by decide)
  have hpeers : selectDiversePeers dilutionDb 4 =
      [⟨0, .tr, 0, 1, []⟩, ⟨1, .tr, 1, 1, []⟩, ⟨2, .tr, 1, 1, []⟩] := by decide
  have hkeep : ∀ y : Fin 2, (if (0 : ℝ) < sim 1 1 ∧ cfg.minSimilarity ≤ sim 1 1 then
      some (y, sim 1 1) else none) = some (y, 1) := fun y => by
    split_ifs with h
    · simp [sim]
    · exfalso; apply h; simp only [sim, ↓reduceIte, cfg]; norm_num
  have hpc : peerCandidates dilutionDb cfg sim ⟨3, .te, 0, 1, []⟩ =
      [(0, 1), (1, 1), (1, 1)] := by
    classical rw [peerCandidates_def]; change (selectDiversePeers dilutionDb 4).filterMap _ = _
    rw [hpeers]; simp only [List.filterMap_cons, List.filterMap_nil, hkeep]
  have hinf : inferredLabel? dilutionDb cfg sim 3 = some 1 := by
    rw [inferredLabel?_neighborKind_none rfl hf3 rfl hfreq, hpc, ite_eq_left_iff.mpr (by simp)]
    refine vote_fin2_eq (by simp) ?_
    rw [labelTotalWeight_def, labelTotalWeight_def]; norm_num
  have hcorr : correctPrediction dilutionDb cfg sim 3 = false :=
    correctPrediction_eq_false_of_ne hf3 (by rw [hinf]; simp)
  have hacc : accuracy dilutionDb cfg sim = 0 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr]; rfl
  exact ⟨htr_ratio, hpeer_ratio, hacc, by linarith⟩

/-- A minimal witness illustrating `maxPeerNodes` truncation: at budget `1`, `selectDiversePeers`
picks only the non-matching class-`0` fact (`0`) and misses matching class-`0` facts (`1`, `2`).
-/
def peerCapDb : NodeDatabase (Fin 5) (Fin 2) ℕ where
  facts := [ ⟨0, .tr, 0, 99, []⟩, ⟨1, .tr, 0, 2, []⟩, ⟨2, .tr, 0, 2, []⟩,
    ⟨3, .tr, 1, 2, []⟩, ⟨4, .te, 0, 2, []⟩ ]
  nodupIds := by decide

/-- At `maxPeerNodes = 1`, `peerCapDb` has `contentTrainerThresholdRatio = 1` yet `accuracy = 0`,
while raising `maxPeerNodes` to `3` increases `accuracy` to `1`. -/
theorem peerCapDb_accuracy_improves :
    let cfg1 : InferenceConfig := ⟨10, 1, .none, 1⟩
    let cfg3 : InferenceConfig := ⟨10, 3, .none, 1⟩
    let sim : ℕ → ℕ → ℝ := fun a b => if a = b then 1 else 0
    contentTrainerThresholdRatio peerCapDb sim 1 = 1 ∧ accuracy peerCapDb cfg1 sim = 0 ∧
      accuracy peerCapDb cfg3 sim = 1 ∧
      accuracy peerCapDb cfg1 sim < accuracy peerCapDb cfg3 sim := by
  intro cfg1 cfg3 sim
  have hf4 : peerCapDb.findFact? 4 = some ⟨4, .te, 0, 2, []⟩ := by decide
  have hte : peerCapDb.testerFacts = [⟨4, .te, 0, 2, []⟩] := by decide
  have hcard : peerCapDb.testables = 1 := by decide
  have hreach : contentTrainerThresholdReachable peerCapDb sim 1 4 := by
    refine ⟨⟨4, .te, 0, 2, []⟩, ⟨1, .tr, 0, 2, []⟩, hf4, rfl, by decide, by decide, by decide, ?_⟩
    simp [sim]
  have hbool : isContentPoolReachable peerCapDb peerCapDb.trainerNodes sim 1
      ⟨4, .te, 0, 2, []⟩ = true := (isContentPoolReachable_eq_true_iff (by decide)).mpr hreach
  have hratio : contentTrainerThresholdRatio peerCapDb sim 1 = 1 := by
    rw [contentTrainerThresholdRatio, contentThresholdRatio_def,
      ite_eq_right_iff.mpr (by rw [hcard]; norm_num), contentThresholdCount_def, hte]
    simp [hbool, hcard]
  have hfreq : mostFreqClass? peerCapDb = some 0 := mostFreq_fin2_eq (by decide) (by decide)
  have hp1 : selectDiversePeers peerCapDb 1 =
      [⟨0, .tr, 0, 99, []⟩, ⟨3, .tr, 1, 2, []⟩] := by decide
  have hp3 : selectDiversePeers peerCapDb 3 =
      [⟨0, .tr, 0, 99, []⟩, ⟨1, .tr, 0, 2, []⟩, ⟨2, .tr, 0, 2, []⟩, ⟨3, .tr, 1, 2, []⟩] := by
    decide
  have h0 : ∀ y : Fin 2, (if (0 : ℝ) < sim 2 99 ∧ (1 : ℝ) ≤ sim 2 99 then
      some (y, sim 2 99) else none) = none := fun y => by simp [sim]
  have h2 : ∀ y : Fin 2, (if (0 : ℝ) < sim 2 2 ∧ (1 : ℝ) ≤ sim 2 2 then
      some (y, sim 2 2) else none) = some (y, 1) := fun y => by simp [sim]
  have hpc1 : peerCandidates peerCapDb cfg1 sim ⟨4, .te, 0, 2, []⟩ = [(1, 1)] := by
    classical rw [peerCandidates_def]; change (selectDiversePeers peerCapDb 1).filterMap _ = _
    rw [hp1]; simp only [List.filterMap_cons, List.filterMap_nil, cfg1, h0, h2]
  have hpc3 : peerCandidates peerCapDb cfg3 sim ⟨4, .te, 0, 2, []⟩ =
      [(0, 1), (0, 1), (1, 1)] := by
    classical rw [peerCandidates_def]; change (selectDiversePeers peerCapDb 3).filterMap _ = _
    rw [hp3]; simp only [List.filterMap_cons, List.filterMap_nil, cfg3, h0, h2]
  have hinf1 : inferredLabel? peerCapDb cfg1 sim 4 = some 1 := by
    rw [inferredLabel?_neighborKind_none rfl hf4 rfl hfreq, hpc1]; simp [voteForBestLabel_singleton]
  have hinf3 : inferredLabel? peerCapDb cfg3 sim 4 = some 0 := by
    rw [inferredLabel?_neighborKind_none rfl hf4 rfl hfreq, hpc3, ite_eq_left_iff.mpr (by simp)]
    refine vote_fin2_eq (by simp) ?_
    rw [labelTotalWeight_def, labelTotalWeight_def]; norm_num
  have hcorr1 : correctPrediction peerCapDb cfg1 sim 4 = false :=
    correctPrediction_eq_false_of_ne hf4 (by rw [hinf1]; simp)
  have hcorr3 : correctPrediction peerCapDb cfg3 sim 4 = true :=
    correctPrediction_eq_true_iff.mpr ⟨⟨4, .te, 0, 2, []⟩, hf4, rfl, hinf3⟩
  have hacc1 : accuracy peerCapDb cfg1 sim = 0 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr1]; rfl
  have hacc3 : accuracy peerCapDb cfg3 sim = 1 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr3]; rfl
  exact ⟨hratio, hacc1, hacc3, by linarith⟩

end ContentThresholdLimits

section DiscussionAndTwoHopDilution
variable {Node Label Term : Type*}

/-- Second-hop qualifying trainer neighbors reached through 1-hop qualifying trainer neighbors,
with vote weights dampened by `damp`. -/
noncomputable def twoHopQualifyingNeighbors [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (f : NodeFact Node Label Term) : List (Label × ℝ) := by
  classical
  exact (qualifyingNeighborFacts db cfg sim f).flatMap fun fm =>
    fm.neighbors.filterMap fun m₂ => match db.findFact? m₂ with
      | some fm₂ =>
        let w := sim f.textTerm fm₂.textTerm
        if isTrainerSplit fm₂.split = true ∧ 0 < w ∧ cfg.minSimilarity ≤ w then
          some (fm₂.label, damp * w)
        else none
      | none => none
lemma twoHopQualifyingNeighbors_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (f : NodeFact Node Label Term) :
    twoHopQualifyingNeighbors db cfg sim damp f = (by
      classical exact (qualifyingNeighborFacts db cfg sim f).flatMap fun fm =>
        fm.neighbors.filterMap fun m₂ => match db.findFact? m₂ with
          | some fm₂ =>
            let w := sim f.textTerm fm₂.textTerm
            if isTrainerSplit fm₂.split = true ∧ 0 < w ∧ cfg.minSimilarity ≤ w then
              some (fm₂.label, damp * w)
            else none
          | none => none) := rfl

/-- Neighbor candidates augmented with dampened two-hop votes. -/
noncomputable def twoHopNeighborCandidates [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (f : NodeFact Node Label Term) : List (Label × ℝ) :=
  let combined := qualifyingNeighbors db cfg sim f ++ twoHopQualifyingNeighbors db cfg sim damp f
  match cfg.neighborKind with
  | .none => [] | .any => combined.take cfg.maxNeighborNodes
  | .diverse => (dedupByKey combined).take cfg.maxNeighborNodes
lemma twoHopNeighborCandidates_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (f : NodeFact Node Label Term) :
    twoHopNeighborCandidates db cfg sim damp f =
      let combined := qualifyingNeighbors db cfg sim f ++
        twoHopQualifyingNeighbors db cfg sim damp f
      match cfg.neighborKind with
      | .none => [] | .any => combined.take cfg.maxNeighborNodes
      | .diverse => (dedupByKey combined).take cfg.maxNeighborNodes := rfl

/-- Two-hop variant of `inferredLabel?` replacing 1-hop `neighborCandidates` with
`twoHopNeighborCandidates`. -/
noncomputable def twoHopInferredLabel? [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (n : Node) : Option Label :=
  match db.findFact? n, mostFreqClass? db with
  | some f, some freqClass =>
    if isTesterSplit f.split then
      let neigh := twoHopNeighborCandidates db cfg sim damp f
      let peers := peerCandidates db cfg sim f
      let votes := if cfg.neighborKind ≠ NeighborKind.none ∧ ¬ neigh.isEmpty then neigh
        else if ¬ peers.isEmpty then peers else [(freqClass, 1)]
      voteForBestLabel votes
    else none
  | _, _ => none
lemma twoHopInferredLabel?_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (n : Node) :
    twoHopInferredLabel? db cfg sim damp n = match db.findFact? n, mostFreqClass? db with
      | some f, some freqClass =>
        if isTesterSplit f.split then
          let neigh := twoHopNeighborCandidates db cfg sim damp f
          let peers := peerCandidates db cfg sim f
          let votes := if cfg.neighborKind ≠ NeighborKind.none ∧ ¬ neigh.isEmpty then neigh
            else if ¬ peers.isEmpty then peers else [(freqClass, 1)]
          voteForBestLabel votes
        else none
      | _, _ => none := rfl

/-- Correctness indicator for `twoHopInferredLabel?`. -/
noncomputable def twoHopCorrectPrediction [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (n : Node) : Bool :=
  match db.findFact? n, twoHopInferredLabel? db cfg sim damp n with
  | some f, some y => isTesterSplit f.split && decide (f.label = y) | _, _ => false
lemma twoHopCorrectPrediction_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) (n : Node) :
    twoHopCorrectPrediction db cfg sim damp n =
      match db.findFact? n, twoHopInferredLabel? db cfg sim damp n with
      | some f, some y => isTesterSplit f.split && decide (f.label = y) | _, _ => false := rfl

/-- Test accuracy of two-hop dampened label inference, guarded to `0` when empty. -/
noncomputable def twoHopAccuracy [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) : ℝ :=
  if db.testables = 0 then 0
  else ((db.testerFacts.filter fun f => twoHopCorrectPrediction db cfg sim damp f.id).length : ℝ) /
    (db.testables : ℝ)
lemma twoHopAccuracy_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (damp : ℝ) :
    twoHopAccuracy db cfg sim damp = if db.testables = 0 then 0
      else ((db.testerFacts.filter fun f =>
        twoHopCorrectPrediction db cfg sim damp f.id).length : ℝ) / (db.testables : ℝ) := rfl

/-- When no second-hop qualifying neighbors exist, `twoHopInferredLabel?` agrees identically with
1-hop `inferredLabel?`. -/
theorem twoHopInferredLabel?_eq_inferredLabel?_of_no_twoHop [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {damp : ℝ} {n : Node}
    (hnone : ∀ f, db.findFact? n = some f → twoHopQualifyingNeighbors db cfg sim damp f = []) :
    twoHopInferredLabel? db cfg sim damp n = inferredLabel? db cfg sim n := by
  rw [twoHopInferredLabel?_def, inferredLabel?_def]
  cases hf : db.findFact? n with
  | none => rfl
  | some f => cases mostFreqClass? db with
    | none => rfl
    | some fc =>
      have h2 : twoHopNeighborCandidates db cfg sim damp f = neighborCandidates db cfg sim f := by
        rw [twoHopNeighborCandidates_def, neighborCandidates_def, hnone f hf, List.append_nil]
        dsimp only; rfl
      simp [h2]

/-- A minimal citation database where 1-hop neighbor `0` gives the exact label `0` of test node
`4`, whereas its 2-hop neighbors `[1, 2, 3]` carry label `1` and overwhelm the vote even at half
weight `1 / 2`. -/
def twoHopDb : NodeDatabase (Fin 5) (Fin 2) ℕ where
  facts := [ ⟨0, .tr, 0, 1, [1, 2, 3]⟩, ⟨1, .tr, 1, 1, []⟩, ⟨2, .tr, 1, 1, []⟩,
    ⟨3, .tr, 1, 1, []⟩, ⟨4, .te, 0, 1, [0]⟩ ]
  nodupIds := by decide

/-- Two-hop neighbor dilution: 1-hop inference achieves `accuracy = 1`, while two-hop aggregation
with dampening weight `1 / 2` drops `twoHopAccuracy` to `0 < 1`. -/
theorem twoHopDb_accuracy_drop :
    let cfg : InferenceConfig := ⟨10, 1, .any, 1⟩
    let sim : ℕ → ℕ → ℝ := fun _ _ => 1
    accuracy twoHopDb cfg sim = 1 ∧ twoHopAccuracy twoHopDb cfg sim (1 / 2 : ℝ) = 0 ∧
      twoHopAccuracy twoHopDb cfg sim (1 / 2 : ℝ) < accuracy twoHopDb cfg sim := by
  intro cfg sim
  have hf0 : twoHopDb.findFact? 0 = some ⟨0, .tr, 0, 1, [1, 2, 3]⟩ := by decide
  have hf1 : twoHopDb.findFact? 1 = some ⟨1, .tr, 1, 1, []⟩ := by decide
  have hf2 : twoHopDb.findFact? 2 = some ⟨2, .tr, 1, 1, []⟩ := by decide
  have hf3 : twoHopDb.findFact? 3 = some ⟨3, .tr, 1, 1, []⟩ := by decide
  have hf4 : twoHopDb.findFact? 4 = some ⟨4, .te, 0, 1, [0]⟩ := by decide
  have hte : twoHopDb.testerFacts = [⟨4, .te, 0, 1, [0]⟩] := by decide
  have hcard : twoHopDb.testables = 1 := by decide
  have htr : twoHopDb.trainerNodes.Nonempty := ⟨0, by decide⟩
  have hfreq : mostFreqClass? twoHopDb = some 1 := mostFreq_fin2_eq (by decide) (by decide)
  have hqf : qualifyingNeighborFacts twoHopDb cfg sim ⟨4, .te, 0, 1, [0]⟩ =
      [⟨0, .tr, 0, 1, [1, 2, 3]⟩] := by
    classical simp [qualifyingNeighborFacts_def, hf0, sim, cfg]
  have hqn : qualifyingNeighbors twoHopDb cfg sim ⟨4, .te, 0, 1, [0]⟩ = [(0, 1)] := by
    rw [qualifyingNeighbors_def, hqf]; simp [sim]
  have h2hop : twoHopQualifyingNeighbors twoHopDb cfg sim (1 / 2 : ℝ) ⟨4, .te, 0, 1, [0]⟩ =
      [(1, 1 / 2), (1, 1 / 2), (1, 1 / 2)] := by
    classical rw [twoHopQualifyingNeighbors_def, hqf]; simp [hf1, hf2, hf3, sim, cfg]
  have hnc2 : twoHopNeighborCandidates twoHopDb cfg sim (1 / 2 : ℝ) ⟨4, .te, 0, 1, [0]⟩ =
      [(0, 1), (1, 1 / 2), (1, 1 / 2), (1, 1 / 2)] := by
    rw [twoHopNeighborCandidates_def, hqn, h2hop]; simp [cfg]
  have hinf1 : inferredLabel? twoHopDb cfg sim 4 = some 0 := by
    refine inferredLabel?_any_const_pos_plurality (c := 1) one_pos hf4 rfl htr rfl ?_
      (fun _ _ => rfl) (by simp [hqf]) ?_
    · rw [hqn]; simp [cfg]
    · intro y hy; fin_cases y
      · exact absurd rfl hy
      · simp [hqf]
  have hinf2 : twoHopInferredLabel? twoHopDb cfg sim (1 / 2 : ℝ) 4 = some 1 := by
    rw [twoHopInferredLabel?_def, hf4, hfreq]; dsimp only; rw [hnc2]
    rw [ite_eq_left_iff.mpr (by simp), ite_eq_left_iff.mpr (by simp [cfg])]
    refine vote_fin2_eq (by simp) ?_
    rw [labelTotalWeight_def, labelTotalWeight_def]; norm_num
  have hcorr1 : correctPrediction twoHopDb cfg sim 4 = true :=
    correctPrediction_eq_true_iff.mpr ⟨⟨4, .te, 0, 1, [0]⟩, hf4, rfl, hinf1⟩
  have hcorr2 : twoHopCorrectPrediction twoHopDb cfg sim (1 / 2 : ℝ) 4 = false := by
    rw [twoHopCorrectPrediction_def, hf4, hinf2]; rfl
  have hacc1 : accuracy twoHopDb cfg sim = 1 := by
    rw [accuracy_of_singleton_testerFacts hte, hcorr1]; rfl
  have hacc2 : twoHopAccuracy twoHopDb cfg sim (1 / 2 : ℝ) = 0 := by
    rw [twoHopAccuracy_def, ite_eq_right_iff.mpr (by rw [hcard]; norm_num), hte,
      List.filter_cons, hcorr2]
    simp
  exact ⟨hacc1, hacc2, by linarith⟩

/-- When both neighbor and peer candidate lists are unavailable or empty, `inferredLabel?` falls
back exactly to `mostFreqClass? db`. -/
theorem inferredLabel?_eq_mostFreqClass?_of_empty_candidates [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (hneigh : cfg.neighborKind = .none ∨ neighborCandidates db cfg sim f = [])
    (hpeer : peerCandidates db cfg sim f = []) :
    inferredLabel? db cfg sim n = mostFreqClass? db := by
  rw [inferredLabel?_def, hfind]
  cases hfc : mostFreqClass? db with
  | none => rfl
  | some fc =>
    have hc1 : ¬ (cfg.neighborKind ≠ .none ∧ ¬ (neighborCandidates db cfg sim f).isEmpty) := by
      rcases hneigh with h | h <;> simp [h]
    have hc2 : ¬ ¬ (peerCandidates db cfg sim f).isEmpty := by simp [hpeer]
    dsimp only; simp only [hte, hc1, hc2, ↓reduceIte]
    exact voteForBestLabel_singleton fc 1

/-- Specialization of fallback invariance to an isolated test node (`f.neighbors = []`) with no
qualifying peer candidates. -/
theorem inferredLabel?_isolated_eq_mostFreqClass? [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term}
    (hfind : db.findFact? n = some f) (hte : isTesterSplit f.split = true)
    (hiso : f.neighbors = [])
    (hnopeer : ∀ fp ∈ selectDiversePeers db cfg.maxPeerNodes,
      sim f.textTerm fp.textTerm ≤ 0 ∨ sim f.textTerm fp.textTerm < cfg.minSimilarity) :
    inferredLabel? db cfg sim n = mostFreqClass? db := by
  have hnc : neighborCandidates db cfg sim f = [] := by
    have hqf : qualifyingNeighborFacts db cfg sim f = [] := by
      classical rw [qualifyingNeighborFacts_def, hiso]; simp
    have hqn : qualifyingNeighbors db cfg sim f = [] := by rw [qualifyingNeighbors_def, hqf]; simp
    cases hk : cfg.neighborKind <;> simp [neighborCandidates_def, hk, hqn, dedupByKey_def]
  have hpc : peerCandidates db cfg sim f = [] := by
    classical rw [peerCandidates_def, List.filterMap_eq_nil_iff]
    intro fp hfp; dsimp only
    rcases hnopeer fp hfp with h0 | hmin
    · simp [not_lt_of_ge h0]
    · simp [not_le_of_gt hmin]
  exact inferredLabel?_eq_mostFreqClass?_of_empty_candidates hfind hte (Or.inr hnc) hpc

/-- Non-leakage fallback invariance: any two databases sharing `trainerFacts` assign the identical
default class label at an isolated test node with no qualifying peers, regardless of test labels
or test-to-test links elsewhere. -/
theorem inferredLabel?_isolated_congr_of_trainer_eq [DecidableEq Node] [LinearOrder Label]
    {db₁ db₂ : NodeDatabase Node Label Term} (htr : db₁.trainerFacts = db₂.trainerFacts)
    (cfg : InferenceConfig) (sim : Term → Term → ℝ) {n : Node}
    {f₁ f₂ : NodeFact Node Label Term}
    (hf₁ : db₁.findFact? n = some f₁) (hf₂ : db₂.findFact? n = some f₂)
    (hte₁ : isTesterSplit f₁.split = true) (hte₂ : isTesterSplit f₂.split = true)
    (hiso₁ : f₁.neighbors = []) (hiso₂ : f₂.neighbors = [])
    (hnopeer₁ : ∀ fp ∈ selectDiversePeers db₁ cfg.maxPeerNodes,
      sim f₁.textTerm fp.textTerm ≤ 0 ∨ sim f₁.textTerm fp.textTerm < cfg.minSimilarity)
    (hnopeer₂ : ∀ fp ∈ selectDiversePeers db₂ cfg.maxPeerNodes,
      sim f₂.textTerm fp.textTerm ≤ 0 ∨ sim f₂.textTerm fp.textTerm < cfg.minSimilarity) :
    inferredLabel? db₁ cfg sim n = inferredLabel? db₂ cfg sim n := by
  rw [inferredLabel?_isolated_eq_mostFreqClass? hf₁ hte₁ hiso₁ hnopeer₁,
    inferredLabel?_isolated_eq_mostFreqClass? hf₂ hte₂ hiso₂ hnopeer₂]
  simp [mostFreqClass?_def, htr]

end DiscussionAndTwoHopDilution

end Papers.arxiv_2208_03093
