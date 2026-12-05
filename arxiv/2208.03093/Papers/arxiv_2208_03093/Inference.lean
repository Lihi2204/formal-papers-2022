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

public import Papers.arxiv_2208_03093.Database

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Three-Stage Label Inference and Non-Leakage Theorems

This module formalizes the three-stage label inference cascade (`inferred_label/2`), neighbor and
diverse peer candidate selection (`neighbor_data/5`, `peer_data/3`), classification accuracy
(`accuracy/1`), and test-citation non-leakage theorems from Section 3 of Paul Tarau's *"A Gaze into
the Internal Logic of Graph Neural Networks, with Logic"* (`arXiv:2208.03093`, EPTCS 364, 2022), in
standard Lean axioms.

## Main declarations

- `NeighborKind`, `InferenceConfig`, `mostFreqClass?`, `selectDiversePeers`,
  `qualifyingNeighborFacts`, `qualifyingNeighbors`, `neighborCandidates`, `peerCandidates`,
  `inferredLabel?`, `correctPrediction`, `testCorrectCount`, `accuracy`:
  three-stage inference cascade and evaluation metric.
- `accuracy_nonneg`, `accuracy_le_one`, `inferredLabel?_neighborKind_none`,
  `inferredLabel?_congr_neighbors_of_none`, `inferredLabel?_congr_of_trainer_eq`,
  `inferredLabel?_stripTestCitations`, `accuracy_stripTestCitations`:
  bounds, content-only reduction, and test-citation non-leakage invariance.
- `sampleDb`, `sampleDb_accuracy_comparison`: concrete `Fin 8` citation-network witness.

## Source correspondence

- `nodeprop.tex` (`\section{The Label Inference Algorithm}`):
  `NeighborKind`, `InferenceConfig`, `mostFreqClass?`, `selectDiversePeers`, `neighborCandidates`
  (`neighbor_data/5`), `peerCandidates` (`peer_data/3`), `inferredLabel?` (`inferred_label/2`),
  `accuracy` (`accuracy/1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03093

section InferenceAlgorithm
variable {Node Label Term : Type*}

/-- Neighbor diversity policy (`neighbor_kind`). -/
inductive NeighborKind : Type | any | diverse | none deriving DecidableEq, Repr
instance : Fintype NeighborKind := ⟨{.any, .diverse, .none}, fun k => by cases k <;> simp⟩

/-- Configuration parameters (`param/2`) controlling neighbor limits, peer diversity budget,
neighbor policy, and similarity threshold. -/
@[ext]
structure InferenceConfig where
  /-- Maximum number of qualifying neighbor votes retained (`max_neighbor_nodes`). -/
  maxNeighborNodes : ℕ
  /-- Maximum number of preselected training peers per class (`max_peer_nodes`). -/
  maxPeerNodes : ℕ
  /-- Neighbor aggregation mode (`any`, `diverse`, or `none`). -/
  neighborKind : NeighborKind
  /-- Minimum similarity threshold required for candidate votes. -/
  minSimilarity : ℝ

/-- Most frequent class label in the algorithmic training set (`most_freq_class/1`). -/
noncomputable def mostFreqClass? [LinearOrder Label] (db : NodeDatabase Node Label Term) :
    Option Label := mostFreqLabel? (db.trainerFacts.map NodeFact.label)
lemma mostFreqClass?_def [LinearOrder Label] (db : NodeDatabase Node Label Term) :
    mostFreqClass? db = mostFreqLabel? (db.trainerFacts.map NodeFact.label) := rfl
@[simp] theorem mostFreqClass?_isSome_iff [LinearOrder Label]
    (db : NodeDatabase Node Label Term) :
    (mostFreqClass? db).isSome ↔ db.trainerNodes.Nonempty := by
  rw [mostFreqClass?, mostFreqLabel?_def, voteForBestLabel_isSome_iff]
  simp only [ne_eq, uniformVotes_def, List.map_eq_nil_iff, Finset.nonempty_iff_ne_empty]
  constructor
  · intro h heq; apply h
    have hcard : db.trainerNodes.card = 0 := by simp [heq]
    rwa [db.card_trainerNodes, List.length_eq_zero_iff] at hcard
  · intro h hnil; apply h
    rw [← Finset.card_eq_zero, db.card_trainerNodes, List.length_eq_zero_iff]; exact hnil
theorem mostFreqClass?_mem [LinearOrder Label] {db : NodeDatabase Node Label Term} {y₀ : Label}
    (h : mostFreqClass? db = some y₀) : ∃ f ∈ db.trainerFacts, f.label = y₀ := by
  rw [mostFreqClass?, ← voteForBestLabel_uniformVotes_eq_mostFreqLabel?] at h
  simpa using (voteForBestLabel_uniformVotes_plurality h).1
theorem mostFreqClass?_max [LinearOrder Label] {db : NodeDatabase Node Label Term} {y₀ : Label}
    (h : mostFreqClass? db = some y₀) :
    ∀ y : Label, (db.trainerFacts.map NodeFact.label).count y ≤
      (db.trainerFacts.map NodeFact.label).count y₀ := by
  rw [mostFreqClass?, ← voteForBestLabel_uniformVotes_eq_mostFreqLabel?] at h
  exact (voteForBestLabel_uniformVotes_plurality h).2

/-- Preselect up to `maxPeersPerClass` trainer facts per distinct label (`select_diverse_peers/1`).
-/
def selectDiversePeers [DecidableEq Label] (db : NodeDatabase Node Label Term)
    (maxPeersPerClass : ℕ) : List (NodeFact Node Label Term) :=
  (db.trainerFacts.map NodeFact.label).dedup.flatMap fun y =>
    (db.trainerFacts.filter fun f => decide (f.label = y)).take maxPeersPerClass
lemma selectDiversePeers_def [DecidableEq Label] (db : NodeDatabase Node Label Term)
    (maxPeersPerClass : ℕ) :
    selectDiversePeers db maxPeersPerClass =
      (db.trainerFacts.map NodeFact.label).dedup.flatMap fun y =>
        (db.trainerFacts.filter fun f => decide (f.label = y)).take maxPeersPerClass := rfl
theorem mem_selectDiversePeers_trainer [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {k : ℕ} {f : NodeFact Node Label Term}
    (hf : f ∈ selectDiversePeers db k) : f ∈ db.trainerFacts := by
  simp only [selectDiversePeers, List.mem_flatMap, List.mem_dedup, List.mem_map] at hf
  rcases hf with ⟨y, _, hmem⟩; exact (List.mem_filter.mp (List.mem_of_mem_take hmem)).1
private theorem nodupIds_flatMap_buckets [DecidableEq Label] (db : NodeDatabase Node Label Term)
    (k : ℕ) (ys : List Label) (hys : ys.Nodup) :
    ((ys.flatMap fun y => (db.trainerFacts.filter fun f => decide (f.label = y)).take k).map
      NodeFact.id).Nodup := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hys
    simp only [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨db.nodupIds_trainerFacts.sublist (List.Sublist.map NodeFact.id
      (List.Sublist.trans (List.take_sublist _ _) List.filter_sublist)), ih hys.2, ?_⟩
    intro id1 hid1 id2 hid2 heq; subst heq; simp only [List.mem_map] at hid1 hid2
    rcases hid1 with ⟨f1, hf1, rfl⟩; rcases hid2 with ⟨f2, hf2, hid⟩
    have hf1' := List.mem_filter.mp (List.mem_of_mem_take hf1)
    simp only [List.mem_flatMap] at hf2; rcases hf2 with ⟨z, hz, hf2z⟩
    have hf2' := List.mem_filter.mp (List.mem_of_mem_take hf2z)
    have hfeq := db.eq_of_mem_of_id_eq ((db.mem_trainerFacts_iff).mp hf1'.1).1
      ((db.mem_trainerFacts_iff).mp hf2'.1).1 hid.symm
    have hlab1 : f1.label = y := of_decide_eq_true hf1'.2
    have hlab2 : f2.label = z := of_decide_eq_true hf2'.2
    rw [hfeq, hlab2] at hlab1; exact hys.1 (hlab1 ▸ hz)
theorem nodupIds_selectDiversePeers [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (k : ℕ) :
    ((selectDiversePeers db k).map NodeFact.id).Nodup :=
  nodupIds_flatMap_buckets db k _ (List.nodup_dedup _)
private theorem filter_flatMap_buckets [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (k : ℕ) (ys : List Label) (hys : ys.Nodup) (y : Label) :
    ((ys.flatMap fun z =>
        (db.trainerFacts.filter fun f => decide (f.label = z)).take k).filter
      fun f => decide (f.label = y)) =
      if y ∈ ys then (db.trainerFacts.filter fun f => decide (f.label = y)).take k else [] := by
  induction ys with
  | nil => simp
  | cons z ys ih =>
    simp only [List.nodup_cons] at hys; simp only [List.flatMap_cons, List.filter_append]
    rw [ih hys.2]
    have hhead : ((db.trainerFacts.filter fun f => decide (f.label = z)).take k).filter
        (fun f => decide (f.label = y)) =
        if y = z then (db.trainerFacts.filter fun f => decide (f.label = z)).take k else [] := by
      by_cases hyz : y = z
      · subst hyz; simp only [↓reduceIte, List.filter_eq_self, decide_eq_true_eq]
        exact fun f hf => of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hf)).2
      · simp only [hyz, ↓reduceIte, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro f hf hfy
        exact hyz (hfy.symm.trans (of_decide_eq_true (List.mem_filter.mp
          (List.mem_of_mem_take hf)).2))
    rw [hhead]; by_cases hyz : y = z
    · subst hyz; simp [hys.1]
    · simp [hyz, List.mem_cons]
theorem count_label_selectDiversePeers_eq [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (k : ℕ) (y : Label) :
    ((selectDiversePeers db k).filter fun f => decide (f.label = y)).length =
      min k (db.trainerFacts.filter fun f => decide (f.label = y)).length := by
  rw [selectDiversePeers, filter_flatMap_buckets db k _ (List.nodup_dedup _) y]
  by_cases hy : y ∈ (db.trainerFacts.map NodeFact.label).dedup
  · simp [hy, List.length_take]
  · simp only [hy, ↓reduceIte, List.length_nil]
    have hnil : db.trainerFacts.filter (fun f => decide (f.label = y)) = [] := by
      rw [List.filter_eq_nil_iff]; intro f hf hlab
      exact hy (List.mem_dedup.mpr (List.mem_map.mpr ⟨f, hf, of_decide_eq_true hlab⟩))
    simp [hnil]
theorem count_label_selectDiversePeers_le [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (k : ℕ) (y : Label) :
    ((selectDiversePeers db k).filter fun f => decide (f.label = y)).length ≤ k := by
  rw [count_label_selectDiversePeers_eq]; exact min_le_left _ _

/-- Deduplicate a list of label-value pairs by keeping the first occurrence of each label. -/
def dedupByKey {α : Type*} [DecidableEq Label] : List (Label × α) → List (Label × α)
  | [] => [] | p :: ps => p :: (dedupByKey ps).filter fun q => decide (q.1 ≠ p.1)
lemma dedupByKey_def {α : Type*} [DecidableEq Label] (xs : List (Label × α)) :
    dedupByKey xs = match xs with
      | [] => [] | p :: ps => p :: (dedupByKey ps).filter fun q => decide (q.1 ≠ p.1) := by
  cases xs <;> rfl
theorem mem_dedupByKey_subset {α : Type*} [DecidableEq Label]
    {xs : List (Label × α)} {p : Label × α} (hp : p ∈ dedupByKey xs) : p ∈ xs := by
  induction xs with
  | nil => simp [dedupByKey] at hp
  | cons x xs ih =>
    simp only [dedupByKey, List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | ⟨hmem, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih hmem)
theorem nodup_map_fst_dedupByKey {α : Type*} [DecidableEq Label] (xs : List (Label × α)) :
    ((dedupByKey xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [dedupByKey]
  | cons x xs ih =>
    simp only [dedupByKey, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨?_, ih.sublist (List.Sublist.map Prod.fst List.filter_sublist)⟩
    rintro ⟨q, ⟨_, hne⟩, heq⟩; exact hne heq
theorem mem_map_fst_dedupByKey_iff {α : Type*} [DecidableEq Label]
    (xs : List (Label × α)) (y : Label) :
    y ∈ (dedupByKey xs).map Prod.fst ↔ y ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [dedupByKey]
  | cons x xs ih =>
    simp only [dedupByKey, List.map_cons, List.mem_cons]; constructor
    · rintro (rfl | hy)
      · exact Or.inl rfl
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
        rcases hy with ⟨q, ⟨hq, _⟩, rfl⟩; exact Or.inr (ih.mp (List.mem_map.mpr ⟨q, hq, rfl⟩))
    · rintro (rfl | hy)
      · exact Or.inl rfl
      · by_cases hxy : y = x.1
        · exact Or.inl hxy
        · right; rcases List.mem_map.mp (ih.mpr hy) with ⟨q, hq, rfl⟩
          exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hxy⟩, rfl⟩
@[simp] theorem dedupByKey_eq_nil_iff {α : Type*} [DecidableEq Label] (xs : List (Label × α)) :
    dedupByKey xs = [] ↔ xs = [] := by cases xs <;> simp [dedupByKey]

/-- Qualifying algorithmic-trainer neighbor facts cited by `f`. -/
noncomputable def qualifyingNeighborFacts [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    List (NodeFact Node Label Term) := by
  classical
  exact f.neighbors.filterMap fun m =>
    match db.findFact? m with
    | some fm =>
      let w := sim f.textTerm fm.textTerm
      if isTrainerSplit fm.split = true ∧ 0 < w ∧ cfg.minSimilarity ≤ w then some fm else none
    | none => none
lemma qualifyingNeighborFacts_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    qualifyingNeighborFacts db cfg sim f = by
      classical exact f.neighbors.filterMap fun m =>
        match db.findFact? m with
        | some fm =>
          let w := sim f.textTerm fm.textTerm
          if isTrainerSplit fm.split = true ∧ 0 < w ∧ cfg.minSimilarity ≤ w then some fm
          else none
        | none => none := rfl

/-- Weighted `(label, similarity)` vote pairs produced by `qualifyingNeighborFacts`. -/
noncomputable def qualifyingNeighbors [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) : List (Label × ℝ) :=
  (qualifyingNeighborFacts db cfg sim f).map fun fm => (fm.label, sim f.textTerm fm.textTerm)
lemma qualifyingNeighbors_def [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    qualifyingNeighbors db cfg sim f =
      (qualifyingNeighborFacts db cfg sim f).map fun fm =>
        (fm.label, sim f.textTerm fm.textTerm) := rfl

/-- Candidate `(label, weight)` votes from cited trainer neighbors (`neighbor_data/5`). -/
noncomputable def neighborCandidates [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) : List (Label × ℝ) :=
  match cfg.neighborKind with
  | .none => []
  | .any => (qualifyingNeighbors db cfg sim f).take cfg.maxNeighborNodes
  | .diverse => (dedupByKey (qualifyingNeighbors db cfg sim f)).take cfg.maxNeighborNodes
lemma neighborCandidates_def [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    neighborCandidates db cfg sim f = match cfg.neighborKind with
      | .none => []
      | .any => (qualifyingNeighbors db cfg sim f).take cfg.maxNeighborNodes
      | .diverse =>
        (dedupByKey (qualifyingNeighbors db cfg sim f)).take cfg.maxNeighborNodes := rfl

/-- Candidate `(label, weight)` votes from diverse training peers (`peer_data/3`). -/
noncomputable def peerCandidates [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) : List (Label × ℝ) := by
  classical
  exact (selectDiversePeers db cfg.maxPeerNodes).filterMap fun fp =>
    let w := sim f.textTerm fp.textTerm
    if 0 < w ∧ cfg.minSimilarity ≤ w then some (fp.label, w) else none
lemma peerCandidates_def [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    peerCandidates db cfg sim f = by
      classical exact (selectDiversePeers db cfg.maxPeerNodes).filterMap fun fp =>
        let w := sim f.textTerm fp.textTerm
        if 0 < w ∧ cfg.minSimilarity ≤ w then some (fp.label, w) else none := rfl
@[simp] theorem neighborCandidates_none [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term)
    (hk : cfg.neighborKind = .none) : neighborCandidates db cfg sim f = [] := by
  simp [neighborCandidates, hk]
theorem neighborCandidates_length_le [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    (neighborCandidates db cfg sim f).length ≤ cfg.maxNeighborNodes := by
  cases hk : cfg.neighborKind <;> simp [neighborCandidates, hk, List.length_take]
theorem neighborCandidates_diverse_nodup [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term)
    (hk : cfg.neighborKind = .diverse) :
    ((neighborCandidates db cfg sim f).map Prod.fst).Nodup := by
  simp only [neighborCandidates, hk]
  exact (nodup_map_fst_dedupByKey _).sublist (List.Sublist.map Prod.fst (List.take_sublist _ _))
theorem mem_qualifyingNeighborFacts_spec [DecidableEq Node]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {f fm : NodeFact Node Label Term} (hfm : fm ∈ qualifyingNeighborFacts db cfg sim f) :
    fm ∈ db.trainerFacts ∧ fm.id ∈ f.neighbors ∧
      0 < sim f.textTerm fm.textTerm ∧ cfg.minSimilarity ≤ sim f.textTerm fm.textTerm := by
  classical simp only [qualifyingNeighborFacts, List.mem_filterMap] at hfm
  rcases hfm with ⟨m, hm_neigh, hmatch⟩; cases hfind : db.findFact? m with
  | none => simp [hfind] at hmatch
  | some fm' =>
    rw [hfind] at hmatch; dsimp only at hmatch; split_ifs at hmatch with hcond
    injection hmatch with heq; subst heq
    rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hdb, rfl⟩
    exact ⟨(db.mem_trainerFacts_iff).mpr ⟨hdb, hcond.1⟩, hm_neigh, hcond.2.1, hcond.2.2⟩
theorem qualifyingNeighborFacts_mem_toInferenceDigraph [DecidableEq Node]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {f fm : NodeFact Node Label Term} (hf : f ∈ db.facts) (_hte : isTesterSplit f.split = true)
    (hfm : fm ∈ qualifyingNeighborFacts db cfg sim f) :
    db.toInferenceDigraph.Adj f.id fm.id ∧ fm.id ∈ db.trainerNodes := by
  rcases mem_qualifyingNeighborFacts_spec hfm with ⟨htr, hneigh, _, _⟩
  rcases (db.mem_trainerFacts_iff).mp htr with ⟨hfdb, hsp⟩
  have hm_tr : fm.id ∈ db.trainerNodes := (db.mem_trainerNodes_iff).mpr ⟨fm, hfdb, rfl, hsp⟩
  exact ⟨⟨⟨f, hf, rfl, hneigh⟩, fun _ => hm_tr⟩, hm_tr⟩
theorem neighborCandidates_pos_weights [DecidableEq Node] [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    ∀ p ∈ neighborCandidates db cfg sim f, 0 < p.2 ∧ cfg.minSimilarity ≤ p.2 := by
  intro p hp
  have hpq : p ∈ qualifyingNeighbors db cfg sim f := by
    rw [neighborCandidates] at hp
    cases hk : cfg.neighborKind <;> rw [hk] at hp <;> dsimp only at hp
    · exact List.mem_of_mem_take hp
    · exact mem_dedupByKey_subset (List.mem_of_mem_take hp)
    · simp at hp
  simp only [qualifyingNeighbors, List.mem_map] at hpq
  rcases hpq with ⟨fm, hfm, rfl⟩; have hs := mem_qualifyingNeighborFacts_spec hfm
  exact ⟨hs.2.2.1, hs.2.2.2⟩
theorem mem_neighborCandidates_exists_fact [DecidableEq Node] [DecidableEq Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {f : NodeFact Node Label Term} {p : Label × ℝ} (hp : p ∈ neighborCandidates db cfg sim f) :
    ∃ fm ∈ qualifyingNeighborFacts db cfg sim f,
      p = (fm.label, sim f.textTerm fm.textTerm) := by
  have hpq : p ∈ qualifyingNeighbors db cfg sim f := by
    rw [neighborCandidates] at hp
    cases hk : cfg.neighborKind <;> rw [hk] at hp <;> dsimp only at hp
    · exact List.mem_of_mem_take hp
    · exact mem_dedupByKey_subset (List.mem_of_mem_take hp)
    · simp at hp
  simp only [qualifyingNeighbors, List.mem_map] at hpq
  rcases hpq with ⟨fm, hfm, rfl⟩; exact ⟨fm, hfm, rfl⟩
theorem peerCandidates_pos_weights [DecidableEq Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    ∀ p ∈ peerCandidates db cfg sim f, 0 < p.2 ∧ cfg.minSimilarity ≤ p.2 := by
  classical intro p hp; simp only [peerCandidates, List.mem_filterMap] at hp
  rcases hp with ⟨fp, _, hmatch⟩; split_ifs at hmatch with hcond
  injection hmatch with heq; subst heq; exact hcond

/-- Three-stage label inference (`inferred_label/2`) at a test node `n`. -/
noncomputable def inferredLabel? [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (n : Node) : Option Label :=
  match db.findFact? n, mostFreqClass? db with
  | some f, some freqClass =>
    if isTesterSplit f.split then
      let neigh := neighborCandidates db cfg sim f
      let peers := peerCandidates db cfg sim f
      let votes :=
        if cfg.neighborKind ≠ NeighborKind.none ∧ ¬ neigh.isEmpty then neigh
        else if ¬ peers.isEmpty then peers
        else [(freqClass, 1)]
      voteForBestLabel votes
    else none
  | _, _ => none
lemma inferredLabel?_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (n : Node) :
    inferredLabel? db cfg sim n =
      match db.findFact? n, mostFreqClass? db with
      | some f, some freqClass =>
        if isTesterSplit f.split then
          let neigh := neighborCandidates db cfg sim f
          let peers := peerCandidates db cfg sim f
          let votes :=
            if cfg.neighborKind ≠ NeighborKind.none ∧ ¬ neigh.isEmpty then neigh
            else if ¬ peers.isEmpty then peers
            else [(freqClass, 1)]
          voteForBestLabel votes
        else none
      | _, _ => none := rfl
theorem inferredLabel?_isSome [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} (hn : n ∈ db.testerNodes) (htr : db.trainerNodes.Nonempty) :
    (inferredLabel? db cfg sim n).isSome := by
  rcases (db.mem_testerNodes_iff).mp hn with ⟨f, hf, hid, hsp⟩
  have hfind := (db.findFact?_eq_some_iff).mpr ⟨hf, hid⟩
  rcases Option.isSome_iff_exists.mp ((mostFreqClass?_isSome_iff db).mpr htr) with ⟨fc, hfc⟩
  rw [inferredLabel?, hfind, hfc]; simp only [hsp, ↓reduceIte, voteForBestLabel_isSome_iff, ne_eq]
  split_ifs with h1 h2 <;> simp_all
theorem inferredLabel?_eq_none_of_not_mem_testerNodes [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} (hn : n ∉ db.testerNodes) : inferredLabel? db cfg sim n = none := by
  rw [inferredLabel?]; cases hfind : db.findFact? n with
  | none => rfl
  | some f =>
    cases hfreq : mostFreqClass? db with
    | none => rfl
    | some _ =>
      rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hf, hid⟩
      have hsp : isTesterSplit f.split = false := by
        cases hs : isTesterSplit f.split with
        | false => rfl | true => exact absurd ((db.mem_testerNodes_iff).mpr ⟨f, hf, hid, hs⟩) hn
      simp [hsp]

/-- Correctness indicator (`correct_label/0`) at node `n`. -/
noncomputable def correctPrediction [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (n : Node) : Bool :=
  match db.findFact? n, inferredLabel? db cfg sim n with
  | some f, some y => isTesterSplit f.split && decide (f.label = y)
  | _, _ => false
lemma correctPrediction_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (n : Node) :
    correctPrediction db cfg sim n =
      match db.findFact? n, inferredLabel? db cfg sim n with
      | some f, some y => isTesterSplit f.split && decide (f.label = y)
      | _, _ => false := rfl
theorem correctPrediction_eq_true_iff [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} :
    correctPrediction db cfg sim n = true ↔
      ∃ f, db.findFact? n = some f ∧ isTesterSplit f.split = true ∧
        inferredLabel? db cfg sim n = some f.label := by
  rw [correctPrediction]; cases hfind : db.findFact? n with
  | none => simp
  | some f =>
    cases hinf : inferredLabel? db cfg sim n with
    | none => simp
    | some y =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor
      · rintro ⟨hsp, rfl⟩; exact ⟨f, rfl, hsp, rfl⟩
      · rintro ⟨g, hg, hsp, hinf'⟩
        injection hg with hfg; subst hfg; injection hinf' with hl; exact ⟨hsp, hl.symm⟩

/-- Count of test facts correctly predicted by `inferredLabel?`. -/
noncomputable def testCorrectCount [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) : ℕ :=
  (db.testerFacts.filter fun f => correctPrediction db cfg sim f.id).length
lemma testCorrectCount_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    testCorrectCount db cfg sim =
      (db.testerFacts.filter fun f => correctPrediction db cfg sim f.id).length := rfl
theorem testCorrectCount_le_card_testerNodes [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    testCorrectCount db cfg sim ≤ db.testerNodes.card := by
  rw [testCorrectCount, db.card_testerNodes]; exact List.length_filter_le _ _

/-- Classification accuracy (`accuracy/1`) on the test set, guarded to `0` when empty. -/
noncomputable def accuracy [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) : ℝ :=
  if db.testerNodes.card = 0 then 0
  else (testCorrectCount db cfg sim : ℝ) / (db.testerNodes.card : ℝ)
lemma accuracy_def [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    accuracy db cfg sim = if db.testerNodes.card = 0 then 0
      else (testCorrectCount db cfg sim : ℝ) / (db.testerNodes.card : ℝ) := rfl
theorem accuracy_eq_div [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} (cfg : InferenceConfig) (sim : Term → Term → ℝ)
    (hne : 0 < db.testerNodes.card) :
    accuracy db cfg sim = (testCorrectCount db cfg sim : ℝ) / (db.testerNodes.card : ℝ) := by
  rw [accuracy, ite_eq_right_iff.mpr (fun h => absurd h hne.ne')]

end InferenceAlgorithm

section StructuralTheoremsAndWitness
variable {Node Label Term : Type*}

theorem accuracy_nonneg [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    0 ≤ accuracy db cfg sim := by
  rw [accuracy]; split_ifs <;> [exact le_rfl; positivity]
theorem accuracy_le_one [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    accuracy db cfg sim ≤ 1 := by
  rw [accuracy]; split_ifs with hzero
  · norm_num
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))).mpr
      (Nat.cast_le.mpr (testCorrectCount_le_card_testerNodes db cfg sim))

/-- Content-only reduction: when `cfg.neighborKind = .none`, `inferredLabel?` ignores `neighbors`
and reduces to `peerCandidates` with fallback `mostFreqClass?`. -/
theorem inferredLabel?_neighborKind_none [DecidableEq Node] [LinearOrder Label]
    {db : NodeDatabase Node Label Term} {cfg : InferenceConfig} {sim : Term → Term → ℝ}
    {n : Node} {f : NodeFact Node Label Term} {freqClass : Label}
    (hk : cfg.neighborKind = .none) (hfind : db.findFact? n = some f)
    (hte : isTesterSplit f.split = true) (hfreq : mostFreqClass? db = some freqClass) :
    inferredLabel? db cfg sim n =
      voteForBestLabel
        (if ¬ (peerCandidates db cfg sim f).isEmpty then peerCandidates db cfg sim f
          else [(freqClass, 1)]) := by
  simp [inferredLabel?, hfind, hfreq, hte, hk]

private theorem map_id_replace_neighbors (facts : List (NodeFact Node Label Term))
    (newNeighbors : Node → List Node) :
    (facts.map fun f => { f with neighbors := newNeighbors f.id }).map NodeFact.id =
      facts.map NodeFact.id := by simp [List.map_map, Function.comp_def]
private theorem filter_map_of_pred_eq {α : Type*} (p : α → Bool) (g : α → α)
    (hp : ∀ x, p (g x) = p x) (l : List α) : (l.map g).filter p = (l.filter p).map g := by
  induction l with | nil => rfl | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, hp x]; cases p x <;> simp [ih]

/-- Replacing neighbor lists across the database leaves `inferredLabel?` invariant when
`cfg.neighborKind = .none`. -/
theorem inferredLabel?_congr_neighbors_of_none [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (newNeighbors : Node → List Node)
    {cfg : InferenceConfig} (hk : cfg.neighborKind = .none) (sim : Term → Term → ℝ) (n : Node) :
    let db' : NodeDatabase Node Label Term :=
      ⟨db.facts.map fun f => { f with neighbors := newNeighbors f.id },
        by rw [map_id_replace_neighbors]; exact db.nodupIds⟩
    inferredLabel? db' cfg sim n = inferredLabel? db cfg sim n := by
  intro db'
  let g : NodeFact Node Label Term → NodeFact Node Label Term :=
    fun f => { f with neighbors := newNeighbors f.id }
  have htr : db'.trainerFacts = db.trainerFacts.map g := by
    simp only [NodeDatabase.trainerFacts_def, db']
    exact filter_map_of_pred_eq (fun f => isTrainerSplit f.split) g (fun _ => rfl) db.facts
  have hlabs : (db.trainerFacts.map g).map NodeFact.label = db.trainerFacts.map NodeFact.label := by
    simp [List.map_map, Function.comp_def, g]
  have hfreq : mostFreqClass? db' = mostFreqClass? db := by simp [mostFreqClass?, htr, hlabs]
  have hpeers : ∀ k, selectDiversePeers db' k = (selectDiversePeers db k).map g := by
    intro k; simp only [selectDiversePeers, htr, hlabs, List.map_flatMap]
    congr 1; funext y; rw [List.map_take]
    exact congrArg (List.take k) (filter_map_of_pred_eq _ g (fun _ => rfl) db.trainerFacts)
  have hfind : db'.findFact? n = (db.findFact? n).map g := by
    simp only [NodeDatabase.findFact?_def, db', List.find?_map]; rfl
  rw [inferredLabel?, inferredLabel?, hfind, hfreq]
  cases hf : db.findFact? n with | none => rfl | some f =>
    cases hfc : mostFreqClass? db with | none => rfl | some _ =>
      simp only [Option.map_some]
      by_cases hte : isTesterSplit f.split = true
      · have hpc : peerCandidates db' cfg sim (g f) = peerCandidates db cfg sim f := by
          classical simp only [peerCandidates, hpeers, List.filterMap_map]; rfl
        have hsp' : isTesterSplit (g f).split = true := hte; simp [hsp', hte, hk, hpc]
      · have hsp : isTesterSplit f.split = false := Bool.eq_false_iff.mpr hte
        have hsp' : isTesterSplit (g f).split = false := hsp; simp [hsp', hsp]

private theorem filterMap_filter_of_eq_none {α β : Type*} (p : α → Bool) (g : α → Option β)
    (hnone : ∀ x, p x = false → g x = none) (xs : List α) :
    (xs.filter p).filterMap g = xs.filterMap g := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> [simp [hnone x hp, ih]; (cases hgx : g x <;> simp [hgx, ih])]

theorem qualifyingNeighborFacts_filter_trainer [DecidableEq Node]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (f : NodeFact Node Label Term) :
    qualifyingNeighborFacts db cfg sim
        { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) } =
      qualifyingNeighborFacts db cfg sim f := by
  classical rw [qualifyingNeighborFacts_def, qualifyingNeighborFacts_def]
  apply filterMap_filter_of_eq_none; intro m hm; simp only [decide_eq_false_iff_not] at hm
  cases hfind : db.findFact? m with
  | none => rfl
  | some fm =>
    rcases (db.findFact?_eq_some_iff).mp hfind with ⟨hmem, hid⟩
    have hnot : isTrainerSplit fm.split = false := by
      cases hs : isTrainerSplit fm.split with
      | false => rfl | true => exact absurd ((db.mem_trainerNodes_iff).mpr ⟨fm, hmem, hid, hs⟩) hm
    simp [hnot]

private theorem findFact?_trainer_eq_of_trainerFacts_eq [DecidableEq Node]
    {db₁ db₂ : NodeDatabase Node Label Term} (htr : db₁.trainerFacts = db₂.trainerFacts)
    {m : Node} {fm : NodeFact Node Label Term} (h1 : db₁.findFact? m = some fm)
    (hsp : isTrainerSplit fm.split = true) : db₂.findFact? m = some fm := by
  rcases (db₁.findFact?_eq_some_iff).mp h1 with ⟨hmem, hid⟩
  have hmem_tr : fm ∈ db₁.trainerFacts := (db₁.mem_trainerFacts_iff).mpr ⟨hmem, hsp⟩
  rw [htr] at hmem_tr
  exact (db₂.findFact?_eq_some_iff).mpr ⟨((db₂.mem_trainerFacts_iff).mp hmem_tr).1, hid⟩

/-- Non-leakage theorem: sharing `trainerFacts` and agreeing at test node `n` on `textTerm` and
trainer-filtered neighbors guarantees identical `inferredLabel?`, regardless of test labels or
test-to-test edges. -/
theorem inferredLabel?_congr_of_trainer_eq [DecidableEq Node] [LinearOrder Label]
    {db₁ db₂ : NodeDatabase Node Label Term} (htr : db₁.trainerFacts = db₂.trainerFacts)
    (cfg : InferenceConfig) (sim : Term → Term → ℝ) {n : Node}
    {f₁ f₂ : NodeFact Node Label Term}
    (hf₁ : db₁.findFact? n = some f₁) (hf₂ : db₂.findFact? n = some f₂)
    (hte₁ : isTesterSplit f₁.split = true) (hte₂ : isTesterSplit f₂.split = true)
    (hterm : f₁.textTerm = f₂.textTerm)
    (hneigh : f₁.neighbors.filter (fun m => decide (m ∈ db₁.trainerNodes)) =
      f₂.neighbors.filter (fun m => decide (m ∈ db₂.trainerNodes))) :
    inferredLabel? db₁ cfg sim n = inferredLabel? db₂ cfg sim n := by
  have hfreq : mostFreqClass? db₁ = mostFreqClass? db₂ := by simp [mostFreqClass?, htr]
  have hpeers_list : selectDiversePeers db₁ cfg.maxPeerNodes =
      selectDiversePeers db₂ cfg.maxPeerNodes := by simp [selectDiversePeers, htr]
  have hpeers : peerCandidates db₁ cfg sim f₁ = peerCandidates db₂ cfg sim f₂ := by
    classical simp only [peerCandidates, hpeers_list, hterm]
  have htr_nodes : db₁.trainerNodes = db₂.trainerNodes := by
    ext m; change m ∈ (db₁.trainerFacts.map NodeFact.id : Multiset Node) ↔
      m ∈ (db₂.trainerFacts.map NodeFact.id : Multiset Node); rw [htr]
  have hq : qualifyingNeighbors db₁ cfg sim f₁ = qualifyingNeighbors db₂ cfg sim f₂ := by
    classical
    have hq1 := congrArg (List.map fun fm => (fm.label, sim f₁.textTerm fm.textTerm))
      (qualifyingNeighborFacts_filter_trainer db₁ cfg sim f₁)
    have hq2 := congrArg (List.map fun fm => (fm.label, sim f₂.textTerm fm.textTerm))
      (qualifyingNeighborFacts_filter_trainer db₂ cfg sim f₂)
    simp only [qualifyingNeighbors]; rw [← hq1, ← hq2, hterm]; congr 1
    rw [qualifyingNeighborFacts_def, qualifyingNeighborFacts_def]
    dsimp only; rw [hneigh, ← htr_nodes, ← hterm]
    apply List.filterMap_congr; intro m hm
    rcases (db₁.mem_trainerNodes_iff).mp (of_decide_eq_true (List.mem_filter.mp hm).2) with
      ⟨fm, hfm_mem, hfm_id, hfm_sp⟩
    have h1 := (db₁.findFact?_eq_some_iff).mpr ⟨hfm_mem, hfm_id⟩
    rw [h1, findFact?_trainer_eq_of_trainerFacts_eq htr h1 hfm_sp]
  have hnc : neighborCandidates db₁ cfg sim f₁ = neighborCandidates db₂ cfg sim f₂ := by
    cases hk : cfg.neighborKind <;> simp [neighborCandidates, hk, hq]
  rw [inferredLabel?, inferredLabel?, hf₁, hf₂, hfreq]
  cases mostFreqClass? db₂ with | none => rfl | some _ => simp [hte₁, hte₂, hnc, hpeers]

/-- Strip all non-trainer citations from every test node's `neighbors` list. -/
def stripTestCitations [DecidableEq Node]
    (db : NodeDatabase Node Label Term) : NodeDatabase Node Label Term where
  facts := db.facts.map fun f =>
    if isTesterSplit f.split then
      { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) }
    else f
  nodupIds := by
    have hmap : (db.facts.map fun f =>
        if isTesterSplit f.split then
          { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) }
        else f).map NodeFact.id = db.facts.map NodeFact.id := by
      rw [List.map_map]; congr 1; funext f; dsimp; split_ifs <;> rfl
    rw [hmap]; exact db.nodupIds

/-- Stripping all test-to-test and test-to-external edges preserves `inferredLabel?` identically. -/
theorem inferredLabel?_stripTestCitations [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig)
    (sim : Term → Term → ℝ) (n : Node) :
    inferredLabel? (stripTestCitations db) cfg sim n = inferredLabel? db cfg sim n := by
  have htr : (stripTestCitations db).trainerFacts = db.trainerFacts := by
    simp only [NodeDatabase.trainerFacts_def, stripTestCitations]
    rw [filter_map_of_pred_eq _ _ (fun f => by split_ifs <;> rfl)]
    conv_rhs => rw [← List.map_id (db.facts.filter fun f => isTrainerSplit f.split)]
    refine List.map_congr_left fun f hf => ?_
    have hsp := (List.mem_filter.mp hf).2
    have hnot : isTesterSplit f.split = false := by
      rw [isTesterSplit_eq_not_isTrainerSplit, hsp]; rfl
    simp [hnot]
  by_cases hn : n ∈ db.testerNodes
  · rcases (db.mem_testerNodes_iff).mp hn with ⟨f, hf, hid, hsp⟩
    have hfind1 := (db.findFact?_eq_some_iff).mpr ⟨hf, hid⟩
    let f' : NodeFact Node Label Term :=
      { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) }
    have hf'_mem : f' ∈ (stripTestCitations db).facts :=
      List.mem_map.mpr ⟨f, hf, by simp [f', hsp]⟩
    have hfind2 := ((stripTestCitations db).findFact?_eq_some_iff).mpr ⟨hf'_mem, hid⟩
    have htr_nodes : (stripTestCitations db).trainerNodes = db.trainerNodes := by
      ext m; change m ∈ ((stripTestCitations db).trainerFacts.map NodeFact.id : Multiset Node) ↔
        m ∈ (db.trainerFacts.map NodeFact.id : Multiset Node); rw [htr]
    refine inferredLabel?_congr_of_trainer_eq htr cfg sim hfind2 hfind1 hsp hsp rfl ?_
    rw [htr_nodes]; simp [f', List.filter_filter]
  · have hn' : n ∉ (stripTestCitations db).testerNodes := by
      intro hmem
      rcases ((stripTestCitations db).mem_testerNodes_iff).mp hmem with ⟨g, hg, hid, hsp⟩
      simp only [stripTestCitations, List.mem_map] at hg; rcases hg with ⟨f, hf, rfl⟩
      apply hn; refine (db.mem_testerNodes_iff).mpr ⟨f, hf, ?_, ?_⟩ <;>
        split_ifs at hid hsp <;> simp_all
    rw [inferredLabel?_eq_none_of_not_mem_testerNodes hn',
      inferredLabel?_eq_none_of_not_mem_testerNodes hn]

/-- Stripping all test-to-test edges leaves `accuracy` completely invariant. -/
theorem accuracy_stripTestCitations [DecidableEq Node] [LinearOrder Label]
    (db : NodeDatabase Node Label Term) (cfg : InferenceConfig) (sim : Term → Term → ℝ) :
    accuracy (stripTestCitations db) cfg sim = accuracy db cfg sim := by
  have hte_facts : (stripTestCitations db).testerFacts =
      db.testerFacts.map fun f =>
        { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) } := by
    simp only [NodeDatabase.testerFacts_def, stripTestCitations]
    rw [filter_map_of_pred_eq _ _ (fun f => by split_ifs <;> rfl)]
    exact List.map_congr_left fun f hf => by simp [(List.mem_filter.mp hf).2]
  have hcard : (stripTestCitations db).testerNodes.card = db.testerNodes.card := by
    simp [NodeDatabase.card_testerNodes, hte_facts]
  have hcnt : testCorrectCount (stripTestCitations db) cfg sim = testCorrectCount db cfg sim := by
    simp only [testCorrectCount, hte_facts, List.filter_map, List.length_map]
    congr 1; refine List.filter_congr fun f hf => ?_
    have hsp := ((db.mem_testerFacts_iff).mp hf).2
    have hfind1 := (db.findFact?_eq_some_iff).mpr ⟨((db.mem_testerFacts_iff).mp hf).1, rfl⟩
    let f' : NodeFact Node Label Term :=
      { f with neighbors := f.neighbors.filter fun m => decide (m ∈ db.trainerNodes) }
    have hf'_mem : f' ∈ (stripTestCitations db).facts :=
      List.mem_map.mpr ⟨f, ((db.mem_testerFacts_iff).mp hf).1, by simp [f', hsp]⟩
    have hfind2 := ((stripTestCitations db).findFact?_eq_some_iff).mpr ⟨hf'_mem, rfl⟩
    have hinf := inferredLabel?_stripTestCitations db cfg sim f.id
    dsimp only [Function.comp_def, correctPrediction]
    change (match (stripTestCitations db).findFact? f'.id,
        inferredLabel? (stripTestCitations db) cfg sim f'.id with
      | some g, some y => isTesterSplit g.split && decide (g.label = y) | _, _ => false) = _
    have hid' : f'.id = f.id := rfl
    rw [hid', hfind1, hfind2, hinf]; cases inferredLabel? db cfg sim f.id <;> simp [f']
  simp [accuracy, hcard, hcnt]

section NonVacuityWitness
/-- Concrete `Fin 8` citation-network facts with training, validation, and test nodes. -/
def sampleFacts : List (NodeFact (Fin 8) (Fin 3) ℕ) :=
  [ ⟨0, .tr, 0, 10, [1]⟩, ⟨1, .tr, 0, 10, []⟩, ⟨2, .tr, 1, 99, []⟩, ⟨3, .va, 1, 20, [0]⟩,
    ⟨4, .tr, 0, 40, []⟩, ⟨5, .te, 1, 20, [6, 3]⟩, ⟨6, .te, 0, 10, [5]⟩, ⟨7, .te, 1, 88, []⟩ ]
/-- Concrete `NodeDatabase` built from `sampleFacts`. -/
def sampleDb : NodeDatabase (Fin 8) (Fin 3) ℕ where facts := sampleFacts; nodupIds := by decide
/-- Indicator similarity function used in the `sampleDb` evaluation witness. -/
noncomputable def sampleSim (a b : ℕ) : ℝ := if a = b then 1 else 0
/-- Neighbor-enabled inference configuration for `sampleDb`. -/
def sampleConfigAny : InferenceConfig := ⟨10, 1, .any, 1⟩
/-- Content-only inference configuration (`neighborKind = .none`) for `sampleDb`. -/
def sampleConfigNone : InferenceConfig := ⟨10, 1, .none, 1⟩
theorem sampleDb_splits :
    sampleDb.trainerNodes.card = 5 ∧ sampleDb.strictTrainNodes.card = 4 ∧
    sampleDb.testerNodes.card = 3 ∧
    (3 : Fin 8) ∈ sampleDb.trainerNodes ∧ (3 : Fin 8) ∉ sampleDb.strictTrainNodes := by decide
theorem sampleDb_nonleakage_digraph :
    sampleDb.toDigraph.Adj 5 6 ∧ sampleDb.toDigraph.Adj 6 5 ∧
    ¬ sampleDb.toInferenceDigraph.Adj 5 6 ∧ ¬ sampleDb.toInferenceDigraph.Adj 6 5 ∧
    sampleDb.toInferenceDigraph.Adj 5 3 :=
  ⟨⟨⟨5, .te, 1, 20, [6, 3]⟩, by decide, rfl, by decide⟩,
    ⟨⟨6, .te, 0, 10, [5]⟩, by decide, rfl, by decide⟩,
    sampleDb.not_toInferenceDigraph_adj_of_mem_testerNodes (by decide) (by decide),
    sampleDb.not_toInferenceDigraph_adj_of_mem_testerNodes (by decide) (by decide),
    ⟨⟨⟨5, .te, 1, 20, [6, 3]⟩, by decide, rfl, by decide⟩, fun _ => by decide⟩⟩
theorem sample_weighted_vote :
    voteForBestLabel [((0 : Fin 3), (1 : ℝ)), ((1 : Fin 3), (0.7 : ℝ)),
      ((1 : Fin 3), (0.8 : ℝ))] = some (1 : Fin 3) := by
  rw [voteForBestLabel_eq_some_iff]; refine ⟨by decide, fun y hy => ?_⟩
  fin_cases y <;> simp at hy ⊢; norm_num
theorem sampleDb_mostFreqClass : mostFreqClass? sampleDb = some 0 := by
  have htr : sampleDb.trainerFacts.map NodeFact.label = [0, 0, 1, 1, 0] := by decide
  rw [mostFreqClass?, mostFreqLabel?_def, htr, voteForBestLabel_eq_some_iff]
  refine ⟨by simp [uniformVotes_def], fun y hy => ?_⟩
  simp only [uniformVotes_def, List.map_map, Function.comp_def, List.map_id'] at hy
  rw [labelTotalWeight_uniformVotes, labelTotalWeight_uniformVotes]
  fin_cases y <;> simp at hy ⊢; norm_num
private theorem sample_inferred_any :
    inferredLabel? sampleDb sampleConfigAny sampleSim 5 = some 1 ∧
    inferredLabel? sampleDb sampleConfigAny sampleSim 6 = some 0 ∧
    inferredLabel? sampleDb sampleConfigAny sampleSim 7 = some 0 := by
  have hf5 : sampleDb.findFact? 5 = some ⟨5, .te, 1, 20, [6, 3]⟩ := by decide
  have hf6 : sampleDb.findFact? 6 = some ⟨6, .te, 0, 10, [5]⟩ := by decide
  have hf7 : sampleDb.findFact? 7 = some ⟨7, .te, 1, 88, []⟩ := by decide
  have hf3 : sampleDb.findFact? 3 = some ⟨3, .va, 1, 20, [0]⟩ := by decide
  have hp : selectDiversePeers sampleDb 1 = [⟨2, .tr, 1, 99, []⟩, ⟨0, .tr, 0, 10, [1]⟩] := by
    decide
  have hn5 : neighborCandidates sampleDb sampleConfigAny sampleSim ⟨5, .te, 1, 20, [6, 3]⟩ =
      [(1, 1)] := by
    classical simp [neighborCandidates, sampleConfigAny, qualifyingNeighbors,
      qualifyingNeighborFacts, hf6, hf3, sampleSim]
  have hn6 : neighborCandidates sampleDb sampleConfigAny sampleSim ⟨6, .te, 0, 10, [5]⟩ = [] := by
    classical simp [neighborCandidates, sampleConfigAny, qualifyingNeighbors,
      qualifyingNeighborFacts, hf5]
  have hn7 : neighborCandidates sampleDb sampleConfigAny sampleSim ⟨7, .te, 1, 88, []⟩ = [] := by
    classical simp [neighborCandidates, sampleConfigAny, qualifyingNeighbors,
      qualifyingNeighborFacts]
  have hp6 : peerCandidates sampleDb sampleConfigAny sampleSim ⟨6, .te, 0, 10, [5]⟩ = [(0, 1)] := by
    classical simp [peerCandidates, sampleConfigAny, hp, sampleSim]
  have hp7 : peerCandidates sampleDb sampleConfigAny sampleSim ⟨7, .te, 1, 88, []⟩ = [] := by
    classical simp [peerCandidates, sampleConfigAny, hp, sampleSim]
  refine ⟨?_, ?_, ?_⟩
  · rw [inferredLabel?, hf5, sampleDb_mostFreqClass]; simp [hn5]; rfl
  · rw [inferredLabel?, hf6, sampleDb_mostFreqClass]; simp [hn6, hp6]
  · rw [inferredLabel?, hf7, sampleDb_mostFreqClass]; simp [hn7, hp7]
private theorem sample_inferred_none :
    inferredLabel? sampleDb sampleConfigNone sampleSim 5 = some 0 ∧
    inferredLabel? sampleDb sampleConfigNone sampleSim 6 = some 0 ∧
    inferredLabel? sampleDb sampleConfigNone sampleSim 7 = some 0 := by
  have hf5 : sampleDb.findFact? 5 = some ⟨5, .te, 1, 20, [6, 3]⟩ := by decide
  have hf6 : sampleDb.findFact? 6 = some ⟨6, .te, 0, 10, [5]⟩ := by decide
  have hf7 : sampleDb.findFact? 7 = some ⟨7, .te, 1, 88, []⟩ := by decide
  have hp : selectDiversePeers sampleDb 1 = [⟨2, .tr, 1, 99, []⟩, ⟨0, .tr, 0, 10, [1]⟩] := by
    decide
  have hp5 : peerCandidates sampleDb sampleConfigNone sampleSim ⟨5, .te, 1, 20, [6, 3]⟩ = [] := by
    classical simp [peerCandidates, sampleConfigNone, hp, sampleSim]
  have hp6 : peerCandidates sampleDb sampleConfigNone sampleSim ⟨6, .te, 0, 10, [5]⟩ =
      [(0, 1)] := by classical simp [peerCandidates, sampleConfigNone, hp, sampleSim]
  have hp7 : peerCandidates sampleDb sampleConfigNone sampleSim ⟨7, .te, 1, 88, []⟩ = [] := by
    classical simp [peerCandidates, sampleConfigNone, hp, sampleSim]
  refine ⟨?_, ?_, ?_⟩
  · rw [inferredLabel?_neighborKind_none rfl hf5 rfl sampleDb_mostFreqClass]; simp [hp5]
  · rw [inferredLabel?_neighborKind_none rfl hf6 rfl sampleDb_mostFreqClass]; simp [hp6]
  · rw [inferredLabel?_neighborKind_none rfl hf7 rfl sampleDb_mostFreqClass]; simp [hp7]
theorem sampleDb_accuracy_comparison :
    accuracy sampleDb sampleConfigAny sampleSim = (2 : ℝ) / 3 ∧
    accuracy sampleDb sampleConfigNone sampleSim = (1 : ℝ) / 3 := by
  have hte : sampleDb.testerFacts =
      [⟨5, .te, 1, 20, [6, 3]⟩, ⟨6, .te, 0, 10, [5]⟩, ⟨7, .te, 1, 88, []⟩] := by decide
  have hcard := sampleDb_splits.2.2.1
  have hf5 : sampleDb.findFact? 5 = some ⟨5, .te, 1, 20, [6, 3]⟩ := by decide
  have hf6 : sampleDb.findFact? 6 = some ⟨6, .te, 0, 10, [5]⟩ := by decide
  have hf7 : sampleDb.findFact? 7 = some ⟨7, .te, 1, 88, []⟩ := by decide
  have hia := sample_inferred_any; have hin := sample_inferred_none
  have hc1 : testCorrectCount sampleDb sampleConfigAny sampleSim = 2 := by
    simp [testCorrectCount, hte, correctPrediction, hf5, hf6, hf7, hia.1, hia.2.1, hia.2.2]
  have hc2 : testCorrectCount sampleDb sampleConfigNone sampleSim = 1 := by
    simp [testCorrectCount, hte, correctPrediction, hf5, hf6, hf7, hin.1, hin.2.1, hin.2.2]
  rw [accuracy_eq_div sampleConfigAny sampleSim (by omega),
    accuracy_eq_div sampleConfigNone sampleSim (by omega), hc1, hc2, hcard]; norm_num
end NonVacuityWitness
end StructuralTheoremsAndWitness
end Papers.arxiv_2208_03093
