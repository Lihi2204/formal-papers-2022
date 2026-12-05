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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Probability.UniformOn

import Papers.arxiv_2210_02301.BoundedDegreeTrees
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Randomized Greedy Tree-Packing Process (`GREEDY_EMBED`)

This module formalizes the randomized greedy embedding process `GREEDY_EMBED` and its
deferred-decisions probability space on `G(Fin n, p)` from Section 2.2 of `arXiv:2210.02301`:

1. **Configuration and transition (`GreedyEmbedConfig`, `greedyEmbedInit`, `greedyEmbedStep`,
   `greedyEmbedRun`)**: tracks revealed pairs, found graph edges, active/inactive reveal degrees
   (`revPlus`, `revMinus`), random root picks (`rootPicks`), active-vertex transitions
   (`activeHits`), active found edges (`foundPlus`), and completed tree embeddings into `Fin n`.
2. **Deterministic invariants**: proves edge-count bounds (`revealed.edgeSet.ncard ≤ step`,
   `found ≤ G ⊓ revealed`), faithful edge-disjoint embeddings of all completed prefix-ordered trees,
   the degree identity `revealed.degree v = revPlus v + revMinus v`, and the bounded-degree active
   edge bound `foundPlus v ≤ 3 * (rootPicks v + activeHits v)`.
## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 2.2 (lines 393–461):
  `GreedyEmbedConfig`, `greedyEmbedInit`, `greedyEmbedStep`, `greedyEmbedRun`,
  `greedyEmbedRun_revealed_and_found`, `greedyEmbedRun_embeddings_pack`,
  `greedyEmbedRun_rootPicks_le_count`, `greedyEmbedRun_foundPlus_le_three_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Finset ProbabilityTheory unitInterval

/-- Discrete measurable space on permutations `Equiv.Perm α`, scoped to this paper namespace. -/
scoped instance instMeasurableSpacePerm (α : Type*) : MeasurableSpace (Equiv.Perm α) := ⊤

open scoped Papers.arxiv_2210_02301

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Configuration, Candidate Selection, and Process Transitions -/

section ConfigAndStep

/-- Configuration of the randomized greedy tree-embedding algorithm `GREEDY_EMBED` on `n` host
vertices and `t`-vertex prefix-ordered trees. -/
@[ext]
structure GreedyEmbedConfig (n t : ℕ) where
  /-- Whether the algorithm failed after exhausting all available pairs at the active vertex. -/
  failed : Bool
  /-- Number of trees completed so far (and index of the currently active tree when `< M`). -/
  treeIdx : ℕ
  /-- Number of vertices already embedded in the current tree. -/
  curFilled : ℕ
  /-- Partial vertex embedding of the current tree `Fin t → Fin n`. -/
  curMap : Fin t → Fin n
  /-- Simple graph of all unordered pairs revealed so far. -/
  revealed : SimpleGraph (Fin n)
  /-- Simple graph of all edges of `G` found so far. -/
  found : SimpleGraph (Fin n)
  /-- Number of revealed pairs incident to each vertex while it was active. -/
  revPlus : Fin n → ℕ
  /-- Number of revealed pairs incident to each vertex while it was inactive. -/
  revMinus : Fin n → ℕ
  /-- Number of times each vertex was selected as the root of a tree. -/
  rootPicks : Fin n → ℕ
  /-- Number of times each vertex became active via finding an edge from another active vertex. -/
  activeHits : Fin n → ℕ
  /-- Number of edges of `G` found while each vertex was active. -/
  foundPlus : Fin n → ℕ
  /-- Recorded embeddings `Fin t ↪ Fin n` of completed trees. -/
  embeddings : ℕ → Option (Fin t ↪ Fin n)

instance instInhabitedGreedyEmbedConfig {n t : ℕ} [NeZero n] :
    Inhabited (GreedyEmbedConfig n t) where
  default :=
    { failed := false, treeIdx := 0, curFilled := 0, curMap := fun _ ↦ 0
      revealed := ⊥, found := ⊥, revPlus := fun _ ↦ 0, revMinus := fun _ ↦ 0
      rootPicks := fun _ ↦ 0, activeHits := fun _ ↦ 0, foundPlus := fun _ ↦ 0
      embeddings := fun _ ↦ none }

/-- Non-vacuity witness confirming `GreedyEmbedConfig n t` is inhabited whenever `n ≠ 0`. -/
theorem greedyEmbedConfig_nonempty (n t : ℕ) [NeZero n] : Nonempty (GreedyEmbedConfig n t) :=
  ⟨default⟩

/-- Available non-revealed neighbor candidates from the active vertex `w` avoiding the already
embedded prefix `{i : Fin t | i.val < curFilled}`. -/
noncomputable def availCandidates {n t : ℕ} (w : Fin n) (revealed : SimpleGraph (Fin n))
    (curFilled : ℕ) (curMap : Fin t → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦
    v ≠ w ∧ ¬ revealed.Adj w v ∧ ∀ i : Fin t, i.val < curFilled → curMap i ≠ v

/-- Definitional unfolding of `availCandidates`. -/
theorem availCandidates_def {n t : ℕ} (w : Fin n) (revealed : SimpleGraph (Fin n))
    (curFilled : ℕ) (curMap : Fin t → Fin n) :
    availCandidates w revealed curFilled curMap =
      Finset.univ.filter fun v : Fin n ↦
        v ≠ w ∧ ¬ revealed.Adj w v ∧ ∀ i : Fin t, i.val < curFilled → curMap i ≠ v := by
  rw [availCandidates]

@[simp]
theorem mem_availCandidates {n t : ℕ} {w v : Fin n} {revealed : SimpleGraph (Fin n)}
    {curFilled : ℕ} {curMap : Fin t → Fin n} :
    v ∈ availCandidates w revealed curFilled curMap ↔
      v ≠ w ∧ ¬ revealed.Adj w v ∧ ∀ i : Fin t, i.val < curFilled → curMap i ≠ v := by
  simp [availCandidates_def]

/-- First vertex in the permutation ordering `perm 0, perm 1, ..., perm (n - 1)` belonging to
`S`, or `none` if `S` is empty. -/
noncomputable def firstInPerm {n : ℕ} (perm : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Option (Fin n) :=
  let idxs := (Finset.univ : Finset (Fin n)).filter fun i ↦ perm i ∈ S
  if h : idxs.Nonempty then some (perm (idxs.min' h)) else none

/-- Definitional unfolding of `firstInPerm`. -/
theorem firstInPerm_def {n : ℕ} (perm : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    firstInPerm perm S =
      if h : ((Finset.univ : Finset (Fin n)).filter fun i ↦ perm i ∈ S).Nonempty then
        some (perm (((Finset.univ : Finset (Fin n)).filter fun i ↦ perm i ∈ S).min' h))
      else none := by
  rw [firstInPerm]

theorem firstInPerm_eq_none_iff {n : ℕ} (perm : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    firstInPerm perm S = none ↔ S = ∅ := by
  rw [firstInPerm_def]
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨i, hi⟩ := h; rw [Finset.mem_filter] at hi
    exact fun hS ↦ Finset.notMem_empty (perm i) (hS ▸ hi.2)
  · rw [Finset.not_nonempty_iff_eq_empty] at h; simp only [true_iff]
    refine Finset.eq_empty_of_forall_notMem fun v hv ↦ ?_
    have hmem : perm.symm v ∈ (Finset.univ.filter fun i ↦ perm i ∈ S) := by simpa using hv
    rw [h] at hmem; exact Finset.notMem_empty _ hmem

theorem mem_of_firstInPerm_eq_some {n : ℕ} {perm : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {v : Fin n} (hv : firstInPerm perm S = some v) : v ∈ S := by
  rw [firstInPerm_def] at hv
  split_ifs at hv with h
  injection hv with hv'
  exact hv' ▸ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

private lemma firstInPerm_mul_swap {n : ℕ} (perm : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    firstInPerm (Equiv.swap u v * perm) S = (firstInPerm perm S).map (Equiv.swap u v) := by
  have hfilt : ((Finset.univ : Finset (Fin n)).filter fun i ↦ (Equiv.swap u v * perm) i ∈ S) =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ perm i ∈ S) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Equiv.swap u v (perm i) ∈ S ↔ perm i ∈ S
    by_cases h1 : perm i = u
    · simp [h1, hu, hv]
    · by_cases h2 : perm i = v
      · simp [h2, hu, hv]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [firstInPerm_def, firstInPerm_def]; simp_rw [hfilt]; split_ifs <;> rfl

/-- Under the uniform distribution on `Equiv.Perm (Fin n)`, `firstInPerm perm S` chooses each
member `v ∈ S` with equal probability `(S.card : ℝ)⁻¹`. -/
theorem uniformOn_real_firstInPerm_eq {n : ℕ} {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
      {perm | firstInPerm perm S = some v} = (S.card : ℝ)⁻¹ := by
  let A : Fin n → Finset (Equiv.Perm (Fin n)) := fun u ↦
    Finset.univ.filter fun perm ↦ firstInPerm perm S = some u
  have hcard_eq : ∀ u ∈ S, (A u).card = (A v).card := fun u hu ↦ by
    have hbij : Finset.image (fun perm ↦ Equiv.swap u v * perm) (A u) = A v := by
      ext perm; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
      constructor
      · rintro ⟨perm₀, h0, rfl⟩
        rw [firstInPerm_mul_swap perm₀ S hu hv, h0]; simp
      · intro hp
        refine ⟨Equiv.swap u v * perm, ?_, by ext x; simp⟩
        rw [firstInPerm_mul_swap perm S hu hv, hp]; simp
    rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective (Equiv.swap u v))]
  have huniv : S.biUnion A = Finset.univ := by
    ext perm
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp
      fun h ↦ Finset.notMem_empty v ((firstInPerm_eq_none_iff perm S).mp h ▸ hv)
    exact ⟨u, mem_of_firstInPerm_eq_some hu, hu⟩
  have hsum : S.card * (A v).card = Fintype.card (Equiv.Perm (Fin n)) := by
    calc
      S.card * (A v).card = ∑ _u ∈ S, (A v).card := by simp
      _ = ∑ u ∈ S, (A u).card := Finset.sum_congr rfl fun u hu ↦ (hcard_eq u hu).symm
      _ = (S.biUnion A).card := (Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ by
          rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, A] at h1 h2
          exact hne (Option.some.inj (h1.2.symm.trans h2.2))).symm
      _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [huniv, Finset.card_univ]
  have hAv_pos : 0 < (A v).card := by
    have := Fintype.card_pos (α := Equiv.Perm (Fin n))
    by_contra h0; have : (A v).card = 0 := by omega
    rw [this, mul_zero] at hsum; omega
  have hmeas_set : {perm : Equiv.Perm (Fin n) | firstInPerm perm S = some v} = (A v : Set _) := by
    ext perm; simp [A]
  rw [measureReal_def, hmeas_set, uniformOn_univ,
    Measure.count_apply_finset' (MeasurableSet.of_discrete),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hsumR : (S.card : ℝ) * ((A v).card : ℝ) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hsum
  have hAvR : (0 : ℝ) < (A v).card := Nat.cast_pos.mpr hAv_pos
  rw [← hsumR, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm ((A v).card : ℝ),
    mul_assoc, mul_inv_cancel₀ hAvR.ne', mul_one]

/-- Initial configuration for `GREEDY_EMBED`: tree `0` starts at `roots 0` (`curFilled = 1` when
`0 < M`) with no revealed pairs or found edges. -/
def greedyEmbedInit {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n) :
    GreedyEmbedConfig n t :=
  { failed := false, treeIdx := 0, curFilled := 1, curMap := fun _ ↦ roots 0
    revealed := ⊥, found := ⊥, revPlus := fun _ ↦ 0, revMinus := fun _ ↦ 0
    rootPicks := fun v ↦ if 0 < M ∧ v = roots 0 then 1 else 0
    activeHits := fun _ ↦ 0, foundPlus := fun _ ↦ 0, embeddings := fun _ ↦ none }

/-- Definitional unfolding of `greedyEmbedInit`. -/
theorem greedyEmbedInit_def {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n) :
    greedyEmbedInit (n := n) (t := t) M roots =
      { failed := false, treeIdx := 0, curFilled := 1, curMap := fun _ ↦ roots 0
        revealed := ⊥, found := ⊥, revPlus := fun _ ↦ 0, revMinus := fun _ ↦ 0
        rootPicks := fun v ↦ if 0 < M ∧ v = roots 0 then 1 else 0
        activeHits := fun _ ↦ 0, foundPlus := fun _ ↦ 0, embeddings := fun _ ↦ none } := by
  rw [greedyEmbedInit]

/-- Update a `GreedyEmbedConfig` when the revealed pair `(w, v)` is an edge of `G`. -/
noncomputable def greedyEmbedOnFound {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    GreedyEmbedConfig n t :=
  let cfg' : GreedyEmbedConfig n t :=
    { cfg with
      revealed := cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
      found := cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
      revPlus := Function.update cfg.revPlus w (cfg.revPlus w + 1)
      revMinus := Function.update cfg.revMinus v (cfg.revMinus v + 1)
      foundPlus := Function.update cfg.foundPlus w (cfg.foundPlus w + 1)
      activeHits := Function.update cfg.activeHits v (cfg.activeHits v + 1) }
  let curMap' := Function.update cfg.curMap ⟨cfg.curFilled, ht⟩ v
  if cfg.curFilled + 1 < t then
    { cfg' with curFilled := cfg.curFilled + 1, curMap := curMap' }
  else
    let embeddings' := Function.update cfg.embeddings cfg.treeIdx
      (if hinj : Function.Injective curMap' then some ⟨curMap', hinj⟩ else none)
    if hnext : cfg.treeIdx + 1 < M ∧ cfg.treeIdx + 1 ≤ N then
      let r := roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩
      { cfg' with
        failed := false, treeIdx := cfg.treeIdx + 1, curFilled := 1, curMap := fun _ ↦ r
        rootPicks := Function.update cfg.rootPicks r (cfg.rootPicks r + 1)
        embeddings := embeddings' }
    else
      { cfg' with
        failed := false, treeIdx := cfg.treeIdx + 1, curFilled := 0, curMap := curMap'
        embeddings := embeddings' }

/-- Revealed graph after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_revealed {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).revealed =
      cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)} := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Found-edge graph after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_found {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).found =
      cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)} := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Active reveal counts after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_revPlus {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).revPlus =
      Function.update cfg.revPlus w (cfg.revPlus w + 1) := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Inactive reveal counts after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_revMinus {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).revMinus =
      Function.update cfg.revMinus v (cfg.revMinus v + 1) := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Active found-edge counts after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_foundPlus {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).foundPlus =
      Function.update cfg.foundPlus w (cfg.foundPlus w + 1) := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Active-hit counts after `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_activeHits {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n) :
    (greedyEmbedOnFound M roots cfg ht w v).activeHits =
      Function.update cfg.activeHits v (cfg.activeHits v + 1) := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> rfl

/-- Monotonicity of `rootPicks` under `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_rootPicks_le {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v u : Fin n) :
    cfg.rootPicks u ≤ (greedyEmbedOnFound M roots cfg ht w v).rootPicks u := by
  dsimp only [greedyEmbedOnFound]
  by_cases hrem : cfg.curFilled + 1 < t
  · simp [hrem]
  · by_cases hnext : cfg.treeIdx + 1 < M ∧ cfg.treeIdx + 1 ≤ N
    · simp only [hrem, ↓reduceIte, hnext, and_self, ↓reduceDIte]
      by_cases hu : u = roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩ <;> simp [hu]
    · simp only [hrem, ↓reduceIte, hnext, ↓reduceDIte, le_rfl]

/-- Failure flag preservation under `greedyEmbedOnFound`. -/
theorem greedyEmbedOnFound_failed {n t N : ℕ} (M : ℕ) (roots : Fin (N + 1) → Fin n)
    (cfg : GreedyEmbedConfig n t) (ht : cfg.curFilled < t) (w v : Fin n)
    (hf : cfg.failed = false) :
    (greedyEmbedOnFound M roots cfg ht w v).failed = false := by
  dsimp only [greedyEmbedOnFound]; split_ifs <;> simp [hf]

/-- Single transition step of `GREEDY_EMBED` using graph `G`, parent indices `parent`, fresh
roots `roots`, and a candidate-ordering permutation `perm`. -/
noncomputable def greedyEmbedStep {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) (cfg : GreedyEmbedConfig n t) :
    GreedyEmbedConfig n t :=
  if hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t then
    let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
    let avail := availCandidates w cfg.revealed cfg.curFilled cfg.curMap
    match firstInPerm perm avail with
    | none => { cfg with failed := true }
    | some v =>
      if G.Adj w v then
        greedyEmbedOnFound M roots cfg hrun.2.2.2 w v
      else
        { cfg with
          revealed := cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
          revPlus := Function.update cfg.revPlus w (cfg.revPlus w + 1)
          revMinus := Function.update cfg.revMinus v (cfg.revMinus v + 1) }
  else
    cfg

/-- `greedyEmbedStep` is the identity when the process is not active. -/
theorem greedyEmbedStep_of_not_run {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) {cfg : GreedyEmbedConfig n t}
    (hrun : ¬ (cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t)) :
    greedyEmbedStep G parent roots perm cfg = cfg := by
  rw [greedyEmbedStep]; simp only [hrun, ↓reduceDIte]

/-- `greedyEmbedStep` marks the configuration failed when no candidate vertex is available. -/
theorem greedyEmbedStep_of_none {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) {cfg : GreedyEmbedConfig n t}
    (hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t)
    (hpick : firstInPerm perm (availCandidates
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩))
      cfg.revealed cfg.curFilled cfg.curMap) = none) :
    greedyEmbedStep G parent roots perm cfg = { cfg with failed := true } := by
  rw [greedyEmbedStep]; simp only [hrun, and_self, ↓reduceDIte]; rw [hpick]

/-- `greedyEmbedStep` calls `greedyEmbedOnFound` when the chosen candidate is adjacent. -/
theorem greedyEmbedStep_of_adj {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) {cfg : GreedyEmbedConfig n t}
    (hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t)
    {v : Fin n} (hpick : firstInPerm perm (availCandidates
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩))
      cfg.revealed cfg.curFilled cfg.curMap) = some v)
    (hG : G.Adj (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)) v) :
    greedyEmbedStep G parent roots perm cfg = greedyEmbedOnFound M roots cfg hrun.2.2.2
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)) v := by
  rw [greedyEmbedStep]; simp only [hrun, and_self, ↓reduceDIte]
  rw [hpick]; simp only [hG, ↓reduceIte]

/-- `greedyEmbedStep` records a non-edge reveal when the chosen candidate is not adjacent. -/
theorem greedyEmbedStep_of_not_adj {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perm : Equiv.Perm (Fin n)) {cfg : GreedyEmbedConfig n t}
    (hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t)
    {v : Fin n} (hpick : firstInPerm perm (availCandidates
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩))
      cfg.revealed cfg.curFilled cfg.curMap) = some v)
    (hG : ¬ G.Adj
      (cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)) v) :
    greedyEmbedStep G parent roots perm cfg =
      let w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      { cfg with
        revealed := cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
        revPlus := Function.update cfg.revPlus w (cfg.revPlus w + 1)
        revMinus := Function.update cfg.revMinus v (cfg.revMinus v + 1) } := by
  rw [greedyEmbedStep]; simp only [hrun, and_self, ↓reduceDIte]
  rw [hpick]; simp only [hG, ↓reduceIte]

/-- Prefix execution of `GREEDY_EMBED` for `k` steps (`k ≤ N`). -/
noncomputable def greedyEmbedRunPrefix {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) : ℕ → GreedyEmbedConfig n t
  | 0 => greedyEmbedInit M roots
  | k + 1 =>
    if hk : k < N then
      greedyEmbedStep G parent roots (perms ⟨k, hk⟩)
        (greedyEmbedRunPrefix G parent roots perms k)
    else
      greedyEmbedRunPrefix G parent roots perms k

@[simp]
theorem greedyEmbedRunPrefix_zero {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) :
    greedyEmbedRunPrefix G parent roots perms 0 = greedyEmbedInit M roots := by
  rw [greedyEmbedRunPrefix]

@[simp]
theorem greedyEmbedRunPrefix_succ {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) {k : ℕ} (hk : k < N) :
    greedyEmbedRunPrefix G parent roots perms (k + 1) =
      greedyEmbedStep G parent roots (perms ⟨k, hk⟩)
        (greedyEmbedRunPrefix G parent roots perms k) := by
  rw [greedyEmbedRunPrefix]
  simp only [hk, ↓reduceDIte]

/-- Full `N`-step execution of `GREEDY_EMBED`. -/
noncomputable def greedyEmbedRun {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) : GreedyEmbedConfig n t :=
  greedyEmbedRunPrefix G parent roots perms N

/-- Definitional unfolding of `greedyEmbedRun`. -/
theorem greedyEmbedRun_def {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) :
    greedyEmbedRun G parent roots perms = greedyEmbedRunPrefix G parent roots perms N := by
  rw [greedyEmbedRun]

end ConfigAndStep

/-! ### 2. Deterministic Edge-Disjointness and Degree Invariants -/

section DeterministicInvariants

/-- Adjacency characterization for adding a single edge `{s(w, v)}` to a graph. -/
theorem adj_sup_fromEdgeSet_singleton {n : ℕ} (H : SimpleGraph (Fin n)) {w v x y : Fin n}
    (hne : w ≠ v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).Adj x y ↔ H.Adj x y ∨ s(x, y) = s(w, v) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq]
  refine or_congr_right ⟨And.left, fun heq ↦ ⟨heq, fun hxy ↦ ?_⟩⟩
  subst hxy; rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

/-- Edge set after adding a single edge `{s(w, v)}` to a graph. -/
theorem edgeSet_sup_fromEdgeSet_singleton {n : ℕ} (H : SimpleGraph (Fin n)) {w v : Fin n}
    (hne : w ≠ v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet = insert s(w, v) H.edgeSet := by
  ext e; induction e using Sym2.inductionOn with
  | _ x y => simp only [mem_edgeSet, adj_sup_fromEdgeSet_singleton H hne, Set.mem_insert_iff]; tauto

/-- Edge count increases by `1` when adding a new edge `{s(w, v)}`. -/
theorem ncard_edgeSet_sup_fromEdgeSet_singleton {n : ℕ} (H : SimpleGraph (Fin n))
    {w v : Fin n} (hne : w ≠ v) (hnadj : ¬ H.Adj w v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  rw [edgeSet_sup_fromEdgeSet_singleton H hne,
    Set.ncard_insert_of_notMem (by simpa [mem_edgeSet] using hnadj) (Set.toFinite _)]

private lemma degree_sup_fromEdgeSet_singleton {n : ℕ} (H : SimpleGraph (Fin n)) {w v : Fin n}
    (hne : w ≠ v) (hnadj : ¬ H.Adj w v) (u : Fin n) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).degree u =
      H.degree u + (if u = w then 1 else 0) + (if u = v then 1 else 0) := by
  set H' := H ⊔ SimpleGraph.fromEdgeSet {s(w, v)}
  have hadj : ∀ z, H'.Adj u z ↔ H.Adj u z ∨ (u = w ∧ z = v) ∨ (u = v ∧ z = w) := fun z ↦ by
    simp [H', adj_sup_fromEdgeSet_singleton H hne]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases huw : u = w
  · subst huw
    have hnf : H'.neighborFinset u = insert v (H.neighborFinset u) := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, hadj, hne, false_and, or_false,
        true_and]; tauto
    rw [hnf, Finset.card_insert_of_notMem (by simpa [mem_neighborFinset] using hnadj)]; simp [hne]
  · by_cases huv : u = v
    · subst huv
      have hnf : H'.neighborFinset u = insert w (H.neighborFinset u) := by
        ext z; simp only [mem_neighborFinset, Finset.mem_insert, hadj, huw, false_and, false_or,
          true_and]; tauto
      rw [hnf, Finset.card_insert_of_notMem (by simpa [mem_neighborFinset, adj_comm] using hnadj)]
      simp [huw]
    · have hnf : H'.neighborFinset u = H.neighborFinset u := by
        ext z; simp [mem_neighborFinset, hadj, huw, huv]
      rw [hnf]; simp [huw, huv]

/-- Lower bound on the number of available candidates at an active vertex `w`. -/
theorem availCandidates_card_ge {n t : ℕ} (w : Fin n) (revealed : SimpleGraph (Fin n))
    (curFilled : ℕ) (curMap : Fin t → Fin n) :
    n - (1 + revealed.degree w + curFilled) ≤
      (availCandidates w revealed curFilled curMap).card := by
  let pref : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ i.val < curFilled
  let bad : Finset (Fin n) := insert w (revealed.neighborFinset w ∪ pref.image curMap)
  have hsub :
      (Finset.univ : Finset (Fin n)) \ availCandidates w revealed curFilled curMap ⊆ bad := by
    intro v hv; rw [Finset.mem_sdiff, mem_availCandidates] at hv
    have hnot := hv.2; push Not at hnot
    by_cases hvw : v = w
    · subst hvw; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
      by_cases hadj : revealed.Adj w v
      · exact Or.inl (by simpa [mem_neighborFinset] using hadj)
      · obtain ⟨i, hi, hmap⟩ := hnot hvw hadj
        exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hmap⟩)
  have hpref_card : pref.card ≤ curFilled := by
    have hinj : Set.InjOn Fin.val (pref : Set (Fin t)) := fun _ _ _ _ h ↦ Fin.ext h
    have hmap : ∀ i ∈ pref, i.val ∈ Finset.range curFilled := fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card_of_injOn Fin.val hmap hinj).trans_eq (Finset.card_range curFilled)
  have hbad_card : bad.card ≤ 1 + revealed.degree w + curFilled := by
    calc
      bad.card ≤ 1 + (revealed.neighborFinset w ∪ pref.image curMap).card :=
        (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + ((revealed.neighborFinset w).card + (pref.image curMap).card) := by
        gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + (revealed.degree w + pref.card) := by
        rw [card_neighborFinset_eq_degree]; gcongr; exact Finset.card_image_le
      _ ≤ 1 + revealed.degree w + curFilled := by omega
  have huniv := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (availCandidates w revealed curFilled curMap))
  have hle := (Finset.card_le_card hsub).trans hbad_card
  rw [Finset.card_univ, Fintype.card_fin] at huniv; omega

private lemma greedyEmbedRunPrefix_degree_eq {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin M → Fin (t - 1) → Fin t) (roots : Fin (N + 1) → Fin n)
    (perms : Fin N → Equiv.Perm (Fin n)) :
    ∀ k ≤ N, ∀ v : Fin n,
      (greedyEmbedRunPrefix G parent roots perms k).revealed.degree v =
        (greedyEmbedRunPrefix G parent roots perms k).revPlus v +
          (greedyEmbedRunPrefix G parent roots perms k).revMinus v
  | 0, _, v => by
    simp only [greedyEmbedRunPrefix_zero, greedyEmbedInit]
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun _ hx ↦ by rw [mem_neighborFinset] at hx; exact hx
  | k + 1, hk, v => by
    have hk_lt : k < N := hk
    have ih := greedyEmbedRunPrefix_degree_eq G parent roots perms k (Nat.le_of_succ_le hk) v
    rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
    set cfg := greedyEmbedRunPrefix G parent roots perms k
    by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
    · set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
      cases hpick : firstInPerm (perms ⟨k, hk_lt⟩)
          (availCandidates w cfg.revealed cfg.curFilled cfg.curMap) with
      | none => rw [greedyEmbedStep_of_none G parent roots _ hrun hpick]; exact ih
      | some u =>
        obtain ⟨huw, hnrev, _⟩ := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hpick)
        have hdeg : (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, u)}).degree v =
            Function.update cfg.revPlus w (cfg.revPlus w + 1) v +
              Function.update cfg.revMinus u (cfg.revMinus u + 1) v := by
          rw [degree_sup_fromEdgeSet_singleton cfg.revealed huw.symm hnrev v, ih]
          by_cases hvw : v = w <;> by_cases hvu : v = u <;>
            simp [hvw, hvu, huw, huw.symm] <;> omega
        by_cases hG : G.Adj w u
        · rw [greedyEmbedStep_of_adj G parent roots _ hrun hpick hG,
            greedyEmbedOnFound_revealed, greedyEmbedOnFound_revPlus, greedyEmbedOnFound_revMinus]
          convert hdeg
        · rw [greedyEmbedStep_of_not_adj G parent roots _ hrun hpick hG]; convert hdeg
    · rw [greedyEmbedStep_of_not_run G parent roots _ hrun]; exact ih

private structure PrefixInv {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (k : ℕ) (cfg : GreedyEmbedConfig n t) : Prop where
  revealed_ncard : cfg.revealed.edgeSet.ncard ≤ k
  found_le_inf : cfg.found ≤ G ⊓ cfg.revealed
  treeIdx_le_step : cfg.treeIdx ≤ k
  treeIdx_le_M : cfg.treeIdx ≤ M
  curFilled_bounds : cfg.treeIdx < M → 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
  curMap_inj : cfg.treeIdx < M → Set.InjOn cfg.curMap {i : Fin t | i.val < cfg.curFilled}
  cur_edges : ∀ hm : cfg.treeIdx < M, ∀ i j : Fin t, i.val < j.val → j.val < cfg.curFilled →
    (T ⟨cfg.treeIdx, hm⟩).Adj i j → cfg.found.Adj (cfg.curMap i) (cfg.curMap j)
  done_emb : ∀ m : Fin M, m.val < cfg.treeIdx →
    ∃ emb : Fin t ↪ Fin n, cfg.embeddings m.val = some emb ∧ (T m).map emb ≤ cfg.found
  cur_disjoint : ∀ m : Fin M, m.val < cfg.treeIdx → ∀ emb : Fin t ↪ Fin n,
    cfg.embeddings m.val = some emb → ∀ hm : cfg.treeIdx < M, ∀ i j : Fin t,
    i.val < j.val → j.val < cfg.curFilled → (T ⟨cfg.treeIdx, hm⟩).Adj i j →
    ¬ ((T m).map emb).Adj (cfg.curMap i) (cfg.curMap j)
  done_disjoint : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → m₁.val < cfg.treeIdx → m₂.val < cfg.treeIdx →
    ∀ emb₁ emb₂ : Fin t ↪ Fin n, cfg.embeddings m₁.val = some emb₁ →
    cfg.embeddings m₂.val = some emb₂ → Disjoint ((T m₁).map emb₁) ((T m₂).map emb₂)
  found_ncard_eq : cfg.found.edgeSet.ncard =
    cfg.treeIdx * (t - 1) + (if cfg.treeIdx < M then cfg.curFilled - 1 else 0)
  rootPicks_eq : ∀ v : Fin n, cfg.rootPicks v =
    #((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
      (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ cfg.treeIdx ∧ m.val < M) ∧ roots m = v)

private lemma prefixInv_zero {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (ht : 2 ≤ t) :
    PrefixInv G T parent roots 0 (greedyEmbedInit M roots) where
  revealed_ncard := by simp [greedyEmbedInit]
  found_le_inf := by simp [greedyEmbedInit]
  treeIdx_le_step := by simp [greedyEmbedInit]
  treeIdx_le_M := by simp [greedyEmbedInit]
  curFilled_bounds _ := by simp [greedyEmbedInit]; omega
  curMap_inj _ i hi j hj _ := by
    simp only [Set.mem_ofPred_eq, greedyEmbedInit] at hi hj; exact Fin.ext (by omega)
  cur_edges _ i j _ hj := by simp [greedyEmbedInit] at hj; omega
  done_emb m hm := by simp [greedyEmbedInit] at hm
  cur_disjoint m hm := by simp [greedyEmbedInit] at hm
  done_disjoint m₁ _ _ hm₁ := by simp [greedyEmbedInit] at hm₁
  found_ncard_eq := by simp only [greedyEmbedInit]; split_ifs <;> simp
  rootPicks_eq v := by
    change (if 0 < M ∧ v = roots 0 then 1 else 0) = _
    split_ifs with hc
    · symm; rw [Finset.card_eq_one]
      refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hc], fun m hm ↦ ?_⟩⟩
      rcases (Finset.mem_filter.mp hm).2.1 with ⟨h0, _⟩ | ⟨h1, hle, _⟩
      · exact Fin.ext h0
      · change m.val ≤ 0 at hle; omega
    · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro m _ ⟨⟨h0, hM⟩ | ⟨_, hle, _⟩, hr⟩
      · exact hc ⟨hM, by rw [← hr, show m = 0 from Fin.ext h0]⟩
      · change m.val ≤ 0 at hle; omega

private lemma prefixInv_succ_same {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) {k : ℕ} {cfg : GreedyEmbedConfig n t}
    (inv : PrefixInv G T parent roots k cfg) (b : Bool) :
    PrefixInv G T parent roots (k + 1) { cfg with failed := b } :=
  { inv with
    revealed_ncard := inv.revealed_ncard.trans (Nat.le_succ k)
    treeIdx_le_step := inv.treeIdx_le_step.trans (Nat.le_succ k) }

private lemma rootPicks_filter_insert {n N M : ℕ} (roots : Fin (N + 1) → Fin n) (idx : ℕ)
    (hidx1 : idx + 1 < M) (hidxN : idx + 1 ≤ N) (u : Fin n) :
    #((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
      (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx + 1 ∧ m.val < M) ∧ roots m = u) =
    Function.update (fun x ↦ #((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
      (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx ∧ m.val < M) ∧ roots m = x))
      (roots ⟨idx + 1, Nat.lt_succ_of_le hidxN⟩)
      (#((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
        (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx ∧ m.val < M) ∧
          roots m = roots ⟨idx + 1, Nat.lt_succ_of_le hidxN⟩) + 1) u := by
  let i₀ : Fin (N + 1) := ⟨idx + 1, Nat.lt_succ_of_le hidxN⟩
  have hnot : i₀ ∉ (Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
      (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx ∧ m.val < M) ∧ roots m = u := by simp [i₀]
  by_cases hur : u = roots i₀
  · subst hur
    have hS : ((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
        (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx + 1 ∧ m.val < M) ∧ roots m = roots i₀) =
        insert i₀ ((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
          (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx ∧ m.val < M) ∧
            roots m = roots i₀) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, i₀]
      refine ⟨fun ⟨h, hr⟩ ↦ ?_, fun hm ↦ ?_⟩
      · rcases h with h0 | ⟨h1, h2, h3⟩
        · exact Or.inr ⟨Or.inl h0, hr⟩
        · by_cases hm : m.val = idx + 1
          · exact Or.inl hm
          · exact Or.inr ⟨Or.inr ⟨h1, by omega, h3⟩, hr⟩
      · rcases hm with hm | ⟨h, hr⟩
        · exact ⟨Or.inr ⟨by omega, hm.le, by omega⟩, by rw [show m = i₀ from Fin.ext hm]⟩
        · exact ⟨h.elim Or.inl fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, by omega, h3⟩, hr⟩
    rw [Function.update_self, hS, Finset.card_insert_of_notMem hnot]
  · have hS : ((Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
        (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx + 1 ∧ m.val < M) ∧ roots m = u) =
        (Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
          (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ idx ∧ m.val < M) ∧ roots m = u := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h, hr⟩ ↦ ⟨h.elim Or.inl fun ⟨h1, h2, h3⟩ ↦ ?_, hr⟩,
        fun ⟨h, hr⟩ ↦ ⟨h.elim Or.inl fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1, by omega, h3⟩, hr⟩⟩
      by_cases hm : m.val = idx + 1
      · exact absurd (hr.symm.trans (congrArg roots (Fin.ext hm))) hur
      · exact Or.inr ⟨h1, by omega, h3⟩
    rw [Function.update_of_ne hur, hS]

private lemma prefixInv_step {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (perm : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < N) {cfg : GreedyEmbedConfig n t}
    (inv : PrefixInv G T parent roots k cfg) :
    PrefixInv G T parent roots (k + 1) (greedyEmbedStep G parent roots perm cfg) := by
  rw [greedyEmbedStep]
  split_ifs with hrun
  · dsimp only
    set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
    cases hpick : firstInPerm perm (availCandidates w cfg.revealed cfg.curFilled cfg.curMap) with
    | none => exact prefixInv_succ_same G T parent roots inv true
    | some v =>
      obtain ⟨hvw, hnrev, hfresh⟩ := mem_availCandidates.mp (mem_of_firstInPerm_eq_some hpick)
      have hne : w ≠ v := hvw.symm
      have hrev_ncard :
          (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet.ncard ≤ k + 1 := by
        rw [ncard_edgeSet_sup_fromEdgeSet_singleton cfg.revealed hne hnrev]
        exact Nat.add_le_add_right inv.revealed_ncard 1
      by_cases hG : G.Adj w v
      · simp only [hG, ↓reduceIte]
        have hfound_le : cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)} ≤
            G ⊓ (cfg.revealed ⊔ SimpleGraph.fromEdgeSet {s(w, v)}) := by
          intro x y hxy
          rw [adj_sup_fromEdgeSet_singleton cfg.found hne] at hxy
          rw [inf_adj, adj_sup_fromEdgeSet_singleton cfg.revealed hne]
          rcases hxy with hf | heq
          · exact ⟨(inv.found_le_inf hf).1, Or.inl (inv.found_le_inf hf).2⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hG, Or.inr rfl⟩
            · exact ⟨hG.symm, Or.inr Sym2.eq_swap⟩
        have hnf_found : ¬ cfg.found.Adj w v := fun hf ↦ hnrev (inv.found_le_inf hf).2
        have hfound_ncard :
            (cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).edgeSet.ncard =
              cfg.found.edgeSet.ncard + 1 :=
          ncard_edgeSet_sup_fromEdgeSet_singleton cfg.found hne hnf_found
        let curMap' := Function.update cfg.curMap ⟨cfg.curFilled, hrun.2.2.2⟩ v
        have hcurMap'_lt : ∀ i : Fin t, i.val < cfg.curFilled → curMap' i = cfg.curMap i := by
          intro i hi; dsimp only [curMap']; rw [Function.update_of_ne]
          intro hEq; have hval := congrArg Fin.val hEq; dsimp at hval; omega
        have hcurMap'_inj : Set.InjOn curMap' {i : Fin t | i.val < cfg.curFilled + 1} := by
          intro i hi j hj hij; simp only [Set.mem_ofPred_eq] at hi hj
          by_cases hic : i.val < cfg.curFilled <;> by_cases hjc : j.val < cfg.curFilled
          · rw [hcurMap'_lt i hic, hcurMap'_lt j hjc] at hij
            exact inv.curMap_inj hrun.2.1 hic hjc hij
          · have hj_eq : j = ⟨cfg.curFilled, hrun.2.2.2⟩ := Fin.ext (by dsimp; omega)
            rw [hcurMap'_lt i hic, hj_eq] at hij
            simp only [curMap', Function.update_self] at hij; exact (hfresh i hic hij).elim
          · have hi_eq : i = ⟨cfg.curFilled, hrun.2.2.2⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq, hcurMap'_lt j hjc] at hij
            simp only [curMap', Function.update_self] at hij; exact (hfresh j hjc hij.symm).elim
          · exact Fin.ext (by omega)
        have hparent_edge : ∀ i j : Fin t, i.val < j.val → ¬ j.val < cfg.curFilled →
            j.val < cfg.curFilled + 1 → (T ⟨cfg.treeIdx, hrun.2.1⟩).Adj i j →
            curMap' i = w ∧ curMap' j = v := by
          intro i j hij hj hj1 hTij
          have hj_eq : j = ⟨cfg.curFilled, hrun.2.2.2⟩ := Fin.ext (by dsimp; omega)
          have hi_eq : i = parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩ := by
            obtain ⟨_, hp⟩ := (hadj ⟨cfg.treeIdx, hrun.2.1⟩ i j hij).mp hTij
            rw [hp]; congr 1; ext; simp [hj_eq]
          have hic : i.val < cfg.curFilled := by
            rw [hi_eq]; have := hparent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩
            dsimp at this; omega
          exact ⟨by rw [hcurMap'_lt i hic, hi_eq], by rw [hj_eq]; simp [curMap']⟩
        have hcur_edges' : ∀ i j : Fin t, i.val < j.val → j.val < cfg.curFilled + 1 →
            (T ⟨cfg.treeIdx, hrun.2.1⟩).Adj i j →
            (cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)}).Adj (curMap' i) (curMap' j) := by
          intro i j hij hj hTij
          by_cases hjc : j.val < cfg.curFilled
          · rw [hcurMap'_lt i (hij.trans hjc), hcurMap'_lt j hjc]
            exact Or.inl (inv.cur_edges hrun.2.1 i j hij hjc hTij)
          · obtain ⟨hiw, hjv⟩ := hparent_edge i j hij hjc hj hTij
            rw [hiw, hjv]; exact (adj_sup_fromEdgeSet_singleton cfg.found hne).mpr (Or.inr rfl)
        have hcur_disj' : ∀ m : Fin M, m.val < cfg.treeIdx → ∀ emb : Fin t ↪ Fin n,
            cfg.embeddings m.val = some emb → ∀ i j : Fin t, i.val < j.val →
            j.val < cfg.curFilled + 1 → (T ⟨cfg.treeIdx, hrun.2.1⟩).Adj i j →
            ¬ ((T m).map emb).Adj (curMap' i) (curMap' j) := by
          intro m hm emb hemb i j hij hj hTij
          by_cases hjc : j.val < cfg.curFilled
          · rw [hcurMap'_lt i (hij.trans hjc), hcurMap'_lt j hjc]
            exact inv.cur_disjoint m hm emb hemb hrun.2.1 i j hij hjc hTij
          · obtain ⟨hiw, hjv⟩ := hparent_edge i j hij hjc hj hTij
            rw [hiw, hjv]; intro hmap
            obtain ⟨emb', hemb', hle⟩ := inv.done_emb m hm
            rw [hemb] at hemb'; injection hemb' with hemb''; subst hemb''
            exact hnrev (inv.found_le_inf (hle hmap)).2
        simp only [greedyEmbedOnFound]
        by_cases hrem : cfg.curFilled + 1 < t
        · simp only [hrem, ↓reduceIte]
          exact
            { revealed_ncard := hrev_ncard
              found_le_inf := hfound_le
              treeIdx_le_step := inv.treeIdx_le_step.trans (Nat.le_succ k)
              treeIdx_le_M := inv.treeIdx_le_M
              curFilled_bounds := fun _ ↦ ⟨Nat.succ_pos cfg.curFilled, hrem⟩
              curMap_inj := fun _ ↦ hcurMap'_inj
              cur_edges := fun _ ↦ hcur_edges'
              done_emb := fun m hm ↦ by
                obtain ⟨emb, hemb, hle⟩ := inv.done_emb m hm
                exact ⟨emb, hemb, hle.trans le_sup_left⟩
              cur_disjoint := fun m hm emb hemb _ ↦ hcur_disj' m hm emb hemb
              done_disjoint := inv.done_disjoint
              found_ncard_eq := by
                rw [hfound_ncard, inv.found_ncard_eq]; simp only [hrun.2.1, ↓reduceIte]; omega
              rootPicks_eq := inv.rootPicks_eq }
        · simp only [hrem, ↓reduceIte]
          have hcf_eq : cfg.curFilled + 1 = t := by omega
          have hinj_full : Function.Injective curMap' := fun i j hij ↦
            hcurMap'_inj (by change i.val < cfg.curFilled + 1; omega)
              (by change j.val < cfg.curFilled + 1; omega) hij
          let embNew : Fin t ↪ Fin n := ⟨curMap', hinj_full⟩
          have hemb_new :
              (if hinj : Function.Injective curMap' then some ⟨curMap', hinj⟩ else none) =
                some embNew := by simp only [hinj_full, ↓reduceDIte]; rfl
          have hT_new : (T ⟨cfg.treeIdx, hrun.2.1⟩).map embNew ≤
              cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)} := by
            intro x y hxy; rw [SimpleGraph.map_adj] at hxy; obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
            rcases lt_or_gt_of_ne hab.ne with hlt | hlt
            · exact hcur_edges' a b hlt (by omega) hab
            · exact (hcur_edges' b a hlt (by omega) hab.symm).symm
          have hdisj_new : ∀ m : Fin M, m.val < cfg.treeIdx → ∀ emb : Fin t ↪ Fin n,
              cfg.embeddings m.val = some emb →
              Disjoint ((T m).map emb) ((T ⟨cfg.treeIdx, hrun.2.1⟩).map embNew) := by
            intro m hm emb hemb; rw [SimpleGraph.disjoint_left]; intro x y hxm hyn
            rw [SimpleGraph.map_adj] at hyn; obtain ⟨a, b, hab, rfl, rfl⟩ := hyn
            rcases lt_or_gt_of_ne hab.ne with hlt | hlt
            · exact hcur_disj' m hm emb hemb a b hlt (by omega) hab hxm
            · exact hcur_disj' m hm emb hemb b a hlt (by omega) hab.symm hxm.symm
          have hdone_emb : ∀ m : Fin M, m.val < cfg.treeIdx + 1 →
              ∃ emb : Fin t ↪ Fin n,
                Function.update cfg.embeddings cfg.treeIdx
                  (if hinj : Function.Injective curMap' then some ⟨curMap', hinj⟩ else none)
                  m.val = some emb ∧
                (T m).map emb ≤ cfg.found ⊔ SimpleGraph.fromEdgeSet {s(w, v)} := fun m hm ↦ by
            by_cases hmeq : m.val = cfg.treeIdx
            · obtain rfl : m = ⟨cfg.treeIdx, hrun.2.1⟩ := Fin.ext hmeq
              exact ⟨embNew, by rw [Function.update_self, hemb_new], hT_new⟩
            · obtain ⟨emb, hemb, hle⟩ := inv.done_emb m (by omega)
              exact ⟨emb, by rw [Function.update_of_ne hmeq, hemb], hle.trans le_sup_left⟩
          have hdone_disj : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → m₁.val < cfg.treeIdx + 1 →
              m₂.val < cfg.treeIdx + 1 → ∀ emb₁ emb₂ : Fin t ↪ Fin n,
              Function.update cfg.embeddings cfg.treeIdx
                (if hinj : Function.Injective curMap' then some ⟨curMap', hinj⟩ else none)
                m₁.val = some emb₁ →
              Function.update cfg.embeddings cfg.treeIdx
                (if hinj : Function.Injective curMap' then some ⟨curMap', hinj⟩ else none)
                m₂.val = some emb₂ →
              Disjoint ((T m₁).map emb₁) ((T m₂).map emb₂) := by
            intro m₁ m₂ hne12 hm₁ hm₂ emb₁ emb₂ he₁ he₂
            by_cases h1 : m₁.val = cfg.treeIdx
            · obtain rfl : m₁ = ⟨cfg.treeIdx, hrun.2.1⟩ := Fin.ext h1
              rw [Function.update_self, hemb_new] at he₁
              rw [Function.update_of_ne (Fin.val_ne_of_ne hne12.symm)] at he₂
              injection he₁ with he₁'; subst he₁'
              exact (hdisj_new m₂ (by have := Fin.val_ne_of_ne hne12; omega) emb₂ he₂).symm
            · by_cases h2 : m₂.val = cfg.treeIdx
              · obtain rfl : m₂ = ⟨cfg.treeIdx, hrun.2.1⟩ := Fin.ext h2
                rw [Function.update_of_ne h1] at he₁; rw [Function.update_self, hemb_new] at he₂
                injection he₂ with he₂'; subst he₂'
                exact hdisj_new m₁ (by omega) emb₁ he₁
              · rw [Function.update_of_ne h1] at he₁; rw [Function.update_of_ne h2] at he₂
                exact inv.done_disjoint m₁ m₂ hne12 (by omega) (by omega) emb₁ emb₂ he₁ he₂
          by_cases hnext : cfg.treeIdx + 1 < M ∧ cfg.treeIdx + 1 ≤ N
          · simp only [hnext, and_self, ↓reduceDIte]
            refine
              { revealed_ncard := hrev_ncard, found_le_inf := hfound_le
                treeIdx_le_step := by dsimp only; have := inv.treeIdx_le_step; omega
                treeIdx_le_M := by dsimp only; omega
                curFilled_bounds := fun _ ↦ ⟨le_rfl, ht⟩
                curMap_inj := fun _ i hi j hj _ ↦ by
                  dsimp only at hi hj; simp only [Set.mem_ofPred_eq] at hi hj
                  exact Fin.ext (by omega)
                cur_edges := fun _ i j hij hj ↦ by dsimp only at hj; omega
                done_emb := hdone_emb
                cur_disjoint := fun _ _ _ _ _ i j hij hj ↦ by dsimp only at hj; omega
                done_disjoint := hdone_disj
                found_ncard_eq := by
                  rw [hfound_ncard, inv.found_ncard_eq]
                  simp only [hrun.2.1, hnext.1, ↓reduceIte]; rw [Nat.add_mul, one_mul]; omega
                rootPicks_eq := fun u ↦ by
                  dsimp only
                  have hfn : cfg.rootPicks = fun x ↦ #((Finset.univ : Finset (Fin (N + 1))).filter
                      fun m ↦ (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ cfg.treeIdx ∧ m.val < M) ∧
                        roots m = x) := funext inv.rootPicks_eq
                  rw [hfn]
                  exact (rootPicks_filter_insert roots cfg.treeIdx hnext.1 hnext.2 u).symm }
          · simp only [hnext, ↓reduceDIte]
            have hnot_lt : ¬ (cfg.treeIdx + 1 < M) := by have := inv.treeIdx_le_step; omega
            refine
              { revealed_ncard := hrev_ncard, found_le_inf := hfound_le
                treeIdx_le_step := by dsimp only; have := inv.treeIdx_le_step; omega
                treeIdx_le_M := by dsimp only; omega
                curFilled_bounds := fun hlt ↦ by dsimp only at hlt; exact absurd hlt hnot_lt
                curMap_inj := fun hlt ↦ by dsimp only at hlt; exact absurd hlt hnot_lt
                cur_edges := fun hlt ↦ by dsimp only at hlt; exact absurd hlt hnot_lt
                done_emb := hdone_emb
                cur_disjoint := fun _ _ _ _ hlt ↦ by dsimp only at hlt; exact absurd hlt hnot_lt
                done_disjoint := hdone_disj
                found_ncard_eq := by
                  rw [hfound_ncard, inv.found_ncard_eq]
                  simp only [hrun.2.1, hnot_lt, ↓reduceIte]; rw [Nat.add_mul, one_mul]; omega
                rootPicks_eq := fun u ↦ by
                  rw [inv.rootPicks_eq u]; congr 1; ext m
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor <;> rintro ⟨h | ⟨h1, h2, h3⟩, hr⟩ <;>
                    [exact ⟨Or.inl h, hr⟩; exact ⟨Or.inr ⟨h1, by omega, h3⟩, hr⟩;
                     exact ⟨Or.inl h, hr⟩; exact ⟨Or.inr ⟨h1, by omega, h3⟩, hr⟩] }
      · simp only [hG, ↓reduceIte]
        exact { inv with
          revealed_ncard := hrev_ncard
          found_le_inf :=
            inv.found_le_inf.trans (le_inf inf_le_left (inf_le_right.trans le_sup_left))
          treeIdx_le_step := inv.treeIdx_le_step.trans (Nat.le_succ k) }
  · exact prefixInv_succ_same G T parent roots inv cfg.failed

private lemma prefixInv_runPrefix {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩)) :
    ∀ k ≤ N, PrefixInv G T parent roots k (greedyEmbedRunPrefix G parent roots perms k)
  | 0, _ => prefixInv_zero G T parent roots ht
  | k + 1, hk => by
    have hk_lt : k < N := hk
    rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
    exact prefixInv_step G T parent roots ht hparent hadj (perms ⟨k, hk_lt⟩) hk_lt
      (prefixInv_runPrefix G T parent roots perms ht hparent hadj k (Nat.le_of_succ_le hk))

/-- After `N` steps of `GREEDY_EMBED`, at most `N` pairs are revealed, `found ≤ G ⊓ revealed`,
`revealed.degree v = revPlus v + revMinus v`, and `treeIdx * (t - 1) ≤ found.edgeSet.ncard`. -/
theorem greedyEmbedRun_revealed_and_found {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩)) :
    let cfg := greedyEmbedRun G parent roots perms
    cfg.revealed.edgeSet.ncard ≤ N ∧ cfg.found ≤ G ⊓ cfg.revealed ∧
      (∀ v : Fin n, cfg.revealed.degree v = cfg.revPlus v + cfg.revMinus v) ∧
      cfg.treeIdx * (t - 1) ≤ cfg.found.edgeSet.ncard := by
  have inv := prefixInv_runPrefix G T parent roots perms ht hparent hadj N le_rfl
  refine ⟨inv.revealed_ncard, inv.found_le_inf,
    fun v ↦ greedyEmbedRunPrefix_degree_eq G parent roots perms N le_rfl v, ?_⟩
  rw [greedyEmbedRun_def, inv.found_ncard_eq]; exact Nat.le_add_right _ _

/-- Every completed tree `m < cfg.treeIdx` embeds into `cfg.found` (hence into `G`), and all
completed tree copies are pairwise edge-disjoint. -/
theorem greedyEmbedRun_embeddings_pack {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩)) :
    let cfg := greedyEmbedRun G parent roots perms
    (∀ m : Fin M, m.val < cfg.treeIdx →
      ∃ emb : Fin t ↪ Fin n, cfg.embeddings m.val = some emb ∧ (T m).map emb ≤ cfg.found) ∧
    (∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → m₁.val < cfg.treeIdx → m₂.val < cfg.treeIdx →
      ∀ emb₁ emb₂ : Fin t ↪ Fin n, cfg.embeddings m₁.val = some emb₁ →
      cfg.embeddings m₂.val = some emb₂ → Disjoint ((T m₁).map emb₁) ((T m₂).map emb₂)) := by
  have inv := prefixInv_runPrefix G T parent roots perms ht hparent hadj N le_rfl
  exact ⟨inv.done_emb, inv.done_disjoint⟩

/-- Truncation bound on `rootPicks`: whenever `cfg.treeIdx < b` (or `cfg.treeIdx = M ≤ b`),
`cfg.rootPicks v` is bounded by the count of `roots i = v` over `i < b`. -/
theorem greedyEmbedRun_rootPicks_le_count {n t M N b : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hb : b ≤ N + 1)
    (hidx : (greedyEmbedRun G parent roots perms).treeIdx < b ∨
      ((greedyEmbedRun G parent roots perms).treeIdx = M ∧ M ≤ b))
    (v : Fin n) :
    (greedyEmbedRun G parent roots perms).rootPicks v ≤
      ∑ i : Fin b, if roots ⟨i.val, by omega⟩ = v then 1 else 0 := by
  have inv := prefixInv_runPrefix G T parent roots perms ht hparent hadj N le_rfl
  rw [greedyEmbedRun_def] at hidx ⊢; rw [inv.rootPicks_eq v]
  let S := (Finset.univ : Finset (Fin (N + 1))).filter fun m ↦
    (m.val = 0 ∧ 0 < M ∨ 1 ≤ m.val ∧ m.val ≤ (greedyEmbedRunPrefix G parent roots perms N).treeIdx ∧
      m.val < M) ∧ roots m = v
  let B : Finset (Fin b) := Finset.univ.filter fun i : Fin b ↦ roots ⟨i.val, by omega⟩ = v
  have hB_card : B.card = ∑ i : Fin b, if roots ⟨i.val, by omega⟩ = v then 1 else 0 := by
    simp only [B, Finset.card_filter]
  rw [← hB_card, ← Finset.card_image_of_injective S Fin.val_injective,
    ← Finset.card_image_of_injective B Fin.val_injective]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
  have hm' := Finset.mem_filter.mp hm
  have hlt : m.val < b := by
    rcases hidx with h1 | ⟨h1, h2⟩ <;> rcases hm'.2.1 with ⟨h0, hM⟩ | ⟨_, hle, hM⟩ <;> omega
  refine Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa [Fin.ext_iff] using hm'.2.2

private noncomputable def remBudgetAt {n t M : ℕ} (parent : Fin M → Fin (t - 1) → Fin t)
    (treeIdx curFilled : ℕ) (curMap : Fin t → Fin n) (v : Fin n) : ℕ :=
  if hm : treeIdx < M then
    ∑ c : Fin (t - 1),
      if curFilled ≤ c.val + 1 ∧ (parent ⟨treeIdx, hm⟩ c).val < curFilled ∧
          curMap (parent ⟨treeIdx, hm⟩ c) = v then 1 else 0
  else 0

/-- For every prefix `k ≤ N`, if every tree `T m` has maximum degree at most `3`, then
`(greedyEmbedRunPrefix ... k).foundPlus v ≤ 3 * (rootPicks v + activeHits v)`. -/
theorem greedyEmbedRunPrefix_foundPlus_le_three_mul {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ m : Fin M, ∀ u : Fin t, (T m).degree u ≤ 3) :
    ∀ k ≤ N, ∀ v : Fin n,
      let cfg := greedyEmbedRunPrefix G parent roots perms k
      cfg.foundPlus v ≤ 3 * (cfg.rootPicks v + cfg.activeHits v) := by
  have hparent_le3 : ∀ m : Fin M, ∀ i₀ : Fin t,
      #((Finset.univ : Finset (Fin (t - 1))).filter fun c ↦ parent m c = i₀) ≤ 3 := fun m i₀ ↦
    card_filter_parent_eq_le_three (hdeg m) (Equiv.refl (Fin t)) (parent m) (hparent m)
      (fun i j hij ↦ by simpa using hadj m i j hij) i₀
  have hbud_one : ∀ idx (hm : idx < M) (r u : Fin n),
      remBudgetAt parent idx 1 (fun _ : Fin t ↦ r) u ≤ if u = r then 3 else 0 := fun idx hm r u ↦ by
    simp only [remBudgetAt, hm, ↓reduceDIte]
    by_cases hur : u = r
    · subst hur; simp only [↓reduceIte, ← Finset.card_filter]
      refine (Finset.card_le_card fun c hc ↦ ?_).trans (hparent_le3 ⟨idx, hm⟩ ⟨0, by omega⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact Fin.ext (by change (parent ⟨idx, hm⟩ c).val = 0; omega)
    · simp only [hur, ↓reduceIte, Nat.le_zero]
      exact Finset.sum_eq_zero fun c _ ↦ by split_ifs with h <;> [exact (hur h.2.2.symm).elim; rfl]
  have hstep : ∀ k ≤ N, ∀ u : Fin n,
      let cfg := greedyEmbedRunPrefix G parent roots perms k
      cfg.foundPlus u + remBudgetAt parent cfg.treeIdx cfg.curFilled cfg.curMap u ≤
        3 * (cfg.rootPicks u + cfg.activeHits u) := by
    intro k; induction k with
    | zero =>
      intro _ u; simp only [greedyEmbedRunPrefix_zero, greedyEmbedInit]
      by_cases hm : 0 < M
      · have hle := hbud_one 0 hm (roots 0) u
        by_cases hu : u = roots 0 <;> simp [hm, hu] at hle ⊢ <;> omega
      · simp [remBudgetAt, hm]
    | succ k ih =>
      intro hk u; have hk_lt : k < N := hk; have ih_u := ih (Nat.le_of_succ_le hk) u
      rw [greedyEmbedRunPrefix_succ G parent roots perms hk_lt]
      set cfg := greedyEmbedRunPrefix G parent roots perms k
      by_cases hrun : cfg.failed = false ∧ cfg.treeIdx < M ∧ 1 ≤ cfg.curFilled ∧ cfg.curFilled < t
      · set w := cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩)
        cases hpick : firstInPerm (perms ⟨k, hk_lt⟩)
            (availCandidates w cfg.revealed cfg.curFilled cfg.curMap) with
        | none => rw [greedyEmbedStep_of_none G parent roots _ hrun hpick]; exact ih_u
        | some v' =>
          by_cases hG : G.Adj w v'
          · rw [greedyEmbedStep_of_adj G parent roots _ hrun hpick hG]
            let curMap' := Function.update cfg.curMap ⟨cfg.curFilled, hrun.2.2.2⟩ v'
            have hcurMap'_lt : ∀ i : Fin t, i.val < cfg.curFilled → curMap' i = cfg.curMap i :=
              fun i hi ↦ Function.update_of_ne (fun hEq ↦ by
                have hv := congrArg Fin.val hEq; dsimp at hv; omega) _ _
            have hi_act_lt : (parent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩).val <
                cfg.curFilled := by
              have := hparent ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled - 1, by omega⟩
              dsimp at this; omega
            let c₀ : Fin (t - 1) := ⟨cfg.curFilled - 1, by omega⟩
            have hc₀_val : c₀.val + 1 = cfg.curFilled := by dsimp [c₀]; omega
            have hupd_w : Function.update cfg.foundPlus w (cfg.foundPlus w + 1) u =
                cfg.foundPlus u + if u = w then 1 else 0 := by by_cases h : u = w <;> simp [h]
            have hupd_v : Function.update cfg.activeHits v' (cfg.activeHits v' + 1) u =
                cfg.activeHits u + if u = v' then 1 else 0 := by by_cases h : u = v' <;> simp [h]
            simp only [greedyEmbedOnFound]
            by_cases hrem : cfg.curFilled + 1 < t
            · simp only [hrem, ↓reduceIte, remBudgetAt, hrun.2.1, ↓reduceDIte]
              rw [hupd_w, hupd_v]
              set p := parent ⟨cfg.treeIdx, hrun.2.1⟩
              have hterm : ∀ c : Fin (t - 1),
                  (if cfg.curFilled + 1 ≤ c.val + 1 ∧ (p c).val < cfg.curFilled + 1 ∧
                      curMap' (p c) = u then 1 else 0) +
                    (if u = w ∧ c.val + 1 = cfg.curFilled then 1 else 0) ≤
                  (if cfg.curFilled ≤ c.val + 1 ∧ (p c).val < cfg.curFilled ∧
                      cfg.curMap (p c) = u then 1 else 0) +
                    (if u = v' ∧ p c = ⟨cfg.curFilled, hrun.2.2.2⟩ then 1 else 0) := fun c ↦ by
                by_cases hcc : c.val + 1 = cfg.curFilled
                · have hc_eq : c = c₀ := Fin.ext (by dsimp [c₀]; omega)
                  have h2 : (p c).val < cfg.curFilled := by rw [hc_eq]; exact hi_act_lt
                  have h3 : cfg.curMap (p c) = w := by rw [hc_eq]
                  by_cases huw : u = w <;> simp [hcc, h2, h3, huw, eq_comm]
                · have hnotc : ¬ (u = w ∧ c.val + 1 = cfg.curFilled) := fun h ↦ hcc h.2
                  simp only [hnotc, ↓reduceIte, add_zero]
                  by_cases hlt : (p c).val < cfg.curFilled
                  · have hcm := hcurMap'_lt (p c) hlt
                    by_cases hc2 : cfg.curFilled + 1 ≤ c.val + 1 ∧ (p c).val < cfg.curFilled + 1 ∧
                        curMap' (p c) = u
                    · have hc3 : cfg.curFilled ≤ c.val + 1 ∧ (p c).val < cfg.curFilled ∧
                          cfg.curMap (p c) = u := ⟨by omega, hlt, hcm ▸ hc2.2.2⟩
                      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hc3 h]
                      exact Nat.le_add_right 1 _
                    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2]; exact Nat.zero_le _
                  · by_cases heq : p c = ⟨cfg.curFilled, hrun.2.2.2⟩
                    · have hcm : curMap' (p c) = v' := by rw [heq]; simp [curMap']
                      by_cases huv : u = v'
                      · have h1 : (if u = v' ∧ p c = ⟨cfg.curFilled, hrun.2.2.2⟩ then 1 else 0) =
                            1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨huv, heq⟩ h
                        calc (if cfg.curFilled + 1 ≤ c.val + 1 ∧ (p c).val < cfg.curFilled + 1 ∧
                              curMap' (p c) = u then 1 else 0) ≤ 1 := by split_ifs <;> omega
                          _ ≤ _ := by rw [h1]; exact Nat.le_add_left 1 _
                      · have hneq : ¬ (cfg.curFilled + 1 ≤ c.val + 1 ∧
                            (p c).val < cfg.curFilled + 1 ∧ curMap' (p c) = u) :=
                          fun h ↦ huv (h.2.2.symm.trans hcm)
                        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq]; exact Nat.zero_le _
                    · have hgt : ¬ ((p c).val < cfg.curFilled + 1) := by
                        have hne : (p c).val ≠ cfg.curFilled := fun hv ↦ heq (Fin.ext hv); omega
                      simp only [hgt, false_and, and_false, ↓reduceIte, Nat.zero_le]
              have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hterm c
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
              have hsum_w : (∑ c : Fin (t - 1),
                  if u = w ∧ c.val + 1 = cfg.curFilled then 1 else 0) =
                  if u = w then 1 else 0 := by
                by_cases huw : u = w
                · simp only [huw, true_and, ↓reduceIte]
                  rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦
                    absurd (Fin.ext (by dsimp [c₀]; omega)) hc)
                    (fun hc ↦ (hc (Finset.mem_univ _)).elim),
                    ite_eq_left_iff.mpr fun h ↦ absurd hc₀_val h]
                · simp [huw]
              have hsum_v : (∑ c : Fin (t - 1),
                  if u = v' ∧ p c = ⟨cfg.curFilled, hrun.2.2.2⟩ then 1 else 0) ≤
                  if u = v' then 3 else 0 := by
                by_cases huv : u = v'
                · simp only [huv, true_and, ↓reduceIte, ← Finset.card_filter]
                  exact hparent_le3 ⟨cfg.treeIdx, hrun.2.1⟩ ⟨cfg.curFilled, hrun.2.2.2⟩
                · simp [huv]
              dsimp only at ih_u ⊢
              rw [remBudgetAt] at ih_u; simp only [hrun.2.1, ↓reduceDIte] at ih_u
              rw [hsum_w] at hsum_le
              dsimp only [curMap', p] at ih_u hsum_le hsum_v ⊢
              split_ifs at hsum_le hsum_v ⊢ <;> omega
            · simp only [hrem, ↓reduceIte]
              have hbud_ge : (if u = w then 1 else 0) ≤
                  remBudgetAt parent cfg.treeIdx cfg.curFilled cfg.curMap u := by
                by_cases huw : u = w
                · simp only [huw, ↓reduceIte, remBudgetAt, hrun.2.1, ↓reduceDIte]
                  refine (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ c₀)).trans' ?_
                  have hcw : cfg.curMap (parent ⟨cfg.treeIdx, hrun.2.1⟩ c₀) = w := rfl
                  have hlt_c₀ : (parent ⟨cfg.treeIdx, hrun.2.1⟩ c₀).val < cfg.curFilled :=
                    hi_act_lt
                  simp only [hc₀_val.ge, hlt_c₀, hcw, and_self, ↓reduceIte, le_refl]
                · simp [huw]
              dsimp only at ih_u
              by_cases hnext : cfg.treeIdx + 1 < M ∧ cfg.treeIdx + 1 ≤ N
              · simp only [hnext, and_self, ↓reduceDIte]
                have hle := hbud_one (cfg.treeIdx + 1) hnext.1
                  (roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩) u
                have hupd_r : Function.update cfg.rootPicks
                    (roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩)
                    (cfg.rootPicks (roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩) + 1) u =
                    cfg.rootPicks u +
                      if u = roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩ then 1 else 0 := by
                  by_cases h : u = roots ⟨cfg.treeIdx + 1, Nat.lt_succ_of_le hnext.2⟩ <;> simp [h]
                rw [hupd_w, hupd_v, hupd_r]; split_ifs at hle hbud_ge ⊢ <;> omega
              · simp only [hnext, ↓reduceDIte]
                rw [hupd_w, hupd_v]
                have hzero : remBudgetAt parent (cfg.treeIdx + 1) 0 curMap' u = 0 := by
                  simp [remBudgetAt]
                rw [hzero]; split_ifs at hbud_ge ⊢ <;> omega
          · rw [greedyEmbedStep_of_not_adj G parent roots _ hrun hpick hG]; exact ih_u
      · rw [greedyEmbedStep_of_not_run G parent roots _ hrun]; exact ih_u
  exact fun k hk v ↦ (Nat.le_add_right _ _).trans (hstep k hk v)

/-- If every tree `T m` has maximum degree at most `3`, then
`cfg.foundPlus v ≤ 3 * (cfg.rootPicks v + cfg.activeHits v)`. -/
theorem greedyEmbedRun_foundPlus_le_three_mul {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hdeg : ∀ m : Fin M, ∀ u : Fin t, (T m).degree u ≤ 3) (v : Fin n) :
    let cfg := greedyEmbedRun G parent roots perms
    cfg.foundPlus v ≤ 3 * (cfg.rootPicks v + cfg.activeHits v) :=
  greedyEmbedRunPrefix_foundPlus_le_three_mul G T parent roots perms ht hparent hadj hdeg N le_rfl v

/-- Whenever `cfg.treeIdx < M` and `2 ≤ t`, the number of found edges satisfies
`cfg.found.edgeSet.ncard < (cfg.treeIdx + 1) * (t - 1)`. -/
theorem greedyEmbedRun_found_ncard_lt {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    (hm : (greedyEmbedRun G parent roots perms).treeIdx < M) :
    (greedyEmbedRun G parent roots perms).found.edgeSet.ncard <
      ((greedyEmbedRun G parent roots perms).treeIdx + 1) * (t - 1) := by
  have inv := prefixInv_runPrefix G T parent roots perms ht hparent hadj N le_rfl
  rw [greedyEmbedRun_def] at hm ⊢
  have hcf := inv.curFilled_bounds hm
  rw [inv.found_ncard_eq]; simp only [hm, ↓reduceIte]; rw [Nat.add_mul, one_mul]; omega

/-- Prefix invariant summary for `greedyEmbedRunPrefix` at step `k ≤ N`: `found ≤ G ⊓ revealed`,
`revealed.degree v = revPlus v + revMinus v`, `1 ≤ curFilled < t` while `treeIdx < M`, and
`revealed.edgeSet.ncard ≤ k`. -/
theorem greedyEmbedRunPrefix_curFilled_and_found {n t M N : ℕ} (G : SimpleGraph (Fin n))
    (T : Fin M → SimpleGraph (Fin t)) (parent : Fin M → Fin (t - 1) → Fin t)
    (roots : Fin (N + 1) → Fin n) (perms : Fin N → Equiv.Perm (Fin n)) (ht : 2 ≤ t)
    (hparent : ∀ m : Fin M, ∀ c : Fin (t - 1), (parent m c).val ≤ c.val)
    (hadj : ∀ m : Fin M, ∀ i j : Fin t, i.val < j.val →
      ((T m).Adj i j ↔ ∃ _ : 0 < j.val, i = parent m ⟨j.val - 1, by omega⟩))
    {k : ℕ} (hk : k ≤ N) :
    let cfg := greedyEmbedRunPrefix G parent roots perms k
    cfg.found ≤ G ⊓ cfg.revealed ∧
      (∀ v : Fin n, cfg.revealed.degree v = cfg.revPlus v + cfg.revMinus v) ∧
      (cfg.treeIdx < M → 1 ≤ cfg.curFilled ∧ cfg.curFilled < t) ∧
      cfg.revealed.edgeSet.ncard ≤ k := by
  have inv := prefixInv_runPrefix G T parent roots perms ht hparent hadj k hk
  exact ⟨inv.found_le_inf, fun v ↦ greedyEmbedRunPrefix_degree_eq G parent roots perms k hk v,
    inv.curFilled_bounds, inv.revealed_ncard⟩

end DeterministicInvariants

end Papers.arxiv_2210_02301

