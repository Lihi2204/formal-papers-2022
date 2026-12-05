module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Szykuła, Adam Zyzik, "An Improved
   Algorithm for Finding the Shortest Synchronizing Words", arXiv:2207.05495,
   https://arxiv.org/abs/2207.05495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Papers.arxiv_2207_05495.DecisionCost
public import Papers.arxiv_2207_05495.Defs
public import Papers.arxiv_2207_05495.DFS
public import Papers.arxiv_2207_05495.MarkSupersets
public import Papers.arxiv_2207_05495.StaticRadixTrie

import Mathlib.Data.Fintype.EquivFin

/-! # Bidirectional Breadth-First Search (`Alg. 1`) and End-to-End Correctness

Formalizes Algorithm 1 (`Bidirectional breadth-first search`, Section 2.1, `main.tex:286-352`)
including all five step types (`BFS`, `BFS^NH`, `IBFS`, `IBFS^NH`, `DFS`), history pruning
(`main.tex:319-322`), three-stage list reduction (deduplication, self-reduction via
`MarkProperSupersets`/`MarkProperSubsets`, and history reduction via
`MarkSupersets`/`MarkSubsets`), meet checking via `MarkSupersets` (`main.tex:346`), and
Phase 2 delegation to `BuildStaticTrie` + `DFS` (`main.tex:341`).

Proves exact reset-threshold computation for:
- `biBFSLiteral` (literal Algorithm 1 + literal Algorithm 3 with `c ∈ {2, ..., n - 1}`, under any
  policy entering DFS after at least one BFS step),
- `biBFS` (Algorithm 1 + extended Algorithm 3 with `c ∈ {2, ..., n}`, under any step-selection
  policy without restriction),
- `biBFSGeneral` (lifted to arbitrary finite types `[Fintype Q] [Fintype α]` via reindexing),
together with concrete intended-domain non-vacuity witnesses on the 3-state Černý automaton `C₃`
(reset threshold `4`) and a 3-state synchronizing automaton with a unique sink state.
-/

public section

namespace Papers.arxiv_2207_05495

open Cslib

section BiBFSAlgorithm

variable {n k : ℕ}

/-- Computes all single-letter images of subsets in `L` (`CalculateImages`,
`main.tex:323, 330`). -/
@[expose] def calculateImages (A : FLTS (Fin n) (Fin k))
    (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  L.flatMap fun S ↦ (List.finRange k).map fun a ↦ imageStep A S a

/-- Membership characterization for `calculateImages`. -/
theorem mem_calculateImages {A : FLTS (Fin n) (Fin k)} {L : List (Finset (Fin n))}
    {X : Finset (Fin n)} :
    X ∈ calculateImages A L ↔ ∃ S ∈ L, ∃ a : Fin k, imageStep A S a = X := by
  simp [calculateImages]

/-- Maximum cardinality of subsets in `L` (`0` if `L` is empty). -/
@[expose] def listMaxCard (L : List (Finset (Fin n))) : ℕ :=
  L.foldl (fun acc s ↦ max acc s.card) 0

/-- History pruning for `H_BFS` (`main.tex:319-322`): deletes subsets larger than the largest
subset in `L_BFS`, then deletes non-minimal subsets using `MarkProperSupersets`. -/
@[expose] def pruneBFSHistory (minSize : ℕ) (lBFS hBFS : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  let maxC := listMaxCard lBFS
  let filtered := hBFS.filter fun s ↦ decide (s.card ≤ maxC)
  selfReduceMinimal minSize filtered

/-- Every element surviving `pruneBFSHistory` belonged to `hBFS`. -/
theorem mem_of_mem_pruneBFSHistory {minSize : ℕ} {lBFS hBFS : List (Finset (Fin n))}
    {s : Finset (Fin n)} (hs : s ∈ pruneBFSHistory minSize lBFS hBFS) : s ∈ hBFS := by
  unfold pruneBFSHistory at hs
  dsimp only at hs
  have h1 := ((mem_selfReduceMinimal_iff minSize _ s).mp hs).1
  exact (List.mem_filter.mp h1).1

/-- History pruning for `H_IBFS` (`main.tex:335`): deletes non-maximal subsets using
`MarkProperSubsets`. -/
@[expose] def pruneIBFSHistory (minSize : ℕ) (hIBFS : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  selfReduceMaximal minSize hIBFS

/-- Every element surviving `pruneIBFSHistory` belonged to `hIBFS`. -/
theorem mem_of_mem_pruneIBFSHistory {minSize : ℕ} {hIBFS : List (Finset (Fin n))}
    {s : Finset (Fin n)} (hs : s ∈ pruneIBFSHistory minSize hIBFS) : s ∈ hIBFS :=
  ((mem_selfReduceMaximal_iff minSize hIBFS s).mp hs).1

/-- Mutable frontier and history state of Algorithm 1 (`main.tex:314-339`). -/
@[ext] structure BiBFSState (n : ℕ) where
  /-- Current forward BFS frontier `L_BFS`. -/
  lBFS : List (Finset (Fin n))
  /-- Forward BFS history list `H_BFS`. -/
  hBFS : List (Finset (Fin n))
  /-- Current inverse BFS frontier `L_IBFS`. -/
  lIBFS : List (Finset (Fin n))
  /-- Inverse BFS history list `H_IBFS`. -/
  hIBFS : List (Finset (Fin n))
  /-- Number of forward BFS iterations performed so far. -/
  bfsSteps : ℕ
  /-- Number of inverse BFS iterations performed so far. -/
  ibfsSteps : ℕ

/-- Initial state of Algorithm 1 (`main.tex:314-315`): `L_BFS = H_BFS = {Q}` and
`L_IBFS = H_IBFS = {{q} | q ∈ Q}`. -/
@[expose] def BiBFSState.init (n : ℕ) : BiBFSState n where
  lBFS := [Finset.univ]
  hBFS := [Finset.univ]
  lIBFS := (List.finRange n).map fun q ↦ ({q} : Finset (Fin n))
  hIBFS := (List.finRange n).map fun q ↦ ({q} : Finset (Fin n))
  bfsSteps := 0
  ibfsSteps := 0

/-- Forward `BFS` step with history (`main.tex:318-328`). -/
@[expose] def bfsStep (minSize : ℕ) (pruneHist : Bool) (A : FLTS (Fin n) (Fin k))
    (st : BiBFSState n) : BiBFSState n :=
  let h0 := if pruneHist then pruneBFSHistory minSize st.lBFS st.hBFS else st.hBFS
  let l1 := calculateImages A st.lBFS
  let l2 := selfReduceMinimal minSize l1
  let l3 := (markSupersets minSize (lexSortDedup h0) l2).1
  { st with
    lBFS := l3
    hBFS := h0 ++ l3
    bfsSteps := st.bfsSteps + 1 }

/-- Forward `BFS^NH` step without history (`main.tex:329-333`). -/
@[expose] def bfsNHStep (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    (st : BiBFSState n) : BiBFSState n :=
  let l1 := calculateImages A st.lBFS
  let l2 := selfReduceMinimal minSize l1
  { st with
    lBFS := l2
    hBFS := []
    bfsSteps := st.bfsSteps + 1 }

/-- Inverse `IBFS` step with history (`main.tex:334-336`). -/
@[expose] def ibfsStep (minSize : ℕ) (pruneHist : Bool) (A : FLTS (Fin n) (Fin k))
    (st : BiBFSState n) : BiBFSState n :=
  let h0 := if pruneHist then pruneIBFSHistory minSize st.hIBFS else st.hIBFS
  let l1 := calculatePreimages A st.lIBFS
  let l2 := selfReduceMaximal minSize l1
  let l3 := (markSubsets minSize h0 l2).1
  { st with
    lIBFS := l3
    hIBFS := h0 ++ l3
    ibfsSteps := st.ibfsSteps + 1 }

/-- Inverse `IBFS^NH` step without history (`main.tex:337-339`). -/
@[expose] def ibfsNHStep (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    (st : BiBFSState n) : BiBFSState n :=
  let l1 := calculatePreimages A st.lIBFS
  let l2 := selfReduceMaximal minSize l1
  { st with
    lIBFS := l2
    hIBFS := []
    ibfsSteps := st.ibfsSteps + 1 }

/-- Meet condition check via Algorithm 2 (`main.tex:346`): returns `true` iff
`MarkSupersets(L_BFS, L_IBFS)` marks at least one superset. -/
@[expose] def hasMeet (minSize : ℕ) (st : BiBFSState n) : Bool :=
  !((markSupersets minSize (lexSortDedup st.lBFS) st.lIBFS).2.isEmpty)

/-- Exact characterization of `hasMeet`: it returns `true` iff there exist `X ∈ st.lBFS` and
`Y ∈ st.lIBFS` with `X ⊆ Y`. -/
theorem hasMeet_eq_true_iff (minSize : ℕ) (st : BiBFSState n) :
    hasMeet minSize st = true ↔ ∃ X ∈ st.lBFS, ∃ Y ∈ st.lIBFS, X ⊆ Y := by
  unfold hasMeet
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff,
    markSupersets_hasMarked_iff minSize (lexSortDedup_pairwise st.lBFS)]
  simp only [mem_lexSortDedup]

/-- Configuration and strategy callbacks for Algorithm 1 (`main.tex:309-352`). -/
structure BiBFSConfig (n : ℕ) where
  /-- Threshold parameter `MIN` for `MarkSupersets` / `MarkProperSupersets` / `MarkSubsets`. -/
  minSize : ℕ
  /-- Leaf bucket threshold `MIN` for `BuildStaticTrie` (`main.tex:553`). -/
  minLeaf : ℕ
  /-- Decision policy `CalculateBestStep` choosing among the 5 step types (`main.tex:317`). -/
  chooseStep : BiBFSState n → ℕ → ℕ → StepChoice
  /-- Trigger deciding whether `H_BFS` has grown enough to prune (`main.tex:319`). -/
  pruneBFSHist : BiBFSState n → Bool
  /-- Trigger deciding whether `H_IBFS` has grown enough to prune (`main.tex:335`). -/
  pruneIBFSHist : BiBFSState n → Bool
  /-- Configuration passed to Phase 2 `DFS` (`main.tex:341`). -/
  dfsCfg : DFSConfig n

/-- Main loop of **Algorithm 1 (`Bidirectional breadth-first search`, `main.tex:316-350`)**
parameterized by `maxCard` forwarded to Phase 2 `dfsCore`. -/
@[expose] def biBFSLoop (maxCard : ℕ) (cfg : BiBFSConfig n) (A : FLTS (Fin n) (Fin k))
    (st : BiBFSState n) (r R : ℕ) : ℕ :=
  if r < R then
    match cfg.chooseStep st r R with
    | .dfs =>
      let T := buildStaticTrie cfg.minLeaf st.lBFS
      dfsCore maxCard cfg.dfsCfg A T st.lIBFS r R
    | step =>
      let st' :=
        match step with
        | .bfs => bfsStep cfg.minSize (cfg.pruneBFSHist st) A st
        | .bfsNH => bfsNHStep cfg.minSize A st
        | .ibfs => ibfsStep cfg.minSize (cfg.pruneIBFSHist st) A st
        | .ibfsNH => ibfsNHStep cfg.minSize A st
        | .dfs => st
      if hasMeet cfg.minSize st' then
        r
      else
        biBFSLoop maxCard cfg A st' (r + 1) R
  else
    R
termination_by R - r

/-- **Literal Algorithm 1 + Algorithm 3 (`main.tex:309-352, 580-613`)** using `maxCard = n - 1`
(cardinality loop `c ∈ {2, ..., n - 1}`). -/
@[expose] def biBFSLiteral (cfg : BiBFSConfig n) (A : FLTS (Fin n) (Fin k)) (R : ℕ) : ℕ :=
  biBFSLoop (n - 1) cfg A (BiBFSState.init n) 1 R

/-- **Algorithm 1 with extended Phase 2 DFS** using `maxCard = n` (cardinality loop
`c ∈ {2, ..., n}`), valid for all step-selection policies including switching to DFS at
`bfsSteps = 0`. -/
@[expose] def biBFS (cfg : BiBFSConfig n) (A : FLTS (Fin n) (Fin k)) (R : ℕ) : ℕ :=
  biBFSLoop n cfg A (BiBFSState.init n) 1 R

end BiBFSAlgorithm

section BiBFSInvariant

variable {n k : ℕ}

/-- Loop invariant for Algorithm 1's bidirectional BFS frontiers and histories (`main.tex:288-298`).
-/
structure BiBFSInv (A : FLTS (Fin n) (Fin k)) (st : BiBFSState n) : Prop where
  /-- Every set in `L_BFS` is `δ(Q, x)` for a word `x` of length `bfsSteps`. -/
  bfsSound : ∀ X ∈ st.lBFS, ∃ x : List (Fin k), x.length = st.bfsSteps ∧ image A Finset.univ x = X
  /-- Every set in `H_BFS` is `δ(Q, x)` for a word `x` of length `≤ bfsSteps`. -/
  hBFSSound : ∀ S ∈ st.hBFS, ∃ x : List (Fin k), x.length ≤ st.bfsSteps ∧ image A Finset.univ x = S
  /-- Every `δ(Q, x)` of length `bfsSteps` contains either some `X ∈ L_BFS` or some shorter
  image `δ(Q, x')` (`|x'| < bfsSteps`). -/
  bfsComp : ∀ x : List (Fin k), x.length = st.bfsSteps →
    (∃ X ∈ st.lBFS, X ⊆ image A Finset.univ x) ∨
      ∃ x' : List (Fin k), x'.length < st.bfsSteps ∧ image A Finset.univ x' ⊆ image A Finset.univ x
  /-- Every set in `L_IBFS` is `δ⁻¹({q}, y)` for a state `q` and word `y` of length `ibfsSteps`. -/
  ibfsSound : ∀ Y ∈ st.lIBFS, ∃ (q : Fin n) (y : List (Fin k)),
    y.length = st.ibfsSteps ∧ preimage A {q} y = Y
  /-- Every set in `H_IBFS` is `δ⁻¹({q}, y)` for a state `q` and word `y` of length `≤ ibfsSteps`.
  -/
  hIBFSSound : ∀ S ∈ st.hIBFS, ∃ (q : Fin n) (y : List (Fin k)),
    y.length ≤ st.ibfsSteps ∧ preimage A {q} y = S
  /-- Every `δ⁻¹({q}, y)` of length `ibfsSteps` is contained in either some `Y ∈ L_IBFS` or some
  shorter singleton preimage `δ⁻¹({q'}, y')` (`|y'| < ibfsSteps`). -/
  ibfsComp : ∀ (q : Fin n) (y : List (Fin k)), y.length = st.ibfsSteps →
    (∃ Y ∈ st.lIBFS, preimage A {q} y ⊆ Y) ∨
      ∃ (q' : Fin n) (y' : List (Fin k)),
        y'.length < st.ibfsSteps ∧ preimage A {q} y ⊆ preimage A {q'} y'

/-- The initial state `BiBFSState.init n` satisfies `BiBFSInv`. -/
theorem biBFSInv_init (A : FLTS (Fin n) (Fin k)) : BiBFSInv A (BiBFSState.init n) where
  bfsSound := by
    intro X hX
    have hEq : X = Finset.univ := by simpa [BiBFSState.init] using hX
    exact ⟨[], rfl, by simp [hEq]⟩
  hBFSSound := by
    intro S hS
    have hEq : S = Finset.univ := by simpa [BiBFSState.init] using hS
    exact ⟨[], le_rfl, by simp [hEq]⟩
  bfsComp := by
    intro x hx
    have hnil : x = [] := List.eq_nil_of_length_eq_zero hx
    left
    exact ⟨Finset.univ, by simp [BiBFSState.init], by simp [hnil]⟩
  ibfsSound := by
    intro Y hY
    rcases List.mem_map.mp hY with ⟨q, _, rfl⟩
    exact ⟨q, [], rfl, by simp⟩
  hIBFSSound := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨q, _, rfl⟩
    exact ⟨q, [], le_rfl, by simp⟩
  ibfsComp := by
    intro q y hy
    have hnil : y = [] := List.eq_nil_of_length_eq_zero hy
    left
    refine ⟨{q}, List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩, by simp [hnil]⟩

private theorem bfsImages_step_props (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    let l2 := selfReduceMinimal minSize (calculateImages A st.lBFS)
    (∀ X ∈ l2, ∃ x : List (Fin k), x.length = st.bfsSteps + 1 ∧ image A Finset.univ x = X) ∧
    (∀ x : List (Fin k), x.length = st.bfsSteps + 1 →
      (∃ X ∈ l2, X ⊆ image A Finset.univ x) ∨
        ∃ x' : List (Fin k), x'.length < st.bfsSteps + 1 ∧
          image A Finset.univ x' ⊆ image A Finset.univ x) := by
  dsimp only
  constructor
  · intro X hX
    have hX1 := ((mem_selfReduceMinimal_iff minSize _ X).mp hX).1
    rcases mem_calculateImages.mp hX1 with ⟨S, hS, a, rfl⟩
    rcases hInv.bfsSound S hS with ⟨x, hxlen, rfl⟩
    exact ⟨x ++ [a], by simp [hxlen], image_concat A Finset.univ x a⟩
  · intro x hxlen
    have hne : x ≠ [] := by intro h; simp [h] at hxlen
    let x₀ := x.dropLast
    let a := x.getLast hne
    have hxEq : x = x₀ ++ [a] := (List.dropLast_append_getLast hne).symm
    have hx₀len : x₀.length = st.bfsSteps := by
      have h := congrArg List.length hxEq
      simp only [List.length_append, List.length_singleton] at h
      omega
    rcases hInv.bfsComp x₀ hx₀len with ⟨S, hSL, hSsub⟩ | ⟨x', hx'lt, hx'sub⟩
    · have hImgMem : imageStep A S a ∈ calculateImages A st.lBFS :=
        mem_calculateImages.mpr ⟨S, hSL, a, rfl⟩
      rcases exists_subset_in_selfReduceMinimal minSize _ hImgMem with ⟨X, hX2, hXsub⟩
      left
      refine ⟨X, hX2, hXsub.trans ?_⟩
      rw [hxEq, image_concat]
      exact imageStep_mono A hSsub a
    · right
      refine ⟨x' ++ [a], by simp; omega, ?_⟩
      rw [hxEq, image_concat, image_concat]
      exact imageStep_mono A hx'sub a

/-- Forward `BFS` step with history preserves `BiBFSInv`. -/
theorem biBFSInv_bfsStep (minSize : ℕ) (pruneHist : Bool) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    BiBFSInv A (bfsStep minSize pruneHist A st) := by
  have hStep := bfsImages_step_props minSize A hInv
  let h0 := if pruneHist then pruneBFSHistory minSize st.lBFS st.hBFS else st.hBFS
  have hh0Sub : ∀ S ∈ h0, S ∈ st.hBFS := by
    intro S hS
    cases pruneHist with
    | true => exact mem_of_mem_pruneBFSHistory hS
    | false => exact hS
  have hl3Sound : ∀ X ∈ (bfsStep minSize pruneHist A st).lBFS,
      ∃ x : List (Fin k), x.length = st.bfsSteps + 1 ∧ image A Finset.univ x = X := by
    intro X hX
    have hX2 := ((mem_markSupersets_kept_iff minSize (lexSortDedup_pairwise h0) X).mp hX).1
    exact hStep.1 X hX2
  refine ⟨hl3Sound, ?_, ?_, hInv.ibfsSound, hInv.hIBFSSound, hInv.ibfsComp⟩
  · intro S hS
    rcases List.mem_append.mp hS with hSh0 | hSl3
    · rcases hInv.hBFSSound S (hh0Sub S hSh0) with ⟨x, hxle, hxEq⟩
      exact ⟨x, by change x.length ≤ st.bfsSteps + 1; omega, hxEq⟩
    · rcases hl3Sound S hSl3 with ⟨x, hxEqLen, hxEq⟩
      exact ⟨x, le_of_eq hxEqLen, hxEq⟩
  · intro x hxlen
    rcases hStep.2 x hxlen with ⟨X, hX2, hXsub⟩ | hshort
    · by_cases hdom : ∃ S ∈ lexSortDedup h0, S ⊆ X
      · rcases hdom with ⟨S, hSh0, hSX⟩
        have hSh : S ∈ st.hBFS := hh0Sub S (mem_lexSortDedup.mp hSh0)
        rcases hInv.hBFSSound S hSh with ⟨x', hx'le, rfl⟩
        right
        exact ⟨x', by change x'.length < st.bfsSteps + 1; omega, hSX.trans hXsub⟩
      · left
        refine ⟨X, ?_, hXsub⟩
        exact (mem_markSupersets_kept_iff minSize (lexSortDedup_pairwise h0) X).mpr ⟨hX2, hdom⟩
    · exact Or.inr hshort

/-- Forward `BFS^NH` step without history preserves `BiBFSInv`. -/
theorem biBFSInv_bfsNHStep (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    BiBFSInv A (bfsNHStep minSize A st) := by
  have hStep := bfsImages_step_props minSize A hInv
  exact ⟨hStep.1, fun _ h ↦ by simp [bfsNHStep] at h, hStep.2,
    hInv.ibfsSound, hInv.hIBFSSound, hInv.ibfsComp⟩

private theorem ibfsPreimages_step_props (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    let l2 := selfReduceMaximal minSize (calculatePreimages A st.lIBFS)
    (∀ Y ∈ l2, ∃ (q : Fin n) (y : List (Fin k)),
      y.length = st.ibfsSteps + 1 ∧ preimage A {q} y = Y) ∧
    (∀ (q : Fin n) (y : List (Fin k)), y.length = st.ibfsSteps + 1 →
      (∃ Y ∈ l2, preimage A {q} y ⊆ Y) ∨
        ∃ (q' : Fin n) (y' : List (Fin k)),
          y'.length < st.ibfsSteps + 1 ∧ preimage A {q} y ⊆ preimage A {q'} y') := by
  dsimp only
  constructor
  · intro Y hY
    have hY1 := ((mem_selfReduceMaximal_iff minSize _ Y).mp hY).1
    rcases mem_calculatePreimages.mp hY1 with ⟨S, hS, a, rfl⟩
    rcases hInv.ibfsSound S hS with ⟨q, y, hylen, rfl⟩
    exact ⟨q, a :: y, by simp [hylen], preimage_cons A {q} a y⟩
  · intro q y hylen
    cases y with
    | nil => simp at hylen
    | cons a y₀ =>
      have hy₀len : y₀.length = st.ibfsSteps := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hylen
        exact hylen
      rcases hInv.ibfsComp q y₀ hy₀len with ⟨S, hSL, hSsub⟩ | ⟨q', y', hy'lt, hy'sub⟩
      · have hPreMem : preimageStep A S a ∈ calculatePreimages A st.lIBFS :=
          mem_calculatePreimages.mpr ⟨S, hSL, a, rfl⟩
        rcases exists_superset_in_selfReduceMaximal minSize _ hPreMem with ⟨Y, hY2, hYsub⟩
        left
        refine ⟨Y, hY2, ?_⟩
        rw [preimage_cons]
        exact (preimageStep_mono A hSsub a).trans hYsub
      · right
        refine ⟨q', a :: y', by simp; omega, ?_⟩
        rw [preimage_cons, preimage_cons]
        exact preimageStep_mono A hy'sub a

/-- Inverse `IBFS` step with history preserves `BiBFSInv`. -/
theorem biBFSInv_ibfsStep (minSize : ℕ) (pruneHist : Bool) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    BiBFSInv A (ibfsStep minSize pruneHist A st) := by
  have hStep := ibfsPreimages_step_props minSize A hInv
  let h0 := if pruneHist then pruneIBFSHistory minSize st.hIBFS else st.hIBFS
  have hh0Sub : ∀ S ∈ h0, S ∈ st.hIBFS := by
    intro S hS
    cases pruneHist with
    | true => exact mem_of_mem_pruneIBFSHistory hS
    | false => exact hS
  have hl3Sound : ∀ Y ∈ (ibfsStep minSize pruneHist A st).lIBFS,
      ∃ (q : Fin n) (y : List (Fin k)), y.length = st.ibfsSteps + 1 ∧ preimage A {q} y = Y := by
    intro Y hY
    have hY2 := ((mem_markSubsets_kept_iff minSize h0 _ Y).mp hY).1
    exact hStep.1 Y hY2
  refine ⟨hInv.bfsSound, hInv.hBFSSound, hInv.bfsComp, hl3Sound, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.mp hS with hSh0 | hSl3
    · rcases hInv.hIBFSSound S (hh0Sub S hSh0) with ⟨q, y, hyle, hyEq⟩
      exact ⟨q, y, by change y.length ≤ st.ibfsSteps + 1; omega, hyEq⟩
    · rcases hl3Sound S hSl3 with ⟨q, y, hyEqLen, hyEq⟩
      exact ⟨q, y, le_of_eq hyEqLen, hyEq⟩
  · intro q y hylen
    rcases hStep.2 q y hylen with ⟨Y, hY2, hYsub⟩ | hshort
    · by_cases hdom : ∃ S ∈ h0, Y ⊆ S
      · rcases hdom with ⟨S, hSh0, hYS⟩
        have hSh : S ∈ st.hIBFS := hh0Sub S hSh0
        rcases hInv.hIBFSSound S hSh with ⟨q', y', hy'le, rfl⟩
        right
        exact ⟨q', y', by change y'.length < st.ibfsSteps + 1; omega, hYsub.trans hYS⟩
      · left
        refine ⟨Y, ?_, hYsub⟩
        exact (mem_markSubsets_kept_iff minSize h0 _ Y).mpr ⟨hY2, hdom⟩
    · exact Or.inr hshort

/-- Inverse `IBFS^NH` step without history preserves `BiBFSInv`. -/
theorem biBFSInv_ibfsNHStep (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    {st : BiBFSState n} (hInv : BiBFSInv A st) :
    BiBFSInv A (ibfsNHStep minSize A st) := by
  have hStep := ibfsPreimages_step_props minSize A hInv
  exact ⟨hInv.bfsSound, hInv.hBFSSound, hInv.bfsComp,
    hStep.1, fun _ h ↦ by simp [ibfsNHStep] at h, hStep.2⟩

/-- **Meet-condition soundness and completeness under `BiBFSInv` (`main.tex:293-298, 346`)**:
if no synchronizing word of length `< st.bfsSteps + st.ibfsSteps` exists, then
`hasMeet minSize st = true` iff a synchronizing word of length `st.bfsSteps + st.ibfsSteps`
exists. -/
theorem hasMeet_iff_exists_syncTrace_of_inv (minSize : ℕ) (A : FLTS (Fin n) (Fin k))
    (hn : 1 ≤ n) {st : BiBFSState n} (hInv : BiBFSInv A st)
    (hNoShort : ∀ w : List (Fin k), A.IsSyncTrace w → st.bfsSteps + st.ibfsSteps ≤ w.length) :
    hasMeet minSize st = true ↔
      ∃ w : List (Fin k), w.length = st.bfsSteps + st.ibfsSteps ∧ A.IsSyncTrace w := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [hasMeet_eq_true_iff]
  constructor
  · rintro ⟨X, hXL, Y, hYL, hsub⟩
    rcases hInv.bfsSound X hXL with ⟨x, hxlen, rfl⟩
    rcases hInv.ibfsSound Y hYL with ⟨q, y, hylen, rfl⟩
    exact ⟨x ++ y, by simp [hxlen, hylen], isSyncTrace_append_of_image_subset_preimage A hsub⟩
  · intro hex
    rcases (exists_syncTrace_length_add_iff_meet A st.bfsSteps st.ibfsSteps).mp hex with
      ⟨x, y, q, hxlen, hylen, hsub⟩
    have hXex : ∃ X ∈ st.lBFS, X ⊆ image A Finset.univ x := by
      rcases hInv.bfsComp x hxlen with h | ⟨x', hx'lt, hx'sub⟩
      · exact h
      · have hs := isSyncTrace_append_of_image_subset_preimage A (hx'sub.trans hsub)
        have hle := hNoShort (x' ++ y) hs
        simp only [List.length_append, hylen] at hle
        omega
    have hYex : ∃ Y ∈ st.lIBFS, preimage A {q} y ⊆ Y := by
      rcases hInv.ibfsComp q y hylen with h | ⟨q', y', hy'lt, hy'sub⟩
      · exact h
      · have hs := isSyncTrace_append_of_image_subset_preimage A (hsub.trans hy'sub)
        have hle := hNoShort (x ++ y') hs
        simp only [List.length_append, hxlen] at hle
        omega
    rcases hXex with ⟨X, hXL, hXsub⟩
    rcases hYex with ⟨Y, hYL, hYsub⟩
    exact ⟨X, hXL, Y, hYL, hXsub.trans (hsub.trans hYsub)⟩

private theorem biBFSLoop_nonDFSStep {maxCard : ℕ} {cfg : BiBFSConfig n}
    {A : FLTS (Fin n) (Fin k)} {hSync : A.HasSyncTrace} (hn : 2 ≤ n)
    {st' : BiBFSState n} {r R : ℕ}
    (hInv' : BiBFSInv A st') (hSum' : st'.bfsSteps + st'.ibfsSteps = r)
    (hNoShort : r ≤ resetThreshold A hSync)
    (ih : r + 1 ≤ resetThreshold A hSync →
      biBFSLoop maxCard cfg A st' (r + 1) R = resetThreshold A hSync) :
    (if hasMeet cfg.minSize st' then r else biBFSLoop maxCard cfg A st' (r + 1) R) =
      resetThreshold A hSync := by
  have hNoShort' : ∀ w : List (Fin k), A.IsSyncTrace w →
      st'.bfsSteps + st'.ibfsSteps ≤ w.length :=
    fun w hw ↦ le_trans (hSum' ▸ hNoShort) (resetThreshold_le_length A hSync hw)
  cases hMeet : hasMeet cfg.minSize st' with
  | true =>
    simp only [↓reduceIte]
    rcases (hasMeet_iff_exists_syncTrace_of_inv cfg.minSize A (by omega) hInv' hNoShort').mp
        hMeet with ⟨w, hwlen, hwsync⟩
    have hle := resetThreshold_le_length A hSync hwsync
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : r + 1 ≤ resetThreshold A hSync := by
      by_contra hltRT
      obtain ⟨w, hwlen, hwsync⟩ := exists_syncTrace_length_eq_resetThreshold A hSync
      have hTrue : hasMeet cfg.minSize st' = true :=
        (hasMeet_iff_exists_syncTrace_of_inv cfg.minSize A (by omega) hInv' hNoShort').mpr
          ⟨w, by omega, hwsync⟩
      simp [hMeet] at hTrue
    exact ih hgt

private theorem biBFSLoop_eq_resetThreshold (maxCard : ℕ) (cfg : BiBFSConfig n)
    (hSplit : cfg.dfsCfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) (hSync : A.HasSyncTrace) (hn : 2 ≤ n)
    (hMaxCard : maxCard = n ∨
      (maxCard = n - 1 ∧ ∀ st r R, cfg.chooseStep st r R = .dfs → 1 ≤ st.bfsSteps)) :
    ∀ (m : ℕ) (st : BiBFSState n) (r R : ℕ),
      R - r ≤ m →
      BiBFSInv A st →
      r = st.bfsSteps + st.ibfsSteps + 1 →
      r ≤ resetThreshold A hSync →
      resetThreshold A hSync ≤ R →
      biBFSLoop maxCard cfg A st r R = resetThreshold A hSync := by
  intro m
  induction m with
  | zero =>
    intro st r R hm _ _ hleR hUpper
    rw [biBFSLoop]
    have hnotlt : ¬ r < R := by omega
    simp only [hnotlt, ↓reduceIte]
    omega
  | succ m ih =>
    intro st r R hm hInv hr hNoShort hUpper
    rw [biBFSLoop]
    by_cases hlt : r < R
    · simp only [hlt, ↓reduceIte]
      cases hchoice : cfg.chooseStep st r R with
      | dfs =>
        dsimp only
        have hWF := buildStaticTrie_wf cfg.minLeaf st.lBFS
        have hBFSSoundT : ∀ X ∈ (buildStaticTrie cfg.minLeaf st.lBFS).sets,
            ∃ x : List (Fin k), x.length = st.bfsSteps ∧ image A Finset.univ x = X := by
          intro X hX
          exact hInv.bfsSound X (mem_buildStaticTrie_sets.mp hX)
        have hBFSCompT : ∀ x : List (Fin k), x.length = st.bfsSteps →
            (∃ X ∈ (buildStaticTrie cfg.minLeaf st.lBFS).sets, X ⊆ image A Finset.univ x) ∨
              ∃ x' : List (Fin k), x'.length < st.bfsSteps ∧
                image A Finset.univ x' ⊆ image A Finset.univ x := by
          intro x hx
          rcases hInv.bfsComp x hx with ⟨X, hX, hsub⟩ | hshort
          · exact Or.inl ⟨X, mem_buildStaticTrie_sets.mpr hX, hsub⟩
          · exact Or.inr hshort
        rcases hMaxCard with rfl | ⟨rfl, hDFSPre⟩
        · exact dfs_eq_resetThreshold hSplit A hSync hn hWF hr hNoShort hUpper
            hBFSSoundT hBFSCompT hInv.ibfsSound hInv.ibfsComp
        · exact dfsLiteral_eq_resetThreshold hSplit A hSync hn hWF (hDFSPre st r R hchoice)
            hr hNoShort hUpper hBFSSoundT hBFSCompT hInv.ibfsSound hInv.ibfsComp
      | bfs =>
        dsimp only
        have hInv' := biBFSInv_bfsStep cfg.minSize (cfg.pruneBFSHist st) A hInv
        have hSum' : (bfsStep cfg.minSize (cfg.pruneBFSHist st) A st).bfsSteps +
            (bfsStep cfg.minSize (cfg.pruneBFSHist st) A st).ibfsSteps = r := by
          simp only [bfsStep]; omega
        exact biBFSLoop_nonDFSStep hn hInv' hSum' hNoShort
          fun hgt ↦ ih _ (r + 1) R (by omega) hInv' (by omega) hgt hUpper
      | bfsNH =>
        dsimp only
        have hInv' := biBFSInv_bfsNHStep cfg.minSize A hInv
        have hSum' : (bfsNHStep cfg.minSize A st).bfsSteps +
            (bfsNHStep cfg.minSize A st).ibfsSteps = r := by
          simp only [bfsNHStep]; omega
        exact biBFSLoop_nonDFSStep hn hInv' hSum' hNoShort
          fun hgt ↦ ih _ (r + 1) R (by omega) hInv' (by omega) hgt hUpper
      | ibfs =>
        dsimp only
        have hInv' := biBFSInv_ibfsStep cfg.minSize (cfg.pruneIBFSHist st) A hInv
        have hSum' : (ibfsStep cfg.minSize (cfg.pruneIBFSHist st) A st).bfsSteps +
            (ibfsStep cfg.minSize (cfg.pruneIBFSHist st) A st).ibfsSteps = r := by
          simp only [ibfsStep]; omega
        exact biBFSLoop_nonDFSStep hn hInv' hSum' hNoShort
          fun hgt ↦ ih _ (r + 1) R (by omega) hInv' (by omega) hgt hUpper
      | ibfsNH =>
        dsimp only
        have hInv' := biBFSInv_ibfsNHStep cfg.minSize A hInv
        have hSum' : (ibfsNHStep cfg.minSize A st).bfsSteps +
            (ibfsNHStep cfg.minSize A st).ibfsSteps = r := by
          simp only [ibfsNHStep]; omega
        exact biBFSLoop_nonDFSStep hn hInv' hSum' hNoShort
          fun hgt ↦ ih _ (r + 1) R (by omega) hInv' (by omega) hgt hUpper
    · simp only [hlt, ↓reduceIte]
      omega

/-- **Main Theorem 1 (Exactness of Literal Algorithm 1 + Algorithm 3,
`main.tex:309-352, 580-613`)**: for any synchronizing automaton `A : FLTS (Fin n) (Fin k)` with
`2 ≤ n`, any upper bound `R ≥ resetThreshold A hSync`, any valid DFS splitting policy, and any
step-selection strategy entering DFS only after at least one BFS step (`1 ≤ st.bfsSteps`),
`biBFSLiteral cfg A R` returns the exact reset threshold `resetThreshold A hSync`. -/
theorem biBFSLiteral_eq_resetThreshold (cfg : BiBFSConfig n)
    (hSplit : cfg.dfsCfg.HasValidSplit)
    (hDFSPre : ∀ st r R, cfg.chooseStep st r R = .dfs → 1 ≤ st.bfsSteps)
    (A : FLTS (Fin n) (Fin k)) (hSync : A.HasSyncTrace) (hn : 2 ≤ n)
    {R : ℕ} (hUpper : resetThreshold A hSync ≤ R) :
    biBFSLiteral cfg A R = resetThreshold A hSync := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact biBFSLoop_eq_resetThreshold (n - 1) cfg hSplit A hSync hn (Or.inr ⟨rfl, hDFSPre⟩)
    (R - 1) (BiBFSState.init n) 1 R le_rfl (biBFSInv_init A) rfl
    (resetThreshold_pos_of_nontrivial A hSync) hUpper

/-- **Main Theorem 2 (Exactness of Algorithm 1 with Extended Phase 2 DFS,
`main.tex:309-352, 580-613`)**: for any synchronizing automaton `A : FLTS (Fin n) (Fin k)` with
`2 ≤ n`, any upper bound `R ≥ resetThreshold A hSync`, any valid DFS splitting policy, and
**any** step-selection policy `cfg.chooseStep` (even switching to DFS at `bfsSteps = 0`),
`biBFS cfg A R` returns the exact reset threshold `resetThreshold A hSync`. -/
theorem biBFS_eq_resetThreshold (cfg : BiBFSConfig n)
    (hSplit : cfg.dfsCfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) (hSync : A.HasSyncTrace) (hn : 2 ≤ n)
    {R : ℕ} (hUpper : resetThreshold A hSync ≤ R) :
    biBFS cfg A R = resetThreshold A hSync := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact biBFSLoop_eq_resetThreshold n cfg hSplit A hSync hn (Or.inl rfl)
    (R - 1) (BiBFSState.init n) 1 R le_rfl (biBFSInv_init A) rfl
    (resetThreshold_pos_of_nontrivial A hSync) hUpper

/-- **Main Theorem 3 (General Finite Automaton Lift)**: for any finite types `Q` (`|Q| ≥ 2`) and
`α`, transporting `A : Cslib.FLTS Q α` along `Fintype.equivFin` and running `biBFS` computes
`resetThreshold A hSync` exactly. -/
theorem biBFS_general_eq_resetThreshold {Q α : Type*} [Fintype Q] [Fintype α]
    (A : FLTS Q α) (hSync : A.HasSyncTrace) (hcard : 2 ≤ Fintype.card Q)
    (cfg : BiBFSConfig (Fintype.card Q)) (hSplit : cfg.dfsCfg.HasValidSplit)
    {R : ℕ} (hUpper : resetThreshold A hSync ≤ R) :
    let eQ := Fintype.equivFin Q
    let eα := Fintype.equivFin α
    biBFS cfg (reindexFLTS eQ eα A) R = resetThreshold A hSync := by
  dsimp only
  let eQ := Fintype.equivFin Q
  let eα := Fintype.equivFin α
  have hSync' : (reindexFLTS eQ eα A).HasSyncTrace :=
    (hasSyncTrace_reindexFLTS_iff eQ eα A).mpr hSync
  have hRT : resetThreshold (reindexFLTS eQ eα A) hSync' = resetThreshold A hSync :=
    resetThreshold_reindexFLTS eQ eα A hSync
  rw [← hRT]
  exact biBFS_eq_resetThreshold cfg hSplit (reindexFLTS eQ eα A) hSync' hcard (hRT.symm ▸ hUpper)

end BiBFSInvariant

section NonVacuityWitnesses

/-- The canonical `n`-state binary Černý automaton `C_n` (`main.tex:143, 677`):
letter `0` maps `0 ↦ 1` and fixes all other states, and letter `1` is the cyclic shift
`q ↦ (q + 1) mod n`. -/
@[expose] def cernyAutomaton (n : ℕ) (hn : 2 ≤ n) : FLTS (Fin n) (Fin 2) where
  tr q a :=
    if a = 0 then
      if q.val = 0 then ⟨1, by omega⟩ else q
    else
      ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Concrete 3-state Černý automaton `C₃` (`n = 3, k = 2`). -/
@[expose] def cerny3 : FLTS (Fin 3) (Fin 2) :=
  cernyAutomaton 3 (by omega)

/-- The word `0, 1, 1, 0` (`abba`) synchronizes `C₃` to state `1`. -/
theorem cerny3_isSyncTrace_abba : cerny3.IsSyncTrace [0, 1, 1, 0] := by
  intro p q
  fin_cases p <;> fin_cases q <;> decide

/-- `C₃` is synchronizing. -/
theorem cerny3_hasSyncTrace : cerny3.HasSyncTrace :=
  ⟨[0, 1, 1, 0], cerny3_isSyncTrace_abba⟩

private theorem cerny3_no_short_sync (w : List (Fin 2)) (hw : cerny3.IsSyncTrace w) :
    4 ≤ w.length := by
  by_contra hlt
  have hle : w.length ≤ 3 := by omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · have h := hw 0 1; cases h
  · fin_cases a
    · have h := hw 1 2; cases h
    · have h := hw 0 1; cases h
  · fin_cases a <;> fin_cases b
    · have h := hw 1 2; cases h
    · have h := hw 1 2; cases h
    · have h := hw 0 1; cases h
    · have h := hw 0 1; cases h
  · fin_cases a <;> fin_cases b <;> fin_cases c
    · have h := hw 1 2; cases h
    · have h := hw 1 2; cases h
    · have h := hw 0 2; cases h
    · have h := hw 1 2; cases h
    · have h := hw 0 1; cases h
    · have h := hw 0 1; cases h
    · have h := hw 0 2; cases h
    · have h := hw 0 1; cases h
  · simp only [List.length_cons] at hle; omega

/-- `C₃` meets the Černý bound `(3 - 1)² = 4` exactly (`main.tex:143, 677`). -/
theorem cerny3_resetThreshold : resetThreshold cerny3 cerny3_hasSyncTrace = 4 := by
  rw [resetThreshold_eq_iff]
  exact ⟨⟨[0, 1, 1, 0], rfl, cerny3_isSyncTrace_abba⟩, cerny3_no_short_sync⟩

/-- Concrete non-degenerate `BiBFSConfig` that takes a `BFS` step, an `IBFS` step, and then
switches to Phase 2 `DFS` (satisfying `1 ≤ st.bfsSteps` whenever `.dfs` is chosen). -/
@[expose] def sampleBiBFSConfig (n : ℕ) : BiBFSConfig n where
  minSize := 2
  minLeaf := 2
  chooseStep := fun st _ _ ↦
    if st.bfsSteps = 0 then .bfs
    else if st.ibfsSteps = 0 then .ibfs
    else .dfs
  pruneBFSHist := fun _ ↦ true
  pruneIBFSHist := fun _ ↦ true
  dfsCfg := defaultDFSConfig 4

/-- **Joint intended-domain non-vacuity witness for `biBFSLiteral_eq_resetThreshold`,
`biBFS_eq_resetThreshold`, `buildStaticTrie_height_lt`, and `markSupersets` on the 3-state
Černý automaton `C₃`** (reset threshold `4`, upper bound `6`): all hypotheses hold simultaneously
and both algorithms return `4`. -/
theorem nonvacuity_biBFS_cerny3 :
    let cfg := sampleBiBFSConfig 3
    cfg.dfsCfg.HasValidSplit ∧
      (∀ st r R, cfg.chooseStep st r R = .dfs → 1 ≤ st.bfsSteps) ∧
      biBFSLiteral cfg cerny3 6 = 4 ∧
      biBFS cfg cerny3 6 = 4 := by
  have hSplit : (sampleBiBFSConfig 3).dfsCfg.HasValidSplit :=
    defaultDFSConfig_hasValidSplit 4
  have hDFSPre : ∀ st r R, (sampleBiBFSConfig 3).chooseStep st r R = .dfs → 1 ≤ st.bfsSteps := by
    intro st _ _ h
    simp only [sampleBiBFSConfig] at h
    by_cases h0 : st.bfsSteps = 0
    · simp [h0] at h
    · omega
  have hUpper : resetThreshold cerny3 cerny3_hasSyncTrace ≤ 6 := by
    rw [cerny3_resetThreshold]
    omega
  refine ⟨hSplit, hDFSPre, ?_, ?_⟩
  · rw [biBFSLiteral_eq_resetThreshold _ hSplit hDFSPre cerny3 cerny3_hasSyncTrace (by omega)
      hUpper, cerny3_resetThreshold]
  · rw [biBFS_eq_resetThreshold _ hSplit cerny3 cerny3_hasSyncTrace (by omega) hUpper,
      cerny3_resetThreshold]

/-- Concrete 3-state synchronizing automaton with unique sink state `0` (`main.tex:679-680`):
letter `0` shifts `2 ↦ 1 ↦ 0 ↦ 0` and letter `1` swaps `1 ↔ 2` while fixing `0`. -/
@[expose] def sinkAutomaton3 : FLTS (Fin 3) (Fin 2) where
  tr q a :=
    if a = 0 then
      match q with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 1
    else
      match q with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 1

/-- Joint non-vacuity witness for the sink-state theorems (`main.tex:679-680`): `0` is the unique
sink state of `sinkAutomaton3`, `sinkAutomaton3` is synchronizing (via `[0, 0]`), and every
synchronizing word maps every state to `0`. -/
theorem nonvacuity_sinkAutomaton3 :
    IsSinkState sinkAutomaton3 0 ∧
      sinkAutomaton3.HasSyncTrace ∧
      (∀ q : Fin 3, IsSinkState sinkAutomaton3 q → q = 0) ∧
      (∀ w : List (Fin 2), sinkAutomaton3.IsSyncTrace w →
        ∀ q : Fin 3, sinkAutomaton3.mtr q w = 0) := by
  have h0 : IsSinkState sinkAutomaton3 0 := by
    rw [isSinkState_iff]
    intro a
    fin_cases a <;> rfl
  have hSync : sinkAutomaton3.HasSyncTrace := by
    refine ⟨[0, 0], fun p q ↦ ?_⟩
    fin_cases p <;> fin_cases q <;> decide
  exact ⟨h0, hSync,
    fun q hq ↦ sinkState_unique_of_hasSyncTrace hSync hq h0,
    fun _ hw q ↦ mtr_eq_sinkState_of_isSyncTrace h0 hw q⟩

end NonVacuityWitnesses

end Papers.arxiv_2207_05495
