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
public import Papers.arxiv_2207_05495.Defs
public import Papers.arxiv_2207_05495.MarkSupersets
public import Papers.arxiv_2207_05495.StaticRadixTrie

import Mathlib.Data.List.Nodup

/-! # Inverse Depth-First Search (`DFS`, Algorithm 3)

Formalizes the recursive inverse depth-first search procedure `DFS` (Section 2.2.2, Algorithm 3,
`main.tex:569-613`), including preimage expansion (`CalculatePreimages`), descending-cardinality
sorting, optional deduplication, top-`C` subset reduction via `MarkSubsets`, cardinality-grouped
joint queries against the static radix trie, and memory-bounded list splitting.

Both the literal Algorithm 3 cardinality loop `c ∈ {2, ..., n - 1}` (`dfsLiteral`,
`main.tex:596`, proved exact whenever at least one BFS step has been performed) and the extended
range `c ∈ {2, ..., n}` (`dfs`, proved exact for all `b ≥ 0`) are formalized, together with a
compiling 3-state counterexample (`dfsLiteral_fails_when_zero_bfs_steps`) documenting the `b = 0`
boundary condition in `README.md`.
-/

public section

namespace Papers.arxiv_2207_05495

open Cslib

section DFSPrimitives

variable {n k : ℕ}

/-- Computes all single-letter preimages of subsets in `L` (`CalculatePreimages`,
`main.tex:588`). -/
@[expose] def calculatePreimages (A : FLTS (Fin n) (Fin k))
    (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  L.flatMap fun S ↦ (List.finRange k).map fun a ↦ preimageStep A S a

/-- Membership characterization for `calculatePreimages`. -/
theorem mem_calculatePreimages {A : FLTS (Fin n) (Fin k)} {L : List (Finset (Fin n))}
    {Y : Finset (Fin n)} :
    Y ∈ calculatePreimages A L ↔ ∃ S ∈ L, ∃ a : Fin k, preimageStep A S a = Y := by
  simp [calculatePreimages]

/-- Ordered insertion by non-increasing cardinality. -/
@[expose] def insertDescCard (s : Finset (Fin n)) :
    List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => [s]
  | t :: ts => if t.card ≤ s.card then s :: t :: ts else t :: insertDescCard s ts

/-- Sorts a list of subsets in order of decreasing cardinality (`main.tex:573, 589`). -/
@[expose] def sortByDescCard (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  L.foldr insertDescCard []

private theorem insertDescCard_perm (s : Finset (Fin n)) (L : List (Finset (Fin n))) :
    (insertDescCard s L).Perm (s :: L) := by
  induction L with
  | nil => simp [insertDescCard]
  | cons t ts ih =>
    unfold insertDescCard
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons t).trans (List.Perm.swap s t ts)

/-- `sortByDescCard L` is a permutation of `L`. -/
theorem sortByDescCard_perm (L : List (Finset (Fin n))) : (sortByDescCard L).Perm L := by
  induction L with
  | nil => simp [sortByDescCard]
  | cons s ss ih =>
    exact (insertDescCard_perm s _).trans (ih.cons s)

/-- Membership is preserved by `sortByDescCard`. -/
@[simp] theorem mem_sortByDescCard {L : List (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ sortByDescCard L ↔ s ∈ L :=
  (sortByDescCard_perm L).mem_iff

private theorem insertDescCard_pairwise (s : Finset (Fin n)) {L : List (Finset (Fin n))}
    (hL : L.Pairwise fun a b ↦ b.card ≤ a.card) :
    (insertDescCard s L).Pairwise fun a b ↦ b.card ≤ a.card := by
  induction L with
  | nil => simp [insertDescCard]
  | cons t ts ih =>
    rw [List.pairwise_cons] at hL
    unfold insertDescCard
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hL⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hle
      · exact le_trans (hL.1 x hxt) hle
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hL.2⟩
      intro x hx
      have hx' := (insertDescCard_perm s ts).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hxt
      · omega
      · exact hL.1 x hxt

/-- `sortByDescCard L` is sorted in non-increasing order of cardinality. -/
theorem sortByDescCard_pairwise (L : List (Finset (Fin n))) :
    (sortByDescCard L).Pairwise fun a b ↦ b.card ≤ a.card := by
  induction L with
  | nil => simp [sortByDescCard]
  | cons s ss ih =>
    exact insertDescCard_pairwise s ih

/-- Deletes from the tail `L.drop C` all subsets of the `C` leading (largest) sets `L.take C`
using Algorithm 2's `markSubsets` (`main.tex:594`). -/
@[expose] def reduceByTopC (minSize C : ℕ) (L : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  let top := L.take C
  let rest := L.drop C
  top ++ (markSubsets minSize top rest).1

/-- Every set surviving `reduceByTopC` belonged to `L`. -/
theorem mem_of_mem_reduceByTopC {minSize C : ℕ} {L : List (Finset (Fin n))}
    {Y : Finset (Fin n)} (hY : Y ∈ reduceByTopC minSize C L) : Y ∈ L := by
  unfold reduceByTopC at hY
  dsimp only at hY
  rw [← List.take_append_drop C L]
  rcases List.mem_append.mp hY with htop | hkept
  · exact List.mem_append_left _ htop
  · exact List.mem_append_right _ ((mem_markSubsets_kept_iff minSize _ _ Y).mp hkept).1

/-- Every set in `L` is contained in some set surviving `reduceByTopC`. -/
theorem exists_superset_in_reduceByTopC (minSize C : ℕ) (L : List (Finset (Fin n)))
    {Y : Finset (Fin n)} (hY : Y ∈ L) :
    ∃ Y' ∈ reduceByTopC minSize C L, Y ⊆ Y' := by
  have hY' : Y ∈ L.take C ++ L.drop C := by simpa [List.take_append_drop] using hY
  rcases List.mem_append.mp hY' with htop | hrest
  · exact ⟨Y, List.mem_append_left _ htop, Finset.Subset.refl _⟩
  · by_cases hdom : ∃ Z ∈ L.take C, Y ⊆ Z
    · rcases hdom with ⟨Z, hZ, hsub⟩
      exact ⟨Z, List.mem_append_left _ hZ, hsub⟩
    · refine ⟨Y, List.mem_append_right _ ?_, Finset.Subset.refl _⟩
      exact (mem_markSubsets_kept_iff minSize (L.take C) (L.drop C) Y).mpr ⟨hrest, hdom⟩

/-- Splits `L` into contiguous chunks of size at most `chunkSize` (modeling the memory-bounded
splitting `Split(L_next)` of `main.tex:571, 606`). -/
@[expose] def chunkList (chunkSize : ℕ) (L : List (Finset (Fin n))) :
    List (List (Finset (Fin n))) :=
  if chunkSize = 0 then
    if L.isEmpty then [] else [L]
  else
    match L with
    | [] => []
    | x :: xs =>
      (x :: xs).take chunkSize :: chunkList chunkSize ((x :: xs).drop chunkSize)
termination_by L.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- `chunkList` partitions the elements of `L` without losing or adding any element. -/
theorem mem_chunkList_iff (chunkSize : ℕ) (L : List (Finset (Fin n))) (s : Finset (Fin n)) :
    s ∈ L ↔ ∃ P ∈ chunkList chunkSize L, s ∈ P := by
  rw [chunkList.eq_def]
  by_cases h0 : chunkSize = 0
  · simp only [h0, ↓reduceIte]
    cases L with
    | nil => simp
    | cons x xs => simp
  · simp only [h0, ↓reduceIte]
    cases L with
    | nil => simp
    | cons x xs =>
      have ih := mem_chunkList_iff chunkSize ((x :: xs).drop chunkSize) s
      conv_lhs => rw [← List.take_append_drop chunkSize (x :: xs)]
      rw [List.mem_append, ih]
      simp only [List.mem_cons, exists_eq_or_imp]
termination_by L.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Cardinality-grouped meet check against static radix trie `T` for cardinalities `c` with
`lo ≤ c ≤ hi` (`main.tex:596-602`). -/
@[expose] def checkCardRange (T : StaticRadixTrie n) (L : List (Finset (Fin n)))
    (lo hi : ℕ) : Bool :=
  ((List.range (hi + 1)).filter fun c ↦ decide (lo ≤ c)).any fun c ↦
    T.jointContainsSubset (L.filter fun Y ↦ decide (Y.card = c)) c

/-- **Correctness of cardinality-grouped meet checking (`main.tex:596-602`)**: for any
well-formed static radix trie `T`, `checkCardRange T L lo hi = true` iff there exist `X ∈ T.sets`
and `Y ∈ L` with `lo ≤ |Y| ≤ hi` and `X ⊆ Y`. -/
theorem checkCardRange_eq_true_iff {T : StaticRadixTrie n} (hWF : T.WF)
    (L : List (Finset (Fin n))) (lo hi : ℕ) :
    checkCardRange T L lo hi = true ↔
      ∃ X ∈ T.sets, ∃ Y ∈ L, lo ≤ Y.card ∧ Y.card ≤ hi ∧ X ⊆ Y := by
  unfold checkCardRange
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hhit⟩
    have hcBounds : c < hi + 1 ∧ lo ≤ c := by
      simpa [List.mem_filter, List.mem_range] using hc
    have hcard : ∀ Y ∈ L.filter (fun Y ↦ decide (Y.card = c)), Y.card = c := fun Y hY ↦ by
      simpa [List.mem_filter] using (List.mem_filter.mp hY).2
    rcases (T.jointContainsSubset_eq_true_iff hWF hcard).mp hhit with ⟨X, hXT, Y, hYL, hsub⟩
    have hYmem : Y ∈ L ∧ Y.card = c := by simpa [List.mem_filter] using hYL
    exact ⟨X, hXT, Y, hYmem.1, hYmem.2 ▸ hcBounds.2, by omega, hsub⟩
  · rintro ⟨X, hXT, Y, hYL, hlo, hhi, hsub⟩
    refine ⟨Y.card, ?_, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hlo⟩
    · have hcard : ∀ Z ∈ L.filter (fun Z ↦ decide (Z.card = Y.card)), Z.card = Y.card :=
        fun Z hZ ↦ by simpa [List.mem_filter] using (List.mem_filter.mp hZ).2
      rw [T.jointContainsSubset_eq_true_iff hWF hcard]
      exact ⟨X, hXT, Y, by simp [List.mem_filter, hYL], hsub⟩

end DFSPrimitives

section DFSAlgorithm

variable {n k : ℕ}

/-- Runtime configuration for the discretionary operations in Algorithm 3 (`main.tex:586-606`):
`minSize` for `MarkSubsets`, reduction budget `topC` (set to `20,000` in the paper),
duplicate-removal and reduction schedules, and list splitting policy `splitList`. -/
structure DFSConfig (n : ℕ) where
  /-- Threshold parameter `MIN` passed to `MarkSubsets`. -/
  minSize : ℕ
  /-- Number `C` of largest sets used for subset reduction (`main.tex:586, 594`). -/
  topC : ℕ
  /-- Schedule deciding whether to remove duplicates at depth `r` (`main.tex:590`). -/
  doDedup : ℕ → Bool
  /-- Schedule deciding whether to run top-`C` subset reduction at depth `r` (`main.tex:593`). -/
  doReduce : ℕ → Bool
  /-- Memory-bounded splitting function `Split` at depth `r` (`main.tex:571, 606`). -/
  splitList : ℕ → List (Finset (Fin n)) → List (List (Finset (Fin n)))

/-- Validity condition on `DFSConfig.splitList`: every call covers exactly the input list. -/
def DFSConfig.HasValidSplit (cfg : DFSConfig n) : Prop :=
  ∀ (r : ℕ) (L : List (Finset (Fin n))) (s : Finset (Fin n)),
    s ∈ L ↔ ∃ P ∈ cfg.splitList r L, s ∈ P

/-- Concrete default configuration matching the paper's parameters (`MIN = 10`, `C = 20000`,
chunked memory-bounded splitting). -/
@[expose] def defaultDFSConfig (chunkSize : ℕ) : DFSConfig n where
  minSize := 10
  topC := 20000
  doDedup := fun _ ↦ true
  doReduce := fun _ ↦ true
  splitList := fun _ L ↦ chunkList chunkSize L

/-- `defaultDFSConfig` satisfies `HasValidSplit`. -/
theorem defaultDFSConfig_hasValidSplit (chunkSize : ℕ) :
    (defaultDFSConfig (n := n) chunkSize).HasValidSplit :=
  fun _ L s ↦ mem_chunkList_iff chunkSize L s

/-- Single-level preparation in Algorithm 3 (lines 588-595): compute preimages, sort by
decreasing cardinality, optionally deduplicate, and optionally delete subsets of the `C` largest
sets via `MarkSubsets`. -/
@[expose] def dfsPrepareStep (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (L : List (Finset (Fin n))) (r : ℕ) : List (Finset (Fin n)) :=
  let lNext := calculatePreimages A L
  let lSorted := sortByDescCard lNext
  let lDedup := if cfg.doDedup r then lSorted.eraseDups else lSorted
  if cfg.doReduce r then reduceByTopC cfg.minSize cfg.topC lDedup else lDedup

/-- Soundness of `dfsPrepareStep`: every set produced is a single-letter preimage of a set in `L`.
-/
theorem mem_dfsPrepareStep_sound (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (L : List (Finset (Fin n))) (r : ℕ) {Y : Finset (Fin n)}
    (hY : Y ∈ dfsPrepareStep cfg A L r) :
    ∃ S ∈ L, ∃ a : Fin k, preimageStep A S a = Y := by
  unfold dfsPrepareStep at hY
  dsimp only at hY
  have h1 : Y ∈ (if cfg.doDedup r then (sortByDescCard (calculatePreimages A L)).eraseDups
      else sortByDescCard (calculatePreimages A L)) := by
    cases hred : cfg.doReduce r with
    | true =>
      simp only [hred, ↓reduceIte] at hY
      exact mem_of_mem_reduceByTopC hY
    | false =>
      simpa [hred] using hY
  have h2 : Y ∈ sortByDescCard (calculatePreimages A L) := by
    cases hdedup : cfg.doDedup r with
    | true =>
      simp only [hdedup, ↓reduceIte] at h1
      exact List.mem_eraseDups.mp h1
    | false =>
      simpa [hdedup] using h1
  exact mem_calculatePreimages.mp (mem_sortByDescCard.mp h2)

/-- Completeness (dominance preservation) of `dfsPrepareStep`: every single-letter preimage of a
set in `L` is contained in some set of `dfsPrepareStep cfg A L r`. -/
theorem exists_superset_in_dfsPrepareStep (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (L : List (Finset (Fin n))) (r : ℕ) {S : Finset (Fin n)} (hS : S ∈ L) (a : Fin k) :
    ∃ Y ∈ dfsPrepareStep cfg A L r, preimageStep A S a ⊆ Y := by
  have hpre : preimageStep A S a ∈ calculatePreimages A L :=
    mem_calculatePreimages.mpr ⟨S, hS, a, rfl⟩
  have hsort : preimageStep A S a ∈ sortByDescCard (calculatePreimages A L) :=
    mem_sortByDescCard.mpr hpre
  have hdedup : preimageStep A S a ∈
      (if cfg.doDedup r then (sortByDescCard (calculatePreimages A L)).eraseDups
        else sortByDescCard (calculatePreimages A L)) := by
    cases h : cfg.doDedup r with
    | true => simpa [h] using List.mem_eraseDups.mpr hsort
    | false => simpa [h] using hsort
  unfold dfsPrepareStep
  dsimp only
  cases hred : cfg.doReduce r with
  | true =>
    simp only [↓reduceIte]
    exact exists_superset_in_reduceByTopC cfg.minSize cfg.topC _ hdedup
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨preimageStep A S a, hdedup, Finset.Subset.refl _⟩

mutual
/-- Recursive core of **Algorithm 3 (`DFS`, `main.tex:580-613`)** parameterized by the upper
cardinality bound `maxCard` checked in the loop of line 596 (`n - 1` for literal Algorithm 3,
`n` for the extended version covering `b = 0`). Returns the updated upper bound `R' ≤ R`. -/
@[expose] def dfsCore (maxCard : ℕ) (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (T : StaticRadixTrie n) (L : List (Finset (Fin n))) (r R : ℕ) : ℕ :=
  if _hlt : r < R then
    let lNext := dfsPrepareStep cfg A L r
    if checkCardRange T lNext 2 maxCard then
      r
    else if _hlast : r + 1 ≥ R then
      R
    else
      dfsParts maxCard cfg A T (cfg.splitList r lNext) r R (by omega)
  else
    R
termination_by (R - r, 1, 0)

/-- Inner loop over split parts `L_part ∈ Split(L_next)` (`main.tex:606-611`), threading the
globally updated upper bound `R` and terminating early whenever `r = R - 1`. -/
@[expose] def dfsParts (maxCard : ℕ) (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (T : StaticRadixTrie n) :
    List (List (Finset (Fin n))) → (r R : ℕ) → r + 1 < R → ℕ
  | [], _, R, _ => R
  | part :: parts, r, R, _h =>
    let R' := min R (dfsCore maxCard cfg A T part (r + 1) R)
    if _hstop : r + 1 ≥ R' then
      R'
    else
      dfsParts maxCard cfg A T parts r R' (by omega)
termination_by parts r R _ => (R - r, 0, parts.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases hltR : R' - r < R - r
    · exact Prod.Lex.left _ _ hltR
    · have hEq : R' - r = R - r := by omega
      rw [hEq]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- **Literal Algorithm 3 (`main.tex:580-613`)** checking cardinalities `c ∈ {2, ..., n - 1}`
(line 596). -/
@[expose] def dfsLiteral (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (T : StaticRadixTrie n) (L : List (Finset (Fin n))) (r R : ℕ) : ℕ :=
  dfsCore (n - 1) cfg A T L r R

/-- **Extended Algorithm 3** checking cardinalities `c ∈ {2, ..., n}` so that `b = 0`
(`Q ∈ L_BFS`) is also handled. -/
@[expose] def dfs (cfg : DFSConfig n) (A : FLTS (Fin n) (Fin k))
    (T : StaticRadixTrie n) (L : List (Finset (Fin n))) (r R : ℕ) : ℕ :=
  dfsCore n cfg A T L r R

private theorem dfsCore_and_parts_sound (maxCard : ℕ) {cfg : DFSConfig n}
    (hSplit : cfg.HasValidSplit) (A : FLTS (Fin n) (Fin k))
    {T : StaticRadixTrie n} (hWF : T.WF) :
    ∀ (m : ℕ),
      (∀ (L : List (Finset (Fin n))) (r R : ℕ), R - r ≤ m →
        let R' := dfsCore maxCard cfg A T L r R
        R' ≤ R ∧
          (R' < R → r ≤ R' ∧
            ∃ (X : Finset (Fin n)) (Y : Finset (Fin n)) (z : List (Fin k)),
              X ∈ T.sets ∧ Y ∈ L ∧ z.length = R' - r + 1 ∧ X ⊆ preimage A Y z)) ∧
      (∀ (parts : List (List (Finset (Fin n)))) (r R : ℕ) (h : r + 1 < R), R - r ≤ m →
        let R' := dfsParts maxCard cfg A T parts r R h
        R' ≤ R ∧
          (R' < R → r + 1 ≤ R' ∧
            ∃ P ∈ parts, ∃ (X : Finset (Fin n)) (Y : Finset (Fin n)) (z : List (Fin k)),
              X ∈ T.sets ∧ Y ∈ P ∧ z.length = R' - r ∧ X ⊆ preimage A Y z)) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro L r R hm
      have hnotlt : ¬ r < R := by omega
      rw [dfsCore]
      simp only [hnotlt, ↓reduceDIte]
      exact ⟨le_rfl, fun h ↦ False.elim (lt_irrefl R h)⟩
    · intro parts r R h hm
      omega
  | succ m ih =>
    have hParts : ∀ (parts : List (List (Finset (Fin n)))) (r R : ℕ) (h : r + 1 < R),
        R - r ≤ m + 1 →
        let R' := dfsParts maxCard cfg A T parts r R h
        R' ≤ R ∧
          (R' < R → r + 1 ≤ R' ∧
            ∃ P ∈ parts, ∃ (X : Finset (Fin n)) (Y : Finset (Fin n)) (z : List (Fin k)),
              X ∈ T.sets ∧ Y ∈ P ∧ z.length = R' - r ∧ X ⊆ preimage A Y z) := by
      intro parts
      induction parts with
      | nil =>
        intro r R h _
        rw [dfsParts]
        exact ⟨le_rfl, fun hlt ↦ False.elim (lt_irrefl R hlt)⟩
      | cons part parts ihParts =>
        intro r R h hm
        rw [dfsParts]
        dsimp only
        have hCore := ih.1 part (r + 1) R (by omega)
        have hMinEq : min R (dfsCore maxCard cfg A T part (r + 1) R) =
            dfsCore maxCard cfg A T part (r + 1) R := min_eq_right hCore.1
        have hR₁leR : dfsCore maxCard cfg A T part (r + 1) R ≤ R := hCore.1
        have hGap : min R (dfsCore maxCard cfg A T part (r + 1) R) - r ≤ m + 1 :=
          Nat.le_trans (Nat.sub_le_sub_right (min_le_left _ _) r) hm
        split_ifs with hstop
        · rw [hMinEq]
          refine ⟨hR₁leR, fun hlt ↦ ?_⟩
          rcases hCore.2 hlt with ⟨hge, X, Y, z, hXT, hYpart, hzlen, hsub⟩
          refine ⟨hge, part, List.mem_cons_self .., X, Y, z, hXT, hYpart, ?_, hsub⟩
          omega
        · have hTail := ihParts r (min R (dfsCore maxCard cfg A T part (r + 1) R)) (by omega) hGap
          refine ⟨le_trans hTail.1 (min_le_left _ _), fun hlt ↦ ?_⟩
          by_cases hltTail :
              dfsParts maxCard cfg A T parts r
                (min R (dfsCore maxCard cfg A T part (r + 1) R)) (by omega) <
                min R (dfsCore maxCard cfg A T part (r + 1) R)
          · rcases hTail.2 hltTail with ⟨hge, P, hP, X, Y, z, hXT, hYP, hzlen, hsub⟩
            exact ⟨hge, P, List.mem_cons_of_mem _ hP, X, Y, z, hXT, hYP, hzlen, hsub⟩
          · have hEqTail :
                dfsParts maxCard cfg A T parts r
                  (min R (dfsCore maxCard cfg A T part (r + 1) R)) (by omega) =
                  min R (dfsCore maxCard cfg A T part (r + 1) R) :=
              le_antisymm hTail.1 (Nat.le_of_not_lt hltTail)
            rw [hEqTail, hMinEq] at hlt ⊢
            rcases hCore.2 hlt with ⟨hge, X, Y, z, hXT, hYpart, hzlen, hsub⟩
            refine ⟨hge, part, List.mem_cons_self .., X, Y, z, hXT, hYpart, ?_, hsub⟩
            omega
    refine ⟨?_, hParts⟩
    intro L r R hm
    rw [dfsCore]
    by_cases hlt : r < R
    · simp only [hlt, ↓reduceDIte]
      cases hHit : checkCardRange T (dfsPrepareStep cfg A L r) 2 maxCard with
      | true =>
        simp only [↓reduceIte]
        refine ⟨le_of_lt hlt, fun _ ↦ ⟨le_rfl, ?_⟩⟩
        rcases (checkCardRange_eq_true_iff hWF _ 2 maxCard).mp hHit with
          ⟨X, hXT, Y₁, hY₁, _, _, hsub⟩
        rcases mem_dfsPrepareStep_sound cfg A L r hY₁ with ⟨Y, hYL, a, rfl⟩
        exact ⟨X, Y, [a], hXT, hYL, by simp, by simpa using hsub⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlast : r + 1 ≥ R
        · simp only [hlast, ↓reduceDIte]
          exact ⟨le_rfl, fun h ↦ False.elim (lt_irrefl R h)⟩
        · simp only [hlast, ↓reduceDIte]
          have hp := hParts (cfg.splitList r (dfsPrepareStep cfg A L r)) r R (by omega) hm
          refine ⟨hp.1, fun hlt' ↦ ?_⟩
          rcases hp.2 hlt' with ⟨hge, P, hP, X, Y₁, z, hXT, hYP, hzlen, hsub⟩
          have hY₁ : Y₁ ∈ dfsPrepareStep cfg A L r := (hSplit r _ Y₁).mpr ⟨P, hP, hYP⟩
          rcases mem_dfsPrepareStep_sound cfg A L r hY₁ with ⟨Y, hYL, a, rfl⟩
          refine ⟨by omega, X, Y, z ++ [a], hXT, hYL, ?_, ?_⟩
          · simp [hzlen]
          · rw [preimage_append, preimage_singleton]
            exact hsub
    · simp only [hlt, ↓reduceDIte]
      exact ⟨le_rfl, fun h ↦ False.elim (lt_irrefl R h)⟩

/-- Upper-bound monotonicity of `dfsCore`: the returned bound never exceeds `R`. -/
theorem dfsCore_le_bound (maxCard : ℕ) {cfg : DFSConfig n} (hSplit : cfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) {T : StaticRadixTrie n} (hWF : T.WF)
    (L : List (Finset (Fin n))) (r R : ℕ) :
    dfsCore maxCard cfg A T L r R ≤ R :=
  ((dfsCore_and_parts_sound maxCard hSplit A hWF (R - r)).1 L r R le_rfl).1

/-- **Soundness of Algorithm 3 (`dfsCore`)**: whenever `dfsCore` returns `R' < R`, there exist
`X ∈ T.sets`, `Y ∈ L`, and a word `z` of length `R' - r + 1` with `X ⊆ δ⁻¹(Y, z)`. -/
theorem dfsCore_sound (maxCard : ℕ) {cfg : DFSConfig n} (hSplit : cfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) {T : StaticRadixTrie n} (hWF : T.WF)
    (L : List (Finset (Fin n))) (r R : ℕ) (hlt : dfsCore maxCard cfg A T L r R < R) :
    r ≤ dfsCore maxCard cfg A T L r R ∧
      ∃ (X : Finset (Fin n)) (Y : Finset (Fin n)) (z : List (Fin k)),
        X ∈ T.sets ∧ Y ∈ L ∧ z.length = dfsCore maxCard cfg A T L r R - r + 1 ∧
          X ⊆ preimage A Y z :=
  ((dfsCore_and_parts_sound maxCard hSplit A hWF (R - r)).1 L r R le_rfl).2 hlt

private theorem dfsParts_le_of_mem (maxCard : ℕ) {cfg : DFSConfig n}
    (hSplit : cfg.HasValidSplit) (A : FLTS (Fin n) (Fin k))
    {T : StaticRadixTrie n} (hWF : T.WF)
    (parts : List (List (Finset (Fin n)))) (r R : ℕ) (h : r + 1 < R)
    {P : List (Finset (Fin n))} (hP : P ∈ parts) (target : ℕ) (htarget : r + 1 ≤ target)
    (hrec : ∀ R₀ : ℕ, target < R₀ → dfsCore maxCard cfg A T P (r + 1) R₀ ≤ target) :
    dfsParts maxCard cfg A T parts r R h ≤ target := by
  induction parts generalizing R with
  | nil => simp at hP
  | cons part parts ih =>
    rw [dfsParts]
    have hCoreLe : dfsCore maxCard cfg A T part (r + 1) R ≤ R :=
      dfsCore_le_bound maxCard hSplit A hWF part (r + 1) R
    have hMinEq : min R (dfsCore maxCard cfg A T part (r + 1) R) =
        dfsCore maxCard cfg A T part (r + 1) R := min_eq_right hCoreLe
    split_ifs with hstop
    · omega
    · rcases List.mem_cons.mp hP with rfl | hPtail
      · have hTailLe :
            dfsParts maxCard cfg A T parts r
              (min R (dfsCore maxCard cfg A T P (r + 1) R)) (by omega) ≤
              min R (dfsCore maxCard cfg A T P (r + 1) R) :=
          ((dfsCore_and_parts_sound maxCard hSplit A hWF _).2 parts r _ (by omega) le_rfl).1
        by_cases hltT : target < R
        · exact le_trans hTailLe (by rw [hMinEq]; exact hrec R hltT)
        · exact le_trans hTailLe (le_trans (min_le_left _ _) (Nat.le_of_not_lt hltT))
      · exact ih (min R (dfsCore maxCard cfg A T part (r + 1) R)) (by omega) hPtail

/-- **Completeness of Algorithm 3 (`dfsCore`)**: if `X ∈ T.sets` (with `2 ≤ |X|`), `Y ∈ L`, and a
nonempty word `z` satisfy `X ⊆ δ⁻¹(Y, z)` and every preimage reachable from `L` within
`target = r + |z| - 1` steps has cardinality `≤ maxCard`, then `dfsCore` returns at most `target`.
-/
theorem dfsCore_complete (maxCard : ℕ) {cfg : DFSConfig n} (hSplit : cfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) {T : StaticRadixTrie n} (hWF : T.WF)
    (hMinTwo : ∀ X ∈ T.sets, 2 ≤ X.card) :
    ∀ (d : ℕ) (L : List (Finset (Fin n))) (r R : ℕ),
      (∀ (S : Finset (Fin n)) (u : List (Fin k)),
        S ∈ L → 1 ≤ u.length → u.length ≤ d + 1 → (preimage A S u).card ≤ maxCard) →
      (∃ (X Y : Finset (Fin n)) (z : List (Fin k)),
        X ∈ T.sets ∧ Y ∈ L ∧ z.length = d + 1 ∧ X ⊆ preimage A Y z) →
      dfsCore maxCard cfg A T L r R ≤ r + d := by
  intro d
  induction d with
  | zero =>
    intro L r R hCardCap hWitness
    rcases hWitness with ⟨X, Y, z, hXT, hYL, hzlen, hsub⟩
    cases z with
    | nil => simp at hzlen
    | cons a z' =>
      cases z' with
      | cons _ _ => simp at hzlen
      | nil =>
        by_cases hlt : r < R
        · rw [dfsCore]
          simp only [hlt, ↓reduceDIte]
          rcases exists_superset_in_dfsPrepareStep cfg A L r hYL a with ⟨Y₁, hY₁, hpreSub⟩
          have hXY₁ : X ⊆ Y₁ := by
            have h1 : X ⊆ preimageStep A Y a := by simpa using hsub
            exact h1.trans hpreSub
          have h2le : 2 ≤ Y₁.card := le_trans (hMinTwo X hXT) (Finset.card_le_card hXY₁)
          rcases mem_dfsPrepareStep_sound cfg A L r hY₁ with ⟨S, hSL, a', hEq⟩
          have hleMax : Y₁.card ≤ maxCard := by
            rw [← hEq, ← preimage_singleton]
            exact hCardCap S [a'] hSL (by simp) (by simp)
          have hHit : checkCardRange T (dfsPrepareStep cfg A L r) 2 maxCard = true :=
            (checkCardRange_eq_true_iff hWF _ 2 maxCard).mpr
              ⟨X, hXT, Y₁, hY₁, h2le, hleMax, hXY₁⟩
          simp [hHit]
        · rw [dfsCore]
          simp only [hlt, ↓reduceDIte]
          omega
  | succ d ih =>
    intro L r R hCardCap hWitness
    rcases hWitness with ⟨X, Y, z, hXT, hYL, hzlen, hsub⟩
    by_cases hltT : r + (d + 1) < R
    · have hlt : r < R := by omega
      have hnotLast : ¬ (r + 1 ≥ R) := by omega
      rw [dfsCore]
      simp only [hlt, ↓reduceDIte]
      cases hHit : checkCardRange T (dfsPrepareStep cfg A L r) 2 maxCard with
      | true =>
        simp only [↓reduceIte]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hnotLast, ↓reduceDIte]
        have hzne : z ≠ [] := by intro h; simp [h] at hzlen
        let z₀ := z.dropLast
        let a := z.getLast hzne
        have hzEq : z = z₀ ++ [a] := (List.dropLast_append_getLast hzne).symm
        have hz₀len : z₀.length = d + 1 := by
          have h := congrArg List.length hzEq
          simp only [List.length_append, List.length_singleton] at h
          omega
        rcases exists_superset_in_dfsPrepareStep cfg A L r hYL a with ⟨Y₁, hY₁, hpreSub⟩
        rcases (hSplit r (dfsPrepareStep cfg A L r) Y₁).mp hY₁ with ⟨P, hP, hY₁P⟩
        have hsub₁ : X ⊆ preimage A Y₁ z₀ := by
          rw [hzEq, preimage_append, preimage_singleton] at hsub
          exact hsub.trans (preimage_mono A hpreSub z₀)
        have hCardCapP : ∀ (S₁ : Finset (Fin n)) (u : List (Fin k)),
            S₁ ∈ P → 1 ≤ u.length → u.length ≤ d + 1 → (preimage A S₁ u).card ≤ maxCard := by
          intro S₁ u hS₁P _ hule
          have hS₁Next : S₁ ∈ dfsPrepareStep cfg A L r := (hSplit r _ S₁).mpr ⟨P, hP, hS₁P⟩
          rcases mem_dfsPrepareStep_sound cfg A L r hS₁Next with ⟨S, hSL, a', rfl⟩
          rw [← preimage_singleton, ← preimage_append]
          exact hCardCap S (u ++ [a']) hSL (by simp) (by simp; omega)
        have hres := dfsParts_le_of_mem maxCard hSplit A hWF
          (cfg.splitList r (dfsPrepareStep cfg A L r)) r R (by omega) hP (r + (d + 1)) (by omega)
          (fun R₀ _ ↦ by
            have h := ih P (r + 1) R₀ hCardCapP ⟨X, Y₁, z₀, hXT, hY₁P, hz₀len, hsub₁⟩
            omega)
        exact hres
    · exact le_trans (dfsCore_le_bound maxCard hSplit A hWF L r R) (Nat.le_of_not_lt hltT)

/-- **Exact correctness of literal Algorithm 3 (`dfsLiteral`, `main.tex:580-613`)** when at least
one BFS step has been performed (`1 ≤ b`), no synchronizing word of length `< r` exists, and `T`
and `L` satisfy the bidirectional-search frontier invariants at `b + i = r - 1`. -/
theorem dfsLiteral_eq_resetThreshold {cfg : DFSConfig n} (hSplit : cfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) (hSync : A.HasSyncTrace) (hn : 2 ≤ n)
    {T : StaticRadixTrie n} (hWF : T.WF) {L : List (Finset (Fin n))}
    {b i r R : ℕ} (hb : 1 ≤ b) (hr : r = b + i + 1)
    (hNoShort : r ≤ resetThreshold A hSync) (hUpper : resetThreshold A hSync ≤ R)
    (hBFSSound : ∀ X ∈ T.sets, ∃ x : List (Fin k), x.length = b ∧ image A Finset.univ x = X)
    (hBFSComp : ∀ x : List (Fin k), x.length = b →
      (∃ X ∈ T.sets, X ⊆ image A Finset.univ x) ∨
        ∃ x' : List (Fin k), x'.length < b ∧ image A Finset.univ x' ⊆ image A Finset.univ x)
    (hIBFSSound : ∀ Y ∈ L, ∃ (q : Fin n) (y : List (Fin k)),
      y.length = i ∧ preimage A {q} y = Y)
    (hIBFSComp : ∀ (q : Fin n) (y : List (Fin k)), y.length = i →
      (∃ Y ∈ L, preimage A {q} y ⊆ Y) ∨
        ∃ (q' : Fin n) (y' : List (Fin k)),
          y'.length < i ∧ preimage A {q} y ⊆ preimage A {q'} y') :
    dfsLiteral cfg A T L r R = resetThreshold A hSync := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge : resetThreshold A hSync ≤ dfsLiteral cfg A T L r R := by
    by_cases hlt : dfsLiteral cfg A T L r R < R
    · rcases dfsCore_sound (n - 1) hSplit A hWF L r R hlt with
        ⟨hrle, X, Y, z, hXT, hYL, hzlen, hsub⟩
      rcases hBFSSound X hXT with ⟨x, hxlen, rfl⟩
      rcases hIBFSSound Y hYL with ⟨q, y, hylen, rfl⟩
      rw [← preimage_append] at hsub
      have hsyncW : A.IsSyncTrace (x ++ (z ++ y)) :=
        isSyncTrace_append_of_image_subset_preimage A hsub
      have hle := resetThreshold_le_length A hSync hsyncW
      simp only [List.length_append, hxlen, hzlen, hylen] at hle
      change resetThreshold A hSync ≤ dfsCore (n - 1) cfg A T L r R
      omega
    · have hEq : dfsLiteral cfg A T L r R = R :=
        le_antisymm (dfsCore_le_bound (n - 1) hSplit A hWF L r R) (Nat.le_of_not_lt hlt)
      rw [hEq]
      exact hUpper
  have hle : dfsLiteral cfg A T L r R ≤ resetThreshold A hSync := by
    obtain ⟨w, hwlen, hwsync⟩ := exists_syncTrace_length_eq_resetThreshold A hSync
    let d := resetThreshold A hSync - r
    have hTarget : r + d = resetThreshold A hSync := by omega
    have hMinTwo : ∀ X ∈ T.sets, 2 ≤ X.card := by
      intro X hXT
      rcases hBFSSound X hXT with ⟨x, hxlen, rfl⟩
      have hpos : 0 < (image A Finset.univ x).card :=
        Finset.card_pos.mpr (image_nonempty A Finset.univ_nonempty x)
      have hne1 : (image A Finset.univ x).card ≠ 1 := by
        intro h1
        have hsx := (isSyncTrace_iff_card_image_eq_one A x).mpr h1
        have hle' := resetThreshold_le_length A hSync hsx
        omega
      omega
    have hCardCap : ∀ (S : Finset (Fin n)) (u : List (Fin k)),
        S ∈ L → 1 ≤ u.length → u.length ≤ d + 1 → (preimage A S u).card ≤ n - 1 := by
      intro S u hSL _ hule
      rcases hIBFSSound S hSL with ⟨q, y, hylen, rfl⟩
      rw [← preimage_append]
      have hneUniv : preimage A {q} (u ++ y) ≠ Finset.univ := by
        intro hUniv
        have hs : A.IsSyncTrace (u ++ y) :=
          (isSyncTrace_iff_exists_preimage_eq_univ A (u ++ y)).mpr ⟨q, hUniv⟩
        have hle' := resetThreshold_le_length A hSync hs
        simp only [List.length_append, hylen] at hle'
        omega
      have hltCard : (preimage A {q} (u ++ y)).card < Fintype.card (Fin n) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hneUniv)
      simp only [Fintype.card_fin] at hltCard
      omega
    obtain ⟨q, hq⟩ := (isSyncTrace_iff_exists_subset_singleton A w).mp hwsync
    let x := w.take b
    let rest := w.drop b
    let z := rest.take (d + 1)
    let y := rest.drop (d + 1)
    have hxlen : x.length = b := by simp [x, hwlen]; omega
    have hrestLen : rest.length = (d + 1) + i := by simp [rest, hwlen]; omega
    have hzlen : z.length = d + 1 := by simp [z, hrestLen]
    have hylen : y.length = i := by simp [y, hrestLen]
    have hwSplit : x ++ (z ++ y) = w := by
      simp only [x, z, y, rest, List.take_append_drop]
    have hsubW : image A Finset.univ x ⊆ preimage A (preimage A {q} y) z := by
      rw [← preimage_append, ← image_subset_iff_subset_preimage, ← image_append, hwSplit]
      exact hq
    have hXex : ∃ X ∈ T.sets, X ⊆ image A Finset.univ x := by
      rcases hBFSComp x hxlen with h | ⟨x', hx'lt, hx'sub⟩
      · exact h
      · have hsub' : image A Finset.univ x' ⊆ preimage A {q} (z ++ y) := by
          rw [preimage_append]
          exact hx'sub.trans hsubW
        have hs := isSyncTrace_append_of_image_subset_preimage A hsub'
        have hle' := resetThreshold_le_length A hSync hs
        simp only [List.length_append, hzlen, hylen] at hle'
        omega
    have hYex : ∃ Y ∈ L, preimage A {q} y ⊆ Y := by
      rcases hIBFSComp q y hylen with h | ⟨q', y', hy'lt, hy'sub⟩
      · exact h
      · have hsub' : image A Finset.univ x ⊆ preimage A {q'} (z ++ y') := by
          rw [preimage_append]
          exact hsubW.trans (preimage_mono A hy'sub z)
        have hs := isSyncTrace_append_of_image_subset_preimage A hsub'
        have hle' := resetThreshold_le_length A hSync hs
        simp only [List.length_append, hxlen, hzlen] at hle'
        omega
    rcases hXex with ⟨X, hXT, hXsub⟩
    rcases hYex with ⟨Y, hYL, hYsub⟩
    have hXY : X ⊆ preimage A Y z := hXsub.trans (hsubW.trans (preimage_mono A hYsub z))
    have hcomp := dfsCore_complete (n - 1) hSplit A hWF hMinTwo d L r R hCardCap
      ⟨X, Y, z, hXT, hYL, hzlen, hXY⟩
    simpa [dfsLiteral, hTarget] using hcomp
  exact le_antisymm hle hge

/-- **Exact correctness of extended Algorithm 3 (`dfs`)** for all `b ≥ 0` (including `b = 0`). -/
theorem dfs_eq_resetThreshold {cfg : DFSConfig n} (hSplit : cfg.HasValidSplit)
    (A : FLTS (Fin n) (Fin k)) (hSync : A.HasSyncTrace) (hn : 2 ≤ n)
    {T : StaticRadixTrie n} (hWF : T.WF) {L : List (Finset (Fin n))}
    {b i r R : ℕ} (hr : r = b + i + 1)
    (hNoShort : r ≤ resetThreshold A hSync) (hUpper : resetThreshold A hSync ≤ R)
    (hBFSSound : ∀ X ∈ T.sets, ∃ x : List (Fin k), x.length = b ∧ image A Finset.univ x = X)
    (hBFSComp : ∀ x : List (Fin k), x.length = b →
      (∃ X ∈ T.sets, X ⊆ image A Finset.univ x) ∨
        ∃ x' : List (Fin k), x'.length < b ∧ image A Finset.univ x' ⊆ image A Finset.univ x)
    (hIBFSSound : ∀ Y ∈ L, ∃ (q : Fin n) (y : List (Fin k)),
      y.length = i ∧ preimage A {q} y = Y)
    (hIBFSComp : ∀ (q : Fin n) (y : List (Fin k)), y.length = i →
      (∃ Y ∈ L, preimage A {q} y ⊆ Y) ∨
        ∃ (q' : Fin n) (y' : List (Fin k)),
          y'.length < i ∧ preimage A {q} y ⊆ preimage A {q'} y') :
    dfs cfg A T L r R = resetThreshold A hSync := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge : resetThreshold A hSync ≤ dfs cfg A T L r R := by
    by_cases hlt : dfs cfg A T L r R < R
    · rcases dfsCore_sound n hSplit A hWF L r R hlt with ⟨hrle, X, Y, z, hXT, hYL, hzlen, hsub⟩
      rcases hBFSSound X hXT with ⟨x, hxlen, rfl⟩
      rcases hIBFSSound Y hYL with ⟨q, y, hylen, rfl⟩
      rw [← preimage_append] at hsub
      have hsyncW : A.IsSyncTrace (x ++ (z ++ y)) :=
        isSyncTrace_append_of_image_subset_preimage A hsub
      have hle := resetThreshold_le_length A hSync hsyncW
      simp only [List.length_append, hxlen, hzlen, hylen] at hle
      change resetThreshold A hSync ≤ dfsCore n cfg A T L r R
      omega
    · have hEq : dfs cfg A T L r R = R :=
        le_antisymm (dfsCore_le_bound n hSplit A hWF L r R) (Nat.le_of_not_lt hlt)
      rw [hEq]
      exact hUpper
  have hle : dfs cfg A T L r R ≤ resetThreshold A hSync := by
    obtain ⟨w, hwlen, hwsync⟩ := exists_syncTrace_length_eq_resetThreshold A hSync
    let d := resetThreshold A hSync - r
    have hTarget : r + d = resetThreshold A hSync := by omega
    have hMinTwo : ∀ X ∈ T.sets, 2 ≤ X.card := by
      intro X hXT
      rcases hBFSSound X hXT with ⟨x, hxlen, rfl⟩
      have hpos : 0 < (image A Finset.univ x).card :=
        Finset.card_pos.mpr (image_nonempty A Finset.univ_nonempty x)
      have hne1 : (image A Finset.univ x).card ≠ 1 := by
        intro h1
        have hsx := (isSyncTrace_iff_card_image_eq_one A x).mpr h1
        have hle' := resetThreshold_le_length A hSync hsx
        omega
      omega
    have hCardCap : ∀ (S : Finset (Fin n)) (u : List (Fin k)),
        S ∈ L → 1 ≤ u.length → u.length ≤ d + 1 → (preimage A S u).card ≤ n := by
      intro S u _ _ _
      simpa using Finset.card_le_univ (preimage A S u)
    obtain ⟨q, hq⟩ := (isSyncTrace_iff_exists_subset_singleton A w).mp hwsync
    let x := w.take b
    let rest := w.drop b
    let z := rest.take (d + 1)
    let y := rest.drop (d + 1)
    have hxlen : x.length = b := by simp [x, hwlen]; omega
    have hrestLen : rest.length = (d + 1) + i := by simp [rest, hwlen]; omega
    have hzlen : z.length = d + 1 := by simp [z, hrestLen]
    have hylen : y.length = i := by simp [y, hrestLen]
    have hwSplit : x ++ (z ++ y) = w := by
      simp only [x, z, y, rest, List.take_append_drop]
    have hsubW : image A Finset.univ x ⊆ preimage A (preimage A {q} y) z := by
      rw [← preimage_append, ← image_subset_iff_subset_preimage, ← image_append, hwSplit]
      exact hq
    have hXex : ∃ X ∈ T.sets, X ⊆ image A Finset.univ x := by
      rcases hBFSComp x hxlen with h | ⟨x', hx'lt, hx'sub⟩
      · exact h
      · have hsub' : image A Finset.univ x' ⊆ preimage A {q} (z ++ y) := by
          rw [preimage_append]
          exact hx'sub.trans hsubW
        have hs := isSyncTrace_append_of_image_subset_preimage A hsub'
        have hle' := resetThreshold_le_length A hSync hs
        simp only [List.length_append, hzlen, hylen] at hle'
        omega
    have hYex : ∃ Y ∈ L, preimage A {q} y ⊆ Y := by
      rcases hIBFSComp q y hylen with h | ⟨q', y', hy'lt, hy'sub⟩
      · exact h
      · have hsub' : image A Finset.univ x ⊆ preimage A {q'} (z ++ y') := by
          rw [preimage_append]
          exact hsubW.trans (preimage_mono A hy'sub z)
        have hs := isSyncTrace_append_of_image_subset_preimage A hsub'
        have hle' := resetThreshold_le_length A hSync hs
        simp only [List.length_append, hxlen, hzlen] at hle'
        omega
    rcases hXex with ⟨X, hXT, hXsub⟩
    rcases hYex with ⟨Y, hYL, hYsub⟩
    have hXY : X ⊆ preimage A Y z := hXsub.trans (hsubW.trans (preimage_mono A hYsub z))
    have hcomp := dfsCore_complete n hSplit A hWF hMinTwo d L r R hCardCap
      ⟨X, Y, z, hXT, hYL, hzlen, hXY⟩
    simpa [dfs, hTarget] using hcomp
  exact le_antisymm hle hge

/-- **Boundary counterexample for literal Algorithm 3 (`main.tex:596`)**: when `b = 0`
(`L_BFS = {Q}`), every subset `Y` containing `Q` has cardinality `n`, which is excluded by the
literal loop `c ∈ {2, ..., n - 1}` of `alg:dfs` line 596. On a concrete 3-state synchronizing
automaton with reset threshold `1` and upper bound `R = 2`, `dfsLiteral` returns `2 ≠ 1`,
whereas `dfs` (checking `c ∈ {2, ..., n}`) returns `1`. -/
theorem dfsLiteral_fails_when_zero_bfs_steps :
    let A : FLTS (Fin 3) (Fin 1) := ⟨fun _ _ ↦ 0⟩
    let T := buildStaticTrie (n := 3) 10 [Finset.univ]
    let L := (List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))
    ∃ hSync : A.HasSyncTrace,
      resetThreshold A hSync = 1 ∧
      dfsLiteral (defaultDFSConfig 100) A T L 1 2 = 2 ∧
      dfs (defaultDFSConfig 100) A T L 1 2 = 1 := by
  let A : FLTS (Fin 3) (Fin 1) := ⟨fun _ _ ↦ 0⟩
  have hSync : A.HasSyncTrace := ⟨[0], fun _ _ ↦ rfl⟩
  have hRT : resetThreshold A hSync = 1 := by
    rw [resetThreshold_eq_iff]
    refine ⟨⟨[0], rfl, fun _ _ ↦ rfl⟩, ?_⟩
    intro w hw
    cases w with
    | nil =>
      have h01 : (0 : Fin 3) = (1 : Fin 3) := hw 0 1
      cases h01
    | cons _ _ => simp
  refine ⟨hSync, hRT, ?_, ?_⟩
  · rw [dfsLiteral, dfsCore]
    have hcheck : checkCardRange (buildStaticTrie (n := 3) 10 [Finset.univ])
        (dfsPrepareStep (defaultDFSConfig 100) A
          ((List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))) 1) 2 2 = false := by
      have hWF := buildStaticTrie_wf (n := 3) 10 [Finset.univ]
      rw [Bool.eq_false_iff]
      intro hTrue
      rcases (checkCardRange_eq_true_iff hWF _ 2 2).mp hTrue with
        ⟨X, hXT, Y, _, _, hYle, hsub⟩
      have hXeq : X = Finset.univ := by simpa using hXT
      have hcardX : X.card = 3 := by simp [hXeq]
      have hleCard := Finset.card_le_card hsub
      omega
    simp only [Nat.reduceSub, Nat.reduceLT, ↓reduceDIte]
    rw [show checkCardRange (buildStaticTrie (n := 3) 10 [Finset.univ])
        (dfsPrepareStep (defaultDFSConfig 100) A
          ((List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))) 1) 2 2 = false from hcheck]
    simp
  · rw [dfs, dfsCore]
    have hcheck : checkCardRange (buildStaticTrie (n := 3) 10 [Finset.univ])
        (dfsPrepareStep (defaultDFSConfig 100) A
          ((List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))) 1) 2 3 = true := by
      have hWF := buildStaticTrie_wf (n := 3) 10 [Finset.univ]
      rw [checkCardRange_eq_true_iff hWF]
      have h0mem : ({0} : Finset (Fin 3)) ∈ (List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3)) :=
        List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
      rcases exists_superset_in_dfsPrepareStep (defaultDFSConfig 100) A
          ((List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))) 1 h0mem 0 with ⟨Y, hY, hsub⟩
      have hpre : preimageStep A ({0} : Finset (Fin 3)) 0 = Finset.univ := by
        ext q
        simp [A]
      have hYeq : Y = Finset.univ := Finset.univ_subset_iff.mp (hpre ▸ hsub)
      refine ⟨Finset.univ, by simp, Y, hY, ?_, ?_, ?_⟩ <;> simp [hYeq]
    simp only [Nat.reduceLT, ↓reduceDIte]
    rw [show checkCardRange (buildStaticTrie (n := 3) 10 [Finset.univ])
        (dfsPrepareStep (defaultDFSConfig 100) A
          ((List.finRange 3).map fun q ↦ ({q} : Finset (Fin 3))) 1) 2 3 = true from hcheck]
    simp

end DFSAlgorithm

end Papers.arxiv_2207_05495
