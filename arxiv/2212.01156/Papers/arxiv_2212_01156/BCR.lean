module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Veronica Guerrini,
   Zsuzsanna Lipták, Giovanna Rosone, "Computing the optimal BWT of very large string
   collections", arXiv:2212.01156, https://arxiv.org/abs/2212.01156. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01156.Defs
public import Papers.arxiv_2212_01156.Permutations

import Mathlib.Data.List.Sort


/-!
# Operational Right-to-Left BCR Incremental Construction (Section 3.3)

This module defines the operational right-to-left BCR incremental construction (`BCRInsertItem`,
`BCRState`, `bcrInit`, `bcrBuildItems`, `bcrStep`, `bcrRun`, `bcrBWT`, `bcrSAP`, `bcrReducedSAP`),
proves its slice, base-step, and stabilization properties, establishes the invariant structure
`BCRInv` at `j = 0` (`bcrInit_inv`), and proves the combinatorial SAP/filter helper lemmas used in
`Papers.arxiv_2212_01156.SAPConstruction`.
-/

public section

namespace Papers.arxiv_2212_01156

section BCRIncremental

variable {α : Type*}

/-- The maximum string length `ℓ = max_i |S_i|` in the collection `M` (`Section 3.3`,
`main.tex:455`). -/
@[expose] def maxStringLen {k : ℕ} (M : Fin k → List α) : ℕ :=
  Finset.univ.sup (fun i : Fin k ↦ (M i).length)

/-- Every dollar-stripped suffix of `M` has length at most `maxStringLen M`. -/
theorem length_rawSuffix_le_maxStringLen {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    (rawSuffix M p).length ≤ maxStringLen M := by
  rw [rawSuffix_length]
  unfold maxStringLen
  have h1 : (M p.1).length - p.2.1 ≤ (M p.1).length := Nat.sub_le _ _
  have h2 : (M p.1).length ≤ Finset.univ.sup (fun i : Fin k ↦ (M i).length) :=
    Finset.le_sup (f := fun i : Fin k ↦ (M i).length) (Finset.mem_univ p.1)
  exact le_trans h1 h2

section OperationalBCR

/-- An insertion record produced at step `j` of the right-to-left BCR algorithm (`Section 3.3`,
`main.tex:456-460`). -/
structure BCRInsertItem (α : Type*) (k : ℕ) where
  /-- Source string index `i`. -/
  strIdx : Fin k
  /-- Target 0-indexed rank in `BWT_{j+1}` computed by LF-mapping on `BWT_j`. -/
  targetRank : ℕ
  /-- Character circularly preceding the length-`(j + 1)` suffix of `M i`. -/
  char : WithBot α
  /-- Shared-suffix group key `(c, sapIntervalId)` identifying the length-`(j + 1)` suffix. -/
  groupKey : α × ℕ
  /-- Whether string `i` still has further characters to scan at iteration `j + 1`. -/
  keepActive : Bool

/-- State maintained by the operational right-to-left BCR incremental construction (`Section 3.3`,
`main.tex:455-461`). -/
structure BCRState (α : Type*) (k : ℕ) where
  /-- Current partial multidollar BWT `BWT_j`. -/
  bwt : List (WithBot α)
  /-- Current partial SAP-array `SAP_j`. -/
  sap : List Bool
  /-- Current partial reduced SAP-array `SAP_{red,j}`. -/
  redSap : List Bool
  /-- Active strings `(i, rank_i)` giving the current rank of `M i`'s length-`j` suffix. -/
  active : List (Fin k × ℕ)

/-- Count occurrences of `↑d` with `d < c` in a partial BWT `bwt` (excluding `⊥`). -/
@[expose] def bcrCountLt {α : Type*} [LinearOrder α] (c : α) (bwt : List (WithBot α)) : ℕ :=
  bwt.countP fun x ↦ WithBot.recBotCoe false (fun d ↦ decide (d < c)) x

/-- Count occurrences of `↑c` in `bwt` strictly before index `r`. -/
@[expose] def bcrRankBefore {α : Type*} [DecidableEq α] (c : α) (bwt : List (WithBot α))
    (r : ℕ) : ℕ :=
  (bwt.take r).count (↑c : WithBot α)

/-- 1-based SAP-interval identifier of index `r` in bitvector `sap`. -/
@[expose] def bcrSapIntervalId (sap : List Bool) (r : ℕ) : ℕ :=
  (sap.take (r + 1)).count false

private theorem length_dropWhile_le {β : Type*} (p : β → Bool) :
    ∀ l : List β, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: tl => by
    rw [List.dropWhile_cons]
    cases p a with
    | true => simp [Nat.le_succ_of_le (length_dropWhile_le p tl)]
    | false => simp

/-- Compute `(sapBits, redSapBits)` for a `groupKey`-grouped slice of newly inserted items: each
contiguous run of identical `groupKey` of length `m` gets `false :: replicate (m - 1) true` in
`SAP`, and `replicate m false` in `SAP_red` iff all its symbols are identical (`Section 3.3`,
`main.tex:459-460`). -/
@[expose] def bcrSliceBitsAux {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] :
    List (κ × γ) → List Bool × List Bool
  | [] => ([], [])
  | (k0, c0) :: rest =>
    let grp := rest.takeWhile (fun x ↦ decide (x.1 = k0))
    let tl := rest.dropWhile (fun x ↦ decide (x.1 = k0))
    let (sapRest, redRest) := bcrSliceBitsAux tl
    let n := grp.length
    let isMono := grp.all (fun x ↦ decide (x.2 = c0))
    let sapGrp := false :: List.replicate n true
    let redGrp := if isMono then List.replicate (n + 1) false else sapGrp
    (sapGrp ++ sapRest, redGrp ++ redRest)
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (length_dropWhile_le _ _)

/-- Interleave sorted new entries `(targetRank, val)` into `old` at 0-based output indices
`targetRank` (`Section 3.3`, `main.tex:457`). -/
@[expose] def bcrMergeAt {γ : Type*} (pos : ℕ) : List γ → List (ℕ × γ) → List γ
  | old, [] => old
  | [], ins => ins.map Prod.snd
  | o :: os, (idx, v) :: ins =>
    if pos = idx then v :: bcrMergeAt (pos + 1) (o :: os) ins
    else o :: bcrMergeAt (pos + 1) os ((idx, v) :: ins)

/-- Initial state (`j = 0`) of BCR: `BWT_0` concatenates the symbols preceding all `$_i` in input
order, `SAP_0 = 01^{k-1}`, and `SAP_{red,0}` zeroes `SAP_0` if `BWT_0` is monochromatic
(`Section 3.3`, `main.tex:457, 460`). -/
@[expose] def bcrInit {k : ℕ} {α : Type*} [DecidableEq α] (M : Fin k → List α) : BCRState α k :=
  let bwt0 := (List.finRange k).map fun i ↦
    if h : (M i).length = 0 then (⊥ : WithBot α)
    else ↑((M i)[(M i).length - 1]'(by omega))
  let sap0 := if k = 0 then [] else false :: List.replicate (k - 1) true
  let isMono := match bwt0 with
    | [] => true
    | c0 :: cs => cs.all (fun x ↦ decide (x = c0))
  let redSap0 := if isMono then List.replicate k false else sap0
  let active0 := (List.finRange k).filterMap fun i ↦
    if 0 < (M i).length then some (i, i.1) else none
  ⟨bwt0, sap0, redSap0, active0⟩

/-- Construct the insertion items for iteration `j + 1` of BCR from the current state `st` and
the `(j + 1)`-th slice of `M` from the right. -/
@[expose] def bcrBuildItems {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) : List (BCRInsertItem α k) :=
  st.active.filterMap fun (i, r) ↦
    if h : j < (M i).length then
      match st.bwt[r]? with
      | some x =>
        WithBot.recBotCoe none (fun c ↦
          let newRank := k + bcrCountLt c st.bwt + bcrRankBefore c st.bwt r
          let newChar : WithBot α :=
            if h2 : j + 1 < (M i).length then ↑((M i)[(M i).length - (j + 2)]'(by omega))
            else ⊥
          let grpKey := (c, bcrSapIntervalId st.sap r)
          some ⟨i, newRank, newChar, grpKey, decide (j + 1 < (M i).length)⟩) x
      | none => none
    else none

/-- One right-to-left incremental insertion iteration of BCR (`Section 3.3`, `main.tex:456-460`):
compute LF target ranks in `BWT_j`, group consecutive shared suffixes to emit their `SAP` and
`SAP_red` bits, interleave the slice into `(BWT_j, SAP_j, SAP_{red,j})`, and carry active
string ranks forward. -/
@[expose] def bcrStep {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) : BCRState α k :=
  let sorted :=
    (bcrBuildItems M j st).mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
  let ranks := sorted.map (·.targetRank)
  let chars := sorted.map (·.char)
  let bits := bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char))
  { bwt := bcrMergeAt 0 st.bwt (ranks.zip chars)
    sap := bcrMergeAt 0 st.sap (ranks.zip bits.1)
    redSap := bcrMergeAt 0 st.redSap (ranks.zip bits.2)
    active := sorted.filterMap fun it ↦
      if it.keepActive then some (it.strIdx, it.targetRank) else none }

/-- Run `j` incremental insertion iterations of BCR starting from `bcrInit M` (`Section 3.3`,
`main.tex:455-460`). -/
@[expose] def bcrRun {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α) :
    ℕ → BCRState α k
  | 0 => bcrInit M
  | j + 1 => bcrStep M j (bcrRun M j)

/-- Definition lemma for `bcrCountLt`. -/
theorem bcrCountLt_eq {α : Type*} [LinearOrder α] (c : α) (bwt : List (WithBot α)) :
    bcrCountLt c bwt = bwt.countP fun x ↦ WithBot.recBotCoe false (fun d ↦ decide (d < c)) x :=
  rfl

/-- Definition lemma for `bcrRankBefore`. -/
theorem bcrRankBefore_eq {α : Type*} [DecidableEq α] (c : α) (bwt : List (WithBot α)) (r : ℕ) :
    bcrRankBefore c bwt r = (bwt.take r).count (↑c : WithBot α) :=
  rfl

/-- Definition lemma for `bcrBuildItems`. -/
theorem bcrBuildItems_eq {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) :
    bcrBuildItems M j st = st.active.filterMap fun (i, r) ↦
      if _ : j < (M i).length then
        match st.bwt[r]? with
        | some x =>
          WithBot.recBotCoe none (fun c ↦
            let newRank := k + bcrCountLt c st.bwt + bcrRankBefore c st.bwt r
            let newChar : WithBot α :=
              if h2 : j + 1 < (M i).length then ↑((M i)[(M i).length - (j + 2)]'(by omega))
              else ⊥
            let grpKey := (c, bcrSapIntervalId st.sap r)
            some ⟨i, newRank, newChar, grpKey, decide (j + 1 < (M i).length)⟩) x
        | none => none
      else none :=
  rfl

/-- BWT component produced by `bcrStep M j st`. -/
theorem bcrStep_bwt_eq {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) :
    let sorted :=
      (bcrBuildItems M j st).mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
    (bcrStep M j st).bwt =
      bcrMergeAt 0 st.bwt ((sorted.map (·.targetRank)).zip (sorted.map (·.char))) :=
  rfl

/-- SAP component produced by `bcrStep M j st`. -/
theorem bcrStep_sap_eq {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) :
    let sorted :=
      (bcrBuildItems M j st).mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
    let bits := bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char))
    (bcrStep M j st).sap = bcrMergeAt 0 st.sap ((sorted.map (·.targetRank)).zip bits.1) :=
  rfl

/-- Reduced SAP component produced by `bcrStep M j st`. -/
theorem bcrStep_redSap_eq {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) :
    let sorted :=
      (bcrBuildItems M j st).mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
    let bits := bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char))
    (bcrStep M j st).redSap = bcrMergeAt 0 st.redSap ((sorted.map (·.targetRank)).zip bits.2) :=
  rfl

/-- Active list produced by `bcrStep M j st`. -/
theorem bcrStep_active_eq {k : ℕ} {α : Type*} [LinearOrder α] (M : Fin k → List α)
    (j : ℕ) (st : BCRState α k) :
    let sorted :=
      (bcrBuildItems M j st).mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
    (bcrStep M j st).active =
      sorted.filterMap fun it ↦ if it.keepActive then some (it.strIdx, it.targetRank) else none :=
  rfl

end OperationalBCR

variable [LinearOrder α]

/-- Specification of the sorted list of all suffix positions of `M` whose dollar-stripped suffix
has length `≤ j` (`Section 3.3`, `main.tex:455-457`). -/
@[expose] def bcrSortedSuffixes {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (SuffixPos M) :=
  (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length ≤ j))

/-- Definition lemma for `bcrSortedSuffixes`. -/
theorem bcrSortedSuffixes_eq {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSortedSuffixes M j =
      (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length ≤ j)) :=
  rfl

/-- Specification of the slice of suffix positions inserted at iteration `j` of BCR: all suffixes
of exact dollar-stripped length `j` (`Section 3.3`, `main.tex:456-457`). -/
@[expose] def bcrSlice {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (SuffixPos M) :=
  (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length = j))

/-- Definition lemma for `bcrSlice`. -/
theorem bcrSlice_eq {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSlice M j = (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length = j)) :=
  rfl

/-- The partial BWT `BWT_j` computed by `j` iterations of the operational BCR algorithm
(`Section 3.3`, `main.tex:457`). -/
@[expose] def bcrBWT {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (WithBot α) :=
  (bcrRun M j).bwt

/-- The partial SAP-array `SAP_j` computed by `j` iterations of the operational BCR algorithm
(`Section 3.3`, `main.tex:459-460`). -/
@[expose] def bcrSAP {k : ℕ} (M : Fin k → List α) (j : ℕ) : List Bool :=
  (bcrRun M j).sap

/-- The partial SAP-intervals after `j` iterations of BCR. -/
@[expose] def bcrSapIntervals {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (List (WithBot α)) :=
  splitBySap (bcrBWT M j) (bcrSAP M j)

/-- Definition lemma for `bcrSapIntervals`. -/
theorem bcrSapIntervals_eq {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSapIntervals M j = splitBySap (bcrBWT M j) (bcrSAP M j) :=
  rfl

/-- The partial reduced SAP-array `SAP_{red,j}` computed by `j` iterations of the operational
BCR algorithm (`Section 3.3`, `main.tex:460`). -/
@[expose] def bcrReducedSAP {k : ℕ} (M : Fin k → List α) (j : ℕ) : List Bool :=
  (bcrRun M j).redSap

/-- The sorted list of distinct dollar-stripped suffixes present at iteration `j` of BCR. -/
@[expose] def bcrDistinctSuffixes {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (List α) :=
  ((bcrSortedSuffixes M j).map (rawSuffix M)).destutter (· ≠ ·)

/-- Definition lemma for `bcrDistinctSuffixes`. -/
theorem bcrDistinctSuffixes_eq {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrDistinctSuffixes M j = ((bcrSortedSuffixes M j).map (rawSuffix M)).destutter (· ≠ ·) :=
  rfl

/-- The suffix-position group for `w` inside the partial BCR array at iteration `j`. -/
@[expose] def bcrSuffixGroup {k : ℕ} (M : Fin k → List α) (j : ℕ) (w : List α) :
    List (SuffixPos M) :=
  (bcrSortedSuffixes M j).filter (fun p ↦ decide (rawSuffix M p = w))

/-- Definition lemma for `bcrSuffixGroup`. -/
theorem bcrSuffixGroup_eq {k : ℕ} (M : Fin k → List α) (j : ℕ) (w : List α) :
    bcrSuffixGroup M j w = (bcrSortedSuffixes M j).filter (fun p ↦ decide (rawSuffix M p = w)) :=
  rfl

/-- The BWT SAP-interval for `w` inside the partial BCR array at iteration `j`. -/
@[expose] def bcrSapIntervalOf {k : ℕ} (M : Fin k → List α) (j : ℕ) (w : List α) :
    List (WithBot α) :=
  (bcrSuffixGroup M j w).map (mdolChar M)

/-- At each iteration `j`, BCR inserts a slice of at most `k` characters (at most one position
from each string `S_i`, `Section 3.3`, `main.tex:456`). -/
theorem bcrSlice_length_le {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    (bcrSlice M j).length ≤ k := by
  have hnd : (bcrSlice M j).Nodup := (sortedSuffixList_nodup M).filter _
  have hinj : ∀ p ∈ bcrSlice M j, ∀ q ∈ bcrSlice M j, p.1 = q.1 → p = q := by
    intro p hp q hq h1
    simp only [bcrSlice, List.mem_filter, decide_eq_true_eq] at hp hq
    rcases p with ⟨i₁, t₁⟩
    rcases q with ⟨i₂, t₂⟩
    simp only at h1
    subst h1
    have hlen1 : (M i₁).length - t₁.1 = j := by rw [← rawSuffix_length M ⟨i₁, t₁⟩]; exact hp.2
    have hlen2 : (M i₁).length - t₂.1 = j := by rw [← rawSuffix_length M ⟨i₁, t₂⟩]; exact hq.2
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    rfl
  have hmap_nd : ((bcrSlice M j).map Sigma.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    exact hinj
  have hcard : ((bcrSlice M j).map Sigma.fst).toFinset.card ≤ Fintype.card (Fin k) :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, Fintype.card_fin] at hcard
  exact hcard

/-- Iteration `j + 1` of BCR contains exactly the suffixes from iteration `j` together with the
newly inserted slice `bcrSlice M (j + 1)` (`Section 3.3`, `main.tex:457`). -/
theorem bcrSortedSuffixes_succ_perm {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    (bcrSortedSuffixes M (j + 1)).Perm (bcrSortedSuffixes M j ++ bcrSlice M (j + 1)) := by
  have hnd_lhs : (bcrSortedSuffixes M (j + 1)).Nodup := (sortedSuffixList_nodup M).filter _
  have hnd_j : (bcrSortedSuffixes M j).Nodup := (sortedSuffixList_nodup M).filter _
  have hnd_s : (bcrSlice M (j + 1)).Nodup := (sortedSuffixList_nodup M).filter _
  have hdisj : List.Disjoint (bcrSortedSuffixes M j) (bcrSlice M (j + 1)) := by
    intro p hp₁ hp₂
    simp only [bcrSortedSuffixes, bcrSlice, List.mem_filter, decide_eq_true_eq] at hp₁ hp₂
    omega
  have hnd_rhs : (bcrSortedSuffixes M j ++ bcrSlice M (j + 1)).Nodup :=
    List.nodup_append.mpr ⟨hnd_j, hnd_s, fun p hp q hq heq ↦ hdisj hp (heq ▸ hq)⟩
  rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
  intro p
  simp only [bcrSortedSuffixes, bcrSlice, List.mem_append, List.mem_filter, mem_sortedSuffixList,
    true_and, decide_eq_true_eq]
  omega

/-- Each BCR iteration refines the previous one: `bcrSortedSuffixes M j` is a sublist of
`bcrSortedSuffixes M (j + 1)`. -/
theorem bcrSortedSuffixes_sublist_succ {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    (bcrSortedSuffixes M j).Sublist (bcrSortedSuffixes M (j + 1)) := by
  unfold bcrSortedSuffixes
  induction sortedSuffixList M with
  | nil => exact List.Sublist.slnil
  | cons p tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : (rawSuffix M p).length ≤ j
    · have h2 : (rawSuffix M p).length ≤ j + 1 := Nat.le_succ_of_le h1
      simp only [h1, h2, decide_true, ↓reduceIte]
      exact List.Sublist.cons_cons p ih
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (rawSuffix M p).length ≤ j + 1
      · simp only [h2, decide_true, ↓reduceIte]
        exact List.Sublist.cons p ih
      · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem nodup_of_pairwise_termSuffix_lt {k : ℕ} (M : Fin k → List α)
    {l : List (SuffixPos M)} (h : l.Pairwise (fun p q ↦ termSuffix M p < termSuffix M q)) :
    l.Nodup :=
  h.imp fun {p q} hlt (heq : p = q) ↦ lt_irrefl (termSuffix M q) (heq ▸ hlt)

/-- Base iteration `j = 0` of BCR: `bcrSortedSuffixes M 0` consists precisely of the `k`
dollar-positions `(i, |M i|)` in input order `0, ..., k - 1` (`Section 3.3`, `main.tex:457`). -/
theorem bcr_base_zero_suffixes {k : ℕ} (M : Fin k → List α) :
    bcrSortedSuffixes M 0 =
      (List.finRange k).map (fun i ↦ (⟨i, ⟨(M i).length, Nat.lt_succ_self _⟩⟩ : SuffixPos M)) := by
  let rhs : List (SuffixPos M) :=
    (List.finRange k).map (fun i ↦ (⟨i, ⟨(M i).length, Nat.lt_succ_self _⟩⟩ : SuffixPos M))
  have hsort_lhs : (bcrSortedSuffixes M 0).Pairwise
      (fun p q ↦ termSuffix M p < termSuffix M q) :=
    (sortedSuffixList_pairwise_lt M).filter _
  have hsort_rhs : rhs.Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange k).imp fun {i₁ i₂} hlt ↦ ?_
    rw [termSuffix_lt_iff]
    right
    refine ⟨?_, hlt⟩
    rw [rawSuffix_end, rawSuffix_end]
  have hnd_lhs : (bcrSortedSuffixes M 0).Nodup := nodup_of_pairwise_termSuffix_lt M hsort_lhs
  have hnd_rhs : rhs.Nodup := nodup_of_pairwise_termSuffix_lt M hsort_rhs
  have hperm : (bcrSortedSuffixes M 0).Perm rhs := by
    rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
    intro p
    simp only [bcrSortedSuffixes, List.mem_filter, mem_sortedSuffixList, true_and,
      decide_eq_true_eq, Nat.le_zero, List.length_eq_zero_iff, rhs, List.mem_map,
      List.mem_finRange]
    constructor
    · intro hraw
      rcases p with ⟨i, t⟩
      refine ⟨i, ?_⟩
      have ht : t.1 = (M i).length := by
        have hdrop : (M i).drop t.1 = [] := hraw
        rw [List.drop_eq_nil_iff] at hdrop
        omega
      refine Sigma.ext rfl ?_
      simp only [heq_eq_eq]
      exact Fin.ext ht.symm
    · rintro ⟨i, rfl⟩
      exact rawSuffix_end M i
  exact hperm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hsort_lhs hsort_rhs

private theorem head?_dropWhile_false {β : Type*} (p : β → Bool) (l : List β)
    {hd : β} {tl' : List β} (h : l.dropWhile p = hd :: tl') : p hd = false := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    rw [List.dropWhile_cons] at h
    cases hpa : p a with
    | true =>
      simp only [hpa, ↓reduceIte] at h
      exact ih h
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hpa

private theorem mem_takeWhile_pred {β : Type*} (p : β → Bool) (l : List β) {x : β}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hpa
      · exact ih hmem

private theorem splitBySapAux_append_replicate_true {β : Type*} (u ys : List β) (bs : List Bool)
    (cur : List β) :
    splitBySapAux (u ++ ys) (List.replicate u.length true ++ bs) cur =
      splitBySapAux ys bs (u.reverse ++ cur) := by
  induction u generalizing cur with
  | nil => rfl
  | cons a u' ih =>
    simp only [List.cons_append, List.length_cons, List.replicate_succ, splitBySapAux_cons_cons,
      ↓reduceIte, List.reverse_cons, List.append_assoc]
    exact ih (a :: cur)

private theorem sapArrayOfKeysAux_append_replicate {β : Type*} [DecidableEq β] (k0 : β) (n : ℕ)
    (tl : List β) :
    sapArrayOfKeysAux k0 (List.replicate n k0 ++ tl) =
      List.replicate n true ++ sapArrayOfKeysAux k0 tl := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, sapArrayOfKeysAux_cons, decide_true, ih]

private theorem splitBySap_append_group {β : Type*} (c0 : β) (u ys : List β) (bs : List Bool)
    (hys : ys = [] → bs = [])
    (hbs : ∀ y ys', ys = y :: ys' → ∃ bs', bs = false :: bs') :
    splitBySap (c0 :: u ++ ys) (false :: List.replicate u.length true ++ bs) =
      (c0 :: u) :: splitBySap ys bs := by
  rw [List.cons_append, List.cons_append, splitBySap_cons_cons, splitBySapAux_append_replicate_true]
  cases ys with
  | nil =>
    have hbnil : bs = [] := hys rfl
    subst hbnil
    have hnil : splitBySap ([] : List β) [] = [] := rfl
    rw [splitBySapAux_nil, hnil]
    simp
  | cons y ys' =>
    rcases hbs y ys' rfl with ⟨bs', rfl⟩
    simp [splitBySapAux_cons_cons, splitBySap_cons_cons]

private theorem reducedSapBitsOfInterval_cons_eq {β : Type*} [DecidableEq β]
    (c0 : β) (u : List β) :
    reducedSapBitsOfInterval (c0 :: u) =
      if u.all (fun x ↦ decide (x = c0)) then List.replicate (u.length + 1) false
      else false :: List.replicate u.length true := by
  change (if (c0 :: u).toFinset.card ≤ 1 then List.replicate (c0 :: u).length false
    else false :: List.replicate u.length true) = _
  have hiff : (c0 :: u).toFinset.card ≤ 1 ↔ u.all (fun x ↦ decide (x = c0)) = true := by
    rw [List.all_eq_true]
    constructor
    · intro hcard x hx
      rw [decide_eq_true_eq]
      have hc0_mem : c0 ∈ (c0 :: u).toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have hx_mem : x ∈ (c0 :: u).toFinset :=
        List.mem_toFinset.mpr (List.mem_cons_of_mem c0 hx)
      exact Finset.card_le_one.mp hcard x hx_mem c0 hc0_mem
    · intro hall
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [List.mem_toFinset, List.mem_cons] at ha hb
      have ha_eq : a = c0 := ha.elim id (fun h ↦ decide_eq_true_eq.mp (hall a h))
      have hb_eq : b = c0 := hb.elim id (fun h ↦ decide_eq_true_eq.mp (hall b h))
      rw [ha_eq, hb_eq]
  by_cases h : (c0 :: u).toFinset.card ≤ 1
  · have h2 : u.all (fun x ↦ decide (x = c0)) = true := hiff.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
    simp
  · have h2 : u.all (fun x ↦ decide (x = c0)) = false := Bool.eq_false_iff.mpr (h ∘ hiff.mpr)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by simp [h2]))]

/-- Specification of `bcrSliceBitsAux`: returns the SAP bits and reduced SAP bits of a
`groupKey`-sorted list. -/
theorem bcrSliceBitsAux_eq {γ κ : Type*} [DecidableEq γ] [DecidableEq κ] :
    ∀ l : List (κ × γ),
      (bcrSliceBitsAux l).1 = sapArrayOfKeys (l.map Prod.fst) ∧
      (bcrSliceBitsAux l).2 =
        (splitBySap (l.map Prod.snd) (sapArrayOfKeys (l.map Prod.fst))).flatMap
          reducedSapBitsOfInterval
  | [] => by simp [bcrSliceBitsAux, sapArrayOfKeys, splitBySap]
  | (k0, c0) :: rest => by
    let grp := rest.takeWhile (fun x ↦ decide (x.1 = k0))
    let tl := rest.dropWhile (fun x ↦ decide (x.1 = k0))
    have hlt : tl.length < ((k0, c0) :: rest).length :=
      Nat.lt_succ_of_le (length_dropWhile_le _ _)
    have ih := bcrSliceBitsAux_eq tl
    have hrest : grp ++ tl = rest := List.takeWhile_append_dropWhile
    have hgrp_k : grp.map Prod.fst = List.replicate grp.length k0 := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < grp.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      have hmem : grp[i]'hi' ∈ grp := List.getElem_mem hi'
      exact decide_eq_true_eq.mp (mem_takeWhile_pred _ rest hmem)
    have hkeys : ((k0, c0) :: rest).map Prod.fst =
        k0 :: (List.replicate grp.length k0 ++ tl.map Prod.fst) := by
      rw [← hrest, List.map_cons, List.map_append, hgrp_k]
    have hvals : ((k0, c0) :: rest).map Prod.snd =
        c0 :: (grp.map Prod.snd ++ tl.map Prod.snd) := by
      rw [← hrest, List.map_cons, List.map_append]
    have hsap_tl : sapArrayOfKeysAux k0 (tl.map Prod.fst) = sapArrayOfKeys (tl.map Prod.fst) := by
      cases htl : tl with
      | nil => rfl
      | cons hd tl' =>
        have hfalse : decide (hd.1 = k0) = false := head?_dropWhile_false _ rest htl
        simp only [List.map_cons, sapArrayOfKeysAux_cons, sapArrayOfKeys_cons,
          decide_eq_false_iff_not.mp hfalse, decide_false]
    have hsap_full : sapArrayOfKeys (((k0, c0) :: rest).map Prod.fst) =
        false :: List.replicate grp.length true ++ sapArrayOfKeys (tl.map Prod.fst) := by
      rw [hkeys, sapArrayOfKeys_cons, sapArrayOfKeysAux_append_replicate, hsap_tl,
        ← List.cons_append]
    have hfst : (bcrSliceBitsAux ((k0, c0) :: rest)).1 =
        sapArrayOfKeys (((k0, c0) :: rest).map Prod.fst) := by
      rw [bcrSliceBitsAux]
      dsimp only
      rw [ih.1, hsap_full]
    have hsplit_full :
        splitBySap (((k0, c0) :: rest).map Prod.snd)
          (sapArrayOfKeys (((k0, c0) :: rest).map Prod.fst)) =
        (c0 :: grp.map Prod.snd) ::
          splitBySap (tl.map Prod.snd) (sapArrayOfKeys (tl.map Prod.fst)) := by
      rw [hvals, hsap_full]
      have hlen_eq : (grp.map Prod.snd).length = grp.length := List.length_map _
      rw [← hlen_eq, ← List.cons_append]
      refine splitBySap_append_group c0 (grp.map Prod.snd) (tl.map Prod.snd)
        (sapArrayOfKeys (tl.map Prod.fst)) ?_ ?_
      · intro hnil
        cases htl : tl with
        | nil => rfl
        | cons _ _ => simp [htl] at hnil
      · intro y ys' hcons
        cases htl : tl with
        | nil => simp [htl] at hcons
        | cons hd tl' =>
          exact ⟨sapArrayOfKeysAux hd.1 (tl'.map Prod.fst), rfl⟩
    have hsnd : (bcrSliceBitsAux ((k0, c0) :: rest)).2 =
        (splitBySap (((k0, c0) :: rest).map Prod.snd)
          (sapArrayOfKeys (((k0, c0) :: rest).map Prod.fst))).flatMap
          reducedSapBitsOfInterval := by
      rw [bcrSliceBitsAux]
      dsimp only
      rw [hsplit_full, List.flatMap_cons, ← ih.2]
      congr 1
      have hall_eq : grp.all (fun x ↦ decide (x.2 = c0)) =
          (grp.map Prod.snd).all (fun x ↦ decide (x = c0)) := by
        simp [List.all_map, Function.comp_def]
      rw [reducedSapBitsOfInterval_cons_eq, List.length_map, ← hall_eq]
    exact ⟨hfst, hsnd⟩
termination_by l => l.length
decreasing_by
  exact hlt

/-- Merging a filtered slice back at `L.idxOf` offsets reconstructs `L.map f`. -/
theorem bcrMergeAt_filter {β γ : Type*} [DecidableEq β] (L : List β) (hnd : L.Nodup)
    (p : β → Bool) (f : β → γ) (pos : ℕ) :
    bcrMergeAt pos ((L.filter p).map f)
      ((L.filter (fun x ↦ !p x)).map (fun x ↦ (pos + L.idxOf x, f x))) = L.map f := by
  induction L generalizing pos with
  | nil => simp [bcrMergeAt]
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    have hidx_tl : (tl.filter (fun x ↦ !p x)).map (fun x ↦ (pos + (a :: tl).idxOf x, f x)) =
        (tl.filter (fun x ↦ !p x)).map (fun x ↦ ((pos + 1) + tl.idxOf x, f x)) := by
      apply List.map_congr_left
      intro x hx
      have hx_mem : x ∈ tl := (List.mem_filter.mp hx).1
      have hne : x ≠ a := fun h ↦ ha_not (h ▸ hx_mem)
      rw [List.idxOf_cons_ne _ hne.symm]
      congr 1
      omega
    by_cases hpa : p a = true
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, hidx_tl]
      cases htl_ins : (tl.filter (fun x ↦ !p x)).map (fun x ↦ ((pos + 1) + tl.idxOf x, f x)) with
      | nil =>
        unfold bcrMergeAt
        have hnil : tl.filter (fun x ↦ !p x) = [] := by
          simpa using congrArg List.length htl_ins
        have hall : tl.filter p = tl := by
          rw [List.filter_eq_self]
          intro x hx
          have hfalse : (!p x) = false := by
            by_contra h
            have htrue : (!p x) = true := by cases hpx : p x <;> simp_all
            have : x ∈ tl.filter (fun x ↦ !p x) := List.mem_filter.mpr ⟨hx, htrue⟩
            rw [hnil] at this
            simp at this
          simpa using hfalse
        rw [hall]
      | cons hd ins' =>
        have hhd_mem : hd ∈ (tl.filter (fun x ↦ !p x)).map
            (fun x ↦ ((pos + 1) + tl.idxOf x, f x)) := by
          rw [htl_ins]
          exact List.mem_cons_self
        rcases List.mem_map.mp hhd_mem with ⟨x, _, rfl⟩
        have hne : pos ≠ pos + 1 + tl.idxOf x := by omega
        rw [bcrMergeAt, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        congr 1
        rw [← htl_ins]
        exact ih htl_nd (pos + 1)
    · have hpa_false : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons, hpa_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, hidx_tl]
      cases htl_old : (tl.filter p).map f with
      | nil =>
        unfold bcrMergeAt
        have hnil : tl.filter p = [] := by
          simpa using congrArg List.length htl_old
        have hall : tl.filter (fun x ↦ !p x) = tl := by
          rw [List.filter_eq_self]
          intro x hx
          have : p x = false := by
            by_contra h
            have htrue : p x = true := Bool.eq_true_of_not_eq_false h
            have : x ∈ tl.filter p := List.mem_filter.mpr ⟨hx, htrue⟩
            rw [hnil] at this
            simp at this
          simp [this]
        rw [hall]
        simp [List.map_map, Function.comp_def]
      | cons o os =>
        rw [bcrMergeAt]
        simp only [List.idxOf_cons_self, Nat.add_zero, ↓reduceIte]
        congr 1
        rw [← htl_old]
        exact ih htl_nd (pos + 1)

/-- SAP bit at `x` in `L` grouped by `key`: `false` iff `x` is the first occurrence of its
key. -/
@[expose] def sapBitOfKey {γ κ : Type*} [DecidableEq γ] [DecidableEq κ]
    (L : List γ) (key : γ → κ) (x : γ) : Bool :=
  decide ((L.filter (fun y ↦ decide (key y = key x))).head? ≠ some x)

/-- Reduced SAP bit at `x` in `L` grouped by `key` with values `val`. -/
@[expose] def redSapBitOfKey {γ κ δ : Type*} [DecidableEq γ] [DecidableEq κ] [DecidableEq δ]
    (L : List γ) (key : γ → κ) (val : γ → δ) (x : γ) : Bool :=
  let G := L.filter (fun y ↦ decide (key y = key x))
  if (G.map val).toFinset.card ≤ 1 then false else decide (G.head? ≠ some x)

/-- Definition lemma for `sapBitOfKey`. -/
theorem sapBitOfKey_eq {γ κ : Type*} [DecidableEq γ] [DecidableEq κ]
    (L : List γ) (key : γ → κ) (x : γ) :
    sapBitOfKey L key x =
      decide ((L.filter (fun y ↦ decide (key y = key x))).head? ≠ some x) :=
  rfl

/-- Definition lemma for `redSapBitOfKey`. -/
theorem redSapBitOfKey_eq {γ κ δ : Type*} [DecidableEq γ] [DecidableEq κ] [DecidableEq δ]
    (L : List γ) (key : γ → κ) (val : γ → δ) (x : γ) :
    redSapBitOfKey L key val x =
      let G := L.filter (fun y ↦ decide (key y = key x))
      if (G.map val).toFinset.card ≤ 1 then false else decide (G.head? ≠ some x) :=
  rfl

private theorem filter_head?_eq_self_of_idx {γ : Type*} {L : List γ} (p : γ → Bool)
    {i : ℕ} (hi : i < L.length) (hpi : p (L[i]'hi) = true)
    (hprev : ∀ (s : ℕ) (hs : s < i), p (L[s]'(lt_trans hs hi)) = false) :
    (L.filter p).head? = some (L[i]'hi) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hpi ⊢
      simp [hpi]
    | succ i' =>
      have hpa : p a = false := by
        simpa using hprev 0 (Nat.zero_lt_succ i')
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
      apply ih (Nat.lt_of_succ_lt_succ hi) hpi
      intro s hs
      simpa using hprev (s + 1) (Nat.succ_lt_succ hs)

private theorem filter_head?_ne_of_lt {γ : Type*} {L : List γ} (hnd : L.Nodup) (p : γ → Bool)
    {s i : ℕ} (hs : s < i) (hi : i < L.length)
    (hps : p (L[s]'(lt_trans hs hi)) = true) :
    (L.filter p).head? ≠ some (L[i]'hi) := by
  induction L generalizing s i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    cases s with
    | zero =>
      simp only [List.getElem_cons_zero] at hps
      simp only [List.filter_cons, hps, ↓reduceIte, List.head?_cons, ne_eq, Option.some.injEq]
      cases i with
      | zero => omega
      | succ i' =>
        intro heq
        have hmem : (a :: tl)[i' + 1]'hi ∈ tl := by
          simp only [List.getElem_cons_succ]
          exact List.getElem_mem _
        exact ha_not (heq ▸ hmem)
    | succ s' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at hps ⊢
        rw [List.filter_cons]
        split_ifs with hpa
        · simp only [List.head?_cons, ne_eq, Option.some.injEq]
          intro heq
          exact ha_not (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
        · exact ih htl_nd (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hi) hps

/-- Pointwise characterization of `sapArrayOfKeys (L.map key)` via `sapBitOfKey`. -/
theorem sapArrayOfKeys_eq_map_sapBit {γ κ : Type*} [DecidableEq γ]
    [LinearOrder κ] [DecidableEq κ]
    (L : List γ) (hnd : L.Nodup) (key : γ → κ)
    (hsort : L.Pairwise (fun a b ↦ key a ≤ key b)) :
    sapArrayOfKeys (L.map key) = L.map (sapBitOfKey L key) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [sapArrayOfKeys_length, List.length_map] at hi
  simp only [List.getElem_map]
  unfold sapBitOfKey
  cases i with
  | zero =>
    rw [sapArrayOfKeys_getElem_zero _ (by simp [hi])]
    have hhead : (L.filter (fun y ↦ decide (key y = key (L[0]'hi)))).head? = some (L[0]'hi) :=
      filter_head?_eq_self_of_idx _ hi (by simp) (fun s hs ↦ by omega)
    simp [hhead]
  | succ t =>
    rw [sapArrayOfKeys_getElem_succ _ t (by simp [hi])]
    simp only [List.getElem_map]
    by_cases heq : key (L[t + 1]'hi) = key (L[t]'(by omega))
    · have hne : (L.filter (fun y ↦ decide (key y = key (L[t + 1]'hi)))).head? ≠
          some (L[t + 1]'hi) :=
        filter_head?_ne_of_lt hnd _ (Nat.lt_succ_self t) hi (by simp [heq])
      have h1 : decide (key (L[t + 1]'hi) = key (L[t]'(by omega))) = true := decide_eq_true heq
      have h2 : decide ((L.filter (fun y ↦ decide (key y = key (L[t + 1]'hi)))).head? ≠
          some (L[t + 1]'hi)) = true := decide_eq_true hne
      rw [h1, h2]
    · have hhead : (L.filter (fun y ↦ decide (key y = key (L[t + 1]'hi)))).head? =
          some (L[t + 1]'hi) := by
        apply filter_head?_eq_self_of_idx _ hi (by simp)
        intro s hs
        rw [decide_eq_false_iff_not]
        intro hks
        have hst : key (L[s]'(lt_trans hs hi)) ≤ key (L[t]'(by omega)) := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsort) s t (lt_trans hs hi) (by omega) hslt
        have ht1 : key (L[t]'(by omega)) ≤ key (L[t + 1]'hi) :=
          (List.pairwise_iff_getElem.mp hsort) t (t + 1) (by omega) hi (Nat.lt_succ_self t)
        rw [hks] at hst
        exact heq (le_antisymm ht1 hst).symm
      simp [heq, hhead]

private theorem sapArrayOfKeys_inst_eq {β : Type*} (d₁ d₂ : DecidableEq β) (l : List β) :
    @sapArrayOfKeys β d₁ l = @sapArrayOfKeys β d₂ l := by
  have : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  subst this
  rfl

private theorem map_flatten_eq_flatMap {u v : Type*} (l : List u) (f : u → List v) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatten_cons, List.flatMap_cons, ih]

/-- Pointwise characterization of reduced SAP bits via `redSapBitOfKey`. -/
theorem reducedSap_eq_map_redSapBit {γ κ δ : Type*} [DecidableEq γ]
    [LinearOrder κ] [DecidableEq κ] [DecidableEq δ]
    (L : List γ) (hnd : L.Nodup) (key : γ → κ) (val : γ → δ)
    (hsort : L.Pairwise (fun a b ↦ key a ≤ key b)) :
    (splitBySap (L.map val) (sapArrayOfKeys (L.map key))).flatMap reducedSapBitsOfInterval =
      L.map (redSapBitOfKey L key val) := by
  have hsplit := splitBySap_sapArrayOfKeys_eq_map_filter key L hsort
  have hdec : (@LinearOrder.toDecidableEq κ inferInstance) = ‹DecidableEq κ› :=
    funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  rw [hdec] at hsplit
  rw [splitBySap_map, hsplit, List.flatMap_map]
  have hflat : L = ((L.map key).destutter (· ≠ ·)).flatMap
      (fun k ↦ L.filter (fun z ↦ decide (key z = k))) := by
    have hfl := splitBySap_flatten L (sapArrayOfKeys (L.map key))
    rw [hsplit, map_flatten_eq_flatMap] at hfl
    exact hfl.symm
  conv_rhs => rw [hflat, List.map_flatMap]
  rw [← map_flatten_eq_flatMap, ← map_flatten_eq_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k0 hk0
  simp only [Function.comp_apply]
  let G := L.filter (fun z ↦ decide (key z = k0))
  have hG_ne : G ≠ [] := by
    have hmem : G ∈ splitBySap L (sapArrayOfKeys (L.map key)) := by
      rw [hsplit]
      exact List.mem_map.mpr ⟨k0, hk0, rfl⟩
    exact splitBySap_ne_nil L _ G hmem
  have hG_nd : G.Nodup := hnd.filter _
  have hG_eq : ∀ x ∈ G, L.filter (fun y ↦ decide (key y = key x)) = G := by
    intro x hx
    have hkx : key x = k0 := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    simp only [G, hkx]
  cases hG : G with
  | nil => exact absurd hG hG_ne
  | cons g0 gs =>
    have hnd_cons : g0 ∉ gs := (List.nodup_cons.mp (hG ▸ hG_nd)).1
    have hred_eq : G.map (redSapBitOfKey L key val) =
        G.map (fun x ↦
          if (G.map val).toFinset.card ≤ 1 then false else decide (G.head? ≠ some x)) := by
      apply List.map_congr_left
      intro x hx
      simp only [redSapBitOfKey, hG_eq x hx]
    rw [← hflat]
    change reducedSapBitsOfInterval (List.map val G) = List.map (redSapBitOfKey L key val) G
    rw [hred_eq, hG]
    by_cases hcard : ((g0 :: gs).map val).toFinset.card ≤ 1
    · have hL : reducedSapBitsOfInterval ((g0 :: gs).map val) =
          List.replicate ((g0 :: gs).map val).length false := by
        change (if ((g0 :: gs).map val).toFinset.card ≤ 1
          then List.replicate ((g0 :: gs).map val).length false
          else false :: List.replicate (gs.map val).length true) = _
        simp only [hcard, ↓reduceIte]
      have hite : ∀ x, (if ((g0 :: gs).map val).toFinset.card ≤ 1 then false
          else decide ((g0 :: gs).head? ≠ some x)) = false :=
        fun x ↦ by simp only [hcard, ↓reduceIte]
      rw [hL]
      simp only [hite]
      rw [List.map_const', List.length_map]
    · have hL : reducedSapBitsOfInterval ((g0 :: gs).map val) =
          false :: List.replicate (gs.map val).length true := by
        change (if ((g0 :: gs).map val).toFinset.card ≤ 1
          then List.replicate ((g0 :: gs).map val).length false
          else false :: List.replicate (gs.map val).length true) = _
        simp only [hcard, ↓reduceIte, List.length_map]
      have hite : ∀ x, (if ((g0 :: gs).map val).toFinset.card ≤ 1 then false
          else decide ((g0 :: gs).head? ≠ some x)) = decide ((g0 :: gs).head? ≠ some x) :=
        fun x ↦ by simp only [hcard, ↓reduceIte]
      rw [hL]
      simp only [hite]
      apply List.ext_getElem (by simp)
      intro m hm _
      simp only [List.length_cons, List.length_replicate, List.length_map] at hm
      cases m with
      | zero => simp
      | succ m' =>
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_replicate,
          List.getElem_map, List.head?_cons]
        have hne : g0 ≠ gs[m']'(by omega) := fun heq ↦ hnd_cons (heq ▸ List.getElem_mem (by omega))
        simp [hne]

/-- Filtering a strictly `f`-sorted list by `< f p` gives `L.take r` when `L[r]? = some p`. -/
theorem pairwise_lt_filter_lt_eq_take {γ κ : Type*} [LinearOrder κ]
    (L : List γ) (f : γ → κ) (hsort : L.Pairwise (fun a b ↦ f a < f b))
    {r : ℕ} {p : γ} (hr : L[r]? = some p) :
    L.filter (fun y ↦ decide (f y < f p)) = L.take r := by
  induction L generalizing r with
  | nil => simp at hr
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hsort with ⟨ha, htl⟩
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.take_zero]
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp [not_lt_of_gt (ha y hy)]
    | succ r' =>
      simp only [List.getElem?_cons_succ] at hr
      have hp_mem : p ∈ tl := List.mem_of_getElem? hr
      have hap : f a < f p := ha p hp_mem
      simp only [List.filter_cons, hap, decide_true, ↓reduceIte, List.take_succ_cons]
      exact congrArg (List.cons a) (ih htl hr)

/-- In a strictly `f`-sorted list, `L.idxOf p` equals the count of elements with `f y < f p`.
-/
theorem pairwise_lt_idxOf_eq_filter_length {γ κ : Type*} [DecidableEq γ] [LinearOrder κ]
    (L : List γ) (f : γ → κ) (hsort : L.Pairwise (fun a b ↦ f a < f b))
    {p : γ} (hp : p ∈ L) :
    L.idxOf p = (L.filter (fun y ↦ decide (f y < f p))).length := by
  have hr : L[L.idxOf p]? = some p := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hp), List.getElem_idxOf]
  rw [pairwise_lt_filter_lt_eq_take L f hsort hr, List.length_take_of_le
    (le_of_lt (List.idxOf_lt_length_of_mem hp))]

/-- Partition `(L.filter p).length` according to boolean predicate `q`. -/
theorem length_filter_partition {γ : Type*} (L : List γ) (p q : γ → Bool) :
    (L.filter p).length =
      (L.filter (fun x ↦ q x && p x)).length + (L.filter (fun x ↦ !q x && p x)).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hpx : p x <;> cases hqx : q x <;> simp <;> omega

private theorem count_false_take_eq_iff {sap : List Bool} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h2 : r₂ < sap.length) :
    (sap.take (r₁ + 1)).count false = (sap.take (r₂ + 1)).count false ↔
      ∀ t, r₁ < t → (ht2 : t ≤ r₂) → sap[t]'(Nat.lt_of_le_of_lt ht2 h2) = true := by
  have hsplit : sap.take (r₂ + 1) = sap.take (r₁ + 1) ++ (sap.drop (r₁ + 1)).take (r₂ - r₁) := by
    rw [← List.take_append_drop (r₁ + 1) (sap.take (r₂ + 1)), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take]
    congr 2
    omega
  rw [hsplit, List.count_append]
  have hzero : (sap.take (r₁ + 1)).count false =
      (sap.take (r₁ + 1)).count false + ((sap.drop (r₁ + 1)).take (r₂ - r₁)).count false ↔
      ((sap.drop (r₁ + 1)).take (r₂ - r₁)).count false = 0 := by omega
  rw [hzero, List.count_eq_zero]
  constructor
  · intro hnot t ht1 ht2
    have hlt : t - (r₁ + 1) < ((sap.drop (r₁ + 1)).take (r₂ - r₁)).length := by
      simp [List.length_take, List.length_drop]
      omega
    have hmem : ((sap.drop (r₁ + 1)).take (r₂ - r₁))[t - (r₁ + 1)]'hlt ∈
        (sap.drop (r₁ + 1)).take (r₂ - r₁) := List.getElem_mem hlt
    rw [List.getElem_take, List.getElem_drop] at hmem
    have hidx : r₁ + 1 + (t - (r₁ + 1)) = t := by omega
    simp only [hidx] at hmem
    cases hb : sap[t]'(Nat.lt_of_le_of_lt ht2 h2) with
    | true => rfl
    | false => exact absurd (hb ▸ hmem) hnot
  · intro hall hmem
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    rw [List.getElem_take, List.getElem_drop] at hget
    have hk_lt : k < r₂ - r₁ :=
      lt_of_lt_of_le hk (List.length_take_le (r₂ - r₁) (sap.drop (r₁ + 1)))
    have hval := hall (r₁ + 1 + k) (by omega) (by omega)
    rw [hget] at hval
    cases hval

/-- Two positions in a sorted key list share the same `bcrSapIntervalId` iff their keys match.
-/
theorem bcrSapIntervalId_eq_iff {κ : Type*} [LinearOrder κ] [DecidableEq κ]
    (keys : List κ) (hsort : keys.Pairwise (· ≤ ·))
    {r₁ r₂ : ℕ} (h1 : r₁ < keys.length) (h2 : r₂ < keys.length) :
    bcrSapIntervalId (sapArrayOfKeys keys) r₁ = bcrSapIntervalId (sapArrayOfKeys keys) r₂ ↔
      keys[r₁] = keys[r₂] := by
  unfold bcrSapIntervalId
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · rw [count_false_take_eq_iff (le_of_lt hlt) (by simpa using h2)]
    constructor
    · intro hall
      have hinc : ∀ d (hd : r₁ + d ≤ r₂), keys[r₁] = keys[r₁ + d]'(Nat.lt_of_le_of_lt hd h2) := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          have hsap := hall (r₁ + d + 1) (by omega) hd
          rw [sapArrayOfKeys_getElem_succ keys (r₁ + d) (Nat.lt_of_le_of_lt hd h2)] at hsap
          have hstep : keys[r₁ + d]'(by omega) = keys[r₁ + (d + 1)]'(Nat.lt_of_le_of_lt hd h2) :=
            (decide_eq_true_eq.mp hsap).symm
          exact (ih (by omega)).trans hstep
      exact hinc (r₂ - r₁) (by omega) |>.trans (by congr 1; omega)
    · intro heq t ht1 ht2
      have hts : t - 1 + 1 < keys.length := by omega
      have hget_sap : (sapArrayOfKeys keys)[t]'(by simpa using Nat.lt_of_le_of_lt ht2 h2) =
          (sapArrayOfKeys keys)[t - 1 + 1]'(by simpa using hts) := by
        congr 1
        omega
      rw [hget_sap, sapArrayOfKeys_getElem_succ keys (t - 1) hts, decide_eq_true_eq]
      have hcongr_t : keys[t - 1 + 1]'(by omega) = keys[t]'(Nat.lt_of_le_of_lt ht2 h2) := by
        congr 1
        omega
      rw [hcongr_t]
      have hle1 : keys[r₁] ≤ keys[t - 1]'(by omega) := by
        rcases Nat.eq_or_lt_of_le (by omega : r₁ ≤ t - 1) with hr | hr
        · subst hr; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort) r₁ (t - 1) h1 (by omega) hr
      have hle2 : keys[t - 1]'(by omega) ≤ keys[t]'(Nat.lt_of_le_of_lt ht2 h2) :=
        (List.pairwise_iff_getElem.mp hsort) (t - 1) t (by omega) (Nat.lt_of_le_of_lt ht2 h2)
          (by omega)
      have hle3 : keys[t]'(Nat.lt_of_le_of_lt ht2 h2) ≤ keys[r₂] := by
        rcases Nat.eq_or_lt_of_le ht2 with rfl | htlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort) t r₂ (Nat.lt_of_le_of_lt ht2 h2) h2 htlt
      rw [heq] at hle1
      exact le_antisymm (le_trans hle3 hle1) hle2
  · simp
  · have hiff := count_false_take_eq_iff (sap := sapArrayOfKeys keys)
      (le_of_lt hgt) (by simpa using h1)
    rw [eq_comm (a := (List.take (r₁ + 1) (sapArrayOfKeys keys)).count false), hiff,
      eq_comm (a := keys[r₁])]
    constructor
    · intro hall
      have hinc : ∀ d (hd : r₂ + d ≤ r₁), keys[r₂] = keys[r₂ + d]'(Nat.lt_of_le_of_lt hd h1) := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          have hsap := hall (r₂ + d + 1) (by omega) hd
          rw [sapArrayOfKeys_getElem_succ keys (r₂ + d) (Nat.lt_of_le_of_lt hd h1)] at hsap
          have hstep : keys[r₂ + d]'(by omega) = keys[r₂ + (d + 1)]'(Nat.lt_of_le_of_lt hd h1) :=
            (decide_eq_true_eq.mp hsap).symm
          exact (ih (by omega)).trans hstep
      have h_step := hinc (r₁ - r₂) (by omega)
      have h_idx : keys[r₂ + (r₁ - r₂)]'(by omega) = keys[r₁]'h1 := by
        congr 1
        omega
      exact h_step.trans h_idx
    · intro heq t ht1 ht2
      have hts : t - 1 + 1 < keys.length := by omega
      have hget_sap : (sapArrayOfKeys keys)[t]'(by simpa using Nat.lt_of_le_of_lt ht2 h1) =
          (sapArrayOfKeys keys)[t - 1 + 1]'(by simpa using hts) := by
        congr 1
        omega
      rw [hget_sap, sapArrayOfKeys_getElem_succ keys (t - 1) hts, decide_eq_true_eq]
      have hcongr_t : keys[t - 1 + 1]'(by omega) = keys[t]'(Nat.lt_of_le_of_lt ht2 h1) := by
        congr 1
        omega
      rw [hcongr_t]
      have hle1 : keys[r₂] ≤ keys[t - 1]'(by omega) := by
        rcases Nat.eq_or_lt_of_le (by omega : r₂ ≤ t - 1) with hr | hr
        · subst hr; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort) r₂ (t - 1) h2 (by omega) hr
      have hle2 : keys[t - 1]'(by omega) ≤ keys[t]'(Nat.lt_of_le_of_lt ht2 h1) :=
        (List.pairwise_iff_getElem.mp hsort) (t - 1) t (by omega) (Nat.lt_of_le_of_lt ht2 h1)
          (by omega)
      have hle3 : keys[t]'(Nat.lt_of_le_of_lt ht2 h1) ≤ keys[r₁] := by
        rcases Nat.eq_or_lt_of_le ht2 with rfl | htlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort) t r₁ (Nat.lt_of_le_of_lt ht2 h1) h1 htlt
      rw [← heq] at hle3
      exact le_antisymm (le_trans hle3 hle1) hle2

/-- Operational BCR loop invariant tying `st : BCRState α k` at iteration `j` to
`bcrSortedSuffixes M j`. -/
structure BCRInv {k : ℕ} (M : Fin k → List α) (j : ℕ) (st : BCRState α k) : Prop where
  /-- Operational BWT matches `bcrSortedSuffixes M j`. -/
  bwt_eq : st.bwt = (bcrSortedSuffixes M j).map (mdolChar M)
  /-- Operational SAP-array matches `bcrSortedSuffixes M j`. -/
  sap_eq : st.sap = sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M))
  /-- Operational reduced SAP-array matches `bcrSortedSuffixes M j`. -/
  redSap_eq : st.redSap =
    (splitBySap st.bwt st.sap).flatMap reducedSapBitsOfInterval
  /-- Active string indices are duplicate-free. -/
  active_nodup : (st.active.map Prod.fst).Nodup
  /-- A string is active iff `j < (M i).length`. -/
  active_mem : ∀ i : Fin k, (∃ r, (i, r) ∈ st.active) ↔ j < (M i).length
  /-- Every active entry `(i, r)` records the rank `r` of `M i`'s length-`j` suffix. -/
  active_rank : ∀ i r, (i, r) ∈ st.active →
    ∃ h : j < (M i).length,
      (bcrSortedSuffixes M j)[r]? = some ⟨i, ⟨(M i).length - j, by omega⟩⟩

/-- Base-step invariant: `bcrInit M` satisfies `BCRInv M 0`. -/
theorem bcrInit_inv {k : ℕ} (M : Fin k → List α) : BCRInv M 0 (bcrInit M) where
  bwt_eq := by
    rw [bcr_base_zero_suffixes, List.map_map]
    rfl
  sap_eq := by
    rw [bcr_base_zero_suffixes, List.map_map]
    have hmap : ((List.finRange k).map
        (rawSuffix M ∘ fun i ↦ (⟨i, ⟨(M i).length, Nat.lt_succ_self _⟩⟩ : SuffixPos M))) =
        List.replicate k ([] : List α) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
      exact rawSuffix_end M _
    rw [hmap]
    cases k with
    | zero => rfl
    | succ m =>
      simp [bcrInit, List.replicate_succ, sapArrayOfKeys_cons, sapArrayOfKeysAux_replicate]
  redSap_eq := by
    unfold bcrInit
    dsimp only
    cases k with
    | zero => rfl
    | succ m =>
      cases hb : (List.finRange (m + 1)).map fun i : Fin (m + 1) ↦
          if h : (M i).length = 0 then (⊥ : WithBot α)
          else ↑((M i)[(M i).length - 1]'(by omega)) with
      | nil =>
        exfalso
        have hnil := congrArg List.length hb
        simp at hnil
      | cons c0 cs =>
        have hcs_len : cs.length = m := by
          have hcl := congrArg List.length hb
          simp at hcl
          omega
        have hsplit : splitBySap (c0 :: cs) (false :: List.replicate (m + 1 - 1) true) =
            [c0 :: cs] := by
          have hsub : m + 1 - 1 = cs.length := by omega
          rw [hsub]
          have hap : splitBySapAux cs (List.replicate cs.length true) [c0] =
              splitBySapAux (cs ++ []) (List.replicate cs.length true ++ []) [c0] := by simp
          rw [splitBySap_cons_cons, hap, splitBySapAux_append_replicate_true]
          simp [splitBySapAux_nil]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hsplit,
          List.flatMap_singleton, reducedSapBitsOfInterval_cons_eq]
        split_ifs <;> simp [hcs_len]
  active_nodup := by
    have hsub : ((bcrInit M).active.map Prod.fst).Sublist (List.finRange k) := by
      unfold bcrInit
      dsimp only
      induction List.finRange k with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · simp only [List.map_cons]
          exact List.Sublist.cons_cons a ih
        · exact List.Sublist.cons a ih
    exact hsub.nodup (List.nodup_finRange k)
  active_mem := by
    intro i
    unfold bcrInit
    dsimp only
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r, j', hsome⟩
      by_cases hlen : 0 < (M j').length
      · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, _⟩
        exact hlen
      · simp [hlen] at hsome
    · intro hlen
      exact ⟨i.1, i, by simp [hlen]⟩
  active_rank := by
    intro i r hir
    unfold bcrInit at hir
    dsimp only at hir
    rw [List.mem_filterMap] at hir
    rcases hir with ⟨j', _, hsome⟩
    by_cases hlen : 0 < (M j').length
    · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      refine ⟨hlen, ?_⟩
      rw [bcr_base_zero_suffixes, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : (j' : ℕ) < (List.finRange k).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
    · simp [hlen] at hsome

/-- Explicit formula for `bcrBWT M 0` as the last character of each string `M i` (or `⊥` if
`M i` is empty). -/
theorem bcr_base_zero_bwt_eq_map {k : ℕ} (M : Fin k → List α) :
    bcrBWT M 0 =
      (List.finRange k).map (fun i ↦
        if h : (M i).length = 0 then (⊥ : WithBot α)
        else ↑((M i)[(M i).length - 1]'(by omega))) :=
  rfl

/-- At iteration `j = 0`, all `k` dollar-positions share the empty suffix `[]`, so `bcrSAP M 0` is
`false` followed by `k - 1` copies of `true` (or `[]` when `k = 0`). -/
theorem bcr_base_zero_sap {k : ℕ} (M : Fin k → List α) :
    bcrSAP M 0 = if k = 0 then [] else false :: List.replicate (k - 1) true :=
  rfl


/-- **BCR interval stabilization (`Section 3.3`, `main.tex:459-460`)**: for every suffix `w` of
length `≤ j`, its position group `bcrSuffixGroup M j w` already equals the final `suffixGroup M w`.
-/
theorem bcr_group_stabilizes {k : ℕ} (M : Fin k → List α) {j : ℕ} {w : List α}
    (hw : w.length ≤ j) :
    bcrSuffixGroup M j w = suffixGroup M w := by
  rw [suffixGroup_eq_filter]
  unfold bcrSuffixGroup bcrSortedSuffixes
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases h : rawSuffix M p = w
  · simp [h, hw]
  · simp [h]

/-- Once `w.length ≤ j`, the BWT SAP-interval `bcrSapIntervalOf M j w` equals the final
`sapIntervalOf M w`, preserving its length, interestingness, and reduced SAP bits
(`Section 3.3`, `main.tex:459-460`). -/
theorem bcr_sapInterval_stabilizes {k : ℕ} (M : Fin k → List α) {j : ℕ} {w : List α}
    (hw : w.length ≤ j) :
    bcrSapIntervalOf M j w = sapIntervalOf M w := by
  rw [sapIntervalOf_eq_map]
  unfold bcrSapIntervalOf
  rw [bcr_group_stabilizes M hw]

/-- Interestingness of a suffix `w`'s SAP-interval is finalized at iteration `j = w.length` and
invariant for all `j ≥ w.length` (`Section 3.3`, `main.tex:460`). -/
theorem bcr_interesting_stabilizes {k : ℕ} (M : Fin k → List α) {j : ℕ} {w : List α}
    (hw : w.length ≤ j) :
    IsInterestingInterval (bcrSapIntervalOf M j w) ↔ IsInterestingInterval (sapIntervalOf M w) := by
  rw [bcr_sapInterval_stabilizes M hw]

/-- Reduced SAP bits for `w` are finalized at iteration `j = w.length` and invariant for all
`j ≥ w.length` (`Section 3.3`, `main.tex:460`). -/
theorem bcr_reducedSapBits_stabilizes {k : ℕ} (M : Fin k → List α) {j : ℕ} {w : List α}
    (hw : w.length ≤ j) :
    reducedSapBitsOfInterval (bcrSapIntervalOf M j w) =
      reducedSapBitsOfInterval (sapIntervalOf M w) := by
  rw [bcr_sapInterval_stabilizes M hw]

/-- **BCR slice completeness (`Section 3.3`, `main.tex:459-460`)**: for any suffix `w` of exact
length `j`, all occurrences of `w` arrive together in the single slice `bcrSlice M j`, forming
its complete final SAP-interval. -/
theorem bcr_slice_groups_exact {k : ℕ} (M : Fin k → List α) (w : List α) :
    (bcrSlice M w.length).filter (fun p ↦ decide (rawSuffix M p = w)) = suffixGroup M w := by
  rw [suffixGroup_eq_filter]
  unfold bcrSlice
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases h : rawSuffix M p = w
  · simp [h]
  · simp [h]

/-- **BCR completion theorem (`Section 3.3`, `main.tex:455-460`)**: once `maxStringLen M ≤ j`
(in particular after `ℓ + 1` iterations `0, ..., ℓ`), the partial BCR suffix array, BWT,
SAP-array, SAP-intervals, and reduced SAP-array equal the exact full `sortedSuffixList M`,
`mdolBWT M`, `sapArray M`, `sapIntervals M`, and `reducedSapArray M`. -/
theorem bcr_complete_suffixes {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrSortedSuffixes M j = sortedSuffixList M := by
  unfold bcrSortedSuffixes
  exact List.filter_eq_self.mpr fun p _ ↦
    decide_eq_true (le_trans (length_rawSuffix_le_maxStringLen M p) hj)


end BCRIncremental

end Papers.arxiv_2212_01156
