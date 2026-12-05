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

/-!
# SAIS and BCR Construction of the BWT, SAP-Array, and Reduced SAP-Array

This module formalizes the mathematical invariants behind the two BWT + SAP construction
algorithms described in Sections 3.2 and 3.3 of Cenzato, Guerrini, Lipták, and Rosone
(`arXiv:2212.01156`):

- **Section 3.2 (`main.tex:445-451`, SAIS SAP-propagation)**: The LF-predecessor map `prevPos`
  and inducing operator `induceStep` map the `w`-SAP-interval `suffixGroup M w` (restricted to
  positions preceded by `c`) bijectively and order-preservingly onto `suffixGroup M (c :: w)`
  (`sais_sap_propagation`), so `(sapIntervalOf M (c :: w)).length = (sapIntervalOf M w).count ↑c`
  and `c :: w` forms a nontrivial shared-suffix SAP-interval iff at least two positions in the
  `w`-interval are preceded by `c` (`sais_sap_nontrivial_iff`).
- **Section 3.3 (`main.tex:453-461`, BCR right-to-left incremental construction)**: Scanning all
  `k` strings from right to left through `ℓ + 1` iterations `j = 0, ..., maxStringLen M` inserts
  at most `k` positions per slice (`bcrSlice_length_le`), initializes `BWT_0` from the symbols
  preceding all `$_i` (`bcr_base_zero_bwt`), stabilizes every suffix `w`'s complete SAP-interval,
  interestingness classification, and reduced SAP bits at iteration `j = w.length`
  (`bcr_group_stabilizes`, `bcr_slice_groups_exact`), and recovers the full `mdolBWT M`,
  `sapArray M`, and `reducedSapArray M` once `maxStringLen M ≤ j` (`bcr_complete`).
-/

public section

namespace Papers.arxiv_2212_01156

section SAISPropagation

variable {α : Type*}

/-- Shift a non-initial suffix position `(j, t)` (`0 < t`) one character to the left, yielding
`(j, t - 1)`. -/
@[expose] def prevPos {k : ℕ} {M : Fin k → List α} (p : SuffixPos M) (h : 0 < p.2.1) :
    SuffixPos M :=
  ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩

/-- Shift a non-terminal suffix position `(j, t)` (`t < |M j|`) one character to the right,
yielding `(j, t + 1)`. -/
@[expose] def nextPos {k : ℕ} {M : Fin k → List α} (p : SuffixPos M)
    (h : p.2.1 < (M p.1).length) : SuffixPos M :=
  ⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩

/-- The preceding character `mdolChar M p` equals `↑c` iff `0 < p.2.1` and
`(M p.1)[p.2.1 - 1] = c`. -/
theorem mdolChar_eq_coe_iff {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) (c : α) :
    mdolChar M p = ↑c ↔ ∃ h : 0 < p.2.1, (M p.1)[p.2.1 - 1]'(by omega) = c := by
  by_cases h0 : p.2.1 = 0
  · rw [mdolChar_zero M h0]
    constructor
    · intro hbot
      exact absurd hbot (WithBot.bot_ne_coe)
    · rintro ⟨hpos, _⟩
      omega
  · have hpos : 0 < p.2.1 := Nat.pos_of_ne_zero h0
    rw [mdolChar_pos M hpos]
    constructor
    · intro hcoe
      exact ⟨hpos, WithBot.coe_inj.mp hcoe⟩
    · rintro ⟨_, hc⟩
      exact congrArg WithBot.some hc

/-- Stepping left from a non-initial suffix position `p` prepends `(M p.1)[p.2.1 - 1]` to
`rawSuffix M p`. -/
theorem rawSuffix_prevPos {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) (h : 0 < p.2.1) :
    rawSuffix M (prevPos p h) = (M p.1)[p.2.1 - 1]'(by omega) :: rawSuffix M p := by
  rw [rawSuffix_eq_drop, rawSuffix_eq_drop]
  unfold prevPos
  have hlt : p.2.1 - 1 < (M p.1).length := by omega
  rw [List.drop_eq_getElem_cons hlt]
  have hadd : p.2.1 - 1 + 1 = p.2.1 := by omega
  rw [hadd]

/-- A suffix position `q` has `rawSuffix M q = c :: w` iff `q.2.1 < (M q.1).length`, its leading
character is `c`, and `nextPos q` has dollar-stripped suffix `w`. -/
theorem rawSuffix_eq_cons_iff {k : ℕ} (M : Fin k → List α) (q : SuffixPos M)
    (c : α) (w : List α) :
    rawSuffix M q = c :: w ↔
      ∃ h : q.2.1 < (M q.1).length, (M q.1)[q.2.1]'h = c ∧ rawSuffix M (nextPos q h) = w := by
  constructor
  · intro hraw
    have hlt : q.2.1 < (M q.1).length := by
      by_contra hge
      have hnil : rawSuffix M q = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [hnil] at hraw
      simp at hraw
    rw [rawSuffix_eq_drop, List.drop_eq_getElem_cons hlt] at hraw
    rcases List.cons.inj hraw with ⟨hc, hw⟩
    exact ⟨hlt, hc, hw⟩
  · rintro ⟨hlt, hc, hw⟩
    rw [rawSuffix_eq_drop, List.drop_eq_getElem_cons hlt, hc]
    exact congrArg (List.cons c) hw

/-- `prevPos` is a left inverse to `nextPos`. -/
theorem prevPos_nextPos {k : ℕ} {M : Fin k → List α} (q : SuffixPos M)
    (h : q.2.1 < (M q.1).length) :
    prevPos (nextPos q h) (by simp [nextPos]) = q := by
  rcases q with ⟨j, ⟨t, ht⟩⟩
  simp [prevPos, nextPos]

/-- `nextPos` is a left inverse to `prevPos`. -/
theorem nextPos_prevPos {k : ℕ} {M : Fin k → List α} (p : SuffixPos M) (h : 0 < p.2.1) :
    nextPos (prevPos p h) (by simp [prevPos]; omega) = p := by
  rcases p with ⟨j, ⟨t, ht⟩⟩
  dsimp only at h
  refine Sigma.ext rfl ?_
  simp only [nextPos, prevPos, heq_eq_eq]
  ext
  simp only
  omega

/-- SAIS inducing step for character `c`: filter a suffix-position list to those positions
preceded by `c` and map each to its left-shifted predecessor `prevPos` (`Section 3.2`,
`main.tex:449-451`). -/
@[expose] def induceStep {k : ℕ} [DecidableEq α] (M : Fin k → List α) (c : α)
    (ps : List (SuffixPos M)) : List (SuffixPos M) :=
  ps.filterMap fun p ↦
    if h : 0 < p.2.1 then
      if (M p.1)[p.2.1 - 1]'(by omega) = c then some (prevPos p h) else none
    else none

/-- Membership characterization for `induceStep M c ps`. -/
theorem mem_induceStep_iff {k : ℕ} [DecidableEq α] (M : Fin k → List α) (c : α)
    (ps : List (SuffixPos M)) (q : SuffixPos M) :
    q ∈ induceStep M c ps ↔
      ∃ p ∈ ps, ∃ h : 0 < p.2.1, (M p.1)[p.2.1 - 1]'(by omega) = c ∧ prevPos p h = q := by
  unfold induceStep
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hsome⟩
    split_ifs at hsome with hpos hc
    · exact ⟨p, hp, hpos, hc, Option.some.inj hsome⟩
  · rintro ⟨p, hp, hpos, hc, rfl⟩
    refine ⟨p, hp, ?_⟩
    simp [hpos, hc]

/-- The length of `induceStep M c ps` equals the count of `↑c` in `ps.map (mdolChar M)`. -/
theorem length_induceStep {k : ℕ} [DecidableEq α] (M : Fin k → List α) (c : α)
    (ps : List (SuffixPos M)) :
    (induceStep M c ps).length = (ps.map (mdolChar M)).count ↑c := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    unfold induceStep
    simp only [List.filterMap_cons, List.map_cons, List.count_cons]
    by_cases hpos : 0 < p.2.1
    · by_cases hc : (M p.1)[p.2.1 - 1]'(by omega) = c
      · have hmc : mdolChar M p = ↑c := by rw [mdolChar_pos M hpos, hc]
        simp only [hpos, ↓reduceDIte, hc, ↓reduceIte, List.length_cons, hmc, beq_self_eq_true]
        exact congrArg (· + 1) ih
      · have hmc : mdolChar M p ≠ ↑c := by rw [mdolChar_pos M hpos]; simp [hc]
        simp only [hpos, ↓reduceDIte, hc, ↓reduceIte, beq_iff_eq, hmc]
        exact ih
    · have hz : p.2.1 = 0 := by omega
      have hmc : mdolChar M p ≠ ↑c := by rw [mdolChar_zero M hz]; exact WithBot.bot_ne_coe
      simp only [hpos, ↓reduceDIte, beq_iff_eq, hmc]
      exact ih

variable [LinearOrder α]

/-- LF order preservation: for any two positions `p₁, p₂` preceded by the same character `c`,
shifting both one step left preserves the strict order of their dollar-terminated suffixes. -/
theorem termSuffix_prevPos_lt_iff {k : ℕ} (M : Fin k → List α) {c : α}
    {p₁ p₂ : SuffixPos M} (h₁ : 0 < p₁.2.1) (h₂ : 0 < p₂.2.1)
    (hc₁ : (M p₁.1)[p₁.2.1 - 1]'(by omega) = c)
    (hc₂ : (M p₂.1)[p₂.2.1 - 1]'(by omega) = c) :
    termSuffix M (prevPos p₁ h₁) < termSuffix M (prevPos p₂ h₂) ↔
      termSuffix M p₁ < termSuffix M p₂ := by
  rw [termSuffix_lt_iff, termSuffix_lt_iff, rawSuffix_prevPos, rawSuffix_prevPos, hc₁, hc₂]
  simp only [prevPos, List.cons.injEq, true_and]
  have hcons : c :: rawSuffix M p₁ < c :: rawSuffix M p₂ ↔ rawSuffix M p₁ < rawSuffix M p₂ :=
    List.lex_cons_iff
  rw [hcons]

private theorem pairwise_filterMap_of_pairwise {β γ : Type*} {R : β → β → Prop} {S : γ → γ → Prop}
    {f : β → Option γ} {l : List β} (hl : l.Pairwise R)
    (hmap : ∀ a b x y, R a b → f a = some x → f b = some y → S x y) :
    (l.filterMap f).Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha, htl⟩
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih htl
    | some x =>
      refine List.pairwise_cons.mpr ⟨?_, ih htl⟩
      intro y hy
      rcases List.mem_filterMap.mp hy with ⟨b, hb, hfb⟩
      exact hmap a b x y (ha b hb) hfa hfb

/-- `induceStep M c` preserves strict `termSuffix M` ordering on any strictly sorted list of
suffix positions. -/
theorem induceStep_pairwise_lt {k : ℕ} (M : Fin k → List α) (c : α)
    {ps : List (SuffixPos M)} (hsort : ps.Pairwise (fun p q ↦ termSuffix M p < termSuffix M q)) :
    (induceStep M c ps).Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) := by
  unfold induceStep
  refine pairwise_filterMap_of_pairwise hsort ?_
  intro a b x y hlt hfa hfb
  split_ifs at hfa with ha hca
  split_ifs at hfb with hb hcb
  cases Option.some.inj hfa
  cases Option.some.inj hfb
  exact (termSuffix_prevPos_lt_iff M ha hb hca hcb).mpr hlt

private theorem nodup_of_pairwise_termSuffix_lt {k : ℕ} (M : Fin k → List α)
    {l : List (SuffixPos M)} (h : l.Pairwise (fun p q ↦ termSuffix M p < termSuffix M q)) :
    l.Nodup :=
  h.imp fun {p q} hlt (heq : p = q) ↦ lt_irrefl (termSuffix M q) (heq ▸ hlt)

/-- **SAIS SAP-propagation theorem (`Section 3.2`, `main.tex:449-451`)**: inducing character `c`
from the `w`-SAP-interval `suffixGroup M w` produces the exact sorted `(c :: w)`-SAP-interval
`suffixGroup M (c :: w)`. -/
theorem sais_sap_propagation {k : ℕ} (M : Fin k → List α) (c : α) (w : List α) :
    suffixGroup M (c :: w) = induceStep M c (suffixGroup M w) := by
  have hsort_lhs : (suffixGroup M (c :: w)).Pairwise
      (fun p q ↦ termSuffix M p < termSuffix M q) :=
    (sortedSuffixList_pairwise_lt M).filter _
  have hsort_w : (suffixGroup M w).Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) :=
    (sortedSuffixList_pairwise_lt M).filter _
  have hsort_rhs : (induceStep M c (suffixGroup M w)).Pairwise
      (fun p q ↦ termSuffix M p < termSuffix M q) :=
    induceStep_pairwise_lt M c hsort_w
  have hnd_lhs : (suffixGroup M (c :: w)).Nodup := nodup_of_pairwise_termSuffix_lt M hsort_lhs
  have hnd_rhs : (induceStep M c (suffixGroup M w)).Nodup :=
    nodup_of_pairwise_termSuffix_lt M hsort_rhs
  have hperm : (suffixGroup M (c :: w)).Perm (induceStep M c (suffixGroup M w)) := by
    rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
    intro q
    rw [mem_induceStep_iff]
    simp only [mem_suffixGroup_iff]
    constructor
    · intro hraw
      rcases (rawSuffix_eq_cons_iff M q c w).mp hraw with ⟨hq_lt, hqc, hnext⟩
      refine ⟨nextPos q hq_lt, hnext, by simp [nextPos], ?_, prevPos_nextPos q hq_lt⟩
      simpa [nextPos] using hqc
    · rintro ⟨p, hpw, hp_pos, hpc, rfl⟩
      rw [rawSuffix_prevPos, hpc, hpw]
  exact hperm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hsort_lhs hsort_rhs

/-- The length of the `(c :: w)`-SAP-interval equals the number of occurrences of `↑c` in the
`w`-SAP-interval (`Section 3.2`, `main.tex:450`). -/
theorem sais_sap_interval_length {k : ℕ} (M : Fin k → List α) (c : α) (w : List α) :
    (sapIntervalOf M (c :: w)).length = (sapIntervalOf M w).count ↑c := by
  rw [sapIntervalOf_eq_map, sapIntervalOf_eq_map, List.length_map, sais_sap_propagation,
    length_induceStep]

/-- **Shared-suffix propagation criterion (`Section 3.2`, `main.tex:450`)**: `c :: w` is a shared
suffix (SAP-interval of length `≥ 2`) if and only if at least two positions in the `w`-SAP-interval
are preceded by `c`. -/
theorem sais_sap_nontrivial_iff {k : ℕ} (M : Fin k → List α) (c : α) (w : List α) :
    2 ≤ (sapIntervalOf M (c :: w)).length ↔ 2 ≤ (sapIntervalOf M w).count ↑c := by
  rw [sais_sap_interval_length]

/-- Existence criterion for induced suffixes: `c :: w` appears in `distinctSuffixes M` iff
`↑c` occurs in `sapIntervalOf M w`. -/
theorem cons_mem_distinctSuffixes_iff {k : ℕ} (M : Fin k → List α) (c : α) (w : List α) :
    c :: w ∈ distinctSuffixes M ↔ ↑c ∈ sapIntervalOf M w := by
  have hpos : (sapIntervalOf M (c :: w)).length = (sapIntervalOf M w).count ↑c :=
    sais_sap_interval_length M c w
  constructor
  · intro hmem
    have hraw : c :: w ∈ (sortedSuffixList M).map (rawSuffix M) :=
      (List.destutter_sublist (· ≠ ·) _).subset hmem
    rcases List.mem_map.mp hraw with ⟨q, hq, hqw⟩
    have hq_grp : q ∈ suffixGroup M (c :: w) := (mem_suffixGroup_iff M (c :: w) q).mpr hqw
    have hne : 0 < (sapIntervalOf M (c :: w)).length := by
      rw [sapIntervalOf_eq_map, List.length_map]
      exact List.length_pos_of_mem hq_grp
    rw [hpos, List.count_pos_iff] at hne
    exact hne
  · intro hmem
    have hcnt : 0 < (sapIntervalOf M (c :: w)).length := by
      rw [hpos]
      exact List.count_pos_iff.mpr hmem
    rw [sapIntervalOf_eq_map, List.length_map] at hcnt
    rcases List.exists_mem_of_length_pos hcnt with ⟨q, hq⟩
    have hqw : rawSuffix M q = c :: w := (mem_suffixGroup_iff M (c :: w) q).mp hq
    have hq_in_flat : q ∈ (sapPosGroups M).flatten := by
      rw [sapPosGroups_eq_splitBySap, splitBySap_flatten]
      exact mem_sortedSuffixList M q
    rw [sapPosGroups_eq_map_suffixGroup, List.mem_flatten] at hq_in_flat
    rcases hq_in_flat with ⟨G, hG, hqG⟩
    rcases List.mem_map.mp hG with ⟨w', hw', rfl⟩
    have hqw' : rawSuffix M q = w' := (mem_suffixGroup_iff M w' q).mp hqG
    have heq : w' = c :: w := hqw'.symm.trans hqw
    exact heq ▸ hw'

/-- Global SAIS inducing step: applying `induceStep M c` to the entire sorted suffix list
`sortedSuffixList M` produces the exact sorted `c`-bucket of all suffixes beginning with `c`
(`Section 3.2`, `main.tex:449-451`). -/
theorem sais_global_induce_bucket {k : ℕ} (M : Fin k → List α) (c : α) :
    induceStep M c (sortedSuffixList M) =
      (sortedSuffixList M).filter (fun q ↦ decide ((rawSuffix M q).head? = some c)) := by
  have hsort_lhs : (induceStep M c (sortedSuffixList M)).Pairwise
      (fun p q ↦ termSuffix M p < termSuffix M q) :=
    induceStep_pairwise_lt M c (sortedSuffixList_pairwise_lt M)
  have hsort_rhs : ((sortedSuffixList M).filter
      (fun q ↦ decide ((rawSuffix M q).head? = some c))).Pairwise
      (fun p q ↦ termSuffix M p < termSuffix M q) :=
    (sortedSuffixList_pairwise_lt M).filter _
  have hnd_lhs : (induceStep M c (sortedSuffixList M)).Nodup :=
    nodup_of_pairwise_termSuffix_lt M hsort_lhs
  have hnd_rhs : ((sortedSuffixList M).filter
      (fun q ↦ decide ((rawSuffix M q).head? = some c))).Nodup :=
    nodup_of_pairwise_termSuffix_lt M hsort_rhs
  have hperm : (induceStep M c (sortedSuffixList M)).Perm
      ((sortedSuffixList M).filter (fun q ↦ decide ((rawSuffix M q).head? = some c))) := by
    rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
    intro q
    rw [mem_induceStep_iff]
    simp only [List.mem_filter, mem_sortedSuffixList, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp_pos, hpc, rfl⟩
      rw [rawSuffix_prevPos, hpc]
      rfl
    · intro hhead
      cases hraw : rawSuffix M q with
      | nil => simp [hraw] at hhead
      | cons a tl =>
        simp only [hraw, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rcases (rawSuffix_eq_cons_iff M q a tl).mp hraw with ⟨hq_lt, hqa, _⟩
        refine ⟨nextPos q hq_lt, by simp [nextPos], ?_, prevPos_nextPos q hq_lt⟩
        simpa [nextPos] using hqa
  exact hperm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hsort_lhs hsort_rhs

end SAISPropagation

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

variable [LinearOrder α]

/-- The sorted list of all suffix positions of `M` whose dollar-stripped suffix has length `≤ j`,
corresponding to iteration `j` of the BCR right-to-left construction (`Section 3.3`,
`main.tex:455-457`). -/
@[expose] def bcrSortedSuffixes {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (SuffixPos M) :=
  (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length ≤ j))

/-- The slice of suffix positions inserted at iteration `j` of BCR: all suffixes of exact
dollar-stripped length `j` (`Section 3.3`, `main.tex:456-457`). -/
@[expose] def bcrSlice {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (SuffixPos M) :=
  (sortedSuffixList M).filter (fun p ↦ decide ((rawSuffix M p).length = j))

/-- The partial BWT `BWT_j` after iteration `j` of BCR (`Section 3.3`, `main.tex:457`). -/
@[expose] def bcrBWT {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (WithBot α) :=
  (bcrSortedSuffixes M j).map (mdolChar M)

/-- The partial SAP-array after iteration `j` of BCR (`Section 3.3`, `main.tex:459-460`). -/
@[expose] def bcrSAP {k : ℕ} (M : Fin k → List α) (j : ℕ) : List Bool :=
  sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M))

/-- The partial SAP-intervals after iteration `j` of BCR. -/
@[expose] def bcrSapIntervals {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (List (WithBot α)) :=
  splitBySap (bcrBWT M j) (bcrSAP M j)

/-- The partial reduced SAP-array after iteration `j` of BCR (`Section 3.3`,
`main.tex:460`). -/
@[expose] def bcrReducedSAP {k : ℕ} (M : Fin k → List α) (j : ℕ) : List Bool :=
  (bcrSapIntervals M j).flatMap reducedSapBitsOfInterval

/-- The sorted list of distinct dollar-stripped suffixes present at iteration `j` of BCR. -/
@[expose] def bcrDistinctSuffixes {k : ℕ} (M : Fin k → List α) (j : ℕ) : List (List α) :=
  ((bcrSortedSuffixes M j).map (rawSuffix M)).destutter (· ≠ ·)

/-- The suffix-position group for `w` inside the partial BCR array at iteration `j`. -/
@[expose] def bcrSuffixGroup {k : ℕ} (M : Fin k → List α) (j : ℕ) (w : List α) :
    List (SuffixPos M) :=
  (bcrSortedSuffixes M j).filter (fun p ↦ decide (rawSuffix M p = w))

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

/-- **BCR base step (`Section 3.3`, `main.tex:457`)**: the partial BWT `BWT_0` concatenates the
symbols preceding all `$_i` in input order, coinciding with the empty-suffix SAP-interval
`sapIntervalOf M []`. -/
theorem bcr_base_zero_bwt {k : ℕ} (M : Fin k → List α) :
    bcrBWT M 0 = sapIntervalOf M [] := by
  rw [sapIntervalOf_eq_map, suffixGroup_eq_filter]
  unfold bcrBWT bcrSortedSuffixes
  congr 1
  apply List.filter_congr
  intro p _
  simp [List.length_eq_zero_iff]

/-- Explicit formula for `bcrBWT M 0` as the last character of each string `M i` (or `⊥` if
`M i` is empty). -/
theorem bcr_base_zero_bwt_eq_map {k : ℕ} (M : Fin k → List α) :
    bcrBWT M 0 =
      (List.finRange k).map (fun i ↦
        if h : (M i).length = 0 then (⊥ : WithBot α)
        else ↑((M i)[(M i).length - 1]'(by omega))) := by
  unfold bcrBWT
  rw [bcr_base_zero_suffixes, List.map_map]
  rfl

/-- At iteration `j = 0`, all `k` dollar-positions share the empty suffix `[]`, so `bcrSAP M 0` is
`false` followed by `k - 1` copies of `true` (or `[]` when `k = 0`). -/
theorem bcr_base_zero_sap {k : ℕ} (M : Fin k → List α) :
    bcrSAP M 0 = if k = 0 then [] else false :: List.replicate (k - 1) true := by
  unfold bcrSAP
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
    simp [List.replicate_succ, sapArrayOfKeys_cons, sapArrayOfKeysAux_replicate]

/-- At every BCR iteration `j`, splitting `bcrBWT M j` by `bcrSAP M j` yields the filtered
SAP-intervals indexed by `bcrDistinctSuffixes M j`. -/
theorem bcrSapIntervals_eq_map {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSapIntervals M j = (bcrDistinctSuffixes M j).map (bcrSapIntervalOf M j) := by
  have hsort : (bcrSortedSuffixes M j).Pairwise (fun p q ↦ rawSuffix M p ≤ rawSuffix M q) :=
    (sortedSuffixList_pairwise_rawSuffix_le M).filter _
  unfold bcrSapIntervals bcrBWT bcrSAP
  rw [splitBySap_map]
  have hsplit := splitBySap_sapArrayOfKeys_eq_map_filter (rawSuffix M)
    (bcrSortedSuffixes M j) hsort
  have hconv : splitBySap (bcrSortedSuffixes M j)
      (sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M))) =
      (bcrDistinctSuffixes M j).map (bcrSuffixGroup M j) := by
    unfold bcrDistinctSuffixes bcrSuffixGroup
    convert hsplit
  rw [hconv, List.map_map]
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

/-- Completion of the BCR BWT after `ℓ + 1` iterations (`Section 3.3`, `main.tex:455`). -/
theorem bcr_complete_bwt {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrBWT M j = mdolBWT M := by
  rw [mdolBWT_eq_map]
  unfold bcrBWT
  rw [bcr_complete_suffixes M hj]

/-- Completion of the BCR SAP-array after `ℓ + 1` iterations (`Section 3.3`, `main.tex:460`). -/
theorem bcr_complete_sap {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrSAP M j = sapArray M := by
  rw [sapArray_eq_keys]
  unfold bcrSAP
  rw [bcr_complete_suffixes M hj]

/-- Completion of the BCR SAP-intervals after `ℓ + 1` iterations. -/
theorem bcr_complete_sapIntervals {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrSapIntervals M j = sapIntervals M := by
  rw [sapIntervals_eq_splitBySap]
  unfold bcrSapIntervals
  rw [bcr_complete_bwt M hj, bcr_complete_sap M hj]

/-- Completion of the BCR reduced SAP-array after `ℓ + 1` iterations (`Section 3.3`,
`main.tex:460`). -/
theorem bcr_complete_reducedSap {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrReducedSAP M j = reducedSapArray M := by
  rw [reducedSapArray_eq_flatMap]
  unfold bcrReducedSAP
  rw [bcr_complete_sapIntervals M hj]

end BCRIncremental

end Papers.arxiv_2212_01156
