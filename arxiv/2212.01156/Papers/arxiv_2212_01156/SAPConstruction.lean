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
public import Papers.arxiv_2212_01156.BCR

import Mathlib.Data.List.Sort

/-!
# SAIS and BCR Construction of the BWT, SAP-Array, and Reduced SAP-Array

This module formalizes the mathematical invariants behind the two BWT + SAP construction
algorithms described in Sections 3.2 and 3.3 of Cenzato, Guerrini, Lipták, and Rosone
(`arXiv:2212.01156`):

- **Section 3.2 (`main.tex:445-451`, SAIS L/S-type classification & SAP-propagation)**:
  Suffix positions are classified into L-type and S-type (`isSType`, `isLType`,
  `isSType_iff_lt_next`, `isLType_iff_next_lt`, `lType_lt_sType_same_head`). The LF-predecessor map
  `prevPos` and inducing operator `induceStep` map the `w`-SAP-interval `suffixGroup M w`
  (restricted to positions preceded by `c`) bijectively and order-preservingly onto
  `suffixGroup M (c :: w)` (`sais_sap_propagation`), so
  `(sapIntervalOf M (c :: w)).length = (sapIntervalOf M w).count ↑c` and `c :: w` forms a
  nontrivial shared-suffix SAP-interval iff at least two positions in the `w`-interval are
  preceded by `c` (`sais_sap_nontrivial_iff`).
- **Section 3.3 (`main.tex:453-461`, BCR right-to-left incremental construction)**:
  Builds on the operational right-to-left state machine `bcrRun` (`Papers.arxiv_2212_01156.BCR`)
  and proves the step invariant `bcrStep_inv`, establishing `bcrBWT_eq_spec`, `bcrSAP_eq_spec`,
  `bcrReducedSAP_eq_spec`, `bcr_base_zero_bwt`, `bcrSapIntervals_eq_map`, and end-to-end
  completion (`bcr_complete_bwt`, `bcr_complete_sap`, `bcr_complete_sapIntervals`,
  `bcr_complete_reducedSap`) once `maxStringLen M ≤ j`.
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

/-- Classify whether a dollar-stripped suffix `w` is S-type (`true`) or L-type (`false`):
the sentinel suffix `[]` is S-type, `[a]` is L-type (since `a > $`), and `a :: b :: tl`
compares `a` with `b` and recurses on ties (`Section 3.2`, `main.tex:449`). -/
@[expose] def isSTypeSuffix : List α → Bool
  | [] => true
  | [_] => false
  | a :: b :: tl => if a < b then true else if b < a then false else isSTypeSuffix (b :: tl)

/-- S-type predicate for suffix positions (`Section 3.2`, `main.tex:449`). -/
@[expose] def isSType {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : Bool :=
  isSTypeSuffix (rawSuffix M p)

/-- L-type predicate for suffix positions (`Section 3.2`, `main.tex:449`). -/
@[expose] def isLType {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) : Bool :=
  !(isSType M p)

private theorem list_cons_lt_cons_of_lt {β : Type*} [LinearOrder β] (x : β) {a b : β}
    (u v : List β) (hab : a < b) : x :: a :: u < x :: b :: v :=
  List.Lex.cons (List.Lex.rel hab)

private theorem list_cons_lt_of_lt {β : Type*} [LinearOrder β] {a b : β}
    (u v : List β) (hab : a < b) : a :: u < b :: v :=
  List.Lex.rel hab

private theorem isSTypeSuffix_cons_iff_lt (a : α) (tl : List α) :
    isSTypeSuffix (a :: tl) = true ↔ a :: tl < tl := by
  induction tl generalizing a with
  | nil =>
    simp [isSTypeSuffix]
  | cons b tl ih =>
    unfold isSTypeSuffix
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [hab, ↓reduceIte, true_iff]
      exact list_cons_lt_of_lt _ _ hab
    · simp only [lt_irrefl, ↓reduceIte, ih]
      exact List.lex_cons_iff.symm
    · have hnab : ¬ a < b := not_lt_of_gt hba
      simp only [hnab, hba, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact not_lt_of_gt (list_cons_lt_of_lt _ _ hba)

/-- **S-type characterization (`Section 3.2`, `main.tex:449`)**: a suffix position `p` is S-type
iff it is the dollar sentinel or strictly smaller than its right neighbor `nextPos p h`
(justifying right-to-left S-type inducing). -/
theorem isSType_iff_lt_next {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    isSType M p = true ↔
      p.2.1 = (M p.1).length ∨
        ∃ h : p.2.1 < (M p.1).length, termSuffix M p < termSuffix M (nextPos p h) := by
  unfold isSType
  by_cases hlt : p.2.1 < (M p.1).length
  · have hne : p.2.1 ≠ (M p.1).length := Nat.ne_of_lt hlt
    have hraw : rawSuffix M p = (M p.1)[p.2.1]'hlt :: rawSuffix M (nextPos p hlt) := by
      rw [rawSuffix_eq_drop, List.drop_eq_getElem_cons hlt]
      rfl
    rw [hraw, isSTypeSuffix_cons_iff_lt]
    constructor
    · intro h
      refine Or.inr ⟨hlt, ?_⟩
      rw [termSuffix_lt_iff]
      exact Or.inl (hraw ▸ h)
    · rintro (heq | ⟨_, hterm⟩)
      · exact absurd heq hne
      · rw [termSuffix_lt_iff] at hterm
        rcases hterm with hlt_raw | ⟨_, hfin⟩
        · exact hraw ▸ hlt_raw
        · exact absurd hfin (lt_irrefl _)
  · have heq : p.2.1 = (M p.1).length := by omega
    have hnil : rawSuffix M p = [] := by
      rw [rawSuffix_eq_drop, heq, List.drop_length]
    simp [hnil, isSTypeSuffix, heq]

/-- **L-type characterization (`Section 3.2`, `main.tex:449`)**: a suffix position `p` is L-type
iff it is non-sentinel and strictly greater than its right neighbor `nextPos p h`
(justifying left-to-right L-type inducing). -/
theorem isLType_iff_next_lt {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    isLType M p = true ↔
      ∃ h : p.2.1 < (M p.1).length, termSuffix M (nextPos p h) < termSuffix M p := by
  unfold isLType
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isSType_iff_lt_next]
  by_cases hlt : p.2.1 < (M p.1).length
  · have hne : p.2.1 ≠ (M p.1).length := Nat.ne_of_lt hlt
    constructor
    · intro hnot
      refine ⟨hlt, ?_⟩
      have hne_term : termSuffix M p ≠ termSuffix M (nextPos p hlt) := by
        intro heq
        have hp := termSuffix_injective M heq
        have : p.2.1 = p.2.1 + 1 := congrArg (fun q ↦ q.2.1) hp
        omega
      rcases lt_or_gt_of_ne hne_term with hlt' | hgt'
      · exact absurd (Or.inr ⟨hlt, hlt'⟩) hnot
      · exact hgt'
    · rintro ⟨_, hgt⟩ (heq | ⟨_, hlt'⟩)
      · exact absurd heq hne
      · exact absurd (lt_trans hgt hlt') (lt_irrefl _)
  · have heq : p.2.1 = (M p.1).length := by omega
    constructor
    · intro hnot
      exact absurd (Or.inl heq) hnot
    · rintro ⟨_, _⟩
      omega

/-- All positions within the same SAP-interval have the same L/S-type (`Section 3.2`,
`main.tex:449-451`). -/
theorem isSType_eq_of_rawSuffix_eq {k : ℕ} (M : Fin k → List α) {p q : SuffixPos M}
    (h : rawSuffix M p = rawSuffix M q) : isSType M p = isSType M q := by
  simp [isSType, h]

private theorem list_lt_of_isSTypeSuffix_false_true :
    ∀ {u' v' : List α} (c : α),
      isSTypeSuffix (c :: u') = false → isSTypeSuffix (c :: v') = true → c :: u' < c :: v'
  | _, [], _, _, hsv => by simp [isSTypeSuffix] at hsv
  | [], d :: v'', c, _, _ => List.Lex.cons List.Lex.nil
  | b :: u'', d :: v'', c, hsu, hsv => by
    unfold isSTypeSuffix at hsu hsv
    have hcd : c ≤ d := by
      by_cases h1 : c < d
      · exact le_of_lt h1
      · by_cases h2 : d < c
        · simp [h1, h2] at hsv
        · exact not_lt.mp h2
    by_cases hcb : c < b
    · simp [hcb] at hsu
    · by_cases hbc : b < c
      · exact list_cons_lt_cons_of_lt c u'' v'' (lt_of_lt_of_le hbc hcd)
      · have hcb_eq : c = b := le_antisymm (not_lt.mp hbc) (not_lt.mp hcb)
        subst hcb_eq
        simp only [lt_irrefl, ↓reduceIte] at hsu
        by_cases h1 : c < d
        · exact list_cons_lt_cons_of_lt c u'' v'' h1
        · by_cases h2 : d < c
          · simp [h1, h2] at hsv
          · have hcd_eq : c = d := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst hcd_eq
            simp only [lt_irrefl, ↓reduceIte] at hsv
            exact List.Lex.cons (list_lt_of_isSTypeSuffix_false_true c hsu hsv)

/-- **Bucket order invariant (`Section 3.2`, `main.tex:449`)**: within every `c`-bucket, all
L-type suffixes strictly precede all S-type suffixes. -/
theorem lType_lt_sType_same_head {k : ℕ} (M : Fin k → List α) {p q : SuffixPos M} {c : α}
    (hp_head : (rawSuffix M p).head? = some c) (hq_head : (rawSuffix M q).head? = some c)
    (hpL : isLType M p = true) (hqS : isSType M q = true) :
    termSuffix M p < termSuffix M q := by
  rw [termSuffix_lt_iff]
  left
  cases hpu : rawSuffix M p with
  | nil => simp [hpu] at hp_head
  | cons a u' =>
    cases hqv : rawSuffix M q with
    | nil => simp [hqv] at hq_head
    | cons b v' =>
      simp only [hpu, List.head?_cons, Option.some.injEq] at hp_head
      simp only [hqv, List.head?_cons, Option.some.injEq] at hq_head
      subst a; subst b
      unfold isLType at hpL
      unfold isSType at hpL hqS
      rw [hpu, Bool.not_eq_true'] at hpL
      rw [hqv] at hqS
      exact list_lt_of_isSTypeSuffix_false_true c hpL hqS

end SAISPropagation


section BCRCorrectness

variable {α : Type*} [LinearOrder α]

private theorem countP_map_eq {β γ : Type*} (l : List β) (f : β → γ) (p : γ → Bool) :
    (l.map f).countP p = l.countP (p ∘ f) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [List.map_cons, List.countP_cons, ih]

private theorem bcr_targetRank_eq_idxOf {k : ℕ} (M : Fin k → List α) {j : ℕ}
    {st : BCRState α k} (hinv : BCRInv M j st)
    {i : Fin k} {r : ℕ} (hr : (i, r) ∈ st.active) :
    ∃ h : j < (M i).length,
      let c := (M i)[(M i).length - (j + 1)]'(by omega)
      let q : SuffixPos M := ⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩
      st.bwt[r]? = some (↑c) ∧
      k + bcrCountLt c st.bwt + bcrRankBefore c st.bwt r =
        (bcrSortedSuffixes M (j + 1)).idxOf q := by
  rcases hinv.active_rank i r hr with ⟨hi, hget⟩
  refine ⟨hi, ?_⟩
  let p : SuffixPos M := ⟨i, ⟨(M i).length - j, by omega⟩⟩
  let q : SuffixPos M := ⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩
  change (bcrSortedSuffixes M j)[r]? = some p at hget
  have hp_pos : 0 < p.2.1 := by simp [p]; omega
  let c := (M i)[(M i).length - (j + 1)]'(by omega)
  have hpc : (M p.1)[p.2.1 - 1]'(by omega) = c := by
    simp only [p, c]
    congr 1
  have hprev : prevPos p hp_pos = q := by
    refine Sigma.ext rfl ?_
    simp only [prevPos, p, q, heq_eq_eq]
    exact Fin.ext (by simp; omega)
  have hbwt_r : st.bwt[r]? = some (↑c) := by
    rw [hinv.bwt_eq, List.getElem?_map, hget, Option.map_some, mdolChar_pos M hp_pos, hpc]
  refine ⟨hbwt_r, ?_⟩
  have hq_mem : q ∈ bcrSortedSuffixes M (j + 1) := by
    simp only [bcrSortedSuffixes_eq, List.mem_filter, mem_sortedSuffixList, true_and,
      decide_eq_true_eq, rawSuffix_length]
    simp only [q]
    omega
  have hsort1 : (bcrSortedSuffixes M (j + 1)).Pairwise
      (fun a b ↦ termSuffix M a < termSuffix M b) :=
    (sortedSuffixList_pairwise_lt M).filter _
  rw [pairwise_lt_idxOf_eq_filter_length (bcrSortedSuffixes M (j + 1)) (termSuffix M) hsort1 hq_mem]
  have hq_raw : rawSuffix M q = c :: rawSuffix M p := by
    rw [← hprev, rawSuffix_prevPos, hpc]
  -- Partition `(bcrSortedSuffixes M (j + 1)).filter (termSuffix · < termSuffix q)` by length
  have hsplit_len := length_filter_partition (bcrSortedSuffixes M (j + 1))
    (fun y ↦ @decide (termSuffix M y < termSuffix M q) (LinearOrder.toDecidableLT _ _))
    (fun y ↦ decide ((rawSuffix M y).length = 0))
  have hfa : (bcrSortedSuffixes M (j + 1)).filter
      (fun x ↦ decide ((rawSuffix M x).length = 0) &&
        @decide (termSuffix M x < termSuffix M q) (LinearOrder.toDecidableLT _ _)) =
      (bcrSortedSuffixes M (j + 1)).filter
        (fun x ↦ decide ((rawSuffix M x).length = 0 ∧ termSuffix M x < termSuffix M q)) := by
    apply List.filter_congr
    intro x _
    by_cases h1 : (rawSuffix M x).length = 0 <;>
      by_cases h2 : termSuffix M x < termSuffix M q <;>
      simp [h1, h2]
  have hfb : (bcrSortedSuffixes M (j + 1)).filter
      (fun x ↦ !decide ((rawSuffix M x).length = 0) &&
        @decide (termSuffix M x < termSuffix M q) (LinearOrder.toDecidableLT _ _)) =
      (bcrSortedSuffixes M (j + 1)).filter
        (fun x ↦ decide (0 < (rawSuffix M x).length ∧ termSuffix M x < termSuffix M q)) := by
    apply List.filter_congr
    intro x _
    by_cases h1 : (rawSuffix M x).length = 0 <;>
      by_cases h2 : termSuffix M x < termSuffix M q <;>
      simp [h1, h2, Nat.pos_iff_ne_zero]
  rw [hfa, hfb] at hsplit_len
  refine Eq.trans ?_ hsplit_len.symm
  -- Part 1: length = 0 elements equal `bcrSortedSuffixes M 0`, which has length `k`
  have hpart0 : (bcrSortedSuffixes M (j + 1)).filter
      (fun x ↦ decide ((rawSuffix M x).length = 0 ∧ termSuffix M x < termSuffix M q)) =
      bcrSortedSuffixes M 0 := by
    have hsub : (bcrSortedSuffixes M (j + 1)).filter
        (fun x ↦ decide ((rawSuffix M x).length = 0 ∧ termSuffix M x < termSuffix M q)) =
        (bcrSortedSuffixes M (j + 1)).filter (fun x ↦ decide ((rawSuffix M x).length = 0)) := by
      apply List.filter_congr
      intro x _
      by_cases h0 : (rawSuffix M x).length = 0
      · have hx_nil : rawSuffix M x = [] := List.length_eq_zero_iff.mp h0
        have hlt : termSuffix M x < termSuffix M q := by
          rw [termSuffix_lt_iff]
          left
          rw [hx_nil, hq_raw]
          exact List.Lex.nil
        simp [h0, hlt]
      · simp [h0]
    rw [hsub, bcrSortedSuffixes_eq, bcrSortedSuffixes_eq, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : (rawSuffix M x).length = 0 <;> simp [h1]
  have hpart0_len : (bcrSortedSuffixes M 0).length = k := by
    rw [bcr_base_zero_suffixes, List.length_map, List.length_finRange]
  -- Part 2: length ≥ 1 elements biject with `bcrSortedSuffixes M j` via `nextPos`
  have hpart1_perm :
      ((bcrSortedSuffixes M (j + 1)).filter
        (fun x ↦ decide (0 < (rawSuffix M x).length ∧ termSuffix M x < termSuffix M q))).length =
      ((bcrSortedSuffixes M j).filter
        (fun y ↦ WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y)) ).length +
      ((bcrSortedSuffixes M j).filter
        (fun y ↦ decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p))).length := by
    let lhs := (bcrSortedSuffixes M (j + 1)).filter
      (fun x ↦ decide (0 < (rawSuffix M x).length ∧ termSuffix M x < termSuffix M q))
    let rhs := (bcrSortedSuffixes M j).filter
      (fun y ↦ (WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y)) ||
        decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p))
    have hsplit_rhs : rhs.length =
        ((bcrSortedSuffixes M j).filter
          (fun y ↦ WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y))).length +
        ((bcrSortedSuffixes M j).filter
          (fun y ↦ decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p))).length := by
      dsimp only [rhs]
      induction (bcrSortedSuffixes M j) with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.filter_cons]
        by_cases h1 : WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y) = true
        · have h2 : ¬ (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p) := by
            rintro ⟨hc, _⟩
            rw [hc] at h1
            simp only [WithBot.recBotCoe_coe, decide_eq_true_eq] at h1
            exact absurd h1 (lt_irrefl c)
          simp only [h1, Bool.true_or, ↓reduceIte, h2, decide_false, Bool.false_eq_true,
            List.length_cons]
          omega
        · have h1f : WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y) = false :=
            Bool.eq_false_iff.mpr h1
          by_cases h2 : mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p
          · have h2b : decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p) = true :=
              decide_eq_true h2
            simp only [h1f, Bool.false_or, h2b, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · simp only [h1f, Bool.false_or, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih
    rw [← hsplit_rhs]
    have hnd_lhs : lhs.Nodup := (sortedSuffixList_nodup M).filter _ |>.filter _
    have hnd_rhs : rhs.Nodup := (sortedSuffixList_nodup M).filter _ |>.filter _
    -- Map `x ∈ lhs` to `nextPos x` in `rhs`
    have hx_lt : ∀ x ∈ lhs, x.2.1 < (M x.1).length := by
      intro x hx
      have hpos : 0 < (rawSuffix M x).length :=
        (decide_eq_true_eq.mp (List.mem_filter.mp hx).2).1
      rw [rawSuffix_length] at hpos
      omega
    have hmap_perm : (lhs.attach.map fun ⟨x, hx⟩ ↦ nextPos x (hx_lt x hx)).Perm rhs := by
      rw [List.perm_ext_iff_of_nodup _ hnd_rhs]
      · intro y
        rw [List.mem_map]
        constructor
        · rintro ⟨⟨x, hx⟩, _, rfl⟩
          simp only [lhs, bcrSortedSuffixes_eq, List.mem_filter, mem_sortedSuffixList, true_and,
            decide_eq_true_eq] at hx
          rcases hx with ⟨hx_len, hx_pos, hx_lt_q⟩
          have hy_len : (rawSuffix M (nextPos x (hx_lt x hx))).length ≤ j := by
            rw [rawSuffix_length] at hx_len ⊢
            simp [nextPos]
            omega
          have hy_pos : 0 < (nextPos x (hx_lt x hx)).2.1 := by simp [nextPos]
          let d := (M x.1)[x.2.1]'(hx_lt x hx)
          have hyd : mdolChar M (nextPos x (hx_lt x hx)) = ↑d := by
            rw [mdolChar_pos M hy_pos]
            simp [nextPos, d]
          have hx_raw : rawSuffix M x = d :: rawSuffix M (nextPos x (hx_lt x hx)) := by
            rw [rawSuffix_eq_drop, List.drop_eq_getElem_cons (hx_lt x hx)]
            rfl
          simp only [rhs, bcrSortedSuffixes_eq, List.mem_filter, mem_sortedSuffixList, true_and,
            decide_eq_true_eq, Bool.or_eq_true]
          refine ⟨hy_len, ?_⟩
          rw [hyd]
          dsimp only [WithBot.recBotCoe]
          rcases lt_trichotomy d c with hdc | hdc_eq | hcd
          · left; exact decide_eq_true hdc
          · right
            refine ⟨congrArg WithBot.some hdc_eq, ?_⟩
            have hprev_x : prevPos (nextPos x (hx_lt x hx)) hy_pos = x :=
              prevPos_nextPos x (hx_lt x hx)
            have hlt_prev : termSuffix M (prevPos (nextPos x (hx_lt x hx)) hy_pos) <
                termSuffix M (prevPos p hp_pos) := by
              rw [hprev_x, hprev]
              exact hx_lt_q
            exact (termSuffix_prevPos_lt_iff M hy_pos hp_pos
              (by simp [nextPos, d, hdc_eq]) hpc).mp hlt_prev
          · exfalso
            rw [termSuffix_lt_iff] at hx_lt_q
            rcases hx_lt_q with hx_raw_lt | ⟨hx_raw_eq, _⟩
            · rw [hx_raw, hq_raw] at hx_raw_lt
              exact absurd hx_raw_lt (lt_asymm (List.Lex.rel hcd))
            · rw [hx_raw, hq_raw] at hx_raw_eq
              exact absurd (List.cons.inj hx_raw_eq).1 (ne_of_gt hcd)
        · intro hy
          simp only [rhs, bcrSortedSuffixes_eq, List.mem_filter, mem_sortedSuffixList, true_and,
            decide_eq_true_eq, Bool.or_eq_true] at hy
          rcases hy with ⟨hy_len, hy_cond⟩
          have hy_pos : 0 < y.2.1 := by
            cases h0 : y.2.1 with
            | zero =>
              have hbot : mdolChar M y = ⊥ := mdolChar_zero M h0
              rw [hbot] at hy_cond
              rcases hy_cond with h1 | h2
              · simp at h1
              · exact absurd h2.1 WithBot.bot_ne_coe
            | succ _ => omega
          let x := prevPos y hy_pos
          have hx_mem : x ∈ lhs := by
            have hx_len : (rawSuffix M x).length ≤ j + 1 := by
              rw [rawSuffix_prevPos]
              simp only [List.length_cons]
              omega
            have hx_pos : 0 < (rawSuffix M x).length := by
              rw [rawSuffix_prevPos]
              simp
            have hx_lt_q : termSuffix M x < termSuffix M q := by
              rcases hy_cond with hlt_d | ⟨heq_c, hlt_y⟩
              · cases hmy : mdolChar M y with
                | bot => rw [hmy] at hlt_d; simp at hlt_d
                | coe d =>
                  have hdc : d < c := by rw [hmy] at hlt_d; exact decide_eq_true_eq.mp hlt_d
                  have hyd : (M y.1)[y.2.1 - 1]'(by omega) = d := by
                    rw [mdolChar_pos M hy_pos] at hmy
                    exact WithBot.coe_inj.mp hmy
                  rw [termSuffix_lt_iff]
                  left
                  rw [rawSuffix_prevPos, hq_raw, hyd]
                  exact List.Lex.rel hdc
              · rw [← hprev]
                have hyc : (M y.1)[y.2.1 - 1]'(by omega) = c := by
                  rw [mdolChar_pos M hy_pos] at heq_c
                  exact WithBot.coe_inj.mp heq_c
                exact (termSuffix_prevPos_lt_iff M hy_pos hp_pos hyc hpc).mpr hlt_y
            simp only [lhs, bcrSortedSuffixes_eq, List.mem_filter, mem_sortedSuffixList, true_and,
              decide_eq_true_eq]
            exact ⟨hx_len, hx_pos, hx_lt_q⟩
          refine ⟨⟨x, hx_mem⟩, List.mem_attach _ _, ?_⟩
          exact nextPos_prevPos y hy_pos
      · rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd_lhs)]
        intro ⟨x₁, hx₁⟩ _ ⟨x₂, hx₂⟩ _ heq
        have h1 : x₁ = prevPos (nextPos x₁ (hx_lt x₁ hx₁)) (by simp [nextPos]) :=
          (prevPos_nextPos x₁ (hx_lt x₁ hx₁)).symm
        have h2 : x₂ = prevPos (nextPos x₂ (hx_lt x₂ hx₂)) (by simp [nextPos]) :=
          (prevPos_nextPos x₂ (hx_lt x₂ hx₂)).symm
        rw [Subtype.mk.injEq]
        calc x₁ = prevPos (nextPos x₁ (hx_lt x₁ hx₁)) (by simp [nextPos]) := h1
          _ = prevPos (nextPos x₂ (hx_lt x₂ hx₂)) (by simp [nextPos]) := by
              congr 1
          _ = x₂ := h2
    rw [← hmap_perm.length_eq, List.length_map, List.length_attach]
  rw [hpart0, hpart0_len, hpart1_perm]
  -- Relate the two filtered lengths to `bcrCountLt` and `bcrRankBefore`
  have hcnt_lt :
      ((bcrSortedSuffixes M j).filter
        (fun y ↦ WithBot.recBotCoe false (fun d ↦ decide (d < c)) (mdolChar M y))).length =
      bcrCountLt c st.bwt := by
    rw [bcrCountLt_eq, hinv.bwt_eq, countP_map_eq, ← List.countP_eq_length_filter]
    rfl
  have hrank :
      ((bcrSortedSuffixes M j).filter
        (fun y ↦ decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p))).length =
      bcrRankBefore c st.bwt r := by
    have hsortj : (bcrSortedSuffixes M j).Pairwise
        (fun a b ↦ termSuffix M a < termSuffix M b) :=
      (sortedSuffixList_pairwise_lt M).filter _
    have htake : (bcrSortedSuffixes M j).filter
        (fun y ↦ decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p)) =
        ((bcrSortedSuffixes M j).take r).filter (fun y ↦ decide (mdolChar M y = ↑c)) := by
      have hcomm : (bcrSortedSuffixes M j).filter
          (fun y ↦ decide (mdolChar M y = ↑c ∧ termSuffix M y < termSuffix M p)) =
          ((bcrSortedSuffixes M j).filter (fun y ↦ decide (termSuffix M y < termSuffix M p))).filter
            (fun y ↦ decide (mdolChar M y = ↑c)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro y _
        by_cases h1 : mdolChar M y = ↑c <;>
          by_cases h2 : termSuffix M y < termSuffix M p <;>
          simp [h1, h2]
      have htk : (bcrSortedSuffixes M j).filter (fun y ↦ decide (termSuffix M y < termSuffix M p)) =
          (bcrSortedSuffixes M j).take r := by
        convert pairwise_lt_filter_lt_eq_take (bcrSortedSuffixes M j) (termSuffix M) hsortj hget
      rw [hcomm, htk]
    rw [htake, bcrRankBefore_eq, hinv.bwt_eq, ← List.map_take, ← List.countP_eq_length_filter]
    rw [List.count_eq_countP, countP_map_eq]
    congr 1
  dsimp only [c] at hcnt_lt hrank
  rw [hcnt_lt, hrank]
  omega

private theorem nodup_filterMap_fst {k : ℕ} {γ : Type*} {l : List (Fin k × ℕ)}
    (hnd : (l.map Prod.fst).Nodup) (f : Fin k × ℕ → Option γ) (g : γ → Fin k)
    (hg : ∀ a y, f a = some y → g y = a.1) :
    ((l.filterMap f).map g).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons] at hnd
    rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih htl
    | some y =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨z, hz, hgz⟩
      rcases List.mem_filterMap.mp hz with ⟨b, hb, hfb⟩
      have h1 : g z = b.1 := hg b z hfb
      have h2 : g y = a.1 := hg a y hfa
      have heq : a.1 = b.1 := by rw [← h2, ← hgz, h1]
      exact ha (heq ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)

private theorem sapArrayOfKeys_congr {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂]
    (l₁ : List κ₁) (l₂ : List κ₂) (hlen : l₁.length = l₂.length)
    (hcongr : ∀ i j (hi₁ : i < l₁.length) (hj₁ : j < l₁.length),
      (l₁[i]'hi₁ = l₁[j]'hj₁ ↔ l₂[i]'(hlen ▸ hi₁) = l₂[j]'(hlen ▸ hj₁))) :
    sapArrayOfKeys l₁ = sapArrayOfKeys l₂ := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [sapArrayOfKeys_length] at hi
  cases i with
  | zero =>
    rw [sapArrayOfKeys_getElem_zero l₁ hi, sapArrayOfKeys_getElem_zero l₂ (hlen ▸ hi)]
  | succ t =>
    rw [sapArrayOfKeys_getElem_succ l₁ t hi, sapArrayOfKeys_getElem_succ l₂ t (hlen ▸ hi)]
    simp only [decide_eq_decide]
    exact hcongr (t + 1) t hi (by omega)

private theorem zip_map_eq {β γ δ : Type*} (l : List β) (f : β → γ) (g : β → δ) :
    (l.map f).zip (l.map g) = l.map (fun x ↦ (f x, g x)) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.map_cons, List.zip_cons_cons, ih]

private theorem bcrStep_inv {k : ℕ} (M : Fin k → List α) {j : ℕ}
    {st : BCRState α k} (hinv : BCRInv M j st) :
    BCRInv M (j + 1) (bcrStep M j st) := by
  let items := bcrBuildItems M j st
  let sorted := items.mergeSort (fun a b ↦ decide (a.targetRank ≤ b.targetRank))
  have hitems_mem : ∀ it, it ∈ items ↔
      ∃ i r, (i, r) ∈ st.active ∧
        ∃ h : j < (M i).length,
          it = ⟨i, k + bcrCountLt ((M i)[(M i).length - (j + 1)]'(by omega)) st.bwt +
              bcrRankBefore ((M i)[(M i).length - (j + 1)]'(by omega)) st.bwt r,
            if h2 : j + 1 < (M i).length then ↑((M i)[(M i).length - (j + 2)]'(by omega)) else ⊥,
            ((M i)[(M i).length - (j + 1)]'(by omega), bcrSapIntervalId st.sap r),
            decide (j + 1 < (M i).length)⟩ := by
    intro it
    simp only [items, bcrBuildItems_eq, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, r⟩, hir, hsome⟩
      rcases bcr_targetRank_eq_idxOf M hinv hir with ⟨hi, hbwt_r, _⟩
      simp only [hi, ↓reduceDIte, hbwt_r] at hsome
      exact ⟨i, r, hir, hi, (Option.some.inj hsome).symm⟩
    · rintro ⟨i, r, hir, hi, rfl⟩
      rcases bcr_targetRank_eq_idxOf M hinv hir with ⟨_, hbwt_r, _⟩
      exact ⟨(i, r), hir, by simp [hi, hbwt_r]⟩
  let toPos (it : BCRInsertItem α k) : SuffixPos M :=
    if h : j < (M it.strIdx).length then
      ⟨it.strIdx, ⟨(M it.strIdx).length - (j + 1), by omega⟩⟩
    else ⟨it.strIdx, ⟨(M it.strIdx).length, Nat.lt_succ_self _⟩⟩
  have hitems_nd_str : (items.map BCRInsertItem.strIdx).Nodup := by
    refine nodup_filterMap_fst hinv.active_nodup _ BCRInsertItem.strIdx ?_
    intro ⟨i, r⟩ it hsome
    dsimp only at hsome
    by_cases hi : j < (M i).length
    · simp only [hi, ↓reduceDIte] at hsome
      cases hget : st.bwt[r]? with
      | none => simp [hget] at hsome
      | some x =>
        simp only [hget] at hsome
        cases x with
        | bot => simp at hsome
        | coe c =>
          simp only [WithBot.recBotCoe_coe, Option.some.injEq] at hsome
          subst hsome
          rfl
    · simp [hi] at hsome
  have hitems_nd_pos : (items.map toPos).Nodup := by
    have hnd_i : ((items.map toPos).map Sigma.fst).Nodup := by
      have heq : (items.map toPos).map Sigma.fst = items.map BCRInsertItem.strIdx := by
        rw [List.map_map]
        apply List.map_congr_left
        intro it _
        simp only [Function.comp_apply, toPos]
        split_ifs <;> rfl
      rw [heq]
      exact hitems_nd_str
    exact hnd_i.of_map Sigma.fst
  have hsorted_toPos_perm : (sorted.map toPos).Perm (bcrSlice M (j + 1)) := by
    have hitems_perm : (items.map toPos).Perm (bcrSlice M (j + 1)) := by
      have hnd_sl : (bcrSlice M (j + 1)).Nodup := (sortedSuffixList_nodup M).filter _
      rw [List.perm_ext_iff_of_nodup hitems_nd_pos hnd_sl]
      intro q
      simp only [List.mem_map, bcrSlice_eq, List.mem_filter, mem_sortedSuffixList, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨it, hit, rfl⟩
        rcases (hitems_mem it).mp hit with ⟨i, r, _, hi, rfl⟩
        simp [toPos, hi, rawSuffix_length]
        omega
      · intro hlen
        rw [rawSuffix_length] at hlen
        have hi : j < (M q.1).length := by omega
        rcases (hinv.active_mem q.1).mpr hi with ⟨r, hir⟩
        let it_q : BCRInsertItem α k :=
          ⟨q.1, k + bcrCountLt ((M q.1)[(M q.1).length - (j + 1)]'(by omega)) st.bwt +
              bcrRankBefore ((M q.1)[(M q.1).length - (j + 1)]'(by omega)) st.bwt r,
            if h2 : j + 1 < (M q.1).length then ↑((M q.1)[(M q.1).length - (j + 2)]'(by omega))
            else ⊥,
            ((M q.1)[(M q.1).length - (j + 1)]'(by omega), bcrSapIntervalId st.sap r),
            decide (j + 1 < (M q.1).length)⟩
        refine ⟨it_q, (hitems_mem it_q).mpr ⟨q.1, r, hir, hi, rfl⟩, ?_⟩
        dsimp only [toPos, it_q]
        simp only [hi, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    exact ((List.mergeSort_perm items _).map toPos).trans hitems_perm
  have hsorted_nd : sorted.Nodup :=
    ((List.mergeSort_perm items _).nodup_iff).mpr (hitems_nd_str.of_map BCRInsertItem.strIdx)
  have hsorted_toPos_nd : (sorted.map toPos).Nodup :=
    hsorted_toPos_perm.nodup_iff.mpr ((sortedSuffixList_nodup M).filter _)
  have hsorted_item_spec : ∀ it ∈ sorted,
      ∃ i r, (i, r) ∈ st.active ∧ ∃ hi : j < (M i).length,
        it.strIdx = i ∧
        toPos it = ⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩ ∧
        it.targetRank = (bcrSortedSuffixes M (j + 1)).idxOf (toPos it) ∧
        it.char = mdolChar M (toPos it) ∧
        it.groupKey = ((M i)[(M i).length - (j + 1)]'(by omega), bcrSapIntervalId st.sap r) ∧
        it.keepActive = decide (j + 1 < (M i).length) := by
    intro it hit
    have hit_items : it ∈ items := (List.mergeSort_perm items _).mem_iff.mp hit
    rcases (hitems_mem it).mp hit_items with ⟨i, r, hir, hi, hit_eq⟩
    rcases bcr_targetRank_eq_idxOf M hinv hir with ⟨_, _, hrank⟩
    have hpos_eq : toPos it = ⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩ := by
      rw [hit_eq]
      simp [toPos, hi]
    refine ⟨i, r, hir, hi, by rw [hit_eq], hpos_eq, ?_, ?_, by rw [hit_eq], by rw [hit_eq]⟩
    · rw [hpos_eq, ← hrank, hit_eq]
    · rw [hpos_eq]
      by_cases h2 : j + 1 < (M i).length
      · have hpos2 : 0 < (⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩ : SuffixPos M).2.1 := by
          simp; omega
        rw [mdolChar_pos M hpos2, hit_eq]
        simp only [h2, ↓reduceDIte]
        congr 2
      · have hzero : (⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩ : SuffixPos M).2.1 = 0 := by
          simp; omega
        rw [mdolChar_zero M hzero, hit_eq]
        simp [h2]
  have hsorted_toPos_eq : sorted.map toPos = bcrSlice M (j + 1) := by
    have hsort_items : sorted.Pairwise (fun a b ↦ a.targetRank ≤ b.targetRank) := by
      have hp := List.pairwise_mergeSort (l := items)
        (le := fun a b : BCRInsertItem α k ↦ decide (a.targetRank ≤ b.targetRank))
        (fun a b c hab hbc ↦ decide_eq_true (le_trans (decide_eq_true_eq.mp hab)
          (decide_eq_true_eq.mp hbc)))
        (fun a b ↦ by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact le_total _ _)
      exact hp.imp fun h ↦ decide_eq_true_eq.mp h
    have hsort_lhs : (sorted.map toPos).Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) := by
      rw [List.pairwise_map]
      rw [List.pairwise_iff_getElem] at hsort_items ⊢
      intro a b ha hb hab
      have hle := hsort_items a b ha hb hab
      have hmem_a : sorted[a]'ha ∈ sorted := List.getElem_mem ha
      have hmem_b : sorted[b]'hb ∈ sorted := List.getElem_mem hb
      rcases hsorted_item_spec _ hmem_a with ⟨_, _, _, _, _, _, hrank_a, _, _, _⟩
      rcases hsorted_item_spec _ hmem_b with ⟨_, _, _, _, _, _, hrank_b, _, _, _⟩
      have hne_pos : toPos (sorted[a]'ha) ≠ toPos (sorted[b]'hb) := by
        intro heq
        have hget_eq : (sorted.map toPos)[a]'(by simpa using ha) =
            (sorted.map toPos)[b]'(by simpa using hb) := by
          simp [heq]
        have := (List.Nodup.getElem_inj_iff hsorted_toPos_nd).mp hget_eq
        omega
      have hidx_lt : (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[a]'ha)) <
          (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[b]'hb)) := by
        have hidx_le : (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[a]'ha)) ≤
            (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[b]'hb)) := by
          rw [← hrank_a, ← hrank_b]
          exact hle
        have hma : toPos (sorted[a]'ha) ∈ bcrSortedSuffixes M (j + 1) := by
          have : toPos (sorted[a]'ha) ∈ bcrSlice M (j + 1) :=
            hsorted_toPos_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hmem_a, rfl⟩)
          simp only [bcrSlice_eq, bcrSortedSuffixes_eq, List.mem_filter,
            decide_eq_true_eq] at this ⊢
          exact ⟨this.1, by omega⟩
        have hmb : toPos (sorted[b]'hb) ∈ bcrSortedSuffixes M (j + 1) := by
          have : toPos (sorted[b]'hb) ∈ bcrSlice M (j + 1) :=
            hsorted_toPos_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hmem_b, rfl⟩)
          simp only [bcrSlice_eq, bcrSortedSuffixes_eq, List.mem_filter,
            decide_eq_true_eq] at this ⊢
          exact ⟨this.1, by omega⟩
        have hne_idx : (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[a]'ha)) ≠
            (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[b]'hb)) := by
          intro heq
          apply hne_pos
          have ha_lt := List.idxOf_lt_length_of_mem hma
          have hb_lt := List.idxOf_lt_length_of_mem hmb
          calc toPos (sorted[a]'ha)
              = (bcrSortedSuffixes M (j + 1))[
                  (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[a]'ha))]'ha_lt :=
                (List.getElem_idxOf ha_lt).symm
            _ = (bcrSortedSuffixes M (j + 1))[
                  (bcrSortedSuffixes M (j + 1)).idxOf (toPos (sorted[b]'hb))]'hb_lt := by
                simp only [heq]
            _ = toPos (sorted[b]'hb) := List.getElem_idxOf hb_lt
        omega
      have hsort1 : (bcrSortedSuffixes M (j + 1)).Pairwise
          (fun p q ↦ termSuffix M p < termSuffix M q) :=
        (sortedSuffixList_pairwise_lt M).filter _
      have hma : toPos (sorted[a]'ha) ∈ bcrSortedSuffixes M (j + 1) := by
        have : toPos (sorted[a]'ha) ∈ bcrSlice M (j + 1) :=
          hsorted_toPos_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hmem_a, rfl⟩)
        simp only [bcrSlice_eq, bcrSortedSuffixes_eq, List.mem_filter,
          decide_eq_true_eq] at this ⊢
        exact ⟨this.1, by omega⟩
      have hmb : toPos (sorted[b]'hb) ∈ bcrSortedSuffixes M (j + 1) := by
        have : toPos (sorted[b]'hb) ∈ bcrSlice M (j + 1) :=
          hsorted_toPos_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hmem_b, rfl⟩)
        simp only [bcrSlice_eq, bcrSortedSuffixes_eq, List.mem_filter,
          decide_eq_true_eq] at this ⊢
        exact ⟨this.1, by omega⟩
      have ha_lt := List.idxOf_lt_length_of_mem hma
      have hb_lt := List.idxOf_lt_length_of_mem hmb
      have hterm := (List.pairwise_iff_getElem.mp hsort1) _ _ ha_lt hb_lt hidx_lt
      simpa [List.getElem_idxOf] using hterm
    have hsort_rhs : (bcrSlice M (j + 1)).Pairwise (fun p q ↦ termSuffix M p < termSuffix M q) :=
      (sortedSuffixList_pairwise_lt M).filter _
    exact hsorted_toPos_perm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hsort_lhs hsort_rhs
  -- Now prove the 6 fields of `BCRInv M (j + 1) (bcrStep M j st)`
  let S1 := bcrSortedSuffixes M (j + 1)
  let Sl := bcrSlice M (j + 1)
  let pOld : SuffixPos M → Bool := fun q ↦ decide ((rawSuffix M q).length ≤ j)
  have hS1_nd : S1.Nodup := (sortedSuffixList_nodup M).filter _
  have hS1_filter_old : S1.filter pOld = bcrSortedSuffixes M j := by
    simp only [S1, pOld, bcrSortedSuffixes_eq, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : (rawSuffix M x).length ≤ j <;> simp [h1, Nat.le_succ_of_le]
  have hS1_filter_new : S1.filter (fun q ↦ !pOld q) = Sl := by
    simp only [S1, pOld, Sl, bcrSortedSuffixes_eq, bcrSlice_eq, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : (rawSuffix M x).length ≤ j + 1 <;>
      by_cases h2 : (rawSuffix M x).length ≤ j <;>
      simp [h1, h2] <;> omega
  have hranks_zip_chars :
      (sorted.map BCRInsertItem.targetRank).zip (sorted.map BCRInsertItem.char) =
        Sl.map (fun q ↦ (0 + S1.idxOf q, mdolChar M q)) := by
    have h1 : sorted.map BCRInsertItem.targetRank = Sl.map (fun q ↦ 0 + S1.idxOf q) := by
      dsimp only [Sl]
      rw [← hsorted_toPos_eq, List.map_map]
      apply List.map_congr_left
      intro it hit
      rcases hsorted_item_spec it hit with ⟨_, _, _, _, _, _, hrank, _, _, _⟩
      dsimp only [S1]
      simp [hrank]
    have h2 : sorted.map BCRInsertItem.char = Sl.map (mdolChar M) := by
      dsimp only [Sl]
      rw [← hsorted_toPos_eq, List.map_map]
      apply List.map_congr_left
      intro it hit
      rcases hsorted_item_spec it hit with ⟨_, _, _, _, _, _, _, hchar, _, _⟩
      exact hchar
    rw [h1, h2, zip_map_eq]
  have hkey_iff : ∀ it1 ∈ sorted, ∀ it2 ∈ sorted,
      (it1.groupKey = it2.groupKey ↔ rawSuffix M (toPos it1) = rawSuffix M (toPos it2)) := by
    intro it1 h1 it2 h2
    rcases hsorted_item_spec it1 h1 with ⟨i1, r1, hr1, hi1, _, hpos1, _, _, hgk1, _⟩
    rcases hsorted_item_spec it2 h2 with ⟨i2, r2, hr2, hi2, _, hpos2, _, _, hgk2, _⟩
    rcases hinv.active_rank i1 r1 hr1 with ⟨_, hget1⟩
    rcases hinv.active_rank i2 r2 hr2 with ⟨_, hget2⟩
    let p1 : SuffixPos M := ⟨i1, ⟨(M i1).length - j, by omega⟩⟩
    let p2 : SuffixPos M := ⟨i2, ⟨(M i2).length - j, by omega⟩⟩
    have hp1_pos : 0 < p1.2.1 := by simp [p1]; omega
    have hp2_pos : 0 < p2.2.1 := by simp [p2]; omega
    have hr1_lt : r1 < ((bcrSortedSuffixes M j).map (rawSuffix M)).length := by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp hget1).1
    have hr2_lt : r2 < ((bcrSortedSuffixes M j).map (rawSuffix M)).length := by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp hget2).1
    have hraw1 : rawSuffix M (toPos it1) =
        (M i1)[(M i1).length - (j + 1)]'(by omega) :: rawSuffix M p1 := by
      rw [hpos1, rawSuffix_eq_drop, rawSuffix_eq_drop]
      have hlt1 : (M i1).length - (j + 1) < (M i1).length := by omega
      rw [List.drop_eq_getElem_cons hlt1]
      congr 2
      simp [p1]; omega
    have hraw2 : rawSuffix M (toPos it2) =
        (M i2)[(M i2).length - (j + 1)]'(by omega) :: rawSuffix M p2 := by
      rw [hpos2, rawSuffix_eq_drop, rawSuffix_eq_drop]
      have hlt2 : (M i2).length - (j + 1) < (M i2).length := by omega
      rw [List.drop_eq_getElem_cons hlt2]
      congr 2
      simp [p2]; omega
    have hsortj_raw : ((bcrSortedSuffixes M j).map (rawSuffix M)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact (sortedSuffixList_pairwise_rawSuffix_le M).filter _
    have hid_iff : bcrSapIntervalId st.sap r1 = bcrSapIntervalId st.sap r2 ↔
        rawSuffix M p1 = rawSuffix M p2 := by
      rw [hinv.sap_eq]
      rw [bcrSapIntervalId_eq_iff ((bcrSortedSuffixes M j).map (rawSuffix M))
        hsortj_raw hr1_lt hr2_lt]
      simp only [List.getElem_map]
      have hg1 : (bcrSortedSuffixes M j)[r1]'(by simpa using hr1_lt) = p1 := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem, hget1]
      have hg2 : (bcrSortedSuffixes M j)[r2]'(by simpa using hr2_lt) = p2 := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem, hget2]
      rw [hg1, hg2]
    rw [hgk1, hgk2, hraw1, hraw2, Prod.mk.injEq, List.cons.injEq, hid_iff]
  have hbits_eq :
      bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char)) =
        (sapArrayOfKeys (Sl.map (rawSuffix M)),
         (splitBySap (Sl.map (mdolChar M)) (sapArrayOfKeys (Sl.map (rawSuffix M)))).flatMap
           reducedSapBitsOfInterval) := by
    have haux := bcrSliceBitsAux_eq (sorted.map fun it ↦ (it.groupKey, it.char))
    have hsap_sl : sapArrayOfKeys ((sorted.map fun it ↦ (it.groupKey, it.char)).map Prod.fst) =
        sapArrayOfKeys (Sl.map (rawSuffix M)) := by
      rw [List.map_map]
      have hmap_sl : Sl.map (rawSuffix M) = sorted.map (fun it ↦ rawSuffix M (toPos it)) := by
        dsimp only [Sl]
        rw [← hsorted_toPos_eq, List.map_map]
        rfl
      rw [hmap_sl]
      apply sapArrayOfKeys_congr _ _ (by simp)
      intro a b ha hb
      simp only [List.length_map] at ha hb
      simp only [List.getElem_map, Function.comp_apply]
      exact hkey_iff (sorted[a]'ha) (List.getElem_mem ha) (sorted[b]'hb) (List.getElem_mem hb)
    have hvals_sl : (sorted.map fun it ↦ (it.groupKey, it.char)).map Prod.snd =
        Sl.map (mdolChar M) := by
      dsimp only [Sl]
      rw [List.map_map, ← hsorted_toPos_eq, List.map_map]
      apply List.map_congr_left
      intro it hit
      rcases hsorted_item_spec it hit with ⟨_, _, _, _, _, _, _, hchar, _, _⟩
      exact hchar
    ext1
    · rw [haux.1, hsap_sl]
    · rw [haux.2, hsap_sl, hvals_sl]
  have hS1_bwt : (bcrStep M j st).bwt = S1.map (mdolChar M) := by
    rw [bcrStep_bwt_eq]
    change bcrMergeAt 0 st.bwt ((sorted.map (·.targetRank)).zip (sorted.map (·.char))) =
      S1.map (mdolChar M)
    rw [hranks_zip_chars, ← hS1_filter_new, hinv.bwt_eq, ← hS1_filter_old]
    exact bcrMergeAt_filter S1 hS1_nd pOld (mdolChar M) 0
  have hgroup_disj_old : ∀ q ∈ S1, pOld q = true →
      S1.filter (fun y ↦ decide (rawSuffix M y = rawSuffix M q)) =
        (bcrSortedSuffixes M j).filter (fun y ↦ decide (rawSuffix M y = rawSuffix M q)) := by
    intro q _ hq
    dsimp only [pOld] at hq
    rw [← hS1_filter_old, List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases heq : rawSuffix M y = rawSuffix M q
    · have hy_len : (rawSuffix M y).length ≤ j := by
        rw [heq]
        exact decide_eq_true_eq.mp hq
      simp [heq, pOld, decide_eq_true hy_len]
    · simp [heq]
  have hgroup_disj_new : ∀ q ∈ S1, pOld q = false →
      S1.filter (fun y ↦ decide (rawSuffix M y = rawSuffix M q)) =
        Sl.filter (fun y ↦ decide (rawSuffix M y = rawSuffix M q)) := by
    intro q hq_mem hq
    dsimp only [pOld] at hq
    have hq_len : (rawSuffix M q).length = j + 1 := by
      have h1 : (rawSuffix M q).length ≤ j + 1 :=
        decide_eq_true_eq.mp (List.mem_filter.mp hq_mem).2
      have h2 : ¬ ((rawSuffix M q).length ≤ j) := decide_eq_false_iff_not.mp hq
      omega
    rw [← hS1_filter_new, List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases heq : rawSuffix M y = rawSuffix M q
    · have hy_len : ¬ ((rawSuffix M y).length ≤ j) := by rw [heq, hq_len]; omega
      simp [heq, pOld, decide_eq_false hy_len]
    · simp [heq]
  have hS1_sap : (bcrStep M j st).sap = sapArrayOfKeys (S1.map (rawSuffix M)) := by
    rw [bcrStep_sap_eq]
    change bcrMergeAt 0 st.sap ((sorted.map (·.targetRank)).zip
      (bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char))).1) =
      sapArrayOfKeys (S1.map (rawSuffix M))
    rw [hbits_eq]
    have hranks_zip_sap :
        (sorted.map BCRInsertItem.targetRank).zip (sapArrayOfKeys (Sl.map (rawSuffix M))) =
          Sl.map (fun q ↦ (0 + S1.idxOf q, sapBitOfKey S1 (rawSuffix M) q)) := by
      have hsort_sl : Sl.Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
        (sortedSuffixList_pairwise_rawSuffix_le M).filter _
      have hnd_sl : Sl.Nodup := (sortedSuffixList_nodup M).filter _
      rw [sapArrayOfKeys_eq_map_sapBit Sl hnd_sl (rawSuffix M) hsort_sl]
      have hr1 : sorted.map BCRInsertItem.targetRank = Sl.map (fun q ↦ 0 + S1.idxOf q) := by
        dsimp only [Sl]
        rw [← hsorted_toPos_eq, List.map_map]
        apply List.map_congr_left
        intro it hit
        rcases hsorted_item_spec it hit with ⟨_, _, _, _, _, _, hrank, _, _, _⟩
        dsimp only [S1]
        simp [hrank]
      have hmap_bit : Sl.map (sapBitOfKey Sl (rawSuffix M)) =
          Sl.map (sapBitOfKey S1 (rawSuffix M)) := by
        apply List.map_congr_left
        intro q hq
        have hq_S1 : q ∈ S1 := hS1_filter_new ▸ hq |> (List.mem_filter.mp · |>.1)
        have hq_old : pOld q = false := by
          have := (List.mem_filter.mp (hS1_filter_new ▸ hq)).2
          simpa using this
        simp only [sapBitOfKey_eq, hgroup_disj_new q hq_S1 hq_old]
      rw [hr1, hmap_bit, zip_map_eq]
    have hst_sap : st.sap =
        (bcrSortedSuffixes M j).map (sapBitOfKey S1 (rawSuffix M)) := by
      have hsort_j : (bcrSortedSuffixes M j).Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
        (sortedSuffixList_pairwise_rawSuffix_le M).filter _
      have hnd_j : (bcrSortedSuffixes M j).Nodup := (sortedSuffixList_nodup M).filter _
      rw [hinv.sap_eq, sapArrayOfKeys_eq_map_sapBit _ hnd_j (rawSuffix M) hsort_j]
      apply List.map_congr_left
      intro q hq
      have hq_S1 : q ∈ S1 := hS1_filter_old ▸ hq |> (List.mem_filter.mp · |>.1)
      have hq_old : pOld q = true := (List.mem_filter.mp (hS1_filter_old ▸ hq)).2
      simp only [sapBitOfKey_eq, hgroup_disj_old q hq_S1 hq_old]
    have hsort_S1 : S1.Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
      (sortedSuffixList_pairwise_rawSuffix_le M).filter _
    rw [sapArrayOfKeys_eq_map_sapBit S1 hS1_nd (rawSuffix M) hsort_S1, hranks_zip_sap, hst_sap,
      ← hS1_filter_old, ← hS1_filter_new]
    exact bcrMergeAt_filter S1 hS1_nd pOld (sapBitOfKey S1 (rawSuffix M)) 0
  have hS1_redSap : (bcrStep M j st).redSap =
      (splitBySap (bcrStep M j st).bwt (bcrStep M j st).sap).flatMap reducedSapBitsOfInterval := by
    rw [hS1_bwt, hS1_sap]
    have hsort_S1 : S1.Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
      (sortedSuffixList_pairwise_rawSuffix_le M).filter _
    rw [reducedSap_eq_map_redSapBit S1 hS1_nd (rawSuffix M) (mdolChar M) hsort_S1]
    rw [bcrStep_redSap_eq]
    change bcrMergeAt 0 st.redSap ((sorted.map (·.targetRank)).zip
      (bcrSliceBitsAux (sorted.map fun it ↦ (it.groupKey, it.char))).2) =
      S1.map (redSapBitOfKey S1 (rawSuffix M) (mdolChar M))
    rw [hbits_eq]
    have hranks_zip_red :
        (sorted.map BCRInsertItem.targetRank).zip
          ((splitBySap (Sl.map (mdolChar M)) (sapArrayOfKeys (Sl.map (rawSuffix M)))).flatMap
            reducedSapBitsOfInterval) =
          Sl.map (fun q ↦ (0 + S1.idxOf q, redSapBitOfKey S1 (rawSuffix M) (mdolChar M) q)) := by
      have hsort_sl : Sl.Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
        (sortedSuffixList_pairwise_rawSuffix_le M).filter _
      have hnd_sl : Sl.Nodup := (sortedSuffixList_nodup M).filter _
      rw [reducedSap_eq_map_redSapBit Sl hnd_sl (rawSuffix M) (mdolChar M) hsort_sl]
      have hr1 : sorted.map BCRInsertItem.targetRank = Sl.map (fun q ↦ 0 + S1.idxOf q) := by
        dsimp only [Sl]
        rw [← hsorted_toPos_eq, List.map_map]
        apply List.map_congr_left
        intro it hit
        rcases hsorted_item_spec it hit with ⟨_, _, _, _, _, _, hrank, _, _, _⟩
        dsimp only [S1]
        simp [hrank]
      have hmap_bit : Sl.map (redSapBitOfKey Sl (rawSuffix M) (mdolChar M)) =
          Sl.map (redSapBitOfKey S1 (rawSuffix M) (mdolChar M)) := by
        apply List.map_congr_left
        intro q hq
        have hq_S1 : q ∈ S1 := hS1_filter_new ▸ hq |> (List.mem_filter.mp · |>.1)
        have hq_old : pOld q = false := by
          have := (List.mem_filter.mp (hS1_filter_new ▸ hq)).2
          simpa using this
        simp only [redSapBitOfKey_eq, hgroup_disj_new q hq_S1 hq_old]
      rw [hr1, hmap_bit, zip_map_eq]
    have hst_red : st.redSap =
        (bcrSortedSuffixes M j).map (redSapBitOfKey S1 (rawSuffix M) (mdolChar M)) := by
      have hsort_j : (bcrSortedSuffixes M j).Pairwise (fun a b ↦ rawSuffix M a ≤ rawSuffix M b) :=
        (sortedSuffixList_pairwise_rawSuffix_le M).filter _
      have hnd_j : (bcrSortedSuffixes M j).Nodup := (sortedSuffixList_nodup M).filter _
      rw [hinv.redSap_eq, hinv.bwt_eq, hinv.sap_eq,
        reducedSap_eq_map_redSapBit _ hnd_j (rawSuffix M) (mdolChar M) hsort_j]
      apply List.map_congr_left
      intro q hq
      have hq_S1 : q ∈ S1 := hS1_filter_old ▸ hq |> (List.mem_filter.mp · |>.1)
      have hq_old : pOld q = true := (List.mem_filter.mp (hS1_filter_old ▸ hq)).2
      simp only [redSapBitOfKey_eq, hgroup_disj_old q hq_S1 hq_old]
    rw [hranks_zip_red, hst_red, ← hS1_filter_old, ← hS1_filter_new]
    exact bcrMergeAt_filter S1 hS1_nd pOld (redSapBitOfKey S1 (rawSuffix M) (mdolChar M)) 0
  -- Active invariant at `j + 1`
  have hact_nodup : ((bcrStep M j st).active.map Prod.fst).Nodup := by
    rw [bcrStep_active_eq]
    change ((sorted.filterMap fun it ↦
        if it.keepActive then some (it.strIdx, it.targetRank) else none).map Prod.fst).Nodup
    have hsorted_nd_str : (sorted.map BCRInsertItem.strIdx).Nodup :=
      (List.mergeSort_perm items _).map BCRInsertItem.strIdx |>.nodup_iff.mpr hitems_nd_str
    have hsub : ((sorted.filterMap fun it ↦
        if it.keepActive then some (it.strIdx, it.targetRank) else none).map Prod.fst).Sublist
        (sorted.map BCRInsertItem.strIdx) := by
      clear hsorted_nd_str hsorted_nd hsorted_toPos_nd hsorted_toPos_perm hsorted_toPos_eq
        hsorted_item_spec hS1_bwt hS1_sap hS1_redSap
      induction sorted with
      | nil => simp
      | cons it tl ih =>
        simp only [List.filterMap_cons, List.map_cons]
        split_ifs
        · simp only [List.map_cons]
          exact List.Sublist.cons_cons it.strIdx ih
        · exact List.Sublist.cons it.strIdx ih
    exact hsub.nodup hsorted_nd_str
  have hact_mem : ∀ i : Fin k, (∃ r, (i, r) ∈ (bcrStep M j st).active) ↔ j + 1 < (M i).length := by
    intro i
    rw [bcrStep_active_eq]
    change (∃ r, (i, r) ∈ sorted.filterMap fun it ↦
        if it.keepActive then some (it.strIdx, it.targetRank) else none) ↔ j + 1 < (M i).length
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨r, it, hit, hsome⟩
      rcases hsorted_item_spec it hit with ⟨i', _, _, _, hstr, _, _, _, _, hkeep⟩
      by_cases hk : it.keepActive = true
      · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, _⟩
        subst hstr
        rw [hkeep, decide_eq_true_eq] at hk
        exact hk
      · simp [hk] at hsome
    · intro hlt
      have hi : j < (M i).length := by omega
      rcases (hinv.active_mem i).mpr hi with ⟨r, hir⟩
      let it0 : BCRInsertItem α k :=
        ⟨i, k + bcrCountLt ((M i)[(M i).length - (j + 1)]'(by omega)) st.bwt +
            bcrRankBefore ((M i)[(M i).length - (j + 1)]'(by omega)) st.bwt r,
          if h2 : j + 1 < (M i).length then ↑((M i)[(M i).length - (j + 2)]'(by omega)) else ⊥,
          ((M i)[(M i).length - (j + 1)]'(by omega), bcrSapIntervalId st.sap r),
          decide (j + 1 < (M i).length)⟩
      have hit0 : it0 ∈ sorted :=
        (List.mergeSort_perm items _).mem_iff.mpr ((hitems_mem it0).mpr ⟨i, r, hir, hi, rfl⟩)
      exact ⟨it0.targetRank, it0, hit0, by simp [it0, hlt]⟩
  have hact_rank : ∀ i r, (i, r) ∈ (bcrStep M j st).active →
      ∃ h : j + 1 < (M i).length,
        S1[r]? = some ⟨i, ⟨(M i).length - (j + 1), by omega⟩⟩ := by
    intro i r hir
    rw [bcrStep_active_eq] at hir
    change (i, r) ∈ sorted.filterMap (fun it ↦
        if it.keepActive then some (it.strIdx, it.targetRank) else none) at hir
    rw [List.mem_filterMap] at hir
    rcases hir with ⟨it, hit, hsome⟩
    rcases hsorted_item_spec it hit with ⟨i', _, _, hi', hstr, hpos, hrank, _, _, hkeep⟩
    by_cases hk : it.keepActive = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      subst hstr
      rw [hkeep, decide_eq_true_eq] at hk
      refine ⟨hk, ?_⟩
      rw [hrank]
      have hmem_S1 : toPos it ∈ S1 := by
        have hmem_sl : toPos it ∈ Sl := by
          dsimp only [Sl]
          rw [← hsorted_toPos_eq]
          exact List.mem_map.mpr ⟨it, hit, rfl⟩
        exact hS1_filter_new ▸ hmem_sl |> (List.mem_filter.mp · |>.1)
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem_S1), List.getElem_idxOf, hpos]
    · simp [hk] at hsome
  exact ⟨hS1_bwt, hS1_sap, hS1_redSap, hact_nodup, hact_mem, hact_rank⟩

private theorem bcrRun_inv {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    BCRInv M j (bcrRun M j) := by
  induction j with
  | zero => exact bcrInit_inv M
  | succ j ih => exact bcrStep_inv M ih

/-- At every iteration `j`, the operational BCR state `bcrBWT M j` equals the specification
`(bcrSortedSuffixes M j).map (mdolChar M)` (`Section 3.3`, `main.tex:457`). -/
theorem bcrBWT_eq_spec {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrBWT M j = (bcrSortedSuffixes M j).map (mdolChar M) :=
  (bcrRun_inv M j).bwt_eq

/-- At every iteration `j`, the operational BCR SAP-array `bcrSAP M j` equals
`sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M))` (`Section 3.3`, `main.tex:459-460`).
-/
theorem bcrSAP_eq_spec {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSAP M j = sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M)) :=
  (bcrRun_inv M j).sap_eq

/-- At every iteration `j`, the operational BCR reduced SAP-array `bcrReducedSAP M j` equals
`(bcrSapIntervals M j).flatMap reducedSapBitsOfInterval` (`Section 3.3`, `main.tex:460`). -/
theorem bcrReducedSAP_eq_spec {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrReducedSAP M j = (bcrSapIntervals M j).flatMap reducedSapBitsOfInterval :=
  (bcrRun_inv M j).redSap_eq

/-- **BCR base step (`Section 3.3`, `main.tex:457`)**: the partial BWT `BWT_0` concatenates the
symbols preceding all `$_i` in input order, coinciding with the empty-suffix SAP-interval
`sapIntervalOf M []`. -/
theorem bcr_base_zero_bwt {k : ℕ} (M : Fin k → List α) :
    bcrBWT M 0 = sapIntervalOf M [] := by
  rw [bcrBWT_eq_spec, sapIntervalOf_eq_map, suffixGroup_eq_filter, bcrSortedSuffixes_eq]
  congr 1
  apply List.filter_congr
  intro p _
  simp [List.length_eq_zero_iff]

/-- At every BCR iteration `j`, splitting `bcrBWT M j` by `bcrSAP M j` yields the filtered
SAP-intervals indexed by `bcrDistinctSuffixes M j`. -/
theorem bcrSapIntervals_eq_map {k : ℕ} (M : Fin k → List α) (j : ℕ) :
    bcrSapIntervals M j = (bcrDistinctSuffixes M j).map (bcrSapIntervalOf M j) := by
  have hsort : (bcrSortedSuffixes M j).Pairwise (fun p q ↦ rawSuffix M p ≤ rawSuffix M q) :=
    (sortedSuffixList_pairwise_rawSuffix_le M).filter _
  rw [bcrSapIntervals_eq, bcrBWT_eq_spec, bcrSAP_eq_spec, splitBySap_map]
  have hsplit := splitBySap_sapArrayOfKeys_eq_map_filter (rawSuffix M)
    (bcrSortedSuffixes M j) hsort
  have hconv : splitBySap (bcrSortedSuffixes M j)
      (sapArrayOfKeys ((bcrSortedSuffixes M j).map (rawSuffix M))) =
      (bcrDistinctSuffixes M j).map (bcrSuffixGroup M j) := by
    have hfun : bcrSuffixGroup M j =
        fun w ↦ (bcrSortedSuffixes M j).filter (fun p ↦ decide (rawSuffix M p = w)) :=
      funext fun w ↦ bcrSuffixGroup_eq M j w
    rw [bcrDistinctSuffixes_eq, hfun]
    convert hsplit
  rw [hconv, List.map_map]
  rfl

/-- Completion of the operational BCR BWT after `ℓ + 1` iterations (`Section 3.3`,
`main.tex:455`). -/
theorem bcr_complete_bwt {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrBWT M j = mdolBWT M := by
  rw [bcrBWT_eq_spec, mdolBWT_eq_map, bcr_complete_suffixes M hj]

/-- Completion of the operational BCR SAP-array after `ℓ + 1` iterations (`Section 3.3`,
`main.tex:460`). -/
theorem bcr_complete_sap {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrSAP M j = sapArray M := by
  rw [bcrSAP_eq_spec, sapArray_eq_keys, bcr_complete_suffixes M hj]

/-- Completion of the operational BCR SAP-intervals after `ℓ + 1` iterations. -/
theorem bcr_complete_sapIntervals {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrSapIntervals M j = sapIntervals M := by
  rw [sapIntervals_eq_splitBySap, bcrSapIntervals_eq, bcr_complete_bwt M hj, bcr_complete_sap M hj]

/-- Completion of the operational BCR reduced SAP-array after `ℓ + 1` iterations (`Section 3.3`,
`main.tex:460`). -/
theorem bcr_complete_reducedSap {k : ℕ} (M : Fin k → List α) {j : ℕ} (hj : maxStringLen M ≤ j) :
    bcrReducedSAP M j = reducedSapArray M := by
  rw [bcrReducedSAP_eq_spec, reducedSapArray_eq_flatMap, bcr_complete_sapIntervals M hj]

end BCRCorrectness

end Papers.arxiv_2212_01156
