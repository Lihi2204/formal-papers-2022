module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.WordAlgebra
public import Papers.arxiv_2204_03367.WordW1Bridge

import Papers.arxiv_2204_03367.Singularity
import Papers.arxiv_2204_03367.InvolutionBasics
import Mathlib.Tactic

/-!
# Valid Ascending Pair Sets and Forward Non-Complex Permutations

This module extracts the valid ascending pair-set machinery (`IsValidPairSet`, `starts`, `ends`,
`gapSet`, `dIn`, `dOut`, `pairNext`, `pairPrev`, `downIso`) and the forward construction
`ColoredDigraph.permOfPairs` mapping a valid ascending pair set `S` and gap subset `T' ⊆ gapSet S`
to a non-complex permutation of `V` (`not_isComplex_permOfPairs`, `orbitCount_permOfPairs`) for
Section 3 of Sudip Bera, *A matrix for counting paths in acyclic colored digraphs*
(`arXiv:2204.03367`), verified under standard Lean axioms.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

section NonComplexPerm

variable {V : Type*}

/-- A finite set `S` of vertex pairs is valid if every pair is strictly ascending and distinct
pairs have non-overlapping intervals (`p.2 ≤ q.1 ∨ q.2 ≤ p.1`). -/
def IsValidPairSet [LT V] [LE V] (S : Finset (V × V)) : Prop :=
  (∀ p ∈ S, p.1 < p.2) ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1)

/-- Definitional characterization of `IsValidPairSet`. -/
lemma isValidPairSet_def [LT V] [LE V] (S : Finset (V × V)) :
    IsValidPairSet S ↔
      (∀ p ∈ S, p.1 < p.2) ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) := .rfl

/-- The finset of left endpoints `{p.1 | p ∈ S}` of a pair set `S`. -/
def starts [DecidableEq V] (S : Finset (V × V)) : Finset V := S.image Prod.fst

/-- Definitional equation for `starts`. -/
lemma starts_def [DecidableEq V] (S : Finset (V × V)) : starts S = S.image Prod.fst := rfl

/-- Membership characterization for `starts`. -/
@[simp]
lemma mem_starts [DecidableEq V] {S : Finset (V × V)} {v : V} :
    v ∈ starts S ↔ ∃ w, (v, w) ∈ S := by
  rw [starts_def, Finset.mem_image]
  refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨(v, w), hw, rfl⟩⟩
  have h' : a = v := h; subst h'; exact ⟨b, hab⟩

/-- The finset of right endpoints `{p.2 | p ∈ S}` of a pair set `S`. -/
def ends [DecidableEq V] (S : Finset (V × V)) : Finset V := S.image Prod.snd

/-- Definitional equation for `ends`. -/
lemma ends_def [DecidableEq V] (S : Finset (V × V)) : ends S = S.image Prod.snd := rfl

/-- Membership characterization for `ends`. -/
@[simp]
lemma mem_ends [DecidableEq V] {S : Finset (V × V)} {w : V} :
    w ∈ ends S ↔ ∃ v, (v, w) ∈ S := by
  rw [ends_def, Finset.mem_image]
  refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨(v, w), hv, rfl⟩⟩
  have h' : b = w := h; subst h'; exact ⟨a, hab⟩

/-- The finset of gap vertices `g` strictly inside at least one pair `(p.1, p.2) ∈ S`. -/
noncomputable def gapSet [Fintype V] [LT V] (S : Finset (V × V)) : Finset V := by
  classical
  exact Finset.univ.filter fun g : V ↦ ∃ p ∈ S, p.1 < g ∧ g < p.2

/-- Membership characterization for `gapSet`. -/
lemma mem_gapSet [Fintype V] [LT V] {S : Finset (V × V)} {g : V} :
    g ∈ gapSet S ↔ ∃ p ∈ S, p.1 < g ∧ g < p.2 := by
  classical
  simp [gapSet]

/-- The target set `(starts S \ ends S) ∪ T'` receiving downward steps of `permOfPairs`. -/
def dIn [DecidableEq V] (S : Finset (V × V)) (T' : Finset V) : Finset V := (starts S \ ends S) ∪ T'

/-- The domain `(ends S \ starts S) ∪ T'` of downward steps of `permOfPairs`. -/
def dOut [DecidableEq V] (S : Finset (V × V)) (T' : Finset V) : Finset V := (ends S \ starts S) ∪ T'

/-- Definitional equation for `dIn`. -/
lemma dIn_def [DecidableEq V] (S : Finset (V × V)) (T' : Finset V) :
    dIn S T' = (starts S \ ends S) ∪ T' := rfl

/-- Definitional equation for `dOut`. -/
lemma dOut_def [DecidableEq V] (S : Finset (V × V)) (T' : Finset V) :
    dOut S T' = (ends S \ starts S) ∪ T' := rfl

/-- Membership characterization for `dIn`. -/
@[simp]
lemma mem_dIn [DecidableEq V] {S : Finset (V × V)} {T' : Finset V} {v : V} :
    v ∈ dIn S T' ↔ (v ∈ starts S ∧ v ∉ ends S) ∨ v ∈ T' := by
  simp only [dIn_def, Finset.mem_union, Finset.mem_sdiff]

/-- Membership characterization for `dOut`. -/
@[simp]
lemma mem_dOut [DecidableEq V] {S : Finset (V × V)} {T' : Finset V} {v : V} :
    v ∈ dOut S T' ↔ (v ∈ ends S ∧ v ∉ starts S) ∨ v ∈ T' := by
  simp only [dOut_def, Finset.mem_union, Finset.mem_sdiff]

private lemma fst_injOn_of_valid [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S) :
    Set.InjOn Prod.fst (S : Set (V × V)) := fun p hp q hq hpq ↦ by
  by_contra hne; rcases hS.2 p hp q hq hne with h | h
  · exact (lt_of_lt_of_le (hS.1 p hp) h).ne hpq
  · exact (lt_of_lt_of_le (hS.1 q hq) h).ne hpq.symm

private lemma snd_injOn_of_valid [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S) :
    Set.InjOn Prod.snd (S : Set (V × V)) := fun p hp q hq hpq ↦ by
  by_contra hne; rcases hS.2 p hp q hq hne with h | h
  · exact (lt_of_le_of_lt h (hS.1 q hq)).ne hpq
  · exact (lt_of_le_of_lt h (hS.1 p hp)).ne hpq.symm

/-- Left endpoints `starts S` are disjoint from the interior gap set `gapSet S`. -/
lemma disjoint_starts_gapSet [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    (hS : IsValidPairSet S) : Disjoint (starts S) (gapSet S) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [starts_def, Finset.mem_image] at hx1; obtain ⟨q, hq, rfl⟩ := hx1
  obtain ⟨p, hp, hp1, hp2⟩ := mem_gapSet.mp hx2
  rcases hS.2 p hp q hq (fun heq ↦ by subst heq; exact lt_irrefl _ hp1) with h | h
  · exact lt_irrefl _ (hp2.trans_le h)
  · exact lt_irrefl _ ((hS.1 q hq).trans (h.trans_lt hp1))

/-- Right endpoints `ends S` are disjoint from the interior gap set `gapSet S`. -/
lemma disjoint_ends_gapSet [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    (hS : IsValidPairSet S) : Disjoint (ends S) (gapSet S) := by
  rw [Finset.disjoint_left]; intro y hy1 hy2
  rw [ends_def, Finset.mem_image] at hy1; obtain ⟨q, hq, rfl⟩ := hy1
  obtain ⟨p, hp, hp1, hp2⟩ := mem_gapSet.mp hy2
  rcases hS.2 p hp q hq (fun heq ↦ by subst heq; exact lt_irrefl _ hp2) with h | h
  · exact lt_irrefl _ ((h.trans_lt (hS.1 q hq)).trans hp2)
  · exact lt_irrefl _ (hp1.trans_le h)

/-- For a valid ascending pair set `S`, `starts S` has the same cardinality as `S`. -/
lemma card_starts_eq [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S) :
    (starts S).card = S.card := Finset.card_image_of_injOn (fst_injOn_of_valid hS)

/-- For a valid ascending pair set `S`, `ends S` has the same cardinality as `S`. -/
lemma card_ends_eq [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S) :
    (ends S).card = S.card := Finset.card_image_of_injOn (snd_injOn_of_valid hS)

private lemma card_dOut_eq_card_dIn [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    (dOut S T').card = (dIn S T').card := by
  have h1 := Finset.card_sdiff_add_card_inter (starts S) (ends S)
  have h2 := Finset.card_sdiff_add_card_inter (ends S) (starts S)
  rw [Finset.inter_comm] at h2; have hs := card_starts_eq hS; have he := card_ends_eq hS
  have hd1 : Disjoint (starts S \ ends S) T' :=
    (disjoint_starts_gapSet hS).mono Finset.sdiff_subset hT'
  have hd2 : Disjoint (ends S \ starts S) T' :=
    (disjoint_ends_gapSet hS).mono Finset.sdiff_subset hT'
  rw [dOut_def, dIn_def, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  omega

/-- Choose the unique successor `w` with `(v, w) ∈ S` if one exists, or `v` otherwise. -/
noncomputable def pairNext (S : Finset (V × V)) (v : V) : V := by
  classical
  exact if h : ∃ w : V, (v, w) ∈ S then h.choose else v

/-- Choose the unique predecessor `v` with `(v, w) ∈ S` if one exists, or `w` otherwise. -/
noncomputable def pairPrev (S : Finset (V × V)) (w : V) : V := by
  classical
  exact if h : ∃ v : V, (v, w) ∈ S then h.choose else w

/-- If `(v, w) ∈ S` for a valid pair set `S`, then `pairNext S v = w`. -/
lemma pairNext_spec [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S)
    {v w : V} (h : (v, w) ∈ S) : pairNext S v = w := by
  classical
  have hex : ∃ w' : V, (v, w') ∈ S := ⟨w, h⟩
  have hval : pairNext S v = hex.choose := by simp [pairNext, hex]
  rw [hval]; exact congrArg Prod.snd (fst_injOn_of_valid hS hex.choose_spec h rfl)

/-- If `(v, w) ∈ S` for a valid pair set `S`, then `pairPrev S w = v`. -/
lemma pairPrev_spec [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S)
    {v w : V} (h : (v, w) ∈ S) : pairPrev S w = v := by
  classical
  have hex : ∃ v' : V, (v', w) ∈ S := ⟨v, h⟩
  have hval : pairPrev S w = hex.choose := by simp [pairPrev, hex]
  rw [hval]; exact congrArg Prod.fst (snd_injOn_of_valid hS hex.choose_spec h rfl)

/-- Any `v ∈ starts S` satisfies `(v, pairNext S v) ∈ S`. -/
lemma mem_starts_pairNext [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S)
    {v : V} (hv : v ∈ starts S) : (v, pairNext S v) ∈ S := by
  rw [starts_def, Finset.mem_image] at hv; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hv
  rwa [pairNext_spec hS hab]

/-- Any `w ∈ ends S` satisfies `(pairPrev S w, w) ∈ S`. -/
lemma mem_ends_pairPrev [LinearOrder V] {S : Finset (V × V)} (hS : IsValidPairSet S)
    {w : V} (hw : w ∈ ends S) : (pairPrev S w, w) ∈ S := by
  rw [ends_def, Finset.mem_image] at hw; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hw
  rwa [pairPrev_spec hS hab]

/-- The unique order isomorphism between the downward domain `dOut S T'` and target `dIn S T'`.
-/
noncomputable def downIso [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    dOut S T' ≃o dIn S T' :=
  (Finset.orderIsoOfFin (dOut S T') rfl).symm.trans
    (Finset.orderIsoOfFin (dIn S T') (by
      have h1 := Finset.card_sdiff_add_card_inter (starts S) (ends S)
      have h2 := Finset.card_sdiff_add_card_inter (ends S) (starts S)
      rw [Finset.inter_comm] at h2; have hs := card_starts_eq hS; have he := card_ends_eq hS
      have hd1 : Disjoint (starts S \ ends S) T' :=
        (disjoint_starts_gapSet hS).mono Finset.sdiff_subset hT'
      have hd2 : Disjoint (ends S \ starts S) T' :=
        (disjoint_ends_gapSet hS).mono Finset.sdiff_subset hT'
      rw [dOut_def, dIn_def, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      omega))

/-- `starts S` and `dOut S T'` are disjoint whenever `T' ⊆ gapSet S`. -/
lemma disjoint_starts_dOut [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    Disjoint (starts S) (dOut S T') := by
  rw [dOut_def]
  exact Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right, (disjoint_starts_gapSet hS).mono_right hT'⟩

/-- `ends S` and `dIn S T'` are disjoint whenever `T' ⊆ gapSet S`. -/
lemma disjoint_ends_dIn [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    Disjoint (ends S) (dIn S T') := by
  rw [dIn_def]
  exact Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right, (disjoint_ends_gapSet hS).mono_right hT'⟩

/-- Construct the unique non-complex permutation associated to a valid ascending pair set `S` and
gap subset `T' ⊆ gapSet S`. -/
noncomputable def permOfPairs [Fintype V] [LinearOrder V] (S : Finset (V × V))
    (T' : Finset V) (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) : Equiv.Perm V :=
  let iso := downIso hS hT'
  { toFun := fun v ↦
      if v ∈ starts S then pairNext S v
      else if hv : v ∈ dOut S T' then (iso ⟨v, hv⟩).1 else v
    invFun := fun w ↦
      if w ∈ ends S then pairPrev S w
      else if hw : w ∈ dIn S T' then (iso.symm ⟨w, hw⟩).1 else w
    left_inv := fun v ↦ by
      by_cases hvs : v ∈ starts S
      · have hp := mem_starts_pairNext hS hvs
        have hpe : pairNext S v ∈ ends S := mem_ends.mpr ⟨v, hp⟩
        simp only [hvs, ↓reduceIte, hpe, pairPrev_spec hS hp]
      · by_cases hvo : v ∈ dOut S T'
        · have hw_in := (iso ⟨v, hvo⟩).2
          have hne := Finset.disjoint_right.mp (disjoint_ends_dIn hS hT') hw_in
          simp only [hvs, ↓reduceIte, hvo, ↓reduceDIte, hne, hw_in]
          exact congrArg Subtype.val (iso.symm_apply_apply _)
        · have hve : v ∉ ends S := fun h ↦ hvo (mem_dOut.mpr (Or.inl ⟨h, hvs⟩))
          have hvi : v ∉ dIn S T' := by
            simp only [mem_dIn, not_or, not_and]
            exact ⟨fun h ↦ (hvs h).elim, fun h ↦ hvo (mem_dOut.mpr (Or.inr h))⟩
          simp only [hvs, ↓reduceIte, hvo, ↓reduceDIte, hve, hvi]
    right_inv := fun w ↦ by
      by_cases hwe : w ∈ ends S
      · have hp := mem_ends_pairPrev hS hwe
        have hps : pairPrev S w ∈ starts S := mem_starts.mpr ⟨w, hp⟩
        simp only [hwe, ↓reduceIte, hps, pairNext_spec hS hp]
      · by_cases hwi : w ∈ dIn S T'
        · have hv_out := (iso.symm ⟨w, hwi⟩).2
          have hns := Finset.disjoint_right.mp (disjoint_starts_dOut hS hT') hv_out
          simp only [hwe, ↓reduceIte, hwi, ↓reduceDIte, hns, hv_out]
          exact congrArg Subtype.val (iso.apply_symm_apply _)
        · have hws : w ∉ starts S := fun h ↦ hwi (mem_dIn.mpr (Or.inl ⟨h, hwe⟩))
          have hwo : w ∉ dOut S T' := by
            simp only [mem_dOut, not_or, not_and]
            exact ⟨fun h ↦ (hwe h).elim, fun h ↦ hwi (mem_dIn.mpr (Or.inr h))⟩
          simp only [hwe, ↓reduceIte, hwi, ↓reduceDIte, hws, hwo] }

/-- Evaluation of `permOfPairs` on a left endpoint `v ∈ starts S`. -/
lemma permOfPairs_apply_of_mem_starts [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {v : V}
    (hv : v ∈ starts S) : permOfPairs S T' hS hT' v = pairNext S v := by
  simp only [permOfPairs, Equiv.coe_fn_mk, hv, ↓reduceIte]

/-- Evaluation of `permOfPairs` on a downward-domain vertex `v ∈ dOut S T'`. -/
lemma permOfPairs_apply_of_mem_dOut [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {v : V}
    (hv : v ∈ dOut S T') : permOfPairs S T' hS hT' v = (downIso hS hT' ⟨v, hv⟩).1 := by
  have hns : v ∉ starts S := Finset.disjoint_right.mp (disjoint_starts_dOut hS hT') hv
  simp only [permOfPairs, Equiv.coe_fn_mk, hns, ↓reduceIte, hv, ↓reduceDIte]

/-- Evaluation of `permOfPairs` on a fixed vertex `v ∉ starts S`, `v ∉ dOut S T'`. -/
lemma permOfPairs_apply_of_notMem [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {v : V}
    (hvs : v ∉ starts S) (hvo : v ∉ dOut S T') : permOfPairs S T' hS hT' v = v := by
  simp only [permOfPairs, Equiv.coe_fn_mk, hvs, ↓reduceIte, hvo, ↓reduceDIte]

/-- An order isomorphism `e : A ≃o B` preserves the count of predecessors below `v ∈ A`. -/
lemma card_filter_lt_orderIso [LinearOrder V] {A B : Finset V} (e : A ≃o B)
    {v : V} (hv : v ∈ A) :
    (A.filter (· < v)).card = (B.filter (· < (e ⟨v, hv⟩).1)).card := by
  refine Finset.card_bij (fun a ha ↦ (e ⟨a, (Finset.mem_filter.mp ha).1⟩).1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨(e ⟨a, ha.1⟩).2, e.lt_iff_lt.mpr ha.2⟩
  · intro _ _ _ _ h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨(e.symm ⟨b, hb.1⟩).1, Finset.mem_filter.mpr ⟨(e.symm ⟨b, hb.1⟩).2, ?_⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨b, hb.1⟩)⟩
    change e.symm ⟨b, hb.1⟩ < ⟨v, hv⟩
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    exact hb.2

/-- Every vertex `v ∈ dOut S T'` moves strictly downward under `permOfPairs S T' hS hT'`. -/
lemma permOfPairs_apply_mem_dOut_lt [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {v : V}
    (hv : v ∈ dOut S T') : permOfPairs S T' hS hT' v < v := by
  rw [permOfPairs_apply_of_mem_dOut hS hT' hv]
  have hcard_eq := card_filter_lt_orderIso (downIso hS hT') hv
  have hlt_card : ((dOut S T').filter (· < v)).card < ((dIn S T').filter (· < v)).card := by
    have hd1 : Disjoint (starts S \ ends S) T' :=
      (disjoint_starts_gapSet hS).mono Finset.sdiff_subset hT'
    have hd2 : Disjoint (ends S \ starts S) T' :=
      (disjoint_ends_gapSet hS).mono Finset.sdiff_subset hT'
    have hIn : ((dIn S T').filter (· < v)).card =
        ((starts S \ ends S).filter (· < v)).card + (T'.filter (· < v)).card := by
      rw [dIn_def, Finset.filter_union, Finset.card_union_of_disjoint
        (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hOut : ((dOut S T').filter (· < v)).card =
        ((ends S \ starts S).filter (· < v)).card + (T'.filter (· < v)).card := by
      rw [dOut_def, Finset.filter_union, Finset.card_union_of_disjoint
        (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h1 := Finset.card_sdiff_add_card_inter ((starts S).filter (· < v))
      ((ends S).filter (· < v))
    have h2 := Finset.card_sdiff_add_card_inter ((ends S).filter (· < v))
      ((starts S).filter (· < v))
    rw [Finset.inter_comm] at h2
    have hfs1 : (starts S \ ends S).filter (· < v) =
        (starts S).filter (· < v) \ (ends S).filter (· < v) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hfs2 : (ends S \ starts S).filter (· < v) =
        (ends S).filter (· < v) \ (starts S).filter (· < v) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hcs : ((starts S).filter (· < v)).card = (S.filter (fun p ↦ p.1 < v)).card :=
      Finset.card_bij (fun x _ ↦ (x, pairNext S x))
        (fun _ hx ↦ by rw [Finset.mem_filter] at hx ⊢; exact ⟨mem_starts_pairNext hS hx.1, hx.2⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.fst h)
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact ⟨p.1, Finset.mem_filter.mpr ⟨mem_starts.mpr ⟨p.2, hp.1⟩, hp.2⟩,
            Prod.ext rfl (pairNext_spec hS hp.1)⟩)
    have hce : ((ends S).filter (· < v)).card = (S.filter (fun p ↦ p.2 < v)).card :=
      Finset.card_bij (fun w _ ↦ (pairPrev S w, w))
        (fun _ hw ↦ by rw [Finset.mem_filter] at hw ⊢; exact ⟨mem_ends_pairPrev hS hw.1, hw.2⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.snd h)
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact ⟨p.2, Finset.mem_filter.mpr ⟨mem_ends.mpr ⟨p.1, hp.1⟩, hp.2⟩,
            Prod.ext (pairPrev_spec hS hp.1) rfl⟩)
    have hsub : S.filter (fun p ↦ p.2 < v) ⊂ S.filter (fun p ↦ p.1 < v) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ by
          rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, (hS.1 p hp.1).trans hp.2⟩,
        fun heq ↦ by
          have hex : ∃ p ∈ S, p.1 < v ∧ ¬ p.2 < v := by
            rcases mem_dOut.mp hv with ⟨hv_e, _⟩ | hv_T
            · obtain ⟨u, hu⟩ := mem_ends.mp hv_e; exact ⟨(u, v), hu, hS.1 _ hu, lt_irrefl _⟩
            · obtain ⟨p, hp, h1p, h2p⟩ := mem_gapSet.mp (hT' hv_T); exact ⟨p, hp, h1p, h2p.not_gt⟩
          obtain ⟨p, hp, hp1, hp2⟩ := hex
          have hmem : p ∈ S.filter (fun q ↦ q.1 < v) := Finset.mem_filter.mpr ⟨hp, hp1⟩
          rw [← heq, Finset.mem_filter] at hmem; exact hp2 hmem.2⟩
    have hlt := Finset.card_lt_card hsub
    rw [hIn, hOut, hfs1, hfs2]
    omega
  by_contra hle
  have hle_card := Finset.card_le_card (fun z hz ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans_le (not_lt.mp hle)⟩ :
    (dIn S T').filter (· < v) ⊆ (dIn S T').filter (· < (downIso hS hT' ⟨v, hv⟩).1))
  omega

/-- Ascending-step characterization: `v < permOfPairs S T' hS hT' v ↔ v ∈ starts S`. -/
lemma permOfPairs_lt_iff [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) (v : V) :
    v < permOfPairs S T' hS hT' v ↔ v ∈ starts S := by
  by_cases hvs : v ∈ starts S
  · rw [permOfPairs_apply_of_mem_starts hS hT' hvs]
    exact ⟨fun _ ↦ hvs, fun _ ↦ hS.1 _ (mem_starts_pairNext hS hvs)⟩
  · by_cases hvo : v ∈ dOut S T'
    · exact ⟨fun h ↦ absurd h (permOfPairs_apply_mem_dOut_lt hS hT' hvo).not_gt,
        fun h ↦ absurd h hvs⟩
    · rw [permOfPairs_apply_of_notMem hS hT' hvs hvo]
      exact ⟨fun h ↦ absurd h (lt_irrefl v), fun h ↦ absurd h hvs⟩

/-- Descending-step characterization: `permOfPairs S T' hS hT' v < v ↔ v ∈ dOut S T'`. -/
lemma lt_permOfPairs_iff [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) (v : V) :
    permOfPairs S T' hS hT' v < v ↔ v ∈ dOut S T' := by
  by_cases hvs : v ∈ starts S
  · rw [permOfPairs_apply_of_mem_starts hS hT' hvs]
    exact ⟨fun h ↦ absurd h (hS.1 _ (mem_starts_pairNext hS hvs)).not_gt,
      fun h ↦ absurd h (Finset.disjoint_left.mp (disjoint_starts_dOut hS hT') hvs)⟩
  · by_cases hvo : v ∈ dOut S T'
    · exact ⟨fun _ ↦ hvo, fun _ ↦ permOfPairs_apply_mem_dOut_lt hS hT' hvo⟩
    · rw [permOfPairs_apply_of_notMem hS hT' hvs hvo]
      exact ⟨fun h ↦ absurd h (lt_irrefl v), fun h ↦ absurd h hvo⟩

/-- Predicate stating that some pair `p ∈ S` straddles `z` on the left (`p.1 < z ≤ p.2`). -/
def HasStraddleLeft [LT V] [LE V] (S : Finset (V × V)) (z : V) : Prop :=
  ∃ p ∈ S, p.1 < z ∧ z ≤ p.2

/-- Definitional characterization of `HasStraddleLeft`. -/
lemma hasStraddleLeft_def [LT V] [LE V] (S : Finset (V × V)) (z : V) :
    HasStraddleLeft S z ↔ ∃ p ∈ S, p.1 < z ∧ z ≤ p.2 := .rfl

/-- Predicate stating that some pair `p ∈ S` straddles `z` on the right (`p.1 ≤ z < p.2`). -/
def HasStraddleRight [LT V] [LE V] (S : Finset (V × V)) (z : V) : Prop :=
  ∃ p ∈ S, p.1 ≤ z ∧ z < p.2

/-- Definitional characterization of `HasStraddleRight`. -/
lemma hasStraddleRight_def [LT V] [LE V] (S : Finset (V × V)) (z : V) :
    HasStraddleRight S z ↔ ∃ p ∈ S, p.1 ≤ z ∧ z < p.2 := .rfl

/-- No pair in `S` straddles an unclosed left endpoint `z ∈ starts S \ ends S` on the left. -/
lemma not_hasStraddleLeft [LinearOrder V] {S : Finset (V × V)}
    (hS : IsValidPairSet S) {z : V} (hz : z ∈ starts S \ ends S) : ¬ HasStraddleLeft S z := by
  rintro ⟨p, hp, hp1, hp2⟩
  rw [Finset.mem_sdiff] at hz
  have hlt : z < p.2 := lt_of_le_of_ne hp2 fun h ↦ hz.2 (mem_ends.mpr ⟨p.1, by rw [h]; exact hp⟩)
  have hq := mem_starts_pairNext hS hz.1
  rcases hS.2 p hp (z, pairNext S z) hq (fun h ↦ hp1.ne (congrArg Prod.fst h)) with h | h
  · exact hlt.not_ge h
  · exact lt_irrefl _ (hp1.trans ((hS.1 _ hq).trans_le h))

/-- No pair in `S` straddles an unclosed right endpoint `z ∈ ends S \ starts S` on the right. -/
lemma not_hasStraddleRight [LinearOrder V] {S : Finset (V × V)}
    (hS : IsValidPairSet S) {z : V} (hz : z ∈ ends S \ starts S) : ¬ HasStraddleRight S z := by
  rintro ⟨p, hp, hp1, hp2⟩
  rw [Finset.mem_sdiff] at hz
  have hlt : p.1 < z :=
    lt_of_le_of_ne hp1 fun h ↦ hz.2 (mem_starts.mpr ⟨p.2, by rw [← h]; exact hp⟩)
  have hq := mem_ends_pairPrev hS hz.1
  rcases hS.2 p hp (pairPrev S z, z) hq (fun h ↦ hp2.ne (congrArg Prod.snd h).symm) with h | h
  · exact lt_irrefl _ ((h.trans_lt (hS.1 _ hq)).trans hp2)
  · exact hlt.not_ge h

/-- If no pair in `S` straddles `z` on the left, `permOfPairs S T' hS hT'` preserves `{< z}`. -/
lemma permOfPairs_lt_of_lt [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {z : V}
    (hnot : ¬ HasStraddleLeft S z) {x : V} (hx : x < z) : permOfPairs S T' hS hT' x < z := by
  by_cases hxs : x ∈ starts S
  · by_contra hge
    exact hnot ⟨(x, pairNext S x), mem_starts_pairNext hS hxs, hx,
      by rw [← permOfPairs_apply_of_mem_starts hS hT' hxs]; exact not_lt.mp hge⟩
  · by_cases hxo : x ∈ dOut S T'
    · exact (permOfPairs_apply_mem_dOut_lt hS hT' hxo).trans hx
    · rwa [permOfPairs_apply_of_notMem hS hT' hxs hxo]

/-- If no pair in `S` straddles `z` on the right, `permOfPairs S T' hS hT'` preserves `{≤ z}`. -/
lemma permOfPairs_le_of_le [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {z : V}
    (hnot : ¬ HasStraddleRight S z) {x : V} (hx : x ≤ z) : permOfPairs S T' hS hT' x ≤ z := by
  by_cases hxs : x ∈ starts S
  · by_contra hgt
    exact hnot ⟨(x, pairNext S x), mem_starts_pairNext hS hxs, hx,
      by rw [← permOfPairs_apply_of_mem_starts hS hT' hxs]; exact not_le.mp hgt⟩
  · by_cases hxo : x ∈ dOut S T'
    · exact (permOfPairs_apply_mem_dOut_lt hS hT' hxo).le.trans hx
    · rwa [permOfPairs_apply_of_notMem hS hT' hxs hxo]

/-- If no pair in `S` straddles `z` on the left, `permOfPairs S T' hS hT'` preserves `{z ≤}`. -/
lemma le_permOfPairs_of_le [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {z : V}
    (hnot : ¬ HasStraddleLeft S z) {x : V} (hx : z ≤ x) : z ≤ permOfPairs S T' hS hT' x := by
  let σ := permOfPairs S T' hS hT'
  let A := Finset.univ.filter (· < z)
  have himg : A.image σ = A := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        permOfPairs_lt_of_lt hS hT' hnot (Finset.mem_filter.mp hu).2⟩)
    (by rw [Finset.card_image_of_injective _ σ.injective])
  by_contra hlt
  have hmem : σ x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
  rw [← himg, Finset.mem_image] at hmem; obtain ⟨u, hu, hu_eq⟩ := hmem
  have hux : u = x := σ.injective hu_eq; rw [hux] at hu
  exact (Finset.mem_filter.mp hu).2.not_ge hx

private lemma exists_startDiff [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    ∀ n : ℕ, ∀ v ∈ starts S, (Finset.univ.filter (· < v)).card ≤ n →
      ∃ a ∈ starts S \ ends S, a ≤ v ∧ (permOfPairs S T' hS hT').SameCycle a v ∧
        (∀ z, a < z → z ≤ v → HasStraddleLeft S z) ∧
        (∀ z, a ≤ z → z < v → HasStraddleRight S z)
  | 0, v, hv, hcard => by
    by_cases hve : v ∈ ends S
    · have hp := mem_ends_pairPrev hS hve
      have hpos : 0 < (Finset.univ.filter (· < v)).card :=
        Finset.card_pos.mpr ⟨pairPrev S v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1 _ hp⟩⟩
      omega
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hve⟩, le_rfl, .rfl,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_le h2)).elim,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_lt h2)).elim⟩
  | m + 1, v, hv, hcard => by
    by_cases hve : v ∈ ends S
    · have hp := mem_ends_pairPrev hS hve; let u := pairPrev S v
      have huv : u < v := hS.1 _ hp; have hus : u ∈ starts S := mem_starts.mpr ⟨v, hp⟩
      have hsub : Finset.univ.filter (· < u) ⊂ Finset.univ.filter (· < v) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans huv⟩,
           fun heq ↦ by
             have hmem : u ∈ Finset.univ.filter (· < v) :=
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
             rw [← heq, Finset.mem_filter] at hmem; exact lt_irrefl u hmem.2⟩
      have hlt_card : (Finset.univ.filter (· < u)).card < m + 1 :=
        (Finset.card_lt_card hsub).trans_le hcard
      obtain ⟨a, ha, hau, hsame, hL, hR⟩ :=
        exists_startDiff hS hT' m u hus (Nat.lt_succ_iff.mp hlt_card)
      have hσu : permOfPairs S T' hS hT' u = v := by
        rw [permOfPairs_apply_of_mem_starts hS hT' hus, pairNext_spec hS hp]
      refine ⟨a, ha, hau.trans huv.le, hsame.trans ⟨1, by rw [zpow_one]; exact hσu⟩,
        fun z h1 h2 ↦ (le_or_gt z u).elim (hL z h1) fun h ↦ ⟨(u, v), hp, h, h2⟩,
        fun z h1 h2 ↦ (lt_or_ge z u).elim (hR z h1) fun h ↦ ⟨(u, v), hp, h, h2⟩⟩
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hve⟩, le_rfl, .rfl,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_le h2)).elim,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_lt h2)).elim⟩

private lemma exists_endDiff [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    ∀ n : ℕ, ∀ v ∈ ends S, (Finset.univ.filter (v < ·)).card ≤ n →
      ∃ b ∈ ends S \ starts S, v ≤ b ∧ (permOfPairs S T' hS hT').SameCycle v b ∧
        (∀ z, v < z → z ≤ b → HasStraddleLeft S z) ∧
        (∀ z, v ≤ z → z < b → HasStraddleRight S z)
  | 0, v, hv, hcard => by
    by_cases hvs : v ∈ starts S
    · have hp := mem_starts_pairNext hS hvs
      have hpos : 0 < (Finset.univ.filter (v < ·)).card :=
        Finset.card_pos.mpr ⟨pairNext S v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1 _ hp⟩⟩
      omega
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvs⟩, le_rfl, .rfl,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_le h2)).elim,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_lt h2)).elim⟩
  | m + 1, v, hv, hcard => by
    by_cases hvs : v ∈ starts S
    · have hp := mem_starts_pairNext hS hvs; let w := pairNext S v
      have hvw : v < w := hS.1 _ hp; have hwe : w ∈ ends S := mem_ends.mpr ⟨v, hp⟩
      have hsub : Finset.univ.filter (w < ·) ⊂ Finset.univ.filter (v < ·) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hvw.trans (Finset.mem_filter.mp hy).2⟩,
           fun heq ↦ by
             have hmem : w ∈ Finset.univ.filter (v < ·) :=
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
             rw [← heq, Finset.mem_filter] at hmem; exact lt_irrefl w hmem.2⟩
      have hlt_card : (Finset.univ.filter (w < ·)).card < m + 1 :=
        (Finset.card_lt_card hsub).trans_le hcard
      obtain ⟨b, hb, hwb, hsame, hL, hR⟩ :=
        exists_endDiff hS hT' m w hwe (Nat.lt_succ_iff.mp hlt_card)
      have hσv : permOfPairs S T' hS hT' v = w := permOfPairs_apply_of_mem_starts hS hT' hvs
      refine ⟨b, hb, hvw.le.trans hwb,
        Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one]; exact hσv⟩ hsame,
        fun z h1 h2 ↦ (lt_or_ge w z).elim (fun h ↦ hL z h h2) fun h ↦ ⟨(v, w), hp, h1, h⟩,
        fun z h1 h2 ↦ (le_or_gt w z).elim (fun h ↦ hR z h h2) fun h ↦ ⟨(v, w), hp, h1, h⟩⟩
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvs⟩, le_rfl, .rfl,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_le h2)).elim,
        fun _ h1 h2 ↦ (lt_irrefl _ (h1.trans_lt h2)).elim⟩

private lemma exists_block_of_mem_pair [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) {p : V × V} (hp : p ∈ S) :
    ∃ a ∈ starts S \ ends S, ∃ b ∈ ends S \ starts S,
      a ≤ p.1 ∧ p.2 ≤ b ∧ (permOfPairs S T' hS hT').SameCycle a p.1 ∧
      (permOfPairs S T' hS hT').SameCycle p.1 b ∧
      (∀ z, a < z → z ≤ b → HasStraddleLeft S z) ∧
      (∀ z, a ≤ z → z < b → HasStraddleRight S z) := by
  have hp1s : p.1 ∈ starts S := mem_starts.mpr ⟨p.2, hp⟩
  have hp2e : p.2 ∈ ends S := mem_ends.mpr ⟨p.1, hp⟩
  obtain ⟨a, ha, hap1, hsa, hLa, hRa⟩ := exists_startDiff hS hT' _ p.1 hp1s le_rfl
  obtain ⟨b, hb, hp2b, hsb, hLb, hRb⟩ := exists_endDiff hS hT' _ p.2 hp2e le_rfl
  have hσp : permOfPairs S T' hS hT' p.1 = p.2 := by
    rw [permOfPairs_apply_of_mem_starts hS hT' hp1s, pairNext_spec hS hp]
  refine ⟨a, ha, b, hb, hap1, hp2b, hsa,
    Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one]; exact hσp⟩ hsb,
    fun z h1 h2 ↦ ?_, fun z h1 h2 ↦ ?_⟩
  · rcases le_or_gt z p.1 with h | h; · exact hLa z h1 h
    · exact (le_or_gt z p.2).elim (fun h' ↦ ⟨p, hp, h, h'⟩) fun h' ↦ hLb z h' h2
  · rcases lt_or_ge z p.1 with h | h; · exact hRa z h1 h
    · exact (lt_or_ge z p.2).elim (fun h' ↦ ⟨p, hp, h, h'⟩) fun h' ↦ hRb z h' h2

private lemma exists_block_of_mem_moved [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S)
    {v : V} (hv : v ∈ starts S ∪ ends S ∪ T') :
    ∃ a ∈ starts S \ ends S, ∃ b ∈ ends S \ starts S,
      a ≤ v ∧ v ≤ b ∧ (permOfPairs S T' hS hT').SameCycle a v ∧
      (∀ z, a < z → z ≤ b → HasStraddleLeft S z) ∧
      (∀ z, a ≤ z → z < b → HasStraddleRight S z) := by
  let σ := permOfPairs S T' hS hT'
  have hfrom : ∀ {p : V × V} (hp : p ∈ S) {w : V},
      (w = p.1 ∨ w = p.2 ∨ (w ∈ T' ∧ p.1 < w ∧ w < p.2)) →
      ∃ a ∈ starts S \ ends S, ∃ b ∈ ends S \ starts S, a ≤ w ∧ w ≤ b ∧ σ.SameCycle a w ∧
        (∀ z, a < z → z ≤ b → HasStraddleLeft S z) ∧
        (∀ z, a ≤ z → z < b → HasStraddleRight S z) := by
    intro p hp w hw
    obtain ⟨a, ha, b, hb, hap1, hp2b, hsa, hsb, hL, hR⟩ := exists_block_of_mem_pair hS hT' hp
    rcases hw with rfl | rfl | ⟨hwT, h1w, h2w⟩
    · exact ⟨a, ha, b, hb, hap1, (hS.1 p hp).le.trans hp2b, hsa, hL, hR⟩
    · have hσp : σ p.1 = p.2 := by
        rw [permOfPairs_apply_of_mem_starts hS hT' (mem_starts.mpr ⟨p.2, hp⟩), pairNext_spec hS hp]
      exact ⟨a, ha, b, hb, hap1.trans (hS.1 p hp).le, hp2b,
        hsa.trans ⟨1, by rw [zpow_one]; exact hσp⟩, hL, hR⟩
    · let K := (dIn S T').filter fun y ↦ a ≤ y ∧ y ≤ b
      have hK_same : ∀ y ∈ K, σ.SameCycle a y := by
        by_contra hnot; push Not at hnot
        let bad := K.filter fun y ↦ ¬ σ.SameCycle a y
        have hbad_ne : bad.Nonempty := let ⟨y, h1, h2⟩ := hnot; ⟨y, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
        let y := bad.min' hbad_ne
        have hy_mem := Finset.min'_mem bad hbad_ne
        have hy_K := (Finset.mem_filter.mp hy_mem).1; have hy_not := (Finset.mem_filter.mp hy_mem).2
        have hy_in := (Finset.mem_filter.mp hy_K).1; have hy_b := (Finset.mem_filter.mp hy_K).2
        have hya : y ≠ a := fun h ↦ hy_not (h ▸ .rfl)
        have hy_T : y ∈ T' := (Finset.mem_union.mp hy_in).elim
          (fun h ↦
            (not_hasStraddleLeft hS h (hL y (lt_of_le_of_ne hy_b.1 hya.symm) hy_b.2)).elim)
          id
        have hy_out : y ∈ dOut S T' := Finset.mem_union_right _ hy_T
        have hσy_in : σ y ∈ dIn S T' := by
          change permOfPairs S T' hS hT' y ∈ dIn S T'
          rw [permOfPairs_apply_of_mem_dOut hS hT' hy_out]; exact (downIso hS hT' ⟨y, hy_out⟩).2
        have hσy_K : σ y ∈ K := Finset.mem_filter.mpr ⟨hσy_in,
          le_permOfPairs_of_le hS hT' (not_hasStraddleLeft hS ha) hy_b.1,
          permOfPairs_le_of_le hS hT' (not_hasStraddleRight hS hb) hy_b.2⟩
        have hσy_bad : σ y ∈ bad := Finset.mem_filter.mpr ⟨hσy_K,
          fun h ↦ hy_not (h.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl).symm)⟩
        exact (permOfPairs_apply_mem_dOut_lt hS hT' hy_out).not_ge (Finset.min'_le bad _ hσy_bad)
      exact ⟨a, ha, b, hb, hap1.trans h1w.le, h2w.le.trans hp2b,
        hK_same w (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hwT,
          hap1.trans h1w.le, h2w.le.trans hp2b⟩), hL, hR⟩
  rcases Finset.mem_union.mp hv with hvs_e | hvT
  · rcases Finset.mem_union.mp hvs_e with hvs | hve
    · obtain ⟨w, hw⟩ := mem_starts.mp hvs; exact hfrom hw (Or.inl rfl)
    · obtain ⟨u, hu⟩ := mem_ends.mp hve; exact hfrom hu (Or.inr (Or.inl rfl))
  · obtain ⟨p, hp, h1, h2⟩ := mem_gapSet.mp (hT' hvT)
    exact hfrom hp (Or.inr (Or.inr ⟨hvT, h1, h2⟩))

/-- The forward permutation `permOfPairs S T' hS hT'` is never complex. -/
theorem not_isComplex_permOfPairs [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    ¬ LinearSubdigraph.IsComplex (permOfPairs S T' hS hT') := by
  let σ := permOfPairs S T' hS hT'
  have hmem_ne : ∀ v, σ v ≠ v → v ∈ starts S ∪ ends S ∪ T' := fun v hv ↦ by
    by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
    exact hv (permOfPairs_apply_of_notMem hS hT' hnot.1.1 fun h ↦
      (mem_dOut.mp h).elim (fun h1 ↦ hnot.1.2 h1.1) hnot.2)
  intro hcomp
  rcases hcomp with ⟨v, w, henc⟩ | ⟨w, hidi⟩
  · obtain ⟨_, _, u, hu_same, hσu, huw⟩ :=
      (LinearSubdigraph.isEnclosedBy_iff_exists_down_step σ v w).mp henc
    have hu_mem : u ∈ starts S ∪ ends S ∪ T' := hmem_ne u fun hfix ↦
      lt_irrefl u (by rw [hfix] at hσu; exact hσu.trans huw)
    obtain ⟨au, hau, _, _, hau_u, hu_bu, hau_same, hLu, _⟩ :=
      exists_block_of_mem_moved hS hT' hu_mem
    obtain ⟨aw, haw, _, _, haw_w, hw_bw, haw_same, hLw, _⟩ :=
      exists_block_of_mem_moved hS hT' (hmem_ne w henc.nontrivial_right)
    have hσu_ge : au ≤ σ u := le_permOfPairs_of_le hS hT' (not_hasStraddleLeft hS hau) hau_u
    have haw_eq : au = aw := by
      rcases lt_trichotomy au aw with hlt | rfl | hgt
      · exact (not_hasStraddleLeft hS haw (hLu aw hlt (haw_w.trans (huw.trans_le hu_bu).le))).elim
      · rfl
      · exact (not_hasStraddleLeft hS hau (hLw au hgt ((hσu_ge.trans_lt hσu).le.trans hw_bw))).elim
    subst haw_eq
    exact henc.not_sameCycle ((hu_same.trans hau_same.symm).trans haw_same)
  · have hw_s : w ∈ starts S := (permOfPairs_lt_iff hS hT' w).mp hidi.lt_apply
    have hinv : permOfPairs S T' hS hT' (σ⁻¹ w) = w := by simp [σ]
    have hinv_dOut : σ⁻¹ w ∈ dOut S T' := by
      rw [← lt_permOfPairs_iff hS hT', hinv]; exact hidi.lt_inv_apply
    have hw_dIn : w ∈ dIn S T' := by
      rw [← hinv, permOfPairs_apply_of_mem_dOut hS hT' hinv_dOut]
      exact (downIso hS hT' ⟨σ⁻¹ w, hinv_dOut⟩).2
    have hw_sd : w ∈ starts S \ ends S := (Finset.mem_union.mp hw_dIn).elim id
      fun h2 ↦ absurd (hT' h2) (Finset.disjoint_left.mp (disjoint_starts_gapSet hS) hw_s)
    have hnotL := not_hasStraddleLeft hS hw_sd
    have hpow : ∀ k : ℕ, w ≤ (σ ^ k) w := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]; exact le_permOfPairs_of_le hS hT' hnotL ih
    exact hidi.ne_cycleMin ((LinearSubdigraph.cycleMin_eq_iff).mpr
      ⟨.rfl, fun u hu ↦ let ⟨k, hk⟩ := hu.exists_nat_pow_eq; hk ▸ hpow k⟩).symm

/-- The cycle count of `permOfPairs S T' hS hT'` equals `Fintype.card V - (S.card + T'.card)`. -/
theorem orbitCount_permOfPairs [Fintype V] [LinearOrder V] {S : Finset (V × V)}
    {T' : Finset V} (hS : IsValidPairSet S) (hT' : T' ⊆ gapSet S) :
    TauCeti.orbitCount (permOfPairs S T' hS hT') = Fintype.card V - (S.card + T'.card) := by
  classical
  let σ := permOfPairs S T' hS hT'; let M := starts S ∪ ends S ∪ T'; let A := starts S \ ends S
  have hsame_A_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, σ.SameCycle a₁ a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hsame
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have hnot := not_hasStraddleLeft hS ha₂
      have hpow : ∀ k : ℕ, (σ ^ k) a₁ < a₂ := fun k ↦ by
        induction k with
        | zero => rw [pow_zero, Equiv.Perm.one_apply]; exact hlt
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]; exact permOfPairs_lt_of_lt hS hT' hnot ih
      obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq; exact absurd hk (hpow k).ne
    · rfl
    · have hnot := not_hasStraddleLeft hS ha₁
      have hpow : ∀ k : ℕ, (σ ^ k) a₂ < a₁ := fun k ↦ by
        induction k with
        | zero => rw [pow_zero, Equiv.Perm.one_apply]; exact hgt
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]; exact permOfPairs_lt_of_lt hS hT' hnot ih
      obtain ⟨k, hk⟩ := hsame.symm.exists_nat_pow_eq; exact absurd hk (hpow k).ne
  let rep : ∀ v ∈ M, { a : V // a ∈ A } := fun v hv ↦
    ⟨(exists_block_of_mem_moved hS hT' hv).choose,
      (exists_block_of_mem_moved hS hT' hv).choose_spec.1⟩
  have hrep_same : ∀ v (hv : v ∈ M), σ.SameCycle (rep v hv).1 v := fun v hv ↦
    (exists_block_of_mem_moved hS hT' hv).choose_spec.2.choose_spec.2.2.2.1
  let orb : V → { y : V // y ∉ M } ⊕ { a : V // a ∈ A } := fun v ↦
    if hv : v ∈ M then Sum.inr (rep v hv) else Sum.inl ⟨v, hv⟩
  have hfix_notM : ∀ v ∉ M, σ v = v := fun v hv ↦ permOfPairs_apply_of_notMem hS hT'
    (fun h ↦ hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    (fun h ↦ hv ((mem_dOut.mp h).elim
      (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h1.1))
      (Finset.mem_union_right _)))
  have hM_inv : ∀ v ∈ M, σ v ∈ M := fun v hv ↦ by
    by_contra hnot
    have hv_fix := σ.injective (hfix_notM (σ v) hnot)
    rcases Finset.mem_union.mp hv with hvse | hvT
    · rcases Finset.mem_union.mp hvse with hvs | hve
      · exact (hS.1 _ (mem_starts_pairNext hS hvs)).ne
          (by rw [← permOfPairs_apply_of_mem_starts hS hT' hvs, hv_fix])
      · have hvs : v ∉ starts S := fun hs ↦ (hS.1 _ (mem_starts_pairNext hS hs)).ne
          (by rw [← permOfPairs_apply_of_mem_starts hS hT' hs, hv_fix])
        exact (permOfPairs_apply_mem_dOut_lt hS hT' (mem_dOut.mpr (Or.inl ⟨hve, hvs⟩))).ne hv_fix
    · exact (permOfPairs_apply_mem_dOut_lt hS hT' (mem_dOut.mpr (Or.inr hvT))).ne hv_fix
  have horb_apply : ∀ v : V, orb (σ v) = orb v := fun v ↦ by
    by_cases hv : v ∈ M
    · have hσv := hM_inv v hv
      simp only [orb, hv, hσv, ↓reduceDIte, Sum.inr.injEq, Subtype.ext_iff]
      exact hsame_A_inj _ (rep (σ v) hσv).2 _ (rep v hv).2
        ((hrep_same (σ v) hσv).trans ((Equiv.Perm.sameCycle_apply_left.mpr .rfl).trans
          (hrep_same v hv).symm))
    · rw [hfix_notM v hv]
  have hA_sub : A ⊆ M := fun a ha ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1)
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      { y : V // y ∉ M } ⊕ { a : V // a ∈ A } :=
    { toFun := Quotient.lift orb fun _ _ h ↦ h.apply_eq_of_apply_eq horb_apply
      invFun := Sum.elim (fun y ↦ Quotient.mk _ y.1) (fun a ↦ Quotient.mk _ a.1)
      left_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
        by_cases hv : v ∈ M
        · simp only [Quotient.lift_mk, orb, hv, ↓reduceDIte, Sum.elim_inr]
          exact Quotient.sound (hrep_same v hv)
        · simp only [Quotient.lift_mk, orb, hv, ↓reduceDIte, Sum.elim_inl]
      right_inv := by
        rintro (y | a)
        · simp only [Sum.elim_inl, Quotient.lift_mk, orb, y.2, ↓reduceDIte]
        · simp only [Sum.elim_inr, Quotient.lift_mk, orb, hA_sub a.2, ↓reduceDIte, Sum.inr.injEq,
            Subtype.ext_iff]
          exact hsame_A_inj _ (rep a.1 (hA_sub a.2)).2 _ a.2 (hrep_same a.1 (hA_sub a.2)) }
  rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
  have hM_card : M.card = S.card + A.card + T'.card := by
    have hd1 : Disjoint (starts S) (ends S \ starts S) := disjoint_sdiff_self_right
    have hd2 : Disjoint (starts S ∪ (ends S \ starts S)) T' := by
      rw [Finset.union_sdiff_self_eq_union]
      exact Finset.disjoint_union_left.mpr
        ⟨(disjoint_starts_gapSet hS).mono_right hT', (disjoint_ends_gapSet hS).mono_right hT'⟩
    have h1 := Finset.card_sdiff_add_card_inter (starts S) (ends S)
    have h2 := Finset.card_sdiff_add_card_inter (ends S) (starts S)
    rw [Finset.inter_comm] at h2
    have hdiff : A.card = (ends S \ starts S).card := by
      have hs := card_starts_eq hS; have he := card_ends_eq hS
      change (starts S \ ends S).card = (ends S \ starts S).card; omega
    have hM_eq : M = (starts S ∪ (ends S \ starts S)) ∪ T' := by
      rw [Finset.union_sdiff_self_eq_union]
    rw [hM_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      card_starts_eq hS, hdiff]
  have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
  omega

end NonComplexPerm

end

end ColoredDigraph

end Papers.arxiv_2204_03367
