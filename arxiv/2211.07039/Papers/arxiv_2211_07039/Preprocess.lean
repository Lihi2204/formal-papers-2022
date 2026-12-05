module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Papers.arxiv_2211_07039.CoverSquares
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical-Square Preprocessing (`arXiv:2211.07039`)

Formalizes Section 3.2 (preprocessing of canonical squares and decreasing-length intersecting
segment lists, `lemma:preprocessing_complexity`) from Gudmundsson, Huang, and Wong,
*Approximating the $\lambda$-low-density value* (`arXiv:2211.07039`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2211_07039.dedupSorted`: linear-time deduplication of a sorted list.
- `Papers.arxiv_2211_07039.segIntersectsSquareBool`: decidable segment–square intersection test.
- `Papers.arxiv_2211_07039.PreNode` and `Papers.arxiv_2211_07039.preprocessSquares`:
  `O(n log n)` preprocessing producing `≤ 121 n` deduplicated canonical squares with their
  associated segments and decreasing-length intersecting segment lists.

## Main results

- `Papers.arxiv_2211_07039.lemma_preprocessing_complexity`: Lemma
  `lemma:preprocessing_complexity` (`main.tex:451-454`).
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Generic Sorted Deduplication -/

/-- Linear-time deduplication of a sorted list (`1` tick per element). -/
def dedupSorted {α : Type*} [DecidableEq α] : List α → TimeM ℕ (List α)
  | [] => return []
  | [x] => do
    TimeM.tick 1
    return [x]
  | x :: y :: xs => do
    TimeM.tick 1
    let rest ← dedupSorted (y :: xs)
    if x = y then return rest else return x :: rest

lemma dedupSorted_time {α : Type*} [DecidableEq α] (L : List α) :
    (dedupSorted L).time = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y ys =>
      simp only [dedupSorted, time_bind, time_tick, List.length_cons]
      split_ifs <;> simp [ih] <;> omega

lemma dedupSorted_length_le {α : Type*} [DecidableEq α] (L : List α) :
    ⟪dedupSorted L⟫.length ≤ L.length := by
  induction L with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y ys =>
      simp only [dedupSorted, ret_bind]
      split_ifs <;> simp only [ret_pure, List.length_cons] at ih ⊢ <;> omega

lemma mem_dedupSorted_iff {α : Type*} [DecidableEq α] (L : List α) (z : α) :
    z ∈ ⟪dedupSorted L⟫ ↔ z ∈ L := by
  induction L with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y ys =>
      simp only [dedupSorted, ret_bind]
      split_ifs with hxy
      · subst hxy
        simp [ih]
      · simp [ih]

lemma dedupSorted_strictSorted {α : Type*} [LinearOrder α] {L : List α}
    (hsort : L.Pairwise (· ≤ ·)) :
    ⟪dedupSorted L⟫.Pairwise (· < ·) := by
  induction L with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y ys =>
      rw [List.pairwise_cons] at hsort
      have ih' := ih hsort.2
      simp only [dedupSorted, ret_bind]
      split_ifs with hxy
      · simpa only [ret_pure] using ih'
      · simp only [ret_pure, List.pairwise_cons]
        refine ⟨?_, ih'⟩
        intro z hz
        rw [mem_dedupSorted_iff] at hz
        have hxz : x ≤ z := hsort.1 z hz
        have hxy_lt : x < y := lt_of_le_of_ne (hsort.1 y (by simp)) hxy
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy_lt
        · exact lt_of_lt_of_le hxy_lt ((List.pairwise_cons.mp hsort.2).1 z hzy)

lemma dedupSorted_head_eq {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    ∃ tail, ⟪dedupSorted (x :: xs)⟫ = x :: tail := by
  induction xs generalizing x with
  | nil => exact ⟨[], by simp [dedupSorted]⟩
  | cons y ys ih =>
    simp only [dedupSorted, ret_bind]
    split_ifs with hxy
    · subst hxy; simpa only [ret_pure] using ih x
    · exact ⟨⟪dedupSorted (y :: ys)⟫, by simp⟩

/-! ### Section 3.2: Preprocessing (`lemma:preprocessing_complexity`) -/

/-- Decidable indicator of whether segment `s` intersects canonical square `c`. -/
noncomputable def segIntersectsSquareBool (s : Segment) (c : CanonicalSquare) : Bool := by
  classical
  exact decide (s.points ∩ c.toSet).Nonempty

lemma segIntersectsSquareBool_eq_true (s : Segment) (c : CanonicalSquare) :
    segIntersectsSquareBool s c = true ↔ (s.points ∩ c.toSet).Nonempty := by
  classical
  unfold segIntersectsSquareBool
  simp

/-- Preprocessing tuple `(sq, segId, intersects)` for sorting canonical squares by size,
bottom-left coordinates, and decreasing segment length (`main.tex:444`). -/
@[ext]
structure PreKey (S : List Segment) where
  /-- Canonical square from `𝒞_{S[segId]}`. -/
  sq : CanonicalSquare
  /-- Index of the associated segment in `S`. -/
  segId : Fin S.length
  /-- Whether `S[segId]` intersects `sq`. -/
  intersects : Bool

/-- Lexicographic embedding of `PreKey S` ordering by `(level, ix, iy)` then decreasing segment
length, then `segId`, then `intersects`. -/
noncomputable def preKeyToLex {S : List Segment} (k : PreKey S) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℝᵒᵈ ×ₗ ℕ ×ₗ Bool :=
  toLex (k.sq.level, toLex (k.sq.ix, toLex (k.sq.iy,
    toLex (OrderDual.toDual S[k.segId.val].length, toLex (k.segId.val, k.intersects)))))

lemma preKeyToLex_injective {S : List Segment} :
    Function.Injective (preKeyToLex (S := S)) := by
  intro a b h
  have h1 := toLex.injective h
  have h2 := toLex.injective (Prod.mk.inj h1).2
  have h3 := toLex.injective (Prod.mk.inj h2).2
  have h4 := toLex.injective (Prod.mk.inj h3).2
  have h5 := toLex.injective (Prod.mk.inj h4).2
  exact PreKey.ext
    (CanonicalSquare.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1 (Prod.mk.inj h3).1)
    (Fin.ext (Prod.mk.inj h5).1) (Prod.mk.inj h5).2

/-- Linear order on `PreKey S`: by square size (`level`), bottom-left coordinates (`ix`, `iy`),
and decreasing segment length (`main.tex:444`). -/
noncomputable instance instLinearOrderPreKey (S : List Segment) : LinearOrder (PreKey S) := by
  classical
  exact LinearOrder.lift' (preKeyToLex (S := S)) preKeyToLex_injective

private lemma preKey_le_imp_len_ge {S : List Segment} {a b : PreKey S}
    (hle : a ≤ b) (hsq : a.sq = b.sq) :
    S[b.segId.val].length ≤ S[a.segId.val].length := by
  have hlex : preKeyToLex a ≤ preKeyToLex b := hle
  simp only [preKeyToLex, hsq] at hlex
  rw [Prod.Lex.toLex_le_toLex'] at hlex
  have h1 := hlex.2 rfl
  rw [Prod.Lex.toLex_le_toLex'] at h1
  have h2 := h1.2 rfl
  rw [Prod.Lex.toLex_le_toLex'] at h2
  have h3 := h2.2 rfl
  rw [Prod.Lex.toLex_le_toLex'] at h3
  exact h3.1

private lemma preKey_sq_eq_of_between {S : List Segment} {a b c : PreKey S}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a.sq = c.sq) :
    a.sq = b.sq := by
  have h1 : preKeyToLex a ≤ preKeyToLex b := hab
  have h2 : preKeyToLex b ≤ preKeyToLex c := hbc
  simp only [preKeyToLex] at h1 h2
  rw [Prod.Lex.toLex_le_toLex'] at h1 h2
  have hl : a.sq.level = b.sq.level := le_antisymm h1.1 (by rw [hac]; exact h2.1)
  have h1x := h1.2 hl
  have h2x := h2.2 (by rw [← hac, hl])
  rw [Prod.Lex.toLex_le_toLex'] at h1x h2x
  have hx : a.sq.ix = b.sq.ix := le_antisymm h1x.1 (by rw [hac]; exact h2x.1)
  have h1y := h1x.2 hx
  have h2y := h2x.2 (by rw [← hac, hx])
  rw [Prod.Lex.toLex_le_toLex'] at h1y h2y
  have hy : a.sq.iy = b.sq.iy := le_antisymm h1y.1 (by rw [hac]; exact h2y.1)
  exact CanonicalSquare.ext hl hx hy

/-- Deduplicated canonical square produced by Section 3.2 preprocessing, storing its associated
segments and intersecting segments (in decreasing order of length). -/
structure PreNode (n : ℕ) where
  /-- Unique canonical square. -/
  sq : CanonicalSquare
  /-- Segments `i` for which `sq ∈ 𝒞_{S[i]}`. -/
  assoc : List (Fin n)
  /-- Segments `i ∈ assoc` that intersect `sq`, sorted in decreasing order of length. -/
  inter : List (Fin n)

private noncomputable def generatePreKeysForSeg (S : List Segment)
    (i : Fin S.length) (cs : List CanonicalSquare) : TimeM ℕ (List (PreKey S)) :=
  match cs with
  | [] => return []
  | c :: rest => do
    TimeM.tick 1
    let tail ← generatePreKeysForSeg S i rest
    return ⟨c, i, segIntersectsSquareBool S[i.val] c⟩ :: tail

private lemma generatePreKeysForSeg_ret (S : List Segment) (i : Fin S.length)
    (cs : List CanonicalSquare) :
    ⟪generatePreKeysForSeg S i cs⟫ =
      cs.map fun c ↦ (⟨c, i, segIntersectsSquareBool S[i.val] c⟩ : PreKey S) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [generatePreKeysForSeg, ih]

private lemma generatePreKeysForSeg_time (S : List Segment) (i : Fin S.length)
    (cs : List CanonicalSquare) :
    (generatePreKeysForSeg S i cs).time = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [generatePreKeysForSeg, time_bind, time_tick, time_pure, List.length_cons, ih]
    omega

private noncomputable def generatePreKeysAux (S : List Segment)
    (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) : List (Fin S.length) → TimeM ℕ (List (PreKey S))
  | [] => return []
  | i :: is => do
    TimeM.tick 1
    let cur ← generatePreKeysForSeg S i
      (coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt)))
    let rest ← generatePreKeysAux S hS is
    return cur ++ rest

private lemma generatePreKeysAux_ret (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs)
    (idxs : List (Fin S.length)) :
    ⟪generatePreKeysAux S hS idxs⟫ =
      idxs.flatMap fun i ↦
        (coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).map
          fun c ↦ (⟨c, i, segIntersectsSquareBool S[i.val] c⟩ : PreKey S) := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
    simp [generatePreKeysAux, generatePreKeysForSeg_ret, ih]

private lemma generatePreKeysAux_time (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs)
    (idxs : List (Fin S.length)) :
    (generatePreKeysAux S hS idxs).time ≤ 122 * idxs.length := by
  induction idxs with
  | nil => simp [generatePreKeysAux]
  | cons i is ih =>
    simp only [generatePreKeysAux, time_bind, time_tick, time_pure, generatePreKeysForSeg_time,
      List.length_cons]
    have hlen := (lemma_split_constant S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).2.1
    omega

/-- Generate all `(sq, segId, intersects)` preprocessing entries (`≤ 121 n` entries in `O(n)`
time). -/
noncomputable def generatePreKeys (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    TimeM ℕ (List (PreKey S)) :=
  generatePreKeysAux S hS (List.finRange S.length)

private lemma generatePreKeys_length_le (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    ⟪generatePreKeys S hS⟫.length ≤ 121 * S.length := by
  rw [generatePreKeys, generatePreKeysAux_ret, List.length_flatMap]
  have hbound : ∀ i ∈ List.finRange S.length,
      ((coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).map
        fun c ↦ (⟨c, i, segIntersectsSquareBool S[i.val] c⟩ : PreKey S)).length ≤ 121 := by
    intro i _
    rw [List.length_map]
    exact (lemma_split_constant S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).2.1
  calc ((List.finRange S.length).map _).sum
      ≤ ((List.finRange S.length).map fun _ ↦ 121).sum := List.sum_le_sum hbound
    _ = 121 * S.length := by simp [List.sum_replicate, mul_comm]

private lemma generatePreKeys_nodup (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    ⟪generatePreKeys S hS⟫.Nodup := by
  rw [generatePreKeys, generatePreKeysAux_ret, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    exact (lemma_split_constant S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).1.map
      fun c₁ c₂ h ↦ congrArg PreKey.sq h
  · exact (List.nodup_finRange S.length).imp fun {i₁ i₂} hne k h1 h2 ↦ by
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (congrArg PreKey.segId heq).symm

private def mergeStep {S : List Segment} (k : PreKey S) (nd : PreNode S.length)
    (tail : List (PreNode S.length)) : List (PreNode S.length) :=
  match decide (nd.sq = k.sq) with
  | true =>
    let inter' := if k.intersects then k.segId :: nd.inter else nd.inter
    { nd with assoc := k.segId :: nd.assoc, inter := inter' } :: tail
  | false =>
    let inter0 := if k.intersects then [k.segId] else []
    ⟨k.sq, [k.segId], inter0⟩ :: nd :: tail

private lemma mergeStep_of_eq {S : List Segment} (k : PreKey S) (nd : PreNode S.length)
    (tail : List (PreNode S.length)) (h : nd.sq = k.sq) :
    mergeStep k nd tail =
      { nd with assoc := k.segId :: nd.assoc,
                inter := if k.intersects then k.segId :: nd.inter else nd.inter } :: tail := by
  simp only [mergeStep, decide_eq_true h]

private lemma mergeStep_of_ne {S : List Segment} (k : PreKey S) (nd : PreNode S.length)
    (tail : List (PreNode S.length)) (h : nd.sq ≠ k.sq) :
    mergeStep k nd tail =
      ⟨k.sq, [k.segId], if k.intersects then [k.segId] else []⟩ :: nd :: tail := by
  simp only [mergeStep, decide_eq_false h]

/-- Linear-scan merge of adjacent sorted `PreKey` records with identical canonical squares
(`main.tex:446`). -/
def mergeAdjacentPreKeys {S : List Segment} :
    List (PreKey S) → TimeM ℕ (List (PreNode S.length))
  | [] => return []
  | k :: ks => do
    TimeM.tick 1
    let rest ← mergeAdjacentPreKeys ks
    match rest with
    | nd :: tail => return mergeStep k nd tail
    | [] =>
      let inter0 := if k.intersects then [k.segId] else []
      return [⟨k.sq, [k.segId], inter0⟩]

private lemma mergeAdjacentPreKeys_time {S : List Segment} (ks : List (PreKey S)) :
    (mergeAdjacentPreKeys ks).time = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [mergeAdjacentPreKeys, time_bind, time_tick, List.length_cons]
    cases h : ⟪mergeAdjacentPreKeys ks⟫ with
    | nil => simp [ih]; omega
    | cons nd tail => simp [ih]; omega

private lemma mergeAdjacentPreKeys_length_le {S : List Segment} (ks : List (PreKey S)) :
    ⟪mergeAdjacentPreKeys ks⟫.length ≤ ks.length := by
  induction ks with
  | nil => simp [mergeAdjacentPreKeys]
  | cons k ks ih =>
    simp only [mergeAdjacentPreKeys, ret_bind]
    cases h : ⟪mergeAdjacentPreKeys ks⟫ with
    | nil => simp
    | cons nd tail =>
      rw [h] at ih
      dsimp only
      by_cases hsq : nd.sq = k.sq
      · rw [mergeStep_of_eq k nd tail hsq]
        simp only [ret_pure, List.length_cons] at ih ⊢; omega
      · rw [mergeStep_of_ne k nd tail hsq]
        simp only [ret_pure, List.length_cons] at ih ⊢; omega

private lemma mergeAdjacentPreKeys_head_sq {S : List Segment} (k : PreKey S)
    (ks : List (PreKey S)) :
    ∃ nd tail, ⟪mergeAdjacentPreKeys (k :: ks)⟫ = nd :: tail ∧ nd.sq = k.sq := by
  simp only [mergeAdjacentPreKeys, ret_bind]
  cases h : ⟪mergeAdjacentPreKeys ks⟫ with
  | nil =>
    exact ⟨⟨k.sq, [k.segId], if k.intersects then [k.segId] else []⟩, [], by simp, rfl⟩
  | cons nd tail =>
    dsimp only
    by_cases hsq : nd.sq = k.sq
    · rw [mergeStep_of_eq k nd tail hsq, ret_pure]
      exact ⟨PreNode.mk nd.sq (k.segId :: nd.assoc)
        (if k.intersects then k.segId :: nd.inter else nd.inter), tail, rfl, hsq⟩
    · rw [mergeStep_of_ne k nd tail hsq, ret_pure]
      exact ⟨⟨k.sq, [k.segId], if k.intersects then [k.segId] else []⟩, nd :: tail, rfl, rfl⟩

private lemma mergeAdjacentPreKeys_mem_sq {S : List Segment} (ks : List (PreKey S))
    (c : CanonicalSquare) :
    (∃ nd ∈ ⟪mergeAdjacentPreKeys ks⟫, nd.sq = c) ↔ ∃ k ∈ ks, k.sq = c := by
  induction ks with
  | nil => simp [mergeAdjacentPreKeys]
  | cons k ks ih =>
    simp only [mergeAdjacentPreKeys, ret_bind]
    cases h : ⟪mergeAdjacentPreKeys ks⟫ with
    | nil =>
      rw [h] at ih
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists, not_and] at ih
      simp only [ret_pure]
      constructor
      · rintro ⟨nd, hnd, rfl⟩
        simp only [List.mem_singleton] at hnd; subst hnd
        exact ⟨k, List.mem_cons_self, rfl⟩
      · rintro ⟨k', hk', rfl⟩
        rcases List.mem_cons.mp hk' with rfl | hk's
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · exact (ih k' hk's rfl).elim
    | cons nd tail =>
      rw [h] at ih
      dsimp only
      by_cases hsq : nd.sq = k.sq
      · rw [mergeStep_of_eq k nd tail hsq, ret_pure]
        constructor
        · rintro ⟨nd', hnd', rfl⟩
          rcases List.mem_cons.mp hnd' with rfl | htail
          · exact ⟨k, List.mem_cons_self, hsq.symm⟩
          · rcases ih.mp ⟨nd', List.mem_cons_of_mem _ htail, rfl⟩ with ⟨k', hk', heq⟩
            exact ⟨k', List.mem_cons_of_mem _ hk', heq⟩
        · rintro ⟨k', hk', rfl⟩
          rcases List.mem_cons.mp hk' with rfl | hk's
          · exact ⟨_, List.mem_cons_self, hsq⟩
          · rcases ih.mpr ⟨k', hk's, rfl⟩ with ⟨nd', hnd', heq⟩
            rcases List.mem_cons.mp hnd' with rfl | htail
            · exact ⟨_, List.mem_cons_self, heq⟩
            · exact ⟨nd', List.mem_cons_of_mem _ htail, heq⟩
      · rw [mergeStep_of_ne k nd tail hsq, ret_pure]
        constructor
        · rintro ⟨nd', hnd', rfl⟩
          rcases List.mem_cons.mp hnd' with rfl | hrest
          · exact ⟨k, List.mem_cons_self, rfl⟩
          · rcases ih.mp ⟨nd', hrest, rfl⟩ with ⟨k', hk', heq⟩
            exact ⟨k', List.mem_cons_of_mem _ hk', heq⟩
        · rintro ⟨k', hk', rfl⟩
          rcases List.mem_cons.mp hk' with rfl | hk's
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · rcases ih.mpr ⟨k', hk's, rfl⟩ with ⟨nd', hnd', heq⟩
            exact ⟨nd', List.mem_cons_of_mem _ hnd', heq⟩

private lemma mergeAdjacentPreKeys_invariants {S : List Segment} {ks : List (PreKey S)}
    (hsort : ks.Pairwise (· ≤ ·))
    (huniq : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁.sq = k₂.sq → k₁.segId = k₂.segId → k₁ = k₂)
    (hnodup : ks.Nodup) :
    (⟪mergeAdjacentPreKeys ks⟫.map PreNode.sq).Nodup ∧
      (∀ nd ∈ ⟪mergeAdjacentPreKeys ks⟫,
        nd.assoc.Nodup ∧
        nd.inter.Nodup ∧
        (∀ i, i ∈ nd.assoc ↔ ∃ k ∈ ks, k.sq = nd.sq ∧ k.segId = i) ∧
        (∀ i, i ∈ nd.inter ↔ ∃ k ∈ ks, k.sq = nd.sq ∧ k.segId = i ∧ k.intersects = true) ∧
        nd.inter.Pairwise (fun i j ↦ S[j.val].length ≤ S[i.val].length)) := by
  induction ks with
  | nil => simp [mergeAdjacentPreKeys]
  | cons k ks ih =>
    rw [List.pairwise_cons] at hsort
    rw [List.nodup_cons] at hnodup
    have huniq_tail : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁.sq = k₂.sq → k₁.segId = k₂.segId → k₁ = k₂ :=
      fun k₁ h1 k₂ h2 ↦ huniq k₁ (List.mem_cons_of_mem _ h1) k₂ (List.mem_cons_of_mem _ h2)
    obtain ⟨hnd_sq, hinv⟩ := ih hsort.2 huniq_tail hnodup.2
    have hno_dup_id : ∀ k' ∈ ks, k'.sq = k.sq → k'.segId ≠ k.segId := by
      intro k' hk' hsq hid
      have heq := huniq k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self hsq hid
      subst heq
      exact hnodup.1 hk'
    simp only [mergeAdjacentPreKeys, ret_bind]
    cases hres : ⟪mergeAdjacentPreKeys ks⟫ with
    | nil =>
      have hks_nil : ks = [] := by
        cases ks with
        | nil => rfl
        | cons k2 ks2 =>
          rcases mergeAdjacentPreKeys_head_sq k2 ks2 with ⟨nd2, t2, heq2, _⟩
          rw [hres] at heq2
          cases heq2
      subst hks_nil
      simp only [ret_pure]
      refine ⟨by simp, ?_⟩
      intro nd hnd
      simp only [List.mem_singleton] at hnd
      subst hnd
      cases hkint : k.intersects
      · refine ⟨by simp, by simp, ?_, ?_, by simp⟩
        · intro i
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, true_and]
          exact eq_comm
        · intro i; simp [hkint]
      · refine ⟨by simp, by simp, ?_, ?_, by simp⟩
        · intro i
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, true_and]
          exact eq_comm
        · intro i
          simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
            true_and, hkint, and_true]
          exact eq_comm
    | cons nd tail =>
      rw [hres] at hnd_sq hinv
      dsimp only
      have hnd_inv := hinv nd List.mem_cons_self
      have htail_inv : ∀ nd' ∈ tail, _ := fun nd' h ↦ hinv nd' (List.mem_cons_of_mem _ h)
      have hnd_sq_not_tail : nd.sq ∉ tail.map PreNode.sq := (List.nodup_cons.mp hnd_sq).1
      have htail_nodup : (tail.map PreNode.sq).Nodup := (List.nodup_cons.mp hnd_sq).2
      by_cases hsq : nd.sq = k.sq
      · rw [mergeStep_of_eq k nd tail hsq, ret_pure]
        have hnot_in_tail : ∀ nd' ∈ tail, nd'.sq ≠ k.sq := by
          intro nd' hnd' heq
          exact hnd_sq_not_tail (List.mem_map.mpr ⟨nd', hnd', by rw [heq, hsq]⟩)
        have hk_not_assoc : k.segId ∉ nd.assoc := by
          intro hmem
          rcases hnd_inv.2.2.1 k.segId |>.mp hmem with ⟨k', hk', hk'sq, hk'id⟩
          exact hno_dup_id k' hk' (hk'sq.trans hsq) hk'id
        have hk_not_inter : k.segId ∉ nd.inter := by
          intro hmem
          rcases hnd_inv.2.2.2.1 k.segId |>.mp hmem with ⟨k', hk', hk'sq, hk'id, _⟩
          exact hno_dup_id k' hk' (hk'sq.trans hsq) hk'id
        have hk_ge_inter : ∀ j ∈ nd.inter, S[j.val].length ≤ S[k.segId.val].length := by
          intro j hj
          rcases (hnd_inv.2.2.2.1 j).mp hj with ⟨k', hk', hk'sq, rfl, _⟩
          exact preKey_le_imp_len_ge (hsort.1 k' hk') (hsq.symm.trans hk'sq.symm)
        refine ⟨by simpa only [List.map_cons] using hnd_sq, ?_⟩
        intro nd' hnd'
        rcases List.mem_cons.mp hnd' with rfl | htail
        · refine ⟨List.nodup_cons.mpr ⟨hk_not_assoc, hnd_inv.1⟩, ?_, ?_, ?_, ?_⟩
          · cases k.intersects
            · exact hnd_inv.2.1
            · exact List.nodup_cons.mpr ⟨hk_not_inter, hnd_inv.2.1⟩
          · intro i
            simp only [List.mem_cons, hnd_inv.2.2.1]
            constructor
            · rintro (rfl | ⟨k', hk', hk'sq, rfl⟩)
              · exact ⟨k, Or.inl rfl, hsq.symm, rfl⟩
              · exact ⟨k', Or.inr hk', hk'sq, rfl⟩
            · rintro ⟨k', rfl | hk's, hk'sq, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨k', hk's, hk'sq, rfl⟩
          · intro i
            cases hkint : k.intersects
            · simp only [Bool.false_eq_true, ↓reduceIte, hnd_inv.2.2.2.1]
              constructor
              · rintro ⟨k', hk', hk'sq, rfl, hk'i⟩
                exact ⟨k', List.mem_cons_of_mem _ hk', hk'sq, rfl, hk'i⟩
              · rintro ⟨k', hk', hk'sq, rfl, hk'i⟩
                rcases List.mem_cons.mp hk' with rfl | hk's
                · simp [hkint] at hk'i
                · exact ⟨k', hk's, hk'sq, rfl, hk'i⟩
            · simp only [↓reduceIte, List.mem_cons, hnd_inv.2.2.2.1]
              constructor
              · rintro (rfl | ⟨k', hk', hk'sq, rfl, hk'i⟩)
                · exact ⟨k, Or.inl rfl, hsq.symm, rfl, hkint⟩
                · exact ⟨k', Or.inr hk', hk'sq, rfl, hk'i⟩
              · rintro ⟨k', rfl | hk's, hk'sq, rfl, hk'i⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨k', hk's, hk'sq, rfl, hk'i⟩
          · cases k.intersects
            · exact hnd_inv.2.2.2.2
            · exact List.pairwise_cons.mpr ⟨hk_ge_inter, hnd_inv.2.2.2.2⟩
        · have hi := htail_inv nd' htail
          have hne_k : k.sq ≠ nd'.sq := (hnot_in_tail nd' htail).symm
          refine ⟨hi.1, hi.2.1, ?_, ?_, hi.2.2.2.2⟩
          · intro i
            rw [hi.2.2.1]
            constructor
            · rintro ⟨k', hk', h1, h2⟩; exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2⟩
            · rintro ⟨k', hk', h1, h2⟩
              rcases List.mem_cons.mp hk' with rfl | hk's
              · exact (hne_k h1).elim
              · exact ⟨k', hk's, h1, h2⟩
          · intro i
            rw [hi.2.2.2.1]
            constructor
            · rintro ⟨k', hk', h1, h2, h3⟩; exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2, h3⟩
            · rintro ⟨k', hk', h1, h2, h3⟩
              rcases List.mem_cons.mp hk' with rfl | hk's
              · exact (hne_k h1).elim
              · exact ⟨k', hk's, h1, h2, h3⟩
      · rw [mergeStep_of_ne k nd tail hsq, ret_pure]
        -- `k.sq ≠ nd.sq`: by sortedness, `k.sq` cannot appear anywhere in `ks`!
        have hk_not_in_ks : ∀ k' ∈ ks, k'.sq ≠ k.sq := by
          intro k' hk' hk'sq
          cases ks with
          | nil => cases hk'
          | cons k2 ks2 =>
            rcases mergeAdjacentPreKeys_head_sq k2 ks2 with ⟨nd2, t2, heq2, hnd2sq⟩
            rw [hres] at heq2
            injection heq2 with hndeq
            subst hndeq
            have h1 : k ≤ k2 := hsort.1 k2 List.mem_cons_self
            have h2 : k2 ≤ k' := by
              rcases List.mem_cons.mp hk' with rfl | hk'2
              · exact le_rfl
              · exact (List.pairwise_cons.mp hsort.2).1 k' hk'2
            have heq := preKey_sq_eq_of_between h1 h2 hk'sq.symm
            exact hsq (hnd2sq.trans heq.symm)
        have hk_not_in_res : k.sq ∉ (nd :: tail).map PreNode.sq := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨nd', hnd', hnd'sq⟩
          have hex : ∃ nd'' ∈ ⟪mergeAdjacentPreKeys ks⟫, nd''.sq = k.sq :=
            ⟨nd', by rw [hres]; exact hnd', hnd'sq⟩
          rcases (mergeAdjacentPreKeys_mem_sq ks k.sq).mp hex with ⟨k', hk', hk'sq⟩
          exact hk_not_in_ks k' hk' hk'sq
        refine ⟨List.nodup_cons.mpr ⟨hk_not_in_res, hnd_sq⟩, ?_⟩
        intro nd' hnd'
        rcases List.mem_cons.mp hnd' with rfl | hrest
        · refine ⟨by simp, by cases k.intersects <;> simp, ?_, ?_, ?_⟩
          · intro i
            simp only [List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨k, List.mem_cons_self, rfl, rfl⟩
            · rintro ⟨k', hk', hsq', hid'⟩
              rcases List.mem_cons.mp hk' with rfl | hk's
              · exact hid'.symm
              · exact (hk_not_in_ks k' hk's hsq').elim
          · intro i
            cases hkint : k.intersects
            · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_exists,
                not_and]
              intro k' hk' hsq' _ hk'i
              rcases List.mem_cons.mp hk' with rfl | hk's
              · simp [hkint] at hk'i
              · exact hk_not_in_ks k' hk's hsq'
            · simp only [↓reduceIte, List.mem_singleton]
              constructor
              · rintro rfl; exact ⟨k, List.mem_cons_self, rfl, rfl, hkint⟩
              · rintro ⟨k', hk', hsq', hid', _⟩
                rcases List.mem_cons.mp hk' with rfl | hk's
                · exact hid'.symm
                · exact (hk_not_in_ks k' hk's hsq').elim
          · cases k.intersects <;> simp
        · have hi := hinv nd' hrest
          have hne_k : k.sq ≠ nd'.sq := by
            intro heq
            exact hk_not_in_res (List.mem_map.mpr ⟨nd', hrest, heq.symm⟩)
          refine ⟨hi.1, hi.2.1, ?_, ?_, hi.2.2.2.2⟩
          · intro i
            rw [hi.2.2.1]
            constructor
            · rintro ⟨k', hk', h1, h2⟩; exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2⟩
            · rintro ⟨k', hk', h1, h2⟩
              rcases List.mem_cons.mp hk' with rfl | hk's
              · exact (hne_k h1).elim
              · exact ⟨k', hk's, h1, h2⟩
          · intro i
            rw [hi.2.2.2.1]
            constructor
            · rintro ⟨k', hk', h1, h2, h3⟩; exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2, h3⟩
            · rintro ⟨k', hk', h1, h2, h3⟩
              rcases List.mem_cons.mp hk' with rfl | hk's
              · exact (hne_k h1).elim
              · exact ⟨k', hk's, h1, h2, h3⟩

/-- Section 3.2 preprocessing algorithm (`main.tex:436-454`): covers each `Q_s` by `≤ 121`
canonical squares, sorts all entries by size, bottom-left coordinates, and decreasing segment
length via `mergeSort`, and merges duplicates in a linear scan. -/
noncomputable def preprocessSquares (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    TimeM ℕ (List (PreNode S.length)) := do
  let raw ← generatePreKeys S hS
  let sorted ← mergeSort raw
  mergeAdjacentPreKeys sorted

/-- Lemma `lemma:preprocessing_complexity` (`main.tex:451-454`): preprocessing generates at most
`121 n` deduplicated canonical squares in `O(n log n)` time, each storing its associated segments
and its intersecting segments in decreasing order of length. -/
theorem lemma_preprocessing_complexity (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    let nodes := ⟪preprocessSquares S hS⟫
    (nodes.map PreNode.sq).Nodup ∧
      nodes.length ≤ 121 * S.length ∧
      (∀ c : CanonicalSquare, (∃ nd ∈ nodes, nd.sq = c) ↔
        ∃ i : Fin S.length,
          c ∈ coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))) ∧
      (∀ nd ∈ nodes,
        nd.assoc.Nodup ∧
        nd.inter.Nodup ∧
        (∀ i : Fin S.length, i ∈ nd.assoc ↔
          nd.sq ∈ coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))) ∧
        (∀ i : Fin S.length, i ∈ nd.inter ↔
          nd.sq ∈ coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt)) ∧
            (S[i.val].points ∩ nd.sq.toSet).Nonempty) ∧
        nd.inter.Pairwise (fun i j ↦ S[j.val].length ≤ S[i.val].length)) ∧
      (preprocessSquares S hS).time ≤
        121 * S.length * Nat.clog 2 (121 * S.length) + 243 * S.length := by
  dsimp only
  let raw := ⟪generatePreKeys S hS⟫
  let sorted := ⟪mergeSort raw⟫
  have hraw_len : raw.length ≤ 121 * S.length := generatePreKeys_length_le S hS
  have hraw_nd : raw.Nodup := generatePreKeys_nodup S hS
  have hperm : List.Perm sorted raw := mergeSort_perm raw
  have hsort : sorted.Pairwise (· ≤ ·) := mergeSort_sorted raw
  have hsorted_len : sorted.length = raw.length := mergeSort_same_length raw
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr hraw_nd
  have hmem_raw : ∀ k : PreKey S, k ∈ raw ↔
      k.sq ∈ coverCanonicalSquares S[k.segId.val]
          (hS S[k.segId.val] (List.getElem_mem k.segId.isLt)) ∧
        k.intersects = segIntersectsSquareBool S[k.segId.val] k.sq := by
    intro k
    change k ∈ ⟪generatePreKeys S hS⟫ ↔ _
    rw [generatePreKeys, generatePreKeysAux_ret, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hmi⟩
      rcases List.mem_map.mp hmi with ⟨c, hc, hceq⟩
      subst hceq
      exact ⟨hc, rfl⟩
    · rintro ⟨hc, hb⟩
      refine ⟨k.segId, List.mem_finRange _, List.mem_map.mpr ⟨k.sq, hc, ?_⟩⟩
      ext <;> simp [hb]
  have hmem_sorted : ∀ k : PreKey S, k ∈ sorted ↔
      k.sq ∈ coverCanonicalSquares S[k.segId.val]
          (hS S[k.segId.val] (List.getElem_mem k.segId.isLt)) ∧
        k.intersects = segIntersectsSquareBool S[k.segId.val] k.sq := fun k ↦
    (hperm.mem_iff).trans (hmem_raw k)
  have huniq : ∀ k₁ ∈ sorted, ∀ k₂ ∈ sorted, k₁.sq = k₂.sq → k₁.segId = k₂.segId → k₁ = k₂ := by
    intro k₁ h1 k₂ h2 hsq hid
    have h1' := (hmem_sorted k₁).mp h1
    have h2' := (hmem_sorted k₂).mp h2
    exact PreKey.ext hsq hid (by rw [h1'.2, h2'.2, hsq]; simp [hid])
  obtain ⟨hnd_sq, hinv⟩ := mergeAdjacentPreKeys_invariants hsort huniq hsorted_nd
  have hret_eq : ⟪preprocessSquares S hS⟫ = ⟪mergeAdjacentPreKeys sorted⟫ := by
    simp [preprocessSquares, sorted, raw]
  rw [hret_eq]
  refine ⟨hnd_sq, ?_, ?_, ?_, ?_⟩
  · exact (mergeAdjacentPreKeys_length_le sorted).trans (by omega)
  · intro c
    rw [mergeAdjacentPreKeys_mem_sq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.segId, ((hmem_sorted k).mp hk).1⟩
    · rintro ⟨i, hc⟩
      exact ⟨⟨c, i, segIntersectsSquareBool S[i.val] c⟩, (hmem_sorted _).mpr ⟨hc, rfl⟩, rfl⟩
  · intro nd hnd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv nd hnd
    refine ⟨h1, h2, ?_, ?_, h5⟩
    · intro i
      rw [h3]
      constructor
      · rintro ⟨k, hk, hsq, rfl⟩
        rw [← hsq]
        exact ((hmem_sorted k).mp hk).1
      · intro hc
        exact ⟨⟨nd.sq, i, segIntersectsSquareBool S[i.val] nd.sq⟩,
          (hmem_sorted _).mpr ⟨hc, rfl⟩, rfl, rfl⟩
    · intro i
      rw [h4]
      constructor
      · rintro ⟨k, hk, hsq, rfl, hint⟩
        have hm := (hmem_sorted k).mp hk
        rw [← hsq]
        refine ⟨hm.1, (segIntersectsSquareBool_eq_true _ _).mp ?_⟩
        rw [← hm.2, hint]
      · rintro ⟨hc, hinter⟩
        refine ⟨⟨nd.sq, i, segIntersectsSquareBool S[i.val] nd.sq⟩,
          (hmem_sorted _).mpr ⟨hc, rfl⟩, rfl, rfl, (segIntersectsSquareBool_eq_true _ _).mpr hinter⟩
  · simp only [preprocessSquares, time_bind]
    have ht1 : (generatePreKeys S hS).time ≤ 122 * S.length := by
      have h := generatePreKeysAux_time S hS (List.finRange S.length)
      simpa [generatePreKeys] using h
    have ht2 : (mergeSort raw).time ≤ raw.length * Nat.clog 2 raw.length :=
      mergeSort_time raw
    have hmul : raw.length * Nat.clog 2 raw.length ≤ 121 * S.length * Nat.clog 2 (121 * S.length) :=
      Nat.mul_le_mul hraw_len (Nat.clog_mono_right 2 hraw_len)
    have ht3 : (mergeAdjacentPreKeys sorted).time = sorted.length :=
      mergeAdjacentPreKeys_time sorted
    change (generatePreKeys S hS).time + ((mergeSort raw).time +
      (mergeAdjacentPreKeys sorted).time) ≤ _
    omega


end Papers.arxiv_2211_07039
