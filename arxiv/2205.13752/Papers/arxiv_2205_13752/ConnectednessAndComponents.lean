module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Lyndon-Word
   Representable Graphs", arXiv:2205.13752, https://arxiv.org/abs/2205.13752. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13752.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectedness, Lyndon Factorization Components, and Component Bounds

This module formalizes connectedness and component results of
*On Lyndon-Word Representable Graphs* (`arXiv:2205.13752`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.13752».lyndonGraph_walk_len_le_two_of_isLyndon`,
  `Papers.«arxiv-2205.13752».lyndonGraph_connected_of_isLyndon`:
  every vertex of `lyndonGraph l` for a Lyndon word `l` lies at distance at most `2` from `0`.
- `Papers.«arxiv-2205.13752».natCard_connectedComponent_lyndonGraph_le`,
  `Papers.«arxiv-2205.13752».natCard_connectedComponent_lyndonGraph_le_lyndonFactorization`,
  `Papers.«arxiv-2205.13752».keycomp1`:
  block decomposition and the component upper bound `comp(G(w)) ≤ h`.
- `Papers.«arxiv-2205.13752».connectedComponent_iso_lyndonGraph_sublist`,
  `Papers.«arxiv-2205.13752».connectedComponent_isLyndonRepresentable_sublist`:
  affirmative resolution showing every connected component of `lyndonGraph w` is isomorphic to
  `lyndonGraph S.flatten` for a nonempty sublist `S <+ List.lyndonFactorization w`.
- `natCard_connectedComponent_lyndonGraph_eq_iff_no_cross_edges`,
  `natCard_connectedComponent_lyndonGraph_eq_iff`,
  `natCard_connectedComponent_lyndonGraph_eq_iff_le_head`,
  `natCard_connectedComponent_lyndonGraph_eq_iff_of_isLyndonFactorization`:
  exact characterization of equality `comp(G(w)) = h`.
- `Papers.«arxiv-2205.13752».fin_natCard_nontrivial_components_le`,
  `Papers.«arxiv-2205.13752».ternary_natCard_nontrivial_components_le_two`,
  `Papers.«arxiv-2205.13752».not_isLyndonRepresentable_ternary_of_three_nontrivial_components`,
  `not_isLyndonRepresentable_ternary_of_three_distinct_nontrivial_components`,
  `Papers.«arxiv-2205.13752».natCard_nontrivial_components_bcab`,
  `Papers.«arxiv-2205.13752».not_isLyndonRepresentable_ternary_threeK2Graph`:
  bound of at most `2` nontrivial connected components over `Fin 3`, sharpness on `bcab`, and
  non-representability of `3 K_2`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2205.13752`):
- Lemma (lines 312–317): `ternary_natCard_nontrivial_components_le_two`,
  `not_isLyndonRepresentable_ternary_of_three_nontrivial_components`,
  `not_isLyndonRepresentable_ternary_of_three_distinct_nontrivial_components`,
  `natCard_nontrivial_components_bcab`, `not_isLyndonRepresentable_ternary_threeK2Graph`.
- Lemma `\label{keylynd1}` (lines 366–371): `lyndonGraph_walk_len_le_two_of_isLyndon`,
  `lyndonGraph_connected_of_isLyndon`.
- Proposition `\label{keycomp1}` (lines 383–400): `natCard_connectedComponent_lyndonGraph_le`,
  `natCard_connectedComponent_lyndonGraph_le_lyndonFactorization`, `keycomp1`.
- Question (lines 425–440): `connectedComponent_iso_lyndonGraph_sublist`,
  `connectedComponent_isLyndonRepresentable_sublist`.
- Question (lines 471–474): `natCard_connectedComponent_lyndonGraph_eq_iff_no_cross_edges`,
  `natCard_connectedComponent_lyndonGraph_eq_iff`,
  `natCard_connectedComponent_lyndonGraph_eq_iff_le_head`,
  `natCard_connectedComponent_lyndonGraph_eq_iff_of_isLyndonFactorization`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_13752

open SimpleGraph List

/-! ### Connectedness of Lyndon Graphs of Lyndon Words (Lemma `keylynd1`) -/

section KeyLynd1

private lemma isLyndon_zero_le_getElem {α : Type*} [LinearOrder α] {l : List α}
    (hl : List.IsLyndon l) (i : Fin l.length) :
    l[0]'(List.length_pos_of_ne_nil hl.ne_nil) ≤ l[i.val] := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · simp [hi0]
  · rcases l with _ | ⟨a, t⟩
    · exact absurd rfl hl.ne_nil
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hm_lt : m < t.length := by have := i.isLt; simp only [List.length_cons] at this; omega
      have hm_succ : m + 1 < (a :: t).length := by simp only [List.length_cons]; omega
      have heq : (a :: t)[i.val] = t[m] := by simp only [hm, List.getElem_cons_succ]
      exact hl.head_le_of_mem (heq ▸ List.getElem_mem hm_lt)

private lemma exists_lt_of_lex_lt_of_not_isPrefix {α : Type*} [LinearOrder α] :
    ∀ {l s : List α}, s.length ≤ l.length → List.Lex (· < ·) l s → ¬ s <+: l →
      ∃ d, ∃ (_ : d < l.length) (_ : d < s.length), l[d] < s[d]
  | [], [], _, _, hnp => absurd (List.prefix_refl []) hnp
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlex, _ => by cases hlex
  | _ :: l', _ :: s', hlen, hlex, hnp => by
    cases hlex with
    | rel hab => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, hab⟩
    | cons htail =>
      have hlen' : s'.length ≤ l'.length := by simp only [List.length_cons] at hlen; omega
      have hnp' : ¬ s' <+: l' := fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      obtain ⟨d, hdl, hds, hlt⟩ := exists_lt_of_lex_lt_of_not_isPrefix hlen' htail hnp'
      exact ⟨d + 1, Nat.succ_lt_succ hdl, Nat.succ_lt_succ hds, hlt⟩

/-- **Lyndon-word distance bound**: in `lyndonGraph l` for a Lyndon word `l` over a linearly
ordered alphabet, every vertex `i` admits a walk from vertex `0` of length at most `2`. -/
theorem lyndonGraph_walk_len_le_two_of_isLyndon {α : Type*} [LinearOrder α]
    {l : List α} (hl : List.IsLyndon l) (i : Fin l.length) :
    ∃ p : (lyndonGraph l).Walk ⟨0, List.length_pos_of_ne_nil hl.ne_nil⟩ i, p.length ≤ 2 := by
  let v0 : Fin l.length := ⟨0, List.length_pos_of_ne_nil hl.ne_nil⟩
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hiv : i = v0 := Fin.ext hi0; subst hiv; exact ⟨Walk.nil, by simp⟩
  · rcases lt_or_eq_of_le (isLyndon_zero_le_getElem hl i) with hlt | heq
    · exact ⟨Walk.cons ((lyndonGraph_adj_of_lt (show v0 < i from hipos)).mpr hlt) .nil, by simp⟩
    · let s := l.drop i.val
      have hs_ne : s ≠ [] := fun h0 ↦ by
        have := congrArg List.length h0
        simp only [s, List.length_drop, List.length_nil] at this; have := i.isLt; omega
      have hs_lt : s.length < l.length := by simp only [s, List.length_drop]; have := i.isLt; omega
      have hnp : ¬ s <+: l := fun hp ↦
        (List.isBifixFree_iff.mp hl.isBifixFree) s ⟨hs_ne, hs_lt, hp, List.drop_suffix i.val l⟩
      obtain ⟨d, hdl, hds, hd_lt⟩ := exists_lt_of_lex_lt_of_not_isPrefix
        hs_lt.le ((List.lt_iff_lex_lt l s).mp (hl.lt_drop hipos i.isLt)) hnp
      have hd_pos : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        subst hd0; have hs0 : s[0] = l[i.val] := by simp [s]
        rw [hs0, ← heq] at hd_lt; exact lt_irrefl _ hd_lt
      let j : Fin l.length := ⟨i.val + d, by simp only [s, List.length_drop] at hds; omega⟩
      have hs_d : s[d] = l[j.val] := by simp [s, j]
      have h_lt_j := lt_of_le_of_lt (isLyndon_zero_le_getElem hl ⟨d, hdl⟩) (hs_d ▸ hd_lt)
      have hadj0j := (lyndonGraph_adj_of_lt (show v0 < j by change 0 < i.val + d; omega)).mpr h_lt_j
      have hadjij :=
        (lyndonGraph_adj_of_lt (show i < j by change i.val < i.val + d; omega)).mpr (heq ▸ h_lt_j)
      exact ⟨Walk.cons hadj0j (.cons hadjij.symm .nil), by simp⟩

/-- **Connectedness of Lyndon graphs**: for every Lyndon word `l : List α` over a linearly
ordered alphabet, `lyndonGraph l` is connected. -/
theorem lyndonGraph_connected_of_isLyndon {α : Type*} [LinearOrder α]
    {l : List α} (hl : List.IsLyndon l) : (lyndonGraph l).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, List.length_pos_of_ne_nil hl.ne_nil⟩, fun i ↦ ?_⟩
  obtain ⟨p, _⟩ := lyndonGraph_walk_len_le_two_of_isLyndon hl i; exact ⟨p⟩

end KeyLynd1

/-! ### Factorization-Block Decomposition and Upper Bound (Proposition `keycomp1`) -/

section BlockDecomposition

/-- Starting position of the `k`-th block in `L.flatten`. -/
def blockOffset {α : Type*} (L : List (List α)) (k : ℕ) : ℕ := (L.take k).flatten.length

/-- Definitional expansion of `blockOffset`. -/
theorem blockOffset_def {α : Type*} (L : List (List α)) (k : ℕ) :
    blockOffset L k = (L.take k).flatten.length := by rfl

/-- The `0`-th block starts at offset `0`. -/
@[simp, grind =] theorem blockOffset_zero {α : Type*} (L : List (List α)) :
    blockOffset L 0 = 0 := by simp [blockOffset_def]

/-- Step formula for `blockOffset` on a `cons` list. -/
@[simp, grind =] theorem blockOffset_cons {α : Type*} (l : List α) (L' : List (List α)) (k : ℕ) :
    blockOffset (l :: L') (k + 1) = l.length + blockOffset L' k := by
  simp [blockOffset_def, List.take_succ_cons, List.flatten_cons]

/-- Recurrence for `blockOffset` at valid block indices `k < L.length`. -/
theorem blockOffset_succ {α : Type*} :
    ∀ {L : List (List α)} {k : ℕ} (hk : k < L.length),
      blockOffset L (k + 1) = blockOffset L k + L[k].length
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => by simp
  | _ :: L', k + 1, hk => by
    rw [blockOffset_cons, blockOffset_cons, blockOffset_succ (Nat.lt_of_succ_lt_succ hk),
      List.getElem_cons_succ, Nat.add_assoc]

/-- Monotonicity of `blockOffset` in the block index. -/
theorem blockOffset_mono {α : Type*} :
    ∀ {L : List (List α)} {k₁ k₂ : ℕ}, k₁ ≤ k₂ → blockOffset L k₁ ≤ blockOffset L k₂
  | [], _, _, _ => by simp [blockOffset_def]
  | _ :: _, 0, _, _ => by simp
  | l :: L', k₁ + 1, k₂ + 1, hle => by
    rw [blockOffset_cons, blockOffset_cons]
    exact Nat.add_le_add_left (blockOffset_mono (Nat.le_of_succ_le_succ hle)) l.length

/-- Every block offset plus an in-block index `r` stays strictly below `L.flatten.length`. -/
theorem blockOffset_add_lt {α : Type*} :
    ∀ {L : List (List α)} (k : Fin L.length) (r : Fin L[k.val].length),
      blockOffset L k.val + r.val < L.flatten.length
  | [], k, _ => k.elim0
  | l :: L', ⟨0, _⟩, r => by have hr : r.val < l.length := r.isLt; simp [List.flatten_cons]; omega
  | l :: L', ⟨k + 1, hk⟩, r => by
    have ih := blockOffset_add_lt (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin L'.length) ⟨r.val, r.isLt⟩
    dsimp only at ih; rw [blockOffset_cons, List.flatten_cons, List.length_append]; omega

/-- Vertex position in `L.flatten` corresponding to index `r` inside the `k`-th block `L[k]`. -/
def blockPos {α : Type*} (L : List (List α)) (k : Fin L.length) (r : Fin L[k.val].length) :
    Fin L.flatten.length := ⟨blockOffset L k.val + r.val, blockOffset_add_lt k r⟩

/-- Definitional expansion of `blockPos`. -/
theorem blockPos_def {α : Type*} (L : List (List α)) (k : Fin L.length)
    (r : Fin L[k.val].length) :
    blockPos L k r = ⟨blockOffset L k.val + r.val, blockOffset_add_lt k r⟩ := by rfl

/-- Numeric value of `blockPos L k r`. -/
@[simp, grind =] theorem blockPos_val {α : Type*} (L : List (List α)) (k : Fin L.length)
    (r : Fin L[k.val].length) : (blockPos L k r).val = blockOffset L k.val + r.val := by rfl

/-- Letter lookup at `blockPos L k r` in `L.flatten`. -/
theorem blockPos_getElem {α : Type*} :
    ∀ (L : List (List α)) (k : Fin L.length) (r : Fin L[k.val].length),
      L.flatten[(blockPos L k r).val] = L[k.val][r.val]
  | [], k, _ => k.elim0
  | l :: L', ⟨0, _⟩, r => by
    have hr : r.val < l.length := r.isLt
    simp only [blockPos_val, blockOffset_zero, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero]
    exact List.getElem_append_left hr
  | l :: L', ⟨k + 1, hk⟩, r => by
    have hk' := Nat.lt_of_succ_lt_succ hk
    have hidx : (blockPos (l :: L') ⟨k + 1, hk⟩ r).val =
        l.length + (blockPos L' ⟨k, hk'⟩ ⟨r.val, r.isLt⟩).val := by simp [Nat.add_assoc]
    have hle : l.length ≤ l.length + (blockPos L' ⟨k, hk'⟩ ⟨r.val, r.isLt⟩).val :=
      Nat.le_add_right _ _
    simp_rw [hidx, List.flatten_cons, List.getElem_append_right hle, Nat.add_sub_cancel_left]
    exact blockPos_getElem L' ⟨k, hk'⟩ ⟨r.val, r.isLt⟩

private lemma blockPos_lt_of_lt {α : Type*} {L : List (List α)} {k₁ k₂ : Fin L.length}
    (hk : k₁ < k₂) (r₁ : Fin L[k₁.val].length) (r₂ : Fin L[k₂.val].length) :
    blockPos L k₁ r₁ < blockPos L k₂ r₂ := by
  change (blockPos L k₁ r₁).val < (blockPos L k₂ r₂).val; rw [blockPos_val, blockPos_val]
  have hsucc := blockOffset_succ k₁.isLt
  have hmono : blockOffset L (k₁.val + 1) ≤ blockOffset L k₂.val :=
    blockOffset_mono (show k₁.val + 1 ≤ k₂.val from hk)
  have hr1 : r₁.val < L[k₁.val].length := r₁.isLt; omega

private lemma blockPos_lt_iff {α : Type*} {L : List (List α)} {k₁ k₂ : Fin L.length}
    {r₁ : Fin L[k₁.val].length} {r₂ : Fin L[k₂.val].length} :
    blockPos L k₁ r₁ < blockPos L k₂ r₂ ↔ k₁ < k₂ ∨ (k₁ = k₂ ∧ r₁.val < r₂.val) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ blockPos_lt_of_lt hlt r₁ r₂⟩
  · change (blockPos L k₁ r₁).val < (blockPos L k₁ r₂).val ↔ _
    rw [blockPos_val, blockPos_val]
    exact ⟨fun h ↦ Or.inr ⟨rfl, by omega⟩, fun h ↦ h.elim (absurd · (lt_irrefl _)) (by omega)⟩
  · refine ⟨fun h ↦ absurd (lt_trans h (blockPos_lt_of_lt hgt r₂ r₁)) (lt_irrefl _), ?_⟩
    rintro (h | ⟨rfl, _⟩)
    · exact absurd (lt_trans h hgt) (lt_irrefl _)
    · exact absurd hgt (lt_irrefl _)

private lemma blockPos_eq_iff {α : Type*} {L : List (List α)} {k₁ k₂ : Fin L.length}
    {r₁ : Fin L[k₁.val].length} {r₂ : Fin L[k₂.val].length} :
    blockPos L k₁ r₁ = blockPos L k₂ r₂ ↔ k₁ = k₂ ∧ r₁.val = r₂.val := by
  constructor
  · intro heq; rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (Fin.ne_of_lt (blockPos_lt_of_lt hlt r₁ r₂))
    · have hval := congrArg Fin.val heq
      rw [blockPos_val, blockPos_val] at hval; exact ⟨rfl, by omega⟩
    · exact absurd heq.symm (Fin.ne_of_lt (blockPos_lt_of_lt hgt r₂ r₁))
  · rintro ⟨rfl, hrv⟩; exact Fin.ext (by rw [blockPos_val, blockPos_val, hrv])

private def blockSplit {α : Type*} :
    ∀ (L : List (List α)), Fin L.flatten.length → (k : Fin L.length) × Fin L[k.val].length
  | [], i => i.elim0
  | l :: L', i =>
    if hi : i.val < l.length then ⟨⟨0, Nat.succ_pos _⟩, ⟨i.val, hi⟩⟩
    else
      let hlen : i.val < l.length + L'.flatten.length := by simpa [List.flatten_cons] using i.isLt
      let p := blockSplit L' ⟨i.val - l.length, by omega⟩
      ⟨p.1.succ, p.2⟩

private lemma blockPos_blockSplit {α : Type*} :
    ∀ (L : List (List α)) (i : Fin L.flatten.length),
      blockPos L (blockSplit L i).1 (blockSplit L i).2 = i
  | [], i => i.elim0
  | l :: L', i => by
    by_cases hi : i.val < l.length
    · have hs : blockSplit (l :: L') i = ⟨⟨0, Nat.succ_pos _⟩, ⟨i.val, hi⟩⟩ := by
        simp [blockSplit, hi]
      rw [hs, Fin.ext_iff, blockPos_val]; simp
    · have hlt : i.val - l.length < L'.flatten.length := by
        have := i.isLt; simp only [List.flatten_cons, List.length_append] at this; omega
      have hs : blockSplit (l :: L') i =
          ⟨(blockSplit L' ⟨i.val - l.length, hlt⟩).1.succ,
           (blockSplit L' ⟨i.val - l.length, hlt⟩).2⟩ := by simp [blockSplit, hi]
      rw [hs]; have ih := blockPos_blockSplit L' ⟨i.val - l.length, hlt⟩
      exact Fin.ext (by
        have hval := congrArg Fin.val ih
        simp only [blockPos_val, Fin.val_succ, blockOffset_cons] at hval ⊢; omega)

private lemma blockSplit_blockPos_fst {α : Type*} (L : List (List α)) (k : Fin L.length)
    (r : Fin L[k.val].length) : (blockSplit L (blockPos L k r)).1 = k :=
  (blockPos_eq_iff.mp (blockPos_blockSplit L (blockPos L k r))).1

/-- Every vertex position in `L.flatten` belongs to a unique block `k` and offset `r`. -/
theorem exists_blockPos_eq {α : Type*} (L : List (List α)) (i : Fin L.flatten.length) :
    ∃ (k : Fin L.length) (r : Fin L[k.val].length), blockPos L k r = i :=
  ⟨(blockSplit L i).1, (blockSplit L i).2, blockPos_blockSplit L i⟩

/-- Strictly monotone embedding of the `k`-th block `L[k]` into `Fin w.length`. -/
def blockOrderEmbedding {α : Type*} {w : List α} {L : List (List α)} (hflat : L.flatten = w)
    (k : Fin L.length) : Fin L[k.val].length ↪o Fin w.length where
  toFun r := (blockPos L k r).cast (congrArg List.length hflat)
  inj' r₁ r₂ h := by
    have hval := congrArg Fin.val h
    simp only [Fin.val_cast, blockPos_val, Nat.add_left_cancel_iff] at hval; exact Fin.ext hval
  map_rel_iff' {r₁ r₂} := by
    change (blockPos L k r₁).val ≤ (blockPos L k r₂).val ↔ r₁.val ≤ r₂.val
    rw [blockPos_val, blockPos_val]; omega

/-- Evaluation of `blockOrderEmbedding`. -/
@[simp, grind =] theorem blockOrderEmbedding_apply {α : Type*} {w : List α} {L : List (List α)}
    (hflat : L.flatten = w) (k : Fin L.length) (r : Fin L[k.val].length) :
    blockOrderEmbedding hflat k r = (blockPos L k r).cast (congrArg List.length hflat) := by rfl

/-- Graph embedding of `lyndonGraph L[k]` as the `k`-th block inside `lyndonGraph w`. -/
def blockEmbedding {α : Type*} [LT α] {w : List α} {L : List (List α)} (hflat : L.flatten = w)
    (k : Fin L.length) : lyndonGraph L[k.val] ↪g lyndonGraph w where
  toEmbedding := (blockOrderEmbedding hflat k).toEmbedding
  map_rel_iff' {r₁ r₂} := by
    subst hflat
    change (lyndonGraph L.flatten).Adj (blockOrderEmbedding rfl k r₁)
      (blockOrderEmbedding rfl k r₂) ↔ (lyndonGraph L[k.val]).Adj r₁ r₂
    simp only [lyndonGraph_adj, blockOrderEmbedding_apply, Fin.val_cast, blockPos_getElem]
    simp only [blockPos_val, Nat.add_lt_add_iff_left]

private def lyndonGraphIsoOfEq {α : Type*} [LT α] {l₁ l₂ : List α} (h : l₁ = l₂) :
    lyndonGraph l₁ ≃g lyndonGraph l₂ where
  toEquiv := (Fin.castOrderIso (congrArg List.length h)).toEquiv
  map_rel_iff' := by subst h; intro _ _; rfl

/-- The induced subgraph of `lyndonGraph w` on block `k` is canonically isomorphic to
`lyndonGraph L[k]`. -/
noncomputable def blockInduceIso {α : Type*} [LT α] {w : List α} {L : List (List α)}
    (hflat : L.flatten = w) (k : Fin L.length) :
    (lyndonGraph w).induce (Set.range (blockOrderEmbedding hflat k)) ≃g lyndonGraph L[k.val] :=
  (lyndonGraphSubwordIso w (blockOrderEmbedding hflat k)).trans <|
    lyndonGraphIsoOfEq <| by
      subst hflat; refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      simpa only [List.getElem_ofFn, blockOrderEmbedding_apply, Fin.val_cast, Fin.cast_refl,
        id_eq] using blockPos_getElem L k ⟨i, hi₂⟩

/-- All vertices in the same Lyndon block `k` are reachable in `lyndonGraph w`. -/
theorem blockReachable {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) (k : Fin L.length)
    (r₁ r₂ : Fin L[k.val].length) :
    (lyndonGraph w).Reachable
      ((blockPos L k r₁).cast (congrArg List.length hflat))
      ((blockPos L k r₂).cast (congrArg List.length hflat)) :=
  ((lyndonGraph_connected_of_isLyndon (hly _ (List.getElem_mem k.isLt))) r₁ r₂).map
    (blockEmbedding hflat k).toHom

/-- Canonical map sending each Lyndon block index `k : Fin L.length` to its connected component in
`lyndonGraph w`. -/
def blockComponent {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) (k : Fin L.length) :
    (lyndonGraph w).ConnectedComponent :=
  (lyndonGraph w).connectedComponentMk
    ((blockPos L k ⟨0, List.length_pos_of_ne_nil (hly _ (List.getElem_mem k.isLt)).ne_nil⟩).cast
      (congrArg List.length hflat))

/-- Definitional expansion of `blockComponent`. -/
theorem blockComponent_def {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) (k : Fin L.length) :
    blockComponent hly hflat k =
      (lyndonGraph w).connectedComponentMk
        ((blockPos L k ⟨0,
          List.length_pos_of_ne_nil (hly _ (List.getElem_mem k.isLt)).ne_nil⟩).cast
          (congrArg List.length hflat)) := by rfl

/-- Every vertex in block `k` maps to `blockComponent hly hflat k`. -/
theorem connectedComponentMk_blockPos {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) (k : Fin L.length)
    (r : Fin L[k.val].length) :
    (lyndonGraph w).connectedComponentMk ((blockPos L k r).cast (congrArg List.length hflat)) =
      blockComponent hly hflat k := by
  rw [blockComponent_def, ConnectedComponent.eq]; exact blockReachable hly hflat k r _

/-- `blockComponent` is surjective onto the connected components of `lyndonGraph w`. -/
theorem blockComponent_surjective {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) :
    Function.Surjective (blockComponent hly hflat) := by
  subst hflat; refine ConnectedComponent.ind fun i ↦ ⟨(blockSplit L i).1, ?_⟩
  have h1 := connectedComponentMk_blockPos hly rfl (blockSplit L i).1 (blockSplit L i).2
  simpa only [Fin.cast_refl, id_eq, blockPos_blockSplit] using h1.symm

/-- **Component upper bound (general Lyndon decomposition)**: for any decomposition `L` of `w` into
Lyndon words, `Nat.card (lyndonGraph w).ConnectedComponent ≤ L.length`. -/
theorem natCard_connectedComponent_lyndonGraph_le {α : Type*} [LinearOrder α]
    {w : List α} {L : List (List α)} (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) :
    Nat.card (lyndonGraph w).ConnectedComponent ≤ L.length :=
  calc Nat.card (lyndonGraph w).ConnectedComponent ≤ Nat.card (Fin L.length) :=
        Nat.card_le_card_of_surjective _ (blockComponent_surjective hly hflat)
    _ = L.length := Nat.card_fin L.length

/-- **Component upper bound (Chen–Fox–Lyndon specialization)**: the number of connected
components of `lyndonGraph w` is at most `(List.lyndonFactorization w).length`. -/
theorem natCard_connectedComponent_lyndonGraph_le_lyndonFactorization {α : Type*} [LinearOrder α]
    (w : List α) :
    Nat.card (lyndonGraph w).ConnectedComponent ≤ (List.lyndonFactorization w).length :=
  let h := List.isLyndonFactorization_lyndonFactorization w
  natCard_connectedComponent_lyndonGraph_le (fun _ hl ↦ h.isLyndon hl) h.flatten_eq

private lemma isChain_gt_to_ge_and_nodup {α : Type*} [LinearOrder α] {L : List (List α)}
    (hstrict : L.IsChain (· > ·)) : L.IsChain (· ≥ ·) ∧ L.Nodup := by
  have hpw := List.isChain_iff_pairwise.mp hstrict
  exact ⟨List.isChain_iff_pairwise.mpr (hpw.imp fun h ↦ le_of_lt h), hpw.imp ne_of_gt⟩

/-- **Strict Lyndon factorization component bound**: for a strict non-increasing Lyndon
factorization `w = l₁ ⋯ l_h` (`l₁ ≻ l₂ ≻ ⋯ ≻ l_h`) over `Fin 3`, `lyndonGraph w` has at most
`L.toFinset.card` connected components. -/
theorem keycomp1 {w : List (Fin 3)} {L : List (List (Fin 3))}
    (hly : ∀ l ∈ L, List.IsLyndon l) (hstrict : L.IsChain (· > ·)) (hflat : L.flatten = w) :
    List.IsLyndonFactorization w L ∧ L.Nodup ∧
      Nat.card (lyndonGraph w).ConnectedComponent ≤ L.toFinset.card := by
  obtain ⟨hge, hnd⟩ := isChain_gt_to_ge_and_nodup hstrict
  refine ⟨List.isLyndonFactorization_iff.mpr ⟨hly, hge, hflat⟩, hnd, ?_⟩
  rw [List.toFinset_card_of_nodup hnd]; exact natCard_connectedComponent_lyndonGraph_le hly hflat

end BlockDecomposition

/-! ### Sublist Component Representation -/

section Question1

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h

private lemma map_getElem_finRange {α : Type*} (L : List α) :
    (List.finRange L.length).map (fun k ↦ L[k.val]) = L :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private def sublistBlockEmbed {α : Type*} (L : List (List α)) (K : List (Fin L.length))
    (hK : K.Pairwise (· < ·)) :
    Fin (K.map fun k ↦ L[k.val]).flatten.length ↪o Fin L.flatten.length :=
  let S := K.map fun k ↦ L[k.val]
  let hS_len : S.length = K.length := List.length_map _
  let toL (idx : Fin S.flatten.length) : Fin L.flatten.length :=
    let p := blockSplit S idx
    blockPos L (K[p.1.val]'(hS_len ▸ p.1.isLt)) (p.2.cast (by simp [S]))
  OrderEmbedding.ofStrictMono toL fun idx₁ idx₂ hlt ↦ by
    let p₁ := blockSplit S idx₁; let p₂ := blockSplit S idx₂
    have h12 : blockPos S p₁.1 p₁.2 < blockPos S p₂.1 p₂.2 := by
      rw [blockPos_blockSplit, blockPos_blockSplit]; exact hlt
    rw [blockPos_lt_iff] at h12
    change blockPos L (K[p₁.1.val]'(hS_len ▸ p₁.1.isLt)) (p₁.2.cast _) <
      blockPos L (K[p₂.1.val]'(hS_len ▸ p₂.1.isLt)) (p₂.2.cast _)
    rw [blockPos_lt_iff]
    rcases h12 with hp | ⟨hp, hr⟩
    · exact Or.inl ((List.pairwise_iff_getElem.mp hK) p₁.1.val p₂.1.val _ _ hp)
    · exact Or.inr ⟨by simp [hp], by simpa using hr⟩

private lemma sublistBlockEmbed_getElem {α : Type*} (L : List (List α)) (K : List (Fin L.length))
    (hK : K.Pairwise (· < ·)) (idx : Fin (K.map fun k ↦ L[k.val]).flatten.length) :
    L.flatten[(sublistBlockEmbed L K hK idx).val] = (K.map fun k ↦ L[k.val]).flatten[idx.val] := by
  let S := K.map fun k ↦ L[k.val]; let p := blockSplit S idx
  change L.flatten[(blockPos L (K[p.1.val]'_) (p.2.cast _)).val] = S.flatten[idx.val]
  rw [blockPos_getElem]
  have hS_val := blockPos_getElem S p.1 p.2
  have hS_get : S.flatten[idx.val] = S[p.1.val][p.2.val] := by
    rw [← hS_val]; congr 1; exact (congrArg Fin.val (blockPos_blockSplit S idx)).symm
  rw [hS_get]; simp [S]

private lemma mem_range_sublistBlockEmbed {α : Type*} (L : List (List α)) (K : List (Fin L.length))
    (hK : K.Pairwise (· < ·)) (x : Fin L.flatten.length) :
    x ∈ Set.range (sublistBlockEmbed L K hK) ↔ (blockSplit L x).1 ∈ K := by
  let S := K.map fun k ↦ L[k.val]; have hS_len : S.length = K.length := List.length_map _
  constructor
  · rintro ⟨idx, rfl⟩
    change (blockSplit L (blockPos L (K[(blockSplit S idx).1.val]'_)
      ((blockSplit S idx).2.cast _))).1 ∈ K
    rw [blockSplit_blockPos_fst]; exact List.getElem_mem _
  · intro hxK
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hxK
    let j : Fin S.length := ⟨m, hS_len ▸ hm_lt⟩
    let r' : Fin S[j.val].length := (blockSplit L x).2.cast (by simp [S, j, hm_eq])
    refine ⟨blockPos S j r', ?_⟩
    change blockPos L (K[(blockSplit S (blockPos S j r')).1.val]'_)
      ((blockSplit S (blockPos S j r')).2.cast _) = x
    obtain ⟨hp1, hp2⟩ := blockPos_eq_iff.mp (blockPos_blockSplit S (blockPos S j r'))
    have hjm : (blockSplit S (blockPos S j r')).1.val = m := congrArg Fin.val hp1
    have hlt_K : (blockSplit S (blockPos S j r')).1.val < K.length := by rw [hjm]; exact hm_lt
    have hk_eq : K[(blockSplit S (blockPos S j r')).1.val]'hlt_K = (blockSplit L x).1 := by
      simp only [hjm, hm_eq]
    rw [← blockPos_blockSplit L x]; exact blockPos_eq_iff.mpr ⟨hk_eq, by simpa [r'] using hp2⟩

/-- **Sublist component isomorphism (general Lyndon decomposition)**: for any decomposition `L` of
`w` into Lyndon words and any connected component `C` of `lyndonGraph w`, there exists a nonempty
sublist `S <+ L` such that `C.toSimpleGraph ≃g lyndonGraph S.flatten`. -/
theorem connectedComponent_iso_lyndonGraph_sublist {α : Type*} [LinearOrder α]
    {w : List α} {L : List (List α)} (hly : ∀ l ∈ L, List.IsLyndon l)
    (hflat : L.flatten = w) (C : (lyndonGraph w).ConnectedComponent) :
    ∃ S : List (List α), S <+ L ∧ S ≠ [] ∧
      Nonempty (C.toSimpleGraph ≃g lyndonGraph S.flatten) := by
  subst hflat; classical
  let keep : Fin L.length → Bool := fun k ↦
    decide (blockPos L k ⟨0, List.length_pos_of_ne_nil (hly _ (List.getElem_mem k.isLt)).ne_nil⟩ ∈
      C.supp)
  let K : List (Fin L.length) := (List.finRange L.length).filter keep
  let S : List (List α) := K.map fun k ↦ L[k.val]
  have hKL : K <+ List.finRange L.length := List.filter_sublist
  have hSL : S <+ L := by rw [← map_getElem_finRange L]; exact hKL.map _
  have hK_pw : K.Pairwise (· < ·) := (pairwise_lt_finRange L.length).sublist hKL
  have hmem_iff (x : Fin L.flatten.length) : (blockSplit L x).1 ∈ K ↔ x ∈ C.supp := by
    have hpos := List.length_pos_of_ne_nil (hly _ (List.getElem_mem (blockSplit L x).1.isLt)).ne_nil
    have hreach := blockReachable hly rfl (blockSplit L x).1 ⟨0, hpos⟩ (blockSplit L x).2
    simp only [Fin.cast_refl, id_eq, blockPos_blockSplit] at hreach
    simp only [K, keep, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      ConnectedComponent.mem_supp_iff]
    rw [ConnectedComponent.eq.mpr hreach]
  have hS_ne : S ≠ [] := by
    obtain ⟨i, hi⟩ := C.nonempty_supp
    exact List.ne_nil_of_mem (List.mem_map_of_mem ((hmem_iff i).mpr hi))
  let σ := sublistBlockEmbed L K hK_pw
  have hrange : Set.range σ = C.supp := by
    ext x; rw [mem_range_sublistBlockEmbed, hmem_iff]
  have hword : (List.ofFn fun idx ↦ L.flatten[(σ idx).val]) = S.flatten :=
    List.ext_getElem (by simp [S]) fun n hn₁ _ ↦ by
      simp only [List.length_ofFn] at hn₁
      simpa only [List.getElem_ofFn] using sublistBlockEmbed_getElem L K hK_pw ⟨n, hn₁⟩
  let e_supp : C.toSimpleGraph ≃g (lyndonGraph L.flatten).induce (Set.range σ) :=
    { toFun := fun u ↦ ⟨u.1, (Set.ext_iff.mp hrange u.1).mpr u.2⟩
      invFun := fun u ↦ ⟨u.1, (Set.ext_iff.mp hrange u.1).mp u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by intro _ _; rfl }
  exact ⟨S, hSL, hS_ne,
    ⟨(e_supp.trans (lyndonGraphSubwordIso L.flatten σ)).trans (lyndonGraphIsoOfEq hword)⟩⟩

/-- **Sublist component representability (Chen–Fox–Lyndon specialization)**: every connected
component `C` of `lyndonGraph w` is isomorphic to `lyndonGraph S.flatten` for a nonempty
Chen–Fox–Lyndon sublist `S <+ List.lyndonFactorization w`, and is hence Lyndon-word representable
over `α`. -/
theorem connectedComponent_isLyndonRepresentable_sublist {α : Type*} [LinearOrder α]
    (w : List α) (C : (lyndonGraph w).ConnectedComponent) :
    ∃ S : List (List α),
      S <+ List.lyndonFactorization w ∧ S ≠ [] ∧ List.IsLyndonFactorization S.flatten S ∧
        Nonempty (C.toSimpleGraph ≃g lyndonGraph S.flatten) ∧
        IsLyndonRepresentable α C.toSimpleGraph := by
  have hL := List.isLyndonFactorization_lyndonFactorization w
  obtain ⟨S, hSL, hSne, ⟨e⟩⟩ :=
    connectedComponent_iso_lyndonGraph_sublist (fun _ hl ↦ hL.isLyndon hl) hL.flatten_eq C
  have hSF : List.IsLyndonFactorization S.flatten S :=
    List.isLyndonFactorization_iff.mpr ⟨fun _ hl ↦ hL.isLyndon (hSL.subset hl),
      List.isChain_iff_pairwise.mpr ((List.isChain_iff_pairwise.mp hL.isChain).sublist hSL), rfl⟩
  exact ⟨S, hSL, hSne, hSF, ⟨e⟩,
    (isLyndonRepresentable_iff α C.toSimpleGraph).mpr ⟨S.flatten, ⟨e⟩⟩⟩

end Question1

/-! ### Exact Component-Count Equality Characterizations -/

section Question4

private lemma blockSplit_fst_eq_of_walk {α : Type*} [LT α] {L : List (List α)}
    (hno : ∀ (i j : Fin L.length), i < j →
      ∀ (r : Fin L[i.val].length) (s : Fin L[j.val].length),
        ¬ (lyndonGraph L.flatten).Adj (blockPos L i r) (blockPos L j s))
    {u v : Fin L.flatten.length} (p : (lyndonGraph L.flatten).Walk u v) :
    (blockSplit L u).1 = (blockSplit L v).1 := by
  have hadj_eq : ∀ {a b : Fin L.flatten.length},
      (lyndonGraph L.flatten).Adj a b → (blockSplit L a).1 = (blockSplit L b).1 := by
    intro a b hadj
    rcases lt_trichotomy (blockSplit L a).1 (blockSplit L b).1 with hlt | heq | hgt
    · rw [← blockPos_blockSplit L a, ← blockPos_blockSplit L b] at hadj
      exact absurd hadj (hno _ _ hlt _ _)
    · exact heq
    · rw [← blockPos_blockSplit L a, ← blockPos_blockSplit L b] at hadj
      exact absurd hadj.symm (hno _ _ hgt _ _)
  induction p with | nil => rfl | cons hadj _ ih => exact (hadj_eq hadj).trans ih

/-- **No cross-factor edges characterization**: for any Lyndon decomposition `L` of `w`, equality
holds in `natCard_connectedComponent_lyndonGraph_le` iff `lyndonGraph w` has no edges between
distinct blocks of `L`. -/
theorem natCard_connectedComponent_lyndonGraph_eq_iff_no_cross_edges {α : Type*} [LinearOrder α]
    {w : List α} {L : List (List α)} (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) :
    Nat.card (lyndonGraph w).ConnectedComponent = L.length ↔
      ∀ (i j : Fin L.length), i < j →
        ∀ (r : Fin L[i.val].length) (s : Fin L[j.val].length),
          ¬ (lyndonGraph w).Adj ((blockPos L i r).cast (congrArg List.length hflat))
              ((blockPos L j s).cast (congrArg List.length hflat)) := by
  subst hflat; simp only [Fin.cast_refl, id_eq]
  have hsurj := blockComponent_surjective hly rfl
  constructor
  · intro hcard i j hij r s hadj
    have hcard' : Nat.card (Fin L.length) = Nat.card (lyndonGraph L.flatten).ConnectedComponent :=
      by rw [Nat.card_fin, hcard]
    have hinj := ((Nat.bijective_iff_surjective_and_card (blockComponent hly rfl)).mpr
      ⟨hsurj, hcard'⟩).1
    have hcomp : blockComponent hly rfl i = blockComponent hly rfl j := by
      have hi := connectedComponentMk_blockPos hly rfl i r
      have hj := connectedComponentMk_blockPos hly rfl j s
      simp only [Fin.cast_refl, id_eq] at hi hj; rw [← hi, ← hj]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact absurd (hinj hcomp) (ne_of_lt hij)
  · intro hno
    have hinj : Function.Injective (blockComponent hly rfl) := by
      rintro i j heq; rw [blockComponent_def, blockComponent_def, ConnectedComponent.eq] at heq
      obtain ⟨p⟩ := heq; have hbw := blockSplit_fst_eq_of_walk hno p
      simp only [Fin.cast_refl, id_eq] at hbw
      exact (blockSplit_blockPos_fst L i _).symm.trans (hbw.trans (blockSplit_blockPos_fst L j _))
    calc
      Nat.card (lyndonGraph L.flatten).ConnectedComponent = Nat.card (Fin L.length) :=
        (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm
      _ = L.length := Nat.card_fin L.length

/-- **Blockwise order characterization**: `Nat.card (lyndonGraph w).ConnectedComponent = L.length`
iff every letter of a later block is at most every letter of an earlier block. -/
theorem natCard_connectedComponent_lyndonGraph_eq_iff {α : Type*} [LinearOrder α]
    {w : List α} {L : List (List α)} (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) :
    Nat.card (lyndonGraph w).ConnectedComponent = L.length ↔
      ∀ (i j : Fin L.length), i < j → ∀ x ∈ L[i.val], ∀ y ∈ L[j.val], y ≤ x := by
  subst hflat; rw [natCard_connectedComponent_lyndonGraph_eq_iff_no_cross_edges hly rfl]
  simp only [Fin.cast_refl, id_eq]
  constructor
  · intro hno i j hij x hx y hy
    obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.mp hy
    have hadj := hno i j hij ⟨r, hr_lt⟩ ⟨s, hs_lt⟩
    rw [lyndonGraph_adj_of_lt (blockPos_lt_of_lt hij _ _)] at hadj
    simp only [blockPos_getElem] at hadj; exact le_of_not_gt hadj
  · intro hle i j hij r s hadj
    rw [lyndonGraph_adj_of_lt (blockPos_lt_of_lt hij r s)] at hadj
    simp only [blockPos_getElem] at hadj
    exact not_le_of_gt hadj (hle i j hij _ (List.getElem_mem r.isLt) _ (List.getElem_mem s.isLt))

/-- **Head-letter characterization**: `Nat.card (lyndonGraph w).ConnectedComponent = L.length` iff
every letter of a later block `L[j]` is at most the initial letter `L[i][0]` of every earlier block
`L[i]`. -/
theorem natCard_connectedComponent_lyndonGraph_eq_iff_le_head {α : Type*} [LinearOrder α]
    {w : List α} {L : List (List α)} (hly : ∀ l ∈ L, List.IsLyndon l) (hflat : L.flatten = w) :
    Nat.card (lyndonGraph w).ConnectedComponent = L.length ↔
      ∀ (i j : Fin L.length), i < j →
        ∀ y ∈ L[j.val],
          y ≤ L[i.val][0]'(List.length_pos_of_ne_nil (hly _ (List.getElem_mem i.isLt)).ne_nil) := by
  rw [natCard_connectedComponent_lyndonGraph_eq_iff hly hflat]
  refine ⟨fun h i j hij y hy ↦ h i j hij _ (List.getElem_mem _) y hy, fun h i j hij x hx y hy ↦ ?_⟩
  obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hx
  exact le_trans (h i j hij y hy)
    (isLyndon_zero_le_getElem (hly _ (List.getElem_mem i.isLt)) ⟨r, hr_lt⟩)

/-- **Chen–Fox–Lyndon equality characterization**: exact characterization of equality in
`natCard_connectedComponent_lyndonGraph_le` for `List.IsLyndonFactorization w L`. -/
theorem natCard_connectedComponent_lyndonGraph_eq_iff_of_isLyndonFactorization
    {α : Type*} [LinearOrder α] {w : List α} {L : List (List α)}
    (hL : List.IsLyndonFactorization w L) :
    Nat.card (lyndonGraph w).ConnectedComponent = L.length ↔
      ∀ (i j : Fin L.length), i < j → ∀ x ∈ L[i.val], ∀ y ∈ L[j.val], y ≤ x :=
  natCard_connectedComponent_lyndonGraph_eq_iff (fun _ hl ↦ hL.isLyndon hl) hL.flatten_eq

end Question4

/-! ### Ternary Nontrivial Component Bound and Sharpness -/

section Lemma1

/-- A connected component `c` has nontrivial vertex support iff it contains at least one edge of
`G`. -/
theorem supp_nontrivial_iff_exists_adj {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    c.supp.Nontrivial ↔ ∃ u ∈ c.supp, ∃ v ∈ c.supp, G.Adj u v := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨x, hadj⟩ := (c.reachable_of_mem_supp hu hv).nonempty_neighborSet_left huv
    exact ⟨u, hu, x, c.mem_supp_of_adj_mem_supp hu hadj, hadj⟩
  · rintro ⟨u, hu, v, hv, hadj⟩; exact ⟨u, hu, v, hv, hadj.ne⟩

/-- General alphabet bound: over `Fin (n + 1)`, `lyndonGraph w` has at most `n` nontrivial
connected components. -/
theorem fin_natCard_nontrivial_components_le {n : ℕ} (w : List (Fin (n + 1))) :
    Nat.card {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} ≤ n := by
  classical
  have has_lt_edge : ∀ c : {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial},
      ∃ u v : Fin w.length, u ∈ c.1.supp ∧ v ∈ c.1.supp ∧ u.val < v.val ∧ w[u.val] < w[v.val] := by
    intro ⟨c, hc⟩
    obtain ⟨u, hu, v, hv, hadj⟩ := (supp_nontrivial_iff_exists_adj c).mp hc
    rw [lyndonGraph_adj] at hadj
    rcases hadj with ⟨hlt, hwlt⟩ | ⟨hlt, hwlt⟩
    · exact ⟨u, v, hu, hv, hlt, hwlt⟩
    · exact ⟨v, u, hv, hu, hlt, hwlt⟩
  let toFin : {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} → Fin n := fun c ↦
    let u := (has_lt_edge c).choose; let v := (has_lt_edge c).choose_spec.choose
    have hspec := (has_lt_edge c).choose_spec.choose_spec
    have hlt : w[u.val].val < w[v.val].val := hspec.2.2.2
    have hv_lt : w[v.val].val < n + 1 := w[v.val].isLt
    ⟨w[u.val].val, by omega⟩
  have hinj : Function.Injective toFin := by
    intro c₁ c₂ heq
    let u₁ := (has_lt_edge c₁).choose; let v₁ := (has_lt_edge c₁).choose_spec.choose
    have hs₁ := (has_lt_edge c₁).choose_spec.choose_spec
    let u₂ := (has_lt_edge c₂).choose; let v₂ := (has_lt_edge c₂).choose_spec.choose
    have hs₂ := (has_lt_edge c₂).choose_spec.choose_spec
    have hv : (toFin c₁).val = (toFin c₂).val := congrArg Fin.val heq
    have hu_eq : w[u₁.val] = w[u₂.val] := Fin.ext hv
    apply Subtype.ext
    rcases lt_or_ge u₁.val v₂.val with h12 | h21
    · have hadj := (lyndonGraph_adj w u₁ v₂).mpr (Or.inl ⟨h12, hu_eq ▸ hs₂.2.2.2⟩)
      exact ConnectedComponent.eq_of_common_vertex
        (c₁.1.mem_supp_of_adj_mem_supp hs₁.1 hadj) hs₂.2.1
    · rcases lt_or_ge u₂.val v₁.val with h21' | h12'
      · have hadj := (lyndonGraph_adj w u₂ v₁).mpr (Or.inl ⟨h21', hu_eq.symm ▸ hs₁.2.2.2⟩)
        exact (ConnectedComponent.eq_of_common_vertex
          (c₂.1.mem_supp_of_adj_mem_supp hs₂.1 hadj) hs₁.2.1).symm
      · exfalso; have := hs₁.2.2.1; have := hs₂.2.2.1; omega
  calc
    Nat.card {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} ≤ Nat.card (Fin n) :=
      Nat.card_le_card_of_injective toFin hinj
    _ = n := Nat.card_fin n

/-- **Ternary nontrivial component bound**: every ternary Lyndon graph `lyndonGraph w`
(`w : List (Fin 3)`) has at most `2` nontrivial connected components. -/
theorem ternary_natCard_nontrivial_components_le_two (w : List (Fin 3)) :
    Nat.card {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} ≤ 2 :=
  fin_natCard_nontrivial_components_le w

private lemma set_nontrivial_congr {U W : Type*} {s : Set U} {t : Set W} (φ : s ≃ t)
    (hs : s.Nontrivial) : t.Nontrivial := by
  rcases hs with ⟨x, hx, y, hy, hxy⟩
  exact ⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2, (φ ⟨y, hy⟩).1, (φ ⟨y, hy⟩).2,
    fun heq ↦ hxy (congrArg Subtype.val (φ.injective (Subtype.ext heq)))⟩

/-- **Ternary disconnected non-representability criterion**: any graph having strictly more than
`2` nontrivial connected components is not Lyndon-word representable over a ternary alphabet. -/
theorem not_isLyndonRepresentable_ternary_of_three_nontrivial_components
    {V : Type*} {G : SimpleGraph V}
    (h : 2 < Nat.card {c : G.ConnectedComponent // c.supp.Nontrivial}) :
    ¬ IsLyndonRepresentable (Fin 3) G := by
  rw [isLyndonRepresentable_iff]; rintro ⟨w, ⟨e⟩⟩
  let eqv : {c : G.ConnectedComponent // c.supp.Nontrivial} ≃
      {c' : (lyndonGraph w).ConnectedComponent // c'.supp.Nontrivial} :=
    { toFun := fun c ↦ ⟨e.connectedComponentEquiv c.1,
        set_nontrivial_congr (ConnectedComponent.isoEquivSupp e c.1) c.2⟩
      invFun := fun c' ↦ ⟨e.connectedComponentEquiv.symm c'.1,
        set_nontrivial_congr (ConnectedComponent.isoEquivSupp e.symm c'.1) c'.2⟩
      left_inv := fun c ↦ Subtype.ext (e.connectedComponentEquiv.left_inv c.1)
      right_inv := fun c' ↦ Subtype.ext (e.connectedComponentEquiv.right_inv c'.1) }
  have hle : Nat.card {c : G.ConnectedComponent // c.supp.Nontrivial} ≤ 2 := by
    rw [Nat.card_congr eqv]; exact ternary_natCard_nontrivial_components_le_two w
  omega

/-- **Ternary disconnected non-representability criterion (explicit distinct components)**:
any simple graph (finite or infinite) having at least three pairwise distinct nontrivial connected
components is not ternary Lyndon-word representable. -/
theorem not_isLyndonRepresentable_ternary_of_three_distinct_nontrivial_components
    {V : Type*} {G : SimpleGraph V}
    {c₁ c₂ c₃ : G.ConnectedComponent}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hc₁ : c₁.supp.Nontrivial) (hc₂ : c₂.supp.Nontrivial) (hc₃ : c₃.supp.Nontrivial) :
    ¬ IsLyndonRepresentable (Fin 3) G := by
  intro hG
  obtain ⟨w, ⟨e⟩⟩ := (isLyndonRepresentable_iff (Fin 3) G).mp hG
  have : Finite V := Finite.of_equiv (Fin w.length) e.toEquiv.symm
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective (Quot.mk G.Reachable) Quot.mk_surjective
  have : Finite {c : G.ConnectedComponent // c.supp.Nontrivial} := Subtype.finite
  let f : Fin 3 → {c : G.ConnectedComponent // c.supp.Nontrivial} :=
    ![⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨c₃, hc₃⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hval h12
      | exact absurd hval h13
      | exact absurd hval h23
      | exact absurd hval.symm h12
      | exact absurd hval.symm h13
      | exact absurd hval.symm h23
  have hcard : 3 ≤ Nat.card {c : G.ConnectedComponent // c.supp.Nontrivial} := by
    calc 3 = Nat.card (Fin 3) := (Nat.card_fin 3).symm
      _ ≤ Nat.card {c : G.ConnectedComponent // c.supp.Nontrivial} :=
        Nat.card_le_card_of_injective f hinj
  exact not_isLyndonRepresentable_ternary_of_three_nontrivial_components (by omega) hG

/-- Sharpness witness for the ternary component bound: `w = [1, 2, 0, 1]` (`bcab`) yields a
ternary Lyndon graph with exactly `2` nontrivial connected components. -/
theorem natCard_nontrivial_components_bcab :
    Nat.card
      {c : (lyndonGraph ([1, 2, 0, 1] : List (Fin 3))).ConnectedComponent // c.supp.Nontrivial} =
      2 := by
  let w : List (Fin 3) := [1, 2, 0, 1]
  have h_le := ternary_natCard_nontrivial_components_le_two w
  have hadj01 : (lyndonGraph w).Adj 0 1 := by decide
  have hadj23 : (lyndonGraph w).Adj 2 3 := by decide
  let c0 := (lyndonGraph w).connectedComponentMk 0; let c2 := (lyndonGraph w).connectedComponentMk 2
  have hc0 : c0.supp.Nontrivial := ⟨0, rfl, 1, (c0.mem_supp_congr_adj hadj01).mp rfl, by decide⟩
  have hc2 : c2.supp.Nontrivial := ⟨2, rfl, 3, (c2.mem_supp_congr_adj hadj23).mp rfl, by decide⟩
  have hadj_part : ∀ x y : Fin w.length, (lyndonGraph w).Adj x y → (x.val < 2 ↔ y.val < 2) :=
    fun x y h ↦ by fin_cases x <;> fin_cases y <;> revert h <;> decide
  have hreach_part :
      ∀ {x y : Fin w.length}, (lyndonGraph w).Reachable x y → (x.val < 2 ↔ y.val < 2) := by
    rintro x y ⟨p⟩
    induction p with | nil => rfl | cons h _ ih => exact (hadj_part _ _ h).trans ih
  have hne : c0 ≠ c2 := fun heq ↦
    absurd ((hreach_part (ConnectedComponent.exact heq)).mp (by decide : (0 : Fin 4).val < 2))
      (by decide)
  let f : Bool → {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} :=
    fun b ↦ if b then ⟨c2, hc2⟩ else ⟨c0, hc0⟩
  have hinj : Function.Injective f := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val h) hne
    · exact absurd (congrArg Subtype.val h).symm hne
    · rfl
  have h_ge : 2 ≤ Nat.card {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} :=
    calc 2 = Nat.card Bool := by simp
      _ ≤ Nat.card {c : (lyndonGraph w).ConnectedComponent // c.supp.Nontrivial} :=
        Nat.card_le_card_of_injective f hinj
  exact Nat.le_antisymm h_le h_ge

/-- The `3 K_2` graph on `Fin 6` with disjoint edges `0-1`, `2-3`, `4-5`. -/
def threeK2Graph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 2 = j.val / 2
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `threeK2Graph`. -/
theorem threeK2Graph_def :
    threeK2Graph.Adj = fun i j : Fin 6 ↦ i ≠ j ∧ i.val / 2 = j.val / 2 := by rfl

/-- Adjacency characterization in `threeK2Graph`. -/
@[simp, grind =] theorem threeK2Graph_adj (i j : Fin 6) :
    threeK2Graph.Adj i j ↔ i ≠ j ∧ i.val / 2 = j.val / 2 := by rfl

/-- `threeK2Graph` has exactly `3` nontrivial connected components. -/
theorem natCard_nontrivial_components_threeK2Graph :
    Nat.card {c : threeK2Graph.ConnectedComponent // c.supp.Nontrivial} = 3 := by
  have hreach_div : ∀ {x y : Fin 6}, threeK2Graph.Reachable x y → x.val / 2 = y.val / 2 := by
    rintro x y ⟨p⟩
    induction p with | nil => rfl | cons h _ ih => rw [threeK2Graph_adj] at h; exact h.2.trans ih
  let g : Fin 3 → {c : threeK2Graph.ConnectedComponent // c.supp.Nontrivial} := fun k ↦
    let v₀ : Fin 6 := ⟨2 * k.val, by omega⟩; let v₁ : Fin 6 := ⟨2 * k.val + 1, by omega⟩
    have hadj : threeK2Graph.Adj v₀ v₁ := by
      rw [threeK2Graph_adj]; exact ⟨Fin.ne_of_val_ne (by simp [v₀, v₁]), by simp [v₀, v₁]; omega⟩
    ⟨threeK2Graph.connectedComponentMk v₀,
      ⟨v₀, rfl, v₁, (ConnectedComponent.mem_supp_congr_adj _ hadj).mp rfl, hadj.ne⟩⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨c, _⟩ ↦ ?_⟩
    · have hd := hreach_div (ConnectedComponent.exact (congrArg Subtype.val h :
          threeK2Graph.connectedComponentMk ⟨2 * k₁.val, by omega⟩ =
            threeK2Graph.connectedComponentMk ⟨2 * k₂.val, by omega⟩))
      exact Fin.ext (by simp only at hd; omega)
    · obtain ⟨x, rfl⟩ := c.exists_rep
      refine ⟨⟨x.val / 2, by omega⟩, Subtype.ext ?_⟩
      change threeK2Graph.connectedComponentMk ⟨2 * (x.val / 2), by omega⟩ =
        threeK2Graph.connectedComponentMk x
      rw [ConnectedComponent.eq]
      by_cases heven : x.val = 2 * (x.val / 2)
      · have hxeq : (⟨2 * (x.val / 2), by omega⟩ : Fin 6) = x := Fin.ext heven.symm; rw [hxeq]
      · exact ((threeK2Graph_adj _ _).mpr
          ⟨Fin.ne_of_val_ne (fun h ↦ heven h.symm), by simp⟩).reachable
  rw [Nat.card_congr (Equiv.ofBijective g hbij).symm, Nat.card_fin]

/-- **Negative representability witness**: `3 K_2` (`threeK2Graph`) has `3` nontrivial components
and is therefore not ternary Lyndon-word representable. -/
theorem not_isLyndonRepresentable_ternary_threeK2Graph :
    ¬ IsLyndonRepresentable (Fin 3) threeK2Graph :=
  not_isLyndonRepresentable_ternary_of_three_nontrivial_components
    (by rw [natCard_nontrivial_components_threeK2Graph]; omega)

end Lemma1

end Papers.arxiv_2205_13752
