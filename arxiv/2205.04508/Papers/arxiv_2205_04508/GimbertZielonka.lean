module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups", arXiv:2205.04508,
https://arxiv.org/abs/2205.04508. Original paper copyright (c) 2022 Alexander Kozachinskiy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2205_04508.WordsAndArenas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Set.Finite.Basic

/-!
# The Gimbert–Zielonka Bi-Positionality Theorem for Fairly Mixing Conditions

This module formalizes the Gimbert–Zielonka sufficiency theorem cited in
Section 2 of Alexander Kozachinskiy's paper *Energy Games over Totally Ordered Groups*
(`arXiv:2205.04508`): every fairly mixing winning condition over a finite color set is
half-positional and hence bi-positional on finite sink-free arenas.

The proof proceeds by strong induction on the total excess out-degree
`\sum_{v \in V} (\deg^+(v) - 1)` simultaneously for `W` and `Wᶜ`, splitting a multi-choice Alice
vertex `v₀` into a singleton-choice arena `A₁` and a complement-choice arena `A₂`, obtaining
positional winning strategies for Bob on `A₁` and `A₂`, and combining them via the three
Gimbert–Zielonka mixing axioms.

## Main declarations

* `Papers.arxiv_2205_04508.FairlyMixing.halfPositional`: every fairly mixing winning condition
  over a finite color set is half-positional.
* `Papers.arxiv_2205_04508.FairlyMixing.biPositional`: every fairly mixing winning condition
  over a finite color set is bi-positional.

## Source correspondence

* `main.tex` (`arXiv:2205.04508`, Section 2):
  * : `FairlyMixing.halfPositional`, `FairlyMixing.biPositional`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04508

/-! ### 1. Outgoing Edges, Excess Out-Degree, and Sub-Arenas -/

section SubArenas

variable {V C : Type*}

private def restrictAt (A : Arena V C) (v₀ : V) (S : Set (Edge V C)) : Arena V C where
  owner := A.owner
  edges := {e ∈ A.edges | e.source = v₀ → e ∈ S}

private lemma restrictAt_edges_subset (A : Arena V C) (v₀ : V) (S : Set (Edge V C)) :
    (restrictAt A v₀ S).edges ⊆ A.edges := fun _ h ↦ h.1

private lemma restrictAt_isLegalStrategy (A : Arena V C) (v₀ : V) (S : Set (Edge V C))
    {player : ParityPlayer} {τ : Strategy V C}
    (hτ : (restrictAt A v₀ S).IsLegalStrategy player τ) :
    A.IsLegalStrategy player τ := fun hist v hv ↦
  ⟨restrictAt_edges_subset A v₀ S (hτ hist v hv).1, (hτ hist v hv).2⟩

private lemma restrictAt_isLegalPositionalStrategy (A : Arena V C) (v₀ : V) (S : Set (Edge V C))
    {player : ParityPlayer} {σ : PositionalStrategy V C}
    (hσ : (restrictAt A v₀ S).IsLegalPositionalStrategy player σ) :
    A.IsLegalPositionalStrategy player σ := fun v hv ↦
  ⟨restrictAt_edges_subset A v₀ S (hσ v hv).1, (hσ v hv).2⟩

private noncomputable def outEdges [Fintype V] [Fintype C] (A : Arena V C) (v : V) :
    Finset (Edge V C) :=
  @Finset.filter (Edge V C) (fun e ↦ e ∈ A.edges ∧ e.source = v) (Classical.decPred _) Finset.univ

private lemma mem_outEdges [Fintype V] [Fintype C] {A : Arena V C} {v : V} {e : Edge V C} :
    e ∈ outEdges A v ↔ e ∈ A.edges ∧ e.source = v := by
  simp [outEdges]

private lemma outEdges_card_pos [Fintype V] [Fintype C] {A : Arena V C} (hSink : A.IsSinkFree)
    (v : V) : 0 < (outEdges A v).card :=
  let ⟨e, he, hsrc⟩ := hSink v; Finset.card_pos.mpr ⟨e, mem_outEdges.mpr ⟨he, hsrc⟩⟩

private lemma outEdges_restrictAt_of_ne [Fintype V] [Fintype C] (A : Arena V C) {v₀ v : V}
    (hv : v ≠ v₀) (S : Set (Edge V C)) :
    outEdges (restrictAt A v₀ S) v = outEdges A v := by
  ext e
  simp only [mem_outEdges, restrictAt, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨he, _⟩, hs⟩ ↦ ⟨he, hs⟩,
    fun ⟨he, hs⟩ ↦ ⟨⟨he, fun h0 ↦ absurd (hs.symm.trans h0) hv⟩, hs⟩⟩

private lemma outEdges_restrictAt_singleton [Fintype V] [Fintype C] {A : Arena V C} {v₀ : V}
    {e₀ : Edge V C} (he₀ : e₀ ∈ outEdges A v₀) :
    outEdges (restrictAt A v₀ {e₀}) v₀ = {e₀} := by
  obtain ⟨he₀_mem, he₀_src⟩ := mem_outEdges.mp he₀
  ext e
  simp only [mem_outEdges, restrictAt, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨⟨_, hS⟩, hs⟩ ↦ hS hs, by rintro rfl; exact ⟨⟨he₀_mem, fun _ ↦ rfl⟩, he₀_src⟩⟩

private lemma isSinkFree_restrictAt_singleton [Fintype V] [Fintype C] {A : Arena V C}
    (hSink : A.IsSinkFree) {v₀ : V} {e₀ : Edge V C} (he₀ : e₀ ∈ outEdges A v₀) :
    (restrictAt A v₀ {e₀}).IsSinkFree := fun v ↦ by
  rcases eq_or_ne v v₀ with rfl | hv
  · obtain ⟨he₀_mem, he₀_src⟩ := mem_outEdges.mp he₀
    exact ⟨e₀, ⟨he₀_mem, fun _ ↦ rfl⟩, he₀_src⟩
  · have hpos : 0 < (outEdges (restrictAt A v₀ {e₀}) v).card := by
      rw [outEdges_restrictAt_of_ne A hv]; exact outEdges_card_pos hSink v
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, mem_outEdges.mp he⟩

private lemma isSinkFree_restrictAt_compl [Fintype V] [Fintype C] {A : Arena V C}
    (hSink : A.IsSinkFree) {v₀ : V} {e₀ : Edge V C} (hcard : 2 ≤ (outEdges A v₀).card) :
    (restrictAt A v₀ {e | e ≠ e₀}).IsSinkFree := fun v ↦ by
  classical
  rcases eq_or_ne v v₀ with rfl | hv
  · have hpos : 0 < ((outEdges A v).erase e₀).card := by
      have hle : (outEdges A v).card - 1 ≤ ((outEdges A v).erase e₀).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨hne, he_mem⟩ := Finset.mem_erase.mp he
    obtain ⟨heA, hesrc⟩ := mem_outEdges.mp he_mem
    exact ⟨e, ⟨heA, fun _ ↦ hne⟩, hesrc⟩
  · have hpos : 0 < (outEdges (restrictAt A v₀ {e | e ≠ e₀}) v).card := by
      rw [outEdges_restrictAt_of_ne A hv]; exact outEdges_card_pos hSink v
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, mem_outEdges.mp he⟩

private noncomputable def totalExcess [Fintype V] [Fintype C] (A : Arena V C) : ℕ :=
  ∑ v : V, ((outEdges A v).card - 1)

private lemma totalExcess_swapPlayers [Fintype V] [Fintype C] (A : Arena V C) :
    totalExcess A.swapPlayers = totalExcess A := rfl

private lemma totalExcess_restrictAt_singleton_lt [Fintype V] [Fintype C] {A : Arena V C}
    {v₀ : V} (hcard : 2 ≤ (outEdges A v₀).card)
    {e₀ : Edge V C} (he₀ : e₀ ∈ outEdges A v₀) :
    totalExcess (restrictAt A v₀ {e₀}) < totalExcess A := by
  apply Finset.sum_lt_sum
  · intro v _
    rcases eq_or_ne v v₀ with rfl | hv
    · simp [outEdges_restrictAt_singleton he₀]
    · simp [outEdges_restrictAt_of_ne A hv]
  · refine ⟨v₀, Finset.mem_univ v₀, ?_⟩
    simp only [outEdges_restrictAt_singleton he₀, Finset.card_singleton]
    omega

private lemma totalExcess_restrictAt_compl_lt [Fintype V] [Fintype C] {A : Arena V C}
    {v₀ : V} (hcard : 2 ≤ (outEdges A v₀).card)
    {e₀ : Edge V C} (he₀ : e₀ ∈ outEdges A v₀) :
    totalExcess (restrictAt A v₀ {e | e ≠ e₀}) < totalExcess A := by
  classical
  have hsub_v₀ : (outEdges (restrictAt A v₀ {e | e ≠ e₀}) v₀).card < (outEdges A v₀).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨⟨heA, _⟩, hesrc⟩ := mem_outEdges.mp he
      exact mem_outEdges.mpr ⟨heA, hesrc⟩
    · have he₀' : e₀ ∈ outEdges (restrictAt A v₀ {e | e ≠ e₀}) v₀ := heq ▸ he₀
      obtain ⟨⟨_, hne⟩, hesrc⟩ := mem_outEdges.mp he₀'
      exact hne hesrc rfl
  apply Finset.sum_lt_sum
  · intro v _
    rcases eq_or_ne v v₀ with rfl | hv
    · omega
    · simp [outEdges_restrictAt_of_ne A hv]
  · exact ⟨v₀, Finset.mem_univ v₀, by omega⟩

end SubArenas

/-! ### 2. Play Splicing and Positional Cycle Concatenation -/

section PlaySplicing

variable {V C : Type*}

private def splicePlay (k : ℕ) (p q : ℕ → Edge V C) (n : ℕ) : Edge V C :=
  if n < k then p n else q (n - k)

private lemma splicePlay_lt {k : ℕ} {p q : ℕ → Edge V C} {n : ℕ} (h : n < k) :
    splicePlay k p q n = p n := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma splicePlay_ge {k : ℕ} {p q : ℕ → Edge V C} {n : ℕ} (h : k ≤ n) :
    splicePlay k p q n = q (n - k) := ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.not_lt.mpr h)

private lemma playColors_splicePlay (k : ℕ) (p q : ℕ → Edge V C) :
    playColors (splicePlay k p q) = prependWord (takeWord k (playColors p)) (playColors q) := by
  funext n
  by_cases hn : n < k
  · have hn' : n < (takeWord k (playColors p)).length := by simpa using hn
    rw [playColors_apply, splicePlay_lt hn, prependWord_lt hn', getElem_takeWord, playColors_apply]
  · have hge := Nat.not_lt.mp hn
    have hge' : (takeWord k (playColors p)).length ≤ n := by simpa using hge
    rw [playColors_apply, splicePlay_ge hge, prependWord_ge hge', length_takeWord, playColors_apply]

private lemma map_range_splicePlay_lt {k : ℕ} {p q : ℕ → Edge V C} {n : ℕ} (hn : n ≤ k) :
    (List.range n).map (splicePlay k p q) = (List.range n).map p := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    simp [splicePlay_lt (lt_of_lt_of_le hi1 hn)]

private lemma map_range_splicePlay_ge {k : ℕ} {p q : ℕ → Edge V C} {n : ℕ} (hn : k ≤ n) :
    (List.range n).map (splicePlay k p q) =
      (List.range k).map p ++ (List.range (n - k)).map q := by
  apply List.ext_getElem
  · simp [Nat.add_sub_cancel' hn]
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    by_cases hilt : i < k
    · rw [List.getElem_map, List.getElem_range, splicePlay_lt hilt,
        List.getElem_append_left (by simpa using hilt), List.getElem_map, List.getElem_range]
    · have hige := Nat.not_lt.mp hilt
      rw [List.getElem_map, List.getElem_range, splicePlay_ge hige,
        List.getElem_append_right (by simpa using hige), List.getElem_map, List.getElem_range]
      simp

private lemma isPlayFrom_splicePlay {A B : Arena V C} {s : V} {k : ℕ} {p q : ℕ → Edge V C}
    (hp : A.IsPlayFrom s p) (hB : ∀ i < k, p i ∈ B.edges)
    (hq : B.IsPlayFrom (p k).source q) :
    B.IsPlayFrom s (splicePlay k p q) := by
  refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
  · by_cases hk : 0 < k
    · rw [splicePlay_lt hk]; exact hp.1
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [splicePlay_ge (le_refl 0)]; exact hq.1.trans hp.1
  · by_cases hn : n < k
    · rw [splicePlay_lt hn]; exact hB n hn
    · rw [splicePlay_ge (Nat.not_lt.mp hn)]; exact (hq.2 (n - k)).1
  · by_cases hn1 : n + 1 < k
    · rw [splicePlay_lt hn1, splicePlay_lt (by omega)]; exact (hp.2 n).2
    · by_cases hnk : n + 1 = k
      · rw [splicePlay_ge (by omega), splicePlay_lt (by omega)]
        have hsub : n + 1 - k = 0 := by omega
        rw [hsub, hq.1, ← hnk]
        exact (hp.2 n).2
      · have hge : k ≤ n := by omega
        rw [splicePlay_ge (by omega), splicePlay_ge hge]
        have hsub : n + 1 - k = n - k + 1 := by omega
        rw [hsub]
        exact (hq.2 (n - k)).2

private def shiftStrat (pref : List (Edge V C)) (τ : Strategy V C) : Strategy V C :=
  fun hist v ↦ τ (pref ++ hist) v

private lemma shiftStrat_isLegalStrategy {B : Arena V C} {player : ParityPlayer}
    {τ : Strategy V C} (hτ : B.IsLegalStrategy player τ) (pref : List (Edge V C)) :
    B.IsLegalStrategy player (shiftStrat pref τ) :=
  fun hist v hv ↦ hτ (pref ++ hist) v hv

private def IsPosCycleAt (B : Arena V C) (τ : PositionalStrategy V C) (v₀ : V)
    (es : List (Edge V C)) : Prop :=
  ∃ hne : es ≠ [],
    (∀ i (hi : i < es.length), es[i] ∈ B.edges) ∧
    (es[0]'(List.length_pos_of_ne_nil hne)).source = v₀ ∧
    (es[es.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).target = v₀ ∧
    (∀ i (hi : i + 1 < es.length), (es[i + 1]).source = (es[i]).target) ∧
    (∀ i (hi : i < es.length), B.owner (es[i]).source = .adam → es[i] = τ (es[i]).source)

private lemma IsPosCycleAt.ne_nil {B : Arena V C} {τ : PositionalStrategy V C} {v₀ : V}
    {es : List (Edge V C)} (h : IsPosCycleAt B τ v₀ es) : es ≠ [] := h.1

private lemma IsPosCycleAt.color_ne_nil {B : Arena V C} {τ : PositionalStrategy V C} {v₀ : V}
    {es : List (Edge V C)} (h : IsPosCycleAt B τ v₀ es) : es.map Edge.color ≠ [] :=
  fun hm ↦ h.ne_nil (List.map_eq_nil_iff.mp hm)

private lemma IsPosCycleAt.step {B : Arena V C} {τ : PositionalStrategy V C} {v₀ : V}
    {es : List (Edge V C)} (h : IsPosCycleAt B τ v₀ es) (i : ℕ) (hi : i + 1 < es.length) :
    (es[i + 1]).source = (es[i]).target := h.2.2.2.2.1 i hi

private lemma IsPosCycleAt.conf {B : Arena V C} {τ : PositionalStrategy V C} {v₀ : V}
    {es : List (Edge V C)} (h : IsPosCycleAt B τ v₀ es) (i : ℕ) (hi : i < es.length)
    (hown : B.owner (es[i]).source = .adam) : es[i] = τ (es[i]).source :=
  h.2.2.2.2.2 i hi hown

private def blockOff {α : Type*} (cs : ℕ → List α) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockOff cs k j + (cs (k + j)).length

private lemma blockOff_succ_left {α : Type*} (cs : ℕ → List α) (k : ℕ) :
    ∀ j : ℕ, blockOff cs k (j + 1) = (cs k).length + blockOff cs (k + 1) j
  | 0 => by simp [blockOff]
  | j + 1 => by
    have ih := blockOff_succ_left cs k j
    have hidx : k + (j + 1) = k + 1 + j := by omega
    dsimp only [blockOff] at ih ⊢; rw [ih, hidx]; omega

private def getBlock {α : Type*} (cs : ℕ → List α) (hcs : ∀ k, cs k ≠ []) (k n : ℕ) : α :=
  if h : n < (cs k).length then (cs k)[n]
  else getBlock cs hcs (k + 1) (n - (cs k).length)
termination_by n
decreasing_by have := List.length_pos_of_ne_nil (hcs k); omega

private lemma getBlock_add_blockOff {α : Type*} (cs : ℕ → List α) (hcs : ∀ k, cs k ≠ []) :
    ∀ j k r (hr : r < (cs (k + j)).length),
      getBlock cs hcs k (blockOff cs k j + r) = (cs (k + j))[r]
  | 0, k, r, hr => by
    unfold getBlock
    simp only [blockOff, Nat.add_zero, zero_add] at hr ⊢
    exact dite_eq_left hr
  | j + 1, k, r, hr => by
    unfold getBlock
    have hstep := blockOff_succ_left cs k j
    have hlen_le : (cs k).length ≤ blockOff cs k (j + 1) + r := by rw [hstep]; omega
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hlen_le))]
    have hsub : blockOff cs k (j + 1) + r - (cs k).length = blockOff cs (k + 1) j + r := by
      rw [hstep]; omega
    rw [hsub]
    have hidx : k + 1 + j = k + (j + 1) := by omega
    have ih := getBlock_add_blockOff cs hcs j (k + 1) r (by rwa [hidx])
    simp only [hidx] at ih
    exact ih

private lemma le_length_flatten_range {α : Type*} (ys : ℕ → List α) (hys : ∀ n, ys n ≠ []) :
    ∀ N : ℕ, N ≤ ((List.range N).map ys).flatten.length
  | 0 => le_refl 0
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append]
    have := List.length_pos_of_ne_nil (hys N)
    have := le_length_flatten_range ys hys N
    omega

private lemma flattenBlocks_posCycles_not_mem {B : Arena V C} {W : Set (ℕ → C)}
    {τ : PositionalStrategy V C} {v₀ : V}
    (hτ : B.IsWinningPositionalStrategyFrom .adam W τ v₀)
    (cs : ℕ → List (List (Edge V C))) (hcs : ∀ k, cs k ≠ [])
    (hcyc : ∀ k, ∀ e ∈ cs k, IsPosCycleAt B τ v₀ e) :
    flattenInf (fun k ↦ ((cs k).map (List.map Edge.color)).flatten) (fun k h ↦ by
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (cs k) (hcs k)
      have hlen := congrArg List.length h
      simp only [List.length_flatten, List.length_nil] at hlen
      have hpos : 0 < (e.map Edge.color).length :=
        List.length_pos_of_ne_nil (hcyc k e he).color_ne_nil
      have hmem : (e.map Edge.color).length ∈
          ((cs k).map (List.map Edge.color)).map List.length :=
        List.mem_map.mpr ⟨e.map Edge.color, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
      have hle := List.le_sum_of_mem hmem
      rw [hlen] at hle
      omega) ∉ W := by
  have hcs_col_ne : ∀ k, ((cs k).map (List.map Edge.color)).flatten ≠ [] := by
    intro k h
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (cs k) (hcs k)
    have hlen := congrArg List.length h
    simp only [List.length_flatten, List.length_nil] at hlen
    have hpos : 0 < (e.map Edge.color).length :=
      List.length_pos_of_ne_nil (hcyc k e he).color_ne_nil
    have hmem : (e.map Edge.color).length ∈
        ((cs k).map (List.map Edge.color)).map List.length :=
      List.mem_map.mpr ⟨e.map Edge.color, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
    have hle := List.le_sum_of_mem hmem
    rw [hlen] at hle
    omega
  let es : ℕ → List (Edge V C) := getBlock cs hcs 0
  have hes : ∀ m, IsPosCycleAt B τ v₀ (es m) := fun m ↦ by
    have hex : ∀ n k, IsPosCycleAt B τ v₀ (getBlock cs hcs k n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro k
        unfold getBlock
        split_ifs with h
        · exact hcyc k _ (List.getElem_mem h)
        · have hpos : 0 < (cs k).length := List.length_pos_of_ne_nil (hcs k)
          exact ih (n - (cs k).length) (by omega) (k + 1)
    exact hex m 0
  have hne : ∀ m, es m ≠ [] := fun m ↦ (hes m).ne_nil
  let q : ℕ → Edge V C := getBlock es hne 0
  have hq_spec : ∀ n : ℕ, ∃ j r, ∃ hr : r < (es j).length,
      n = blockOff es 0 j + r ∧ q n = (es j)[r] := by
    intro n
    have hex : ∀ m k, ∃ d r, ∃ hr : r < (es (k + d)).length,
        m = blockOff es k d + r ∧ getBlock es hne k m = (es (k + d))[r] := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro k
        by_cases hm : m < (es k).length
        · refine ⟨0, m, by simpa using hm, by simp [blockOff], ?_⟩
          unfold getBlock
          simp [hm]
        · have hge := Nat.not_lt.mp hm
          have hpos : 0 < (es k).length := List.length_pos_of_ne_nil (hne k)
          obtain ⟨d, r, hr, hdecomp, hval⟩ := ih (m - (es k).length) (by omega) (k + 1)
          have hstep := blockOff_succ_left es k d
          have hidx : k + 1 + d = k + (d + 1) := by omega
          refine ⟨d + 1, r, by rwa [← hidx], ?_, ?_⟩
          · rw [hstep]; omega
          · unfold getBlock
            rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hm), hval]
            simp only [hidx]
    obtain ⟨j, r, hr, hdecomp, hval⟩ := hex n 0
    simp only [Nat.zero_add] at hr hdecomp hval
    exact ⟨j, r, hr, hdecomp, hval⟩
  have hq_play : B.IsPlayFrom v₀ q := by
    refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
    · have h0 : q 0 = (es 0)[0]'(List.length_pos_of_ne_nil (hne 0)) := by
        unfold q getBlock
        simp [List.length_pos_of_ne_nil (hne 0)]
      rw [h0]
      exact (hes 0).2.2.1
    · obtain ⟨j, r, hr, _, hval⟩ := hq_spec n
      rw [hval]
      exact (hes j).2.1 r hr
    · obtain ⟨j, r, hr, hdecomp, hval⟩ := hq_spec n
      rw [hval]
      by_cases hr1 : r + 1 < (es j).length
      · have hnext : q (n + 1) = (es j)[r + 1] := by
          have hgb := getBlock_add_blockOff es hne j 0 (r + 1) (by simpa using hr1)
          simp only [Nat.zero_add] at hgb
          have hidx : n + 1 = blockOff es 0 j + (r + 1) := by omega
          rw [hidx]
          exact hgb
        rw [hnext]
        exact (hes j).step r hr1
      · have hlast_idx : r = (es j).length - 1 := by omega
        have hnext : q (n + 1) = (es (j + 1))[0]'(List.length_pos_of_ne_nil (hne (j + 1))) := by
          have hgb := getBlock_add_blockOff es hne (j + 1) 0 0
            (by simpa using List.length_pos_of_ne_nil (hne (j + 1)))
          simp only [Nat.zero_add] at hgb
          have hidx : n + 1 = blockOff es 0 (j + 1) + 0 := by
            simp only [blockOff, Nat.zero_add]; omega
          rw [hidx]
          exact hgb
        rw [hnext, (hes (j + 1)).2.2.1]
        subst hlast_idx
        exact (hes j).2.2.2.1.symm
  have hq_fol : B.FollowsPositionalStrategy .adam τ q := fun n hown ↦ by
    obtain ⟨j, r, hr, _, hval⟩ := hq_spec n
    rw [hval] at hown ⊢
    exact (hes j).conf r hr hown
  have hpref_es : ∀ j : ℕ,
      (List.range (blockOff es 0 j)).map (fun n ↦ (q n).color) =
      ((List.range j).map (fun m ↦ (es m).map Edge.color)).flatten := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hrange : List.range (blockOff es 0 (j + 1)) =
          List.range (blockOff es 0 j) ++
            (List.range (es j).length).map (fun r ↦ blockOff es 0 j + r) := by
        simp only [blockOff, Nat.zero_add]; rw [List.range_add]
      rw [hrange, List.map_append, ih, List.range_succ, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton]
      congr 1
      apply List.ext_getElem
      · simp
      · intro r hr1 _
        simp only [List.length_map, List.length_range] at hr1
        rw [List.getElem_map, List.getElem_map, List.getElem_range]
        have hgb := getBlock_add_blockOff es hne j 0 r (by simpa using hr1)
        simp only [Nat.zero_add] at hgb
        simp [q, hgb]
  have hpref_cs : ∀ j : ℕ,
      ((List.range (blockOff cs 0 j)).map (fun m ↦ (es m).map Edge.color)).flatten =
      ((List.range j).map (fun k ↦ ((cs k).map (List.map Edge.color)).flatten)).flatten := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hrange : List.range (blockOff cs 0 (j + 1)) =
          List.range (blockOff cs 0 j) ++
            (List.range (cs j).length).map (fun r ↦ blockOff cs 0 j + r) := by
        simp only [blockOff, Nat.zero_add]; rw [List.range_add]
      rw [hrange, List.map_append, List.flatten_append, ih, List.range_succ, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton]
      congr 1
      have hmap_r : (List.range (cs j).length).map
          (fun r ↦ (es (blockOff cs 0 j + r)).map Edge.color) =
          (cs j).map (List.map Edge.color) := by
        apply List.ext_getElem
        · simp
        · intro r hr1 _
          simp only [List.length_map, List.length_range] at hr1
          rw [List.getElem_map, List.getElem_map, List.getElem_range]
          have hgb := getBlock_add_blockOff cs hcs j 0 r (by simpa using hr1)
          simp only [Nat.zero_add] at hgb
          simp [es, hgb]
      rw [List.map_map, Function.comp_def, hmap_r]
  have hq_col : playColors q =
      flattenInf (fun k ↦ ((cs k).map (List.map Edge.color)).flatten) hcs_col_ne := by
    funext m
    have hm_lt : m < ((List.range (m + 1)).map
        (fun k ↦ ((cs k).map (List.map Edge.color)).flatten)).flatten.length := by
      have := le_length_flatten_range
        (fun k ↦ ((cs k).map (List.map Edge.color)).flatten) hcs_col_ne (m + 1)
      omega
    have hs := flattenInf_split
      (fun k ↦ ((cs k).map (List.map Edge.color)).flatten) hcs_col_ne (m + 1)
    have hcomb : (List.range (blockOff es 0 (blockOff cs 0 (m + 1)))).map (fun n ↦ (q n).color) =
        ((List.range (m + 1)).map
          (fun k ↦ ((cs k).map (List.map Edge.color)).flatten)).flatten := by
      rw [hpref_es, hpref_cs]
    rw [← hs, ← hcomb]
    have hm_lt' : m < ((List.range (blockOff es 0 (blockOff cs 0 (m + 1)))).map
        (fun n ↦ (q n).color)).length := by
      rw [hcomb]; exact hm_lt
    rw [prependWord_lt hm_lt', List.getElem_map, List.getElem_range, playColors_apply]
  rw [← hq_col]
  exact ((B.isWinningPositionalStrategyFrom_adam_iff W τ v₀).mp hτ).2 q hq_play hq_fol

private lemma flattenInf_posCycles_not_mem {B : Arena V C} {W : Set (ℕ → C)}
    {τ : PositionalStrategy V C} {v₀ : V}
    (hτ : B.IsWinningPositionalStrategyFrom .adam W τ v₀)
    (es : ℕ → List (Edge V C)) (hes : ∀ k, IsPosCycleAt B τ v₀ (es k)) :
    flattenInf (fun k ↦ (es k).map Edge.color) (fun k ↦ (hes k).color_ne_nil) ∉ W := by
  have h := flattenBlocks_posCycles_not_mem hτ (fun k ↦ [es k]) (fun _ ↦ List.cons_ne_nil _ _)
    (fun k e he ↦ by simp only [List.mem_singleton] at he; exact he ▸ hes k)
  convert h using 2
  funext k
  simp

private lemma periodic_posCycle_not_mem {B : Arena V C} {W : Set (ℕ → C)}
    {τ : PositionalStrategy V C} {v₀ : V}
    (hτ : B.IsWinningPositionalStrategyFrom .adam W τ v₀)
    {c : List (Edge V C)} (hc : IsPosCycleAt B τ v₀ c) :
    periodicWord (c.map Edge.color) hc.color_ne_nil ∉ W := by
  have h := flattenInf_posCycles_not_mem hτ (fun _ ↦ c) (fun _ ↦ hc)
  rwa [flattenInf_const] at h

end PlaySplicing

/-! ### 3. Visit Indexing, Combined Bob Strategies, and Excursion Decomposition -/

section CombinedStrategy

variable {V C : Type*}

private noncomputable def firstVisitIdx (v₀ : V) : List V → Option ℕ
  | [] => none
  | u :: us => by
    classical
    exact if u = v₀ then some 0 else (firstVisitIdx v₀ us).map (· + 1)

private lemma firstVisitIdx_eq_none_iff (v₀ : V) (l : List V) :
    firstVisitIdx v₀ l = none ↔ v₀ ∉ l := by
  classical
  induction l with
  | nil => simp [firstVisitIdx]
  | cons u us ih =>
    simp only [firstVisitIdx, List.mem_cons, not_or]
    split_ifs with hu
    · subst hu; simp
    · simp [Option.map_eq_none_iff, ih, Ne.symm hu]

private lemma firstVisitIdx_eq_some_iff (v₀ : V) (l : List V) (k : ℕ) :
    firstVisitIdx v₀ l = some k ↔
      ∃ hk : k < l.length, l[k] = v₀ ∧ ∀ i (hi : i < k), l[i]'(lt_trans hi hk) ≠ v₀ := by
  classical
  induction l generalizing k with
  | nil => simp [firstVisitIdx]
  | cons u us ih =>
    simp only [firstVisitIdx]
    split_ifs with hu
    · constructor
      · rintro ⟨rfl⟩; exact ⟨Nat.zero_lt_succ _, hu, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      · rintro ⟨_, _, hmin⟩
        cases k with
        | zero => rfl
        | succ k' => exact absurd hu (hmin 0 (Nat.zero_lt_succ k'))
    · constructor
      · intro h
        obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hk'lt, hk'eq, hmin'⟩ := (ih k').mp hk'
        refine ⟨Nat.succ_lt_succ hk'lt, hk'eq, fun i hi ↦ ?_⟩
        cases i with
        | zero => exact hu
        | succ i' => exact hmin' i' (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hklt, hkeq, hmin⟩
        cases k with
        | zero => exact absurd hkeq hu
        | succ k' =>
          simp only [Option.map_eq_some_iff]
          exact ⟨k', (ih k').mpr ⟨Nat.lt_of_succ_lt_succ hklt, hkeq,
            fun i' hi' ↦ hmin (i' + 1) (Nat.succ_lt_succ hi')⟩, rfl⟩

private lemma firstVisitIdx_append_of_some {v₀ : V} {l₁ : List V} {k : ℕ}
    (h : firstVisitIdx v₀ l₁ = some k) (l₂ : List V) :
    firstVisitIdx v₀ (l₁ ++ l₂) = some k := by
  obtain ⟨hklt, hkeq, hmin⟩ := (firstVisitIdx_eq_some_iff v₀ l₁ k).mp h
  apply (firstVisitIdx_eq_some_iff v₀ (l₁ ++ l₂) k).mpr
  refine ⟨by simp only [List.length_append]; omega, ?_, fun i hi ↦ ?_⟩
  · rw [List.getElem_append_left hklt]; exact hkeq
  · rw [List.getElem_append_left (lt_trans hi hklt)]; exact hmin i hi

private noncomputable def switchAtFirstVisit (v₀ : V) (τ₁ τ₂ : Strategy V C) : Strategy V C :=
  fun hist v ↦ match firstVisitIdx v₀ (hist.map Edge.source ++ [v]) with
    | none => τ₁ hist v
    | some k => τ₂ (hist.drop k) v

private lemma switchAtFirstVisit_isLegal {A B : Arena V C} (hown_eq : B.owner = A.owner)
    (hB_sub : B.edges ⊆ A.edges) (v₀ : V) {τ₁ τ₂ : Strategy V C}
    (hτ₁ : B.IsLegalStrategy .adam τ₁) (hτ₂ : A.IsLegalStrategy .adam τ₂) :
    A.IsLegalStrategy .adam (switchAtFirstVisit v₀ τ₁ τ₂) := fun hist v hv ↦ by
  dsimp only [switchAtFirstVisit]
  cases firstVisitIdx v₀ (hist.map Edge.source ++ [v]) with
  | none => have h1 := hτ₁ hist v (hown_eq ▸ hv); exact ⟨hB_sub h1.1, h1.2⟩
  | some k => exact hτ₂ (hist.drop k) v hv

private lemma switchAtFirstVisit_wins {A : Arena V C} {W : Set (ℕ → C)}
    (hW : FairlyMixing W) (hASink : A.IsSinkFree) {v₀ : V} {S : Set (Edge V C)}
    {σ₁ : PositionalStrategy V C}
    (hσ₁ : (restrictAt A v₀ S).IsLegalPositionalStrategy .eve σ₁)
    {s : V} {τ₁ τ₂ : Strategy V C}
    (hτ₁ : (restrictAt A v₀ S).IsWinningStrategyFrom .adam W τ₁ s)
    (hτ₂ : A.IsWinningStrategyFrom .adam W τ₂ v₀) :
    A.IsWinningStrategyFrom .adam W (switchAtFirstVisit v₀ τ₁ τ₂) s := by
  let A₁ := restrictAt A v₀ S
  refine ⟨switchAtFirstVisit_isLegal (A := A) (B := A₁) rfl
    (restrictAt_edges_subset A v₀ S) v₀ hτ₁.1 hτ₂.1, fun p hp hfol ↦ ?_⟩
  by_cases hvis : ∃ n : ℕ, (p n).source = v₀
  · classical
    let k := Nat.find hvis
    have hk_src : (p k).source = v₀ := Nat.find_spec hvis
    have hk_min : ∀ i < k, (p i).source ≠ v₀ := fun i hi ↦ Nat.find_min hvis hi
    have hvisit_at : ∀ m ≥ k,
        firstVisitIdx v₀ (((List.range m).map p).map Edge.source ++ [(p m).source]) = some k := by
      intro m hm
      have h1 : ((List.range m).map p).map Edge.source ++ [(p m).source] =
          (List.range (m + 1)).map (fun i ↦ (p i).source) := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_map, Function.comp_def]
      have h2 : ((List.range k).map p).map Edge.source ++ [(p k).source] =
          (List.range (k + 1)).map (fun i ↦ (p i).source) := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_map, Function.comp_def]
      have hsplit : List.range (m + 1) =
          List.range (k + 1) ++ (List.range (m - k)).map (fun j ↦ k + 1 + j) := by
        have hsum : m + 1 = k + 1 + (m - k) := by omega
        rw [hsum, List.range_add]
      rw [h1, hsplit, List.map_append, ← h2]
      apply firstVisitIdx_append_of_some
      apply (firstVisitIdx_eq_some_iff v₀ _ k).mpr
      refine ⟨by simp, ?_, fun i hi ↦ ?_⟩
      · have hlen_k : (((List.range k).map p).map Edge.source).length ≤ k := by
          simp only [List.length_map, List.length_range, le_refl]
        rw [List.getElem_append_right hlen_k, List.getElem_singleton]
        exact hk_src
      · have hi' : i < (((List.range k).map p).map Edge.source).length := by
          simp only [List.length_map, List.length_range]; exact hi
        rw [List.getElem_append_left hi', List.getElem_map, List.getElem_map,
          List.getElem_range]
        exact hk_min i hi
    let q : ℕ → Edge V C := fun j ↦ p (k + j)
    have hq_play : A.IsPlayFrom v₀ q := hk_src ▸ hp.2.shift k
    have hq_fol : A.FollowsStrategy .adam τ₂ q := fun j hj ↦ by
      have hm := hfol (k + j) hj
      dsimp only [switchAtFirstVisit] at hm
      rw [hvisit_at (k + j) (Nat.le_add_right k j)] at hm
      dsimp only at hm
      have hdrop : ((List.range (k + j)).map p).drop k = (List.range j).map q := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.length_drop, List.length_map, List.length_range] at hi1
          rw [List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_map,
            List.getElem_range]
      rw [hdrop] at hm
      exact hm
    have hq_not : playColors q ∉ W := hτ₂.2 q hq_play hq_fol
    have hA1_edges : ∀ i < k, p i ∈ A₁.edges := fun i hi ↦
      ⟨(hp.2 i).1, fun h0 ↦ absurd h0 (hk_min i hi)⟩
    have hA1_fol_lt : ∀ i < k,
        A₁.owner (p i).source = .adam → p i = τ₁ ((List.range i).map p) (p i).source := by
      intro i hi hown
      have hm := hfol i hown
      dsimp only [switchAtFirstVisit] at hm
      have hnone : firstVisitIdx v₀ (((List.range i).map p).map Edge.source ++ [(p i).source]) =
          none := by
        rw [firstVisitIdx_eq_none_iff]
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, not_or,
          not_exists, not_and]
        exact ⟨fun _ ⟨m, hm_lt, hm⟩ hsrc ↦ hk_min m (lt_trans hm_lt hi) (hm ▸ hsrc),
          Ne.symm (hk_min i hi)⟩
      rw [hnone] at hm
      exact hm
    let σ₀ : Strategy V C := fun _ v ↦
      if h : A₁.owner v = .eve then σ₁ v else A.defaultEdge hASink v
    have hσ₀ : A₁.IsLegalStrategy .eve σ₀ := fun _ v hv ↦ by
      dsimp only [σ₀]
      rw [dite_eq_left hv]
      exact ⟨(hσ₁ v hv).1, (hσ₁ v hv).2⟩
    let τ₁_shift := shiftStrat ((List.range k).map p) τ₁
    have hτ₁_shift : A₁.IsLegalStrategy .adam τ₁_shift :=
      shiftStrat_isLegalStrategy hτ₁.1 _
    let q₁_tail := A₁.jointPlay σ₀ τ₁_shift v₀
    have hq₁_tail_play : A₁.IsPlayFrom (p k).source q₁_tail :=
      hk_src.symm ▸ A₁.isPlayFrom_jointPlay hσ₀ hτ₁_shift v₀
    have hq_tail_fol : A₁.FollowsStrategy .adam τ₁_shift q₁_tail :=
      A₁.followsStrategy_adam_jointPlay hσ₀ hτ₁_shift v₀
    let q₁ := splicePlay k p q₁_tail
    have hq₁_play : A₁.IsPlayFrom s q₁ := isPlayFrom_splicePlay hp hA1_edges hq₁_tail_play
    have hq₁_fol : A₁.FollowsStrategy .adam τ₁ q₁ := fun n hown ↦ by
      dsimp only [q₁] at hown ⊢
      by_cases hn : n < k
      · rw [map_range_splicePlay_lt (le_of_lt hn), splicePlay_lt hn]
        exact hA1_fol_lt n hn (by simpa [splicePlay_lt hn] using hown)
      · have hge := Nat.not_lt.mp hn
        rw [map_range_splicePlay_ge hge, splicePlay_ge hge]
        have hown' : A₁.owner (q₁_tail (n - k)).source = .adam := by
          simpa [splicePlay_ge hge] using hown
        exact hq_tail_fol (n - k) hown'
    have hq₁_not : playColors q₁ ∉ W := hτ₁.2 q₁ hq₁_play hq₁_fol
    rw [playColors_splicePlay] at hq₁_not
    intro hp_mem
    rw [← prependWord_takeWord_dropWord k (playColors p)] at hp_mem
    exact hq_not (hW.1 _ _ _ ⟨hq₁_not, hp_mem⟩).2
  · push Not at hvis
    have hp_A1 : A₁.IsPlayFrom s p :=
      ⟨hp.1, fun n ↦ ⟨⟨(hp.2 n).1, fun h0 ↦ absurd h0 (hvis n)⟩, (hp.2 n).2⟩⟩
    have hp_fol1 : A₁.FollowsStrategy .adam τ₁ p := fun n hown ↦ by
      have hm := hfol n hown
      dsimp only [switchAtFirstVisit] at hm
      have hnone : firstVisitIdx v₀ (((List.range n).map p).map Edge.source ++ [(p n).source]) =
          none := by
        rw [firstVisitIdx_eq_none_iff]
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, not_or,
          not_exists, not_and]
        exact ⟨fun _ ⟨m, _, hm⟩ hsrc ↦ hvis m (hm ▸ hsrc), Ne.symm (hvis n)⟩
      rw [hnone] at hm
      exact hm
    exact hτ₁.2 p hp_A1 hp_fol1

private noncomputable def lastVisitIdx (v₀ : V) : List V → Option ℕ
  | [] => none
  | u :: us => by
    classical
    exact match lastVisitIdx v₀ us with
    | some k => some (k + 1)
    | none => if u = v₀ then some 0 else none

private lemma lastVisitIdx_eq_none_iff (v₀ : V) (l : List V) :
    lastVisitIdx v₀ l = none ↔ v₀ ∉ l := by
  classical
  induction l with
  | nil => simp [lastVisitIdx]
  | cons u us ih =>
    simp only [lastVisitIdx, List.mem_cons, not_or]
    cases h : lastVisitIdx v₀ us with
    | some k =>
      simp only [reduceCtorEq, false_iff, not_and, not_not]
      intro _
      have hv : ¬ lastVisitIdx v₀ us = none := by simp [h]
      rw [ih] at hv; push Not at hv; exact hv
    | none =>
      split_ifs with hu
      · subst hu; simp
      · simp [ih.mp h, Ne.symm hu]

private lemma lastVisitIdx_eq_some_iff (v₀ : V) (l : List V) (k : ℕ) :
    lastVisitIdx v₀ l = some k ↔
      ∃ hk : k < l.length, l[k] = v₀ ∧
        ∀ i (_ : k < i) (hilt : i < l.length), l[i]'hilt ≠ v₀ := by
  classical
  induction l generalizing k with
  | nil => simp [lastVisitIdx]
  | cons u us ih =>
    simp only [lastVisitIdx]
    cases h : lastVisitIdx v₀ us with
    | some k' =>
      obtain ⟨hk'lt, hk'eq, hmax'⟩ := (ih k').mp h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨Nat.succ_lt_succ hk'lt, hk'eq, fun i hgt hilt ↦ ?_⟩
        cases i with
        | zero => omega
        | succ i' => exact hmax' i' (Nat.lt_of_succ_lt_succ hgt) (Nat.lt_of_succ_lt_succ hilt)
      · rintro ⟨hklt, hkeq, hmax⟩
        cases k with
        | zero => exact absurd hk'eq (hmax (k' + 1) (Nat.zero_lt_succ k') (Nat.succ_lt_succ hk'lt))
        | succ m =>
          congr 1
          have hm_iff := ih m; rw [h] at hm_iff
          exact Option.some.inj (hm_iff.mpr ⟨Nat.lt_of_succ_lt_succ hklt, hkeq, fun i' hgt hilt ↦
            hmax (i' + 1) (Nat.succ_lt_succ hgt) (Nat.succ_lt_succ hilt)⟩)
    | none =>
      have hnot : v₀ ∉ us := (lastVisitIdx_eq_none_iff v₀ us).mp h
      split_ifs with hu
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨Nat.zero_lt_succ _, hu, fun i hgt hilt ↦ ?_⟩
          cases i with
          | zero => omega
          | succ i' => exact fun heq ↦ hnot (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hilt))
        · rintro ⟨hklt, hkeq, _⟩
          cases k with
          | zero => rfl
          | succ k' =>
            exact absurd hkeq
              (fun heq ↦ hnot (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hklt)))
      · simp only [false_iff, not_exists, not_and]
        intro hklt hkeq _
        cases k with
        | zero => exact absurd hkeq hu
        | succ k' => exact hnot (hkeq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hklt))

private noncomputable def combineAtPositional (v₀ : V) (e₀ : Edge V C)
    (τ₁ τ₂ : PositionalStrategy V C) : Strategy V C :=
  fun hist v ↦
    by
      classical
      exact match lastVisitIdx v₀ (hist.map Edge.source) with
      | none => τ₁ v
      | some k =>
        if h : k < hist.length then
          if hist[k] = e₀ then τ₁ v else τ₂ v
        else τ₁ v

private lemma combineAtPositional_isLegal {A : Arena V C} (v₀ : V) (e₀ : Edge V C)
    {τ₁ τ₂ : PositionalStrategy V C}
    (hτ₁ : (restrictAt A v₀ {e₀}).IsLegalPositionalStrategy .adam τ₁)
    (hτ₂ : (restrictAt A v₀ {e | e ≠ e₀}).IsLegalPositionalStrategy .adam τ₂) :
    A.IsLegalStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) := fun hist v hv ↦ by
  classical
  dsimp only [combineAtPositional]
  cases lastVisitIdx v₀ (hist.map Edge.source) with
  | none =>
    have h1 := hτ₁ v hv
    exact ⟨restrictAt_edges_subset A v₀ {e₀} h1.1, h1.2⟩
  | some k =>
    by_cases hlen : k < hist.length
    · by_cases he₀ : hist[k] = e₀
      · simp [hlen, he₀, restrictAt_edges_subset A v₀ {e₀} (hτ₁ v hv).1, (hτ₁ v hv).2]
      · simp [hlen, he₀, restrictAt_edges_subset A v₀ {e | e ≠ e₀} (hτ₂ v hv).1, (hτ₂ v hv).2]
    · simp [hlen, restrictAt_edges_subset A v₀ {e₀} (hτ₁ v hv).1, (hτ₁ v hv).2]

private lemma combineAtPositional_step_eq {A : Arena V C} {v₀ : V} {e₀ : Edge V C}
    [DecidableEq (Edge V C)] {τ₁ τ₂ : PositionalStrategy V C} {p : ℕ → Edge V C}
    (hfol : A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) p)
    {a n : ℕ} (han : a < n) (ha : (p a).source = v₀)
    (hmid : ∀ i, a < i → i < n → (p i).source ≠ v₀)
    (hown : A.owner (p n).source = .adam) :
    p n = if p a = e₀ then τ₁ (p n).source else τ₂ (p n).source := by
  classical
  have hm := hfol n hown
  dsimp only [combineAtPositional] at hm
  have hlast : lastVisitIdx v₀ (((List.range n).map p).map Edge.source) = some a := by
    apply (lastVisitIdx_eq_some_iff v₀ _ a).mpr
    refine ⟨by simpa using han, ?_, fun i hgt hilt ↦ ?_⟩
    · simp [ha]
    · simp only [List.length_map, List.length_range] at hilt
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      exact hmid i hgt hilt
  have hlen : a < ((List.range n).map p).length := by simpa using han
  have hget : ((List.range n).map p)[a] = p a := by simp
  simp only [hlast, hlen, ↓reduceDIte, hget] at hm
  convert hm using 2

private lemma combineAtPositional_tail_not_mem {A : Arena V C} {W : Set (ℕ → C)} {v₀ : V}
    (hown₀ : A.owner v₀ = .eve) {e₀ : Edge V C} {τ₁ τ₂ : PositionalStrategy V C}
    (hτ₁ : (restrictAt A v₀ {e₀}).IsWinningPositionalStrategyFrom .adam W τ₁ v₀)
    (hτ₂ : (restrictAt A v₀ {e | e ≠ e₀}).IsWinningPositionalStrategyFrom .adam W τ₂ v₀)
    {p : ℕ → Edge V C} (hp : A.IsPlay p)
    (hfol : A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) p)
    {a : ℕ} (ha : (p a).source = v₀) (hrest : ∀ i, a < i → (p i).source ≠ v₀) :
    playColors (fun j ↦ p (a + j)) ∉ W := by
  classical
  let q : ℕ → Edge V C := fun j ↦ p (a + j)
  have hgen : ∀ (S : Set (Edge V C)) (τ : PositionalStrategy V C),
      p a ∈ S → (if p a = e₀ then τ₁ else τ₂) = τ →
      (restrictAt A v₀ S).IsWinningPositionalStrategyFrom .adam W τ v₀ →
      playColors q ∉ W := by
    intro S τ hpS hτ_eq hτ_win
    apply (((restrictAt A v₀ S).isWinningPositionalStrategyFrom_adam_iff W τ v₀).mp hτ_win).2 q
    · refine ⟨by simpa [q] using ha, fun j ↦ ⟨⟨(hp (a + j)).1, fun h0 ↦ ?_⟩, ?_⟩⟩
      · cases j with
        | zero => simpa [q] using hpS
        | succ j' => exact absurd h0 (hrest (a + (j' + 1)) (by omega))
      · simpa [q, Nat.add_assoc] using (hp (a + j)).2
    · intro j hj
      cases j with
      | zero =>
        dsimp only [restrictAt, q] at hj
        rw [Nat.add_zero, ha, hown₀] at hj
        cases hj
      | succ j' =>
        have hstep := combineAtPositional_step_eq hfol (by omega : a < a + (j' + 1)) ha
          (fun i hgt _ ↦ hrest i hgt) hj
        by_cases he₀ : p a = e₀
        · simp only [he₀, ↓reduceIte] at hstep hτ_eq
          rwa [← hτ_eq]
        · simp only [he₀, ↓reduceIte] at hstep hτ_eq
          rwa [← hτ_eq]
  by_cases he₀ : p a = e₀
  · exact hgen {e₀} τ₁ he₀ (ite_eq_left_iff.mpr fun h ↦ absurd he₀ h) hτ₁
  · exact hgen {e | e ≠ e₀} τ₂ he₀ (ite_eq_right_iff.mpr fun h ↦ absurd h he₀) hτ₂

private lemma combineAtPositional_excursion_isPosCycleAt {A : Arena V C} {v₀ : V}
    (hown₀ : A.owner v₀ = .eve) {e₀ : Edge V C} {τ₁ τ₂ : PositionalStrategy V C}
    {p : ℕ → Edge V C}
    (hp : A.IsPlay p) (hfol : A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) p)
    {a b : ℕ} (hab : a < b) (ha : (p a).source = v₀) (hb : (p b).source = v₀)
    (hmid : ∀ i, a < i → i < b → (p i).source ≠ v₀) :
    let seg := (List.range (b - a)).map (fun j ↦ p (a + j))
    (p a = e₀ → IsPosCycleAt (restrictAt A v₀ {e₀}) τ₁ v₀ seg) ∧
    (p a ≠ e₀ → IsPosCycleAt (restrictAt A v₀ {e | e ≠ e₀}) τ₂ v₀ seg) := by
  classical
  intro seg
  have hne : seg ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [seg, List.length_map, List.length_range, List.length_nil] at hlen
    omega
  have hsrc0 : (seg[0]'(List.length_pos_of_ne_nil hne)).source = v₀ := by
    simp [seg, ha]
  have hlast : (seg[seg.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos)).target = v₀ := by
    simp only [seg, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hidx : a + (b - a - 1) + 1 = b := by omega
    rw [← (hp (a + (b - a - 1))).2, hidx, hb]
  have hstep : ∀ i (hi : i + 1 < seg.length), (seg[i + 1]).source = (seg[i]).target := by
    intro i hi
    simp only [seg, List.getElem_map, List.getElem_range]
    have hidx : a + (i + 1) = a + i + 1 := by omega
    rw [hidx]
    exact (hp (a + i)).2
  have hgen : ∀ (S : Set (Edge V C)) (τ : PositionalStrategy V C),
      p a ∈ S → (if p a = e₀ then τ₁ else τ₂) = τ →
      IsPosCycleAt (restrictAt A v₀ S) τ v₀ seg := by
    intro S τ hpS hτ_eq
    refine ⟨hne, fun i hi ↦ ?_, hsrc0, hlast, hstep, fun i hi hown ↦ ?_⟩
    · simp only [seg, List.length_map, List.length_range] at hi
      simp only [seg, List.getElem_map, List.getElem_range]
      refine ⟨(hp (a + i)).1, fun h0 ↦ ?_⟩
      cases i with
      | zero => simpa using hpS
      | succ i' => exact absurd h0 (hmid (a + (i' + 1)) (by omega) (by omega))
    · simp only [seg, List.length_map, List.length_range] at hi
      simp only [seg, List.getElem_map, List.getElem_range] at hown ⊢
      cases i with
      | zero =>
        dsimp only [restrictAt] at hown
        rw [Nat.add_zero, ha, hown₀] at hown
        cases hown
      | succ i' =>
        dsimp only [restrictAt] at hown ⊢
        have hc := combineAtPositional_step_eq hfol (by omega : a < a + (i' + 1)) ha
          (fun m hgt hilt ↦ hmid m hgt (by omega)) hown
        by_cases he₀ : p a = e₀
        · simp only [he₀, ↓reduceIte] at hc hτ_eq
          rwa [← hτ_eq]
        · simp only [he₀, ↓reduceIte] at hc hτ_eq
          rwa [← hτ_eq]
  exact ⟨fun he₀ ↦ hgen {e₀} τ₁ he₀ (ite_eq_left_iff.mpr fun h ↦ absurd he₀ h),
    fun hne₀ ↦ hgen {e | e ≠ e₀} τ₂ hne₀ (ite_eq_right_iff.mpr fun h ↦ absurd h hne₀)⟩

private lemma combineAtPositional_follows_shift {A : Arena V C} {v₀ : V} (hown₀ : A.owner v₀ = .eve)
    {e₀ : Edge V C} {τ₁ τ₂ : PositionalStrategy V C} {p : ℕ → Edge V C}
    (hfol : A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) p)
    {b : ℕ} (hb : (p b).source = v₀) :
    A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) (fun j ↦ p (b + j)) := by
  classical
  intro n hown
  cases n with
  | zero =>
    exact absurd (hb ▸ hown₀) (by simp at hown; simp [hown])
  | succ n' =>
    have hpos : 0 < n' + 1 := Nat.zero_lt_succ n'
    let q : ℕ → Edge V C := fun j ↦ p (b + j)
    have hlast_q : ∃ r, lastVisitIdx v₀ (((List.range (n' + 1)).map q).map Edge.source) =
        some r := by
      cases h : lastVisitIdx v₀ (((List.range (n' + 1)).map q).map Edge.source) with
      | some r => exact ⟨r, rfl⟩
      | none =>
        have hnot := (lastVisitIdx_eq_none_iff v₀ _).mp h
        exact absurd (List.mem_map.mpr ⟨q 0, List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩,
          by simpa [q] using hb⟩) hnot
    obtain ⟨r, hr_eq⟩ := hlast_q
    obtain ⟨hr_lt, hr_src, hr_max⟩ := (lastVisitIdx_eq_some_iff v₀ _ r).mp hr_eq
    simp only [List.length_map, List.length_range] at hr_lt
    simp only [List.getElem_map, List.getElem_range] at hr_src
    have hstep_full := combineAtPositional_step_eq hfol (by omega : b + r < b + (n' + 1)) hr_src
      (fun i hgt hilt ↦ by
        have hsub_gt : r < i - b := by omega
        have hsub_lt : i - b < (((List.range (n' + 1)).map q).map Edge.source).length := by
          simp only [List.length_map, List.length_range]; omega
        have hm := hr_max (i - b) hsub_gt hsub_lt
        simp only [List.getElem_map, List.getElem_range, q] at hm
        have hidx : b + (i - b) = i := by omega
        rwa [hidx] at hm) hown
    have hm_q : combineAtPositional v₀ e₀ τ₁ τ₂ ((List.range (n' + 1)).map q) (q (n' + 1)).source =
        if p (b + r) = e₀ then τ₁ (q (n' + 1)).source else τ₂ (q (n' + 1)).source := by
      dsimp only [combineAtPositional]
      have hlen : r < ((List.range (n' + 1)).map q).length := by simpa using hr_lt
      have hget : ((List.range (n' + 1)).map q)[r] = p (b + r) := by simp [q]
      simp only [hr_eq, hlen, ↓reduceDIte, hget]
    dsimp only [q] at hm_q ⊢
    rw [hm_q]
    exact hstep_full

private lemma combineAtPositional_wins {A : Arena V C} {W : Set (ℕ → C)}
    (hW : FairlyMixing W) {v₀ : V} (hown₀ : A.owner v₀ = .eve)
    {e₀ : Edge V C} {τ₁ τ₂ : PositionalStrategy V C}
    (hτ₁ : (restrictAt A v₀ {e₀}).IsWinningPositionalStrategyFrom .adam W τ₁ v₀)
    (hτ₂ : (restrictAt A v₀ {e | e ≠ e₀}).IsWinningPositionalStrategyFrom .adam W τ₂ v₀) :
    A.IsWinningStrategyFrom .adam W (combineAtPositional v₀ e₀ τ₁ τ₂) v₀ := by
  classical
  let A₁ := restrictAt A v₀ {e₀}
  let A₂ := restrictAt A v₀ {e | e ≠ e₀}
  have hτ₁_leg : A₁.IsLegalPositionalStrategy .adam τ₁ :=
    ((A₁.isWinningPositionalStrategyFrom_adam_iff W τ₁ v₀).mp hτ₁).1
  have hτ₂_leg : A₂.IsLegalPositionalStrategy .adam τ₂ :=
    ((A₂.isWinningPositionalStrategyFrom_adam_iff W τ₂ v₀).mp hτ₂).1
  refine ⟨combineAtPositional_isLegal v₀ e₀ hτ₁_leg hτ₂_leg, fun p hp hfol ↦ ?_⟩
  let V₀ : Set ℕ := {n : ℕ | (p n).source = v₀}
  rcases Set.finite_or_infinite V₀ with hfin | hinf
  · have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr hp.1⟩
    let K := hfin.toFinset.max' hne
    have hK_src : (p K).source = v₀ := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hK_max : ∀ m > K, (p m).source ≠ v₀ := fun m hm hsrc ↦
      Nat.not_lt_of_ge (Finset.le_max' _ m (hfin.mem_toFinset.mpr hsrc)) hm
    have hfinite_ind : ∀ k : ℕ, ∀ q : ℕ → Edge V C,
        A.IsPlayFrom v₀ q → A.FollowsStrategy .adam (combineAtPositional v₀ e₀ τ₁ τ₂) q →
        (q k).source = v₀ → (∀ m > k, (q m).source ≠ v₀) → playColors q ∈ Wᶜ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro q hq_play hq_fol hqk hq_max
        by_cases hk0 : k = 0
        · subst hk0
          have htail := combineAtPositional_tail_not_mem hown₀ hτ₁ hτ₂ hq_play.2 hq_fol
            hq_play.1 hq_max
          have heq0 : (fun j ↦ q (0 + j)) = q := funext fun j ↦ by simp
          rwa [heq0] at htail
        · have hex : ∃ m, 0 < m ∧ (q m).source = v₀ := ⟨k, Nat.pos_of_ne_zero hk0, hqk⟩
          let b := Nat.find hex
          have hb_pos : 0 < b := (Nat.find_spec hex).1
          have hb_src : (q b).source = v₀ := (Nat.find_spec hex).2
          have hb_le : b ≤ k := Nat.find_min' hex ⟨Nat.pos_of_ne_zero hk0, hqk⟩
          have hb_mid : ∀ i, 0 < i → i < b → (q i).source ≠ v₀ := fun i hpos hilt hsrc ↦
            Nat.find_min hex hilt ⟨hpos, hsrc⟩
          let seg := (List.range b).map (fun j ↦ q (0 + j))
          have hcyc := combineAtPositional_excursion_isPosCycleAt hown₀ hq_play.2 hq_fol hb_pos
            hq_play.1 hb_src hb_mid
          have hper_not : periodicWord (seg.map Edge.color)
              (by
                intro h
                have hlen := congrArg List.length h
                simp only [seg, List.length_map, List.length_range, List.length_nil] at hlen
                omega) ∈ Wᶜ := by
            by_cases he₀q : q 0 = e₀
            · exact periodic_posCycle_not_mem hτ₁ (hcyc.1 he₀q)
            · exact periodic_posCycle_not_mem hτ₂ (hcyc.2 he₀q)
          let q' : ℕ → Edge V C := fun j ↦ q (b + j)
          have hq'_col : playColors q' ∈ Wᶜ :=
            ih (k - b) (by omega) q' (hb_src ▸ hq_play.2.shift b)
              (combineAtPositional_follows_shift hown₀ hq_fol hb_src)
              (by
                have hidx : b + (k - b) = k := by omega
                simpa [q', hidx] using hqk)
              (fun m hm ↦ hq_max (b + m) (by omega))
          have hcol_eq : playColors q = prependWord (seg.map Edge.color) (playColors q') := by
            have htake : seg.map Edge.color = takeWord b (playColors q) := by
              apply List.ext_getElem
              · simp [seg]
              · intro i hi1 _
                simp [seg]
            rw [htake]
            exact (prependWord_takeWord_dropWord b (playColors q)).symm
          rw [hcol_eq]
          exact hW.2.1 Wᶜ (by simp) _ _ _ ⟨hper_not, hq'_col⟩
    exact hfinite_ind K p hp hfol hK_src hK_max
  · have hnext : ∀ m : ℕ, ∃ k, m < k ∧ (p k).source = v₀ := fun m ↦ by
      obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt m
      exact ⟨k, hk_gt, hk_mem⟩
    let step (tm : ℕ) : ℕ :=
      @Nat.find (fun k ↦ tm < k ∧ (p k).source = v₀) (Classical.decPred _) (hnext tm)
    let hspec (tm : ℕ) :=
      @Nat.find_spec (fun k ↦ tm < k ∧ (p k).source = v₀) (Classical.decPred _) (hnext tm)
    let t : ℕ → ℕ := Nat.rec 0 (fun _ tm ↦ step tm)
    have ht_zero : t 0 = 0 := rfl
    have ht_lt : ∀ n, t n < t (n + 1) := fun n ↦ (hspec (t n)).1
    have ht_src : ∀ n, (p (t n)).source = v₀ := fun n ↦ by
      cases n with
      | zero => exact hp.1
      | succ n' => exact (hspec (t n')).2
    have ht_mid : ∀ n i, t n < i → i < t (n + 1) → (p i).source ≠ v₀ :=
      fun n i hgt hilt hsrc ↦
        @Nat.find_min (fun k ↦ t n < k ∧ (p k).source = v₀) (Classical.decPred _)
          (hnext (t n)) i hilt ⟨hgt, hsrc⟩
    let exc : ℕ → List (Edge V C) := fun n ↦
      (List.range (t (n + 1) - t n)).map (fun j ↦ p (t n + j))
    have hexc_ne : ∀ n, exc n ≠ [] := fun n h ↦ by
      have hlen := congrArg List.length h
      simp only [exc, List.length_map, List.length_range, List.length_nil] at hlen
      have := ht_lt n
      omega
    have hexc_col_ne : ∀ n, (exc n).map Edge.color ≠ [] :=
      fun n hm ↦ hexc_ne n (List.map_eq_nil_iff.mp hm)
    let lbl : ℕ → Bool := fun n ↦ decide (p (t n) = e₀)
    have hexc_cyc : ∀ n,
        (lbl n = true → IsPosCycleAt A₁ τ₁ v₀ (exc n)) ∧
        (lbl n = false → IsPosCycleAt A₂ τ₂ v₀ (exc n)) := fun n ↦ by
      have hc := combineAtPositional_excursion_isPosCycleAt hown₀ hp.2 hfol (ht_lt n)
        (ht_src n) (ht_src (n + 1)) (ht_mid n)
      refine ⟨fun h1 ↦ hc.1 (of_decide_eq_true h1), fun h2 ↦ hc.2 (of_decide_eq_false h2)⟩
    have hplay_eq : playColors p = flattenInf (fun n ↦ (exc n).map Edge.color) hexc_col_ne := by
      have hpref : ∀ N : ℕ,
          ((List.range N).map (fun n ↦ (exc n).map Edge.color)).flatten =
          takeWord (t N) (playColors p) := by
        intro N
        induction N with
        | zero => rfl
        | succ N ihN =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, ihN]
          apply List.ext_getElem
          · simp only [List.length_append, length_takeWord, List.length_map, exc,
              List.length_range]
            have := ht_lt N
            omega
          · intro i hi1 _
            simp only [List.length_append, length_takeWord, List.length_map, exc,
              List.length_range] at hi1
            have htN_lt : t N < t (N + 1) := ht_lt N
            have hsum : t N + (t (N + 1) - t N) = t (N + 1) :=
              Nat.add_sub_of_le (le_of_lt htN_lt)
            rw [hsum] at hi1
            rcases lt_or_ge i (t N) with hilt | hige0
            · have hi_lt1 : i < (takeWord (t N) (playColors p)).length := by
                rw [length_takeWord]; exact hilt
              have hi_lt2 : i < (takeWord (t (N + 1)) (playColors p)).length := by
                rw [length_takeWord]; exact hi1
              rw [List.getElem_append, dite_eq_left hi_lt1, getElem_takeWord hi_lt1,
                getElem_takeWord hi_lt2]
            · have hige : (takeWord (t N) (playColors p)).length ≤ i := by
                rw [length_takeWord]; exact hige0
              have hi_lt2 : i < (takeWord (t (N + 1)) (playColors p)).length := by
                rw [length_takeWord]; exact hi1
              rw [List.getElem_append, getElem_takeWord hi_lt2]
              split_ifs with hlt
              · exact absurd hlt (Nat.not_lt.mpr hige)
              · simp only [length_takeWord, exc, List.getElem_map, List.getElem_range,
                  playColors_apply]
                congr 2; omega
      funext m
      have hm_lt : m < t (m + 1) := by
        have ht_ge : ∀ N, N ≤ t N := fun N ↦ by
          induction N with
          | zero => exact le_refl 0
          | succ N ihN => have := ht_lt N; omega
        have := ht_ge (m + 1)
        omega
      have hs := flattenInf_split (fun n ↦ (exc n).map Edge.color) hexc_col_ne (m + 1)
      rw [← hs, hpref (m + 1), prependWord_lt (by simpa using hm_lt),
        getElem_takeWord (by simpa using hm_lt)]
    rw [hplay_eq]
    by_cases hev : ∃ N : ℕ, ∀ m ≥ N, lbl m = lbl N
    · obtain ⟨N, hN⟩ := hev
      have htail_not : flattenInf (fun k ↦ (exc (N + k)).map Edge.color)
          (fun k ↦ hexc_col_ne (N + k)) ∈ Wᶜ := by
        cases hlbl : lbl N with
        | true =>
          exact flattenInf_posCycles_not_mem hτ₁ (fun k ↦ exc (N + k))
            (fun k ↦ (hexc_cyc (N + k)).1 ((hN (N + k) (Nat.le_add_right N k)).trans hlbl))
        | false =>
          exact flattenInf_posCycles_not_mem hτ₂ (fun k ↦ exc (N + k))
            (fun k ↦ (hexc_cyc (N + k)).2 ((hN (N + k) (Nat.le_add_right N k)).trans hlbl))
      have hpref_ind : ∀ M : ℕ,
          flattenInf (fun k ↦ (exc (M + k)).map Edge.color) (fun k ↦ hexc_col_ne (M + k)) ∈ Wᶜ →
          flattenInf (fun n ↦ (exc n).map Edge.color) hexc_col_ne ∈ Wᶜ := by
        intro M
        induction M with
        | zero =>
          intro h; convert h using 2; funext k; simp
        | succ M ihM =>
          intro hM1
          apply ihM
          have hper_M : periodicWord ((exc M).map Edge.color) (hexc_col_ne M) ∈ Wᶜ := by
            cases hlbl : lbl M with
            | true => exact periodic_posCycle_not_mem hτ₁ ((hexc_cyc M).1 hlbl)
            | false => exact periodic_posCycle_not_mem hτ₂ ((hexc_cyc M).2 hlbl)
          have hsplit := flattenInf_eq_prependWord (fun k ↦ (exc (M + k)).map Edge.color)
            (fun k ↦ hexc_col_ne (M + k))
          rw [hsplit]
          simp only [Nat.add_zero]
          refine hW.2.1 Wᶜ (by simp) _ _ _ ⟨hper_M, ?_⟩
          convert hM1 using 2; funext k; congr 2
          have hidx : M + (k + 1) = M + 1 + k := by omega
          rw [hidx]
      exact hpref_ind N htail_not
    · push Not at hev
      let P : ℕ → ℕ → Prop := fun i m ↦ i < m ∧ lbl m ≠ lbl i
      have halt : ∀ i : ℕ, ∃ m, P i m := fun i ↦ by
        obtain ⟨m, hm_ge, hm_ne⟩ := hev i
        exact ⟨m, Nat.lt_of_le_of_ne hm_ge (fun h ↦ hm_ne (congrArg lbl h.symm)), hm_ne⟩
      let r : ℕ → ℕ := Nat.rec 0 (fun _ rk ↦ @Nat.find (P rk) (Classical.decPred _) (halt rk))
      have hr_zero : r 0 = 0 := rfl
      have hr_lt : ∀ k, r k < r (k + 1) := fun k ↦
        (@Nat.find_spec (P (r k)) (Classical.decPred _) (halt (r k))).1
      have hr_const : ∀ k m, r k ≤ m → m < r (k + 1) → lbl m = lbl (r k) := fun k m hge hilt ↦
        (eq_or_ne m (r k)).elim (fun h ↦ h ▸ rfl) fun hne ↦ Classical.byContradiction fun hne_lbl ↦
          @Nat.find_min (P (r k)) (Classical.decPred _) (halt (r k)) m hilt ⟨by omega, hne_lbl⟩
      have hr_flip : ∀ k, lbl (r (k + 1)) = !(lbl (r k)) := fun k ↦ by
        have hne : lbl (r (k + 1)) ≠ lbl (r k) :=
          (@Nat.find_spec (P (r k)) (Classical.decPred _) (halt (r k))).2
        cases h1 : lbl (r k) <;> cases h2 : lbl (r (k + 1))
        · exact absurd (h2.trans h1.symm) hne
        · rfl
        · rfl
        · exact absurd (h2.trans h1.symm) hne
      have hr_parity : ∀ k, lbl (r (2 * k)) = lbl 0 ∧ lbl (r (2 * k + 1)) = !(lbl 0) := by
        intro k
        induction k with
        | zero => simp [hr_zero, hr_flip 0]
        | succ k ihk =>
          have heven : lbl (r (2 * (k + 1))) = lbl 0 := by
            have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [h2, hr_flip (2 * k + 1), ihk.2, Bool.not_not]
          refine ⟨heven, ?_⟩
          have h1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := rfl
          rw [h1, hr_flip (2 * (k + 1)), heven]
      let blocks : ℕ → List (List (Edge V C)) := fun k ↦
        (List.range (r (k + 1) - r k)).map (fun j ↦ exc (r k + j))
      have hblocks_ne : ∀ k, blocks k ≠ [] := fun k h ↦ by
        have hlen := congrArg List.length h
        simp only [blocks, List.length_map, List.length_range, List.length_nil] at hlen
        have := hr_lt k; omega
      let ys : ℕ → List C := fun k ↦ ((blocks k).map (List.map Edge.color)).flatten
      have hys_ne : ∀ k, ys k ≠ [] := fun k h ↦ by
        have hlen := congrArg List.length h
        simp only [ys, List.length_flatten, List.length_nil] at hlen
        have hrk_pos : 0 < r (k + 1) - r k := by have := hr_lt k; omega
        have hmem_exc : exc (r k) ∈ blocks k :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr hrk_pos, by simp⟩
        have hmem_map : (exc (r k)).map Edge.color ∈ (blocks k).map (List.map Edge.color) :=
          List.mem_map.mpr ⟨exc (r k), hmem_exc, rfl⟩
        have hpos : 0 < ((exc (r k)).map Edge.color).length :=
          List.length_pos_of_ne_nil (hexc_col_ne (r k))
        have hle : ((exc (r k)).map Edge.color).length ≤
            (((blocks k).map (List.map Edge.color)).map List.length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_map, rfl⟩)
        omega
      have hys_eq :
          flattenInf (fun n ↦ (exc n).map Edge.color) hexc_col_ne = flattenInf ys hys_ne := by
        have hpref_y : ∀ N : ℕ,
            ((List.range N).map ys).flatten =
            ((List.range (r N)).map (fun n ↦ (exc n).map Edge.color)).flatten := by
          intro N
          induction N with
          | zero => simp [hr_zero]
          | succ N ihN =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, ihN]
            have hsum : r (N + 1) = r N + (r (N + 1) - r N) := by have := hr_lt N; omega
            conv_rhs => rw [hsum, List.range_add, List.map_append, List.flatten_append]
            congr 1
            simp [ys, blocks, List.map_map, Function.comp_def]
        funext m
        have hm_lt : m < ((List.range (m + 1)).map ys).flatten.length := by
          have := le_length_flatten_range ys hys_ne (m + 1); omega
        have hs1 := flattenInf_split (fun n ↦ (exc n).map Edge.color) hexc_col_ne (r (m + 1))
        have hs2 := flattenInf_split ys hys_ne (m + 1)
        rw [← hs1, ← hs2, hpref_y (m + 1)]
        have hm_lt' : m < ((List.range (r (m + 1))).map
            (fun n ↦ (exc n).map Edge.color)).flatten.length := by
          rw [← hpref_y (m + 1)]; exact hm_lt
        rw [prependWord_lt hm_lt', prependWord_lt hm_lt']
      rw [hys_eq]
      have hblock_cyc : ∀ k,
          (lbl (r k) = true → ∀ e ∈ blocks k, IsPosCycleAt A₁ τ₁ v₀ e) ∧
          (lbl (r k) = false → ∀ e ∈ blocks k, IsPosCycleAt A₂ τ₂ v₀ e) := fun k ↦ by
        refine ⟨fun h1 e he ↦ ?_, fun h2 e he ↦ ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
          rw [List.mem_range] at hj
          exact (hexc_cyc (r k + j)).1 ((hr_const k (r k + j) (by omega) (by omega)).trans h1)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
          rw [List.mem_range] at hj
          exact (hexc_cyc (r k + j)).2 ((hr_const k (r k + j) (by omega) (by omega)).trans h2)
      have hys_per : ∀ k, periodicWord (ys k) (hys_ne k) ∈ Wᶜ := fun k ↦ by
        rw [← flattenInf_const (ys k) (hys_ne k)]
        cases hlbl : lbl (r k) with
        | true =>
          exact flattenBlocks_posCycles_not_mem hτ₁ (fun _ ↦ blocks k)
            (fun _ ↦ hblocks_ne k) (fun _ ↦ (hblock_cyc k).1 hlbl)
        | false =>
          exact flattenBlocks_posCycles_not_mem hτ₂ (fun _ ↦ blocks k)
            (fun _ ↦ hblocks_ne k) (fun _ ↦ (hblock_cyc k).2 hlbl)
      have hys_even : flattenInf (fun k ↦ ys (2 * k)) (fun k ↦ hys_ne (2 * k)) ∈ Wᶜ := by
        cases hlbl0 : lbl 0 with
        | true =>
          exact flattenBlocks_posCycles_not_mem hτ₁ (fun k ↦ blocks (2 * k))
            (fun k ↦ hblocks_ne (2 * k))
            (fun k ↦ (hblock_cyc (2 * k)).1 ((hr_parity k).1.trans hlbl0))
        | false =>
          exact flattenBlocks_posCycles_not_mem hτ₂ (fun k ↦ blocks (2 * k))
            (fun k ↦ hblocks_ne (2 * k))
            (fun k ↦ (hblock_cyc (2 * k)).2 ((hr_parity k).1.trans hlbl0))
      have hys_odd : flattenInf (fun k ↦ ys (2 * k + 1)) (fun k ↦ hys_ne (2 * k + 1)) ∈ Wᶜ := by
        cases hlbl0 : lbl 0 with
        | true =>
          exact flattenBlocks_posCycles_not_mem hτ₂ (fun k ↦ blocks (2 * k + 1))
            (fun k ↦ hblocks_ne (2 * k + 1))
            (fun k ↦ (hblock_cyc (2 * k + 1)).2 (by simp [(hr_parity k).2, hlbl0]))
        | false =>
          exact flattenBlocks_posCycles_not_mem hτ₁ (fun k ↦ blocks (2 * k + 1))
            (fun k ↦ hblocks_ne (2 * k + 1))
            (fun k ↦ (hblock_cyc (2 * k + 1)).1 (by simp [(hr_parity k).2, hlbl0]))
      exact hW.2.2 Wᶜ (by simp) ys hys_ne ⟨hys_even, hys_odd, hys_per⟩

end CombinedStrategy

/-! ### 4. Main Theorems: Half-Positionality and Bi-Positionality -/

section MainTheorems

private lemma not_isWinningPositionalStrategyFrom_restrictAt_eve {V C : Type*} {B : Arena V C}
    {W : Set (ℕ → C)} {v₀ : V} (hv₀_own : B.owner v₀ = .eve) {S : Set (Edge V C)}
    {σ : PositionalStrategy V C} (hσ : (restrictAt B v₀ S).IsLegalPositionalStrategy .eve σ)
    {s : V} (hs : ¬ B.IsWinningPositionalStrategyFrom .eve W σ s) :
    ¬ (restrictAt B v₀ S).IsWinningPositionalStrategyFrom .eve W σ s := fun h1 ↦ hs <|
  (B.isWinningPositionalStrategyFrom_eve_iff W σ s).mpr
    ⟨restrictAt_isLegalPositionalStrategy B v₀ S hσ, fun p hp hfol ↦
      (((restrictAt B v₀ S).isWinningPositionalStrategyFrom_eve_iff W σ s).mp h1).2 p
        ⟨hp.1, fun k ↦ ⟨⟨(hp.2 k).1, fun h0 ↦ by
          have hown_k : B.owner (p k).source = .eve := h0 ▸ hv₀_own
          rw [hfol k hown_k]; exact (hσ _ hown_k).1.2 ((hσ _ hown_k).2.trans h0)⟩, (hp.2 k).2⟩⟩
        hfol⟩

private lemma halfPositional_of_subarena_win {V C : Type*}
    {W : Set (ℕ → C)} (hW : FairlyMixing W) {B : Arena V C}
    {v₀ : V} (hv₀_own : B.owner v₀ = .eve) (S : Set (Edge V C))
    (hSubSink : (restrictAt B v₀ S).IsSinkFree)
    {σ_sub : PositionalStrategy V C}
    (hσ_leg : (restrictAt B v₀ S).IsLegalPositionalStrategy .eve σ_sub)
    (hσ_win : ∀ s : V, ¬ (restrictAt B v₀ S).IsWinningPositionalStrategyFrom .eve W σ_sub s →
      (restrictAt B v₀ S).WinsFrom .adam W s)
    (hwin_v₀ : (restrictAt B v₀ S).IsWinningPositionalStrategyFrom .eve W σ_sub v₀) :
    ∃ σ : PositionalStrategy V C, B.IsLegalPositionalStrategy .eve σ ∧
      ∀ s : V, ¬ B.IsWinningPositionalStrategyFrom .eve W σ s → B.WinsFrom .adam W s := by
  let A_sub := restrictAt B v₀ S
  refine ⟨σ_sub, restrictAt_isLegalPositionalStrategy B v₀ S hσ_leg, fun s hs ↦ ?_⟩
  obtain ⟨τ_sub, hτ_leg, hτ_win⟩ :=
    hσ_win s (not_isWinningPositionalStrategyFrom_restrictAt_eve hv₀_own hσ_leg hs)
  refine ⟨τ_sub, restrictAt_isLegalStrategy B v₀ S hτ_leg, fun p hp hfol ↦ ?_⟩
  by_cases hvis : ∃ k : ℕ, (p k).source = v₀
  · classical
    let k := Nat.find hvis
    have hk_src : (p k).source = v₀ := Nat.find_spec hvis
    have hk_min : ∀ i < k, (p i).source ≠ v₀ := fun i hi ↦ Nat.find_min hvis hi
    have hsub_edges : ∀ i < k, p i ∈ A_sub.edges := fun i hi ↦
      ⟨(hp.2 i).1, fun h0 ↦ absurd h0 (hk_min i hi)⟩
    let σ' : Strategy V C := fun _ v ↦
      if h : A_sub.owner v = .eve then σ_sub v else A_sub.defaultEdge hSubSink v
    have hσ' : A_sub.IsLegalStrategy .eve σ' := fun _ v hv ↦ by
      dsimp only [σ']; rw [dite_eq_left hv]; exact ⟨(hσ_leg v hv).1, (hσ_leg v hv).2⟩
    let τ_shift := shiftStrat ((List.range k).map p) τ_sub
    have hτ_shift : A_sub.IsLegalStrategy .adam τ_shift := shiftStrat_isLegalStrategy hτ_leg _
    let q_tail := A_sub.jointPlay σ' τ_shift v₀
    have hq_tail_play : A_sub.IsPlayFrom (p k).source q_tail :=
      hk_src.symm ▸ A_sub.isPlayFrom_jointPlay hσ' hτ_shift v₀
    have hq_tail_eve : A_sub.FollowsPositionalStrategy .eve σ_sub q_tail := fun j hj ↦ by
      have hstep := A_sub.followsStrategy_eve_jointPlay hσ' hτ_shift v₀ j hj
      dsimp only [σ'] at hstep; rwa [dite_eq_left hj] at hstep
    have hq_tail_adam : A_sub.FollowsStrategy .adam τ_shift q_tail :=
      A_sub.followsStrategy_adam_jointPlay hσ' hτ_shift v₀
    have hβ_mem : playColors q_tail ∈ W :=
      ((A_sub.isWinningPositionalStrategyFrom_eve_iff W σ_sub v₀).mp hwin_v₀).2
        q_tail (A_sub.isPlayFrom_jointPlay hσ' hτ_shift v₀) hq_tail_eve
    let q := splicePlay k p q_tail
    have hq_play : A_sub.IsPlayFrom s q := isPlayFrom_splicePlay hp hsub_edges hq_tail_play
    have hq_fol : A_sub.FollowsStrategy .adam τ_sub q := fun m hown ↦ by
      dsimp only [q] at hown ⊢
      by_cases hm : m < k
      · rw [map_range_splicePlay_lt (le_of_lt hm), splicePlay_lt hm]
        rw [splicePlay_lt hm] at hown
        exact hfol m hown
      · have hge := Nat.not_lt.mp hm
        rw [map_range_splicePlay_ge hge, splicePlay_ge hge]
        have hown' : A_sub.owner (q_tail (m - k)).source = .adam := by
          simpa [splicePlay_ge hge] using hown
        exact hq_tail_adam (m - k) hown'
    have hq_not : playColors q ∉ W := hτ_win q hq_play hq_fol
    rw [playColors_splicePlay] at hq_not
    have hp_eq : playColors p =
        prependWord (takeWord k (playColors p)) (dropWord k (playColors p)) :=
      (prependWord_takeWord_dropWord k (playColors p)).symm
    intro hp_mem; rw [hp_eq] at hp_mem
    exact (hW.1 _ _ _ ⟨hq_not, hp_mem⟩).1 hβ_mem
  · push Not at hvis
    have hp_sub : A_sub.IsPlayFrom s p :=
      ⟨hp.1, fun k ↦ ⟨⟨(hp.2 k).1, fun h0 ↦ absurd h0 (hvis k)⟩, (hp.2 k).2⟩⟩
    exact hτ_win p hp_sub hfol

private lemma halfPositional_and_bobPositional_of_fintype {V C : Type*} [Fintype V] [Fintype C] :
    ∀ (n : ℕ) {W : Set (ℕ → C)}, FairlyMixing W →
      ∀ (B : Arena V C), B.IsSinkFree → totalExcess B ≤ n →
        (∃ σ : PositionalStrategy V C, B.IsLegalPositionalStrategy .eve σ ∧
          ∀ s : V, ¬ B.IsWinningPositionalStrategyFrom .eve W σ s → B.WinsFrom .adam W s) ∧
        (∀ s : V, B.WinsFrom .adam W s →
          ∃ τ : PositionalStrategy V C, B.IsWinningPositionalStrategyFrom .adam W τ s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hHalfStep : ∀ {W : Set (ℕ → C)}, FairlyMixing W →
        ∀ (B : Arena V C), B.IsSinkFree → totalExcess B ≤ n →
          ∃ σ : PositionalStrategy V C, B.IsLegalPositionalStrategy .eve σ ∧
            ∀ s : V, ¬ B.IsWinningPositionalStrategyFrom .eve W σ s → B.WinsFrom .adam W s := by
      intro W hW B hBSink hmeas
      by_cases hzero : ∀ v : V, B.owner v = .eve → (outEdges B v).card = 1
      · let σ : PositionalStrategy V C := fun v ↦ B.defaultEdge hBSink v
        have hσ_leg : B.IsLegalPositionalStrategy .eve σ :=
          fun v _ ↦ ⟨B.defaultEdge_mem hBSink v, B.defaultEdge_source hBSink v⟩
        refine ⟨σ, hσ_leg, fun s hs ↦ ?_⟩
        rw [B.isWinningPositionalStrategyFrom_eve_iff W σ s] at hs; push Not at hs
        obtain ⟨p, hp_play, hp_fol, _⟩ := hs hσ_leg
        classical
        let τ : Strategy V C := fun hist v ↦
          if h : ∃ k : ℕ, (List.range k).map p = hist ∧ (p k).source = v then p h.choose
          else B.defaultEdge hBSink v
        have hτ_leg : B.IsLegalStrategy .adam τ := fun hist v _ ↦ by
          dsimp only [τ]; split_ifs with h
          · exact ⟨(hp_play.2 h.choose).1, h.choose_spec.2⟩
          · exact ⟨B.defaultEdge_mem hBSink v, B.defaultEdge_source hBSink v⟩
        refine ⟨τ, hτ_leg, fun p' hp'_play hp'_fol ↦ ?_⟩
        have hjoint_p : p = B.jointPlay (Arena.PositionalStrategy.toStrategy σ) τ s := by
          apply B.jointPlay_unique hp_play (fun k hk ↦ hp_fol k hk)
          intro k _; dsimp only [τ]
          have hex : ∃ m : ℕ, (List.range m).map p = (List.range k).map p ∧
              (p m).source = (p k).source := ⟨k, rfl, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hlen : hex.choose = k := by simpa using congrArg List.length hex.choose_spec.1
          rw [hlen]
        have hjoint_p' : p' = B.jointPlay (Arena.PositionalStrategy.toStrategy σ) τ s := by
          apply B.jointPlay_unique hp'_play (fun k hk ↦ ?_) hp'_fol
          exact Finset.card_le_one.mp (le_of_eq (hzero (p' k).source hk)) _
            (mem_outEdges.mpr ⟨(hp'_play.2 k).1, rfl⟩) _
            (mem_outEdges.mpr ⟨(hσ_leg (p' k).source hk).1, (hσ_leg (p' k).source hk).2⟩)
        rwa [hjoint_p'.trans hjoint_p.symm]
      · push Not at hzero
        obtain ⟨v₀, hv₀_own, hv₀_ne1⟩ := hzero
        have hv₀_pos := outEdges_card_pos hBSink v₀
        have hv₀_card : 2 ≤ (outEdges B v₀).card := by omega
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hv₀_pos
        let A₁ := restrictAt B v₀ {e₀}; let A₂ := restrictAt B v₀ {e | e ≠ e₀}
        have hA1Sink : A₁.IsSinkFree := isSinkFree_restrictAt_singleton hBSink he₀
        have hA2Sink : A₂.IsSinkFree := isSinkFree_restrictAt_compl hBSink hv₀_card
        obtain ⟨⟨σ₁, hσ₁_leg, hσ₁_win⟩, hBob1⟩ := ih (totalExcess A₁)
          (lt_of_lt_of_le (totalExcess_restrictAt_singleton_lt hv₀_card he₀) hmeas)
          hW A₁ hA1Sink (le_refl _)
        obtain ⟨⟨σ₂, hσ₂_leg, hσ₂_win⟩, hBob2⟩ := ih (totalExcess A₂)
          (lt_of_lt_of_le (totalExcess_restrictAt_compl_lt hv₀_card he₀) hmeas)
          hW A₂ hA2Sink (le_refl _)
        by_cases hwin1 : A₁.IsWinningPositionalStrategyFrom .eve W σ₁ v₀
        · exact halfPositional_of_subarena_win hW hv₀_own {e₀} hA1Sink hσ₁_leg hσ₁_win hwin1
        · obtain ⟨τ₁_pos, hτ₁_pos⟩ := hBob1 v₀ (hσ₁_win v₀ hwin1)
          by_cases hwin2 : A₂.IsWinningPositionalStrategyFrom .eve W σ₂ v₀
          · exact halfPositional_of_subarena_win hW hv₀_own {e | e ≠ e₀} hA2Sink
              hσ₂_leg hσ₂_win hwin2
          · obtain ⟨τ₂_pos, hτ₂_pos⟩ := hBob2 v₀ (hσ₂_win v₀ hwin2)
            refine ⟨σ₁, restrictAt_isLegalPositionalStrategy B v₀ {e₀} hσ₁_leg, fun s hs ↦ ?_⟩
            obtain ⟨τ₁_s, hτ₁_s_leg, hτ₁_s_win⟩ :=
              hσ₁_win s (not_isWinningPositionalStrategyFrom_restrictAt_eve hv₀_own hσ₁_leg hs)
            exact ⟨switchAtFirstVisit v₀ τ₁_s (combineAtPositional v₀ e₀ τ₁_pos τ₂_pos),
              switchAtFirstVisit_wins hW hBSink hσ₁_leg ⟨hτ₁_s_leg, hτ₁_s_win⟩
                (combineAtPositional_wins hW hv₀_own hτ₁_pos hτ₂_pos)⟩
    intro W hW B hBSink hmeas
    refine ⟨hHalfStep hW B hBSink hmeas, fun s hAdamWins ↦ ?_⟩
    obtain ⟨τ, _, hτ_win⟩ :=
      hHalfStep hW.compl B.swapPlayers hBSink (totalExcess_swapPlayers B ▸ hmeas)
    refine ⟨τ, ?_⟩
    by_contra hnot
    exact B.swapPlayers.not_winsFrom_and_opp .eve Wᶜ s
      ⟨(B.winsFrom_swapPlayers_eve_iff W s).mpr hAdamWins,
        hτ_win s ((B.isWinningPositionalStrategyFrom_swapPlayers_eve_iff W τ s).not.mpr hnot)⟩

/-- Every fairly mixing winning condition over a finite color set is half-positional on finite
sink-free arenas. -/
theorem FairlyMixing.halfPositional {C : Type*} [Finite C] {W : Set (ℕ → C)}
    (hW : FairlyMixing W) : HalfPositional W := fun V _ A hSink ↦ by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype C := Fintype.ofFinite C
  exact (halfPositional_and_bobPositional_of_fintype (totalExcess A) hW A hSink (le_refl _)).1

/-- Every fairly mixing winning condition over a finite color set is bi-positional on finite
sink-free arenas. -/
theorem FairlyMixing.biPositional {C : Type*} [Finite C] {W : Set (ℕ → C)}
    (hW : FairlyMixing W) : BiPositional W :=
  ⟨hW.halfPositional, hW.compl.halfPositional⟩

end MainTheorems

end Papers.arxiv_2205_04508
