module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.DeterministicWords
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace Counting of Strongly Synchronizing Words and the Paw Graph

This module formalizes Section 4.3.4 of Masanet and Moyal (`arXiv:2202.09341v2`) under standard
Lean axioms: the trace `Z^w` of a word, the non-neighborhood cardinality `β(z)`, the set of valid
traces `𝒯(G)`, Proposition 6 (`prop:count1`) expressing `N(G, p)` as a sum of trace weights `N_z`
(`eq:defNz`), and the complete paw graph example (`fig:paw`), including the 16 valid traces, all
16 closed-form `N_z` formulas (`eq:Nz`), the closed-form total `N(paw, p)`, and concrete Table 1
values.

## Main declarations

* `Papers.arxiv_2202_09341.wordTrace`, `Papers.arxiv_2202_09341.betaCount`,
  `Papers.arxiv_2202_09341.validTraces`, `Papers.arxiv_2202_09341.mem_validTraces_iff`:
  traces, non-neighbor counts, and valid trace characterization.
* `Papers.arxiv_2202_09341.stronglySyncCount`, `Papers.arxiv_2202_09341.traceWeight`,
  `Papers.arxiv_2202_09341.prop_count1`: Proposition 6 counting strongly synchronizing words.
* `Papers.arxiv_2202_09341.pawGraph`, `Papers.arxiv_2202_09341.pawTraces`,
  `Papers.arxiv_2202_09341.validTraces_pawGraph`: the paw graph and its 16 valid traces.
* `Papers.arxiv_2202_09341.traceWeight_paw_*`: all 16 closed-form rational formulas (`eq:Nz`).
* `Papers.arxiv_2202_09341.stronglySyncCount_pawGraph`,
  `Papers.arxiv_2202_09341.stronglySyncCount_pawGraph_one`,
  `Papers.arxiv_2202_09341.stronglySyncCount_pawGraph_two`: total closed-form count for the paw
  graph and concrete Table 1 evaluations.

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Definition (L1130-1144): `listTrace`, `wordTrace`, `wordTrace_prefix_one`,
    `wordTrace_prefix_succ`.
  * Definition of `β(z)` (L1146-1149): `betaCount`.
  * Proposition  & Eq.  (L1153-1242): `validTraces`,
    `stronglySyncCount`, `traceWeight`, `prop_count1`.
  * Figure  & trace set (L1265-1288): `pawGraph`, `pawTraces`,
    `validTraces_pawGraph`.
  * Equation  (L1290-1310): all 16 `traceWeight_paw_*` theorems.
  * Total paw count & Table 1 (L1311-1362): `stronglySyncCount_pawGraph`,
    `stronglySyncCount_pawGraph_one`, `stronglySyncCount_pawGraph_two`.
-/

public section

namespace Papers.arxiv_2202_09341

section Traces

variable {V : Type*}

/-- Deduplicates a list in order of first appearance by appending each unseen letter. -/
def listTrace [DecidableEq V] (l : List V) : List V :=
  l.foldl (fun acc a ↦ if a ∈ acc then acc else acc ++ [a]) []

/-- Definitional unfolding of `listTrace`. -/
theorem listTrace_def [DecidableEq V] (l : List V) :
    listTrace l = l.foldl (fun acc a ↦ if a ∈ acc then acc else acc ++ [a]) [] := by
  rfl

private lemma foldl_trace_mem [DecidableEq V] (init l : List V) (x : V) :
    x ∈ l.foldl (fun acc a ↦ if a ∈ acc then acc else acc ++ [a]) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with ha
    · constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx)
        · exact Or.inl hx
        · exact Or.inl ha
        · exact Or.inr hx
    · simp only [List.mem_append, List.mem_singleton]; tauto

private lemma foldl_trace_nodup [DecidableEq V] (init l : List V) (hinit : init.Nodup) :
    (l.foldl (fun acc a ↦ if a ∈ acc then acc else acc ++ [a]) init).Nodup := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs with ha
    · exact ih init hinit
    · apply ih
      rw [List.nodup_append]
      refine ⟨hinit, List.nodup_singleton a, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact ha hx

private lemma foldl_trace_prefix [DecidableEq V] (init l : List V) :
    init <+: l.foldl (fun acc a ↦ if a ∈ acc then acc else acc ++ [a]) init := by
  induction l generalizing init with
  | nil => exact List.prefix_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs with ha
    · exact ih init
    · exact (List.prefix_append init [a]).trans (ih (init ++ [a]))

/-- The trace of the empty list is empty. -/
@[simp]
theorem listTrace_nil [DecidableEq V] : listTrace ([] : List V) = [] := by rfl

/-- Appending one letter `a` keeps `listTrace l` unchanged if `a` already occurred, and appends `a`
otherwise. -/
theorem listTrace_append_singleton [DecidableEq V] (l : List V) (a : V) :
    listTrace (l ++ [a]) = if a ∈ listTrace l then listTrace l else listTrace l ++ [a] := by
  simp only [listTrace_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The trace of a singleton list is itself. -/
@[simp]
theorem listTrace_singleton [DecidableEq V] (a : V) : listTrace [a] = [a] := by
  simp [listTrace_def]

/-- Membership in `listTrace l` coincides with membership in `l`. -/
@[simp]
theorem mem_listTrace_iff [DecidableEq V] (l : List V) (a : V) : a ∈ listTrace l ↔ a ∈ l := by
  rw [listTrace_def, foldl_trace_mem]; simp

/-- `listTrace l` has no duplicate entries. -/
theorem nodup_listTrace [DecidableEq V] (l : List V) : (listTrace l).Nodup := by
  rw [listTrace_def]; exact foldl_trace_nodup [] l List.nodup_nil

/-- The trace of a prefix is a prefix of the trace of the whole list. -/
theorem listTrace_prefix_append [DecidableEq V] (l₁ l₂ : List V) :
    listTrace l₁ <+: listTrace (l₁ ++ l₂) := by
  rw [listTrace_def, listTrace_def, List.foldl_append]; exact foldl_trace_prefix _ l₂

/-- Trace `Z^w` of a word `w` with patience parameter `p`: the distinct letters of the second half
`w.drop p` in order of first appearance. -/
def wordTrace [DecidableEq V] (p : ℕ) (w : List V) : List V := listTrace (w.drop p)

/-- Definitional unfolding of `wordTrace`. -/
theorem wordTrace_def [DecidableEq V] (p : ℕ) (w : List V) :
    wordTrace p w = listTrace (w.drop p) := by rfl

/-- Membership in `wordTrace p w` coincides with membership in the second half `w.drop p`. -/
@[simp]
theorem mem_wordTrace_iff [DecidableEq V] (p : ℕ) (w : List V) (a : V) :
    a ∈ wordTrace p w ↔ a ∈ w.drop p := by
  rw [wordTrace_def, mem_listTrace_iff]

/-- Every word trace has pairwise distinct letters. -/
theorem nodup_wordTrace [DecidableEq V] (p : ℕ) (w : List V) : (wordTrace p w).Nodup := by
  rw [wordTrace_def]; exact nodup_listTrace (w.drop p)

/-- Base step of the recursive trace construction: the first-letter trace is `[w[p]]`. -/
theorem wordTrace_prefix_one [DecidableEq V] (p : ℕ) (w : List V) (hp : p < w.length) :
    listTrace ((w.drop p).take 1) = [w[p]] := by
  have h1 : 0 < (w.drop p).length := by simp; omega
  have htake : (w.drop p).take 1 = [(w.drop p)[0]] := by
    simpa using List.take_succ_eq_append_getElem h1
  rw [htake, listTrace_singleton]; simp

/-- Inductive step of the recursive trace construction on prefixes of the second half `w.drop p`. -/
theorem wordTrace_prefix_succ [DecidableEq V] (p : ℕ) (w : List V) (i : ℕ)
    (hi : p + i < w.length) :
    listTrace ((w.drop p).take (i + 1)) =
      if w[p + i] ∈ listTrace ((w.drop p).take i) then listTrace ((w.drop p).take i)
      else listTrace ((w.drop p).take i) ++ [w[p + i]] := by
  have hi' : i < (w.drop p).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hi', listTrace_append_singleton]; simp

/-- Number `β(z)` of vertices in `G` that are not adjacent to any letter of `z`. -/
def betaCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : List V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ ∀ a ∈ z, ¬ G.Adj v a).card

/-- Definitional unfolding of `betaCount`. -/
theorem betaCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : List V) :
    betaCount G z = (Finset.univ.filter fun v : V ↦ ∀ a ∈ z, ¬ G.Adj v a).card := by rfl

/-- Positivity of `betaCount G z` means some vertex of `G` is incompatible with all letters of
`z`. -/
@[simp]
theorem betaCount_pos_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : List V) :
    0 < betaCount G z ↔ ∃ v : V, ∀ a ∈ z, ¬ G.Adj v a := by
  rw [betaCount_def, Finset.card_pos]; simp [Finset.Nonempty]

/-- Finite set `𝒯(G)` of all valid traces of `G`: nonempty duplicate-free lists over `V` admitting
at least one vertex incompatible with all their letters. -/
def validTraces [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (List V) :=
  ((Finset.range (Fintype.card V + 1)).biUnion fun n ↦
    (Finset.univ.image (List.ofFn : (Fin n → V) → List V)).filter List.Nodup).filter
      fun z ↦ z ≠ [] ∧ 0 < betaCount G z

/-- Definitional unfolding of `validTraces`. -/
theorem validTraces_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    validTraces G =
      ((Finset.range (Fintype.card V + 1)).biUnion fun n ↦
        (Finset.univ.image (List.ofFn : (Fin n → V) → List V)).filter List.Nodup).filter
          fun z ↦ z ≠ [] ∧ 0 < betaCount G z := by rfl

/-- Characterization of membership in `validTraces G`. -/
@[simp]
theorem mem_validTraces_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : List V) :
    z ∈ validTraces G ↔ z ≠ [] ∧ z.Nodup ∧ ∃ v : V, ∀ a ∈ z, ¬ G.Adj v a := by
  rw [validTraces_def]
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, betaCount_pos_iff]
  constructor
  · rintro ⟨⟨_, _, ⟨_, rfl⟩, hnd⟩, hne, hv⟩; exact ⟨hne, hnd, hv⟩
  · rintro ⟨hne, hnd, hv⟩
    refine ⟨⟨z.length, ?_, ⟨fun i ↦ z[i], List.ofFn_getElem⟩, hnd⟩, hne, hv⟩
    have hle : z.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ z.toFinset
    omega

end Traces

section Proposition8

variable {V : Type*}

/-- Decidability of `IsStronglySynchronizing` when adjacency in `G` is decidable. -/
def decidableIsStronglySynchronizing (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (w : List V) : Decidable (IsStronglySynchronizing G p w) :=
  decidable_of_iff _ (isStronglySynchronizing_iff G p w).symm

/-- Number `N(G, p)` of strongly synchronizing words of length `2 * p` over `G`. -/
def stronglySyncCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) : ℕ :=
  let _ := decidableIsStronglySynchronizing G p
  (Finset.univ.filter fun w : Fin (2 * p) → V ↦
    IsStronglySynchronizing G p (List.ofFn w)).card

/-- Definitional unfolding of `stronglySyncCount`. -/
theorem stronglySyncCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    stronglySyncCount G p =
      let _ := decidableIsStronglySynchronizing G p
      (Finset.univ.filter fun w : Fin (2 * p) → V ↦
        IsStronglySynchronizing G p (List.ofFn w)).card := by rfl

/-- Strictly increasing position sequences `0 = k_0 < k_1 < ⋯ < k_{l-1} < p` of length `l` in
`Fin p`. -/
def posSeqs (p l : ℕ) : Finset (Fin l → Fin p) :=
  Finset.univ.filter fun k : Fin l → Fin p ↦
    0 < l ∧ StrictMono k ∧ ∀ i : Fin l, i.1 = 0 → (k i).1 = 0

/-- Definitional unfolding of `posSeqs`. -/
theorem posSeqs_def (p l : ℕ) :
    posSeqs p l =
      Finset.univ.filter fun k : Fin l → Fin p ↦
        0 < l ∧ StrictMono k ∧ ∀ i : Fin l, i.1 = 0 → (k i).1 = 0 := by rfl

/-- Characterization of membership in `posSeqs p l`. -/
@[simp]
theorem mem_posSeqs_iff (p l : ℕ) (k : Fin l → Fin p) :
    k ∈ posSeqs p l ↔ 0 < l ∧ StrictMono k ∧ ∀ i : Fin l, i.1 = 0 → (k i).1 = 0 := by
  simp [posSeqs_def]

/-- Successor position `k_{i+1}` for `k : Fin l → Fin p`, with boundary convention `k_l = p`. -/
def nextPos {l p : ℕ} (k : Fin l → Fin p) (i : Fin l) : ℕ :=
  if h : i.1 + 1 < l then (k ⟨i.1 + 1, h⟩).1 else p

/-- Definitional unfolding of `nextPos`. -/
theorem nextPos_def {l p : ℕ} (k : Fin l → Fin p) (i : Fin l) :
    nextPos k i = if h : i.1 + 1 < l then (k ⟨i.1 + 1, h⟩).1 else p := by rfl

/-- Weight `N_z` counting strongly synchronizing words of length `2 * p` with trace `z`. -/
def traceWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (z : List V) : ℕ :=
  ∑ k ∈ posSeqs p z.length,
    ∏ i : Fin z.length,
      (i.1 + 1) ^ (nextPos k i - (k i).1 - 1) *
        (betaCount G (z.take (i.1 + 1))) ^ (nextPos k i - (k i).1)

/-- Definitional unfolding of `traceWeight`. -/
theorem traceWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (z : List V) :
    traceWeight G p z =
      ∑ k ∈ posSeqs p z.length,
        ∏ i : Fin z.length,
          (i.1 + 1) ^ (nextPos k i - (k i).1 - 1) *
            (betaCount G (z.take (i.1 + 1))) ^ (nextPos k i - (k i).1) := by rfl

private lemma lt_nextPos {l p : ℕ} {k : Fin l → Fin p} (hk : StrictMono k) (i : Fin l) :
    (k i).1 < nextPos k i := by
  rw [nextPos_def]; split_ifs with h
  · exact hk (show i < ⟨i.1 + 1, h⟩ by simp [Fin.lt_def])
  · exact (k i).2

private lemma nextPos_le {l p : ℕ} (k : Fin l → Fin p) (i : Fin l) : nextPos k i ≤ p := by
  rw [nextPos_def]; split_ifs with h
  · exact Nat.le_of_lt (k ⟨i.1 + 1, h⟩).2
  · exact le_rfl

private def intervalOf {l p : ℕ} (k : Fin l → Fin p) (hk : k ∈ posSeqs p l) (j : Fin p) : Fin l :=
  (Finset.univ.filter fun i : Fin l ↦ (k i).1 ≤ j.1).max' <| by
    obtain ⟨hl, _, h0⟩ := (mem_posSeqs_iff p l k).mp hk
    refine ⟨⟨0, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [h0 ⟨0, hl⟩ rfl]; exact Nat.zero_le _

private lemma intervalOf_spec {l p : ℕ} {k : Fin l → Fin p} (hk : k ∈ posSeqs p l) (j : Fin p)
    (i : Fin l) : intervalOf k hk j = i ↔ (k i).1 ≤ j.1 ∧ j.1 < nextPos k i := by
  obtain ⟨hl, hsm, h0⟩ := (mem_posSeqs_iff p l k).mp hk
  set S := Finset.univ.filter fun r : Fin l ↦ (k r).1 ≤ j.1
  have hne : S.Nonempty := ⟨⟨0, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [h0 ⟨0, hl⟩ rfl]; exact Nat.zero_le _⟩⟩
  change S.max' hne = i ↔ _
  constructor
  · intro heq
    have hmem : i ∈ S := heq ▸ Finset.max'_mem S hne
    have hle : (k i).1 ≤ j.1 := (Finset.mem_filter.mp hmem).2
    refine ⟨hle, ?_⟩
    rw [nextPos_def]; split_ifs with hlt
    · by_contra hnot
      have hmem' : (⟨i.1 + 1, hlt⟩ : Fin l) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hnot⟩
      have hle' := Finset.le_max' S ⟨i.1 + 1, hlt⟩ hmem'
      rw [heq] at hle'; simp [Fin.le_def] at hle'
    · exact j.2
  · rintro ⟨hle, hlt⟩
    apply le_antisymm
    · apply Finset.max'_le
      intro r hr
      have hkr : (k r).1 ≤ j.1 := (Finset.mem_filter.mp hr).2
      by_contra hnot
      have hir : i < r := lt_of_not_ge hnot
      have hlt' : i.1 + 1 < l := lt_of_le_of_lt (Nat.succ_le_of_lt hir) r.2
      have hle_next : (k ⟨i.1 + 1, hlt'⟩).1 ≤ (k r).1 :=
        hsm.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hir))
      rw [nextPos_def] at hlt; simp only [hlt', ↓reduceDIte] at hlt
      omega
    · exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)

private lemma intervalOf_self {l p : ℕ} {k : Fin l → Fin p} (hk : k ∈ posSeqs p l) (i : Fin l) :
    intervalOf k hk (k i) = i :=
  (intervalOf_spec hk (k i) i).mpr ⟨le_rfl, lt_nextPos ((mem_posSeqs_iff p l k).mp hk).2.1 i⟩

private lemma card_interval_fiber {l p : ℕ} {k : Fin l → Fin p} (hk : k ∈ posSeqs p l) (i : Fin l) :
    (Finset.univ.filter fun j : Fin p ↦ intervalOf k hk j = i).card = nextPos k i - (k i).1 := by
  have hle : nextPos k i ≤ p := nextPos_le k i
  have hcard :
      (Finset.univ.filter fun j : Fin p ↦ intervalOf k hk j = i).card =
        (Finset.Ico (k i).1 (nextPos k i)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, intervalOf_spec] at hj
      exact Finset.mem_Ico.mpr hj
    · intro n hn
      rw [Finset.mem_Ico] at hn
      exact ⟨⟨n, lt_of_lt_of_le hn.2 hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (intervalOf_spec hk _ i).mpr hn⟩, rfl⟩
  rw [hcard, Nat.card_Ico]

private def MatchesSpec (G : SimpleGraph V) (p : ℕ) (z : List V) (k : Fin z.length → Fin p)
    (w : Fin (2 * p) → V) : Prop :=
  (∀ i : Fin z.length, w ⟨p + (k i).1, by omega⟩ = z[i]) ∧
    ∀ (i : Fin z.length) (j : Fin p), (k i).1 ≤ j.1 → j.1 < nextPos k i →
      w ⟨p + j.1, by omega⟩ ∈ z.take (i.1 + 1) ∧
        ∀ a ∈ z.take (i.1 + 1), ¬ G.Adj (w ⟨j.1, by omega⟩) a

private lemma ofFn_drop_eq {p : ℕ} (w : Fin (2 * p) → V) :
    (List.ofFn w).drop p = List.ofFn (fun j : Fin p ↦ w ⟨p + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i _ _; simp

private lemma listTrace_take_eq_take_length [DecidableEq V] (u : List V) (m : ℕ) :
    listTrace (u.take m) = (listTrace u).take (listTrace (u.take m)).length := by
  have hpref : listTrace (u.take m) <+: listTrace u := by
    have hu : u.take m ++ u.drop m = u := List.take_append_drop m u
    simpa [hu] using listTrace_prefix_append (u.take m) (u.drop m)
  obtain ⟨t, ht⟩ := hpref
  rw [← ht, List.take_left]

private lemma mem_take_iff_of_nodup {z : List V} (hnd : z.Nodup) (i : Fin z.length) (r : ℕ) :
    z[i] ∈ z.take r ↔ i.1 < r := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, hval⟩
    rw [List.length_take] at hj
    have hjz : j < z.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    rw [List.getElem_take] at hval
    have hij : j = i.1 := (List.Nodup.getElem_inj_iff hnd).mp hval
    omega
  · intro hir
    exact ⟨i.1, by rw [List.length_take]; exact lt_min hir i.2, by rw [List.getElem_take]; rfl⟩

private lemma exists_matchesSpec_of_sync [DecidableEq V] {G : SimpleGraph V} {p : ℕ} (hp : 0 < p)
    {z : List V} {w : Fin (2 * p) → V}
    (hs : IsStronglySynchronizing G p (List.ofFn w))
    (htr : wordTrace p (List.ofFn w) = z) :
    ∃ k ∈ posSeqs p z.length, MatchesSpec G p z k w := by
  rw [isStronglySynchronizing_iff] at hs
  set u : List V := (List.ofFn w).drop p
  have hu_len : u.length = p := by simp [u]; omega
  have hu_get : ∀ j : Fin p, u[j.1]'(by omega) = w ⟨p + j.1, by omega⟩ := fun j ↦ by simp [u]
  have htr_u : listTrace u = z := by simpa [u, wordTrace_def] using htr
  have hnd : z.Nodup := by rw [← htr_u]; exact nodup_listTrace u
  have hz_pos : 0 < z.length := by
    have h0 : u[0]'(by omega) ∈ z := by
      rw [← htr_u, mem_listTrace_iff]; exact List.getElem_mem (by omega)
    exact List.length_pos_of_mem h0
  have hnonempty : ∀ i : Fin z.length,
      (Finset.univ.filter fun j : Fin p ↦ w ⟨p + j.1, by omega⟩ = z[i]).Nonempty := by
    intro i
    have hmem : z[i] ∈ u := by rw [← mem_listTrace_iff, htr_u]; exact List.getElem_mem i.2
    obtain ⟨j, hj, hjval⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, by omega⟩, by simpa [hu_get ⟨j, by omega⟩] using hjval⟩
  let k : Fin z.length → Fin p := fun i ↦
    (Finset.univ.filter fun j : Fin p ↦ w ⟨p + j.1, by omega⟩ = z[i]).min' (hnonempty i)
  have hk_val : ∀ i : Fin z.length, w ⟨p + (k i).1, by omega⟩ = z[i] := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hnonempty i))).2
  have hk_min : ∀ (i : Fin z.length) (j : Fin p), w ⟨p + j.1, by omega⟩ = z[i] → k i ≤ j :=
    fun i j hj ↦ Finset.min'_le _ j (by simp [hj])
  have hprefix_iff : ∀ (m : ℕ) (i : Fin z.length),
      (k i).1 < m ↔ i.1 < (listTrace (u.take m)).length := by
    intro m i
    have htake_eq : listTrace (u.take m) = z.take (listTrace (u.take m)).length := by
      simpa [htr_u] using listTrace_take_eq_take_length u m
    rw [← mem_take_iff_of_nodup hnd i (listTrace (u.take m)).length, ← htake_eq,
      mem_listTrace_iff, List.mem_iff_getElem]
    constructor
    · intro hkm
      refine ⟨(k i).1, by rw [List.length_take, hu_len]; exact lt_min hkm (k i).2, ?_⟩
      rw [List.getElem_take]; simpa [hu_get (k i)] using hk_val i
    · rintro ⟨j, hj, hval⟩
      rw [List.length_take, hu_len] at hj
      have hjp : j < p := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      rw [List.getElem_take] at hval
      have hle := hk_min i ⟨j, hjp⟩ (by simpa [hu_get ⟨j, hjp⟩] using hval)
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hj (Nat.min_le_left _ _))
  have hk_zero : ∀ i : Fin z.length, i.1 = 0 → (k i).1 = 0 := by
    intro i hi
    have h1 : (listTrace (u.take 1)).length = 1 := by
      have := wordTrace_prefix_one p (List.ofFn w) (by simp; omega)
      simp only [show (List.ofFn w).drop p = u from rfl] at this
      rw [this]; rfl
    have hlt : (k i).1 < 1 := (hprefix_iff 1 i).mpr (by omega)
    omega
  have hk_sm : StrictMono k := by
    intro i₁ i₂ hlt
    have hle_r : (listTrace (u.take (k i₁).1)).length ≤ i₁.1 := by
      by_contra hnot
      exact (lt_irrefl (k i₁).1) ((hprefix_iff (k i₁).1 i₁).mpr (lt_of_not_ge hnot))
    have hnot_lt : ¬ (k i₂).1 < (k i₁).1 := by
      intro h21
      have h2 := (hprefix_iff (k i₁).1 i₂).mp h21
      have : i₁.1 < i₂.1 := hlt
      omega
    have hne : k i₁ ≠ k i₂ := by
      intro heq
      have hval : z[i₁] = z[i₂] := by
        rw [← hk_val i₁, ← hk_val i₂]; congr 1; ext; dsimp; exact congrArg (p + ·.1) heq
      exact ne_of_lt hlt (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval))
    exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne
  refine ⟨k, (mem_posSeqs_iff p z.length k).mpr ⟨hz_pos, hk_sm, hk_zero⟩, hk_val, ?_⟩
  intro i j hki hjn
  have hlen_eq : (listTrace (u.take (j.1 + 1))).length = i.1 + 1 := by
    have hge : i.1 + 1 ≤ (listTrace (u.take (j.1 + 1))).length :=
      Nat.succ_le_of_lt ((hprefix_iff (j.1 + 1) i).mp (Nat.lt_succ_of_le hki))
    have hle : (listTrace (u.take (j.1 + 1))).length ≤ i.1 + 1 := by
      by_cases hi1 : i.1 + 1 < z.length
      · rw [nextPos_def] at hjn; simp only [hi1, ↓reduceDIte] at hjn
        by_contra hnot
        have hlt_k := (hprefix_iff (j.1 + 1) ⟨i.1 + 1, hi1⟩).mpr (lt_of_not_ge hnot)
        omega
      · have hle_z : (listTrace (u.take (j.1 + 1))).length ≤ z.length := by
          have hu : u.take (j.1 + 1) ++ u.drop (j.1 + 1) = u := List.take_append_drop _ u
          exact List.IsPrefix.length_le (by
            simpa [hu, htr_u] using listTrace_prefix_append (u.take (j.1 + 1)) (u.drop (j.1 + 1)))
        omega
    exact le_antisymm hle hge
  have htrace_eq : listTrace (u.take (j.1 + 1)) = z.take (i.1 + 1) := by
    rw [← hlen_eq]; simpa [htr_u] using listTrace_take_eq_take_length u (j.1 + 1)
  constructor
  · rw [← htrace_eq, mem_listTrace_iff, List.mem_iff_getElem]
    exact ⟨j.1, by rw [List.length_take, hu_len]; exact lt_min (Nat.lt_succ_self j.1) j.2,
      by rw [List.getElem_take]; exact hu_get j⟩
  · intro a ha
    rw [← htrace_eq, mem_listTrace_iff, List.mem_iff_getElem] at ha
    obtain ⟨r, hr, hrval⟩ := ha
    rw [List.length_take, hu_len] at hr
    have hr_le : r < j.1 + 1 := lt_of_lt_of_le hr (Nat.min_le_left _ _)
    have hr_p : r < p := lt_of_lt_of_le hr (Nat.min_le_right _ _)
    rw [List.getElem_take] at hrval
    have ha_eq : w ⟨p + r, by omega⟩ = a := by simpa [hu_get ⟨r, hr_p⟩] using hrval
    have hsync := hs.2 j ⟨r, hr_le⟩ (by simp; omega) (by simp; omega)
    rw [List.getElem_ofFn, List.getElem_ofFn] at hsync
    simpa [ha_eq] using hsync

private lemma sync_and_trace_of_matchesSpec [DecidableEq V] {G : SimpleGraph V} {p : ℕ}
    (hp : 0 < p) {z : List V} (hnd : z.Nodup) {k : Fin z.length → Fin p}
    (hk : k ∈ posSeqs p z.length) {w : Fin (2 * p) → V} (hm : MatchesSpec G p z k w) :
    IsStronglySynchronizing G p (List.ofFn w) ∧ wordTrace p (List.ofFn w) = z := by
  obtain ⟨hz_pos, hsm, hk0⟩ := (mem_posSeqs_iff p z.length k).mp hk
  set u : List V := (List.ofFn w).drop p
  have hu_len : u.length = p := by simp [u]; omega
  have hu_get : ∀ j : Fin p, u[j.1]'(by omega) = w ⟨p + j.1, by omega⟩ := fun j ↦ by simp [u]
  have hprefix : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmp : m ≤ p) →
      listTrace (u.take m) = z.take ((intervalOf k hk ⟨m - 1, by omega⟩).1 + 1) := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmp
      by_cases hm0 : m = 0
      · subst hm0
        have hint0 : intervalOf k hk ⟨0, hp⟩ = ⟨0, hz_pos⟩ := by
          rw [intervalOf_spec]
          exact ⟨by simp [hk0 ⟨0, hz_pos⟩ rfl], lt_of_eq_of_lt (hk0 ⟨0, hz_pos⟩ rfl).symm
            (lt_nextPos hsm ⟨0, hz_pos⟩)⟩
        rw [hint0]
        have htake1 : listTrace (u.take 1) = [w ⟨p, by omega⟩] := by
          have := wordTrace_prefix_one p (List.ofFn w) (by simp; omega)
          rw [List.getElem_ofFn] at this
          dsimp only [u]; exact this
        have hw0 : w ⟨p, by omega⟩ = z[0] := by
          simpa [hk0 ⟨0, hz_pos⟩ rfl] using hm.1 ⟨0, hz_pos⟩
        rw [htake1, hw0]
        simpa using (List.take_succ_eq_append_getElem hz_pos).symm
      · have hm_lt : m < p := by omega
        have hih := ih (by omega) (by omega)
        set i := intervalOf k hk ⟨m, hm_lt⟩
        have hi_spec : (k i).1 ≤ m ∧ m < nextPos k i := (intervalOf_spec hk ⟨m, hm_lt⟩ i).mp rfl
        have hstep : listTrace (u.take (m + 1)) =
            if w ⟨p + m, by omega⟩ ∈ listTrace (u.take m) then listTrace (u.take m)
            else listTrace (u.take m) ++ [w ⟨p + m, by omega⟩] := by
          have := wordTrace_prefix_succ p (List.ofFn w) m (by simp; omega)
          rw [List.getElem_ofFn] at this
          dsimp only [u]; exact this
        rw [hstep, hih]
        have hi_eq : intervalOf k hk ⟨m + 1 - 1, by omega⟩ = i := by
          dsimp only [i]; congr 1
        rw [hi_eq]
        by_cases hkm : (k i).1 = m
        · have hi_pos : 0 < i.1 := by
            by_contra h0; have := hk0 i (by omega); omega
          have hprev_int : intervalOf k hk ⟨m - 1, by omega⟩ = ⟨i.1 - 1, by omega⟩ := by
            rw [intervalOf_spec]
            have hlt_prev : (k ⟨i.1 - 1, by omega⟩).1 < (k i).1 :=
              hsm (Fin.lt_def.mpr (by dsimp; omega))
            have hnext_prev : nextPos k ⟨i.1 - 1, by omega⟩ = (k i).1 := by
              rw [nextPos_def]
              have hlt1 : (⟨i.1 - 1, by omega⟩ : Fin z.length).1 + 1 < z.length := by dsimp; omega
              simp only [hlt1, ↓reduceDIte]
              congr 2; ext; dsimp only; omega
            dsimp only; omega
          rw [hprev_int, show (⟨i.1 - 1, by omega⟩ : Fin z.length).1 + 1 = i.1 by dsimp; omega]
          have hwm : w ⟨p + m, by omega⟩ = z[i] := by simpa [hkm] using hm.1 i
          rw [hwm]
          have hnotmem : z[i] ∉ z.take i.1 := by
            rw [mem_take_iff_of_nodup hnd i i.1]; exact lt_irrefl i.1
          simp only [hnotmem, ↓reduceIte]
          exact (List.take_succ_eq_append_getElem i.2).symm
        · have hprev_int : intervalOf k hk ⟨m - 1, by omega⟩ = i := by
            rw [intervalOf_spec]; dsimp only; omega
          rw [hprev_int]
          have hmem : w ⟨p + m, by omega⟩ ∈ z.take (i.1 + 1) :=
            (hm.2 i ⟨m, hm_lt⟩ hi_spec.1 hi_spec.2).1
          simp only [hmem, ↓reduceIte]
  have hlast_int : intervalOf k hk ⟨p - 1, by omega⟩ = ⟨z.length - 1, by omega⟩ := by
    rw [intervalOf_spec]
    have hlt_p : (k ⟨z.length - 1, by omega⟩).1 < p := (k ⟨z.length - 1, by omega⟩).2
    have hnext_last : nextPos k ⟨z.length - 1, by omega⟩ = p := by
      rw [nextPos_def]
      have hnot : ¬ (⟨z.length - 1, by omega⟩ : Fin z.length).1 + 1 < z.length := by dsimp; omega
      simp only [hnot, ↓reduceDIte]
    dsimp only; omega
  have htrace : wordTrace p (List.ofFn w) = z := by
    have hp_eq := hprefix p hp le_rfl
    have hu_take : u.take p = u := List.take_of_length_le (by omega)
    rw [hu_take, hlast_int] at hp_eq
    rw [show (⟨z.length - 1, by omega⟩ : Fin z.length).1 + 1 = z.length by dsimp; omega,
      List.take_length] at hp_eq
    simpa [wordTrace_def, u] using hp_eq
  refine ⟨?_, htrace⟩
  rw [isStronglySynchronizing_iff]
  refine ⟨by simp, fun j r _ _ ↦ ?_⟩
  set i := intervalOf k hk j
  have hi_spec : (k i).1 ≤ j.1 ∧ j.1 < nextPos k i := (intervalOf_spec hk j i).mp rfl
  have hr_mem : w ⟨p + r.1, by omega⟩ ∈ z.take (i.1 + 1) := by
    have hpref_j := hprefix (j.1 + 1) (by omega) (by omega)
    have hsub : (⟨j.1 + 1 - 1, by omega⟩ : Fin p) = j := Fin.ext (by simp)
    rw [hsub] at hpref_j
    rw [← hpref_j, mem_listTrace_iff, List.mem_iff_getElem]
    exact ⟨r.1, by rw [List.length_take, hu_len]; exact lt_min r.2 (by omega),
      by rw [List.getElem_take]; exact hu_get ⟨r.1, by omega⟩⟩
  simpa using (hm.2 i j hi_spec.1 hi_spec.2).2 _ hr_mem

private lemma matchesSpec_unique_k {G : SimpleGraph V} {p : ℕ} {z : List V} (hnd : z.Nodup)
    {k₁ k₂ : Fin z.length → Fin p} (hk₁ : k₁ ∈ posSeqs p z.length) (hk₂ : k₂ ∈ posSeqs p z.length)
    {w : Fin (2 * p) → V} (hm₁ : MatchesSpec G p z k₁ w) (hm₂ : MatchesSpec G p z k₂ w) :
    k₁ = k₂ := by
  funext i
  have hle : ∀ (k k' : Fin z.length → Fin p) (hk' : k' ∈ posSeqs p z.length),
      MatchesSpec G p z k w → MatchesSpec G p z k' w → k' i ≤ k i := by
    intro k k' hk' hm hm'
    by_contra hnot
    have hlt : k i < k' i := lt_of_not_ge hnot
    set r := intervalOf k' hk' (k i)
    have hr_spec : (k' r).1 ≤ (k i).1 ∧ (k i).1 < nextPos k' r :=
      (intervalOf_spec hk' (k i) r).mp rfl
    have hsm' : StrictMono k' := ((mem_posSeqs_iff p z.length k').mp hk').2.1
    have hri : r < i := by
      by_contra hnot_lt
      have : (k' i).1 ≤ (k i).1 := le_trans (hsm'.monotone (le_of_not_gt hnot_lt)) hr_spec.1
      exact not_lt_of_ge this hlt
    have hmem : w ⟨p + (k i).1, by omega⟩ ∈ z.take (r.1 + 1) :=
      (hm'.2 r (k i) hr_spec.1 hr_spec.2).1
    rw [hm.1 i, mem_take_iff_of_nodup hnd i (r.1 + 1)] at hmem
    omega
  exact le_antisymm (hle k₂ k₁ hk₁ hm₂ hm₁) (hle k₁ k₂ hk₂ hm₁ hm₂)

private def allowedSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (z : List V) (k : Fin z.length → Fin p) (hk : k ∈ posSeqs p z.length)
    (t : Fin (2 * p)) : Finset V :=
  if ht : t.1 < p then
    let i := intervalOf k hk ⟨t.1, ht⟩
    Finset.univ.filter fun v : V ↦ ∀ a ∈ z.take (i.1 + 1), ¬ G.Adj v a
  else
    let j : Fin p := ⟨t.1 - p, by omega⟩
    let i := intervalOf k hk j
    if j = k i then {z[i]} else (z.take (i.1 + 1)).toFinset

private lemma matchesSpec_iff_mem_allowedSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) (z : List V) (k : Fin z.length → Fin p)
    (hk : k ∈ posSeqs p z.length) (w : Fin (2 * p) → V) :
    MatchesSpec G p z k w ↔ ∀ t : Fin (2 * p), w t ∈ allowedSet G p z k hk t := by
  constructor
  · intro hm t
    unfold allowedSet
    split_ifs with ht
    · have hi := (intervalOf_spec hk ⟨t.1, ht⟩ (intervalOf k hk ⟨t.1, ht⟩)).mp rfl
      simpa using (hm.2 _ ⟨t.1, ht⟩ hi.1 hi.2).2
    · dsimp only; split_ifs with hjk
      · simp only [Finset.mem_singleton]
        have ht_eq : t = ⟨p + (k (intervalOf k hk ⟨t.1 - p, by omega⟩)).1, by omega⟩ := by
          ext; dsimp
          have := congrArg Fin.val hjk; dsimp at this; omega
        rw [congrArg w ht_eq]; exact hm.1 _
      · simp only [List.mem_toFinset]
        have hi := (intervalOf_spec hk ⟨t.1 - p, by omega⟩
          (intervalOf k hk ⟨t.1 - p, by omega⟩)).mp rfl
        have ht_eq : t = ⟨p + (t.1 - p), by omega⟩ := by ext; dsimp; omega
        rw [congrArg w ht_eq]; exact (hm.2 _ ⟨t.1 - p, by omega⟩ hi.1 hi.2).1
  · intro hall
    refine ⟨?_, ?_⟩
    · intro i
      have ht := hall ⟨p + (k i).1, by omega⟩
      unfold allowedSet at ht
      have hnot : ¬ (⟨p + (k i).1, by omega⟩ : Fin (2 * p)).1 < p := by dsimp; omega
      simp only [hnot, ↓reduceDIte] at ht
      have hj_eq : (⟨p + (k i).1 - p, by omega⟩ : Fin p) = k i := by ext; dsimp; omega
      simpa [hj_eq, intervalOf_self] using ht
    · intro i j hki hjn
      have hint : intervalOf k hk j = i := (intervalOf_spec hk j i).mpr ⟨hki, hjn⟩
      constructor
      · have ht := hall ⟨p + j.1, by omega⟩
        unfold allowedSet at ht
        have hnot : ¬ (⟨p + j.1, by omega⟩ : Fin (2 * p)).1 < p := by dsimp; omega
        simp only [hnot, ↓reduceDIte] at ht
        have hj_eq : (⟨p + j.1 - p, by omega⟩ : Fin p) = j := by ext; dsimp; omega
        simp only [hj_eq, hint] at ht
        split_ifs at ht with hjk
        · simp only [Finset.mem_singleton] at ht; rw [ht]
          exact List.mem_iff_getElem.mpr
            ⟨i.1, by rw [List.length_take]; exact lt_min (Nat.lt_succ_self _) i.2, by simp⟩
        · simpa [List.mem_toFinset] using ht
      · have ht := hall ⟨j.1, by omega⟩
        unfold allowedSet at ht
        have hlt : (⟨j.1, by omega⟩ : Fin (2 * p)).1 < p := j.2
        simp only [hlt, ↓reduceDIte] at ht
        simpa [hint] using ht

private lemma card_matchesSpec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) (z : List V) (hnd : z.Nodup) (k : Fin z.length → Fin p)
    (hk : k ∈ posSeqs p z.length) :
    (Fintype.piFinset (allowedSet G p z k hk)).card =
      ∏ i : Fin z.length,
        (i.1 + 1) ^ (nextPos k i - (k i).1 - 1) *
          (betaCount G (z.take (i.1 + 1))) ^ (nextPos k i - (k i).1) := by
  rw [Fintype.card_piFinset]
  have hsplit :
      (∏ t : Fin (2 * p), (allowedSet G p z k hk t).card) =
        (∏ j : Fin p, (allowedSet G p z k hk ⟨j.1, by omega⟩).card) *
          (∏ j : Fin p, (allowedSet G p z k hk ⟨p + j.1, by omega⟩).card) := by
    let e : Fin (p + p) ≃ Fin (2 * p) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_add]
    congr 1
  rw [hsplit]
  have hfirst :
      (∏ j : Fin p, (allowedSet G p z k hk ⟨j.1, by omega⟩).card) =
        ∏ i : Fin z.length, (betaCount G (z.take (i.1 + 1))) ^ (nextPos k i - (k i).1) := by
    have hterm : ∀ j : Fin p,
        (allowedSet G p z k hk ⟨j.1, by omega⟩).card =
          betaCount G (z.take ((intervalOf k hk j).1 + 1)) := by
      intro j; unfold allowedSet
      have hlt : (⟨j.1, by omega⟩ : Fin (2 * p)).1 < p := j.2
      simp only [hlt, ↓reduceDIte, betaCount_def, Fin.eta]
      congr 1; ext v; simp
    simp_rw [hterm]
    rw [← Finset.prod_fiberwise_of_maps_to (g := intervalOf k hk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.prod_congr rfl; intro i _
    have hconst :
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ intervalOf k hk j = i),
          betaCount G (z.take ((intervalOf k hk j).1 + 1))) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin p ↦ intervalOf k hk j = i),
          betaCount G (z.take (i.1 + 1)) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.prod_const, card_interval_fiber hk i]
  have hsecond :
      (∏ j : Fin p, (allowedSet G p z k hk ⟨p + j.1, by omega⟩).card) =
        ∏ i : Fin z.length, (i.1 + 1) ^ (nextPos k i - (k i).1 - 1) := by
    have hterm : ∀ j : Fin p,
        (allowedSet G p z k hk ⟨p + j.1, by omega⟩).card =
          if j = k (intervalOf k hk j) then 1 else (intervalOf k hk j).1 + 1 := by
      intro j; unfold allowedSet
      have hnot : ¬ (⟨p + j.1, by omega⟩ : Fin (2 * p)).1 < p := by dsimp; omega
      simp only [hnot, ↓reduceDIte]
      have hj_eq : (⟨p + j.1 - p, by omega⟩ : Fin p) = j := by ext; dsimp; omega
      simp only [hj_eq]
      split_ifs with hjk
      · simp
      · rw [List.toFinset_card_of_nodup hnd.take, List.length_take]
        exact min_eq_left (Nat.succ_le_of_lt (intervalOf k hk j).2)
    simp_rw [hterm]
    rw [← Finset.prod_fiberwise_of_maps_to (g := intervalOf k hk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.prod_congr rfl; intro i _
    set F := Finset.univ.filter fun j : Fin p ↦ intervalOf k hk j = i
    have hki_mem : k i ∈ F := by simp [F, intervalOf_self]
    rw [← Finset.mul_prod_erase F _ hki_mem]
    have hki_val : (if k i = k (intervalOf k hk (k i)) then 1 else (intervalOf k hk (k i)).1 + 1) =
        1 := by simp [intervalOf_self]
    rw [hki_val, one_mul]
    have hconst :
        (∏ j ∈ F.erase (k i),
          if j = k (intervalOf k hk j) then 1 else (intervalOf k hk j).1 + 1) =
        ∏ _j ∈ F.erase (k i), (i.1 + 1) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [Finset.mem_erase] at hj
      have hji : intervalOf k hk j = i := by simpa [F] using hj.2
      simp [hji, hj.1]
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hki_mem, card_interval_fiber hk i]
  rw [hfirst, hsecond, mul_comm, ← Finset.prod_mul_distrib]

/-- **Proposition 6 (`prop:count1`, L1153–1162)**: for any finite graph `G` and patience `0 < p`,
the number of strongly synchronizing words of length `2 * p` equals the sum of the trace weights
`N_z` over all valid traces `z`. -/
theorem prop_count1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (hp : 0 < p) :
    stronglySyncCount G p = ∑ z ∈ validTraces G, traceWeight G p z := by
  classical
  rw [stronglySyncCount_def]
  set S : Finset (Fin (2 * p) → V) :=
    Finset.univ.filter fun w : Fin (2 * p) → V ↦ IsStronglySynchronizing G p (List.ofFn w)
  have hS_eq :
      (let _ := decidableIsStronglySynchronizing G p
       (Finset.univ.filter fun w : Fin (2 * p) → V ↦
         IsStronglySynchronizing G p (List.ofFn w)).card) = S.card := by
    dsimp only; congr 1; ext w; simp [S]
  rw [hS_eq]
  have hmaps : ∀ w ∈ S, wordTrace p (List.ofFn w) ∈ validTraces G := by
    intro w hw
    have hs : IsStronglySynchronizing G p (List.ofFn w) := by simpa [S] using hw
    rw [isStronglySynchronizing_iff] at hs
    rw [mem_validTraces_iff]
    refine ⟨?_, nodup_wordTrace p (List.ofFn w), ?_⟩
    · intro hnil
      have hmem : w ⟨p, by omega⟩ ∈ wordTrace p (List.ofFn w) := by
        rw [mem_wordTrace_iff, ofFn_drop_eq, List.mem_ofFn]
        exact ⟨⟨0, hp⟩, by simp⟩
      rw [hnil] at hmem; simp at hmem
    · refine ⟨w ⟨p - 1, by omega⟩, fun a ha ↦ ?_⟩
      rw [mem_wordTrace_iff, ofFn_drop_eq, List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      have hsync := hs.2 ⟨p - 1, by omega⟩ ⟨j.1, by dsimp; omega⟩ (by simp; omega) (by simp; omega)
      rw [List.getElem_ofFn, List.getElem_ofFn] at hsync
      exact hsync
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl; intro z hz
  obtain ⟨_, hnd, _⟩ := (mem_validTraces_iff G z).mp hz
  rw [traceWeight_def]
  set Sz := S.filter fun w ↦ wordTrace p (List.ofFn w) = z
  have hdisj :
      Sz = (posSeqs p z.length).biUnion fun k ↦
        if hk : k ∈ posSeqs p z.length then Fintype.piFinset (allowedSet G p z k hk) else ∅ := by
    ext w
    simp only [Sz, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs, htr⟩
      obtain ⟨k, hk, hm⟩ := exists_matchesSpec_of_sync hp hs htr
      exact ⟨k, hk, by
        simp only [hk, ↓reduceDIte, Fintype.mem_piFinset]
        exact (matchesSpec_iff_mem_allowedSet G p z k hk w).mp hm⟩
    · rintro ⟨k, hk, hw⟩
      simp only [hk, ↓reduceDIte, Fintype.mem_piFinset] at hw
      exact sync_and_trace_of_matchesSpec hp hnd hk
        ((matchesSpec_iff_mem_allowedSet G p z k hk w).mpr hw)
  rw [hdisj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro k hk
    simp only [hk, ↓reduceDIte]
    exact card_matchesSpec G p z hnd k hk
  · intro k₁ hk₁ k₂ hk₂ hne
    have hk₁' : k₁ ∈ posSeqs p z.length := hk₁
    have hk₂' : k₂ ∈ posSeqs p z.length := hk₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    simp only [hk₁', ↓reduceDIte, Fintype.mem_piFinset] at hw₁
    simp only [hk₂', ↓reduceDIte, Fintype.mem_piFinset] at hw₂
    exact hne (matchesSpec_unique_k hnd hk₁' hk₂'
      ((matchesSpec_iff_mem_allowedSet G p z k₁ hk₁' w).mpr hw₁)
      ((matchesSpec_iff_mem_allowedSet G p z k₂ hk₂' w).mpr hw₂))

end Proposition8

section TraceWeightSmallLength

variable {V : Type*}

private def weight2 (b₁ b₂ p : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 1 p, b₁ ^ k * (2 ^ (p - k - 1) * b₂ ^ (p - k))

private def weight3 (b₁ b₂ b₃ p : ℕ) : ℕ :=
  ∑ k₂ ∈ Finset.Ico 2 p,
    ∑ k₁ ∈ Finset.Ico 1 k₂,
      b₁ ^ k₁ * (2 ^ (k₂ - k₁ - 1) * b₂ ^ (k₂ - k₁)) * (3 ^ (p - k₂ - 1) * b₃ ^ (p - k₂))

private lemma traceWeight_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (p : ℕ) (hp : 1 ≤ p) :
    traceWeight G p [a] = (betaCount G [a]) ^ p := by
  rw [traceWeight_def]
  have hpos : posSeqs p 1 = {fun _ : Fin 1 ↦ ⟨0, by omega⟩} := by
    ext k; simp only [mem_posSeqs_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, h0⟩; funext i; fin_cases i; ext; exact h0 0 rfl
    · rintro rfl
      refine ⟨Nat.one_pos, fun x y hxy ↦ ?_, fun _ _ ↦ rfl⟩
      fin_cases x; fin_cases y; exact (lt_irrefl _ hxy).elim
  rw [show ([a] : List V).length = 1 from rfl, hpos, Finset.sum_singleton]
  simp [nextPos_def]

private lemma traceWeight_pair [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (p : ℕ) (hp : 1 ≤ p) :
    traceWeight G p [a, b] = weight2 (betaCount G [a]) (betaCount G [a, b]) p := by
  rw [traceWeight_def, weight2, show ([a, b] : List V).length = 2 from rfl]
  refine Finset.sum_bij (fun k _ ↦ (k 1).1) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨_, hsm, h0⟩ := (mem_posSeqs_iff p 2 k).mp hk
    have hk0 : (k 0).1 = 0 := h0 0 rfl
    have hlt : (k 0).1 < (k 1).1 := hsm (by decide : (0 : Fin 2) < 1)
    exact Finset.mem_Ico.mpr ⟨by omega, (k 1).2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨_, _, h0₁⟩ := (mem_posSeqs_iff p 2 k₁).mp hk₁
    obtain ⟨_, _, h0₂⟩ := (mem_posSeqs_iff p 2 k₂).mp hk₂
    funext i; fin_cases i
    · ext; dsimp only; rw [h0₁ ⟨0, by decide⟩ rfl, h0₂ ⟨0, by decide⟩ rfl]
    · exact Fin.ext heq
  · intro m hm
    rw [Finset.mem_Ico] at hm
    let k : Fin 2 → Fin p := fun i ↦ if i = 0 then ⟨0, by omega⟩ else ⟨m, hm.2⟩
    refine ⟨k, (mem_posSeqs_iff p 2 k).mpr ⟨by omega, ?_, ?_⟩, by simp [k]⟩
    · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [k, Fin.lt_def]; omega
    · intro i hi; fin_cases i <;> simp_all [k]
  · intro k hk
    have hk0 : (k 0).1 = 0 := ((mem_posSeqs_iff p 2 k).mp hk).2.2 0 rfl
    rw [Fin.prod_univ_two]; simp [nextPos_def, hk0]

private lemma traceWeight_triple [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) (p : ℕ) (hp : 1 ≤ p) :
    traceWeight G p [a, b, c] =
      weight3 (betaCount G [a]) (betaCount G [a, b]) (betaCount G [a, b, c]) p := by
  rw [traceWeight_def, weight3, show ([a, b, c] : List V).length = 3 from rfl]
  rw [Finset.sum_sigma' (Finset.Ico 2 p) (fun k₂ ↦ Finset.Ico 1 k₂)
    (fun k₂ k₁ ↦ betaCount G [a] ^ k₁ * (2 ^ (k₂ - k₁ - 1) * betaCount G [a, b] ^ (k₂ - k₁)) *
      (3 ^ (p - k₂ - 1) * betaCount G [a, b, c] ^ (p - k₂)))]
  refine Finset.sum_bij (fun k _ ↦ ⟨(k 2).1, (k 1).1⟩) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨_, hsm, h0⟩ := (mem_posSeqs_iff p 3 k).mp hk
    have hk0 : (k 0).1 = 0 := h0 0 rfl
    have h01 : (k 0).1 < (k 1).1 := hsm (by decide : (0 : Fin 3) < 1)
    have h12 : (k 1).1 < (k 2).1 := hsm (by decide : (1 : Fin 3) < 2)
    simp only [Finset.mem_sigma, Finset.mem_Ico]
    exact ⟨⟨by omega, (k 2).2⟩, ⟨by omega, h12⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨_, _, h0₁⟩ := (mem_posSeqs_iff p 3 k₁).mp hk₁
    obtain ⟨_, _, h0₂⟩ := (mem_posSeqs_iff p 3 k₂).mp hk₂
    have h2 : (k₁ 2).1 = (k₂ 2).1 := congrArg Sigma.fst heq
    have h1 : (k₁ 1).1 = (k₂ 1).1 := by simpa using congrArg Sigma.snd heq
    funext i; fin_cases i
    · ext; dsimp only; rw [h0₁ ⟨0, by decide⟩ rfl, h0₂ ⟨0, by decide⟩ rfl]
    · exact Fin.ext h1
    · exact Fin.ext h2
  · rintro ⟨m₂, m₁⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_Ico] at hm
    let k : Fin 3 → Fin p := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨m₁, by omega⟩
      | ⟨2, _⟩ => ⟨m₂, hm.1.2⟩
    refine ⟨k, (mem_posSeqs_iff p 3 k).mpr ⟨by omega, ?_, ?_⟩, rfl⟩
    · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [k, Fin.lt_def] <;> omega
    · intro i hi; fin_cases i <;> simp_all [k]
  · intro k hk
    have hk0 : (k 0).1 = 0 := ((mem_posSeqs_iff p 3 k).mp hk).2.2 0 rfl
    rw [Fin.prod_univ_three]; simp [nextPos_def, hk0, mul_assoc]

private lemma weight2_succ (b₁ b₂ p : ℕ) (hp : 1 ≤ p) :
    weight2 b₁ b₂ (p + 1) = 2 * b₂ * weight2 b₁ b₂ p + b₁ ^ p * b₂ := by
  unfold weight2
  rw [Nat.Ico_succ_right_eq_insert_Ico hp, Finset.sum_insert (by simp), add_comm]
  congr 1
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mem_Ico] at hk
    rw [show p + 1 - k - 1 = (p - k - 1) + 1 by omega, show p + 1 - k = (p - k) + 1 by omega,
      pow_succ, pow_succ]
    ring
  · simp

private lemma weight3_succ (b₁ b₂ b₃ p : ℕ) (hp : 1 ≤ p) :
    weight3 b₁ b₂ b₃ (p + 1) = 3 * b₃ * weight3 b₁ b₂ b₃ p + b₃ * weight2 b₁ b₂ p := by
  by_cases hp1 : p = 1
  · subst hp1; simp [weight3, weight2]
  · unfold weight3 weight2
    rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : 2 ≤ p), Finset.sum_insert (by simp), add_comm]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k₂ hk₂
      rw [Finset.mem_Ico] at hk₂
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k₁ _
      rw [show p + 1 - k₂ - 1 = (p - k₂ - 1) + 1 by omega, show p + 1 - k₂ = (p - k₂) + 1 by omega,
        pow_succ, pow_succ]
      ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k₁ _
      simp only [show p + 1 - p = 1 by omega, pow_one]
      ring

private lemma rat_pow_pred (a : ℚ) (m : ℕ) (hm : 1 ≤ m) : a ^ m = a * a ^ (m - 1) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  ring

private lemma rat_four_pow (m : ℕ) (hm : 1 ≤ m) :
    (4 : ℚ) ^ m = 2 * (2 : ℚ) ^ (2 * m - 1) := by
  conv_lhs =>
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * m = (2 * m - 1) + 1 by omega,
      pow_succ]
  ring

private lemma weight2_3_2_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight2 3 2 p : ℚ) = (3 / 2 : ℚ) * 4 ^ p - 2 * 3 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight2]; norm_num
  | succ m hm ih => rw [weight2_succ 3 2 m hm]; push_cast; rw [ih]; ring

private lemma weight2_2_2_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight2 2 2 p : ℚ) = (1 / 2 : ℚ) * 4 ^ p - 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight2]; norm_num
  | succ m hm ih => rw [weight2_succ 2 2 m hm]; push_cast; rw [ih]; ring

private lemma weight2_2_1_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight2 2 1 p : ℚ) = ((p : ℚ) - 1) * 2 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight2]
  | succ m hm ih =>
    rw [weight2_succ 2 1 m hm]; push_cast; rw [ih, rat_pow_pred 2 m hm]; ring

private lemma weight3_3_2_1_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight3 3 2 1 p : ℚ) = 3 * 2 ^ (2 * p - 1) - (2 * (p : ℚ) + 4) * 3 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight3]; norm_num
  | succ m hm ih =>
    rw [weight3_succ 3 2 1 m hm]; push_cast; rw [ih, weight2_3_2_rat m hm]
    rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add,
      rat_four_pow m hm, rat_pow_pred 3 m hm]
    ring

private lemma weight3_2_2_1_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight3 2 2 1 p : ℚ) = 2 ^ (2 * p - 1) - 4 * 3 ^ (p - 1) + 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight3]; norm_num
  | succ m hm ih =>
    rw [weight3_succ 2 2 1 m hm]; push_cast; rw [ih, weight2_2_2_rat m hm]
    rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add,
      rat_four_pow m hm, rat_pow_pred 3 m hm]
    ring

private lemma weight3_2_1_1_rat (p : ℕ) (hp : 1 ≤ p) :
    (weight3 2 1 1 p : ℚ) = 2 * 3 ^ (p - 1) - ((p : ℚ) + 1) * 2 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => simp [weight3]; norm_num
  | succ m hm ih =>
    rw [weight3_succ 2 1 1 m hm]; push_cast
    rw [ih, weight2_2_1_rat m hm, rat_pow_pred 3 m hm, rat_pow_pred 2 m hm]
    ring

end TraceWeightSmallLength

section PawGraph

/-- The paw graph on `Fin 4`: leaf `0` attached to hub `1`, which forms a triangle with `2` and
`3`. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Decidable adjacency for `pawGraph`. -/
scoped instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun a b ↦
  decidable_of_iff
    ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
    Iff.rfl

/-- Explicit list of all 16 valid traces of the paw graph. -/
@[expose] def pawTraces : List (List (Fin 4)) :=
  [ [0], [1], [2], [3],
    [0, 2], [0, 3], [2, 0], [2, 3], [3, 0], [3, 2],
    [0, 2, 3], [0, 3, 2], [2, 0, 3], [2, 3, 0], [3, 0, 2], [3, 2, 0] ]

/-- The 16 listed paw-graph traces are pairwise distinct. -/
theorem pawTraces_nodup : pawTraces.Nodup := by decide

/-- The valid traces of the paw graph are precisely the 16 lists in `pawTraces`. -/
theorem validTraces_pawGraph : validTraces pawGraph = pawTraces.toFinset := by
  have h1_mem : ∀ a : Fin 4, a ≠ 1 → [a] ∈ pawTraces := by decide
  have h2_mem : ∀ a b : Fin 4, a ≠ b → a ≠ 1 → b ≠ 1 → [a, b] ∈ pawTraces := by decide
  have h3_mem : ∀ a b c : Fin 4,
      a ≠ b → a ≠ c → b ≠ c → a ≠ 1 → b ≠ 1 → c ≠ 1 → [a, b, c] ∈ pawTraces := by
    decide
  have hvalid : ∀ z ∈ pawTraces,
      z ≠ [] ∧ z.Nodup ∧ ∃ v : Fin 4, ∀ a ∈ z, ¬ pawGraph.Adj v a := by
    decide
  ext z
  rw [mem_validTraces_iff, List.mem_toFinset]
  constructor
  · rintro ⟨hne, hnd, v, hv⟩
    by_cases h1 : (1 : Fin 4) ∈ z
    · have hv1 : v = 1 := by
        have hna := hv 1 h1; fin_cases v <;> simp [pawGraph] at hna ⊢
      subst hv1
      have hall1 : ∀ a ∈ z, a = 1 := fun a ha ↦ by
        have hna := hv a ha; fin_cases a <;> simp [pawGraph] at hna ⊢
      cases z with
      | nil => exact (hne rfl).elim
      | cons a t =>
        have ha1 : a = 1 := hall1 a (by simp); subst ha1
        cases t with
        | nil => decide
        | cons b _ =>
          have hb1 : b = 1 := hall1 b (by simp); subst hb1; simp at hnd
    · match z with
      | [] => exact (hne rfl).elim
      | [a] => exact h1_mem a (fun h ↦ h1 (by simp [h]))
      | [a, b] =>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd h1
        exact h2_mem a b hnd.1 (Ne.symm h1.1) (Ne.symm h1.2)
      | [a, b, c] =>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd h1
        exact h3_mem a b c hnd.1.1 hnd.1.2 hnd.2.1
          (Ne.symm h1.1) (Ne.symm h1.2.1) (Ne.symm h1.2.2)
      | a :: b :: c :: d :: t =>
        have hsub : (a :: b :: c :: d :: t).toFinset ⊆ ({0, 2, 3} : Finset (Fin 4)) := by
          intro x hx; rw [List.mem_toFinset] at hx
          have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
          fin_cases x <;> simp_all
        have hcard : (a :: b :: c :: d :: t).length ≤ 3 := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact le_trans (Finset.card_le_card hsub) (by decide)
        simp at hcard
  · exact hvalid z

/-- Trace weight formula for `[0]` in the paw graph. -/
theorem traceWeight_paw_0 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [0] : ℚ) = 3 ^ p := by
  rw [traceWeight_singleton pawGraph 0 p hp, show betaCount pawGraph [0] = 3 by
    rw [betaCount_def]; decide]
  push_cast; rfl

/-- Trace weight formula for `[1]` in the paw graph. -/
theorem traceWeight_paw_1 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [1] : ℚ) = 1 := by
  rw [traceWeight_singleton pawGraph 1 p hp, show betaCount pawGraph [1] = 1 by
    rw [betaCount_def]; decide]
  simp

/-- Trace weight formula for `[2]` in the paw graph. -/
theorem traceWeight_paw_2 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [2] : ℚ) = 2 ^ p := by
  rw [traceWeight_singleton pawGraph 2 p hp, show betaCount pawGraph [2] = 2 by
    rw [betaCount_def]; decide]
  push_cast; rfl

/-- Trace weight formula for `[3]` in the paw graph. -/
theorem traceWeight_paw_3 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [3] : ℚ) = 2 ^ p := by
  rw [traceWeight_singleton pawGraph 3 p hp, show betaCount pawGraph [3] = 2 by
    rw [betaCount_def]; decide]
  push_cast; rfl

/-- Trace weight formula for `[0, 2]` in the paw graph. -/
theorem traceWeight_paw_02 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [0, 2] : ℚ) = (3 / 2 : ℚ) * 4 ^ p - 2 * 3 ^ p := by
  rw [traceWeight_pair pawGraph 0 2 p hp,
    show betaCount pawGraph [0] = 3 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 2] = 2 by rw [betaCount_def]; decide]
  exact weight2_3_2_rat p hp

/-- Trace weight formula for `[0, 3]` in the paw graph. -/
theorem traceWeight_paw_03 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [0, 3] : ℚ) = (3 / 2 : ℚ) * 4 ^ p - 2 * 3 ^ p := by
  rw [traceWeight_pair pawGraph 0 3 p hp,
    show betaCount pawGraph [0] = 3 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 3] = 2 by rw [betaCount_def]; decide]
  exact weight2_3_2_rat p hp

/-- Trace weight formula for `[2, 0]` in the paw graph. -/
theorem traceWeight_paw_20 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [2, 0] : ℚ) = (1 / 2 : ℚ) * 4 ^ p - 2 ^ p := by
  rw [traceWeight_pair pawGraph 2 0 p hp,
    show betaCount pawGraph [2] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 0] = 2 by rw [betaCount_def]; decide]
  exact weight2_2_2_rat p hp

/-- Trace weight formula for `[3, 0]` in the paw graph. -/
theorem traceWeight_paw_30 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [3, 0] : ℚ) = (1 / 2 : ℚ) * 4 ^ p - 2 ^ p := by
  rw [traceWeight_pair pawGraph 3 0 p hp,
    show betaCount pawGraph [3] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 0] = 2 by rw [betaCount_def]; decide]
  exact weight2_2_2_rat p hp

/-- Trace weight formula for `[2, 3]` in the paw graph. -/
theorem traceWeight_paw_23 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [2, 3] : ℚ) = ((p : ℚ) - 1) * 2 ^ (p - 1) := by
  rw [traceWeight_pair pawGraph 2 3 p hp,
    show betaCount pawGraph [2] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 3] = 1 by rw [betaCount_def]; decide]
  exact weight2_2_1_rat p hp

/-- Trace weight formula for `[3, 2]` in the paw graph. -/
theorem traceWeight_paw_32 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [3, 2] : ℚ) = ((p : ℚ) - 1) * 2 ^ (p - 1) := by
  rw [traceWeight_pair pawGraph 3 2 p hp,
    show betaCount pawGraph [3] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 2] = 1 by rw [betaCount_def]; decide]
  exact weight2_2_1_rat p hp

/-- Trace weight formula for `[0, 2, 3]` in the paw graph. -/
theorem traceWeight_paw_023 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [0, 2, 3] : ℚ) =
      3 * 2 ^ (2 * p - 1) - (2 * (p : ℚ) + 4) * 3 ^ (p - 1) := by
  rw [traceWeight_triple pawGraph 0 2 3 p hp,
    show betaCount pawGraph [0] = 3 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 2] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 2, 3] = 1 by rw [betaCount_def]; decide]
  exact weight3_3_2_1_rat p hp

/-- Trace weight formula for `[0, 3, 2]` in the paw graph. -/
theorem traceWeight_paw_032 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [0, 3, 2] : ℚ) =
      3 * 2 ^ (2 * p - 1) - (2 * (p : ℚ) + 4) * 3 ^ (p - 1) := by
  rw [traceWeight_triple pawGraph 0 3 2 p hp,
    show betaCount pawGraph [0] = 3 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 3] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [0, 3, 2] = 1 by rw [betaCount_def]; decide]
  exact weight3_3_2_1_rat p hp

/-- Trace weight formula for `[2, 0, 3]` in the paw graph. -/
theorem traceWeight_paw_203 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [2, 0, 3] : ℚ) =
      2 ^ (2 * p - 1) - 4 * 3 ^ (p - 1) + 2 ^ p := by
  rw [traceWeight_triple pawGraph 2 0 3 p hp,
    show betaCount pawGraph [2] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 0] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 0, 3] = 1 by rw [betaCount_def]; decide]
  exact weight3_2_2_1_rat p hp

/-- Trace weight formula for `[3, 0, 2]` in the paw graph. -/
theorem traceWeight_paw_302 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [3, 0, 2] : ℚ) =
      2 ^ (2 * p - 1) - 4 * 3 ^ (p - 1) + 2 ^ p := by
  rw [traceWeight_triple pawGraph 3 0 2 p hp,
    show betaCount pawGraph [3] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 0] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 0, 2] = 1 by rw [betaCount_def]; decide]
  exact weight3_2_2_1_rat p hp

/-- Trace weight formula for `[2, 3, 0]` in the paw graph. -/
theorem traceWeight_paw_230 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [2, 3, 0] : ℚ) =
      2 * 3 ^ (p - 1) - ((p : ℚ) + 1) * 2 ^ (p - 1) := by
  rw [traceWeight_triple pawGraph 2 3 0 p hp,
    show betaCount pawGraph [2] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 3] = 1 by rw [betaCount_def]; decide,
    show betaCount pawGraph [2, 3, 0] = 1 by rw [betaCount_def]; decide]
  exact weight3_2_1_1_rat p hp

/-- Trace weight formula for `[3, 2, 0]` in the paw graph. -/
theorem traceWeight_paw_320 (p : ℕ) (hp : 1 ≤ p) :
    (traceWeight pawGraph p [3, 2, 0] : ℚ) =
      2 * 3 ^ (p - 1) - ((p : ℚ) + 1) * 2 ^ (p - 1) := by
  rw [traceWeight_triple pawGraph 3 2 0 p hp,
    show betaCount pawGraph [3] = 2 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 2] = 1 by rw [betaCount_def]; decide,
    show betaCount pawGraph [3, 2, 0] = 1 by rw [betaCount_def]; decide]
  exact weight3_2_1_1_rat p hp

/-- Closed-form number of strongly synchronizing words of length `2 * p` in the paw graph for
every `1 ≤ p`. -/
theorem stronglySyncCount_pawGraph (p : ℕ) (hp : 1 ≤ p) :
    (stronglySyncCount pawGraph p : ℚ) =
      1 + 2 ^ (2 * p + 3) - 3 ^ (p + 1) - 4 * ((p : ℚ) + 3) * 3 ^ (p - 1) := by
  rw [prop_count1 pawGraph p hp, validTraces_pawGraph, Nat.cast_sum,
    List.sum_toFinset _ pawTraces_nodup]
  simp only [pawTraces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [traceWeight_paw_0 p hp, traceWeight_paw_1 p hp, traceWeight_paw_2 p hp,
    traceWeight_paw_3 p hp, traceWeight_paw_02 p hp, traceWeight_paw_03 p hp,
    traceWeight_paw_20 p hp, traceWeight_paw_23 p hp, traceWeight_paw_30 p hp,
    traceWeight_paw_32 p hp, traceWeight_paw_023 p hp, traceWeight_paw_032 p hp,
    traceWeight_paw_203 p hp, traceWeight_paw_230 p hp, traceWeight_paw_302 p hp,
    traceWeight_paw_320 p hp]
  rw [show 2 * p + 3 = (2 * p - 1) + 4 by omega, pow_add,
    rat_four_pow p hp, rat_pow_pred 2 p hp, rat_pow_pred 3 p hp,
    show p + 1 = (p - 1) + 2 by omega, pow_add]
  ring

/-- Concrete evaluation of `stronglySyncCount pawGraph 1`. -/
theorem stronglySyncCount_pawGraph_one : stronglySyncCount pawGraph 1 = 8 :=
  Nat.cast_injective (R := ℚ) (by rw [stronglySyncCount_pawGraph 1 le_rfl]; norm_num)

/-- Concrete evaluation of `stronglySyncCount pawGraph 2`. -/
theorem stronglySyncCount_pawGraph_two : stronglySyncCount pawGraph 2 = 42 :=
  Nat.cast_injective (R := ℚ) (by rw [stronglySyncCount_pawGraph 2 (by omega)]; norm_num)

end PawGraph

end Papers.arxiv_2202_09341
