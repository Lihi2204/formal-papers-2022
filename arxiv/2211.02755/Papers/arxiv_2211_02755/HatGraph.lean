/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.GreedyAndSamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2211_02755.ForbiddenSetsTheorem
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Hat Graph and Virtual Algorithm Analysis (Sections 3.4 & 4.3)

This module formalizes Definition `\label{def:HatGraph}` (Section 3.4) and the complete analysis
of the Virtual Algorithm on the Hat Graph from Section 4.3 of Simon Park, *Extension of Simple
Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`).

## Main definitions

* `Papers.arxiv_2211_02755.HatVertex`, `Papers.arxiv_2211_02755.HatEdge`,
  `Papers.arxiv_2211_02755.hatGraph`, `Papers.arxiv_2211_02755.hatMatroid`:
  the Hat Graph `H_n` (`n + 2` vertices, `2n + 1` edges) and its graphic matroid.
* `Papers.arxiv_2211_02755.IsHatWeight`, `Papers.arxiv_2211_02755.hatWeight`:
  the Hat Graph weight ordering `v(e_∞) > v(t_1) > … > v(t_n) > v(b_1) > … > v(b_n) ≥ 0`.

## Main results

* `Papers.arxiv_2211_02755.hatMatroid_indep_iff`,
  `Papers.arxiv_2211_02755.mem_mwbOn_hatMatroid_eInfty`,
  `Papers.arxiv_2211_02755.mem_mwbOn_hatMatroid_topEdge`,
  `Papers.arxiv_2211_02755.mem_mwbOn_hatMatroid_botEdge`: exact independence and `MWB`
  characterizations on the Hat Graph.
* `Papers.arxiv_2211_02755.lemma_virtualHatGraphConstant1`,
  `Papers.arxiv_2211_02755.lemma_virtualHatGraphConstant2`,
  `Papers.arxiv_2211_02755.prop_virtualHatGraphConstant`: the Claw Blocker argument
  (`Pr[e_∞ ∈ A] ≥ p^2 (1 - p)`).
* `Papers.arxiv_2211_02755.prop_virtualAlgoForbiddenSets`: the Virtual Algorithm has Strong
  Forbidden Sets (hence Forbidden Sets) of size `2` on the Hat Graph.
* `Papers.arxiv_2211_02755.thm_virtualHatGraphConstant`: the Virtual Algorithm with `p = 1 / 2`
  achieves probability competitive ratio `1 / 4` on the Hat Graph.
-/

public section

open Set Matroid Graph MeasureTheory
open scoped BigOperators ENNReal Graph

namespace Papers.arxiv_2211_02755

/-! ### Definition `\label{def:HatGraph}` -/

section HatGraphDef

/-- Vertices of the Hat Graph `H_n`: `v_t` (`top`), `v_b` (`bot`), and `v_1, …, v_n` (`mid i`). -/
inductive HatVertex (n : ℕ) where
  | top
  | bot
  | mid (i : Fin n)
  deriving DecidableEq

/-- Edges of the Hat Graph `H_n`: `e_∞` (`eInfty`), `t_i` (`topEdge i`), and `b_i` (`botEdge i`). -/
inductive HatEdge (n : ℕ) where
  | eInfty
  | topEdge (i : Fin n)
  | botEdge (i : Fin n)
  deriving DecidableEq

/-- Equivalence `HatVertex n ≃ Unit ⊕ Unit ⊕ Fin n`. -/
def hatVertexEquiv (n : ℕ) : HatVertex n ≃ Unit ⊕ Unit ⊕ Fin n where
  toFun
    | .top => Sum.inl ()
    | .bot => Sum.inr (Sum.inl ())
    | .mid i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .top
    | Sum.inr (Sum.inl ()) => .bot
    | Sum.inr (Sum.inr i) => .mid i
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (⟨⟩ | i) <;> rfl

/-- Equivalence `HatEdge n ≃ Unit ⊕ Fin n ⊕ Fin n`. -/
def hatEdgeEquiv (n : ℕ) : HatEdge n ≃ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .eInfty => Sum.inl ()
    | .topEdge i => Sum.inr (Sum.inl i)
    | .botEdge i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .eInfty
    | Sum.inr (Sum.inl i) => .topEdge i
    | Sum.inr (Sum.inr i) => .botEdge i
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (i | i) <;> rfl

instance instFintypeHatVertex (n : ℕ) : Fintype (HatVertex n) :=
  Fintype.ofEquiv _ (hatVertexEquiv n).symm

instance instFintypeHatEdge (n : ℕ) : Fintype (HatEdge n) :=
  Fintype.ofEquiv _ (hatEdgeEquiv n).symm

/-- Number of vertices of the Hat Graph `H_n` is `n + 2`. -/
theorem card_hatVertex (n : ℕ) : Fintype.card (HatVertex n) = n + 2 := by
  rw [Fintype.card_congr (hatVertexEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Number of edges of the Hat Graph `H_n` is `2n + 1`. -/
theorem card_hatEdge (n : ℕ) : Fintype.card (HatEdge n) = 2 * n + 1 := by
  rw [Fintype.card_congr (hatEdgeEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Endpoint assignment for the Hat Graph `H_n`. -/
def hatEnds (n : ℕ) : HatEdge n → HatVertex n × HatVertex n
  | .eInfty => (.top, .bot)
  | .topEdge i => (.top, .mid i)
  | .botEdge i => (.bot, .mid i)

/-- The Hat Graph `H_n`. -/
def hatGraph (n : ℕ) : Graph (HatVertex n) (HatEdge n) :=
  graphOfEnds (hatEnds n)

/-- The graphic matroid of the Hat Graph `H_n`. -/
noncomputable def hatMatroid (n : ℕ) : Matroid (HatEdge n) :=
  (hatGraph n).cycleMatroid

/-- The edge set of `hatGraph n` is `Set.univ`. -/
theorem hatGraph_edgeSet (n : ℕ) : E(hatGraph n) = Set.univ :=
  graphOfEnds_edgeSet (hatEnds n)

/-- The ground set of `hatMatroid n` is `Set.univ`. -/
theorem hatMatroid_ground (n : ℕ) : (hatMatroid n).E = Set.univ :=
  graphOfEnds_cycleMatroid_ground (hatEnds n)

/-- Incidence of `.eInfty` in `hatGraph n`. -/
theorem hatGraph_isLink_eInfty (n : ℕ) : (hatGraph n).IsLink .eInfty .top .bot := by
  rw [hatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

/-- Incidence of `.topEdge i` in `hatGraph n`. -/
theorem hatGraph_isLink_topEdge {n : ℕ} (i : Fin n) :
    (hatGraph n).IsLink (.topEdge i) .top (.mid i) := by
  rw [hatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

/-- Incidence of `.botEdge i` in `hatGraph n`. -/
theorem hatGraph_isLink_botEdge {n : ℕ} (i : Fin n) :
    (hatGraph n).IsLink (.botEdge i) .bot (.mid i) := by
  rw [hatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

/-- Weight ordering predicate on the Hat Graph:
`v(e_∞) > v(t_1) > … > v(t_n) > v(b_1) > … > v(b_n) ≥ 0`. -/
structure IsHatWeight (n : ℕ) (v : HatEdge n → ℝ) : Prop where
  /-- Nonnegativity of all edge weights. -/
  nonneg : ∀ e, 0 ≤ v e
  /-- Every top edge is strictly lighter than `e_∞`. -/
  top_lt_eInfty : ∀ i, v (.topEdge i) < v .eInfty
  /-- Every bottom edge is strictly lighter than `e_∞`. -/
  bot_lt_eInfty : ∀ i, v (.botEdge i) < v .eInfty
  /-- Top-edge weights decrease strictly with index. -/
  top_anti : ∀ i j : Fin n, i < j → v (.topEdge j) < v (.topEdge i)
  /-- Every bottom edge is strictly lighter than every top edge. -/
  bot_lt_top : ∀ i j : Fin n, v (.botEdge i) < v (.topEdge j)
  /-- Bottom-edge weights decrease strictly with index. -/
  bot_anti : ∀ i j : Fin n, i < j → v (.botEdge j) < v (.botEdge i)

/-- Every Hat Graph weight function is injective. -/
theorem IsHatWeight.injective {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v) :
    Function.Injective v := by
  intro e₁ e₂ heq
  cases e₁ with
  | eInfty =>
    cases e₂ with
    | eInfty => rfl
    | topEdge j => exact absurd heq (ne_of_gt (hv.top_lt_eInfty j))
    | botEdge j => exact absurd heq (ne_of_gt (hv.bot_lt_eInfty j))
  | topEdge i =>
    cases e₂ with
    | eInfty => exact absurd heq (ne_of_lt (hv.top_lt_eInfty i))
    | topEdge j =>
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (ne_of_gt (hv.top_anti i j hlt))
      · rfl
      · exact absurd heq (ne_of_lt (hv.top_anti j i hgt))
    | botEdge j => exact absurd heq (ne_of_gt (hv.bot_lt_top j i))
  | botEdge i =>
    cases e₂ with
    | eInfty => exact absurd heq (ne_of_lt (hv.bot_lt_eInfty i))
    | topEdge j => exact absurd heq (ne_of_lt (hv.bot_lt_top i j))
    | botEdge j =>
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (ne_of_gt (hv.bot_anti i j hlt))
      · rfl
      · exact absurd heq (ne_of_lt (hv.bot_anti j i hgt))

/-- Canonical concrete Hat Graph weight function with `v(e_∞) = M`, `v(t_i) = 2n - i`,
`v(b_i) = n - i`. -/
def hatWeight (n : ℕ) (M : ℝ) : HatEdge n → ℝ
  | .eInfty => M
  | .topEdge i => (2 * n : ℝ) - (i.1 : ℝ)
  | .botEdge i => (n : ℝ) - (i.1 : ℝ)

/-- The canonical weight of `e_∞` on `hatGraph n` is `M`. -/
@[simp]
theorem hatWeight_eInfty (n : ℕ) (M : ℝ) : hatWeight n M .eInfty = M := by
  rw [hatWeight]

/-- Every non-`e_∞` edge of `hatGraph n` has canonical weight at most `2n`. -/
theorem hatWeight_le_two_mul_of_ne_eInfty {n : ℕ} (M : ℝ) {e : HatEdge n}
    (hne : e ≠ .eInfty) : hatWeight n M e ≤ (2 * n : ℝ) := by
  cases e with
  | eInfty => exact absurd rfl hne
  | topEdge i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [hatWeight]; linarith
  | botEdge i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [hatWeight]; linarith

/-- `hatWeight n M` satisfies `IsHatWeight n` whenever `2n < M`. -/
theorem isHatWeight_hatWeight {n : ℕ} {M : ℝ} (hM : (2 * n : ℝ) < M) :
    IsHatWeight n (hatWeight n M) where
  nonneg e := by
    cases e with
    | eInfty =>
      have : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
      simp only [hatWeight]; linarith
    | topEdge i =>
      have hi : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [hatWeight]; linarith
    | botEdge i =>
      have hi : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [hatWeight]; linarith
  top_lt_eInfty i := by
    have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [hatWeight]; linarith
  bot_lt_eInfty i := by
    have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [hatWeight]; linarith
  top_anti i j hij := by
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [hatWeight]; linarith
  bot_lt_top i j := by
    have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    simp only [hatWeight]; linarith
  bot_anti i j hij := by
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [hatWeight]; linarith

end HatGraphDef

/-! ### Reachability, Closure, Independence, and `MWB` on the Hat Graph -/

section HatMatroidAPI

/-- 2-coloring invariant on `(hatGraph n).restrict S`: if `e_∞ ∉ S` and no claw has both edges in
`S`, then every edge of `S` preserves `side`. -/
private theorem hatGraph_side_invariant {n : ℕ} {S : Set (HatEdge n)}
    (he : HatEdge.eInfty ∉ S)
    (hclaw : ∀ k : Fin n, ¬ (HatEdge.topEdge k ∈ S ∧ HatEdge.botEdge k ∈ S))
    {x y : HatVertex n} (hreach : ((hatGraph n).restrict S).Reachable x y) :
    let side : HatVertex n → Prop := fun v => match v with
      | .top => True
      | .bot => False
      | .mid k => HatEdge.topEdge k ∈ S
    side x ↔ side y := by
  intro side
  obtain ⟨hxV, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach hxV
  induction p with
  | nil => exact Iff.rfl
  | cons f hf _ ih =>
    rcases hf with ⟨hfS, hfl⟩
    rw [hatGraph, graphOfEnds_isLink] at hfl
    cases f with
    | eInfty => exact absurd hfS he
    | topEdge k =>
      simp only [hatEnds] at hfl
      rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (iff_true_intro hfS).symm.trans ih
      · exact (iff_true_intro hfS).trans ih
    | botEdge k =>
      simp only [hatEnds] at hfl
      have hnt : HatEdge.topEdge k ∉ S := fun ht => hclaw k ⟨ht, hfS⟩
      rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (iff_false_intro hnt).symm.trans ih
      · exact (iff_false_intro hnt).trans ih

/-- Reachability between `v_t` and `v_b` in `(hatGraph n).restrict S`. -/
theorem hatGraph_restrict_reachable_top_bot_iff {n : ℕ} (S : Set (HatEdge n)) :
    ((hatGraph n).restrict S).Reachable .top .bot ↔
      HatEdge.eInfty ∈ S ∨ ∃ i : Fin n, HatEdge.topEdge i ∈ S ∧ HatEdge.botEdge i ∈ S := by
  constructor
  · intro hr
    by_contra hnot
    push Not at hnot
    have hside := hatGraph_side_invariant hnot.1 (fun k h => hnot.2 k h.1 h.2) hr
    exact hside.mp trivial
  · rintro (he | ⟨i, ht, hb⟩)
    · exact (show ((hatGraph n).restrict S).IsLink .eInfty .top .bot from
        ⟨he, hatGraph_isLink_eInfty n⟩).reachable
    · have h1 : ((hatGraph n).restrict S).IsLink (.topEdge i) .top (.mid i) :=
        ⟨ht, hatGraph_isLink_topEdge i⟩
      have h2 : ((hatGraph n).restrict S).IsLink (.botEdge i) (.mid i) .bot :=
        ⟨hb, (hatGraph_isLink_botEdge i).symm⟩
      exact h1.reachable.trans h2.reachable

/-- Reachability between `v_t` and `v_i` in `(hatGraph n).restrict S`. -/
theorem hatGraph_restrict_reachable_top_mid_iff {n : ℕ} (S : Set (HatEdge n)) (i : Fin n) :
    ((hatGraph n).restrict S).Reachable .top (.mid i) ↔
      HatEdge.topEdge i ∈ S ∨
        (HatEdge.botEdge i ∈ S ∧
          (HatEdge.eInfty ∈ S ∨
            ∃ j : Fin n, j ≠ i ∧ HatEdge.topEdge j ∈ S ∧ HatEdge.botEdge j ∈ S)) := by
  constructor
  · intro hr
    by_cases ht : HatEdge.topEdge i ∈ S
    · exact Or.inl ht
    · right
      have hb : HatEdge.botEdge i ∈ S := by
        by_contra hnb
        obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
        have hinv : ∀ {x y : HatVertex n}, ((hatGraph n).restrict S).Walk x y →
            (x = .mid i ↔ y = .mid i) := by
          intro x y q
          induction q with
          | nil => exact Iff.rfl
          | cons f hf _ ih =>
            rcases hf with ⟨hfS, hfl⟩
            rw [hatGraph, graphOfEnds_isLink] at hfl
            cases f with
            | eInfty =>
              simp only [hatEnds] at hfl
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
            | topEdge k =>
              simp only [hatEnds] at hfl
              have hki : k ≠ i := fun h => ht (h ▸ hfS)
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
            | botEdge k =>
              simp only [hatEnds] at hfl
              have hki : k ≠ i := fun h => hnb (h ▸ hfS)
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        have := (hinv p).mpr rfl
        cases this
      refine ⟨hb, ?_⟩
      by_contra hnot
      push Not at hnot
      have hclaw : ∀ k : Fin n, ¬ (HatEdge.topEdge k ∈ S ∧ HatEdge.botEdge k ∈ S) := by
        intro k ⟨htk, hbk⟩
        by_cases hki : k = i
        · exact ht (hki ▸ htk)
        · exact hnot.2 k hki htk hbk
      have hside := hatGraph_side_invariant hnot.1 hclaw hr
      exact ht (hside.mp trivial)
  · rintro (ht | ⟨hb, he | ⟨j, _, htj, hbj⟩⟩)
    · exact (show ((hatGraph n).restrict S).IsLink (.topEdge i) .top (.mid i) from
        ⟨ht, hatGraph_isLink_topEdge i⟩).reachable
    · have h1 : ((hatGraph n).restrict S).IsLink .eInfty .top .bot :=
        ⟨he, hatGraph_isLink_eInfty n⟩
      have h2 : ((hatGraph n).restrict S).IsLink (.botEdge i) .bot (.mid i) :=
        ⟨hb, hatGraph_isLink_botEdge i⟩
      exact h1.reachable.trans h2.reachable
    · have h1 : ((hatGraph n).restrict S).IsLink (.topEdge j) .top (.mid j) :=
        ⟨htj, hatGraph_isLink_topEdge j⟩
      have h2 : ((hatGraph n).restrict S).IsLink (.botEdge j) (.mid j) .bot :=
        ⟨hbj, (hatGraph_isLink_botEdge j).symm⟩
      have h3 : ((hatGraph n).restrict S).IsLink (.botEdge i) .bot (.mid i) :=
        ⟨hb, hatGraph_isLink_botEdge i⟩
      exact (h1.reachable.trans h2.reachable).trans h3.reachable

/-- Reachability between `v_b` and `v_i` in `(hatGraph n).restrict S`. -/
theorem hatGraph_restrict_reachable_bot_mid_iff {n : ℕ} (S : Set (HatEdge n)) (i : Fin n) :
    ((hatGraph n).restrict S).Reachable .bot (.mid i) ↔
      HatEdge.botEdge i ∈ S ∨
        (HatEdge.topEdge i ∈ S ∧
          (HatEdge.eInfty ∈ S ∨
            ∃ j : Fin n, j ≠ i ∧ HatEdge.topEdge j ∈ S ∧ HatEdge.botEdge j ∈ S)) := by
  constructor
  · intro hr
    by_cases hb : HatEdge.botEdge i ∈ S
    · exact Or.inl hb
    · right
      have ht : HatEdge.topEdge i ∈ S := by
        by_contra hnt
        obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
        have hinv : ∀ {x y : HatVertex n}, ((hatGraph n).restrict S).Walk x y →
            (x = .mid i ↔ y = .mid i) := by
          intro x y q
          induction q with
          | nil => exact Iff.rfl
          | cons f hf _ ih =>
            rcases hf with ⟨hfS, hfl⟩
            rw [hatGraph, graphOfEnds_isLink] at hfl
            cases f with
            | eInfty =>
              simp only [hatEnds] at hfl
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
            | topEdge k =>
              simp only [hatEnds] at hfl
              have hki : k ≠ i := fun h => hnt (h ▸ hfS)
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
            | botEdge k =>
              simp only [hatEnds] at hfl
              have hki : k ≠ i := fun h => hb (h ▸ hfS)
              rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        have := (hinv p).mpr rfl
        cases this
      refine ⟨ht, ?_⟩
      by_contra hnot
      push Not at hnot
      have hclaw : ∀ k : Fin n, ¬ (HatEdge.topEdge k ∈ S ∧ HatEdge.botEdge k ∈ S) := by
        intro k ⟨htk, hbk⟩
        by_cases hki : k = i
        · exact hb (hki ▸ hbk)
        · exact hnot.2 k hki htk hbk
      have hside := hatGraph_side_invariant hnot.1 hclaw hr
      exact hside.mpr ht
  · rintro (hb | ⟨ht, he | ⟨j, _, htj, hbj⟩⟩)
    · exact (show ((hatGraph n).restrict S).IsLink (.botEdge i) .bot (.mid i) from
        ⟨hb, hatGraph_isLink_botEdge i⟩).reachable
    · have h1 : ((hatGraph n).restrict S).IsLink .eInfty .bot .top :=
        ⟨he, (hatGraph_isLink_eInfty n).symm⟩
      have h2 : ((hatGraph n).restrict S).IsLink (.topEdge i) .top (.mid i) :=
        ⟨ht, hatGraph_isLink_topEdge i⟩
      exact h1.reachable.trans h2.reachable
    · have h1 : ((hatGraph n).restrict S).IsLink (.botEdge j) .bot (.mid j) :=
        ⟨hbj, hatGraph_isLink_botEdge j⟩
      have h2 : ((hatGraph n).restrict S).IsLink (.topEdge j) (.mid j) .top :=
        ⟨htj, (hatGraph_isLink_topEdge j).symm⟩
      have h3 : ((hatGraph n).restrict S).IsLink (.topEdge i) .top (.mid i) :=
        ⟨ht, hatGraph_isLink_topEdge i⟩
      exact (h1.reachable.trans h2.reachable).trans h3.reachable

/-- Closure characterization for `.eInfty` in `hatMatroid n`. -/
theorem hatMatroid_mem_closure_eInfty_iff {n : ℕ} (S : Set (HatEdge n)) :
    HatEdge.eInfty ∈ (hatMatroid n).closure S ↔
      HatEdge.eInfty ∈ S ∨ ∃ i : Fin n, HatEdge.topEdge i ∈ S ∧ HatEdge.botEdge i ∈ S := by
  rw [hatMatroid, cycleMatroid_mem_closure_iff_reachable (hatGraph_edgeSet n)
    (hatGraph_isLink_eInfty n), hatGraph_restrict_reachable_top_bot_iff]

/-- Closure characterization for `.topEdge i` in `hatMatroid n`. -/
theorem hatMatroid_mem_closure_topEdge_iff {n : ℕ} (S : Set (HatEdge n)) (i : Fin n) :
    HatEdge.topEdge i ∈ (hatMatroid n).closure S ↔
      HatEdge.topEdge i ∈ S ∨
        (HatEdge.botEdge i ∈ S ∧
          (HatEdge.eInfty ∈ S ∨
            ∃ j : Fin n, j ≠ i ∧ HatEdge.topEdge j ∈ S ∧ HatEdge.botEdge j ∈ S)) := by
  rw [hatMatroid, cycleMatroid_mem_closure_iff_reachable (hatGraph_edgeSet n)
    (hatGraph_isLink_topEdge i), hatGraph_restrict_reachable_top_mid_iff]

/-- Closure characterization for `.botEdge i` in `hatMatroid n`. -/
theorem hatMatroid_mem_closure_botEdge_iff {n : ℕ} (S : Set (HatEdge n)) (i : Fin n) :
    HatEdge.botEdge i ∈ (hatMatroid n).closure S ↔
      HatEdge.botEdge i ∈ S ∨
        (HatEdge.topEdge i ∈ S ∧
          (HatEdge.eInfty ∈ S ∨
            ∃ j : Fin n, j ≠ i ∧ HatEdge.topEdge j ∈ S ∧ HatEdge.botEdge j ∈ S)) := by
  rw [hatMatroid, cycleMatroid_mem_closure_iff_reachable (hatGraph_edgeSet n)
    (hatGraph_isLink_botEdge i), hatGraph_restrict_reachable_bot_mid_iff]

/-- Exact independence characterization in `hatMatroid n`: a set `I` of edges is acyclic if and
only if it contains at most one `v_t`–`v_b` path (i.e., either no complete claw when `e_∞ ∈ I`,
and never two distinct complete claws). -/
theorem hatMatroid_indep_iff {n : ℕ} (I : Set (HatEdge n)) :
    (hatMatroid n).Indep I ↔
      (HatEdge.eInfty ∈ I → ∀ i : Fin n, ¬ (HatEdge.topEdge i ∈ I ∧ HatEdge.botEdge i ∈ I)) ∧
      (∀ i j : Fin n, i ≠ j → HatEdge.topEdge i ∈ I → HatEdge.botEdge i ∈ I →
        ¬ (HatEdge.topEdge j ∈ I ∧ HatEdge.botEdge j ∈ I)) := by
  constructor
  · intro hI
    refine ⟨fun he i ⟨ht, hb⟩ => ?_, fun i j hij hti hbi ⟨htj, hbj⟩ => ?_⟩
    · have hsub : (hatMatroid n).Indep (I \ {.eInfty}) := hI.subset sdiff_subset
      have hins : insert HatEdge.eInfty (I \ {.eInfty}) = I := by
        rw [insert_sdiff_singleton, insert_eq_of_mem he]
      have hI' : (hatMatroid n).Indep (insert HatEdge.eInfty (I \ {.eInfty})) := by rwa [hins]
      have hcl : HatEdge.eInfty ∈ (hatMatroid n).closure (I \ {.eInfty}) := by
        rw [hatMatroid_mem_closure_eInfty_iff]
        exact Or.inr ⟨i, ⟨ht, by simp⟩, ⟨hb, by simp⟩⟩
      exact ((hsub.insert_indep_iff_of_notMem (by simp)).mp hI').2 hcl
    · have hsub : (hatMatroid n).Indep (I \ {.topEdge j}) := hI.subset sdiff_subset
      have hins : insert (HatEdge.topEdge j) (I \ {.topEdge j}) = I := by
        rw [insert_sdiff_singleton, insert_eq_of_mem htj]
      have hI' : (hatMatroid n).Indep (insert (HatEdge.topEdge j) (I \ {.topEdge j})) := by
        rwa [hins]
      have hcl : HatEdge.topEdge j ∈ (hatMatroid n).closure (I \ {.topEdge j}) := by
        rw [hatMatroid_mem_closure_topEdge_iff]
        refine Or.inr ⟨⟨hbj, by simp⟩, Or.inr ⟨i, hij, ⟨hti, by simp [hij]⟩, ⟨hbi, by simp⟩⟩⟩
      exact ((hsub.insert_indep_iff_of_notMem (by simp)).mp hI').2 hcl
  · classical
    suffices hfin : ∀ F : Finset (HatEdge n),
        (HatEdge.eInfty ∈ (F : Set (HatEdge n)) →
          ∀ i : Fin n, ¬ (HatEdge.topEdge i ∈ (F : Set (HatEdge n)) ∧
            HatEdge.botEdge i ∈ (F : Set (HatEdge n)))) ∧
        (∀ i j : Fin n, i ≠ j →
          HatEdge.topEdge i ∈ (F : Set (HatEdge n)) →
          HatEdge.botEdge i ∈ (F : Set (HatEdge n)) →
          ¬ (HatEdge.topEdge j ∈ (F : Set (HatEdge n)) ∧
            HatEdge.botEdge j ∈ (F : Set (HatEdge n)))) →
        (hatMatroid n).Indep (F : Set (HatEdge n)) by
      intro hcond
      have hF := hfin (Set.toFinite I).toFinset (by simpa using hcond)
      simpa using hF
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert e F heF ih =>
      intro ⟨h1, h2⟩
      rw [Finset.coe_insert] at h1 h2 ⊢
      have hsub_ind : (hatMatroid n).Indep (F : Set (HatEdge n)) := by
        refine ih ⟨fun he i ⟨ht, hb⟩ => h1 (Or.inr he) i ⟨Or.inr ht, Or.inr hb⟩,
          fun i j hij hti hbi ⟨htj, hbj⟩ =>
            h2 i j hij (Or.inr hti) (Or.inr hbi) ⟨Or.inr htj, Or.inr hbj⟩⟩
      refine (hsub_ind.insert_indep_iff_of_notMem (by simpa using heF)).mpr
        ⟨by rw [hatMatroid_ground]; exact mem_univ _, ?_⟩
      cases e with
      | eInfty =>
        rw [hatMatroid_mem_closure_eInfty_iff]
        rintro (he | ⟨i, ht, hb⟩)
        · exact heF (by simpa using he)
        · exact h1 (Or.inl rfl) i ⟨Or.inr ht, Or.inr hb⟩
      | topEdge i =>
        rw [hatMatroid_mem_closure_topEdge_iff]
        rintro (ht | ⟨hb, he | ⟨j, hji, htj, hbj⟩⟩)
        · exact heF (by simpa using ht)
        · exact h1 (Or.inr he) i ⟨Or.inl rfl, Or.inr hb⟩
        · exact h2 j i hji (Or.inr htj) (Or.inr hbj) ⟨Or.inl rfl, Or.inr hb⟩
      | botEdge i =>
        rw [hatMatroid_mem_closure_botEdge_iff]
        rintro (hb | ⟨ht, he | ⟨j, hji, htj, hbj⟩⟩)
        · exact heF (by simpa using hb)
        · exact h1 (Or.inr he) i ⟨Or.inr ht, Or.inl rfl⟩
        · exact h2 j i hji (Or.inr htj) (Or.inr hbj) ⟨Or.inr ht, Or.inl rfl⟩

/-- `e_∞ ∈ MWB(Y)` iff `e_∞ ∈ Y`. -/
theorem mem_mwbOn_hatMatroid_eInfty {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    (Y : Set (HatEdge n)) :
    HatEdge.eInfty ∈ mwbOn (hatMatroid n) v Y ↔ HatEdge.eInfty ∈ Y := by
  rw [hatMatroid, cycleMatroid_mem_mwbOn_iff (hatGraph_edgeSet n) (hatGraph_isLink_eInfty n)]
  have hempty : {f ∈ Y | v .eInfty < v f} = ∅ := by
    ext f
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hlt
    cases f with
    | eInfty => exact lt_irrefl _ hlt
    | topEdge i => linarith [hv.top_lt_eInfty i]
    | botEdge i => linarith [hv.bot_lt_eInfty i]
  rw [hempty, hatGraph_restrict_reachable_top_bot_iff]
  simp

/-- `t_i ∈ MWB(Y)` iff `t_i ∈ Y`. -/
theorem mem_mwbOn_hatMatroid_topEdge {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    (Y : Set (HatEdge n)) (i : Fin n) :
    HatEdge.topEdge i ∈ mwbOn (hatMatroid n) v Y ↔ HatEdge.topEdge i ∈ Y := by
  rw [hatMatroid, cycleMatroid_mem_mwbOn_iff (hatGraph_edgeSet n) (hatGraph_isLink_topEdge i),
    hatGraph_restrict_reachable_top_mid_iff]
  have h1 : HatEdge.topEdge i ∉ {f ∈ Y | v (.topEdge i) < v f} := fun h => lt_irrefl _ h.2
  have h2 : HatEdge.botEdge i ∉ {f ∈ Y | v (.topEdge i) < v f} := fun h =>
    not_lt.mpr (le_of_lt (hv.bot_lt_top i i)) h.2
  simp [h1, h2]

/-- `b_i ∈ MWB(Y)` iff `b_i ∈ Y` and either `t_i ∉ Y`, or (`e_∞ ∉ Y` and no `j < i` has both
`t_j, b_j ∈ Y`). This formalizes equation (L536) of Section 4.3. -/
theorem mem_mwbOn_hatMatroid_botEdge {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    (Y : Set (HatEdge n)) (i : Fin n) :
    HatEdge.botEdge i ∈ mwbOn (hatMatroid n) v Y ↔
      HatEdge.botEdge i ∈ Y ∧
        (HatEdge.topEdge i ∉ Y ∨
          (HatEdge.eInfty ∉ Y ∧
            ∀ j : Fin n, j < i → ¬ (HatEdge.topEdge j ∈ Y ∧ HatEdge.botEdge j ∈ Y))) := by
  rw [hatMatroid, cycleMatroid_mem_mwbOn_iff (hatGraph_edgeSet n) (hatGraph_isLink_botEdge i),
    hatGraph_restrict_reachable_bot_mid_iff]
  have hbi : HatEdge.botEdge i ∉ {f ∈ Y | v (.botEdge i) < v f} := fun h => lt_irrefl _ h.2
  have hti : HatEdge.topEdge i ∈ {f ∈ Y | v (.botEdge i) < v f} ↔ HatEdge.topEdge i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.bot_lt_top i i⟩⟩
  have he : HatEdge.eInfty ∈ {f ∈ Y | v (.botEdge i) < v f} ↔ HatEdge.eInfty ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.bot_lt_eInfty i⟩⟩
  have hclaw : (∃ j : Fin n, j ≠ i ∧
      HatEdge.topEdge j ∈ {f ∈ Y | v (.botEdge i) < v f} ∧
      HatEdge.botEdge j ∈ {f ∈ Y | v (.botEdge i) < v f}) ↔
      ∃ j : Fin n, j < i ∧ HatEdge.topEdge j ∈ Y ∧ HatEdge.botEdge j ∈ Y := by
    constructor
    · rintro ⟨j, hji, ⟨htj, _⟩, ⟨hbj, hlt⟩⟩
      refine ⟨j, ?_, htj, hbj⟩
      rcases lt_trichotomy j i with h | h | h
      · exact h
      · exact absurd h hji
      · exact absurd hlt (not_lt.mpr (le_of_lt (hv.bot_anti i j h)))
    · rintro ⟨j, hji, htj, hbj⟩
      exact ⟨j, ne_of_lt hji, ⟨htj, hv.bot_lt_top i j⟩, ⟨hbj, hv.bot_anti j i hji⟩⟩
  rw [hti, he, hclaw]
  simp only [hbi, false_or, not_and, not_or, not_exists]
  tauto

end HatMatroidAPI

/-! ### Section 4.3.1: Claw Blocker Argument -/

section ClawBlocker

/-- Generalized Claw Blocker Lemma: if claw `k` is fully sampled (`t_k, b_k ∈ S`), then the Virtual
Algorithm never accepts both edges of any claw `i ≥ k`. -/
theorem lemma_virtualHatGraph_clawBlocker_ge {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : HatEdge n → ℝ} (ht : Function.Injective t)
    {k : Fin n} (htk : HatEdge.topEdge k ∈ sampleSet t p)
    (hbk : HatEdge.botEdge k ∈ sampleSet t p) (i : Fin n) (hki : k ≤ i) :
    let alg := virtualAlgo (hatMatroid n) v p hp0 hp1
    ¬ (HatEdge.topEdge i ∈ alg.accepted t ∧ HatEdge.botEdge i ∈ alg.accepted t) := by
  intro alg ⟨hti_acc, hbi_acc⟩
  have hne : k ≠ i := by
    rintro rfl
    exact alg.notMem_accepted_of_lt t (.topEdge k) (by simpa [alg] using mem_sampleSet.mp htk)
      hti_acc
  have hlt : k < i := lt_of_le_of_ne hki hne
  have hti_ge : p ≤ t (.topEdge i) := ((mem_virtualAlgo_iff _ _ p hp0 hp1 t _).mp hti_acc).1
  have hbi_ge : p ≤ t (.botEdge i) := ((mem_virtualAlgo_iff _ _ p hp0 hp1 t _).mp hbi_acc).1
  rcases lt_trichotomy (t (.topEdge i)) (t (.botEdge i)) with htb | heq | hbt
  · -- `t_i` arrived before `b_i`: when `b_i` arrives, `b_i ∉ MWB(V_{t(b_i)} ∪ {b_i})`.
    have hmwb := ((mem_virtualAlgo_iff _ _ p hp0 hp1 t (.botEdge i)).mp hbi_acc).2.2.1
    rw [mem_mwbOn_hatMatroid_botEdge hv] at hmwb
    have hti_in : HatEdge.topEdge i ∈
        insert (HatEdge.botEdge i) (arrivedBefore t (t (.botEdge i))) :=
      Or.inr (mem_arrivedBefore.mpr htb)
    have htk_in : HatEdge.topEdge k ∈
        insert (HatEdge.botEdge i) (arrivedBefore t (t (.botEdge i))) :=
      Or.inr (sampleSet_subset_arrivedBefore hbi_ge htk)
    have hbk_in : HatEdge.botEdge k ∈
        insert (HatEdge.botEdge i) (arrivedBefore t (t (.botEdge i))) :=
      Or.inr (sampleSet_subset_arrivedBefore hbi_ge hbk)
    rcases hmwb.2 with hnt | ⟨_, hno⟩
    · exact hnt hti_in
    · exact hno k hlt ⟨htk_in, hbk_in⟩
  · exact absurd (ht heq) (by simp)
  · -- `b_i` arrived before `t_i`: `b_i ∈ MWB(V) \ MWB(V ∪ {t_i})`, so `b_i ∈ S`.
    have hkick := ((mem_virtualAlgo_iff _ _ p hp0 hp1 t (.topEdge i)).mp hti_acc).2.2.2
    have hbi_V : HatEdge.botEdge i ∈ arrivedBefore t (t (.topEdge i)) :=
      mem_arrivedBefore.mpr hbt
    have hti_notV : HatEdge.topEdge i ∉ arrivedBefore t (t (.topEdge i)) := fun h =>
      lt_irrefl _ (mem_arrivedBefore.mp h)
    have hbi_in_mwbV : HatEdge.botEdge i ∈ mwbOn (hatMatroid n) v
        (arrivedBefore t (t (.topEdge i))) := by
      rw [mem_mwbOn_hatMatroid_botEdge hv]
      exact ⟨hbi_V, Or.inl hti_notV⟩
    have hbi_not_mwbY : HatEdge.botEdge i ∉ mwbOn (hatMatroid n) v
        (insert (.topEdge i) (arrivedBefore t (t (.topEdge i)))) := by
      rw [mem_mwbOn_hatMatroid_botEdge hv]
      rintro ⟨_, hnt | ⟨_, hno⟩⟩
      · exact hnt (mem_insert _ _)
      · exact hno k hlt
          ⟨Or.inr (sampleSet_subset_arrivedBefore hti_ge htk),
           Or.inr (sampleSet_subset_arrivedBefore hti_ge hbk)⟩
    have hbi_S : HatEdge.botEdge i ∈ sampleSet t p := hkick ⟨hbi_in_mwbV, hbi_not_mwbY⟩
    exact not_lt.mpr hbi_ge (mem_sampleSet.mp hbi_S)

/-- `\label{lemma:VirtualHatGraphConstant1}`: if `t_1, b_1 ∈ S` (`t_0, b_0` in 0-based `Fin n`),
then the Virtual Algorithm accepts `e_∞` whenever `t e_∞ ≥ p` and `A_{t(e_∞)} ∪ {e_∞}` is
independent. -/
theorem lemma_virtualHatGraphConstant1 {n : ℕ} (hn : 0 < n) {v : HatEdge n → ℝ}
    (hv : IsHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : HatEdge n → ℝ}
    (hpe : p ≤ t .eInfty)
    (ht0 : HatEdge.topEdge ⟨0, hn⟩ ∈ sampleSet t p)
    (hb0 : HatEdge.botEdge ⟨0, hn⟩ ∈ sampleSet t p)
    (hind : (hatMatroid n).Indep
      (insert HatEdge.eInfty
        (acceptedBefore (virtualAlgo (hatMatroid n) v p hp0 hp1) t (t .eInfty)))) :
    HatEdge.eInfty ∈ (virtualAlgo (hatMatroid n) v p hp0 hp1).accepted t := by
  rw [mem_virtualAlgo_iff]
  refine ⟨hpe, hind, (mem_mwbOn_hatMatroid_eInfty hv _).mpr (mem_insert _ _), ?_⟩
  intro e ⟨heV, henotY⟩
  cases e with
  | eInfty =>
    exact absurd ((mem_mwbOn_hatMatroid_eInfty hv _).mpr (mem_insert _ _)) henotY
  | topEdge i =>
    have htiV := (mem_mwbOn_hatMatroid_topEdge hv _ i).mp heV
    exact absurd ((mem_mwbOn_hatMatroid_topEdge hv _ i).mpr (Or.inr htiV)) henotY
  | botEdge i =>
    rw [mem_mwbOn_hatMatroid_botEdge hv] at heV henotY
    by_cases hi0 : i = ⟨0, hn⟩
    · subst hi0; exact hb0
    · exfalso
      have h0lt : (⟨0, hn⟩ : Fin n) < i :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h))
      rcases heV.2 with hnt | ⟨_, hno⟩
      · exact henotY ⟨Or.inr heV.1, Or.inl (fun h => by
          rcases mem_insert_iff.mp h with h' | h'
          · cases h'
          · exact hnt h')⟩
      · exact hno ⟨0, hn⟩ h0lt
          ⟨sampleSet_subset_arrivedBefore hpe ht0, sampleSet_subset_arrivedBefore hpe hb0⟩

/-- `\label{lemma:VirtualHatGraphConstant2}`: if `t_1, b_1 ∈ S`, it is impossible to have both
`t_i, b_i ∈ A_{t(e_∞)}` for any `i ∈ [n]`. -/
theorem lemma_virtualHatGraphConstant2 {n : ℕ} (hn : 0 < n) {v : HatEdge n → ℝ}
    (hv : IsHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : HatEdge n → ℝ}
    (ht : Function.Injective t)
    (ht0 : HatEdge.topEdge ⟨0, hn⟩ ∈ sampleSet t p)
    (hb0 : HatEdge.botEdge ⟨0, hn⟩ ∈ sampleSet t p) (i : Fin n) :
    let alg := virtualAlgo (hatMatroid n) v p hp0 hp1
    ¬ (HatEdge.topEdge i ∈ acceptedBefore alg t (t .eInfty) ∧
      HatEdge.botEdge i ∈ acceptedBefore alg t (t .eInfty)) := by
  intro alg ⟨hti, hbi⟩
  exact lemma_virtualHatGraph_clawBlocker_ge hv hp0 hp1 ht ht0 hb0 i
    (Fin.le_def.mpr (Nat.zero_le _))
    ⟨(mem_acceptedBefore.mp hti).1, (mem_acceptedBefore.mp hbi).1⟩

/-- `\label{prop:VirtualHatGraphConstant}`: on the Hat Graph `H_n` (`n ≥ 1`), the Virtual
Algorithm with threshold `p ∈ [0, 1]` accepts `e_∞` with probability at least `p^2 (1 - p)`. -/
theorem prop_virtualHatGraphConstant {n : ℕ} (hn : 0 < n) {v : HatEdge n → ℝ}
    (hv : IsHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (1 - p) ≤
      (arrivalMeasure (HatEdge n)
        {t | HatEdge.eInfty ∈ (virtualAlgo (hatMatroid n) v p hp0 hp1).accepted t}).toReal := by
  set alg := virtualAlgo (hatMatroid n) v p hp0 hp1
  let e0t : HatEdge n := .topEdge ⟨0, hn⟩
  let e0b : HatEdge n := .botEdge ⟨0, hn⟩
  let box : Set (HatEdge n → ℝ) :=
    Set.univ.pi fun e : HatEdge n =>
      if e = e0t ∨ e = e0b then Ioo 0 p else if e = .eInfty then Ioo p 1 else Set.univ
  have hbox_meas : arrivalMeasure (HatEdge n) box = ENNReal.ofReal (p ^ 2 * (1 - p)) := by
    rw [arrivalMeasure_eq_pi, Measure.pi_pi]
    let f : HatEdge n → ℝ≥0∞ := fun e =>
      TauCeti.Probability.uniformMeasure 0 1
        (if e = e0t ∨ e = e0b then Ioo 0 p else if e = .eInfty then Ioo p 1 else Set.univ)
    change ∏ e : HatEdge n, f e = ENNReal.ofReal (p ^ 2 * (1 - p))
    have htri : ({.eInfty, e0t, e0b} : Finset (HatEdge n)) ⊆ Finset.univ := Finset.subset_univ _
    have hprod_sub : ∏ e ∈ ({.eInfty, e0t, e0b} : Finset (HatEdge n)), f e =
        ∏ e : HatEdge n, f e := by
      refine Finset.prod_subset htri fun e _ henot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at henot
      simp only [f, henot.2.1, henot.2.2, henot.1, or_self, ↓reduceIte, measure_univ]
    rw [← hprod_sub]
    have hne1 : HatEdge.eInfty ∉ ({e0t, e0b} : Finset (HatEdge n)) := by
      simp [e0t, e0b]
    have hne2 : e0t ≠ e0b := by simp [e0t, e0b]
    rw [Finset.prod_insert hne1, Finset.prod_pair hne2]
    have hf_inf : f .eInfty = ENNReal.ofReal (1 - p) := by
      simp [f, e0t, e0b, uniformMeasure_zero_one_Ioo hp0 le_rfl]
    have hf_t : f e0t = ENNReal.ofReal p := by
      simp [f, uniformMeasure_zero_one_Ioo le_rfl hp1]
    have hf_b : f e0b = ENNReal.ofReal p := by
      simp [f, uniformMeasure_zero_one_Ioo le_rfl hp1]
    rw [hf_inf, hf_t, hf_b, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsub : box ∩ {t : HatEdge n → ℝ | Function.Injective t} ⊆
      {t | HatEdge.eInfty ∈ alg.accepted t} := by
    intro t ⟨hbox, htinj⟩
    have ht0_lt : t e0t < p := by
      have h := hbox e0t (mem_univ _)
      simp only [true_or, ↓reduceIte, mem_Ioo] at h; exact h.2
    have hb0_lt : t e0b < p := by
      have h := hbox e0b (mem_univ _)
      simp only [or_true, ↓reduceIte, mem_Ioo] at h; exact h.2
    have he_gt : p < t .eInfty := by
      have h := hbox .eInfty (mem_univ _)
      simp only [e0t, e0b, reduceCtorEq, or_self, ↓reduceIte, mem_Ioo] at h; exact h.1
    have hind :
        (hatMatroid n).Indep (insert HatEdge.eInfty (acceptedBefore alg t (t .eInfty))) := by
      have hAind := acceptedBefore_indep alg htinj (t .eInfty)
      rw [hatMatroid_indep_iff] at hAind ⊢
      refine ⟨fun _ i ⟨hti, hbi⟩ => ?_, fun i j hij hti hbi ⟨htj, hbj⟩ => ?_⟩
      · rcases mem_insert_iff.mp hti with h' | hti'
        · cases h'
        · rcases mem_insert_iff.mp hbi with h' | hbi'
          · cases h'
          · exact lemma_virtualHatGraphConstant2 hn hv hp0 hp1 htinj
              (mem_sampleSet.mpr ht0_lt) (mem_sampleSet.mpr hb0_lt) i ⟨hti', hbi'⟩
      · rcases mem_insert_iff.mp hti with h' | hti'
        · cases h'
        · rcases mem_insert_iff.mp hbi with h' | hbi'
          · cases h'
          · rcases mem_insert_iff.mp htj with h' | htj'
            · cases h'
            · rcases mem_insert_iff.mp hbj with h' | hbj'
              · cases h'
              · exact hAind.2 i j hij hti' hbi' ⟨htj', hbj'⟩
    exact lemma_virtualHatGraphConstant1 hn hv hp0 hp1 (le_of_lt he_gt)
      (mem_sampleSet.mpr ht0_lt) (mem_sampleSet.mpr hb0_lt) hind
  have hae : box =ᵐ[arrivalMeasure (HatEdge n)]
      (box ∩ {t : HatEdge n → ℝ | Function.Injective t}) := by
    filter_upwards [ae_injective_and_mem_Ioo (α := HatEdge n)] with t ht
    exact ⟨fun h => ⟨h, ht.1⟩, fun h => h.1⟩
  have hle : ENNReal.ofReal (p ^ 2 * (1 - p)) ≤
      arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t} := by
    rw [← hbox_meas, measure_congr hae]
    exact measure_mono hsub
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hle

end ClawBlocker

/-! ### Section 4.3.2: Strong Forbidden Sets of Size 2 and Ratio `1 / 4` -/

section HatForbiddenSets

private noncomputable def minCompleteClawFrom {n : ℕ} (Y : Set (HatEdge n)) (k0 : ℕ) :
    Option (Fin n) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    k0 ≤ k.1 ∧ HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y
  exact if h : S.Nonempty then some (S.min' h) else none

private theorem minCompleteClawFrom_eq_some_iff {n : ℕ} (Y : Set (HatEdge n)) (k0 : ℕ)
    (j : Fin n) :
    minCompleteClawFrom Y k0 = some j ↔
      k0 ≤ j.1 ∧ HatEdge.topEdge j ∈ Y ∧ HatEdge.botEdge j ∈ Y ∧
        ∀ k : Fin n, k0 ≤ k.1 → HatEdge.topEdge k ∈ Y → HatEdge.botEdge k ∈ Y → j ≤ k := by
  classical
  rw [minCompleteClawFrom]
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    k0 ≤ k.1 ∧ HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y
  by_cases hS : S.Nonempty
  · simp only [S, hS, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      refine ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2, fun k hk0 htk hbk => ?_⟩
      exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, htk, hbk⟩)
    · rintro ⟨hj0, htj, hbj, hmin⟩
      have hle1 : S.min' hS ≤ j :=
        Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, htj, hbj⟩)
      have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hle2 : j ≤ S.min' hS := hmin _ hmem.2.1 hmem.2.2.1 hmem.2.2.2
      exact le_antisymm hle1 hle2
  · simp only [S, hS, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
    intro hj0 htj hbj _
    exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, htj, hbj⟩⟩

private theorem minCompleteClawFrom_eq_none_iff {n : ℕ} (Y : Set (HatEdge n)) (k0 : ℕ) :
    minCompleteClawFrom Y k0 = none ↔
      ∀ k : Fin n, k0 ≤ k.1 → ¬ (HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y) := by
  classical
  rw [minCompleteClawFrom]
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    k0 ≤ k.1 ∧ HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y
  by_cases hS : S.Nonempty
  · simp only [S, hS, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨k, hk⟩ := hS
    have hm := (Finset.mem_filter.mp hk).2
    exact ⟨k, hm.1, hm.2.1, hm.2.2⟩
  · simp only [S, hS, ↓reduceDIte, true_iff]
    intro k hk0 ⟨htk, hbk⟩
    exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, htk, hbk⟩⟩

/-- Repaired Strong Forbidden Set function of size `≤ 2` for the Virtual Algorithm on the Hat Graph
(see `README.md ## Formalization Notes` for why both `{t_{j*}, b_{j*}}` and `{t_j, b_j}` are needed
in place of `{t_1, b_1}` and `{b_j}` from the proof of `\label{prop:VirtualAlgoForbiddenSets}`). -/
noncomputable def hatVirtualForbiddenSet {n : ℕ} (Y : Set (HatEdge n)) (u : HatEdge n) :
    Set (HatEdge n) := by
  classical
  exact match u with
  | .eInfty =>
    match minCompleteClawFrom Y 0 with
    | some j => {.topEdge j, .botEdge j}
    | none => ∅
  | .topEdge i =>
    if HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some i then
      match minCompleteClawFrom Y (i.1 + 1) with
      | some j => {.topEdge j, .botEdge j}
      | none => ∅
    else if HatEdge.botEdge i ∈ Y then {.botEdge i} else ∅
  | .botEdge i =>
    if HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some i then
      match minCompleteClawFrom Y (i.1 + 1) with
      | some j => {.topEdge j, .botEdge j}
      | none => ∅
    else ∅

private theorem hatVirtualForbiddenSet_spec {n : ℕ} (Y : Set (HatEdge n)) (u : HatEdge n) :
    hatVirtualForbiddenSet Y u ⊆ Y \ {u} ∧ (hatVirtualForbiddenSet Y u).ncard ≤ 2 := by
  classical
  cases u with
  | eInfty =>
    simp only [hatVirtualForbiddenSet]
    cases hmin : minCompleteClawFrom Y 0 with
    | none => simp
    | some j =>
      have hm := (minCompleteClawFrom_eq_some_iff Y 0 j).mp hmin
      refine ⟨?_, ?_⟩
      · intro e he
        rcases he with rfl | rfl
        · exact ⟨hm.2.1, by simp⟩
        · exact ⟨hm.2.2.1, by simp⟩
      · rw [Set.ncard_pair (by simp)]
  | topEdge i =>
    simp only [hatVirtualForbiddenSet]
    split_ifs with h1 h2
    · cases hmin : minCompleteClawFrom Y (i.1 + 1) with
      | none => simp
      | some j =>
        have hm := (minCompleteClawFrom_eq_some_iff Y (i.1 + 1) j).mp hmin
        have hji : j ≠ i := fun h => by subst h; omega
        refine ⟨?_, ?_⟩
        · intro e he
          rcases he with rfl | rfl
          · exact ⟨hm.2.1, by simp [hji]⟩
          · exact ⟨hm.2.2.1, by simp⟩
        · rw [Set.ncard_pair (by simp)]
    · refine ⟨singleton_subset_iff.mpr ⟨h2, by simp⟩, ?_⟩
      rw [Set.ncard_singleton]; omega
    · simp
  | botEdge i =>
    simp only [hatVirtualForbiddenSet]
    split_ifs with h1
    · cases hmin : minCompleteClawFrom Y (i.1 + 1) with
      | none => simp
      | some j =>
        have hm := (minCompleteClawFrom_eq_some_iff Y (i.1 + 1) j).mp hmin
        have hji : j ≠ i := fun h => by subst h; omega
        refine ⟨?_, ?_⟩
        · intro e he
          rcases he with rfl | rfl
          · exact ⟨hm.2.1, by simp⟩
          · exact ⟨hm.2.2.1, by simp [hji]⟩
        · rw [Set.ncard_pair (by simp)]
    · simp

/-- `\label{prop:VirtualAlgoForbiddenSets}`: the Virtual Algorithm has Strong Forbidden Sets (and
hence Forbidden Sets) of size `2` on the Hat Graph `H_n` for every `p ∈ [0, 1]`. -/
theorem prop_virtualAlgoForbiddenSets {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasStrongForbiddenSets (hatMatroid n) v (virtualAlgo (hatMatroid n) v p hp0 hp1) 2 := by
  classical
  set alg := virtualAlgo (hatMatroid n) v p hp0 hp1
  rw [hasStrongForbiddenSets_iff]
  refine ⟨hatVirtualForbiddenSet, fun Y u _ => hatVirtualForbiddenSet_spec Y u, ?_⟩
  intro t ht_inj _ u hpu hu_mwb havoid
  have hpu' : p ≤ t u := by simpa [alg] using hpu
  set V := arrivedBefore t (t u)
  set Y := insert u V
  set S := sampleSet t p
  set A := acceptedBefore alg t (t u)
  have hAind : (hatMatroid n).Indep A := acceptedBefore_indep alg ht_inj (t u)
  have hA_sub_V : A ⊆ V := acceptedBefore_subset_arrivedBefore alg t (t u)
  have hF_in_S : ∀ x ∈ hatVirtualForbiddenSet Y u, x ∈ S := by
    intro x hx
    have hxY := (hatVirtualForbiddenSet_spec Y u).1 hx
    have hxV : x ∈ V := by
      rcases mem_insert_iff.mp hxY.1 with rfl | hxV
      · exact absurd rfl hxY.2
      · exact hxV
    by_contra hxnotS
    exact havoid x ⟨hxV, by simpa [alg, S] using hxnotS⟩ hx
  -- Helper: if `e_∞ ∉ A` and `A` has no complete claw, then `A ∪ {u}` is independent.
  have hind_of_no_path : HatEdge.eInfty ∉ A →
      (∀ r : Fin n, ¬ (HatEdge.topEdge r ∈ A ∧ HatEdge.botEdge r ∈ A)) →
      (hatMatroid n).Indep (insert u A) := by
    intro heA hno
    rw [hatMatroid_indep_iff]
    refine ⟨fun he i ⟨hti, hbi⟩ => ?_, fun i j hij hti hbi ⟨htj, hbj⟩ => ?_⟩
    · rcases mem_insert_iff.mp he with rfl | he'
      · rcases mem_insert_iff.mp hti with h' | hti'
        · cases h'
        · rcases mem_insert_iff.mp hbi with h' | hbi'
          · cases h'
          · exact hno i ⟨hti', hbi'⟩
      · exact heA he'
    · rcases mem_insert_iff.mp hti with h1 | hti' <;>
        rcases mem_insert_iff.mp hbi with h2 | hbi'
      · cases h1.trans h2.symm
      · rcases mem_insert_iff.mp htj with h3 | htj' <;>
          rcases mem_insert_iff.mp hbj with h4 | hbj'
        · cases h3.trans h4.symm
        · exact hij (HatEdge.topEdge.inj (h1.trans h3.symm))
        · cases h1.trans h4.symm
        · exact hno j ⟨htj', hbj'⟩
      · rcases mem_insert_iff.mp htj with h3 | htj' <;>
          rcases mem_insert_iff.mp hbj with h4 | hbj'
        · cases h3.trans h4.symm
        · cases h2.trans h3.symm
        · exact hij (HatEdge.botEdge.inj (h2.trans h4.symm))
        · exact hno j ⟨htj', hbj'⟩
      · exact hno i ⟨hti', hbi'⟩
  -- Helper: when `u = topEdge i` and `botEdge i ∉ A`, or `u = botEdge i` and `topEdge i ∉ A`,
  -- inserting `u` into `A` creates no complete claw.
  have hind_of_other_missing : ∀ (i : Fin n),
      (u = .topEdge i ∧ HatEdge.botEdge i ∉ A) ∨ (u = .botEdge i ∧ HatEdge.topEdge i ∉ A) →
      (hatMatroid n).Indep (insert u A) := by
    intro i hcase
    rw [hatMatroid_indep_iff] at hAind ⊢
    rcases hcase with ⟨rfl, hbiA⟩ | ⟨rfl, htiA⟩
    · refine ⟨fun he k ⟨htk, hbk⟩ => ?_, fun k r hkr htk hbk ⟨htr, hbr⟩ => ?_⟩
      · rcases mem_insert_iff.mp he with h' | he'
        · cases h'
        · rcases mem_insert_iff.mp hbk with h' | hbk'
          · cases h'
          · rcases mem_insert_iff.mp htk with h' | htk'
            · cases h'; exact hbiA hbk'
            · exact hAind.1 he' k ⟨htk', hbk'⟩
      · rcases mem_insert_iff.mp hbk with h' | hbk'
        · cases h'
        · rcases mem_insert_iff.mp hbr with h' | hbr'
          · cases h'
          · rcases mem_insert_iff.mp htk with h' | htk'
            · cases h'; exact hbiA hbk'
            · rcases mem_insert_iff.mp htr with h' | htr'
              · cases h'; exact hbiA hbr'
              · exact hAind.2 k r hkr htk' hbk' ⟨htr', hbr'⟩
    · refine ⟨fun he k ⟨htk, hbk⟩ => ?_, fun k r hkr htk hbk ⟨htr, hbr⟩ => ?_⟩
      · rcases mem_insert_iff.mp he with h' | he'
        · cases h'
        · rcases mem_insert_iff.mp htk with h' | htk'
          · cases h'
          · rcases mem_insert_iff.mp hbk with h' | hbk'
            · cases h'; exact htiA htk'
            · exact hAind.1 he' k ⟨htk', hbk'⟩
      · rcases mem_insert_iff.mp htk with h' | htk'
        · cases h'
        · rcases mem_insert_iff.mp htr with h' | htr'
          · cases h'
          · rcases mem_insert_iff.mp hbk with h' | hbk'
            · cases h'; exact htiA htk'
            · rcases mem_insert_iff.mp hbr with h' | hbr'
              · cases h'; exact htiA htr'
              · exact hAind.2 k r hkr htk' hbk' ⟨htr', hbr'⟩
  rw [mem_virtualAlgo_iff]
  refine ⟨hpu', ?_, hu_mwb, ?_⟩
  · -- Independence: `A ∪ {u} ∈ I`.
    cases u with
    | eInfty =>
      have heA : HatEdge.eInfty ∉ A := fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
      refine hind_of_no_path heA fun r ⟨htr, hbr⟩ => ?_
      cases hmin : minCompleteClawFrom Y 0 with
      | none =>
        exact (minCompleteClawFrom_eq_none_iff Y 0).mp hmin r (Nat.zero_le _)
          ⟨Or.inr (hA_sub_V htr), Or.inr (hA_sub_V hbr)⟩
      | some j =>
        have hm := (minCompleteClawFrom_eq_some_iff Y 0 j).mp hmin
        have hjr : j ≤ r := hm.2.2.2 r (Nat.zero_le _)
          (Or.inr (hA_sub_V htr)) (Or.inr (hA_sub_V hbr))
        have htj_S : HatEdge.topEdge j ∈ S := hF_in_S _ (by simp [hatVirtualForbiddenSet, hmin])
        have hbj_S : HatEdge.botEdge j ∈ S := hF_in_S _ (by simp [hatVirtualForbiddenSet, hmin])
        exact lemma_virtualHatGraph_clawBlocker_ge hv hp0 hp1 ht_inj htj_S hbj_S r hjr
          ⟨(mem_acceptedBefore.mp htr).1, (mem_acceptedBefore.mp hbr).1⟩
    | topEdge i =>
      by_cases hlead : HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some i
      · have heA : HatEdge.eInfty ∉ A := fun h => hlead.1 (Or.inr (hA_sub_V h))
        refine hind_of_no_path heA fun r ⟨htr, hbr⟩ => ?_
        have hri : r ≠ i := fun h => by
          subst h; exact lt_irrefl _ (mem_acceptedBefore.mp htr).2
        have hmin0 := (minCompleteClawFrom_eq_some_iff Y 0 i).mp hlead.2
        have hir : i ≤ r := hmin0.2.2.2 r (Nat.zero_le _)
          (Or.inr (hA_sub_V htr)) (Or.inr (hA_sub_V hbr))
        have hir_lt : i.1 + 1 ≤ r.1 :=
          Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne hir hri.symm))
        cases hmin1 : minCompleteClawFrom Y (i.1 + 1) with
        | none =>
          exact (minCompleteClawFrom_eq_none_iff Y (i.1 + 1)).mp hmin1 r hir_lt
            ⟨Or.inr (hA_sub_V htr), Or.inr (hA_sub_V hbr)⟩
        | some j =>
          have hm1 := (minCompleteClawFrom_eq_some_iff Y (i.1 + 1) j).mp hmin1
          have hjr : j ≤ r := hm1.2.2.2 r hir_lt
            (Or.inr (hA_sub_V htr)) (Or.inr (hA_sub_V hbr))
          have htj_S : HatEdge.topEdge j ∈ S :=
            hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])
          have hbj_S : HatEdge.botEdge j ∈ S :=
            hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])
          exact lemma_virtualHatGraph_clawBlocker_ge hv hp0 hp1 ht_inj htj_S hbj_S r hjr
            ⟨(mem_acceptedBefore.mp htr).1, (mem_acceptedBefore.mp hbr).1⟩
      · refine hind_of_other_missing i (Or.inl ⟨rfl, ?_⟩)
        intro hbiA
        have hbiY : HatEdge.botEdge i ∈ Y := Or.inr (hA_sub_V hbiA)
        have hbiS : HatEdge.botEdge i ∈ S :=
          hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hbiY])
        exact (disjoint_acceptedBefore_sampleSet alg t (t (.topEdge i))).le_bot
          ⟨hbiA, by simpa [alg, S] using hbiS⟩
    | botEdge i =>
      by_cases hlead : HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some i
      · have heA : HatEdge.eInfty ∉ A := fun h => hlead.1 (Or.inr (hA_sub_V h))
        refine hind_of_no_path heA fun r ⟨htr, hbr⟩ => ?_
        have hri : r ≠ i := fun h => by
          subst h; exact lt_irrefl _ (mem_acceptedBefore.mp hbr).2
        have hmin0 := (minCompleteClawFrom_eq_some_iff Y 0 i).mp hlead.2
        have hir : i ≤ r := hmin0.2.2.2 r (Nat.zero_le _)
          (Or.inr (hA_sub_V htr)) (Or.inr (hA_sub_V hbr))
        have hir_lt : i.1 + 1 ≤ r.1 :=
          Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne hir hri.symm))
        cases hmin1 : minCompleteClawFrom Y (i.1 + 1) with
        | none =>
          exact (minCompleteClawFrom_eq_none_iff Y (i.1 + 1)).mp hmin1 r hir_lt
            ⟨Or.inr (hA_sub_V htr), Or.inr (hA_sub_V hbr)⟩
        | some j =>
          have hm1 := (minCompleteClawFrom_eq_some_iff Y (i.1 + 1) j).mp hmin1
          have hjr : j ≤ r := hm1.2.2.2 r hir_lt
            (Or.inr (hA_sub_V htr)) (Or.inr (hA_sub_V hbr))
          have htj_S : HatEdge.topEdge j ∈ S :=
            hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])
          have hbj_S : HatEdge.botEdge j ∈ S :=
            hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])
          exact lemma_virtualHatGraph_clawBlocker_ge hv hp0 hp1 ht_inj htj_S hbj_S r hjr
            ⟨(mem_acceptedBefore.mp htr).1, (mem_acceptedBefore.mp hbr).1⟩
      · refine hind_of_other_missing i (Or.inr ⟨rfl, ?_⟩)
        intro htiA
        have htiY : HatEdge.topEdge i ∈ Y := Or.inr (hA_sub_V htiA)
        rw [mem_mwbOn_hatMatroid_botEdge hv] at hu_mwb
        rcases hu_mwb.2 with hnt | ⟨hneY, hno⟩
        · exact hnt htiY
        · apply hlead
          refine ⟨hneY, (minCompleteClawFrom_eq_some_iff Y 0 i).mpr ⟨Nat.zero_le _, htiY,
            mem_insert _ _, fun k _ htk hbk => ?_⟩⟩
          by_contra hlt
          exact hno k (not_le.mp hlt) ⟨htk, hbk⟩
  · -- Kicked-out element lies in `S`: `MWB(V) \ MWB(Y) ⊆ S`.
    intro x ⟨hxV, hxnotY⟩
    cases x with
    | eInfty =>
      have h := (mem_mwbOn_hatMatroid_eInfty hv V).mp hxV
      exact absurd ((mem_mwbOn_hatMatroid_eInfty hv Y).mpr (Or.inr h)) hxnotY
    | topEdge r =>
      have h := (mem_mwbOn_hatMatroid_topEdge hv V r).mp hxV
      exact absurd ((mem_mwbOn_hatMatroid_topEdge hv Y r).mpr (Or.inr h)) hxnotY
    | botEdge r =>
      rw [mem_mwbOn_hatMatroid_botEdge hv] at hxV hxnotY
      have hbrV : HatEdge.botEdge r ∈ V := hxV.1
      cases u with
      | eInfty =>
        cases hmin : minCompleteClawFrom Y 0 with
        | none =>
          exfalso
          have hno := (minCompleteClawFrom_eq_none_iff Y 0).mp hmin r (Nat.zero_le _)
          exact hxnotY ⟨Or.inr hbrV, Or.inl fun htrY => hno ⟨htrY, Or.inr hbrV⟩⟩
        | some j =>
          have hm := (minCompleteClawFrom_eq_some_iff Y 0 j).mp hmin
          have htrY : HatEdge.topEdge r ∈ Y := by
            by_contra hnt; exact hxnotY ⟨Or.inr hbrV, Or.inl hnt⟩
          have htrV : HatEdge.topEdge r ∈ V := by
            rcases mem_insert_iff.mp htrY with h' | h'
            · cases h'
            · exact h'
          have hjr : j ≤ r := hm.2.2.2 r (Nat.zero_le _) htrY (Or.inr hbrV)
          rcases eq_or_lt_of_le hjr with rfl | hlt
          · exact hF_in_S _ (by simp [hatVirtualForbiddenSet, hmin])
          · exfalso
            rcases hxV.2 with hnt | ⟨_, hno⟩
            · exact hnt htrV
            · have htjV : HatEdge.topEdge j ∈ V := by
                rcases mem_insert_iff.mp hm.2.1 with h' | h'
                · cases h'
                · exact h'
              have hbjV : HatEdge.botEdge j ∈ V := by
                rcases mem_insert_iff.mp hm.2.2.1 with h' | h'
                · cases h'
                · exact h'
              exact hno j hlt ⟨htjV, hbjV⟩
      | topEdge i =>
        by_cases hri : r = i
        · subst hri
          have hbiY : HatEdge.botEdge r ∈ Y := Or.inr hbrV
          by_cases hlead : HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some r
          · exfalso
            have hm := (minCompleteClawFrom_eq_some_iff Y 0 r).mp hlead.2
            exact hxnotY ⟨hbiY, Or.inr ⟨hlead.1, fun k hkr ⟨htk, hbk⟩ =>
              not_le.mpr hkr (hm.2.2.2 k (Nat.zero_le _) htk hbk)⟩⟩
          · exact hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hbiY])
        · -- `r ≠ i`: `topEdge r ∈ V` (otherwise `botEdge r ∈ MWB(Y)`), so `botEdge r` can only be
          -- kicked out if `i < r` becomes the new minimum complete claw!
          have htrY : HatEdge.topEdge r ∈ Y := by
            by_contra hnt; exact hxnotY ⟨Or.inr hbrV, Or.inl hnt⟩
          have htrV : HatEdge.topEdge r ∈ V := by
            rcases mem_insert_iff.mp htrY with h' | h'
            · exact absurd (HatEdge.topEdge.inj h') hri
            · exact h'
          rcases hxV.2 with hnt | ⟨hneV, hnoV⟩
          · exact absurd htrV hnt
          · have hneY : HatEdge.eInfty ∉ Y := by
              rintro (h' | h')
              · cases h'
              · exact hneV h'
            have hex : ∃ k : Fin n, k < r ∧ HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y := by
              by_contra hnoY
              push Not at hnoY
              exact hxnotY ⟨Or.inr hbrV, Or.inr ⟨hneY, fun k hkr ⟨htk, hbk⟩ => hnoY k hkr htk hbk⟩⟩
            obtain ⟨k, hkr, htkY, hbkY⟩ := hex
            have hki : k = i := by
              by_contra hne
              have htkV : HatEdge.topEdge k ∈ V := by
                rcases mem_insert_iff.mp htkY with h' | h'
                · exact absurd (HatEdge.topEdge.inj h') hne
                · exact h'
              have hbkV : HatEdge.botEdge k ∈ V := by
                rcases mem_insert_iff.mp hbkY with h' | h'
                · cases h'
                · exact h'
              exact hnoV k hkr ⟨htkV, hbkV⟩
            subst hki
            have hbiV : HatEdge.botEdge k ∈ V := by
              rcases mem_insert_iff.mp hbkY with h' | h'
              · cases h'
              · exact h'
            -- `k` is the minimum complete claw in `Y`, and `r` is the minimum complete claw `> k`!
            have hlead : HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some k := by
              refine ⟨hneY, (minCompleteClawFrom_eq_some_iff Y 0 k).mpr
                ⟨Nat.zero_le _, mem_insert _ _, hbkY, fun m _ htm hbm => ?_⟩⟩
              by_contra hmk
              have hmk' : m < k := not_le.mp hmk
              have htmV : HatEdge.topEdge m ∈ V := by
                rcases mem_insert_iff.mp htm with h' | h'
                · exact absurd (HatEdge.topEdge.inj h') (ne_of_lt hmk')
                · exact h'
              have hbmV : HatEdge.botEdge m ∈ V := by
                rcases mem_insert_iff.mp hbm with h' | h'
                · cases h'
                · exact h'
              exact hnoV m (lt_trans hmk' hkr) ⟨htmV, hbmV⟩
            have hmin1 : minCompleteClawFrom Y (k.1 + 1) = some r := by
              refine (minCompleteClawFrom_eq_some_iff Y (k.1 + 1) r).mpr
                ⟨Nat.succ_le_of_lt hkr, htrY, Or.inr hbrV, fun m hm htm hbm => ?_⟩
              by_contra hmr
              have hmr' : m < r := not_le.mp hmr
              have htmV : HatEdge.topEdge m ∈ V := by
                rcases mem_insert_iff.mp htm with h' | h'
                · have := HatEdge.topEdge.inj h'; omega
                · exact h'
              have hbmV : HatEdge.botEdge m ∈ V := by
                rcases mem_insert_iff.mp hbm with h' | h'
                · cases h'
                · exact h'
              exact hnoV m hmr' ⟨htmV, hbmV⟩
            exact hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])
      | botEdge i =>
        have hri : r ≠ i := fun h => by
          subst h; exact lt_irrefl _ (mem_arrivedBefore.mp hbrV)
        have htrY : HatEdge.topEdge r ∈ Y := by
          by_contra hnt; exact hxnotY ⟨Or.inr hbrV, Or.inl hnt⟩
        have htrV : HatEdge.topEdge r ∈ V := by
          rcases mem_insert_iff.mp htrY with h' | h'
          · cases h'
          · exact h'
        rcases hxV.2 with hnt | ⟨hneV, hnoV⟩
        · exact absurd htrV hnt
        · have hneY : HatEdge.eInfty ∉ Y := by
            rintro (h' | h')
            · cases h'
            · exact hneV h'
          have hex : ∃ k : Fin n, k < r ∧ HatEdge.topEdge k ∈ Y ∧ HatEdge.botEdge k ∈ Y := by
            by_contra hnoY
            push Not at hnoY
            exact hxnotY ⟨Or.inr hbrV, Or.inr ⟨hneY, fun k hkr ⟨htk, hbk⟩ => hnoY k hkr htk hbk⟩⟩
          obtain ⟨k, hkr, htkY, hbkY⟩ := hex
          have hki : k = i := by
            by_contra hne
            have htkV : HatEdge.topEdge k ∈ V := by
              rcases mem_insert_iff.mp htkY with h' | h'
              · cases h'
              · exact h'
            have hbkV : HatEdge.botEdge k ∈ V := by
              rcases mem_insert_iff.mp hbkY with h' | h'
              · exact absurd (HatEdge.botEdge.inj h') hne
              · exact h'
            exact hnoV k hkr ⟨htkV, hbkV⟩
          subst hki
          have hlead : HatEdge.eInfty ∉ Y ∧ minCompleteClawFrom Y 0 = some k := by
            refine ⟨hneY, (minCompleteClawFrom_eq_some_iff Y 0 k).mpr
              ⟨Nat.zero_le _, htkY, mem_insert _ _, fun m _ htm hbm => ?_⟩⟩
            by_contra hmk
            have hmk' : m < k := not_le.mp hmk
            have htmV : HatEdge.topEdge m ∈ V := by
              rcases mem_insert_iff.mp htm with h' | h'
              · cases h'
              · exact h'
            have hbmV : HatEdge.botEdge m ∈ V := by
              rcases mem_insert_iff.mp hbm with h' | h'
              · exact absurd (HatEdge.botEdge.inj h') (ne_of_lt hmk')
              · exact h'
            exact hnoV m (lt_trans hmk' hkr) ⟨htmV, hbmV⟩
          have hmin1 : minCompleteClawFrom Y (k.1 + 1) = some r := by
            refine (minCompleteClawFrom_eq_some_iff Y (k.1 + 1) r).mpr
              ⟨Nat.succ_le_of_lt hkr, htrY, Or.inr hbrV, fun m hm htm hbm => ?_⟩
            by_contra hmr
            have hmr' : m < r := not_le.mp hmr
            have htmV : HatEdge.topEdge m ∈ V := by
              rcases mem_insert_iff.mp htm with h' | h'
              · cases h'
              · exact h'
            have hbmV : HatEdge.botEdge m ∈ V := by
              rcases mem_insert_iff.mp hbm with h' | h'
              · have := HatEdge.botEdge.inj h'; omega
              · exact h'
            exact hnoV m hmr' ⟨htmV, hbmV⟩
          exact hF_in_S _ (by simp [hatVirtualForbiddenSet, hlead, hmin1])

/-- `\label{thm:VirtualHatGraphConstant}`: on any Hat Graph `H_n`, the Virtual Algorithm with
sampling threshold `p = 1 / 2` achieves probability competitive ratio `1 / 4`. -/
theorem thm_virtualHatGraphConstant {n : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v) :
    HasProbCompRatio (hatMatroid n) v
      (virtualAlgo (hatMatroid n) v (1 / 2) (by norm_num) (by norm_num)) (1 / 4) := by
  have hFS := (prop_virtualAlgoForbiddenSets hv (p := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).hasForbiddenSets
  have hp : (virtualAlgo (hatMatroid n) v (1 / 2) (by norm_num) (by norm_num)).p =
      ((2 : ℕ) : ℝ) ^ (-(1 : ℝ) / (((2 : ℕ) : ℝ) - 1)) := by
    rw [virtualAlgo_p]
    have hexp : -(1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]; norm_num
  have hr : (((2 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1))) = (1 / 4 : ℝ) := by
    have hexp : -((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = (-2 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast]; norm_num
  rw [← hr]
  exact thm_forbiddenSetsConstant_ge_two (k := 2) le_rfl (hatMatroid_ground n) hFS hp

end HatForbiddenSets

end Papers.arxiv_2211_02755
