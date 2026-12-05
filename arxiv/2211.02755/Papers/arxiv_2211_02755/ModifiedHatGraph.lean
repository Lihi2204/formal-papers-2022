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

/-!
# Modified Hat Graph and Deterministic Rejection Lemma (Section 4.4)

This module formalizes the Modified Hat Graph, its reachability,
closure, and `MWB` characterizations, and the Case-1 repair + counterexample for
`\label{lemma:VirtualModifiedHatGraphNotConstant1}` from Section 4.4 of Simon Park, *Extension of
Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`).

The probabilistic analysis (Lemmas 2–4 and the main impossibility theorem) lives in
`Papers.arxiv_2211_02755.ModifiedHatGraphProb`.

## Main definitions

* `Papers.arxiv_2211_02755.ModHatVertex`, `Papers.arxiv_2211_02755.ModHatEdge`,
  `Papers.arxiv_2211_02755.modHatGraph`, `Papers.arxiv_2211_02755.modHatMatroid`,
  `Papers.arxiv_2211_02755.IsModHatWeight`, `Papers.arxiv_2211_02755.modHatWeight`:
  the Modified Hat Graph.

## Main results

* `Papers.arxiv_2211_02755.mem_mwbOn_modHatMatroid_eInfty`,
  `Papers.arxiv_2211_02755.mem_mwbOn_modHatMatroid_e4`,
  `Papers.arxiv_2211_02755.mem_mwbOn_modHatMatroid_e3`,
  `Papers.arxiv_2211_02755.mem_mwbOn_modHatMatroid_e2`,
  `Papers.arxiv_2211_02755.mem_mwbOn_modHatMatroid_e1`:
  exact `MWB` membership characterizations on `modHatMatroid n`.
* `Papers.arxiv_2211_02755.counterexample_virtualModifiedHatGraphNotConstant1_unrepaired`,
  `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraphNotConstant1`:
  `n = 3` counterexample to the literal unrepaired statement of
  `\label{lemma:VirtualModifiedHatGraphNotConstant1}` and its sharp Case-1 repair.
-/

public section

open Set Matroid Graph
open scoped Graph

namespace Papers.arxiv_2211_02755

/-! ### Definition `\label{def:ModifiedHatGraph}` -/

section ModHatDef

/-- Vertices of the Modified Hat Graph `G_n`:
`v_t`, `v_b`, and `v_{i, 1}, v_{i, 2}` (`i : Fin n`). -/
inductive ModHatVertex (n : ℕ) where
  | top
  | bot
  | v1 (i : Fin n)
  | v2 (i : Fin n)
  deriving DecidableEq

/-- Edges of the Modified Hat Graph `G_n`: `e_∞` and `1_i, 2_i, 3_i, 4_i` (`i : Fin n`). -/
inductive ModHatEdge (n : ℕ) where
  | eInfty
  | e1 (i : Fin n)
  | e2 (i : Fin n)
  | e3 (i : Fin n)
  | e4 (i : Fin n)
  deriving DecidableEq

/-- Equivalence `ModHatVertex n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n`. -/
def modHatVertexEquiv (n : ℕ) : ModHatVertex n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .top => Sum.inl ()
    | .bot => Sum.inr (Sum.inl ())
    | .v1 i => Sum.inr (Sum.inr (Sum.inl i))
    | .v2 i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl () => .top
    | Sum.inr (Sum.inl ()) => .bot
    | Sum.inr (Sum.inr (Sum.inl i)) => .v1 i
    | Sum.inr (Sum.inr (Sum.inr i)) => .v2 i
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (⟨⟩ | (i | i)) <;> rfl

/-- Equivalence `ModHatEdge n ≃ Unit ⊕ (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)`. -/
def modHatEdgeEquiv (n : ℕ) :
    ModHatEdge n ≃ Unit ⊕ (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) where
  toFun
    | .eInfty => Sum.inl ()
    | .e1 i => Sum.inr (Sum.inl (Sum.inl i))
    | .e2 i => Sum.inr (Sum.inl (Sum.inr i))
    | .e3 i => Sum.inr (Sum.inr (Sum.inl i))
    | .e4 i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl () => .eInfty
    | Sum.inr (Sum.inl (Sum.inl i)) => .e1 i
    | Sum.inr (Sum.inl (Sum.inr i)) => .e2 i
    | Sum.inr (Sum.inr (Sum.inl i)) => .e3 i
    | Sum.inr (Sum.inr (Sum.inr i)) => .e4 i
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ((i | i) | (i | i)) <;> rfl

instance instFintypeModHatVertex (n : ℕ) : Fintype (ModHatVertex n) :=
  Fintype.ofEquiv _ (modHatVertexEquiv n).symm

instance instFintypeModHatEdge (n : ℕ) : Fintype (ModHatEdge n) :=
  Fintype.ofEquiv _ (modHatEdgeEquiv n).symm

/-- Number of vertices of the Modified Hat Graph `G_n` is `2n + 2`. -/
theorem card_modHatVertex (n : ℕ) : Fintype.card (ModHatVertex n) = 2 * n + 2 := by
  rw [Fintype.card_congr (modHatVertexEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Number of edges of the Modified Hat Graph `G_n` is `4n + 1`. -/
theorem card_modHatEdge (n : ℕ) : Fintype.card (ModHatEdge n) = 4 * n + 1 := by
  rw [Fintype.card_congr (modHatEdgeEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Endpoint assignment for the Modified Hat Graph `G_n`. -/
def modHatEnds (n : ℕ) : ModHatEdge n → ModHatVertex n × ModHatVertex n
  | .eInfty => (.top, .bot)
  | .e1 i => (.top, .v2 i)
  | .e2 i => (.top, .v1 i)
  | .e3 i => (.v1 i, .v2 i)
  | .e4 i => (.bot, .v2 i)

/-- The Modified Hat Graph `G_n`. -/
def modHatGraph (n : ℕ) : Graph (ModHatVertex n) (ModHatEdge n) :=
  graphOfEnds (modHatEnds n)

/-- The graphic matroid of the Modified Hat Graph `G_n`. -/
noncomputable def modHatMatroid (n : ℕ) : Matroid (ModHatEdge n) :=
  (modHatGraph n).cycleMatroid

/-- The edge set of `modHatGraph n` is `Set.univ`. -/
theorem modHatGraph_edgeSet (n : ℕ) : E(modHatGraph n) = Set.univ :=
  graphOfEnds_edgeSet (modHatEnds n)

/-- The ground set of `modHatMatroid n` is `Set.univ`. -/
theorem modHatMatroid_ground (n : ℕ) : (modHatMatroid n).E = Set.univ :=
  graphOfEnds_cycleMatroid_ground (modHatEnds n)

theorem modHatGraph_isLink_eInfty (n : ℕ) : (modHatGraph n).IsLink .eInfty .top .bot := by
  rw [modHatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

theorem modHatGraph_isLink_e1 {n : ℕ} (i : Fin n) :
    (modHatGraph n).IsLink (.e1 i) .top (.v2 i) := by
  rw [modHatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

theorem modHatGraph_isLink_e2 {n : ℕ} (i : Fin n) :
    (modHatGraph n).IsLink (.e2 i) .top (.v1 i) := by
  rw [modHatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

theorem modHatGraph_isLink_e3 {n : ℕ} (i : Fin n) :
    (modHatGraph n).IsLink (.e3 i) (.v1 i) (.v2 i) := by
  rw [modHatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

theorem modHatGraph_isLink_e4 {n : ℕ} (i : Fin n) :
    (modHatGraph n).IsLink (.e4 i) .bot (.v2 i) := by
  rw [modHatGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

/-- Weight ordering predicate on the Modified Hat Graph:
`v(e_∞) > v(4_1) > … > v(4_n) > v(3_1) > … > v(3_n) > v(2_1) > … > v(2_n) > v(1_1) > … > v(1_n)`
with all weights nonnegative. -/
structure IsModHatWeight (n : ℕ) (v : ModHatEdge n → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ v e
  e4_lt_eInfty : ∀ i, v (.e4 i) < v .eInfty
  e3_lt_eInfty : ∀ i, v (.e3 i) < v .eInfty
  e2_lt_eInfty : ∀ i, v (.e2 i) < v .eInfty
  e1_lt_eInfty : ∀ i, v (.e1 i) < v .eInfty
  e4_anti : ∀ i j : Fin n, i < j → v (.e4 j) < v (.e4 i)
  e3_lt_e4 : ∀ i j : Fin n, v (.e3 i) < v (.e4 j)
  e3_anti : ∀ i j : Fin n, i < j → v (.e3 j) < v (.e3 i)
  e2_lt_e3 : ∀ i j : Fin n, v (.e2 i) < v (.e3 j)
  e2_anti : ∀ i j : Fin n, i < j → v (.e2 j) < v (.e2 i)
  e1_lt_e2 : ∀ i j : Fin n, v (.e1 i) < v (.e2 j)
  e1_anti : ∀ i j : Fin n, i < j → v (.e1 j) < v (.e1 i)

theorem IsModHatWeight.e2_lt_e4 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (i j : Fin n) : v (.e2 i) < v (.e4 j) :=
  lt_trans (hv.e2_lt_e3 i i) (hv.e3_lt_e4 i j)

theorem IsModHatWeight.e1_lt_e3 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (i j : Fin n) : v (.e1 i) < v (.e3 j) :=
  lt_trans (hv.e1_lt_e2 i i) (hv.e2_lt_e3 i j)

theorem IsModHatWeight.e1_lt_e4 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (i j : Fin n) : v (.e1 i) < v (.e4 j) :=
  lt_trans (hv.e1_lt_e3 i i) (hv.e3_lt_e4 i j)

/-- Canonical concrete Modified Hat Graph weight function with `v(e_∞) = M`, `v(4_i) = 4n - i`,
`v(3_i) = 3n - i`, `v(2_i) = 2n - i`, `v(1_i) = n - i`. -/
def modHatWeight (n : ℕ) (M : ℝ) : ModHatEdge n → ℝ
  | .eInfty => M
  | .e4 i => (4 * n : ℝ) - (i.1 : ℝ)
  | .e3 i => (3 * n : ℝ) - (i.1 : ℝ)
  | .e2 i => (2 * n : ℝ) - (i.1 : ℝ)
  | .e1 i => (n : ℝ) - (i.1 : ℝ)

/-- The canonical weight of `e_∞` is `M`. -/
@[simp]
theorem modHatWeight_eInfty (n : ℕ) (M : ℝ) : modHatWeight n M .eInfty = M := by
  rw [modHatWeight]

/-- Every non-`e_∞` edge has canonical weight at most `4n`. -/
theorem modHatWeight_le_four_mul_of_ne_eInfty {n : ℕ} (M : ℝ) {e : ModHatEdge n}
    (hne : e ≠ .eInfty) : modHatWeight n M e ≤ (4 * n : ℝ) := by
  cases e with
  | eInfty => exact absurd rfl hne
  | e4 i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  | e3 i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  | e2 i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  | e1 i =>
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith

/-- `modHatWeight n M` satisfies `IsModHatWeight n` whenever `4n < M`. -/
theorem isModHatWeight_modHatWeight {n : ℕ} {M : ℝ} (hM : (4 * n : ℝ) < M) :
    IsModHatWeight n (modHatWeight n M) where
  nonneg e := by
    cases e with
    | eInfty =>
      have : (0 : ℝ) ≤ (4 * n : ℝ) := by positivity
      simp only [modHatWeight]; linarith
    | e4 i =>
      have : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [modHatWeight]; linarith
    | e3 i =>
      have : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [modHatWeight]; linarith
    | e2 i =>
      have : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [modHatWeight]; linarith
    | e1 i =>
      have : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      simp only [modHatWeight]; linarith
  e4_lt_eInfty i := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  e3_lt_eInfty i := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  e2_lt_eInfty i := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  e1_lt_eInfty i := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [modHatWeight]; linarith
  e4_anti i j hij := by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [modHatWeight]; linarith
  e3_lt_e4 i j := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    simp only [modHatWeight]; linarith
  e3_anti i j hij := by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [modHatWeight]; linarith
  e2_lt_e3 i j := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    simp only [modHatWeight]; linarith
  e2_anti i j hij := by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [modHatWeight]; linarith
  e1_lt_e2 i j := by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    simp only [modHatWeight]; linarith
  e1_anti i j hij := by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    simp only [modHatWeight]; linarith

end ModHatDef

/-! ### Reachability, Closure, and `MWB` on the Modified Hat Graph -/

section ModHatAPI

/-- Claw `i` connects `v_t` to `v_{i, 2}` inside `S` iff `1_i ∈ S` or `{2_i, 3_i} ⊆ S`. -/
def clawTopToV2 {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) : Prop :=
  ModHatEdge.e1 i ∈ S ∨ (ModHatEdge.e2 i ∈ S ∧ ModHatEdge.e3 i ∈ S)

/-- Claw `i` forms a `v_t`–`v_b` path inside `S` iff `4_i ∈ S` and `clawTopToV2 S i`. -/
def clawTopToBot {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) : Prop :=
  ModHatEdge.e4 i ∈ S ∧ clawTopToV2 S i

private theorem modHatGraph_invariant {n : ℕ} {S : Set (ModHatEdge n)}
    (P : ModHatVertex n → Prop)
    (hstep : ∀ f ∈ S, P (modHatEnds n f).1 ↔ P (modHatEnds n f).2)
    {x y : ModHatVertex n} (hreach : ((modHatGraph n).restrict S).Reachable x y) :
    P x ↔ P y := by
  obtain ⟨hxV, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach hxV
  induction p with
  | nil => exact Iff.rfl
  | cons f hf _ ih =>
    rcases hf with ⟨hfS, hfl⟩
    rw [modHatGraph, graphOfEnds_isLink] at hfl
    rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hstep f hfS).trans ih
    · exact (hstep f hfS).symm.trans ih

private theorem modHatGraph_side_invariant {n : ℕ} {S : Set (ModHatEdge n)}
    (he : ModHatEdge.eInfty ∉ S) (hclaw : ∀ k : Fin n, ¬ clawTopToBot S k)
    {x y : ModHatVertex n} (hreach : ((modHatGraph n).restrict S).Reachable x y) :
    let side : ModHatVertex n → Prop := fun v => match v with
      | .top => True
      | .bot => False
      | .v2 k => clawTopToV2 S k
      | .v1 k => ModHatEdge.e2 k ∈ S ∨ (ModHatEdge.e3 k ∈ S ∧ ModHatEdge.e1 k ∈ S)
    side x ↔ side y := by
  intro side
  refine modHatGraph_invariant side (fun f hfS => ?_) hreach
  cases f with
  | eInfty => exact absurd hfS he
  | e1 k => exact (iff_true_intro (Or.inl hfS)).symm
  | e2 k => exact (iff_true_intro (Or.inl hfS)).symm
  | e3 k =>
    simp only [side, modHatEnds, clawTopToV2, hfS, true_and, and_true]
    tauto
  | e4 k => exact (iff_false_intro fun h => hclaw k ⟨hfS, h⟩).symm

private theorem modHatGraph_inV2_invariant {n : ℕ} {S : Set (ModHatEdge n)} {i : Fin n}
    (hnoTop : ¬ clawTopToV2 S i) (hno4 : ModHatEdge.e4 i ∉ S)
    {x y : ModHatVertex n} (hreach : ((modHatGraph n).restrict S).Reachable x y) :
    let inV2 : ModHatVertex n → Prop := fun v =>
      v = .v2 i ∨ (v = .v1 i ∧ ModHatEdge.e3 i ∈ S)
    inV2 x ↔ inV2 y := by
  intro inV2
  have hno1 : ModHatEdge.e1 i ∉ S := fun h => hnoTop (Or.inl h)
  refine modHatGraph_invariant inV2 (fun f hfS => ?_) hreach
  cases f with
  | eInfty => simp [inV2, modHatEnds]
  | e1 k =>
    have hki : k ≠ i := fun h => hno1 (h ▸ hfS)
    simp [inV2, modHatEnds, hki]
  | e2 k =>
    by_cases hki : k = i
    · subst hki
      have hno3 : ModHatEdge.e3 k ∉ S := fun h3 => hnoTop (Or.inr ⟨hfS, h3⟩)
      simp [inV2, modHatEnds, hno3]
    · simp [inV2, modHatEnds, hki]
  | e3 k =>
    by_cases hki : k = i
    · subst hki; simp [inV2, modHatEnds, hfS]
    · simp [inV2, modHatEnds, hki]
  | e4 k =>
    have hki : k ≠ i := fun h => hno4 (h ▸ hfS)
    simp [inV2, modHatEnds, hki]

private theorem modHatGraph_v1_isolated {n : ℕ} {S : Set (ModHatEdge n)} {i : Fin n}
    (hno2 : ModHatEdge.e2 i ∉ S) (hno3 : ModHatEdge.e3 i ∉ S)
    {x y : ModHatVertex n} (hreach : ((modHatGraph n).restrict S).Reachable x y) :
    x = .v1 i ↔ y = .v1 i := by
  refine modHatGraph_invariant (fun v => v = .v1 i) (fun f hfS => ?_) hreach
  cases f with
  | eInfty => simp [modHatEnds]
  | e1 k => simp [modHatEnds]
  | e2 k =>
    have hki : k ≠ i := fun h => hno2 (h ▸ hfS)
    simp [modHatEnds, hki]
  | e3 k =>
    have hki : k ≠ i := fun h => hno3 (h ▸ hfS)
    simp [modHatEnds, hki]
  | e4 k => simp [modHatEnds]

private theorem modHatGraph_reachable_top_v2_of_clawTopToV2 {n : ℕ} {S : Set (ModHatEdge n)}
    {i : Fin n} (h : clawTopToV2 S i) :
    ((modHatGraph n).restrict S).Reachable .top (.v2 i) := by
  rcases h with h1 | ⟨h2, h3⟩
  · exact (show ((modHatGraph n).restrict S).IsLink (.e1 i) .top (.v2 i) from
      ⟨h1, modHatGraph_isLink_e1 i⟩).reachable
  · have l2 : ((modHatGraph n).restrict S).IsLink (.e2 i) .top (.v1 i) :=
      ⟨h2, modHatGraph_isLink_e2 i⟩
    have l3 : ((modHatGraph n).restrict S).IsLink (.e3 i) (.v1 i) (.v2 i) :=
      ⟨h3, modHatGraph_isLink_e3 i⟩
    exact l2.reachable.trans l3.reachable

private theorem modHatGraph_reachable_top_bot_of_clawTopToBot {n : ℕ} {S : Set (ModHatEdge n)}
    {i : Fin n} (h : clawTopToBot S i) :
    ((modHatGraph n).restrict S).Reachable .top .bot := by
  have h1 := modHatGraph_reachable_top_v2_of_clawTopToV2 h.2
  have l4 : ((modHatGraph n).restrict S).IsLink (.e4 i) (.v2 i) .bot :=
    ⟨h.1, (modHatGraph_isLink_e4 i).symm⟩
  exact h1.trans l4.reachable

/-- Reachability between `v_t` and `v_b` in `(modHatGraph n).restrict S`. -/
theorem modHatGraph_restrict_reachable_top_bot_iff {n : ℕ} (S : Set (ModHatEdge n)) :
    ((modHatGraph n).restrict S).Reachable .top .bot ↔
      ModHatEdge.eInfty ∈ S ∨ ∃ i : Fin n, clawTopToBot S i := by
  constructor
  · intro hr
    by_contra hnot
    push Not at hnot
    exact (modHatGraph_side_invariant hnot.1 hnot.2 hr).mp trivial
  · rintro (he | ⟨i, hci⟩)
    · exact (show ((modHatGraph n).restrict S).IsLink .eInfty .top .bot from
        ⟨he, modHatGraph_isLink_eInfty n⟩).reachable
    · exact modHatGraph_reachable_top_bot_of_clawTopToBot hci

/-- Reachability between `v_t` and `v_{i, 2}` in `(modHatGraph n).restrict S`. -/
theorem modHatGraph_restrict_reachable_top_v2_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ((modHatGraph n).restrict S).Reachable .top (.v2 i) ↔
      clawTopToV2 S i ∨
        (ModHatEdge.e4 i ∈ S ∧
          (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)) := by
  constructor
  · intro hr
    by_cases htop : clawTopToV2 S i
    · exact Or.inl htop
    · right
      have h4 : ModHatEdge.e4 i ∈ S := by
        by_contra hno4
        have h := (modHatGraph_inV2_invariant htop hno4 hr).mpr (Or.inl rfl)
        simp at h
      refine ⟨h4, ?_⟩
      by_contra hnot
      push Not at hnot
      have hclaw : ∀ k : Fin n, ¬ clawTopToBot S k := by
        intro k hk
        by_cases hki : k = i
        · exact htop (hki ▸ hk.2)
        · exact hnot.2 k hki hk
      exact htop ((modHatGraph_side_invariant hnot.1 hclaw hr).mp trivial)
  · rintro (htop | ⟨h4, he | ⟨j, _, hcj⟩⟩)
    · exact modHatGraph_reachable_top_v2_of_clawTopToV2 htop
    · have l1 : ((modHatGraph n).restrict S).IsLink .eInfty .top .bot :=
        ⟨he, modHatGraph_isLink_eInfty n⟩
      have l4 : ((modHatGraph n).restrict S).IsLink (.e4 i) .bot (.v2 i) :=
        ⟨h4, modHatGraph_isLink_e4 i⟩
      exact l1.reachable.trans l4.reachable
    · have l4 : ((modHatGraph n).restrict S).IsLink (.e4 i) .bot (.v2 i) :=
        ⟨h4, modHatGraph_isLink_e4 i⟩
      exact (modHatGraph_reachable_top_bot_of_clawTopToBot hcj).trans l4.reachable

/-- Reachability between `v_b` and `v_{i, 2}` in `(modHatGraph n).restrict S`. -/
theorem modHatGraph_restrict_reachable_bot_v2_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ((modHatGraph n).restrict S).Reachable .bot (.v2 i) ↔
      ModHatEdge.e4 i ∈ S ∨
        (clawTopToV2 S i ∧
          (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)) := by
  constructor
  · intro hr
    by_cases h4 : ModHatEdge.e4 i ∈ S
    · exact Or.inl h4
    · right
      have htop : clawTopToV2 S i := by
        by_contra hnotop
        have h := (modHatGraph_inV2_invariant hnotop h4 hr).mpr (Or.inl rfl)
        simp at h
      refine ⟨htop, ?_⟩
      by_contra hnot
      push Not at hnot
      have hclaw : ∀ k : Fin n, ¬ clawTopToBot S k := by
        intro k hk
        by_cases hki : k = i
        · exact h4 (hki ▸ hk.1)
        · exact hnot.2 k hki hk
      exact (modHatGraph_side_invariant hnot.1 hclaw hr).mpr htop
  · rintro (h4 | ⟨htop, he | ⟨j, _, hcj⟩⟩)
    · exact (show ((modHatGraph n).restrict S).IsLink (.e4 i) .bot (.v2 i) from
        ⟨h4, modHatGraph_isLink_e4 i⟩).reachable
    · have l1 : ((modHatGraph n).restrict S).IsLink .eInfty .bot .top :=
        ⟨he, (modHatGraph_isLink_eInfty n).symm⟩
      exact l1.reachable.trans (modHatGraph_reachable_top_v2_of_clawTopToV2 htop)
    · exact (modHatGraph_reachable_top_bot_of_clawTopToBot hcj).symm.trans
        (modHatGraph_reachable_top_v2_of_clawTopToV2 htop)

/-- Reachability between `v_t` and `v_{i, 1}` in `(modHatGraph n).restrict S`. -/
theorem modHatGraph_restrict_reachable_top_v1_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ((modHatGraph n).restrict S).Reachable .top (.v1 i) ↔
      ModHatEdge.e2 i ∈ S ∨
        (ModHatEdge.e3 i ∈ S ∧
          (ModHatEdge.e1 i ∈ S ∨
            (ModHatEdge.e4 i ∈ S ∧
              (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)))) := by
  constructor
  · intro hr
    by_cases h2 : ModHatEdge.e2 i ∈ S
    · exact Or.inl h2
    · right
      have h3 : ModHatEdge.e3 i ∈ S := by
        by_contra hno3
        have h := (modHatGraph_v1_isolated h2 hno3 hr).mpr rfl
        cases h
      refine ⟨h3, ?_⟩
      have l3 : ((modHatGraph n).restrict S).IsLink (.e3 i) (.v1 i) (.v2 i) :=
        ⟨h3, modHatGraph_isLink_e3 i⟩
      have hr2 := (modHatGraph_restrict_reachable_top_v2_iff S i).mp (hr.trans l3.reachable)
      rcases hr2 with (h1 | ⟨h2', _⟩) | h4case
      · exact Or.inl h1
      · exact absurd h2' h2
      · exact Or.inr h4case
  · rintro (h2 | ⟨h3, hcase⟩)
    · exact (show ((modHatGraph n).restrict S).IsLink (.e2 i) .top (.v1 i) from
        ⟨h2, modHatGraph_isLink_e2 i⟩).reachable
    · have l3 : ((modHatGraph n).restrict S).IsLink (.e3 i) (.v2 i) (.v1 i) :=
        ⟨h3, (modHatGraph_isLink_e3 i).symm⟩
      have hr2 : ((modHatGraph n).restrict S).Reachable .top (.v2 i) := by
        rw [modHatGraph_restrict_reachable_top_v2_iff]
        rcases hcase with h1 | h4case
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h4case
      exact hr2.trans l3.reachable

/-- Reachability between `v_{i, 1}` and `v_{i, 2}` in `(modHatGraph n).restrict S`. -/
theorem modHatGraph_restrict_reachable_v1_v2_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ((modHatGraph n).restrict S).Reachable (.v1 i) (.v2 i) ↔
      ModHatEdge.e3 i ∈ S ∨
        (ModHatEdge.e2 i ∈ S ∧
          (ModHatEdge.e1 i ∈ S ∨
            (ModHatEdge.e4 i ∈ S ∧
              (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)))) := by
  constructor
  · intro hr
    by_cases h3 : ModHatEdge.e3 i ∈ S
    · exact Or.inl h3
    · right
      have h2 : ModHatEdge.e2 i ∈ S := by
        by_contra hno2
        have h := (modHatGraph_v1_isolated hno2 h3 hr).mp rfl
        cases h
      refine ⟨h2, ?_⟩
      have l2 : ((modHatGraph n).restrict S).IsLink (.e2 i) .top (.v1 i) :=
        ⟨h2, modHatGraph_isLink_e2 i⟩
      have hr2 := (modHatGraph_restrict_reachable_top_v2_iff S i).mp (l2.reachable.trans hr)
      rcases hr2 with (h1 | ⟨_, h3'⟩) | h4case
      · exact Or.inl h1
      · exact absurd h3' h3
      · exact Or.inr h4case
  · rintro (h3 | ⟨h2, hcase⟩)
    · exact (show ((modHatGraph n).restrict S).IsLink (.e3 i) (.v1 i) (.v2 i) from
        ⟨h3, modHatGraph_isLink_e3 i⟩).reachable
    · have l2 : ((modHatGraph n).restrict S).IsLink (.e2 i) (.v1 i) .top :=
        ⟨h2, (modHatGraph_isLink_e2 i).symm⟩
      have hr2 : ((modHatGraph n).restrict S).Reachable .top (.v2 i) := by
        rw [modHatGraph_restrict_reachable_top_v2_iff]
        rcases hcase with h1 | h4case
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h4case
      exact l2.reachable.trans hr2

/-- Closure characterization for `e_∞` in `modHatMatroid n`. -/
theorem modHatMatroid_closure_eInfty_iff {n : ℕ} (S : Set (ModHatEdge n)) :
    ModHatEdge.eInfty ∈ (modHatMatroid n).closure S ↔
      ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, clawTopToBot S j := by
  rw [modHatMatroid, cycleMatroid_mem_closure_iff_reachable (modHatGraph_edgeSet n)
    (modHatGraph_isLink_eInfty n), modHatGraph_restrict_reachable_top_bot_iff]

/-- Closure characterization for `1_i` in `modHatMatroid n`. -/
theorem modHatMatroid_closure_e1_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e1 i ∈ (modHatMatroid n).closure S ↔
      clawTopToV2 S i ∨
        (ModHatEdge.e4 i ∈ S ∧
          (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)) := by
  rw [modHatMatroid, cycleMatroid_mem_closure_iff_reachable (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e1 i), modHatGraph_restrict_reachable_top_v2_iff]

/-- Closure characterization for `4_i` in `modHatMatroid n`. -/
theorem modHatMatroid_closure_e4_iff {n : ℕ} (S : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e4 i ∈ (modHatMatroid n).closure S ↔
      ModHatEdge.e4 i ∈ S ∨
        (clawTopToV2 S i ∧
          (ModHatEdge.eInfty ∈ S ∨ ∃ j : Fin n, j ≠ i ∧ clawTopToBot S j)) := by
  rw [modHatMatroid, cycleMatroid_mem_closure_iff_reachable (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e4 i), modHatGraph_restrict_reachable_bot_v2_iff]

/-- `e_∞ ∈ MWB(Y)` iff `e_∞ ∈ Y`. -/
theorem mem_mwbOn_modHatMatroid_eInfty {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (Y : Set (ModHatEdge n)) :
    ModHatEdge.eInfty ∈ mwbOn (modHatMatroid n) v Y ↔ ModHatEdge.eInfty ∈ Y := by
  rw [modHatMatroid, cycleMatroid_mem_mwbOn_iff (modHatGraph_edgeSet n)
    (modHatGraph_isLink_eInfty n)]
  have hempty : {f ∈ Y | v .eInfty < v f} = ∅ := by
    ext f; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro _ hlt
    cases f with
    | eInfty => exact lt_irrefl _ hlt
    | e1 i => linarith [hv.e1_lt_eInfty i]
    | e2 i => linarith [hv.e2_lt_eInfty i]
    | e3 i => linarith [hv.e3_lt_eInfty i]
    | e4 i => linarith [hv.e4_lt_eInfty i]
  rw [hempty, modHatGraph_restrict_reachable_top_bot_iff]
  simp [clawTopToBot, clawTopToV2]

/-- `4_i ∈ MWB(Y)` iff `4_i ∈ Y`. -/
theorem mem_mwbOn_modHatMatroid_e4 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (Y : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e4 i ∈ mwbOn (modHatMatroid n) v Y ↔ ModHatEdge.e4 i ∈ Y := by
  rw [modHatMatroid, cycleMatroid_mem_mwbOn_iff (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e4 i), modHatGraph_restrict_reachable_bot_v2_iff]
  have h4 : ModHatEdge.e4 i ∉ {f ∈ Y | v (.e4 i) < v f} := fun h => lt_irrefl _ h.2
  have h1 : ModHatEdge.e1 i ∉ {f ∈ Y | v (.e4 i) < v f} := fun h =>
    not_lt.mpr (le_of_lt (hv.e1_lt_e4 i i)) h.2
  have h2 : ModHatEdge.e2 i ∉ {f ∈ Y | v (.e4 i) < v f} := fun h =>
    not_lt.mpr (le_of_lt (hv.e2_lt_e4 i i)) h.2
  simp [clawTopToV2, h4, h1, h2]

/-- `3_i ∈ MWB(Y)` iff `3_i ∈ Y`. -/
theorem mem_mwbOn_modHatMatroid_e3 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (Y : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e3 i ∈ mwbOn (modHatMatroid n) v Y ↔ ModHatEdge.e3 i ∈ Y := by
  rw [modHatMatroid, cycleMatroid_mem_mwbOn_iff (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e3 i), modHatGraph_restrict_reachable_v1_v2_iff]
  have h3 : ModHatEdge.e3 i ∉ {f ∈ Y | v (.e3 i) < v f} := fun h => lt_irrefl _ h.2
  have h2 : ModHatEdge.e2 i ∉ {f ∈ Y | v (.e3 i) < v f} := fun h =>
    not_lt.mpr (le_of_lt (hv.e2_lt_e3 i i)) h.2
  simp [h3, h2]

/-- `2_i ∈ MWB(Y)` iff `2_i ∈ Y` and
`3_i ∉ Y ∨ 4_i ∉ Y ∨ (e_∞ ∉ Y ∧ ∀ j < i, ¬(2_j, 3_j, 4_j ∈ Y))`. -/
theorem mem_mwbOn_modHatMatroid_e2 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (Y : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e2 i ∈ mwbOn (modHatMatroid n) v Y ↔
      ModHatEdge.e2 i ∈ Y ∧
        (ModHatEdge.e3 i ∉ Y ∨ ModHatEdge.e4 i ∉ Y ∨
          (ModHatEdge.eInfty ∉ Y ∧
            ∀ j : Fin n, j < i →
              ¬ (ModHatEdge.e2 j ∈ Y ∧ ModHatEdge.e3 j ∈ Y ∧ ModHatEdge.e4 j ∈ Y))) := by
  rw [modHatMatroid, cycleMatroid_mem_mwbOn_iff (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e2 i), modHatGraph_restrict_reachable_top_v1_iff]
  set H := {f ∈ Y | v (.e2 i) < v f}
  have h2 : ModHatEdge.e2 i ∉ H := fun h => lt_irrefl _ h.2
  have h1 : ∀ k : Fin n, ModHatEdge.e1 k ∉ H := fun k h =>
    not_lt.mpr (le_of_lt (hv.e1_lt_e2 k i)) h.2
  have h3 : ModHatEdge.e3 i ∈ H ↔ ModHatEdge.e3 i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e2_lt_e3 i i⟩⟩
  have h4 : ModHatEdge.e4 i ∈ H ↔ ModHatEdge.e4 i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e2_lt_e4 i i⟩⟩
  have he : ModHatEdge.eInfty ∈ H ↔ ModHatEdge.eInfty ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e2_lt_eInfty i⟩⟩
  have hclaw : (∃ j : Fin n, j ≠ i ∧ clawTopToBot H j) ↔
      ∃ j : Fin n, j < i ∧ ModHatEdge.e2 j ∈ Y ∧ ModHatEdge.e3 j ∈ Y ∧ ModHatEdge.e4 j ∈ Y := by
    constructor
    · rintro ⟨j, hji, h4j, h1j | ⟨h2j, h3j⟩⟩
      · exact absurd h1j (h1 j)
      · refine ⟨j, ?_, h2j.1, h3j.1, h4j.1⟩
        rcases lt_trichotomy j i with h | h | h
        · exact h
        · exact absurd h hji
        · exact absurd h2j.2 (not_lt.mpr (le_of_lt (hv.e2_anti i j h)))
    · rintro ⟨j, hji, h2j, h3j, h4j⟩
      exact ⟨j, ne_of_lt hji, ⟨h4j, hv.e2_lt_e4 i j⟩,
        Or.inr ⟨⟨h2j, hv.e2_anti j i hji⟩, ⟨h3j, hv.e2_lt_e3 i j⟩⟩⟩
  rw [h3, h4, he, hclaw]
  simp only [h2, h1 i, false_or, not_and, not_or, not_exists]
  tauto

/-- `1_i ∈ MWB(Y)` iff `1_i ∈ Y`, `¬(2_i ∈ Y ∧ 3_i ∈ Y)`, and either `4_i ∉ Y` or
(`e_∞ ∉ Y` and no `j ≠ i` completes a strictly heavier `v_t`–`v_b` path). -/
theorem mem_mwbOn_modHatMatroid_e1 {n : ℕ} {v : ModHatEdge n → ℝ} (hv : IsModHatWeight n v)
    (Y : Set (ModHatEdge n)) (i : Fin n) :
    ModHatEdge.e1 i ∈ mwbOn (modHatMatroid n) v Y ↔
      ModHatEdge.e1 i ∈ Y ∧
        ¬ (ModHatEdge.e2 i ∈ Y ∧ ModHatEdge.e3 i ∈ Y) ∧
        (ModHatEdge.e4 i ∉ Y ∨
          (ModHatEdge.eInfty ∉ Y ∧
            ∀ j : Fin n, j ≠ i →
              ¬ (ModHatEdge.e4 j ∈ Y ∧
                ((j < i ∧ ModHatEdge.e1 j ∈ Y) ∨
                  (ModHatEdge.e2 j ∈ Y ∧ ModHatEdge.e3 j ∈ Y))))) := by
  rw [modHatMatroid, cycleMatroid_mem_mwbOn_iff (modHatGraph_edgeSet n)
    (modHatGraph_isLink_e1 i), modHatGraph_restrict_reachable_top_v2_iff]
  set H := {f ∈ Y | v (.e1 i) < v f}
  have h1i : ModHatEdge.e1 i ∉ H := fun h => lt_irrefl _ h.2
  have h2i : ModHatEdge.e2 i ∈ H ↔ ModHatEdge.e2 i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e2 i i⟩⟩
  have h3i : ModHatEdge.e3 i ∈ H ↔ ModHatEdge.e3 i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e3 i i⟩⟩
  have h4i : ModHatEdge.e4 i ∈ H ↔ ModHatEdge.e4 i ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e4 i i⟩⟩
  have he : ModHatEdge.eInfty ∈ H ↔ ModHatEdge.eInfty ∈ Y :=
    ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_eInfty i⟩⟩
  have hclaw_i : clawTopToV2 H i ↔ ModHatEdge.e2 i ∈ Y ∧ ModHatEdge.e3 i ∈ Y := by
    simp only [clawTopToV2, h1i, false_or, h2i, h3i]
  have hclaw_j : ∀ j : Fin n, j ≠ i → (clawTopToBot H j ↔
      ModHatEdge.e4 j ∈ Y ∧
        ((j < i ∧ ModHatEdge.e1 j ∈ Y) ∨ (ModHatEdge.e2 j ∈ Y ∧ ModHatEdge.e3 j ∈ Y))) := by
    intro j hji
    simp only [clawTopToBot, clawTopToV2]
    have h4j : ModHatEdge.e4 j ∈ H ↔ ModHatEdge.e4 j ∈ Y :=
      ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e4 i j⟩⟩
    have h2j : ModHatEdge.e2 j ∈ H ↔ ModHatEdge.e2 j ∈ Y :=
      ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e2 i j⟩⟩
    have h3j : ModHatEdge.e3 j ∈ H ↔ ModHatEdge.e3 j ∈ Y :=
      ⟨fun h => h.1, fun h => ⟨h, hv.e1_lt_e3 i j⟩⟩
    have h1j : ModHatEdge.e1 j ∈ H ↔ j < i ∧ ModHatEdge.e1 j ∈ Y := by
      constructor
      · intro h
        refine ⟨?_, h.1⟩
        rcases lt_trichotomy j i with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hji
        · exact absurd h.2 (not_lt.mpr (le_of_lt (hv.e1_anti i j hgt)))
      · rintro ⟨hlt, hjY⟩
        exact ⟨hjY, hv.e1_anti j i hlt⟩
    rw [h4j, h1j, h2j, h3j]
  have hex : (∃ j : Fin n, j ≠ i ∧ clawTopToBot H j) ↔
      ∃ j : Fin n, j ≠ i ∧ ModHatEdge.e4 j ∈ Y ∧
        ((j < i ∧ ModHatEdge.e1 j ∈ Y) ∨ (ModHatEdge.e2 j ∈ Y ∧ ModHatEdge.e3 j ∈ Y)) := by
    constructor
    · rintro ⟨j, hji, h⟩; exact ⟨j, hji, (hclaw_j j hji).mp h⟩
    · rintro ⟨j, hji, h⟩; exact ⟨j, hji, (hclaw_j j hji).mpr h⟩
  rw [hclaw_i, h4i, he, hex]
  constructor
  · rintro ⟨h1Y, hnot⟩
    refine ⟨h1Y, fun h23 => hnot (Or.inl h23), ?_⟩
    by_cases h4Y : ModHatEdge.e4 i ∈ Y
    · right
      refine ⟨fun heY => hnot (Or.inr ⟨h4Y, Or.inl heY⟩),
        fun j hji hj => hnot (Or.inr ⟨h4Y, Or.inr ⟨j, hji, hj⟩⟩)⟩
    · exact Or.inl h4Y
  · rintro ⟨h1Y, hnot23, h4case⟩
    refine ⟨h1Y, ?_⟩
    rintro (h23 | ⟨h4Y, heY | ⟨j, hji, hj⟩⟩)
    · exact hnot23 h23
    · rcases h4case with hno4 | ⟨hnoe, _⟩
      · exact hno4 h4Y
      · exact hnoe heY
    · rcases h4case with hno4 | ⟨_, hnoj⟩
      · exact hno4 h4Y
      · exact hnoj j hji hj

end ModHatAPI

/-! ### Section 4.4 Lemma 1 (Case-1 Repair & Counterexample) -/

section ModHatLemma1

/-- Sharp repaired `\label{lemma:VirtualModifiedHatGraphNotConstant1}`:
if (1) `2_i ∈ S` and `p ≤ t(1_i) < t(3_i) < t(4_i) < t(e_∞)`, and
(2) there exists `j < i` with `2_j, 3_j, 4_j ∈ S`, then the Virtual Algorithm:
- always accepts `1_i`,
- accepts `4_i` if and only if `A_{t(4_i)} ∪ {4_i}` is independent in `modHatMatroid n`, and
- always rejects `e_∞`. -/
theorem lemma_virtualModifiedHatGraphNotConstant1 {n : ℕ} {v : ModHatEdge n → ℝ}
    (hv : IsModHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ModHatEdge n → ℝ} (ht_inj : Function.Injective t)
    {i j : Fin n} (hji : j < i)
    (h2iS : ModHatEdge.e2 i ∈ sampleSet t p)
    (hp1i : p ≤ t (.e1 i)) (h13 : t (.e1 i) < t (.e3 i))
    (h34 : t (.e3 i) < t (.e4 i)) (h4e : t (.e4 i) < t .eInfty)
    (h2jS : ModHatEdge.e2 j ∈ sampleSet t p)
    (h3jS : ModHatEdge.e3 j ∈ sampleSet t p)
    (h4jS : ModHatEdge.e4 j ∈ sampleSet t p) :
    let alg := virtualAlgo (modHatMatroid n) v p hp0 hp1
    ModHatEdge.e1 i ∈ alg.accepted t ∧
      (ModHatEdge.e4 i ∈ alg.accepted t ↔
        (modHatMatroid n).Indep (insert (.e4 i) (acceptedBefore alg t (t (.e4 i))))) ∧
      ModHatEdge.eInfty ∉ alg.accepted t := by
  set alg := virtualAlgo (modHatMatroid n) v p hp0 hp1
  have hp4i : p ≤ t (.e4 i) := le_of_lt (lt_trans (lt_of_le_of_lt hp1i h13) h34)
  -- Part 1: Virtual Algorithm accepts `1_i`.
  have h1_acc : ModHatEdge.e1 i ∈ alg.accepted t := by
    rw [mem_virtualAlgo_iff]
    set V1 := arrivedBefore t (t (.e1 i))
    set A1 := acceptedBefore alg t (t (.e1 i))
    have h3notV1 : ModHatEdge.e3 i ∉ V1 := fun h =>
      not_lt.mpr (le_of_lt h13) (mem_arrivedBefore.mp h)
    have h4notV1 : ModHatEdge.e4 i ∉ V1 := fun h =>
      not_lt.mpr (le_of_lt (lt_trans h13 h34)) (mem_arrivedBefore.mp h)
    have h1notA1 : ModHatEdge.e1 i ∉ A1 := fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
    have h3notA1 : ModHatEdge.e3 i ∉ A1 := fun h =>
      h3notV1 (acceptedBefore_subset_arrivedBefore _ _ _ h)
    have h4notA1 : ModHatEdge.e4 i ∉ A1 := fun h =>
      h4notV1 (acceptedBefore_subset_arrivedBefore _ _ _ h)
    refine ⟨hp1i, ?_, ?_, ?_⟩
    · have hA1_ind := acceptedBefore_indep alg ht_inj (t (.e1 i))
      refine (hA1_ind.insert_indep_iff_of_notMem h1notA1).mpr
        ⟨by rw [modHatMatroid_ground]; exact mem_univ _, ?_⟩
      change ModHatEdge.e1 i ∉ (modHatMatroid n).closure A1
      rw [modHatMatroid_closure_e1_iff]
      simp [clawTopToV2, h1notA1, h3notA1, h4notA1]
    · rw [mem_mwbOn_modHatMatroid_e1 hv]
      refine ⟨mem_insert _ _, fun h => h3notV1 (h.2.resolve_left (by simp)),
        Or.inl fun h => h4notV1 (h.resolve_left (by simp))⟩
    · intro x ⟨hxV1, hxnotY1⟩
      exfalso
      cases x with
      | eInfty =>
        exact hxnotY1 ((mem_mwbOn_modHatMatroid_eInfty hv _).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_eInfty hv _).mp hxV1)))
      | e4 k =>
        exact hxnotY1 ((mem_mwbOn_modHatMatroid_e4 hv _ k).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_e4 hv _ k).mp hxV1)))
      | e3 k =>
        exact hxnotY1 ((mem_mwbOn_modHatMatroid_e3 hv _ k).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_e3 hv _ k).mp hxV1)))
      | e2 k =>
        rw [mem_mwbOn_modHatMatroid_e2 hv] at hxV1 hxnotY1
        apply hxnotY1
        refine ⟨Or.inr hxV1.1, ?_⟩
        rcases hxV1.2 with h3 | h4 | ⟨he, hno⟩
        · exact Or.inl fun h => h3 (h.resolve_left (by simp))
        · exact Or.inr (Or.inl fun h => h4 (h.resolve_left (by simp)))
        · refine Or.inr (Or.inr ⟨fun h => he (h.resolve_left (by simp)),
            fun r hr ⟨h2r, h3r, h4r⟩ => ?_⟩)
          exact hno r hr ⟨h2r.resolve_left (by simp), h3r.resolve_left (by simp),
            h4r.resolve_left (by simp)⟩
      | e1 k =>
        rw [mem_mwbOn_modHatMatroid_e1 hv] at hxV1 hxnotY1
        apply hxnotY1
        refine ⟨Or.inr hxV1.1, fun ⟨h2k, h3k⟩ => hxV1.2.1
          ⟨h2k.resolve_left (by simp), h3k.resolve_left (by simp)⟩, ?_⟩
        rcases hxV1.2.2 with h4k | ⟨he, hno⟩
        · exact Or.inl fun h => h4k (h.resolve_left (by simp))
        · refine Or.inr ⟨fun h => he (h.resolve_left (by simp)),
            fun r hr ⟨h4r, hcase⟩ => ?_⟩
          have h4rV1 : ModHatEdge.e4 r ∈ V1 := h4r.resolve_left (by simp)
          rcases hcase with ⟨hrk, h1r⟩ | ⟨h2r, h3r⟩
          · rcases h1r with h' | h1rV1
            · exact h4notV1 (ModHatEdge.e1.inj h' ▸ h4rV1)
            · exact hno r hr ⟨h4rV1, Or.inl ⟨hrk, h1rV1⟩⟩
          · exact hno r hr ⟨h4rV1, Or.inr
              ⟨h2r.resolve_left (by simp), h3r.resolve_left (by simp)⟩⟩
  -- Part 2: `4_i` is accepted iff `A_{t(4_i)} ∪ {4_i}` is independent.
  have h4_iff : ModHatEdge.e4 i ∈ alg.accepted t ↔
      (modHatMatroid n).Indep (insert (.e4 i) (acceptedBefore alg t (t (.e4 i)))) := by
    rw [mem_virtualAlgo_iff]
    constructor
    · exact fun h => h.2.1
    · intro hind
      refine ⟨hp4i, hind, (mem_mwbOn_modHatMatroid_e4 hv _ i).mpr (mem_insert _ _), ?_⟩
      set V4 := arrivedBefore t (t (.e4 i))
      have h2jV4 : ModHatEdge.e2 j ∈ V4 := sampleSet_subset_arrivedBefore hp4i h2jS
      have h3jV4 : ModHatEdge.e3 j ∈ V4 := sampleSet_subset_arrivedBefore hp4i h3jS
      have h4jV4 : ModHatEdge.e4 j ∈ V4 := sampleSet_subset_arrivedBefore hp4i h4jS
      have h2iV4 : ModHatEdge.e2 i ∈ V4 := sampleSet_subset_arrivedBefore hp4i h2iS
      have h3iV4 : ModHatEdge.e3 i ∈ V4 := mem_arrivedBefore.mpr h34
      intro x ⟨hxV4, hxnotY4⟩
      cases x with
      | eInfty =>
        exact absurd ((mem_mwbOn_modHatMatroid_eInfty hv _).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_eInfty hv _).mp hxV4))) hxnotY4
      | e4 k =>
        exact absurd ((mem_mwbOn_modHatMatroid_e4 hv _ k).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_e4 hv _ k).mp hxV4))) hxnotY4
      | e3 k =>
        exact absurd ((mem_mwbOn_modHatMatroid_e3 hv _ k).mpr
          (Or.inr ((mem_mwbOn_modHatMatroid_e3 hv _ k).mp hxV4))) hxnotY4
      | e2 k =>
        by_cases hki : k = i
        · subst hki; exact h2iS
        · exfalso
          rw [mem_mwbOn_modHatMatroid_e2 hv] at hxV4 hxnotY4
          apply hxnotY4
          refine ⟨Or.inr hxV4.1, ?_⟩
          rcases hxV4.2 with h3k | h4k | ⟨he, hno⟩
          · exact Or.inl fun h => h3k (h.resolve_left (by simp))
          · exact Or.inr (Or.inl fun h => by
              rcases h with h' | h'
              · exact hki (ModHatEdge.e4.inj h')
              · exact h4k h')
          · refine Or.inr (Or.inr ⟨fun h => he (h.resolve_left (by simp)),
              fun r hr ⟨h2r, h3r, h4r⟩ => ?_⟩)
            rcases h4r with h' | h4rV4
            · have hri : r = i := ModHatEdge.e4.inj h'
              subst hri
              exact hno j (lt_trans hji hr) ⟨h2jV4, h3jV4, h4jV4⟩
            · exact hno r hr ⟨h2r.resolve_left (by simp), h3r.resolve_left (by simp), h4rV4⟩
      | e1 k =>
        exfalso
        rw [mem_mwbOn_modHatMatroid_e1 hv] at hxV4 hxnotY4
        apply hxnotY4
        refine ⟨Or.inr hxV4.1, fun ⟨h2k, h3k⟩ => hxV4.2.1
          ⟨h2k.resolve_left (by simp), h3k.resolve_left (by simp)⟩, ?_⟩
        by_cases hki : k = i
        · subst hki; exact absurd ⟨h2iV4, h3iV4⟩ hxV4.2.1
        · rcases hxV4.2.2 with h4k | ⟨_, hno⟩
          · exact Or.inl fun h => by
              rcases h with h' | h'
              · exact hki (ModHatEdge.e4.inj h')
              · exact h4k h'
          · by_cases hkj : k = j
            · subst hkj; exact absurd ⟨h2jV4, h3jV4⟩ hxV4.2.1
            · exact absurd ⟨h4jV4, Or.inr ⟨h2jV4, h3jV4⟩⟩ (hno j (Ne.symm hkj))
  -- Part 3: Virtual Algorithm rejects `e_∞`.
  have he_not_acc : ModHatEdge.eInfty ∉ alg.accepted t := by
    intro he_acc
    have he_ind := ((mem_virtualAlgo_iff _ _ p hp0 hp1 t .eInfty).mp he_acc).2.1
    set Ae := acceptedBefore alg t (t .eInfty)
    have he_notAe : ModHatEdge.eInfty ∉ Ae := fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
    have hnotcl : ModHatEdge.eInfty ∉ (modHatMatroid n).closure Ae :=
      ((acceptedBefore_indep alg ht_inj (t .eInfty)).insert_indep_iff_of_notMem he_notAe).mp
        he_ind |>.2
    apply hnotcl
    rw [modHatMatroid_closure_eInfty_iff]
    by_cases h4acc : ModHatEdge.e4 i ∈ alg.accepted t
    · refine Or.inr ⟨i, mem_acceptedBefore.mpr ⟨h4acc, h4e⟩,
        Or.inl (mem_acceptedBefore.mpr ⟨h1_acc, lt_trans h13 (lt_trans h34 h4e)⟩)⟩
    · have hnotind :
          ¬ (modHatMatroid n).Indep (insert (.e4 i) (acceptedBefore alg t (t (.e4 i)))) :=
        fun h => h4acc (h4_iff.mpr h)
      have h4notA4 : ModHatEdge.e4 i ∉ acceptedBefore alg t (t (.e4 i)) :=
        fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
      have h4cl :
          ModHatEdge.e4 i ∈ (modHatMatroid n).closure (acceptedBefore alg t (t (.e4 i))) := by
        by_contra hnot
        exact hnotind (((acceptedBefore_indep alg ht_inj (t (.e4 i))).insert_indep_iff_of_notMem
          h4notA4).mpr ⟨by rw [modHatMatroid_ground]; exact mem_univ _, hnot⟩)
      rw [modHatMatroid_closure_e4_iff] at h4cl
      rcases h4cl with h4A4 | ⟨_, heA4 | ⟨k, _, hck⟩⟩
      · exact absurd h4A4 h4notA4
      · exact absurd (mem_acceptedBefore.mp heA4).2 (not_lt.mpr (le_of_lt h4e))
      · have hsub : acceptedBefore alg t (t (.e4 i)) ⊆ Ae :=
          acceptedBefore_mono alg t (le_of_lt h4e)
        exact Or.inr ⟨k, hsub hck.1, hck.2.imp (fun h => hsub h) fun h => ⟨hsub h.1, hsub h.2⟩⟩
  exact ⟨h1_acc, h4_iff, he_not_acc⟩

private def modHatCounterexampleRank : ModHatEdge 3 → ℕ
  | .e2 0 => 1
  | .e3 0 => 2
  | .e4 0 => 3
  | .e2 1 => 4
  | .e2 2 => 5
  | .e1 1 => 6
  | .e3 1 => 7
  | .e4 1 => 8
  | .e1 2 => 9
  | .e3 2 => 10
  | .e4 2 => 11
  | .eInfty => 12
  | .e1 0 => 13

private theorem modHatCounterexampleRank_inj : Function.Injective modHatCounterexampleRank := by
  decide

private noncomputable def modHatCounterexampleTime (p : ℝ) (e : ModHatEdge 3) : ℝ :=
  let r := modHatCounterexampleRank e
  if r ≤ 5 then (r : ℝ) * p / 6
  else p + ((r - 5 : ℕ) : ℝ) * ((1 - p) / 9)

/-- Counterexample to the unrepaired literal statement of
`\label{lemma:VirtualModifiedHatGraphNotConstant1}` (which asserts `4_i` is always accepted without
checking `A_{t(4_i)} ∪ {4_i} ∈ I`): on `modHatGraph 3` with `modHatWeight 3 100` and any
`p ∈ (0, 1)`, there is an injective arrival profile satisfying both conditions (1) and (2) for
`i = 2, j = 0`, yet the Virtual Algorithm rejects `4_2` because `{1_1, 4_1, 1_2}` already connects
`v_b` to `v_{2, 2}`. -/
theorem counterexample_virtualModifiedHatGraphNotConstant1_unrepaired {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    let v := modHatWeight 3 100
    let alg := virtualAlgo (modHatMatroid 3) v p (le_of_lt hp0) (le_of_lt hp1)
    ∃ t : ModHatEdge 3 → ℝ, Function.Injective t ∧ (∀ e, t e ∈ Icc (0 : ℝ) 1) ∧
      ModHatEdge.e2 2 ∈ sampleSet t p ∧
      p ≤ t (.e1 2) ∧ t (.e1 2) < t (.e3 2) ∧ t (.e3 2) < t (.e4 2) ∧ t (.e4 2) < t .eInfty ∧
      ModHatEdge.e2 0 ∈ sampleSet t p ∧ ModHatEdge.e3 0 ∈ sampleSet t p ∧
      ModHatEdge.e4 0 ∈ sampleSet t p ∧
      ModHatEdge.e4 2 ∉ alg.accepted t := by
  set v := modHatWeight 3 100
  have hv : IsModHatWeight 3 v := isModHatWeight_modHatWeight (by norm_num)
  set alg := virtualAlgo (modHatMatroid 3) v p (le_of_lt hp0) (le_of_lt hp1)
  let t := modHatCounterexampleTime p
  have hr_bounds : ∀ e : ModHatEdge 3,
      1 ≤ modHatCounterexampleRank e ∧ modHatCounterexampleRank e ≤ 13 := by
    intro e
    cases e with
    | eInfty => decide
    | e1 i | e2 i | e3 i | e4 i => fin_cases i <;> decide
  have ht_mono : ∀ a b : ModHatEdge 3,
      modHatCounterexampleRank a < modHatCounterexampleRank b → t a < t b := by
    intro a b hlt
    have ha := hr_bounds a
    have hb := hr_bounds b
    dsimp only [t, modHatCounterexampleTime]
    split_ifs with h1 h2 h2
    · have : (modHatCounterexampleRank a : ℝ) < (modHatCounterexampleRank b : ℝ) :=
        Nat.cast_lt.mpr hlt
      nlinarith
    · have h1r : (modHatCounterexampleRank a : ℝ) ≤ 5 := by exact_mod_cast h1
      have h2r : (1 : ℝ) ≤ ((modHatCounterexampleRank b - 5 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ modHatCounterexampleRank b - 5 by omega)
      nlinarith
    · omega
    · have hsub : modHatCounterexampleRank a - 5 < modHatCounterexampleRank b - 5 := by omega
      have hsubr : ((modHatCounterexampleRank a - 5 : ℕ) : ℝ) <
          ((modHatCounterexampleRank b - 5 : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
      nlinarith
  have ht_inj : Function.Injective t := by
    intro a b hab
    rcases lt_trichotomy (modHatCounterexampleRank a) (modHatCounterexampleRank b) with h | h | h
    · exact absurd hab (ne_of_lt (ht_mono a b h))
    · exact modHatCounterexampleRank_inj h
    · exact absurd hab.symm (ne_of_lt (ht_mono b a h))
  have ht_Icc : ∀ e, t e ∈ Icc (0 : ℝ) 1 := by
    intro e
    have he := hr_bounds e
    dsimp only [t, modHatCounterexampleTime]
    split_ifs with h1
    · have h0r : (0 : ℝ) ≤ (modHatCounterexampleRank e : ℝ) := Nat.cast_nonneg _
      have h5r : (modHatCounterexampleRank e : ℝ) ≤ 5 := by exact_mod_cast h1
      exact ⟨by nlinarith, by nlinarith⟩
    · have h0r : (0 : ℝ) ≤ ((modHatCounterexampleRank e - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h8r : ((modHatCounterexampleRank e - 5 : ℕ) : ℝ) ≤ 8 := by
        exact_mod_cast (show modHatCounterexampleRank e - 5 ≤ 8 by omega)
      exact ⟨by nlinarith, by nlinarith⟩
  have ht_lt_p : ∀ e : ModHatEdge 3, modHatCounterexampleRank e ≤ 5 → t e < p := by
    intro e hle
    have h5r : (modHatCounterexampleRank e : ℝ) ≤ 5 := by exact_mod_cast hle
    dsimp only [t, modHatCounterexampleTime]
    split_ifs
    nlinarith
  have hp_le_t : ∀ e : ModHatEdge 3, 6 ≤ modHatCounterexampleRank e → p ≤ t e := by
    intro e hge
    have h0r : (0 : ℝ) ≤ ((modHatCounterexampleRank e - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [t, modHatCounterexampleTime]
    split_ifs with h
    · omega
    · nlinarith
  have hL1 := lemma_virtualModifiedHatGraphNotConstant1 hv (le_of_lt hp0) (le_of_lt hp1) ht_inj
    (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide)
    (mem_sampleSet.mpr (ht_lt_p (.e2 1) (by decide)))
    (hp_le_t (.e1 1) (by decide))
    (ht_mono (.e1 1) (.e3 1) (by decide))
    (ht_mono (.e3 1) (.e4 1) (by decide))
    (ht_mono (.e4 1) .eInfty (by decide))
    (mem_sampleSet.mpr (ht_lt_p (.e2 0) (by decide)))
    (mem_sampleSet.mpr (ht_lt_p (.e3 0) (by decide)))
    (mem_sampleSet.mpr (ht_lt_p (.e4 0) (by decide)))
  have hL2 := lemma_virtualModifiedHatGraphNotConstant1 hv (le_of_lt hp0) (le_of_lt hp1) ht_inj
    (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)
    (mem_sampleSet.mpr (ht_lt_p (.e2 2) (by decide)))
    (hp_le_t (.e1 2) (by decide))
    (ht_mono (.e1 2) (.e3 2) (by decide))
    (ht_mono (.e3 2) (.e4 2) (by decide))
    (ht_mono (.e4 2) .eInfty (by decide))
    (mem_sampleSet.mpr (ht_lt_p (.e2 0) (by decide)))
    (mem_sampleSet.mpr (ht_lt_p (.e3 0) (by decide)))
    (mem_sampleSet.mpr (ht_lt_p (.e4 0) (by decide)))
  -- `4_1` is accepted because `A_{t(4_1)} ⊆ {1_1, 3_1}` has no `e_∞` and no `4_k`.
  have h41_acc : ModHatEdge.e4 1 ∈ alg.accepted t := by
    apply hL1.2.1.mpr
    have hA_ind := acceptedBefore_indep alg ht_inj (t (.e4 1))
    have h41_not : ModHatEdge.e4 1 ∉ acceptedBefore alg t (t (.e4 1)) :=
      fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
    refine (hA_ind.insert_indep_iff_of_notMem h41_not).mpr
      ⟨by rw [modHatMatroid_ground]; exact mem_univ _, ?_⟩
    rw [modHatMatroid_closure_e4_iff]
    rintro (h41 | ⟨_, he | ⟨k, _, h4k, _⟩⟩)
    · exact h41_not h41
    · exact not_lt.mpr (le_of_lt (ht_mono (.e4 1) .eInfty (by decide)))
        (mem_acceptedBefore.mp he).2
    · have hacc := (mem_acceptedBefore.mp h4k).1
      have hlt := (mem_acceptedBefore.mp h4k).2
      fin_cases k
      · exact alg.notMem_accepted_of_lt t (.e4 0)
          (by rw [show alg.p = p from virtualAlgo_p _ _ _ _ _]; exact ht_lt_p (.e4 0) (by decide))
          hacc
      · exact lt_irrefl _ hlt
      · exact not_lt.mpr (le_of_lt (ht_mono (.e4 1) (.e4 2) (by decide))) hlt
  -- Consequently `1_1, 4_1, 1_2 ∈ A_{t(4_2)}`, so `4_2` is in the closure and rejected!
  have h42_not : ModHatEdge.e4 2 ∉ alg.accepted t := by
    intro h42_acc
    have hind := hL2.2.1.mp h42_acc
    have h42_notA : ModHatEdge.e4 2 ∉ acceptedBefore alg t (t (.e4 2)) :=
      fun h => lt_irrefl _ (mem_acceptedBefore.mp h).2
    have hnotcl := ((acceptedBefore_indep alg ht_inj (t (.e4 2))).insert_indep_iff_of_notMem
      h42_notA).mp hind |>.2
    apply hnotcl
    rw [modHatMatroid_closure_e4_iff]
    refine Or.inr ⟨Or.inl (mem_acceptedBefore.mpr ⟨hL2.1, ht_mono (.e1 2) (.e4 2) (by decide)⟩),
      Or.inr ⟨1, by decide,
        mem_acceptedBefore.mpr ⟨h41_acc, ht_mono (.e4 1) (.e4 2) (by decide)⟩,
        Or.inl (mem_acceptedBefore.mpr ⟨hL1.1, ht_mono (.e1 1) (.e4 2) (by decide)⟩)⟩⟩
  exact ⟨t, ht_inj, ht_Icc,
    mem_sampleSet.mpr (ht_lt_p (.e2 2) (by decide)),
    hp_le_t (.e1 2) (by decide),
    ht_mono (.e1 2) (.e3 2) (by decide),
    ht_mono (.e3 2) (.e4 2) (by decide),
    ht_mono (.e4 2) .eInfty (by decide),
    mem_sampleSet.mpr (ht_lt_p (.e2 0) (by decide)),
    mem_sampleSet.mpr (ht_lt_p (.e3 0) (by decide)),
    mem_sampleSet.mpr (ht_lt_p (.e4 0) (by decide)),
    h42_not⟩

end ModHatLemma1

end Papers.arxiv_2211_02755
