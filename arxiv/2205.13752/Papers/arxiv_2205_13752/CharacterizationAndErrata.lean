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
public import Papers.arxiv_2205_13752.ConnectednessAndComponents
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Tactic.FinCases

/-!
# Characterization, Disproofs, and Repaired Theorems

Formalizes Section 2 (`Remark 2` and Subsection 2.1 `Main Results`) characterization results,
machine-checked counterexamples and disproofs, and repaired theorems of *On Lyndon-Word
Representable Graphs* (`arXiv:2205.13752v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.13752».connected_ternary_endpoints`,
  `Papers.«arxiv-2205.13752».ternary_degree_sum_endpoints_of_zero_two`:
  endpoint letter bounds and exact endpoint degree-sum identity for ternary Lyndon graphs.
- `Papers.«arxiv-2205.13752».binary_connected_endpoints`,
  `Papers.«arxiv-2205.13752».binary_connected_adj_degree_sum`,
  `Papers.«arxiv-2205.13752».isLyndonRepresentable_fin_two_connected_adj_degree_sum`:
  adjacent degree-sum $N$ theorem for connected binary Lyndon-word representable graphs.
- `Papers.«arxiv-2205.13752».isLyndonRepresentable_fin_two_iff_isChainGraph`,
  `Papers.«arxiv-2205.13752».isParikhRepresentable_two_iff_isChainGraph`,
  `Papers.«arxiv-2205.13752».ternary_lyndon_neighborSet_isChainGraph`,
  `Papers.«arxiv-2205.13752».ternary_lyndon_necessary_structure`:
  exact chain-graph characterization over `Fin 2` and necessary structural conditions over `Fin 3`.
- `Papers.«arxiv-2205.13752».not_lemma2_ternary`,
  `Papers.«arxiv-2205.13752».not_lemma2_ternary_graph`,
  `Papers.«arxiv-2205.13752».mainTheorem_forward_counterexample_nonbipartite`,
  `Papers.«arxiv-2205.13752».windmillCounterexample_not_colorable_two`,
  `Papers.«arxiv-2205.13752».not_mainTheorem_ternary_characterization`,
  `Papers.«arxiv-2205.13752».mainTheorem_standing_hypotheses_nonvacuous`,
  `Papers.«arxiv-2205.13752».not_lemma4_descending_concat`,
  `Papers.«arxiv-2205.13752».lemma4_standing_hypotheses_nonvacuous`:
  explicit universal disproofs of Lemma 2 (word and graph levels), the Subsection 2.1
  Characterization Theorem (including a non-bipartite forward counterexample), and Lemma 4,
  together with standing-hypothesis non-vacuity witnesses.
- `Papers.«arxiv-2205.13752».lyndonGraph_append_connected_of_lt`,
  `Papers.«arxiv-2205.13752».lyndonGraph_self_append_connected`:
  connectedness of `l_r ++ l_s` (`l_r < l_s`) and `l ++ l` (`2 ≤ l.length`) for Lyndon words.

## Source correspondence

Compiled source `main.tex` (`arXiv:2205.13752v1`):
- Remark 2 (lines 157–167): `remark2_end_c_counterexample`,
  `remark2_start_b_count_counterexample`, `remark2_deg_sum_counterexample`,
  `connected_ternary_endpoints`, `ternary_degree_sum_endpoints_of_zero_two`.
- Lemma 2 (lines 319–322): `lemma2_counterexample_k3`, `lemma2_counterexample_p5`,
  `not_lemma2_ternary`, `not_lemma2_ternary_graph`, `binary_connected_adj_degree_sum`,
  `isLyndonRepresentable_fin_two_connected_adj_degree_sum`.
- Theorem (lines 360–364): `mainTheorem_forward_counterexample_sixCycle`,
  `mainTheorem_forward_counterexample_nonbipartite`, `windmillCounterexample`,
  `windmillCounterexample_not_colorable_two`, `mainTheorem_backward_counterexample_windmill`,
  `not_mainTheorem_ternary_characterization`, `mainTheorem_standing_hypotheses_nonvacuous`,
  `isLyndonRepresentable_fin_two_iff_isChainGraph`, `isParikhRepresentable_two_iff_isChainGraph`,
  `ternary_lyndon_neighborSet_isChainGraph`, `ternary_lyndon_necessary_structure`.
- Lemma 4 (lines 373–380): `lemma4_strict_counterexample_singletons`,
  `lemma4_strict_counterexample_ternary`, `lemma4_eq_counterexample`,
  `not_lemma4_descending_concat`, `lemma4_standing_hypotheses_nonvacuous`,
  `lyndonGraph_append_connected_of_lt`, `lyndonGraph_self_append_connected`.

## Formalization notes

See `Papers/arxiv-2205.13752/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full discussion of the counterexamples, universal disproofs, and repaired binary/ternary
theorems corresponding to Remark 2, Lemma 2, the Subsection 2.1 Characterization Theorem, and
Lemma 4.
-/

public section

namespace Papers.arxiv_2205_13752

open SimpleGraph List

/-! ### Helper Lemmas -/

private lemma card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (Finset.univ.filter fun j : Fin w.length ↦ w[j.val] = a).card = w.count a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [Fin.univ_succ, Finset.filter_cons, List.count_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [Fin.val_zero, List.getElem_cons_zero, ↓reduceIte, Finset.card_cons,
        Finset.card_map, Finset.filter_map, Function.comp_def, Function.Embedding.coeFn_mk,
        Fin.val_succ, List.getElem_cons_succ, ih, beq_self_eq_true]
    · simp only [Fin.val_zero, List.getElem_cons_zero, hxa, ↓reduceIte, Finset.card_map,
        Finset.filter_map, Function.comp_def, Function.Embedding.coeFn_mk, Fin.val_succ,
        List.getElem_cons_succ, ih, beq_false_of_ne hxa, Bool.false_eq_true, Nat.add_zero]
private lemma connected_of_adj_all {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (hadj : ∀ v : V, v ≠ v₀ → G.Adj v₀ v) : G.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨v₀, fun v ↦ ?_⟩
  by_cases hv : v = v₀
  · subst hv; exact Reachable.refl v
  · exact (hadj v hv).reachable
private lemma fin_connected_endpoints {n : ℕ} {w : List (Fin (n + 1))}
    (hconn : (lyndonGraph w).Connected) (hlen : 2 ≤ w.length) :
    (w[0]'(by omega)).val ≠ n ∧ (w[w.length - 1]'(by omega)).val ≠ 0 := by
  have : Nontrivial (Fin w.length) := Fin.nontrivial_iff_two_le.mpr hlen
  refine ⟨fun h0 ↦ hconn.preconnected.not_isIsolated ⟨0, by omega⟩ fun j hadj ↦ ?_,
      fun hlast ↦ hconn.preconnected.not_isIsolated ⟨w.length - 1, by omega⟩ fun j hadj ↦ ?_⟩
  · rcases (lyndonGraph_adj w _ _).mp hadj with ⟨_, hlt⟩ | ⟨hlt, _⟩
    · have hj := w[j.val].isLt; have hlt' : (w[0]'(by omega)).val < w[j.val].val := hlt; omega
    · exact absurd hlt (Nat.not_lt_zero _)
  · rcases (lyndonGraph_adj w _ _).mp hadj with ⟨hlt, _⟩ | ⟨_, hlt⟩
    · have hj := j.isLt; dsimp at hlt; omega
    · have hlt' : w[j.val].val < (w[w.length - 1]'(by omega)).val := hlt; omega
private lemma adj_endpoints_of_lt {α : Type*} [LT α] {w : List α} (hlen : 2 ≤ w.length)
    (hlt : w[0]'(by omega) < w[w.length - 1]'(by omega)) :
    (lyndonGraph w).Adj ⟨0, by omega⟩ ⟨w.length - 1, by omega⟩ :=
  (lyndonGraph_adj w _ _).mpr (Or.inl ⟨by dsimp; omega, hlt⟩)
private lemma mem_neighborFinset_zero_iff {α : Type*} [Preorder α] [DecidableLT α] {w : List α}
    (hlen : 2 ≤ w.length) (j : Fin w.length) :
    j ∈ (lyndonGraph w).neighborFinset ⟨0, by omega⟩ ↔ w[0]'(by omega) < w[j.val] := by
  rw [mem_neighborFinset, lyndonGraph_adj]
  refine ⟨fun h ↦ h.elim And.right fun h ↦ absurd h.1 (Nat.not_lt_zero _),
    fun hlt ↦ Or.inl ⟨Nat.pos_of_ne_zero fun heq ↦ lt_irrefl _ (by
      have hw : w[0]'(by omega) = w[j.val] := by simp only [heq]
      rwa [hw] at hlt), hlt⟩⟩
private lemma mem_neighborFinset_last_iff {α : Type*} [Preorder α] [DecidableLT α] {w : List α}
    (hlen : 2 ≤ w.length) (i : Fin w.length) :
    i ∈ (lyndonGraph w).neighborFinset ⟨w.length - 1, by omega⟩ ↔
      w[i.val] < w[w.length - 1]'(by omega) := by
  rw [mem_neighborFinset, lyndonGraph_adj]
  refine ⟨fun h ↦ h.elim (fun h ↦ by have := i.isLt; dsimp at h; omega) And.right,
    fun hlt ↦ Or.inr ⟨Nat.lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) fun heq ↦ lt_irrefl _ (by
      have hw : w[i.val] = w[w.length - 1]'(by omega) := by simp only [heq]
      rwa [← hw] at hlt), hlt⟩⟩

/-! ### 1. Connected Ternary Endpoint & Degree-Sum Counterexamples and Repairs -/

section Remark2

/-- Counterexample (`w = [0, 2, 1]`): uses all `3` ternary letters and has a connected Lyndon
graph, yet does not end with `2`. -/
theorem remark2_end_c_counterexample :
    let w : List (Fin 3) := [0, 2, 1]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ w[w.length - 1]'(by decide) ≠ 2 := by
  intro w; refine ⟨by decide, connected_of_adj_all (0 : Fin 3) fun v hv ↦ ?_, by decide⟩
  fin_cases v <;> first | exact absurd rfl hv | decide
/-- Counterexample (`w = [1, 0, 2]`): uses all `3` ternary letters, has a connected Lyndon graph,
and starts with `1`, yet `w.count 1 = 1`. -/
theorem remark2_start_b_count_counterexample :
    let w : List (Fin 3) := [1, 0, 2]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ w[0]'(by decide) = 1 ∧ w.count 1 = 1 := by
  intro w
  refine ⟨by decide, connected_of_adj_all (2 : Fin 3) fun v hv ↦ ?_, by decide, by decide⟩
  fin_cases v <;> first | exact absurd rfl hv | decide
/-- Counterexample (`w = [0, 1, 2]`): uses all `3` letters, is connected, starts with `0` and ends
with `2`, yet `deg 0 + deg 2 = 4 ≠ 3`. -/
theorem remark2_deg_sum_counterexample :
    let w : List (Fin 3) := [0, 1, 2]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧
      w[0]'(by decide) = 0 ∧ w[w.length - 1]'(by decide) = 2 ∧
      (lyndonGraph w).Adj 0 ⟨w.length - 1, by decide⟩ ∧
      (lyndonGraph w).degree 0 + (lyndonGraph w).degree ⟨w.length - 1, by decide⟩ = 4 ∧
      (lyndonGraph w).degree 0 + (lyndonGraph w).degree ⟨w.length - 1, by decide⟩ ≠ w.length := by
  intro w; refine ⟨by decide, connected_of_adj_all (0 : Fin 3) fun v hv ↦ ?_, by decide,
    by decide, by decide, by decide, by decide⟩
  fin_cases v <;> first | exact absurd rfl hv | decide
/-- **Repaired endpoint constraint for connected ternary Lyndon graphs**: if `w : List (Fin 3)`
has length at least `2` and `lyndonGraph w` is connected, then
`w[0] ≠ 2 ∧ w[w.length - 1] ≠ 0`. -/
theorem connected_ternary_endpoints {w : List (Fin 3)} (hconn : (lyndonGraph w).Connected)
    (hlen : 2 ≤ w.length) : w[0]'(by omega) ≠ 2 ∧ w[w.length - 1]'(by omega) ≠ 0 := by
  have h := fin_connected_endpoints hconn hlen
  exact ⟨fun h0 ↦ h.1 (congrArg Fin.val h0), fun hlast ↦ h.2 (congrArg Fin.val hlast)⟩
/-- **Repaired endpoint degree-sum formula**: if `2 ≤ w.length`, `w[0] = 0`, and
`w[w.length - 1] = 2`, then the first and last vertices are adjacent and the sum of their degrees
equals `w.length + w.count 1`. -/
theorem ternary_degree_sum_endpoints_of_zero_two {w : List (Fin 3)} (hlen : 2 ≤ w.length)
    (h0 : w[0]'(by omega) = 0) (hlast : w[w.length - 1]'(by omega) = 2) :
    (lyndonGraph w).Adj ⟨0, by omega⟩ ⟨w.length - 1, by omega⟩ ∧
      (lyndonGraph w).degree ⟨0, by omega⟩ +
          (lyndonGraph w).degree ⟨w.length - 1, by omega⟩ = w.length + w.count 1 := by
  refine ⟨adj_endpoints_of_lt hlen (by simp [h0, hlast]), ?_⟩
  have hunion : (lyndonGraph w).neighborFinset ⟨0, by omega⟩ ∪
      (lyndonGraph w).neighborFinset ⟨w.length - 1, by omega⟩ = Finset.univ := by
    ext j; have := w[j.val].isLt
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_neighborFinset_zero_iff hlen,
      mem_neighborFinset_last_iff hlen, h0, hlast, Fin.lt_def, Fin.val_zero, Fin.val_two]; omega
  have hinter : (lyndonGraph w).neighborFinset ⟨0, by omega⟩ ∩
      (lyndonGraph w).neighborFinset ⟨w.length - 1, by omega⟩ =
      Finset.univ.filter fun j : Fin w.length ↦ w[j.val] = 1 := by
    ext j; have := w[j.val].isLt
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      mem_neighborFinset_zero_iff hlen, mem_neighborFinset_last_iff hlen, h0, hlast, Fin.lt_def,
      Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_univ, Fintype.card_fin,
    card_filter_getElem_eq_count]

end Remark2

/-! ### 2. Connected Degree-Sum Counterexamples over `Fin 3` and Binary Repair -/

section Lemma2

/-- Counterexample over `Fin 3`: `lyndonGraph [0, 1, 2] ≃g K₃` is connected on `3` vertices, yet
every adjacent pair has degree sum `4 ≠ 3`. -/
theorem lemma2_counterexample_k3 :
    let w : List (Fin 3) := [0, 1, 2]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ w.length = 3 ∧
      ∀ u v : Fin w.length, (lyndonGraph w).Adj u v →
        (lyndonGraph w).degree u + (lyndonGraph w).degree v = 4 ∧
        (lyndonGraph w).degree u + (lyndonGraph w).degree v ≠ w.length := by
  intro w; refine ⟨by decide, connected_of_adj_all (0 : Fin 3) fun v hv ↦ ?_, rfl, fun u v h ↦ ?_⟩
  · fin_cases v <;> first | exact absurd rfl hv | decide
  · fin_cases u <;> fin_cases v <;> revert h <;> decide
/-- Second counterexample over `Fin 3`: `lyndonGraph [1, 0, 2, 0, 1] ≃g P₅` is connected on `5`
vertices using all `3` letters, yet every adjacent pair has degree sum `< 5`. -/
theorem lemma2_counterexample_p5 :
    let w : List (Fin 3) := [1, 0, 2, 0, 1]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ w.length = 5 ∧
      ∀ u v : Fin w.length, (lyndonGraph w).Adj u v →
        (lyndonGraph w).degree u + (lyndonGraph w).degree v < w.length := by
  intro w; refine ⟨by decide, ?_, rfl, fun u v hadj ↦ ?_⟩
  · rw [connected_iff_exists_forall_reachable]; refine ⟨(0 : Fin 5), fun v ↦ ?_⟩
    have h02 : (lyndonGraph w).Reachable 0 2 := (by decide : (lyndonGraph w).Adj 0 2).reachable
    have h01 : (lyndonGraph w).Reachable 0 1 :=
      h02.trans (by decide : (lyndonGraph w).Adj 2 1).reachable
    have h04 : (lyndonGraph w).Reachable 0 4 :=
      h01.trans (by decide : (lyndonGraph w).Adj 1 4).reachable
    fin_cases v
    exacts [Reachable.refl 0, h01, h02,
      h04.trans (by decide : (lyndonGraph w).Adj 4 3).reachable, h04]
  · fin_cases u <;> fin_cases v <;> revert hadj <;> decide
/-- Explicit universal disproof of the ternary adjacent degree-sum claim under all standing
hypotheses (`3 ≤ w.length`, all `3` letters occur, and `lyndonGraph w` is connected). -/
theorem not_lemma2_ternary :
    ¬ ∀ (w : List (Fin 3)), 3 ≤ w.length → (∀ a : Fin 3, a ∈ w) →
      (lyndonGraph w).Connected →
      ∃ u v : Fin w.length, (lyndonGraph w).Adj u v ∧
        (lyndonGraph w).degree u + (lyndonGraph w).degree v = w.length := by
  intro h
  obtain ⟨hall, hconn, hlen, hno⟩ := lemma2_counterexample_k3
  obtain ⟨u, v, hadj, hsum⟩ := h [0, 1, 2] (by omega) hall hconn
  exact (hno u v hadj).2 hsum
/-- Graph-level universal disproof of the ternary adjacent degree-sum claim under all standing
hypotheses (`3 ≤ N`, `G.Connected`, and `IsLyndonRepresentable (Fin 3) G`). -/
theorem not_lemma2_ternary_graph :
    ¬ ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      3 ≤ N → G.Connected → IsLyndonRepresentable (Fin 3) G →
      ∃ u v : Fin N, G.Adj u v ∧ G.degree u + G.degree v = N := by
  intro h
  obtain ⟨_, hconn, _, hno⟩ := lemma2_counterexample_k3
  obtain ⟨u, v, hadj, hsum⟩ :=
    h 3 (lyndonGraph ([0, 1, 2] : List (Fin 3))) (by decide) hconn
      (isLyndonRepresentable_lyndonGraph ([0, 1, 2] : List (Fin 3)))
  exact (hno u v hadj).2 hsum
/-- **Binary endpoint constraint**: if `w : List (Fin 2)` has length at least `2` and
`lyndonGraph w` is connected, then `w[0] = 0` and `w[w.length - 1] = 1`. -/
theorem binary_connected_endpoints {w : List (Fin 2)} (hconn : (lyndonGraph w).Connected)
    (hlen : 2 ≤ w.length) : w[0]'(by omega) = 0 ∧ w[w.length - 1]'(by omega) = 1 := by
  have h := fin_connected_endpoints hconn hlen
  have h0v := (w[0]'(by omega)).isLt; have hlv := (w[w.length - 1]'(by omega)).isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
/-- **Connected binary Lyndon adjacent degree-sum theorem**: in any connected binary Lyndon graph
`lyndonGraph w` with `2 ≤ w.length`, the first and last vertices are adjacent and their degrees
sum to `w.length`. -/
theorem binary_connected_adj_degree_sum {w : List (Fin 2)} (hconn : (lyndonGraph w).Connected)
    (hlen : 2 ≤ w.length) :
    ∃ u v : Fin w.length, (lyndonGraph w).Adj u v ∧
      (lyndonGraph w).degree u + (lyndonGraph w).degree v = w.length := by
  obtain ⟨h0, hlast⟩ := binary_connected_endpoints hconn hlen
  refine ⟨⟨0, by omega⟩, ⟨w.length - 1, by omega⟩,
    adj_endpoints_of_lt hlen (by simp [h0, hlast]), ?_⟩
  have hunion : (lyndonGraph w).neighborFinset ⟨0, by omega⟩ ∪
      (lyndonGraph w).neighborFinset ⟨w.length - 1, by omega⟩ = Finset.univ := by
    ext j; have := w[j.val].isLt
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_neighborFinset_zero_iff hlen,
      mem_neighborFinset_last_iff hlen, h0, hlast, Fin.lt_def, Fin.val_zero, Fin.val_one]; omega
  have hinter : (lyndonGraph w).neighborFinset ⟨0, by omega⟩ ∩
      (lyndonGraph w).neighborFinset ⟨w.length - 1, by omega⟩ = ∅ := by
    ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false,
      mem_neighborFinset_zero_iff hlen, mem_neighborFinset_last_iff hlen, h0, hlast, Fin.lt_def,
      Fin.val_zero, Fin.val_one]; omega
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_univ, Fintype.card_fin,
    Finset.card_empty, Nat.add_zero]
/-- **Graph-level connected binary adjacent degree-sum theorem**: any connected finite binary
Lyndon-representable graph on at least `2` vertices has two adjacent vertices whose degrees sum to
`Fintype.card V`. -/
theorem isLyndonRepresentable_fin_two_connected_adj_degree_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsLyndonRepresentable (Fin 2) G)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, G.Adj u v ∧ G.degree u + G.degree v = Fintype.card V := by
  rw [isLyndonRepresentable_iff] at hG; rcases hG with ⟨w, ⟨e⟩⟩
  have hlen_eq : w.length = Fintype.card V := by
    simpa [Fintype.card_fin] using (Fintype.card_congr e.toEquiv).symm
  obtain ⟨u', v', hadj', hsum'⟩ :=
    binary_connected_adj_degree_sum (e.connected_iff.mp hconn) (hlen_eq ▸ hcard)
  refine ⟨e.symm u', e.symm v', e.symm.map_adj_iff.mpr hadj', ?_⟩
  rw [e.symm.degree_eq u', e.symm.degree_eq v', hsum', hlen_eq]

end Lemma2

/-! ### 3. Two-Way Counterexamples to the `(6, 3)`-Chordal Characterization -/

section MainTheoremDisproofs

/-- **Forward (`→`) counterexample**: `w = [1, 0, 2, 0, 2, 1]` yields a connected, `3`-colorable
ternary Lyndon graph with `Adj 1 4` and `deg 1 + deg 4 = 6`, yet the `6`-cycle
`0 - 2 - 1 - 5 - 3 - 4 - 0` has only `1` chord (`s(1, 4)`), so
`¬ IsRSChordal (lyndonGraph w) 6 3`. -/
theorem mainTheorem_forward_counterexample_sixCycle :
    let w : List (Fin 3) := [1, 0, 2, 0, 2, 1]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ (lyndonGraph w).Colorable 3 ∧
      (lyndonGraph w).Adj 1 4 ∧
      (lyndonGraph w).degree 1 + (lyndonGraph w).degree 4 = w.length ∧
      (∃ (u : Fin w.length) (c : (lyndonGraph w).Walk u u),
        c.IsCycle ∧ c.length = 6 ∧ {e : Sym2 (Fin w.length) | c.IsChord e}.ncard = 1) ∧
      ¬ IsRSChordal (lyndonGraph w) 6 3 := by
  intro w; let G := lyndonGraph w
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨(0 : Fin 6), fun v ↦ ?_⟩
    have h02 : G.Reachable 0 2 := (by decide : G.Adj 0 2).reachable
    have h04 : G.Reachable 0 4 := (by decide : G.Adj 0 4).reachable
    have h01 : G.Reachable 0 1 := h02.trans (by decide : G.Adj 2 1).reachable
    fin_cases v
    exacts [Reachable.refl 0, h01, h02, h04.trans (by decide : G.Adj 4 3).reachable, h04,
      h01.trans (by decide : G.Adj 1 5).reachable]
  let c : G.Walk (0 : Fin 6) (0 : Fin 6) :=
    Walk.cons (by decide : G.Adj 0 2) <| Walk.cons (by decide : G.Adj 2 1) <|
    Walk.cons (by decide : G.Adj 1 5) <| Walk.cons (by decide : G.Adj 5 3) <|
    Walk.cons (by decide : G.Adj 3 4) <| Walk.cons (by decide : G.Adj 4 0) .nil
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_def]; refine ⟨⟨by decide⟩, by simp [c], by decide⟩
  have hchords : {e : Sym2 (Fin w.length) | c.IsChord e} = {s((1 : Fin 6), 4)} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    rw [Set.mem_ofPred_eq, Walk.isChord_sym2Mk, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;> decide
  have hncard : {e : Sym2 (Fin w.length) | c.IsChord e}.ncard = 1 := by
    rw [hchords, Set.ncard_singleton]
  have hnrs : ¬ IsRSChordal G 6 3 := fun hrs ↦ by
    rw [isRSChordal_iff] at hrs; have h3 := hrs hc_cyc (by decide); omega
  exact ⟨by decide, hconn,
    isLyndonRepresentable_ternary_colorable (isLyndonRepresentable_lyndonGraph w),
    by decide, by decide, ⟨0, c, hc_cyc, rfl, hncard⟩, hnrs⟩
/-- **Non-bipartite forward (`→`) counterexample**: `w = [0, 1, 0, 2, 0, 2, 1]` yields a
connected `3`-colorable, non-`2`-colorable (triangle `{0, 1, 3}`) ternary Lyndon graph using all
`3` letters with `Adj 0 1` and `deg 0 + deg 1 = 7`, yet the `6`-cycle `1 - 3 - 2 - 6 - 4 - 5 - 1`
has only `1` chord (`s(2, 5)`), so `¬ IsRSChordal (lyndonGraph w) 6 3`. -/
theorem mainTheorem_forward_counterexample_nonbipartite :
    let w : List (Fin 3) := [0, 1, 0, 2, 0, 2, 1]
    (∀ a : Fin 3, a ∈ w) ∧ (lyndonGraph w).Connected ∧ (lyndonGraph w).Colorable 3 ∧
      ¬ (lyndonGraph w).Colorable 2 ∧
      (lyndonGraph w).Adj 0 1 ∧
      (lyndonGraph w).degree 0 + (lyndonGraph w).degree 1 = w.length ∧
      (∃ (u : Fin w.length) (c : (lyndonGraph w).Walk u u),
        c.IsCycle ∧ c.length = 6 ∧ {e : Sym2 (Fin w.length) | c.IsChord e}.ncard = 1) ∧
      ¬ IsRSChordal (lyndonGraph w) 6 3 := by
  intro w; let G := lyndonGraph w
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨(0 : Fin 7), fun v ↦ ?_⟩
    have h03 : G.Reachable 0 3 := (by decide : G.Adj 0 3).reachable
    have h06 : G.Reachable 0 6 := (by decide : G.Adj 0 6).reachable
    fin_cases v
    exacts [Reachable.refl 0, (by decide : G.Adj 0 1).reachable,
      h03.trans (by decide : G.Adj 3 2).reachable, h03,
      h06.trans (by decide : G.Adj 6 4).reachable, (by decide : G.Adj 0 5).reachable, h06]
  have hnot2 : ¬ G.Colorable 2 := by
    rintro ⟨col⟩
    have hc01 : (col 0).val ≠ (col 1).val :=
      Fin.val_ne_of_ne (col.valid (by decide : G.Adj 0 1))
    have hc03 : (col 0).val ≠ (col 3).val :=
      Fin.val_ne_of_ne (col.valid (by decide : G.Adj 0 3))
    have hc13 : (col 1).val ≠ (col 3).val :=
      Fin.val_ne_of_ne (col.valid (by decide : G.Adj 1 3))
    have h0 := (col 0).isLt; have h1 := (col 1).isLt; have h3 := (col 3).isLt
    omega
  let c : G.Walk (1 : Fin 7) (1 : Fin 7) :=
    Walk.cons (by decide : G.Adj 1 3) <| Walk.cons (by decide : G.Adj 3 2) <|
    Walk.cons (by decide : G.Adj 2 6) <| Walk.cons (by decide : G.Adj 6 4) <|
    Walk.cons (by decide : G.Adj 4 5) <| Walk.cons (by decide : G.Adj 5 1) .nil
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_def]; refine ⟨⟨by decide⟩, by simp [c], by decide⟩
  have hchords : {e : Sym2 (Fin w.length) | c.IsChord e} = {s((2 : Fin 7), 5)} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    rw [Set.mem_ofPred_eq, Walk.isChord_sym2Mk, Set.mem_singleton_iff]
    fin_cases a <;> fin_cases b <;> decide
  have hncard : {e : Sym2 (Fin w.length) | c.IsChord e}.ncard = 1 := by
    rw [hchords, Set.ncard_singleton]
  have hnrs : ¬ IsRSChordal G 6 3 := fun hrs ↦ by
    rw [isRSChordal_iff] at hrs; have h3 := hrs hc_cyc (by decide); omega
  exact ⟨by decide, hconn,
    isLyndonRepresentable_ternary_colorable (isLyndonRepresentable_lyndonGraph w),
    hnot2, by decide, by decide, ⟨1, c, hc_cyc, rfl, hncard⟩, hnrs⟩
/-- The `6`-vertex windmill graph `K₁ ∨ (K₁ ⊔ K₂ ⊔ K₂)` with hub `5`, pendant `0`, and triangles
`{1, 2, 5}` and `{3, 4, 5}` (edges `0-5, 1-2, 1-5, 2-5, 3-4, 3-5, 4-5`). -/
def windmillCounterexample : SimpleGraph (Fin 6) where
  Adj i j := (i ≠ j ∧ (i = 5 ∨ j = 5)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨hne, h5⟩ | h12 | h21 | h34 | h43 <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hne, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all⟩
/-- Definitional expansion of `windmillCounterexample`. -/
theorem windmillCounterexample_def : windmillCounterexample.Adj = fun i j : Fin 6 ↦
    (i ≠ j ∧ (i = 5 ∨ j = 5)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by rfl
/-- Adjacency characterization in `windmillCounterexample`. -/
@[simp, grind =]
theorem windmillCounterexample_adj (i j : Fin 6) : windmillCounterexample.Adj i j ↔
    (i ≠ j ∧ (i = 5 ∨ j = 5)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := Iff.rfl
/-- Decidability of adjacency in `windmillCounterexample`. -/
instance instDecidableRelWindmillCounterexampleAdj : DecidableRel windmillCounterexample.Adj :=
  fun i j ↦ decidable_of_iff ((i ≠ j ∧ (i = 5 ∨ j = 5)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) (windmillCounterexample_adj i j).symm
/-- `windmillCounterexample` is connected (vertex `5` is universal). -/
theorem windmillCounterexample_connected : windmillCounterexample.Connected :=
  connected_of_adj_all (5 : Fin 6) fun v hv ↦ (windmillCounterexample_adj 5 v).mpr
    (Or.inl ⟨hv.symm, Or.inl rfl⟩)
/-- `windmillCounterexample` is `3`-colorable. -/
theorem windmillCounterexample_colorable_three : windmillCounterexample.Colorable 3 := by
  refine ⟨Coloring.mk ![1, 1, 2, 1, 2, 0] fun {a b} hab ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> revert hab <;> decide
/-- `windmillCounterexample` is not `2`-colorable (hence has chromatic number `3`), as `{1, 2, 5}`
forms a triangle. -/
theorem windmillCounterexample_not_colorable_two : ¬ windmillCounterexample.Colorable 2 := by
  rintro ⟨c⟩
  have h12 : (c 1).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid (by decide : windmillCounterexample.Adj 1 2))
  have h15 : (c 1).val ≠ (c 5).val :=
    Fin.val_ne_of_ne (c.valid (by decide : windmillCounterexample.Adj 1 5))
  have h25 : (c 2).val ≠ (c 5).val :=
    Fin.val_ne_of_ne (c.valid (by decide : windmillCounterexample.Adj 2 5))
  have h1 := (c 1).isLt; have h2 := (c 2).isLt; have h5 := (c 5).isLt
  omega
private lemma windmillCounterexample_no_cycle_four_le :
    ∀ ⦃u : Fin 6⦄ ⦃c : windmillCounterexample.Walk u u⦄, c.IsCycle → 4 ≤ c.length → False := by
  intro u c hc hlen; let v : ℕ → Fin 6 := c.getVert
  have hne {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (hij : i ≠ j) : v i ≠ v j :=
    fun h ↦ hij (hc.getVert_injOn' (by simp; omega) (by simp; omega) h)
  have hadj {k : ℕ} (hk : k < c.length) : windmillCounterexample.Adj (v k) (v (k + 1)) :=
    c.adj_getVert_succ hk
  have hadj_last : windmillCounterexample.Adj (v (c.length - 1)) (v 0) := by
    simpa [v] using c.adj_penultimate hc.not_nil
  have hub : ∀ x y z : Fin 6, x ≠ 5 → windmillCounterexample.Adj x y →
      windmillCounterexample.Adj x z → y ≠ z → y = 5 ∨ z = 5 := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hv4_eq : c.length = 4 → v 4 = v 0 := fun h4 ↦ by simp [v, ← h4]
  by_cases h50 : v 0 = 5
  · have h52 : v 2 ≠ 5 := h50 ▸ (hne (by omega) (by omega) (by omega)).symm
    rcases hub _ _ _ h52 (hadj (by omega)).symm (hadj (by omega))
        (hne (by omega) (by omega) (by omega)) with h | h
    exacts [hne (by omega) (by omega) (by omega) (h.trans h50.symm),
      hne (by omega) (by omega) (by omega) (h.trans h50.symm)]
  · rcases hub _ _ _ h50 hadj_last.symm (hadj (by omega))
        (hne (by omega) (by omega) (by omega)) with hlast | h1
    · have h51 : v 1 ≠ 5 := hlast ▸ (hne (by omega) (by omega) (by omega)).symm
      rcases hub _ _ _ h51 (hadj (by omega)).symm (hadj (by omega))
          (hne (by omega) (by omega) (by omega)) with h0 | h2
      exacts [h50 h0, hne (by omega) (by omega) (by omega) (h2.trans hlast.symm)]
    · have h53 : v 3 ≠ 5 := h1 ▸ (hne (by omega) (by omega) (by omega)).symm
      have hv24 : v 2 ≠ v 4 := by
        rcases Nat.eq_or_lt_of_le hlen with h4len | h5len
        · rw [hv4_eq h4len.symm]; exact hne (by omega) (by omega) (by omega)
        · exact hne (by omega) (by omega) (by omega)
      rcases hub _ _ _ h53 (hadj (by omega)).symm (hadj (by omega)) hv24 with h2 | h4
      · exact hne (by omega) (by omega) (by omega) (h2.trans h1.symm)
      · rcases Nat.eq_or_lt_of_le hlen with h4len | h5len
        · exact h50 ((hv4_eq h4len.symm).symm.trans h4)
        · exact hne (by omega) (by omega) (by omega) (h4.trans h1.symm)
/-- `windmillCounterexample` is chordal (it has no simple cycle of length at least `4`). -/
theorem windmillCounterexample_isChordal : windmillCounterexample.IsChordal :=
  isChordal_iff.mpr fun _ _ hc hlen _ ↦ windmillCounterexample_no_cycle_four_le hc hlen
/-- `windmillCounterexample` is `(6, 3)`-chordal (vacuously, as it has no cycle of length `≥ 6`).
-/
theorem windmillCounterexample_isRSChordal : IsRSChordal windmillCounterexample 6 3 :=
  isRSChordal_iff.mpr fun _ _ hc hlen ↦
    False.elim (windmillCounterexample_no_cycle_four_le hc (by omega))
/-- In `windmillCounterexample`, `0` and `5` are adjacent with degree sum `1 + 5 = 6`. -/
theorem windmillCounterexample_deg_sum : windmillCounterexample.Adj 0 5 ∧
    windmillCounterexample.degree 0 + windmillCounterexample.degree 5 = 6 := by decide

end MainTheoremDisproofs

/-! ### 4. Repaired Binary Characterization (`IsChainGraph`) and Ternary Structure -/

section BinaryCharacterization

private lemma isChainGraph_induce_pair {α : Type*} [LinearOrder α] (w : List α)
    {a b : α} (hab : a < b) :
    ((lyndonGraph w).induce {i : Fin w.length | w[i.val] = a ∨ w[i.val] = b}).IsChainGraph := by
  let S : Set (Fin w.length) := {i : Fin w.length | w[i.val] = a ∨ w[i.val] = b}
  let G := (lyndonGraph w).induce S
  let U : Set S := {x : S | w[x.1.val] = a}; let W : Set S := {x : S | w[x.1.val] = b}
  have hdisj : Disjoint U W := Set.disjoint_left.mpr fun x hxU hxW ↦
    hab.ne ((hxU : w[x.1.val] = a).symm.trans hxW)
  have huniv : U ∪ W = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U, W, Set.mem_ofPred_eq]; exact x.2
  have hbip : G.IsBipartiteWith U W :=
    { disjoint := hdisj
      mem_of_adj := fun {x y} hxy ↦ by
        rw [induce_adj, lyndonGraph_adj] at hxy
        rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
        · exfalso; rcases hxy with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
            (rw [hx, hy] at hlt; exact lt_irrefl _ hlt)
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · exfalso; rcases hxy with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
            (rw [hx, hy] at hlt; exact lt_irrefl _ hlt) }
  have hnbr (u : S) (hu : w[u.1.val] = a) (y : S) :
      y ∈ G.neighborSet u ↔ u.1 < y.1 ∧ w[y.1.val] = b := by
    change G.Adj u y ↔ u.1 < y.1 ∧ w[y.1.val] = b
    rw [induce_adj, lyndonGraph_adj]
    refine ⟨?_, fun ⟨huv, hy⟩ ↦ Or.inl ⟨huv, by rw [hu, hy]; exact hab⟩⟩
    rintro (⟨huv, hlt⟩ | ⟨_, hlt⟩)
    · refine ⟨huv, y.2.elim (fun hy ↦ False.elim ?_) id⟩
      rw [hu, hy] at hlt; exact lt_irrefl _ hlt
    · refine False.elim (y.2.elim (fun hy ↦ ?_) (fun hy ↦ ?_))
      · rw [hu, hy] at hlt; exact lt_irrefl _ hlt
      · rw [hu, hy] at hlt; exact lt_asymm hab hlt
  exact isChainGraph_iff_exists_isNestedBipartition.mpr
    ⟨U, W, isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦
      (le_total u₁.1 u₂.1).elim
        (fun hle ↦ Or.inr fun y hy ↦ (hnbr u₁ hu₁ y).mpr
          ⟨lt_of_le_of_lt hle ((hnbr u₂ hu₂ y).mp hy).1, ((hnbr u₂ hu₂ y).mp hy).2⟩)
        (fun hle ↦ Or.inl fun y hy ↦ (hnbr u₂ hu₂ y).mpr
          ⟨lt_of_le_of_lt hle ((hnbr u₁ hu₁ y).mp hy).1, ((hnbr u₁ hu₁ y).mp hy).2⟩)⟩
private lemma isChainGraph_induce_subset_pair {α : Type*} [LinearOrder α] (w : List α)
    {a b : α} (hab : a < b) {S : Set (Fin w.length)}
    (hsub : S ⊆ {i : Fin w.length | w[i.val] = a ∨ w[i.val] = b}) :
    ((lyndonGraph w).induce S).IsChainGraph :=
  (isChainGraph_induce_pair w hab).of_embedding ((lyndonGraph w).induceHomOfLE hsub)
/-- Every binary Lyndon graph `lyndonGraph w` (`w : List (Fin 2)`) is a chain graph. -/
theorem isChainGraph_lyndonGraph_fin_two (w : List (Fin 2)) : (lyndonGraph w).IsChainGraph := by
  have hpair := isChainGraph_induce_pair w (by decide : (0 : Fin 2) < 1)
  have huniv : {i : Fin w.length | w[i.val] = 0 ∨ w[i.val] = 1} = Set.univ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.ext_iff]
    have := w[i.val].isLt; simp; omega
  rw [huniv] at hpair; exact (induceUnivIso (lyndonGraph w)).isChainGraph_iff.mp hpair
/-- Explicit interleaved binary word realizing `doubleNestedGraph s t ⊕g (⊥ : SimpleGraph (Fin k))`
as its Lyndon graph: block `i` consists of `s i` zeros followed by `t i.rev` ones, followed by
`k` trailing zeros for the isolated vertices. -/
def doubleNestedWord {h : ℕ} (s t : Fin h → ℕ) (k : ℕ) : List (Fin 2) :=
  (List.finRange h).flatMap (fun i ↦ List.replicate (s i) 0 ++ List.replicate (t i.rev) 1) ++
    List.replicate k 0
/-- Definitional expansion of `doubleNestedWord`. -/
theorem doubleNestedWord_def {h : ℕ} (s t : Fin h → ℕ) (k : ℕ) :
    doubleNestedWord s t k = (List.finRange h).flatMap
      (fun i ↦ List.replicate (s i) 0 ++ List.replicate (t i.rev) 1) ++
        List.replicate k 0 := by rfl
private def doubleNestedBlocks {h : ℕ} (s t : Fin h → ℕ) (k : ℕ) : List (List (Fin 2)) :=
  (List.finRange h).map (fun i ↦ List.replicate (s i) 0 ++ List.replicate (t i.rev) 1) ++
    [List.replicate k 0]
private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] (h : ℕ) (f : Fin h → M) :
    ((List.finRange h).map f).sum = ∑ i : Fin h, f i := by
  rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
/-- Length of `doubleNestedWord s t k`: `(∑ i, s i) + (∑ j, t j) + k`. -/
theorem doubleNestedWord_length {h : ℕ} (s t : Fin h → ℕ) (k : ℕ) :
    (doubleNestedWord s t k).length = (∑ i : Fin h, s i) + (∑ j : Fin h, t j) + k := by
  rw [doubleNestedWord_def, List.length_append, List.length_replicate, List.length_flatMap]
  simp only [List.length_append, List.length_replicate, sum_map_finRange, Finset.sum_add_distrib]
  congr 1; congr 1; exact Fintype.sum_equiv Fin.revPerm _ t fun _ ↦ rfl
private lemma blockPos_lt_of_lt' {α : Type*} {L : List (List α)} {k₁ k₂ : Fin L.length}
    (hk : k₁ < k₂) (r₁ : Fin L[k₁.val].length) (r₂ : Fin L[k₂.val].length) :
    blockPos L k₁ r₁ < blockPos L k₂ r₂ := by
  change (blockPos L k₁ r₁).val < (blockPos L k₂ r₂).val; rw [blockPos_val, blockPos_val]
  have hsucc := blockOffset_succ k₁.isLt
  have hmono := blockOffset_mono (L := L) (show k₁.val + 1 ≤ k₂.val from hk)
  have hr1 := r₁.isLt; omega
private lemma blockPos_eq_iff' {α : Type*} {L : List (List α)} {k₁ k₂ : Fin L.length}
    {r₁ : Fin L[k₁.val].length} {r₂ : Fin L[k₂.val].length} :
    blockPos L k₁ r₁ = blockPos L k₂ r₂ ↔ k₁ = k₂ ∧ r₁.val = r₂.val := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ Fin.ext (by subst h1; rw [blockPos_val, blockPos_val, h2])⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (Fin.ne_of_lt (blockPos_lt_of_lt' hlt r₁ r₂))
  · have hval := congrArg Fin.val heq
    rw [blockPos_val, blockPos_val] at hval; exact ⟨rfl, by omega⟩
  · exact absurd heq.symm (Fin.ne_of_lt (blockPos_lt_of_lt' hgt r₂ r₁))
private def lyndonGraphCastOfEq {α : Type*} [LT α] {l₁ l₂ : List α} (h : l₁ = l₂) :
    lyndonGraph l₁ ≃g lyndonGraph l₂ where
  toEquiv := (Fin.castOrderIso (congrArg List.length h)).toEquiv
  map_rel_iff' := by subst h; intro _ _; rfl
/-- Explicit graph isomorphism between `doubleNestedGraph s t ⊕g (⊥ : SimpleGraph (Fin k))` and
`lyndonGraph (doubleNestedWord s t k)`. -/
noncomputable def doubleNestedSumBotIsoLyndonGraph {h : ℕ} (s t : Fin h → ℕ) (k : ℕ) :
    doubleNestedGraph s t ⊕g (⊥ : SimpleGraph (Fin k)) ≃g
      lyndonGraph (doubleNestedWord s t k) := by
  let B := doubleNestedBlocks s t k
  have hBflat : B.flatten = doubleNestedWord s t k := by
    simp [B, doubleNestedBlocks, doubleNestedWord_def, List.flatMap_def]
  have hBlen : B.length = h + 1 := by simp [B, doubleNestedBlocks]
  have hB_lt (i : Fin h) : B[i.val]'(hBlen ▸ Nat.lt_succ_of_lt i.isLt) =
      List.replicate (s i) 0 ++ List.replicate (t i.rev) 1 := by
    simp [B, doubleNestedBlocks, List.getElem_append_left, i.isLt]
  have hB_last : B[h]'(hBlen ▸ Nat.lt_succ_self h) = List.replicate k 0 := by
    simp [B, doubleNestedBlocks, List.getElem_append_right]
  let idxL (i : Fin h) : Fin B.length := ⟨i.val, hBlen ▸ Nat.lt_succ_of_lt i.isLt⟩
  let idxK : Fin B.length := ⟨h, hBlen ▸ Nat.lt_succ_self h⟩
  have h_inl_lt (i : Fin h) (a : Fin (s i)) : a.val < B[(idxL i).val].length := by
    rw [hB_lt i, List.length_append, List.length_replicate]; exact Nat.lt_add_right _ a.isLt
  have h_inr_lt (j : Fin h) (b : Fin (t j)) : s j.rev + b.val < B[(idxL j.rev).val].length := by
    rw [hB_lt j.rev, List.length_append, List.length_replicate, List.length_replicate,
      Fin.rev_rev]; exact Nat.add_lt_add_left b.isLt _
  let posOf : DoubleNestedVert s t ⊕ Fin k → Fin B.flatten.length
    | .inl (.inl ⟨i, a⟩) => blockPos B (idxL i) ⟨a.val, h_inl_lt i a⟩
    | .inl (.inr ⟨j, b⟩) => blockPos B (idxL j.rev) ⟨s j.rev + b.val, h_inr_lt j b⟩
    | .inr c => blockPos B idxK ⟨c.val, by rw [hB_last]; simp [c.isLt]⟩
  have hval_inl (i : Fin h) (a : Fin (s i)) :
      B.flatten[(posOf (.inl (.inl ⟨i, a⟩))).val] = 0 := by
    dsimp only [posOf]; rw [blockPos_getElem]; simp only [hB_lt i, idxL]
    rw [List.getElem_append_left (by simp [a.isLt]), List.getElem_replicate]
  have hval_inr (j : Fin h) (b : Fin (t j)) :
      B.flatten[(posOf (.inl (.inr ⟨j, b⟩))).val] = 1 := by
    dsimp only [posOf]; rw [blockPos_getElem]; simp only [hB_lt j.rev, idxL]
    rw [List.getElem_append_right (by simp), List.getElem_replicate]
  have hval_k (c : Fin k) : B.flatten[(posOf (.inr c)).val] = 0 := by
    dsimp only [posOf]; rw [blockPos_getElem]; simp only [hB_last, idxK, List.getElem_replicate]
  have hinj : Function.Injective posOf := by
    intro x y hxy
    rcases x with (⟨i₁, a₁⟩ | ⟨j₁, b₁⟩) | c₁ <;> rcases y with (⟨i₂, a₂⟩ | ⟨j₂, b₂⟩) | c₂ <;>
      dsimp only [posOf] at hxy <;> obtain ⟨hk, hr⟩ := blockPos_eq_iff'.mp hxy <;>
      have hkv := congrArg Fin.val hk <;> dsimp only [idxL, idxK] at hkv hr
    · obtain rfl : i₁ = i₂ := Fin.ext hkv
      exact congrArg (Sum.inl ∘ Sum.inl) (Sigma.ext rfl (heq_of_eq (Fin.ext hr)))
    · obtain rfl : i₁ = j₂.rev := Fin.ext hkv; have := a₁.isLt; omega
    · have := i₁.isLt; omega
    · obtain rfl : i₂ = j₁.rev := Fin.ext hkv.symm; have := a₂.isLt; omega
    · obtain rfl : j₁ = j₂ := Fin.rev_injective (Fin.ext hkv)
      obtain rfl : b₁ = b₂ := Fin.ext (Nat.add_left_cancel hr); rfl
    · have := j₁.rev.isLt; omega
    · have := i₂.isLt; omega
    · have := j₂.rev.isLt; omega
    · exact congrArg Sum.inr (Fin.ext hr)
  have hcard :
      Fintype.card (DoubleNestedVert s t ⊕ Fin k) = Fintype.card (Fin B.flatten.length) := by
    rw [Fintype.card_sum, card_doubleNestedVert, Fintype.card_fin, Fintype.card_fin,
      hBflat, doubleNestedWord_length]
  let isoB : doubleNestedGraph s t ⊕g (⊥ : SimpleGraph (Fin k)) ≃g lyndonGraph B.flatten :=
    { toEquiv := Equiv.ofBijective posOf
        ((Fintype.bijective_iff_injective_and_card posOf).mpr ⟨hinj, hcard⟩)
      map_rel_iff' := fun {x y} ↦ ?_ }
  swap
  · rw [lyndonGraph_adj]
    have hlt_lr (i j : Fin h) (a : Fin (s i)) (b : Fin (t j)) :
        posOf (.inl (.inl ⟨i, a⟩)) < posOf (.inl (.inr ⟨j, b⟩)) ↔ i.val + j.val < h := by
      dsimp only [posOf]
      rcases lt_trichotomy (idxL i) (idxL j.rev) with hlt | heq | hgt
      · have h1 : i.val < h - (j.val + 1) := by simpa [idxL, Fin.lt_def, Fin.val_rev] using hlt
        exact iff_of_true (blockPos_lt_of_lt' hlt _ _) (by omega)
      · have h1 : (idxL i).val = (idxL j.rev).val := congrArg Fin.val heq
        obtain rfl : i = j.rev := Fin.ext h1
        have hpos : (blockPos B (idxL j.rev) ⟨a.val, h_inl_lt j.rev a⟩).val <
            (blockPos B (idxL j.rev) ⟨s j.rev + b.val, h_inr_lt j b⟩).val := by
          rw [blockPos_val, blockPos_val]; dsimp only; have := a.isLt; omega
        have hjv := j.isLt; exact iff_of_true hpos (by simp [Fin.val_rev]; omega)
      · have h1 : h - (j.val + 1) < i.val := by simpa [idxL, Fin.lt_def, Fin.val_rev] using hgt
        exact iff_of_false (not_lt_of_gt (blockPos_lt_of_lt' hgt _ _)) (by omega)
    rcases x with (⟨i₁, a₁⟩ | ⟨j₁, b₁⟩) | c₁ <;> rcases y with (⟨i₂, a₂⟩ | ⟨j₂, b₂⟩) | c₂
    · simp [hval_inl]
    · simp only [Equiv.ofBijective_apply, hval_inl, hval_inr, Fin.isValue,
        show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide,
        and_true, and_false, or_false, sum_adj_inl, doubleNestedGraph_adj_inl_inr]
      exact hlt_lr i₁ j₂ a₁ b₂
    · simp [hval_inl, hval_k]
    · simp only [Equiv.ofBijective_apply, hval_inr, hval_inl, Fin.isValue,
        show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide,
        and_true, and_false, false_or, sum_adj_inl, doubleNestedGraph_adj_inr_inl]
      exact hlt_lr i₂ j₁ a₂ b₁
    · simp [hval_inr]
    · have hlt_k : posOf (.inl (.inr ⟨j₁, b₁⟩)) < posOf (.inr c₂) :=
        blockPos_lt_of_lt' (by change j₁.rev.val < h; exact j₁.rev.isLt) _ _
      simp [hval_inr, hval_k, not_lt_of_gt hlt_k]
    · simp [hval_k, hval_inl]
    · have hlt_k : posOf (.inl (.inr ⟨j₂, b₂⟩)) < posOf (.inr c₁) :=
        blockPos_lt_of_lt' (by change j₂.rev.val < h; exact j₂.rev.isLt) _ _
      simp [hval_k, hval_inr, not_lt_of_gt hlt_k]
    · simp [hval_k]
  exact isoB.trans (lyndonGraphCastOfEq hBflat)
/-- **Repaired Main Theorem (binary characterization)**: a finite simple graph `G` is binary
Lyndon-word representable if and only if `G` is a chain graph (`{2K₂, C₃, C₅}`-free). -/
theorem isLyndonRepresentable_fin_two_iff_isChainGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsLyndonRepresentable (Fin 2) G ↔ G.IsChainGraph := by
  rw [isLyndonRepresentable_iff]; constructor
  · rintro ⟨w, ⟨e⟩⟩; exact e.isChainGraph_iff.mpr (isChainGraph_lyndonGraph_fin_two w)
  · intro hG
    rcases hG.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with
      ⟨_, ⟨eBot⟩⟩ | ⟨_, h, _, s, t, _, _, ⟨eSum⟩⟩
    · let k := {v : V | G.IsIsolated v}.ncard; let w0 : List (Fin 2) := List.replicate k 0
      let e0 : (⊥ : SimpleGraph (Fin k)) ≃g lyndonGraph w0 :=
        { toEquiv := (Fin.castOrderIso List.length_replicate.symm).toEquiv
          map_rel_iff' := fun {a b} ↦ by
            simp only [lyndonGraph_adj, RelIso.coe_fn_toEquiv, bot_adj, iff_false, not_or, not_and]
            exact ⟨fun _ ↦ by simp [w0], fun _ ↦ by simp [w0]⟩ }
      exact ⟨w0, ⟨eBot.trans e0⟩⟩
    · let k := {v : V | G.IsIsolated v}.ncard
      exact ⟨doubleNestedWord s t k, ⟨eSum.trans (doubleNestedSumBotIsoLyndonGraph s t k)⟩⟩
/-- **Repaired Main Theorem (Parikh binary characterization)**: a finite simple graph `G` is
Parikh-word representable over `2` letters if and only if `G` is a chain graph. -/
theorem isParikhRepresentable_two_iff_isChainGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsParikhRepresentable 2 G ↔ G.IsChainGraph :=
  (isParikhRepresentable_two_iff_isLyndonRepresentable G).trans
    (isLyndonRepresentable_fin_two_iff_isChainGraph G)
private lemma isChainGraph_induce_neighborSet_ternary (w : List (Fin 3)) (v : Fin w.length) :
    ((lyndonGraph w).induce ((lyndonGraph w).neighborSet v)).IsChainGraph := by
  let G := (lyndonGraph w).induce ((lyndonGraph w).neighborSet v)
  have hnbr (x : (lyndonGraph w).neighborSet v) :
      (x.1 < v ∧ w[x.1.val] < w[v.val]) ∨ (v < x.1 ∧ w[v.val] < w[x.1.val]) :=
    ((lyndonGraph_adj w v x.1).mp x.2).elim Or.inr Or.inl
  rcases (by have := w[v.val].isLt; omega : w[v.val] = 0 ∨ w[v.val] = 1 ∨ w[v.val] = 2) with
    hv0 | hv1 | hv2
  · refine isChainGraph_induce_subset_pair w (by decide : (1 : Fin 3) < 2) fun x hx ↦ ?_
    have h0v : w[v.val].val = 0 := congrArg Fin.val hv0
    rcases hnbr ⟨x, hx⟩ with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · have : w[x.val].val < w[v.val].val := hlt; omega
    · have hxv := w[x.val].isLt; have : w[v.val].val < w[x.val].val := hlt
      exact (by omega : w[x.val].val = 1 ∨ w[x.val].val = 2).imp Fin.ext Fin.ext
  · let U : Set ((lyndonGraph w).neighborSet v) := {x | w[x.1.val] = 0}
    let W : Set ((lyndonGraph w).neighborSet v) := {x | w[x.1.val] = 2}
    have h1v : w[v.val].val = 1 := congrArg Fin.val hv1
    have hx_split (x : (lyndonGraph w).neighborSet v) :
        (x.1 < v ∧ w[x.1.val] = 0) ∨ (v < x.1 ∧ w[x.1.val] = 2) := by
      rcases hnbr x with ⟨hlt, hw⟩ | ⟨hlt, hw⟩
      · have : w[x.1.val].val < w[v.val].val := hw; exact Or.inl ⟨hlt, Fin.ext (by omega)⟩
      · have hxv := w[x.1.val].isLt; have : w[v.val].val < w[x.1.val].val := hw
        exact Or.inr ⟨hlt, Fin.ext (by omega)⟩
    have hdisj : Disjoint U W := Set.disjoint_left.mpr fun x hxU hxW ↦
      absurd ((hxU : w[x.1.val] = 0).symm.trans hxW) (by decide)
    have huniv : U ∪ W = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U, W, Set.mem_ofPred_eq]
      exact (hx_split x).imp And.right And.right
    have hbip : G.IsBipartiteWith U W :=
      { disjoint := hdisj
        mem_of_adj := fun {x y} hxy ↦ by
          rw [induce_adj, lyndonGraph_adj] at hxy
          rcases hx_split x with ⟨_, hx0⟩ | ⟨_, hx2⟩ <;> rcases hx_split y with ⟨_, hy0⟩ | ⟨_, hy2⟩
          · exfalso; rcases hxy with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
              (rw [hx0, hy0] at hlt; exact lt_irrefl _ hlt)
          · exact Or.inl ⟨hx0, hy2⟩
          · exact Or.inr ⟨hx2, hy0⟩
          · exfalso; rcases hxy with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
              (rw [hx2, hy2] at hlt; exact lt_irrefl _ hlt) }
    refine isChainGraph_iff_exists_isNestedBipartition.mpr
      ⟨U, W, isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦ Or.inl fun y hy ↦ ?_⟩
    have hyW : y ∈ W := hbip.mem_of_mem_adj hu₁ hy
    have hvy : v < y.1 := (hx_split y).elim
      (fun h ↦ absurd ((hyW : w[y.1.val] = 2).symm.trans h.2) (by decide)) And.left
    have hu₂lt : u₂.1 < v := (hx_split u₂).elim And.left
      fun h ↦ absurd ((hu₂ : w[u₂.1.val] = 0).symm.trans h.2) (by decide)
    change G.Adj u₂ y; rw [induce_adj, lyndonGraph_adj]
    refine Or.inl ⟨lt_trans hu₂lt hvy, ?_⟩
    rw [(hu₂ : w[u₂.1.val] = 0), (hyW : w[y.1.val] = 2)]; decide
  · refine isChainGraph_induce_subset_pair w (by decide : (0 : Fin 3) < 1) fun x hx ↦ ?_
    have h2v : w[v.val].val = 2 := congrArg Fin.val hv2
    rcases hnbr ⟨x, hx⟩ with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · have : w[x.val].val < w[v.val].val := hlt
      exact (by omega : w[x.val].val = 0 ∨ w[x.val].val = 1).imp Fin.ext Fin.ext
    · have hxv := w[x.val].isLt; have : w[v.val].val < w[x.val].val := hlt; omega
/-- **Neighborhood chain-graph theorem**: in any ternary Lyndon-word representable graph, every
vertex neighborhood induces a chain graph. -/
theorem ternary_lyndon_neighborSet_isChainGraph {V : Type*} {G : SimpleGraph V}
    (hG : IsLyndonRepresentable (Fin 3) G) (v : V) :
    (G.induce (G.neighborSet v)).IsChainGraph := by
  rw [isLyndonRepresentable_iff] at hG; rcases hG with ⟨w, ⟨e⟩⟩
  let iso : G.induce (G.neighborSet v) ≃g
      (lyndonGraph w).induce ((lyndonGraph w).neighborSet (e v)) :=
    { toEquiv := e.mapNeighborSet v, map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
  exact iso.isChainGraph_iff.mpr (isChainGraph_induce_neighborSet_ternary w (e v))
/-- **Necessary structural conditions over `Fin 3`**: every ternary Lyndon-word representable
graph is `3`-colorable, has at most `2` nontrivial connected components, admits a tripartition
`(A, B, C)` whose pairwise unions induce chain graphs, and has chain-graph vertex neighborhoods. -/
theorem ternary_lyndon_necessary_structure {V : Type*} {G : SimpleGraph V}
    (hG : IsLyndonRepresentable (Fin 3) G) :
    G.Colorable 3 ∧ Nat.card {c : G.ConnectedComponent // c.supp.Nontrivial} ≤ 2 ∧
      (∃ A B C : Set V, G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        (G.induce (A ∪ B)).IsChainGraph ∧ (G.induce (A ∪ C)).IsChainGraph ∧
        (G.induce (B ∪ C)).IsChainGraph) ∧
      (∀ v : V, (G.induce (G.neighborSet v)).IsChainGraph) := by
  refine ⟨isLyndonRepresentable_ternary_colorable hG,
    not_lt.mp fun hlt ↦ not_isLyndonRepresentable_ternary_of_three_nontrivial_components hlt hG,
    ?_, ternary_lyndon_neighborSet_isChainGraph hG⟩
  rw [isLyndonRepresentable_iff] at hG; rcases hG with ⟨w, ⟨e⟩⟩
  let A₀ : Set (Fin w.length) := {i | w[i.val] = 0}
  let B₀ : Set (Fin w.length) := {j | w[j.val] = 1}
  let C₀ : Set (Fin w.length) := {k | w[k.val] = 2}
  obtain ⟨hIA₀, hIB₀, hIC₀, hAB₀, hAC₀, hBC₀, huniv₀⟩ := ternary_lyndon_tripartition w
  have indep_pre {S : Set (Fin w.length)} (hS : (lyndonGraph w).IsIndepSet S) :
      G.IsIndepSet (e ⁻¹' S) := fun x hx y hy hne hadj ↦
    hS hx hy (e.injective.ne hne) (e.map_adj_iff.mpr hadj)
  have iso_union (S₀ T₀ : Set (Fin w.length)) :
      G.induce (e ⁻¹' S₀ ∪ e ⁻¹' T₀) ≃g (lyndonGraph w).induce (S₀ ∪ T₀) :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        y.2.elim (fun h ↦ .inl (by simp [h])) (fun h ↦ .inr (by simp [h]))⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {_ _} ↦ e.map_adj_iff }
  refine ⟨e ⁻¹' A₀, e ⁻¹' B₀, e ⁻¹' C₀, indep_pre hIA₀, indep_pre hIB₀, indep_pre hIC₀,
    hAB₀.preimage e, hAC₀.preimage e, hBC₀.preimage e, ?_,
    (iso_union A₀ B₀).isChainGraph_iff.mpr
      (isChainGraph_induce_pair w (by decide : (0 : Fin 3) < 1)),
    (iso_union A₀ C₀).isChainGraph_iff.mpr
      (isChainGraph_induce_pair w (by decide : (0 : Fin 3) < 2)),
    (iso_union B₀ C₀).isChainGraph_iff.mpr
      (isChainGraph_induce_pair w (by decide : (1 : Fin 3) < 2))⟩
  ext v; have hv := Set.ext_iff.mp huniv₀ (e v); simpa [A₀, B₀, C₀] using hv
/-- `windmillCounterexample` is not ternary Lyndon-word representable, because the neighborhood of
hub `5` contains an induced `2K₂` on `{1, 2, 3, 4}`. -/
theorem not_isLyndonRepresentable_windmillCounterexample :
    ¬ IsLyndonRepresentable (Fin 3) windmillCounterexample := fun hG ↦
  (ternary_lyndon_neighborSet_isChainGraph hG 5).isEmpty_twoK2Graph_embedding.false <|
    twoK2GraphEmbedding (v₀ := ⟨1, by decide⟩) (v₁ := ⟨2, by decide⟩)
      (v₂ := ⟨3, by decide⟩) (v₃ := ⟨4, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
/-- **Backward (`←`) counterexample**: `windmillCounterexample` is connected, `3`-colorable,
chordal and `(6, 3)`-chordal, and has adjacent vertices `0, 5` with degree sum `6`, yet is not
ternary Lyndon-word representable. -/
theorem mainTheorem_backward_counterexample_windmill :
    windmillCounterexample.Connected ∧ windmillCounterexample.Colorable 3 ∧
      windmillCounterexample.IsChordal ∧ IsRSChordal windmillCounterexample 6 3 ∧
      windmillCounterexample.Adj 0 5 ∧
      windmillCounterexample.degree 0 + windmillCounterexample.degree 5 = 6 ∧
      ¬ IsLyndonRepresentable (Fin 3) windmillCounterexample :=
  ⟨windmillCounterexample_connected, windmillCounterexample_colorable_three,
    windmillCounterexample_isChordal, windmillCounterexample_isRSChordal,
    windmillCounterexample_deg_sum.1, windmillCounterexample_deg_sum.2,
    not_isLyndonRepresentable_windmillCounterexample⟩
/-- Explicit universal disproof of the claimed `(6, 3)`-chordal characterization of ternary
Lyndon-word representable graphs under all standing hypotheses (`3 ≤ N`, connected, `3`-colorable,
and not `2`-colorable). -/
theorem not_mainTheorem_ternary_characterization :
    ¬ ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      3 ≤ N → G.Connected → G.Colorable 3 → ¬ G.Colorable 2 →
      (IsLyndonRepresentable (Fin 3) G ↔
        IsRSChordal G 6 3 ∧
        ∃ u v : Fin N, G.Adj u v ∧ G.degree u + G.degree v = N) := by
  intro h
  obtain ⟨hconn, hcol3, _, hrs, hadj, hdeg, hnot⟩ := mainTheorem_backward_counterexample_windmill
  have hiff := h 6 windmillCounterexample (by decide) hconn hcol3
    windmillCounterexample_not_colorable_two
  exact hnot (hiff.mpr ⟨hrs, 0, 5, hadj, hdeg⟩)
/-- Unconditional standing-hypothesis non-vacuity witness: `lyndonGraph exampleWordAbccab` on `6`
vertices uses all `3` ternary letters and satisfies connectedness, `3`-colorability,
non-`2`-colorability, ternary Lyndon-word representability, `(6, 3)`-chordality, and the adjacent
degree-sum `N` condition simultaneously. -/
theorem mainTheorem_standing_hypotheses_nonvacuous :
    let G := lyndonGraph exampleWordAbccab
    3 ≤ exampleWordAbccab.length ∧ (∀ a : Fin 3, a ∈ exampleWordAbccab) ∧
      G.Connected ∧ G.Colorable 3 ∧ ¬ G.Colorable 2 ∧
      IsLyndonRepresentable (Fin 3) G ∧ IsRSChordal G 6 3 ∧
      ∃ u v : Fin exampleWordAbccab.length,
        G.Adj u v ∧ G.degree u + G.degree v = exampleWordAbccab.length := by
  intro G
  let c : Fin 6 → Fin exampleWordAbccab.length := fun i ↦ i.cast exampleWordAbccab_length.symm
  have hadj_iff (i j : Fin 6) : G.Adj (c i) (c j) ↔
      ({i, j} : Finset (Fin 6)) ∈
        ({ {0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3}, {4, 5} } :
          Finset (Finset (Fin 6))) :=
    lyndonGraph_exampleWordAbccab_adj_iff i j
  have h01 : G.Adj (c 0) (c 1) := (hadj_iff 0 1).mpr (by decide)
  have h02 : G.Adj (c 0) (c 2) := (hadj_iff 0 2).mpr (by decide)
  have h03 : G.Adj (c 0) (c 3) := (hadj_iff 0 3).mpr (by decide)
  have h05 : G.Adj (c 0) (c 5) := (hadj_iff 0 5).mpr (by decide)
  have h12 : G.Adj (c 1) (c 2) := (hadj_iff 1 2).mpr (by decide)
  have h54 : G.Adj (c 5) (c 4) := (hadj_iff 5 4).mpr (by decide)
  have hlen3 : 3 ≤ exampleWordAbccab.length := by rw [exampleWordAbccab_length]; decide
  have hall : ∀ a : Fin 3, a ∈ exampleWordAbccab := by
    have hw01 : exampleWordAbccab[(c 0).val] < exampleWordAbccab[(c 1).val] :=
      (lyndonGraph_adj_of_lt (show c 0 < c 1 from Nat.zero_lt_one)).mp h01
    have hw12 : exampleWordAbccab[(c 1).val] < exampleWordAbccab[(c 2).val] :=
      (lyndonGraph_adj_of_lt (show c 1 < c 2 from Nat.lt_succ_self 1)).mp h12
    have h0lt : exampleWordAbccab[(c 0).val].val < exampleWordAbccab[(c 1).val].val := hw01
    have h1lt : exampleWordAbccab[(c 1).val].val < exampleWordAbccab[(c 2).val].val := hw12
    have h2lt : exampleWordAbccab[(c 2).val].val < 3 := exampleWordAbccab[(c 2).val].isLt
    have h0eq : exampleWordAbccab[(c 0).val] = 0 := Fin.ext (by omega)
    have h1eq : exampleWordAbccab[(c 1).val] = 1 := Fin.ext (by omega)
    have h2eq : exampleWordAbccab[(c 2).val] = 2 := Fin.ext (by omega)
    intro a; fin_cases a
    · change (0 : Fin 3) ∈ exampleWordAbccab; rw [← h0eq]; exact List.getElem_mem (c 0).isLt
    · change (1 : Fin 3) ∈ exampleWordAbccab; rw [← h1eq]; exact List.getElem_mem (c 1).isLt
    · change (2 : Fin 3) ∈ exampleWordAbccab; rw [← h2eq]; exact List.getElem_mem (c 2).isLt
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨c 0, fun v ↦ ?_⟩
    have hv : v = c (v.cast exampleWordAbccab_length) := by ext; rfl
    rw [hv]; generalize v.cast exampleWordAbccab_length = i
    fin_cases i
    exacts [Reachable.refl _, h01.reachable, h02.reachable, h03.reachable,
      h05.reachable.trans h54.reachable, h05.reachable]
  have hnot2 : ¬ G.Colorable 2 := by
    rintro ⟨col⟩
    have hc01 : (col (c 0)).val ≠ (col (c 1)).val := Fin.val_ne_of_ne (col.valid h01)
    have hc02 : (col (c 0)).val ≠ (col (c 2)).val := Fin.val_ne_of_ne (col.valid h02)
    have hc12 : (col (c 1)).val ≠ (col (c 2)).val := Fin.val_ne_of_ne (col.valid h12)
    have h0 := (col (c 0)).isLt; have h1 := (col (c 1)).isLt; have h2 := (col (c 2)).isLt
    omega
  have hrs : IsRSChordal G 6 3 := by
    rw [isRSChordal_iff]
    intro u p hp hplen
    exfalso
    have h4_only : ∀ y : Fin exampleWordAbccab.length, G.Adj (c 4) y → y = c 5 := by
      intro y hy
      have hy_eq : y = c (y.cast exampleWordAbccab_length) := by ext; rfl
      rw [hy_eq] at hy ⊢; generalize y.cast exampleWordAbccab_length = j at hy ⊢
      rw [hadj_iff] at hy
      fin_cases j <;> first | rfl | exact absurd hy (by decide)
    have hne {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i ≠ j) :
        p.getVert i ≠ p.getVert j :=
      fun h ↦ hij (hp.getVert_injOn' (by simp; omega) (by simp; omega) h)
    let f : Fin p.length → Fin exampleWordAbccab.length := fun k ↦ p.getVert k.val
    have hfinj : Function.Injective f := fun i j hij ↦
      Fin.ext (hp.getVert_injOn' (by simp; omega) (by simp; omega) hij)
    have hplen_le : p.length ≤ 6 := by
      have hle := Fintype.card_le_of_injective f hfinj
      simpa [Fintype.card_fin, exampleWordAbccab_length] using hle
    have hplen_eq : p.length = 6 := by omega
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by simp [Fintype.card_fin, exampleWordAbccab_length, hplen_eq]⟩
    obtain ⟨k, hk⟩ := hfbij.2 (c 4)
    have hadj_succ : G.Adj (c 4) (p.getVert (k.val + 1)) := by
      simpa [f, hk] using p.adj_getVert_succ k.isLt
    by_cases hk0 : k.val = 0
    · have hadj_prev : G.Adj (c 4) (p.getVert (p.length - 1)) := by
        have hp0 : p.getVert 0 = c 4 := by simpa [f, hk0] using hk
        have hpen : G.Adj (p.getVert 0) (p.getVert (p.length - 1)) := by
          simpa using (p.adj_penultimate hp.not_nil).symm
        exact hp0 ▸ hpen
      have h1 : p.getVert 1 = c 5 := h4_only _ (by simpa [hk0] using hadj_succ)
      have h2 : p.getVert (p.length - 1) = c 5 := h4_only _ hadj_prev
      exact hne (by omega) (by omega) (by omega) (h1.trans h2.symm)
    · have hadj_prev : G.Adj (c 4) (p.getVert (k.val - 1)) := by
        have hstep := p.adj_getVert_succ (show k.val - 1 < p.length by omega)
        have hidx : k.val - 1 + 1 = k.val := by omega
        rw [hidx] at hstep
        exact (show p.getVert k.val = c 4 from hk) ▸ hstep.symm
      have h1 : p.getVert (k.val - 1) = c 5 := h4_only _ hadj_prev
      have h2 : p.getVert (k.val + 1) = c 5 := h4_only _ hadj_succ
      by_cases hklast : k.val + 1 = p.length
      · have h2' : p.getVert 0 = c 5 := by simpa [hklast] using h2
        exact hne (by omega) (by omega) (by omega) (h1.trans h2'.symm)
      · exact hne (by omega) (by omega) (by omega) (h1.trans h2.symm)
  obtain ⟨hd0, _, _, hd3, _, _⟩ := degrees_lyndonGraph_exampleWordAbccab
  exact ⟨hlen3, hall, hconn,
    isLyndonRepresentable_ternary_colorable (isLyndonRepresentable_lyndonGraph exampleWordAbccab),
    hnot2, isLyndonRepresentable_lyndonGraph exampleWordAbccab, hrs,
    ⟨c 0, c 3, h03, by rw [hd0, hd3, exampleWordAbccab_length]⟩⟩

end BinaryCharacterization

/-! ### 5. Two-Factor Concatenation Counterexamples and Repairs -/

section Lemma4

/-- Singleton counterexample over `Fin 2`: `[0] < [1]` are Lyndon words, yet `lyndonGraph [1, 0]`
is edgeless on `2` vertices and hence disconnected. -/
theorem lemma4_strict_counterexample_singletons :
    let l_r : List (Fin 2) := [0]
    let l_s : List (Fin 2) := [1]
    List.IsLyndon l_r ∧ List.IsLyndon l_s ∧ l_r < l_s ∧ ¬ (lyndonGraph (l_s ++ l_r)).Connected := by
  intro l_r l_s; refine ⟨by decide, by decide, by decide, fun hconn ↦ ?_⟩
  let w : List (Fin 2) := [1, 0]; have hconn' : (lyndonGraph w).Connected := hconn
  exact hconn'.preconnected.not_isIsolated (0 : Fin 2) fun j hadj ↦ by
    fin_cases j <;> revert hadj <;> decide
/-- Non-singleton ternary counterexample: `[0, 1] < [1, 2]` are Lyndon words, yet
`lyndonGraph ([1, 2] ++ [0, 1])` has `2` connected components (`bcab`) and is disconnected. -/
theorem lemma4_strict_counterexample_ternary :
    let l_r : List (Fin 3) := [0, 1]
    let l_s : List (Fin 3) := [1, 2]
    List.IsLyndon l_r ∧ List.IsLyndon l_s ∧ l_r < l_s ∧ ¬ (lyndonGraph (l_s ++ l_r)).Connected := by
  intro l_r l_s; refine ⟨by decide, by decide, by decide, fun hconn ↦ ?_⟩
  have hadj_part : ∀ x y : Fin 4, (lyndonGraph (l_s ++ l_r)).Adj x y → (x.val < 2 ↔ y.val < 2) :=
    fun x y h ↦ by fin_cases x <;> fin_cases y <;> revert h <;> decide
  have hreach_part : ∀ {x y : Fin 4}, (lyndonGraph (l_s ++ l_r)).Reachable x y →
      (x.val < 2 ↔ y.val < 2) := by
    rintro x y ⟨p⟩; induction p with | nil => rfl | cons h _ ih => exact (hadj_part _ _ h).trans ih
  exact absurd ((hreach_part (hconn (0 : Fin 4) (2 : Fin 4))).mp (by decide)) (by decide)
/-- Equality-case counterexample: `[0] ≤ [0]` is Lyndon, yet `lyndonGraph ([0] ++ [0])` is edgeless
on `2` vertices and disconnected. -/
theorem lemma4_eq_counterexample :
    let l : List (Fin 2) := [0]
    List.IsLyndon l ∧ l ≤ l ∧ ¬ (lyndonGraph (l ++ l)).Connected := by
  intro l; refine ⟨by decide, le_rfl, fun hconn ↦ ?_⟩
  let w : List (Fin 2) := [0, 0]; have hconn' : (lyndonGraph w).Connected := hconn
  exact hconn'.preconnected.not_isIsolated (0 : Fin 2) fun j hadj ↦ by
    fin_cases j <;> revert hadj <;> decide
/-- Explicit universal disproof of the descending Lyndon concatenation connectedness claim over
`Fin 3` under all standing hypotheses (`l_r` and `l_s` Lyndon with `l_r ≤ l_s`). -/
theorem not_lemma4_descending_concat :
    ¬ ∀ l_r l_s : List (Fin 3),
      List.IsLyndon l_r → List.IsLyndon l_s → l_r ≤ l_s →
      (lyndonGraph (l_s ++ l_r)).Connected := by
  intro h
  obtain ⟨hr, hs, hlt, hnc⟩ := lemma4_strict_counterexample_ternary
  exact hnc (h [0, 1] [1, 2] hr hs (le_of_lt hlt))
/-- Standing-hypothesis non-vacuity witness for Lemma 4: `l_r = l_s = [0, 1]` are Lyndon words
with `l_r ≤ l_s` whose concatenation `lyndonGraph (l_s ++ l_r)` is connected. -/
theorem lemma4_standing_hypotheses_nonvacuous :
    let l_r : List (Fin 3) := [0, 1]
    let l_s : List (Fin 3) := [0, 1]
    List.IsLyndon l_r ∧ List.IsLyndon l_s ∧ l_r ≤ l_s ∧
      (lyndonGraph (l_s ++ l_r)).Connected := by
  intro l_r l_s
  refine ⟨by decide, by decide, le_rfl, ?_⟩
  let w : List (Fin 3) := [0, 1, 0, 1]
  change (lyndonGraph w).Connected
  rw [connected_iff_exists_forall_reachable]; refine ⟨(0 : Fin 4), fun v ↦ ?_⟩
  have h03 : (lyndonGraph w).Reachable 0 3 := (by decide : (lyndonGraph w).Adj 0 3).reachable
  fin_cases v
  exacts [Reachable.refl 0, (by decide : (lyndonGraph w).Adj 0 1).reachable,
    h03.trans (by decide : (lyndonGraph w).Adj 3 2).reachable, h03]
/-- **Connectedness of increasing Lyndon concatenation**: placing the smaller Lyndon word first
(`l_r < l_s`) yields a Lyndon word `l_r ++ l_s`, whose Lyndon graph `lyndonGraph (l_r ++ l_s)` is
connected. -/
theorem lyndonGraph_append_connected_of_lt {α : Type*} [LinearOrder α]
    {l_r l_s : List α} (hr : List.IsLyndon l_r) (hs : List.IsLyndon l_s) (hlt : l_r < l_s) :
    (lyndonGraph (l_r ++ l_s)).Connected :=
  lyndonGraph_connected_of_isLyndon (List.isLyndon_append_of_lt hr hs hlt)
/-- **Connectedness of Lyndon self-concatenation**: if `l` is a Lyndon word of length at least `2`,
then `lyndonGraph (l ++ l)` is connected. -/
theorem lyndonGraph_self_append_connected {α : Type*} [LinearOrder α]
    {l : List α} (hl : List.IsLyndon l) (hlen : 2 ≤ l.length) :
    (lyndonGraph (l ++ l)).Connected := by
  let L : List (List α) := [l, l]
  have hly : ∀ x ∈ L, List.IsLyndon x := by
    intro x hx; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hl
  have hflat : L.flatten = l ++ l := by simp [L]
  have : Nontrivial (Fin l.length) := Fin.nontrivial_iff_two_le.mpr hlen
  let v0 : Fin l.length := ⟨0, by omega⟩
  have hnotIso : ¬ (lyndonGraph l).IsIsolated v0 :=
    (lyndonGraph_connected_of_isLyndon hl).preconnected.not_isIsolated v0
  rw [SimpleGraph.IsIsolated] at hnotIso; push Not at hnotIso; obtain ⟨j, hj⟩ := hnotIso
  have hlt_j : l[0]'(by omega) < l[j.val] :=
    (lyndonGraph_adj_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hj.ne (Fin.ext h0).symm)).mp hj
  let k0 : Fin L.length := ⟨0, by simp [L]⟩; let k1 : Fin L.length := ⟨1, by simp [L]⟩
  let p0 : Fin (l ++ l).length := (blockPos L k0 v0).cast (congrArg List.length hflat)
  let p1 : Fin (l ++ l).length := (blockPos L k1 j).cast (congrArg List.length hflat)
  have hbridge : (lyndonGraph (l ++ l)).Adj p0 p1 := by
    have hlt_pos : p0 < p1 :=
      blockPos_lt_of_lt' (L := L) (k₁ := k0) (k₂ := k1)
        (show k0.val < k1.val from Nat.zero_lt_one) v0 j
    rw [lyndonGraph_adj_of_lt hlt_pos]
    have hget0 : (l ++ l)[p0.val] = l[0]'(by omega) := by
      simpa [p0, hflat, k0, L, v0] using blockPos_getElem L k0 v0
    have hget1 : (l ++ l)[p1.val] = l[j.val] := by
      simpa [p1, hflat, k1, L] using blockPos_getElem L k1 j
    rw [hget0, hget1]; exact hlt_j
  rw [connected_iff_exists_forall_reachable]; refine ⟨p0, fun x ↦ ?_⟩
  obtain ⟨k, r, hr⟩ := exists_blockPos_eq L (x.cast (congrArg List.length hflat).symm)
  rw [show x = (blockPos L k r).cast (congrArg List.length hflat) from
    Fin.ext (congrArg Fin.val hr).symm]
  rcases (by have := k.isLt; simp [L] at this; omega : k.val = 0 ∨ k.val = 1) with hk0 | hk1
  · obtain rfl : k = k0 := Fin.ext hk0; exact blockReachable hly hflat k0 v0 r
  · obtain rfl : k = k1 := Fin.ext hk1
    exact hbridge.reachable.trans (blockReachable hly hflat k1 j r)

end Lemma4

end Papers.arxiv_2205_13752
