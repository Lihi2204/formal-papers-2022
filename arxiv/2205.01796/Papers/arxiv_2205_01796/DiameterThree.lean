module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DiameterThreeFin6
public import Papers.arxiv_2205_01796.DiameterThreeSmall

import Mathlib.Tactic.FinCases

/-!
# Diameter-3 Seven-Edge Extension and Lemma 4.5

This module formalizes the seven-edge extension analysis and Lemma 4.5 (`\ref{Lemma: diam=3}`) of
Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), built on canonical
`SimpleGraph` carriers under standard Lean axioms (while re-exporting `diam3SixEdgesH`,
`diam3SixEdgesJ`, `diam_three_six_edges_classification`, and `diam_three_le_six_edges_dichotomy`
from `DiameterThreeFin6` and `DiameterThreeSmall`):

1. **Extension lemmas and subgraph step**: `useful_diam3SixEdgesB`, `useful_diam3SixEdgesC`,
   `useful_diam3SixEdgesD`, `exists_connected_subgraph_add_edge`, and `broom4_extension`.
2. **Lemma 4.5 (`\ref{Lemma: diam=3}`)**: `diam_three_seven_edges_infinite_or_broom` (every finite
   diameter-`3` graph with at least `7` edges either satisfies `d(G) = ⊤` and accumulates
   `cycleGraph 5` or `netGraph`, or is isomorphic to `broomGraph n` for some `n ≥ 5`) and
   `diam_three_infinite_accumulates`.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 4.3):
  - Figure `\ref{fig:exception_family}` & Lemma `\ref{Lemma: diam=3}`:
    `diam_three_seven_edges_infinite_or_broom`, `diam_three_infinite_accumulates`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

/-! ### 1. Extension Lemmas for `(a)`–`(d)` and Connected Subgraph Extraction -/

section ExtensionLemmas

private local instance instDecidableRelK23' :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun a b ↦
  inferInstanceAs (Decidable (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft))

private def addEdge {m : ℕ} (K : SimpleGraph (Fin m)) (i j : Fin m) : SimpleGraph (Fin m) where
  Adj u v := K.Adj u v ∨ (i ≠ j ∧ s(u, v) = s(i, j))
  symm := ⟨fun _ _ h ↦ h.elim (fun hk ↦ Or.inl hk.symm)
    (fun ⟨hne, hs⟩ ↦ Or.inr ⟨hne, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (K.loopless.irrefl u)
    (fun ⟨hne, hs⟩ ↦ hne (Sym2.mk_isDiag_iff.mp (hs ▸ Sym2.mk_isDiag_iff.mpr rfl)))⟩

private local instance instDecidableRelAddEdge {m : ℕ} (K : SimpleGraph (Fin m))
    [DecidableRel K.Adj] (i j : Fin m) : DecidableRel (addEdge K i j).Adj := fun u v ↦
  inferInstanceAs (Decidable (K.Adj u v ∨ (i ≠ j ∧ s(u, v) = s(i, j))))

private lemma addEdge_comm {m : ℕ} (K : SimpleGraph (Fin m)) (i j : Fin m) :
    addEdge K i j = addEdge K j i := by ext u v; simp [addEdge, Sym2.eq_swap, ne_comm]

private lemma isContained_addEdge_of_adj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {K : SimpleGraph (Fin m)} (ι : Fin m ↪ V) (hK : ∀ a b : Fin m, K.Adj a b → G.Adj (ι a) (ι b))
    {i j : Fin m} (hij : i ≠ j) (hadj : G.Adj (ι i) (ι j)) : addEdge K i j ⊑ G := by
  refine ⟨⟨⟨ι, fun {a b} hab ↦ ?_⟩, ι.injective⟩⟩
  rcases hab with hk | ⟨_, hs⟩
  · exact hK a b hk
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]

private lemma isSnipped_addEdge_of_pendant {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {K : SimpleGraph (Fin m)} (ι : Fin m ↪ V) (hK : ∀ a b : Fin m, K.Adj a b → G.Adj (ι a) (ι b))
    {i j : Fin m} (hij : i ≠ j) {w : V} (hw : w ∉ Set.range ι) (hadj : G.Adj (ι i) w) :
    IsSnippedSubgraph (addEdge K i j) G := by
  classical
  let R : V → V → Prop := fun x y ↦
    (∃ a b : Fin m, x = ι a ∧ y = ι b ∧ K.Adj a b) ∨ s(x, y) = s(ι i, w)
  let tag : V → Fin m := fun v ↦ if hv : v ∈ Set.range ι then hv.choose else j
  have htag_iota : ∀ k : Fin m, tag (ι k) = k := fun k ↦ by
    have hv : ι k ∈ Set.range ι := ⟨k, rfl⟩
    simp only [tag, hv, ↓reduceDIte]; exact ι.injective hv.choose_spec
  have htag_w : tag w = j := dite_eq_right_iff.mpr fun h ↦ (hw h).elim
  refine isSnippedSubgraph_of_rel_tag R ?_ tag (fun k ↦ ⟨ι k, htag_iota k⟩) ?_ ?_
  · rintro x y (⟨a, b, rfl, rfl, hab⟩ | hs)
    · exact hK a b hab
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  · rintro x y (⟨a, b, rfl, rfl, hab⟩ | hs)
    · rw [htag_iota a, htag_iota b]; exact Or.inl hab
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [htag_iota i, htag_w] <;> [exact Or.inr ⟨hij, rfl⟩; exact Or.inr ⟨hij, Sym2.eq_swap⟩]
  · rintro a b (hab | ⟨_, hs⟩)
    · exact ⟨ι a, ι b, Or.inl ⟨a, b, rfl, rfl, hab⟩, htag_iota a, htag_iota b⟩
    · rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        [exact ⟨ι i, w, Or.inr rfl, ha ▸ htag_iota i, hb ▸ htag_w⟩;
         exact ⟨w, ι i, Or.inr Sym2.eq_swap, ha ▸ htag_w, hb ▸ htag_iota i⟩]

private def IsUsefulAcc {W : Type*} (H : SimpleGraph W) : Prop :=
  IsSnippedSubgraph (cycleGraph 5) H ∨ IsSnippedSubgraph (pathGraph 6) H ∨
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) H ∨
    IsSnippedSubgraph bugGraph H ∨ IsSnippedSubgraph stickmanGraph H ∨
    IsSnippedSubgraph graphIV H ∨ IsSnippedSubgraph graphVIII H

private lemma uC5 : IsUsefulAcc (cycleGraph 5) := Or.inl (IsSnippedSubgraph.refl _)
private lemma uP6 : IsUsefulAcc (pathGraph 6) := Or.inr <| Or.inl (IsSnippedSubgraph.refl _)
private lemma uBug : IsUsefulAcc bugGraph :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl (IsSnippedSubgraph.refl _)
private lemma uStick : IsUsefulAcc stickmanGraph :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (IsSnippedSubgraph.refl _)
private lemma uG4 : IsUsefulAcc graphIV :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (IsSnippedSubgraph.refl _)
private lemma uG8 : IsUsefulAcc graphVIII :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (IsSnippedSubgraph.refl _)

private lemma inf_acc_of_isUsefulAcc {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hHG : IsSnippedSubgraph H G) (hH : IsUsefulAcc H) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  rcases hH with h | h | h | h | h | h | h
  · exact infinite_and_accumulates_of_isSnipped_cycleFive (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_pathGraph6 (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_k23 (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_bugGraph (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_stickmanGraph (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_graphIV (h.trans hHG)
  · exact infinite_and_accumulates_of_isSnipped_graphVIII (h.trans hHG)

private lemma isUsefulAcc_of_isContained {W₁ W₂ : Type*} {K : SimpleGraph W₁}
    {H : SimpleGraph W₂} (hK : IsUsefulAcc K) (h : K ⊑ H) : IsUsefulAcc H := by
  rcases hK with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    exact by have := h0.trans_isContained h; simp only [IsUsefulAcc]; tauto

private lemma accFin {m k : ℕ} {T : SimpleGraph (Fin k)} {H : SimpleGraph (Fin m)}
    (hT : IsUsefulAcc T) (f : Fin k → Fin m) (hi : Function.Injective f := by decide)
    (hm : ∀ a b, T.Adj a b → H.Adj (f a) (f b) := by decide) : IsUsefulAcc H :=
  isUsefulAcc_of_isContained hT ⟨⟨⟨f, @hm⟩, hi⟩⟩

private lemma useful_of_lt {m : ℕ} {K : SimpleGraph (Fin m)} (i j : Fin m) (hij : i ≠ j)
    (hnon : ¬ K.Adj i j)
    (hlt : ∀ a b : Fin m, a < b → ¬ K.Adj a b → IsUsefulAcc (addEdge K a b)) :
    IsUsefulAcc (addEdge K i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h hnon
  · exact (hij rfl).elim
  · rw [addEdge_comm]; exact hlt j i h (fun h' ↦ hnon h'.symm)

private lemma isSnipped_dropEdge {m e : ℕ} {W : Type*} {T : SimpleGraph W}
    {H : SimpleGraph (Fin m)} (bad : Sym2 (Fin m)) (tEdges : Fin e → W × W) (tag : Fin m → W)
    (w : Fin e → Fin m × Fin m)
    (ht : ∀ u v : W, T.Adj u v → ∃ i : Fin e, (u = (tEdges i).1 ∧ v = (tEdges i).2) ∨
      (v = (tEdges i).1 ∧ u = (tEdges i).2) := by decide)
    (hs : Function.Surjective tag := by decide)
    (hf : ∀ x y : Fin m, x ≠ y → s(x, y) ≠ bad → H.Adj x y →
      T.Adj (tag x) (tag y) := by decide)
    (hw : ∀ i : Fin e, (w i).1 ≠ (w i).2 ∧ s((w i).1, (w i).2) ≠ bad ∧
      H.Adj (w i).1 (w i).2 ∧ tag (w i).1 = (tEdges i).1 ∧
      tag (w i).2 = (tEdges i).2 := by decide) : IsSnippedSubgraph T H :=
  isSnippedSubgraph_of_rel_tag (fun x y ↦ x ≠ y ∧ s(x, y) ≠ bad ∧ H.Adj x y)
    (fun _ _ h ↦ h.2.2) tag hs (fun _ _ h ↦ hf _ _ h.1 h.2.1 h.2.2) fun u v huv ↦ by
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ht u v huv <;>
        obtain ⟨hne, hbad, hadj, ha, hb⟩ := hw i
      · exact ⟨(w i).1, (w i).2, ⟨hne, hbad, hadj⟩, ha, hb⟩
      · exact ⟨(w i).2, (w i).1, ⟨hne.symm, by rwa [Sym2.eq_swap], hadj.symm⟩, hb, ha⟩

private lemma useful_diam3SixEdgesB (i j : Fin 6) (hij : i ≠ j)
    (hnon : ¬ diam3SixEdgesB.Adj i j) : IsUsefulAcc (addEdge diam3SixEdgesB i j) := by
  refine useful_of_lt i j hij hnon fun a b hab hnon' ↦ ?_
  fin_cases a <;> fin_cases b <;> try exact False.elim (by revert hab; decide)
  all_goals try exact False.elim (hnon' (by decide))
  · exact accFin uP6 ![5, 1, 4, 0, 2, 3]
  · exact accFin uC5 ![0, 4, 1, 2, 3]
  · exact accFin uP6 ![5, 0, 4, 1, 2, 3]
  · exact accFin uG8 ![1, 0, 4, 2, 3, 5]
  · exact accFin uP6 ![5, 1, 0, 4, 2, 3]
  · exact accFin uP6 ![3, 2, 5, 1, 0, 4]
  · exact accFin uP6 ![5, 1, 0, 4, 3, 2]
  · exact accFin uP6 ![0, 4, 1, 5, 3, 2]
  · exact accFin uP6 ![0, 4, 5, 1, 2, 3]

private lemma useful_diam3SixEdgesC (i j : Fin 6) (hij : i ≠ j)
    (hnon : ¬ diam3SixEdgesC.Adj i j) : IsUsefulAcc (addEdge diam3SixEdgesC i j) := by
  refine useful_of_lt i j hij hnon fun a b hab hnon' ↦ ?_
  let k23E : Fin 6 → (Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 3) :=
    ![(.inl 0, .inr 0), (.inl 0, .inr 1), (.inl 0, .inr 2),
      (.inl 1, .inr 0), (.inl 1, .inr 1), (.inl 1, .inr 2)]
  fin_cases a <;> fin_cases b <;> try exact False.elim (by revert hab; decide)
  all_goals try exact False.elim (hnon' (by decide))
  · exact Or.inr <| Or.inr <| Or.inl <| isSnipped_dropEdge s(1, 2) k23E
      ![.inr 0, .inl 0, .inl 1, .inr 2, .inr 1, .inr 2]
      ![(1, 0), (1, 4), (1, 5), (2, 0), (2, 4), (2, 3)]
  · exact accFin uC5 ![0, 1, 4, 2, 3]
  · exact accFin uP6 ![5, 1, 0, 4, 2, 3]
  · exact accFin uP6 ![0, 5, 1, 4, 2, 3]
  · exact accFin uBug ![1, 3, 2, 4, 0, 5]
  · exact Or.inr <| Or.inr <| Or.inl <| isSnipped_dropEdge s(1, 2) k23E
      ![.inr 2, .inl 0, .inl 1, .inr 2, .inr 0, .inr 1]
      ![(1, 4), (1, 5), (1, 0), (2, 4), (2, 5), (2, 3)]
  · exact accFin uBug ![1, 2, 3, 4, 0, 5]
  · exact accFin uP6 ![0, 1, 4, 2, 3, 5]
  · exact accFin uP6 ![0, 1, 5, 4, 2, 3]

private lemma useful_diam3SixEdgesD (i j : Fin 5) (hij : i ≠ j)
    (hnon : ¬ diam3SixEdgesD.Adj i j) : IsUsefulAcc (addEdge diam3SixEdgesD i j) := by
  refine useful_of_lt i j hij hnon fun a b hab hnon' ↦ ?_
  fin_cases a <;> fin_cases b <;> try exact False.elim (by revert hab; decide)
  all_goals try exact False.elim (hnon' (by decide))
  · exact accFin uG4 ![2, 0, 1, 4, 3]
  · exact accFin uC5 ![0, 1, 4, 2, 3]
  · exact accFin uC5 ![0, 1, 3, 2, 4]
  · exact accFin uC5 ![0, 4, 3, 2, 1]

private abbrev bugEdges : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (0, 3), (0, 4), (0, 5)]

private lemma bugGraph_adj_mem_bugEdges (u v : Fin 6) (h : bugGraph.Adj u v) :
    ∃ k : Fin 6, (u = (bugEdges k).1 ∧ v = (bugEdges k).2) ∨
      (v = (bugEdges k).1 ∧ u = (bugEdges k).2) := by revert u v h; decide

private lemma snipBug (b : Fin 7) (H : SimpleGraph (Fin 7))
    (tag : Fin 7 → Fin 6) (w : Fin 6 → Fin 7 × Fin 7)
    (hs : Function.Surjective tag := by decide)
    (hf : ∀ x y : Fin 7, x ≠ y → s(x, y) ≠ s(0, b) → H.Adj x y →
      bugGraph.Adj (tag x) (tag y) := by decide)
    (hw : ∀ k : Fin 6, (w k).1 ≠ (w k).2 ∧ s((w k).1, (w k).2) ≠ s(0, b) ∧
      H.Adj (w k).1 (w k).2 ∧ tag (w k).1 = (bugEdges k).1 ∧
      tag (w k).2 = (bugEdges k).2 := by decide) : IsUsefulAcc H :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl <|
    isSnipped_dropEdge s(0, b) bugEdges tag w bugGraph_adj_mem_bugEdges hs hf hw

private lemma useful_broom4_non_zero (i j : Fin 7) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    (hnon : ¬ (broomGraph 4).Adj i j) : IsUsefulAcc (addEdge (broomGraph 4) i j) := by
  suffices hlt : ∀ a b : Fin 7, 0 < a → a < b → ¬ (broomGraph 4).Adj a b →
      IsUsefulAcc (addEdge (broomGraph 4) a b) by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt i j (Fin.pos_iff_ne_zero.mpr hi0) h hnon
    · exact (hij rfl).elim
    · rw [addEdge_comm]; exact hlt j i (Fin.pos_iff_ne_zero.mpr hj0) h (fun h' ↦ hnon h'.symm)
  intro a b ha0 hab hnon'
  fin_cases a <;> fin_cases b <;> try exact False.elim (by revert ha0 hab; decide)
  all_goals try exact False.elim (hnon' (by decide))
  · exact accFin uStick ![4, 0, 5, 6, 1, 2, 3]
  · exact accFin uStick ![3, 0, 5, 6, 1, 2, 4]
  · exact accFin uStick ![3, 0, 4, 6, 1, 2, 5]
  · exact accFin uStick ![3, 0, 4, 5, 1, 2, 6]
  · exact accFin uBug ![0, 1, 2, 3, 4, 5]
  · exact accFin uBug ![0, 1, 2, 4, 3, 5]
  · exact accFin uBug ![0, 1, 2, 5, 3, 4]
  · exact accFin uBug ![0, 1, 2, 6, 3, 4]
  · exact snipBug 4 _ ![0, 1, 2, 3, 2, 4, 5] ![(0, 1), (1, 2), (4, 3), (0, 3), (0, 5), (0, 6)]
  · exact snipBug 5 _ ![0, 1, 2, 3, 4, 2, 5] ![(0, 1), (1, 2), (5, 3), (0, 3), (0, 4), (0, 6)]
  · exact snipBug 6 _ ![0, 1, 2, 3, 4, 5, 2] ![(0, 1), (1, 2), (6, 3), (0, 3), (0, 4), (0, 5)]
  · exact snipBug 5 _ ![0, 1, 2, 4, 3, 2, 5] ![(0, 1), (1, 2), (5, 4), (0, 4), (0, 3), (0, 6)]
  · exact snipBug 6 _ ![0, 1, 2, 4, 3, 5, 2] ![(0, 1), (1, 2), (6, 4), (0, 4), (0, 3), (0, 5)]
  · exact snipBug 6 _ ![0, 1, 2, 4, 5, 3, 2] ![(0, 1), (1, 2), (6, 5), (0, 5), (0, 3), (0, 4)]

private lemma exists_exit_path {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {a u : V} (p : G.Walk a u), p.IsPath → u ∉ S → (∃ w ∈ p.support, w ∈ S) →
      ∃ (x : V) (_ : x ∈ S) (z₁ : V) (q : G.Walk z₁ u),
        G.Adj x z₁ ∧ z₁ ∉ S ∧ (∀ w ∈ q.support, w ∉ S) ∧ q.IsPath
  | _, _, .nil, _, hu, ⟨_, hw, hws⟩ => by
    simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact (hu hws).elim
  | a, u, .cons (v := y) h q, hp, hu, ⟨w, hw, hws⟩ => by
    by_cases hq : ∃ w' ∈ q.support, w' ∈ S
    · exact exists_exit_path S q hp.of_cons hu hq
    · push Not at hq
      have ha : a ∈ S := (List.mem_cons.mp hw).elim (· ▸ hws) fun hwq ↦ (hq w hwq hws).elim
      exact ⟨a, ha, y, q, h, hq y q.start_mem_support, hq, hp.of_cons⟩

private lemma inf_acc_of_strict_nonUniv {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hconn : G.Connected) {m : ℕ} {K : SimpleGraph (Fin m)}
    [Fintype K.edgeSet] (hm : 0 < m) (ι : Fin m ↪ V)
    (hK : ∀ a b : Fin m, K.Adj a b → G.Adj (ι a) (ι b)) (hcard : #K.edgeFinset < #G.edgeFinset)
    (hnonu : ∀ i : Fin m, ∃ j : Fin m, i ≠ j ∧ ¬ K.Adj i j)
    (hext : ∀ i j : Fin m, i ≠ j → ¬ K.Adj i j → IsUsefulAcc (addEdge K i j)) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hout : ∃ w : V, w ∉ Set.range ι
  · obtain ⟨w, hw⟩ := hout; obtain ⟨p⟩ := hconn (ι ⟨0, hm⟩) w
    obtain ⟨_, v, huv, ⟨i, rfl⟩, hv⟩ :=
      exists_boundary_edge_of_walk' (Set.range ι) p ⟨⟨0, hm⟩, rfl⟩ hw
    obtain ⟨j, hij, hnon⟩ := hnonu i
    exact inf_acc_of_isUsefulAcc
      (isSnipped_addEdge_of_pendant ι hK hij hv huv) (hext i j hij hnon)
  · push Not at hout
    let E_K : Finset (Sym2 V) := K.edgeFinset.image (Sym2.map ι)
    have hE_K_sub : E_K ⊆ G.edgeFinset := fun e he ↦ by
      rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a b => rw [mem_edgeFinset] at he₀ ⊢; exact hK a b he₀
    obtain ⟨e, heG, heK⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hE_K_sub, fun h ↦ by
        have := card_image_of_injective K.edgeFinset (Sym2.map.injective ι.injective)
        rw [← h, this] at hcard; omega⟩)
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨i, rfl⟩ := hout u; obtain ⟨j, rfl⟩ := hout v
    have huv : G.Adj (ι i) (ι j) := G.mem_edgeFinset.mp heG
    exact inf_acc_of_isUsefulAcc
      (IsContained.isSnippedSubgraph
        (isContained_addEdge_of_adj ι hK (fun h ↦ huv.ne (congrArg ι h)) huv))
      (hext i j (fun h ↦ huv.ne (congrArg ι h))
        (fun h ↦ heK (mem_image.mpr ⟨s(i, j), K.mem_edgeFinset.mpr h, rfl⟩)))

private lemma exists_connected_subgraph_add_edge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (S : G.Subgraph) (hSc : S.coe.Connected)
    (hlt : Nat.card S.coe.edgeSet < Nat.card G.edgeSet) :
    ∃ S' : G.Subgraph, S ≤ S' ∧ S'.coe.Connected ∧
      Nat.card S'.coe.edgeSet = Nat.card S.coe.edgeSet + 1 := by
  classical
  have hstep {u v : V} (hu : u ∈ S.verts) (huv : G.Adj u v) (hn : ¬ S.Adj u v) :
      ∃ S' : G.Subgraph, S ≤ S' ∧ S'.coe.Connected ∧
        Nat.card S'.coe.edgeSet = Nat.card S.coe.edgeSet + 1 := by
    let S' : G.Subgraph :=
      { verts := insert v S.verts
        Adj := fun x y ↦ S.Adj x y ∨ s(x, y) = s(u, v)
        adj_sub := fun h ↦ h.elim S.adj_sub fun hs ↦ by
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
        edge_vert := fun h ↦ h.elim (fun h' ↦ Set.mem_insert_of_mem v (S.edge_vert h'))
          fun hs ↦ by rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            [exact Set.mem_insert_of_mem v hu; exact Set.mem_insert _ _]
        symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm)
          fun hs ↦ Or.inr (by rwa [Sym2.eq_swap])⟩ }
    have hS'c : S'.coe.Connected := S'.coe.connected_iff.mpr ⟨fun x y ↦ by
      have hru : ∀ z : S'.verts, S'.coe.Reachable ⟨u, Set.mem_insert_of_mem v hu⟩ z := by
        rintro ⟨z, hz⟩; rcases Set.mem_insert_iff.mp hz with rfl | hzS
        · exact Adj.reachable (Or.inr rfl)
        · exact (hSc ⟨u, hu⟩ ⟨z, hzS⟩).map
            (⟨fun w ↦ ⟨w.1, Set.mem_insert_of_mem v w.2⟩,
              fun h ↦ Or.inl h⟩ : S.coe →g S'.coe)
      exact (hru x).symm.trans (hru y), ⟨⟨u, Set.mem_insert_of_mem v hu⟩⟩⟩
    have hE_eq : S'.edgeSet = insert s(u, v) S.edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y => simp [S', Subgraph.mem_edgeSet, or_comm]
    have hcoe (H : G.Subgraph) : Nat.card H.coe.edgeSet = H.edgeSet.ncard := by
      rw [← H.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Nat.card_coe_set_eq]
    exact ⟨S', ⟨Set.subset_insert v S.verts, fun _ _ h ↦ Or.inl h⟩, hS'c, by
      rw [hcoe S', hcoe S, hE_eq, Set.ncard_insert_of_notMem hn (Set.toFinite S.edgeSet)]⟩
  obtain ⟨v₀⟩ := hSc.nonempty
  by_cases hbd : ∃ u v : V, u ∈ S.verts ∧ v ∉ S.verts ∧ G.Adj u v
  · obtain ⟨u, v, hu, hv, huv⟩ := hbd; exact hstep hu huv fun h ↦ hv (S.edge_vert h.symm)
  · push Not at hbd
    have hall (z : V) : z ∈ S.verts := by
      by_contra hz; obtain ⟨p⟩ := hconn v₀.1 z
      obtain ⟨u, v, huv, hu, hv⟩ := exists_boundary_edge_of_walk' S.verts p v₀.2 hz
      exact hbd u v hu hv huv
    let toG : S.coe.edgeSet → G.edgeSet := fun ⟨e, he⟩ ↦ ⟨e.map Subtype.val, by
      induction e using Sym2.ind with | _ x y => exact S.adj_sub he⟩
    have hinjG : Function.Injective toG := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
    have hnot_surj : ¬ Function.Surjective toG := fun hsurj ↦ by
      have := Nat.card_congr (Equiv.ofBijective toG ⟨hinjG, hsurj⟩); omega
    rw [Function.Surjective, not_forall] at hnot_surj
    obtain ⟨⟨e, heG⟩, heS⟩ := hnot_surj
    induction e using Sym2.ind with | _ u v =>
    exact hstep (hall u) heG fun h ↦ heS ⟨⟨s(⟨u, hall u⟩, ⟨v, hall v⟩), h⟩, Subtype.ext rfl⟩

private lemma broom4_pendant_acc {V : Type*} {G : SimpleGraph V} (ι : Fin 7 ↪ V)
    (hK : ∀ a b : Fin 7, (broomGraph 4).Adj a b → G.Adj (ι a) (ι b))
    {i : Fin 7} (hi0 : i ≠ 0) {w : V} (hw : w ∉ Set.range ι) (hadj : G.Adj (ι i) w) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  let j : Fin 7 := if i = 1 ∨ i = 2 then 3 else 1
  have hij : i ≠ j := by fin_cases i <;> first | exact absurd rfl hi0 | decide
  have hj0 : j ≠ 0 := by fin_cases i <;> decide
  have hnon : ¬ (broomGraph 4).Adj i j := by fin_cases i <;> first | exact absurd rfl hi0 | decide
  exact inf_acc_of_isUsefulAcc (isSnipped_addEdge_of_pendant ι hK hij hw hadj)
    (useful_broom4_non_zero i j hi0 hj0 hij hnon)

private lemma broomGraph_adj_iff_val {n : ℕ} (hn : 4 ≤ n) (u v : Fin (n + 3)) :
    (broomGraph n).Adj u v ↔ u.val ≠ v.val ∧
      ((u.val = 0 ∧ (v.val = 1 ∨ 3 ≤ v.val)) ∨ (v.val = 0 ∧ (u.val = 1 ∨ 3 ≤ u.val)) ∨
        (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)) := by
  have h0 : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
  have h2 : ((2 : Fin (n + 3)) : ℕ) = 2 := by
    simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
  simp only [broomGraph_adj, ne_eq, Fin.ext_iff, h0, h1, h2]

private lemma broom4_extension {V : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hdiam : G.diam = 3) (hconn : G.Connected) (H : G.Subgraph)
    (hcard : 7 ≤ #G.edgeFinset) (φ : broomGraph 4 ≃g H.coe) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃g broomGraph n)) := by
  classical
  let _ := Fintype.ofFinite V
  let ι : Fin 7 ↪ V := ⟨fun i ↦ (φ i).1, fun a b h ↦ φ.injective (Subtype.ext h)⟩
  have hK : ∀ a b : Fin 7, (broomGraph 4).Adj a b → G.Adj (ι a) (ι b) := fun a b hab ↦
    H.adj_sub (φ.map_rel_iff.mpr hab)
  let inH : Sym2 V → Prop := fun e ↦ ∃ a b : Fin 7, (broomGraph 4).Adj a b ∧ e = s(ι a, ι b)
  by_cases hnon0 : ∃ e ∈ G.edgeFinset, ¬ inH e ∧ ι 0 ∉ e
  · left; obtain ⟨e, heG, heH, he0⟩ := hnon0
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp heG
    have hu0 : u ≠ ι 0 := fun h ↦ he0 (h ▸ Sym2.mem_mk_left u v)
    have hv0 : v ≠ ι 0 := fun h ↦ he0 (h ▸ Sym2.mem_mk_right u v)
    by_cases hu : u ∈ Set.range ι <;> by_cases hv : v ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
      exact inf_acc_of_isUsefulAcc
        (IsContained.isSnippedSubgraph
          (isContained_addEdge_of_adj ι hK (fun h ↦ huv.ne (congrArg ι h)) huv))
        (useful_broom4_non_zero i j (fun h ↦ hu0 (congrArg ι h))
          (fun h ↦ hv0 (congrArg ι h)) (fun h ↦ huv.ne (congrArg ι h))
          (fun h ↦ heH ⟨i, j, h, rfl⟩))
    · obtain ⟨i, rfl⟩ := hu; exact broom4_pendant_acc ι hK (fun h ↦ hu0 (congrArg ι h)) hv huv
    · obtain ⟨i, rfl⟩ := hv
      exact broom4_pendant_acc ι hK (fun h ↦ hv0 (congrArg ι h)) hu huv.symm
    · obtain ⟨p, hp⟩ := hconn.exists_path_of_dist (ι 0) u
      obtain ⟨_, ⟨i, rfl⟩, z₁, q, hxz₁, hz₁, hq_out, _⟩ :=
        exists_exit_path (Set.range ι) p hp.1 hu ⟨ι 0, p.start_mem_support, 0, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨z₂, hz₂, hz₁₂, hadj12⟩ : ∃ z₂ : V, z₂ ∉ Set.range ι ∧ z₁ ≠ z₂ ∧ G.Adj z₁ z₂ := by
          cases q with
          | nil => exact ⟨v, hv, huv.ne, huv⟩
          | @cons _ z₂ _ hz₁₂ r => exact ⟨z₂,
              hq_out z₂ (List.mem_cons_of_mem _ r.start_mem_support), hz₁₂.ne, hz₁₂⟩
        let ps : Fin 6 → V × V :=
          ![(ι 0, ι 1), (ι 1, ι 2), (z₂, z₁), (ι 0, z₁), (ι 0, ι 3), (ι 0, ι 4)]
        let f7 : Fin 7 → Fin 6 := ![0, 1, 2, 4, 5, 0, 0]
        let tag (w : V) : Fin 6 := if w = z₁ then 3 else if w = z₂ then 2 else
          if hw : w ∈ Set.range ι then f7 hw.choose else 0
        have hti (k : Fin 7) : tag (ι k) = f7 k := by
          have hk : ι k ∈ Set.range ι := ⟨k, rfl⟩
          simp only [tag, show ι k ≠ z₁ from fun h ↦ hz₁ ⟨k, h⟩,
            show ι k ≠ z₂ from fun h ↦ hz₂ ⟨k, h⟩, hk, ↓reduceIte, ↓reduceDIte]
          rw [ι.injective hk.choose_spec]
        have htz1 : tag z₁ = 3 := by simp [tag]
        have htz2 : tag z₂ = 2 := by simp [tag, hz₁₂.symm]
        have hpt (k : Fin 6) :
            tag (ps k).1 = (bugEdges k).1 ∧ tag (ps k).2 = (bugEdges k).2 := by
          fin_cases k <;> simp [ps, bugEdges, f7, hti, htz1, htz2]
        refine infinite_and_accumulates_of_isSnipped_bugGraph (isSnippedSubgraph_of_rel_tag
          (fun a b ↦ ∃ k : Fin 6, s(a, b) = s((ps k).1, (ps k).2))
          (fun a b ⟨k, hk⟩ ↦ by fin_cases k <;>
            rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
              | exact hK _ _ (by decide) | exact hadj12.symm | exact hadj12
              | exact hxz₁.symm | exact hxz₁)
          tag (fun k ↦ match k with
            | 0 => ⟨_, hti 0⟩ | 1 => ⟨_, hti 1⟩ | 2 => ⟨_, hti 2⟩
            | 3 => ⟨_, htz1⟩ | 4 => ⟨_, hti 3⟩ | 5 => ⟨_, hti 4⟩)
          (fun a b ⟨k, hk⟩ ↦ by rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rw [(hpt k).1, (hpt k).2] <;> fin_cases k <;> decide)
          (fun u v huv ↦ by
            obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := bugGraph_adj_mem_bugEdges u v huv
            · exact ⟨(ps k).1, (ps k).2, ⟨k, rfl⟩, (hpt k).1, (hpt k).2⟩
            · exact ⟨(ps k).2, (ps k).1, ⟨k, Sym2.eq_swap⟩, (hpt k).2, (hpt k).1⟩))
      · exact broom4_pendant_acc ι hK hi0 hz₁ hxz₁
  · push Not at hnon0
    have h_ext {w u : V} (hw : w ∉ Set.range ι) (hwu : G.Adj w u) : u = ι 0 := by
      by_contra hu0
      have heH : ¬ inH s(w, u) := fun ⟨a, b, _, hs⟩ ↦
        (Sym2.eq_iff.mp hs).elim (fun h ↦ hw ⟨a, h.1.symm⟩) (fun h ↦ hw ⟨b, h.1.symm⟩)
      exact (Sym2.mem_iff.mp (hnon0 s(w, u) (G.mem_edgeFinset.mpr hwu) heH)).elim
        (fun h' ↦ hw ⟨0, h'⟩) (fun h' ↦ hu0 h'.symm)
    have hw0 {w : V} (hw : w ∉ Set.range ι) : G.Adj w (ι 0) := by
      obtain ⟨p⟩ := hconn w (ι 0); cases p with
      | nil => exact (hw ⟨0, rfl⟩).elim | @cons _ u _ hwu _ => exact (h_ext hw hwu) ▸ hwu
    have hno02 : ¬ G.Adj (ι 0) (ι 2) := fun h02 ↦ by
      have hnot_univ : ¬ G.IsUniversal (ι 0) := fun huniv ↦ by
        have hle2 (u v : V) : G.edist u v ≤ 2 := by
          rcases eq_or_ne u v with rfl | huv; · simp
          rcases eq_or_ne u (ι 0) with rfl | hu0
          · exact (edist_eq_one_iff_adj.mpr (huniv huv)).trans_le (by norm_num)
          rcases eq_or_ne v (ι 0) with rfl | hv0
          · exact (edist_eq_one_iff_adj.mpr (huniv huv.symm).symm).trans_le (by norm_num)
          exact le_trans (Walk.cons (huniv hu0.symm).symm
            (Walk.cons (huniv hv0.symm) .nil)).edist_le (by simp)
        have : ((3 : ℕ) : ℕ∞) ≤ 2 := ((ediam_eq_natCast_diam (by omega)).trans
          (congrArg Nat.cast hdiam)).symm.trans_le (ediam_le_of_edist_le hle2)
        norm_num at this
      obtain ⟨w, hnw0, hnw⟩ := by simpa [SimpleGraph.IsUniversal] using hnot_univ
      have hw : w ∉ Set.range ι := fun ⟨i, hi⟩ ↦ by
        subst hi; fin_cases i <;> first
          | exact hnw0 rfl | exact hnw h02 | exact hnw (hK 0 _ (by decide))
      exact hnw (hw0 hw).symm
    right
    have hadj_in (a b : Fin 7) : G.Adj (ι a) (ι b) ↔ (broomGraph 4).Adj a b := by
      refine ⟨fun hab ↦ ?_, hK a b⟩
      by_contra hnon
      have heH : ¬ inH s(ι a, ι b) := fun ⟨x, y, hxy, hs⟩ ↦
        (Sym2.eq_iff.mp hs).elim (fun ⟨hx, hy⟩ ↦ hnon ((ι.injective hx) ▸ (ι.injective hy) ▸ hxy))
          (fun ⟨hx, hy⟩ ↦ hnon ((ι.injective hx) ▸ (ι.injective hy) ▸ hxy.symm))
      rcases Sym2.mem_iff.mp (hnon0 s(ι a, ι b) (G.mem_edgeFinset.mpr hab) heH) with h0 | h0 <;>
        obtain rfl := ι.injective h0
      · fin_cases b <;> first
          | exact G.loopless.irrefl _ hab | exact hno02 hab | exact hnon (by decide)
      · fin_cases a <;> first
          | exact G.loopless.irrefl _ hab | exact hno02 hab.symm | exact hnon (by decide)
    have hout_adj (w : V) (hw : w ∉ Set.range ι) (u : V) : G.Adj w u ↔ u = ι 0 :=
      ⟨h_ext hw, fun hu ↦ hu ▸ hw0 hw⟩
    let R := {w : V // w ∉ Set.range ι}
    have hR_pos : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr <| by
      by_contra! hRe
      let iso : broomGraph 4 ≃g G := {
        toEquiv := Equiv.ofBijective ι
          ⟨ι.injective, fun v ↦ Classical.byContradiction fun hv ↦ hRe.false ⟨v, hv⟩⟩
        map_rel_iff' := fun {a b} ↦ hadj_in a b }
      have h6 : #G.edgeFinset = 6 := by rw [← iso.card_edgeFinset_eq]; decide
      omega
    let m := Fintype.card R; let eR : Fin m ≃ R := (Fintype.equivFin R).symm; let n := m + 4
    let eR' : Fin (n + 3 - 7) ≃ R := (finCongr (by omega)).trans eR
    let eqv := extendEquiv (by omega : 7 ≤ n + 3) ι eR'
    have hmap : ∀ a b : Fin (n + 3), G.Adj (eqv a) (eqv b) ↔ (broomGraph n).Adj a b := by
      suffices hle : ∀ a b : Fin (n + 3), a ≤ b →
          (G.Adj (eqv a) (eqv b) ↔ (broomGraph n).Adj a b) by
        intro a b; rcases le_total a b with h | h
        · exact hle a b h
        · rw [adj_comm (G := G), adj_comm (G := broomGraph n)]; exact hle b a h
      have h_lt {x : Fin (n + 3)} (hx : x.val < 7) : eqv x = ι ⟨x.val, hx⟩ := by
        simpa [Fin.ext_iff] using extendEquiv_lt (by omega : 7 ≤ n + 3) ι eR' ⟨x.val, hx⟩
      have h_ge {x : Fin (n + 3)} (hx : ¬ x.val < 7) : eqv x ∉ Set.range ι := by
        rw [extendEquiv_ge (by omega : 7 ≤ n + 3) ι eR' hx]; exact (eR' _).2
      intro a b hab
      by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
      · rw [h_lt ha, h_lt hb, hadj_in,
          broomGraph_adj_iff_val (by omega), broomGraph_adj_iff_val (by omega)]
      · rw [h_lt ha, adj_comm, hout_adj _ (h_ge hb), ι.injective.eq_iff, Fin.ext_iff,
          broomGraph_adj_iff_val (by omega), show (0 : Fin 7).val = 0 from rfl]
        exact ⟨fun h0 ↦ ⟨by omega, Or.inl ⟨h0, Or.inr (by omega)⟩⟩,
          fun ⟨_, h⟩ ↦ by rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega⟩
      · exfalso; have := Fin.val_le_of_le hab; omega
      · rw [hout_adj _ (h_ge ha), broomGraph_adj_iff_val (by omega)]
        exact ⟨fun h0 ↦ (h_ge hb ⟨0, h0.symm⟩).elim,
          fun ⟨_, h⟩ ↦ by rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega⟩
    exact ⟨n, by omega, ⟨({ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ hmap a b } :
      broomGraph n ≃g G).symm⟩⟩

end ExtensionLemmas

/-! ### 2. Lemma 4.5 (`\ref{Lemma: diam=3}`) -/

public section

section LemmaFourFive

/-- Every finite diameter-`3` simple graph with at least `7` edges either has infinite dissipation
number and accumulates `cycleGraph 5` or `netGraph`, or is isomorphic to `broomGraph n` for some
`n ≥ 5` (`\ref{Lemma: diam=3}`, `fig:exception_family`). -/
theorem diam_three_seven_edges_infinite_or_broom {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hdiam : G.diam = 3) (hcard : 7 ≤ #G.edgeFinset) :
    (dissipationNumber G = ⊤ ∧
      (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃g broomGraph n)) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hconn, _, f, hfdist⟩ := connected_diam_three_facts hdiam
  let H₀ : G.Subgraph := f.toCopy.toSubgraph
  have hH₀_iso : pathGraph 4 ≃g H₀.coe := f.toCopy.isoToSubgraph
  have hH₀_conn : H₀.coe.Connected :=
    hH₀_iso.connected_iff.mp (isTree_pathGraph_add_one 3).connected
  have hH₀_card : Nat.card H₀.coe.edgeSet = 3 := by
    rw [← Nat.card_congr hH₀_iso.mapEdgeSet, Nat.card_eq_fintype_card, (pathGraph 4).card_edgeSet]
    decide
  have hG_card : 7 ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card]; convert hcard using 1; exact G.card_edgeSet
  obtain ⟨H₁, h01, h1c, h1card⟩ := exists_connected_subgraph_add_edge hconn H₀ hH₀_conn (by omega)
  obtain ⟨H₂, h12, h2c, h2card⟩ := exists_connected_subgraph_add_edge hconn H₁ h1c (by omega)
  obtain ⟨H, h23, hHc, hHcard⟩ := exists_connected_subgraph_add_edge hconn H₂ h2c (by omega)
  let _ : Nonempty H.verts := hHc.nonempty
  have hHcard_fin : #H.coe.edgeFinset = 6 := by
    rw [← H.coe.card_edgeSet, ← Nat.card_eq_fintype_card]; omega
  have h3_diam : 3 ≤ H.coe.diam := by
    have h03 := h01.trans (h12.trans h23)
    have h0m : f 0 ∈ H.verts := h03.1 ⟨0, trivial, rfl⟩
    have h3m : f 3 ∈ H.verts := h03.1 ⟨3, trivial, rfl⟩
    have hd1 := H.hom.dist_le (hHc ⟨f 0, h0m⟩ ⟨f 3, h3m⟩)
    have hd2 := dist_le_diam (connected_iff_ediam_ne_top.mp hHc)
      (u := ⟨f 0, h0m⟩) (v := ⟨f 3, h3m⟩)
    have hd3 : G.dist (f 0) (f 3) = 3 := (hfdist 0 3).trans (by decide)
    dsimp at hd1; omega
  by_cases h5 : 5 ≤ H.coe.diam
  · obtain ⟨hd, hacc⟩ := infinite_and_accumulates_of_five_le_diam hHc h5
    exact Or.inl ⟨top_unique (hd ▸ dissipationNumber_le_of_isContained H.coe_isContained),
      Or.inl (hacc.mono_left H.coe_isContained)⟩
  by_cases h4 : H.coe.diam = 4
  · have htfae := diam_four_tfae H.coe h4
    have hd : dissipationNumber H.coe = ⊤ := (htfae.out 3 1).mp (by omega)
    have hacc := (htfae.out 3 2).mp (by omega)
    exact Or.inl ⟨top_unique (hd ▸ dissipationNumber_le_of_isContained H.coe_isContained),
      hacc.elim (fun h ↦ Or.inl (h.mono_left H.coe_isContained))
        (fun h ↦ Or.inr (h.mono_left H.coe_isContained))⟩
  let wrap (r : dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) :
      (dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph)) ∨
        (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃g broomGraph n)) := Or.inl ⟨r.1, Or.inl r.2⟩
  let nonUnivExt := fun {m : ℕ} {K : SimpleGraph (Fin m)} [Fintype K.edgeSet]
      (hm : 0 < m) (hφ : Nonempty (H.coe ≃g K)) (hK6 : #K.edgeFinset = 6)
      (hnonu : ∀ i : Fin m, ∃ j : Fin m, i ≠ j ∧ ¬ K.Adj i j)
      (hext : ∀ i j : Fin m, i ≠ j → ¬ K.Adj i j → IsUsefulAcc (addEdge K i j)) ↦ hφ.elim fun φ ↦
    wrap <| inf_acc_of_strict_nonUniv hconn hm
      ⟨fun i ↦ (φ.symm i).1, fun a b h ↦ φ.symm.injective (Subtype.ext h)⟩
      (fun a b hab ↦ H.adj_sub (φ.symm.map_rel_iff.mpr hab)) (by omega) hnonu hext
  let snipped {m : ℕ} {K : SimpleGraph (Fin m)} (φ : H.coe ≃g K) : IsSnippedSubgraph K G :=
    IsContained.isSnippedSubgraph (H.coe_isContained.trans' ⟨φ.symm.toCopy⟩)
  let fromUse := fun {m : ℕ} {K : SimpleGraph (Fin m)} (hφ : Nonempty (H.coe ≃g K))
      (hK : IsUsefulAcc K) ↦ hφ.elim fun φ ↦ wrap <| inf_acc_of_isUsefulAcc (snipped φ) hK
  rcases diam_three_six_edges_classification (by omega) hHcard_fin with
      hφ | hφ | hφ | hφ | hφ | hφ | hφ | hφ | hφ | hφ | hφ
  · exact hφ.elim fun φ ↦ (broom4_extension hdiam hconn H hcard φ.symm).elim wrap Or.inr
  · exact nonUnivExt (by decide) hφ (by decide) (by decide) useful_diam3SixEdgesB
  · exact nonUnivExt (by decide) hφ (by decide) (by decide) useful_diam3SixEdgesC
  · exact nonUnivExt (by decide) hφ (by decide) (by decide) useful_diam3SixEdgesD
  · exact fromUse hφ uStick
  · exact fromUse hφ uBug
  · exact hφ.elim fun φ ↦ wrap <| infinite_and_accumulates_of_isSnipped_pendulumGraph (snipped φ)
  · exact fromUse hφ (Or.inr <| Or.inl (IsContained.isSnippedSubgraph
      isContained_pathGraph6_diam3SixEdgesH))
  · exact hφ.elim fun φ ↦ let r := infinite_and_accumulates_of_isSnipped_netGraph (snipped φ)
      Or.inl ⟨r.1, Or.inr r.2⟩
  · exact fromUse hφ (Or.inl (IsContained.isSnippedSubgraph isContained_cycleFive_diam3SixEdgesJ))
  · exact hφ.elim fun φ ↦ wrap <|
      infinite_and_accumulates_of_isSnipped_cycleGraph_of_le (n := 6) (by decide) (snipped φ)

/-- If a finite diameter-`3` simple graph has infinite dissipation number (`d(G) = ⊤`), then `G`
accumulates `cycleGraph 5` or `netGraph` (`\ref{Lemma: diam=3}`). -/
theorem diam_three_infinite_accumulates {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hdiam : G.diam = 3) (hinf : dissipationNumber G = ⊤) :
    Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  by_cases hle : #G.edgeFinset ≤ 6
  · rcases diam_three_le_six_edges_dichotomy hdiam hle with hdiss | ⟨_, hacc⟩
    · exact ((dissipationNumber_ne_top_iff G).mpr hdiss hinf).elim
    · exact hacc
  · rcases diam_three_seven_edges_infinite_or_broom hdiam (by omega) with ⟨_, hacc⟩ | ⟨n, _, he⟩
    · exact hacc
    · exact he.elim fun e ↦ ((dissipationNumber_ne_top_iff G).mpr
        (dissipates_of_dissipationNumber_le (k := 3)
          (by rw [Papers.arxiv_2205_01796.Iso.dissipationNumber_eq e]
              exact dissipationNumber_broomGraph_le n)) hinf).elim

end LemmaFourFive

end

end Papers.arxiv_2205_01796
