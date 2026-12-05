module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DissipatingGraphs
public import Papers.arxiv_2205_01796.UsefulGraphs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases

/-!
# Diameter ≥ 5 and Diameter = 4 Classifications

This module formalizes shortest-path embedding infrastructure and Section 4.3 Lemmas 4.3 and 4.4
of Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), under standard
Lean axioms:

1. **Shortest-path & diameter infrastructure**: `connected_of_diam_pos`, `ediam_eq_natCast_diam`,
   and `exists_pathGraph_embedding_of_le_diam` (extracting an induced isometric path embedding
   `pathGraph (k + 1) ↪g G` for every `k ≤ G.diam` in a finite connected graph).
2. **Lemma 4.3 (`\ref{Lemma: diam>=5}`)**: `infinite_and_accumulates_of_five_le_diam` and
   `infinite_and_accumulates_of_five_le_ediam` (every finite connected graph with
   `5 ≤ G.diam` or `5 ≤ G.ediam` has `d(G) = ⊤` and accumulates `C_5`).
3. **Lemma 4.4 (`\ref{Lemma: diam=4}`)**: `diam_four_tfae` and explicit biconditionals showing
   that for any finite graph `G` with `G.diam = 4`, `d(G) = ⊤`, `Accumulates G C_5 ∨ Accumulates G
   N`, and `6 ≤ #G.edgeFinset` are equivalent.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 4.3):
  - Lemma `\ref{Lemma: diam>=5}`: `infinite_and_accumulates_of_five_le_diam`,
    `infinite_and_accumulates_of_five_le_ediam`.
  - Lemma `\ref{Lemma: diam=4}` (`fig:diam4-5edges`, `fig:diam4_snipped_C5`,
    `fig:diam=4,6edges`): `diam_four_tfae` and its corollary equivalences.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

public section

/-! ### 1. Shortest-Path and Diameter Infrastructure -/

section DiameterInfra

/-- A simple graph of positive diameter is connected. -/
theorem connected_of_diam_pos {V : Type*} {G : SimpleGraph V} (h : 0 < G.diam) :
    G.Connected := by
  by_contra hnc
  have h0 : G.diam = 0 := G.diam_eq_zero_of_not_connected hnc
  omega

/-- Whenever a simple graph has positive diameter, its extended diameter equals `G.diam`. -/
theorem ediam_eq_natCast_diam {V : Type*} {G : SimpleGraph V} (h : 0 < G.diam) :
    G.ediam = G.diam :=
  (natCast_diam_eq_ediam_iff.mpr (ediam_ne_top_of_diam_ne_zero h.ne')).symm

/-- Any nonempty connected graph of diameter at least `k` admits an induced isometric embedding of
`pathGraph (k + 1)` preserving pairwise graph distances. -/
theorem exists_pathGraph_embedding_of_le_diam {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.Connected) (hk : k ≤ G.diam) :
    ∃ f : pathGraph (k + 1) ↪g G,
      ∀ i j : Fin (k + 1), G.dist (f i) (f j) = (max i j).val - (min i j).val := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hpk : k ≤ p.length := by omega
  let fn : Fin (k + 1) → V := fun i ↦ p.getVert i.val
  have hdist_le : ∀ {i j : Fin (k + 1)}, i ≤ j → G.dist (fn i) (fn j) = j.val - i.val := by
    intro i j hij
    have hj_len : j.val ≤ p.length := by omega
    have hstart : (p.take j.val).getVert i.val = fn i := by
      simp [fn, Walk.take_getVert, min_eq_right (Fin.val_le_of_le hij)]
    let q : G.Walk (fn i) (fn j) := ((p.take j.val).drop i.val).copy hstart rfl
    have hsub : q.IsSubwalk p := by
      have hsub0 : ((p.take j.val).drop i.val).IsSubwalk (p.take j.val) :=
        Walk.isSubwalk_drop (p.take j.val) i.val
      have hsub1 : (p.take j.val).IsSubwalk p := Walk.isSubwalk_take p j.val
      simpa [q] using (hsub0.trans hsub1).copy hstart rfl rfl rfl
    have hq_dist := length_eq_dist_of_subwalk hp hsub
    have hq_len : q.length = j.val - i.val := by
      simp [q, Walk.drop_length, Walk.take_length, Nat.min_eq_left hj_len]
    omega
  have hdist : ∀ i j : Fin (k + 1), G.dist (fn i) (fn j) = (max i j).val - (min i j).val := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]; exact hdist_le hij
    · rw [max_eq_left hji, min_eq_right hji, dist_comm]; exact hdist_le hji
  have hinj : Function.Injective fn := fun i j hij ↦ by
    have hd := hdist i j
    rw [hij, dist_self] at hd
    rcases le_total i j with h | h
    · rw [max_eq_right h, min_eq_left h] at hd
      exact Fin.ext (by have := Fin.val_le_of_le h; omega)
    · rw [max_eq_left h, min_eq_right h] at hd
      exact Fin.ext (by have := Fin.val_le_of_le h; omega)
  let f : pathGraph (k + 1) ↪g G :=
    { toFun := fn
      inj' := hinj
      map_rel_iff' := by
        intro i j
        change G.Adj (fn i) (fn j) ↔ (pathGraph (k + 1)).Adj i j
        rw [← dist_eq_one_iff_adj, hdist i j, pathGraph_adj]
        rcases le_total i j with h | h
        · rw [max_eq_right h, min_eq_left h]
          have := Fin.val_le_of_le h
          exact ⟨fun h1 ↦ Or.inl (by omega), fun h1 ↦ by omega⟩
        · rw [max_eq_left h, min_eq_right h]
          have := Fin.val_le_of_le h
          exact ⟨fun h1 ↦ Or.inr (by omega), fun h1 ↦ by omega⟩ }
  exact ⟨f, hdist⟩

/-- If `G` accumulates a graph `H` of infinite dissipation number, then `d(G) = ⊤`. -/
theorem dissipationNumber_eq_top_of_accumulates {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hacc : Accumulates G H) (hH : dissipationNumber H = ⊤) :
    dissipationNumber G = ⊤ := by
  obtain ⟨k, hk⟩ := (accumulates_iff G H).mp hacc
  exact dissipationNumber_eq_top_of_iteratedJump (k := k)
    (top_unique (hH ▸ dissipationNumber_le_of_isContained hk))

end DiameterInfra

/-! ### 2. Lemma 4.3 (`\ref{Lemma: diam>=5}`) -/

section DiamFive

/-- Every nonempty connected graph with `5 ≤ G.diam` (`\ref{Lemma: diam>=5}`) has infinite
dissipation number and accumulates `cycleGraph 5`. -/
theorem infinite_and_accumulates_of_five_le_diam {V : Type*} [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : 5 ≤ G.diam) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  obtain ⟨f, _⟩ := exists_pathGraph_embedding_of_le_diam hconn hdiam
  exact infinite_and_accumulates_of_isSnipped_cycleFive
    (isSnippedSubgraph_cycleFive_pathGraph6.trans_isContained ⟨f.toCopy⟩)

/-- Extended-diameter version of `\ref{Lemma: diam>=5}`: every finite connected graph with
`5 ≤ G.ediam` has infinite dissipation number and accumulates `cycleGraph 5`. -/
theorem infinite_and_accumulates_of_five_le_ediam {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : 5 ≤ G.ediam) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have h5 : 5 ≤ G.diam := by
    have hle : ((5 : ℕ) : ℕ∞) ≤ (G.diam : ℕ∞) := by
      rwa [natCast_diam_eq_ediam_iff.mpr hne]
    exact Nat.cast_le.mp hle
  exact infinite_and_accumulates_of_five_le_diam hconn h5

end DiamFive

/-! ### 3. Concrete Configurations and Helpers for Diameter 4 -/

end

section DiamFourHelpers

private local instance instDecidableRelK23 :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun a b ↦
  inferInstanceAs (Decidable (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft))

private def path5PlusTwo (e₁ e₂ : Fin 7 × Fin 7) : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(e₁.1, e₁.2) ∨ s(u, v) = s(e₂.1, e₂.2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private local instance instDecidableRelPath5PlusTwo (e₁ e₂ : Fin 7 × Fin 7) :
    DecidableRel (path5PlusTwo e₁ e₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(e₁.1, e₁.2) ∨
    s(u, v) = s(e₂.1, e₂.2))))

private def diam4SixEdgesB : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(3, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelDiam4SixEdgesB : DecidableRel diam4SixEdgesB.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(3, 5)))

private abbrev p5PlusP2 := path5PlusTwo (5, 6) (5, 6)
private abbrev diam4SixEdgesC := path5PlusTwo (2, 5) (2, 6)
private abbrev diam4SixEdgesD := path5PlusTwo (1, 5) (3, 6)
private abbrev diam4SixEdgesE := path5PlusTwo (1, 5) (2, 6)
private abbrev diam4SixEdgesF := path5PlusTwo (1, 5) (1, 6)

private lemma isSnipped_fin {W V : Type*} {H : SimpleGraph W} (G : SimpleGraph V) (tag : V → W)
    (hsurj : Function.Surjective tag)
    (hfwd : ∀ u v : V, G.Adj u v → H.Adj (tag u) (tag v))
    (hbwd : ∀ i j : W, H.Adj i j → ∃ u v : V, G.Adj u v ∧ tag u = i ∧ tag v = j) :
    IsSnippedSubgraph H G :=
  isSnippedSubgraph_of_le_tag G le_rfl tag hsurj (fun _ _ h ↦ hfwd _ _ h)
    (fun _ _ h ↦ hbwd _ _ h)

private lemma isSnipped_cycleFive_p5PlusP2 : IsSnippedSubgraph (cycleGraph 5) p5PlusP2 :=
  isSnipped_fin p5PlusP2 ![0, 1, 2, 3, 4, 4, 0] (by decide) (by decide) (by decide)

private lemma isSnipped_k23_diam4SixEdgesB :
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) diam4SixEdgesB :=
  isSnipped_fin diam4SixEdgesB ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 0, .inr 2]
    (by decide) (by decide) (by decide)

private lemma isSnipped_bug_diam4SixEdgesC :
    IsSnippedSubgraph bugGraph diam4SixEdgesC :=
  isSnipped_fin diam4SixEdgesC ![2, 1, 0, 3, 2, 4, 5] (by decide) (by decide) (by decide)

private lemma isSnipped_k23_diam4SixEdgesD :
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) diam4SixEdgesD :=
  isSnipped_fin diam4SixEdgesD ![.inr 0, .inl 0, .inr 1, .inl 1, .inr 0, .inr 2, .inr 2]
    (by decide) (by decide) (by decide)

private lemma isSnipped_net_diam4SixEdgesE :
    IsSnippedSubgraph netGraph diam4SixEdgesE :=
  isSnipped_fin diam4SixEdgesE ![3, 0, 1, 2, 5, 2, 4] (by decide) (by decide) (by decide)

private lemma isSnipped_bug_diam4SixEdgesF :
    IsSnippedSubgraph bugGraph diam4SixEdgesF :=
  isSnipped_fin diam4SixEdgesF ![3, 0, 1, 2, 3, 4, 5] (by decide) (by decide) (by decide)

private def path5RevIso : pathGraph 5 ≃g pathGraph 5 where
  toEquiv := Fin.revPerm
  map_rel_iff' := by decide

private def map6 {V : Type*} {G : SimpleGraph V} (f : pathGraph 5 ↪g G) (w : V) : Fin 6 → V
  | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => f 2
  | ⟨3, _⟩ => f 3 | ⟨4, _⟩ => f 4 | ⟨5, _⟩ => w

private lemma map6_injective {V : Type*} {G : SimpleGraph V} (f : pathGraph 5 ↪g G)
    {w : V} (hw : w ∉ Set.range f) : Function.Injective (map6 f w) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp [map6] at hab <;> first
    | rfl | exact absurd (f.injective hab) (by decide)
    | exact False.elim (hw ⟨_, hab⟩) | exact False.elim (hw ⟨_, hab.symm⟩)

private def map7 {V : Type*} {G : SimpleGraph V} (f : pathGraph 5 ↪g G) (w₁ w₂ : V) :
    Fin 7 → V
  | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => f 2
  | ⟨3, _⟩ => f 3 | ⟨4, _⟩ => f 4 | ⟨5, _⟩ => w₁ | ⟨6, _⟩ => w₂

private lemma map7_cast {V : Type*} {G : SimpleGraph V} (g : pathGraph 5 ↪g G) (u₁ u₂ : V)
    (j : Fin 5) : map7 g u₁ u₂ ⟨j.val, by omega⟩ = g j := by
  fin_cases j <;> rfl

private lemma map7_injective {V : Type*} {G : SimpleGraph V} (f : pathGraph 5 ↪g G)
    {w₁ w₂ : V} (h1 : w₁ ∉ Set.range f) (h2 : w₂ ∉ Set.range f) (hne : w₁ ≠ w₂) :
    Function.Injective (map7 f w₁ w₂) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp [map7] at hab <;> first
    | rfl | exact absurd (f.injective hab) (by decide)
    | exact False.elim (h1 ⟨_, hab⟩) | exact False.elim (h1 ⟨_, hab.symm⟩)
    | exact False.elim (h2 ⟨_, hab⟩) | exact False.elim (h2 ⟨_, hab.symm⟩)
    | exact absurd hab hne | exact absurd hab.symm hne

private lemma pathGraph6_copy_of_adj_zero {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 5 ↪g G) {w : V} (hw : w ∉ Set.range f) (hadj : G.Adj (f 0) w) :
    pathGraph 6 ⊑ G := by
  let g : Fin 6 → V
    | ⟨0, _⟩ => w | ⟨1, _⟩ => f 0 | ⟨2, _⟩ => f 1
    | ⟨3, _⟩ => f 2 | ⟨4, _⟩ => f 3 | ⟨5, _⟩ => f 4
  have hinj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;> first
      | rfl | exact absurd (f.injective hab) (by decide)
      | exact False.elim (hw ⟨_, hab⟩) | exact False.elim (hw ⟨_, hab.symm⟩)
  refine ⟨⟨⟨g, fun {a b} h ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;> first
    | (exfalso; revert h; decide) | exact hadj | exact hadj.symm
    | exact f.toHom.map_adj (by decide)

private lemma pathGraph6_copy_of_adj_one_two {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 5 ↪g G) {w : V} (hw : w ∉ Set.range f)
    (h1 : G.Adj (f 1) w) (h2 : G.Adj (f 2) w) : pathGraph 6 ⊑ G := by
  let g : Fin 6 → V
    | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => w
    | ⟨3, _⟩ => f 2 | ⟨4, _⟩ => f 3 | ⟨5, _⟩ => f 4
  have hinj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;> first
      | rfl | exact absurd (f.injective hab) (by decide)
      | exact False.elim (hw ⟨_, hab⟩) | exact False.elim (hw ⟨_, hab.symm⟩)
  refine ⟨⟨⟨g, fun {a b} h ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;> first
    | (exfalso; revert h; decide) | exact h1 | exact h1.symm | exact h2 | exact h2.symm
    | exact f.toHom.map_adj (by decide)

private lemma diam4SixEdgesB_copy {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 5 ↪g G) {w : V} (hw : w ∉ Set.range f)
    (h1 : G.Adj (f 1) w) (h3 : G.Adj (f 3) w) : diam4SixEdgesB ⊑ G := by
  refine ⟨⟨⟨map6 f w, fun {a b} h ↦ ?_⟩, map6_injective f hw⟩⟩
  rcases h with h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
      | exact f.toHom.map_adj (by decide) | exact h1 | exact h1.symm
      | exact h3 | exact h3.symm

private lemma copy_path5PlusTwo {V : Type*} {G : SimpleGraph V}
    (g : pathGraph 5 ↪g G) {u₁ u₂ : V} (hu₁ : u₁ ∉ Set.range g) (hu₂ : u₂ ∉ Set.range g)
    (hune : u₁ ≠ u₂) {j₁ j₂ : Fin 5} (ha1 : G.Adj (g j₁) u₁) (ha2 : G.Adj (g j₂) u₂) :
    path5PlusTwo (⟨j₁.val, by omega⟩, 5) (⟨j₂.val, by omega⟩, 6) ⊑ G := by
  refine ⟨⟨⟨map7 g u₁ u₂, fun {a b} h ↦ ?_⟩, map7_injective g hu₁ hu₂ hune⟩⟩
  rcases h.2 with he | he | he | he | he | he <;>
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
      | exact g.toHom.map_adj (by decide)
      | (rw [map7_cast]; exact ha1) | (rw [map7_cast]; exact ha1.symm)
      | (rw [map7_cast]; exact ha2) | (rw [map7_cast]; exact ha2.symm)

private lemma infinite_acc_of_path_disjoint_edge {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 5 ↪g G) {x y : V} (hx : x ∉ Set.range f) (hy : y ∉ Set.range f)
    (hxy : G.Adj x y) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  refine infinite_and_accumulates_of_isSnipped_cycleFive
    (isSnipped_cycleFive_p5PlusP2.trans_isContained
      ⟨⟨⟨map7 f x y, fun {a b} h ↦ ?_⟩, map7_injective f hx hy hxy.ne⟩⟩)
  rcases h.2 with h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact f.toHom.map_adj (by decide) | exact hxy | exact hxy.symm

private lemma infinite_acc_of_path_two_distinct_ext {V : Type*} {G : SimpleGraph V}
    (f : pathGraph 5 ↪g G) {w₁ w₂ : V} (hw₁ : w₁ ∉ Set.range f) (hw₂ : w₂ ∉ Set.range f)
    (hne : w₁ ≠ w₂) {i₁ i₂ : Fin 5} (hi₁₀ : i₁ ≠ 0) (hi₁₄ : i₁ ≠ 4)
    (hi₂₀ : i₂ ≠ 0) (hi₂₄ : i₂ ≠ 4) (h₁ : G.Adj (f i₁) w₁) (h₂ : G.Adj (f i₂) w₂) :
    dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) := by
  let fRev : pathGraph 5 ↪g G := f.comp path5RevIso.toEmbedding
  have hrRev : Set.range fRev = Set.range f := by
    ext v; exact ⟨fun ⟨i, h⟩ ↦ ⟨path5RevIso i, h⟩,
      fun ⟨i, h⟩ ↦ ⟨path5RevIso.symm i, by simpa [fRev]⟩⟩
  have hw₁Rev : w₁ ∉ Set.range fRev := by rwa [hrRev]
  have hw₂Rev : w₂ ∉ Set.range fRev := by rwa [hrRev]
  let liftC : dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) →
      dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) :=
    fun r ↦ ⟨r.1, Or.inl r.2⟩
  let liftN : dissipationNumber G = ⊤ ∧ Accumulates G netGraph →
      dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) :=
    fun r ↦ ⟨r.1, Or.inr r.2⟩
  let mkC (g : pathGraph 5 ↪g G) (u₁ u₂ : V) (hu₁ : u₁ ∉ Set.range g)
      (hu₂ : u₂ ∉ Set.range g) (hune : u₁ ≠ u₂) (ha1 : G.Adj (g 2) u₁)
      (ha2 : G.Adj (g 2) u₂) := liftC <|
    infinite_and_accumulates_of_isSnipped_bugGraph <|
      isSnipped_bug_diam4SixEdgesC.trans_isContained
        (copy_path5PlusTwo g hu₁ hu₂ hune (j₁ := 2) (j₂ := 2) ha1 ha2)
  let mkD (g : pathGraph 5 ↪g G) (u₁ u₂ : V) (hu₁ : u₁ ∉ Set.range g)
      (hu₂ : u₂ ∉ Set.range g) (hune : u₁ ≠ u₂) (ha1 : G.Adj (g 1) u₁)
      (ha2 : G.Adj (g 3) u₂) := liftC <|
    infinite_and_accumulates_of_isSnipped_k23 <|
      isSnipped_k23_diam4SixEdgesD.trans_isContained
        (copy_path5PlusTwo g hu₁ hu₂ hune (j₁ := 1) (j₂ := 3) ha1 ha2)
  let mkE (g : pathGraph 5 ↪g G) (u₁ u₂ : V) (hu₁ : u₁ ∉ Set.range g)
      (hu₂ : u₂ ∉ Set.range g) (hune : u₁ ≠ u₂) (ha1 : G.Adj (g 1) u₁)
      (ha2 : G.Adj (g 2) u₂) := liftN <|
    infinite_and_accumulates_of_isSnipped_netGraph <|
      isSnipped_net_diam4SixEdgesE.trans_isContained
        (copy_path5PlusTwo g hu₁ hu₂ hune (j₁ := 1) (j₂ := 2) ha1 ha2)
  let mkF (g : pathGraph 5 ↪g G) (u₁ u₂ : V) (hu₁ : u₁ ∉ Set.range g)
      (hu₂ : u₂ ∉ Set.range g) (hune : u₁ ≠ u₂) (ha1 : G.Adj (g 1) u₁)
      (ha2 : G.Adj (g 1) u₂) := liftC <|
    infinite_and_accumulates_of_isSnipped_bugGraph <|
      isSnipped_bug_diam4SixEdgesF.trans_isContained
        (copy_path5PlusTwo g hu₁ hu₂ hune (j₁ := 1) (j₂ := 1) ha1 ha2)
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | exact absurd rfl hi₁₀ | exact absurd rfl hi₁₄
    | exact absurd rfl hi₂₀ | exact absurd rfl hi₂₄
    | exact mkF f w₁ w₂ hw₁ hw₂ hne h₁ h₂ | exact mkE f w₁ w₂ hw₁ hw₂ hne h₁ h₂
    | exact mkD f w₁ w₂ hw₁ hw₂ hne h₁ h₂ | exact mkE f w₂ w₁ hw₂ hw₁ hne.symm h₂ h₁
    | exact mkC f w₁ w₂ hw₁ hw₂ hne h₁ h₂ | exact mkE fRev w₂ w₁ hw₂Rev hw₁Rev hne.symm h₂ h₁
    | exact mkD f w₂ w₁ hw₂ hw₁ hne.symm h₂ h₁ | exact mkE fRev w₁ w₂ hw₁Rev hw₂Rev hne h₁ h₂
    | exact mkF fRev w₁ w₂ hw₁Rev hw₂Rev hne h₁ h₂

private lemma pathEdges_card_and_subset {V : Type*} [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    [Fintype G.edgeSet] (f : pathGraph 5 ↪g G) :
    let P : Finset (Sym2 V) := {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4)}
    P ⊆ G.edgeFinset ∧ #P = 4 := by
  intro P
  refine ⟨fun e he ↦ ?_, ?_⟩
  · simp only [P, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact G.mem_edgeFinset.mpr (f.toHom.map_adj (by decide))
  · have hne : ∀ {a b c d : Fin 5}, s(f a, f b) = s(f c, f d) → a = c ∨ a = d := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun h1 ↦ Or.inl (f.injective h1.1))
        (fun h1 ↦ Or.inr (f.injective h1.1))
    simp only [P]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; intro h; exact absurd (hne h) (by decide)
    · simp only [mem_insert, mem_singleton]; rintro (h | h) <;> exact absurd (hne h) (by decide)
    · simp only [mem_insert, mem_singleton]
      rintro (h | h | h) <;> exact absurd (hne h) (by decide)

private lemma not_both_mem_range_of_not_mem_pathEdges {V : Type*} [DecidableEq (Sym2 V)]
    {G : SimpleGraph V} (f : pathGraph 5 ↪g G) {a b : V} (hab : G.Adj a b)
    (hnot : s(a, b) ∉ ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4)} : Finset (Sym2 V))) :
    ¬ (a ∈ Set.range f ∧ b ∈ Set.range f) := by
  rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have hadj : (pathGraph 5).Adj i j := f.map_adj_iff.mp hab
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hadj; decide) | (apply hnot; simp)

private lemma exists_boundary_edge_of_walk {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {x y : V}, G.Walk x y → x ∈ S → y ∉ S → ∃ u v : V, G.Adj u v ∧ u ∈ S ∧ v ∉ S
  | _, _, .nil, hx, hy => False.elim (hy hx)
  | x, _, .cons (v := u) h q, hx, hy => by
    classical
    exact if hu : u ∈ S then exists_boundary_edge_of_walk S q hu hy else ⟨x, u, h, hx, hu⟩

private lemma not_dissipationNumber_eq_top_of_diam_four_le_five {V : Type*} [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hdiam : G.diam = 4) (hle : #G.edgeFinset ≤ 5) :
    dissipationNumber G ≠ ⊤ := by
  classical
  have hconn : G.Connected := connected_of_diam_pos (by omega)
  obtain ⟨f, hdist⟩ := exists_pathGraph_embedding_of_le_diam hconn (by omega : 4 ≤ G.diam)
  let P : Finset (Sym2 V) := {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4)}
  obtain ⟨hP_sub, hP_card⟩ := pathEdges_card_and_subset f
  have hcard_add : #(G.edgeFinset \ P) + #P = #G.edgeFinset :=
    Finset.card_sdiff_add_card_eq_card hP_sub
  rw [show #P = 4 from hP_card] at hcard_add
  have hP_mem_range : ∀ {u v : V}, s(u, v) ∈ P → u ∈ Set.range f := by
    intro u v hmem
    simp only [P, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact ⟨_, rfl⟩
  have hnot_range_edge : ∀ {v : V}, v ∉ Set.range f →
      ∃ u : V, G.Adj v u ∧ s(v, u) ∈ G.edgeFinset \ P := fun {v} hv ↦ by
    obtain ⟨p⟩ := hconn v (f 0)
    cases p with
    | nil => exact False.elim (hv ⟨0, rfl⟩)
    | @cons _ u _ hadj _ =>
      exact ⟨u, hadj, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hadj, fun hP ↦ hv (hP_mem_range hP)⟩⟩
  have hR_le : #(G.edgeFinset \ P) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR_le with h0 | h1
  · have hR_empty : G.edgeFinset \ P = ∅ := Finset.card_eq_zero.mp h0
    have hsurj : Function.Surjective f := fun v ↦ by_contra fun hnv ↦ by
      obtain ⟨u, _, hu⟩ := hnot_range_edge hnv; rw [hR_empty] at hu; exact notMem_empty _ hu
    let iso : pathGraph 5 ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨f.injective, hsurj⟩, map_rel_iff' := f.map_adj_iff }
    rw [← Papers.arxiv_2205_01796.Iso.dissipationNumber_eq iso,
      dissipationNumber_pathGraph_five]
    exact ENat.natCast_ne_top 4
  · obtain ⟨e₀, hR_eq⟩ := Finset.card_eq_one.mp h1
    have he₀_mem : e₀ ∈ G.edgeFinset \ P := hR_eq ▸ Finset.mem_singleton_self e₀
    induction e₀ using Sym2.ind with | _ a b =>
    rw [mem_sdiff, mem_edgeFinset] at he₀_mem
    have hab : G.Adj a b := he₀_mem.1
    have hnot_both_in := not_both_mem_range_of_not_mem_pathEdges f hab he₀_mem.2
    have hnot_both_out : ¬ (a ∉ Set.range f ∧ b ∉ Set.range f) := by
      rintro ⟨ha, hb⟩
      obtain ⟨p⟩ := hconn (f 0) a
      obtain ⟨u, v, huv, hu, hv⟩ := exists_boundary_edge_of_walk (Set.range f) p ⟨0, rfl⟩ ha
      have huv_R : s(u, v) ∈ G.edgeFinset \ P := mem_sdiff.mpr
        ⟨G.mem_edgeFinset.mpr huv, fun hP ↦ hv (hP_mem_range (Sym2.eq_swap ▸ hP))⟩
      rw [hR_eq, mem_singleton] at huv_R
      rcases Sym2.eq_iff.mp huv_R with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact ha hu; exact hb hu]
    have hex_one : ∃ (i₀ : Fin 5) (w : V), w ∉ Set.range f ∧ G.Adj (f i₀) w ∧
        s(a, b) = s(f i₀, w) := by
      by_cases ha : a ∈ Set.range f
      · obtain ⟨i₀, rfl⟩ := ha
        exact ⟨i₀, b, fun hb ↦ hnot_both_in ⟨⟨i₀, rfl⟩, hb⟩, hab, rfl⟩
      · obtain ⟨i₀, rfl⟩ := by_contra fun hnb ↦ hnot_both_out ⟨ha, hnb⟩
        exact ⟨i₀, a, ha, hab.symm, Sym2.eq_swap⟩
    obtain ⟨i₀, w, hw, hadj_w, hsab⟩ := hex_one
    have hR_w : G.edgeFinset \ P = {s(f i₀, w)} := by rwa [hsab] at hR_eq
    have hv_mem : ∀ v : V, v ∈ Set.range f ∨ v = w := fun v ↦ by
      by_cases hv : v ∈ Set.range f
      · exact Or.inl hv
      · right
        obtain ⟨u, _, hu⟩ := hnot_range_edge hv
        rw [hR_w, mem_singleton] at hu
        rcases Sym2.eq_iff.mp hu with ⟨rfl, _⟩ | ⟨hvw, _⟩
        · exact False.elim (hv ⟨i₀, rfl⟩)
        · exact hvw
    have hstep_w : ∀ u : V, G.Adj w u → u = f i₀ := fun u hwu ↦ by
      have hmem : s(w, u) ∈ G.edgeFinset \ P :=
        mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hwu, fun hP ↦ hw (hP_mem_range hP)⟩
      rw [hR_w, mem_singleton] at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨hwf, _⟩ | ⟨_, huf⟩
      · exact False.elim (hw ⟨i₀, hwf.symm⟩)
      · exact huf
    have hdiam_ne_top : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
    have h04_absurd : ∀ (j k : Fin 5), i₀ = j → G.dist (f j) (f k) = 4 → False := by
      intro j k hj hjk; subst hj
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w (f k)
      cases p with
      | nil => exact hw ⟨k, rfl⟩
      | @cons _ u _ hwu q =>
        have hu : u = f i₀ := hstep_w u hwu
        subst hu
        have hq : G.dist (f i₀) (f k) ≤ q.length := dist_le q
        have hlen : (Walk.cons hwu q).length ≤ 4 :=
          hp ▸ (dist_le_diam hdiam_ne_top).trans_eq hdiam
        simp only [Walk.length_cons] at hlen; omega
    let g := map6 f w
    have hginj : Function.Injective g := map6_injective f hw
    have hgsurj : Function.Surjective g := fun v ↦ by
      rcases hv_mem v with ⟨i, rfl⟩ | rfl
      · exact ⟨⟨i.val, by omega⟩, by fin_cases i <;> rfl⟩
      · exact ⟨5, rfl⟩
    have hedge_iff : ∀ u v : V, G.Adj u v ↔ s(u, v) ∈ P ∨ s(u, v) = s(f i₀, w) := fun u v ↦ by
      rw [← G.mem_edgeSet, ← mem_edgeFinset]
      refine ⟨fun huv ↦ by_cases (fun hP : s(u, v) ∈ P ↦ Or.inl hP) fun hP ↦ Or.inr ?_, ?_⟩
      · exact mem_singleton.mp (hR_w ▸ mem_sdiff.mpr ⟨huv, hP⟩)
      · rintro (hP | heq)
        · exact hP_sub hP
        · have hmem : s(u, v) ∈ G.edgeFinset \ P := by rw [hR_w, mem_singleton]; exact heq
          exact (mem_sdiff.mp hmem).1
    have hsym_inj : Function.Injective (Sym2.map g) := Sym2.map.injective hginj
    have hP_eq : ∀ x y : Fin 6, s(g x, g y) ∈ P ↔
        s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨ s(x, y) = s(3, 4) := by
      intro x y
      change s(g x, g y) ∈ ({Sym2.map g s(0, 1), Sym2.map g s(1, 2), Sym2.map g s(2, 3),
        Sym2.map g s(3, 4)} : Finset (Sym2 V)) ↔ _
      simp only [mem_insert, mem_singleton, show s(g x, g y) = Sym2.map g s(x, y) from rfl,
        hsym_inj.eq_iff]
    fin_cases i₀
    · exact False.elim (h04_absurd 0 4 rfl (hdist 0 4))
    · let perm : Fin 6 ≃ Fin 6 :=
        { toFun := ![4, 3, 2, 1, 0, 5], invFun := ![4, 3, 2, 1, 0, 5],
          left_inv := by decide, right_inv := by decide }
      let eqv : diam4FiveEdgesA ≃g G :=
        { toEquiv := perm.trans (Equiv.ofBijective g ⟨hginj, hgsurj⟩)
          map_rel_iff' := fun {x y} ↦ by
            change G.Adj (g (perm x)) (g (perm y)) ↔ diam4FiveEdgesA.Adj x y
            rw [hedge_iff, hP_eq,
              show s(f ((fun i ↦ i) ⟨1, by decide⟩), w) = Sym2.map g s(1, 5) from rfl,
              show s(g (perm x), g (perm y)) = Sym2.map g s(perm x, perm y) from rfl,
              hsym_inj.eq_iff]
            fin_cases x <;> fin_cases y <;> decide }
      rw [← Papers.arxiv_2205_01796.Iso.dissipationNumber_eq eqv,
        dissipationNumber_diam4FiveEdgesA]
      exact ENat.natCast_ne_top 6
    · let eqv : eShape ≃g G :=
        { toEquiv := Equiv.ofBijective g ⟨hginj, hgsurj⟩
          map_rel_iff' := fun {x y} ↦ by
            change G.Adj (g x) (g y) ↔ eShape.Adj x y
            rw [hedge_iff, hP_eq,
              show s(f ((fun i ↦ i) ⟨2, by decide⟩), w) = Sym2.map g s(2, 5) from rfl,
              show s(g x, g y) = Sym2.map g s(x, y) from rfl, hsym_inj.eq_iff]
            simp only [eShape_adj, or_assoc] }
      rw [← Papers.arxiv_2205_01796.Iso.dissipationNumber_eq eqv, dissipationNumber_eShape]
      exact ENat.natCast_ne_top 5
    · let eqv : diam4FiveEdgesA ≃g G :=
        { toEquiv := Equiv.ofBijective g ⟨hginj, hgsurj⟩
          map_rel_iff' := fun {x y} ↦ by
            change G.Adj (g x) (g y) ↔ diam4FiveEdgesA.Adj x y
            rw [hedge_iff, hP_eq,
              show s(f ((fun i ↦ i) ⟨3, by decide⟩), w) = Sym2.map g s(3, 5) from rfl,
              show s(g x, g y) = Sym2.map g s(x, y) from rfl, hsym_inj.eq_iff]
            simp only [diam4FiveEdgesA_adj, or_assoc] }
      rw [← Papers.arxiv_2205_01796.Iso.dissipationNumber_eq eqv,
        dissipationNumber_diam4FiveEdgesA]
      exact ENat.natCast_ne_top 6
    · exact False.elim (h04_absurd 4 0 rfl (hdist 4 0))

private lemma classify_extra_edge {V : Type*} [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    [Fintype G.edgeSet] (f : pathGraph 5 ↪g G) {e : Sym2 V}
    (he : e ∈ G.edgeFinset \ {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4)}) :
    (∃ x y : V, x ∉ Set.range f ∧ y ∉ Set.range f ∧ G.Adj x y) ∨
      (∃ (i : Fin 5) (w : V), w ∉ Set.range f ∧ G.Adj (f i) w ∧ e = s(f i, w)) := by
  induction e using Sym2.ind with | _ a b =>
  rw [mem_sdiff, mem_edgeFinset] at he
  have hnot := not_both_mem_range_of_not_mem_pathEdges f he.1 he.2
  by_cases ha : a ∈ Set.range f
  · obtain ⟨i, rfl⟩ := ha
    exact Or.inr ⟨i, b, fun hb ↦ hnot ⟨⟨i, rfl⟩, hb⟩, he.1, rfl⟩
  · by_cases hb : b ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hb
      exact Or.inr ⟨i, a, ha, he.1.symm, Sym2.eq_swap⟩
    · exact Or.inl ⟨a, b, ha, hb, he.1⟩

private lemma infinite_and_accumulates_of_diam_four_six_le_edges {V : Type*} [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hdiam : G.diam = 4)
    (hcard : 6 ≤ #G.edgeFinset) :
    dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) := by
  classical
  have hconn : G.Connected := connected_of_diam_pos (by omega)
  obtain ⟨f, _⟩ := exists_pathGraph_embedding_of_le_diam hconn (by omega : 4 ≤ G.diam)
  let P : Finset (Sym2 V) := {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4)}
  obtain ⟨hP_sub, hP_card⟩ := pathEdges_card_and_subset f
  have hcard_add : #(G.edgeFinset \ P) + #P = #G.edgeFinset :=
    Finset.card_sdiff_add_card_eq_card hP_sub
  rw [show #P = 4 from hP_card] at hcard_add
  have htwo : 1 < #(G.edgeFinset \ P) := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne_e⟩ := Finset.one_lt_card.mp htwo
  let fRev : pathGraph 5 ↪g G := f.comp path5RevIso.toEmbedding
  have hrRev : Set.range fRev = Set.range f := by
    ext v; exact ⟨fun ⟨i, h⟩ ↦ ⟨path5RevIso i, h⟩,
      fun ⟨i, h⟩ ↦ ⟨path5RevIso.symm i, by simpa [fRev]⟩⟩
  have h_endpt : ∀ {i : Fin 5} {w : V}, w ∉ Set.range f → G.Adj (f i) w → (i = 0 ∨ i = 4) →
      dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) := by
    rintro i w hw hadj (rfl | rfl)
    · have r := infinite_and_accumulates_of_isSnipped_pathGraph6
        (IsContained.isSnippedSubgraph (pathGraph6_copy_of_adj_zero f hw hadj))
      exact ⟨r.1, Or.inl r.2⟩
    · have r := infinite_and_accumulates_of_isSnipped_pathGraph6
        (IsContained.isSnippedSubgraph (pathGraph6_copy_of_adj_zero fRev (hrRev ▸ hw) hadj))
      exact ⟨r.1, Or.inl r.2⟩
  rcases classify_extra_edge f he₁ with ⟨x, y, hx, hy, hxy⟩ | ⟨i₁, w₁, hw₁, hadj₁, rfl⟩
  · have r := infinite_acc_of_path_disjoint_edge f hx hy hxy; exact ⟨r.1, Or.inl r.2⟩
  rcases classify_extra_edge f he₂ with ⟨x, y, hx, hy, hxy⟩ | ⟨i₂, w₂, hw₂, hadj₂, rfl⟩
  · have r := infinite_acc_of_path_disjoint_edge f hx hy hxy; exact ⟨r.1, Or.inl r.2⟩
  by_cases h04₁ : i₁ = 0 ∨ i₁ = 4
  · exact h_endpt hw₁ hadj₁ h04₁
  by_cases h04₂ : i₂ = 0 ∨ i₂ = 4
  · exact h_endpt hw₂ hadj₂ h04₂
  push Not at h04₁ h04₂
  by_cases hbw : w₁ = w₂
  · subst hbw
    have hi_ne : i₁ ≠ i₂ := fun hi ↦ hne_e (by rw [hi])
    have hp12 : ∀ (g : pathGraph 5 ↪g G), G.Adj (g 1) w₁ → G.Adj (g 2) w₁ →
        w₁ ∉ Set.range g →
        dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) :=
      fun g hg1 hg2 hwg ↦
        let r := infinite_and_accumulates_of_isSnipped_pathGraph6
          (IsContained.isSnippedSubgraph (pathGraph6_copy_of_adj_one_two g hwg hg1 hg2))
        ⟨r.1, Or.inl r.2⟩
    have hp13 : G.Adj (f 1) w₁ → G.Adj (f 3) w₁ →
        dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) :=
      fun ha1 ha3 ↦
        let r := infinite_and_accumulates_of_isSnipped_k23
          (isSnipped_k23_diam4SixEdgesB.trans_isContained (diam4SixEdgesB_copy f hw₁ ha1 ha3))
        ⟨r.1, Or.inl r.2⟩
    have hwRev : w₁ ∉ Set.range fRev := hrRev ▸ hw₁
    fin_cases i₁ <;> fin_cases i₂ <;> first
      | exact absurd rfl h04₁.1 | exact absurd rfl h04₁.2 | exact absurd rfl h04₂.1
      | exact absurd rfl h04₂.2 | exact absurd rfl hi_ne
      | exact hp12 f hadj₁ hadj₂ hw₁ | exact hp12 f hadj₂ hadj₁ hw₁
      | exact hp12 fRev hadj₂ hadj₁ hwRev | exact hp12 fRev hadj₁ hadj₂ hwRev
      | exact hp13 hadj₁ hadj₂ | exact hp13 hadj₂ hadj₁
  · exact infinite_acc_of_path_two_distinct_ext f hw₁ hw₂ hbw h04₁.1 h04₁.2
      h04₂.1 h04₂.2 hadj₁ hadj₂

end DiamFourHelpers

/-! ### 4. Lemma 4.4 (`\ref{Lemma: diam=4}`) -/

public section

section DiamFour

/-- Characterization of diameter-`4` graphs with finite edge set (`\ref{Lemma: diam=4}`):
infinite dissipation number, accumulation of `C_5` or `N`, and having at least `6` edges are
equivalent. -/
theorem diam_four_tfae {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hdiam : G.diam = 4) :
    [dissipationNumber G = ⊤,
      Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph,
      6 ≤ #G.edgeFinset].TFAE := by
  have h21 : (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) →
      dissipationNumber G = ⊤ := by
    rintro (h | h)
    · exact dissipationNumber_eq_top_of_accumulates h dissipationNumber_cycleFive
    · exact dissipationNumber_eq_top_of_accumulates h dissipationNumber_netGraph
  have h13 : dissipationNumber G = ⊤ → 6 ≤ #G.edgeFinset := by
    intro hinf
    by_contra! hlt
    exact not_dissipationNumber_eq_top_of_diam_four_le_five hdiam (Nat.lt_succ_iff.mp hlt) hinf
  have h32 : 6 ≤ #G.edgeFinset →
      (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) :=
    fun hcard ↦ (infinite_and_accumulates_of_diam_four_six_le_edges hdiam hcard).2
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

/-- For any finite graph `G` with `G.diam = 4`, `d(G) = ⊤` if and only if `G` accumulates
`cycleGraph 5` or `netGraph`. -/
theorem diam_four_dissipationNumber_eq_top_iff_accumulates {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hdiam : G.diam = 4) :
    dissipationNumber G = ⊤ ↔ Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  exact (diam_four_tfae G hdiam).out 1 2

/-- For any graph `G` with finite edge set and `G.diam = 4`, `d(G) = ⊤` if and only if
`6 ≤ #G.edgeFinset`. -/
theorem diam_four_dissipationNumber_eq_top_iff_card_edgeFinset {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hdiam : G.diam = 4) :
    dissipationNumber G = ⊤ ↔ 6 ≤ #G.edgeFinset :=
  (diam_four_tfae G hdiam).out 1 3

/-- For any graph `G` with finite edge set and `G.diam = 4`, `G` accumulates `cycleGraph 5` or
`netGraph` if and only if `6 ≤ #G.edgeFinset`. -/
theorem diam_four_accumulates_iff_card_edgeFinset {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hdiam : G.diam = 4) :
    (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph) ↔ 6 ≤ #G.edgeFinset :=
  (diam_four_tfae G hdiam).out 2 3

end DiamFour

end

end Papers.arxiv_2205_01796
