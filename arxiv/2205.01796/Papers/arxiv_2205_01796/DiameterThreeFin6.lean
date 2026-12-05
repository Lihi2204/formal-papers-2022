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
public import Papers.arxiv_2205_01796.DiameterFourFive

import Mathlib.Tactic.FinCases

/-!
# Diameter-3 Six-Vertex Classification and Reindexing Helpers

This module provides concrete six-edge diameter-`3` graphs `(h)` and `(j)` from Figure
`\ref{fig:diam3-6edges}`, shared reindexing/distance helpers for diameter-`3` graphs, and the
classification `fin6_diam_three_classify` of connected `6`-vertex diameter-`3` graphs with at most
`6` edges from Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), built
on canonical `SimpleGraph` carriers under standard Lean axioms.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 4.3):
  - Figure `\ref{fig:diam3-6edges}` (`(h)` and `(j)`): `diam3SixEdgesH`, `diam3SixEdgesJ`,
    `infinite_and_accumulates_diam3SixEdgesH`, `infinite_and_accumulates_diam3SixEdgesJ`.
  - Six-vertex case of `\ref{fig:diam=3, 5 edges}` and `\ref{fig:diam3-6edges}`:
    `fin6_diam_three_classify`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

/-- The `6`-vertex diameter-`3`, `6`-edge graph `(h)` (`C_4` `0-1-2-4-0` with adjacent pendant
leaves `1-5` and `2-3`). -/
@[expose] public def diam3SixEdgesH : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(1, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- The `6`-vertex diameter-`3`, `6`-edge graph `(j)` (`C_5` `0-1-2-3-4-0` with leaf `4-5`). -/
@[expose] public def diam3SixEdgesJ : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

public section

@[simp] theorem diam3SixEdgesH_adj {u v : Fin 6} :
    diam3SixEdgesH.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(1, 5) := Iff.rfl

/-- Decidable adjacency instance for `diam3SixEdgesH`. -/
instance instDecidableRelDiam3SixEdgesH : DecidableRel diam3SixEdgesH.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3SixEdgesH_adj

@[simp] theorem diam3SixEdgesJ_adj {u v : Fin 6} :
    diam3SixEdgesJ.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) := Iff.rfl

/-- Decidable adjacency instance for `diam3SixEdgesJ`. -/
instance instDecidableRelDiam3SixEdgesJ : DecidableRel diam3SixEdgesJ.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3SixEdgesJ_adj

/-! ### 1. Infinite Dissipation for Graphs `(h)` and `(j)` -/

/-- `diam3SixEdgesH` contains `pathGraph 6`. -/
theorem isContained_pathGraph6_diam3SixEdgesH : pathGraph 6 ⊑ diam3SixEdgesH :=
  ⟨⟨⟨![5, 1, 0, 4, 2, 3], fun {a b} h ↦ by
      fin_cases a <;> fin_cases b <;> revert h <;> decide⟩, by decide⟩⟩

/-- `diam3SixEdgesH` has infinite dissipation number and accumulates `cycleGraph 5`. -/
theorem infinite_and_accumulates_diam3SixEdgesH :
    dissipationNumber diam3SixEdgesH = ⊤ ∧ Accumulates diam3SixEdgesH (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_pathGraph6
    (IsContained.isSnippedSubgraph isContained_pathGraph6_diam3SixEdgesH)

/-- `diam3SixEdgesJ` contains `cycleGraph 5`. -/
theorem isContained_cycleFive_diam3SixEdgesJ : cycleGraph 5 ⊑ diam3SixEdgesJ :=
  ⟨⟨⟨Fin.castSucc, fun {a b} h ↦ by
      fin_cases a <;> fin_cases b <;> revert h <;> decide⟩, Fin.castSucc_injective 5⟩⟩

/-- `diam3SixEdgesJ` has infinite dissipation number and accumulates `cycleGraph 5`. -/
theorem infinite_and_accumulates_diam3SixEdgesJ :
    dissipationNumber diam3SixEdgesJ = ⊤ ∧ Accumulates diam3SixEdgesJ (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_cycleFive
    (IsContained.isSnippedSubgraph isContained_cycleFive_diam3SixEdgesJ)

/-! ### 2. Shared Reindexing and Distance Infrastructure -/

/-- A nonempty graph of diameter `3` is connected, has all distances `≤ 3`, and contains an
isometric induced `pathGraph 4`. -/
theorem connected_diam_three_facts {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hdiam : G.diam = 3) : G.Connected ∧ (∀ u v : V, G.dist u v ≤ 3) ∧
      ∃ f : pathGraph 4 ↪g G,
        ∀ i j : Fin 4, G.dist (f i) (f j) = (max i j).val - (min i j).val := by
  have hconn : G.Connected := connected_of_diam_pos (by omega)
  exact ⟨hconn, fun _ _ ↦ hdiam ▸ dist_le_diam (ediam_ne_top_of_diam_ne_zero (by omega)),
    exists_pathGraph_embedding_of_le_diam hconn (by omega)⟩

/-- Extend a `Fin k` embedding into `V` and an equivalence from `Fin (N - k)` to its complement
to an equivalence `Fin N ≃ V`. -/
noncomputable def extendEquiv {V : Type*} {k N : ℕ} (hk : k ≤ N) (ι : Fin k ↪ V)
    (eR : Fin (N - k) ≃ {v : V // v ∉ Set.range ι}) : Fin N ≃ V :=
  let fn : Fin N → V := fun i ↦
    if hi : i.val < k then ι ⟨i.val, hi⟩ else (eR ⟨i.val - k, by omega⟩).1
  Equiv.ofBijective fn
    ⟨fun a b hab ↦ by
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
        simp only [fn, ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (congrArg (Fin.val (n := k)) (ι.injective hab))
      · exact ((eR _).2 ⟨_, hab⟩).elim
      · exact ((eR _).2 ⟨_, hab.symm⟩).elim
      · have hv := congrArg Fin.val (eR.injective (Subtype.ext hab)); dsimp at hv
        exact Fin.ext (by omega),
     fun v ↦ by
      classical
      by_cases hv : v ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hv; exact ⟨⟨a.val, by omega⟩, by simp [fn, a.isLt]⟩
      · let j := eR.symm ⟨v, hv⟩; exact ⟨⟨j.val + k, by omega⟩, by
          simp only [fn, show ¬ j.val + k < k by omega, ↓reduceDIte]
          rw [show (⟨j.val + k - k, by omega⟩ : Fin (N - k)) = j from
            Fin.ext (Nat.add_sub_cancel j.val k)]
          exact congrArg Subtype.val (eR.apply_symm_apply ⟨v, hv⟩)⟩⟩

/-- Evaluation of `extendEquiv` on indices strictly below `k`. -/
theorem extendEquiv_lt {V : Type*} {k N : ℕ} (hk : k ≤ N) (ι : Fin k ↪ V)
    (eR : Fin (N - k) ≃ {v : V // v ∉ Set.range ι}) (i : Fin k) :
    extendEquiv hk ι eR ⟨i.val, by omega⟩ = ι i := by
  change (if hi : i.val < k then ι ⟨i.val, hi⟩ else _) = ι i; simp [i.isLt]

/-- Evaluation of `extendEquiv` on indices at least `k`. -/
theorem extendEquiv_ge {V : Type*} {k N : ℕ} (hk : k ≤ N) (ι : Fin k ↪ V)
    (eR : Fin (N - k) ≃ {v : V // v ∉ Set.range ι}) {i : Fin N} (hi : ¬ i.val < k) :
    extendEquiv hk ι eR i = (eR ⟨i.val - k, by omega⟩).1 := by
  change (if hi' : i.val < k then _ else (eR ⟨i.val - k, by omega⟩).1) = _; simp [hi]

/-- Reindex a finite `n`-vertex graph containing an induced `pathGraph 4` so that the path sits on
the initial vertices `0, 1, 2, 3 : Fin n`. -/
theorem reindex_path4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : pathGraph 4 ↪g G) {n : ℕ} (hn : Fintype.card V = n) (h4 : 4 ≤ n) :
    ∃ (G' : SimpleGraph (Fin n)) (e : G' ≃g G),
      (∀ i j : Fin 4,
        G'.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (pathGraph 4).Adj i j) ∧
      (∀ i : Fin 4, e ⟨i.val, by omega⟩ = f i) := by
  classical
  let eRange : Fin 4 ≃ {v : V // v ∈ Set.range f} := Equiv.ofBijective (fun i ↦ ⟨f i, i, rfl⟩)
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  have hR_card : Fintype.card {v : V // v ∉ Set.range f} = n - 4 := by
    have hsum := Fintype.card_subtype_compl (fun v : V ↦ v ∈ Set.range f)
    have hrange := (Fintype.card_congr eRange).symm.trans (Fintype.card_fin 4)
    omega
  let eqv := extendEquiv h4 f.toEmbedding (Fintype.equivFinOfCardEq hR_card).symm
  let e : G.comap eqv ≃g G := { toEquiv := eqv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hfe : ∀ i : Fin 4, e ⟨i.val, by omega⟩ = f i := extendEquiv_lt h4 f.toEmbedding _
  exact ⟨G.comap eqv, e, fun i j ↦ by
    change G.Adj (e _) (e _) ↔ _; rw [hfe i, hfe j, f.map_adj_iff], hfe⟩

/-- Two vertices at graph distance `3` cannot have a common neighbor. -/
theorem not_dist3_of_common {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hd : G.dist a b = 3) (hac : G.Adj a c) (hcb : G.Adj c b) : False := by
  have := dist_le (Walk.cons hac (Walk.cons hcb .nil))
  simp at this
  omega

/-- Lower bound on `G.dist u w` when `u ≠ w` and `v` is the unique neighbor of `u`. -/
theorem le_dist_of_unique_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v w : V} (huw : u ≠ w) (huniq : ∀ x : V, G.Adj u x → x = v) :
    1 + G.dist v w ≤ G.dist u w := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact (huw rfl).elim
  | @cons _ x _ hux q =>
    obtain rfl := huniq x hux; have := dist_le q; simp only [Walk.length_cons] at hp; omega

/-- A pendant vertex `u` with unique neighbor `v` within distance `3` of `z ≠ u, v` reaches `z`
via some neighbor `x ≠ u` of `v` with `x = z` or `G.Adj x z`. -/
theorem two_step_pendant_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v z : V} (hu_uniq : ∀ y : V, G.Adj u y → y = v)
    (huz : u ≠ z) (hvz : v ≠ z) (hd : G.dist u z ≤ 3) :
    ∃ x : V, x ≠ u ∧ G.Adj v x ∧ (x = z ∨ G.Adj x z) := by
  obtain ⟨p, hp⟩ := hconn.exists_path_of_dist u z
  cases p with
  | nil => exact (huz rfl).elim
  | @cons _ y _ huy q =>
    obtain rfl := hu_uniq y huy
    cases q with
    | nil => exact (hvz rfl).elim
    | @cons _ x _ hvx r =>
      have hxu : x ≠ u := fun h ↦ by
        subst h; have hnd := hp.1.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (by simp)
      refine ⟨x, hxu, hvx, ?_⟩
      cases r with
      | nil => exact Or.inl rfl
      | @cons _ w _ hxw s => cases s with
        | nil => exact Or.inr hxw | cons _ _ => simp only [Walk.length_cons] at hp; omega

/-- Build an isomorphism `Nonempty (G ≃g H)` from mutually inverse maps checking `u < v`. -/
theorem finIso {n : ℕ} (G H : SimpleGraph (Fin n)) (toF invF : Fin n → Fin n)
    (hL : ∀ i, invF (toF i) = i := by decide) (hR : ∀ i, toF (invF i) = i := by decide)
    (hM : ∀ u v : Fin n, u < v → (H.Adj (toF u) (toF v) ↔ G.Adj u v)) : Nonempty (G ≃g H) :=
  ⟨{ toEquiv := ⟨toF, invF, hL, hR⟩
     map_rel_iff' := fun {u v} ↦ by
       change H.Adj (toF u) (toF v) ↔ G.Adj u v
       rcases lt_trichotomy u v with huv | rfl | hvu
       · exact hM u v huv
       · simp
       · simpa only [adj_comm] using hM v u hvu }⟩

/-- Equality of two graphs on `Fin n` from agreement on ordered pairs `a < b`. -/
theorem fin_graph_eq_of_lt {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hlt : ∀ a b : Fin n, a < b → (G.Adj a b ↔ H.Adj a b)) : G = H := by
  ext u v; rcases lt_trichotomy u v with h | rfl | h
  · exact hlt u v h
  · simp
  · simpa only [adj_comm] using hlt v u h

/-- Constraints on the adjacency of a vertex `a4` to an induced path `a0, a1, a2, a3` when
`G.dist a0 a3 = 3` and `G.diam ≤ 3`. -/
theorem fin_four_nbrs_valid {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hdist : ∀ u v : Fin n, G.dist u v ≤ 3) (a0 a1 a2 a3 a4 : Fin n) (hd03 : G.dist a0 a3 = 3)
    (hne0 : a4 ≠ a0) (hne3 : a4 ≠ a3)
    (h4 : ∀ x : Fin n, G.Adj a4 x → x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3) :
    (G.Adj a0 a4 ∨ G.Adj a1 a4 ∨ G.Adj a2 a4 ∨ G.Adj a3 a4) ∧
    ¬ (G.Adj a0 a4 ∧ ¬ G.Adj a1 a4 ∧ ¬ G.Adj a2 a4 ∧ ¬ G.Adj a3 a4) ∧
    ¬ (¬ G.Adj a0 a4 ∧ ¬ G.Adj a1 a4 ∧ ¬ G.Adj a2 a4 ∧ G.Adj a3 a4) ∧
    ¬ (G.Adj a0 a4 ∧ G.Adj a3 a4) := by
  have hp {a b : Fin n} (h4b : a4 ≠ b) (hd : G.dist a b = 3)
      (hu : ∀ x : Fin n, G.Adj a4 x → x = a) : False := by
    have := le_dist_of_unique_adj hconn h4b hu; have := hdist a4 b; omega
  refine ⟨?_, ?_, ?_, fun ⟨a, b⟩ ↦ not_dist3_of_common hd03 a b.symm⟩
  · obtain ⟨p⟩ := hconn a4 a0; cases p with
    | nil => exact (hne0 rfl).elim
    | @cons _ x _ hx _ => rcases h4 x hx with rfl | rfl | rfl | rfl <;> tauto
  · rintro ⟨_, n1, n2, n3⟩; refine hp hne3 hd03 fun x hx ↦ ?_
    rcases h4 x hx with rfl | rfl | rfl | rfl <;> tauto
  · rintro ⟨n0, n1, n2, _⟩; refine hp hne0 (by rw [dist_comm]; exact hd03) fun x hx ↦ ?_
    rcases h4 x hx with rfl | rfl | rfl | rfl <;> tauto

/-- Translate induced `pathGraph 4` adjacency on `Fin n` to explicit `< 4` bounds. -/
theorem path4_fin_adj {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hP : ∀ i j : Fin 4, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (pathGraph 4).Adj i j)
    (a b : Fin n) (ha : a.val < 4) (hb : b.val < 4) :
    G.Adj a b ↔ (pathGraph 4).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  convert hP ⟨a.val, ha⟩ ⟨b.val, hb⟩ using 2

/-- Boolean reflections for four propositions. -/
theorem bools4 (p0 p1 p2 p3 : Prop) :
    ∃ b0 b1 b2 b3 : Bool, (p0 ↔ b0 = true) ∧ (p1 ↔ b1 = true) ∧
      (p2 ↔ b2 = true) ∧ (p3 ↔ b3 = true) := by
  classical exact ⟨decide p0, decide p1, decide p2, decide p3, by simp, by simp, by simp, by simp⟩

/-- Any walk starting in `S` and ending outside `S` crosses a boundary edge. -/
theorem exists_boundary_edge_of_walk' {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {x y : V}, G.Walk x y → x ∈ S → y ∉ S → ∃ u v : V, G.Adj u v ∧ u ∈ S ∧ v ∉ S
  | _, _, .nil, hx, hy => (hy hx).elim
  | x, _, .cons (v := u) h q, hx, hy => by
    classical
    exact if hu : u ∈ S then exists_boundary_edge_of_walk' S q hu hy else ⟨x, u, h, hx, hu⟩

end

/-! ### 3. Six-Vertex Diameter-3 Classification (`#E ≤ 6`) -/

private def adjPairs {n : ℕ} (pairs : List (Bool × Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ p ∈ pairs, p.1 = true ∧ (p.2 = (u, v) ∨ p.2 = (v, u))
  symm := ⟨fun _ _ ⟨hne, p, hp, hb, h⟩ ↦ ⟨hne.symm, p, hp, hb, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private local instance instDecidableRelAdjPairs {n : ℕ} (pairs : List (Bool × Fin n × Fin n)) :
    DecidableRel (adjPairs pairs).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ p ∈ pairs, p.1 = true ∧ (p.2 = (u, v) ∨ p.2 = (v, u))))

private def Fin6Target : Fin 10 → SimpleGraph (Fin 6)
  | 0 => broomGraph 3 | 1 => hShape | 2 => diam3SixEdgesB | 3 => diam3SixEdgesC
  | 4 => bugGraph | 5 => pendulumGraph | 6 => diam3SixEdgesH | 7 => netGraph
  | 8 => diam3SixEdgesJ | 9 => cycleGraph 6

private local instance instDecidableRelFin6Target : ∀ k : Fin 10, DecidableRel (Fin6Target k).Adj
  | 0 => inferInstanceAs (DecidableRel (broomGraph 3).Adj)
  | 1 => inferInstanceAs (DecidableRel hShape.Adj)
  | 2 => inferInstanceAs (DecidableRel diam3SixEdgesB.Adj)
  | 3 => inferInstanceAs (DecidableRel diam3SixEdgesC.Adj)
  | 4 => inferInstanceAs (DecidableRel bugGraph.Adj)
  | 5 => inferInstanceAs (DecidableRel pendulumGraph.Adj)
  | 6 => inferInstanceAs (DecidableRel diam3SixEdgesH.Adj)
  | 7 => inferInstanceAs (DecidableRel netGraph.Adj)
  | 8 => inferInstanceAs (DecidableRel diam3SixEdgesJ.Adj)
  | 9 => inferInstanceAs (DecidableRel (cycleGraph 6).Adj)

private def IsDiam3Fin6Target (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ k : Fin 10, Nonempty (G ≃g Fin6Target k)

private lemma isDiam3Fin6Target_of_iso {G₁ G₂ : SimpleGraph (Fin 6)} (e : G₁ ≃g G₂)
    (h : IsDiam3Fin6Target G₂) : IsDiam3Fin6Target G₁ :=
  let ⟨k, ⟨f⟩⟩ := h; ⟨k, ⟨e.trans f⟩⟩

private abbrev fin6OfBools (b0 b1 b2 b3 c0 c1 c2 c3 c45 : Bool) : SimpleGraph (Fin 6) :=
  adjPairs [(true, 0, 1), (true, 1, 2), (true, 2, 3),
    (b0, 0, 4), (b1, 1, 4), (b2, 2, 4), (b3, 3, 4),
    (c0, 0, 5), (c1, 1, 5), (c2, 2, 5), (c3, 3, 5), (c45, 4, 5)]

private lemma fin6_eq_bools {G : SimpleGraph (Fin 6)} (b0 b1 b2 b3 c0 c1 c2 c3 c45 : Bool)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    (h0 : G.Adj 0 4 ↔ b0 = true) (h1 : G.Adj 1 4 ↔ b1 = true)
    (h2 : G.Adj 2 4 ↔ b2 = true) (h3 : G.Adj 3 4 ↔ b3 = true)
    (k0 : G.Adj 0 5 ↔ c0 = true) (k1 : G.Adj 1 5 ↔ c1 = true)
    (k2 : G.Adj 2 5 ↔ c2 = true) (k3 : G.Adj 3 5 ↔ c3 = true) (k45 : G.Adj 4 5 ↔ c45 = true) :
    G = fin6OfBools b0 b1 b2 b3 c0 c1 c2 c3 c45 := by
  refine fin_graph_eq_of_lt fun a b hab ↦ ?_
  have hP' : ∀ i j : Fin 4,
      G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (pathGraph 4).Adj i j := hP
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
  all_goals first
    | (rw [path4_fin_adj (by decide) hP' _ _ (by decide) (by decide)]
       simp [fin6OfBools, adjPairs, pathGraph_adj, Fin.ext_iff])
    | simp [fin6OfBools, adjPairs, Prod.mk.injEq, Fin.ext_iff,
        h0, h1, h2, h3, k0, k1, k2, k3, k45]

private lemma fin6_iso_of_eq {G H : SimpleGraph (Fin 6)} (hG : G = H) (k : Fin 10)
    (p q : Fin 6 → Fin 6) (hL : ∀ i, q (p i) = i := by decide)
    (hR : ∀ i, p (q i) = i := by decide)
    (hM : ∀ u v : Fin 6, u < v → ((Fin6Target k).Adj (p u) (p v) ↔ H.Adj u v) := by decide) :
    IsDiam3Fin6Target G := ⟨k, hG ▸ finIso _ _ p q hL hR hM⟩

private lemma fin6_no_three {G : SimpleGraph (Fin 6)}
    (hc4 : ∀ s : Finset (Fin 4), (∀ i ∈ s, G.Adj (i.castAdd 2) 4) → #s ≤ 2) :
    ¬ (G.Adj 0 4 ∧ G.Adj 1 4 ∧ G.Adj 2 4) ∧ ¬ (G.Adj 1 4 ∧ G.Adj 2 4 ∧ G.Adj 3 4) := by
  have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ¬ (G.Adj (a.castAdd 2) 4 ∧ G.Adj (b.castAdd 2) 4 ∧ G.Adj (c.castAdd 2) 4) :=
    fun a b c hab hac hbc ⟨ha, hb, hc⟩ ↦ by
      have := hc4 {a, b, c} fun i hi ↦ by
        simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> assumption
      rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
        card_singleton] at this; omega
  exact ⟨h3 0 1 2 (by decide) (by decide) (by decide),
    h3 1 2 3 (by decide) (by decide) (by decide)⟩

private lemma fin6_no45_canon {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    (hn45 : ¬ G.Adj 4 5) (hc5 : ∀ i : Fin 4, G.Adj (i.castAdd 2) 5 ↔ i = 1)
    (hc4 : ∀ s : Finset (Fin 4), (∀ i ∈ s, G.Adj (i.castAdd 2) 4) → #s ≤ 2) :
    IsDiam3Fin6Target G := by
  classical
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ :=
    bools4 (G.Adj 0 4) (G.Adj 1 4) (G.Adj 2 4) (G.Adj 3 4)
  have hG := fin6_eq_bools b0 b1 b2 b3 false true false false false hP hb0 hb1 hb2 hb3
    (by simpa using hc5 0) (by simpa using hc5 1) (by simpa using hc5 2)
    (by simpa using hc5 3) (by simp [hn45])
  obtain ⟨hc3, hc3'⟩ := fin6_no_three hc4
  obtain ⟨hne, h40, h43, h03⟩ := fin_four_nbrs_valid hconn hdist 0 1 2 3 4 hd03
    (by decide) (by decide) fun x hx ↦ by
      fin_cases x <;> first | exact (G.loopless.irrefl _ hx).elim | exact (hn45 hx).elim | tauto
  simp only [hb0, hb1, hb2, hb3] at hne h40 h43 h03 hc3 hc3'
  rcases Bool.dichotomy b0 with rfl | rfl <;> rcases Bool.dichotomy b1 with rfl | rfl <;>
    rcases Bool.dichotomy b2 with rfl | rfl <;> rcases Bool.dichotomy b3 with rfl | rfl
  all_goals try exact False.elim (by revert hne h40 h43 h03 hc3 hc3'; decide)
  · exact fin6_iso_of_eq hG 1 ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4]
  · exact fin6_iso_of_eq hG 5 ![1, 0, 3, 4, 5, 2] ![1, 0, 5, 2, 3, 4]
  · exact fin6_iso_of_eq hG 0 ![3, 0, 1, 2, 4, 5] ![1, 2, 3, 0, 4, 5]
  · exact fin6_iso_of_eq hG 4 ![4, 0, 1, 2, 3, 5] ![1, 2, 3, 4, 0, 5]
  · exact fin6_iso_of_eq hG 3 id id
  · exact fin6_iso_of_eq hG 6 id id
  · exact fin6_iso_of_eq hG 2 id id

private lemma fin6_adj45_two_zero {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    (h45 : G.Adj 4 5) (hc5 : ∀ i : Fin 4, ¬ G.Adj (i.castAdd 2) 5)
    (hc4 : ∀ s : Finset (Fin 4), (∀ i ∈ s, G.Adj (i.castAdd 2) 4) → #s ≤ 2) :
    IsDiam3Fin6Target G := by
  classical
  have huniq5 (y : Fin 6) (hy : G.Adj 5 y) : y = 4 := by
    by_contra hy4
    have hylt : y.val < 4 := by
      have := y.isLt; have := Fin.val_ne_of_ne hy4
      have := Fin.val_ne_of_ne (G.ne_of_adj hy).symm; omega
    exact hc5 ⟨y.val, hylt⟩ hy.symm
  obtain ⟨x0, hx05, hx04, hx0d⟩ := two_step_pendant_dist hconn huniq5
    (by decide : (5 : Fin 6) ≠ 0) (by decide : (4 : Fin 6) ≠ 0) (hdist 5 0)
  obtain ⟨x3, hx35, hx34, hx3d⟩ := two_step_pendant_dist hconn huniq5
    (by decide : (5 : Fin 6) ≠ 3) (by decide : (4 : Fin 6) ≠ 3) (hdist 5 3)
  have hn : ¬ G.Adj 2 0 ∧ ¬ G.Adj 3 0 ∧ ¬ G.Adj 0 3 ∧ ¬ G.Adj 1 3 :=
    ⟨fun h ↦ absurd ((hP 2 0).mp h) (by decide), fun h ↦ absurd ((hP 3 0).mp h) (by decide),
     fun h ↦ absurd ((hP 0 3).mp h) (by decide), fun h ↦ absurd ((hP 1 3).mp h) (by decide)⟩
  have h401 : G.Adj 0 4 ∨ G.Adj 1 4 := match x0, hx05, hx04, hx0d with
    | 0, _, h, _ => Or.inl h.symm | 1, _, h, _ => Or.inr h.symm
    | 2, _, _, d => (hn.1 (d.resolve_left (by decide))).elim
    | 3, _, _, d => (hn.2.1 (d.resolve_left (by decide))).elim
    | 4, _, h, _ => (G.loopless.irrefl _ h).elim | 5, h, _, _ => (h rfl).elim
  have h423 : G.Adj 2 4 ∨ G.Adj 3 4 := match x3, hx35, hx34, hx3d with
    | 0, _, _, d => (hn.2.2.1 (d.resolve_left (by decide))).elim
    | 1, _, _, d => (hn.2.2.2 (d.resolve_left (by decide))).elim
    | 2, _, h, _ => Or.inl h.symm | 3, _, h, _ => Or.inr h.symm
    | 4, _, h, _ => (G.loopless.irrefl _ h).elim | 5, h, _, _ => (h rfl).elim
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ :=
    bools4 (G.Adj 0 4) (G.Adj 1 4) (G.Adj 2 4) (G.Adj 3 4)
  have hG := fin6_eq_bools b0 b1 b2 b3 false false false false true hP hb0 hb1 hb2 hb3
    (by simpa using hc5 0) (by simpa using hc5 1) (by simpa using hc5 2)
    (by simpa using hc5 3) (by simp [h45])
  obtain ⟨hc3, hc3'⟩ := fin6_no_three hc4
  have h03 : ¬ (G.Adj 0 4 ∧ G.Adj 3 4) := fun ⟨a0, a3⟩ ↦ not_dist3_of_common hd03 a0 a3.symm
  simp only [hb0, hb1, hb2, hb3] at h401 h423 h03 hc3 hc3'
  rcases Bool.dichotomy b0 with rfl | rfl <;> rcases Bool.dichotomy b1 with rfl | rfl <;>
    rcases Bool.dichotomy b2 with rfl | rfl <;> rcases Bool.dichotomy b3 with rfl | rfl
  all_goals try exact False.elim (by revert h401 h423 h03 hc3 hc3'; decide)
  · exact fin6_iso_of_eq hG 6 ![5, 1, 0, 4, 2, 3] ![2, 1, 4, 5, 3, 0]
  · exact fin6_iso_of_eq hG 7 ![3, 0, 1, 4, 2, 5] ![1, 2, 4, 0, 3, 5]
  · exact fin6_iso_of_eq hG 6 ![4, 0, 1, 5, 2, 3] ![1, 2, 4, 5, 0, 3]

private lemma fin6_dist_ge_four {G : SimpleGraph (Fin 6)} (hconn : G.Connected)
    (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) {u v a b z : Fin 6}
    (huz : u ≠ z) (hvz : v ≠ z) (hda : G.dist a z = 3) (hbz : b ≠ z) (hnbz : ¬ G.Adj b z)
    (hu : ∀ x : Fin 6, G.Adj u x → x = a ∨ x = v)
    (hv : ∀ x : Fin 6, G.Adj v x → x = u ∨ x = a ∨ x = b) : False := by
  have hge : 4 ≤ G.dist u z := by
    obtain ⟨p, hp⟩ := hconn.exists_path_of_dist u z
    cases p with
    | nil => exact (huz rfl).elim
    | @cons _ x _ hux q =>
      rcases hu x hux with rfl | rfl
      · have := dist_le q; simp only [Walk.length_cons] at hp; omega
      · cases q with
        | nil => exact (hvz rfl).elim
        | @cons _ y _ hvy r =>
          rcases hv y hvy with rfl | rfl | rfl
          · have hnd := hp.1.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd; exact (hnd.1 (by simp)).elim
          · have := dist_le r; simp only [Walk.length_cons] at hp; omega
          · have := hconn.one_lt_dist_of_ne_of_not_adj hbz hnbz
            have := dist_le r; simp only [Walk.length_cons] at hp; omega
  have := hdist u z; omega

private lemma fin6_adj45_one_one {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    (h45 : G.Adj 4 5) {i j : Fin 4} (hij : i ≤ j)
    (hi : ∀ k : Fin 4, G.Adj (k.castAdd 2) 4 ↔ k = i)
    (hj : ∀ k : Fin 4, G.Adj (k.castAdd 2) 5 ↔ k = j) : IsDiam3Fin6Target G := by
  have hu_adj : ∀ {u v : Fin 6} {c : Fin 4},
      (∀ x : Fin 6, x ≠ u → x ≠ v → ∃ k : Fin 4, k.castAdd 2 = x) →
      (∀ k : Fin 4, G.Adj (k.castAdd 2) u ↔ k = c) →
      ∀ x : Fin 6, G.Adj u x → x = c.castAdd 2 ∨ x = v := fun {u v} {c} hx4 hc x hx ↦ by
    by_cases hxv : x = v
    · exact Or.inr hxv
    · obtain ⟨k, rfl⟩ := hx4 x (G.ne_of_adj hx).symm hxv
      exact Or.inl (congrArg (Fin.castAdd 2) ((hc k).mp hx.symm))
  have hlt45 (x : Fin 6) (hx4 : x ≠ 4) (hx5 : x ≠ 5) : ∃ k : Fin 4, k.castAdd 2 = x := by
    have hxlt : x.val < 4 := by
      have := x.isLt; have := Fin.val_ne_of_ne hx4; have := Fin.val_ne_of_ne hx5; omega
    exact ⟨⟨x.val, hxlt⟩, Fin.ext rfl⟩
  have hu4 := hu_adj hlt45 hi; have hu5 := hu_adj (fun x h5 h4 ↦ hlt45 x h4 h5) hj
  have hi' (x : Fin 4) : G.Adj (x.castAdd 2) 4 ↔ (i == x) = true :=
    (hi x).trans (by rw [beq_iff_eq, eq_comm])
  have hj' (x : Fin 4) : G.Adj (x.castAdd 2) 5 ↔ (j == x) = true :=
    (hj x).trans (by rw [beq_iff_eq, eq_comm])
  have hG := fin6_eq_bools _ _ _ _ _ _ _ _ true hP
    (hi' 0) (hi' 1) (hi' 2) (hi' 3) (hj' 0) (hj' 1) (hj' 2) (hj' 3) (by simp [h45])
  fin_cases i <;> fin_cases j <;> try exact False.elim (by revert hij; decide)
  · exact (fin6_dist_ge_four hconn hdist (by decide) (by decide) hd03 (by decide)
      (fun h ↦ absurd ((hP 0 3).mp h) (by decide)) hu4 fun x hx ↦
        (hu5 x hx).elim (fun h ↦ Or.inr (Or.inl h)) Or.inl).elim
  · exact (fin6_dist_ge_four hconn hdist (by decide) (by decide) hd03 (by decide)
      (fun h ↦ absurd ((hP 1 3).mp h) (by decide)) hu4 fun x hx ↦
        (hu5 x hx).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl).elim
  · exact fin6_iso_of_eq hG 8 ![2, 3, 4, 5, 1, 0] ![5, 4, 0, 1, 2, 3]
  · exact fin6_iso_of_eq hG 9 ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4]
  · exact fin6_iso_of_eq hG 2 ![5, 1, 2, 3, 0, 4] ![4, 1, 2, 3, 5, 0]
  · exact fin6_iso_of_eq hG 6 ![5, 1, 2, 3, 0, 4] ![4, 1, 2, 3, 5, 0]
  · exact fin6_iso_of_eq hG 8 ![5, 4, 3, 2, 0, 1] ![4, 5, 3, 2, 1, 0]
  · exact fin6_iso_of_eq hG 2 ![3, 2, 1, 5, 0, 4] ![4, 2, 1, 0, 5, 3]
  · exact (fin6_dist_ge_four hconn hdist (by decide) (by decide) (by rw [dist_comm]; exact hd03)
      (by decide) (fun h ↦ absurd ((hP 2 0).mp h) (by decide)) hu5 fun x hx ↦
        (hu4 x hx).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl).elim
  · exact (fin6_dist_ge_four hconn hdist (by decide) (by decide) (by rw [dist_comm]; exact hd03)
      (by decide) (fun h ↦ absurd ((hP 3 0).mp h) (by decide)) hu4 fun x hx ↦
        (hu5 x hx).elim (fun h ↦ Or.inr (Or.inl h)) Or.inl).elim

private lemma fin6_stay_absurd {G : SimpleGraph (Fin 6)} (hconn : G.Connected)
    (h4 : ∀ i : Fin 4, ¬ G.Adj (i.castAdd 2) 4)
    (h5 : ∀ i : Fin 4, ¬ G.Adj (i.castAdd 2) 5) : False := by
  obtain ⟨p⟩ := hconn 4 0
  obtain ⟨u, v, huv, hu, hv⟩ :=
    exists_boundary_edge_of_walk' ({4, 5} : Set (Fin 6)) p (by simp) (by simp)
  have hvlt : v.val < 4 := by
    have := v.isLt; have := Fin.val_ne_of_ne (fun h : v = 4 ↦ hv (by simp [h]))
    have := Fin.val_ne_of_ne (fun h : v = 5 ↦ hv (by simp [h])); omega
  rcases hu with rfl | rfl
  · exact h4 ⟨v.val, hvlt⟩ huv.symm
  · exact h5 ⟨v.val, hvlt⟩ huv.symm

private lemma fin6_pendant_absurd {G : SimpleGraph (Fin 6)} (hconn : G.Connected)
    {u : Fin 6} (hu0 : u ≠ 0) (hu45 : ¬ G.Adj 4 5) (huniq : ∀ i : Fin 4, ¬ G.Adj (i.castAdd 2) u)
    (hu4 : u = 4 ∨ u = 5) : False := by
  obtain ⟨p⟩ := hconn u 0
  obtain ⟨x, v, hxv, hx, _⟩ := exists_boundary_edge_of_walk' ({u} : Set (Fin 6)) p rfl hu0.symm
  have hxu : x = u := hx; subst hxu
  have hvlt : v.val < 4 := by
    have := v.isLt
    have := Fin.val_ne_of_ne (fun h : v = 4 ↦ by
      rcases hu4 with rfl | rfl <;> [exact hxv.ne h.symm; exact hu45 (h ▸ hxv.symm)])
    have := Fin.val_ne_of_ne (fun h : v = 5 ↦ by
      rcases hu4 with rfl | rfl <;> [exact hu45 (h ▸ hxv); exact hxv.ne h.symm])
    omega
  exact huniq ⟨v.val, hvlt⟩ hxv.symm

private lemma fin6_classify {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    [Fintype G.edgeSet] (hcard : #G.edgeFinset ≤ 6) : IsDiam3Fin6Target G := by
  classical
  let A : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ G.Adj (i.castAdd 2) 4
  let B : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ G.Adj (i.castAdd 2) 5
  let P₀ : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(2, 3)}
  let E₄ : Finset (Sym2 (Fin 6)) := A.image fun i ↦ s(i.castAdd 2, 4)
  let E₅ : Finset (Sym2 (Fin 6)) := B.image fun i ↦ s(i.castAdd 2, 5)
  have h4_dec : Function.Injective (fun i : Fin 4 ↦ s(i.castAdd 2, (4 : Fin 6))) ∧
      (∀ i : Fin 4, s(i.castAdd 2, (4 : Fin 6)) ∉ P₀ ∧
        s(i.castAdd 2, (4 : Fin 6)) ≠ s(4, 5)) := by decide
  have h5_dec : Function.Injective (fun i : Fin 4 ↦ s(i.castAdd 2, (5 : Fin 6))) ∧
      (∀ i : Fin 4, s(i.castAdd 2, (5 : Fin 6)) ∉ P₀ ∧ s(i.castAdd 2, (5 : Fin 6)) ≠ s(4, 5) ∧
        ∀ j : Fin 4, s(i.castAdd 2, (5 : Fin 6)) ≠ s(j.castAdd 2, (4 : Fin 6))) := by decide
  have hd_P4 : Disjoint P₀ E₄ := disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨i, _, hi⟩ := mem_image.mp h2; (h4_dec.2 i).1 (hi ▸ h1)
  have hd_P45 : Disjoint (P₀ ∪ E₄) E₅ := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp h2
    rcases mem_union.mp h1 with h | h
    · exact (h5_dec.2 j).1 h
    · obtain ⟨i, _, hi⟩ := mem_image.mp h; exact (h5_dec.2 j).2.2 i hi.symm
  have hmemE {k : Fin 6} {S : Finset (Fin 4)} (hS : ∀ i ∈ S, G.Adj (i.castAdd 2) k) :
      (S.image fun i ↦ s(i.castAdd 2, k)) ⊆ G.edgeFinset := fun _ he ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he; exact G.mem_edgeFinset.mpr (hS i hi)
  have hU_sub : P₀ ∪ E₄ ∪ E₅ ⊆ G.edgeFinset := union_subset (union_subset (by
    simp only [P₀, insert_subset_iff, singleton_subset_iff, G.mem_edgeFinset]
    exact ⟨(hP 0 1).2 (by decide), (hP 1 2).2 (by decide), (hP 2 3).2 (by decide)⟩)
    (hmemE fun _ hi ↦ (mem_filter.mp hi).2)) (hmemE fun _ hi ↦ (mem_filter.mp hi).2)
  have hU_card : #(P₀ ∪ E₄ ∪ E₅) = 3 + #A + #B := by
    rw [card_union_of_disjoint hd_P45, card_union_of_disjoint hd_P4, show #P₀ = 3 by decide,
      card_image_of_injective _ h4_dec.1, card_image_of_injective _ h5_dec.1]
  have hsum_le : #A + #B ≤ 3 := by have := card_le_card hU_sub; omega
  let G' := G.comap (Equiv.swap (4 : Fin 6) 5)
  let eSwap : G' ≃g G := { toEquiv := Equiv.swap 4 5, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hsw (i : Fin 4) : Equiv.swap (4 : Fin 6) 5 (i.castAdd 2) = i.castAdd 2 := by
    fin_cases i <;> decide
  have hc' := eSwap.connected_iff.mpr hconn
  have hd' (u v : Fin 6) : G'.dist u v ≤ 3 := by rw [← eSwap.dist_eq]; exact hdist _ _
  have hd03' : G'.dist 0 3 = 3 := by rw [← eSwap.dist_eq]; exact hd03
  have hP' (i j : Fin 4) : G'.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j := by
    change G.Adj _ _ ↔ _; rw [hsw i, hsw j]; exact hP i j
  have hs4 (i : Fin 4) : G'.Adj (i.castAdd 2) 4 ↔ G.Adj (i.castAdd 2) 5 := by
    change G.Adj _ 5 ↔ _; rw [hsw i]
  have hs5 (i : Fin 4) : G'.Adj (i.castAdd 2) 5 ↔ G.Adj (i.castAdd 2) 4 := by
    change G.Adj _ 4 ↔ _; rw [hsw i]
  have hcA (hle : #A ≤ 2) (s : Finset (Fin 4)) (hs : ∀ i ∈ s, G.Adj (i.castAdd 2) 4) :
      #s ≤ 2 := (card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, hs i hi⟩).trans hle
  have hcB (hle : #B ≤ 2) (s : Finset (Fin 4)) (hs : ∀ i ∈ s, G'.Adj (i.castAdd 2) 4) :
      #s ≤ 2 :=
    (card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (hs4 i).mp (hs i hi)⟩).trans hle
  have hfilt {p : Fin 4 → Prop} [DecidablePred p] {a : Fin 4}
      (h : Finset.univ.filter p = {a}) (k : Fin 4) : p k ↔ k = a := by
    rw [← mem_singleton (a := a), ← h, mem_filter]
    exact ⟨fun hk ↦ ⟨mem_univ _, hk⟩, fun hm ↦ hm.2⟩
  have hzero {S : Finset (Fin 4)} {p : Fin 4 → Prop} [DecidablePred p]
      (hS : S = Finset.univ.filter p) (h0 : #S = 0) (i : Fin 4) : ¬ p i := fun hi ↦
    notMem_empty i ((hS ▸ Finset.card_eq_zero.mp h0) ▸ mem_filter.mpr ⟨mem_univ _, hi⟩)
  by_cases h45 : G.Adj 4 5
  · have h45_nmem : s(4, 5) ∉ P₀ ∪ E₄ ∪ E₅ := fun hm ↦ by
      rcases mem_union.mp hm with h | h
      · rcases mem_union.mp h with h | h
        · exact absurd h (by decide)
        · rcases mem_image.mp h with ⟨i, _, h'⟩; exact (h4_dec.2 i).2 h'
      · rcases mem_image.mp h with ⟨j, _, h'⟩; exact (h5_dec.2 j).2.1 h'
    have hsum2 : #A + #B ≤ 2 := by
      have h45E : s(4, 5) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h45
      have := card_le_card (insert_subset_iff.mpr ⟨h45E, hU_sub⟩)
      rw [card_insert_of_notMem h45_nmem, hU_card] at this; omega
    have hAB_pos : 1 ≤ #A + #B := by
      by_contra! h0
      exact fin6_stay_absurd hconn (hzero (S := A) rfl (by omega)) (hzero (S := B) rfl (by omega))
    by_cases hB0 : #B = 0
    · exact fin6_adj45_two_zero hconn hdist hd03 hP h45 (hzero (S := B) rfl hB0) (hcA (by omega))
    · by_cases hA0 : #A = 0
      · exact isDiam3Fin6Target_of_iso eSwap.symm (fin6_adj45_two_zero hc' hd' hd03' hP'
          h45.symm (fun i hi ↦ hzero (S := A) rfl hA0 i ((hs5 i).mp hi)) (hcB (by omega)))
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : #A = 1)
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega : #B = 1)
        have hi' := hfilt hi; have hj' := hfilt hj
        by_cases hij : i ≤ j
        · exact fin6_adj45_one_one hconn hdist hd03 hP h45 hij hi' hj'
        · exact isDiam3Fin6Target_of_iso eSwap.symm (fin6_adj45_one_one hc' hd' hd03' hP'
            h45.symm (le_of_not_ge hij) (fun k ↦ (hs4 k).trans (hj' k))
            (fun k ↦ (hs5 k).trans (hi' k)))
  · have hA_pos : 1 ≤ #A := by
      by_contra! h0
      exact fin6_pendant_absurd (u := 4) hconn (by decide) h45 (hzero (S := A) rfl (by omega))
        (Or.inl rfl)
    have hB_pos : 1 ≤ #B := by
      by_contra! h0
      exact fin6_pendant_absurd (u := 5) hconn (by decide) h45 (hzero (S := B) rfl (by omega))
        (Or.inr rfl)
    have hcanon : ∀ {H : SimpleGraph (Fin 6)},
        H.Connected → (∀ u v : Fin 6, H.dist u v ≤ 3) → H.dist 0 3 = 3 →
        (∀ i j : Fin 4, H.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j) →
        ¬ H.Adj 4 5 → (∃ j : Fin 4, ∀ i : Fin 4, H.Adj (i.castAdd 2) 5 ↔ i = j) →
        (∀ s : Finset (Fin 4), (∀ i ∈ s, H.Adj (i.castAdd 2) 4) → #s ≤ 2) →
        IsDiam3Fin6Target H := fun {H} hcH hdH hd03H hPH hn45H ⟨j, hjH⟩ hc4H ↦ by
      have huniq5_end (c : Fin 4) (hc : ∀ i : Fin 4, H.Adj (i.castAdd 2) 5 ↔ i = c)
          (x : Fin 6) (hx : H.Adj 5 x) : x = c.castAdd 2 := by
        by_contra hxc
        have hxlt : x.val < 4 := by
          fin_cases x <;> first
            | exact (hn45H hx.symm).elim | exact (H.loopless.irrefl _ hx).elim | decide
        exact hxc (congrArg (Fin.castAdd 2) ((hc ⟨x.val, hxlt⟩).mp hx.symm))
      have hj_mid : j = 1 ∨ j = 2 := by
        fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exfalso
        · have := le_dist_of_unique_adj hcH (by decide : (5 : Fin 6) ≠ 3) (huniq5_end 0 hjH)
          rw [show Fin.castAdd 2 (0 : Fin 4) = 0 from rfl] at this
          have := hdH 5 3; omega
        · have := le_dist_of_unique_adj hcH (by decide : (5 : Fin 6) ≠ 0) (huniq5_end 3 hjH)
          rw [show Fin.castAdd 2 (3 : Fin 4) = 3 from rfl] at this
          have hd30 : H.dist 3 0 = 3 := by rwa [dist_comm]
          have := hdH 5 0; omega
      rcases hj_mid with rfl | rfl
      · exact fin6_no45_canon hcH hdH hd03H hPH hn45H hjH hc4H
      · let pR : Fin 6 ≃ Fin 6 :=
          ⟨![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 4, 5], by decide, by decide⟩
        let f3 : Fin 4 ≃ Fin 4 := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        let eR : H.comap pR ≃g H := { toEquiv := pR, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        have hp3 : ∀ a : Fin 4, pR (a.castAdd 2) = (f3 a).castAdd 2 := by decide
        refine isDiam3Fin6Target_of_iso eR.symm (fin6_no45_canon (eR.connected_iff.mpr hcH)
          (fun u v ↦ by rw [← eR.dist_eq]; exact hdH _ _)
          (by rw [← eR.dist_eq, dist_comm]; exact hd03H)
          (fun a b ↦ by
            change H.Adj (pR _) (pR _) ↔ _; rw [hp3 a, hp3 b, hPH]
            exact (by decide :
              ∀ x y : Fin 4, (pathGraph 4).Adj (f3 x) (f3 y) ↔ (pathGraph 4).Adj x y) a b)
          hn45H (fun i ↦ by
            change H.Adj (pR _) (pR 5) ↔ _; rw [hp3 i, show pR 5 = 5 from rfl, hjH]
            exact (by decide : ∀ x : Fin 4, f3 x = 2 ↔ x = 1) i)
          (fun s hs ↦ (card_image_of_injective s f3.injective).symm.trans_le
            (hc4H (s.image f3) fun k hk ↦ by
              rcases mem_image.mp hk with ⟨i, hi, rfl⟩
              rw [← hp3 i, ← (show pR 4 = 4 from rfl)]
              exact hs i hi)))
    by_cases hB1 : #B = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hB1
      exact hcanon hconn hdist hd03 hP h45 ⟨j, hfilt hj⟩ (hcA (by omega))
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega : #A = 1)
      exact isDiam3Fin6Target_of_iso eSwap.symm (hcanon hc' hd' hd03' hP'
        (fun h ↦ h45 h.symm) ⟨j, fun i ↦ (hs5 i).trans (hfilt hj i)⟩ (hcB (by omega)))

public section

/-- Classification of any connected `6`-vertex graph `G` of diameter `≤ 3` with at most `6` edges
and an isometric induced `pathGraph 4` on `0, 1, 2, 3 : Fin 6`. -/
theorem fin6_diam_three_classify {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 6, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 2) (j.castAdd 2) ↔ (pathGraph 4).Adj i j)
    [Fintype G.edgeSet] (hcard : #G.edgeFinset ≤ 6) :
    Nonempty (G ≃g broomGraph 3) ∨ Nonempty (G ≃g hShape) ∨ Nonempty (G ≃g diam3SixEdgesB) ∨
      Nonempty (G ≃g diam3SixEdgesC) ∨ Nonempty (G ≃g bugGraph) ∨
      Nonempty (G ≃g pendulumGraph) ∨ Nonempty (G ≃g diam3SixEdgesH) ∨
      Nonempty (G ≃g netGraph) ∨ Nonempty (G ≃g diam3SixEdgesJ) ∨
      Nonempty (G ≃g cycleGraph 6) := by
  obtain ⟨k, hk⟩ := fin6_classify hconn hdist hd03 hP hcard
  fin_cases k <;> dsimp only [Fin6Target] at hk <;> tauto

end

end Papers.arxiv_2205_01796
