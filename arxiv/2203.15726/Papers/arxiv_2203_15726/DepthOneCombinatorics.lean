module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruzayn Quaddoura, Gassan Samara,
   "Scheduling UET-UCT DAGs of Depth Two on Two Processors", arXiv:2203.15726,
   https://arxiv.org/abs/2203.15726, DOI: https://doi.org/10.1109/ACIT53391.2021.9677100.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15726.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Depth-One Bipartite Combinatorics (Lemmas 4, 5, 6 and Hinge Characterizations)

This module proves the pure bipartite combinatorial equivalences from Section 3 of Quaddoura and
Samara (`arXiv:2203.15726`, `paper.md:119-147`) together with the combinatorial characterizations
of vertical and horizontal full hinges used in Lemmas 2–3 and Corollaries 7–10.

## Main definitions

* `Papers.arxiv_2203_15726.BipartiteDAG.HasVerticalFullHinge`: existence of a matching of size 2
  in the bipartite complement (`w₁ ≠ w₂`, `b₁ ≠ b₂`, `(b₁, w₂) ∉ E`, `(b₂, w₁) ∉ E`).
* `Papers.arxiv_2203_15726.BipartiteDAG.HasHorizontalFullHinge`: existence of a `P₄` path in
  the bipartite complement (`w₁ ≠ w₂`, `b₁ ≠ b₂`, `(b₁, w₁) ∉ E`, `(b₁, w₂) ∉ E`, `(b₂, w₂) ∉ E`).

## Main results

* `Papers.arxiv_2203_15726.lemma4_counterexample`: refutation of the literal Lemma 4
  (`paper.md:119-123`) on complete bipartite `K_{2,2}` (`2 ⇒ 1` fails when `G` is complete).
* `Papers.arxiv_2203_15726.lemma4_atMostOne` and `Papers.arxiv_2203_15726.lemma4_repaired`:
  sharp repairs of Lemma 4 (at most one `b` with `d⁺(b) < |W|`, and exact uniqueness assuming
  `¬ G.IsComplete`).
* `Papers.arxiv_2203_15726.lemma5`: exact formalization of Lemma 5 (`paper.md:129-136`).
* `Papers.arxiv_2203_15726.lemma6`: exact formalization of Lemma 6 (`paper.md:138-147`).
* `Papers.arxiv_2203_15726.BipartiteDAG.hasVerticalFullHinge_iff_not_star` and
  `Papers.arxiv_2203_15726.BipartiteDAG.hasVerticalFullHinge_iff_cor9_repaired`: combinatorial
  equivalences for full vertical hinges.
* `Papers.arxiv_2203_15726.BipartiteDAG.hasHorizontalFullHinge_iff_not_lemma6` and
  `Papers.arxiv_2203_15726.BipartiteDAG.hasHorizontalFullHinge_iff_exists_deg`: combinatorial
  equivalences for full horizontal hinges.

## References

* Ruzayn Quaddoura and Gassan Samara, *Scheduling UET-UCT DAGs of Depth Two on Two Processors*,
  `arXiv:2203.15726` (2022), Section 3, Lemmas 4–6.
-/

public section

namespace Papers.arxiv_2203_15726

open Finset

namespace BipartiteDAG

/-- A bipartite DAG `G = (B ∪ W, E)` has a full vertical hinge if there exist distinct `w₁, w₂ ∈ W`
and distinct `b₁, b₂ ∈ B` with `(b₁, w₂) ∉ E` and `(b₂, w₁) ∉ E` (a `2K₂` in the complement). -/
def HasVerticalFullHinge {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∃ (w₁ w₂ : W) (b₁ b₂ : B), w₁ ≠ w₂ ∧ b₁ ≠ b₂ ∧ ¬ G.edge b₁ w₂ ∧ ¬ G.edge b₂ w₁

theorem hasVerticalFullHinge_iff {B W : Type*} {G : BipartiteDAG B W} :
    G.HasVerticalFullHinge ↔
      ∃ (w₁ w₂ : W) (b₁ b₂ : B), w₁ ≠ w₂ ∧ b₁ ≠ b₂ ∧ ¬ G.edge b₁ w₂ ∧ ¬ G.edge b₂ w₁ :=
  Iff.rfl

/-- A bipartite DAG `G = (B ∪ W, E)` has a full horizontal hinge if there exist distinct
`w₁, w₂ ∈ W` and distinct `b₁, b₂ ∈ B` with `(b₁, w₁), (b₁, w₂), (b₂, w₂) ∉ E` (a `P₄` in the
bipartite complement). -/
def HasHorizontalFullHinge {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∃ (w₁ w₂ : W) (b₁ b₂ : B),
    w₁ ≠ w₂ ∧ b₁ ≠ b₂ ∧ ¬ G.edge b₁ w₁ ∧ ¬ G.edge b₁ w₂ ∧ ¬ G.edge b₂ w₂

theorem hasHorizontalFullHinge_iff {B W : Type*} {G : BipartiteDAG B W} :
    G.HasHorizontalFullHinge ↔
      ∃ (w₁ w₂ : W) (b₁ b₂ : B),
        w₁ ≠ w₂ ∧ b₁ ≠ b₂ ∧ ¬ G.edge b₁ w₁ ∧ ¬ G.edge b₁ w₂ ∧ ¬ G.edge b₂ w₂ :=
  Iff.rfl

private theorem card_nonNeighborsB_eq_one_iff {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} :
    #(G.nonNeighborsB w) = 1 ↔ G.negDeg w = Fintype.card B - 1 ∧ 1 ≤ Fintype.card B := by
  have h := G.negDeg_add_card_nonNeighborsB w
  omega

private theorem two_le_card_nonNeighborsB_iff {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} :
    2 ≤ #(G.nonNeighborsB w) ↔ ∃ b₁ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₁ w ∧ ¬ G.edge b₂ w := by
  constructor
  · intro h
    have hlt : 1 < #(G.nonNeighborsB w) := by omega
    rw [Finset.one_lt_card] at hlt
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := hlt
    exact ⟨b₁, b₂, hne, G.mem_nonNeighborsB.mp hb₁, G.mem_nonNeighborsB.mp hb₂⟩
  · rintro ⟨b₁, b₂, hne, h1, h2⟩
    have hlt : 1 < #(G.nonNeighborsB w) :=
      Finset.one_lt_card.mpr ⟨b₁, G.mem_nonNeighborsB.mpr h1, b₂, G.mem_nonNeighborsB.mpr h2, hne⟩
    omega

private theorem two_le_card_nonNeighborsW_iff {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {b : B} :
    2 ≤ #(G.nonNeighborsW b) ↔ ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ G.edge b w₁ ∧ ¬ G.edge b w₂ := by
  constructor
  · intro h
    have hlt : 1 < #(G.nonNeighborsW b) := by omega
    rw [Finset.one_lt_card] at hlt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := hlt
    exact ⟨w₁, w₂, hne, G.mem_nonNeighborsW.mp hw₁, G.mem_nonNeighborsW.mp hw₂⟩
  · rintro ⟨w₁, w₂, hne, h1, h2⟩
    have hlt : 1 < #(G.nonNeighborsW b) :=
      Finset.one_lt_card.mpr ⟨w₁, G.mem_nonNeighborsW.mpr h1, w₂, G.mem_nonNeighborsW.mpr h2, hne⟩
    omega

private theorem posDeg_add_two_le_iff {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {b : B} :
    G.posDeg b + 2 ≤ Fintype.card W ↔ ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ G.edge b w₁ ∧ ¬ G.edge b w₂ := by
  have h := G.posDeg_add_card_nonNeighborsW b
  have h2 : G.posDeg b + 2 ≤ Fintype.card W ↔ 2 ≤ #(G.nonNeighborsW b) := by omega
  exact h2.trans G.two_le_card_nonNeighborsW_iff

private theorem negDeg_add_two_le_iff {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} :
    G.negDeg w + 2 ≤ Fintype.card B ↔ ∃ b₁ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₁ w ∧ ¬ G.edge b₂ w := by
  have h := G.negDeg_add_card_nonNeighborsB w
  have h2 : G.negDeg w + 2 ≤ Fintype.card B ↔ 2 ≤ #(G.nonNeighborsB w) := by omega
  exact h2.trans G.two_le_card_nonNeighborsB_iff

private theorem nonNeighborsB_eq_singleton_of_negDeg_eq {B W : Type*} [Fintype B]
    (G : BipartiteDAG B W) [DecidableRel G.edge] {w : W} {b : B}
    (hb : ¬ G.edge b w) (hd : G.negDeg w = Fintype.card B - 1) :
    G.nonNeighborsB w = {b} := by
  have hsum := G.negDeg_add_card_nonNeighborsB w
  have hmem : b ∈ G.nonNeighborsB w := G.mem_nonNeighborsB.mpr hb
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b⟩
  have hcard : #(G.nonNeighborsB w) = 1 := by omega
  obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp hcard
  have hbb' : b = b' := by
    rw [hb', Finset.mem_singleton] at hmem
    exact hmem
  exact hb'.trans (by rw [hbb'])

end BipartiteDAG

/-! ### Lemma 4 (`paper.md:119-127`): counterexample and sharp repairs -/

/-- Counterexample to the literal statement of Lemma 4 (`paper.md:119-123`): on the complete
bipartite DAG `K_{2,2}` (which has all positive degrees), condition 2 holds vacuously whereas
condition 1 ("there is *exactly one* vertex `b ∈ B` with `d⁺(b) < |W|`") is false because no
vertex has `d⁺(b) < |W|`. -/
theorem lemma4_counterexample :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 2)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      ((∀ w : Fin 2, Fintype.card (Fin 2) - 1 ≤ G.negDeg w) ∧
        ∀ w₁ w₂ : Fin 2, G.negDeg w₁ = Fintype.card (Fin 2) - 1 →
          G.negDeg w₂ = Fintype.card (Fin 2) - 1 →
          G.negNeighbors w₁ = G.negNeighbors w₂) ∧
      ¬ (∃! b : Fin 2, G.posDeg b < Fintype.card (Fin 2)) := by
  let G : BipartiteDAG (Fin 2) (Fin 2) := ⟨fun _ _ => True⟩
  have hcomp : G.IsComplete := BipartiteDAG.isComplete_iff.mpr fun _ _ => trivial
  refine ⟨G, inferInstance,
    BipartiteDAG.hasAllPositiveDegrees_iff.mpr ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩,
    ?_, ?_⟩
  · constructor
    · intro w
      have h : G.negDeg w = 2 := by
        have := G.isComplete_iff_forall_negDeg_eq.mp hcomp w
        simpa using this
      simp [h]
    · intro w₁ w₂ h1 _
      have h : G.negDeg w₁ = 2 := by
        have := G.isComplete_iff_forall_negDeg_eq.mp hcomp w₁
        simpa using this
      simp [h] at h1
  · rintro ⟨b, hb, _⟩
    have h : G.posDeg b = 2 := by
      have := G.isComplete_iff_forall_posDeg_eq.mp hcomp b
      simpa using this
    simp [h] at hb

/-- Sharp repair of Lemma 4 (`paper.md:119-127`, unrestricted version): condition 2 is equivalent
to there being *at most one* vertex `b ∈ B` with `d⁺(b) < |W|`. -/
theorem lemma4_atMostOne {B W : Type*} [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    (∀ b₁ b₂ : B, G.posDeg b₁ < Fintype.card W → G.posDeg b₂ < Fintype.card W → b₁ = b₂) ↔
      (∀ w : W, Fintype.card B - 1 ≤ G.negDeg w) ∧
      (∀ w₁ w₂ : W, G.negDeg w₁ = Fintype.card B - 1 → G.negDeg w₂ = Fintype.card B - 1 →
        G.negNeighbors w₁ = G.negNeighbors w₂) := by
  constructor
  · intro hatmost
    constructor
    · intro w
      by_contra hlt
      have h2 : G.negDeg w + 2 ≤ Fintype.card B := by omega
      obtain ⟨b₁, b₂, hne, h1, h2'⟩ := G.negDeg_add_two_le_iff.mp h2
      exact hne (hatmost b₁ b₂ (G.posDeg_lt_card_iff.mpr ⟨w, h1⟩)
        (G.posDeg_lt_card_iff.mpr ⟨w, h2'⟩))
    · intro w₁ w₂ hd1 hd2
      rw [G.negNeighbors_eq_iff_nonNeighborsB_eq]
      by_cases hB : Fintype.card B = 0
      · have : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
        ext b; exact isEmptyElim b
      · have hlt1 : G.negDeg w₁ < Fintype.card B := by omega
        have hlt2 : G.negDeg w₂ < Fintype.card B := by omega
        obtain ⟨b₁, hb₁⟩ := G.negDeg_lt_card_iff.mp hlt1
        obtain ⟨b₂, hb₂⟩ := G.negDeg_lt_card_iff.mp hlt2
        have hbeq : b₁ = b₂ :=
          hatmost b₁ b₂ (G.posDeg_lt_card_iff.mpr ⟨w₁, hb₁⟩) (G.posDeg_lt_card_iff.mpr ⟨w₂, hb₂⟩)
        rw [G.nonNeighborsB_eq_singleton_of_negDeg_eq hb₁ hd1,
          G.nonNeighborsB_eq_singleton_of_negDeg_eq hb₂ hd2, hbeq]
  · rintro ⟨hdeg, hneig⟩ b₁ b₂ hb₁ hb₂
    by_contra hne
    obtain ⟨w₁, hw₁⟩ := G.posDeg_lt_card_iff.mp hb₁
    obtain ⟨w₂, hw₂⟩ := G.posDeg_lt_card_iff.mp hb₂
    have hBpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b₁⟩
    have hd1 : G.negDeg w₁ = Fintype.card B - 1 := by
      have hge := hdeg w₁
      have hlt := G.negDeg_lt_card_iff.mpr ⟨b₁, hw₁⟩
      omega
    have hd2 : G.negDeg w₂ = Fintype.card B - 1 := by
      have hge := hdeg w₂
      have hlt := G.negDeg_lt_card_iff.mpr ⟨b₂, hw₂⟩
      omega
    have hs1 := G.nonNeighborsB_eq_singleton_of_negDeg_eq hw₁ hd1
    have hs2 := G.nonNeighborsB_eq_singleton_of_negDeg_eq hw₂ hd2
    have heq : G.nonNeighborsB w₁ = G.nonNeighborsB w₂ :=
      G.negNeighbors_eq_iff_nonNeighborsB_eq.mp (hneig w₁ w₂ hd1 hd2)
    rw [hs1, hs2, Finset.singleton_inj] at heq
    exact hne heq

/-- Sharp repair of Lemma 4 (`paper.md:119-127`): when `G` is not complete bipartite, there is
*exactly one* vertex `b ∈ B` with `d⁺(b) < |W|` iff condition 2 of Lemma 4 holds. -/
theorem lemma4_repaired {B W : Type*} [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (hnc : ¬ G.IsComplete) :
    (∃! b : B, G.posDeg b < Fintype.card W) ↔
      (∀ w : W, Fintype.card B - 1 ≤ G.negDeg w) ∧
      (∀ w₁ w₂ : W, G.negDeg w₁ = Fintype.card B - 1 → G.negDeg w₂ = Fintype.card B - 1 →
        G.negNeighbors w₁ = G.negNeighbors w₂) := by
  rw [← lemma4_atMostOne G]
  constructor
  · rintro ⟨b, _, huniq⟩ b₁ b₂ hb₁ hb₂
    exact (huniq b₁ hb₁).trans (huniq b₂ hb₂).symm
  · intro hatmost
    obtain ⟨b, w, hbw⟩ := BipartiteDAG.not_isComplete_iff.mp hnc
    have hb : G.posDeg b < Fintype.card W := G.posDeg_lt_card_iff.mpr ⟨w, hbw⟩
    exact ⟨b, hb, fun b' hb' => hatmost b' b hb' hb⟩

/-! ### Lemma 5 (`paper.md:129-136`) -/

/-- Lemma 5 (`paper.md:129-136`): every `b ∈ B` has `d⁺(b) ≥ |W| - 1` if and only if distinct
vertices `w₁ ≠ w₂ ∈ W` have disjoint non-neighbor sets `N̄_B(w₁) ∩ N̄_B(w₂) = ∅`. -/
theorem lemma5 {B W : Type*} [DecidableEq B] [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    (∀ b : B, Fintype.card W - 1 ≤ G.posDeg b) ↔
      ∀ w₁ w₂ : W, w₁ ≠ w₂ → G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅ := by
  constructor
  · intro h w₁ w₂ hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb
    have h2 : G.posDeg b + 2 ≤ Fintype.card W :=
      G.posDeg_add_two_le_iff.mpr ⟨w₁, w₂, hne, hb.1, hb.2⟩
    have hge := h b
    omega
  · intro h b
    by_contra hlt
    have h2 : G.posDeg b + 2 ≤ Fintype.card W := by omega
    obtain ⟨w₁, w₂, hne, h1, h2'⟩ := G.posDeg_add_two_le_iff.mp h2
    have hmem : b ∈ G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ :=
      Finset.mem_inter.mpr ⟨G.mem_nonNeighborsB.mpr h1, G.mem_nonNeighborsB.mpr h2'⟩
    rw [h w₁ w₂ hne] at hmem
    exact Finset.notMem_empty b hmem

/-! ### Lemma 6 (`paper.md:138-147`) -/

/-- Lemma 6 (`paper.md:138-147`): every `b ∈ B` with `d⁺(b) ≤ |W| - 2` satisfies
`d⁻(w) = |B| - 1` for all `w ∈ N̄_W(b)` if and only if for all distinct `w₁ ≠ w₂ ∈ W`,
`|N̄_B(w₁) ∩ N̄_B(w₂)| ≤ 1` and `|N̄_B(w₁) ∩ N̄_B(w₂)| = 1` implies
`d⁻(w₁) = d⁻(w₂) = |B| - 1`. -/
theorem lemma6 {B W : Type*} [DecidableEq B] [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    (∀ b : B, G.posDeg b + 2 ≤ Fintype.card W →
      ∀ w ∈ G.nonNeighborsW b, G.negDeg w = Fintype.card B - 1) ↔
    (∀ w₁ w₂ : W, w₁ ≠ w₂ →
      #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ≤ 1 ∧
      (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 →
        G.negDeg w₁ = Fintype.card B - 1 ∧ G.negDeg w₂ = Fintype.card B - 1)) := by
  constructor
  · intro h w₁ w₂ hne
    by_cases hempty : G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅
    · simp [hempty]
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb
      have hb2 : G.posDeg b + 2 ≤ Fintype.card W :=
        G.posDeg_add_two_le_iff.mpr ⟨w₁, w₂, hne, hb.1, hb.2⟩
      have hd1 : G.negDeg w₁ = Fintype.card B - 1 :=
        h b hb2 w₁ (G.mem_nonNeighborsW.mpr hb.1)
      have hd2 : G.negDeg w₂ = Fintype.card B - 1 :=
        h b hb2 w₂ (G.mem_nonNeighborsW.mpr hb.2)
      have hs1 := G.nonNeighborsB_eq_singleton_of_negDeg_eq hb.1 hd1
      have hs2 := G.nonNeighborsB_eq_singleton_of_negDeg_eq hb.2 hd2
      have hinter : #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 := by
        rw [hs1, hs2, Finset.inter_self, Finset.card_singleton]
      exact ⟨by omega, fun _ => ⟨hd1, hd2⟩⟩
  · intro h b hb2 w hw
    have hbw : ¬ G.edge b w := G.mem_nonNeighborsW.mp hw
    obtain ⟨w₁, w₂, hne, h1, h2⟩ := G.posDeg_add_two_le_iff.mp hb2
    obtain ⟨w', hne', hbw'⟩ : ∃ w' : W, w ≠ w' ∧ ¬ G.edge b w' := by
      by_cases hw1 : w = w₁
      · exact ⟨w₂, hw1 ▸ hne, h2⟩
      · exact ⟨w₁, hw1, h1⟩
    have hmem : b ∈ G.nonNeighborsB w ∩ G.nonNeighborsB w' :=
      Finset.mem_inter.mpr ⟨G.mem_nonNeighborsB.mpr hbw, G.mem_nonNeighborsB.mpr hbw'⟩
    have hpos : 0 < #(G.nonNeighborsB w ∩ G.nonNeighborsB w') := Finset.card_pos.mpr ⟨b, hmem⟩
    have ⟨hle, heq⟩ := h w w' hne'
    exact (heq (by omega)).1

/-! ### Combinatorial characterizations of full vertical and horizontal hinges -/

namespace BipartiteDAG

/-- A bipartite DAG `G` has a full vertical hinge (`2K₂` in `Gᶜ`) iff `G` is not complete, does
not have a unique non-universal source `b ∈ B`, and does not have a unique non-universal sink
`w ∈ W`. -/
theorem hasVerticalFullHinge_iff_not_star {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    G.HasVerticalFullHinge ↔
      ¬ G.IsComplete ∧
      ¬ (∃! b : B, G.posDeg b < Fintype.card W) ∧
      ¬ (∃! w : W, G.negDeg w < Fintype.card B) := by
  constructor
  · rintro ⟨w₁, w₂, b₁, b₂, hwne, hbne, h12, h21⟩
    refine ⟨fun hc => h12 (hc.edge b₁ w₂), ?_, ?_⟩
    · rintro ⟨b, _, huniq⟩
      have e1 : b₁ = b := huniq b₁ (G.posDeg_lt_card_iff.mpr ⟨w₂, h12⟩)
      have e2 : b₂ = b := huniq b₂ (G.posDeg_lt_card_iff.mpr ⟨w₁, h21⟩)
      exact hbne (e1.trans e2.symm)
    · rintro ⟨w, _, huniq⟩
      have e1 : w₂ = w := huniq w₂ (G.negDeg_lt_card_iff.mpr ⟨b₁, h12⟩)
      have e2 : w₁ = w := huniq w₁ (G.negDeg_lt_card_iff.mpr ⟨b₂, h21⟩)
      exact hwne (e2.trans e1.symm)
  · rintro ⟨hnc, hnb, hnw⟩
    obtain ⟨b₁, w₁, h11⟩ := BipartiteDAG.not_isComplete_iff.mp hnc
    have hb1 : G.posDeg b₁ < Fintype.card W := G.posDeg_lt_card_iff.mpr ⟨w₁, h11⟩
    have hw1 : G.negDeg w₁ < Fintype.card B := G.negDeg_lt_card_iff.mpr ⟨b₁, h11⟩
    have hex_b2 : ∃ b₂ : B, b₂ ≠ b₁ ∧ G.posDeg b₂ < Fintype.card W := by
      by_contra h
      push Not at h
      refine hnb ⟨b₁, hb1, fun b hb => by_contra fun hne => ?_⟩
      have := h b hne
      omega
    have hex_w2 : ∃ w₂ : W, w₂ ≠ w₁ ∧ G.negDeg w₂ < Fintype.card B := by
      by_contra h
      push Not at h
      refine hnw ⟨w₁, hw1, fun w hw => by_contra fun hne => ?_⟩
      have := h w hne
      omega
    obtain ⟨b₂, hb2ne, hb2⟩ := hex_b2
    obtain ⟨w₂, hw2ne, hw2⟩ := hex_w2
    obtain ⟨w', hb2w'⟩ := G.posDeg_lt_card_iff.mp hb2
    obtain ⟨b', hb'w2⟩ := G.negDeg_lt_card_iff.mp hw2
    by_cases hw'1 : w' = w₁
    · rw [hw'1] at hb2w'
      by_cases hb'2 : b' = b₂
      · rw [hb'2] at hb'w2
        exact ⟨w₁, w₂, b₂, b₁, hw2ne.symm, hb2ne, hb'w2, h11⟩
      · exact ⟨w₁, w₂, b', b₂, hw2ne.symm, hb'2, hb'w2, hb2w'⟩
    · exact ⟨w₁, w', b₂, b₁, Ne.symm hw'1, hb2ne, hb2w', h11⟩

/-- Repaired Corollary 9 combinatorial condition: `G` has a full vertical hinge iff there exist
distinct `w₁ ≠ w₂ ∈ W` with `d⁻(w₁) < |B|`, `d⁻(w₂) < |B|`, and either
`N⁻(w₁) ≠ N⁻(w₂)` or `d⁻(w₁) ≤ |B| - 2`. -/
theorem hasVerticalFullHinge_iff_cor9_repaired {B W : Type*} [Fintype B]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    G.HasVerticalFullHinge ↔
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧
        G.negDeg w₁ < Fintype.card B ∧ G.negDeg w₂ < Fintype.card B ∧
        (G.negNeighbors w₁ ≠ G.negNeighbors w₂ ∨ G.negDeg w₁ + 2 ≤ Fintype.card B) := by
  constructor
  · rintro ⟨w₁, w₂, b₁, b₂, hwne, hbne, h12, h21⟩
    refine ⟨w₁, w₂, hwne, G.negDeg_lt_card_iff.mpr ⟨b₂, h21⟩,
      G.negDeg_lt_card_iff.mpr ⟨b₁, h12⟩, ?_⟩
    by_cases heq : G.negNeighbors w₁ = G.negNeighbors w₂
    · right
      have hb1w1 : ¬ G.edge b₁ w₁ := by
        intro hadj
        have hmem : b₁ ∈ G.negNeighbors w₁ := G.mem_negNeighbors.mpr hadj
        rw [heq, G.mem_negNeighbors] at hmem
        exact h12 hmem
      exact G.negDeg_add_two_le_iff.mpr ⟨b₁, b₂, hbne, hb1w1, h21⟩
    · exact Or.inl heq
  · rintro ⟨w₁, w₂, hwne, hd1, hd2, hcase⟩
    rcases hcase with hneq | h2
    · have hneq' : G.nonNeighborsB w₁ ≠ G.nonNeighborsB w₂ :=
        fun h => hneq (G.negNeighbors_eq_iff_nonNeighborsB_eq.mpr h)
      by_cases hsub : G.nonNeighborsB w₁ ⊆ G.nonNeighborsB w₂
      · have hssub : G.nonNeighborsB w₁ ⊂ G.nonNeighborsB w₂ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq'⟩
        obtain ⟨b₁, hb1w2, hb1w1⟩ := Finset.exists_of_ssubset hssub
        obtain ⟨b₂, hb2w1⟩ := G.negDeg_lt_card_iff.mp hd1
        have hne : b₁ ≠ b₂ := fun h => hb1w1 (h ▸ G.mem_nonNeighborsB.mpr hb2w1)
        exact ⟨w₁, w₂, b₁, b₂, hwne, hne, G.mem_nonNeighborsB.mp hb1w2, hb2w1⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨b₂, hb2w1, hb2w2⟩ := hsub
        obtain ⟨b₁, hb1w2⟩ := G.negDeg_lt_card_iff.mp hd2
        have hne : b₁ ≠ b₂ := fun h => hb2w2 (h ▸ G.mem_nonNeighborsB.mpr hb1w2)
        exact ⟨w₁, w₂, b₁, b₂, hwne, hne, hb1w2, G.mem_nonNeighborsB.mp hb2w1⟩
    · obtain ⟨b₁, b₂, hbne, h1, h2'⟩ := G.negDeg_add_two_le_iff.mp h2
      obtain ⟨b₀, hb0⟩ := G.negDeg_lt_card_iff.mp hd2
      by_cases h01 : b₀ = b₁
      · exact ⟨w₁, w₂, b₀, b₂, hwne, h01.symm ▸ hbne, hb0, h2'⟩
      · exact ⟨w₁, w₂, b₀, b₁, hwne, h01, hb0, h1⟩

/-- Full horizontal hinge characterization via degree condition (negation of Lemma 6(1)):
`G` has a full horizontal hinge (`P₄` in `Gᶜ`) iff there exist `b ∈ B` with `d⁺(b) ≤ |W| - 2`
and `w ∈ N̄_W(b)` with `d⁻(w) ≠ |B| - 1` (equivalently `d⁻(w) ≤ |B| - 2`). -/
theorem hasHorizontalFullHinge_iff_exists_deg {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    G.HasHorizontalFullHinge ↔
      ∃ b : B, G.posDeg b + 2 ≤ Fintype.card W ∧
        ∃ w ∈ G.nonNeighborsW b, G.negDeg w ≠ Fintype.card B - 1 := by
  constructor
  · rintro ⟨w₁, w₂, b₁, b₂, hwne, hbne, h11, h12, h22⟩
    refine ⟨b₁, G.posDeg_add_two_le_iff.mpr ⟨w₁, w₂, hwne, h11, h12⟩,
      w₂, G.mem_nonNeighborsW.mpr h12, ?_⟩
    have h2 : G.negDeg w₂ + 2 ≤ Fintype.card B :=
      G.negDeg_add_two_le_iff.mpr ⟨b₁, b₂, hbne, h12, h22⟩
    omega
  · rintro ⟨b₁, hb1, w₂, hw2, hdw2⟩
    have h12 : ¬ G.edge b₁ w₂ := G.mem_nonNeighborsW.mp hw2
    have hlt2 : G.negDeg w₂ < Fintype.card B := G.negDeg_lt_card_iff.mpr ⟨b₁, h12⟩
    have h2 : G.negDeg w₂ + 2 ≤ Fintype.card B := by omega
    obtain ⟨b', b'', hbne, hb'w2, hb''w2⟩ := G.negDeg_add_two_le_iff.mp h2
    obtain ⟨b₂, hb12, h22⟩ : ∃ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₂ w₂ := by
      by_cases h : b₁ = b'
      · exact ⟨b'', h ▸ hbne, hb''w2⟩
      · exact ⟨b', h, hb'w2⟩
    obtain ⟨w', w'', hwne, hb1w', hb1w''⟩ := G.posDeg_add_two_le_iff.mp hb1
    obtain ⟨w₁, hw12, h11⟩ : ∃ w₁ : W, w₁ ≠ w₂ ∧ ¬ G.edge b₁ w₁ := by
      by_cases h : w₂ = w'
      · exact ⟨w'', Ne.symm (h ▸ hwne), hb1w''⟩
      · exact ⟨w', Ne.symm h, hb1w'⟩
    exact ⟨w₁, w₂, b₁, b₂, hw12, hb12, h11, h12, h22⟩

/-- Full horizontal hinge characterization via Corollary 10's condition (negation of Lemma 6(2)):
`G` has a full horizontal hinge iff there exist distinct `w₁ ≠ w₂ ∈ W` such that either
`|N̄_B(w₁) ∩ N̄_B(w₂)| ≥ 2`, or `|N̄_B(w₁) ∩ N̄_B(w₂)| = 1` and
`d⁻(w₁) ≠ |B| - 1 ∨ d⁻(w₂) ≠ |B| - 1`. -/
theorem hasHorizontalFullHinge_iff_not_lemma6 {B W : Type*} [DecidableEq B] [Fintype B]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    G.HasHorizontalFullHinge ↔
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧
        (2 ≤ #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ∨
          (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 ∧
            (G.negDeg w₁ ≠ Fintype.card B - 1 ∨ G.negDeg w₂ ≠ Fintype.card B - 1))) := by
  constructor
  · rintro ⟨w₁, w₂, b₁, b₂, hwne, hbne, h11, h12, h22⟩
    refine ⟨w₁, w₂, hwne, ?_⟩
    have hb1 : b₁ ∈ G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ :=
      Finset.mem_inter.mpr ⟨G.mem_nonNeighborsB.mpr h11, G.mem_nonNeighborsB.mpr h12⟩
    have hpos : 0 < #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) := Finset.card_pos.mpr ⟨b₁, hb1⟩
    by_cases h2 : 2 ≤ #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂)
    · exact Or.inl h2
    · right
      have hcard : #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 := by omega
      have hd2 : G.negDeg w₂ + 2 ≤ Fintype.card B :=
        G.negDeg_add_two_le_iff.mpr ⟨b₁, b₂, hbne, h12, h22⟩
      exact ⟨hcard, Or.inr (by omega)⟩
  · rintro ⟨w₁, w₂, hwne, hcase⟩
    rcases hcase with hge2 | ⟨hcard1, hdeg⟩
    · have hlt : 1 < #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) := by omega
      obtain ⟨b₁, hb1, b₂, hb2, hbne⟩ := Finset.one_lt_card.mp hlt
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb1 hb2
      exact ⟨w₁, w₂, b₁, b₂, hwne, hbne, hb1.1, hb1.2, hb2.2⟩
    · obtain ⟨b₁, hb1eq⟩ := Finset.card_eq_one.mp hcard1
      have hb1 : b₁ ∈ G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ := by
        rw [hb1eq]; exact Finset.mem_singleton_self b₁
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb1
      rcases hdeg with hd1 | hd2
      · have hlt1 : G.negDeg w₁ < Fintype.card B := G.negDeg_lt_card_iff.mpr ⟨b₁, hb1.1⟩
        have h2 : G.negDeg w₁ + 2 ≤ Fintype.card B := by omega
        obtain ⟨b', b'', hbne, h', h''⟩ := G.negDeg_add_two_le_iff.mp h2
        obtain ⟨b₂, hb12, hb2w1⟩ : ∃ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₂ w₁ := by
          by_cases h : b₁ = b'
          · exact ⟨b'', h ▸ hbne, h''⟩
          · exact ⟨b', h, h'⟩
        exact ⟨w₂, w₁, b₁, b₂, hwne.symm, hb12, hb1.2, hb1.1, hb2w1⟩
      · have hlt2 : G.negDeg w₂ < Fintype.card B := G.negDeg_lt_card_iff.mpr ⟨b₁, hb1.2⟩
        have h2 : G.negDeg w₂ + 2 ≤ Fintype.card B := by omega
        obtain ⟨b', b'', hbne, h', h''⟩ := G.negDeg_add_two_le_iff.mp h2
        obtain ⟨b₂, hb12, hb2w2⟩ : ∃ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₂ w₂ := by
          by_cases h : b₁ = b'
          · exact ⟨b'', h ▸ hbne, h''⟩
          · exact ⟨b', h, h'⟩
        exact ⟨w₁, w₂, b₁, b₂, hwne, hb12, hb1.1, hb1.2, hb2w2⟩

end BipartiteDAG

end Papers.arxiv_2203_15726
