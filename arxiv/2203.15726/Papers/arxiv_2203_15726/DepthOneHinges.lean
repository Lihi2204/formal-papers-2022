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

public import Papers.arxiv_2203_15726.DepthOneScheduling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Depth-One Hinge Characterizations (Lemmas 2–3 and Corollaries 7–10)

This module proves Lemmas 2–3 and Corollaries 7–10 of Quaddoura and Samara (`arXiv:2203.15726`,
`paper.md:92-215`), together with compiling counterexamples and sharp repairs for every literal
boundary/non-completeness/parity omission.

## Main definitions

* `Papers.arxiv_2203_15726.BipartiteDAG.CanFillVerticalOne`,
  `Papers.arxiv_2203_15726.BipartiteDAG.CanFillHorizFirst`,
  `Papers.arxiv_2203_15726.BipartiteDAG.CanFillHorizSecond`: feasibility predicates for
  vertical and horizontal hinge transition slots.

## Main results

* `Papers.arxiv_2203_15726.lemma2_part1`, `Papers.arxiv_2203_15726.lemma2_part2`:
  unconditional proofs of Lemma 2 (`paper.md:92-102`).
* `Papers.arxiv_2203_15726.lemma3_part1`,
  `Papers.arxiv_2203_15726.lemma3_part2_counterexample`,
  `Papers.arxiv_2203_15726.lemma3_part2_repaired`,
  `Papers.arxiv_2203_15726.lemma3_part3`: Lemma 3 (`paper.md:104-115`).
* `Papers.arxiv_2203_15726.corollary7_part1`,
  `Papers.arxiv_2203_15726.corollary7_part2_counterexample`,
  `Papers.arxiv_2203_15726.corollary7_part2_repaired`: Corollary 7 (`paper.md:151-159`).
* `Papers.arxiv_2203_15726.corollary8_part1`,
  `Papers.arxiv_2203_15726.corollary8_part2_counterexample`,
  `Papers.arxiv_2203_15726.corollary8_part2_repaired`,
  `Papers.arxiv_2203_15726.corollary8_part3_counterexample`,
  `Papers.arxiv_2203_15726.corollary8_part3_repaired`: Corollary 8 (`paper.md:161-166`).
* `Papers.arxiv_2203_15726.corollary9_counterexample_evenB`,
  `Papers.arxiv_2203_15726.corollary9_counterexample_oddB`,
  `Papers.arxiv_2203_15726.corollary9_repaired_evenB`,
  `Papers.arxiv_2203_15726.corollary9_repaired_full`: Corollary 9 (`paper.md:169-170`).
* `Papers.arxiv_2203_15726.corollary10_counterexample_evenB`,
  `Papers.arxiv_2203_15726.corollary10_counterexample_W1`,
  `Papers.arxiv_2203_15726.corollary10_repaired_oddB`,
  `Papers.arxiv_2203_15726.corollary10_repaired_full`: Corollary 10 (`paper.md:173-177`).
* `Papers.arxiv_2203_15726.BipartiteDAG.optMakespan_eq_ceil_half_or_succ`: exact depth-one
  optimal makespan dichotomy and existence of optimal depth-one schedules.

## References

* Ruzayn Quaddoura and Gassan Samara, *Scheduling UET-UCT DAGs of Depth Two on Two Processors*,
  `arXiv:2203.15726` (2022), Section 3, Lemmas 2–3 and Corollaries 7–10.
* Ruzayn Quaddoura, *An O(n) Time Algorithm for Scheduling UET-UCT of Bipartite Digraphs of Depth
  One on Two Processors*, American Journal of Operations Research **6** (2016), 75–80.
-/

public section

namespace Papers.arxiv_2203_15726

open Finset

namespace BipartiteDAG

/-- In a vertical transition (`|W|` even), at least one vertex of `B` can be placed at
`(|W|/2 + 1, P₁)` against a vertical right hinge `(w₁, w₂)` of `W`. -/
def CanFillVerticalOne {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∃ (w₁ w₂ : W) (b₁ : B), w₁ ≠ w₂ ∧ ¬ G.edge b₁ w₂

/-- In a horizontal transition (`|W| ≥ 3` odd), a vertex `b₁ ∈ B` can be placed at
`(⌈|W|/2⌉, P₂)` against a horizontal right hinge `(w₁, w₂)` of `W`. -/
def CanFillHorizFirst {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∃ (w₁ w₂ : W) (b₁ : B), w₁ ≠ w₂ ∧ ¬ G.edge b₁ w₁ ∧ ¬ G.edge b₁ w₂

/-- In a horizontal transition (`|W|` odd), a vertex `b₂ ∈ B` can be placed at
`(⌈|W|/2⌉ + 1, P₂)` against `w₂ ∈ W` at `(⌈|W|/2⌉, P₁)`. -/
def CanFillHorizSecond {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∃ (w₂ : W) (b₂ : B), ¬ G.edge b₂ w₂

end BipartiteDAG

/-! ### Lemma 2 (`paper.md:92-102`) and Corollary 7 (`paper.md:151-159`) -/

/-- Lemma 2, Part 1 (`paper.md:95`): for a depth-one bipartite DAG with `|W| ≥ 2` even, both
processors `P₁` and `P₂` are forced idle at time `|W|/2 + 1` (vertical left hinge `(i, i)`) if
and only if `G` is complete bipartite. -/
theorem lemma2_part1 {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    (hW2 : 2 ≤ Fintype.card W) :
    ¬ G.CanFillVerticalOne ↔ G.IsComplete := by
  constructor
  · intro hnot
    rw [BipartiteDAG.isComplete_iff]
    intro b w₂
    by_contra hne
    have hlt : 1 < #(Finset.univ : Finset W) := by simp; omega
    obtain ⟨w', _, w'', _, hwne⟩ := Finset.one_lt_card.mp hlt
    have hw₁ : ∃ w₁ : W, w₁ ≠ w₂ := by
      by_cases h : w' = w₂
      · exact ⟨w'', Ne.symm (h ▸ hwne)⟩
      · exact ⟨w', h⟩
    obtain ⟨w₁, hw12⟩ := hw₁
    exact hnot ⟨w₁, w₂, b, hw12, hne⟩
  · rintro hcomp ⟨_, w₂, b₁, _, hne⟩
    exact hne (hcomp.edge b₁ w₂)

/-- Lemma 2, Part 2 (`paper.md:96-100`): for a depth-one bipartite DAG with `|W| ≥ 2` even,
only processor `P₂` is forced idle at time `|W|/2 + 1` (vertical left hinge `(b₀, i)`) if and
only if either (a) there is exactly one `b ∈ B` with `d⁺(b) < |W|` or (b) there is exactly one
`w ∈ W` with `d⁻(w) < |B|`. -/
theorem lemma2_part2 {B W : Type*} [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (hW2 : 2 ≤ Fintype.card W) :
    (G.CanFillVerticalOne ∧ ¬ G.HasVerticalFullHinge) ↔
      (∃! b : B, G.posDeg b < Fintype.card W) ∨ (∃! w : W, G.negDeg w < Fintype.card B) := by
  have h1 : G.CanFillVerticalOne ↔ ¬ G.IsComplete := by
    simpa [not_not] using (lemma2_part1 G hW2).not
  rw [h1, G.hasVerticalFullHinge_iff_not_star]
  constructor
  · rintro ⟨hnc, hnot⟩
    by_contra hneither
    push Not at hneither
    exact hnot ⟨hnc, hneither.1, hneither.2⟩
  · intro hor
    have hnc : ¬ G.IsComplete := by
      rcases hor with ⟨b, hb, _⟩ | ⟨w, hw, _⟩
      · obtain ⟨w, hbw⟩ := G.posDeg_lt_card_iff.mp hb
        exact fun hc => hbw (hc.edge b w)
      · obtain ⟨b, hbw⟩ := G.negDeg_lt_card_iff.mp hw
        exact fun hc => hbw (hc.edge b w)
    refine ⟨hnc, ?_⟩
    rintro ⟨_, hnb, hnw⟩
    exact hor.elim hnb hnw

/-- Corollary 7, Part 1 (`paper.md:153`): vertical left hinge is `(i, i)` iff `G` is complete
bipartite. -/
theorem corollary7_part1 {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    (hW2 : 2 ≤ Fintype.card W) :
    ¬ G.CanFillVerticalOne ↔ G.IsComplete :=
  lemma2_part1 G hW2

/-- Counterexample to the literal statement of Corollary 7, Part 2 (`paper.md:154-158`): on
complete bipartite `K_{2,2}`, condition 2a holds vacuously even though both processors are forced
idle (vertical left hinge is `(i, i)`, not `(b₀, i)`). -/
theorem corollary7_part2_counterexample :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 2)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Even (Fintype.card (Fin 2)) ∧
      ((∀ w : Fin 2, Fintype.card (Fin 2) - 1 ≤ G.negDeg w) ∧
        ∀ w₁ w₂ : Fin 2, G.negDeg w₁ = Fintype.card (Fin 2) - 1 →
          G.negDeg w₂ = Fintype.card (Fin 2) - 1 →
          G.negNeighbors w₁ = G.negNeighbors w₂) ∧
      ¬ (G.CanFillVerticalOne ∧ ¬ G.HasVerticalFullHinge) := by
  let G : BipartiteDAG (Fin 2) (Fin 2) := ⟨fun _ _ => True⟩
  have hcomp : G.IsComplete := BipartiteDAG.isComplete_iff.mpr fun _ _ => trivial
  refine ⟨G, inferInstance,
    BipartiteDAG.hasAllPositiveDegrees_iff.mpr ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩,
    ⟨1, rfl⟩, ?_, fun h => (lemma2_part1 G (by decide)).mpr hcomp h.1⟩
  constructor
  · intro w
    have h : G.negDeg w = 2 := by
      simpa using G.isComplete_iff_forall_negDeg_eq.mp hcomp w
    simp [h]
  · intro w₁ w₂ h1 _
    have h : G.negDeg w₁ = 2 := by
      simpa using G.isComplete_iff_forall_negDeg_eq.mp hcomp w₁
    simp [h] at h1

/-- Sharp repair of Corollary 7, Part 2 (`paper.md:154-158`): excluding complete bipartite `G`,
the vertical left hinge is `(b₀, i)` iff condition 2a or condition 2b holds. -/
theorem corollary7_part2_repaired {B W : Type*} [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (hW2 : 2 ≤ Fintype.card W) :
    (G.CanFillVerticalOne ∧ ¬ G.HasVerticalFullHinge) ↔
      ¬ G.IsComplete ∧
      (((∀ w : W, Fintype.card B - 1 ≤ G.negDeg w) ∧
        (∀ w₁ w₂ : W, G.negDeg w₁ = Fintype.card B - 1 →
          G.negDeg w₂ = Fintype.card B - 1 → G.negNeighbors w₁ = G.negNeighbors w₂)) ∨
        (∃! w : W, G.negDeg w < Fintype.card B)) := by
  rw [lemma2_part2 G hW2]
  constructor
  · intro hor
    have hnc : ¬ G.IsComplete := by
      rcases hor with ⟨b, hb, _⟩ | ⟨w, hw, _⟩
      · obtain ⟨w, hbw⟩ := G.posDeg_lt_card_iff.mp hb
        exact fun hc => hbw (hc.edge b w)
      · obtain ⟨b, hbw⟩ := G.negDeg_lt_card_iff.mp hw
        exact fun hc => hbw (hc.edge b w)
    refine ⟨hnc, ?_⟩
    rcases hor with hb | hw
    · exact Or.inl ((lemma4_repaired G hnc).mp hb)
    · exact Or.inr hw
  · rintro ⟨hnc, h2a | h2b⟩
    · exact Or.inl ((lemma4_repaired G hnc).mpr h2a)
    · exact Or.inr h2b

/-! ### Lemma 3 (`paper.md:104-115`) and Corollary 8 (`paper.md:161-166`) -/

/-- Lemma 3, Part 1 (`paper.md:107`): processor `P₂` is forced idle at both `⌈|W|/2⌉` and
`⌈|W|/2⌉ + 1` (horizontal left hinge `(i, i)`) if and only if `G` is complete bipartite. -/
theorem lemma3_part1 {B W : Type*} (G : BipartiteDAG B W) :
    (¬ G.CanFillHorizFirst ∧ ¬ G.CanFillHorizSecond) ↔ G.IsComplete := by
  constructor
  · rintro ⟨_, h2⟩
    rw [BipartiteDAG.isComplete_iff]
    intro b w
    by_contra hne
    exact h2 ⟨w, b, hne⟩
  · intro hcomp
    exact ⟨fun ⟨_, w₂, b₁, _, _, hne⟩ => hne (hcomp.edge b₁ w₂),
      fun ⟨w₂, b₂, hne⟩ => hne (hcomp.edge b₂ w₂)⟩

/-- Counterexample to the literal statement of Lemma 3, Part 2 (`paper.md:109`): on complete
bipartite `K_{2,3}` (`|W| = 3` odd, all positive degrees), every `b ∈ B` has
`d⁺(b) = 3 ≥ |W| - 1`, yet `P₂` is idle at *both* `⌈|W|/2⌉` and `⌈|W|/2⌉ + 1`. -/
theorem lemma3_part2_counterexample :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 3)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Odd (Fintype.card (Fin 3)) ∧
      (∀ b : Fin 2, Fintype.card (Fin 3) - 1 ≤ G.posDeg b) ∧
      ¬ (¬ G.CanFillHorizFirst ∧ G.CanFillHorizSecond) := by
  let G : BipartiteDAG (Fin 2) (Fin 3) := ⟨fun _ _ => True⟩
  have hcomp : G.IsComplete := BipartiteDAG.isComplete_iff.mpr fun _ _ => trivial
  refine ⟨G, inferInstance,
    BipartiteDAG.hasAllPositiveDegrees_iff.mpr ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩,
    ⟨1, rfl⟩, ?_, fun h => ((lemma3_part1 G).mpr hcomp).2 h.2⟩
  intro b
  have h : G.posDeg b = 3 := by
    simpa using G.isComplete_iff_forall_posDeg_eq.mp hcomp b
  simp [h]

/-- Sharp repair of Lemma 3, Part 2 (`paper.md:109`): `P₂` is forced idle at `⌈|W|/2⌉` and can
be non-idle at `⌈|W|/2⌉ + 1` (horizontal left hinge `(i, b₀)`) iff `G` is not complete bipartite
and `∀ b ∈ B, d⁺(b) ≥ |W| - 1`. -/
theorem lemma3_part2_repaired {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    (¬ G.CanFillHorizFirst ∧ G.CanFillHorizSecond) ↔
      ¬ G.IsComplete ∧ ∀ b : B, Fintype.card W - 1 ≤ G.posDeg b := by
  have hsec : G.CanFillHorizSecond ↔ ¬ G.IsComplete := by
    rw [BipartiteDAG.not_isComplete_iff]
    constructor
    · rintro ⟨w, b, h⟩; exact ⟨b, w, h⟩
    · rintro ⟨b, w, h⟩; exact ⟨w, b, h⟩
  have hfir : ¬ G.CanFillHorizFirst ↔ ∀ b : B, Fintype.card W - 1 ≤ G.posDeg b := by
    constructor
    · intro hnot b
      by_contra hlt
      have hcard : 1 < #(G.nonNeighborsW b) := by
        have := G.posDeg_add_card_nonNeighborsW b; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp hcard
      exact hnot ⟨w₁, w₂, b, hwne, G.mem_nonNeighborsW.mp hw₁, G.mem_nonNeighborsW.mp hw₂⟩
    · rintro hall ⟨w₁, w₂, b, hwne, h1, h2⟩
      have hcard : 1 < #(G.nonNeighborsW b) := Finset.one_lt_card.mpr
        ⟨w₁, G.mem_nonNeighborsW.mpr h1, w₂, G.mem_nonNeighborsW.mpr h2, hwne⟩
      have hsum := G.posDeg_add_card_nonNeighborsW b
      have hge := hall b
      omega
  rw [hfir, hsec, and_comm]

/-- Lemma 3, Part 3 (`paper.md:110-114`): `P₂` can be non-idle at `⌈|W|/2⌉` but is forced idle
at `⌈|W|/2⌉ + 1` (horizontal left hinge `(b₀, i)`) iff (a) `∃ b ∈ B, d⁺(b) ≤ |W| - 2` and
(b) for every such `b` and every `w ∈ N̄_W(b)`, `d⁻(w) = |B| - 1`. -/
theorem lemma3_part3 {B W : Type*} [Fintype B] [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    (G.CanFillHorizFirst ∧ ¬ G.HasHorizontalFullHinge) ↔
      (∃ b : B, G.posDeg b + 2 ≤ Fintype.card W) ∧
      (∀ b : B, G.posDeg b + 2 ≤ Fintype.card W →
        ∀ w ∈ G.nonNeighborsW b, G.negDeg w = Fintype.card B - 1) := by
  have hfir : G.CanFillHorizFirst ↔ ∃ b : B, G.posDeg b + 2 ≤ Fintype.card W := by
    constructor
    · rintro ⟨w₁, w₂, b, hwne, h1, h2⟩
      have hcard : 1 < #(G.nonNeighborsW b) := Finset.one_lt_card.mpr
        ⟨w₁, G.mem_nonNeighborsW.mpr h1, w₂, G.mem_nonNeighborsW.mpr h2, hwne⟩
      have hsum := G.posDeg_add_card_nonNeighborsW b
      exact ⟨b, by omega⟩
    · rintro ⟨b, hb⟩
      have hcard : 1 < #(G.nonNeighborsW b) := by
        have := G.posDeg_add_card_nonNeighborsW b; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp hcard
      exact ⟨w₁, w₂, b, hwne, G.mem_nonNeighborsW.mp hw₁, G.mem_nonNeighborsW.mp hw₂⟩
  have hnh : ¬ G.HasHorizontalFullHinge ↔
      ∀ b : B, G.posDeg b + 2 ≤ Fintype.card W →
        ∀ w ∈ G.nonNeighborsW b, G.negDeg w = Fintype.card B - 1 := by
    rw [G.hasHorizontalFullHinge_iff_exists_deg]
    push Not
    rfl
  rw [hfir, hnh]

/-- Corollary 8, Part 1 (`paper.md:163`): horizontal left hinge is `(i, i)` iff `G` is complete
bipartite. -/
theorem corollary8_part1 {B W : Type*} (G : BipartiteDAG B W) :
    (¬ G.CanFillHorizFirst ∧ ¬ G.CanFillHorizSecond) ↔ G.IsComplete :=
  lemma3_part1 G

/-- Counterexample to the literal statement of Corollary 8, Part 2 (`paper.md:164`): on `K_{2,3}`,
`N̄_B(w₁) ∩ N̄_B(w₂) = ∅` for all `w₁ ≠ w₂`, yet the horizontal left hinge is `(i, i)`. -/
theorem corollary8_part2_counterexample :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 3)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Odd (Fintype.card (Fin 3)) ∧
      (∀ w₁ w₂ : Fin 3, w₁ ≠ w₂ → G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅) ∧
      ¬ (¬ G.CanFillHorizFirst ∧ G.CanFillHorizSecond) := by
  obtain ⟨G, hdec, hpos, hodd, hall, hnot⟩ := lemma3_part2_counterexample
  exact ⟨G, hdec, hpos, hodd, (lemma5 G).mp hall, hnot⟩

/-- Sharp repair of Corollary 8, Part 2 (`paper.md:164`): excluding complete bipartite `G`, the
horizontal left hinge is `(i, b₀)` iff `N̄_B(w₁) ∩ N̄_B(w₂) = ∅` for all `w₁ ≠ w₂`. -/
theorem corollary8_part2_repaired {B W : Type*} [DecidableEq B] [Fintype B]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    (¬ G.CanFillHorizFirst ∧ G.CanFillHorizSecond) ↔
      ¬ G.IsComplete ∧ ∀ w₁ w₂ : W, w₁ ≠ w₂ → G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅ := by
  have hsec : G.CanFillHorizSecond ↔ ¬ G.IsComplete := by
    rw [BipartiteDAG.not_isComplete_iff]
    constructor
    · rintro ⟨w, b, h⟩; exact ⟨b, w, h⟩
    · rintro ⟨b, w, h⟩; exact ⟨w, b, h⟩
  have hfir : ¬ G.CanFillHorizFirst ↔
      ∀ w₁ w₂ : W, w₁ ≠ w₂ → G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅ := by
    constructor
    · intro hnot w₁ w₂ hne
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb
      exact hnot ⟨w₁, w₂, b, hne, hb.1, hb.2⟩
    · rintro hall ⟨w₁, w₂, b, hne, h1, h2⟩
      have hmem : b ∈ G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ :=
        Finset.mem_inter.mpr ⟨G.mem_nonNeighborsB.mpr h1, G.mem_nonNeighborsB.mpr h2⟩
      rw [hall w₁ w₂ hne] at hmem
      exact Finset.notMem_empty b hmem
  rw [hfir, hsec, and_comm]

/-- Counterexample to the literal statement of Corollary 8, Part 3 (`paper.md:165`): even on a
non-complete bipartite DAG (`K_{2,3}` minus one edge, where the horizontal hinge is `(i, b₀)`),
the RHS of Corollary 8(3) holds vacuously because condition 3a
(`∃ w₁ ≠ w₂, N̄_B(w₁) ∩ N̄_B(w₂) ≠ ∅`) was dropped. -/
theorem corollary8_part3_counterexample :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 3)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      ¬ G.IsComplete ∧
      Odd (Fintype.card (Fin 3)) ∧
      (∀ w₁ w₂ : Fin 3, w₁ ≠ w₂ →
        #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ≤ 1 ∧
        (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 →
          G.negDeg w₁ = Fintype.card (Fin 2) - 1 ∧ G.negDeg w₂ = Fintype.card (Fin 2) - 1)) ∧
      ¬ (G.CanFillHorizFirst ∧ ¬ G.HasHorizontalFullHinge) := by
  let G : BipartiteDAG (Fin 2) (Fin 3) := ⟨fun b w => ¬ (b = 0 ∧ w = 0)⟩
  refine ⟨G, inferInstance, ?_, ?_, ⟨1, rfl⟩, ?_, ?_⟩
  · rw [BipartiteDAG.hasAllPositiveDegrees_iff]
    exact ⟨fun _ => ⟨1, by simp [G]⟩, fun _ => ⟨1, by simp [G]⟩⟩
  · rw [BipartiteDAG.not_isComplete_iff]
    exact ⟨0, 0, by simp [G]⟩
  · intro w₁ w₂ hne
    have hempty : G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb
      simp only [G, not_not] at hb
      exact hne (hb.1.2.trans hb.2.2.symm)
    simp [hempty]
  · rintro ⟨⟨w₁, w₂, b, hwne, h1, h2⟩, _⟩
    simp only [G, not_not] at h1 h2
    exact hwne (h1.2.trans h2.2.symm)

/-- Sharp repair of Corollary 8, Part 3 (`paper.md:165`): horizontal left hinge is `(b₀, i)` iff
there exist distinct `w₁ ≠ w₂ ∈ W` with `N̄_B(w₁) ∩ N̄_B(w₂) ≠ ∅` AND Lemma 6(2) holds. -/
theorem corollary8_part3_repaired {B W : Type*} [DecidableEq B] [Fintype B]
    (G : BipartiteDAG B W) [DecidableRel G.edge] :
    (G.CanFillHorizFirst ∧ ¬ G.HasHorizontalFullHinge) ↔
      (∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ (G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂).Nonempty) ∧
      (∀ w₁ w₂ : W, w₁ ≠ w₂ →
        #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ≤ 1 ∧
        (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 →
          G.negDeg w₁ = Fintype.card B - 1 ∧ G.negDeg w₂ = Fintype.card B - 1)) := by
  have hfir : G.CanFillHorizFirst ↔
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ (G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂).Nonempty := by
    constructor
    · rintro ⟨w₁, w₂, b, hwne, h1, h2⟩
      exact ⟨w₁, w₂, hwne, b, Finset.mem_inter.mpr
        ⟨G.mem_nonNeighborsB.mpr h1, G.mem_nonNeighborsB.mpr h2⟩⟩
    · rintro ⟨w₁, w₂, hwne, b, hb⟩
      rw [Finset.mem_inter, G.mem_nonNeighborsB, G.mem_nonNeighborsB] at hb
      exact ⟨w₁, w₂, b, hwne, hb.1, hb.2⟩
  have hnh : ¬ G.HasHorizontalFullHinge ↔
      ∀ w₁ w₂ : W, w₁ ≠ w₂ →
        #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ≤ 1 ∧
        (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 →
          G.negDeg w₁ = Fintype.card B - 1 ∧ G.negDeg w₂ = Fintype.card B - 1) := by
    rw [G.hasHorizontalFullHinge_iff_not_lemma6]
    constructor
    · intro hnot w₁ w₂ hne
      constructor
      · by_contra hgt
        exact hnot ⟨w₁, w₂, hne, Or.inl (by omega)⟩
      · intro hcard1
        by_contra hbad
        have hor : G.negDeg w₁ ≠ Fintype.card B - 1 ∨ G.negDeg w₂ ≠ Fintype.card B - 1 := by
          by_contra h
          push Not at h
          exact hbad h
        exact hnot ⟨w₁, w₂, hne, Or.inr ⟨hcard1, hor⟩⟩
    · rintro hall ⟨w₁, w₂, hne, hge2 | ⟨hcard1, hdeg⟩⟩
      · have := (hall w₁ w₂ hne).1; omega
      · have ⟨hd1, hd2⟩ := (hall w₁ w₂ hne).2 hcard1
        exact hdeg.elim (fun h => h hd1) (fun h => h hd2)
  rw [hfir, hnh]

/-! ### Exact Optimal Makespan Characterization and Corollaries 9 & 10 -/

/-- For any depth-one bipartite DAG with `|B| + |W|` odd (`B, W` nonempty),
`optMakespan G = ⌈(|B| + |W|)/2⌉` if and only if `G` is not complete bipartite. -/
theorem depthOne_optMakespan_eq_ceil_half_iff_of_odd_sum {B W : Type*} [Fintype B] [Fintype W]
    [Nonempty B] [Nonempty W] (G : BipartiteDAG B W)
    (hodd : Odd (Fintype.card B + Fintype.card W)) :
    optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ↔ ¬ G.IsComplete := by
  constructor
  · intro heq hcomp
    obtain ⟨σ, hopt, hσeq⟩ := exists_isOptimal_of_exists_isFeasible G.exists_isFeasible
    have hge := G.complete_makespan_ge hcomp hopt.isFeasible
    omega
  · intro hnc
    obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_odd_sum_not_complete hodd hnc
    exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan

/-- Counterexample 1 to the literal statement of Corollary 9 (`paper.md:169`, even `|B| = 4`,
even `|W| = 4`, connected, all positive degrees): `w₀, w₁` share the same two non-neighbors
`{b₂, b₃}` while `w₂, w₃` are adjacent to all of `B`. Thus `optMakespan = 4 = ⌈8/2⌉`, yet no
`w₁, w₂ ∈ W` satisfy `d⁻(w₁) ≤ |B| - 1 ∧ d⁻(w₂) ≤ |B| - 1 ∧ N⁻(w₁) ≠ N⁻(w₂)`. -/
theorem corollary9_counterexample_evenB :
    ∃ (G : BipartiteDAG (Fin 4) (Fin 4)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Even (Fintype.card (Fin 4)) ∧
      optMakespan G.toDigraph = (Fintype.card (Fin 4) + Fintype.card (Fin 4) + 1) / 2 ∧
      ¬ (∃ w₁ w₂ : Fin 4,
          G.negDeg w₁ ≤ Fintype.card (Fin 4) - 1 ∧
          G.negDeg w₂ ≤ Fintype.card (Fin 4) - 1 ∧
          G.negNeighbors w₁ ≠ G.negNeighbors w₂) := by
  let G : BipartiteDAG (Fin 4) (Fin 4) := ⟨fun b w => w.val ≥ 2 ∨ b.val < 2⟩
  refine ⟨G, inferInstance, ?_, ⟨2, rfl⟩, ?_, ?_⟩
  · rw [BipartiteDAG.hasAllPositiveDegrees_iff]
    exact ⟨fun _ => ⟨2, by simp [G]⟩, fun _ => ⟨0, by simp [G]⟩⟩
  · have hfull : G.HasVerticalFullHinge :=
      BipartiteDAG.hasVerticalFullHinge_iff.mpr
        ⟨0, 1, 2, 3, by decide, by decide, by simp [G], by simp [G]⟩
    obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_even_verticalFullHinge ⟨2, rfl⟩ hfull
    exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan
  · rintro ⟨w₁, w₂, h1, h2, hne⟩
    have hw1 : w₁.val < 2 := by
      by_contra hge
      have hdeg : G.negDeg w₁ = 4 := by
        have h : G.negNeighbors w₁ = Finset.univ := by ext b; simp [G]; omega
        rw [G.negDeg_eq_card, h]; decide
      simp [hdeg] at h1
    have hw2 : w₂.val < 2 := by
      by_contra hge
      have hdeg : G.negDeg w₂ = 4 := by
        have h : G.negNeighbors w₂ = Finset.univ := by ext b; simp [G]; omega
        rw [G.negDeg_eq_card, h]; decide
      simp [hdeg] at h2
    apply hne
    ext b
    simp only [BipartiteDAG.mem_negNeighbors, G]
    omega

/-- Counterexample 2 to the literal statement of Corollary 9 (`paper.md:169`, odd `|B| = 3`,
even `|W| = 2`, all positive degrees): deleting one edge `(b₀, w₀)` leaves only one sink with
`d⁻(w) < |B|`, so the literal RHS is false, yet `optMakespan = 3 = ⌈5/2⌉`. -/
theorem corollary9_counterexample_oddB :
    ∃ (G : BipartiteDAG (Fin 3) (Fin 2)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Even (Fintype.card (Fin 2)) ∧
      optMakespan G.toDigraph = (Fintype.card (Fin 3) + Fintype.card (Fin 2) + 1) / 2 ∧
      ¬ (∃ w₁ w₂ : Fin 2,
          G.negDeg w₁ ≤ Fintype.card (Fin 3) - 1 ∧
          G.negDeg w₂ ≤ Fintype.card (Fin 3) - 1 ∧
          G.negNeighbors w₁ ≠ G.negNeighbors w₂) := by
  let G : BipartiteDAG (Fin 3) (Fin 2) := ⟨fun b w => ¬ (b = 0 ∧ w = 0)⟩
  refine ⟨G, inferInstance, ?_, ⟨1, rfl⟩, ?_, ?_⟩
  · rw [BipartiteDAG.hasAllPositiveDegrees_iff]
    exact ⟨fun _ => ⟨1, by simp [G]⟩, fun _ => ⟨1, by simp [G]⟩⟩
  · exact (depthOne_optMakespan_eq_ceil_half_iff_of_odd_sum G ⟨2, rfl⟩).mpr
      (BipartiteDAG.not_isComplete_iff.mpr ⟨0, 0, by simp [G]⟩)
  · rintro ⟨w₁, w₂, h1, h2, hne⟩
    have hw : ∀ w : Fin 2, G.negDeg w ≤ 2 → w = 0 := by
      intro w hw
      fin_cases w
      · rfl
      · change G.negDeg 1 ≤ 2 at hw
        have h : G.negNeighbors 1 = Finset.univ := by ext b; simp [G]
        have hd : G.negDeg 1 = 3 := by rw [G.negDeg_eq_card, h]; decide
        omega
    have e1 := hw w₁ (by simpa using h1)
    have e2 := hw w₂ (by simpa using h2)
    exact hne (by rw [e1, e2])

/-- Sharp repair of Corollary 9 (`paper.md:169`) when `|B|` and `|W|` are both even
(`B, W` nonempty): `optMakespan = ⌈|B ∪ W|/2⌉` iff there exist distinct `w₁ ≠ w₂ ∈ W` with
`d⁻(w₁) < |B|`, `d⁻(w₂) < |B|`, and `N⁻(w₁) ≠ N⁻(w₂) ∨ d⁻(w₁) ≤ |B| - 2`. -/
theorem corollary9_repaired_evenB {B W : Type*} [Fintype B] [Fintype W] [Nonempty B] [Nonempty W]
    (G : BipartiteDAG B W) [DecidableRel G.edge]
    (hBeven : Even (Fintype.card B)) (hWeven : Even (Fintype.card W)) :
    optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ↔
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧
        G.negDeg w₁ < Fintype.card B ∧ G.negDeg w₂ < Fintype.card B ∧
        (G.negNeighbors w₁ ≠ G.negNeighbors w₂ ∨ G.negDeg w₁ + 2 ≤ Fintype.card B) := by
  rw [← G.hasVerticalFullHinge_iff_cor9_repaired]
  constructor
  · intro heq
    obtain ⟨σ, hopt, hσeq⟩ := exists_isOptimal_of_exists_isFeasible G.exists_isFeasible
    exact G.hasVerticalFullHinge_of_tight_even_even hBeven hWeven hopt.isFeasible (by omega)
  · intro hfull
    obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_even_verticalFullHinge hWeven hfull
    exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan

/-- Complete characterization of Corollary 9 for ALL even `|W| ≥ 2` and ALL nonempty `B`. -/
theorem corollary9_repaired_full {B W : Type*} [Fintype B] [Fintype W] [Nonempty B] [Nonempty W]
    (G : BipartiteDAG B W) (hWeven : Even (Fintype.card W)) :
    optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ↔
      (Even (Fintype.card B) ∧ G.HasVerticalFullHinge) ∨
      (Odd (Fintype.card B) ∧ ¬ G.IsComplete) := by
  classical
  rcases Nat.even_or_odd (Fintype.card B) with hBe | hBo
  · have hno : ¬ Odd (Fintype.card B) := Nat.not_odd_iff_even.mpr hBe
    simp only [hBe, hno, true_and, false_and, or_false]
    rw [corollary9_repaired_evenB G hBe hWeven, ← G.hasVerticalFullHinge_iff_cor9_repaired]
  · have hne : ¬ Even (Fintype.card B) := Nat.not_even_iff_odd.mpr hBo
    have hsum : Odd (Fintype.card B + Fintype.card W) := by
      obtain ⟨j, hj⟩ := hBo; obtain ⟨k, hk⟩ := hWeven; exact ⟨j + k, by omega⟩
    simp only [hBo, hne, true_and, false_and, false_or]
    exact depthOne_optMakespan_eq_ceil_half_iff_of_odd_sum G hsum

/-- Counterexample 1 to the literal statement of Corollary 10 (`paper.md:173-177`, even `|B| = 2`,
odd `|W| = 3`, all positive degrees): deleting one edge `(b₀, w₀)` yields `optMakespan = 3 = ⌈5/2⌉`
even though `N̄_B(w₁) ∩ N̄_B(w₂) = ∅` for all `w₁ ≠ w₂`. -/
theorem corollary10_counterexample_evenB :
    ∃ (G : BipartiteDAG (Fin 2) (Fin 3)) (_ : DecidableRel G.edge),
      G.HasAllPositiveDegrees ∧
      Odd (Fintype.card (Fin 3)) ∧
      optMakespan G.toDigraph = (Fintype.card (Fin 2) + Fintype.card (Fin 3) + 1) / 2 ∧
      ¬ (∃ w₁ w₂ : Fin 3, w₁ ≠ w₂ ∧
          (2 ≤ #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ∨
            (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 ∧
              (G.negDeg w₁ ≠ Fintype.card (Fin 2) - 1 ∨
                G.negDeg w₂ ≠ Fintype.card (Fin 2) - 1)))) := by
  let G : BipartiteDAG (Fin 2) (Fin 3) := ⟨fun b w => ¬ (b = 0 ∧ w = 0)⟩
  refine ⟨G, inferInstance, ?_, ⟨1, rfl⟩, ?_, ?_⟩
  · rw [BipartiteDAG.hasAllPositiveDegrees_iff]
    exact ⟨fun _ => ⟨1, by simp [G]⟩, fun _ => ⟨1, by simp [G]⟩⟩
  · exact (depthOne_optMakespan_eq_ceil_half_iff_of_odd_sum G ⟨2, rfl⟩).mpr
      (BipartiteDAG.not_isComplete_iff.mpr ⟨0, 0, by simp [G]⟩)
  · rw [← G.hasHorizontalFullHinge_iff_not_lemma6, BipartiteDAG.hasHorizontalFullHinge_iff]
    rintro ⟨w₁, w₂, b₁, _, hwne, _, h11, h12, _⟩
    simp only [G, not_not] at h11 h12
    exact hwne (h11.2.trans h12.2.symm)

/-- Counterexample 2 to the literal statement of Corollary 10 (`paper.md:173-177`, `|W| = 1`,
odd `|B| = 3`, `w₀` has 2 non-neighbors): `optMakespan = 2 = ⌈4/2⌉` even though no distinct
`w₁ ≠ w₂ ∈ W` exist. -/
theorem corollary10_counterexample_W1 :
    ∃ (G : BipartiteDAG (Fin 3) (Fin 1)) (_ : DecidableRel G.edge),
      G.HasSinkPreds ∧
      Odd (Fintype.card (Fin 1)) ∧
      Odd (Fintype.card (Fin 3)) ∧
      optMakespan G.toDigraph = (Fintype.card (Fin 3) + Fintype.card (Fin 1) + 1) / 2 ∧
      ¬ (∃ w₁ w₂ : Fin 1, w₁ ≠ w₂ ∧
          (2 ≤ #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ∨
            (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 ∧
              (G.negDeg w₁ ≠ Fintype.card (Fin 3) - 1 ∨
                G.negDeg w₂ ≠ Fintype.card (Fin 3) - 1)))) := by
  let G : BipartiteDAG (Fin 3) (Fin 1) := ⟨fun b _ => b = 2⟩
  refine ⟨G, inferInstance, BipartiteDAG.hasSinkPreds_iff.mpr (fun _ => ⟨2, rfl⟩),
    ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · obtain ⟨σ, hσ, hσeq⟩ :=
      G.exists_tight_of_cardW_one rfl (by decide) ⟨0, 0, 1, by decide, by simp [G], by simp [G]⟩
    exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan
  · rintro ⟨w₁, w₂, hwne, _⟩
    exact hwne (Subsingleton.elim w₁ w₂)

/-- Sharp repair of Corollary 10 (`paper.md:173-177`) for `|W| ≥ 3` odd and `|B| ≥ 3` odd:
in this regime, the paper's Corollary 10 condition is exact. -/
theorem corollary10_repaired_oddB {B W : Type*} [DecidableEq B] [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) [DecidableRel G.edge]
    (hBodd : Odd (Fintype.card B)) (hB3 : 3 ≤ Fintype.card B)
    (hWodd : Odd (Fintype.card W)) (hW3 : 3 ≤ Fintype.card W) :
    optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ↔
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧
        (2 ≤ #(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) ∨
          (#(G.nonNeighborsB w₁ ∩ G.nonNeighborsB w₂) = 1 ∧
            (G.negDeg w₁ ≠ Fintype.card B - 1 ∨ G.negDeg w₂ ≠ Fintype.card B - 1))) := by
  rw [← G.hasHorizontalFullHinge_iff_not_lemma6]
  constructor
  · intro heq
    obtain ⟨σ, hopt, hσeq⟩ := exists_isOptimal_of_exists_isFeasible G.exists_isFeasible
    obtain ⟨w₂, b₁, h12, hW, hB⟩ :=
      G.tight_odd_odd_structure hBodd hWodd hopt.isFeasible (by omega)
    obtain ⟨w₁, hwne, h11⟩ := hW hW3
    obtain ⟨b₂, hbne, h22⟩ := hB hB3
    exact BipartiteDAG.hasHorizontalFullHinge_iff.mpr ⟨w₁, w₂, b₁, b₂, hwne, hbne, h11, h12, h22⟩
  · intro hfull
    obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_odd_horizontalFullHinge hWodd hW3 hfull
    exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan

/-- Complete characterization of Corollary 10 for ALL odd `|W| ≥ 1` and ALL nonempty `B`. -/
theorem corollary10_repaired_full {B W : Type*} [Fintype B] [Fintype W] [Nonempty B] [Nonempty W]
    (G : BipartiteDAG B W) (hWodd : Odd (Fintype.card W)) :
    optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ↔
      (Even (Fintype.card B) ∧ ¬ G.IsComplete) ∨
      (Odd (Fintype.card B) ∧
        ((Fintype.card B = 1 ∧ Fintype.card W = 1 ∧ ¬ G.IsComplete) ∨
         (Fintype.card W = 1 ∧ 3 ≤ Fintype.card B ∧
            ∃ (w : W) (b₁ b₂ : B), b₁ ≠ b₂ ∧ ¬ G.edge b₁ w ∧ ¬ G.edge b₂ w) ∨
         (Fintype.card B = 1 ∧ 3 ≤ Fintype.card W ∧
            ∃ (b : B) (w₁ w₂ : W), w₁ ≠ w₂ ∧ ¬ G.edge b w₁ ∧ ¬ G.edge b w₂) ∨
         (3 ≤ Fintype.card B ∧ 3 ≤ Fintype.card W ∧ G.HasHorizontalFullHinge))) := by
  rcases Nat.even_or_odd (Fintype.card B) with hBe | hBo
  · have hno : ¬ Odd (Fintype.card B) := Nat.not_odd_iff_even.mpr hBe
    have hsum : Odd (Fintype.card B + Fintype.card W) := by
      obtain ⟨j, hj⟩ := hBe; obtain ⟨k, hk⟩ := hWodd; exact ⟨j + k, by omega⟩
    simp only [hBe, hno, true_and, false_and, or_false]
    exact depthOne_optMakespan_eq_ceil_half_iff_of_odd_sum G hsum
  · have hne : ¬ Even (Fintype.card B) := Nat.not_even_iff_odd.mpr hBo
    simp only [hBo, hne, true_and, false_and, false_or]
    obtain ⟨j, hj⟩ := hBo
    obtain ⟨k, hk⟩ := hWodd
    constructor
    · intro heq
      obtain ⟨σ, hopt, hσeq⟩ := exists_isOptimal_of_exists_isFeasible G.exists_isFeasible
      obtain ⟨w₂, b₁, h12, hW, hB⟩ :=
        G.tight_odd_odd_structure ⟨j, hj⟩ ⟨k, hk⟩ hopt.isFeasible (by omega)
      rcases eq_or_ne j 0 with rfl | hj0 <;> rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl ⟨by omega, by omega, BipartiteDAG.not_isComplete_iff.mpr ⟨b₁, w₂, h12⟩⟩
      · obtain ⟨w₁, hwne, h11⟩ := hW (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, b₁, w₁, w₂, hwne, h11, h12⟩))
      · obtain ⟨b₂, hbne, h22⟩ := hB (by omega)
        exact Or.inr (Or.inl ⟨by omega, by omega, w₂, b₁, b₂, hbne, h12, h22⟩)
      · obtain ⟨w₁, hwne, h11⟩ := hW (by omega)
        obtain ⟨b₂, hbne, h22⟩ := hB (by omega)
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
          BipartiteDAG.hasHorizontalFullHinge_iff.mpr
            ⟨w₁, w₂, b₁, b₂, hwne, hbne, h11, h12, h22⟩⟩))
    · rintro (⟨hB1, hW1, hnc⟩ | ⟨hW1, hB3, hnon⟩ | ⟨hB1, hW3, hnon⟩ | ⟨_, hW3, hfull⟩)
      · obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_card_one_one hB1 hW1 hnc
        exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan
      · obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_cardW_one hW1 hB3 hnon
        exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan
      · obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_cardB_one hB1 ⟨k, hk⟩ hW3 hnon
        exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan
      · obtain ⟨σ, hσ, hσeq⟩ := G.exists_tight_of_odd_horizontalFullHinge ⟨k, hk⟩ hW3 hfull
        exact le_antisymm (hσeq ▸ optMakespan_le_makespan hσ) G.ceil_half_le_optMakespan

/-- Complete depth-one optimal makespan dichotomy: for every depth-one bipartite DAG,
`optMakespan G` is either `⌈(|B| + |W|)/2⌉` or `⌈(|B| + |W|)/2⌉ + 1`, and an optimal schedule
always exists (realizing Procedures Vertical Hinge and Horizontal Hinge, `paper.md:180-215`). -/
theorem BipartiteDAG.optMakespan_eq_ceil_half_or_succ {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) :
    (optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 ∨
      optMakespan G.toDigraph = (Fintype.card B + Fintype.card W + 1) / 2 + 1) ∧
    ∃ σ : Schedule (B ⊕ W), IsOptimal G.toDigraph σ := by
  have hge := G.ceil_half_le_optMakespan
  have hle := G.optMakespan_le_ceil_half_add_one
  obtain ⟨σ, hopt, _⟩ := exists_isOptimal_of_exists_isFeasible G.exists_isFeasible
  exact ⟨by omega, σ, hopt⟩

end Papers.arxiv_2203_15726
