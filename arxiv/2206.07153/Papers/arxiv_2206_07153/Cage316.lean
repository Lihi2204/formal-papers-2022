module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Exoo, "A Mixed Graph Achieving A
   Moore-like Bound", arXiv:2206.07153, https://arxiv.org/abs/2206.07153. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07153.ExooGraph
public import Papers.arxiv_2206_07153.AHMBound
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2206_07153.PrismExistence

/-!
# Mixed Girth Six, Cage Optimality `f(3, 1, 6) = 30`, and Source Discrepancy Witnesses

This module completes the proof of Theorem 2 from Geoffrey Exoo, *"A Mixed Graph Achieving a
Moore-like Bound"* (`arXiv:2206.07153v2`), proving that `exooGraph` has mixed girth `6` and hence
attains equality in the AHM lower bound `f(3, 1, 6) = 30`, constructs formal witnesses for the
compiled source discrepancies, and records unconditional non-vacuity witnesses for `g = 1` and
`g = 2` general mixed graphs.

## Main declarations

- `Papers.arxiv_2206_07153.mixedEgirth_exooGraph`,
  `Papers.arxiv_2206_07153.mixedGirth_exooGraph`: exact mixed girth `6` of `exooGraph`.
- `Papers.arxiv_2206_07153.isSimpleRZG_exooGraph`,
  `Papers.arxiv_2206_07153.isRZG_exooGraph`,
  `Papers.arxiv_2206_07153.mixedCageOrder_three_one_six`,
  `Papers.arxiv_2206_07153.simpleMixedCageOrder_three_one_six`,
  `Papers.arxiv_2206_07153.exooGraph_isMixedCage`,
  `Papers.arxiv_2206_07153.exooGraph_isSimpleMixedCage`:
  proof of Theorem 2 ($f(3, 1, 6) = 30$) and that `exooGraph` is a `(3, 1, 6)`-cage in both
  general and simple mixed graphs.
- `Papers.arxiv_2206_07153.literalExooGraph`,
  `Papers.arxiv_2206_07153.not_isRZG_literalExooGraph`,
  `Papers.arxiv_2206_07153.antipodal_of_digon_zero_of_six_le_mixedEgirth`,
  `Papers.arxiv_2206_07153.exooGraph_satisfies_antipodal_hyps`:
  formal verification of the two `note.tex` lines 148–154 specification discrepancies and a
  non-vacuity witness for the antipodal-chord uniqueness theorem.
- `Papers.arxiv_2206_07153.k33_diameter_two_lt_mooreBoundOdd`,
  `Papers.arxiv_2206_07153.not_eq_one_ge_bound`: $K_{3,3}$ counterexample and direct disproof
  of the reversed inequality sign in Equation (1) (`note.tex`, lines 83–87).
- `Papers.arxiv_2206_07153.exists_isRZG_one_one_one_fin_two`,
  `Papers.arxiv_2206_07153.exists_isRZG_one_one_two_fin_two_zmod_two`:
  unconditional non-vacuity witnesses for general `(1, 1, 1)`- and `(1, 1, 2)`-graphs.

## Source correspondence

- `note.tex` (`arXiv:2206.07153v2`):
  - Theorem 2 (`f(3, 1, 6) = 30`, lines 116–124): `mixedCageOrder_three_one_six`,
    `exooGraph_isMixedCage`.
  - Equation (1) (`note.tex`, lines 83–87): `k33_diameter_two_lt_mooreBoundOdd`,
    `not_eq_one_ge_bound`.
  - Specification items `(a)–(e)` (`note.tex`, lines 148–154): `not_isRZG_literalExooGraph`,
    `antipodal_of_digon_zero_of_six_le_mixedEgirth`, `exooGraph_satisfies_antipodal_hyps`.

## Formalization notes

- `note.tex`, lines 148–154: `(a)` restricts directed `10`-cycles to `V₀`, and `(b)–(e)` omit the
  five antipodal chords on `V₀` (both discrepancies are formally witnessed here).
- `note.tex`, lines 83–87, Equation (1): writes `≥` instead of `≤` in the upper bound for
  $r$-regular graphs of diameter $d$ (witnessed and directly disproved via $K_{3,3}$).
-/

public section

open Finset Function TauCeti

namespace Papers.arxiv_2206_07153

/-! ### 1. Mixed Girth `6` of `exooGraph` -/

section GirthSix

private def exooOutList : Fin 3 × ZMod 10 → List (Fin 3 × ZMod 10)
  | (0, j) => [(0, j + 5), (1, j), (2, j + 5), (0, j + 1)]
  | (1, j) => [(0, j), (2, j + 2), (2, j - 2), (1, j + 1)]
  | (2, j) => [(0, j + 5), (1, j - 2), (1, j + 2), (2, j + 1)]

private def exooInList : Fin 3 × ZMod 10 → List (Fin 3 × ZMod 10)
  | (0, j) => [(0, j + 5), (1, j), (2, j + 5), (0, j - 1)]
  | (1, j) => [(0, j), (2, j + 2), (2, j - 2), (1, j - 1)]
  | (2, j) => [(0, j + 5), (1, j - 2), (1, j + 2), (2, j - 1)]

private lemma mem_exooOutList_of_adj {u v : Fin 3 × ZMod 10}
    (h : exooGraph.toDigraph.Adj u v) : v ∈ exooOutList u := by
  rcases u with ⟨i, j⟩
  rcases v with ⟨i', k⟩
  have h55 : (5 + 5 : ZMod 10) = 0 := by decide
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases (MixedGraph.toDigraph_adj _ _ _).mp h with hd | ha
  · rw [exooGraph_digon_adj, exooDigonAdj_def] at hd
    dsimp only at hd
    rcases hi with rfl | rfl | rfl <;>
      rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      first
      | exact absurd h1 (by decide)
      | (subst h2; simp [exooOutList, h3, add_assoc, h55])
  · rw [exooGraph_arc, exooArc_def] at ha
    dsimp only at ha
    rcases ha with ⟨h1, h2⟩
    rw [← h1]
    rcases hi with rfl | rfl | rfl <;> simp [exooOutList, h2]

private lemma mem_exooInList_of_adj {u v : Fin 3 × ZMod 10}
    (h : exooGraph.toDigraph.Adj u v) : u ∈ exooInList v := by
  rcases u with ⟨i, j⟩
  rcases v with ⟨i', k⟩
  have h55 : (5 + 5 : ZMod 10) = 0 := by decide
  have hi' : i' = 0 ∨ i' = 1 ∨ i' = 2 := by fin_cases i' <;> decide
  rcases (MixedGraph.toDigraph_adj _ _ _).mp h with hd | ha
  · rw [exooGraph_digon_adj, exooDigonAdj_def] at hd
    dsimp only at hd
    rcases hi' with rfl | rfl | rfl <;>
      rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      first
      | exact absurd h2 (by decide)
      | (subst h1; simp [exooInList, h3, add_assoc, h55])
  · rw [exooGraph_arc, exooArc_def] at ha
    dsimp only at ha
    rcases ha with ⟨h1, h2⟩
    rw [h1]
    have hj : j = k - 1 := by linear_combination -h2
    rcases hi' with rfl | rfl | rfl <;> simp [exooInList, hj]

private def checkNo3 (s : Fin 3 × ZMod 10) : Bool :=
  (exooOutList s).all fun v₁ ↦
    (exooOutList v₁).all fun v₂ ↦
      !(decide (v₂ ∈ exooInList s) && decide [v₁, v₂, s].Nodup)

private def checkNo4 (s : Fin 3 × ZMod 10) : Bool :=
  (exooOutList s).all fun v₁ ↦
    (exooOutList v₁).all fun v₂ ↦
      (exooOutList v₂).all fun v₃ ↦
        !(decide (v₃ ∈ exooInList s) && decide [v₁, v₂, v₃, s].Nodup)

private def checkNo5Step (s v₁ : Fin 3 × ZMod 10) : Bool :=
  (exooOutList v₁).all fun v₂ ↦
    (exooInList s).all fun v₄ ↦
      (exooInList v₄).all fun v₃ ↦
        !(decide (v₃ ∈ exooOutList v₂) && decide [v₁, v₂, v₃, v₄, s].Nodup)

private lemma checkNo5_zero :
    ∀ v₁ ∈ exooOutList (0, 0), checkNo5Step (0, 0) v₁ = true := by
  intro v₁ hv₁
  simp only [exooOutList, zero_add, List.mem_cons, List.not_mem_nil, or_false] at hv₁
  rcases hv₁ with rfl | rfl | rfl | rfl <;> decide

private lemma checkNo5_one :
    ∀ v₁ ∈ exooOutList (1, 0), checkNo5Step (1, 0) v₁ = true := by
  intro v₁ hv₁
  simp only [exooOutList, zero_add, zero_sub, List.mem_cons, List.not_mem_nil, or_false] at hv₁
  rcases hv₁ with rfl | rfl | rfl | rfl <;> decide

private lemma exoo_no_short_cycle_of_checks (s : Fin 3 × ZMod 10)
    (hno3 : checkNo3 s = true) (hno4 : checkNo4 s = true)
    (hno5 : ∀ v₁ ∈ exooOutList s, checkNo5Step s v₁ = true)
    (c : ArrowWalk exooGraph.toDigraph.AdjHom s s) (hc : exooGraph.IsMixedCycle c)
    (hlt : c.length < 6) : False := by
  have h3_len : 3 ≤ c.length := hc.three_le_length
  have htail : (ArrowWalk.vertices c).tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc.1).2
  cases c with
  | nil => simp [ArrowWalk.length] at h3_len
  | @cons v_end _ p₄ e₄ =>
    cases p₄ with
    | nil => simp [ArrowWalk.length] at h3_len
    | @cons v_a _ p₃ e₃ =>
      cases p₃ with
      | nil => simp [ArrowWalk.length] at h3_len
      | @cons v_b _ p₂ e₂ =>
        cases p₂ with
        | nil =>
          have hv₁ := mem_exooOutList_of_adj e₂.down
          have hv₂ := mem_exooOutList_of_adj e₃.down
          have hv₃ := mem_exooInList_of_adj e₄.down
          have hnod : ([v_a, v_end, s] : List (Fin 3 × ZMod 10)).Nodup := by
            simpa [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil] using htail
          have h1 := List.all_eq_true.mp hno3 v_a hv₁
          have h2 := List.all_eq_true.mp h1 v_end hv₂
          simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
            decide_eq_false_iff_not] at h2
          exact h2.elim (fun h ↦ h hv₃) (fun h ↦ h hnod)
        | @cons v_c _ p₁ e₁ =>
          cases p₁ with
          | nil =>
            have hv₁ := mem_exooOutList_of_adj e₁.down
            have hv₂ := mem_exooOutList_of_adj e₂.down
            have hv₃ := mem_exooOutList_of_adj e₃.down
            have hv₄ := mem_exooInList_of_adj e₄.down
            have hnod : ([v_b, v_a, v_end, s] : List (Fin 3 × ZMod 10)).Nodup := by
              simpa [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil] using htail
            have h1 := List.all_eq_true.mp hno4 v_b hv₁
            have h2 := List.all_eq_true.mp h1 v_a hv₂
            have h3 := List.all_eq_true.mp h2 v_end hv₃
            simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
              decide_eq_false_iff_not] at h3
            exact h3.elim (fun h ↦ h hv₄) (fun h ↦ h hnod)
          | @cons v_d _ p₀ e₀ =>
            cases p₀ with
            | nil =>
              have hv₁ := mem_exooOutList_of_adj e₀.down
              have hv₂ := mem_exooOutList_of_adj e₁.down
              have hv₃ := mem_exooOutList_of_adj e₂.down
              have hv₄ := mem_exooInList_of_adj e₄.down
              have hv₅ := mem_exooInList_of_adj e₃.down
              have hnod : ([v_c, v_b, v_a, v_end, s] : List (Fin 3 × ZMod 10)).Nodup := by
                simpa [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil] using htail
              have h1 := List.all_eq_true.mp (hno5 v_c hv₁) v_b hv₂
              have h2 := List.all_eq_true.mp h1 v_end hv₄
              have h3 := List.all_eq_true.mp h2 v_a hv₅
              simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
                decide_eq_false_iff_not] at h3
              exact h3.elim (fun h ↦ h hv₃) (fun h ↦ h hnod)
            | cons _ _ =>
              change _ + 6 < 6 at hlt
              omega

private def exooRotIter : ℕ → exooGraph.Iso exooGraph
  | 0 => MixedGraph.Iso.refl exooGraph
  | n + 1 => (exooRotIter n).trans exooRot

private lemma exooRotIter_apply (n : ℕ) (i : Fin 3) (j : ZMod 10) :
    exooRotIter n (i, j) = (i, j + n) := by
  induction n with
  | zero => simp [exooRotIter]
  | succ m ih =>
    rw [exooRotIter, MixedGraph.Iso.trans_apply, ih, exooRot_apply]
    ext <;> simp [Nat.cast_add, add_assoc]

private lemma no_short_cycle_of_iso {s w : Fin 3 × ZMod 10} (φ : exooGraph.Iso exooGraph)
    (hφ : φ s = w) (hno3 : checkNo3 w = true) (hno4 : checkNo4 w = true)
    (hno5 : ∀ v₁ ∈ exooOutList w, checkNo5Step w v₁ = true)
    (c : ArrowWalk exooGraph.toDigraph.AdjHom s s) (hc : exooGraph.IsMixedCycle c)
    (hlt : c.length < 6) : False := by
  subst hφ
  exact exoo_no_short_cycle_of_checks (φ s) hno3 hno4 hno5 (φ.mapMixedWalk c)
    ((φ.isMixedCycle_map_iff c).mpr hc) (by simpa [φ.length_mapMixedWalk] using hlt)

private lemma six_le_mixedEgirth_exooGraph : (6 : ℕ∞) ≤ exooGraph.mixedEgirth := by
  rw [MixedGraph.le_mixedEgirth_iff]
  rintro ⟨i, j⟩ c hc
  by_contra hlt
  have hltN : c.length < 6 := Nat.cast_lt.mp (not_le.mp hlt)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · exact no_short_cycle_of_iso (exooRotIter (-j).val)
      (by rw [exooRotIter_apply, ZMod.natCast_zmod_val, add_neg_cancel])
      (by decide) (by decide) checkNo5_zero c hc hltN
  · exact no_short_cycle_of_iso (exooRotIter (-j).val)
      (by rw [exooRotIter_apply, ZMod.natCast_zmod_val, add_neg_cancel])
      (by decide) (by decide) checkNo5_one c hc hltN
  · exact no_short_cycle_of_iso (exooSwap.trans (exooRotIter (-(j + 5)).val))
      (by
        rw [MixedGraph.Iso.trans_apply, exooSwap_two, exooRotIter_apply, ZMod.natCast_zmod_val,
          add_neg_cancel])
      (by decide) (by decide) checkNo5_one c hc hltN

/-- Exoo's `30`-vertex mixed graph has extended mixed girth `6`. -/
@[simp] theorem mixedEgirth_exooGraph : exooGraph.mixedEgirth = 6 := by
  refine le_antisymm ?_ six_le_mixedEgirth_exooGraph
  let c : ArrowWalk exooGraph.toDigraph.AdjHom (0, (0 : ZMod 10)) (0, 0) :=
    ((((((ArrowWalk.nil (0, (0 : ZMod 10))).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (by decide : exooGraph.arc (0, 0) (0, 1)))⟩).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (by decide : exooGraph.arc (0, 1) (0, 2)))⟩).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (by decide : exooGraph.arc (0, 2) (0, 3)))⟩).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (by decide : exooGraph.arc (0, 3) (0, 4)))⟩).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr (.inr (by decide : exooGraph.arc (0, 4) (0, 5)))⟩).cons
      ⟨(MixedGraph.toDigraph_adj _ _ _).mpr
        (.inl (by decide : exooGraph.digon.Adj (0, 5) (0, 0)))⟩
  have hc : exooGraph.IsMixedCycle c := by
    rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
    refine ⟨⟨by simp [c, ArrowWalk.length], ?_⟩, by simp [c, ArrowWalk.length]⟩
    change ([(0, (1 : ZMod 10)), (0, 2), (0, 3), (0, 4), (0, 5), (0, 0)] :
      List (Fin 3 × ZMod 10)).Nodup
    decide
  simpa [c, ArrowWalk.length] using hc.mixedEgirth_le_length

/-- Exoo's `30`-vertex mixed graph has natural-number mixed girth `6`. -/
@[simp] theorem mixedGirth_exooGraph : exooGraph.mixedGirth = 6 := by
  simp [MixedGraph.mixedGirth_def]

end GirthSix

/-! ### 2. Theorem 2 (`f(3, 1, 6) = 30`) and `(3, 1, 6)`-Cage Extremality -/

section TheoremTwo

/-- `exooGraph` satisfies `MixedGraph.IsMixedRegularOfGirth 1 3 6`. -/
theorem isSimpleRZG_exooGraph :
    Nonempty (Fin 3 × ZMod 10) ∧ exooGraph.IsMixedRegularOfGirth 1 3 6 :=
  ⟨(isRegularParams_iff.mp isRegularParams_exooGraph).1, MixedGraph.isMixedRegularOfGirth_iff.mpr
    ⟨(isRegularParams_iff_isMixedRegular.mp isRegularParams_exooGraph).2, mixedGirth_exooGraph⟩⟩

/-- `GeneralMixedGraph.ofMixedGraph exooGraph` is a general `(3, 1, 6)`-graph. -/
theorem isRZG_exooGraph : IsRZG (GeneralMixedGraph.ofMixedGraph exooGraph) 3 1 6 :=
  isRZG_ofMixedGraph_iff.mpr isSimpleRZG_exooGraph

/-- The minimum order `mixedCageOrder 3 1 6` of a `(3, 1, 6)`-graph is `30`. -/
theorem mixedCageOrder_three_one_six : mixedCageOrder 3 1 6 = 30 := by
  have : Nonempty (Fin 3 × ZMod 10) := isRZG_exooGraph.1
  refine le_antisymm ?_ ?_
  · simpa only [card_exooVertex] using GeneralMixedGraph.mixedCageOrder_le_card isRZG_exooGraph.2
  · simpa only [ahmBound_three_six] using ahm_bound 3 6

/-- Simple-graph counterpart: `MixedGraph.mixedCageOrder 1 3 6 = 30`. -/
theorem simpleMixedCageOrder_three_one_six : MixedGraph.mixedCageOrder 1 3 6 = 30 := by
  rw [← mixedCageOrder_one_eq_simple (by decide)]
  exact mixedCageOrder_three_one_six

/-- `GeneralMixedGraph.ofMixedGraph exooGraph` is a `(3, 1, 6)`-cage of order `30`. -/
theorem exooGraph_isMixedCage :
    IsMixedCage (GeneralMixedGraph.ofMixedGraph exooGraph) 3 1 6 :=
  GeneralMixedGraph.isMixedCage_iff_card_eq_mixedCageOrder.mpr
    ⟨isRZG_exooGraph.1, isRZG_exooGraph.2, by
      rw [card_exooVertex]
      exact mixedCageOrder_three_one_six.symm⟩

/-- `exooGraph` is a simple `(3, 1, 6)`-cage of order `30` in `PaperLib.MixedGraph`. -/
theorem exooGraph_isSimpleMixedCage : exooGraph.IsMixedCage 1 3 6 :=
  MixedGraph.isMixedCage_iff_card_eq_mixedCageOrder.mpr
    ⟨isSimpleRZG_exooGraph.1, isSimpleRZG_exooGraph.2, by
      rw [card_exooVertex]
      exact simpleMixedCageOrder_three_one_six.symm⟩

end TheoremTwo

/-! ### 3. Compiled Source Discrepancy Witnesses -/

section SourceDiscrepancyWitnesses

/-- Undirected digon relation consisting solely of the inter-layer edges between `V₀`, `V₁`, and
`V₂`, omitting the antipodal chords on `V₀`. -/
@[expose, nolint defsWithUnderscore] def literalDigonAdj (u v : Fin 3 × ZMod 10) : Prop :=
  (u.1 = 0 ∧ v.1 = 1 ∧ v.2 = u.2) ∨
  (u.1 = 1 ∧ v.1 = 0 ∧ u.2 = v.2) ∨
  (u.1 = 0 ∧ v.1 = 2 ∧ v.2 = u.2 + 5) ∨
  (u.1 = 2 ∧ v.1 = 0 ∧ u.2 = v.2 + 5) ∨
  (u.1 = 1 ∧ v.1 = 2 ∧ v.2 = u.2 + 2) ∨
  (u.1 = 2 ∧ v.1 = 1 ∧ v.2 = u.2 - 2) ∨
  (u.1 = 1 ∧ v.1 = 2 ∧ v.2 = u.2 - 2) ∨
  (u.1 = 2 ∧ v.1 = 1 ∧ v.2 = u.2 + 2)

/-- Decidability of `literalDigonAdj`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLiteralDigonAdj : DecidableRel literalDigonAdj := fun u v ↦ by
  unfold literalDigonAdj
  infer_instance

/-- Oriented arc relation placing directed `10`-cycles `v(0, j) → v(0, j + 1)` on layer `V₀`
only. -/
@[expose, nolint defsWithUnderscore] def literalArc (u v : Fin 3 × ZMod 10) : Prop :=
  u.1 = 0 ∧ v.1 = 0 ∧ v.2 = u.2 + 1

/-- Decidability of `literalArc`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLiteralArc : DecidableRel literalArc := fun u v ↦ by
  unfold literalArc
  infer_instance

/-- Mixed graph on `Fin 3 × ZMod 10` with oriented arcs on `V₀` only and inter-layer digons
`literalDigonAdj` without the antipodal chords in `V₀`. -/
@[expose, nolint defsWithUnderscore] def literalExooGraph : MixedGraph (Fin 3 × ZMod 10) where
  digon := ⟨literalDigonAdj,
    ⟨fun {u v} huv ↦ by
      rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨h2, h1, h3⟩)
      · exact .inl ⟨h2, h1, h3⟩
      · exact .inr (.inr (.inr (.inl ⟨h2, h1, h3⟩)))
      · exact .inr (.inr (.inl ⟨h2, h1, h3⟩))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h1, by rw [h3]; ring⟩)))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨h2, h1, by rw [h3]; ring⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h2, h1, by rw [h3]; ring⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h1, by rw [h3]; ring⟩))))))⟩,
    ⟨fun u hu ↦ by
      rcases hu with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
        exact absurd (h1.symm.trans h2) (by decide)⟩⟩
  arc := literalArc
  arc_asymm := fun u v ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
    have h0 : (2 : ZMod 10) = 0 := by linear_combination -h1 - h2
    exact absurd h0 (by decide)
  disjoint_digon_arc := fun u v hd ha ↦ by
    rcases hd with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      exact absurd (h1.symm.trans (ha.1.trans (ha.2.1.symm.trans h2))) (by decide)

/-- Decidability of `literalExooGraph.digon.Adj`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLiteralDigon : DecidableRel literalExooGraph.digon.Adj :=
  instDecidableRelLiteralDigonAdj

/-- Decidability of `literalExooGraph.arc`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLiteralGraphArc : DecidableRel literalExooGraph.arc :=
  instDecidableRelLiteralArc

/-- In `literalExooGraph`, vertices in `V₀` have digon degree `2` (instead of `3`) and vertices
in `V₁` have out-degree `0` (instead of `1`), so `literalExooGraph` is not a `(3, 1, 6)`-graph. -/
theorem not_isRZG_literalExooGraph :
    literalExooGraph.digonDegree (0, 0) = 2 ∧
      literalExooGraph.outArcDegree (1, 0) = 0 ∧
      ¬ IsRZG (GeneralMixedGraph.ofMixedGraph literalExooGraph) 3 1 6 := by
  have hdeg : literalExooGraph.digonDegree (0, 0) = 2 := by
    rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : literalExooGraph.digon.neighborFinset (0, 0) = {(1, 0), (2, 5)} := by
      ext ⟨i, k⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      change literalDigonAdj (0, 0) (i, k) ↔ _
      rcases hi with rfl | rfl | rfl <;> simp [literalDigonAdj, eq_comm]
    rw [hset, Finset.card_pair (by decide)]
  have hout : literalExooGraph.outArcDegree (1, 0) = 0 := by
    rw [MixedGraph.outArcDegree_def]
    have hset : Finset.univ.filter (literalExooGraph.arc (1, 0)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp [literalExooGraph, literalArc] at hw
    rw [hset, Finset.card_empty]
  refine ⟨hdeg, hout, fun hrzg ↦ ?_⟩
  have h3 := (isGenRegularParams_iff.mp (isRZG_iff_isGenRegularParams.mp hrzg).1).2.1 (0, 0)
  rw [GeneralMixedGraph.edgeDegree_ofMixedGraph] at h3
  omega

private def layerZeroArcWalk {X : MixedGraph (Fin 3 × ZMod 10)}
    (harc : ∀ t : ZMod 10, X.arc (0, t) (0, t + 1)) (j : ZMod 10) :
    ∀ k : ℕ, ArrowWalk X.toDigraph.AdjHom (0, j + ((0 : ℕ) : ZMod 10)) (0, j + k)
  | 0 => ArrowWalk.nil _
  | k + 1 =>
    (layerZeroArcWalk harc j k).cons
      ⟨(X.toDigraph_adj _ _).mpr (.inr (by
        have hstep := harc (j + k)
        rwa [show j + ((k + 1 : ℕ) : ZMod 10) = j + k + 1 by push_cast; ring]))⟩

private lemma length_layerZeroArcWalk {X : MixedGraph (Fin 3 × ZMod 10)}
    (harc : ∀ t : ZMod 10, X.arc (0, t) (0, t + 1)) (j : ZMod 10) (k : ℕ) :
    (layerZeroArcWalk harc j k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (layerZeroArcWalk harc j m).length + 1 = m + 1
    rw [ih]

private lemma vertices_layerZeroArcWalk {X : MixedGraph (Fin 3 × ZMod 10)}
    (harc : ∀ t : ZMod 10, X.arc (0, t) (0, t + 1)) (j : ZMod 10) (k : ℕ) :
    ArrowWalk.vertices (layerZeroArcWalk harc j k) =
      (List.range (k + 1)).map fun i : ℕ ↦ (0, j + i) := by
  induction k with
  | zero => simp [layerZeroArcWalk]
  | succ m ih =>
    rw [layerZeroArcWalk, ArrowWalk.vertices_cons, ih, List.concat_eq_append]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]

private lemma antipodal_step_cycle {X : MixedGraph (Fin 3 × ZMod 10)}
    (harc : ∀ t : ZMod 10, X.arc (0, t) (0, t + 1))
    (heg : (6 : ℕ∞) ≤ X.mixedEgirth) {a b : ZMod 10} (hd : X.digon.Adj (0, a) (0, b))
    {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hdiff : b = a + k) : False := by
  let e : X.toDigraph.AdjHom (0, a + k) (0, a + ((0 : ℕ) : ZMod 10)) :=
    ⟨(X.toDigraph_adj _ _).mpr (.inl (by simpa [hdiff] using hd.symm))⟩
  let c : ArrowWalk X.toDigraph.AdjHom
      (0, a + ((0 : ℕ) : ZMod 10)) (0, a + ((0 : ℕ) : ZMod 10)) :=
    (layerZeroArcWalk harc a k).cons e
  have hc_len : c.length = k + 1 := by
    change (layerZeroArcWalk harc a k).length + 1 = k + 1
    rw [length_layerZeroArcWalk]
  have hc_tail : (ArrowWalk.vertices c).tail.Nodup := by
    rw [show c = (layerZeroArcWalk harc a k).cons e from rfl, ArrowWalk.vertices_cons,
      vertices_layerZeroArcWalk, List.concat_eq_append, List.range_succ_eq_map,
      List.map_cons, List.cons_append, List.tail_cons, List.map_map]
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    have hdisj :
        ((List.range k).map (fun x : ℕ ↦ ((0 : Fin 3), a + ((x + 1 : ℕ) : ZMod 10)))).Nodup ∧
        (((0 : Fin 3), a + ((0 : ℕ) : ZMod 10)) ∉
          (List.range k).map fun x : ℕ ↦ ((0 : Fin 3), a + ((x + 1 : ℕ) : ZMod 10))) := by
      refine ⟨(List.nodup_range).map_on fun x hx y hy hxy ↦ ?_, ?_⟩
      · rw [List.mem_range] at hx hy
        have hz : ((x + 1 : ℕ) : ZMod 10) = ((y + 1 : ℕ) : ZMod 10) :=
          add_left_cancel (congrArg Prod.snd hxy)
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨x, hx, hxy⟩ := hmem
        rw [List.mem_range] at hx
        have hz : a + ((x + 1 : ℕ) : ZMod 10) = a + ((0 : ℕ) : ZMod 10) := congrArg Prod.snd hxy
        have hz0 : ((x + 1 : ℕ) : ZMod 10) = 0 := by
          rw [Nat.cast_zero, add_zero] at hz
          linear_combination hz
        have hv := congrArg ZMod.val hz0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
    rw [List.nodup_append]
    exact ⟨hdisj.1, List.nodup_singleton _, fun u hu v hv heq ↦ by
      rw [List.mem_singleton] at hv
      subst heq
      subst hv
      exact hdisj.2 hu⟩
  have hc_mix : X.IsMixedCycle c :=
    MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length.mpr
      ⟨(ArrowWalk.isCycle_def c).mpr ⟨by omega, hc_tail⟩, by omega⟩
  have hge : 6 ≤ c.length := Nat.cast_le.mp (heg.trans hc_mix.mixedEgirth_le_length)
  omega

/-- **Uniqueness of the omitted `V₀` chords**: in any mixed graph on `Fin 3 × ZMod 10` containing
the directed `10`-cycle `v(0, t) → v(0, t + 1)` and satisfying `6 ≤ X.mixedEgirth`, any undirected
edge within `V₀` must join antipodal vertices `v(0, j)` and `v(0, j + 5)`. -/
theorem antipodal_of_digon_zero_of_six_le_mixedEgirth {X : MixedGraph (Fin 3 × ZMod 10)}
    (harc : ∀ t : ZMod 10, X.arc (0, t) (0, t + 1))
    (heg : (6 : ℕ∞) ≤ X.mixedEgirth) {j k : ZMod 10}
    (hd : X.digon.Adj (0, j) (0, k)) : k = j + 5 := by
  let d : ZMod 10 := k - j
  have hd_eq : k = j + d := by ring
  have hval : ∀ z : ZMod 10,
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 := by
    decide
  rcases hval d with h | h | h | h | h | h | h | h | h | h
  · rw [h, add_zero] at hd_eq
    exact (X.digon.ne_of_adj hd (Prod.ext rfl hd_eq.symm)).elim
  · rw [h] at hd_eq
    exact (X.disjoint_digon_arc hd (hd_eq ▸ harc j)).elim
  · exact (antipodal_step_cycle harc heg hd (k := 2) (by decide) (by decide)
      (by simpa [h] using hd_eq)).elim
  · exact (antipodal_step_cycle harc heg hd (k := 3) (by decide) (by decide)
      (by simpa [h] using hd_eq)).elim
  · exact (antipodal_step_cycle harc heg hd (k := 4) (by decide) (by decide)
      (by simpa [h] using hd_eq)).elim
  · simpa [h] using hd_eq
  · rw [h] at hd_eq
    have h64 : (6 + 4 : ZMod 10) = 0 := by decide
    have hk : j = k + 4 := by linear_combination -hd_eq - h64
    exact (antipodal_step_cycle harc heg hd.symm (k := 4) (by decide) (by decide) hk).elim
  · rw [h] at hd_eq
    have h73 : (7 + 3 : ZMod 10) = 0 := by decide
    have hk : j = k + 3 := by linear_combination -hd_eq - h73
    exact (antipodal_step_cycle harc heg hd.symm (k := 3) (by decide) (by decide) hk).elim
  · rw [h] at hd_eq
    have h82 : (8 + 2 : ZMod 10) = 0 := by decide
    have hk : j = k + 2 := by linear_combination -hd_eq - h82
    exact (antipodal_step_cycle harc heg hd.symm (k := 2) (by decide) (by decide) hk).elim
  · rw [h] at hd_eq
    have h91 : (9 + 1 : ZMod 10) = 0 := by decide
    have hk : j = k + 1 := by linear_combination -hd_eq - h91
    exact (X.disjoint_digon_arc hd.symm (hk ▸ harc k)).elim

/-- Non-vacuity witness: `exooGraph` satisfies all hypotheses of
`antipodal_of_digon_zero_of_six_le_mixedEgirth` on the antipodal chord `(0, 0) ~ (0, 5)`. -/
theorem exooGraph_satisfies_antipodal_hyps :
    (∀ t : ZMod 10, exooGraph.arc (0, t) (0, t + 1)) ∧
      (6 : ℕ∞) ≤ exooGraph.mixedEgirth ∧
      exooGraph.digon.Adj (0, 0) (0, 5) :=
  ⟨fun _ ↦ by rw [exooGraph_arc, exooArc_def]; exact ⟨rfl, rfl⟩,
    by rw [mixedEgirth_exooGraph],
    by decide⟩

/-- The complete bipartite graph $K_{3,3}$ is `3`-regular and connected of diameter `2`, yet has
order `6 < 10`, where
`(SimpleGraph.mooreBoundOdd 3 2 : ℚ) = ((3 : ℚ) * ((3 : ℚ) - 1)^2 - 2) / ((3 : ℚ) - 2) = 10`. -/
theorem k33_diameter_two_lt_mooreBoundOdd :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (∀ v : Fin 3 ⊕ Fin 3,
        (by classical exact (completeBipartiteGraph (Fin 3) (Fin 3)).degree v) = 3) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).diam = 2 ∧
      Fintype.card (Fin 3 ⊕ Fin 3) < SimpleGraph.mooreBoundOdd 3 2 ∧
      (SimpleGraph.mooreBoundOdd 3 2 : ℚ) =
        ((3 : ℚ) * ((3 : ℚ) - 1) ^ 2 - 2) / ((3 : ℚ) - 2) := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hediam_le : G.ediam ≤ 2 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        let p : G.Walk (.inl i) (.inl j) :=
          .cons (by simp [G] : G.Adj (.inl i) (.inr 0))
            (.cons (by simp [G] : G.Adj (.inr 0) (.inl j)) .nil)
        exact p.edist_le.trans (by simp [p])
      | inr j =>
        let p : G.Walk (.inl i) (.inr j) :=
          .cons (by simp [G] : G.Adj (.inl i) (.inr j)) .nil
        exact p.edist_le.trans (by simp [p])
    | inr i =>
      cases v with
      | inl j =>
        let p : G.Walk (.inr i) (.inl j) :=
          .cons (by simp [G] : G.Adj (.inr i) (.inl j)) .nil
        exact p.edist_le.trans (by simp [p])
      | inr j =>
        let p : G.Walk (.inr i) (.inr j) :=
          .cons (by simp [G] : G.Adj (.inr i) (.inl 0))
            (.cons (by simp [G] : G.Adj (.inl 0) (.inr j)) .nil)
        exact p.edist_le.trans (by simp [p])
  have hconn : G.Connected :=
    ⟨fun u v ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤)
        (SimpleGraph.edist_le_ediam.trans hediam_le))⟩
  have hediam_ge : 2 ≤ G.ediam := by
    have h2 : (2 : ℕ∞) ≤ G.edist (.inl 0) (.inl 1) := by
      by_contra hlt
      have hle1 : G.edist (.inl 0) (.inl 1) ≤ 1 := by
        cases h : G.edist (.inl 0) (.inl 1) with
        | top => simp [h] at hlt
        | coe n =>
          have hn : n < 2 := by simpa [h] using hlt
          exact_mod_cast (by omega : n ≤ 1)
      have hne_top : G.edist (.inl 0) (.inl 1) ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle1
      obtain ⟨w, hwl⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hleN : w.length ≤ 1 := Nat.cast_le.mp (hwl ▸ hle1)
      cases w with
      | @cons _ x _ hadj q =>
        cases q with
        | nil => simp [G] at hadj
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hleN
          omega
    exact h2.trans SimpleGraph.edist_le_ediam
  have hdiam : (completeBipartiteGraph (Fin 3) (Fin 3)).diam = 2 := by
    have hediam : G.ediam = 2 := le_antisymm hediam_le hediam_ge
    rw [SimpleGraph.diam]
    change G.ediam.toNat = 2
    rw [hediam]
    rfl
  refine ⟨hconn, SimpleGraph.degree_completeBipartiteGraph_fin_three_three, hdiam, ?_, ?_⟩
  · simp [SimpleGraph.mooreBoundOdd_three_two]
  · simpa using mooreBoundOdd_rat_eq_div (by decide : 3 ≤ 3) 2

/-- Disproof of the literal `≥` direction printed in Equation (1) (`note.tex`, lines 83–87):
not every finite connected `r`-regular simple graph (`3 ≤ r`) of diameter `d` has order at
least `(r * (r - 1)^d - 2) / (r - 2)`, witnessed by `K_{3,3}`. -/
theorem not_eq_one_ge_bound :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r d : ℕ),
      3 ≤ r → G.Connected → G.IsRegularOfDegree r → G.diam = d →
        ((r : ℚ) * ((r : ℚ) - 1) ^ d - 2) / ((r : ℚ) - 2) ≤ (Fintype.card V : ℚ) := by
  classical
  intro h
  obtain ⟨hconn, hreg, hdiam, _, _⟩ := k33_diameter_two_lt_mooreBoundOdd
  have hge := h (Fin 3 ⊕ Fin 3) (completeBipartiteGraph (Fin 3) (Fin 3)) 3 2 (by decide)
    hconn (fun v ↦ by convert hreg v) hdiam
  norm_num at hge

end SourceDiscrepancyWitnesses

/-! ### 4. Small-Girth Non-Vacuity Witnesses (`g = 1` and `g = 2`) -/

section SmallGirthWitnesses

/-- Unconditional non-vacuity witness on the nontrivial finite type `Fin 2`: there exists a
general `(1, 1, 1)`-mixed graph with a `1`-cycle satisfying `(1 : ℕ∞) ≤ G.mixedEgirth`. -/
theorem exists_isRZG_one_one_one_fin_two :
    ∃ G : GeneralMixedGraph (Fin 2),
      IsRZG G 1 1 1 ∧ IsGenRegularParams G 1 1 ∧ (1 : ℕ∞) ≤ G.mixedEgirth := by
  refine ⟨loopMixedGraph 1, isRZG_loopMixedGraph 1, ?_⟩
  have hreg := (isRZG_iff_isGenRegularParams.mp (isRZG_loopMixedGraph 1)).1
  have heg := (isRZG_loopMixedGraph 1).mixedEgirth_eq one_ne_zero
  exact ⟨hreg, by simp [heg]⟩

/-- Unconditional non-vacuity witness on the nontrivial finite type `Fin 2 × ZMod 2`: there
exists a general `(1, 1, 2)`-mixed graph with a `2`-cycle satisfying
`(2 : ℕ∞) ≤ G.mixedEgirth`. -/
theorem exists_isRZG_one_one_two_fin_two_zmod_two :
    ∃ G : GeneralMixedGraph (Fin 2 × ZMod 2),
      IsRZG G 1 1 2 ∧ IsGenRegularParams G 1 1 ∧ (2 : ℕ∞) ≤ G.mixedEgirth := by
  refine ⟨digonPrismMixedGraph 1, isRZG_digonPrismMixedGraph 1, ?_⟩
  have hreg := (isRZG_iff_isGenRegularParams.mp (isRZG_digonPrismMixedGraph 1)).1
  have heg := (isRZG_digonPrismMixedGraph 1).mixedEgirth_eq (by decide)
  exact ⟨hreg, by simp [heg]⟩

end SmallGirthWitnesses

end Papers.arxiv_2206_07153
