module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. H. Molena, "Take-Away Impartial
   Combinatorial Games on Hypergraphs and Other Related Geometric and Discrete Structures",
   arXiv:2203.09696, https://arxiv.org/abs/2203.09696. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09696.Defs

/-!
# Take-Away Grundy Values, P/N Classification, Counterexample, and Applications

This module establishes the complete Sprague–Grundy and winning-strategy classification for all
special hypergraphs (`IsSpecialHypergraph`) under standard Lean axioms, covering every group
`IsGroupI` through `IsGroupVI`:

1. **Simultaneous strong induction (`takeAwayGrundy_of_isSpecialHypergraph`)**:
   - When `|E(CatY)|` is odd: `H.takeAwayGrundy = 1` if `subcatA H` is nonempty, and `0` if
     `subcatA H = ∅` (which forces `H` into Group VI).
   - When `|E(CatY)|` is even: `H.takeAwayGrundy = 0` in Group I, `3` when `subcatA H = ∅`
     (Groups II and VI), and `4` in Groups III, IV, and V.
2. **Counterexample and repaired odd-`E(CatY)` theorem**:
   - `theorem7_counterexample_grundy` and `theorem7_refuted` show via `groupVIWitnessFinFive`
     that an odd number of Category Y hyperedges does not force Grundy value `1` without
     nonemptiness of `subcatA`.
   - `theorem7_repaired`, `theorem8`, `theorem9`, `theorem10`, and `groupVI_even_takeAwayGrundy`
     give the complete group-by-group Grundy values.
3. **Full P/N-position classification and applications**:
   - `isPPosition_iff_of_isSpecialHypergraph` and `isNPosition_iff_of_isSpecialHypergraph`
     classify all P-positions and N-positions across the six groups.
   - Relabeling/isomorphism invariance (`isSpecialHypergraph_image_injOn`,
     `isSpecialHypergraph_image_equiv`, `takeAwayGrundy_image_injOn_of_isSpecial`,
     `takeAwayGrundy_image_equiv_of_isSpecial`) and the `2 * k`-gonal pyramid face hypergraph
     application (`pyramidFaceHypergraph`) for `2 ≤ k`.

## Source correspondence

- `research.tex`: Section 2 (Theorems 7–10, lines 378–1157) and
  Part 3 (Applications, lines 1159–1172).
-/

public section

open Set

namespace Papers.arxiv_2203_09696

open scoped Hypergraph

section ParityAndDeletionHelpers

variable {V : Type*}

private lemma catYDegree_le_catYEdges_ncard {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (v : V) : catYDegree H v ≤ (catYEdges H).ncard := by
  rw [catYDegree_def]
  exact Set.ncard_le_ncard (catYIncEdges_subset_catYEdges H v) hH.finite_catYEdges

private lemma two_le_catYEdges_of_subcatA_eq_empty {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hA : subcatA H = ∅) : 2 ≤ (catYEdges H).ncard := by
  rcases hH.subcatA_nonempty_or_subcatB_nonempty with hneA | ⟨v, hvB⟩
  · rw [hA] at hneA; exact (Set.not_nonempty_empty hneA).elim
  · have := catYDegree_le_catYEdges_ncard hH v
    have h2 := (mem_subcatB_iff.mp hvB).2
    omega

private lemma subcatC_nonempty_of_subcatA_eq_empty_of_odd {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hA : subcatA H = ∅) (hodd : Odd (catYEdges H).ncard) :
    (subcatC H).Nonempty := by
  have hA0 : (subcatA H).ncard = 0 := by rw [hA, Set.ncard_empty]
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  have hsum := hH.catXVerts_ncard_eq_subcat_sum
  obtain ⟨m, hm⟩ := hH.even_catXVerts_ncard
  obtain ⟨k, hk⟩ := hodd
  have hCpos : 0 < (subcatC H).ncard := by omega
  exact (Set.ncard_pos (hH.finite_catXVerts.subset (subcatC_subset_catXVerts H))).mp hCpos

private lemma induce_sdiff_subcat_of_even {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hev : Even (catYEdges H).ncard) {v : V} (hvX : v ∈ catXVerts H) :
    (H.induce (V(H) \ {v})).takeAwayGrundy = if catYDegree H v = 1 then 3 else 0 := by
  rw [induce_sdiff_catXVert_takeAwayGrundy hH hvX]
  have hle := catYDegree_le_catYEdges_ncard hH v
  have h2 := hH.catYDegree_le_two v hvX
  obtain ⟨m, hm⟩ := hH.even_catXVerts_ncard
  obtain ⟨k, hk⟩ := hev
  split_ifs <;> omega

private lemma induce_sdiff_subcat_of_odd {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hodd : Odd (catYEdges H).ncard) {v : V} (hvX : v ∈ catXVerts H) :
    (H.induce (V(H) \ {v})).takeAwayGrundy = if catYDegree H v = 1 then 0 else 3 := by
  rw [induce_sdiff_catXVert_takeAwayGrundy hH hvX]
  have hle := catYDegree_le_catYEdges_ncard hH v
  have h2 := hH.catYDegree_le_two v hvX
  obtain ⟨m, hm⟩ := hH.even_catXVerts_ncard
  obtain ⟨k, hk⟩ := hodd
  split_ifs <;> omega

private lemma spanningSub_sdiff_catXEdge_of_even {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hev : Even (catYEdges H).ncard) :
    (H.spanningSub (E(H) \ {hH.catXEdge})).takeAwayGrundy = 1 := by
  rw [spanningSub_sdiff_catXEdge_takeAwayGrundy hH]
  obtain ⟨m, hm⟩ := hH.odd_order; obtain ⟨k, hk⟩ := hev; omega

private lemma spanningSub_sdiff_catXEdge_of_odd {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hodd : Odd (catYEdges H).ncard) :
    (H.spanningSub (E(H) \ {hH.catXEdge})).takeAwayGrundy = 2 := by
  rw [spanningSub_sdiff_catXEdge_takeAwayGrundy hH]
  obtain ⟨m, hm⟩ := hH.odd_order; obtain ⟨k, hk⟩ := hodd; omega

end ParityAndDeletionHelpers

section MainInduction

/-- Complete classification of Take-Away Grundy values for every special hypergraph `H`, proved
by simultaneous strong induction on `(catYEdges H).ncard`:
- When `(catYEdges H).ncard` is odd, `H.takeAwayGrundy = 1` if `subcatA H` is nonempty and `0` if
  `subcatA H = ∅`.
- When `(catYEdges H).ncard` is even, `H.takeAwayGrundy = 0` in Group I, `3` when
  `subcatA H = ∅`, and `4` when `subcatA H` is nonempty and `subcatB H` or `subcatC H` is
  nonempty. -/
theorem takeAwayGrundy_of_isSpecialHypergraph {V : Type*} {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) :
    (Odd (catYEdges H).ncard →
      ((subcatA H).Nonempty → H.takeAwayGrundy = 1) ∧
        (subcatA H = ∅ → H.takeAwayGrundy = 0)) ∧
      (Even (catYEdges H).ncard →
        (IsGroupI H → H.takeAwayGrundy = 0) ∧
          (subcatA H = ∅ → H.takeAwayGrundy = 3) ∧
          ((subcatA H).Nonempty ∧ ((subcatB H).Nonempty ∨ (subcatC H).Nonempty) →
            H.takeAwayGrundy = 4)) := by
  suffices hmain : ∀ n : ℕ, ∀ {H : Hypergraph V}, IsSpecialHypergraph H →
      (catYEdges H).ncard = n →
      (Odd (catYEdges H).ncard →
        ((subcatA H).Nonempty → H.takeAwayGrundy = 1) ∧
          (subcatA H = ∅ → H.takeAwayGrundy = 0)) ∧
        (Even (catYEdges H).ncard →
          (IsGroupI H → H.takeAwayGrundy = 0) ∧
            (subcatA H = ∅ → H.takeAwayGrundy = 3) ∧
            ((subcatA H).Nonempty ∧ ((subcatB H).Nonempty ∨ (subcatC H).Nonempty) →
              H.takeAwayGrundy = 4)) from
    hmain (catYEdges H).ncard hH rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH hn
    have hVfin : V(H).Finite := hH.finite_vertexSet
    refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
    · have ⟨k, hk⟩ := hodd
      refine ⟨fun hAne ↦ ?_, fun hA0 ↦ ?_⟩
      · refine Hypergraph.takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (Hypergraph.takeAwayAdj_iff.mp hH') with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
          · rw [hH.vertexSet_eq_insert_specialVertex, Set.mem_insert_iff] at hv
            rcases hv with rfl | hvX
            · rw [induce_sdiff_specialVertex_takeAwayGrundy hH]; decide
            · rw [induce_sdiff_subcat_of_odd hH hodd hvX]; split_ifs <;> decide
          · rw [hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff] at he
            rcases he with rfl | heY
            · rw [spanningSub_sdiff_catXEdge_of_odd hH hodd]; decide
            · by_cases h1 : (catYEdges H).ncard = 1
              · rw [spanningSub_sdiff_catYEdge_singleton_takeAwayGrundy hH h1 heY]; decide
              · have hge : 2 ≤ (catYEdges H).ncard := by have := hH.catYEdges_ncard_pos; omega
                let H' := H.spanningSub (E(H) \ {e})
                have hH' := spanningSub_sdiff_catYEdge_isSpecial hH hge heY
                have hcard' : (catYEdges H').ncard = n - 1 :=
                  hn ▸ spanningSub_sdiff_catYEdge_catYEdges_ncard heY
                have ih' := (ih (n - 1) (by omega) hH' hcard').2
                  ⟨k, by rw [hcard']; omega⟩
                by_cases hA' : (subcatA H').Nonempty
                · by_cases hBC' : (subcatB H').Nonempty ∨ (subcatC H').Nonempty
                  · rw [ih'.2.2 ⟨hA', hBC'⟩]; decide
                  · push Not at hBC'
                    rw [ih'.1 ((isGroupI_def H').mpr ⟨hA', hBC'.1, hBC'.2⟩)]; decide
                · rw [ih'.2.1 (Set.not_nonempty_iff_eq_empty.mp hA')]; decide
        · obtain ⟨v, hvA⟩ := hAne; obtain ⟨hvX, hdeg⟩ := mem_subcatA_iff.mp hvA
          have hb0 : b = 0 := by omega
          subst hb0
          refine ⟨H.induce (V(H) \ {v}), Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
            (catXVerts_subset_vertexSet H hvX), ?_⟩
          rw [induce_sdiff_subcat_of_odd hH hodd hvX, ite_eq_left_iff.mpr fun h ↦ absurd hdeg h]
      · refine Hypergraph.takeAwayGrundy_eq_iff.mpr
          ⟨fun H' hH' ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
        rcases (Hypergraph.takeAwayAdj_iff.mp hH') with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
        · rw [hH.vertexSet_eq_insert_specialVertex, Set.mem_insert_iff] at hv
          rcases hv with rfl | hvX
          · rw [induce_sdiff_specialVertex_takeAwayGrundy hH]; decide
          · have hne1 : catYDegree H v ≠ 1 := fun h1 ↦ by
              have hm : v ∈ subcatA H := mem_subcatA_iff.mpr ⟨hvX, h1⟩
              rw [hA0] at hm; exact hm
            rw [induce_sdiff_subcat_of_odd hH hodd hvX,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne1]; decide
        · rw [hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff] at he
          rcases he with rfl | heY
          · rw [spanningSub_sdiff_catXEdge_of_odd hH hodd]; decide
          · have hge := two_le_catYEdges_of_subcatA_eq_empty hH hA0
            let H' := H.spanningSub (E(H) \ {e})
            have hH' := spanningSub_sdiff_catYEdge_isSpecial hH hge heY
            have hcard' : (catYEdges H').ncard = n - 1 :=
              hn ▸ spanningSub_sdiff_catYEdge_catYEdges_ncard heY
            have hA' :=
              spanningSub_sdiff_catYEdge_subcatA_nonempty_of_subcatA_eq_empty hH heY hA0
            have hC' : (subcatC H').Nonempty :=
              (subcatC_nonempty_of_subcatA_eq_empty_of_odd hH hA0 hodd).mono
                (spanningSub_sdiff_catYEdge_subcatC_subset hH heY)
            rw [(ih (n - 1) (by omega) hH' hcard').2 ⟨k, by rw [hcard']; omega⟩ |>.2.2
              ⟨hA', Or.inr hC'⟩]; decide
    · have ⟨k, hk⟩ := heven
      have hge : 2 ≤ (catYEdges H).ncard := by have := hH.catYEdges_ncard_pos; omega
      refine ⟨fun hGI ↦ ?_, fun hA0 ↦ ?_, fun hG345 ↦ ?_⟩
      · refine Hypergraph.takeAwayGrundy_eq_iff.mpr
          ⟨fun H' hH' ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
        obtain ⟨-, hB0, -⟩ := (isGroupI_def H).mp hGI
        rcases (Hypergraph.takeAwayAdj_iff.mp hH') with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
        · rw [hH.vertexSet_eq_insert_specialVertex, Set.mem_insert_iff] at hv
          rcases hv with rfl | hvX
          · rw [induce_sdiff_specialVertex_takeAwayGrundy hH]; decide
          · have hvA := (isGroupI_iff_catXVerts_subset_subcatA hH).mp hGI hvX
            rw [induce_sdiff_subcat_of_even hH heven hvX,
              ite_eq_left_iff.mpr fun h ↦ absurd (mem_subcatA_iff.mp hvA).2 h]; decide
        · rw [hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff] at he
          rcases he with rfl | heY
          · rw [spanningSub_sdiff_catXEdge_of_even hH heven]; decide
          · let H' := H.spanningSub (E(H) \ {e})
            have hH' := spanningSub_sdiff_catYEdge_isSpecial hH hge heY
            have hcard' : (catYEdges H').ncard = n - 1 :=
              hn ▸ spanningSub_sdiff_catYEdge_catYEdges_ncard heY
            have hB' : subcatB H' = ∅ :=
              Set.eq_empty_of_subset (spanningSub_sdiff_catYEdge_subcatB_subset hH heY) hB0
            have hA' : (subcatA H').Nonempty := by
              rcases hH'.subcatA_nonempty_or_subcatB_nonempty with h | h
              · exact h
              · rw [hB'] at h; exact (Set.not_nonempty_empty h).elim
            rw [(ih (n - 1) (by omega) hH' hcard').1
              ⟨k - 1, by rw [hcard']; omega⟩ |>.1 hA']; decide
      · refine Hypergraph.takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (Hypergraph.takeAwayAdj_iff.mp hH') with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
          · rw [hH.vertexSet_eq_insert_specialVertex, Set.mem_insert_iff] at hv
            rcases hv with rfl | hvX
            · rw [induce_sdiff_specialVertex_takeAwayGrundy hH]; decide
            · have hne1 : catYDegree H v ≠ 1 := fun h1 ↦ by
                have hm : v ∈ subcatA H := mem_subcatA_iff.mpr ⟨hvX, h1⟩
                rw [hA0] at hm; exact hm
              rw [induce_sdiff_subcat_of_even hH heven hvX,
                ite_eq_right_iff.mpr fun h ↦ absurd h hne1]; decide
          · rw [hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff] at he
            rcases he with rfl | heY
            · rw [spanningSub_sdiff_catXEdge_of_even hH heven]; decide
            · let H' := H.spanningSub (E(H) \ {e})
              have hH' := spanningSub_sdiff_catYEdge_isSpecial hH hge heY
              have hcard' : (catYEdges H').ncard = n - 1 :=
                hn ▸ spanningSub_sdiff_catYEdge_catYEdges_ncard heY
              have hA' :=
                spanningSub_sdiff_catYEdge_subcatA_nonempty_of_subcatA_eq_empty hH heY hA0
              rw [(ih (n - 1) (by omega) hH' hcard').1
                ⟨k - 1, by rw [hcard']; omega⟩ |>.1 hA']; decide
        · have h012 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases h012 with rfl | rfl | rfl
          · have hBne : (subcatB H).Nonempty := by
              rcases hH.subcatA_nonempty_or_subcatB_nonempty with h | h
              · rw [hA0] at h; exact (Set.not_nonempty_empty h).elim
              · exact h
            obtain ⟨v, hvB⟩ := hBne; obtain ⟨hvX, hdeg⟩ := mem_subcatB_iff.mp hvB
            refine ⟨H.induce (V(H) \ {v}), Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
              (catXVerts_subset_vertexSet H hvX), ?_⟩
            rw [induce_sdiff_subcat_of_even hH heven hvX, ite_eq_right_iff.mpr fun h ↦ by omega]
          · refine ⟨H.spanningSub (E(H) \ {hH.catXEdge}),
              Hypergraph.takeAwayAdj_spanningSub_sdiff_singleton hVfin hH.catXEdge_mem_edgeSet,
              spanningSub_sdiff_catXEdge_of_even hH heven⟩
          · refine ⟨H.induce (V(H) \ {hH.specialVertex}),
              Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
                hH.specialVertex_mem_vertexSet, induce_sdiff_specialVertex_takeAwayGrundy hH⟩
      · refine Hypergraph.takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (Hypergraph.takeAwayAdj_iff.mp hH') with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
          · rw [hH.vertexSet_eq_insert_specialVertex, Set.mem_insert_iff] at hv
            rcases hv with rfl | hvX
            · rw [induce_sdiff_specialVertex_takeAwayGrundy hH]; decide
            · rw [induce_sdiff_subcat_of_even hH heven hvX]; split_ifs <;> decide
          · rw [hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff] at he
            rcases he with rfl | heY
            · rw [spanningSub_sdiff_catXEdge_of_even hH heven]; decide
            · let H' := H.spanningSub (E(H) \ {e})
              have hH' := spanningSub_sdiff_catYEdge_isSpecial hH hge heY
              have hcard' : (catYEdges H').ncard = n - 1 :=
                hn ▸ spanningSub_sdiff_catYEdge_catYEdges_ncard heY
              have ih' := (ih (n - 1) (by omega) hH' hcard').1
                ⟨k - 1, by rw [hcard']; omega⟩
              by_cases hA' : (subcatA H').Nonempty
              · rw [ih'.1 hA']; decide
              · rw [ih'.2 (Set.not_nonempty_iff_eq_empty.mp hA')]; decide
        · have h0123 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases h0123 with rfl | rfl | rfl | rfl
          · rcases hG345.2 with ⟨v, hvB⟩ | ⟨v, hvC⟩
            · obtain ⟨hvX, hdeg⟩ := mem_subcatB_iff.mp hvB
              refine ⟨H.induce (V(H) \ {v}), Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
                (catXVerts_subset_vertexSet H hvX), ?_⟩
              rw [induce_sdiff_subcat_of_even hH heven hvX,
                ite_eq_right_iff.mpr fun h ↦ by omega]
            · obtain ⟨hvX, hdeg⟩ := mem_subcatC_iff.mp hvC
              refine ⟨H.induce (V(H) \ {v}), Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
                (catXVerts_subset_vertexSet H hvX), ?_⟩
              rw [induce_sdiff_subcat_of_even hH heven hvX,
                ite_eq_right_iff.mpr fun h ↦ by omega]
          · refine ⟨H.spanningSub (E(H) \ {hH.catXEdge}),
              Hypergraph.takeAwayAdj_spanningSub_sdiff_singleton hVfin hH.catXEdge_mem_edgeSet,
              spanningSub_sdiff_catXEdge_of_even hH heven⟩
          · refine ⟨H.induce (V(H) \ {hH.specialVertex}),
              Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
                hH.specialVertex_mem_vertexSet, induce_sdiff_specialVertex_takeAwayGrundy hH⟩
          · obtain ⟨v, hvA⟩ := hG345.1; obtain ⟨hvX, hdeg⟩ := mem_subcatA_iff.mp hvA
            refine ⟨H.induce (V(H) \ {v}), Hypergraph.takeAwayAdj_induce_sdiff_singleton hVfin
              (catXVerts_subset_vertexSet H hvX), ?_⟩
            rw [induce_sdiff_subcat_of_even hH heven hvX,
              ite_eq_left_iff.mpr fun h ↦ absurd hdeg h]

end MainInduction

section MainTheoremsAndPN

/-- The minimal `Fin 5` Group VI hypergraph `groupVIWitnessFinFive` has `takeAwayGrundy = 0`,
despite satisfying all special requirements and having `|E(CatY)| = 3` (odd). -/
theorem theorem7_counterexample_grundy : groupVIWitnessFinFive.takeAwayGrundy = 0 := by
  have hodd : Odd (catYEdges groupVIWitnessFinFive).ncard :=
    ⟨1, by rw [groupVIWitnessFinFive_catYEdges_ncard]; rfl⟩
  have hA0 : subcatA groupVIWitnessFinFive = ∅ :=
    ((isGroupVI_def _).mp groupVIWitnessFinFive_isGroupVI).1
  exact (takeAwayGrundy_of_isSpecialHypergraph groupVIWitnessFinFive_isSpecial).1 hodd |>.2 hA0

/-- Refutation of the unrestricted odd-`E(CatY)` Grundy-value-`1` claim under all special
requirements: `groupVIWitnessFinFive` has `|E(CatX)| = 1` and `|E(CatY)| = 3` (odd), yet
its Take-Away Grundy value is `0 ≠ 1`. -/
theorem theorem7_refuted :
    ¬ ∀ (V : Type) (T : Hypergraph V), IsSpecialHypergraph T →
      (catXEdges T).ncard = 1 → Odd (catYEdges T).ncard → T.takeAwayGrundy = 1 := by
  intro h
  have h1 := h (Fin 5) groupVIWitnessFinFive groupVIWitnessFinFive_isSpecial
    groupVIWitnessFinFive_isSpecial.catXEdges_ncard_eq_one
    ⟨1, by rw [groupVIWitnessFinFive_catYEdges_ncard]; rfl⟩
  rw [theorem7_counterexample_grundy] at h1
  exact absurd h1 (by decide)

/-- Repaired odd-`E(CatY)` Grundy-value theorem for all special hypergraphs: when
`(catYEdges T).ncard` is odd, `T.takeAwayGrundy = 1` if `subcatA T` is nonempty (Groups I, III,
IV, V) and `T.takeAwayGrundy = 0` if `subcatA T = ∅` (Group VI). -/
theorem theorem7_repaired {V : Type*} {T : Hypergraph V} (hT : IsSpecialHypergraph T)
    (hodd : Odd (catYEdges T).ncard) :
    ((subcatA T).Nonempty → T.takeAwayGrundy = 1) ∧
      (subcatA T = ∅ → T.takeAwayGrundy = 0) :=
  (takeAwayGrundy_of_isSpecialHypergraph hT).1 hodd

/-- Special hypergraphs in Groups III, IV, or V with even `(catYEdges T).ncard` have Take-Away
Grundy value `4`. -/
theorem theorem8 {V : Type*} {T : Hypergraph V} (hT : IsSpecialHypergraph T)
    (hG : IsGroupIII T ∨ IsGroupIV T ∨ IsGroupV T) (heven : Even (catYEdges T).ncard) :
    T.takeAwayGrundy = 4 := by
  have hcond : (subcatA T).Nonempty ∧ ((subcatB T).Nonempty ∨ (subcatC T).Nonempty) := by
    rcases hG with h3 | h4 | h5
    · obtain ⟨hA, hB, -⟩ := (isGroupIII_def T).mp h3; exact ⟨hA, Or.inl hB⟩
    · obtain ⟨hA, -, hC⟩ := (isGroupIV_def T).mp h4; exact ⟨hA, Or.inr hC⟩
    · obtain ⟨hA, hB, -⟩ := (isGroupV_def T).mp h5; exact ⟨hA, Or.inl hB⟩
  exact (takeAwayGrundy_of_isSpecialHypergraph hT).2 heven |>.2.2 hcond

/-- Special hypergraphs in Group I with even `(catYEdges T).ncard` have Take-Away Grundy value
`0`. -/
theorem theorem9 {V : Type*} {T : Hypergraph V} (hT : IsSpecialHypergraph T)
    (hG : IsGroupI T) (heven : Even (catYEdges T).ncard) :
    T.takeAwayGrundy = 0 :=
  (takeAwayGrundy_of_isSpecialHypergraph hT).2 heven |>.1 hG

/-- Special hypergraphs in Group II with even `(catYEdges T).ncard` have Take-Away Grundy value
`3`. -/
theorem theorem10 {V : Type*} {T : Hypergraph V} (hT : IsSpecialHypergraph T)
    (hG : IsGroupII T) (heven : Even (catYEdges T).ncard) :
    T.takeAwayGrundy = 3 :=
  (takeAwayGrundy_of_isSpecialHypergraph hT).2 heven |>.2.1 ((isGroupII_def T).mp hG).1

/-- Special hypergraphs in Group VI with even `(catYEdges T).ncard` also have Take-Away Grundy
value `3`. -/
theorem groupVI_even_takeAwayGrundy {V : Type*} {T : Hypergraph V}
    (hT : IsSpecialHypergraph T) (hG : IsGroupVI T) (heven : Even (catYEdges T).ncard) :
    T.takeAwayGrundy = 3 :=
  (takeAwayGrundy_of_isSpecialHypergraph hT).2 heven |>.2.1 ((isGroupVI_def T).mp hG).1

private lemma isGroupII_even_catYEdges {V : Type*} {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hG : IsGroupII H) : Even (catYEdges H).ncard := by
  obtain ⟨hA, -, hC⟩ := (isGroupII_def H).mp hG
  have hA0 : (subcatA H).ncard = 0 := by rw [hA, Set.ncard_empty]
  have hC0 : (subcatC H).ncard = 0 := by rw [hC, Set.ncard_empty]
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  have hsum := hH.catXVerts_ncard_eq_subcat_sum
  obtain ⟨m, hm⟩ := hH.even_catXVerts_ncard
  exact ⟨m, by omega⟩

private lemma not_isGroupII_and_odd {V : Type*} {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (hG : IsGroupII H) (hodd : Odd (catYEdges H).ncard) :
    False :=
  Nat.not_even_iff_odd.mpr hodd (isGroupII_even_catYEdges hH hG)

/-- Full P-position characterization for special hypergraphs: `H` is a P-position in Hypergraph
Take-Away if and only if either `H` lies in Group I with `(catYEdges H).ncard` even, or `H` lies
in Group VI with `(catYEdges H).ncard` odd. -/
theorem isPPosition_iff_of_isSpecialHypergraph {V : Type*} {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) :
    (Hypergraph.takeAwayDigraph V).IsPPosition
        (Hypergraph.takeAwayDigraph_wellFounded_flip V) H ↔
      (IsGroupI H ∧ Even (catYEdges H).ncard) ∨
        (IsGroupVI H ∧ Odd (catYEdges H).ncard) := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (G := Hypergraph.takeAwayDigraph V)
    (hwf := Hypergraph.takeAwayDigraph_wellFounded_flip V)
    (hfin := Hypergraph.takeAwayDigraph_isOutLocallyFinite V), ← Hypergraph.takeAwayGrundy_def]
  constructor
  · intro hg0
    rcases Nat.even_or_odd (catYEdges H).ncard with hev | hodd
    · rcases isSpecialHypergraph_mem_six_groups hH with hG | hG | hG | hG | hG | hG
      · exact Or.inl ⟨hG, hev⟩
      · have := theorem10 hH hG hev; omega
      · have := theorem8 hH (Or.inl hG) hev; omega
      · have := theorem8 hH (Or.inr (Or.inl hG)) hev; omega
      · have := theorem8 hH (Or.inr (Or.inr hG)) hev; omega
      · have := groupVI_even_takeAwayGrundy hH hG hev; omega
    · rcases isSpecialHypergraph_mem_six_groups hH with hG | hG | hG | hG | hG | hG
      · have := (theorem7_repaired hH hodd).1 ((isGroupI_def H).mp hG).1; omega
      · exact (not_isGroupII_and_odd hH hG hodd).elim
      · have := (theorem7_repaired hH hodd).1 ((isGroupIII_def H).mp hG).1; omega
      · have := (theorem7_repaired hH hodd).1 ((isGroupIV_def H).mp hG).1; omega
      · have := (theorem7_repaired hH hodd).1 ((isGroupV_def H).mp hG).1; omega
      · exact Or.inr ⟨hG, hodd⟩
  · rintro (⟨hG, hev⟩ | ⟨hG, hodd⟩)
    · exact theorem9 hH hG hev
    · exact (theorem7_repaired hH hodd).2 ((isGroupVI_def H).mp hG).1

/-- Full N-position characterization for special hypergraphs: `H` is an N-position in Hypergraph
Take-Away if and only if it belongs to Group I with odd `(catYEdges H).ncard`, one of Groups II,
III, IV, or V, or Group VI with even `(catYEdges H).ncard`. -/
theorem isNPosition_iff_of_isSpecialHypergraph {V : Type*} {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) :
    (Hypergraph.takeAwayDigraph V).IsNPosition
        (Hypergraph.takeAwayDigraph_wellFounded_flip V) H ↔
      (IsGroupI H ∧ Odd (catYEdges H).ncard) ∨
        IsGroupII H ∨ IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H ∨
          (IsGroupVI H ∧ Even (catYEdges H).ncard) := by
  rw [← Digraph.grundy_pos_iff_isNPosition (G := Hypergraph.takeAwayDigraph V)
    (hwf := Hypergraph.takeAwayDigraph_wellFounded_flip V)
    (hfin := Hypergraph.takeAwayDigraph_isOutLocallyFinite V), ← Hypergraph.takeAwayGrundy_def]
  have h345 : IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H → 0 < H.takeAwayGrundy := by
    intro hG
    rcases Nat.even_or_odd (catYEdges H).ncard with hev | hodd
    · rw [theorem8 hH hG hev]; omega
    · have hA : (subcatA H).Nonempty := by
        rcases hG with h | h | h
        · exact ((isGroupIII_def H).mp h).1
        · exact ((isGroupIV_def H).mp h).1
        · exact ((isGroupV_def H).mp h).1
      rw [(theorem7_repaired hH hodd).1 hA]; omega
  constructor
  · intro hpos
    rcases Nat.even_or_odd (catYEdges H).ncard with hev | hodd
    · rcases isSpecialHypergraph_mem_six_groups hH with hG | hG | hG | hG | hG | hG
      · have := theorem9 hH hG hev; omega
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr (Or.inl hG))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hG)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hG, hev⟩))))
    · rcases isSpecialHypergraph_mem_six_groups hH with hG | hG | hG | hG | hG | hG
      · exact Or.inl ⟨hG, hodd⟩
      · exact (not_isGroupII_and_odd hH hG hodd).elim
      · exact Or.inr (Or.inr (Or.inl hG))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hG)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
      · have := (theorem7_repaired hH hodd).2 ((isGroupVI_def H).mp hG).1; omega
  · rintro (⟨hG, hodd⟩ | hG | hG | hG | hG | ⟨hG, hev⟩)
    · rw [(theorem7_repaired hH hodd).1 ((isGroupI_def H).mp hG).1]; omega
    · rw [theorem10 hH hG (isGroupII_even_catYEdges hH hG)]; omega
    · exact h345 (Or.inl hG)
    · exact h345 (Or.inr (Or.inl hG))
    · exact h345 (Or.inr (Or.inr hG))
    · rw [groupVI_even_takeAwayGrundy hH hG hev]; omega

end MainTheoremsAndPN

section ApplicationsRelabeling

variable {V W : Type*}

private lemma catXEdges_image_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    catXEdges (H.image f) = Set.image f '' catXEdges H := by
  ext e'
  simp only [mem_catXEdges_iff, Hypergraph.image_edgeSet, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hfin, hev⟩
    have hf' : Set.InjOn f e := hf.mono (H.subset_vertexSet_of_mem_edgeSet he)
    exact ⟨e, ⟨he, hfin.of_finite_image hf', by rwa [← hf'.ncard_image]⟩, rfl⟩
  · rintro ⟨e, ⟨he, hfin, hev⟩, rfl⟩
    have hf' : Set.InjOn f e := hf.mono (H.subset_vertexSet_of_mem_edgeSet he)
    exact ⟨⟨e, he, rfl⟩, hfin.image f, by rwa [hf'.ncard_image]⟩

private lemma catYEdges_image_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    catYEdges (H.image f) = Set.image f '' catYEdges H := by
  ext e'
  simp only [mem_catYEdges_iff, Hypergraph.image_edgeSet, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hfin, hc⟩
    have hf' : Set.InjOn f e := hf.mono (H.subset_vertexSet_of_mem_edgeSet he)
    exact ⟨e, ⟨he, hfin.of_finite_image hf', by rwa [← hf'.ncard_image]⟩, rfl⟩
  · rintro ⟨e, ⟨he, hfin, hc⟩, rfl⟩
    have hf' : Set.InjOn f e := hf.mono (H.subset_vertexSet_of_mem_edgeSet he)
    exact ⟨⟨e, he, rfl⟩, hfin.image f, by rwa [hf'.ncard_image]⟩

private lemma catXVerts_image_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    catXVerts (H.image f) = f '' catXVerts H := by
  ext w
  simp only [mem_catXVerts_iff, catXEdges_image_injOn hf, Set.mem_image]
  constructor
  · rintro ⟨e', ⟨e, he, rfl⟩, v, hv, rfl⟩; exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩; exact ⟨f '' e, ⟨e, he, rfl⟩, v, hv, rfl⟩

private lemma catYIncEdges_image_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    {v : V} (hv : v ∈ V(H)) :
    catYIncEdges (H.image f) (f v) = Set.image f '' catYIncEdges H v := by
  ext e'
  simp only [mem_catYIncEdges_iff, catYEdges_image_injOn hf, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, u, hu, huv⟩
    have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet (mem_catYEdges_iff.mp he).1 hu
    exact ⟨e, ⟨he, (hf huV hv huv) ▸ hu⟩, rfl⟩
  · rintro ⟨e, ⟨he, hve⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, v, hve, rfl⟩

/-- Any vertex injection on `V(H)` preserves `IsSpecialHypergraph`. -/
theorem isSpecialHypergraph_image_injOn {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {f : V → W} (hf : Set.InjOn f V(H)) :
    IsSpecialHypergraph (H.image f) := by
  have hXimg := catXEdges_image_injOn hf
  have hYimg := catYEdges_image_injOn hf
  have hXVimg := catXVerts_image_injOn hf
  have hYinj : Set.InjOn (Set.image f) (catYEdges H) := by
    intro e₁ he₁ e₂ he₂ heq
    exact (hf.image_eq_image_iff
      (H.subset_vertexSet_of_mem_edgeSet (mem_catYEdges_iff.mp he₁).1)
      (H.subset_vertexSet_of_mem_edgeSet (mem_catYEdges_iff.mp he₂).1)).mp heq
  refine
    { finite_vertexSet := hH.finite_vertexSet.image f
      mem_edge_two_le_ncard := fun w hw ↦ ?_
      edge_mem_catX_or_catY := fun e' he' ↦ ?_
      catXEdges_ncard_eq_one := by
        rw [hXimg, hH.catXEdges_eq_singleton, Set.image_singleton, Set.ncard_singleton]
      catYEdges_ncard_pos := by
        rw [hYimg, hYinj.ncard_image]; exact hH.catYEdges_ncard_pos
      catYDegree_le_two := fun w hw ↦ ?_
      catY_inter_catXVerts_ncard := fun e' he' ↦ ?_
      exists_specialVertex := ?_ }
  · obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨e, he, hve, h2⟩ := hH.mem_edge_two_le_ncard v hv
    have hf' : Set.InjOn f e := hf.mono (H.subset_vertexSet_of_mem_edgeSet he)
    exact ⟨f '' e, Hypergraph.image_mem_edgeSet_image he, ⟨v, hve, rfl⟩,
      by rwa [hf'.ncard_image]⟩
  · obtain ⟨e, he, rfl⟩ := he'
    rcases hH.edge_mem_catX_or_catY e he with hX | hY
    · exact Or.inl (hXimg ▸ ⟨e, hX, rfl⟩)
    · exact Or.inr (hYimg ▸ ⟨e, hY, rfl⟩)
  · rw [hXVimg] at hw
    obtain ⟨v, hvX, rfl⟩ := hw
    have hIinj : Set.InjOn (Set.image f) (catYIncEdges H v) :=
      hYinj.mono (catYIncEdges_subset_catYEdges H v)
    rw [catYDegree_def, catYIncEdges_image_injOn hf (catXVerts_subset_vertexSet H hvX),
      hIinj.ncard_image, ← catYDegree_def]
    exact hH.catYDegree_le_two v hvX
  · rw [hYimg] at he'
    obtain ⟨e, heY, rfl⟩ := he'
    rw [hXVimg, ← hf.image_inter
      (H.subset_vertexSet_of_mem_edgeSet (mem_catYEdges_iff.mp heY).1)
      (catXVerts_subset_vertexSet H)]
    have hf' : Set.InjOn f (e ∩ catXVerts H) :=
      hf.mono (Set.inter_subset_right.trans (catXVerts_subset_vertexSet H))
    rw [hf'.ncard_image]; exact hH.catY_inter_catXVerts_ncard e heY
  · refine ⟨f hH.specialVertex, ?_, fun e' he' ↦ ?_⟩
    · rw [hXVimg]
      rintro ⟨v, hvX, heq⟩
      have heq' := hf (catXVerts_subset_vertexSet H hvX) hH.specialVertex_mem_vertexSet heq
      exact hH.specialVertex_notMem_catXVerts (heq' ▸ hvX)
    · rw [hYimg] at he'
      obtain ⟨e, heY, rfl⟩ := he'
      exact ⟨hH.specialVertex, hH.specialVertex_mem_catYEdge heY, rfl⟩

/-- Any vertex equivalence `e : V ≃ W` preserves `IsSpecialHypergraph`. -/
theorem isSpecialHypergraph_image_equiv {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (e : V ≃ W) : IsSpecialHypergraph (H.image e) :=
  isSpecialHypergraph_image_injOn hH e.injective.injOn

/-- A map injective on `V(H)` preserves both `IsSpecialHypergraph` and `takeAwayGrundy`. -/
theorem takeAwayGrundy_image_injOn_of_isSpecial {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) {f : V → W} (hf : Set.InjOn f V(H)) :
    IsSpecialHypergraph (H.image f) ∧ (H.image f).takeAwayGrundy = H.takeAwayGrundy :=
  ⟨isSpecialHypergraph_image_injOn hH hf, Hypergraph.takeAwayGrundy_image_injOn hf⟩

/-- Any vertex equivalence `e : V ≃ W` preserves both `IsSpecialHypergraph` and
`takeAwayGrundy`. -/
theorem takeAwayGrundy_image_equiv_of_isSpecial {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (e : V ≃ W) :
    IsSpecialHypergraph (H.image e) ∧ (H.image e).takeAwayGrundy = H.takeAwayGrundy :=
  ⟨isSpecialHypergraph_image_equiv hH e, Hypergraph.takeAwayGrundy_image_equiv e H⟩

end ApplicationsRelabeling

section PyramidApplication

private def finNext {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

private def finPrev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

private lemma finNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finNext] at hv
  rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [heq, Nat.mod_self] at hv; omega

private lemma finNext_finNext_ne_self {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    finNext (finNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finNext] at hv
  rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 from rfl] at hv
  rcases lt_or_ge (i.val + 2) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hlt2 : i.val + 2 - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hv; omega

private lemma finNext_eq_iff_eq_finPrev {n : ℕ} (i j : Fin n) :
    finNext i = j ↔ i = finPrev j := by
  constructor <;> intro h <;> have hv := congrArg Fin.val h <;> ext
  · simp only [finNext] at hv; simp only [finPrev, ← hv, Nat.mod_add_mod]
    have hpos := i.pos
    rw [show i.val + 1 + (n - 1) = i.val + n from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · simp only [finPrev] at hv; simp only [finNext, hv, Nat.mod_add_mod]
    have hpos := j.pos
    rw [show j.val + (n - 1) + 1 = j.val + n from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]

private lemma finNext_eq_add_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    finNext i = i + 1 := by
  ext
  simp only [finNext, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (show 1 < n by omega)]

/-- The face hypergraph of a pyramid over a `2 * k`-gon: vertex set `Fin (2 * k + 1)` with apex
`Fin.last (2 * k)`, base hyperedge `{Fin.castSucc i | i : Fin (2 * k)}`, and `2 * k` lateral
triangle hyperedges `{Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (i + 1)}` (using cyclic
successor modulo `2 * k`). -/
def pyramidFaceHypergraph (k : ℕ) : Hypergraph (Fin (2 * k + 1)) where
  vertexSet := Set.univ
  edgeSet :=
    insert {Fin.castSucc i | i : Fin (2 * k)}
      (Set.range fun i : Fin (2 * k) ↦
        ({Fin.last (2 * k), Fin.castSucc i,
          Fin.castSucc ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ i.pos⟩} :
          Set (Fin (2 * k + 1))))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `pyramidFaceHypergraph k` is `Set.univ`. -/
@[simp]
theorem pyramidFaceHypergraph_vertexSet (k : ℕ) :
    V(pyramidFaceHypergraph k) = Set.univ := by rfl

/-- Definitional unfolding of the hyperedge set of `pyramidFaceHypergraph k`. -/
theorem pyramidFaceHypergraph_edgeSet (k : ℕ) :
    E(pyramidFaceHypergraph k) =
      insert {Fin.castSucc i | i : Fin (2 * k)}
        (Set.range fun i : Fin (2 * k) ↦
          ({Fin.last (2 * k), Fin.castSucc i,
            Fin.castSucc ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ i.pos⟩} :
            Set (Fin (2 * k + 1)))) := by rfl

/-- Membership characterization for `E(pyramidFaceHypergraph k)` when `2 ≤ k` and
`[NeZero (2 * k)]`, identifying cyclic successors with `i + 1`. -/
theorem mem_pyramidFaceHypergraph_edgeSet_iff {k : ℕ} (hk : 2 ≤ k) [NeZero (2 * k)]
    {e : Set (Fin (2 * k + 1))} :
    e ∈ E(pyramidFaceHypergraph k) ↔
      e = {Fin.castSucc i | i : Fin (2 * k)} ∨
        ∃ i : Fin (2 * k),
          e = {Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (i + 1)} := by
  rw [pyramidFaceHypergraph_edgeSet]
  simp only [Set.mem_insert_iff, Set.mem_range, eq_comm]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by rw [show (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ i.pos⟩ :
        Fin (2 * k)) = finNext i from rfl, finNext_eq_add_one (by omega)]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by rw [← finNext_eq_add_one (by omega)]; rfl⟩

private lemma mem_pyramidFaceHypergraph_edgeSet_base_or_range {k : ℕ}
    {e : Set (Fin (2 * k + 1))} :
    e ∈ E(pyramidFaceHypergraph k) ↔
      e = {Fin.castSucc i | i : Fin (2 * k)} ∨
        ∃ i : Fin (2 * k),
          e = {Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} := by
  rw [pyramidFaceHypergraph_edgeSet]
  simp only [Set.mem_insert_iff, Set.mem_range, eq_comm]
  rfl

private lemma pyramidBase_ncard (k : ℕ) :
    ({Fin.castSucc i | i : Fin (2 * k)} : Set (Fin (2 * k + 1))).ncard = 2 * k := by
  have hset : ({Fin.castSucc i | i : Fin (2 * k)} : Set (Fin (2 * k + 1))) =
      (Fin.castSucc : Fin (2 * k) → Fin (2 * k + 1)) '' Set.univ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
  rw [hset, Set.ncard_image_of_injective _ (Fin.castSucc_injective (n := 2 * k)),
    Set.ncard_univ, Nat.card_fin]

private lemma pyramidLateral_ncard {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} :
      Set (Fin (2 * k + 1))).ncard = 3 := by
  have hne1 : Fin.castSucc i ≠ Fin.castSucc (finNext i) := fun h ↦
    finNext_ne_self (by omega) i (Fin.castSucc_inj.mp h).symm
  have hni : Fin.last (2 * k) ∉
      ({Fin.castSucc i, Fin.castSucc (finNext i)} : Set (Fin (2 * k + 1))) := by
    rintro (h | h)
    · exact Fin.castSucc_ne_last i h.symm
    · exact Fin.castSucc_ne_last (finNext i) h.symm
  rw [Set.ncard_insert_of_notMem hni, Set.ncard_pair hne1]

private lemma mem_pyramidLateral_castSucc_iff {k : ℕ} (i j : Fin (2 * k)) :
    Fin.castSucc j ∈ ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} :
        Set (Fin (2 * k + 1))) ↔ i = j ∨ i = finPrev j := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact (Fin.castSucc_ne_last j h).elim
    · exact Or.inl (Fin.castSucc_inj.mp h).symm
    · exact Or.inr ((finNext_eq_iff_eq_finPrev i j).mp (Fin.castSucc_inj.mp h).symm)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by rw [(finNext_eq_iff_eq_finPrev (finPrev j) j).mpr rfl]))

private lemma pyramidLateral_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun i : Fin (2 * k) ↦
      ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} :
        Set (Fin (2 * k + 1)))) := by
  intro i j heq
  have hi : Fin.castSucc i ∈ ({Fin.last (2 * k), Fin.castSucc j, Fin.castSucc (finNext j)} :
      Set (Fin (2 * k + 1))) := by dsimp only at heq; rw [← heq]; simp
  have hi1 : Fin.castSucc (finNext i) ∈
      ({Fin.last (2 * k), Fin.castSucc j, Fin.castSucc (finNext j)} :
        Set (Fin (2 * k + 1))) := by dsimp only at heq; rw [← heq]; simp
  rcases (mem_pyramidLateral_castSucc_iff j i).mp hi with h1 | h1
  · exact h1.symm
  · rcases (mem_pyramidLateral_castSucc_iff j (finNext i)).mp hi1 with h2 | h2
    · have h1' := (finNext_eq_iff_eq_finPrev j i).mpr h1
      rw [h2] at h1'; exact (finNext_finNext_ne_self (by omega) i h1').elim
    · have h1' := (finNext_eq_iff_eq_finPrev j i).mpr h1
      have h2' := (finNext_eq_iff_eq_finPrev j (finNext i)).mpr h2
      exact (finNext_ne_self (by omega) i (h1'.symm.trans h2').symm).elim

private lemma pyramidFaceHypergraph_catXEdges {k : ℕ} (hk : 2 ≤ k) :
    catXEdges (pyramidFaceHypergraph k) = {({Fin.castSucc i | i : Fin (2 * k)})} := by
  ext e
  simp only [mem_catXEdges_iff, mem_pyramidFaceHypergraph_edgeSet_base_or_range,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | ⟨i, rfl⟩, -, hev⟩
    · rfl
    · rw [pyramidLateral_ncard hk i] at hev; obtain ⟨m, hm⟩ := hev; omega
  · rintro rfl; exact ⟨Or.inl rfl, Set.toFinite _, k, by rw [pyramidBase_ncard]; omega⟩

private lemma pyramidFaceHypergraph_catYEdges {k : ℕ} (hk : 2 ≤ k) :
    catYEdges (pyramidFaceHypergraph k) =
      Set.range fun i : Fin (2 * k) ↦
        ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} :
          Set (Fin (2 * k + 1))) := by
  ext e
  simp only [mem_catYEdges_iff, mem_pyramidFaceHypergraph_edgeSet_base_or_range, Set.mem_range]
  constructor
  · rintro ⟨rfl | ⟨i, rfl⟩, -, hc⟩
    · rw [pyramidBase_ncard] at hc; omega
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, Set.toFinite _, pyramidLateral_ncard hk i⟩

private lemma pyramidFaceHypergraph_catXVerts {k : ℕ} (hk : 2 ≤ k) :
    catXVerts (pyramidFaceHypergraph k) = {Fin.castSucc i | i : Fin (2 * k)} := by
  ext v; simp [pyramidFaceHypergraph_catXEdges hk]

private lemma pyramidCatYEdges_ncard {k : ℕ} (hk : 2 ≤ k) :
    (catYEdges (pyramidFaceHypergraph k)).ncard = 2 * k := by
  rw [pyramidFaceHypergraph_catYEdges hk, ← Set.image_univ,
    Set.ncard_image_of_injective _ (pyramidLateral_injective hk), Set.ncard_univ, Nat.card_fin]

private lemma pyramidFaceHypergraph_catYDegree {k : ℕ} (hk : 2 ≤ k) (j : Fin (2 * k)) :
    catYDegree (pyramidFaceHypergraph k) (Fin.castSucc j) = 2 := by
  let lat := fun i : Fin (2 * k) ↦
    ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} : Set (Fin (2 * k + 1)))
  have hI : catYIncEdges (pyramidFaceHypergraph k) (Fin.castSucc j) =
      {lat j, lat (finPrev j)} := by
    ext e
    simp only [mem_catYIncEdges_iff, pyramidFaceHypergraph_catYEdges hk, Set.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hmem⟩
      rcases (mem_pyramidLateral_castSucc_iff i j).mp hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨j, rfl⟩, (mem_pyramidLateral_castSucc_iff j j).mpr (Or.inl rfl)⟩
      · exact ⟨⟨finPrev j, rfl⟩,
          (mem_pyramidLateral_castSucc_iff (finPrev j) j).mpr (Or.inr rfl)⟩
  have hne : lat j ≠ lat (finPrev j) := fun h ↦
    finNext_ne_self (by omega) j
      ((finNext_eq_iff_eq_finPrev j j).mpr (pyramidLateral_injective hk h))
  rw [catYDegree_def, hI, Set.ncard_pair hne]

/-- For every `2 ≤ k`, `pyramidFaceHypergraph k` satisfies all special requirements. -/
theorem pyramidFaceHypergraph_isSpecial {k : ℕ} (hk : 2 ≤ k) :
    IsSpecialHypergraph (pyramidFaceHypergraph k) := by
  refine
    { finite_vertexSet := Set.toFinite _
      mem_edge_two_le_ncard := fun v _ ↦ ?_
      edge_mem_catX_or_catY := fun e he ↦ ?_
      catXEdges_ncard_eq_one := by rw [pyramidFaceHypergraph_catXEdges hk, Set.ncard_singleton]
      catYEdges_ncard_pos := by rw [pyramidCatYEdges_ncard hk]; omega
      catYDegree_le_two := fun v hv ↦ by
        rw [pyramidFaceHypergraph_catXVerts hk] at hv; obtain ⟨j, rfl⟩ := hv
        rw [pyramidFaceHypergraph_catYDegree hk j]
      catY_inter_catXVerts_ncard := fun e he ↦ ?_
      exists_specialVertex := ?_ }
  · refine Fin.lastCases ?_ (fun j ↦ ?_) v
    · have hi0 : Fin (2 * k) := ⟨0, by omega⟩
      exact ⟨{Fin.last (2 * k), Fin.castSucc hi0, Fin.castSucc (finNext hi0)},
        mem_pyramidFaceHypergraph_edgeSet_base_or_range.mpr (Or.inr ⟨hi0, rfl⟩),
        by simp, by rw [pyramidLateral_ncard hk hi0]; omega⟩
    · exact ⟨{Fin.castSucc i | i : Fin (2 * k)},
        mem_pyramidFaceHypergraph_edgeSet_base_or_range.mpr (Or.inl rfl),
        ⟨j, rfl⟩, by rw [pyramidBase_ncard]; omega⟩
  · rw [mem_pyramidFaceHypergraph_edgeSet_base_or_range] at he
    rcases he with rfl | ⟨i, rfl⟩
    · exact Or.inl (by rw [pyramidFaceHypergraph_catXEdges hk]; rfl)
    · exact Or.inr (by rw [pyramidFaceHypergraph_catYEdges hk]; exact ⟨i, rfl⟩)
  · rw [pyramidFaceHypergraph_catYEdges hk] at he; obtain ⟨i, rfl⟩ := he
    have hint : ({Fin.last (2 * k), Fin.castSucc i, Fin.castSucc (finNext i)} :
        Set (Fin (2 * k + 1))) ∩ catXVerts (pyramidFaceHypergraph k) =
          {Fin.castSucc i, Fin.castSucc (finNext i)} := by
      rw [pyramidFaceHypergraph_catXVerts hk]; ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | rfl | rfl, j, hj⟩
        · exact (Fin.castSucc_ne_last j hj).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), i, rfl⟩
        · exact ⟨Or.inr (Or.inr rfl), finNext i, rfl⟩
    have hne : Fin.castSucc i ≠ Fin.castSucc (finNext i) := fun h ↦
      finNext_ne_self (by omega) i (Fin.castSucc_inj.mp h).symm
    rw [hint, Set.ncard_pair hne]
  · refine ⟨Fin.last (2 * k), ?_, fun e he ↦ ?_⟩
    · rw [pyramidFaceHypergraph_catXVerts hk]; rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
    · rw [pyramidFaceHypergraph_catYEdges hk] at he; obtain ⟨i, rfl⟩ := he; simp

/-- For every `2 ≤ k`, `pyramidFaceHypergraph k` belongs to Group II. -/
theorem pyramidFaceHypergraph_isGroupII {k : ℕ} (hk : 2 ≤ k) :
    IsGroupII (pyramidFaceHypergraph k) := by
  refine (isGroupII_iff_catXVerts_subset_subcatB (pyramidFaceHypergraph_isSpecial hk)).mpr ?_
  intro v hv
  have hv' := hv; rw [pyramidFaceHypergraph_catXVerts hk] at hv'; obtain ⟨j, rfl⟩ := hv'
  exact mem_subcatB_iff.mpr ⟨hv, pyramidFaceHypergraph_catYDegree hk j⟩

/-- For every `2 ≤ k`, `pyramidFaceHypergraph k` has an even number (`2 * k`) of Category Y
hyperedges. -/
theorem pyramidFaceHypergraph_even_catYEdges {k : ℕ} (hk : 2 ≤ k) :
    Even (catYEdges (pyramidFaceHypergraph k)).ncard :=
  ⟨k, by rw [pyramidCatYEdges_ncard hk]; omega⟩

/-- For every `2 ≤ k`, `pyramidFaceHypergraph k` has Take-Away Grundy value `3`. -/
theorem pyramidFaceHypergraph_takeAwayGrundy {k : ℕ} (hk : 2 ≤ k) :
    (pyramidFaceHypergraph k).takeAwayGrundy = 3 :=
  theorem10 (pyramidFaceHypergraph_isSpecial hk) (pyramidFaceHypergraph_isGroupII hk)
    (pyramidFaceHypergraph_even_catYEdges hk)

/-- For every `2 ≤ k`, `pyramidFaceHypergraph k` is an N-position in Hypergraph Take-Away. -/
theorem pyramidFaceHypergraph_isNPosition {k : ℕ} (hk : 2 ≤ k) :
    (Hypergraph.takeAwayDigraph (Fin (2 * k + 1))).IsNPosition
      (Hypergraph.takeAwayDigraph_wellFounded_flip (Fin (2 * k + 1)))
      (pyramidFaceHypergraph k) :=
  (isNPosition_iff_of_isSpecialHypergraph (pyramidFaceHypergraph_isSpecial hk)).mpr
    (Or.inr (Or.inl (pyramidFaceHypergraph_isGroupII hk)))

end PyramidApplication

end Papers.arxiv_2203_09696
