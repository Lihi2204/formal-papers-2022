module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.AnalyticBounds
public import Papers.arxiv_2209_09800.HexagonIsoperimetric
public import Papers.arxiv_2209_09800.PennyGraph
public import Papers.arxiv_2209_09800.PlanarGeometry
public import Papers.arxiv_2209_09800.QuadCrosscut
public import Papers.arxiv_2209_09800.QuadGeometry

/-!
# Claims 1–6: Connectivity, Face-Count Bounds, `F ≥ 2`, and `n ≥ 147`

First half of the inductive proof of Harborth's bound (Claims 1–6) for Jérémy Lavollée and
Konrad Swanepoel, *A tight bound for the number of edges of matchstick graphs*
(`arXiv:2209.09800`, `main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09800.claim1_min_degree` — minimum degree `≥ 3`.
- `Papers.arxiv_2209_09800.claim2_isVertexConnected_two` — $2$-vertex-connectivity.
- `Papers.arxiv_2209_09800.claim3_outerLength_lt` — outer boundary bound `b < φ(n) - F`.
- `Papers.arxiv_2209_09800.claim4_faceCount_three_gt` — triangular face lower bound
  `f_3 > φ(n)^2 / 6 - F`.
- `Papers.arxiv_2209_09800.claim5_two_le_faceExcess` — `F ≥ 2`.
- `Papers.arxiv_2209_09800.claim6_card_ge_147_and_faceExcess_lt` — `n ≥ 147`,
  `F < (φ(n) - 8) / 11`, and `F < (1 / 11) √(12n - 3) - 1`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 2.2 (`main.tex:147–178`): Claims 1 and 2.
- Section 2.3 (`main.tex:196–214`): Claims 3 and 4.
- Section 2.4 (`main.tex:216–329`): Claims 5 and 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph

section ClaimsOneToSix

universe u

variable {V : Type u}

/-- **Claim 1 (`\label{mindegree}`, `main.tex:147–160`)**: every vertex in a minimal inductive
counterexample with `n > 4` has degree at least `3`. -/
theorem claim1_min_degree [Finite V] {G : SimpleGraph V}
    (hn : 4 < Nat.card V) (hG : IsMatchstickGraph G)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3))
    (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  by_contra hlt
  have hdeg_le : (G.neighborSet v).ncard ≤ 2 := Nat.le_of_not_lt hlt
  have hcard_compl : Nat.card ↥({v}ᶜ : Set V) = Nat.card V - 1 := by
    rw [Nat.card_coe_set_eq]
    have h := Set.ncard_compl_add_ncard ({v} : Set V) (Set.toFinite _) (Set.toFinite _)
    rw [Set.ncard_singleton] at h
    omega
  have hlt_card : Nat.card ↥({v}ᶜ : Set V) < Nat.card V := by rw [hcard_compl]; omega
  have ih := hIH hlt_card (hG.induce ({v}ᶜ : Set V))
  rw [hcard_compl] at ih
  change ((G.induce ({v}ᶜ : Set V)).edgeSet.ncard : ℝ) ≤
    3 * ((Nat.card V - 1 : ℕ) : ℝ) - Real.sqrt (12 * ((Nat.card V - 1 : ℕ) : ℝ) - 3) at ih
  have hbound := claim1_edge_bound (by omega : 5 ≤ Nat.card V) ih
  have hdel : (G.edgeSet.ncard : ℝ) ≤
      ((G.induce ({v}ᶜ : Set V)).edgeSet.ncard : ℝ) + 2 := by
    have hnat : G.edgeSet.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + 2 :=
      (natCard_edgeSet_induce_compl_singleton_le G v).trans (Nat.add_le_add_left hdeg_le _)
    exact_mod_cast hnat
  linarith

/-- **Claim 2 (`\label{2-connected}`, `main.tex:162–178`)**: an edge-maximal counterexample with
`n > 4` is $2$-vertex-connected. -/
theorem claim2_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)}
    (hn : 4 < Nat.card V) (hD : IsMatchstickDrawing G p)
    (hmax : ∀ G' : SimpleGraph V, IsMatchstickGraph G' → G'.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3)) :
    G.IsVertexConnected 2 := by
  have : Nonempty V := Nat.card_pos_iff.mp (by omega) |>.1
  have hconn : G.Connected := by
    by_contra hnot
    obtain ⟨a, b, _, _, hG', hcard'⟩ := exists_matchstick_sup_edge_of_not_connected hnot hD
    have hle := hmax _ hG'
    omega
  rw [SimpleGraph.isVertexConnected_two_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : 3 ≤ Nat.card V), hconn,
    fun v hcut ↦ ?_⟩
  obtain ⟨A, B, _, _, hA2, hB2, hsum, hedges⟩ := exists_cutVertex_cover_split hcut
  have hA_lt : Nat.card A < Nat.card V := by omega
  have hB_lt : Nat.card B < Nat.card V := by omega
  have ihA := hIH hA_lt (hD.isMatchstickGraph.induce A)
  have ihB := hIH hB_lt (hD.isMatchstickGraph.induce B)
  have hbound := claim2_cutVertex_edge_bound hA2 hB2 (by omega : Nat.card V = Nat.card A +
    Nat.card B - 1) ihA ihB
  have hedges_real : (G.edgeSet.ncard : ℝ) =
      ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
    exact_mod_cast hedges
  change (Nat.card (G.induce A).edgeSet : ℝ) + (Nat.card (G.induce B).edgeSet : ℝ) < _ at hbound
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hbound
  linarith

/-- **Claim 3 (`\label{b-bound}`, `main.tex:197–199`)**: for any polygonal face decomposition `D`
of `G` satisfying `e > 3n - √(12n - 3)`, the outer boundary length satisfies `b < φ(n) - F`. -/
theorem claim3_outerLength_lt [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ)) :
    (D.outerLength : ℝ) < matchstickPhi (Nat.card V : ℝ) - (D.faceExcess : ℝ) := by
  have hid := D.cast_ncard_edgeSet_eq
  rw [matchstickPhi_eq]
  linarith

/-- **Claim 4 (`\label{f3bound}`, `main.tex:204–212`)**: for any polygonal face decomposition `D`
of `G` with `n > 4` satisfying `e > 3n - √(12n - 3)`, the triangular face count satisfies
`f_3 > φ(n)^2 / 6 - F`. -/
theorem claim4_faceCount_three_gt {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (hn : 4 < Nat.card V)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ)) :
    matchstickPhi (Nat.card V : ℝ) ^ 2 / 6 - (D.faceExcess : ℝ) < (D.faceCount 3 : ℝ) := by
  have hn_ge : (1 / 4 : ℝ) ≤ (Nat.card V : ℝ) := by
    have : (5 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast (by omega : 5 ≤ Nat.card V)
    linarith
  have hsq := matchstickPhi_sq_div_six hn_ge
  have hnat := D.ncard_edgeSet_add_one_le_faceCount_three_add
  have hreal : (G.edgeSet.ncard : ℝ) + 1 ≤
      (D.faceCount 3 : ℝ) + (D.faceExcess : ℝ) + (Nat.card V : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Claim 5 (`\label{Fgeq2}`, `main.tex:216–243`)**: in an edge-maximal inductive counterexample
with `n > 4`, the inner face excess satisfies `2 ≤ D.faceExcess`. -/
theorem claim5_two_le_faceExcess [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (h2 : G.IsVertexConnected 2) (hn : 4 < Nat.card V)
    (hmax : ∀ G' : SimpleGraph V, IsMatchstickGraph G' → G'.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3)) :
    2 ≤ D.faceExcess := by
  by_contra hlt2
  rcases (by omega : D.faceExcess = 0 ∨ D.faceExcess = 1) with hF0 | hF1
  · have hLat := liesOnTriangularLattice_of_faceExcess_eq_zero (h2.connected (by decide)) D hF0
    have hPenny := D.matchstick.isPennyGraph_of_liesOnTriangularLattice hLat
    have hbound := hPenny.natCard_edgeSet_le
    rw [Nat.card_coe_set_eq] at hbound
    linarith
  · obtain ⟨Q, hQ, hQlen, _⟩ := D.faceExcess_eq_one_iff.mp hF1
    by_cases hall_out : ∀ v ∈ Q, v ∈ D.outerCycle
    · obtain ⟨hb5, A, B, hA3, hB3, hsum, hedges⟩ :=
        exists_chord_split_of_quad_on_outerCycle D (by omega : 5 ≤ Nat.card V) hQ hQlen hall_out
      have hb_lt := claim3_outerLength_lt D hgt
      rw [hF1, Nat.cast_one] at hb_lt
      have hn7 : 7 < Nat.card V := seven_lt_of_five_le_lt_matchstickPhi_sub_one hb5 hb_lt
      have hA_card : Nat.card A = A.ncard := Nat.card_coe_set_eq A
      have hB_card : Nat.card B = B.ncard := Nat.card_coe_set_eq B
      have hA_lt : Nat.card A < Nat.card V := by omega
      have hB_lt : Nat.card B < Nat.card V := by omega
      have ihA := hIH hA_lt (D.matchstick.isMatchstickGraph.induce A)
      have ihB := hIH hB_lt (D.matchstick.isMatchstickGraph.induce B)
      change (Nat.card (G.induce A).edgeSet : ℝ) ≤ _ at ihA
      change (Nat.card (G.induce B).edgeSet : ℝ) ≤ _ at ihB
      rw [Nat.card_coe_set_eq] at ihA ihB
      have hbound := claim5_quad_split_edge_bound (by omega : 8 ≤ Nat.card V)
        (by omega : 3 ≤ Nat.card A) (by omega : 3 ≤ Nat.card B)
        (by omega : Nat.card A + Nat.card B = Nat.card V + 2) ihA ihB
      have hedges_real : (G.edgeSet.ncard : ℝ) + 1 =
          ((G.induce A).edgeSet.ncard : ℝ) + ((G.induce B).edgeSet.ncard : ℝ) := by
        exact_mod_cast hedges
      linarith
    · push Not at hall_out
      obtain ⟨v, hvQ, hvOut⟩ := hall_out
      obtain ⟨a, b, _, _, hG', hcard'⟩ :=
        exists_matchstick_sup_diag_of_quad_interior_vertex D hF1 hQ hQlen hvQ hvOut
      have hle := hmax _ hG'
      omega

/-- **Claim 6 (`\label{Fbound1}`, `main.tex:299–329`)**: combining the polygonal isoperimetric
inequality with Claims 3–5 forces `147 ≤ |V|`, `F < (φ(n) - 8) / 11`, and
`F < (1 / 11) √(12n - 3) - 1`. -/
theorem claim6_card_ge_147_and_faceExcess_lt [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (h2 : G.IsVertexConnected 2) (hn : 4 < Nat.card V)
    (hmax : ∀ G' : SimpleGraph V, IsMatchstickGraph G' → G'.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3)) :
    147 ≤ Nat.card V ∧
      (D.faceExcess : ℝ) < (matchstickPhi (Nat.card V : ℝ) - 8) / 11 ∧
      (D.faceExcess : ℝ) < (1 / 11) * Real.sqrt (12 * (Nat.card V : ℝ) - 3) - 1 := by
  have hF2 : 2 ≤ D.faceExcess := claim5_two_le_faceExcess D h2 hn hmax hgt hIH
  have hb3 : 3 ≤ D.outerLength := D.three_le_outerLength
  have hb_lt : (D.outerLength : ℝ) < matchstickPhi (Nat.card V : ℝ) - (D.faceExcess : ℝ) :=
    claim3_outerLength_lt D hgt
  have hf3_gt := claim4_faceCount_three_gt D hn hgt
  have harea_lb : (Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ) <
      volume.real (cyclePolygon p D.outerCycle).enclosedRegion :=
    D.sqrt_three_div_four_mul_faceCount_three_lt_area (by omega)
  have : NeZero D.outerCycle.length := neZero_length_of_isSimpleCycle D.outer_isOuterCycle.cycle
  have hiso_poly := four_mul_pi_mul_area_lt_perimeter_sq D.isSimple_outerCycle
  rw [D.perimeter_outerCycle] at hiso_poly
  have hb_sq : (D.outerLength : ℝ) ^ 2 <
      (matchstickPhi (Nat.card V : ℝ) - (D.faceExcess : ℝ)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (D.outerLength : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h4pi_area : (Real.pi * Real.sqrt 3 / 6) *
      (matchstickPhi (Nat.card V : ℝ) ^ 2 - 6 * (D.faceExcess : ℝ)) <
      4 * Real.pi * volume.real (cyclePolygon p D.outerCycle).enclosedRegion := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (Real.pi * Real.sqrt 3 / 6) *
        (matchstickPhi (Nat.card V : ℝ) ^ 2 - 6 * (D.faceExcess : ℝ)) <
        4 * Real.pi * ((Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left hf3_gt (by positivity : 0 < Real.pi * Real.sqrt 3)
      linarith
    have h2 : 4 * Real.pi * ((Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ)) <
        4 * Real.pi * volume.real (cyclePolygon p D.outerCycle).enclosedRegion :=
      mul_lt_mul_of_pos_left harea_lb (by positivity)
    exact h1.trans h2
  have hiso : (Real.pi * Real.sqrt 3 / 6) *
      (matchstickPhi (Nat.card V : ℝ) ^ 2 - 6 * (D.faceExcess : ℝ)) <
      (matchstickPhi (Nat.card V : ℝ) - (D.faceExcess : ℝ)) ^ 2 :=
    h4pi_area.trans (hiso_poly.trans hb_sq)
  exact claim6_nat_and_excess_bounds (by omega) hF2 hb3 hb_lt hiso

end ClaimsOneToSix

end Papers.arxiv_2209_09800
