module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v4), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07743.BrahmaguptaTheorem

/-!
# Marked Triangles and Boundary Extension of Morphing and Recutting

This module extends morphing and diagonal recutting from interior convex cyclic quadrilaterals to
marked triangles (degenerate cyclic quadrilaterals with at most one vanishing central arc), as
introduced in the second alternative approach of Richard Evan Schwartz's *Conway's Nightmare:
Brahmagupta and Butterflies* (`arXiv:2201.07743v4`, `brahma.tex` lines 326--335):

* **Marked triangles (`MarkedTriangle`)**: nonnegative central circle-arc coordinates
  `(a₀, a₁, a₂, a₃)` summing to `2π` with at most one vanishing arc, realizing `m.toPolygon`
  on the unit circle with `brahmaguptaB2 m.toPolygon > 0`.
* **Marked morphing (`AreMarkedMorphs`), recutting (`recut02`, `recut13`), and invariance**:
  extending `brahmaguptaRatio` invariance to boundary marked triangles by continuous one-sided
  perturbation into the open simplex (`brahmaguptaRatio_recut02`, `brahmaguptaRatio_recut13`,
  `brahmaguptaRatio_eq_of_areMarkedMorphs`, `brahmaguptaRatio_eq_of_markedReachable`), using only
  single-step `CoordsReachable` lifts and independently of
  `BrahmaguptaTheorem.brahmaguptaRatio_eq_one` and `coordsReachable_all`.

## Main declarations

* `Papers.arxiv_2201_07743.MarkedTriangle`: cyclic quadrilaterals and triangles with one marked
  vertex.
* `Papers.arxiv_2201_07743.MarkedTriangle.recut02`,
  `Papers.arxiv_2201_07743.MarkedTriangle.recut13`: diagonal recutting on `MarkedTriangle`.
* `Papers.arxiv_2201_07743.AreMarkedMorphs`, `Papers.arxiv_2201_07743.MarkedReachable`:
  morphing and reachability relations on `MarkedTriangle`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_of_markedReachable`: invariance of
  `brahmaguptaRatio` along `MarkedReachable`.

## Source correspondence

* `brahma.tex` lines 326--335:
  `MarkedTriangle`, `MarkedTriangle.recut02`, `MarkedTriangle.recut13`, `AreMarkedMorphs`,
  `MarkedReachable`, `brahmaguptaRatio_recut02`, `brahmaguptaRatio_recut13`,
  `brahmaguptaRatio_eq_of_areMarkedMorphs`, `brahmaguptaRatio_eq_of_markedReachable`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real Topology

namespace Papers.arxiv_2201_07743

/-- A degenerate or nondegenerate cyclic quadrilateral (triangle with one marked vertex)
parametrized by nonnegative central circle-arc angles `(a₀, a₁, a₂, a₃)` summing to `2π` with at
most one vanishing arc (`brahma.tex` lines 331--334). -/
@[ext]
structure MarkedTriangle where
  /-- Four central circle-arc angles. -/
  arc : Fin 4 → ℝ
  /-- Nonnegativity of every arc angle. -/
  arc_nonneg : ∀ i : Fin 4, 0 ≤ arc i
  /-- Sum of the four central arc angles equals `2 * π`. -/
  arc_sum : ∑ i : Fin 4, arc i = 2 * π
  /-- At most one arc vanishes (so the marked polygon has at least three distinct vertices). -/
  at_most_one_zero : ∀ i j : Fin 4, i ≠ j → arc i = 0 → 0 < arc j

namespace MarkedTriangle

/-- The square `(π / 2, π / 2, π / 2, π / 2)` as a `MarkedTriangle`. -/
noncomputable def square : MarkedTriangle where
  arc := fun _ ↦ π / 2
  arc_nonneg _ := by positivity
  arc_sum := by simp; ring
  at_most_one_zero _ _ _ h := absurd h (by positivity)

@[simp] theorem square_arc (i : Fin 4) : square.arc i = π / 2 := by rfl

/-- Interior condition on `MarkedTriangle`: all four central arcs are strictly positive. -/
def IsInterior (m : MarkedTriangle) : Prop :=
  ∀ i : Fin 4, 0 < m.arc i

theorem isInterior_def (m : MarkedTriangle) :
    m.IsInterior ↔ ∀ i : Fin 4, 0 < m.arc i := by exact Iff.rfl

theorem isInterior_square : square.IsInterior := fun i ↦ by
  rw [square_arc]; positivity

/-- Convert an interior `MarkedTriangle` to `CyclicQuadCoords`. -/
noncomputable def toCoords (m : MarkedTriangle) (hm : m.IsInterior) : CyclicQuadCoords where
  arc := m.arc
  arc_pos := hm
  arc_sum := m.arc_sum

@[simp] theorem toCoords_arc (m : MarkedTriangle) (hm : m.IsInterior) (i : Fin 4) :
    (m.toCoords hm).arc i = m.arc i := by rfl

/-- Embed a `CyclicQuadCoords` as an interior `MarkedTriangle`. -/
noncomputable def ofCoords (c : CyclicQuadCoords) : MarkedTriangle where
  arc := c.arc
  arc_nonneg i := le_of_lt (c.arc_pos i)
  arc_sum := c.arc_sum
  at_most_one_zero _ j _ _ := c.arc_pos j

@[simp] theorem ofCoords_arc (c : CyclicQuadCoords) (i : Fin 4) :
    (ofCoords c).arc i = c.arc i := by rfl

@[simp] theorem ofCoords_arc_fun (c : CyclicQuadCoords) : (ofCoords c).arc = c.arc := by rfl

theorem ofCoords_toCoords (m : MarkedTriangle) (hm : m.IsInterior) :
    ofCoords (m.toCoords hm) = m := by
  ext i; rfl

theorem ofCoords_isInterior (c : CyclicQuadCoords) : (ofCoords c).IsInterior :=
  c.arc_pos

theorem arc_lt_two_pi (m : MarkedTriangle) (i : Fin 4) : m.arc i < 2 * π := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  have h0 := m.arc_nonneg 0; have h1 := m.arc_nonneg 1
  have h2 := m.arc_nonneg 2; have h3 := m.arc_nonneg 3
  have hex : ∀ a b : Fin 4, a ≠ b → 0 < m.arc a ∨ 0 < m.arc b := fun a b hab ↦ by
    rcases lt_or_eq_of_le (m.arc_nonneg a) with ha | ha0
    · exact Or.inl ha
    · exact Or.inr (m.at_most_one_zero a b hab ha0.symm)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rcases hex 1 2 (by decide) with h | h <;> linarith
  · rcases hex 0 2 (by decide) with h | h <;> linarith
  · rcases hex 0 1 (by decide) with h | h <;> linarith
  · rcases hex 0 1 (by decide) with h | h <;> linarith

/-- Cumulative circle angle of vertex `i : Fin 4`, starting at `0`. -/
noncomputable def vertexAngle (m : MarkedTriangle) (i : Fin 4) : ℝ :=
  ![0, m.arc 0, m.arc 0 + m.arc 1, m.arc 0 + m.arc 1 + m.arc 2] i

@[simp] theorem vertexAngle_zero (m : MarkedTriangle) : m.vertexAngle 0 = 0 := by rfl
@[simp] theorem vertexAngle_one (m : MarkedTriangle) : m.vertexAngle 1 = m.arc 0 := by rfl
@[simp] theorem vertexAngle_two (m : MarkedTriangle) :
    m.vertexAngle 2 = m.arc 0 + m.arc 1 := by rfl
@[simp] theorem vertexAngle_three (m : MarkedTriangle) :
    m.vertexAngle 3 = m.arc 0 + m.arc 1 + m.arc 2 := by rfl

/-- Unit-circle `4`-gon realizing `m : MarkedTriangle`. -/
noncomputable def toPolygon (m : MarkedTriangle) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨fun i ↦ !₂[Real.cos (m.vertexAngle i), Real.sin (m.vertexAngle i)]⟩

@[simp] theorem toPolygon_apply (m : MarkedTriangle) (i : Fin 4) :
    m.toPolygon i = !₂[Real.cos (m.vertexAngle i), Real.sin (m.vertexAngle i)] := by rfl

theorem toPolygon_ofCoords (c : CyclicQuadCoords) :
    (ofCoords c).toPolygon = c.toPolygon := by
  ext i j
  fin_cases i <;> simp [toPolygon_apply, CyclicQuadCoords.toPolygon_apply,
    CyclicQuadCoords.vertexAngle_zero, CyclicQuadCoords.vertexAngle_one,
    CyclicQuadCoords.vertexAngle_two, CyclicQuadCoords.vertexAngle_three]

theorem toPolygon_square : square.toPolygon = CyclicQuadCoords.square.toPolygon := by
  rw [CyclicQuadCoords.toPolygon_square]
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [toPolygon_apply, Real.cos_add, Real.sin_add]

/-- Euclidean distance between two points on the unit circle separated by arc `β - α ∈ [0, 2π]`. -/
theorem dist_unitVec_eq_two_sin {α β : ℝ} (hlo : 0 ≤ β - α) (hhi : β - α ≤ 2 * π) :
    dist (!₂[Real.cos α, Real.sin α] : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos β, Real.sin β] =
      2 * Real.sin ((β - α) / 2) := by
  have hs : 0 ≤ Real.sin ((β - α) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc1 := Real.cos_sq_add_sin_sq α
  have hc2 := Real.cos_sq_add_sin_sq β
  have hcos_sub := Real.cos_sub β α
  have hsin_sq : Real.sin ((β - α) / 2) ^ 2 = (1 - Real.cos (β - α)) / 2 := by
    rw [Real.sin_sq_eq_half_sub]; ring_nf
  rw [mul_pow, hsin_sq, hcos_sub]
  linear_combination hc1 + hc2

theorem edgeLength_toPolygon (m : MarkedTriangle) (i : Fin 4) :
    m.toPolygon.edgeLength i = 2 * Real.sin (m.arc i / 2) := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  have hlo : ∀ k : Fin 4, 0 ≤ m.arc k := m.arc_nonneg
  have hhi : ∀ k : Fin 4, m.arc k ≤ 2 * π := fun k ↦ le_of_lt (m.arc_lt_two_pi k)
  rw [Polygon.edgeLength_def, finRotate_apply]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · change dist !₂[Real.cos 0, Real.sin 0] !₂[Real.cos (m.arc 0), Real.sin (m.arc 0)] = _
    rw [dist_unitVec_eq_two_sin (by linarith [hlo 0]) (by linarith [hhi 0]), sub_zero]
  · change dist !₂[Real.cos (m.arc 0), Real.sin (m.arc 0)]
        !₂[Real.cos (m.arc 0 + m.arc 1), Real.sin (m.arc 0 + m.arc 1)] = _
    rw [dist_unitVec_eq_two_sin (by linarith [hlo 1]) (by linarith [hhi 1])]
    congr 2; ring
  · change dist !₂[Real.cos (m.arc 0 + m.arc 1), Real.sin (m.arc 0 + m.arc 1)]
        !₂[Real.cos (m.arc 0 + m.arc 1 + m.arc 2), Real.sin (m.arc 0 + m.arc 1 + m.arc 2)] = _
    rw [dist_unitVec_eq_two_sin (by linarith [hlo 2]) (by linarith [hhi 2])]
    congr 2; ring
  · have hv0 : (!₂[Real.cos 0, Real.sin 0] : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3),
          Real.sin (m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3)] := by
      ext k; fin_cases k <;> simp [hsum]
    change dist !₂[Real.cos (m.arc 0 + m.arc 1 + m.arc 2),
        Real.sin (m.arc 0 + m.arc 1 + m.arc 2)] !₂[Real.cos 0, Real.sin 0] = _
    rw [hv0, dist_unitVec_eq_two_sin (by linarith [hlo 3]) (by linarith [hhi 3])]
    congr 2; ring

private lemma sin_half_lt_add_of_sum_two_pi {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : u + v + w = 2 * π) :
    Real.sin (u / 2) < Real.sin (v / 2) + Real.sin (w / 2) := by
  have hsv : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcv : Real.cos (v / 2) < 1 := by
    have hsq := Real.cos_sq_add_sin_sq (v / 2)
    have hsq1 : Real.cos (v / 2) ^ 2 < 1 := by nlinarith
    nlinarith
  have hcw : Real.cos (w / 2) < 1 := by
    have hsq := Real.cos_sq_add_sin_sq (w / 2)
    have hsq1 : Real.cos (w / 2) ^ 2 < 1 := by nlinarith
    nlinarith
  have hu_eq : Real.sin (u / 2) = Real.sin ((v + w) / 2) := by
    rw [show u / 2 = π - (v + w) / 2 by linarith, Real.sin_pi_sub]
  rw [hu_eq, show (v + w) / 2 = v / 2 + w / 2 by ring, Real.sin_add]
  nlinarith

theorem brahmaguptaB2_toPolygon_pos (m : MarkedTriangle) :
    0 < brahmaguptaB2 m.toPolygon := by
  by_cases hi : m.IsInterior
  · have hm : m.toPolygon = (m.toCoords hi).toPolygon := by
      rw [← toPolygon_ofCoords (m.toCoords hi), ofCoords_toCoords m hi]
    rw [hm]
    exact (m.toCoords hi).isConvexCyclicQuad_toPolygon.brahmaguptaB2_pos
  · simp only [IsInterior, not_forall, not_lt] at hi
    obtain ⟨k, hk⟩ := hi
    have hk0 : m.arc k = 0 := le_antisymm hk (m.arc_nonneg k)
    have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
      simpa [Fin.sum_univ_four] using m.arc_sum
    have hex_tri : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w → u + v + w = 2 * π →
        0 < ((2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2) *
          ((2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
            2 * Real.sin (u / 2)) *
          ((2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
            2 * Real.sin (v / 2)) *
          ((2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
            2 * Real.sin (w / 2)) := by
      intro u v w hu hv hw hsu
      have hsu1 : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsv1 : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsw1 : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have htu := sin_half_lt_add_of_sum_two_pi hu hv hw hsu
      have htv := sin_half_lt_add_of_sum_two_pi hv hw hu (by linarith)
      have htw := sin_half_lt_add_of_sum_two_pi hw hu hv (by linarith)
      have hp0 : 0 < (2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 := by
        linarith
      have hp1 : 0 < (2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
          2 * Real.sin (u / 2) := by linarith
      have hp2 : 0 < (2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
          2 * Real.sin (v / 2) := by linarith
      have hp3 : 0 < (2 * Real.sin (u / 2) + 2 * Real.sin (v / 2) + 2 * Real.sin (w / 2)) / 2 -
          2 * Real.sin (w / 2) := by linarith
      positivity
    rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four]
    simp only [edgeLength_toPolygon]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl | rfl
    · have h1 := m.at_most_one_zero 0 1 (by decide) hk0
      have h2 := m.at_most_one_zero 0 2 (by decide) hk0
      have h3 := m.at_most_one_zero 0 3 (by decide) hk0
      rw [hk0, zero_div, Real.sin_zero, mul_zero]
      have htri := hex_tri h1 h2 h3 (by linarith)
      convert htri using 1; ring
    · have h0 := m.at_most_one_zero 1 0 (by decide) hk0
      have h2 := m.at_most_one_zero 1 2 (by decide) hk0
      have h3 := m.at_most_one_zero 1 3 (by decide) hk0
      rw [hk0, zero_div, Real.sin_zero, mul_zero]
      have htri := hex_tri h0 h2 h3 (by linarith)
      convert htri using 1; ring
    · have h0 := m.at_most_one_zero 2 0 (by decide) hk0
      have h1 := m.at_most_one_zero 2 1 (by decide) hk0
      have h3 := m.at_most_one_zero 2 3 (by decide) hk0
      rw [hk0, zero_div, Real.sin_zero, mul_zero]
      have htri := hex_tri h0 h1 h3 (by linarith)
      convert htri using 1; ring
    · have h0 := m.at_most_one_zero 3 0 (by decide) hk0
      have h1 := m.at_most_one_zero 3 1 (by decide) hk0
      have h2 := m.at_most_one_zero 3 2 (by decide) hk0
      rw [hk0, zero_div, Real.sin_zero, mul_zero]
      have htri := hex_tri h0 h1 h2 (by linarith)
      convert htri using 1; ring

/-- Recut `m : MarkedTriangle` along diagonal `0–2` by swapping `(a₂, a₃)`. -/
noncomputable def recut02 (m : MarkedTriangle) : MarkedTriangle where
  arc := ![m.arc 0, m.arc 1, m.arc 3, m.arc 2]
  arc_nonneg i := by fin_cases i <;> exact m.arc_nonneg _
  arc_sum := by
    rw [Fin.sum_univ_four]
    change m.arc 0 + m.arc 1 + m.arc 3 + m.arc 2 = 2 * π
    linarith [show m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π by
      simpa [Fin.sum_univ_four] using m.arc_sum]
  at_most_one_zero i j hij hi := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact m.at_most_one_zero _ _ (by decide) hi

@[simp] theorem recut02_arc_zero (m : MarkedTriangle) : m.recut02.arc 0 = m.arc 0 := by rfl
@[simp] theorem recut02_arc_one (m : MarkedTriangle) : m.recut02.arc 1 = m.arc 1 := by rfl
@[simp] theorem recut02_arc_two (m : MarkedTriangle) : m.recut02.arc 2 = m.arc 3 := by rfl
@[simp] theorem recut02_arc_three (m : MarkedTriangle) : m.recut02.arc 3 = m.arc 2 := by rfl

/-- Recut `m : MarkedTriangle` along diagonal `1–3` by swapping `(a₀, a₃)`. -/
noncomputable def recut13 (m : MarkedTriangle) : MarkedTriangle where
  arc := ![m.arc 3, m.arc 1, m.arc 2, m.arc 0]
  arc_nonneg i := by fin_cases i <;> exact m.arc_nonneg _
  arc_sum := by
    rw [Fin.sum_univ_four]
    change m.arc 3 + m.arc 1 + m.arc 2 + m.arc 0 = 2 * π
    linarith [show m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π by
      simpa [Fin.sum_univ_four] using m.arc_sum]
  at_most_one_zero i j hij hi := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact m.at_most_one_zero _ _ (by decide) hi

@[simp] theorem recut13_arc_zero (m : MarkedTriangle) : m.recut13.arc 0 = m.arc 3 := by rfl
@[simp] theorem recut13_arc_one (m : MarkedTriangle) : m.recut13.arc 1 = m.arc 1 := by rfl
@[simp] theorem recut13_arc_two (m : MarkedTriangle) : m.recut13.arc 2 = m.arc 2 := by rfl
@[simp] theorem recut13_arc_three (m : MarkedTriangle) : m.recut13.arc 3 = m.arc 0 := by rfl

theorem ofCoords_recut02 (c : CyclicQuadCoords) :
    ofCoords c.recut02 = (ofCoords c).recut02 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [ofCoords_arc, CyclicQuadCoords.recut02_arc_zero, recut02_arc_zero, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut02_arc_one, recut02_arc_one, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut02_arc_two, recut02_arc_two, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut02_arc_three, recut02_arc_three, ofCoords_arc]

theorem ofCoords_recut13 (c : CyclicQuadCoords) :
    ofCoords c.recut13 = (ofCoords c).recut13 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [ofCoords_arc, CyclicQuadCoords.recut13_arc_zero, recut13_arc_zero, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut13_arc_one, recut13_arc_one, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut13_arc_two, recut13_arc_two, ofCoords_arc]
  · rw [ofCoords_arc, CyclicQuadCoords.recut13_arc_three, recut13_arc_three, ofCoords_arc]

end MarkedTriangle

/-- Morphing equivalence on `MarkedTriangle`: shifting arcs by `(t, -t, t, -t)`. -/
def AreMarkedMorphs (m m' : MarkedTriangle) : Prop :=
  ∃ t : ℝ, m'.arc 0 = m.arc 0 + t ∧ m'.arc 1 = m.arc 1 - t ∧
    m'.arc 2 = m.arc 2 + t ∧ m'.arc 3 = m.arc 3 - t

theorem areMarkedMorphs_def (m m' : MarkedTriangle) :
    AreMarkedMorphs m m' ↔
      ∃ t : ℝ, m'.arc 0 = m.arc 0 + t ∧ m'.arc 1 = m.arc 1 - t ∧
        m'.arc 2 = m.arc 2 + t ∧ m'.arc 3 = m.arc 3 - t :=
  Iff.rfl

theorem AreMarkedMorphs.refl (m : MarkedTriangle) : AreMarkedMorphs m m :=
  ⟨0, by simp⟩

theorem AreMarkedMorphs.symm {m m' : MarkedTriangle} (h : AreMarkedMorphs m m') :
    AreMarkedMorphs m' m := by
  obtain ⟨t, h0, h1, h2, h3⟩ := h
  exact ⟨-t, by linarith, by linarith, by linarith, by linarith⟩

theorem AreMarkedMorphs.trans {m₁ m₂ m₃ : MarkedTriangle}
    (h12 : AreMarkedMorphs m₁ m₂) (h23 : AreMarkedMorphs m₂ m₃) :
    AreMarkedMorphs m₁ m₃ := by
  obtain ⟨t₁, a0, a1, a2, a3⟩ := h12
  obtain ⟨t₂, b0, b1, b2, b3⟩ := h23
  exact ⟨t₁ + t₂, by linarith, by linarith, by linarith, by linarith⟩

/-- Reachability relation on `MarkedTriangle` generated by marked morphs and diagonal recuts. -/
inductive MarkedReachable : MarkedTriangle → MarkedTriangle → Prop
  | refl (m : MarkedTriangle) : MarkedReachable m m
  | morph {m m' : MarkedTriangle} : AreMarkedMorphs m m' → MarkedReachable m m'
  | recut02 (m : MarkedTriangle) : MarkedReachable m m.recut02
  | recut13 (m : MarkedTriangle) : MarkedReachable m m.recut13
  | trans {m₁ m₂ m₃ : MarkedTriangle} :
      MarkedReachable m₁ m₂ → MarkedReachable m₂ m₃ → MarkedReachable m₁ m₃

private noncomputable def markedRatioFun (a : Fin 4 → ℝ) : ℝ :=
  let a2 := (2⁻¹ * ((Real.cos (a 0 + a 1) - 1) *
    (Real.sin (a 0 + a 1 + a 2) - Real.sin (a 0)) -
    Real.sin (a 0 + a 1) * (Real.cos (a 0 + a 1 + a 2) - Real.cos (a 0)))) ^ 2
  let e0 := 2 * Real.sin (a 0 / 2)
  let e1 := 2 * Real.sin (a 1 / 2)
  let e2 := 2 * Real.sin (a 2 / 2)
  let e3 := 2 * Real.sin (a 3 / 2)
  let s := (e0 + e1 + e2 + e3) / 2
  a2 / ((s - e0) * (s - e1) * (s - e2) * (s - e3))

private lemma brahmaguptaRatio_eq_markedRatioFun (m : MarkedTriangle) :
    brahmaguptaRatio m.toPolygon = markedRatioFun m.arc := by
  rw [brahmaguptaRatio_def, Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply,
    brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def, Polygon.perimeter_def,
    Fin.sum_univ_four]
  simp only [MarkedTriangle.toPolygon_apply, vsub_eq_sub, PiLp.sub_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, MarkedTriangle.vertexAngle_zero,
    MarkedTriangle.vertexAngle_one, MarkedTriangle.vertexAngle_two,
    MarkedTriangle.vertexAngle_three, Real.cos_zero, Real.sin_zero, sub_zero,
    MarkedTriangle.edgeLength_toPolygon, markedRatioFun]
  ring

private lemma continuousAt_markedRatioFun_pert (m : MarkedTriangle) (b : Fin 4 → ℝ) :
    ContinuousAt (fun t : ℝ ↦ markedRatioFun fun i ↦ m.arc i + t * b i) 0 := by
  have hB0 : brahmaguptaB2 m.toPolygon ≠ 0 := ne_of_gt m.brahmaguptaB2_toPolygon_pos
  have hB0' : let e := fun i : Fin 4 ↦ 2 * Real.sin (m.arc i / 2)
      let s := (e 0 + e 1 + e 2 + e 3) / 2
      (s - e 0) * (s - e 1) * (s - e 2) * (s - e 3) ≠ 0 := by
    rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four] at hB0
    simp only [MarkedTriangle.edgeLength_toPolygon] at hB0
    dsimp only
    intro hz
    apply hB0
    rw [← hz]
    ring
  have hfA : Continuous fun t : ℝ ↦
      (2⁻¹ * ((Real.cos ((m.arc 0 + t * b 0) + (m.arc 1 + t * b 1)) - 1) *
        (Real.sin ((m.arc 0 + t * b 0) + (m.arc 1 + t * b 1) + (m.arc 2 + t * b 2)) -
          Real.sin (m.arc 0 + t * b 0)) -
        Real.sin ((m.arc 0 + t * b 0) + (m.arc 1 + t * b 1)) *
        (Real.cos ((m.arc 0 + t * b 0) + (m.arc 1 + t * b 1) + (m.arc 2 + t * b 2)) -
          Real.cos (m.arc 0 + t * b 0)))) ^ 2 := by fun_prop
  have hfB : Continuous fun t : ℝ ↦
      let e := fun i : Fin 4 ↦ 2 * Real.sin ((m.arc i + t * b i) / 2)
      let s := (e 0 + e 1 + e 2 + e 3) / 2
      (s - e 0) * (s - e 1) * (s - e 2) * (s - e 3) := by fun_prop
  refine hfA.continuousAt.div hfB.continuousAt ?_
  simpa only [zero_mul, add_zero] using hB0'

private lemma eventually_pert_pos (m : MarkedTriangle) (b : Fin 4 → ℝ)
    (hb : ∀ i : Fin 4, m.arc i = 0 → 0 < b i) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ i : Fin 4, 0 < m.arc i + t * b i := by
  have h_each : ∀ i : Fin 4, ∃ δᵢ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δᵢ, 0 < m.arc i + t * b i := by
    intro i
    rcases lt_or_eq_of_le (m.arc_nonneg i) with hi | hi0
    · by_cases hbi : 0 ≤ b i
      · exact ⟨1, one_pos, fun t ⟨ht0, _⟩ ↦
          add_pos_of_pos_of_nonneg hi (mul_nonneg (le_of_lt ht0) hbi)⟩
      · have hbi_neg : b i < 0 := lt_of_not_ge hbi
        refine ⟨m.arc i / (-b i), div_pos hi (neg_pos.mpr hbi_neg), fun t ⟨_, ht1⟩ ↦ ?_⟩
        have hlt : t * (-b i) < m.arc i := (lt_div_iff₀ (neg_pos.mpr hbi_neg)).mp ht1
        linarith
    · refine ⟨1, one_pos, fun t ⟨ht0, _⟩ ↦ ?_⟩
      rw [← hi0, zero_add]
      exact mul_pos ht0 (hb i hi0.symm)
  obtain ⟨d0, hd0, h0⟩ := h_each 0
  obtain ⟨d1, hd1, h1⟩ := h_each 1
  obtain ⟨d2, hd2, h2⟩ := h_each 2
  obtain ⟨d3, hd3, h3⟩ := h_each 3
  refine ⟨min (min d0 d1) (min d2 d3), lt_min (lt_min hd0 hd1) (lt_min hd2 hd3), fun t ht i ↦ ?_⟩
  fin_cases i
  · exact h0 t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  · exact h1 t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  · exact h2 t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  · exact h3 t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩

private lemma pert_vec_of_card_le_two (Z : Finset (Fin 4)) (hZle : Z.card ≤ 2) :
    ∃ b : Fin 4 → ℝ, (∑ i : Fin 4, b i = 0) ∧ (∀ i ∈ Z, 0 < b i) := by
  have hZc_card : (Finset.univ \ Z).card = 4 - Z.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hZc_pos : (0 : ℝ) < ((Finset.univ \ Z).card : ℝ) := by
    rw [hZc_card]; exact_mod_cast (by omega : 0 < 4 - Z.card)
  let b : Fin 4 → ℝ := fun i ↦
    if i ∈ Z then 1 else -((Z.card : ℝ) / ((Finset.univ \ Z).card : ℝ))
  refine ⟨b, ?_, fun i hi ↦ by simp [b, hi]⟩
  have hsplit := Finset.sum_sdiff (Finset.subset_univ Z) (f := b)
  have h1 : ∑ i ∈ Z, b i = (Z.card : ℝ) := by
    have hdisj : ∀ i ∈ Z, b i = 1 := fun i hi ↦ by simp [b, hi]
    rw [Finset.sum_congr rfl hdisj, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ i ∈ Finset.univ \ Z, b i = -(Z.card : ℝ) := by
    have hdisj : ∀ i ∈ Finset.univ \ Z,
        b i = -((Z.card : ℝ) / ((Finset.univ \ Z).card : ℝ)) := fun i hi ↦ by
      have hi' : i ∉ Z := (Finset.mem_sdiff.mp hi).2
      simp [b, hi']
    rw [Finset.sum_congr rfl hdisj, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hZc_pos]
  linarith [hsplit, h1, h2]

private lemma card_zero_arcs_le_one (m : MarkedTriangle) :
    (Finset.univ.filter fun i : Fin 4 ↦ m.arc i = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  have hpos := m.at_most_one_zero a b hab (Finset.mem_filter.mp ha).2
  linarith [(Finset.mem_filter.mp hb).2]

/-- `MarkedTriangle.recut02` preserves `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_recut02 (m : MarkedTriangle) :
    brahmaguptaRatio m.recut02.toPolygon = brahmaguptaRatio m.toPolygon := by
  let Z : Finset (Fin 4) := Finset.univ.filter (fun i ↦ m.arc i = 0)
  by_cases hZ : Z.card = 0
  · have hpos : ∀ i : Fin 4, 0 < m.arc i := fun i ↦ by
      by_contra hle
      have h0 : m.arc i = 0 := le_antisymm (not_lt.mp hle) (m.arc_nonneg i)
      have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      exact Finset.card_ne_zero.mpr ⟨i, hmem⟩ hZ
    let c := m.toCoords hpos
    have hm1 : m.toPolygon = c.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c, MarkedTriangle.ofCoords_toCoords m hpos]
    have hm2 : m.recut02.toPolygon = c.recut02.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c.recut02, MarkedTriangle.ofCoords_recut02,
        MarkedTriangle.ofCoords_toCoords m hpos]
    rw [hm1, hm2]
    exact (brahmaguptaRatio_eq_of_morphRecutReachable
      (morphRecutReachable_of_coordsReachable (CoordsReachable.recut02 c))).symm
  · obtain ⟨b, hb_sum, hb_Z⟩ :=
      pert_vec_of_card_le_two Z (le_trans (card_zero_arcs_le_one m) (by omega))
    have hb_pos : ∀ i : Fin 4, m.arc i = 0 → 0 < b i := fun i hi ↦
      hb_Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨δ, hδ, hpert⟩ := eventually_pert_pos m b hb_pos
    let b' : Fin 4 → ℝ := ![b 0, b 1, b 3, b 2]
    have hpert_eq : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        markedRatioFun (fun i ↦ m.recut02.arc i + t * b' i) =
          markedRatioFun (fun i ↦ m.arc i + t * b i) := by
      intro t ht
      have hsum_c : ∑ i : Fin 4, (m.arc i + t * b i) = 2 * π := by
        rw [Finset.sum_add_distrib, m.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero, add_zero]
      let c : CyclicQuadCoords := ⟨fun i ↦ m.arc i + t * b i, hpert t ht, hsum_c⟩
      have hrec : c.recut02.arc = fun i ↦ m.recut02.arc i + t * b' i := by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl
        · rw [CyclicQuadCoords.recut02_arc_zero]; rfl
        · rw [CyclicQuadCoords.recut02_arc_one]; rfl
        · rw [CyclicQuadCoords.recut02_arc_two]; rfl
        · rw [CyclicQuadCoords.recut02_arc_three]; rfl
      have hratio : brahmaguptaRatio c.recut02.toPolygon = brahmaguptaRatio c.toPolygon :=
        (brahmaguptaRatio_eq_of_morphRecutReachable
          (morphRecutReachable_of_coordsReachable (CoordsReachable.recut02 c))).symm
      rw [← MarkedTriangle.toPolygon_ofCoords c, ← MarkedTriangle.toPolygon_ofCoords c.recut02,
        brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun,
        MarkedTriangle.ofCoords_arc_fun, MarkedTriangle.ofCoords_arc_fun, hrec] at hratio
      exact hratio
    have hcont1 := continuousAt_markedRatioFun_pert m b
    have hcont2 := continuousAt_markedRatioFun_pert m.recut02 b'
    have hev : (fun t : ℝ ↦ markedRatioFun fun i ↦ m.recut02.arc i + t * b' i) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ markedRatioFun fun i ↦ m.arc i + t * b i) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hpert_eq
    have heq0 :=
      tendsto_nhds_unique (hcont2.continuousWithinAt.congr' hev) hcont1.continuousWithinAt
    rw [brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun]
    simpa only [zero_mul, add_zero] using heq0

/-- `MarkedTriangle.recut13` preserves `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_recut13 (m : MarkedTriangle) :
    brahmaguptaRatio m.recut13.toPolygon = brahmaguptaRatio m.toPolygon := by
  let Z : Finset (Fin 4) := Finset.univ.filter (fun i ↦ m.arc i = 0)
  by_cases hZ : Z.card = 0
  · have hpos : ∀ i : Fin 4, 0 < m.arc i := fun i ↦ by
      by_contra hle
      have h0 : m.arc i = 0 := le_antisymm (not_lt.mp hle) (m.arc_nonneg i)
      have hmem : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      exact Finset.card_ne_zero.mpr ⟨i, hmem⟩ hZ
    let c := m.toCoords hpos
    have hm1 : m.toPolygon = c.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c, MarkedTriangle.ofCoords_toCoords m hpos]
    have hm2 : m.recut13.toPolygon = c.recut13.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c.recut13, MarkedTriangle.ofCoords_recut13,
        MarkedTriangle.ofCoords_toCoords m hpos]
    rw [hm1, hm2]
    exact (brahmaguptaRatio_eq_of_morphRecutReachable
      (morphRecutReachable_of_coordsReachable (CoordsReachable.recut13 c))).symm
  · obtain ⟨b, hb_sum, hb_Z⟩ :=
      pert_vec_of_card_le_two Z (le_trans (card_zero_arcs_le_one m) (by omega))
    have hb_pos : ∀ i : Fin 4, m.arc i = 0 → 0 < b i := fun i hi ↦
      hb_Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨δ, hδ, hpert⟩ := eventually_pert_pos m b hb_pos
    let b' : Fin 4 → ℝ := ![b 3, b 1, b 2, b 0]
    have hpert_eq : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        markedRatioFun (fun i ↦ m.recut13.arc i + t * b' i) =
          markedRatioFun (fun i ↦ m.arc i + t * b i) := by
      intro t ht
      have hsum_c : ∑ i : Fin 4, (m.arc i + t * b i) = 2 * π := by
        rw [Finset.sum_add_distrib, m.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero, add_zero]
      let c : CyclicQuadCoords := ⟨fun i ↦ m.arc i + t * b i, hpert t ht, hsum_c⟩
      have hrec : c.recut13.arc = fun i ↦ m.recut13.arc i + t * b' i := by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl
        · rw [CyclicQuadCoords.recut13_arc_zero]; rfl
        · rw [CyclicQuadCoords.recut13_arc_one]; rfl
        · rw [CyclicQuadCoords.recut13_arc_two]; rfl
        · rw [CyclicQuadCoords.recut13_arc_three]; rfl
      have hratio : brahmaguptaRatio c.recut13.toPolygon = brahmaguptaRatio c.toPolygon :=
        (brahmaguptaRatio_eq_of_morphRecutReachable
          (morphRecutReachable_of_coordsReachable (CoordsReachable.recut13 c))).symm
      rw [← MarkedTriangle.toPolygon_ofCoords c, ← MarkedTriangle.toPolygon_ofCoords c.recut13,
        brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun,
        MarkedTriangle.ofCoords_arc_fun, MarkedTriangle.ofCoords_arc_fun, hrec] at hratio
      exact hratio
    have hcont1 := continuousAt_markedRatioFun_pert m b
    have hcont2 := continuousAt_markedRatioFun_pert m.recut13 b'
    have hev : (fun t : ℝ ↦ markedRatioFun fun i ↦ m.recut13.arc i + t * b' i) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ markedRatioFun fun i ↦ m.arc i + t * b i) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hpert_eq
    have heq0 :=
      tendsto_nhds_unique (hcont2.continuousWithinAt.congr' hev) hcont1.continuousWithinAt
    rw [brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun]
    simpa only [zero_mul, add_zero] using heq0

/-- Morphing preserves `brahmaguptaRatio` on all `MarkedTriangle`s (including boundary triangles
via perturbation from the interior). -/
theorem brahmaguptaRatio_eq_of_areMarkedMorphs {m m' : MarkedTriangle}
    (hm : AreMarkedMorphs m m') :
    brahmaguptaRatio m.toPolygon = brahmaguptaRatio m'.toPolygon := by
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ := hm
  let Z : Finset (Fin 4) := Finset.univ.filter (fun i ↦ m.arc i = 0 ∨ m'.arc i = 0)
  by_cases hZ : Z.card = 0
  · have hpos_all : ∀ i : Fin 4, 0 < m.arc i := fun i ↦ by
      by_contra hle
      have h0 : m.arc i = 0 := le_antisymm (not_lt.mp hle) (m.arc_nonneg i)
      exact Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩⟩ hZ
    have hpos'_all : ∀ i : Fin 4, 0 < m'.arc i := fun i ↦ by
      by_contra hle
      have h0 : m'.arc i = 0 := le_antisymm (not_lt.mp hle) (m'.arc_nonneg i)
      exact Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h0⟩⟩ hZ
    have hpos : m.IsInterior := (MarkedTriangle.isInterior_def m).mpr hpos_all
    have hpos' : m'.IsInterior := (MarkedTriangle.isInterior_def m').mpr hpos'_all
    let c := m.toCoords hpos
    let c' := m'.toCoords hpos'
    have hc0 : 0 < c.arc 0 + t := by
      dsimp only [c]; rw [MarkedTriangle.toCoords_arc, ← ht0]; exact hpos'_all 0
    have hc1 : 0 < c.arc 1 - t := by
      dsimp only [c]; rw [MarkedTriangle.toCoords_arc, ← ht1]; exact hpos'_all 1
    have hc2 : 0 < c.arc 2 + t := by
      dsimp only [c]; rw [MarkedTriangle.toCoords_arc, ← ht2]; exact hpos'_all 2
    have hc3 : 0 < c.arc 3 - t := by
      dsimp only [c]; rw [MarkedTriangle.toCoords_arc, ← ht3]; exact hpos'_all 3
    have hc' : c' = c.morph hc0 hc1 hc2 hc3 := by
      ext i
      dsimp only [c, c']
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · rw [CyclicQuadCoords.morph_arc_zero, MarkedTriangle.toCoords_arc,
          MarkedTriangle.toCoords_arc]
        exact ht0
      · rw [CyclicQuadCoords.morph_arc_one, MarkedTriangle.toCoords_arc,
          MarkedTriangle.toCoords_arc]
        exact ht1
      · rw [CyclicQuadCoords.morph_arc_two, MarkedTriangle.toCoords_arc,
          MarkedTriangle.toCoords_arc]
        exact ht2
      · rw [CyclicQuadCoords.morph_arc_three, MarkedTriangle.toCoords_arc,
          MarkedTriangle.toCoords_arc]
        exact ht3
    have hm1 : m.toPolygon = c.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c, MarkedTriangle.ofCoords_toCoords m hpos]
    have hm2 : m'.toPolygon = c'.toPolygon := by
      rw [← MarkedTriangle.toPolygon_ofCoords c', MarkedTriangle.ofCoords_toCoords m' hpos']
    rw [hm1, hm2, hc']
    exact brahmaguptaRatio_eq_of_morphRecutReachable
      (morphRecutReachable_of_coordsReachable (CoordsReachable.morph _ _ _ _))
  · have hZle : Z.card ≤ 2 := by
      have hsub : Z ⊆ (Finset.univ.filter fun i : Fin 4 ↦ m.arc i = 0) ∪
          (Finset.univ.filter fun i : Fin 4 ↦ m'.arc i = 0) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Z] at hi ⊢
        exact hi
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _)
          (add_le_add (card_zero_arcs_le_one m) (card_zero_arcs_le_one m')))
    obtain ⟨b, hb_sum, hb_Z⟩ := pert_vec_of_card_le_two Z hZle
    have hb_pos : ∀ i : Fin 4, m.arc i = 0 → 0 < b i := fun i hi ↦
      hb_Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩)
    have hb_pos' : ∀ i : Fin 4, m'.arc i = 0 → 0 < b i := fun i hi ↦
      hb_Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩)
    obtain ⟨δ₁, hδ₁, hp₁⟩ := eventually_pert_pos m b hb_pos
    obtain ⟨δ₂, hδ₂, hp₂⟩ := eventually_pert_pos m' b hb_pos'
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hpert_eq : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
        markedRatioFun (fun i ↦ m.arc i + s * b i) =
          markedRatioFun (fun i ↦ m'.arc i + s * b i) := by
      intro s hs
      have hs1 : s ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hs2 : s ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
      have hsum_c : ∑ i : Fin 4, (m.arc i + s * b i) = 2 * π := by
        rw [Finset.sum_add_distrib, m.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero, add_zero]
      let c : CyclicQuadCoords := ⟨fun i ↦ m.arc i + s * b i, hp₁ s hs1, hsum_c⟩
      have h0' : 0 < c.arc 0 + t := by
        change 0 < (m.arc 0 + s * b 0) + t
        rw [show m.arc 0 + s * b 0 + t = (m.arc 0 + t) + s * b 0 by ring, ← ht0]
        exact hp₂ s hs2 0
      have h1' : 0 < c.arc 1 - t := by
        change 0 < (m.arc 1 + s * b 1) - t
        rw [show m.arc 1 + s * b 1 - t = (m.arc 1 - t) + s * b 1 by ring, ← ht1]
        exact hp₂ s hs2 1
      have h2' : 0 < c.arc 2 + t := by
        change 0 < (m.arc 2 + s * b 2) + t
        rw [show m.arc 2 + s * b 2 + t = (m.arc 2 + t) + s * b 2 by ring, ← ht2]
        exact hp₂ s hs2 2
      have h3' : 0 < c.arc 3 - t := by
        change 0 < (m.arc 3 + s * b 3) - t
        rw [show m.arc 3 + s * b 3 - t = (m.arc 3 - t) + s * b 3 by ring, ← ht3]
        exact hp₂ s hs2 3
      let cm := c.morph h0' h1' h2' h3'
      have hcm_arc : cm.arc = fun i ↦ m'.arc i + s * b i := by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl
        · rw [CyclicQuadCoords.morph_arc_zero]
          change (m.arc 0 + s * b 0) + t = m'.arc 0 + s * b 0; linarith
        · rw [CyclicQuadCoords.morph_arc_one]
          change (m.arc 1 + s * b 1) - t = m'.arc 1 + s * b 1; linarith
        · rw [CyclicQuadCoords.morph_arc_two]
          change (m.arc 2 + s * b 2) + t = m'.arc 2 + s * b 2; linarith
        · rw [CyclicQuadCoords.morph_arc_three]
          change (m.arc 3 + s * b 3) - t = m'.arc 3 + s * b 3; linarith
      have hratio : brahmaguptaRatio c.toPolygon = brahmaguptaRatio cm.toPolygon :=
        brahmaguptaRatio_eq_of_morphRecutReachable
          (morphRecutReachable_of_coordsReachable (CoordsReachable.morph h0' h1' h2' h3'))
      rw [← MarkedTriangle.toPolygon_ofCoords c, ← MarkedTriangle.toPolygon_ofCoords cm,
        brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun,
        MarkedTriangle.ofCoords_arc_fun, MarkedTriangle.ofCoords_arc_fun, hcm_arc] at hratio
      exact hratio
    have hcont1 := continuousAt_markedRatioFun_pert m b
    have hcont2 := continuousAt_markedRatioFun_pert m' b
    have hev : (fun s : ℝ ↦ markedRatioFun fun i ↦ m.arc i + s * b i) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ markedRatioFun fun i ↦ m'.arc i + s * b i) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hpert_eq
    have heq0 :=
      tendsto_nhds_unique (hcont1.continuousWithinAt.congr' hev) hcont2.continuousWithinAt
    rw [brahmaguptaRatio_eq_markedRatioFun, brahmaguptaRatio_eq_markedRatioFun]
    simpa only [zero_mul, add_zero] using heq0

/-- Every reachability chain in `MarkedReachable` preserves `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_eq_of_markedReachable {m m' : MarkedTriangle}
    (h : MarkedReachable m m') :
    brahmaguptaRatio m.toPolygon = brahmaguptaRatio m'.toPolygon := by
  induction h with
  | refl _ => rfl
  | morph hm => exact brahmaguptaRatio_eq_of_areMarkedMorphs hm
  | recut02 m => exact brahmaguptaRatio_recut02 m |>.symm
  | recut13 m => exact brahmaguptaRatio_recut13 m |>.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Papers.arxiv_2201_07743
