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

public import Papers.arxiv_2201_07743.MarkedTriangle

/-!
# The Normalized Diagonal Ratio $\phi$, Perpendicular Diagonals, and Angle Maximization

This module develops the geometric control quantities for the marked-triangle algorithm of Richard
Evan Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`,
`brahma.tex` lines 335--344):

* **Diagonal squared-length ratio `phi`**: `φ = (d₁² + d₂²) / D² = sin²((a₀ + a₁) / 2) +
  sin²((a₁ + a₂) / 2)` on unit-circle `MarkedTriangle`s, invariant under morphing (`phi_morph`) and
  strictly positive (`phi_pos`).
* **Perpendicular diagonals (`HasPerpDiagonals`)**: `a₀ + a₂ = π` (equivalently `a₁ + a₃ = π`, or
  orthogonal diagonal chords `⟪P 2 - P 0, P 3 - P 1⟫ = 0`), on which `φ = 1 + sin a₀ * sin a₁`.
* **Angle-maximizing morph (`morphMaxDiagAngle`)**: morphs `m` within its family to maximize
  `sin ((arc 0 + arc 2) / 2)`, producing either a perpendicular-diagonal configuration (`1 < φ` when
  interior) or a boundary triangle (`φ ≤ 1`).

## Main declarations

* `Papers.arxiv_2201_07743.phi`: normalized squared-diagonal sum `(d₁² + d₂²) / D²`.
* `Papers.arxiv_2201_07743.HasPerpDiagonals`: orthogonal diagonal chords condition.
* `Papers.arxiv_2201_07743.morphMaxDiagAngle`: morph maximizing diagonal intersection angle.
* `Papers.arxiv_2201_07743.one_lt_phi_iff_interior_after_morph`: `1 < φ` iff the maximal-angle
  morph lies in the interior, forcing `HasPerpDiagonals`.
* `Papers.arxiv_2201_07743.morphMaxDiagAngle_recut02_of_hasPerpDiagonals`,
  `Papers.arxiv_2201_07743.morphMaxDiagAngle_recut13_of_hasPerpDiagonals`: exact arc formulas
  after recutting a perpendicular-diagonal quad and re-maximizing diagonal angle.

## Source correspondence

* `brahma.tex` lines 335--344:
  `phi`, `phi_eq_diagSq_div_diamSq`, `phi_morph`, `HasPerpDiagonals`,
  `hasPerpDiagonals_iff_inner_eq_zero`, `phi_of_hasPerpDiagonals`, `morphMaxDiagAngle`,
  `morphMaxDiagAngle_maximizes_sin`, `phi_le_one_of_not_interior_after_morph`,
  `one_lt_phi_iff_interior_after_morph`, `hasPerpDiagonals_of_one_lt_phi_after_morph`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2201_07743

/-- The normalized squared-diagonal sum `φ = (d₁² + d₂²) / D²` (`brahma.tex` lines 338--340),
evaluated on the unit circle (`D = 2`) as `sin²((a₀ + a₁) / 2) + sin²((a₁ + a₂) / 2)`. -/
noncomputable def phi (m : MarkedTriangle) : ℝ :=
  Real.sin ((m.arc 0 + m.arc 1) / 2) ^ 2 + Real.sin ((m.arc 1 + m.arc 2) / 2) ^ 2

theorem phi_def (m : MarkedTriangle) :
    phi m = Real.sin ((m.arc 0 + m.arc 1) / 2) ^ 2 + Real.sin ((m.arc 1 + m.arc 2) / 2) ^ 2 := by
  rfl

@[simp] theorem phi_square : phi MarkedTriangle.square = 2 := by
  rw [phi_def, MarkedTriangle.square_arc, MarkedTriangle.square_arc, MarkedTriangle.square_arc]
  have hpi : (π / 2 + π / 2) / 2 = π / 2 := by ring
  rw [hpi, Real.sin_pi_div_two]
  norm_num

/-- Geometric realization of `phi m = (d₁² + d₂²) / D²` for unit-circle diameter `D = 2`. -/
theorem phi_eq_diagSq_div_diamSq (m : MarkedTriangle) :
    phi m = (dist (m.toPolygon 0) (m.toPolygon 2) ^ 2 +
      dist (m.toPolygon 1) (m.toPolygon 3) ^ 2) / 2 ^ 2 := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  have h01_lo : 0 ≤ m.arc 0 + m.arc 1 := add_nonneg (m.arc_nonneg 0) (m.arc_nonneg 1)
  have h01_hi : m.arc 0 + m.arc 1 ≤ 2 * π := by
    linarith [m.arc_nonneg 2, m.arc_nonneg 3]
  have h12_lo : 0 ≤ m.arc 1 + m.arc 2 := add_nonneg (m.arc_nonneg 1) (m.arc_nonneg 2)
  have h12_hi : m.arc 1 + m.arc 2 ≤ 2 * π := by
    linarith [m.arc_nonneg 0, m.arc_nonneg 3]
  have hd1 : dist (m.toPolygon 0) (m.toPolygon 2) = 2 * Real.sin ((m.arc 0 + m.arc 1) / 2) := by
    simp only [MarkedTriangle.toPolygon_apply, MarkedTriangle.vertexAngle_zero,
      MarkedTriangle.vertexAngle_two]
    rw [MarkedTriangle.dist_unitVec_eq_two_sin (by linarith) (by linarith), sub_zero]
  have hd2 : dist (m.toPolygon 1) (m.toPolygon 3) = 2 * Real.sin ((m.arc 1 + m.arc 2) / 2) := by
    simp only [MarkedTriangle.toPolygon_apply, MarkedTriangle.vertexAngle_one,
      MarkedTriangle.vertexAngle_three]
    rw [MarkedTriangle.dist_unitVec_eq_two_sin (by linarith) (by linarith)]
    congr 2; ring
  rw [phi_def, hd1, hd2]
  ring

theorem phi_pos (m : MarkedTriangle) : 0 < phi m := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  have h01_pos : 0 < m.arc 0 + m.arc 1 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 0) with h | h0
    · linarith [m.arc_nonneg 1]
    · linarith [m.at_most_one_zero 0 1 (by decide) h0.symm]
  have h23_pos : 0 < m.arc 2 + m.arc 3 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 2) with h | h0
    · linarith [m.arc_nonneg 3]
    · linarith [m.at_most_one_zero 2 3 (by decide) h0.symm]
  have hs_pos : 0 < Real.sin ((m.arc 0 + m.arc 1) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [phi_def]
  positivity

/-- Morphing keeps both diagonal chord arcs fixed and hence leaves `phi` invariant. -/
theorem phi_morph {m m' : MarkedTriangle} (hm : AreMarkedMorphs m m') :
    phi m' = phi m := by
  rw [areMarkedMorphs_def] at hm
  obtain ⟨t, h0, h1, h2, _⟩ := hm
  rw [phi_def, phi_def, h0, h1, h2]
  congr 2 <;> ring_nf

/-- Perpendicular-diagonals condition `a₀ + a₂ = π` (equivalently `a₁ + a₃ = π`). -/
def HasPerpDiagonals (m : MarkedTriangle) : Prop :=
  m.arc 0 + m.arc 2 = π

theorem hasPerpDiagonals_def (m : MarkedTriangle) :
    HasPerpDiagonals m ↔ m.arc 0 + m.arc 2 = π := by
  exact Iff.rfl

theorem HasPerpDiagonals.arc_one_add_three {m : MarkedTriangle} (h : HasPerpDiagonals m) :
    m.arc 1 + m.arc 3 = π := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  rw [hasPerpDiagonals_def] at h
  linarith

theorem hasPerpDiagonals_iff_inner_eq_zero (m : MarkedTriangle) :
    HasPerpDiagonals m ↔ ⟪m.toPolygon 2 - m.toPolygon 0, m.toPolygon 3 - m.toPolygon 1⟫ = 0 := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  have h01_pos : 0 < m.arc 0 + m.arc 1 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 0) with h | h0
    · linarith [m.arc_nonneg 1]
    · linarith [m.at_most_one_zero 0 1 (by decide) h0.symm]
  have h23_pos : 0 < m.arc 2 + m.arc 3 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 2) with h | h0
    · linarith [m.arc_nonneg 3]
    · linarith [m.at_most_one_zero 2 3 (by decide) h0.symm]
  have h12_pos : 0 < m.arc 1 + m.arc 2 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 1) with h | h0
    · linarith [m.arc_nonneg 2]
    · linarith [m.at_most_one_zero 1 2 (by decide) h0.symm]
  have h30_pos : 0 < m.arc 3 + m.arc 0 := by
    rcases lt_or_eq_of_le (m.arc_nonneg 3) with h | h0
    · linarith [m.arc_nonneg 0]
    · linarith [m.at_most_one_zero 3 0 (by decide) h0.symm]
  have hs01 : 0 < Real.sin ((m.arc 0 + m.arc 1) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs12 : 0 < Real.sin ((m.arc 1 + m.arc 2) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hinn : ⟪m.toPolygon 2 - m.toPolygon 0, m.toPolygon 3 - m.toPolygon 1⟫ =
      4 * Real.sin ((m.arc 0 + m.arc 1) / 2) * Real.sin ((m.arc 1 + m.arc 2) / 2) *
        Real.cos ((m.arc 0 + m.arc 2) / 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, MarkedTriangle.toPolygon_apply, MarkedTriangle.vertexAngle_zero,
      MarkedTriangle.vertexAngle_one, MarkedTriangle.vertexAngle_two,
      MarkedTriangle.vertexAngle_three, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, RCLike.inner_apply, conj_trivial]
    set a0 := m.arc 0
    set a1 := m.arc 1
    set a2 := m.arc 2
    have hc1 : Real.cos (a0 + a1) - 1 = -2 * Real.sin ((a0 + a1) / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * ((a0 + a1) / 2) = a0 + a1 by ring]; ring
    have hs1 : Real.sin (a0 + a1) = 2 * Real.sin ((a0 + a1) / 2) * Real.cos ((a0 + a1) / 2) := by
      simpa [show 2 * ((a0 + a1) / 2) = a0 + a1 by ring] using Real.sin_two_mul ((a0 + a1) / 2)
    have hc2 : Real.cos (a0 + a1 + a2) - Real.cos a0 =
        -2 * Real.sin ((2 * a0 + a1 + a2) / 2) * Real.sin ((a1 + a2) / 2) := by
      simpa [show (a0 + a1 + a2 + a0) / 2 = (2 * a0 + a1 + a2) / 2 by ring,
        show (a0 + a1 + a2 - a0) / 2 = (a1 + a2) / 2 by ring] using
        Real.cos_sub_cos (a0 + a1 + a2) a0
    have hs2 : Real.sin (a0 + a1 + a2) - Real.sin a0 =
        2 * Real.sin ((a1 + a2) / 2) * Real.cos ((2 * a0 + a1 + a2) / 2) := by
      simpa [show (a0 + a1 + a2 - a0) / 2 = (a1 + a2) / 2 by ring,
        show (a0 + a1 + a2 + a0) / 2 = (2 * a0 + a1 + a2) / 2 by ring] using
        Real.sin_sub_sin (a0 + a1 + a2) a0
    have hcos_id : Real.sin ((a0 + a1) / 2) * Real.sin ((2 * a0 + a1 + a2) / 2) +
        Real.cos ((a0 + a1) / 2) * Real.cos ((2 * a0 + a1 + a2) / 2) =
        Real.cos ((a0 + a2) / 2) := by
      rw [show (a0 + a2) / 2 = (2 * a0 + a1 + a2) / 2 - (a0 + a1) / 2 by ring, Real.cos_sub]
      ring
    rw [hc1, hs1, hc2, hs2, ← hcos_id]
    ring
  rw [hinn, hasPerpDiagonals_def]
  have hfac_pos : 0 < 4 * Real.sin ((m.arc 0 + m.arc 1) / 2) * Real.sin ((m.arc 1 + m.arc 2) / 2) :=
    by positivity
  rw [mul_eq_zero]
  constructor
  · intro h
    right
    rw [h, Real.cos_pi_div_two]
  · intro h
    rcases h with h0 | hcos
    · exact absurd h0 (ne_of_gt hfac_pos)
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
      have hk_gt : (-1 : ℝ) < 2 * (k : ℝ) + 1 := by
        have hlo : (0 : ℝ) ≤ (m.arc 0 + m.arc 2) / 2 := by
          linarith [m.arc_nonneg 0, m.arc_nonneg 2]
        nlinarith [Real.pi_pos]
      have hk_lt : 2 * (k : ℝ) + 1 < 3 := by
        have hhi : (m.arc 0 + m.arc 2) / 2 ≤ π := by linarith [m.arc_nonneg 1, m.arc_nonneg 3]
        nlinarith [Real.pi_pos]
      have hki1 : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast hk_gt
      have hki2 : 2 * k + 1 < 3 := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      subst hk0
      linarith

/-- On any perpendicular-diagonal marked triangle (`a₀ + a₂ = π`), `φ = 1 + sin a₀ * sin a₁`. -/
theorem phi_of_hasPerpDiagonals {m : MarkedTriangle} (h : HasPerpDiagonals m) :
    phi m = 1 + Real.sin (m.arc 0) * Real.sin (m.arc 1) := by
  rw [hasPerpDiagonals_def] at h
  have hcos_sq :
      Real.cos ((m.arc 0 - m.arc 1) / 2) ^ 2 = (1 + Real.cos (m.arc 0 - m.arc 1)) / 2 := by
    have hsin := Real.sin_sq_eq_half_sub ((m.arc 0 - m.arc 1) / 2)
    rw [show 2 * ((m.arc 0 - m.arc 1) / 2) = m.arc 0 - m.arc 1 by ring] at hsin
    linarith [Real.sin_sq_add_cos_sq ((m.arc 0 - m.arc 1) / 2)]
  rw [phi_def, show (m.arc 1 + m.arc 2) / 2 = π / 2 - (m.arc 0 - m.arc 1) / 2 by linarith,
    Real.sin_pi_div_two_sub, Real.sin_sq_eq_half_sub, hcos_sq,
    show 2 * ((m.arc 0 + m.arc 1) / 2) = m.arc 0 + m.arc 1 by ring, Real.cos_add, Real.cos_sub]
  ring

theorem one_lt_phi_of_hasPerpDiagonals_of_interior {m : MarkedTriangle}
    (h : HasPerpDiagonals m) (hi : m.IsInterior) : 1 < phi m := by
  rw [MarkedTriangle.isInterior_def] at hi
  rw [phi_of_hasPerpDiagonals h]
  have h13 := h.arc_one_add_three
  rw [hasPerpDiagonals_def] at h
  have hs0 : 0 < Real.sin (m.arc 0) :=
    Real.sin_pos_of_pos_of_lt_pi (hi 0) (by linarith [hi 2])
  have hs1 : 0 < Real.sin (m.arc 1) :=
    Real.sin_pos_of_pos_of_lt_pi (hi 1) (by linarith [hi 3])
  linarith [mul_pos hs0 hs1]

theorem phi_eq_one_of_hasPerpDiagonals_of_not_interior {m : MarkedTriangle}
    (h : HasPerpDiagonals m) (hni : ¬m.IsInterior) : phi m = 1 := by
  rw [phi_of_hasPerpDiagonals h]
  simp only [MarkedTriangle.isInterior_def, not_forall, not_lt] at hni
  obtain ⟨k, hk⟩ := hni
  have hk0 : m.arc k = 0 := le_antisymm hk (m.arc_nonneg k)
  have h13 := h.arc_one_add_three
  rw [hasPerpDiagonals_def] at h
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl
  · simp [hk0]
  · simp [hk0]
  · have ha0 : m.arc 0 = π := by linarith
    simp [ha0]
  · have ha1 : m.arc 1 = π := by linarith
    simp [ha1]

/-- Morph `m` so as to maximize the intersection angle between its diagonals (`brahma.tex`
lines 335--336). -/
noncomputable def morphMaxDiagAngle (m : MarkedTriangle) : MarkedTriangle :=
  let t : ℝ :=
    if m.arc 0 + m.arc 2 ≤ π then
      min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
    else
      -min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
  { arc := ![m.arc 0 + t, m.arc 1 - t, m.arc 2 + t, m.arc 3 - t]
    arc_nonneg := fun i ↦ by
      have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      dsimp only [t]
      split_ifs with hle
      · set u := min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
        have h0 := m.arc_nonneg 0; have h2 := m.arc_nonneg 2
        have ht0 : 0 ≤ u := le_min (le_min (m.arc_nonneg 1) (m.arc_nonneg 3)) (by linarith)
        have ht1 : u ≤ m.arc 1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have ht3 : u ≤ m.arc 3 := le_trans (min_le_left _ _) (min_le_right _ _)
        rcases hii with rfl | rfl | rfl | rfl
        · exact (by linarith : 0 ≤ m.arc 0 + u)
        · exact (by linarith : 0 ≤ m.arc 1 - u)
        · exact (by linarith : 0 ≤ m.arc 2 + u)
        · exact (by linarith : 0 ≤ m.arc 3 - u)
      · set s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
        have hgt : π < m.arc 0 + m.arc 2 := lt_of_not_ge hle
        have h1 := m.arc_nonneg 1; have h3 := m.arc_nonneg 3
        have hs0 : 0 ≤ s := le_min (le_min (m.arc_nonneg 0) (m.arc_nonneg 2)) (by linarith)
        have hs0' : s ≤ m.arc 0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hs2' : s ≤ m.arc 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        rcases hii with rfl | rfl | rfl | rfl
        · exact (by linarith : 0 ≤ m.arc 0 + -s)
        · exact (by linarith : 0 ≤ m.arc 1 - -s)
        · exact (by linarith : 0 ≤ m.arc 2 + -s)
        · exact (by linarith : 0 ≤ m.arc 3 - -s)
    arc_sum := by
      rw [Fin.sum_univ_four]
      change (m.arc 0 + t) + (m.arc 1 - t) + (m.arc 2 + t) + (m.arc 3 - t) = 2 * π
      linarith [show m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π by
        simpa [Fin.sum_univ_four] using m.arc_sum]
    at_most_one_zero := fun i j hij hi ↦ by
      have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
        simpa [Fin.sum_univ_four] using m.arc_sum
      dsimp only [t] at hi ⊢
      split_ifs at hi ⊢ with hle
      · set u := min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
        have hu0 : 0 ≤ u := le_min (le_min (m.arc_nonneg 1) (m.arc_nonneg 3)) (by linarith)
        have hu1 : u ≤ m.arc 1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hu3 : u ≤ m.arc 3 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hu_pi : u ≤ (π - (m.arc 0 + m.arc 2)) / 2 := min_le_right _ _
        rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
        · simp only [← hu_zero, add_zero, sub_zero] at hi ⊢
          fin_cases i <;> fin_cases j <;>
            first
            | exact absurd rfl hij
            | exact m.at_most_one_zero _ _ (by decide) hi
        · have hn0 : 0 < m.arc 0 + u := by linarith [m.arc_nonneg 0]
          have hn2 : 0 < m.arc 2 + u := by linarith [m.arc_nonneg 2]
          have hnot13 : ¬(m.arc 1 - u = 0 ∧ m.arc 3 - u = 0) := by
            rintro ⟨h1z, h3z⟩
            linarith [m.arc_nonneg 0, m.arc_nonneg 2, Real.pi_pos]
          fin_cases i <;> fin_cases j <;> dsimp only at hi ⊢ <;>
            first
            | exact absurd rfl hij
            | exact absurd hi (ne_of_gt hn0)
            | exact absurd hi (ne_of_gt hn2)
            | exact hn0
            | exact hn2
            | exact lt_of_le_of_ne (sub_nonneg.mpr hu1) fun hz ↦ hnot13 ⟨hz.symm, hi⟩
            | exact lt_of_le_of_ne (sub_nonneg.mpr hu3) fun hz ↦ hnot13 ⟨hi, hz.symm⟩
      · have hgt : π < m.arc 0 + m.arc 2 := lt_of_not_ge hle
        set s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
        have hs0 : 0 ≤ s := le_min (le_min (m.arc_nonneg 0) (m.arc_nonneg 2)) (by linarith)
        have hs0' : s ≤ m.arc 0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hs2' : s ≤ m.arc 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hs_pi : s ≤ ((m.arc 0 + m.arc 2) - π) / 2 := min_le_right _ _
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · simp only [← hs_zero, neg_zero, add_zero, sub_zero] at hi ⊢
          fin_cases i <;> fin_cases j <;>
            first
            | exact absurd rfl hij
            | exact m.at_most_one_zero _ _ (by decide) hi
        · have hn1 : 0 < m.arc 1 - (-s) := by linarith [m.arc_nonneg 1]
          have hn3 : 0 < m.arc 3 - (-s) := by linarith [m.arc_nonneg 3]
          have hs0'' : 0 ≤ m.arc 0 + -s := by linarith
          have hs2'' : 0 ≤ m.arc 2 + -s := by linarith
          have hnot02 : ¬(m.arc 0 + -s = 0 ∧ m.arc 2 + -s = 0) := by
            rintro ⟨h0z, h2z⟩
            linarith [Real.pi_pos]
          fin_cases i <;> fin_cases j <;> dsimp only at hi ⊢ <;>
            first
            | exact absurd rfl hij
            | exact absurd hi (ne_of_gt hn1)
            | exact absurd hi (ne_of_gt hn3)
            | exact hn1
            | exact hn3
            | exact lt_of_le_of_ne hs0'' fun hz ↦ hnot02 ⟨hz.symm, hi⟩
            | exact lt_of_le_of_ne hs2'' fun hz ↦ hnot02 ⟨hi, hz.symm⟩ }

theorem morphMaxDiagAngle_arc_of_le {m : MarkedTriangle} (hle : m.arc 0 + m.arc 2 ≤ π) :
    let t := min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
    (morphMaxDiagAngle m).arc 0 = m.arc 0 + t ∧
      (morphMaxDiagAngle m).arc 1 = m.arc 1 - t ∧
      (morphMaxDiagAngle m).arc 2 = m.arc 2 + t ∧
      (morphMaxDiagAngle m).arc 3 = m.arc 3 - t := by
  dsimp only [morphMaxDiagAngle]
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd hle h

theorem morphMaxDiagAngle_arc_of_gt {m : MarkedTriangle} (hgt : π < m.arc 0 + m.arc 2) :
    let s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
    (morphMaxDiagAngle m).arc 0 = m.arc 0 - s ∧
      (morphMaxDiagAngle m).arc 1 = m.arc 1 + s ∧
      (morphMaxDiagAngle m).arc 2 = m.arc 2 - s ∧
      (morphMaxDiagAngle m).arc 3 = m.arc 3 + s := by
  set s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
  dsimp only [morphMaxDiagAngle]
  split_ifs with hle
  · exact absurd hle (not_le.mpr hgt)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change m.arc 0 + -s = m.arc 0 - s; ring
    · change m.arc 1 - -s = m.arc 1 + s; ring
    · change m.arc 2 + -s = m.arc 2 - s; ring
    · change m.arc 3 - -s = m.arc 3 + s; ring

theorem areMarkedMorphs_morphMaxDiagAngle (m : MarkedTriangle) :
    AreMarkedMorphs m (morphMaxDiagAngle m) := by
  rw [areMarkedMorphs_def]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

@[simp] theorem phi_morphMaxDiagAngle (m : MarkedTriangle) :
    phi (morphMaxDiagAngle m) = phi m :=
  phi_morph (areMarkedMorphs_morphMaxDiagAngle m)

/-- `morphMaxDiagAngle m` maximizes the diagonal-angle sine `sin ((arc 0 + arc 2) / 2)` among all
morphs of `m`. -/
theorem morphMaxDiagAngle_maximizes_sin (m : MarkedTriangle) {m' : MarkedTriangle}
    (hm : AreMarkedMorphs m m') :
    Real.sin ((m'.arc 0 + m'.arc 2) / 2) ≤
      Real.sin (((morphMaxDiagAngle m).arc 0 + (morphMaxDiagAngle m).arc 2) / 2) := by
  have hm'' : AreMarkedMorphs (morphMaxDiagAngle m) m' :=
    (areMarkedMorphs_morphMaxDiagAngle m).symm.trans hm
  rw [areMarkedMorphs_def] at hm''
  obtain ⟨t', h0', h1', h2', h3'⟩ := hm''
  have hlo : 0 ≤ (m'.arc 0 + m'.arc 2) / 2 := by linarith [m'.arc_nonneg 0, m'.arc_nonneg 2]
  have hhi : (m'.arc 0 + m'.arc 2) / 2 ≤ π := by
    have hs := m'.arc_sum; rw [Fin.sum_univ_four] at hs; linarith [m'.arc_nonneg 1, m'.arc_nonneg 3]
  rcases le_or_gt (m.arc 0 + m.arc 2) π with hle | hgt
  · obtain ⟨ha0, ha1, ha2, ha3⟩ := morphMaxDiagAngle_arc_of_le hle
    set u := min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
    rw [ha0] at h0'; rw [ha1] at h1'; rw [ha2] at h2'; rw [ha3] at h3'
    rw [ha0, ha2]
    have hcases : u = (π - (m.arc 0 + m.arc 2)) / 2 ∨ u = m.arc 1 ∨ u = m.arc 3 := by
      rcases min_cases (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rcases min_cases (m.arc 1) (m.arc 3) with ⟨h1, _⟩ | ⟨h3, _⟩
        · exact Or.inr (Or.inl (heq.trans h1))
        · exact Or.inr (Or.inr (heq.trans h3))
      · exact Or.inl heq
    rcases hcases with hu | hu | hu
    · have hpi : ((m.arc 0 + u) + (m.arc 2 + u)) / 2 = π / 2 := by rw [hu]; ring
      rw [hpi, Real.sin_pi_div_two]
      exact Real.sin_le_one _
    · have ht_le : t' ≤ 0 := by linarith [m'.arc_nonneg 1]
      have hu_le : u ≤ (π - (m.arc 0 + m.arc 2)) / 2 := min_le_right _ _
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    · have ht_le : t' ≤ 0 := by linarith [m'.arc_nonneg 3]
      have hu_le : u ≤ (π - (m.arc 0 + m.arc 2)) / 2 := min_le_right _ _
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  · obtain ⟨ha0, ha1, ha2, ha3⟩ := morphMaxDiagAngle_arc_of_gt hgt
    set s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
    rw [ha0] at h0'; rw [ha1] at h1'; rw [ha2] at h2'; rw [ha3] at h3'
    rw [ha0, ha2]
    have hcases : s = ((m.arc 0 + m.arc 2) - π) / 2 ∨ s = m.arc 0 ∨ s = m.arc 2 := by
      rcases min_cases (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rcases min_cases (m.arc 0) (m.arc 2) with ⟨h0, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl (heq.trans h0))
        · exact Or.inr (Or.inr (heq.trans h2))
      · exact Or.inl heq
    rcases hcases with hs | hs | hs
    · have hpi : ((m.arc 0 - s) + (m.arc 2 - s)) / 2 = π / 2 := by rw [hs]; ring
      rw [hpi, Real.sin_pi_div_two]
      exact Real.sin_le_one _
    · have ht_ge : 0 ≤ t' := by linarith [m'.arc_nonneg 0]
      have hs_le : s ≤ ((m.arc 0 + m.arc 2) - π) / 2 := min_le_right _ _
      rw [← Real.sin_pi_sub ((m'.arc 0 + m'.arc 2) / 2),
        ← Real.sin_pi_sub (((m.arc 0 - s) + (m.arc 2 - s)) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    · have ht_ge : 0 ≤ t' := by linarith [m'.arc_nonneg 2]
      have hs_le : s ≤ ((m.arc 0 + m.arc 2) - π) / 2 := min_le_right _ _
      rw [← Real.sin_pi_sub ((m'.arc 0 + m'.arc 2) / 2),
        ← Real.sin_pi_sub (((m.arc 0 - s) + (m.arc 2 - s)) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)

theorem morphMaxDiagAngle_boundary_sums (m : MarkedTriangle) :
    (HasPerpDiagonals (morphMaxDiagAngle m)) ∨
      ((morphMaxDiagAngle m).arc 0 + (morphMaxDiagAngle m).arc 2 < π ∧
        ((morphMaxDiagAngle m).arc 1 = 0 ∨ (morphMaxDiagAngle m).arc 3 = 0)) ∨
      ((morphMaxDiagAngle m).arc 1 + (morphMaxDiagAngle m).arc 3 < π ∧
        ((morphMaxDiagAngle m).arc 0 = 0 ∨ (morphMaxDiagAngle m).arc 2 = 0)) := by
  have hsum : m.arc 0 + m.arc 1 + m.arc 2 + m.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m.arc_sum
  dsimp only [morphMaxDiagAngle]
  split_ifs with hle
  · set u := min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2)
    rcases min_cases (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2) with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · have h02_le : (m.arc 0 + u) + (m.arc 2 + u) ≤ π := by linarith
      rcases eq_or_lt_of_le h02_le with hpi | h02_lt
      · exact Or.inl hpi
      · refine Or.inr (Or.inl ⟨h02_lt, ?_⟩)
        rcases min_cases (m.arc 1) (m.arc 3) with ⟨h1, _⟩ | ⟨h3, _⟩
        · exact Or.inl (by change m.arc 1 - u = 0; linarith)
        · exact Or.inr (by change m.arc 3 - u = 0; linarith)
    · exact Or.inl (by change (m.arc 0 + u) + (m.arc 2 + u) = π; dsimp only [u]; rw [heq]; ring)
  · set s := min (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2)
    rcases min_cases (min (m.arc 0) (m.arc 2)) (((m.arc 0 + m.arc 2) - π) / 2) with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · have h02_ge : π ≤ (m.arc 0 + -s) + (m.arc 2 + -s) := by linarith
      rcases eq_or_lt_of_le h02_ge with hpi | h02_gt
      · exact Or.inl hpi.symm
      · refine Or.inr (Or.inr ⟨by change (m.arc 1 - -s) + (m.arc 3 - -s) < π; linarith, ?_⟩)
        rcases min_cases (m.arc 0) (m.arc 2) with ⟨h0, _⟩ | ⟨h2, _⟩
        · exact Or.inl (by change m.arc 0 + -s = 0; linarith)
        · exact Or.inr (by change m.arc 2 + -s = 0; linarith)
    · exact Or.inl (by
        change (m.arc 0 + -s) + (m.arc 2 + -s) = π; dsimp only [s]; rw [heq]; ring)

/-- If `morphMaxDiagAngle m` lies on the boundary (`¬ IsInterior`), then `φ ≤ 1`. -/
theorem phi_le_one_of_not_interior_after_morph (m : MarkedTriangle)
    (hni : ¬(morphMaxDiagAngle m).IsInterior) :
    phi (morphMaxDiagAngle m) ≤ 1 := by
  set m' := morphMaxDiagAngle m
  have hsum : m'.arc 0 + m'.arc 1 + m'.arc 2 + m'.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m'.arc_sum
  have hb := morphMaxDiagAngle_boundary_sums m
  change HasPerpDiagonals m' ∨
      (m'.arc 0 + m'.arc 2 < π ∧ (m'.arc 1 = 0 ∨ m'.arc 3 = 0)) ∨
      (m'.arc 1 + m'.arc 3 < π ∧ (m'.arc 0 = 0 ∨ m'.arc 2 = 0)) at hb
  rcases hb with hperp | ⟨h02, h13z⟩ | ⟨h13, h02z⟩
  · exact le_of_eq (phi_eq_one_of_hasPerpDiagonals_of_not_interior hperp hni)
  · rcases h13z with h1z | h3z
    · rw [phi_def, h1z, add_zero, zero_add]
      have h2_le : m'.arc 2 / 2 ≤ π / 2 - m'.arc 0 / 2 := by linarith
      have hs0 : 0 ≤ Real.sin (m'.arc 2 / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [m'.arc_nonneg 2])
          (by linarith [m'.arc_nonneg 0, Real.pi_pos])
      have hs_le : Real.sin (m'.arc 2 / 2) ≤ Real.cos (m'.arc 0 / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [m'.arc_nonneg 2, Real.pi_pos])
          (by linarith [m'.arc_nonneg 0]) h2_le
      have hsq : Real.sin (m'.arc 2 / 2) ^ 2 ≤ Real.cos (m'.arc 0 / 2) ^ 2 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (m'.arc 0 / 2)]
    · rw [phi_def]
      have h01 : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 2 / 2) := by
        rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 2 / 2 by linarith, Real.sin_pi_sub]
      have h12 : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 0 / 2) := by
        rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 0 / 2 by linarith, Real.sin_pi_sub]
      rw [h01, h12]
      have h2_le : m'.arc 2 / 2 ≤ π / 2 - m'.arc 0 / 2 := by linarith
      have hs0 : 0 ≤ Real.sin (m'.arc 2 / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [m'.arc_nonneg 2])
          (by linarith [m'.arc_nonneg 0, Real.pi_pos])
      have hs_le : Real.sin (m'.arc 2 / 2) ≤ Real.cos (m'.arc 0 / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [m'.arc_nonneg 2, Real.pi_pos])
          (by linarith [m'.arc_nonneg 0]) h2_le
      have hsq : Real.sin (m'.arc 2 / 2) ^ 2 ≤ Real.cos (m'.arc 0 / 2) ^ 2 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (m'.arc 0 / 2)]
  · rcases h02z with h0z | h2z
    · rw [phi_def, h0z, zero_add]
      have h12 : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 3 / 2) := by
        rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
      rw [h12]
      have h3_le : m'.arc 3 / 2 ≤ π / 2 - m'.arc 1 / 2 := by linarith
      have hs0 : 0 ≤ Real.sin (m'.arc 3 / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [m'.arc_nonneg 3])
          (by linarith [m'.arc_nonneg 1, Real.pi_pos])
      have hs_le : Real.sin (m'.arc 3 / 2) ≤ Real.cos (m'.arc 1 / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [m'.arc_nonneg 3, Real.pi_pos])
          (by linarith [m'.arc_nonneg 1]) h3_le
      have hsq : Real.sin (m'.arc 3 / 2) ^ 2 ≤ Real.cos (m'.arc 1 / 2) ^ 2 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (m'.arc 1 / 2)]
    · rw [phi_def, h2z, add_zero]
      have h01 : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 3 / 2) := by
        rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
      rw [h01]
      have h3_le : m'.arc 3 / 2 ≤ π / 2 - m'.arc 1 / 2 := by linarith
      have hs0 : 0 ≤ Real.sin (m'.arc 3 / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [m'.arc_nonneg 3])
          (by linarith [m'.arc_nonneg 1, Real.pi_pos])
      have hs_le : Real.sin (m'.arc 3 / 2) ≤ Real.cos (m'.arc 1 / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [m'.arc_nonneg 3, Real.pi_pos])
          (by linarith [m'.arc_nonneg 1]) h3_le
      have hsq : Real.sin (m'.arc 3 / 2) ^ 2 ≤ Real.cos (m'.arc 1 / 2) ^ 2 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (m'.arc 1 / 2)]

/-- `1 < phi (morphMaxDiagAngle m)` holds iff `morphMaxDiagAngle m` is interior (and forces
perpendicular diagonals). -/
theorem one_lt_phi_iff_interior_after_morph (m : MarkedTriangle) :
    1 < phi (morphMaxDiagAngle m) ↔ (morphMaxDiagAngle m).IsInterior := by
  constructor
  · intro hlt
    by_contra hni
    exact absurd hlt (not_lt.mpr (phi_le_one_of_not_interior_after_morph m hni))
  · intro hi
    have hi' := (MarkedTriangle.isInterior_def _).mp hi
    rcases morphMaxDiagAngle_boundary_sums m with hperp | ⟨_, h13z⟩ | ⟨_, h02z⟩
    · exact one_lt_phi_of_hasPerpDiagonals_of_interior hperp hi
    · rcases h13z with h1 | h3 <;> linarith [hi' 1, hi' 3]
    · rcases h02z with h0 | h2 <;> linarith [hi' 0, hi' 2]

theorem hasPerpDiagonals_of_one_lt_phi_after_morph (m : MarkedTriangle)
    (h : 1 < phi (morphMaxDiagAngle m)) :
    HasPerpDiagonals (morphMaxDiagAngle m) := by
  have hi := (MarkedTriangle.isInterior_def _).mp ((one_lt_phi_iff_interior_after_morph m).mp h)
  rcases morphMaxDiagAngle_boundary_sums m with hperp | ⟨_, h13z⟩ | ⟨_, h02z⟩
  · exact hperp
  · rcases h13z with h1 | h3 <;> linarith [hi 1, hi 3]
  · rcases h02z with h0 | h2 <;> linarith [hi 0, hi 2]

/-- Exact arcs after recutting an interior perpendicular-diagonal `q` along `0–2` and morphing
back to perpendicular diagonals. -/
theorem morphMaxDiagAngle_recut02_of_hasPerpDiagonals {q : MarkedTriangle}
    (hq : q.IsInterior) (hperp : HasPerpDiagonals q) :
    (morphMaxDiagAngle q.recut02).IsInterior ∧
      HasPerpDiagonals (morphMaxDiagAngle q.recut02) ∧
      (morphMaxDiagAngle q.recut02).arc 0 = (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 1 = (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 2 = π - (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 3 = π - (q.arc 0 + q.arc 1) / 2 := by
  rw [MarkedTriangle.isInterior_def] at hq
  have h13 := hperp.arc_one_add_three
  rw [hasPerpDiagonals_def] at hperp
  have h0_pos := hq 0; have h1_pos := hq 1; have h2_pos := hq 2; have h3_pos := hq 3
  have ha0123 : (morphMaxDiagAngle q.recut02).arc 0 = (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 1 = (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 2 = π - (q.arc 0 + q.arc 1) / 2 ∧
      (morphMaxDiagAngle q.recut02).arc 3 = π - (q.arc 0 + q.arc 1) / 2 := by
    rcases le_or_gt (q.recut02.arc 0 + q.recut02.arc 2) π with hle | hgt
    · obtain ⟨h0, h1, h2, h3⟩ := morphMaxDiagAngle_arc_of_le hle
      simp only [MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two, MarkedTriangle.recut02_arc_three] at h0 h1 h2 h3 ⊢
      have hmin : min (min (q.arc 1) (q.arc 2)) ((π - (q.arc 0 + q.arc 3)) / 2) =
          (π - (q.arc 0 + q.arc 3)) / 2 :=
        min_eq_right (le_min (by linarith) (by linarith))
      rw [hmin] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h0, h1, h2, h3⟩ := morphMaxDiagAngle_arc_of_gt hgt
      simp only [MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two, MarkedTriangle.recut02_arc_three] at h0 h1 h2 h3 ⊢
      have hmin : min (min (q.arc 0) (q.arc 3)) (((q.arc 0 + q.arc 3) - π) / 2) =
          ((q.arc 0 + q.arc 3) - π) / 2 :=
        min_eq_right (le_min (by linarith) (by linarith))
      rw [hmin] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hi : (morphMaxDiagAngle q.recut02).IsInterior :=
    (MarkedTriangle.isInterior_def _).mpr fun i ↦ by
      have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hii with rfl | rfl | rfl | rfl <;>
        [rw [ha0123.1]; rw [ha0123.2.1]; rw [ha0123.2.2.1]; rw [ha0123.2.2.2]] <;> linarith
  exact ⟨hi, by rw [hasPerpDiagonals_def, ha0123.1, ha0123.2.2.1]; ring, ha0123⟩

/-- Exact arcs after recutting an interior perpendicular-diagonal `q` along `1–3` and morphing
back to perpendicular diagonals. -/
theorem morphMaxDiagAngle_recut13_of_hasPerpDiagonals {q : MarkedTriangle}
    (hq : q.IsInterior) (hperp : HasPerpDiagonals q) :
    (morphMaxDiagAngle q.recut13).IsInterior ∧
      HasPerpDiagonals (morphMaxDiagAngle q.recut13) ∧
      (morphMaxDiagAngle q.recut13).arc 0 = (q.arc 0 + q.arc 3) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 1 = (q.arc 1 + q.arc 2) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 2 = π - (q.arc 0 + q.arc 3) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 3 = π - (q.arc 1 + q.arc 2) / 2 := by
  rw [MarkedTriangle.isInterior_def] at hq
  have h13 := hperp.arc_one_add_three
  rw [hasPerpDiagonals_def] at hperp
  have h0_pos := hq 0; have h1_pos := hq 1; have h2_pos := hq 2; have h3_pos := hq 3
  have ha0123 : (morphMaxDiagAngle q.recut13).arc 0 = (q.arc 0 + q.arc 3) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 1 = (q.arc 1 + q.arc 2) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 2 = π - (q.arc 0 + q.arc 3) / 2 ∧
      (morphMaxDiagAngle q.recut13).arc 3 = π - (q.arc 1 + q.arc 2) / 2 := by
    rcases le_or_gt (q.recut13.arc 0 + q.recut13.arc 2) π with hle | hgt
    · obtain ⟨h0, h1, h2, h3⟩ := morphMaxDiagAngle_arc_of_le hle
      simp only [MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two, MarkedTriangle.recut13_arc_three] at h0 h1 h2 h3 ⊢
      have hmin : min (min (q.arc 1) (q.arc 0)) ((π - (q.arc 3 + q.arc 2)) / 2) =
          (π - (q.arc 3 + q.arc 2)) / 2 :=
        min_eq_right (le_min (by linarith) (by linarith))
      rw [hmin] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h0, h1, h2, h3⟩ := morphMaxDiagAngle_arc_of_gt hgt
      simp only [MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two, MarkedTriangle.recut13_arc_three] at h0 h1 h2 h3 ⊢
      have hmin : min (min (q.arc 3) (q.arc 2)) (((q.arc 3 + q.arc 2) - π) / 2) =
          ((q.arc 3 + q.arc 2) - π) / 2 :=
        min_eq_right (le_min (by linarith) (by linarith))
      rw [hmin] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hi : (morphMaxDiagAngle q.recut13).IsInterior :=
    (MarkedTriangle.isInterior_def _).mpr fun i ↦ by
      have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hii with rfl | rfl | rfl | rfl <;>
        [rw [ha0123.1]; rw [ha0123.2.1]; rw [ha0123.2.2.1]; rw [ha0123.2.2.2]] <;> linarith
  exact ⟨hi, by rw [hasPerpDiagonals_def, ha0123.1, ha0123.2.2.1]; ring, ha0123⟩

end Papers.arxiv_2201_07743
