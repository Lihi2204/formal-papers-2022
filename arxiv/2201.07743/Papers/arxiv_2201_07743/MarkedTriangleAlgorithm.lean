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

public import Papers.arxiv_2201_07743.DiagonalRatioAlgorithm

/-!
# Alternative Approach 2: Marked-Triangle Algorithm, Erratum Counterexamples, and Sharp Repair

This module completes the second alternative control-theory proof from the discussion of Richard
Evan Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`,
`brahma.tex` lines 326--344), together with counterexamples and a sharp repair for the final
perpendicular-diagonal step count (`brahma.tex` lines 343--344):

* **Algorithmic `3 / 2` growth (`three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior`)**:
  iterating `algoPhaseOneStep` ("morph to maximize diagonal intersection angle, recut along the
  longest diagonal") multiplies `φ = (d₁² + d₂²) / D²` by at least `3 / 2` on every boundary step,
  forcing `φ > 1` (`HasPerpDiagonals` and `IsInterior`) in finitely many steps
  (`exists_step_phi_gt_one`).
* **Perpendicular-diagonal endgame & sharp repair (`perpDiag_reaches_square_in_at_most_three`)**:
  starting from any interior perpendicular-diagonal quad `q`, iterating `perpStep` visits **1, 2, or
  3** perpendicular-diagonal quads before reaching `MarkedTriangle.square`, yielding an independent
  algorithmic proof `brahmaguptaRatio_eq_one_via_algorithm` of `C = 1`.
* **Erratum disproofs (`brahma.tex` lines 343--344)**: the paper's claim that once `φ > 1` the
  algorithm produces *"one or two quads with perpendicular diagonals, the last being a square"* is
  refuted both by the equilateral marked triangle
  `equilateralMarkedTriangle = (0, 2π/3, 2π/3, 2π/3)` (3 perpendicular-diagonal quads regardless
  of diagonal tie-breaking) and by the strictly interior generic quadrilateral
  `nearEquilateralQuad = (π/12, 7π/12, 2π/3, 2π/3)` (unique longest diagonals at every step,
  visiting `q₁`, `q₂`, and `MarkedTriangle.square`).

## Main declarations

* `Papers.arxiv_2201_07743.recutLongestDiag`, `Papers.arxiv_2201_07743.algoPhaseOneStep`,
  `Papers.arxiv_2201_07743.perpStep`: longest-diagonal recut and algorithm iteration steps.
* `Papers.arxiv_2201_07743.three_halves_mul_sin_sq_add_sin_sq_le`,
  `Papers.arxiv_2201_07743.three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior`:
  `3 / 2` growth inequality for `φ` on boundary steps.
* `Papers.arxiv_2201_07743.exists_step_phi_gt_one`: finite termination of Phase 1 at `φ > 1`.
* `Papers.arxiv_2201_07743.perpDiag_reaches_square_in_at_most_three`: sharp `≤ 3` bound.
* `Papers.arxiv_2201_07743.equilateralMarkedTriangle_three_perpDiag_quads`,
  `Papers.arxiv_2201_07743.nearEquilateralQuad_three_perpDiag_quads`: counterexamples refuting
  the `"one or two"` bound at `brahma.tex` lines 343--344.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_one_via_algorithm`: independent proof of `C = 1`
  via the marked-triangle algorithm.

## Source correspondence

* `brahma.tex` lines 326--344:
  `recutLongestDiag`, `algoPhaseOneStep`, `perpStep`, `three_halves_mul_sin_sq_add_sin_sq_le`,
  `three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior`, `exists_step_phi_gt_one`,
  `perpDiag_reaches_square_in_at_most_three`, `brahmaguptaRatio_eq_one_via_algorithm`.

## Formalization Notes

* `brahma.tex` lines 343--344 (`arXiv:2201.07743v4`): once `φ > 1`,
  the algorithm can visit **3** perpendicular-diagonal quads (not `"one or two"`), refuted by
  `equilateralMarkedTriangle_three_perpDiag_quads` and `nearEquilateralQuad_three_perpDiag_quads`
  and sharply repaired in `perpDiag_reaches_square_in_at_most_three`.
-/

public section

open EuclideanGeometry
open scoped Real

namespace Papers.arxiv_2201_07743

/-- Recut `m : MarkedTriangle` along its longest diagonal (`recut02` when `d₀₂ ≥ d₁₃`, else
`recut13`). -/
noncomputable def recutLongestDiag (m : MarkedTriangle) : MarkedTriangle :=
  if Real.sin ((m.arc 1 + m.arc 2) / 2) ^ 2 ≤ Real.sin ((m.arc 0 + m.arc 1) / 2) ^ 2 then
    m.recut02
  else
    m.recut13

theorem markedReachable_recutLongestDiag (m : MarkedTriangle) :
    MarkedReachable m (recutLongestDiag m) := by
  dsimp only [recutLongestDiag]
  split_ifs
  · exact MarkedReachable.recut02 m
  · exact MarkedReachable.recut13 m

/-- Phase 1 step of Schwartz's algorithm: morph to maximize diagonal intersection angle, then recut
along the longest diagonal. -/
noncomputable def algoPhaseOneStep (m : MarkedTriangle) : MarkedTriangle :=
  recutLongestDiag (morphMaxDiagAngle m)

theorem markedReachable_algoPhaseOneStep (m : MarkedTriangle) :
    MarkedReachable m (algoPhaseOneStep m) :=
  MarkedReachable.trans (MarkedReachable.morph (areMarkedMorphs_morphMaxDiagAngle m))
    (markedReachable_recutLongestDiag _)

/-- Perpendicular-diagonal endgame step: recut along the longest diagonal, then morph back to
perpendicular diagonals. -/
noncomputable def perpStep (m : MarkedTriangle) : MarkedTriangle :=
  morphMaxDiagAngle (recutLongestDiag m)

theorem markedReachable_perpStep (m : MarkedTriangle) :
    MarkedReachable m (perpStep m) :=
  MarkedReachable.trans (markedReachable_recutLongestDiag m)
    (MarkedReachable.morph (areMarkedMorphs_morphMaxDiagAngle _))

/-- Key trigonometric growth inequality (`brahma.tex` lines 341--342): for `0 ≤ α ≤ β` with
`α + β ≤ π / 2`, `3 / 2 * (sin² α + sin² β) ≤ sin² β + sin² (α + β)`, equivalently
`2 * sin² (α + β) ≥ 3 * sin² α + sin² β`. -/
theorem three_halves_mul_sin_sq_add_sin_sq_le {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hsum : α + β ≤ π / 2) :
    3 / 2 * (Real.sin α ^ 2 + Real.sin β ^ 2) ≤ Real.sin β ^ 2 + Real.sin (α + β) ^ 2 := by
  have hid : 2 * Real.sin (α + β) ^ 2 - (3 * Real.sin α ^ 2 + Real.sin β ^ 2) =
      (Real.sin β ^ 2 - Real.sin α ^ 2) + 4 * Real.sin α * Real.sin β * Real.cos (α + β) := by
    rw [Real.sin_add, Real.cos_add]
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq β
    linear_combination 2 * Real.sin α ^ 2 * h2 + 2 * Real.sin β ^ 2 * h1
  have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith)
  have hle : Real.sin α ≤ Real.sin β :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hαβ
  have hsβ : 0 ≤ Real.sin β := le_trans hsα hle
  have hcos : 0 ≤ Real.cos (α + β) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hsum⟩
  have hdiff_sq : 0 ≤ Real.sin β ^ 2 - Real.sin α ^ 2 := by
    have hfac : Real.sin β ^ 2 - Real.sin α ^ 2 =
        (Real.sin β - Real.sin α) * (Real.sin β + Real.sin α) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hsβ hsα)
  have hprod : 0 ≤ 4 * Real.sin α * Real.sin β * Real.cos (α + β) := by positivity
  linarith

private lemma three_halves_growth_of_sum_le_pi {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v ≤ π) :
    (Real.sin (v / 2) ^ 2 ≤ Real.sin (u / 2) ^ 2 →
      3 / 2 * (Real.sin (u / 2) ^ 2 + Real.sin (v / 2) ^ 2) ≤
        Real.sin (u / 2) ^ 2 + Real.sin ((u + v) / 2) ^ 2) ∧
    (Real.sin (u / 2) ^ 2 < Real.sin (v / 2) ^ 2 →
      3 / 2 * (Real.sin (u / 2) ^ 2 + Real.sin (v / 2) ^ 2) ≤
        Real.sin ((u + v) / 2) ^ 2 + Real.sin (v / 2) ^ 2) := by
  have hu_le : u / 2 ≤ π / 2 := by linarith
  have hv_le : v / 2 ≤ π / 2 := by linarith
  have hsu : 0 ≤ Real.sin (u / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsv : 0 ≤ Real.sin (v / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  constructor
  · intro hle_sq
    have hle_sin : Real.sin (v / 2) ≤ Real.sin (u / 2) := by nlinarith
    have hvu : v / 2 ≤ u / 2 :=
      (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [Real.pi_pos], hv_le⟩
        ⟨by linarith [Real.pi_pos], hu_le⟩).mp hle_sin
    have hg := three_halves_mul_sin_sq_add_sin_sq_le (by linarith) hvu (by linarith)
    rw [show v / 2 + u / 2 = (u + v) / 2 by ring] at hg
    linarith
  · intro hlt_sq
    have hle_sin : Real.sin (u / 2) ≤ Real.sin (v / 2) := by nlinarith
    have huv_le : u / 2 ≤ v / 2 :=
      (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [Real.pi_pos], hu_le⟩
        ⟨by linarith [Real.pi_pos], hv_le⟩).mp hle_sin
    have hg := three_halves_mul_sin_sq_add_sin_sq_le (by linarith) huv_le (by linarith)
    rw [show u / 2 + v / 2 = (u + v) / 2 by ring] at hg
    linarith

/-- On every step whose maximal-angle morph stays on the boundary (`¬ IsInterior`), recutting along
the longest diagonal multiplies `phi` by at least `3 / 2` (`brahma.tex` lines 340--343). -/
theorem three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior
    (m : MarkedTriangle) (hni : ¬(morphMaxDiagAngle m).IsInterior) :
    3 / 2 * phi m ≤ phi (algoPhaseOneStep m) := by
  set m' := morphMaxDiagAngle m
  rw [← phi_morphMaxDiagAngle m]
  change 3 / 2 * phi m' ≤ phi (recutLongestDiag m')
  have hsum : m'.arc 0 + m'.arc 1 + m'.arc 2 + m'.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using m'.arc_sum
  have hzero_opp : (m'.arc 1 = 0 ∧ m'.arc 0 + m'.arc 2 ≤ π) ∨
      (m'.arc 3 = 0 ∧ m'.arc 0 + m'.arc 2 ≤ π) ∨
      (m'.arc 0 = 0 ∧ m'.arc 1 + m'.arc 3 ≤ π) ∨
      (m'.arc 2 = 0 ∧ m'.arc 1 + m'.arc 3 ≤ π) := by
    rcases morphMaxDiagAngle_boundary_sums m with hperp | ⟨h02, h13z⟩ | ⟨h13, h02z⟩
    · simp only [MarkedTriangle.isInterior_def, not_forall, not_lt] at hni
      obtain ⟨k, hk⟩ := hni
      have hk0 : m'.arc k = 0 := le_antisymm hk (m'.arc_nonneg k)
      have h02 : m'.arc 0 + m'.arc 2 ≤ π := le_of_eq ((hasPerpDiagonals_def _).mp hperp)
      have h13 : m'.arc 1 + m'.arc 3 ≤ π := le_of_eq hperp.arc_one_add_three
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hk0, h13⟩))
      · exact Or.inl ⟨hk0, h02⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hk0, h13⟩))
      · exact Or.inr (Or.inl ⟨hk0, h02⟩)
    · rcases h13z with h1 | h3
      · exact Or.inl ⟨h1, le_of_lt h02⟩
      · exact Or.inr (Or.inl ⟨h3, le_of_lt h02⟩)
    · rcases h02z with h0 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨h0, le_of_lt h13⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, le_of_lt h13⟩))
  rcases hzero_opp with ⟨h1, h02⟩ | ⟨h3, h02⟩ | ⟨h0, h13⟩ | ⟨h2, h13⟩
  · have hu : 0 < m'.arc 0 := m'.at_most_one_zero 1 0 (by decide) h1
    have hv : 0 < m'.arc 2 := m'.at_most_one_zero 1 2 (by decide) h1
    obtain ⟨g1, g2⟩ := three_halves_growth_of_sum_le_pi hu hv h02
    dsimp only [recutLongestDiag]
    rw [phi_def, h1, add_zero, zero_add]
    split_ifs with hcmp
    · rw [phi_def, MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two, h1, add_zero, zero_add]
      have hpi : Real.sin (m'.arc 3 / 2) = Real.sin ((m'.arc 0 + m'.arc 2) / 2) := by
        rw [show m'.arc 3 / 2 = π - (m'.arc 0 + m'.arc 2) / 2 by linarith, Real.sin_pi_sub]
      rw [hpi]
      exact g1 hcmp
    · rw [phi_def, MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two, h1, add_zero, zero_add]
      have hpi : Real.sin (m'.arc 3 / 2) = Real.sin ((m'.arc 0 + m'.arc 2) / 2) := by
        rw [show m'.arc 3 / 2 = π - (m'.arc 0 + m'.arc 2) / 2 by linarith, Real.sin_pi_sub]
      rw [hpi]
      exact g2 (lt_of_not_ge hcmp)
  · have hu : 0 < m'.arc 2 := m'.at_most_one_zero 3 2 (by decide) h3
    have hv : 0 < m'.arc 0 := m'.at_most_one_zero 3 0 (by decide) h3
    obtain ⟨g1, g2⟩ := three_halves_growth_of_sum_le_pi hu hv (by linarith)
    have hs01 : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 2 / 2) := by
      rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 2 / 2 by linarith, Real.sin_pi_sub]
    have hs12 : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 0 / 2) := by
      rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 0 / 2 by linarith, Real.sin_pi_sub]
    dsimp only [recutLongestDiag]
    rw [phi_def, hs01, hs12]
    split_ifs with hcmp
    · rw [phi_def, MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two, h3, add_zero]
      have hpi : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 2 / 2) := by
        rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 2 / 2 by linarith, Real.sin_pi_sub]
      have hpi2 : Real.sin (m'.arc 1 / 2) = Real.sin ((m'.arc 2 + m'.arc 0) / 2) := by
        rw [show m'.arc 1 / 2 = π - (m'.arc 2 + m'.arc 0) / 2 by linarith, Real.sin_pi_sub]
      rw [hpi, hpi2]
      exact g1 hcmp
    · rw [phi_def, MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two, h3, zero_add]
      have hpi : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 0 / 2) := by
        rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 0 / 2 by linarith, Real.sin_pi_sub]
      have hpi2 : Real.sin (m'.arc 1 / 2) = Real.sin ((m'.arc 2 + m'.arc 0) / 2) := by
        rw [show m'.arc 1 / 2 = π - (m'.arc 2 + m'.arc 0) / 2 by linarith, Real.sin_pi_sub]
      rw [hpi, hpi2]
      exact g2 (lt_of_not_ge hcmp)
  · have hu : 0 < m'.arc 1 := m'.at_most_one_zero 0 1 (by decide) h0
    have hv : 0 < m'.arc 3 := m'.at_most_one_zero 0 3 (by decide) h0
    obtain ⟨g1, g2⟩ := three_halves_growth_of_sum_le_pi hu hv h13
    have hs12 : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 3 / 2) := by
      rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
    dsimp only [recutLongestDiag]
    rw [phi_def, h0, zero_add, hs12]
    split_ifs with hcmp
    · rw [phi_def, MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two, h0, zero_add]
      exact g1 hcmp
    · rw [phi_def, MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two]
      have hpi : Real.sin ((m'.arc 3 + m'.arc 1) / 2) = Real.sin ((m'.arc 1 + m'.arc 3) / 2) := by
        congr 1; ring
      have hpi2 : Real.sin ((m'.arc 1 + m'.arc 2) / 2) = Real.sin (m'.arc 3 / 2) := by
        rw [show (m'.arc 1 + m'.arc 2) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
      rw [hpi, hpi2]
      exact g2 (lt_of_not_ge hcmp)
  · have hu : 0 < m'.arc 3 := m'.at_most_one_zero 2 3 (by decide) h2
    have hv : 0 < m'.arc 1 := m'.at_most_one_zero 2 1 (by decide) h2
    obtain ⟨g1, g2⟩ := three_halves_growth_of_sum_le_pi hu hv (by linarith)
    have hs01 : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 3 / 2) := by
      rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
    dsimp only [recutLongestDiag]
    rw [phi_def, h2, add_zero, hs01]
    split_ifs with hcmp
    · rw [phi_def, MarkedTriangle.recut02_arc_zero, MarkedTriangle.recut02_arc_one,
        MarkedTriangle.recut02_arc_two]
      have hpi : Real.sin ((m'.arc 0 + m'.arc 1) / 2) = Real.sin (m'.arc 3 / 2) := by
        rw [show (m'.arc 0 + m'.arc 1) / 2 = π - m'.arc 3 / 2 by linarith, Real.sin_pi_sub]
      have hpi2 : Real.sin ((m'.arc 1 + m'.arc 3) / 2) = Real.sin ((m'.arc 3 + m'.arc 1) / 2) := by
        congr 1; ring
      rw [hpi, hpi2]
      exact g1 hcmp
    · rw [phi_def, MarkedTriangle.recut13_arc_zero, MarkedTriangle.recut13_arc_one,
        MarkedTriangle.recut13_arc_two, h2, add_zero]
      exact g2 (lt_of_not_ge hcmp)

/-- **Finite termination of Phase 1 (`brahma.tex` lines 340--343)**: starting from any
`MarkedTriangle m`, iterating `algoPhaseOneStep` reaches in finitely many steps an interior convex
cyclic quadrilateral `q = morphMaxDiagAngle (algoPhaseOneStep^[n] m)` satisfying `1 < phi q` and
`HasPerpDiagonals q`. -/
theorem exists_step_phi_gt_one (m : MarkedTriangle) :
    ∃ n : ℕ, 1 < phi (morphMaxDiagAngle (algoPhaseOneStep^[n] m)) ∧
      (morphMaxDiagAngle (algoPhaseOneStep^[n] m)).IsInterior ∧
      HasPerpDiagonals (morphMaxDiagAngle (algoPhaseOneStep^[n] m)) ∧
      MarkedReachable m (morphMaxDiagAngle (algoPhaseOneStep^[n] m)) := by
  have hreach_iter : ∀ k : ℕ, MarkedReachable m (algoPhaseOneStep^[k] m) := fun k ↦ by
    induction k with
    | zero => exact MarkedReachable.refl m
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact MarkedReachable.trans ih (markedReachable_algoPhaseOneStep _)
  have hpow : ∃ N : ℕ, 1 < (3 / 2 : ℝ) ^ N * phi m := by
    have hgt : 1 < (3 / 2 : ℝ) := by norm_num
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / phi m + 1) hgt
    refine ⟨N, ?_⟩
    have hp := phi_pos m
    have hdiv : 1 / phi m < (3 / 2 : ℝ) ^ N := by linarith
    exact (div_lt_iff₀ hp).mp hdiv
  obtain ⟨N, hN⟩ := hpow
  by_contra hnone
  push Not at hnone
  have hnot_int : ∀ k : ℕ, ¬(morphMaxDiagAngle (algoPhaseOneStep^[k] m)).IsInterior := fun k hi ↦ by
    have h1 := (one_lt_phi_iff_interior_after_morph (algoPhaseOneStep^[k] m)).mpr hi
    have hp := hasPerpDiagonals_of_one_lt_phi_after_morph (algoPhaseOneStep^[k] m) h1
    have hr := MarkedReachable.trans (hreach_iter k)
      (MarkedReachable.morph (areMarkedMorphs_morphMaxDiagAngle _))
    exact hnone k h1 hi hp hr
  have hgrow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * phi m ≤ phi (algoPhaseOneStep^[k] m) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hstep := three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior
        (algoPhaseOneStep^[k] m) (hnot_int k)
      exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) hstep
  have hle1 : phi (morphMaxDiagAngle (algoPhaseOneStep^[N] m)) ≤ 1 :=
    phi_le_one_of_not_interior_after_morph _ (hnot_int N)
  rw [phi_morphMaxDiagAngle] at hle1
  linarith [hgrow N]

/-! ### Perpendicular-Diagonal Endgame, Sharp Repair, and Erratum Disproofs -/

private lemma sin_sq_lt_one_of_ne_pi_div_two {θ : ℝ} (h0 : 0 < θ) (hpi : θ < π)
    (hne : θ ≠ π / 2) : Real.sin θ ^ 2 < 1 := by
  have hcos : Real.cos θ ≠ 0 := by
    intro h0cos
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0cos
    have hk_gt : (0 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have hk_lt : 2 * (k : ℝ) + 1 < 2 := by nlinarith [Real.pi_pos]
    have hki1 : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast hk_gt
    have hki2 : 2 * k + 1 < 2 := by exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    subst hk0
    exact hne (by simpa using hk)
  have hcsq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma perpStep_normal_form {q : MarkedTriangle}
    (hq : q.IsInterior) (hperp : HasPerpDiagonals q) :
    (perpStep q).IsInterior ∧ HasPerpDiagonals (perpStep q) ∧
      ((perpStep q).arc 0 = (perpStep q).arc 1 ∨
        (perpStep q).arc 0 + (perpStep q).arc 1 = π) := by
  dsimp only [perpStep, recutLongestDiag]
  split_ifs
  · obtain ⟨hi, hp, h0, h1, _, _⟩ := morphMaxDiagAngle_recut02_of_hasPerpDiagonals hq hperp
    exact ⟨hi, hp, Or.inl (h0.trans h1.symm)⟩
  · have h13 := hperp.arc_one_add_three
    have h02 := (hasPerpDiagonals_def _).mp hperp
    obtain ⟨hi, hp, h0, h1, _, _⟩ := morphMaxDiagAngle_recut13_of_hasPerpDiagonals hq hperp
    exact ⟨hi, hp, Or.inr (by linarith)⟩

private lemma perpStep_of_normal_form {q₁ : MarkedTriangle}
    (hq : q₁.IsInterior) (hperp : HasPerpDiagonals q₁)
    (hnf : q₁.arc 0 = q₁.arc 1 ∨ q₁.arc 0 + q₁.arc 1 = π) :
    q₁ = MarkedTriangle.square ∨ perpStep q₁ = MarkedTriangle.square := by
  by_cases hsq : q₁ = MarkedTriangle.square
  · exact Or.inl hsq
  right
  have h13 := hperp.arc_one_add_three
  have h02 := (hasPerpDiagonals_def _).mp hperp
  have hqi := (MarkedTriangle.isInterior_def _).mp hq
  have h0_pos := hqi 0; have h1_pos := hqi 1; have h2_pos := hqi 2; have h3_pos := hqi 3
  rcases hnf with heq | hadd
  · have h0_ne : q₁.arc 0 ≠ π / 2 := by
      intro hpi
      apply hsq
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> rw [MarkedTriangle.square_arc] <;> linarith
    have hsin0 : Real.sin (q₁.arc 0) ^ 2 < 1 :=
      sin_sq_lt_one_of_ne_pi_div_two h0_pos (by linarith) h0_ne
    have hnot : ¬(Real.sin ((q₁.arc 1 + q₁.arc 2) / 2) ^ 2 ≤
        Real.sin ((q₁.arc 0 + q₁.arc 1) / 2) ^ 2) := by
      rw [show (q₁.arc 1 + q₁.arc 2) / 2 = π / 2 by linarith,
        show (q₁.arc 0 + q₁.arc 1) / 2 = q₁.arc 0 by linarith, Real.sin_pi_div_two, one_pow]
      linarith
    have hrec : recutLongestDiag q₁ = q₁.recut13 := by
      dsimp only [recutLongestDiag]
      split_ifs with h
      · exact absurd h hnot
      · rfl
    rw [perpStep, hrec]
    obtain ⟨_, _, h0, h1, h2, h3⟩ := morphMaxDiagAngle_recut13_of_hasPerpDiagonals hq hperp
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rw [MarkedTriangle.square_arc] <;> linarith
  · have h1_ne : q₁.arc 1 ≠ π / 2 := by
      intro hpi
      apply hsq
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> rw [MarkedTriangle.square_arc] <;> linarith
    have hsin1 : Real.sin (q₁.arc 1) ^ 2 < 1 :=
      sin_sq_lt_one_of_ne_pi_div_two h1_pos (by linarith) h1_ne
    have hcmp : Real.sin ((q₁.arc 1 + q₁.arc 2) / 2) ^ 2 ≤
        Real.sin ((q₁.arc 0 + q₁.arc 1) / 2) ^ 2 := by
      rw [show (q₁.arc 0 + q₁.arc 1) / 2 = π / 2 by linarith,
        show (q₁.arc 1 + q₁.arc 2) / 2 = q₁.arc 1 by linarith, Real.sin_pi_div_two, one_pow]
      linarith
    have hrec : recutLongestDiag q₁ = q₁.recut02 := by
      dsimp only [recutLongestDiag]
      split_ifs with h
      · rfl
      · exact absurd hcmp h
    rw [perpStep, hrec]
    obtain ⟨_, _, h0, h1, h2, h3⟩ := morphMaxDiagAngle_recut02_of_hasPerpDiagonals hq hperp
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rw [MarkedTriangle.square_arc] <;> linarith

/-- **Sharp perpendicular-diagonal repair (`brahma.tex` lines 343--344)**: from any interior
perpendicular-diagonal cyclic quadrilateral `q`, iterating `perpStep` visits **1, 2, or 3**
perpendicular-diagonal quadrilaterals (the last being `MarkedTriangle.square`). -/
theorem perpDiag_reaches_square_in_at_most_three {q : MarkedTriangle}
    (hq : q.IsInterior) (hperp : HasPerpDiagonals q) :
    q = MarkedTriangle.square ∨
      (perpStep q = MarkedTriangle.square ∧ q ≠ MarkedTriangle.square) ∨
      (perpStep (perpStep q) = MarkedTriangle.square ∧
        q ≠ MarkedTriangle.square ∧ perpStep q ≠ MarkedTriangle.square) := by
  by_cases h0 : q = MarkedTriangle.square
  · exact Or.inl h0
  obtain ⟨hi1, hp1, hnf1⟩ := perpStep_normal_form hq hperp
  rcases perpStep_of_normal_form hi1 hp1 hnf1 with h1 | h2
  · exact Or.inr (Or.inl ⟨h1, h0⟩)
  · by_cases h1 : perpStep q = MarkedTriangle.square
    · exact Or.inr (Or.inl ⟨h1, h0⟩)
    · exact Or.inr (Or.inr ⟨h2, h0, h1⟩)

/-- **Approach 2 via the marked-triangle algorithm (`brahma.tex` lines 326--344)**: every convex
cyclic quadrilateral reaches `MarkedTriangle.square` through Phase 1 (`exists_step_phi_gt_one`) and
at most 2 `perpStep` moves (`perpDiag_reaches_square_in_at_most_three`), proving `C = 1`
independently of `BrahmaguptaTheorem.brahmaguptaRatio_eq_one` and `coordsReachable_all`. -/
theorem brahmaguptaRatio_eq_one_via_algorithm {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) : brahmaguptaRatio Q = 1 := by
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ
  let m := MarkedTriangle.ofCoords c
  obtain ⟨n, _, hni, hnp, hreach1⟩ := exists_step_phi_gt_one m
  set q := morphMaxDiagAngle (algoPhaseOneStep^[n] m)
  have hreach2 : MarkedReachable q MarkedTriangle.square := by
    rcases perpDiag_reaches_square_in_at_most_three hni hnp with h0 | ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h0]; exact MarkedReachable.refl _
    · rw [← h1]; exact markedReachable_perpStep q
    · rw [← h2]
      exact MarkedReachable.trans (markedReachable_perpStep q) (markedReachable_perpStep _)
  have hreach_sq : MarkedReachable m MarkedTriangle.square :=
    MarkedReachable.trans hreach1 hreach2
  rw [CyclicQuadCoords.brahmaguptaRatio_eq_of_coords_repr hr hrepr,
    ← MarkedTriangle.toPolygon_ofCoords c, brahmaguptaRatio_eq_of_markedReachable hreach_sq,
    MarkedTriangle.toPolygon_square, CyclicQuadCoords.brahmaguptaRatio_square]

/-- Degenerate equilateral marked triangle `(0, 2π / 3, 2π / 3, 2π / 3)` (`brahma.tex`
lines 343--344). -/
noncomputable def equilateralMarkedTriangle : MarkedTriangle where
  arc := ![0, 2 * π / 3, 2 * π / 3, 2 * π / 3]
  arc_nonneg i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · exact (by positivity : (0 : ℝ) ≤ 0)
    · exact (by positivity : 0 ≤ 2 * π / 3)
    · exact (by positivity : 0 ≤ 2 * π / 3)
    · exact (by positivity : 0 ≤ 2 * π / 3)
  arc_sum := by rw [Fin.sum_univ_four]; change 0 + 2 * π / 3 + 2 * π / 3 + 2 * π / 3 = 2 * π; ring
  at_most_one_zero i j hij hi := by
    have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hii with rfl | rfl | rfl | rfl <;> rcases hjj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact (by positivity : 0 < 2 * π / 3)
      | (change 2 * π / 3 = 0 at hi; exact absurd hi (by positivity))

/-- **Erratum counterexample 1 (`brahma.tex` lines 343--344)**: starting from
`equilateralMarkedTriangle = (0, 2π/3, 2π/3, 2π/3)`, Phase 1 immediately produces the
perpendicular-diagonal quad `q₁ = (π/6, π/2, 5π/6, π/2)` with `1 < phi q₁`, after which **both**
recuts `q₁.recut02` and `q₁.recut13` morph to non-square perpendicular-diagonal quads before
reaching `MarkedTriangle.square` on the third perpendicular-diagonal quad (regardless of diagonal
tie-breaking). -/
theorem equilateralMarkedTriangle_three_perpDiag_quads :
    let q₁ := morphMaxDiagAngle (algoPhaseOneStep^[0] equilateralMarkedTriangle)
    let q₂a := morphMaxDiagAngle q₁.recut02
    let q₂b := morphMaxDiagAngle q₁.recut13
    1 < phi q₁ ∧ q₁.IsInterior ∧ HasPerpDiagonals q₁ ∧ q₁ ≠ MarkedTriangle.square ∧
      q₂a.IsInterior ∧ HasPerpDiagonals q₂a ∧ q₂a ≠ MarkedTriangle.square ∧ q₂a ≠ q₁ ∧
      q₂b.IsInterior ∧ HasPerpDiagonals q₂b ∧ q₂b ≠ MarkedTriangle.square ∧ q₂b ≠ q₁ ∧
      perpStep q₂a = MarkedTriangle.square ∧ perpStep q₂b = MarkedTriangle.square ∧
      perpStep q₁ ≠ MarkedTriangle.square ∧ perpStep (perpStep q₁) = MarkedTriangle.square ∧
      ¬(q₁ = MarkedTriangle.square ∨ perpStep q₁ = MarkedTriangle.square) := by
  dsimp only [Function.iterate_zero, id_eq]
  set q₁ := morphMaxDiagAngle equilateralMarkedTriangle
  have hle : equilateralMarkedTriangle.arc 0 + equilateralMarkedTriangle.arc 2 ≤ π := by
    change 0 + 2 * π / 3 ≤ π; linarith [Real.pi_pos]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := morphMaxDiagAngle_arc_of_le hle
  have hmin : min (min (equilateralMarkedTriangle.arc 1) (equilateralMarkedTriangle.arc 3))
      ((π - (equilateralMarkedTriangle.arc 0 + equilateralMarkedTriangle.arc 2)) / 2) =
      π / 6 := by
    change min (min (2 * π / 3) (2 * π / 3)) ((π - (0 + 2 * π / 3)) / 2) = π / 6
    rw [min_self, min_eq_right (by linarith [Real.pi_pos])]
    ring
  rw [hmin] at ha0 ha1 ha2 ha3
  have hq1_0 : q₁.arc 0 = π / 6 := by rw [ha0]; change 0 + π / 6 = π / 6; ring
  have hq1_1 : q₁.arc 1 = π / 2 := by rw [ha1]; change 2 * π / 3 - π / 6 = π / 2; ring
  have hq1_2 : q₁.arc 2 = 5 * π / 6 := by rw [ha2]; change 2 * π / 3 + π / 6 = 5 * π / 6; ring
  have hq1_3 : q₁.arc 3 = π / 6 + π / 3 := by
    rw [ha3]; change 2 * π / 3 - π / 6 = π / 6 + π / 3; ring
  have hq1_int : q₁.IsInterior :=
    (MarkedTriangle.isInterior_def _).mpr fun i ↦ by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;>
        [rw [hq1_0]; rw [hq1_1]; rw [hq1_2]; rw [hq1_3]] <;> positivity
  have hq1_perp : HasPerpDiagonals q₁ := by
    rw [hasPerpDiagonals_def, hq1_0, hq1_2]; ring
  have hq1_phi : 1 < phi q₁ := one_lt_phi_of_hasPerpDiagonals_of_interior hq1_perp hq1_int
  have hq1_ne : q₁ ≠ MarkedTriangle.square := fun h ↦ by
    have := congrArg (fun m : MarkedTriangle ↦ m.arc 0) h
    rw [hq1_0, MarkedTriangle.square_arc] at this
    linarith [Real.pi_pos]
  obtain ⟨h2a_int, h2a_perp, h2a_0, h2a_1, h2a_2, _⟩ :=
    morphMaxDiagAngle_recut02_of_hasPerpDiagonals hq1_int hq1_perp
  obtain ⟨h2b_int, h2b_perp, h2b_0, h2b_1, h2b_2, h2b_3⟩ :=
    morphMaxDiagAngle_recut13_of_hasPerpDiagonals hq1_int hq1_perp
  have h2a_0_val : (morphMaxDiagAngle q₁.recut02).arc 0 = π / 3 := by rw [h2a_0, hq1_0, hq1_1]; ring
  have h2a_1_val : (morphMaxDiagAngle q₁.recut02).arc 1 = π / 3 := by rw [h2a_1, hq1_0, hq1_1]; ring
  have h2a_ne_sq : morphMaxDiagAngle q₁.recut02 ≠ MarkedTriangle.square := fun h ↦ by
    have := congrArg (fun m : MarkedTriangle ↦ m.arc 0) h
    rw [h2a_0_val, MarkedTriangle.square_arc] at this
    linarith [Real.pi_pos]
  have h2a_ne_q1 : morphMaxDiagAngle q₁.recut02 ≠ q₁ := fun h ↦ by
    have := congrArg (fun m : MarkedTriangle ↦ m.arc 0) h
    rw [h2a_0_val, hq1_0] at this
    linarith [Real.pi_pos]
  have h2b_0_val : (morphMaxDiagAngle q₁.recut13).arc 0 = π / 3 := by rw [h2b_0, hq1_0, hq1_3]; ring
  have h2b_1_val : (morphMaxDiagAngle q₁.recut13).arc 1 = 2 * π / 3 := by
    rw [h2b_1, hq1_1, hq1_2]; ring
  have h2b_ne_sq : morphMaxDiagAngle q₁.recut13 ≠ MarkedTriangle.square := fun h ↦ by
    have := congrArg (fun m : MarkedTriangle ↦ m.arc 0) h
    rw [h2b_0_val, MarkedTriangle.square_arc] at this
    linarith [Real.pi_pos]
  have h2b_ne_q1 : morphMaxDiagAngle q₁.recut13 ≠ q₁ := fun h ↦ by
    have := congrArg (fun m : MarkedTriangle ↦ m.arc 0) h
    rw [h2b_0_val, hq1_0] at this
    linarith [Real.pi_pos]
  have h3a : perpStep (morphMaxDiagAngle q₁.recut02) = MarkedTriangle.square := by
    rcases perpStep_of_normal_form h2a_int h2a_perp (Or.inl (h2a_0.trans h2a_1.symm)) with h | h
    · exact absurd h h2a_ne_sq
    · exact h
  have h3b : perpStep (morphMaxDiagAngle q₁.recut13) = MarkedTriangle.square := by
    rcases perpStep_of_normal_form h2b_int h2b_perp
        (Or.inr (by rw [h2b_0_val, h2b_1_val]; ring)) with h | h
    · exact absurd h h2b_ne_sq
    · exact h
  have hstep1_cases : perpStep q₁ = morphMaxDiagAngle q₁.recut02 ∨
      perpStep q₁ = morphMaxDiagAngle q₁.recut13 := by
    dsimp only [perpStep, recutLongestDiag]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hstep1_ne : perpStep q₁ ≠ MarkedTriangle.square := by
    rcases hstep1_cases with h | h <;> rw [h]
    · exact h2a_ne_sq
    · exact h2b_ne_sq
  have hstep2_eq : perpStep (perpStep q₁) = MarkedTriangle.square := by
    rcases hstep1_cases with h | h <;> rw [h]
    · exact h3a
    · exact h3b
  exact ⟨hq1_phi, hq1_int, hq1_perp, hq1_ne, h2a_int, h2a_perp, h2a_ne_sq, h2a_ne_q1,
    h2b_int, h2b_perp, h2b_ne_sq, h2b_ne_q1, h3a, h3b, hstep1_ne, hstep2_eq,
    not_or.mpr ⟨hq1_ne, hstep1_ne⟩⟩

/-- Strictly interior cyclic quadrilateral `(π/12, 7π/12, 2π/3, 2π/3)` near the equilateral marked
triangle, having strictly unique longest diagonals at every step of the algorithm
(`brahma.tex` lines 343--344). -/
noncomputable def nearEquilateralQuad : CyclicQuadCoords where
  arc := ![π / 12, 7 * π / 12, 2 * π / 3, 2 * π / 3]
  arc_pos i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · exact (by positivity : 0 < π / 12)
    · exact (by positivity : 0 < 7 * π / 12)
    · exact (by positivity : 0 < 2 * π / 3)
    · exact (by positivity : 0 < 2 * π / 3)
  arc_sum := by
    rw [Fin.sum_univ_four]
    change π / 12 + 7 * π / 12 + 2 * π / 3 + 2 * π / 3 = 2 * π
    ring

/-- **Erratum counterexample 2 (`brahma.tex` lines 343--344)**: starting from the strictly interior
cyclic quadrilateral `nearEquilateralQuad = (π/12, 7π/12, 2π/3, 2π/3)`, Phase 1 ends at `n = 0` on
`q₁ = (5π/24, 11π/24, 19π/24, 13π/24)` (`1 < φ`), `q₁` has strictly unique longest diagonal
`1–3` (`d₀₂ < d₁₃`), `q₂ = perpStep q₁ = (3π/8, 5π/8, 5π/8, 3π/8)` has strictly unique longest
diagonal `0–2` (`d₁₃ < d₀₂`) and is distinct from `q₁` and `MarkedTriangle.square`, and
`q₃ = perpStep q₂ = MarkedTriangle.square`, so the algorithm visits **3** perpendicular-diagonal
quadrilaterals (refuting `"one or two"`). -/
theorem nearEquilateralQuad_three_perpDiag_quads :
    let m := MarkedTriangle.ofCoords nearEquilateralQuad
    let q₁ := morphMaxDiagAngle (algoPhaseOneStep^[0] m)
    let q₂ := perpStep q₁
    let q₃ := perpStep q₂
    1 < phi q₁ ∧ q₁.IsInterior ∧ HasPerpDiagonals q₁ ∧ q₁ ≠ MarkedTriangle.square ∧
      Real.sin ((q₁.arc 0 + q₁.arc 1) / 2) ^ 2 < Real.sin ((q₁.arc 1 + q₁.arc 2) / 2) ^ 2 ∧
      q₂.IsInterior ∧ HasPerpDiagonals q₂ ∧ q₂ ≠ MarkedTriangle.square ∧ q₂ ≠ q₁ ∧
      Real.sin ((q₂.arc 1 + q₂.arc 2) / 2) ^ 2 < Real.sin ((q₂.arc 0 + q₂.arc 1) / 2) ^ 2 ∧
      q₃ = MarkedTriangle.square ∧ ¬(q₁ = MarkedTriangle.square ∨ q₂ = MarkedTriangle.square) := by
  dsimp only [Function.iterate_zero, id_eq]
  set m := MarkedTriangle.ofCoords nearEquilateralQuad
  set q₁ := morphMaxDiagAngle m
  have hm_arc : ∀ i : Fin 4, m.arc i = nearEquilateralQuad.arc i := MarkedTriangle.ofCoords_arc _
  have hle : m.arc 0 + m.arc 2 ≤ π := by
    rw [hm_arc 0, hm_arc 2]; change π / 12 + 2 * π / 3 ≤ π; linarith [Real.pi_pos]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := morphMaxDiagAngle_arc_of_le hle
  have hmin : min (min (m.arc 1) (m.arc 3)) ((π - (m.arc 0 + m.arc 2)) / 2) = π / 8 := by
    rw [hm_arc 0, hm_arc 1, hm_arc 2, hm_arc 3]
    change min (min (7 * π / 12) (2 * π / 3)) ((π - (π / 12 + 2 * π / 3)) / 2) = π / 8
    rw [min_eq_right (le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))]
    ring
  rw [hmin] at ha0 ha1 ha2 ha3
  have hq1_0 : q₁.arc 0 = 5 * π / 24 := by
    rw [ha0, hm_arc 0]; change π / 12 + π / 8 = 5 * π / 24; ring
  have hq1_1 : q₁.arc 1 = 11 * π / 24 := by
    rw [ha1, hm_arc 1]; change 7 * π / 12 - π / 8 = 11 * π / 24; ring
  have hq1_2 : q₁.arc 2 = 19 * π / 24 := by
    rw [ha2, hm_arc 2]; change 2 * π / 3 + π / 8 = 19 * π / 24; ring
  have hq1_3 : q₁.arc 3 = 13 * π / 24 := by
    rw [ha3, hm_arc 3]; change 2 * π / 3 - π / 8 = 13 * π / 24; ring
  have hq1_int : q₁.IsInterior :=
    (MarkedTriangle.isInterior_def _).mpr fun i ↦ by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;>
        [rw [hq1_0]; rw [hq1_1]; rw [hq1_2]; rw [hq1_3]] <;> positivity
  have hq1_perp : HasPerpDiagonals q₁ := by
    rw [hasPerpDiagonals_def, hq1_0, hq1_2]; ring
  have hq1_phi : 1 < phi q₁ := one_lt_phi_of_hasPerpDiagonals_of_interior hq1_perp hq1_int
  have hq1_ne : q₁ ≠ MarkedTriangle.square := fun h ↦ by
    have := congrArg (fun x : MarkedTriangle ↦ x.arc 0) h
    rw [hq1_0, MarkedTriangle.square_arc] at this
    linarith [Real.pi_pos]
  have hdiag1 :
      Real.sin ((q₁.arc 0 + q₁.arc 1) / 2) ^ 2 < Real.sin ((q₁.arc 1 + q₁.arc 2) / 2) ^ 2 := by
    rw [show (q₁.arc 0 + q₁.arc 1) / 2 = π / 3 by rw [hq1_0, hq1_1]; ring,
      show (q₁.arc 1 + q₁.arc 2) / 2 = 5 * π / 8 by rw [hq1_1, hq1_2]; ring,
      show (5 * π / 8 : ℝ) = π - 3 * π / 8 by ring, Real.sin_pi_sub]
    have hlt_sin : Real.sin (π / 3) < Real.sin (3 * π / 8) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hs_pos : 0 < Real.sin (π / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith
  have hrec1 : recutLongestDiag q₁ = q₁.recut13 := by
    dsimp only [recutLongestDiag]
    split_ifs with h
    · exact absurd h (not_le.mpr hdiag1)
    · rfl
  have hq2_eq : perpStep q₁ = morphMaxDiagAngle q₁.recut13 := by rw [perpStep, hrec1]
  obtain ⟨hq2_int, hq2_perp, hq2_0', hq2_1', hq2_2', hq2_3'⟩ :=
    morphMaxDiagAngle_recut13_of_hasPerpDiagonals hq1_int hq1_perp
  rw [← hq2_eq] at hq2_int hq2_perp hq2_0' hq2_1' hq2_2' hq2_3'
  have hq2_0 : (perpStep q₁).arc 0 = 3 * π / 8 := by rw [hq2_0', hq1_0, hq1_3]; ring
  have hq2_1 : (perpStep q₁).arc 1 = 5 * π / 8 := by rw [hq2_1', hq1_1, hq1_2]; ring
  have hq2_2 : (perpStep q₁).arc 2 = 5 * π / 8 := by rw [hq2_2', hq1_0, hq1_3]; ring
  have hq2_ne_sq : perpStep q₁ ≠ MarkedTriangle.square := fun h ↦ by
    have := congrArg (fun x : MarkedTriangle ↦ x.arc 0) h
    rw [hq2_0, MarkedTriangle.square_arc] at this
    linarith [Real.pi_pos]
  have hq2_ne_q1 : perpStep q₁ ≠ q₁ := fun h ↦ by
    have := congrArg (fun x : MarkedTriangle ↦ x.arc 0) h
    rw [hq2_0, hq1_0] at this
    linarith [Real.pi_pos]
  have hdiag2 : Real.sin (((perpStep q₁).arc 1 + (perpStep q₁).arc 2) / 2) ^ 2 <
      Real.sin (((perpStep q₁).arc 0 + (perpStep q₁).arc 1) / 2) ^ 2 := by
    rw [show ((perpStep q₁).arc 0 + (perpStep q₁).arc 1) / 2 = π / 2 by rw [hq2_0, hq2_1]; ring,
      show ((perpStep q₁).arc 1 + (perpStep q₁).arc 2) / 2 = 5 * π / 8 by rw [hq2_1, hq2_2]; ring,
      Real.sin_pi_div_two, one_pow, show (5 * π / 8 : ℝ) = π - 3 * π / 8 by ring, Real.sin_pi_sub]
    exact sin_sq_lt_one_of_ne_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hq3_eq : perpStep (perpStep q₁) = MarkedTriangle.square := by
    rcases perpStep_of_normal_form hq2_int hq2_perp
        (Or.inr (by rw [hq2_0, hq2_1]; ring)) with h | h
    · exact absurd h hq2_ne_sq
    · exact h
  exact ⟨hq1_phi, hq1_int, hq1_perp, hq1_ne, hdiag1, hq2_int, hq2_perp, hq2_ne_sq, hq2_ne_q1,
    hdiag2, hq3_eq, not_or.mpr ⟨hq1_ne, hq2_ne_sq⟩⟩

end Papers.arxiv_2201_07743
