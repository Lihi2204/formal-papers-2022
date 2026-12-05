module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v1), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12423.ConvexPolyarcAreas
public import Papers.arxiv_2212_12423.Polyarcs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The Barley-Field and the Ox-Eye

Formalization of Sections 3.1 ("A barley-field", SMT No. 3, Lines 16–18) and 3.2 ("An ox-eye",
SMT No. 3, Lines 19–21) of Nasser Heydari and Kazuo Muroi, *Circular Figures in Elamite
Mathematics* (`arXiv:2212.12423v1`), on canonical planar sets in `EuclideanSpace ℝ (Fin 2)`:

* **Section 3.1 (Barley-field, –)**:
  - `barleyField`: regular convex 2-arc (`quarterLens c r θ₀ = regularConvexPolyarc 2 c r θ₀`)
    formed by two circles of radius $r$ separating one-fourth of each other's circumference
    ($a = \pi r / 2$).
  - `barleyRadius` (: $r = \frac{2a}{\pi}$),
    `barleyHalfLength` (: $x = \frac{\sqrt{2}a}{\pi}$),
    `barleyHalfWidth` (: $y = \frac{2 - \sqrt{2}}{\pi} a$),
    `barleyLength` ($2x = \frac{2\sqrt{2}a}{\pi}$),
    `barleyWidth` ($2y = \frac{2(2 - \sqrt{2})a}{\pi}$), and
    `barleyArea` (: $S_\Sigma = \frac{2(\pi - 2)a^2}{\pi^2}$), with positivity
    `barleyArea_pos`.
  - Exact Euclidean distances, right-angle symmetry
    (`barleyField_length_width_and_right_angles`), quadrant-minus-triangle derivation
    (`barleyArea_eq_sub`), planar Lebesgue area (`measureReal_barleyField`,
    `measureReal_barleyField_of_arc`), and specialization $n = 2$ of `convexPolyarcArea`.
* **Section 3.2 (Ox-eye, –)**:
  - `oxEye`: intersection of two closed disks of radius $r$ whose centers lie at distance $r$ from
    each other, separating one-third of each other's circumference ($a = 2\pi r / 3$).
  - `oxEyeRadius` (: $r = \frac{3a}{2\pi}$),
    `oxEyeHalfWidth` (: $y = \frac{3a}{4\pi}$),
    `oxEyeHalfLength` (: $x = \frac{3\sqrt{3}a}{4\pi}$),
    `oxEyeWidth` and `oxEyeLength`, and
    `oxEyeArea` (:
    $S_\Pi = \left(\frac{3}{2\pi} - \frac{9\sqrt{3}}{8\pi^2}\right)a^2$), with positivity
    `oxEyeArea_pos`.
  - Convexity (`oxEye_convex`), non-emptiness (`oxEye_nonempty`), equilateral triangle distances
    and $60^\circ$/$120^\circ$ angles (`oxEye_equilateral_vertices`, `oxEye_angles`),
    perpendicularity and length/width geometry (`oxEye_length_width_and_perp`),
    sector-minus-triangle derivation (`oxEyeArea_eq_sub`), and planar Lebesgue area
    (`measureReal_oxEye`, `measureReal_oxEye_of_arc`).

## Main declarations

* `Papers.arxiv_2212_12423.barleyField`,
  `Papers.arxiv_2212_12423.barleyField_eq_regularConvexPolyarc`,
  `Papers.arxiv_2212_12423.barleyRadius`,
  `Papers.arxiv_2212_12423.barleyHalfLength`,
  `Papers.arxiv_2212_12423.barleyHalfWidth`,
  `Papers.arxiv_2212_12423.barleyLength`,
  `Papers.arxiv_2212_12423.barleyWidth`,
  `Papers.arxiv_2212_12423.barleyArea`,
  `Papers.arxiv_2212_12423.barleyArea_pos`,
  `Papers.arxiv_2212_12423.barleyField_key_points`,
  `Papers.arxiv_2212_12423.barleyField_length_width_and_right_angles`,
  `Papers.arxiv_2212_12423.barleyArea_eq_sub`,
  `Papers.arxiv_2212_12423.barleyArea_of_radius`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_two_eq_barleyArea`,
  `Papers.arxiv_2212_12423.measureReal_barleyField`,
  `Papers.arxiv_2212_12423.measureReal_barleyField_of_arc`.
* `Papers.arxiv_2212_12423.oxEye`,
  `Papers.arxiv_2212_12423.oxEye_convex`,
  `Papers.arxiv_2212_12423.oxEye_nonempty`,
  `Papers.arxiv_2212_12423.oxEyeRadius`,
  `Papers.arxiv_2212_12423.oxEyeHalfWidth`,
  `Papers.arxiv_2212_12423.oxEyeHalfLength`,
  `Papers.arxiv_2212_12423.oxEyeWidth`,
  `Papers.arxiv_2212_12423.oxEyeLength`,
  `Papers.arxiv_2212_12423.oxEyeArea`,
  `Papers.arxiv_2212_12423.oxEyeArea_pos`,
  `Papers.arxiv_2212_12423.oxEye_dimensions_of_arc`,
  `Papers.arxiv_2212_12423.oxEye_equilateral_vertices`,
  `Papers.arxiv_2212_12423.oxEye_angles`,
  `Papers.arxiv_2212_12423.oxEye_length_width_and_perp`,
  `Papers.arxiv_2212_12423.oxEyeArea_eq_sub`,
  `Papers.arxiv_2212_12423.oxEyeArea_of_radius`,
  `Papers.arxiv_2212_12423.measureReal_oxEye`,
  `Papers.arxiv_2212_12423.measureReal_oxEye_of_arc`.

## Source correspondence

* `CircularFigures.tex` (`arXiv:2212.12423v1`, `\S 3.1`–`\S 3.2`):
  - : `barleyRadius`, `barleyRadius_of_arc`.
  - : `barleyHalfLength`, `barleyHalfLength_of_arc`, `barleyLength`,
    `barleyField_length_width_and_right_angles`.
  - : `barleyHalfWidth`, `barleyHalfWidth_of_arc`, `barleyWidth`,
    `barleyField_length_width_and_right_angles`.
  -  (lines 392–398): `barleyArea`, `barleyArea_pos`, `barleyArea_eq_sub`,
    `barleyArea_of_radius`, `convexPolyarcArea_two_eq_barleyArea`, `measureReal_barleyField`,
    `measureReal_barleyField_of_arc`.
  - Figures 2–3 (lines 436, 448–449): `oxEye`, `oxEye_convex`, `oxEye_nonempty`,
    `oxEye_equilateral_vertices`, `oxEye_angles`.
  - : `oxEyeRadius`, `oxEye_dimensions_of_arc`.
  - : `oxEyeHalfWidth`, `oxEye_dimensions_of_arc`.
  - : `oxEyeHalfLength`, `oxEye_dimensions_of_arc`.
  - : `oxEyeWidth`, `oxEyeLength`, `oxEye_dimensions_of_arc`,
    `oxEye_length_width_and_perp`.
  - : `oxEyeArea`, `oxEyeArea_pos`, `oxEyeArea_eq_sub`, `oxEyeArea_of_radius`,
    `measureReal_oxEye`, `measureReal_oxEye_of_arc`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Set
open scoped Real RealInnerProductSpace

/-! ### Section 3.1: A Barley-Field -/

section BarleyField

/-- Planar barley-field figure (quarter-circle convex lens) centered at `c`, of constructive
radius `r` and axis angle `θ₀` (`\S 3.1`, Figure 1). -/
noncomputable def barleyField (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  quarterLens c r θ₀

/-- Definitional unfolding of `barleyField`. -/
theorem barleyField_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    barleyField c r θ₀ = quarterLens c r θ₀ := rfl

/-- The barley-field coincides with the regular convex 2-arc `regularConvexPolyarc 2 c r θ₀`
(`\S 3.1`, line 348). -/
theorem barleyField_eq_regularConvexPolyarc (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    barleyField c r θ₀ = regularConvexPolyarc 2 c r θ₀ := by
  have h := regularConvexPolyarc_two_mul_eq_iInter_quarterLens (m := 1) le_rfl c r θ₀
  rw [Nat.mul_one] at h
  have hi : (⋂ j : Fin 1, quarterLens c r (θ₀ + Real.pi * (j : ℕ) / (1 : ℕ))) =
      quarterLens c r θ₀ := by
    ext p
    simp
  rw [hi] at h
  exact h.symm

/-- Constructive circle radius $r = \frac{2a}{\pi}$ of a barley-field with quarter-circumference
arc length $a$ (`\S 3.1`, ). -/
noncomputable def barleyRadius (a : ℝ) : ℝ :=
  2 * a / Real.pi

/-- Definitional unfolding of `barleyRadius`. -/
theorem barleyRadius_def (a : ℝ) : barleyRadius a = 2 * a / Real.pi := rfl

/-- Half-length $x = \frac{\sqrt{2} a}{\pi}$ of a barley-field (`\S 3.1`, ). -/
noncomputable def barleyHalfLength (a : ℝ) : ℝ :=
  Real.sqrt 2 * a / Real.pi

/-- Definitional unfolding of `barleyHalfLength`. -/
theorem barleyHalfLength_def (a : ℝ) : barleyHalfLength a = Real.sqrt 2 * a / Real.pi := rfl

/-- Full vertex-to-vertex length $\overline{DB} = 2x = \frac{2\sqrt{2} a}{\pi}$ of a barley-field
(`\S 3.1`, line 406). -/
noncomputable def barleyLength (a : ℝ) : ℝ :=
  2 * barleyHalfLength a

/-- Definitional unfolding of `barleyLength`. -/
theorem barleyLength_def (a : ℝ) : barleyLength a = 2 * barleyHalfLength a := rfl

/-- Half-width $y = \left(\frac{2 - \sqrt{2}}{\pi}\right) a$ of a barley-field (`\S 3.1`,
). -/
noncomputable def barleyHalfWidth (a : ℝ) : ℝ :=
  (2 - Real.sqrt 2) / Real.pi * a

/-- Definitional unfolding of `barleyHalfWidth`. -/
theorem barleyHalfWidth_def (a : ℝ) : barleyHalfWidth a = (2 - Real.sqrt 2) / Real.pi * a := rfl

/-- Full midpoint-to-midpoint width $\overline{EF} = 2y = \frac{2(2 - \sqrt{2}) a}{\pi}$ of a
barley-field (`\S 3.1`, line 409). -/
noncomputable def barleyWidth (a : ℝ) : ℝ :=
  2 * barleyHalfWidth a

/-- Definitional unfolding of `barleyWidth`. -/
theorem barleyWidth_def (a : ℝ) : barleyWidth a = 2 * barleyHalfWidth a := rfl

/-- Exact area $S_\Sigma = \frac{2(\pi - 2) a^2}{\pi^2}$ of a barley-field with arc length $a$
(`\S 3.1`, ). -/
noncomputable def barleyArea (a : ℝ) : ℝ :=
  2 * (Real.pi - 2) * a ^ 2 / Real.pi ^ 2

/-- Definitional unfolding of `barleyArea`. -/
theorem barleyArea_def (a : ℝ) : barleyArea a = 2 * (Real.pi - 2) * a ^ 2 / Real.pi ^ 2 := rfl

/-- Positivity of `barleyArea a` for any nonzero arc length `a ≠ 0` (`\S 3.1`, ). -/
theorem barleyArea_pos {a : ℝ} (ha : a ≠ 0) : 0 < barleyArea a := by
  have hpi2 : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  rw [barleyArea_def]
  positivity

/-- When $a = \frac{\pi r}{2}$, `barleyRadius a = r`. -/
theorem barleyRadius_of_arc (r : ℝ) : barleyRadius (Real.pi * r / 2) = r := by
  rw [barleyRadius_def]
  field_simp [Real.pi_ne_zero]

/-- When $a = \frac{\pi r}{2}$, `barleyHalfLength a = r / Real.sqrt 2`. -/
theorem barleyHalfLength_of_arc (r : ℝ) :
    barleyHalfLength (Real.pi * r / 2) = r / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [barleyHalfLength_def]
  field_simp [Real.pi_ne_zero, hsq]
  rw [h2]
  ring

/-- When $a = \frac{\pi r}{2}$, `barleyHalfWidth a = r - r / Real.sqrt 2`. -/
theorem barleyHalfWidth_of_arc (r : ℝ) :
    barleyHalfWidth (Real.pi * r / 2) = r - r / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [barleyHalfWidth_def]
  field_simp [Real.pi_ne_zero, hsq]
  ring_nf
  rw [h2]
  ring

/-- Radius-length-width relation $r = x + y$ and Pythagorean relation $2 x^2 = r^2$ (`\S 3.1`,
lines 373 and 381). -/
theorem barley_radius_eq_halfLength_add_halfWidth (a : ℝ) :
    barleyRadius a = barleyHalfLength a + barleyHalfWidth a ∧
      2 * barleyHalfLength a ^ 2 = barleyRadius a ^ 2 := by
  rw [barleyRadius_def, barleyHalfLength_def, barleyHalfWidth_def]
  refine ⟨?_, ?_⟩
  · field_simp [Real.pi_ne_zero]
    ring
  · field_simp [Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Geometric incidence of the barley-field vertices
$D, B = c \pm x\,\mathrm{unitDir}(\theta_0 + \pi/2)$ and arc midpoints
$E, F = c \pm y\,\mathrm{unitDir}(\theta_0)$ relative to centers
$A, C = c \mp x\,\mathrm{unitDir}(\theta_0)$ (`\S 3.1`, Figure 1). -/
theorem barleyField_key_points {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let x := r / Real.sqrt 2
    let y := r - x
    let pA := c - x • unitDir θ₀
    let pC := c + x • unitDir θ₀
    let pD := c + x • unitDir (θ₀ + Real.pi / 2)
    let pB := c - x • unitDir (θ₀ + Real.pi / 2)
    let pE := c - y • unitDir θ₀
    let pF := c + y • unitDir θ₀
    dist pA pD = r ∧ dist pA pB = r ∧ dist pC pD = r ∧ dist pC pB = r ∧
      dist pA pF = r ∧ dist pC pE = r ∧
      pD ∈ barleyField c r θ₀ ∧ pB ∈ barleyField c r θ₀ ∧
      pE ∈ barleyField c r θ₀ ∧ pF ∈ barleyField c r θ₀ := by
  dsimp only
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hx_nonneg : 0 ≤ r / Real.sqrt 2 := div_nonneg hr.le (Real.sqrt_nonneg 2)
  have hy_nonneg : 0 ≤ r - r / Real.sqrt 2 := by
    rw [sub_nonneg, div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have horth : ⟪unitDir θ₀, unitDir (θ₀ + Real.pi / 2)⟫ = 0 := by
    rw [inner_unitDir_unitDir, show θ₀ - (θ₀ + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have hdiag : ∀ (s₁ s₂ : ℝ), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      dist (c + (s₁ * (r / Real.sqrt 2)) • unitDir θ₀)
        (c + (s₂ * (r / Real.sqrt 2)) • unitDir (θ₀ + Real.pi / 2)) = r := by
    intro s₁ s₂ hs₁ hs₂
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul,
      norm_unitDir, norm_unitDir, mul_one, mul_one, inner_smul_left, inner_smul_right,
      horth, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [mul_zero, sub_zero]
    have hxsq : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (s₁ * (r / Real.sqrt 2)) ^ 2 + (s₂ * (r / Real.sqrt 2)) ^ 2
        = (s₁ ^ 2 + s₂ ^ 2) * (r / Real.sqrt 2) ^ 2 := by ring
      _ = (1 + 1) * (r ^ 2 / 2) := by rw [hs₁, hs₂, hxsq]
      _ = r ^ 2 := by ring
  have hAD : dist (c - (r / Real.sqrt 2) • unitDir θ₀)
      (c + (r / Real.sqrt 2) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hdiag (-1) 1 (by norm_num) (by norm_num)
  have hAB : dist (c - (r / Real.sqrt 2) • unitDir θ₀)
      (c - (r / Real.sqrt 2) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hdiag (-1) (-1) (by norm_num) (by norm_num)
  have hCD : dist (c + (r / Real.sqrt 2) • unitDir θ₀)
      (c + (r / Real.sqrt 2) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa using hdiag 1 1 (by norm_num) (by norm_num)
  have hCB : dist (c + (r / Real.sqrt 2) • unitDir θ₀)
      (c - (r / Real.sqrt 2) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hdiag 1 (-1) (by norm_num) (by norm_num)
  have hAF : dist (c - (r / Real.sqrt 2) • unitDir θ₀)
      (c + (r - r / Real.sqrt 2) • unitDir θ₀) = r := by
    rw [dist_eq_norm, show (c - (r / Real.sqrt 2) • unitDir θ₀) -
      (c + (r - r / Real.sqrt 2) • unitDir θ₀) = (-r) • unitDir θ₀ by module,
      norm_smul, norm_neg, Real.norm_of_nonneg hr.le, norm_unitDir, mul_one]
  have hCE : dist (c + (r / Real.sqrt 2) • unitDir θ₀)
      (c - (r - r / Real.sqrt 2) • unitDir θ₀) = r := by
    rw [dist_eq_norm, show (c + (r / Real.sqrt 2) • unitDir θ₀) -
      (c - (r - r / Real.sqrt 2) • unitDir θ₀) = r • unitDir θ₀ by module,
      norm_smul, Real.norm_of_nonneg hr.le, norm_unitDir, mul_one]
  have hAE : dist (c - (r / Real.sqrt 2) • unitDir θ₀)
      (c - (r - r / Real.sqrt 2) • unitDir θ₀) ≤ r := by
    rw [dist_eq_norm, show (c - (r / Real.sqrt 2) • unitDir θ₀) -
      (c - (r - r / Real.sqrt 2) • unitDir θ₀) = (r - 2 * (r / Real.sqrt 2)) • unitDir θ₀ by
        module,
      norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hCF : dist (c + (r / Real.sqrt 2) • unitDir θ₀)
      (c + (r - r / Real.sqrt 2) • unitDir θ₀) ≤ r := by
    rw [dist_eq_norm, show (c + (r / Real.sqrt 2) • unitDir θ₀) -
      (c + (r - r / Real.sqrt 2) • unitDir θ₀) = (2 * (r / Real.sqrt 2) - r) • unitDir θ₀ by
        module,
      norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨hAD, hAB, hCD, hCB, hAF, hCE, ?_, ?_, ?_, ?_⟩
  · rw [barleyField_def, quarterLens_def, Set.mem_inter_iff, Metric.mem_closedBall,
      Metric.mem_closedBall, dist_comm]
    refine ⟨hCD.le, ?_⟩
    rw [dist_comm]
    exact hAD.le
  · rw [barleyField_def, quarterLens_def, Set.mem_inter_iff, Metric.mem_closedBall,
      Metric.mem_closedBall, dist_comm]
    refine ⟨hCB.le, ?_⟩
    rw [dist_comm]
    exact hAB.le
  · rw [barleyField_def, quarterLens_def, Set.mem_inter_iff, Metric.mem_closedBall,
      Metric.mem_closedBall, dist_comm]
    refine ⟨hCE.le, ?_⟩
    rw [dist_comm]
    exact hAE
  · rw [barleyField_def, quarterLens_def, Set.mem_inter_iff, Metric.mem_closedBall,
      Metric.mem_closedBall, dist_comm]
    refine ⟨hCF, ?_⟩
    rw [dist_comm]
    exact hAF.le

/-- Full vertex-to-vertex length $\overline{DB} = 2x$, midpoint-to-midpoint width
$\overline{EF} = 2y$, and right angles at $A$, $C$, and $H = c$ in `barleyField c r θ₀`
(`\S 3.1`, Figure 1, lines 359–386). -/
theorem barleyField_length_width_and_right_angles
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let x := r / Real.sqrt 2
    let y := r - x
    let pA := c - x • unitDir θ₀
    let pC := c + x • unitDir θ₀
    let pD := c + x • unitDir (θ₀ + Real.pi / 2)
    let pB := c - x • unitDir (θ₀ + Real.pi / 2)
    let pE := c - y • unitDir θ₀
    let pF := c + y • unitDir θ₀
    dist pD pB = barleyLength (Real.pi * r / 2) ∧
      dist pE pF = barleyWidth (Real.pi * r / 2) ∧
      ⟪pD - pA, pB - pA⟫ = 0 ∧
      ⟪pD - pC, pB - pC⟫ = 0 ∧
      ⟪pD - c, pF - c⟫ = 0 := by
  dsimp only
  set u := unitDir θ₀
  set v := unitDir (θ₀ + Real.pi / 2)
  set x := r / Real.sqrt 2
  set y := r - x
  have hx_nonneg : 0 ≤ x := div_nonneg hr.le (Real.sqrt_nonneg 2)
  have hy_nonneg : 0 ≤ y := by
    dsimp only [y, x]
    rw [sub_nonneg, div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hu_norm : ‖u‖ = 1 := norm_unitDir θ₀
  have hv_norm : ‖v‖ = 1 := norm_unitDir (θ₀ + Real.pi / 2)
  have huv_orth : ⟪u, v⟫ = 0 := by
    dsimp only [u, v]
    rw [inner_unitDir_unitDir, show θ₀ - (θ₀ + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have hvu_orth : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv_orth]
  have hDB : dist (c + x • v) (c - x • v) = barleyLength (Real.pi * r / 2) := by
    rw [barleyLength_def, barleyHalfLength_of_arc, dist_eq_norm,
      show (c + x • v) - (c - x • v) = (2 * x) • v by module,
      norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hEF : dist (c - y • u) (c + y • u) = barleyWidth (Real.pi * r / 2) := by
    rw [barleyWidth_def, barleyHalfWidth_of_arc, dist_eq_norm,
      show (c - y • u) - (c + y • u) = (-(2 * y)) • u by module,
      norm_smul, norm_neg, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hA : ⟪(c + x • v) - (c - x • u), (c - x • v) - (c - x • u)⟫ = 0 := by
    rw [show (c + x • v) - (c - x • u) = x • v + x • u by module,
      show (c - x • v) - (c - x • u) = (-x) • v + x • u by module,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      huv_orth, hvu_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm]
    simp only [RCLike.conj_to_real]
    ring
  have hC : ⟪(c + x • v) - (c + x • u), (c - x • v) - (c + x • u)⟫ = 0 := by
    rw [show (c + x • v) - (c + x • u) = x • v + (-x) • u by module,
      show (c - x • v) - (c + x • u) = (-x) • v + (-x) • u by module,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      huv_orth, hvu_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm]
    simp only [RCLike.conj_to_real]
    ring
  have hH : ⟪(c + x • v) - c, (c + y • u) - c⟫ = 0 := by
    rw [show (c + x • v) - c = x • v by module,
      show (c + y • u) - c = y • u by module,
      inner_smul_left, inner_smul_right, hvu_orth, mul_zero, mul_zero]
  exact ⟨hDB, hEF, hA, hC, hH⟩

/-- Quadrant-minus-triangle derivation of `barleyArea` (`\S 3.1`, lines 392–398,
): $2\left(\frac{1}{4}\pi r^2 - \frac{r^2}{2}\right) =
\frac{2(\pi - 2)a^2}{\pi^2} = S_\Sigma$. -/
theorem barleyArea_eq_sub (a : ℝ) :
    2 * ((1 / 4 : ℝ) * Real.pi * barleyRadius a ^ 2 - barleyRadius a ^ 2 / 2) =
      barleyArea a := by
  rw [barleyRadius_def, barleyArea_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- In terms of radius $r$, `barleyArea (Real.pi * r / 2) = (Real.pi / 2 - 1) * r ^ 2`
(`\S 3.1`, line 395 and ). -/
theorem barleyArea_of_radius (r : ℝ) :
    barleyArea (Real.pi * r / 2) = (Real.pi / 2 - 1) * r ^ 2 := by
  rw [barleyArea_def]
  field_simp [Real.pi_ne_zero]

/-- Setting $n = 2$ in `convexPolyarcArea` yields `barleyArea`
(`\S 3.1`, line 403). -/
theorem convexPolyarcArea_two_eq_barleyArea (r : ℝ) :
    convexPolyarcArea 2 r = barleyArea (Real.pi * r / 2) := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [convexPolyarcArea_def, barleyArea_of_radius]
  simp only [Nat.cast_ofNat, Real.sin_pi_div_two, Real.cos_pi_div_two,
    show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
  norm_num
  have h1 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hsq]
    exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h1, ← Real.sin_pi_div_four,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- Exact planar Lebesgue area of `barleyField c r θ₀` (`\S 3.1`, ). -/
theorem measureReal_barleyField (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    volume.real (barleyField c r θ₀) = barleyArea (Real.pi * r / 2) := by
  rw [barleyField_eq_regularConvexPolyarc, measureReal_regularConvexPolyarc le_rfl c hr θ₀,
    convexPolyarcArea_two_eq_barleyArea]

/-- Exact planar Lebesgue area of `barleyField c (barleyRadius a) θ₀` in terms of the arc
length $a > 0$ (`\S 3.1`, ). -/
theorem measureReal_barleyField_of_arc (c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 < a)
    (θ₀ : ℝ) :
    volume.real (barleyField c (barleyRadius a) θ₀) = barleyArea a := by
  have hr : 0 < barleyRadius a := by
    rw [barleyRadius_def]
    positivity
  have ha_eq : Real.pi * barleyRadius a / 2 = a := by
    rw [barleyRadius_def]
    field_simp [Real.pi_ne_zero]
  rw [measureReal_barleyField c hr θ₀, ha_eq]

end BarleyField

/-! ### Section 3.2: An Ox-Eye -/

section OxEye

/-- Planar ox-eye figure $\Pi$: intersection of two closed disks of radius $r$ whose centers
$c \pm \frac{r}{2} \mathrm{unitDir}(\theta_0)$ lie at distance $r$ from each other, separating
one-third of each other's circumference (`\S 3.2`, Figures 2–3). -/
noncomputable def oxEye (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (c + (r / 2) • unitDir θ₀) r ∩
    Metric.closedBall (c - (r / 2) • unitDir θ₀) r

/-- Definitional unfolding of `oxEye`. -/
theorem oxEye_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    oxEye c r θ₀ =
      Metric.closedBall (c + (r / 2) • unitDir θ₀) r ∩
        Metric.closedBall (c - (r / 2) • unitDir θ₀) r := rfl

/-- The ox-eye figure `oxEye c r θ₀` is convex (`\S 3.2`, Figure 2). -/
theorem oxEye_convex (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) : Convex ℝ (oxEye c r θ₀) := by
  rw [oxEye_def]
  exact (convex_closedBall _ r).inter (convex_closedBall _ r)

/-- For `0 ≤ r`, the ox-eye figure `oxEye c r θ₀` is non-empty (containing `c`) (`\S 3.2`,
Figure 2). -/
theorem oxEye_nonempty (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (oxEye c r θ₀).Nonempty := by
  have hd_nonneg : 0 ≤ r / 2 := div_nonneg hr (by norm_num)
  have hd_le : r / 2 ≤ r := by linarith
  refine ⟨c, ?_⟩
  rw [oxEye_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall]
  constructor
  · rwa [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg hd_nonneg]
  · rwa [dist_eq_norm, sub_sub_cancel, norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg hd_nonneg]

/-- Constructive circle radius $r = \frac{3a}{2\pi}$ of an ox-eye with one-third-circumference
arc length $a$ (`\S 3.2`, ). -/
noncomputable def oxEyeRadius (a : ℝ) : ℝ :=
  3 * a / (2 * Real.pi)

/-- Definitional unfolding of `oxEyeRadius`. -/
theorem oxEyeRadius_def (a : ℝ) : oxEyeRadius a = 3 * a / (2 * Real.pi) := rfl

/-- Half-width $y = \frac{3a}{4\pi}$ of an ox-eye (`\S 3.2`, ). -/
noncomputable def oxEyeHalfWidth (a : ℝ) : ℝ :=
  3 * a / (4 * Real.pi)

/-- Definitional unfolding of `oxEyeHalfWidth`. -/
theorem oxEyeHalfWidth_def (a : ℝ) : oxEyeHalfWidth a = 3 * a / (4 * Real.pi) := rfl

/-- Half-length $x = \frac{3\sqrt{3} a}{4\pi}$ of an ox-eye (`\S 3.2`, ). -/
noncomputable def oxEyeHalfLength (a : ℝ) : ℝ :=
  3 * Real.sqrt 3 * a / (4 * Real.pi)

/-- Definitional unfolding of `oxEyeHalfLength`. -/
theorem oxEyeHalfLength_def (a : ℝ) :
    oxEyeHalfLength a = 3 * Real.sqrt 3 * a / (4 * Real.pi) := rfl

/-- Full width $\overline{AC} = 2y = \frac{3a}{2\pi}$ of an ox-eye (`\S 3.2`,
). -/
noncomputable def oxEyeWidth (a : ℝ) : ℝ :=
  2 * oxEyeHalfWidth a

/-- Definitional unfolding of `oxEyeWidth`. -/
theorem oxEyeWidth_def (a : ℝ) : oxEyeWidth a = 2 * oxEyeHalfWidth a := rfl

/-- Full length $\overline{BD} = 2x = \frac{3\sqrt{3} a}{2\pi}$ of an ox-eye (`\S 3.2`,
). -/
noncomputable def oxEyeLength (a : ℝ) : ℝ :=
  2 * oxEyeHalfLength a

/-- Definitional unfolding of `oxEyeLength`. -/
theorem oxEyeLength_def (a : ℝ) : oxEyeLength a = 2 * oxEyeHalfLength a := rfl

/-- Exact area $S_\Pi = \left(\frac{3}{2\pi} - \frac{9\sqrt{3}}{8\pi^2}\right) a^2$ of an ox-eye
with arc length $a$ (`\S 3.2`, ). -/
noncomputable def oxEyeArea (a : ℝ) : ℝ :=
  (3 / (2 * Real.pi) - 9 * Real.sqrt 3 / (8 * Real.pi ^ 2)) * a ^ 2

/-- Definitional unfolding of `oxEyeArea`. -/
theorem oxEyeArea_def (a : ℝ) :
    oxEyeArea a = (3 / (2 * Real.pi) - 9 * Real.sqrt 3 / (8 * Real.pi ^ 2)) * a ^ 2 := rfl

/-- Positivity of `oxEyeArea a` for any nonzero arc length `a ≠ 0` (`\S 3.2`, ).
-/
theorem oxEyeArea_pos {a : ℝ} (ha : a ≠ 0) : 0 < oxEyeArea a := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hfac : oxEyeArea a =
      3 * (4 * Real.pi - 3 * Real.sqrt 3) / (8 * Real.pi ^ 2) * a ^ 2 := by
    rw [oxEyeArea_def]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hfac]
  have hnum : 0 < 4 * Real.pi - 3 * Real.sqrt 3 := by linarith
  positivity

/-- Verification of , , , and
 when $a = \frac{2\pi r}{3}$. -/
theorem oxEye_dimensions_of_arc (r : ℝ) :
    let a := 2 * Real.pi * r / 3
    oxEyeRadius a = r ∧ oxEyeHalfWidth a = r / 2 ∧
      oxEyeHalfLength a = Real.sqrt 3 / 2 * r ∧
      oxEyeWidth a = 3 * a / (2 * Real.pi) ∧
      oxEyeLength a = 3 * Real.sqrt 3 * a / (2 * Real.pi) := by
  dsimp only
  rw [oxEyeRadius_def, oxEyeHalfWidth_def, oxEyeHalfLength_def, oxEyeWidth_def, oxEyeLength_def,
    oxEyeHalfWidth_def, oxEyeHalfLength_def]
  refine ⟨by field_simp [Real.pi_ne_zero], by field_simp [Real.pi_ne_zero]; ring,
    by field_simp [Real.pi_ne_zero]; ring, by field_simp [Real.pi_ne_zero]; ring,
    by field_simp [Real.pi_ne_zero]; ring⟩

/-- Equilateral side-length property $\overline{AD} = \overline{AB} = \overline{CD} =
\overline{CB} = \overline{AC} = r$ and incidence of $A, B, C, D$ in `oxEye c r θ₀`
(`\S 3.2`, Figure 3). -/
theorem oxEye_equilateral_vertices {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let pA := c - (r / 2) • unitDir θ₀
    let pC := c + (r / 2) • unitDir θ₀
    let pD := c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    let pB := c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    dist pA pC = r ∧ dist pA pD = r ∧ dist pA pB = r ∧ dist pC pD = r ∧ dist pC pB = r ∧
      pA ∈ oxEye c r θ₀ ∧ pC ∈ oxEye c r θ₀ ∧ pD ∈ oxEye c r θ₀ ∧ pB ∈ oxEye c r θ₀ := by
  dsimp only
  have horth : ⟪unitDir θ₀, unitDir (θ₀ + Real.pi / 2)⟫ = 0 := by
    rw [inner_unitDir_unitDir, show θ₀ - (θ₀ + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have hAC : dist (c - (r / 2) • unitDir θ₀) (c + (r / 2) • unitDir θ₀) = r := by
    rw [dist_eq_norm, show (c - (r / 2) • unitDir θ₀) - (c + (r / 2) • unitDir θ₀) =
      (-r) • unitDir θ₀ by module, norm_smul, norm_neg, Real.norm_of_nonneg hr.le,
      norm_unitDir, mul_one]
  have hside : ∀ (s₁ s₂ : ℝ), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      dist (c + (s₁ * (r / 2)) • unitDir θ₀)
        (c + (s₂ * (Real.sqrt 3 / 2 * r)) • unitDir (θ₀ + Real.pi / 2)) = r := by
    intro s₁ s₂ hs₁ hs₂
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul,
      norm_unitDir, norm_unitDir, mul_one, mul_one, inner_smul_left, inner_smul_right,
      horth, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [mul_zero, sub_zero]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc (s₁ * (r / 2)) ^ 2 + (s₂ * (Real.sqrt 3 / 2 * r)) ^ 2
        = s₁ ^ 2 * (r ^ 2 / 4) + s₂ ^ 2 * (Real.sqrt 3 ^ 2 / 4 * r ^ 2) := by ring
      _ = 1 * (r ^ 2 / 4) + 1 * (3 / 4 * r ^ 2) := by rw [hs₁, hs₂, h3]
      _ = r ^ 2 := by ring
  have hAD : dist (c - (r / 2) • unitDir θ₀)
      (c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hside (-1) 1 (by norm_num) (by norm_num)
  have hAB : dist (c - (r / 2) • unitDir θ₀)
      (c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hside (-1) (-1) (by norm_num) (by norm_num)
  have hCD : dist (c + (r / 2) • unitDir θ₀)
      (c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa using hside 1 1 (by norm_num) (by norm_num)
  have hCB : dist (c + (r / 2) • unitDir θ₀)
      (c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) = r := by
    simpa [sub_eq_add_neg, neg_smul] using hside 1 (-1) (by norm_num) (by norm_num)
  refine ⟨hAC, hAD, hAB, hCD, hCB, ?_, ?_, ?_, ?_⟩
  · rw [oxEye_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall]
    exact ⟨hAC.le, by simp [hr.le]⟩
  · rw [oxEye_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall]
    refine ⟨by simp [hr.le], ?_⟩
    rw [dist_comm]
    exact hAC.le
  · rw [oxEye_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_comm]
    refine ⟨hCD.le, ?_⟩
    rw [dist_comm]
    exact hAD.le
  · rw [oxEye_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dist_comm]
    refine ⟨hCB.le, ?_⟩
    rw [dist_comm]
    exact hAB.le

/-- Equilateral interior angle ($60^\circ$) and central arc angle ($120^\circ$) inner-product
identities at vertex $A$ of `oxEye c r θ₀` (`\S 3.2`, Figure 3, lines 448–449):
$\langle D - A, C - A \rangle = \langle B - A, C - A \rangle = r^2 / 2$ and
$\langle D - A, B - A \rangle = -r^2 / 2$. -/
theorem oxEye_angles (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    let pA := c - (r / 2) • unitDir θ₀
    let pC := c + (r / 2) • unitDir θ₀
    let pD := c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    let pB := c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    ⟪pD - pA, pC - pA⟫ = r ^ 2 / 2 ∧
      ⟪pB - pA, pC - pA⟫ = r ^ 2 / 2 ∧
      ⟪pD - pA, pB - pA⟫ = -(r ^ 2 / 2) := by
  dsimp only
  set u := unitDir θ₀
  set v := unitDir (θ₀ + Real.pi / 2)
  have hu_norm : ‖u‖ = 1 := norm_unitDir θ₀
  have hv_norm : ‖v‖ = 1 := norm_unitDir (θ₀ + Real.pi / 2)
  have huv_orth : ⟪u, v⟫ = 0 := by
    dsimp only [u, v]
    rw [inner_unitDir_unitDir, show θ₀ - (θ₀ + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have hvu_orth : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv_orth]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hDAC : ⟪(c + (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u),
      (c + (r / 2) • u) - (c - (r / 2) • u)⟫ = r ^ 2 / 2 := by
    rw [show (c + (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u) =
          (r / 2) • u + (Real.sqrt 3 / 2 * r) • v by module,
      show (c + (r / 2) • u) - (c - (r / 2) • u) = r • u by module,
      inner_add_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hvu_orth, real_inner_self_eq_norm_sq, hu_norm]
    simp only [RCLike.conj_to_real]
    ring
  have hBAC : ⟪(c - (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u),
      (c + (r / 2) • u) - (c - (r / 2) • u)⟫ = r ^ 2 / 2 := by
    rw [show (c - (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u) =
          (r / 2) • u + (-(Real.sqrt 3 / 2 * r)) • v by module,
      show (c + (r / 2) • u) - (c - (r / 2) • u) = r • u by module,
      inner_add_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hvu_orth, real_inner_self_eq_norm_sq, hu_norm]
    simp only [RCLike.conj_to_real]
    ring
  have hDAB : ⟪(c + (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u),
      (c - (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u)⟫ = -(r ^ 2 / 2) := by
    rw [show (c + (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u) =
          (r / 2) • u + (Real.sqrt 3 / 2 * r) • v by module,
      show (c - (Real.sqrt 3 / 2 * r) • v) - (c - (r / 2) • u) =
          (r / 2) • u + (-(Real.sqrt 3 / 2 * r)) • v by module,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      huv_orth, hvu_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, hv_norm]
    simp only [RCLike.conj_to_real]
    ring_nf
    rw [h3]
    ring
  exact ⟨hDAC, hBAC, hDAB⟩

/-- Full length $\overline{BD} = 2x$, full width $\overline{AC} = 2y$, and perpendicularity
$HD \perp HC$ at $H = c$ in `oxEye c r θ₀` (`\S 3.2`, Figure 3, ). -/
theorem oxEye_length_width_and_perp
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let pA := c - (r / 2) • unitDir θ₀
    let pC := c + (r / 2) • unitDir θ₀
    let pD := c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    let pB := c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)
    dist pB pD = oxEyeLength (2 * Real.pi * r / 3) ∧
      dist pA pC = oxEyeWidth (2 * Real.pi * r / 3) ∧
      ⟪pD - c, pC - c⟫ = 0 := by
  dsimp only
  have hdim := oxEye_dimensions_of_arc r
  dsimp only at hdim
  have hBD : dist (c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2))
      (c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) =
      oxEyeLength (2 * Real.pi * r / 3) := by
    rw [oxEyeLength_def, hdim.2.2.1, dist_eq_norm,
      show (c - (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) -
        (c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) =
        (-(Real.sqrt 3 * r)) • unitDir (θ₀ + Real.pi / 2) by module,
      norm_smul, norm_neg, norm_unitDir, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hr.le)]
    ring
  have hAC : dist (c - (r / 2) • unitDir θ₀) (c + (r / 2) • unitDir θ₀) =
      oxEyeWidth (2 * Real.pi * r / 3) := by
    rw [oxEyeWidth_def, hdim.2.1, (oxEye_equilateral_vertices hr θ₀).1]
    ring
  have hperp : ⟪(c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) - c,
      (c + (r / 2) • unitDir θ₀) - c⟫ = 0 := by
    rw [show (c + (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2)) - c =
        (Real.sqrt 3 / 2 * r) • unitDir (θ₀ + Real.pi / 2) by module,
      show (c + (r / 2) • unitDir θ₀) - c = (r / 2) • unitDir θ₀ by module,
      inner_smul_left, inner_smul_right, inner_unitDir_unitDir,
      show (θ₀ + Real.pi / 2) - θ₀ = Real.pi / 2 by ring, Real.cos_pi_div_two,
      mul_zero, mul_zero]
  exact ⟨hBD, hAC, hperp⟩

/-- Sector-minus-triangle derivation of `oxEyeArea` (`\S 3.2`, ):
$2\left(\frac{1}{3}\pi r^2 - x y\right) = \frac{(12\pi - 9\sqrt{3}) a^2}{8\pi^2} = S_\Pi$. -/
theorem oxEyeArea_eq_sub (a : ℝ) :
    2 * ((1 / 3 : ℝ) * Real.pi * oxEyeRadius a ^ 2 - oxEyeHalfLength a * oxEyeHalfWidth a) =
      oxEyeArea a := by
  rw [oxEyeRadius_def, oxEyeHalfLength_def, oxEyeHalfWidth_def, oxEyeArea_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- In terms of radius $r$,
`oxEyeArea (2 * Real.pi * r / 3) = (2 * Real.pi / 3 - Real.sqrt 3 / 2) * r ^ 2`. -/
theorem oxEyeArea_of_radius (r : ℝ) :
    oxEyeArea (2 * Real.pi * r / 3) = (2 * Real.pi / 3 - Real.sqrt 3 / 2) * r ^ 2 := by
  rw [oxEyeArea_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact planar Lebesgue area of `oxEye c r θ₀` (`\S 3.2`, ). -/
theorem measureReal_oxEye (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    volume.real (oxEye c r θ₀) = oxEyeArea (2 * Real.pi * r / 3) := by
  have hcenter_pos : c + (r / 2) • unitDir θ₀ =
      c + planarRot θ₀ (planarPoint (r / 2) 0) := by
    rw [center_add_planarRot_planarPoint, zero_smul, add_zero]
  have hcenter_neg : c - (r / 2) • unitDir θ₀ =
      c + planarRot θ₀ (planarPoint (-(r / 2)) 0) := by
    rw [center_add_planarRot_planarPoint, zero_smul, add_zero, neg_smul, sub_eq_add_neg]
  have h0_pos : (0 : EuclideanSpace ℝ (Fin 2)) + (r / 2) • unitDir 0 =
      planarPoint (r / 2) 0 := by
    rw [zero_add, unitDir_zero]
    ext i; fin_cases i <;> simp
  have h0_neg : (0 : EuclideanSpace ℝ (Fin 2)) - (r / 2) • unitDir 0 =
      planarPoint (-(r / 2)) 0 := by
    rw [zero_sub, unitDir_zero]
    ext i; fin_cases i <;> simp
  have hred : oxEye c r θ₀ = (fun p ↦ c + planarRot θ₀ p) '' oxEye 0 r 0 := by
    ext q
    simp only [oxEye_def, hcenter_pos, hcenter_neg, h0_pos, h0_neg, Set.mem_image,
      Set.mem_inter_iff, Metric.mem_closedBall]
    constructor
    · rintro ⟨hq1, hq2⟩
      refine ⟨(planarRot θ₀).symm (q - c), ⟨?_, ?_⟩,
        by rw [(planarRot θ₀).apply_symm_apply]; abel⟩
      · have hdist : dist ((planarRot θ₀).symm (q - c)) (planarPoint (r / 2) 0) =
            dist q (c + planarRot θ₀ (planarPoint (r / 2) 0)) := by
          rw [dist_eq_norm, dist_eq_norm, ← (planarRot θ₀).norm_map, map_sub,
            (planarRot θ₀).apply_symm_apply]
          congr 1; abel
        exact hdist ▸ hq1
      · have hdist : dist ((planarRot θ₀).symm (q - c)) (planarPoint (-(r / 2)) 0) =
            dist q (c + planarRot θ₀ (planarPoint (-(r / 2)) 0)) := by
          rw [dist_eq_norm, dist_eq_norm, ← (planarRot θ₀).norm_map, map_sub,
            (planarRot θ₀).apply_symm_apply]
          congr 1; abel
        exact hdist ▸ hq2
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      constructor
      · have hdist : dist (c + planarRot θ₀ p) (c + planarRot θ₀ (planarPoint (r / 2) 0)) =
            dist p (planarPoint (r / 2) 0) := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
            (planarRot θ₀).norm_map]
        exact hdist ▸ hp1
      · have hdist : dist (c + planarRot θ₀ p) (c + planarRot θ₀ (planarPoint (-(r / 2)) 0)) =
            dist p (planarPoint (-(r / 2)) 0) := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
            (planarRot θ₀).norm_map]
        exact hdist ▸ hp2
  rw [hred, measureReal_vadd_planarRot_image]
  set S := oxEye 0 r 0
  set Hplus : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0}
  set Hminus : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0}
  have hS_eq : S = (S ∩ Hplus) ∪ (S ∩ Hminus) := by
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Hplus, Hminus]
    rcases le_total 0 (p 0) with hp | hp <;> tauto
  have hS_closed : IsClosed S := by
    rw [show S = Metric.closedBall (0 + (r / 2) • unitDir 0) r ∩
        Metric.closedBall (0 - (r / 2) • unitDir 0) r from oxEye_def 0 r 0]
    exact Metric.isClosed_closedBall.inter Metric.isClosed_closedBall
  have hHplus_closed : IsClosed Hplus :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have hHminus_closed : IsClosed Hminus :=
    isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const
  have hS_fin : volume S ≠ ⊤ := by
    have hsub : S ⊆ Metric.closedBall (0 + (r / 2) • unitDir 0) r := Set.inter_subset_left
    exact ne_top_of_le_ne_top (isCompact_closedBall _ r).measure_lt_top.ne (measure_mono hsub)
  have hinter_null : volume ((S ∩ Hplus) ∩ (S ∩ Hminus)) = 0 := by
    refine measure_mono_null (fun p ⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩ ↦ ?_)
      (EuclideanGeometry.volume_vertical_line 0)
    exact le_antisymm hp2 hp1
  have hsplit : volume.real S = volume.real (S ∩ Hplus) + volume.real (S ∩ Hminus) := by
    conv_lhs => rw [hS_eq]
    exact measureReal_union_of_inter_null (hS_closed.inter hHminus_closed).measurableSet
      (ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left))
      (ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left)) hinter_null
  have hdist_le_of_nonneg : ∀ {p : EuclideanSpace ℝ (Fin 2)}, 0 ≤ p 0 →
      dist p (planarPoint (r / 2) 0) ≤ dist p (planarPoint (-(r / 2)) 0) := by
    intro p hp0
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_fin2, dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one,
      planarPoint_apply_zero, planarPoint_apply_one]
    nlinarith
  have hSplus : S ∩ Hplus = Metric.closedBall (planarPoint (-(r / 2)) 0) r ∩ Hplus := by
    ext p
    simp only [S, oxEye_def, h0_pos, h0_neg, Set.mem_inter_iff, Metric.mem_closedBall,
      Set.mem_ofPred_eq, Hplus]
    exact ⟨fun ⟨⟨_, h2⟩, hp0⟩ ↦ ⟨h2, hp0⟩,
      fun ⟨h2, hp0⟩ ↦ ⟨⟨(hdist_le_of_nonneg hp0).trans h2, h2⟩, hp0⟩⟩
  have hrot_pi : ∀ p : EuclideanSpace ℝ (Fin 2), planarRot Real.pi p = -p := by
    intro p
    ext i; fin_cases i <;> simp
  have hSminus : planarRot Real.pi ''
      (Metric.closedBall (planarPoint (-(r / 2)) 0) r ∩ Hplus) = S ∩ Hminus := by
    ext q
    simp only [S, oxEye_def, h0_pos, h0_neg, Set.mem_image, Set.mem_inter_iff,
      Metric.mem_closedBall, Set.mem_ofPred_eq, Hplus, Hminus, hrot_pi]
    constructor
    · rintro ⟨p, ⟨hpB, hp0⟩, rfl⟩
      have hpB' : dist p (planarPoint (r / 2) 0) ≤ r := (hdist_le_of_nonneg hp0).trans hpB
      have h1 : dist (-p) (planarPoint (r / 2) 0) ≤ r := by
        rwa [show planarPoint (r / 2) 0 = -planarPoint (-(r / 2)) 0 from by
          ext i; fin_cases i <;> simp, dist_neg_neg]
      have h2 : dist (-p) (planarPoint (-(r / 2)) 0) ≤ r := by
        rwa [show planarPoint (-(r / 2)) 0 = -planarPoint (r / 2) 0 from by
          ext i; fin_cases i <;> simp, dist_neg_neg]
      exact ⟨⟨h1, h2⟩, by simp [hp0]⟩
    · rintro ⟨⟨hq1, hq2⟩, hq0⟩
      refine ⟨-q, ⟨?_, ?_⟩, neg_neg q⟩
      · rwa [show planarPoint (-(r / 2)) 0 = -planarPoint (r / 2) 0 from by
          ext i; fin_cases i <;> simp, dist_neg_neg]
      · simp [hq0]
  have hvol_plus : volume.real (Metric.closedBall (planarPoint (-(r / 2)) 0) r ∩ Hplus) =
      r ^ 2 * Real.arcsin (Real.sqrt (r ^ 2 - (r / 2) ^ 2) / r) -
        (r / 2) * Real.sqrt (r ^ 2 - (r / 2) ^ 2) :=
    measureReal_closedBall_inter_halfPlane_nonneg (r / 2) r (by positivity) (by linarith)
  have hvol_minus : volume.real (S ∩ Hminus) =
      volume.real (Metric.closedBall (planarPoint (-(r / 2)) 0) r ∩ Hplus) := by
    rw [← hSminus, volume_real_planarRot_image]
  have hsqrt : Real.sqrt (r ^ 2 - (r / 2) ^ 2) = Real.sqrt 3 / 2 * r := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hrad : r ^ 2 - (r / 2) ^ 2 = (Real.sqrt 3 / 2 * r) ^ 2 := by
      calc r ^ 2 - (r / 2) ^ 2
          = 3 / 4 * r ^ 2 := by ring
        _ = Real.sqrt 3 ^ 2 / 4 * r ^ 2 := by rw [h3]
        _ = (Real.sqrt 3 / 2 * r) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  have harcsin : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
    rw [← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hsplit, hSplus, hvol_minus, hvol_plus, hsqrt,
    show Real.sqrt 3 / 2 * r / r = Real.sqrt 3 / 2 by field_simp [hr.ne'],
    harcsin, oxEyeArea_of_radius r]
  ring

/-- Exact planar Lebesgue area of `oxEye c (oxEyeRadius a) θ₀` in terms of the arc length
$a > 0$ (`\S 3.2`, ). -/
theorem measureReal_oxEye_of_arc (c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 < a)
    (θ₀ : ℝ) :
    volume.real (oxEye c (oxEyeRadius a) θ₀) = oxEyeArea a := by
  have hr : 0 < oxEyeRadius a := by
    rw [oxEyeRadius_def]
    positivity
  have ha_eq : 2 * Real.pi * oxEyeRadius a / 3 = a := by
    rw [oxEyeRadius_def]
    field_simp [Real.pi_ne_zero]
  rw [measureReal_oxEye c hr θ₀, ha_eq]

end OxEye

end Papers.arxiv_2212_12423
