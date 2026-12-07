module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v2), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12423.BarleyFieldAndOxEye

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Overlaps of Two and Three Barley-Fields

Formalization of Sections 3.3 ("Overlap of two barley-fields", SMT No. 3, Line 5) and 3.4
("Overlap of three barley-fields", SMT No. 3, Line 6) of Nasser Heydari and Kazuo Muroi,
*Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v2`), on canonical planar carriers
in `EuclideanSpace ℝ (Fin 2)`:

* **Section 3.3 (Overlap of two barley-fields $\Lambda_4$, –)**:
  - `twoBarleyOverlap`: intersection of two concentric orthogonal barley-fields, proved equal to
    `regularConvexPolyarc 4 c r θ₀` (`twoBarleyOverlap_eq_regularConvexPolyarc`, Figure 4), with
    exact planar Lebesgue area `measureReal_twoBarleyOverlap`.
  - `twoBarleySquare_properties`, `twoBarleySquare_figure6_incidence`,
    `twoBarleySquare_hull_subset_and_area`, and `twoBarleySquare_hull_subset_and_area_of`:
    explicit planar vertices $E, F, G, H$ of the inscribed square $\Gamma_4$ inside square $ABCD$
    of side $r$, proving equilateral edge length $\sqrt{2 - \sqrt{3}}\, r$,
    right interior angles, apothem lengths $\overline{HO} = r / 2$,
    $\overline{GO} = (1 - \sqrt{3}/2) r$, segment incidence of $O$ on $HB$ and
    $AG$, altitude $\overline{AO} = (\sqrt{3}/2) r$, perpendicularity $GO \perp HB$, $30^\circ$
    central angles (Figure 6), hull inclusion inside `twoBarleyOverlap`, exact hull area
    `twoBarleySquareArea r`, and complement area $4 S_{\Gamma_4^3}$ for
    arbitrary center $c$ and angle $\theta_0$.
  - `twoBarleySquareArea`, `twoBarleySegmentArea` and
    `twoBarleySegmentArea_eq_sub`, `twoBarleyOverlapArea`, positivity
    `twoBarleyOverlapArea_pos`, the specialization $n = 4$ of
    `convexPolyarcArea` (`convexPolyarcArea_four_eq_twoBarleyOverlapArea`), and the strict
    inequality `convexPolyarcArea_two_ne_twoBarleyOverlapArea` refuting the line-623 index slip
    $n = 2$.
* **Section 3.4 (Overlap of three barley-fields $\Lambda_6$,
  –)**:
  - `threeBarleyOverlap`: intersection of three concentric barley-fields rotated by $60^\circ$,
    proved equal to `regularConvexPolyarc 6 c r θ₀` (`threeBarleyOverlap_eq_regularConvexPolyarc`,
    Figure 7), with exact planar Lebesgue area `measureReal_threeBarleyOverlap`.
  - `threeBarleyHexSide`, `threeBarleyHalfBase`,
    `threeBarleyHeight`, the quadratic equation
    $x^2 + (\sqrt{6}/2) r x = r^2 / 2$, its unique positive solution via
    completing the square (*takīltum*), and the Figure 9 vertex, midpoint, altitude,
    segment-incidence, and perpendicularity relations (`threeBarley_figure9_points`).
  - `threeBarleyHexagon_hull_subset_and_area` and `measureReal_threeBarleyOverlap_sdiff_hexagon`:
    regular hexagon $\Gamma_6 = ABCDEF$ of side `threeBarleyHexSide r` inscribed inside
    `threeBarleyOverlap c r θ₀` with exact hull area `threeBarleyHexagonArea r` and complement
    area $6 S_{\Gamma_0}$ (Figures 8–9, , –).
  - `threeBarleyTriangleArea`, `threeBarleySegmentAngle` and
    `threeBarley_segmentAngle_sin`, `threeBarleySegmentArea`, `threeBarleySectorArea`,
    `threeBarleyOverlapArea`, positivity `threeBarleyOverlapArea_pos`, `threeBarleyHexagonArea`,
    and the specialization $n = 6$ of `convexPolyarcArea`
    (`convexPolyarcArea_six_eq_threeBarleyOverlapArea`).

## Main declarations

* `Papers.arxiv_2212_12423.twoBarleyOverlap`,
  `Papers.arxiv_2212_12423.twoBarleyOverlap_eq_regularConvexPolyarc`,
  `Papers.arxiv_2212_12423.measureReal_twoBarleyOverlap`,
  `Papers.arxiv_2212_12423.twoBarleySquare_properties`,
  `Papers.arxiv_2212_12423.twoBarleySquare_figure6_incidence`,
  `Papers.arxiv_2212_12423.twoBarleySquare_hull_subset_and_area`,
  `Papers.arxiv_2212_12423.twoBarleySquare_hull_subset_and_area_of`,
  `Papers.arxiv_2212_12423.twoBarleySquareArea`,
  `Papers.arxiv_2212_12423.twoBarleySegmentArea`,
  `Papers.arxiv_2212_12423.twoBarleySegmentArea_eq_sub`,
  `Papers.arxiv_2212_12423.twoBarleyOverlapArea`,
  `Papers.arxiv_2212_12423.twoBarleyOverlapArea_pos`,
  `Papers.arxiv_2212_12423.twoBarleyOverlapArea_eq_add`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_four_eq_twoBarleyOverlapArea`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_two_ne_twoBarleyOverlapArea`.
* `Papers.arxiv_2212_12423.threeBarleyOverlap`,
  `Papers.arxiv_2212_12423.threeBarleyOverlap_eq_regularConvexPolyarc`,
  `Papers.arxiv_2212_12423.measureReal_threeBarleyOverlap`,
  `Papers.arxiv_2212_12423.threeBarleyHexSide`,
  `Papers.arxiv_2212_12423.threeBarley_quadratic_and_takiltum`,
  `Papers.arxiv_2212_12423.threeBarley_figure9_points`,
  `Papers.arxiv_2212_12423.threeBarleyHexagon_hull_subset_and_area`,
  `Papers.arxiv_2212_12423.measureReal_threeBarleyOverlap_sdiff_hexagon`,
  `Papers.arxiv_2212_12423.threeBarleyTriangleArea`,
  `Papers.arxiv_2212_12423.threeBarleySegmentAngle`,
  `Papers.arxiv_2212_12423.threeBarley_segmentAngle_sin`,
  `Papers.arxiv_2212_12423.threeBarleySegmentArea`,
  `Papers.arxiv_2212_12423.threeBarleySectorArea`,
  `Papers.arxiv_2212_12423.threeBarleyOverlapArea`,
  `Papers.arxiv_2212_12423.threeBarleyOverlapArea_pos`,
  `Papers.arxiv_2212_12423.threeBarleyHexagonArea`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_six_eq_threeBarleyOverlapArea`.

## Source correspondence

* `CircularFigures.tex` (`arXiv:2212.12423v2`, `\S 3.3`–`\S 3.4`):
  - –, , ,
    : `twoBarleyOverlap`, `measureReal_twoBarleyOverlap`,
    `twoBarleySquare_properties`, `twoBarleySquare_figure6_incidence`,
    `twoBarleySquare_hull_subset_and_area`, `twoBarleySquare_hull_subset_and_area_of`,
    `twoBarleySquareArea`.
  - , : `twoBarleySegmentArea`,
    `twoBarleySegmentArea_eq_sub`, `twoBarleyOverlapArea`, `twoBarleyOverlapArea_pos`,
    `twoBarleyOverlapArea_eq_add`, `twoBarleySquare_hull_subset_and_area_of`,
    `convexPolyarcArea_four_eq_twoBarleyOverlapArea`,
    `convexPolyarcArea_two_ne_twoBarleyOverlapArea`.
  - –, , ,
    , : `threeBarleyOverlap`, `measureReal_threeBarleyOverlap`,
    `threeBarleyHalfBase`, `threeBarleyHeight`, `threeBarleyHexSide`,
    `threeBarley_quadratic_and_takiltum`, `threeBarley_figure9_points`,
    `threeBarleyHexagon_hull_subset_and_area`.
  - , , , , ,
    : `threeBarleyTriangleArea`, `threeBarleySegmentAngle`,
    `threeBarley_segmentAngle_sin`, `threeBarleySegmentArea`, `threeBarleySectorArea`,
    `threeBarleyOverlapArea`, `threeBarleyOverlapArea_pos`, `threeBarleyHexagonArea`,
    `threeBarleyHexagon_hull_subset_and_area`, `measureReal_threeBarleyOverlap_sdiff_hexagon`,
    `convexPolyarcArea_six_eq_threeBarleyOverlapArea`.

## Source notes

* Line 623 (`\S 3.3`) refers to setting $n = 2$ in  to obtain ;
  the specialization giving  is $n = 4$ ($m = 2$), formalized in
  `convexPolyarcArea_four_eq_twoBarleyOverlapArea`, while $n = 2$ yields the strictly larger
  barley-field area (`convexPolyarcArea_two_ne_twoBarleyOverlapArea`).
-/

@[expose] public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Real RealInnerProductSpace

/-! ### Section 3.3: Overlap of Two Barley-Fields -/

section TwoBarleyOverlap

/-- Planar overlap $\Lambda_4$ of two concentric orthogonal barley-fields of quadrant radius `r`
(`\S 3.3`, Figure 4). -/
noncomputable def twoBarleyOverlap (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  barleyField c r θ₀ ∩ barleyField c r (θ₀ + Real.pi / 2)

/-- Definitional unfolding of `twoBarleyOverlap`. -/
theorem twoBarleyOverlap_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    twoBarleyOverlap c r θ₀ = barleyField c r θ₀ ∩ barleyField c r (θ₀ + Real.pi / 2) := rfl

/-- The overlap of two orthogonal barley-fields coincides with the regular convex 4-arc
`regularConvexPolyarc 4 c r θ₀` (`\S 3.3`, line 529). -/
theorem twoBarleyOverlap_eq_regularConvexPolyarc (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    twoBarleyOverlap c r θ₀ = regularConvexPolyarc 4 c r θ₀ := by
  have h := regularConvexPolyarc_two_mul_eq_iInter_quarterLens (m := 2) (by decide) c r θ₀
  rw [show 2 * 2 = 4 by norm_num] at h
  rw [h, twoBarleyOverlap_def, barleyField_def, barleyField_def]
  ext p
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · simpa [show θ₀ + Real.pi * (0 : ℕ) / 2 = θ₀ by ring] using h0
    · simpa [show θ₀ + Real.pi * (1 : ℕ) / 2 = θ₀ + Real.pi / 2 by ring] using h1
  · intro hp
    exact ⟨by simpa [show θ₀ + Real.pi * (0 : ℕ) / 2 = θ₀ by ring] using hp 0,
      by simpa [show θ₀ + Real.pi * (1 : ℕ) / 2 = θ₀ + Real.pi / 2 by ring] using hp 1⟩

/-- Geometric verification of Figure 6 (`\S 3.3`, lines 552–596, ,
): inside the square $ABCD$ of side $r$, the vertices $E, F, G, H$ of the
inscribed quadrilateral $\Gamma_4$ form an equilateral triangle $\triangle AHB$ of side $r$, have
equal side lengths $\overline{EF} = \overline{FG} = \overline{GH} = \overline{HE} =
\sqrt{2 - \sqrt{3}}\, r$, and meet at right angles ($\Gamma_4$ is a square), with apothem distances
$\overline{HO} = r / 2$ and $\overline{GO} = (1 - \sqrt{3}/2) r$ at the midpoint $O$ of $HB$. -/
theorem twoBarleySquare_properties {r : ℝ} (hr : 0 < r) :
    let pA : EuclideanSpace ℝ (Fin 2) := planarPoint 0 0
    let pB : EuclideanSpace ℝ (Fin 2) := planarPoint r 0
    let pG : EuclideanSpace ℝ (Fin 2) := planarPoint (Real.sqrt 3 / 2 * r) (r / 2)
    let pH : EuclideanSpace ℝ (Fin 2) := planarPoint (r / 2) (Real.sqrt 3 / 2 * r)
    let pE : EuclideanSpace ℝ (Fin 2) := planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2)
    let pF : EuclideanSpace ℝ (Fin 2) := planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r)
    let pO : EuclideanSpace ℝ (Fin 2) := planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r)
    dist pA pH = r ∧ dist pB pH = r ∧ dist pA pB = r ∧
      dist pH pO = r / 2 ∧ dist pG pO = (1 - Real.sqrt 3 / 2) * r ∧
      dist pH pG = Real.sqrt (2 - Real.sqrt 3) * r ∧
      dist pG pF = Real.sqrt (2 - Real.sqrt 3) * r ∧
      dist pF pE = Real.sqrt (2 - Real.sqrt 3) * r ∧
      dist pE pH = Real.sqrt (2 - Real.sqrt 3) * r ∧
      ⟪pE - pH, pG - pH⟫ = 0 := by
  dsimp only
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h3_lt_2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have h2m3_nonneg : 0 ≤ 2 - Real.sqrt 3 := by linarith
  have hsq2m3 : Real.sqrt (2 - Real.sqrt 3) ^ 2 = 2 - Real.sqrt 3 := Real.sq_sqrt h2m3_nonneg
  have hAH : dist (planarPoint 0 0) (planarPoint (r / 2) (Real.sqrt 3 / 2 * r)) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - r / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * r) ^ 2
        = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * r ^ 2 := by ring
      _ = (1 / 4 + 3 / 4) * r ^ 2 := by rw [h3]
      _ = r ^ 2 := by ring
  have hBH : dist (planarPoint r 0) (planarPoint (r / 2) (Real.sqrt 3 / 2 * r)) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (r - r / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * r) ^ 2
        = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * r ^ 2 := by ring
      _ = (1 / 4 + 3 / 4) * r ^ 2 := by rw [h3]
      _ = r ^ 2 := by ring
  have hAB : dist (planarPoint 0 0) (planarPoint r 0) = r := by
    rw [dist_eq_norm, show planarPoint 0 0 - planarPoint r 0 = (-r) • unitDir 0 by
      ext i; fin_cases i <;> simp, norm_smul, norm_neg, Real.norm_of_nonneg hr.le,
      norm_unitDir, mul_one]
  have hHO : dist (planarPoint (r / 2) (Real.sqrt 3 / 2 * r))
      (planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r)) = r / 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (r / 2 - 3 / 4 * r) ^ 2 + (Real.sqrt 3 / 2 * r - Real.sqrt 3 / 4 * r) ^ 2
        = (1 / 16 + Real.sqrt 3 ^ 2 / 16) * r ^ 2 := by ring
      _ = (1 / 16 + 3 / 16) * r ^ 2 := by rw [h3]
      _ = (r / 2) ^ 2 := by ring
  have hGO : dist (planarPoint (Real.sqrt 3 / 2 * r) (r / 2))
      (planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r)) = (1 - Real.sqrt 3 / 2) * r := by
    refine (sq_eq_sq₀ dist_nonneg (by nlinarith)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (Real.sqrt 3 / 2 * r - 3 / 4 * r) ^ 2 + (r / 2 - Real.sqrt 3 / 4 * r) ^ 2
        = (Real.sqrt 3 ^ 2 * 5 / 16 - Real.sqrt 3 + 13 / 16) * r ^ 2 := by ring
      _ = (3 * 5 / 16 - Real.sqrt 3 + 13 / 16) * r ^ 2 := by rw [h3]
      _ = (7 / 4 - Real.sqrt 3) * r ^ 2 := by ring
      _ = (1 - Real.sqrt 3 + Real.sqrt 3 ^ 2 / 4) * r ^ 2 := by rw [h3]; ring
      _ = ((1 - Real.sqrt 3 / 2) * r) ^ 2 := by ring
  have hHG : dist (planarPoint (r / 2) (Real.sqrt 3 / 2 * r))
      (planarPoint (Real.sqrt 3 / 2 * r) (r / 2)) = Real.sqrt (2 - Real.sqrt 3) * r := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one, mul_pow, hsq2m3]
    calc (r / 2 - Real.sqrt 3 / 2 * r) ^ 2 + (Real.sqrt 3 / 2 * r - r / 2) ^ 2
        = (1 / 2 - Real.sqrt 3 + Real.sqrt 3 ^ 2 / 2) * r ^ 2 := by ring
      _ = (1 / 2 - Real.sqrt 3 + 3 / 2) * r ^ 2 := by rw [h3]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have hGF : dist (planarPoint (Real.sqrt 3 / 2 * r) (r / 2))
      (planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r)) = Real.sqrt (2 - Real.sqrt 3) * r := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one, mul_pow, hsq2m3]
    calc (Real.sqrt 3 / 2 * r - r / 2) ^ 2 + (r / 2 - (1 - Real.sqrt 3 / 2) * r) ^ 2
        = (1 / 2 - Real.sqrt 3 + Real.sqrt 3 ^ 2 / 2) * r ^ 2 := by ring
      _ = (1 / 2 - Real.sqrt 3 + 3 / 2) * r ^ 2 := by rw [h3]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have hFE : dist (planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r))
      (planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2)) = Real.sqrt (2 - Real.sqrt 3) * r := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one, mul_pow, hsq2m3]
    calc (r / 2 - (1 - Real.sqrt 3 / 2) * r) ^ 2 + ((1 - Real.sqrt 3 / 2) * r - r / 2) ^ 2
        = (1 / 2 - Real.sqrt 3 + Real.sqrt 3 ^ 2 / 2) * r ^ 2 := by ring
      _ = (1 / 2 - Real.sqrt 3 + 3 / 2) * r ^ 2 := by rw [h3]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have hEH : dist (planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2))
      (planarPoint (r / 2) (Real.sqrt 3 / 2 * r)) = Real.sqrt (2 - Real.sqrt 3) * r := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one, mul_pow, hsq2m3]
    calc ((1 - Real.sqrt 3 / 2) * r - r / 2) ^ 2 + (r / 2 - Real.sqrt 3 / 2 * r) ^ 2
        = (1 / 2 - Real.sqrt 3 + Real.sqrt 3 ^ 2 / 2) * r ^ 2 := by ring
      _ = (1 / 2 - Real.sqrt 3 + 3 / 2) * r ^ 2 := by rw [h3]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have horth : ⟪planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2) -
        planarPoint (r / 2) (Real.sqrt 3 / 2 * r),
      planarPoint (Real.sqrt 3 / 2 * r) (r / 2) -
        planarPoint (r / 2) (Real.sqrt 3 / 2 * r)⟫ = 0 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring
  exact ⟨hAH, hBH, hAB, hHO, hGO, hHG, hGF, hFE, hEH, horth⟩

/-- Incidence, perpendicularity, altitude $\overline{AO} = \frac{\sqrt{3}}{2} r$, and
$30^\circ$ central-angle inner-product identities for Figure 6 (`\S 3.3`, lines 552–584,
). -/
theorem twoBarleySquare_figure6_incidence {r : ℝ} (hr : 0 < r) :
    let pA : EuclideanSpace ℝ (Fin 2) := planarPoint 0 0
    let pB : EuclideanSpace ℝ (Fin 2) := planarPoint r 0
    let pD : EuclideanSpace ℝ (Fin 2) := planarPoint 0 r
    let pG : EuclideanSpace ℝ (Fin 2) := planarPoint (Real.sqrt 3 / 2 * r) (r / 2)
    let pH : EuclideanSpace ℝ (Fin 2) := planarPoint (r / 2) (Real.sqrt 3 / 2 * r)
    let pO : EuclideanSpace ℝ (Fin 2) := planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r)
    pO ∈ segment ℝ pH pB ∧
      pO ∈ segment ℝ pA pG ∧
      dist pA pG = r ∧
      dist pA pO = Real.sqrt 3 / 2 * r ∧
      ⟪pG - pO, pB - pH⟫ = 0 ∧
      ⟪pD - pA, pH - pA⟫ = Real.sqrt 3 / 2 * r ^ 2 ∧
      ⟪pH - pA, pG - pA⟫ = Real.sqrt 3 / 2 * r ^ 2 ∧
      ⟪pG - pA, pB - pA⟫ = Real.sqrt 3 / 2 * r ^ 2 := by
  dsimp only
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h3_lt_2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hOHB : planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r) ∈
      segment ℝ (planarPoint (r / 2) (Real.sqrt 3 / 2 * r)) (planarPoint r 0) := by
    rw [segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring
  have hOAG : planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r) ∈
      segment ℝ (planarPoint 0 0) (planarPoint (Real.sqrt 3 / 2 * r) (r / 2)) := by
    rw [segment_eq_image]
    refine ⟨Real.sqrt 3 / 2, ⟨by positivity, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        planarPoint_apply_zero, smul_eq_mul, mul_zero, zero_add]
      calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * r)
          = Real.sqrt 3 ^ 2 / 4 * r := by ring
        _ = 3 / 4 * r := by rw [h3]
    · simp
      ring
  have hAG : dist (planarPoint 0 0) (planarPoint (Real.sqrt 3 / 2 * r) (r / 2)) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - Real.sqrt 3 / 2 * r) ^ 2 + (0 - r / 2) ^ 2
        = (Real.sqrt 3 ^ 2 / 4 + 1 / 4) * r ^ 2 := by ring
      _ = (3 / 4 + 1 / 4) * r ^ 2 := by rw [h3]
      _ = r ^ 2 := by ring
  have hAO : dist (planarPoint 0 0) (planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r)) =
      Real.sqrt 3 / 2 * r := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - 3 / 4 * r) ^ 2 + (0 - Real.sqrt 3 / 4 * r) ^ 2
        = (9 / 16 + Real.sqrt 3 ^ 2 / 16) * r ^ 2 := by ring
      _ = (9 / 16 + 3 / 16) * r ^ 2 := by rw [h3]
      _ = 3 / 4 * r ^ 2 := by ring
      _ = Real.sqrt 3 ^ 2 / 4 * r ^ 2 := by rw [h3]
      _ = (Real.sqrt 3 / 2 * r) ^ 2 := by ring
  have horth : ⟪planarPoint (Real.sqrt 3 / 2 * r) (r / 2) -
        planarPoint (3 / 4 * r) (Real.sqrt 3 / 4 * r),
      planarPoint r 0 - planarPoint (r / 2) (Real.sqrt 3 / 2 * r)⟫ = 0 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring_nf
    rw [h3]
    ring
  have hDAH : ⟪planarPoint 0 r - planarPoint 0 0,
      planarPoint (r / 2) (Real.sqrt 3 / 2 * r) - planarPoint 0 0⟫ = Real.sqrt 3 / 2 * r ^ 2 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring
  have hHAG : ⟪planarPoint (r / 2) (Real.sqrt 3 / 2 * r) - planarPoint 0 0,
      planarPoint (Real.sqrt 3 / 2 * r) (r / 2) - planarPoint 0 0⟫ = Real.sqrt 3 / 2 * r ^ 2 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring
  have hGAB : ⟪planarPoint (Real.sqrt 3 / 2 * r) (r / 2) - planarPoint 0 0,
      planarPoint r 0 - planarPoint 0 0⟫ = Real.sqrt 3 / 2 * r ^ 2 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring
  exact ⟨hOHB, hOAG, hAG, hAO, horth, hDAH, hHAG, hGAB⟩

/-- Area $S_{\Gamma_4} = (2 - \sqrt{3}) r^2$ of the inscribed square $\Gamma_4$ (`\S 3.3`,
). -/
noncomputable def twoBarleySquareArea (r : ℝ) : ℝ :=
  (2 - Real.sqrt 3) * r ^ 2

/-- Definitional unfolding of `twoBarleySquareArea`. -/
theorem twoBarleySquareArea_def (r : ℝ) :
    twoBarleySquareArea r = (2 - Real.sqrt 3) * r ^ 2 := rfl

/-- Area $S_{\Gamma_4^3} = \left(\frac{\pi}{3} - 1\right)\frac{r^2}{4}$ of each of the four
circular segments bordering $\Gamma_4$ (`\S 3.3`, ). -/
noncomputable def twoBarleySegmentArea (r : ℝ) : ℝ :=
  (Real.pi / 3 - 1) * (r ^ 2 / 4)

/-- Definitional unfolding of `twoBarleySegmentArea`. -/
theorem twoBarleySegmentArea_def (r : ℝ) :
    twoBarleySegmentArea r = (Real.pi / 3 - 1) * (r ^ 2 / 4) := rfl

/-- Sector-minus-triangle derivation of `twoBarleySegmentArea` (`\S 3.3`, lines 599–607,
):
$S_{\Gamma_4^3} = \frac{\pi r^2}{12} - \frac{1}{2} \cdot \frac{r}{2} \cdot r =
\left(\frac{\pi}{3} - 1\right)\frac{r^2}{4}$. -/
theorem twoBarleySegmentArea_eq_sub (r : ℝ) :
    Real.pi * r ^ 2 / 12 - 1 / 2 * (r / 2) * r = twoBarleySegmentArea r := by
  rw [twoBarleySegmentArea_def]
  ring

/-- Exact area $S_{\Lambda_4} = \left(\frac{\pi}{3} + 1 - \sqrt{3}\right) r^2$ of the overlap of
two orthogonal barley-fields (`\S 3.3`, ). -/
noncomputable def twoBarleyOverlapArea (r : ℝ) : ℝ :=
  (Real.pi / 3 + 1 - Real.sqrt 3) * r ^ 2

/-- Definitional unfolding of `twoBarleyOverlapArea`. -/
theorem twoBarleyOverlapArea_def (r : ℝ) :
    twoBarleyOverlapArea r = (Real.pi / 3 + 1 - Real.sqrt 3) * r ^ 2 := rfl

/-- Positivity of `twoBarleyOverlapArea r` for `0 < r` (`\S 3.3`, ). -/
theorem twoBarleyOverlapArea_pos {r : ℝ} (hr : 0 < r) : 0 < twoBarleyOverlapArea r := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [twoBarleyOverlapArea_def]
  exact mul_pos (by linarith) (sq_pos_of_pos hr)

/-- Partition identity $S_{\Lambda_4} = S_{\Gamma_4} + 4 S_{\Gamma_4^3}$ (`\S 3.3`,
). -/
theorem twoBarleyOverlapArea_eq_add (r : ℝ) :
    twoBarleyOverlapArea r = twoBarleySquareArea r + 4 * twoBarleySegmentArea r := by
  rw [twoBarleyOverlapArea_def, twoBarleySquareArea_def, twoBarleySegmentArea_def]
  ring

/-- Setting $n = 4$ in `convexPolyarcArea` yields `twoBarleyOverlapArea` (`\S 3.3`, line 623). -/
theorem convexPolyarcArea_four_eq_twoBarleyOverlapArea (r : ℝ) :
    convexPolyarcArea 4 r = twoBarleyOverlapArea r := by
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [convexPolyarcArea_def, twoBarleyOverlapArea_def]
  simp only [Nat.cast_ofNat, Real.sin_pi_div_four, Real.cos_pi_div_four,
    show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : 1 + (Real.sqrt 2 / 2) ^ 2 = 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hcos]
  have harg : 1 / Real.sqrt 2 * (Real.sqrt 2 / 2) * Real.sqrt (3 / 2) -
      1 / (2 * Real.sqrt 2) * 1 = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 :=
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 2
    rw [h32]
    field_simp [hsq2]
    rw [← h6]
    ring_nf
    rw [h2]
    ring
  have hsin12 : Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
    rw [show Real.pi / 12 = Real.pi / 3 - Real.pi / 4 by ring, Real.sin_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    linarith
  have hpi12 : Real.pi / 12 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [harg, ← hsin12, Real.arcsin_sin hpi12.1 hpi12.2]
  have hlin : 1 / 2 * (Real.sqrt 2 / 2) * Real.sqrt (3 / 2) - 1 / 4 * 1 =
      (Real.sqrt 3 - 1) / 4 := by
    have h32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 :=
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 2
    rw [h32]
    field_simp [hsq2]
    ring
  rw [hlin]
  ring

/-- Exact planar Lebesgue area of `twoBarleyOverlap c r θ₀` (`\S 3.3`, ). -/
theorem measureReal_twoBarleyOverlap (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    volume.real (twoBarleyOverlap c r θ₀) = twoBarleyOverlapArea r := by
  rw [twoBarleyOverlap_eq_regularConvexPolyarc,
    measureReal_regularConvexPolyarc (by decide) c hr θ₀,
    convexPolyarcArea_four_eq_twoBarleyOverlapArea]

/-- Explicit refutation of the typographical index slip in `\S 3.3` (line 623: "setting $n = 2$ in
the general formula (6), we get (20)"): for every `r > 0`, `convexPolyarcArea 2 r` equals the
strictly larger barley-field area `(\pi / 2 - 1) r^2`, rather than `twoBarleyOverlapArea r`. -/
theorem convexPolyarcArea_two_ne_twoBarleyOverlapArea {r : ℝ} (hr : 0 < r) :
    convexPolyarcArea 2 r ≠ twoBarleyOverlapArea r := by
  rw [convexPolyarcArea_two_eq_barleyArea, barleyArea_of_radius, twoBarleyOverlapArea_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcoeff : Real.pi / 3 + 1 - Real.sqrt 3 < Real.pi / 2 - 1 := by linarith
  exact (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hr)).ne'

private lemma regular_eq_planarPoint (n : ℕ) (x y R θ₀ : ℝ) (k : Fin n) :
    Polygon.regular n (planarPoint x y) R θ₀ k =
      planarPoint (x + R * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n))
        (y + R * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n)) := by
  ext i
  fin_cases i <;> simp [Polygon.regular_apply]

/-- Inscribed square $\Gamma_4 = EFGH$ of Figure 6 (`\S 3.3`, lines 552–596, ):
`poly := Polygon.regular 4 c₀ R₄ 0` with `c₀ = (r/2, r/2)` and `R₄ = (√3 - 1) / 2 * r` has
vertices matching `pG, pH, pE, pF`, lies inside `twoBarleyOverlap c₀ r (Real.pi / 4)`, has edge
length `√(2 - √3) * r`, and has planar Lebesgue area `twoBarleySquareArea r`. -/
theorem twoBarleySquare_hull_subset_and_area {r : ℝ} (hr : 0 < r) :
    let c₀ : EuclideanSpace ℝ (Fin 2) := planarPoint (r / 2) (r / 2)
    let R₄ : ℝ := (Real.sqrt 3 - 1) / 2 * r
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := Polygon.regular 4 c₀ R₄ 0
    poly 0 = planarPoint (Real.sqrt 3 / 2 * r) (r / 2) ∧
      poly 1 = planarPoint (r / 2) (Real.sqrt 3 / 2 * r) ∧
      poly 2 = planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2) ∧
      poly 3 = planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r) ∧
      poly.hull ℝ ⊆ twoBarleyOverlap c₀ r (Real.pi / 4) ∧
      (∀ k : Fin 4, poly.edgeLength k = Real.sqrt (2 - Real.sqrt 3) * r) ∧
      volume.real (poly.hull ℝ) = twoBarleySquareArea r := by
  dsimp only
  set c₀ : EuclideanSpace ℝ (Fin 2) := planarPoint (r / 2) (r / 2)
  set R₄ : ℝ := (Real.sqrt 3 - 1) / 2 * r
  set poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := Polygon.regular 4 c₀ R₄ 0
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1_lt_3 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_lt_2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR₄_pos : 0 < R₄ := mul_pos (by linarith) hr
  have hp0 : poly 0 = planarPoint (Real.sqrt 3 / 2 * r) (r / 2) := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) R₄ 0 0 = _
    rw [regular_eq_planarPoint,
      show (0 : ℝ) + 2 * Real.pi * (((0 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 0 by simp,
      Real.cos_zero, Real.sin_zero, planarPoint_inj]
    constructor <;> dsimp only [R₄] <;> ring
  have hp1 : poly 1 = planarPoint (r / 2) (Real.sqrt 3 / 2 * r) := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) R₄ 0 1 = _
    rw [regular_eq_planarPoint,
      show (0 : ℝ) + 2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by
        simp; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, planarPoint_inj]
    constructor <;> dsimp only [R₄] <;> ring
  have hp2 : poly 2 = planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2) := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) R₄ 0 2 = _
    rw [regular_eq_planarPoint,
      show (0 : ℝ) + 2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi by
        simp; ring,
      Real.cos_pi, Real.sin_pi, planarPoint_inj]
    constructor <;> dsimp only [R₄] <;> ring
  have hp3 : poly 3 = planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r) := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) R₄ 0 3 = _
    rw [regular_eq_planarPoint,
      show (0 : ℝ) + 2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) =
        Real.pi / 2 + Real.pi by simp; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, planarPoint_inj]
    constructor <;> dsimp only [R₄] <;> ring
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hrad : r / Real.sqrt 2 * (Real.sqrt 2 / 2) = r / 2 := by
    field_simp [hsq2_ne]
  have hc0 : Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) 0 = planarPoint r r := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) (r / Real.sqrt 2) (Real.pi / 4) 0 = _
    rw [regular_eq_planarPoint,
      show Real.pi / 4 + 2 * Real.pi * (((0 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 4 by
        simp,
      Real.cos_pi_div_four, Real.sin_pi_div_four, planarPoint_inj]
    constructor <;> linarith
  have hc1 : Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) 1 = planarPoint 0 r := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) (r / Real.sqrt 2) (Real.pi / 4) 1 = _
    rw [regular_eq_planarPoint,
      show Real.pi / 4 + 2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) =
        Real.pi / 4 + Real.pi / 2 by simp; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four, planarPoint_inj]
    constructor <;> linarith
  have hc2 : Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) 2 = planarPoint 0 0 := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) (r / Real.sqrt 2) (Real.pi / 4) 2 = _
    rw [regular_eq_planarPoint,
      show Real.pi / 4 + 2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) =
        Real.pi / 4 + Real.pi by simp; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four, planarPoint_inj]
    constructor <;> linarith
  have hc3 : Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) 3 = planarPoint r 0 := by
    change Polygon.regular 4 (planarPoint (r / 2) (r / 2)) (r / Real.sqrt 2) (Real.pi / 4) 3 = _
    rw [regular_eq_planarPoint,
      show Real.pi / 4 + 2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ) =
        Real.pi / 4 + Real.pi / 2 + Real.pi by simp; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four, planarPoint_inj]
    constructor <;> linarith
  have hp_cases : ∀ j : Fin 4,
      poly j = planarPoint (Real.sqrt 3 / 2 * r) (r / 2) ∨
        poly j = planarPoint (r / 2) (Real.sqrt 3 / 2 * r) ∨
        poly j = planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2) ∨
        poly j = planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r) := by
    intro j
    fin_cases j
    · exact Or.inl hp0
    · exact Or.inr (Or.inl hp1)
    · exact Or.inr (Or.inr (Or.inl hp2))
    · exact Or.inr (Or.inr (Or.inr hp3))
  have hq_cases : ∀ k : Fin 4,
      Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) k = planarPoint r r ∨
        Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) k = planarPoint 0 r ∨
        Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) k = planarPoint 0 0 ∨
        Polygon.regular 4 c₀ (r / Real.sqrt 2) (Real.pi / 4) k = planarPoint r 0 := by
    intro k
    fin_cases k
    · exact Or.inl hc0
    · exact Or.inr (Or.inl hc1)
    · exact Or.inr (Or.inr (Or.inl hc2))
    · exact Or.inr (Or.inr (Or.inr hc3))
  have h_all : ∀ p,
      (p = planarPoint (Real.sqrt 3 / 2 * r) (r / 2) ∨
        p = planarPoint (r / 2) (Real.sqrt 3 / 2 * r) ∨
        p = planarPoint ((1 - Real.sqrt 3 / 2) * r) (r / 2) ∨
        p = planarPoint (r / 2) ((1 - Real.sqrt 3 / 2) * r)) →
      ∀ q,
        (q = planarPoint r r ∨ q = planarPoint 0 r ∨
          q = planarPoint 0 0 ∨ q = planarPoint r 0) →
        dist p q ^ 2 ≤ r ^ 2 := by
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;>
      · rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one,
          planarPoint_apply_zero, planarPoint_apply_one]
        ring_nf
        rw [h3]
        nlinarith
  have hvert_mem : poly.vertexSet ⊆ twoBarleyOverlap c₀ r (Real.pi / 4) := by
    rintro _ ⟨j, rfl⟩
    rw [twoBarleyOverlap_eq_regularConvexPolyarc, regularConvexPolyarc_def, Set.mem_iInter]
    intro k
    rw [Metric.mem_closedBall]
    refine (sq_le_sq₀ dist_nonneg hr.le).mp ?_
    exact h_all _ (hp_cases j) _ (hq_cases k)
  have hhull_sub : poly.hull ℝ ⊆ twoBarleyOverlap c₀ r (Real.pi / 4) := by
    have hconv : Convex ℝ (twoBarleyOverlap c₀ r (Real.pi / 4)) := by
      rw [twoBarleyOverlap_eq_regularConvexPolyarc]
      exact regularConvexPolyarc_convex 4 c₀ r (Real.pi / 4)
    rw [Polygon.hull_def]
    exact convexHull_min hvert_mem hconv
  have hedge : ∀ k : Fin 4, poly.edgeLength k = Real.sqrt (2 - Real.sqrt 3) * r := by
    intro k
    refine (sq_eq_sq₀ (Polygon.edgeLength_nonneg poly k) (by positivity)).mp ?_
    rw [Polygon.edgeLength_regular (by decide) c₀ hR₄_pos.le 0 k]
    simp only [Nat.cast_ofNat, Real.sin_pi_div_four]
    have hrhs : (Real.sqrt (2 - Real.sqrt 3) * r) ^ 2 = (2 - Real.sqrt 3) * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hrhs]
    dsimp only [R₄]
    calc (2 * ((Real.sqrt 3 - 1) / 2 * r) * (Real.sqrt 2 / 2)) ^ 2
        = (Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 + 1) * (Real.sqrt 2 ^ 2 / 4) * r ^ 2 := by ring
      _ = (3 - 2 * Real.sqrt 3 + 1) * (2 / 4) * r ^ 2 := by rw [h3, h2]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have harea : volume.real (poly.hull ℝ) = twoBarleySquareArea r := by
    rw [Polygon.measureReal_hull_regular (by decide) c₀ hR₄_pos 0, Polygon.signedArea_regular,
      twoBarleySquareArea_def]
    simp only [Nat.cast_ofNat, show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    dsimp only [R₄]
    linear_combination r ^ 2 / 2 * h3
  exact ⟨hp0, hp1, hp2, hp3, hhull_sub, hedge, harea⟩

/-- Generalization of `twoBarleySquare_hull_subset_and_area` to arbitrary center `c` and
orientation angle `θ₀` (`\S 3.3`, Figure 6, –): for
`R₄ := (Real.sqrt 3 - 1) / 2 * r` and
`poly := Polygon.regular 4 c R₄ (θ₀ + Real.pi + Real.pi / 4)`, every edge has length
`Real.sqrt (2 - Real.sqrt 3) * r`, `poly.hull ℝ ⊆ twoBarleyOverlap c r θ₀`,
`volume.real (poly.hull ℝ) = twoBarleySquareArea r`, and
`volume.real (twoBarleyOverlap c r θ₀ \ poly.hull ℝ) = 4 * twoBarleySegmentArea r`. -/
theorem twoBarleySquare_hull_subset_and_area_of (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    let R₄ : ℝ := (Real.sqrt 3 - 1) / 2 * r
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      Polygon.regular 4 c R₄ (θ₀ + Real.pi + Real.pi / 4)
    (∀ k : Fin 4, poly.edgeLength k = Real.sqrt (2 - Real.sqrt 3) * r) ∧
      poly.hull ℝ ⊆ twoBarleyOverlap c r θ₀ ∧
      volume.real (poly.hull ℝ) = twoBarleySquareArea r ∧
      volume.real (twoBarleyOverlap c r θ₀ \ poly.hull ℝ) = 4 * twoBarleySegmentArea r := by
  dsimp only
  set R₄ : ℝ := (Real.sqrt 3 - 1) / 2 * r
  set poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
    Polygon.regular 4 c R₄ (θ₀ + Real.pi + Real.pi / 4)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hR₄_eq : convexPolyarcInradius 4 r = R₄ := by
    rw [convexPolyarcInradius_def]
    simp only [Nat.cast_ofNat, Real.cos_pi_div_four]
    have hcos : 1 + (Real.sqrt 2 / 2) ^ 2 = 3 / 2 := by nlinarith
    have h32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 :=
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 2
    rw [hcos, h32]
    dsimp only [R₄]
    field_simp [hsq2_ne]
    ring_nf
    rw [h2]
  have h4 := convexPolyarcInscribedPolygon_hull_subset_and_area (n := 4) (by decide) c hr θ₀
  dsimp only at h4
  simp only [Nat.cast_ofNat] at h4
  rw [hR₄_eq] at h4
  have h3_lt_2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hedge : ∀ k : Fin 4, poly.edgeLength k = Real.sqrt (2 - Real.sqrt 3) * r := by
    intro k
    refine (sq_eq_sq₀ (Polygon.edgeLength_nonneg poly k) (by positivity)).mp ?_
    rw [Polygon.edgeLength_regular (by decide) c h4.1.le (θ₀ + Real.pi + Real.pi / 4) k]
    simp only [Nat.cast_ofNat, Real.sin_pi_div_four]
    have hrhs : (Real.sqrt (2 - Real.sqrt 3) * r) ^ 2 = (2 - Real.sqrt 3) * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hrhs]
    dsimp only [R₄]
    calc (2 * ((Real.sqrt 3 - 1) / 2 * r) * (Real.sqrt 2 / 2)) ^ 2
        = (Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 + 1) * (Real.sqrt 2 ^ 2 / 4) * r ^ 2 := by ring
      _ = (3 - 2 * Real.sqrt 3 + 1) * (2 / 4) * r ^ 2 := by rw [h3, h2]
      _ = (2 - Real.sqrt 3) * r ^ 2 := by ring
  have hhull_sub : poly.hull ℝ ⊆ twoBarleyOverlap c r θ₀ := by
    rw [twoBarleyOverlap_eq_regularConvexPolyarc]
    exact h4.2.2.1
  have harea : volume.real (poly.hull ℝ) = twoBarleySquareArea r := by
    rw [h4.2.2.2.1, twoBarleySquareArea_def,
      show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    dsimp only [R₄]
    linear_combination r ^ 2 / 2 * h3
  have hsdiff : volume.real (twoBarleyOverlap c r θ₀ \ poly.hull ℝ) =
      4 * twoBarleySegmentArea r := by
    rw [twoBarleyOverlap_eq_regularConvexPolyarc, h4.2.2.2.2.1,
      convexPolyarcArea_four_eq_twoBarleyOverlapArea, harea, twoBarleyOverlapArea_eq_add]
    ring
  exact ⟨hedge, hhull_sub, harea, hsdiff⟩

end TwoBarleyOverlap

/-! ### Section 3.4: Overlap of Three Barley-Fields -/

section ThreeBarleyOverlap

/-- Planar overlap $\Lambda_6$ of three concentric barley-fields of quadrant radius `r` rotated
by $60^\circ$ (`\S 3.4`, Figure 7). -/
noncomputable def threeBarleyOverlap (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  barleyField c r θ₀ ∩ barleyField c r (θ₀ + Real.pi / 3) ∩
    barleyField c r (θ₀ + 2 * Real.pi / 3)

/-- Definitional unfolding of `threeBarleyOverlap`. -/
theorem threeBarleyOverlap_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    threeBarleyOverlap c r θ₀ =
      barleyField c r θ₀ ∩ barleyField c r (θ₀ + Real.pi / 3) ∩
        barleyField c r (θ₀ + 2 * Real.pi / 3) := rfl

/-- The overlap of three $60^\circ$-rotated barley-fields coincides with the regular convex 6-arc
`regularConvexPolyarc 6 c r θ₀` (`\S 3.4`, line 672). -/
theorem threeBarleyOverlap_eq_regularConvexPolyarc (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    threeBarleyOverlap c r θ₀ = regularConvexPolyarc 6 c r θ₀ := by
  have h := regularConvexPolyarc_two_mul_eq_iInter_quarterLens (m := 3) (by decide) c r θ₀
  rw [show 2 * 3 = 6 by norm_num] at h
  rw [h, threeBarleyOverlap_def, barleyField_def, barleyField_def, barleyField_def]
  ext p
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j
    · simpa [show θ₀ + Real.pi * (0 : ℕ) / 3 = θ₀ by ring] using h0
    · simpa [show θ₀ + Real.pi * (1 : ℕ) / 3 = θ₀ + Real.pi / 3 by ring] using h1
    · simp only [Nat.cast_ofNat]
      rwa [show θ₀ + Real.pi * 2 / 3 = θ₀ + 2 * Real.pi / 3 by ring]
  · intro hp
    refine ⟨⟨by simpa [show θ₀ + Real.pi * (0 : ℕ) / 3 = θ₀ by ring] using hp 0,
      by simpa [show θ₀ + Real.pi * (1 : ℕ) / 3 = θ₀ + Real.pi / 3 by ring] using hp 1⟩, ?_⟩
    have hp2 := hp 2
    simp only [Fin.val_two, Nat.cast_ofNat] at hp2
    rwa [show θ₀ + Real.pi * 2 / 3 = θ₀ + 2 * Real.pi / 3 by ring] at hp2

/-- Side length $x = \left(\frac{\sqrt{14} - \sqrt{6}}{4}\right) r$ of the inscribed regular
hexagon $\Gamma_6$ inside the overlap of three barley-fields (`\S 3.4`, ). -/
noncomputable def threeBarleyHexSide (r : ℝ) : ℝ :=
  (Real.sqrt 14 - Real.sqrt 6) / 4 * r

/-- Definitional unfolding of `threeBarleyHexSide`. -/
theorem threeBarleyHexSide_def (r : ℝ) :
    threeBarleyHexSide r = (Real.sqrt 14 - Real.sqrt 6) / 4 * r := rfl

/-- Half-base $\overline{EH} = \frac{x}{2}$ of triangle $\triangle EHG$ (`\S 3.4`,
). -/
noncomputable def threeBarleyHalfBase (r : ℝ) : ℝ :=
  threeBarleyHexSide r / 2

/-- Definitional unfolding of `threeBarleyHalfBase`. -/
theorem threeBarleyHalfBase_def (r : ℝ) : threeBarleyHalfBase r = threeBarleyHexSide r / 2 := rfl

/-- Altitude $\overline{GH} = \frac{\sqrt{3}}{2} x + \frac{\sqrt{2}}{2} r$ (`\S 3.4`,
). -/
noncomputable def threeBarleyHeight (r : ℝ) : ℝ :=
  Real.sqrt 3 / 2 * threeBarleyHexSide r + Real.sqrt 2 / 2 * r

/-- Definitional unfolding of `threeBarleyHeight`. -/
theorem threeBarleyHeight_def (r : ℝ) :
    threeBarleyHeight r = Real.sqrt 3 / 2 * threeBarleyHexSide r + Real.sqrt 2 / 2 * r := rfl

/-- Pythagorean identity $\overline{EH}^2 + \overline{GH}^2 = r^2$, quadratic equation
$x^2 + \left(\frac{\sqrt{6}}{2} r\right) x = \frac{r^2}{2}$, and unique
positive solution via completing the square (*takīltum*, ) (`\S 3.4`, lines
730–750). -/
theorem threeBarley_quadratic_and_takiltum {r : ℝ} (hr : 0 < r) :
    threeBarleyHalfBase r ^ 2 + threeBarleyHeight r ^ 2 = r ^ 2 ∧
      threeBarleyHexSide r ^ 2 + (Real.sqrt 6 / 2 * r) * threeBarleyHexSide r = r ^ 2 / 2 ∧
      ∀ x : ℝ, 0 < x → x ^ 2 + (Real.sqrt 6 / 2 * r) * x = r ^ 2 / 2 →
        x = threeBarleyHexSide r := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h6_14 : Real.sqrt 6 * Real.sqrt 14 = 2 * Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * 14 = 2 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hquad : threeBarleyHexSide r ^ 2 + (Real.sqrt 6 / 2 * r) * threeBarleyHexSide r =
      r ^ 2 / 2 := by
    rw [threeBarleyHexSide_def]
    calc ((Real.sqrt 14 - Real.sqrt 6) / 4 * r) ^ 2 +
          (Real.sqrt 6 / 2 * r) * ((Real.sqrt 14 - Real.sqrt 6) / 4 * r)
        = (Real.sqrt 14 ^ 2 - Real.sqrt 6 ^ 2) / 16 * r ^ 2 := by ring
      _ = (14 - 6) / 16 * r ^ 2 := by rw [h14, h6]
      _ = r ^ 2 / 2 := by ring
  have hpyth : threeBarleyHalfBase r ^ 2 + threeBarleyHeight r ^ 2 = r ^ 2 := by
    rw [threeBarleyHalfBase_def, threeBarleyHeight_def]
    have hexp : (threeBarleyHexSide r / 2) ^ 2 +
          (Real.sqrt 3 / 2 * threeBarleyHexSide r + Real.sqrt 2 / 2 * r) ^ 2 =
        ((1 + Real.sqrt 3 ^ 2) / 4) * threeBarleyHexSide r ^ 2 +
          (Real.sqrt 2 * Real.sqrt 3 / 2 * r) * threeBarleyHexSide r +
          (Real.sqrt 2 ^ 2 / 4) * r ^ 2 := by ring
    rw [hexp, h3, h2, h23]
    linarith
  refine ⟨hpyth, hquad, fun x hx hxeq ↦ ?_⟩
  have hcomp : (x + Real.sqrt 6 / 4 * r) ^ 2 = (Real.sqrt 14 / 4 * r) ^ 2 := by
    calc (x + Real.sqrt 6 / 4 * r) ^ 2
        = x ^ 2 + (Real.sqrt 6 / 2 * r) * x + Real.sqrt 6 ^ 2 / 16 * r ^ 2 := by ring
      _ = r ^ 2 / 2 + 6 / 16 * r ^ 2 := by rw [hxeq, h6]
      _ = 14 / 16 * r ^ 2 := by ring
      _ = Real.sqrt 14 ^ 2 / 16 * r ^ 2 := by rw [h14]
      _ = (Real.sqrt 14 / 4 * r) ^ 2 := by ring
  have hpos1 : 0 < x + Real.sqrt 6 / 4 * r := by positivity
  have hpos2 : 0 < Real.sqrt 14 / 4 * r := by positivity
  have hlin : x + Real.sqrt 6 / 4 * r = Real.sqrt 14 / 4 * r :=
    (sq_eq_sq₀ hpos1.le hpos2.le).mp hcomp
  rw [threeBarleyHexSide_def]
  linarith

/-- Area $S_{\triangle OED} = \frac{\sqrt{3}}{16}(5 - \sqrt{21}) r^2$ of each of the six
equilateral triangles partitioning the inscribed regular hexagon $\Gamma_6$ (`\S 3.4`,
). -/
noncomputable def threeBarleyTriangleArea (r : ℝ) : ℝ :=
  Real.sqrt 3 / 16 * (5 - Real.sqrt 21) * r ^ 2

/-- Definitional unfolding of `threeBarleyTriangleArea`. -/
theorem threeBarleyTriangleArea_def (r : ℝ) :
    threeBarleyTriangleArea r = Real.sqrt 3 / 16 * (5 - Real.sqrt 21) * r ^ 2 := rfl

/-- Derivation of :
$\frac{\sqrt{3}}{4} x^2 = \frac{\sqrt{3}}{16}(5 - \sqrt{21}) r^2$. -/
theorem threeBarleyTriangleArea_eq_equilateral (r : ℝ) :
    Real.sqrt 3 / 4 * threeBarleyHexSide r ^ 2 = threeBarleyTriangleArea r := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have h6_14 : Real.sqrt 6 * Real.sqrt 14 = 2 * Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * 14 = 2 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [threeBarleyHexSide_def, threeBarleyTriangleArea_def]
  calc Real.sqrt 3 / 4 * ((Real.sqrt 14 - Real.sqrt 6) / 4 * r) ^ 2
      = Real.sqrt 3 / 64 * (Real.sqrt 14 ^ 2 + Real.sqrt 6 ^ 2 - 2 * (Real.sqrt 6 * Real.sqrt 14)) *
          r ^ 2 := by ring
    _ = Real.sqrt 3 / 64 * (14 + 6 - 2 * (2 * Real.sqrt 21)) * r ^ 2 := by rw [h14, h6, h6_14]
    _ = Real.sqrt 3 / 16 * (5 - Real.sqrt 21) * r ^ 2 := by ring

/-- Central angle $\alpha = 2\arcsin\left(\frac{\sqrt{14} - \sqrt{6}}{8}\right)$ of each circular
segment $\Gamma_0$ (`\S 3.4`, ). -/
noncomputable def threeBarleySegmentAngle : ℝ :=
  2 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8)

/-- Definitional unfolding of `threeBarleySegmentAngle`. -/
theorem threeBarleySegmentAngle_def :
    threeBarleySegmentAngle = 2 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) := rfl

/-- Central-angle sine identity $\sin(\alpha / 2) = \frac{\overline{EH}}{r} =
\frac{\sqrt{14} - \sqrt{6}}{8}$ (`\S 3.4`, line 767, ). -/
theorem threeBarley_segmentAngle_sin {r : ℝ} (hr : r ≠ 0) :
    Real.sin (threeBarleySegmentAngle / 2) = threeBarleyHalfBase r / r := by
  have h6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h14_pos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  have h6_lt : Real.sqrt 6 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h14_lt : Real.sqrt 14 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlo : -1 ≤ (Real.sqrt 14 - Real.sqrt 6) / 8 := by linarith
  have hhi : (Real.sqrt 14 - Real.sqrt 6) / 8 ≤ 1 := by linarith
  rw [threeBarleySegmentAngle_def,
    show 2 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) / 2 =
      Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) by ring,
    Real.sin_arcsin hlo hhi, threeBarleyHalfBase_def, threeBarleyHexSide_def]
  field_simp
  ring

/-- Area $S_{\Gamma_0} = \frac{\alpha r^2}{2} + \left(\frac{\sqrt{7} - 3\sqrt{3}}{16}\right) r^2$
of each of the six circular segments bordering $\Gamma_6$ (`\S 3.4`, ). -/
noncomputable def threeBarleySegmentArea (r : ℝ) : ℝ :=
  threeBarleySegmentAngle * r ^ 2 / 2 + (Real.sqrt 7 - 3 * Real.sqrt 3) / 16 * r ^ 2

/-- Definitional unfolding of `threeBarleySegmentArea`. -/
theorem threeBarleySegmentArea_def (r : ℝ) :
    threeBarleySegmentArea r =
      threeBarleySegmentAngle * r ^ 2 / 2 + (Real.sqrt 7 - 3 * Real.sqrt 3) / 16 * r ^ 2 := rfl

/-- Sector-minus-triangle derivation of :
$\frac{\alpha r^2}{2} - \frac{x \cdot \overline{GH}}{2} = S_{\Gamma_0}$. -/
theorem threeBarleySegmentArea_eq_sub (r : ℝ) :
    threeBarleySegmentAngle * r ^ 2 / 2 -
        threeBarleyHexSide r * threeBarleyHeight r / 2 =
      threeBarleySegmentArea r := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have h6_14 : Real.sqrt 6 * Real.sqrt 14 = 2 * Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * 14 = 2 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h3_21 : Real.sqrt 3 * Real.sqrt 21 = 3 * Real.sqrt 7 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) * 21 = 3 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h2_14 : Real.sqrt 2 * Real.sqrt 14 = 2 * Real.sqrt 7 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 14 = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h2_6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [threeBarleySegmentArea_def, threeBarleyHeight_def]
  have htri := threeBarleyTriangleArea_eq_equilateral r
  rw [threeBarleyTriangleArea_def] at htri
  have hcross : Real.sqrt 2 / 4 * r * threeBarleyHexSide r =
      (Real.sqrt 7 - Real.sqrt 3) / 8 * r ^ 2 := by
    rw [threeBarleyHexSide_def]
    calc Real.sqrt 2 / 4 * r * ((Real.sqrt 14 - Real.sqrt 6) / 4 * r)
        = (Real.sqrt 2 * Real.sqrt 14 - Real.sqrt 2 * Real.sqrt 6) / 16 * r ^ 2 := by ring
      _ = (2 * Real.sqrt 7 - 2 * Real.sqrt 3) / 16 * r ^ 2 := by rw [h2_14, h2_6]
      _ = (Real.sqrt 7 - Real.sqrt 3) / 8 * r ^ 2 := by ring
  have htri_expand : Real.sqrt 3 / 4 * threeBarleyHexSide r ^ 2 =
      (5 * Real.sqrt 3 - 3 * Real.sqrt 7) / 16 * r ^ 2 := by
    rw [htri]
    calc Real.sqrt 3 / 16 * (5 - Real.sqrt 21) * r ^ 2
        = (5 * Real.sqrt 3 - Real.sqrt 3 * Real.sqrt 21) / 16 * r ^ 2 := by ring
      _ = (5 * Real.sqrt 3 - 3 * Real.sqrt 7) / 16 * r ^ 2 := by rw [h3_21]
  linarith

/-- Area $S_{\Lambda_1} = \left[\arcsin\left(\frac{\sqrt{14} - \sqrt{6}}{8}\right) +
\frac{\sqrt{3} - \sqrt{7}}{8}\right] r^2$ of one-sixth of $\Lambda_6$ (`\S 3.4`,
). -/
noncomputable def threeBarleySectorArea (r : ℝ) : ℝ :=
  (Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) + (Real.sqrt 3 - Real.sqrt 7) / 8) * r ^ 2

/-- Definitional unfolding of `threeBarleySectorArea`. -/
theorem threeBarleySectorArea_def (r : ℝ) :
    threeBarleySectorArea r =
      (Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) +
        (Real.sqrt 3 - Real.sqrt 7) / 8) * r ^ 2 := rfl

/-- Verification of : $S_{\Lambda_1} = S_{\Gamma_0} + S_{\triangle OED}$. -/
theorem threeBarleySectorArea_eq_add (r : ℝ) :
    threeBarleySectorArea r = threeBarleySegmentArea r + threeBarleyTriangleArea r := by
  have h3_21 : Real.sqrt 3 * Real.sqrt 21 = 3 * Real.sqrt 7 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) * 21 = 3 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [threeBarleySectorArea_def, threeBarleySegmentArea_def, threeBarleySegmentAngle_def,
    threeBarleyTriangleArea_def]
  calc (Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) +
          (Real.sqrt 3 - Real.sqrt 7) / 8) * r ^ 2
      = 2 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) * r ^ 2 / 2 +
          (Real.sqrt 7 - 3 * Real.sqrt 3) / 16 * r ^ 2 +
          (5 * Real.sqrt 3 - 3 * Real.sqrt 7) / 16 * r ^ 2 := by ring
    _ = 2 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) * r ^ 2 / 2 +
          (Real.sqrt 7 - 3 * Real.sqrt 3) / 16 * r ^ 2 +
          Real.sqrt 3 / 16 * (5 - Real.sqrt 21) * r ^ 2 := by
        rw [← h3_21]; ring

/-- Exact area $S_{\Lambda_6} = \left[6\arcsin\left(\frac{\sqrt{14} - \sqrt{6}}{8}\right) +
\frac{3}{4}(\sqrt{3} - \sqrt{7})\right] r^2$ of the overlap of three barley-fields (`\S 3.4`,
). -/
noncomputable def threeBarleyOverlapArea (r : ℝ) : ℝ :=
  (6 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) +
    3 / 4 * (Real.sqrt 3 - Real.sqrt 7)) * r ^ 2

/-- Definitional unfolding of `threeBarleyOverlapArea`. -/
theorem threeBarleyOverlapArea_def (r : ℝ) :
    threeBarleyOverlapArea r =
      (6 * Real.arcsin ((Real.sqrt 14 - Real.sqrt 6) / 8) +
        3 / 4 * (Real.sqrt 3 - Real.sqrt 7)) * r ^ 2 := rfl

/-- Verification of : $S_{\Lambda_6} = 6 S_{\Lambda_1}$. -/
theorem threeBarleyOverlapArea_eq_six_mul (r : ℝ) :
    threeBarleyOverlapArea r = 6 * threeBarleySectorArea r := by
  rw [threeBarleyOverlapArea_def, threeBarleySectorArea_def]
  ring

/-- Exact area $S_{\Gamma_6} = \frac{3\sqrt{3}}{8}(5 - \sqrt{21}) r^2$ of the inscribed regular
hexagon inside $\Lambda_6$ (`\S 3.4`, ). -/
noncomputable def threeBarleyHexagonArea (r : ℝ) : ℝ :=
  3 * Real.sqrt 3 / 8 * (5 - Real.sqrt 21) * r ^ 2

/-- Definitional unfolding of `threeBarleyHexagonArea`. -/
theorem threeBarleyHexagonArea_def (r : ℝ) :
    threeBarleyHexagonArea r = 3 * Real.sqrt 3 / 8 * (5 - Real.sqrt 21) * r ^ 2 := rfl

/-- Verification of : $S_{\Gamma_6} = 6 S_{\triangle OED}$. -/
theorem threeBarleyHexagonArea_eq_six_mul (r : ℝ) :
    threeBarleyHexagonArea r = 6 * threeBarleyTriangleArea r := by
  rw [threeBarleyHexagonArea_def, threeBarleyTriangleArea_def]
  ring

/-- Setting $n = 6$ in `convexPolyarcArea` yields `threeBarleyOverlapArea` (`\S 3.4`, line 797). -/
theorem convexPolyarcArea_six_eq_threeBarleyOverlapArea (r : ℝ) :
    convexPolyarcArea 6 r = threeBarleyOverlapArea r := by
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2_7 : Real.sqrt 2 * Real.sqrt 7 = Real.sqrt 14 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h2_3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [convexPolyarcArea_def, threeBarleyOverlapArea_def]
  simp only [Nat.cast_ofNat, Real.sin_pi_div_six, Real.cos_pi_div_six,
    show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hcos : 1 + (Real.sqrt 3 / 2) ^ 2 = 7 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hcos]
  have h74 : Real.sqrt (7 / 4) = Real.sqrt 7 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h74]
  have harg : 1 / Real.sqrt 2 * (1 / 2) * (Real.sqrt 7 / 2) -
      1 / (2 * Real.sqrt 2) * (Real.sqrt 3 / 2) = (Real.sqrt 14 - Real.sqrt 6) / 8 := by
    field_simp [hsq2]
    rw [← h2_7, ← h2_3]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [harg]
  ring

/-- Positivity of `threeBarleyOverlapArea r` for `0 < r` (`\S 3.4`, ). -/
theorem threeBarleyOverlapArea_pos {r : ℝ} (hr : 0 < r) : 0 < threeBarleyOverlapArea r := by
  rw [← convexPolyarcArea_six_eq_threeBarleyOverlapArea]
  exact convexPolyarcArea_pos (by decide) hr

/-- Exact planar Lebesgue area of `threeBarleyOverlap c r θ₀` (`\S 3.4`, ). -/
theorem measureReal_threeBarleyOverlap (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    volume.real (threeBarleyOverlap c r θ₀) = threeBarleyOverlapArea r := by
  rw [threeBarleyOverlap_eq_regularConvexPolyarc,
    measureReal_regularConvexPolyarc (by decide) c hr θ₀,
    convexPolyarcArea_six_eq_threeBarleyOverlapArea]

private lemma cos_odd_pi_div_six_ge (m : ℤ) :
    -(Real.sqrt 3 / 2) ≤ Real.cos (((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 6)) := by
  have hm_range : (m % 6 : ℤ) = 0 ∨ (m % 6 : ℤ) = 1 ∨ (m % 6 : ℤ) = 2 ∨
      (m % 6 : ℤ) = 3 ∨ (m % 6 : ℤ) = 4 ∨ (m % 6 : ℤ) = 5 := by omega
  set q : ℤ := m / 6
  set t : ℤ := m % 6
  have hm_eq : m = 6 * q + t := by dsimp only [q, t]; omega
  have hang : ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 6) =
      ((2 * t + 1 : ℤ) : ℝ) * (Real.pi / 6) + (q : ℝ) * (2 * Real.pi) := by
    have hmR : (m : ℝ) = 6 * (q : ℝ) + (t : ℝ) := by exact_mod_cast hm_eq
    push_cast
    rw [hmR]
    ring
  rw [hang, Real.cos_add_int_mul_two_pi]
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases hm_range with h0 | h1 | h2 | h3 | h4 | h5
  · rw [h0]
    rw [show ((2 * (0 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 6 by norm_num,
      Real.cos_pi_div_six]
    linarith
  · rw [h1]
    rw [show ((2 * (1 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    linarith
  · rw [h2]
    rw [show ((2 * (2 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 6 by
        norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  · rw [h3]
    rw [show ((2 * (3 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 6 + Real.pi by
        norm_num; ring,
      Real.cos_add_pi, Real.cos_pi_div_six]
  · rw [h4]
    rw [show ((2 * (4 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 2 + Real.pi by
        norm_num; ring,
      Real.cos_add_pi, Real.cos_pi_div_two]
    linarith
  · rw [h5]
    rw [show ((2 * (5 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 6) = 2 * Real.pi - Real.pi / 6 by
        norm_num; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_six]
    linarith

/-- Inscribed regular hexagon $\Gamma_6 = ABCDEF$ of Figures 8–9 (`\S 3.4`, lines 715–800,
, ): for `x := threeBarleyHexSide r` and
`hex := Polygon.regular 6 c x (θ₀ + Real.pi / 6)`, `0 < x`, every edge has length `x`, every
vertex lies in all six constructive disks of `threeBarleyOverlap c r θ₀` so
`hex.hull ℝ ⊆ threeBarleyOverlap c r θ₀`, and `volume.real (hex.hull ℝ) = threeBarleyHexagonArea r`.
-/
theorem threeBarleyHexagon_hull_subset_and_area (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    let x := threeBarleyHexSide r
    let hex := Polygon.regular 6 c x (θ₀ + Real.pi / 6)
    0 < x ∧
      (∀ j : Fin 6, hex.edgeLength j = x) ∧
      (∀ j k : Fin 6, dist (hex j) (Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k) ≤ r) ∧
      hex.hull ℝ ⊆ threeBarleyOverlap c r θ₀ ∧
      volume.real (hex.hull ℝ) = threeBarleyHexagonArea r := by
  dsimp only
  set x := threeBarleyHexSide r
  set hex := Polygon.regular 6 c x (θ₀ + Real.pi / 6)
  have hx_pos : 0 < x := by
    have h6_14 : Real.sqrt 6 < Real.sqrt 14 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show x = (Real.sqrt 14 - Real.sqrt 6) / 4 * r from threeBarleyHexSide_def r]
    exact mul_pos (div_pos (sub_pos.mpr h6_14) (by norm_num)) hr
  have hedge : ∀ j : Fin 6, hex.edgeLength j = x := by
    intro j
    rw [Polygon.edgeLength_regular (by decide) c hx_pos.le (θ₀ + Real.pi / 6) j]
    simp only [Nat.cast_ofNat, Real.sin_pi_div_six]
    ring
  have hdist : ∀ j k : Fin 6,
      dist (hex j) (Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k) ≤ r := by
    intro j k
    refine (sq_le_sq₀ dist_nonneg hr.le).mp ?_
    have hj_eq : hex j - c =
        x • unitDir (θ₀ + Real.pi / 6 + 2 * Real.pi * (j : ℕ) / 6) := by
      rw [show hex j = c + x • unitDir (θ₀ + Real.pi / 6 + 2 * Real.pi * (j : ℕ) / 6) from
        regular_apply_eq 6 c x (θ₀ + Real.pi / 6) j, add_sub_cancel_left]
    have hk_eq : Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k - c =
        (r / Real.sqrt 2) • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / 6) := by
      rw [show Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k =
        c + (r / Real.sqrt 2) • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / 6) from
        regular_apply_eq 6 c (r / Real.sqrt 2) θ₀ k, add_sub_cancel_left]
    have hdiff : hex j - Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k =
        (hex j - c) - (Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k - c) := by abel
    have hnorm1 : ‖hex j - c‖ = x := by
      rw [hj_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hx_pos.le]
    have hnorm2 : ‖Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k - c‖ = r / Real.sqrt 2 := by
      rw [hk_eq, norm_smul, norm_unitDir, mul_one,
        Real.norm_of_nonneg (div_nonneg hr.le (Real.sqrt_nonneg 2))]
    have hinner : ⟪hex j - c, Polygon.regular 6 c (r / Real.sqrt 2) θ₀ k - c⟫ =
        x * (r / Real.sqrt 2) *
          Real.cos (((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * (Real.pi / 6)) := by
      rw [hj_eq, hk_eq, real_inner_smul_left, real_inner_smul_right, inner_unitDir_unitDir]
      have hang : (θ₀ + Real.pi / 6 + 2 * Real.pi * (j : ℕ) / 6) -
            (θ₀ + 2 * Real.pi * (k : ℕ) / 6) =
          ((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * (Real.pi / 6) := by
        push_cast
        ring
      rw [hang]
      ring
    have hcos_ge := cos_odd_pi_div_six_ge ((j : ℤ) - (k : ℤ))
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hquad : x ^ 2 + (Real.sqrt 6 / 2 * r) * x = r ^ 2 / 2 :=
      (threeBarley_quadratic_and_takiltum hr).2.1
    rw [dist_eq_norm, hdiff, norm_sub_sq_real, hnorm1, hnorm2, hinner, div_pow, h2]
    have hcoef_nn : 0 ≤ 2 * (x * (r / Real.sqrt 2)) := by positivity
    have hbound := mul_le_mul_of_nonneg_left hcos_ge hcoef_nn
    have hdiv2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hsq2_pos.ne', ← sq, h2]
    have hcross : 2 * (x * (r / Real.sqrt 2)) * (-(Real.sqrt 3 / 2)) =
        -(Real.sqrt 6 / 2 * r * x) := by
      calc 2 * (x * (r / Real.sqrt 2)) * (-(Real.sqrt 3 / 2))
          = -(x * r * (2 / Real.sqrt 2) * Real.sqrt 3 / 2) := by ring
        _ = -(x * r * (Real.sqrt 2 * Real.sqrt 3) / 2) := by rw [hdiv2]; ring
        _ = -(Real.sqrt 6 / 2 * r * x) := by rw [h23]; ring
    have hmul_eq : 2 * (x * (r / Real.sqrt 2) *
          Real.cos (((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * (Real.pi / 6))) =
        2 * (x * (r / Real.sqrt 2)) *
          Real.cos (((2 * ((j : ℤ) - (k : ℤ)) + 1 : ℤ) : ℝ) * (Real.pi / 6)) := by ring
    linarith
  have hhull_sub : hex.hull ℝ ⊆ threeBarleyOverlap c r θ₀ := by
    rw [Polygon.hull_def, threeBarleyOverlap_eq_regularConvexPolyarc]
    refine convexHull_min ?_ (regularConvexPolyarc_convex 6 c r θ₀)
    rintro _ ⟨j, rfl⟩
    rw [regularConvexPolyarc_def, Set.mem_iInter]
    intro k
    rw [Metric.mem_closedBall]
    exact hdist j k
  have harea : volume.real (hex.hull ℝ) = threeBarleyHexagonArea r := by
    rw [Polygon.measureReal_hull_regular (by decide) c hx_pos (θ₀ + Real.pi / 6),
      Polygon.signedArea_regular]
    simp only [Nat.cast_ofNat, show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    have htri := threeBarleyTriangleArea_eq_equilateral r
    rw [threeBarleyHexagonArea_eq_six_mul, ← htri]
    ring
  exact ⟨hx_pos, hedge, hdist, hhull_sub, harea⟩

/-- Geometric relations for Figure 9 (`\S 3.4`, lines 715–734, ,
): with `x := threeBarleyHexSide r`, origin `pO = 0`, constructive disk
centers `pP, pL, pG`, hexagon edge endpoints `pE, pD`, and midpoint `pH` of `ED`, we verify
the radius distances `r`, right-triangle legs `x/2` and `threeBarleyHeight r`, midpoint
identity `pH = 2⁻¹ • (pE + pD)`, segment incidence `pO ∈ segment ℝ pG pH`, and
perpendicularity `OH ⊥ ED`. -/
theorem threeBarley_figure9_points {r : ℝ} (hr : 0 < r) :
    let x := threeBarleyHexSide r
    let pO : EuclideanSpace ℝ (Fin 2) := 0
    let pP := planarPoint (-(r / Real.sqrt 2)) 0
    let pL := planarPoint (r / Real.sqrt 2) 0
    let pG := planarPoint 0 (-(r / Real.sqrt 2))
    let pE := planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x)
    let pD := planarPoint (x / 2) (Real.sqrt 3 / 2 * x)
    let pH := planarPoint 0 (Real.sqrt 3 / 2 * x)
    dist pG pP = r ∧ dist pG pL = r ∧ dist pO pG = r / Real.sqrt 2 ∧
      dist pO pP = r / Real.sqrt 2 ∧ dist pO pL = r / Real.sqrt 2 ∧
      dist pE pD = x ∧ dist pE pH = threeBarleyHalfBase r ∧ dist pG pH = threeBarleyHeight r ∧
      dist pG pE = r ∧ dist pG pD = r ∧
      pH = (2⁻¹ : ℝ) • (pE + pD) ∧ pO ∈ segment ℝ pG pH ∧ ⟪pH - pO, pD - pE⟫ = 0 := by
  dsimp only
  set x := threeBarleyHexSide r
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hx_pos : 0 < x := by
    have h6_14 : Real.sqrt 6 < Real.sqrt 14 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show x = (Real.sqrt 14 - Real.sqrt 6) / 4 * r from threeBarleyHexSide_def r]
    exact mul_pos (div_pos (sub_pos.mpr h6_14) (by norm_num)) hr
  have hdiv2 : r / Real.sqrt 2 = Real.sqrt 2 / 2 * r := by
    rw [div_eq_mul_one_div, show (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 by
      rw [div_eq_div_iff hsq2_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      calc (1 : ℝ) * 2 = Real.sqrt 2 ^ 2 := by rw [h2]; norm_num
        _ = Real.sqrt 2 * Real.sqrt 2 := by ring]
    ring
  have hpyth : (x / 2) ^ 2 + (Real.sqrt 3 / 2 * x + r / Real.sqrt 2) ^ 2 = r ^ 2 := by
    have hp := (threeBarley_quadratic_and_takiltum hr).1
    rw [threeBarleyHalfBase_def, threeBarleyHeight_def, ← hdiv2] at hp
    exact hp
  have hGP : dist (planarPoint 0 (-(r / Real.sqrt 2)))
      (planarPoint (-(r / Real.sqrt 2)) 0) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - -(r / Real.sqrt 2)) ^ 2 + (-(r / Real.sqrt 2) - 0) ^ 2
        = 2 * (r ^ 2 / Real.sqrt 2 ^ 2) := by ring
      _ = 2 * (r ^ 2 / 2) := by rw [h2]
      _ = r ^ 2 := by ring
  have hGL : dist (planarPoint 0 (-(r / Real.sqrt 2)))
      (planarPoint (r / Real.sqrt 2) 0) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - r / Real.sqrt 2) ^ 2 + (-(r / Real.sqrt 2) - 0) ^ 2
        = 2 * (r ^ 2 / Real.sqrt 2 ^ 2) := by ring
      _ = 2 * (r ^ 2 / 2) := by rw [h2]
      _ = r ^ 2 := by ring
  have hOG : dist (0 : EuclideanSpace ℝ (Fin 2))
      (planarPoint 0 (-(r / Real.sqrt 2))) = r / Real.sqrt 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, PiLp.zero_apply, PiLp.zero_apply, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hOP : dist (0 : EuclideanSpace ℝ (Fin 2))
      (planarPoint (-(r / Real.sqrt 2)) 0) = r / Real.sqrt 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, PiLp.zero_apply, PiLp.zero_apply, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hOL : dist (0 : EuclideanSpace ℝ (Fin 2))
      (planarPoint (r / Real.sqrt 2) 0) = r / Real.sqrt 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, PiLp.zero_apply, PiLp.zero_apply, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hED : dist (planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x))
      (planarPoint (x / 2) (Real.sqrt 3 / 2 * x)) = x := by
    refine (sq_eq_sq₀ dist_nonneg hx_pos.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hEH : dist (planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x))
      (planarPoint 0 (Real.sqrt 3 / 2 * x)) = threeBarleyHalfBase r := by
    rw [threeBarleyHalfBase_def]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hGH : dist (planarPoint 0 (-(r / Real.sqrt 2)))
      (planarPoint 0 (Real.sqrt 3 / 2 * x)) = threeBarleyHeight r := by
    rw [threeBarleyHeight_def, ← hdiv2]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  have hGE : dist (planarPoint 0 (-(r / Real.sqrt 2)))
      (planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x)) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - -(x / 2)) ^ 2 + (-(r / Real.sqrt 2) - Real.sqrt 3 / 2 * x) ^ 2
        = (x / 2) ^ 2 + (Real.sqrt 3 / 2 * x + r / Real.sqrt 2) ^ 2 := by ring
      _ = r ^ 2 := hpyth
  have hGD : dist (planarPoint 0 (-(r / Real.sqrt 2)))
      (planarPoint (x / 2) (Real.sqrt 3 / 2 * x)) = r := by
    refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2, planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_zero,
      planarPoint_apply_one]
    calc (0 - x / 2) ^ 2 + (-(r / Real.sqrt 2) - Real.sqrt 3 / 2 * x) ^ 2
        = (x / 2) ^ 2 + (Real.sqrt 3 / 2 * x + r / Real.sqrt 2) ^ 2 := by ring
      _ = r ^ 2 := hpyth
  have hmid : planarPoint 0 (Real.sqrt 3 / 2 * x) = (2⁻¹ : ℝ) •
      (planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x) +
        planarPoint (x / 2) (Real.sqrt 3 / 2 * x)) := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  have hOGH : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      segment ℝ (planarPoint 0 (-(r / Real.sqrt 2)))
        (planarPoint 0 (Real.sqrt 3 / 2 * x)) := by
    rw [segment_eq_image]
    set a := r / Real.sqrt 2
    set b := Real.sqrt 3 / 2 * x
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hab_pos : 0 < a + b := by positivity
    refine ⟨a / (a + b), ⟨by positivity, div_le_one_of_le₀ (by linarith) hab_pos.le⟩, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      field_simp
      ring
  have horth : ⟪planarPoint 0 (Real.sqrt 3 / 2 * x) - (0 : EuclideanSpace ℝ (Fin 2)),
      planarPoint (x / 2) (Real.sqrt 3 / 2 * x) -
        planarPoint (-(x / 2)) (Real.sqrt 3 / 2 * x)⟫ = 0 := by
    rw [inner_fin2]
    simp only [PiLp.sub_apply, PiLp.zero_apply, planarPoint_apply_zero, planarPoint_apply_one]
    ring
  exact ⟨hGP, hGL, hOG, hOP, hOL, hED, hEH, hGH, hGE, hGD, hmid, hOGH, horth⟩

/-- Exact planar Lebesgue area of the six circular segments
$\Lambda_6 \setminus \Gamma_6 = 6 S_{\Gamma_0}$ (`\S 3.4`, Figures 8–9,
–). -/
theorem measureReal_threeBarleyOverlap_sdiff_hexagon (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let hex := Polygon.regular 6 c (threeBarleyHexSide r) (θ₀ + Real.pi / 6)
    volume.real (threeBarleyOverlap c r θ₀ \ hex.hull ℝ) = 6 * threeBarleySegmentArea r := by
  dsimp only
  set hex := Polygon.regular 6 c (threeBarleyHexSide r) (θ₀ + Real.pi / 6)
  have hhex := threeBarleyHexagon_hull_subset_and_area c hr θ₀
  dsimp only at hhex
  have hhex_compact : IsCompact (hex.hull ℝ) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    exact (Set.finite_range hex.vertices).isCompact_convexHull (𝕜 := ℝ)
  have hhex_meas : MeasurableSet (hex.hull ℝ) := hhex_compact.isClosed.measurableSet
  have hQ_fin : volume (threeBarleyOverlap c r θ₀) ≠ ⊤ := by
    rw [threeBarleyOverlap_eq_regularConvexPolyarc]
    exact (isCompact_regularConvexPolyarc (by decide) c r θ₀).measure_lt_top.ne
  rw [MeasureTheory.measureReal_sdiff hhex.2.2.2.1 hhex_meas hQ_fin,
    measureReal_threeBarleyOverlap c hr θ₀, hhex.2.2.2.2,
    threeBarleyOverlapArea_eq_six_mul, threeBarleySectorArea_eq_add,
    threeBarleyHexagonArea_eq_six_mul]
  ring

end ThreeBarleyOverlap

end Papers.arxiv_2212_12423

