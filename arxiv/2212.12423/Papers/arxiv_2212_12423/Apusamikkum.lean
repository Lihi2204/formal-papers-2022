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

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Papers.arxiv_2212_12423.ConcavePolyarcAreas

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The *Apusamikkum* (4-Arc and 3-Arc) and the Five-Circle Artifact Rosette

Formalization of Sections 3.5 ("An *apusamikkum*: a hole of lyre", SMT No. 3, Lines 22–24),
3.6 ("An *apusamikkum* with three vertices", SMT No. 3, Line 25), and 4 ("Significance of
circular figures", terracotta vase SB23397) of Nasser Heydari and Kazuo Muroi,
*Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v2`), on canonical planar carriers
in `EuclideanSpace ℝ (Fin 2)`:

* **Section 3.5 (*Apusamikkum* $\Phi$, –)**:
  - `apusamikkum`: regular concave 4-arc `regularConcavePolyarc 4 c r θ₀` (Figure 10).
  - `apusamikkum_centered_eq_centeredSquare_diff_balls`: equivalence with removing four open
    disks of radius $r$ centered at the corners $(\pm r, \pm r)$ of `centeredSquare (2 * r)`
    (Figure 10).
  - `apusamikkumArea` (: $S_\Phi = \frac{(16 - 4\pi)a^2}{\pi^2}$),
    `apusamikkumArea_pos`, `concavePolyarcArea_four_eq_apusamikkumArea` ($n = 4$ specialization
    of ), `apusamikkumArea_of_radius`, `measureReal_apusamikkum`,
    `measureReal_apusamikkum_of_arc` (exact planar Lebesgue area `volume.real`),
    `apusamikkumDiagonal` (:
    $\overline{HF} = 2r = \frac{4a}{\pi}$), `apusamikkumSquareDiagonal` (:
    $\overline{AC} = 2\sqrt{2}r$), `apusamikkumTransversal` (,
    : $\overline{KL} = \frac{4(\sqrt{2} - 1)a}{\pi}$), and
    `apusamikkum_figure11_points` (exact membership, segment collinearity, and distances for
    $A, C, E, F, G, H, K, L$ in Figure 11).
* **Section 3.6 (*Apusamikkum* with three vertices $\Omega$, )**:
  - `apusamikkumThree`: regular concave 3-arc `regularConcavePolyarc 3 c r θ₀` (Figure 12).
  - `apusamikkumThreeArea` (:
    $S_\Omega = \left(\sqrt{3} - \frac{\pi}{2}\right)r^2$), `apusamikkumThreeArea_pos`,
    `apusamikkumThree_triangle_properties` (side $2r$ and area $\sqrt{3}r^2$ of the enclosing
    equilateral triangle, Figure 12), `concavePolyarcArea_three_eq_apusamikkumThreeArea` ($n = 3$
    specialization of ), and `measureReal_apusamikkumThree` (exact planar Lebesgue
    area `volume.real`).
* **Section 4 (Five-circle rosette on terracotta vase SB23397, line 1022)**:
  - `closedBall_inradius_subset_hull_regular`: inradius closed disk
    `Metric.closedBall c (R * Real.cos (Real.pi / n))` is contained in
    `(Polygon.regular n c R θ₀).hull ℝ`.
  - `rosetteInnerRadius`: inner circle radius $r_{\mathrm{in}} = r(1 / \sin(\pi / 5) - 1)$, with
    `rosetteInnerRadius_lt` and `rosetteInnerRadius_ne` ($r_{\mathrm{in}} < r$).
  - `rosette_SB23397_tangency`: pairwise external tangency of the five outer circles of radius $r$
    and external tangency of each outer circle with the central circle of radius
    `rosetteInnerRadius r` (`Figure SB23397`).
  - `rosette_SB23397_inner_disk_and_area`: strict containment of the central closed disk inside
    the pentagon hull, disjointness of the open central disk from all five outer open disks,
    containment inside `regularConcavePolyarc 5 c r θ₀`, and exact positive area of the
    five-corner interstitial region (`Figure SB23397`, line 1022).

## Main declarations

* `Papers.arxiv_2212_12423.apusamikkum`,
  `Papers.arxiv_2212_12423.apusamikkum_centered_eq_centeredSquare_diff_balls`,
  `Papers.arxiv_2212_12423.apusamikkumArea`,
  `Papers.arxiv_2212_12423.apusamikkumArea_pos`,
  `Papers.arxiv_2212_12423.concavePolyarcArea_four_eq_apusamikkumArea`,
  `Papers.arxiv_2212_12423.apusamikkumArea_of_radius`,
  `Papers.arxiv_2212_12423.measureReal_apusamikkum`,
  `Papers.arxiv_2212_12423.measureReal_apusamikkum_of_arc`,
  `Papers.arxiv_2212_12423.apusamikkumDiagonal`,
  `Papers.arxiv_2212_12423.apusamikkumSquareDiagonal`,
  `Papers.arxiv_2212_12423.apusamikkumTransversal`,
  `Papers.arxiv_2212_12423.apusamikkum_transversal_and_diagonal_of_arc`,
  `Papers.arxiv_2212_12423.apusamikkum_figure11_points`.
* `Papers.arxiv_2212_12423.apusamikkumThree`,
  `Papers.arxiv_2212_12423.apusamikkumThreeArea`,
  `Papers.arxiv_2212_12423.apusamikkumThreeArea_pos`,
  `Papers.arxiv_2212_12423.apusamikkumThree_triangle_properties`,
  `Papers.arxiv_2212_12423.concavePolyarcArea_three_eq_apusamikkumThreeArea`,
  `Papers.arxiv_2212_12423.measureReal_apusamikkumThree`.
* `Papers.arxiv_2212_12423.closedBall_inradius_subset_hull_regular`,
  `Papers.arxiv_2212_12423.rosetteInnerRadius`,
  `Papers.arxiv_2212_12423.rosetteInnerRadius_lt`,
  `Papers.arxiv_2212_12423.rosetteInnerRadius_ne`,
  `Papers.arxiv_2212_12423.rosette_SB23397_tangency`,
  `Papers.arxiv_2212_12423.rosette_SB23397_inner_disk_and_area`.

## Source correspondence

* `CircularFigures.tex` (`arXiv:2212.12423v2`,
  `\S 3.5`–`\S 3.6`, `\S 4`):
  - : `apusamikkum`, `apusamikkumArea`, `apusamikkumArea_pos`,
    `concavePolyarcArea_four_eq_apusamikkumArea`, `apusamikkumArea_of_radius`,
    `measureReal_apusamikkum`, `measureReal_apusamikkum_of_arc`.
  - , , , ,
    : `apusamikkumDiagonal`, `apusamikkumSquareDiagonal`,
    `apusamikkumTransversal`, `apusamikkum_transversal_and_diagonal_of_arc`,
    `apusamikkum_figure11_points`.
  - , : `apusamikkumThree`, `apusamikkumThreeArea`,
    `apusamikkumThreeArea_pos`, `apusamikkumThree_triangle_properties`,
    `concavePolyarcArea_three_eq_apusamikkumThreeArea`, `measureReal_apusamikkumThree`.
  -  (line 1022): `closedBall_inradius_subset_hull_regular`,
    `rosetteInnerRadius`, `rosetteInnerRadius_lt`, `rosetteInnerRadius_ne`,
    `rosette_SB23397_tangency`, `rosette_SB23397_inner_disk_and_area`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Real RealInnerProductSpace

/-! ### Section 3.5: An *Apusamikkum* (Regular Concave 4-Arc) -/

section ApusamikkumFour

/-- Planar *apusamikkum* $\Phi$: regular concave 4-arc `regularConcavePolyarc 4 c r θ₀`
(`\S 3.5`, Figure 10). -/
noncomputable def apusamikkum (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  regularConcavePolyarc 4 c r θ₀

/-- Definitional unfolding of `apusamikkum`. -/
theorem apusamikkum_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    apusamikkum c r θ₀ = regularConcavePolyarc 4 c r θ₀ := rfl

private lemma concaveCenterRadius_four (r : ℝ) :
    concaveCenterRadius 4 r = Real.sqrt 2 * r := by
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [concaveCenterRadius_def]
  simp only [Nat.cast_ofNat, Real.sin_pi_div_four]
  field_simp [hsq2]
  linear_combination (-r) * h2

private lemma regular_four_quarter_apply (r : ℝ) (k : Fin 4) :
    Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4) k =
      planarPoint (Real.sqrt 2 * r * Real.cos (Real.pi / 4 + 2 * Real.pi * (k : ℕ) / 4))
        (Real.sqrt 2 * r * Real.sin (Real.pi / 4 + 2 * Real.pi * (k : ℕ) / 4)) := by
  rw [concaveCenterRadius_four]
  ext i
  fin_cases i <;>
    simp [Polygon.regular_apply, planarPoint_apply_zero, planarPoint_apply_one]

/-- The four vertices of `Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4)` are
precisely the four corners $(\pm r, \pm r)$ of `centeredSquare (2 * r)` (`\S 3.5`, Figure 10). -/
theorem apusamikkum_corner_coords (r : ℝ) :
    let poly := Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4)
    poly 0 = planarPoint r r ∧ poly 1 = planarPoint (-r) r ∧
      poly 2 = planarPoint (-r) (-r) ∧ poly 3 = planarPoint r (-r) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hprod : Real.sqrt 2 * r * (Real.sqrt 2 / 2) = r := by linear_combination (r / 2) * h2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [regular_four_quarter_apply] <;> congr 1
  · simp [Real.cos_pi_div_four, hprod]
  · simp [Real.sin_pi_div_four, hprod]
  · rw [Fin.val_one, Nat.cast_one, show Real.pi / 4 + 2 * Real.pi * 1 / 4 =
      Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]; linarith
  · rw [Fin.val_one, Nat.cast_one, show Real.pi / 4 + 2 * Real.pi * 1 / 4 =
      Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]; exact hprod
  · change Real.sqrt 2 * r * Real.cos (Real.pi / 4 + 2 * Real.pi * 2 / 4) = -r
    rw [show Real.pi / 4 + 2 * Real.pi * 2 / 4 = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]; linarith
  · change Real.sqrt 2 * r * Real.sin (Real.pi / 4 + 2 * Real.pi * 2 / 4) = -r
    rw [show Real.pi / 4 + 2 * Real.pi * 2 / 4 = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four]; linarith
  · change Real.sqrt 2 * r * Real.cos (Real.pi / 4 + 2 * Real.pi * 3 / 4) = r
    rw [show Real.pi / 4 + 2 * Real.pi * 3 / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_four]; exact hprod
  · change Real.sqrt 2 * r * Real.sin (Real.pi / 4 + 2 * Real.pi * 3 / 4) = -r
    rw [show Real.pi / 4 + 2 * Real.pi * 3 / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_four]; linarith

/-- For `0 ≤ r`, the regular 4-gon
`(Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4)).hull ℝ` equals
`centeredSquare (2 * r)`, so `apusamikkum 0 r (Real.pi / 4)` is obtained by removing four open
disks of radius $r$ from the corners of a square of side $2r$ (`\S 3.5`, Figure 10). -/
theorem apusamikkum_centered_eq_centeredSquare_diff_balls {r : ℝ} (hr : 0 ≤ r) :
    apusamikkum 0 r (Real.pi / 4) =
      centeredSquare (2 * r) \
        ⋃ k : Fin 4,
          Metric.ball (Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4) k) r := by
  have hcorners := apusamikkum_corner_coords r
  dsimp only at hcorners
  rcases hcorners with ⟨hv0, hv1, hv2, hv3⟩
  set P := Polygon.regular 4 0 (concaveCenterRadius 4 r) (Real.pi / 4)
  have hhull : P.hull ℝ = centeredSquare (2 * r) := by
    ext p
    rw [Polygon.hull_def, Polygon.vertexSet_def, mem_centeredSquare_iff_abs,
      show 2 * r / 2 = r by ring]
    constructor
    · intro hp
      have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | |q 0| ≤ r ∧ |q 1| ≤ r} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_⟩
        · rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          exact (add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)).trans_eq (by linear_combination r * hab)
        · rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by linear_combination r * hab)
      refine convexHull_min ?_ hconv hp
      rintro q ⟨k, rfl⟩
      fin_cases k <;> simp [hv0, hv1, hv2, hv3, abs_of_nonneg hr]
    · rintro ⟨hp0, hp1⟩
      by_cases hr0 : r = 0
      · subst hr0
        have hpz : p = planarPoint 0 0 := by ext i; fin_cases i <;> simp_all
        rw [hpz, ← hv0]; exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        let α := (r + p 0) / (2 * r)
        let β := (r + p 1) / (2 * r)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [(abs_le.mp hp0).1]) (by positivity)
        have hα1 : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp hp0).2])
        have hβ0 : 0 ≤ β := div_nonneg (by linarith [(abs_le.mp hp1).1]) (by positivity)
        have hβ1 : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp hp1).2])
        have hcomb : β • (α • planarPoint r r + (1 - α) • planarPoint (-r) r) +
            (1 - β) • ((1 - α) • planarPoint (-r) (-r) + α • planarPoint r (-r)) = p := by
          ext i; fin_cases i <;> (simp [planarPoint_def, α, β]; field_simp [hr_pos.ne']; ring)
        rw [← hcomb]
        have hc := convex_convexHull ℝ (Set.range P)
        have hm0 : planarPoint r r ∈ convexHull ℝ (Set.range P) :=
          hv0 ▸ subset_convexHull ℝ _ ⟨0, rfl⟩
        have hm1 : planarPoint (-r) r ∈ convexHull ℝ (Set.range P) :=
          hv1 ▸ subset_convexHull ℝ _ ⟨1, rfl⟩
        have hm2 : planarPoint (-r) (-r) ∈ convexHull ℝ (Set.range P) :=
          hv2 ▸ subset_convexHull ℝ _ ⟨2, rfl⟩
        have hm3 : planarPoint r (-r) ∈ convexHull ℝ (Set.range P) :=
          hv3 ▸ subset_convexHull ℝ _ ⟨3, rfl⟩
        exact hc (hc hm0 hm1 hα0 (by linarith) (by ring))
          (hc hm2 hm3 (by linarith) hα0 (by ring)) hβ0 (by linarith) (by ring)
  rw [apusamikkum_def, regularConcavePolyarc_def, hhull]

/-- Exact area $S_\Phi = \frac{(16 - 4\pi) a^2}{\pi^2}$ of an *apusamikkum* with quarter-circle
arc length $a$ (`\S 3.5`, ). -/
noncomputable def apusamikkumArea (a : ℝ) : ℝ :=
  (16 - 4 * Real.pi) * a ^ 2 / Real.pi ^ 2

/-- Definitional unfolding of `apusamikkumArea`. -/
theorem apusamikkumArea_def (a : ℝ) :
    apusamikkumArea a = (16 - 4 * Real.pi) * a ^ 2 / Real.pi ^ 2 := rfl

/-- Positivity of `apusamikkumArea a` for any `a ≠ 0` (`\S 3.5`, ). -/
theorem apusamikkumArea_pos {a : ℝ} (ha : a ≠ 0) : 0 < apusamikkumArea a := by
  rw [apusamikkumArea_def]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  exact div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero ha)) (sq_pos_of_pos Real.pi_pos)

/-- Setting $n = 4$ in `concavePolyarcArea` yields `apusamikkumArea` (`\S 3.5`, line 904). -/
theorem concavePolyarcArea_four_eq_apusamikkumArea (a : ℝ) :
    concavePolyarcArea 4 a = apusamikkumArea a := by
  rw [concavePolyarcArea_def, apusamikkumArea_def, Real.cot_eq_cos_div_sin]
  simp only [Nat.cast_ofNat, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self
    (by positivity : Real.sqrt 2 / 2 ≠ 0)]
  field_simp [Real.pi_ne_zero]
  ring

/-- In terms of radius $r$, `apusamikkumArea (Real.pi * r / 2) = (4 - Real.pi) * r ^ 2`
(area of a square of side $2r$ minus four quarter-disks of radius $r$). -/
theorem apusamikkumArea_of_radius (r : ℝ) :
    apusamikkumArea (Real.pi * r / 2) = (4 - Real.pi) * r ^ 2 := by
  rw [apusamikkumArea_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact planar Lebesgue area `volume.real (apusamikkum c r θ₀)` for `0 < r`, matching
`apusamikkumArea (Real.pi * r / 2)` (`\S 3.5`, ). -/
theorem measureReal_apusamikkum (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    volume.real (apusamikkum c r θ₀) = apusamikkumArea (Real.pi * r / 2) := by
  rw [apusamikkum_def, measureReal_regularConcavePolyarc (by decide) c hr θ₀,
    show concaveInteriorAngle 4 * r = Real.pi * r / 2 by
      rw [concaveInteriorAngle_def]; norm_num; ring,
    concavePolyarcArea_four_eq_apusamikkumArea]

/-- Exact planar Lebesgue area `volume.real (apusamikkum c (concaveRadius 4 a) θ₀)` in terms
of the quarter-circle arc length `a` (`0 < a`) (`\S 3.5`, ). -/
theorem measureReal_apusamikkum_of_arc (c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 < a)
    (θ₀ : ℝ) :
    volume.real (apusamikkum c (concaveRadius 4 a) θ₀) = apusamikkumArea a := by
  rw [apusamikkum_def, measureReal_regularConcavePolyarc_of_arc (by decide) c ha θ₀,
    concavePolyarcArea_four_eq_apusamikkumArea]

/-- Diagonal $\overline{HF} = 2r = \frac{4a}{\pi}$ of an *apusamikkum* (`\S 3.5`,
, line 946). -/
noncomputable def apusamikkumDiagonal (a : ℝ) : ℝ :=
  4 * a / Real.pi

/-- Definitional unfolding of `apusamikkumDiagonal`. -/
theorem apusamikkumDiagonal_def (a : ℝ) : apusamikkumDiagonal a = 4 * a / Real.pi := rfl

/-- Circumscribed square diagonal $\overline{AC} = 2\sqrt{2} r$ (`\S 3.5`, ). -/
noncomputable def apusamikkumSquareDiagonal (r : ℝ) : ℝ :=
  2 * Real.sqrt 2 * r

/-- Definitional unfolding of `apusamikkumSquareDiagonal`. -/
theorem apusamikkumSquareDiagonal_def (r : ℝ) :
    apusamikkumSquareDiagonal r = 2 * Real.sqrt 2 * r := rfl

/-- Transversal $\overline{KL} = \overline{AC} - 2r = \frac{4(\sqrt{2} - 1)a}{\pi}$ of an
*apusamikkum* (`\S 3.5`, , ). -/
noncomputable def apusamikkumTransversal (a : ℝ) : ℝ :=
  4 * (Real.sqrt 2 - 1) * a / Real.pi

/-- Definitional unfolding of `apusamikkumTransversal`. -/
theorem apusamikkumTransversal_def (a : ℝ) :
    apusamikkumTransversal a = 4 * (Real.sqrt 2 - 1) * a / Real.pi := rfl

/-- Derivation of , , and  for
$a = \frac{\pi r}{2}$ (`\S 3.5`, lines 925–942). -/
theorem apusamikkum_transversal_and_diagonal_of_arc (r : ℝ) :
    let a := Real.pi * r / 2
    apusamikkumDiagonal a = 2 * r ∧
      apusamikkumSquareDiagonal r - 2 * r = apusamikkumTransversal a := by
  dsimp only
  rw [apusamikkumDiagonal_def, apusamikkumSquareDiagonal_def, apusamikkumTransversal_def]
  refine ⟨?_, ?_⟩ <;> (field_simp [Real.pi_ne_zero]; ring)

private lemma mem_apusamikkum_zero_iff {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ apusamikkum 0 r (Real.pi / 4) ↔
      (|p 0| ≤ r ∧ |p 1| ≤ r) ∧
        r ^ 2 ≤ dist p (planarPoint r r) ^ 2 ∧
        r ^ 2 ≤ dist p (planarPoint (-r) r) ^ 2 ∧
        r ^ 2 ≤ dist p (planarPoint (-r) (-r)) ^ 2 ∧
        r ^ 2 ≤ dist p (planarPoint r (-r)) ^ 2 := by
  have hcorners := apusamikkum_corner_coords r
  dsimp only at hcorners
  rcases hcorners with ⟨hv0, hv1, hv2, hv3⟩
  rw [apusamikkum_centered_eq_centeredSquare_diff_balls hr.le, Set.mem_sdiff,
    mem_centeredSquare_iff_abs, show 2 * r / 2 = r by ring, Set.mem_iUnion]
  simp only [not_exists, Metric.mem_ball]
  constructor
  · rintro ⟨hsq, hb⟩
    exact ⟨hsq, hv0 ▸ pow_le_pow_left₀ hr.le (not_lt.mp (hb 0)) 2,
      hv1 ▸ pow_le_pow_left₀ hr.le (not_lt.mp (hb 1)) 2,
      hv2 ▸ pow_le_pow_left₀ hr.le (not_lt.mp (hb 2)) 2,
      hv3 ▸ pow_le_pow_left₀ hr.le (not_lt.mp (hb 3)) 2⟩
  · rintro ⟨hsq, h0, h1, h2', h3⟩
    refine ⟨hsq, fun k ↦ not_lt.mpr (le_of_sq_le_sq ?_ dist_nonneg)⟩
    fin_cases k
    · simpa [hv0] using h0
    · simpa [hv1] using h1
    · simpa [hv2] using h2'
    · simpa [hv3] using h3

private lemma transversal_diag_mem_apusamikkum {r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    planarPoint (s * (1 - 1 / Real.sqrt 2) * r) (s * (1 - 1 / Real.sqrt 2) * r) ∈
      apusamikkum 0 r (Real.pi / 4) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h1_lt_sq2 : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; gcongr; norm_num
  have hsq2_lt_2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; gcongr; norm_num
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos hsq2
  have hinv_lt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one hsq2).mpr h1_lt_sq2
  have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  have hrec : 2 / Real.sqrt 2 = Real.sqrt 2 := by field_simp [hsq2.ne']; exact h2.symm
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |s * (1 - 1 / Real.sqrt 2) * r| ≤ r := by
    rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hr, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_left hr.le (by linarith)
  rw [mem_apusamikkum_zero_iff hr]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, habs, and_self, dist_sq_fin2,
    true_and]
  have hbase : ∀ ε₁ ε₂ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 →
      r ^ 2 ≤ (s * (1 - 1 / Real.sqrt 2) * r - ε₁ * r) ^ 2 +
        (s * (1 - 1 / Real.sqrt 2) * r - ε₂ * r) ^ 2 := fun ε₁ ε₂ hε₁ hε₂ ↦ by
    have h1 : (s * (1 - 1 / Real.sqrt 2) * r - ε₁ * r) ^ 2 +
          (s * (1 - 1 / Real.sqrt 2) * r - ε₂ * r) ^ 2 =
        ((s ^ 2 * (2 * (1 / Real.sqrt 2) ^ 2 - 2 * (2 / Real.sqrt 2) + 2) +
          (ε₁ ^ 2 + ε₂ ^ 2)) - s * (ε₁ + ε₂) * (2 - 2 / Real.sqrt 2)) * r ^ 2 := by ring
    rw [h1, hs_sq, hε₁, hε₂, hinv_sq, hrec]
    have hsum : s * (ε₁ + ε₂) ≤ 2 := by
      have hsq : (s * (ε₁ + ε₂)) ^ 2 ≤ 4 := by nlinarith only [sq_nonneg (ε₁ - ε₂), hs_sq, hε₁, hε₂]
      by_contra hlt; push Not at hlt; nlinarith only [hsq, hlt]
    have hcoeff : (5 - 2 * Real.sqrt 2 - s * (ε₁ + ε₂) * (2 - Real.sqrt 2)) * r ^ 2 =
        (1 + (4 - 2 * Real.sqrt 2) - s * (ε₁ + ε₂) * (2 - Real.sqrt 2)) * r ^ 2 := by ring
    exact le_mul_of_one_le_left (sq_nonneg r) (by nlinarith only [h1_lt_sq2, hsq2_lt_2, hsum])
  exact ⟨by simpa using hbase 1 1 (by norm_num) (by norm_num),
    by simpa using hbase (-1) 1 (by norm_num) (by norm_num),
    by simpa using hbase (-1) (-1) (by norm_num) (by norm_num),
    by simpa using hbase 1 (-1) (by norm_num) (by norm_num)⟩

/-- Geometric verification of Figure 11 (`\S 3.5`, lines 908–942) for `apusamikkum 0 r (π / 4)`:
the four edge midpoints $E, F, G, H$ and transversal endpoints $K, L$ on the diagonal $AC$ belong
to `apusamikkum 0 r (π / 4)`, $K$ and $L$ lie on `segment ℝ pA pC` with `dist pA pK = r` and
`dist pC pL = r`, `dist pH pF = dist pE pG = apusamikkumDiagonal (π * r / 2)`,
`dist pA pC = apusamikkumSquareDiagonal r`, and `dist pK pL = apusamikkumTransversal (π * r / 2)`.
-/
theorem apusamikkum_figure11_points {r : ℝ} (hr : 0 < r) :
    let pA := planarPoint (-r) (-r)
    let pC := planarPoint r r
    let pE := planarPoint 0 (-r)
    let pF := planarPoint r 0
    let pG := planarPoint 0 r
    let pH := planarPoint (-r) 0
    let pK := planarPoint ((1 / Real.sqrt 2 - 1) * r) ((1 / Real.sqrt 2 - 1) * r)
    let pL := planarPoint ((1 - 1 / Real.sqrt 2) * r) ((1 - 1 / Real.sqrt 2) * r)
    pE ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pF ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pG ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pH ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pK ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pL ∈ apusamikkum 0 r (Real.pi / 4) ∧
      pK ∈ segment ℝ pA pC ∧
      pL ∈ segment ℝ pA pC ∧
      dist pH pF = apusamikkumDiagonal (Real.pi * r / 2) ∧
      dist pE pG = apusamikkumDiagonal (Real.pi * r / 2) ∧
      dist pA pC = apusamikkumSquareDiagonal r ∧
      dist pA pK = r ∧
      dist pC pL = r ∧
      dist pK pL = apusamikkumTransversal (Real.pi * r / 2) := by
  dsimp only
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h1_lt_sq2 : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; gcongr; norm_num
  have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  have hrec : 2 / Real.sqrt 2 = Real.sqrt 2 := by field_simp [hsq2.ne']; exact h2.symm
  have hmid0 : ∀ {y : ℝ}, |y| ≤ r → planarPoint 0 y ∈ apusamikkum 0 r (Real.pi / 4) := fun hy ↦ by
    rw [mem_apusamikkum_zero_iff hr]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, abs_zero, hr.le, hy, dist_sq_fin2,
      zero_sub, neg_sq, true_and]
    exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_right (sq_nonneg _),
      le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_right (sq_nonneg _)⟩
  have hmid1 : ∀ {x : ℝ}, |x| ≤ r → planarPoint x 0 ∈ apusamikkum 0 r (Real.pi / 4) := fun hx ↦ by
    rw [mem_apusamikkum_zero_iff hr]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, abs_zero, hr.le, hx, dist_sq_fin2,
      zero_sub, neg_sq, true_and]
    exact ⟨le_add_of_nonneg_left (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _),
      le_add_of_nonneg_left (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩
  have hK : planarPoint ((1 / Real.sqrt 2 - 1) * r) ((1 / Real.sqrt 2 - 1) * r) ∈
      apusamikkum 0 r (Real.pi / 4) := by
    have h := transversal_diag_mem_apusamikkum hr (Or.inr rfl)
    rwa [show (-1 : ℝ) * (1 - 1 / Real.sqrt 2) * r = (1 / Real.sqrt 2 - 1) * r by ring] at h
  have hL : planarPoint ((1 - 1 / Real.sqrt 2) * r) ((1 - 1 / Real.sqrt 2) * r) ∈
      apusamikkum 0 r (Real.pi / 4) := by
    simpa only [one_mul] using transversal_diag_mem_apusamikkum hr (Or.inl rfl)
  have hle : 1 / (2 * Real.sqrt 2) ≤ 1 :=
    (div_le_one (by positivity : 0 < 2 * Real.sqrt 2)).mpr (by linarith)
  refine ⟨hmid0 (by simp [abs_of_pos hr]), hmid1 (by simp [abs_of_pos hr]),
    hmid0 (by simp [abs_of_pos hr]), hmid1 (by simp [abs_of_pos hr]),
    hK, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image]; refine ⟨1 / (2 * Real.sqrt 2), ⟨by positivity, hle⟩, ?_⟩
    ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one] <;> ring
  · rw [segment_eq_image]; refine ⟨1 - 1 / (2 * Real.sqrt 2),
      ⟨by linarith, by linarith [show 0 < 1 / (2 * Real.sqrt 2) by positivity]⟩, ?_⟩
    ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one] <;> ring
  · rw [apusamikkumDiagonal_def]; refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
    field_simp [Real.pi_ne_zero]; ring
  · rw [apusamikkumDiagonal_def]; refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
    field_simp [Real.pi_ne_zero]; ring
  · rw [apusamikkumSquareDiagonal_def]; refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_fin2, mul_pow, mul_pow, h2]
    simp only [planarPoint_apply_zero, planarPoint_apply_one]; ring
  · refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
    linear_combination 2 * r ^ 2 * hinv_sq
  · refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
    rw [dist_sq_fin2]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
    linear_combination 2 * r ^ 2 * hinv_sq
  · rw [apusamikkumTransversal_def]
    refine (sq_eq_sq₀ dist_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (by linarith)) (by positivity)) Real.pi_pos.le)).mp ?_
    rw [dist_sq_fin2]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
    have h0 : ((1 / Real.sqrt 2 - 1) * r - (1 - 1 / Real.sqrt 2) * r) ^ 2 +
          ((1 / Real.sqrt 2 - 1) * r - (1 - 1 / Real.sqrt 2) * r) ^ 2 =
        (8 * (1 / Real.sqrt 2) ^ 2 - 8 * (2 / Real.sqrt 2) + 8) * r ^ 2 := by ring
    have hrhs : (4 * (Real.sqrt 2 - 1) * (Real.pi * r / 2) / Real.pi) ^ 2 =
        4 * (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) * r ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    rw [h0, hinv_sq, hrec, hrhs, h2]; ring

end ApusamikkumFour

/-! ### Section 3.6: An *Apusamikkum* with Three Vertices -/

section ApusamikkumThree

/-- Planar *apusamikkum* with three vertices $\Omega$: regular concave 3-arc
`regularConcavePolyarc 3 c r θ₀` (`\S 3.6`, Figure 12). -/
noncomputable def apusamikkumThree (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  regularConcavePolyarc 3 c r θ₀

/-- Definitional unfolding of `apusamikkumThree`. -/
theorem apusamikkumThree_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    apusamikkumThree c r θ₀ = regularConcavePolyarc 3 c r θ₀ := rfl

/-- Exact area $S_\Omega = \left(\sqrt{3} - \frac{\pi}{2}\right) r^2$ of an *apusamikkum* with
three vertices of radius $r$ (`\S 3.6`, ). -/
noncomputable def apusamikkumThreeArea (r : ℝ) : ℝ :=
  (Real.sqrt 3 - Real.pi / 2) * r ^ 2

/-- Definitional unfolding of `apusamikkumThreeArea`. -/
theorem apusamikkumThreeArea_def (r : ℝ) :
    apusamikkumThreeArea r = (Real.sqrt 3 - Real.pi / 2) * r ^ 2 := rfl

/-- Positivity of `apusamikkumThreeArea r` for `0 < r` (`\S 3.6`, ). -/
theorem apusamikkumThreeArea_pos {r : ℝ} (hr : 0 < r) : 0 < apusamikkumThreeArea r := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [apusamikkumThreeArea_def]; exact mul_pos (by linarith) (sq_pos_of_pos hr)

/-- Edge length `2 * r` and area `Real.sqrt 3 * r ^ 2` of the enclosing equilateral triangle
`Polygon.regular 3 c (concaveCenterRadius 3 r) θ₀` (`\S 3.6`, Figure 12, line 967). -/
theorem apusamikkumThree_triangle_properties (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    let T := Polygon.regular 3 c (concaveCenterRadius 3 r) θ₀
    (∀ k : Fin 3, T.edgeLength k = 2 * r) ∧
      volume.real (T.hull ℝ) = Real.sqrt 3 * r ^ 2 := by
  dsimp only
  have hR : 0 < concaveCenterRadius 3 r := concaveCenterRadius_pos (by decide) hr
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [Polygon.edgeLength_regular (by decide) c hR.le θ₀ k, concaveCenterRadius_def]
    simp only [Nat.cast_ofNat, Real.sin_pi_div_three]; field_simp [hsq3]
  · rw [measureReal_hull_concaveNGon (by decide) c hr θ₀, Real.cot_eq_cos_div_sin]
    simp only [Nat.cast_ofNat, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hsq3]; ring_nf; rw [h3]

/-- Setting $n = 3$ and $a = \frac{\pi r}{3}$ in `concavePolyarcArea` yields
`apusamikkumThreeArea` (`\S 3.6`, line 978). -/
theorem concavePolyarcArea_three_eq_apusamikkumThreeArea (r : ℝ) :
    concavePolyarcArea 3 (Real.pi * r / 3) = apusamikkumThreeArea r := by
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [concavePolyarcArea_def, apusamikkumThreeArea_def, Real.cot_eq_cos_div_sin]
  simp only [Nat.cast_ofNat, Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp [Real.pi_ne_zero, hsq3]; ring_nf; rw [h3]; ring

/-- Exact planar Lebesgue area `volume.real (apusamikkumThree c r θ₀)` for `0 < r`, matching
`apusamikkumThreeArea r` (`\S 3.6`, ). -/
theorem measureReal_apusamikkumThree (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    volume.real (apusamikkumThree c r θ₀) = apusamikkumThreeArea r := by
  rw [apusamikkumThree_def, measureReal_regularConcavePolyarc (by decide) c hr θ₀,
    show concaveInteriorAngle 3 * r = Real.pi * r / 3 by
      rw [concaveInteriorAngle_def]; norm_num; ring,
    concavePolyarcArea_three_eq_apusamikkumThreeArea]

end ApusamikkumThree

/-! ### Section 4: Five-Circle Artifact Rosette (SB23397) -/

section ArtifactRosette

private lemma closedBall_inradius_subset_hull_regular_zero {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    (hR : 0 < R) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R * Real.cos (Real.pi / n)) ⊆
      (Polygon.regular n 0 R 0).hull ℝ := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  by_cases hp0 : p = 0
  · rw [hp0]; exact center_mem_hull_regular (by omega) 0 R 0
  · obtain ⟨φ, hpolar⟩ := exists_polar_unitDir p
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsin_pos : 0 < Real.sin (Real.pi / n) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
    have hcos_pos : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))⟩
    set m : ℤ := round ((φ - Real.pi / n) * n / (2 * Real.pi))
    have hm_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
    have hm_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by positivity)
    set k : Fin n := ⟨Int.toNat (m % (n : ℤ)), by omega⟩
    set qInt : ℤ := m / (n : ℤ)
    have hm_decomp : m = (n : ℤ) * qInt + (k : ℕ) := by
      have := Int.mul_ediv_add_emod m (n : ℤ)
      have hk_eq : ((k : ℕ) : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hm_nonneg
      dsimp only [qInt]; linarith
    set ψ : ℝ := 2 * Real.pi * (k : ℕ) / n + Real.pi / n
    set φ' : ℝ := φ - (qInt : ℝ) * (2 * Real.pi)
    have hunit_eq : unitDir φ' = unitDir φ := by
      ext i; fin_cases i <;> simp [φ', unitDir_apply_zero, unitDir_apply_one,
        Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    have hpolar' : p = ‖p‖ • unitDir φ' := by rwa [hunit_eq]
    have hdiff_eq : φ' - ψ = ((φ - Real.pi / n) * n / (2 * Real.pi) - m) * (2 * Real.pi / n) := by
      have hcast : (m : ℝ) = (n : ℝ) * (qInt : ℝ) + ((k : ℕ) : ℝ) := by exact_mod_cast hm_decomp
      dsimp only [φ', ψ]; field_simp [hn_pos.ne', Real.pi_ne_zero]; rw [hcast]; ring
    have hdiff_abs : |φ' - ψ| ≤ Real.pi / n := by
      rw [hdiff_eq, abs_mul, abs_of_pos (div_pos (by positivity) hn_pos)]
      exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (by positivity)).trans_eq (by ring)
    set u : ℝ := ⟪unitDir ψ, p⟫
    set v : ℝ := ⟪unitDir (ψ + Real.pi / 2), p⟫
    have hu_eq : u = ‖p‖ * Real.cos (φ' - ψ) := by
      dsimp only [u]; rw [hpolar', inner_smul_right, inner_unitDir_unitDir,
        show ψ - φ' = -(φ' - ψ) by ring, Real.cos_neg]; simp [norm_smul, norm_unitDir]
    have hv_eq : v = ‖p‖ * Real.sin (φ' - ψ) := by
      dsimp only [v]; rw [hpolar', inner_smul_right, inner_unitDir_unitDir,
        show ψ + Real.pi / 2 - φ' = Real.pi / 2 - (φ' - ψ) by ring, Real.cos_pi_div_two_sub]
      simp [norm_smul, norm_unitDir]
    have hcos_ge : Real.cos (Real.pi / n) ≤ Real.cos (φ' - ψ) := by
      rw [← Real.cos_abs (φ' - ψ)]
      exact Real.strictAntiOn_cos.le_iff_ge
        ⟨div_nonneg Real.pi_pos.le hn_pos.le, div_le_self Real.pi_pos.le hn_ge1⟩
        ⟨abs_nonneg _, hdiff_abs.trans (div_le_self Real.pi_pos.le hn_ge1)⟩ |>.mpr hdiff_abs
    have hsin_le : |Real.sin (φ' - ψ)| ≤ Real.sin (Real.pi / n) := by
      have hsq : |Real.sin (φ' - ψ)| ^ 2 ≤ Real.sin (Real.pi / n) ^ 2 := by
        rw [sq_abs]
        have := Real.sin_sq_add_cos_sq (φ' - ψ)
        have := Real.sin_sq_add_cos_sq (Real.pi / n)
        nlinarith only [hcos_pos, hcos_ge, this, ‹Real.sin (φ' - ψ) ^ 2 + _ = 1›]
      nlinarith only [sq_nonneg (Real.sin (Real.pi / n) - |Real.sin (φ' - ψ)|),
        hsin_pos, abs_nonneg (Real.sin (φ' - ψ)), hsq]
    have hcone : |v| * Real.cos (Real.pi / n) ≤ u * Real.sin (Real.pi / n) := by
      rw [hv_eq, hu_eq, abs_mul, abs_of_nonneg (norm_nonneg p)]
      have h1 : |Real.sin (φ' - ψ)| * Real.cos (Real.pi / n) ≤
          Real.sin (Real.pi / n) * Real.cos (φ' - ψ) :=
        (mul_le_mul_of_nonneg_right hsin_le hcos_pos.le).trans
          (mul_le_mul_of_nonneg_left hcos_ge hsin_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg p)
      nlinarith only [h2]
    have hu_le : u ≤ R * Real.cos (Real.pi / n) := hu_eq.trans_le
      ((mul_le_mul_of_nonneg_left (Real.cos_le_one _) (norm_nonneg _)).trans (by simpa using hp))
    set a : ℝ := (u / (R * Real.cos (Real.pi / n)) - v / (R * Real.sin (Real.pi / n))) / 2
    set b : ℝ := (u / (R * Real.cos (Real.pi / n)) + v / (R * Real.sin (Real.pi / n))) / 2
    set w : ℝ := 1 - a - b
    have hRc : 0 < R * Real.cos (Real.pi / n) := mul_pos hR hcos_pos
    have hRs : 0 < R * Real.sin (Real.pi / n) := mul_pos hR hsin_pos
    have hratio : |v / (R * Real.sin (Real.pi / n))| ≤ u / (R * Real.cos (Real.pi / n)) := by
      rw [abs_div, abs_of_pos hRs, div_le_div_iff₀ hRs hRc]; nlinarith only [hcone, hR]
    have ha0 : 0 ≤ a := by have := (abs_le.mp hratio).2; dsimp only [a]; linarith
    have hb0 : 0 ≤ b := by have := (abs_le.mp hratio).1; dsimp only [b]; linarith
    have hab_eq : a + b = u / (R * Real.cos (Real.pi / n)) := by dsimp only [a, b]; ring
    have hw0 : 0 ≤ w := by
      dsimp only [w]; rw [show 1 - a - b = 1 - (a + b) by ring, hab_eq, sub_nonneg, div_le_one hRc]
      exact hu_le
    set P := Polygon.regular n 0 R 0
    have hfin2 : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
        x 0 = y 0 → x 1 = y 1 → x = y := fun h0 h1 ↦ by
      ext i; fin_cases i <;> first | exact h0 | exact h1
    have hPk : P k = (R * Real.cos (Real.pi / n)) • unitDir ψ -
        (R * Real.sin (Real.pi / n)) • unitDir (ψ + Real.pi / 2) := by
      rw [show P k = R • unitDir (ψ - Real.pi / n) by
        simp only [P, regular_apply_eq, zero_add, ψ]; congr 2; ring]
      refine hfin2 ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
          Real.cos_sub, Real.cos_add_pi_div_two]; ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
          Real.sin_sub, Real.sin_add_pi_div_two]; ring
    have hPnext : P (finRotate n k) = (R * Real.cos (Real.pi / n)) • unitDir ψ +
        (R * Real.sin (Real.pi / n)) • unitDir (ψ + Real.pi / 2) := by
      have hPn0 : P (finRotate n k) = R • unitDir (ψ + Real.pi / n) := by
        simp only [P, regular_apply_eq, zero_add]; congr 1
        rw [Fin.coe_finRotate_eq_ite]; split_ifs with hlast
        · have hk1 : ((k : ℕ) + 1 : ℝ) = n := by exact_mod_cast hlast
          have hang : 2 * Real.pi * ((0 : ℕ) : ℝ) / n = (ψ + Real.pi / n) - 2 * Real.pi := by
            dsimp only [ψ]; rw [Nat.cast_zero, mul_zero, zero_div]
            rw [show 2 * Real.pi * (k : ℕ) / n + Real.pi / n + Real.pi / n =
              2 * Real.pi * (((k : ℕ) + 1 : ℝ) / n) by ring, hk1, div_self hn_pos.ne', mul_one,
              sub_self]
          rw [hang, unitDir_sub_two_pi]
        · congr 1; dsimp only [ψ]; push_cast; ring
      rw [hPn0]; refine hfin2 ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero]
        rw [Real.cos_add, Real.cos_add_pi_div_two]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one]
        rw [Real.sin_add, Real.sin_add_pi_div_two]; ring
    have hp_basis : u • unitDir ψ + v • unitDir (ψ + Real.pi / 2) = p := by
      have hu_c : u = Real.cos ψ * p 0 + Real.sin ψ * p 1 := by
        dsimp only [u]; rw [inner_fin2, unitDir_apply_zero, unitDir_apply_one]
      have hv_c : v = -Real.sin ψ * p 0 + Real.cos ψ * p 1 := by
        dsimp only [v]; rw [inner_fin2, unitDir_apply_zero, unitDir_apply_one,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      have hcs := Real.cos_sq_add_sin_sq ψ
      refine hfin2 ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
          Real.cos_add_pi_div_two]; rw [hu_c, hv_c]; linear_combination p 0 * hcs
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
          Real.sin_add_pi_div_two]; rw [hu_c, hv_c]; linear_combination p 1 * hcs
    have hcomb : a • P k + b • P (finRotate n k) + w • (0 : EuclideanSpace ℝ (Fin 2)) = p := by
      rw [smul_zero, add_zero, hPk, hPnext, smul_sub, smul_add]
      have hsub_add :
          (a • ((R * Real.cos (Real.pi / n)) • unitDir ψ) -
              a • ((R * Real.sin (Real.pi / n)) • unitDir (ψ + Real.pi / 2))) +
            (b • ((R * Real.cos (Real.pi / n)) • unitDir ψ) +
              b • ((R * Real.sin (Real.pi / n)) • unitDir (ψ + Real.pi / 2))) =
          ((a + b) * (R * Real.cos (Real.pi / n))) • unitDir ψ +
            ((b - a) * (R * Real.sin (Real.pi / n))) • unitDir (ψ + Real.pi / 2) := by module
      rw [hsub_add, hab_eq, show b - a = v / (R * Real.sin (Real.pi / n)) by
        dsimp only [a, b]; ring, div_mul_cancel₀ _ hRc.ne', div_mul_cancel₀ _ hRs.ne']
      exact hp_basis
    refine convexHull_min ?_ (P.convex_hull ℝ) (mem_convexHull_triple ha0 hb0 hw0 (by ring) hcomb)
    rintro z (rfl | rfl | rfl)
    · exact P.apply_mem_hull ℝ k
    · exact P.apply_mem_hull ℝ (finRotate n k)
    · exact center_mem_hull_regular (by omega) 0 R 0

/-- The closed disk of inradius `R * Real.cos (Real.pi / n)` centered at `c` is contained in
`(Polygon.regular n c R θ₀).hull ℝ` for `3 ≤ n` and `0 < R`. -/
theorem closedBall_inradius_subset_hull_regular {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (θ₀ : ℝ) :
    Metric.closedBall c (R * Real.cos (Real.pi / n)) ⊆
      (Polygon.regular n c R θ₀).hull ℝ := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planarRot θ₀).toLinearMap.toAffineMap + AffineMap.const ℝ _ c
  have hf_apply : ∀ p, f p = c + planarRot θ₀ p := fun p ↦ by simp [f, add_comm]
  have hf_vert : f '' (Polygon.regular n 0 R 0).vertexSet =
      (Polygon.regular n c R θ₀).vertexSet := by
    ext q; simp only [Set.mem_image, Polygon.vertexSet_def, Set.mem_range, hf_apply]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, regular_eq_vadd_planarRot n c R θ₀ k⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, (regular_eq_vadd_planarRot n c R θ₀ k).symm⟩
  have hf_hull : f '' (Polygon.regular n 0 R 0).hull ℝ = (Polygon.regular n c R θ₀).hull ℝ := by
    rw [Polygon.hull_def, Polygon.hull_def, AffineMap.image_convexHull, hf_vert]
  intro q hq; rw [← hf_hull]
  refine ⟨(planarRot θ₀).symm (q - c), closedBall_inradius_subset_hull_regular_zero hn hR ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, (planarRot θ₀).symm.norm_map, ← dist_eq_norm]
    exact hq
  · rw [hf_apply, (planarRot θ₀).apply_symm_apply, add_sub_cancel]

/-- Radius $r_{\mathrm{in}} = r \left(\frac{1}{\sin(\pi / 5)} - 1\right)$ of the central circle
enclosed by a chain of five pairwise tangent outer circles of radius $r$ (`\S 4`, line 1022,
`Figure SB23397`). -/
noncomputable def rosetteInnerRadius (r : ℝ) : ℝ :=
  r * (1 / Real.sin (Real.pi / 5) - 1)

/-- Definitional unfolding of `rosetteInnerRadius`. -/
theorem rosetteInnerRadius_def (r : ℝ) :
    rosetteInnerRadius r = r * (1 / Real.sin (Real.pi / 5) - 1) := rfl

/-- Tangency configuration of terracotta vase SB23397 (`\S 4`, line 1022, `Figure SB23397`): for
$r > 0$, the five outer circles of radius $r$ centered at
`Polygon.regular 5 c (concaveCenterRadius 5 r) θ₀` are pairwise externally tangent (distance
$2r$ between consecutive centers) and each outer circle is externally tangent to the central
circle centered at `c` of radius `rosetteInnerRadius r` (center distance $r + r_{\mathrm{in}}$). -/
theorem rosette_SB23397_tangency (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    let centers := Polygon.regular 5 c (concaveCenterRadius 5 r) θ₀
    0 < rosetteInnerRadius r ∧
      (∀ k : Fin 5, dist (centers (finRotate 5 k)) (centers k) = 2 * r) ∧
      (∀ k : Fin 5, dist (centers k) c = r + rosetteInnerRadius r) := by
  dsimp only
  have hsin : 0 < Real.sin (Real.pi / 5) := sin_pi_div_pos (by decide)
  have hsin_lt : Real.sin (Real.pi / 5) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      le_rfl (by linarith [Real.pi_pos])
  have hR : 0 < concaveCenterRadius 5 r := concaveCenterRadius_pos (by decide) hr
  refine ⟨?_, fun k ↦ dist_consecutive_concaveCenter_eq_two_mul (by decide) c hr θ₀ k, fun k ↦ ?_⟩
  · rw [rosetteInnerRadius_def]; exact mul_pos hr (sub_pos.mpr ((one_lt_div hsin).mpr hsin_lt))
  · rw [Polygon.dist_regular_center 5 c hR.le θ₀ k, concaveCenterRadius_def,
      rosetteInnerRadius_def, Nat.cast_ofNat]; field_simp [hsin.ne']; ring

private lemma sin_cos_pi_div_five_bounds :
    (0.5877 : ℝ) < Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) < 0.5878 ∧
      (0.809015 : ℝ) < Real.cos (Real.pi / 5) ∧ Real.cos (Real.pi / 5) < 0.8090175 := by
  have hs_pos : 0 < Real.sin (Real.pi / 5) := sin_pi_div_pos (by decide)
  have h5_lo : (2.23606 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (2.23607 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_lo : (0.809015 : ℝ) < Real.cos (Real.pi / 5) := by rw [Real.cos_pi_div_five]; linarith
  have ht_hi : Real.cos (Real.pi / 5) < (0.8090175 : ℝ) := by rw [Real.cos_pi_div_five]; linarith
  have hst := Real.sin_sq_add_cos_sq (Real.pi / 5)
  have ht_sq_lo : (0.809015 : ℝ) ^ 2 < Real.cos (Real.pi / 5) ^ 2 := by gcongr
  have ht_sq_hi : Real.cos (Real.pi / 5) ^ 2 < (0.8090175 : ℝ) ^ 2 := by gcongr
  exact ⟨(sq_lt_sq₀ (by norm_num) hs_pos.le).mp (by linarith),
    (sq_lt_sq₀ hs_pos.le (by norm_num)).mp (by linarith), ht_lo, ht_hi⟩

/-- For `0 < r`, the SB23397 inner circle radius `rosetteInnerRadius r` is strictly smaller
than the outer circle radius `r` (`\S 4`, line 1022, `Figure SB23397`). -/
theorem rosetteInnerRadius_lt {r : ℝ} (hr : 0 < r) : rosetteInnerRadius r < r := by
  have hs_pos : 0 < Real.sin (Real.pi / 5) := sin_pi_div_pos (by decide)
  have hs_lo : (0.5877 : ℝ) < Real.sin (Real.pi / 5) := sin_cos_pi_div_five_bounds.1
  have hfactor : 1 / Real.sin (Real.pi / 5) - 1 < 1 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]
    linarith
  rw [rosetteInnerRadius_def]
  exact (mul_lt_mul_of_pos_left hfactor hr).trans_eq (mul_one r)

/-- For `0 < r`, `rosetteInnerRadius r ≠ r`. -/
theorem rosetteInnerRadius_ne {r : ℝ} (hr : 0 < r) : rosetteInnerRadius r ≠ r :=
  (rosetteInnerRadius_lt hr).ne

/-- Inner-disk containment and exact positive five-corner interstitial area for terracotta vase
SB23397 (`\S 4`, line 1022, `Figure SB23397`): for `centers := Polygon.regular 5 c
(concaveCenterRadius 5 r) θ₀` and `rIn := rosetteInnerRadius r` (`0 < r`), `rIn` is strictly less
than the pentagon inradius, `Metric.closedBall c rIn ⊆ centers.hull ℝ`, `Metric.ball c rIn` is
disjoint from every outer open disk `Metric.ball (centers k) r` and lies inside
`regularConcavePolyarc 5 c r θ₀`, and the interstitial region between the five outer circles and
the central circle has exact positive Lebesgue area
`concavePolyarcArea 5 (concaveInteriorAngle 5 * r) - Real.pi * rIn ^ 2`. -/
theorem rosette_SB23397_inner_disk_and_area (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    let centers := Polygon.regular 5 c (concaveCenterRadius 5 r) θ₀
    let rIn := rosetteInnerRadius r
    rIn < concaveCenterRadius 5 r * Real.cos (Real.pi / 5) ∧
      Metric.closedBall c rIn ⊆ centers.hull ℝ ∧
      (∀ k : Fin 5, Disjoint (Metric.ball c rIn) (Metric.ball (centers k) r)) ∧
      Metric.ball c rIn ⊆ regularConcavePolyarc 5 c r θ₀ ∧
      volume.real (regularConcavePolyarc 5 c r θ₀ \ Metric.ball c rIn) =
        concavePolyarcArea 5 (concaveInteriorAngle 5 * r) - Real.pi * rIn ^ 2 ∧
      0 < volume.real (regularConcavePolyarc 5 c r θ₀ \ Metric.ball c rIn) := by
  dsimp only
  set centers := Polygon.regular 5 c (concaveCenterRadius 5 r) θ₀
  set rIn := rosetteInnerRadius r
  set s := Real.sin (Real.pi / 5); set t := Real.cos (Real.pi / 5)
  have hs_pos : 0 < s := sin_pi_div_pos (by decide)
  rcases sin_cos_pi_div_five_bounds with ⟨hs_lo, hs_hi, ht_lo, _⟩
  have hR : 0 < concaveCenterRadius 5 r := concaveCenterRadius_pos (by decide) hr
  have hrIn_lt : rIn < concaveCenterRadius 5 r * t := by
    have h1 : rIn = r * (1 - s) / s := by
      dsimp only [rIn, s]; rw [rosetteInnerRadius_def]; field_simp [hs_pos.ne']
    have h2 : concaveCenterRadius 5 r * t = r * t / s := by
      dsimp only [s, t]; rw [concaveCenterRadius_def, Nat.cast_ofNat]; ring
    rw [h1, h2]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hr) hs_pos
  have hclosed_sub : Metric.closedBall c rIn ⊆ centers.hull ℝ :=
    (Metric.closedBall_subset_closedBall hrIn_lt.le).trans
      (closedBall_inradius_subset_hull_regular (by decide) c hR θ₀)
  rcases rosette_SB23397_tangency c hr θ₀ with ⟨hrIn_pos, _, hdist⟩
  have hdisj : ∀ k : Fin 5, Disjoint (Metric.ball c rIn) (Metric.ball (centers k) r) := fun k ↦ by
    rw [Set.disjoint_left]; intro p hpc hpk; rw [Metric.mem_ball] at hpc hpk
    have := dist_triangle (centers k) p c; have := hdist k
    rw [dist_comm p (centers k)] at hpk; linarith
  have hball_sub : Metric.ball c rIn ⊆ regularConcavePolyarc 5 c r θ₀ := fun p hp ↦ by
    rw [regularConcavePolyarc_def, Set.mem_sdiff, Set.mem_iUnion]
    exact ⟨hclosed_sub (Metric.ball_subset_closedBall hp),
      fun ⟨k, hpk⟩ ↦ Set.disjoint_left.mp (hdisj k) hp hpk⟩
  have hpoly_fin : volume (regularConcavePolyarc 5 c r θ₀) ≠ ⊤ := by
    have hcompact : IsCompact ((Polygon.regular 5 c (concaveCenterRadius 5 r) θ₀).hull ℝ) := by
      rw [Polygon.hull_def, Polygon.vertexSet_def]
      exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
    exact ne_top_of_le_ne_top hcompact.measure_lt_top.ne (measure_mono Set.sdiff_subset)
  have hvol_ball : volume.real (Metric.ball c rIn) = Real.pi * rIn ^ 2 := by
    have hvol_eq : volume (Metric.ball c rIn) = volume (Metric.closedBall c rIn) := by
      refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
      have hcov : Metric.closedBall c rIn ⊆ Metric.ball c rIn ∪ Metric.sphere c rIn := fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp
        exact (lt_or_ge (dist p c) rIn).imp_right fun hge ↦ le_antisymm hp hge
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq
        (by rw [Measure.addHaar_sphere volume c rIn, add_zero]))
    rw [Measure.real_def, hvol_eq, ← Measure.real_def, volume_real_closedBall_fin_two c hrIn_pos.le]
  have harea : volume.real (regularConcavePolyarc 5 c r θ₀ \ Metric.ball c rIn) =
      concavePolyarcArea 5 (concaveInteriorAngle 5 * r) - Real.pi * rIn ^ 2 := by
    rw [MeasureTheory.measureReal_sdiff hball_sub Metric.isOpen_ball.measurableSet hpoly_fin,
      measureReal_regularConcavePolyarc (by decide) c hr θ₀, hvol_ball]
  have harea_pos : 0 < volume.real (regularConcavePolyarc 5 c r θ₀ \ Metric.ball c rIn) := by
    rw [harea, concavePolyarcArea_of_radius (by decide) r, Real.cot_eq_cos_div_sin]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hcot_gt : (6.88 : ℝ) < 5 * (t / s) := by
      rw [← mul_div_assoc, lt_div_iff₀ hs_pos]; nlinarith only [hs_hi, ht_lo, hs_pos]
    have hinv_lt : 1 / s - 1 < (0.702 : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]; nlinarith only [hs_lo]
    have h0 : 0 ≤ 1 / s - 1 := by rw [sub_nonneg, one_le_div hs_pos]; exact Real.sin_le_one _
    have hrIn_sq_lt : rIn ^ 2 < (0.702 : ℝ) ^ 2 * r ^ 2 := by
      rw [show rIn ^ 2 = (1 / s - 1) ^ 2 * r ^ 2 by
        dsimp only [rIn]; rw [rosetteInnerRadius_def]; ring]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hinv_lt h0 (by decide)) (sq_pos_of_pos hr)
    have hpi_rIn_lt : Real.pi * rIn ^ 2 < 3.15 * 0.702 ^ 2 * r ^ 2 :=
      (mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hrIn_pos)).trans
        ((mul_lt_mul_of_pos_left hrIn_sq_lt (by norm_num)).trans_eq (by ring))
    have hcoeff : 6.88 - 3 * 3.15 / 2 < 5 * (t / s) - ((5 : ℕ) - 2 : ℝ) * Real.pi / 2 := by
      norm_num at *; linarith
    have hpoly_gt : (6.88 - 3 * 3.15 / 2) * r ^ 2 <
        5 * r ^ 2 * (t / s) - ((5 : ℕ) - 2 : ℝ) * Real.pi / 2 * r ^ 2 :=
      (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hr)).trans_eq (by ring)
    have hgap : (3.15 : ℝ) * 0.702 ^ 2 * r ^ 2 < (6.88 - 3 * 3.15 / 2) * r ^ 2 :=
      mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hr)
    linarith
  exact ⟨hrIn_lt, hclosed_sub, hdisj, hball_sub, harea, harea_pos⟩

end ArtifactRosette

end Papers.arxiv_2212_12423
