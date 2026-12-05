module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v1), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07743.BrahmaguptaTheorem

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Alternative Approach 1: Open-Ball Reachability and Real-Analytic Continuation

This module formalizes the first alternative control-theory proof from the discussion of Richard
Evan Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v1`,
`brahma.tex` lines 319--325):

* **Connected open simplex (`openArcSimplex`)**: the convex (hence preconnected) open 3-simplex
  `{(a₀, a₁, a₂) ∈ ℝ³ | 0 < a₀, a₁, a₂ ∧ a₀ + a₁ + a₂ < 2π}` parametrizing convex cyclic
  quadrilaterals modulo Euclidean similarity via `coordsOfArcVec`.
* **Real-analytic continuation (`brahmaguptaRatio_eq_one_via_analytic`)**: using only local
  7-step reachability (`coordsReachable_of_close`) on an open ball around `CyclicQuadCoords.square`,
  `brahmaguptaRatio` equals `1` on a neighborhood of the square and therefore identically equals
  `1` across `openArcSimplex` by real-analytic continuation
  (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`), independently of
  `BrahmaguptaTheorem.brahmaguptaRatio_eq_one` and `coordsReachable_all`.

## Main declarations

* `Papers.arxiv_2201_07743.openArcSimplex`: convex open 3-simplex of positive circle-arc triples.
* `Papers.arxiv_2201_07743.coordsOfArcVec`: `CyclicQuadCoords` associated to `x ∈ openArcSimplex`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_one_via_analytic`: independent proof of
  `brahmaguptaRatio Q = 1` via real-analytic continuation.

## Source correspondence

* `brahma.tex` lines 319--325:
  `openArcSimplex`, `isOpen_openArcSimplex`, `convex_openArcSimplex`, `coordsOfArcVec`,
  `brahmaguptaRatio_eq_one_via_analytic`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real Topology

namespace Papers.arxiv_2201_07743

/-- The open 3-simplex `{(a₀, a₁, a₂) ∈ ℝ³ | 0 < a₀, a₁, a₂ ∧ a₀ + a₁ + a₂ < 2π}` parametrizing
convex cyclic quadrilaterals up to Euclidean similarity. -/
def openArcSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 2 * π}

/-- Membership characterization for `openArcSimplex`. -/
theorem mem_openArcSimplex_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ openArcSimplex ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 2 * π := by
  exact Iff.rfl

/-- `openArcSimplex` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_openArcSimplex : IsOpen openArcSimplex := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).continuous
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).continuous
  exact (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const hc2).inter
        (isOpen_lt ((hc0.add hc1).add hc2) continuous_const)))

/-- `openArcSimplex` is convex (hence preconnected) in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_openArcSimplex : Convex ℝ openArcSimplex := by
  intro x hx y hy a b ha hb hab
  simp only [mem_openArcSimplex_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb (le_of_lt hy.1)),
      add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2.1) (mul_nonneg hb (le_of_lt hy.2.1)),
      add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2.2.1) (mul_nonneg hb (le_of_lt hy.2.2.1)), ?_⟩
    rcases lt_or_eq_of_le hb with hb_pos | rfl
    · calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
          = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
        _ < a * (2 * π) + b * (2 * π) :=
            add_lt_add (mul_lt_mul_of_pos_left hx.2.2.2 ha_pos)
              (mul_lt_mul_of_pos_left hy.2.2.2 hb_pos)
        _ = 2 * π := by linear_combination (2 * π) * hab
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hx.2.2.2
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy

/-- The `CyclicQuadCoords` associated to a point `x ∈ openArcSimplex`. -/
noncomputable def coordsOfArcVec (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ openArcSimplex) :
    CyclicQuadCoords where
  arc := ![x 0, x 1, x 2, 2 * π - (x 0 + x 1 + x 2)]
  arc_pos i := by
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · exact sub_pos.mpr hx.2.2.2
  arc_sum := by
    rw [Fin.sum_univ_four]
    change x 0 + x 1 + x 2 + (2 * π - (x 0 + x 1 + x 2)) = 2 * π
    ring

@[simp] theorem coordsOfArcVec_arc_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openArcSimplex) :
    (coordsOfArcVec x hx).arc 0 = x 0 := by rfl

@[simp] theorem coordsOfArcVec_arc_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openArcSimplex) :
    (coordsOfArcVec x hx).arc 1 = x 1 := by rfl

@[simp] theorem coordsOfArcVec_arc_two {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openArcSimplex) :
    (coordsOfArcVec x hx).arc 2 = x 2 := by rfl

@[simp] theorem coordsOfArcVec_arc_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openArcSimplex) :
    (coordsOfArcVec x hx).arc 3 = 2 * π - (x 0 + x 1 + x 2) := by rfl

private noncomputable def simplexA2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2⁻¹ * ((Real.cos (x 0 + x 1) - 1) * (Real.sin (x 0 + x 1 + x 2) - Real.sin (x 0)) -
    Real.sin (x 0 + x 1) * (Real.cos (x 0 + x 1 + x 2) - Real.cos (x 0)))) ^ 2

private noncomputable def simplexB2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let e0 := 2 * Real.sin (x 0 / 2)
  let e1 := 2 * Real.sin (x 1 / 2)
  let e2 := 2 * Real.sin (x 2 / 2)
  let e3 := 2 * Real.sin ((2 * π - (x 0 + x 1 + x 2)) / 2)
  let s := (e0 + e1 + e2 + e3) / 2
  (s - e0) * (s - e1) * (s - e2) * (s - e3)

private lemma simplexRatio_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ openArcSimplex) :
    simplexA2 x / simplexB2 x = brahmaguptaRatio (coordsOfArcVec x hx).toPolygon := by
  let c := coordsOfArcVec x hx
  have hA : c.toPolygon.signedArea stdPlaneOrientation ^ 2 = simplexA2 x := by
    rw [Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply]
    simp only [CyclicQuadCoords.toPolygon_apply, vsub_eq_sub, PiLp.sub_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, CyclicQuadCoords.vertexAngle_zero,
      CyclicQuadCoords.vertexAngle_one, CyclicQuadCoords.vertexAngle_two,
      CyclicQuadCoords.vertexAngle_three, Real.cos_zero, Real.sin_zero, sub_zero,
      c, coordsOfArcVec_arc_zero, coordsOfArcVec_arc_one, coordsOfArcVec_arc_two, simplexA2]
  have hB : brahmaguptaB2 c.toPolygon = simplexB2 x := by
    rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four]
    simp only [c.edgeLength_toPolygon, c, coordsOfArcVec_arc_zero, coordsOfArcVec_arc_one,
      coordsOfArcVec_arc_two, coordsOfArcVec_arc_three, simplexB2]
    ring
  rw [brahmaguptaRatio_def, hA, hB]

private lemma square_arc_eq_pi_div_two (i : Fin 4) :
    CyclicQuadCoords.square.arc i = π / 2 := by
  have hsum : CyclicQuadCoords.square.arc 0 + CyclicQuadCoords.square.arc 1 +
      CyclicQuadCoords.square.arc 2 + CyclicQuadCoords.square.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using CyclicQuadCoords.square.arc_sum
  have ha0 := CyclicQuadCoords.square.arc_pos 0
  have ha1 := CyclicQuadCoords.square.arc_pos 1
  have ha2 := CyclicQuadCoords.square.arc_pos 2
  have ha3 := CyclicQuadCoords.square.arc_pos 3
  have hsq := CyclicQuadCoords.toPolygon_square
  have ha0_eq : CyclicQuadCoords.square.arc 0 = π / 2 := by
    have hv10 := congrArg (fun P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ P 1 0) hsq
    have hv11 := congrArg (fun P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ P 1 1) hsq
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv10 hv11
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hv10
    have hk_lo : (0 : ℝ) < (2 * (k : ℝ) + 1) * π / 2 := hk ▸ ha0
    have hk_hi : (2 * (k : ℝ) + 1) * π / 2 < 2 * π := by
      rw [← hk]; linarith
    have hk_gt : (0 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have hk_lt : 2 * (k : ℝ) + 1 < 4 := by nlinarith [Real.pi_pos]
    have hki : 0 < 2 * k + 1 := by exact_mod_cast hk_gt
    have hki' : 2 * k + 1 < 4 := by exact_mod_cast hk_lt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simpa using hk
    · have hsin : Real.sin (3 * π / 2) = -1 := by
        rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have hk1 : CyclicQuadCoords.square.arc 0 = 3 * π / 2 := by
        rw [hk]; norm_num
      rw [hk1, hsin] at hv11
      norm_num at hv11
  have ha01_eq : CyclicQuadCoords.square.arc 0 + CyclicQuadCoords.square.arc 1 = π := by
    have hv20 := congrArg (fun P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ P 2 0) hsq
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_two,
      Matrix.cons_val_zero] at hv20
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hv20
    have hlo : (0 : ℝ) < π + (k : ℝ) * (2 * π) := by rw [hk]; linarith
    have hhi : π + (k : ℝ) * (2 * π) < 2 * π := by rw [hk]; linarith
    have hgt : (-1 : ℝ) < 2 * (k : ℝ) := by nlinarith [Real.pi_pos]
    have hlt : 2 * (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk_gt : (-1 : ℤ) < 2 * k := by exact_mod_cast hgt
    have hk_lt : 2 * k < 1 := by exact_mod_cast hlt
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hk.symm
  have ha012_eq : CyclicQuadCoords.square.arc 0 + CyclicQuadCoords.square.arc 1 +
      CyclicQuadCoords.square.arc 2 = 3 * π / 2 := by
    have hv30 := congrArg (fun P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ P 3 0) hsq
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_three,
      Matrix.cons_val_zero] at hv30
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hv30
    have hk_lo : π < (2 * (k : ℝ) + 1) * π / 2 := by rw [← hk]; linarith
    have hk_hi : (2 * (k : ℝ) + 1) * π / 2 < 2 * π := by rw [← hk]; linarith
    have hk_gt : (2 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have hk_lt : 2 * (k : ℝ) + 1 < 4 := by nlinarith [Real.pi_pos]
    have hki : 2 < 2 * k + 1 := by exact_mod_cast hk_gt
    have hki' : 2 * k + 1 < 4 := by exact_mod_cast hk_lt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hk]; ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · exact ha0_eq
  · linarith
  · linarith
  · linarith

private lemma simplexRatio_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x ↦ simplexA2 x / simplexB2 x) openArcSimplex := by
  have hp : ∀ i : Fin 3, AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) openArcSimplex :=
    fun i ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).analyticOnNhd openArcSimplex
  have hcos : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, AnalyticOnNhd ℝ f openArcSimplex →
      AnalyticOnNhd ℝ (fun x ↦ Real.cos (f x)) openArcSimplex :=
    fun hf ↦ Real.analyticOnNhd_cos.comp hf (Set.mapsTo_univ _ _)
  have hsin : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, AnalyticOnNhd ℝ f openArcSimplex →
      AnalyticOnNhd ℝ (fun x ↦ Real.sin (f x)) openArcSimplex :=
    fun hf ↦ Real.analyticOnNhd_sin.comp hf (Set.mapsTo_univ _ _)
  have hx01 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 + x 1) openArcSimplex :=
    (hp 0).add (hp 1)
  have hx012 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 + x 1 + x 2)
      openArcSimplex :=
    hx01.add (hp 2)
  have hA : AnalyticOnNhd ℝ simplexA2 openArcSimplex := by
    refine (analyticOnNhd_const.mul
      ((((hcos hx01).sub analyticOnNhd_const).mul ((hsin hx012).sub (hsin (hp 0)))).sub
        ((hsin hx01).mul ((hcos hx012).sub (hcos (hp 0)))))).pow 2
  have he0 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.sin (x 0 / 2))
      openArcSimplex :=
    analyticOnNhd_const.mul (hsin ((hp 0).mul analyticOnNhd_const))
  have he1 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.sin (x 1 / 2))
      openArcSimplex :=
    analyticOnNhd_const.mul (hsin ((hp 1).mul analyticOnNhd_const))
  have he2 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.sin (x 2 / 2))
      openArcSimplex :=
    analyticOnNhd_const.mul (hsin ((hp 2).mul analyticOnNhd_const))
  have he3 : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      2 * Real.sin ((2 * π - (x 0 + x 1 + x 2)) / 2)) openArcSimplex :=
    analyticOnNhd_const.mul (hsin ((analyticOnNhd_const.sub hx012).mul analyticOnNhd_const))
  have hs : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (2 * Real.sin (x 0 / 2) + 2 * Real.sin (x 1 / 2) + 2 * Real.sin (x 2 / 2) +
        2 * Real.sin ((2 * π - (x 0 + x 1 + x 2)) / 2)) / 2) openArcSimplex :=
    (((he0.add he1).add he2).add he3).mul analyticOnNhd_const
  have hB : AnalyticOnNhd ℝ simplexB2 openArcSimplex := by
    change AnalyticOnNhd ℝ (fun x ↦ _ * _ * _ * _) openArcSimplex
    exact (((hs.sub he0).mul (hs.sub he1)).mul (hs.sub he2)).mul (hs.sub he3)
  have hB_ne : ∀ x ∈ openArcSimplex, simplexB2 x ≠ 0 := by
    intro x hx
    have hpos : 0 < brahmaguptaB2 (coordsOfArcVec x hx).toPolygon :=
      (coordsOfArcVec x hx).isConvexCyclicQuad_toPolygon.brahmaguptaB2_pos
    have hBeq : brahmaguptaB2 (coordsOfArcVec x hx).toPolygon = simplexB2 x := by
      rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
        Polygon.perimeter_def, Fin.sum_univ_four]
      simp only [CyclicQuadCoords.edgeLength_toPolygon, coordsOfArcVec_arc_zero,
        coordsOfArcVec_arc_one, coordsOfArcVec_arc_two, coordsOfArcVec_arc_three, simplexB2]
      ring
    exact ne_of_gt (hBeq ▸ hpos)
  exact hA.div hB hB_ne

/-- **Approach 1 via analytic continuation (`brahma.tex` lines 319--325)**: `brahmaguptaRatio`
equals `1` on an open ball around `CyclicQuadCoords.square` by 7-step local reachability
(`coordsReachable_of_close`) and extends identically across the connected open simplex
`openArcSimplex` by real-analytic continuation. -/
theorem brahmaguptaRatio_eq_one_via_analytic {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) : brahmaguptaRatio Q = 1 := by
  let sqVec : EuclideanSpace ℝ (Fin 3) := !₂[π / 2, π / 2, π / 2]
  have hsq_mem : sqVec ∈ openArcSimplex := by
    rw [mem_openArcSimplex_iff]
    change 0 < π / 2 ∧ 0 < π / 2 ∧ 0 < π / 2 ∧ π / 2 + π / 2 + π / 2 < 2 * π
    exact ⟨by positivity, by positivity, by positivity, by linarith [Real.pi_pos]⟩
  let δ : ℝ := min (π / 12) (minArc CyclicQuadCoords.square / 24)
  have hδ : 0 < δ :=
    lt_min (by positivity) (div_pos (minArc_pos CyclicQuadCoords.square) (by norm_num))
  have hball_eq : ∀ x ∈ Metric.ball sqVec δ,
      simplexA2 x / simplexB2 x = 1 := by
    intro x hx_ball
    rw [Metric.mem_ball, dist_eq_norm] at hx_ball
    have hcoord_close : ∀ i : Fin 3, |x i - π / 2| < δ := fun i ↦ by
      have hle : ‖(x - sqVec) i‖ ≤ ‖x - sqVec‖ := PiLp.norm_apply_le (x - sqVec) i
      have hsq_i : sqVec i = π / 2 := by fin_cases i <;> rfl
      rw [PiLp.sub_apply, hsq_i, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hx_ball
    have h0_lt : |x 0 - π / 2| < π / 12 := lt_of_lt_of_le (hcoord_close 0) (min_le_left _ _)
    have h1_lt : |x 1 - π / 2| < π / 12 := lt_of_lt_of_le (hcoord_close 1) (min_le_left _ _)
    have h2_lt : |x 2 - π / 2| < π / 12 := lt_of_lt_of_le (hcoord_close 2) (min_le_left _ _)
    have hx_mem : x ∈ openArcSimplex := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [(abs_lt.mp h0_lt).1, Real.pi_pos]
      · linarith [(abs_lt.mp h1_lt).1, Real.pi_pos]
      · linarith [(abs_lt.mp h2_lt).1, Real.pi_pos]
      · linarith [(abs_lt.mp h0_lt).2, (abs_lt.mp h1_lt).2, (abs_lt.mp h2_lt).2, Real.pi_pos]
    have hreach_close : ∀ i : Fin 4,
        |(coordsOfArcVec x hx_mem).arc i - CyclicQuadCoords.square.arc i| <
          minArc CyclicQuadCoords.square / 6 := by
      intro i
      rw [square_arc_eq_pi_div_two i]
      have hm_le : δ ≤ minArc CyclicQuadCoords.square / 24 := min_le_right _ _
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · exact lt_of_lt_of_le (hcoord_close 0) (by linarith [minArc_pos CyclicQuadCoords.square])
      · exact lt_of_lt_of_le (hcoord_close 1) (by linarith [minArc_pos CyclicQuadCoords.square])
      · exact lt_of_lt_of_le (hcoord_close 2) (by linarith [minArc_pos CyclicQuadCoords.square])
      · rw [coordsOfArcVec_arc_three]
        have hsum_eq : 2 * π - (x 0 + x 1 + x 2) - π / 2 =
            -((x 0 - π / 2) + (x 1 - π / 2) + (x 2 - π / 2)) := by ring
        rw [hsum_eq, abs_neg]
        linarith [abs_add_le ((x 0 - π / 2) + (x 1 - π / 2)) (x 2 - π / 2),
          abs_add_le (x 0 - π / 2) (x 1 - π / 2),
          hcoord_close 0, hcoord_close 1, hcoord_close 2, minArc_pos CyclicQuadCoords.square]
    have hcr : CoordsReachable CyclicQuadCoords.square (coordsOfArcVec x hx_mem) :=
      coordsReachable_of_close hreach_close
    have hmr : MorphRecutReachable CyclicQuadCoords.square.toPolygon
        (coordsOfArcVec x hx_mem).toPolygon :=
      morphRecutReachable_of_coordsReachable hcr
    rw [simplexRatio_eq hx_mem, ← brahmaguptaRatio_eq_of_morphRecutReachable hmr,
      CyclicQuadCoords.brahmaguptaRatio_square]
  have hev : (fun x ↦ simplexA2 x / simplexB2 x) =ᶠ[𝓝 sqVec] (fun _ ↦ (1 : ℝ)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hball_eq
  have heq_on : Set.EqOn (fun x ↦ simplexA2 x / simplexB2 x) (fun _ ↦ (1 : ℝ)) openArcSimplex :=
    simplexRatio_analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      convex_openArcSimplex.isPreconnected hsq_mem hev
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ
  let x : EuclideanSpace ℝ (Fin 3) := !₂[c.arc 0, c.arc 1, c.arc 2]
  have hcsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have hx_mem : x ∈ openArcSimplex := by
    rw [mem_openArcSimplex_iff]
    change 0 < c.arc 0 ∧ 0 < c.arc 1 ∧ 0 < c.arc 2 ∧ c.arc 0 + c.arc 1 + c.arc 2 < 2 * π
    exact ⟨c.arc_pos 0, c.arc_pos 1, c.arc_pos 2, by linarith [c.arc_pos 3]⟩
  have hcx : coordsOfArcVec x hx_mem = c := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · change 2 * π - (c.arc 0 + c.arc 1 + c.arc 2) = c.arc 3
      linarith
  rw [CyclicQuadCoords.brahmaguptaRatio_eq_of_coords_repr hr hrepr, ← hcx, ← simplexRatio_eq hx_mem]
  exact heq_on hx_mem

end Papers.arxiv_2201_07743
