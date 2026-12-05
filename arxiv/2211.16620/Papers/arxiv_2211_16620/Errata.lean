module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Compiled-Source Statement Discrepancies and Sharp Repairs for `arXiv:2211.16620v1`

Lean 4 counterexamples on canonical carriers and sharp repaired identities under standard Lean
axioms for the three compiled statement discrepancies in
`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):

1. **Eq. `(mc3)` (line 258)**: the paper writes
   `\int_0^x T_m(t)\,dt = \frac{T_{m+1}(x)}{2(m+1)} - \frac{T_{m-1}(x)}{2(m-1)}` for `m ≥ 2`,
   omitting the evaluation at `0`. At `m = 3, x = 0`, the definite integral is `0` while
   `T_4(0) / 8 - T_2(0) / 4 = 3 / 8 ≠ 0`.
2. **lines 261–270 (preceding Eq. `(mc5)`)**: under `s = \frac{2}{b - a}(t - \frac{a + b}{2})`,
   the substitution wrote `dt = \frac{2}{b - a}\,ds` instead of `\frac{b - a}{2}\,ds`,
   yielding `\mathcal{Z}_m^{(a,b)}(x) = \frac{1}{b-a}(\tilde{T}_{m+1}^{(a,b)}(x)/(m+1) -
   \tilde{T}_{m-1}^{(a,b)}(x)/(m-1))`
   with derivative `(4 / (b - a)^2) \tilde{T}_m^{(a,b)}(x) ≠ \tilde{T}_m^{(a,b)}(x)` whenever
   `|b - a| ≠ 2` (witnessed on `[a, b] = [0, 1], m = 2, x = 1`).
3. **Remark 2.1 (lines 307–309)**: the stated orientation condition
   `\sum_{j=1}^{m-1} (x_{j+1} - x_j)(y_{j+1} + y_j) < 0` omits the closing edge
   `(x_1 - x_m)(y_1 + y_m)`. The simple counterclockwise triangle `((0, 10), (2, 11), (1, 12))`
   has positive signed area `3/2`, yet the open sum equals `19 > 0`.

## Main declarations

* `Papers.«arxiv-2211.16620».disproof_eq_mc3_at_three_zero`,
  `Papers.«arxiv-2211.16620».integral_T_zero_repaired`.
* `Papers.«arxiv-2211.16620».paperWrongZ`,
  `Papers.«arxiv-2211.16620».disproof_eq_mc5_unit_interval`,
  `Papers.«arxiv-2211.16620».hasDerivAt_paperWrongZ`.
* `Papers.«arxiv-2211.16620».paperOpenTrapezoidSum`,
  `Papers.«arxiv-2211.16620».closedTrapezoidSum`,
  `Papers.«arxiv-2211.16620».closedTrapezoidSum_eq_neg_two_mul_signedArea`,
  `Papers.«arxiv-2211.16620».closedTrapezoidSum_lt_zero_iff_isPositivelyOriented`,
  `Papers.«arxiv-2211.16620».errataTriangle`,
  `Papers.«arxiv-2211.16620».signedArea_errataTriangle`,
  `Papers.«arxiv-2211.16620».isSimple_errataTriangle`,
  `Papers.«arxiv-2211.16620».isPositivelyOriented_map_planeToComplexL2_errataTriangle`,
  `Papers.«arxiv-2211.16620».paperOpenTrapezoidSum_errataTriangle`,
  `Papers.«arxiv-2211.16620».closedTrapezoidSum_errataTriangle`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 2.1 Eq. `(mc3)` (`line 258`): `disproof_eq_mc3_at_three_zero`,
  `integral_T_zero_repaired`.
* Section 2.1, lines 261–270 (preceding Eq. `(mc5)`): `paperWrongZ`,
  `disproof_eq_mc5_unit_interval`, `hasDerivAt_paperWrongZ`.
* Section 2.1 Remark 2.1 (`lines 307–309`): `paperOpenTrapezoidSum`, `closedTrapezoidSum`,
  `closedTrapezoidSum_eq_neg_two_mul_signedArea`,
  `closedTrapezoidSum_lt_zero_iff_isPositivelyOriented`, `errataTriangle`,
  `signedArea_errataTriangle`, `isSimple_errataTriangle`,
  `isPositivelyOriented_map_planeToComplexL2_errataTriangle`,
  `paperOpenTrapezoidSum_errataTriangle`, `closedTrapezoidSum_errataTriangle`.

## Formalization notes

All items here correspond directly to `Papers/arxiv-2211.16620/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open EuclideanGeometry MeasureTheory Polynomial
open scoped EuclideanGeometry Real

/-! ### Erratum 1: Missing lower-limit constant in Eq. `(mc3)` -/

section EqMc3

/-- Counterexample to compiled Eq. `(mc3)` (`arXiv:2211.16620v1`, line 258): for `m = 3` and
`x = 0`, `∫_0^0 T_3(t) dt = 0`, whereas the printed formula
`T_{m+1}(x)/(2(m+1)) - T_{m-1}(x)/(2(m-1))` evaluates to `3/8 ≠ 0`. -/
theorem disproof_eq_mc3_at_three_zero :
    let m : ℕ := 3
    let x : ℝ := 0
    (∫ t in (0 : ℝ)..x, (Polynomial.Chebyshev.T ℝ m).eval t) ≠
      (Polynomial.Chebyshev.T ℝ (m + 1)).eval x / (2 * ((m : ℝ) + 1)) -
        (Polynomial.Chebyshev.T ℝ (m - 1)).eval x / (2 * ((m : ℝ) - 1)) := by
  dsimp only
  rw [intervalIntegral.integral_same]
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval (0 : ℝ) = -1 := by
    rw [Polynomial.Chebyshev.T_two]; norm_num
  have hT3 : (Polynomial.Chebyshev.T ℝ 3).eval (0 : ℝ) = 0 := by
    change (Polynomial.Chebyshev.T ℝ (1 + 2 : ℤ)).eval (0 : ℝ) = 0
    rw [Polynomial.Chebyshev.T_add_two]; simp [Polynomial.Chebyshev.T_two]
  have hT4 : (Polynomial.Chebyshev.T ℝ 4).eval (0 : ℝ) = 1 := by
    change (Polynomial.Chebyshev.T ℝ (2 + 2 : ℤ)).eval (0 : ℝ) = 1
    rw [Polynomial.Chebyshev.T_add_two]
    simp [hT3, hT2]
  change (0 : ℝ) ≠
    (Polynomial.Chebyshev.T ℝ 4).eval 0 / (2 * ((3 : ℝ) + 1)) -
      (Polynomial.Chebyshev.T ℝ 2).eval 0 / (2 * ((3 : ℝ) - 1))
  rw [hT4, hT2]
  norm_num

/-- Sharp repair of Eq. `(mc3)` for `m ≥ 2`: subtracting the `t = 0` boundary value of
`T_{m+1}(t)/(2(m+1)) - T_{m-1}(t)/(2(m-1))` gives the exact definite integral from `0` to `x`. -/
theorem integral_T_zero_repaired {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (Polynomial.Chebyshev.T ℝ m).eval t =
      ((Polynomial.Chebyshev.T ℝ (m + 1)).eval x / (2 * ((m : ℝ) + 1)) -
          (Polynomial.Chebyshev.T ℝ (m - 1)).eval x / (2 * ((m : ℝ) - 1))) -
        ((Polynomial.Chebyshev.T ℝ (m + 1)).eval 0 / (2 * ((m : ℝ) + 1)) -
          (Polynomial.Chebyshev.T ℝ (m - 1)).eval 0 / (2 * ((m : ℝ) - 1))) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hm1_real : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm2_real : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Polynomial.Chebyshev.integral_eval_T m 0 x, Polynomial.Chebyshev.chebyshevTAntideriv_def,
    ite_eq_right hm0, ite_eq_right hm1]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  change (1 / 2 : ℝ) *
      (((m : ℝ) + 1)⁻¹ * (Polynomial.Chebyshev.T ℝ (m + 1)).eval x -
        ((m : ℝ) - 1)⁻¹ * (Polynomial.Chebyshev.T ℝ (m - 1)).eval x) -
    (1 / 2 : ℝ) *
      (((m : ℝ) + 1)⁻¹ * (Polynomial.Chebyshev.T ℝ (m + 1)).eval 0 -
        ((m : ℝ) - 1)⁻¹ * (Polynomial.Chebyshev.T ℝ (m - 1)).eval 0) = _
  field_simp [hm1_real, hm2_real]

end EqMc3

/-! ### Erratum 2: Reciprocal scaling factor in lines 261–270 (preceding Eq. `(mc5)`) -/

section EqMc5

/-- Printed formula for $\mathcal{Z}_m^{(a,b)}$ prior to Eq. `(mc5)` in `arXiv:2211.16620v1`
(line 270), using `1 / (b - a)` in place of `(b - a) / 4`. -/
noncomputable def paperWrongZ (a b : ℝ) (m : ℕ) : ℝ[X] :=
  Polynomial.C (1 / (b - a)) *
    (Polynomial.C ((m + 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m + 1) -
      Polynomial.C ((m - 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m - 1))

theorem paperWrongZ_def (a b : ℝ) (m : ℕ) :
    paperWrongZ a b m =
      Polynomial.C (1 / (b - a)) *
        (Polynomial.C ((m + 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m + 1) -
          Polynomial.C ((m - 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m - 1)) := rfl

/-- Exact scaling relation: for `a ≠ b` and `m ≥ 2`, the printed `paperWrongZ` satisfies
`d/dx paperWrongZ(x) = (4 / (b - a)^2) * T̃_m^{(a,b)}(x)`. -/
theorem hasDerivAt_paperWrongZ {a b : ℝ} (hab : a ≠ b) {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    HasDerivAt (fun t ↦ (paperWrongZ a b m).eval t)
      ((4 / (b - a) ^ 2) * (scaledChebyshevPoly a b m).eval x) x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have heq : (paperWrongZ a b m : ℝ[X]) =
      Polynomial.C (4 / (b - a) ^ 2) * scaledChebyshevAntideriv a b m := by
    rw [paperWrongZ_def, scaledChebyshevAntideriv_eq_of_two_le a b hm, ← mul_assoc,
      ← Polynomial.C_mul]
    congr 1
    field_simp [hba]
  rw [heq]
  simpa [Polynomial.eval_mul, Polynomial.eval_C] using
    (hasDerivAt_eval_scaledChebyshevAntideriv hab m x).const_mul (4 / (b - a) ^ 2)

/-- Concrete counterexample to Eq. `(mc5)` (`arXiv:2211.16620v1`, lines 263–270) on
`[a, b] = [0, 1]`, `m = 2`, `x = 1`:
`deriv (fun t ↦ (paperWrongZ 0 1 2).eval t) 1 = 4 ≠ 1 = T̃_2^{(0,1)}(1)`. -/
theorem disproof_eq_mc5_unit_interval :
    deriv (fun t : ℝ ↦ (paperWrongZ 0 1 2).eval t) 1 = 4 ∧
      (scaledChebyshevPoly 0 1 2).eval 1 = 1 ∧
      deriv (fun t : ℝ ↦ (paperWrongZ 0 1 2).eval t) 1 ≠
        (scaledChebyshevPoly 0 1 2).eval 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (paperWrongZ 0 1 2).eval t)
      ((4 / (1 - 0 : ℝ) ^ 2) * (scaledChebyshevPoly 0 1 2).eval 1) 1 :=
    hasDerivAt_paperWrongZ (by norm_num) (le_refl 2) 1
  have hT2 : (scaledChebyshevPoly 0 1 2).eval 1 = 1 := by
    rw [scaledChebyshevPoly_eval]
    change (Polynomial.Chebyshev.T ℝ 2).eval ((2 / (1 - 0 : ℝ)) * (1 - (0 + 1) / 2)) = 1
    rw [Polynomial.Chebyshev.T_two]
    norm_num
  have hderiv : deriv (fun t : ℝ ↦ (paperWrongZ 0 1 2).eval t) 1 = 4 := by
    rw [hd.deriv, hT2]; norm_num
  exact ⟨hderiv, hT2, by rw [hderiv, hT2]; norm_num⟩

end EqMc5

/-! ### Erratum 3: Missing closing edge in Remark 2.1 orientation sum -/

section Remark21

/-- Printed open trapezoid sum `\sum_{j=0}^{m-2} (x_{j+1} - x_j)(y_{j+1} + y_j)` from planar
polygon orientation (`arXiv:2211.16620v1`, lines 307–309), omitting the closing edge `j = m - 1`.
-/
noncomputable def paperOpenTrapezoidSum {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : ℝ :=
  ∑ j ∈ (Finset.range (m - 1)).attach,
    let idx0 : Fin m := ⟨j.1, by have hj := Finset.mem_range.mp j.2; omega⟩
    let idx1 : Fin m := ⟨j.1 + 1, by have hj := Finset.mem_range.mp j.2; omega⟩
    (poly idx1 0 - poly idx0 0) * (poly idx1 1 + poly idx0 1)

theorem paperOpenTrapezoidSum_def {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    paperOpenTrapezoidSum poly =
      ∑ j ∈ (Finset.range (m - 1)).attach,
        let idx0 : Fin m := ⟨j.1, by have hj := Finset.mem_range.mp j.2; omega⟩
        let idx1 : Fin m := ⟨j.1 + 1, by have hj := Finset.mem_range.mp j.2; omega⟩
        (poly idx1 0 - poly idx0 0) * (poly idx1 1 + poly idx0 1) := rfl

/-- Counterexample triangle `((0, 10), (2, 11), (1, 12))` for the open trapezoid sum
(`arXiv:2211.16620v1`, lines 307–309). -/
noncomputable def errataTriangle : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 10], !₂[2, 11], !₂[1, 12]]⟩

theorem errataTriangle_def :
    errataTriangle = ⟨![!₂[0, 10], !₂[2, 11], !₂[1, 12]]⟩ := rfl

@[simp, grind =] theorem errataTriangle_zero : errataTriangle 0 = !₂[0, 10] := rfl
@[simp, grind =] theorem errataTriangle_one : errataTriangle 1 = !₂[2, 11] := rfl
@[simp, grind =] theorem errataTriangle_two : errataTriangle 2 = !₂[1, 12] := rfl

/-- `errataTriangle` has signed area `3 / 2`. -/
theorem signedArea_errataTriangle :
    errataTriangle.signedArea stdPlaneOrientation = 3 / 2 := by
  rw [Polygon.signedArea_three]
  simp only [errataTriangle_zero, errataTriangle_one, errataTriangle_two, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  norm_num

/-- `errataTriangle` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_errataTriangle :
    errataTriangle.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨le_rfl, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  · exact (hki rfl).elim
  · exact (hkr rfl).elim
  · simp only [finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      errataTriangle_zero, errataTriangle_one, errataTriangle_two]
    norm_num
  · simp only [finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      errataTriangle_zero, errataTriangle_one, errataTriangle_two]
    norm_num
  · exact (hki rfl).elim
  · exact (hkr rfl).elim
  · exact (hkr rfl).elim
  · simp only [finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      errataTriangle_zero, errataTriangle_one, errataTriangle_two]
    norm_num
  · exact (hki rfl).elim

/-- `errataTriangle` is a simple planar polygon. -/
theorem isSimple_errataTriangle : errataTriangle.IsSimple ℝ :=
  isStrictlyPosConvex_errataTriangle.isSimple

/-- `errataTriangle` maps under `planeToComplexL2` to a positively oriented (counterclockwise)
simple polygon in `ℂ`. -/
theorem isPositivelyOriented_map_planeToComplexL2_errataTriangle :
    (errataTriangle.map planeToComplexL2).IsPositivelyOriented := by
  refine (isSimple_errataTriangle.map_planeToComplexL2.isPositivelyOriented_iff_im_div_pos_at_lexMin
    (i := 0) (fun k ↦ by
      fin_cases k <;> simp [errataTriangle_zero, errataTriangle_one, errataTriangle_two])).mpr ?_
  have hrot : finRotate 3 0 = 1 ∧ (finRotate 3).symm 0 = 2 :=
    ⟨by decide, (finRotate 3).symm_apply_eq.mpr (by decide)⟩
  simp only [Polygon.inVec_def, Polygon.outVec_def, hrot, Polygon.map_apply,
    Complex.div_im, Complex.normSq_apply, errataTriangle_zero, errataTriangle_one,
    errataTriangle_two]
  norm_num

/-- Yet the printed open trapezoid sum on `errataTriangle` equals `19 > 0`, refuting Remark 2.1. -/
theorem paperOpenTrapezoidSum_errataTriangle :
    paperOpenTrapezoidSum errataTriangle = 19 ∧ 0 < paperOpenTrapezoidSum errataTriangle := by
  rw [paperOpenTrapezoidSum_def]
  have hr : (Finset.range (3 - 1)).attach =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by decide
  rw [hr, Finset.sum_pair (by decide)]
  norm_num [errataTriangle_zero, errataTriangle_one, errataTriangle_two]

/-- Closed trapezoid sum `\sum_{j \in \mathrm{Fin}\,m} (x_{j+1} - x_j)(y_{j+1} + y_j)` including
the closing edge from vertex `m - 1` back to `0` (the repaired form of Remark 2.1). -/
noncomputable def closedTrapezoidSum {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : ℝ :=
  ∑ i : Fin m, (poly (finRotate m i) 0 - poly i 0) * (poly (finRotate m i) 1 + poly i 1)

theorem closedTrapezoidSum_def {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    closedTrapezoidSum poly =
      ∑ i : Fin m, (poly (finRotate m i) 0 - poly i 0) * (poly (finRotate m i) 1 + poly i 1) :=
  rfl

/-- Exact identity relating `closedTrapezoidSum poly` to the planar signed area:
`closedTrapezoidSum poly = -2 * poly.signedArea stdPlaneOrientation`. -/
theorem closedTrapezoidSum_eq_neg_two_mul_signedArea {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    closedTrapezoidSum poly = -2 * poly.signedArea stdPlaneOrientation := by
  rw [closedTrapezoidSum_def, Polygon.signedArea_stdPlaneOrientation_eq_sum_neg_y_dx,
    ← mul_assoc, show (-2 : ℝ) * 2⁻¹ = -1 by norm_num, neg_one_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Repaired Remark 2.1 orientation criterion: for any nonempty simple polygon in `ℝ²`, the closed
trapezoid sum is negative if and only if the polygon is positively (counterclockwise) oriented. -/
theorem closedTrapezoidSum_lt_zero_iff_isPositivelyOriented {m : ℕ} [NeZero m]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m} (hS : poly.IsSimple ℝ) :
    closedTrapezoidSum poly < 0 ↔ (poly.map planeToComplexL2).IsPositivelyOriented := by
  rw [closedTrapezoidSum_eq_neg_two_mul_signedArea]
  constructor
  · intro hneg
    by_contra hnot
    have hrev : (poly.map planeToComplexL2).reverse.IsPositivelyOriented :=
      (hS.map_planeToComplexL2.isPositivelyOriented_or_reverse).resolve_left hnot
    have hrev' : (poly.reverse.map planeToComplexL2).IsPositivelyOriented := by
      have heq : poly.reverse.map planeToComplexL2 = (poly.map planeToComplexL2).reverse := by
        ext i; simp
      rwa [heq]
    have hpos_rev := hS.reverse.signedArea_pos_of_isPositivelyOriented hrev'
    rw [Polygon.signedArea_reverse] at hpos_rev
    linarith
  · intro hpos
    linarith [hS.signedArea_pos_of_isPositivelyOriented hpos]

/-- On `errataTriangle`, the repaired closed trapezoid sum equals `-3 < 0`. -/
theorem closedTrapezoidSum_errataTriangle :
    closedTrapezoidSum errataTriangle = -3 ∧ closedTrapezoidSum errataTriangle < 0 := by
  rw [closedTrapezoidSum_eq_neg_two_mul_signedArea, signedArea_errataTriangle]
  norm_num

end Remark21

end Papers.arxiv_2211_16620

end
