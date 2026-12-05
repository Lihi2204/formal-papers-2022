module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09764.ConicCenters
public import Papers.arxiv_2211_09764.QuadGeometry

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Minthorn's Quadrilateral Theorem on the Normalized Quadrilateral

Formalizes the normalized Minthorn quadrilateral theorem of `arXiv:2211.09764v1` on the standard
angle quadrilateral `stdQuad p` with vertices $(0,0), (1,0), p, (0,1)$ under standard Lean axioms:

* The nine-point quadratic polynomial `ninePointPoly` and nine-point conic `ninePointConic`.
* Membership of all nine characteristic points (four side midpoints, two diagonal midpoints, two
  hidden vertices, and the diagonal intersection) in `ninePointConic p`.
* Classification of `ninePointConic p` as an ellipse or hyperbola with unique center at the
  arithmetic mean $\frac{1}{4}((0,0) + (1,0) + p + (0,1))$, hyperbolicity equivalence with
  `VerticesInConvexPosition (stdQuad p)` (and with `IsStrictlyConvexQuad (stdQuad p)` under
  simplicity).
* Necessity (`mem_ninePointConic_of_isConic_passesThroughQuad`): any center of a conic passing
  through `stdQuad p` lies on `ninePointConic p`.
* Sufficiency (`exists_conic_passesThroughQuad_unique_isCenter`): every point of
  `ninePointConic p` is the unique center of some conic passing through `stdQuad p`.
* Assembled theorems `theorem_2_square` (simple case) and `theorem_2_square_of_convexPosition`
  (general case without `IsSimple`).

## Main declarations

* `Papers.arxiv_2211_09764.ninePointPoly`, `Papers.arxiv_2211_09764.ninePointConic`.
* `Papers.arxiv_2211_09764.ninePointConic_isEllipse_or_isHyperbola`,
  `Papers.arxiv_2211_09764.ninePointConic_isCenter`,
  `Papers.arxiv_2211_09764.ninePointConic_isHyperbola_iff_verticesInConvexPosition`,
  `Papers.arxiv_2211_09764.ninePointConic_isHyperbola_iff_isStrictlyConvexQuad`.
* `Papers.arxiv_2211_09764.mem_ninePointConic_of_isConic_passesThroughQuad`,
  `Papers.arxiv_2211_09764.exists_conic_passesThroughQuad_unique_isCenter`,
  `Papers.arxiv_2211_09764.ninePointConic_eq_of_center_iff`.
* `Papers.arxiv_2211_09764.theorem_2_square_of_convexPosition`,
  `Papers.arxiv_2211_09764.theorem_2_square`.

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{eq:thm_2_square Gamma}`: `ninePointPoly`, `ninePointConic`.
* `\label{thm:theorem 2 square}`: `theorem_2_square`, `theorem_2_square_of_convexPosition`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the paper-level errata note.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace EuclideanGeometry Affine Matrix

namespace Papers.arxiv_2211_09764

/-! ### Private Coordinate and Matrix Helpers -/

private lemma vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma finRotate4_0 : finRotate 4 0 = 1 := by decide
private lemma finRotate4_1 : finRotate 4 1 = 2 := by decide
private lemma finRotate4_2 : finRotate 4 2 = 3 := by decide
private lemma finRotate4_3 : finRotate 4 3 = 0 := by decide

private lemma symm_two_by_two (a b c : ℝ) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma symm_entry {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) : A 1 0 = A 0 1 := by
  have h := congr_fun (congr_fun hA 0) 1
  simpa [Matrix.transpose_apply] using h

private lemma toEuclideanLin_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (A.toEuclideanLin x) 0 = A 0 0 * x 0 + A 0 1 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (A.toEuclideanLin x) 1 = A 1 0 * x 0 + A 1 1 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma det_hessian_eq_four_mul {A : Matrix (Fin 2) (Fin 2) ℝ} :
    ((2 : ℝ) • A).det = 4 * A.det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  ring

private lemma stdQuad_ineqs {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧ p 0 ≠ 1 ∧ p 1 ≠ 1 ∧ p 0 + p 1 ≠ 0 := by
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, hp01⟩
  have h1 : p 0 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl h))
  have h2 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  have h3 : p 0 + p 1 ≠ 0 := fun h ↦ hnd ((hasParallelDiagonals_stdQuad_iff hnc).mpr h)
  exact ⟨hp0, hp1, hp01, h1, h2, h3⟩

/-! ### Nine-Point Polynomial and Nine-Point Conic -/

/-- The nine-point quadratic polynomial $\Gamma(x)$ associated to the normalized quadrilateral
`stdQuad p`. -/
noncomputable def ninePointPoly (p x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 1 * (1 - p 1) * x 0 * (x 0 - 1 / 2) +
    p 0 * (1 - p 0) * x 1 * (x 1 - 1 / 2) +
    2 * p 0 * p 1 * (x 0 - 1 / 2) * (x 1 - 1 / 2)

/-- Definitional expansion of `ninePointPoly`. -/
theorem ninePointPoly_def :
    ninePointPoly = fun p x : EuclideanSpace ℝ (Fin 2) ↦
      p 1 * (1 - p 1) * x 0 * (x 0 - 1 / 2) +
        p 0 * (1 - p 0) * x 1 * (x 1 - 1 / 2) +
        2 * p 0 * p 1 * (x 0 - 1 / 2) * (x 1 - 1 / 2) := by rfl

/-- Coordinate evaluation formula for `ninePointPoly`. -/
@[simp] theorem ninePointPoly_apply (p x : EuclideanSpace ℝ (Fin 2)) :
    ninePointPoly p x =
      p 1 * (1 - p 1) * x 0 * (x 0 - 1 / 2) +
        p 0 * (1 - p 0) * x 1 * (x 1 - 1 / 2) +
        2 * p 0 * p 1 * (x 0 - 1 / 2) * (x 1 - 1 / 2) := by rfl

/-- The nine-point conic $\{x \in \mathbb{R}^2 : \Gamma(x) = 0\}$ associated to `stdQuad p`. -/
def ninePointConic (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ninePointPoly p x = 0}

/-- Definitional expansion of `ninePointConic`. -/
theorem ninePointConic_def (p : EuclideanSpace ℝ (Fin 2)) :
    ninePointConic p = {x : EuclideanSpace ℝ (Fin 2) | ninePointPoly p x = 0} := by rfl

/-- Membership characterization for `ninePointConic`. -/
@[simp] theorem mem_ninePointConic_iff {p x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ninePointConic p ↔ ninePointPoly p x = 0 := by exact Iff.rfl

/-- Symmetry of `ninePointPoly` under swapping the coordinates of `p` and `x`. -/
theorem ninePointPoly_coordSwap (p x : EuclideanSpace ℝ (Fin 2)) :
    ninePointPoly !₂[p 1, p 0] (coordSwapEquiv x) = ninePointPoly p x := by
  rw [ninePointPoly_apply, ninePointPoly_apply]
  simp only [coordSwapEquiv_apply_zero, coordSwapEquiv_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Membership equivalence for `ninePointConic` under `coordSwapEquiv`. -/
theorem mem_ninePointConic_coordSwap_iff (p x : EuclideanSpace ℝ (Fin 2)) :
    coordSwapEquiv x ∈ ninePointConic !₂[p 1, p 0] ↔ x ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, mem_ninePointConic_iff, ninePointPoly_coordSwap]

/-! ### Membership of the Nine Characteristic Points -/

/-- The midpoint `(1/2, 0)` of side `0` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_sideMid0 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[(1 / 2 : ℝ), 0] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The midpoint `((1 + p₀)/2, p₁/2)` of side `1` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_sideMid1 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[(1 + p 0) / 2, p 1 / 2] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The midpoint `(p₀/2, (1 + p₁)/2)` of side `2` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_sideMid2 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[p 0 / 2, (1 + p 1) / 2] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The midpoint `(0, 1/2)` of side `3` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_sideMid3 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[(0 : ℝ), 1 / 2] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The midpoint `(1/2, 1/2)` of diagonal `(1,0)`–`(0,1)` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_diagMid13 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[(1 / 2 : ℝ), 1 / 2] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The midpoint `(p₀/2, p₁/2)` of diagonal `(0,0)`–`p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_diagMid02 (p : EuclideanSpace ℝ (Fin 2)) :
    !₂[p 0 / 2, p 1 / 2] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The first hidden vertex `(p₀/(1 - p₁), 0)` of `stdQuad p` lies on `ninePointConic p`
whenever $p_1 \ne 1$. -/
theorem mem_ninePointConic_hidden02_coord {p : EuclideanSpace ℝ (Fin 2)} (hp1 : p 1 ≠ 1) :
    !₂[p 0 / (1 - p 1), 0] ∈ ninePointConic p := by
  have h1p1 : 1 - p 1 ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [h1p1]; ring

/-- The second hidden vertex `(0, p₁/(1 - p₀))` of `stdQuad p` lies on `ninePointConic p`
whenever $p_0 \ne 1$. -/
theorem mem_ninePointConic_hidden13_coord {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 1) :
    !₂[0, p 1 / (1 - p 0)] ∈ ninePointConic p := by
  have h1p0 : 1 - p 0 ≠ 0 := sub_ne_zero.mpr hp0.symm
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [h1p0]; ring

/-- The diagonal intersection `(p₀/(p₀ + p₁), p₁/(p₀ + p₁))` of `stdQuad p` lies on
`ninePointConic p` whenever $p_0 + p_1 \ne 0$. -/
theorem mem_ninePointConic_diagInter_coord {p : EuclideanSpace ℝ (Fin 2)} (hsum : p 0 + p 1 ≠ 0) :
    !₂[p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsum]; ring

/-- Every side midpoint of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_sideMidpoint (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    midpoint ℝ (stdQuad p i) (stdQuad p (finRotate 4 i)) ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    · simp only [finRotate4_0, finRotate4_1, finRotate4_2, finRotate4_3,
        stdQuad_zero, stdQuad_one, stdQuad_two, stdQuad_three,
        midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- The midpoint of diagonal `0`–`2` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_diagMidpoint02 (p : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (stdQuad p 0) (stdQuad p 2) ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [stdQuad_zero, stdQuad_two, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The midpoint of diagonal `1`–`3` of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_diagMidpoint13 (p : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (stdQuad p 1) (stdQuad p 3) ∈ ninePointConic p := by
  rw [mem_ninePointConic_iff, ninePointPoly_apply]
  simp only [stdQuad_one, stdQuad_three, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The first hidden vertex of a non-trapezoid `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_of_isHiddenVertex02 {p h02 : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hh : IsHiddenVertex02 (stdQuad p) h02) :
    h02 ∈ ninePointConic p := by
  have hnt : ¬ IsTrapezoid (stdQuad p) := (isHiddenVertex02_iff.mp hh).1
  have hp1 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  rw [(isHiddenVertex02_stdQuad_iff hnc hnt h02).mp hh]
  exact mem_ninePointConic_hidden02_coord hp1

/-- The second hidden vertex of a non-trapezoid `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_of_isHiddenVertex13 {p h13 : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hh : IsHiddenVertex13 (stdQuad p) h13) :
    h13 ∈ ninePointConic p := by
  have hnt : ¬ IsTrapezoid (stdQuad p) := (isHiddenVertex13_iff.mp hh).1
  have hp0 : p 0 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl h))
  rw [(isHiddenVertex13_stdQuad_iff hnc hnt h13).mp hh]
  exact mem_ninePointConic_hidden13_coord hp0

/-- The diagonal intersection of `stdQuad p` lies on `ninePointConic p`. -/
theorem mem_ninePointConic_of_diagInter {p d : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnd : ¬ HasParallelDiagonals (stdQuad p))
    (hd02 : d ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (hd13 : d ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2)))) :
    d ∈ ninePointConic p := by
  have hsum : p 0 + p 1 ≠ 0 := fun h ↦ hnd ((hasParallelDiagonals_stdQuad_iff hnc).mpr h)
  rw [(diagInter_stdQuad_iff hnc hnd d).mp ⟨hd02, hd13⟩]
  exact mem_ninePointConic_diagInter_coord hsum

/-! ### Center, Type Classification, and Convexity Equivalence -/

private noncomputable def ninePointMatrix (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![p 1 * (1 - p 1), p 0 * p 1; p 0 * p 1, p 0 * (1 - p 0)]

private noncomputable def ninePointVec (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-(1 / 2 : ℝ) * p 1 * (1 - p 1) - p 0 * p 1, -(1 / 2 : ℝ) * p 0 * (1 - p 0) - p 0 * p 1]

private lemma ninePointMatrix_isSymm (p : EuclideanSpace ℝ (Fin 2)) :
    (ninePointMatrix p).IsSymm :=
  symm_two_by_two _ _ _

private lemma ninePointMatrix_det (p : EuclideanSpace ℝ (Fin 2)) :
    (ninePointMatrix p).det = -(p 0 * p 1 * (p 0 + p 1 - 1)) := by
  rw [Matrix.det_fin_two]
  simp only [ninePointMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma ninePointPoly_eq_quadEval (p x : EuclideanSpace ℝ (Fin 2)) :
    ninePointPoly p x =
      quadEval (ninePointMatrix p) (ninePointVec p) ((1 / 2 : ℝ) * p 0 * p 1) x := by
  rw [ninePointPoly_apply, quadEval_apply]
  simp only [ninePointMatrix, ninePointVec, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma ninePointConic_eq_quadEval (p : EuclideanSpace ℝ (Fin 2)) :
    ninePointConic p =
      {x | quadEval (ninePointMatrix p) (ninePointVec p) ((1 / 2 : ℝ) * p 0 * p 1) x = 0} := by
  ext x
  rw [mem_ninePointConic_iff, Set.mem_ofPred_eq, ninePointPoly_eq_quadEval]

private lemma ninePointPoly_center_eval (p : EuclideanSpace ℝ (Fin 2)) :
    ninePointPoly p !₂[(1 + p 0) / 4, (1 + p 1) / 4] =
      -(1 / 16 : ℝ) * (p 0 - 1) * (p 1 - 1) * (p 0 + p 1) := by
  rw [ninePointPoly_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma ninePoint_gradient_center (p : EuclideanSpace ℝ (Fin 2)) :
    gradient (quadEval (ninePointMatrix p) (ninePointVec p) ((1 / 2 : ℝ) * p 0 * p 1))
      !₂[(1 + p 0) / 4, (1 + p 1) / 4] = 0 := by
  rw [gradient_quadEval (ninePointMatrix_isSymm p)]
  apply vec2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      toEuclideanLin_apply_zero, ninePointMatrix, ninePointVec, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      toEuclideanLin_apply_one, ninePointMatrix, ninePointVec, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The arithmetic mean of the four vertices of `stdQuad p` is $((1 + p_0)/4, (1 + p_1)/4)$. -/
theorem ninePointConic_stdQuad_mean_eq (p : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4 : ℝ) • (stdQuad p 0 + stdQuad p 1 + stdQuad p 2 + stdQuad p 3) =
      !₂[(1 + p 0) / 4, (1 + p 1) / 4] := by
  apply vec2_ext <;>
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, stdQuad_zero, stdQuad_one,
        stdQuad_two, stdQuad_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- Under `NoThreeCollinear (stdQuad p)`, `((1 + p₀)/4, (1 + p₁)/4)` is the unique center of
`ninePointConic p`. -/
theorem ninePointConic_isCenter {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) :
    IsCenter (ninePointConic p) !₂[(1 + p 0) / 4, (1 + p 1) / 4] ∧
      ∀ c', IsCenter (ninePointConic p) c' → c' = !₂[(1 + p 0) / 4, (1 + p 1) / 4] := by
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, hp01⟩
  have hdet : (ninePointMatrix p).det ≠ 0 := by
    rw [ninePointMatrix_det, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hp0 hp1) (sub_ne_zero.mpr hp01)
  have hdet2 : ((2 : ℝ) • ninePointMatrix p).det ≠ 0 := by
    rw [det_hessian_eq_four_mul]
    exact mul_ne_zero (by norm_num) hdet
  have hne : (ninePointConic p).Nonempty := ⟨!₂[1 / 2, 0], mem_ninePointConic_sideMid0 p⟩
  have hH := ninePointConic_eq_quadEval p
  have hA0 : ninePointMatrix p ≠ 0 := fun h0 ↦ hdet (by rw [h0, Matrix.det_zero])
  have hc : IsCenter (ninePointConic p) !₂[(1 + p 0) / 4, (1 + p 1) / 4] :=
    (isCenter_iff_gradient_eq_zero hne (ninePointMatrix_isSymm p) hA0 hH _).mpr
      (ninePoint_gradient_center p)
  obtain ⟨c₀, _, huniq⟩ := existsUnique_isCenter_of_det_hessian_ne_zero
    hne (ninePointMatrix_isSymm p) hdet2 hH
  exact ⟨hc, fun c' hc' ↦ (huniq c' hc').trans (huniq _ hc).symm⟩

/-- Under non-collinearity, non-trapezoid, and non-parallel-diagonals assumptions,
`ninePointConic p` is an ellipse or a hyperbola, and its type is determined by the sign of
$p_0 p_1 (p_0 + p_1 - 1)$. -/
theorem ninePointConic_isEllipse_or_isHyperbola {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    (IsEllipse (ninePointConic p) ∨ IsHyperbola (ninePointConic p)) ∧
      (IsHyperbola (ninePointConic p) ↔ 0 < p 0 * p 1 * (p 0 + p 1 - 1)) ∧
      (IsEllipse (ninePointConic p) ↔ p 0 * p 1 * (p 0 + p 1 - 1) < 0) := by
  rcases stdQuad_ineqs hnc hnt hnd with ⟨hp0, hp1, hp01, hp0_ne1, hp1_ne1, hsum⟩
  have hdet : (ninePointMatrix p).det ≠ 0 := by
    rw [ninePointMatrix_det, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hp0 hp1) (sub_ne_zero.mpr hp01)
  have hne : (ninePointConic p).Nonempty := ⟨!₂[1 / 2, 0], mem_ninePointConic_sideMid0 p⟩
  have hH := ninePointConic_eq_quadEval p
  have hfc : quadEval (ninePointMatrix p) (ninePointVec p) ((1 / 2 : ℝ) * p 0 * p 1)
      !₂[(1 + p 0) / 4, (1 + p 1) / 4] ≠ 0 := by
    rw [← ninePointPoly_eq_quadEval, ninePointPoly_center_eval]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp0_ne1))
      (sub_ne_zero.mpr hp1_ne1)) hsum
  obtain ⟨hcls, hhyp, hell⟩ := isEllipse_or_isHyperbola_of_quadEval hne (ninePointMatrix_isSymm p)
    hdet hH (ninePoint_gradient_center p) hfc
  rw [ninePointMatrix_det, neg_lt_zero] at hhyp
  rw [ninePointMatrix_det, neg_pos] at hell
  exact ⟨hcls, hhyp, hell⟩

/-- `ninePointConic p` is a hyperbola if and only if the four vertices of `stdQuad p` are in
convex position (without requiring `IsSimple`). -/
theorem ninePointConic_isHyperbola_iff_verticesInConvexPosition {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    IsHyperbola (ninePointConic p) ↔ VerticesInConvexPosition (stdQuad p) :=
  (ninePointConic_isEllipse_or_isHyperbola hnc hnt hnd).2.1.trans
    (verticesInConvexPosition_stdQuad_iff hnc).symm

/-- For a simple quadrilateral `stdQuad p`, `ninePointConic p` is a hyperbola if and only if
`stdQuad p` is strictly convex. -/
theorem ninePointConic_isHyperbola_iff_isStrictlyConvexQuad {p : EuclideanSpace ℝ (Fin 2)}
    (hsimp : (stdQuad p).IsSimple ℝ) (hnc : NoThreeCollinear (stdQuad p))
    (hnt : ¬ IsTrapezoid (stdQuad p)) (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    IsHyperbola (ninePointConic p) ↔ IsStrictlyConvexQuad (stdQuad p) :=
  (ninePointConic_isEllipse_or_isHyperbola hnc hnt hnd).2.1.trans
    (isStrictlyConvexQuad_stdQuad_iff_pos_of_isSimple hsimp hnc).symm

/-- For a simple quadrilateral `stdQuad p`, `ninePointConic p` is an ellipse if and only if
`stdQuad p` is not strictly convex. -/
theorem ninePointConic_isEllipse_iff_not_isStrictlyConvexQuad {p : EuclideanSpace ℝ (Fin 2)}
    (hsimp : (stdQuad p).IsSimple ℝ) (hnc : NoThreeCollinear (stdQuad p))
    (hnt : ¬ IsTrapezoid (stdQuad p)) (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    IsEllipse (ninePointConic p) ↔ ¬ IsStrictlyConvexQuad (stdQuad p) := by
  have hcls := (ninePointConic_isEllipse_or_isHyperbola hnc hnt hnd).1
  have hhyp := ninePointConic_isHyperbola_iff_isStrictlyConvexQuad hsimp hnc hnt hnd
  constructor
  · intro hE hsc
    exact isEllipse_not_isHyperbola hE (hhyp.mpr hsc)
  · intro hnsc
    rcases hcls with hE | hH
    · exact hE
    · exact absurd (hhyp.mp hH) hnsc

/-! ### Every Center of a Passing Conic Lies on `ninePointConic p` -/

/-- If $c$ is a center of any conic $K$ passing through the four vertices of `stdQuad p`, then
$c \in \text{ninePointConic } p$. No nonsingularity assumption on $K$ is needed. -/
theorem mem_ninePointConic_of_isConic_passesThroughQuad {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    {K : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)}
    (hK : IsConic K) (hpass : PassesThroughQuad (stdQuad p) K) (hc : IsCenter K c) :
    c ∈ ninePointConic p := by
  rcases isConic_iff.mp hK with ⟨hne, A, v, s, hA, hA0, rfl⟩
  rw [passesThroughQuad_iff] at hpass
  have hp0 : p 0 ≠ 0 := (noThreeCollinear_stdQuad_iff p).mp hnc |>.1
  have hp1 : p 1 ≠ 0 := (noThreeCollinear_stdQuad_iff p).mp hnc |>.2.1
  have hp0_ne1 : p 0 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl h))
  have hp1_ne1 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  have h10 : A 1 0 = A 0 1 := symm_entry hA
  have hq0 : quadEval A v s !₂[0, 0] = 0 := by simpa [stdQuad_zero] using hpass 0
  have hq1 : quadEval A v s !₂[1, 0] = 0 := by simpa [stdQuad_one] using hpass 1
  have hq2 : quadEval A v s p = 0 := by simpa [stdQuad_two] using hpass 2
  have hq3 : quadEval A v s !₂[0, 1] = 0 := by simpa [stdQuad_three] using hpass 3
  rw [quadEval_apply] at hq0 hq1 hq2 hq3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hq1 hq3
  have hs : s = 0 := by linarith
  have hA00 : A 0 0 = -v 0 := by linarith
  have hA11 : A 1 1 = -v 1 := by linarith
  have hfp : v 0 * p 0 * (1 - p 0) + v 1 * p 1 * (1 - p 1) + 2 * A 0 1 * p 0 * p 1 = 0 := by
    rw [hs, hA00, hA11, h10] at hq2
    linarith
  have hgrad : gradient (quadEval A v s) c = 0 :=
    (isCenter_iff_gradient_eq_zero hne hA hA0 rfl c).mp hc
  rw [gradient_quadEval hA] at hgrad
  have hg0 : v 0 * (c 0 - 1 / 2) = A 0 1 * c 1 := by
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hgrad
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      toEuclideanLin_apply_zero, hA00] at h0
    linarith
  have hg1 : v 1 * (c 1 - 1 / 2) = A 0 1 * c 0 := by
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hgrad
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      toEuclideanLin_apply_one, h10, hA11] at h1
    linarith
  rw [mem_ninePointConic_iff]
  by_cases hα : A 0 1 = 0
  · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hA0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hA00, hA11, h10, hα, h.1, h.2]
    rw [hα, mul_zero, zero_mul, zero_mul, add_zero] at hfp
    have hp0_fac : p 0 * (1 - p 0) ≠ 0 := mul_ne_zero hp0 (sub_ne_zero.mpr hp0_ne1.symm)
    have hp1_fac : p 1 * (1 - p 1) ≠ 0 := mul_ne_zero hp1 (sub_ne_zero.mpr hp1_ne1.symm)
    have hv0 : v 0 ≠ 0 := by
      intro hv0z
      rw [hv0z, zero_mul, zero_mul, zero_add] at hfp
      have hv1z : v 1 = 0 := (mul_eq_zero.mp (by linear_combination hfp)).resolve_right hp1_fac
      rcases hv_ne with h | h <;> contradiction
    have hv1 : v 1 ≠ 0 := by
      intro hv1z
      rw [hv1z, zero_mul, zero_mul, add_zero] at hfp
      have hv0z : v 0 = 0 := (mul_eq_zero.mp (by linear_combination hfp)).resolve_right hp0_fac
      rcases hv_ne with h | h <;> contradiction
    rw [hα, zero_mul] at hg0 hg1
    have hc0 : c 0 = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp hg0).resolve_left hv0)
    have hc1 : c 1 = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp hg1).resolve_left hv1)
    rw [ninePointPoly_apply, hc0, hc1]
    ring
  · have hmul : A 0 1 * ninePointPoly p c = 0 := by
      rw [ninePointPoly_apply]
      calc A 0 1 * (p 1 * (1 - p 1) * c 0 * (c 0 - 1 / 2) +
            p 0 * (1 - p 0) * c 1 * (c 1 - 1 / 2) +
            2 * p 0 * p 1 * (c 0 - 1 / 2) * (c 1 - 1 / 2))
          = p 1 * (1 - p 1) * (A 0 1 * c 0) * (c 0 - 1 / 2) +
              p 0 * (1 - p 0) * (A 0 1 * c 1) * (c 1 - 1 / 2) +
              2 * A 0 1 * p 0 * p 1 * (c 0 - 1 / 2) * (c 1 - 1 / 2) := by ring
        _ = (c 0 - 1 / 2) * (c 1 - 1 / 2) *
              (v 0 * p 0 * (1 - p 0) + v 1 * p 1 * (1 - p 1) + 2 * A 0 1 * p 0 * p 1) := by
            rw [← hg0, ← hg1]; ring
        _ = 0 := by rw [hfp, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hα

/-! ### Every Point of `ninePointConic p` is a Unique Center -/

private lemma conic_of_quadEval_unique_isCenter
    {A : Matrix (Fin 2) (Fin 2) ℝ} {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    {p d : EuclideanSpace ℝ (Fin 2)} (hA : A.IsSymm) (hdet : ((2 : ℝ) • A).det ≠ 0)
    (h0 : quadEval A v s !₂[0, 0] = 0) (h1 : quadEval A v s !₂[1, 0] = 0)
    (h2 : quadEval A v s p = 0) (h3 : quadEval A v s !₂[0, 1] = 0)
    (hg0 : 2 * (A 0 0 * d 0 + A 0 1 * d 1) + v 0 = 0)
    (hg1 : 2 * (A 1 0 * d 0 + A 1 1 * d 1) + v 1 = 0) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K d ∧ ∀ c', IsCenter K c' → c' = d := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | quadEval A v s x = 0}
  have hpass : ∀ i : Fin 4, quadEval A v s (stdQuad p i) = 0 := by
    intro i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · simpa [stdQuad_zero] using h0
    · simpa [stdQuad_one] using h1
    · simpa [stdQuad_two] using h2
    · simpa [stdQuad_three] using h3
  have hgrad : gradient (quadEval A v s) d = 0 := by
    rw [gradient_quadEval hA]
    apply vec2_ext
    · simpa [toEuclideanLin_apply_zero] using hg0
    · simpa [toEuclideanLin_apply_one] using hg1
  have hne : K.Nonempty := ⟨stdQuad p 0, hpass 0⟩
  have hA0 : A ≠ 0 := fun h0' ↦ hdet (by rw [h0', smul_zero, Matrix.det_zero])
  have hK : IsConic K := isConic_iff.mpr ⟨hne, A, v, s, hA, hA0, rfl⟩
  have hp : PassesThroughQuad (stdQuad p) K := passesThroughQuad_iff.mpr hpass
  have hc : IsCenter K d := (isCenter_iff_gradient_eq_zero hne hA hA0 rfl d).mpr hgrad
  obtain ⟨c₀, _, huniq⟩ := existsUnique_isCenter_of_det_hessian_ne_zero hne hA hdet rfl
  exact ⟨K, hK, hp, hc, fun c' hc' ↦ (huniq c' hc').trans (huniq d hc).symm⟩

private lemma conic_coordSwap
    {p d : EuclideanSpace ℝ (Fin 2)}
    (hex : ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad !₂[p 1, p 0]) K ∧
        IsCenter K (coordSwapEquiv d) ∧ ∀ c', IsCenter K c' → c' = coordSwapEquiv d) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K d ∧ ∀ c', IsCenter K c' → c' = d := by
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 2), coordSwapEquiv (coordSwapEquiv x) = x := fun x ↦ by
    have h := coordSwapEquiv.apply_symm_apply x
    simpa [coordSwapEquiv_symm] using h
  rcases hex with ⟨K, hK, hpass, hc, huniq⟩
  refine ⟨coordSwapEquiv '' K, (isConic_image_affineEquiv_iff coordSwapEquiv K).mpr hK, ?_, ?_, ?_⟩
  · rw [passesThroughQuad_iff] at hpass ⊢
    intro i
    have hmem : coordSwapEquiv (stdQuad p i) ∈ K := by
      rcases fin4_eq i with rfl | rfl | rfl | rfl
      · simpa [stdQuad_zero, coordSwapEquiv_apply] using hpass 0
      · simpa [stdQuad_one, coordSwapEquiv_apply] using hpass 3
      · simpa [stdQuad_two, coordSwapEquiv_apply] using hpass 2
      · simpa [stdQuad_three, coordSwapEquiv_apply] using hpass 1
    exact ⟨coordSwapEquiv (stdQuad p i), hmem, hinv _⟩
  · rw [← hinv d]
    exact (isCenter_image_affineEquiv_iff coordSwapEquiv K (coordSwapEquiv d)).mpr hc
  · intro c' hc'
    have hc'_swap : IsCenter (coordSwapEquiv '' K) (coordSwapEquiv (coordSwapEquiv c')) := by
      simpa [hinv] using hc'
    have hcc := (isCenter_image_affineEquiv_iff coordSwapEquiv K (coordSwapEquiv c')).mp hc'_swap
    exact coordSwapEquiv.injective (huniq (coordSwapEquiv c') hcc)

private lemma conic_of_symm_zero_unique_isCenter
    (a b c v₀ v₁ : ℝ) {p d : EuclideanSpace ℝ (Fin 2)}
    (hdet : ((2 : ℝ) • (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (h1 : a + v₀ = 0)
    (h2 : a * p 0 ^ 2 + 2 * b * p 0 * p 1 + c * p 1 ^ 2 + v₀ * p 0 + v₁ * p 1 = 0)
    (h3 : c + v₁ = 0)
    (hg0 : 2 * (a * d 0 + b * d 1) + v₀ = 0)
    (hg1 : 2 * (b * d 0 + c * d 1) + v₁ = 0) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K d ∧ ∀ c', IsCenter K c' → c' = d := by
  refine conic_of_quadEval_unique_isCenter (A := !![a, b; b, c]) (v := !₂[v₀, v₁]) (s := 0)
    (symm_two_by_two a b c) hdet ?_ ?_ ?_ ?_ ?_ ?_
  · rw [quadEval_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [quadEval_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination h1
  · rw [quadEval_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination h2
  · rw [quadEval_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination h3
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact hg0
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact hg1

private lemma exists_conic_generic {p d : EuclideanSpace ℝ (Fin 2)}
    (hd : d ∈ ninePointConic p)
    (hd0h : d 0 ≠ 1 / 2) (hd1h : d 1 ≠ 1 / 2) (hd01h : d 0 + d 1 ≠ 1 / 2) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K d ∧ ∀ c', IsCenter K c' → c' = d := by
  let a := -d 1 * (d 1 - 1 / 2)
  let b := (d 0 - 1 / 2) * (d 1 - 1 / 2)
  let c := -d 0 * (d 0 - 1 / 2)
  have hdet2 : ((2 : ℝ) • (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    have hdet_eq : ((2 : ℝ) • (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ)).det =
        2 * (d 0 - 1 / 2) * (d 1 - 1 / 2) * (d 0 + d 1 - 1 / 2) := by
      rw [det_hessian_eq_four_mul, Matrix.det_fin_two]
      simp only [a, b, c, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd0h))
      (sub_ne_zero.mpr hd1h)) (sub_ne_zero.mpr hd01h)
  have hp : ninePointPoly p d = 0 := mem_ninePointConic_iff.mp hd
  rw [ninePointPoly_apply] at hp
  exact conic_of_symm_zero_unique_isCenter a b c (-a) (-c) hdet2 (by ring)
    (by simp only [a, b, c]; linear_combination hp) (by ring)
    (by simp only [a, b]; ring) (by simp only [b, c]; ring)

private lemma exists_conic_center_half_half {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K !₂[(1 / 2 : ℝ), 1 / 2] ∧
        ∀ c', IsCenter K c' → c' = !₂[(1 / 2 : ℝ), 1 / 2] := by
  rcases (noThreeCollinear_stdQuad_iff p).mp hnc with ⟨hp0, hp1, _⟩
  have hp0_ne1 : p 0 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inl h))
  have hp1_ne1 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  let μ : ℝ := (p 1 - 1 / 2) ^ 2 - (p 0 - 1 / 2) ^ 2
  let ν : ℝ := (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 2
  have hdet2 : ((2 : ℝ) • (!![(μ + ν) / 2, 0; 0, (μ - ν) / 2] :
      Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    have hdet_eq : ((2 : ℝ) • (!![(μ + ν) / 2, 0; 0, (μ - ν) / 2] :
        Matrix (Fin 2) (Fin 2) ℝ)).det = -4 * p 0 * p 1 * (p 0 - 1) * (p 1 - 1) := by
      rw [det_hessian_eq_four_mul, Matrix.det_fin_two]
      simp only [μ, ν, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0) hp1)
      (sub_ne_zero.mpr hp0_ne1)) (sub_ne_zero.mpr hp1_ne1)
  exact conic_of_symm_zero_unique_isCenter ((μ + ν) / 2) 0 ((μ - ν) / 2)
    (-(μ + ν) / 2) (-(μ - ν) / 2) hdet2 (by ring) (by simp only [μ, ν]; ring) (by ring)
    (by simp; ring) (by simp; ring)

private lemma exists_conic_center_zero_half {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K !₂[(0 : ℝ), 1 / 2] ∧ ∀ c', IsCenter K c' → c' = !₂[(0 : ℝ), 1 / 2] := by
  rcases stdQuad_ineqs hnc hnt hnd with ⟨_, hp1, hp01, _, hp1_ne1, hsum⟩
  let a := p 1 * (1 - p 1)
  let c := p 0 * (p 0 + 2 * p 1 - 1)
  have hdet2 : ((2 : ℝ) • (!![a, a; a, c] : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    have hdet_eq : ((2 : ℝ) • (!![a, a; a, c] : Matrix (Fin 2) (Fin 2) ℝ)).det =
        4 * p 1 * (1 - p 1) * (p 0 + p 1) * (p 0 + p 1 - 1) := by
      rw [det_hessian_eq_four_mul, Matrix.det_fin_two]
      simp only [a, c, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp1)
      (sub_ne_zero.mpr hp1_ne1.symm)) hsum) (sub_ne_zero.mpr hp01)
  exact conic_of_symm_zero_unique_isCenter a a c (-a) (-c) hdet2 (by ring)
    (by simp only [a, c]; ring) (by ring) (by simp; ring) (by simp; ring)

private lemma exists_conic_center_hidden02 {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K !₂[p 0 / (1 - p 1), 0] ∧
        ∀ c', IsCenter K c' → c' = !₂[p 0 / (1 - p 1), 0] := by
  have hp1_ne1 : p 1 ≠ 1 := fun h ↦ hnt ((isTrapezoid_stdQuad_iff hnc).mpr (.inr h))
  have h1p1 : 1 - p 1 ≠ 0 := sub_ne_zero.mpr hp1_ne1.symm
  have hdet2 : ((2 : ℝ) • (!![0, -(1 - p 1) / 2; -(1 - p 1) / 2, -p 0] :
      Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    have hdet_eq : ((2 : ℝ) • (!![0, -(1 - p 1) / 2; -(1 - p 1) / 2, -p 0] :
        Matrix (Fin 2) (Fin 2) ℝ)).det = -((1 - p 1) ^ 2) := by
      rw [det_hessian_eq_four_mul, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hdet_eq, neg_ne_zero]; exact pow_ne_zero 2 h1p1
  exact conic_of_symm_zero_unique_isCenter 0 (-(1 - p 1) / 2) (-p 0) 0 (p 0) hdet2
    (by ring) (by ring) (by ring) (by simp) (by simp; field_simp [h1p1]; ring)

private lemma stdQuad_swap_ineqs {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    NoThreeCollinear (stdQuad !₂[p 1, p 0]) ∧
      ¬ IsTrapezoid (stdQuad !₂[p 1, p 0]) ∧
      ¬ HasParallelDiagonals (stdQuad !₂[p 1, p 0]) := by
  rcases stdQuad_ineqs hnc hnt hnd with ⟨hp0, hp1, hp01, hp0_ne1, hp1_ne1, hsum⟩
  have hnc' : NoThreeCollinear (stdQuad !₂[p 1, p 0]) := by
    rw [noThreeCollinear_stdQuad_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hp1, hp0, by simpa [add_comm] using hp01⟩
  have hnt' : ¬ IsTrapezoid (stdQuad !₂[p 1, p 0]) := by
    rw [isTrapezoid_stdQuad_iff hnc']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro (h | h)
    · exact hp1_ne1 h
    · exact hp0_ne1 h
  have hnd' : ¬ HasParallelDiagonals (stdQuad !₂[p 1, p 0]) := by
    rw [hasParallelDiagonals_stdQuad_iff hnc']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun h ↦ hsum (by linarith)
  exact ⟨hnc', hnt', hnd'⟩

private lemma exists_conic_center_half_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K !₂[(1 / 2 : ℝ), 0] ∧ ∀ c', IsCenter K c' → c' = !₂[(1 / 2 : ℝ), 0] := by
  rcases stdQuad_swap_ineqs hnc hnt hnd with ⟨hnc', hnt', hnd'⟩
  refine conic_coordSwap ?_
  have hswap : coordSwapEquiv !₂[(1 / 2 : ℝ), 0] = !₂[(0 : ℝ), 1 / 2] :=
    vec2_ext (by simp) (by simp)
  rw [hswap]
  exact exists_conic_center_zero_half hnc' hnt' hnd'

private lemma exists_conic_center_hidden13 {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K !₂[0, p 1 / (1 - p 0)] ∧
        ∀ c', IsCenter K c' → c' = !₂[0, p 1 / (1 - p 0)] := by
  rcases stdQuad_swap_ineqs hnc hnt hnd with ⟨hnc', hnt', _⟩
  refine conic_coordSwap ?_
  have hswap : coordSwapEquiv !₂[0, p 1 / (1 - p 0)] =
      !₂[!₂[p 1, p 0] 0 / (1 - !₂[p 1, p 0] 1), 0] :=
    vec2_ext (by simp) (by simp)
  rw [hswap]
  exact exists_conic_center_hidden02 hnc' hnt'

private lemma ninePointConic_leftover_cases {p d : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) (hd : d ∈ ninePointConic p)
    (hdeg : d 0 = 0 ∨ d 0 = 1 / 2 ∨ d 1 = 0 ∨ d 1 = 1 / 2 ∨ d 0 + d 1 = 1 / 2) :
    d = !₂[(1 / 2 : ℝ), 1 / 2] ∨ d = !₂[(0 : ℝ), 1 / 2] ∨ d = !₂[(1 / 2 : ℝ), 0] ∨
      d = !₂[p 0 / (1 - p 1), 0] ∨ d = !₂[0, p 1 / (1 - p 0)] := by
  rcases stdQuad_ineqs hnc hnt hnd with ⟨hp0, hp1, hp01, hp0_ne1, hp1_ne1, hsum⟩
  have hnp : ninePointPoly p d = 0 := mem_ninePointConic_iff.mp hd
  rw [ninePointPoly_apply] at hnp
  rcases hdeg with h | h | h | h | h
  · have hfac : p 0 * (d 1 - 1 / 2) * ((1 - p 0) * d 1 - p 1) = 0 := by
      rw [h] at hnp; linear_combination hnp
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hd1 : d 1 = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp0)
      exact Or.inr (Or.inl (vec2_ext h (by simp [hd1])))
    · have h1p0 : 1 - p 0 ≠ 0 := sub_ne_zero.mpr hp0_ne1.symm
      have hd1 : d 1 = p 1 / (1 - p 0) := (eq_div_iff h1p0).mpr (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inr (vec2_ext h (by simp [hd1])))))
  · have hfac : p 0 * (1 - p 0) * d 1 * (d 1 - 1 / 2) = 0 := by
      rw [h] at hnp; linear_combination hnp
    have hp0_fac : p 0 * (1 - p 0) ≠ 0 := mul_ne_zero hp0 (sub_ne_zero.mpr hp0_ne1.symm)
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hd1 : d 1 = 0 := (mul_eq_zero.mp h1).resolve_left hp0_fac
      exact Or.inr (Or.inr (Or.inl (vec2_ext h (by simp [hd1]))))
    · have hd1 : d 1 = 1 / 2 := sub_eq_zero.mp h2
      exact Or.inl (vec2_ext h (by simp [hd1]))
  · have hfac : p 1 * (d 0 - 1 / 2) * ((1 - p 1) * d 0 - p 0) = 0 := by
      rw [h] at hnp; linear_combination hnp
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hd0 : d 0 = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp1)
      exact Or.inr (Or.inr (Or.inl (vec2_ext (by simp [hd0]) h)))
    · have h1p1 : 1 - p 1 ≠ 0 := sub_ne_zero.mpr hp1_ne1.symm
      have hd0 : d 0 = p 0 / (1 - p 1) := (eq_div_iff h1p1).mpr (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inl (vec2_ext (by simp [hd0]) h))))
  · have hfac : p 1 * (1 - p 1) * d 0 * (d 0 - 1 / 2) = 0 := by
      rw [h] at hnp; linear_combination hnp
    have hp1_fac : p 1 * (1 - p 1) ≠ 0 := mul_ne_zero hp1 (sub_ne_zero.mpr hp1_ne1.symm)
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hd0 : d 0 = 0 := (mul_eq_zero.mp h1).resolve_left hp1_fac
      exact Or.inr (Or.inl (vec2_ext (by simp [hd0]) h))
    · have hd0 : d 0 = 1 / 2 := sub_eq_zero.mp h2
      exact Or.inl (vec2_ext (by simp [hd0]) h)
  · have hd1 : d 1 = 1 / 2 - d 0 := by linarith
    have hfac : d 0 * (d 0 - 1 / 2) * (p 0 + p 1) * (1 - p 0 - p 1) = 0 := by
      rw [hd1] at hnp; linear_combination hnp
    have h1s : 1 - p 0 - p 1 ≠ 0 := fun hz ↦ hp01 (by linarith)
    have hprod : d 0 * (d 0 - 1 / 2) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1s)).resolve_right hsum
    rcases mul_eq_zero.mp hprod with hd0 | hd0h
    · exact Or.inr (Or.inl (vec2_ext (by simp [hd0]) (by simp [hd1, hd0])))
    · have hd0' : d 0 = 1 / 2 := sub_eq_zero.mp hd0h
      exact Or.inr (Or.inr (Or.inl (vec2_ext (by simp [hd0']) (by simp [hd1, hd0']))))

/-- Every point $d \in \text{ninePointConic } p$ is the unique center of some conic passing
through the four vertices of `stdQuad p`. -/
theorem exists_conic_passesThroughQuad_unique_isCenter {p d : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) (hd : d ∈ ninePointConic p) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧
        IsCenter K d ∧ ∀ c', IsCenter K c' → c' = d := by
  by_cases hdeg : d 0 = 0 ∨ d 0 = 1 / 2 ∨ d 1 = 0 ∨ d 1 = 1 / 2 ∨ d 0 + d 1 = 1 / 2
  · rcases ninePointConic_leftover_cases hnc hnt hnd hd hdeg with
      rfl | rfl | rfl | rfl | rfl
    · exact exists_conic_center_half_half hnc hnt
    · exact exists_conic_center_zero_half hnc hnt hnd
    · exact exists_conic_center_half_zero hnc hnt hnd
    · exact exists_conic_center_hidden02 hnc hnt
    · exact exists_conic_center_hidden13 hnc hnt hnd
  · push Not at hdeg
    exact exists_conic_generic hd hdeg.2.1 hdeg.2.2.2.1 hdeg.2.2.2.2

/-- Any locus $H$ containing every center of a passing conic and consisting solely of centers of
passing conics for `stdQuad p` coincides with `ninePointConic p`. -/
theorem ninePointConic_eq_of_center_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : NoThreeCollinear (stdQuad p)) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) {H : Set (EuclideanSpace ℝ (Fin 2))}
    (h1 : ∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧ IsCenter K d)
    (h2 : ∀ K c, IsConic K → PassesThroughQuad (stdQuad p) K → IsCenter K c → c ∈ H) :
    H = ninePointConic p := by
  ext d
  constructor
  · intro hd
    rcases h1 d hd with ⟨K, hK, hpass, hc⟩
    exact mem_ninePointConic_of_isConic_passesThroughQuad hnc hnt hK hpass hc
  · intro hd
    rcases exists_conic_passesThroughQuad_unique_isCenter hnc hnt hnd hd with ⟨K, hK, hpass, hc, -⟩
    exact h2 K d hK hpass hc

/-! ### Assembled Normalized Minthorn Theorems -/

/-- Minthorn's nine-point conic theorem on `stdQuad p` without assuming `IsSimple`: hyperbolicity
of the nine-point conic is equivalent to convex vertex position `VerticesInConvexPosition`. -/
theorem theorem_2_square_of_convexPosition {p : EuclideanSpace ℝ (Fin 2)}
    (hnt : ¬ IsTrapezoid (stdQuad p)) (hnd : ¬ HasParallelDiagonals (stdQuad p))
    (hnc : NoThreeCollinear (stdQuad p)) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      (IsEllipse H ∨ IsHyperbola H) ∧
      (∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧ IsCenter K d ∧
        ∀ c', IsCenter K c' → c' = d) ∧
      (∀ K c, IsConic K → PassesThroughQuad (stdQuad p) K → IsCenter K c → c ∈ H) ∧
      (!₂[(1 / 2 : ℝ), 0] ∈ H ∧ !₂[(1 + p 0) / 2, p 1 / 2] ∈ H ∧
        !₂[p 0 / 2, (1 + p 1) / 2] ∈ H ∧ !₂[(0 : ℝ), 1 / 2] ∈ H ∧
        !₂[(1 / 2 : ℝ), 1 / 2] ∈ H ∧ !₂[p 0 / 2, p 1 / 2] ∈ H ∧
        !₂[p 0 / (1 - p 1), 0] ∈ H ∧ !₂[0, p 1 / (1 - p 0)] ∈ H ∧
        !₂[p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] ∈ H ∧
        (∀ i : Fin 4, midpoint ℝ (stdQuad p i) (stdQuad p (finRotate 4 i)) ∈ H) ∧
        midpoint ℝ (stdQuad p 0) (stdQuad p 2) ∈ H ∧
        midpoint ℝ (stdQuad p 1) (stdQuad p 3) ∈ H ∧
        (∃ h02, IsHiddenVertex02 (stdQuad p) h02 ∧ h02 ∈ H) ∧
        (∀ h02, IsHiddenVertex02 (stdQuad p) h02 → h02 ∈ H) ∧
        (∃ h13, IsHiddenVertex13 (stdQuad p) h13 ∧ h13 ∈ H) ∧
        (∀ h13, IsHiddenVertex13 (stdQuad p) h13 → h13 ∈ H) ∧
        (∃ d, d ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ H) ∧
        (∀ d, d ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ H)) ∧
      (IsCenter H !₂[(1 + p 0) / 4, (1 + p 1) / 4] ∧
        (∀ c', IsCenter H c' → c' = !₂[(1 + p 0) / 4, (1 + p 1) / 4]) ∧
        !₂[(1 + p 0) / 4, (1 + p 1) / 4] =
          (1 / 4 : ℝ) • (stdQuad p 0 + stdQuad p 1 + stdQuad p 2 + stdQuad p 3)) ∧
      (IsHyperbola H ↔ VerticesInConvexPosition (stdQuad p)) := by
  rcases stdQuad_ineqs hnc hnt hnd with ⟨_, _, _, hp0_ne1, hp1_ne1, hsum⟩
  refine ⟨ninePointConic p, (ninePointConic_isEllipse_or_isHyperbola hnc hnt hnd).1,
    fun d hd ↦ exists_conic_passesThroughQuad_unique_isCenter hnc hnt hnd hd,
    fun K c hK hpass hc ↦ mem_ninePointConic_of_isConic_passesThroughQuad hnc hnt hK hpass hc,
    ⟨mem_ninePointConic_sideMid0 p, mem_ninePointConic_sideMid1 p, mem_ninePointConic_sideMid2 p,
      mem_ninePointConic_sideMid3 p, mem_ninePointConic_diagMid13 p, mem_ninePointConic_diagMid02 p,
      mem_ninePointConic_hidden02_coord hp1_ne1, mem_ninePointConic_hidden13_coord hp0_ne1,
      mem_ninePointConic_diagInter_coord hsum,
      fun i ↦ mem_ninePointConic_sideMidpoint p i,
      mem_ninePointConic_diagMidpoint02 p, mem_ninePointConic_diagMidpoint13 p,
      ⟨!₂[p 0 / (1 - p 1), 0], (isHiddenVertex02_stdQuad_iff hnc hnt _).mpr rfl,
        mem_ninePointConic_hidden02_coord hp1_ne1⟩,
      fun h02 hh ↦ mem_ninePointConic_of_isHiddenVertex02 hnc hh,
      ⟨!₂[0, p 1 / (1 - p 0)], (isHiddenVertex13_stdQuad_iff hnc hnt _).mpr rfl,
        mem_ninePointConic_hidden13_coord hp0_ne1⟩,
      fun h13 hh ↦ mem_ninePointConic_of_isHiddenVertex13 hnc hh,
      ⟨!₂[p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)],
        ((diagInter_stdQuad_iff hnc hnd _).mpr rfl).1,
        ((diagInter_stdQuad_iff hnc hnd _).mpr rfl).2,
        mem_ninePointConic_diagInter_coord hsum⟩,
      fun d hd02 hd13 ↦ mem_ninePointConic_of_diagInter hnc hnd hd02 hd13⟩,
    ⟨(ninePointConic_isCenter hnc).1, (ninePointConic_isCenter hnc).2,
      (ninePointConic_stdQuad_mean_eq p).symm⟩,
    ninePointConic_isHyperbola_iff_verticesInConvexPosition hnc hnt hnd⟩

/-- Minthorn's nine-point conic theorem on a simple normalized quadrilateral `stdQuad p` that is
not a trapezoid, has non-parallel diagonals, and has no three collinear vertices. -/
theorem theorem_2_square {p : EuclideanSpace ℝ (Fin 2)}
    (hsimp : (stdQuad p).IsSimple ℝ) (hnt : ¬ IsTrapezoid (stdQuad p))
    (hnd : ¬ HasParallelDiagonals (stdQuad p)) (hnc : NoThreeCollinear (stdQuad p)) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      (IsEllipse H ∨ IsHyperbola H) ∧
      (∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad (stdQuad p) K ∧ IsCenter K d ∧
        ∀ c', IsCenter K c' → c' = d) ∧
      (∀ K c, IsConic K → PassesThroughQuad (stdQuad p) K → IsCenter K c → c ∈ H) ∧
      (!₂[(1 / 2 : ℝ), 0] ∈ H ∧ !₂[(1 + p 0) / 2, p 1 / 2] ∈ H ∧
        !₂[p 0 / 2, (1 + p 1) / 2] ∈ H ∧ !₂[(0 : ℝ), 1 / 2] ∈ H ∧
        !₂[(1 / 2 : ℝ), 1 / 2] ∈ H ∧ !₂[p 0 / 2, p 1 / 2] ∈ H ∧
        !₂[p 0 / (1 - p 1), 0] ∈ H ∧ !₂[0, p 1 / (1 - p 0)] ∈ H ∧
        !₂[p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] ∈ H ∧
        (∀ i : Fin 4, midpoint ℝ (stdQuad p i) (stdQuad p (finRotate 4 i)) ∈ H) ∧
        midpoint ℝ (stdQuad p 0) (stdQuad p 2) ∈ H ∧
        midpoint ℝ (stdQuad p 1) (stdQuad p 3) ∈ H ∧
        (∃ h02, IsHiddenVertex02 (stdQuad p) h02 ∧ h02 ∈ H) ∧
        (∀ h02, IsHiddenVertex02 (stdQuad p) h02 → h02 ∈ H) ∧
        (∃ h13, IsHiddenVertex13 (stdQuad p) h13 ∧ h13 ∈ H) ∧
        (∀ h13, IsHiddenVertex13 (stdQuad p) h13 → h13 ∈ H) ∧
        (∃ d, d ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ H) ∧
        (∀ d, d ∈ affineSpan ℝ ({stdQuad p 0, stdQuad p 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ affineSpan ℝ ({stdQuad p 1, stdQuad p 3} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ H)) ∧
      (IsCenter H !₂[(1 + p 0) / 4, (1 + p 1) / 4] ∧
        (∀ c', IsCenter H c' → c' = !₂[(1 + p 0) / 4, (1 + p 1) / 4]) ∧
        !₂[(1 + p 0) / 4, (1 + p 1) / 4] =
          (1 / 4 : ℝ) • (stdQuad p 0 + stdQuad p 1 + stdQuad p 2 + stdQuad p 3)) ∧
      (IsHyperbola H ↔ IsStrictlyConvexQuad (stdQuad p)) := by
  obtain ⟨H, hcls, h1, h2, h3, h4, h5⟩ := theorem_2_square_of_convexPosition hnt hnd hnc
  exact ⟨H, hcls, h1, h2, h3, h4,
    h5.trans (isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple_stdQuad hnc hsimp).symm⟩

end Papers.arxiv_2211_09764
