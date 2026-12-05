module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v1,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_01929.LatticeQuotient
public import Papers.arxiv_2212_01929.ShellSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Linear Distance Function, Partial Derivatives, Hessian, and Eigenvalues
# (`arXiv:2212.01929`, Section 3.2)

Formalization of the linear distance calculation from Paige Helms, *An Extremal Property of the
Square Lattice* (`arXiv:2212.01929`, Section 3.2, lines 376–505):

1. The linear distance `termDist a b x y` from a perturbed lattice point in `(x, y)` to the deep
   hole `p = (1/2, 1/2)` and the four-point orbit sum `quadDist k l x y`.
2. Smoothness (`ContDiffAt ℝ ⊤`) on `1 / 4 < y`, first partial derivatives at `(0, 1)`, and
   vanishing of `fderiv ℝ (quadDist k l) (0, 1)`.
3. Closed-form Hessian entries `distHessianXX`, `distHessianXY`, `distHessianYY`, the Hessian
   matrix `distHessianMatrix`, and identification with `fderiv ℝ (fderiv ℝ (quadDist k l)) (0, 1)`.
4. Exact determinant `distHessianDet`, global lower bound
   `2 * r * √(4 + (x² + (y - 1)²) / y) ≤ quadDist k l x y`, strict global and local minimality
   of `quadDist k l` at `(0, 1)`, quadratic-form lower bound `r * (v₁² + v₂²) ≤ vᵀ H(k, l) v`,
   positivity of `distHessianXX`, sharp determinant minimum `19 / 8` on
   `{(0, 0), (0, 1), (1, 0), (1, 1)}`, and positive definiteness of `H(k, l)`.
5. Eigenvalues `distHessianMinEig` and `distHessianMaxEig`, characteristic-root identities,
   `r ≤ distHessianMinEig k l`, and the sharp minimum `(9 - √5) / (4 √2)` on the four corners.

## Main declarations

- `Papers.arxiv_2212_01929.termDist`, `Papers.arxiv_2212_01929.quadDist`,
  `Papers.arxiv_2212_01929.quadDist_eq_sum_dist`,
  `Papers.arxiv_2212_01929.quadDist_zero_one`,
  `Papers.arxiv_2212_01929.contDiffAt_termDist`,
  `Papers.arxiv_2212_01929.contDiffAt_quadDist`.
- `Papers.arxiv_2212_01929.hasDerivAt_quadDist_fst_zero_one`,
  `Papers.arxiv_2212_01929.hasDerivAt_quadDist_snd_zero_one`,
  `Papers.arxiv_2212_01929.fderiv_quadDist_zero_one`.
- `Papers.arxiv_2212_01929.distHessianDenomPoly`,
  `Papers.arxiv_2212_01929.distHessianXX`, `Papers.arxiv_2212_01929.distHessianXY`,
  `Papers.arxiv_2212_01929.distHessianYY`,
  `Papers.arxiv_2212_01929.distHessianMatrix`,
  `Papers.arxiv_2212_01929.fderiv_fderiv_quadDist_zero_one`.
- `Papers.arxiv_2212_01929.distHessianDet`,
  `Papers.arxiv_2212_01929.distHessianDet_eq`,
  `Papers.arxiv_2212_01929.det_distHessianMatrix`,
  `Papers.arxiv_2212_01929.quadDist_ge_two_mul_r_sqrt_four_add`,
  `Papers.arxiv_2212_01929.quadDist_zero_one_lt_of_ne`,
  `Papers.arxiv_2212_01929.isLocalMin_quadDist_zero_one`,
  `Papers.arxiv_2212_01929.distHessianQuadForm_ge_r`,
  `Papers.arxiv_2212_01929.distHessianXX_pos`,
  `Papers.arxiv_2212_01929.nineteen_div_eight_le_distHessianDet`,
  `Papers.arxiv_2212_01929.distHessianDet_eq_min_iff`,
  `Papers.arxiv_2212_01929.posDef_distHessianMatrix`.
- `Papers.arxiv_2212_01929.distHessianMinEig`,
  `Papers.arxiv_2212_01929.distHessianMaxEig`,
  `Papers.arxiv_2212_01929.distHessianMinEig_is_charRoot`,
  `Papers.arxiv_2212_01929.distHessianMaxEig_is_charRoot`,
  `Papers.arxiv_2212_01929.distHessianMinEig_ge_r`,
  `Papers.arxiv_2212_01929.distHessianMinEig_ge`,
  `Papers.arxiv_2212_01929.distHessianMinEig_eq_min_iff`,
  `Papers.arxiv_2212_01929.distHessianMinEig_pos`,
  `Papers.arxiv_2212_01929.distHessianMinEig_le_distHessianMaxEig`,
  `Papers.arxiv_2212_01929.distHessianMaxEig_pos`.

## Source correspondence

- `main.tex`, Section 3.2 (lines 376–447): `termDist`, `quadDist`,
  `quadDist_eq_sum_dist`, `hasDerivAt_quadDist_fst_zero_one`, `hasDerivAt_quadDist_snd_zero_one`,
  `fderiv_quadDist_zero_one`.
- `main.tex`, Section 3.2 (lines 449–479): `distHessianXX`,
  `distHessianXY`, `distHessianYY`, `distHessianMatrix`, `fderiv_fderiv_quadDist_zero_one`,
  `distHessianDet`, `distHessianDet_eq`, `det_distHessianMatrix`, `distHessianXX_pos`,
  `nineteen_div_eight_le_distHessianDet`, `distHessianDet_eq_min_iff`, `posDef_distHessianMatrix`.
- `main.tex`, Section 3.2 (lines 480–505): `distHessianMinEig`,
  `distHessianMaxEig`, `distHessianMinEig_is_charRoot`, `distHessianMaxEig_is_charRoot`,
  `distHessianMinEig_ge_r`, `distHessianMinEig_ge`, `distHessianMinEig_eq_min_iff`.

## Formalization Notes

- See `Papers/arxiv_2212_01929/README.md` for details on the divergences noted below.
- In `main.tex` (Section 3.2, line 502 and Table 1 on line 493),
  the text reports the minimum integer eigenvalue of `H(k, l)` as `(9 - √5) / (2 √2)` and cites
  `0.6180`, and names only `(0, 0)` and `(1, 1)` as minimizers. An outer factor of `1 / 2` in
  `(h₁ + h₃ - √((h₁ - h₃)² + 4 h₂²)) / 2` was omitted: the actual value at all four corners
  `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(1, 1)` is `(9 - √5) / (4 √2) ≈ 1.1957`
  (`distHessianMinEig_eq_min_iff`), whereas `0.618034` is the numerical minimum over `ℝ²` at
  `(0.584444, 0.797255)` from Table 1.
- In `main.tex` (Section 3.2, lines 468–474 and 477), splitting the
  determinant numerator as `N₁ / (8 D²) - (16 k³ (...) + 2 k² (...) - 2 k (...))) / (8 D²)`
  negates the `2 k² (...)` and `- 2 k (...)` blocks when distributing the leading minus sign (and
  has an extra closing parenthesis). The true determinant `h₁ h₃ - h₂²` (`distHessianDet_eq`) keeps
  `+ 2 k² (...) - 2 k (...)` in the combined numerator. Line 477 lists only three pairs
  `{(0, 0), (0, 1), (1, 0)}` before mentioning `(1, 1)`; all four corners attain `19 / 8`.
- Minor typographical slips in intermediate displays of Section 3.2: line 382 omits `- 1` in the
  second component of the third norm (restored in line 391); line 415 omits `1` in `(-2 + 2 l + )`;
  line 421 writes `∂_y f(0, 1)` on the left-hand side of the general `(x, y)` partial formula;
  lines 437 and 442 leave `√y` unevaluated at `y = 1`; and line 447 writes `∂g_{xy}` for `∂_{xy} f`.
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped Topology

noncomputable section

/-! ### 1. Distance Function on the Upper Half-Plane -/

/-- Distance from the upper-half-plane lattice point `(a, b)` to the deep hole `(1/2, 1/2)`. -/
def termDist (a b : ℤ) (x y : ℝ) : ℝ :=
  Real.sqrt ((((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
    ((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2)

theorem termDist_def (a b : ℤ) (x y : ℝ) :
    termDist a b x y =
      Real.sqrt ((((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
        ((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2) :=
  rfl

/-- Every `termDist a b x y` is nonnegative. -/
theorem termDist_nonneg (a b : ℤ) (x y : ℝ) : 0 ≤ termDist a b x y :=
  Real.sqrt_nonneg _

/-- Agreement of `termDist a b x y` with the Euclidean distance from `U(x, y) *ᵥ (a, b)` to
the deep hole `(1/2, 1/2)` for `0 < y`. -/
theorem termDist_eq_dist (a b : ℤ) {x y : ℝ} (hy : 0 < y) :
    termDist a b x y =
      dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) a b) deepHole := by
  rw [termDist_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [latticePointOfMatrix_upperHalfBasisMatrix, Real.dist_eq, sq_abs]

/-- Polynomial `D(k, l) = 1 - 2 k + 2 k² - 2 l + 2 l²` appearing in the Hessian denominator. -/
def distHessianDenomPoly (k l : ℤ) : ℝ :=
  1 - 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2 - 2 * (l : ℝ) + 2 * (l : ℝ) ^ 2

theorem distHessianDenomPoly_def (k l : ℤ) :
    distHessianDenomPoly k l =
      1 - 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2 - 2 * (l : ℝ) + 2 * (l : ℝ) ^ 2 :=
  rfl

/-- Decomposition `2 D(k, l) = (2 k - 1)² + (2 l - 1)²`. -/
theorem two_mul_distHessianDenomPoly (k l : ℤ) :
    2 * distHessianDenomPoly k l = (2 * (k : ℝ) - 1) ^ 2 + (2 * (l : ℝ) - 1) ^ 2 := by
  rw [distHessianDenomPoly_def]
  ring

private lemma one_le_sq_two_mul_sub_one (m : ℤ) : (1 : ℝ) ≤ (2 * (m : ℝ) - 1) ^ 2 := by
  have hle : (2 * m - 1 : ℤ) ≤ -1 ∨ 1 ≤ (2 * m - 1 : ℤ) := by omega
  have h1 : (1 : ℤ) ≤ (2 * m - 1) ^ 2 := by
    rcases hle with hm | hm <;> nlinarith
  exact_mod_cast h1

private lemma nine_le_sq_two_mul_sub_one {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) :
    (9 : ℝ) ≤ (2 * (m : ℝ) - 1) ^ 2 := by
  have hle : (2 * m - 1 : ℤ) ≤ -3 ∨ 3 ≤ (2 * m - 1 : ℤ) := by omega
  have h9 : (9 : ℤ) ≤ (2 * m - 1) ^ 2 := by
    rcases hle with hm | hm <;> nlinarith
  exact_mod_cast h9

/-- For all integers `k, l`, `1 ≤ distHessianDenomPoly k l`. -/
theorem one_le_distHessianDenomPoly (k l : ℤ) : 1 ≤ distHessianDenomPoly k l := by
  have h2 := two_mul_distHessianDenomPoly k l
  have hk := one_le_sq_two_mul_sub_one k
  have hl := one_le_sq_two_mul_sub_one l
  linarith

/-- For all integers `k, l`, `0 < distHessianDenomPoly k l`. -/
theorem distHessianDenomPoly_pos (k l : ℤ) : 0 < distHessianDenomPoly k l :=
  lt_of_lt_of_le zero_lt_one (one_le_distHessianDenomPoly k l)

/-- Rotational invariance of `distHessianDenomPoly` under `(k, l) ↦ (1 - l, k)`. -/
theorem distHessianDenomPoly_rot (k l : ℤ) :
    distHessianDenomPoly (1 - l) k = distHessianDenomPoly k l := by
  simp only [distHessianDenomPoly_def, Int.cast_sub, Int.cast_one]
  ring

private lemma distHessianDenomPoly_rot_two (k l : ℤ) :
    distHessianDenomPoly (1 - k) (1 - l) = distHessianDenomPoly k l := by
  simpa [sub_sub_cancel] using
    (distHessianDenomPoly_rot (1 - l) k).trans (distHessianDenomPoly_rot k l)

private lemma distHessianDenomPoly_rot_three (k l : ℤ) :
    distHessianDenomPoly l (1 - k) = distHessianDenomPoly k l := by
  simpa [sub_sub_cancel] using
    (distHessianDenomPoly_rot (1 - k) (1 - l)).trans (distHessianDenomPoly_rot_two k l)

/-- Outside `{(0, 0), (0, 1), (1, 0), (1, 1)}`, `5 ≤ distHessianDenomPoly k l`. -/
theorem five_le_distHessianDenomPoly_of_not_corner {k l : ℤ}
    (h : ¬ ((k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1))) :
    5 ≤ distHessianDenomPoly k l := by
  have h2 := two_mul_distHessianDenomPoly k l
  have hk1 := one_le_sq_two_mul_sub_one k
  have hl1 := one_le_sq_two_mul_sub_one l
  by_cases hk0 : k = 0 ∨ k = 1
  · by_cases hl0 : l = 0 ∨ l = 1
    · exfalso; rcases hk0 with rfl | rfl <;> rcases hl0 with rfl | rfl <;> exact h (by tauto)
    · have hl9 := nine_le_sq_two_mul_sub_one (fun h' ↦ hl0 (Or.inl h')) fun h' ↦ hl0 (Or.inr h')
      linarith
  · have hk9 := nine_le_sq_two_mul_sub_one (fun h' ↦ hk0 (Or.inl h')) fun h' ↦ hk0 (Or.inr h')
    linarith

/-- Value of `termDist a b` at `(0, 1)` in terms of `distHessianDenomPoly a b`. -/
theorem termDist_zero_one (a b : ℤ) :
    termDist a b 0 1 = Real.sqrt (distHessianDenomPoly a b / 2) := by
  rw [termDist_def, distHessianDenomPoly_def]
  congr 1
  simp only [mul_zero, add_zero, Real.sqrt_one, div_one, mul_one]
  ring

/-- Sum of distances from the four-point `π/2`-orbit of `(k, l)` in `U(x, y) ℤ²` to `p`. -/
def quadDist (k l : ℤ) (x y : ℝ) : ℝ :=
  termDist k l x y + termDist (1 - l) k x y + termDist (1 - k) (1 - l) x y +
    termDist l (1 - k) x y

theorem quadDist_def (k l : ℤ) (x y : ℝ) :
    quadDist k l x y =
      termDist k l x y + termDist (1 - l) k x y + termDist (1 - k) (1 - l) x y +
        termDist l (1 - k) x y :=
  rfl

/-- Agreement of `quadDist k l x y` with the summed Euclidean distances to `deepHole` for `0 < y`.
-/
theorem quadDist_eq_sum_dist (k l : ℤ) {x y : ℝ} (hy : 0 < y) :
    quadDist k l x y =
      dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) k l) deepHole +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - l) k) deepHole +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - k) (1 - l)) deepHole +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) l (1 - k)) deepHole := by
  rw [quadDist_def, termDist_eq_dist k l hy, termDist_eq_dist (1 - l) k hy,
    termDist_eq_dist (1 - k) (1 - l) hy, termDist_eq_dist l (1 - k) hy]

/-- Value of `quadDist k l` at `(0, 1)` equals `4 √(D(k, l) / 2)`. -/
theorem quadDist_zero_one (k l : ℤ) :
    quadDist k l 0 1 = 4 * Real.sqrt (distHessianDenomPoly k l / 2) := by
  rw [quadDist_def, termDist_zero_one, termDist_zero_one, termDist_zero_one, termDist_zero_one,
    distHessianDenomPoly_rot, distHessianDenomPoly_rot_two, distHessianDenomPoly_rot_three]
  ring

/-- Value of `quadDist k l` at `(0, 1)` equals `4 dist((k, l), p)`. -/
theorem quadDist_zero_one_eq_four_mul_dist (k l : ℤ) :
    quadDist k l 0 1 = 4 * dist (squareLatticePoint k l) deepHole := by
  rw [quadDist_zero_one]
  congr 1
  rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) dist_nonneg,
    Real.sq_sqrt (div_pos (distHessianDenomPoly_pos k l) two_pos).le,
    dist_squareLatticePoint_deepHole_sq, distHessianDenomPoly_def]
  ring

/-! ### 2. Smoothness and First Derivatives -/

private lemma int_mul_sqrt_sub_half_ne_zero (m : ℤ) {y : ℝ} (hy : 1 / 4 < y) :
    (m : ℝ) * Real.sqrt y - 1 / 2 ≠ 0 := by
  rcases le_or_gt m 0 with hm | hm
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have hmul : (m : ℝ) * Real.sqrt y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hmR (Real.sqrt_nonneg y)
    linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsqrt : 1 / 2 < Real.sqrt y := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hle : Real.sqrt y ≤ (m : ℝ) * Real.sqrt y :=
      le_mul_of_one_le_left (Real.sqrt_nonneg y) hm1
    linarith

private lemma termDistArg_pos (a b : ℤ) (x : ℝ) {y : ℝ} (hy : 1 / 4 < y) :
    0 < (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
      ((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2 := by
  have hsq : 0 < ((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2 :=
    sq_pos_of_ne_zero (int_mul_sqrt_sub_half_ne_zero b hy)
  linarith [sq_nonneg (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2)]

/-- Each term `termDist a b` is `C^∞` on the open half-plane `{p : ℝ × ℝ | 1 / 4 < p.2}`. -/
theorem contDiffAt_termDist (a b : ℤ) {p : ℝ × ℝ} (hp : 1 / 4 < p.2) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ termDist a b q.1 q.2) p := by
  have hy_pos : 0 < p.2 := by linarith
  have hsqrt : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt q.2) p :=
    (Real.contDiffAt_sqrt hy_pos.ne').comp p contDiffAt_snd
  have hsqrt_ne : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hnum : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ (a : ℝ) + (b : ℝ) * q.1) p :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hterm1 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ ↦ (((a : ℝ) + (b : ℝ) * q.1) / Real.sqrt q.2 - 1 / 2) ^ 2) p :=
    ((hnum.div hsqrt hsqrt_ne).sub contDiffAt_const).pow 2
  have hterm2 : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ ↦ ((b : ℝ) * Real.sqrt q.2 - 1 / 2) ^ 2) p :=
    ((contDiffAt_const.mul hsqrt).sub contDiffAt_const).pow 2
  exact (hterm1.add hterm2).sqrt (termDistArg_pos a b p.1 hp).ne'

/-- The four-point orbit sum `quadDist k l` is `C^∞` on `{p : ℝ × ℝ | 1 / 4 < p.2}`. -/
theorem contDiffAt_quadDist (k l : ℤ) {p : ℝ × ℝ} (hp : 1 / 4 < p.2) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ quadDist k l q.1 q.2) p :=
  (((contDiffAt_termDist k l hp).add (contDiffAt_termDist (1 - l) k hp)).add
    (contDiffAt_termDist (1 - k) (1 - l) hp)).add
      (contDiffAt_termDist l (1 - k) hp)

private lemma hasDerivAt_termDist_fst (a b : ℤ) (x : ℝ) {y : ℝ} (hy : 1 / 4 < y) :
    HasDerivAt (fun t ↦ termDist a b t y)
      (((b : ℝ) / Real.sqrt y * (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2)) /
        termDist a b x y) x := by
  have hu : HasDerivAt (fun t ↦ ((a : ℝ) + (b : ℝ) * t) / Real.sqrt y - 1 / 2)
      ((b : ℝ) / Real.sqrt y) x := by
    have h1 : HasDerivAt (fun t ↦ (a : ℝ) + (b : ℝ) * t) (b : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (b : ℝ)).const_add (a : ℝ)
    simpa using (h1.div_const (Real.sqrt y)).sub_const (1 / 2 : ℝ)
  have hsq : HasDerivAt
      (fun t ↦ (((a : ℝ) + (b : ℝ) * t) / Real.sqrt y - 1 / 2) ^ 2 +
        ((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2)
      (2 * (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) * ((b : ℝ) / Real.sqrt y)) x := by
    simpa [pow_one] using (hu.pow 2).add_const (((b : ℝ) * Real.sqrt y - 1 / 2) ^ 2)
  have hsqrt := hsq.sqrt (termDistArg_pos a b x hy).ne'
  convert hsqrt using 1
  · funext t; rw [termDist_def]
  · rw [termDist_def]; ring

private lemma hasDerivAt_termDist_snd (a b : ℤ) (x : ℝ) {y : ℝ} (hy : 1 / 4 < y) :
    HasDerivAt (fun s ↦ termDist a b x s)
      ((-((a : ℝ) + (b : ℝ) * x) / (2 * y * Real.sqrt y) *
          (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) +
          (b : ℝ) / (2 * Real.sqrt y) * ((b : ℝ) * Real.sqrt y - 1 / 2)) /
        termDist a b x y) y := by
  have hy_pos : 0 < y := by linarith
  have hs_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy_pos.ne'
  have hu : HasDerivAt (fun s ↦ ((a : ℝ) + (b : ℝ) * x) / Real.sqrt s - 1 / 2)
      (-((a : ℝ) + (b : ℝ) * x) / (2 * y * Real.sqrt y)) y := by
    have hdiv := ((hasDerivAt_const y ((a : ℝ) + (b : ℝ) * x)).div hs hs_ne).sub_const (1 / 2 : ℝ)
    convert hdiv using 1
    have hysq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    field_simp; rw [hysq]; ring
  have hv : HasDerivAt (fun s ↦ (b : ℝ) * Real.sqrt s - 1 / 2)
      ((b : ℝ) / (2 * Real.sqrt y)) y := by
    convert (hs.const_mul (b : ℝ)).sub_const (1 / 2 : ℝ) using 1
    ring
  have hsq : HasDerivAt
      (fun s ↦ (((a : ℝ) + (b : ℝ) * x) / Real.sqrt s - 1 / 2) ^ 2 +
        ((b : ℝ) * Real.sqrt s - 1 / 2) ^ 2)
      (2 * (((a : ℝ) + (b : ℝ) * x) / Real.sqrt y - 1 / 2) *
          (-((a : ℝ) + (b : ℝ) * x) / (2 * y * Real.sqrt y)) +
        2 * ((b : ℝ) * Real.sqrt y - 1 / 2) * ((b : ℝ) / (2 * Real.sqrt y))) y := by
    simpa [pow_one] using (hu.pow 2).fun_add (hv.pow 2)
  have hsqrt := hsq.sqrt (termDistArg_pos a b x hy).ne'
  convert hsqrt using 1
  · funext s; rw [termDist_def]
  · rw [termDist_def]; ring

private lemma hasDerivAt_termDist_fst_zero_one (a b : ℤ) :
    HasDerivAt (fun x ↦ termDist a b x 1)
      (((b : ℝ) * ((a : ℝ) - 1 / 2)) / Real.sqrt (distHessianDenomPoly a b / 2)) 0 := by
  simpa [termDist_zero_one] using hasDerivAt_termDist_fst a b 0 (y := 1) (by norm_num)

private lemma hasDerivAt_termDist_snd_zero_one (a b : ℤ) :
    HasDerivAt (fun y ↦ termDist a b 0 y)
      ((-(a : ℝ) / 2 * ((a : ℝ) - 1 / 2) + (b : ℝ) / 2 * ((b : ℝ) - 1 / 2)) /
        Real.sqrt (distHessianDenomPoly a b / 2)) 1 := by
  simpa [termDist_zero_one] using hasDerivAt_termDist_snd a b 0 (y := 1) (by norm_num)

/-- The `x`-partial derivative of `quadDist k l` at `(0, 1)` vanishes. -/
theorem hasDerivAt_quadDist_fst_zero_one (k l : ℤ) :
    HasDerivAt (fun x ↦ quadDist k l x 1) 0 0 := by
  have hsum := (((hasDerivAt_termDist_fst_zero_one k l).add
    (hasDerivAt_termDist_fst_zero_one (1 - l) k)).add
    (hasDerivAt_termDist_fst_zero_one (1 - k) (1 - l))).add
    (hasDerivAt_termDist_fst_zero_one l (1 - k))
  convert hsum using 1
  · funext x; simp only [quadDist_def, Pi.add_apply]
  · rw [distHessianDenomPoly_rot, distHessianDenomPoly_rot_two, distHessianDenomPoly_rot_three]
    push_cast; ring

/-- The `y`-partial derivative of `quadDist k l` at `(0, 1)` vanishes. -/
theorem hasDerivAt_quadDist_snd_zero_one (k l : ℤ) :
    HasDerivAt (fun y ↦ quadDist k l 0 y) 0 1 := by
  have hsum := (((hasDerivAt_termDist_snd_zero_one k l).add
    (hasDerivAt_termDist_snd_zero_one (1 - l) k)).add
    (hasDerivAt_termDist_snd_zero_one (1 - k) (1 - l))).add
    (hasDerivAt_termDist_snd_zero_one l (1 - k))
  convert hsum using 1
  · funext y; simp only [quadDist_def, Pi.add_apply]
  · rw [distHessianDenomPoly_rot, distHessianDenomPoly_rot_two, distHessianDenomPoly_rot_three]
    push_cast; ring

/-- The point `(0, 1)` is a critical point of `quadDist k l`. -/
theorem fderiv_quadDist_zero_one (k l : ℤ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) = 0 := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) :=
    (contDiffAt_quadDist k l (p := (0, 1)) (by norm_num)).differentiableAt (by simp)
  have hfst : fderiv ℝ (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) (1, 0) = 0 :=
    (TauCeti.hasDerivAt_slice_left hdiff).unique (hasDerivAt_quadDist_fst_zero_one k l)
  have hsnd : fderiv ℝ (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) (0, 1) = 0 :=
    (TauCeti.hasDerivAt_slice_right hdiff).unique (hasDerivAt_quadDist_snd_zero_one k l)
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, hfst, hsnd]
  simp

/-! ### 3. Second Derivatives and the Hessian Matrix -/

/-- The `(x, x)` entry `h₁(k, l)` of the Hessian `D²(quadDist k l)(0, 1)`. -/
def distHessianXX (k l : ℤ) : ℝ :=
  Real.sqrt 2 *
      (1 - 3 * (k : ℝ) + 7 * (k : ℝ) ^ 2 - 8 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 4 -
        3 * (l : ℝ) + 7 * (l : ℝ) ^ 2 - 8 * (l : ℝ) ^ 3 + 4 * (l : ℝ) ^ 4) /
    (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l))

theorem distHessianXX_def (k l : ℤ) :
    distHessianXX k l =
      Real.sqrt 2 *
          (1 - 3 * (k : ℝ) + 7 * (k : ℝ) ^ 2 - 8 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 4 -
            3 * (l : ℝ) + 7 * (l : ℝ) ^ 2 - 8 * (l : ℝ) ^ 3 + 4 * (l : ℝ) ^ 4) /
        (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l)) :=
  rfl

/-- The `(x, y)` entry `h₂(k, l)` of the Hessian `D²(quadDist k l)(0, 1)`. -/
def distHessianXY (k l : ℤ) : ℝ :=
  (-1 + (k : ℝ) ^ 2 * (10 - 24 * (l : ℝ)) + 6 * (l : ℝ) - 14 * (l : ℝ) ^ 2 + 8 * (l : ℝ) ^ 3 +
      8 * (k : ℝ) ^ 3 * (-1 + 2 * (l : ℝ)) -
      2 * (k : ℝ) * (1 - 12 * (l : ℝ) ^ 2 + 8 * (l : ℝ) ^ 3)) /
    (2 * Real.sqrt 2 * (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l)))

theorem distHessianXY_def (k l : ℤ) :
    distHessianXY k l =
      (-1 + (k : ℝ) ^ 2 * (10 - 24 * (l : ℝ)) + 6 * (l : ℝ) - 14 * (l : ℝ) ^ 2 +
          8 * (l : ℝ) ^ 3 + 8 * (k : ℝ) ^ 3 * (-1 + 2 * (l : ℝ)) -
          2 * (k : ℝ) * (1 - 12 * (l : ℝ) ^ 2 + 8 * (l : ℝ) ^ 3)) /
        (2 * Real.sqrt 2 * (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l))) :=
  rfl

/-- The `(y, y)` entry `h₃(k, l)` of the Hessian `D²(quadDist k l)(0, 1)`. -/
def distHessianYY (k l : ℤ) : ℝ :=
  (5 - 16 * (k : ℝ) ^ 3 + 8 * (k : ℝ) ^ 4 - 18 * (l : ℝ) + 26 * (l : ℝ) ^ 2 -
      16 * (l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 4 -
      6 * (k : ℝ) * (3 - 8 * (l : ℝ) + 8 * (l : ℝ) ^ 2) +
      (k : ℝ) ^ 2 * (26 - 48 * (l : ℝ) + 48 * (l : ℝ) ^ 2)) /
    (2 * Real.sqrt 2 * (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l)))

theorem distHessianYY_def (k l : ℤ) :
    distHessianYY k l =
      (5 - 16 * (k : ℝ) ^ 3 + 8 * (k : ℝ) ^ 4 - 18 * (l : ℝ) + 26 * (l : ℝ) ^ 2 -
          16 * (l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 4 -
          6 * (k : ℝ) * (3 - 8 * (l : ℝ) + 8 * (l : ℝ) ^ 2) +
          (k : ℝ) ^ 2 * (26 - 48 * (l : ℝ) + 48 * (l : ℝ) ^ 2)) /
        (2 * Real.sqrt 2 * (distHessianDenomPoly k l * Real.sqrt (distHessianDenomPoly k l))) :=
  rfl

/-- The `2 × 2` Hessian matrix `H(k, l) = D²(quadDist k l)(0, 1)`. -/
def distHessianMatrix (k l : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => distHessianXX k l
    | 0, 1 => distHessianXY k l
    | 1, 0 => distHessianXY k l
    | 1, 1 => distHessianYY k l

theorem distHessianMatrix_def (k l : ℤ) :
    distHessianMatrix k l =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => distHessianXX k l
        | 0, 1 => distHessianXY k l
        | 1, 0 => distHessianXY k l
        | 1, 1 => distHessianYY k l :=
  rfl

@[simp, grind =]
theorem distHessianMatrix_apply_zero_zero (k l : ℤ) :
    distHessianMatrix k l 0 0 = distHessianXX k l :=
  rfl

@[simp, grind =]
theorem distHessianMatrix_apply_zero_one (k l : ℤ) :
    distHessianMatrix k l 0 1 = distHessianXY k l :=
  rfl

@[simp, grind =]
theorem distHessianMatrix_apply_one_zero (k l : ℤ) :
    distHessianMatrix k l 1 0 = distHessianXY k l :=
  rfl

@[simp, grind =]
theorem distHessianMatrix_apply_one_one (k l : ℤ) :
    distHessianMatrix k l 1 1 = distHessianYY k l :=
  rfl

/-- Symmetry of the Hessian matrix `distHessianMatrix k l`. -/
theorem distHessianMatrix_isSymm (k l : ℤ) : (distHessianMatrix k l).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma fderiv_fderiv_termDist_xx_zero_one (a b : ℤ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) (1, 0) (1, 0) =
      (b : ℝ) ^ 2 * (2 * (b : ℝ) - 1) ^ 2 /
        (Real.sqrt 2 * (distHessianDenomPoly a b * Real.sqrt (distHessianDenomPoly a b))) := by
  have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2)
      (((0, 1) : ℝ × ℝ) + (0 : ℝ) • ((1, 0) : ℝ × ℝ)) := by
    simpa using (contDiffAt_termDist a b (p := (0, 1)) (by norm_num)).of_le (by simp)
  have hline := hc.deriv_deriv_comp_add_smul
  simp only [zero_smul, add_zero] at hline
  have hfun : (fun s : ℝ ↦ termDist a b (((0, 1) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ)).1
        (((0, 1) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ)).2) =
      fun s : ℝ ↦ Real.sqrt (distHessianDenomPoly a b / 2 +
        (2 * (b : ℝ) * ((a : ℝ) - 1 / 2)) * s + (b : ℝ) ^ 2 * s ^ 2) := by
    ext s
    rw [termDist_def, distHessianDenomPoly_def]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, zero_add, Prod.snd_add,
      Prod.smul_snd, mul_zero, add_zero, Real.sqrt_one, div_one]
    congr 1; ring
  rw [← hline, hfun, TauCeti.deriv_deriv_sqrt_quadratic_zero
    (div_pos (distHessianDenomPoly_pos a b) two_pos)]
  set D : ℝ := distHessianDenomPoly a b
  have hD_pos : 0 < D := distHessianDenomPoly_pos a b
  have h2D : 2 * D = (2 * (a : ℝ) - 1) ^ 2 + (2 * (b : ℝ) - 1) ^ 2 :=
    two_mul_distHessianDenomPoly a b
  rw [Real.sqrt_div hD_pos.le]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  rw [hsq2, show D = ((2 * (a : ℝ) - 1) ^ 2 + (2 * (b : ℝ) - 1) ^ 2) / 2 by linarith [h2D]]
  ring

private lemma termDist_snd_quot_deriv (a b : ℤ) (d : ℝ × ℝ) (num : ℝ → ℝ) (num' : ℝ)
    (hev : ∀ {y : ℝ}, 1 / 4 < y →
      fderiv ℝ (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, y) d = num y / termDist a b 0 y)
    (hnum : HasDerivAt num num' 1) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) (0, 1) d =
      (distHessianDenomPoly a b * (2 * num') -
          (2 * num 1) * (-(a : ℝ) ^ 2 + (a : ℝ) / 2 + (b : ℝ) ^ 2 - (b : ℝ) / 2)) /
        (Real.sqrt 2 * (distHessianDenomPoly a b * Real.sqrt (distHessianDenomPoly a b))) := by
  have hC : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) :=
    (contDiffAt_termDist a b (p := (0, 1)) (by norm_num)).of_le (by simp)
  have hD_fderiv : DifferentiableAt ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsnd := TauCeti.hasDerivAt_fderiv_apply_snd (a := (0 : ℝ)) (t := (1 : ℝ)) hD_fderiv d
  have hev_nhds :
      (fun y ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, y) d) =ᶠ[𝓝 1]
        fun y ↦ num y / termDist a b 0 y := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)] with y hy using hev hy
  have hden := hasDerivAt_termDist_snd_zero_one a b
  have hden0 : termDist a b 0 1 ≠ 0 := by
    rw [termDist_zero_one]
    exact (Real.sqrt_pos.mpr (div_pos (distHessianDenomPoly_pos a b) two_pos)).ne'
  have hdiv := (hnum.div hden hden0).congr_of_eventuallyEq hev_nhds
  rw [hsnd.unique hdiv, termDist_zero_one]
  set D : ℝ := distHessianDenomPoly a b
  have hD_pos : 0 < D := distHessianDenomPoly_pos a b
  rw [Real.sqrt_div hD_pos.le 2]
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  rw [hsqD, hsq2]
  ring

private lemma fderiv_fderiv_termDist_xy_zero_one (a b : ℤ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) (1, 0) (0, 1) =
      (distHessianDenomPoly a b * (-2 * (a : ℝ) * (b : ℝ) + (b : ℝ) / 2) -
          (b : ℝ) * (2 * (a : ℝ) - 1) *
            (-(a : ℝ) ^ 2 + (a : ℝ) / 2 + (b : ℝ) ^ 2 - (b : ℝ) / 2)) /
        (Real.sqrt 2 * (distHessianDenomPoly a b * Real.sqrt (distHessianDenomPoly a b))) := by
  have hC : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) :=
    (contDiffAt_termDist a b (p := (0, 1)) (by norm_num)).of_le (by simp)
  rw [(hC.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  let num : ℝ → ℝ := fun y ↦ (b : ℝ) / Real.sqrt y * ((a : ℝ) / Real.sqrt y - 1 / 2)
  have hs1 : HasDerivAt Real.sqrt (1 / 2) 1 := by
    simpa using Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)
  have hnum : HasDerivAt num (-(a : ℝ) * (b : ℝ) + (b : ℝ) / 4) 1 := by
    have ha : HasDerivAt (fun y ↦ (a : ℝ) / Real.sqrt y - 1 / 2) (-(a : ℝ) / 2) 1 := by
      convert ((hasDerivAt_const (1 : ℝ) (a : ℝ)).div hs1
        (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)).sub_const (1 / 2 : ℝ) using 1
      simp; ring
    have hb : HasDerivAt (fun y ↦ (b : ℝ) / Real.sqrt y) (-(b : ℝ) / 2) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (b : ℝ)).div hs1
        (by norm_num : Real.sqrt (1 : ℝ) ≠ 0) using 1
      simp; ring
    convert hb.mul ha using 1
    simp; ring
  have hres := termDist_snd_quot_deriv a b (1, 0) num (-(a : ℝ) * (b : ℝ) + (b : ℝ) / 4)
    (fun {y} hy ↦ by
      have hdiff_y : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, y) :=
        (contDiffAt_termDist a b (p := (0, y)) hy).differentiableAt (by simp)
      simpa [num] using
        (TauCeti.hasDerivAt_slice_left hdiff_y).unique (hasDerivAt_termDist_fst a b 0 hy))
    hnum
  rw [hres]
  simp only [num, Real.sqrt_one, div_one]
  ring

private lemma fderiv_fderiv_termDist_yy_zero_one (a b : ℤ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, 1) (0, 1) (0, 1) =
      (distHessianDenomPoly a b * (2 * (a : ℝ) ^ 2 - 3 * (a : ℝ) / 4 + (b : ℝ) / 4) -
          (-(a : ℝ) ^ 2 + (a : ℝ) / 2 + (b : ℝ) ^ 2 - (b : ℝ) / 2) ^ 2) /
        (Real.sqrt 2 * (distHessianDenomPoly a b * Real.sqrt (distHessianDenomPoly a b))) := by
  let num : ℝ → ℝ := fun y ↦ -(a : ℝ) / (2 * y * Real.sqrt y) * ((a : ℝ) / Real.sqrt y - 1 / 2) +
    (b : ℝ) / (2 * Real.sqrt y) * ((b : ℝ) * Real.sqrt y - 1 / 2)
  have hs1 : HasDerivAt Real.sqrt (1 / 2) 1 := by
    simpa using Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)
  have hnum : HasDerivAt num ((a : ℝ) ^ 2 - 3 * (a : ℝ) / 8 + (b : ℝ) / 8) 1 := by
    have h1 : HasDerivAt (fun y ↦ -(a : ℝ) / (2 * y * Real.sqrt y)) (3 * (a : ℝ) / 4) 1 := by
      have hden1 : HasDerivAt (fun y ↦ 2 * y * Real.sqrt y) 3 1 := by
        convert ((hasDerivAt_id (1 : ℝ)).const_mul 2).fun_mul hs1 using 1
        · funext y; simp
        · simp only [id_eq, Real.sqrt_one]; norm_num
      convert (hasDerivAt_const (1 : ℝ) (-(a : ℝ))).div hden1 (by norm_num) using 1
      simp; ring
    have h2 : HasDerivAt (fun y ↦ (a : ℝ) / Real.sqrt y - 1 / 2) (-(a : ℝ) / 2) 1 := by
      convert ((hasDerivAt_const (1 : ℝ) (a : ℝ)).div hs1
        (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)).sub_const (1 / 2 : ℝ) using 1
      simp; ring
    have h3 : HasDerivAt (fun y ↦ (b : ℝ) / (2 * Real.sqrt y)) (-(b : ℝ) / 4) 1 := by
      have hden3 : HasDerivAt (fun y ↦ 2 * Real.sqrt y) 1 1 := by
        simpa using hs1.const_mul 2
      convert (hasDerivAt_const (1 : ℝ) (b : ℝ)).div hden3 (by norm_num) using 1
      simp; ring
    have h4 : HasDerivAt (fun y ↦ (b : ℝ) * Real.sqrt y - 1 / 2) ((b : ℝ) / 2) 1 := by
      convert (hs1.const_mul (b : ℝ)).sub_const (1 / 2 : ℝ) using 1
      ring
    convert (h1.mul h2).add (h3.mul h4) using 1
    simp; ring
  have hres := termDist_snd_quot_deriv a b (0, 1) num
    ((a : ℝ) ^ 2 - 3 * (a : ℝ) / 8 + (b : ℝ) / 8)
    (fun {y} hy ↦ by
      have hdiff_y : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ termDist a b p.1 p.2) (0, y) :=
        (contDiffAt_termDist a b (p := (0, y)) hy).differentiableAt (by simp)
      simpa [num] using
        (TauCeti.hasDerivAt_slice_right hdiff_y).unique (hasDerivAt_termDist_snd a b 0 hy))
    hnum
  rw [hres]
  simp only [num, Real.sqrt_one, mul_one, div_one]
  ring

private lemma fderiv_fderiv_quadDist_sum (k l : ℤ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) v w =
      fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist k l p.1 p.2) (0, 1) v w +
        fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist (1 - l) k p.1 p.2) (0, 1) v w +
        fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist (1 - k) (1 - l) p.1 p.2) (0, 1) v w +
        fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ termDist l (1 - k) p.1 p.2) (0, 1) v w := by
  have hC (a b : ℤ) : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1),
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ termDist a b q.1 q.2) p := by
    have hop : IsOpen {p : ℝ × ℝ | 1 / 4 < p.2} := isOpen_Ioi.preimage continuous_snd
    filter_upwards [hop.eventually_mem (by norm_num)] with p hp
    exact (contDiffAt_termDist a b hp).differentiableAt (by simp)
  have hD1 (a b : ℤ) : DifferentiableAt ℝ (fderiv ℝ fun q : ℝ × ℝ ↦ termDist a b q.1 q.2) (0, 1) :=
    ((contDiffAt_termDist a b (p := (0, 1)) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hev : (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) =ᶠ[𝓝 (0, 1)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ termDist k l q.1 q.2) p +
        fderiv ℝ (fun q : ℝ × ℝ ↦ termDist (1 - l) k q.1 q.2) p +
        fderiv ℝ (fun q : ℝ × ℝ ↦ termDist (1 - k) (1 - l) q.1 q.2) p +
        fderiv ℝ (fun q : ℝ × ℝ ↦ termDist l (1 - k) q.1 q.2) p := by
    filter_upwards [hC k l, hC (1 - l) k, hC (1 - k) (1 - l), hC l (1 - k)] with p h1 h2 h3 h4
    change fderiv ℝ (fun q : ℝ × ℝ ↦ termDist k l q.1 q.2 +
      termDist (1 - l) k q.1 q.2 + termDist (1 - k) (1 - l) q.1 q.2 +
      termDist l (1 - k) q.1 q.2) p = _
    rw [fderiv_fun_add ((h1.fun_add h2).fun_add h3) h4,
      fderiv_fun_add (h1.fun_add h2) h3, fderiv_fun_add h1 h2]
  rw [hev.fderiv_eq, fderiv_fun_add (((hD1 k l).fun_add (hD1 (1 - l) k)).fun_add
      (hD1 (1 - k) (1 - l))) (hD1 l (1 - k)),
    fderiv_fun_add ((hD1 k l).fun_add (hD1 (1 - l) k)) (hD1 (1 - k) (1 - l)),
    fderiv_fun_add (hD1 k l) (hD1 (1 - l) k)]
  simp only [FunLike.coe_add, Pi.add_apply]

/-- Identification of the second Fréchet derivative of `quadDist k l` at `(0, 1)` with the
explicit Hessian entries `distHessianXX`, `distHessianXY`, and `distHessianYY`. -/
theorem fderiv_fderiv_quadDist_zero_one (k l : ℤ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) v w =
      distHessianXX k l * v.1 * w.1 + distHessianXY k l * (v.1 * w.2 + v.2 * w.1) +
        distHessianYY k l * v.2 * w.2 := by
  have hC : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) :=
    (contDiffAt_quadDist k l (p := (0, 1)) (by norm_num)).of_le (by simp)
  have hsymm := (hC.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hD_ne : distHessianDenomPoly k l ≠ 0 := (distHessianDenomPoly_pos k l).ne'
  have hsqD_ne : Real.sqrt (distHessianDenomPoly k l) ≠ 0 :=
    (Real.sqrt_pos.mpr (distHessianDenomPoly_pos k l)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hxx : fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) (1, 0) (1, 0) =
      distHessianXX k l := by
    rw [fderiv_fderiv_quadDist_sum, fderiv_fderiv_termDist_xx_zero_one,
      fderiv_fderiv_termDist_xx_zero_one, fderiv_fderiv_termDist_xx_zero_one,
      fderiv_fderiv_termDist_xx_zero_one, distHessianDenomPoly_rot, distHessianDenomPoly_rot_two,
      distHessianDenomPoly_rot_three, distHessianXX_def]
    field_simp; rw [hsq2]; push_cast; ring
  have hxy : fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) (1, 0) (0, 1) =
      distHessianXY k l := by
    rw [fderiv_fderiv_quadDist_sum, fderiv_fderiv_termDist_xy_zero_one,
      fderiv_fderiv_termDist_xy_zero_one, fderiv_fderiv_termDist_xy_zero_one,
      fderiv_fderiv_termDist_xy_zero_one, distHessianDenomPoly_rot, distHessianDenomPoly_rot_two,
      distHessianDenomPoly_rot_three, distHessianXY_def]
    field_simp; rw [distHessianDenomPoly_def]; push_cast; ring
  have hyy : fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) (0, 1) (0, 1) =
      distHessianYY k l := by
    rw [fderiv_fderiv_quadDist_sum, fderiv_fderiv_termDist_yy_zero_one,
      fderiv_fderiv_termDist_yy_zero_one, fderiv_fderiv_termDist_yy_zero_one,
      fderiv_fderiv_termDist_yy_zero_one, distHessianDenomPoly_rot, distHessianDenomPoly_rot_two,
      distHessianDenomPoly_rot_three, distHessianYY_def]
    field_simp; rw [distHessianDenomPoly_def]; push_cast; ring
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxx, hxy, hyy, hsymm]
  ring

/-- Matrix quadratic-form representation of `fderiv ℝ (fderiv ℝ (quadDist k l)) (0, 1)`. -/
theorem fderiv_fderiv_quadDist_zero_one_eq_dotProduct (k l : ℤ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) v w =
      ![v.1, v.2] ⬝ᵥ distHessianMatrix k l *ᵥ ![w.1, w.2] := by
  rw [fderiv_fderiv_quadDist_zero_one]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, distHessianMatrix_apply_zero_zero, distHessianMatrix_apply_zero_one,
    distHessianMatrix_apply_one_zero, distHessianMatrix_apply_one_one]
  ring

/-! ### 4. Determinant, Global Lower Bound, and Positive Definiteness -/

/-- Exact determinant formula `h₁(k, l) h₃(k, l) - h₂(k, l)²` for the Hessian `H(k, l)`. -/
def distHessianDet (k l : ℤ) : ℝ :=
  (19 - 192 * (k : ℝ) ^ 5 + 64 * (k : ℝ) ^ 6 - 82 * (l : ℝ) + 194 * (l : ℝ) ^ 2 -
      304 * (l : ℝ) ^ 3 + 320 * (l : ℝ) ^ 4 - 192 * (l : ℝ) ^ 5 + 64 * (l : ℝ) ^ 6 +
      64 * (k : ℝ) ^ 4 * (5 - 3 * (l : ℝ) + 3 * (l : ℝ) ^ 2) -
      16 * (k : ℝ) ^ 3 * (21 - 26 * (l : ℝ) + 24 * (l : ℝ) ^ 2) +
      2 * (k : ℝ) ^ 2 *
        (121 - 264 * (l : ℝ) + 336 * (l : ℝ) ^ 2 - 192 * (l : ℝ) ^ 3 + 96 * (l : ℝ) ^ 4) -
      2 * (k : ℝ) *
        (49 - 144 * (l : ℝ) + 216 * (l : ℝ) ^ 2 - 176 * (l : ℝ) ^ 3 + 96 * (l : ℝ) ^ 4)) /
    (8 * distHessianDenomPoly k l ^ 2)

theorem distHessianDet_def (k l : ℤ) :
    distHessianDet k l =
      (19 - 192 * (k : ℝ) ^ 5 + 64 * (k : ℝ) ^ 6 - 82 * (l : ℝ) + 194 * (l : ℝ) ^ 2 -
          304 * (l : ℝ) ^ 3 + 320 * (l : ℝ) ^ 4 - 192 * (l : ℝ) ^ 5 + 64 * (l : ℝ) ^ 6 +
          64 * (k : ℝ) ^ 4 * (5 - 3 * (l : ℝ) + 3 * (l : ℝ) ^ 2) -
          16 * (k : ℝ) ^ 3 * (21 - 26 * (l : ℝ) + 24 * (l : ℝ) ^ 2) +
          2 * (k : ℝ) ^ 2 *
            (121 - 264 * (l : ℝ) + 336 * (l : ℝ) ^ 2 - 192 * (l : ℝ) ^ 3 + 96 * (l : ℝ) ^ 4) -
          2 * (k : ℝ) *
            (49 - 144 * (l : ℝ) + 216 * (l : ℝ) ^ 2 - 176 * (l : ℝ) ^ 3 + 96 * (l : ℝ) ^ 4)) /
        (8 * distHessianDenomPoly k l ^ 2) :=
  rfl

/-- Agreement of `distHessianDet k l` with `h₁(k, l) h₃(k, l) - h₂(k, l)²`. -/
theorem distHessianDet_eq (k l : ℤ) :
    distHessianDet k l = distHessianXX k l * distHessianYY k l - distHessianXY k l ^ 2 := by
  rw [distHessianDet_def, distHessianXX_def, distHessianXY_def, distHessianYY_def]
  set D : ℝ := distHessianDenomPoly k l
  have hD_pos : 0 < D := distHessianDenomPoly_pos k l
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  rw [hsqD, hsq2, show D = 1 - 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2 - 2 * (l : ℝ) + 2 * (l : ℝ) ^ 2
    from distHessianDenomPoly_def k l]
  ring

/-- The determinant of `distHessianMatrix k l` equals `distHessianDet k l`. -/
theorem det_distHessianMatrix (k l : ℤ) :
    (distHessianMatrix k l).det = distHessianDet k l := by
  rw [Matrix.det_fin_two, distHessianMatrix_apply_zero_zero, distHessianMatrix_apply_one_one,
    distHessianMatrix_apply_zero_one, distHessianMatrix_apply_one_zero, ← sq, distHessianDet_eq]

private lemma sqrt_sub_sq_add_sub_sq_le (a₁ b₁ a₂ b₂ : ℝ) :
    Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
  have h1 : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hL : Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdot : -(a₁ * a₂ + b₁ * b₂) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    by_cases hnonneg : 0 ≤ a₁ * a₂ + b₁ * b₂
    · exact (neg_nonpos.mpr hnonneg).trans (by positivity)
    · rw [← sq_le_sq₀ (by linarith) (by positivity), mul_pow, h1, h2]
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
  rw [hL, add_pow_two, h1, h2]
  linarith

/-- Global lower bound `2 r √(4 + (x² + (y - 1)²) / y) ≤ quadDist k l x y` for all `0 < y`,
where `r = √(D(k, l) / 2)`. -/
theorem quadDist_ge_two_mul_r_sqrt_four_add (k l : ℤ) {x y : ℝ} (hy : 0 < y) :
    2 * Real.sqrt (distHessianDenomPoly k l / 2) *
        Real.sqrt (4 + (x ^ 2 + (y - 1) ^ 2) / y) ≤
      quadDist k l x y := by
  set s : ℝ := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs_sq : s ^ 2 = y := Real.sq_sqrt hy.le
  set pk : ℝ := (k : ℝ) - 1 / 2
  set pl : ℝ := (l : ℝ) - 1 / 2
  set u00 : ℝ := (pk + pl * x) / s
  set u01 : ℝ := pl * s
  set u10 : ℝ := (-pl + pk * x) / s
  set u11 : ℝ := pk * s
  have hpair1 : 2 * Real.sqrt (u00 ^ 2 + u01 ^ 2) ≤
      termDist k l x y + termDist (1 - k) (1 - l) x y := by
    have htri := sqrt_sub_sq_add_sub_sq_le
      (((k : ℝ) + (l : ℝ) * x) / s - 1 / 2) ((l : ℝ) * s - 1 / 2)
      ((((1 - k : ℤ) : ℝ) + ((1 - l : ℤ) : ℝ) * x) / s - 1 / 2) (((1 - l : ℤ) : ℝ) * s - 1 / 2)
    have hdiff_sq :
        (((k : ℝ) + (l : ℝ) * x) / s - 1 / 2 -
            ((((1 - k : ℤ) : ℝ) + ((1 - l : ℤ) : ℝ) * x) / s - 1 / 2)) ^ 2 +
          ((l : ℝ) * s - 1 / 2 - (((1 - l : ℤ) : ℝ) * s - 1 / 2)) ^ 2 =
          2 ^ 2 * (u00 ^ 2 + u01 ^ 2) := by
      simp only [u00, u01, pk, pl, Int.cast_sub, Int.cast_one]; field_simp; ring
    rw [hdiff_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at htri
    simpa [termDist_def] using htri
  have hpair2 : 2 * Real.sqrt (u10 ^ 2 + u11 ^ 2) ≤
      termDist (1 - l) k x y + termDist l (1 - k) x y := by
    have htri := sqrt_sub_sq_add_sub_sq_le
      ((((1 - l : ℤ) : ℝ) + (k : ℝ) * x) / s - 1 / 2) ((k : ℝ) * s - 1 / 2)
      (((l : ℝ) + ((1 - k : ℤ) : ℝ) * x) / s - 1 / 2) (((1 - k : ℤ) : ℝ) * s - 1 / 2)
    have hdiff_sq :
        ((((1 - l : ℤ) : ℝ) + (k : ℝ) * x) / s - 1 / 2 -
            (((l : ℝ) + ((1 - k : ℤ) : ℝ) * x) / s - 1 / 2)) ^ 2 +
          ((k : ℝ) * s - 1 / 2 - (((1 - k : ℤ) : ℝ) * s - 1 / 2)) ^ 2 =
          2 ^ 2 * (u10 ^ 2 + u11 ^ 2) := by
      simp only [u10, u11, pk, pl, Int.cast_sub, Int.cast_one]; field_simp; ring
    rw [hdiff_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at htri
    simpa [termDist_def] using htri
  set A : ℝ := u00 ^ 2 + u01 ^ 2
  set B : ℝ := u10 ^ 2 + u11 ^ 2
  have hD_eq : distHessianDenomPoly k l / 2 = pk ^ 2 + pl ^ 2 := by
    rw [distHessianDenomPoly_def]; simp only [pk, pl]; ring
  have hAB_sum : A + B = (pk ^ 2 + pl ^ 2) * (2 + (x ^ 2 + (y - 1) ^ 2) / y) := by
    simp only [A, B, u00, u01, u10, u11]; rw [← hs_sq]; field_simp; ring
  have hdet_u : u00 * u11 - u01 * u10 = pk ^ 2 + pl ^ 2 := by
    simp only [u00, u01, u10, u11]; field_simp; ring
  have hAB_prod : (pk ^ 2 + pl ^ 2) ^ 2 ≤ A * B := by
    rw [← hdet_u]
    have hlag : A * B = (u00 * u11 - u01 * u10) ^ 2 + (u00 * u10 + u01 * u11) ^ 2 := by
      simp only [A, B]; ring
    nlinarith [sq_nonneg (u00 * u10 + u01 * u11)]
  have hsqrt_prod : pk ^ 2 + pl ^ 2 ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hAB_prod
  have hsum_sq : (pk ^ 2 + pl ^ 2) * (4 + (x ^ 2 + (y - 1) ^ 2) / y) ≤
      (Real.sqrt A + Real.sqrt B) ^ 2 := by
    rw [add_pow_two, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  have hsum_ge : Real.sqrt (distHessianDenomPoly k l / 2) *
      Real.sqrt (4 + (x ^ 2 + (y - 1) ^ 2) / y) ≤ Real.sqrt A + Real.sqrt B := by
    rw [hD_eq, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_sq⟩
  rw [quadDist_def]
  linarith

/-- Strict global minimality of `quadDist k l` on the upper half-plane at `(0, 1)`. -/
theorem quadDist_zero_one_lt_of_ne (k l : ℤ) {x y : ℝ} (hy : 0 < y) (hne : (x, y) ≠ (0, 1)) :
    quadDist k l 0 1 < quadDist k l x y := by
  have hsq_pos : 0 < x ^ 2 + (y - 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : x = 0 := by nlinarith [sq_nonneg (y - 1)]
    have hy1 : y = 1 := by nlinarith [sq_nonneg x]
    exact hne (Prod.ext hx hy1)
  have hfour_lt : 4 < 4 + (x ^ 2 + (y - 1) ^ 2) / y :=
    lt_add_of_pos_right 4 (div_pos hsq_pos hy)
  have hsqrt_lt : (2 : ℝ) < Real.sqrt (4 + (x ^ 2 + (y - 1) ^ 2) / y) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    exact Real.sqrt_lt_sqrt (by norm_num) hfour_lt
  have hr_pos : 0 < Real.sqrt (distHessianDenomPoly k l / 2) :=
    Real.sqrt_pos.mpr (div_pos (distHessianDenomPoly_pos k l) two_pos)
  have hmul_lt : 4 * Real.sqrt (distHessianDenomPoly k l / 2) <
      2 * Real.sqrt (distHessianDenomPoly k l / 2) *
        Real.sqrt (4 + (x ^ 2 + (y - 1) ^ 2) / y) := by
    nlinarith
  calc quadDist k l 0 1
      = 4 * Real.sqrt (distHessianDenomPoly k l / 2) := quadDist_zero_one k l
    _ < 2 * Real.sqrt (distHessianDenomPoly k l / 2) *
          Real.sqrt (4 + (x ^ 2 + (y - 1) ^ 2) / y) := hmul_lt
    _ ≤ quadDist k l x y := quadDist_ge_two_mul_r_sqrt_four_add k l hy

/-- `(0, 1)` is a local minimum of `quadDist k l` on `ℝ × ℝ`. -/
theorem isLocalMin_quadDist_zero_one (k l : ℤ) :
    IsLocalMin (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) (0, 1) := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_Ioi.preimage continuous_snd
  filter_upwards [hopen.eventually_mem (by norm_num : (0 : ℝ) < ((0, 1) : ℝ × ℝ).2)] with p hp
  by_cases hpeq : p = (0, 1)
  · simp [hpeq]
  · exact (quadDist_zero_one_lt_of_ne k l hp hpeq).le

private lemma deriv_deriv_two_mul_sqrt_four_add {r c v2 : ℝ} (hc0 : 0 ≤ c) :
    deriv (deriv fun t : ℝ ↦ 2 * r * Real.sqrt (4 + c * t ^ 2 / (1 + t * v2))) 0 = r * c := by
  let q : ℝ → ℝ := fun t ↦ 4 + c * t ^ 2 / (1 + t * v2)
  let g : ℝ → ℝ := fun t ↦ r * c * (2 + t * v2) / ((1 + t * v2) ^ 2 * Real.sqrt (q t))
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 1 / 4 < 1 + t * v2 := by
    have hcont : Continuous fun t : ℝ ↦ 1 + t * v2 := by fun_prop
    exact (isOpen_Ioi.preimage hcont).eventually_mem (by norm_num)
  have hq_pos : ∀ {t : ℝ}, 1 / 4 < 1 + t * v2 → 0 < q t := fun {t} ht ↦ by
    have hy0 : 0 < 1 + t * v2 := by linarith
    have hdiv0 : 0 ≤ c * t ^ 2 / (1 + t * v2) := div_nonneg (mul_nonneg hc0 (sq_nonneg t)) hy0.le
    simp only [q]; linarith
  have hq_C2 : ContDiffAt ℝ 2 q 0 := by
    have hd : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + t * v2) 0 := by fun_prop
    exact contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div hd (by norm_num))
  have hf2_deriv_ev : deriv (fun t : ℝ ↦ 2 * r * Real.sqrt (q t)) =ᶠ[𝓝 0] fun t ↦ t * g t := by
    filter_upwards [hnhds] with t ht
    have h1v : 1 + t * v2 ≠ 0 := by linarith
    have hden_d : HasDerivAt (fun s : ℝ ↦ 1 + s * v2) v2 t := by
      simpa using ((hasDerivAt_id t).mul_const v2).const_add 1
    have hnum_d : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t)) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul c
    have hq_d : HasDerivAt q (c * t * (2 + t * v2) / (1 + t * v2) ^ 2) t := by
      convert (hnum_d.div hden_d h1v).const_add 4 using 1
      ring
    rw [((hq_d.sqrt (hq_pos ht).ne').const_mul (2 * r)).deriv]
    simp only [g]
    have hsq_pos : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos ht)).ne'
    field_simp
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hq0 : q 0 ≠ 0 := (hq_pos (by norm_num : (1 / 4 : ℝ) < 1 + 0 * v2)).ne'
    have hnum_g : DifferentiableAt ℝ (fun t : ℝ ↦ r * c * (2 + t * v2)) 0 := by fun_prop
    have hden_g : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t * v2) ^ 2 * Real.sqrt (q t)) 0 :=
      (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t * v2) ^ 2) 0).mul
        ((hq_C2.differentiableAt (by simp)).sqrt hq0)
    exact hnum_g.div hden_g (by simp [q])
  have hmul : HasDerivAt (fun t : ℝ ↦ t * g t) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul hg_diff.hasDerivAt
  rw [hf2_deriv_ev.deriv_eq, hmul.deriv]
  simp only [g, q, mul_zero, add_zero, zero_pow two_ne_zero, zero_div, one_mul,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  ring

/-- Uniform quadratic-form lower bound `r * (v₁² + v₂²) ≤ vᵀ H(k, l) v` for all `(k, l) : ℤ × ℤ`
and `v : ℝ × ℝ`, derived from `quadDist_ge_two_mul_r_sqrt_four_add` via the second-derivative test
at the critical minimum `(0, 1)`. -/
theorem distHessianQuadForm_ge_r (k l : ℤ) (v : ℝ × ℝ) :
    Real.sqrt (distHessianDenomPoly k l / 2) * (v.1 ^ 2 + v.2 ^ 2) ≤
      distHessianXX k l * v.1 ^ 2 + 2 * distHessianXY k l * v.1 * v.2 +
        distHessianYY k l * v.2 ^ 2 := by
  set r : ℝ := Real.sqrt (distHessianDenomPoly k l / 2)
  set c : ℝ := v.1 ^ 2 + v.2 ^ 2
  have hc0 : 0 ≤ c := by positivity
  let f1 : ℝ → ℝ := fun t ↦ quadDist k l (0 + t * v.1) (1 + t * v.2)
  let q : ℝ → ℝ := fun t ↦ 4 + c * t ^ 2 / (1 + t * v.2)
  let f2 : ℝ → ℝ := fun t ↦ 2 * r * Real.sqrt (q t)
  let diff : ℝ → ℝ := fun t ↦ f1 t - f2 t
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 1 / 4 < 1 + t * v.2 := by
    have hcont : Continuous fun t : ℝ ↦ 1 + t * v.2 := by fun_prop
    exact (isOpen_Ioi.preimage hcont).eventually_mem (by norm_num)
  have hmin : IsLocalMin diff 0 := by
    filter_upwards [hnhds] with t ht
    have hdiff0 : diff 0 = 0 := by
      simp only [diff, f1, f2, q, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, quadDist_zero_one,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
      ring
    have hy : 0 < 1 + t * v.2 := by linarith
    have hge := quadDist_ge_two_mul_r_sqrt_four_add k l (x := t * v.1) hy
    have hq_eq : 4 + ((t * v.1) ^ 2 + (1 + t * v.2 - 1) ^ 2) / (1 + t * v.2) = q t := by
      simp only [q, c]; ring_nf
    rw [hq_eq] at hge
    change diff 0 ≤ diff t
    rw [hdiff0]
    simp only [diff, f1, f2, zero_add]
    linarith
  have hq_pos : 0 < q 0 := by simp [q]
  have hf1_C2 : ContDiffAt ℝ 2 f1 0 := by
    have hC : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ quadDist k l q.1 q.2)
        ((0 : ℝ) + 0 * v.1, (1 : ℝ) + 0 * v.2) := by
      simpa using (contDiffAt_quadDist k l (p := (0, 1)) (by norm_num)).of_le
        (show ((2 : ℕ) : WithTop ℕ∞) ≤ ⊤ from le_top)
    have hlin : ContDiffAt ℝ 2 (fun t : ℝ ↦ ((0 : ℝ) + t * v.1, (1 : ℝ) + t * v.2)) 0 := by
      fun_prop
    exact hC.comp (0 : ℝ) hlin
  have hq_C2 : ContDiffAt ℝ 2 q 0 := by
    have hd : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + t * v.2) 0 := by fun_prop
    exact contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div hd (by norm_num))
  have hf2_C2 : ContDiffAt ℝ 2 f2 0 := contDiffAt_const.mul (hq_C2.sqrt hq_pos.ne')
  have hderiv2 : 0 ≤ deriv (deriv diff) 0 :=
    TauCeti.deriv_deriv_nonneg_of_isLocalMin ((hf1_C2.continuousAt).sub (hf2_C2.continuousAt)) hmin
  have hdd_diff : deriv (deriv diff) 0 = deriv (deriv f1) 0 - deriv (deriv f2) 0 := by
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f1 t :=
      (hf1_C2.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f2 t :=
      (hf2_C2.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
    have hderiv_ev : deriv diff =ᶠ[𝓝 0] fun t ↦ deriv f1 t - deriv f2 t := by
      filter_upwards [hev1, hev2] with t ht1 ht2 using deriv_fun_sub ht1 ht2
    have hd1 : DifferentiableAt ℝ (deriv f1) 0 :=
      (hf1_C2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (deriv f2) 0 :=
      (hf2_C2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hderiv_ev.deriv_eq, deriv_fun_sub hd1 hd2]
  have hf1_dd : deriv (deriv f1) 0 =
      distHessianXX k l * v.1 ^ 2 + 2 * distHessianXY k l * v.1 * v.2 +
        distHessianYY k l * v.2 ^ 2 := by
    have hC : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quadDist k l p.1 p.2) ((0, 1) + (0 : ℝ) • v) := by
      simpa using (contDiffAt_quadDist k l (p := (0, 1)) (by norm_num)).of_le
        (show ((2 : ℕ) : WithTop ℕ∞) ≤ ⊤ from le_top)
    have hline := hC.deriv_deriv_comp_add_smul
    simp only [zero_smul, add_zero] at hline
    have hf1_eq : (fun s : ℝ ↦ quadDist k l ((0, 1) + s • v).1 ((0, 1) + s • v).2) = f1 := by
      ext s; simp [f1, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [hf1_eq] at hline
    rw [hline, fderiv_fderiv_quadDist_zero_one]
    ring
  have hf2_dd : deriv (deriv f2) 0 = r * c := deriv_deriv_two_mul_sqrt_four_add hc0
  linarith

private lemma sq_le_mul_of_quadForm_nonneg {a b c : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · by_cases hb : b = 0
    · simp [hb]
    · have hbad := h (-(c + 1) / (2 * b)) 1
      have hcalc : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) * 1 + c * 1 ^ 2 =
          -1 := by
        field_simp; ring
      linarith
  · have hxy := h (-b) a
    have hcalc : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hcalc] at hxy
    have hsub : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hxy ha_pos
    linarith

private lemma hessian_shift_bounds (k l : ℤ) :
    Real.sqrt (distHessianDenomPoly k l / 2) ≤ distHessianXX k l ∧
      Real.sqrt (distHessianDenomPoly k l / 2) ≤ distHessianYY k l ∧
      distHessianXY k l ^ 2 ≤
        (distHessianXX k l - Real.sqrt (distHessianDenomPoly k l / 2)) *
          (distHessianYY k l - Real.sqrt (distHessianDenomPoly k l / 2)) := by
  have hq : ∀ x y : ℝ, 0 ≤ (distHessianXX k l - Real.sqrt (distHessianDenomPoly k l / 2)) * x ^ 2 +
      2 * distHessianXY k l * x * y +
      (distHessianYY k l - Real.sqrt (distHessianDenomPoly k l / 2)) * y ^ 2 := fun x y ↦ by
    have h := distHessianQuadForm_ge_r k l (x, y)
    linarith
  obtain ⟨h1, h3, h2⟩ := sq_le_mul_of_quadForm_nonneg hq
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h3, h2⟩

/-- For all integers `k, l`, `0 < distHessianXX k l`. -/
theorem distHessianXX_pos (k l : ℤ) : 0 < distHessianXX k l := by
  have hr : 0 < Real.sqrt (distHessianDenomPoly k l / 2) :=
    Real.sqrt_pos.mpr (div_pos (distHessianDenomPoly_pos k l) two_pos)
  exact lt_of_lt_of_le hr (hessian_shift_bounds k l).1

private lemma corner_values {k l : ℤ}
    (hk : (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1)) :
    distHessianXX k l = Real.sqrt 2 ∧ distHessianXY k l = -(1 / (2 * Real.sqrt 2)) ∧
      distHessianYY k l = 5 / (2 * Real.sqrt 2) ∧ distHessianDet k l = 19 / 8 := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [distHessianXX_def, distHessianXY_def, distHessianYY_def, distHessianDet_def,
      distHessianDenomPoly_def, Int.cast_zero, Int.cast_one] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

private lemma five_halves_le_distHessianDet_of_not_corner {k l : ℤ}
    (hc : ¬ ((k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1))) :
    (5 / 2 : ℝ) ≤ distHessianDet k l := by
  obtain ⟨h1, h3, h2⟩ := hessian_shift_bounds k l
  set r : ℝ := Real.sqrt (distHessianDenomPoly k l / 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = distHessianDenomPoly k l / 2 :=
    Real.sq_sqrt (div_pos (distHessianDenomPoly_pos k l) two_pos).le
  have hD5 : 5 ≤ distHessianDenomPoly k l := five_le_distHessianDenomPoly_of_not_corner hc
  have hdet : r ^ 2 ≤ distHessianDet k l := by
    rw [distHessianDet_eq]
    nlinarith [mul_nonneg hr0 (by linarith : 0 ≤ distHessianXX k l + distHessianYY k l - 2 * r)]
  linarith

/-- Sharp lower bound `19 / 8 ≤ distHessianDet k l` for all integers `k, l`. -/
theorem nineteen_div_eight_le_distHessianDet (k l : ℤ) : 19 / 8 ≤ distHessianDet k l := by
  by_cases hc : (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1)
  · rw [(corner_values hc).2.2.2]
  · linarith [five_halves_le_distHessianDet_of_not_corner hc]

/-- Characterization of the minimizers of `distHessianDet k l = 19 / 8`. -/
theorem distHessianDet_eq_min_iff (k l : ℤ) :
    distHessianDet k l = 19 / 8 ↔
      (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1) := by
  refine ⟨fun heq ↦ ?_, fun hc ↦ (corner_values hc).2.2.2⟩
  by_contra hc
  linarith [five_halves_le_distHessianDet_of_not_corner hc]

/-- The Hessian matrix `distHessianMatrix k l` is positive definite for all integers `k, l`. -/
theorem posDef_distHessianMatrix (k l : ℤ) : (distHessianMatrix k l).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (distHessianMatrix_isSymm k l)) fun x hx ↦ ?_
  have hr : 0 < Real.sqrt (distHessianDenomPoly k l / 2) :=
    Real.sqrt_pos.mpr (div_pos (distHessianDenomPoly_pos k l) two_pos)
  have hx_sq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]
  have hquad := distHessianQuadForm_ge_r k l (x 0, x 1)
  have hdot : star x ⬝ᵥ distHessianMatrix k l *ᵥ x =
      distHessianXX k l * x 0 ^ 2 + 2 * distHessianXY k l * x 0 * x 1 +
        distHessianYY k l * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
      distHessianMatrix_apply_zero_zero, distHessianMatrix_apply_zero_one,
      distHessianMatrix_apply_one_zero, distHessianMatrix_apply_one_one]
    ring
  rw [hdot]
  exact lt_of_lt_of_le (mul_pos hr hx_sq) hquad

/-! ### 5. Eigenvalues and Sharp Minimum Eigenvalue Bound -/

/-- Smaller eigenvalue of the `2 × 2` Hessian `distHessianMatrix k l`. -/
def distHessianMinEig (k l : ℤ) : ℝ :=
  (distHessianXX k l + distHessianYY k l -
      Real.sqrt (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
        2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)) / 2

theorem distHessianMinEig_def (k l : ℤ) :
    distHessianMinEig k l =
      (distHessianXX k l + distHessianYY k l -
          Real.sqrt (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
            2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)) / 2 :=
  rfl

/-- Larger eigenvalue of the `2 × 2` Hessian `distHessianMatrix k l`. -/
def distHessianMaxEig (k l : ℤ) : ℝ :=
  (distHessianXX k l + distHessianYY k l +
      Real.sqrt (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
        2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)) / 2

theorem distHessianMaxEig_def (k l : ℤ) :
    distHessianMaxEig k l =
      (distHessianXX k l + distHessianYY k l +
          Real.sqrt (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
            2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)) / 2 :=
  rfl

private lemma disc_nonneg (k l : ℤ) :
    0 ≤ distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
      2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2 := by
  have h : distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
      2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2 =
      (distHessianXX k l - distHessianYY k l) ^ 2 + 4 * distHessianXY k l ^ 2 := by ring
  rw [h]
  positivity

private lemma charRoot_of_pm (k l : ℤ) (s : ℝ)
    (hs : s ^ 2 = distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
      2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2) :
    (distHessianXX k l - (distHessianXX k l + distHessianYY k l + s) / 2) *
        (distHessianYY k l - (distHessianXX k l + distHessianYY k l + s) / 2) -
      distHessianXY k l ^ 2 = 0 := by
  have h1 : (distHessianXX k l - (distHessianXX k l + distHessianYY k l + s) / 2) *
      (distHessianYY k l - (distHessianXX k l + distHessianYY k l + s) / 2) -
      distHessianXY k l ^ 2 =
      (s ^ 2 - (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
        2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)) / 4 := by ring
  rw [h1, hs, sub_self, zero_div]

/-- `distHessianMinEig k l` is a root of `(h₁ - z)(h₃ - z) - h₂² = 0`. -/
theorem distHessianMinEig_is_charRoot (k l : ℤ) :
    (distHessianXX k l - distHessianMinEig k l) *
        (distHessianYY k l - distHessianMinEig k l) -
      distHessianXY k l ^ 2 = 0 := by
  rw [distHessianMinEig_def, sub_eq_add_neg]
  exact charRoot_of_pm k l _ (by rw [neg_sq, Real.sq_sqrt (disc_nonneg k l)])

/-- `distHessianMaxEig k l` is a root of `(h₁ - z)(h₃ - z) - h₂² = 0`. -/
theorem distHessianMaxEig_is_charRoot (k l : ℤ) :
    (distHessianXX k l - distHessianMaxEig k l) *
        (distHessianYY k l - distHessianMaxEig k l) -
      distHessianXY k l ^ 2 = 0 := by
  rw [distHessianMaxEig_def]
  exact charRoot_of_pm k l _ (Real.sq_sqrt (disc_nonneg k l))

private lemma isRoot_charpoly_of_charRoot (k l : ℤ) (z : ℝ)
    (hz : (distHessianXX k l - z) * (distHessianYY k l - z) - distHessianXY k l ^ 2 = 0) :
    (distHessianMatrix k l).charpoly.IsRoot z := by
  rw [Polynomial.IsRoot, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Matrix.trace_fin_two,
    distHessianMatrix_apply_zero_zero, distHessianMatrix_apply_one_one, det_distHessianMatrix,
    distHessianDet_eq]
  linear_combination hz

/-- `distHessianMinEig k l` is a root of the characteristic polynomial of `distHessianMatrix k l`.
-/
theorem isRoot_charpoly_distHessianMinEig (k l : ℤ) :
    (distHessianMatrix k l).charpoly.IsRoot (distHessianMinEig k l) :=
  isRoot_charpoly_of_charRoot k l _ (distHessianMinEig_is_charRoot k l)

/-- `distHessianMaxEig k l` is a root of the characteristic polynomial of `distHessianMatrix k l`.
-/
theorem isRoot_charpoly_distHessianMaxEig (k l : ℤ) :
    (distHessianMatrix k l).charpoly.IsRoot (distHessianMaxEig k l) :=
  isRoot_charpoly_of_charRoot k l _ (distHessianMaxEig_is_charRoot k l)

/-- Uniform lower bound `r ≤ distHessianMinEig k l` for all integers `k, l`. -/
theorem distHessianMinEig_ge_r (k l : ℤ) :
    Real.sqrt (distHessianDenomPoly k l / 2) ≤ distHessianMinEig k l := by
  obtain ⟨h1, h3, h2⟩ := hessian_shift_bounds k l
  set r : ℝ := Real.sqrt (distHessianDenomPoly k l / 2)
  have hdisc_le : distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
      2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2 ≤
      (distHessianXX k l + distHessianYY k l - 2 * r) ^ 2 := by
    nlinarith
  have hsqrt_le : Real.sqrt (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
      2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2) ≤
      distHessianXX k l + distHessianYY k l - 2 * r :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hdisc_le⟩
  rw [distHessianMinEig_def]
  linarith

private lemma corner_minEig {k l : ℤ}
    (hc : (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1)) :
    distHessianMinEig k l = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) ∧
      distHessianMaxEig k l = (9 + Real.sqrt 5) / (4 * Real.sqrt 2) := by
  obtain ⟨h1, h2, h3, _⟩ := corner_values hc
  rw [distHessianMinEig_def, distHessianMaxEig_def, h1, h2, h3]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hdisc : Real.sqrt 2 ^ 2 + 4 * (-(1 / (2 * Real.sqrt 2))) ^ 2 -
      2 * Real.sqrt 2 * (5 / (2 * Real.sqrt 2)) + (5 / (2 * Real.sqrt 2)) ^ 2 = 5 / 8 := by
    field_simp
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]
    norm_num
  have hsqrt_disc : Real.sqrt (5 / 8 : ℝ) = Real.sqrt 5 / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  rw [hdisc, hsqrt_disc]
  constructor <;> · field_simp; rw [hsq2]; ring

private lemma distHessianMinEig_gt_of_not_corner {k l : ℤ}
    (hc : ¬ ((k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1))) :
    (9 - Real.sqrt 5) / (4 * Real.sqrt 2) < distHessianMinEig k l := by
  have h5_lt : (9 : ℝ) < 5 * Real.sqrt 5 := by
    have hsq : (9 : ℝ) ^ 2 < (5 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hmul : (9 - Real.sqrt 5) < Real.sqrt (5 / 2) * (4 * Real.sqrt 2) := by
    have heq : Real.sqrt (5 / 2) * (4 * Real.sqrt 2) = 4 * Real.sqrt 5 := by
      rw [mul_comm, mul_assoc, ← Real.sqrt_mul two_pos.le]
      norm_num
    rw [heq]; linarith
  have hlt : (9 - Real.sqrt 5) / (4 * Real.sqrt 2) < Real.sqrt (5 / 2) :=
    (div_lt_iff₀ (by positivity)).mpr hmul
  have hD5 : 5 ≤ distHessianDenomPoly k l := five_le_distHessianDenomPoly_of_not_corner hc
  have hr : Real.sqrt (5 / 2) ≤ Real.sqrt (distHessianDenomPoly k l / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact lt_of_lt_of_le hlt (le_trans hr (distHessianMinEig_ge_r k l))

/-- Sharp lower bound `(9 - √5) / (4 √2) ≤ distHessianMinEig k l` for all integers `k, l`. -/
theorem distHessianMinEig_ge (k l : ℤ) :
    (9 - Real.sqrt 5) / (4 * Real.sqrt 2) ≤ distHessianMinEig k l := by
  by_cases hc : (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1)
  · rw [(corner_minEig hc).1]
  · exact (distHessianMinEig_gt_of_not_corner hc).le

/-- Characterization of the minimizers of `distHessianMinEig k l = (9 - √5) / (4 √2)`. -/
theorem distHessianMinEig_eq_min_iff (k l : ℤ) :
    distHessianMinEig k l = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) ↔
      (k = 0 ∧ l = 0) ∨ (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1) := by
  refine ⟨fun heq ↦ ?_, fun hc ↦ (corner_minEig hc).1⟩
  by_contra hc
  linarith [distHessianMinEig_gt_of_not_corner hc]

/-- Positivity of the smaller Hessian eigenvalue for all integers `k, l`. -/
theorem distHessianMinEig_pos (k l : ℤ) : 0 < distHessianMinEig k l := by
  have h5 : Real.sqrt 5 < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < (9 - Real.sqrt 5) / (4 * Real.sqrt 2) := by positivity
  exact lt_of_lt_of_le hpos (distHessianMinEig_ge k l)

/-- Ordering `distHessianMinEig k l ≤ distHessianMaxEig k l` of the two eigenvalues. -/
theorem distHessianMinEig_le_distHessianMaxEig (k l : ℤ) :
    distHessianMinEig k l ≤ distHessianMaxEig k l := by
  rw [distHessianMinEig_def, distHessianMaxEig_def]
  linarith [Real.sqrt_nonneg (distHessianXX k l ^ 2 + 4 * distHessianXY k l ^ 2 -
    2 * distHessianXX k l * distHessianYY k l + distHessianYY k l ^ 2)]

/-- Positivity of the larger Hessian eigenvalue for all integers `k, l`. -/
theorem distHessianMaxEig_pos (k l : ℤ) : 0 < distHessianMaxEig k l :=
  lt_of_lt_of_le (distHessianMinEig_pos k l) (distHessianMinEig_le_distHessianMaxEig k l)

end

end Papers.arxiv_2212_01929
