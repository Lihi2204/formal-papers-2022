module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v2,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_01929.LatticeQuotient
public import Papers.arxiv_2212_01929.ShellSymmetry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Squared-Distance Criticality, Hessian Positivity, and Shell Inequality
# (`arXiv:2212.01929`, Section 3.1)

Formalization of Section 3.1 ("Squared Distance") of Paige Helms, *An Extremal Property of the
Square Lattice* (`arXiv:2212.01929`, lines 268–374):

1. The quadruple squared-distance function `quadSqDist k l x y` summing `dist δ deepHole ^ 2`
   over the `π/2`-orbit `{(k, l), (1 - l, k), (1 - k, 1 - l), (l, 1 - k)}` in the upper-half-plane
   chart `(x, y)`, together with its closed algebraic form `quadSqDist_eq` and evaluation at
   `(0, 1)`.
2. Smoothness of `(x, y) ↦ quadSqDist k l x y` on `{y > 0}` and vanishing of both partial
   derivatives and the total differential at `(0, 1)`, showing `ℤ²` is a critical point.
3. Exact second derivatives and `2 × 2` Hessian matrix `sqHessianMatrix k l` at `(0, 1)`, its
   characteristic roots `sqHessianMinEig k l` and `sqHessianMaxEig k l`, the sharp lower bound
   `(7 - √5) / 2 ≤ sqHessianMinEig k l`, strict domination of `dist (squareLatticePoint k l)
   deepHole ^ 2` by `sqHessianMinEig k l`, and positive definiteness `posDef_sqHessianMatrix`.
4. The global squared-distance difference identity and shell lower bounds for any unimodular
   lattice `g ℤ²` (`sum_perturbedShellFinset_dist_sq_sub`,
   `sum_perturbedShellFinset_so2Quot_dist_sq_sub`,
   `sum_perturbedShellFinset_upperHalf_dist_sq_sub`, and strict increase
   `sum_squareShellFinset_dist_sq_lt_perturbed` whenever `g ≠ 1` and the shell is nonempty).

## Main declarations

- **Quadruple Squared Distance**:
  - `Papers.arxiv_2212_01929.quadSqDist`,
    `Papers.arxiv_2212_01929.quadSqDist_def`,
    `Papers.arxiv_2212_01929.quadSqDist_eq_sum_dist_sq`,
    `Papers.arxiv_2212_01929.quadSqDist_eq`,
    `Papers.arxiv_2212_01929.quadSqDist_zero_one`.
- **Smoothness & Criticality at `(0, 1)`**:
  - `Papers.arxiv_2212_01929.contDiffAt_quadSqDist`,
    `Papers.arxiv_2212_01929.hasDerivAt_quadSqDist_fst_zero_one`,
    `Papers.arxiv_2212_01929.hasDerivAt_quadSqDist_snd_zero_one`,
    `Papers.arxiv_2212_01929.fderiv_quadSqDist_zero_one`.
- **Hessian, Eigenvalues & Positive Definiteness**:
  - `Papers.arxiv_2212_01929.sqHessianDiag`,
    `Papers.arxiv_2212_01929.sqHessianDiag_def`,
    `Papers.arxiv_2212_01929.sqHessianYY`,
    `Papers.arxiv_2212_01929.sqHessianYY_def`,
    `Papers.arxiv_2212_01929.sqHessianMatrix`,
    `Papers.arxiv_2212_01929.sqHessianMatrix_def`,
    `Papers.arxiv_2212_01929.fderiv_fderiv_quadSqDist_zero_one`,
    `Papers.arxiv_2212_01929.iteratedDeriv_two_quadSqDist_fst_zero_one`,
    `Papers.arxiv_2212_01929.iteratedDeriv_two_quadSqDist_snd_zero_one`,
    `Papers.arxiv_2212_01929.sqHessianMinEig`,
    `Papers.arxiv_2212_01929.sqHessianMinEig_def`,
    `Papers.arxiv_2212_01929.sqHessianMaxEig`,
    `Papers.arxiv_2212_01929.sqHessianMaxEig_def`,
    `Papers.arxiv_2212_01929.sqHessianMinEig_is_charRoot`,
    `Papers.arxiv_2212_01929.sqHessianMaxEig_is_charRoot`,
    `Papers.arxiv_2212_01929.four_le_sqHessianDiag`,
    `Papers.arxiv_2212_01929.sqHessianDiag_eq_four_iff`,
    `Papers.arxiv_2212_01929.sqHessianMinEig_ge`,
    `Papers.arxiv_2212_01929.sqHessianMinEig_eq_min_iff`,
    `Papers.arxiv_2212_01929.dist_sq_lt_sqHessianMinEig`,
    `Papers.arxiv_2212_01929.posDef_sqHessianMatrix`.
- **Squared-Distance Shell Inequalities**:
  - `Papers.arxiv_2212_01929.quadSqDist_sub_four_mul_dist_sq_ge`,
    `Papers.arxiv_2212_01929.sum_perturbedShellFinset_dist_sq_sub`,
    `Papers.arxiv_2212_01929.sum_perturbedShellFinset_so2Quot_dist_sq_sub`,
    `Papers.arxiv_2212_01929.sum_perturbedShellFinset_upperHalf_dist_sq_sub`,
    `Papers.arxiv_2212_01929.sum_squareShellFinset_dist_sq_lt_perturbed`.

## Source correspondence

- `main.tex`, Section 3.1 (lines 285–292):
  - Quadruple squared distance `f(x, y)` — `quadSqDist`, `quadSqDist_eq_sum_dist_sq`,
    `quadSqDist_eq`, `quadSqDist_zero_one`.
- `main.tex`, Section 3.1 (lines 294–343):
  - Criticality at `(0, 1)` — `contDiffAt_quadSqDist`, `hasDerivAt_quadSqDist_fst_zero_one`,
    `hasDerivAt_quadSqDist_snd_zero_one`, `fderiv_quadSqDist_zero_one`.
- `main.tex`, Section 3.1 (lines 346–366):
  - Hessian `H(k, l)`, characteristic polynomial, eigenvalues `λ_min`, `λ_max`, sharp lower
    bound, and positive definiteness — `sqHessianDiag`, `sqHessianYY`, `sqHessianMatrix`,
    `fderiv_fderiv_quadSqDist_zero_one`, `iteratedDeriv_two_quadSqDist_fst_zero_one`,
    `iteratedDeriv_two_quadSqDist_snd_zero_one`, `sqHessianMinEig`, `sqHessianMaxEig`,
    `sqHessianMinEig_is_charRoot`, `sqHessianMaxEig_is_charRoot`, `four_le_sqHessianDiag`,
    `sqHessianDiag_eq_four_iff`, `sqHessianMinEig_ge`, `sqHessianMinEig_eq_min_iff`,
    `dist_sq_lt_sqHessianMinEig`, `posDef_sqHessianMatrix`.
- `main.tex`, Section 3.1 (lines 370–373):
  - Squared-distance shell inequality — `quadSqDist_sub_four_mul_dist_sq_ge`,
    `sum_perturbedShellFinset_dist_sq_sub`, `sum_perturbedShellFinset_so2Quot_dist_sq_sub`,
    `sum_perturbedShellFinset_upperHalf_dist_sq_sub`,
    `sum_squareShellFinset_dist_sq_lt_perturbed`.

## Formalization Notes

- In `main.tex` (Section 3.1, line 362), after defining
  `λ_min(k, l) = h_1 + (-1 - √5) / 2` and showing `min h_1 = 4`, the text writes
  `λ_min = 4 - (-1 - √5) / 2` (with a minus sign instead of a plus sign); the actual minimum
  is `4 + (-1 - √5) / 2 = (7 - √5) / 2 ≈ 2.382` (`sqHessianMinEig_ge`,
  `sqHessianMinEig_eq_min_iff`), whereas `4 - (-1 - √5) / 2 = (9 + √5) / 2` is the minimum of
  the larger eigenvalue `sqHessianMaxEig`.
- In line 366, the radius comparison still holds for the true minimum `(7 - √5) / 2 > 1 / 2`
  (indeed `dist (squareLatticePoint k l) deepHole ^ 2 < sqHessianMinEig k l` for all `k, l : ℤ`,
  proved in `dist_sq_lt_sqHessianMinEig`), though `r^2 = (k - 1/2)^2 + (l - 1/2)^2` rather than
  `k^2 + l^2`.
- In lines 368–369, the asymptotic bound `λ_min ≥ (9 - √2 + √5) / 2` and numerical evaluation
  `(4 - (-1 - √5)/2) - √(1/2) ≃ 4.9109...` carry over the sign discrepancy from line 362 and
  subtract `1 / √2`.
- In line 273, the formula for `z''` writes `[[0, -1], [-1, 0]]` instead of `[[-1, 0], [0, -1]]`
  for `R² = -I`; line 281 uses the correct coordinates `(1 - k) v₁ + (1 - l) w₁`.
- In lines 290–292, the intermediate displayed expansion of `f(x, y)` places `) 4y` after the
  first three squared terms rather than factoring `1 / (4y)` out of the remaining three terms.
  `quadSqDist` uses the exact sum of the four coordinate squared distances, and `quadSqDist_eq`
  proves the simplified algebraic identity directly.
- See `Papers/arxiv_2212_01929/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped MatrixGroups Topology

noncomputable section

/-! ### 1. Quadruple Squared Distance Function `f(x, y)` -/

/-- Sum of squared Euclidean distances from the perturbed `π/2`-orbit
`{(k, l), (1 - l, k), (1 - k, 1 - l), (l, 1 - k)}` under the upper-half-plane chart `(x, y)` to
the deep hole `(1/2, 1/2)`, written explicitly in coordinates for all `x, y : ℝ`. -/
def quadSqDist (k l : ℤ) (x y : ℝ) : ℝ :=
  ((((k : ℝ) + (l : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
      ((l : ℝ) * Real.sqrt y - 1 / 2) ^ 2) +
    ((((1 - (l : ℝ)) + (k : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
      ((k : ℝ) * Real.sqrt y - 1 / 2) ^ 2) +
    ((((1 - (k : ℝ)) + (1 - (l : ℝ)) * x) / Real.sqrt y - 1 / 2) ^ 2 +
      ((1 - (l : ℝ)) * Real.sqrt y - 1 / 2) ^ 2) +
    ((((l : ℝ) + (1 - (k : ℝ)) * x) / Real.sqrt y - 1 / 2) ^ 2 +
      ((1 - (k : ℝ)) * Real.sqrt y - 1 / 2) ^ 2)

theorem quadSqDist_def (k l : ℤ) (x y : ℝ) :
    quadSqDist k l x y =
      ((((k : ℝ) + (l : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
          ((l : ℝ) * Real.sqrt y - 1 / 2) ^ 2) +
        ((((1 - (l : ℝ)) + (k : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
          ((k : ℝ) * Real.sqrt y - 1 / 2) ^ 2) +
        ((((1 - (k : ℝ)) + (1 - (l : ℝ)) * x) / Real.sqrt y - 1 / 2) ^ 2 +
          ((1 - (l : ℝ)) * Real.sqrt y - 1 / 2) ^ 2) +
        ((((l : ℝ) + (1 - (k : ℝ)) * x) / Real.sqrt y - 1 / 2) ^ 2 +
          ((1 - (k : ℝ)) * Real.sqrt y - 1 / 2) ^ 2) :=
  rfl

private lemma dist_latticePoint_upperHalfBasisMatrix_deepHole_sq
    (x y : ℝ) (hy : 0 < y) (m n : ℤ) :
    dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) m n) deepHole ^ 2 =
      (((m : ℝ) + (n : ℝ) * x) / Real.sqrt y - 1 / 2) ^ 2 +
        ((n : ℝ) * Real.sqrt y - 1 / 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, latticePointOfMatrix_upperHalfBasisMatrix]
  simp [Real.dist_eq, sq_abs]

/-- For `0 < y`, `quadSqDist k l x y` equals the sum of squared Euclidean distances from the four
orbit points of `(k, l)` in `upperHalfBasisMatrix x y hy * ℤ²` to `deepHole`. -/
theorem quadSqDist_eq_sum_dist_sq (k l : ℤ) (x y : ℝ) (hy : 0 < y) :
    quadSqDist k l x y =
      dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) k l) deepHole ^ 2 +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - l) k) deepHole ^ 2 +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - k) (1 - l))
          deepHole ^ 2 +
        dist (latticePointOfMatrix (upperHalfBasisMatrix x y hy) l (1 - k)) deepHole ^ 2 := by
  simp only [dist_latticePoint_upperHalfBasisMatrix_deepHole_sq, quadSqDist_def]
  push_cast
  ring

/-- Closed algebraic expression for `quadSqDist k l x y` on the upper half-plane `0 < y`. -/
theorem quadSqDist_eq (k l : ℤ) (x y : ℝ) (hy : 0 < y) :
    quadSqDist k l x y =
      ((1 + x) / Real.sqrt y - 1) ^ 2 + (Real.sqrt y - 1) ^ 2 +
        (1 - 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2 - 2 * (l : ℝ) + 2 * (l : ℝ) ^ 2) *
          ((1 + x ^ 2) / y + y) := by
  rw [quadSqDist_def]
  set s : ℝ := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs_sq : s ^ 2 = y := Real.sq_sqrt hy.le
  rw [← hs_sq]
  field_simp
  ring

/-- At the standard square lattice `(x, y) = (0, 1)`, `quadSqDist k l 0 1` equals four times the
squared distance from `(k, l)` to `deepHole`. -/
theorem quadSqDist_zero_one (k l : ℤ) :
    quadSqDist k l 0 1 = 4 * dist (squareLatticePoint k l) deepHole ^ 2 := by
  rw [quadSqDist_eq k l 0 1 one_pos, dist_squareLatticePoint_deepHole_sq]
  norm_num
  ring

/-! ### 2. Smoothness and Criticality at `(0, 1)` -/

private def quadSqCoeff (k l : ℤ) : ℝ :=
  1 - 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2 - 2 * (l : ℝ) + 2 * (l : ℝ) ^ 2

private def quadSqDistSimp (k l : ℤ) (q : ℝ × ℝ) : ℝ :=
  ((1 + q.1) / Real.sqrt q.2 - 1) ^ 2 + (Real.sqrt q.2 - 1) ^ 2 +
    quadSqCoeff k l * ((1 + q.1 ^ 2) / q.2 + q.2)

private lemma quadSqDist_eventuallyEq_simp (k l : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) =ᶠ[𝓝 p] quadSqDistSimp k l := by
  have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hp
  filter_upwards [hmem] with q hq
  exact quadSqDist_eq k l q.1 q.2 hq

/-- On the upper half-plane `0 < p.2`, `q ↦ quadSqDist k l q.1 q.2` is `C^∞` at `p`. -/
theorem contDiffAt_quadSqDist (k l : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) p := by
  have hs_ne : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsqrt : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt q.2) p :=
    contDiffAt_snd.sqrt hp.ne'
  have h1 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ ((1 + q.1) / Real.sqrt q.2 - 1) ^ 2) p :=
    (((contDiffAt_const.add contDiffAt_fst).div hsqrt hs_ne).sub contDiffAt_const).pow 2
  have h2 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ (Real.sqrt q.2 - 1) ^ 2) p :=
    (hsqrt.sub contDiffAt_const).pow 2
  have h3 : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦
      quadSqCoeff k l * ((1 + q.1 ^ 2) / q.2 + q.2)) p :=
    contDiffAt_const.mul
      (((contDiffAt_const.add (contDiffAt_fst.pow 2)).div contDiffAt_snd hp.ne').add
        contDiffAt_snd)
  exact ((h1.add h2).add h3).congr_of_eventuallyEq (quadSqDist_eventuallyEq_simp k l hp)

private def quadSqDistGx (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * ((1 + q.1) / Real.sqrt q.2 - 1) / Real.sqrt q.2 + c * (2 * q.1 / q.2)

private def quadSqDistGy (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * ((1 + q.1) / Real.sqrt q.2 - 1) * (-(1 + q.1) / (2 * q.2 * Real.sqrt q.2)) +
    2 * (Real.sqrt q.2 - 1) * (1 / (2 * Real.sqrt q.2)) +
    c * (-(1 + q.1 ^ 2) / q.2 ^ 2 + 1)

private lemma quadSqDistGx_zero_one (c : ℝ) : quadSqDistGx c (0, 1) = 0 := by
  simp [quadSqDistGx]

private lemma quadSqDistGy_zero_one (c : ℝ) : quadSqDistGy c (0, 1) = 0 := by
  simp [quadSqDistGy]

private lemma hasFDerivAt_congr_fderiv {f : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ} {q : ℝ × ℝ}
    (hf : HasFDerivAt f f' q) (h : ∀ p, f' p = g' p) : HasFDerivAt f g' q := by
  rwa [← ContinuousLinearMap.ext h]

private lemma hasFDerivAt_fun_div {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ} {q : ℝ × ℝ}
    (hf : HasFDerivAt f f' q) (hg : HasFDerivAt g g' q) (hg0 : g q ≠ 0) :
    HasFDerivAt (fun p ↦ f p / g p) ((g q)⁻¹ • f' + (-f q / (g q) ^ 2) • g') q := by
  have hinv : HasFDerivAt (fun p ↦ (g p)⁻¹) (-(g q ^ 2)⁻¹ • g') q :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt q hg
  have hmul : HasFDerivAt (fun p ↦ f p * (g p)⁻¹)
      (f q • (-(g q ^ 2)⁻¹ • g') + (g q)⁻¹ • f') q := hf.fun_mul hinv
  have hfn : (fun p ↦ f p * (g p)⁻¹) = (fun p ↦ f p / g p) := by
    ext p
    exact (div_eq_mul_inv (f p) (g p)).symm
  rw [hfn] at hmul
  refine hasFDerivAt_congr_fderiv hmul fun p ↦ ?_
  simp
  ring

private lemma hasFDerivAt_fun_sq {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {q : ℝ × ℝ}
    (hf : HasFDerivAt f f' q) :
    HasFDerivAt (fun p ↦ f p ^ 2) ((2 * f q) • f') q := by
  have hsq : HasFDerivAt (fun p ↦ f p * f p) (f q • f' + f q • f') q := hf.fun_mul hf
  have hfn : (fun p ↦ f p * f p) = (fun p ↦ f p ^ 2) := by
    ext p
    exact (sq (f p)).symm
  rw [hfn] at hsq
  refine hasFDerivAt_congr_fderiv hsq fun p ↦ ?_
  simp
  ring

private lemma hasFDerivAt_quadSqDistSimp (k l : ℤ) {q : ℝ × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (quadSqDistSimp k l)
      (quadSqDistGx (quadSqCoeff k l) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        quadSqDistGy (quadSqCoeff k l) q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  set s : ℝ := Real.sqrt q.2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = q.2 := Real.sq_sqrt hq.le
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt p.2)
      ((1 / (2 * Real.sqrt q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hsnd.sqrt hq.ne'
  have hu := (hasFDerivAt_fun_div (hfst.const_add 1) hsqrt hs_ne).sub_const 1
  have hv := hsqrt.sub_const 1
  have hw := (hasFDerivAt_fun_div ((hasFDerivAt_fun_sq hfst).const_add 1) hsnd hq.ne').fun_add
    hsnd
  have htot := ((hasFDerivAt_fun_sq hu).fun_add (hasFDerivAt_fun_sq hv)).fun_add
    (hw.const_mul (quadSqCoeff k l))
  refine hasFDerivAt_congr_fderiv htot fun p ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, quadSqDistGx, quadSqDistGy]
  rw [show Real.sqrt q.2 = s from rfl, ← hs_sq]
  field_simp
  ring

private lemma fderiv_quadSqDist_eventuallyEq (k l : ℤ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) =ᶠ[𝓝 (0, 1)]
      fun q : ℝ × ℝ ↦
        quadSqDistGx (quadSqCoeff k l) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
          quadSqDistGy (quadSqCoeff k l) q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hopen : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), 0 < q.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds one_pos
  filter_upwards [hopen] with q hq
  rw [(quadSqDist_eventuallyEq_simp k l hq).fderiv_eq, (hasFDerivAt_quadSqDistSimp k l hq).fderiv]

/-- The total differential of `(x, y) ↦ quadSqDist k l x y` vanishes at `(0, 1)`. -/
theorem fderiv_quadSqDist_zero_one (k l : ℤ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) (0, 1) = 0 := by
  rw [(fderiv_quadSqDist_eventuallyEq k l).eq_of_nhds, quadSqDistGx_zero_one,
    quadSqDistGy_zero_one]
  simp

/-- The partial derivative in `x` of `quadSqDist k l x 1` vanishes at `x = 0`. -/
theorem hasDerivAt_quadSqDist_fst_zero_one (k l : ℤ) :
    HasDerivAt (fun x ↦ quadSqDist k l x 1) 0 0 := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) (0, 1) :=
    (contDiffAt_quadSqDist k l (p := (0, 1)) one_pos).differentiableAt (by simp)
  have h := TauCeti.hasDerivAt_slice_left hf
  simpa [fderiv_quadSqDist_zero_one] using h

/-- The partial derivative in `y` of `quadSqDist k l 0 y` vanishes at `y = 1`. -/
theorem hasDerivAt_quadSqDist_snd_zero_one (k l : ℤ) :
    HasDerivAt (fun y ↦ quadSqDist k l 0 y) 0 1 := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2) (0, 1) :=
    (contDiffAt_quadSqDist k l (p := (0, 1)) one_pos).differentiableAt (by simp)
  have h := TauCeti.hasDerivAt_slice_right hf
  simpa [fderiv_quadSqDist_zero_one] using h

/-! ### 3. Hessian, Eigenvalues, and Positive Definiteness -/

/-- `(x, x)` diagonal entry `h₁(k, l) = 4 (1 - k + k² - l + l²)` of the Hessian of `quadSqDist`
at `(0, 1)`. -/
def sqHessianDiag (k l : ℤ) : ℝ :=
  4 * (1 - (k : ℝ) + (k : ℝ) ^ 2 - (l : ℝ) + (l : ℝ) ^ 2)

theorem sqHessianDiag_def (k l : ℤ) :
    sqHessianDiag k l = 4 * (1 - (k : ℝ) + (k : ℝ) ^ 2 - (l : ℝ) + (l : ℝ) ^ 2) :=
  rfl

/-- `(y, y)` diagonal entry `h₃(k, l) = 3 - 4 k + 4 k² - 4 l + 4 l²` of the Hessian of
`quadSqDist` at `(0, 1)`. -/
def sqHessianYY (k l : ℤ) : ℝ :=
  3 - 4 * (k : ℝ) + 4 * (k : ℝ) ^ 2 - 4 * (l : ℝ) + 4 * (l : ℝ) ^ 2

theorem sqHessianYY_def (k l : ℤ) :
    sqHessianYY k l = 3 - 4 * (k : ℝ) + 4 * (k : ℝ) ^ 2 - 4 * (l : ℝ) + 4 * (l : ℝ) ^ 2 :=
  rfl

/-- The `2 × 2` Hessian matrix `[[h₁(k, l), -1], [-1, h₃(k, l)]]` of `quadSqDist` at `(0, 1)`. -/
def sqHessianMatrix (k l : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => sqHessianDiag k l
    | 0, 1 => -1
    | 1, 0 => -1
    | 1, 1 => sqHessianYY k l

theorem sqHessianMatrix_def (k l : ℤ) :
    sqHessianMatrix k l =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => sqHessianDiag k l
        | 0, 1 => -1
        | 1, 0 => -1
        | 1, 1 => sqHessianYY k l :=
  rfl

@[simp, grind =]
theorem sqHessianMatrix_apply_zero_zero (k l : ℤ) :
    sqHessianMatrix k l 0 0 = sqHessianDiag k l :=
  rfl

@[simp, grind =]
theorem sqHessianMatrix_apply_zero_one (k l : ℤ) : sqHessianMatrix k l 0 1 = -1 := rfl

@[simp, grind =]
theorem sqHessianMatrix_apply_one_zero (k l : ℤ) : sqHessianMatrix k l 1 0 = -1 := rfl

@[simp, grind =]
theorem sqHessianMatrix_apply_one_one (k l : ℤ) :
    sqHessianMatrix k l 1 1 = sqHessianYY k l :=
  rfl

private lemma hasFDerivAt_quadSqDistGx_zero_one (c : ℝ) :
    HasFDerivAt (quadSqDistGx c)
      ((2 + 2 * c) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 1) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
    hasFDerivAt_snd
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt p.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
    simpa using hsnd.sqrt one_ne_zero
  have hnum := ((hasFDerivAt_fun_div (hfst.const_add 1) hsqrt (by norm_num)).sub_const 1).const_mul
    2
  have hterm1 := hasFDerivAt_fun_div hnum hsqrt (by norm_num)
  have hterm2 := (hasFDerivAt_fun_div (hfst.const_mul 2) hsnd one_ne_zero).const_mul c
  have hsum := hterm1.fun_add hterm2
  refine hasFDerivAt_congr_fderiv hsum fun p ↦ ?_
  simp
  ring

private lemma hasFDerivAt_quadSqDistGy_zero_one (c : ℝ) :
    HasFDerivAt (quadSqDistGy c)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + 2 * c) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 1) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
    hasFDerivAt_snd
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt p.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
    simpa using hsnd.sqrt one_ne_zero
  have hA := ((hasFDerivAt_fun_div (hfst.const_add 1) hsqrt (by norm_num)).sub_const 1).const_mul 2
  have hB : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -(1 + p.1) / (2 * p.2 * Real.sqrt p.2)) (0, 1) := by
    fun_prop (disch := norm_num)
  have hterm1 := hA.fun_mul hB.hasFDerivAt
  have hC := (hsqrt.sub_const 1).const_mul 2
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 1 / (2 * Real.sqrt p.2)) (0, 1) := by
    fun_prop (disch := norm_num)
  have hterm2 := hC.fun_mul hD.hasFDerivAt
  have hdiv := hasFDerivAt_fun_div ((hasFDerivAt_fun_sq hfst).const_add 1).neg
    (hasFDerivAt_fun_sq hsnd) (by norm_num)
  have hterm3 := (hdiv.add_const 1).const_mul c
  have htot := (hterm1.fun_add hterm2).fun_add hterm3
  refine hasFDerivAt_congr_fderiv htot fun p ↦ ?_
  simp
  ring

/-- Exact second derivative bilinear form of `(x, y) ↦ quadSqDist k l x y` at `(0, 1)`. -/
theorem fderiv_fderiv_quadSqDist_zero_one (k l : ℤ) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2)) (0, 1) u v =
      sqHessianDiag k l * u.1 * v.1 - u.1 * v.2 - u.2 * v.1 + sqHessianYY k l * u.2 * v.2 := by
  have hGx := (hasFDerivAt_quadSqDistGx_zero_one (quadSqCoeff k l)).smul_const
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hGy := (hasFDerivAt_quadSqDistGy_zero_one (quadSqCoeff k l)).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfderiv : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ quadSqDist k l q.1 q.2)) (0, 1) =
      (((2 + 2 * quadSqCoeff k l) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 + 2 * quadSqCoeff k l) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    rw [(fderiv_quadSqDist_eventuallyEq k l).fderiv_eq, (hGx.fun_add hGy).fderiv]
  rw [hfderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    sqHessianDiag_def, sqHessianYY_def, quadSqCoeff]
  ring

/-- Second partial derivative `∂_{xx}` of `quadSqDist` at `(0, 1)` equals `sqHessianDiag k l`. -/
theorem iteratedDeriv_two_quadSqDist_fst_zero_one (k l : ℤ) :
    iteratedDeriv 2 (fun x ↦ quadSqDist k l x 1) 0 = sqHessianDiag k l := by
  let f : ℝ × ℝ → ℝ := fun q ↦ quadSqDist k l q.1 q.2
  let γ : ℝ → ℝ × ℝ := fun x ↦ ((0, 1) : ℝ × ℝ) + x • ((1, 0) : ℝ × ℝ)
  have hfun : (fun x ↦ quadSqDist k l x 1) = f ∘ γ := by
    ext x
    simp [f, γ]
  have hf : ContDiffAt ℝ 2 f (γ 0) := by
    have h0 : γ 0 = (0, 1) := by simp [γ]
    rw [h0]
    exact (contDiffAt_quadSqDist k l (p := (0, 1)) one_pos).of_le le_top
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  rw [hfun, TauCeti.iteratedDeriv_two_comp hf hγ]
  have hγ0 : γ 0 = (0, 1) := by simp [γ]
  have hd1 : deriv γ 0 = (1, 0) := by
    rw [TauCeti.deriv_const_add_smul]
  have hd2 : iteratedDeriv 2 γ 0 = 0 := by
    rw [TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply]
  rw [hγ0, hd1, hd2, fderiv_fderiv_quadSqDist_zero_one, map_zero]
  ring

/-- Second partial derivative `∂_{yy}` of `quadSqDist` at `(0, 1)` equals `sqHessianYY k l`. -/
theorem iteratedDeriv_two_quadSqDist_snd_zero_one (k l : ℤ) :
    iteratedDeriv 2 (fun y ↦ quadSqDist k l 0 y) 1 = sqHessianYY k l := by
  let f : ℝ × ℝ → ℝ := fun q ↦ quadSqDist k l q.1 q.2
  let γ : ℝ → ℝ × ℝ := fun y ↦ ((0, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ)
  have hfun : (fun y ↦ quadSqDist k l 0 y) = f ∘ γ := by
    ext y
    simp [f, γ]
  have hf : ContDiffAt ℝ 2 f (γ 1) := by
    have h1 : γ 1 = (0, 1) := by simp [γ]
    rw [h1]
    exact (contDiffAt_quadSqDist k l (p := (0, 1)) one_pos).of_le le_top
  have hγ : ContDiffAt ℝ 2 γ 1 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  rw [hfun, TauCeti.iteratedDeriv_two_comp hf hγ]
  have hγ1 : γ 1 = (0, 1) := by simp [γ]
  have hd1 : deriv γ 1 = (0, 1) := by
    rw [TauCeti.deriv_const_add_smul]
  have hd2 : iteratedDeriv 2 γ 1 = 0 := by
    rw [TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply]
  rw [hγ1, hd1, hd2, fderiv_fderiv_quadSqDist_zero_one, map_zero]
  ring

/-- Smaller eigenvalue `λ_min(k, l) = h₁(k, l) + (-1 - √5) / 2` of `sqHessianMatrix k l`. -/
def sqHessianMinEig (k l : ℤ) : ℝ :=
  sqHessianDiag k l + (-1 - Real.sqrt 5) / 2

theorem sqHessianMinEig_def (k l : ℤ) :
    sqHessianMinEig k l = sqHessianDiag k l + (-1 - Real.sqrt 5) / 2 :=
  rfl

/-- Larger eigenvalue `λ_max(k, l) = h₁(k, l) + (-1 + √5) / 2` of `sqHessianMatrix k l`. -/
def sqHessianMaxEig (k l : ℤ) : ℝ :=
  sqHessianDiag k l + (-1 + Real.sqrt 5) / 2

theorem sqHessianMaxEig_def (k l : ℤ) :
    sqHessianMaxEig k l = sqHessianDiag k l + (-1 + Real.sqrt 5) / 2 :=
  rfl

/-- `sqHessianMinEig k l` is a root of the characteristic polynomial of `sqHessianMatrix k l`. -/
theorem sqHessianMinEig_is_charRoot (k l : ℤ) :
    (sqHessianDiag k l - sqHessianMinEig k l) *
        (sqHessianYY k l - sqHessianMinEig k l) - 1 = 0 := by
  rw [sqHessianMinEig_def, sqHessianYY_def, sqHessianDiag_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- `sqHessianMaxEig k l` is a root of the characteristic polynomial of `sqHessianMatrix k l`. -/
theorem sqHessianMaxEig_is_charRoot (k l : ℤ) :
    (sqHessianDiag k l - sqHessianMaxEig k l) *
        (sqHessianYY k l - sqHessianMaxEig k l) - 1 = 0 := by
  rw [sqHessianMaxEig_def, sqHessianYY_def, sqHessianDiag_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma int_sq_sub_self_nonneg (m : ℤ) : (0 : ℤ) ≤ m ^ 2 - m := by
  by_cases hm : m ≤ 0
  · nlinarith
  · have hm1 : 1 ≤ m := by omega
    nlinarith

private lemma int_sq_sub_self_eq_zero_iff (m : ℤ) : m ^ 2 - m = 0 ↔ m = 0 ∨ m = 1 := by
  have hm : m ^ 2 - m = m * (m - 1) := by ring
  rw [hm, mul_eq_zero, sub_eq_zero]

/-- For every integer pair `(k, l)`, the Hessian diagonal entry satisfies `4 ≤ h₁(k, l)`. -/
theorem four_le_sqHessianDiag (k l : ℤ) : 4 ≤ sqHessianDiag k l := by
  rw [sqHessianDiag_def]
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 - k := by exact_mod_cast int_sq_sub_self_nonneg k
  have hl : (0 : ℝ) ≤ (l : ℝ) ^ 2 - l := by exact_mod_cast int_sq_sub_self_nonneg l
  linarith

/-- Equality `h₁(k, l) = 4` holds iff `(k, l)` is one of the four minimal-shell corners
`(0, 0), (0, 1), (1, 0), (1, 1)`. -/
theorem sqHessianDiag_eq_four_iff (k l : ℤ) :
    sqHessianDiag k l = 4 ↔
      (k, l) = (0, 0) ∨ (k, l) = (0, 1) ∨ (k, l) = (1, 0) ∨ (k, l) = (1, 1) := by
  rw [sqHessianDiag_def]
  have hk0 : (0 : ℤ) ≤ k ^ 2 - k := int_sq_sub_self_nonneg k
  have hl0 : (0 : ℤ) ≤ l ^ 2 - l := int_sq_sub_self_nonneg l
  constructor
  · intro h
    have hsumR : (((k ^ 2 - k) + (l ^ 2 - l) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hsumZ : (k ^ 2 - k) + (l ^ 2 - l) = 0 := Int.cast_injective hsumR
    have hk : k ^ 2 - k = 0 := by omega
    have hl : l ^ 2 - l = 0 := by omega
    rcases (int_sq_sub_self_eq_zero_iff k).mp hk with rfl | rfl <;>
      rcases (int_sq_sub_self_eq_zero_iff l).mp hl with rfl | rfl <;> simp
  · rintro (h | h | h | h) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp h <;> norm_num

/-- Global sharp lower bound `(7 - √5) / 2 ≤ λ_min(k, l)` on the smaller Hessian eigenvalue. -/
theorem sqHessianMinEig_ge (k l : ℤ) : (7 - Real.sqrt 5) / 2 ≤ sqHessianMinEig k l := by
  rw [sqHessianMinEig_def]
  linarith [four_le_sqHessianDiag k l]

/-- Equality `λ_min(k, l) = (7 - √5) / 2` holds iff `(k, l)` is one of `(0, 0), (0, 1), (1, 0),
(1, 1)`. -/
theorem sqHessianMinEig_eq_min_iff (k l : ℤ) :
    sqHessianMinEig k l = (7 - Real.sqrt 5) / 2 ↔
      (k, l) = (0, 0) ∨ (k, l) = (0, 1) ∨ (k, l) = (1, 0) ∨ (k, l) = (1, 1) := by
  rw [sqHessianMinEig_def, ← sqHessianDiag_eq_four_iff]
  constructor <;> intro h <;> linarith

/-- Every square lattice point `(k, l)` satisfies `dist (squareLatticePoint k l) deepHole ^ 2 <
sqHessianMinEig k l`. -/
theorem dist_sq_lt_sqHessianMinEig (k l : ℤ) :
    dist (squareLatticePoint k l) deepHole ^ 2 < sqHessianMinEig k l := by
  rw [dist_squareLatticePoint_deepHole_sq, sqHessianMinEig_def, sqHessianDiag_def]
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 - k := by exact_mod_cast int_sq_sub_self_nonneg k
  have hl : (0 : ℝ) ≤ (l : ℝ) ^ 2 - l := by exact_mod_cast int_sq_sub_self_nonneg l
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiff :
      4 * (1 - (k : ℝ) + (k : ℝ) ^ 2 - (l : ℝ) + (l : ℝ) ^ 2) + (-1 - Real.sqrt 5) / 2 -
          (((k : ℝ) - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2) =
        3 - Real.sqrt 5 / 2 + 3 * (((k : ℝ) ^ 2 - k) + ((l : ℝ) ^ 2 - l)) := by
    ring
  linarith

/-- For every `(k, l) ∈ ℤ²`, the Hessian matrix `sqHessianMatrix k l` at `(0, 1)` is positive
definite. -/
theorem posDef_sqHessianMatrix (k l : ℤ) : (sqHessianMatrix k l).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hdiag : 4 ≤ sqHessianDiag k l := four_le_sqHessianDiag k l
    have hquad : star x ⬝ᵥ (sqHessianMatrix k l *ᵥ x) =
        (sqHessianDiag k l - 1) * x 0 ^ 2 + (x 0 - x 1) ^ 2 +
          (sqHessianDiag k l - 2) * x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial,
        sqHessianMatrix_apply_zero_zero, sqHessianMatrix_apply_zero_one,
        sqHessianMatrix_apply_one_zero, sqHessianMatrix_apply_one_one, sqHessianYY_def,
        sqHessianDiag_def]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · have h0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    · have h1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-! ### 4. Global and Local Squared-Distance Shell Inequality -/

private lemma quadSqDist_sub_four_mul_dist_sq_eq (k l : ℤ) (x y : ℝ) (hy : 0 < y) :
    quadSqDist k l x y - 4 * dist (squareLatticePoint k l) deepHole ^ 2 =
      ((1 + x) / Real.sqrt y - 1) ^ 2 + (Real.sqrt y - 1) ^ 2 +
        2 * dist (squareLatticePoint k l) deepHole ^ 2 * ((x ^ 2 + (y - 1) ^ 2) / y) := by
  rw [quadSqDist_eq k l x y hy, dist_squareLatticePoint_deepHole_sq]
  have hy_ne : y ≠ 0 := hy.ne'
  field_simp
  ring

/-- Global squared-distance growth inequality for a `π/2`-orbit on the upper half-plane `0 < y`.
-/
theorem quadSqDist_sub_four_mul_dist_sq_ge (k l : ℤ) (x y : ℝ) (hy : 0 < y) :
    2 * dist (squareLatticePoint k l) deepHole ^ 2 * ((x ^ 2 + (y - 1) ^ 2) / y) ≤
      quadSqDist k l x y - 4 * dist (squareLatticePoint k l) deepHole ^ 2 := by
  rw [quadSqDist_sub_four_mul_dist_sq_eq k l x y hy]
  linarith [sq_nonneg ((1 + x) / Real.sqrt y - 1), sq_nonneg (Real.sqrt y - 1)]

private lemma latticePointOfMatrix_iwasawa (g : SL(2, ℝ)) (m n : ℤ) :
    latticePointOfMatrix g m n =
      WithLp.toLp 2 ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (latticePointOfMatrix
          (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)) m n).ofLp) := by
  ext i
  simp only [latticePointOfMatrix_def, WithLp.ofLp_toLp, mulVec_mulVec,
    iwasawaRot_mul_upperHalfBasisMatrix]

private lemma orbit_sum_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) (k l : ℤ) :
    latticePointOfMatrix (upperHalfBasisMatrix x y hy) k l +
        latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - l) k +
        latticePointOfMatrix (upperHalfBasisMatrix x y hy) (1 - k) (1 - l) +
        latticePointOfMatrix (upperHalfBasisMatrix x y hy) l (1 - k) =
      (2 : ℝ) • latticePointOfMatrix (upperHalfBasisMatrix x y hy) 1 1 := by
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      latticePointOfMatrix_upperHalfBasisMatrix] <;>
    push_cast <;> simp <;> ring

private lemma dist_rotAct_sub_dist_sq {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    dist (WithLp.toLp 2 (R *ᵥ w.ofLp)) deepHole ^ 2 - dist w deepHole ^ 2 =
      2 * inner ℝ (w - WithLp.toLp 2 (R *ᵥ w.ofLp)) deepHole := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, so2_mul_norm_eq hR w,
    inner_sub_left]
  ring

private lemma quad_dist_sq_iwasawa_eq (g : SL(2, ℝ)) (k l : ℤ) :
    dist (latticePointOfMatrix g k l) deepHole ^ 2 +
        dist (latticePointOfMatrix g (1 - l) k) deepHole ^ 2 +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole ^ 2 +
        dist (latticePointOfMatrix g l (1 - k)) deepHole ^ 2 -
      4 * dist (squareLatticePoint k l) deepHole ^ 2 =
      ‖WithLp.toLp 2 ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
            (iwasawaY_pos g)) 1 1).ofLp) - (2 : ℝ) • deepHole‖ ^ 2 +
        2 * dist (squareLatticePoint k l) deepHole ^ 2 *
          ((iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g) := by
  set R : Matrix (Fin 2) (Fin 2) ℝ := (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
  set x : ℝ := iwasawaX g
  set y : ℝ := iwasawaY g
  have hy : 0 < y := iwasawaY_pos g
  set g₀ : SL(2, ℝ) := upperHalfBasisMatrix x y hy
  set w₁ := latticePointOfMatrix g₀ k l
  set w₂ := latticePointOfMatrix g₀ (1 - l) k
  set w₃ := latticePointOfMatrix g₀ (1 - k) (1 - l)
  set w₄ := latticePointOfMatrix g₀ l (1 - k)
  set v := latticePointOfMatrix g₀ 1 1
  have hw_sum : w₁ + w₂ + w₃ + w₄ = (2 : ℝ) • v := orbit_sum_upperHalfBasisMatrix x y hy k l
  have hact_sum :
      WithLp.toLp 2 (R *ᵥ w₁.ofLp) + WithLp.toLp 2 (R *ᵥ w₂.ofLp) +
          WithLp.toLp 2 (R *ᵥ w₃.ofLp) + WithLp.toLp 2 (R *ᵥ w₄.ofLp) =
        (2 : ℝ) • WithLp.toLp 2 (R *ᵥ v.ofLp) := by
    change WithLp.toLp 2 (R *ᵥ w₁.ofLp + R *ᵥ w₂.ofLp + R *ᵥ w₃.ofLp + R *ᵥ w₄.ofLp) =
      WithLp.toLp 2 ((2 : ℝ) • (R *ᵥ v.ofLp))
    rw [← mulVec_add, ← mulVec_add, ← mulVec_add, ← mulVec_smul]
    have hof : w₁.ofLp + w₂.ofLp + w₃.ofLp + w₄.ofLp = (2 : ℝ) • v.ofLp := by
      simpa using congrArg WithLp.ofLp hw_sum
    rw [hof]
  have hd1 := dist_rotAct_sub_dist_sq hR w₁
  have hd2 := dist_rotAct_sub_dist_sq hR w₂
  have hd3 := dist_rotAct_sub_dist_sq hR w₃
  have hd4 := dist_rotAct_sub_dist_sq hR w₄
  have hinner_diff :
      inner ℝ (w₁ - WithLp.toLp 2 (R *ᵥ w₁.ofLp)) deepHole +
          inner ℝ (w₂ - WithLp.toLp 2 (R *ᵥ w₂.ofLp)) deepHole +
          inner ℝ (w₃ - WithLp.toLp 2 (R *ᵥ w₃.ofLp)) deepHole +
          inner ℝ (w₄ - WithLp.toLp 2 (R *ᵥ w₄.ofLp)) deepHole =
        2 * inner ℝ (v - WithLp.toLp 2 (R *ᵥ v.ofLp)) deepHole := by
    rw [← inner_add_left, ← inner_add_left, ← inner_add_left]
    have hvec :
        (w₁ - WithLp.toLp 2 (R *ᵥ w₁.ofLp)) + (w₂ - WithLp.toLp 2 (R *ᵥ w₂.ofLp)) +
            (w₃ - WithLp.toLp 2 (R *ᵥ w₃.ofLp)) + (w₄ - WithLp.toLp 2 (R *ᵥ w₄.ofLp)) =
          (2 : ℝ) • (v - WithLp.toLp 2 (R *ᵥ v.ofLp)) := by
      rw [smul_sub, ← hw_sum, ← hact_sum]
      abel
    rw [hvec, inner_smul_left, RCLike.conj_to_real]
  have hnorm_diff :
      ‖WithLp.toLp 2 (R *ᵥ v.ofLp) - (2 : ℝ) • deepHole‖ ^ 2 -
          ‖v - (2 : ℝ) • deepHole‖ ^ 2 =
        4 * inner ℝ (v - WithLp.toLp 2 (R *ᵥ v.ofLp)) deepHole := by
    rw [norm_sub_sq_real, norm_sub_sq_real, so2_mul_norm_eq hR v, inner_smul_right,
      inner_smul_right, inner_sub_left]
    ring
  have hv_norm :
      ‖v - (2 : ℝ) • deepHole‖ ^ 2 =
        ((1 + x) / Real.sqrt y - 1) ^ 2 + (Real.sqrt y - 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v, g₀, latticePointOfMatrix_upperHalfBasisMatrix]
  have hbase :
      dist w₁ deepHole ^ 2 + dist w₂ deepHole ^ 2 + dist w₃ deepHole ^ 2 + dist w₄ deepHole ^ 2 =
        quadSqDist k l x y :=
    (quadSqDist_eq_sum_dist_sq k l x y hy).symm
  have hsub := quadSqDist_sub_four_mul_dist_sq_eq k l x y hy
  rw [latticePointOfMatrix_iwasawa g k l, latticePointOfMatrix_iwasawa g (1 - l) k,
    latticePointOfMatrix_iwasawa g (1 - k) (1 - l), latticePointOfMatrix_iwasawa g l (1 - k)]
  change dist (WithLp.toLp 2 (R *ᵥ w₁.ofLp)) deepHole ^ 2 +
      dist (WithLp.toLp 2 (R *ᵥ w₂.ofLp)) deepHole ^ 2 +
      dist (WithLp.toLp 2 (R *ᵥ w₃.ofLp)) deepHole ^ 2 +
      dist (WithLp.toLp 2 (R *ᵥ w₄.ofLp)) deepHole ^ 2 -
      4 * dist (squareLatticePoint k l) deepHole ^ 2 =
    ‖WithLp.toLp 2 (R *ᵥ v.ofLp) - (2 : ℝ) • deepHole‖ ^ 2 +
      2 * dist (squareLatticePoint k l) deepHole ^ 2 * ((x ^ 2 + (y - 1) ^ 2) / y)
  linarith

private lemma sum_squareShellFinset_dist_sq_eq (r : ℝ) :
    ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 =
      ((squareShellCoords r).card : ℝ) * r ^ 2 := by
  have hcongr : ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 =
      ∑ _z ∈ squareShellFinset r, r ^ 2 := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [(mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_squareShellFinset]

private lemma four_mul_sum_perturbedShellFinset_dist_sq_sub_eq (g : SL(2, ℝ)) (r : ℝ) :
    4 * (∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 -
        ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2) =
      ((squareShellFinset r).card : ℝ) *
        (‖WithLp.toLp 2 ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
              (iwasawaY_pos g)) 1 1).ofLp) - (2 : ℝ) • deepHole‖ ^ 2 +
          2 * r ^ 2 * ((iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g)) := by
  rw [mul_sub, four_mul_sum_perturbedShellFinset g r (fun δ ↦ dist δ deepHole ^ 2),
    sum_squareShellFinset_dist_sq_eq]
  have hsum_base : (4 : ℝ) * (((squareShellCoords r).card : ℝ) * r ^ 2) =
      ∑ kl ∈ squareShellCoords r, 4 * dist (squareLatticePoint kl.1 kl.2) deepHole ^ 2 := by
    have hcongr : ∑ kl ∈ squareShellCoords r, 4 * dist (squareLatticePoint kl.1 kl.2) deepHole ^ 2 =
        ∑ _kl ∈ squareShellCoords r, 4 * r ^ 2 := by
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [mem_squareShellCoords_iff.mp hkl]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_base, ← Finset.sum_sub_distrib]
  have hcongr2 :
      ∑ kl ∈ squareShellCoords r,
          (dist (latticePointOfMatrix g kl.1 kl.2) deepHole ^ 2 +
            dist (latticePointOfMatrix g (1 - kl.2) kl.1) deepHole ^ 2 +
            dist (latticePointOfMatrix g (1 - kl.1) (1 - kl.2)) deepHole ^ 2 +
            dist (latticePointOfMatrix g kl.2 (1 - kl.1)) deepHole ^ 2 -
            4 * dist (squareLatticePoint kl.1 kl.2) deepHole ^ 2) =
        ∑ _kl ∈ squareShellCoords r,
          (‖WithLp.toLp 2 ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
                (iwasawaY_pos g)) 1 1).ofLp) - (2 : ℝ) • deepHole‖ ^ 2 +
            2 * r ^ 2 * ((iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g)) := by
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [quad_dist_sq_iwasawa_eq g kl.1 kl.2, mem_squareShellCoords_iff.mp hkl]
  rw [hcongr2, Finset.sum_const, nsmul_eq_mul, card_squareShellFinset]

/-- Global squared-distance shell lower bound for any `g ∈ SL(2, ℝ)` in terms of the quotient
basis distance `quotLatticeDist g`. -/
theorem sum_perturbedShellFinset_dist_sq_sub (g : SL(2, ℝ)) (r : ℝ) :
    (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 -
        ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 := by
  have hbound :
      (squareShellFinset r).card * (2 * r ^ 2 * quotLatticeDist g ^ 2) ≤
        4 * (∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 -
          ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2) := by
    rw [four_mul_sum_perturbedShellFinset_dist_sq_sub_eq]
    have hrot : 0 ≤ ‖WithLp.toLp 2 ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
          (iwasawaY_pos g)) 1 1).ofLp) - (2 : ℝ) • deepHole‖ ^ 2 :=
      sq_nonneg _
    have hq : quotLatticeDist g ^ 2 ≤
        (iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g := by
      rw [quotLatticeDist_def]
      exact latticeBasisDist_upperHalfBasisMatrix_sq_le (iwasawaX g) (iwasawaY g)
        (iwasawaY_pos g)
    have hmul : 2 * r ^ 2 * quotLatticeDist g ^ 2 ≤
        2 * r ^ 2 * ((iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have hcard : (0 : ℝ) ≤ (squareShellFinset r).card := Nat.cast_nonneg _
    nlinarith
  linarith

/-- Global squared-distance shell lower bound for any `g ∈ SL(2, ℝ)` in terms of the exact
`SO(2, ℝ)`-quotient distance `so2QuotLatticeDist g`. -/
theorem sum_perturbedShellFinset_so2Quot_dist_sq_sub (g : SL(2, ℝ)) (r : ℝ) :
    (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card * so2QuotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 -
        ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 := by
  have hpow : so2QuotLatticeDist g ^ 2 ≤ quotLatticeDist g ^ 2 :=
    pow_le_pow_left₀ (so2QuotLatticeDist_nonneg g) (so2QuotLatticeDist_le_quotLatticeDist g) 2
  have hmul :
      (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card * so2QuotLatticeDist g ^ 2 ≤
        (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card * quotLatticeDist g ^ 2 :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  exact hmul.trans (sum_perturbedShellFinset_dist_sq_sub g r)

/-- Global squared-distance shell lower bound for the upper-half-plane chart
`upperHalfBasisMatrix x y hy`. -/
theorem sum_perturbedShellFinset_upperHalf_dist_sq_sub (x y : ℝ) (hy : 0 < y) (r : ℝ) :
    (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card *
        latticeBasisDist (upperHalfBasisMatrix x y hy) ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset (upperHalfBasisMatrix x y hy) r, dist δ deepHole ^ 2 -
        ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 := by
  rw [← quotLatticeDist_upperHalfBasisMatrix x y hy]
  exact sum_perturbedShellFinset_dist_sq_sub (upperHalfBasisMatrix x y hy) r

/-- For any `g ≠ 1` in `SL(2, ℝ)` and any nonempty shell `squareShellFinset r`, the total squared
distance from `deepHole` strictly increases under perturbation by `g`. -/
theorem sum_squareShellFinset_dist_sq_lt_perturbed {g : SL(2, ℝ)} (hg : g ≠ 1) {r : ℝ}
    (hr : (squareShellFinset r).Nonempty) :
    ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2 <
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 := by
  have hr_pos : 0 < r := pos_of_squareShellFinset_nonempty hr
  have hcard_pos : (0 : ℝ) < (squareShellFinset r).card := Nat.cast_pos.mpr hr.card_pos
  by_cases hq : quotLatticeDist g = 0
  · have hg₀ : upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) = 1 := by
      rwa [quotLatticeDist_def, latticeBasisDist_eq_zero_iff] at hq
    set R : Matrix (Fin 2) (Fin 2) ℝ := (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)
    have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
    have hRg : R = (g : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hm := iwasawaRot_mul_upperHalfBasisMatrix g
      rw [hg₀, SpecialLinearGroup.coe_one, Matrix.mul_one] at hm
      exact hm
    have hR_ne : R ≠ 1 := by
      rw [hRg]
      exact Subtype.coe_injective.ne hg
    have hv_eq : latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
        (iwasawaY_pos g)) 1 1 = (2 : ℝ) • deepHole := by
      rw [hg₀, latticePointOfMatrix_one]
      ext i
      fin_cases i <;> simp
    have hfix : WithLp.toLp 2 (R *ᵥ ((2 : ℝ) • deepHole).ofLp) - (2 : ℝ) • deepHole ≠ 0 := by
      intro hzero
      have heq : WithLp.toLp 2 (R *ᵥ ((2 : ℝ) • deepHole).ofLp) = (2 : ℝ) • deepHole :=
        sub_eq_zero.mp hzero
      obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hR
      have h0 : R 0 0 + R 0 1 = 1 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
      have h1 : R 1 0 + R 1 1 = 1 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) heq
      have h00 : R 0 0 = 1 := by linarith
      have h10 : R 1 0 = 0 := by linarith
      apply hR_ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hdiag, hoff, h00, h10]
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (R *ᵥ
        (latticePointOfMatrix (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g)
          (iwasawaY_pos g)) 1 1).ofLp) - (2 : ℝ) • deepHole‖ ^ 2 := by
      rw [hv_eq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfix)
    have hnonneg : 0 ≤ 2 * r ^ 2 * ((iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g) := by
      have hy := iwasawaY_pos g
      positivity
    have hdiff_pos : 0 < 4 * (∑ δ ∈ perturbedShellFinset g r, dist δ deepHole ^ 2 -
        ∑ z ∈ squareShellFinset r, dist z deepHole ^ 2) := by
      rw [four_mul_sum_perturbedShellFinset_dist_sq_sub_eq]
      exact mul_pos hcard_pos (add_pos_of_pos_of_nonneg hnorm_pos hnonneg)
    linarith
  · have hq_pos : 0 < quotLatticeDist g ^ 2 := sq_pos_of_ne_zero hq
    have hlhs_pos :
        0 < (1 / 2 : ℝ) * r ^ 2 * (squareShellFinset r).card * quotLatticeDist g ^ 2 := by
      positivity
    have hle := sum_perturbedShellFinset_dist_sq_sub g r
    linarith

end

end Papers.arxiv_2212_01929
