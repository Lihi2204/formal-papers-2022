module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di
   Renzo, "A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
   Communications", arXiv:2203.14636 (v3), https://arxiv.org/abs/2203.14636v3. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Coplanar Maximum Likelihood 3D Localization and Cramér–Rao Lower Bounds

This module formalizes the coplanar maximum likelihood-based (CML) 3D localization method, the
closed-form maximum likelihood distance estimator, the 3D user equipment (UE) coordinate
reconstruction formulas, and the Fisher Information Matrix (FIM) and Cramér–Rao lower bound (CRLB)
derivations from `arXiv:2203.14636v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_14636.euclidDist3`,
  `Papers.arxiv_2203_14636.euclidDist3_eq_dist_euclideanSpace`, `coplanarAnchor`,
  `coplanarDist1`–`coplanarDist4`, `coplanar_distances_sq_relation`,
  `coplanar_rectangle_distances_sq_relation`: 3D Euclidean distance bridged to canonical
  `EuclideanSpace ℝ (Fin 3)`, coplanar reflecting unit set (RUS) anchors in the $y$-$z$ plane, and
  the squared-distance identity $d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$.
* `Papers.arxiv_2203_14636.mlObjective`, `estDistancePdf`,
  `estDistancePdf_le_iff_mlObjective_le`: Gaussian conditional likelihood $P(\hat{\bm{d}} \mid
  \bm{p})$ and equivalence of maximum likelihood estimation with minimizing $J$.
* `Papers.arxiv_2203_14636.mlDist1Plus`, `mlDist1Minus`, `mlDist2`, `mlDist3`, `mlDist4`,
  `hasDerivAt_coplanarMlObj_x`, `hasDerivAt_coplanarMlObj_y`, `hasDerivAt_coplanarMlObj_z`,
  `ml_stationary_d234_iff`, `ml_quartic_relation_iff`, `coplanar_ml_distance_estimation`,
  `coplanar_ml_stationary_pos_iff`, `two_mul_mlDist1Minus_sub_neg`: closed-form ML distance
  formulas, complete stationary-point derivation on `HasDerivAt` of `coplanarMlObj`, and uniqueness
  of the positive square-root branch for strictly positive distances.
* `Papers.arxiv_2203_14636.cmlCoordY`, `cmlCoordZ`, `cmlCoordX`, `cml_coordinate_recovery`:
  closed-form 3D UE coordinate reconstruction and exact recovery in the front half-space $x \ge 0$.
* `Papers.arxiv_2203_14636.hasDerivAt_euclidDist3_coord`, `estDistanceLogLikelihood`,
  `log_estDistancePdf_eq`, `hasDerivAt_estDistanceLogLikelihood_coord`,
  `hasDerivAt_partial_estDistanceLogLikelihood_coord`, `localizationFim`,
  `fisherInfoMatrix_eq_neg_expected_secondPartial`, `crlbMatrix`, `totalCrlb`,
  `posDef_localizationFim_coplanar`: log-likelihood partial derivatives, closed-form FIM
  $\bm{\Psi}$, positive definiteness, invertibility, and CRLB matrix $\bm{C} = \bm{\Psi}^{-1}$.

## Source correspondence

* `\label{sec:localization-alg}` (Section III-C): `estDistanceVec`, `mlObjective`,
  `estDistancePdf`, `estDistancePdf_le_iff_mlObjective_le`, `coplanarAnchor`,
  `coplanar_rectangle_distances_sq_relation`.
* `\label{eq:d-1}`–`\label{eq:d-4}` and `\label{eq:d total}`: `coplanarDist1`–`coplanarDist4`,
  `coplanar_distances_sq_relation`.
* `\label{theo:ML}`, `\label{eq:d-ml-1}`–`\label{eq:d-ml-4}`, `\label{eq:J_diff x}`–
  `\label{eq:d1_result}`: `mlDist1Plus`, `mlDist1Minus`, `mlDist2`, `mlDist3`, `mlDist4`,
  `hasDerivAt_coplanarMlObj_x`, `hasDerivAt_coplanarMlObj_y`, `hasDerivAt_coplanarMlObj_z`,
  `ml_stationary_d234_iff`, `ml_quartic_relation_iff`, `coplanar_ml_distance_estimation`,
  `coplanar_ml_stationary_pos_iff`, `mlDist1Plus_pos`, `two_mul_mlDist1Minus_sub_neg`.
* `\label{eq:p-esty}`–`\label{eq:p-estx}`: `cmlCoordY`, `cmlCoordZ`, `cmlCoordX`,
  `cml_coordinate_recovery`.
* `\label{theo:CRLB}`,
  and `\label{appendix:CRLB-proof}` (`\label{eq:dm}`–`\label{eq:FIM}`):
  `hasDerivAt_euclidDist3_coord`, `estDistanceLogLikelihood`, `log_estDistancePdf_eq`,
  `hasDerivAt_estDistanceLogLikelihood_coord`,
  `hasDerivAt_partial_estDistanceLogLikelihood_coord`, `localizationFim`,
  `fisherInfoMatrix_eq_neg_expected_secondPartial`, `crlbMatrix`, `totalCrlb`,
  `posDef_localizationFim_coplanar`.
* `\label{tab:paras}` (Section IV, Table I): `benchmarkUePos`,
  `benchmark_cml_and_crlb_verification`.

## Formalization Notes

* Section III-C, Eq. (44): the subtracted sum is printed over $m = 2, 4$
  instead of $m = 3, 4$; `hasDerivAt_coplanarMlObj_z` proves the exact derivative with $m = 3, 4$.
* Section III-C, Eq. (47): the middle term is printed as
  $-\frac{4 K_{13} d_1}{\hat{d}_1^3}$ instead of $-\frac{4 K_{13} d_1^3}{\hat{d}_1}$;
  `ml_quartic_relation_iff` proves the exact quartic relation.
* Section III-C, post-Theorem 1 root-selection remark: whenever $\hat{d}_m > 0$ and the negative
  branch `mlDist1Minus` is positive, $2 d_1^- - \hat{d}_1 < 0$ (`two_mul_mlDist1Minus_sub_neg`),
  so $d_2, d_4 < 0$; hence `mlDist1Plus` is the unique positive-distance branch
  (`coplanar_ml_stationary_pos_iff`).
* Appendix A, Eq. (63): the printed second partial derivative reverses the
  sign on the $(\hat{d}_m - d_m)(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j)) / d_m^3$ term
  and omits the diagonal term $\delta_{ij} (\hat{d}_m - d_m) / d_m$; both have expectation zero,
  leaving the FIM formula unchanged. Counterexamples for all items are proved in
  `Papers/arxiv_2203_14636/SourceErrata.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators Matrix
open MeasureTheory Matrix

namespace Papers.arxiv_2203_14636

/-! ### 1. Coplanar Anchor Geometry and Distance Equations -/

/-- Three-dimensional Euclidean distance $\|\bm{p} - \bm{q}\| =
((p_0 - q_0)^2 + (p_1 - q_1)^2 + (p_2 - q_2)^2)^{1/2}$ between two points in $\mathbb{R}^3$. -/
noncomputable def euclidDist3 (p q : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2)

theorem euclidDist3_def (p q : Fin 3 → ℝ) :
    euclidDist3 p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by rfl

@[simp]
theorem euclidDist3_nonneg (p q : Fin 3 → ℝ) : 0 ≤ euclidDist3 p q := Real.sqrt_nonneg _

theorem euclidDist3_comm (p q : Fin 3 → ℝ) : euclidDist3 p q = euclidDist3 q p := by
  unfold euclidDist3; congr 1; ring

@[simp]
theorem euclidDist3_self (p : Fin 3 → ℝ) : euclidDist3 p p = 0 := by simp [euclidDist3]

@[simp]
theorem sq_euclidDist3 (p q : Fin 3 → ℝ) :
    (euclidDist3 p q) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem euclidDist3_pos_of_coord_ne {p q : Fin 3 → ℝ} {i : Fin 3} (h : p i ≠ q i) :
    0 < euclidDist3 p q := by
  unfold euclidDist3
  apply Real.sqrt_pos_of_pos
  fin_cases i
  · have hsub : 0 < (p 0 - q 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    linarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
  · have hsub : 0 < (p 1 - q 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 2 - q 2)]
  · have hsub : 0 < (p 2 - q 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]

/-- `euclidDist3 p q` coincides with the canonical Euclidean distance `dist` on Mathlib's
`EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidDist3_eq_dist_euclideanSpace (p q : Fin 3 → ℝ) :
    euclidDist3 p q =
      dist ((WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3)))
        ((WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 3))) := by
  rw [EuclideanSpace.dist_eq, euclidDist3_def, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- Coordinates of the four coplanar reflecting unit sets (RUSs) in the $y$-$z$ plane:
$\bm{p}_1 = (0, 0, 0)$, $\bm{p}_2 = (0, a, 0)$, $\bm{p}_3 = (0, a, b)$, and
$\bm{p}_4 = (0, 0, b)$. -/
def coplanarAnchor (a b : ℝ) : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 0]
  | 1 => ![0, a, 0]
  | 2 => ![0, a, b]
  | 3 => ![0, 0, b]

@[simp, grind =]
theorem coplanarAnchor_zero (a b : ℝ) : coplanarAnchor a b 0 = ![0, 0, 0] := by rfl

@[simp, grind =]
theorem coplanarAnchor_one (a b : ℝ) : coplanarAnchor a b 1 = ![0, a, 0] := by rfl

@[simp, grind =]
theorem coplanarAnchor_two (a b : ℝ) : coplanarAnchor a b 2 = ![0, a, b] := by rfl

@[simp, grind =]
theorem coplanarAnchor_three (a b : ℝ) : coplanarAnchor a b 3 = ![0, 0, b] := by rfl

@[simp]
theorem coplanarAnchor_x (a b : ℝ) (m : Fin 4) : coplanarAnchor a b m 0 = 0 := by
  fin_cases m <;> rfl

/-- True distance $d_1 = (x^2 + y^2 + z^2)^{1/2}$ from $(x, y, z)$ to $(0, 0, 0)$. -/
noncomputable def coplanarDist1 (x y z : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)

/-- True distance $d_2 = (x^2 + (y - a)^2 + z^2)^{1/2}$ from $(x, y, z)$ to $(0, a, 0)$. -/
noncomputable def coplanarDist2 (a x y z : ℝ) : ℝ := Real.sqrt (x ^ 2 + (y - a) ^ 2 + z ^ 2)

/-- True distance $d_3 = (x^2 + (y - a)^2 + (z - b)^2)^{1/2}$ from $(x, y, z)$ to $(0, a, b)$. -/
noncomputable def coplanarDist3 (a b x y z : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + (y - a) ^ 2 + (z - b) ^ 2)

/-- True distance $d_4 = (x^2 + y^2 + (z - b)^2)^{1/2}$ from $(x, y, z)$ to $(0, 0, b)$. -/
noncomputable def coplanarDist4 (b x y z : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + (z - b) ^ 2)

theorem coplanarDist1_def (x y z : ℝ) :
    coplanarDist1 x y z = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by rfl

theorem coplanarDist2_def (a x y z : ℝ) :
    coplanarDist2 a x y z = Real.sqrt (x ^ 2 + (y - a) ^ 2 + z ^ 2) := by rfl

theorem coplanarDist3_def (a b x y z : ℝ) :
    coplanarDist3 a b x y z = Real.sqrt (x ^ 2 + (y - a) ^ 2 + (z - b) ^ 2) := by rfl

theorem coplanarDist4_def (b x y z : ℝ) :
    coplanarDist4 b x y z = Real.sqrt (x ^ 2 + y ^ 2 + (z - b) ^ 2) := by rfl

@[simp]
theorem sq_coplanarDist1 (x y z : ℝ) : (coplanarDist1 x y z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem sq_coplanarDist2 (a x y z : ℝ) :
    (coplanarDist2 a x y z) ^ 2 = x ^ 2 + (y - a) ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem sq_coplanarDist3 (a b x y z : ℝ) :
    (coplanarDist3 a b x y z) ^ 2 = x ^ 2 + (y - a) ^ 2 + (z - b) ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem sq_coplanarDist4 (b x y z : ℝ) :
    (coplanarDist4 b x y z) ^ 2 = x ^ 2 + y ^ 2 + (z - b) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem coplanarDist1_pos_of_x_ne_zero {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    0 < coplanarDist1 x y z :=
  Real.sqrt_pos_of_pos (by positivity [sq_pos_of_ne_zero hx])

theorem coplanarDist2_pos_of_x_ne_zero (a : ℝ) {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    0 < coplanarDist2 a x y z :=
  Real.sqrt_pos_of_pos (by positivity [sq_pos_of_ne_zero hx])

theorem coplanarDist3_pos_of_x_ne_zero (a b : ℝ) {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    0 < coplanarDist3 a b x y z :=
  Real.sqrt_pos_of_pos (by positivity [sq_pos_of_ne_zero hx])

theorem coplanarDist4_pos_of_x_ne_zero (b : ℝ) {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    0 < coplanarDist4 b x y z :=
  Real.sqrt_pos_of_pos (by positivity [sq_pos_of_ne_zero hx])

@[grind =]
theorem euclidDist3_coplanarAnchor_zero (a b x y z : ℝ) :
    euclidDist3 ![x, y, z] (coplanarAnchor a b 0) = coplanarDist1 x y z := by
  simp [euclidDist3, coplanarDist1]

@[grind =]
theorem euclidDist3_coplanarAnchor_one (a b x y z : ℝ) :
    euclidDist3 ![x, y, z] (coplanarAnchor a b 1) = coplanarDist2 a x y z := by
  simp [euclidDist3, coplanarDist2]

@[grind =]
theorem euclidDist3_coplanarAnchor_two (a b x y z : ℝ) :
    euclidDist3 ![x, y, z] (coplanarAnchor a b 2) = coplanarDist3 a b x y z := by
  simp [euclidDist3, coplanarDist3]

@[grind =]
theorem euclidDist3_coplanarAnchor_three (a b x y z : ℝ) :
    euclidDist3 ![x, y, z] (coplanarAnchor a b 3) = coplanarDist4 b x y z := by
  simp [euclidDist3, coplanarDist4]

/-- The squared distances from any point $(x, y, z) \in \mathbb{R}^3$ to the four coplanar
rectangular anchors satisfy $d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$. -/
theorem coplanar_distances_sq_relation (a b x y z : ℝ) :
    (coplanarDist1 x y z) ^ 2 + (coplanarDist3 a b x y z) ^ 2 -
      (coplanarDist2 a x y z) ^ 2 - (coplanarDist4 b x y z) ^ 2 = 0 := by
  rw [sq_coplanarDist1, sq_coplanarDist3, sq_coplanarDist2, sq_coplanarDist4]; ring

/-- British flag / relaxed-anchor identity: for any four anchors forming a rectangle
$\bm{p}_0, \bm{p}_0 + \bm{u}, \bm{p}_0 + \bm{u} + \bm{v}, \bm{p}_0 + \bm{v}$ in $\mathbb{R}^3$
(with orthogonal edge vectors $\bm{u} \cdot \bm{v} = 0$, e.g. under any translation or orthogonal
change of basis in the $y$-$z$ plane), the squared distances from any UE position $\bm{p}$ satisfy
$d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$. -/
theorem coplanar_rectangle_distances_sq_relation (p p₀ u v : Fin 3 → ℝ)
    (huv : u ⬝ᵥ v = 0) :
    (euclidDist3 p p₀) ^ 2 + (euclidDist3 p (p₀ + u + v)) ^ 2 -
      (euclidDist3 p (p₀ + u)) ^ 2 - (euclidDist3 p (p₀ + v)) ^ 2 = 0 := by
  rw [sq_euclidDist3, sq_euclidDist3, sq_euclidDist3, sq_euclidDist3]
  simp only [Pi.add_apply]
  have hdot : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using huv
  linarith [hdot]

/-! ### 2. Gaussian Distance Likelihood and Maximum Likelihood Objective -/

/-- Additive noisy distance observation vector $\hat{\bm{d}} = \bm{d} + \bm{e}$. -/
def estDistanceVec {M : ℕ} (d e : Fin M → ℝ) : Fin M → ℝ := fun m ↦ d m + e m

theorem estDistanceVec_def {M : ℕ} (d e : Fin M → ℝ) :
    estDistanceVec d e = fun m ↦ d m + e m := by rfl

@[simp, grind =]
theorem estDistanceVec_apply {M : ℕ} (d e : Fin M → ℝ) (m : Fin M) :
    estDistanceVec d e m = d m + e m := by rfl

@[simp]
theorem estDistanceVec_sub_true {M : ℕ} (d e : Fin M → ℝ) :
    estDistanceVec d e - d = e := by
  ext m
  simp [estDistanceVec]

/-- Sum-of-squares maximum likelihood objective $J = \sum_{m=1}^M (d_m - \hat{d}_m)^2$. -/
def mlObjective {M : ℕ} (d d_hat : Fin M → ℝ) : ℝ := ∑ m : Fin M, (d m - d_hat m) ^ 2

theorem mlObjective_def {M : ℕ} (d d_hat : Fin M → ℝ) :
    mlObjective d d_hat = ∑ m : Fin M, (d m - d_hat m) ^ 2 := by rfl

@[simp]
theorem mlObjective_nonneg {M : ℕ} (d d_hat : Fin M → ℝ) : 0 ≤ mlObjective d d_hat :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem mlObjective_self {M : ℕ} (d : Fin M → ℝ) : mlObjective d d = 0 := by simp [mlObjective]

/-- Evaluating the ML objective at the noisy observation vector $\hat{\bm{d}} = \bm{d} + \bm{e}$
reduces to the squared Euclidean norm of the additive error vector $\bm{e}$. -/
@[simp]
theorem mlObjective_estDistanceVec {M : ℕ} (d e : Fin M → ℝ) :
    mlObjective d (estDistanceVec d e) = ∑ m : Fin M, (e m) ^ 2 := by
  simp [mlObjective, estDistanceVec]

/-- Conditional probability density function of the estimated distance vector $\hat{\bm{d}}$ given
the UE position $\bm{p}$ under independent zero-mean Gaussian distance errors of variance
$\sigma_d^2$:
$P(\hat{\bm{d}} \mid \bm{p}) = (2\pi\sigma_d^2)^{-M/2} \exp(-J / (2\sigma_d^2))$. -/
noncomputable def estDistancePdf {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) : ℝ :=
  (2 * Real.pi * σ_d ^ 2) ^ (-(M : ℝ) / 2) *
    Real.exp (-mlObjective (fun m ↦ euclidDist3 p (p_m m)) d_hat / (2 * σ_d ^ 2))

theorem estDistancePdf_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    estDistancePdf σ_d p p_m d_hat =
      (2 * Real.pi * σ_d ^ 2) ^ (-(M : ℝ) / 2) *
        Real.exp (-mlObjective (fun m ↦ euclidDist3 p (p_m m)) d_hat / (2 * σ_d ^ 2)) := by rfl

theorem estDistancePdf_pos {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    0 < estDistancePdf σ_d p p_m d_hat := by
  unfold estDistancePdf
  have hbase : 0 < 2 * Real.pi * σ_d ^ 2 := by positivity [Real.pi_pos, sq_pos_of_ne_zero hσ]
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Maximizing the conditional Gaussian likelihood $P(\hat{\bm{d}} \mid \bm{p})$ over the UE
position $\bm{p}$ is equivalent to minimizing the sum-of-squares objective $J$. -/
theorem estDistancePdf_le_iff_mlObjective_le {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0)
    (p q : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    estDistancePdf σ_d p p_m d_hat ≤ estDistancePdf σ_d q p_m d_hat ↔
      mlObjective (fun m ↦ euclidDist3 q (p_m m)) d_hat ≤
        mlObjective (fun m ↦ euclidDist3 p (p_m m)) d_hat := by
  unfold estDistancePdf
  have hbase : 0 < 2 * Real.pi * σ_d ^ 2 := by positivity [Real.pi_pos, sq_pos_of_ne_zero hσ]
  have hpref : 0 < (2 * Real.pi * σ_d ^ 2) ^ (-(M : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  have hdenom : 0 < 2 * σ_d ^ 2 := by positivity [sq_pos_of_ne_zero hσ]
  rw [mul_le_mul_iff_right₀ hpref, Real.exp_le_exp, div_le_div_iff_of_pos_right hdenom,
    neg_le_neg_iff]

/-! ### 3. Closed-Form Maximum Likelihood Distance Estimation -/

/-- Closed-form maximum likelihood distance estimator $d_1$ with the positive square-root branch:
$d_1^+ = \frac{\hat{d}_1(\hat{d}_1^2 + \hat{d}_3^2 +
\sqrt{(\hat{d}_1^2 + \hat{d}_3^2)(\hat{d}_2^2 + \hat{d}_4^2)})}{2(\hat{d}_1^2 + \hat{d}_3^2)}$. -/
noncomputable def mlDist1Plus (d_hat1 d_hat2 d_hat3 d_hat4 : ℝ) : ℝ :=
  d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 +
    Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
    (2 * (d_hat1 ^ 2 + d_hat3 ^ 2))

/-- Closed-form maximum likelihood distance estimator $d_1$ with the negative square-root branch:
$d_1^- = \frac{\hat{d}_1(\hat{d}_1^2 + \hat{d}_3^2 -
\sqrt{(\hat{d}_1^2 + \hat{d}_3^2)(\hat{d}_2^2 + \hat{d}_4^2)})}{2(\hat{d}_1^2 + \hat{d}_3^2)}$. -/
noncomputable def mlDist1Minus (d_hat1 d_hat2 d_hat3 d_hat4 : ℝ) : ℝ :=
  d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 -
    Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
    (2 * (d_hat1 ^ 2 + d_hat3 ^ 2))

/-- Closed-form maximum likelihood expression for $d_2$ in terms of $d_1$:
$d_2 = \frac{\hat{d}_2 d_1}{2d_1 - \hat{d}_1}$. -/
noncomputable def mlDist2 (d_hat1 d_hat2 d_1 : ℝ) : ℝ := d_hat2 * d_1 / (2 * d_1 - d_hat1)

/-- Closed-form maximum likelihood expression for $d_3$ in terms of $d_1$:
$d_3 = \frac{\hat{d}_3 d_1}{\hat{d}_1}$. -/
noncomputable def mlDist3 (d_hat1 d_hat3 d_1 : ℝ) : ℝ := d_hat3 * d_1 / d_hat1

/-- Closed-form maximum likelihood expression for $d_4$ in terms of $d_1$:
$d_4 = \frac{\hat{d}_4 d_1}{2d_1 - \hat{d}_1}$. -/
noncomputable def mlDist4 (d_hat1 d_hat4 d_1 : ℝ) : ℝ := d_hat4 * d_1 / (2 * d_1 - d_hat1)

theorem mlDist1Plus_def (d_hat1 d_hat2 d_hat3 d_hat4 : ℝ) :
    mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 =
      d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 +
        Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
        (2 * (d_hat1 ^ 2 + d_hat3 ^ 2)) := by rfl

theorem mlDist1Minus_def (d_hat1 d_hat2 d_hat3 d_hat4 : ℝ) :
    mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4 =
      d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 -
        Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
        (2 * (d_hat1 ^ 2 + d_hat3 ^ 2)) := by rfl

theorem mlDist2_def (d_hat1 d_hat2 d_1 : ℝ) :
    mlDist2 d_hat1 d_hat2 d_1 = d_hat2 * d_1 / (2 * d_1 - d_hat1) := by rfl

theorem mlDist3_def (d_hat1 d_hat3 d_1 : ℝ) :
    mlDist3 d_hat1 d_hat3 d_1 = d_hat3 * d_1 / d_hat1 := by rfl

theorem mlDist4_def (d_hat1 d_hat4 d_1 : ℝ) :
    mlDist4 d_hat1 d_hat4 d_1 = d_hat4 * d_1 / (2 * d_1 - d_hat1) := by rfl

/-- Four-anchor coplanar maximum likelihood objective
$J(x, y, z) = \sum_{m=1}^4 (d_m - \hat{d}_m)^2$ expressed as a function of $(x, y, z)$. -/
noncomputable def coplanarMlObj (a b d_hat1 d_hat2 d_hat3 d_hat4 x y z : ℝ) : ℝ :=
  (coplanarDist1 x y z - d_hat1) ^ 2 + (coplanarDist2 a x y z - d_hat2) ^ 2 +
    (coplanarDist3 a b x y z - d_hat3) ^ 2 + (coplanarDist4 b x y z - d_hat4) ^ 2

theorem coplanarMlObj_eq_mlObjective (a b : ℝ) (d_hat : Fin 4 → ℝ) (x y z : ℝ) :
    coplanarMlObj a b (d_hat 0) (d_hat 1) (d_hat 2) (d_hat 3) x y z =
      mlObjective (fun m ↦ euclidDist3 ![x, y, z] (coplanarAnchor a b m)) d_hat := by
  unfold coplanarMlObj mlObjective
  rw [Fin.sum_univ_four]
  dsimp only
  rw [euclidDist3_coplanarAnchor_zero, euclidDist3_coplanarAnchor_one,
    euclidDist3_coplanarAnchor_two, euclidDist3_coplanarAnchor_three]

/-- Chain-rule helper for differentiating a squared square-root residual
$s \mapsto (\sqrt{f(s)} - \hat{d})^2$. -/
private theorem hasDerivAt_sq_sqrt_sub {f : ℝ → ℝ} {f' d_hat t : ℝ}
    (hf : HasDerivAt f f' t) (hd : Real.sqrt (f t) ≠ 0) :
    HasDerivAt (fun s ↦ (Real.sqrt (f s) - d_hat) ^ 2)
      (f' * (Real.sqrt (f t) - d_hat) / Real.sqrt (f t)) t := by
  have hft : f t ≠ 0 := fun h0 ↦ hd (by simp [h0])
  have hsq := ((hf.sqrt hft).sub_const d_hat).fun_pow 2
  convert hsq using 1
  norm_num
  field_simp [hd]

/-- Helper derivative for $s \mapsto (s - c)^2$. -/
private theorem hasDerivAt_sq_sub_const (t c : ℝ) :
    HasDerivAt (fun s ↦ (s - c) ^ 2) (2 * (t - c)) t := by
  have h := ((hasDerivAt_id' t).sub_const c).fun_pow 2
  convert h using 1
  norm_num

/-- Partial derivative of the 4-anchor ML objective $J$ with respect to $x$:
$\frac{\partial J}{\partial x} = \sum_{m=1}^4 \frac{2x(d_m - \hat{d}_m)}{d_m}$. -/
theorem hasDerivAt_coplanarMlObj_x (a b d_hat1 d_hat2 d_hat3 d_hat4 x y z : ℝ)
    (hd1 : coplanarDist1 x y z ≠ 0) (hd2 : coplanarDist2 a x y z ≠ 0)
    (hd3 : coplanarDist3 a b x y z ≠ 0) (hd4 : coplanarDist4 b x y z ≠ 0) :
    HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 s y z)
      (2 * x * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
        2 * x * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
        2 * x * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
        2 * x * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) x := by
  have hxsq : HasDerivAt (fun s ↦ s ^ 2) (2 * x) x := by simpa using (hasDerivAt_id' x).fun_pow 2
  have h1 := hasDerivAt_sq_sqrt_sub (d_hat := d_hat1)
    ((hxsq.add_const (y ^ 2)).add_const (z ^ 2)) hd1
  have h2 := hasDerivAt_sq_sqrt_sub (d_hat := d_hat2)
    ((hxsq.add_const ((y - a) ^ 2)).add_const (z ^ 2)) hd2
  have h3 := hasDerivAt_sq_sqrt_sub (d_hat := d_hat3)
    ((hxsq.add_const ((y - a) ^ 2)).add_const ((z - b) ^ 2)) hd3
  have h4 := hasDerivAt_sq_sqrt_sub (d_hat := d_hat4)
    ((hxsq.add_const (y ^ 2)).add_const ((z - b) ^ 2)) hd4
  exact ((h1.fun_add h2).fun_add h3).fun_add h4

/-- Partial derivative of the 4-anchor ML objective $J$ with respect to $y$:
$\frac{\partial J}{\partial y} = \sum_{m=1}^4 \frac{2y(d_m - \hat{d}_m)}{d_m} -
\sum_{m=2,3} \frac{2a(d_m - \hat{d}_m)}{d_m}$. -/
theorem hasDerivAt_coplanarMlObj_y (a b d_hat1 d_hat2 d_hat3 d_hat4 x y z : ℝ)
    (hd1 : coplanarDist1 x y z ≠ 0) (hd2 : coplanarDist2 a x y z ≠ 0)
    (hd3 : coplanarDist3 a b x y z ≠ 0) (hd4 : coplanarDist4 b x y z ≠ 0) :
    HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x s z)
      ((2 * y * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
        2 * y * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
        2 * y * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
        2 * y * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) -
       (2 * a * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
        2 * a * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z)) y := by
  have hysq : HasDerivAt (fun s ↦ s ^ 2) (2 * y) y := by simpa using (hasDerivAt_id' y).fun_pow 2
  have hyasq := hasDerivAt_sq_sub_const y a
  have h1 : HasDerivAt (fun s ↦ (coplanarDist1 x s z - d_hat1) ^ 2)
      (2 * y * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z) y :=
    hasDerivAt_sq_sqrt_sub ((hysq.const_add (x ^ 2)).add_const (z ^ 2)) hd1
  have h2 : HasDerivAt (fun s ↦ (coplanarDist2 a x s z - d_hat2) ^ 2)
      (2 * (y - a) * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z) y :=
    hasDerivAt_sq_sqrt_sub ((hyasq.const_add (x ^ 2)).add_const (z ^ 2)) hd2
  have h3 : HasDerivAt (fun s ↦ (coplanarDist3 a b x s z - d_hat3) ^ 2)
      (2 * (y - a) * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z) y :=
    hasDerivAt_sq_sqrt_sub ((hyasq.const_add (x ^ 2)).add_const ((z - b) ^ 2)) hd3
  have h4 : HasDerivAt (fun s ↦ (coplanarDist4 b x s z - d_hat4) ^ 2)
      (2 * y * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) y :=
    hasDerivAt_sq_sqrt_sub ((hysq.const_add (x ^ 2)).add_const ((z - b) ^ 2)) hd4
  exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by ring)

/-- Partial derivative of the 4-anchor ML objective $J$ with respect to $z$:
$\frac{\partial J}{\partial z} = \sum_{m=1}^4 \frac{2z(d_m - \hat{d}_m)}{d_m} -
\sum_{m=3,4} \frac{2b(d_m - \hat{d}_m)}{d_m}$. -/
theorem hasDerivAt_coplanarMlObj_z (a b d_hat1 d_hat2 d_hat3 d_hat4 x y z : ℝ)
    (hd1 : coplanarDist1 x y z ≠ 0) (hd2 : coplanarDist2 a x y z ≠ 0)
    (hd3 : coplanarDist3 a b x y z ≠ 0) (hd4 : coplanarDist4 b x y z ≠ 0) :
    HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x y s)
      ((2 * z * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
        2 * z * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
        2 * z * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
        2 * z * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) -
       (2 * b * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
        2 * b * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z)) z := by
  have hzsq : HasDerivAt (fun s ↦ s ^ 2) (2 * z) z := by simpa using (hasDerivAt_id' z).fun_pow 2
  have hzbsq := hasDerivAt_sq_sub_const z b
  have h1 : HasDerivAt (fun s ↦ (coplanarDist1 x y s - d_hat1) ^ 2)
      (2 * z * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z) z :=
    hasDerivAt_sq_sqrt_sub (hzsq.const_add (x ^ 2 + y ^ 2)) hd1
  have h2 : HasDerivAt (fun s ↦ (coplanarDist2 a x y s - d_hat2) ^ 2)
      (2 * z * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z) z :=
    hasDerivAt_sq_sqrt_sub (hzsq.const_add (x ^ 2 + (y - a) ^ 2)) hd2
  have h3 : HasDerivAt (fun s ↦ (coplanarDist3 a b x y s - d_hat3) ^ 2)
      (2 * (z - b) * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z) z :=
    hasDerivAt_sq_sqrt_sub (hzbsq.const_add (x ^ 2 + (y - a) ^ 2)) hd3
  have h4 : HasDerivAt (fun s ↦ (coplanarDist4 b x y s - d_hat4) ^ 2)
      (2 * (z - b) * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) z :=
    hasDerivAt_sq_sqrt_sub (hzbsq.const_add (x ^ 2 + y ^ 2)) hd4
  exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by ring)

/-- The three first-order stationary equations $\frac{\partial J}{\partial x} = 0$,
$\frac{\partial J}{\partial y} = 0$, and $\frac{\partial J}{\partial z} = 0$ hold if and only if
$d_2, d_3, d_4$ are expressed in terms of $d_1$ by `mlDist2`, `mlDist3`, and `mlDist4`. -/
theorem ml_stationary_d234_iff {x y z a b d_1 d_2 d_3 d_4 d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd1 : d_1 ≠ 0) (hd2 : d_2 ≠ 0) (hd3 : d_3 ≠ 0) (hd4 : d_4 ≠ 0)
    (hdh1 : d_hat1 ≠ 0) (h2d1 : 2 * d_1 - d_hat1 ≠ 0) :
    (2 * x * (d_1 - d_hat1) / d_1 + 2 * x * (d_2 - d_hat2) / d_2 +
        2 * x * (d_3 - d_hat3) / d_3 + 2 * x * (d_4 - d_hat4) / d_4 = 0 ∧
      (2 * y * (d_1 - d_hat1) / d_1 + 2 * y * (d_2 - d_hat2) / d_2 +
        2 * y * (d_3 - d_hat3) / d_3 + 2 * y * (d_4 - d_hat4) / d_4) -
        (2 * a * (d_2 - d_hat2) / d_2 + 2 * a * (d_3 - d_hat3) / d_3) = 0 ∧
      (2 * z * (d_1 - d_hat1) / d_1 + 2 * z * (d_2 - d_hat2) / d_2 +
        2 * z * (d_3 - d_hat3) / d_3 + 2 * z * (d_4 - d_hat4) / d_4) -
        (2 * b * (d_3 - d_hat3) / d_3 + 2 * b * (d_4 - d_hat4) / d_4) = 0) ↔
      (d_2 = mlDist2 d_hat1 d_hat2 d_1 ∧
        d_3 = mlDist3 d_hat1 d_hat3 d_1 ∧
        d_4 = mlDist4 d_hat1 d_hat4 d_1) := by
  set α1 := (d_1 - d_hat1) / d_1
  set α2 := (d_2 - d_hat2) / d_2
  set α3 := (d_3 - d_hat3) / d_3
  set α4 := (d_4 - d_hat4) / d_4
  have hlin :
      (2 * x * α1 + 2 * x * α2 + 2 * x * α3 + 2 * x * α4 = 0 ∧
        (2 * y * α1 + 2 * y * α2 + 2 * y * α3 + 2 * y * α4) - (2 * a * α2 + 2 * a * α3) = 0 ∧
        (2 * z * α1 + 2 * z * α2 + 2 * z * α3 + 2 * z * α4) - (2 * b * α3 + 2 * b * α4) = 0) ↔
      (α2 = -α1 ∧ α3 = α1 ∧ α4 = -α1) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hsum : α1 + α2 + α3 + α4 = 0 := by
        have h1' : (2 * x) * (α1 + α2 + α3 + α4) = 0 := by linarith
        exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero two_ne_zero hx)
      have h23 : α2 + α3 = 0 := by
        have h2' : (2 * a) * (α2 + α3) = (2 * y) * (α1 + α2 + α3 + α4) -
            ((2 * y * α1 + 2 * y * α2 + 2 * y * α3 + 2 * y * α4) -
              (2 * a * α2 + 2 * a * α3)) := by ring
        rw [hsum, h2, mul_zero, sub_zero] at h2'
        exact (mul_eq_zero.mp h2').resolve_left (mul_ne_zero two_ne_zero ha)
      have h34 : α3 + α4 = 0 := by
        have h3' : (2 * b) * (α3 + α4) = (2 * z) * (α1 + α2 + α3 + α4) -
            ((2 * z * α1 + 2 * z * α2 + 2 * z * α3 + 2 * z * α4) -
              (2 * b * α3 + 2 * b * α4)) := by ring
        rw [hsum, h3, mul_zero, sub_zero] at h3'
        exact (mul_eq_zero.mp h3').resolve_left (mul_ne_zero two_ne_zero hb)
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hα2, hα3, hα4⟩
      rw [hα2, hα3, hα4]
      refine ⟨by ring, by ring, by ring⟩
  simp only [mul_div_assoc]
  rw [hlin]
  have hα2 : α2 = -α1 ↔ d_2 = mlDist2 d_hat1 d_hat2 d_1 := by
    dsimp [α1, α2, mlDist2]
    have hneg : -((d_1 - d_hat1) / d_1) = (d_hat1 - d_1) / d_1 := by ring
    rw [hneg, div_eq_div_iff hd2 hd1, eq_div_iff h2d1]
    constructor <;> intro h <;> linarith
  have hα3 : α3 = α1 ↔ d_3 = mlDist3 d_hat1 d_hat3 d_1 := by
    dsimp [α1, α3, mlDist3]
    rw [div_eq_div_iff hd3 hd1, eq_div_iff hdh1]
    constructor <;> intro h <;> linarith
  have hα4 : α4 = -α1 ↔ d_4 = mlDist4 d_hat1 d_hat4 d_1 := by
    dsimp [α1, α4, mlDist4]
    have hneg : -((d_1 - d_hat1) / d_1) = (d_hat1 - d_1) / d_1 := by ring
    rw [hneg, div_eq_div_iff hd4 hd1, eq_div_iff h2d1]
    constructor <;> intro h <;> linarith
  rw [hα2, hα3, hα4]

/-- Substituting $d_2 = \mathrm{mlDist2}$, $d_3 = \mathrm{mlDist3}$, and $d_4 = \mathrm{mlDist4}$
into $d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$ yields the quartic equation
$\frac{4 K_{13} d_1^4}{\hat{d}_1^2} - \frac{4 K_{13} d_1^3}{\hat{d}_1} +
(K_{13} - K_{24}) d_1^2 = 0$ with $K_{13} = \hat{d}_1^2 + \hat{d}_3^2$ and
$K_{24} = \hat{d}_2^2 + \hat{d}_4^2$, whose nonzero solutions are `mlDist1Plus` and
`mlDist1Minus`. -/
theorem ml_quartic_relation_iff {d_1 d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hd1 : d_1 ≠ 0) (hdh1 : d_hat1 ≠ 0) (h2d1 : 2 * d_1 - d_hat1 ≠ 0) :
    let d_2 := mlDist2 d_hat1 d_hat2 d_1
    let d_3 := mlDist3 d_hat1 d_hat3 d_1
    let d_4 := mlDist4 d_hat1 d_hat4 d_1
    let K_13 := d_hat1 ^ 2 + d_hat3 ^ 2
    let K_24 := d_hat2 ^ 2 + d_hat4 ^ 2
    (d_1 ^ 2 + d_3 ^ 2 - d_2 ^ 2 - d_4 ^ 2 = 0 ↔
      4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 = 0) ∧
    (4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 = 0 ↔
      (d_1 = mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 ∨
        d_1 = mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4)) := by
  dsimp only
  set K_13 := d_hat1 ^ 2 + d_hat3 ^ 2
  set K_24 := d_hat2 ^ 2 + d_hat4 ^ 2
  have hK13_pos : 0 < K_13 := by positivity [sq_pos_of_ne_zero hdh1, sq_nonneg d_hat3]
  have hK13_ne : K_13 ≠ 0 := hK13_pos.ne'
  have hK24_nonneg : 0 ≤ K_24 := by positivity
  have hstep1 :
      (2 * d_1 - d_hat1) ^ 2 *
        (d_1 ^ 2 + (mlDist3 d_hat1 d_hat3 d_1) ^ 2 -
          (mlDist2 d_hat1 d_hat2 d_1) ^ 2 - (mlDist4 d_hat1 d_hat4 d_1) ^ 2) =
      4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 := by
    dsimp [mlDist2, mlDist3, mlDist4, K_13, K_24]
    field_simp [hdh1, h2d1]
    ring
  have hiff1 :
      d_1 ^ 2 + (mlDist3 d_hat1 d_hat3 d_1) ^ 2 -
        (mlDist2 d_hat1 d_hat2 d_1) ^ 2 - (mlDist4 d_hat1 d_hat4 d_1) ^ 2 = 0 ↔
      4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 = 0 := by
    rw [← hstep1, mul_eq_zero, or_iff_right (pow_ne_zero 2 h2d1)]
  have hsq_sqrt : (Real.sqrt (K_13 * K_24)) ^ 2 = K_13 * K_24 :=
    Real.sq_sqrt (mul_nonneg hK13_pos.le hK24_nonneg)
  have hfactor :
      4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 =
      (4 * K_13 * d_1 ^ 2 / d_hat1 ^ 2) *
        (d_1 - mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4) *
        (d_1 - mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) := by
    unfold mlDist1Plus mlDist1Minus
    change 4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 =
      (4 * K_13 * d_1 ^ 2 / d_hat1 ^ 2) *
        (d_1 - d_hat1 * (K_13 + Real.sqrt (K_13 * K_24)) / (2 * K_13)) *
        (d_1 - d_hat1 * (K_13 - Real.sqrt (K_13 * K_24)) / (2 * K_13))
    have hcalc :
        (4 * K_13 * d_1 ^ 2 / d_hat1 ^ 2) *
          (d_1 - d_hat1 * (K_13 + Real.sqrt (K_13 * K_24)) / (2 * K_13)) *
          (d_1 - d_hat1 * (K_13 - Real.sqrt (K_13 * K_24)) / (2 * K_13)) =
        4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
          (K_13 ^ 2 - (Real.sqrt (K_13 * K_24)) ^ 2) * d_1 ^ 2 / K_13 := by
      field_simp [hdh1, hK13_ne]
      ring
    rw [hcalc, hsq_sqrt]
    field_simp [hdh1, hK13_ne]
  have hlead : 4 * K_13 * d_1 ^ 2 / d_hat1 ^ 2 ≠ 0 := by
    positivity [hK13_pos, sq_pos_of_ne_zero hd1, sq_pos_of_ne_zero hdh1]
  have hiff2 :
      4 * K_13 * d_1 ^ 4 / d_hat1 ^ 2 - 4 * K_13 * d_1 ^ 3 / d_hat1 +
        (K_13 - K_24) * d_1 ^ 2 = 0 ↔
      (d_1 = mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 ∨
        d_1 = mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) := by
    rw [hfactor, mul_assoc, mul_eq_zero, or_iff_right hlead, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨hiff1, hiff2⟩

/-- Closed-form maximum likelihood distance estimation theorem for four coplanar anchors: the
first-order ML stationary equations $\frac{\partial J}{\partial x} = \frac{\partial J}{\partial y}
= \frac{\partial J}{\partial z} = 0$ and the coplanar squared-distance relation
$d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$ hold if and only if $d_1$ is given by `mlDist1Plus` or
`mlDist1Minus` and $d_2, d_3, d_4$ are given by `mlDist2`, `mlDist3`, `mlDist4`. -/
theorem coplanar_ml_distance_estimation
    {x y z a b d_1 d_2 d_3 d_4 d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd1 : d_1 ≠ 0) (hd2 : d_2 ≠ 0) (hd3 : d_3 ≠ 0) (hd4 : d_4 ≠ 0)
    (hdh1 : d_hat1 ≠ 0) (h2d1 : 2 * d_1 - d_hat1 ≠ 0) :
    ((2 * x * (d_1 - d_hat1) / d_1 + 2 * x * (d_2 - d_hat2) / d_2 +
        2 * x * (d_3 - d_hat3) / d_3 + 2 * x * (d_4 - d_hat4) / d_4 = 0 ∧
      (2 * y * (d_1 - d_hat1) / d_1 + 2 * y * (d_2 - d_hat2) / d_2 +
        2 * y * (d_3 - d_hat3) / d_3 + 2 * y * (d_4 - d_hat4) / d_4) -
        (2 * a * (d_2 - d_hat2) / d_2 + 2 * a * (d_3 - d_hat3) / d_3) = 0 ∧
      (2 * z * (d_1 - d_hat1) / d_1 + 2 * z * (d_2 - d_hat2) / d_2 +
        2 * z * (d_3 - d_hat3) / d_3 + 2 * z * (d_4 - d_hat4) / d_4) -
        (2 * b * (d_3 - d_hat3) / d_3 + 2 * b * (d_4 - d_hat4) / d_4) = 0) ∧
      d_1 ^ 2 + d_3 ^ 2 - d_2 ^ 2 - d_4 ^ 2 = 0) ↔
    ((d_1 = mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 ∨
      d_1 = mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) ∧
      d_2 = mlDist2 d_hat1 d_hat2 d_1 ∧
      d_3 = mlDist3 d_hat1 d_hat3 d_1 ∧
      d_4 = mlDist4 d_hat1 d_hat4 d_1) := by
  rw [ml_stationary_d234_iff hx ha hb hd1 hd2 hd3 hd4 hdh1 h2d1]
  have hq := ml_quartic_relation_iff (d_hat2 := d_hat2) (d_hat3 := d_hat3) (d_hat4 := d_hat4)
    hd1 hdh1 h2d1
  constructor
  · rintro ⟨⟨rfl, rfl, rfl⟩, hrel⟩
    exact ⟨(hq.1.trans hq.2).mp hrel, rfl, rfl, rfl⟩
  · rintro ⟨hd1_or, rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl, rfl⟩, (hq.1.trans hq.2).mpr hd1_or⟩

/-- When $\hat{d}_1 > 0$, the positive-branch root `mlDist1Plus` is strictly positive, so at least
one root of the ML quartic for $d_1$ is always strictly positive. -/
theorem mlDist1Plus_pos {d_hat1 : ℝ} (hdh1 : 0 < d_hat1) (d_hat2 d_hat3 d_hat4 : ℝ) :
    0 < mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 := by
  unfold mlDist1Plus
  have hK13 : 0 < d_hat1 ^ 2 + d_hat3 ^ 2 := by positivity
  have hsqrt : 0 ≤ Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) :=
    Real.sqrt_nonneg _
  positivity

/-- When $\hat{d}_1 > 0$ and $\hat{d}_2^2 + \hat{d}_4^2 > 0$, the positive-branch root $d_1^+$
satisfies $2 d_1^+ - \hat{d}_1 > 0$. -/
theorem two_mul_mlDist1Plus_sub_pos {d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hdh1 : 0 < d_hat1) (hK24 : 0 < d_hat2 ^ 2 + d_hat4 ^ 2) :
    0 < 2 * mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 - d_hat1 := by
  unfold mlDist1Plus
  have hK13 : 0 < d_hat1 ^ 2 + d_hat3 ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) :=
    Real.sqrt_pos_of_pos (mul_pos hK13 hK24)
  have hEq :
      2 * (d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 +
        Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
        (2 * (d_hat1 ^ 2 + d_hat3 ^ 2))) - d_hat1 =
      d_hat1 * Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) /
        (d_hat1 ^ 2 + d_hat3 ^ 2) := by
    field_simp [hK13.ne']
    ring
  rw [hEq]
  positivity

/-- When all four measured distances $\hat{d}_1, \hat{d}_2, \hat{d}_3, \hat{d}_4$ are strictly
positive, the positive-branch ML distance estimates $d_1^+, d_2^+, d_3^+, d_4^+$ are all strictly
positive. -/
theorem mlDist_all_pos_of_pos {d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (h1 : 0 < d_hat1) (h2 : 0 < d_hat2) (h3 : 0 < d_hat3) (h4 : 0 < d_hat4) :
    let d1 := mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4
    0 < d1 ∧ 0 < mlDist2 d_hat1 d_hat2 d1 ∧
      0 < mlDist3 d_hat1 d_hat3 d1 ∧ 0 < mlDist4 d_hat1 d_hat4 d1 := by
  dsimp only
  have hd1 : 0 < mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 :=
    mlDist1Plus_pos h1 d_hat2 d_hat3 d_hat4
  have h2d1 : 0 < 2 * mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 - d_hat1 :=
    two_mul_mlDist1Plus_sub_pos h1 (by positivity)
  exact ⟨hd1, div_pos (mul_pos h2 hd1) h2d1, div_pos (mul_pos h3 hd1) h1,
    div_pos (mul_pos h4 hd1) h2d1⟩

/-- When $\hat{d}_1 > 0$ and $\hat{d}_2^2 + \hat{d}_4^2 > 0$, the negative-branch root $d_1^-$
always satisfies $2 d_1^- - \hat{d}_1 < 0$. -/
theorem two_mul_mlDist1Minus_sub_neg {d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hdh1 : 0 < d_hat1) (hK24 : 0 < d_hat2 ^ 2 + d_hat4 ^ 2) :
    2 * mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4 - d_hat1 < 0 := by
  unfold mlDist1Minus
  have hK13 : 0 < d_hat1 ^ 2 + d_hat3 ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) :=
    Real.sqrt_pos_of_pos (mul_pos hK13 hK24)
  have hEq :
      2 * (d_hat1 * (d_hat1 ^ 2 + d_hat3 ^ 2 -
        Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2))) /
        (2 * (d_hat1 ^ 2 + d_hat3 ^ 2))) - d_hat1 =
      -(d_hat1 * Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) /
        (d_hat1 ^ 2 + d_hat3 ^ 2)) := by
    field_simp [hK13.ne']
    ring
  rw [hEq]
  have hpos :
      0 < d_hat1 * Real.sqrt ((d_hat1 ^ 2 + d_hat3 ^ 2) * (d_hat2 ^ 2 + d_hat4 ^ 2)) /
        (d_hat1 ^ 2 + d_hat3 ^ 2) := by
    positivity
  linarith

/-- Whenever $\hat{d}_1, \hat{d}_2, \hat{d}_4 > 0$ and the negative-branch root $d_1^-$ is
strictly positive, substituting $d_1^-$ into `mlDist2` and `mlDist4` yields strictly negative
values $d_2^- < 0$ and $d_4^- < 0$, which cannot represent Euclidean distances. -/
theorem mlDist2_mlDist4_neg_of_mlDist1Minus_pos {d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (h1 : 0 < d_hat1) (h2 : 0 < d_hat2) (h4 : 0 < d_hat4)
    (hm : 0 < mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) :
    mlDist2 d_hat1 d_hat2 (mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) < 0 ∧
      mlDist4 d_hat1 d_hat4 (mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4) < 0 := by
  have hden : 2 * mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4 - d_hat1 < 0 :=
    two_mul_mlDist1Minus_sub_neg h1 (by positivity)
  exact ⟨div_neg_of_pos_of_neg (mul_pos h2 hm) hden,
    div_neg_of_pos_of_neg (mul_pos h4 hm) hden⟩

/-- For strictly positive distances $d_m > 0$ and strictly positive measurement $\hat{d}_2 > 0$,
the first-order stationary equations automatically imply $2 d_1 - \hat{d}_1 > 0$ (eliminating the
need for any auxiliary nonvanishing assumption on $2 d_1 - \hat{d}_1$). -/
theorem ml_stationary_two_mul_d1_sub_pos
    {x y z a b d_1 d_2 d_3 d_4 d_hat1 d_hat2 d_hat3 d_hat4 : ℝ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd1 : 0 < d_1) (hd2 : 0 < d_2) (hdh2 : 0 < d_hat2)
    (hstat :
      2 * x * (d_1 - d_hat1) / d_1 + 2 * x * (d_2 - d_hat2) / d_2 +
        2 * x * (d_3 - d_hat3) / d_3 + 2 * x * (d_4 - d_hat4) / d_4 = 0 ∧
      (2 * y * (d_1 - d_hat1) / d_1 + 2 * y * (d_2 - d_hat2) / d_2 +
        2 * y * (d_3 - d_hat3) / d_3 + 2 * y * (d_4 - d_hat4) / d_4) -
        (2 * a * (d_2 - d_hat2) / d_2 + 2 * a * (d_3 - d_hat3) / d_3) = 0 ∧
      (2 * z * (d_1 - d_hat1) / d_1 + 2 * z * (d_2 - d_hat2) / d_2 +
        2 * z * (d_3 - d_hat3) / d_3 + 2 * z * (d_4 - d_hat4) / d_4) -
        (2 * b * (d_3 - d_hat3) / d_3 + 2 * b * (d_4 - d_hat4) / d_4) = 0) :
    0 < 2 * d_1 - d_hat1 := by
  rcases hstat with ⟨h1, h2, h3⟩
  set α1 := (d_1 - d_hat1) / d_1
  set α2 := (d_2 - d_hat2) / d_2
  set α3 := (d_3 - d_hat3) / d_3
  set α4 := (d_4 - d_hat4) / d_4
  simp only [mul_div_assoc] at h1 h2 h3
  have hsum : α1 + α2 + α3 + α4 = 0 := by
    have h1' : (2 * x) * (α1 + α2 + α3 + α4) = 0 := by linarith
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero two_ne_zero hx)
  have h23 : α2 + α3 = 0 := by
    have h2' : (2 * a) * (α2 + α3) = (2 * y) * (α1 + α2 + α3 + α4) -
        ((2 * y * α1 + 2 * y * α2 + 2 * y * α3 + 2 * y * α4) -
          (2 * a * α2 + 2 * a * α3)) := by ring
    rw [hsum, h2, mul_zero, sub_zero] at h2'
    exact (mul_eq_zero.mp h2').resolve_left (mul_ne_zero two_ne_zero ha)
  have h34 : α3 + α4 = 0 := by
    have h3' : (2 * b) * (α3 + α4) = (2 * z) * (α1 + α2 + α3 + α4) -
        ((2 * z * α1 + 2 * z * α2 + 2 * z * α3 + 2 * z * α4) -
          (2 * b * α3 + 2 * b * α4)) := by ring
    rw [hsum, h3, mul_zero, sub_zero] at h3'
    exact (mul_eq_zero.mp h3').resolve_left (mul_ne_zero two_ne_zero hb)
  have hα2 : α2 = -α1 := by linarith
  have hratio : (2 * d_1 - d_hat1) / d_1 = d_hat2 / d_2 := by
    dsimp [α1, α2] at hα2
    have hd1_ne : d_1 ≠ 0 := hd1.ne'
    have hd2_ne : d_2 ≠ 0 := hd2.ne'
    field_simp [hd1_ne, hd2_ne] at hα2 ⊢
    linarith
  have hpos_div : 0 < (2 * d_1 - d_hat1) / d_1 := by
    rw [hratio]
    exact div_pos hdh2 hd2
  exact (div_pos_iff_of_pos_right hd1).mp hpos_div

/-- End-to-end characterization of critical points of the four-anchor coplanar ML objective
$J(x, y, z)$: for $a \ne 0$, $b \ne 0$, $x \ne 0$, and strictly positive measurements
$\hat{d}_1 > 0$ and $\hat{d}_2 > 0$, $(x, y, z)$ is a stationary point of `coplanarMlObj` if and
only if its true Euclidean anchor distances satisfy the unique positive-branch closed-form ML
equations (`mlDist1Plus`, `mlDist2`, `mlDist3`, `mlDist4`). -/
theorem coplanar_ml_stationary_pos_iff
    {a b d_hat1 d_hat2 d_hat3 d_hat4 x y z : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (h1 : 0 < d_hat1) (h2 : 0 < d_hat2) :
    (HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 s y z) 0 x ∧
      HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x s z) 0 y ∧
      HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x y s) 0 z) ↔
    (coplanarDist1 x y z = mlDist1Plus d_hat1 d_hat2 d_hat3 d_hat4 ∧
      coplanarDist2 a x y z = mlDist2 d_hat1 d_hat2 (coplanarDist1 x y z) ∧
      coplanarDist3 a b x y z = mlDist3 d_hat1 d_hat3 (coplanarDist1 x y z) ∧
      coplanarDist4 b x y z = mlDist4 d_hat1 d_hat4 (coplanarDist1 x y z)) := by
  have hd1_pos : 0 < coplanarDist1 x y z := coplanarDist1_pos_of_x_ne_zero hx y z
  have hd2_pos : 0 < coplanarDist2 a x y z := coplanarDist2_pos_of_x_ne_zero a hx y z
  have hd3_pos : 0 < coplanarDist3 a b x y z := coplanarDist3_pos_of_x_ne_zero a b hx y z
  have hd4_pos : 0 < coplanarDist4 b x y z := coplanarDist4_pos_of_x_ne_zero b hx y z
  have hdx := hasDerivAt_coplanarMlObj_x a b d_hat1 d_hat2 d_hat3 d_hat4 x y z
    hd1_pos.ne' hd2_pos.ne' hd3_pos.ne' hd4_pos.ne'
  have hdy := hasDerivAt_coplanarMlObj_y a b d_hat1 d_hat2 d_hat3 d_hat4 x y z
    hd1_pos.ne' hd2_pos.ne' hd3_pos.ne' hd4_pos.ne'
  have hdz := hasDerivAt_coplanarMlObj_z a b d_hat1 d_hat2 d_hat3 d_hat4 x y z
    hd1_pos.ne' hd2_pos.ne' hd3_pos.ne' hd4_pos.ne'
  have hderiv_iff :
      (HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 s y z) 0 x ∧
        HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x s z) 0 y ∧
        HasDerivAt (fun s ↦ coplanarMlObj a b d_hat1 d_hat2 d_hat3 d_hat4 x y s) 0 z) ↔
      (2 * x * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
          2 * x * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
          2 * x * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
          2 * x * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z = 0 ∧
        (2 * y * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
          2 * y * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
          2 * y * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
          2 * y * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) -
          (2 * a * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
          2 * a * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z) = 0 ∧
        (2 * z * (coplanarDist1 x y z - d_hat1) / coplanarDist1 x y z +
          2 * z * (coplanarDist2 a x y z - d_hat2) / coplanarDist2 a x y z +
          2 * z * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
          2 * z * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) -
          (2 * b * (coplanarDist3 a b x y z - d_hat3) / coplanarDist3 a b x y z +
          2 * b * (coplanarDist4 b x y z - d_hat4) / coplanarDist4 b x y z) = 0) := by
    constructor
    · rintro ⟨hx0, hy0, hz0⟩
      exact ⟨hdx.unique hx0, hdy.unique hy0, hdz.unique hz0⟩
    · rintro ⟨hx0, hy0, hz0⟩
      exact ⟨hx0 ▸ hdx, hy0 ▸ hdy, hz0 ▸ hdz⟩
  rw [hderiv_iff]
  constructor
  · intro hstat
    have h2d1_pos := ml_stationary_two_mul_d1_sub_pos hx ha hb hd1_pos hd2_pos h2 hstat
    have hml := (coplanar_ml_distance_estimation hx ha hb
      hd1_pos.ne' hd2_pos.ne' hd3_pos.ne' hd4_pos.ne' h1.ne' h2d1_pos.ne').mp
      ⟨hstat, coplanar_distances_sq_relation a b x y z⟩
    rcases hml with ⟨hd1_or, hd2_eq, hd3_eq, hd4_eq⟩
    refine ⟨?_, hd2_eq, hd3_eq, hd4_eq⟩
    rcases hd1_or with hplus | hminus
    · exact hplus
    · exfalso
      have hneg : 2 * mlDist1Minus d_hat1 d_hat2 d_hat3 d_hat4 - d_hat1 < 0 :=
        two_mul_mlDist1Minus_sub_neg h1 (by positivity)
      rw [← hminus] at hneg
      linarith
  · rintro ⟨hd1_eq, hd2_eq, hd3_eq, hd4_eq⟩
    have h2d1_pos : 0 < 2 * coplanarDist1 x y z - d_hat1 := by
      rw [hd1_eq]
      exact two_mul_mlDist1Plus_sub_pos h1 (by positivity)
    exact ((coplanar_ml_distance_estimation hx ha hb
      hd1_pos.ne' hd2_pos.ne' hd3_pos.ne' hd4_pos.ne' h1.ne' h2d1_pos.ne').mpr
      ⟨Or.inl hd1_eq, hd2_eq, hd3_eq, hd4_eq⟩).1

/-! ### 4. Three-Dimensional UE Coordinate Reconstruction -/

/-- Closed-form CML reconstruction of the UE $y$-coordinate from the four anchor distances:
$y = \frac{\bar{d}_1^2 - \bar{d}_2^2 - \bar{d}_3^2 + \bar{d}_4^2 + 2a^2}{4a}$. -/
noncomputable def cmlCoordY (a d_1 d_2 d_3 d_4 : ℝ) : ℝ :=
  (d_1 ^ 2 - d_2 ^ 2 - d_3 ^ 2 + d_4 ^ 2 + 2 * a ^ 2) / (4 * a)

/-- Closed-form CML reconstruction of the UE $z$-coordinate from the four anchor distances:
$z = \frac{\bar{d}_1^2 + \bar{d}_2^2 - \bar{d}_3^2 - \bar{d}_4^2 + 2b^2}{4b}$. -/
noncomputable def cmlCoordZ (b d_1 d_2 d_3 d_4 : ℝ) : ℝ :=
  (d_1 ^ 2 + d_2 ^ 2 - d_3 ^ 2 - d_4 ^ 2 + 2 * b ^ 2) / (4 * b)

/-- Closed-form CML reconstruction of the UE $x$-coordinate in the front half-space $x \ge 0$ from
the $m$-th anchor distance and the reconstructed $(y, z)$ coordinates:
$x = \sqrt{\bar{d}_m^2 - (y - p_{m,y})^2 - (z - p_{m,z})^2}$. -/
noncomputable def cmlCoordX (d_m y z p_my p_mz : ℝ) : ℝ :=
  Real.sqrt (d_m ^ 2 - (y - p_my) ^ 2 - (z - p_mz) ^ 2)

theorem cmlCoordY_def (a d_1 d_2 d_3 d_4 : ℝ) :
    cmlCoordY a d_1 d_2 d_3 d_4 =
      (d_1 ^ 2 - d_2 ^ 2 - d_3 ^ 2 + d_4 ^ 2 + 2 * a ^ 2) / (4 * a) := by rfl

theorem cmlCoordZ_def (b d_1 d_2 d_3 d_4 : ℝ) :
    cmlCoordZ b d_1 d_2 d_3 d_4 =
      (d_1 ^ 2 + d_2 ^ 2 - d_3 ^ 2 - d_4 ^ 2 + 2 * b ^ 2) / (4 * b) := by rfl

theorem cmlCoordX_def (d_m y z p_my p_mz : ℝ) :
    cmlCoordX d_m y z p_my p_mz =
      Real.sqrt (d_m ^ 2 - (y - p_my) ^ 2 - (z - p_mz) ^ 2) := by rfl

/-- Exact 3D UE coordinate and distance recovery theorem: for any UE position $(x, y, z)$ in the
front half-space $x \ge 0$ and non-degenerate rectangular anchor layout $a \ne 0, b \ne 0$,
`cmlCoordY`, `cmlCoordZ`, and `cmlCoordX` (for every anchor $m \in \{1, 2, 3, 4\}$) recover
$(x, y, z)$ exactly, and when $x > 0$ the positive-branch ML formulas `mlDist1Plus`, `mlDist2`,
`mlDist3`, `mlDist4` applied to the true distances recover $(d_1, d_2, d_3, d_4)$ identically. -/
theorem cml_coordinate_recovery {a b x y z : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : 0 ≤ x) :
    let d_1 := coplanarDist1 x y z
    let d_2 := coplanarDist2 a x y z
    let d_3 := coplanarDist3 a b x y z
    let d_4 := coplanarDist4 b x y z
    cmlCoordY a d_1 d_2 d_3 d_4 = y ∧
    cmlCoordZ b d_1 d_2 d_3 d_4 = z ∧
    (∀ m : Fin 4,
      cmlCoordX (euclidDist3 ![x, y, z] (coplanarAnchor a b m)) y z
        (coplanarAnchor a b m 1) (coplanarAnchor a b m 2) = x) ∧
    (0 < x →
      mlDist1Plus d_1 d_2 d_3 d_4 = d_1 ∧
      mlDist2 d_1 d_2 d_1 = d_2 ∧
      mlDist3 d_1 d_3 d_1 = d_3 ∧
      mlDist4 d_1 d_4 d_1 = d_4) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cmlCoordY
    rw [sq_coplanarDist1, sq_coplanarDist2, sq_coplanarDist3, sq_coplanarDist4]
    field_simp [ha]
    ring
  · unfold cmlCoordZ
    rw [sq_coplanarDist1, sq_coplanarDist2, sq_coplanarDist3, sq_coplanarDist4]
    field_simp [hb]
    ring
  · intro m
    unfold cmlCoordX
    rw [sq_euclidDist3, coplanarAnchor_x]
    have hsq :
        (![x, y, z] 0 - 0) ^ 2 + (![x, y, z] 1 - coplanarAnchor a b m 1) ^ 2 +
          (![x, y, z] 2 - coplanarAnchor a b m 2) ^ 2 -
          (y - coplanarAnchor a b m 1) ^ 2 - (z - coplanarAnchor a b m 2) ^ 2 = x ^ 2 := by
      simp; ring
    rw [hsq, Real.sqrt_sq hx]
  · intro hx_pos
    have hd1 : 0 < coplanarDist1 x y z := coplanarDist1_pos_of_x_ne_zero hx_pos.ne' y z
    have hd1_ne : coplanarDist1 x y z ≠ 0 := hd1.ne'
    have hrel : (coplanarDist2 a x y z) ^ 2 + (coplanarDist4 b x y z) ^ 2 =
        (coplanarDist1 x y z) ^ 2 + (coplanarDist3 a b x y z) ^ 2 := by
      linarith [coplanar_distances_sq_relation a b x y z]
    have hK13_pos : 0 < (coplanarDist1 x y z) ^ 2 + (coplanarDist3 a b x y z) ^ 2 := by
      positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold mlDist1Plus
      rw [hrel, Real.sqrt_mul_self hK13_pos.le]
      field_simp [hK13_pos.ne']
      ring
    · unfold mlDist2
      have hsub : 2 * coplanarDist1 x y z - coplanarDist1 x y z = coplanarDist1 x y z := by ring
      rw [hsub, mul_div_cancel_right₀ _ hd1_ne]
    · unfold mlDist3
      exact mul_div_cancel_right₀ _ hd1_ne
    · unfold mlDist4
      have hsub : 2 * coplanarDist1 x y z - coplanarDist1 x y z = coplanarDist1 x y z := by ring
      rw [hsub, mul_div_cancel_right₀ _ hd1_ne]

/-! ### 5. Fisher Information Matrix and Cramér–Rao Lower Bounds -/

/-- Helper derivative for $t \mapsto \mathrm{Function.update}\,p\,i\,t\,k - p_m(k)$. -/
private theorem hasDerivAt_update_sub_coord (p p_m : Fin 3 → ℝ) (i k : Fin 3) :
    HasDerivAt (fun t ↦ Function.update p i t k - p_m k)
      (if k = i then 1 else 0) (p i) := by
  by_cases hki : k = i
  · subst hki
    have heq : (fun t ↦ Function.update p k t k - p_m k) = (fun t ↦ t - p_m k) := by ext t; simp
    rw [heq]
    simpa using (hasDerivAt_id' (p k)).sub_const (p_m k)
  · have heq : (fun t ↦ Function.update p i t k - p_m k) = (fun _ ↦ p k - p_m k) := by
      ext t; simp [hki]
    rw [heq]
    simpa [hki] using hasDerivAt_const (p i) (p k - p_m k)

/-- Partial derivative of the 3D Euclidean distance $d_m(\bm{p}) = \|\bm{p} - \bm{p}_m\|$ with
respect to the $i$-th coordinate $\bm{p}(i)$:
$\frac{\partial d_m}{\partial \bm{p}(i)} = \frac{\bm{p}(i) - \bm{p}_m(i)}{d_m}$. -/
theorem hasDerivAt_euclidDist3_coord (p p_m : Fin 3 → ℝ) (i : Fin 3)
    (hd : euclidDist3 p p_m ≠ 0) :
    HasDerivAt (fun t ↦ euclidDist3 (Function.update p i t) p_m)
      ((p i - p_m i) / euclidDist3 p p_m) (p i) := by
  have hsq_ne : (p 0 - p_m 0) ^ 2 + (p 1 - p_m 1) ^ 2 + (p 2 - p_m 2) ^ 2 ≠ 0 :=
    fun h0 ↦ hd (by simp [euclidDist3, h0])
  have h0 := (hasDerivAt_update_sub_coord p p_m i 0).fun_pow 2
  have h1 := (hasDerivAt_update_sub_coord p p_m i 1).fun_pow 2
  have h2 := (hasDerivAt_update_sub_coord p p_m i 2).fun_pow 2
  have hsum := ((h0.fun_add h1).fun_add h2).sqrt (by simpa [Function.update_eq_self] using hsq_ne)
  unfold euclidDist3
  convert hsum using 1
  rw [Function.update_eq_self]
  fin_cases i <;> (simp; ring)

/-- Log-likelihood function $\ln P(\hat{\bm{d}} \mid \bm{p}) =
-\sum_{m=1}^M \frac{(\hat{d}_m - d_m)^2}{2\sigma_d^2} -
\sum_{m=1}^M \ln \sqrt{2\pi\sigma_d^2}$. -/
noncomputable def estDistanceLogLikelihood {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) : ℝ :=
  -∑ m : Fin M, (d_hat m - euclidDist3 p (p_m m)) ^ 2 / (2 * σ_d ^ 2) -
    ∑ _m : Fin M, Real.log (Real.sqrt (2 * Real.pi * σ_d ^ 2))

theorem estDistanceLogLikelihood_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    estDistanceLogLikelihood σ_d p p_m d_hat =
      -∑ m : Fin M, (d_hat m - euclidDist3 p (p_m m)) ^ 2 / (2 * σ_d ^ 2) -
        ∑ _m : Fin M, Real.log (Real.sqrt (2 * Real.pi * σ_d ^ 2)) := by rfl

/-- The natural logarithm of the Gaussian distance density `estDistancePdf` equals
`estDistanceLogLikelihood`. -/
theorem log_estDistancePdf_eq {M : ℕ} {σ_d : ℝ} (hσ : 0 < σ_d) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) :
    Real.log (estDistancePdf σ_d p p_m d_hat) =
      estDistanceLogLikelihood σ_d p p_m d_hat := by
  unfold estDistancePdf estDistanceLogLikelihood mlObjective
  have hbase : 0 < 2 * Real.pi * σ_d ^ 2 := by positivity [Real.pi_pos]
  have hpow : 0 < (2 * Real.pi * σ_d ^ 2) ^ (-(M : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  rw [Real.log_mul hpow.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hbase,
    Real.log_sqrt hbase.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hsum :
      ∑ m : Fin M, (euclidDist3 p (p_m m) - d_hat m) ^ 2 =
        ∑ m : Fin M, (d_hat m - euclidDist3 p (p_m m)) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum]
  ring

/-- First partial derivative of the log-likelihood $\ln P(\hat{\bm{d}} \mid \bm{p})$ with respect
to coordinate $\bm{p}(i)$:
$\frac{\partial \ln P(\hat{\bm{d}} \mid \bm{p})}{\partial \bm{p}(i)} =
\sum_{m=1}^M \frac{(\hat{d}_m - d_m)(\bm{p}(i) - \bm{p}_m(i))}{\sigma_d^2 d_m}$. -/
noncomputable def firstPartialLogLikelihood {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i : Fin 3) : ℝ :=
  ∑ m : Fin M, (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) /
    (σ_d ^ 2 * euclidDist3 p (p_m m))

theorem firstPartialLogLikelihood_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i : Fin 3) :
    firstPartialLogLikelihood σ_d p p_m d_hat i =
      ∑ m : Fin M, (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) /
        (σ_d ^ 2 * euclidDist3 p (p_m m)) := by rfl

/-- Proof that the partial derivative of `estDistanceLogLikelihood` along coordinate $i$ is given
by `firstPartialLogLikelihood`. -/
theorem hasDerivAt_estDistanceLogLikelihood_coord {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0)
    (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i : Fin 3)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0) :
    HasDerivAt
      (fun t ↦ estDistanceLogLikelihood σ_d (Function.update p i t) p_m d_hat)
      (firstPartialLogLikelihood σ_d p p_m d_hat i) (p i) := by
  unfold estDistanceLogLikelihood firstPartialLogLikelihood
  have hsum : HasDerivAt
      (fun t ↦ ∑ m : Fin M, (d_hat m - euclidDist3 (Function.update p i t) (p_m m)) ^ 2 /
        (2 * σ_d ^ 2))
      (∑ m : Fin M, -(d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) /
        (σ_d ^ 2 * euclidDist3 p (p_m m))) (p i) := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hdm := hasDerivAt_euclidDist3_coord p (p_m m) i (hd m)
    have hsub := (hasDerivAt_const (p i) (d_hat m)).fun_sub hdm
    have hpow := (hsub.fun_pow 2).div_const (2 * σ_d ^ 2)
    convert hpow using 1
    rw [Function.update_eq_self]
    norm_num
    have hdm_ne := hd m
    field_simp [hσ, hdm_ne]
    ring
  have hneg := hsum.fun_neg.sub_const
    (∑ _m : Fin M, Real.log (Real.sqrt (2 * Real.pi * σ_d ^ 2)))
  convert hneg using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Second partial derivative of the log-likelihood $\ln P(\hat{\bm{d}} \mid \bm{p})$ with respect
to coordinates $\bm{p}(i)$ and $\bm{p}(j)$. -/
noncomputable def secondPartialLogLikelihood {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i j : Fin 3) : ℝ :=
  ∑ m : Fin M, (1 / σ_d ^ 2) *
    (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 -
      (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
        (euclidDist3 p (p_m m)) ^ 3 +
      (if i = j then (d_hat m - euclidDist3 p (p_m m)) / euclidDist3 p (p_m m) else 0))

theorem secondPartialLogLikelihood_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i j : Fin 3) :
    secondPartialLogLikelihood σ_d p p_m d_hat i j =
      ∑ m : Fin M, (1 / σ_d ^ 2) *
        (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 -
          (d_hat m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
            (euclidDist3 p (p_m m)) ^ 3 +
          (if i = j then (d_hat m - euclidDist3 p (p_m m)) / euclidDist3 p (p_m m) else 0)) := by
  rfl

/-- Differentiating `firstPartialLogLikelihood` along coordinate $j \in \mathrm{Fin}\,3$ yields
`secondPartialLogLikelihood`. -/
theorem hasDerivAt_partial_estDistanceLogLikelihood_coord {M : ℕ} {σ_d : ℝ} (hσ : σ_d ≠ 0)
    (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ)) (d_hat : Fin M → ℝ) (i j : Fin 3)
    (hd : ∀ m : Fin M, euclidDist3 p (p_m m) ≠ 0) :
    HasDerivAt
      (fun t ↦ firstPartialLogLikelihood σ_d (Function.update p j t) p_m d_hat i)
      (secondPartialLogLikelihood σ_d p p_m d_hat i j) (p j) := by
  unfold firstPartialLogLikelihood secondPartialLogLikelihood
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hdm := hasDerivAt_euclidDist3_coord p (p_m m) j (hd m)
  have hdm_ne : euclidDist3 p (p_m m) ≠ 0 := hd m
  have hcoord := hasDerivAt_update_sub_coord p (p_m m) j i
  have hsub := (hasDerivAt_const (p j) (d_hat m)).fun_sub hdm
  have hnum := hsub.fun_mul hcoord
  have hden := hdm.const_mul (σ_d ^ 2)
  have hden_ne : σ_d ^ 2 * euclidDist3 (Function.update p j (p j)) (p_m m) ≠ 0 := by
    rw [Function.update_eq_self]
    exact mul_ne_zero (pow_ne_zero 2 hσ) hdm_ne
  have hquot := hnum.fun_div hden hden_ne
  convert hquot using 1
  rw [Function.update_eq_self]
  split_ifs with hij <;> (field_simp [hσ, hdm_ne]; ring)

/-- Fisher Information Matrix (FIM) $\bm{\Psi} \in \mathbb{R}^{3 \times 3}$ for 3D localization
from $M$ anchors:
$\bm{\Psi}_{ij} = \sum_{m=1}^M \frac{1}{\sigma_d^2}
\frac{(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j))}{d_m^2}$. -/
noncomputable def localizationFim {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ ∑ m : Fin M, (1 / σ_d ^ 2) *
    ((p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2)

@[simp, grind =]
theorem localizationFim_apply {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (i j : Fin 3) :
    localizationFim σ_d p p_m i j =
      ∑ m : Fin M, (1 / σ_d ^ 2) *
        ((p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2) := by rfl

/-- Under zero-mean distance estimation errors $\mathbb{E}[\hat{d}_m - d_m] = 0$ on a probability
space $(\Omega, \mu)$, the negative expectation of the second partial derivative of the
log-likelihood equals the $(i, j)$ entry of `localizationFim`:
$-\mathbb{E}\left[\frac{\partial^2 \ln P(\hat{\bm{d}} \mid \bm{p})}{\partial \bm{p}(i)\partial
\bm{p}(j)}\right] = \bm{\Psi}_{ij}$. -/
theorem fisherInfoMatrix_eq_neg_expected_secondPartial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ) (p_m : Fin M → (Fin 3 → ℝ))
    (d_hat : Ω → Fin M → ℝ) (i j : Fin 3)
    (hint : ∀ m : Fin M, Integrable (fun ω ↦ d_hat ω m - euclidDist3 p (p_m m)) μ)
    (hmean : ∀ m : Fin M, ∫ ω, (d_hat ω m - euclidDist3 p (p_m m)) ∂μ = 0) :
    -∫ ω, secondPartialLogLikelihood σ_d p p_m (d_hat ω) i j ∂μ =
      localizationFim σ_d p p_m i j := by
  unfold secondPartialLogLikelihood localizationFim
  set d := fun m : Fin M ↦ euclidDist3 p (p_m m)
  set A := fun m : Fin M ↦ -(1 / σ_d ^ 2) * ((p i - p_m m i) * (p j - p_m m j) / (d m) ^ 2)
  set B := fun m : Fin M ↦
    (1 / σ_d ^ 2) * (-(p i - p_m m i) * (p j - p_m m j) / (d m) ^ 3 +
      (if i = j then 1 / d m else 0))
  have hterm_eq : ∀ (ω : Ω) (m : Fin M),
      (1 / σ_d ^ 2) *
        (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 -
          (d_hat ω m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
            (euclidDist3 p (p_m m)) ^ 3 +
          (if i = j then (d_hat ω m - euclidDist3 p (p_m m)) / euclidDist3 p (p_m m) else 0)) =
      A m + B m * (d_hat ω m - d m) := by
    intro ω m; dsimp [A, B, d]; split_ifs <;> ring
  have hint_term : ∀ m : Fin M, Integrable (fun ω ↦ A m + B m * (d_hat ω m - d m)) μ := fun m ↦
    (integrable_const (A m)).add ((hint m).const_mul (B m))
  have hrewrite :
      (fun ω ↦ ∑ m : Fin M,
        (1 / σ_d ^ 2) *
          (-(p i - p_m m i) * (p j - p_m m j) / (euclidDist3 p (p_m m)) ^ 2 -
            (d_hat ω m - euclidDist3 p (p_m m)) * (p i - p_m m i) * (p j - p_m m j) /
              (euclidDist3 p (p_m m)) ^ 3 +
            (if i = j then (d_hat ω m - euclidDist3 p (p_m m)) / euclidDist3 p (p_m m) else 0))) =
      (fun ω ↦ ∑ m : Fin M, (A m + B m * (d_hat ω m - d m))) := by
    ext ω; exact Finset.sum_congr rfl fun m _ ↦ hterm_eq ω m
  rw [hrewrite, integral_finsetSum Finset.univ fun m _ ↦ hint_term m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_add (integrable_const (A m)) ((hint m).const_mul (B m)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean m, mul_zero, add_zero]
  dsimp [A, d]; ring

/-- The Fisher Information Matrix `localizationFim` is symmetric. -/
theorem isSymm_localizationFim {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    (localizationFim σ_d p p_m).IsSymm := by
  ext i j
  simp only [transpose_apply, localizationFim_apply]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

@[simp]
theorem localizationFim_transpose {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    (localizationFim σ_d p p_m)ᵀ = localizationFim σ_d p p_m :=
  isSymm_localizationFim σ_d p p_m

theorem isHermitian_localizationFim {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    (localizationFim σ_d p p_m).IsHermitian := by
  simpa using isSymm_localizationFim σ_d p p_m

/-- Quadratic form identity for the Fisher Information Matrix:
$\bm{v}^T \bm{\Psi} \bm{v} = \sum_{m=1}^M \frac{1}{\sigma_d^2 d_m^2}
\left(\sum_{i=0}^2 v_i (p_i - p_{m,i})\right)^2$. -/
theorem dotProduct_localizationFim_mulVec {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (localizationFim σ_d p p_m *ᵥ v) =
      ∑ m : Fin M, (1 / σ_d ^ 2) *
        (∑ i : Fin 3, v i * (p i - p_m m i)) ^ 2 / (euclidDist3 p (p_m m)) ^ 2 := by
  simp only [dotProduct, mulVec, localizationFim_apply, Fin.sum_univ_three]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- The Fisher Information Matrix `localizationFim` is positive semidefinite for any anchor
configuration. -/
theorem posSemidef_localizationFim {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    (localizationFim σ_d p p_m).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_localizationFim σ_d p p_m) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (localizationFim σ_d p p_m *ᵥ v)
  rw [dotProduct_localizationFim_mulVec]
  exact Finset.sum_nonneg fun m _ ↦ by positivity

/-- For the four coplanar rectangular anchors with $a \ne 0, b \ne 0$, noise standard deviation
$\sigma_d \ne 0$, and any out-of-plane UE position $\bm{p} = (x, y, z)$ with $x \ne 0$, the Fisher
Information Matrix `localizationFim` is strictly positive definite. -/
theorem posDef_localizationFim_coplanar {σ_d a b x y z : ℝ}
    (hσ : σ_d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    (localizationFim σ_d ![x, y, z] (coplanarAnchor a b)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_localizationFim σ_d ![x, y, z] (coplanarAnchor a b)) fun v hv ↦ ?_
  change 0 < v ⬝ᵥ (localizationFim σ_d ![x, y, z] (coplanarAnchor a b) *ᵥ v)
  rw [dotProduct_localizationFim_mulVec]
  have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (1 / σ_d ^ 2) *
        (∑ i : Fin 3, v i * (![x, y, z] i - coplanarAnchor a b m i)) ^ 2 /
        (euclidDist3 ![x, y, z] (coplanarAnchor a b m)) ^ 2 :=
    fun m _ ↦ by positivity
  by_contra hnotpos
  have hsum_zero :
      ∑ m : Fin 4, (1 / σ_d ^ 2) *
        (∑ i : Fin 3, v i * (![x, y, z] i - coplanarAnchor a b m i)) ^ 2 /
        (euclidDist3 ![x, y, z] (coplanarAnchor a b m)) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hnotpos) (Finset.sum_nonneg hnonneg)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  have hlin_zero : ∀ m : Fin 4,
      ∑ i : Fin 3, v i * (![x, y, z] i - coplanarAnchor a b m i) = 0 := by
    intro m
    have hm := hall_zero m (Finset.mem_univ m)
    have hd_pos : 0 < euclidDist3 ![x, y, z] (coplanarAnchor a b m) := by
      apply euclidDist3_pos_of_coord_ne (i := 0); simpa using hx
    have hσ_pos : 0 < 1 / σ_d ^ 2 := by positivity [sq_pos_of_ne_zero hσ]
    have hnum_zero : (1 / σ_d ^ 2) *
        (∑ i : Fin 3, v i * (![x, y, z] i - coplanarAnchor a b m i)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hm).resolve_right (pow_ne_zero 2 hd_pos.ne')
    have hsq_zero : (∑ i : Fin 3, v i * (![x, y, z] i - coplanarAnchor a b m i)) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum_zero).resolve_left hσ_pos.ne'
    exact sq_eq_zero_iff.mp hsq_zero
  have h0 : v 0 * x + v 1 * y + v 2 * z = 0 := by simpa [Fin.sum_univ_three] using hlin_zero 0
  have h1 : v 0 * x + v 1 * (y - a) + v 2 * z = 0 := by
    simpa [Fin.sum_univ_three] using hlin_zero 1
  have h3 : v 0 * x + v 1 * y + v 2 * (z - b) = 0 := by
    simpa [Fin.sum_univ_three] using hlin_zero 3
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linarith : v 1 * a = 0)).resolve_right ha
  have hv2 : v 2 = 0 := (mul_eq_zero.mp (by linarith : v 2 * b = 0)).resolve_right hb
  have hv0 : v 0 = 0 := by
    rw [hv1, hv2] at h0
    exact (mul_eq_zero.mp (by linarith : v 0 * x = 0)).resolve_right hx
  apply hv
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- Cramér–Rao Lower Bound (CRLB) matrix $\bm{C} = \bm{\Psi}^{-1} \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def crlbMatrix {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (localizationFim σ_d p p_m)⁻¹

theorem crlbMatrix_def {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    crlbMatrix σ_d p p_m = (localizationFim σ_d p p_m)⁻¹ := by rfl

/-- Total Cramér–Rao Lower Bound $\tilde{\mathcal{C}} = \mathrm{tr}(\bm{C}) =
C_{11} + C_{22} + C_{33}$ on the sum of mean-squared coordinate estimation errors. -/
noncomputable def totalCrlb {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) : ℝ :=
  Matrix.trace (crlbMatrix σ_d p p_m)

theorem totalCrlb_eq_add_diag {M : ℕ} (σ_d : ℝ) (p : Fin 3 → ℝ)
    (p_m : Fin M → (Fin 3 → ℝ)) :
    totalCrlb σ_d p p_m =
      crlbMatrix σ_d p p_m 0 0 + crlbMatrix σ_d p p_m 1 1 + crlbMatrix σ_d p p_m 2 2 := by
  simp [totalCrlb, Matrix.trace, Fin.sum_univ_three]

/-- For the four coplanar anchors with $a \ne 0, b \ne 0$, $\sigma_d \ne 0$, and $x \ne 0$, the
determinant of the Fisher Information Matrix is strictly positive and a unit, the CRLB matrix
$\bm{C} = \bm{\Psi}^{-1}$ is a genuine two-sided matrix inverse of $\bm{\Psi}$ and is itself
positive definite, and the total CRLB $\tilde{\mathcal{C}} = C_{11} + C_{22} + C_{33}$ is strictly
positive. -/
theorem crlbMatrix_coplanar_properties {σ_d a b x y z : ℝ}
    (hσ : σ_d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    let Ψ := localizationFim σ_d ![x, y, z] (coplanarAnchor a b)
    let C := crlbMatrix σ_d ![x, y, z] (coplanarAnchor a b)
    0 < Ψ.det ∧ IsUnit Ψ.det ∧ Ψ * C = 1 ∧ C * Ψ = 1 ∧ C.PosDef ∧
      0 < totalCrlb σ_d ![x, y, z] (coplanarAnchor a b) := by
  dsimp only
  have hPD := posDef_localizationFim_coplanar (y := y) (z := z) hσ ha hb hx
  have hdet : 0 < (localizationFim σ_d ![x, y, z] (coplanarAnchor a b)).det := hPD.det_pos
  have hunit : IsUnit (localizationFim σ_d ![x, y, z] (coplanarAnchor a b)).det :=
    isUnit_iff_ne_zero.mpr hdet.ne'
  have hinv_PD : (crlbMatrix σ_d ![x, y, z] (coplanarAnchor a b)).PosDef := hPD.inv
  refine ⟨hdet, hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit,
    hinv_PD, hinv_PD.trace_pos⟩

/-! ### 6. Concrete Simulation Benchmark Verification -/

/-- Benchmark UE position $\bm{p} = (5, 0.32, 0.16)$ (meters) paired with coplanar RIS dimensions
$a = 0.64\text{ m}$ and $b = 0.32\text{ m}$. -/
noncomputable def benchmarkUePos : Fin 3 → ℝ := ![5, (0.32 : ℝ), (0.16 : ℝ)]

theorem benchmarkUePos_def : benchmarkUePos = ![5, (0.32 : ℝ), (0.16 : ℝ)] := by rfl

/-- Concrete verification that the benchmark geometry ($a = 0.64\text{ m}$, $b = 0.32\text{ m}$,
$\bm{p} = (5, 0.32, 0.16)\text{ m}$) jointly satisfies all hypotheses of the coplanar ML distance
estimator, exact 3D coordinate reconstruction, and positive-definite CRLB matrix inversion. -/
theorem benchmark_cml_and_crlb_verification {σ_d : ℝ} (hσ : σ_d ≠ 0) :
    let a : ℝ := 0.64
    let b : ℝ := 0.32
    let x : ℝ := 5
    let y : ℝ := 0.32
    let z : ℝ := 0.16
    let d_1 := coplanarDist1 x y z
    let d_2 := coplanarDist2 a x y z
    let d_3 := coplanarDist3 a b x y z
    let d_4 := coplanarDist4 b x y z
    cmlCoordY a d_1 d_2 d_3 d_4 = y ∧
    cmlCoordZ b d_1 d_2 d_3 d_4 = z ∧
    (∀ m : Fin 4,
      cmlCoordX (euclidDist3 benchmarkUePos (coplanarAnchor a b m)) y z
        (coplanarAnchor a b m 1) (coplanarAnchor a b m 2) = x) ∧
    mlDist1Plus d_1 d_2 d_3 d_4 = d_1 ∧
    (localizationFim σ_d benchmarkUePos (coplanarAnchor a b)).PosDef ∧
    localizationFim σ_d benchmarkUePos (coplanarAnchor a b) *
      crlbMatrix σ_d benchmarkUePos (coplanarAnchor a b) = 1 ∧
    0 < totalCrlb σ_d benchmarkUePos (coplanarAnchor a b) := by
  dsimp only [benchmarkUePos]
  have ha : (0.64 : ℝ) ≠ 0 := by norm_num
  have hb : (0.32 : ℝ) ≠ 0 := by norm_num
  have hx : (0 : ℝ) ≤ 5 := by norm_num
  have hx_pos : (0 : ℝ) < 5 := by norm_num
  have hrec := cml_coordinate_recovery (y := 0.32) (z := 0.16) ha hb hx
  have hcrlb := crlbMatrix_coplanar_properties (y := 0.32) (z := 0.16) hσ ha hb hx_pos.ne'
  exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, (hrec.2.2.2 hx_pos).1,
    posDef_localizationFim_coplanar hσ ha hb hx_pos.ne', hcrlb.2.2.1, hcrlb.2.2.2.2.2⟩

end Papers.arxiv_2203_14636

end
