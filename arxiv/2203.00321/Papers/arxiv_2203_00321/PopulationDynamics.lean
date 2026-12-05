module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Trivedi, Ram Singh, Anushaya
   Mohapatra, "The evolutionary stability of partial migration with Allee effects",
   arXiv:2203.00321 (v1), https://arxiv.org/abs/2203.00321. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2203_00321.Defs

import PaperLib.Dynamics.DifferenceEquation.LinearizedInstability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Population Dynamics and Equilibrium Stability with Migrant Allee Effect

Linearization, Fréchet differentiability, Jacobian spectral analysis, bifurcation structure,
and local and global stability theorems for the stage-structured partial-migration model of
Trivedi, Singh, and Mohapatra (`arXiv:2203.00321v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00321.popJacobian`, `Papers.arxiv_2203_00321.hasFDerivAt_popStep`,
  `Papers.arxiv_2203_00321.charpoly_popJacobian`,
  `Papers.arxiv_2203_00321.popJacobian_sq_trace_at_fixedPoint`: Jacobian matrix, Fréchet
  derivative on `nonnegCone`, characteristic polynomial, and squared-eigenvalue identity.
* `Papers.arxiv_2203_00321.origin_not_isDiscreteLyapunovStableIn_of_lt_phiThreshold`,
  `Papers.arxiv_2203_00321.origin_isDiscreteLocallyAsymptoticallyStable_of_phiThreshold_lt`:
  extinction instability for `φ ∈ [0, φ₁)` and local asymptotic stability for `φ ∈ (φ₁, 1]`.
* `Papers.arxiv_2203_00321.isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium`,
  `Papers.arxiv_2203_00321.not_isDiscreteLyapunovStableIn_posCone_of_lt_crit`,
  `Papers.arxiv_2203_00321.existsUnique_locallyStable_posEquilibrium`: supercritical local
  asymptotic stability, unconditional subthreshold instability, and uniqueness for `φ ∈ (0, 1)`.
* `Papers.arxiv_2203_00321.nonMigrantBoundaryEquilibrium_unique_nonzero`,
  `Papers.arxiv_2203_00321.isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium`,
  `Papers.arxiv_2203_00321.tendsto_iterate_popStep_zero_of_pos`,
  `Papers.arxiv_2203_00321.migrant_nonzero_fixedPoints_eq_pair`,
  `Papers.arxiv_2203_00321.not_isDiscreteLyapunovStableIn_migrantThresholdBoundaryEquilibrium`,
  `Papers.arxiv_2203_00321.tendsto_iterate_popStep_one_of_gt_threshold`,
  `Papers.arxiv_2203_00321.tendsto_iterate_popStep_one_zero_of_lt_threshold`: boundary fixed
  points, local stability/instability, global convergence at `φ = 0`, and Allee basins at `φ = 1`.

## Source correspondence

Corresponds to `PM-Allee-Effect-Ess-V2.tex` (`arXiv:2203.00321v1`),
Section 2.2 ( and ):
*  (item 1): `origin_not_isDiscreteLyapunovStableIn_of_lt_phiThreshold`,
  `origin_not_isDiscreteLyapunovStable_of_lt_phiThreshold`,
  `origin_isDiscreteLocallyAsymptoticallyStable_of_phiThreshold_lt`.
*  (item 2): `popJacobian`, `hasFDerivAt_popStep`, `charpoly_popJacobian`,
  `popJacobian_sq_trace_at_fixedPoint`, `one_add_mul_deriv_qPhi_mem_Ioo`,
  `isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium`,
  `existsUnique_subthreshold_positiveEquilibrium_of_phiThreshold_lt`,
  `not_isDiscreteLyapunovStableIn_posCone_of_lt_crit`,
  `existsUnique_locallyStable_posEquilibrium`.
*  (item 3) and :
  `nonMigrantBoundaryEquilibrium_unique_nonzero`,
  `isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium`,
  `tendsto_iterate_popStep_zero_of_pos`, `migrant_nonzero_fixedPoints_eq_pair`,
  `isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium`,
  `not_isDiscreteLyapunovStableIn_migrantThresholdBoundaryEquilibrium`,
  `existsUnique_nonzero_locallyStable_phi_one`, `existsUnique_nonzero_locallyStable_equilibrium`,
  `tendsto_iterate_popStep_one_of_gt_threshold`,
  `tendsto_iterate_popStep_one_zero_of_lt_threshold`,
  `exists_posCone_tendsto_iterate_popStep_one_zero`.

## Formalization Notes

None for  (subthreshold equilibria are proved unstable unconditionally, and the pure
migrant eigenvalue typo `s_N` for `s_M` at line 421 is corrected).
-/

public section

namespace Papers.arxiv_2203_00321

open Filter Matrix Polynomial Topology

/-! ### 1. Population Jacobian, Fréchet Differentiability, and Spectral Reduction -/

/-- Jacobian matrix of the stage-structured population update `popStep` at state `x`. -/
noncomputable def popJacobian (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, x 1 * deriv fM (competingMigrant p x) + fM (competingMigrant p x) +
      q * x 2 * deriv fN (competingNonMigrant q x),
    p * x 1 * deriv fM (competingMigrant p x) +
      x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x)],
    ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]]

theorem popJacobian_def :
    popJacobian = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      Matrix.of ![![0, x 1 * deriv fM (competingMigrant p x) + fM (competingMigrant p x) +
          q * x 2 * deriv fN (competingNonMigrant q x),
        p * x 1 * deriv fM (competingMigrant p x) +
          x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x)],
        ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]] := by rfl

@[simp, grind =] theorem popJacobian_zero_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 0 0 = 0 := by rfl
@[simp, grind =] theorem popJacobian_zero_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 0 1 = x 1 * deriv fM (competingMigrant p x) +
      fM (competingMigrant p x) + q * x 2 * deriv fN (competingNonMigrant q x) := by rfl
@[simp, grind =] theorem popJacobian_zero_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 0 2 = p * x 1 * deriv fM (competingMigrant p x) +
      x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x) := by rfl
@[simp, grind =] theorem popJacobian_one_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 1 0 = φ * sM := by rfl
@[simp, grind =] theorem popJacobian_one_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 1 1 = 0 := by rfl
@[simp, grind =] theorem popJacobian_one_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 1 2 = 0 := by rfl
@[simp, grind =] theorem popJacobian_two_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 2 0 = (1 - φ) * sN := by rfl
@[simp, grind =] theorem popJacobian_two_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 2 1 = 0 := by rfl
@[simp, grind =] theorem popJacobian_two_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popJacobian fM fN sM sN p q φ x 2 2 = 0 := by rfl

@[simp, grind =] theorem popJacobian_at_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) :
    popJacobian fM fN sM sN p q φ 0 = popMatrix fM fN sM sN p q φ 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def coordCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

@[simp] private lemma coordCLM_apply (i : Fin 3) (x : Fin 3 → ℝ) : coordCLM i x = x i := rfl

private lemma hasFDerivAt_competingMigrant (p : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (competingMigrant p) (coordCLM 1 + p • coordCLM 2) x :=
  ((coordCLM 1).hasFDerivAt.add (((coordCLM 2).hasFDerivAt (x := x)).const_mul p)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ competingMigrant_apply p y)

private lemma hasFDerivAt_competingNonMigrant (q : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (competingNonMigrant q) (coordCLM 2 + q • coordCLM 1) x :=
  ((coordCLM 2).hasFDerivAt.add (((coordCLM 1).hasFDerivAt (x := x)).const_mul q)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ competingNonMigrant_apply q y)

/-- Fréchet differentiability of `popStep` at every state `x ∈ nonnegCone`, with derivative
given by multiplication by `popJacobian`. -/
theorem hasFDerivAt_popStep {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) :
    HasFDerivAt (popStep fM fN sM sN p q φ)
      (Matrix.mulVecLin (popJacobian fM fN sM sN p q φ x)).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · have hfM := (hH1.differentiableAt (competingMigrant_nonneg hp hx)).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_competingMigrant p x)
    have hfN := (hH2.differentiableAt
      (competingNonMigrant_nonneg hq hx)).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_competingNonMigrant q x)
    refine (((hfM.mul (coordCLM 1).hasFDerivAt).add
      (hfN.mul (coordCLM 2).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        popStep_zero_apply fM fN sM sN p q φ y)).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine ((((coordCLM 0).hasFDerivAt (x := x)).const_mul (φ * sM)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ popStep_one_apply fM fN sM sN p q φ y)).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ((((coordCLM 0).hasFDerivAt (x := x)).const_mul ((1 - φ) * sN)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ popStep_two_apply fM fN sM sN p q φ y)).congr_fderiv ?_
    ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Characteristic polynomial of `popJacobian` at any state `x`. -/
theorem charpoly_popJacobian (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    (popJacobian fM fN sM sN p q φ x).charpoly =
      X * (X ^ 2 - C (φ * sM * (popJacobian fM fN sM sN p q φ x) 0 1 +
        (1 - φ) * sN * (popJacobian fM fN sM sN p q φ x) 0 2)) := by
  set J := popJacobian fM fN sM sN p q φ x
  have htr : J.trace = 0 := by simp [J, Matrix.trace_fin_three]
  have hdet : J.det = 0 := by simp [J, Matrix.det_fin_three]
  have hmin : (J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
      (J 1 1 * J 2 2 - J 1 2 * J 2 1) = -(φ * sM * J 0 1 + (1 - φ) * sN * J 0 2) := by
    simp [J]; ring
  rw [Matrix.charpoly_fin_three_eq, htr, hdet, hmin, map_zero, map_neg, zero_mul, sub_zero,
    sub_zero]; ring

/-- Schur stability characterization for `popJacobian`: its eigenvalues lie strictly inside the
open unit disk if and only if `|φ s_M J_{0,1} + (1 - φ) s_N J_{0,2}| < 1`. -/
theorem isSchurStable_popJacobian_iff (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    (popJacobian fM fN sM sN p q φ x).IsSchurStable ↔
      |φ * sM * (popJacobian fM fN sM sN p q φ x) 0 1 +
        (1 - φ) * sN * (popJacobian fM fN sM sN p q φ x) 0 2| < 1 := by
  set J := popJacobian fM fN sM sN p q φ x
  set c := φ * sM * J 0 1 + (1 - φ) * sN * J 0 2
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    charpoly_popJacobian fM fN sM sN p q φ x, Polynomial.hasRootsInUnitDisk_iff]
  constructor
  · intro hroots; rcases le_or_gt 0 c with hc | hc
    · have hz : Polynomial.aeval (Real.sqrt c : ℂ) (X * (X ^ 2 - C c)) = 0 := by
        simp only [map_mul, aeval_X, map_sub, map_pow, aeval_C]
        change (Real.sqrt c : ℂ) * ((Real.sqrt c : ℂ) ^ 2 - (c : ℂ)) = 0
        norm_cast; rw [Real.sq_sqrt hc, sub_self, mul_zero]
      have hlt := hroots (Real.sqrt c : ℂ) hz
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c)] at hlt
      rw [abs_of_nonneg hc]; nlinarith [Real.sq_sqrt hc, Real.sqrt_nonneg c]
    · set z : ℂ := Complex.I * (Real.sqrt (-c) : ℂ)
      have hz2 : z ^ 2 = (c : ℂ) := by
        dsimp [z]; rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow,
          Real.sq_sqrt (neg_nonneg.mpr hc.le), Complex.ofReal_neg, neg_neg]
      have hz : Polynomial.aeval z (X * (X ^ 2 - C c)) = 0 := by
        simp only [map_mul, aeval_X, map_sub, map_pow, aeval_C, hz2]
        change z * ((c : ℂ) - (c : ℂ)) = 0; rw [sub_self, mul_zero]
      have hlt := hroots z hz
      have hnorm : ‖z‖ = Real.sqrt (-c) := by
        simp [z, Real.norm_of_nonneg (Real.sqrt_nonneg (-c))]
      rw [hnorm] at hlt; rw [abs_of_neg hc]
      nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le), Real.sqrt_nonneg (-c)]
  · intro hc z hz
    simp only [map_mul, aeval_X, map_sub, map_pow, aeval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | hz2
    · simp
    · have h1 : ‖z ^ 2‖ = ‖(c : ℂ)‖ := congrArg norm hz2
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1; nlinarith [norm_nonneg z]

/-- At any equilibrium `x` with positive juvenile coordinate `0 < x 0`, the nontrivial squared
eigenvalue of `popJacobian` equals `1 + x 0 * deriv (qPhi ...) (x 0)`. -/
theorem popJacobian_sq_trace_at_fixedPoint {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Icc 0 1)
    (hx0 : 0 < x 0) (hfix : popStep fM fN sM sN p q φ x = x) :
    φ * sM * (popJacobian fM fN sM sN p q φ x) 0 1 +
      (1 - φ) * sN * (popJacobian fM fN sM sN p q φ x) 0 2 =
      1 + x 0 * deriv (qPhi fM fN sM sN p q φ) (x 0) := by
  obtain ⟨hq1, hx1, hx2⟩ := (popStep_eq_self_iff_qPhi_eq_one hx0).mp hfix
  have hzm : competingMigrant p x = d1 sM sN p φ * x 0 := by
    rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
  have hzn : competingNonMigrant q x = d2 sM sN q φ * x 0 := by
    rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
  have hq1' := hq1; rw [qPhi_apply] at hq1'
  rw [popJacobian_zero_one, popJacobian_zero_two, hzm, hzn, hx1, hx2,
    deriv_qPhi hH1 hH2 hp hq hφ hx0.le]
  rw [d1_apply, d2_apply] at hq1' ⊢; linear_combination hq1'

private lemma not_isDiscreteLyapunovStableIn_of_popJacobian_sq_gt_one
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {xstar : Fin 3 → ℝ} {s : Set (Fin 3 → ℝ)}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hxstar : xstar ∈ nonnegCone)
    (hfix : popStep fM fN sM sN p q φ xstar = xstar)
    (hgt : 1 < φ * sM * (popJacobian fM fN sM sN p q φ xstar) 0 1 +
      (1 - φ) * sN * (popJacobian fM fN sM sN p q φ xstar) 0 2)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      xstar + t • ![Real.sqrt (φ * sM * (popJacobian fM fN sM sN p q φ xstar) 0 1 +
          (1 - φ) * sN * (popJacobian fM fN sM sN p q φ xstar) 0 2),
        φ * sM, (1 - φ) * sN] ∈ s) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) s xstar := by
  set J := popJacobian fM fN sM sN p q φ xstar
  set c := φ * sM * J 0 1 + (1 - φ) * sN * J 0 2
  have hc_pos : 0 < c := zero_lt_one.trans hgt
  set μ := Real.sqrt c
  have hμ : 1 < μ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hgt
  have hμ_sq : μ * μ = c := Real.mul_self_sqrt hc_pos.le
  have hneg_sq : (-μ) * (-μ) = c := by simpa using hμ_sq
  have hJeig : ∀ r : ℝ, r * r = c →
      J *ᵥ ![r, φ * sM, (1 - φ) * sN] = r • ![r, φ * sM, (1 - φ) * sN] := fun r hr ↦ by
    ext i; fin_cases i <;> simp [J, hr, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hJTeig : ∀ r : ℝ, r * r = c →
      Jᵀ *ᵥ ![r, J 0 1, J 0 2] = r • ![r, J 0 1, J 0 2] := fun r hr ↦ by
    ext i; fin_cases i <;> simp [J, hr, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hdot_ne : ∀ r : ℝ, r * r = c → ![r, J 0 1, J 0 2] ⬝ᵥ ![r, φ * sM, (1 - φ) * sN] ≠ 0 :=
    fun r hr ↦ by
      have hd : ![r, J 0 1, J 0 2] ⬝ᵥ ![r, φ * sM, (1 - φ) * sN] = 2 * c := by
        simp [dotProduct, Fin.sum_univ_three, hr, c]; ring
      linarith
  have hker : ∀ w : Fin 3 → ℝ, ![μ, J 0 1, J 0 2] ⬝ᵥ w = 0 →
      ![-μ, J 0 1, J 0 2] ⬝ᵥ w = 0 → J *ᵥ w = 0 := fun w h1 h2 ↦ by
    have h1' : μ * w 0 + J 0 1 * w 1 + J 0 2 * w 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h1
    have h2' : -μ * w 0 + J 0 1 * w 1 + J 0 2 * w 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h2
    have hw0 : w 0 = 0 := by nlinarith [hμ, h1', h2']
    ext i; fin_cases i
    · change (J *ᵥ w) 0 = 0; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [show J 0 0 = 0 from rfl, zero_mul, zero_add]; linarith [h1', h2']
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0]
    · simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0]
  exact Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero
    hfix (hasFDerivAt_popStep hH1 hH2 hp hq hxstar) (fun _ ↦ rfl) hμ
    (hJeig μ hμ_sq) (hJTeig μ hμ_sq) (hdot_ne μ hμ_sq)
    (hJeig (-μ) hneg_sq) (hJTeig (-μ) hneg_sq) (hdot_ne (-μ) hneg_sq) hker hs

/-! ### 2. Stability and Instability of the Extinction Equilibrium -/

private lemma continuousAt_popMatrix_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN) :
    ContinuousAt (popMatrix fM fN sM sN p q φ) 0 := by
  have hcM : ContinuousAt (fun x : Fin 3 → ℝ ↦ fM (competingMigrant p x)) 0 :=
    ContinuousAt.comp (by rw [competingMigrant_zero]; exact hH1.continuousAt le_rfl)
      (hasFDerivAt_competingMigrant p 0).continuousAt
  have hcN : ContinuousAt (fun x : Fin 3 → ℝ ↦ fN (competingNonMigrant q x)) 0 :=
    ContinuousAt.comp (by rw [competingNonMigrant_zero]; exact hH2.continuousAt le_rfl)
      (hasFDerivAt_competingNonMigrant q 0).continuousAt
  set raw : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun x ↦
    ![![0, fM (competingMigrant p x), fN (competingNonMigrant q x)],
      ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]]
  have hraw : ContinuousAt raw 0 := by
    rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
    fin_cases i <;> fin_cases j <;> simp [raw, continuousAt_const, hcM, hcN]
  exact ((continuous_matrixOf.mpr continuous_id).continuousAt.comp hraw).congr
    (Filter.Eventually.of_forall fun _ ↦ by rw [popMatrix_def]; rfl)

/-- For `φ ∈ [0, φ₁)`, the extinction equilibrium `0` is Lyapunov unstable relative to
`nonnegCone`. -/
theorem origin_not_isDiscreteLyapunovStableIn_of_lt_phiThreshold
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Ico 0 (phiThreshold fM fN sM sN)) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) nonnegCone 0 := by
  have hφ_Icc : φ ∈ Set.Icc 0 1 := ⟨hφ.1, (hφ.2.trans (phiThreshold_mem_Ioo hH1 hH2).2).le⟩
  have hr0_gt : 1 < r0 fM fN sM sN p q 0 φ := origin_r0_gt_one_of_lt_phiThreshold hH1 hH2 hφ.2
  have hr0_pos : 0 < r0 fM fN sM sN p q 0 φ := zero_lt_one.trans hr0_gt
  set r := Real.sqrt (r0 fM fN sM sN p q 0 φ)
  have hr_gt : 1 < r := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr0_gt
  set v : Fin 3 → ℝ := ![r, φ * sM, (1 - φ) * sN]
  have hv : ∀ i, 0 ≤ v i := fun i ↦ by
    fin_cases i
    · exact (zero_lt_one.trans hr_gt).le
    · exact mul_nonneg hφ_Icc.1 hH1.sM_pos.le
    · exact mul_nonneg (sub_nonneg.mpr hφ_Icc.2) hH2.sN_pos.le
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp only [v, Matrix.cons_val_zero, Pi.zero_apply] at h0; linarith
  have hP0v : popMatrix fM fN sM sN p q φ 0 *ᵥ v = r • v := by
    ext i; fin_cases i
    · change (popMatrix fM fN sM sN p q φ 0 *ᵥ v) 0 = (r • v) 0
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, popMatrix_zero_zero,
        popMatrix_zero_one, popMatrix_zero_two, competingMigrant_zero, competingNonMigrant_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, zero_add,
        Pi.smul_apply, smul_eq_mul]
      calc fM 0 * (φ * sM) + fN 0 * ((1 - φ) * sN) = r0 fM fN sM sN p q 0 φ := by
            rw [r0_apply, competingMigrant_zero, competingNonMigrant_zero]; ring
        _ = r * r := (Real.mul_self_sqrt hr0_pos.le).symm
    · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hP_nonneg : ∀ x : Fin 3 → ℝ, (∀ k, 0 ≤ x k) →
      ∀ i j, 0 ≤ popMatrix fM fN sM sN p q φ x i j := fun x hx i j ↦ by
    have hx_cone : x ∈ nonnegCone := mem_nonnegCone_iff.mpr hx
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, popMatrix_zero_zero,
        popMatrix_zero_one, popMatrix_zero_two, popMatrix_one_zero, popMatrix_one_one,
        popMatrix_one_two, popMatrix_two_zero, popMatrix_two_one, popMatrix_two_two, le_refl]
    · exact hH1.hnonneg _ (competingMigrant_nonneg hp hx_cone)
    · exact hH2.nonneg (competingNonMigrant_nonneg hq hx_cone)
    · exact mul_nonneg hφ_Icc.1 hH1.sM_pos.le
    · exact mul_nonneg (sub_nonneg.mpr hφ_Icc.2) hH2.sN_pos.le
  rw [funext (popStep_eq_mulVec fM fN sM sN p q φ), nonnegCone_def]
  exact Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig
    (continuousAt_popMatrix_zero hH1 hH2) hv hv_ne hr_gt hP0v hP_nonneg

/-- For `φ ∈ [0, φ₁)`, the extinction equilibrium `0` is unconditionally Lyapunov unstable. -/
theorem origin_not_isDiscreteLyapunovStable_of_lt_phiThreshold
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Ico 0 (phiThreshold fM fN sM sN)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (popStep fM fN sM sN p q φ) 0 := fun h ↦
  origin_not_isDiscreteLyapunovStableIn_of_lt_phiThreshold hH1 hH2 hp hq hφ
    (h.isDiscreteLyapunovStableIn nonnegCone)

/-- For `φ ∈ (φ₁, 1]`, the extinction equilibrium `0` is locally asymptotically stable. -/
theorem origin_isDiscreteLocallyAsymptoticallyStable_of_phiThreshold_lt
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Ioc (phiThreshold fM fN sM sN) 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) 0 := by
  have hφ_Icc : φ ∈ Set.Icc 0 1 := ⟨((phiThreshold_mem_Ioo hH1 hH2).1.trans hφ.1).le, hφ.2⟩
  have hr0_nn : 0 ≤ r0 fM fN sM sN p q 0 φ := r0_nonneg hH1.hnonneg (fun _ hz ↦ hH2.nonneg hz)
    hH1.sM_pos.le hH2.sN_pos.le hp hq hφ_Icc zero_mem_nonnegCone
  have hρ : (popJacobian fM fN sM sN p q φ 0).perronRoot < 1 := by
    rw [popJacobian_at_zero, perronRoot_popMatrix hr0_nn, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr0_nn (origin_r0_lt_one_of_phiThreshold_lt hH1 hH2 hφ.1)
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one
    (popStep_at_zero fM fN sM sN p q φ)
    (hasFDerivAt_popStep hH1 hH2 hp hq zero_mem_nonnegCone) hρ

/-- For `φ ∈ (φ₁, 1]`, the extinction equilibrium `0` is locally asymptotically stable relative
to `nonnegCone`. -/
theorem origin_isDiscreteLocallyAsymptoticallyStableIn_of_phiThreshold_lt
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Ioc (phiThreshold fM fN sM sN) 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (popStep fM fN sM sN p q φ) nonnegCone 0 :=
  (origin_isDiscreteLocallyAsymptoticallyStable_of_phiThreshold_lt hH1 hH2 hp hq hφ
    ).isDiscreteLocallyAsymptoticallyStableIn nonnegCone

/-! ### 3. Supercritical Stability, Subthreshold Instability, and Uniqueness for `φ ∈ (0, 1)` -/

/-- At any supercritical root `x₀ > C₀ / d₁(φ)` of `Q_φ(x₀) = 1` for `φ ∈ (0, 1)`, the squared
eigenvalue `1 + x₀ Q_φ'(x₀)` lies strictly in `(0, 1)`. -/
theorem one_add_mul_deriv_qPhi_mem_Ioo {fM fN : ℝ → ℝ} {sM sN p q C₀ φ x₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Ioo 0 1)
    (hx₀ : C₀ / d1 sM sN p φ < x₀) (hroot : qPhi fM fN sM sN p q φ x₀ = 1) :
    1 + x₀ * deriv (qPhi fM fN sM sN p q φ) x₀ ∈ Set.Ioo 0 1 := by
  have hφ_Icc := Set.Ioo_subset_Icc_self hφ
  have hd1 := d1_pos hH1.sM_pos hH2.sN_pos hp hφ_Icc
  have hd2 := d2_pos hH1.sM_pos hH2.sN_pos hq hφ_Icc
  have hx₀_pos : 0 < x₀ := lt_trans (div_pos hH1.hC₀_pos hd1) hx₀
  set z₁ := d1 sM sN p φ * x₀; set z₂ := d2 sM sN q φ * x₀
  have hz₁_gt : C₀ < z₁ := by rwa [div_lt_iff₀ hd1, mul_comm] at hx₀
  have hz₂_pos : 0 < z₂ := mul_pos hd2 hx₀_pos
  rw [deriv_qPhi hH1 hH2 hp hq hφ_Icc hx₀_pos.le]
  have hid : 1 + x₀ * (d1 sM sN p φ * φ * sM * deriv fM z₁ +
        d2 sM sN q φ * (1 - φ) * sN * deriv fN z₂) =
      φ * sM * (fM z₁ + z₁ * deriv fM z₁) + (1 - φ) * sN * (fN z₂ + z₂ * deriv fN z₂) := by
    have hq := hroot; rw [qPhi_apply] at hq; dsimp [z₁, z₂]
    linarith [show x₀ * (d1 sM sN p φ * φ * sM * deriv fM (d1 sM sN p φ * x₀) +
        d2 sM sN q φ * (1 - φ) * sN * deriv fN (d2 sM sN q φ * x₀)) =
      φ * sM * ((d1 sM sN p φ * x₀) * deriv fM (d1 sM sN p φ * x₀)) +
        (1 - φ) * sN * ((d2 sM sN q φ * x₀) * deriv fN (d2 sM sN q φ * x₀)) by ring]
  refine ⟨hid ▸ add_pos (mul_pos (mul_pos hφ.1 hH1.sM_pos)
      (hH1.add_mul_deriv_pos (hH1.hC₀_pos.trans hz₁_gt)))
    (mul_pos (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos) (hH2.add_mul_deriv_pos hz₂_pos.le)), ?_⟩
  have hneg1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hd1 hφ.1) hH1.sM_pos)
    (hH1.hderiv_neg_gt z₁ hz₁_gt)
  have hneg2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hd2 (sub_pos.mpr hφ.2)) hH2.sN_pos)
    (hH2.hderiv_neg z₂ hz₂_pos.le)
  nlinarith [mul_neg_of_pos_of_neg hx₀_pos (add_neg hneg1 hneg2)]

/-- At any supercritical root `x₀ > C₀ / d₁(φ)` of `Q_φ(x₀) = 1` for `φ ∈ (0, 1)`,
`|x₀ Q_φ'(x₀)| < 1`. -/
theorem abs_mul_deriv_qPhi_lt_one {fM fN : ℝ → ℝ} {sM sN p q C₀ φ x₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Ioo 0 1)
    (hx₀ : C₀ / d1 sM sN p φ < x₀) (hroot : qPhi fM fN sM sN p q φ x₀ = 1) :
    |x₀ * deriv (qPhi fM fN sM sN p q φ) x₀| < 1 := by
  obtain ⟨h0, h1⟩ := one_add_mul_deriv_qPhi_mem_Ioo hH1 hH2 hp hq hφ hx₀ hroot
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The Jacobian `popJacobian` at `upperPositiveEquilibrium` is Schur stable for every
`φ ∈ (0, 1)`. -/
theorem isSchurStable_popJacobian_upperPositiveEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    (popJacobian fM fN sM sN p q φ
      (upperPositiveEquilibrium fM fN sM sN p q C₀ φ)).IsSchurStable := by
  have hx0 : 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0 := by
    rw [upperPositiveEquilibrium_zero]; exact upperEggEquilibrium_pos hH1 hH2 hH3 hφ
  rw [isSchurStable_popJacobian_iff,
    popJacobian_sq_trace_at_fixedPoint hH1 hH2 hH3.p_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ)
      hx0 (popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ),
    upperPositiveEquilibrium_zero]
  obtain ⟨h0, h1⟩ := one_add_mul_deriv_qPhi_mem_Ioo hH1 hH2 hH3.p_pos hH3.q_pos hφ
    (crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ) (qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ)
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- For every `φ ∈ (0, 1)`, the supercritical positive equilibrium `upperPositiveEquilibrium`
is locally asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ)
      (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ)
    (hasFDerivAt_popStep hH1 hH2 hH3.p_pos.le hH3.q_pos.le
      (posCone_subset_nonnegCone (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ)))
    (isSchurStable_popJacobian_upperPositiveEquilibrium hH1 hH2 hH3 hφ)

/-- Local asymptotic stability of `upperPositiveEquilibrium` relative to `posCone`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_posCone_upperPositiveEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (popStep fM fN sM sN p q φ) posCone
      (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) :=
  (isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 hφ
    ).isDiscreteLocallyAsymptoticallyStableIn posCone

/-- Local asymptotic stability of `upperPositiveEquilibrium` relative to `nonnegCone`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_nonnegCone_upperPositiveEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (popStep fM fN sM sN p q φ) nonnegCone
      (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) :=
  (isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 hφ
    ).isDiscreteLocallyAsymptoticallyStableIn nonnegCone

/-- For `φ ∈ (0, 1)`, every nonzero fixed point of `popStep` in `nonnegCone` belongs to
`posCone`. -/
theorem nonzero_nonnegCone_fixedPoint_mem_posCone {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    {x : Fin 3 → ℝ} (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hφ : φ ∈ Set.Ioo 0 1) (hx : x ∈ nonnegCone) (hne : x ≠ 0)
    (hfix : popStep fM fN sM sN p q φ x = x) : x ∈ posCone := by
  have hx1 : x 1 = φ * sM * x 0 := by simpa using (congrFun hfix 1).symm
  have hx2 : x 2 = (1 - φ) * sN * x 0 := by simpa using (congrFun hfix 2).symm
  have hx0_pos : 0 < x 0 := lt_of_le_of_ne (mem_nonnegCone_iff.mp hx 0) fun h0 ↦ hne
    (by ext i; fin_cases i <;> simp [hx1, hx2, ← h0])
  rw [mem_posCone_iff]; intro i; fin_cases i
  · exact hx0_pos
  · change 0 < x 1; rw [hx1]; exact mul_pos (mul_pos hφ.1 hH1.sM_pos) hx0_pos
  · change 0 < x 2; rw [hx2]; exact mul_pos (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos) hx0_pos

/-- Every positive fixed point `x ∈ posCone` for `φ ∈ (0, 1)` either equals
`upperPositiveEquilibrium` or has juvenile density strictly below `C₀ / d₁(φ)`. -/
theorem posEquilibrium_eq_upper_or_lt_crit {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x) :
    x = upperPositiveEquilibrium fM fN sM sN p q C₀ φ ∨ x 0 < C₀ / d1 sM sN p φ := by
  rcases le_or_gt (C₀ / d1 sM sN p φ) (x 0) with hge | hlt
  · obtain ⟨hq1, hx1, hx2⟩ := (popStep_eq_self_iff_qPhi_eq_one (mem_posCone_iff.mp hx 0)).mp hfix
    have hx0_eq := eq_upperEggEquilibrium_of_ge_crit hH1 hH2 hH3 hφ hge hq1
    exact Or.inl (by ext i; fin_cases i <;> simp [hx1, hx2, hx0_eq])
  · exact Or.inr hlt

/-- For `φ ∈ (φ₁, 1)`, `Q_φ(x) = 1` admits a unique subthreshold solution in `(0, C₀ / d₁(φ))`. -/
theorem existsUnique_qPhi_eq_one_lt_crit_of_phiThreshold_lt {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hφ : φ ∈ Set.Ioo (phiThreshold fM fN sM sN) 1) :
    ∃! x₀, x₀ ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ) ∧ qPhi fM fN sM sN p q φ x₀ = 1 := by
  have hφ_Ioo : φ ∈ Set.Ioo 0 1 := ⟨(phiThreshold_mem_Ioo hH1 hH2).1.trans hφ.1, hφ.2⟩
  set c := C₀ / d1 sM sN p φ
  have hc_pos : 0 < c := div_pos hH1.hC₀_pos
    (d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos (Set.Ioo_subset_Icc_self hφ_Ioo))
  have hq0 : qPhi fM fN sM sN p q φ 0 < 1 := by
    rw [qPhi_at_zero]; exact origin_r0_lt_one_of_phiThreshold_lt hH1 hH2 hφ.1
  have hqc : 1 < qPhi fM fN sM sN p q φ c := by
    linarith [fPhiM_lt_fPhiN_at_crit hH1 hH2 hH3.p_pos hH3.q_pos
        (hH3.one_lt_mul_fN_c0_div_p hH1 hH2) hH3.hq_sM hH3.hp_sN hφ_Ioo,
      qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ c]
  have hcont : ContinuousOn (qPhi fM fN sM sN p q φ) (Set.Icc 0 c) := fun w hw ↦
    (hasDerivAt_qPhi hH1 hH2 hH3.p_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ_Ioo)
      hw.1).continuousAt.continuousWithinAt
  obtain ⟨x₀, hxIcc, hx1⟩ := intermediate_value_Icc hc_pos.le hcont ⟨hq0.le, hqc.le⟩
  have hxIoo : x₀ ∈ Set.Ioo 0 c := ⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ hq0.ne (h ▸ hx1)),
    lt_of_le_of_ne hxIcc.2 (fun h ↦ hqc.ne' (h ▸ hx1))⟩
  exact ⟨x₀, ⟨hxIoo, hx1⟩, fun y ⟨hyIoo, hy1⟩ ↦
    hH3.hsubthreshold_unique φ hφ_Ioo y hyIoo x₀ hxIoo hy1 hx1⟩

/-- For `φ ∈ (φ₁, 1)`, `popStep` admits a unique subthreshold positive fixed point `x** ∈ posCone`
with `x** 0 < C₀ / d₁(φ)` in addition to `upperPositiveEquilibrium`. -/
theorem existsUnique_subthreshold_positiveEquilibrium_of_phiThreshold_lt
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hφ : φ ∈ Set.Ioo (phiThreshold fM fN sM sN) 1) :
    ∃! x : Fin 3 → ℝ,
      x ∈ posCone ∧ x 0 < C₀ / d1 sM sN p φ ∧ popStep fM fN sM sN p q φ x = x := by
  have hφ_Ioo : φ ∈ Set.Ioo 0 1 := ⟨(phiThreshold_mem_Ioo hH1 hH2).1.trans hφ.1, hφ.2⟩
  obtain ⟨x₀, ⟨hx₀_Ioo, hq1⟩, huniq⟩ :=
    existsUnique_qPhi_eq_one_lt_crit_of_phiThreshold_lt hH1 hH2 hH3 hφ
  set xstar : Fin 3 → ℝ := ![x₀, φ * sM * x₀, (1 - φ) * sN * x₀]
  have hx_pos : xstar ∈ posCone := by
    rw [mem_posCone_iff]; intro i; fin_cases i
    · exact hx₀_Ioo.1
    · exact mul_pos (mul_pos hφ_Ioo.1 hH1.sM_pos) hx₀_Ioo.1
    · exact mul_pos (mul_pos (sub_pos.mpr hφ_Ioo.2) hH2.sN_pos) hx₀_Ioo.1
  refine ⟨xstar, ⟨hx_pos, hx₀_Ioo.2,
    (popStep_eq_self_iff_qPhi_eq_one hx₀_Ioo.1).mpr ⟨hq1, rfl, rfl⟩⟩, ?_⟩
  rintro y ⟨hy_pos, hy_lt, hy_fix⟩
  have hy0_pos := mem_posCone_iff.mp hy_pos 0
  obtain ⟨hy_q1, hy1, hy2⟩ := (popStep_eq_self_iff_qPhi_eq_one hy0_pos).mp hy_fix
  have hy0_eq : y 0 = x₀ := huniq (y 0) ⟨⟨hy0_pos, hy_lt⟩, hy_q1⟩
  ext i; fin_cases i <;> simp [xstar, hy0_eq, hy1, hy2]

/-- Whenever `0 < deriv (qPhi ...) x₀` at a positive root `x₀ > 0`, the squared Jacobian
eigenvalue `1 + x₀ Q_φ'(x₀)` strictly exceeds `1`. -/
theorem one_lt_one_add_mul_deriv_qPhi_of_deriv_pos {fM fN : ℝ → ℝ} {sM sN p q φ x₀ : ℝ}
    (hx₀ : 0 < x₀) (hderiv : 0 < deriv (qPhi fM fN sM sN p q φ) x₀) :
    1 < 1 + x₀ * deriv (qPhi fM fN sM sN p q φ) x₀ := by linarith [mul_pos hx₀ hderiv]

/-- Hyperbolic Lyapunov instability relative to `posCone` of any positive fixed point `x` with
`0 < deriv (qPhi ...) (x 0)`. -/
theorem not_isDiscreteLyapunovStableIn_of_subthreshold_deriv_pos
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hderiv : 0 < deriv (qPhi fM fN sM sN p q φ) (x 0)) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) posCone x := by
  have hx_pos := mem_posCone_iff.mp hx
  have hgt : 1 < φ * sM * (popJacobian fM fN sM sN p q φ x) 0 1 +
      (1 - φ) * sN * (popJacobian fM fN sM sN p q φ x) 0 2 := by
    rw [popJacobian_sq_trace_at_fixedPoint hH1 hH2 hp hq (Set.Ioo_subset_Icc_self hφ)
      (hx_pos 0) hfix]
    exact one_lt_one_add_mul_deriv_qPhi_of_deriv_pos (hx_pos 0) hderiv
  refine not_isDiscreteLyapunovStableIn_of_popJacobian_sq_gt_one hH1 hH2 hp.le hq.le
    (posCone_subset_nonnegCone hx) hfix hgt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_Ioi] at ht; rw [mem_posCone_iff]; intro i; fin_cases i
  · exact add_pos_of_pos_of_nonneg (hx_pos 0) (mul_nonneg ht.le (Real.sqrt_nonneg _))
  · exact add_pos (hx_pos 1) (mul_pos ht (mul_pos hφ.1 hH1.sM_pos))
  · exact add_pos (hx_pos 2) (mul_pos ht (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos))

/-- Unconditional hyperbolic Lyapunov instability of any positive fixed point `x` with
`0 < deriv (qPhi ...) (x 0)`. -/
theorem not_isDiscreteLyapunovStable_of_subthreshold_deriv_pos
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hderiv : 0 < deriv (qPhi fM fN sM sN p q φ) (x 0)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (popStep fM fN sM sN p q φ) x := fun h ↦
  not_isDiscreteLyapunovStableIn_of_subthreshold_deriv_pos hH1 hH2 hp hq hφ hx hfix hderiv
    (h.isDiscreteLyapunovStableIn posCone)

/-! #### Monotone 1D Scalar Iteration Helpers and Exact 2-Step Ray Invariance -/

private lemma fixedPt_of_tendsto_iterate_Ici {g : ℝ → ℝ} {z L : ℝ}
    (hcont : ContinuousOn g (Set.Ici 0)) (hL_nn : 0 ≤ L) (hnn : ∀ k : ℕ, 0 ≤ g^[k] z)
    (htend : Tendsto (fun k : ℕ ↦ g^[k] z) atTop (𝓝 L)) : g L = L := by
  have hg_tend := (hcont L hL_nn).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hnn))
  have hsucc_tend : Tendsto (fun k : ℕ ↦ g (g^[k] z)) atTop (𝓝 L) := by
    simpa [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hg_tend hsucc_tend

private lemma tendsto_const_of_fixedPt {g : ℝ → ℝ} {c : ℝ} (hgc : g c = c) :
    Tendsto (fun k : ℕ ↦ g^[k] c) atTop (𝓝 c) :=
  tendsto_const_nhds.congr fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, hgc]

private lemma tendsto_iterate_up_of_strictMonoOn_Ici {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Ici 0)) (hmono : StrictMonoOn g (Set.Ici 0))
    (ha : 0 ≤ a) (hab : a < b) (hga : g a = a) (hgb : g b = b)
    (hgt : ∀ w ∈ Set.Ioo a b, w < g w) {z : ℝ} (hz : z ∈ Set.Ioc a b) :
    Tendsto (fun k : ℕ ↦ g^[k] z) atTop (𝓝 b) := by
  rcases eq_or_lt_of_le hz.2 with hzb | hlt
  · rw [hzb]; exact tendsto_const_of_fixedPt hgb
  · have hmem : ∀ k : ℕ, g^[k] z ∈ Set.Ioo a b := fun k ↦ by
      induction k with
      | zero => exact ⟨hz.1, hlt⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']; have hw_nn := ha.trans ih.1.le
        exact ⟨hga ▸ hmono ha hw_nn ih.1, hgb ▸ hmono hw_nn (ha.trans hab.le) ih.2⟩
    have hmon_seq : Monotone (fun k : ℕ ↦ g^[k] z) := monotone_nat_of_le_succ fun k ↦ by
      rw [Function.iterate_succ_apply']; exact (hgt _ (hmem k)).le
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ g^[k] z) :=
      ⟨b, by rintro _ ⟨k, rfl⟩; exact (hmem k).2.le⟩
    set L := ⨆ k : ℕ, g^[k] z
    have htend := tendsto_atTop_ciSup hmon_seq hbdd
    have hz_le_L : z ≤ L := le_ciSup hbdd 0
    have hL_le_b : L ≤ b := ciSup_le fun k ↦ (hmem k).2.le
    have hgL := fixedPt_of_tendsto_iterate_Ici hcont (ha.trans (hz.1.le.trans hz_le_L))
      (fun k ↦ ha.trans (hmem k).1.le) htend
    rcases eq_or_lt_of_le hL_le_b with hEq | hLt
    · rwa [← hEq]
    · exact absurd hgL.symm (hgt L ⟨lt_of_lt_of_le hz.1 hz_le_L, hLt⟩).ne

private lemma tendsto_iterate_down_of_strictMonoOn_Ici {g : ℝ → ℝ} {a z : ℝ}
    (hcont : ContinuousOn g (Set.Ici 0)) (hmono : StrictMonoOn g (Set.Ici 0))
    (ha : 0 ≤ a) (haz : a ≤ z) (hga : g a = a) (hlt : ∀ w ∈ Set.Ioc a z, g w < w) :
    Tendsto (fun k : ℕ ↦ g^[k] z) atTop (𝓝 a) := by
  rcases eq_or_lt_of_le haz with hza | hgt
  · rw [← hza]; exact tendsto_const_of_fixedPt hga
  · have hmem : ∀ k : ℕ, g^[k] z ∈ Set.Ioc a z := fun k ↦ by
      induction k with
      | zero => exact ⟨hgt, le_rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hga ▸ hmono ha (ha.trans ih.1.le) ih.1, (hlt _ ih).le.trans ih.2⟩
    have hanti_seq : Antitone (fun k : ℕ ↦ g^[k] z) := antitone_nat_of_succ_le fun k ↦ by
      rw [Function.iterate_succ_apply']; exact (hlt _ (hmem k)).le
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ g^[k] z) :=
      ⟨a, by rintro _ ⟨k, rfl⟩; exact (hmem k).1.le⟩
    set L := ⨅ k : ℕ, g^[k] z
    have htend := tendsto_atTop_ciInf hanti_seq hbdd
    have ha_le_L : a ≤ L := le_ciInf fun k ↦ (hmem k).1.le
    have hgL := fixedPt_of_tendsto_iterate_Ici hcont (ha.trans ha_le_L)
      (fun k ↦ ha.trans (hmem k).1.le) htend
    rcases eq_or_lt_of_le ha_le_L with hEq | hGt
    · rwa [hEq]
    · exact absurd hgL (hlt L ⟨hGt, ciInf_le hbdd 0⟩).ne

private lemma tendsto_of_even_and_odd {α : Type*} [TopologicalSpace α] {seq : ℕ → α} {l : α}
    (heven : Tendsto (fun k : ℕ ↦ seq (2 * k)) atTop (𝓝 l))
    (hodd : Tendsto (fun k : ℕ ↦ seq (2 * k + 1)) atTop (𝓝 l)) : Tendsto seq atTop (𝓝 l) := by
  rw [tendsto_atTop'] at heven hodd ⊢; intro U hU
  obtain ⟨K₁, hK₁⟩ := heven U hU; obtain ⟨K₂, hK₂⟩ := hodd U hU
  refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hK₁ k (by omega)
  · exact hK₂ k (by omega)

private def rayVec (sM sN φ u : ℝ) : Fin 3 → ℝ := ![u, φ * sM * u, (1 - φ) * sN * u]

private lemma popStep_two_iterate_rayVec (fM fN : ℝ → ℝ) (sM sN p q φ u : ℝ) :
    (popStep fM fN sM sN p q φ)^[2] (rayVec sM sN φ u) =
      rayVec sM sN φ (qPhi fM fN sM sN p q φ u * u) := by
  set y₁ := popStep fM fN sM sN p q φ (rayVec sM sN φ u)
  have hzm0 : competingMigrant p (rayVec sM sN φ u) = d1 sM sN p φ * u := by
    rw [competingMigrant_apply, d1_apply, rayVec]; simp; ring
  have hzn0 : competingNonMigrant q (rayVec sM sN φ u) = d2 sM sN q φ * u := by
    rw [competingNonMigrant_apply, d2_apply, rayVec]; simp; ring
  have hy₁0 : y₁ 0 = qPhi fM fN sM sN p q φ u * u := by
    dsimp [y₁]; rw [popStep_zero_apply, hzm0, hzn0, qPhi_apply]; simp [rayVec]; ring
  have hy₁1 : y₁ 1 = φ * sM * u := by simp [y₁, rayVec]
  have hy₁2 : y₁ 2 = (1 - φ) * sN * u := by simp [y₁, rayVec]
  have hzm1 : competingMigrant p y₁ = d1 sM sN p φ * u := by
    rw [competingMigrant_apply, d1_apply, hy₁1, hy₁2]; ring
  have hzn1 : competingNonMigrant q y₁ = d2 sM sN q φ * u := by
    rw [competingNonMigrant_apply, d2_apply, hy₁1, hy₁2]; ring
  change popStep fM fN sM sN p q φ y₁ = rayVec sM sN φ (qPhi fM fN sM sN p q φ u * u)
  ext i; fin_cases i
  · change popStep fM fN sM sN p q φ y₁ 0 = (rayVec sM sN φ (qPhi fM fN sM sN p q φ u * u)) 0
    rw [popStep_zero_apply, hzm1, hzn1, hy₁1, hy₁2, rayVec, Matrix.cons_val_zero, qPhi_apply]; ring
  · simp [rayVec, hy₁0]
  · simp [rayVec, hy₁0]

private lemma popStep_two_mul_iterate_rayVec (fM fN : ℝ → ℝ) (sM sN p q φ u : ℝ) (k : ℕ) :
    (popStep fM fN sM sN p q φ)^[2 * k] (rayVec sM sN φ u) =
      rayVec sM sN φ ((fun w ↦ qPhi fM fN sM sN p q φ w * w)^[k] u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply, ih,
      popStep_two_iterate_rayVec, Function.iterate_succ_apply']

private lemma one_lt_qPhi_on_Ioo_subthreshold
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ xsub : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hxsub_Ioo : xsub ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ))
    (hq_sub : qPhi fM fN sM sN p q φ xsub = 1)
    {w : ℝ} (hw : w ∈ Set.Ioo xsub (upperEggEquilibrium fM fN sM sN p q C₀ φ)) :
    1 < qPhi fM fN sM sN p q φ w := by
  set c := C₀ / d1 sM sN p φ
  rcases le_or_gt c w with hge | hlt
  · rw [← qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ]
    exact strictAntiOn_qPhi_Ici hH1 hH2 hH3.p_pos hH3.q_pos hφ hge
      (crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ).le hw.2
  · have hw_Ioo : w ∈ Set.Ioo 0 c := ⟨hxsub_Ioo.1.trans hw.1, hlt⟩
    have hw_ne : qPhi fM fN sM sN p q φ w ≠ 1 := fun h1 ↦
      hw.1.ne' (hH3.hsubthreshold_unique φ hφ w hw_Ioo xsub hxsub_Ioo h1 hq_sub)
    by_contra! hle
    have hlt1 : qPhi fM fN sM sN p q φ w < 1 := lt_of_le_of_ne hle hw_ne
    have hqc : 1 < qPhi fM fN sM sN p q φ c := by
      linarith [fPhiM_lt_fPhiN_at_crit hH1 hH2 hH3.p_pos hH3.q_pos
          (hH3.one_lt_mul_fN_c0_div_p hH1 hH2) hH3.hq_sM hH3.hp_sN hφ,
        qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ c]
    have hcont : ContinuousOn (qPhi fM fN sM sN p q φ) (Set.Icc w c) := fun y hy ↦
      (hasDerivAt_qPhi hH1 hH2 hH3.p_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ)
        (hw_Ioo.1.le.trans hy.1)).continuousAt.continuousWithinAt
    obtain ⟨y, hyIcc, hy1⟩ := intermediate_value_Icc hlt.le hcont ⟨hlt1.le, hqc.le⟩
    have hy_Ioo : y ∈ Set.Ioo 0 c :=
      ⟨hw_Ioo.1.trans_le hyIcc.1, lt_of_le_of_ne hyIcc.2 (fun h ↦ hqc.ne' (h ▸ hy1))⟩
    have hy_eq : y = xsub := hH3.hsubthreshold_unique φ hφ y hy_Ioo xsub hxsub_Ioo hy1 hq_sub
    linarith [hyIcc.1, hw.1]

/-- **Unconditional subthreshold instability**: under the standing fertility and competition
hypotheses alone, every positive equilibrium `x ∈ posCone` with `x 0 < C₀ / d₁(φ)` fails to be
Lyapunov stable relative to `posCone` (even at a non-hyperbolic tangent root). -/
theorem not_isDiscreteLyapunovStableIn_posCone_of_lt_crit
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hlt_crit : x 0 < C₀ / d1 sM sN p φ) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) posCone x := by
  have hx0_pos : 0 < x 0 := mem_posCone_iff.mp hx 0
  obtain ⟨hq_sub, hx1, hx2⟩ := (popStep_eq_self_iff_qPhi_eq_one hx0_pos).mp hfix
  have hx_ray : x = rayVec sM sN φ (x 0) := by
    ext i; fin_cases i <;> simp [rayVec, hx1, hx2]
  set xup := upperEggEquilibrium fM fN sM sN p q C₀ φ
  have hx0_lt_xup : x 0 < xup := hlt_crit.trans (crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ)
  set g : ℝ → ℝ := fun w ↦ qPhi fM fN sM sN p q φ w * w
  have hφ_Icc := Set.Ioo_subset_Icc_self hφ
  have hd1 := d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos hφ_Icc
  have hd2 := d2_pos hH1.sM_pos hH2.sN_pos hH3.q_pos hφ_Icc
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun w hw ↦
    ((hasDerivAt_qPhi hH1 hH2 hH3.p_pos hH3.q_pos hφ_Icc hw).continuousAt.mul
      continuousAt_id).continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont ?_
    rw [interior_Ici]; intro w hw; rw [Set.mem_Ioi] at hw
    have hderiv_g : HasDerivAt g
        (φ * sM * (fM (d1 sM sN p φ * w) +
            (d1 sM sN p φ * w) * deriv fM (d1 sM sN p φ * w)) +
          (1 - φ) * sN * (fN (d2 sM sN q φ * w) +
            (d2 sM sN q φ * w) * deriv fN (d2 sM sN q φ * w))) w := by
      have hprod :=
        (hasDerivAt_qPhi hH1 hH2 hH3.p_pos hH3.q_pos hφ_Icc hw.le).mul (hasDerivAt_id w)
      refine (hprod.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [qPhi_apply]; dsimp only [id]; ring
    rw [hderiv_g.deriv]
    exact add_pos
      (mul_pos (mul_pos hφ.1 hH1.sM_pos) (hH1.add_mul_deriv_pos (mul_pos hd1 hw)))
      (mul_pos (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos)
        (hH2.add_mul_deriv_pos (mul_pos hd2 hw).le))
  have hg_x0 : g (x 0) = x 0 := by simp [g, hq_sub]
  have hg_xup : g xup = xup := by simp [g, xup, qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ]
  have hg_gt : ∀ w ∈ Set.Ioo (x 0) xup, w < g w := fun w hw ↦ by
    have hq_gt := one_lt_qPhi_on_Ioo_subthreshold hH1 hH2 hH3 hφ ⟨hx0_pos, hlt_crit⟩ hq_sub hw
    dsimp [g]; nlinarith [hx0_pos.trans hw.1]
  intro hstab
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_norm] at hstab
  set ε := (xup - x 0) / 2
  obtain ⟨δ, hδ, hball⟩ := hstab ε (by linarith : 0 < (xup - x 0) / 2)
  set dir : Fin 3 → ℝ := ![1, φ * sM, (1 - φ) * sN]
  have hdir_pos : 0 < ‖dir‖ := by
    have h1 : (1 : ℝ) ≤ ‖dir‖ := by simpa [dir] using norm_le_pi_norm dir (0 : Fin 3)
    linarith
  have hstep_pos : 0 < δ / (2 * ‖dir‖) := div_pos hδ (mul_pos zero_lt_two hdir_pos)
  set u₀ := min ((x 0 + xup) / 2) (x 0 + δ / (2 * ‖dir‖))
  have hu₀_gt : x 0 < u₀ := lt_min (by linarith) (by linarith)
  have hu₀_lt : u₀ < xup := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu₀_pos : 0 < u₀ := hx0_pos.trans hu₀_gt
  have hray_pos : rayVec sM sN φ u₀ ∈ posCone := by
    rw [mem_posCone_iff]; intro i; fin_cases i
    · exact hu₀_pos
    · exact mul_pos (mul_pos hφ.1 hH1.sM_pos) hu₀_pos
    · exact mul_pos (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos) hu₀_pos
  have hray_diff : rayVec sM sN φ u₀ - x = (u₀ - x 0) • dir := by
    rw [hx_ray]; ext i; fin_cases i <;> simp [rayVec, dir] <;> ring
  have hray_norm : ‖rayVec sM sN φ u₀ - x‖ < δ := by
    rw [hray_diff, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hu₀_gt).le]
    have hsub_le : u₀ - x 0 ≤ δ / (2 * ‖dir‖) := by
      linarith [min_le_right ((x 0 + xup) / 2) (x 0 + δ / (2 * ‖dir‖))]
    calc (u₀ - x 0) * ‖dir‖
        ≤ (δ / (2 * ‖dir‖)) * ‖dir‖ := mul_le_mul_of_nonneg_right hsub_le hdir_pos.le
      _ = δ / 2 := by field_simp [hdir_pos.ne']
      _ < δ := half_lt_self hδ
  have htend_u := tendsto_iterate_up_of_strictMonoOn_Ici hg_cont hg_mono hx0_pos.le hx0_lt_xup
    hg_x0 hg_xup hg_gt ⟨hu₀_gt, hu₀_lt.le⟩
  have hgap : x 0 + ε < xup := by linarith [show ε = (xup - x 0) / 2 from rfl]
  obtain ⟨k, hk⟩ := (htend_u.eventually (Ioi_mem_nhds hgap)).exists
  have hbound : ‖rayVec sM sN φ (g^[k] u₀) - x‖ < ε := by
    simpa only [popStep_two_mul_iterate_rayVec] using
      hball (rayVec sM sN φ u₀) hray_pos hray_norm (2 * k)
  have hcoord : |g^[k] u₀ - x 0| ≤ ‖rayVec sM sN φ (g^[k] u₀) - x‖ := by
    simpa [rayVec] using norm_le_pi_norm (rayVec sM sN φ (g^[k] u₀) - x) (0 : Fin 3)
  have hk' : x 0 + ε < g^[k] u₀ := hk
  linarith [le_abs_self (g^[k] u₀ - x 0)]

/-- Unconditional Lyapunov instability relative to `nonnegCone` of every subthreshold positive
equilibrium. -/
theorem not_isDiscreteLyapunovStableIn_nonnegCone_of_lt_crit
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hlt_crit : x 0 < C₀ / d1 sM sN p φ) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) nonnegCone x := fun h ↦
  not_isDiscreteLyapunovStableIn_posCone_of_lt_crit hH1 hH2 hH3 hφ hx hfix hlt_crit
    (h.mono posCone_subset_nonnegCone)

/-- Unconditional Lyapunov instability of every subthreshold positive equilibrium. -/
theorem not_isDiscreteLyapunovStable_of_lt_crit
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hlt_crit : x 0 < C₀ / d1 sM sN p φ) :
    ¬ Dynamics.IsDiscreteLyapunovStable (popStep fM fN sM sN p q φ) x := fun h ↦
  not_isDiscreteLyapunovStableIn_posCone_of_lt_crit hH1 hH2 hH3 hφ hx hfix hlt_crit
    (h.isDiscreteLyapunovStableIn posCone)

/-- Unconditional failure of local asymptotic stability relative to `posCone` for every
subthreshold positive equilibrium. -/
theorem not_isDiscreteLocallyAsymptoticallyStableIn_of_lt_crit
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hlt_crit : x 0 < C₀ / d1 sM sN p φ) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (popStep fM fN sM sN p q φ) posCone x := fun h ↦
  not_isDiscreteLyapunovStableIn_posCone_of_lt_crit hH1 hH2 hH3 hφ hx hfix hlt_crit
    h.isDiscreteLyapunovStableIn

/-- Unconditional failure of local asymptotic stability for every subthreshold positive
equilibrium. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_lt_crit
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hlt_crit : x 0 < C₀ / d1 sM sN p φ) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x := fun h ↦
  not_isDiscreteLyapunovStable_of_lt_crit hH1 hH2 hH3 hφ hx hfix hlt_crit
    h.isDiscreteLyapunovStable

/-- Exact characterization of locally asymptotically stable positive equilibria for
`φ ∈ (0, 1)`. -/
theorem locallyStable_posEquilibrium_iff
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    (x ∈ posCone ∧ popStep fM fN sM sN p q φ x = x ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x) ↔
      x = upperPositiveEquilibrium fM fN sM sN p q C₀ φ :=
  ⟨fun ⟨hx, hfix, hstab⟩ ↦
      (posEquilibrium_eq_upper_or_lt_crit hH1 hH2 hH3 hφ hx hfix).resolve_right
        fun hlt ↦ not_isDiscreteLocallyAsymptoticallyStable_of_lt_crit hH1 hH2 hH3 hφ hx hfix hlt
          hstab,
   fun h ↦ h ▸ ⟨upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ,
      popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ,
      isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 hφ⟩⟩

/-- For every `φ ∈ (0, 1)`, `popStep` possesses a unique locally asymptotically stable positive
fixed point, namely `upperPositiveEquilibrium` (with juvenile density above `C₀ / d₁(φ)`). -/
theorem existsUnique_locallyStable_posEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    ∃! x : Fin 3 → ℝ,
      x ∈ posCone ∧ popStep fM fN sM sN p q φ x = x ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x :=
  ⟨upperPositiveEquilibrium fM fN sM sN p q C₀ φ,
    (locallyStable_posEquilibrium_iff hH1 hH2 hH3 hφ).mpr rfl,
    fun _ hy ↦ (locallyStable_posEquilibrium_iff hH1 hH2 hH3 hφ).mp hy⟩

/-- Even under the weaker requirement of Lyapunov stability relative to `posCone`,
`upperPositiveEquilibrium` is the unique stable positive fixed point for `φ ∈ (0, 1)`. -/
theorem existsUnique_lyapunovStableIn_posCone_posEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    ∃! x : Fin 3 → ℝ,
      x ∈ posCone ∧ popStep fM fN sM sN p q φ x = x ∧
        Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q φ) posCone x :=
  ⟨upperPositiveEquilibrium fM fN sM sN p q C₀ φ,
    ⟨upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ,
      popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ,
      (isDiscreteLocallyAsymptoticallyStableIn_posCone_upperPositiveEquilibrium
        hH1 hH2 hH3 hφ).isDiscreteLyapunovStableIn⟩,
    fun _ ⟨hy, hfix, hstab⟩ ↦
      (posEquilibrium_eq_upper_or_lt_crit hH1 hH2 hH3 hφ hy hfix).resolve_right fun hlt ↦
        not_isDiscreteLyapunovStableIn_posCone_of_lt_crit hH1 hH2 hH3 hφ hy hfix hlt hstab⟩

/-! ### 4. Boundary Dynamics, Stability, and Global/Basin Convergence for `φ = 0` and `φ = 1` -/

private lemma strictMonoOn_scaled_fertility {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hcont_f : ContinuousOn f (Set.Ici 0)) (hdiff : ∀ z > 0, DifferentiableAt ℝ f z)
    (htot : ∀ z > 0, 0 < f z + z * deriv f z) :
    ContinuousOn (fun w ↦ s * (w * f w)) (Set.Ici 0) ∧
      StrictMonoOn (fun w ↦ s * (w * f w)) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun w ↦ s * (w * f w)) (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_id.mul hcont_f)
  refine ⟨hcont, strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_⟩
  rw [interior_Ici]; intro w hw; rw [Set.mem_Ioi] at hw
  have hd : HasDerivAt (fun z ↦ s * (z * f z)) (s * (f w + w * deriv f w)) w :=
    ((((hasDerivAt_id w).mul (hdiff w hw).hasDerivAt).const_mul s).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [id]; ring)
  rw [hd.deriv]; exact mul_pos hs (htot w hw)

private lemma scaled_fertility_fixedPt {f : ℝ → ℝ} {s z : ℝ} (h : s * f z = 1) :
    s * (z * f z) = z := by
  calc s * (z * f z) = (s * f z) * z := by ring
    _ = z := by rw [h, one_mul]

private lemma tendsto_planar_bipartite {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {emb : ℝ → ℝ → (Fin 3 → ℝ)} {h : ℝ → ℝ} {u v L : ℝ}
    (hone : ∀ a b : ℝ, F (emb a b) = emb (h b) a)
    (hemb_tend : ∀ {aSeq bSeq : ℕ → ℝ}, Tendsto aSeq atTop (𝓝 L) → Tendsto bSeq atTop (𝓝 L) →
      Tendsto (fun k : ℕ ↦ emb (aSeq k) (bSeq k)) atTop (𝓝 (emb L L)))
    (hu : Tendsto (fun k : ℕ ↦ h^[k] u) atTop (𝓝 L))
    (hv : Tendsto (fun k : ℕ ↦ h^[k] v) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ F^[n] (emb u v)) atTop (𝓝 (emb L L)) := by
  have heven : ∀ k : ℕ, F^[2 * k] (emb u v) = emb (h^[k] u) (h^[k] v) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : 2 * (k + 1) = 1 + (1 + 2 * k) := by omega
      rw [hmul, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, ih,
        hone, hone, Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hodd : ∀ k : ℕ, F^[2 * k + 1] (emb u v) = emb (h^[k + 1] v) (h^[k] u) := fun k ↦ by
    have h1 : 2 * k + 1 = 1 + 2 * k := by omega
    rw [h1, Function.iterate_add_apply, Function.iterate_one, heven, hone,
      Function.iterate_succ_apply']
  refine tendsto_of_even_and_odd ?_ ?_
  · simp_rw [heven]; exact hemb_tend hu hv
  · simp_rw [hodd]; exact hemb_tend ((tendsto_add_atTop_iff_nat 1).mpr hv) hu

/-! #### Pure Non-Migrant Boundary `φ = 0` -/

theorem popStep_zero_phi_one_eq_zero (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q 0 x 1 = 0 := by simp

/-- On the invariant migrant-free face `{x | x 1 = 0}`, `popStep` at `φ = 0` reduces to the
planar update `(x₁, 0, x_N) ↦ (f_N(x_N) x_N, 0, s_N x₁)`. -/
theorem popStep_zero_phi_of_one_eq_zero (fM fN : ℝ → ℝ) (sM sN p q : ℝ) {x : Fin 3 → ℝ}
    (hx1 : x 1 = 0) : popStep fM fN sM sN p q 0 x = ![fN (x 2) * x 2, 0, sN * x 0] := by
  ext i; fin_cases i <;> simp [competingNonMigrant_apply, hx1]

theorem nonMigrantBoundaryEquilibrium_mem_nonnegCone {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) : nonMigrantBoundaryEquilibrium fN sN ∈ nonnegCone := by
  rw [mem_nonnegCone_iff]; intro i; fin_cases i <;>
    simp [(nonMigrantCarryingCapacity_pos hH2).le,
      div_nonneg (nonMigrantCarryingCapacity_pos hH2).le hH2.sN_pos.le]

theorem nonMigrantBoundaryEquilibrium_ne_zero {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) : nonMigrantBoundaryEquilibrium fN sN ≠ 0 := fun h ↦
  (nonMigrantCarryingCapacity_pos hH2).ne'
    (by simpa [nonMigrantBoundaryEquilibrium_two] using congrFun h 2)

/-- At `φ = 0`, `nonMigrantBoundaryEquilibrium` is the unique nonzero equilibrium of `popStep`
in `nonnegCone`. -/
theorem nonMigrantBoundaryEquilibrium_unique_nonzero {fM fN : ℝ → ℝ} {sM sN p q : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 0 x = x} =
      {nonMigrantBoundaryEquilibrium fN sN} := by
  ext x; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hne, hfix⟩ ↦ ?_, fun h ↦ h ▸ ⟨nonMigrantBoundaryEquilibrium_mem_nonnegCone hH2,
    nonMigrantBoundaryEquilibrium_ne_zero hH2, popStep_nonMigrantBoundaryEquilibrium hH2⟩⟩
  have hx1 : x 1 = 0 := by simpa using (congrFun hfix 1).symm
  have hx2 : x 2 = sN * x 0 := by simpa using (congrFun hfix 2).symm
  have hx0 : x 0 = fN (x 2) * x 2 := by
    simpa [competingNonMigrant_apply, hx1] using (congrFun hfix 0).symm
  have hx2_ne : x 2 ≠ 0 := fun h20 ↦ hne (by ext i; fin_cases i <;> simp [hx0, hx1, h20])
  have hroot : sN * fN (x 2) = 1 := mul_right_cancel₀ hx2_ne <| by
    linear_combination sN * hx0.symm - hx2
  have hx2_eq := eq_nonMigrantCarryingCapacity_of_nonneg hH2 (mem_nonnegCone_iff.mp hx 2) hroot
  have hx0_eq : x 0 = nonMigrantCarryingCapacity fN sN / sN := by
    rw [eq_div_iff hH2.sN_pos.ne', ← hx2_eq, hx2]; ring
  ext i; fin_cases i <;> simp [hx0_eq, hx1, hx2_eq]

/-- At `φ = 0`, `popJacobian` at `nonMigrantBoundaryEquilibrium` is Schur stable. -/
theorem isSchurStable_popJacobian_nonMigrantBoundaryEquilibrium {fM fN : ℝ → ℝ} {sM sN p q : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    (popJacobian fM fN sM sN p q 0 (nonMigrantBoundaryEquilibrium fN sN)).IsSchurStable := by
  rw [isSchurStable_popJacobian_iff]
  set xN := nonMigrantCarryingCapacity fN sN
  have hxN_pos : 0 < xN := nonMigrantCarryingCapacity_pos hH2
  have hzn : competingNonMigrant q (nonMigrantBoundaryEquilibrium fN sN) = xN := by
    simp [competingNonMigrant_apply, xN]
  have hval : 0 * sM * (popJacobian fM fN sM sN p q 0 (nonMigrantBoundaryEquilibrium fN sN)) 0 1 +
      (1 - 0) * sN * (popJacobian fM fN sM sN p q 0 (nonMigrantBoundaryEquilibrium fN sN)) 0 2 =
      sN * (fN xN + xN * deriv fN xN) := by
    rw [popJacobian_zero_two, nonMigrantBoundaryEquilibrium_one,
      nonMigrantBoundaryEquilibrium_two, hzn]; dsimp [xN]; ring
  rw [hval]
  have hpos := mul_pos hH2.sN_pos (hH2.add_mul_deriv_pos hxN_pos.le)
  have hneg := mul_neg_of_pos_of_neg (mul_pos hH2.sN_pos hxN_pos) (hH2.hderiv_neg xN hxN_pos.le)
  exact abs_lt.mpr ⟨by linarith, by linear_combination mul_fN_nonMigrantCarryingCapacity hH2 + hneg⟩

/-- Local asymptotic stability of `nonMigrantBoundaryEquilibrium` at `φ = 0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (popStep fM fN sM sN p q 0) (nonMigrantBoundaryEquilibrium fN sN) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (popStep_nonMigrantBoundaryEquilibrium hH2)
    (hasFDerivAt_popStep hH1 hH2 hp hq (nonMigrantBoundaryEquilibrium_mem_nonnegCone hH2))
    (isSchurStable_popJacobian_nonMigrantBoundaryEquilibrium hH2)

/-- Local asymptotic stability of `nonMigrantBoundaryEquilibrium` relative to `nonnegCone`
at `φ = 0`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_nonMigrantBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (popStep fM fN sM sN p q 0) nonnegCone (nonMigrantBoundaryEquilibrium fN sN) :=
  (isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium hH1 hH2 hp hq
    ).isDiscreteLocallyAsymptoticallyStableIn nonnegCone

/-- At `φ = 0`, `nonMigrantBoundaryEquilibrium` is the unique nonzero locally asymptotically
stable fixed point in `nonnegCone`. -/
theorem existsUnique_nonzero_locallyStable_phi_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃! x : Fin 3 → ℝ, x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 0 x = x ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q 0) x := by
  refine ⟨nonMigrantBoundaryEquilibrium fN sN,
    ⟨nonMigrantBoundaryEquilibrium_mem_nonnegCone hH2, nonMigrantBoundaryEquilibrium_ne_zero hH2,
      popStep_nonMigrantBoundaryEquilibrium hH2,
      isDiscreteLocallyAsymptoticallyStable_nonMigrantBoundaryEquilibrium hH1 hH2 hp hq⟩,
    fun y ⟨hy, hne, hfix, _⟩ ↦ ?_⟩
  have hmem : y ∈ {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 0 x = x} :=
    ⟨hy, hne, hfix⟩
  rwa [nonMigrantBoundaryEquilibrium_unique_nonzero hH2, Set.mem_singleton_iff] at hmem

private lemma tendsto_iterate_hN {fN : ℝ → ℝ} {sN z : ℝ}
    (hH2 : IsDecreasingFertility fN sN) (hz : 0 < z) :
    Tendsto (fun k : ℕ ↦ (fun w ↦ sN * (w * fN w))^[k] z)
      atTop (𝓝 (nonMigrantCarryingCapacity fN sN)) := by
  obtain ⟨hcont, hmono⟩ := strictMonoOn_scaled_fertility hH2.sN_pos hH2.continuousOn_Ici
    (fun w hw ↦ hH2.differentiableAt hw.le) (fun w hw ↦ hH2.add_mul_deriv_pos hw.le)
  set xN := nonMigrantCarryingCapacity fN sN
  have hxN_pos : 0 < xN := nonMigrantCarryingCapacity_pos hH2
  have hhxN := scaled_fertility_fixedPt (mul_fN_nonMigrantCarryingCapacity hH2)
  rcases le_or_gt z xN with hle | hgt
  · refine tendsto_iterate_up_of_strictMonoOn_Ici hcont hmono le_rfl hxN_pos (by simp) hhxN ?_
      ⟨hz, hle⟩
    intro w hw; nlinarith [(one_lt_mul_fN_iff_lt_nonMigrantCarryingCapacity hH2 hw.1.le).mpr hw.2,
      hw.1]
  · refine tendsto_iterate_down_of_strictMonoOn_Ici hcont hmono hxN_pos.le hgt.le hhxN ?_
    intro w hw; nlinarith [(mul_fN_lt_one_iff_nonMigrantCarryingCapacity_lt hH2
      (hxN_pos.trans hw.1).le).mpr hw.1, hxN_pos.trans hw.1]

/-- Global convergence at `φ = 0` from any initial state `x₀ ∈ nonnegCone` with `0 < x₀ 0`
and `0 < x₀ 2`. -/
theorem tendsto_iterate_popStep_zero_of_pos_egg_adult {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ nonnegCone) (hx₀0 : 0 < x₀ 0) (hx₀2 : 0 < x₀ 2) :
    Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 0)^[n] x₀)
      atTop (𝓝 (nonMigrantBoundaryEquilibrium fN sN)) := by
  set x₁ := popStep fM fN sM sN p q 0 x₀
  have hx₁0_pos : 0 < x₁ 0 := by
    dsimp [x₁]; rw [popStep_zero_apply]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (hH1.hnonneg _ (competingMigrant_nonneg hp hx₀)) (mem_nonnegCone_iff.mp hx₀ 1))
      (mul_pos (hH2.hpos _ (competingNonMigrant_nonneg hq hx₀)) hx₀2)
  set emb : ℝ → ℝ → (Fin 3 → ℝ) := fun a b ↦ ![a / sN, 0, b]
  have hx₁_eq : x₁ = emb (sN * x₁ 0) (x₁ 2) := by
    ext i; fin_cases i <;> simp [emb, x₁, mul_div_cancel_left₀ _ hH2.sN_pos.ne']
  have hone : ∀ a b : ℝ, popStep fM fN sM sN p q 0 (emb a b) =
      emb ((fun z ↦ sN * (z * fN z)) b) a := fun a b ↦ by
    rw [popStep_zero_phi_of_one_eq_zero fM fN sM sN p q (by simp [emb])]
    ext i; fin_cases i <;> simp [emb, mul_div_cancel₀ a hH2.sN_pos.ne']
    field_simp [hH2.sN_pos.ne']
  have hv_pos : 0 < x₁ 2 := by dsimp [x₁]; rw [popStep_two_apply]; simp [mul_pos hH2.sN_pos hx₀0]
  have htend_x₁ : Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 0)^[n] x₁)
      atTop (𝓝 (emb (nonMigrantCarryingCapacity fN sN) (nonMigrantCarryingCapacity fN sN))) := by
    rw [hx₁_eq]
    refine tendsto_planar_bipartite hone (fun ha hb ↦ ?_)
      (tendsto_iterate_hN hH2 (mul_pos hH2.sN_pos hx₁0_pos)) (tendsto_iterate_hN hH2 hv_pos)
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact ha.div_const sN
    · exact tendsto_const_nhds
    · exact hb
  rw [← tendsto_add_atTop_iff_nat 1, nonMigrantBoundaryEquilibrium_def]
  simpa [Function.iterate_succ_apply, x₁, emb] using htend_x₁

/-- Global convergence at `φ = 0` from every strictly positive initial state `x₀ ∈ posCone` to
`nonMigrantBoundaryEquilibrium`. -/
theorem tendsto_iterate_popStep_zero_of_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posCone) :
    Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 0)^[n] x₀)
      atTop (𝓝 (nonMigrantBoundaryEquilibrium fN sN)) :=
  tendsto_iterate_popStep_zero_of_pos_egg_adult hH1 hH2 hp hq
    (posCone_subset_nonnegCone hx₀) (mem_posCone_iff.mp hx₀ 0) (mem_posCone_iff.mp hx₀ 2)

/-! #### Pure Migrant Boundary `φ = 1` -/

theorem popStep_one_phi_two_eq_zero (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q 1 x 2 = 0 := by simp

/-- On the invariant non-migrant-free face `{x | x 2 = 0}`, `popStep` at `φ = 1` reduces to the
planar update `(x₁, x_M, 0) ↦ (f_M(x_M) x_M, s_M x₁, 0)`. -/
theorem popStep_one_phi_of_two_eq_zero (fM fN : ℝ → ℝ) (sM sN p q : ℝ) {x : Fin 3 → ℝ}
    (hx2 : x 2 = 0) : popStep fM fN sM sN p q 1 x = ![fM (x 1) * x 1, sM * x 0, 0] := by
  ext i; fin_cases i <;> simp [competingMigrant_apply, hx2]

theorem migrantStableBoundaryEquilibrium_mem_nonnegCone {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantStableBoundaryEquilibrium fM sM C₀ ∈ nonnegCone := by
  rw [mem_nonnegCone_iff]; intro i; fin_cases i <;>
    simp [(migrantCarryingCapacity_pos hH1).le,
      div_nonneg (migrantCarryingCapacity_pos hH1).le hH1.sM_pos.le]

theorem migrantStableBoundaryEquilibrium_ne_zero {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantStableBoundaryEquilibrium fM sM C₀ ≠ 0 := fun h ↦
  (migrantCarryingCapacity_pos hH1).ne'
    (by simpa [migrantStableBoundaryEquilibrium_one] using congrFun h 1)

theorem migrantThresholdBoundaryEquilibrium_mem_nonnegCone {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ ∈ nonnegCone := by
  rw [mem_nonnegCone_iff]; intro i; fin_cases i <;>
    simp [(migrantAlleeThreshold_pos hH1).le,
      div_nonneg (migrantAlleeThreshold_pos hH1).le hH1.sM_pos.le]

theorem migrantThresholdBoundaryEquilibrium_ne_zero {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ ≠ 0 := fun h ↦
  (migrantAlleeThreshold_pos hH1).ne'
    (by simpa [migrantThresholdBoundaryEquilibrium_one] using congrFun h 1)

/-- At `φ = 1`, the nonzero equilibria of `popStep` in `nonnegCone` are precisely
`migrantThresholdBoundaryEquilibrium` and `migrantStableBoundaryEquilibrium`. -/
theorem migrant_nonzero_fixedPoints_eq_pair {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 1 x = x} =
      {migrantThresholdBoundaryEquilibrium fM sM C₀,
        migrantStableBoundaryEquilibrium fM sM C₀} := by
  ext x; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hne, hfix⟩
    have hx2 : x 2 = 0 := by simpa using (congrFun hfix 2).symm
    have hx1 : x 1 = sM * x 0 := by simpa using (congrFun hfix 1).symm
    have hx0 : x 0 = fM (x 1) * x 1 := by
      simpa [competingMigrant_apply, hx2] using (congrFun hfix 0).symm
    have hx1_ne : x 1 ≠ 0 := fun h10 ↦ hne (by ext i; fin_cases i <;> simp [hx0, h10, hx2])
    have hroot : sM * fM (x 1) = 1 := mul_right_cancel₀ hx1_ne <| by
      linear_combination sM * hx0.symm - hx1
    have hmem_root : x 1 ∈ {z : ℝ | 0 ≤ z ∧ sM * fM z = 1} := ⟨mem_nonnegCone_iff.mp hx 1, hroot⟩
    rw [migrant_roots_eq_pair hH1, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_root
    rcases hmem_root with hx1_eq | hx1_eq
    · left; have hx0_eq : x 0 = migrantAlleeThreshold fM sM C₀ / sM := by
        rw [eq_div_iff hH1.sM_pos.ne', ← hx1_eq, hx1]; ring
      ext i; fin_cases i <;> simp [hx0_eq, hx1_eq, hx2]
    · right; have hx0_eq : x 0 = migrantCarryingCapacity fM sM C₀ / sM := by
        rw [eq_div_iff hH1.sM_pos.ne', ← hx1_eq, hx1]; ring
      ext i; fin_cases i <;> simp [hx0_eq, hx1_eq, hx2]
  · rintro (rfl | rfl)
    · exact ⟨migrantThresholdBoundaryEquilibrium_mem_nonnegCone hH1,
        migrantThresholdBoundaryEquilibrium_ne_zero hH1,
        popStep_migrantThresholdBoundaryEquilibrium hH1⟩
    · exact ⟨migrantStableBoundaryEquilibrium_mem_nonnegCone hH1,
        migrantStableBoundaryEquilibrium_ne_zero hH1,
        popStep_migrantStableBoundaryEquilibrium hH1⟩

/-- At `φ = 1`, `popJacobian` at `migrantStableBoundaryEquilibrium` is Schur stable (the
nontrivial squared eigenvalue is `1 + s_M x̂_M f_M'(x̂_M) ∈ (0, 1)`). -/
theorem isSchurStable_popJacobian_migrantStableBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ} (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    (popJacobian fM fN sM sN p q 1
      (migrantStableBoundaryEquilibrium fM sM C₀)).IsSchurStable := by
  rw [isSchurStable_popJacobian_iff]
  set xhatM := migrantCarryingCapacity fM sM C₀
  have hxhat_pos : 0 < xhatM := migrantCarryingCapacity_pos hH1
  have hzm : competingMigrant p (migrantStableBoundaryEquilibrium fM sM C₀) = xhatM := by
    simp [competingMigrant_apply, xhatM]
  have hval : 1 * sM *
      (popJacobian fM fN sM sN p q 1 (migrantStableBoundaryEquilibrium fM sM C₀)) 0 1 +
      (1 - 1) * sN *
      (popJacobian fM fN sM sN p q 1 (migrantStableBoundaryEquilibrium fM sM C₀)) 0 2 =
      sM * (fM xhatM + xhatM * deriv fM xhatM) := by
    rw [popJacobian_zero_one, migrantStableBoundaryEquilibrium_one,
      migrantStableBoundaryEquilibrium_two, hzm]; dsimp [xhatM]; ring
  rw [hval]
  have hpos := mul_pos hH1.sM_pos (hH1.add_mul_deriv_pos hxhat_pos)
  have hneg := mul_neg_of_pos_of_neg (mul_pos hH1.sM_pos hxhat_pos)
    (deriv_fM_migrantCarryingCapacity_neg hH1)
  exact abs_lt.mpr ⟨by linarith, by linear_combination mul_fM_migrantCarryingCapacity hH1 + hneg⟩

/-- Local asymptotic stability of `migrantStableBoundaryEquilibrium` at `φ = 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (popStep fM fN sM sN p q 1) (migrantStableBoundaryEquilibrium fM sM C₀) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (popStep_migrantStableBoundaryEquilibrium hH1)
    (hasFDerivAt_popStep hH1 hH2 hp hq (migrantStableBoundaryEquilibrium_mem_nonnegCone hH1))
    (isSchurStable_popJacobian_migrantStableBoundaryEquilibrium hH1)

/-- Local asymptotic stability of `migrantStableBoundaryEquilibrium` relative to `nonnegCone`
at `φ = 1`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_migrantStableBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (popStep fM fN sM sN p q 1) nonnegCone (migrantStableBoundaryEquilibrium fM sM C₀) :=
  (isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium hH1 hH2 hp hq
    ).isDiscreteLocallyAsymptoticallyStableIn nonnegCone

/-- Lyapunov instability relative to `nonnegCone` of `migrantThresholdBoundaryEquilibrium`
at `φ = 1`. -/
theorem not_isDiscreteLyapunovStableIn_migrantThresholdBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn (popStep fM fN sM sN p q 1) nonnegCone
      (migrantThresholdBoundaryEquilibrium fM sM C₀) := by
  set xtil := migrantAlleeThreshold fM sM C₀
  set xstar := migrantThresholdBoundaryEquilibrium fM sM C₀
  have hzm : competingMigrant p xstar = xtil := by simp [xstar, competingMigrant_apply, xtil]
  have hgt : 1 < 1 * sM * (popJacobian fM fN sM sN p q 1 xstar) 0 1 +
      (1 - 1) * sN * (popJacobian fM fN sM sN p q 1 xstar) 0 2 := by
    have hval : 1 * sM * (popJacobian fM fN sM sN p q 1 xstar) 0 1 +
        (1 - 1) * sN * (popJacobian fM fN sM sN p q 1 xstar) 0 2 =
        1 + sM * xtil * deriv fM xtil := by
      rw [popJacobian_zero_one, hzm]; dsimp [xstar, xtil]
      rw [migrantThresholdBoundaryEquilibrium_one, migrantThresholdBoundaryEquilibrium_two]
      linear_combination mul_fM_migrantAlleeThreshold hH1
    linarith [hval, mul_pos (mul_pos hH1.sM_pos (migrantAlleeThreshold_pos hH1))
      (deriv_fM_migrantAlleeThreshold_pos hH1)]
  refine not_isDiscreteLyapunovStableIn_of_popJacobian_sq_gt_one hH1 hH2 hp hq
    (migrantThresholdBoundaryEquilibrium_mem_nonnegCone hH1)
    (popStep_migrantThresholdBoundaryEquilibrium hH1) hgt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_Ioi] at ht; rw [mem_nonnegCone_iff]
  have hx_nn := mem_nonnegCone_iff.mp (migrantThresholdBoundaryEquilibrium_mem_nonnegCone hH1)
  intro i; fin_cases i
  · exact add_nonneg (hx_nn 0) (mul_nonneg ht.le (Real.sqrt_nonneg _))
  · exact add_nonneg (hx_nn 1) (mul_nonneg ht.le (mul_nonneg zero_le_one hH1.sM_pos.le))
  · simp [xstar]

/-- Unconditional Lyapunov instability of `migrantThresholdBoundaryEquilibrium` at `φ = 1`. -/
theorem not_isDiscreteLyapunovStable_migrantThresholdBoundaryEquilibrium
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ¬ Dynamics.IsDiscreteLyapunovStable
      (popStep fM fN sM sN p q 1) (migrantThresholdBoundaryEquilibrium fM sM C₀) := fun h ↦
  not_isDiscreteLyapunovStableIn_migrantThresholdBoundaryEquilibrium hH1 hH2 hp hq
    (h.isDiscreteLyapunovStableIn nonnegCone)

/-- At `φ = 1`, `migrantStableBoundaryEquilibrium` is the unique nonzero locally asymptotically
stable fixed point in `nonnegCone`. -/
theorem existsUnique_nonzero_locallyStable_phi_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃! x : Fin 3 → ℝ, x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 1 x = x ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q 1) x := by
  refine ⟨migrantStableBoundaryEquilibrium fM sM C₀,
    ⟨migrantStableBoundaryEquilibrium_mem_nonnegCone hH1,
      migrantStableBoundaryEquilibrium_ne_zero hH1,
      popStep_migrantStableBoundaryEquilibrium hH1,
      isDiscreteLocallyAsymptoticallyStable_migrantStableBoundaryEquilibrium hH1 hH2 hp hq⟩,
    fun y ⟨hy, hne, hfix, hstab⟩ ↦ ?_⟩
  have hmem : y ∈ {x : Fin 3 → ℝ | x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q 1 x = x} :=
    ⟨hy, hne, hfix⟩
  rw [migrant_nonzero_fixedPoints_eq_pair hH1, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.resolve_left fun hEq ↦
    not_isDiscreteLyapunovStable_migrantThresholdBoundaryEquilibrium hH1 hH2 hp hq
      (hEq ▸ hstab.isDiscreteLyapunovStable)

/-- Across all migration strategies `φ ∈ [0, 1]`, `popStep` possesses a unique nonzero locally
asymptotically stable fixed point in `nonnegCone`. -/
theorem existsUnique_nonzero_locallyStable_equilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Icc 0 1) :
    ∃! x : Fin 3 → ℝ, x ∈ nonnegCone ∧ x ≠ 0 ∧ popStep fM fN sM sN p q φ x = x ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (popStep fM fN sM sN p q φ) x := by
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
  · exact existsUnique_nonzero_locallyStable_phi_zero hH1 hH2 hH3.p_pos.le hH3.q_pos.le
  · rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
    · exact existsUnique_nonzero_locallyStable_phi_one hH1 hH2 hH3.p_pos.le hH3.q_pos.le
    · have hφ_Ioo : φ ∈ Set.Ioo 0 1 := ⟨hφ_pos, hφ_lt⟩
      refine ⟨upperPositiveEquilibrium fM fN sM sN p q C₀ φ,
        ⟨posCone_subset_nonnegCone (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ_Ioo),
          fun h0 ↦ (upperEggEquilibrium_pos hH1 hH2 hH3 hφ_Ioo).ne'
            (by simpa using congrFun h0 0),
          popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ_Ioo,
          isDiscreteLocallyAsymptoticallyStable_upperPositiveEquilibrium hH1 hH2 hH3 hφ_Ioo⟩,
        fun y ⟨hy_nn, hy_ne, hy_fix, hy_stab⟩ ↦
          (locallyStable_posEquilibrium_iff hH1 hH2 hH3 hφ_Ioo).mp
            ⟨nonzero_nonnegCone_fixedPoint_mem_posCone hH1 hH2 hφ_Ioo hy_nn hy_ne hy_fix,
              hy_fix, hy_stab⟩⟩

private lemma tendsto_iterate_hM_of_gt_threshold {fM : ℝ → ℝ} {sM C₀ z : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hz : migrantAlleeThreshold fM sM C₀ < z) :
    Tendsto (fun k : ℕ ↦ (fun w ↦ sM * (w * fM w))^[k] z)
      atTop (𝓝 (migrantCarryingCapacity fM sM C₀)) := by
  obtain ⟨hcont, hmono⟩ := strictMonoOn_scaled_fertility hH1.sM_pos hH1.continuousOn_Ici
    (fun w hw ↦ hH1.differentiableAt hw.le) (fun _ hw ↦ hH1.add_mul_deriv_pos hw)
  have hh_til := scaled_fertility_fixedPt (mul_fM_migrantAlleeThreshold hH1)
  have hh_hat := scaled_fertility_fixedPt (mul_fM_migrantCarryingCapacity hH1)
  rcases le_or_gt z (migrantCarryingCapacity fM sM C₀) with hle | hgt
  · refine tendsto_iterate_up_of_strictMonoOn_Ici hcont hmono (migrantAlleeThreshold_pos hH1).le
      (migrantAlleeThreshold_lt_migrantCarryingCapacity hH1) hh_til hh_hat ?_ ⟨hz, hle⟩
    intro w hw
    have hf1 : 1 < sM * fM w := by
      rcases le_or_gt w C₀ with hle_c | hgt_c
      · rw [← mul_fM_migrantAlleeThreshold hH1]
        exact mul_lt_mul_of_pos_left
          (hH1.strictMonoOn_Icc (Set.Ioo_subset_Icc_self (migrantAlleeThreshold_mem_Ioo hH1))
            ⟨((migrantAlleeThreshold_pos hH1).trans hw.1).le, hle_c⟩ hw.1) hH1.sM_pos
      · rw [← mul_fM_migrantCarryingCapacity hH1]
        exact mul_lt_mul_of_pos_left
          (hH1.strictAntiOn_Ici hgt_c.le (c0_lt_migrantCarryingCapacity hH1).le hw.2) hH1.sM_pos
    nlinarith [(migrantAlleeThreshold_pos hH1).trans hw.1]
  · refine tendsto_iterate_down_of_strictMonoOn_Ici hcont hmono
      (migrantCarryingCapacity_pos hH1).le hgt.le hh_hat ?_
    intro w hw
    have hf1 : sM * fM w < 1 := by
      rw [← mul_fM_migrantCarryingCapacity hH1]
      exact mul_lt_mul_of_pos_left
         (hH1.strictAntiOn_Ici (c0_lt_migrantCarryingCapacity hH1).le
           ((c0_lt_migrantCarryingCapacity hH1).trans hw.1).le hw.1) hH1.sM_pos
    nlinarith [(migrantCarryingCapacity_pos hH1).trans hw.1]

private lemma tendsto_iterate_hM_of_lt_threshold {fM : ℝ → ℝ} {sM C₀ z : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀)
    (hz : z ∈ Set.Ico 0 (migrantAlleeThreshold fM sM C₀)) :
    Tendsto (fun k : ℕ ↦ (fun w ↦ sM * (w * fM w))^[k] z) atTop (𝓝 0) := by
  obtain ⟨hcont, hmono⟩ := strictMonoOn_scaled_fertility hH1.sM_pos hH1.continuousOn_Ici
    (fun w hw ↦ hH1.differentiableAt hw.le) (fun _ hw ↦ hH1.add_mul_deriv_pos hw)
  refine tendsto_iterate_down_of_strictMonoOn_Ici hcont hmono le_rfl hz.1 (by simp) ?_
  intro w hw
  have hw_lt : w < migrantAlleeThreshold fM sM C₀ := lt_of_le_of_lt hw.2 hz.2
  have hf1 : sM * fM w < 1 := by
    rw [← mul_fM_migrantAlleeThreshold hH1]
    exact mul_lt_mul_of_pos_left
      (hH1.strictMonoOn_Icc ⟨hw.1.le, (hw_lt.trans (migrantAlleeThreshold_lt_c0 hH1)).le⟩
        (Set.Ioo_subset_Icc_self (migrantAlleeThreshold_mem_Ioo hH1)) hw_lt) hH1.sM_pos
  nlinarith [hw.1]

private lemma tendsto_popStep_one_from_step_one {fM fN : ℝ → ℝ} {sM sN p q : ℝ} (hsM : sM ≠ 0)
    {x₀ : Fin 3 → ℝ} {L : ℝ}
    (hu : Tendsto (fun k : ℕ ↦ (fun w ↦ sM * (w * fM w))^[k]
      (sM * popStep fM fN sM sN p q 1 x₀ 0)) atTop (𝓝 L))
    (hv : Tendsto (fun k : ℕ ↦ (fun w ↦ sM * (w * fM w))^[k] (sM * x₀ 0)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 1)^[n] x₀) atTop (𝓝 ![L / sM, L, 0]) := by
  set x₁ := popStep fM fN sM sN p q 1 x₀
  set emb : ℝ → ℝ → (Fin 3 → ℝ) := fun a b ↦ ![a / sM, b, 0]
  have hx₁_eq : x₁ = emb (sM * x₁ 0) (sM * x₀ 0) := by
    ext i; fin_cases i <;> simp [emb, x₁, mul_div_cancel_left₀ _ hsM]
  have hone : ∀ a b : ℝ, popStep fM fN sM sN p q 1 (emb a b) =
      emb ((fun w ↦ sM * (w * fM w)) b) a := fun a b ↦ by
    rw [popStep_one_phi_of_two_eq_zero fM fN sM sN p q (by simp [emb])]
    ext i; fin_cases i <;> simp [emb, mul_div_cancel₀ a hsM]; field_simp [hsM]
  have htend_x₁ : Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 1)^[n] x₁)
      atTop (𝓝 (emb L L)) := by
    rw [hx₁_eq]
    refine tendsto_planar_bipartite hone (fun ha hb ↦ ?_) hu hv
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact ha.div_const sM
    · exact hb
    · exact tendsto_const_nhds
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [Function.iterate_succ_apply, x₁, emb] using htend_x₁

/-- **Allee persistence basin at `φ = 1`**: whenever `s_M x₀ 0 > x̃_M` and
`s_M (popStep ... 1 x₀ 0) > x̃_M`, the orbit converges to `migrantStableBoundaryEquilibrium`. -/
theorem tendsto_iterate_popStep_one_of_gt_threshold {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) {x₀ : Fin 3 → ℝ}
    (hu : migrantAlleeThreshold fM sM C₀ < sM * (popStep fM fN sM sN p q 1 x₀ 0))
    (hv : migrantAlleeThreshold fM sM C₀ < sM * x₀ 0) :
    Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 1)^[n] x₀)
      atTop (𝓝 (migrantStableBoundaryEquilibrium fM sM C₀)) := by
  rw [migrantStableBoundaryEquilibrium_def]
  exact tendsto_popStep_one_from_step_one hH1.sM_pos.ne'
    (tendsto_iterate_hM_of_gt_threshold hH1 hu) (tendsto_iterate_hM_of_gt_threshold hH1 hv)

/-- **Allee extinction basin at `φ = 1`**: whenever `x₀ ∈ nonnegCone` satisfies
`s_M x₀ 0 < x̃_M` and `s_M (popStep ... 1 x₀ 0) < x̃_M`, the orbit converges to `0`. -/
theorem tendsto_iterate_popStep_one_zero_of_lt_threshold {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegCone)
    (hu : sM * (popStep fM fN sM sN p q 1 x₀ 0) < migrantAlleeThreshold fM sM C₀)
    (hv : sM * x₀ 0 < migrantAlleeThreshold fM sM C₀) :
    Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 1)^[n] x₀) atTop (𝓝 0) := by
  have hx₁_nn := popStep_mem_nonnegCone hH1.hnonneg (fun _ hz ↦ hH2.nonneg hz)
    hH1.sM_pos.le hH2.sN_pos.le hp hq ⟨zero_le_one, le_rfl⟩ hx₀
  rw [← show (![(0 : ℝ) / sM, 0, 0] : Fin 3 → ℝ) = 0 by ext i; fin_cases i <;> simp]
  exact tendsto_popStep_one_from_step_one hH1.sM_pos.ne'
    (tendsto_iterate_hM_of_lt_threshold hH1
      ⟨mul_nonneg hH1.sM_pos.le (mem_nonnegCone_iff.mp hx₁_nn 0), hu⟩)
    (tendsto_iterate_hM_of_lt_threshold hH1
      ⟨mul_nonneg hH1.sM_pos.le (mem_nonnegCone_iff.mp hx₀ 0), hv⟩)

/-- Existence of strictly positive initial states `x₀ ∈ posCone` whose `φ = 1` orbits converge
to extinction `0` rather than `migrantStableBoundaryEquilibrium`. -/
theorem exists_posCone_tendsto_iterate_popStep_one_zero {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ x₀ ∈ posCone, Tendsto (fun n : ℕ ↦ (popStep fM fN sM sN p q 1)^[n] x₀) atTop (𝓝 0) := by
  have hcont_step := (hasFDerivAt_popStep hH1 hH2 hp hq zero_mem_nonnegCone (φ := 1)).continuousAt
  set r := migrantAlleeThreshold fM sM C₀ / sM
  have hr_pos : 0 < r := div_pos (migrantAlleeThreshold_pos hH1) hH1.sM_pos
  have h0_norm : ‖popStep fM fN sM sN p q 1 0‖ = 0 := by rw [popStep_at_zero, norm_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_step.norm.eventually (h0_norm.symm ▸ Iio_mem_nhds hr_pos))
  set c := min (δ / 2) (r / 2)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (half_pos hr_pos)
  set x₀ : Fin 3 → ℝ := fun _ ↦ c
  have hx₀_pos : x₀ ∈ posCone := mem_posCone_iff.mpr fun _ ↦ hc_pos
  have hx₀_norm : dist x₀ 0 < δ := by
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun _ ↦ ?_)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    simpa [x₀] using (abs_of_pos hc_pos).le
  have hx₁_lt : popStep fM fN sM sN p q 1 x₀ 0 < r :=
    lt_of_le_of_lt ((le_abs_self _).trans
      (by simpa using norm_le_pi_norm (popStep fM fN sM sN p q 1 x₀) (0 : Fin 3)))
      (hball hx₀_norm)
  have hx₀_lt : x₀ 0 < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  exact ⟨x₀, hx₀_pos, tendsto_iterate_popStep_one_zero_of_lt_threshold hH1 hH2 hp hq
    (posCone_subset_nonnegCone hx₀_pos)
    (by rwa [lt_div_iff₀ hH1.sM_pos, mul_comm] at hx₁_lt)
    (by rwa [lt_div_iff₀ hH1.sM_pos, mul_comm] at hx₀_lt)⟩

end Papers.arxiv_2203_00321
