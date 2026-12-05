module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Papers.arxiv_2208_02891.AnovaSpace
import Papers.arxiv_2208_02891.JacobiEstimates
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Basis Envelope Bounds and Gram Stability for the Jacobi–ANOVA Estimator (`arXiv:2208.02891`)

This module formalizes Section 4 of `arXiv:2208.02891` under standard Lean axioms, together with
shared measure and matrix spectral helpers used by the $L^2$-risk analysis:

1. Sup-norm envelope bounds on the multivariate ANOVA symmetric Jacobi basis `anovaProdPoly` over
   `[-1, 1]^d` (`lm:Bounds`, Lemma 4).
2. Positive semidefiniteness, Gershgorin operator-norm bounds, expectation `E[G] = I`, and
   high-probability Matrix Chernoff condition-number bounds for the random Gram matrix
   `gramMatrix` (`th:CondNumber`, Theorem 1), together with the optimality of `α = -1/2`
   (`DConst_neg_half_lt`, Remark 2).

## Main declarations

* `Papers.arxiv_2208_02891.one_le_DConst`, `abs_anovaProdPoly_zero`, `abs_anovaProdPoly_le`,
  `abs_anovaProdPoly_le_of_mem_KNmdFinset`: uniform envelope bounds on `Φ_k^{(α)}` (Lemma 4).
* `Papers.arxiv_2208_02891.gramSummand`, `gramMatrix_eq_sum_gramSummand`,
  `posSemidef_gramSummand`, `opNorm_gramSummand_le`, `integral_gramMatrix_eq_one`,
  `condNumber_gramMatrix_prob_ge`: Gram decomposition and condition-number bound (Theorem 1).
* `Papers.arxiv_2208_02891.DConst_neg_half_lt`: optimality of `α = -1/2` (Remark 2).
* `Papers.arxiv_2208_02891.card_KNmdFinset_eq_MDim`, `nonempty_basisIndex`,
  `ae_mem_Icc_prodJacobiMeasure`, `ae_mem_Icc_prodJacobiProbMeasure`, `ae_mem_Icc_comp`,
  `measurable_gramSummand`, `integrable_gramSummand_comp`, `isUnit_and_norms_of_le_lambdaMin`:
  shared dimension, support, integrability, and spectral helpers.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 614–875):
  `\label{lm:Bounds}`, Remark 2.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

/-! ### 1. Sup-Norm Bounds for Multivariate ANOVA Jacobi Basis (Lemma 4) -/

/-- For `α ≥ -1/2` and `1 ≤ N ∨ α = -1/2`, we have `1 ≤ D(N, α)`. -/
theorem one_le_DConst {N : ℕ} {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hN : 1 ≤ N ∨ α = -(1 / 2 : ℝ)) : 1 ≤ DConst N α := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [DConst_neg_half]
    norm_num
  · have hN1 : 1 ≤ N := hN.resolve_right hα_gt.ne'
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (α + 1 / 2) :=
      Real.one_le_rpow hN_ge1 (by linarith)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (α + 3 / 4) :=
      Real.one_le_exp (by linarith)
    rw [DConst_of_ne_neg_half N hα_gt.ne']
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hpi_ge1 hNr_ge1) hexp_ge1

/-- Exact uniform norm of the constant basis polynomial `Φ_0^{(α)}` (`eq:boundphi0`). -/
theorem abs_anovaProdPoly_zero {d : ℕ} {α : ℝ} (hα : -1 < α) (x : Fin d → ℝ) :
    |anovaProdPoly d α 0 x| = (Real.sqrt (hAlpha α 0))⁻¹ ^ d := by
  rw [anovaProdPoly_zero hα x]
  exact abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) d)

private lemma hAlpha_neg_half_zero : hAlpha (-(1 / 2 : ℝ)) 0 = Real.pi := by
  rw [hAlpha_def, Polynomial.jacobiNormSq_def]
  simpa [Polynomial.jacobiWeight_def] using Polynomial.jacobiPoly_chebyshev_zero_norm

private lemma sqrt_hAlpha_zero_mul_abs_pTilde_le {N : ℕ} {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (hAlpha α 0) * |(pTilde α k).eval x| ≤ DConst N α := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [DConst_neg_half, hAlpha_neg_half_zero]
    have hle := abs_pTilde_neg_half_le hk1 hx
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    calc
      Real.sqrt Real.pi * |(pTilde (-(1 / 2 : ℝ)) k).eval x|
          ≤ Real.sqrt Real.pi * (2 / Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left hle hpi.le
      _ = 2 := by field_simp [hpi.ne']
  · rw [DConst_of_ne_neg_half N hα_gt.ne']
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hkN_r : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hpt := abs_pTilde_pos_le hα_gt hk1 hx
    have hk_pow : (k : ℝ) ^ (α + 1 / 2) ≤ (N : ℝ) ^ (α + 1 / 2) :=
      Real.rpow_le_rpow hk_pos.le hkN_r (by linarith)
    have hh_le : Real.sqrt (hAlpha α 0) ≤ Real.sqrt 2 * Real.sqrt Real.pi := by
      calc
        Real.sqrt (hAlpha α 0) ≤ Real.sqrt (2 * Real.pi) :=
          Real.sqrt_le_sqrt (hAlpha_zero_le_two_pi hα)
        _ = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul (by norm_num) Real.pi
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpi_mul : Real.sqrt Real.pi * Real.pi ^ (1 / 4 : ℝ) = Real.pi ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      norm_num
    have hcoef : Real.sqrt (hAlpha α 0) * etaAlpha α ≤
        Real.pi ^ (3 / 4 : ℝ) * Real.exp (α + 3 / 4) := by
      calc
        Real.sqrt (hAlpha α 0) * etaAlpha α
            ≤ (Real.sqrt 2 * Real.sqrt Real.pi) *
                (Real.pi ^ (1 / 4 : ℝ) * Real.exp (α + 3 / 4) / Real.sqrt 2) := by
              rw [etaAlpha_def]
              exact mul_le_mul_of_nonneg_right hh_le (by positivity)
        _ = (Real.sqrt Real.pi * Real.pi ^ (1 / 4 : ℝ)) * Real.exp (α + 3 / 4) := by
              field_simp [hsqrt2.ne']
        _ = Real.pi ^ (3 / 4 : ℝ) * Real.exp (α + 3 / 4) := by rw [hpi_mul]
    calc
      Real.sqrt (hAlpha α 0) * |(pTilde α k).eval x|
          ≤ Real.sqrt (hAlpha α 0) * (etaAlpha α * (k : ℝ) ^ (α + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (hAlpha α 0) * (etaAlpha α * (N : ℝ) ^ (α + 1 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk_pow (by rw [etaAlpha_def]; positivity))
          (Real.sqrt_nonneg _)
      _ = (Real.sqrt (hAlpha α 0) * etaAlpha α) * (N : ℝ) ^ (α + 1 / 2) := by ring
      _ ≤ (Real.pi ^ (3 / 4 : ℝ) * Real.exp (α + 3 / 4)) * (N : ℝ) ^ (α + 1 / 2) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) := by ring

/-- Lemma 4 (`\label{lm:Bounds}`, `eq:boundphik`): uniform sup-norm bound on `Φ_k^{(α)}` for
nonconstant multi-indices `k ∈ KNmdFinset d N m`. -/
theorem abs_anovaProdPoly_le {d N m : ℕ} {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    {k : Fin d → ℕ} (hk : k ∈ KNmdFinset d N m) (hk_pos : 1 ≤ (Function.coeffSupp k).card)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    |anovaProdPoly d α k x| ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m := by
  have hk_mem := mem_KNmdFinset_iff.mp hk
  set u : Finset (Fin d) := Function.coeffSupp k
  have hu_pos : u.Nonempty := Finset.card_pos.mp hk_pos
  obtain ⟨i₀, hi₀⟩ := hu_pos
  have hi₀_pos : 1 ≤ k i₀ := Nat.pos_of_ne_zero ((Function.mem_coeffSupp_iff k i₀).mp hi₀)
  have hN1 : 1 ≤ N :=
    hi₀_pos.trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i₀)).trans hk_mem.2)
  have hD1 : 1 ≤ DConst N α := one_le_DConst hα (Or.inl hN1)
  have hα' : -1 < α := by linarith
  have hh0 : 0 < hAlpha α 0 := hAlpha_pos hα' 0
  have hsq : 0 < Real.sqrt (hAlpha α 0) := Real.sqrt_pos.mpr hh0
  have hud : u.card ≤ d := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ u
  have hpow_split :
      (Real.sqrt (hAlpha α 0))⁻¹ ^ (d - u.card) =
        (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (Real.sqrt (hAlpha α 0)) ^ u.card := by
    have hd_eq : (Real.sqrt (hAlpha α 0))⁻¹ ^ d =
        (Real.sqrt (hAlpha α 0))⁻¹ ^ (d - u.card) *
          (Real.sqrt (hAlpha α 0))⁻¹ ^ u.card := by
      rw [← pow_add, Nat.sub_add_cancel hud]
    rw [hd_eq, mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq.ne', one_pow, mul_one]
  have hfactor : ∀ i ∈ u,
      Real.sqrt (hAlpha α 0) * |(pTilde α (k i)).eval (x i)| ≤ DConst N α := by
    intro i hi
    have hki1 : 1 ≤ k i := Nat.pos_of_ne_zero ((Function.mem_coeffSupp_iff k i).mp hi)
    have hkiN : k i ≤ N :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hk_mem.2
    exact sqrt_hAlpha_zero_mul_abs_pTilde_le hα hki1 hkiN (hx i)
  have hprod_le :
      (Real.sqrt (hAlpha α 0)) ^ u.card * ∏ i ∈ u, |(pTilde α (k i)).eval (x i)| ≤
        (DConst N α) ^ u.card := by
    calc
      (Real.sqrt (hAlpha α 0)) ^ u.card * ∏ i ∈ u, |(pTilde α (k i)).eval (x i)|
          = (∏ _i ∈ u, Real.sqrt (hAlpha α 0)) * ∏ i ∈ u, |(pTilde α (k i)).eval (x i)| := by
            rw [Finset.prod_const]
      _ = ∏ i ∈ u, (Real.sqrt (hAlpha α 0) * |(pTilde α (k i)).eval (x i)|) := by
            rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ u, DConst N α :=
            Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hsq.le (abs_nonneg _)) hfactor
      _ = (DConst N α) ^ u.card := Finset.prod_const _
  have hpow_m : (DConst N α) ^ u.card ≤ (DConst N α) ^ m :=
    pow_le_pow_right₀ hD1 hk_mem.1
  calc
    |anovaProdPoly d α k x|
        = |(Real.sqrt (hAlpha α 0))⁻¹ ^ (d - u.card) *
            ∏ i ∈ u, (pTilde α (k i)).eval (x i)| := by
          rw [anovaProdPoly_eq_prod_coeffSupp hα' k x]
    _ = (Real.sqrt (hAlpha α 0))⁻¹ ^ (d - u.card) *
          ∏ i ∈ u, |(pTilde α (k i)).eval (x i)| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hsq.le) _), Finset.abs_prod]
    _ = (Real.sqrt (hAlpha α 0))⁻¹ ^ d *
          ((Real.sqrt (hAlpha α 0)) ^ u.card * ∏ i ∈ u, |(pTilde α (k i)).eval (x i)|) := by
          rw [hpow_split, mul_assoc]
    _ ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ u.card :=
          mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (inv_nonneg.mpr hsq.le) d)
    _ ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m :=
          mul_le_mul_of_nonneg_left hpow_m (pow_nonneg (inv_nonneg.mpr hsq.le) d)

/-- Lemma 4: unified sup-norm bound over all `k ∈ KNmdFinset d N m`,
including `k = 0`. -/
theorem abs_anovaProdPoly_le_of_mem_KNmdFinset {d N m : ℕ} {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (hN : 1 ≤ N ∨ α = -(1 / 2 : ℝ)) {k : Fin d → ℕ} (hk : k ∈ KNmdFinset d N m)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    |anovaProdPoly d α k x| ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m := by
  by_cases h0 : (Function.coeffSupp k).card = 0
  · have hk0 : k = 0 :=
      (Function.coeffSupp_eq_empty_iff k).mp (Finset.card_eq_zero.mp h0)
    subst hk0
    have hD1 : 1 ≤ (DConst N α) ^ m := one_le_pow₀ (one_le_DConst hα hN)
    rw [abs_anovaProdPoly_zero (by linarith)]
    calc
      (Real.sqrt (hAlpha α 0))⁻¹ ^ d = (Real.sqrt (hAlpha α 0))⁻¹ ^ d * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m :=
        mul_le_mul_of_nonneg_left hD1 (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) d)
  · exact abs_anovaProdPoly_le hα hk (Nat.pos_of_ne_zero h0) hx

/-! ### 2. Gram Summands, Condition Number Bound (Theorem 1), and Remark 2 -/

/-- Single-sample rank-one Gram summand `H_p` in `gramMatrix d N m n α X = ∑ p, H_p`. -/
def gramSummand (d N m n : ℕ) (α : ℝ) (x : Fin d → ℝ) :
    Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
  Matrix.of fun i j ↦
    ((hAlpha α 0) ^ d / (n : ℝ)) *
      anovaProdPoly d α (basisEnum d N m i).1 x *
      anovaProdPoly d α (basisEnum d N m j).1 x

/-- Unfolding equation for `gramSummand`. -/
theorem gramSummand_def (d N m n : ℕ) (α : ℝ) (x : Fin d → ℝ) :
    gramSummand d N m n α x =
      Matrix.of fun i j ↦
        ((hAlpha α 0) ^ d / (n : ℝ)) *
          anovaProdPoly d α (basisEnum d N m i).1 x *
          anovaProdPoly d α (basisEnum d N m j).1 x := by
  unfold gramSummand; rfl

/-- Entrywise formula for `gramSummand`. -/
@[simp]
theorem gramSummand_apply (d N m n : ℕ) (α : ℝ) (x : Fin d → ℝ)
    (i j : Fin (KNmdFinset d N m).card) :
    gramSummand d N m n α x i j =
      ((hAlpha α 0) ^ d / (n : ℝ)) *
        anovaProdPoly d α (basisEnum d N m i).1 x *
        anovaProdPoly d α (basisEnum d N m j).1 x := by
  rw [gramSummand_def, Matrix.of_apply]

/-- Decomposition `gramMatrix d N m n α X = ∑ p : Fin n, gramSummand d N m n α (X p)`. -/
theorem gramMatrix_eq_sum_gramSummand (d N m : ℕ) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (X : Fin n → Fin d → ℝ) :
    gramMatrix d N m n α X = ∑ p : Fin n, gramSummand d N m n α (X p) := by
  ext i j
  rw [gramMatrix_apply d N m hn hα X i j, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gramSummand_apply]

/-- Each rank-one Gram summand `gramSummand d N m n α x` is positive semidefinite for `-1 < α`. -/
theorem posSemidef_gramSummand (d N m n : ℕ) {α : ℝ} (hα : -1 < α) (x : Fin d → ℝ) :
    (gramSummand d N m n α x).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have hzero : gramSummand d N m 0 α x = 0 := by
      ext i j; simp
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hh_pos : 0 < hAlpha α 0 := hAlpha_pos hα 0
    let A : Matrix (Fin 1) (Fin (KNmdFinset d N m).card) ℝ :=
      Matrix.of fun _ j ↦
        ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n) *
          anovaProdPoly d α (basisEnum d N m j).1 x
    have hsq_h : (Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d =
        (hAlpha α 0) ^ d := by
      rw [← mul_pow, Real.mul_self_sqrt hh_pos.le]
    have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hEq : gramSummand d N m n α x = Aᴴ * A := by
      ext i j
      rw [gramSummand_apply, Matrix.mul_apply, Fintype.sum_unique]
      simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      calc
        ((hAlpha α 0) ^ d / (n : ℝ)) *
            anovaProdPoly d α (basisEnum d N m i).1 x *
            anovaProdPoly d α (basisEnum d N m j).1 x
            = ((Real.sqrt (hAlpha α 0)) ^ d * (Real.sqrt (hAlpha α 0)) ^ d) /
                (Real.sqrt n * Real.sqrt n) *
                anovaProdPoly d α (basisEnum d N m i).1 x *
                anovaProdPoly d α (basisEnum d N m j).1 x := by rw [hsq_h, hsq_n]
        _ = ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n *
              anovaProdPoly d α (basisEnum d N m i).1 x) *
              ((Real.sqrt (hAlpha α 0)) ^ d / Real.sqrt n *
              anovaProdPoly d α (basisEnum d N m j).1 x) := by ring
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Equality `(KNmdFinset d N m).card = MDim N m d` for all `d`, `N`, `m`. -/
theorem card_KNmdFinset_eq_MDim (d N m : ℕ) :
    (KNmdFinset d N m).card = MDim N m d := by
  let m' : ℕ := min m (min d N)
  have hm' : m' ≤ min d N := min_le_right _ _
  have hset : KNmdFinset d N m = KNmdFinset d N m' := by
    ext k
    simp only [mem_KNmdFinset_iff]
    constructor
    · rintro ⟨hkm, hkN⟩
      have hkd : (Function.coeffSupp k).card ≤ d := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (Function.coeffSupp k)
      have hk_sum : (Function.coeffSupp k).card ≤ ∑ i : Fin d, k i := by
        calc
          (Function.coeffSupp k).card = ∑ _i ∈ Function.coeffSupp k, 1 := by simp
          _ ≤ ∑ i ∈ Function.coeffSupp k, k i :=
            Finset.sum_le_sum fun i hi ↦
              Nat.pos_of_ne_zero ((Function.mem_coeffSupp_iff k i).mp hi)
          _ ≤ ∑ i : Fin d, k i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      exact ⟨le_min hkm (le_min hkd (hk_sum.trans hkN)), hkN⟩
    · rintro ⟨hkm', hkN⟩
      exact ⟨hkm'.trans (min_le_left _ _), hkN⟩
  have hdim : MDim N m' d = MDim N m d := by
    rw [MDim_def, MDim_def]
    by_cases hle : m ≤ min d N
    · have hm'_eq : m' = m := min_eq_left hle
      rw [hm'_eq]
    · have hm'_eq : m' = min d N := min_eq_right (le_of_not_ge hle)
      have hmin_lt : min d N < m := lt_of_not_ge hle
      rw [hm'_eq]
      symm
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : min d N + 1 ≤ m + 1)]
      have hzero : ∑ p ∈ Finset.Ico (min d N + 1) (m + 1), d.choose p * N.choose p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_Ico] at hp
        have hgt : min d N < p := by omega
        rcases min_lt_iff.mp hgt with hd | hN
        · rw [Nat.choose_eq_zero_of_lt hd, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt hN, mul_zero]
      rw [hzero, add_zero]
  rw [hset, card_KNmdFinset d N m' hm', hdim]

/-- Nonemptiness of the canonical basis index type `Fin (KNmdFinset d N m).card`. -/
theorem nonempty_basisIndex (d N m : ℕ) :
    Nonempty (Fin (KNmdFinset d N m).card) := by
  have h0 : (0 : Fin d → ℕ) ∈ KNmdFinset d N m := by
    rw [mem_KNmdFinset_iff, Function.coeffSupp_zero, Finset.card_empty]
    exact ⟨Nat.zero_le m, by simp⟩
  have hpos : 0 < (KNmdFinset d N m).card := Finset.card_pos.mpr ⟨0, h0⟩
  exact Fin.pos_iff_nonempty.mp hpos

/-- Operator-norm bound on each Gram summand `H_p` (`‖H_p‖ ≤ D(N, α)^{2m} M_{N,m,d} / n`) via
Gershgorin discs and Lemma 4. -/
theorem opNorm_gramSummand_le {d N m n : ℕ} (hn : 0 < n) {α : ℝ}
    (hN : 1 ≤ N ∨ α = -(1 / 2 : ℝ)) (hα : -(1 / 2 : ℝ) ≤ α)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖gramSummand d N m n α x‖ ≤ (DConst N α) ^ (2 * m) * (MDim N m d : ℝ) / (n : ℝ) := by
  have hα' : -1 < α := by linarith
  have hh_pos : 0 < hAlpha α 0 := hAlpha_pos hα' 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_nn : 0 ≤ DConst N α := zero_le_one.trans (one_le_DConst hα hN)
  have hpsd : (gramSummand d N m n α x).PosSemidef := posSemidef_gramSummand d N m n hα' x
  have : Nonempty (Fin (KNmdFinset d N m).card) := nonempty_basisIndex d N m
  rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (KNmdFinset d N m).card)))
  let j₀ := e ⟨0, Fintype.card_pos⟩
  have heig_eq : hpsd.isHermitian.eigenvalues j₀ =
      hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, j₀, e]
  have hmem_spec : hpsd.isHermitian.eigenvalues j₀ ∈ spectrum ℝ (gramSummand d N m n α x) := by
    rw [hpsd.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨j₀, rfl⟩
  have hmem_ger := Matrix.spectrum_subset_iUnion_gershgorinDisc (gramSummand d N m n α x) hmem_spec
  obtain ⟨i, hi_ger⟩ := Set.mem_iUnion.mp hmem_ger
  rw [Matrix.mem_gershgorinDisc_iff, Matrix.offDiagRowSum_def] at hi_ger
  have hentry : ∀ a b : Fin (KNmdFinset d N m).card,
      ‖gramSummand d N m n α x a b‖ ≤ (DConst N α) ^ (2 * m) / (n : ℝ) := by
    intro a b
    have ha := abs_anovaProdPoly_le_of_mem_KNmdFinset hα hN (basisEnum d N m a).2 hx
    have hb := abs_anovaProdPoly_le_of_mem_KNmdFinset hα hN (basisEnum d N m b).2 hx
    rw [Real.norm_eq_abs, gramSummand_apply, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hh_pos.le d) hn_pos.le)]
    have hbd_nn : 0 ≤ (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) d) (pow_nonneg hD_nn m)
    have hmul_ab :
        |anovaProdPoly d α (basisEnum d N m a).1 x| *
            |anovaProdPoly d α (basisEnum d N m b).1 x| ≤
          ((Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m) *
            ((Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m) :=
      mul_le_mul ha hb (abs_nonneg _) hbd_nn
    have hsqrt_sq :
        (Real.sqrt (hAlpha α 0))⁻¹ ^ d * (Real.sqrt (hAlpha α 0))⁻¹ ^ d =
          ((hAlpha α 0) ^ d)⁻¹ := by
      rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt hh_pos.le, inv_pow]
    calc
      (hAlpha α 0) ^ d / (n : ℝ) *
          |anovaProdPoly d α (basisEnum d N m a).1 x| *
          |anovaProdPoly d α (basisEnum d N m b).1 x|
          = (hAlpha α 0) ^ d / (n : ℝ) *
              (|anovaProdPoly d α (basisEnum d N m a).1 x| *
                |anovaProdPoly d α (basisEnum d N m b).1 x|) := by ring
      _ ≤ (hAlpha α 0) ^ d / (n : ℝ) *
            (((Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m) *
              ((Real.sqrt (hAlpha α 0))⁻¹ ^ d * (DConst N α) ^ m)) :=
            mul_le_mul_of_nonneg_left hmul_ab (by positivity)
      _ = ((hAlpha α 0) ^ d * ((hAlpha α 0) ^ d)⁻¹) *
            ((DConst N α) ^ m * (DConst N α) ^ m) / (n : ℝ) := by
            rw [← hsqrt_sq]; ring
      _ = (DConst N α) ^ (2 * m) / (n : ℝ) := by
            rw [mul_inv_cancel₀ (pow_pos hh_pos d).ne', one_mul, ← pow_add, two_mul]
  have hrow_sum :
      ‖gramSummand d N m n α x i i‖ +
          ∑ j ∈ Finset.univ.erase i, ‖gramSummand d N m n α x i j‖ =
        ∑ j : Fin (KNmdFinset d N m).card, ‖gramSummand d N m n α x i j‖ :=
    Finset.add_sum_erase Finset.univ (fun j ↦ ‖gramSummand d N m n α x i j‖) (Finset.mem_univ i)
  have hle_sum : hpsd.isHermitian.eigenvalues j₀ ≤
      ∑ j : Fin (KNmdFinset d N m).card, ‖gramSummand d N m n α x i j‖ := by
    have htri : ‖hpsd.isHermitian.eigenvalues j₀‖ ≤
        ‖gramSummand d N m n α x i i‖ +
          ∑ j ∈ Finset.univ.erase i, ‖gramSummand d N m n α x i j‖ := by
      calc
        ‖hpsd.isHermitian.eigenvalues j₀‖
            = ‖(hpsd.isHermitian.eigenvalues j₀ - gramSummand d N m n α x i i) +
                gramSummand d N m n α x i i‖ := by ring_nf
        _ ≤ ‖hpsd.isHermitian.eigenvalues j₀ - gramSummand d N m n α x i i‖ +
              ‖gramSummand d N m n α x i i‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.univ.erase i, ‖gramSummand d N m n α x i j‖) +
              ‖gramSummand d N m n α x i i‖ := add_le_add hi_ger le_rfl
        _ = ‖gramSummand d N m n α x i i‖ +
              ∑ j ∈ Finset.univ.erase i, ‖gramSummand d N m n α x i j‖ := add_comm _ _
    exact (le_abs_self _).trans (htri.trans_eq hrow_sum)
  calc
    hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        = hpsd.isHermitian.eigenvalues j₀ := heig_eq.symm
    _ ≤ ∑ j : Fin (KNmdFinset d N m).card, ‖gramSummand d N m n α x i j‖ := hle_sum
    _ ≤ ∑ _j : Fin (KNmdFinset d N m).card, (DConst N α) ^ (2 * m) / (n : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ((KNmdFinset d N m).card : ℝ) * ((DConst N α) ^ (2 * m) / (n : ℝ)) := by
          simp
    _ = (DConst N α) ^ (2 * m) * (MDim N m d : ℝ) / (n : ℝ) := by
          rw [card_KNmdFinset_eq_MDim]; ring

/-- Almost everywhere with respect to `prodJacobiMeasure d α`, every coordinate lies in
`[-1, 1]`. -/
theorem ae_mem_Icc_prodJacobiMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    ∀ᵐ x ∂(prodJacobiMeasure d α), ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ t ∂(Polynomial.jacobiMeasure α α), t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Polynomial.ae_jacobiMeasure_iff_ae_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Set.Ioo_subset_Icc_self ht
  have hqmp := MeasureTheory.Measure.quasiMeasurePreserving_eval
    (fun _ : Fin d ↦ Polynomial.jacobiMeasure α α) i
  rw [prodJacobiMeasure_def]
  exact hqmp.ae h1

/-- Almost everywhere with respect to `prodJacobiProbMeasure d α`, every coordinate lies in
`[-1, 1]`. -/
theorem ae_mem_Icc_prodJacobiProbMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    ∀ᵐ x ∂(prodJacobiProbMeasure d α), ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂(prodJacobiMeasure d α), ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Icc_prodJacobiMeasure d hα
  have hne : ENNReal.ofReal ((hAlpha α 0) ^ d)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos (hAlpha_pos hα 0) d))
  rw [prodJacobiProbMeasure_eq_smul d hα, Measure.ae_ennreal_smul_measure_iff hne]
  exact h1

/-- A random vector distributed according to `prodJacobiProbMeasure d α` lies in `[-1, 1]^d`
almost surely. -/
theorem ae_mem_Icc_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {α : ℝ}
    (hα : -1 < α) {X : Ω → Fin d → ℝ} (hX_meas : Measurable X)
    (hX_law : P.map X = prodJacobiProbMeasure d α) :
    ∀ᵐ ω ∂P, ∀ i : Fin d, X ω i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hm_set : MeasurableSet {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := by
    have heq : {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Icc
  have hmap := ae_mem_Icc_prodJacobiProbMeasure d hα
  rw [← hX_law, ae_map_iff hX_meas.aemeasurable hm_set] at hmap
  exact hmap

private lemma integrable_anovaProdPoly_mul_prodJacobiProbMeasure {d : ℕ} {α : ℝ} (hα : -1 < α)
    (k l : Fin d → ℕ) :
    Integrable (fun x ↦ anovaProdPoly d α k x * anovaProdPoly d α l x)
      (prodJacobiProbMeasure d α) := by
  have hm := (memLp_two_anovaProdPoly hα k).integrable_mul (memLp_two_anovaProdPoly hα l)
  rw [prodJacobiProbMeasure_eq_smul d hα]
  exact hm.smul_measure ENNReal.ofReal_lt_top.ne

/-- Borel measurability of `gramSummand d N m n α`. -/
theorem measurable_gramSummand (d N m n : ℕ) (α : ℝ) :
    Measurable (gramSummand d N m n α) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hcont : Continuous fun x : Fin d → ℝ ↦ gramSummand d N m n α x i j := by
    simp_rw [gramSummand_apply, anovaProdPoly_def]
    fun_prop
  exact hcont.measurable

/-- Integrability of `ω ↦ gramSummand d N m n α (X ω)` when `X` has law
`prodJacobiProbMeasure d α`. -/
theorem integrable_gramSummand_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N m n : ℕ} {α : ℝ} (hα : -1 < α) {X : Ω → Fin d → ℝ}
    (hX_meas : Measurable X) (hX_law : P.map X = prodJacobiProbMeasure d α) :
    Integrable (fun ω ↦ gramSummand d N m n α (X ω)) P := by
  have hcomp : ∀ i j : Fin (KNmdFinset d N m).card,
      Integrable (fun ω ↦ gramSummand d N m n α (X ω) i j) P := by
    intro i j
    have hint_law : Integrable (fun x ↦ gramSummand d N m n α x i j)
        (prodJacobiProbMeasure d α) := by
      have hmul := integrable_anovaProdPoly_mul_prodJacobiProbMeasure hα
        (basisEnum d N m i).1 (basisEnum d N m j).1
      simpa only [gramSummand_apply, mul_assoc] using hmul.const_mul ((hAlpha α 0) ^ d / (n : ℝ))
    rw [← hX_law] at hint_law
    have hg_meas : Measurable fun x ↦ gramSummand d N m n α x i j := by
      have hcont : Continuous fun x : Fin d → ℝ ↦ gramSummand d N m n α x i j := by
        simp_rw [gramSummand_apply, anovaProdPoly_def]
        fun_prop
      exact hcont.measurable
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hX_meas.aemeasurable).mp hint_law
  have hsum : (fun ω ↦ gramSummand d N m n α (X ω)) =
      fun ω ↦ ∑ i, ∑ j, (gramSummand d N m n α (X ω) i j) •
        Matrix.single i j (1 : ℝ) := by
    ext ω a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hcomp i j).smul_const _

private lemma matrix_integral_apply {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix ι ι ℝ}
    (hf : Integrable f μ) (i j : ι) :
    (∫ ω, f ω ∂μ) i j = ∫ ω, f ω i j ∂μ := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (L.integral_comp_comm hf).symm

/-- Expectation of the Gram matrix equals the identity matrix (`E[G_{N,n,m}^{(α)}] = I`). -/
theorem integral_gramMatrix_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N m n : ℕ} (_hm : m ≤ min d N) (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) {X : Fin n → Ω → Fin d → ℝ} (hX_meas : ∀ p, Measurable (X p))
    (hX_law : ∀ p, P.map (X p) = prodJacobiProbMeasure d α) :
    ∫ ω, gramMatrix d N m n α (fun p ↦ X p ω) ∂P = 1 := by
  have hsum_eq : (fun ω ↦ gramMatrix d N m n α (fun p ↦ X p ω)) =
      fun ω ↦ ∑ p : Fin n, gramSummand d N m n α (X p ω) := by
    funext ω; exact gramMatrix_eq_sum_gramSummand d N m hn hα _
  have hint_p : ∀ p : Fin n, Integrable (fun ω ↦ gramSummand d N m n α (X p ω)) P :=
    fun p ↦ integrable_gramSummand_comp hα (hX_meas p) (hX_law p)
  have hint_G : Integrable (fun ω ↦ gramMatrix d N m n α (fun p ↦ X p ω)) P := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun p _ ↦ hint_p p
  have hh_pos : 0 < hAlpha α 0 := hAlpha_pos hα 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i j
  rw [matrix_integral_apply hint_G i j]
  simp_rw [gramMatrix_apply d N m hn hα _ i j]
  have hint_term : ∀ p : Fin n,
      Integrable (fun ω ↦ ((hAlpha α 0) ^ d / (n : ℝ)) *
        anovaProdPoly d α (basisEnum d N m i).1 (X p ω) *
        anovaProdPoly d α (basisEnum d N m j).1 (X p ω)) P := by
    intro p
    have hL : Integrable (fun ω ↦ gramSummand d N m n α (X p ω) i j) P := by
      let L : Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      exact L.integrable_comp (hint_p p)
    simpa only [gramSummand_apply] using hL
  rw [integral_finsetSum Finset.univ fun p _ ↦ hint_term p]
  have hterm_eq : ∀ p : Fin n,
      ∫ ω, ((hAlpha α 0) ^ d / (n : ℝ)) *
          anovaProdPoly d α (basisEnum d N m i).1 (X p ω) *
          anovaProdPoly d α (basisEnum d N m j).1 (X p ω) ∂P =
        if i = j then (n : ℝ)⁻¹ else 0 := by
    intro p
    have hm_prod : Measurable fun x : Fin d → ℝ ↦
        anovaProdPoly d α (basisEnum d N m i).1 x *
          anovaProdPoly d α (basisEnum d N m j).1 x := by
      have hcont : Continuous fun x : Fin d → ℝ ↦
          anovaProdPoly d α (basisEnum d N m i).1 x *
            anovaProdPoly d α (basisEnum d N m j).1 x := by
        simp_rw [anovaProdPoly_def]; fun_prop
      exact hcont.measurable
    calc
      ∫ ω, ((hAlpha α 0) ^ d / (n : ℝ)) *
          anovaProdPoly d α (basisEnum d N m i).1 (X p ω) *
          anovaProdPoly d α (basisEnum d N m j).1 (X p ω) ∂P
          = ((hAlpha α 0) ^ d / (n : ℝ)) *
              ∫ ω, anovaProdPoly d α (basisEnum d N m i).1 (X p ω) *
                anovaProdPoly d α (basisEnum d N m j).1 (X p ω) ∂P := by
            simp_rw [mul_assoc, integral_const_mul]
      _ = ((hAlpha α 0) ^ d / (n : ℝ)) *
            ∫ x, anovaProdPoly d α (basisEnum d N m i).1 x *
              anovaProdPoly d α (basisEnum d N m j).1 x ∂(prodJacobiProbMeasure d α) := by
            rw [← hX_law p, integral_map (hX_meas p).aemeasurable hm_prod.aestronglyMeasurable]
      _ = ((hAlpha α 0) ^ d / (n : ℝ)) *
            (((hAlpha α 0) ^ d)⁻¹ *
              weightedL2Inner d α (anovaProdPoly d α (basisEnum d N m i).1)
                (anovaProdPoly d α (basisEnum d N m j).1)) := by
            rw [integral_prodJacobiProbMeasure d hα, weightedL2Inner_def]
      _ = (n : ℝ)⁻¹ * if i = j then 1 else 0 := by
            rw [weightedL2Inner_anovaProdPoly hα]
            have heq_ij : (basisEnum d N m i).1 = (basisEnum d N m j).1 ↔ i = j := by
              rw [Subtype.coe_inj, (basisEnum d N m).apply_eq_iff_eq]
            simp only [heq_ij]
            have hne : (hAlpha α 0) ^ d ≠ 0 := (pow_pos hh_pos d).ne'
            by_cases hij : i = j
            · subst hij; simp; field_simp [hne]
            · simp [hij]
      _ = if i = j then (n : ℝ)⁻¹ else 0 := by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p _ ↦ hterm_eq p]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne', Matrix.one_apply_eq]
  · simp [hij]

/-- Spectral invertibility and operator-norm bounds for a positive semidefinite matrix with
`c ≤ A.lambdaMin`. -/
theorem isUnit_and_norms_of_le_lambdaMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hmin : c ≤ A.lambdaMin) :
    IsUnit A ∧ ‖A‖ ≤ A.lambdaMax ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hH := hA.isHermitian
  have heig_pos : ∀ i : ι, c ≤ hH.eigenvalues i :=
    fun i ↦ hmin.trans (hH.lambdaMin_le_eigenvalues i)
  have h0 : (0 : ℝ) ∉ spectrum ℝ A := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro ⟨i, hi⟩
    linarith [heig_pos i]
  have hunit : IsUnit A := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h0
    exact not_not.mp h0
  have hnormA : ‖A‖ ≤ A.lambdaMax := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (hc.le.trans (hmin.trans hH.isSymm.lambdaMin_le_lambdaMax))).2
      fun i ↦ ?_
    rw [Real.norm_of_nonneg (hc.le.trans (heig_pos i))]
    exact hH.le_lambdaMax_eigenvalues i
  have hnormAinv : ‖A⁻¹‖ ≤ c⁻¹ := by
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup ι ℝ := hH.eigenvectorUnitary.prop
    let dInv : ι → ℝ := fun i ↦ (hH.eigenvalues i)⁻¹
    have hspec : A = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hinv_eq : A⁻¹ = U * Matrix.diagonal dInv * star U := by
      refine Matrix.inv_eq_left_inv ?_
      have hD : Matrix.diagonal dInv * Matrix.diagonal hH.eigenvalues = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [dInv, inv_mul_cancel₀ (hc.trans_le (heig_pos i)).ne']
        · simp [hij]
      have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
      calc
        (U * Matrix.diagonal dInv * star U) * A
            = U * Matrix.diagonal dInv * (star U * U) *
                Matrix.diagonal hH.eigenvalues * star U := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dInv * Matrix.diagonal hH.eigenvalues) * star U := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * star U := by rw [hD, Matrix.mul_one]
        _ = 1 := Unitary.mul_star_self_of_mem hU
    have hnorm_U : ∀ M : Matrix ι ι ℝ, ‖U * M * star U‖ = ‖M‖ := fun M ↦ by
      change ‖((⟨U, hU⟩ : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ) * M *
        ((star ⟨U, hU⟩ : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ)‖ = ‖M‖
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [hinv_eq, hnorm_U, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)).2 fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans (heig_pos i)))]
    exact inv_anti₀ hc (heig_pos i)
  exact ⟨hunit, hnormA, hnormAinv⟩

private lemma sq_div_three_le_chernoffUpperRate {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  have h1 := ProbabilityTheory.bernstein_rate_le_bennettRate hδ0
  have hden : 0 < 2 * (1 + δ / 3) := by positivity
  have h2 : δ ^ 2 / 3 ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) hden (by linarith)
  exact h2.trans h1

/-- Theorem 1: high-probability upper bound on the $\ell_2$ condition
number of `gramMatrix d N m n α X`. -/
theorem condNumber_gramMatrix_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N m n : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N)
    (hn : 0 < n) {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ p, Measurable (X p))
    (hX_law : ∀ p, P.map (X p) = prodJacobiProbMeasure d α) :
    1 - 2 * (MDim N m d : ℝ) *
        Real.exp (-(δ ^ 2) * (n : ℝ) / (3 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) ≤
      P.real {ω | IsUnit (gramMatrix d N m n α fun p ↦ X p ω) ∧
        (gramMatrix d N m n α fun p ↦ X p ω).l2CondNumber ≤ (1 + δ) / (1 - δ)} := by
  have hα' : -1 < α := by linarith
  have hN1 : 1 ≤ N := hm.trans hmN
  have hD1 : 1 ≤ DConst N α := one_le_DConst hα (Or.inl hN1)
  have hD_pos : 0 < DConst N α := lt_of_lt_of_le zero_lt_one hD1
  have : Nonempty (Fin (KNmdFinset d N m).card) := nonempty_basisIndex d N m
  have hcard : (KNmdFinset d N m).card = MDim N m d := card_KNmdFinset_eq_MDim d N m
  have hM_pos : (0 : ℝ) < MDim N m d := by
    rw [← hcard, ← Fintype.card_fin (KNmdFinset d N m).card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set R : ℝ := (DConst N α) ^ (2 * m) * (MDim N m d : ℝ) / (n : ℝ)
  have hR : 0 < R := by positivity
  let H : Fin n → Ω → Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
    fun p ω ↦ gramSummand d N m n α (X p ω)
  have hH_ind : iIndepFun H P :=
    hX_ind.comp (fun _ ↦ gramSummand d N m n α) (fun _ ↦ measurable_gramSummand d N m n α)
  have hH_meas : ∀ p, AEMeasurable (H p) P :=
    fun p ↦ ((measurable_gramSummand d N m n α).comp (hX_meas p)).aemeasurable
  have hH_psd : ∀ p ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, (H p ω).PosSemidef :=
    fun p _ ↦ Filter.Eventually.of_forall fun ω ↦ posSemidef_gramSummand d N m n hα' (X p ω)
  have hX_Icc : ∀ p : Fin n, ∀ᵐ ω ∂P, ∀ i : Fin d, X p ω i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro p
    have hm_set : MeasurableSet {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := by
      have heq : {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} =
          ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Icc
    have hmap := ae_mem_Icc_prodJacobiProbMeasure d hα'
    rw [← hX_law p, ae_map_iff (hX_meas p).aemeasurable hm_set] at hmap
    exact hmap
  have hH_bdd : ∀ p ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, ‖H p ω‖ ≤ R := by
    intro p _
    filter_upwards [hX_Icc p] with ω hω
    exact opNorm_gramSummand_le hn (Or.inl hN1) hα hω
  have hsum_mean :
      ∑ p ∈ (Finset.univ : Finset (Fin n)), ∫ ω, H p ω ∂P = 1 := by
    have hint : ∀ p : Fin n, Integrable (H p) P :=
      fun p ↦ integrable_gramSummand_comp hα' (hX_meas p) (hX_law p)
    rw [← integral_finsetSum Finset.univ fun p _ ↦ hint p]
    have heq : (fun ω ↦ ∑ p : Fin n, H p ω) =
        fun ω ↦ gramMatrix d N m n α (fun p ↦ X p ω) := by
      funext ω; exact (gramMatrix_eq_sum_gramSummand d N m hn hα' _).symm
    rw [heq]
    exact integral_gramMatrix_eq_one (le_min hmd hmN) hn hα' hX_meas hX_law
  have hμ_min : (1 : ℝ) ≤ (∑ p ∈ (Finset.univ : Finset (Fin n)), ∫ ω, H p ω ∂P).lambdaMin := by
    rw [hsum_mean, Matrix.lambdaMin_one]
  have hμ_max : (∑ p ∈ (Finset.univ : Finset (Fin n)), ∫ ω, H p ω ∂P).lambdaMax ≤ (1 : ℝ) := by
    rw [hsum_mean, Matrix.lambdaMax_one]
  have hlo := Matrix.matrix_chernoff_lambdaMin_le hH_ind hH_meas hH_psd hR hH_bdd hμ_min
    hδ0.le hδ1
  have hup := Matrix.matrix_chernoff_lambdaMax_ge hH_ind hH_meas hH_psd hR hH_bdd hμ_max hδ0.le
  simp only [mul_one, Fintype.card_fin, hcard] at hlo hup
  have hexp_eq : -(1 / R) * (δ ^ 2 / 3) =
      -(δ ^ 2) * (n : ℝ) / (3 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ)) := by
    dsimp [R]; field_simp [hD_pos.ne', hM_pos.ne', hn_pos.ne']
  have hrate_lo : δ ^ 2 / 3 ≤ Matrix.chernoffLowerRate δ :=
    (by linarith [sq_nonneg δ] : δ ^ 2 / 3 ≤ δ ^ 2 / 2).trans
      (by rw [Matrix.chernoffLowerRate_eq_bennettRate_neg]
          exact ProbabilityTheory.sq_div_two_le_bennettRate_neg hδ0.le hδ1)
  have hrate_up : δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ :=
    sq_div_three_le_chernoffUpperRate hδ0.le hδ1.le
  have hlo' : P.real {ω | (∑ p : Fin n, H p ω).lambdaMin ≤ 1 - δ} ≤
      (MDim N m d : ℝ) *
        Real.exp (-(δ ^ 2) * (n : ℝ) / (3 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) := by
    refine hlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le)
    rw [← hexp_eq, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hrate_lo (by positivity)
  have hup' : P.real {ω | 1 + δ ≤ (∑ p : Fin n, H p ω).lambdaMax} ≤
      (MDim N m d : ℝ) *
        Real.exp (-(δ ^ 2) * (n : ℝ) / (3 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) := by
    refine hup.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le)
    rw [← hexp_eq, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hrate_up (by positivity)
  set G : Ω → Matrix (Fin (KNmdFinset d N m).card) (Fin (KNmdFinset d N m).card) ℝ :=
    fun ω ↦ gramMatrix d N m n α fun p ↦ X p ω
  have hG_eq : ∀ ω, ∑ p : Fin n, H p ω = G ω :=
    fun ω ↦ (gramMatrix_eq_sum_gramSummand d N m hn hα' _).symm
  have hG_psd : ∀ ω, (G ω).PosSemidef := fun ω ↦ by
    have hF : (designMatrix d N m n α fun p ↦ X p ω)ᴴ *
        (designMatrix d N m n α fun p ↦ X p ω) = G ω := by
      simp [G, gramMatrix_def]
    rw [← hF]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  set Good : Set Ω := {ω | IsUnit (G ω) ∧ (G ω).l2CondNumber ≤ (1 + δ) / (1 - δ)}
  set BadLo : Set Ω := {ω | (∑ p : Fin n, H p ω).lambdaMin ≤ 1 - δ}
  set BadUp : Set Ω := {ω | 1 + δ ≤ (∑ p : Fin n, H p ω).lambdaMax}
  have huniv : (Set.univ : Set Ω) ⊆ Good ∪ (BadLo ∪ BadUp) := by
    intro ω _
    by_cases h1 : (∑ p : Fin n, H p ω).lambdaMin ≤ 1 - δ
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : 1 + δ ≤ (∑ p : Fin n, H p ω).lambdaMax
      · exact Or.inr (Or.inr h2)
      · left
        have hmin_ge : 1 - δ ≤ (G ω).lambdaMin :=
          (not_le.mp h1).le.trans_eq (congrArg Matrix.lambdaMin (hG_eq ω))
        have hmax_le : (G ω).lambdaMax ≤ 1 + δ :=
          (congrArg Matrix.lambdaMax (hG_eq ω)).symm ▸ (not_le.mp h2).le
        have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
        obtain ⟨hunit, hnormA, hnormAinv⟩ :=
          isUnit_and_norms_of_le_lambdaMin (hG_psd ω) h1d hmin_ge
        refine ⟨hunit, ?_⟩
        rw [Matrix.l2CondNumber_def]
        have hmax_nn : 0 ≤ (G ω).lambdaMax :=
          h1d.le.trans (hmin_ge.trans (hG_psd ω).isHermitian.isSymm.lambdaMin_le_lambdaMax)
        calc
          ‖G ω‖ * ‖(G ω)⁻¹‖ ≤ (G ω).lambdaMax * (1 - δ)⁻¹ :=
            mul_le_mul hnormA hnormAinv (norm_nonneg _) hmax_nn
          _ ≤ (1 + δ) * (1 - δ)⁻¹ :=
            mul_le_mul_of_nonneg_right hmax_le (inv_nonneg.mpr h1d.le)
          _ = (1 + δ) / (1 - δ) := (div_eq_mul_inv _ _).symm
  have h1 : (1 : ℝ) ≤ P.real Good + (P.real BadLo + P.real BadUp) := by
    calc
      (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (Good ∪ (BadLo ∪ BadUp)) := measureReal_mono huniv
      _ ≤ P.real Good + P.real (BadLo ∪ BadUp) := measureReal_union_le _ _
      _ ≤ P.real Good + (P.real BadLo + P.real BadUp) :=
            add_le_add le_rfl (measureReal_union_le _ _)
  linarith

/-- Remark 2: for `N ≥ 1` and `α > -1/2`, `D(N, -1/2) < D(N, α)`, so the Chebyshev choice
`α = -1/2` strictly minimizes `D(N, α)` in Theorem 1. -/
theorem DConst_neg_half_lt {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -(1 / 2 : ℝ) < α) :
    DConst N (-(1 / 2 : ℝ)) < DConst N α := by
  rw [DConst_neg_half, DConst_of_ne_neg_half N hα.ne']
  have hpi3 : (2 : ℝ) ^ 4 < Real.pi ^ 3 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    calc
      (2 : ℝ) ^ 4 < (3 : ℝ) ^ 3 := by norm_num
      _ < Real.pi ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
  have hpi_gt2 : (2 : ℝ) < Real.pi ^ (3 / 4 : ℝ) := by
    have hpi3' : (2 : ℝ) ^ (4 : ℝ) < Real.pi ^ (3 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      exact hpi3
    have hpow : ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) < (Real.pi ^ (3 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hpi3' (by norm_num)
    have hlhs : ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hrhs : (Real.pi ^ (3 : ℝ)) ^ (1 / 4 : ℝ) = Real.pi ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_mul Real.pi_pos.le]; norm_num
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (α + 1 / 2) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have hexp1 : (1 : ℝ) ≤ Real.exp (α + 3 / 4) := Real.one_le_exp (by linarith)
  calc
    (2 : ℝ) < Real.pi ^ (3 / 4 : ℝ) := hpi_gt2
    _ ≤ Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) := le_mul_of_one_le_right (by positivity) hN1
    _ ≤ Real.pi ^ (3 / 4 : ℝ) * (N : ℝ) ^ (α + 1 / 2) * Real.exp (α + 3 / 4) :=
      le_mul_of_one_le_right (by positivity) hexp1

end

end Papers.arxiv_2208_02891
