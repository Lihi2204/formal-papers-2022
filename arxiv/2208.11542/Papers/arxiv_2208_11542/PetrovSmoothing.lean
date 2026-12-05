module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Papers.arxiv_2208_11542.BallCubeMoments
public import Papers.arxiv_2208_11542.Defs
public import Papers.arxiv_2208_11542.PetrovCramer
public import Papers.arxiv_2208_11542.PetrovSeries

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Parseval
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Moments.Basic

/-!
# Petrov–Edgeworth Lipschitz Regularity and Fejér–Parseval Convolution Identity

This module establishes uniform boundedness and global Lipschitz regularity of the `K`-term
Petrov–Edgeworth expansion `petrovExpansion d δ U K`, defines the Fourier-side Chebyshev–Hermite
expansion terms `petrovFourierTerm`, and proves the Fejér–Parseval band-limited convolution bound
relating `cdf (stdBallSqLaw d δ U) - petrovExpansion d δ U K` to its characteristic-function
approximation error in Section 5 of Noonan and Zhigljavsky, *Improving exploration strategies in
large dimensions and rate of convergence of global random search algorithms*, `arXiv:2208.11542v1`,
under standard Lean axioms.

## Main declarations

* `abs_pow_mul_exp_neg_le`, `norm_cexp_neg_sq_div_two`: global polynomial-Gaussian envelope and
  complex Gaussian norm identity.
* `exists_petrovExpansion_lipschitz_and_bound`: dimension-uniform supremum and Lipschitz bounds for
  `petrovExpansion d δ U K`.
* `petrovFourierTerm`, `integrableOn_Icc_petrovFourier_diff`, `abs_integral_petrov_conv_le`:
  Fourier-side Petrov expansion terms, local `L¹([-T, T])` integrability against `|ξ|⁻¹`, and
  Fejér–Parseval convolution inequality.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1208–1284): `\label{petrov_approx}` (lines 1211–1237).
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal

/-- Global envelope bound for `|t| ^ k * exp(-b * t ^ 2)` (`0 < b`). -/
theorem abs_pow_mul_exp_neg_le (k : ℕ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    |t| ^ k * Real.exp (-b * t ^ 2) ≤ max 1 ((k.factorial : ℝ) / b ^ k) := by
  rcases le_or_gt |t| 1 with hle | hgt
  · exact ((mul_le_mul (pow_le_one₀ (abs_nonneg t) hle)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
      (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans (le_max_left _ _)
  · have ht_sq : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hpow : |t| ^ k ≤ (b * t ^ 2) ^ k / b ^ k := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero k hb.ne')]
      exact pow_le_pow_left₀ (abs_nonneg t) ht_sq k
    have hexp := Real.pow_div_factorial_le_exp (b * t ^ 2) (by positivity) k
    have hb_le : (b * t ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (b * t ^ 2) := by
      have hpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
      have h' := (div_le_iff₀ hpos).mp hexp
      linarith
    refine (mul_le_mul_of_nonneg_right (hpow.trans
      (div_le_div_of_nonneg_right hb_le (pow_nonneg hb.le k))) (Real.exp_nonneg _)).trans
      ((?_: _ ≤ (k.factorial : ℝ) / b ^ k).trans (le_max_right _ _))
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, show b * t ^ 2 + -b * t ^ 2 = 0 by ring,
      Real.exp_zero, mul_one]

private lemma exists_abs_gaussianPDFReal_mul_hermiteℝ_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      |gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t| ≤ C := by
  let P : Polynomial ℝ := TauCeti.hermiteℝ m
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| *
      max 1 ((i.factorial : ℝ) / (1 / 2 : ℝ) ^ i),
    Finset.sum_nonneg fun i _ ↦ by positivity, fun t ↦ ?_⟩
  have hpdf_le : |gaussianPDFReal 0 1 t| ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)),
      abs_of_pos (Real.exp_pos _), show -(t ^ 2 / 2) = -(1 / 2 : ℝ) * t ^ 2 by ring]
    exact mul_le_of_le_one_left (Real.exp_nonneg _)
      (inv_le_one_of_one_le₀ (by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hpdf_le (abs_nonneg _)).trans ?_
  rw [show (TauCeti.hermiteℝ m).eval t = P.eval t from rfl, Polynomial.eval_eq_sum_range]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_pow, show Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (|P.coeff i| * |t| ^ i) =
      |P.coeff i| * (|t| ^ i * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_le i (by norm_num) t) (abs_nonneg _)

/-- Uniform supremum bound on `|cdf (stdBallSqLaw d δ U) - petrovExpansion d δ U K|` and global
Lipschitz constant for `petrovExpansion d δ U K` across `1 ≤ d` and `|U j - 1 / 2| ≤ M`. -/
theorem exists_petrovExpansion_lipschitz_and_bound (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ η₀ M_lip : ℝ, 0 ≤ η₀ ∧ 0 ≤ M_lip ∧
      ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
        (∀ j : Fin d, |U j - 1 / 2| ≤ M) →
          (∀ x : ℝ, |cdf (stdBallSqLaw d δ U) x - petrovExpansion d δ U K x| ≤ η₀) ∧
          (∀ u v : ℝ, |petrovExpansion d δ U K u - petrovExpansion d δ U K v| ≤
            M_lip * |u - v|) := by
  choose C_lam hC_lam_nn hC_lam using fun m : ℕ ↦ exists_petrovStdCumulant_uniform_bound hδ hM m
  choose C_H hC_H_nn hC_H using fun m : ℕ ↦ exists_abs_gaussianPDFReal_mul_hermiteℝ_le m
  let Q_bnd (ν : ℕ) : ℝ :=
    ∑ k ∈ petrovPartitionSet ν, C_H (ν + 2 * (∑ m : Fin ν, k m) - 1) *
      ∏ m : Fin ν,
        (1 / ((k m).factorial : ℝ)) * (C_lam (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m
  let Q'_bnd (ν : ℕ) : ℝ :=
    ∑ k ∈ petrovPartitionSet ν, C_H (ν + 2 * ∑ m : Fin ν, k m) *
      ∏ m : Fin ν,
        (1 / ((k m).factorial : ℝ)) * (C_lam (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m
  have hQ_nn (ν : ℕ) : 0 ≤ Q_bnd ν := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hC_H_nn _) (Finset.prod_nonneg fun m _ ↦
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hC_lam_nn _) (by positivity)) _))
  have hQ'_nn (ν : ℕ) : 0 ≤ Q'_bnd ν := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hC_H_nn _) (Finset.prod_nonneg fun m _ ↦
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hC_lam_nn _) (by positivity)) _))
  refine ⟨1 + ∑ ν ∈ Finset.Icc 1 K, Q_bnd ν, 1 + ∑ ν ∈ Finset.Icc 1 K, Q'_bnd ν,
    add_nonneg zero_le_one (Finset.sum_nonneg fun ν _ ↦ hQ_nn ν),
    add_nonneg zero_le_one (Finset.sum_nonneg fun ν _ ↦ hQ'_nn ν), fun d hd U hU ↦ ?_⟩
  have hμ_prob := isProbabilityMeasure_stdBallSqLaw d hδ U
  have hd_rpow (ν : ℕ) : 1 ≤ (d : ℝ) ^ ((ν : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by positivity)
  have hcoeff_le {ν : ℕ} (k : Fin ν → ℕ) :
      |∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
          (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m| ≤
        ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
          (C_lam (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m := by
    rw [Finset.abs_prod]
    gcongr with m _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((k m).factorial : ℝ)), abs_pow,
      abs_div, show |((m.1 + 3).factorial : ℝ)| = ((m.1 + 3).factorial : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    exact hC_lam (m.1 + 3) d hd U hU
  have hQ_le (ν : ℕ) (x : ℝ) : |petrovPoly d δ U ν x| ≤ Q_bnd ν := by
    rw [petrovPoly_def, show -gaussianPDFReal 0 1 x * _ =
      ∑ k ∈ petrovPartitionSet ν, (-gaussianPDFReal 0 1 x *
        (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval x) *
        ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
          (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, neg_mul, abs_neg]
    exact mul_le_mul (hC_H _ x) (hcoeff_le k) (abs_nonneg _) (hC_H_nn _)
  refine ⟨fun x ↦ ?_, fun u v ↦ ?_⟩
  · rw [petrovExpansion_def, show cdf (stdBallSqLaw d δ U) x - (cdf (gaussianReal 0 1) x + _) =
      (cdf (stdBallSqLaw d δ U) x - cdf (gaussianReal 0 1) x) -
      ∑ ν ∈ Finset.Icc 1 K, petrovPoly d δ U ν x / (d : ℝ) ^ ((ν : ℝ) / 2) by ring]
    have hcdf1 : |cdf (stdBallSqLaw d δ U) x - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg (stdBallSqLaw d δ U) x, cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_le_one (stdBallSqLaw d δ U) x, cdf_nonneg (gaussianReal 0 1) x]⟩
    refine (abs_sub _ _).trans (add_le_add hcdf1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun ν _ ↦ ?_
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hd_rpow ν))]
    exact (div_le_self (abs_nonneg _) (hd_rpow ν)).trans (hQ_le ν x)
  · let G' (t : ℝ) : ℝ := gaussianPDFReal 0 1 t +
      ∑ ν ∈ Finset.Icc 1 K, (∑ k ∈ petrovPartitionSet ν,
        gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (ν + 2 * ∑ m : Fin ν, k m)).eval t *
          ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
            (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m) /
        (d : ℝ) ^ ((ν : ℝ) / 2)
    have hderiv (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
        HasDerivWithinAt (petrovExpansion d δ U K) (G' t) Set.univ t := by
      rw [hasDerivWithinAt_univ, funext (petrovExpansion_def d δ U K)]
      refine (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).add
        (HasDerivAt.fun_sum fun ν hν ↦ ?_)
      have hν1 : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
      have hQ_fun : petrovPoly d δ U ν = fun x ↦ ∑ k ∈ petrovPartitionSet ν,
          (-gaussianPDFReal 0 1 x *
            (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval x) *
          ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
            (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m := by
        ext x; rw [petrovPoly_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine (HasDerivAt.div_const ?_ _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by rw [hQ_fun])
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hsub : ν + 2 * (∑ m : Fin ν, k m) - 1 + 1 = ν + 2 * ∑ m : Fin ν, k m := by omega
      simpa only [hsub] using
        (hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ
          (ν + 2 * (∑ m : Fin ν, k m) - 1) t).mul_const _
    have hG'_le (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
        ‖G' t‖ ≤ 1 + ∑ ν ∈ Finset.Icc 1 K, Q'_bnd ν := by
      rw [Real.norm_eq_abs]
      have hφ1 : |gaussianPDFReal 0 1 t| ≤ 1 := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)),
          abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (inv_le_one_of_one_le₀ (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])))
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
          (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
      refine (abs_add_le _ _).trans (add_le_add hφ1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      refine Finset.sum_le_sum fun ν _ ↦ ?_
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hd_rpow ν))]
      refine (div_le_self (abs_nonneg _) (hd_rpow ν)).trans
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      rw [abs_mul]
      exact mul_le_mul (hC_H _ t) (hcoeff_le k) (abs_nonneg _) (hC_H_nn _)
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hG'_le convex_univ
        (Set.mem_univ v) (Set.mem_univ u)

/-- `ν`-th Fourier-side polynomial factor in Petrov's cumulant expansion of the characteristic
function. -/
noncomputable def petrovFourierTerm (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ν : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ petrovPartitionSet ν,
    ∏ m : Fin ν,
      (1 / ((k m).factorial : ℝ) : ℂ) *
        ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
          (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m

theorem petrovFourierTerm_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ν : ℕ) (ξ : ℝ) :
    petrovFourierTerm d δ U ν ξ =
      ∑ k ∈ petrovPartitionSet ν,
        ∏ m : Fin ν,
          (1 / ((k m).factorial : ℝ) : ℂ) *
            ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
              (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m := by
  rfl

private lemma continuous_petrovFourierTerm (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ν : ℕ) : Continuous (petrovFourierTerm d δ U ν) := by
  rw [funext (petrovFourierTerm_def d δ U ν)]
  fun_prop

/-- Norm of the complex Gaussian factor `exp(-ξ ^ 2 / 2)` for real `ξ`. -/
theorem norm_cexp_neg_sq_div_two (ξ : ℝ) :
    ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2))‖ = Real.exp (-(ξ ^ 2 / 2)) := by
  rw [show -((ξ : ℂ) ^ 2 / 2) = ((-(ξ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma ofReal_fejerSincKernel_eq_setIntegral_Icc {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ((fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ξ in Set.Icc (-T) T,
          Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * (1 - (|ξ| / T : ℝ)) := by
  let g (ξ : ℝ) : ℂ := Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * (1 - (|ξ| / T : ℝ))
  have hg_cont : Continuous g := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-T) 0)
      (hg_cont.intervalIntegrable 0 T)]
  have hneg := intervalIntegral.integral_comp_neg g (a := 0) (b := T)
  rw [neg_zero] at hneg
  rw [← hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun ξ ↦ g (-ξ)).intervalIntegrable 0 T)
    (hg_cont.intervalIntegrable 0 T)]
  have hcos : ∫ ξ in (0 : ℝ)..T, (g (-ξ) + g ξ) =
      (2 : ℂ) * ((∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Real.cos (ξ * y) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hT.le] at hξ; dsimp [g]
    rw [abs_neg, abs_of_nonneg hξ.1, Complex.ofReal_neg]
    have h2c := Complex.two_cos ((ξ * y : ℝ) : ℂ)
    rw [← Complex.ofReal_cos] at h2c
    have he1 : -Complex.I * -(ξ : ℂ) * (y : ℂ) = ((ξ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have he2 : -Complex.I * (ξ : ℂ) * (y : ℂ) = -((ξ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he1, he2, ← add_mul, ← h2c]
    push_cast; ring
  rw [hcos, fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T y, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  set I_cos : ℂ := ((∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * y) : ℝ) : ℂ)
  field_simp [hpi]

private lemma integrable_petrovPoly_and_deriv (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    {ν : ℕ} (hν : 1 ≤ ν) :
    Integrable (petrovPoly d δ U ν) ∧ Integrable (deriv (petrovPoly d δ U ν)) := by
  have hint_hg (m : ℕ) :
      Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t) := by
    have heq : (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t) =
        fun t : ℝ ↦ (√(2 * Real.pi))⁻¹ *
          (Polynomial.aeval t (Polynomial.hermite m) * Real.exp (-(t ^ 2 / 2))) := by
      ext t; rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.eval_hermiteℝ]; ring
    exact heq ▸ (TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite m)).const_mul _
  let coeff (k : Fin ν → ℕ) : ℝ :=
    ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
      (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m
  have hQ : petrovPoly d δ U ν = fun t ↦ ∑ k ∈ petrovPartitionSet ν,
      (-gaussianPDFReal 0 1 t *
        (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval t) * coeff k := by
    ext t; rw [petrovPoly_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdQ : deriv (petrovPoly d δ U ν) = fun t ↦ ∑ k ∈ petrovPartitionSet ν,
      (gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (ν + 2 * ∑ m : Fin ν, k m)).eval t) * coeff k := by
    ext t
    refine (HasDerivAt.deriv ?_)
    rw [hQ]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hsub : ν + 2 * (∑ m : Fin ν, k m) - 1 + 1 = ν + 2 * ∑ m : Fin ν, k m := by omega
    simpa only [hsub] using
      (hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ
        (ν + 2 * (∑ m : Fin ν, k m) - 1) t).mul_const (coeff k)
  refine ⟨hQ ▸ integrable_finsetSum _ fun k _ ↦ ?_,
    hdQ ▸ integrable_finsetSum _ fun k _ ↦ (hint_hg _).mul_const _⟩
  exact ((hint_hg (ν + 2 * (∑ m : Fin ν, k m) - 1)).neg.congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply]; ring)).mul_const _

private lemma ofReal_integral_petrovPoly_mul_fejerSincKernel (d : ℕ) (δ : ℝ)
    (U : EuclideanSpace ℝ (Fin d)) {ν : ℕ} (hν : 1 ≤ ν) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    ((∫ y : ℝ, petrovPoly d δ U ν (w - y) * fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ξ in Set.Icc (-T) T,
          Complex.exp (-Complex.I * (ξ : ℂ) * (w : ℂ)) *
            ((Complex.exp (-((ξ : ℂ) ^ 2 / 2)) * petrovFourierTerm d δ U ν ξ) /
              (-Complex.I * (ξ : ℂ))) *
            (1 - (|ξ| / T : ℝ)) := by
  let Q := petrovPoly d δ U ν
  obtain ⟨hQ_int, hdQ_int⟩ := integrable_petrovPoly_and_deriv d δ U hν
  have hQ_sub : Integrable (fun y : ℝ ↦ (Q (w - y) : ℂ)) volume := (hQ_int.comp_sub_left w).ofReal
  let K_ξ (ξ : ℝ) : ℂ := (1 - (|ξ| / T : ℝ))
  have hK_int : Integrable K_ξ (volume.restrict (Set.Icc (-T) T)) :=
    (by fun_prop : Continuous K_ξ).integrableOn_Icc
  let F (y ξ : ℝ) : ℂ :=
    (Q (w - y) : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * K_ξ ξ)
  have hF_prod : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Set.Icc (-T) T))) := by
    have hQ_cont : Continuous Q := by
      dsimp only [Q]; rw [funext (petrovPoly_def d δ U ν)]
      have hG : Continuous (gaussianPDFReal 0 1) := by
        rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
      have hH (m : ℕ) : Continuous (fun t : ℝ ↦ (TauCeti.hermiteℝ m).eval t) :=
        (TauCeti.hermiteℝ m).continuous
      fun_prop
    refine (hQ_sub.norm.mul_prod hK_int.norm).mono'
      (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, F]
    rw [norm_mul, norm_mul, show -Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
      ((-p.2 * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlhs : ((∫ y : ℝ, Q (w - y) * fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ∫ ξ in Set.Icc (-T) T, F y ξ := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Complex.ofReal_mul, ofReal_fejerSincKernel_eq_setIntegral_Icc hT, ← mul_assoc,
      mul_comm (Q (w - y) : ℂ) (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
  change ((∫ y : ℝ, Q (w - y) * fejerSincKernel T y : ℝ) : ℂ) = _
  rw [hlhs, integral_integral_swap hF_prod]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0)] with ξ hξ
  dsimp [F]
  rw [show ∫ y : ℝ, (Q (w - y) : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * K_ξ ξ) =
      (∫ y : ℝ, (Q (w - y) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))) * K_ξ ξ by
    simp_rw [← mul_assoc]; exact integral_mul_const _ _]
  congr 1
  have hshift : ∫ y : ℝ, (Q (w - y) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) =
      ∫ u : ℝ, (Q u : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((w - u : ℝ) : ℂ)) := by
    simpa only [sub_sub_cancel] using integral_sub_left_eq_self
      (fun u : ℝ ↦ (Q u : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((w - u : ℝ) : ℂ))) volume w
  rw [hshift]
  have hexp_split (u : ℝ) :
      (Q u : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((w - u : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (w : ℂ)) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) * (Q u : ℂ)) := by
    rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add,
      show -(-Complex.I * (ξ : ℂ) * (u : ℂ)) = Complex.I * (ξ : ℂ) * (u : ℂ) by ring]; ring
  simp_rw [hexp_split]; rw [integral_const_mul]; congr 1
  let u_fn (u : ℝ) : ℂ := Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))
  have hu_int (g : ℝ → ℝ) (hg : Integrable g) :
      Integrable (fun u : ℝ ↦ u_fn u * (g u : ℂ)) := by
    refine hg.norm.mono' ((by fun_prop : Continuous u_fn).aestronglyMeasurable.mul
      hg.ofReal.aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [u_fn]; rw [norm_mul, show Complex.I * (ξ : ℂ) * (u : ℂ) = ((ξ * u : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hd_prod (u : ℝ) : HasDerivAt (fun x : ℝ ↦ u_fn x * (Q x : ℂ))
      ((Complex.I * (ξ : ℂ)) * (u_fn u * (Q u : ℂ)) + u_fn u * ((deriv Q u : ℝ) : ℂ)) u := by
    have hu_d : HasDerivAt u_fn (u_fn u * (Complex.I * (ξ : ℂ))) u :=
      ((Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ξ : ℂ))).cexp).congr_deriv
        (by dsimp [u_fn]; ring)
    have hQ_d : HasDerivAt Q (deriv Q u) u := by
      have hd : DifferentiableAt ℝ Q u := by
        rw [show Q = petrovPoly d δ U ν from rfl, funext (petrovPoly_def d δ U ν)]
        have hG : DifferentiableAt ℝ (gaussianPDFReal 0 1) u :=
          (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u).differentiableAt
        have hH (m : ℕ) : DifferentiableAt ℝ (fun t : ℝ ↦ (TauCeti.hermiteℝ m).eval t) u :=
          (TauCeti.hermiteℝ m).differentiableAt
        fun_prop
      exact hd.hasDerivAt
    exact (hu_d.mul hQ_d.ofReal_comp).congr_deriv (by ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd_prod
    (((hu_int Q hQ_int).const_mul _).add (hu_int (deriv Q) hdQ_int)) (hu_int Q hQ_int)
  rw [integral_add ((hu_int Q hQ_int).const_mul _) (hu_int (deriv Q) hdQ_int),
    integral_const_mul] at hzero
  have hibp : ∫ u : ℝ, u_fn u * (Q u : ℂ) =
      (∫ u : ℝ, u_fn u * ((deriv Q u : ℝ) : ℂ)) / (-Complex.I * (ξ : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hξ))]; linear_combination -hzero
  dsimp only [u_fn, Q] at hibp ⊢
  rw [hibp, integral_cexp_mul_deriv_petrovPoly d δ U hν ξ, petrovFourierTerm_def]

private lemma norm_petrovFourierTerm_le_mul_abs (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    {ν : ℕ} (hν : 1 ≤ ν) (ξ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (-|ξ| - 1) (|ξ| + 1),
      ‖petrovFourierTerm d δ U ν t‖ ≤ C * |t| := by
  let R : ℝ := |ξ| + 1
  let coeff (k : Fin ν → ℕ) : ℝ :=
    ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
      (|petrovStdCumulant d δ U (m.1 + 3)| / ((m.1 + 3).factorial : ℝ)) ^ k m
  refine ⟨∑ k ∈ petrovPartitionSet ν, coeff k * R ^ (∑ m : Fin ν, (m.1 + 3) * k m - 1),
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by positivity))
      (by positivity), fun t ht ↦ ?_⟩
  have ht_le : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [petrovFourierTerm_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hpos_deg : 1 ≤ ∑ m : Fin ν, (m.1 + 3) * k m := by
    have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      Nat.mul_le_mul_right (k m) (by omega : m.1 + 1 ≤ m.1 + 3)
    have := mem_petrovPartitionSet.mp hk; omega
  rw [norm_prod]
  have hprod_le : (∏ m : Fin ν, ‖(1 / ((k m).factorial : ℝ) : ℂ) *
        ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
          (Complex.I * (t : ℂ)) ^ (m.1 + 3)) ^ k m‖) ≤
      coeff k * |t| ^ (∑ m : Fin ν, (m.1 + 3) * k m) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with m _
    simp only [norm_mul, norm_div, norm_pow, norm_one, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, Nat.abs_cast, mul_pow, ← pow_mul]
    exact le_of_eq (by ring)
  refine hprod_le.trans ?_
  rw [show |t| ^ (∑ m : Fin ν, (m.1 + 3) * k m) =
      |t| ^ (∑ m : Fin ν, (m.1 + 3) * k m - 1) * |t| by
    rw [← pow_succ, Nat.sub_add_cancel hpos_deg], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_le _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by positivity)))
    (abs_nonneg t)

private lemma integrableOn_Icc_norm_petrovFourierTerm_div {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (U : EuclideanSpace ℝ (Fin d)) {ν : ℕ} (hν : 1 ≤ ν) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun ξ : ℝ ↦
      ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
        (((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ / |ξ|)
      (Set.Icc (-T) T) := by
  obtain ⟨C, hC_nn, hC⟩ := norm_petrovFourierTerm_le_mul_abs d δ U hν T
  have hp := continuous_petrovFourierTerm d δ U ν
  have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
      (((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)) := by fun_prop
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
    ((hcont.norm.measurable.div continuous_abs.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp [hC_nn]
  · rw [div_le_iff₀ (abs_pos.mpr hξ0), norm_mul, norm_mul, norm_cexp_neg_sq_div_two,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp1 : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
    have hd1 : 1 / (d : ℝ) ^ ((ν : ℝ) / 2) ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by positivity)) (by positivity)
    have hξ_mem : ξ ∈ Set.Icc (-|T| - 1) (|T| + 1) := by
      rw [abs_of_pos hT]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    exact (mul_le_mul hexp1 (mul_le_mul hd1 (hC ξ hξ_mem) (norm_nonneg _) zero_le_one)
      (by positivity) zero_le_one).trans_eq (by ring)

/-- Local integrability on `[-T, T]` against `|ξ|⁻¹` of the Fourier-side Petrov characteristic
difference (`1 ≤ d`, `0 < δ`, `0 < T`). -/
theorem integrableOn_Icc_petrovFourier_diff {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (K : ℕ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun ξ : ℝ ↦
      ‖charFun (stdBallSqLaw d δ U) ξ -
        Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
          (1 + ∑ ν ∈ Finset.Icc 1 K,
            ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ / |ξ|)
      (Set.Icc (-T) T) ∧
    IntegrableOn (fun ξ : ℝ ↦
      ‖charFun (stdBallSqLaw d δ U) ξ - charFun (gaussianReal 0 1) ξ‖ / |ξ|)
      (Set.Icc (-T) T) := by
  let μ := stdBallSqLaw d δ U
  have := isProbabilityMeasure_stdBallSqLaw d hδ U
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  have hμ_int1 : Integrable (fun x : ℝ ↦ |x| ^ 1) μ := by
    dsimp only [μ]; rw [stdBallSqLaw_def]
    refine (integrable_map_measure (continuous_abs.pow 1).measurable.aestronglyMeasurable
      (continuous_stdBallSqMap d δ U).aemeasurable).mpr ?_
    have hb : Integrable (ballSqDist U) (deltaCubeMeasure d δ) :=
      (integrable_pow_of_zero_mem_interior_integrableExpSet
        (zero_mem_interior_integrableExpSet_ballSqDist d hδ U) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)
    exact (((hb.sub (integrable_const _)).div_const _).abs).congr
      (Filter.Eventually.of_forall fun _ ↦ (pow_one _).symm)
  have hγ_int1 : Integrable (fun x : ℝ ↦ |x| ^ 1) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs.congr
      (Filter.Eventually.of_forall fun _ ↦ (pow_one _).symm)
  have hbase_int : IntegrableOn (fun ξ : ℝ ↦
      ‖charFun μ ξ - charFun (gaussianReal 0 1) ξ‖ / |ξ|) (Set.Icc (-T) T) := by
    refine (integrableOn_const (C := (∫ x : ℝ, |x| ^ 1 ∂μ) + ∫ x : ℝ, |x| ^ 1 ∂gaussianReal 0 1)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((((measurable_charFun.sub measurable_charFun).norm).div continuous_abs.measurable
        ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ _
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [abs_zero, div_zero]
      exact add_nonneg (integral_nonneg fun _ ↦ by positivity)
        (integral_nonneg fun _ ↦ by positivity)
    · rw [div_le_iff₀ (abs_pos.mpr hξ), mul_comm]
      have h1 := norm_charFun_sub_charFunTaylorPoly_le (n := 0) hμ_int1 ξ
      have h2 := norm_charFun_sub_charFunTaylorPoly_le (n := 0) hγ_int1 ξ
      simp only [charFunTaylorPoly_zero_left, probReal_univ, Complex.ofReal_one, zero_add,
        Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h1 h2 ⊢
      have htri := (norm_sub_le (charFun μ ξ - 1) (charFun (gaussianReal 0 1) ξ - 1)).trans
        (add_le_add h1 h2)
      rw [sub_sub_sub_cancel_right] at htri; linarith
  refine ⟨?_, hbase_int⟩
  have hsum_int := hbase_int.add (integrable_finsetSum (Finset.Icc 1 K) fun ν hν ↦
    integrableOn_Icc_norm_petrovFourierTerm_div hd δ U (Finset.mem_Icc.mp hν).1 hT)
  have hp (ν : ℕ) := continuous_petrovFourierTerm d δ U ν
  have hc2 : Continuous (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
      (1 + ∑ ν ∈ Finset.Icc 1 K,
        ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)) := by fun_prop
  refine hsum_int.mono' ((((measurable_charFun.sub hc2.measurable).norm).div
    continuous_abs.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ _
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _)), Pi.add_apply,
    ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ξ)
  rw [charFun_gaussianReal]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
    Complex.ofReal_one, one_mul, zero_sub]
  rw [mul_add, mul_one, Finset.mul_sum, show charFun μ ξ -
      (Complex.exp (-((ξ : ℂ) ^ 2 / 2)) + ∑ ν ∈ Finset.Icc 1 K,
        Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
          (((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)) =
      (charFun μ ξ - Complex.exp (-((ξ : ℂ) ^ 2 / 2))) -
      ∑ ν ∈ Finset.Icc 1 K, Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
        (((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ) by ring]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

/-- Fejér–Parseval convolution inequality bounding the smoothed Edgeworth discrepancy on `[-T, T]`
in terms of the Fourier-side characteristic approximation error. -/
theorem abs_integral_petrov_conv_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (K : ℕ) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    |∫ y : ℝ, (cdf (stdBallSqLaw d δ U) (w - y) - petrovExpansion d δ U K (w - y)) *
        fejerSincKernel T y| ≤
      (2 * Real.pi)⁻¹ *
        ∫ ξ in Set.Icc (-T) T,
          ‖charFun (stdBallSqLaw d δ U) ξ -
            Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
              (1 + ∑ ν ∈ Finset.Icc 1 K,
                ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) *
                  petrovFourierTerm d δ U ν ξ)‖ / |ξ| := by
  let μ := stdBallSqLaw d δ U
  have := isProbabilityMeasure_stdBallSqLaw d hδ U
  obtain ⟨hdiff_int, hbase_int⟩ := integrableOn_Icc_petrovFourier_diff hd hδ U K hT
  have hQ_conv_int (ν : ℕ) (hν : ν ∈ Finset.Icc 1 K) :
      Integrable (fun y : ℝ ↦
        (petrovPoly d δ U ν (w - y) / (d : ℝ) ^ ((ν : ℝ) / 2)) * fejerSincKernel T y) := by
    obtain ⟨hQ_int, _⟩ := integrable_petrovPoly_and_deriv d δ U (Finset.mem_Icc.mp hν).1
    have hQ_sub := (hQ_int.comp_sub_left w).div_const ((d : ℝ) ^ ((ν : ℝ) / 2))
    refine (hQ_sub.norm.const_mul (T / (2 * Real.pi))).mono'
      (hQ_sub.aestronglyMeasurable.mul (continuous_fejerSincKernel T).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerSincKernel_nonneg hT.le y),
      Real.norm_eq_abs, mul_comm (T / (2 * Real.pi))]
    exact mul_le_mul_of_nonneg_left (fejerSincKernel_le_div_two_pi hT.le y) (abs_nonneg _)
  have hsplit_conv :
      ∫ y : ℝ, (cdf μ (w - y) - petrovExpansion d δ U K (w - y)) * fejerSincKernel T y =
        (∫ y : ℝ, (cdf μ (w - y) - cdf (gaussianReal 0 1) (w - y)) * fejerSincKernel T y) -
        ∑ ν ∈ Finset.Icc 1 K,
          (1 / (d : ℝ) ^ ((ν : ℝ) / 2)) *
            ∫ y : ℝ, petrovPoly d δ U ν (w - y) * fejerSincKernel T y := by
    have hpt : (fun y : ℝ ↦ (cdf μ (w - y) - petrovExpansion d δ U K (w - y)) *
        fejerSincKernel T y) = fun y : ℝ ↦
        ((cdf μ (w - y) - cdf (gaussianReal 0 1) (w - y)) * fejerSincKernel T y) -
        ∑ ν ∈ Finset.Icc 1 K,
          (petrovPoly d δ U ν (w - y) / (d : ℝ) ^ ((ν : ℝ) / 2)) * fejerSincKernel T y := by
      ext y; rw [petrovExpansion_def, sub_add_eq_sub_sub, sub_mul, Finset.sum_mul]
    rw [hpt, integral_sub
      ((integrable_cdf_sub_mul_fejerSincKernel μ T w).sub
        (integrable_cdf_sub_mul_fejerSincKernel (gaussianReal 0 1) T w) |>.congr
          (Filter.Eventually.of_forall fun y ↦ (sub_mul _ _ _).symm))
      (integrable_finsetSum _ hQ_conv_int), integral_finsetSum _ hQ_conv_int]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  let base_fn (ξ : ℝ) : ℂ :=
    Complex.exp (-Complex.I * (ξ : ℂ) * (w : ℂ)) *
      ((charFun μ ξ - charFun (gaussianReal 0 1) ξ) / (-Complex.I * (ξ : ℂ))) *
      (1 - (|ξ| / T : ℝ))
  let term_fn (ν : ℕ) (ξ : ℝ) : ℂ :=
    Complex.exp (-Complex.I * (ξ : ℂ) * (w : ℂ)) *
      ((Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
        (((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)) /
        (-Complex.I * (ξ : ℂ))) *
      (1 - (|ξ| / T : ℝ))
  have htent_le {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-T) T) : ‖(1 - (|ξ| / T : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr hξ)))]
    linarith [div_nonneg (abs_nonneg ξ) hT.le]
  have hden_norm (ξ : ℝ) : ‖-Complex.I * (ξ : ℂ)‖ = |ξ| := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbase_f_int : IntegrableOn base_fn (Set.Icc (-T) T) :=
    integrableOn_Icc_cexp_mul_charFun_sub_div hT hbase_int w
  have hterm_f_int (ν : ℕ) (hν : ν ∈ Finset.Icc 1 K) :
      IntegrableOn (term_fn ν) (Set.Icc (-T) T) := by
    have hp := continuous_petrovFourierTerm d δ U ν
    have hmeas : AEStronglyMeasurable (term_fn ν) (volume.restrict (Set.Icc (-T) T)) := by
      dsimp only [term_fn]
      exact ((((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
          (measurable_const.mul hp.measurable)).div (by fun_prop))).mul
        (by fun_prop)).aestronglyMeasurable)
    refine (integrableOn_Icc_norm_petrovFourierTerm_div hd δ U
      (Finset.mem_Icc.mp hν).1 hT).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    dsimp only [term_fn]
    rw [norm_mul, norm_mul, show -Complex.I * (ξ : ℂ) * (w : ℂ) =
      ((-(ξ * w) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, hden_norm]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (abs_nonneg _)) (htent_le hξ)
  have hofReal :
      ((∫ y : ℝ, (cdf μ (w - y) - petrovExpansion d δ U K (w - y)) *
          fejerSincKernel T y : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ ξ in Set.Icc (-T) T, (base_fn ξ - ∑ ν ∈ Finset.Icc 1 K, term_fn ν ξ) := by
    rw [hsplit_conv, Complex.ofReal_sub,
      ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel μ (gaussianReal 0 1) hT hbase_int w,
      Complex.ofReal_sum]
    have hsum_eq : ∑ ν ∈ Finset.Icc 1 K,
        (((1 / (d : ℝ) ^ ((ν : ℝ) / 2)) *
          ∫ y : ℝ, petrovPoly d δ U ν (w - y) * fejerSincKernel T y : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ ξ in Set.Icc (-T) T, ∑ ν ∈ Finset.Icc 1 K, term_fn ν ξ := by
      rw [integral_finsetSum _ hterm_f_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [Complex.ofReal_mul,
        ofReal_integral_petrovPoly_mul_fejerSincKernel d δ U (Finset.mem_Icc.mp hν).1 hT w,
        ← mul_assoc, mul_comm _ (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp [term_fn]; ring)
    rw [hsum_eq, ← mul_sub, ← integral_sub hbase_f_int (integrable_finsetSum _ hterm_f_int)]
  have hnorm := congrArg Norm.norm hofReal
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
    (inv_nonneg.mpr Real.two_pi_pos.le)
  refine setIntegral_mono_on (hbase_f_int.sub (integrable_finsetSum _ hterm_f_int)).norm hdiff_int
    measurableSet_Icc fun ξ hξ ↦ ?_
  have hgau : charFun (gaussianReal 0 1) ξ = Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
    rw [charFun_gaussianReal]; simp
  rw [show base_fn ξ - ∑ ν ∈ Finset.Icc 1 K, term_fn ν ξ =
      Complex.exp (-Complex.I * (ξ : ℂ) * (w : ℂ)) *
        ((charFun μ ξ - Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
          (1 + ∑ ν ∈ Finset.Icc 1 K,
            ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)) /
          (-Complex.I * (ξ : ℂ))) *
        (1 - (|ξ| / T : ℝ)) by
    dsimp only [base_fn, term_fn]
    rw [hgau, mul_add, mul_one, Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div]; ring]
  rw [norm_mul, norm_mul, show -Complex.I * (ξ : ℂ) * (w : ℂ) =
      ((-(ξ * w) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (abs_nonneg _)) (htent_le hξ)

end Papers.arxiv_2208_11542
