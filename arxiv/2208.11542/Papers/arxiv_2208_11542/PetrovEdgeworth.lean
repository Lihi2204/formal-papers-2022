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

public import Papers.arxiv_2208_11542.BallCubeMoments
public import Papers.arxiv_2208_11542.Defs
public import Papers.arxiv_2208_11542.PetrovCramer
public import Papers.arxiv_2208_11542.PetrovCumulantPoly
public import Papers.arxiv_2208_11542.PetrovSeries
public import Papers.arxiv_2208_11542.PetrovSmoothing

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Moments.Basic

/-!
# Petrov–Edgeworth Asymptotic Expansion and First-Order Ball–Cube Rates

This module completes the three-zone Fourier proof of Petrov's uniform Edgeworth asymptotic
expansion for the standardized squared Euclidean distance
`(ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U` under `X ~ deltaCubeMeasure d δ` (`0 < δ`),
derives the uniform `O(d^{-1})` error rate of the one-term Petrov ball–cube intersection
approximation across `U ∈ EuclideanSpace.unitCube d` and `0 ≤ r`, and proves the matching
`Ω(d^{-1 / 2})` normal CLT lower bound along `constVec d a` (`a : ℝ`) in Section 5 of Noonan
and Zhigljavsky, *Improving exploration strategies in large dimensions and rate of convergence of
global random search algorithms*, `arXiv:2208.11542v1`, under standard Lean axioms.

## Main declarations

* `exists_petrovExpansion_uniform_bound`, `exists_petrovExpansion_unitCube_bound`,
  `tendsto_petrovExpansion_asymptotic_zero`: uniform `O(d^{-(K + 1) / 2})` and `o(d^{-K / 2})`
  Edgeworth expansion rates at arbitrary truncation order `K : ℕ`.
* `exists_firstOrderPetrov_ballCubeProb_unitCube_bound`: uniform `O(d^{-1})` accuracy of the
  one-term Petrov ball–cube approximation across `U ∈ EuclideanSpace.unitCube d` and `0 ≤ r`.
* `exists_normalBallCubeApprox_lower_bound_constVec`: matching `Ω(d^{-1 / 2})` normal CLT lower
  bound along `constVec d a` (`a : ℝ`).

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1208–1284): `\label{petrov_approx}` (lines 1211–1237).
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal

/-! ### 1. Three-zone Fourier estimate and general `K`-th order Petrov–Edgeworth bound -/

private lemma exists_zone1_charFun_sub_prod_cexp_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ D₁ : ℕ, 1 ≤ D₁ ∧ ∃ C_z1 : ℝ, 0 ≤ C_z1 ∧
      ∀ d : ℕ, D₁ ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
        (∀ j : Fin d, |U j - 1 / 2| ≤ M) →
        ∀ ξ : ℝ, |ξ| ≤ (d : ℝ) ^ (1 / 6 : ℝ) →
          ‖charFun (stdBallSqLaw d δ U) ξ -
              Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
                ∏ ℓ : Fin K, Complex.exp (petrovExpArg d δ U ℓ.1 ξ)‖ ≤
            C_z1 * |ξ| * Real.exp (-(ξ ^ 2 / 16)) /
              (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : (1 / 2 - δ / 2 : ℝ) < 1 / 2 + δ / 2)
  obtain ⟨τ₀, hτ₀_pos, hτ₀_cf⟩ := exists_tau0_charFun_coordCentered_le hδ hM
  choose B_κ hBκ_nn hBκ using fun r : ℕ ↦ exists_coordCumulant_uniform_bound hδ hM r
  let B_W : ℝ := (16 / δ ^ 2) * (δ * M + δ ^ 2 / 6)
  let B₀ : ℝ := B_W + ∑ r ∈ Finset.Icc 1 (K + 2), (16 / δ ^ 2) ^ r * B_κ r
  have hB₀ : 0 ≤ B₀ := add_nonneg (by positivity)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hBκ_nn r))
  obtain ⟨C_tay, hCtay_nn, hCtay⟩ :=
    exists_norm_charFun_sub_cexp_cumulantExpPoly_le (K + 2) hB₀
  let c_var_hi : ℝ := (δ ^ 2 / 3) * (M ^ 2 + δ ^ 2 / 60)
  have hc_var_hi_pos : 0 < c_var_hi := by dsimp [c_var_hi]; positivity
  let v_max : ℝ := (16 / δ ^ 2) ^ 2 * c_var_hi
  let v_min : ℝ := (δ ^ 4 / 180) / c_var_hi
  have hv_min_pos : 0 < v_min := by dsimp [v_min]; positivity
  let s_max : ℝ := min 1 (min (τ₀ * (δ ^ 2 / 16)) (v_min / (4 * ((K : ℝ) * B₀ + 1))))
  have hs_max_pos : 0 < s_max :=
    lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let D₁ : ℕ := max 1 (max (Nat.ceil (2 * v_max)) (Nat.ceil ((1 / s_max) ^ 3)))
  refine ⟨D₁, le_max_left _ _,
    C_tay * max 1 (((K + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (K + 2)),
    by positivity, fun d hdD₁ U hU ξ hξ ↦ ?_⟩
  have hd : 1 ≤ d := (le_max_left _ _).trans hdD₁
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_vmax : 2 * v_max ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hdD₁))
  have hd_smax : (1 / s_max) ^ 3 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hdD₁))
  let s : ℝ := ξ / √(d : ℝ)
  have hs_le_smax : |s| ≤ s_max := by
    have hd13 : 1 / s_max ≤ (d : ℝ) ^ (1 / 3 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hd_smax (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
      rwa [h3, Real.rpow_one] at hp
    have hs_rpow : |s| ≤ ((d : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
      dsimp [s]
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hd_pos)]
      refine (div_le_div_of_nonneg_right hξ (Real.sqrt_pos.mpr hd_pos).le).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hd_pos, ← Real.rpow_neg hd_pos.le]
      congr 1; norm_num
    exact hs_rpow.trans ((inv_anti₀ (one_div_pos.mpr hs_max_pos) hd13).trans_eq
      (by rw [one_div, inv_inv]))
  have hs1 : |s| ≤ 1 := hs_le_smax.trans (min_le_left _ _)
  have hs_tau : |ξ / ballSqStd d δ U| ≤ τ₀ := by
    rw [abs_div, abs_of_pos (ballSqStd_pos hd hδ U)]
    have hstd_ge := ballSqStd_ge_sqrt_mul hd hδ U
    refine (div_le_div_of_nonneg_left (abs_nonneg ξ) (by positivity) hstd_ge).trans ?_
    rw [← div_div, show |ξ| / √(d : ℝ) = |s| by
      dsimp [s]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hd_pos)],
      div_le_iff₀ (by positivity)]
    exact hs_le_smax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_KB : (K : ℝ) * B₀ * |s| ≤ v_min / 4 := by
    have hlt := hs_le_smax.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 4 * ((K : ℝ) * B₀ + 1) := by positivity
    have hm := (le_div_iff₀ hpos).mp hlt
    nlinarith [abs_nonneg s]
  have hscale_le : √(d : ℝ) / ballSqStd d δ U ≤ 16 / δ ^ 2 := by
    rw [div_le_iff₀ (ballSqStd_pos hd hδ U)]
    exact (le_of_eq (by field_simp [hδ.ne'])).trans
      (mul_le_mul_of_nonneg_left (ballSqStd_ge_sqrt_mul hd hδ U) (by positivity))
  have hscale_nn : 0 ≤ √(d : ℝ) / ballSqStd d δ U :=
    div_nonneg (Real.sqrt_nonneg _) (ballSqStd_pos hd hδ U).le
  have hcvar_le (j : Fin d) : coordVar δ (U j) ≤ c_var_hi := by
    rw [coordVar_eq hδ (U j)]; dsimp [c_var_hi]
    have hsq : (U j - 1 / 2) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (U j - 1 / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hU j) 2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcvar_ge (j : Fin d) : δ ^ 4 / 180 ≤ coordVar δ (U j) := by
    rw [coordVar_eq hδ (U j)]; nlinarith [sq_nonneg (U j - 1 / 2), pow_pos hδ 2]
  have hbvar_le : ballSqVar d δ U ≤ (d : ℝ) * c_var_hi := by
    rw [ballSqVar_eq_sum d hδ U]
    exact (Finset.sum_le_sum fun j _ ↦ hcvar_le j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  let v (j : Fin d) : ℝ := (√(d : ℝ) / ballSqStd d δ U) ^ 2 * coordVar δ (U j)
  have hv_sum : ∑ j : Fin d, v j = d := by
    dsimp [v]
    rw [← Finset.mul_sum, ← ballSqVar_eq_sum d hδ U, div_pow, Real.sq_sqrt hd_pos.le, ballSqStd_sq]
    exact div_mul_cancel₀ (d : ℝ) (ballSqVar_pos hd hδ U).ne'
  have hv_le (j : Fin d) : v j ≤ v_max :=
    mul_le_mul (pow_le_pow_left₀ hscale_nn hscale_le 2) (hcvar_le j)
      (coordVar_pos hδ (U j)).le (by positivity)
  have hv_ge (j : Fin d) : v_min ≤ v j := by
    dsimp [v, v_min]
    rw [div_pow, Real.sq_sqrt hd_pos.le, ballSqStd_sq, div_mul_eq_mul_div]
    refine (le_div_iff₀ (ballSqVar_pos hd hδ U)).mpr ?_
    have h1 : (δ ^ 4 / 180) / c_var_hi * ballSqVar d δ U ≤ (d : ℝ) * (δ ^ 4 / 180) :=
      (mul_le_mul_of_nonneg_left hbvar_le
        (div_nonneg (by positivity : 0 ≤ δ ^ 4 / 180) hc_var_hi_pos.le)).trans_eq
        (by field_simp [hc_var_hi_pos.ne'])
    exact h1.trans (mul_le_mul_of_nonneg_left (hcvar_ge j) hd_pos.le)
  have hsub_int (j : Fin d) :
      0 ∈ interior (integrableExpSet (fun z ↦ coordSqDist (U j) z - coordMean δ (U j))
        (coordUniformMeasure δ)) := by
    simpa only [sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const
      (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) (-coordMean δ (U j))
  have hW_int (j : Fin d) :
      0 ∈ interior (integrableExpSet (stdCoordRV d δ U j) (coordUniformMeasure δ)) := by
    rw [funext (stdCoordRV_def d δ U j)]
    exact zero_mem_interior_integrableExpSet_const_mul (hsub_int j) _
  have hκ1 (j : Fin d) : cumulant (stdCoordRV d δ U j) 1 (coordUniformMeasure δ) = 0 := by
    rw [cumulant_one_eq_integral (hW_int j)]
    simp_rw [stdCoordRV_def]
    rw [integral_const_mul, integral_sub ((integrable_pow_of_zero_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← coordMean_def, sub_self, mul_zero]
  have hκ_ge2 (j : Fin d) {m : ℕ} (hm : 2 ≤ m) :
      cumulant (stdCoordRV d δ U j) m (coordUniformMeasure δ) =
        (√(d : ℝ) / ballSqStd d δ U) ^ m * coordCumulant δ (U j) m := by
    rw [funext (stdCoordRV_def d δ U j), cumulant_const_mul (hsub_int j) _ m,
      cumulant_sub_const_of_two_le (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) _ hm,
      coordCumulant_def]
  have hW_meas (j : Fin d) : Measurable (stdCoordRV d δ U j) := by
    rw [funext (stdCoordRV_def d δ U j)]
    exact ((measurable_coordSqDist (U j)).sub measurable_const).const_mul _
  have hW_ae (j : Fin d) : ∀ᵐ z ∂coordUniformMeasure δ, |stdCoordRV d δ U j z| ≤ B₀ := by
    filter_upwards [ae_abs_coordSqDist_sub_coordMean_le hδ (U j)] with z hz
    rw [stdCoordRV_def, abs_mul, abs_of_nonneg hscale_nn]
    have hbw : (√(d : ℝ) / ballSqStd d δ U) * |coordSqDist (U j) z - coordMean δ (U j)| ≤ B_W :=
      mul_le_mul hscale_le (hz.trans (by nlinarith [hδ, hU j])) (abs_nonneg _) (by positivity)
    exact hbw.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hBκ_nn r)))
  have hW_κ_le (j : Fin d) : ∀ r ∈ Finset.Icc 1 (K + 2),
      |cumulant (stdCoordRV d δ U j) r (coordUniformMeasure δ)| ≤ B₀ := fun r hr ↦ by
    rcases eq_or_ne r 1 with rfl | hr1
    · rw [hκ1 j, abs_zero]; exact hB₀
    · have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [hκ_ge2 j hr2, abs_mul, abs_of_nonneg (pow_nonneg hscale_nn r)]
      have hterm : (√(d : ℝ) / ballSqStd d δ U) ^ r * |coordCumulant δ (U j) r| ≤
          (16 / δ ^ 2) ^ r * B_κ r :=
        mul_le_mul (pow_le_pow_left₀ hscale_nn hscale_le r) (hBκ r (U j) (hU j))
          (abs_nonneg _) (by positivity)
      exact hterm.trans ((Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (by positivity) (hBκ_nn m)) hr).trans
        (le_add_of_nonneg_left (by dsimp [B_W]; positivity)))
  let a_cf (j : Fin d) : ℂ := charFun ((coordUniformMeasure δ).map (stdCoordRV d δ U j)) s
  let b_exp (j : Fin d) : ℂ :=
    Complex.exp (cumulantExpPoly (K + 2)
      (fun r ↦ cumulant (stdCoordRV d δ U j) r (coordUniformMeasure δ)) s)
  let M_env (j : Fin d) : ℝ := Real.exp (-(v j / 4) * s ^ 2)
  have ha_le (j : Fin d) (_ : j ∈ Finset.univ) : ‖a_cf j‖ ≤ M_env j := by
    dsimp [a_cf, s, M_env]
    rw [charFun_stdCoordRV_eq hd δ U j ξ]
    refine (hτ₀_cf (U j) (hU j) (ξ / ballSqStd d δ U) hs_tau).trans_eq ?_
    congr 1; dsimp [v]
    have hsq_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hσ_ne : ballSqStd d δ U ≠ 0 := (ballSqStd_pos hd hδ U).ne'
    field_simp [hsq_ne, hσ_ne]
  have hb_le (j : Fin d) (_ : j ∈ Finset.univ) : ‖b_exp j‖ ≤ M_env j := by
    dsimp [b_exp, M_env]
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    rw [cumulantExpPoly_def]
    have hIcc : Finset.Icc 1 (K + 2) = insert 1 (insert 2 (Finset.Icc 3 (K + 2))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      hκ1 j, zero_div, Complex.ofReal_zero, zero_mul, zero_add,
      hκ_ge2 j le_rfl, coordCumulant_two_eq hδ, Nat.factorial_two]
    have hm2_re : ((((√(d : ℝ) / ballSqStd d δ U) ^ 2 * coordVar δ (U j) /
        ((2 : ℕ) : ℝ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ 2).re = -(v j / 2) * s ^ 2 := by
      dsimp [v]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
      have : ((((√(d : ℝ) / ballSqStd d δ U) ^ 2 * coordVar δ (U j) / 2 : ℝ) : ℂ) *
          (-1 * ((s ^ 2 : ℝ) : ℂ))) = (((-(v j / 2) * s ^ 2 : ℝ)) : ℂ) := by
        dsimp [v]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, hm2_re]
    have htail : (∑ x ∈ Finset.Icc 3 (K + 2),
        ((cumulant (stdCoordRV d δ U j) x (coordUniformMeasure δ) /
          (x.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ x).re ≤
        (K : ℝ) * B₀ * |s| * s ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      refine (Finset.sum_le_sum fun m hm ↦ (?_: _ ≤ B₀ * |s| ^ 3)).trans_eq ?_
      · have hm_mem : m ∈ Finset.Icc 1 (K + 2) := Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
          norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |cumulant (stdCoordRV d δ U j) m (coordUniformMeasure δ)| /
            (m.factorial : ℝ) ≤ B₀ :=
          (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr m.factorial_pos)).trans
            (hW_κ_le j m hm_mem)
        have h2 : |s| ^ m ≤ |s| ^ 3 :=
          pow_le_pow_of_le_one (abs_nonneg s) hs1 (Finset.mem_Icc.mp hm).1
        exact mul_le_mul h1 h2 (by positivity) hB₀
      · rw [Finset.sum_const, Nat.card_Icc, show K + 2 + 1 - 3 = K by omega, nsmul_eq_mul,
          show |s| ^ 3 = |s| * s ^ 2 by rw [pow_succ', sq_abs]]
        ring
    have hvj : v_min ≤ v j := hv_ge j
    have hkb : (K : ℝ) * B₀ * |s| * s ^ 2 ≤ (v_min / 4) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hs_KB (sq_nonneg s)
    nlinarith [sq_nonneg s]
  have hprod_lhs : charFun (stdBallSqLaw d δ U) ξ = ∏ j : Fin d, a_cf j := by
    rw [charFun_stdBallSqLaw_eq_prod d hδ U ξ]
    exact Finset.prod_congr rfl fun j _ ↦ (charFun_stdCoordRV_eq hd δ U j ξ).symm
  have hprod_rhs : ∏ j : Fin d, b_exp j =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
        ∏ ℓ : Fin K, Complex.exp (petrovExpArg d δ U ℓ.1 ξ) := by
    dsimp [b_exp, s]
    rw [← Complex.exp_sum, sum_cumulantExpPoly_stdCoordRV hd hδ U K ξ, Complex.exp_add,
      Complex.exp_sum]
  rw [hprod_lhs, ← hprod_rhs]
  refine (norm_prod_sub_prod_le_sum_erase Finset.univ ha_le hb_le).trans ?_
  have hterm_le (j : Fin d) :
      (∏ i ∈ Finset.univ.erase j, M_env i) * ‖a_cf j - b_exp j‖ ≤
        Real.exp (-(ξ ^ 2 / 8)) * (C_tay * |s| ^ (K + 3)) := by
    have herase : ∏ i ∈ Finset.univ.erase j, M_env i ≤ Real.exp (-(ξ ^ 2 / 8)) := by
      dsimp [M_env]; rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      rw [← Finset.sum_mul]
      have hsum_er : ∑ i ∈ Finset.univ.erase j, -(v i / 4) = -((d - v j) / 4) := by
        have hadd := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)
        rw [hv_sum] at hadd
        have hsum_neg : ∑ i ∈ Finset.univ.erase j, -(v i / 4) =
            -(∑ i ∈ Finset.univ.erase j, v i) / 4 := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
        rw [hsum_neg]; linarith
      rw [hsum_er]
      have hd_sub : (d : ℝ) / 2 ≤ (d : ℝ) - v j := by linarith [hv_le j]
      have hs_sq : s ^ 2 = ξ ^ 2 / d := by
        dsimp [s]; rw [div_pow, Real.sq_sqrt hd_pos.le]
      rw [hs_sq]
      have hdiv : ((d : ℝ) / 2 / 4) * (ξ ^ 2 / d) ≤ ((d - v j) / 4) * (ξ ^ 2 / d) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd_sub (by norm_num))
          (by positivity)
      have heq : ((d : ℝ) / 2 / 4) * (ξ ^ 2 / d) = ξ ^ 2 / 8 := by field_simp [hd_pos.ne']; ring
      linarith
    exact mul_le_mul herase (hCtay (hW_meas j) (hW_int j) (hW_ae j) (hW_κ_le j) s hs1)
      (norm_nonneg _) (Real.exp_nonneg _)
  refine ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])).trans ?_
  have hd_cancel : (d : ℝ) * |s| ^ (K + 3) =
      |ξ| ^ (K + 3) / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
    dsimp [s]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hd_pos), div_pow]
    have hsq_pow : (√(d : ℝ)) ^ (K + 3) = (d : ℝ) * (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_one_add' hd_pos.le (by positivity)]
      congr 1; push_cast; ring
    rw [hsq_pow]
    field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos (((K + 1 : ℕ) : ℝ) / 2)).ne']
  have hxi_exp : |ξ| ^ (K + 3) * Real.exp (-(ξ ^ 2 / 8)) ≤
      max 1 (((K + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (K + 2)) *
        |ξ| * Real.exp (-(ξ ^ 2 / 16)) := by
    rw [show -(ξ ^ 2 / 8) = -(1 / 16 : ℝ) * ξ ^ 2 + -(ξ ^ 2 / 16) by ring, Real.exp_add,
      show K + 3 = 1 + (K + 2) by omega, pow_add, pow_one,
      show (|ξ| * |ξ| ^ (K + 2)) *
          (Real.exp (-(1 / 16 : ℝ) * ξ ^ 2) * Real.exp (-(ξ ^ 2 / 16))) =
        (|ξ| ^ (K + 2) * Real.exp (-(1 / 16 : ℝ) * ξ ^ 2)) *
          |ξ| * Real.exp (-(ξ ^ 2 / 16)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (abs_pow_mul_exp_neg_le (K + 2) (by norm_num) ξ) (abs_nonneg ξ))
      (Real.exp_nonneg _)
  calc (d : ℝ) * (Real.exp (-(ξ ^ 2 / 8)) * (C_tay * |s| ^ (K + 3)))
      = C_tay * ((d : ℝ) * |s| ^ (K + 3)) * Real.exp (-(ξ ^ 2 / 8)) := by ring
    _ = C_tay * (|ξ| ^ (K + 3) * Real.exp (-(ξ ^ 2 / 8))) /
          (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by rw [hd_cancel]; ring
    _ ≤ C_tay * (max 1 (((K + 2).factorial : ℝ) / (1 / 16 : ℝ) ^ (K + 2)) *
          |ξ| * Real.exp (-(ξ ^ 2 / 16))) / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxi_exp hCtay_nn) (by positivity)
    _ = _ := by ring

private lemma exists_petrovFourier_gaussian_bound (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, |U j - 1 / 2| ≤ M) → ∀ ξ : ℝ,
        ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
            (1 + ∑ ν ∈ Finset.Icc 1 K,
              ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ ≤
          C_P * Real.exp (-(ξ ^ 2 / 4)) := by
  choose C_lam hC_lam_nn hC_lam using fun m : ℕ ↦ exists_petrovStdCumulant_uniform_bound hδ hM m
  let term_bnd (ν : ℕ) : ℝ :=
    ∑ k ∈ petrovPartitionSet ν,
      (∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
        (C_lam (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m) *
      max 1 (((∑ m : Fin ν, (m.1 + 3) * k m).factorial : ℝ) /
        (1 / 4 : ℝ) ^ (∑ m : Fin ν, (m.1 + 3) * k m))
  have htb_nn (ν : ℕ) : 0 ≤ term_bnd ν := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Finset.prod_nonneg fun m _ ↦
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hC_lam_nn _) (by positivity)) _))
      (by positivity)
  refine ⟨1 + ∑ ν ∈ Finset.Icc 1 K, term_bnd ν,
    add_nonneg zero_le_one (Finset.sum_nonneg fun ν _ ↦ htb_nn ν), fun d hd U hU ξ ↦ ?_⟩
  rw [norm_mul, norm_cexp_neg_sq_div_two,
    show -(ξ ^ 2 / 2) = -(1 / 4 : ℝ) * ξ ^ 2 + -(ξ ^ 2 / 4) by ring, Real.exp_add, add_mul,
    one_mul, Finset.sum_mul]
  refine ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_)
  rw [norm_one, mul_add, mul_one]
  refine add_le_add
    (mul_le_of_le_one_left (Real.exp_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ]))) ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have hd1 : 1 / (d : ℝ) ^ ((ν : ℝ) / 2) ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by positivity)) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), petrovFourierTerm_def]
  have hp_le : ‖∑ k ∈ petrovPartitionSet ν, ∏ m : Fin ν,
        (1 / ((k m).factorial : ℝ) : ℂ) *
          ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
            (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m‖ *
        Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) ≤ term_bnd ν := by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_prod]
    have hprod_le : (∏ m : Fin ν, ‖(1 / ((k m).factorial : ℝ) : ℂ) *
          ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
            (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m‖) ≤
        (∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
          (C_lam (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m) *
        |ξ| ^ (∑ m : Fin ν, (m.1 + 3) * k m) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      gcongr with m _
      simp only [norm_mul, norm_div, norm_pow, norm_one, Complex.norm_real,
        Complex.norm_I, Real.norm_eq_abs, Nat.abs_cast, mul_pow, ← pow_mul, one_pow, mul_one,
        ← mul_assoc]
      have := hC_lam_nn (m.1 + 3)
      gcongr
      exact hC_lam (m.1 + 3) d hd U hU
    refine (mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_pow_mul_exp_neg_le _ (by norm_num) ξ)
      (Finset.prod_nonneg fun m _ ↦
        mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hC_lam_nn _) (by positivity)) _))
  calc Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * Real.exp (-(ξ ^ 2 / 4)) *
          (1 / (d : ℝ) ^ ((ν : ℝ) / 2) * _)
      ≤ Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * Real.exp (-(ξ ^ 2 / 4)) * (1 * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _)) (by positivity)
    _ = (_ * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) * Real.exp (-(ξ ^ 2 / 4)) := by ring
    _ ≤ term_bnd ν * Real.exp (-(ξ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right hp_le (Real.exp_nonneg _)

/-- **Uniform `K`-th order Petrov–Edgeworth expansion bound**: for every truncation order `K : ℕ`,
sampling width `0 < δ`, and coordinate radius `0 ≤ M`, the standardized squared-distance
distribution approaches `petrovExpansion d δ U K` at uniform rate `O(d^{-(K + 1) / 2})`. -/
theorem exists_petrovExpansion_uniform_bound (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, |U j - 1 / 2| ≤ M) → ∀ t : ℝ,
        |(deltaCubeMeasure d δ).real
            {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤ t} -
          petrovExpansion d δ U K t| ≤
          C / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨η₀, M_lip, hη₀_nn, hM_lip_nn, hlip_bnd⟩ :=
    exists_petrovExpansion_lipschitz_and_bound K hδ hM
  obtain ⟨D₁, hD₁_ge1, C_z1, hCz1_nn, hCz1⟩ :=
    exists_zone1_charFun_sub_prod_cexp_le K hδ hM
  obtain ⟨C_exp, hCexp_nn, hCexp⟩ :=
    exists_norm_prod_cexp_sub_petrovFourier_le K hδ hM
  obtain ⟨τ₀, hτ₀_pos, hτ₀_cf⟩ :=
    exists_tau0_charFun_coordCentered_le hδ hM
  obtain ⟨q, ⟨hq_pos, hq_lt1⟩, hq_cramer⟩ :=
    exists_cramer_bound_coordSqDist hδ hM hτ₀_pos
  obtain ⟨C_P, hCP_nn, hCP⟩ :=
    exists_petrovFourier_gaussian_bound K hδ hM
  let α : ℝ := -Real.log q
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
  let N₃ : ℕ := 3 * (K + 1)
  let C_out_exp : ℝ := 2 * (1 + C_P) * ((N₃.factorial : ℝ) * (4 : ℝ) ^ N₃)
  let C_out_q : ℝ := 2 * ((K + 1).factorial : ℝ) / α ^ (K + 1)
  let C_int : ℝ := (C_z1 + C_exp) * √(Real.pi / (1 / 16 : ℝ)) + C_out_exp + C_out_q
  let C_big : ℝ := 2 * ((2 * Real.pi)⁻¹ * C_int) + 24 * M_lip / Real.pi
  let C_small : ℝ := η₀ * (D₁ : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2)
  refine ⟨max 1 (max C_big C_small), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun d hd U hU t ↦ ?_⟩
  rw [← cdf_stdBallSqLaw_eq d hδ U t]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let T : ℝ := (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hd_pos _
  obtain ⟨hbnd_d, hlip_d⟩ := hlip_bnd d hd U hU
  rcases lt_or_ge d D₁ with hd_lt | hd_ge
  · have hT_le : T ≤ (D₁ : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow hd_pos.le (Nat.cast_le.mpr hd_lt.le) (by positivity)
    refine (hbnd_d t).trans ((?_: η₀ ≤ C_small / T).trans
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hT_pos.le))
    rw [le_div_iff₀ hT_pos]
    exact mul_le_mul_of_nonneg_left hT_le hη₀_nn
  · have hμ_prob := isProbabilityMeasure_stdBallSqLaw d hδ U
    let R₁ : ℝ := (d : ℝ) ^ (1 / 6 : ℝ)
    have hR₁_ge1 : 1 ≤ R₁ := Real.one_le_rpow hd1 (by norm_num)
    have hR₁_le_T : R₁ ≤ T := Real.rpow_le_rpow_of_exponent_le hd1 (by
      have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
      linarith)
    let f (ξ : ℝ) : ℝ :=
      ‖charFun (stdBallSqLaw d δ U) ξ -
        Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
          (1 + ∑ ν ∈ Finset.Icc 1 K,
            ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ / |ξ|
    have hf_int : IntegrableOn f (Set.Icc (-T) T) :=
      (integrableOn_Icc_petrovFourier_diff hd hδ U K hT_pos).1
    have hsub_Icc : Set.Icc (-R₁) R₁ ⊆ Set.Icc (-T) T :=
      Set.Icc_subset_Icc (neg_le_neg hR₁_le_T) hR₁_le_T
    let S_out : Set ℝ := Set.Icc (-T) T \ Set.Icc (-R₁) R₁
    have hmeas_out : MeasurableSet S_out := measurableSet_Icc.diff measurableSet_Icc
    have hsplit_int : ∫ ξ in Set.Icc (-T) T, f ξ =
        (∫ ξ in Set.Icc (-R₁) R₁, f ξ) + ∫ ξ in S_out, f ξ := by
      rw [← Set.union_sdiff_cancel hsub_Icc]
      exact setIntegral_union disjoint_sdiff_self_right hmeas_out
        (hf_int.mono_set hsub_Icc) (hf_int.mono_set Set.sdiff_subset)
    have hz1_int : ∫ ξ in Set.Icc (-R₁) R₁, f ξ ≤
        (C_z1 + C_exp) * √(Real.pi / (1 / 16 : ℝ)) / T := by
      let g (ξ : ℝ) : ℝ := ((C_z1 + C_exp) / T) * Real.exp (-(1 / 16 : ℝ) * ξ ^ 2)
      have hg_int : Integrable g := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
      have hpt : ∀ ξ ∈ Set.Icc (-R₁) R₁, f ξ ≤ g ξ := fun ξ hξ ↦ by
        rcases eq_or_ne ξ 0 with rfl | hξ0
        · dsimp [f, g]; simp only [abs_zero, div_zero]; positivity
        · have hξ_abs : |ξ| ≤ R₁ := abs_le.mpr hξ
          have h1 := hCz1 d hd_ge U hU ξ hξ_abs
          have h2 := (hCexp d hd U hU ξ hξ_abs).trans
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr
                  (by nlinarith [sq_nonneg ξ] : -(ξ ^ 2 / 4) ≤ -(ξ ^ 2 / 16)))
                (by positivity)) hT_pos.le)
          have htri : ‖charFun (stdBallSqLaw d δ U) ξ -
              Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
                (1 + ∑ ν ∈ Finset.Icc 1 K,
                  ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ ≤
              (C_z1 + C_exp) * |ξ| * Real.exp (-(ξ ^ 2 / 16)) / T := by
            refine (norm_sub_le_norm_sub_add_norm_sub _
              (Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
                ∏ ℓ : Fin K, Complex.exp (petrovExpArg d δ U ℓ.1 ξ)) _).trans ?_
            exact (add_le_add h1 h2).trans_eq (by dsimp [T]; ring)
          dsimp [f, g]
          rw [div_le_iff₀ (abs_pos.mpr hξ0)]
          exact htri.trans_eq (by ring)
      refine ((setIntegral_mono_on (hf_int.mono_set hsub_Icc) hg_int.integrableOn
        measurableSet_Icc hpt).trans
        (setIntegral_le_integral hg_int
          (Filter.Eventually.of_forall fun _ ↦ by dsimp [g]; positivity))).trans_eq ?_
      dsimp [g]; rw [integral_const_mul, integral_gaussian, div_mul_eq_mul_div]
    have hout_int : ∫ ξ in S_out, f ξ ≤ (C_out_exp + C_out_q) / T := by
      let M_out : ℝ := (1 + C_P) * Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ) / 4)) + q ^ d
      have hM_out_nn : 0 ≤ M_out := by dsimp [M_out]; positivity
      have hpt_out : ∀ ξ ∈ S_out, f ξ ≤ M_out := fun ξ hξ ↦ by
        have hξ_gt : R₁ < |ξ| := not_le.mp (fun hle ↦ hξ.2 (abs_le.mp hle))
        have hξ_ge1 : 1 ≤ |ξ| := hR₁_ge1.trans hξ_gt.le
        have hsq_ge : (d : ℝ) ^ (1 / 3 : ℝ) ≤ ξ ^ 2 := by
          rw [← sq_abs ξ]
          refine (pow_le_pow_left₀ (by positivity) hξ_gt.le 2).trans_eq' ?_
          dsimp [R₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num
        have hcf_le : ‖charFun (stdBallSqLaw d δ U) ξ‖ ≤
            Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ) / 4)) + q ^ d := by
          rw [charFun_stdBallSqLaw_eq_prod d hδ U ξ, norm_prod]
          rcases le_or_gt |ξ / ballSqStd d δ U| τ₀ with hle_τ | hgt_τ
          · have hprod_exp : (∏ j : Fin d,
                ‖charFun ((coordUniformMeasure δ).map fun z ↦
                  coordSqDist (U j) z - coordMean δ (U j)) (ξ / ballSqStd d δ U)‖) ≤
                Real.exp (-(ξ ^ 2 / 4)) := by
              have hp1 : (∏ j : Fin d,
                  ‖charFun ((coordUniformMeasure δ).map fun z ↦
                    coordSqDist (U j) z - coordMean δ (U j)) (ξ / ballSqStd d δ U)‖) ≤
                  ∏ j : Fin d,
                    Real.exp (-((ξ / ballSqStd d δ U) ^ 2 * coordVar δ (U j) / 4)) := by
                gcongr with j _
                exact hτ₀_cf (U j) (hU j) _ hle_τ
              refine hp1.trans_eq ?_
              rw [← Real.exp_sum]; congr 1
              rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
                ← ballSqVar_eq_sum d hδ U, div_pow, ballSqStd_sq,
                div_mul_cancel₀ _ (ballSqVar_pos hd hδ U).ne']
            exact (hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))).trans
              (le_add_of_nonneg_right (by positivity))
          · have hprod_q : (∏ j : Fin d,
                ‖charFun ((coordUniformMeasure δ).map fun z ↦
                  coordSqDist (U j) z - coordMean δ (U j)) (ξ / ballSqStd d δ U)‖) ≤ q ^ d := by
              have hpq : (∏ j : Fin d,
                  ‖charFun ((coordUniformMeasure δ).map fun z ↦
                    coordSqDist (U j) z - coordMean δ (U j)) (ξ / ballSqStd d δ U)‖) ≤
                  ∏ _j : Fin d, q := by
                gcongr with j _
                exact hq_cramer (U j) (hU j) _ hgt_τ.le
              exact hpq.trans_eq (by rw [Finset.prod_const, Finset.card_fin])
            exact hprod_q.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
        have hP_le : ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
            (1 + ∑ ν ∈ Finset.Icc 1 K,
              ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ ≤
            C_P * Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ) / 4)) :=
          (hCP d hd U hU ξ).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCP_nn)
        dsimp [f]
        refine (div_le_self (norm_nonneg _) hξ_ge1).trans
          ((norm_sub_le _ _).trans ((add_le_add hcf_le hP_le).trans_eq ?_))
        dsimp [M_out]; ring
      have hint_out : ∫ ξ in S_out, f ξ ≤ 2 * T * M_out := by
        have hc_int : IntegrableOn (fun _ : ℝ ↦ M_out) (Set.Icc (-T) T) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        refine ((setIntegral_mono_on (hf_int.mono_set Set.sdiff_subset)
          (hc_int.mono_set Set.sdiff_subset) hmeas_out hpt_out).trans
          (setIntegral_mono_set hc_int (Filter.Eventually.of_forall fun _ ↦ hM_out_nn)
            (Filter.Eventually.of_forall Set.sdiff_subset))).trans_eq ?_
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const, smul_eq_mul]; ring
      have hT_sq : T * T = (d : ℝ) ^ (K + 1) := by
        dsimp [T]
        rw [← Real.rpow_add hd_pos, add_halves, Real.rpow_natCast]
      have hexp_decay : Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ) / 4)) ≤
          ((N₃.factorial : ℝ) * (4 : ℝ) ^ N₃) / (T * T) := by
        have hp :=
          Real.pow_div_factorial_le_exp ((d : ℝ) ^ (1 / 3 : ℝ) / 4) (by positivity) N₃
        have hdN : ((d : ℝ) ^ (1 / 3 : ℝ) / 4) ^ N₃ = (T * T) / (4 : ℝ) ^ N₃ := by
          rw [div_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hd_pos.le,
            hT_sq, ← Real.rpow_natCast (d : ℝ)]
          congr 2; dsimp [N₃]; push_cast; ring
        rw [hdN, div_div] at hp
        rw [Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) (mul_pos hT_pos hT_pos)]
        have hp' := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ N₃ * N₃.factorial)).mp hp
        linarith
      have hq_decay : q ^ d ≤ ((K + 1).factorial : ℝ) / (α ^ (K + 1) * (T * T)) := by
        have hqd : q ^ d = Real.exp (-(α * (d : ℝ))) := by
          dsimp [α]; rw [neg_mul, neg_neg, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
        have hp := Real.pow_div_factorial_le_exp (α * (d : ℝ)) (by positivity) (K + 1)
        rw [mul_pow, ← hT_sq] at hp
        rw [hqd, Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hp' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (K + 1)))).mp hp
        linarith
      refine hint_out.trans ?_
      dsimp [M_out]
      calc 2 * T * ((1 + C_P) * Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ) / 4)) + q ^ d)
          ≤ 2 * T * ((1 + C_P) * (((N₃.factorial : ℝ) * (4 : ℝ) ^ N₃) / (T * T)) +
              ((K + 1).factorial : ℝ) / (α ^ (K + 1) * (T * T))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hexp_decay (by positivity)) hq_decay)
              (by positivity)
        _ = (C_out_exp + C_out_q) / T := by
            dsimp [C_out_exp, C_out_q]
            field_simp [hT_pos.ne', hα_pos.ne']
    have hconv_le (w : ℝ) :
        |∫ y : ℝ, (cdf (stdBallSqLaw d δ U) (w - y) - petrovExpansion d δ U K (w - y)) *
            fejerSincKernel T y| ≤ ((2 * Real.pi)⁻¹ * C_int) / T := by
      refine (abs_integral_petrov_conv_le hd hδ U K hT_pos w).trans ?_
      change (2 * Real.pi)⁻¹ * ∫ ξ in Set.Icc (-T) T, f ξ ≤ _
      rw [hsplit_int]
      exact (mul_le_mul_of_nonneg_left (add_le_add hz1_int hout_int)
        (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by dsimp [C_int]; ring)
    have hB_nn : 0 ≤ ((2 * Real.pi)⁻¹ * C_int) / T := by
      dsimp [C_int, C_out_exp, C_out_q]; positivity
    have hsm := abs_sub_le_of_fejerSincKernel_conv_le
      (cdf (stdBallSqLaw d δ U)).mono hbnd_d hM_lip_nn hlip_d hT_pos hB_nn hconv_le t
    refine hsm.trans ((?_: _ ≤ C_big / T).trans
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hT_pos.le))
    dsimp [C_big]
    field_simp [hT_pos.ne', Real.pi_pos.ne']
    exact le_of_eq (by ring)

/-! ### 2. Unit-cube rate, asymptotic `o(d^{-K / 2})` expansion, and first-order sharpness -/

/-- **Uniform `K`-th order Petrov–Edgeworth bound on the unit cube**: for every truncation order
`K : ℕ` and sampling width `0 < δ`, the error of `petrovExpansion d δ U K` is uniformly
`O(d^{-(K + 1) / 2})` across all centers `U ∈ EuclideanSpace.unitCube d` and `t : ℝ`. -/
theorem exists_petrovExpansion_unitCube_bound (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ U ∈ EuclideanSpace.unitCube d, ∀ t : ℝ,
      |(deltaCubeMeasure d δ).real
          {X | (ballSqDist U X - ballSqMean d δ U) / ballSqStd d δ U ≤ t} -
        petrovExpansion d δ U K t| ≤
        C / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_petrovExpansion_uniform_bound K hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨C, hC_pos, fun d hd U hU t ↦ hC d hd U (fun j ↦ ?_) t⟩
  obtain ⟨h0, h1⟩ := EuclideanSpace.mem_unitCube_iff.mp hU j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic `o(d^{-K / 2})` Petrov–Edgeworth expansion**: along any sequence of centers
`U d` with uniformly bounded coordinates `|U d j - 1 / 2| ≤ M`, multiplying the uniform Kolmogorov
error of `petrovExpansion d δ (U d) K` by `d ^ (K / 2)` tends to `0` as `d → ∞`. -/
theorem tendsto_petrovExpansion_asymptotic_zero (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) (U : (d : ℕ) → EuclideanSpace ℝ (Fin d))
    (hU : ∀ d : ℕ, ∀ j : Fin d, |U d j - 1 / 2| ≤ M) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ ((K : ℝ) / 2) *
      sSup (Set.range fun t : ℝ ↦
        |(deltaCubeMeasure d δ).real
            {X | (ballSqDist (U d) X - ballSqMean d δ (U d)) / ballSqStd d δ (U d) ≤ t} -
          petrovExpansion d δ (U d) K t|)) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_petrovExpansion_uniform_bound K hδ hM
  let err (d : ℕ) : ℝ :=
    (d : ℝ) ^ ((K : ℝ) / 2) *
      sSup (Set.range fun t : ℝ ↦
        |(deltaCubeMeasure d δ).real
            {X | (ballSqDist (U d) X - ballSqMean d δ (U d)) / ballSqStd d δ (U d) ≤ t} -
          petrovExpansion d δ (U d) K t|)
  have h_lo : ∀ᶠ d : ℕ in atTop, 0 ≤ err d := Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ by
    have hbdd : BddAbove (Set.range fun t : ℝ ↦
        |(deltaCubeMeasure d δ).real
            {X | (ballSqDist (U d) X - ballSqMean d δ (U d)) / ballSqStd d δ (U d) ≤ t} -
          petrovExpansion d δ (U d) K t|) :=
      ⟨C / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2), by rintro _ ⟨t, rfl⟩; exact hC d hd (U d) (hU d) t⟩
    exact mul_nonneg (by positivity) ((abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩))⟩
  have h_up : ∀ᶠ d : ℕ in atTop, err d ≤ C / √(d : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hsup_le : sSup (Set.range fun t : ℝ ↦
          |(deltaCubeMeasure d δ).real
              {X | (ballSqDist (U d) X - ballSqMean d δ (U d)) / ballSqStd d δ (U d) ≤ t} -
            petrovExpansion d δ (U d) K t|) ≤
          C / (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) :=
        csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨t, rfl⟩; exact hC d hd (U d) (hU d) t)
      refine (mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans_eq ?_
      have hrpow : (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) = (d : ℝ) ^ ((K : ℝ) / 2) * √(d : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]
        congr 1; push_cast; ring
      rw [hrpow]
      field_simp [(Real.rpow_pos_of_pos hd_pos ((K : ℝ) / 2)).ne',
        (Real.sqrt_pos.mpr hd_pos).ne']⟩
  have h_lim : Tendsto (fun d : ℕ ↦ C / √(d : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' h_lo h_up h_lim

/-- **Uniform `O(d^{-1})` accuracy of the one-term Petrov ball–cube approximation**: for every
`0 < δ`, `petrovBallCubeApprox d δ U 1 r` approximates `ballCubeProb d δ U r` within `C / d`
uniformly over all `d ≥ 1`, `U ∈ EuclideanSpace.unitCube d`, and `0 ≤ r`. -/
theorem exists_firstOrderPetrov_ballCubeProb_unitCube_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ U ∈ EuclideanSpace.unitCube d, ∀ r : ℝ, 0 ≤ r →
      |ballCubeProb d δ U r - petrovBallCubeApprox d δ U 1 r| ≤ C / (d : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_petrovExpansion_unitCube_bound 1 hδ
  refine ⟨C, hC_pos, fun d hd U hU r hr ↦ ?_⟩
  rw [ballCubeProb_eq_cdf_stdBallSqLaw hd hδ U hr, cdf_stdBallSqLaw_eq d hδ U,
    petrovBallCubeApprox_def]
  refine (hC d hd U hU ((r ^ 2 - ballSqMean d δ U) / ballSqStd d δ U)).trans_eq ?_
  rw [show (((1 + 1 : ℕ) : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]

/-- **Matching `Ω(d^{-1 / 2})` normal CLT lower bound along `constVec d a`**: for every `0 < δ` and
`a : ℝ` (including `a = 1 / 2` and `a = 3 / 4`), evaluating at radius
`r_d = √(ballSqMean d δ (constVec d a))` yields `|ballCubeProb - normalBallCubeApprox| ≥ c / √d`
for all `d ≥ D₀`, demonstrating that adding the first Petrov term strictly improves the uniform
approximation rate from `Θ(d^{-1 / 2})` to `O(d^{-1})`. -/
theorem exists_normalBallCubeApprox_lower_bound_constVec {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ c > 0, ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
      0 < √(ballSqMean d δ (constVec d a)) ∧
      c / √(d : ℝ) ≤
        |ballCubeProb d δ (constVec d a) (√(ballSqMean d δ (constVec d a))) -
          normalBallCubeApprox d δ (constVec d a) (√(ballSqMean d δ (constVec d a)))| := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_petrovExpansion_uniform_bound 1 hδ (abs_nonneg (a - 1 / 2))
  let q₁ : ℝ := gaussianPDFReal 0 1 0 * (coordCumulant δ a 3 / (6 * (√(coordVar δ a)) ^ 3))
  have hκ3_pos : 0 < coordCumulant δ a 3 := by
    rw [coordCumulant_three_eq hδ a, coordCentralMoment_three_eq hδ a]
    have : 0 < (a - 1 / 2) ^ 2 + δ ^ 2 / 252 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    positivity
  have hφ0_pos : 0 < gaussianPDFReal 0 1 0 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    positivity
  have hvar_pos : 0 < coordVar δ a := coordVar_pos hδ a
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  let c : ℝ := q₁ / 2
  have hc_pos : 0 < c := half_pos hq₁_pos
  let D₀ : ℕ := max 1 (Nat.ceil ((C / c) ^ 2))
  refine ⟨c, hc_pos, D₀, fun d hdD₀ ↦ ?_⟩
  have hd : 1 ≤ d := (le_max_left _ _).trans hdD₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmean_pos : 0 < ballSqMean d δ (constVec d a) := by
    rw [ballSqMean_eq d hδ]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  let r_d : ℝ := √(ballSqMean d δ (constVec d a))
  have hr_pos : 0 < r_d := Real.sqrt_pos.mpr hmean_pos
  refine ⟨hr_pos, ?_⟩
  have ht0 : (r_d ^ 2 - ballSqMean d δ (constVec d a)) / ballSqStd d δ (constVec d a) = 0 := by
    dsimp [r_d]; rw [Real.sq_sqrt hmean_pos.le, sub_self, zero_div]
  have hpet_err : |ballCubeProb d δ (constVec d a) r_d -
      petrovBallCubeApprox d δ (constVec d a) 1 r_d| ≤ C / (d : ℝ) := by
    rw [ballCubeProb_eq_cdf_stdBallSqLaw hd hδ _ hr_pos.le, cdf_stdBallSqLaw_eq d hδ,
      petrovBallCubeApprox_def, ht0]
    refine (hC d hd (constVec d a) (fun j ↦ by rw [constVec_apply]) 0).trans_eq ?_
    rw [show (((1 + 1 : ℕ) : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hshift : petrovBallCubeApprox d δ (constVec d a) 1 r_d -
      normalBallCubeApprox d δ (constVec d a) r_d = q₁ / √(d : ℝ) := by
    rw [petrovBallCubeApprox_def, normalBallCubeApprox_def, ht0, petrovExpansion_one,
      petrovPoly_one, petrovStdCumulant_constVec hd hδ a 3]
    dsimp [q₁]; ring
  have hCd_le : C / (d : ℝ) ≤ c / √(d : ℝ) := by
    have hsq_ge : C / c ≤ √(d : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C / c)]
      exact Real.sqrt_le_sqrt
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hdD₀)))
    have hmul : C ≤ c * √(d : ℝ) := by linarith [(div_le_iff₀ hc_pos).mp hsq_ge]
    rw [div_le_div_iff₀ hd_pos (Real.sqrt_pos.mpr hd_pos)]
    calc C * √(d : ℝ) ≤ (c * √(d : ℝ)) * √(d : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
      _ = c * (d : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hd_pos.le]
  have htri : |petrovBallCubeApprox d δ (constVec d a) 1 r_d -
        normalBallCubeApprox d δ (constVec d a) r_d| ≤
      |ballCubeProb d δ (constVec d a) r_d - normalBallCubeApprox d δ (constVec d a) r_d| +
      |ballCubeProb d δ (constVec d a) r_d - petrovBallCubeApprox d δ (constVec d a) 1 r_d| := by
    have := abs_sub_le (petrovBallCubeApprox d δ (constVec d a) 1 r_d)
      (ballCubeProb d δ (constVec d a) r_d) (normalBallCubeApprox d δ (constVec d a) r_d)
    rwa [abs_sub_comm (petrovBallCubeApprox d δ (constVec d a) 1 r_d)
      (ballCubeProb d δ (constVec d a) r_d), add_comm] at this
  rw [hshift, abs_of_pos (div_pos hq₁_pos (Real.sqrt_pos.mpr hd_pos))] at htri
  have h2c : q₁ / √(d : ℝ) = 2 * (c / √(d : ℝ)) := by dsimp [c]; ring
  linarith

end Papers.arxiv_2208_11542
