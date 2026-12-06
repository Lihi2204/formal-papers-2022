module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01283.SobolevBridge

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier–Jacobi Expansion of Trigonometric Modes on `[0, 1]^d`

Formalizes the univariate and tensor-product Jacobi polynomial expansion of periodic characters
`e^{2π i k · x}` on `[0, 1]^d` and its exponential tail bounds (Eqs. (65)–(71),
`Multivariate_Regression_Final_02-02-2022.tex:624-657`) for BenSaber, Dabo-Niang, and Karoui
(`arXiv:2202.01283v1`, Section 3).

## Main declarations

* `boxChar_eq_prod_1d`: product factorization of `PeriodicBox.boxChar` on `[0, 1]^d`.
* `jacobiProj_finset_sum`: finite linearity of `jacobiProj` on `Finset.sum`.
* `lowFreqTailConst`, `lowFreqTailConst_def`, `lowFreqTailConst_nonneg`: exponential tail constant
  for truncated Fourier–Jacobi mode approximation.
* `abs_boxChar_mul_sub_jacobiProj_le`: pointwise error of `jacobiProj d α N` on a single periodic
  Fourier mode `Re(c * e^{2π i k · x})` in the low-frequency range `|k_j| ≤ N / (2 e π)`.
* `midFreqTailConst`, `midFreqTailConst_def`, `midFreqTailConst_nonneg`,
  `abs_boxChar_mul_sub_jacobiProj_mid_le`: exponential tail constant and pointwise error in the
  extended range `|k_j| ≤ 3 N / (5 π)`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Eqs. (65)–(71) (`Multivariate_Regression_Final_02-02-2022.tex:624-657`):
  `boxChar_eq_prod_1d`, `abs_boxChar_mul_sub_jacobiProj_le`,
  `abs_boxChar_mul_sub_jacobiProj_mid_le`.

## Formalization Notes

None in this Fourier–Jacobi bridge module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set Topology

namespace Papers.arxiv_2202_01283

/-! ### 1. `1D` Jacobi Expansion of `e^{2π i k y}` -/

private def fourierJacobiCoeff1D (α : ℝ) (k : ℤ) (m : ℕ) : ℂ :=
  ∫ y in Set.Icc (0 : ℝ) 1,
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
      ((normShiftedJacobi α m y * omegaWeight α y : ℝ) : ℂ)

private lemma norm_fourierJacobiCoeff1D_le_sqrt_beta {α : ℝ} (hα : -1 < α) (k : ℤ) (m : ℕ) :
    ‖fourierJacobiCoeff1D α k m‖ ≤ Real.sqrt (ProbabilityTheory.beta (α + 1) (α + 1)) := by
  have hnorm_le : ‖fourierJacobiCoeff1D α k m‖ ≤
      ∫ y in Set.Icc (0 : ℝ) 1, |normShiftedJacobi α m y| * omegaWeight α y := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) =
        ((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (omegaWeight_nonneg hy.1 hy.2)]
  refine hnorm_le.trans ?_
  have hcont_abs : Continuous (fun x : Fin 1 → ℝ ↦ |normShiftedJacobi α m (x 0)|) :=
    continuous_abs.comp ((continuous_normShiftedJacobi α m).comp (continuous_apply 0))
  have hcs := jacobiWeightedInner_le_mul_norm (d := 1) hα
    (g₁ := fun x ↦ |normShiftedJacobi α m (x 0)|) (g₂ := fun _ ↦ (1 : ℝ))
    hcont_abs.continuousOn continuousOn_const
  have h1d_eq : ∀ f : ℝ → ℝ, ∫ x in unitCube 1, f (x 0) * tensorWeight 1 α x =
      ∫ y in Set.Icc (0 : ℝ) 1, f y * omegaWeight α y := fun f ↦ by
    rw [unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have hprod : (fun x : Fin 1 → ℝ ↦ f (x 0) * tensorWeight 1 α x) =
        fun x : Fin 1 → ℝ ↦ ∏ j : Fin 1, (f (x j) * omegaWeight α (x j)) := by
      ext x; simp [tensorWeight_def]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (fun _ y ↦ f y * omegaWeight α y)]
    simp
  have hL : jacobiWeightedInner 1 α (fun x ↦ |normShiftedJacobi α m (x 0)|) (fun _ ↦ 1) =
      ∫ y in Set.Icc (0 : ℝ) 1, |normShiftedJacobi α m y| * omegaWeight α y := by
    rw [jacobiWeightedInner_def]
    simpa only [mul_one] using h1d_eq (fun y ↦ |normShiftedJacobi α m y|)
  have hR1 : jacobiWeightedNorm 1 α (fun x ↦ |normShiftedJacobi α m (x 0)|) = 1 := by
    rw [jacobiWeightedNorm_def, jacobiWeightedNormSq_def,
      h1d_eq (fun y ↦ |normShiftedJacobi α m y| ^ 2)]
    have hsq : ∫ y in Set.Icc (0 : ℝ) 1, |normShiftedJacobi α m y| ^ 2 * omegaWeight α y = 1 := by
      have h := integral_normShiftedJacobi_mul hα m m; simp only [↓reduceIte] at h
      refine (setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_).trans h
      rw [sq_abs, sq]
    rw [hsq, Real.sqrt_one]
  have hR2 : jacobiWeightedNorm 1 α (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) =
      Real.sqrt (ProbabilityTheory.beta (α + 1) (α + 1)) := by
    rw [jacobiWeightedNorm_def, jacobiWeightedNormSq_def]
    simp_rw [one_pow, one_mul, integral_unitCube_tensorWeight 1 hα, gammaConst_def, pow_one]
  rw [hL, hR1, hR2, one_mul] at hcs; exact hcs

private lemma norm_fourierJacobiCoeff1D_le_exp_base {α : ℝ} (hα : -1 / 2 ≤ α) {m : ℕ}
    (hm : 1 ≤ m) {k : ℤ} {c : ℝ} (hc0 : 0 < c)
    (hk : |(k : ℝ)| ≤ (m : ℝ) / (c⁻¹ * Real.exp 1 * Real.pi)) :
    ‖fourierJacobiCoeff1D α k m‖ ≤ Real.exp (37 / 24) * (c / 2) ^ m := by
  have heq : fourierJacobiCoeff1D α k m =
      ∫ y in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
          ((y ^ α * (1 - y) ^ α * (shiftedJacobiPoly ℝ (α + 1) (α + 1) m).eval y /
            Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) m) : ℝ) : ℂ) := by
    rw [fourierJacobiCoeff1D, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    congr 1; rw [normShiftedJacobi_def, omegaWeight_def]; ring_nf
  rw [heq]
  refine (Polynomial.norm_integral_cexp_mul_shiftedJacobi_le hα hm k).trans ?_
  have hden : 0 < c⁻¹ * Real.exp 1 * Real.pi := by positivity
  have hbase : Real.exp 1 * Real.pi * |(k : ℝ)| / (2 * ((m : ℝ) + 1)) ≤ c / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hk hden.le
    rw [mul_div_cancel₀ _ hden.ne'] at hmul
    have h1 : Real.exp 1 * Real.pi * |(k : ℝ)| ≤ c * (m : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hmul hc0.le
      calc Real.exp 1 * Real.pi * |(k : ℝ)| = c * (c⁻¹ * Real.exp 1 * Real.pi * |(k : ℝ)|) := by
            field_simp [hc0.ne']
        _ ≤ c * (m : ℝ) := h2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (Real.exp_pos _).le

private lemma norm_normShiftedJacobi_le {α : ℝ} (hα : -1 / 2 ≤ α) (m : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |normShiftedJacobi α m y| ≤
      Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
        ((m : ℝ) + 1) ^ (α + 1 / 2) := by
  have ha : 0 < α + 1 := by linarith
  have hbeta_pos := ProbabilityTheory.beta_pos ha ha
  have h1d := Polynomial.beta_mul_shiftedJacobi_sq_le hα m hy
  have hsq_le : (normShiftedJacobi α m y) ^ 2 ≤
      (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) * ((m : ℝ) + 1) ^ (2 * α + 1) := by
    rw [normShiftedJacobi_def, div_pow, Real.sq_sqrt (shiftedJacobiNormSq_pos ha ha m).le]
    exact ((le_div_iff₀' hbeta_pos).mpr (by simpa [mul_div_assoc] using h1d)).trans_eq (by ring)
  have hrhs_nn : 0 ≤ Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
      ((m : ℝ) + 1) ^ (α + 1 / 2) := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) hrhs_nn, sq_abs]
  refine hsq_le.trans_eq ?_
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (((m : ℝ) + 1) ^ (α + 1 / 2)) 2,
    ← Real.rpow_mul hm1.le]
  congr 2; push_cast; ring

private lemma continuousOn_eq_zero_of_orth_jacobi {α : ℝ} (hα : -1 < α) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (horth : ∀ j : ℕ, ∫ t in Set.Icc (0 : ℝ) 1,
      h t * normShiftedJacobi α j t * omegaWeight α t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 := by
  have ha : 0 < α + 1 := by linarith
  let g : ℝ → ℝ := fun u ↦ h ((u + 1) / 2)
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    hh.comp ((continuous_id.add continuous_const).div_const 2).continuousOn
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hg_mem : MemLp g 2 (Polynomial.jacobiMeasure α α) := by
    rw [Polynomial.memLp_two_jacobiMeasure_iff α α
      ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
    have hi := (Polynomial.intervalIntegrable_jacobiWeight_mul hα hα (hg_cont.pow 2)).1
    exact ((hi.congr_fun (fun u _ ↦ by rw [Polynomial.jacobiWeight_def]; rfl)
      measurableSet_Ioc).mono_set Ioo_subset_Ioc_self)
  have hg_zero : ∀ n : ℕ,
      ∫ u in (-1 : ℝ)..1, g u * (jacobiPoly ℝ α α n).eval u * jacobiWeight α α u = 0 := by
    intro n
    have hns_pos := shiftedJacobiNormSq_pos ha ha n
    have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (f := fun u ↦ g u * (jacobiPoly ℝ α α n).eval u * jacobiWeight α α u) 2 1
    rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
    have h1d : ∫ t in (0 : ℝ)..1, g (2 * t - 1) * (jacobiPoly ℝ α α n).eval (2 * t - 1) *
        jacobiWeight α α (2 * t - 1) =
        (2 ^ (2 * α) * Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) n)) *
          ∫ t in Set.Icc (0 : ℝ) 1, h t * normShiftedJacobi α n t * omegaWeight α t := by
      rw [← integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have h2t : g (2 * t - 1) = h t := by dsimp [g]; congr 1; ring
      have hpoly : (jacobiPoly ℝ α α n).eval (2 * t - 1) =
          (shiftedJacobiPoly ℝ (α + 1) (α + 1) n).eval t := by
        rw [shiftedJacobiPoly_def, add_sub_cancel_right]; simp [eval_comp]
      have hwt : jacobiWeight α α (2 * t - 1) = 2 ^ (2 * α) * omegaWeight α t := by
        rw [jacobiWeight_def, omegaWeight_def,
          show (1 : ℝ) - (2 * t - 1) = 2 * (1 - t) by ring,
          show (1 : ℝ) + (2 * t - 1) = 2 * t by ring,
          Real.mul_rpow zero_le_two (sub_nonneg.mpr ht.2), Real.mul_rpow zero_le_two ht.1,
          show (2 : ℝ) * α = α + α by ring, Real.rpow_add two_pos]
        ring
      rw [h2t, hpoly, hwt, normShiftedJacobi_def]
      field_simp [(Real.sqrt_pos.mpr hns_pos).ne']
    rw [← hsub, h1d, horth n, mul_zero, mul_zero]
  have hae := Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
    hα hα hg_mem hg_zero
  have hIcc : EqOn g 0 (Set.Icc (-1 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1)
      (by rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]) hg_cont continuousOn_const
  intro t ht
  have hmem : 2 * t - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq := hIcc hmem
  dsimp [g] at heq; rwa [show (2 * t - 1 + 1) / 2 = t by ring] at heq

private lemma summable_rpow_mul_base {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (r : ℝ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ r * b ^ m) := by
  set p : ℕ := Nat.ceil (max r 0)
  have hnorm : ‖b‖ < 1 := by rwa [Real.norm_of_nonneg hb0.le]
  have hgeom : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ p * b ^ (m + 1)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ p * b ^ m) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one p hnorm)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hgeom.mul_left b⁻¹)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrpow : ((m : ℝ) + 1) ^ r ≤ ((m + 1 : ℕ) : ℝ) ^ p := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hm1 ((le_max_left r 0).trans (Nat.le_ceil _))
  calc ((m : ℝ) + 1) ^ r * b ^ m
      ≤ ((m + 1 : ℕ) : ℝ) ^ p * b ^ m := mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = b⁻¹ * (((m + 1 : ℕ) : ℝ) ^ p * b ^ (m + 1)) := by
        rw [pow_succ]; field_simp [hb0.ne']

private lemma summable_rpow_mul_two_neg (r : ℝ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ r * (2 : ℝ) ^ (-(m : ℝ))) := by
  have h := summable_rpow_mul_base (b := 1 / 2) (by norm_num) (by norm_num) r
  refine h.congr fun m ↦ ?_
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div]

private lemma hasSum_fourierJacobi1D {α : ℝ} (hα : -1 / 2 ≤ α) (k : ℤ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m y : ℝ) : ℂ))
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) := by
  have hα_gt : -1 < α := by linarith
  set M₀ : ℕ := max 1 (Nat.ceil (Real.exp 1 * Real.pi * |(k : ℝ)|))
  set Cα : ℝ := Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1))
  let bound : ℕ → ℝ := fun m ↦
    if m < M₀ then
      Real.sqrt (ProbabilityTheory.beta (α + 1) (α + 1)) * Cα * ((m : ℝ) + 1) ^ (α + 1 / 2)
    else Real.exp (37 / 24) * Cα * ((m : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(m : ℝ))
  have hsum_unif : Summable bound := by
    refine (summable_nat_add_iff M₀).mp ?_
    have heq : (fun m : ℕ ↦ bound (m + M₀)) = fun m : ℕ ↦ (Real.exp (37 / 24) * Cα) *
        ((((m + M₀ : ℕ) : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-((m + M₀ : ℕ) : ℝ))) := by
      ext m; dsimp [bound]; simp only [show ¬ m + M₀ < M₀ by omega, ↓reduceIte]; ring
    rw [heq]
    exact ((summable_nat_add_iff M₀).mpr (summable_rpow_mul_two_neg (α + 1 / 2))).mul_left _
  have hdom : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)‖ ≤ bound m := by
    intro m t ht; dsimp [bound]; split_ifs with hlt
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (norm_fourierJacobiCoeff1D_le_sqrt_beta hα_gt k m)
        (norm_normShiftedJacobi_le hα m ht) (abs_nonneg _) (Real.sqrt_nonneg _)
    · have hm : M₀ ≤ m := not_lt.mp hlt
      have hk_le : |(k : ℝ)| ≤ (m : ℝ) / ((1 : ℝ)⁻¹ * Real.exp 1 * Real.pi) := by
        rw [inv_one, one_mul]
        exact (le_div_iff₀' (mul_pos (Real.exp_pos 1) Real.pi_pos)).mpr
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))
      have hexp := norm_fourierJacobiCoeff1D_le_exp_base hα ((le_max_left 1 _).trans hm)
        zero_lt_one hk_le
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg zero_le_two] at hexp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (Real.exp (37 / 24) * (2 : ℝ) ^ (-(m : ℝ))) * (Cα * ((m : ℝ) + 1) ^ (α + 1 / 2)) :=
            mul_le_mul hexp (norm_normShiftedJacobi_le hα m ht) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hsummable : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun m : ℕ ↦ fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) :=
    fun t ht ↦ hsum_unif.of_norm_bounded fun m ↦ hdom m t ht
  let f : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  let g : ℝ → ℂ := fun t ↦
    ∑' m : ℕ, fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_tsum (fun m ↦ continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_normShiftedJacobi α m).comp continuous_subtype_val)))
      hsum_unif fun m t ↦ hdom m t.1 t.2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hcoeff_g : ∀ j : ℕ, ∫ t in Set.Icc (0 : ℝ) 1,
      g t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) = fourierJacobiCoeff1D α k j := by
    intro j
    have hterm_int : ∀ m : ℕ, Integrable (fun t : ℝ ↦
        (fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) *
          ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun m ↦
      (integrable_complex_mul_omegaWeight hα_gt (g := fun t ↦
        fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ) *
          ((normShiftedJacobi α j t : ℝ) : ℂ)) (by fun_prop)).congr
        (Eventually.of_forall fun t ↦ by dsimp only; push_cast; ring)
    have hsum_int : Summable (fun m : ℕ ↦ ∫ t in Set.Icc (0 : ℝ) 1,
        ‖(fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) *
          ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)‖) := by
      have hMj := integrable_continuousOn_mul_omegaWeight hα_gt
        (continuous_abs.comp (continuous_normShiftedJacobi α j)).continuousOn
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (hsum_unif.mul_right (∫ t in Set.Icc (0 : ℝ) 1,
          |normShiftedJacobi α j t| * omegaWeight α t))
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hterm_int m).norm (hMj.const_mul _) measurableSet_Icc
        fun t ht ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (omegaWeight_nonneg ht.1 ht.2)]
      exact mul_le_mul_of_nonneg_right (hdom m t ht)
        (mul_nonneg (abs_nonneg _) (omegaWeight_nonneg ht.1 ht.2))
    rw [setIntegral_congr_fun measurableSet_Icc (fun t _ ↦ show
          g t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) = ∑' m : ℕ,
            (fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) *
              ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) by
          dsimp [g]; rw [tsum_mul_right]),
      ← integral_tsum_of_summable_integral_norm hterm_int hsum_int]
    have heval : ∀ m : ℕ, (∫ t in Set.Icc (0 : ℝ) 1,
        (fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) *
          ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) =
        if m = j then fourierJacobiCoeff1D α k j else 0 := fun m ↦ by
      have hrew : (fun t : ℝ ↦
          (fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m t : ℝ) : ℂ)) *
            ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) =
          fun t : ℝ ↦ fourierJacobiCoeff1D α k m *
            ((normShiftedJacobi α m t * normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) := by
        ext t; push_cast; ring
      have hofR : (∫ t in Set.Icc (0 : ℝ) 1,
          ((normShiftedJacobi α m t * normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) =
          ((∫ t in Set.Icc (0 : ℝ) 1,
            normShiftedJacobi α m t * normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) :=
        integral_ofReal
      rw [hrew, integral_const_mul, hofR, integral_normShiftedJacobi_mul hα_gt m j]
      split_ifs with hmj <;> [subst hmj; skip] <;> simp
    rw [tsum_congr heval, tsum_eq_single j fun m hm ↦ by simp [hm]]; simp
  have hint_c : ∀ {h : ℝ → ℂ}, ContinuousOn h (Set.Icc (0 : ℝ) 1) → ∀ j : ℕ,
      Integrable (fun t ↦ h t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun {h} hh j ↦
    (integrable_complex_mul_omegaWeight hα_gt
      (g := fun t ↦ h t * ((normShiftedJacobi α j t : ℝ) : ℂ))
      (hh.mul (Complex.continuous_ofReal.comp
        (continuous_normShiftedJacobi α j)).continuousOn)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; push_cast; ring)
  have hsub_int : ∀ j : ℕ, ∫ t in Set.Icc (0 : ℝ) 1,
      (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) = 0 := fun j ↦ by
    have hrew : (fun t ↦ (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) =
        fun t ↦ g t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) -
          f t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) := by ext t; ring
    rw [hrew, integral_sub (hint_c hg_cont j) (hint_c hf_cont.continuousOn j), hcoeff_g j,
      show ∫ t in Set.Icc (0 : ℝ) 1, f t * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ) =
        fourierJacobiCoeff1D α k j by rfl,
      sub_self]
  have hre_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (g t - f t).re = 0 :=
    continuousOn_eq_zero_of_orth_jacobi hα_gt
      (Complex.continuous_re.comp_continuousOn (hg_cont.sub hf_cont.continuousOn)) fun j ↦ by
      have hcomm := Complex.reCLM.integral_comp_comm (hint_c (hg_cont.sub hf_cont.continuousOn) j)
      have hre_eq : (∫ t in Set.Icc (0 : ℝ) 1,
          (g t - f t).re * normShiftedJacobi α j t * omegaWeight α t) =
          (∫ t in Set.Icc (0 : ℝ) 1,
            (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)).re := by
        have hmap : (∫ t in Set.Icc (0 : ℝ) 1,
            Complex.reCLM ((g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ))) =
            Complex.reCLM (∫ t in Set.Icc (0 : ℝ) 1,
              (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) := hcomm
        simpa [Complex.reCLM_apply, Complex.mul_re, mul_assoc] using hmap
      rw [hre_eq, hsub_int j, Complex.zero_re]
  have him_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (g t - f t).im = 0 :=
    continuousOn_eq_zero_of_orth_jacobi hα_gt
      (Complex.continuous_im.comp_continuousOn (hg_cont.sub hf_cont.continuousOn)) fun j ↦ by
      have hcomm := Complex.imCLM.integral_comp_comm (hint_c (hg_cont.sub hf_cont.continuousOn) j)
      have him_eq : (∫ t in Set.Icc (0 : ℝ) 1,
          (g t - f t).im * normShiftedJacobi α j t * omegaWeight α t) =
          (∫ t in Set.Icc (0 : ℝ) 1,
            (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)).im := by
        have hmap : (∫ t in Set.Icc (0 : ℝ) 1,
            Complex.imCLM ((g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ))) =
            Complex.imCLM (∫ t in Set.Icc (0 : ℝ) 1,
              (g t - f t) * ((normShiftedJacobi α j t * omegaWeight α t : ℝ) : ℂ)) := hcomm
        simpa [Complex.imCLM_apply, Complex.mul_im, mul_assoc] using hmap
      rw [him_eq, hsub_int j, Complex.zero_im]
  have hgf : g y = f y := sub_eq_zero.mp (Complex.ext (hre_zero y hy) (him_zero y hy))
  change HasSum _ (f y)
  rw [← hgf]; exact (hsummable y hy).hasSum

/-! ### 2. Tensor-Product Mode Tail Bounds (Eqs. (65)–(71)) -/

/-- Product factorization of the unit-cube Fourier character `PeriodicBox.boxChar`. -/
lemma boxChar_eq_prod_1d {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    PeriodicBox.boxChar (zeroVec d) (unitLen d) k x =
      ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ)) := by
  rw [PeriodicBox.boxChar_def, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicBox.freq_of_pos (by simp : (0 : ℝ) < unitLen d j - zeroVec d j)]
  simp only [unitLen_apply, zeroVec_apply, sub_zero, div_one]; push_cast; ring

private lemma norm_fourierJacobi1D_tail_le {α : ℝ} (hα : -1 / 2 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    {k : ℤ} (hk : |(k : ℝ)| ≤ (N : ℝ) / (2 * Real.exp 1 * Real.pi)) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) -
        ∑ m ∈ Finset.range (N + 1),
          fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m y : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) *
        Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) ^ 2) *
          (2 : ℝ) ^ (-(N : ℝ)) := by
  set Cα : ℝ := Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1))
  set Sα : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))
  have hhas := hasSum_fourierJacobi1D hα k hy
  have hsub : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) -
      ∑ m ∈ Finset.range (N + 1),
        fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m y : ℝ) : ℂ) =
      ∑' n : ℕ, fourierJacobiCoeff1D α k (n + (N + 1)) *
        ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ) := by
    have hsplit := hhas.summable.sum_add_tsum_nat_add (N + 1)
    rw [hhas.tsum_eq] at hsplit; rw [← hsplit]; ring
  rw [hsub]
  have hN_bound : ((N : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(N : ℝ)) ≤ Sα :=
    (summable_rpow_mul_two_neg (α + 1 / 2)).le_tsum N fun _ _ ↦ by positivity
  have hterm : ∀ n : ℕ, ‖fourierJacobiCoeff1D α k (n + (N + 1)) *
      ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (2 : ℝ) ^ (-(N : ℝ))) *
        (((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) := fun n ↦ by
    have hk_m : |(k : ℝ)| ≤ ((n + (N + 1) : ℕ) : ℝ) / ((1 / 2 : ℝ)⁻¹ * Real.exp 1 * Real.pi) := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      exact hk.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
    have hpow_le : (((n + (N + 1) : ℕ) : ℝ) + 1) ^ (α + 1 / 2) ≤
        (2 : ℝ) ^ (α + 1 / 2) * ((N : ℝ) + 1) ^ (α + 1 / 2) * ((n : ℝ) + 1) ^ (α + 1 / 2) := by
      have h1 : (((n + (N + 1) : ℕ) : ℝ) + 1) ≤ (2 : ℝ) * ((N : ℝ) + 1) * ((n : ℝ) + 1) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, (Nat.one_le_cast (α := ℝ)).mpr hN]
      calc _ ≤ ((2 : ℝ) * ((N : ℝ) + 1) * ((n : ℝ) + 1)) ^ (α + 1 / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
    have h4_le : (1 / 4 : ℝ) ^ (n + (N + 1)) ≤
        (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by
      have h4N : (1 / 4 : ℝ) ^ N = (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow, inv_pow,
          ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_neg zero_le_two]
      have h4_eq : (1 / 4 : ℝ) ^ (n + (N + 1)) =
          (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) * (1 / 4 : ℝ) ^ n) := by
        rw [pow_add, pow_succ, h4N]; ring
      have h24 : (1 / 4 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      rw [h4_eq]
      calc (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) * (1 / 4 : ℝ) ^ n)
          ≤ 1 * ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(n : ℝ))) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left h24 (by positivity))
              (by positivity) zero_le_one
        _ = _ := one_mul _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_fourierJacobiCoeff1D_le_exp_base hα (by omega) (by norm_num) hk_m
    rw [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at h1
    have h2 := norm_normShiftedJacobi_le hα (n + (N + 1)) hy
    calc ‖fourierJacobiCoeff1D α k (n + (N + 1))‖ * |normShiftedJacobi α (n + (N + 1)) y|
        ≤ (Real.exp (37 / 24) * (1 / 4 : ℝ) ^ (n + (N + 1))) *
            (Cα * (((n + (N + 1) : ℕ) : ℝ) + 1) ^ (α + 1 / 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (Real.exp (37 / 24) * ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ)))) *
            (Cα * ((2 : ℝ) ^ (α + 1 / 2) * ((N : ℝ) + 1) ^ (α + 1 / 2) *
              ((n : ℝ) + 1) ^ (α + 1 / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα *
            (((N : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(N : ℝ))) * (2 : ℝ) ^ (-(N : ℝ))) *
            (((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
      _ ≤ ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (2 : ℝ) ^ (-(N : ℝ))) *
            (((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_bound (by positivity))
            (by positivity)
  have hsum_rhs := (summable_rpow_mul_two_neg (α + 1 / 2)).mul_left
    ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (2 : ℝ) ^ (-(N : ℝ)))
  have hle : ‖∑' n : ℕ, fourierJacobiCoeff1D α k (n + (N + 1)) *
      ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (2 : ℝ) ^ (-(N : ℝ))) * Sα := by
    calc _ ≤ ∑' n : ℕ, ‖fourierJacobiCoeff1D α k (n + (N + 1)) *
            ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (2 : ℝ) ^ (-(N : ℝ))) *
            (((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) :=
          (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_rhs
      _ = _ := by rw [tsum_mul_left]
  refine hle.trans_eq ?_; dsimp [Cα, Sα]; ring

private lemma norm_prod_sub_prod_le {d : ℕ} (z w : Fin d → ℂ) {A ε : ℝ} (hA : 1 ≤ A)
    (hε : 0 ≤ ε) (hz : ∀ j, ‖z j‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ A) (hzw : ∀ j, ‖z j - w j‖ ≤ ε) :
    ‖∏ j : Fin d, z j - ∏ j : Fin d, w j‖ ≤ (d : ℝ) * A ^ d * ε := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hid : (∏ j : Fin d, z j.castSucc) * z (Fin.last d) -
        (∏ j : Fin d, w j.castSucc) * w (Fin.last d) =
        (∏ j : Fin d, z j.castSucc - ∏ j : Fin d, w j.castSucc) * z (Fin.last d) +
          (∏ j : Fin d, w j.castSucc) * (z (Fin.last d) - w (Fin.last d)) := by ring
    rw [hid]
    have h1 := ih (fun j ↦ z j.castSucc) (fun j ↦ w j.castSucc) (fun j ↦ hz _) (fun j ↦ hw _)
      (fun j ↦ hzw _)
    have h2 : ‖(∏ j : Fin d, z j.castSucc - ∏ j : Fin d, w j.castSucc) * z (Fin.last d)‖ ≤
        (d : ℝ) * A ^ (d + 1) * ε := by
      rw [norm_mul]
      calc _ ≤ ((d : ℝ) * A ^ d * ε) * 1 :=
            mul_le_mul h1 (hz _) (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) * A ^ d * ε * A := by
            rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hA
        _ = (d : ℝ) * A ^ (d + 1) * ε := by rw [pow_succ]; ring
    have hw_prod : ‖∏ j : Fin d, w j.castSucc‖ ≤ A ^ d := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ hw j.castSucc).trans_eq (by simp)
    have h3 : ‖(∏ j : Fin d, w j.castSucc) * (z (Fin.last d) - w (Fin.last d))‖ ≤
        A ^ (d + 1) * ε := by
      rw [norm_mul]
      calc _ ≤ A ^ d * ε := mul_le_mul hw_prod (hzw _) (norm_nonneg _) (by positivity)
        _ ≤ A ^ (d + 1) * ε := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hA |>.trans_eq (pow_succ _ _).symm) hε
    calc _ ≤ ‖(∏ j : Fin d, z j.castSucc - ∏ j : Fin d, w j.castSucc) * z (Fin.last d)‖ +
          ‖(∏ j : Fin d, w j.castSucc) * (z (Fin.last d) - w (Fin.last d))‖ := norm_add_le _ _
      _ ≤ (d : ℝ) * A ^ (d + 1) * ε + A ^ (d + 1) * ε := add_le_add h2 h3
      _ = ((d + 1 : ℕ) : ℝ) * A ^ (d + 1) * ε := by push_cast; ring

private lemma integrable_unitCube_boxChar_mul_basis {d : ℕ} {α : ℝ} (hα : -1 < α)
    (k : Fin d → ℤ) (m : Fin d → ℕ) :
    IntegrableOn (fun x : Fin d → ℝ ↦
        PeriodicBox.boxChar (zeroVec d) (unitLen d) k x *
          ((tensorJacobiBasis d α m x * tensorWeight d α x : ℝ) : ℂ))
      (unitCube d) volume := by
  have hreal := integrableOn_mul_tensorWeight hα
    (continuous_abs.comp (continuous_tensorJacobiBasis d α m)).continuousOn
  have hw_meas : Measurable (tensorWeight d α) := by
    have heq : tensorWeight d α = fun x ↦ ∏ j : Fin d, (x j ^ α * (1 - x j) ^ α) := by
      ext; simp [tensorWeight_def, omegaWeight_def]
    rw [heq]; fun_prop
  have hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ ↦
      PeriodicBox.boxChar (zeroVec d) (unitLen d) k x *
        ((tensorJacobiBasis d α m x * tensorWeight d α x : ℝ) : ℂ))
      (volume.restrict (unitCube d)) :=
    ((PeriodicBox.continuous_boxChar (zeroVec d) (unitLen d) k).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_tensorJacobiBasis d α m).measurable.mul hw_meas))).aestronglyMeasurable
  refine hreal.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
  rw [norm_mul, PeriodicBox.norm_boxChar, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (tensorWeight_nonneg hx)]
  exact le_rfl

private lemma integral_unitCube_boxChar_mul_basis {d : ℕ} {α : ℝ}
    (k : Fin d → ℤ) (m : Fin d → ℕ) :
    ∫ x in unitCube d,
        PeriodicBox.boxChar (zeroVec d) (unitLen d) k x *
          ((tensorJacobiBasis d α m x * tensorWeight d α x : ℝ) : ℂ) =
      ∏ j : Fin d, fourierJacobiCoeff1D α (k j) (m j) := by
  have heq : (fun x : Fin d → ℝ ↦
      PeriodicBox.boxChar (zeroVec d) (unitLen d) k x *
        ((tensorJacobiBasis d α m x * tensorWeight d α x : ℝ) : ℂ)) =
      fun x : Fin d → ℝ ↦ ∏ j : Fin d,
        (Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ)) *
          ((normShiftedJacobi α (m j) (x j) * omegaWeight α (x j) : ℝ) : ℂ)) := by
    ext x
    rw [boxChar_eq_prod_1d, tensorJacobiBasis_def, tensorWeight_def,
      ← Finset.prod_mul_distrib, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [heq, unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (fun j (t : ℝ) ↦
      Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
        ((normShiftedJacobi α (m j) t * omegaWeight α t : ℝ) : ℂ))]
  rfl

/-- Finite linearity of `jacobiProj d α N` on `Finset.sum`. -/
lemma jacobiProj_finset_sum {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (unitCube d)) (x : Fin d → ℝ) :
    jacobiProj d α N (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, jacobiProj d α N (f i) x := by
  classical
  have hcont_sum : ∀ t : Finset ι, (∀ i ∈ t, ContinuousOn (f i) (unitCube d)) →
      ContinuousOn (fun y ↦ ∑ i ∈ t, f i y) (unitCube d) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp [continuousOn_const]
    | insert a t ha ih =>
      intro ht
      simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty =>
    simp [jacobiProj_def, jacobiCoeff_def, jacobiWeightedInner_def]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : ContinuousOn (f a) (unitCube d) := hf a (Finset.mem_insert_self a s)
    have hfs : ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) (unitCube d) :=
      hcont_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [jacobiProj_add hα N hfa hfs x, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma jacobiProj_real_boxChar_mul_eq {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    (c : ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    jacobiProj d α N
        (fun y ↦ (c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) x =
      (c * ∏ j : Fin d, ∑ m ∈ Finset.range (N + 1),
        fourierJacobiCoeff1D α (k j) m * ((normShiftedJacobi α m (x j) : ℝ) : ℂ)).re := by
  let P : ℂ := ∏ j : Fin d, ∑ m ∈ Finset.range (N + 1),
    fourierJacobiCoeff1D α (k j) m * ((normShiftedJacobi α m (x j) : ℝ) : ℂ)
  have hP_eq : P = ∑ m : Fin d → Fin (N + 1),
      (∏ j : Fin d, fourierJacobiCoeff1D α (k j) (m j).val) *
        ((tensorJacobiBasis d α (fun j ↦ (m j).val) x : ℝ) : ℂ) := by
    dsimp [P]
    simp_rw [← Fin.sum_univ_eq_sum_range (f := fun m : ℕ ↦
      fourierJacobiCoeff1D α (k _) m * ((normShiftedJacobi α m (x _) : ℝ) : ℂ)) (N + 1)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, tensorJacobiBasis_def, Complex.ofReal_prod]
  have hc_re : jacobiCoeff d α (fun y ↦ (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) =
      fun m ↦ (∏ j : Fin d, fourierJacobiCoeff1D α (k j) (m j)).re := funext fun m ↦ by
    rw [jacobiCoeff_def, jacobiWeightedInner_def,
      ← integral_unitCube_boxChar_mul_basis k m,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (integrable_unitCube_boxChar_mul_basis hα k m)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
    simp [Complex.reCLM_apply, Complex.mul_re, mul_assoc]
  have hc_im : jacobiCoeff d α (fun y ↦ (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).im) =
      fun m ↦ (∏ j : Fin d, fourierJacobiCoeff1D α (k j) (m j)).im := funext fun m ↦ by
    rw [jacobiCoeff_def, jacobiWeightedInner_def,
      ← integral_unitCube_boxChar_mul_basis k m,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
        (integrable_unitCube_boxChar_mul_basis hα k m)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
    simp [Complex.imCLM_apply, Complex.mul_im, mul_assoc]
  have hp_re : jacobiProj d α N
      (fun y ↦ (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) x = P.re := by
    rw [jacobiProj_def, hc_re, hP_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Complex.mul_re]
  have hp_im : jacobiProj d α N
      (fun y ↦ (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).im) x = P.im := by
    rw [jacobiProj_def, hc_im, hP_eq, Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Complex.mul_im]
  have hlin : (fun y ↦ (c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) =
      fun y ↦ c.re * (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re +
        (-c.im) * (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).im := by
    ext y; simp [Complex.mul_re]; ring
  have hcont_r : Continuous (fun y ↦ c.re *
      (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      (PeriodicBox.continuous_boxChar (zeroVec d) (unitLen d) k))
  have hcont_i : Continuous (fun y ↦ (-c.im) *
      (PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).im) :=
    continuous_const.mul (Complex.continuous_im.comp
      (PeriodicBox.continuous_boxChar (zeroVec d) (unitLen d) k))
  rw [hlin, jacobiProj_add hα N hcont_r.continuousOn hcont_i.continuousOn,
    jacobiProj_smul, jacobiProj_smul, hp_re, hp_im, Complex.mul_re]; ring

/-- Exponential tail constant controlling `1D` Fourier–Jacobi mode projection error. -/
def lowFreqTailConst (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) *
    Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) ^ 2

theorem lowFreqTailConst_def (α : ℝ) :
    lowFreqTailConst α =
      (2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) *
        Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (2 : ℝ) ^ (-(n : ℝ))) ^ 2 := by
  rfl

/-- Nonnegativity of `lowFreqTailConst α`. -/
lemma lowFreqTailConst_nonneg (α : ℝ) : 0 ≤ lowFreqTailConst α := by
  rw [lowFreqTailConst_def]; positivity

/-- Exponential bound on the degree-`N` Jacobi projection error of a single low-frequency periodic
Fourier mode `Re(c * e^{2π i k · x})` on `[0, 1]^d`. -/
lemma abs_boxChar_mul_sub_jacobiProj_le {d : ℕ} {α : ℝ} (hα : -1 / 2 ≤ α) {N : ℕ}
    (hN : 1 ≤ N) (c : ℂ) {k : Fin d → ℤ}
    (hk : ∀ j : Fin d, |(k j : ℝ)| ≤ (N : ℝ) / (2 * Real.exp 1 * Real.pi))
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    |(c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k x).re -
        jacobiProj d α N
          (fun y ↦ (c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) x| ≤
      ‖c‖ * ((d : ℝ) * (1 + lowFreqTailConst α) ^ d * lowFreqTailConst α *
        (2 : ℝ) ^ (-(N : ℝ))) := by
  have hα_gt : -1 < α := by linarith
  rw [jacobiProj_real_boxChar_mul_eq hα_gt N c k x, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, boxChar_eq_prod_1d]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  let z : Fin d → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ))
  let w : Fin d → ℂ := fun j ↦ ∑ m ∈ Finset.range (N + 1),
    fourierJacobiCoeff1D α (k j) m * ((normShiftedJacobi α m (x j) : ℝ) : ℂ)
  have hz : ∀ j, ‖z j‖ ≤ 1 := fun j ↦ by
    dsimp [z]
    rw [show 2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ) =
      ((2 * Real.pi * (k j : ℝ) * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hzw : ∀ j, ‖z j - w j‖ ≤ lowFreqTailConst α * (2 : ℝ) ^ (-(N : ℝ)) := fun j ↦
    (norm_fourierJacobi1D_tail_le hα hN (hk j) (mem_unitCube_iff.mp hx j)).trans_eq (by
      rw [lowFreqTailConst_def])
  have h2_le : (2 : ℝ) ^ (-(N : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hw : ∀ j, ‖w j‖ ≤ 1 + lowFreqTailConst α := fun j ↦ by
    have htri : ‖w j‖ ≤ ‖z j‖ + ‖z j - w j‖ := by
      simpa [sub_eq_add_neg, norm_neg] using norm_sub_le (z j) (z j - w j)
    have h1 := mul_le_mul_of_nonneg_left h2_le (lowFreqTailConst_nonneg α)
    rw [mul_one] at h1
    linarith [hz j, hzw j]
  exact (norm_prod_sub_prod_le z w (by linarith [lowFreqTailConst_nonneg α])
    (by positivity [lowFreqTailConst_nonneg α]) hz hw hzw).trans_eq (by ring)

/-- Exponential tail constant controlling `1D` Fourier–Jacobi mode projection error on the
extended range `|k| ≤ 3 N / (5 π)`. -/
def midFreqTailConst (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) *
    Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) ^ 2

theorem midFreqTailConst_def (α : ℝ) :
    midFreqTailConst α =
      (2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) *
        Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1)) *
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) ^ 2 := by
  rfl

/-- Nonnegativity of `midFreqTailConst α`. -/
lemma midFreqTailConst_nonneg (α : ℝ) : 0 ≤ midFreqTailConst α := by
  rw [midFreqTailConst_def]; positivity

private lemma norm_fourierJacobi1D_mid_tail_le {α : ℝ} (hα : -1 / 2 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    {k : ℤ} (hk : |(k : ℝ)| ≤ 3 * (N : ℝ) / (5 * Real.pi)) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) -
        ∑ m ∈ Finset.range (N + 1),
          fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m y : ℝ) : ℂ)‖ ≤
      midFreqTailConst α * (15 / 16 : ℝ) ^ N := by
  set Cα : ℝ := Real.sqrt (8 * (α + 1) / ProbabilityTheory.beta (α + 1) (α + 1))
  set Sα : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n
  have hhas := hasSum_fourierJacobi1D hα k hy
  have hsub : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) -
      ∑ m ∈ Finset.range (N + 1),
        fourierJacobiCoeff1D α k m * ((normShiftedJacobi α m y : ℝ) : ℂ) =
      ∑' n : ℕ, fourierJacobiCoeff1D α k (n + (N + 1)) *
        ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ) := by
    have hsplit := hhas.summable.sum_add_tsum_nat_add (N + 1)
    rw [hhas.tsum_eq] at hsplit; rw [← hsplit]; ring
  rw [hsub]
  have hsumm_base : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) :=
    summable_rpow_mul_base (by norm_num) (by norm_num) (α + 1 / 2)
  have hN_bound : ((N : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ N ≤ Sα :=
    hsumm_base.le_tsum N fun _ _ ↦ by positivity
  let c : ℝ := 3 * Real.exp 1 / 5
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc_half_le : c / 2 ≤ 5 / 6 := by
    dsimp [c]
    linarith [Real.exp_one_lt_d9]
  have hterm : ∀ n : ℕ, ‖fourierJacobiCoeff1D α k (n + (N + 1)) *
      ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (15 / 16 : ℝ) ^ N) *
        (((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) := fun n ↦ by
    have hk_m : |(k : ℝ)| ≤ ((n + (N + 1) : ℕ) : ℝ) / (c⁻¹ * Real.exp 1 * Real.pi) := by
      have hcinv : c⁻¹ * Real.exp 1 * Real.pi = 5 * Real.pi / 3 := by
        dsimp [c]; field_simp [(Real.exp_pos 1).ne']
      rw [hcinv]
      calc |(k : ℝ)| ≤ 3 * (N : ℝ) / (5 * Real.pi) := hk
        _ = (N : ℝ) / (5 * Real.pi / 3) := by ring
        _ ≤ ((n + (N + 1) : ℕ) : ℝ) / (5 * Real.pi / 3) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
    have hpow_le : (((n + (N + 1) : ℕ) : ℝ) + 1) ^ (α + 1 / 2) ≤
        (2 : ℝ) ^ (α + 1 / 2) * ((N : ℝ) + 1) ^ (α + 1 / 2) * ((n : ℝ) + 1) ^ (α + 1 / 2) := by
      have h1 : (((n + (N + 1) : ℕ) : ℝ) + 1) ≤ (2 : ℝ) * ((N : ℝ) + 1) * ((n : ℝ) + 1) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, (Nat.one_le_cast (α := ℝ)).mpr hN]
      calc _ ≤ ((2 : ℝ) * ((N : ℝ) + 1) * ((n : ℝ) + 1)) ^ (α + 1 / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
    have hbase_le : (c / 2) ^ (n + (N + 1)) ≤
        (8 / 9 : ℝ) ^ N * (15 / 16 : ℝ) ^ N * (8 / 9 : ℝ) ^ n := by
      have h1 : (c / 2) ^ (n + (N + 1)) ≤ (5 / 6 : ℝ) ^ (n + (N + 1)) :=
        pow_le_pow_left₀ (by positivity) hc_half_le _
      have h56 : (5 / 6 : ℝ) ^ (n + (N + 1)) =
          (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ n) := by
        rw [pow_add, pow_succ]; ring
      have h56N : (5 / 6 : ℝ) ^ N = (8 / 9 : ℝ) ^ N * (15 / 16 : ℝ) ^ N := by
        rw [← mul_pow]; congr 1; norm_num
      have h56n : (5 / 6 : ℝ) ^ n ≤ (8 / 9 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      calc (c / 2) ^ (n + (N + 1))
          ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ n) := h1.trans_eq h56
        _ ≤ 1 * ((8 / 9 : ℝ) ^ N * (15 / 16 : ℝ) ^ N * (8 / 9 : ℝ) ^ n) := by
            rw [h56N]
            exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left h56n (by positivity))
              (by positivity) zero_le_one
        _ = _ := one_mul _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_fourierJacobiCoeff1D_le_exp_base hα (by omega) hc0 hk_m
    have h2 := norm_normShiftedJacobi_le hα (n + (N + 1)) hy
    calc ‖fourierJacobiCoeff1D α k (n + (N + 1))‖ * |normShiftedJacobi α (n + (N + 1)) y|
        ≤ (Real.exp (37 / 24) * (c / 2) ^ (n + (N + 1))) *
            (Cα * (((n + (N + 1) : ℕ) : ℝ) + 1) ^ (α + 1 / 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (Real.exp (37 / 24) * ((8 / 9 : ℝ) ^ N * (15 / 16 : ℝ) ^ N * (8 / 9 : ℝ) ^ n)) *
            (Cα * ((2 : ℝ) ^ (α + 1 / 2) * ((N : ℝ) + 1) ^ (α + 1 / 2) *
              ((n : ℝ) + 1) ^ (α + 1 / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα *
            (((N : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ N) * (15 / 16 : ℝ) ^ N) *
            (((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) := by ring
      _ ≤ ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (15 / 16 : ℝ) ^ N) *
            (((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_bound (by positivity))
            (by positivity)
  have hsum_rhs := hsumm_base.mul_left
    ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (15 / 16 : ℝ) ^ N)
  have hle : ‖∑' n : ℕ, fourierJacobiCoeff1D α k (n + (N + 1)) *
      ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα * (15 / 16 : ℝ) ^ N) * Sα := by
    calc _ ≤ ∑' n : ℕ, ‖fourierJacobiCoeff1D α k (n + (N + 1)) *
            ((normShiftedJacobi α (n + (N + 1)) y : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, ((2 : ℝ) ^ (α + 1 / 2) * Real.exp (37 / 24) * Cα * Sα *
            (15 / 16 : ℝ) ^ N) * (((n : ℝ) + 1) ^ (α + 1 / 2) * (8 / 9 : ℝ) ^ n) :=
          (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_rhs
      _ = _ := by rw [tsum_mul_left]
  refine hle.trans_eq ?_; rw [midFreqTailConst_def]; dsimp [Cα, Sα]; ring

/-- Exponential bound on the degree-`N` Jacobi projection error of a periodic Fourier mode
`Re(c * e^{2π i k · x})` on `[0, 1]^d` in the extended range `|k_j| ≤ 3 N / (5 π)`. -/
lemma abs_boxChar_mul_sub_jacobiProj_mid_le {d : ℕ} {α : ℝ} (hα : -1 / 2 ≤ α) {N : ℕ}
    (hN : 1 ≤ N) (c : ℂ) {k : Fin d → ℤ}
    (hk : ∀ j : Fin d, |(k j : ℝ)| ≤ 3 * (N : ℝ) / (5 * Real.pi))
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    |(c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k x).re -
        jacobiProj d α N
          (fun y ↦ (c * PeriodicBox.boxChar (zeroVec d) (unitLen d) k y).re) x| ≤
      ‖c‖ * ((d : ℝ) * (1 + midFreqTailConst α) ^ d * midFreqTailConst α *
        (15 / 16 : ℝ) ^ N) := by
  have hα_gt : -1 < α := by linarith
  rw [jacobiProj_real_boxChar_mul_eq hα_gt N c k x, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, boxChar_eq_prod_1d]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  let z : Fin d → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ))
  let w : Fin d → ℂ := fun j ↦ ∑ m ∈ Finset.range (N + 1),
    fourierJacobiCoeff1D α (k j) m * ((normShiftedJacobi α m (x j) : ℝ) : ℂ)
  have hz : ∀ j, ‖z j‖ ≤ 1 := fun j ↦ by
    dsimp [z]
    rw [show 2 * Real.pi * Complex.I * (k j : ℂ) * (x j : ℂ) =
      ((2 * Real.pi * (k j : ℝ) * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hzw : ∀ j, ‖z j - w j‖ ≤ midFreqTailConst α * (15 / 16 : ℝ) ^ N := fun j ↦
    norm_fourierJacobi1D_mid_tail_le hα hN (hk j) (mem_unitCube_iff.mp hx j)
  have hpow_le : (15 / 16 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw : ∀ j, ‖w j‖ ≤ 1 + midFreqTailConst α := fun j ↦ by
    have htri : ‖w j‖ ≤ ‖z j‖ + ‖z j - w j‖ := by
      simpa [sub_eq_add_neg, norm_neg] using norm_sub_le (z j) (z j - w j)
    have h1 := mul_le_mul_of_nonneg_left hpow_le (midFreqTailConst_nonneg α)
    rw [mul_one] at h1
    linarith [hz j, hzw j]
  exact (norm_prod_sub_prod_le z w (by linarith [midFreqTailConst_nonneg α])
    (by positivity [midFreqTailConst_nonneg α]) hz hw hzw).trans_eq (by ring)

end Papers.arxiv_2202_01283
