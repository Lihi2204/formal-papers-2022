module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2 (Basic Concepts) and Section 3 (Simple Extensions)

Formalizes Section 2 (*Basic concepts*, `gauss.tex` lines 84–146) and Section 3 (*Simple
extensions*, `gauss.tex` lines 147–191) of Dmitri Martila and Stefan Groote, *Evaluation of the
Gauss integral* (`arXiv:2202.12394v1`): 2D square Fubini factorization of $P^2(t)$, polar disk
evaluation $I^2(R) = 1 - e^{-R^2/2}$ and monotonicity, inscribed/circumscribed disk-square
inclusions, effective width $k(t) \in (1, \sqrt{4/\pi}) \subset (1, \sqrt{2})$, Pólya bounds
$P_m(t) < P(t) < P_M(t)$, Shenton's (1954) bounds and range comparison, and $N$-exponential
approximations for $N \in \{1, 2, 3\}$ and general $N \ge 1$.
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal Topology

/-! ### Section 2: 2D Square Integral and Fubini Factorization (`gauss.tex` lines 97–102) -/

/-- Double interval integral formula for $P^2(t)$ (`gauss.tex` lines 99–100). -/
theorem gaussProb_sq_eq_double_integral (t : ℝ) : gaussProb t ^ 2 =
    (2 * Real.pi)⁻¹ * ∫ x in -t..t, ∫ y in -t..t, Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
  set I : ℝ := ∫ x in -t..t, exp (-x ^ 2 / 2)
  have hI : (∫ x in -t..t, ∫ y in -t..t, exp (-(x ^ 2 + y ^ 2) / 2)) = I * I := by
    have hinner : ∀ x : ℝ, (∫ y in -t..t, exp (-(x ^ 2 + y ^ 2) / 2)) = exp (-x ^ 2 / 2) * I :=
      fun x ↦ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [← exp_add]; congr 1; ring
    simp_rw [hinner, intervalIntegral.integral_mul_const]; rfl
  rw [hI, gaussProb_eq_inv_sqrt_two_pi_mul_integral, mul_pow, inv_pow,
    sq_sqrt (by positivity : 0 ≤ 2 * π), sq]

/-- Set integral representation $P^2(t) = \int_{[-t, t]^2} \rho_2(p)\,dp$ (`gauss.tex` line 99). -/
theorem gaussProb_sq_eq_setIntegral_integrationSquare {t : ℝ} (ht : 0 ≤ t) :
    gaussProb t ^ 2 = ∫ p in integrationSquare t, gaussDensity2D p := by
  have h1D : gaussProb t = ∫ x in Icc (-t) t, stdNormalDensity x := by
    rw [gaussProb_def, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  simp_rw [integrationSquare_def, gaussDensity2D_eq_mul_stdNormalDensity]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul stdNormalDensity stdNormalDensity, ← h1D, sq]

/-! ### Section 2: Polar Coordinate Disk Integral $I^2(R) = 1 - e^{-R^2/2}$ (`gauss.tex` Eq. (5)) -/

/-- Radial Gaussian integral $\int_0^R e^{-r^2/2} r\,dr = I^2(R)$ (`gauss.tex` line 113). -/
theorem polar_radial_integral_eq_diskIntegralSq (R : ℝ) :
    (∫ r in (0 : ℝ)..R, Real.exp (-r ^ 2 / 2) * r) = diskIntegralSq R := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun u : ℝ ↦ -exp (-u ^ 2 / 2)) (exp (-r ^ 2 / 2) * r) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-r) r :=
      (((hasDerivAt_pow 2 r).fun_neg).div_const 2).congr_deriv (by ring)
    exact h1.exp.fun_neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 R), diskIntegralSq_def]; simp; ring

/-- Polar double integral formula for $I^2(R)$ (`gauss.tex` lines 112–113). -/
theorem polar_double_integral_eq_diskIntegralSq (R : ℝ) :
    (2 * Real.pi)⁻¹ *
        (∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, Real.exp (-r ^ 2 / 2) * r) =
      diskIntegralSq R := by
  rw [polar_radial_integral_eq_diskIntegralSq, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]

private lemma measurableSet_integrationDisk (R : ℝ) : MeasurableSet (integrationDisk R) := by
  rw [integrationDisk_def]; exact (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- Planar Gaussian integral over `integrationDisk R` ($R \ge 0$) equals $I^2(R)$ (Eq. (5)). -/
theorem setIntegral_integrationDisk_gaussDensity2D {R : ℝ} (hR : 0 ≤ R) :
    (∫ p in integrationDisk R, gaussDensity2D p) = diskIntegralSq R := by
  rw [← integral_indicator (measurableSet_integrationDisk R), ← integral_comp_polarCoord_symm,
    ← integral_indicator polarCoord.open_target.measurableSet]
  have hind : polarCoord.target.indicator
      (fun p : ℝ × ℝ ↦ p.1 • (integrationDisk R).indicator gaussDensity2D (polarCoord.symm p)) =
      (Ioc 0 R ×ˢ Ioo (-π) π).indicator
        (fun p : ℝ × ℝ ↦ (exp (-p.1 ^ 2 / 2) * p.1) * (2 * π)⁻¹) := by
    ext ⟨r, φ⟩; rw [polarCoord_target]
    have hrad : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq φ
    by_cases hφ : φ ∈ Ioo (-π) π
    · by_cases hr0 : 0 < r
      · have hdisk : polarCoord.symm (r, φ) ∈ integrationDisk R ↔ r ≤ R := by
          rw [mem_integrationDisk_iff, polarCoord_symm_apply, hrad, sq_le_sq,
            abs_of_pos hr0, abs_of_nonneg hR]
        have ht : (r, φ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := ⟨hr0, hφ⟩
        by_cases hrR : r ≤ R
        · have hs : (r, φ) ∈ Ioc 0 R ×ˢ Ioo (-π) π := ⟨⟨hr0, hrR⟩, hφ⟩
          rw [indicator_of_mem ht, indicator_of_mem hs, indicator_of_mem (hdisk.mpr hrR)]
          simp only [polarCoord_symm_apply, gaussDensity2D_def, hrad, smul_eq_mul]; ring
        · have hns : (r, φ) ∉ Ioc 0 R ×ˢ Ioo (-π) π := fun h ↦ hrR h.1.2
          rw [indicator_of_mem ht, indicator_of_notMem hns,
            indicator_of_notMem (mt hdisk.mp hrR), smul_zero]
      · have hnt : (r, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := fun h ↦ hr0 h.1
        have hns : (r, φ) ∉ Ioc 0 R ×ˢ Ioo (-π) π := fun h ↦ hr0 h.1.1
        rw [indicator_of_notMem hnt, indicator_of_notMem hns]
    · have hnt : (r, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := fun h ↦ hφ h.2
      have hns : (r, φ) ∉ Ioc 0 R ×ˢ Ioo (-π) π := fun h ↦ hφ h.2
      rw [indicator_of_notMem hnt, indicator_of_notMem hns]
  rw [hind, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ exp (-r ^ 2 / 2) * r) (fun _ : ℝ ↦ (2 * π)⁻¹),
    ← intervalIntegral.integral_of_le hR, polar_radial_integral_eq_diskIntegralSq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul,
    mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), mul_one]

/-- Strict monotonicity of $I^2(R) = 1 - e^{-R^2/2}$ on $[0, \infty)$ (`gauss.tex` line 115). -/
theorem strictMonoOn_diskIntegralSq : StrictMonoOn diskIntegralSq (Set.Ici 0) :=
  fun a ha b hb hab ↦ by
    rw [diskIntegralSq_def, diskIntegralSq_def, sub_lt_sub_iff_left, exp_lt_exp]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb]
    linarith

/-- Strict monotonicity of $I(R) = \sqrt{1 - e^{-R^2/2}}$ on $[0, \infty)$ (line 115). -/
theorem strictMonoOn_diskIntegral : StrictMonoOn diskIntegral (Set.Ici 0) := fun a ha b hb hab ↦ by
  rw [diskIntegral_def, diskIntegral_def, ← diskIntegralSq_def, ← diskIntegralSq_def]
  exact sqrt_lt_sqrt (diskIntegralSq_nonneg a) (strictMonoOn_diskIntegralSq ha hb hab)

/-! ### Section 2: Disk-Square Inclusions, Effective Width, and Pólya Bounds (Eqs. (6)–(7)) -/

/-- The inscribed disk of radius $t \ge 0$ is contained in $[-t, t]^2$ (`gauss.tex` Fig. 1(A)). -/
theorem integrationDisk_subset_integrationSquare {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk t ⊆ integrationSquare t := fun p hp ↦ by
  rw [mem_integrationDisk_iff] at hp; rw [mem_integrationSquare_iff]
  have h1 : |p.1| ≤ t := by
    have hsq : p.1 ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg p.2]
    rwa [sq_le_sq, abs_of_nonneg ht] at hsq
  have h2 : |p.2| ≤ t := by
    have hsq : p.2 ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg p.1]
    rwa [sq_le_sq, abs_of_nonneg ht] at hsq
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- The square $[-t, t]^2$ is contained in the circumscribed disk of radius $\sqrt{2}\,t$. -/
theorem integrationSquare_subset_integrationDisk_sqrt_two (t : ℝ) :
    integrationSquare t ⊆ integrationDisk (Real.sqrt 2 * t) := fun p hp ↦ by
  rw [mem_integrationSquare_iff] at hp; rw [mem_integrationDisk_iff, mul_pow, sq_sqrt zero_le_two]
  have ht : 0 ≤ t := by linarith [hp.1.1, hp.1.2]
  have h1 : p.1 ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact abs_le.mpr hp.1)
  have h2 : p.2 ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact abs_le.mpr hp.2)
  linarith

private lemma cos_pos_of_mem_Icc_pi_div_four {φ : ℝ} (hφ : φ ∈ Icc 0 (π / 4)) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩

private lemma two_mul_cos_sq_ne_zero {φ : ℝ} (hφ : φ ∈ Icc 0 (π / 4)) : 2 * cos φ ^ 2 ≠ 0 :=
  mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_pos_of_mem_Icc_pi_div_four hφ).ne')

private lemma integral_inv_cos_sq_pi_div_four : (∫ φ in (0 : ℝ)..(π / 4), (cos φ ^ 2)⁻¹) = 1 := by
  have h04 : (0 : ℝ) ≤ π / 4 := by positivity
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (π / 4), HasDerivAt tan ((cos φ ^ 2)⁻¹) φ := fun φ hφ ↦ by
    rw [uIcc_of_le h04] at hφ
    simpa [one_div] using hasDerivAt_tan (cos_pos_of_mem_Icc_pi_div_four hφ).ne'
  have hcont : ContinuousOn (fun φ : ℝ ↦ (cos φ ^ 2)⁻¹) (uIcc 0 (π / 4)) := by
    rw [uIcc_of_le h04]; exact ContinuousOn.inv₀ (by fun_prop)
      fun φ hφ ↦ pow_ne_zero 2 (cos_pos_of_mem_Icc_pi_div_four hφ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    tan_pi_div_four, tan_zero, sub_zero]

private lemma gaussProb_sq_eq_polar_sector (t : ℝ) :
    gaussProb t ^ 2 = 1 - (4 / π) * ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
  set F : ℝ → ℝ → ℝ := fun s φ ↦ s * (cos φ ^ 2)⁻¹ * exp (-s ^ 2 / (2 * cos φ ^ 2))
  set E : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, exp (-x ^ 2 / 2)
  have h04 : (0 : ℝ) ≤ π / 4 := by positivity
  have hbell_cont : Continuous (fun x : ℝ ↦ exp (-x ^ 2 / 2)) := by fun_prop
  have hE_deriv : ∀ u : ℝ, HasDerivAt E (exp (-u ^ 2 / 2)) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hbell_cont.intervalIntegrable 0 u)
      hbell_cont.stronglyMeasurable.stronglyMeasurableAtFilter hbell_cont.continuousAt
  have hE0 : E 0 = 0 := intervalIntegral.integral_same
  have hcos_ne : ∀ p ∈ uIcc 0 t ×ˢ uIcc 0 (π / 4), cos p.2 ^ 2 ≠ 0 := by
    intro p hp; have hp2 := hp.2; rw [uIcc_of_le h04] at hp2
    exact pow_ne_zero 2 (cos_pos_of_mem_Icc_pi_div_four hp2).ne'
  have hF_cont : ContinuousOn F.uncurry (uIcc 0 t ×ˢ uIcc 0 (π / 4)) := by
    change ContinuousOn
      (fun p : ℝ × ℝ ↦ p.1 * (cos p.2 ^ 2)⁻¹ * exp (-p.1 ^ 2 / (2 * cos p.2 ^ 2)))
      (uIcc 0 t ×ˢ uIcc 0 (π / 4))
    exact ContinuousOn.mul (ContinuousOn.mul continuousOn_fst
      (ContinuousOn.inv₀ (by fun_prop) hcos_ne)) (ContinuousOn.rexp
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp ↦ mul_ne_zero two_ne_zero (hcos_ne p hp)))
  have hF_int : IntegrableOn F.uncurry (uIoc 0 t ×ˢ uIoc 0 (π / 4)) :=
    (hF_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hinner_s : ∀ φ ∈ uIcc (0 : ℝ) (π / 4),
      (∫ s in (0 : ℝ)..t, F s φ) = 1 - exp (-t ^ 2 / (2 * cos φ ^ 2)) := fun φ _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -exp (-u ^ 2 / (2 * cos φ ^ 2))) (F s φ) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * cos φ ^ 2)) (-s * (cos φ ^ 2)⁻¹) s :=
        (((hasDerivAt_pow 2 s).fun_neg).div_const (2 * cos φ ^ 2)).congr_deriv (by ring)
      exact h1.exp.fun_neg.congr_deriv (by dsimp only [F]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by dsimp only [F]; fun_prop) 0 t)]; simp; ring
  have hinner_φ : ∀ s : ℝ, (∫ φ in (0 : ℝ)..(π / 4), F s φ) = exp (-s ^ 2 / 2) * E s := fun s ↦ by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) (π / 4),
        HasDerivAt (fun θ ↦ exp (-s ^ 2 / 2) * E (s * tan θ)) (F s φ) φ := by
      intro φ hφ; rw [uIcc_of_le h04] at hφ
      have hcos : cos φ ≠ 0 := (cos_pos_of_mem_Icc_pi_div_four hφ).ne'
      have htan : HasDerivAt (fun θ ↦ s * tan θ) (s * (cos φ ^ 2)⁻¹) φ := by
        simpa [one_div] using (hasDerivAt_tan hcos).const_mul s
      refine (((hE_deriv (s * tan φ)).comp φ htan).const_mul (exp (-s ^ 2 / 2))).congr_deriv ?_
      dsimp only [F]
      have htrig : 1 + tan φ ^ 2 = (cos φ ^ 2)⁻¹ := by
        rw [tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
          cos_sq_add_sin_sq, one_div]
      have hexp :
          exp (-s ^ 2 / 2) * exp (-(s * tan φ) ^ 2 / 2) = exp (-s ^ 2 / (2 * cos φ ^ 2)) := by
        rw [← exp_add]; congr 1
        calc -s ^ 2 / 2 + -(s * tan φ) ^ 2 / 2 = -s ^ 2 / 2 * (1 + tan φ ^ 2) := by ring
          _ = -s ^ 2 / (2 * cos φ ^ 2) := by rw [htrig]; ring
      linear_combination (s * (cos φ ^ 2)⁻¹) * hexp
    have hcont : ContinuousOn (F s) (uIcc 0 (π / 4)) := by
      rw [uIcc_of_le h04]; dsimp only [F]
      exact ContinuousOn.mul (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop)
          fun φ hφ ↦ pow_ne_zero 2 (cos_pos_of_mem_Icc_pi_div_four hφ).ne'))
        (ContinuousOn.rexp (ContinuousOn.div continuousOn_const (by fun_prop)
          fun φ hφ ↦ two_mul_cos_sq_ne_zero hφ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      tan_pi_div_four, tan_zero, mul_one, mul_zero, hE0, mul_zero, sub_zero]
  have houter_s : (∫ s in (0 : ℝ)..t, exp (-s ^ 2 / 2) * E s) = (1 / 2 : ℝ) * E t ^ 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ (1 / 2 : ℝ) * E u ^ 2) (exp (-s ^ 2 / 2) * E s) s :=
      fun s _ ↦ (((hE_deriv s).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hE_cont : Continuous E := Differentiable.continuous fun u ↦ (hE_deriv u).differentiableAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 t), hE0]; ring
  have hP_E : gaussProb t ^ 2 = (4 / π) * ((1 / 2 : ℝ) * E t ^ 2) := by
    have hc : (∫ x in (0 : ℝ)..t, stdNormalDensity x) = (sqrt (2 * π))⁻¹ * E t := by
      dsimp only [E]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
    rw [gaussProb_eq_two_mul_integral_zero, hc, ← mul_assoc, mul_pow, mul_pow, inv_pow,
      sq_sqrt (by positivity : 0 ≤ 2 * π)]; ring
  have hswap := intervalIntegral_intervalIntegral_swap hF_int
  simp_rw [hinner_φ] at hswap; rw [houter_s] at hswap
  have hrhs : (∫ φ in (0 : ℝ)..(π / 4), ∫ s in (0 : ℝ)..t, F s φ) =
      π / 4 - ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
    rw [intervalIntegral.integral_congr hinner_s]
    have hexp_cont :
        ContinuousOn (fun φ : ℝ ↦ exp (-t ^ 2 / (2 * cos φ ^ 2))) (uIcc 0 (π / 4)) := by
      rw [uIcc_of_le h04]; exact ContinuousOn.rexp (ContinuousOn.div continuousOn_const
        (by fun_prop) fun φ hφ ↦ two_mul_cos_sq_ne_zero hφ)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hexp_cont.intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have h4pi : (4 / π) * (π / 4) = 1 := by field_simp [pi_pos.ne']
  rw [hP_E, hswap, hrhs, mul_sub, h4pi]

/-- Strict lower bound $P_m(t) = \sqrt{1 - e^{-t^2/2}} < P(t)$ for $t > 0$ (`gauss.tex` Eq. (7)). -/
theorem lowerBoundPm_lt_gaussProb {t : ℝ} (ht : 0 < t) : lowerBoundPm t < gaussProb t := by
  have h04 : (0 : ℝ) < π / 4 := by positivity
  have hcont_lhs : ContinuousOn (fun φ : ℝ ↦ exp (-t ^ 2 / (2 * cos φ ^ 2))) (Icc 0 (π / 4)) :=
    ContinuousOn.rexp (ContinuousOn.div continuousOn_const (by fun_prop)
      fun φ hφ ↦ two_mul_cos_sq_ne_zero hφ)
  have hlt_int : (∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2))) <
      ∫ _φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / 2) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h04
      hcont_lhs continuousOn_const (fun φ hφ ↦ ?_) ⟨π / 4, right_mem_Icc.mpr h04.le, ?_⟩
    · rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hcos_pos : 0 < cos φ := cos_pos_of_mem_Icc_pi_div_four ⟨hφ.1.le, hφ.2⟩
      have hcos_sq : cos φ ^ 2 ≤ 1 := by nlinarith [cos_le_one φ, neg_one_le_cos φ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · rw [exp_lt_exp, cos_pi_div_four, div_pow, sq_sqrt zero_le_two]; linarith [sq_pos_of_pos ht]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlt_int
  have hmul := mul_lt_mul_of_pos_left hlt_int (by positivity : (0 : ℝ) < 4 / π)
  have h4pi : (4 / π) * (π / 4 * exp (-t ^ 2 / 2)) = exp (-t ^ 2 / 2) := by field_simp [pi_pos.ne']
  rw [h4pi] at hmul
  have h0 : 0 ≤ 1 - exp (-t ^ 2 / 2) := by rw [← diskIntegralSq_def]; exact diskIntegralSq_nonneg t
  rw [lowerBoundPm_def, ← sqrt_sq (gaussProb_nonneg ht.le)]
  exact sqrt_lt_sqrt h0 (by rw [gaussProb_sq_eq_polar_sector]; linarith)

/-- Strict lower disk bound $I(t) < P(t)$ for $t > 0$ (`gauss.tex` line 117, Fig. 1(A)). -/
theorem diskIntegral_lt_gaussProb {t : ℝ} (ht : 0 < t) : diskIntegral t < gaussProb t := by
  rw [← lowerBoundPm_eq_diskIntegral]
  exact lowerBoundPm_lt_gaussProb ht

/-- Pólya's upper bound $P(t) < P_M(t) = \sqrt{1 - e^{-(2/\pi)t^2}}$ for $t > 0$ (Eq. (7)). -/
theorem gaussProb_lt_upperBoundPM {t : ℝ} (ht : 0 < t) : gaussProb t < upperBoundPM t := by
  have h04 : (0 : ℝ) < π / 4 := by positivity
  set g : ℝ → ℝ := fun φ ↦ 1 + t ^ 2 * (2 / π - (2 * cos φ ^ 2)⁻¹)
  have hg_cont : ContinuousOn g (Icc 0 (π / 4)) :=
    ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub continuousOn_const
        (ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ two_mul_cos_sq_ne_zero hφ)))
  have hcos_inv_cont : ContinuousOn (fun φ : ℝ ↦ (cos φ ^ 2)⁻¹) (uIcc 0 (π / 4)) := by
    rw [uIcc_of_le h04.le]; exact ContinuousOn.inv₀ (by fun_prop)
      fun φ hφ ↦ pow_ne_zero 2 (cos_pos_of_mem_Icc_pi_div_four hφ).ne'
  have hg_int : (∫ φ in (0 : ℝ)..(π / 4), g φ) = π / 4 := by
    calc (∫ φ in (0 : ℝ)..(π / 4), g φ)
        = (∫ _φ in (0 : ℝ)..(π / 4), (1 + t ^ 2 * (2 / π))) -
            (t ^ 2 / 2) * ∫ φ in (0 : ℝ)..(π / 4), (cos φ ^ 2)⁻¹ := by
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub intervalIntegrable_const
              (hcos_inv_cont.intervalIntegrable.const_mul (t ^ 2 / 2))]
          exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp only [g]; ring
      _ = π / 4 := by
          rw [integral_inv_cos_sq_pi_div_four, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul]; field_simp [pi_pos.ne']; ring
  have hexp_cont : ContinuousOn (fun φ : ℝ ↦ exp (t ^ 2 * (2 / π - (2 * cos φ ^ 2)⁻¹)))
      (Icc 0 (π / 4)) :=
    ContinuousOn.rexp (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
      (ContinuousOn.inv₀ (by fun_prop) fun φ hφ ↦ two_mul_cos_sq_ne_zero hφ)))
  have hlt_int : (∫ φ in (0 : ℝ)..(π / 4), g φ) <
      ∫ φ in (0 : ℝ)..(π / 4), exp (t ^ 2 * (2 / π - (2 * cos φ ^ 2)⁻¹)) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h04
      hg_cont hexp_cont (fun φ _ ↦ ?_) ⟨0, left_mem_Icc.mpr h04.le, ?_⟩
    · dsimp only [g]; linarith [add_one_le_exp (t ^ 2 * (2 / π - (2 * cos φ ^ 2)⁻¹))]
    · dsimp only [g]
      have hne : t ^ 2 * (2 / π - (2 * cos 0 ^ 2)⁻¹) ≠ 0 := by
        rw [cos_zero, one_pow, mul_one]
        refine mul_ne_zero (sq_pos_of_pos ht).ne' (sub_ne_zero.mpr (ne_of_gt ?_))
        rw [inv_eq_one_div, div_lt_div_iff₀ two_pos pi_pos]; linarith [pi_lt_four]
      linarith [add_one_lt_exp hne]
  rw [hg_int] at hlt_int
  have hfactor : (∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2))) =
      exp (-(2 / π) * t ^ 2) *
        ∫ φ in (0 : ℝ)..(π / 4), exp (t ^ 2 * (2 / π - (2 * cos φ ^ 2)⁻¹)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by rw [← exp_add]; congr 1; ring
  have hmul : exp (-(2 / π) * t ^ 2) <
      (4 / π) * ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
    rw [hfactor]
    have h1 := mul_lt_mul_of_pos_left hlt_int
      (by positivity : 0 < (4 / π) * exp (-(2 / π) * t ^ 2))
    have h2 : (4 / π) * exp (-(2 / π) * t ^ 2) * (π / 4) = exp (-(2 / π) * t ^ 2) := by
      field_simp [pi_pos.ne']
    linarith
  rw [upperBoundPM_def, ← sqrt_sq (gaussProb_nonneg ht.le)]
  exact sqrt_lt_sqrt (sq_nonneg _) (by rw [gaussProb_sq_eq_polar_sector]; linarith)

/-- For $t > 0$, $P_M(t) < I(\sqrt{2}\,t)$ since $2 / \pi < 1$ (`gauss.tex` lines 117–129). -/
theorem upperBoundPM_lt_diskIntegral_sqrt_two {t : ℝ} (ht : 0 < t) :
    upperBoundPM t < diskIntegral (Real.sqrt 2 * t) := by
  rw [upperBoundPM_def, diskIntegral_def, mul_pow, sq_sqrt zero_le_two]
  have h2pi : 2 / π < 1 := (div_lt_one pi_pos).mpr (by linarith [pi_gt_three])
  have hexp_lt : exp (-(2 * t ^ 2) / 2) < exp (-(2 / π) * t ^ 2) :=
    exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos ht])
  have hnonneg : 0 ≤ 1 - exp (-(2 / π) * t ^ 2) := by
    rw [sub_nonneg, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(by positivity : 0 ≤ 2 / π)]) (sq_nonneg t)
  exact sqrt_lt_sqrt hnonneg (by linarith)

/-- For $t > 0$, $P(t) < I(\sqrt{2}\,t)$ (`gauss.tex` line 117). -/
theorem gaussProb_lt_diskIntegral_sqrt_two {t : ℝ} (ht : 0 < t) :
    gaussProb t < diskIntegral (Real.sqrt 2 * t) :=
  (gaussProb_lt_upperBoundPM ht).trans (upperBoundPM_lt_diskIntegral_sqrt_two ht)

private lemma one_sub_gaussProb_sq_pos (t : ℝ) : 0 < 1 - gaussProb t ^ 2 := by
  have hsq : gaussProb t ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using abs_gaussProb_lt_one t)
  linarith

private lemma log_one_sub_gaussProb_sq_nonpos (t : ℝ) : log (1 - gaussProb t ^ 2) ≤ 0 :=
  log_nonpos (one_sub_gaussProb_sq_pos t).le (by linarith [sq_nonneg (gaussProb t)])

private lemma effectiveWidth_sq_mul_sq {t : ℝ} (ht : t ≠ 0) :
    effectiveWidth t ^ 2 * t ^ 2 / 2 = -log (1 - gaussProb t ^ 2) := by
  have hnonneg : 0 ≤ -2 * log (1 - gaussProb t ^ 2) := by
    linarith [log_one_sub_gaussProb_sq_nonpos t]
  rw [effectiveWidth_def, div_pow, sq_sqrt hnonneg, sq_abs,
    div_mul_cancel₀ _ (pow_ne_zero 2 ht)]; ring

private lemma gaussProb_abs_sq (t : ℝ) : gaussProb |t| ^ 2 = gaussProb t ^ 2 := by
  rcases le_or_gt 0 t with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]

/-- Effective width identity $P(t) = \sqrt{1 - e^{-k(t)^2 t^2 / 2}}$ for $t > 0$ (Eq. (6)). -/
theorem gaussProb_eq_sqrt_effectiveWidth {t : ℝ} (ht : 0 < t) :
    gaussProb t = Real.sqrt (1 - Real.exp (-effectiveWidth t ^ 2 * t ^ 2 / 2)) := by
  have hkey : -effectiveWidth t ^ 2 * t ^ 2 / 2 = log (1 - gaussProb t ^ 2) := by
    linarith [effectiveWidth_sq_mul_sq ht.ne']
  rw [hkey, exp_log (one_sub_gaussProb_sq_pos t), sub_sub_cancel, sqrt_sq (gaussProb_nonneg ht.le)]

/-- For every $t \ne 0$, the effective width satisfies $1 < k(t)$ (`gauss.tex` lines 123–125). -/
theorem one_lt_effectiveWidth {t : ℝ} (ht : t ≠ 0) : 1 < effectiveWidth t := by
  have hP_abs : lowerBoundPm |t| < gaussProb |t| := lowerBoundPm_lt_gaussProb (abs_pos.mpr ht)
  have hlt_sq : 1 - exp (-t ^ 2 / 2) < gaussProb t ^ 2 := by
    rw [lowerBoundPm_def] at hP_abs
    have h0 : 0 ≤ 1 - exp (-|t| ^ 2 / 2) := by
      rw [← diskIntegralSq_def]; exact diskIntegralSq_nonneg |t|
    have h1 := mul_self_lt_mul_self (sqrt_nonneg _) hP_abs
    rw [← sq, ← sq, gaussProb_abs_sq, sq_sqrt h0, sq_abs] at h1; exact h1
  have hlog : log (1 - gaussProb t ^ 2) < -t ^ 2 / 2 := by
    rw [← exp_lt_exp, exp_log (one_sub_gaussProb_sq_pos t)]; linarith
  have hk_nonneg : 0 ≤ effectiveWidth t := by rw [effectiveWidth_def]; positivity
  have hmul : t ^ 2 / 2 < effectiveWidth t ^ 2 * t ^ 2 / 2 := by
    rw [effectiveWidth_sq_mul_sq ht]; linarith
  have habs_lt := sq_lt_sq.mp (by nlinarith [sq_pos_of_ne_zero ht] : 1 ^ 2 < effectiveWidth t ^ 2)
  rwa [abs_one, abs_of_nonneg hk_nonneg] at habs_lt

/-- For every $t \ne 0$, the effective width satisfies $k(t) < \sqrt{4/\pi}$ (line 125). -/
theorem effectiveWidth_lt_sqrt_four_div_pi {t : ℝ} (ht : t ≠ 0) :
    effectiveWidth t < Real.sqrt (4 / Real.pi) := by
  have habs : 0 < |t| := abs_pos.mpr ht
  have hP_abs : gaussProb |t| < upperBoundPM |t| := gaussProb_lt_upperBoundPM habs
  have hPM_nonneg : 0 ≤ 1 - exp (-(2 / π) * t ^ 2) := by
    rw [sub_nonneg, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(by positivity : 0 ≤ 2 / π)]) (sq_nonneg t)
  have hlt_sq : gaussProb t ^ 2 < 1 - exp (-(2 / π) * t ^ 2) := by
    have h1 := mul_self_lt_mul_self (gaussProb_nonneg habs.le) hP_abs
    rw [← sq, ← sq, gaussProb_abs_sq, upperBoundPM_def, sq_abs, sq_sqrt hPM_nonneg] at h1; exact h1
  have hlog : -(2 / π) * t ^ 2 < log (1 - gaussProb t ^ 2) := by
    rw [← exp_lt_exp, exp_log (one_sub_gaussProb_sq_pos t)]; linarith
  have hmul : effectiveWidth t ^ 2 * t ^ 2 / 2 < (4 / π) * t ^ 2 / 2 := by
    rw [effectiveWidth_sq_mul_sq ht]; linarith [show (4 / π) * t ^ 2 / 2 = (2 / π) * t ^ 2 by ring]
  have hk_nonneg : 0 ≤ effectiveWidth t := by rw [effectiveWidth_def]; positivity
  rw [← sqrt_sq hk_nonneg]
  exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_ne_zero ht])

/-- For every $t \ne 0$, the effective width satisfies $k(t) < \sqrt{2}$ (`gauss.tex` line 123). -/
theorem effectiveWidth_lt_sqrt_two {t : ℝ} (ht : t ≠ 0) : effectiveWidth t < Real.sqrt 2 := by
  refine (effectiveWidth_lt_sqrt_four_div_pi ht).trans (sqrt_lt_sqrt (by positivity) ?_)
  rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_three]

/-! ### Section 2: Shenton's (1954) Bounds and Range Comparison (`gauss.tex` lines 131–145) -/

/-- Shenton's (1954) upper bound holds strictly for all $t \in \mathbb{R}$ (line 138). -/
theorem gaussProb_lt_shentonUpper (t : ℝ) : gaussProb t < shentonUpper t := by
  have hq := mul_lt_mul_of_pos_right (ProbabilityTheory.birnbaum_lt_millsRatio t)
    (gaussianPDFReal_pos 0 1 t one_ne_zero)
  rw [← gaussianQ_eq_millsRatio_mul_gaussianPDFReal, ← stdNormalDensity_def,
    stdNormalDensity_apply] at hq
  rw [gaussProb_eq_one_sub_two_mul_gaussianQ, shentonUpper_def]; linarith

private lemma sqrt_two_div_pi_eq_two_mul_inv_sqrt_two_pi :
    sqrt (2 / π) = 2 * (sqrt (2 * π))⁻¹ := by
  have h2pi : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  rw [eq_mul_inv_iff_mul_eq₀ h2pi.ne', ← sqrt_mul (by positivity),
    show (2 / π) * (2 * π) = 2 ^ 2 by field_simp [pi_pos.ne'], sqrt_sq zero_le_two]

/-- Shenton's (1954) lower bound holds strictly for all $t > -1$ (`gauss.tex` line 135), recalled
from `ProbabilityTheory.gaussianQ_lt_szarekWerner`. -/
theorem shentonLower_lt_gaussProb_of_neg_one_lt {t : ℝ} (ht : -1 < t) :
    shentonLower t < gaussProb t := by
  have hq := ProbabilityTheory.gaussianQ_lt_szarekWerner ht
  rw [← stdNormalDensity_def, stdNormalDensity_apply] at hq
  rw [shentonLower_def, gaussProb_eq_one_sub_two_mul_gaussianQ,
    sqrt_two_div_pi_eq_two_mul_inv_sqrt_two_pi]
  have hrew : 4 * ((sqrt (2 * π))⁻¹ * exp (-t ^ 2 / 2)) / (3 * t + sqrt (t ^ 2 + 8)) =
      2 * (sqrt (2 * π))⁻¹ * (exp (-t ^ 2 / 2) / (3 * t + sqrt (t ^ 2 + 8))) * 2 := by ring
  linarith

/-- Shenton's (1954) lower bound holds strictly for all $t \ge 0$ (`gauss.tex` line 135). -/
theorem shentonLower_lt_gaussProb_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    shentonLower t < gaussProb t :=
  shentonLower_lt_gaussProb_of_neg_one_lt (by linarith)

/-- At $t = 0$, Shenton's lower bound satisfies $P_m^{\mathrm{Shenton}}(0) < P(0) = 0$. -/
theorem shentonLower_zero_lt_gaussProb_zero : shentonLower 0 < gaussProb 0 :=
  shentonLower_lt_gaussProb_of_nonneg le_rfl

/-- Closed form of $P_M^{\mathrm{Shenton}}(0) - P_m^{\mathrm{Shenton}}(0)$ (lines 135–141). -/
theorem shentonUpper_zero_sub_shentonLower_zero :
    shentonUpper 0 - shentonLower 0 = Real.sqrt (2 / Real.pi) * (Real.sqrt 2 - 1) := by
  rw [shentonUpper_def, shentonLower_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sub_zero,
    neg_zero, zero_div, exp_zero, mul_one, mul_zero]
  have h4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have h8 : sqrt 8 = 2 * sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq zero_le_two]
  have hdiv : (1 : ℝ) / (2 * sqrt 2) = sqrt 2 / 4 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (sqrt_pos.mpr two_pos).ne') (by norm_num)]
    linear_combination -2 * sq_sqrt zero_le_two
  rw [h4, h8, hdiv, sqrt_two_div_pi_eq_two_mul_inv_sqrt_two_pi]; ring

/-- Certified lower bound $0.330 < P_M^{\mathrm{Shenton}}(0) - P_m^{\mathrm{Shenton}}(0)$. -/
theorem shenton_gap_zero_gt : (0.330 : ℝ) < shentonUpper 0 - shentonLower 0 := by
  rw [shentonUpper_zero_sub_shentonLower_zero]
  have hs2 : (1.4142 : ℝ) < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  nlinarith [sqrt_two_div_pi_gt]

/-- Certified upper bound $P_M^{\mathrm{Shenton}}(0) - P_m^{\mathrm{Shenton}}(0) < 0.331$. -/
theorem shenton_gap_zero_lt : shentonUpper 0 - shentonLower 0 < (0.331 : ℝ) := by
  rw [shentonUpper_zero_sub_shentonLower_zero]
  have hs2 : sqrt 2 < (1.4143 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < sqrt (2 / π) := by positivity
  nlinarith [sqrt_two_div_pi_lt]

private noncomputable def shentonDiffFactor (t : ℝ) : ℝ :=
  4 / (3 * t + sqrt (t ^ 2 + 8)) - 2 / (sqrt (t ^ 2 + 4) + t)

private lemma shentonUpper_sub_shentonLower_eq (t : ℝ) :
    shentonUpper t - shentonLower t = sqrt (2 / π) * exp (-t ^ 2 / 2) * shentonDiffFactor t := by
  set s4 : ℝ := sqrt (t ^ 2 + 4)
  have hs4_sq : s4 ^ 2 = t ^ 2 + 4 := sq_sqrt (by positivity)
  have hs4_abs : |t| < s4 := by
    have hlt : t ^ 2 < s4 ^ 2 := by linarith
    have h := sq_lt_sq.mp hlt
    rwa [abs_of_pos (sqrt_pos.mpr (by positivity))] at h
  have hden4 : 0 < s4 + t := by linarith [neg_le_abs t]
  have hs4_sub : s4 - t = 4 / (s4 + t) := by
    rw [eq_div_iff hden4.ne']
    linear_combination hs4_sq
  rw [shentonUpper_def, shentonLower_def, shentonDiffFactor,
    sqrt_two_div_pi_eq_two_mul_inv_sqrt_two_pi, hs4_sub]
  ring

private lemma shentonDiffFactor_pos {t : ℝ} (ht : 0 ≤ t) : 0 < shentonDiffFactor t := by
  set s4 : ℝ := sqrt (t ^ 2 + 4); set s8 : ℝ := sqrt (t ^ 2 + 8)
  have hs4_pos : 0 < s4 := sqrt_pos.mpr (by positivity)
  have hs8_pos : 0 < s8 := sqrt_pos.mpr (by positivity)
  have hs4_sq : s4 ^ 2 = t ^ 2 + 4 := sq_sqrt (by positivity)
  have hs8_sq : s8 ^ 2 = t ^ 2 + 8 := sq_sqrt (by positivity)
  have hden4 : 0 < s4 + t := by positivity
  have hden8 : 0 < 3 * t + s8 := by positivity
  dsimp only [shentonDiffFactor]
  rw [sub_pos, div_lt_div_iff₀ hden4 hden8]
  have hprod : t * s8 < t ^ 2 + 4 := by
    have hdiff : ((t ^ 2 + 4) - t * s8) * ((t ^ 2 + 4) + t * s8) = 16 := by
      linear_combination -t ^ 2 * hs8_sq
    nlinarith [(by positivity : 0 < t ^ 2 + 4 + t * s8)]
  have hlin : t + s8 < 2 * s4 := by
    have hdiff : (2 * s4 - (t + s8)) * (2 * s4 + (t + s8)) = 2 * ((t ^ 2 + 4) - t * s8) := by
      linear_combination 4 * hs4_sq - hs8_sq
    nlinarith [(by positivity : 0 < 2 * s4 + (t + s8))]
  linarith

private lemma hasDerivAt_shentonDiffFactor {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt shentonDiffFactor
      (2 / (sqrt (t ^ 2 + 4) * (sqrt (t ^ 2 + 4) + t)) -
        4 * (3 * sqrt (t ^ 2 + 8) + t) /
          (sqrt (t ^ 2 + 8) * (3 * t + sqrt (t ^ 2 + 8)) ^ 2)) t := by
  set s4 : ℝ := sqrt (t ^ 2 + 4); set s8 : ℝ := sqrt (t ^ 2 + 8)
  have hs4_pos : 0 < s4 := sqrt_pos.mpr (by positivity)
  have hs8_pos : 0 < s8 := sqrt_pos.mpr (by positivity)
  have hden4 : 0 < s4 + t := by positivity
  have hden8 : 0 < 3 * t + s8 := by positivity
  have hs4_d : HasDerivAt (fun u : ℝ ↦ sqrt (u ^ 2 + 4)) (t / s4) t :=
    (((hasDerivAt_pow 2 t).add_const 4).sqrt (by positivity)).congr_deriv
      (by rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs4_pos.ne') hs4_pos.ne']; ring)
  have hs8_d : HasDerivAt (fun u : ℝ ↦ sqrt (u ^ 2 + 8)) (t / s8) t :=
    (((hasDerivAt_pow 2 t).add_const 8).sqrt (by positivity)).congr_deriv
      (by rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs8_pos.ne') hs8_pos.ne']; ring)
  have hden4_d : HasDerivAt (fun u : ℝ ↦ sqrt (u ^ 2 + 4) + u) (t / s4 + 1) t :=
    hs4_d.fun_add (hasDerivAt_id' t)
  have hden8_d : HasDerivAt (fun u : ℝ ↦ 3 * u + sqrt (u ^ 2 + 8)) (3 + t / s8) t :=
    (((hasDerivAt_id' t).const_mul 3).fun_add hs8_d).congr_deriv (by ring)
  have hfull :=
    ((hasDerivAt_const t (4 : ℝ)).fun_div hden8_d hden8.ne').fun_sub
      ((hasDerivAt_const t (2 : ℝ)).fun_div hden4_d hden4.ne')
  refine hfull.congr_deriv ?_
  change (0 * (3 * t + s8) - 4 * (3 + t / s8)) / (3 * t + s8) ^ 2 -
      (0 * (s4 + t) - 2 * (t / s4 + 1)) / (s4 + t) ^ 2 =
    2 / (s4 * (s4 + t)) - 4 * (3 * s8 + t) / (s8 * (3 * t + s8) ^ 2)
  field_simp [hs4_pos.ne', hs8_pos.ne', hden4.ne', hden8.ne']
  ring

private lemma strictAntiOn_shentonDiffFactor :
    StrictAntiOn shentonDiffFactor (Set.Ici 0) := by
  have hcont : ContinuousOn shentonDiffFactor (Ici 0) :=
    fun u hu ↦ (hasDerivAt_shentonDiffFactor (mem_Ici.mp hu)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_shentonDiffFactor ht.le).deriv]
  set s4 : ℝ := sqrt (t ^ 2 + 4); set s8 : ℝ := sqrt (t ^ 2 + 8)
  have hs4_pos : 0 < s4 := sqrt_pos.mpr (by positivity)
  have hs8_pos : 0 < s8 := sqrt_pos.mpr (by positivity)
  have hs4_sq : s4 ^ 2 = t ^ 2 + 4 := sq_sqrt (by positivity)
  have hs8_sq : s8 ^ 2 = t ^ 2 + 8 := sq_sqrt (by positivity)
  have hden4 : 0 < s4 * (s4 + t) := by positivity
  have hden8 : 0 < s8 * (3 * t + s8) ^ 2 := by positivity
  rw [sub_neg, div_lt_div_iff₀ hden4 hden8]
  set A : ℝ := 6 * t * s4 - 4 * t ^ 2 + 16
  set B : ℝ := 4 * t ^ 3 + 40 * t - 2 * t ^ 2 * s4
  have hts4 : t < s4 := by
    have hlt : t ^ 2 < s4 ^ 2 := by linarith
    nlinarith
  have hA_pos : 0 < A := by nlinarith
  have hid1 : 2 * s4 * (s4 + t) * (3 * s8 + t) - s8 * (3 * t + s8) ^ 2 = A * s8 - B := by
    dsimp only [A, B]
    linear_combination 2 * (3 * s8 + t) * hs4_sq - (s8 + 6 * t) * hs8_sq
  have hpoly : A ^ 2 * (t ^ 2 + 8) - B ^ 2 =
      32 * ((t ^ 6 + 3 * t ^ 4 - 38 * t ^ 2 + 64) - t * (t ^ 4 + t ^ 2 - 48) * s4) := by
    dsimp only [A, B]
    linear_combination (36 * t ^ 2 * (t ^ 2 + 8) - 4 * t ^ 4) * hs4_sq
  have hquad : 0 < t ^ 6 + 3 * t ^ 4 - 38 * t ^ 2 + 64 := by
    have hid : t ^ 6 + 3 * t ^ 4 - 38 * t ^ 2 + 64 =
        (t ^ 2 + 42 / 5) * (t ^ 2 - 27 / 10) ^ 2 + 7 / 100 * t ^ 2 + 691 / 250 := by ring
    rw [hid]
    positivity
  have hsq_pos : 0 < A ^ 2 * (t ^ 2 + 8) - B ^ 2 := by
    rw [hpoly]
    by_cases hcase : t ^ 4 + t ^ 2 - 48 ≤ 0
    · have hnonneg : 0 ≤ -t * (t ^ 4 + t ^ 2 - 48) * s4 := by
        nlinarith [mul_nonneg ht.le hs4_pos.le]
      linarith
    · push Not at hcase
      have hs4_lt : s4 < t + 2 / t := by
        have hpos : 0 < t + 2 / t := by positivity
        have hdiff : (t + 2 / t) ^ 2 - s4 ^ 2 = 4 / t ^ 2 := by
          rw [hs4_sq]; field_simp [ht.ne']; ring
        nlinarith [(by positivity : 0 < 4 / t ^ 2)]
      have hmul_lt : t * (t ^ 4 + t ^ 2 - 48) * s4 <
          t * (t ^ 4 + t ^ 2 - 48) * (t + 2 / t) :=
        mul_lt_mul_of_pos_left hs4_lt (mul_pos ht hcase)
      have hrem : (t ^ 6 + 3 * t ^ 4 - 38 * t ^ 2 + 64) -
          t * (t ^ 4 + t ^ 2 - 48) * (t + 2 / t) = 8 * t ^ 2 + 160 := by
        field_simp [ht.ne']; ring
      nlinarith [(by positivity : 0 < 8 * t ^ 2 + 160)]
  have hB_lt : B < A * s8 := by
    have hlt_sq : B ^ 2 < (A * s8) ^ 2 := by
      have hid : (A * s8) ^ 2 - B ^ 2 = A ^ 2 * (t ^ 2 + 8) - B ^ 2 := by
        linear_combination A ^ 2 * hs8_sq
      linarith
    have habs := sq_lt_sq.mp hlt_sq
    rw [abs_of_pos (mul_pos hA_pos hs8_pos)] at habs
    exact (le_abs_self B).trans_lt habs
  linarith

/-- Shenton's (1954) bound width strictly achieves its maximum on $[0, \infty)$ at $t = 0$
(`gauss.tex` line 140). -/
theorem shentonUpper_sub_shentonLower_lt_zero {t : ℝ} (ht : 0 < t) :
    shentonUpper t - shentonLower t < shentonUpper 0 - shentonLower 0 := by
  rw [shentonUpper_sub_shentonLower_eq, shentonUpper_sub_shentonLower_eq]
  have hf_lt : shentonDiffFactor t < shentonDiffFactor 0 :=
    strictAntiOn_shentonDiffFactor (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  have hf_pos : 0 < shentonDiffFactor t := shentonDiffFactor_pos ht.le
  have hexp_lt : exp (-t ^ 2 / 2) < exp (-0 ^ 2 / 2) := by
    rw [exp_lt_exp]; nlinarith [sq_pos_of_pos ht]
  have hmul : exp (-t ^ 2 / 2) * shentonDiffFactor t <
      exp (-0 ^ 2 / 2) * shentonDiffFactor 0 :=
    mul_lt_mul'' hexp_lt hf_lt (exp_pos _).le hf_pos.le
  simpa only [mul_assoc] using
    mul_lt_mul_of_pos_left hmul (sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 / π))

/-- Shenton's (1954) bound width on $[0, \infty)$ is maximized at $t = 0$
(`gauss.tex` line 140). -/
theorem shentonUpper_sub_shentonLower_le_zero {t : ℝ} (ht : 0 ≤ t) :
    shentonUpper t - shentonLower t ≤ shentonUpper 0 - shentonLower 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  · exact (shentonUpper_sub_shentonLower_lt_zero ht_pos).le

/-- At $t = 0$, the leading-order gap $P_M(0) - P_m(0)$ vanishes (`gauss.tex` Eq. (7)). -/
theorem upperBoundPM_zero_sub_lowerBoundPm_zero : upperBoundPM 0 - lowerBoundPm 0 = 0 := by
  rw [upperBoundPM_def, lowerBoundPm_def]; simp

/-- For all $t \in \mathbb{R}$, $P_M(t) - P_m(t) < P_M^{\mathrm{Shenton}}(0) -
P_m^{\mathrm{Shenton}}(0)$ (`gauss.tex` lines 140–142). -/
theorem upperBoundPM_sub_lowerBoundPm_lt_shenton_gap_zero (t : ℝ) :
    upperBoundPM t - lowerBoundPm t < shentonUpper 0 - shentonLower 0 := by
  set x : ℝ := exp (-t ^ 2 / 2); have hx_pos : 0 < x := exp_pos _
  have hx_le : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hPM_le : upperBoundPM t ≤ sqrt (1 - x ^ 2) := by
    rw [upperBoundPM_def]; refine sqrt_le_sqrt ?_
    have hexp : x ^ 2 ≤ exp (-(2 / π) * t ^ 2) := by
      dsimp only [x]; rw [← exp_nat_mul, Nat.cast_two, exp_le_exp]
      have h2pi : 2 / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
      nlinarith [sq_nonneg t]
    linarith
  have hPm_eq : lowerBoundPm t = sqrt (1 - x) := lowerBoundPm_def t
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
  have hfact : sqrt (1 - x ^ 2) - sqrt (1 - x) = sqrt (1 - x) * (sqrt (1 + x) - 1) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, sqrt_mul h1x]; ring
  have hrad : sqrt (1 + x) - 1 ≤ x / 2 := by
    rw [sub_le_iff_le_add]; exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  have hprod_sq : (x * sqrt (1 - x)) ^ 2 ≤ (0.40 : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt h1x]
    have hcubic : 4 / 27 - x ^ 2 * (1 - x) = (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by ring
    have hnonneg : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by positivity
    linarith
  have hprod : x * sqrt (1 - x) ≤ (0.40 : ℝ) := by
    have habs := sq_le_sq.mp hprod_sq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)] at habs
  have hstep : sqrt (1 - x) * (sqrt (1 + x) - 1) ≤ sqrt (1 - x) * (x / 2) :=
    mul_le_mul_of_nonneg_left hrad (sqrt_nonneg _)
  linarith [shenton_gap_zero_gt]

end Papers.arxiv_2202_12394
