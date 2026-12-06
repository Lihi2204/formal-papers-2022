module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.BicriticalAndWhittakerPGF

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Large-Time Bi-Critical Extinction Asymptotics (Theorem 2a)

Formalizes Theorem 2(a) of Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem Cells and
Their Descendants under Different Criticality Assumptions* (`arXiv:2204.11941`, Section 4.3): in
the bi-critical regime $\alpha = 1/2$, $p = 1/2$, the extinction probability
$E(t) = F_A(0, 0, t)$ converges to $1$ as $t \to \infty$ at rate
$\sqrt{t}\,(1 - E(t)) \to 4 / \sqrt{\lambda_B}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.bicriticalExtinctionProb`: extinction probability
  $E(t) = F_A(0, 0, t)$ in the bi-critical regime.
- `Papers.arxiv_2204_11941.bicriticalExtinctionProb_def`: definitional unfolding of
  `bicriticalExtinctionProb`.
- `Papers.arxiv_2204_11941.theorem2a_bicritical_extinction_prob`: certain eventual extinction
  $\lim_{t \to \infty} E(t) = 1$.
- `Papers.arxiv_2204_11941.theorem2a_bicritical_extinction_rate`: inverse square-root convergence
  rate $\lim_{t \to \infty} \sqrt{t}\,(1 - E(t)) = 4 / \sqrt{\lambda_B}$.
- `Papers.arxiv_2204_11941.theorem2a_bicritical_asymptotics`: combined Theorem 2(a) statement.
- `Papers.arxiv_2204_11941.theorem2a_bicritical_backward_asymptotics`: Theorem 2(a) coupled
  directly to any solution $(F_A, F_B)$ of the backward Kolmogorov ODE system initialized at
  $(0, 0)$ via `SatisfiesBackwardSystem` uniqueness.

## Source correspondence

- `arxiv.tex`:
  - Section 3: large-argument asymptotic of `Complex.besselI`.
  - Section 4.3 (Theorem 2(a)): `bicriticalExtinctionProb`,
    `theorem2a_bicritical_extinction_prob`, `theorem2a_bicritical_extinction_rate`,
    `theorem2a_bicritical_asymptotics`, `theorem2a_bicritical_backward_asymptotics`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Nat Topology Real

namespace Papers.arxiv_2204_11941

/-! ### 1. Complex-order modified Bessel large-argument asymptotic -/

private lemma gamma_half_add_nat_div_two_mul_factorial (n : ℕ) :
    Complex.Gamma ((n : ℂ) + 1 / 2) / ((2 * n).factorial : ℂ) =
      (2 : ℂ) ^ (-(2 * (n : ℂ))) * (Real.sqrt Real.pi : ℂ) / (n.factorial : ℂ) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + 1 / 2)
  have h1 : (n : ℂ) + 1 / 2 + 1 / 2 = (n : ℂ) + 1 := by ring
  have h2 : 2 * ((n : ℂ) + 1 / 2) = ((2 * n : ℕ) : ℂ) + 1 := by push_cast; ring
  have h3 : 1 - (((2 * n : ℕ) : ℂ) + 1) = -(2 * (n : ℂ)) := by push_cast; ring
  rw [h1, h2, h3, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at hdup
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2n : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [div_eq_div_iff h2n hn]
  linear_combination hdup

private lemma ae_restrict_Ioo_zero_one :
    ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

private lemma ofReal_mul_one_sub_cpow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : ℂ) :
    ((t * (1 - t) : ℝ) : ℂ) ^ w = (t : ℂ) ^ w * (1 - (t : ℂ)) ^ w := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht0 (sub_nonneg.mpr ht1),
    Complex.ofReal_sub, Complex.ofReal_one]

private lemma intervalIntegrable_symm_rpow {ν : ℂ} (hν : -1 / 2 < ν.re) (m : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ m * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2))
      volume 0 1 := by
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hν' : 0 < (ν + 1 / 2).re := by simp only [Complex.add_re, hhalf]; linarith
  have hb := Complex.betaIntegral_convergent hν' hν'
  rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at hb
  have hc : ContinuousOn (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ m) (uIcc 0 1) := by fun_prop
  refine (hb.mul_continuousOn hc).congr_ae ?_
  filter_upwards [ae_restrict_Ioo_zero_one] with t ht
  rw [ofReal_mul_one_sub_cpow ht.1.le ht.2.le, mul_comm]

private lemma integral_symm_rpow_odd (ν : ℂ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      ((2 * t - 1 : ℝ) : ℂ) ^ (2 * n + 1) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) = 0 := by
  let g : ℝ → ℂ := fun t ↦
    ((2 * t - 1 : ℝ) : ℂ) ^ (2 * n + 1) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)
  have hrefl := intervalIntegral.integral_comp_sub_left g 1 (a := 0) (b := 1)
  rw [sub_zero, sub_self] at hrefl
  have hneg : ∫ t in (0 : ℝ)..1, g (1 - t) = -∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g]
    have h1 : ((2 * (1 - t) - 1 : ℝ) : ℂ) = -((2 * t - 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 - t) * (1 - (1 - t)) = t * (1 - t) := by ring
    rw [h1, h2, Odd.neg_pow ⟨n, rfl⟩]
    ring
  change ∫ t in (0 : ℝ)..1, g t = 0
  have heq : ∫ t in (0 : ℝ)..1, g t = -∫ t in (0 : ℝ)..1, g t := hrefl.symm.trans hneg
  linear_combination heq / 2

private lemma integral_symm_rpow_even {ν : ℂ} (hν : -1 / 2 < ν.re) (n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      ((2 * t - 1 : ℝ) : ℂ) ^ (2 * n) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) =
    (2 : ℂ) ^ (-(2 * ν)) * Complex.betaIntegral ((n : ℂ) + 1 / 2) (ν + 1 / 2) := by
  let g : ℝ → ℂ := fun t ↦
    ((2 * t - 1 : ℝ) : ℂ) ^ (2 * n) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)
  have hint := intervalIntegrable_symm_rpow hν (2 * n)
  have hint1 : IntervalIntegrable g volume 0 (1 / 2) := hint.mono_set (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num))
  have hint2 : IntervalIntegrable g volume (1 / 2) 1 := hint.mono_set (by
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num))
  have hsplit : ∫ t in (0 : ℝ)..1, g t =
      (∫ t in (0 : ℝ)..(1 / 2), g t) + ∫ t in (1 / 2 : ℝ)..1, g t :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hrefl : ∫ t in (0 : ℝ)..(1 / 2), g t = ∫ t in (1 / 2 : ℝ)..1, g t := by
    have h1 := intervalIntegral.integral_comp_sub_left g 1 (a := 1 / 2) (b := 1)
    rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g]
    have ha : ((2 * (1 - t) - 1 : ℝ) : ℂ) = -((2 * t - 1 : ℝ) : ℂ) := by push_cast; ring
    have hb : (1 - t) * (1 - (1 - t)) = t * (1 - t) := by ring
    rw [ha, hb, Even.neg_pow (even_two_mul n)]
  have hshift : 2 * ∫ t in (1 / 2 : ℝ)..1, g t = ∫ s in (0 : ℝ)..1, g ((s + 1) / 2) := by
    have hdiv := intervalIntegral.integral_comp_div g (by norm_num : (2 : ℝ) ≠ 0) (a := 1) (b := 2)
    rw [show (1 : ℝ) / 2 = 1 / 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num,
      Complex.real_smul] at hdiv
    have hadd := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ g (s / 2)) 1
      (a := 0) (b := 1)
    rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at hadd
    simp [hadd]
  have h4pow : ((4⁻¹ : ℝ) : ℂ) ^ (ν - 1 / 2) = (2 : ℂ) ^ (1 - 2 * ν) := by
    have h4 : ((4⁻¹ : ℝ) : ℂ) = ((2 : ℝ) : ℂ) ^ ((-2 : ℝ) : ℂ) := by
      have : (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [this, Complex.ofReal_cpow zero_le_two]
    rw [h4, ← Complex.cpow_mul]
    · push_cast; congr 1; ring
    · rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.arg_ofReal_of_nonneg zero_le_two]
      linarith [Real.pi_pos]
    · rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.arg_ofReal_of_nonneg zero_le_two]
      linarith [Real.pi_pos]
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 :=
    (ae_restrict_iff' measurableSet_uIoc).mp ae_restrict_Ioo_zero_one
  have hscale : ∫ s in (0 : ℝ)..1, g ((s + 1) / 2) =
      (2 : ℂ) ^ (1 - 2 * ν) *
        ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (2 * n) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae] with s hs hmem
    obtain ⟨hs0, hs1⟩ := hs hmem
    dsimp only [g]
    have ha : ((2 * ((s + 1) / 2) - 1 : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
    have hb : ((s + 1) / 2) * (1 - (s + 1) / 2) = (1 - s ^ 2) * (4⁻¹ : ℝ) := by ring
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    rw [ha, hb, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs2 (by norm_num), h4pow]
    ring
  let h : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((n : ℂ) - 1 / 2) * (1 - (u : ℂ)) ^ (ν - 1 / 2)
  have hquad : 2 * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (2 * n) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) =
      Complex.betaIntegral ((n : ℂ) + 1 / 2) (ν + 1 / 2) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1)
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s) (g := h)
      (by fun_prop)
      (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s))
      (fun s hs ↦ by rw [Set.mem_Ioo, min_eq_left zero_le_one] at hs; linarith [hs.1])
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow] at hsub
    have hbeta : ∫ u in (0 : ℝ)..1, h u = Complex.betaIntegral ((n : ℂ) + 1 / 2) (ν + 1 / 2) := by
      simp only [Complex.betaIntegral, h, show (n : ℂ) + 1 / 2 - 1 = (n : ℂ) - 1 / 2 by ring,
        show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    rw [← hbeta, ← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae] with s hs hmem
    obtain ⟨hs0, hs1⟩ := hs hmem
    dsimp only [h, Function.comp_apply]
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hp : ((s ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) - 1 / 2) =
        (((s ^ 2) ^ ((n : ℝ) - 1 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (sq_nonneg s)]; push_cast; rfl
    have hr : (s : ℝ) * ((s ^ 2) ^ ((n : ℝ) - 1 / 2)) = s ^ (2 * n) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]
      calc s * s ^ ((2 : ℝ) * ((n : ℝ) - 1 / 2))
          = s ^ (1 : ℝ) * s ^ ((2 : ℝ) * ((n : ℝ) - 1 / 2)) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + (2 : ℝ) * ((n : ℝ) - 1 / 2)) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ ((2 * n : ℕ) : ℝ) := by congr 1; push_cast; ring
        _ = s ^ (2 * n) := Real.rpow_natCast s (2 * n)
    rw [hp]
    calc (2 : ℂ) * ((s : ℂ) ^ (2 * n) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))
        = (2 : ℂ) * (((s ^ (2 * n) : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
            rw [Complex.ofReal_pow]
      _ = (2 : ℂ) * (s : ℂ) *
            ((((s ^ 2) ^ ((n : ℝ) - 1 / 2) : ℝ) : ℂ) * (1 - ((s ^ 2 : ℝ) : ℂ)) ^ (ν - 1 / 2)) := by
            rw [← hr, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  change ∫ t in (0 : ℝ)..1, g t = _
  rw [hsplit, hrefl, ← two_mul, hshift, hscale]
  have h2_cancel : (2 : ℂ) ^ (1 - 2 * ν) * (2 : ℂ)⁻¹ = (2 : ℂ) ^ (-(2 * ν)) := by
    rw [← Complex.cpow_neg_one (2 : ℂ), ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  linear_combination (2 : ℂ) ^ (1 - 2 * ν) / 2 * hquad +
    Complex.betaIntegral ((n : ℂ) + 1 / 2) (ν + 1 / 2) * h2_cancel

private lemma cexp_neg_mul_regularizedHGFun_two_mul_eq {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    Complex.exp (-z) * Complex.regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z) =
      (2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2) *
        Complex.regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have ha : 0 < (ν + 1 / 2).re := by simp only [Complex.add_re, hhalf]; linarith
  have hba : 0 < (2 * ν + 1 - (ν + 1 / 2)).re := by
    rw [show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring]; exact ha
  have hGa : Complex.Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 :=
    (ae_restrict_iff' measurableSet_uIoc).mp ae_restrict_Ioo_zero_one
  rw [Complex.regularizedHGFun_singleton_eq_euler_integral_complex ha hba (2 * z),
    show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring,
    show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
  let w : ℝ → ℝ := fun t ↦ (t * (1 - t)) ^ (ν.re - 1 / 2)
  have hw_int : IntervalIntegrable w volume 0 1 := by
    have hb := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
    rw [show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring] at hb
    simp only [Complex.add_re, hhalf] at hb
    refine hb.congr_ae ?_
    filter_upwards [ae_restrict_Ioo_zero_one] with t ht
    dsimp only [w]
    rw [show ν.re + 1 / 2 - 1 = ν.re - 1 / 2 by ring,
      Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le)]
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (z * (2 * t - 1 : ℝ)) ^ m / (m ! : ℂ) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)
  let B : ℕ → ℝ → ℝ := fun m t ↦ (‖z‖ ^ m / (m ! : ℝ)) * w t
  have hk_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)) (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hb := (Complex.betaIntegral_convergent ha hba).1.aestronglyMeasurable
    rw [show 2 * ν + 1 - (ν + 1 / 2) - 1 = ν - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at hb
    rw [uIoc_of_le zero_le_one]
    refine hb.congr ?_
    rw [← uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_Ioo_zero_one] with t ht
    exact (ofReal_mul_one_sub_cpow ht.1.le ht.2.le _).symm
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Ι (0 : ℝ) 1)) := fun m ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hk_meas
  have h_bound : ∀ m, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F m t‖ ≤ B m t := fun m ↦ by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    dsimp only [F, B, w]
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos ht0 (sub_pos.mpr ht1)),
      Complex.sub_re, hhalf]
    have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg z) habs
  have hc_sum : Summable (fun m : ℕ ↦ ‖z‖ ^ m / (m ! : ℝ)) := Real.summable_pow_div_factorial ‖z‖
  have h_sum_B : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable (fun m ↦ B m t) :=
    Eventually.of_forall fun t _ ↦ hc_sum.mul_right (w t)
  have h_int_B : IntervalIntegrable (fun t ↦ ∑' m, B m t) volume 0 1 := by
    rw [show (fun t ↦ ∑' m, B m t) = fun t ↦ (∑' m, ‖z‖ ^ m / (m ! : ℝ)) * w t from
      funext fun _ ↦ tsum_mul_right]
    exact hw_int.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun m ↦ F m t)
        (Complex.exp (z * (2 * t - 1 : ℝ)) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    filter_upwards [h_ae] with t _ _
    have hexp : HasSum (fun m : ℕ ↦ (z * (2 * t - 1 : ℝ)) ^ m / (m ! : ℂ))
        (Complex.exp (z * (2 * t - 1 : ℝ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using
        NormedSpace.expSeries_div_hasSum_exp (z * ((2 * t - 1 : ℝ) : ℂ))
    simpa only [F] using hexp.mul_right (((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2))
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound
    h_sum_B h_int_B h_lim
  have hLHS_int :
      Complex.exp (-z) *
        ((Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ *
          ∫ t in (0 : ℝ)..1,
            Complex.exp (2 * z * t) * (t : ℂ) ^ (ν - 1 / 2) * (1 - (t : ℂ)) ^ (ν - 1 / 2)) =
      (Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          Complex.exp (z * (2 * t - 1 : ℝ)) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    rw [ofReal_mul_one_sub_cpow ht0.le ht1.le, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      mul_assoc]
    congr 2; push_cast; ring
  rw [hLHS_int]
  let term : ℕ → ℂ := fun m ↦
    (Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ * ∫ t in (0 : ℝ)..1, F m t
  have hsum_term : HasSum term
      ((Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          Complex.exp (z * (2 * t - 1 : ℝ)) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2)) :=
    hint_sum.mul_left _
  have hterm_eval : ∀ m, term m =
      (Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ * (z ^ m / (m ! : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          ((2 * t - 1 : ℝ) : ℂ) ^ m * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    intro m; dsimp only [term, F]
    have hcongr : ∫ t in (0 : ℝ)..1,
          (z * (2 * t - 1 : ℝ)) ^ m / (m ! : ℂ) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) =
        (z ^ m / (m ! : ℂ)) * ∫ t in (0 : ℝ)..1,
          ((2 * t - 1 : ℝ) : ℂ) ^ m * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [mul_pow]; ring
    rw [hcongr]; ring
  let rhsTerm : ℕ → ℂ := fun n ↦
    ((2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2)) *
      (Complex.regularizedHGFunCoeff 0 {ν + 1} n * ((z / 2) ^ 2) ^ n)
  have hpair : ∀ n : ℕ, term (2 * n) + term (2 * n + 1) = rhsTerm n := by
    intro n
    rw [hterm_eval (2 * n), hterm_eval (2 * n + 1), integral_symm_rpow_odd ν n, mul_zero,
      add_zero, integral_symm_rpow_even hν n]
    have hbn : 0 < (ν + 1 + n).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hGbn : Complex.Gamma (ν + 1 + n) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hbn
    have hn_half : 0 < ((n : ℂ) + 1 / 2).re := by
      simp only [Complex.add_re, Complex.natCast_re, hhalf]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [rhsTerm]
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hn_half ha,
      show (n : ℂ) + 1 / 2 + (ν + 1 / 2) = ν + 1 + n by ring,
      Complex.regularizedHGFunCoeff_zero_singleton]
    have hdup := gamma_half_add_nat_div_two_mul_factorial n
    have hpow2 : (2 : ℂ) ^ (-(2 * (n : ℂ))) = ((2 : ℂ) ^ n)⁻¹ ^ 2 := by
      rw [show -(2 * (n : ℂ)) = ((-2 * (n : ℤ) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, mul_comm (-2 : ℤ) (n : ℤ), zpow_mul, zpow_natCast,
        show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
    have hpowz : z ^ (2 * n) * ((2 : ℂ) ^ n)⁻¹ ^ 2 = ((z / 2) ^ 2) ^ n := by
      rw [pow_mul z 2 n, ← inv_pow, ← pow_mul ((2 : ℂ)⁻¹) n 2, mul_comm n 2,
        pow_mul ((2 : ℂ)⁻¹) 2 n, ← mul_pow, div_pow]; ring
    calc (Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ *
          (z ^ (2 * n) / ((2 * n)! : ℂ)) *
          ((2 : ℂ) ^ (-(2 * ν)) *
            (Complex.Gamma ((n : ℂ) + 1 / 2) * Complex.Gamma (ν + 1 / 2) /
              Complex.Gamma (ν + 1 + n)))
        = (2 : ℂ) ^ (-(2 * ν)) / Complex.Gamma (ν + 1 / 2) *
            (Complex.Gamma ((n : ℂ) + 1 / 2) / ((2 * n)! : ℂ)) *
            z ^ (2 * n) * (Complex.Gamma (ν + 1 + n))⁻¹ := by
            field_simp [hGa, hGbn]
      _ = (2 : ℂ) ^ (-(2 * ν)) / Complex.Gamma (ν + 1 / 2) *
            ((2 : ℂ) ^ (-(2 * (n : ℂ))) * (Real.sqrt Real.pi : ℂ) / (n.factorial : ℂ)) *
            z ^ (2 * n) * (Complex.Gamma (ν + 1 + n))⁻¹ := by rw [hdup]
      _ = ((2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2)) *
            (((n.factorial : ℂ) * Complex.Gamma (ν + 1 + n))⁻¹ *
              (z ^ (2 * n) * (2 : ℂ) ^ (-(2 * (n : ℂ))))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ = ((2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2)) *
            (((n ! : ℂ) * Complex.Gamma (ν + 1 + ↑n))⁻¹ * ((z / 2) ^ 2) ^ n) := by
            rw [hpow2, hpowz]
  have hsum_rhs : HasSum rhsTerm
      ((2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2) *
        Complex.regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2)) :=
    (Complex.hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) ((z / 2) ^ 2)).mul_left _
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.mul_le_mul_left 2 hab)
      (fun b ↦ ⟨b, by omega⟩)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), term m) atTop
      (𝓝 ((Complex.Gamma (ν + 1 / 2) * Complex.Gamma (ν + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          Complex.exp (z * (2 * t - 1 : ℝ)) * ((t * (1 - t) : ℝ) : ℂ) ^ (ν - 1 / 2))) :=
    hsum_term.tendsto_sum_nat.comp h2N
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), term m) atTop
      (𝓝 ((2 : ℂ) ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2) *
        Complex.regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2))) := by
    refine hsum_rhs.tendsto_sum_nat.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, ← hpair N]
      ring
  exact tendsto_nhds_unique ht1 ht2

private lemma tendsto_sqrt_mul_cexp_neg_mul_besselI_of_re_gt {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Tendsto (fun x : ℝ ↦
        ((2 * Real.pi * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ)) *
          Complex.besselI ν (x : ℂ))
      atTop (𝓝 1) := by
  have ha : 0 < (ν + 1 / 2).re := by
    have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    simp only [Complex.add_re, hhalf]; linarith
  have hGa : Complex.Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hkum := ((Complex.tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun ha (2 * ν + 1)).comp
    (tendsto_id.const_mul_atTop zero_lt_two)).const_mul (Complex.Gamma (ν + 1 / 2))
  rw [mul_inv_cancel₀ hGa] at hkum
  dsimp only [Function.comp_apply, id_eq] at hkum
  refine hkum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h2x0 : ((2 * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2pow : (2 : ℂ) ^ (-(2 * ν)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hbes :
      Complex.exp (-(x : ℂ)) * Complex.besselI ν (x : ℂ) =
        ((x : ℂ) / 2) ^ ν *
          (Complex.exp (-(x : ℂ)) * Complex.regularizedHGFun 0 {ν + 1} (((x : ℂ) / 2) ^ 2)) := by
    rw [Complex.besselI_def]; ring
  rw [show -((2 * x : ℝ) : ℂ) = -(x : ℂ) + -(x : ℂ) by push_cast; ring, Complex.exp_add,
    mul_assoc (Complex.exp (-(x : ℂ))),
    mul_comm (Complex.exp (-(x : ℂ))) (_ * _),
    mul_assoc _ (Complex.exp (-(x : ℂ))) _,
    show ((2 * x : ℝ) : ℂ) = 2 * (x : ℂ) by push_cast; ring,
    cexp_neg_mul_regularizedHGFun_two_mul_eq hν (x : ℂ),
    show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
    mul_assoc (_ ^ (1 / 2 : ℂ)), hbes,
    ← mul_assoc (((2 * Real.pi * x : ℝ) : ℂ) ^ (1 / 2 : ℂ)),
    show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring]
  have hreassoc :
      Complex.Gamma (ν + 1 / 2) *
        (Complex.exp (-(x : ℂ)) * ((2 * x : ℝ) : ℂ) ^ (ν + 1 / 2) *
          (2 ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2) *
            Complex.regularizedHGFun 0 {ν + 1} (((x : ℂ) / 2) ^ 2))) =
      (Complex.Gamma (ν + 1 / 2) *
          (2 ^ (-(2 * ν)) * (Real.sqrt Real.pi : ℂ) / Complex.Gamma (ν + 1 / 2)) *
          ((2 * x : ℝ) : ℂ) ^ (ν + 1 / 2)) *
        (Complex.exp (-(x : ℂ)) * Complex.regularizedHGFun 0 {ν + 1} (((x : ℂ) / 2) ^ 2)) := by
    ring
  rw [hreassoc]
  congr 1
  have hsqrt_pi : ((2 * Real.pi * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * ((2 * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show 2 * Real.pi * x = Real.pi * (2 * x) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity),
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hx_div : ((x : ℂ) / 2) ^ ν = ((2 * x : ℝ) : ℂ) ^ ν * (2 : ℂ) ^ (-(2 * ν)) := by
    have h1 : (x : ℂ) / 2 = ((2 * x : ℝ) : ℂ) * (4⁻¹ : ℝ) := by push_cast; ring
    have h4 : ((4⁻¹ : ℝ) : ℂ) ^ ν = (2 : ℂ) ^ (-(2 * ν)) := by
      have : (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      have h4' : ((4⁻¹ : ℝ) : ℂ) = ((2 : ℝ) : ℂ) ^ ((-2 : ℝ) : ℂ) := by
        rw [this, Complex.ofReal_cpow zero_le_two]
      rw [h4', ← Complex.cpow_mul]
      · push_cast; congr 1; ring
      · rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.arg_ofReal_of_nonneg zero_le_two]
        linarith [Real.pi_pos]
      · rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.arg_ofReal_of_nonneg zero_le_two]
        linarith [Real.pi_pos]
    rw [h1, Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num), h4]
  have h2x_pow : ((2 * x : ℝ) : ℂ) ^ (ν + 1 / 2) =
      ((2 * x : ℝ) : ℂ) ^ ν * ((2 * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) :=
    Complex.cpow_add _ _ h2x0
  rw [hsqrt_pi, hx_div, h2x_pow]
  generalize Complex.Gamma (ν + 1 / 2) = G at hGa ⊢
  field_simp [hGa, h2pow]

private lemma tendsto_ofReal_inv_atTop_asymptotics :
    Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.congr
    fun x ↦ Complex.ofReal_inv x).trans (le_of_eq (by simp))

/-- Large-argument asymptotic `sqrt(2π x) exp(-x) I_ν(x) → 1` as `x → ∞` in `ℝ` for every complex
order `ν : ℂ`. -/
theorem tendsto_sqrt_mul_cexp_neg_mul_besselI_complex (ν : ℂ) :
    Tendsto (fun x : ℝ ↦
        ((2 * Real.pi * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ)) *
          Complex.besselI ν (x : ℂ))
      atTop (𝓝 1) := by
  suffices ∀ k : ℕ, ∀ ν : ℂ, -1 / 2 - k < ν.re →
      Tendsto (fun x : ℝ ↦
          ((2 * Real.pi * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ)) *
            Complex.besselI ν (x : ℂ))
        atTop (𝓝 1) from
    this (Nat.ceil (max 0 (1 - ν.re))) ν (by
      linarith [(le_max_right 0 (1 - ν.re)).trans (Nat.le_ceil _)])
  intro k; induction k with
  | zero =>
    intro ν hν; simp only [Nat.cast_zero, sub_zero] at hν
    exact tendsto_sqrt_mul_cexp_neg_mul_besselI_of_re_gt hν
  | succ k ih =>
    intro ν hνk
    have h1 : -1 / 2 - k < (ν + 1).re := by
      simp only [Complex.add_re, Complex.one_re, Nat.cast_succ] at hνk ⊢; linarith
    have h2 : -1 / 2 - k < (ν + 2).re := by
      have htwo : ((2 : ℂ)).re = 2 := by norm_num
      simp only [Complex.add_re, htwo, Nat.cast_succ] at hνk ⊢; linarith
    have hcomb := (ih (ν + 2) h2).add
      (((tendsto_ofReal_inv_atTop_asymptotics.const_mul (2 * (ν + 1)))).mul (ih (ν + 1) h1))
    simp only [mul_zero, zero_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hxinv : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hrec := Complex.two_mul_self_mul_besselI (ν + 1) (x : ℂ)
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
    have hx2 : (x : ℂ) * (2 * (ν + 1) * (x : ℂ)⁻¹ * Complex.besselI (ν + 1) (x : ℂ)) =
        2 * (ν + 1) * Complex.besselI (ν + 1) (x : ℂ) := by
      calc (x : ℂ) * (2 * (ν + 1) * (x : ℂ)⁻¹ * Complex.besselI (ν + 1) (x : ℂ))
          = ((x : ℂ) * (x : ℂ)⁻¹) * (2 * (ν + 1) * Complex.besselI (ν + 1) (x : ℂ)) := by ring
        _ = 2 * (ν + 1) * Complex.besselI (ν + 1) (x : ℂ) := by rw [hxinv, one_mul]
    have hb : Complex.besselI ν (x : ℂ) =
        Complex.besselI (ν + 2) (x : ℂ) +
          2 * (ν + 1) * (x : ℂ)⁻¹ * Complex.besselI (ν + 1) (x : ℂ) := by
      apply mul_left_cancel₀ hx0
      rw [mul_add, hx2]
      linear_combination -hrec
    rw [hb]; ring

/-! ### 2. Theorem 2(a): Bi-critical asymptotic extinction probability and rate -/

/-- Extinction probability $E(t) = F_A(0, 0, t)$ at time $t$ in the bi-critical case
$\alpha = 1 / 2$, $p = 1 / 2$ (Section 4.3). -/
@[nolint defsWithUnderscore]
def bicriticalExtinctionProb (P : StemCellParams) (t : ℝ) : ℂ :=
  bicriticalFA P 0 0 t

/-- Definitional unfolding of `bicriticalExtinctionProb`. -/
theorem bicriticalExtinctionProb_def (P : StemCellParams) (t : ℝ) :
    bicriticalExtinctionProb P t = bicriticalFA P 0 0 t := by rfl

private def bicriticalW0Real (P : StemCellParams) (t : ℝ) : ℝ :=
  P.lamB / 4 * t + 1

private def bicriticalArgReal (P : StemCellParams) (t : ℝ) : ℝ :=
  (4 * P.lamA / P.lamB) * Real.sqrt (bicriticalW0Real P t)

private lemma tendsto_bicriticalW0Real_atTop (P : StemCellParams) :
    Tendsto (bicriticalW0Real P) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1
    (tendsto_id.const_mul_atTop (div_pos P.lamB_pos (by norm_num)))

private lemma tendsto_bicriticalArgReal_atTop (P : StemCellParams) :
    Tendsto (bicriticalArgReal P) atTop atTop := by
  have hpos : 0 < 4 * P.lamA / P.lamB := by
    have := P.lamA_pos; have := P.lamB_pos; positivity
  exact (Real.tendsto_sqrt_atTop.comp (tendsto_bicriticalW0Real_atTop P)).const_mul_atTop hpos

private lemma bicriticalW_zero_eq (P : StemCellParams) (t : ℝ) :
    bicriticalW P 0 t = (bicriticalW0Real P t : ℂ) := by
  rw [bicriticalW_def]; dsimp only [bicriticalW0Real]; push_cast; ring

private lemma bicriticalW_zero_cpow_half {P : StemCellParams} {t : ℝ} (ht : 0 ≤ t) :
    (bicriticalW P 0 t) ^ (1 / 2 : ℂ) = (Real.sqrt (bicriticalW0Real P t) : ℂ) := by
  have hw_nonneg : 0 ≤ bicriticalW0Real P t := by
    dsimp only [bicriticalW0Real]; have := P.lamB_pos; positivity
  rw [bicriticalW_zero_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hw_nonneg, ← Real.sqrt_eq_rpow]

private lemma bicriticalMu_mul_W0_cpow_half {P : StemCellParams} {t : ℝ} (ht : 0 ≤ t) :
    bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ) = (bicriticalArgReal P t : ℂ) := by
  rw [bicriticalW_zero_cpow_half ht, bicriticalMu_def]
  dsimp only [bicriticalArgReal]; push_cast; ring

private def bicriticalNormBessel (P : StemCellParams) (ν : ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.pi * bicriticalArgReal P t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
    Complex.exp (-(bicriticalArgReal P t : ℂ)) *
    Complex.besselI ν (bicriticalArgReal P t : ℂ)

private lemma tendsto_bicriticalNormBessel (P : StemCellParams) (ν : ℂ) :
    Tendsto (bicriticalNormBessel P ν) atTop (𝓝 1) :=
  (tendsto_sqrt_mul_cexp_neg_mul_besselI_complex ν).comp (tendsto_bicriticalArgReal_atTop P)

private lemma tendsto_bicriticalDenom (P : StemCellParams) :
    Tendsto (fun t : ℝ ↦
        bicriticalNormBessel P (-bicriticalTheta P) t +
          bicriticalConstC P 0 0 * bicriticalNormBessel P (bicriticalTheta P) t)
      atTop (𝓝 (1 + bicriticalConstC P 0 0)) := by
  have h1 := tendsto_bicriticalNormBessel P (-bicriticalTheta P)
  have h2 := (tendsto_bicriticalNormBessel P (bicriticalTheta P)).const_mul (bicriticalConstC P 0 0)
  rw [mul_one] at h2
  exact h1.add h2

private def bicriticalBesselRatio (P : StemCellParams) (t : ℝ) : ℂ :=
  let θ := bicriticalTheta P
  let μ := bicriticalMu P
  let C₀ := bicriticalConstC P 0 0
  let s := (bicriticalW P 0 t) ^ (1 / 2 : ℂ)
  ((-θ / (μ * s) * bicriticalNormBessel P (-θ) t + bicriticalNormBessel P (-θ + 1) t) +
    C₀ * (θ / (μ * s) * bicriticalNormBessel P θ t + bicriticalNormBessel P (θ + 1) t)) /
  (bicriticalNormBessel P (-θ) t + C₀ * bicriticalNormBessel P θ t)

private lemma tendsto_bicriticalW0_cpow_half_inv (P : StemCellParams) :
    Tendsto (fun t : ℝ ↦ ((bicriticalW P 0 t) ^ (1 / 2 : ℂ))⁻¹) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (bicriticalW0Real P t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_bicriticalW0Real_atTop P)
  refine (tendsto_ofReal_inv_atTop_asymptotics.comp hsqrt).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [bicriticalW_zero_cpow_half ht]

private lemma tendsto_bicriticalBesselRatio {P : StemCellParams}
    (hC0 : 1 + bicriticalConstC P 0 0 ≠ 0) :
    Tendsto (bicriticalBesselRatio P) atTop (𝓝 1) := by
  let θ := bicriticalTheta P
  let μ := bicriticalMu P
  let C₀ := bicriticalConstC P 0 0
  have h_inv_s : Tendsto (fun t : ℝ ↦ (μ * (bicriticalW P 0 t) ^ (1 / 2 : ℂ))⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_bicriticalW0_cpow_half_inv P).const_mul μ⁻¹
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    rw [mul_inv_rev, mul_comm]
  have h_num : Tendsto (fun t : ℝ ↦
      ((-θ / (μ * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) * bicriticalNormBessel P (-θ) t +
          bicriticalNormBessel P (-θ + 1) t) +
        C₀ * (θ / (μ * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) * bicriticalNormBessel P θ t +
          bicriticalNormBessel P (θ + 1) t)))
      atTop (𝓝 (1 + C₀)) := by
    have h1 := ((h_inv_s.const_mul (-θ)).mul (tendsto_bicriticalNormBessel P (-θ))).add
      (tendsto_bicriticalNormBessel P (-θ + 1))
    have h2 := (((h_inv_s.const_mul θ).mul (tendsto_bicriticalNormBessel P θ)).add
      (tendsto_bicriticalNormBessel P (θ + 1))).const_mul C₀
    simp only [mul_zero, zero_add, mul_one] at h1 h2
    have h12 := h1.add h2
    refine h12.congr fun t ↦ ?_
    simp only [div_eq_mul_inv]
  have hdiv := h_num.div (tendsto_bicriticalDenom P) hC0
  rw [div_self hC0] at hdiv
  exact hdiv

private lemma one_sub_bicriticalExtinctionProb_eq {P : StemCellParams} {t : ℝ} (ht : 0 < t) :
    1 - bicriticalExtinctionProb P t =
      2 / (bicriticalW P 0 t) ^ (1 / 2 : ℂ) * bicriticalBesselRatio P t +
        (2 / bicriticalMu P - 1) / bicriticalW P 0 t := by
  have hw_pos : 0 < bicriticalW0Real P t := by
    dsimp only [bicriticalW0Real]; have := P.lamB_pos; positivity
  have hw0 : bicriticalW P 0 t ≠ 0 := by
    rw [bicriticalW_zero_eq]; exact Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hs0 : (bicriticalW P 0 t) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [bicriticalW_zero_cpow_half ht.le]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hw_pos)
  have hμ0 : bicriticalMu P ≠ 0 := by
    have hA : (P.lamA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamA_pos.ne'
    have hB : (P.lamB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lamB_pos.ne'
    rw [bicriticalMu_def]; exact div_ne_zero (mul_ne_zero (by norm_num) hA) hB
  have harg_pos : 0 < bicriticalArgReal P t := by
    dsimp only [bicriticalArgReal]; have := P.lamA_pos; have := P.lamB_pos; positivity
  let Φ : ℂ := ((2 * Real.pi * bicriticalArgReal P t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
    Complex.exp (-(bicriticalArgReal P t : ℂ))
  have hΦ : Φ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))) (Complex.exp_ne_zero _)
  have hI (ν : ℂ) :
      Complex.besselI ν (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) =
        Φ⁻¹ * bicriticalNormBessel P ν t := by
    rw [bicriticalMu_mul_W0_cpow_half ht.le]
    dsimp only [bicriticalNormBessel, Φ]
    rw [← mul_assoc, inv_mul_cancel₀ hΦ, one_mul]
  have hquot :
      (((-bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
            bicriticalI0Minus P (bicriticalW P 0 t) + bicriticalI1Minus P (bicriticalW P 0 t)) +
          bicriticalConstC P 0 0 *
            (bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
              bicriticalI0Plus P (bicriticalW P 0 t) + bicriticalI1Plus P (bicriticalW P 0 t))) /
        (bicriticalI0Minus P (bicriticalW P 0 t) +
          bicriticalConstC P 0 0 * bicriticalI0Plus P (bicriticalW P 0 t))) =
      bicriticalBesselRatio P t := by
    rw [bicriticalI0Minus_def, bicriticalI0Plus_def, bicriticalI1Minus_def, bicriticalI1Plus_def]
    dsimp only [bicriticalBesselRatio]
    rw [hI (-bicriticalTheta P), hI (bicriticalTheta P), hI (-bicriticalTheta P + 1),
      hI (bicriticalTheta P + 1)]
    have hnum_fac :
        ((-bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
              (Φ⁻¹ * bicriticalNormBessel P (-bicriticalTheta P) t) +
            Φ⁻¹ * bicriticalNormBessel P (-bicriticalTheta P + 1) t) +
          bicriticalConstC P 0 0 *
            (bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
                (Φ⁻¹ * bicriticalNormBessel P (bicriticalTheta P) t) +
              Φ⁻¹ * bicriticalNormBessel P (bicriticalTheta P + 1) t)) =
        Φ⁻¹ * ((-bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
              bicriticalNormBessel P (-bicriticalTheta P) t +
            bicriticalNormBessel P (-bicriticalTheta P + 1) t) +
          bicriticalConstC P 0 0 *
            (bicriticalTheta P / (bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ)) *
                bicriticalNormBessel P (bicriticalTheta P) t +
              bicriticalNormBessel P (bicriticalTheta P + 1) t)) := by ring
    have hden_fac :
        Φ⁻¹ * bicriticalNormBessel P (-bicriticalTheta P) t +
          bicriticalConstC P 0 0 * (Φ⁻¹ * bicriticalNormBessel P (bicriticalTheta P) t) =
        Φ⁻¹ * (bicriticalNormBessel P (-bicriticalTheta P) t +
          bicriticalConstC P 0 0 * bicriticalNormBessel P (bicriticalTheta P) t) := by ring
    rw [hnum_fac, hden_fac, mul_div_mul_left _ _ (inv_ne_zero hΦ)]
  rw [bicriticalExtinctionProb_def, bicriticalFA_def, bicriticalFAOfConst_def, hquot]
  generalize bicriticalW P 0 t = w at hw0 ⊢
  generalize (bicriticalW P 0 t) ^ (1 / 2 : ℂ) = s at hs0 ⊢
  generalize bicriticalMu P = μ at hμ0 ⊢
  generalize bicriticalBesselRatio P t = Q
  field_simp [hw0, hs0, hμ0]; ring

/-- **Theorem 2(a), part 1 (Certain eventual extinction)**: in the bi-critical case $\alpha = 1/2$,
$p = 1/2$, the population extinction probability $E(t) = F_A(0, 0, t)$ converges to $1$ as
$t \to \infty$. -/
theorem theorem2a_bicritical_extinction_prob {P : StemCellParams}
    (hC0 : 1 + bicriticalConstC P 0 0 ≠ 0) :
    Tendsto (bicriticalExtinctionProb P) atTop (𝓝 1) := by
  have h_inv_w : Tendsto (fun t : ℝ ↦ (bicriticalW P 0 t)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_ofReal_inv_atTop_asymptotics.comp (tendsto_bicriticalW0Real_atTop P)).congr
      fun t ↦ ?_
    dsimp only [Function.comp_apply]; rw [bicriticalW_zero_eq]
  have h_sub : Tendsto (fun t : ℝ ↦ 1 - bicriticalExtinctionProb P t) atTop (𝓝 0) := by
    have hlim := (((tendsto_bicriticalW0_cpow_half_inv P).const_mul (2 : ℂ)).mul
      (tendsto_bicriticalBesselRatio hC0)).add
      (h_inv_w.const_mul (2 / bicriticalMu P - 1))
    simp only [mul_zero, zero_mul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_sub_bicriticalExtinctionProb_eq ht]
    simp only [div_eq_mul_inv]
  simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub h_sub

/-- **Theorem 2(a), part 2 (Inverse square-root convergence rate)**: in the bi-critical case
$\alpha = 1/2$, $p = 1/2$, $\sqrt{t}\,(1 - E(t)) \to 4 / \sqrt{\lambda_B}$ as $t \to \infty$. -/
theorem theorem2a_bicritical_extinction_rate {P : StemCellParams}
    (hC0 : 1 + bicriticalConstC P 0 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - bicriticalExtinctionProb P t))
      atTop (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
  have hB : 0 < P.lamB := P.lamB_pos
  have h_ratio_real : Tendsto (fun t : ℝ ↦ Real.sqrt t / Real.sqrt (bicriticalW0Real P t))
      atTop (𝓝 (2 / Real.sqrt P.lamB)) := by
    have hinv : Tendsto (fun t : ℝ ↦ P.lamB / 4 + t⁻¹) atTop (𝓝 (P.lamB / 4)) := by
      simpa using (tendsto_const_nhds (x := P.lamB / 4)).add tendsto_inv_atTop_zero
    have hsqrt : Tendsto (fun t : ℝ ↦ (Real.sqrt (P.lamB / 4 + t⁻¹))⁻¹)
        atTop (𝓝 (Real.sqrt (P.lamB / 4))⁻¹) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hinv).inv₀
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have hval : (Real.sqrt (P.lamB / 4))⁻¹ = 2 / Real.sqrt P.lamB := by
      rw [Real.sqrt_div hB.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], inv_div]
    rw [hval] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : bicriticalW0Real P t = t * (P.lamB / 4 + t⁻¹) := by
      dsimp only [bicriticalW0Real]; field_simp [ht.ne']
    rw [h1, Real.sqrt_mul ht.le, div_mul_eq_div_div,
      div_self (Real.sqrt_ne_zero'.mpr ht), one_div]
  have h_sub_real : Tendsto (fun t : ℝ ↦ Real.sqrt t / bicriticalW0Real P t) atTop (𝓝 0) := by
    have hgrow : Tendsto (fun t : ℝ ↦ P.lamB / 4 * Real.sqrt t + (Real.sqrt t)⁻¹) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg t)))
        (Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity))
    refine (tendsto_inv_atTop_zero.comp hgrow).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs0 : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    dsimp only [bicriticalW0Real, Function.comp_apply]
    field_simp [hs0]; rw [hsq]
  have h_term1 : Tendsto (fun t : ℝ ↦
      (Real.sqrt t : ℂ) * (2 / (bicriticalW P 0 t) ^ (1 / 2 : ℂ) * bicriticalBesselRatio P t))
      atTop (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
    have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_ratio_real).const_mul
      (2 : ℂ)).mul (tendsto_bicriticalBesselRatio hC0)
    have hlim : (2 : ℂ) * ((2 / Real.sqrt P.lamB : ℝ) : ℂ) * 1 =
        ((4 / Real.sqrt P.lamB : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply]
    rw [bicriticalW_zero_cpow_half ht, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have h_term2 : Tendsto (fun t : ℝ ↦
      (Real.sqrt t : ℂ) * ((2 / bicriticalMu P - 1) / bicriticalW P 0 t))
      atTop (𝓝 0) := by
    have h2 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_sub_real).const_mul
      (2 / bicriticalMu P - 1))
    rw [Complex.ofReal_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards with t
    dsimp only [Function.comp_apply]
    rw [bicriticalW_zero_eq, Complex.ofReal_div]
    ring
  have hsum := h_term1.add h_term2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_sub_bicriticalExtinctionProb_eq ht, mul_add]

/-- **Theorem 2(a) (Bi-critical extinction asymptotics)**: asymptotic formula for
`bicriticalExtinctionProb P`, showing $E(t) \to 1$ and
$\sqrt{t}\,(1 - E(t)) \to 4 / \sqrt{\lambda_B}$ as $t \to \infty$ (while
`theorem2a_bicritical_backward_asymptotics` couples `P.IsBicritical` to any backward ODE
solution). -/
theorem theorem2a_bicritical_asymptotics {P : StemCellParams}
    (hC0 : 1 + bicriticalConstC P 0 0 ≠ 0) :
    Tendsto (bicriticalExtinctionProb P) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - bicriticalExtinctionProb P t))
        atTop (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) :=
  ⟨theorem2a_bicritical_extinction_prob hC0, theorem2a_bicritical_extinction_rate hC0⟩

/-- **Theorem 2(a), ODE-coupled form (Bi-critical extinction asymptotics)**: in the bi-critical
case $\alpha = 1/2$, $p = 1/2$, any solution $(F_A, F_B)$ of the backward Kolmogorov ODE system on
$[0, \infty)$ initialized at $(0, 0)$ satisfies $F_A(t) \to 1$ and
$\sqrt{t}\,(1 - F_A(t)) \to 4 / \sqrt{\lambda_B}$ as $t \to \infty$. -/
theorem theorem2a_bicritical_backward_asymptotics {P : StemCellParams} (h : P.IsBicritical)
    {FA FB : ℝ → ℂ} (hsys : SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB)
    (hC_den : (bicriticalTheta P / bicriticalMu P * bicriticalI0Plus P 1 + bicriticalI1Plus P 1) -
      bicriticalKappa P 0 0 * bicriticalI0Plus P 1 ≠ 0)
    (hT0 : bicriticalI0Minus P 1 + bicriticalConstC P 0 0 * bicriticalI0Plus P 1 ≠ 0)
    (hS_nz : ∀ t ∈ Ici (0 : ℝ),
      bicriticalI0Minus P (bicriticalW P 0 t) +
        bicriticalConstC P 0 0 * bicriticalI0Plus P (bicriticalW P 0 t) ≠ 0)
    (hC0 : 1 + bicriticalConstC P 0 0 ≠ 0) :
    Tendsto FA atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - FA t))
        atTop (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
  have hy : 1 - (0 : ℂ) ∈ Complex.slitPlane := by
    rw [sub_zero, Complex.mem_slitPlane_iff]
    exact Or.inl (by norm_num)
  have hC_den' :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      let sqrt1y : ℂ := (1 - (0 : ℂ)) ^ (1 / 2 : ℂ)
      (bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 +
        bicriticalI1Plus P w0) - bicriticalKappa P 0 0 * bicriticalI0Plus P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one, Complex.one_cpow, mul_one]
    exact hC_den
  have hT0' :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      bicriticalI0Minus P w0 + bicriticalConstC P 0 0 * bicriticalI0Plus P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one]
    exact hT0
  have hS_slit : ∀ t ∈ Ici (0 : ℝ), bicriticalW P 0 t ∈ Complex.slitPlane := by
    intro t ht
    rw [bicriticalW_zero_eq, Complex.mem_slitPlane_iff]
    left
    rw [Complex.ofReal_re]
    dsimp only [bicriticalW0Real]
    have hB : 0 < P.lamB := P.lamB_pos
    have ht0 : 0 ≤ t := ht
    positivity
  have hsol : SatisfiesBackwardSystem P 0 0 (Ici 0) (bicriticalFA P 0 0) (bicriticalFB P 0 0) :=
    theorem1a_bicritical_pgf h 0 0 (Ici 0) hy hC_den' hT0' hS_slit hS_nz
  have hev : FA =ᶠ[atTop] bicriticalExtinctionProb P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [bicriticalExtinctionProb_def]
    exact (satisfiesBackwardSystem_unique_of_Ici hsys hsol ht).1
  obtain ⟨hlim1, hlim2⟩ := theorem2a_bicritical_asymptotics hC0
  refine ⟨hlim1.congr' hev.symm, hlim2.congr' ?_⟩
  filter_upwards [hev] with t ht
  rw [ht]

end Papers.arxiv_2204_11941

end
