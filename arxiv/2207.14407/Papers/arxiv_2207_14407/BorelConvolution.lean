module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Borel–Laplace Convolution and Beta-Kernel Helpers

Helper measure-theoretic convolution, Beta-kernel integral, and dominated-convergence bounds used
by `LateralBorel` for evaluating directional Borel–Laplace resummations $S_\theta \Phi_{p,np}$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2207_14407

/-- Real Beta kernel $u^{-1/2} (1 - u)^{-1/2}$ on $(0, 1)$. -/
noncomputable def betaKernelReal (u : ℝ) : ℝ :=
  u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)

theorem betaKernelReal_apply (u : ℝ) :
    betaKernelReal u = u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) := by
  rw [betaKernelReal]

theorem betaKernelReal_nonneg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ betaKernelReal u :=
  mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)

theorem betaKernelReal_continuousOn : ContinuousOn betaKernelReal (Ioo (0 : ℝ) 1) :=
  ((continuousOn_id : ContinuousOn id (Ioo (0 : ℝ) 1)).rpow_const
      fun _ hu ↦ Or.inl hu.1.ne').mul
    (((continuousOn_const.sub continuousOn_id :
        ContinuousOn (fun u : ℝ ↦ 1 - u) (Ioo (0 : ℝ) 1))).rpow_const fun _ hu ↦
      Or.inl (sub_ne_zero.mpr hu.2.ne'))

theorem betaKernelReal_integrableOn : IntegrableOn betaKernelReal (Ioo (0 : ℝ) 1) volume := by
  have hsqrt4 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 2 := by
    rw [one_div, Real.inv_rpow (by norm_num),
      show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), inv_inv,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : IntegrableOn betaKernelReal (Ioo (0 : ℝ) (3 / 4)) volume := by
    have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Ioo (0 : ℝ) (3 / 4)) volume :=
      (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 3 / 4)
          (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1.mono_set Ioo_subset_Ioc_self
    refine (hr.const_mul 2).mono'
      ((betaKernelReal_continuousOn.mono fun u (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) ↦
          ⟨hu.1, hu.2.trans (by norm_num)⟩).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 3 / 4))] with u hu
    have hsub : (1 / 4 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have hle : (1 - u) ^ (-(1 : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hsub (by norm_num)).trans hsqrt4.le
    rw [betaKernelReal, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith) _)), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu.1.le _)
  have h2 : IntegrableOn betaKernelReal (Ioo (1 / 4 : ℝ) 1) volume := by
    have hr : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(1 : ℝ) / 2))
        (Ioo (1 / 4 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 : ℝ) / 2)) volume (1 / 4) 1 := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow'
          (a := (0 : ℝ)) (b := 3 / 4) (r := -(1 : ℝ) / 2) (by norm_num)).symm
        convert h0.comp_sub_left 1 using 1 <;> norm_num
      exact hi.1.mono_set Ioo_subset_Ioc_self
    refine (hr.const_mul 2).mono'
      ((betaKernelReal_continuousOn.mono fun u (hu : u ∈ Ioo (1 / 4 : ℝ) 1) ↦
          ⟨hu.1.trans' (by norm_num), hu.2⟩).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (1 / 4 : ℝ)) (b := 1))] with u hu
    have hle : u ^ (-(1 : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1.le (by norm_num)).trans hsqrt4.le
    rw [betaKernelReal, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  refine (h1.union h2).mono_set fun u hu ↦ ?_
  rcases lt_or_ge u (3 / 4) with hlt | hge
  · exact Or.inl ⟨hu.1, hlt⟩
  · exact Or.inr ⟨by linarith, hu.2⟩

theorem integral_betaKernelReal : ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u = Real.pi := by
  have him : (fun x : ℝ ↦ Real.sin x ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨x, hx, rfl⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
      have hc := Real.cos_pos_of_mem_Ioo ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩
      exact ⟨sq_pos_of_pos hs, by nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hc]⟩
    · intro hs
      refine ⟨Real.arcsin (Real.sqrt s), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs.1),
        Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' one_pos).mpr
          (by norm_num; exact hs.2))⟩, ?_⟩
      dsimp only
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs.2.le),
        Real.sq_sqrt hs.1.le]
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (f := fun x : ℝ ↦ Real.sin x ^ 2)
    (convex_Ioo (0 : ℝ) (Real.pi / 2))
    (fun x _ ↦ ((Real.hasDerivAt_sin x).pow 2 |>.congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx ↦ (mul_pos (mul_pos two_pos
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))))
      (Real.cos_pos_of_mem_Ioo
        ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩)).ne')
    betaKernelReal
  rw [him] at hch
  rw [hch]
  have hcongr : ∫ x in Ioo (0 : ℝ) (Real.pi / 2),
      |2 * Real.sin x * Real.cos x| • betaKernelReal (Real.sin x ^ 2) =
      ∫ x in Ioo (0 : ℝ) (Real.pi / 2), (2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
    have hc := Real.cos_pos_of_mem_Ioo ⟨hx.1.trans' (by linarith [Real.pi_pos]), hx.2⟩
    have h1 : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    have hsr : (Real.sin x ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sin x)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
    have hcr : (Real.cos x ^ 2) ^ (-(1 : ℝ) / 2) = (Real.cos x)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos two_pos hs) hc), betaKernelReal, h1, hsr, hcr]
    field_simp [hs.ne', hc.ne']
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by positivity)]
  ring

theorem mul_sqrt_div {A : ℝ} (hA : 0 < A) :
    (A / Real.pi) * Real.sqrt (Real.pi / A) = Real.sqrt (A / Real.pi) := by
  have hsqA : A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hA.le).symm
  have hsqPi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hA.le]
  conv_lhs => lhs; rw [hsqA, hsqPi]
  field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

theorem integrableOn_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t) * t ^ (-(1 : ℝ) / 2)) (Ioi 0) volume := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := b)
    (by norm_num) hb).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, mul_comm, neg_mul]

theorem integral_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * t ^ (-(1 : ℝ) / 2) = Real.sqrt (Real.pi / b) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := b) (by norm_num) hb
  have heq : (fun t : ℝ ↦ Real.exp (-b * t) * t ^ (-(1 : ℝ) / 2)) =
      fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(b * t)) := by
    ext t; rw [show (-(1 : ℝ) / 2) = (1 / 2 : ℝ) - 1 by ring, mul_comm, neg_mul]
  rw [heq, h, Real.Gamma_one_half_eq, one_div, Real.inv_rpow hb.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, mul_comm]

theorem integrableOn_pert_laplace {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-A * s) * betaKernelReal s) (Ioo 0 1) volume := by
  refine (betaKernelReal_integrableOn).mono'
    (((Continuous.continuousOn (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul betaKernelReal_continuousOn).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (betaKernelReal_nonneg hs))]
  exact mul_le_of_le_one_left (betaKernelReal_nonneg hs)
    (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))

theorem integrableOn_np_laplace {A : ℝ} (hA : 0 < A) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2)))
      (Ioi 0) volume := by
  refine (integrableOn_exp_neg_mul_rpow_neg_half hA).mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2)))
        (Ioi 0) :=
      (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (((by fun_prop : ContinuousOn (fun s : ℝ ↦ s) (Ioi 0)).rpow_const
            fun _ hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul
          (((by fun_prop : ContinuousOn (fun s : ℝ ↦ 1 + s) (Ioi 0)).rpow_const
            fun _ hs ↦ Or.inl (by linarith [mem_Ioi.mp hs]))))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hnn : 0 ≤ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hs0.le _)
        (Real.rpow_nonneg (by linarith) _))
    have hle1 : (1 + s) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + s := by linarith
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    rw [Real.norm_of_nonneg hnn]
    calc Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2))
        ≤ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hs0.le _)) (Real.exp_pos _).le
      _ = Real.exp (-A * s) * s ^ (-(1 : ℝ) / 2) := by ring

theorem integrableOn_shifted_np_laplace {A : ℝ} (hA : 0 < A) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)))
      (Ioi 1) volume := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)))
      (Ioi 1) :=
    (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (((by fun_prop : ContinuousOn (fun s : ℝ ↦ s) (Ioi 1)).rpow_const
          fun _ hs ↦ Or.inl (by linarith [mem_Ioi.mp hs])).mul
        (((by fun_prop : ContinuousOn (fun s : ℝ ↦ s - 1) (Ioi 1)).rpow_const
          fun _ hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioi.mp hs).ne'))))
  have h1 : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)))
      (Ioo 1 2) volume := by
    have hr : IntegrableOn (fun s : ℝ ↦ (s - 1) ^ (-(1 : ℝ) / 2)) (Ioo 1 2) volume := by
      have hi : IntervalIntegrable (fun s : ℝ ↦ (s - 1) ^ (-(1 : ℝ) / 2)) volume 1 2 := by
        have h0 := intervalIntegral.intervalIntegrable_rpow'
          (a := (0 : ℝ)) (b := 1) (r := -(1 : ℝ) / 2) (by norm_num)
        convert h0.comp_sub_right 1 using 1 <;> norm_num
      exact hi.1.mono_set Ioo_subset_Ioc_self
    refine hr.mono' ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (1 : ℝ)) (b := 2))] with s hs
    have hnn : 0 ≤ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
        (Real.rpow_nonneg (by linarith [hs.1]) _))
    have hexp : Real.exp (-A * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    have hs1 : s ^ (-(1 : ℝ) / 2) ≤ 1 := by
      simpa using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hs.1.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    rw [Real.norm_of_nonneg hnn]
    calc Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2))
        ≤ 1 * (1 * (s - 1) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul hexp
            (mul_le_mul_of_nonneg_right hs1 (Real.rpow_nonneg (by linarith [hs.1]) _))
            (mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
              (Real.rpow_nonneg (by linarith [hs.1]) _)) (by norm_num)
      _ = (s - 1) ^ (-(1 : ℝ) / 2) := by ring
  have h2 : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)))
      (Ici 2) volume := by
    have he : IntegrableOn (fun s : ℝ ↦ Real.exp (-A * s)) (Ici 2) volume :=
      (integrableOn_exp_mul_Ioi (a := -A) (by linarith) 0).mono_set fun _ hs ↦
        mem_Ioi.mpr (by linarith [mem_Ici.mp hs])
    refine he.mono'
      ((hcont.mono fun _ hs ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hs])).aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (2 : ℝ)))] with s hs
    have hs2 : 2 ≤ s := mem_Ici.mp hs
    have hnn : 0 ≤ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _))
    have hs1 : s ^ (-(1 : ℝ) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith)
        (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    have hsm1 : (s - 1) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith)
        (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    rw [Real.norm_of_nonneg hnn]
    calc Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2))
        ≤ Real.exp (-A * s) * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hs1 hsm1 (Real.rpow_nonneg (by linarith) _) (by norm_num))
            (Real.exp_pos _).le
      _ = Real.exp (-A * s) := by ring
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases lt_or_ge s 2 with hlt | hge
  · exact Or.inl ⟨mem_Ioi.mp hs, hlt⟩
  · exact Or.inr hge

theorem integral_shifted_np_laplace {A : ℝ} :
    ∫ s in Ioi (1 : ℝ), Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)) =
      Real.exp (-A) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-A * t) * (t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) :=
  by
  have him : (fun t : ℝ ↦ 1 + t) '' Ioi 0 = Ioi 1 := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])
    · intro hs; refine ⟨s - 1, mem_Ioi.mpr (by linarith [mem_Ioi.mp hs]), by ring⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (f := fun t : ℝ ↦ 1 + t) (convex_Ioi 0)
    (fun t _ ↦ ((hasDerivAt_id t).const_add 1).hasDerivWithinAt) (fun _ _ ↦ one_ne_zero)
    (fun s : ℝ ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)))
  rw [him] at hch
  rw [hch, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_of_pos one_pos, smul_eq_mul, one_mul,
    show -A * (1 + t) = -A + -A * t by ring, Real.exp_add, add_sub_cancel_left]
  ring

/-- General Laplace convolution identity with the $t^{-1/2}$ kernel. -/
theorem laplace_rpow_convolution {A : ℝ} (hA : 0 < A) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioi 0) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun s ↦ Real.exp (-A * s) * g s) S volume) :
    Real.sqrt (Real.pi / A) * (∫ s in S, Real.exp (-A * s) * g s) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) *
        ∫ u in Ioo (0 : ℝ) 1,
          if r * u ∈ S then r ^ (1 / 2 : ℝ) * g (r * u) * (1 - u) ^ (-(1 : ℝ) / 2) else 0 := by
  let μ := volume.restrict S
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hm_g : AEStronglyMeasurable g μ := by
    have h1 := hg_int.aestronglyMeasurable
    have h2 : Continuous (fun s : ℝ ↦ Real.exp (A * s)) := by fun_prop
    refine (h2.aestronglyMeasurable.mul h1).congr ?_
    filter_upwards with s
    simp [← mul_assoc, ← Real.exp_add]
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < p.2 then Real.exp (-A * p.2) * g p.1 * (p.2 - p.1) ^ (-(1 : ℝ) / 2) else 0
  have hm_prod : AEStronglyMeasurable F (μ.prod ν) := by
    have hmeas_cond : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1) (μ.prod ν) :=
      hm_g.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        Real.exp (-A * p.2) * (p.2 - p.1) ^ (-(1 : ℝ) / 2)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable).mul
        ((continuous_snd.sub continuous_fst).measurable.pow_const _)
    have hmul := hm2.aestronglyMeasurable.mul hm1
    refine (hmul.indicator hmeas_cond).congr ?_
    filter_upwards with p
    by_cases hp : p.1 < p.2 <;> simp [F, Set.indicator, hp, mul_comm, mul_left_comm]
  have hshift_eq : ∀ s : ℝ, 0 < s →
      Integrable (fun r : ℝ ↦ F (s, r)) ν ∧
      ∫ r in Ioi (0 : ℝ), F (s, r) =
        Real.sqrt (Real.pi / A) * (Real.exp (-A * s) * g s) := by
    intro s hs
    let base : ℝ → ℝ := fun v ↦
      Real.exp (-A * (s + v)) * g s * v ^ (-(1 : ℝ) / 2)
    have hbase_intOn : IntegrableOn base (Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_rpow_neg_half hA).const_mul (Real.exp (-A * s) * g s))
        (fun v _ ↦ ?_) measurableSet_Ioi
      dsimp only [base]
      rw [show -A * (s + v) = -A * s + -A * v by ring, Real.exp_add]
      ring
    have hbase_ind : Integrable ((Ioi (0 : ℝ)).indicator base) volume :=
      hbase_intOn.integrable_indicator measurableSet_Ioi
    have hcomp : Integrable (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator base) (r - s)) volume :=
      hbase_ind.comp_sub_right s
    have hF_eq : (fun r : ℝ ↦ F (s, r)) =ᵐ[ν]
        (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator base) (r - s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (_ : 0 < r)
      simp only [F, Set.indicator, mem_Ioi, sub_pos, base]
      by_cases hsr : s < r <;> simp [hsr, add_sub_cancel]
    have hF_int : Integrable (fun r : ℝ ↦ F (s, r)) ν :=
      (hcomp.restrict).congr hF_eq.symm
    refine ⟨hF_int, ?_⟩
    rw [integral_congr_ae hF_eq,
      ← integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    have hfull_eq :
        (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator base) (r - s)) =
        fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator base) (r - s) := by
      ext r
      simp only [Set.indicator, mem_Ioi, sub_pos]
      by_cases hr : 0 < r <;> by_cases hsr : s < r <;> simp [hr, hsr]
      linarith
    change ∫ r, (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator base) (r - s)) r = _
    rw [hfull_eq, integral_sub_right_eq_self (μ := volume) _ s,
      integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    calc ∫ v in Ioi (0 : ℝ), base v
        = ∫ v in Ioi (0 : ℝ), (Real.exp (-A * s) * g s) *
            (Real.exp (-A * v) * v ^ (-(1 : ℝ) / 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
          dsimp only [base]
          rw [show -A * (s + v) = -A * s + -A * v by ring, Real.exp_add]; ring
      _ = (Real.exp (-A * s) * g s) * Real.sqrt (Real.pi / A) := by
          rw [integral_const_mul, integral_exp_neg_mul_rpow_neg_half hA]
      _ = Real.sqrt (Real.pi / A) * (Real.exp (-A * s) * g s) := mul_comm _ _
  have hF_int_prod : Integrable F (μ.prod ν) := by
    rw [MeasureTheory.integrable_prod_iff hm_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hS_meas] with s hs
      exact (hshift_eq s (hS_sub hs)).1
    · have hnorm_eq : (fun s : ℝ ↦ ∫ r, ‖F (s, r)‖ ∂ν) =ᵐ[μ]
          fun s : ℝ ↦ Real.sqrt (Real.pi / A) * ‖Real.exp (-A * s) * g s‖ := by
        filter_upwards [ae_restrict_mem hS_meas] with s hs
        have hs_pos : 0 < s := hS_sub hs
        have hpos_int : ∫ r in Ioi (0 : ℝ), ‖F (s, r)‖ =
            Real.sqrt (Real.pi / A) * (Real.exp (-A * s) * ‖g s‖) := by
          let Fabs : ℝ × ℝ → ℝ := fun p ↦
            if p.1 < p.2 then Real.exp (-A * p.2) * ‖g p.1‖ * (p.2 - p.1) ^ (-(1 : ℝ) / 2) else 0
          have hnormF : (fun r : ℝ ↦ ‖F (s, r)‖) = fun r : ℝ ↦ Fabs (s, r) := by
            ext r; simp only [F, Fabs]
            by_cases hsr : s < r
            · simp only [hsr, ↓reduceIte, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
                Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsr.le) _), Real.norm_eq_abs]
            · simp [hsr]
          rw [hnormF]
          let baseAbs : ℝ → ℝ := fun v ↦
            Real.exp (-A * (s + v)) * ‖g s‖ * v ^ (-(1 : ℝ) / 2)
          have hFabs_eq : (fun r : ℝ ↦ Fabs (s, r)) =ᵐ[ν]
              (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator baseAbs) (r - s)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (_ : 0 < r)
            simp only [Fabs, Set.indicator, mem_Ioi, sub_pos, baseAbs]
            by_cases hsr : s < r <;> simp [hsr, add_sub_cancel]
          rw [integral_congr_ae hFabs_eq,
            ← integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
          have hfull : (Ioi (0 : ℝ)).indicator
              (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator baseAbs) (r - s)) =
              fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator baseAbs) (r - s) := by
            ext r; simp only [Set.indicator, mem_Ioi, sub_pos]
            by_cases hr : 0 < r <;> by_cases hsr : s < r <;> simp [hr, hsr]
            linarith
          change ∫ r, (Ioi (0 : ℝ)).indicator
              (fun r : ℝ ↦ ((Ioi (0 : ℝ)).indicator baseAbs) (r - s)) r = _
          rw [hfull, integral_sub_right_eq_self (μ := volume) _ s,
            integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
          calc ∫ v in Ioi (0 : ℝ), baseAbs v
              = ∫ v in Ioi (0 : ℝ), (Real.exp (-A * s) * ‖g s‖) *
                  (Real.exp (-A * v) * v ^ (-(1 : ℝ) / 2)) := by
                refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
                dsimp only [baseAbs]
                rw [show -A * (s + v) = -A * s + -A * v by ring, Real.exp_add]; ring
            _ = Real.sqrt (Real.pi / A) * (Real.exp (-A * s) * ‖g s‖) := by
                rw [integral_const_mul, integral_exp_neg_mul_rpow_neg_half hA, mul_comm]
        rw [hpos_int, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hg_int.norm.const_mul (Real.sqrt (Real.pi / A))).congr hnorm_eq.symm
  have hLHS : Real.sqrt (Real.pi / A) * (∫ s in S, Real.exp (-A * s) * g s) =
      ∫ s in S, ∫ r in Ioi (0 : ℝ), F (s, r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae hS_meas ?_
    filter_upwards with s hs
    exact (hshift_eq s (hS_sub hs)).2.symm
  rw [hLHS, MeasureTheory.integral_integral_swap hF_int_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hS_ind : (∫ s in S, F (s, r)) =
      ∫ s in Ioo (0 : ℝ) r,
        if s ∈ S then Real.exp (-A * r) * g s * (r - s) ^ (-(1 : ℝ) / 2) else 0 := by
    rw [← integral_indicator hS_meas, ← integral_indicator measurableSet_Ioo]
    congr 1; ext s
    simp only [Set.indicator, mem_Ioo]
    by_cases hs : s ∈ S
    · have hs0 : 0 < s := hS_sub hs
      by_cases hsr : s < r <;> simp [F, hs, hs0, hsr]
    · simp [F, hs]
  rw [hS_ind]
  have him : (fun u : ℝ ↦ r * u) '' Ioo 0 1 = Ioo 0 r := by
    ext s; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_pos hr hu.1, by nlinarith [hu.2]⟩
    · intro hs
      refine ⟨s / r, ⟨div_pos hs.1 hr, (div_lt_one hr).mpr hs.2⟩, ?_⟩
      exact mul_div_cancel₀ s hr.ne'
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (f := fun u : ℝ ↦ r * u) (convex_Ioo (0 : ℝ) 1)
    (fun u _ ↦ (((hasDerivAt_id u).const_mul r).congr_deriv (mul_one r)).hasDerivWithinAt)
    (fun _ _ ↦ hr.ne')
    (fun s : ℝ ↦ if s ∈ S then Real.exp (-A * r) * g s * (r - s) ^ (-(1 : ℝ) / 2) else 0)
  rw [him] at hch
  rw [hch, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [abs_of_pos hr, smul_eq_mul]
  by_cases hru : r * u ∈ S
  · simp only [hru, ↓reduceIte]
    have hsub_eq : r - r * u = r * (1 - u) := by ring
    rw [hsub_eq, Real.mul_rpow hr.le (sub_nonneg.mpr hu.2.le)]
    have hrr : r * r ^ (-(1 : ℝ) / 2) = r ^ (1 / 2 : ℝ) := by
      have h1 : r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      conv_lhs => lhs; rw [h1]
      rw [← Real.rpow_add hr]
      congr 1; norm_num
    calc r * (Real.exp (-A * r) * g (r * u) *
            (r ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)))
        = Real.exp (-A * r) *
            ((r * r ^ (-(1 : ℝ) / 2)) * g (r * u) * (1 - u) ^ (-(1 : ℝ) / 2)) := by
          ring
      _ = Real.exp (-A * r) * (r ^ (1 / 2 : ℝ) * g (r * u) * (1 - u) ^ (-(1 : ℝ) / 2)) := by
          rw [hrr]
  · simp [hru]

/-- Dominating integrand on $(0, \infty) \times (0, 1)$ for the ray-to-branch-cut limit of
$\widetilde{B\Phi_p}$. -/
noncomputable def borelDomBound (A : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-A * p.1) * betaKernelReal p.2 * |1 - p.1 * p.2| ^ (-(1 : ℝ) / 2)

theorem borelDomBound_apply (A : ℝ) (p : ℝ × ℝ) :
    borelDomBound A p =
      Real.exp (-A * p.1) * betaKernelReal p.2 * |1 - p.1 * p.2| ^ (-(1 : ℝ) / 2) := by
  rw [borelDomBound]

theorem integral_exp_neg_mul_abs_sub_le {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2)) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2) ≤
        (3 * Real.sqrt 2 + Real.sqrt Real.pi) / A := by
  let f : ℝ → ℝ := fun r ↦ Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2)
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have h12u : 1 / (2 * u) < 1 / u := by
    rw [div_lt_div_iff₀ (by positivity) hu0]; nlinarith
  have hm_f : Measurable f :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
      (((continuous_const.sub (continuous_id.mul continuous_const)).abs.measurable).pow_const _)
  -- Region 1: Ioo 0 (1 / (2 * u))
  have hf1 : IntegrableOn f (Ioo 0 (1 / (2 * u))) volume ∧
      ∫ r in Ioo (0 : ℝ) (1 / (2 * u)), f r ≤ Real.sqrt 2 / A := by
    have hdom : IntegrableOn (fun r : ℝ ↦ Real.sqrt 2 * Real.exp (-A * r))
        (Ioo 0 (1 / (2 * u))) volume :=
      ((integrableOn_exp_mul_Ioi (a := -A) (by linarith) 0).mono_set
        Ioo_subset_Ioi_self).const_mul _
    have hint1 : IntegrableOn f (Ioo 0 (1 / (2 * u))) volume := by
      refine hdom.mono' (hm_f.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hge : 1 / 2 ≤ |1 - r * u| := by
        have hlt : r * u < 1 / 2 := by
          calc r * u < (1 / (2 * u)) * u := mul_lt_mul_of_pos_right hr.2 hu0
            _ = 1 / 2 := by field_simp [hu0.ne']
        rw [abs_of_pos (by linarith)]
        linarith
      have hrp : |1 - r * u| ^ (-(1 : ℝ) / 2) ≤ Real.sqrt 2 := by
        have h :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
        refine h.trans_eq ?_
        rw [one_div, Real.inv_rpow (by norm_num),
          show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), inv_inv,
          ← Real.sqrt_eq_rpow]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
      calc Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2)
          ≤ Real.exp (-A * r) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hrp (Real.exp_pos _).le
        _ = Real.sqrt 2 * Real.exp (-A * r) := mul_comm _ _
    refine ⟨hint1, ?_⟩
    have hle : ∫ r in Ioo (0 : ℝ) (1 / (2 * u)), f r ≤
        ∫ r in Ioi (0 : ℝ), Real.sqrt 2 * Real.exp (-A * r) := by
      calc ∫ r in Ioo (0 : ℝ) (1 / (2 * u)), f r
          ≤ ∫ r in Ioo (0 : ℝ) (1 / (2 * u)), Real.sqrt 2 * Real.exp (-A * r) := by
            refine setIntegral_mono_on hint1 hdom measurableSet_Ioo fun r hr ↦ ?_
            have hlt : r * u < 1 / 2 := by
              calc r * u < (1 / (2 * u)) * u := mul_lt_mul_of_pos_right hr.2 hu0
                _ = 1 / 2 := by field_simp [hu0.ne']
            have hge : 1 / 2 ≤ |1 - r * u| := by rw [abs_of_pos (by linarith)]; linarith
            have hrp : |1 - r * u| ^ (-(1 : ℝ) / 2) ≤ Real.sqrt 2 := by
              have h := Real.rpow_le_rpow_of_nonpos
                (by norm_num) hge (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
              refine h.trans_eq ?_
              rw [one_div, Real.inv_rpow (by norm_num),
                show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), inv_inv,
                ← Real.sqrt_eq_rpow]
            calc Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2)
                ≤ Real.exp (-A * r) * Real.sqrt 2 :=
                  mul_le_mul_of_nonneg_left hrp (Real.exp_pos _).le
              _ = Real.sqrt 2 * Real.exp (-A * r) := mul_comm _ _
        _ ≤ ∫ r in Ioi (0 : ℝ), Real.sqrt 2 * Real.exp (-A * r) := by
            refine setIntegral_mono_set
              ((integrableOn_exp_mul_Ioi (a := -A) (by linarith) 0).const_mul (Real.sqrt 2))
              (Eventually.of_forall fun r ↦ by positivity) (Eventually.of_forall fun _ hr ↦ hr.1)
    have hIoi_exp : ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) = A⁻¹ := by
      rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div,
        div_neg, neg_neg, one_div]
    rw [integral_const_mul, hIoi_exp, ← div_eq_mul_inv] at hle
    exact hle
  -- Region 2: Ico (1 / (2 * u)) (1 / u)
  have hf2 : IntegrableOn f (Ico (1 / (2 * u)) (1 / u)) volume ∧
      ∫ r in Ico (1 / (2 * u)) (1 / u), f r ≤ 2 * Real.sqrt 2 / A := by
    let C := Real.exp (-A / (2 * u))
    have hsub_int : IntegrableOn (fun r : ℝ ↦ C * (1 - r * u) ^ (-(1 : ℝ) / 2))
        (Ico (1 / (2 * u)) (1 / u)) volume := by
      have him : (fun s : ℝ ↦ (1 - s) / u) '' Ioc 0 (1 / 2) = Ico (1 / (2 * u)) (1 / u) := by
        ext r; constructor
        · rintro ⟨s, hs, rfl⟩
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith [hs.2]
          · rw [div_lt_div_iff₀ hu0 hu0]; nlinarith [hs.1]
        · intro hr
          refine ⟨1 - r * u, ⟨sub_pos.mpr ((lt_div_iff₀ hu0).mp hr.2), ?_⟩, ?_⟩
          · have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp hr.1
            linarith
          · field_simp [hu0.ne']; ring
      have h0 : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2)) (Ioc 0 (1 / 2)) volume :=
        (intervalIntegral.intervalIntegrable_rpow'
          (a := (0 : ℝ)) (b := 1 / 2) (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1
      rw [← him, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        (f := fun s : ℝ ↦ (1 - s) / u) measurableSet_Ioc
        (fun s _ ↦ (((hasDerivAt_id s).const_sub 1).div_const u).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ by dsimp only at h; field_simp [hu0.ne'] at h; linarith)]
      refine IntegrableOn.congr_fun (h0.const_mul (C / u)) (fun s _ ↦ ?_) measurableSet_Ioc
      have hrew : (1 - (1 - s) / u * u) = s := by field_simp [hu0.ne']; ring
      have hd : |-(1 : ℝ) / u| = u⁻¹ := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos hu0, one_div]
      simp only [smul_eq_mul, hrew]
      rw [hd]
      ring
    have hint2 : IntegrableOn f (Ico (1 / (2 * u)) (1 / u)) volume := by
      refine hsub_int.mono' (hm_f.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      have hru : r * u < 1 := (lt_div_iff₀ hu0).mp hr.2
      have hexp : Real.exp (-A * r) ≤ C := by
        dsimp only [C]
        apply Real.exp_le_exp.mpr
        rw [show -A / (2 * u) = -A * (1 / (2 * u)) by ring]
        exact mul_le_mul_of_nonpos_left hr.1 (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
        abs_of_pos (sub_pos.mpr hru)]
      exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (sub_nonneg.mpr hru.le) _)
    refine ⟨hint2, ?_⟩
    have him2 : (fun s : ℝ ↦ (1 - s) / u) '' Ioo 0 (1 / 2) = Ioo (1 / (2 * u)) (1 / u) := by
      ext r; constructor
      · rintro ⟨s, hs, rfl⟩
        dsimp only
        exact ⟨by rw [div_lt_div_iff₀ (by positivity) hu0]; nlinarith [hs.2],
          by rw [div_lt_div_iff₀ hu0 hu0]; nlinarith [hs.1]⟩
      · intro hr
        refine ⟨1 - r * u, ⟨sub_pos.mpr ((lt_div_iff₀ hu0).mp hr.2), ?_⟩, ?_⟩
        · have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp hr.1
          linarith
        · field_simp [hu0.ne']; ring
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (f := fun s : ℝ ↦ (1 - s) / u) (convex_Ioo (0 : ℝ) (1 / 2))
      (fun s _ ↦ (((hasDerivAt_id s).const_sub 1).div_const u).hasDerivWithinAt)
      (fun _ _ ↦ by positivity) (fun r : ℝ ↦ C * (1 - r * u) ^ (-(1 : ℝ) / 2))
    rw [him2] at hch
    have hIco_eq : ∫ r in Ico (1 / (2 * u)) (1 / u), C * (1 - r * u) ^ (-(1 : ℝ) / 2) =
        ∫ r in Ioo (1 / (2 * u)) (1 / u), C * (1 - r * u) ^ (-(1 : ℝ) / 2) :=
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ico.symm
    have hval_s : ∫ s in Ioo (0 : ℝ) (1 / 2), s ^ (-(1 : ℝ) / 2) = Real.sqrt 2 := by
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)),
        show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, Real.zero_rpow (by norm_num), sub_zero,
        Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, Real.sqrt_eq_rpow]
      field_simp
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
    have hC_int : ∫ r in Ico (1 / (2 * u)) (1 / u), C * (1 - r * u) ^ (-(1 : ℝ) / 2) =
        C / u * Real.sqrt 2 := by
      rw [hIco_eq, hch]
      have hcongr : ∫ s in Ioo (0 : ℝ) (1 / 2),
          |-(1 : ℝ) / u| • (C * (1 - (1 - s) / u * u) ^ (-(1 : ℝ) / 2)) =
          ∫ s in Ioo (0 : ℝ) (1 / 2), (C / u) * s ^ (-(1 : ℝ) / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        have hrew : (1 - (1 - s) / u * u) = s := by field_simp [hu0.ne']; ring
        have hd : |-(1 : ℝ) / u| = u⁻¹ := by
          rw [abs_div, abs_neg, abs_one, abs_of_pos hu0, one_div]
        simp only [smul_eq_mul, hrew]
        rw [hd]; ring
      rw [hcongr, integral_const_mul, hval_s]
    have hx_bound : C / u ≤ 2 / A := by
      dsimp only [C]
      let x := A / (2 * u)
      have hx : 0 < x := by positivity
      have hxe : x * Real.exp (-x) ≤ 1 := by
        have hex := Real.add_one_le_exp x
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
        linarith
      calc Real.exp (-A / (2 * u)) / u = (2 / A) * (x * Real.exp (-x)) := by
            dsimp only [x]; rw [show -A / (2 * u) = -(A / (2 * u)) by ring]
            field_simp [hA.ne', hu0.ne']
        _ ≤ (2 / A) * 1 := mul_le_mul_of_nonneg_left hxe (by positivity)
        _ = 2 / A := mul_one _
    calc ∫ r in Ico (1 / (2 * u)) (1 / u), f r
        ≤ ∫ r in Ico (1 / (2 * u)) (1 / u), C * (1 - r * u) ^ (-(1 : ℝ) / 2) := by
          refine setIntegral_mono_on hint2 hsub_int measurableSet_Ico fun r hr ↦ ?_
          have hru : r * u < 1 := (lt_div_iff₀ hu0).mp hr.2
          have hexp : Real.exp (-A * r) ≤ C := by
            dsimp only [C]; apply Real.exp_le_exp.mpr
            rw [show -A / (2 * u) = -A * (1 / (2 * u)) by ring]
            exact mul_le_mul_of_nonpos_left hr.1 (by linarith)
          dsimp only [f]
          rw [abs_of_pos (sub_pos.mpr hru)]
          exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (sub_nonneg.mpr hru.le) _)
      _ = C / u * Real.sqrt 2 := hC_int
      _ ≤ (2 / A) * Real.sqrt 2 := mul_le_mul_of_nonneg_right hx_bound (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt 2 / A := by ring
  -- Region 3: Ioi (1 / u)
  have hf3 : IntegrableOn f (Ioi (1 / u)) volume ∧
      ∫ r in Ioi (1 / u), f r ≤ Real.sqrt Real.pi / A := by
    have him3 : (fun t : ℝ ↦ 1 / u + t) '' Ioi 0 = Ioi (1 / u) := by
      ext r; constructor
      · rintro ⟨t, ht, rfl⟩; exact mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])
      · intro hr; refine ⟨r - 1 / u, mem_Ioi.mpr (by linarith [mem_Ioi.mp hr]), by ring⟩
    let g3 : ℝ → ℝ := fun r ↦ Real.exp (-A * r) * (r * u - 1) ^ (-(1 : ℝ) / 2)
    have hg3_int : IntegrableOn g3 (Ioi (1 / u)) volume := by
      rw [← him3,
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          (f := fun t : ℝ ↦ 1 / u + t) measurableSet_Ioi
          (fun t _ ↦ ((hasDerivAt_id t).const_add (1 / u)).hasDerivWithinAt)
          (fun _ _ _ _ h ↦ by dsimp only at h; linarith) g3]
      refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_neg_half hA).const_mul
        (Real.exp (-A / u) * u ^ (-(1 : ℝ) / 2))) (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only [g3]
      have ht_pos : 0 < t := ht
      have hrew : (1 / u + t) * u - 1 = u * t := by field_simp [hu0.ne']; ring
      rw [abs_of_pos one_pos, smul_eq_mul, one_mul, hrew, Real.mul_rpow hu0.le ht_pos.le,
        show -A * (1 / u + t) = -A / u + -A * t by ring, Real.exp_add]
      ring
    have hint3 : IntegrableOn f (Ioi (1 / u)) volume := by
      refine hg3_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hru : 1 < r * u := (div_lt_iff₀ hu0).mp hr
      simp only [f, g3, abs_of_neg (sub_neg.mpr hru), neg_sub]
    refine ⟨hint3, ?_⟩
    have hch3 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (f := fun t : ℝ ↦ 1 / u + t) (convex_Ioi 0)
      (fun t _ ↦ ((hasDerivAt_id t).const_add (1 / u)).hasDerivWithinAt)
      (fun _ _ ↦ one_ne_zero) g3
    rw [him3] at hch3
    have hf3_eq : ∫ r in Ioi (1 / u), f r =
        Real.exp (-A / u) * u ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / A) := by
      have hcongr : ∫ r in Ioi (1 / u), f r = ∫ r in Ioi (1 / u), g3 r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hru : 1 < r * u := (div_lt_iff₀ hu0).mp hr
        simp only [f, g3, abs_of_neg (sub_neg.mpr hru), neg_sub]
      rw [hcongr, hch3]
      have hcongr2 : ∫ t in Ioi (0 : ℝ), |(1 : ℝ)| • g3 (1 / u + t) =
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (-A / u) * u ^ (-(1 : ℝ) / 2)) *
              (Real.exp (-A * t) * t ^ (-(1 : ℝ) / 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [g3]
        have hrew : (1 / u + t) * u - 1 = u * t := by field_simp [hu0.ne']; ring
        rw [abs_of_pos one_pos, smul_eq_mul, one_mul, hrew, Real.mul_rpow hu0.le ht.le,
          show -A * (1 / u + t) = -A / u + -A * t by ring, Real.exp_add]
        ring
      rw [hcongr2, integral_const_mul, integral_exp_neg_mul_rpow_neg_half hA]
    have hsqrt_bnd : Real.exp (-A / u) * u ^ (-(1 : ℝ) / 2) ≤ A ^ (-(1 : ℝ) / 2) := by
      let y := A / u
      have hy : 0 < y := by positivity
      have hsqy : Real.sqrt y * Real.exp (-y) ≤ 1 := by
        have h1y : Real.sqrt y ≤ 1 + y := by
          rcases le_or_gt y 1 with hy1 | hy1
          · exact (Real.sqrt_le_one.mpr hy1).trans (by linarith)
          · have : Real.sqrt y ≤ y := by
              nlinarith [Real.mul_self_sqrt hy.le, Real.sqrt_nonneg y]
            linarith
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos y), one_mul]
        linarith [Real.add_one_le_exp y]
      have hu_eq : u ^ (-(1 : ℝ) / 2) = A ^ (-(1 : ℝ) / 2) * Real.sqrt y := by
        dsimp only [y]
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hu0.le,
          Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_div hA.le]
        field_simp [(Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hu0).ne']
      rw [hu_eq]
      calc Real.exp (-A / u) * (A ^ (-(1 : ℝ) / 2) * Real.sqrt y)
          = A ^ (-(1 : ℝ) / 2) * (Real.sqrt y * Real.exp (-y)) := by
            dsimp only [y]; rw [show -A / u = -(A / u) by ring]; ring
        _ ≤ A ^ (-(1 : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left hsqy (Real.rpow_nonneg hA.le _)
        _ = A ^ (-(1 : ℝ) / 2) := mul_one _
    rw [hf3_eq]
    calc Real.exp (-A / u) * u ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / A)
        ≤ A ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / A) :=
          mul_le_mul_of_nonneg_right hsqrt_bnd (Real.sqrt_nonneg _)
      _ = Real.sqrt Real.pi / A := by
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hA.le,
            ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, inv_mul_eq_div,
            div_div, Real.mul_self_sqrt hA.le]
  -- Combine the 3 disjoint pieces (`Ioo 0 (1/(2u)) ∪ Ico (1/(2u)) (1/u) ∪ Ici (1/u) = Ioi 0`)
  have h12_eq : Ioo (0 : ℝ) (1 / (2 * u)) ∪ Ico (1 / (2 * u)) (1 / u) = Ioo 0 (1 / u) := by
    ext r; simp only [mem_union, mem_Ioo, mem_Ico]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans h12u⟩
      · exact ⟨lt_of_lt_of_le (by positivity) h.1, h.2⟩
    · intro hr
      rcases lt_or_ge r (1 / (2 * u)) with hlt | hge
      · exact Or.inl ⟨hr.1, hlt⟩
      · exact Or.inr ⟨hge, hr.2⟩
  have h123_eq : Ioo (0 : ℝ) (1 / u) ∪ Ici (1 / u) = Ioi 0 := by
    ext r; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact lt_of_lt_of_le (by positivity) h
    · intro hr
      rcases lt_or_ge r (1 / u) with hlt | hge
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr hge
  have hf3_ici : IntegrableOn f (Ici (1 / u)) volume :=
    hf3.1.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_12 : IntegrableOn f (Ioo 0 (1 / u)) volume :=
    h12_eq ▸ hf1.1.union hf2.1
  have hint_Ioi : IntegrableOn f (Ioi 0) volume :=
    h123_eq ▸ hint_12.union hf3_ici
  refine ⟨hint_Ioi, ?_⟩
  have hdisj12 : Disjoint (Ioo (0 : ℝ) (1 / (2 * u))) (Ico (1 / (2 * u)) (1 / u)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h1.2) h2.1
  have hdisj123 : Disjoint (Ioo (0 : ℝ) (1 / u)) (Ici (1 / u)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h1.2) h2
  rw [← h123_eq, MeasureTheory.setIntegral_union hdisj123 measurableSet_Ici hint_12 hf3_ici,
    ← h12_eq, MeasureTheory.setIntegral_union hdisj12 measurableSet_Ico hf1.1 hf2.1,
    MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  calc (∫ x in Ioo 0 (1 / (2 * u)), f x) + (∫ x in Ico (1 / (2 * u)) (1 / u), f x) +
        (∫ x in Ioi (1 / u), f x)
      ≤ Real.sqrt 2 / A + 2 * Real.sqrt 2 / A + Real.sqrt Real.pi / A :=
        add_le_add (add_le_add hf1.2 hf2.2) hf3.2
    _ = (3 * Real.sqrt 2 + Real.sqrt Real.pi) / A := by ring

theorem integrable_borelDomBound {A : ℝ} (hA : 0 < A) :
    Integrable (borelDomBound A)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hm_dom : Measurable (borelDomBound A) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
      (((continuous_snd.measurable.pow_const _).mul
        ((continuous_const.sub continuous_snd).measurable.pow_const _)))).mul
      (((continuous_const.sub (continuous_fst.mul continuous_snd)).abs.measurable).pow_const _)
  rw [MeasureTheory.integrable_prod_iff' hm_dom.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1 := (integral_exp_neg_mul_abs_sub_le hA hu).1
    refine (h1.const_mul (betaKernelReal u)).congr (Eventually.of_forall fun r ↦ ?_)
    dsimp only [borelDomBound]; ring
  · have hbound : ∀ u ∈ Ioo (0 : ℝ) 1,
        ∫ r in Ioi (0 : ℝ), ‖borelDomBound A (r, u)‖ ≤
          ((3 * Real.sqrt 2 + Real.sqrt Real.pi) / A) * betaKernelReal u := by
      intro u hu
      have h1 := (integral_exp_neg_mul_abs_sub_le hA hu).2
      have heq : (fun r : ℝ ↦ ‖borelDomBound A (r, u)‖) =
          fun r : ℝ ↦ betaKernelReal u * (Real.exp (-A * r) * |1 - r * u| ^ (-(1 : ℝ) / 2)) := by
        ext r
        rw [borelDomBound, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (betaKernelReal_nonneg hu)) (Real.rpow_nonneg (abs_nonneg _) _))]
        ring
      rw [heq, integral_const_mul, mul_comm (betaKernelReal u)]
      exact mul_le_mul_of_nonneg_right h1 (betaKernelReal_nonneg hu)
    refine (betaKernelReal_integrableOn.const_mul
      ((3 * Real.sqrt 2 + Real.sqrt Real.pi) / A)).mono' ?_ ?_
    · exact (hm_dom.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbound u hu

theorem ae_prod_mul_ne_one :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      p.1 * p.2 ≠ 1 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const |>.measurableSet
  rw [ae_iff]
  change (μ.prod ν) {p : ℝ × ℝ | ¬ p.1 * p.2 ≠ 1} = 0
  simp only [not_not]
  rw [Measure.prod_apply_symm hm]
  refine MeasureTheory.lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hsub : ((fun r : ℝ ↦ (r, u)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 = 1}) ⊆ {(u⁻¹ : ℝ)} := by
    intro r hr
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff] at hr ⊢
    calc r = (r * u) / u := by field_simp [hu.1.ne']
      _ = 1 / u := by rw [hr]
      _ = u⁻¹ := one_div u
  exact measure_mono_null hsub (le_antisymm
    ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton (u⁻¹ : ℝ))) bot_le)

end Papers.arxiv_2207_14407
