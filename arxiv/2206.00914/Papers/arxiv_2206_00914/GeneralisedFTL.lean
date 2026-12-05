module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.GeneralisedFTLCutoff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generalised Follow-the-Leader Spatial Approximation and ARZ-like Limit

This module formalizes the remaining Section 4 (`sect:gen_FTL`) results of Chiarello and Tosin,
building on `Papers.«arxiv-2206.00914».GeneralisedFTLCutoff`:
1. Local limit operator `\tilde{Q}_B(f, g)[φ](x)` and quantitative `O(η²)` first-order spatial
   Taylor approximation bound (`eq:Q_tilde.weak`) with `s_*`-weighted remainder `R₂(s_*)`, together
   with a `ContDiff` specialization via Lagrange's Taylor remainder.
2. Collisional invariants `φ ≡ 1`, `φ(s) = s`, second-moment headway relaxation identity
   (`eq:int.s^2Q`), and spatial correction first moment.
3. Scaled headway balance laws (`eq:feps-balance.laws-s`) derived over `Ioi (0 : ℝ)` from the
   scaled kinetic equation (`eq:kinetic.strong.eps-2nd.ord-s`) via differentiation under the
   improper integral sign.
4. Monokinetic closure `E⁰ = (h⁰)²`, derivation of the generalised ARZ macroscopic PDE system
   (`eq:generalised_ARZ`) from differentiable macroscopic fields `(ρ, h)` and `𝒱`, hyperbolicity,
   and front-rear anisotropy (`≤ 𝒱(h)`).

## Main declarations

- `genFTLBoltzmannWeak`, `genFTLLimitWeak_taylorApproximation_bound`,
  `genFTLLimitWeak_taylorApproximation_bound_of_contDiff`: Local operator `\tilde{Q}_B` and
  `O(η²)` spatial Taylor approximation (`eq:Q_tilde.weak`).
- `integral_genFTLBoltzmannWeak_one`, `integral_genFTLBoltzmannWeak_id`,
  `integral_genFTLBoltzmannWeak_sq`, `integral_genFTLBoltzmannWeak_correction_id`: Headway moments
  (`eq:int.s^2Q`, `eq:feps-balance.laws-s`).
- `genFTLScaledBalanceLaws`: Scaled balance laws over `Ioi (0 : ℝ)` derived from
  `eq:kinetic.strong.eps-2nd.ord-s`.
- `genFTLLocalEquilibrium_energy_eq`, `generalisedARZ_of_balanceLaws`,
  `generalisedARZFluxJacobian`, `generalisedARZEigenvalues_charpoly`,
  `generalisedARZEigenvalues_le_speed`: Closure `E⁰ = (h⁰)²`, generalised ARZ system
  (`eq:generalised_ARZ`), hyperbolicity, and characteristic speed bound (`≤ 𝒱(h)`).

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v1`), Section 4:
  `eq:Q_tilde.weak`, `eq:Vlasov.strong`, `eq:kinetic.strong.eps-2nd.ord-s`, `eq:int.s^2Q`,
  `eq:feps-balance.laws-s`, `eq:generalised_ARZ`.

## Formalization notes

- In `eq:feps-balance.laws-s` (`CfTa-kinetic_nonlocal.tex:505-516`), the headway integrals are
  printed as `∫₀¹` rather than `∫_{ℝ₊}`, whereas all surrounding Section 4 equations
  (`eq:Q_tilde.weak`, `eq:int.s^2Q`) integrate over `ℝ₊ = (0, ∞)`. Here `genFTLScaledBalanceLaws`
  and all headway moments are formalized over `Ioi (0 : ℝ)`, matching `eq:Q_tilde.weak` and
  `eq:int.s^2Q`.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter Polynomial
open scoped Topology

/-! ### Local Limit Operator `\tilde{Q}_B` and Spatial Taylor Approximation (`eq:Q_tilde.weak`) -/

/-- Local Vlasov/Fokker–Planck limit weak operator `\tilde{Q}_B(f, g)[φ](x)` (`eq:Q_tilde.weak`):
`(1 / 2) ∫_{ℝ₊} ∫_{ℝ₊} φ'(s) (s_* - s) f(x, s) g(x, s_*) ds ds_*`. -/
noncomputable def genFTLBoltzmannWeak (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    deriv φ s * (sStar - s) * f x s * g x sStar

lemma genFTLBoltzmannWeak_def (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLBoltzmannWeak f g φ x =
      (1 / 2 : ℝ) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        deriv φ s * (sStar - s) * f x s * g x sStar := by
  unfold genFTLBoltzmannWeak; rfl

private lemma genFTL_ker_sq_integrable {B : ℝ → ℝ} {η M_B : ℝ}
    (hB : IsForwardLookingKernel B η M_B) : Integrable (fun y ↦ B y * y ^ 2) volume := by
  refine (hB.integrable.const_mul (η ^ 2)).mono'
    ((hB.2.2.1.mul (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.2.2.1 y), abs_pow, sq_abs]
  by_cases hy : y ∈ Icc (0 : ℝ) η
  · have hsq : y ^ 2 ≤ η ^ 2 := by nlinarith [hy.1, hy.2, hB.1]
    nlinarith [hB.2.2.2.1 y, hsq]
  · simp [hB.2.2.2.2.1 y hy]

private lemma genFTL_deriv_phi_integrable {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x M_φ1 : ℝ}
    (hφ1 : ∀ s : ℝ, 0 < s → |deriv φ s| ≤ M_φ1)
    (hφ_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f x s)
    (hf_meas : AEStronglyMeasurable (f x) (volume.restrict (Ioi (0 : ℝ))))
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun s ↦ deriv φ s * f x s) (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun s ↦ deriv φ s * (s * f x s)) (Ioi (0 : ℝ)) volume := by
  refine ⟨(hf0.const_mul M_φ1).mono' (hφ_meas.mul hf_meas) ?_,
    (hf1.const_mul M_φ1).mono' (hφ_meas.mul (aestronglyMeasurable_id.mul hf_meas)) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn s hs)]
    exact mul_le_mul_of_nonneg_right (hφ1 s hs) (hf_nn s hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hs_pos.le (hf_nn s hs_pos))]
    exact mul_le_mul_of_nonneg_right (hφ1 s hs_pos) (mul_nonneg hs_pos.le (hf_nn s hs_pos))

private lemma genFTL_boltzmann_factor_integrable {f : ℝ → ℝ → ℝ} {φ g : ℝ → ℝ} {x M_φ1 : ℝ}
    (hφ1 : ∀ s : ℝ, 0 < s → |deriv φ s| ≤ M_φ1)
    (hφ_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f x s)
    (hf_meas : AEStronglyMeasurable (f x) (volume.restrict (Ioi (0 : ℝ))))
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hg0 : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hg1 : IntegrableOn (fun sStar ↦ sStar * g sStar) (Ioi (0 : ℝ)) volume) :
    (∀ sStar : ℝ, IntegrableOn (fun s ↦ deriv φ s * (sStar - s) * f x s * g sStar)
      (Ioi (0 : ℝ)) volume) ∧
    IntegrableOn (fun sStar ↦ ∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * g sStar)
      (Ioi (0 : ℝ)) volume := by
  obtain ⟨hD0, hD1⟩ := genFTL_deriv_phi_integrable hφ1 hφ_meas hf_nn hf_meas hf0 hf1
  refine ⟨fun sStar ↦ ?_, ?_⟩
  · have hrew : (fun s ↦ deriv φ s * (sStar - s) * f x s * g sStar) =
        fun s ↦ (sStar * g sStar) * (deriv φ s * f x s) - g sStar * (deriv φ s * (s * f x s)) := by
      ext s; ring
    rw [hrew]
    exact (hD0.const_mul _).sub (hD1.const_mul _)
  · set A := ∫ s in Ioi (0 : ℝ), deriv φ s * f x s
    set B_val := ∫ s in Ioi (0 : ℝ), deriv φ s * (s * f x s)
    have heq : (fun sStar ↦ ∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * g sStar) =
        fun sStar ↦ (sStar * g sStar) * A - g sStar * B_val := by
      ext sStar
      have hrew : (fun s ↦ deriv φ s * (sStar - s) * f x s * g sStar) =
          fun s ↦ (sStar * g sStar) * (deriv φ s * f x s) -
            g sStar * (deriv φ s * (s * f x s)) := by
        ext s; ring
      rw [hrew, integral_sub (hD0.const_mul _) (hD1.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [heq]
    exact (hg1.mul_const A).sub (hg0.mul_const B_val)

private lemma genFTL_fStar_integrable {f dfx : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {x xStar η : ℝ}
    (hxStar : xStar ∈ Icc x (x + η))
    (htaylor : ∀ y ∈ Icc x (x + η), ∀ sStar : ℝ, 0 < sStar →
      |f y sStar - (f x sStar + dfx x sStar * (y - x))| ≤ R₂ sStar * (y - x) ^ 2)
    (hf_star_meas : AEStronglyMeasurable (f xStar) (volume.restrict (Ioi (0 : ℝ))))
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hdf0 : IntegrableOn (dfx x) (Ioi (0 : ℝ)) volume)
    (hdf1 : IntegrableOn (fun s ↦ s * dfx x s) (Ioi (0 : ℝ)) volume)
    (hR0 : IntegrableOn R₂ (Ioi (0 : ℝ)) volume)
    (hR1 : IntegrableOn (fun sStar ↦ sStar * R₂ sStar) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (f xStar) (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun sStar ↦ sStar * f xStar sStar) (Ioi (0 : ℝ)) volume := by
  have hdom0 : IntegrableOn
      (fun sStar ↦ R₂ sStar * (xStar - x) ^ 2 + (|f x sStar| + |dfx x sStar| * |xStar - x|))
      (Ioi (0 : ℝ)) volume :=
    (hR0.mul_const _).add (hf0.abs.add (hdf0.abs.mul_const _))
  have hdom1 : IntegrableOn
      (fun sStar ↦ (sStar * R₂ sStar) * (xStar - x) ^ 2 +
        (|sStar * f x sStar| + |sStar * dfx x sStar| * |xStar - x|))
      (Ioi (0 : ℝ)) volume :=
    (hR1.mul_const _).add (hf1.abs.add (hdf1.abs.mul_const _))
  refine ⟨hdom0.mono' hf_star_meas ?_, hdom1.mono' (aestronglyMeasurable_id.mul hf_star_meas) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with sStar hsStar
    have hb := htaylor xStar hxStar sStar hsStar
    have hadd := abs_add_le (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))
      (f x sStar + dfx x sStar * (xStar - x))
    rw [sub_add_cancel] at hadd
    rw [Real.norm_eq_abs]
    calc
      |f xStar sStar| ≤ |f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))| +
          |f x sStar + dfx x sStar * (xStar - x)| := hadd
      _ ≤ R₂ sStar * (xStar - x) ^ 2 + (|f x sStar| + |dfx x sStar| * |xStar - x|) := by
          gcongr
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with sStar hsStar
    have hsStar0 : 0 < sStar := hsStar
    have hb := htaylor xStar hxStar sStar hsStar0
    have hadd := abs_add_le (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))
      (f x sStar + dfx x sStar * (xStar - x))
    rw [sub_add_cancel] at hadd
    have h0 : |f xStar sStar| ≤
        R₂ sStar * (xStar - x) ^ 2 + (|f x sStar| + |dfx x sStar| * |xStar - x|) :=
      hadd.trans (add_le_add hb ((abs_add_le _ _).trans_eq (by rw [abs_mul])))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsStar0]
    calc
      sStar * |f xStar sStar| ≤ sStar *
          (R₂ sStar * (xStar - x) ^ 2 + (|f x sStar| + |dfx x sStar| * |xStar - x|)) :=
        mul_le_mul_of_nonneg_left h0 hsStar0.le
      _ = (sStar * R₂ sStar) * (xStar - x) ^ 2 +
            (|sStar * f x sStar| + |sStar * dfx x sStar| * |xStar - x|) := by
          rw [abs_mul, abs_mul, abs_of_pos hsStar0]; ring

/-- First-order spatial Taylor approximation error for `\tilde{Q}` (`eq:Q_tilde.weak`): under
Assumption `ass:B`, bounded `|φ'| ≤ M_φ₁`, integrable zeroth/first headway moments of `f(x, ·)`
and `∂_x f(x, ·)`, and `s_*`-dependent spatial Taylor error
`|f(x_*, s_*) - (f(x, s_*) + ∂_x f(x, s_*) (x_* - x))| ≤ R₂(s_*) (x_* - x)²` with integrable
zeroth and first moments of `R₂`, `\tilde{Q}(f, f)[φ](x)` differs from
`ℬ₀ \tilde{Q}_B(f, f)[φ](x) + ℬ₁ \tilde{Q}_B(f, ∂_x f)[φ](x)` by at most
`(1 / 2) * M_φ₁ * (ρ(x) ∫_{ℝ₊} s_* R₂(s_*) ds_* + ρ h(x) ∫_{ℝ₊} R₂(s_*) ds_*) * η² * ℬ₀`. -/
theorem genFTLLimitWeak_taylorApproximation_bound {B : ℝ → ℝ} {η M_B : ℝ}
    {f dfx : ℝ → ℝ → ℝ} {φ R₂ : ℝ → ℝ} {x M_φ1 : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hM1 : 0 ≤ M_φ1)
    (hφ1 : ∀ s : ℝ, 0 < s → |deriv φ s| ≤ M_φ1)
    (hφ_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f x s)
    (hR2_nn : ∀ sStar : ℝ, 0 < sStar → 0 ≤ R₂ sStar)
    (htaylor : ∀ xStar ∈ Icc x (x + η), ∀ sStar : ℝ, 0 < sStar →
      |f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))| ≤ R₂ sStar * (xStar - x) ^ 2)
    (hf_meas : ∀ y ∈ Icc x (x + η), AEStronglyMeasurable (f y) (volume.restrict (Ioi (0 : ℝ))))
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hdf0 : IntegrableOn (dfx x) (Ioi (0 : ℝ)) volume)
    (hdf1 : IntegrableOn (fun s ↦ s * dfx x s) (Ioi (0 : ℝ)) volume)
    (hR0 : IntegrableOn R₂ (Ioi (0 : ℝ)) volume)
    (hR1 : IntegrableOn (fun sStar ↦ sStar * R₂ sStar) (Ioi (0 : ℝ)) volume)
    (hInt_full : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * deriv φ s * (sStar - s) * f x s * f xStar sStar)
      volume) :
    |genFTLLimitWeakOperator B f φ x -
        (kernelMass B * genFTLBoltzmannWeak f f φ x +
          kernelFirstMoment B * genFTLBoltzmannWeak f dfx φ x)| ≤
      (1 / 2 : ℝ) * M_φ1 *
        (headwayDensity f x * (∫ sStar in Ioi (0 : ℝ), sStar * R₂ sStar) +
          headwayFirstMoment f x * (∫ sStar in Ioi (0 : ℝ), R₂ sStar)) *
        η ^ 2 * kernelMass B := by
  have hx_mem : x ∈ Icc x (x + η) := ⟨le_rfl, by linarith [hB.1]⟩
  have hker_int := genFTL_ker_sq_integrable hB
  obtain ⟨hf_x_int, hf_x_sStar⟩ := genFTL_boltzmann_factor_integrable hφ1 hφ_meas hf_nn
    (hf_meas x hx_mem) hf0 hf1 hf0 hf1
  obtain ⟨hdf_x_int, hdf_x_sStar⟩ := genFTL_boltzmann_factor_integrable hφ1 hφ_meas hf_nn
    (hf_meas x hx_mem) hf0 hf1 hdf0 hdf1
  have hshift0 : (∫ xStar : ℝ, B (xStar - x)) = kernelMass B := by
    rw [kernelMass_def, ← integral_add_right_eq_self B (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun xStar ↦ by ring_nf)
  have hshift1 : (∫ xStar : ℝ, (xStar - x) * B (xStar - x)) = kernelFirstMoment B := by
    rw [kernelFirstMoment_def, ← integral_add_right_eq_self (fun y ↦ y * B y) (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun xStar ↦ by ring_nf)
  have hshift2 : (∫ xStar : ℝ, B (xStar - x) * (xStar - x) ^ 2) = ∫ y : ℝ, B y * y ^ 2 := by
    rw [← integral_add_right_eq_self (fun y ↦ B y * y ^ 2) (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun xStar ↦ by ring_nf)
  have hI_pull : ∀ xStar : ℝ,
      (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * deriv φ s * (sStar - s) * f x s * f xStar sStar) =
      B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        deriv φ s * (sStar - s) * f x s * f xStar sStar := by
    intro xStar
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun sStar _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  set I0 := ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * f x sStar
  set I1 := ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    deriv φ s * (sStar - s) * f x s * dfx x sStar
  have hInt_0 : Integrable (fun xStar : ℝ ↦ B (xStar - x) * I0) volume :=
    (hB.integrable.comp_sub_right x).mul_const I0
  have hInt_1 : Integrable (fun xStar : ℝ ↦ (xStar - x) * B (xStar - x) * I1) volume :=
    (hB.integrable_mul_id.comp_sub_right x).mul_const I1
  have hInt_full' : Integrable
      (fun xStar ↦ B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        deriv φ s * (sStar - s) * f x s * f xStar sStar) volume :=
    hInt_full.congr (ae_of_all _ hI_pull)
  have hrew_diff :
      genFTLLimitWeakOperator B f φ x -
        (kernelMass B * genFTLBoltzmannWeak f f φ x +
          kernelFirstMoment B * genFTLBoltzmannWeak f dfx φ x) =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, B (xStar - x) *
        ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          deriv φ s * (sStar - s) * f x s *
            (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))) := by
    rw [genFTLLimitWeakOperator_def, genFTLBoltzmannWeak_def, genFTLBoltzmannWeak_def]
    simp_rw [hI_pull]
    have hK0 : kernelMass B * ((1 / 2 : ℝ) * I0) =
        (1 / 2 : ℝ) * ∫ xStar : ℝ, B (xStar - x) * I0 := by
      rw [integral_mul_const, hshift0]; ring
    have hK1 : kernelFirstMoment B * ((1 / 2 : ℝ) * I1) =
        (1 / 2 : ℝ) * ∫ xStar : ℝ, (xStar - x) * B (xStar - x) * I1 := by
      rw [integral_mul_const, hshift1]; ring
    rw [hK0, hK1, ← mul_add, ← mul_sub]
    congr 1
    have hInt_01 : Integrable (fun xStar ↦ B (xStar - x) * I0 + (xStar - x) * B (xStar - x) * I1)
        volume := hInt_0.add hInt_1
    have hadd01 : (∫ xStar : ℝ, B (xStar - x) * I0) +
        (∫ xStar : ℝ, (xStar - x) * B (xStar - x) * I1) =
        ∫ xStar : ℝ, (B (xStar - x) * I0 + (xStar - x) * B (xStar - x) * I1) :=
      (integral_add hInt_0 hInt_1).symm
    rw [hadd01, ← integral_sub hInt_full' hInt_01]
    refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
    dsimp only
    by_cases hmem : xStar - x ∈ Icc (0 : ℝ) η
    · have hxStar : xStar ∈ Icc x (x + η) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      obtain ⟨hfStar0, hfStar1⟩ := genFTL_fStar_integrable hxStar htaylor (hf_meas xStar hxStar)
        hf0 hf1 hdf0 hdf1 hR0 hR1
      obtain ⟨hf_star_int, hf_star_sStar⟩ := genFTL_boltzmann_factor_integrable hφ1 hφ_meas
        hf_nn (hf_meas x hx_mem) hf0 hf1 hfStar0 hfStar1
      have hmul_I1 : (xStar - x) * I1 =
          ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun sStar _ ↦ ?_
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
      have hint_rhs : IntegrableOn
          (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x)))
          (Ioi (0 : ℝ)) volume := by
        have hpull : (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
              deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x))) =
            fun sStar ↦ (xStar - x) *
              ∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * dfx x sStar := by
          ext sStar
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
        rw [hpull]
        exact hdf_x_sStar.const_mul _
      have hlin_sStar :
          (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s * f xStar sStar) - (I0 + (xStar - x) * I1) =
          ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))) := by
        have hInt_sum_sStar : IntegrableOn
            (fun sStar ↦ (∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * f x sStar) +
              (∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x))))
            (Ioi (0 : ℝ)) volume := hf_x_sStar.add hint_rhs
        have hadd_sStar : I0 + (xStar - x) * I1 =
            ∫ sStar in Ioi (0 : ℝ),
              ((∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * f x sStar) +
                (∫ s in Ioi (0 : ℝ),
                  deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x)))) := by
          rw [hmul_I1]
          exact (integral_add hf_x_sStar hint_rhs).symm
        rw [hadd_sStar, ← integral_sub hf_star_sStar hInt_sum_sStar]
        refine setIntegral_congr_fun measurableSet_Ioi fun sStar _ ↦ ?_
        have hmul_s :
            (∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x))) =
            ∫ s in Ioi (0 : ℝ), (xStar - x) * (deriv φ s * (sStar - s) * f x s * dfx x sStar) := by
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
        have hadd_s :
            (∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * f x sStar) +
              (∫ s in Ioi (0 : ℝ),
                deriv φ s * (sStar - s) * f x s * (dfx x sStar * (xStar - x))) =
            ∫ s in Ioi (0 : ℝ),
              deriv φ s * (sStar - s) * f x s * (f x sStar + dfx x sStar * (xStar - x)) := by
          rw [hmul_s, ← integral_add (hf_x_int sStar) ((hdf_x_int sStar).const_mul _)]
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
        have hInt_add : IntegrableOn
            (fun s ↦ deriv φ s * (sStar - s) * f x s * (f x sStar + dfx x sStar * (xStar - x)))
            (Ioi (0 : ℝ)) volume := by
          have hrew_sum :
              (fun s ↦ deriv φ s * (sStar - s) * f x s * (f x sStar + dfx x sStar * (xStar - x))) =
              fun s ↦ deriv φ s * (sStar - s) * f x s * f x sStar +
                (xStar - x) * (deriv φ s * (sStar - s) * f x s * dfx x sStar) := by
            ext s; ring
          rw [hrew_sum]
          exact (hf_x_int sStar).add ((hdf_x_int sStar).const_mul _)
        rw [hadd_s, ← integral_sub (hf_star_int sStar) hInt_add]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
      calc
        B (xStar - x) * (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s * f xStar sStar) -
          (B (xStar - x) * I0 + (xStar - x) * B (xStar - x) * I1)
          = B (xStar - x) * ((∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
              deriv φ s * (sStar - s) * f x s * f xStar sStar) - (I0 + (xStar - x) * I1)) := by
            ring
        _ = B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
              deriv φ s * (sStar - s) * f x s *
                (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))) := by rw [hlin_sStar]
    · simp [hB.2.2.2.2.1 (xStar - x) hmem]
  set M_R := headwayDensity f x * (∫ sStar in Ioi (0 : ℝ), sStar * R₂ sStar) +
    headwayFirstMoment f x * (∫ sStar in Ioi (0 : ℝ), R₂ sStar)
  have hM_R_nn : 0 ≤ M_R := by
    have h1 : 0 ≤ headwayDensity f x := setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf_nn s hs
    have h2 : 0 ≤ headwayFirstMoment f x :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg hs.le (hf_nn s hs)
    have h3 : 0 ≤ ∫ sStar in Ioi (0 : ℝ), sStar * R₂ sStar :=
      setIntegral_nonneg measurableSet_Ioi fun sStar hsStar ↦
        mul_nonneg hsStar.le (hR2_nn sStar hsStar)
    have h4 : 0 ≤ ∫ sStar in Ioi (0 : ℝ), R₂ sStar :=
      setIntegral_nonneg measurableSet_Ioi fun sStar hsStar ↦ hR2_nn sStar hsStar
    positivity
  have hpoint : ∀ xStar : ℝ,
      ‖B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          deriv φ s * (sStar - s) * f x s *
            (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ ≤
        (M_φ1 * M_R) * (B (xStar - x) * (xStar - x) ^ 2) := by
    intro xStar
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.2.2.1 (xStar - x))]
    by_cases hmem : xStar - x ∈ Icc (0 : ℝ) η
    · have hxStar : xStar ∈ Icc x (x + η) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hdom_sStar : IntegrableOn
          (fun sStar ↦ M_φ1 * (xStar - x) ^ 2 *
            ((sStar * R₂ sStar) * headwayDensity f x + R₂ sStar * headwayFirstMoment f x))
          (Ioi (0 : ℝ)) volume :=
        ((hR1.mul_const _).add (hR0.mul_const _)).const_mul _
      have hnorm_sStar :
          ‖∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ ≤
          ∫ sStar in Ioi (0 : ℝ), ‖∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ :=
        norm_integral_le_integral_norm _
      have hle_sStar :
          (∫ sStar in Ioi (0 : ℝ), ‖∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖) ≤
          ∫ sStar in Ioi (0 : ℝ), M_φ1 * (xStar - x) ^ 2 *
            ((sStar * R₂ sStar) * headwayDensity f x + R₂ sStar * headwayFirstMoment f x) := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_ hdom_sStar
        intro sStar hsStar
        have hsStar0 : 0 < sStar := hsStar
        have hdom_s : IntegrableOn
            (fun s ↦ M_φ1 * (xStar - x) ^ 2 *
              ((sStar * R₂ sStar) * f x s + R₂ sStar * (s * f x s)))
            (Ioi (0 : ℝ)) volume :=
          ((hf0.const_mul _).add (hf1.const_mul _)).const_mul _
        have hnorm_s :
            ‖∫ s in Ioi (0 : ℝ),
              deriv φ s * (sStar - s) * f x s *
                (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ ≤
            ∫ s in Ioi (0 : ℝ), ‖deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ :=
          norm_integral_le_integral_norm _
        have hle_s :
            (∫ s in Ioi (0 : ℝ), ‖deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖) ≤
            ∫ s in Ioi (0 : ℝ), M_φ1 * (xStar - x) ^ 2 *
              ((sStar * R₂ sStar) * f x s + R₂ sStar * (s * f x s)) := by
          refine setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_ hdom_s
          intro s hs
          have hs0 : 0 < s := hs
          have hss : |sStar - s| ≤ sStar + s := by
            calc |sStar - s| ≤ |sStar| + |s| := abs_sub _ _
              _ = sStar + s := by rw [abs_of_pos hsStar0, abs_of_pos hs0]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hf_nn s hs0)]
          have h1a : |deriv φ s| * |sStar - s| ≤ M_φ1 * (sStar + s) :=
            mul_le_mul (hφ1 s hs0) hss (abs_nonneg _) hM1
          have h1b : |deriv φ s| * |sStar - s| * f x s ≤ M_φ1 * (sStar + s) * f x s :=
            mul_le_mul_of_nonneg_right h1a (hf_nn s hs0)
          have h1 : |deriv φ s| * |sStar - s| * f x s *
              |f xStar sStar - (f x sStar + dfx x sStar * (xStar - x))| ≤
              M_φ1 * (sStar + s) * f x s * (R₂ sStar * (xStar - x) ^ 2) :=
            mul_le_mul h1b (htaylor xStar hxStar sStar hsStar0) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hM1 (by positivity)) (hf_nn s hs0))
          exact h1.trans_eq (by ring)
        have heval_s :
            (∫ s in Ioi (0 : ℝ), M_φ1 * (xStar - x) ^ 2 *
              ((sStar * R₂ sStar) * f x s + R₂ sStar * (s * f x s))) =
            M_φ1 * (xStar - x) ^ 2 *
              ((sStar * R₂ sStar) * headwayDensity f x + R₂ sStar * headwayFirstMoment f x) := by
          rw [integral_const_mul, integral_add (hf0.const_mul _) (hf1.const_mul _),
            integral_const_mul, integral_const_mul, ← headwayDensity_def, ← headwayFirstMoment_def]
        exact hnorm_s.trans (hle_s.trans_eq heval_s)
      have heval_sStar :
          (∫ sStar in Ioi (0 : ℝ), M_φ1 * (xStar - x) ^ 2 *
            ((sStar * R₂ sStar) * headwayDensity f x + R₂ sStar * headwayFirstMoment f x)) =
          (M_φ1 * M_R) * (xStar - x) ^ 2 := by
        rw [integral_const_mul, integral_add (hR1.mul_const _) (hR0.mul_const _),
          integral_mul_const, integral_mul_const]
        dsimp only [M_R]
        ring
      have htot :
          |∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))| ≤
          (M_φ1 * M_R) * (xStar - x) ^ 2 := by
        simpa [Real.norm_eq_abs] using (hnorm_sStar.trans hle_sStar).trans_eq heval_sStar
      calc
        B (xStar - x) * |∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
            deriv φ s * (sStar - s) * f x s *
              (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))|
          ≤ B (xStar - x) * ((M_φ1 * M_R) * (xStar - x) ^ 2) :=
            mul_le_mul_of_nonneg_left htot (hB.2.2.2.1 (xStar - x))
        _ = (M_φ1 * M_R) * (B (xStar - x) * (xStar - x) ^ 2) := by ring
    · simp [hB.2.2.2.2.1 (xStar - x) hmem]
  have hint_ker_x : Integrable (fun xStar ↦ (M_φ1 * M_R) * (B (xStar - x) * (xStar - x) ^ 2))
      volume := (hker_int.comp_sub_right x).const_mul _
  have hnorm_le :
      |∫ xStar : ℝ, B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          deriv φ s * (sStar - s) * f x s *
            (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))| ≤
        (M_φ1 * M_R) * (η ^ 2 * kernelMass B) := by
    have hnorm :
        ‖∫ xStar : ℝ, B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          deriv φ s * (sStar - s) * f x s *
            (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ ≤
        ∫ xStar : ℝ, ‖B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          deriv φ s * (sStar - s) * f x s *
            (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm
    have h1 := hnorm.trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      hint_ker_x (ae_of_all _ hpoint))
    have h2 : (∫ xStar : ℝ, (M_φ1 * M_R) * (B (xStar - x) * (xStar - x) ^ 2)) ≤
        (M_φ1 * M_R) * (η ^ 2 * kernelMass B) := by
      rw [integral_const_mul, hshift2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM1 hM_R_nn)
      calc
        (∫ y : ℝ, B y * y ^ 2) ≤ ∫ y : ℝ, η ^ 2 * B y := by
          refine integral_mono hker_int (hB.integrable.const_mul _) fun y ↦ ?_
          by_cases hy : y ∈ Icc (0 : ℝ) η
          · have hsq : y ^ 2 ≤ η ^ 2 := by nlinarith [hy.1, hy.2, hB.1]
            nlinarith [hB.2.2.2.1 y, hsq]
          · simp [hB.2.2.2.2.1 y hy]
        _ = η ^ 2 * kernelMass B := by rw [integral_const_mul, kernelMass_def]
    exact h1.trans h2
  rw [hrew_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∫ xStar : ℝ, B (xStar - x) * ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        deriv φ s * (sStar - s) * f x s *
          (f xStar sStar - (f x sStar + dfx x sStar * (xStar - x)))|
      ≤ (1 / 2 : ℝ) * ((M_φ1 * M_R) * (η ^ 2 * kernelMass B)) := by gcongr
    _ = (1 / 2 : ℝ) * M_φ1 * M_R * η ^ 2 * kernelMass B := by ring

/-- `ContDiff` specialization of `genFTLLimitWeak_taylorApproximation_bound` (`eq:Q_tilde.weak`):
when `y ↦ f(y, s_*)` is `C²` for each `s_* > 0` with `|∂_x² f(y, s_*)| / 2 ≤ R₂(s_*)` on
`[x, x + η]`, Lagrange's Taylor remainder yields the same `O(η²)` bound with
`dfx x s_* = deriv (fun y ↦ f y s_*) x`. -/
theorem genFTLLimitWeak_taylorApproximation_bound_of_contDiff {B : ℝ → ℝ} {η M_B : ℝ}
    {f : ℝ → ℝ → ℝ} {φ R₂ : ℝ → ℝ} {x M_φ1 : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hM1 : 0 ≤ M_φ1)
    (hφ : ContDiff ℝ 1 φ)
    (hφ1 : ∀ s : ℝ, 0 < s → |deriv φ s| ≤ M_φ1)
    (hf_nn : ∀ s : ℝ, 0 < s → 0 ≤ f x s)
    (hf_c2 : ∀ sStar : ℝ, 0 < sStar → ContDiff ℝ 2 (fun y ↦ f y sStar))
    (hR2_bound : ∀ y ∈ Icc x (x + η), ∀ sStar : ℝ, 0 < sStar →
      |iteratedDeriv 2 (fun z ↦ f z sStar) y| / 2 ≤ R₂ sStar)
    (hf_meas : ∀ y ∈ Icc x (x + η), AEStronglyMeasurable (f y) (volume.restrict (Ioi (0 : ℝ))))
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hdf0 : IntegrableOn (fun sStar ↦ deriv (fun y ↦ f y sStar) x) (Ioi (0 : ℝ)) volume)
    (hdf1 : IntegrableOn (fun sStar ↦ sStar * deriv (fun y ↦ f y sStar) x) (Ioi (0 : ℝ)) volume)
    (hR0 : IntegrableOn R₂ (Ioi (0 : ℝ)) volume)
    (hR1 : IntegrableOn (fun sStar ↦ sStar * R₂ sStar) (Ioi (0 : ℝ)) volume)
    (hInt_full : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * deriv φ s * (sStar - s) * f x s * f xStar sStar)
      volume) :
    |genFTLLimitWeakOperator B f φ x -
        (kernelMass B * genFTLBoltzmannWeak f f φ x +
          kernelFirstMoment B *
            genFTLBoltzmannWeak f (fun y sStar ↦ deriv (fun z ↦ f z sStar) y) φ x)| ≤
      (1 / 2 : ℝ) * M_φ1 *
        (headwayDensity f x * (∫ sStar in Ioi (0 : ℝ), sStar * R₂ sStar) +
          headwayFirstMoment f x * (∫ sStar in Ioi (0 : ℝ), R₂ sStar)) *
        η ^ 2 * kernelMass B := by
  have hφ_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Ioi (0 : ℝ))) :=
    (hφ.continuous_deriv le_rfl).measurable.aestronglyMeasurable
  have hR2_nn : ∀ sStar : ℝ, 0 < sStar → 0 ≤ R₂ sStar := fun sStar hsStar ↦
    le_trans (by positivity) (hR2_bound x ⟨le_rfl, by linarith [hB.1]⟩ sStar hsStar)
  have htaylor : ∀ xStar ∈ Icc x (x + η), ∀ sStar : ℝ, 0 < sStar →
      |f xStar sStar - (f x sStar + deriv (fun y ↦ f y sStar) x * (xStar - x))| ≤
        R₂ sStar * (xStar - x) ^ 2 := by
    intro xStar hxStar sStar hsStar
    by_cases hsame : x = xStar
    · subst hsame; simp
    · obtain ⟨barX, hbarX_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hsame
        (n := 1) (hf_c2 sStar hsStar).contDiffOn
      have huniq : UniqueDiffOn ℝ (uIcc x xStar) := uniqueDiffOn_Icc (min_lt_max.mpr hsame)
      have htay : taylorWithinEval (fun y ↦ f y sStar) 1 (uIcc x xStar) x xStar =
          f x sStar + deriv (fun y ↦ f y sStar) x * (xStar - x) := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        have hd : DifferentiableAt ℝ (fun y ↦ f y sStar) x :=
          ((hf_c2 sStar hsStar).differentiable (by norm_num)).differentiableAt
        rw [iteratedDerivWithin_one, hd.derivWithin (huniq x left_mem_uIcc)]
        simp [mul_comm]
      rw [htay] at hrem
      have hfac2 : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, hfac2] at hrem
      have hbar_cc : barX ∈ Icc x (x + η) :=
        uIcc_subset_Icc ⟨le_rfl, by linarith [hB.1]⟩ hxStar
          ⟨(Ioo_subset_Icc_self hbarX_mem).1, (Ioo_subset_Icc_self hbarX_mem).2⟩
      rw [hrem, abs_div, abs_mul, abs_pow, sq_abs, show |(2 : ℝ)| = 2 by norm_num]
      have hbd := hR2_bound barX hbar_cc sStar hsStar
      calc
        |iteratedDeriv 2 (fun z ↦ f z sStar) barX| * (xStar - x) ^ 2 / 2
          = (|iteratedDeriv 2 (fun z ↦ f z sStar) barX| / 2) * (xStar - x) ^ 2 := by ring
        _ ≤ R₂ sStar * (xStar - x) ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
  exact genFTLLimitWeak_taylorApproximation_bound
    (dfx := fun y sStar ↦ deriv (fun z ↦ f z sStar) y) hB hM1 hφ1 hφ_meas hf_nn hR2_nn htaylor
    hf_meas hf0 hf1 hdf0 hdf1 hR0 hR1 hInt_full

/-! ### Headway Moments & Scaled Balance Laws (`eq:int.s^2Q`, `eq:feps-balance.laws-s`) -/

/-- Mass conservation (`φ ≡ 1`): `∫_{ℝ₊} \tilde{Q}_B(f, g)(x, s) ds = 0` (`sect:gen_FTL`). -/
theorem integral_genFTLBoltzmannWeak_one (f g : ℝ → ℝ → ℝ) (x : ℝ) :
    genFTLBoltzmannWeak f g (fun _ ↦ 1) x = 0 := by
  rw [genFTLBoltzmannWeak_def]
  have h0 : ∀ s : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) s = 0 := fun s ↦ by simp
  simp [h0]

/-- Headway conservation for `\tilde{Q}_B(f, f)` (`φ(s) = s`):
`∫_{ℝ₊} s \tilde{Q}_B(f, f)(x, s) ds = 0` (`sect:gen_FTL`). -/
theorem integral_genFTLBoltzmannWeak_id (f : ℝ → ℝ → ℝ) (x : ℝ)
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume) :
    genFTLBoltzmannWeak f f id x = 0 := by
  rw [genFTLBoltzmannWeak_def]
  have hs_eval : ∀ sStar : ℝ,
      (∫ s in Ioi (0 : ℝ), deriv id s * (sStar - s) * f x s * f x sStar) =
      f x sStar * (sStar * headwayDensity f x - headwayFirstMoment f x) := by
    intro sStar
    have hrew : (fun s ↦ deriv id s * (sStar - s) * f x s * f x sStar) =
        fun s ↦ f x sStar * (sStar * f x s - s * f x s) := by ext s; simp; ring
    rw [hrew, integral_const_mul, integral_sub (hf0.const_mul _) hf1, integral_const_mul,
      ← headwayDensity_def, ← headwayFirstMoment_def]
  simp_rw [hs_eval]
  have hrew2 : (fun sStar ↦ f x sStar * (sStar * headwayDensity f x - headwayFirstMoment f x)) =
      fun sStar ↦ headwayDensity f x * (sStar * f x sStar) -
        headwayFirstMoment f x * f x sStar := by ext sStar; ring
  rw [hrew2, integral_sub (hf1.const_mul _) (hf0.const_mul _),
    integral_const_mul, integral_const_mul, ← headwayFirstMoment_def, ← headwayDensity_def]
  ring

/-- Second-moment headway relaxation identity (`eq:int.s^2Q`):
`∫_{ℝ₊} s² \tilde{Q}_B(f, f)(x, s) ds = ρ(x)² (h(x)² - E(x))`. -/
theorem integral_genFTLBoltzmannWeak_sq {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hρx : headwayDensity f x ≠ 0)
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hf2 : IntegrableOn (fun s ↦ s ^ 2 * f x s) (Ioi (0 : ℝ)) volume) :
    genFTLBoltzmannWeak f f (fun s ↦ s ^ 2) x =
      headwayDensity f x ^ 2 * (headwayMean f x ^ 2 - headwayEnergy f x) := by
  rw [genFTLBoltzmannWeak_def]
  have hderiv : ∀ s : ℝ, deriv (fun t : ℝ ↦ t ^ 2) s = 2 * s :=
    fun s ↦ (by simpa using (hasDerivAt_pow 2 s) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s).deriv
  have hs_eval : ∀ sStar : ℝ,
      (∫ s in Ioi (0 : ℝ), deriv (fun t : ℝ ↦ t ^ 2) s * (sStar - s) * f x s * f x sStar) =
      2 * f x sStar * (sStar * headwayFirstMoment f x - headwaySecondMoment f x) := by
    intro sStar
    have hrew : (fun s ↦ deriv (fun t : ℝ ↦ t ^ 2) s * (sStar - s) * f x s * f x sStar) =
        fun s ↦ (2 * f x sStar) * (sStar * (s * f x s) - s ^ 2 * f x s) := by
      ext s; rw [hderiv s]; ring
    rw [hrew, integral_const_mul, integral_sub (hf1.const_mul _) hf2, integral_const_mul,
      ← headwayFirstMoment_def, ← headwaySecondMoment_def]
  simp_rw [hs_eval]
  have hrew2 :
      (fun sStar ↦ 2 * f x sStar * (sStar * headwayFirstMoment f x - headwaySecondMoment f x)) =
      fun sStar ↦ 2 * (headwayFirstMoment f x * (sStar * f x sStar) -
        headwaySecondMoment f x * f x sStar) := by ext sStar; ring
  rw [hrew2, integral_const_mul, integral_sub (hf1.const_mul _) (hf0.const_mul _),
    integral_const_mul, integral_const_mul, ← headwayFirstMoment_def, ← headwayDensity_def]
  have h1 := headwayDensity_mul_headwayMean hρx
  have h2 := headwayDensity_mul_headwayEnergy hρx
  rw [← h1, ← h2]
  ring

/-- First headway moment of the spatial correction operator `\tilde{Q}_B(f, ∂_x f)`
(`eq:feps-balance.laws-s`):
`∫_{ℝ₊} s \tilde{Q}_B(f, ∂_x f)(x, s) ds = (1 / 2) (ρ(x) ∂_x(ρ h)(x) - ρ h(x) ∂_x ρ(x))`. -/
theorem integral_genFTLBoltzmannWeak_correction_id {f dfx : ℝ → ℝ → ℝ} {x : ℝ}
    (hf0 : IntegrableOn (f x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f x s) (Ioi (0 : ℝ)) volume)
    (hdf0 : IntegrableOn (dfx x) (Ioi (0 : ℝ)) volume)
    (hdf1 : IntegrableOn (fun s ↦ s * dfx x s) (Ioi (0 : ℝ)) volume) :
    genFTLBoltzmannWeak f dfx id x =
      (1 / 2 : ℝ) *
        (headwayDensity f x * headwayFirstMoment dfx x -
          headwayFirstMoment f x * headwayDensity dfx x) := by
  rw [genFTLBoltzmannWeak_def]
  have hs_eval : ∀ sStar : ℝ,
      (∫ s in Ioi (0 : ℝ), deriv id s * (sStar - s) * f x s * dfx x sStar) =
      dfx x sStar * (sStar * headwayDensity f x - headwayFirstMoment f x) := by
    intro sStar
    have hrew : (fun s ↦ deriv id s * (sStar - s) * f x s * dfx x sStar) =
        fun s ↦ dfx x sStar * (sStar * f x s - s * f x s) := by ext s; simp; ring
    rw [hrew, integral_const_mul, integral_sub (hf0.const_mul _) hf1, integral_const_mul,
      ← headwayDensity_def, ← headwayFirstMoment_def]
  simp_rw [hs_eval]
  have hrew2 : (fun sStar ↦ dfx x sStar * (sStar * headwayDensity f x - headwayFirstMoment f x)) =
      fun sStar ↦ headwayDensity f x * (sStar * dfx x sStar) -
        headwayFirstMoment f x * dfx x sStar := by ext sStar; ring
  rw [hrew2, integral_sub (hdf1.const_mul _) (hdf0.const_mul _),
    integral_const_mul, integral_const_mul, ← headwayFirstMoment_def, ← headwayDensity_def]

/-- Right-linearity of the weak generalised FTL limit operator:
`\tilde{Q}_B(f, c • g)[φ] = c * \tilde{Q}_B(f, g)[φ]` (`eq:kinetic.strong.eps-2nd.ord-s`). -/
theorem genFTLBoltzmannWeak_smul_right (c : ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLBoltzmannWeak f (c • g) φ x = c * genFTLBoltzmannWeak f g φ x := by
  rw [genFTLBoltzmannWeak_def, genFTLBoltzmannWeak_def]
  have hinner : ∀ sStar : ℝ,
      (∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * (c • g) x sStar) =
      c * ∫ s in Ioi (0 : ℝ), deriv φ s * (sStar - s) * f x s * g x sStar := by
    intro sStar
    have hrew : (fun s ↦ deriv φ s * (sStar - s) * f x s * (c • g) x sStar) =
        fun s ↦ c * (deriv φ s * (sStar - s) * f x s * g x sStar) := by
      ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew, integral_const_mul]
  simp_rw [hinner, integral_const_mul]
  ring

/-- Algebraic rescaling of `eq:kinetic.strong.eps-2nd.ord-s` via right-linearity of `\tilde{Q}_B`:
`(1 / ε) (ℬ₀ \tilde{Q}_B(f, f)[φ] + ℬ₁ \tilde{Q}_B(f, ε ∂_x f)[φ]) =`
`(ℬ₀ / ε) \tilde{Q}_B(f, f)[φ] + ℬ₁ \tilde{Q}_B(f, ∂_x f)[φ]` for `ε ≠ 0`. -/
theorem genFTLScaledKineticEquation_rhs_eq {B : ℝ → ℝ} {eps : ℝ} {f dfx : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} {x : ℝ} (heps : eps ≠ 0) :
    (1 / eps) *
        (kernelMass B * genFTLBoltzmannWeak f f φ x +
          kernelFirstMoment B * genFTLBoltzmannWeak f (eps • dfx) φ x) =
      (kernelMass B / eps) * genFTLBoltzmannWeak f f φ x +
        kernelFirstMoment B * genFTLBoltzmannWeak f dfx φ x := by
  rw [genFTLBoltzmannWeak_smul_right]
  field_simp [heps]

/-- Scaled headway balance laws (`eq:feps-balance.laws-s`) over `Ioi (0 : ℝ)`: integrating the
scaled kinetic equation (`eq:kinetic.strong.eps-2nd.ord-s`) against `φ(s) = 1` and `φ(s) = s` on
`(0, ∞)` and differentiating under the improper integral sign via `hasDerivAt_setIntegral_Ioi`
produces the exact mass conservation and headway-momentum balance laws. -/
theorem genFTLScaledBalanceLaws {V : ℝ → ℝ} {fEps : ℝ → ℝ → ℝ → ℝ}
    {bound_t bound_x : ℝ → ℝ} {B0 B1 eps x t : ℝ} {U_t U_x : Set ℝ}
    (_heps : eps ≠ 0)
    (hV : IsOptimalSpeed V)
    (hV_meas : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (ht : U_t ∈ 𝓝 t) (hx : U_x ∈ 𝓝 x)
    (hf0 : IntegrableOn (fun s ↦ fEps x s t) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * fEps x s t) (Ioi (0 : ℝ)) volume)
    (hf_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun s ↦ fEps x s τ) (volume.restrict (Ioi 0)))
    (hf_x_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun s ↦ fEps y s t) (volume.restrict (Ioi 0)))
    (hdt_meas : AEStronglyMeasurable (fun s ↦ deriv (fun τ ↦ fEps x s τ) t)
      (volume.restrict (Ioi (0 : ℝ))))
    (hdx_meas : AEStronglyMeasurable (fun s ↦ deriv (fun y ↦ fEps y s t) x)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_t0 : IntegrableOn bound_t (Ioi (0 : ℝ)) volume)
    (hbound_t1 : IntegrableOn (fun s ↦ s * bound_t s) (Ioi (0 : ℝ)) volume)
    (hbound_x0 : IntegrableOn bound_x (Ioi (0 : ℝ)) volume)
    (hbound_x1 : IntegrableOn (fun s ↦ s * bound_x s) (Ioi (0 : ℝ)) volume)
    (hdt_bound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ τ ∈ U_t, ‖deriv (fun τ' ↦ fEps x s τ') τ‖ ≤ bound_t s)
    (hdx_bound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ y ∈ U_x, ‖deriv (fun y' ↦ fEps y' s t) y‖ ≤ bound_x s)
    (hdt_diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ τ ∈ U_t, DifferentiableAt ℝ (fun τ' ↦ fEps x s τ') τ)
    (hdx_diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ y ∈ U_x, DifferentiableAt ℝ (fun y' ↦ fEps y' s t) y)
    (hpde_one :
      (∫ s in Ioi (0 : ℝ), deriv (fun τ ↦ fEps x s τ) t + V s * deriv (fun y ↦ fEps y s t) x) =
        (B0 / eps) * genFTLBoltzmannWeak (fun y s ↦ fEps y s t) (fun y s ↦ fEps y s t)
          (fun _ ↦ 1) x +
          B1 * genFTLBoltzmannWeak (fun y s ↦ fEps y s t)
            (fun y s ↦ deriv (fun z ↦ fEps z s t) y) (fun _ ↦ 1) x)
    (hpde_id :
      (∫ s in Ioi (0 : ℝ), s * (deriv (fun τ ↦ fEps x s τ) t +
          V s * deriv (fun y ↦ fEps y s t) x)) =
        (B0 / eps) * genFTLBoltzmannWeak (fun y s ↦ fEps y s t) (fun y s ↦ fEps y s t) id x +
          B1 * genFTLBoltzmannWeak (fun y s ↦ fEps y s t)
            (fun y s ↦ deriv (fun z ↦ fEps z s t) y) id x) :
    deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), fEps x s τ) t +
        deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), V s * fEps y s t) x = 0 ∧
      deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), s * fEps x s τ) t +
        deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), s * (V s * fEps y s t)) x =
          (B1 / 2 : ℝ) *
            ((∫ s in Ioi (0 : ℝ), fEps x s t) *
                deriv (fun y ↦ ∫ sStar in Ioi (0 : ℝ), sStar * fEps y sStar t) x -
              (∫ s in Ioi (0 : ℝ), s * fEps x s t) *
                deriv (fun y ↦ ∫ sStar in Ioi (0 : ℝ), fEps y sStar t) x) := by
  have ht_mem : t ∈ U_t := mem_of_mem_nhds ht
  have hx_mem : x ∈ U_x := mem_of_mem_nhds hx
  have hV_bnd : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), |V s| ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hmem := hV s hs.le
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hVf0 : IntegrableOn (fun s ↦ V s * fEps x s t) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono hf0 (hV_meas.mul hf0.aestronglyMeasurable) ?_
    filter_upwards [hV_bnd] with s hVs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right hVs (abs_nonneg _)).trans_eq (one_mul _)
  have hVf1 : IntegrableOn (fun s ↦ s * (V s * fEps x s t)) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono hf1
      (aestronglyMeasurable_id.mul (hV_meas.mul hf0.aestronglyMeasurable)) ?_
    filter_upwards [hV_bnd] with s hVs
    have hrew : s * (V s * fEps x s t) = V s * (s * fEps x s t) := by ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right hVs (abs_nonneg _)).trans_eq (one_mul _)
  have hdt0 : IntegrableOn (fun s ↦ deriv (fun τ ↦ fEps x s τ) t) (Ioi (0 : ℝ)) volume := by
    refine hbound_t0.mono' hdt_meas ?_
    filter_upwards [hdt_bound] with s hs
    exact hs t ht_mem
  have hdt1 : IntegrableOn (fun s ↦ s * deriv (fun τ ↦ fEps x s τ) t) (Ioi (0 : ℝ)) volume := by
    refine hbound_t1.mono' (aestronglyMeasurable_id.mul hdt_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hdt_bound] with s hs hsb
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hsb t ht_mem) hs0.le
  have hdx0 : IntegrableOn (fun s ↦ deriv (fun y ↦ fEps y s t) x) (Ioi (0 : ℝ)) volume := by
    refine hbound_x0.mono' hdx_meas ?_
    filter_upwards [hdx_bound] with s hs
    exact hs x hx_mem
  have hdx1 : IntegrableOn (fun s ↦ s * deriv (fun y ↦ fEps y s t) x) (Ioi (0 : ℝ)) volume := by
    refine hbound_x1.mono' (aestronglyMeasurable_id.mul hdx_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hdx_bound] with s hs hsb
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hsb x hx_mem) hs0.le
  have hVdx0 : IntegrableOn (fun s ↦ V s * deriv (fun y ↦ fEps y s t) x)
      (Ioi (0 : ℝ)) volume := by
    refine hbound_x0.mono' (hV_meas.mul hdx_meas) ?_
    filter_upwards [hV_bnd, hdx_bound] with s hVs hsb
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hVs (by simpa [Real.norm_eq_abs] using hsb x hx_mem)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hVdx1 : IntegrableOn (fun s ↦ s * (V s * deriv (fun y ↦ fEps y s t) x))
      (Ioi (0 : ℝ)) volume := by
    refine hbound_x1.mono' (aestronglyMeasurable_id.mul (hV_meas.mul hdx_meas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hV_bnd, hdx_bound] with s hs hVs hsb
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0, abs_mul]
    have hmul : |V s| * |deriv (fun y ↦ fEps y s t) x| ≤ bound_x s :=
      (mul_le_mul hVs (by simpa [Real.norm_eq_abs] using hsb x hx_mem)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_left hmul hs0.le
  have hd_t0 : deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), fEps x s τ) t =
      ∫ s in Ioi (0 : ℝ), deriv (fun τ ↦ fEps x s τ) t :=
    (hasDerivAt_setIntegral_Ioi ht hf_t_meas hf0 hdt_meas hdt_bound hbound_t0
      (hdt_diff.mono fun _ hs τ hτ ↦ (hs τ hτ).hasDerivAt)).deriv
  have hd_t1 : deriv (fun τ ↦ ∫ s in Ioi (0 : ℝ), s * fEps x s τ) t =
      ∫ s in Ioi (0 : ℝ), s * deriv (fun τ ↦ fEps x s τ) t := by
    refine (hasDerivAt_setIntegral_Ioi
      (F := fun τ s ↦ s * fEps x s τ)
      (F' := fun τ s ↦ s * deriv (fun τ' ↦ fEps x s τ') τ) ht
      (hf_t_meas.mono fun _ hτ ↦ aestronglyMeasurable_id.mul hτ) hf1
      (aestronglyMeasurable_id.mul hdt_meas) ?_ hbound_t1 ?_).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdt_bound] with s hs hsb τ hτ
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hsb τ hτ) hs0.le
    · filter_upwards [hdt_diff] with s hs τ hτ
      exact (hs τ hτ).hasDerivAt.const_mul s
  have hd_x0 : deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), fEps y s t) x =
      ∫ s in Ioi (0 : ℝ), deriv (fun y ↦ fEps y s t) x :=
    (hasDerivAt_setIntegral_Ioi hx hf_x_meas hf0 hdx_meas hdx_bound hbound_x0
      (hdx_diff.mono fun _ hs y hy ↦ (hs y hy).hasDerivAt)).deriv
  have hd_x1 : deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), s * fEps y s t) x =
      ∫ s in Ioi (0 : ℝ), s * deriv (fun y ↦ fEps y s t) x := by
    refine (hasDerivAt_setIntegral_Ioi
      (F := fun y s ↦ s * fEps y s t)
      (F' := fun y s ↦ s * deriv (fun y' ↦ fEps y' s t) y) hx
      (hf_x_meas.mono fun _ hy ↦ aestronglyMeasurable_id.mul hy) hf1
      (aestronglyMeasurable_id.mul hdx_meas) ?_ hbound_x1 ?_).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdx_bound] with s hs hsb y hy
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hsb y hy) hs0.le
    · filter_upwards [hdx_diff] with s hs y hy
      exact (hs y hy).hasDerivAt.const_mul s
  have hd_Vx0 : deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), V s * fEps y s t) x =
      ∫ s in Ioi (0 : ℝ), V s * deriv (fun y ↦ fEps y s t) x := by
    refine (hasDerivAt_setIntegral_Ioi
      (F := fun y s ↦ V s * fEps y s t)
      (F' := fun y s ↦ V s * deriv (fun y' ↦ fEps y' s t) y) hx
      (hf_x_meas.mono fun _ hy ↦ hV_meas.mul hy) hVf0 (hV_meas.mul hdx_meas) ?_ hbound_x0 ?_).deriv
    · filter_upwards [hV_bnd, hdx_bound] with s hVs hsb y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hVs (by simpa [Real.norm_eq_abs] using hsb y hy)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hdx_diff] with s hs y hy
      exact (hs y hy).hasDerivAt.const_mul (V s)
  have hd_Vx1 : deriv (fun y ↦ ∫ s in Ioi (0 : ℝ), s * (V s * fEps y s t)) x =
      ∫ s in Ioi (0 : ℝ), s * (V s * deriv (fun y ↦ fEps y s t) x) := by
    refine (hasDerivAt_setIntegral_Ioi
      (F := fun y s ↦ s * (V s * fEps y s t))
      (F' := fun y s ↦ s * (V s * deriv (fun y' ↦ fEps y' s t) y)) hx
      (hf_x_meas.mono fun _ hy ↦ aestronglyMeasurable_id.mul (hV_meas.mul hy))
      hVf1 (aestronglyMeasurable_id.mul (hV_meas.mul hdx_meas)) ?_ hbound_x1 ?_).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hV_bnd, hdx_bound] with s hs hVs hsb y hy
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hVs (by simpa [Real.norm_eq_abs] using hsb y hy)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hs0.le
    · filter_upwards [hdx_diff] with s hs y hy
      exact ((hs y hy).hasDerivAt.const_mul (V s)).const_mul s
  constructor
  · rw [hd_t0, hd_Vx0, ← integral_add hdt0 hVdx0, hpde_one,
      integral_genFTLBoltzmannWeak_one, integral_genFTLBoltzmannWeak_one, mul_zero, mul_zero,
      add_zero]
  · have hrew_id : (fun s ↦ s * (deriv (fun τ ↦ fEps x s τ) t +
        V s * deriv (fun y ↦ fEps y s t) x)) =
        fun s ↦ s * deriv (fun τ ↦ fEps x s τ) t +
          s * (V s * deriv (fun y ↦ fEps y s t) x) := by ext s; ring
    rw [hd_t1, hd_Vx1, ← integral_add hdt1 hVdx1, ← hrew_id, hpde_id,
      integral_genFTLBoltzmannWeak_id (fun y s ↦ fEps y s t) x hf0 hf1,
      integral_genFTLBoltzmannWeak_correction_id hf0 hf1 hdx0 hdx1,
      mul_zero, zero_add]
    simp only [headwayDensity_def, headwayFirstMoment_def, hd_x0, hd_x1]
    ring

/-! ### Monokinetic Closure & Generalised ARZ System (`eq:generalised_ARZ`) -/

/-- Local equilibrium monokinetic closure (`sect:gen_FTL`): for `ρ⁰(x) ≠ 0`, vanishing of the
second headway moment `∫_{ℝ₊} s² \tilde{Q}_B(f⁰, f⁰)(x, s) ds = 0` yields `E⁰(x) = (h⁰(x))²`. -/
theorem genFTLLocalEquilibrium_energy_eq {f0 : ℝ → ℝ → ℝ} {x : ℝ}
    (hρx : headwayDensity f0 x ≠ 0)
    (hf0 : IntegrableOn (f0 x) (Ioi (0 : ℝ)) volume)
    (hf1 : IntegrableOn (fun s ↦ s * f0 x s) (Ioi (0 : ℝ)) volume)
    (hf2 : IntegrableOn (fun s ↦ s ^ 2 * f0 x s) (Ioi (0 : ℝ)) volume)
    (heq : genFTLBoltzmannWeak f0 f0 (fun s ↦ s ^ 2) x = 0) :
    headwayEnergy f0 x = headwayMean f0 x ^ 2 := by
  rw [integral_genFTLBoltzmannWeak_sq hρx hf0 hf1 hf2] at heq
  have hdiff : headwayMean f0 x ^ 2 - headwayEnergy f0 x = 0 :=
    (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 hρx)
  linarith

/-- Derivation of the generalised ARZ macroscopic system (`eq:generalised_ARZ`): from the
monokinetic headway balance laws for differentiable PDE fields `ρ, h : ℝ → ℝ → ℝ` and
`V : ℝ → ℝ` with `ρ x t ≠ 0`,
`∂_t ρ + ∂_x (ρ 𝒱(h)) = 0` and
`∂_t (ρ h) + ∂_x (ρ h 𝒱(h)) = (ℬ₁ / 2) (ρ ∂_x (ρ h) - ρ h ∂_x ρ)`,
product and chain rules yield `∂_t h + (𝒱(h) - ρ (ℬ₁ / 2)) ∂_x h = 0`. -/
theorem generalisedARZ_of_balanceLaws {V : ℝ → ℝ} {ρ h : ℝ → ℝ → ℝ} {B1 x t : ℝ}
    (hρ : ρ x t ≠ 0)
    (ht_rho : DifferentiableAt ℝ (fun τ ↦ ρ x τ) t)
    (hx_rho : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (ht_h : DifferentiableAt ℝ (fun τ ↦ h x τ) t)
    (hx_h : DifferentiableAt ℝ (fun y ↦ h y t) x)
    (hV_diff : DifferentiableAt ℝ V (h x t))
    (hmass : deriv (fun τ ↦ ρ x τ) t + deriv (fun y ↦ ρ y t * V (h y t)) x = 0)
    (hmom : deriv (fun τ ↦ ρ x τ * h x τ) t + deriv (fun y ↦ ρ y t * h y t * V (h y t)) x =
      (B1 / 2) * (ρ x t * deriv (fun y ↦ ρ y t * h y t) x -
        (ρ x t * h x t) * deriv (fun y ↦ ρ y t) x)) :
    deriv (fun τ ↦ ρ x τ) t + deriv (fun y ↦ ρ y t * V (h y t)) x = 0 ∧
      deriv (fun τ ↦ h x τ) t + (V (h x t) - ρ x t * (B1 / 2)) * deriv (fun y ↦ h y t) x = 0 := by
  refine ⟨hmass, ?_⟩
  have hVh : HasDerivAt (fun y ↦ V (h y t)) (deriv V (h x t) * deriv (fun y ↦ h y t) x) x :=
    HasDerivAt.comp (x := x) hV_diff.hasDerivAt hx_h.hasDerivAt
  have hmass_flux : deriv (fun y ↦ ρ y t * V (h y t)) x =
      deriv (fun y ↦ ρ y t) x * V (h x t) +
        ρ x t * (deriv V (h x t) * deriv (fun y ↦ h y t) x) :=
    (hx_rho.hasDerivAt.mul hVh).deriv
  have hmom_t : deriv (fun τ ↦ ρ x τ * h x τ) t =
      deriv (fun τ ↦ ρ x τ) t * h x t + ρ x t * deriv (fun τ ↦ h x τ) t :=
    (ht_rho.hasDerivAt.mul ht_h.hasDerivAt).deriv
  have hrh_x : deriv (fun y ↦ ρ y t * h y t) x =
      deriv (fun y ↦ ρ y t) x * h x t + ρ x t * deriv (fun y ↦ h y t) x :=
    (hx_rho.hasDerivAt.mul hx_h.hasDerivAt).deriv
  have hmom_flux : deriv (fun y ↦ ρ y t * h y t * V (h y t)) x =
      (deriv (fun y ↦ ρ y t) x * h x t + ρ x t * deriv (fun y ↦ h y t) x) * V (h x t) +
        (ρ x t * h x t) * (deriv V (h x t) * deriv (fun y ↦ h y t) x) :=
    ((hx_rho.hasDerivAt.mul hx_h.hasDerivAt).mul hVh).deriv
  rw [hmass_flux] at hmass
  rw [hmom_t, hmom_flux, hrh_x] at hmom
  have hmass_h : (deriv (fun τ ↦ ρ x τ) t +
      (deriv (fun y ↦ ρ y t) x * V (h x t) +
        ρ x t * (deriv V (h x t) * deriv (fun y ↦ h y t) x))) * h x t = 0 := by
    linear_combination h x t * hmass
  have hcancel : ρ x t *
      (deriv (fun τ ↦ h x τ) t + (V (h x t) - ρ x t * (B1 / 2)) * deriv (fun y ↦ h y t) x) = 0 := by
    linear_combination hmom - hmass_h
  exact (mul_eq_zero.mp hcancel).resolve_left hρ

/-- Flux/convective Jacobian matrix `[[𝒱(h), ρ 𝒱'(h)], [0, 𝒱(h) - ρ (ℬ₁ / 2)]]` of the
generalised ARZ system (`eq:generalised_ARZ`) in `(ρ, h)` coordinates. -/
noncomputable def generalisedARZFluxJacobian (B1 ρ vh dvh : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![vh, ρ * dvh], ![0, vh - ρ * (B1 / 2)]]

lemma generalisedARZFluxJacobian_def (B1 ρ vh dvh : ℝ) :
    generalisedARZFluxJacobian B1 ρ vh dvh =
      Matrix.of ![![vh, ρ * dvh], ![0, vh - ρ * (B1 / 2)]] := by
  unfold generalisedARZFluxJacobian; rfl

/-- Characteristic polynomial of the generalised ARZ Jacobian (`eq:generalised_ARZ`) splits
completely over `ℝ` with real eigenvalues `𝒱(h)` and `𝒱(h) - ρ (ℬ₁ / 2)`. -/
theorem generalisedARZEigenvalues_charpoly (B1 ρ vh dvh : ℝ) :
    (generalisedARZFluxJacobian B1 ρ vh dvh).charpoly =
      (X - C vh) * (X - C (vh - ρ * (B1 / 2))) := by
  rw [Matrix.charpoly_fin_two]
  have htr :
      (generalisedARZFluxJacobian B1 ρ vh dvh).trace = vh + (vh - ρ * (B1 / 2)) := by
    simp [generalisedARZFluxJacobian_def, Matrix.trace, Fin.sum_univ_two]
  have hdet :
      (generalisedARZFluxJacobian B1 ρ vh dvh).det = vh * (vh - ρ * (B1 / 2)) := by
    simp [generalisedARZFluxJacobian_def, Matrix.det_fin_two]
  rw [htr, hdet, C_add, C_mul]
  ring

/-- Characterization of the characteristic eigenvalues of the generalised ARZ Jacobian
(`eq:generalised_ARZ`): `μ` is a root of `(generalisedARZFluxJacobian B1 ρ vh dvh).charpoly`
iff `μ = 𝒱(h)` or `μ = 𝒱(h) - ρ (ℬ₁ / 2)`. -/
theorem generalisedARZFluxJacobian_isRoot_iff (B1 ρ vh dvh μ : ℝ) :
    (generalisedARZFluxJacobian B1 ρ vh dvh).charpoly.IsRoot μ ↔
      μ = vh ∨ μ = vh - ρ * (B1 / 2) := by
  rw [Polynomial.IsRoot, generalisedARZEigenvalues_charpoly]
  simp [sub_eq_zero]

/-- Front-rear anisotropy (`eq:generalised_ARZ`): under Assumption `ass:B` with `ℬ₀ > 0`
(hence `ℬ₁ > 0`) and `0 ≤ ρ`, neither characteristic speed `{𝒱(h), 𝒱(h) - ρ (ℬ₁ / 2)}`
exceeds the vehicle flow speed `𝒱(h)`. -/
theorem generalisedARZEigenvalues_le_speed {B V : ℝ → ℝ} {η M_B ρ h : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hBpos : 0 < kernelMass B) (hρ : 0 ≤ ρ) :
    V h - ρ * (kernelFirstMoment B / 2) ≤ V h ∧ V h ≤ V h := by
  have hB1 : 0 < kernelFirstMoment B := hB.kernelFirstMoment_pos hBpos
  have hnonneg : 0 ≤ ρ * (kernelFirstMoment B / 2) :=
    mul_nonneg hρ (div_nonneg hB1.le (by norm_num))
  exact ⟨by linarith, le_rfl⟩

end Papers.arxiv_2206_00914
