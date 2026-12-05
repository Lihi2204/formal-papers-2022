module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.Operators

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak Solution Fourier ODE, Uniqueness, `H¹` Trace Refutation, and `A₃` Mode Solution

This module establishes the foundational uniqueness and structural properties of weak solutions
`IsWeakSolution` to the stabilized Helmholtz problem `\eqref{reguHelm}` from Definition 1 of
`arXiv:2206.11323v2`:

* `h01ValL_injective`: injectivity of `h01ValL : H¹₀(0, 1) →L[ℝ] L²(0, 1)`.
* `not_exists_weakSolution_of_const_one`: refutation of the literal `u₀^ε ∈ H¹(0, 1)`
  assumption at Definition 1 (`L345`), since `u^ε(0) ∈ H¹₀(0, 1)`.
* `weakSolution_ode_coeff_freq`, `weakSolution_fourier_ode`: second-order Fourier-coefficient
  ODE on `[0, 1]` satisfied by any `IsWeakSolution`.
* `weakSolution_unique`: uniqueness of `(u^ε, u^ε_x, u^ε_{xx})` for any `k, γ : ℝ` and `u₀^ε`.
* `singleModeA3WeakU`, `singleModeA3WeakUx`, `singleModeA3WeakUxx`, `isWeakSolution_singleMode_A3`:
  explicit exponentially growing single-mode weak solution in `A₃` for every `γ : ℝ`.

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Definition 1 (`\label{def:weak1}`, L337--347): `not_exists_weakSolution_of_const_one`,
  `weakSolution_fourier_ode`.
* Theorem 3 (`\label{thm:weak}`, L349--351): `weakSolution_unique` (uniqueness part).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-! ### Injectivity of `h01ValL` and Refutation of Literal `u₀^ε ∈ H¹(0, 1)` -/

/-- Injectivity of the canonical value embedding `h01ValL : H¹₀(0, 1) →L[ℝ] L²(0, 1)`. -/
theorem h01ValL_injective : Function.Injective h01ValL := by
  intro u v h
  rw [h01ValL_apply, h01ValL_apply] at h
  exact Subtype.ext (TauCeti.W1p.ext_value h)

/-- Disproof of the literal `u₀^ε ∈ H¹(0, 1)` assumption in Definition 1 (`L345`):
no weak solution `(u^ε, u^ε_x, u^ε_{xx})` exists when `u₀^ε = constOneH1 ∉ H¹₀(0, 1)`. -/
theorem not_exists_weakSolution_of_const_one (k γ : ℝ) :
    ¬ ∃ uε uεx uεxx, IsWeakSolution k γ constOneH1 uε uεx uεxx := by
  rintro ⟨uε, uεx, uεxx, hsol⟩
  have hmem : constOneH1 ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 := by
    rw [← hsol.init_val, h01InclL_apply]
    exact (uε ⟨0, left_mem_Icc.mpr zero_le_one⟩).2
  exact constOneH1_not_mem_w1p0Submodule hmem

/-! ### Second-Order Fourier ODE and Uniqueness of Weak Solutions -/

/-- Spectral ODE frequency coefficient for mode `j` of a weak solution to `\eqref{reguHelm}`:
`+λ_{j,k}` on `0 ≤ λ_{j,k} ≤ (log γ)²` and `-λ_{j,k}` otherwise. -/
def weakSolution_ode_coeff_freq (k γ : ℝ) (j : ℕ) : ℝ :=
  if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then eigenFreq k j
  else -eigenFreq k j

/-- Definitional unfolding of `weakSolution_ode_coeff_freq`. -/
theorem weakSolution_ode_coeff_freq_def (k γ : ℝ) (j : ℕ) :
    weakSolution_ode_coeff_freq k γ j =
      if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then eigenFreq k j
      else -eigenFreq k j := by
  rfl

/-- Second-order Dirichlet sine Fourier ODE satisfied on `[0, 1]` by any weak solution
`IsWeakSolution k γ u0ε uε uεx uεxx`. -/
theorem weakSolution_fourier_ode {k γ : ℝ} {u0ε : H1Unit}
    {uε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hsol : IsWeakSolution k γ u0ε uε uεx uεxx) (j : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ⟪h01ValL (uε (proj01 t)), dirichletSineL2 j⟫)
        ⟪uεx (proj01 x), dirichletSineL2 j⟫ (Set.Icc 0 1) x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ⟪uεx (proj01 t), dirichletSineL2 j⟫)
        (weakSolution_ode_coeff_freq k γ j *
          ⟪h01ValL (uε (proj01 x)), dirichletSineL2 j⟫)
        (Set.Icc 0 1) x) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simpa only [inner_zero_right, zero_add] using
      (hsol.hasDeriv_u x hx).inner ℝ
        (hasDerivWithinAt_const x (Set.Icc 0 1) (dirichletSineL2 j))
  · let ψ : H01Unit := dirichletSineH01 j
    let b : ℝ → ℝ := fun t ↦ ⟪uεx (proj01 t), dirichletSineL2 j⟫
    let c : ℝ → ℝ := fun t ↦ weakSolution_ode_coeff_freq k γ j *
      ⟪h01ValL (uε (proj01 t)), dirichletSineL2 j⟫
    have halg : ∀ t : ℝ,
        ⟪h01GradL (uε (proj01 t)), h01GradL ψ⟫ +
          ⟪operatorP k γ (h01ValL (uε (proj01 t))), h01ValL ψ⟫ -
          k ^ 2 * ⟪h01ValL (uε (proj01 t)), h01ValL ψ⟫ = -c t := by
      intro t
      have hgrad : ⟪h01GradL (uε (proj01 t)), h01GradL ψ⟫ =
          dirichletEigenvalue j *
            ⟪h01ValL (uε (proj01 t)), dirichletSineL2 j⟫ := by
        rw [show ψ = dirichletSineH01 j from rfl, h01GradL_dirichletSineH01, inner_smul_right,
          inner_h01Grad_dirichletCosineL2, ← mul_assoc,
          Real.mul_self_sqrt (dirichletEigenvalue_pos j).le]
      have hP : ⟪operatorP k γ (h01ValL (uε (proj01 t))), h01ValL ψ⟫ =
          (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
            -2 * eigenFreq k j
          else 0) *
            ⟪h01ValL (uε (proj01 t)), dirichletSineL2 j⟫ := by
        rw [show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01,
          inner_operatorP_dirichletSineL2]
        split_ifs <;> ring
      rw [hgrad, hP, show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01]
      dsimp only [c]
      rw [weakSolution_ode_coeff_freq_def, eigenFreq_def]
      split_ifs <;> ring
    have hae_rhs : (fun t ↦ (uεxx : ℝ → H1UnitDual) t (h01InclL ψ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] c := by
      filter_upwards [hsol.weak_eq ψ] with t ht
      have h := halg t
      linarith
    have hb_eq : (fun t ↦ ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ)
        (l2ToH1Dual (uεx (proj01 t)))) = b := by
      ext t
      rw [ContinuousLinearMap.apply_apply, l2ToH1Dual_apply, h1ValL_apply, h01InclL_apply,
        ← h01ValL_apply, show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01]
    have hw : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen b c 1 := by
      have hw0 := hsol.hasWeakDeriv_ux.clm_comp (ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ))
      rw [hb_eq] at hw0
      exact hw0.congr_ae_deriv hae_rhs
    have hc_cont : Continuous c :=
      continuous_const.mul
        (((h01ValL.continuous.comp uε.continuous).comp continuous_projIcc).inner continuous_const)
    have hb_cont : Continuous b :=
      (uεx.continuous.comp continuous_projIcc).inner continuous_const
    have hc_int : IntegrableOn c (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
      hc_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t = b 0 + ∫ s in (0 : ℝ)..t, c s := by
      intro t ht
      have hs := hw.integral_eq_sub hc_int hb_cont.continuousOn EventuallyEq.rfl
        (left_mem_Icc.mpr zero_le_one) ht
      linarith
    intro x hx
    have hder := ((hasDerivAt_const x (b 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 x)
        hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hc_cont.continuousAt)).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    rw [zero_add] at hder
    exact hder.congr (fun t ht ↦ hint_eq t ht) (hint_eq x hx)

private lemma isWeakSolution_sub {k γ : ℝ} {u0ε : H1Unit}
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsWeakSolution k γ u0ε u₁ ux₁ uxx₁)
    (h2 : IsWeakSolution k γ u0ε u₂ ux₂ uxx₂) :
    IsWeakSolution k γ 0 (u₁ - u₂) (ux₁ - ux₂) (uxx₁ - uxx₂) where
  hasDeriv_u x hx := by
    convert (h1.hasDeriv_u x hx).sub (h2.hasDeriv_u x hx) using 1
    ext t; simp [map_sub]
  hasWeakDeriv_ux := by
    have hsub := (h1.hasWeakDeriv_ux.sub h2.hasWeakDeriv_ux).congr_ae_deriv
      (Lp.coeFn_sub uxx₁ uxx₂).symm
    have hfun : (fun t ↦ l2ToH1Dual (ux₁ (proj01 t))) -
        (fun t ↦ l2ToH1Dual (ux₂ (proj01 t))) =
        fun t ↦ l2ToH1Dual ((ux₁ - ux₂) (proj01 t)) := by
      ext t
      simp [map_sub]
    rwa [hfun] at hsub
  weak_eq ψ := by
    filter_upwards [h1.weak_eq ψ, h2.weak_eq ψ, Lp.coeFn_sub uxx₁ uxx₂] with x hx1 hx2 hsub
    simp only [hsub, Pi.sub_apply, sub_apply, ContinuousMap.sub_apply,
      map_sub, inner_sub_left]
    linarith
  init_val := by rw [ContinuousMap.sub_apply, map_sub, h1.init_val, h2.init_val, sub_self]
  init_deriv := by rw [ContinuousMap.sub_apply, h1.init_deriv, h2.init_deriv, sub_self]

private lemma linear_ode_zero_of_init_zero {y z : ℝ → ℝ} {c : ℝ}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (z t) (Set.Icc 0 1) t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (c * y t) (Set.Icc 0 1) t)
    (hy0 : y 0 = 0) (hz0 : z 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    y t = 0 ∧ z t = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · let r : ℝ := Real.sqrt (-c)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hc_neg)
    have hr2 : r ^ 2 = -c := Real.sq_sqrt (neg_pos.mpr hc_neg).le
    have hcos : ∀ s, HasDerivWithinAt (fun τ ↦ Real.cos (r * τ)) (-(r * Real.sin (r * s)))
        (Set.Icc 0 1) s := fun s ↦
      ((hasDerivAt_mul_const r s).cos.congr_deriv (by ring)).hasDerivWithinAt
    have hsin : ∀ s, HasDerivWithinAt (fun τ ↦ Real.sin (r * τ)) (r * Real.cos (r * s))
        (Set.Icc 0 1) s := fun s ↦
      ((hasDerivAt_mul_const r s).sin.congr_deriv (by ring)).hasDerivWithinAt
    have h1 := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦
      (((hcos s).mul ((hy s hs).const_mul r)).sub ((hsin s).mul (hz s hs))).congr_deriv
        (by linear_combination -Real.sin (r * s) * y s * hr2)) ht h0
    have h2 := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦
      (((hsin s).mul ((hy s hs).const_mul r)).add ((hcos s).mul (hz s hs))).congr_deriv
        (by linear_combination Real.cos (r * s) * y s * hr2)) ht h0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mul_zero, Real.cos_zero, Real.sin_zero,
      hy0, hz0, sub_self, add_zero] at h1 h2
    have hsc := Real.sin_sq_add_cos_sq (r * t)
    exact ⟨mul_left_cancel₀ hr.ne'
      (by linear_combination Real.cos (r * t) * h1 + Real.sin (r * t) * h2 - r * y t * hsc),
      by linear_combination Real.cos (r * t) * h2 - Real.sin (r * t) * h1 - z t * hsc⟩
  · subst hc_zero
    have hz_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s = 0 := fun s hs ↦ by
      have h := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
        (fun τ hτ ↦ by simpa only [zero_mul] using hz τ hτ) hs h0
      rwa [hz0] at h
    have hy_eq : y t = 0 := by
      have h := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
        (fun s hs ↦ by have hs' := hy s hs; rwa [hz_eq s hs] at hs') ht h0
      rwa [hy0] at h
    exact ⟨hy_eq, hz_eq t ht⟩
  · let r : ℝ := Real.sqrt c
    have hr : 0 < r := Real.sqrt_pos.mpr hc_pos
    have hr2 : r ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hp := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-(r * τ)))
          (-r * Real.exp (-(r * s))) (Set.Icc 0 1) s :=
        ((hasDerivAt_mul_const r s).neg.exp.congr_deriv (by dsimp; ring)).hasDerivWithinAt
      exact (hexp.mul (((hy s hs).const_mul r).add (hz s hs))).congr_deriv
        (by simp only [Pi.add_apply]
            linear_combination -(Real.exp (-(r * s)) * y s * hr2))) ht h0
    have hm := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * τ))
          (r * Real.exp (r * s)) (Set.Icc 0 1) s :=
        ((hasDerivAt_mul_const r s).exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (hexp.mul (((hy s hs).const_mul r).sub (hz s hs))).congr_deriv
        (by simp only [Pi.sub_apply]
            linear_combination Real.exp (r * s) * y s * hr2)) ht h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mul_zero, neg_zero, Real.exp_zero,
      hy0, hz0, add_zero, sub_zero] at hp hm
    have hp0 : r * y t + z t = 0 :=
      mul_left_cancel₀ (Real.exp_pos (-(r * t))).ne' (by simpa [mul_zero] using hp)
    have hm0 : r * y t - z t = 0 :=
      mul_left_cancel₀ (Real.exp_pos (r * t)).ne' (by simpa [mul_zero] using hm)
    exact ⟨mul_left_cancel₀ hr.ne' (by linarith), by linarith⟩

/-- Uniqueness of weak solutions to `\eqref{reguHelm}` for all `k, γ : ℝ` and `u₀^ε : H¹(0, 1)`.
-/
theorem weakSolution_unique {k γ : ℝ} {u0ε : H1Unit}
    {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsWeakSolution k γ u0ε u₁ ux₁ uxx₁)
    (h2 : IsWeakSolution k γ u0ε u₂ ux₂ uxx₂) :
    u₁ = u₂ ∧ ux₁ = ux₂ ∧ uxx₁ = uxx₂ := by
  have hsub := isWeakSolution_sub h1 h2
  have hzeroL2 : ∀ g : UnitIntervalL2,
      (∀ j : ℕ, ⟪g, dirichletSineL2 j⟫ = 0) → g = 0 :=
    fun g hg ↦ dirichletSineBasis.repr.injective <| lp.ext <| funext fun j ↦ by
      rw [dirichletSineBasis_repr_apply, real_inner_comm, hg j, map_zero]
      rfl
  have hcoeff : ∀ (j : ℕ) (x : Set.Icc (0 : ℝ) 1),
      ⟪h01ValL ((u₁ - u₂) x), dirichletSineL2 j⟫ = 0 ∧
      ⟪(ux₁ - ux₂) x, dirichletSineL2 j⟫ = 0 := by
    intro j x
    rcases weakSolution_fourier_ode hsub j with ⟨hy, hz⟩
    have hy0 : ⟪h01ValL ((u₁ - u₂) (proj01 0)), dirichletSineL2 j⟫ = 0 := by
      rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), h01ValL_apply, ← h01InclL_apply,
        ← h1ValL_apply, hsub.init_val, map_zero, inner_zero_left]
    have hz0 : ⟪(ux₁ - ux₂) (proj01 0), dirichletSineL2 j⟫ = 0 := by
      rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), hsub.init_deriv, inner_zero_left]
    have hres := linear_ode_zero_of_init_zero hy hz hy0 hz0 x.2
    rwa [proj01_of_mem x.2] at hres
  have hu_eq : u₁ = u₂ := ContinuousMap.ext fun x ↦ sub_eq_zero.mp <| h01ValL_injective <| by
    rw [← ContinuousMap.sub_apply, map_zero]
    exact hzeroL2 _ fun j ↦ (hcoeff j x).1
  have hux_eq : ux₁ = ux₂ := ContinuousMap.ext fun x ↦ sub_eq_zero.mp <| by
    rw [← ContinuousMap.sub_apply]
    exact hzeroL2 _ fun j ↦ (hcoeff j x).2
  have huxx_eq : uxx₁ = uxx₂ := sub_eq_zero.mp <| by
    have hw := hsub.hasWeakDeriv_ux
    have hfun : (fun t ↦ l2ToH1Dual ((ux₁ - ux₂) (proj01 t))) = (0 : ℝ → H1UnitDual) := by
      ext t
      rw [hux_eq, sub_self, ContinuousMap.zero_apply, map_zero, Pi.zero_apply]
    rw [hfun] at hw
    have hae := hw.ae_eq (TauCeti.hasWeakLineDerivOn_zero (μ := MeasureTheory.volume)
      (Ω := unitIntervalOpen) (F := H1UnitDual) (v := (1 : ℝ)))
    exact Lp.ext (hae.trans (Lp.coeFn_zero H1UnitDual 2 _).symm)
  exact ⟨hu_eq, hux_eq, huxx_eq⟩

/-! ### Explicit `A₃` Single-Mode Weak Solution -/

/-- Explicit oscillating-in-`y`, exponentially growing-in-`x` weak solution component
`u^ε(x) = c cosh(√(-λ_{j,k}) x) φ_j` in `H¹₀(0, 1)`. -/
def singleModeA3WeakU (k : ℝ) (j : ℕ) (c : ℝ) : C(Set.Icc (0 : ℝ) 1, H01Unit) :=
  ⟨fun x ↦ (c * Real.cosh (Real.sqrt (-eigenFreq k j) * x.1)) • dirichletSineH01 j, by fun_prop⟩

/-- Pointwise evaluation of `singleModeA3WeakU`. -/
@[simp]
theorem singleModeA3WeakU_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA3WeakU k j c x =
      (c * Real.cosh (Real.sqrt (-eigenFreq k j) * x.1)) • dirichletSineH01 j := by
  rw [singleModeA3WeakU]; rfl

/-- Explicit `x`-derivative component `u^ε_x(x) = c √(-λ_{j,k}) sinh(√(-λ_{j,k}) x) φ_j` in
`L²(0, 1)` for `singleModeA3WeakU`. -/
def singleModeA3WeakUx (k : ℝ) (j : ℕ) (c : ℝ) :
    C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ (c * Real.sqrt (-eigenFreq k j) *
      Real.sinh (Real.sqrt (-eigenFreq k j) * x.1)) • dirichletSineL2 j,
    by fun_prop⟩

/-- Pointwise evaluation of `singleModeA3WeakUx`. -/
@[simp]
theorem singleModeA3WeakUx_apply (k : ℝ) (j : ℕ) (c : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    singleModeA3WeakUx k j c x =
      (c * Real.sqrt (-eigenFreq k j) * Real.sinh (Real.sqrt (-eigenFreq k j) * x.1)) •
        dirichletSineL2 j := by
  rw [singleModeA3WeakUx]; rfl

private lemma memLp_unitIntervalDual {f : ℝ → H1UnitDual}
    (hf : Continuous f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hIcc : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private def singleModeA3WeakUxxFun (k : ℝ) (j : ℕ) (c : ℝ) (x : ℝ) : H1UnitDual :=
  l2ToH1Dual
    ((c * (-eigenFreq k j) * Real.cosh (Real.sqrt (-eigenFreq k j) * x)) •
      dirichletSineL2 j)

private lemma continuous_singleModeA3WeakUxxFun (k : ℝ) (j : ℕ) (c : ℝ) :
    Continuous (singleModeA3WeakUxxFun k j c) := by
  unfold singleModeA3WeakUxxFun
  fun_prop

/-- Explicit weak second derivative `u^ε_{xx}` in `L²(0, 1; (H¹(0, 1))')` for the `A₃`
single-mode weak solution. -/
def singleModeA3WeakUxx (k : ℝ) (j : ℕ) (c : ℝ) :
    Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_unitIntervalDual (continuous_singleModeA3WeakUxxFun k j c)).toLp
    (singleModeA3WeakUxxFun k j c)

/-- For any `j ∈ setA3 k`, `c : ℝ`, and ALL `γ : ℝ`, `(singleModeA3WeakU k j c,
singleModeA3WeakUx k j c, singleModeA3WeakUxx k j c)` is a weak solution to `\eqref{reguHelm}`
with initial datum `c • h01InclL (dirichletSineH01 j)`. -/
theorem isWeakSolution_singleMode_A3 {k γ : ℝ} {j : ℕ} (hj : j ∈ setA3 k) (c : ℝ) :
    IsWeakSolution k γ (c • h01InclL (dirichletSineH01 j))
      (singleModeA3WeakU k j c) (singleModeA3WeakUx k j c) (singleModeA3WeakUxx k j c) := by
  let r : ℝ := Real.sqrt (-eigenFreq k j)
  have hr2 : r ^ 2 = -eigenFreq k j := Real.sq_sqrt (neg_pos.mpr ((mem_setA3_iff k j).mp hj)).le
  let a : ℝ → ℝ := fun t ↦ c * Real.cosh (r * t)
  let b : ℝ → ℝ := fun t ↦ c * r * Real.sinh (r * t)
  let b' : ℝ → ℝ := fun t ↦ c * (-eigenFreq k j) * Real.cosh (r * t)
  have ha : ∀ t : ℝ, HasDerivAt a (b t) t := fun t ↦
    ((hasDerivAt_mul_const r t).cosh.const_mul c).congr_deriv (by dsimp only [b]; ring)
  have hb : ∀ t : ℝ, HasDerivAt b (b' t) t := fun t ↦
    ((hasDerivAt_mul_const r t).sinh.const_mul (c * r)).congr_deriv
      (by dsimp only [b']; linear_combination c * Real.cosh (r * t) * hr2)
  have hmemLp := memLp_unitIntervalDual (continuous_singleModeA3WeakUxxFun k j c)
  refine
    { hasDeriv_u := fun x hx ↦ ?_
      hasWeakDeriv_ux := ?_
      weak_eq := fun ψ ↦ ?_
      init_val := by simp [map_smul]
      init_deriv := by simp }
  · have hu_eq : (fun t ↦ h01ValL (singleModeA3WeakU k j c (proj01 t))) =
        fun t ↦ a (proj01 t).1 • dirichletSineL2 j :=
      funext fun t ↦ by
        simp only [singleModeA3WeakU_apply, map_smul, h01ValL_dirichletSineH01, a, r]
    rw [hu_eq, singleModeA3WeakUx_apply, proj01_val_of_mem hx]
    exact ((ha x).smul_const (dirichletSineL2 j)).hasDerivWithinAt.congr
      (fun _ ht ↦ congrArg (· • dirichletSineL2 j)
        (congrArg a (proj01_val_of_mem ht)))
      (congrArg (· • dirichletSineL2 j) (congrArg a (proj01_val_of_mem hx)))
  · let F : ℝ → H1UnitDual := fun t ↦ b t • l2ToH1Dual (dirichletSineL2 j)
    let F' : ℝ → H1UnitDual := singleModeA3WeakUxxFun k j c
    have hF_cont : Continuous F := by dsimp only [F, b]; fun_prop
    have hF_der : ∀ x ∈ (unitIntervalOpen : Set ℝ), HasLineDerivAt ℝ F (F' x) x 1 := fun x _ ↦ by
      have hder : HasDerivAt F (F' x) x := by
        convert (hb x).smul_const (l2ToH1Dual (dirichletSineL2 j)) using 1
        dsimp only [F', singleModeA3WeakUxxFun, b']
        rw [map_smul]
      simpa using hder.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hw := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hF_cont.locallyIntegrable (μ := MeasureTheory.volume)).locallyIntegrableOn
        (unitIntervalOpen : Set ℝ))
      (((continuous_singleModeA3WeakUxxFun k j c).locallyIntegrable
        (μ := MeasureTheory.volume)).locallyIntegrableOn (unitIntervalOpen : Set ℝ))
      hF_der
    have hae_u : F =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun t ↦ l2ToH1Dual (singleModeA3WeakUx k j c (proj01 t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [singleModeA3WeakUx_apply, map_smul, proj01_val_of_mem (Ioo_subset_Icc_self ht)]
    exact (hw.congr_ae hae_u).congr_ae_deriv hmemLp.coeFn_toLp.symm
  · filter_upwards [hmemLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hI
    have hx' : (singleModeA3WeakUxx k j c : ℝ → H1UnitDual) x = singleModeA3WeakUxxFun k j c x :=
      hx
    rw [hx', singleModeA3WeakUxxFun, map_smul, smul_apply, smul_eq_mul, l2ToH1Dual_apply,
      h1ValL_apply, h01InclL_apply, ← h01ValL_apply, singleModeA3WeakU_apply,
      proj01_val_of_mem (Ioo_subset_Icc_self hI), map_smul, map_smul, map_smul,
      h01ValL_dirichletSineH01, h01GradL_dirichletSineH01, operatorP_dirichletSineL2]
    have hnot : ¬ (0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2) :=
      fun h ↦ absurd ((mem_setA3_iff k j).mp hj) (not_lt_of_ge h.1)
    simp only [hnot, ↓reduceIte, zero_smul, smul_zero, inner_zero_left, add_zero,
      inner_smul_left, conj_trivial]
    rw [real_inner_comm (h01GradL ψ) (dirichletCosineL2 j), inner_h01Grad_dirichletCosineL2,
      real_inner_comm (dirichletSineL2 j) (h01ValL ψ)]
    have hsq : Real.sqrt (dirichletEigenvalue j) *
        Real.sqrt (dirichletEigenvalue j) = dirichletEigenvalue j :=
      Real.mul_self_sqrt (dirichletEigenvalue_pos j).le
    rw [← mul_assoc (Real.sqrt (dirichletEigenvalue j)), hsq, eigenFreq_def]
    ring

end Papers.arxiv_2206_11323
