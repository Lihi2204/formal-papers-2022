/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.TimeDomainEnvelope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Non-Vacuous Forward State-Curve Envelope Witness

This module instantiates the Appendix A saddle-point envelope theorem
`hasDerivAt_timeDomainDataMisfit_sigmaEntry` from
`Papers.arxiv_2211_16665.TimeDomainEnvelope` on an explicit 3D space-frequency-time curve of
Maxwell forward states with nonzero $(1, 0)$ conductivity sensitivity $\frac{\pi e^{-\pi}}{2} > 0$:

* `exists_nontrivial_timeDomainDataMisfit_witness`.

## Main declarations

* `exists_nontrivial_timeDomainDataMisfit_witness`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* Non-vacuity instantiation of Appendix A envelope chain rule `\label{eq:chainrule}`
  (lines 672–679): `exists_nontrivial_timeDomainDataMisfit_witness`.
-/

public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Private Helpers -/

section Helpers

private lemma fictitiousWaveDTFT_real_add_smul_wit {T_max ω₀ ω_k : ℝ} (hT : 0 ≤ T_max)
    {u v : ℝ → Vec3R} (hu : ContinuousOn u (Set.Icc (0 : ℝ) T_max))
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) T_max)) (τ : ℝ) :
    fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (u t + τ • v t)) =
      fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (u t)) +
        (τ : ℂ) • fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (v t)) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hreal_cont : Continuous realToComplexVec :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hint1 : IntervalIntegrable (fun t ↦ w t • realToComplexVec (u t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hw_cont.continuousOn.smul (hreal_cont.comp_continuousOn hu)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable (fun t ↦ w t • realToComplexVec (v t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hw_cont.continuousOn.smul (hreal_cont.comp_continuousOn hv)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hint2s : IntervalIntegrable
      (fun t ↦ (τ : ℂ) • (w t • realToComplexVec (v t))) volume 0 T_max :=
    hint2.smul (τ : ℂ)
  have hpt : (fun t ↦ w t • realToComplexVec (u t + τ • v t)) =
      fun t ↦ w t • realToComplexVec (u t) + (τ : ℂ) • (w t • realToComplexVec (v t)) := by
    ext t i; simp [Complex.real_smul]; ring
  rw [fictitiousWaveDTFT_def, fictitiousWaveDTFT_def, fictitiousWaveDTFT_def, hpt,
    intervalIntegral.integral_add hint1 hint2s, intervalIntegral.integral_smul]

private lemma deriv_vec_t_zero_wit (t : ℝ) :
    deriv (fun s : ℝ ↦ (![s, 0, 0] : Vec3R)) t = ![1, 0, 0] := by
  have heq : (fun s : ℝ ↦ (![s, 0, 0] : Vec3R)) = fun s : ℝ ↦ s • (![1, 0, 0] : Vec3R) := by
    ext s i; fin_cases i <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (![1, 0, 0] : Vec3R)).deriv

end Helpers

/-! ### Non-Vacuous State-Curve Witness -/

section EnvelopeWitness

/-- **Non-vacuous state-curve envelope witness for Appendix A**: on $X = [0, 1]^3$,
$T_{\max} = \pi$, $\omega_0 = \omega_1 = 1$, $\sigma(\tau) = I_3 + \tau\,e_1 e_0^{\mathrm{T}}$,
$\mu = I_3$, the affine family of forward electric fields $E'(\tau, \mathbf{x}, t) =
(t, -\tau t, 0)$ (with $H' = 0$) solves the perturbed 3D Maxwell PDEs and DTFT equations for
every $\tau \in \mathbb{R}$ with $E'(\tau, \mathbf{x}, 0) = 0$; paired with the nonzero adjoint
field $\underline{E}'(\mathbf{x}, t) = (0, e^{-t}(\sin t - \cos t) - e^{-\pi}, 0)$ (with
$\underline{H}' = 0$, $\underline{E}'(T_{\max}) = 0$), the pure data misfit $\phi(E(\tau), H(\tau))$
is differentiable at $\tau = 0$ with positive $(1, 0)$ conductivity sensitivity
$\frac{\pi e^{-\pi}}{2} > 0$. -/
theorem exists_nontrivial_timeDomainDataMisfit_witness :
    let a : Vec3R := 0
    let b : Vec3R := 1
    let T_max : ℝ := Real.pi
    let ω₀ : ℝ := 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Vec3R → Mat3R := fun _ ↦ 1
    let μ : Vec3R → Mat3R := fun _ ↦ 1
    let w : Vec3R → ℝ := fun _ ↦ 1
    let χ : Unit → Vec3R → ℝ := fun _ _ ↦ 1
    let W₁ : Fin 1 → Unit → Mat3C := fun _ _ ↦ 1
    let W₂ : Fin 1 → Unit → Mat3C := fun _ _ ↦ 1
    let E' : ℝ → Unit → Vec3R → ℝ → Vec3R := fun τ _ _ t ↦ ![t, -τ * t, 0]
    let H' : ℝ → Unit → Vec3R → ℝ → Vec3R := fun _ _ _ _ ↦ 0
    let J' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ ![-(1 / 2 : ℝ), 0, 0]
    let M' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ 0
    let E : ℝ → Unit → Fin 1 → Vec3R → Vec3C := fun τ s k x ↦
      fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' τ s x t))
    let H : ℝ → Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ _ ↦ 0
    let E_obs : Unit → Fin 1 → Unit → Vec3C := fun s k r ↦
      spatialSensorOp a b χ (E 0 s k) r + ![(0 : ℂ), 1, 0]
    let H_obs : Unit → Fin 1 → Unit → Vec3C := fun _ _ _ ↦ 0
    let φ_adj : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.sin t - Real.cos t) - Real.exp (-Real.pi)
    let E_adj' : Unit → Vec3R → ℝ → Vec3R := fun _ _ t ↦ ![0, φ_adj t, 0]
    let H_adj' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ 0
    -- Non-degeneracy, initial/terminal boundary conditions, perturbed state curve, and sensitivity
    (∃ x ∈ Set.Icc a b, ∃ t ∈ Set.Icc (0 : ℝ) T_max, E' 0 () x t ≠ 0 ∧ E_adj' () x t ≠ 0) ∧
    (∀ τ : ℝ, ∀ s, ∀ x ∈ Set.Icc a b, E' τ s x 0 = 0 ∧ H' τ s x 0 = 0) ∧
    (∀ s, ∀ x ∈ Set.Icc a b, E_adj' s x T_max = 0 ∧ H_adj' s x T_max = 0) ∧
    (∀ τ : ℝ, ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' τ s y t) x + μ x *ᵥ deriv (H' τ s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' τ s y t) x -
        fictitiousPermittivity ω₀ (fun y ↦ σ y + τ • (w y • Matrix.single 1 0 1)) x *ᵥ
          deriv (E' τ s x) t = J' s x t) ∧
    (0 < Real.pi * Real.exp (-Real.pi) / 2 ∧
    HasDerivAt (fun τ : ℝ ↦ timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs (E τ) (H τ))
      (Real.pi * Real.exp (-Real.pi) / 2) 0) := by
  intro a b T_max ω₀ ω σ μ w χ W₁ W₂ E' H' J' M' E H E_obs H_obs
    φ_adj E_adj' H_adj'
  let lambda₁ : Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ ↦ ![(0 : ℂ), 1, 0]
  let lambda₂ : Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ ↦ 0
  let s_nhds : Set ℝ := Set.Ioo (-(1 : ℝ)) 1
  have hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ_adj (2 * Real.exp (-t) * Real.cos t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp)
    have htrig : HasDerivAt (fun s : ℝ ↦ Real.sin s - Real.cos s)
        (Real.cos t + Real.sin t) t := by
      simpa [sub_neg_eq_add] using (Real.hasDerivAt_sin t).fun_sub (Real.hasDerivAt_cos t)
    have hprod := (hexp.mul htrig).sub_const (Real.exp (-Real.pi))
    convert hprod using 1
    ring
  have hE'_eq : ∀ τ s x, E' τ s x = fun t : ℝ ↦ t • (![1, -τ, 0] : Vec3R) := fun τ s x ↦ by
    ext t idx; fin_cases idx <;> simp [E']; ring
  have hE'_deriv_t : ∀ τ s x t, deriv (E' τ s x) t = ![1, -τ, 0] := fun τ s x t ↦ by
    rw [hE'_eq τ s x]
    simpa using ((hasDerivAt_id t).smul_const (![1, -τ, 0] : Vec3R)).deriv
  have hEadj'_eq : ∀ s x, E_adj' s x = fun t : ℝ ↦ φ_adj t • (![0, 1, 0] : Vec3R) :=
    fun s x ↦ by ext t idx; fin_cases idx <;> simp [E_adj']
  have hE'_C1 : ∀ τ : ℝ, ∀ s : Unit, IsBoxTimeC1 a b T_max (E' τ s) := by
    intro τ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun idx ↦ ?_
      fin_cases idx
      · exact continuous_snd.continuousOn
      · exact (continuous_const.mul continuous_snd).continuousOn
      · exact continuousOn_const
    · intro t _ x _; exact differentiableAt_const _
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' τ () y p.2) p.1) = 0 := by
        ext p idx; exact congr_fun (curl3DR_const ![p.2, -τ * p.2, 0] p.1) idx
      rw [hcurl]; exact continuousOn_const
    · intro x _ t _
      rw [hE'_eq τ () x]
      exact differentiableAt_id.smul_const _
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (E' τ () p.1) p.2) = fun _ ↦ ![1, -τ, 0] := by
        ext p; exact congr_fun (hE'_deriv_t τ () p.1 p.2) _
      rw [hder]; exact continuousOn_const
  have hH'_C1 : ∀ τ : ℝ, ∀ s : Unit, IsBoxTimeC1 a b T_max (H' τ s) := by
    intro τ _
    refine ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const _, ?_,
      fun _ _ _ _ ↦ differentiableAt_const _, ?_⟩
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' τ () y p.2) p.1) = 0 := by
        ext p idx; exact congr_fun (curl3DR_const 0 p.1) idx
      rw [hcurl]; exact continuousOn_const
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (H' τ () p.1) p.2) = 0 := by
        ext p; simp [H']
      rw [hder]; exact continuousOn_const
  have hEadj'_C1 : ∀ s : Unit, IsBoxTimeC1 a b T_max (E_adj' s) := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun idx ↦ ?_
      fin_cases idx
      · exact continuousOn_const
      · exact (((Real.continuous_exp.comp continuous_neg).mul
          (Real.continuous_sin.sub Real.continuous_cos)).sub
          continuous_const).comp continuous_snd |>.continuousOn
      · exact continuousOn_const
    · intro t _ x _; exact differentiableAt_const _
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E_adj' () y p.2) p.1) = 0 := by
        ext p idx; exact congr_fun (curl3DR_const ![0, φ_adj p.2, 0] p.1) idx
      rw [hcurl]; exact continuousOn_const
    · intro x _ t _
      rw [hEadj'_eq () x]
      exact (hφ_deriv t).differentiableAt.smul_const _
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (E_adj' () p.1) p.2) =
          fun p ↦ ![0, 2 * Real.exp (-p.2) * Real.cos p.2, 0] := by
        ext p idx
        rw [hEadj'_eq () p.1, ((hφ_deriv p.2).smul_const (![0, 1, 0] : Vec3R)).deriv]
        fin_cases idx <;> simp
      rw [hder]
      refine continuousOn_pi.mpr fun idx ↦ ?_
      fin_cases idx
      · exact continuousOn_const
      · exact ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
          Real.continuous_cos).comp continuous_snd |>.continuousOn
      · exact continuousOn_const
  have hMaxwell : ∀ τ : ℝ, ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' τ s y t) x + μ x *ᵥ deriv (H' τ s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' τ s y t) x -
        fictitiousPermittivity ω₀ (fun y ↦ σ y + τ • (w y • Matrix.single 1 0 1)) x *ᵥ
          deriv (E' τ s x) t = J' s x t := by
    intro τ s x _ t _
    refine ⟨?_, ?_⟩
    · have hder0 : deriv (H' τ s x) t = 0 := by
        change deriv (fun _ : ℝ ↦ (0 : Vec3R)) t = 0; simp
      rw [curl3DR_const, hder0, Matrix.mulVec_zero, add_zero]
    · rw [curl3DR_const, hE'_deriv_t τ s x t]
      ext idx; fin_cases idx <;>
        simp [fictitiousPermittivity_def, σ, w, J', ω₀, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, hMaxwell, ?_⟩
  · refine ⟨1, Set.right_mem_Icc.mpr (fun _ ↦ zero_le_one), Real.pi / 2,
      ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · intro h0
      have h00 := congr_fun h0 0
      simp only [E', Pi.zero_apply, Matrix.cons_val_zero] at h00
      exact Real.pi_ne_zero (by linarith)
    · intro h0
      have h1 := congr_fun h0 1
      dsimp [E_adj', φ_adj] at h1
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, mul_one, sub_eq_zero] at h1
      have hlt : Real.exp (-Real.pi) < Real.exp (-(Real.pi / 2)) :=
        Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
      exact hlt.ne' h1
  · intro τ s x _; simp [E', H']
  · intro s x _
    refine ⟨?_, rfl⟩
    ext idx; fin_cases idx <;> simp [E_adj', φ_adj, T_max, Real.sin_pi, Real.cos_pi]
  · refine ⟨by positivity, ?_⟩
    let δE' : ℝ → Unit → Vec3R → ℝ → Vec3R := fun _ _ _ t ↦ ![0, -t, 0]
    let δH' : ℝ → Unit → Vec3R → ℝ → Vec3R := fun _ _ _ _ ↦ 0
    let δE : ℝ → Unit → Fin 1 → Vec3R → Vec3C := fun _ s k x ↦
      fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (δE' 0 s x t))
    let δH : ℝ → Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ _ ↦ 0
    have hE_lin : ∀ τ : ℝ, ∀ s k x,
        E τ s k x = E 0 s k x + (τ : ℂ) • δE 0 s k x := by
      intro τ s k x
      have hsplit : (fun t ↦ realToComplexVec (E' τ s x t)) =
          fun t ↦ realToComplexVec (E' 0 s x t + τ • δE' 0 s x t) := by
        ext t idx; fin_cases idx <;> simp [E', δE', smul_eq_mul]
      have hc0 : ContinuousOn (E' 0 s x) (Set.Icc (0 : ℝ) T_max) :=
        (hE'_C1 0 s).1.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨Set.left_mem_Icc.mpr (fun _ ↦ zero_le_one), ht⟩
      have hcd : ContinuousOn (δE' 0 s x) (Set.Icc (0 : ℝ) T_max) := by
        refine continuousOn_pi.mpr fun idx ↦ ?_
        fin_cases idx
        · exact continuousOn_const
        · exact continuous_neg.continuousOn
        · exact continuousOn_const
      dsimp [E, δE]
      rw [hsplit]
      exact fictitiousWaveDTFT_real_add_smul_wit (by positivity) hc0 hcd τ
    have hd := hasDerivAt_timeDomainDataMisfit_sigmaEntry a b (fun _ ↦ zero_le_one)
      T_max ω₀ (by positivity) ω σ μ
      continuousOn_const (fun _ _ ↦ Matrix.isSymm_one)
      continuousOn_const (fun _ _ ↦ Matrix.isSymm_one)
      w continuousOn_const 1 0 χ (fun _ ↦ continuousOn_const) W₁ W₂ E_obs H_obs
      J' M' (fun _ ↦ continuousOn_const)
      E H E' H' δE δH δE' δH' lambda₁ lambda₂ E_adj' H_adj'
      s_nhds hs_nhds
      (fun τ _ s k ↦ by
        have hconst : E τ s k = fun _ ↦ E 0 s k 0 + (τ : ℂ) • δE 0 s k 0 :=
          funext fun x ↦ hE_lin τ s k x
        rw [hconst]; exact continuousOn_const)
      (fun _ _ _ _ ↦ continuousOn_const)
      (fun τ _ s ↦ hE'_C1 τ s)
      (fun τ _ s ↦ hH'_C1 τ s)
      (fun τ _ s x _ ↦ by simp [E'])
      (fun τ _ s x _ ↦ by simp [H'])
      (fun _ _ _ _ _ _ ↦ rfl)
      (fun _ _ s k x _ ↦ by
        have hfun : (fun t : ℝ ↦
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)) •
              realToComplexVec (H' 0 s x t)) = fun _ ↦ 0 := by ext t idx; simp [H']
        change (0 : Vec3C) = (mittetMagneticScale (ω k) ω₀)⁻¹ •
          fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' 0 s x t))
        rw [fictitiousWaveDTFT_def, hfun, intervalIntegral.integral_zero, smul_zero])
      (fun τ _ s x hx t ht ↦ hMaxwell τ s x hx t ht)
      (fun s k ↦ by
        change ContinuousOn (fun _ : Vec3R ↦ δE 0 s k 0) (Set.Icc a b)
        exact continuousOn_const)
      (fun s k ↦ ⟨‖δE 0 s k 0‖, fun _ _ _ _ ↦ le_rfl⟩)
      (fun s k x _ τ _ ↦ by
        have hfun : (fun r : ℝ ↦ E r s k x) = fun r : ℝ ↦ E 0 s k x + r • δE 0 s k x := by
          ext r idx; rw [hE_lin r s k x]; simp [Complex.real_smul]
        rw [hfun]
        simpa using (hasDerivAt_const τ (E 0 s k x)).fun_add
          ((hasDerivAt_id τ).smul_const (δE 0 s k x)))
      (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp [δH]⟩)
      (fun s k x _ τ _ ↦ by simpa [H, δH] using hasDerivAt_const τ (0 : Vec3C))
      (fun _ ↦ continuousOn_pi.mpr fun idx ↦ by
        fin_cases idx
        · exact continuousOn_const
        · exact continuous_snd.neg.continuousOn
        · exact continuousOn_const)
      (fun _ ↦ ⟨T_max, fun p hp _ _ ↦ by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro idx
        fin_cases idx <;>
          simp [δE', T_max, Real.pi_pos.le, abs_of_nonneg hp.2.1, hp.2.2]⟩)
      (fun _ p _ τ _ ↦ by
        have hfun : (fun r : ℝ ↦ E' r () p.1 p.2) =
            fun r : ℝ ↦ E' 0 () p.1 p.2 + r • δE' 0 () p.1 p.2 := by
          ext r idx; fin_cases idx <;> simp [E', δE']
        rw [hfun]
        simpa using (hasDerivAt_const τ (E' 0 () p.1 p.2)).fun_add
          ((hasDerivAt_id τ).smul_const (δE' 0 () p.1 p.2)))
      (fun _ ↦ continuousOn_const)
      (fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp [δH']⟩)
      (fun s p _ τ _ ↦ by simpa [H', δH'] using hasDerivAt_const τ (0 : Vec3R))
      (fun _ p _ ↦ by
        simp_rw [hE'_deriv_t]
        refine tendsto_pi_nhds.mpr fun idx ↦ ?_
        fin_cases idx
        · exact tendsto_const_nhds
        · simpa using (continuous_neg.tendsto (0 : ℝ))
        · exact tendsto_const_nhds)
      (fun _ ↦ ⟨1, fun _ _ τ hτ ↦ by
        simp_rw [hE'_deriv_t]
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro idx
        fin_cases idx
        · simp
        · change |(-τ : ℝ)| ≤ 1
          rw [abs_neg]
          exact (abs_lt.mpr hτ).le
        · simp⟩)
      (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ continuousOn_const)
      hEadj'_C1
      (fun s ↦ hH'_C1 0 s)
      (fun s x _ ↦ by
        ext idx; fin_cases idx <;> simp [E_adj', φ_adj, T_max, Real.sin_pi, Real.cos_pi])
      (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ _ _ _ _ _ ↦ by simp [H_adj', crossProduct])
      (fun _ _ _ _ _ idx _ _ _ ↦ by fin_cases idx <;> simp [H', crossProduct])
      (fun s k x _ ↦ by
        refine ⟨?_, ?_⟩
        · rw [electricAdjointResidual_def, spatialSensorOpAdjoint_def]
          ext idx
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
            χ, one_smul, W₁, Matrix.conjTranspose_one, Matrix.one_mulVec, E_obs,
            add_sub_cancel_left, lambda₁]
        · rw [magneticAdjointResidual_def, spatialSensorOpAdjoint_def]
          have hsop0 : spatialSensorOp a b χ (H 0 s k) () = 0 := by
            have hfun : (fun y ↦ χ () y • H 0 s k y) = fun _ ↦ 0 := by ext y idx; simp [H]
            rw [spatialSensorOp_def, hfun, integral_zero]
          ext idx; simp [H_obs, hsop0, W₂, χ, lambda₂])
      (fun s x _ t _ ↦ by
        refine ⟨?_, ?_⟩
        · have hder_eadj : deriv (E_adj' s x) t = ![0, 2 * Real.exp (-t) * Real.cos t, 0] := by
            rw [hEadj'_eq s x, ((hφ_deriv t).smul_const (![0, 1, 0] : Vec3R)).deriv]
            ext idx; fin_cases idx <;> simp
          have hff : Complex.I * fictitiousFrequency (ω 0) ω₀ * (t : ℂ) =
              ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
            simp only [fictitiousFrequency_def, ω, ω₀, mul_one, Real.sqrt_one, Complex.ofReal_one]
            calc Complex.I * (1 + Complex.I) * (t : ℂ)
                = (Complex.I + Complex.I * Complex.I) * (t : ℂ) := by ring
              _ = (Complex.I - 1) * (t : ℂ) := by rw [Complex.I_mul_I]; ring
              _ = ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have hexp_re : Complex.re (Complex.exp (Complex.I * fictitiousFrequency 1 1 * (t : ℂ))) =
              Real.exp (-t) * Real.cos t := by
            have hff1 : Complex.I * fictitiousFrequency 1 1 * (t : ℂ) =
                ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
              simpa [ω, ω₀] using hff
            rw [hff1, Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.mul_re,
              ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
          rw [curl3DR_const, hder_eadj, zero_add]
          ext idx
          fin_cases idx
          · simp [fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, lambda₁]
          · rw [Fin.sum_univ_one]
            simp only [fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, lambda₁,
              Fin.isValue]
            norm_num
            rw [hexp_re]
            ring
          · simp [fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, lambda₁]
        · have hder0 : deriv (H_adj' s x) t = 0 := by
            change deriv (fun _ : ℝ ↦ (0 : Vec3R)) t = 0; simp
          rw [hder0, Matrix.mulVec_zero, neg_zero, zero_add, curl3DR_const]
          ext idx; simp [lambda₂])
    have hvol_x : (volume (Set.Icc a b)).toReal = 1 := by
      rw [Real.volume_Icc_pi]; simp [a, b]
    have hanti : ∫ t in (0 : ℝ)..Real.pi, φ_adj t = -Real.pi * Real.exp (-Real.pi) := by
      let F : ℝ → ℝ := fun t ↦ -Real.exp (-t) * Real.sin t - t * Real.exp (-Real.pi)
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (φ_adj t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg.exp).fun_neg
        have h3 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-Real.pi)) (Real.exp (-Real.pi)) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.exp (-Real.pi))
        have h2 := (h1.fun_mul (Real.hasDerivAt_sin t)).fun_sub h3
        convert h2 using 1
        dsimp [φ_adj]
        ring
      have hint_φ : IntervalIntegrable φ_adj volume 0 Real.pi := by
        have hc : Continuous φ_adj :=
          ((Real.continuous_exp.comp continuous_neg).mul
            (Real.continuous_sin.sub Real.continuous_cos)).sub continuous_const
        exact hc.intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_φ]
      dsimp [F]
      simp [Real.sin_pi]
    have hval :
        (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          w p.1 * (E_adj' s p.1 p.2 1 * deriv (E' 0 s p.1) p.2 0)) =
        Real.pi * Real.exp (-Real.pi) / 2 := by
      have hfun : (fun p : Vec3R × ℝ ↦
            w p.1 * (E_adj' () p.1 p.2 1 * deriv (E' 0 () p.1) p.2 0)) =
          fun p ↦ φ_adj p.2 := by
        ext p; rw [hE'_deriv_t 0 () p.1 p.2]; simp [E_adj', w]
      have hint_prod : IntegrableOn (fun p : Vec3R × ℝ ↦ φ_adj p.2)
          (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have hc : Continuous (fun p : Vec3R × ℝ ↦ φ_adj p.2) :=
          (((Real.continuous_exp.comp continuous_neg).mul
            (Real.continuous_sin.sub Real.continuous_cos)).sub continuous_const).comp
            continuous_snd
        exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint_eq : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, φ_adj p.2) =
          -Real.pi * Real.exp (-Real.pi) := by
        rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
        have hconst_int : ∀ x : Vec3R,
            (∫ t in Set.Icc (0 : ℝ) T_max, φ_adj t) = -Real.pi * Real.exp (-Real.pi) := by
          intro _
          rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ T_max)]
          exact hanti
        have hprod_eq : (∫ x in Set.Icc a b, ∫ t in Set.Icc (0 : ℝ) T_max, φ_adj t) =
            ∫ x in Set.Icc a b, (-Real.pi * Real.exp (-Real.pi)) :=
          setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hconst_int x
        rw [hprod_eq, setIntegral_const, smul_eq_mul, Measure.real_def, hvol_x, one_mul]
      rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hfun, hint_eq]
      dsimp [ω₀]
      ring
    rwa [hval] at hd

end EnvelopeWitness

end Papers.arxiv_2211_16665
