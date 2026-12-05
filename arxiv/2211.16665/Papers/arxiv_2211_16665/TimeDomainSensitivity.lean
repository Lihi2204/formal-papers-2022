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

public import Papers.arxiv_2211_16665.TimeDomainAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Appendix A Time-Domain Adjoint Maxwell Equations

This module formalizes the real time-domain field variations of Appendix A (`\label{sec:appendix}`,
lines 648–670 of `CSEM_inversion.tex`) of Pengliang Yang's *3D
fictitious wave domain CSEM inversion by adjoint source estimation* (`arXiv:2211.16665`) on a
bounded 3D box $X = [a, b] \subset \mathbb{R}^3$ and fictitious time interval $[0, T_{\max}]$:

* Real time-domain field variations (`\label{eq:appadj1}`, `\label{eq:appadj2}`, lines 648–670)
  under space-time integration by parts with homogeneous spatial boundary conditions, zero initial
  forward conditions ($E'(0) = H'(0) = 0$), and zero terminal adjoint conditions
  ($\underline{E}'(T_{\max}) = \underline{H}'(T_{\max}) = 0$):
  `hasDerivAt_timeDomainLagrangian_E'`, `hasDerivAt_timeDomainLagrangian_E'_iff`,
  `hasDerivAt_timeDomainLagrangian_H'`, `hasDerivAt_timeDomainLagrangian_H'_iff`.

The saddle-point permittivity and conductivity chain-rule sensitivities (`\label{eq:chainrule}`,
lines 672–679) are formalized in `Papers.arxiv_2211_16665.TimeDomainChainRule`.

## Main declarations

* `hasDerivAt_timeDomainLagrangian_E'`, `hasDerivAt_timeDomainLagrangian_E'_iff`,
  `hasDerivAt_timeDomainLagrangian_H'`, `hasDerivAt_timeDomainLagrangian_H'_iff`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* `\label{eq:appadj1}` & `\label{eq:appadj2}` (lines 648–670):
  `hasDerivAt_timeDomainLagrangian_E'`, `hasDerivAt_timeDomainLagrangian_E'_iff`,
  `hasDerivAt_timeDomainLagrangian_H'`, `hasDerivAt_timeDomainLagrangian_H'_iff`.
-/

public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Private Space-Time Integration-by-Parts and DTFT Helpers -/

section SpaceTimeHelpers

private lemma hasDerivAt_affine_zero_st (c m : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c + τ * m) m 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ * m) m 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const m
  convert (hasDerivAt_const (0 : ℝ) c).fun_add h1 using 1
  simp

private lemma sum_update_single_st {α : Type*} [Fintype α]
    (a₀ : α) (f g : α → ℝ) (h : ∀ a, a ≠ a₀ → f a = g a) :
    (∑ a : α, f a) - (∑ a : α, g a) = f a₀ - g a₀ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a₀]
  · intro a _ ha; rw [h a ha, sub_self]
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

private lemma real_smul_vec3C_st (c : ℝ) (v : Vec3C) : c • v = (c : ℂ) • v := by
  ext i; simp [Complex.real_smul]

private lemma hermitianDot_neg_right_st (u v : Vec3C) :
    hermitianDot u (-v) = -hermitianDot u v := by
  simp [hermitianDot_def, mul_neg, Finset.sum_neg_distrib]

private lemma continuousOn_finset_sum_st {X β ι : Type*} [TopologicalSpace X]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → X → β}
    {K : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s' ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.fun_add h2 using 1
    ext x
    rw [Finset.sum_insert ha]

private lemma continuousOn_dotProductR_st {X : Type*} [TopologicalSpace X] {u v : X → Vec3R}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  simp only [dotProduct]
  exact continuousOn_finset_sum_st Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)

private lemma continuousOn_hermitianDot_st {X : Type*} [TopologicalSpace X] {u v : X → Vec3C}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ hermitianDot (u x) (v x)) s := by
  simp only [hermitianDot_def]
  refine continuousOn_finset_sum_st Finset.univ fun i _ ↦ ?_
  have hui : ContinuousOn (fun x ↦ u x i) s := (continuous_apply i).comp_continuousOn hu
  have hvi : ContinuousOn (fun x ↦ v x i) s := (continuous_apply i).comp_continuousOn hv
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hui).mul hvi

private lemma continuousOn_mat3R_mulVec_st {X : Type*} [TopologicalSpace X]
    {A : X → Mat3R} {u : X → Vec3R} {s : Set X}
    (hA : ContinuousOn A s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x ↦ A x *ᵥ u x) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finset_sum_st Finset.univ fun j _ ↦
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)).mul
      ((continuous_apply j).comp_continuousOn hu)

private lemma continuousOn_re_star_exp_st {a b : Vec3R} (T_max ω₀ ω_k : ℝ)
    {lam : Vec3R → Vec3C} (hlam : ContinuousOn lam (Set.Icc a b)) (α : ℂ) :
    ContinuousOn (fun p : Vec3R × ℝ ↦ fun i : Fin 3 ↦
      Complex.re (star (lam p.1 i) *
        (α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (p.2 : ℂ)))))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hli : ContinuousOn (fun p : Vec3R × ℝ ↦ lam p.1 i) K :=
    (continuous_apply i).comp_continuousOn
      (hlam.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
  have hwi : ContinuousOn (fun p : Vec3R × ℝ ↦
      α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (p.2 : ℂ))) K :=
    continuousOn_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).comp_continuousOn
      continuous_snd.continuousOn)
  exact Complex.continuous_re.comp_continuousOn
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hli).mul hwi)

private lemma continuousOn_fictitiousWaveDTFT_st {a b : Vec3R} {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max)
    {u : Vec3R → ℝ → Vec3R}
    (hu : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    ContinuousOn (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ realToComplexVec (u x t)))
      (Set.Icc a b) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hreal_cont : Continuous realToComplexVec :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hF_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ w p.2 • realToComplexVec (u p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (hw_cont.comp continuous_snd).continuousOn.smul (hreal_cont.comp_continuousOn hu)
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF_cont
  have heq : (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ realToComplexVec (u x t))) =
      fun x ↦ ∫ t in Set.Icc (0 : ℝ) T_max, w t • realToComplexVec (u x t) := by
    ext x
    rw [fictitiousWaveDTFT_def, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [heq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx, ht⟩).aestronglyMeasurable measurableSet_Icc
  · intro x hx
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC (x, t) ⟨hx, ht⟩
  · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩

private lemma fictitiousWaveDTFT_real_add_smul {T_max ω₀ ω_k : ℝ} (hT : 0 ≤ T_max)
    {u v : ℝ → Vec3R}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) T_max))
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) T_max)) (τ : ℝ) :
    fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (u t + τ • v t)) =
      fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (u t)) +
        (τ : ℂ) • fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (v t)) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hreal_cont : Continuous realToComplexVec :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hint1 : IntervalIntegrable
      (fun t ↦ w t • realToComplexVec (u t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hw_cont.continuousOn.smul (hreal_cont.comp_continuousOn hu)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable
      (fun t ↦ w t • realToComplexVec (v t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hw_cont.continuousOn.smul (hreal_cont.comp_continuousOn hv)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hint2_smul : IntervalIntegrable
      (fun t ↦ (τ : ℂ) • (w t • realToComplexVec (v t))) volume 0 T_max :=
    hint2.smul (τ : ℂ)
  have hpt : (fun t ↦ w t • realToComplexVec (u t + τ • v t)) =
      fun t ↦ w t • realToComplexVec (u t) + (τ : ℂ) • (w t • realToComplexVec (v t)) := by
    ext t i
    simp [Complex.real_smul]
    ring
  rw [fictitiousWaveDTFT_def, fictitiousWaveDTFT_def, fictitiousWaveDTFT_def, hpt,
    intervalIntegral.integral_add hint1 hint2_smul, intervalIntegral.integral_smul]

private lemma re_hermitianDot_exp_realToComplexVec_st (z : Vec3C) (c : ℂ) (v : Vec3R) :
    Complex.re (hermitianDot z (c • realToComplexVec v)) =
      (fun i : Fin 3 ↦ Complex.re (star (z i) * c)) ⬝ᵥ v := by
  simp only [hermitianDot_def, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply,
    dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc]
  simp [mul_comm]

/-- Space-time kernel representation for the real inner product against a continuous
fictitious-wave DTFT over $[a, b] \times [0, T_{\max}]$. -/
theorem re_integral_box_hermitianDot_fictitiousWaveDTFT {a b : Vec3R} {T_max : ℝ}
    (ω₀ ω_k : ℝ) (hT : 0 ≤ T_max) {z : Vec3R → Vec3C} (hz : ContinuousOn z (Set.Icc a b))
    (α : ℂ) {δ : Vec3R → ℝ → Vec3R}
    (hδ : ContinuousOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    Complex.re (∫ x in Set.Icc a b,
      hermitianDot (z x) (α • fictitiousWaveDTFT T_max ω₀ ω_k
        (fun t ↦ realToComplexVec (δ x t)))) =
      ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        (fun i : Fin 3 ↦ Complex.re (star (z p.1 i) *
          (α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (p.2 : ℂ))))) ⬝ᵥ
            δ p.1 p.2 := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hreal_cont : Continuous realToComplexVec :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hF_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ w p.2 • realToComplexVec (δ p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (hw_cont.comp continuous_snd).continuousOn.smul (hreal_cont.comp_continuousOn hδ)
  have hinner : ∀ x ∈ Set.Icc a b,
      Complex.re (hermitianDot (z x)
        (α • fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (δ x t)))) =
      ∫ t in Set.Icc (0 : ℝ) T_max,
        (fun i : Fin 3 ↦ Complex.re (star (z x i) *
          (α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (t : ℂ))))) ⬝ᵥ
            δ x t := by
    intro x hx
    have hint_t : IntegrableOn (fun t ↦ w t • realToComplexVec (δ x t)) (Set.Icc (0 : ℝ) T_max) :=
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx, ht⟩).integrableOn_Icc
    let L : Vec3C →L[ℝ] ℂ :=
      { toFun := fun v ↦ hermitianDot (z x) (α • v)
        map_add' := fun v₁ v₂ ↦ by rw [smul_add, hermitianDot_add_right]
        map_smul' := fun c v ↦ by
          dsimp
          rw [real_smul_vec3C_st, smul_comm, hermitianDot_smul_right]
        cont := by
          change Continuous fun v : Vec3C ↦ ∑ i : Fin 3, star (z x i) * (α * v i)
          simp only [Fin.sum_univ_three]
          exact ((continuous_const.mul (continuous_const.mul (continuous_apply 0))).add
            (continuous_const.mul (continuous_const.mul (continuous_apply 1)))).add
            (continuous_const.mul (continuous_const.mul (continuous_apply 2))) }
    have hcomm1 := L.integral_comp_comm hint_t
    dsimp [L] at hcomm1
    have hint_t2 : IntegrableOn
        (fun t ↦ hermitianDot (z x) (α • (w t • realToComplexVec (δ x t))))
        (Set.Icc (0 : ℝ) T_max) :=
      L.integrable_comp hint_t
    have hcomm2 := Complex.reCLM.integral_comp_comm hint_t2
    dsimp at hcomm2
    rw [fictitiousWaveDTFT_def, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc, ← hcomm1, ← hcomm2]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [← mul_smul, re_hermitianDot_exp_realToComplexVec_st]
  have hint_z : IntegrableOn
      (fun x ↦ hermitianDot (z x)
        (α • fictitiousWaveDTFT T_max ω₀ ω_k (fun t ↦ realToComplexVec (δ x t))))
      (Set.Icc a b) :=
    (continuousOn_hermitianDot_st hz
      ((continuousOn_const (c := α)).smul
        (continuousOn_fictitiousWaveDTFT_st hT hδ))).integrableOn_Icc
  have hcomm_out := Complex.reCLM.integral_comp_comm hint_z
  dsimp at hcomm_out
  rw [← hcomm_out, setIntegral_congr_fun measurableSet_Icc hinner]
  let g : Vec3R × ℝ → ℝ := fun p ↦
    (fun i : Fin 3 ↦ Complex.re (star (z p.1 i) *
      (α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (p.2 : ℂ))))) ⬝ᵥ
        δ p.1 p.2
  have hg_cont : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) := by
    refine continuousOn_dotProductR_st ?_ hδ
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hzi : ContinuousOn (fun p : Vec3R × ℝ ↦ z p.1 i)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
      (continuous_apply i).comp_continuousOn (hz.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    have hw2 : ContinuousOn (fun p : Vec3R × ℝ ↦
        α * Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (p.2 : ℂ)))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
      continuousOn_const.mul (hw_cont.comp continuous_snd).continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hzi).mul hw2)
  have hg_int : IntegrableOn g (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact (MeasureTheory.setIntegral_prod g hg_int).symm

private lemma dtft_perturb_sum_diff_st {N_ω : ℕ} {a b : Vec3R} (T_max ω₀ : ℝ)
    (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ) (α : Fin N_ω → ℂ)
    (F_freq lam : Fin N_ω → Vec3R → Vec3C) (F_time δ : Vec3R → ℝ → Vec3R)
    (hF_freq : ∀ k, ContinuousOn (F_freq k) (Set.Icc a b))
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc a b))
    (hF_time : ContinuousOn (fun p : Vec3R × ℝ ↦ F_time p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hδ : ContinuousOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (τ : ℝ) :
    (∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
      hermitianDot (lam k x)
        (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (F_time x t + τ • δ x t))))) -
    (∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
      hermitianDot (lam k x)
        (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (F_time x t))))) =
    -τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
        (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
          δ p.1 p.2 := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hdtft_k : ∀ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lam k x)
          (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (F_time x t + τ • δ x t)))) -
      Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lam k x)
          (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (F_time x t)))) =
      -τ * ∫ p in K, (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
        (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
          δ p.1 p.2 := by
    intro k
    have hlin : ∀ x ∈ Set.Icc a b,
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (F_time x t + τ • δ x t)) =
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (F_time x t)) +
          (τ : ℂ) • fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (δ x t)) :=
      fun x hx ↦ fictitiousWaveDTFT_real_add_smul hT
        (hF_time.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩)
        (hδ.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩) τ
    have hres1_cont : ContinuousOn
        (fun x ↦ F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (F_time x t))) (Set.Icc a b) :=
      (hF_freq k).sub ((continuousOn_const (c := α k)).smul
        (continuousOn_fictitiousWaveDTFT_st hT hF_time))
    have hint1 : IntegrableOn
        (fun x ↦ hermitianDot (lam k x)
          (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (F_time x t)))) (Set.Icc a b) :=
      (continuousOn_hermitianDot_st (hlam k) hres1_cont).integrableOn_Icc
    have hint2 : IntegrableOn
        (fun x ↦ hermitianDot (lam k x)
          (α k • fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (δ x t))))
        (Set.Icc a b) :=
      (continuousOn_hermitianDot_st (hlam k)
        ((continuousOn_const (c := α k)).smul
          (continuousOn_fictitiousWaveDTFT_st hT hδ))).integrableOn_Icc
    have hcongr :
        (∫ x in Set.Icc a b,
          hermitianDot (lam k x)
            (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
              (fun t ↦ realToComplexVec (F_time x t + τ • δ x t)))) =
        (∫ x in Set.Icc a b,
          hermitianDot (lam k x)
            (F_freq k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
              (fun t ↦ realToComplexVec (F_time x t)))) -
          (τ : ℂ) * ∫ x in Set.Icc a b,
            hermitianDot (lam k x)
              (α k • fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (δ x t))) := by
      rw [← integral_const_mul, ← integral_sub hint1 (hint2.const_mul (τ : ℂ))]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hlin x hx, smul_add, sub_add_eq_sub_sub, sub_eq_add_neg (F_freq k x - _),
        hermitianDot_add_right, hermitianDot_neg_right_st, smul_comm (α k) (τ : ℂ),
        hermitianDot_smul_right, ← sub_eq_add_neg]
    have hre_dtft := re_integral_box_hermitianDot_fictitiousWaveDTFT ω₀ (ω k) hT (hlam k) (α k) hδ
    rw [hcongr, Complex.sub_re, Complex.re_ofReal_mul, hre_dtft]
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hdtft_k, ← Finset.mul_sum]
  have hcont_k : ∀ k : Fin N_ω, ContinuousOn
      (fun p : Vec3R × ℝ ↦
        (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
          (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
            δ p.1 p.2) K := fun k ↦
    continuousOn_dotProductR_st (continuousOn_re_star_exp_st T_max ω₀ (ω k) (hlam k) (α k)) hδ
  have hint_k : ∀ k : Fin N_ω, IntegrableOn
      (fun p : Vec3R × ℝ ↦
        (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
          (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
            δ p.1 p.2) K :=
    fun k ↦ (hcont_k k).integrableOn_compact hcomp
  have hfin_int :
      (∑ k : Fin N_ω, ∫ p in K,
        (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
          (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
            δ p.1 p.2) =
      ∫ p in K, ∑ k : Fin N_ω,
        (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
          (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
            δ p.1 p.2 :=
    (MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k).symm
  rw [hfin_int]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
  simp [sum_dotProduct]

private lemma mat3R_mulVec_dotProduct_symm_st {A : Mat3R} (hA : A.IsSymm) (u v : Vec3R) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

/-- Space-time integration by parts for the 3D spatial curl on $[a, b] \times [0, T_{\max}]$
under vanishing tangential cross-product boundary terms. -/
theorem integral_box_time_curl3DR_dot_eq {a b : Vec3R} {T_max : ℝ}
    (hab : a ≤ b) {u v : Vec3R → ℝ → Vec3R}
    (hu_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ v p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hu_diff : ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hcurlu_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ u y p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hcurlv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ v y p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hbdy : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i = a i ∨ x i = b i) → (u x t ⨯₃ v x t) i = 0) :
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      u p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ v y p.2) p.1) =
    ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ u y p.2) p.1 ⬝ᵥ v p.1 p.2 := by
  let f₁ : Vec3R × ℝ → ℝ := fun p ↦ u p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ v y p.2) p.1
  let f₂ : Vec3R × ℝ → ℝ := fun p ↦ curl3DR (fun y ↦ u y p.2) p.1 ⬝ᵥ v p.1 p.2
  have hf₁_cont : ContinuousOn f₁ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    continuousOn_dotProductR_st hu_cont hcurlv_cont
  have hf₂_cont : ContinuousOn f₂ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    continuousOn_dotProductR_st hcurlu_cont hv_cont
  have hf₁_int : IntegrableOn f₁ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hf₁_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf₂_int : IntegrableOn f₂ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hf₂_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod f₁ hf₁_int,
    MeasureTheory.setIntegral_prod f₂ hf₂_int]
  have hf₁_swap :
      (∫ x in Set.Icc a b, ∫ t in Set.Icc (0 : ℝ) T_max, f₁ (x, t)) =
      ∫ t in Set.Icc (0 : ℝ) T_max, ∫ x in Set.Icc a b, f₁ (x, t) := by
    have hint_prod : Integrable (Function.uncurry fun x t ↦ f₁ (x, t))
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc (0 : ℝ) T_max))) := by
      rw [Measure.prod_restrict]
      exact hf₁_int
    exact MeasureTheory.integral_integral_swap hint_prod
  have hf₂_swap :
      (∫ x in Set.Icc a b, ∫ t in Set.Icc (0 : ℝ) T_max, f₂ (x, t)) =
      ∫ t in Set.Icc (0 : ℝ) T_max, ∫ x in Set.Icc a b, f₂ (x, t) := by
    have hint_prod : Integrable (Function.uncurry fun x t ↦ f₂ (x, t))
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc (0 : ℝ) T_max))) := by
      rw [Measure.prod_restrict]
      exact hf₂_int
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hf₁_swap, hf₂_swap]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hu_t : ContinuousOn (fun y ↦ u y t) (Set.Icc a b) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hv_t : ContinuousOn (fun y ↦ v y t) (Set.Icc a b) :=
    hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hcu_t : ContinuousOn (fun y ↦ curl3DR (fun z ↦ u z t) y) (Set.Icc a b) :=
    hcurlu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hcv_t : ContinuousOn (fun y ↦ curl3DR (fun z ↦ v z t) y) (Set.Icc a b) :=
    hcurlv_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  exact (integral_box_curl3DR_dot_eq hab hu_t hv_t (hu_diff t ht) (hv_diff t ht)
    (continuousOn_dotProductR_st hcu_t hv_t).integrableOn_Icc
    (continuousOn_dotProductR_st hu_t hcv_t).integrableOn_Icc
    (hbdy t ht)).symm

/-- Space-time integration by parts in time for a symmetric spatial matrix $A(x)$ on
$[a, b] \times [0, T_{\max}]$ under zero initial/terminal boundary pairings. -/
theorem integral_box_time_symm_mat_deriv_eq {a b : Vec3R} {T_max : ℝ}
    (hT : 0 ≤ T_max) {A : Vec3R → Mat3R}
    (hA_cont : ContinuousOn A (Set.Icc a b))
    (hA_symm : ∀ x ∈ Set.Icc a b, (A x).IsSymm)
    {u v : Vec3R → ℝ → Vec3R}
    (hu_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ v p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hu_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, DifferentiableAt ℝ (u x) t)
    (hv_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, DifferentiableAt ℝ (v x) t)
    (hdu_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ deriv (u p.1) p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hdv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ deriv (v p.1) p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hbdy_0 : ∀ x ∈ Set.Icc a b, (u x 0) ⬝ᵥ (A x *ᵥ v x 0) = 0)
    (hbdy_T : ∀ x ∈ Set.Icc a b, (u x T_max) ⬝ᵥ (A x *ᵥ v x T_max) = 0) :
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      u p.1 p.2 ⬝ᵥ (A p.1 *ᵥ deriv (v p.1) p.2)) =
    -(∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      (A p.1 *ᵥ deriv (u p.1) p.2) ⬝ᵥ v p.1 p.2) := by
  have hA_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ A p.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    hA_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  let f₁ : Vec3R × ℝ → ℝ := fun p ↦ u p.1 p.2 ⬝ᵥ (A p.1 *ᵥ deriv (v p.1) p.2)
  let f₂ : Vec3R × ℝ → ℝ := fun p ↦ (A p.1 *ᵥ deriv (u p.1) p.2) ⬝ᵥ v p.1 p.2
  have hf₁_cont : ContinuousOn f₁ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    continuousOn_dotProductR_st hu_cont (continuousOn_mat3R_mulVec_st hA_prod hdv_cont)
  have hf₂_cont : ContinuousOn f₂ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    continuousOn_dotProductR_st (continuousOn_mat3R_mulVec_st hA_prod hdu_cont) hv_cont
  have hf₁_int : IntegrableOn f₁ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hf₁_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf₂_int : IntegrableOn f₂ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hf₂_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod f₁ hf₁_int,
    MeasureTheory.setIntegral_prod f₂ hf₂_int, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  let g : ℝ → ℝ := fun t ↦ u x t ⬝ᵥ (A x *ᵥ v x t)
  let g' : ℝ → ℝ := fun t ↦
    deriv (u x) t ⬝ᵥ (A x *ᵥ v x t) + u x t ⬝ᵥ (A x *ᵥ deriv (v x) t)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T_max, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hdu_t : ∀ i : Fin 3, HasDerivAt (fun s ↦ u x s i) (deriv (u x) t i) t := fun i ↦ by
      let p : Vec3R →L[ℝ] ℝ := ContinuousLinearMap.proj i
      simpa [p, Function.comp_def] using
        p.hasFDerivAt.comp_hasDerivAt t (hu_diff x hx t ht).hasDerivAt
    have hdv_t : ∀ i : Fin 3, HasDerivAt (fun s ↦ v x s i) (deriv (v x) t i) t := fun i ↦ by
      let p : Vec3R →L[ℝ] ℝ := ContinuousLinearMap.proj i
      simpa [p, Function.comp_def] using
        p.hasFDerivAt.comp_hasDerivAt t (hv_diff x hx t ht).hasDerivAt
    have hAv_t : ∀ i : Fin 3,
        HasDerivAt (fun s ↦ (A x *ᵥ v x s) i) ((A x *ᵥ deriv (v x) t) i) t := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      convert HasDerivAt.sum fun j _ ↦ (hdv_t j).const_mul (A x i j) using 1
      ext s; simp
    have hsum : HasDerivAt g
        (∑ i : Fin 3, (deriv (u x) t i * (A x *ᵥ v x t) i +
          u x t i * (A x *ᵥ deriv (v x) t) i)) t := by
      simp only [g, dotProduct]
      convert HasDerivAt.sum fun i _ ↦ (hdu_t i).mul (hAv_t i) using 1
      ext s; simp
    convert hsum using 1
    simp only [g', dotProduct, Finset.sum_add_distrib]
  have hint_g' : IntervalIntegrable g' volume 0 T_max := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    have h1 : ContinuousOn (fun t ↦ f₂ (x, t)) (Set.Icc (0 : ℝ) T_max) :=
      hf₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩
    have h2 : ContinuousOn (fun t ↦ f₁ (x, t)) (Set.Icc (0 : ℝ) T_max) :=
      hf₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩
    have heq_g' : g' = fun t ↦ f₂ (x, t) + f₁ (x, t) := by
      ext t
      dsimp [g', f₁, f₂]
      rw [mat3R_mulVec_dotProduct_symm_st (hA_symm x hx)]
    rw [heq_g']
    exact ((h1.add h2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_g'
  have hg0 : g 0 = 0 := hbdy_0 x hx
  have hgT : g T_max = 0 := hbdy_T x hx
  rw [hgT, hg0, sub_zero] at hibp
  have hint1 : IntervalIntegrable (fun t ↦ f₁ (x, t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hf₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx, ht⟩).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable (fun t ↦ f₂ (x, t)) volume 0 T_max :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((hf₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx, ht⟩).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  have heq_g' : g' = fun t ↦ f₂ (x, t) + f₁ (x, t) := by
    ext t
    dsimp [g', f₁, f₂]
    rw [mat3R_mulVec_dotProduct_symm_st (hA_symm x hx)]
  rw [heq_g', intervalIntegral.integral_add hint2 hint1] at hibp
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT]
  exact eq_neg_of_add_eq_zero_right hibp

private lemma integral_box_time_curl_add_smul_dot_eq {a b : Vec3R} {T_max : ℝ}
    {w u v : Vec3R → ℝ → Vec3R}
    (hw_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ w p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hu_diff : ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff : ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hcurlu_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ u y p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hcurlv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ v y p.2) p.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {R : Vec3R → ℝ → Vec3R}
    (hR_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ R p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (τ : ℝ) :
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      w p.1 p.2 ⬝ᵥ (curl3DR (fun y ↦ u y p.2 + τ • v y p.2) p.1 + R p.1 p.2)) =
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      w p.1 p.2 ⬝ᵥ (curl3DR (fun y ↦ u y p.2) p.1 + R p.1 p.2)) +
      τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ v y p.2) p.1 := by
  let fBase : Vec3R × ℝ → ℝ := fun p ↦ w p.1 p.2 ⬝ᵥ (curl3DR (fun y ↦ u y p.2) p.1 + R p.1 p.2)
  let fPert : Vec3R × ℝ → ℝ := fun p ↦ w p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ v y p.2) p.1
  have hBase_int :
      IntegrableOn fBase (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (continuousOn_dotProductR_st hw_cont (hcurlu_cont.fun_add hR_cont)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hPert_int :
      IntegrableOn fPert (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (continuousOn_dotProductR_st hw_cont hcurlv_cont).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hSum_int : IntegrableOn (fun p ↦ fBase p + τ * fPert p)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) :=
    hBase_int.add (hPert_int.const_mul τ)
  have hLHS_eq :
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 p.2 ⬝ᵥ (curl3DR (fun y ↦ u y p.2 + τ • v y p.2) p.1 + R p.1 p.2)) =
      ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, (fBase p + τ * fPert p) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    have hprod_ae : (fun p : Vec3R × ℝ ↦
          w p.1 p.2 ⬝ᵥ (curl3DR (fun y ↦ u y p.2 + τ • v y p.2) p.1 + R p.1 p.2)) =ᵐ[
          (volume.prod volume).restrict (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)]
        fun p : Vec3R × ℝ ↦ fBase p + τ * fPert p := by
      have hset : (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max : Set (Vec3R × ℝ)) =ᵐ[volume.prod volume]
          Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ×ˢ Set.Icc (0 : ℝ) T_max := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) \
              (Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ×ˢ Set.Icc (0 : ℝ) T_max) ⊆
              (Set.Icc a b \ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))) ×ˢ Set.univ := by
            rintro ⟨x, t⟩ ⟨⟨hx1, hx2⟩, hnot⟩
            exact ⟨⟨hx1, fun hioo ↦ hnot ⟨hioo, hx2⟩⟩, Set.mem_univ t⟩
          have hnull_x :
              volume (Set.Icc a b \ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))) = 0 := by
            have hae : (Set.Icc a b : Set Vec3R) =ᵐ[volume]
                Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) := by
              rw [volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc.symm
            exact (MeasureTheory.ae_eq_set.mp hae).1
          exact measure_mono_null hsub (by rw [Measure.prod_prod, hnull_x, zero_mul])
        · have hemp :
              (Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ×ˢ Set.Icc (0 : ℝ) T_max) \
                (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) = ∅ := by
            rw [Set.sdiff_eq_empty]
            rintro ⟨x, t⟩ ⟨hx, ht⟩
            exact ⟨⟨fun i ↦ (hx i (Set.mem_univ i)).1.le,
              fun i ↦ (hx i (Set.mem_univ i)).2.le⟩, ht⟩
          rw [hemp, measure_empty]
      rw [Measure.restrict_congr_set hset]
      have hopen_meas : MeasurableSet
          (Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ×ˢ Set.Icc (0 : ℝ) T_max) :=
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.prod measurableSet_Icc
      refine (ae_restrict_mem hopen_meas).mono fun p hp ↦ ?_
      have hd_add : curl3DR (fun y ↦ u y p.2 + τ • v y p.2) p.1 =
          curl3DR (fun y ↦ u y p.2) p.1 + τ • curl3DR (fun y ↦ v y p.2) p.1 := by
        have hv' : DifferentiableAt ℝ (fun y ↦ τ • v y p.2) p.1 :=
          (hv_diff p.2 hp.2 p.1 hp.1).const_smul τ
        have h1 := curl3DR_add (hu_diff p.2 hp.2 p.1 hp.1) hv'
        rw [h1, curl3DR_smul τ (fun y ↦ v y p.2) p.1]
      dsimp [fBase, fPert]
      rw [hd_add, add_right_comm, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact integral_congr_ae hprod_ae
  rw [hLHS_eq, MeasureTheory.Measure.volume_eq_prod, integral_add hBase_int (hPert_int.const_mul τ),
    integral_const_mul]

end SpaceTimeHelpers

/-! ### Real Time-Domain Field Variations (`\label{eq:appadj1}`, `\label{eq:appadj2}`) -/

section TimeDomainFieldVariations

/-- Directional derivative of `timeDomainLagrangian` with respect to the real time-domain electric
field $E'(s_0)$ (`\label{eq:appadj1}`, lines 648–650, 657–670) under space-time integration by
parts assuming zero initial perturbation $\delta(\cdot, 0) = 0$ and zero terminal adjoint field
$\underline{E}'(\cdot, T_{\max}) = 0$. -/
theorem hasDerivAt_timeDomainLagrangian_E' {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hab : a ≤ b) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (hε_cont : ContinuousOn ε (Set.Icc a b))
    (hε_symm : ∀ x ∈ Set.Icc a b, (ε x).IsSymm)
    (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hE_cont : ∀ k : Fin N_ω, ContinuousOn (E s₀ k) (Set.Icc a b))
    (hlambda₁_cont : ∀ k : Fin N_ω, ContinuousOn (lambda₁ s₀ k) (Set.Icc a b))
    (hE' : IsBoxTimeC1 a b T_max (E' s₀))
    (hEadj' : IsBoxTimeC1 a b T_max (E_adj' s₀))
    (hHadj' : IsBoxTimeC1 a b T_max (H_adj' s₀))
    (hEadj'_T : ∀ x ∈ Set.Icc a b, E_adj' s₀ x T_max = 0)
    (hR1_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hR2_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' s₀ y p.2) p.1 - J' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → ℝ → Vec3R} (hδ : IsBoxTimeC1 a b T_max δ)
    (hbdy_x : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i = a i ∨ x i = b i) → δ x t = 0)
    (hbdy_0 : ∀ x ∈ Set.Icc a b, δ x 0 = 0) :
    let adjEq : Vec3R → ℝ → Vec3R := fun x t ↦
      curl3DR (fun y ↦ H_adj' s₀ y t) x + ε x *ᵥ deriv (E_adj' s₀ x) t -
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k x i) *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))))
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
          (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
          H' lambda₁ lambda₂ E_adj' H_adj')
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) 0 := by
  intro adjEq
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ ε p.1) K :=
    hε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
        (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
        H' lambda₁ lambda₂ E_adj' H_adj' =
      L₀ + τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
    intro τ
    have hdiff_dtft := sum_update_single_st s₀
      (fun s ↦ ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (if s = s₀ then E' s x t + τ • δ x t else E' s x t)))))
      (fun s ↦ ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' s x t)))))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_dtft
    have hdtft_sum := dtft_perturb_sum_diff_st T_max ω₀ hT ω (fun _ ↦ (1 : ℂ)) (E s₀)
      (lambda₁ s₀) (E' s₀) δ hE_cont hlambda₁_cont hE'.1 hδ.1 τ
    simp only [one_smul, one_mul] at hdtft_sum
    have hdiff_Hadj := sum_update_single_st s₀
      (fun s ↦ ∫ p in K,
        H_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ if s = s₀ then E' s y p.2 + τ • δ y p.2 else E' s y p.2) p.1 +
            μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2))
      (fun s ↦ ∫ p in K,
        H_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_Hadj
    have hHadj_term :
        (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s₀ y p.2 + τ • δ y p.2) p.1 +
            μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)) -
        (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s₀ y p.2) p.1 + μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)) =
        τ * ∫ p in K, curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2 := by
      have hcongr := integral_box_time_curl_add_smul_dot_eq
        (w := H_adj' s₀) (u := E' s₀) (v := δ)
        (R := fun x t ↦ μ x *ᵥ deriv (H' s₀ x) t - M' s₀ x t)
        hHadj'.1 hE'.2.1 hδ.2.1 hE'.2.2.1 hδ.2.2.1 hR1_cont τ
      have hibp_x := integral_box_time_curl3DR_dot_eq hab
        hHadj'.1 hδ.1 hHadj'.2.1 hδ.2.1 hHadj'.2.2.1 hδ.2.2.1
        (fun t ht i x hx hxb ↦ by simp [hbdy_x t ht i x hx hxb])
      dsimp [K]
      have heq1 : ∀ p : Vec3R × ℝ,
          curl3DR (fun y ↦ E' s₀ y p.2 + τ • δ y p.2) p.1 +
            μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2 =
          curl3DR (fun y ↦ E' s₀ y p.2 + τ • δ y p.2) p.1 +
            (μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2) :=
        fun p ↦ by ext i; dsimp; ring
      have heq2 : ∀ p : Vec3R × ℝ,
          curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
            μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2 =
          curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
            (μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2) :=
        fun p ↦ by ext i; dsimp; ring
      simp_rw [heq1, heq2]
      rw [hcongr, hibp_x]
      ring
    have hdiff_Eadj := sum_update_single_st s₀
      (fun s ↦ ∫ p in K,
        E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 -
            ε p.1 *ᵥ deriv (fun t ↦ if s = s₀ then E' s p.1 t + τ • δ p.1 t else E' s p.1 t) p.2 -
            J' s p.1 p.2))
      (fun s ↦ ∫ p in K,
        E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_Eadj
    have hEadj_term :
        (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
            ε p.1 *ᵥ deriv (fun t ↦ E' s₀ p.1 t + τ • δ p.1 t) p.2 - J' s₀ p.1 p.2)) -
        (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s₀ y p.2) p.1 - ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)) =
        τ * ∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2 := by
      have hint_base : IntegrableOn
          (fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
              ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)) K := by
        have hsub : ContinuousOn
            (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
              ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2) K := by
          convert hR2_cont.fun_sub (continuousOn_mat3R_mulVec_st hε_prod hE'.2.2.2.2) using 1
          ext p i; dsimp; ring
        exact (continuousOn_dotProductR_st hEadj'.1 hsub).integrableOn_compact hcomp
      have hint_pert : IntegrableOn
          (fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (δ p.1) p.2)) K :=
        (continuousOn_dotProductR_st hEadj'.1
          (continuousOn_mat3R_mulVec_st hε_prod hδ.2.2.2.2)).integrableOn_compact hcomp
      have hcongr :
          (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
              ε p.1 *ᵥ deriv (fun t ↦ E' s₀ p.1 t + τ • δ p.1 t) p.2 - J' s₀ p.1 p.2)) =
          (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s₀ y p.2) p.1 - ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)) -
            τ * ∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (δ p.1) p.2) := by
        rw [← integral_const_mul, ← integral_sub hint_base (hint_pert.const_mul τ)]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
        have hderiv : deriv (fun t ↦ E' s₀ p.1 t + τ • δ p.1 t) p.2 =
            deriv (E' s₀ p.1) p.2 + τ • deriv (δ p.1) p.2 := by
          have hd := (hE'.2.2.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.fun_add
            ((hδ.2.2.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.const_smul τ)
          exact hd.deriv
        rw [hderiv, Matrix.mulVec_add, Matrix.mulVec_smul, sub_add_eq_sub_sub,
          sub_right_comm, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hibp_t := integral_box_time_symm_mat_deriv_eq hT hε_cont hε_symm
        hEadj'.1 hδ.1 hEadj'.2.2.2.1 hδ.2.2.2.1 hEadj'.2.2.2.2 hδ.2.2.2.2
        (fun x hx ↦ by simp [hbdy_0 x hx]) (fun x hx ↦ by simp [hEadj'_T x hx])
      dsimp [K]
      rw [hcongr, hibp_t]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
        (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
        H' lambda₁ lambda₂ E_adj' H_adj' - L₀ =
        τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
      have hparts :
          timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
            (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
            H' lambda₁ lambda₂ E_adj' H_adj' - L₀ =
          ((∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
              hermitianDot (lambda₁ s k x)
                (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
                  (fun t ↦ realToComplexVec
                    (if s = s₀ then E' s x t + τ • δ x t else E' s x t))))) -
            (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
              hermitianDot (lambda₁ s k x)
                (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
                  (fun t ↦ realToComplexVec (E' s x t)))))) +
          ((∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ if s = s₀ then E' s y p.2 + τ • δ y p.2 else E' s y p.2) p.1 +
                μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2)) -
            (∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 -
                M' s p.1 p.2))) +
          ((∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ H' s y p.2) p.1 -
                ε p.1 *ᵥ deriv (fun t ↦ if s = s₀ then E' s p.1 t + τ • δ p.1 t else E' s p.1 t)
                  p.2 - J' s p.1 p.2)) -
            (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 -
                J' s p.1 p.2))) := by
        dsimp [L₀, K]
        rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
        linarith
      rw [hparts, hdiff_dtft, hdtft_sum, hdiff_Hadj, hHadj_term, hdiff_Eadj, hEadj_term]
      have hint_a : IntegrableOn
          (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) K :=
        (continuousOn_dotProductR_st hHadj'.2.2.1 hδ.1).integrableOn_compact hcomp
      have hint_b : IntegrableOn
          (fun p : Vec3R × ℝ ↦ (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) K :=
        (continuousOn_dotProductR_st
          (continuousOn_mat3R_mulVec_st hε_prod hEadj'.2.2.2.2) hδ.1).integrableOn_compact hcomp
      have hint_c : IntegrableOn
          (fun p : Vec3R × ℝ ↦
            (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k p.1 i) *
              Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
                δ p.1 p.2) K := by
        refine (continuousOn_dotProductR_st ?_ hδ.1).integrableOn_compact hcomp
        refine continuousOn_finset_sum_st Finset.univ fun k _ ↦ ?_
        simpa using continuousOn_re_star_exp_st T_max ω₀ (ω k) (hlambda₁_cont k) (1 : ℂ)
      have hint_ab : IntegrableOn
          (fun p : Vec3R × ℝ ↦
            curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2 +
              (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) K :=
        hint_a.add hint_b
      have hcomb :
          (∫ p in K, curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) +
          (∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) -
          (∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k p.1 i) *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
              δ p.1 p.2) =
          ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
        rw [← integral_add hint_a hint_b, ← integral_sub hint_ab hint_c]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
        simp only [adjEq, add_dotProduct, sub_dotProduct]
      calc (-τ * ∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re
              (star (lambda₁ s₀ k p.1 i) *
                Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
                  δ p.1 p.2) +
            (τ * ∫ p in K, curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) +
            (τ * ∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2)
          = τ * ((∫ p in K, curl3DR (fun y ↦ H_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) +
              (∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) -
              (∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k p.1 i) *
                Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ))))) ⬝ᵥ
                  δ p.1 p.2)) := by ring
        _ = τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by rw [hcomb]
    linarith
  have hL' : (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
        (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
        H' lambda₁ lambda₂ E_adj' H_adj') =
      fun τ : ℝ ↦ L₀ + τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 :=
    funext fun τ ↦ by dsimp [K] at hL; exact hL τ
  rw [hL']
  exact hasDerivAt_affine_zero_st L₀
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2)

/-- **Equation `\label{eq:appadj1}`** (lines 648–650): under the terminal adjoint condition
$\underline{E}'(\cdot, T_{\max}) = 0$, vanishing of the $E'(s_0)$-directional derivative of
$\mathcal{L}$ for all space-time $C^1$ variations vanishing on the spatial boundary and at $t = 0$
is equivalent to the first time-domain adjoint Maxwell equation
$\nabla \times \underline{H}' + \epsilon \partial_t \underline{E}' =
\Re \sum_k \overline{\lambda_1} e^{-\sqrt{\omega_k\omega_0} t'} e^{i\sqrt{\omega_k\omega_0} t'}$. -/
theorem hasDerivAt_timeDomainLagrangian_E'_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 < T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (hε_cont : ContinuousOn ε (Set.Icc a b))
    (hε_symm : ∀ x ∈ Set.Icc a b, (ε x).IsSymm)
    (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hE_cont : ∀ k : Fin N_ω, ContinuousOn (E s₀ k) (Set.Icc a b))
    (hlambda₁_cont : ∀ k : Fin N_ω, ContinuousOn (lambda₁ s₀ k) (Set.Icc a b))
    (hE' : IsBoxTimeC1 a b T_max (E' s₀))
    (hEadj' : IsBoxTimeC1 a b T_max (E_adj' s₀))
    (hHadj' : IsBoxTimeC1 a b T_max (H_adj' s₀))
    (hEadj'_T : ∀ x ∈ Set.Icc a b, E_adj' s₀ x T_max = 0)
    (hR1_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hR2_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' s₀ y p.2) p.1 - J' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H
          (fun s x t ↦ if s = s₀ then E' s x t + τ • δ x t else E' s x t)
          H' lambda₁ lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ H_adj' s₀ y t) x + ε x *ᵥ deriv (E_adj' s₀ x) t =
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k x i) *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))))) := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  let adjEq : Vec3R → ℝ → Vec3R := fun x t ↦
    curl3DR (fun y ↦ H_adj' s₀ y t) x + ε x *ᵥ deriv (E_adj' s₀ x) t -
      ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s₀ k x i) *
        Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))))
  have hε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ ε p.1) K :=
    hε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hadjEq_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ adjEq p.1 p.2) K := by
    refine (hHadj'.2.2.1.fun_add (continuousOn_mat3R_mulVec_st hε_prod hEadj'.2.2.2.2)).fun_sub ?_
    refine continuousOn_finset_sum_st Finset.univ fun k _ ↦ ?_
    simpa using continuousOn_re_star_exp_st T_max ω₀ (ω k) (hlambda₁_cont k) (1 : ℂ)
  have hab : a ≤ b := fun i ↦ (hopen i).le
  have hiff := integral_box_time_dotProduct_eq_zero_iff hopen hT (r := adjEq) hadjEq_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
        (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
          (x i = a i ∨ x i = b i) → δ x t = 0) →
        (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
        (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
        (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      intro δ hδ hbdy h0t _hTt
      have hd1 := hasDerivAt_timeDomainLagrangian_E' a b hab T_max ω₀ hT.le ω ε μ hε_cont
        hε_symm χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀
        hE_cont hlambda₁_cont hE' hEadj' hHadj' hEadj'_T hR1_cont hR2_cont hδ hbdy h0t
      have hd2 := hstat δ hδ hbdy h0t
      exact hd1.unique hd2
    intro x hx t ht
    exact sub_eq_zero.mp (hiff.mp h0 x hx t ht)
  · intro heq δ hδ hbdy h0t
    have hd1 := hasDerivAt_timeDomainLagrangian_E' a b hab T_max ω₀ hT.le ω ε μ hε_cont
      hε_symm χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀
      hE_cont hlambda₁_cont hE' hEadj' hHadj' hEadj'_T hR1_cont hR2_cont hδ hbdy h0t
    have hzero : (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      dsimp [adjEq]
      have hsub := sub_eq_zero.mpr (heq p.1 hp.1 p.2 hp.2)
      simp only [starRingEnd_apply] at hsub ⊢
      rw [hsub, zero_dotProduct]
    change HasDerivAt _ (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) 0 at hd1
    rwa [hzero] at hd1

/-- Directional derivative of `timeDomainLagrangian` with respect to the real time-domain magnetic
field $H'(s_0)$ (`\label{eq:appadj2}`, lines 651–670) under space-time integration by parts
assuming zero initial perturbation $\delta(\cdot, 0) = 0$ and zero terminal adjoint field
$\underline{H}'(\cdot, T_{\max}) = 0$. -/
theorem hasDerivAt_timeDomainLagrangian_H' {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hab : a ≤ b) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hμ_symm : ∀ x ∈ Set.Icc a b, (μ x).IsSymm)
    (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hH_cont : ∀ k : Fin N_ω, ContinuousOn (H s₀ k) (Set.Icc a b))
    (hlambda₂_cont : ∀ k : Fin N_ω, ContinuousOn (lambda₂ s₀ k) (Set.Icc a b))
    (hH' : IsBoxTimeC1 a b T_max (H' s₀))
    (hEadj' : IsBoxTimeC1 a b T_max (E_adj' s₀))
    (hHadj' : IsBoxTimeC1 a b T_max (H_adj' s₀))
    (hHadj'_T : ∀ x ∈ Set.Icc a b, H_adj' s₀ x T_max = 0)
    (hR1_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
        μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hR2_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ -(ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 + J' s₀ p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → ℝ → Vec3R} (hδ : IsBoxTimeC1 a b T_max δ)
    (hbdy_x : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i = a i ∨ x i = b i) → δ x t = 0)
    (hbdy_0 : ∀ x ∈ Set.Icc a b, δ x 0 = 0) :
    let adjEq : Vec3R → ℝ → Vec3R := fun x t ↦
      -(μ x *ᵥ deriv (H_adj' s₀ x) t) + curl3DR (fun y ↦ E_adj' s₀ y t) x -
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k x i) *
          ((mittetMagneticScale (ω k) ω₀)⁻¹ *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
          (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
          lambda₁ lambda₂ E_adj' H_adj')
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) 0 := by
  intro adjEq
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hμ_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ μ p.1) K :=
    hμ_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
        (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
        lambda₁ lambda₂ E_adj' H_adj' =
      L₀ + τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
    intro τ
    have hdiff_dtft := sum_update_single_st s₀
      (fun s ↦ ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k)
              (fun t ↦ realToComplexVec (if s = s₀ then H' s x t + τ • δ x t else H' s x t)))))
      (fun s ↦ ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k)
              (fun t ↦ realToComplexVec (H' s x t)))))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_dtft
    have hdtft_sum := dtft_perturb_sum_diff_st T_max ω₀ hT ω
      (fun k ↦ (mittetMagneticScale (ω k) ω₀)⁻¹) (H s₀) (lambda₂ s₀)
      (H' s₀) δ hH_cont hlambda₂_cont hH'.1 hδ.1 τ
    have hdiff_Hadj := sum_update_single_st s₀
      (fun s ↦ ∫ p in K,
        H_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s y p.2) p.1 +
            μ p.1 *ᵥ deriv (fun t ↦ if s = s₀ then H' s p.1 t + τ • δ p.1 t else H' s p.1 t) p.2 -
            M' s p.1 p.2))
      (fun s ↦ ∫ p in K,
        H_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_Hadj
    have hHadj_term :
        (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
            μ p.1 *ᵥ deriv (fun t ↦ H' s₀ p.1 t + τ • δ p.1 t) p.2 - M' s₀ p.1 p.2)) -
        (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s₀ y p.2) p.1 + μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)) =
        τ * ∫ p in K, -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2 := by
      have hint_base : IntegrableOn
          (fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
              μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)) K :=
        (continuousOn_dotProductR_st hHadj'.1 hR1_cont).integrableOn_compact hcomp
      have hint_pert : IntegrableOn
          (fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (δ p.1) p.2)) K :=
        (continuousOn_dotProductR_st hHadj'.1
          (continuousOn_mat3R_mulVec_st hμ_prod hδ.2.2.2.2)).integrableOn_compact hcomp
      have hcongr :
          (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
              μ p.1 *ᵥ deriv (fun t ↦ H' s₀ p.1 t + τ • δ p.1 t) p.2 - M' s₀ p.1 p.2)) =
          (∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ E' s₀ y p.2) p.1 + μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)) +
            τ * ∫ p in K, H_adj' s₀ p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (δ p.1) p.2) := by
        rw [← integral_const_mul, ← integral_add hint_base (hint_pert.const_mul τ)]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
        have hderiv : deriv (fun t ↦ H' s₀ p.1 t + τ • δ p.1 t) p.2 =
            deriv (H' s₀ p.1) p.2 + τ • deriv (δ p.1) p.2 := by
          have hd := (hH'.2.2.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.fun_add
            ((hδ.2.2.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.const_smul τ)
          exact hd.deriv
        rw [hderiv, Matrix.mulVec_add, Matrix.mulVec_smul, ← add_assoc, add_sub_right_comm,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hibp_t := integral_box_time_symm_mat_deriv_eq hT hμ_cont hμ_symm
        hHadj'.1 hδ.1 hHadj'.2.2.2.1 hδ.2.2.2.1 hHadj'.2.2.2.2 hδ.2.2.2.2
        (fun x hx ↦ by simp [hbdy_0 x hx]) (fun x hx ↦ by simp [hHadj'_T x hx])
      dsimp [K]
      rw [hcongr, hibp_t]
      simp only [neg_dotProduct, integral_neg]
      ring
    have hdiff_Eadj := sum_update_single_st s₀
      (fun s ↦ ∫ p in K,
        E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ if s = s₀ then H' s y p.2 + τ • δ y p.2 else H' s y p.2) p.1 -
            ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
      (fun s ↦ ∫ p in K,
        E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff_Eadj
    have hEadj_term :
        (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s₀ y p.2 + τ • δ y p.2) p.1 -
            ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)) -
        (∫ p in K, E_adj' s₀ p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s₀ y p.2) p.1 - ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)) =
        τ * ∫ p in K, curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2 := by
      have hcongr := integral_box_time_curl_add_smul_dot_eq
        (w := E_adj' s₀) (u := H' s₀) (v := δ)
        (R := fun x t ↦ -(ε x *ᵥ deriv (E' s₀ x) t + J' s₀ x t))
        hEadj'.1 hH'.2.1 hδ.2.1 hH'.2.2.1 hδ.2.2.1 hR2_cont τ
      have hibp_x := integral_box_time_curl3DR_dot_eq hab
        hEadj'.1 hδ.1 hEadj'.2.1 hδ.2.1 hEadj'.2.2.1 hδ.2.2.1
        (fun t ht i x hx hxb ↦ by simp [hbdy_x t ht i x hx hxb])
      dsimp [K]
      have heq1 : ∀ p : Vec3R × ℝ,
          curl3DR (fun y ↦ H' s₀ y p.2 + τ • δ y p.2) p.1 -
            ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2 =
          curl3DR (fun y ↦ H' s₀ y p.2 + τ • δ y p.2) p.1 +
            (-(ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 + J' s₀ p.1 p.2)) :=
        fun p ↦ by ext i; dsimp; ring
      have heq2 : ∀ p : Vec3R × ℝ,
          curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
            ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2 =
          curl3DR (fun y ↦ H' s₀ y p.2) p.1 +
            (-(ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 + J' s₀ p.1 p.2)) :=
        fun p ↦ by ext i; dsimp; ring
      simp_rw [heq1, heq2]
      rw [hcongr, hibp_x]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
        (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
        lambda₁ lambda₂ E_adj' H_adj' - L₀ =
        τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
      have hparts :
          timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
            (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
            lambda₁ lambda₂ E_adj' H_adj' - L₀ =
          ((∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
              hermitianDot (lambda₂ s k x)
                (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
                  fictitiousWaveDTFT T_max ω₀ (ω k)
                    (fun t ↦ realToComplexVec
                      (if s = s₀ then H' s x t + τ • δ x t else H' s x t))))) -
            (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
              hermitianDot (lambda₂ s k x)
                (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
                  fictitiousWaveDTFT T_max ω₀ (ω k)
                    (fun t ↦ realToComplexVec (H' s x t)))))) +
          ((∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ E' s y p.2) p.1 +
                μ p.1 *ᵥ deriv (fun t ↦ if s = s₀ then H' s p.1 t + τ • δ p.1 t else H' s p.1 t)
                  p.2 - M' s p.1 p.2)) -
            (∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 -
                M' s p.1 p.2))) +
          ((∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ if s = s₀ then H' s y p.2 + τ • δ y p.2 else H' s y p.2) p.1 -
                ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) -
            (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 -
                J' s p.1 p.2))) := by
        dsimp [L₀, K]
        rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
        linarith
      rw [hparts, hdiff_dtft, hdtft_sum, hdiff_Hadj, hHadj_term, hdiff_Eadj, hEadj_term]
      have hint_a : IntegrableOn
          (fun p : Vec3R × ℝ ↦ -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) K :=
        (continuousOn_dotProductR_st
          (continuousOn_mat3R_mulVec_st hμ_prod hHadj'.2.2.2.2).neg hδ.1).integrableOn_compact
          hcomp
      have hint_b : IntegrableOn
          (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) K :=
        (continuousOn_dotProductR_st hEadj'.2.2.1 hδ.1).integrableOn_compact hcomp
      have hint_c : IntegrableOn
          (fun p : Vec3R × ℝ ↦
            (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k p.1 i) *
              ((mittetMagneticScale (ω k) ω₀)⁻¹ *
                Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
                  δ p.1 p.2) K := by
        refine (continuousOn_dotProductR_st ?_ hδ.1).integrableOn_compact hcomp
        refine continuousOn_finset_sum_st Finset.univ fun k _ ↦ ?_
        exact continuousOn_re_star_exp_st T_max ω₀ (ω k) (hlambda₂_cont k)
          (mittetMagneticScale (ω k) ω₀)⁻¹
      have hint_ab : IntegrableOn
          (fun p : Vec3R × ℝ ↦
            -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2 +
              curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) K :=
        hint_a.add hint_b
      have hcomb :
          (∫ p in K, -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) +
          (∫ p in K, curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) -
          (∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k p.1 i) *
            ((mittetMagneticScale (ω k) ω₀)⁻¹ *
              Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
                δ p.1 p.2) =
          ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by
        rw [← integral_add hint_a hint_b, ← integral_sub hint_ab hint_c]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
        simp only [adjEq, add_dotProduct, sub_dotProduct]
      calc (-τ * ∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re
              (star (lambda₂ s₀ k p.1 i) * ((mittetMagneticScale (ω k) ω₀)⁻¹ *
                Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
                  δ p.1 p.2) +
            (τ * ∫ p in K, -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) +
            (τ * ∫ p in K, curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2)
          = τ * ((∫ p in K, -(μ p.1 *ᵥ deriv (H_adj' s₀ p.1) p.2) ⬝ᵥ δ p.1 p.2) +
              (∫ p in K, curl3DR (fun y ↦ E_adj' s₀ y p.2) p.1 ⬝ᵥ δ p.1 p.2) -
              (∫ p in K, (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k p.1 i) *
                ((mittetMagneticScale (ω k) ω₀)⁻¹ *
                  Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
                    δ p.1 p.2)) := by ring
        _ = τ * ∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 := by rw [hcomb]
    linarith
  have hL' : (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
        (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
        lambda₁ lambda₂ E_adj' H_adj') =
      fun τ : ℝ ↦ L₀ + τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2 :=
    funext fun τ ↦ by dsimp [K] at hL; exact hL τ
  rw [hL']
  exact hasDerivAt_affine_zero_st L₀
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2)

/-- **Equation `\label{eq:appadj2}`** (lines 651–653): under the terminal adjoint condition
$\underline{H}'(\cdot, T_{\max}) = 0$, vanishing of the $H'(s_0)$-directional derivative of
$\mathcal{L}$ for all space-time $C^1$ variations vanishing on the spatial boundary and at $t = 0$
is equivalent to the second time-domain adjoint Maxwell equation
$-\mu \partial_t \underline{H}' + \nabla \times \underline{E}' =
\Re \sum_k m(\omega_k, \omega_0)^{-1} \overline{\lambda_2}
e^{-\sqrt{\omega_k\omega_0} t'} e^{i\sqrt{\omega_k\omega_0} t'}$. -/
theorem hasDerivAt_timeDomainLagrangian_H'_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 < T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hμ_symm : ∀ x ∈ Set.Icc a b, (μ x).IsSymm)
    (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hH_cont : ∀ k : Fin N_ω, ContinuousOn (H s₀ k) (Set.Icc a b))
    (hlambda₂_cont : ∀ k : Fin N_ω, ContinuousOn (lambda₂ s₀ k) (Set.Icc a b))
    (hH' : IsBoxTimeC1 a b T_max (H' s₀))
    (hEadj' : IsBoxTimeC1 a b T_max (E_adj' s₀))
    (hHadj' : IsBoxTimeC1 a b T_max (H_adj' s₀))
    (hHadj'_T : ∀ x ∈ Set.Icc a b, H_adj' s₀ x T_max = 0)
    (hR1_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
        μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hR2_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ -(ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 + J' s₀ p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
          (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
          lambda₁ lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      -(μ x *ᵥ deriv (H_adj' s₀ x) t) + curl3DR (fun y ↦ E_adj' s₀ y t) x =
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k x i) *
          ((mittetMagneticScale (ω k) ω₀)⁻¹ *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))) := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  let adjEq : Vec3R → ℝ → Vec3R := fun x t ↦
    -(μ x *ᵥ deriv (H_adj' s₀ x) t) + curl3DR (fun y ↦ E_adj' s₀ y t) x -
      ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k x i) *
        ((mittetMagneticScale (ω k) ω₀)⁻¹ *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))
  have hμ_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ μ p.1) K :=
    hμ_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hadjEq_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ adjEq p.1 p.2) K := by
    refine ((continuousOn_mat3R_mulVec_st hμ_prod hHadj'.2.2.2.2).neg.fun_add
      hEadj'.2.2.1).fun_sub ?_
    refine continuousOn_finset_sum_st Finset.univ fun k _ ↦ ?_
    exact continuousOn_re_star_exp_st T_max ω₀ (ω k) (hlambda₂_cont k)
      (mittetMagneticScale (ω k) ω₀)⁻¹
  have hab : a ≤ b := fun i ↦ (hopen i).le
  have hiff := integral_box_time_dotProduct_eq_zero_iff hopen hT (r := adjEq) hadjEq_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
        (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
          (x i = a i ∨ x i = b i) → δ x t = 0) →
        (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
        (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
        (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      intro δ hδ hbdy h0t _hTt
      have hd1 := hasDerivAt_timeDomainLagrangian_H' a b hab T_max ω₀ hT.le ω ε μ hμ_cont
        hμ_symm χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀
        hH_cont hlambda₂_cont hH' hEadj' hHadj' hHadj'_T hR1_cont hR2_cont hδ hbdy h0t
      have hd2 := hstat δ hδ hbdy h0t
      exact hd1.unique hd2
    intro x hx t ht
    exact sub_eq_zero.mp (hiff.mp h0 x hx t ht)
  · intro heq δ hδ hbdy h0t
    have hd1 := hasDerivAt_timeDomainLagrangian_H' a b hab T_max ω₀ hT.le ω ε μ hμ_cont
      hμ_symm χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀
      hH_cont hlambda₂_cont hH' hEadj' hHadj' hHadj'_T hR1_cont hR2_cont hδ hbdy h0t
    have hzero : (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      dsimp [adjEq]
      have hsub := sub_eq_zero.mpr (heq p.1 hp.1 p.2 hp.2)
      simp only [starRingEnd_apply] at hsub ⊢
      rw [hsub, zero_dotProduct]
    change HasDerivAt _ (∫ p in K, adjEq p.1 p.2 ⬝ᵥ δ p.1 p.2) 0 at hd1
    rwa [hzero] at hd1

end TimeDomainFieldVariations

end Papers.arxiv_2211_16665
