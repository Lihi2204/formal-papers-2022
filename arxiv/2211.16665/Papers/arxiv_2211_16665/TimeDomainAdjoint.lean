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

public import Papers.arxiv_2211_16665.TimeDomainLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Appendix A Multiplier and Frequency-Domain Field Stationarity Equations

This module formalizes the first half of the variational stationarity equations of Appendix A
(`\label{sec:appendix}`, lines 639–647 of `CSEM_inversion.tex`) of
Pengliang Yang's *3D fictitious wave domain CSEM inversion by adjoint source estimation*
(`arXiv:2211.16665`) on a bounded 3D box $X = [a, b] \subset \mathbb{R}^3$ and fictitious time
interval $[0, T_{\max}]$:

* Multiplier variations (`line 639`) recovering the forward DTFT and time-domain Maxwell state
  equations: `hasDerivAt_timeDomainLagrangian_lambda1`,
  `hasDerivAt_timeDomainLagrangian_lambda1_iff`, `hasDerivAt_timeDomainLagrangian_lambda2`,
  `hasDerivAt_timeDomainLagrangian_lambda2_iff`, `hasDerivAt_timeDomainLagrangian_H_adj'`,
  `hasDerivAt_timeDomainLagrangian_H_adj'_iff`, `hasDerivAt_timeDomainLagrangian_E_adj'`,
  `hasDerivAt_timeDomainLagrangian_E_adj'_iff`.
* Frequency-domain field variations (`\label{eq:lambda1}`, `\label{eq:lambda2}`, lines 642–647):
  `hasDerivAt_timeDomainLagrangian_E`, `hasDerivAt_timeDomainLagrangian_E_iff`,
  `hasDerivAt_timeDomainLagrangian_H`, `hasDerivAt_timeDomainLagrangian_H_iff`.

The time-domain field variations (`\label{eq:appadj1}`, `\label{eq:appadj2}`, lines 648–670) and
saddle-point chain-rule sensitivity (`\label{eq:chainrule}`, lines 672–679) are proved in
`Papers.arxiv_2211_16665.TimeDomainSensitivity`.

## Main declarations

* `hasDerivAt_timeDomainLagrangian_lambda1`, `hasDerivAt_timeDomainLagrangian_lambda1_iff`,
  `hasDerivAt_timeDomainLagrangian_lambda2`, `hasDerivAt_timeDomainLagrangian_lambda2_iff`.
* `hasDerivAt_timeDomainLagrangian_H_adj'`, `hasDerivAt_timeDomainLagrangian_H_adj'_iff`,
  `hasDerivAt_timeDomainLagrangian_E_adj'`, `hasDerivAt_timeDomainLagrangian_E_adj'_iff`.
* `hasDerivAt_timeDomainLagrangian_E`, `hasDerivAt_timeDomainLagrangian_E_iff`,
  `hasDerivAt_timeDomainLagrangian_H`, `hasDerivAt_timeDomainLagrangian_H_iff`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* Multiplier variations recovering state equations (line 639):
  `hasDerivAt_timeDomainLagrangian_lambda1`, `hasDerivAt_timeDomainLagrangian_lambda1_iff`,
  `hasDerivAt_timeDomainLagrangian_lambda2`, `hasDerivAt_timeDomainLagrangian_lambda2_iff`,
  `hasDerivAt_timeDomainLagrangian_H_adj'`, `hasDerivAt_timeDomainLagrangian_H_adj'_iff`,
  `hasDerivAt_timeDomainLagrangian_E_adj'`, `hasDerivAt_timeDomainLagrangian_E_adj'_iff`.
* `\label{eq:lambda1}` & `\label{eq:lambda2}` (lines 642–647):
  `hasDerivAt_timeDomainLagrangian_E`, `hasDerivAt_timeDomainLagrangian_E_iff`,
  `hasDerivAt_timeDomainLagrangian_H`, `hasDerivAt_timeDomainLagrangian_H_iff`.
-/

public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Private Calculus and Bilinear Helpers -/

section Helpers

private lemma hasDerivAt_affine_zero (c m : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c + τ * m) m 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ * m) m 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const m
  convert (hasDerivAt_const (0 : ℝ) c).fun_add h1 using 1
  simp

private lemma hasDerivAt_quad_zero (c m q : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c + τ * m + τ ^ 2 * q) m 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ c + τ * m) m 0 := hasDerivAt_affine_zero c m
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * q) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const q
  convert h1.fun_add h2 using 1
  ring

private lemma sum_update_pair {α β : Type*} [Fintype α] [Fintype β]
    (a₀ : α) (b₀ : β) (f g : α → β → ℝ)
    (h : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → f a b = g a b) :
    (∑ a : α, ∑ b : β, f a b) - (∑ a : α, ∑ b : β, g a b) = f a₀ b₀ - g a₀ b₀ := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · intro b _ hb; rw [h a₀ b (Or.inr hb), sub_self]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [h a b (Or.inl ha), sub_self]
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

private lemma sum_update_single {α : Type*} [Fintype α]
    (a₀ : α) (f g : α → ℝ) (h : ∀ a, a ≠ a₀ → f a = g a) :
    (∑ a : α, f a) - (∑ a : α, g a) = f a₀ - g a₀ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a₀]
  · intro a _ ha; rw [h a ha, sub_self]
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

private lemma real_smul_vec3C_local (c : ℝ) (v : Vec3C) : c • v = (c : ℂ) • v := by
  ext i; simp [Complex.real_smul]

private lemma complexVecNormSq_sub_smul (u v : Vec3C) (τ : ℝ) :
    complexVecNormSq (u - τ • v) =
      complexVecNormSq u - 2 * τ * Complex.re (hermitianDot u v) +
        τ ^ 2 * complexVecNormSq v := by
  have h1 : (complexVecNormSq (u - τ • v) : ℂ) = hermitianDot (u - τ • v) (u - τ • v) :=
    (hermitianDot_self _).symm
  have hsub : hermitianDot (u - τ • v) (u - τ • v) =
      hermitianDot u u - (τ : ℂ) * hermitianDot u v - (τ : ℂ) * hermitianDot v u +
        (τ : ℂ) ^ 2 * hermitianDot v v := by
    have hs : ∀ x y : Vec3C, hermitianDot (x - y) = fun z ↦ hermitianDot x z - hermitianDot y z :=
      fun x y ↦ by ext z; simp [hermitianDot_def, sub_mul, Finset.sum_sub_distrib]
    have hsr : ∀ x y z : Vec3C, hermitianDot x (y - z) = hermitianDot x y - hermitianDot x z :=
      fun x y z ↦ by simp [hermitianDot_def, mul_sub, Finset.sum_sub_distrib]
    rw [congr_fun (hs u (τ • v)) (u - τ • v), hsr, hsr, real_smul_vec3C_local,
      hermitianDot_smul_right, hermitianDot_smul_left, hermitianDot_smul_left,
      hermitianDot_smul_right, Complex.star_def, Complex.conj_ofReal]
    ring
  have hre := congrArg Complex.re (h1.trans hsub)
  rw [Complex.ofReal_re, hermitianDot_self, hermitianDot_self] at hre
  have hsym : Complex.re (hermitianDot v u) = Complex.re (hermitianDot u v) := by
    rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    show ((τ : ℂ) ^ 2 * (complexVecNormSq v : ℂ)).re = τ ^ 2 * complexVecNormSq v from by
      norm_cast] at hre
  rw [hsym] at hre
  linarith

private lemma hermitianDot_mulVec_conjTranspose (A : Mat3C) (u v : Vec3C) :
    hermitianDot u (A *ᵥ v) = hermitianDot (Aᴴ *ᵥ u) v := by
  simp only [hermitianDot_def, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuousOn_finset_sum_local {X β ι : Type*} [TopologicalSpace X]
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

private lemma continuousOn_hermitianDot_local {X : Type*} [TopologicalSpace X] {u v : X → Vec3C}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ hermitianDot (u x) (v x)) s := by
  simp only [hermitianDot_def]
  refine continuousOn_finset_sum_local Finset.univ fun i _ ↦ ?_
  have hui : ContinuousOn (fun x ↦ u x i) s := (continuous_apply i).comp_continuousOn hu
  have hvi : ContinuousOn (fun x ↦ v x i) s := (continuous_apply i).comp_continuousOn hv
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hui).mul hvi

private lemma continuousOn_dotProductR_local {X : Type*} [TopologicalSpace X] {u v : X → Vec3R}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  simp only [dotProduct]
  exact continuousOn_finset_sum_local Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)

private lemma continuousOn_fictitiousWaveDTFT_real {a b : Vec3R} {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max)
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

end Helpers

/-! ### Multiplier Variations (`line 639`): Recovering State Equations -/

section MultiplierVariations

/-- Directional derivative of `timeDomainLagrangian` with respect to the electric multiplier
$\lambda_1(s_0, k_0)$ (`line 639`). -/
theorem hasDerivAt_timeDomainLagrangian_lambda1 {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₁_cont : ContinuousOn (lambda₁ s₀ k₀) (Set.Icc a b))
    (hE_cont : ContinuousOn (E s₀ k₀) (Set.Icc a b))
    (hE'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → Vec3C} (hδ : ContinuousOn δ (Set.Icc a b)) :
    let res : Vec3R → Vec3C := fun x ↦
      E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (E' s₀ x t))
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₁ s k x + τ • δ x else lambda₁ s k x)
          lambda₂ E_adj' H_adj')
      (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x))) 0 := by
  intro res
  have hres_cont : ContinuousOn res (Set.Icc a b) :=
    hE_cont.sub (continuousOn_fictitiousWaveDTFT_real hT hE'_cont)
  have hint_l : IntegrableOn (fun x ↦ hermitianDot (lambda₁ s₀ k₀ x) (res x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₁_cont hres_cont).integrableOn_Icc
  have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (res x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hδ hres_cont).integrableOn_Icc
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₁ s k x + τ • δ x else lambda₁ s k x)
        lambda₂ E_adj' H_adj' =
      L₀ + τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
    intro τ
    have hdiff := sum_update_pair s₀ k₀
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (if s = s₀ ∧ k = k₀ then lambda₁ s k x + τ • δ x else lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' s x t)))))
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' s x t)))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff
    have hterm :
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x + τ • δ x) (res x)) -
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (res x)) =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
      have hsplit : (fun x ↦ hermitianDot (lambda₁ s₀ k₀ x + τ • δ x) (res x)) =
          fun x ↦ hermitianDot (lambda₁ s₀ k₀ x) (res x) +
            (τ : ℂ) * hermitianDot (δ x) (res x) := by
        ext x
        rw [hermitianDot_add_left, real_smul_vec3C_local, hermitianDot_smul_left,
          Complex.star_def, Complex.conj_ofReal]
      rw [hsplit, integral_add hint_l (hint_δ.const_mul (τ : ℂ)), integral_const_mul,
        Complex.add_re, Complex.re_ofReal_mul]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₁ s k x + τ • δ x else lambda₁ s k x)
        lambda₂ E_adj' H_adj' - L₀ =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
      dsimp [L₀]
      rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
      linarith [hdiff, hterm]
    linarith
  simpa [hL] using hasDerivAt_affine_zero L₀
    (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)))

/-- Stationarity equivalence for $\lambda_1(s_0, k_0)$ (`line 639`): vanishing of the
$\lambda_1$-directional derivative for all continuous boundary-vanishing variations recovers
$E(x, \omega_{k_0}; x_{s_0}) = \mathrm{DTFT}(E'(x, \cdot; x_{s_0}))(\omega_{k_0})$ on $[a, b]$. -/
theorem hasDerivAt_timeDomainLagrangian_lambda1_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₁_cont : ContinuousOn (lambda₁ s₀ k₀) (Set.Icc a b))
    (hE_cont : ContinuousOn (E s₀ k₀) (Set.Icc a b))
    (hE'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₁ s k x + τ • δ x else lambda₁ s k x)
          lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b,
      E s₀ k₀ x = fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (E' s₀ x t))) := by
  let res : Vec3R → Vec3C := fun x ↦
    E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (E' s₀ x t))
  have hres_cont : ContinuousOn res (Set.Icc a b) :=
    hE_cont.sub (continuousOn_fictitiousWaveDTFT_real hT hE'_cont)
  have hiff := integral_box_re_hermitianDot_eq_zero_iff hopen hres_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
        (∫ x in Set.Icc a b, Complex.re (hermitianDot (δ x) (res x))) = 0 := by
      intro δ hδ hbdy
      have hd1 := hasDerivAt_timeDomainLagrangian_lambda1 a b T_max ω₀ hT ω ε μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₁_cont hE_cont
        hE'_cont hδ
      have hd2 := hstat δ hδ hbdy
      have heq : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 :=
        hd1.unique hd2
      have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (res x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hres_cont).integrableOn_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hint_δ
      dsimp at hcomm
      rw [hcomm]
      exact heq
    intro x hx
    exact sub_eq_zero.mp (hiff.mp h0 x hx)
  · intro heq δ hδ _
    have hd1 := hasDerivAt_timeDomainLagrangian_lambda1 a b T_max ω₀ hT ω ε μ χ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₁_cont hE_cont
      hE'_cont hδ
    have hzero : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 := by
      have hint0 : (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [res, sub_eq_zero.mpr (heq x hx)]
      rw [hint0, Complex.zero_re]
    change HasDerivAt _ (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x))) 0 at hd1
    rwa [hzero] at hd1

/-- Directional derivative of `timeDomainLagrangian` with respect to the magnetic multiplier
$\lambda_2(s_0, k_0)$ (`line 639`). -/
theorem hasDerivAt_timeDomainLagrangian_lambda2 {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₂_cont : ContinuousOn (lambda₂ s₀ k₀) (Set.Icc a b))
    (hH_cont : ContinuousOn (H s₀ k₀) (Set.Icc a b))
    (hH'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → Vec3C} (hδ : ContinuousOn δ (Set.Icc a b)) :
    let res : Vec3R → Vec3C := fun x ↦
      H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t))
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₂ s k x + τ • δ x else lambda₂ s k x)
          E_adj' H_adj')
      (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x))) 0 := by
  intro res
  have hres_cont : ContinuousOn res (Set.Icc a b) :=
    hH_cont.sub ((continuousOn_const (c := (mittetMagneticScale (ω k₀) ω₀)⁻¹)).smul
      (continuousOn_fictitiousWaveDTFT_real hT hH'_cont))
  have hint_l : IntegrableOn (fun x ↦ hermitianDot (lambda₂ s₀ k₀ x) (res x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₂_cont hres_cont).integrableOn_Icc
  have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (res x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hδ hres_cont).integrableOn_Icc
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₂ s k x + τ • δ x else lambda₂ s k x)
        E_adj' H_adj' =
      L₀ + τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
    intro τ
    have hdiff := sum_update_pair s₀ k₀
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (if s = s₀ ∧ k = k₀ then lambda₂ s k x + τ • δ x else lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))))
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff
    have hterm :
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x + τ • δ x) (res x)) -
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (res x)) =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
      have hsplit : (fun x ↦ hermitianDot (lambda₂ s₀ k₀ x + τ • δ x) (res x)) =
          fun x ↦ hermitianDot (lambda₂ s₀ k₀ x) (res x) +
            (τ : ℂ) * hermitianDot (δ x) (res x) := by
        ext x
        rw [hermitianDot_add_left, real_smul_vec3C_local, hermitianDot_smul_left,
          Complex.star_def, Complex.conj_ofReal]
      rw [hsplit, integral_add hint_l (hint_δ.const_mul (τ : ℂ)), integral_const_mul,
        Complex.add_re, Complex.re_ofReal_mul]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₂ s k x + τ • δ x else lambda₂ s k x)
        E_adj' H_adj' - L₀ =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) := by
      dsimp [L₀]
      rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
      linarith [hdiff, hterm]
    linarith
  simpa [hL] using hasDerivAt_affine_zero L₀
    (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)))

/-- Stationarity equivalence for $\lambda_2(s_0, k_0)$ (`line 639`): vanishing of the
$\lambda_2$-directional derivative recovers
$H(x, \omega_{k_0}; x_{s_0}) = m(\omega_{k_0}, \omega_0)^{-1}
\mathrm{DTFT}(H'(x, \cdot; x_{s_0}))(\omega_{k_0})$ on $[a, b]$. -/
theorem hasDerivAt_timeDomainLagrangian_lambda2_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₂_cont : ContinuousOn (lambda₂ s₀ k₀) (Set.Icc a b))
    (hH_cont : ContinuousOn (H s₀ k₀) (Set.Icc a b))
    (hH'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then lambda₂ s k x + τ • δ x else lambda₂ s k x)
          E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b,
      H s₀ k₀ x = (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t))) := by
  let res : Vec3R → Vec3C := fun x ↦
    H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
      fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t))
  have hres_cont : ContinuousOn res (Set.Icc a b) :=
    hH_cont.sub ((continuousOn_const (c := (mittetMagneticScale (ω k₀) ω₀)⁻¹)).smul
      (continuousOn_fictitiousWaveDTFT_real hT hH'_cont))
  have hiff := integral_box_re_hermitianDot_eq_zero_iff hopen hres_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
        (∫ x in Set.Icc a b, Complex.re (hermitianDot (δ x) (res x))) = 0 := by
      intro δ hδ hbdy
      have hd1 := hasDerivAt_timeDomainLagrangian_lambda2 a b T_max ω₀ hT ω ε μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₂_cont hH_cont
        hH'_cont hδ
      have hd2 := hstat δ hδ hbdy
      have heq : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 :=
        hd1.unique hd2
      have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (res x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hres_cont).integrableOn_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hint_δ
      dsimp at hcomm
      rw [hcomm]
      exact heq
    intro x hx
    exact sub_eq_zero.mp (hiff.mp h0 x hx)
  · intro heq δ hδ _
    have hd1 := hasDerivAt_timeDomainLagrangian_lambda2 a b T_max ω₀ hT ω ε μ χ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₂_cont hH_cont
      hH'_cont hδ
    have hzero : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 := by
      have hint0 : (∫ x in Set.Icc a b, hermitianDot (δ x) (res x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [res, sub_eq_zero.mpr (heq x hx)]
      rw [hint0, Complex.zero_re]
    change HasDerivAt _ (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (res x))) 0 at hd1
    rwa [hzero] at hd1

/-- Directional derivative of `timeDomainLagrangian` with respect to the time-domain magnetic
multiplier $\underline{H}'(s_0)$ (`line 639`). -/
theorem hasDerivAt_timeDomainLagrangian_H_adj' {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hHadj_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hres_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
        μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → ℝ → Vec3R}
    (hδ : ContinuousOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    let res : Vec3R → ℝ → Vec3R := fun x t ↦
      curl3DR (fun y ↦ E' s₀ y t) x + μ x *ᵥ deriv (H' s₀ x) t - M' s₀ x t
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁ lambda₂ E_adj'
          (fun s x t ↦ if s = s₀ then H_adj' s x t + τ • δ x t else H_adj' s x t))
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2) 0 := by
  intro res
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_h : IntegrableOn (fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (continuousOn_dotProductR_local hHadj_cont hres_cont).integrableOn_compact hcomp
  have hint_δ : IntegrableOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2 ⬝ᵥ res p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (continuousOn_dotProductR_local hδ hres_cont).integrableOn_compact hcomp
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁ lambda₂ E_adj'
        (fun s x t ↦ if s = s₀ then H_adj' s x t + τ • δ x t else H_adj' s x t) =
      L₀ + τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
    intro τ
    have hdiff := sum_update_single s₀
      (fun s ↦ ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        (if s = s₀ then H_adj' s p.1 p.2 + τ • δ p.1 p.2 else H_adj' s p.1 p.2) ⬝ᵥ
          (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2))
      (fun s ↦ ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        H_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff
    have hsplit : (fun p : Vec3R × ℝ ↦ (H_adj' s₀ p.1 p.2 + τ • δ p.1 p.2) ⬝ᵥ res p.1 p.2) =
        fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2 +
          τ * (δ p.1 p.2 ⬝ᵥ res p.1 p.2) := by
      ext p
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hterm :
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          (H_adj' s₀ p.1 p.2 + τ • δ p.1 p.2) ⬝ᵥ res p.1 p.2) -
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          H_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2) =
        τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
      rw [hsplit, integral_add hint_h (hint_δ.const_mul τ), integral_const_mul]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁ lambda₂ E_adj'
        (fun s x t ↦ if s = s₀ then H_adj' s x t + τ • δ x t else H_adj' s x t) - L₀ =
        τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
      calc timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
            lambda₁ lambda₂ E_adj'
            (fun s x t ↦ if s = s₀ then H_adj' s x t + τ • δ x t else H_adj' s x t) - L₀
          = (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
              (if s = s₀ then H_adj' s p.1 p.2 + τ • δ p.1 p.2 else H_adj' s p.1 p.2) ⬝ᵥ
                (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2)) -
            (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
              H_adj' s p.1 p.2 ⬝ᵥ
                (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 -
                  M' s p.1 p.2)) := by
            dsimp [L₀]
            rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
            linarith
        _ = _ := by rw [hdiff]; exact hterm
    linarith
  simpa [hL] using hasDerivAt_affine_zero L₀
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2)

/-- Stationarity equivalence for $\underline{H}'(s_0)$ (`line 639`): vanishing of the
$\underline{H}'$-directional derivative recovers Faraday's law
$\nabla \times E' + \mu \partial_t H' = M'$ on $[a, b] \times [0, T_{\max}]$. -/
theorem hasDerivAt_timeDomainLagrangian_H_adj'_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 < T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hHadj_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H_adj' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hres_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
        μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁ lambda₂ E_adj'
          (fun s x t ↦ if s = s₀ then H_adj' s x t + τ • δ x t else H_adj' s x t)) 0 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' s₀ y t) x + μ x *ᵥ deriv (H' s₀ x) t = M' s₀ x t) := by
  let res : Vec3R → ℝ → Vec3R := fun x t ↦
    curl3DR (fun y ↦ E' s₀ y t) x + μ x *ᵥ deriv (H' s₀ x) t - M' s₀ x t
  have hiff := integral_box_time_dotProduct_eq_zero_iff hopen hT (r := res) hres_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
        (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
          (x i = a i ∨ x i = b i) → δ x t = 0) →
        (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
        (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, res p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      intro δ hδ hbdy h0t hTt
      have hd1 := hasDerivAt_timeDomainLagrangian_H_adj' a b T_max ω₀ ω ε μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ hHadj_cont hres_cont hδ.1
      have hd2 := hstat δ hδ hbdy h0t hTt
      have heq : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          δ p.1 p.2 ⬝ᵥ res p.1 p.2) = 0 := hd1.unique hd2
      have hcomm : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, res p.1 p.2 ⬝ᵥ δ p.1 p.2) =
          ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦
          dotProduct_comm _ _
      rw [hcomm]
      exact heq
    intro x hx t ht
    exact sub_eq_zero.mp (hiff.mp h0 x hx t ht)
  · intro heq δ hδ _ _ _
    have hd1 := hasDerivAt_timeDomainLagrangian_H_adj' a b T_max ω₀ ω ε μ χ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ hHadj_cont hres_cont hδ.1
    have hzero : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        δ p.1 p.2 ⬝ᵥ res p.1 p.2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      simp [res, sub_eq_zero.mpr (heq p.1 hp.1 p.2 hp.2)]
    change HasDerivAt _ (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      δ p.1 p.2 ⬝ᵥ res p.1 p.2) 0 at hd1
    rwa [hzero] at hd1

/-- Directional derivative of `timeDomainLagrangian` with respect to the time-domain electric
multiplier $\underline{E}'(s_0)$ (`line 639`). -/
theorem hasDerivAt_timeDomainLagrangian_E_adj' {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hEadj_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hres_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
        ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → ℝ → Vec3R}
    (hδ : ContinuousOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    let res : Vec3R → ℝ → Vec3R := fun x t ↦
      curl3DR (fun y ↦ H' s₀ y t) x - ε x *ᵥ deriv (E' s₀ x) t - J' s₀ x t
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁ lambda₂
          (fun s x t ↦ if s = s₀ then E_adj' s x t + τ • δ x t else E_adj' s x t)
          H_adj')
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2) 0 := by
  intro res
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_e : IntegrableOn (fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (continuousOn_dotProductR_local hEadj_cont hres_cont).integrableOn_compact hcomp
  have hint_δ : IntegrableOn (fun p : Vec3R × ℝ ↦ δ p.1 p.2 ⬝ᵥ res p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (continuousOn_dotProductR_local hδ hres_cont).integrableOn_compact hcomp
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁ lambda₂
        (fun s x t ↦ if s = s₀ then E_adj' s x t + τ • δ x t else E_adj' s x t)
        H_adj' =
      L₀ + τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
    intro τ
    have hdiff := sum_update_single s₀
      (fun s ↦ ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        (if s = s₀ then E_adj' s p.1 p.2 + τ • δ p.1 p.2 else E_adj' s p.1 p.2) ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
      (fun s ↦ ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
      (fun s hs ↦ by simp [hs])
    simp only [↓reduceIte] at hdiff
    have hsplit : (fun p : Vec3R × ℝ ↦ (E_adj' s₀ p.1 p.2 + τ • δ p.1 p.2) ⬝ᵥ res p.1 p.2) =
        fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2 +
          τ * (δ p.1 p.2 ⬝ᵥ res p.1 p.2) := by
      ext p
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hterm :
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          (E_adj' s₀ p.1 p.2 + τ • δ p.1 p.2) ⬝ᵥ res p.1 p.2) -
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          E_adj' s₀ p.1 p.2 ⬝ᵥ res p.1 p.2) =
        τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
      rw [hsplit, integral_add hint_e (hint_δ.const_mul τ), integral_const_mul]
      ring
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁ lambda₂
        (fun s x t ↦ if s = s₀ then E_adj' s x t + τ • δ x t else E_adj' s x t)
        H_adj' - L₀ =
        τ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 := by
      calc timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
            lambda₁ lambda₂
            (fun s x t ↦ if s = s₀ then E_adj' s x t + τ • δ x t else E_adj' s x t)
            H_adj' - L₀
          = (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
              (if s = s₀ then E_adj' s p.1 p.2 + τ • δ p.1 p.2 else E_adj' s p.1 p.2) ⬝ᵥ
                (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) -
            (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
              E_adj' s p.1 p.2 ⬝ᵥ
                (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 -
                  J' s p.1 p.2)) := by
            dsimp [L₀]
            rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
            linarith
        _ = _ := by rw [hdiff]; exact hterm
    linarith
  simpa [hL] using hasDerivAt_affine_zero L₀
    (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2)

/-- Stationarity equivalence for $\underline{E}'(s_0)$ (`line 639`): vanishing of the
$\underline{E}'$-directional derivative recovers Ampère–Maxwell's law
$\nabla \times H' - \epsilon \partial_t E' = J'$ on $[a, b] \times [0, T_{\max}]$. -/
theorem hasDerivAt_timeDomainLagrangian_E_adj'_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 < T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hEadj_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E_adj' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hres_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' s₀ y p.2) p.1 -
        ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 - J' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
          lambda₁ lambda₂
          (fun s x t ↦ if s = s₀ then E_adj' s x t + τ • δ x t else E_adj' s x t)
          H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ H' s₀ y t) x - ε x *ᵥ deriv (E' s₀ x) t = J' s₀ x t) := by
  let res : Vec3R → ℝ → Vec3R := fun x t ↦
    curl3DR (fun y ↦ H' s₀ y t) x - ε x *ᵥ deriv (E' s₀ x) t - J' s₀ x t
  have hiff := integral_box_time_dotProduct_eq_zero_iff hopen hT (r := res) hres_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
        (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
          (x i = a i ∨ x i = b i) → δ x t = 0) →
        (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
        (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, res p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0 := by
      intro δ hδ hbdy h0t hTt
      have hd1 := hasDerivAt_timeDomainLagrangian_E_adj' a b T_max ω₀ ω ε μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ hEadj_cont hres_cont hδ.1
      have hd2 := hstat δ hδ hbdy h0t hTt
      have heq : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          δ p.1 p.2 ⬝ᵥ res p.1 p.2) = 0 := hd1.unique hd2
      have hcomm : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, res p.1 p.2 ⬝ᵥ δ p.1 p.2) =
          ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, δ p.1 p.2 ⬝ᵥ res p.1 p.2 :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦
          dotProduct_comm _ _
      rw [hcomm]
      exact heq
    intro x hx t ht
    exact sub_eq_zero.mp (hiff.mp h0 x hx t ht)
  · intro heq δ hδ _ _ _
    have hd1 := hasDerivAt_timeDomainLagrangian_E_adj' a b T_max ω₀ ω ε μ χ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ hEadj_cont hres_cont hδ.1
    have hzero : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        δ p.1 p.2 ⬝ᵥ res p.1 p.2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      simp [res, sub_eq_zero.mpr (heq p.1 hp.1 p.2 hp.2)]
    change HasDerivAt _ (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      δ p.1 p.2 ⬝ᵥ res p.1 p.2) 0 at hd1
    rwa [hzero] at hd1

end MultiplierVariations

/-! ### Frequency-Domain Field Variations (`\label{eq:lambda1}`, `\label{eq:lambda2}`) -/

section FrequencyFieldVariations

/-- Directional derivative of `timeDomainLagrangian` with respect to the frequency-domain electric
field $E(s_0, k_0)$ (`\label{eq:lambda1}`, lines 642–644). -/
theorem hasDerivAt_timeDomainLagrangian_E {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₁_cont : ContinuousOn (lambda₁ s₀ k₀) (Set.Icc a b))
    (hE_cont : ContinuousOn (E s₀ k₀) (Set.Icc a b))
    (hE'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → Vec3C} (hδ : ContinuousOn δ (Set.Icc a b)) :
    let adjRes : Vec3R → Vec3C :=
      electricAdjointResidual a b χ (W₁ k₀) (E_obs s₀ k₀) (E s₀ k₀)
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M'
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x)
          H E' H' lambda₁ lambda₂ E_adj' H_adj')
      (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x))) 0 := by
  intro adjRes
  have hres_cont : ContinuousOn
      (fun x ↦ E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀)
        (fun t ↦ realToComplexVec (E' s₀ x t))) (Set.Icc a b) :=
    hE_cont.sub (continuousOn_fictitiousWaveDTFT_real hT hE'_cont)
  have hint_l1 : IntegrableOn
      (fun x ↦ hermitianDot (lambda₁ s₀ k₀ x)
        (E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀)
          (fun t ↦ realToComplexVec (E' s₀ x t)))) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₁_cont hres_cont).integrableOn_Icc
  have hint_lδ : IntegrableOn (fun x ↦ hermitianDot (lambda₁ s₀ k₀ x) (δ x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₁_cont hδ).integrableOn_Icc
  let d : Rec → Vec3C := fun r ↦
    (W₁ k₀ r)ᴴ *ᵥ (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r))
  have hadjRes_cont : ContinuousOn adjRes (Set.Icc a b) := by
    have hfun : adjRes = fun x ↦ ∑ r : Rec, χ r x • d r := by
      ext x; dsimp [adjRes, d]; rw [electricAdjointResidual_def, spatialSensorOpAdjoint_def]
    rw [hfun]
    exact continuousOn_finset_sum_local Finset.univ fun r _ ↦ (hχ r).smul continuousOn_const
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  let q : ℝ := (1 / 2 : ℝ) * ∑ r : Rec,
    complexVecNormSq (W₁ k₀ r *ᵥ spatialSensorOp a b χ δ r)
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M'
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x)
        H E' H' lambda₁ lambda₂ E_adj' H_adj' =
      L₀ + τ * Complex.re (∫ x in Set.Icc a b,
        hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
    intro τ
    have hdiff_misfit := sum_update_pair s₀ k₀
      (fun s k ↦ ∑ r : Rec,
        (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r -
          spatialSensorOp a b χ
            (fun x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x) r)) +
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))))
      (fun s k ↦ ∑ r : Rec,
        (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff_misfit
    have hmisfit_term :
        (∑ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r -
            spatialSensorOp a b χ (fun x ↦ E s₀ k₀ x + τ • δ x) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r)))) -
        (∑ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r)))) =
        -2 * τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) +
          2 * τ ^ 2 * q := by
      rw [← Finset.sum_sub_distrib]
      have hr_term : ∀ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r -
            spatialSensorOp a b χ (fun x ↦ E s₀ k₀ x + τ • δ x) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r))) -
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r))) =
          -2 * τ * Complex.re (hermitianDot (d r) (spatialSensorOp a b χ δ r)) +
            τ ^ 2 * complexVecNormSq (W₁ k₀ r *ᵥ spatialSensorOp a b χ δ r) := by
        intro r
        have hlin : W₁ k₀ r *ᵥ (E_obs s₀ k₀ r -
            spatialSensorOp a b χ (fun x ↦ E s₀ k₀ x + τ • δ x) r) =
            W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r) -
              τ • (W₁ k₀ r *ᵥ spatialSensorOp a b χ δ r) := by
          rw [spatialSensorOp_add_smul hχ hE_cont hδ τ r, sub_add_eq_sub_sub,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [hlin, complexVecNormSq_sub_smul, hermitianDot_mulVec_conjTranspose]
        dsimp [d]
        ring
      simp_rw [hr_term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
      rw [sum_hermitianDot_spatialSensorOp_eq χ hχ δ hδ d]
      dsimp [q, adjRes, d]
      rw [electricAdjointResidual_def]
      ring
    have hdiff_cstr := sum_update_pair s₀ k₀
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          ((if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x) -
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' s x t)))))
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' s x t)))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff_cstr
    have hcstr_term :
        Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₁ s₀ k₀ x)
            ((E s₀ k₀ x + τ • δ x) - fictitiousWaveDTFT T_max ω₀ (ω k₀)
              (fun t ↦ realToComplexVec (E' s₀ x t)))) -
        Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₁ s₀ k₀ x)
            (E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀)
              (fun t ↦ realToComplexVec (E' s₀ x t)))) =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) := by
      have hsplit : (fun x ↦ hermitianDot (lambda₁ s₀ k₀ x)
          ((E s₀ k₀ x + τ • δ x) - fictitiousWaveDTFT T_max ω₀ (ω k₀)
            (fun t ↦ realToComplexVec (E' s₀ x t)))) =
          fun x ↦ hermitianDot (lambda₁ s₀ k₀ x)
            (E s₀ k₀ x - fictitiousWaveDTFT T_max ω₀ (ω k₀)
              (fun t ↦ realToComplexVec (E' s₀ x t))) +
            (τ : ℂ) * hermitianDot (lambda₁ s₀ k₀ x) (δ x) := by
        ext x
        rw [add_sub_right_comm, hermitianDot_add_right, real_smul_vec3C_local,
          hermitianDot_smul_right]
      rw [hsplit, integral_add hint_l1 (hint_lδ.const_mul (τ : ℂ)), integral_const_mul,
        Complex.add_re, Complex.re_ofReal_mul]
      ring
    have hconj_symm :
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) -
          Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) =
        Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x)) := by
      have hint_aδ : IntegrableOn (fun x ↦ hermitianDot (adjRes x) (δ x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hadjRes_cont hδ).integrableOn_Icc
      have hint_δl : IntegrableOn (fun x ↦ hermitianDot (δ x) (lambda₁ s₀ k₀ x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hlambda₁_cont).integrableOn_Icc
      have hint_δa : IntegrableOn (fun x ↦ hermitianDot (δ x) (adjRes x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hadjRes_cont).integrableOn_Icc
      have hpt : (fun x ↦ hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x)) =
          fun x ↦ hermitianDot (δ x) (lambda₁ s₀ k₀ x) - hermitianDot (δ x) (adjRes x) := by
        ext x; simp [hermitianDot_def, mul_sub, Finset.sum_sub_distrib]
      have hre_sym1 :
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) =
          Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₁ s₀ k₀ x)) := by
        have hc1 := Complex.reCLM.integral_comp_comm hint_lδ
        have hc2 := Complex.reCLM.integral_comp_comm hint_δl
        dsimp at hc1 hc2
        rw [← hc1, ← hc2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re]
      have hre_sym2 :
          Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) =
          Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (adjRes x)) := by
        have hc1 := Complex.reCLM.integral_comp_comm hint_aδ
        have hc2 := Complex.reCLM.integral_comp_comm hint_δa
        dsimp at hc1 hc2
        rw [← hc1, ← hc2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re]
      rw [hre_sym1, hre_sym2, hpt, integral_sub hint_δl hint_δa, Complex.sub_re]
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M'
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x)
        H E' H' lambda₁ lambda₂ E_adj' H_adj' - L₀ =
        τ * Complex.re (∫ x in Set.Icc a b,
          hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
      dsimp [L₀]
      rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
      have h1 : (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r -
            spatialSensorOp a b χ
              (fun x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))) -
          (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))) =
          -τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) + τ ^ 2 * q := by
        linarith [hdiff_misfit, hmisfit_term]
      have h2 : ∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₁ s k x)
            ((if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x) -
              fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' s x t)))) -
          ∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₁ s k x)
            (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
              (fun t ↦ realToComplexVec (E' s x t)))) =
          τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) := by
        linarith [hdiff_cstr, hcstr_term]
      calc _ = (-τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) + τ ^ 2 * q) +
              τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) := by
              linarith [h1, h2]
        _ = τ * (Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s₀ k₀ x) (δ x)) -
              Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x))) + τ ^ 2 * q := by
              ring
        _ = τ * Complex.re (∫ x in Set.Icc a b,
              hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
              rw [hconj_symm]
    linarith
  simpa [hL] using hasDerivAt_quad_zero L₀
    (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₁ s₀ k₀ x - adjRes x))) q

/-- **Equation `\label{eq:lambda1}`** (lines 642–644): vanishing of the $E(s_0, k_0)$-directional
derivative of $\mathcal{L}$ for all continuous boundary-vanishing variations is equivalent to
$\lambda_1(x, \omega_{k_0}; x_{s_0}) = R^\dagger \mathbf{W}_1^\dagger \mathbf{W}_1
(E^{\mathrm{obs}} - R E)$ on $[a, b]$. -/
theorem hasDerivAt_timeDomainLagrangian_E_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₁_cont : ContinuousOn (lambda₁ s₀ k₀) (Set.Icc a b))
    (hE_cont : ContinuousOn (E s₀ k₀) (Set.Icc a b))
    (hE'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ E' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M'
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then E s k x + τ • δ x else E s k x)
          H E' H' lambda₁ lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b,
      lambda₁ s₀ k₀ x = electricAdjointResidual a b χ (W₁ k₀) (E_obs s₀ k₀) (E s₀ k₀) x) := by
  let r : Vec3R → Vec3C := fun x ↦
    lambda₁ s₀ k₀ x - electricAdjointResidual a b χ (W₁ k₀) (E_obs s₀ k₀) (E s₀ k₀) x
  have hadjRes_cont : ContinuousOn
      (electricAdjointResidual a b χ (W₁ k₀) (E_obs s₀ k₀) (E s₀ k₀)) (Set.Icc a b) := by
    have hfun : electricAdjointResidual a b χ (W₁ k₀) (E_obs s₀ k₀) (E s₀ k₀) =
        fun x ↦ ∑ r : Rec, χ r x •
          ((W₁ k₀ r)ᴴ *ᵥ (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r))) := by
      ext x; rw [electricAdjointResidual_def, spatialSensorOpAdjoint_def]
    rw [hfun]
    exact continuousOn_finset_sum_local Finset.univ fun r _ ↦ (hχ r).smul continuousOn_const
  have hr_cont : ContinuousOn r (Set.Icc a b) := hlambda₁_cont.sub hadjRes_cont
  have hiff := integral_box_re_hermitianDot_eq_zero_iff hopen hr_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
        (∫ x in Set.Icc a b, Complex.re (hermitianDot (δ x) (r x))) = 0 := by
      intro δ hδ hbdy
      have hd1 := hasDerivAt_timeDomainLagrangian_E a b T_max ω₀ hT ω ε μ χ hχ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₁_cont hE_cont
        hE'_cont hδ
      have hd2 := hstat δ hδ hbdy
      have heq : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 :=
        hd1.unique hd2
      have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (r x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hr_cont).integrableOn_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hint_δ
      dsimp at hcomm
      rw [hcomm]
      exact heq
    intro x hx
    exact sub_eq_zero.mp (hiff.mp h0 x hx)
  · intro heq δ hδ _
    have hd1 := hasDerivAt_timeDomainLagrangian_E a b T_max ω₀ hT ω ε μ χ hχ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₁_cont hE_cont
      hE'_cont hδ
    have hzero : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 := by
      have hint0 : (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [r, sub_eq_zero.mpr (heq x hx)]
      rw [hint0, Complex.zero_re]
    change HasDerivAt _ (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x))) 0 at hd1
    rwa [hzero] at hd1

/-- Directional derivative of `timeDomainLagrangian` with respect to the frequency-domain magnetic
field $H(s_0, k_0)$ (`\label{eq:lambda2}`, lines 645–647). -/
theorem hasDerivAt_timeDomainLagrangian_H {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₂_cont : ContinuousOn (lambda₂ s₀ k₀) (Set.Icc a b))
    (hH_cont : ContinuousOn (H s₀ k₀) (Set.Icc a b))
    (hH'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δ : Vec3R → Vec3C} (hδ : ContinuousOn δ (Set.Icc a b)) :
    let adjRes : Vec3R → Vec3C :=
      magneticAdjointResidual a b χ (W₂ k₀) (H_obs s₀ k₀) (H s₀ k₀)
    HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x)
          E' H' lambda₁ lambda₂ E_adj' H_adj')
      (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x))) 0 := by
  intro adjRes
  have hres_cont : ContinuousOn
      (fun x ↦ H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t)))
      (Set.Icc a b) :=
    hH_cont.sub ((continuousOn_const (c := (mittetMagneticScale (ω k₀) ω₀)⁻¹)).smul
      (continuousOn_fictitiousWaveDTFT_real hT hH'_cont))
  have hint_l2 : IntegrableOn
      (fun x ↦ hermitianDot (lambda₂ s₀ k₀ x)
        (H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
          fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t))))
      (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₂_cont hres_cont).integrableOn_Icc
  have hint_lδ : IntegrableOn (fun x ↦ hermitianDot (lambda₂ s₀ k₀ x) (δ x)) (Set.Icc a b) :=
    (continuousOn_hermitianDot_local hlambda₂_cont hδ).integrableOn_Icc
  let d : Rec → Vec3C := fun r ↦
    (W₂ k₀ r)ᴴ *ᵥ (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r))
  have hadjRes_cont : ContinuousOn adjRes (Set.Icc a b) := by
    have hfun : adjRes = fun x ↦ ∑ r : Rec, χ r x • d r := by
      ext x; dsimp [adjRes, d]; rw [magneticAdjointResidual_def, spatialSensorOpAdjoint_def]
    rw [hfun]
    exact continuousOn_finset_sum_local Finset.univ fun r _ ↦ (hχ r).smul continuousOn_const
  let L₀ : ℝ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
    lambda₁ lambda₂ E_adj' H_adj'
  let q : ℝ := (1 / 2 : ℝ) * ∑ r : Rec,
    complexVecNormSq (W₂ k₀ r *ᵥ spatialSensorOp a b χ δ r)
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x)
        E' H' lambda₁ lambda₂ E_adj' H_adj' =
      L₀ + τ * Complex.re (∫ x in Set.Icc a b,
        hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
    intro τ
    have hdiff_misfit := sum_update_pair s₀ k₀
      (fun s k ↦ ∑ r : Rec,
        (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r -
            spatialSensorOp a b χ
              (fun x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x) r))))
      (fun s k ↦ ∑ r : Rec,
        (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff_misfit
    have hmisfit_term :
        (∑ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r -
              spatialSensorOp a b χ (fun x ↦ H s₀ k₀ x + τ • δ x) r)))) -
        (∑ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r)))) =
        -2 * τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) +
          2 * τ ^ 2 * q := by
      rw [← Finset.sum_sub_distrib]
      have hr_term : ∀ r : Rec,
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r -
              spatialSensorOp a b χ (fun x ↦ H s₀ k₀ x + τ • δ x) r))) -
          (complexVecNormSq (W₁ k₀ r *ᵥ (E_obs s₀ k₀ r - spatialSensorOp a b χ (E s₀ k₀) r)) +
            complexVecNormSq (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r))) =
          -2 * τ * Complex.re (hermitianDot (d r) (spatialSensorOp a b χ δ r)) +
            τ ^ 2 * complexVecNormSq (W₂ k₀ r *ᵥ spatialSensorOp a b χ δ r) := by
        intro r
        have hlin : W₂ k₀ r *ᵥ (H_obs s₀ k₀ r -
            spatialSensorOp a b χ (fun x ↦ H s₀ k₀ x + τ • δ x) r) =
            W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r) -
              τ • (W₂ k₀ r *ᵥ spatialSensorOp a b χ δ r) := by
          rw [spatialSensorOp_add_smul hχ hH_cont hδ τ r, sub_add_eq_sub_sub,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [hlin, complexVecNormSq_sub_smul, hermitianDot_mulVec_conjTranspose]
        dsimp [d]
        ring
      simp_rw [hr_term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
      rw [sum_hermitianDot_spatialSensorOp_eq χ hχ δ hδ d]
      dsimp [q, adjRes, d]
      rw [magneticAdjointResidual_def]
      ring
    have hdiff_cstr := sum_update_pair s₀ k₀
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          ((if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x) -
            (mittetMagneticScale (ω k) ω₀)⁻¹ •
              fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))))
      (fun s k ↦ Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))))
      (fun s k hne ↦ by
        have hif : ¬ (s = s₀ ∧ k = k₀) := fun h ↦ by
          rcases hne with hs | hk
          · exact hs h.1
          · exact hk h.2
        simp [hif])
    simp only [and_self, ↓reduceIte] at hdiff_cstr
    have hcstr_term :
        Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₂ s₀ k₀ x)
            ((H s₀ k₀ x + τ • δ x) - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
              fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t)))) -
        Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₂ s₀ k₀ x)
            (H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
              fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t)))) =
        τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) := by
      have hsplit : (fun x ↦ hermitianDot (lambda₂ s₀ k₀ x)
          ((H s₀ k₀ x + τ • δ x) - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t)))) =
          fun x ↦ hermitianDot (lambda₂ s₀ k₀ x)
            (H s₀ k₀ x - (mittetMagneticScale (ω k₀) ω₀)⁻¹ •
              fictitiousWaveDTFT T_max ω₀ (ω k₀) (fun t ↦ realToComplexVec (H' s₀ x t))) +
            (τ : ℂ) * hermitianDot (lambda₂ s₀ k₀ x) (δ x) := by
        ext x
        rw [add_sub_right_comm, hermitianDot_add_right, real_smul_vec3C_local,
          hermitianDot_smul_right]
      rw [hsplit, integral_add hint_l2 (hint_lδ.const_mul (τ : ℂ)), integral_const_mul,
        Complex.add_re, Complex.re_ofReal_mul]
      ring
    have hconj_symm :
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) -
          Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) =
        Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x)) := by
      have hint_aδ : IntegrableOn (fun x ↦ hermitianDot (adjRes x) (δ x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hadjRes_cont hδ).integrableOn_Icc
      have hint_δl : IntegrableOn (fun x ↦ hermitianDot (δ x) (lambda₂ s₀ k₀ x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hlambda₂_cont).integrableOn_Icc
      have hint_δa : IntegrableOn (fun x ↦ hermitianDot (δ x) (adjRes x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hadjRes_cont).integrableOn_Icc
      have hpt : (fun x ↦ hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x)) =
          fun x ↦ hermitianDot (δ x) (lambda₂ s₀ k₀ x) - hermitianDot (δ x) (adjRes x) := by
        ext x; simp [hermitianDot_def, mul_sub, Finset.sum_sub_distrib]
      have hre_sym1 :
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) =
          Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₂ s₀ k₀ x)) := by
        have hc1 := Complex.reCLM.integral_comp_comm hint_lδ
        have hc2 := Complex.reCLM.integral_comp_comm hint_δl
        dsimp at hc1 hc2
        rw [← hc1, ← hc2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re]
      have hre_sym2 :
          Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) =
          Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (adjRes x)) := by
        have hc1 := Complex.reCLM.integral_comp_comm hint_aδ
        have hc2 := Complex.reCLM.integral_comp_comm hint_δa
        dsimp at hc1 hc2
        rw [← hc1, ← hc2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [← hermitianDot_conj_symm, Complex.star_def, Complex.conj_re]
      rw [hre_sym1, hre_sym2, hpt, integral_sub hint_δl hint_δa, Complex.sub_re]
    have hL_sub : timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E
        (fun s k x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x)
        E' H' lambda₁ lambda₂ E_adj' H_adj' - L₀ =
        τ * Complex.re (∫ x in Set.Icc a b,
          hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
      dsimp [L₀]
      rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
      have h1 : (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r -
              spatialSensorOp a b χ
                (fun x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x) r))) -
          (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))) =
          -τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) + τ ^ 2 * q := by
        linarith [hdiff_misfit, hmisfit_term]
      have h2 : ∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₂ s k x)
            ((if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x) -
              (mittetMagneticScale (ω k) ω₀)⁻¹ •
                fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))) -
          ∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
          hermitianDot (lambda₂ s k x)
            (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
              fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))) =
          τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) := by
        linarith [hdiff_cstr, hcstr_term]
      calc _ = (-τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x)) + τ ^ 2 * q) +
              τ * Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) := by
              linarith [h1, h2]
        _ = τ * (Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s₀ k₀ x) (δ x)) -
              Complex.re (∫ x in Set.Icc a b, hermitianDot (adjRes x) (δ x))) + τ ^ 2 * q := by
              ring
        _ = τ * Complex.re (∫ x in Set.Icc a b,
              hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x)) + τ ^ 2 * q := by
              rw [hconj_symm]
    linarith
  simpa [hL] using hasDerivAt_quad_zero L₀
    (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (lambda₂ s₀ k₀ x - adjRes x))) q

/-- **Equation `\label{eq:lambda2}`** (lines 645–647): vanishing of the $H(s_0, k_0)$-directional
derivative of $\mathcal{L}$ for all continuous boundary-vanishing variations is equivalent to
$\lambda_2(x, \omega_{k_0}; x_{s_0}) = R^\dagger \mathbf{W}_2^\dagger \mathbf{W}_2
(H^{\mathrm{obs}} - R H)$ on $[a, b]$. -/
theorem hasDerivAt_timeDomainLagrangian_H_iff {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src) (k₀ : Fin N_ω)
    (hlambda₂_cont : ContinuousOn (lambda₂ s₀ k₀) (Set.Icc a b))
    (hH_cont : ContinuousOn (H s₀ k₀) (Set.Icc a b))
    (hH'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ H' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E
          (fun s k x ↦ if s = s₀ ∧ k = k₀ then H s k x + τ • δ x else H s k x)
          E' H' lambda₁ lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b,
      lambda₂ s₀ k₀ x = magneticAdjointResidual a b χ (W₂ k₀) (H_obs s₀ k₀) (H s₀ k₀) x) := by
  let r : Vec3R → Vec3C := fun x ↦
    lambda₂ s₀ k₀ x - magneticAdjointResidual a b χ (W₂ k₀) (H_obs s₀ k₀) (H s₀ k₀) x
  have hadjRes_cont : ContinuousOn
      (magneticAdjointResidual a b χ (W₂ k₀) (H_obs s₀ k₀) (H s₀ k₀)) (Set.Icc a b) := by
    have hfun : magneticAdjointResidual a b χ (W₂ k₀) (H_obs s₀ k₀) (H s₀ k₀) =
        fun x ↦ ∑ r : Rec, χ r x •
          ((W₂ k₀ r)ᴴ *ᵥ (W₂ k₀ r *ᵥ (H_obs s₀ k₀ r - spatialSensorOp a b χ (H s₀ k₀) r))) := by
      ext x; rw [magneticAdjointResidual_def, spatialSensorOpAdjoint_def]
    rw [hfun]
    exact continuousOn_finset_sum_local Finset.univ fun r _ ↦ (hχ r).smul continuousOn_const
  have hr_cont : ContinuousOn r (Set.Icc a b) := hlambda₂_cont.sub hadjRes_cont
  have hiff := integral_box_re_hermitianDot_eq_zero_iff hopen hr_cont
  constructor
  · intro hstat
    have h0 : ∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
        (∫ x in Set.Icc a b, Complex.re (hermitianDot (δ x) (r x))) = 0 := by
      intro δ hδ hbdy
      have hd1 := hasDerivAt_timeDomainLagrangian_H a b T_max ω₀ hT ω ε μ χ hχ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₂_cont hH_cont
        hH'_cont hδ
      have hd2 := hstat δ hδ hbdy
      have heq : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 :=
        hd1.unique hd2
      have hint_δ : IntegrableOn (fun x ↦ hermitianDot (δ x) (r x)) (Set.Icc a b) :=
        (continuousOn_hermitianDot_local hδ hr_cont).integrableOn_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hint_δ
      dsimp at hcomm
      rw [hcomm]
      exact heq
    intro x hx
    exact sub_eq_zero.mp (hiff.mp h0 x hx)
  · intro heq δ hδ _
    have hd1 := hasDerivAt_timeDomainLagrangian_H a b T_max ω₀ hT ω ε μ χ hχ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ k₀ hlambda₂_cont hH_cont
      hH'_cont hδ
    have hzero : Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 := by
      have hint0 : (∫ x in Set.Icc a b, hermitianDot (δ x) (r x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [r, sub_eq_zero.mpr (heq x hx)]
      rw [hint0, Complex.zero_re]
    change HasDerivAt _ (Complex.re (∫ x in Set.Icc a b, hermitianDot (δ x) (r x))) 0 at hd1
    rwa [hzero] at hd1

end FrequencyFieldVariations

end Papers.arxiv_2211_16665
