/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00329.ContinuumModel

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuum Active-Particle Swarm Model: First-Order Gateaux Linearization

First-order Gateaux linearization of the nonlinear continuum PDE system around uniform steady
states `(ρ₀, Ω₀)` (`‖Ω₀‖ = 1`) from Section 4.1 of `arXiv:2206.00329v1` under standard Lean
axioms, together with the bridge from smooth real first-order solutions to `IsLinearizedSolution`.

## Main declarations

* `Papers.arxiv_2206_00329.inner_eq_zero_of_unit_perturbation`
* `Papers.arxiv_2206_00329.hasDerivAt_hessianDet_perturbation`,
  `hasDerivAt_obstacleDensity_expansion`, `hasDerivAt_obstacleDensity_perturbation`
* `Papers.arxiv_2206_00329.hasDerivAt_continuum_mass_perturbation`,
  `hasDerivAt_continuum_orient_perturbation`
* `Papers.arxiv_2206_00329.isLinearizedSolution_ofReal_of_firstOrder_zero`,
  `gradient_spatialConvReal_obstacleDensity_eq`

## Source correspondence

* `arXiv:2206.00329v1` (`main.tex`), Section 4.1, `\eqref{eq:perturbation}`–`\eqref{eq:linNorm}`,
  lines 556–572.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Complex Set Filter Function
open scoped RealInnerProductSpace Laplacian Topology ContDiff

namespace Papers.arxiv_2206_00329

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev e₂ (j : Fin 2) : E2 := EuclideanSpace.single j 1
private noncomputable abbrev ex (j : Fin 2) : E2 × ℝ := (e₂ j, 0)
private noncomputable abbrev et : E2 × ℝ := (0, 1)

section FirstOrderLinearization

private theorem cd_x {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E2 → ℝ → G}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (x : E2) : ContDiff ℝ ∞ (F x) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private theorem cd_y {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E2 → ℝ → G}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (t : ℝ) : ContDiff ℝ ∞ (fun y ↦ F y t) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

private theorem cont_slice {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (s : ℝ) :
    Continuous (fun y ↦ F y s) := (cd_y hF s).continuous

private theorem spatialConvReal_eq_integral_sub (ρ : E2 → ℝ → ℝ) (ϕ : E2 → ℝ) (x : E2) (t : ℝ) :
    spatialConvReal ρ ϕ x t = ∫ w : E2, ρ (x - w) t * ϕ w := by
  rw [spatialConvReal_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  simpa [sub_sub_cancel] using
    integral_sub_left_eq_self (fun w : E2 ↦ ρ (x - w) t * ϕ w) x (μ := volume)

private theorem spatialConv_ofReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ}
    (hF : ∀ t, Continuous fun y ↦ F y t) (x : E2) (t : ℝ) :
    spatialConv (fun y s ↦ (F y s : ℂ)) ϕ x t = (spatialConvReal F ϕ x t : ℂ) := by
  rw [spatialConv_def, MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.mul_apply']
  have hsub := integral_sub_left_eq_self (fun w : E2 ↦ (F (x - w) t : ℂ) * (ϕ w : ℂ)) x
    (μ := volume)
  simp only [sub_sub_cancel] at hsub; rw [hsub, spatialConvReal_eq_integral_sub]
  have hint : Integrable (fun w : E2 ↦ F (x - w) t * ϕ w) volume :=
    (((hF t).comp (continuous_const.sub continuous_id)).mul
      hϕ_cont).integrable_of_hasCompactSupport hϕ_supp.mul_left
  rw [show (fun w : E2 ↦ (F (x - w) t : ℂ) * (ϕ w : ℂ)) =
      fun w ↦ Complex.ofRealCLM (F (x - w) t * ϕ w) from
    funext fun w ↦ by simp [Complex.ofRealCLM_apply],
    Complex.ofRealCLM.integral_comp_comm hint]; rfl

/-- Differentiating `‖Ω_β β x t‖ = 1` at `β = 0` along any curve through `Ω₀` with tangent
`Ω₁ x t` yields `⟪Ω₀, Ω₁ x t⟫ = 0` and `Ω₀ · Ω₁(x, t) = 0`. -/
theorem inner_eq_zero_of_unit_perturbation
    (Ω_β : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (Ω₀ : EuclideanSpace ℝ (Fin 2))
    (Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hunit : ∀ β : ℝ, ‖Ω_β β x t‖ = 1) (h0 : Ω_β 0 x t = Ω₀)
    (hd : HasDerivAt (fun β ↦ Ω_β β x t) (Ω₁ x t) 0) :
    ⟪Ω₀, Ω₁ x t⟫ = 0 ∧ dotComplex Ω₀ (fun j ↦ (Ω₁ x t j : ℂ)) = 0 := by
  have hd_inner : HasDerivAt (fun β ↦ ⟪Ω_β β x t, Ω_β β x t⟫)
      (⟪Ω₀, Ω₁ x t⟫ + ⟪Ω₁ x t, Ω₀⟫) 0 := by have h := hd.inner ℝ hd; rwa [h0] at h
  rw [show (fun β : ℝ ↦ ⟪Ω_β β x t, Ω_β β x t⟫) = fun _ ↦ (1 : ℝ) from
    funext fun β ↦ by rw [real_inner_self_eq_norm_sq, hunit β, one_pow]] at hd_inner
  have horth : ⟪Ω₀, Ω₁ x t⟫ = 0 := by
    linarith [hd_inner.unique (hasDerivAt_const 0 1), real_inner_comm Ω₀ (Ω₁ x t)]
  exact ⟨horth, by rw [dotComplex_ofReal, horth, Complex.ofReal_zero]⟩

private theorem laplacian_const_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c₀ : F) (β : ℝ) (g : E2 → F) (x : E2) : Δ (fun y ↦ c₀ + β • g y) x = β • Δ g x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    show fderiv ℝ (fun y ↦ c₀ + β • g y) = fderiv ℝ (β • g) from
      funext fun y ↦ by rw [fderiv_const_add]; rfl,
    TauCeti.fderiv_fderiv_const_smul, map_smul]

private theorem laplacian_const_add_mul (c₀ β : ℝ) (g : E2 → ℝ) (x : E2) :
    Δ (fun y ↦ c₀ + β * g y) x = β * Δ g x := laplacian_const_add_smul c₀ β g x

private theorem hessianDet_const_add_mul (c₀ β : ℝ) (f : E2 → ℝ) (x : E2) :
    hessianDet (fun y ↦ c₀ + β * f y) x = β ^ 2 * hessianDet f x := by
  have hs : ∀ i j : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ c₀ + β * f z) y (e₂ i)) x (e₂ j) =
      β * fderiv ℝ (fun y ↦ fderiv ℝ f y (e₂ i)) x (e₂ j) := fun i j ↦ by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ c₀ + β * f z) y (e₂ i)) =
      (β • fun y ↦ fderiv ℝ f y (e₂ i)) from funext fun y ↦ by
      rw [fderiv_const_add]; change fderiv ℝ (β • f) y _ = _; rw [fderiv_const_smul_field]; rfl]
    rw [fderiv_const_smul_field]; rfl
  rw [hessianDet_def, hessianDet_def, hs 0 0, hs 1 1, hs 0 1, hs 1 0]; ring

/-- The Monge–Ampère Hessian determinant around a spatially constant base `c₀` vanishes to first
order at `β = 0`. -/
theorem hasDerivAt_hessianDet_perturbation (c₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun β : ℝ ↦ hessianDet (fun y ↦ c₀ + β * f y) x) 0 0 := by
  rw [funext fun β ↦ hessianDet_const_add_mul c₀ β f x]
  simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (hessianDet f x))

/-- Differentiating the truncated obstacle-density expansion around a constant base `c₀` at
`β = 0` eliminates the quadratic Monge–Ampère term. -/
theorem hasDerivAt_obstacleDensity_expansion (κ η c₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (fun β : ℝ ↦ 1 + (1 / κ) * Δ (fun y ↦ c₀ + β * f y s) x +
        (1 / κ ^ 2) * hessianDet (fun y ↦ c₀ + β * f y s) x -
        (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun y ↦ c₀ + β * f y τ) x) s)
      ((1 / κ) * Δ (fun y ↦ f y s) x - (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun y ↦ f y τ) x) s) 0 := by
  have hd := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const
    ((1 / κ) * Δ (fun y ↦ f y s) x - (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun y ↦ f y τ) x) s))).add
    ((hasDerivAt_hessianDet_perturbation c₀ (fun y ↦ f y s) x).const_mul (1 / κ ^ 2)))
  convert hd using 1
  · ext β; simp only [Pi.add_apply, id_eq]
    simp_rw [laplacian_const_add_mul c₀ β]; rw [deriv_const_mul_field]; ring
  · simp

private theorem spatialConvReal_add_smooth {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {f g : E2 → ℝ → ℝ}
    (hf : ∀ s, Continuous (fun y ↦ f y s)) (hg : ∀ s, Continuous (fun y ↦ g y s))
    (c₁ c₂ : ℝ) (y : E2) (s : ℝ) :
    spatialConvReal (fun z τ ↦ c₁ * f z τ + c₂ * g z τ) ϕ y s =
      c₁ * spatialConvReal f ϕ y s + c₂ * spatialConvReal g ϕ y s := by
  simp_rw [spatialConvReal_eq_integral_sub, show ∀ w, (c₁ * f (y - w) s + c₂ * g (y - w) s) * ϕ w
      = c₁ * (f (y - w) s * ϕ w) + c₂ * (g (y - w) s * ϕ w) from fun _ ↦ by ring]
  rw [integral_add (f := fun w ↦ c₁ * (f (y - w) s * ϕ w)) (g := fun w ↦ c₂ * (g (y - w) s * ϕ w))
    (((((hf s).comp (continuous_const.sub continuous_id)).mul
      hϕ_cont).integrable_of_hasCompactSupport hϕ_supp.mul_left).const_mul c₁)
    (((((hg s).comp (continuous_const.sub continuous_id)).mul
      hϕ_cont).integrable_of_hasCompactSupport hϕ_supp.mul_left).const_mul c₂),
    integral_const_mul, integral_const_mul]

private theorem spatialConvReal_const_add_mul {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) (ρ₀ β : ℝ) {f : E2 → ℝ → ℝ}
    (hf : ∀ s, Continuous (fun y ↦ f y s)) (y : E2) (s : ℝ) :
    spatialConvReal (fun z τ ↦ ρ₀ + β * f z τ) ϕ y s =
      ρ₀ * (∫ w, ϕ w) + β * spatialConvReal f ϕ y s := by
  have h1 := spatialConvReal_add_smooth hϕ_cont hϕ_supp (f := fun _ _ ↦ (1 : ℝ)) (g := f)
    (fun _ ↦ continuous_const) hf ρ₀ β y s
  simp only [mul_one] at h1; simpa [spatialConvReal_eq_integral_sub] using h1

/-- Differentiating `obstacleDensity` along `ρ₀ + β * ρ₁` at `β = 0` yields
`(1 / κ) Δ ρ̄₁ - (η / κ²) ∂_t Δ ρ̄₁`. -/
theorem hasDerivAt_obstacleDensity_perturbation (κ η ρ₀ : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ₁ : ∀ s, Continuous (fun y ↦ ρ₁ y s))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun β : ℝ ↦ obstacleDensity κ η ϕ (fun y s ↦ ρ₀ + β * ρ₁ y s) x t)
      ((1 / κ) * Δ (fun y ↦ spatialConvReal ρ₁ ϕ y t) x -
        (η / κ ^ 2) * deriv (fun s ↦ Δ (fun y ↦ spatialConvReal ρ₁ ϕ y s) x) t) 0 := by
  convert hasDerivAt_obstacleDensity_expansion κ η (ρ₀ * ∫ w, ϕ w)
    (spatialConvReal ρ₁ ϕ) x t using 1
  ext β; rw [obstacleDensity_def]; simp_rw [spatialConvReal_const_add_mul hϕ_cont hϕ_supp ρ₀ β hρ₁]

private theorem contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ f p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private noncomputable def pderivD (v : E2 × ℝ) (F : E2 → ℝ → ℝ) : E2 → ℝ → ℝ :=
  fun x t ↦ fderiv ℝ (Function.uncurry F) (x, t) v

private theorem uncurry_pderivD (v : E2 × ℝ) (F : E2 → ℝ → ℝ) :
    Function.uncurry (pderivD v F) = fun p ↦ fderiv ℝ (Function.uncurry F) p v :=
  funext fun ⟨_, _⟩ ↦ rfl

private theorem contDiff_pderivD {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (v : E2 × ℝ) : ContDiff ℝ ∞ (Function.uncurry (pderivD v F)) :=
  uncurry_pderivD v F ▸ contDiff_fderiv_apply hF v

private theorem hasFDerivAt_uncurry_spatialConvReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (p₀ : E2 × ℝ) :
    HasFDerivAt (Function.uncurry (spatialConvReal F ϕ))
      (∫ w : E2, ϕ w • fderiv ℝ (Function.uncurry F) (p₀ - (w, 0))) p₀ := by
  let G : (E2 × ℝ) → E2 → ℝ := fun p w ↦ Function.uncurry F (p.1 - w, p.2) * ϕ w
  have hG_hd : ∀ p w, HasFDerivAt (fun q ↦ G q w)
      (ϕ w • fderiv ℝ (Function.uncurry F) (p - (w, 0))) p := fun p w ↦ by
    convert ((hF.differentiable one_ne_zero (p - (w, 0))).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const (w, 0))).mul_const (ϕ w) using 1
    · ext q; simp [G, Prod.sub_def]
    · apply ContinuousLinearMap.ext; intro v; simp
  have hD := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume) (F := G)
    (x₀ := p₀) (u := univ) univ_mem (k := tsupport ϕ) (s := tsupport ϕ) hϕ_supp
    hϕ_supp.measurableSet hϕ_supp.measure_lt_top.ne Subset.rfl
    (((hF.continuous.comp ((continuous_fst.fst.sub continuous_snd).prodMk
      continuous_fst.snd)).mul (hϕ_cont.comp continuous_snd)).continuousOn)
    (fun w _ p _ ↦ (hG_hd p w).differentiableAt.differentiableWithinAt)
    (((hϕ_cont.comp continuous_snd).smul ((hF.continuous_fderiv one_ne_zero).comp
      (continuous_fst.sub (continuous_snd.prodMk continuous_const)))).continuousOn.congr
        fun pw _ ↦ (hG_hd pw.1 pw.2).fderiv)
  have hint_eq : (∫ w in tsupport ϕ, fderiv ℝ (fun q ↦ G q w) p₀) =
      ∫ w : E2, ϕ w • fderiv ℝ (Function.uncurry F) (p₀ - (w, 0)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      rw [(hG_hd p₀ w).fderiv, image_eq_zero_of_notMem_tsupport (f := ϕ) hw, zero_smul]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ (hG_hd p₀ w).fderiv)
  have heq : Function.uncurry (spatialConvReal F ϕ) = fun p ↦ ∫ w in tsupport ϕ, G p w := by
    ext ⟨y, t⟩; rw [Function.uncurry_apply_pair, spatialConvReal_eq_integral_sub,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := ϕ) hw]]; rfl
  rwa [← heq, hint_eq] at hD

private theorem fderiv_uncurry_spatialConvReal_apply {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (p v : E2 × ℝ) :
    fderiv ℝ (Function.uncurry (spatialConvReal F ϕ)) p v =
      spatialConvReal (fun z s ↦ fderiv ℝ (Function.uncurry F) (z, s) v) ϕ p.1 p.2 := by
  rw [(hasFDerivAt_uncurry_spatialConvReal hϕ_cont hϕ_supp hF p).fderiv,
    spatialConvReal_eq_integral_sub]
  have hint : Integrable (fun w ↦ ϕ w • fderiv ℝ (Function.uncurry F) (p - (w, 0))) volume :=
    (hϕ_cont.smul ((hF.continuous_fderiv one_ne_zero).comp ((continuous_const (y := p)).sub
      ((continuous_id (X := E2)).prodMk
        (continuous_const (y := (0 : ℝ))))))).integrable_of_hasCompactSupport
      hϕ_supp.smul_right
  refine (((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint).symm).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_))
  simp [show p - (w, 0) = (p.1 - w, p.2) from Prod.ext rfl (sub_zero p.2), mul_comm]

private theorem contDiff_uncurry_spatialConvReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (spatialConvReal F ϕ)) := by
  rw [contDiff_infty]; intro n
  induction n generalizing F with
  | zero => simpa using continuous_iff_continuousAt.mpr fun p ↦
      (hasFDerivAt_uncurry_spatialConvReal hϕ_cont hϕ_supp (hF.of_le (by simp)) p).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hasFDerivAt_uncurry_spatialConvReal hϕ_cont hϕ_supp
      (hF.of_le (by simp)) p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (Function.uncurry (spatialConvReal F ϕ)) =
        fun p ↦ Function.uncurry (spatialConvReal (pderivD (ex 0) F) ϕ) p •
            ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) +
          Function.uncurry (spatialConvReal (pderivD (ex 1) F) ϕ) p •
            ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) +
          Function.uncurry (spatialConvReal (pderivD et F) ϕ) p •
            (ContinuousLinearMap.snd ℝ E2 ℝ) from
      funext fun p ↦ ContinuousLinearMap.ext fun w ↦ by
        have hw : w = w.1 0 • ex 0 + w.1 1 • ex 1 + w.2 • et :=
          Prod.ext (by ext j; fin_cases j <;> simp) (by simp)
        have hval : ∀ v, Function.uncurry (spatialConvReal (pderivD v F) ϕ) p =
            fderiv ℝ (Function.uncurry (spatialConvReal F ϕ)) p v := fun v ↦
          (fderiv_uncurry_spatialConvReal_apply hϕ_cont hϕ_supp (hF.of_le (by simp)) p v).symm
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hval]
        conv_lhs => rw [hw]
        rw [map_add, map_add, map_smul, map_smul, map_smul]; simp [mul_comm]]
    exact (((ih (contDiff_pderivD hF (ex 0))).smul contDiff_const).add
      ((ih (contDiff_pderivD hF (ex 1))).smul contDiff_const)).add
      ((ih (contDiff_pderivD hF et)).smul contDiff_const)

private theorem pderivD_comm {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (u v : E2 × ℝ) : pderivD u (pderivD v F) = pderivD v (pderivD u F) := by
  ext y s; simp only [pderivD]; rw [uncurry_pderivD, uncurry_pderivD]
  exact TauCeti.fderiv_fderiv_apply_comm (x := (y, s)) hF.contDiffAt (by simp) v u

private theorem pderivD_spatialConvReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (v : E2 × ℝ) : pderivD v (spatialConvReal F ϕ) = spatialConvReal (pderivD v F) ϕ := by
  ext y s; simp only [pderivD]
  rw [fderiv_uncurry_spatialConvReal_apply hϕ_cont hϕ_supp (hF.of_le (by simp)) (y, s) v]; rfl

private theorem pderivD_e {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (j : Fin 2) (x : E2) (t : ℝ) : fderiv ℝ (fun y ↦ F y t) x (e₂ j) = pderivD (ex j) F x t := by
  have h := (((hF.differentiable (by simp) (x, t)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)))).fderiv
  rw [show (Function.uncurry F ∘ fun z ↦ (id z, t)) = fun z ↦ F z t from funext fun _ ↦ rfl]
    at h; simpa [pderivD] using DFunLike.congr_fun h (e₂ j)

private theorem pderivD_e_fn {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (j : Fin 2) (s : ℝ) :
    (fun y ↦ fderiv ℝ (fun z ↦ F z s) y (e₂ j)) = fun y ↦ pderivD (ex j) F y s :=
  funext fun y ↦ pderivD_e hF j y s

private theorem pderivD_t {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (x : E2) (t : ℝ) : deriv (F x) t = pderivD et F x t := by
  have h := ((hF.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
    (((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).hasDerivAt)).deriv
  rw [show (Function.uncurry F ∘ Prod.mk x) = F x from funext fun _ ↦ rfl] at h
  simpa [pderivD] using h

private theorem contDiff_deriv_t {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun q s ↦ deriv (F q) s) := by
  rw [show Function.uncurry (fun q s ↦ deriv (F q) s) = Function.uncurry (pderivD et F) from
    funext fun ⟨q, s⟩ ↦ pderivD_t hF q s]; exact contDiff_pderivD hF et

private theorem laplacian_eq_pderivD {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (x : E2) (t : ℝ) : Δ (fun y ↦ F y t) x =
      pderivD (ex 0) (pderivD (ex 0) F) x t + pderivD (ex 1) (pderivD (ex 1) F) x t := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    ((((cd_y hF t).of_le (m := 2) (by simp)).contDiffAt.hasFDerivAt_fderiv
      le_rfl).differentiableAt), Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, pderivD_e_fn hF 0 t, pderivD_e_fn hF 1 t]
  rw [pderivD_e (contDiff_pderivD hF _) 0 x t, pderivD_e (contDiff_pderivD hF _) 1 x t]

private theorem contDiff_laplacian_space {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun z s ↦ Δ (fun q ↦ F q s) z) := by
  rw [show Function.uncurry (fun z s ↦ Δ (fun q ↦ F q s) z) =
      Function.uncurry (pderivD (ex 0) (pderivD (ex 0) F)) +
      Function.uncurry (pderivD (ex 1) (pderivD (ex 1) F)) from
    funext fun ⟨z, s⟩ ↦ laplacian_eq_pderivD hF z s]
  exact (contDiff_pderivD (contDiff_pderivD hF _) _).add
    (contDiff_pderivD (contDiff_pderivD hF _) _)

private theorem contDiff_hessianDet_space {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry fun z s ↦ hessianDet (fun q ↦ F q s) z) := by
  have h0 := contDiff_pderivD hF (ex 0); have h1 := contDiff_pderivD hF (ex 1)
  rw [show Function.uncurry (fun z s ↦ hessianDet (fun q ↦ F q s) z) = fun p ↦
      Function.uncurry (pderivD (ex 0) (pderivD (ex 0) F)) p *
      Function.uncurry (pderivD (ex 1) (pderivD (ex 1) F)) p -
      Function.uncurry (pderivD (ex 1) (pderivD (ex 0) F)) p *
      Function.uncurry (pderivD (ex 0) (pderivD (ex 1) F)) p from funext fun ⟨z, s⟩ ↦ by
      simp only [Function.uncurry_apply_pair, hessianDet_def, pderivD_e_fn hF 0 s,
        pderivD_e_fn hF 1 s, pderivD_e h0 0 z s, pderivD_e h0 1 z s, pderivD_e h1 0 z s,
        pderivD_e h1 1 z s]]
  exact ((contDiff_pderivD h0 _).mul (contDiff_pderivD h1 _)).sub
    ((contDiff_pderivD h0 _).mul (contDiff_pderivD h1 _))

private theorem deriv_spatialConvReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (y : E2) (t : ℝ) : deriv (fun s ↦ spatialConvReal F ϕ y s) t =
      spatialConvReal (fun z s ↦ deriv (F z) s) ϕ y t := by
  rw [pderivD_t (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hF) y t,
    pderivD_spatialConvReal hϕ_cont hϕ_supp hF et]; congr 1; ext z s; exact (pderivD_t hF z s).symm

private theorem laplacian_spatialConvReal {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {F : E2 → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (x : E2) (t : ℝ) : Δ (fun y ↦ spatialConvReal F ϕ y t) x =
      spatialConvReal (fun z s ↦ Δ (fun q ↦ F q s) z) ϕ x t := by
  rw [laplacian_eq_pderivD (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hF),
    pderivD_spatialConvReal hϕ_cont hϕ_supp hF (ex 0),
    pderivD_spatialConvReal hϕ_cont hϕ_supp (contDiff_pderivD hF (ex 0)) (ex 0),
    pderivD_spatialConvReal hϕ_cont hϕ_supp hF (ex 1),
    pderivD_spatialConvReal hϕ_cont hϕ_supp (contDiff_pderivD hF (ex 1)) (ex 1)]
  have hsum := spatialConvReal_add_smooth hϕ_cont hϕ_supp
    (cont_slice (contDiff_pderivD (contDiff_pderivD hF (ex 0)) (ex 0)))
    (cont_slice (contDiff_pderivD (contDiff_pderivD hF (ex 1)) (ex 1))) 1 1 x t
  simp only [one_mul] at hsum; rw [← hsum]; congr 1; ext z s; rw [laplacian_eq_pderivD hF]

private theorem deriv_laplacian_comm {F : E2 → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (y : E2) (t : ℝ) :
    deriv (fun s ↦ Δ (fun z ↦ F z s) y) t = Δ (fun z ↦ deriv (F z) t) y := by
  have hd0 : DifferentiableAt ℝ (pderivD (ex 0) (pderivD (ex 0) F) y) t :=
    (cd_x (contDiff_pderivD (contDiff_pderivD hF _) _) y).differentiable (by simp) t
  have hd1 : DifferentiableAt ℝ (pderivD (ex 1) (pderivD (ex 1) F) y) t :=
    (cd_x (contDiff_pderivD (contDiff_pderivD hF _) _) y).differentiable (by simp) t
  simp_rw [laplacian_eq_pderivD hF]
  rw [show (fun s ↦ pderivD (ex 0) (pderivD (ex 0) F) y s + pderivD (ex 1) (pderivD (ex 1) F) y s)
      = pderivD (ex 0) (pderivD (ex 0) F) y + pderivD (ex 1) (pderivD (ex 1) F) y from rfl,
    deriv_add hd0 hd1, show (fun z ↦ deriv (F z) t) = fun z ↦ pderivD et F z t from
      funext fun z ↦ pderivD_t hF z t, laplacian_eq_pderivD (contDiff_pderivD hF et),
    pderivD_t (contDiff_pderivD (contDiff_pderivD hF (ex 0)) _) y t,
    pderivD_t (contDiff_pderivD (contDiff_pderivD hF (ex 1)) _) y t,
    pderivD_comm (contDiff_pderivD hF _) et _, pderivD_comm hF et _,
    pderivD_comm (contDiff_pderivD hF _) et _, pderivD_comm hF et _]

private theorem gradient_apply_eq_fderiv (h : E2 → ℝ) (y : E2) (j : Fin 2) :
    gradient h y j = fderiv ℝ h y (e₂ j) := by
  rw [show gradient h y j = ⟪gradient h y, e₂ j⟫ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp]
  exact InnerProductSpace.toDual_symm_apply

private theorem gradient_const_add_mul (c₀ β : ℝ) (h : E2 → ℝ) (y : E2) :
    gradient (fun z ↦ c₀ + β * h z) y = β • gradient h y := by
  ext j; rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    fderiv_const_add]
  change fderiv ℝ (β • h) y (e₂ j) = _; rw [fderiv_const_smul_field]; simp

private theorem contDiff_gradient {h : E2 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (gradient h) := by
  rw [contDiff_piLp]; intro j
  rw [funext fun y ↦ gradient_apply_eq_fderiv h y j]; exact contDiff_fderiv_apply hh _

private theorem spatialDivReal_gradient_eq_laplacian {h : E2 → ℝ} {x : E2}
    (hh : ContDiffAt ℝ 2 h x) : spatialDivReal (gradient h) x = Δ h x := by
  rw [spatialDivReal_def, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin 2) ℝ) ((hh.hasFDerivAt_fderiv le_rfl).differentiableAt)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  exact congrArg (fun g ↦ fderiv ℝ g x (e₂ j)) (funext fun y ↦ gradient_apply_eq_fderiv h y j)

private theorem spatialDivReal_add {u v : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDivReal (fun y ↦ u y + v y) x = spatialDivReal u x + spatialDivReal v x := by
  simp only [spatialDivReal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (fderiv_add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp x hu)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp x hv)) (e₂ j)

private theorem spatialDivReal_const_smul (c : ℝ) (u : E2 → E2) (x : E2) :
    spatialDivReal (fun y ↦ c • u y) x = c * spatialDivReal u x := by
  simp only [spatialDivReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (c • fun y ↦ u y j) x (e₂ j) = _; rw [fderiv_const_smul_field]; simp

private theorem spatialDivReal_sub {u v : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDivReal (fun y ↦ u y - v y) x = spatialDivReal u x - spatialDivReal v x := by
  simp only [spatialDivReal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (fderiv_sub
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp x hu)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp x hv)) (e₂ j)

private theorem laplacian_linear_comb {h₁ h₂ : E2 → ℝ}
    (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂) (c₁ c₂ : ℝ) (x : E2) :
    Δ (fun z ↦ c₁ * h₁ z + c₂ * h₂ z) x = c₁ * Δ h₁ x + c₂ * Δ h₂ x := by
  have hf1 : fderiv ℝ (fun z ↦ c₁ * h₁ z + c₂ * h₂ z) = c₁ • fderiv ℝ h₁ + c₂ • fderiv ℝ h₂ := by
    rw [show (fun z ↦ c₁ * h₁ z + c₂ * h₂ z) = (fun y ↦ c₁ * h₁ y) + fun y ↦ c₂ * h₂ y from rfl]
    ext z v; exact (DFunLike.congr_fun (((hh₁.differentiable (by norm_num) z).hasFDerivAt.const_mul
      c₁).add ((hh₂.differentiable (by norm_num) z).hasFDerivAt.const_mul c₂)).fderiv v).trans
      (by simp)
  rw [TauCeti.laplacian_eq_traceL, hf1,
    (((hh₁.contDiffAt.hasFDerivAt_fderiv (x := x) le_rfl).const_smul c₁).add
      ((hh₂.contDiffAt.hasFDerivAt_fderiv (x := x) le_rfl).const_smul c₂)).fderiv,
    map_add, map_smul, map_smul, ← TauCeti.laplacian_eq_traceL, ← TauCeti.laplacian_eq_traceL]; rfl

private theorem laplacian_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : E2 → F}
    (hf : ContDiff ℝ 2 f) (x : E2) : Δ (fun y ↦ L (f y)) x = L (Δ f x) := by
  have hL : ContDiff ℝ 2 (fun y ↦ L (f y)) := L.contDiff.comp hf
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hL.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hf.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [EuclideanSpace.basisFun_apply]
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ L (f z)) y (e₂ j)) = L ∘ fun y ↦ fderiv ℝ f y (e₂ j) :=
    funext fun y ↦ by
      have hLfn : (fun z ↦ L (f z)) = L ∘ f := rfl
      rw [hLfn, (L.hasFDerivAt.comp y (hf.differentiable (by norm_num) y).hasFDerivAt).fderiv]; rfl
  have h1 := (L.hasFDerivAt.comp x (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (e₂ j))).fderiv
  rw [← (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (e₂ j)).fderiv] at h1
  rw [heq]; exact DFunLike.congr_fun h1 (e₂ j)

private noncomputable def obsLinTerm (κ η : ℝ) (ϕ : E2 → ℝ) (ρ₁ : E2 → ℝ → ℝ)
    (z : E2) (t : ℝ) : ℝ :=
  (1 / κ) * Δ (fun q ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ q t) z -
    (η / κ ^ 2) * Δ (fun q ↦ deriv (fun s ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ q s) t) z

private theorem contDiff_obsLinTerm (κ η : ℝ) {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {ρ₁ : E2 → ℝ → ℝ}
    (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁)) (t : ℝ) :
    ContDiff ℝ ∞ (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) := by
  have hR₂ := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp
    (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hρ₁)
  exact (contDiff_const.mul ((cd_y hR₂ t).laplacian (m := ∞) (by simp))).sub
    (contDiff_const.mul ((cd_y (contDiff_deriv_t hR₂) t).laplacian (m := ∞) (by simp)))

private theorem laplacian_obsLinTerm (κ η : ℝ) {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {ρ₁ : E2 → ℝ → ℝ}
    (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁)) (x : E2) (t : ℝ) :
    Δ (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) x =
      (1 / κ) * biLaplacian (fun y ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y t) x -
      (η / κ ^ 2) * biLaplacian (fun y ↦
        deriv (fun s ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y s) t) x := by
  have hR₂ := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp
    (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hρ₁)
  rw [show (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) = fun z ↦
      (1 / κ) * Δ (fun q ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ q t) z +
      (-(η / κ ^ 2)) * Δ (fun q ↦
        deriv (fun s ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ q s) t) z from
      funext fun z ↦ by simp only [obsLinTerm]; ring,
    laplacian_linear_comb ((cd_y hR₂ t).laplacian (m := 2) (by simp))
      ((cd_y (contDiff_deriv_t hR₂) t).laplacian (m := 2) (by simp)),
    ← biLaplacian_def, ← biLaplacian_def]; ring

private theorem obstacleDensity_conv_aux (ρ₀ κ η : ℝ) {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {ρ₁ R₁ f₁ f₂ : E2 → ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ (Function.uncurry f₁)) (hf₂ : ContDiff ℝ ∞ (Function.uncurry f₂))
    (hpt : ∀ β τ q, spatialConvReal (fun w r ↦ ρ₀ + β * ρ₁ w r) ϕ q τ =
      ρ₀ * (∫ w, ϕ w) + β * R₁ q τ)
    (hf₁_eq : ∀ z s, f₁ z s = (1 / κ) * Δ (fun q ↦ R₁ q s) z -
      (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun q ↦ R₁ q τ) z) s)
    (hf₂_eq : ∀ z s, f₂ z s = (1 / κ ^ 2) * hessianDet (fun q ↦ R₁ q s) z)
    (β : ℝ) (y : E2) (t : ℝ) :
    spatialConvReal (obstacleDensity κ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s)) ϕ y t =
      (∫ w, ϕ w) + β * spatialConvReal f₁ ϕ y t + β ^ 2 * spatialConvReal f₂ ϕ y t := by
  have hF : obstacleDensity κ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s) =
      fun z s ↦ 1 + 1 * (β * f₁ z s + β ^ 2 * f₂ z s) := by
    ext z s; rw [obstacleDensity_def]
    simp_rw [show ∀ τ, (fun q ↦ spatialConvReal (fun w r ↦ ρ₀ + β * ρ₁ w r) ϕ q τ) =
      fun q ↦ ρ₀ * (∫ w, ϕ w) + β * R₁ q τ from fun τ ↦ funext (hpt β τ),
      laplacian_const_add_mul, hessianDet_const_add_mul]
    rw [deriv_const_mul_field, hf₁_eq z s, hf₂_eq z s]; ring
  rw [hF, spatialConvReal_const_add_mul hϕ_cont hϕ_supp 1 1
      (f := fun z s ↦ β * f₁ z s + β ^ 2 * f₂ z s)
      (fun s ↦ ((cont_slice hf₁ s).const_mul β).add ((cont_slice hf₂ s).const_mul (β ^ 2))) y t,
    spatialConvReal_add_smooth hϕ_cont hϕ_supp (cont_slice hf₁) (cont_slice hf₂) β (β ^ 2) y t]
  ring

private theorem spatialConvReal_obs_lin (κ η : ℝ) {ϕ : E2 → ℝ} (hϕ_cont : Continuous ϕ)
    (hϕ_supp : HasCompactSupport ϕ) {R₁ : E2 → ℝ → ℝ}
    (hR₁ : ContDiff ℝ ∞ (Function.uncurry R₁)) (y : E2) (t : ℝ) :
    spatialConvReal (fun z s ↦ (1 / κ) * Δ (fun q ↦ R₁ q s) z -
        (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun q ↦ R₁ q τ) z) s) ϕ y t =
      (1 / κ) * Δ (fun q ↦ spatialConvReal R₁ ϕ q t) y -
        (η / κ ^ 2) * Δ (fun q ↦ deriv (fun s ↦ spatialConvReal R₁ ϕ q s) t) y := by
  rw [show (fun z s ↦ (1 / κ) * Δ (fun q ↦ R₁ q s) z -
        (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun q ↦ R₁ q τ) z) s) =
      fun z s ↦ (1 / κ) * Δ (fun q ↦ R₁ q s) z + (-(η / κ ^ 2)) * Δ (fun q ↦ deriv (R₁ q) s) z
      from funext fun z ↦ funext fun s ↦ by rw [deriv_laplacian_comm hR₁]; ring,
    spatialConvReal_add_smooth hϕ_cont hϕ_supp (cont_slice (contDiff_laplacian_space hR₁))
      (cont_slice (contDiff_laplacian_space (contDiff_deriv_t hR₁))) _ _ y t,
    ← laplacian_spatialConvReal hϕ_cont hϕ_supp hR₁ y t,
    ← laplacian_spatialConvReal hϕ_cont hϕ_supp (contDiff_deriv_t hR₁) y t,
    show (fun w ↦ spatialConvReal (fun q s ↦ deriv (R₁ q) s) ϕ w t) =
      fun w ↦ deriv (fun s ↦ spatialConvReal R₁ ϕ w s) t from
      funext fun w ↦ (deriv_spatialConvReal hϕ_cont hϕ_supp hR₁ w t).symm]; ring

private theorem obstacleDensity_conv_expansion (ρ₀ κ η : ℝ) {ϕ : E2 → ℝ}
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ) {ρ₁ : E2 → ℝ → ℝ}
    (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁)) (t : ℝ) :
    ∃ a₂ : E2 → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry a₂) ∧ ∀ (β : ℝ) (y : E2),
      spatialConvReal (obstacleDensity κ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s)) ϕ y t =
        (∫ w, ϕ w) + β * obsLinTerm κ η ϕ ρ₁ y t + β ^ 2 * spatialConvReal a₂ ϕ y t := by
  have hR₁ := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hρ₁
  have ha₁ : ContDiff ℝ ∞ (Function.uncurry fun z s ↦
      (1 / κ) * Δ (fun q ↦ spatialConvReal ρ₁ ϕ q s) z -
        (η / κ ^ 2) * deriv (fun τ ↦ Δ (fun q ↦ spatialConvReal ρ₁ ϕ q τ) z) s) :=
    (contDiff_const.mul (contDiff_laplacian_space hR₁)).sub
      (contDiff_const.mul (contDiff_deriv_t (contDiff_laplacian_space hR₁)))
  have ha₂ : ContDiff ℝ ∞ (Function.uncurry fun z s ↦
      (1 / κ ^ 2) * hessianDet (fun q ↦ spatialConvReal ρ₁ ϕ q s) z) :=
    contDiff_const.mul (contDiff_hessianDet_space hR₁)
  refine ⟨_, ha₂, fun β y ↦ ?_⟩
  rw [obstacleDensity_conv_aux ρ₀ κ η hϕ_cont hϕ_supp ha₁ ha₂
      (fun β τ q ↦ spatialConvReal_const_add_mul hϕ_cont hϕ_supp ρ₀ β (cont_slice hρ₁) q τ)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) β y t,
    spatialConvReal_obs_lin κ η hϕ_cont hϕ_supp hR₁ y t]; rfl

private theorem fluxVelocity_perturbation_eq (c ρ₀ μ κ ζ η : ℝ) (Ω₀ : E2) {ϕ : E2 → ℝ}
    (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ) {ρ₁ : E2 → ℝ → ℝ}
    (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁)) (Ω₁ : E2 → ℝ → E2) (t : ℝ) :
    ∃ U₂ : E2 → E2, ContDiff ℝ ∞ U₂ ∧ ∀ (β : ℝ) (y : E2),
      fluxVelocity c μ κ ζ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) y t =
        c • Ω₀ + β • (c • Ω₁ y t - (1 / ζ) • gradient (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) y -
          (μ / ζ) • gradient (fun z ↦ ρ₁ z t) y) + (β ^ 2) • U₂ y := by
  obtain ⟨a₂, ha₂, hobs_exp⟩ := obstacleDensity_conv_expansion ρ₀ κ η hϕ_cont hϕ_supp hρ₁ t
  have hg_obs_d := (contDiff_obsLinTerm κ η hϕ_cont hϕ_supp hρ₁ t).differentiable (by simp)
  have hca₂_t := cd_y (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp ha₂) t
  refine ⟨fun y ↦ -((1 / ζ) • gradient (fun z ↦ spatialConvReal a₂ ϕ z t) y),
    ((contDiff_gradient hca₂_t).const_smul (1 / ζ)).neg, fun β y ↦ ?_⟩
  have hgrad_obs : gradient (fun z ↦ spatialConvReal
      (obstacleDensity κ η ϕ (fun w s ↦ ρ₀ + β * ρ₁ w s)) ϕ z t) y =
      β • gradient (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) y +
        (β ^ 2) • gradient (fun z ↦ spatialConvReal a₂ ϕ z t) y := by
    rw [show (fun z ↦ spatialConvReal (obstacleDensity κ η ϕ (fun w s ↦ ρ₀ + β * ρ₁ w s)) ϕ z t)
        = fun z ↦ (∫ w, ϕ w) + (β * obsLinTerm κ η ϕ ρ₁ z t +
          β ^ 2 * spatialConvReal a₂ ϕ z t) from funext fun z ↦ by rw [hobs_exp β z, add_assoc]]
    ext j; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
    have h1 := ((hg_obs_d y).hasFDerivAt.const_mul β).add
      ((hca₂_t.differentiable (by simp) y).hasFDerivAt.const_mul (β ^ 2))
    change fderiv ℝ ((fun _ ↦ ∫ w, ϕ w) + ((fun z ↦ β * obsLinTerm κ η ϕ ρ₁ z t) +
      fun z ↦ β ^ 2 * spatialConvReal a₂ ϕ z t)) y (e₂ j) = _
    rw [((hasFDerivAt_const (∫ w, ϕ w) y).add h1).fderiv]; simp
  rw [fluxVelocity_def, hgrad_obs, gradient_const_add_mul]
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  change _ = c * Ω₀ j + β * (c * Ω₁ y t j - (1 / ζ) *
    gradient (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) y j -
    (μ / ζ) * gradient (fun z ↦ ρ₁ z t) y j) + β ^ 2 * -((1 / ζ) * gradient (fun z ↦
      spatialConvReal a₂ ϕ z t) y j); ring

private theorem spatialDivReal_cubic_pert (ρ₀ : ℝ) (v₀ x : E2) {ρ₁ : E2 → ℝ}
    {U₁ U₂ : E2 → E2} (hρ₁ : DifferentiableAt ℝ ρ₁ x) (hU₁ : DifferentiableAt ℝ U₁ x)
    (hU₂ : DifferentiableAt ℝ U₂ x) (F : ℝ → E2 → E2)
    (hF : ∀ β y, F β y = v₀ + β • U₁ y + (β ^ 2) • U₂ y) (β : ℝ) :
    spatialDivReal (fun y ↦ (ρ₀ + β * ρ₁ y) • F β y) x =
      β * spatialDivReal (fun y ↦ ρ₁ y • v₀ + ρ₀ • U₁ y) x +
      β ^ 2 * spatialDivReal (fun y ↦ ρ₁ y • U₁ y + ρ₀ • U₂ y) x +
      β ^ 3 * spatialDivReal (fun y ↦ ρ₁ y • U₂ y) x := by
  have hsmul : ∀ (c : ℝ) (W : E2 → E2), DifferentiableAt ℝ W x →
      DifferentiableAt ℝ (fun y ↦ c • W y) x := fun c W hW ↦ hW.const_smul c
  have hadd : ∀ {u v : E2 → E2}, DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      DifferentiableAt ℝ (fun y ↦ u y + v y) x := fun hu hv ↦ hu.add hv
  have hW₁ : DifferentiableAt ℝ (fun y ↦ ρ₁ y • v₀ + ρ₀ • U₁ y) x :=
    hadd (hρ₁.smul_const v₀) (hsmul ρ₀ U₁ hU₁)
  have hW₂ : DifferentiableAt ℝ (fun y ↦ ρ₁ y • U₁ y + ρ₀ • U₂ y) x :=
    hadd (hρ₁.smul hU₁) (hsmul ρ₀ U₂ hU₂)
  have hW₃ : DifferentiableAt ℝ (fun y ↦ ρ₁ y • U₂ y) x := hρ₁.smul hU₂
  rw [show (fun y ↦ (ρ₀ + β * ρ₁ y) • F β y) = fun y ↦ ρ₀ • v₀ +
      (β • (ρ₁ y • v₀ + ρ₀ • U₁ y) + (β ^ 2 • (ρ₁ y • U₁ y + ρ₀ • U₂ y) +
        β ^ 3 • (ρ₁ y • U₂ y))) from funext fun y ↦ by
      ext j; rw [PiLp.smul_apply, hF β y]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    spatialDivReal_add (differentiableAt_const _) (hadd (hsmul β _ hW₁)
      (hadd (hsmul (β ^ 2) _ hW₂) (hsmul (β ^ 3) _ hW₃))),
    spatialDivReal_add (hsmul β _ hW₁) (hadd (hsmul (β ^ 2) _ hW₂) (hsmul (β ^ 3) _ hW₃)),
    spatialDivReal_add (hsmul (β ^ 2) _ hW₂) (hsmul (β ^ 3) _ hW₃),
    show spatialDivReal (fun _ ↦ ρ₀ • v₀) x = 0 by simp [spatialDivReal_def],
    spatialDivReal_const_smul, spatialDivReal_const_smul, spatialDivReal_const_smul]; ring

/-- First-order Gateaux derivative at `β = 0` of the nonlinear continuum mass-conservation
residual along `(ρ₀ + β ρ₁, Ω₀ + β Ω₁)`, recovering the exact linearized mass residual. -/
theorem hasDerivAt_continuum_mass_perturbation
    (ρ₀ μ κ ζ η d₁ : ℝ) (Ω₀ : EuclideanSpace ℝ (Fin 2))
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁))
    {Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ₁ : ContDiff ℝ ∞ (Function.uncurry Ω₁)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun β : ℝ ↦
        deriv (fun s ↦ ρ₀ + β * ρ₁ x s) t +
          spatialDivReal
            (fun y ↦ (ρ₀ + β * ρ₁ y t) •
              fluxVelocity d₁ μ κ ζ η ϕ
                (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) y t) x)
      (deriv (ρ₁ x) t + d₁ * fderiv ℝ (fun y ↦ ρ₁ y t) x Ω₀ +
        d₁ * ρ₀ * spatialDivReal (fun y ↦ Ω₁ y t) x -
        ((μ / ζ) * ρ₀ * Δ (fun y ↦ ρ₁ y t) x +
          ρ₀ * (1 / (κ * ζ)) *
            (biLaplacian (fun y ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y t) x -
              (η / κ) * biLaplacian
                (fun y ↦ deriv (fun s ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y s) t) x)))
      0 := by
  obtain ⟨U₂, hU₂_diff, hflux⟩ :=
    fluxVelocity_perturbation_eq d₁ ρ₀ μ κ ζ η Ω₀ hϕ_cont hϕ_supp hρ₁ Ω₁ t
  have hg_obs := contDiff_obsLinTerm κ η hϕ_cont hϕ_supp hρ₁ t
  have hρ₁_t := cd_y hρ₁ t; have hΩ₁_t := cd_y hΩ₁ t
  let U₁ : E2 → E2 := fun y ↦ d₁ • Ω₁ y t -
    (1 / ζ) • gradient (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) y - (μ / ζ) • gradient (fun z ↦ ρ₁ z t) y
  have hU₁_d : DifferentiableAt ℝ U₁ x :=
    (((hΩ₁_t.const_smul d₁).sub ((contDiff_gradient hg_obs).const_smul (1 / ζ))).sub
      ((contDiff_gradient hρ₁_t).const_smul (μ / ζ))).differentiable (by simp) x
  have hρ_d := hρ₁_t.differentiable (by simp) x
  have hres_poly : ∀ β : ℝ,
      deriv (fun s ↦ ρ₀ + β * ρ₁ x s) t + spatialDivReal (fun y ↦ (ρ₀ + β * ρ₁ y t) •
        fluxVelocity d₁ μ κ ζ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) y t)
        x = β * (deriv (ρ₁ x) t + spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀) + ρ₀ • U₁ y) x) +
          β ^ 2 * spatialDivReal (fun y ↦ ρ₁ y t • U₁ y + ρ₀ • U₂ y) x +
          β ^ 3 * spatialDivReal (fun y ↦ ρ₁ y t • U₂ y) x := fun β ↦ by
    rw [deriv_const_add, deriv_const_mul_field, spatialDivReal_cubic_pert ρ₀ (d₁ • Ω₀) x hρ_d
      hU₁_d (hU₂_diff.differentiable (by simp) x) _ hflux β]; ring
  simp_rw [hres_poly]
  have hd_poly : HasDerivAt (fun β : ℝ ↦
      β * (deriv (ρ₁ x) t + spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀) + ρ₀ • U₁ y) x) +
        β ^ 2 * spatialDivReal (fun y ↦ ρ₁ y t • U₁ y + ρ₀ • U₂ y) x +
        β ^ 3 * spatialDivReal (fun y ↦ ρ₁ y t • U₂ y) x)
      (deriv (ρ₁ x) t + spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀) + ρ₀ • U₁ y) x) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const _).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const _)).congr_deriv (by simp)
  convert hd_poly using 1
  have hdiv_adv : spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀)) x =
      d₁ * fderiv ℝ (fun y ↦ ρ₁ y t) x Ω₀ := by
    rw [spatialDivReal_def, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, fun j ↦ DFunLike.congr_fun
      ((hρ_d.hasFDerivAt.mul_const (d₁ * Ω₀ j)).fderiv) (e₂ j)]
    conv_rhs => rw [show Ω₀ = Ω₀ 0 • e₂ 0 + Ω₀ 1 • e₂ 1 by ext j; fin_cases j <;> simp [e₂]]
    simp only [map_add, map_smul, smul_apply, smul_eq_mul]; ring
  have hdiv_U₁ : spatialDivReal U₁ x = d₁ * spatialDivReal (fun y ↦ Ω₁ y t) x -
      (1 / ζ) * Δ (fun z ↦ obsLinTerm κ η ϕ ρ₁ z t) x - (μ / ζ) * Δ (fun z ↦ ρ₁ z t) x := by
    have hd_Ω : DifferentiableAt ℝ (fun y ↦ d₁ • Ω₁ y t) x :=
      (hΩ₁_t.differentiable (by simp) x).const_smul d₁
    have hd_g1 : DifferentiableAt ℝ (fun y ↦ (1 / ζ) • gradient (fun z ↦
        obsLinTerm κ η ϕ ρ₁ z t) y) x :=
      ((contDiff_gradient hg_obs).differentiable (by simp) x).const_smul (1 / ζ)
    have hd_g2 : DifferentiableAt ℝ (fun y ↦ (μ / ζ) • gradient (fun z ↦ ρ₁ z t) y) x :=
      ((contDiff_gradient hρ₁_t).differentiable (by simp) x).const_smul (μ / ζ)
    have hd_sub : DifferentiableAt ℝ (fun y ↦ d₁ • Ω₁ y t - (1 / ζ) • gradient (fun z ↦
        obsLinTerm κ η ϕ ρ₁ z t) y) x := hd_Ω.sub hd_g1
    rw [show U₁ = fun y ↦ (fun y ↦ d₁ • Ω₁ y t - (1 / ζ) • gradient (fun z ↦
          obsLinTerm κ η ϕ ρ₁ z t) y) y - (μ / ζ) • gradient (fun z ↦ ρ₁ z t) y from rfl,
      spatialDivReal_sub hd_sub hd_g2, spatialDivReal_sub hd_Ω hd_g1,
      spatialDivReal_const_smul, spatialDivReal_const_smul, spatialDivReal_const_smul,
      spatialDivReal_gradient_eq_laplacian (hg_obs.contDiffAt.of_le (by simp)),
      spatialDivReal_gradient_eq_laplacian (hρ₁_t.contDiffAt.of_le (by simp))]
  have hW₁ : spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀) + ρ₀ • U₁ y) x =
      spatialDivReal (fun y ↦ ρ₁ y t • (d₁ • Ω₀)) x + ρ₀ * spatialDivReal U₁ x := by
    rw [spatialDivReal_add (u := fun y ↦ ρ₁ y t • (d₁ • Ω₀)) (v := fun y ↦ ρ₀ • U₁ y)
      (hρ_d.smul_const (d₁ • Ω₀)) (hU₁_d.const_smul ρ₀), spatialDivReal_const_smul]
  rw [hW₁, hdiv_adv, hdiv_U₁, laplacian_obsLinTerm κ η hϕ_cont hϕ_supp hρ₁]; ring

private theorem hasDerivAt_smul_self_zero {g : ℝ → E2} (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun β : ℝ ↦ β • g β) (g 0) 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).smul hg.hasDerivAt
  simp only [id_eq, zero_smul, one_smul, zero_add] at hd; convert hd using 1; ext β j; simp

private theorem projPerpReal_smul (w v : E2) (β : ℝ) :
    projPerpReal w (β • v) = β • projPerpReal w v := by
  rw [projPerpReal_def, projPerpReal_def, inner_smul_left, smul_sub, smul_smul]; simp

private theorem projPerpReal_add (w u v : E2) :
    projPerpReal w (u + v) = projPerpReal w u + projPerpReal w v := by
  rw [projPerpReal_def, projPerpReal_def, projPerpReal_def, inner_add_left, add_smul]; abel

private theorem diffAt_projPerpReal {w v : ℝ → E2} (hw : DifferentiableAt ℝ w 0)
    (hv : DifferentiableAt ℝ v 0) : DifferentiableAt ℝ (fun β ↦ projPerpReal (w β) (v β)) 0 := by
  rw [funext fun β ↦ projPerpReal_def _ _]; exact hv.sub ((hv.inner ℝ hw).smul hw)

/-- First-order Gateaux derivative at `β = 0` of the nonlinear continuum orientation residual
along `(ρ₀ + β ρ₁, Ω₀ + β Ω₁)` around unit `Ω₀` (`‖Ω₀‖ = 1`), recovering the exact linearized
orientation residual. -/
theorem hasDerivAt_continuum_orient_perturbation
    (ρ₀ μ κ ζ η d₂ d₃ γ_s : ℝ) {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁))
    {Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ₁ : ContDiff ℝ ∞ (Function.uncurry Ω₁)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun β : ℝ ↦
        (ρ₀ + β * ρ₁ x t) • deriv (fun s ↦ Ω₀ + β • Ω₁ x s) t +
          (ρ₀ + β * ρ₁ x t) • fderiv ℝ (fun y ↦ Ω₀ + β • Ω₁ y t) x
            (fluxVelocity d₂ μ κ ζ η ϕ
              (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) x t) +
          d₃ • projPerpReal (Ω₀ + β • Ω₁ x t) (gradient (fun y ↦ ρ₀ + β * ρ₁ y t) x) -
          γ_s • projPerpReal (Ω₀ + β • Ω₁ x t)
            (Δ (fun y ↦ (ρ₀ + β * ρ₁ y t) • (Ω₀ + β • Ω₁ y t)) x))
      (ρ₀ • deriv (Ω₁ x) t + (ρ₀ * d₂) • fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀ +
        d₃ • projPerpReal Ω₀ (gradient (fun y ↦ ρ₁ y t) x) -
        (γ_s * ρ₀) • projPerpReal Ω₀ (Δ (fun y ↦ Ω₁ y t) x))
      0 := by
  have hΩ₁_xt := (cd_x hΩ₁ x).differentiable (by simp) t
  have hΩ₁_x := (cd_y hΩ₁ t).differentiable (by simp) x
  have hρ_β_d : DifferentiableAt ℝ (fun β : ℝ ↦ ρ₀ + β * ρ₁ x t) 0 :=
    (differentiableAt_const (x := (0 : ℝ)) ρ₀).add
      ((differentiableAt_id (𝕜 := ℝ)).mul_const (ρ₁ x t))
  have hΩ_β_d : DifferentiableAt ℝ (fun β : ℝ ↦ Ω₀ + β • Ω₁ x t) 0 :=
    (differentiableAt_const (x := (0 : ℝ)) Ω₀).add
      ((differentiableAt_id (𝕜 := ℝ)).smul_const (Ω₁ x t))
  have hterm1 : HasDerivAt (fun β : ℝ ↦ (ρ₀ + β * ρ₁ x t) • deriv (fun s ↦ Ω₀ + β • Ω₁ x s) t)
      (ρ₀ • deriv (Ω₁ x) t) 0 := by
    rw [show (fun β : ℝ ↦ (ρ₀ + β * ρ₁ x t) • deriv (fun s ↦ Ω₀ + β • Ω₁ x s) t) =
        fun β ↦ β • ((ρ₀ + β * ρ₁ x t) • deriv (Ω₁ x) t) by
      ext β j; rw [deriv_const_add]; change ((ρ₀ + β * ρ₁ x t) • deriv (β • Ω₁ x) t) j = _
      rw [deriv_const_smul β hΩ₁_xt]; simp [mul_left_comm]]
    simpa using hasDerivAt_smul_self_zero (hρ_β_d.smul_const (deriv (Ω₁ x) t))
  obtain ⟨U₂, _, hflux⟩ :=
    fluxVelocity_perturbation_eq d₂ ρ₀ μ κ ζ η Ω₀ hϕ_cont hϕ_supp hρ₁ Ω₁ t
  have hterm2 : HasDerivAt (fun β : ℝ ↦ (ρ₀ + β * ρ₁ x t) • fderiv ℝ (fun y ↦ Ω₀ + β • Ω₁ y t) x
      (fluxVelocity d₂ μ κ ζ η ϕ (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) x t))
      ((ρ₀ * d₂) • fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀) 0 := by
    have hfl_d : DifferentiableAt ℝ (fun β : ℝ ↦ fluxVelocity d₂ μ κ ζ η ϕ
        (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) x t) 0 := by
      simp_rw [hflux _ x]; exact (((differentiableAt_const _).add
        (differentiableAt_id.smul_const _)).add ((differentiableAt_pow 2).smul_const _))
    rw [show (fun β : ℝ ↦ (ρ₀ + β * ρ₁ x t) • fderiv ℝ (fun y ↦ Ω₀ + β • Ω₁ y t) x
          (fluxVelocity d₂ μ κ ζ η ϕ
            (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) x t)) =
        fun β ↦ β • ((ρ₀ + β * ρ₁ x t) • fderiv ℝ (fun y ↦ Ω₁ y t) x
          (fluxVelocity d₂ μ κ ζ η ϕ
            (fun z s ↦ ρ₀ + β * ρ₁ z s) (fun z s ↦ Ω₀ + β • Ω₁ z s) x t)) by
      ext β j; rw [fderiv_const_add]
      change ((ρ₀ + β * ρ₁ x t) • (fderiv ℝ (β • fun y ↦ Ω₁ y t) x) _) j = _
      rw [fderiv_const_smul hΩ₁_x]; simp [mul_left_comm]]
    have hfl0 : fluxVelocity d₂ μ κ ζ η ϕ
        (fun z s ↦ ρ₀ + 0 * ρ₁ z s) (fun z s ↦ Ω₀ + (0 : ℝ) • Ω₁ z s) x t = d₂ • Ω₀ := by
      rw [hflux 0 x]; simp
    refine (hasDerivAt_smul_self_zero
      (hρ_β_d.smul ((fderiv ℝ (fun y ↦ Ω₁ y t) x).differentiableAt.comp 0 hfl_d))).congr_deriv ?_
    change (ρ₀ + 0 * ρ₁ x t) • fderiv ℝ (fun y ↦ Ω₁ y t) x (fluxVelocity d₂ μ κ ζ η ϕ
      (fun z s ↦ ρ₀ + 0 * ρ₁ z s) (fun z s ↦ Ω₀ + (0 : ℝ) • Ω₁ z s) x t) = _
    rw [hfl0]; simp [mul_smul]
  have hterm3 : HasDerivAt
      (fun β : ℝ ↦ d₃ • projPerpReal (Ω₀ + β • Ω₁ x t) (gradient (fun y ↦ ρ₀ + β * ρ₁ y t) x))
      (d₃ • projPerpReal Ω₀ (gradient (fun y ↦ ρ₁ y t) x)) 0 := by
    rw [show (fun β : ℝ ↦ d₃ • projPerpReal (Ω₀ + β • Ω₁ x t)
          (gradient (fun y ↦ ρ₀ + β * ρ₁ y t) x)) =
        fun β ↦ β • (d₃ • projPerpReal (Ω₀ + β • Ω₁ x t) (gradient (fun y ↦ ρ₁ y t) x)) by
      ext β j; rw [gradient_const_add_mul, projPerpReal_smul, smul_comm d₃ β]]
    simpa using hasDerivAt_smul_self_zero
      ((diffAt_projPerpReal hΩ_β_d (differentiableAt_const _)).const_smul d₃)
  have hterm4 : HasDerivAt (fun β : ℝ ↦ γ_s • projPerpReal (Ω₀ + β • Ω₁ x t)
      (Δ (fun y ↦ (ρ₀ + β * ρ₁ y t) • (Ω₀ + β • Ω₁ y t)) x))
      ((γ_s * ρ₀) • projPerpReal Ω₀ (Δ (fun y ↦ Ω₁ y t) x)) 0 := by
    let w_lap : ℝ → E2 := fun β ↦ (ρ₀ + β * ρ₁ x t) • Δ (fun y ↦ Ω₁ y t) x +
      (2 * β) • fderiv ℝ (fun y ↦ Ω₁ y t) x (gradient (fun y ↦ ρ₁ y t) x) +
      Δ (fun y ↦ ρ₁ y t) x • (Ω₀ + β • Ω₁ x t)
    have hlap_eq : ∀ β : ℝ, Δ (fun y ↦ (ρ₀ + β * ρ₁ y t) • (Ω₀ + β • Ω₁ y t)) x = β • w_lap β :=
      fun β ↦ by
        have hc1 : ContDiffAt ℝ 2 (fun y ↦ ρ₀ + β * ρ₁ y t) x :=
          contDiffAt_const.add (((cd_y hρ₁ t).of_le (by simp)).contDiffAt.const_smul β)
        have hc2 : ContDiffAt ℝ 2 (fun y ↦ Ω₀ + β • Ω₁ y t) x :=
          contDiffAt_const.add (((cd_y hΩ₁ t).of_le (by simp)).contDiffAt.const_smul β)
        rw [hc1.laplacian_fun_smul hc2, laplacian_const_add_smul, laplacian_const_add_mul,
          gradient_const_add_mul, fderiv_const_add]
        change _ + (2 : ℝ) • (fderiv ℝ (β • fun y ↦ Ω₁ y t) x) _ + _ = _
        rw [fderiv_const_smul hΩ₁_x]
        ext j; simp only [w_lap, smul_apply, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have hw_d : DifferentiableAt ℝ w_lap 0 :=
      ((hρ_β_d.smul_const _).add ((differentiableAt_id.const_mul 2).smul_const _)).add
        (hΩ_β_d.const_smul (Δ (fun y ↦ ρ₁ y t) x))
    rw [show (fun β : ℝ ↦ γ_s • projPerpReal (Ω₀ + β • Ω₁ x t)
          (Δ (fun y ↦ (ρ₀ + β * ρ₁ y t) • (Ω₀ + β • Ω₁ y t)) x)) =
        fun β ↦ β • (γ_s • projPerpReal (Ω₀ + β • Ω₁ x t) (w_lap β)) by
      ext β j; rw [hlap_eq β, projPerpReal_smul, smul_comm γ_s β]]
    simpa [w_lap, projPerpReal_add, projPerpReal_smul, projPerpReal_self hΩ₀, mul_smul] using
      hasDerivAt_smul_self_zero ((diffAt_projPerpReal hΩ_β_d hw_d).const_smul γ_s)
  exact ((hterm1.add hterm2).add hterm3).sub hterm4

/-- Any smooth real perturbation `(ρ₁, Ω₁)` whose first-order mass residual, orientation residual,
and unit-circle orthogonality condition vanish everywhere on `ℝ² × ℝ` yields a classical solution
`(ρ₁, Ω₁)` (cast into `ℂ`) of `IsLinearizedSolution`. -/
theorem isLinearizedSolution_ofReal_of_firstOrder_zero
    (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ) (Ω₀ : EuclideanSpace ℝ (Fin 2))
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁))
    {Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ₁ : ContDiff ℝ ∞ (Function.uncurry Ω₁))
    (hmass : ∀ x t,
      deriv (ρ₁ x) t + d₁ * fderiv ℝ (fun y ↦ ρ₁ y t) x Ω₀ +
        d₁ * ρ₀ * spatialDivReal (fun y ↦ Ω₁ y t) x -
        ((μ / ζ) * ρ₀ * Δ (fun y ↦ ρ₁ y t) x +
          ρ₀ * (1 / (κ * ζ)) *
            (biLaplacian (fun y ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y t) x -
              (η / κ) * biLaplacian
                (fun y ↦ deriv (fun s ↦ spatialConvReal (spatialConvReal ρ₁ ϕ) ϕ y s) t) x))
        = 0)
    (horient : ∀ x t,
      ρ₀ • deriv (Ω₁ x) t + (ρ₀ * d₂) • fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀ +
        d₃ • projPerpReal Ω₀ (gradient (fun y ↦ ρ₁ y t) x) -
        (γ_s * ρ₀) • projPerpReal Ω₀ (Δ (fun y ↦ Ω₁ y t) x) = 0)
    (horth : ∀ x t, ⟪Ω₀, Ω₁ x t⟫ = 0) :
    IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
      (fun x t ↦ (ρ₁ x t : ℂ)) (fun x t j ↦ (Ω₁ x t j : ℂ)) := by
  let T : E2 →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hT_eq : ∀ v : E2, T v = fun j ↦ (v j : ℂ) := fun _ ↦ rfl
  have hT_apply : ∀ (v : E2) (j : Fin 2), T v j = (v j : ℂ) := fun _ _ ↦ rfl
  have hT_smul : ∀ (r : ℝ) (v : E2), (r : ℂ) • T v = T (r • v) := fun r v ↦ by
    ext j; simp [T, smul_eq_mul]
  let R₁ := spatialConvReal ρ₁ ϕ; let R₂ := spatialConvReal R₁ ϕ
  have hR₁ := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hρ₁
  have hR₂ := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hR₁
  have hconv_val : spatialConv (spatialConv (fun y τ ↦ (ρ₁ y τ : ℂ)) ϕ) ϕ =
      fun y τ ↦ (R₂ y τ : ℂ) := by
    rw [show spatialConv (fun w q ↦ (ρ₁ w q : ℂ)) ϕ = fun z r ↦ (R₁ z r : ℂ) from
      funext fun z ↦ funext fun r ↦ spatialConv_ofReal hϕ_cont hϕ_supp (cont_slice hρ₁) z r]
    exact funext fun y ↦ funext fun τ ↦ spatialConv_ofReal hϕ_cont hϕ_supp (cont_slice hR₁) y τ
  have hofReal_deriv : ∀ (f : ℝ → ℝ) (s : ℝ), DifferentiableAt ℝ f s →
      deriv (fun τ ↦ (f τ : ℂ)) s = ((deriv f s : ℝ) : ℂ) := fun f s hf ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv
  have hofReal_fderiv : ∀ (f : E2 → ℝ) (y v : E2), DifferentiableAt ℝ f y →
      fderiv ℝ (fun z ↦ (f z : ℂ)) y v = (fderiv ℝ f y v : ℂ) := fun f y v hf ↦
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv v
  have hbi_ofReal : ∀ {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (y : E2),
      biLaplacian (fun z ↦ (f z : ℂ)) y = ((biLaplacian f y : ℝ) : ℂ) := fun {f} hf y ↦ by
    have hΔ : Δ (fun w ↦ (f w : ℂ)) = fun z ↦ Complex.ofRealCLM (Δ f z) :=
      funext fun z ↦ laplacian_comp_clm Complex.ofRealCLM (hf.of_le (by simp)) z
    rw [biLaplacian_def, hΔ, laplacian_comp_clm Complex.ofRealCLM (hf.laplacian (m := 2)
      (by simp)) y, biLaplacian_def, Complex.ofRealCLM_apply]
  rw [isLinearizedSolution_def]; intro x t
  have hconv_deriv : (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv (fun w q ↦ (ρ₁ w q : ℂ))
      ϕ) ϕ y s) t) = fun y ↦ ((deriv (R₂ y) t : ℝ) : ℂ) := funext fun y ↦ by
    rw [hconv_val]; exact hofReal_deriv (R₂ y) t ((cd_x hR₂ y).differentiable (by simp) t)
  refine ⟨(Complex.ofRealCLM.contDiff.comp (cd_x hρ₁ x)).differentiable (by simp) t,
    (Complex.ofRealCLM.contDiff.comp (cd_y hρ₁ t)).contDiffAt.of_le (by simp),
    (T.contDiff.comp (cd_x hΩ₁ x)).differentiable (by simp) t,
    (T.contDiff.comp (cd_y hΩ₁ t)).contDiffAt.of_le (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hconv_val]; exact (Complex.ofRealCLM.contDiff.comp (cd_y hR₂ t)).contDiffAt.of_le (by simp)
  · rw [hconv_val]; exact (Complex.ofRealCLM.contDiff.comp (cd_x hR₂ x)).differentiable (by simp) t
  · rw [hconv_deriv]
    exact (Complex.ofRealCLM.contDiff.comp (cd_y (contDiff_deriv_t hR₂) t)).contDiffAt.of_le
      (by simp)
  · have hdiv : spatialDiv (fun y j ↦ (Ω₁ y t j : ℂ)) x =
        (spatialDivReal (fun y ↦ Ω₁ y t) x : ℂ) := by
      rw [spatialDiv_def, spatialDivReal_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ hofReal_fderiv (fun y ↦ Ω₁ y t j) x (e₂ j)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp x
          ((cd_y hΩ₁ t).differentiable (by simp) x))
    rw [hconv_deriv, hconv_val, hofReal_deriv (ρ₁ x) t ((cd_x hρ₁ x).differentiable (by simp) t),
      hofReal_fderiv (fun y ↦ ρ₁ y t) x Ω₀ ((cd_y hρ₁ t).differentiable (by simp) x), hdiv,
      show Δ (fun y ↦ (ρ₁ y t : ℂ)) x = (Δ (fun y ↦ ρ₁ y t) x : ℂ) from
        laplacian_comp_clm Complex.ofRealCLM ((cd_y hρ₁ t).of_le (by simp)) x,
      hbi_ofReal (cd_y hR₂ t) x, hbi_ofReal (cd_y (contDiff_deriv_t hR₂) t) x]
    exact_mod_cast sub_eq_zero.mp (hmass x t)
  · have hgrad : spatialGrad (fun y ↦ (ρ₁ y t : ℂ)) x = T (gradient (fun y ↦ ρ₁ y t) x) := by
      ext j; rw [spatialGrad_apply, hT_apply, gradient_apply_eq_fderiv]
      exact hofReal_fderiv (fun y ↦ ρ₁ y t) x (e₂ j) ((cd_y hρ₁ t).differentiable (by simp) x)
    have hproj : ∀ v : E2, projPerpComplex Ω₀ (T v) = T (projPerpReal Ω₀ v) := fun v ↦ by
      ext j; rw [projPerpComplex_apply, hT_apply, show dotComplex Ω₀ (T v) = (⟪v, Ω₀⟫ : ℂ) from by
        rw [hT_eq, dotComplex_ofReal, real_inner_comm], hT_apply, projPerpReal_def,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; simp
    have hT_deriv : deriv (fun s ↦ T (Ω₁ x s)) t = T (deriv (Ω₁ x) t) :=
      (T.hasFDerivAt.comp_hasDerivAt t ((cd_x hΩ₁ x).differentiable (by simp) t).hasDerivAt).deriv
    have hT_fderiv : fderiv ℝ (fun y ↦ T (Ω₁ y t)) x Ω₀ = T (fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀) :=
      DFunLike.congr_fun (T.hasFDerivAt.comp x
        ((cd_y hΩ₁ t).differentiable (by simp) x).hasFDerivAt).fderiv Ω₀
    change (ρ₀ : ℂ) • deriv (fun s ↦ T (Ω₁ x s)) t +
        ((ρ₀ * d₂ : ℝ) : ℂ) • fderiv ℝ (fun y ↦ T (Ω₁ y t)) x Ω₀ +
        (d₃ : ℂ) • projPerpComplex Ω₀ (spatialGrad (fun y ↦ (ρ₁ y t : ℂ)) x) =
      ((γ_s * ρ₀ : ℝ) : ℂ) • projPerpComplex Ω₀ (Δ (fun y ↦ T (Ω₁ y t)) x)
    rw [hT_deriv, hT_fderiv, hgrad, laplacian_comp_clm T ((cd_y hΩ₁ t).of_le (by simp)) x,
      hproj, hproj, hT_smul, hT_smul, hT_smul, hT_smul, ← map_add, ← map_add]
    exact congrArg T (sub_eq_zero.mp (horient x t))
  · rw [dotComplex_ofReal, horth x t, Complex.ofReal_zero]

/-- Explicit `κ`-decomposition of the spatial gradient of the convolved truncated obstacle density
for smooth `ρ` and continuous compactly supported `ϕ`:
`∇ (obstacleDensity κ η ϕ ρ * ϕ)(x, t) = (1 / κ) • g₁ + (1 / κ²) • g₂ + (-(η / κ²)) • g₃`
with `g₁, g₂, g₃` independent of `κ` and `η`. -/
theorem gradient_spatialConvReal_obstacleDensity_eq
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin 2), ∀ κ η : ℝ,
      gradient (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x =
        (1 / κ) • g₁ + (1 / κ ^ 2) • g₂ + (-(η / κ ^ 2)) • g₃ := by
  let R := spatialConvReal ρ ϕ
  have hR := contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hρ
  let A : E2 → ℝ → ℝ := fun z s ↦ Δ (fun q ↦ R q s) z
  let B : E2 → ℝ → ℝ := fun z s ↦ hessianDet (fun q ↦ R q s) z
  let C : E2 → ℝ → ℝ := fun z s ↦ deriv (fun τ ↦ Δ (fun q ↦ R q τ) z) s
  have hA := contDiff_laplacian_space hR
  have hB := contDiff_hessianDet_space hR
  have hC := contDiff_deriv_t hA
  have hobs_conv : ∀ κ η (y : E2),
      spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t =
        (∫ w, ϕ w) + ((1 / κ) * spatialConvReal A ϕ y t +
          ((1 / κ ^ 2) * spatialConvReal B ϕ y t +
            (-(η / κ ^ 2)) * spatialConvReal C ϕ y t)) := by
    intro κ η y
    have hBC_cont : ∀ s, Continuous fun z ↦
        (1 / κ ^ 2) * B z s + (-(η / κ ^ 2)) * C z s := fun s ↦
      ((cont_slice hB s).const_mul _).add ((cont_slice hC s).const_mul _)
    have hABC_cont : ∀ s, Continuous fun z ↦
        (1 / κ) * A z s + (1 : ℝ) * ((1 / κ ^ 2) * B z s + (-(η / κ ^ 2)) * C z s) := fun s ↦
      ((cont_slice hA s).const_mul _).add ((hBC_cont s).const_mul 1)
    have hobs : obstacleDensity κ η ϕ ρ = fun z s ↦
        (1 : ℝ) + (1 : ℝ) * ((1 / κ) * A z s +
          (1 : ℝ) * ((1 / κ ^ 2) * B z s + (-(η / κ ^ 2)) * C z s)) := by
      ext z s; rw [obstacleDensity_def]; simp only [A, B, C, R]; ring
    rw [hobs, spatialConvReal_const_add_mul hϕ_cont hϕ_supp 1 1 hABC_cont y t,
      spatialConvReal_add_smooth hϕ_cont hϕ_supp (cont_slice hA) hBC_cont (1 / κ) 1 y t,
      spatialConvReal_add_smooth hϕ_cont hϕ_supp (cont_slice hB) (cont_slice hC)
        (1 / κ ^ 2) (-(η / κ ^ 2)) y t]
    ring
  refine ⟨gradient (fun y ↦ spatialConvReal A ϕ y t) x,
    gradient (fun y ↦ spatialConvReal B ϕ y t) x,
    gradient (fun y ↦ spatialConvReal C ϕ y t) x, fun κ η ↦ ?_⟩
  have cA : ContDiff ℝ ∞ fun y ↦ spatialConvReal A ϕ y t :=
    cd_y (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hA) t
  have cB : ContDiff ℝ ∞ fun y ↦ spatialConvReal B ϕ y t :=
    cd_y (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hB) t
  have cC : ContDiff ℝ ∞ fun y ↦ spatialConvReal C ϕ y t :=
    cd_y (contDiff_uncurry_spatialConvReal hϕ_cont hϕ_supp hC) t
  rw [show (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) = _ from
    funext (hobs_conv κ η)]
  ext j
  rw [gradient_apply_eq_fderiv, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
  have hdA := (cA.differentiable (by simp) x).hasFDerivAt.const_mul (1 / κ)
  have hdB := (cB.differentiable (by simp) x).hasFDerivAt.const_mul (1 / κ ^ 2)
  have hdC := (cC.differentiable (by simp) x).hasFDerivAt.const_mul (-(η / κ ^ 2))
  have hd := (hasFDerivAt_const (∫ w, ϕ w) x).add (hdA.add (hdB.add hdC))
  change fderiv ℝ ((fun _ ↦ ∫ w, ϕ w) + ((fun y ↦ (1 / κ) * spatialConvReal A ϕ y t) +
    ((fun y ↦ (1 / κ ^ 2) * spatialConvReal B ϕ y t) +
      fun y ↦ (-(η / κ ^ 2)) * spatialConvReal C ϕ y t))) x (e₂ j) = _
  rw [hd.fderiv]; simp; ring

end FirstOrderLinearization

end Papers.arxiv_2206_00329
