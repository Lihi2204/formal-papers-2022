/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2208_05696.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Analytical Vector Soliton Solutions of the $N$-Component CNLSE

Proves the gauge-phase equivalence between the $N$-component coupled nonlinear Schrödinger
equation (CNLSE) and its background-subtracted form, establishes exact intensity and derivative
identities for bright (`Real.sech`) and dark (`Real.tanh`) vector soliton components, proves that
the analytical vector soliton ansatz solves the general $N$-component CNLSE for arbitrary nonlinear
coupling matrices `g` if and only if the algebraic amplitude–width and dark velocity–background
conditions hold, and derives the dark velocity, dark background ratio, integrable Manakov, and
scalar ($N = 1$) specializations.

## Main declarations

* `Papers.«arxiv-2208.05696».isCNLSESolution_phaseShift_iff`: Gauge equivalence between
  `IsCNLSESolution g ψ` and `IsShiftedCNLSESolution g kind a ψt` under
  `ψ i x t = ψt i x t * Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ))`.
* `Papers.«arxiv-2208.05696».normSq_shiftedSolitonComponent_sub`,
  `Papers.«arxiv-2208.05696».normSq_solitonComponent_eq`: Exact squared-modulus identities
  `|ψ̃_i|^2 - a_i^2 δ_{D,i} = α_i f_i^2 sech^2(w(x - v t))` and
  `|ψ_i|^2 = a_i^2 δ_{D,i} + α_i f_i^2 sech^2(w(x - v t))`.
* `Papers.«arxiv-2208.05696».hasDerivAt_shiftedSolitonComponent_bright_x`,
  `Papers.«arxiv-2208.05696».hasDerivAt_deriv_shiftedSolitonComponent_bright_x`,
  `Papers.«arxiv-2208.05696».hasDerivAt_shiftedSolitonComponent_bright_t`,
  `Papers.«arxiv-2208.05696».hasDerivAt_shiftedSolitonComponent_dark_x`,
  `Papers.«arxiv-2208.05696».hasDerivAt_deriv_shiftedSolitonComponent_dark_x`,
  `Papers.«arxiv-2208.05696».hasDerivAt_shiftedSolitonComponent_dark_t`,
  `Papers.«arxiv-2208.05696».shiftedSolitonComponent_linear_pde`: Exact first and second
  spatial and temporal derivatives and the linear Schrödinger dispersion relation.
* `Papers.«arxiv-2208.05696».solitonComponent_isCNLSESolution`,
  `Papers.«arxiv-2208.05696».isCNLSESolution_solitonComponent_iff`: Main sufficiency and
  necessity-and-sufficiency theorems characterizing when `solitonComponent g kind f a w v` solves
  the $N$-component CNLSE in terms of `IsSolitonParamValid g kind f a w v`.
* `Papers.«arxiv-2208.05696».dark_velocity_eq`,
  `Papers.«arxiv-2208.05696».dark_background_ratio_eq`: Dark soliton velocity and background
  amplitude ratio formulas.
* `Papers.«arxiv-2208.05696».manakov_isSolitonParamValid_iff`,
  `Papers.«arxiv-2208.05696».scalar_bright_soliton`,
  `Papers.«arxiv-2208.05696».scalar_dark_soliton`: Equal-coupling Manakov and scalar (`N = 1`)
  bright/dark soliton specializations.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`):
Eq. (`\label{xde}`), Eq. (`\label{shitan}`), the gauge transformation
`\psi_i / \tilde{\psi}_i = \mathrm{e}^{\mathrm{i}\theta_i(t)}`, and Eq. (`\label{solution}`).

## Formalization notes

See `Papers.«arxiv-2208.05696».Variational` and `Papers/arxiv-2208.05696/README.md` for the
missing factor of `1/2` in the off-diagonal cross-interaction sum of Eq. (`\label{int}`)
in `vectorletter.tex` (`arXiv:2208.05696v1`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Gauge Phase Equivalence -/

private theorem hasDerivAt_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : 𝕜 → F} {f' g' : F} {x : 𝕜}
    (hfg : ∀ y, g y = f y) (h : HasDerivAt f f' x) (hd : g' = f') :
    HasDerivAt g g' x := by
  rw [show g = f from funext hfg, hd]
  exact h

private theorem normSq_exp_I_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  simp [← sq, Real.cos_sq_add_sin_sq]

private theorem hasDerivAt_bgPhase {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ bgPhase g kind a i s)
      (-(∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator)) t :=
  hasDerivAt_congr (fun s ↦ bgPhase_def g kind a i s)
    ((hasDerivAt_id t).const_mul (-(∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator)))
    (by simp)

private theorem hasDerivAt_gaugeFactor {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * (bgPhase g kind a i s : ℂ)))
      (Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ)) *
        (Complex.I * ((-(∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator) : ℝ) : ℂ))) t :=
  Complex.hasDerivAt_exp _ |>.comp t
    ((hasDerivAt_bgPhase g kind a i t).ofReal_comp.const_mul Complex.I)

private theorem gaugeFactor_ne_zero {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private theorem spatial_diff_and_deriv_gauge {ψ ψt : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hrel : ∀ y : ℝ, ψ y = ψt y * c) (x : ℝ) :
    (DifferentiableAt ℝ ψ x ↔ DifferentiableAt ℝ ψt x) ∧
    (DifferentiableAt ℝ (fun y ↦ deriv ψ y) x ↔ DifferentiableAt ℝ (fun y ↦ deriv ψt y) x) ∧
    deriv (fun y ↦ deriv ψ y) x = deriv (fun y ↦ deriv ψt y) x * c := by
  have hfn : ψ = fun y ↦ c • ψt y := by
    ext y
    rw [hrel y, smul_eq_mul, mul_comm]
  have hderiv1 : ∀ y : ℝ, deriv ψ y = c • deriv ψt y := by
    intro y
    rw [hfn, deriv_fun_const_smul_field]
  have hfn2 : (fun y ↦ deriv ψ y) = fun y ↦ c • deriv ψt y := funext hderiv1
  have hderiv2 : deriv (fun y ↦ deriv ψ y) x = deriv (fun y ↦ deriv ψt y) x * c := by
    rw [hfn2, deriv_fun_const_smul_field, smul_eq_mul, mul_comm]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, hderiv2⟩
  · have hinv : ψt = fun y ↦ c⁻¹ • ψ y := by
      ext y
      rw [hrel y, smul_eq_mul]
      field_simp [hc]
    rw [hinv]
    exact h.const_smul c⁻¹
  · rw [hfn]
    exact h.const_smul c
  · have hinv2 : (fun y ↦ deriv ψt y) = fun y ↦ c⁻¹ • deriv ψ y := by
      ext y
      rw [hderiv1 y, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hinv2]
    exact h.const_smul c⁻¹
  · rw [hfn2]
    exact h.const_smul c

private theorem temporal_diff_and_deriv_gauge {ψ ψt : ℝ → ℂ} {E : ℝ → ℂ} {dE : ℂ} {t : ℝ}
    (hE_ne : ∀ s : ℝ, E s ≠ 0) (hE_deriv : HasDerivAt E dE t)
    (hrel : ∀ s : ℝ, ψ s = ψt s * E s) :
    (DifferentiableAt ℝ ψ t ↔ DifferentiableAt ℝ ψt t) ∧
    (DifferentiableAt ℝ ψt t → deriv ψ t = deriv ψt t * E t + ψt t * dE) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ht ↦ ?_⟩
  · have hinv : ψt = fun s ↦ ψ s * (E s)⁻¹ := by
      ext s
      rw [hrel s, mul_inv_cancel_right₀ (hE_ne s)]
    rw [hinv]
    exact h.mul (hE_deriv.inv (hE_ne t)).differentiableAt
  · rw [funext hrel]
    exact h.mul hE_deriv.differentiableAt
  · rw [funext hrel]
    exact (ht.hasDerivAt.mul hE_deriv).deriv

private theorem sum_normSq_sub_bg_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (ψt : Fin N → ℝ → ℝ → ℂ) (i : Fin N) (x t : ℝ) :
    ((∑ j : Fin N,
      g i j * (Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator) : ℝ) : ℂ) =
    ((∑ j : Fin N, g i j * Complex.normSq (ψt j x t) : ℝ) : ℂ) -
      ((∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator : ℝ) : ℂ) := by
  have hreal :
      (∑ j : Fin N, g i j * (Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator)) =
      (∑ j : Fin N, g i j * Complex.normSq (ψt j x t)) -
        (∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  exact_mod_cast hreal

/-- Gauge-phase equivalence between the $N$-component CNLSE and its background-subtracted form:
`ψ i x t = ψt i x t * exp(i θ_i(t))` satisfies `IsCNLSESolution g ψ` if and only if `ψt`
satisfies `IsShiftedCNLSESolution g kind a ψt`. -/
theorem isCNLSESolution_phaseShift_iff {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (ψ ψt : Fin N → ℝ → ℝ → ℂ)
    (hψ : ∀ (i : Fin N) (x t : ℝ),
      ψ i x t = ψt i x t * Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ))) :
    IsCNLSESolution g ψ ↔ IsShiftedCNLSESolution g kind a ψt := by
  rw [isCNLSESolution_iff, isShiftedCNLSESolution_iff]
  refine ⟨fun hsol i x t ↦ ?_, fun hsol i x t ↦ ?_⟩
  · obtain ⟨hd1, hd2, hdt, hpde⟩ := hsol i x t
    have hE_ne := gaugeFactor_ne_zero g kind a i
    obtain ⟨hsp1, hsp2, hsp_eq⟩ := spatial_diff_and_deriv_gauge (hE_ne t) (fun y ↦ hψ i y t) x
    obtain ⟨htm1, htm_eq⟩ := temporal_diff_and_deriv_gauge hE_ne
      (hasDerivAt_gaugeFactor g kind a i t) (fun s ↦ hψ i x s)
    have hdt' := htm1.mp hdt
    refine ⟨hsp1.mp hd1, hsp2.mp hd2, hdt', ?_⟩
    have hnorm : ∀ j : Fin N, Complex.normSq (ψ j x t) = Complex.normSq (ψt j x t) := fun j ↦ by
      rw [hψ j x t, Complex.normSq_mul, normSq_exp_I_ofReal, mul_one]
    rw [htm_eq hdt', hsp_eq, hψ i x t] at hpde
    simp_rw [hnorm, Complex.ofReal_neg] at hpde
    set E := Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ))
    set C_i : ℝ := ∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator
    have hcancel :
        (Complex.I * deriv (fun s ↦ ψt i x s) t + (C_i : ℂ) * ψt i x t) * E =
        (-(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψt i z t) y) x +
          ((∑ j : Fin N, g i j * Complex.normSq (ψt j x t) : ℝ) : ℂ) * ψt i x t) * E := by
      linear_combination hpde + (C_i : ℂ) * ψt i x t * E * Complex.I_sq
    rw [sum_normSq_sub_bg_eq g kind a ψt i x t]
    linear_combination mul_right_cancel₀ (hE_ne t) hcancel
  · obtain ⟨hd1, hd2, hdt, hpde⟩ := hsol i x t
    have hE_ne := gaugeFactor_ne_zero g kind a i
    obtain ⟨hsp1, hsp2, hsp_eq⟩ := spatial_diff_and_deriv_gauge (hE_ne t) (fun y ↦ hψ i y t) x
    obtain ⟨htm1, htm_eq⟩ := temporal_diff_and_deriv_gauge hE_ne
      (hasDerivAt_gaugeFactor g kind a i t) (fun s ↦ hψ i x s)
    refine ⟨hsp1.mpr hd1, hsp2.mpr hd2, htm1.mpr hdt, ?_⟩
    have hnorm : ∀ j : Fin N, Complex.normSq (ψ j x t) = Complex.normSq (ψt j x t) := fun j ↦ by
      rw [hψ j x t, Complex.normSq_mul, normSq_exp_I_ofReal, mul_one]
    rw [htm_eq hdt, hsp_eq, hψ i x t]
    simp_rw [hnorm, Complex.ofReal_neg]
    set E := Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ))
    set C_i : ℝ := ∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator
    rw [sum_normSq_sub_bg_eq g kind a ψt i x t] at hpde
    linear_combination E * hpde - (C_i : ℂ) * ψt i x t * E * Complex.I_sq

/-! ### 2. Shifted and Unshifted Soliton Intensity Identities -/

/-- Background-subtracted squared modulus of `shiftedSolitonComponent`:
`|ψ̃_i(x, t)|^2 - a_i^2 δ_{D,i} = α_i f_i^2 sech^2(w (x - v t))`. -/
theorem normSq_shiftedSolitonComponent_sub (k : SolitonKind) (f_i a_i w v x t : ℝ)
    (hdark : k = .dark → f_i ^ 2 ≤ a_i ^ 2) :
    Complex.normSq (shiftedSolitonComponent k f_i a_i w v x t) -
      a_i ^ 2 * k.darkIndicator =
        k.sign * f_i ^ 2 * Real.sech (w * (x - v * t)) ^ 2 := by
  cases k with
  | bright =>
    rw [shiftedSolitonComponent_bright, SolitonKind.darkIndicator_bright, SolitonKind.sign_bright,
      Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_I_ofReal]
    ring
  | dark =>
    have hle : f_i ^ 2 ≤ a_i ^ 2 := hdark rfl
    rw [shiftedSolitonComponent_dark, SolitonKind.darkIndicator_dark, SolitonKind.sign_dark]
    have hre : (Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ) +
        (f_i * Real.tanh (w * (x - v * t)) : ℝ)).re = f_i * Real.tanh (w * (x - v * t)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_add]
    have him : (Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ) +
        (f_i * Real.tanh (w * (x - v * t)) : ℝ)).im = Real.sqrt (a_i ^ 2 - f_i ^ 2) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]
    rw [Complex.normSq_apply, hre, him, ← sq, ← sq, Real.sq_sqrt (sub_nonneg.mpr hle)]
    linear_combination -f_i ^ 2 * Real.one_sub_tanh_sq_eq_sech_sq (w * (x - v * t))

/-- Exact squared modulus of the full vector soliton component `solitonComponent`:
`|ψ_i(x, t)|^2 = a_i^2 δ_{D,i} + α_i f_i^2 sech^2(w (x - v t))`. -/
theorem normSq_solitonComponent_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) (i : Fin N) (x t : ℝ)
    (hdark : kind i = .dark → f i ^ 2 ≤ a i ^ 2) :
    Complex.normSq (solitonComponent g kind f a w v i x t) =
      a i ^ 2 * (kind i).darkIndicator +
        (kind i).sign * f i ^ 2 * Real.sech (w * (x - v * t)) ^ 2 := by
  rw [solitonComponent_def, Complex.normSq_mul, normSq_exp_I_ofReal, mul_one]
  linarith [normSq_shiftedSolitonComponent_sub (kind i) (f i) (a i) w v x t hdark]

/-- Total density `∑_i |ψ_i(x, t)|^2` across all `N` components:
`∑_i a_i^2 δ_{D,i} + (∑_i α_i f_i^2) sech^2(w (x - v t))`. -/
theorem total_density_solitonComponent_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v x t : ℝ)
    (hdark : ∀ i : Fin N, kind i = .dark → f i ^ 2 ≤ a i ^ 2) :
    ∑ i : Fin N, Complex.normSq (solitonComponent g kind f a w v i x t) =
      (∑ i : Fin N, a i ^ 2 * (kind i).darkIndicator) +
        (∑ i : Fin N, (kind i).sign * f i ^ 2) * Real.sech (w * (x - v * t)) ^ 2 := by
  simp_rw [fun i ↦ normSq_solitonComponent_eq g kind f a w v i x t (hdark i),
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Uniform-total-density (spin-soliton) condition: when `∑_i α_i f_i^2 = 0`, the total
density `∑_i |ψ_i(x, t)|^2` is constant in space and time and equals `∑_i a_i^2 δ_{D,i}`. -/
theorem spin_soliton_uniform_total_density {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v x t : ℝ)
    (hdark : ∀ i : Fin N, kind i = .dark → f i ^ 2 ≤ a i ^ 2)
    (hbal : ∑ i : Fin N, (kind i).sign * f i ^ 2 = 0) :
    ∑ i : Fin N, Complex.normSq (solitonComponent g kind f a w v i x t) =
      ∑ i : Fin N, a i ^ 2 * (kind i).darkIndicator := by
  rw [total_density_solitonComponent_eq g kind f a w v x t hdark, hbal, zero_mul, add_zero]

/-! ### 3. Spatial and Temporal Derivatives of Shifted Soliton Components -/

private theorem hasDerivAt_arg_x (w v x t : ℝ) :
    HasDerivAt (fun y ↦ w * (y - v * t)) w x :=
  hasDerivAt_congr (fun _ ↦ rfl) (((hasDerivAt_id x).sub_const (v * t)).const_mul w) (by ring)

private theorem hasDerivAt_arg_t (w v x t : ℝ) :
    HasDerivAt (fun s ↦ w * (x - v * s)) (-w * v) t :=
  hasDerivAt_congr (fun _ ↦ rfl)
    (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).const_mul w) (by ring)

private theorem hasDerivAt_bright_env_x (f_i w v x t : ℝ) :
    HasDerivAt (fun y ↦ f_i * Real.sech (w * (y - v * t)))
      (-f_i * w * Real.sech (w * (x - v * t)) * Real.tanh (w * (x - v * t))) x := by
  convert ((Real.hasDerivAt_sech (w * (x - v * t))).comp x
    (hasDerivAt_arg_x w v x t)).const_mul f_i using 1
  · ext y; rfl
  · ring

private theorem hasDerivAt_bright_env_t (f_i w v x t : ℝ) :
    HasDerivAt (fun s ↦ f_i * Real.sech (w * (x - v * s)))
      (f_i * w * v * Real.sech (w * (x - v * t)) * Real.tanh (w * (x - v * t))) t := by
  convert ((Real.hasDerivAt_sech (w * (x - v * t))).comp t
    (hasDerivAt_arg_t w v x t)).const_mul f_i using 1
  · ext s; rfl
  · ring

private theorem hasDerivAt_bright_exp_x (w v x t : ℝ) :
    HasDerivAt
      (fun y ↦
        Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * t + (y - v * t) * v : ℝ) : ℂ)))
      (Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v : ℝ) : ℂ)) *
        (Complex.I * (v : ℂ))) x :=
  Complex.hasDerivAt_exp _ |>.comp x
    ((hasDerivAt_congr (fun _ ↦ rfl) ((hasDerivAt_const x _).add
      (((hasDerivAt_id x).sub_const (v * t)).mul_const v)) (by ring)).ofReal_comp.const_mul
        Complex.I)

private theorem hasDerivAt_bright_exp_t (w v x t : ℝ) :
    HasDerivAt
      (fun s ↦
        Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * s + (x - v * s) * v : ℝ) : ℂ)))
      (Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v : ℝ) : ℂ)) *
        (Complex.I * (((1 / 2) * (w ^ 2 - v ^ 2) : ℝ) : ℂ))) t :=
  Complex.hasDerivAt_exp _ |>.comp t
    ((hasDerivAt_congr (fun _ ↦ rfl) (((hasDerivAt_id t).const_mul _).add
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).mul_const v))
      (by ring)).ofReal_comp.const_mul Complex.I)

/-- First spatial `HasDerivAt` formula for a bright soliton component
`shiftedSolitonComponent .bright`. -/
theorem hasDerivAt_shiftedSolitonComponent_bright_x (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun y ↦ shiftedSolitonComponent .bright f_i a_i w v y t)
      (shiftedSolitonComponent .bright f_i a_i w v x t *
        (((-(w * Real.tanh (w * (x - v * t))) : ℝ) : ℂ) + Complex.I * (v : ℂ))) x := by
  refine hasDerivAt_congr
    (fun y ↦ shiftedSolitonComponent_bright f_i a_i w v y t)
    ((hasDerivAt_bright_env_x f_i w v x t).ofReal_comp.mul (hasDerivAt_bright_exp_x w v x t)) ?_
  rw [shiftedSolitonComponent_bright]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- First spatial `deriv` formula for a bright soliton component. -/
theorem deriv_shiftedSolitonComponent_bright_x (f_i a_i w v x t : ℝ) :
    deriv (fun y ↦ shiftedSolitonComponent .bright f_i a_i w v y t) x =
      shiftedSolitonComponent .bright f_i a_i w v x t *
        (((-(w * Real.tanh (w * (x - v * t))) : ℝ) : ℂ) + Complex.I * (v : ℂ)) :=
  (hasDerivAt_shiftedSolitonComponent_bright_x f_i a_i w v x t).deriv

/-- Second spatial `HasDerivAt` formula for a bright soliton component. -/
theorem hasDerivAt_deriv_shiftedSolitonComponent_bright_x (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .bright f_i a_i w v z t) y)
      (shiftedSolitonComponent .bright f_i a_i w v x t *
        (((w ^ 2 - v ^ 2 - 2 * w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) -
          Complex.I * ((2 * w * v * Real.tanh (w * (x - v * t)) : ℝ) : ℂ))) x := by
  have hre : HasDerivAt (fun y ↦ -(w * Real.tanh (w * (y - v * t))))
      (-(w ^ 2 * Real.sech (w * (x - v * t)) ^ 2)) x := by
    convert (((hasDerivAt_tanh_sech_sq (w * (x - v * t))).comp x
      (hasDerivAt_arg_x w v x t)).const_mul w).neg using 1
    · ext y; rfl
    · ring
  have hfactor : HasDerivAt
      (fun y ↦ (((-(w * Real.tanh (w * (y - v * t))) : ℝ) : ℂ) + Complex.I * (v : ℂ)))
      (((-(w ^ 2 * Real.sech (w * (x - v * t)) ^ 2) : ℝ) : ℂ)) x := by
    simpa only [add_zero] using hre.ofReal_comp.add_const (Complex.I * (v : ℂ))
  refine hasDerivAt_congr
    (fun y ↦ deriv_shiftedSolitonComponent_bright_x f_i a_i w v y t)
    ((hasDerivAt_shiftedSolitonComponent_bright_x f_i a_i w v x t).mul hfactor) ?_
  have h1 : (w * Real.tanh (w * (x - v * t))) ^ 2 =
      w ^ 2 - w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 := by
    linear_combination -w ^ 2 * Real.one_sub_tanh_sq_eq_sech_sq (w * (x - v * t))
  have hrel : ((w : ℂ) * (Real.tanh (w * (x - v * t)) : ℂ)) ^ 2 =
      (w : ℂ) ^ 2 - (w : ℂ) ^ 2 * (Real.sech (w * (x - v * t)) : ℂ) ^ 2 := by
    exact_mod_cast h1
  simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  linear_combination shiftedSolitonComponent .bright f_i a_i w v x t *
    (-hrel - (v : ℂ) ^ 2 * Complex.I_sq)

/-- Second spatial `deriv` formula for a bright soliton component. -/
theorem deriv_deriv_shiftedSolitonComponent_bright_x (f_i a_i w v x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .bright f_i a_i w v z t) y) x =
      shiftedSolitonComponent .bright f_i a_i w v x t *
        (((w ^ 2 - v ^ 2 - 2 * w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) -
          Complex.I * ((2 * w * v * Real.tanh (w * (x - v * t)) : ℝ) : ℂ)) :=
  (hasDerivAt_deriv_shiftedSolitonComponent_bright_x f_i a_i w v x t).deriv

/-- First temporal `HasDerivAt` formula for a bright soliton component. -/
theorem hasDerivAt_shiftedSolitonComponent_bright_t (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun s ↦ shiftedSolitonComponent .bright f_i a_i w v x s)
      (shiftedSolitonComponent .bright f_i a_i w v x t *
        (((w * v * Real.tanh (w * (x - v * t)) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * (w ^ 2 - v ^ 2) : ℝ) : ℂ))) t := by
  refine hasDerivAt_congr
    (fun s ↦ shiftedSolitonComponent_bright f_i a_i w v x s)
    ((hasDerivAt_bright_env_t f_i w v x t).ofReal_comp.mul (hasDerivAt_bright_exp_t w v x t)) ?_
  rw [shiftedSolitonComponent_bright]
  simp only [Complex.ofReal_mul]
  ring

/-- First temporal `deriv` formula for a bright soliton component. -/
theorem deriv_shiftedSolitonComponent_bright_t (f_i a_i w v x t : ℝ) :
    deriv (fun s ↦ shiftedSolitonComponent .bright f_i a_i w v x s) t =
      shiftedSolitonComponent .bright f_i a_i w v x t *
        (((w * v * Real.tanh (w * (x - v * t)) : ℝ) : ℂ) +
          Complex.I * (((1 / 2) * (w ^ 2 - v ^ 2) : ℝ) : ℂ)) :=
  (hasDerivAt_shiftedSolitonComponent_bright_t f_i a_i w v x t).deriv

/-- First spatial `HasDerivAt` formula for a dark soliton component
`shiftedSolitonComponent .dark`. -/
theorem hasDerivAt_shiftedSolitonComponent_dark_x (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun y ↦ shiftedSolitonComponent .dark f_i a_i w v y t)
      ((f_i * w * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) x := by
  have hre : HasDerivAt (fun y ↦ f_i * Real.tanh (w * (y - v * t)))
      (f_i * w * Real.sech (w * (x - v * t)) ^ 2) x := by
    convert ((hasDerivAt_tanh_sech_sq (w * (x - v * t))).comp x
      (hasDerivAt_arg_x w v x t)).const_mul f_i using 1
    · ext y; rfl
    · ring
  exact hasDerivAt_congr (fun y ↦ shiftedSolitonComponent_dark f_i a_i w v y t)
    (hre.ofReal_comp.const_add (Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ))) rfl

/-- First spatial `deriv` formula for a dark soliton component. -/
theorem deriv_shiftedSolitonComponent_dark_x (f_i a_i w v x t : ℝ) :
    deriv (fun y ↦ shiftedSolitonComponent .dark f_i a_i w v y t) x =
      ((f_i * w * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) :=
  (hasDerivAt_shiftedSolitonComponent_dark_x f_i a_i w v x t).deriv

/-- Second spatial `HasDerivAt` formula for a dark soliton component. -/
theorem hasDerivAt_deriv_shiftedSolitonComponent_dark_x (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .dark f_i a_i w v z t) y)
      ((-2 * f_i * w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 *
        Real.tanh (w * (x - v * t)) : ℝ) : ℂ) x := by
  have hre : HasDerivAt (fun y ↦ f_i * w * Real.sech (w * (y - v * t)) ^ 2)
      (-2 * f_i * w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 * Real.tanh (w * (x - v * t))) x := by
    convert ((hasDerivAt_sech_sq (w * (x - v * t))).comp x
      (hasDerivAt_arg_x w v x t)).const_mul (f_i * w) using 1
    · ext y; rfl
    · ring
  exact hasDerivAt_congr
    (fun y ↦ deriv_shiftedSolitonComponent_dark_x f_i a_i w v y t) hre.ofReal_comp rfl

/-- Second spatial `deriv` formula for a dark soliton component. -/
theorem deriv_deriv_shiftedSolitonComponent_dark_x (f_i a_i w v x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .dark f_i a_i w v z t) y) x =
      ((-2 * f_i * w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 * Real.tanh (w * (x -
        v * t)) : ℝ) : ℂ) :=
  (hasDerivAt_deriv_shiftedSolitonComponent_dark_x f_i a_i w v x t).deriv

/-- First temporal `HasDerivAt` formula for a dark soliton component. -/
theorem hasDerivAt_shiftedSolitonComponent_dark_t (f_i a_i w v x t : ℝ) :
    HasDerivAt (fun s ↦ shiftedSolitonComponent .dark f_i a_i w v x s)
      ((-f_i * w * v * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) t := by
  have hre : HasDerivAt (fun s ↦ f_i * Real.tanh (w * (x - v * s)))
      (-f_i * w * v * Real.sech (w * (x - v * t)) ^ 2) t := by
    convert ((hasDerivAt_tanh_sech_sq (w * (x - v * t))).comp t
      (hasDerivAt_arg_t w v x t)).const_mul f_i using 1
    · ext s; rfl
    · ring
  exact hasDerivAt_congr (fun s ↦ shiftedSolitonComponent_dark f_i a_i w v x s)
    (hre.ofReal_comp.const_add (Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ))) rfl

/-- First temporal `deriv` formula for a dark soliton component. -/
theorem deriv_shiftedSolitonComponent_dark_t (f_i a_i w v x t : ℝ) :
    deriv (fun s ↦ shiftedSolitonComponent .dark f_i a_i w v x s) t =
      ((-f_i * w * v * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) :=
  (hasDerivAt_shiftedSolitonComponent_dark_t f_i a_i w v x t).deriv

/-- Linear Schrödinger dispersion relation satisfied by a bright soliton component unconditionally
in `(f_i, a_i, w, v)`:
`i ∂_t ψ̃_i + (1/2) ∂_{xx} ψ̃_i = -w^2 sech^2(w (x - v t)) ψ̃_i`. -/
theorem shiftedSolitonComponent_bright_linear_pde (f_i a_i w v x t : ℝ) :
    Complex.I * deriv (fun s ↦ shiftedSolitonComponent .bright f_i a_i w v x s) t +
      (1 / 2 : ℂ) *
        deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .bright f_i a_i w v z t) y) x =
      ((-w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) *
        shiftedSolitonComponent .bright f_i a_i w v x t := by
  rw [deriv_shiftedSolitonComponent_bright_t, deriv_deriv_shiftedSolitonComponent_bright_x]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination shiftedSolitonComponent .bright f_i a_i w v x t *
    ((1 / 2 : ℂ) * ((w : ℂ) ^ 2 - (v : ℂ) ^ 2) * Complex.I_sq)

/-- Linear Schrödinger dispersion relation satisfied by a dark soliton component when
`v * f_i = w * √(a_i^2 - f_i^2)`:
`i ∂_t ψ̃_i + (1/2) ∂_{xx} ψ̃_i = -w^2 sech^2(w (x - v t)) ψ̃_i`. -/
theorem shiftedSolitonComponent_dark_linear_pde (f_i a_i w v x t : ℝ)
    (hv : v * f_i = w * Real.sqrt (a_i ^ 2 - f_i ^ 2)) :
    Complex.I * deriv (fun s ↦ shiftedSolitonComponent .dark f_i a_i w v x s) t +
      (1 / 2 : ℂ) *
        deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent .dark f_i a_i w v z t) y) x =
      ((-w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) *
        shiftedSolitonComponent .dark f_i a_i w v x t := by
  rw [deriv_shiftedSolitonComponent_dark_t, deriv_deriv_shiftedSolitonComponent_dark_x,
    shiftedSolitonComponent_dark]
  have hvC : (v : ℂ) * (f_i : ℂ) = (w : ℂ) * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℂ) := by
    exact_mod_cast hv
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination
    -Complex.I * (w : ℂ) * (Real.sech (w * (x - v * t)) : ℂ) ^ 2 * hvC

/-- Unified linear Schrödinger dispersion relation for any `k : SolitonKind`. -/
theorem shiftedSolitonComponent_linear_pde (k : SolitonKind) (f_i a_i w v x t : ℝ)
    (hdark : k = .dark → v * f_i = w * Real.sqrt (a_i ^ 2 - f_i ^ 2)) :
    Complex.I * deriv (fun s ↦ shiftedSolitonComponent k f_i a_i w v x s) t +
      (1 / 2 : ℂ) *
        deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent k f_i a_i w v z t) y) x =
      ((-w ^ 2 * Real.sech (w * (x - v * t)) ^ 2 : ℝ) : ℂ) *
        shiftedSolitonComponent k f_i a_i w v x t := by
  cases k with
  | bright => exact shiftedSolitonComponent_bright_linear_pde f_i a_i w v x t
  | dark => exact shiftedSolitonComponent_dark_linear_pde f_i a_i w v x t (hdark rfl)

/-! ### 4. Main $N$-Component Exact Vector Soliton Theorem -/

/-- The shifted vector soliton profile `ψ̃_i(x, t)` solves `IsShiftedCNLSESolution` whenever
`(kind, f, a, w, v)` satisfies `IsSolitonParamValid g kind f a w v`. -/
theorem shiftedSolitonComponent_isShiftedCNLSESolution {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ)
    (hvalid : IsSolitonParamValid g kind f a w v) :
    IsShiftedCNLSESolution g kind a
      (fun i x t ↦ shiftedSolitonComponent (kind i) (f i) (a i) w v x t) := by
  rw [isShiftedCNLSESolution_iff]
  intro i x t
  rcases (isSolitonParamValid_iff g kind f a w v).mp hvalid with ⟨hsum, hdark⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases kind i <;>
      [exact (hasDerivAt_shiftedSolitonComponent_bright_x _ _ w v x t).differentiableAt;
       exact (hasDerivAt_shiftedSolitonComponent_dark_x _ _ w v x t).differentiableAt]
  · cases kind i <;>
      [exact (hasDerivAt_deriv_shiftedSolitonComponent_bright_x _ _ w v x t).differentiableAt;
       exact (hasDerivAt_deriv_shiftedSolitonComponent_dark_x _ _ w v x t).differentiableAt]
  · cases kind i <;>
      [exact (hasDerivAt_shiftedSolitonComponent_bright_t _ _ w v x t).differentiableAt;
       exact (hasDerivAt_shiftedSolitonComponent_dark_t _ _ w v x t).differentiableAt]
  · have hpde := shiftedSolitonComponent_linear_pde (kind i) (f i) (a i) w v x t
      (fun hk ↦ (hdark i hk).2)
    have hterm : ∀ j : Fin N,
        g i j * (Complex.normSq (shiftedSolitonComponent (kind j) (f j) (a j) w v x t) -
          a j ^ 2 * (kind j).darkIndicator) =
        (g i j * ((kind j).sign * f j ^ 2)) * Real.sech (w * (x - v * t)) ^ 2 := fun j ↦ by
      rw [normSq_shiftedSolitonComponent_sub (kind j) (f j) (a j) w v x t
        (fun hk ↦ (hdark j hk).1)]
      ring
    have hw : ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) = -w ^ 2 := by linarith [hsum i]
    simp_rw [hterm, ← Finset.sum_mul, hw]
    linear_combination hpde

/-- **Main Theorem**: For any `N : ℕ`, any coupling matrix `g : Matrix (Fin N) (Fin N) ℝ`, any
soliton polarity assignment `kind : Fin N → SolitonKind`, and any parameters `(f, a, w, v)`
satisfying `IsSolitonParamValid g kind f a w v`, the exact vector soliton wavefunction
`solitonComponent g kind f a w v` is a classical solution of the $N$-component CNLSE
`IsCNLSESolution g (solitonComponent g kind f a w v)`. -/
theorem solitonComponent_isCNLSESolution {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ)
    (hvalid : IsSolitonParamValid g kind f a w v) :
    IsCNLSESolution g (solitonComponent g kind f a w v) :=
  (isCNLSESolution_phaseShift_iff g kind a
    (solitonComponent g kind f a w v)
    (fun i x t ↦ shiftedSolitonComponent (kind i) (f i) (a i) w v x t)
    (fun i x t ↦ solitonComponent_def g kind f a w v i x t)).mpr
    (shiftedSolitonComponent_isShiftedCNLSESolution g kind f a w v hvalid)

private theorem tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  exact div_ne_zero (by linarith) (Real.cosh_pos 1).ne'

private theorem shifted_pde_at_zero {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ)
    (hdark_le : ∀ j : Fin N, kind j = .dark → f j ^ 2 ≤ a j ^ 2)
    (hshifted : IsShiftedCNLSESolution g kind a
      (fun j x t ↦ shiftedSolitonComponent (kind j) (f j) (a j) w v x t))
    (i : Fin N) (x : ℝ) :
    Complex.I * deriv (fun s ↦ shiftedSolitonComponent (kind i) (f i) (a i) w v x s) 0 =
      -(1 / 2 : ℂ) *
        deriv (fun y ↦ deriv (fun z ↦ shiftedSolitonComponent (kind i) (f i) (a i) w v z 0) y) x +
      (((∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) * Real.sech (w * x) ^ 2 : ℝ) : ℂ) *
        shiftedSolitonComponent (kind i) (f i) (a i) w v x 0 := by
  have hpde := ((isShiftedCNLSESolution_iff g kind a _).mp hshifted i x 0).2.2.2
  have hterm : ∀ j : Fin N,
      g i j * (Complex.normSq (shiftedSolitonComponent (kind j) (f j) (a j) w v x 0) -
        a j ^ 2 * (kind j).darkIndicator) =
      (g i j * ((kind j).sign * f j ^ 2)) * Real.sech (w * x) ^ 2 := fun j ↦ by
    rw [normSq_shiftedSolitonComponent_sub (kind j) (f j) (a j) w v x 0 (hdark_le j)]
    simp only [mul_zero, sub_zero, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul] at hpde
  exact hpde

/-- Necessary and sufficient characterization of exact $N$-component vector soliton solutions:
for `w ≠ 0`, `f_i ≠ 0`, and `f_i^2 ≤ a_i^2` on dark components, `solitonComponent g kind f a w v`
solves the CNLSE if and only if `IsSolitonParamValid g kind f a w v`. -/
theorem isCNLSESolution_solitonComponent_iff {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ)
    (hw : w ≠ 0) (hf : ∀ i : Fin N, f i ≠ 0)
    (hdark_le : ∀ i : Fin N, kind i = .dark → f i ^ 2 ≤ a i ^ 2) :
    IsCNLSESolution g (solitonComponent g kind f a w v) ↔
      IsSolitonParamValid g kind f a w v := by
  refine ⟨fun hsol ↦ ?_, solitonComponent_isCNLSESolution g kind f a w v⟩
  have hshifted := (isCNLSESolution_phaseShift_iff g kind a (solitonComponent g kind f a w v)
    (fun j x t ↦ shiftedSolitonComponent (kind j) (f j) (a j) w v x t)
    (fun j x t ↦ solitonComponent_def g kind f a w v j x t)).mp hsol
  have hp0_all := shifted_pde_at_zero g kind f a w v hdark_le hshifted
  have hsum : ∀ i : Fin N, ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) + w ^ 2 = 0 := by
    intro i
    set S : ℝ := ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)
    cases hk : kind i with
    | bright =>
      have hp0 := hp0_all i 0
      simp only [hk] at hp0
      have hlin := shiftedSolitonComponent_bright_linear_pde (f i) (a i) w v 0 0
      have hpsi0 : shiftedSolitonComponent .bright (f i) (a i) w v 0 0 = (f i : ℂ) := by
        simp [shiftedSolitonComponent_bright, Real.sech_zero]
      have hsech0 : Real.sech (w * 0) = 1 := by simp [Real.sech_zero]
      have hsech0' : Real.sech (w * (0 - v * 0)) = 1 := by simp [Real.sech_zero]
      rw [hpsi0, hsech0] at hp0
      rw [hpsi0, hsech0'] at hlin
      have hmul : (S : ℂ) * (f i : ℂ) = ((-w ^ 2 : ℝ) : ℂ) * (f i : ℂ) := by
        simp only [one_pow, mul_one] at hp0 hlin
        linear_combination -hp0 + hlin
      have hC := Complex.ofReal_inj.mp (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hf i)) hmul)
      linarith
    | dark =>
      have hp1 := hp0_all i (1 / w)
      rw [hk, deriv_shiftedSolitonComponent_dark_t, deriv_deriv_shiftedSolitonComponent_dark_x,
        shiftedSolitonComponent_dark,
        show -(1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℝ) : ℂ) by norm_num] at hp1
      have hre := congrArg Complex.re hp1
      simp only [mul_zero, sub_zero, mul_one_div_cancel hw, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_self,
        mul_zero] at hre
      have hnz : f i * Real.sech 1 ^ 2 * Real.tanh 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hf i) (pow_ne_zero 2 (Real.sech_pos 1).ne')) tanh_one_ne_zero
      exact (mul_eq_zero.mp (by linear_combination -hre)).resolve_right hnz
  refine (isSolitonParamValid_iff g kind f a w v).mpr ⟨hsum, fun i hk ↦ ⟨hdark_le i hk, ?_⟩⟩
  have hp0 := hp0_all i 0
  rw [hk, deriv_shiftedSolitonComponent_dark_t, deriv_deriv_shiftedSolitonComponent_dark_x,
    shiftedSolitonComponent_dark,
    show -(1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℝ) : ℂ) by norm_num] at hp0
  have him := congrArg Complex.im hp0
  simp only [mul_zero, sub_zero, Real.sech_zero, Real.tanh_zero, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero,
    zero_add] at him
  have hSi : ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) = -w ^ 2 := by linarith [hsum i]
  rw [hSi] at him
  exact mul_left_cancel₀ hw (by linarith)

/-! ### 5. Dark Soliton Velocity and Background-Ratio Relations -/

/-- Exact dark soliton velocity relation `v = w √(a_i^2 - f_i^2) / f_i` for any dark component
with nonzero amplitude `f_i ≠ 0`. -/
theorem dark_velocity_eq {N : ℕ} {g : Matrix (Fin N) (Fin N) ℝ}
    {kind : Fin N → SolitonKind} {f a : Fin N → ℝ} {w v : ℝ}
    (hvalid : IsSolitonParamValid g kind f a w v)
    {i : Fin N} (hi : kind i = .dark) (hf : f i ≠ 0) :
    v = w * Real.sqrt (a i ^ 2 - f i ^ 2) / f i :=
  (eq_div_iff hf).mpr (((isSolitonParamValid_iff g kind f a w v).mp hvalid).2 i hi).2

/-- Squared background–amplitude proportionality `a_i^2 f_j^2 = a_j^2 f_i^2` between any two
dark components when `w ≠ 0`. -/
theorem dark_background_ratio_sq_eq {N : ℕ} {g : Matrix (Fin N) (Fin N) ℝ}
    {kind : Fin N → SolitonKind} {f a : Fin N → ℝ} {w v : ℝ}
    (hvalid : IsSolitonParamValid g kind f a w v)
    {i j : Fin N} (hi : kind i = .dark) (hj : kind j = .dark) (hw : w ≠ 0) :
    a i ^ 2 * f j ^ 2 = a j ^ 2 * f i ^ 2 := by
  have hvalid' := (isSolitonParamValid_iff g kind f a w v).mp hvalid
  rcases hvalid'.2 i hi with ⟨hlei, hvi⟩
  rcases hvalid'.2 j hj with ⟨hlej, hvj⟩
  have hcross : w * (Real.sqrt (a i ^ 2 - f i ^ 2) * f j) =
      w * (Real.sqrt (a j ^ 2 - f j ^ 2) * f i) := by
    calc w * (Real.sqrt (a i ^ 2 - f i ^ 2) * f j)
        = (w * Real.sqrt (a i ^ 2 - f i ^ 2)) * f j := by ring
      _ = (v * f i) * f j := by rw [← hvi]
      _ = (w * Real.sqrt (a j ^ 2 - f j ^ 2)) * f i := by rw [mul_right_comm, hvj]
      _ = w * (Real.sqrt (a j ^ 2 - f j ^ 2) * f i) := by ring
  have hsq := congrArg (· ^ 2) (mul_left_cancel₀ hw hcross)
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlei),
    Real.sq_sqrt (sub_nonneg.mpr hlej)] at hsq
  linarith

/-- Background-to-amplitude ratio constraint `a_i / a_j = f_i / f_j` between any two dark
components with nonnegative, nonzero backgrounds and amplitudes when `w ≠ 0`. -/
theorem dark_background_ratio_eq {N : ℕ} {g : Matrix (Fin N) (Fin N) ℝ}
    {kind : Fin N → SolitonKind} {f a : Fin N → ℝ} {w v : ℝ}
    (hvalid : IsSolitonParamValid g kind f a w v)
    {i j : Fin N} (hi : kind i = .dark) (hj : kind j = .dark) (hw : w ≠ 0)
    (hai : 0 ≤ a i) (haj : 0 ≤ a j) (hfi : 0 ≤ f i) (hfj : 0 ≤ f j)
    (haj_ne : a j ≠ 0) (hfj_ne : f j ≠ 0) :
    a i / a j = f i / f j := by
  have hsq : (a i * f j) ^ 2 = (a j * f i) ^ 2 := by
    linear_combination dark_background_ratio_sq_eq hvalid hi hj hw
  have hlin : a i * f j = f i * a j := by
    linarith [(sq_eq_sq₀ (mul_nonneg hai hfj) (mul_nonneg haj hfi)).mp hsq]
  exact (div_eq_div_iff haj_ne hfj_ne).mpr hlin

/-! ### 6. Integrable Manakov and Scalar (`N = 1`) Specializations -/

/-- Specialization of `IsSolitonParamValid` to the equal-coupling integrable Manakov model
`g i j = g₀` for a nonempty (`0 < N`) multi-component system: the `N` linear equations collapse
to the single scalar relation `g₀ ∑_j α_j f_j^2 + w^2 = 0`. -/
theorem manakov_isSolitonParamValid_iff {N : ℕ} (hN : 0 < N)
    (g : Matrix (Fin N) (Fin N) ℝ) (g₀ : ℝ) (hg : ∀ i j : Fin N, g i j = g₀)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) :
    IsSolitonParamValid g kind f a w v ↔
      (g₀ * ∑ j : Fin N, (kind j).sign * f j ^ 2) + w ^ 2 = 0 ∧
      (∀ i : Fin N, kind i = .dark →
        f i ^ 2 ≤ a i ^ 2 ∧ v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2)) := by
  rw [isSolitonParamValid_iff]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) + w ^ 2) =
      (g₀ * ∑ j : Fin N, (kind j).sign * f j ^ 2) + w ^ 2 := fun i ↦ by
    simp_rw [hg i, ← Finset.mul_sum]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, h2⟩⟩
  · simpa only [hrow ⟨0, hN⟩] using h1 ⟨0, hN⟩
  · rw [hrow i]; exact h1

/-- Exact vector soliton solution for the integrable Manakov model (`g i j = g₀`). -/
theorem manakov_solitonComponent_isCNLSESolution {N : ℕ} (hN : 0 < N)
    (g : Matrix (Fin N) (Fin N) ℝ) (g₀ : ℝ) (hg : ∀ i j : Fin N, g i j = g₀)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ)
    (hsum : (g₀ * ∑ j : Fin N, (kind j).sign * f j ^ 2) + w ^ 2 = 0)
    (hdark : ∀ i : Fin N, kind i = .dark →
      f i ^ 2 ≤ a i ^ 2 ∧ v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2)) :
    IsCNLSESolution g (solitonComponent g kind f a w v) :=
  solitonComponent_isCNLSESolution g kind f a w v
    ((manakov_isSolitonParamValid_iff hN g g₀ hg kind f a w v).mpr ⟨hsum, hdark⟩)

/-- Scalar (`N = 1`) exact bright soliton solution (`vectorletter.tex`, line 45):
for self-focusing coupling `g₀` with `g₀ f₀^2 + w^2 = 0`, the single-component bright profile
solves the scalar NLSE. -/
theorem scalar_bright_soliton (g₀ f₀ w v : ℝ) (a : Fin 1 → ℝ)
    (hw : g₀ * f₀ ^ 2 + w ^ 2 = 0) :
    IsSolitonParamValid (Matrix.of ![![g₀]]) (fun _ ↦ .bright) ![f₀] a w v ∧
      IsCNLSESolution (Matrix.of ![![g₀]])
        (solitonComponent (Matrix.of ![![g₀]]) (fun _ ↦ .bright) ![f₀] a w v) := by
  have hvalid : IsSolitonParamValid (Matrix.of ![![g₀]]) (fun _ ↦ .bright) ![f₀] a w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ SolitonKind.noConfusion hi⟩
    fin_cases i
    simpa using hw
  exact ⟨hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-- Scalar (`N = 1`) exact dark soliton solution (`vectorletter.tex`, line 45):
for defocusing coupling `g₀` with `-g₀ f₀^2 + w^2 = 0`, `f₀^2 ≤ a₀^2`, and
`v f₀ = w √(a₀^2 - f₀^2)`, the single-component dark profile solves the scalar NLSE. -/
theorem scalar_dark_soliton (g₀ f₀ a₀ w v : ℝ)
    (hw : -g₀ * f₀ ^ 2 + w ^ 2 = 0) (ha : f₀ ^ 2 ≤ a₀ ^ 2)
    (hv : v * f₀ = w * Real.sqrt (a₀ ^ 2 - f₀ ^ 2)) :
    IsSolitonParamValid (Matrix.of ![![g₀]]) (fun _ ↦ .dark) ![f₀] ![a₀] w v ∧
      IsCNLSESolution (Matrix.of ![![g₀]])
        (solitonComponent (Matrix.of ![![g₀]]) (fun _ ↦ .dark) ![f₀] ![a₀] w v) := by
  have hvalid : IsSolitonParamValid (Matrix.of ![![g₀]]) (fun _ ↦ .dark) ![f₀] ![a₀] w v := by
    rw [isSolitonParamValid_iff]
    refine ⟨fun i ↦ ?_, fun i _ ↦ ?_⟩ <;> fin_cases i
    · simpa [neg_mul] using hw
    · exact ⟨ha, hv⟩
  exact ⟨hvalid, solitonComponent_isCNLSESolution _ _ _ _ _ _ hvalid⟩

/-! ### 7. Unconditional Non-Degenerate Soliton Solution Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for `solitonComponent_isCNLSESolution`:
a two-component (`N = 2`) non-Manakov system with unequal symmetric couplings
`g₁₁ = 1/2, g₁₂ = 1, g₂₂ = 5/4`, strictly positive width `w > 0`, nonzero velocity `v ≠ 0`, and
nonzero bright/dark amplitudes `f 0 ≠ 0, f 1 ≠ 0` satisfying `IsSolitonParamValid` and
`IsCNLSESolution`. -/
theorem exists_nondegenerate_soliton_solution :
    ∃ (g : Matrix (Fin 2) (Fin 2) ℝ) (kind : Fin 2 → SolitonKind)
      (f a : Fin 2 → ℝ) (w v : ℝ),
      g 0 0 ≠ g 0 1 ∧ g.IsSymm ∧ 0 < w ∧ v ≠ 0 ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧
      IsSolitonParamValid g kind f a w v ∧
      IsCNLSESolution g (solitonComponent g kind f a w v) := by
  let g : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1, 5 / 4]
  let kind : Fin 2 → SolitonKind := ![.bright, .dark]
  let f : Fin 2 → ℝ := ![1, Real.sqrt 2]
  let a : Fin 2 → ℝ := ![0, 2]
  let w : ℝ := Real.sqrt (3 / 2)
  have hw : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  have hsymm : g.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hvalid : IsSolitonParamValid g kind f a w w := by
    rw [isSolitonParamValid_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      fin_cases i <;>
        · dsimp [g, kind, f, w]
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    · fin_cases i
      · simp [kind] at hi
      · refine ⟨by change (Real.sqrt 2) ^ 2 ≤
        (2 : ℝ) ^ 2; rw [Real.sq_sqrt (by norm_num)]; norm_num,
          ?_⟩
        change w * Real.sqrt 2 = w * Real.sqrt ((2 : ℝ) ^ 2 - (Real.sqrt 2) ^ 2)
        rw [Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 - 2 = 2 by norm_num]
  exact ⟨g, kind, f, a, w, w, by norm_num [g], hsymm, hw, hw.ne', by simp [f], by simp [f],
    hvalid, solitonComponent_isCNLSESolution g kind f a w w hvalid⟩

end Papers.arxiv_2208_05696
