/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.CutoffEnergyPolar
public import Papers.arxiv_2212_05809.EnergyFluxBounds
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Annular Energy Flux Estimates in Case (iii) (`I₂, I₄`)

Formalizes the Case (iii) annular energy flux bounds `\eqref{eq: I2_estimate_case3}` and
`\eqref{eq: I4_estimate_case3}` in Section 3.3 of `arXiv:2212.05809`, bounding `|I₂|` and `|I₄|`
by `C R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}` under radial-weighted boundedness `(r u^r, r b^r) ∈ L^∞`.

## Main declarations

* `Papers.arxiv_2212_05809.energyFlux_I2_I4_case3_le`:
  uniform `R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}` bounds for `|I₂|` and `|I₄|` in Case (iii).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.3:
* Equations `\eqref{eq: I2_estimate_case3}` and `\eqref{eq: I4_estimate_case3}` (lines 634--640):
  `energyFlux_I2_I4_case3_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section EnergyFluxCase3
private abbrev e3F (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private lemma continuous_param_intF {α : Type*} [TopologicalSpace α]
    {F : α × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : α ↦ ∫ y in a..b, F (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

private lemma contDiff_cylPointF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) =
      fun p ↦ (r p * Real.cos (θ p)) • e3F 0 + (r p * Real.sin (θ p)) • e3F 1 +
        (z p) • e3F 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3F, EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hr.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hz.smul contDiff_const)

private lemma continuous_cylPointF {E : Type*} [TopologicalSpace E]
    {r θ z : E → ℝ} (hr : Continuous r) (hθ : Continuous θ) (hz : Continuous z) :
    Continuous (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) =
      fun p ↦ (r p * Real.cos (θ p)) • e3F 0 + (r p * Real.sin (θ p)) • e3F 1 +
        (z p) • e3F 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3F, EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.continuous_cos.comp hθ)).smul continuous_const).add
    ((hr.mul (Real.continuous_sin.comp hθ)).smul continuous_const)).add (hz.smul continuous_const)

private lemma continuous_vecPartialDerivF
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (i j : Fin 3) :
    Continuous (fun x ↦ vecPartialDeriv i u x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma continuous_gradNormSq3F
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) : Continuous (gradNormSq3 u) := by
  have h := continuous_vecPartialDerivF hu
  have heq : gradNormSq3 u = fun x ↦
      (vecPartialDeriv 0 u x 0 ^ 2 + vecPartialDeriv 0 u x 1 ^ 2 + vecPartialDeriv 0 u x 2 ^ 2) +
      (vecPartialDeriv 1 u x 0 ^ 2 + vecPartialDeriv 1 u x 1 ^ 2 + vecPartialDeriv 1 u x 2 ^ 2) +
      (vecPartialDeriv 2 u x 0 ^ 2 + vecPartialDeriv 2 u x 1 ^ 2 +
        vecPartialDeriv 2 u x 2 ^ 2) := by
    funext x; simp only [gradNormSq3_def, Fin.sum_univ_three]
  rw [heq]
  exact ((((h 0 0).pow 2).add ((h 0 1).pow 2) |>.add ((h 0 2).pow 2)).add
    (((h 1 0).pow 2).add ((h 1 1).pow 2) |>.add ((h 1 2).pow 2))).add
    (((h 2 0).pow 2).add ((h 2 1).pow 2) |>.add ((h 2 2).pow 2))

private lemma continuous_curl3F
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiff ℝ ∞ b) : Continuous (curl3 b) := by
  have h := continuous_vecPartialDerivF hb
  have heq : curl3 b = fun x ↦
      (vecPartialDeriv 1 b x 2 - vecPartialDeriv 2 b x 1) • e3F 0 +
      (vecPartialDeriv 2 b x 0 - vecPartialDeriv 0 b x 2) • e3F 1 +
      (vecPartialDeriv 0 b x 1 - vecPartialDeriv 1 b x 0) • e3F 2 := by
    funext x; ext i
    have hd := hb.differentiable (by simp) x
    fin_cases i <;> simp [curl3_def, vec3_apply, e3F, EuclideanSpace.single,
      vecPartialDeriv_coord hd]
  rw [heq]
  exact ((((h 1 2).sub (h 2 1)).smul continuous_const).add
    (((h 2 0).sub (h 0 2)).smul continuous_const)).add
    (((h 0 1).sub (h 1 0)).smul continuous_const)

private lemma continuous_cross3F
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ cross3 (f x) (g x)) := by
  have hc : ∀ k : Fin 3, Continuous (fun x ↦ f x k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hf
  have hd : ∀ k : Fin 3, Continuous (fun x ↦ g x k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hg
  have heq : (fun x ↦ cross3 (f x) (g x)) = fun x ↦
      (f x 1 * g x 2 - f x 2 * g x 1) • e3F 0 +
      (f x 2 * g x 0 - f x 0 * g x 2) • e3F 1 +
      (f x 0 * g x 1 - f x 1 * g x 0) • e3F 2 := by
    funext x; ext i; fin_cases i <;> simp [cross3_def, vec3_apply, e3F, EuclideanSpace.single]
  rw [heq]
  exact (((((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul continuous_const).add
    ((((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul continuous_const)).add
    ((((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul continuous_const)

private lemma continuous_cylRadialCompF
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylRadialComp u p.1.1 p.1.2 p.2) := by
  have hpt : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
    continuous_cylPointF (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ cylRadialComp u p.1.1 p.1.2 p.2) =
      fun p ↦ u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
        u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2 := by
    funext p; simp [cylRadialComp_def]
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hu.continuous.comp hpt)).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (hu.continuous.comp hpt)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst)))

private lemma tripleIntegral_congrF (a b c d e f : ℝ) {F G : (ℝ × ℝ) × ℝ → ℝ}
    (h : ∀ r θ z, F ((r, θ), z) = G ((r, θ), z)) :
    (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, F ((r, θ), z)) =
      ∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, G ((r, θ), z) :=
  intervalIntegral.integral_congr fun r _ ↦
    intervalIntegral.integral_congr fun θ _ ↦
      intervalIntegral.integral_congr fun z _ ↦ h r θ z

private lemma tripleIntegral_monoF (a b c d e f : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (F G : (ℝ × ℝ) × ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc e f, F ((x, y), z) ≤ G ((x, y), z)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, F ((x, y), z)) ≤
      ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, G ((x, y), z) :=
  intervalIntegral.integral_mono_on hab
    ((continuous_param_intF (continuous_param_intF hF e f) c d).intervalIntegrable
      (μ := volume) a b)
    ((continuous_param_intF (continuous_param_intF hG e f) c d).intervalIntegrable
      (μ := volume) a b)
    fun x hx ↦ intervalIntegral.integral_mono_on hcd
      ((continuous_param_intF
        (hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable (μ := volume) c d)
      ((continuous_param_intF
        (hG.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable (μ := volume) c d)
      fun y hy ↦ intervalIntegral.integral_mono_on hef
        ((hF.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          |>.intervalIntegrable (μ := volume) e f)
        ((hG.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          |>.intervalIntegrable (μ := volume) e f)
        fun z hz ↦ hFG x hx y hy z hz

private lemma tripleIntegral_nonnegF (a b c d e f : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (F : (ℝ × ℝ) × ℝ → ℝ)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc e f, 0 ≤ F ((x, y), z)) :
    0 ≤ ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, F ((x, y), z) :=
  intervalIntegral.integral_nonneg hab fun x hx ↦
    intervalIntegral.integral_nonneg hcd fun y hy ↦
      intervalIntegral.integral_nonneg hef fun z hz ↦ hF x hx y hy z hz

private lemma abs_tripleIntegral_leF (a b c d e f : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (F G : (ℝ × ℝ) × ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc e f, |F ((x, y), z)| ≤ G ((x, y), z)) :
    |∫ x in a..b, ∫ y in c..d, ∫ z in e..f, F ((x, y), z)| ≤
      ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, G ((x, y), z) := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine intervalIntegral.integral_mono_on hab
    ((continuous_param_intF (continuous_param_intF hF e f) c d).abs.intervalIntegrable
      (μ := volume) a b)
    ((continuous_param_intF (continuous_param_intF hG e f) c d).intervalIntegrable
      (μ := volume) a b)
    fun x hx ↦ (intervalIntegral.abs_integral_le_integral_abs hcd).trans ?_
  refine intervalIntegral.integral_mono_on hcd
    ((continuous_param_intF
      (hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f).abs
      |>.intervalIntegrable (μ := volume) c d)
    ((continuous_param_intF
      (hG.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
      |>.intervalIntegrable (μ := volume) c d)
    fun y hy ↦ (intervalIntegral.abs_integral_le_integral_abs hef).trans ?_
  exact intervalIntegral.integral_mono_on hef
    ((hF.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).abs
      |>.intervalIntegrable (μ := volume) e f)
    ((hG.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
      |>.intervalIntegrable (μ := volume) e f)
    fun z hz ↦ hFG x hx y hy z hz

private lemma tripleIntegral_addF (a b c d e f : ℝ) {f₁ f₂ : (ℝ × ℝ) × ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, (f₁ ((r, θ), z) + f₂ ((r, θ), z))) =
      (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, f₁ ((r, θ), z)) +
        (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, f₂ ((r, θ), z)) := by
  have hz (r θ : ℝ) : (∫ z in e..f, (f₁ ((r, θ), z) + f₂ ((r, θ), z))) =
      (∫ z in e..f, f₁ ((r, θ), z)) + (∫ z in e..f, f₂ ((r, θ), z)) :=
    intervalIntegral.integral_add
      ((hf₁.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id)).intervalIntegrable (μ := volume) e f)
      ((hf₂.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id)).intervalIntegrable (μ := volume) e f)
  have hθ (r : ℝ) :
      (∫ θ in c..d, (∫ z in e..f, f₁ ((r, θ), z)) + (∫ z in e..f, f₂ ((r, θ), z))) =
      (∫ θ in c..d, ∫ z in e..f, f₁ ((r, θ), z)) +
        (∫ θ in c..d, ∫ z in e..f, f₂ ((r, θ), z)) :=
    intervalIntegral.integral_add
      ((continuous_param_intF
        (hf₁.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable (μ := volume) c d)
      ((continuous_param_intF
        (hf₂.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) e f)
        |>.intervalIntegrable (μ := volume) c d)
  have hstep1 : (∫ r in a..b, ∫ θ in c..d, ∫ z in e..f, (f₁ ((r, θ), z) + f₂ ((r, θ), z))) =
      ∫ r in a..b, (∫ θ in c..d, ∫ z in e..f, f₁ ((r, θ), z)) +
        (∫ θ in c..d, ∫ z in e..f, f₂ ((r, θ), z)) :=
    intervalIntegral.integral_congr fun r _ ↦
      (intervalIntegral.integral_congr fun θ _ ↦ hz r θ).trans (hθ r)
  rw [hstep1, intervalIntegral.integral_add
    ((continuous_param_intF (continuous_param_intF hf₁ e f) c d).intervalIntegrable
      (μ := volume) a b)
    ((continuous_param_intF (continuous_param_intF hf₂ e f) c d).intervalIntegrable
      (μ := volume) a b)]


private lemma sq_integral_unit_le {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ z in (0 : ℝ)..1, ψ z) ^ 2 ≤ ∫ z in (0 : ℝ)..1, ψ z ^ 2 := by
  set I : ℝ := ∫ z in (0 : ℝ)..1, ψ z
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..1, (ψ z - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ sq_nonneg _
  have hi1 : IntervalIntegrable (fun z ↦ ψ z ^ 2) volume 0 1 :=
    (hψ.pow 2).intervalIntegrable (μ := volume) 0 1
  have hi2 : IntervalIntegrable (fun z ↦ 2 * I * ψ z) volume 0 1 :=
    (continuous_const.mul hψ).intervalIntegrable (μ := volume) 0 1
  have heq : (∫ z in (0 : ℝ)..1, (ψ z - I) ^ 2) = (∫ z in (0 : ℝ)..1, ψ z ^ 2) - I ^ 2 := by
    have hfun : (fun z ↦ (ψ z - I) ^ 2) = fun z ↦ (ψ z ^ 2 - 2 * I * ψ z) + I ^ 2 := by
      ext z; ring
    rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [I]; ring
  linarith

private lemma hasDerivAt_intervalIntegral_unit_paramF {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, deriv (fun y ↦ F (y, s)) x₀) x₀ := by
  have hcont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) := by
    have heq : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) =
        fun s : ℝ ↦ (fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext s
      exact ((hF.differentiable (by simp) (x₀, s)).hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const s x₀))).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  refine (TauCeti.PDE.hasFDerivAt_intervalIntegral_unit hF x₀).hasDerivAt.congr_deriv ?_
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  simpa [ContinuousLinearMap.apply_apply] using hcomm.symm

private lemma continuous_deriv_snd_sq_2d {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun ζ ↦ g (p.1, ζ)) p.2 ^ 2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun ζ ↦ g (p.1, ζ)) p.2 ^ 2) =
      fun p : ℝ × ℝ ↦ (fderiv ℝ g p (0, 1)) ^ 2 := by
    funext p; congr 1
    exact (((hg.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt).deriv
  rw [heq]; exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

private lemma continuous_deriv_fst_sq_2d {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun φ ↦ g (φ, p.2)) p.1 ^ 2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun φ ↦ g (φ, p.2)) p.1 ^ 2) =
      fun p : ℝ × ℝ ↦ (fderiv ℝ g p (1, 0)) ^ 2 := by
    funext p; congr 1
    exact (((hg.differentiable (by simp) p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).hasDerivAt).deriv
  rw [heq]; exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

private lemma poincare_rect_twoPi_unit {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (g (θ, z) - (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ζ in (0 : ℝ)..1, g (φ, ζ)) ^ 2) ≤
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            deriv (fun ζ ↦ g (θ, ζ)) z ^ 2) +
        2 * (2 * Real.pi) ^ 2 *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            deriv (fun φ ↦ g (φ, z)) θ ^ 2) := by
  set m : ℝ := (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ζ in (0 : ℝ)..1, g (φ, ζ)
  let mz : ℝ → ℝ := fun θ ↦ ∫ ζ in (0 : ℝ)..1, g (θ, ζ)
  have hmz_cd : ContDiff ℝ ∞ mz := TauCeti.PDE.contDiff_intervalIntegral_unit hg
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
  have hz_poinc : ∀ θ : ℝ,
      (∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) ^ 2) ≤
        ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ g (θ, ζ)) z ^ 2 := fun θ ↦ by
    have hgz_cd : ContDiff ℝ ∞ (fun ζ : ℝ ↦ g (θ, ζ) - mz θ) :=
      (hg.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
    have hmean : ∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) = 0 := by
      have hi : IntervalIntegrable (fun z ↦ g (θ, z)) volume 0 1 :=
        (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          (μ := volume) 0 1
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [mz]; ring
    have hp := poincare_interval_zero_mean (hgz_cd.of_le (by simp)).contDiffOn hmean
    have hder : (fun z ↦ deriv (fun ζ ↦ g (θ, ζ) - mz θ) z ^ 2) =
        fun z ↦ deriv (fun ζ ↦ g (θ, ζ)) z ^ 2 := by funext z; rw [deriv_sub_const]
    rwa [hder] at hp
  have hth_poinc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (mz θ - m) ^ 2) ≤
      (2 * Real.pi) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv mz θ ^ 2 := by
    let h : ℝ → ℝ := fun s ↦ mz ((2 * Real.pi) * s) - m
    have hh_cd : ContDiff ℝ ∞ h := (hmz_cd.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
    have hh_mean : ∫ s in (0 : ℝ)..1, h s = 0 := by
      have hi : IntervalIntegrable (fun s ↦ mz ((2 * Real.pi) * s)) volume 0 1 :=
        (hmz_cd.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable
          (μ := volume) 0 1
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) mz (2 * Real.pi)
      rw [smul_eq_mul, mul_zero, mul_one] at hscale
      have hdiv : (∫ s in (0 : ℝ)..1, mz ((2 * Real.pi) * s)) = m := by
        dsimp only [m, mz]; rw [← hscale, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
      linarith
    have hh_deriv : ∀ s : ℝ, deriv h s = deriv mz ((2 * Real.pi) * s) * (2 * Real.pi) := fun s ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi) * t) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      exact (((hmz_cd.differentiable (by simp) _).hasDerivAt.comp s hd1).sub_const m).deriv
    have hp := poincare_interval_zero_mean (hh_cd.of_le (by simp)).contDiffOn hh_mean
    simp_rw [hh_deriv] at hp
    have hs1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ (mz θ - m) ^ 2) (2 * Real.pi)
    have hs2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ deriv mz θ ^ 2) (2 * Real.pi)
    rw [smul_eq_mul, mul_zero, mul_one] at hs1 hs2
    have hmul := mul_le_mul_of_nonneg_left hp h2pi_pos.le
    rw [hs1] at hmul
    have hrhs_eq : (2 * Real.pi) * ∫ s in (0 : ℝ)..1,
        (deriv mz ((2 * Real.pi) * s) * (2 * Real.pi)) ^ 2 =
        (2 * Real.pi) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv mz θ ^ 2 := by
      have hrew : (fun s ↦ (deriv mz ((2 * Real.pi) * s) * (2 * Real.pi)) ^ 2) =
          fun s ↦ (2 * Real.pi) ^ 2 * deriv mz ((2 * Real.pi) * s) ^ 2 := by ext s; ring
      rw [hrew, intervalIntegral.integral_const_mul, ← hs2]; ring
    linarith
  have hdmz_sq : ∀ θ : ℝ,
      deriv mz θ ^ 2 ≤ ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ g (φ, z)) θ ^ 2 := fun θ ↦ by
    rw [(hasDerivAt_intervalIntegral_unit_paramF hg θ).deriv]
    have hcont_d : Continuous (fun z : ℝ ↦ deriv (fun φ ↦ g (φ, z)) θ) := by
      have heq : (fun z : ℝ ↦ deriv (fun φ ↦ g (φ, z)) θ) =
          fun z : ℝ ↦ fderiv ℝ g (θ, z) (1, 0) := by
        funext z
        exact (((hg.differentiable (by simp) (θ, z)).hasFDerivAt.comp θ
          ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const z θ))).hasDerivAt).deriv
      rw [heq]; exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)
    exact sq_integral_unit_le hcont_d
  have hsplit_z : ∀ θ : ℝ,
      (∫ z in (0 : ℝ)..1, (g (θ, z) - m) ^ 2) ≤
        2 * (∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) ^ 2) + 2 * (mz θ - m) ^ 2 := fun θ ↦ by
    have hi1 : IntervalIntegrable (fun z ↦ (g (θ, z) - m) ^ 2) volume 0 1 :=
      (((hg.continuous.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).pow 2).intervalIntegrable (μ := volume) 0 1
    have hi2 : IntervalIntegrable (fun z ↦ (g (θ, z) - mz θ) ^ 2) volume 0 1 :=
      (((hg.continuous.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).pow 2).intervalIntegrable (μ := volume) 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hi1
      ((hi2.const_mul 2).add (intervalIntegrable_const (c := 2 * (mz θ - m) ^ 2))) fun z _ ↦ by
        have hsq := sq_nonneg ((g (θ, z) - mz θ) - (mz θ - m))
        have h1 : ((g (θ, z) - mz θ) - (mz θ - m)) ^ 2 =
            (g (θ, z) - mz θ) ^ 2 + (mz θ - m) ^ 2 - 2 * (g (θ, z) - mz θ) * (mz θ - m) := by ring
        have h2 : (g (θ, z) - m) ^ 2 =
            (g (θ, z) - mz θ) ^ 2 + (mz θ - m) ^ 2 + 2 * (g (θ, z) - mz θ) * (mz θ - m) := by ring
        linarith
    rw [intervalIntegral.integral_add (hi2.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, one_mul] at hmono
    exact hmono
  have hint_th1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, (g (θ, z) - m) ^ 2) ≤
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) ^ 2) +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (mz θ - m) ^ 2 := by
    have hib : IntervalIntegrable (fun θ ↦ ∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_param_intF ((hg.continuous.sub (hmz_cd.continuous.comp continuous_fst)).pow 2)
        0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hic : IntervalIntegrable (fun θ ↦ (mz θ - m) ^ 2) volume 0 (2 * Real.pi) :=
      ((hmz_cd.continuous.sub continuous_const).pow 2).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi)
    have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
      ((continuous_param_intF ((hg.continuous.sub continuous_const).pow 2) 0 1).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      ((hib.const_mul 2).add (hic.const_mul 2)) fun θ _ ↦ hsplit_z θ
    rw [intervalIntegral.integral_add (hib.const_mul 2) (hic.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hint_th2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, (g (θ, z) - mz θ) ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ g (θ, ζ)) z ^ 2 :=
    intervalIntegral.integral_mono_on h2pi_pos.le
      ((continuous_param_intF ((hg.continuous.sub (hmz_cd.continuous.comp continuous_fst)).pow 2)
        0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((continuous_param_intF (continuous_deriv_snd_sq_2d hg) 0 1).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      fun θ _ ↦ hz_poinc θ
  have hint_th3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv mz θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ g (φ, z)) θ ^ 2 :=
    intervalIntegral.integral_mono_on h2pi_pos.le
      (((hmz_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2 |>.intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      ((continuous_param_intF (continuous_deriv_fst_sq_2d hg) 0 1).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      fun θ _ ↦ hdmz_sq θ
  have h1 := hth_poinc.trans (mul_le_mul_of_nonneg_left hint_th3 (sq_nonneg _))
  linarith

private lemma dot3_sq_le (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    (a₀ * b₀ + a₁ * b₁ + a₂ * b₂) ^ 2 ≤
      (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
  nlinarith [sq_nonneg (a₀ * b₁ - a₁ * b₀), sq_nonneg (a₀ * b₂ - a₂ * b₀),
    sq_nonneg (a₁ * b₂ - a₂ * b₁)]

private lemma norm_sq_coords_le {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mw : ℝ} (hw_le : ∀ x, ‖w x‖ ≤ Mw) (x : EuclideanSpace ℝ (Fin 3)) :
    w x 0 ^ 2 + w x 1 ^ 2 + w x 2 ^ 2 ≤ Mw ^ 2 := by
  have hn : ‖w x‖ ^ 2 = w x 0 ^ 2 + w x 1 ^ 2 + w x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  rw [← hn]; exact pow_le_pow_left₀ (norm_nonneg _) (hw_le x) 2

private lemma deriv_coord_cylPoint_z
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) (r θ z : ℝ) (j : Fin 3) :
    deriv (fun ζ ↦ w (cylPoint r θ ζ) j) z = vecPartialDeriv 2 w (cylPoint r θ z) j := by
  have hd : DifferentiableAt ℝ (fun y ↦ w y j) (cylPoint r θ z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp (hw.differentiable (by simp))) _
  rw [deriv_cylPoint_z hd, vecPartialDeriv_coord (hw.differentiable (by simp) _)]

private lemma deriv_coord_cylPoint_theta
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) (r θ z : ℝ) (j : Fin 3) :
    deriv (fun φ ↦ w (cylPoint r φ z) j) θ =
      -r * Real.sin θ * vecPartialDeriv 0 w (cylPoint r θ z) j +
      r * Real.cos θ * vecPartialDeriv 1 w (cylPoint r θ z) j := by
  have hd : DifferentiableAt ℝ (fun y ↦ w y j) (cylPoint r θ z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp (hw.differentiable (by simp))) _
  rw [deriv_cylPoint_theta hd, vecPartialDeriv_coord (hw.differentiable (by simp) _),
    vecPartialDeriv_coord (hw.differentiable (by simp) _)]

private lemma deriv_z_coords_sq_le
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) (r θ z : ℝ) :
    deriv (fun ζ ↦ w (cylPoint r θ ζ) 0) z ^ 2 +
      deriv (fun ζ ↦ w (cylPoint r θ ζ) 1) z ^ 2 +
      deriv (fun ζ ↦ w (cylPoint r θ ζ) 2) z ^ 2 ≤ gradNormSq3 w (cylPoint r θ z) := by
  rw [deriv_coord_cylPoint_z hw r θ z 0, deriv_coord_cylPoint_z hw r θ z 1,
    deriv_coord_cylPoint_z hw r θ z 2]
  simp only [gradNormSq3_def, Fin.sum_univ_three]
  nlinarith [sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 0),
    sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 1),
    sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 2),
    sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 0),
    sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 1),
    sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 2)]

private lemma deriv_theta_coords_sq_le
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (θ z : ℝ) :
    deriv (fun φ ↦ w (cylPoint r φ z) 0) θ ^ 2 +
      deriv (fun φ ↦ w (cylPoint r φ z) 1) θ ^ 2 +
      deriv (fun φ ↦ w (cylPoint r φ z) 2) θ ^ 2 ≤ R ^ 2 * gradNormSq3 w (cylPoint r θ z) := by
  set x := cylPoint r θ z
  rw [deriv_coord_cylPoint_theta hw r θ z 0, deriv_coord_cylPoint_theta hw r θ z 1,
    deriv_coord_cylPoint_theta hw r θ z 2]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hj : ∀ j : Fin 3,
      (-r * Real.sin θ * vecPartialDeriv 0 w x j +
        r * Real.cos θ * vecPartialDeriv 1 w x j) ^ 2 ≤
        r ^ 2 * (vecPartialDeriv 0 w x j ^ 2 + vecPartialDeriv 1 w x j ^ 2) := fun j ↦ by
    nlinarith [sq_nonneg (r * Real.cos θ * vecPartialDeriv 0 w x j +
      r * Real.sin θ * vecPartialDeriv 1 w x j)]
  have h012 := add_le_add (add_le_add (hj 0) (hj 1)) (hj 2)
  have hgn : (vecPartialDeriv 0 w x 0 ^ 2 + vecPartialDeriv 1 w x 0 ^ 2) +
      (vecPartialDeriv 0 w x 1 ^ 2 + vecPartialDeriv 1 w x 1 ^ 2) +
      (vecPartialDeriv 0 w x 2 ^ 2 + vecPartialDeriv 1 w x 2 ^ 2) ≤ gradNormSq3 w x := by
    simp only [gradNormSq3_def, Fin.sum_univ_three]
    nlinarith [sq_nonneg (vecPartialDeriv 2 w x 0), sq_nonneg (vecPartialDeriv 2 w x 1),
      sq_nonneg (vecPartialDeriv 2 w x 2)]
  have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hrR 2
  have hsum : (-r * Real.sin θ * vecPartialDeriv 0 w x 0 +
        r * Real.cos θ * vecPartialDeriv 1 w x 0) ^ 2 +
      (-r * Real.sin θ * vecPartialDeriv 0 w x 1 +
        r * Real.cos θ * vecPartialDeriv 1 w x 1) ^ 2 +
      (-r * Real.sin θ * vecPartialDeriv 0 w x 2 +
        r * Real.cos θ * vecPartialDeriv 1 w x 2) ^ 2 ≤ r ^ 2 * gradNormSq3 w x := by
    nlinarith [sq_nonneg r]
  exact hsum.trans (mul_le_mul_of_nonneg_right hr2_le (gradNormSq3_nonneg w x))

private lemma contDiff_inner3F
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x ↦ ⟪v x, w x⟫_ℝ) := by
  have hcv : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ v x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hv
  have hcw : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ w x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hw
  have heq : (fun x ↦ ⟪v x, w x⟫_ℝ) = fun x ↦ v x 0 * w x 0 + v x 1 * w x 1 + v x 2 * w x 2 := by
    funext x; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_three, dotProduct, mul_comm]
  rw [heq]; exact (((hcv 0).mul (hcw 0)).add ((hcv 1).mul (hcw 1))).add ((hcv 2).mul (hcw 2))

private lemma deriv_inner3_comp_sq_le
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {Mv Mw : ℝ} (hv_le : ∀ x, ‖v x‖ ≤ Mv) (hw_le : ∀ x, ‖w x‖ ≤ Mw)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (t : ℝ)
    {Dv Dw : ℝ} (hDv_nn : 0 ≤ Dv)
    (hDv : deriv (fun s ↦ v (γ s) 0) t ^ 2 + deriv (fun s ↦ v (γ s) 1) t ^ 2 +
      deriv (fun s ↦ v (γ s) 2) t ^ 2 ≤ Dv)
    (hDw : deriv (fun s ↦ w (γ s) 0) t ^ 2 + deriv (fun s ↦ w (γ s) 1) t ^ 2 +
      deriv (fun s ↦ w (γ s) 2) t ^ 2 ≤ Dw) :
    deriv (fun s ↦ ⟪v (γ s), w (γ s)⟫_ℝ) t ^ 2 ≤ 2 * (Dv * Mw ^ 2 + Mv ^ 2 * Dw) := by
  have hdv : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ v (γ s) j) t := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hv.comp hγ)).differentiable (by simp) t
  have hdw : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ w (γ s) j) t := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hw.comp hγ)).differentiable (by simp) t
  have heq : (fun s ↦ ⟪v (γ s), w (γ s)⟫_ℝ) =
      fun s ↦ v (γ s) 0 * w (γ s) 0 + v (γ s) 1 * w (γ s) 1 + v (γ s) 2 * w (γ s) 2 := by
    funext s; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_three, dotProduct, mul_comm]
  have hd : HasDerivAt (fun s ↦ v (γ s) 0 * w (γ s) 0 + v (γ s) 1 * w (γ s) 1 +
      v (γ s) 2 * w (γ s) 2)
      ((deriv (fun s ↦ v (γ s) 0) t * w (γ t) 0 + v (γ t) 0 * deriv (fun s ↦ w (γ s) 0) t) +
        (deriv (fun s ↦ v (γ s) 1) t * w (γ t) 1 + v (γ t) 1 * deriv (fun s ↦ w (γ s) 1) t) +
        (deriv (fun s ↦ v (γ s) 2) t * w (γ t) 2 + v (γ t) 2 * deriv (fun s ↦ w (γ s) 2) t)) t :=
    (((hdv 0).hasDerivAt.mul (hdw 0).hasDerivAt).add
      ((hdv 1).hasDerivAt.mul (hdw 1).hasDerivAt)).add ((hdv 2).hasDerivAt.mul (hdw 2).hasDerivAt)
  rw [heq, hd.deriv]
  set A := deriv (fun s ↦ v (γ s) 0) t * w (γ t) 0 +
    deriv (fun s ↦ v (γ s) 1) t * w (γ t) 1 + deriv (fun s ↦ v (γ s) 2) t * w (γ t) 2
  set B := v (γ t) 0 * deriv (fun s ↦ w (γ s) 0) t +
    v (γ t) 1 * deriv (fun s ↦ w (γ s) 1) t + v (γ t) 2 * deriv (fun s ↦ w (γ s) 2) t
  have hA : A ^ 2 ≤ Dv * Mw ^ 2 :=
    (dot3_sq_le _ _ _ _ _ _).trans
      (mul_le_mul hDv (norm_sq_coords_le hw_le _) (by positivity) hDv_nn)
  have hB : B ^ 2 ≤ Mv ^ 2 * Dw :=
    (dot3_sq_le _ _ _ _ _ _).trans
      (mul_le_mul (norm_sq_coords_le hv_le _) hDw (by positivity) (by positivity))
  have hAB : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
  have hrew : deriv (fun s ↦ v (γ s) 0) t * w (γ t) 0 + v (γ t) 0 * deriv (fun s ↦ w (γ s) 0) t +
      (deriv (fun s ↦ v (γ s) 1) t * w (γ t) 1 + v (γ t) 1 * deriv (fun s ↦ w (γ s) 1) t) +
      (deriv (fun s ↦ v (γ s) 2) t * w (γ t) 2 + v (γ t) 2 * deriv (fun s ↦ w (γ s) 2) t) =
      A + B := by dsimp only [A, B]; ring
  rw [hrew]; linarith

private lemma deriv_z_inner3_sq_le
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {Mv Mw : ℝ} (hv_le : ∀ x, ‖v x‖ ≤ Mv) (hw_le : ∀ x, ‖w x‖ ≤ Mw) (r θ z : ℝ) :
    deriv (fun ζ ↦ ⟪v (cylPoint r θ ζ), w (cylPoint r θ ζ)⟫_ℝ) z ^ 2 ≤
      2 * (gradNormSq3 v (cylPoint r θ z) * Mw ^ 2 + Mv ^ 2 * gradNormSq3 w (cylPoint r θ z)) :=
  deriv_inner3_comp_sq_le hv hw hv_le hw_le
    (contDiff_cylPointF contDiff_const contDiff_const contDiff_id) z
    (gradNormSq3_nonneg v _) (deriv_z_coords_sq_le hv r θ z) (deriv_z_coords_sq_le hw r θ z)

private lemma deriv_theta_inner3_sq_le
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {Mv Mw r R : ℝ} (hv_le : ∀ x, ‖v x‖ ≤ Mv) (hw_le : ∀ x, ‖w x‖ ≤ Mw)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (θ z : ℝ) :
    deriv (fun φ ↦ ⟪v (cylPoint r φ z), w (cylPoint r φ z)⟫_ℝ) θ ^ 2 ≤
      2 * R ^ 2 *
        (gradNormSq3 v (cylPoint r θ z) * Mw ^ 2 + Mv ^ 2 * gradNormSq3 w (cylPoint r θ z)) := by
  have h := deriv_inner3_comp_sq_le hv hw hv_le hw_le
    (contDiff_cylPointF contDiff_const contDiff_id contDiff_const) θ
    (mul_nonneg (sq_nonneg R) (gradNormSq3_nonneg v _))
    (deriv_theta_coords_sq_le hv hr0 hrR θ z) (deriv_theta_coords_sq_le hw hr0 hrR θ z)
  change deriv (fun φ ↦ ⟪v (cylPoint r φ z), w (cylPoint r φ z)⟫_ℝ) θ ^ 2 ≤ _ at h
  nlinarith

private lemma double_theta_z_integral_le {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (c : ℝ) (hFG : ∀ θ z : ℝ, F (θ, z) ≤ c * G (θ, z)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, F (θ, z)) ≤
      c * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, G (θ, z) := by
  have hm := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    ((continuous_param_intF hF 0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (((continuous_param_intF hG 0 1).const_mul c).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi))
    fun θ _ ↦ by
      have hm2 := intervalIntegral.integral_mono_on zero_le_one
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 1)
        (((hG.comp (continuous_const.prodMk continuous_id)).const_mul c).intervalIntegrable
          (μ := volume) 0 1)
        fun z _ ↦ hFG θ z
      rwa [intervalIntegral.integral_const_mul] at hm2
  rwa [intervalIntegral.integral_const_mul] at hm

private lemma case3_mean_zero_flux_bound
    {u b w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hper_w : IsPeriodicInZ w) (hdiv_w : ∀ x, divergence3 w x = 0)
    {Mw : ℝ} (hMw_nn : 0 ≤ Mw) (hMw : ∀ r : ℝ, 0 < r → ∀ θ z : ℝ, |r * cylRadialComp w r θ z| ≤ Mw)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {A : ℝ} (hA_pos : 0 < A) {R : ℝ} (hR : 2 ≤ R)
    (hΦ_z : ∀ r ∈ Icc (R - 1) R, ∀ θ z : ℝ,
      deriv (fun ζ ↦ Φ (cylPoint r θ ζ)) z ^ 2 ≤
        A * (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)))
    (hΦ_th : ∀ r ∈ Icc (R - 1) R, ∀ θ z : ℝ,
      deriv (fun φ ↦ Φ (cylPoint r φ z)) θ ^ 2 ≤
        A * R ^ 2 * (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z))) :
    |∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z)| ≤
      Mw * 4 * Real.sqrt (A * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  have hR_pos : 0 < R := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hG_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ Φ (cylPoint p.1.1 p.1.2 p.2)) :=
    hΦ.continuous.comp continuous_cylPoint3F
  let m : ℝ → ℝ := fun r ↦
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, Φ (cylPoint r θ z)
  have hm_cont : Continuous m :=
    continuous_const.mul (continuous_param_intF (continuous_param_intF hG_cont 0 1) 0 (2 * Real.pi))
  have hrew_int : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z)) =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * ((Φ (cylPoint r θ z) - m r) * cylRadialComp w r θ z) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hzero := zero_theta_z_mean_cylRadialComp hw hper_w hdiv_w hr_pos
    have hconst_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (r * m r) * cylRadialComp w r θ z) = 0 := by
      simp_rw [intervalIntegral.integral_const_mul]; rw [hzero, mul_zero]
    have hp2 : Continuous (fun q : ℝ × ℝ ↦ ((r, q.1), q.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have hi1 : IntervalIntegrable (fun θ ↦ ∫ z in (0 : ℝ)..1,
        r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z)) volume 0 (2 * Real.pi) :=
      (continuous_param_intF (continuous_const.mul ((hG_cont.comp hp2).mul
        ((continuous_cylRadialCompF hw).comp hp2))) 0 1).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun θ ↦ ∫ z in (0 : ℝ)..1,
        (r * m r) * cylRadialComp w r θ z) volume 0 (2 * Real.pi) :=
      (continuous_param_intF (continuous_const.mul ((continuous_cylRadialCompF hw).comp hp2))
        0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hdiff_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z)) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (r * m r) * cylRadialComp w r θ z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          r * ((Φ (cylPoint r θ z) - m r) * cylRadialComp w r θ z) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hp1 : Continuous (fun z : ℝ ↦ ((r, θ), z)) :=
        (continuous_const.prodMk continuous_const).prodMk continuous_id
      have hi1z : IntervalIntegrable
          (fun z : ℝ ↦ r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z)) volume 0 1 :=
        (continuous_const.mul ((hG_cont.comp hp1).mul
          ((continuous_cylRadialCompF hw).comp hp1))).intervalIntegrable (μ := volume) 0 1
      have hi2z : IntervalIntegrable
          (fun z : ℝ ↦ r * m r * cylRadialComp w r θ z) volume 0 1 :=
        ((continuous_const.mul
          ((continuous_cylRadialCompF hw).comp hp1)) :
          Continuous (fun z : ℝ ↦ r * m r * cylRadialComp w r θ z)).intervalIntegrable
          (μ := volume) 0 1
      rw [← intervalIntegral.integral_sub hi1z hi2z]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    linarith
  rw [hrew_int]
  have hdiff_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ Φ (cylPoint p.1.1 p.1.2 p.2) - m p.1.1) :=
    hG_cont.sub (hm_cont.comp (continuous_fst.comp continuous_fst))
  have hbnd := abs_tripleIntegral_r_le_sqrt_shell hR
    (mul_nonneg hMw_nn (div_nonneg zero_le_two hR_pos.le))
    (H := fun p ↦ (Φ (cylPoint p.1.1 p.1.2 p.2) - m p.1.1) *
      cylRadialComp w p.1.1 p.1.2 p.2)
    (W := fun p ↦ (Φ (cylPoint p.1.1 p.1.2 p.2) - m p.1.1) ^ 2)
    (hdiff_cont.mul (continuous_cylRadialCompF hw)) (hdiff_cont.pow 2)
    (fun _ _ _ _ _ _ ↦ sq_nonneg _)
    fun r hr θ _ z _ ↦ by
      have hr_pos : 0 < r := by linarith [hr.1]
      have h1_le : 1 ≤ (2 / R) * r := by
        rw [div_mul_eq_mul_div, one_le_div hR_pos]; linarith [hr.1]
      rw [abs_mul, Real.sqrt_sq_eq_abs]
      have h1 : |Φ (cylPoint r θ z) - m r| * |cylRadialComp w r θ z| ≤
          |Φ (cylPoint r θ z) - m r| * ((2 / R) * |r * cylRadialComp w r θ z|) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul, abs_of_pos hr_pos]
        calc |cylRadialComp w r θ z| = 1 * |cylRadialComp w r θ z| := (one_mul _).symm
          _ ≤ ((2 / R) * r) * |cylRadialComp w r θ z| :=
              mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
          _ = (2 / R) * (r * |cylRadialComp w r θ z|) := by ring
      calc |Φ (cylPoint r θ z) - m r| * |cylRadialComp w r θ z|
          ≤ |Φ (cylPoint r θ z) - m r| * ((2 / R) * |r * cylRadialComp w r θ z|) := h1
        _ ≤ |Φ (cylPoint r θ z) - m r| * ((2 / R) * Mw) := by have := hMw r hr_pos θ z; gcongr
        _ = Mw * (2 / R) * |Φ (cylPoint r θ z) - m r| := by ring
  set C := 2 * A * (1 + (2 * Real.pi) ^ 2)
  have hC_pos : 0 < C := by positivity
  have hslice_sq : ∀ r ∈ Icc (R - 1) R,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, (Φ (cylPoint r θ z) - m r) ^ 2) ≤
        C * R ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) := by
    intro r hr
    have hg_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Φ (cylPoint r q.1 q.2)) :=
      hΦ.comp (contDiff_cylPointF contDiff_const contDiff_fst contDiff_snd)
    have hp2d := poincare_rect_twoPi_unit hg_cd
    have hgn_cont : Continuous (fun q : ℝ × ℝ ↦
        gradNormSq3 u (cylPoint r q.1 q.2) + gradNormSq3 b (cylPoint r q.1 q.2)) :=
      ((continuous_gradNormSq3F hu).add (continuous_gradNormSq3F hb)).comp
        (continuous_cylPointF continuous_const continuous_fst continuous_snd)
    have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    have hint_z := double_theta_z_integral_le (continuous_deriv_snd_sq_2d hg_cd) hgn_cont
      (A * R ^ 2) fun θ z ↦ by
        have hgn_nn : 0 ≤ gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z) :=
          add_nonneg (gradNormSq3_nonneg u _) (gradNormSq3_nonneg b _)
        calc deriv (fun ζ ↦ Φ (cylPoint r θ ζ)) z ^ 2
            ≤ A * (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) :=
              hΦ_z r hr θ z
          _ ≤ A * ((gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) * R ^ 2) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hgn_nn hR2_ge1) hA_pos.le
          _ = A * R ^ 2 * (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) := by
              ring
    have hint_th := double_theta_z_integral_le (continuous_deriv_fst_sq_2d hg_cd) hgn_cont
      (A * R ^ 2) fun θ z ↦ hΦ_th r hr θ z
    have hcomb : 2 * ((A * R ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z))) +
        2 * (2 * Real.pi) ^ 2 * ((A * R ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z))) =
        C * R ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) := by
      dsimp only [C]; ring
    nlinarith [sq_nonneg (2 * Real.pi)]
  have hL2_wt : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      (Φ (cylPoint r θ z) - m r) ^ 2 * r) ≤
      (2 * C * R ^ 2) * annulusDirichletEnergy u b R := by
    have hgn_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        (gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) + gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2)) *
          p.1.1) :=
      (((continuous_gradNormSq3F hu).add (continuous_gradNormSq3F hb)).comp
        continuous_cylPoint3F).mul (continuous_fst.comp continuous_fst)
    have hr_bound : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (Φ (cylPoint r θ z) - m r) ^ 2 * r) ≤
        (2 * C * R ^ 2) * ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) * r := by
      have hm := intervalIntegral.integral_mono_on (by linarith)
        ((continuous_param_intF (continuous_param_intF
          ((hdiff_cont.pow 2).mul (continuous_fst.comp continuous_fst)) 0 1)
          0 (2 * Real.pi)).intervalIntegrable (μ := volume) (R - 1) R)
        (((continuous_param_intF (continuous_param_intF hgn_cont 0 1) 0 (2 * Real.pi)).const_mul
          (2 * C * R ^ 2)).intervalIntegrable (μ := volume) (R - 1) R)
        fun r hr ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          simp_rw [intervalIntegral.integral_mul_const]
          have hgn_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
              (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) :=
            intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ ↦
              intervalIntegral.integral_nonneg zero_le_one fun z _ ↦
                add_nonneg (gradNormSq3_nonneg u _) (gradNormSq3_nonneg b _)
          have h1 := mul_le_mul_of_nonneg_right (hslice_sq r hr) hr_pos.le
          have h2 : 0 ≤ C * R ^ 2 * ((∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
              gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) * r) :=
            mul_nonneg (by positivity) (mul_nonneg hgn_nn hr_pos.le)
          dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at *
          simp_rw [intervalIntegral.integral_mul_const] at *
          linarith
      rwa [intervalIntegral.integral_const_mul] at hm
    have hE_eq : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) * r) =
        annulusDirichletEnergy u b R := by
      rw [annulusDirichletEnergy_def, integral_slabAnnulus_eq_polar
        (F := fun x ↦ gradNormSq3 u x + gradNormSq3 b x)
        ((continuous_gradNormSq3F hu).add (continuous_gradNormSq3F hb)) hR]
      exact tripleIntegral_congrF (R - 1) R 0 (2 * Real.pi) 0 1
        (F := fun p ↦ (gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) +
          gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2)) * p.1.1)
        (G := fun p ↦ p.1.1 * (gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) +
          gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2)))
        fun _ _ _ ↦ mul_comm _ _
    rwa [hE_eq] at hr_bound
  have h2C_eq : Real.sqrt (2 * C) = 2 * Real.sqrt (A * (1 + (2 * Real.pi) ^ 2)) := by
    have hrew : 2 * C = 2 ^ 2 * (A * (1 + (2 * Real.pi) ^ 2)) := by dsimp only [C]; ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hsqrt1 : Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      (Φ (cylPoint r θ z) - m r) ^ 2 * r) ≤
      Real.sqrt (2 * C) * R * Real.sqrt (annulusDirichletEnergy u b R) := by
    calc Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            (Φ (cylPoint r θ z) - m r) ^ 2 * r)
        ≤ Real.sqrt ((2 * C * R ^ 2) * annulusDirichletEnergy u b R) :=
          Real.sqrt_le_sqrt hL2_wt
      _ = Real.sqrt (2 * C) * R * Real.sqrt (annulusDirichletEnergy u b R) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
  calc |∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          r * ((Φ (cylPoint r θ z) - m r) * cylRadialComp w r θ z)|
      ≤ Mw * (2 / R) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
          Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            (Φ (cylPoint r θ z) - m r) ^ 2 * r) := hbnd
    _ ≤ Mw * (2 / R) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
          (Real.sqrt (2 * C) * R * Real.sqrt (annulusDirichletEnergy u b R)) := by gcongr
    _ = Mw * 2 * Real.sqrt (2 * C) * Real.sqrt (2 * Real.pi) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) * (R / R) := by ring
    _ = Mw * 4 * Real.sqrt (A * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
        rw [div_self hR_pos.ne', mul_one, h2C_eq]; ring

/-- **Flux bounds `\eqref{eq: I2_estimate_case3}` and `\eqref{eq: I4_estimate_case3}`** in
Case (iii): if `u, b` are smooth, bounded, `z`-periodic, divergence-free vector fields with
uniformly bounded radial weights `r u^r, r b^r ∈ L^∞`, then `|I₂(R)|` and `|I₄(R)|` are
bounded by `C R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}` uniformly for `R ≥ 2`. -/
theorem energyFlux_I2_I4_case3_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hb_bdd : Bornology.IsBounded (Set.range b))
    (hper_u : IsPeriodicInZ u) (hper_b : IsPeriodicInZ b)
    (hdiv : ∀ x, divergence3 u x = 0 ∧ divergence3 b x = 0)
    (hwt_u : IsBoundedRadialWeighted (cylRadialComp u))
    (hwt_b : IsBoundedRadialWeighted (cylRadialComp b)) :
    ∃ C₂ C₄ : ℝ, 0 < C₂ ∧ 0 < C₄ ∧
      ∀ R : ℝ, 2 ≤ R →
        |energyFluxI2 u b R| ≤
          C₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) ∧
        |energyFluxI4 u b R| ≤
          C₄ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  obtain ⟨Mu, hMu_pos, hMu⟩ := hu_bdd.exists_pos_norm_le
  obtain ⟨Mb, hMb_pos, hMb⟩ := hb_bdd.exists_pos_norm_le
  have hu_le : ∀ x, ‖u x‖ ≤ Mu := fun x ↦ hMu (u x) ⟨x, rfl⟩
  have hb_le : ∀ x, ‖b x‖ ≤ Mb := fun x ↦ hMb (b x) ⟨x, rfl⟩
  obtain ⟨Mwu, hMwu_nn, hMwu⟩ := hwt_u
  obtain ⟨Mwb, hMwb_nn, hMwb⟩ := hwt_b
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set A₂ : ℝ := 8 * (Mu ^ 2 + Mb ^ 2)
  set A₄ : ℝ := 2 * (Mu ^ 2 + Mb ^ 2)
  have hA₂_pos : 0 < A₂ := by positivity
  have hA₄_pos : 0 < A₄ := by positivity
  set K₂ : ℝ := (Mwu + 1) * 2 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) *
    Real.sqrt (2 * Real.pi)
  set K₄ : ℝ := (Mwb + 1) * 4 * Real.sqrt (A₄ * (1 + (2 * Real.pi) ^ 2)) *
    Real.sqrt (2 * Real.pi)
  refine ⟨K₂, K₄, by positivity, by positivity, fun R hR ↦ ?_⟩
  have hΦ₂_pt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖u x‖ ^ 2 + ‖b x‖ ^ 2 = ⟪u x, u x⟫_ℝ + ⟪b x, b x⟫_ℝ :=
    fun x ↦ by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hΦ₂_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ 2 + ‖b x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ 2 + ‖b x‖ ^ 2) =
        fun x ↦ ⟪u x, u x⟫_ℝ + ⟪b x, b x⟫_ℝ := funext hΦ₂_pt
    rw [heq]; exact (contDiff_inner3F hu hu).add (contDiff_inner3F hb hb)
  have hΦ₄_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪u x, b x⟫_ℝ) :=
    contDiff_inner3F hu hb
  have hdiff_z : ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ w → ∀ r θ z : ℝ,
      DifferentiableAt ℝ (fun ζ ↦ ⟪w (cylPoint r θ ζ), w (cylPoint r θ ζ)⟫_ℝ) z := fun hw r θ z ↦
    ((contDiff_inner3F hw hw).comp
      (contDiff_cylPointF contDiff_const contDiff_const contDiff_id)).differentiable (by simp) z
  have hdiff_th : ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ w → ∀ r θ z : ℝ,
      DifferentiableAt ℝ (fun φ ↦ ⟪w (cylPoint r φ z), w (cylPoint r φ z)⟫_ℝ) θ := fun hw r θ z ↦
    ((contDiff_inner3F hw hw).comp
      (contDiff_cylPointF contDiff_const contDiff_id contDiff_const)).differentiable (by simp) θ
  refine ⟨?_, ?_⟩
  · rw [energyFluxI2_def, integral_slabAnnulus_mul_radialCompAt
      (fun x ↦ ‖u x‖ ^ 2 + ‖b x‖ ^ 2)
      ((hu.continuous.norm.pow 2).add (hb.continuous.norm.pow 2)) hu hR,
      abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hbnd := case3_mean_zero_flux_bound hu hb hu hper_u (fun x ↦ (hdiv x).1)
      hMwu_nn hMwu hΦ₂_cd hA₂_pos hR
      (fun r _ θ z ↦ by
        simp_rw [hΦ₂_pt]
        rw [deriv_fun_add (hdiff_z hu r θ z) (hdiff_z hb r θ z)]
        have h1 := deriv_z_inner3_sq_le hu hu hu_le hu_le r θ z
        have h2 := deriv_z_inner3_sq_le hb hb hb_le hb_le r θ z
        dsimp only [A₂]
        nlinarith [sq_nonneg (deriv (fun ζ ↦ ⟪u (cylPoint r θ ζ), u (cylPoint r θ ζ)⟫_ℝ) z -
          deriv (fun ζ ↦ ⟪b (cylPoint r θ ζ), b (cylPoint r θ ζ)⟫_ℝ) z),
          sq_nonneg Mu, sq_nonneg Mb, gradNormSq3_nonneg u (cylPoint r θ z),
          gradNormSq3_nonneg b (cylPoint r θ z)])
      (fun r hr θ z ↦ by
        simp_rw [hΦ₂_pt]
        rw [deriv_fun_add (hdiff_th hu r θ z) (hdiff_th hb r θ z)]
        have h1 := deriv_theta_inner3_sq_le hu hu hu_le hu_le (by linarith [hr.1]) hr.2 θ z
        have h2 := deriv_theta_inner3_sq_le hb hb hb_le hb_le (by linarith [hr.1]) hr.2 θ z
        have hnn : 0 ≤ R ^ 2 * (Mu ^ 2 * gradNormSq3 b (cylPoint r θ z) +
            Mb ^ 2 * gradNormSq3 u (cylPoint r θ z)) := by
          have := gradNormSq3_nonneg u (cylPoint r θ z)
          have := gradNormSq3_nonneg b (cylPoint r θ z)
          positivity
        dsimp only [A₂]
        nlinarith [sq_nonneg (deriv (fun φ ↦ ⟪u (cylPoint r φ z), u (cylPoint r φ z)⟫_ℝ) θ -
          deriv (fun φ ↦ ⟪b (cylPoint r φ z), b (cylPoint r φ z)⟫_ℝ) θ)])
    have hMwu_le : Mwu ≤ Mwu + 1 := by linarith
    have hterm_nn : 0 ≤ R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
      positivity
    calc (1 / 2 : ℝ) * _
        ≤ (1 / 2 : ℝ) * (Mwu * 4 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) *
            Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (annulusDirichletEnergy u b R)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ ≤ K₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
          dsimp only [K₂]
          have hlin : (1 / 2 : ℝ) * (Mwu * 4 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) *
              Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
              Real.sqrt (annulusDirichletEnergy u b R)) =
              Mwu * (2 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
                (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R))) := by ring
          rw [hlin]
          calc Mwu * (2 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
                  (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)))
              ≤ (Mwu + 1) * (2 * Real.sqrt (A₂ * (1 + (2 * Real.pi) ^ 2)) *
                  Real.sqrt (2 * Real.pi) *
                  (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R))) := by gcongr
            _ = _ := by ring
  · rw [energyFluxI4_def, integral_slabAnnulus_mul_radialCompAt
      (fun x ↦ ⟪u x, b x⟫_ℝ) (hu.continuous.inner hb.continuous) hb hR]
    have hbnd := case3_mean_zero_flux_bound hu hb hb hper_b (fun x ↦ (hdiv x).2)
      hMwb_nn hMwb hΦ₄_cd hA₄_pos hR
      (fun r _ θ z ↦ by
        have h1 := deriv_z_inner3_sq_le hu hb hu_le hb_le r θ z
        dsimp only [A₄]
        nlinarith [sq_nonneg Mu, sq_nonneg Mb, gradNormSq3_nonneg u (cylPoint r θ z),
          gradNormSq3_nonneg b (cylPoint r θ z)])
      (fun r hr θ z ↦ by
        have h1 := deriv_theta_inner3_sq_le hu hb hu_le hb_le (by linarith [hr.1]) hr.2 θ z
        have h2 : gradNormSq3 u (cylPoint r θ z) * Mb ^ 2 +
            Mu ^ 2 * gradNormSq3 b (cylPoint r θ z) ≤
            (Mu ^ 2 + Mb ^ 2) *
              (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z)) := by
          nlinarith [sq_nonneg Mu, sq_nonneg Mb, gradNormSq3_nonneg u (cylPoint r θ z),
            gradNormSq3_nonneg b (cylPoint r θ z)]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * R ^ 2)
        dsimp only [A₄]; linarith)
    have hMwb_le : Mwb ≤ Mwb + 1 := by linarith
    have hterm_nn : 0 ≤ R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
      positivity
    calc _ ≤ Mwb * (4 * Real.sqrt (A₄ * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
            (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R))) := by linarith
      _ ≤ (Mwb + 1) * (4 * Real.sqrt (A₄ * (1 + (2 * Real.pi) ^ 2)) * Real.sqrt (2 * Real.pi) *
            (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R))) := by gcongr
      _ = K₄ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
          dsimp only [K₄]; ring

end EnergyFluxCase3

end Papers.arxiv_2212_05809
