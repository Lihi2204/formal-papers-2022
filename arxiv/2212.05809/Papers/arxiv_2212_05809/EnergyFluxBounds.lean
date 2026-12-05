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
public import Papers.arxiv_2212_05809.Poincare

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Annular Energy Flux Estimates (`I₁, I₂, I₄, I₅, I₆`)

Formalizes the annular boundary flux bounds in Section 3 of `arXiv:2212.05809`:
* `\eqref{eq: I1_estimate}`, `\eqref{eq: I5_estimate}`, `\eqref{eq: I6_estimate}`:
  bounds on `|I₁|`, `|I₅|`, and `|I₆|` valid in all three cases (i)--(iii).
* `\eqref{eq: I2_estimate}`, `\eqref{eq: I4_estimate}`:
  bounds on `|I₂|` and `|I₄|` under axisymmetry of `(u^θ, b^θ)` or `(u^r, b^r)` (Cases (i)--(ii)).

## Main declarations

* `Papers.arxiv_2212_05809.energyFlux_I1_I5_I6_le`:
  uniform `R^{1/2} ‖∇(u,b)‖_{L^2(O_R)}` bounds for `|I₁|`, `|I₅|`, and `|I₆|`.
* `Papers.arxiv_2212_05809.energyFlux_I2_I4_axisym_le`:
  uniform `R^{1/2} ‖∇(u,b)‖_{L^2(O_R)}` bounds for `|I₂|` and `|I₄|` in Cases (i)--(ii).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3:
* Equations `\eqref{eq: I1_estimate}`--`\eqref{eq: I4_estimate}` (lines 399--410):
  `energyFlux_I1_I5_I6_le`, `energyFlux_I2_I4_axisym_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section EnergyFluxBounds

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

private lemma tripleIntegral_cauchySchwarz_weight_r {R : ℝ} (hR : 2 ≤ R)
    {f g : (ℝ × ℝ) × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        |f ((r, θ), z)| * |g ((r, θ), z)| * r) ≤
      Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        f ((r, θ), z) ^ 2 * r) *
      Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        g ((r, θ), z) ^ 2 * r) := by
  have hab : R - 1 ≤ R := by linarith
  have hcd : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hef : (0 : ℝ) ≤ 1 := zero_le_one
  let If := ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
    f ((r, θ), z) ^ 2 * r
  let Ig := ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
    g ((r, θ), z) ^ 2 * r
  have hIf_nn : 0 ≤ If := tripleIntegral_nonnegF (R - 1) R 0 (2 * Real.pi) 0 1 hab hcd hef
    (fun p ↦ f p ^ 2 * p.1.1) fun r hr _ _ _ _ ↦ mul_nonneg (sq_nonneg _) (by linarith [hr.1])
  have hIg_nn : 0 ≤ Ig := tripleIntegral_nonnegF (R - 1) R 0 (2 * Real.pi) 0 1 hab hcd hef
    (fun p ↦ g p ^ 2 * p.1.1) fun r hr _ _ _ _ ↦ mul_nonneg (sq_nonneg _) (by linarith [hr.1])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set den : ℝ := Real.sqrt If + Real.sqrt Ig + 1
  have hden_pos : 0 < den := by positivity
  set ε' : ℝ := min 1 (ε / den)
  have hε'_pos : 0 < ε' := lt_min zero_lt_one (div_pos hε hden_pos)
  have hε'_le_one : ε' ≤ 1 := min_le_left _ _
  have hε'_le_div : ε' ≤ ε / den := min_le_right _ _
  set A : ℝ := Real.sqrt If + ε'
  set B : ℝ := Real.sqrt Ig + ε'
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hpt : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      2 * (|f ((r, θ), z)| * |g ((r, θ), z)| * r) ≤
        (B / A) * (f ((r, θ), z) ^ 2 * r) + (A / B) * (g ((r, θ), z) ^ 2 * r) := by
    intro r hr θ _ z _
    have hr_nn : 0 ≤ r := by linarith [hr.1]
    have habs_f : |f ((r, θ), z)| ^ 2 = f ((r, θ), z) ^ 2 := sq_abs _
    have habs_g : |g ((r, θ), z)| ^ 2 = g ((r, θ), z) ^ 2 := sq_abs _
    have hdiv : 2 * (|f ((r, θ), z)| * |g ((r, θ), z)|) ≤
        (B / A) * f ((r, θ), z) ^ 2 + (A / B) * g ((r, θ), z) ^ 2 := by
      have hsq_nn : 0 ≤ (B * |f ((r, θ), z)| - A * |g ((r, θ), z)|) ^ 2 / (A * B) :=
        div_nonneg (sq_nonneg _) (mul_pos hA_pos hB_pos).le
      have hsq_id : (B * |f ((r, θ), z)| - A * |g ((r, θ), z)|) ^ 2 / (A * B) =
          (B / A) * f ((r, θ), z) ^ 2 + (A / B) * g ((r, θ), z) ^ 2 -
            2 * (|f ((r, θ), z)| * |g ((r, θ), z)|) := by
        rw [← habs_f, ← habs_g]; field_simp [hA_pos.ne', hB_pos.ne']; ring
      linarith
    nlinarith
  have hmono := tripleIntegral_monoF (R - 1) R 0 (2 * Real.pi) 0 1 hab hcd hef
    (fun p ↦ 2 * (|f p| * |g p| * p.1.1))
    (fun p ↦ (B / A) * (f p ^ 2 * p.1.1) + (A / B) * (g p ^ 2 * p.1.1))
    (continuous_const.mul ((hf.abs.mul hg.abs).mul (continuous_fst.comp continuous_fst)))
    ((continuous_const.mul ((hf.pow 2).mul (continuous_fst.comp continuous_fst))).add
      (continuous_const.mul ((hg.pow 2).mul (continuous_fst.comp continuous_fst)))) hpt
  have hIf_le_A2 : If ≤ A ^ 2 :=
    (Real.sq_sqrt hIf_nn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hIg_le_B2 : Ig ≤ B ^ 2 :=
    (Real.sq_sqrt hIg_nn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hrhs' : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      ((B / A) * (f ((r, θ), z) ^ 2 * r) + (A / B) * (g ((r, θ), z) ^ 2 * r))) =
      (B / A) * If + (A / B) * Ig := by
    refine (tripleIntegral_addF (R - 1) R 0 (2 * Real.pi) 0 1
      (continuous_const.mul ((hf.pow 2).mul (continuous_fst.comp continuous_fst)))
      (continuous_const.mul ((hg.pow 2).mul (continuous_fst.comp continuous_fst)))).trans ?_
    dsimp only [If, Ig]
    congr 1
    · dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
      simp_rw [intervalIntegral.integral_const_mul]
    · dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
      simp_rw [intervalIntegral.integral_const_mul]
  have hlhs' : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      2 * (|f ((r, θ), z)| * |g ((r, θ), z)| * r)) =
      2 * (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        |f ((r, θ), z)| * |g ((r, θ), z)| * r) := by
    simp_rw [intervalIntegral.integral_const_mul]
  have h1 : (B / A) * If ≤ (B / A) * A ^ 2 := mul_le_mul_of_nonneg_left hIf_le_A2 (by positivity)
  have h2 : (A / B) * Ig ≤ (A / B) * B ^ 2 := mul_le_mul_of_nonneg_left hIg_le_B2 (by positivity)
  have h1' : (B / A) * A ^ 2 = A * B := by field_simp [hA_pos.ne']
  have h2' : (A / B) * B ^ 2 = A * B := by field_simp [hB_pos.ne']
  have hAB1 : A * B =
      Real.sqrt If * Real.sqrt Ig + ε' * (Real.sqrt If + Real.sqrt Ig + ε') := by
    dsimp [A, B]; ring
  have hAB2 : ε' * (Real.sqrt If + Real.sqrt Ig + ε') ≤ ε' * den := by dsimp [den]; gcongr
  have hAB3 : ε' * den ≤ ε := (le_div_iff₀ hden_pos).mp hε'_le_div
  linarith

lemma abs_tripleIntegral_r_le_sqrt_shell {R C : ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C)
    {H W : (ℝ × ℝ) × ℝ → ℝ} (hH : Continuous H) (hW : Continuous W)
    (hW_nn : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      0 ≤ W ((r, θ), z))
    (hHW : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |H ((r, θ), z)| ≤ C * Real.sqrt (W ((r, θ), z))) :
    |∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * H ((r, θ), z)| ≤
      C * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          W ((r, θ), z) * r) := by
  have hR_pos : 0 < R := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have habs := abs_tripleIntegral_leF (R - 1) R 0 (2 * Real.pi) 0 1
    (by linarith) h2pi_pos.le zero_le_one
    (fun p ↦ p.1.1 * H p) (fun p ↦ C * (|Real.sqrt (W p)| * |(1 : ℝ)| * p.1.1))
    ((continuous_fst.comp continuous_fst).mul hH)
    (continuous_const.mul ((hW.sqrt.abs.mul continuous_const).mul
      (continuous_fst.comp continuous_fst)))
    fun r hr θ hθ z hz ↦ by
      have hr0 : 0 ≤ r := by linarith [hr.1]
      rw [abs_mul, abs_of_nonneg hr0, abs_of_nonneg (Real.sqrt_nonneg _), abs_one, mul_one]
      have h1 := hHW r hr θ hθ z hz
      nlinarith [Real.sqrt_nonneg (W ((r, θ), z))]
  have hlin : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      C * (|Real.sqrt (W ((r, θ), z))| * |(1 : ℝ)| * r)) =
      C * ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        |Real.sqrt (W ((r, θ), z))| * |(1 : ℝ)| * r := by
    simp_rw [intervalIntegral.integral_const_mul]
  have hcs := tripleIntegral_cauchySchwarz_weight_r hR hW.sqrt
    (continuous_const : Continuous (fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ)))
  have hsq_eq : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      Real.sqrt (W ((r, θ), z)) ^ 2 * r) =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        W ((r, θ), z) * r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le h2pi_pos.le] at hθ
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le zero_le_one] at hz
    rw [Real.sq_sqrt (hW_nn r hr θ hθ z hz)]
  rw [hsq_eq] at hcs
  have hshell : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      (1 : ℝ) ^ 2 * r) ≤ 2 * Real.pi * R := by
    have hm := tripleIntegral_monoF (R - 1) R 0 (2 * Real.pi) 0 1
      (by linarith) h2pi_pos.le zero_le_one
      (fun p ↦ (1 : ℝ) ^ 2 * p.1.1) (fun _ ↦ R)
      (continuous_const.mul (continuous_fst.comp continuous_fst)) continuous_const
      fun r hr _ _ _ _ ↦ by linarith [hr.2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm ⊢
    linarith
  have hvol_sqrt : Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      (1 : ℝ) ^ 2 * r) ≤ Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) :=
    (Real.sqrt_le_sqrt hshell).trans_eq
      (by rw [Real.sqrt_mul h2pi_pos.le R, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow])
  have hWint_nn : 0 ≤ ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      W ((r, θ), z) * r :=
    tripleIntegral_nonnegF (R - 1) R 0 (2 * Real.pi) 0 1 (by linarith) h2pi_pos.le zero_le_one
      (fun p ↦ W p * p.1.1)
      fun r hr θ hθ z hz ↦ mul_nonneg (hW_nn r hr θ hθ z hz) (by linarith [hr.1])
  calc |∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          r * H ((r, θ), z)|
      ≤ C * ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          |Real.sqrt (W ((r, θ), z))| * |(1 : ℝ)| * r := by linarith
    _ ≤ C * (Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            W ((r, θ), z) * r) *
          Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            (1 : ℝ) ^ 2 * r)) := mul_le_mul_of_nonneg_left hcs hC
    _ ≤ C * (Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            W ((r, θ), z) * r) * (Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2))) := by gcongr
    _ = C * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
          Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            W ((r, θ), z) * r) := by ring

private lemma isClosed_slabAnnulusF (R : ℝ) : IsClosed (slabAnnulus R) := by
  rw [slabAnnulus_def]
  have hr2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)
  exact (isClosed_le continuous_const hr2).inter
    ((isClosed_le hr2 continuous_const).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))

private def radialDenomReg (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

private lemma one_le_radialDenomReg (x : EuclideanSpace ℝ (Fin 3)) : 1 ≤ radialDenomReg x :=
  le_max_left _ _

private lemma continuous_radialDenomReg : Continuous radialDenomReg := by
  have hr2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)
  exact continuous_const.max hr2.sqrt

private lemma radialDenomReg_eq_of_mem_slabAnnulus {R : ℝ} (hR : 2 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ slabAnnulus R) :
    radialDenomReg x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  have hx1 : (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hx.1
  exact max_eq_right (Real.le_sqrt_of_sq_le (by nlinarith))

private lemma radialDenomReg_cylPoint {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    radialDenomReg (cylPoint r θ z) = r := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp only [radialDenomReg, cylPoint_def, vec3_zero, vec3_one, hsq,
    Real.sqrt_sq (by linarith : 0 ≤ r)]
  exact max_eq_right hr

private def radialCompReg
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u x 0 * x 0 + u x 1 * x 1) / radialDenomReg x

private lemma continuous_radialCompReg
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (radialCompReg u) := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  exact (((hc0.comp hu.continuous).mul hc0).add ((hc1.comp hu.continuous).mul hc1)).div
    continuous_radialDenomReg fun x ↦ by linarith [one_le_radialDenomReg x]

private def radialDerivVecReg
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0 / radialDenomReg x) • vecPartialDeriv 0 u x +
    (x 1 / radialDenomReg x) • vecPartialDeriv 1 u x

private lemma continuous_radialDerivVecReg
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (radialDerivVecReg u) := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hden : ∀ x, radialDenomReg x ≠ 0 := fun x ↦ by linarith [one_le_radialDenomReg x]
  exact ((hc0.div continuous_radialDenomReg hden).smul
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)).add
    ((hc1.div continuous_radialDenomReg hden).smul
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const))

private lemma radialDerivVecReg_cylPoint
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    radialDerivVecReg u (cylPoint r θ z) =
      Real.cos θ • vecPartialDeriv 0 u (cylPoint r θ z) +
        Real.sin θ • vecPartialDeriv 1 u (cylPoint r θ z) := by
  have hr_pos : 0 < r := by linarith
  simp only [radialDerivVecReg]
  rw [radialDenomReg_cylPoint hr]
  simp only [cylPoint_def, vec3_zero, vec3_one]
  have hc0 : r * Real.cos θ / r = Real.cos θ := by field_simp [hr_pos.ne']
  have hc1 : r * Real.sin θ / r = Real.sin θ := by field_simp [hr_pos.ne']
  rw [hc0, hc1]

private def gradRadialCutoffReg (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-x 0 / radialDenomReg x) (-x 1 / radialDenomReg x) 0

private lemma continuous_gradRadialCutoffReg : Continuous gradRadialCutoffReg := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hden : ∀ x, radialDenomReg x ≠ 0 := fun x ↦ by linarith [one_le_radialDenomReg x]
  have heq : gradRadialCutoffReg = fun x ↦
      (-x 0 / radialDenomReg x) • e3F 0 + (-x 1 / radialDenomReg x) • e3F 1 := by
    funext x; ext i
    fin_cases i <;> simp [gradRadialCutoffReg, vec3_apply, e3F, EuclideanSpace.single]
  rw [heq]
  exact (((hc0.neg.div continuous_radialDenomReg hden).smul continuous_const).add
    ((hc1.neg.div continuous_radialDenomReg hden).smul continuous_const))

private lemma energyFluxI1_eq_polar
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 2 ≤ R) :
    energyFluxI1 u R =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * ⟪radialDerivVecReg u (cylPoint r θ z), u (cylPoint r θ z)⟫_ℝ := by
  rw [energyFluxI1_def]
  have hcongr : (∫ x in slabAnnulus R, ⟪radialDerivVecAt u x, u x⟫_ℝ) =
      ∫ x in slabAnnulus R, ⟪radialDerivVecReg u x, u x⟫_ℝ :=
    setIntegral_congr_fun (isClosed_slabAnnulusF R).measurableSet fun x hx ↦ by
      simp only [radialDerivVecReg, radialDerivVecAt_def,
        radialDenomReg_eq_of_mem_slabAnnulus hR hx]
  rw [hcongr]
  exact integral_slabAnnulus_eq_polar ((continuous_radialDerivVecReg hu).inner hu.continuous) hR

private lemma energyFluxI6_eq_polar
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiff ℝ ∞ b) (δ : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    energyFluxI6 δ b R = δ *
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * ⟪cross3 (curl3 b (cylPoint r θ z)) (b (cylPoint r θ z)),
          cross3 (-radialUnit θ) (b (cylPoint r θ z))⟫_ℝ := by
  rw [energyFluxI6_def]; congr 1
  have hcongr : (∫ x in slabAnnulus R,
      ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ) =
      ∫ x in slabAnnulus R,
        ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffReg x) (b x)⟫_ℝ :=
    setIntegral_congr_fun (isClosed_slabAnnulusF R).measurableSet fun x hx ↦ by
      simp only [gradRadialCutoffReg, gradRadialCutoffAt_def,
        radialDenomReg_eq_of_mem_slabAnnulus hR hx]
  rw [hcongr, integral_slabAnnulus_eq_polar
    ((continuous_cross3F (continuous_curl3F hb) hb.continuous).inner
      (continuous_cross3F continuous_gradRadialCutoffReg hb.continuous)) hR]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (by linarith)] at hr
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hr_pos : 0 < r := by linarith
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  have hgrad : gradRadialCutoffReg (cylPoint r θ z) = -radialUnit θ := by
    simp only [gradRadialCutoffReg]
    rw [radialDenomReg_cylPoint hr1 θ z]
    ext i; fin_cases i <;>
      simp [cylPoint_def, radialUnit_def, vec3_apply] <;> field_simp [hr_pos.ne']
  rw [hgrad]

lemma integral_slabAnnulus_mul_radialCompAt
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hΦ : Continuous Φ)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hw : ContDiff ℝ ∞ w)
    {R : ℝ} (hR : 2 ≤ R) :
    (∫ x in slabAnnulus R, Φ x * radialCompAt w x) =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * (Φ (cylPoint r θ z) * cylRadialComp w r θ z) := by
  have hcongr : (∫ x in slabAnnulus R, Φ x * radialCompAt w x) =
      ∫ x in slabAnnulus R, Φ x * radialCompReg w x :=
    setIntegral_congr_fun (isClosed_slabAnnulusF R).measurableSet fun x hx ↦ by
      simp only [radialCompReg, radialCompAt_def, radialDenomReg_eq_of_mem_slabAnnulus hR hx]
  rw [hcongr, integral_slabAnnulus_eq_polar
    (F := fun x ↦ Φ x * radialCompReg w x) (hΦ.mul (continuous_radialCompReg hw)) hR]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (by linarith)] at hr
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hr_pos : 0 < r := by linarith
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  have hrc : radialCompReg w (cylPoint r θ z) = cylRadialComp w r θ z := by
    rw [radialCompReg, radialDenomReg_cylPoint hr1 θ z]
    simp only [cylPoint_def, vec3_zero, vec3_one, cylRadialComp_def]
    field_simp [hr_pos.ne']
  rw [hrc]

lemma continuous_cylPoint3F :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
  continuous_cylPointF (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd

private lemma annulusDirichletEnergy_eq_sum
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    annulusDirichletEnergy u b R =
      (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          gradNormSq3 u (cylPoint r θ z) * r) +
        (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          gradNormSq3 b (cylPoint r θ z) * r) := by
  rw [annulusDirichletEnergy_def, integral_slabAnnulus_eq_polar
    (F := fun x ↦ gradNormSq3 u x + gradNormSq3 b x)
    ((continuous_gradNormSq3F hu).add (continuous_gradNormSq3F hb)) hR]
  refine (tripleIntegral_congrF (R - 1) R 0 (2 * Real.pi) 0 1
    (F := fun p ↦ p.1.1 * (gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) +
      gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2)))
    (G := fun p ↦ gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) * p.1.1 +
      gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2) * p.1.1)
    fun r θ z ↦ by ring).trans ?_
  exact tripleIntegral_addF (R - 1) R 0 (2 * Real.pi) 0 1
    (((continuous_gradNormSq3F hu).comp continuous_cylPoint3F).mul
      (continuous_fst.comp continuous_fst))
    (((continuous_gradNormSq3F hb).comp continuous_cylPoint3F).mul
      (continuous_fst.comp continuous_fst))

private lemma annulusDirichletEnergy_pieces
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        gradNormSq3 u (cylPoint r θ z) * r) ≤ Real.sqrt (annulusDirichletEnergy u b R) ∧
      Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        gradNormSq3 b (cylPoint r θ z) * r) ≤ Real.sqrt (annulusDirichletEnergy u b R) := by
  have hE := annulusDirichletEnergy_eq_sum hu hb hR
  have hEu : 0 ≤ ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      gradNormSq3 u (cylPoint r θ z) * r :=
    tripleIntegral_nonnegF (R - 1) R 0 (2 * Real.pi) 0 1 (by linarith) (by positivity) zero_le_one
      (fun p ↦ gradNormSq3 u (cylPoint p.1.1 p.1.2 p.2) * p.1.1)
      fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hEb : 0 ≤ ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      gradNormSq3 b (cylPoint r θ z) * r :=
    tripleIntegral_nonnegF (R - 1) R 0 (2 * Real.pi) 0 1 (by linarith) (by positivity) zero_le_one
      (fun p ↦ gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2) * p.1.1)
      fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hr.1])
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

private lemma norm_radialDerivVecReg_cylPoint_le
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    ‖radialDerivVecReg u (cylPoint r θ z)‖ ≤ 2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [radialDerivVecReg_cylPoint u hr θ z]
  set x := cylPoint r θ z
  have hvp : ∀ i : Fin 3, ‖vecPartialDeriv i u x‖ ≤ Real.sqrt (gradNormSq3 u x) := fun i ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, gradNormSq3_def]
    exact Finset.single_le_sum (f := fun k ↦ ∑ j : Fin 3, vecPartialDeriv k u x j ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h0 : ‖Real.cos θ • vecPartialDeriv 0 u x‖ ≤ Real.sqrt (gradNormSq3 u x) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_cos_le_one θ) (hvp 0) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have h1 : ‖Real.sin θ • vecPartialDeriv 1 u x‖ ≤ Real.sqrt (gradNormSq3 u x) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_sin_le_one θ) (hvp 1) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  calc ‖Real.cos θ • vecPartialDeriv 0 u x + Real.sin θ • vecPartialDeriv 1 u x‖
      ≤ ‖Real.cos θ • vecPartialDeriv 0 u x‖ + ‖Real.sin θ • vecPartialDeriv 1 u x‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (gradNormSq3 u x) + Real.sqrt (gradNormSq3 u x) := add_le_add h0 h1
    _ = 2 * Real.sqrt (gradNormSq3 u x) := by ring

private lemma norm_cross3_le (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 v w‖ ≤ ‖v‖ * ‖w‖ := by
  have hsq : ‖cross3 v w‖ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, cross3_def, norm_sq_vec3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg v) (norm_nonneg w))

private lemma norm_curl3_le_two_sqrt_gradNormSq3
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiff ℝ ∞ b) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖curl3 b x‖ ≤ 2 * Real.sqrt (gradNormSq3 b x) := by
  have hsq : ‖curl3 b x‖ ^ 2 ≤ (2 * Real.sqrt (gradNormSq3 b x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (gradNormSq3_nonneg b x), curl3_def, norm_sq_vec3,
      gradNormSq3_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, ← vecPartialDeriv_coord (hb.differentiable (by simp) x)]
    nlinarith [sq_nonneg (vecPartialDeriv 1 b x 2 + vecPartialDeriv 2 b x 1),
      sq_nonneg (vecPartialDeriv 2 b x 0 + vecPartialDeriv 0 b x 2),
      sq_nonneg (vecPartialDeriv 0 b x 1 + vecPartialDeriv 1 b x 0)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Flux bounds `\eqref{eq: I1_estimate}`, `\eqref{eq: I5_estimate}`, `\eqref{eq: I6_estimate}`**:
for any smooth bounded vector fields `u, b` on `ℝ³`, `|I₁(R)|`, `|I₅(R)|`, and `|I₆(R)|` are bounded
by `C R^{1/2} ‖∇(u, b)‖_{L^2(O_R)}` uniformly for `R ≥ 2`. -/
theorem energyFlux_I1_I5_I6_le {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hb_bdd : Bornology.IsBounded (Set.range b)) :
    ∃ C₁ C₅ C₆ : ℝ, 0 < C₁ ∧ 0 < C₅ ∧ 0 < C₆ ∧
      ∀ R : ℝ, 2 ≤ R →
        |energyFluxI1 u R| ≤ C₁ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) ∧
        |energyFluxI5 b R| ≤ C₅ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) ∧
        |energyFluxI6 δ b R| ≤
          C₆ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  obtain ⟨Mu, hMu_pos, hMu⟩ := hu_bdd.exists_pos_norm_le
  obtain ⟨Mb, hMb_pos, hMb⟩ := hb_bdd.exists_pos_norm_le
  have hu_le : ∀ x, ‖u x‖ ≤ Mu := fun x ↦ hMu (u x) ⟨x, rfl⟩
  have hb_le : ∀ x, ‖b x‖ ≤ Mb := fun x ↦ hMb (b x) ⟨x, rfl⟩
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2 * Mu * Real.sqrt (2 * Real.pi), 2 * Mb * Real.sqrt (2 * Real.pi),
    (|δ| + 1) * (2 * Mb ^ 2) * Real.sqrt (2 * Real.pi),
    by positivity, by positivity, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_pieces hu hb hR
  have hI1_gen : ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Mw : ℝ},
      ContDiff ℝ ∞ w → 0 < Mw → (∀ x, ‖w x‖ ≤ Mw) →
      |energyFluxI1 w R| ≤ 2 * Mw * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          gradNormSq3 w (cylPoint r θ z) * r) := by
    intro w Mw hw hMw_pos hw_le
    rw [energyFluxI1_eq_polar hw hR]
    refine abs_tripleIntegral_r_le_sqrt_shell hR (by positivity)
      (H := fun p ↦ ⟪radialDerivVecReg w (cylPoint p.1.1 p.1.2 p.2),
        w (cylPoint p.1.1 p.1.2 p.2)⟫_ℝ)
      (W := fun p ↦ gradNormSq3 w (cylPoint p.1.1 p.1.2 p.2))
      (((continuous_radialDerivVecReg hw).comp continuous_cylPoint3F).inner
        (hw.continuous.comp continuous_cylPoint3F))
      ((continuous_gradNormSq3F hw).comp continuous_cylPoint3F)
      (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg w _)
      fun r hr θ _ z _ ↦ ?_
    have hr1 : 1 ≤ r := by linarith [hr.1]
    calc |⟪radialDerivVecReg w (cylPoint r θ z), w (cylPoint r θ z)⟫_ℝ|
        ≤ ‖radialDerivVecReg w (cylPoint r θ z)‖ * ‖w (cylPoint r θ z)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * Real.sqrt (gradNormSq3 w (cylPoint r θ z))) * Mw :=
          mul_le_mul (norm_radialDerivVecReg_cylPoint_le w hr1 θ z) (hw_le _)
            (norm_nonneg _) (by positivity)
      _ = 2 * Mw * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact (hI1_gen hu hMu_pos hu_le).trans (by gcongr)
  · change |energyFluxI1 b R| ≤ _
    exact (hI1_gen hb hMb_pos hb_le).trans (by gcongr)
  · rw [energyFluxI6_eq_polar hb δ hR, abs_mul]
    have hrad : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ -radialUnit p.1.2) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦ -radialUnit p.1.2) =
          fun p ↦ (-Real.cos p.1.2) • e3F 0 + (-Real.sin p.1.2) • e3F 1 := by
        funext p; ext i
        fin_cases i <;> simp [radialUnit_def, vec3_apply, e3F, EuclideanSpace.single]
      rw [heq]
      have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
      exact ((Real.continuous_cos.comp hth).neg.smul continuous_const).add
        ((Real.continuous_sin.comp hth).neg.smul continuous_const)
    have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        cross3 (curl3 b (cylPoint p.1.1 p.1.2 p.2)) (b (cylPoint p.1.1 p.1.2 p.2))) :=
      (continuous_cross3F (continuous_curl3F hb) hb.continuous).comp continuous_cylPoint3F
    have hb_cyl : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ b (cylPoint p.1.1 p.1.2 p.2)) :=
      hb.continuous.comp continuous_cylPoint3F
    have hc2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        cross3 (-radialUnit p.1.2) (b (cylPoint p.1.1 p.1.2 p.2))) := by
      have hr_c : ∀ i : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (-radialUnit p.1.2) i) := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hrad
      have hb_c : ∀ i : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ ↦
          (b (cylPoint p.1.1 p.1.2 p.2)) i) := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hb_cyl
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦
          cross3 (-radialUnit p.1.2) (b (cylPoint p.1.1 p.1.2 p.2))) = fun p ↦
          ((-radialUnit p.1.2) 1 * (b (cylPoint p.1.1 p.1.2 p.2)) 2 -
            (-radialUnit p.1.2) 2 * (b (cylPoint p.1.1 p.1.2 p.2)) 1) • e3F 0 +
          ((-radialUnit p.1.2) 2 * (b (cylPoint p.1.1 p.1.2 p.2)) 0 -
            (-radialUnit p.1.2) 0 * (b (cylPoint p.1.1 p.1.2 p.2)) 2) • e3F 1 +
          ((-radialUnit p.1.2) 0 * (b (cylPoint p.1.1 p.1.2 p.2)) 1 -
            (-radialUnit p.1.2) 1 * (b (cylPoint p.1.1 p.1.2 p.2)) 0) • e3F 2 := by
        funext p; ext i
        fin_cases i <;> simp [cross3_def, vec3_apply, e3F, EuclideanSpace.single]
      rw [heq]
      exact ((((hr_c 1).mul (hb_c 2)).sub ((hr_c 2).mul (hb_c 1))).smul continuous_const).add
        ((((hr_c 2).mul (hb_c 0)).sub ((hr_c 0).mul (hb_c 2))).smul continuous_const) |>.add
        ((((hr_c 0).mul (hb_c 1)).sub ((hr_c 1).mul (hb_c 0))).smul continuous_const)
    have hbnd := abs_tripleIntegral_r_le_sqrt_shell hR (by positivity : 0 ≤ 2 * Mb ^ 2)
      (H := fun p ↦ ⟪cross3 (curl3 b (cylPoint p.1.1 p.1.2 p.2)) (b (cylPoint p.1.1 p.1.2 p.2)),
        cross3 (-radialUnit p.1.2) (b (cylPoint p.1.1 p.1.2 p.2))⟫_ℝ)
      (W := fun p ↦ gradNormSq3 b (cylPoint p.1.1 p.1.2 p.2))
      (hc1.inner hc2)
      ((continuous_gradNormSq3F hb).comp continuous_cylPoint3F)
      (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg b _)
      fun r _ θ _ z _ ↦ by
        set x := cylPoint r θ z
        have hc2 := norm_cross3_le (-radialUnit θ) (b x)
        rw [norm_neg, norm_radialUnit, one_mul] at hc2
        have h1 : ‖cross3 (curl3 b x) (b x)‖ ≤ 2 * Mb * Real.sqrt (gradNormSq3 b x) := by
          have := norm_cross3_le (curl3 b x) (b x)
          have := norm_curl3_le_two_sqrt_gradNormSq3 hb x
          have := hb_le x
          nlinarith [norm_nonneg (curl3 b x), norm_nonneg (b x),
            Real.sqrt_nonneg (gradNormSq3 b x)]
        calc |⟪cross3 (curl3 b x) (b x), cross3 (-radialUnit θ) (b x)⟫_ℝ|
            ≤ ‖cross3 (curl3 b x) (b x)‖ * ‖cross3 (-radialUnit θ) (b x)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (2 * Mb * Real.sqrt (gradNormSq3 b x)) * Mb :=
              mul_le_mul h1 (hc2.trans (hb_le x)) (norm_nonneg _) (by positivity)
          _ = 2 * Mb ^ 2 * Real.sqrt (gradNormSq3 b x) := by ring
    have hbnd' : |∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * ⟪cross3 (curl3 b (cylPoint r θ z)) (b (cylPoint r θ z)),
          cross3 (-radialUnit θ) (b (cylPoint r θ z))⟫_ℝ| ≤
        2 * Mb ^ 2 * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
          Real.sqrt (annulusDirichletEnergy u b R) :=
      hbnd.trans (by gcongr)
    calc |δ| * _
        ≤ (|δ| + 1) * (2 * Mb ^ 2 * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (annulusDirichletEnergy u b R)) :=
          mul_le_mul (by linarith) hbnd' (abs_nonneg _) (by positivity)
      _ = (|δ| + 1) * (2 * Mb ^ 2) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (annulusDirichletEnergy u b R) := by ring

private lemma deriv_coord_cylPoint_theta
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) (j : Fin 3) :
    deriv (fun φ ↦ u (cylPoint r φ z) j) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) j +
        r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) j := by
  have hd := deriv_cylPoint_theta (f := fun y ↦ u y j)
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu).differentiable (by simp) _)
    (r := r) (θ := θ) (z := z)
  rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 j,
    vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 j]

private lemma deriv_coord_cylPoint_z
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) (j : Fin 3) :
    deriv (fun ζ ↦ u (cylPoint r θ ζ) j) z =
      vecPartialDeriv 2 u (cylPoint r θ z) j := by
  have hd := deriv_cylPoint_z (f := fun y ↦ u y j)
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu).differentiable (by simp) _)
    (r := r) (θ := θ) (z := z)
  rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 2 j]

private lemma deriv_cylRadialComp_z_eqF
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun ζ ↦ cylRadialComp u r θ ζ) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 0 * Real.cos θ +
        vecPartialDeriv 2 u (cylPoint r θ z) 1 * Real.sin θ := by
  have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun ζ ↦ u (cylPoint r θ ζ) j) z := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      (hu.comp (contDiff_cylPointF contDiff_const contDiff_const contDiff_id))).differentiable
      (by simp) z
  change deriv (fun ζ ↦ u (cylPoint r θ ζ) 0 * Real.cos θ +
    u (cylPoint r θ ζ) 1 * Real.sin θ) z = _
  rw [deriv_fun_add ((hc 0).mul_const _) ((hc 1).mul_const _),
    deriv_mul_const_field, deriv_mul_const_field,
    deriv_coord_cylPoint_z hu r θ z 0, deriv_coord_cylPoint_z hu r θ z 1]

/-- **Flux bounds `\eqref{eq: I2_estimate}` and `\eqref{eq: I4_estimate}` in Cases (i)--(ii)**:
if `u, b` are smooth, bounded, `z`-periodic, divergence-free vector fields such that either
`u^θ` or `u^r` is axisymmetric and either `b^θ` or `b^r` is axisymmetric, then `|I₂(R)|` and
`|I₄(R)|` are bounded by `C R^{1/2} ‖∇(u, b)‖_{L^2(O_R)}` uniformly for `R ≥ 2`. -/
theorem energyFlux_I2_I4_axisym_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hb_bdd : Bornology.IsBounded (Set.range b))
    (hper_u : IsPeriodicInZ u) (hper_b : IsPeriodicInZ b)
    (hdiv : ∀ x, divergence3 u x = 0 ∧ divergence3 b x = 0)
    (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u) ∨ IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylSwirlComp b) ∨ IsAxisymmetricCylComp (cylRadialComp b)) :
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
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(1 / 2 : ℝ) * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi),
    Mu * Mb * Real.sqrt (2 * Real.pi), by positivity, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_pieces hu hb hR
  have hrad_le_E : ∀ {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ w → IsPeriodicInZ w → (∀ x, divergence3 w x = 0) →
      (IsAxisymmetricCylComp (cylSwirlComp w) ∨ IsAxisymmetricCylComp (cylRadialComp w)) →
      (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          cylRadialComp w r θ z ^ 2 * r) ≤
        ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          gradNormSq3 w (cylPoint r θ z) * r := by
    intro w hw hper_w hdiv_w haxi_w
    have hp := poincare_annulus_radial hw hper_w hdiv_w haxi_w hR
    have hcont_dz : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        deriv (fun ζ ↦ cylRadialComp w p.1.1 p.1.2 ζ) p.2 ^ 2 * p.1.1) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦
          deriv (fun ζ ↦ cylRadialComp w p.1.1 p.1.2 ζ) p.2 ^ 2 * p.1.1) =
          fun p ↦ (vecPartialDeriv 2 w (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 2 w (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) ^ 2 *
              p.1.1 := by
        funext p; rw [deriv_cylRadialComp_z_eqF hw]
      rw [heq]
      have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
      exact ((((continuous_vecPartialDerivF hw 2 0).comp continuous_cylPoint3F).mul
        (Real.continuous_cos.comp hth)).add
        (((continuous_vecPartialDerivF hw 2 1).comp continuous_cylPoint3F).mul
          (Real.continuous_sin.comp hth))).pow 2 |>.mul (continuous_fst.comp continuous_fst)
    have hmono := tripleIntegral_monoF (R - 1) R 0 (2 * Real.pi) 0 1
      (by linarith) (by positivity) zero_le_one
      (fun p ↦ deriv (fun ζ ↦ cylRadialComp w p.1.1 p.1.2 ζ) p.2 ^ 2 * p.1.1)
      (fun p ↦ gradNormSq3 w (cylPoint p.1.1 p.1.2 p.2) * p.1.1) hcont_dz
      (((continuous_gradNormSq3F hw).comp continuous_cylPoint3F).mul
        (continuous_fst.comp continuous_fst))
      fun r hr θ _ z _ ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith [hr.1])
        rw [deriv_cylRadialComp_z_eqF hw]
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have htrig : (vecPartialDeriv 2 w (cylPoint r θ z) 0 * Real.cos θ +
            vecPartialDeriv 2 w (cylPoint r θ z) 1 * Real.sin θ) ^ 2 ≤
            vecPartialDeriv 2 w (cylPoint r θ z) 0 ^ 2 +
              vecPartialDeriv 2 w (cylPoint r θ z) 1 ^ 2 := by
          nlinarith [sq_nonneg (-vecPartialDeriv 2 w (cylPoint r θ z) 0 * Real.sin θ +
            vecPartialDeriv 2 w (cylPoint r θ z) 1 * Real.cos θ)]
        have hgn : vecPartialDeriv 2 w (cylPoint r θ z) 0 ^ 2 +
            vecPartialDeriv 2 w (cylPoint r θ z) 1 ^ 2 ≤ gradNormSq3 w (cylPoint r θ z) := by
          simp only [gradNormSq3_def, Fin.sum_univ_three]
          nlinarith [sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 0),
            sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 1),
            sq_nonneg (vecPartialDeriv 0 w (cylPoint r θ z) 2),
            sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 0),
            sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 1),
            sq_nonneg (vecPartialDeriv 1 w (cylPoint r θ z) 2),
            sq_nonneg (vecPartialDeriv 2 w (cylPoint r θ z) 2)]
        exact htrig.trans hgn
    exact hp.trans hmono
  refine ⟨?_, ?_⟩
  · rw [energyFluxI2_def, integral_slabAnnulus_mul_radialCompAt
      (fun x ↦ ‖u x‖ ^ 2 + ‖b x‖ ^ 2)
      ((hu.continuous.norm.pow 2).add (hb.continuous.norm.pow 2)) hu hR,
      abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hbnd := abs_tripleIntegral_r_le_sqrt_shell hR (by positivity : 0 ≤ Mu ^ 2 + Mb ^ 2)
      (H := fun p ↦ (‖u (cylPoint p.1.1 p.1.2 p.2)‖ ^ 2 + ‖b (cylPoint p.1.1 p.1.2 p.2)‖ ^ 2) *
        cylRadialComp u p.1.1 p.1.2 p.2)
      (W := fun p ↦ cylRadialComp u p.1.1 p.1.2 p.2 ^ 2)
      ((((hu.continuous.comp continuous_cylPoint3F).norm.pow 2).add
        ((hb.continuous.comp continuous_cylPoint3F).norm.pow 2)).mul (continuous_cylRadialCompF hu))
      ((continuous_cylRadialCompF hu).pow 2)
      (fun _ _ _ _ _ _ ↦ sq_nonneg _)
      fun r _ θ _ z _ ↦ by
        have hnb : 0 ≤ ‖u (cylPoint r θ z)‖ ^ 2 + ‖b (cylPoint r θ z)‖ ^ 2 := by positivity
        have hnb_le : ‖u (cylPoint r θ z)‖ ^ 2 + ‖b (cylPoint r θ z)‖ ^ 2 ≤ Mu ^ 2 + Mb ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu_le _) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (hb_le _) 2)
        rw [abs_mul, abs_of_nonneg hnb, Real.sqrt_sq_eq_abs]
        exact mul_le_mul_of_nonneg_right hnb_le (abs_nonneg _)
    have hrad_sqrt : Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z ^ 2 * r) ≤
        Real.sqrt (annulusDirichletEnergy u b R) :=
      (Real.sqrt_le_sqrt (hrad_le_E hu hper_u (fun x ↦ (hdiv x).1) haxi_u)).trans hsqrt_Eu
    calc (1 / 2 : ℝ) * _
        ≤ (1 / 2 : ℝ) * ((Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
              cylRadialComp u r θ z ^ 2 * r)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ ≤ (1 / 2 : ℝ) * ((Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (annulusDirichletEnergy u b R)) := by gcongr
      _ = (1 / 2 : ℝ) * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * R ^ ((1 : ℝ) / 2) *
            Real.sqrt (annulusDirichletEnergy u b R) := by ring
  · rw [energyFluxI4_def, integral_slabAnnulus_mul_radialCompAt
      (fun x ↦ ⟪u x, b x⟫_ℝ) (hu.continuous.inner hb.continuous) hb hR]
    have hbnd := abs_tripleIntegral_r_le_sqrt_shell hR (by positivity : 0 ≤ Mu * Mb)
      (H := fun p ↦ ⟪u (cylPoint p.1.1 p.1.2 p.2), b (cylPoint p.1.1 p.1.2 p.2)⟫_ℝ *
        cylRadialComp b p.1.1 p.1.2 p.2)
      (W := fun p ↦ cylRadialComp b p.1.1 p.1.2 p.2 ^ 2)
      (((hu.continuous.comp continuous_cylPoint3F).inner
        (hb.continuous.comp continuous_cylPoint3F)).mul (continuous_cylRadialCompF hb))
      ((continuous_cylRadialCompF hb).pow 2)
      (fun _ _ _ _ _ _ ↦ sq_nonneg _)
      fun r _ θ _ z _ ↦ by
        have hub : |⟪u (cylPoint r θ z), b (cylPoint r θ z)⟫_ℝ| ≤ Mu * Mb :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hu_le _) (hb_le _) (norm_nonneg _) hMu_pos.le)
        rw [abs_mul, Real.sqrt_sq_eq_abs]
        exact mul_le_mul_of_nonneg_right hub (abs_nonneg _)
    have hrad_sqrt : Real.sqrt (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, cylRadialComp b r θ z ^ 2 * r) ≤
        Real.sqrt (annulusDirichletEnergy u b R) :=
      (Real.sqrt_le_sqrt (hrad_le_E hb hper_b (fun x ↦ (hdiv x).2) haxi_b)).trans hsqrt_Eb
    exact hbnd.trans (by gcongr)


end EnergyFluxBounds

end Papers.arxiv_2212_05809
