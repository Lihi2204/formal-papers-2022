module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.GeneralizedSmoothness
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Gronwall

/-!
# $(L_0, L_1)$-Smoothness, Gradient Growth, and Exponential Bounds

Hilbert-space formalization of the $(L_0, L_1)$-smoothness condition, its Grönwall-based local
Hessian and gradient norm propagation bounds, scalar exponential Taylor remainder estimates used in
the MSVGD descent step, and the polynomial gradient growth condition with its integrated potential
bound.

## Main declarations

- **$(L_0, L_1)$-smoothness predicate**: `IsL0L1Smooth`, `isL0L1Smooth_def`, `isL0L1Smooth_iff`,
  `IsL0L1Smooth.nonneg_L0`, `IsL0L1Smooth.nonneg_L1`, `IsL0L1Smooth.contDiff`,
  `IsL0L1Smooth.norm_fderiv_gradient_le`, `IsL0L1Smooth.isGeneralizedSmooth`.
- **Local smoothness & gradient growth**: `IsL0L1Smooth.localSmoothness_le_mul_exp`,
  `IsL0L1Smooth.norm_fderiv_gradient_le_mul_exp`, `IsL0L1Smooth.norm_gradient_le_of_dist_le`.
- **Scalar exponential remainder bounds**:
  `exp_sub_sub_one_le_half_exp_one_sub_one_mul_sq`, `integral_sub_mul_exp_le`.
- **Polynomial gradient growth & potential bound**: `HasPolyGradGrowth`, `hasPolyGradGrowth_def`,
  `hasPolyGradGrowth_iff`, `HasPolyGradGrowth.one_le_p`, `HasPolyGradGrowth.differentiable`,
  `HasPolyGradGrowth.norm_gradient_le`, `HasPolyGradGrowth.nonneg_const`,
  `HasPolyGradGrowth.abs_sub_le`, `HasPolyGradGrowth.apply_le`.
- **Paper examples & Hilbert-space witnesses**: `isL0L1Smooth_abs_rpow_two_add`,
  `isL0L1Smooth_half_norm_sq`, `hasPolyGradGrowth_half_norm_sq`, `isL0L1Smooth_norm_pow_four`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.09709v1`):
- `\label{Al-l0l1}`, `\label{eq:n089hfd980f}`: `IsL0L1Smooth`.
- `\label{lem:grad-v}`: `IsL0L1Smooth.norm_gradient_le_of_dist_le`.
- `\label{eq:bound-Hess-phi}`: `IsL0L1Smooth.localSmoothness_le_mul_exp`,
  `IsL0L1Smooth.norm_fderiv_gradient_le_mul_exp`.
- Exponential remainder step in proof of `\label{propl-descent-lemma}`:
  `exp_sub_sub_one_le_half_exp_one_sub_one_mul_sq`, `integral_sub_mul_exp_le`.
- `\label{poly-assumption}`, `\label{eq:aaa}`: `HasPolyGradGrowth`,
  `HasPolyGradGrowth.abs_sub_le`, `HasPolyGradGrowth.apply_le`.
- Paper examples: `isL0L1Smooth_abs_rpow_two_add` ($g(x) = |x|^{2+\delta}$),
  `isL0L1Smooth_half_norm_sq`, `hasPolyGradGrowth_half_norm_sq`, `isL0L1Smooth_norm_pow_four`.

## Implementation notes

- `\label{lem:grad-v}` divides by $L_1$, tacitly assuming $L_1 > 0$; here
  `IsL0L1Smooth.norm_gradient_le_of_dist_le` guards `0 < L₁`, while the combined local smoothness
  and Hessian growth bounds `IsL0L1Smooth.localSmoothness_le_mul_exp` and
  `IsL0L1Smooth.norm_fderiv_gradient_le_mul_exp` hold uniformly for all `0 ≤ L₁` (including
  `L₁ = 0`).
- In the proof of `\label{propl-descent-lemma}`, the displayed bound on
  $\int_0^\gamma (\gamma - t) e^{t c}\,dt$ divides by $c^2$ for $c > 0$; here
  `integral_sub_mul_exp_le` holds in division-free form for all `0 ≤ c` (including `c = 0`).
- In `\label{poly-assumption}`, nonnegativity `0 ≤ C_p` follows automatically by evaluating at
  `x = 0` (`HasPolyGradGrowth.nonneg_const`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09709

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### $(L_0, L_1)$-Smoothness and Local Gradient Growth -/

section L0L1Smoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A `C²` function `V : H → ℝ` on a real Hilbert space `H` is *`(L₀, L₁)`-smooth* if `0 ≤ L₀`,
`0 ≤ L₁`, and the operator norm of its Hessian satisfies
`‖fderiv ℝ (gradient V) x‖ ≤ L₀ + L₁ * ‖gradient V x‖` for every `x : H`. -/
def IsL0L1Smooth (L₀ L₁ : ℝ) (V : H → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Optimization.IsGeneralizedSmooth (fun g ↦ L₀ + L₁ * g) V

/-- Definitional unfolding of `IsL0L1Smooth`. -/
theorem isL0L1Smooth_def (L₀ L₁ : ℝ) (V : H → ℝ) :
    IsL0L1Smooth L₀ L₁ V =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Optimization.IsGeneralizedSmooth (fun g ↦ L₀ + L₁ * g) V) := by rfl

@[simp, grind =]
theorem isL0L1Smooth_iff (L₀ L₁ : ℝ) (V : H → ℝ) :
    IsL0L1Smooth L₀ L₁ V ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Optimization.IsGeneralizedSmooth (fun g ↦ L₀ + L₁ * g) V := by rfl

namespace IsL0L1Smooth

variable {L₀ L₁ : ℝ} {V : H → ℝ}

/-- Nonnegativity of the constant smoothness parameter `L₀`. -/
theorem nonneg_L0 (h : IsL0L1Smooth L₀ L₁ V) : 0 ≤ L₀ := h.1

/-- Nonnegativity of the linear smoothness parameter `L₁`. -/
theorem nonneg_L1 (h : IsL0L1Smooth L₀ L₁ V) : 0 ≤ L₁ := h.2.1

/-- Underlying generalized smoothness predicate with affine modulus `g ↦ L₀ + L₁ * g`. -/
theorem isGeneralizedSmooth (h : IsL0L1Smooth L₀ L₁ V) :
    Optimization.IsGeneralizedSmooth (fun g ↦ L₀ + L₁ * g) V := h.2.2

/-- Any `(L₀, L₁)`-smooth function is `C²`. -/
theorem contDiff (h : IsL0L1Smooth L₀ L₁ V) : ContDiff ℝ 2 V := h.isGeneralizedSmooth.contDiff

/-- Pointwise operator-norm Hessian bound `‖fderiv ℝ (gradient V) x‖ ≤ L₀ + L₁ * ‖gradient V x‖`. -/
theorem norm_fderiv_gradient_le (h : IsL0L1Smooth L₀ L₁ V) (x : H) :
    ‖fderiv ℝ (gradient V) x‖ ≤ L₀ + L₁ * ‖gradient V x‖ :=
  h.isGeneralizedSmooth.norm_fderiv_gradient_le x

/-- Local smoothness propagation bound under `(L₀, L₁)`-smoothness: for any `Δ : ℝ` and
`x, x' : H` with `‖x' - x‖ ≤ Δ`,
`L₀ + L₁ * ‖gradient V x'‖ ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁)`.
Holds uniformly for all `0 ≤ L₁`, including `L₁ = 0`. -/
theorem localSmoothness_le_mul_exp (h : IsL0L1Smooth L₀ L₁ V) {Δ : ℝ}
    {x x' : H} (hdist : ‖x' - x‖ ≤ Δ) :
    L₀ + L₁ * ‖gradient V x'‖ ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) := by
  have hC1 : ContDiff ℝ 1 (gradient V) := h.contDiff.gradient_right (m := 1) (by norm_num)
  let γ : ℝ → H := fun t ↦ x + t • (x' - x)
  let g : ℝ → H := fun t ↦ gradient V (γ t)
  let φ : ℝ → ℝ := fun t ↦ L₀ + L₁ * ‖g t‖
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x' - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (x' - x)) ((1 : ℝ) • (x' - x)) t :=
      (hasDerivAt_id t).smul_const (x' - x)
    rw [one_smul] at h1
    exact h1.const_add x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (fderiv ℝ (gradient V) (γ t) (x' - x)) t := fun t ↦
    ((hC1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
  have hdg_cont : Continuous (fun t : ℝ ↦ fderiv ℝ (gradient V) (γ t) (x' - x)) := by
    have hγ_cont : Continuous γ := by fun_prop
    exact ((hC1.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    have hg_cont : Continuous g := hC1.continuous.comp (by fun_prop)
    exact (continuous_const.add (continuous_const.mul hg_cont.norm)).continuousOn
  have hint : ∀ t ∈ Icc (0 : ℝ) 1,
      φ t ≤ φ 0 + (L₁ * ‖x' - x‖) * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    have hftc : g t - g 0 = ∫ s in (0 : ℝ)..t, fderiv ℝ (gradient V) (γ s) (x' - x) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
        (hdg_cont.intervalIntegrable 0 t)).symm
    have hnorm_sub : ‖g t - g 0‖ ≤ ‖x' - x‖ * ∫ s in (0 : ℝ)..t, φ s := by
      rw [hftc]
      calc ‖∫ s in (0 : ℝ)..t, fderiv ℝ (gradient V) (γ s) (x' - x)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (gradient V) (γ s) (x' - x)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, ‖x' - x‖ * φ s := by
            refine intervalIntegral.integral_mono_on ht.1
              (hdg_cont.norm.intervalIntegrable 0 t)
              ((hφ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
                |>.const_mul ‖x' - x‖)
              fun s _ ↦ ?_
            calc ‖fderiv ℝ (gradient V) (γ s) (x' - x)‖
                ≤ ‖fderiv ℝ (gradient V) (γ s)‖ * ‖x' - x‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ φ s * ‖x' - x‖ :=
                  mul_le_mul_of_nonneg_right (h.norm_fderiv_gradient_le (γ s)) (norm_nonneg _)
              _ = ‖x' - x‖ * φ s := mul_comm _ _
        _ = ‖x' - x‖ * ∫ s in (0 : ℝ)..t, φ s := intervalIntegral.integral_const_mul _ _
    have htri : ‖g t‖ - ‖g 0‖ ≤ ‖g t - g 0‖ := norm_sub_norm_le (g t) (g 0)
    have hmul : L₁ * (‖g t‖ - ‖g 0‖) ≤ L₁ * (‖x' - x‖ * ∫ s in (0 : ℝ)..t, φ s) :=
      mul_le_mul_of_nonneg_left (htri.trans hnorm_sub) h.nonneg_L1
    change L₀ + L₁ * ‖g t‖ ≤ L₀ + L₁ * ‖g 0‖ + L₁ * ‖x' - x‖ * ∫ s in (0 : ℝ)..t, φ s
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
    (mul_nonneg h.nonneg_L1 (norm_nonneg _)) hint 1 (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x' := by simp [γ]
  have hφ0_nonneg : 0 ≤ L₀ + L₁ * ‖gradient V x‖ :=
    add_nonneg h.nonneg_L0 (mul_nonneg h.nonneg_L1 (norm_nonneg _))
  have hexp_le : Real.exp (L₁ * ‖x' - x‖ * (1 - 0)) ≤ Real.exp (Δ * L₁) :=
    Real.exp_le_exp.mpr (by nlinarith [h.nonneg_L1, hdist])
  calc L₀ + L₁ * ‖gradient V x'‖
      = φ 1 := by simp [φ, g, hγ1]
    _ ≤ φ 0 * Real.exp (L₁ * ‖x' - x‖ * (1 - 0)) := hgron
    _ = (L₀ + L₁ * ‖gradient V x‖) * Real.exp (L₁ * ‖x' - x‖ * (1 - 0)) := by simp [φ, g, hγ0]
    _ ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) :=
        mul_le_mul_of_nonneg_left hexp_le hφ0_nonneg

/-- Local Hessian operator-norm bound under `(L₀, L₁)`-smoothness: for any `Δ : ℝ` and
`x, x' : H` with `‖x' - x‖ ≤ Δ`,
`‖fderiv ℝ (gradient V) x'‖ ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁)`. -/
theorem norm_fderiv_gradient_le_mul_exp (h : IsL0L1Smooth L₀ L₁ V) {Δ : ℝ}
    {x x' : H} (hdist : ‖x' - x‖ ≤ Δ) :
    ‖fderiv ℝ (gradient V) x'‖ ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) :=
  (h.norm_fderiv_gradient_le x').trans (h.localSmoothness_le_mul_exp hdist)

/-- Local gradient norm propagation bound under `(L₀, L₁)`-smoothness: if `0 < L₁` and
`‖x' - x‖ ≤ Δ`, then
`‖gradient V x'‖ ≤ (L₀ / L₁) * (Real.exp (Δ * L₁) - 1) + ‖gradient V x‖ * Real.exp (Δ * L₁)`. -/
theorem norm_gradient_le_of_dist_le (h : IsL0L1Smooth L₀ L₁ V) (hL₁ : 0 < L₁) {Δ : ℝ}
    {x x' : H} (hdist : ‖x' - x‖ ≤ Δ) :
    ‖gradient V x'‖ ≤
      (L₀ / L₁) * (Real.exp (Δ * L₁) - 1) + ‖gradient V x‖ * Real.exp (Δ * L₁) := by
  have hloc := h.localSmoothness_le_mul_exp hdist
  have hmul : L₁ * ‖gradient V x'‖ ≤
      L₁ * ((L₀ / L₁) * (Real.exp (Δ * L₁) - 1) + ‖gradient V x‖ * Real.exp (Δ * L₁)) := by
    have hrewrite :
        L₁ * ((L₀ / L₁) * (Real.exp (Δ * L₁) - 1) + ‖gradient V x‖ * Real.exp (Δ * L₁)) =
          (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) - L₀ := by
      field_simp [hL₁.ne']
      ring
    linarith
  exact le_of_mul_le_mul_left hmul hL₁

end IsL0L1Smooth

end L0L1Smoothness

/-! ### Scalar Exponential Taylor Remainder Bounds -/

section ExpRemainderBounds

/-- Scalar quadratic remainder bound for the exponential on `[0, 1]`:
`Real.exp t - t - 1 ≤ (Real.exp 1 - 1) * t ^ 2 / 2` for every `t ∈ [0, 1]`. -/
theorem exp_sub_sub_one_le_half_exp_one_sub_one_mul_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp t - t - 1 ≤ (Real.exp 1 - 1) * t ^ 2 / 2 := by
  -- Show `h(t) = (e - 1) t² / 2 - (e^t - t - 1)` is nonnegative on `[0, 1]` via its derivative
  -- `h'(t) = (e - 1) t - (e^t - 1)`. Since `exp` is convex, `e^t - 1 ≤ (e - 1) t` on `[0, 1]`.
  let h : ℝ → ℝ := fun s ↦ (Real.exp 1 - 1) * s ^ 2 / 2 - (Real.exp s - s - 1)
  have hderiv : ∀ s : ℝ, HasDerivAt h ((Real.exp 1 - 1) * s - (Real.exp s - 1)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.exp 1 - 1) * u ^ 2 / 2) ((Real.exp 1 - 1) * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (Real.exp 1 - 1)).div_const (2 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp u - u - 1) (Real.exp s - 1) s := by
      simpa using ((Real.hasDerivAt_exp s).sub (hasDerivAt_id s)).sub_const (1 : ℝ)
    exact h1.sub h2
  have hmono : MonotoneOn h (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hderiv s).deriv]
    rw [interior_Icc] at hs
    have hconv : Real.exp s ≤ (1 - s) * Real.exp 0 + s * Real.exp 1 := by
      have hsec := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
        (by linarith [hs.2] : 0 ≤ 1 - s) hs.1.le (by ring : (1 - s) + s = 1)
      simpa [smul_eq_mul] using hsec
    rw [Real.exp_zero] at hconv
    linarith
  have h0 : h 0 ≤ h t := hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hzero : h 0 = 0 := by simp [h]
  rw [hzero] at h0
  dsimp only [h] at h0
  linarith

/-- Integral bound for `(γ - t) * Real.exp (t * c)` over `[0, γ]` whenever `0 ≤ γ`, `0 ≤ c`, and
`γ * c ≤ 1`: `∫ t in 0..γ, (γ - t) * Real.exp (t * c) ≤ (Real.exp 1 - 1) / 2 * γ ^ 2`.
Holds uniformly for `c = 0` as well as `c > 0`. -/
theorem integral_sub_mul_exp_le {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hγc : γ * c ≤ 1) :
    ∫ t in (0 : ℝ)..γ, (γ - t) * Real.exp (t * c) ≤ (Real.exp 1 - 1) / 2 * γ ^ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hprim : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ γ * s - s ^ 2 / 2) (γ - t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
        simpa using (hasDerivAt_id t).const_mul γ
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
        ring
      exact h1.sub h2
    have heval : ∫ t in (0 : ℝ)..γ, (γ - t) * Real.exp (t * 0) = γ ^ 2 / 2 := by
      simp only [mul_zero, Real.exp_zero, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 γ)]
      ring
    rw [heval]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith
  · -- Antiderivative of `t ↦ (γ - t) * exp (t * c)` is
    -- `F(t) = ((γ - t) / c + 1 / c²) * exp (t * c)`.
    let F : ℝ → ℝ := fun t ↦ ((γ - t) / c + 1 / c ^ 2) * Real.exp (t * c)
    have hF : ∀ t : ℝ, HasDerivAt F ((γ - t) * Real.exp (t * c)) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (γ - s) / c + 1 / c ^ 2) (-1 / c) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ γ - s) (-1) t := (hasDerivAt_id t).const_sub γ
        simpa using (h1.div_const c).add_const (1 / c ^ 2)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * c)) (Real.exp (t * c) * c) t := by
        have htc : HasDerivAt (fun s : ℝ ↦ s * c) c t := by
          simpa using (hasDerivAt_id t).mul_const c
        exact htc.exp
      convert hlin.mul hexp using 1
      field_simp [hc_pos.ne']
      ring
    have hcont : Continuous (fun t : ℝ ↦ (γ - t) * Real.exp (t * c)) := by fun_prop
    have heval : ∫ t in (0 : ℝ)..γ, (γ - t) * Real.exp (t * c) =
        (Real.exp (γ * c) - γ * c - 1) / c ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
        (hcont.intervalIntegrable 0 γ)]
      simp only [F, sub_self, zero_div, zero_add, sub_zero, zero_mul, Real.exp_zero, mul_one]
      field_simp [hc_pos.ne']
      ring
    rw [heval]
    have hrem := exp_sub_sub_one_le_half_exp_one_sub_one_mul_sq
      ⟨mul_nonneg hγ hc_pos.le, hγc⟩
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    calc (Real.exp (γ * c) - γ * c - 1) / c ^ 2
        ≤ ((Real.exp 1 - 1) * (γ * c) ^ 2 / 2) / c ^ 2 :=
          div_le_div_of_nonneg_right hrem hc2_pos.le
      _ = (Real.exp 1 - 1) / 2 * γ ^ 2 := by
          field_simp [hc_pos.ne']

end ExpRemainderBounds

/-! ### Polynomial Gradient Growth and Integrated Potential Bound -/

section PolyGradGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A differentiable function `V : H → ℝ` on a real Hilbert space `H` has *polynomial gradient
growth* of degree `p ≥ 1` and constant `C_p` if `‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)` for every
`x : H`. -/
def HasPolyGradGrowth (p C_p : ℝ) (V : H → ℝ) : Prop :=
  1 ≤ p ∧ Differentiable ℝ V ∧ ∀ x : H, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)

/-- Definitional unfolding of `HasPolyGradGrowth`. -/
theorem hasPolyGradGrowth_def (p C_p : ℝ) (V : H → ℝ) :
    HasPolyGradGrowth p C_p V =
      (1 ≤ p ∧ Differentiable ℝ V ∧ ∀ x : H, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)) := by rfl

@[simp, grind =]
theorem hasPolyGradGrowth_iff (p C_p : ℝ) (V : H → ℝ) :
    HasPolyGradGrowth p C_p V ↔
      1 ≤ p ∧ Differentiable ℝ V ∧ ∀ x : H, ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1) := by rfl

namespace HasPolyGradGrowth

variable {p C_p : ℝ} {V : H → ℝ}

/-- Lower bound `1 ≤ p` on the polynomial growth exponent. -/
theorem one_le_p (h : HasPolyGradGrowth p C_p V) : 1 ≤ p := h.1

/-- Differentiability of `V`. -/
theorem differentiable (h : HasPolyGradGrowth p C_p V) : Differentiable ℝ V := h.2.1

/-- Pointwise polynomial gradient norm bound `‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1)`. -/
theorem norm_gradient_le (h : HasPolyGradGrowth p C_p V) (x : H) :
    ‖gradient V x‖ ≤ C_p * (‖x‖ ^ p + 1) := h.2.2 x

/-- Evaluating the polynomial gradient bound at `0` shows `0 ≤ C_p`. -/
theorem nonneg_const (h : HasPolyGradGrowth p C_p V) : 0 ≤ C_p := by
  have h0 := h.norm_gradient_le 0
  have hp : p ≠ 0 := by linarith [h.one_le_p]
  rw [norm_zero, Real.zero_rpow hp, zero_add, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Integrated potential bound along the ray from `0` to `x`: under `HasPolyGradGrowth p C_p V`,
`|V x - V 0| ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖)`. Requires no continuity of `gradient V`. -/
theorem abs_sub_le (h : HasPolyGradGrowth p C_p V) (x : H) :
    |V x - V 0| ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) := by
  have hp_pos : 0 < p := by linarith [h.one_le_p]
  have hp1_pos : 0 < p + 1 := by linarith
  let B : ℝ → ℝ := fun t ↦ C_p * (t ^ (p + 1) * ‖x‖ ^ (p + 1) / (p + 1) + t * ‖x‖)
  have hV_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ V (s • x)) ⟪gradient V (t • x), x⟫_ℝ t :=
    fun t ↦ by
      have hgrad : HasFDerivAt V (InnerProductSpace.toDual ℝ H (gradient V (t • x))) (t • x) :=
        (h.differentiable (t • x)).hasGradientAt.hasFDerivAt
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact hgrad.comp_hasDerivAt t hsmul
  have hB_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt B (C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖)) t := fun t ht ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (p + 1)) ((p + 1) * t ^ p) t := by
      have := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ht.1.ne')
      simpa only [add_sub_cancel_right] using this
    have hterm1 : HasDerivAt (fun s : ℝ ↦ s ^ (p + 1) * ‖x‖ ^ (p + 1) / (p + 1))
        (t ^ p * ‖x‖ ^ (p + 1)) t := by
      convert (hpow.mul_const (‖x‖ ^ (p + 1))).div_const (p + 1) using 1
      field_simp [hp1_pos.ne']
    have hterm2 : HasDerivAt (fun s : ℝ ↦ s * ‖x‖) ‖x‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖x‖
    exact (hterm1.add hterm2).const_mul C_p
  have hB_cont : ContinuousOn B (Icc (0 : ℝ) 1) := by
    have hrpow : Continuous (fun s : ℝ ↦ s ^ (p + 1)) := Real.continuous_rpow_const hp1_pos.le
    exact (continuous_const.mul
      (((hrpow.mul continuous_const).div_const (p + 1)).add
        (continuous_id.mul continuous_const))).continuousOn
  have hV_cont : ContinuousOn (fun s : ℝ ↦ V (s • x)) (Icc (0 : ℝ) 1) :=
    (h.differentiable.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |⟪gradient V (t • x), x⟫_ℝ| ≤ C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) := fun t ht ↦ by
    have hcs : |⟪gradient V (t • x), x⟫_ℝ| ≤ ‖gradient V (t • x)‖ * ‖x‖ :=
      abs_real_inner_le_norm _ _
    have hg := h.norm_gradient_le (t • x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
      Real.mul_rpow ht.1.le (norm_nonneg x)] at hg
    have hx_rpow : ‖x‖ ^ p * ‖x‖ = ‖x‖ ^ (p + 1) := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
      · rw [← hx0, Real.zero_rpow hp_pos.ne', zero_mul, Real.zero_rpow hp1_pos.ne']
      · rw [Real.rpow_add hx_pos, Real.rpow_one]
    calc |⟪gradient V (t • x), x⟫_ℝ|
        ≤ ‖gradient V (t • x)‖ * ‖x‖ := hcs
      _ ≤ C_p * (t ^ p * ‖x‖ ^ p + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
      _ = C_p * (t ^ p * (‖x‖ ^ p * ‖x‖) + ‖x‖) := by ring
      _ = C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) := by rw [hx_rpow]
  have hB0 : B 0 = 0 := by
    simp [B, Real.zero_rpow hp1_pos.ne']
  have hB1 : B 1 = C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) := by
    simp [B]
  have hupper : V x - V 0 ≤ B 1 := by
    have hanti : AntitoneOn (fun t ↦ V (t • x) - B t) (Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (hV_cont.sub hB_cont)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact ((hV_deriv t).sub (hB_deriv t ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hdt : deriv (fun s : ℝ ↦ V (s • x) - B s) t =
          ⟪gradient V (t • x), x⟫_ℝ - C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) :=
        ((hV_deriv t).sub (hB_deriv t ht)).deriv
      rw [hdt]
      linarith [(abs_le.mp (hbound t ht)).2]
    have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [zero_smul, one_smul, hB0, sub_zero] at hle
    linarith
  have hlower : -B 1 ≤ V x - V 0 := by
    have hmono : MonotoneOn (fun t ↦ V (t • x) + B t) (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (hV_cont.add hB_cont)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact ((hV_deriv t).add (hB_deriv t ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hdt : deriv (fun s : ℝ ↦ V (s • x) + B s) t =
          ⟪gradient V (t • x), x⟫_ℝ + C_p * (t ^ p * ‖x‖ ^ (p + 1) + ‖x‖) :=
        ((hV_deriv t).add (hB_deriv t ht)).deriv
      rw [hdt]
      linarith [(abs_le.mp (hbound t ht)).1]
    have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [zero_smul, one_smul, hB0, add_zero] at hle
    linarith
  rw [← hB1]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Pointwise upper bound on the potential under polynomial gradient growth:
`V x ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) + V 0`. -/
theorem apply_le (h : HasPolyGradGrowth p C_p V) (x : H) :
    V x ≤ C_p * (‖x‖ ^ (p + 1) / (p + 1) + ‖x‖) + V 0 := by
  linarith [(abs_le.mp (h.abs_sub_le x)).2]

end HasPolyGradGrowth

end PolyGradGrowth

/-! ### Paper Examples and Hilbert-Space Witnesses -/

section Witnesses

private lemma hasDerivAt_abs_rpow_two_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (2 + δ)) ((2 + δ) * x * |x| ^ δ) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun t : ℝ ↦ |t| ^ (2 + δ)) =ᶠ[𝓝 x] fun t : ℝ ↦ (-t) ^ (2 + δ) :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun t (ht : t < 0) ↦ by
        simp only [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (2 + δ)) ((2 + δ) * (-x) ^ (2 + δ - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (p := 2 + δ) (Or.inl (neg_pos.mpr hx).ne')
    have hcomp := (hpow.comp x hneg).congr_of_eventuallyEq heq
    convert hcomp using 1
    have h1 : (-x) ^ (2 + δ - 1) = (-x) * (-x) ^ δ := by
      rw [show 2 + δ - 1 = 1 + δ by ring, Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]
    rw [abs_of_neg hx, h1]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (2 + δ) - |0| ^ (2 + δ))) =
        fun t : ℝ ↦ t⁻¹ * |t| ^ (2 + δ) := by
      ext t
      simp [Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0)]
    rw [hslope, mul_zero, zero_mul]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (1 + δ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hpos : 0 < |t| := abs_pos.mpr ht
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        show (2 : ℝ) + δ = 1 + (1 + δ) by ring, Real.rpow_add hpos, Real.rpow_one,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ (1 + δ)) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + δ)).comp continuous_abs
      have h0 : (|0| : ℝ) ^ (1 + δ) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [h0] at hlim
  · have heq : (fun t : ℝ ↦ |t| ^ (2 + δ)) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (2 + δ) :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun t (ht : 0 < t) ↦ by
        simp only [abs_of_pos ht]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 + δ)) ((2 + δ) * x ^ (2 + δ - 1)) x :=
      Real.hasDerivAt_rpow_const (p := 2 + δ) (Or.inl hx.ne')
    have hcomp := hpow.congr_of_eventuallyEq heq
    convert hcomp using 1
    have h1 : x ^ (2 + δ - 1) = x * x ^ δ := by
      rw [show 2 + δ - 1 = 1 + δ by ring, Real.rpow_add hx, Real.rpow_one]
    rw [abs_of_pos hx, h1]
    ring

private lemma hasDerivAt_mul_abs_rpow {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t| ^ δ) ((1 + δ) * |x| ^ δ) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun t : ℝ ↦ t * |t| ^ δ) =ᶠ[𝓝 x] fun t : ℝ ↦ -((-t) ^ (1 + δ)) :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun t (ht : t < 0) ↦ by
        have hpos : 0 < -t := neg_pos.mpr ht
        dsimp only
        rw [abs_of_neg ht, Real.rpow_add hpos, Real.rpow_one]
        ring
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (1 + δ)) ((1 + δ) * (-x) ^ (1 + δ - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (p := 1 + δ) (Or.inl (neg_pos.mpr hx).ne')
    have hcomp := (hpow.comp x hneg).neg.congr_of_eventuallyEq heq
    convert hcomp using 1
    rw [abs_of_neg hx, show 1 + δ - 1 = δ by ring]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : (|0| : ℝ) ^ δ = 0 := by rw [abs_zero, Real.zero_rpow hδ.ne']
    have hslope : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((0 + t) * |0 + t| ^ δ - 0 * |0| ^ δ) = |t| ^ δ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
      field_simp [ht]
    rw [tendsto_congr' hslope, h0, mul_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ δ) :=
      (Real.continuous_rpow_const hδ.le).comp continuous_abs
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [h0] at hlim
  · have heq : (fun t : ℝ ↦ t * |t| ^ δ) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (1 + δ) :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [abs_of_pos ht, Real.rpow_add ht, Real.rpow_one]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 + δ)) ((1 + δ) * x ^ (1 + δ - 1)) x :=
      Real.hasDerivAt_rpow_const (p := 1 + δ) (Or.inl hx.ne')
    have hcomp := hpow.congr_of_eventuallyEq heq
    convert hcomp using 1
    rw [abs_of_pos hx, show 1 + δ - 1 = δ by ring]

/-- Paper example: for every `δ > 0`, `x ↦ |x| ^ (2 + δ)` on `ℝ` satisfies
`IsL0L1Smooth ((2 + δ) * (1 + δ) ^ (1 + δ)) 1`. -/
theorem isL0L1Smooth_abs_rpow_two_add {δ : ℝ} (hδ : 0 < δ) :
    IsL0L1Smooth ((2 + δ) * (1 + δ) ^ (1 + δ)) 1 (fun x : ℝ ↦ |x| ^ (2 + δ)) := by
  have hL0_nonneg : 0 ≤ (2 + δ) * (1 + δ) ^ (1 + δ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hderiv1 : deriv (fun x : ℝ ↦ |x| ^ (2 + δ)) = fun x : ℝ ↦ (2 + δ) * (x * |x| ^ δ) := by
    ext x
    rw [(hasDerivAt_abs_rpow_two_add hδ x).deriv]
    ring
  have hgrad : gradient (fun x : ℝ ↦ |x| ^ (2 + δ)) = fun x : ℝ ↦ (2 + δ) * (x * |x| ^ δ) := by
    ext x
    rw [gradient_eq_deriv', hderiv1]
  have hderiv2 : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (2 + δ) * (t * |t| ^ δ)) ((2 + δ) * (1 + δ) * |x| ^ δ) x :=
    fun x ↦ by
      convert (hasDerivAt_mul_abs_rpow hδ x).const_mul (2 + δ) using 1
      ring
  have hcont_d2 : Continuous (fun x : ℝ ↦ (2 + δ) * (1 + δ) * |x| ^ δ) :=
    continuous_const.mul ((Real.continuous_rpow_const hδ.le).comp continuous_abs)
  have hC1_d1 : ContDiff ℝ 1 (deriv (fun x : ℝ ↦ |x| ^ (2 + δ))) := by
    rw [hderiv1]
    exact contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hderiv2 x).differentiableAt,
        by
          have : deriv (fun t : ℝ ↦ (2 + δ) * (t * |t| ^ δ)) =
              fun x : ℝ ↦ (2 + δ) * (1 + δ) * |x| ^ δ := funext fun x ↦ (hderiv2 x).deriv
          rwa [this]⟩
  have hC2 : ContDiff ℝ 2 (fun x : ℝ ↦ |x| ^ (2 + δ)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hasDerivAt_abs_rpow_two_add hδ x).differentiableAt, by simp, hC1_d1⟩
  refine ⟨hL0_nonneg, zero_le_one, hC2, fun x ↦ ?_⟩
  dsimp only
  rw [hgrad, (hderiv2 x).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg (abs_nonneg x) δ)),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 + δ), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) δ), one_mul]
  -- Goal: `(2 + δ) * (1 + δ) * |x| ^ δ ≤ (2 + δ) * (1 + δ) ^ (1 + δ) + (2 + δ) * (|x| * |x| ^ δ)`
  rcases le_or_gt |x| (1 + δ) with hx | hx
  · have hrpow_le : |x| ^ δ ≤ (1 + δ) ^ δ := Real.rpow_le_rpow (abs_nonneg x) hx hδ.le
    have hpow_eq : (1 + δ) * (1 + δ) ^ δ = (1 + δ) ^ (1 + δ) := by
      rw [Real.rpow_add (by linarith : (0 : ℝ) < 1 + δ), Real.rpow_one]
    have h1 : (2 + δ) * (1 + δ) * |x| ^ δ ≤ (2 + δ) * (1 + δ) ^ (1 + δ) := by
      calc (2 + δ) * (1 + δ) * |x| ^ δ
          ≤ (2 + δ) * (1 + δ) * (1 + δ) ^ δ :=
            mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by linarith) (by linarith))
        _ = (2 + δ) * ((1 + δ) * (1 + δ) ^ δ) := by ring
        _ = (2 + δ) * (1 + δ) ^ (1 + δ) := by rw [hpow_eq]
    have h2 : 0 ≤ (2 + δ) * (|x| * |x| ^ δ) :=
      mul_nonneg (by linarith) (mul_nonneg (abs_nonneg x) (Real.rpow_nonneg (abs_nonneg x) δ))
    linarith
  · have h1 : (2 + δ) * (1 + δ) * |x| ^ δ ≤ (2 + δ) * (|x| * |x| ^ δ) := by
      have : (1 + δ) * |x| ^ δ ≤ |x| * |x| ^ δ :=
        mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg (abs_nonneg x) δ)
      nlinarith
    linarith

section HilbertWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma half_norm_sq_eq_inner :
    (fun x : H ↦ ‖x‖ ^ 2 / 2) = fun x : H ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
  ext x
  rw [real_inner_self_eq_norm_sq]
  ring

private lemma hasGradientAt_half_norm_sq (x : H) :
    HasGradientAt (fun y : H ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [half_norm_sq_eq_inner]
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, id x) ∘L
        (ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)) =
      InnerProductSpace.toDual ℝ H x := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
    ring
  rw [hclm] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt

private lemma gradient_half_norm_sq : gradient (fun x : H ↦ ‖x‖ ^ 2 / 2) = id :=
  funext fun x ↦ (hasGradientAt_half_norm_sq x).gradient

/-- Hilbert-space witness: `x ↦ ‖x‖ ^ 2 / 2` satisfies `IsL0L1Smooth 1 0` on any real Hilbert
space `H`. -/
theorem isL0L1Smooth_half_norm_sq : IsL0L1Smooth 1 0 (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨zero_le_one, le_refl 0,
    half_norm_sq_eq_inner (H := H) ▸ contDiff_const.mul (contDiff_id.inner ℝ contDiff_id),
    fun x ↦ ?_⟩
  dsimp only
  rw [gradient_half_norm_sq, fderiv_id, zero_mul, add_zero]
  exact ContinuousLinearMap.norm_id_le

/-- Hilbert-space witness: `x ↦ ‖x‖ ^ 2 / 2` satisfies `HasPolyGradGrowth 1 1` on any real Hilbert
space `H`. -/
theorem hasPolyGradGrowth_half_norm_sq : HasPolyGradGrowth 1 1 (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨le_refl 1, fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt, fun x ↦ ?_⟩
  rw [gradient_half_norm_sq, id_eq, Real.rpow_one, one_mul]
  linarith

omit [CompleteSpace H] in
private lemma norm_pow_four_eq_inner :
    (fun x : H ↦ ‖x‖ ^ 4) = fun x : H ↦ ⟪x, x⟫_ℝ ^ 2 := by
  ext x
  rw [real_inner_self_eq_norm_sq]
  ring

private lemma hasFDerivAt_inner_self (x : H) :
    HasFDerivAt (fun y : H ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • InnerProductSpace.toDual ℝ H x) x := by
  have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hclm : fderivInnerCLM ℝ (id x, id x) ∘L
        (ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H) =
      (2 : ℝ) • InnerProductSpace.toDual ℝ H x := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
    ring
  rw [hclm] at h1
  exact h1

private lemma hasGradientAt_norm_pow_four (x : H) :
    HasGradientAt (fun y : H ↦ ‖y‖ ^ 4) ((4 * ‖x‖ ^ 2) • x) x := by
  rw [norm_pow_four_eq_inner]
  have hsq : HasFDerivAt (fun y : H ↦ ⟪y, y⟫_ℝ ^ 2)
      ((((2 : ℕ) : ℝ) * ⟪x, x⟫_ℝ ^ (2 - 1)) • ((2 : ℝ) • InnerProductSpace.toDual ℝ H x)) x :=
    (hasDerivAt_pow 2 ⟪x, x⟫_ℝ).comp_hasFDerivAt (f := fun y : H ↦ ⟪y, y⟫_ℝ) x
      (hasFDerivAt_inner_self x)
  have hclm : (((2 : ℕ) : ℝ) * ⟪x, x⟫_ℝ ^ (2 - 1)) • ((2 : ℝ) • InnerProductSpace.toDual ℝ H x) =
      InnerProductSpace.toDual ℝ H ((4 * ‖x‖ ^ 2) • x) := by
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hclm] at hsq
  simpa [LinearIsometryEquiv.symm_apply_apply] using hsq.hasGradientAt

private lemma gradient_norm_pow_four :
    gradient (fun x : H ↦ ‖x‖ ^ 4) = fun x : H ↦ (4 * ‖x‖ ^ 2) • x :=
  funext fun x ↦ (hasGradientAt_norm_pow_four x).gradient

/-- Non-Lipschitz-gradient Hilbert-space witness: `x ↦ ‖x‖ ^ 4` satisfies `IsL0L1Smooth 12 3` on
any real Hilbert space `H`. -/
theorem isL0L1Smooth_norm_pow_four : IsL0L1Smooth 12 3 (fun x : H ↦ ‖x‖ ^ 4) := by
  have hC2 : ContDiff ℝ 2 (fun x : H ↦ ‖x‖ ^ 4) :=
    norm_pow_four_eq_inner (H := H) ▸ (contDiff_id.inner ℝ contDiff_id).pow 2
  refine ⟨by norm_num, by norm_num, hC2, fun x ↦ ?_⟩
  dsimp only
  have hgrad_eq : (fun y : H ↦ (4 * ‖y‖ ^ 2) • y) = fun y : H ↦ (4 * ⟪y, y⟫_ℝ) • y := by
    ext y
    rw [real_inner_self_eq_norm_sq]
  have h4inner : HasFDerivAt (fun y : H ↦ 4 * ⟪y, y⟫_ℝ)
      ((8 : ℝ) • InnerProductSpace.toDual ℝ H x) x := by
    have h1 := (hasFDerivAt_inner_self x).const_mul (4 : ℝ)
    have hclm : (4 : ℝ) • ((2 : ℝ) • InnerProductSpace.toDual ℝ H x) =
        (8 : ℝ) • InnerProductSpace.toDual ℝ H x := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [hclm] at h1
    exact h1
  have hfderiv_grad : HasFDerivAt (gradient (fun y : H ↦ ‖y‖ ^ 4))
      ((4 * ⟪x, x⟫_ℝ) • ContinuousLinearMap.id ℝ H +
        ((8 : ℝ) • InnerProductSpace.toDual ℝ H x).smulRight x) x := by
    rw [gradient_norm_pow_four, hgrad_eq]
    exact h4inner.smul (hasFDerivAt_id x)
  rw [hfderiv_grad.fderiv]
  have hnorm_hess : ‖(4 * ⟪x, x⟫_ℝ) • ContinuousLinearMap.id ℝ H +
      ((8 : ℝ) • InnerProductSpace.toDual ℝ H x).smulRight x‖ ≤ 12 * ‖x‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    calc ‖(4 * ‖x‖ ^ 2) • v + (8 * ⟪x, v⟫_ℝ) • x‖
        ≤ ‖(4 * ‖x‖ ^ 2) • v‖ + ‖(8 * ⟪x, v⟫_ℝ) • x‖ := norm_add_le _ _
      _ = |4 * ‖x‖ ^ 2| * ‖v‖ + |8 * ⟪x, v⟫_ℝ| * ‖x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (4 * ‖x‖ ^ 2) * ‖v‖ + (8 * (‖x‖ * ‖v‖)) * ‖x‖ := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by norm_num)
      _ = 12 * ‖x‖ ^ 2 * ‖v‖ := by ring
  have hnorm_grad : ‖gradient (fun y : H ↦ ‖y‖ ^ 4) x‖ = 4 * ‖x‖ ^ 3 := by
    rw [gradient_norm_pow_four, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [hnorm_grad]
  have hpoly : 12 * ‖x‖ ^ 2 ≤ 12 + 3 * (4 * ‖x‖ ^ 3) := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · nlinarith [norm_nonneg x, sq_nonneg ‖x‖, pow_nonneg (norm_nonneg x) 3]
    · nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  exact hnorm_hess.trans hpoly

end HilbertWitnesses

end Witnesses

end Papers.arxiv_2206_09709
