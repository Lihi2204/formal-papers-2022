module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_09113.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Slow Dynamics and Regular Layers on Charge-Free Subintervals

First-order $d$-expansions on $\mathscr{Z}_1$, zeroth- and first-order $Q = 0$ limiting slow ODE
systems, the four channel-resistance integrals, and existence and uniqueness of outer regular
layers on $[x_L, x_R]$, $[0, a]$, and $[b, 1]$, following Weishi Liu and Hamid Mofidi
(`arXiv:2203.09113v1`, Section 3).

## Source correspondence

* `arXiv:2203.09113v1`, `main.tex`, Section 3:
  * lines 634–640: `hasDerivAt_f1_on_Z1`, `hasDerivAt_g1_on_Z1`, `hasDerivAt_z1_g1_add_z2_g2_on_Z1`
  * `\eqref{1slow:27}`, `\eqref{1slow:28}`: `IsOuterSlowZeroSol`, `IsOuterSlowFirstSol`
  * `\eqref{1f0}`: `integral_inv_h_mul_outerC10`, `integral_outerC10_div_h`,
    `integral_inv_h_mul_outerC10_sq`, `integral_channelH_sub_div_h_mul_outerC10_sq`,
    `outerSlow_four_integrals_zero_a`
  * , `\eqref{L2:31}`, `\eqref{1sT0}`, `\eqref{1sI0}`: `lemma_lem22_existsUnique`
  * `\eqref{MB1-MNP}`, , `\eqref{MB1-J}`: `M0Val`, `N0Val`, `P0Fun`,
    `lemma_1slow1st_existsUnique`
  * , `\eqref{L5:64}`: `lemma_3zeroth_existsUnique`,
    `lemma_3zeroth_literal_counterexample`
  * `\eqref{MB3-MNP}`, , `\eqref{MB3-J}`: `M2Val`, `N2Val`, `P2Fun`,
    `lemma_3slow1st_existsUnique`.

## Formalization Notes

* In `arXiv:2203.09113v1` (`\eqref{L5:64}`, line 1245), the printed formula for $\phi_0(x)$ on
  $[b, 1]$ includes an extraneous numerator factor $z_1(z_1 - z_2)$, violating
  $\phi_0(1) = \phi_0^r$ whenever $z_1(z_1 - z_2) \neq 1$ and $\phi_0^{b,r} \neq \phi_0^r$
  (`lemma_3zeroth_literal_counterexample`). The sharp formula is proved in
  `lemma_3zeroth_existsUnique`.
-/

public section

namespace Papers.arxiv_2203_09113

open MeasureTheory Set

/-! ### Algebraic $d$-expansions on the electroneutral slow manifold $\mathscr{Z}_1$ -/

private lemma hasDerivAt_lin0 (a b : ℝ) : HasDerivAt (fun d ↦ a + b * d) b 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul b)

/-- Value and derivative at $d = 0$ of $f_1(c_1(d), -z_1 c_1(d)/z_2; d)$ on $\mathscr{Z}_1$. -/
theorem hasDerivAt_f1_on_Z1 {z₁ z₂ lam c₁₀ c₁₁ : ℝ} (hz₂ : z₂ ≠ 0) :
    f1 z₁ z₂ lam c₁₀ (-(z₁ * c₁₀ / z₂)) 0 = z₁ * c₁₀ ∧
      HasDerivAt (fun d ↦ f1 z₁ z₂ lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂)) d)
        (z₁ * c₁₁ + (lam - 1) * z₁ * c₁₀ ^ 2) 0 := by
  refine ⟨by simp, ?_⟩
  have heq : (fun d ↦ f1 z₁ z₂ lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂)) d) =
      fun d ↦ z₁ * (c₁₀ + c₁₁ * d) + (lam - 1) * z₁ * (c₁₀ + c₁₁ * d) ^ 2 * d := by
    ext d; simp only [f1_def]; field_simp [hz₂]; ring
  rw [heq]; have hc := hasDerivAt_lin0 c₁₀ c₁₁
  exact ((hc.const_mul z₁).fun_add (((hc.pow 2).const_mul ((lam - 1) * z₁)).fun_mul
    (hasDerivAt_id' (0 : ℝ)))).congr_deriv (by norm_num)

/-- Value and derivative at $d = 0$ of $g_1(c_1(d), -z_1 c_1(d)/z_2, J_1(d), J_2(d); d)$. -/
theorem hasDerivAt_g1_on_Z1 (z₁ z₂ lam c₁₀ c₁₁ J₁₀ J₁₁ J₂₀ J₂₁ : ℝ) :
    g1 lam c₁₀ (-(z₁ * c₁₀ / z₂)) J₁₀ J₂₀ 0 = J₁₀ ∧
      HasDerivAt (fun d ↦ g1 lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂))
          (J₁₀ + J₁₁ * d) (J₂₀ + J₂₁ * d) d)
        (J₁₁ - c₁₀ * (totalFluxT J₁₀ J₂₀ + weightedFlux lam J₁₀ J₂₀)) 0 := by
  refine ⟨by simp, ?_⟩
  have hc := hasDerivAt_lin0 c₁₀ c₁₁; have hJ1 := hasDerivAt_lin0 J₁₀ J₁₁
  have hJ2 := hasDerivAt_lin0 J₂₀ J₂₁
  have hc2 := ((hc.const_mul z₁).div_const z₂).fun_neg
  have h1 := (((hJ1.const_mul 2).fun_add (hJ2.const_mul (1 + lam))).fun_mul hc).fun_mul
    (hasDerivAt_id' (0 : ℝ))
  have h2 := (((hc.fun_add (hc2.const_mul (lam ^ 2))).fun_mul (hJ1.fun_add hJ2)).fun_mul
    hc).fun_mul ((hasDerivAt_id' (0 : ℝ)).pow 2)
  exact (((hJ1.fun_sub h1).fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun d ↦ by simp only [g1_def, Pi.pow_apply])).congr_deriv
      (by simp only [totalFluxT_apply, weightedFlux_apply]; norm_num; ring)

/-- Value and derivative at $d = 0$ of $z_1 g_1 + z_2 g_2$ on $\mathscr{Z}_1$. -/
theorem hasDerivAt_z1_g1_add_z2_g2_on_Z1 {z₁ z₂ lam c₁₀ c₁₁ J₁₀ J₁₁ J₂₀ J₂₁ : ℝ} (hz₂ : z₂ ≠ 0) :
    z₁ * g1 lam c₁₀ (-(z₁ * c₁₀ / z₂)) J₁₀ J₂₀ 0 +
        z₂ * g2 lam c₁₀ (-(z₁ * c₁₀ / z₂)) J₁₀ J₂₀ 0 = currentI z₁ z₂ J₁₀ J₂₀ ∧
      HasDerivAt (fun d ↦ z₁ * g1 lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂))
            (J₁₀ + J₁₁ * d) (J₂₀ + J₂₁ * d) d +
          z₂ * g2 lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂))
            (J₁₀ + J₁₁ * d) (J₂₀ + J₂₁ * d) d)
        (currentI z₁ z₂ J₁₁ J₂₁ - (1 - lam) * z₁ * c₁₀ * totalFluxT J₁₀ J₂₀) 0 := by
  refine ⟨by simp, ?_⟩
  have heq : (fun d ↦ z₁ * g1 lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂))
        (J₁₀ + J₁₁ * d) (J₂₀ + J₂₁ * d) d +
      z₂ * g2 lam (c₁₀ + c₁₁ * d) (-(z₁ * (c₁₀ + c₁₁ * d) / z₂))
        (J₁₀ + J₁₁ * d) (J₂₀ + J₂₁ * d) d) =
      fun d ↦ (z₁ * (J₁₀ + J₁₁ * d) + z₂ * (J₂₀ + J₂₁ * d)) -
        (1 - lam) * z₁ * (c₁₀ + c₁₁ * d) * ((J₁₀ + J₁₁ * d) + (J₂₀ + J₂₁ * d)) * d := by
    ext d; simp only [g1_def, g2_def]; field_simp [hz₂]; ring
  rw [heq]; have hc := hasDerivAt_lin0 c₁₀ c₁₁
  have hJ1 := hasDerivAt_lin0 J₁₀ J₁₁; have hJ2 := hasDerivAt_lin0 J₂₀ J₂₁
  exact (((hJ1.const_mul z₁).fun_add (hJ2.const_mul z₂)).fun_sub
    (((hc.const_mul ((1 - lam) * z₁)).fun_mul (hJ1.fun_add hJ2)).fun_mul
      (hasDerivAt_id' (0 : ℝ)))).congr_deriv
    (by simp only [currentI_apply, totalFluxT_apply]; ring)

/-! ### Zeroth-order and first-order $Q = 0$ limiting slow ODE systems -/

/-- Solution predicate for the zeroth-order $Q = 0$ limiting slow ODE system on $[x_L, x_R]$. -/
def IsOuterSlowZeroSol (z₁ z₂ : ℝ) (h : ℝ → ℝ) (xL xR : ℝ)
    (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc xL xR,
    HasDerivWithinAt φ₀
      (-currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂) * h (τ x) * c₁₀ x)) (Icc xL xR) x ∧
    HasDerivWithinAt c₁₀ (z₂ * totalFluxT J₁₀ J₂₀ / ((z₁ - z₂) * h (τ x))) (Icc xL xR) x ∧
    HasDerivWithinAt τ 1 (Icc xL xR) x

/-- Definitional characterization of `IsOuterSlowZeroSol`. -/
lemma isOuterSlowZeroSol_iff (z₁ z₂ : ℝ) (h : ℝ → ℝ) (xL xR : ℝ)
    (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (τ : ℝ → ℝ) :
    IsOuterSlowZeroSol z₁ z₂ h xL xR φ₀ c₁₀ J₁₀ J₂₀ τ ↔
      ∀ x ∈ Icc xL xR,
        HasDerivWithinAt φ₀
          (-currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂) * h (τ x) * c₁₀ x)) (Icc xL xR) x ∧
        HasDerivWithinAt c₁₀ (z₂ * totalFluxT J₁₀ J₂₀ / ((z₁ - z₂) * h (τ x))) (Icc xL xR) x ∧
        HasDerivWithinAt τ 1 (Icc xL xR) x := by rfl

/-- Solution predicate for the first-order $Q = 0$ limiting slow ODE system on $[x_L, x_R]$. -/
def IsOuterSlowFirstSol (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR : ℝ)
    (c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc xL xR,
    HasDerivWithinAt φ₁
      (currentI z₁ z₂ J₁₀ J₂₀ * c₁₁ x / (z₁ * (z₁ - z₂) * h (τ x) * (c₁₀ x) ^ 2) +
        ((1 - lam) * z₁ * totalFluxT J₁₀ J₂₀ * c₁₀ x - currentI z₁ z₂ J₁₁ J₂₁) /
          (z₁ * (z₁ - z₂) * h (τ x) * c₁₀ x)) (Icc xL xR) x ∧
    HasDerivWithinAt c₁₁
      ((2 * (lam * z₁ - z₂) * totalFluxT J₁₀ J₂₀ * c₁₀ x + z₂ * totalFluxT J₁₁ J₂₁) /
        ((z₁ - z₂) * h (τ x))) (Icc xL xR) x ∧
    HasDerivWithinAt τ 1 (Icc xL xR) x

/-- Definitional characterization of `IsOuterSlowFirstSol`. -/
lemma isOuterSlowFirstSol_iff (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR : ℝ)
    (c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ) (τ : ℝ → ℝ) :
    IsOuterSlowFirstSol z₁ z₂ lam h xL xR c₁₀ J₁₀ J₂₀ φ₁ c₁₁ J₁₁ J₂₁ τ ↔
      ∀ x ∈ Icc xL xR,
        HasDerivWithinAt φ₁
          (currentI z₁ z₂ J₁₀ J₂₀ * c₁₁ x / (z₁ * (z₁ - z₂) * h (τ x) * (c₁₀ x) ^ 2) +
            ((1 - lam) * z₁ * totalFluxT J₁₀ J₂₀ * c₁₀ x - currentI z₁ z₂ J₁₁ J₂₁) /
              (z₁ * (z₁ - z₂) * h (τ x) * c₁₀ x)) (Icc xL xR) x ∧
        HasDerivWithinAt c₁₁
          ((2 * (lam * z₁ - z₂) * totalFluxT J₁₀ J₂₀ * c₁₀ x + z₂ * totalFluxT J₁₁ J₂₁) /
            ((z₁ - z₂) * h (τ x))) (Icc xL xR) x ∧
        HasDerivWithinAt τ 1 (Icc xL xR) x := by rfl

/-! ### Calculus helpers, `channelH`, `outerC10`, and the four resistance integrals -/

private lemma eq_sub_of_hasDerivWithinAt_eq {f g g' : ℝ → ℝ} {xL xR : ℝ}
    (hf : ∀ x ∈ Icc xL xR, HasDerivWithinAt f (g' x) (Icc xL xR) x)
    (hg : ∀ x ∈ Icc xL xR, HasDerivWithinAt g (g' x) (Icc xL xR) x) :
    ∀ x ∈ Icc xL xR, f x - g x = f xL - g xL :=
  constant_of_has_deriv_right_zero (fun x hx ↦ ((hf x hx).fun_sub (hg x hx)).continuousWithinAt)
    fun x hx ↦ ((show HasDerivWithinAt (fun y ↦ f y - g y) 0 (Icc xL xR) x by
      simpa using (hf x (mem_Icc_of_Ico hx)).fun_sub
        (hg x (mem_Icc_of_Ico hx))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))

private lemma eqOn_id_of_deriv_one {τ : ℝ → ℝ} {xL xR : ℝ}
    (hτ : ∀ x ∈ Icc xL xR, HasDerivWithinAt τ 1 (Icc xL xR) x) (hL : τ xL = xL) :
    EqOn τ id (Icc xL xR) := fun x hx ↦ by
  have hd := eq_sub_of_hasDerivWithinAt_eq hτ (fun y _ ↦ hasDerivWithinAt_id y (Icc xL xR)) x hx
  simp only [id_eq] at hd ⊢; linarith

private lemma solve_fluxes {z₁ z₂ J₁ J₂ T I : ℝ} (hz₁₂ : z₁ ≠ z₂)
    (hT : totalFluxT J₁ J₂ = T) (hI : currentI z₁ z₂ J₁ J₂ = I) :
    J₁ = (I - z₂ * T) / (z₁ - z₂) ∧ J₂ = (z₁ * T - I) / (z₁ - z₂) := by
  have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  simp only [totalFluxT_apply, currentI_apply] at hT hI
  exact ⟨by field_simp [hz12]; linear_combination hI - z₂ * hT,
    by field_simp [hz12]; linear_combination z₁ * hT - hI⟩

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {xL xR x : ℝ}
    (hx : x ∈ Icc xL xR) (hderiv : ∀ y ∈ Icc xL xR, HasDerivWithinAt f (f' y) (Icc xL xR) y)
    (hf' : ContinuousOn f' (Icc xL xR)) : ∫ s in xL..x, f' s = f x - f xL := by
  have hc : ContinuousOn f (Icc xL xR) := fun y hy ↦ (hderiv y hy).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    (hc.mono (Icc_subset_Icc_right hx.2)) (fun y hy ↦ ?_)
    ((hf'.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  have hyIco : y ∈ Ico xL xR := ⟨hy.1.le, hy.2.trans_le hx.2⟩
  exact ((hderiv y (mem_Icc_of_Ico hyIco)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hyIco)).mono Ioi_subset_Ici_self

private lemma inv_h_continuousOn {h : ℝ → ℝ} {xL xR : ℝ}
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y) :
    ContinuousOn (fun s ↦ (h s)⁻¹) (Icc xL xR) := hcont.inv₀ fun y hy ↦ (hpos y hy).ne'

private lemma integral_hasDerivWithinAt_right_Icc {f : ℝ → ℝ} {a x xL xR : ℝ}
    [Fact (x ∈ Icc xL xR)] (hf : IntervalIntegrable f volume a x)
    (hmeas : StronglyMeasurableAtFilter f (nhdsWithin x (Icc xL xR)) volume)
    (hx : ContinuousWithinAt f (Icc xL xR) x) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, f s) (f x) (Icc xL xR) x :=
  intervalIntegral.integral_hasDerivWithinAt_right hf hmeas hx

/-- Zeroth-order concentration profile $c_{10}(x)$ on $[x_L, x_R]$, affine in $H(x)$. -/
noncomputable def outerC10 (h : ℝ → ℝ) (xL xR cL cR x : ℝ) : ℝ :=
  (1 - (channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) * cL +
    ((channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) * cR

/-- Definitional equation for `outerC10`. -/
lemma outerC10_def (h : ℝ → ℝ) (xL xR cL cR x : ℝ) : outerC10 h xL xR cL cR x =
    (1 - (channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) * cL +
      ((channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) * cR := by rfl

/-- Left endpoint value of `outerC10`. -/
@[simp] lemma outerC10_left (h : ℝ → ℝ) (xL xR cL cR : ℝ) :
    outerC10 h xL xR cL cR xL = cL := by simp [outerC10_def]

/-- Right endpoint value of `outerC10` when $H(x_R) - H(x_L) \neq 0$. -/
lemma outerC10_right {h : ℝ → ℝ} {xL xR cL cR : ℝ} (hΔ : channelH h xR - channelH h xL ≠ 0) :
    outerC10 h xL xR cL cR xR = cR := by simp [outerC10_def, div_self hΔ]

section ChannelAndIntegrals
variable {h : ℝ → ℝ} {xL xR cL cR x : ℝ}

/-- On $[x_L, x_R]$, the difference $H(x) - H(x_L)$ equals $\int_{x_L}^x h(s)^{-1}\,ds$. -/
theorem channelH_sub_eq_integral (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hx : x ∈ Icc xL xR) : channelH h x - channelH h xL = ∫ s in xL..x, (h s)⁻¹ := by
  have hint : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume xL x :=
    ((inv_h_continuousOn hcont hpos).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
      hx.1
  simp only [channelH_def]; linarith [intervalIntegral.integral_add_adjacent_intervals hInt0 hint]

/-- Strict positivity of the geometric resistance increment $H(x_R) - H(x_L)$ for $x_L < x_R$. -/
theorem channelH_sub_pos (hLR : xL < xR) (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y) :
    0 < channelH h xR - channelH h xL := by
  rw [channelH_sub_eq_integral hInt0 hcont hpos (right_mem_Icc.mpr hLR.le)]
  exact intervalIntegral.integral_pos hLR (inv_h_continuousOn hcont hpos)
    (fun y hy ↦ inv_nonneg.mpr (hpos y (Ioc_subset_Icc_self hy)).le)
    ⟨xL, left_mem_Icc.mpr hLR.le, inv_pos.mpr (hpos xL (left_mem_Icc.mpr hLR.le))⟩

/-- Within $[x_L, x_R]$, $H$ has derivative $h(x)^{-1}$ at every point $x \in [x_L, x_R]$. -/
theorem hasDerivWithinAt_channelH (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hx : x ∈ Icc xL xR) : HasDerivWithinAt (channelH h) (h x)⁻¹ (Icc xL xR) x := by
  have hinv := inv_h_continuousOn hcont hpos
  have hint : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 x :=
    hInt0.trans ((hinv.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  have hmeas := hinv.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
  exact (@integral_hasDerivWithinAt_right_Icc _ 0 x xL xR ⟨hx⟩ hint hmeas (hinv x hx)).congr
    (fun _ _ ↦ channelH_def h _) (channelH_def h x)

/-- Strict positivity of `outerC10` on $[x_L, x_R]$ when $c_L, c_R > 0$. -/
theorem outerC10_pos (hLR : xL < xR) (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hx : x ∈ Icc xL xR) : 0 < outerC10 h xL xR cL cR x := by
  have hinv := inv_h_continuousOn hcont hpos
  have hΔ := channelH_sub_pos hLR hInt0 hcont hpos
  have h1 : 0 ≤ ∫ s in xL..x, (h s)⁻¹ := intervalIntegral.integral_nonneg hx.1 fun y hy ↦
    inv_nonneg.mpr (hpos y ⟨hy.1, hy.2.trans hx.2⟩).le
  have h2 : 0 ≤ ∫ s in x..xR, (h s)⁻¹ := intervalIntegral.integral_nonneg hx.2 fun y hy ↦
    inv_nonneg.mpr (hpos y ⟨hx.1.trans hy.1, hy.2⟩).le
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) ((hinv.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hinv.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
  have hb1 : 0 ≤ channelH h x - channelH h xL := by
    rwa [channelH_sub_eq_integral hInt0 hcont hpos hx]
  have hb2 : channelH h x - channelH h xL ≤ channelH h xR - channelH h xL := by
    rw [channelH_sub_eq_integral hInt0 hcont hpos hx,
      channelH_sub_eq_integral hInt0 hcont hpos (right_mem_Icc.mpr hLR.le)]; linarith
  have hm1 := mul_le_mul_of_nonneg_left (min_le_left cL cR)
    (sub_nonneg.mpr ((div_le_one hΔ).mpr hb2))
  have hm2 := mul_le_mul_of_nonneg_left (min_le_right cL cR) (div_nonneg hb1 hΔ.le)
  simpa only [outerC10_def] using (lt_min hcL hcR).trans_le (by linarith)

/-- Derivative of `outerC10` within $[x_L, x_R]$. -/
theorem hasDerivWithinAt_outerC10 (cL cR : ℝ)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hΔ : channelH h xR - channelH h xL ≠ 0) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (outerC10 h xL xR cL cR)
      ((cR - cL) / ((channelH h xR - channelH h xL) * h x)) (Icc xL xR) x := by
  have ht := ((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const
    (channelH h xL)).div_const (channelH h xR - channelH h xL)
  have hd := (((hasDerivWithinAt_const x (Icc xL xR) (1 : ℝ)).fun_sub ht).mul_const cL).fun_add
    (ht.mul_const cR)
  exact (hd.congr (fun _ _ ↦ by simp only [outerC10_def]) (by simp only [outerC10_def])).congr_deriv
    (by field_simp [hΔ, (hpos x hx).ne']; ring)

private lemma hasDerivWithinAt_prim1 (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun s ↦ (channelH h xR - channelH h xL) *
        (Real.log cL - Real.log (outerC10 h xL xR cL cR s)) / (cL - cR))
      (h x * outerC10 h xL xR cL cR x)⁻¹ (Icc xL xR) x := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hcpos := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'
  exact ((((hasDerivWithinAt_const x (Icc xL xR) (Real.log cL)).fun_sub
    ((hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx).log hcpos)).const_mul
    (channelH h xR - channelH h xL)).div_const (cL - cR)).congr_deriv
      (by field_simp [hΔ, hcpos, (hpos x hx).ne', sub_ne_zero.mpr hne]; ring)

private lemma hasDerivWithinAt_prim2 (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun s ↦ (channelH h xR - channelH h xL) *
        (cL ^ 2 - (outerC10 h xL xR cL cR s) ^ 2) / (2 * (cL - cR)))
      (outerC10 h xL xR cL cR x / h x) (Icc xL xR) x := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  exact ((((hasDerivWithinAt_const x (Icc xL xR) (cL ^ 2)).fun_sub
    ((hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx).pow 2)).const_mul
    (channelH h xR - channelH h xL)).div_const (2 * (cL - cR))).congr_deriv
      (by field_simp [hΔ, (hpos x hx).ne', sub_ne_zero.mpr hne]; ring)

private lemma hasDerivWithinAt_prim3 (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun s ↦ (channelH h xR - channelH h xL) * (cL - outerC10 h xL xR cL cR s) /
        (cL * outerC10 h xL xR cL cR s * (cL - cR)))
      (h x * (outerC10 h xL xR cL cR x) ^ 2)⁻¹ (Icc xL xR) x := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hc := hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx
  have hcpos := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'
  have hsub := sub_ne_zero.mpr hne
  exact ((((hasDerivWithinAt_const x (Icc xL xR) cL).fun_sub hc).const_mul
    (channelH h xR - channelH h xL)).fun_div ((hc.const_mul cL).mul_const (cL - cR))
    (mul_ne_zero (mul_ne_zero hcL.ne' hcpos) hsub)).congr_deriv
      (by field_simp [hΔ, hcL.ne', hcpos, (hpos x hx).ne', hsub]; ring)

private lemma hasDerivWithinAt_prim4 (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun s ↦ (channelH h xR - channelH h xL) / (cL - cR) *
        ((channelH h s - channelH h xL) / outerC10 h xL xR cL cR s -
          (channelH h xR - channelH h xL) *
            (Real.log cL - Real.log (outerC10 h xL xR cL cR s)) / (cL - cR)))
      ((channelH h x - channelH h xL) / (h x * (outerC10 h xL xR cL cR x) ^ 2)) (Icc xL xR) x := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hcpos := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'
  exact ((((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const _).fun_div
    (hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx) hcpos).fun_sub
    (hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hx)).const_mul
    ((channelH h xR - channelH h xL) / (cL - cR)) |>.congr_deriv
      (by field_simp [hΔ, hcpos, (hpos x hx).ne', sub_ne_zero.mpr hne]; ring)

private lemma outerC10_continuousOn (cL cR : ℝ) (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y) :
    ContinuousOn (outerC10 h xL xR cL cR) (Icc xL xR) :=
  fun _ hy ↦ (hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos
    (channelH_sub_pos hLR hInt0 hcont hpos).ne' hy).continuousWithinAt

/-- First resistance integral on $[x_L, x_R]$. -/
theorem integral_inv_h_mul_outerC10 (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    ∫ s in xL..x, (h s * outerC10 h xL xR cL cR s)⁻¹ = (channelH h xR - channelH h xL) *
      (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR) := by
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc hx
    (fun _ hy ↦ hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hy)
    ((hcont.mul (outerC10_continuousOn cL cR hLR hInt0 hcont hpos)).inv₀ fun y hy ↦
      mul_ne_zero (hpos y hy).ne' (outerC10_pos hLR hInt0 hcont hpos hcL hcR hy).ne')]
  simp [outerC10_left]

/-- Second resistance integral on $[x_L, x_R]$. -/
theorem integral_outerC10_div_h (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    ∫ s in xL..x, outerC10 h xL xR cL cR s / h s = (channelH h xR - channelH h xL) *
      (cL ^ 2 - (outerC10 h xL xR cL cR x) ^ 2) / (2 * (cL - cR)) := by
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc hx
    (fun _ hy ↦ hasDerivWithinAt_prim2 hLR hInt0 hcont hpos hne hy)
    ((outerC10_continuousOn cL cR hLR hInt0 hcont hpos).div hcont fun y hy ↦ (hpos y hy).ne')]
  simp [outerC10_left]

/-- Third resistance integral on $[x_L, x_R]$. -/
theorem integral_inv_h_mul_outerC10_sq (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    ∫ s in xL..x, (h s * (outerC10 h xL xR cL cR s) ^ 2)⁻¹ = (channelH h xR - channelH h xL) *
      (cL - outerC10 h xL xR cL cR x) / (cL * outerC10 h xL xR cL cR x * (cL - cR)) := by
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc hx
    (fun _ hy ↦ hasDerivWithinAt_prim3 hLR hInt0 hcont hpos hcL hcR hne hy)
    ((hcont.mul ((outerC10_continuousOn cL cR hLR hInt0 hcont hpos).pow 2)).inv₀ fun y hy ↦
      mul_ne_zero (hpos y hy).ne' (pow_ne_zero 2
        (outerC10_pos hLR hInt0 hcont hpos hcL hcR hy).ne'))]
  simp [outerC10_left]

/-- Fourth resistance integral on $[x_L, x_R]$. -/
theorem integral_channelH_sub_div_h_mul_outerC10_sq (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    ∫ s in xL..x, (channelH h s - channelH h xL) / (h s * (outerC10 h xL xR cL cR s) ^ 2) =
      (channelH h xR - channelH h xL) / (cL - cR) *
        ((channelH h x - channelH h xL) / outerC10 h xL xR cL cR x -
          (channelH h xR - channelH h xL) *
            (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR)) := by
  have hHc : ContinuousOn (fun s ↦ channelH h s - channelH h xL) (Icc xL xR) :=
    fun _ hy ↦ ((hasDerivWithinAt_channelH hInt0 hcont hpos hy).sub_const _).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc hx
    (fun _ hy ↦ hasDerivWithinAt_prim4 hLR hInt0 hcont hpos hcL hcR hne hy)
    (hHc.div (hcont.mul ((outerC10_continuousOn cL cR hLR hInt0 hcont hpos).pow 2)) fun y hy ↦
      mul_ne_zero (hpos y hy).ne' (pow_ne_zero 2
        (outerC10_pos hLR hInt0 hcont hpos hcL hcR hy).ne'))]
  simp [outerC10_left]

end ChannelAndIntegrals

/-- Specialization of the four resistance integrals to the left subinterval $[0, a]$. -/
theorem outerSlow_four_integrals_zero_a {h : ℝ → ℝ} {a c₁₀l c₁₀al x : ℝ} (ha : 0 < a)
    (hcont : ContinuousOn h (Icc 0 a)) (hpos : ∀ y ∈ Icc 0 a, 0 < h y)
    (hcL : 0 < c₁₀l) (hcR : 0 < c₁₀al) (hne : c₁₀l ≠ c₁₀al) (hx : x ∈ Icc 0 a) :
    (∫ s in (0 : ℝ)..x, (h s * outerC10 h 0 a c₁₀l c₁₀al s)⁻¹ =
      channelH h a * (Real.log c₁₀l - Real.log (outerC10 h 0 a c₁₀l c₁₀al x)) / (c₁₀l - c₁₀al)) ∧
    (∫ s in (0 : ℝ)..x, outerC10 h 0 a c₁₀l c₁₀al s / h s =
      channelH h a * (c₁₀l ^ 2 - (outerC10 h 0 a c₁₀l c₁₀al x) ^ 2) / (2 * (c₁₀l - c₁₀al))) ∧
    (∫ s in (0 : ℝ)..x, (h s * (outerC10 h 0 a c₁₀l c₁₀al s) ^ 2)⁻¹ =
      channelH h a * (c₁₀l - outerC10 h 0 a c₁₀l c₁₀al x) /
        (c₁₀l * outerC10 h 0 a c₁₀l c₁₀al x * (c₁₀l - c₁₀al))) ∧
    (∫ s in (0 : ℝ)..x, channelH h s / (h s * (outerC10 h 0 a c₁₀l c₁₀al s) ^ 2) =
      channelH h a / (c₁₀l - c₁₀al) * (channelH h x / outerC10 h 0 a c₁₀l c₁₀al x -
        channelH h a * (Real.log c₁₀l - Real.log (outerC10 h 0 a c₁₀l c₁₀al x)) /
          (c₁₀l - c₁₀al))) := by
  have h0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 0 := IntervalIntegrable.refl
  exact ⟨by simpa using integral_inv_h_mul_outerC10 ha h0 hcont hpos hcL hcR hne hx,
    by simpa using integral_outerC10_div_h ha h0 hcont hpos hne hx,
    by simpa using integral_inv_h_mul_outerC10_sq ha h0 hcont hpos hcL hcR hne hx,
    by simpa using integral_channelH_sub_div_h_mul_outerC10_sq ha h0 hcont hpos hcL hcR hne hx⟩

/-! ### Zeroth-order outer slow solutions on $[x_L, x_R]$, $[0, a]$, and $[b, 1]$ -/

/-- Explicit zeroth-order electric potential $\phi_0(x)$ on $[x_L, x_R]$ for $c_L \neq c_R$. -/
noncomputable def outerPhi0 (h : ℝ → ℝ) (xL xR φL φR cL cR x : ℝ) : ℝ :=
  φL - (φL - φR) / (Real.log cL - Real.log cR) *
    (Real.log cL - Real.log (outerC10 h xL xR cL cR x))

/-- Explicit zeroth-order cation flux $J_{10}$ on $[x_L, x_R]$ for $c_L \neq c_R$. -/
noncomputable def outerJ10 (z₁ : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR : ℝ) : ℝ :=
  (cL - cR) / (channelH h xR - channelH h xL) *
    (1 + z₁ * (φL - φR) / (Real.log cL - Real.log cR))

/-- Explicit zeroth-order anion flux $J_{20}$ on $[x_L, x_R]$ for $c_L \neq c_R$. -/
noncomputable def outerJ20 (z₁ z₂ : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR : ℝ) : ℝ :=
  -(z₁ * (cL - cR) / (z₂ * (channelH h xR - channelH h xL))) *
    (1 + z₂ * (φL - φR) / (Real.log cL - Real.log cR))

/-- Definitional equation for `outerPhi0`. -/
lemma outerPhi0_def (h : ℝ → ℝ) (xL xR φL φR cL cR x : ℝ) : outerPhi0 h xL xR φL φR cL cR x =
    φL - (φL - φR) / (Real.log cL - Real.log cR) *
      (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) := by rfl

/-- Definitional equation for `outerJ10`. -/
lemma outerJ10_def (z₁ : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR : ℝ) : outerJ10 z₁ h xL xR φL φR cL cR =
    (cL - cR) / (channelH h xR - channelH h xL) *
      (1 + z₁ * (φL - φR) / (Real.log cL - Real.log cR)) := by rfl

/-- Definitional equation for `outerJ20`. -/
lemma outerJ20_def (z₁ z₂ : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR : ℝ) :
    outerJ20 z₁ z₂ h xL xR φL φR cL cR =
      -(z₁ * (cL - cR) / (z₂ * (channelH h xR - channelH h xL))) *
        (1 + z₂ * (φL - φR) / (Real.log cL - Real.log cR)) := by rfl

section OuterZero
variable {z₁ z₂ : ℝ} {h : ℝ → ℝ} {xL xR φL φR cL cR c : ℝ}

/-- Total zeroth-order flux $T_0 = J_{10} + J_{20}$ for the outer slow solution. -/
theorem totalFluxT_outerJ10_outerJ20 (hz₂ : z₂ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0)
    (hlog : Real.log cL - Real.log cR ≠ 0) :
    totalFluxT (outerJ10 z₁ h xL xR φL φR cL cR) (outerJ20 z₁ z₂ h xL xR φL φR cL cR) =
      (z₁ - z₂) * (cR - cL) / (z₂ * (channelH h xR - channelH h xL)) := by
  simp only [totalFluxT_apply, outerJ10_def, outerJ20_def]; field_simp [hz₂, hΔ, hlog]; ring

/-- Total zeroth-order electric current $I_0 = z_1 J_{10} + z_2 J_{20}$ for the outer solution. -/
theorem currentI_outerJ10_outerJ20 (hz₂ : z₂ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0)
    (hlog : Real.log cL - Real.log cR ≠ 0) :
    currentI z₁ z₂ (outerJ10 z₁ h xL xR φL φR cL cR) (outerJ20 z₁ z₂ h xL xR φL φR cL cR) =
      z₁ * (z₁ - z₂) * (cL - cR) * (φL - φR) /
        ((channelH h xR - channelH h xL) * (Real.log cL - Real.log cR)) := by
  simp only [currentI_apply, outerJ10_def, outerJ20_def]; field_simp [hz₂, hΔ, hlog]; ring

private lemma outerSlowZero_tau_c10_unique {φ₀ c₁₀ : ℝ → ℝ} {J₁₀ J₂₀ : ℝ} {τ : ℝ → ℝ}
    (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hsol : IsOuterSlowZeroSol z₁ z₂ h xL xR φ₀ c₁₀ J₁₀ J₂₀ τ)
    (hc0L : c₁₀ xL = cL) (hτL : τ xL = xL) (hc0R : c₁₀ xR = cR) :
    EqOn τ id (Icc xL xR) ∧
      totalFluxT J₁₀ J₂₀ = (z₁ - z₂) * (cR - cL) / (z₂ * (channelH h xR - channelH h xL)) ∧
      EqOn c₁₀ (outerC10 h xL xR cL cR) (Icc xL xR) := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  have hτ := eqOn_id_of_deriv_one (fun x hx ↦ (hsol x hx).2.2) hτL
  have hcEq : ∀ x ∈ Icc xL xR,
      c₁₀ x = cL + z₂ * totalFluxT J₁₀ J₂₀ / (z₁ - z₂) * (channelH h x - channelH h xL) := by
    have hd := eq_sub_of_hasDerivWithinAt_eq (fun x hx ↦ (hsol x hx).2.1) fun x hx ↦
      (((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).const_mul
        (z₂ * totalFluxT J₁₀ J₂₀ / (z₁ - z₂))).congr_deriv
        (by rw [hτ hx]; simp only [id_eq]; field_simp [hz12, (hpos x hx).ne'])
    intro x hx; have hx' := hd x hx; simp only [sub_self, mul_zero, sub_zero] at hx'; linarith
  have hT : totalFluxT J₁₀ J₂₀ =
      (z₁ - z₂) * (cR - cL) / (z₂ * (channelH h xR - channelH h xL)) := by
    have hR := hcEq xR (right_mem_Icc.mpr hLR.le); rw [hc0R] at hR
    field_simp [hz₂, hΔ]; field_simp [hz12] at hR; linarith
  exact ⟨hτ, hT, fun x hx ↦ by rw [hcEq x hx, hT, outerC10_def]; field_simp [hz₂, hz12, hΔ]; ring⟩

/-- Existence and uniqueness of the zeroth-order $Q = 0$ outer slow boundary-value problem on
$[x_L, x_R]$ for distinct positive boundary concentrations $c_L \neq c_R$. -/
theorem outerSlowZero_existsUnique (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) :
    (IsOuterSlowZeroSol z₁ z₂ h xL xR (outerPhi0 h xL xR φL φR cL cR) (outerC10 h xL xR cL cR)
        (outerJ10 z₁ h xL xR φL φR cL cR) (outerJ20 z₁ z₂ h xL xR φL φR cL cR) id ∧
      outerPhi0 h xL xR φL φR cL cR xL = φL ∧ outerC10 h xL xR cL cR xL = cL ∧
      outerPhi0 h xL xR φL φR cL cR xR = φR ∧ outerC10 h xL xR cL cR xR = cR) ∧
    (∀ φ₀ c₁₀ J₁₀ J₂₀ τ, IsOuterSlowZeroSol z₁ z₂ h xL xR φ₀ c₁₀ J₁₀ J₂₀ τ →
      φ₀ xL = φL → c₁₀ xL = cL → τ xL = xL → φ₀ xR = φR → c₁₀ xR = cR →
      EqOn φ₀ (outerPhi0 h xL xR φL φR cL cR) (Icc xL xR) ∧
      EqOn c₁₀ (outerC10 h xL xR cL cR) (Icc xL xR) ∧
      J₁₀ = outerJ10 z₁ h xL xR φL φR cL cR ∧ J₂₀ = outerJ20 z₁ z₂ h xL xR φL φR cL cR ∧
      EqOn τ id (Icc xL xR)) := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  have hsub : cL - cR ≠ 0 := sub_ne_zero.mpr hne
  have hlog : Real.log cL - Real.log cR ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne ((Real.log_injOn_pos hcL hcR) heq)
  have hT0 := totalFluxT_outerJ10_outerJ20 (z₁ := z₁) (φL := φL) (φR := φR) hz₂ hΔ hlog
  have hI0 := currentI_outerJ10_outerJ20 (z₁ := z₁) (φL := φL) (φR := φR) hz₂ hΔ hlog
  constructor
  · refine ⟨fun x hx ↦ ⟨?_, ?_, hasDerivWithinAt_id x (Icc xL xR)⟩, by simp [outerPhi0_def],
      outerC10_left ..,
      by simp only [outerPhi0_def, outerC10_right hΔ]; field_simp [hlog]; ring, outerC10_right hΔ⟩
    · exact (((hasDerivWithinAt_const x (Icc xL xR) φL).fun_sub
        ((hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
          ((φL - φR) * (cL - cR) /
            ((channelH h xR - channelH h xL) * (Real.log cL - Real.log cR))))).congr
        (fun _ _ ↦ by simp only [outerPhi0_def]; field_simp [hΔ, hsub, hlog])
        (by simp only [outerPhi0_def]; field_simp [hΔ, hsub, hlog])).congr_deriv
        (by rw [hI0]; simp only [id_eq]; field_simp [hz₁, hz12, hΔ, hlog, (hpos x hx).ne',
          (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne']; ring)
    · exact (hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx).congr_deriv
        (by rw [hT0]; simp only [id_eq]; field_simp [hz₂, hz12, hΔ, (hpos x hx).ne'])
  · intro φ₀ c₁₀ J₁₀ J₂₀ τ hsol hφL hc0L hτL hφR hc0R
    obtain ⟨hτ, hT, hcOn⟩ := outerSlowZero_tau_c10_unique hz₂ hz₁₂ hLR hInt0 hcont hpos
      hsol hc0L hτL hc0R
    have hφEq : ∀ x ∈ Icc xL xR, φ₀ x = φL - currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂)) *
        ((channelH h xR - channelH h xL) *
          (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR)) := by
      have hd := eq_sub_of_hasDerivWithinAt_eq (fun x hx ↦ (hsol x hx).1) fun x hx ↦
        ((hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
          (-(currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂))))).congr_deriv
          (by rw [hτ hx, hcOn hx]; simp only [id_eq]
              field_simp [hz₁, hz12, (hpos x hx).ne',
                (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'])
      intro x hx; have hx' := hd x hx
      simp only [outerC10_left, sub_self, mul_zero, zero_div, sub_zero] at hx'; linarith
    have hI : currentI z₁ z₂ J₁₀ J₂₀ = z₁ * (z₁ - z₂) * (cL - cR) * (φL - φR) /
        ((channelH h xR - channelH h xL) * (Real.log cL - Real.log cR)) := by
      have hR := hφEq xR (right_mem_Icc.mpr hLR.le); rw [hφR, outerC10_right hΔ] at hR
      field_simp [hΔ, hlog]; field_simp [hz₁, hz12, hsub] at hR; linarith
    obtain ⟨hJ1, hJ2⟩ := solve_fluxes hz₁₂ hT hI
    exact ⟨fun x hx ↦ by rw [hφEq x hx, hI, outerPhi0_def]; field_simp [hz₁, hz12, hΔ, hsub, hlog],
      hcOn, by rw [hJ1, outerJ10_def]; field_simp [hz₂, hz12, hΔ, hlog]; ring,
      by rw [hJ2, outerJ20_def]; field_simp [hz₂, hz12, hΔ, hlog]; ring, hτ⟩

/-- Existence and uniqueness of the zeroth-order $Q = 0$ outer slow boundary-value problem on
$[x_L, x_R]$ in the equal-concentration case $c_L = c_R = c > 0$. -/
theorem outerSlowZero_eqConc_existsUnique (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂)
    (hLR : xL < xR) (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y) (hc : 0 < c) :
    let φStar : ℝ → ℝ := fun x ↦
      φL + (φR - φL) * ((channelH h x - channelH h xL) / (channelH h xR - channelH h xL))
    let J1Star : ℝ := z₁ * c * (φL - φR) / (channelH h xR - channelH h xL)
    let J2Star : ℝ := -(z₁ * c * (φL - φR) / (channelH h xR - channelH h xL))
    (IsOuterSlowZeroSol z₁ z₂ h xL xR φStar (fun _ ↦ c) J1Star J2Star id ∧
      φStar xL = φL ∧ φStar xR = φR) ∧
    (∀ φ₀ c₁₀ J₁₀ J₂₀ τ, IsOuterSlowZeroSol z₁ z₂ h xL xR φ₀ c₁₀ J₁₀ J₂₀ τ →
      φ₀ xL = φL → c₁₀ xL = c → τ xL = xL → φ₀ xR = φR → c₁₀ xR = c →
      EqOn φ₀ φStar (Icc xL xR) ∧ EqOn c₁₀ (fun _ ↦ c) (Icc xL xR) ∧
      J₁₀ = J1Star ∧ J₂₀ = J2Star ∧ EqOn τ id (Icc xL xR)) := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  intro φStar J1Star J2Star
  constructor
  · refine ⟨fun x hx ↦ ⟨?_, (hasDerivWithinAt_const x (Icc xL xR) c).congr_deriv
        (by simp only [totalFluxT_apply, J1Star, J2Star, add_neg_cancel, mul_zero, zero_div]),
        hasDerivWithinAt_id x (Icc xL xR)⟩,
      by simp [φStar], by simp [φStar, div_self hΔ]⟩
    exact ((hasDerivWithinAt_const x (Icc xL xR) φL).fun_add
      ((((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).div_const
        (channelH h xR - channelH h xL)).const_mul (φR - φL))).congr_deriv
      (by simp only [currentI_apply, J1Star, J2Star, id_eq]
          field_simp [hz₁, hz12, hΔ, (hpos x hx).ne', hc.ne']; ring)
  · intro φ₀ c₁₀ J₁₀ J₂₀ τ hsol hφL hc0L hτL hφR hc0R
    obtain ⟨hτ, hT, hcOn⟩ := outerSlowZero_tau_c10_unique hz₂ hz₁₂ hLR hInt0 hcont hpos
      hsol hc0L hτL hc0R
    have hT0 : totalFluxT J₁₀ J₂₀ = 0 := by simpa using hT
    have hcEq : EqOn c₁₀ (fun _ ↦ c) (Icc xL xR) := fun x hx ↦ by rw [hcOn hx, outerC10_def]; ring
    have hφEq : ∀ x ∈ Icc xL xR, φ₀ x = φL - currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂) * c) *
        (channelH h x - channelH h xL) := by
      have hd := eq_sub_of_hasDerivWithinAt_eq (fun x hx ↦ (hsol x hx).1) fun x hx ↦
        (((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).const_mul
          (-(currentI z₁ z₂ J₁₀ J₂₀ / (z₁ * (z₁ - z₂) * c)))).congr_deriv
          (by rw [hτ hx, hcEq hx]; simp only [id_eq]
              field_simp [hz₁, hz12, (hpos x hx).ne', hc.ne'])
      intro x hx; have hx' := hd x hx; simp only [sub_self, mul_zero, sub_zero] at hx'; linarith
    have hI : currentI z₁ z₂ J₁₀ J₂₀ =
        z₁ * (z₁ - z₂) * c * (φL - φR) / (channelH h xR - channelH h xL) := by
      have hR := hφEq xR (right_mem_Icc.mpr hLR.le); rw [hφR] at hR
      field_simp [hΔ]; field_simp [hz₁, hz12, hc.ne'] at hR; linarith
    obtain ⟨hJ1, hJ2⟩ := solve_fluxes hz₁₂ hT0 hI
    exact ⟨fun x hx ↦ by rw [hφEq x hx, hI]; dsimp only [φStar]; field_simp [hz₁, hz12, hc.ne', hΔ]
                         ring,
      hcEq, by rw [hJ1]; dsimp only [J1Star]; field_simp [hz12, hΔ]; ring,
      by rw [hJ2]; dsimp only [J2Star]; field_simp [hz12, hΔ]; ring, hτ⟩

end OuterZero

/-- Zeroth-order outer slow boundary-value problem on $[0, a]$. -/
theorem lemma_lem22_existsUnique {z₁ z₂ : ℝ} {h : ℝ → ℝ} {a φ₀l φ₀al c₁₀l c₁₀al : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (ha : 0 < a)
    (hcont : ContinuousOn h (Icc 0 a)) (hpos : ∀ y ∈ Icc 0 a, 0 < h y)
    (hcL : 0 < c₁₀l) (hcR : 0 < c₁₀al) (hne : c₁₀l ≠ c₁₀al) :
    let φ₀Star : ℝ → ℝ := fun x ↦ φ₀l + (φ₀al - φ₀l) / (Real.log c₁₀al - Real.log c₁₀l) *
      Real.log (1 - channelH h x / channelH h a + channelH h x / channelH h a * (c₁₀al / c₁₀l))
    let c₁₀Star : ℝ → ℝ := fun x ↦
      (1 - channelH h x / channelH h a) * c₁₀l + channelH h x / channelH h a * c₁₀al
    let J₁₀Star : ℝ := (c₁₀l - c₁₀al) / channelH h a *
      (1 + z₁ * (φ₀l - φ₀al) / (Real.log c₁₀l - Real.log c₁₀al))
    let J₂₀Star : ℝ := -(z₁ * (c₁₀l - c₁₀al) / (z₂ * channelH h a)) *
      (1 + z₂ * (φ₀l - φ₀al) / (Real.log c₁₀l - Real.log c₁₀al))
    (IsOuterSlowZeroSol z₁ z₂ h 0 a φ₀Star c₁₀Star J₁₀Star J₂₀Star id ∧
      φ₀Star 0 = φ₀l ∧ c₁₀Star 0 = c₁₀l ∧ φ₀Star a = φ₀al ∧ c₁₀Star a = c₁₀al) ∧
    (∀ φ₀ c₁₀ J₁₀ J₂₀ τ, IsOuterSlowZeroSol z₁ z₂ h 0 a φ₀ c₁₀ J₁₀ J₂₀ τ →
      φ₀ 0 = φ₀l → c₁₀ 0 = c₁₀l → τ 0 = 0 → φ₀ a = φ₀al → c₁₀ a = c₁₀al →
      EqOn φ₀ φ₀Star (Icc 0 a) ∧ EqOn c₁₀ c₁₀Star (Icc 0 a) ∧
      J₁₀ = J₁₀Star ∧ J₂₀ = J₂₀Star ∧ EqOn τ id (Icc 0 a)) := by
  have h0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 0 := IntervalIntegrable.refl
  have hmain := outerSlowZero_existsUnique hz₁ hz₂ hz₁₂ ha h0 hcont hpos hcL hcR hne
    (φL := φ₀l) (φR := φ₀al)
  have hlog : Real.log c₁₀l - Real.log c₁₀al ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne ((Real.log_injOn_pos hcL hcR) heq)
  have hlog' : Real.log c₁₀al - Real.log c₁₀l ≠ 0 := fun heq ↦ hlog (by linarith)
  intro φ₀Star c₁₀Star J₁₀Star J₂₀Star
  have hcEq : outerC10 h 0 a c₁₀l c₁₀al = c₁₀Star := by ext x; simp [outerC10_def, c₁₀Star]
  have hφEq : EqOn (outerPhi0 h 0 a φ₀l φ₀al c₁₀l c₁₀al) φ₀Star (Icc 0 a) := fun x hx ↦ by
    have hcx := (outerC10_pos ha h0 hcont hpos hcL hcR hx).ne'
    have hrat : 1 - channelH h x / channelH h a + channelH h x / channelH h a * (c₁₀al / c₁₀l) =
        outerC10 h 0 a c₁₀l c₁₀al x / c₁₀l := by
      simp only [outerC10_def, channelH_zero, sub_zero]; field_simp [hcL.ne']
    dsimp only [φ₀Star]; rw [hrat, Real.log_div hcx hcL.ne', outerPhi0_def]
    field_simp [hlog, hlog']; ring
  have hJ1 : outerJ10 z₁ h 0 a φ₀l φ₀al c₁₀l c₁₀al = J₁₀Star := by simp [outerJ10_def, J₁₀Star]
  have hJ2 : outerJ20 z₁ z₂ h 0 a φ₀l φ₀al c₁₀l c₁₀al = J₂₀Star := by simp [outerJ20_def, J₂₀Star]
  refine ⟨⟨fun x hx ↦ ?_, by rw [← hφEq (left_mem_Icc.mpr ha.le)]; exact hmain.1.2.1,
      by rw [← hcEq]; exact hmain.1.2.2.1,
      by rw [← hφEq (right_mem_Icc.mpr ha.le)]; exact hmain.1.2.2.2.1,
      by rw [← hcEq]; exact hmain.1.2.2.2.2⟩,
    fun φ₀ c₁₀ J₁₀ J₂₀ τ hs h1 h2 h3 h4 h5 ↦ by
      have hu := hmain.2 φ₀ c₁₀ J₁₀ J₂₀ τ hs h1 h2 h3 h4 h5
      exact ⟨hu.1.trans hφEq, hcEq ▸ hu.2.1, hJ1 ▸ hu.2.2.1, hJ2 ▸ hu.2.2.2.1, hu.2.2.2.2⟩⟩
  have hm := hmain.1.1 x hx
  exact ⟨by rw [← hJ1, ← hJ2, ← hcEq]; exact hm.1.congr hφEq.symm (hφEq.symm hx),
    by rw [← hJ1, ← hJ2, ← hcEq]; exact hm.2.1, hm.2.2⟩

/-- Zeroth-order outer slow boundary-value problem on $[b, 1]$ with the corrected potential
formula (without the extraneous $z_1(z_1 - z_2)$ numerator factor). -/
theorem lemma_3zeroth_existsUnique {z₁ z₂ : ℝ} {h : ℝ → ℝ} {b φ₀br φ₀r c₁₀br c₁₀r : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hcont : ContinuousOn h (Icc 0 1)) (hpos : ∀ y ∈ Icc 0 1, 0 < h y)
    (hcL : 0 < c₁₀br) (hcR : 0 < c₁₀r) (hne : c₁₀br ≠ c₁₀r) :
    let c₁₀Star : ℝ → ℝ := fun x ↦
      c₁₀br - (c₁₀br - c₁₀r) / (channelH h 1 - channelH h b) * (channelH h x - channelH h b)
    let φ₀Star : ℝ → ℝ := fun x ↦ φ₀br - (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
      (Real.log c₁₀br - Real.log (c₁₀Star x))
    let J₁₀Star : ℝ := (c₁₀br - c₁₀r) / (channelH h 1 - channelH h b) *
      (1 + z₁ * (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r))
    let J₂₀Star : ℝ := -(z₁ * (c₁₀br - c₁₀r) / (z₂ * (channelH h 1 - channelH h b))) *
      (1 + z₂ * (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r))
    (IsOuterSlowZeroSol z₁ z₂ h b 1 φ₀Star c₁₀Star J₁₀Star J₂₀Star id ∧
      φ₀Star b = φ₀br ∧ c₁₀Star b = c₁₀br ∧ φ₀Star 1 = φ₀r ∧ c₁₀Star 1 = c₁₀r) ∧
    (∀ φ₀ c₁₀ J₁₀ J₂₀ τ, IsOuterSlowZeroSol z₁ z₂ h b 1 φ₀ c₁₀ J₁₀ J₂₀ τ →
      φ₀ b = φ₀br → c₁₀ b = c₁₀br → τ b = b → φ₀ 1 = φ₀r → c₁₀ 1 = c₁₀r →
      EqOn φ₀ φ₀Star (Icc b 1) ∧ EqOn c₁₀ c₁₀Star (Icc b 1) ∧
      J₁₀ = J₁₀Star ∧ J₂₀ = J₂₀Star ∧ EqOn τ id (Icc b 1)) := by
  have hsub : Icc b 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hb0
  have hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 b :=
    ((inv_h_continuousOn hcont hpos).mono (Icc_subset_Icc_right hb1.le)).intervalIntegrable_of_Icc
      hb0
  have hmain := outerSlowZero_existsUnique hz₁ hz₂ hz₁₂ hb1 hInt0 (hcont.mono hsub)
    (fun y hy ↦ hpos y (hsub hy)) hcL hcR hne (φL := φ₀br) (φR := φ₀r)
  intro c₁₀Star φ₀Star J₁₀Star J₂₀Star
  have hcEq : outerC10 h b 1 c₁₀br c₁₀r = c₁₀Star := by
    ext x; simp only [outerC10_def, c₁₀Star]; ring
  have hφEq : outerPhi0 h b 1 φ₀br φ₀r c₁₀br c₁₀r = φ₀Star := by ext x; rw [outerPhi0_def, hcEq]
  have hJ1 : outerJ10 z₁ h b 1 φ₀br φ₀r c₁₀br c₁₀r = J₁₀Star := rfl
  have hJ2 : outerJ20 z₁ z₂ h b 1 φ₀br φ₀r c₁₀br c₁₀r = J₂₀Star := rfl
  rwa [hφEq, hcEq, hJ1, hJ2] at hmain

/-- Counterexample to the literal printed right-subinterval potential formula with an extraneous
numerator factor $z_1(z_1 - z_2)$: all standing assumptions hold yet the right boundary value is
$-1 \neq 0 = \phi_0^r$. -/
theorem lemma_3zeroth_literal_counterexample :
    ∃ (z₁ z₂ b φ₀br φ₀r c₁₀br c₁₀r : ℝ) (h : ℝ → ℝ),
      0 < z₁ ∧ z₂ < 0 ∧ 0 < b ∧ b < 1 ∧ ContinuousOn h (Icc 0 1) ∧
      (∀ y ∈ Icc 0 1, 0 < h y) ∧ 0 < c₁₀br ∧ 0 < c₁₀r ∧ c₁₀br ≠ c₁₀r ∧
      φ₀br - z₁ * (z₁ - z₂) * (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
        (Real.log c₁₀br - Real.log (outerC10 h b 1 c₁₀br c₁₀r 1)) ≠ φ₀r := by
  refine ⟨1, -1, 1 / 2, 1, 0, 2, 1, fun _ ↦ 1, by norm_num, by norm_num, by norm_num,
    by norm_num, continuousOn_const, fun _ _ ↦ by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have hΔ : channelH (fun _ : ℝ ↦ (1 : ℝ)) 1 - channelH (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) ≠ 0 := by
    simp [channelH_def]; norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [outerC10_right hΔ]; simp only [Real.log_one, sub_zero]; field_simp [hlog2]; norm_num

/-! ### First-order outer slow solutions on $[x_L, x_R]$, $[0, a]$, and $[b, 1]$ -/

/-- Unified first-order flux parameter $M$ on $[x_L, x_R]$. -/
noncomputable def outerM (z₁ z₂ lam cL cR c₁₁L c₁₁R : ℝ) : ℝ :=
  c₁₁L - c₁₁R + (lam * z₁ - z₂) / z₂ * (cR ^ 2 - cL ^ 2)

/-- Unified first-order potential-integral profile $P(x)$ on $[x_L, x_R]$. -/
noncomputable def outerP (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR cL cR c₁₁L c₁₁R x : ℝ) : ℝ :=
  (c₁₁L / cL - (lam * z₁ - z₂) / z₂ * cL) *
      ((cL - outerC10 h xL xR cL cR x) / outerC10 h xL xR cL cR x) +
    (lam * z₁ - z₂) / z₂ *
      ((cL - cR) * (channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) -
    outerM z₁ z₂ lam cL cR c₁₁L c₁₁R * (channelH h x - channelH h xL) /
      ((channelH h xR - channelH h xL) * outerC10 h xL xR cL cR x) +
    outerM z₁ z₂ lam cL cR c₁₁L c₁₁R *
      (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR)

/-- Unified first-order current parameter $N$ on $[x_L, x_R]$. -/
noncomputable def outerN (z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) : ℝ :=
  (cL - cR) / (Real.log cL - Real.log cR) * ((φ₁L - φ₁R) - (1 - lam) / z₂ * (cL - cR) +
    (φL - φR) / (cL - cR) * outerM z₁ z₂ lam cL cR c₁₁L c₁₁R -
    ((c₁₁L / cL - 2 * (lam * z₁ - z₂) / z₂ * cL) - (c₁₁R / cR - 2 * (lam * z₁ - z₂) / z₂ * cR)) /
      (Real.log cL - Real.log cR) * (φL - φR))

/-- Explicit first-order concentration correction $c_{11}(x)$ on $[x_L, x_R]$. -/
noncomputable def outerC11 (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR cL cR c₁₁L c₁₁R x : ℝ) : ℝ :=
  c₁₁L + (lam * z₁ - z₂) / z₂ * ((outerC10 h xL xR cL cR x) ^ 2 - cL ^ 2) -
    (channelH h x - channelH h xL) / (channelH h xR - channelH h xL) *
      outerM z₁ z₂ lam cL cR c₁₁L c₁₁R

/-- Explicit first-order electric potential correction $\phi_1(x)$ on $[x_L, x_R]$. -/
noncomputable def outerPhi1 (z₁ z₂ lam : ℝ) (h : ℝ → ℝ)
    (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R x : ℝ) : ℝ :=
  φ₁L - (1 - lam) * (cL - cR) * (channelH h x - channelH h xL) /
      (z₂ * (channelH h xR - channelH h xL)) +
    (φL - φR) / (Real.log cL - Real.log cR) * outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x -
    (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR) *
      outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R

/-- Explicit first-order cation flux correction $J_{11}$ on $[x_L, x_R]$. -/
noncomputable def outerJ11 (z₁ z₂ lam : ℝ) (h : ℝ → ℝ)
    (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) : ℝ :=
  (outerM z₁ z₂ lam cL cR c₁₁L c₁₁R + z₁ * outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) /
    (channelH h xR - channelH h xL)

/-- Explicit first-order anion flux correction $J_{21}$ on $[x_L, x_R]$. -/
noncomputable def outerJ21 (z₁ z₂ lam : ℝ) (h : ℝ → ℝ)
    (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) : ℝ :=
  -(z₁ / z₂) * ((outerM z₁ z₂ lam cL cR c₁₁L c₁₁R +
    z₂ * outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) / (channelH h xR - channelH h xL))

/-- Definitional equation for `outerM`. -/
lemma outerM_def (z₁ z₂ lam cL cR c₁₁L c₁₁R : ℝ) : outerM z₁ z₂ lam cL cR c₁₁L c₁₁R =
    c₁₁L - c₁₁R + (lam * z₁ - z₂) / z₂ * (cR ^ 2 - cL ^ 2) := by rfl

/-- Definitional equation for `outerP`. -/
lemma outerP_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR cL cR c₁₁L c₁₁R x : ℝ) :
    outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x =
      (c₁₁L / cL - (lam * z₁ - z₂) / z₂ * cL) *
          ((cL - outerC10 h xL xR cL cR x) / outerC10 h xL xR cL cR x) +
        (lam * z₁ - z₂) / z₂ *
          ((cL - cR) * (channelH h x - channelH h xL) / (channelH h xR - channelH h xL)) -
        outerM z₁ z₂ lam cL cR c₁₁L c₁₁R * (channelH h x - channelH h xL) /
          ((channelH h xR - channelH h xL) * outerC10 h xL xR cL cR x) +
        outerM z₁ z₂ lam cL cR c₁₁L c₁₁R *
          (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR) := by rfl

/-- Definitional equation for `outerN`. -/
lemma outerN_def (z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) :
    outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R =
      (cL - cR) / (Real.log cL - Real.log cR) * ((φ₁L - φ₁R) - (1 - lam) / z₂ * (cL - cR) +
        (φL - φR) / (cL - cR) * outerM z₁ z₂ lam cL cR c₁₁L c₁₁R -
        ((c₁₁L / cL - 2 * (lam * z₁ - z₂) / z₂ * cL) -
          (c₁₁R / cR - 2 * (lam * z₁ - z₂) / z₂ * cR)) /
          (Real.log cL - Real.log cR) * (φL - φR)) := by rfl

/-- Definitional equation for `outerC11`. -/
lemma outerC11_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR cL cR c₁₁L c₁₁R x : ℝ) :
    outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x =
      c₁₁L + (lam * z₁ - z₂) / z₂ * ((outerC10 h xL xR cL cR x) ^ 2 - cL ^ 2) -
        (channelH h x - channelH h xL) / (channelH h xR - channelH h xL) *
          outerM z₁ z₂ lam cL cR c₁₁L c₁₁R := by rfl

/-- Definitional equation for `outerPhi1`. -/
lemma outerPhi1_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R x : ℝ) :
    outerPhi1 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R x =
      φ₁L - (1 - lam) * (cL - cR) * (channelH h x - channelH h xL) /
          (z₂ * (channelH h xR - channelH h xL)) +
        (φL - φR) / (Real.log cL - Real.log cR) * outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x -
        (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR) *
          outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R := by rfl

/-- Definitional equation for `outerJ11`. -/
lemma outerJ11_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) :
    outerJ11 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R =
      (outerM z₁ z₂ lam cL cR c₁₁L c₁₁R + z₁ * outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) /
        (channelH h xR - channelH h xL) := by rfl

/-- Definitional equation for `outerJ21`. -/
lemma outerJ21_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ) :
    outerJ21 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R =
      -(z₁ / z₂) * ((outerM z₁ z₂ lam cL cR c₁₁L c₁₁R +
        z₂ * outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) /
          (channelH h xR - channelH h xL)) := by rfl

section OuterFirst
variable {z₁ z₂ lam : ℝ} {h : ℝ → ℝ} {xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R x : ℝ}

/-- First-order total flux $T_1 = J_{11} + J_{21}$ for the outer slow solution. -/
theorem totalFluxT_outerJ11_outerJ21 (hz₂ : z₂ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0) :
    totalFluxT (outerJ11 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R)
        (outerJ21 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) =
      -(z₁ - z₂) * outerM z₁ z₂ lam cL cR c₁₁L c₁₁R / (z₂ * (channelH h xR - channelH h xL)) := by
  simp only [totalFluxT_apply, outerJ11_def, outerJ21_def]; field_simp [hz₂, hΔ]; ring

/-- First-order electric current $I_1 = z_1 J_{11} + z_2 J_{21}$ for the outer slow solution. -/
theorem currentI_outerJ11_outerJ21 (hz₂ : z₂ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0) :
    currentI z₁ z₂ (outerJ11 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R)
        (outerJ21 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) =
      z₁ * (z₁ - z₂) * outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R /
        (channelH h xR - channelH h xL) := by
  simp only [currentI_apply, outerJ11_def, outerJ21_def]; field_simp [hz₂, hΔ]; ring

private lemma outerP_left (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (xL xR cL cR c₁₁L c₁₁R : ℝ) :
    outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R xL = 0 := by simp [outerP_def]

private lemma outerP_right (hz₂ : z₂ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0)
    (hcL : cL ≠ 0) (hcR : cR ≠ 0) :
    outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R xR =
      outerM z₁ z₂ lam cL cR c₁₁L c₁₁R * (Real.log cL - Real.log cR) / (cL - cR) -
        ((c₁₁L / cL - 2 * (lam * z₁ - z₂) / z₂ * cL) -
          (c₁₁R / cR - 2 * (lam * z₁ - z₂) / z₂ * cR)) := by
  simp only [outerP_def, outerC10_right hΔ, outerM_def]; field_simp [hz₂, hΔ, hcL, hcR]; ring

private lemma hasDerivWithinAt_outerP (hz₂ : z₂ ≠ 0) (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R)
      ((cL - cR) / (channelH h xR - channelH h xL) *
        (outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x /
          (h x * (outerC10 h xL xR cL cR x) ^ 2))) (Icc xL xR) x := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hsub := sub_ne_zero.mpr hne
  have hd := (((hasDerivWithinAt_prim3 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
    ((c₁₁L - (lam * z₁ - z₂) / z₂ * cL ^ 2) * (cL - cR) / (channelH h xR - channelH h xL))).fun_add
    (((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).const_mul
      ((lam * z₁ - z₂) / z₂ * ((cL - cR) / (channelH h xR - channelH h xL))))).fun_sub
    ((hasDerivWithinAt_prim4 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
      (outerM z₁ z₂ lam cL cR c₁₁L c₁₁R * (cL - cR) / (channelH h xR - channelH h xL) ^ 2))
  refine (hd.congr (fun y hy ↦ ?_) ?_).congr_deriv ?_
  · have hcy := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hy).ne'
    simp only [outerP_def]; field_simp [hz₂, hΔ, hcL.ne', hsub, hcy]; ring
  · have hcx := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'
    simp only [outerP_def]; field_simp [hz₂, hΔ, hcL.ne', hsub, hcx]; ring
  · have hcx := (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne'
    simp only [outerC11_def]; field_simp [hz₂, hΔ, (hpos x hx).ne', hcx]; ring

/-- Existence and uniqueness of the first-order $Q = 0$ outer slow boundary-value problem on
$[x_L, x_R]$ coupled to the zeroth-order solution for $c_L \neq c_R$. -/
theorem outerSlowFirst_existsUnique (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (hLR : xL < xR)
    (hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 xL)
    (hcont : ContinuousOn h (Icc xL xR)) (hpos : ∀ y ∈ Icc xL xR, 0 < h y)
    (hcL : 0 < cL) (hcR : 0 < cR) (hne : cL ≠ cR) :
    (IsOuterSlowFirstSol z₁ z₂ lam h xL xR (outerC10 h xL xR cL cR)
        (outerJ10 z₁ h xL xR φL φR cL cR) (outerJ20 z₁ z₂ h xL xR φL φR cL cR)
        (outerPhi1 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R)
        (outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R)
        (outerJ11 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R)
        (outerJ21 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) id ∧
      outerPhi1 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R xL = φ₁L ∧
      outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R xL = c₁₁L ∧
      outerPhi1 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R xR = φ₁R ∧
      outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R xR = c₁₁R) ∧
    (∀ φ₁ c₁₁ J₁₁ J₂₁ τ,
      IsOuterSlowFirstSol z₁ z₂ lam h xL xR (outerC10 h xL xR cL cR)
        (outerJ10 z₁ h xL xR φL φR cL cR) (outerJ20 z₁ z₂ h xL xR φL φR cL cR)
        φ₁ c₁₁ J₁₁ J₂₁ τ →
      φ₁ xL = φ₁L → c₁₁ xL = c₁₁L → τ xL = xL → φ₁ xR = φ₁R → c₁₁ xR = c₁₁R →
      EqOn φ₁ (outerPhi1 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) (Icc xL xR) ∧
      EqOn c₁₁ (outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R) (Icc xL xR) ∧
      J₁₁ = outerJ11 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R ∧
      J₂₁ = outerJ21 z₁ z₂ lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R ∧
      EqOn τ id (Icc xL xR)) := by
  have hΔ := (channelH_sub_pos hLR hInt0 hcont hpos).ne'
  have hz12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz₁₂
  have hsub : cL - cR ≠ 0 := sub_ne_zero.mpr hne
  have hlog : Real.log cL - Real.log cR ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne ((Real.log_injOn_pos hcL hcR) heq)
  have hT0 := totalFluxT_outerJ10_outerJ20 (z₁ := z₁) (φL := φL) (φR := φR) hz₂ hΔ hlog
  have hI0 := currentI_outerJ10_outerJ20 (z₁ := z₁) (φL := φL) (φR := φR) hz₂ hΔ hlog
  have hT1 := totalFluxT_outerJ11_outerJ21 (z₁ := z₁) (lam := lam) (φL := φL) (φR := φR)
    (cL := cL) (cR := cR) (φ₁L := φ₁L) (φ₁R := φ₁R) (c₁₁L := c₁₁L) (c₁₁R := c₁₁R) hz₂ hΔ
  have hI1 := currentI_outerJ11_outerJ21 (z₁ := z₁) (lam := lam) (φL := φL) (φR := φR)
    (cL := cL) (cR := cR) (φ₁L := φ₁L) (φ₁R := φ₁R) (c₁₁L := c₁₁L) (c₁₁R := c₁₁R) hz₂ hΔ
  have hPR := outerP_right (z₁ := z₁) (lam := lam) (c₁₁L := c₁₁L) (c₁₁R := c₁₁R)
    hz₂ hΔ hcL.ne' hcR.ne'
  constructor
  · refine ⟨fun x hx ↦ ⟨?_, ?_, hasDerivWithinAt_id x (Icc xL xR)⟩,
      by simp [outerPhi1_def, outerP_left], by simp [outerC11_def],
      by simp only [outerPhi1_def, outerC10_right hΔ, hPR, outerN_def]
         field_simp [hz₂, hΔ, hsub, hlog]; ring,
      by simp only [outerC11_def, outerC10_right hΔ, outerM_def]; field_simp [hz₂, hΔ]; ring⟩
    · have hH := (hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)
      have hP := hasDerivWithinAt_outerP (z₁ := z₁) (lam := lam) (c₁₁L := c₁₁L) (c₁₁R := c₁₁R)
        hz₂ hLR hInt0 hcont hpos hcL hcR hne hx
      exact (((((hasDerivWithinAt_const x (Icc xL xR) φ₁L).fun_sub
        (hH.const_mul ((1 - lam) * (cL - cR) / (z₂ * (channelH h xR - channelH h xL))))).fun_add
        (hP.const_mul ((φL - φR) / (Real.log cL - Real.log cR)))).fun_sub
        ((hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
          (outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R /
            (channelH h xR - channelH h xL)))).congr
        (fun _ _ ↦ by simp only [outerPhi1_def]; field_simp [hz₂, hΔ, hsub])
        (by simp only [outerPhi1_def]; field_simp [hz₂, hΔ, hsub])).congr_deriv
        (by rw [hT0, hI0, hI1]; simp only [id_eq]
            field_simp [hz₁, hz₂, hz12, hΔ, hlog, (hpos x hx).ne',
              (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne']; ring)
    · have hH := (hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)
      exact ((((hasDerivWithinAt_const x (Icc xL xR) c₁₁L).fun_add
        ((((hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx).pow 2).sub_const
          (cL ^ 2)).const_mul ((lam * z₁ - z₂) / z₂))).fun_sub
        ((hH.div_const (channelH h xR - channelH h xL)).mul_const
          (outerM z₁ z₂ lam cL cR c₁₁L c₁₁R))).congr
        (fun _ _ ↦ by simp only [outerC11_def, Pi.pow_apply])
        (by simp only [outerC11_def, Pi.pow_apply])).congr_deriv
        (by rw [hT0, hT1]; simp only [id_eq]; field_simp [hz₂, hz12, hΔ, (hpos x hx).ne']; ring)
  · intro φ₁ c₁₁ J₁₁ J₂₁ τ hsol hφ1L hc11L hτL hφ1R hc11R
    have hτ := eqOn_id_of_deriv_one (fun x hx ↦ (hsol x hx).2.2) hτL
    have hc11Eq : ∀ x ∈ Icc xL xR,
        c₁₁ x = c₁₁L + (lam * z₁ - z₂) / z₂ * ((outerC10 h xL xR cL cR x) ^ 2 - cL ^ 2) +
          z₂ * totalFluxT J₁₁ J₂₁ / (z₁ - z₂) * (channelH h x - channelH h xL) := by
      have hd := eq_sub_of_hasDerivWithinAt_eq (fun x hx ↦ (hsol x hx).2.1) fun x hx ↦
        (((((hasDerivWithinAt_outerC10 cL cR hInt0 hcont hpos hΔ hx).pow 2).sub_const
          (cL ^ 2)).const_mul ((lam * z₁ - z₂) / z₂)).fun_add
          (((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).const_mul
            (z₂ * totalFluxT J₁₁ J₂₁ / (z₁ - z₂)))).congr_deriv
          (by rw [hτ hx, hT0]; simp only [id_eq]
              field_simp [hz₂, hz12, hΔ, (hpos x hx).ne']; ring)
      intro x hx; have hx' := hd x hx
      simp only [Pi.pow_apply, outerC10_left, sub_self, mul_zero, add_zero, sub_zero] at hx'
      linarith
    have hT : totalFluxT J₁₁ J₂₁ =
        -(z₁ - z₂) * outerM z₁ z₂ lam cL cR c₁₁L c₁₁R / (z₂ * (channelH h xR - channelH h xL)) := by
      have hR := hc11Eq xR (right_mem_Icc.mpr hLR.le); rw [hc11R, outerC10_right hΔ] at hR
      rw [outerM_def]; field_simp [hz₂, hΔ]; field_simp [hz₂, hz12] at hR; linarith
    have hc11On : EqOn c₁₁ (outerC11 z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R) (Icc xL xR) :=
      fun x hx ↦ by rw [hc11Eq x hx, hT, outerC11_def]; field_simp [hz₂, hz12, hΔ]; ring
    have hφ1Eq : ∀ x ∈ Icc xL xR, φ₁ x = φ₁L -
        (1 - lam) * (cL - cR) * (channelH h x - channelH h xL) /
          (z₂ * (channelH h xR - channelH h xL)) +
        (φL - φR) / (Real.log cL - Real.log cR) * outerP z₁ z₂ lam h xL xR cL cR c₁₁L c₁₁R x -
        currentI z₁ z₂ J₁₁ J₂₁ / (z₁ * (z₁ - z₂)) * ((channelH h xR - channelH h xL) *
          (Real.log cL - Real.log (outerC10 h xL xR cL cR x)) / (cL - cR)) := by
      have hd := eq_sub_of_hasDerivWithinAt_eq (fun x hx ↦ (hsol x hx).1) fun x hx ↦
        (((((hasDerivWithinAt_channelH hInt0 hcont hpos hx).sub_const (channelH h xL)).const_mul
            (-((1 - lam) * (cL - cR) / (z₂ * (channelH h xR - channelH h xL))))).fun_add
          ((hasDerivWithinAt_outerP (z₁ := z₁) (lam := lam) hz₂ hLR hInt0 hcont hpos hcL hcR
            hne hx (c₁₁L := c₁₁L) (c₁₁R := c₁₁R)).const_mul
            ((φL - φR) / (Real.log cL - Real.log cR)))).fun_sub
          ((hasDerivWithinAt_prim1 hLR hInt0 hcont hpos hcL hcR hne hx).const_mul
            (currentI z₁ z₂ J₁₁ J₂₁ / (z₁ * (z₁ - z₂))))).congr_deriv
          (by rw [hτ hx, hc11On hx, hT0, hI0]; simp only [id_eq]
              field_simp [hz₁, hz₂, hz12, hΔ, hlog, (hpos x hx).ne',
                (outerC10_pos hLR hInt0 hcont hpos hcL hcR hx).ne']; ring)
      intro x hx; have hx' := hd x hx
      simp only [outerC10_left, outerP_left, sub_self, mul_zero, zero_div, add_zero,
        sub_zero] at hx'
      have hdiv : (1 - lam) * (cL - cR) * (channelH h x - channelH h xL) /
          (z₂ * (channelH h xR - channelH h xL)) = (1 - lam) * (cL - cR) /
            (z₂ * (channelH h xR - channelH h xL)) * (channelH h x - channelH h xL) := by ring
      linarith
    have hI : currentI z₁ z₂ J₁₁ J₂₁ = z₁ * (z₁ - z₂) *
        outerN z₁ z₂ lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R / (channelH h xR - channelH h xL) := by
      have hR := hφ1Eq xR (right_mem_Icc.mpr hLR.le); rw [hφ1R, outerC10_right hΔ, hPR] at hR
      rw [outerN_def]; field_simp [hΔ, hlog, hz₂, hsub]
      field_simp [hz₁, hz₂, hz12, hΔ, hsub, hlog] at hR; linarith
    obtain ⟨hJ1, hJ2⟩ := solve_fluxes hz₁₂ hT hI
    exact ⟨fun x hx ↦ by rw [hφ1Eq x hx, hI, outerPhi1_def]; field_simp [hz₁, hz12, hΔ, hsub],
      hc11On, by rw [hJ1, outerJ11_def]; field_simp [hz₂, hz12, hΔ]; ring,
      by rw [hJ2, outerJ21_def]; field_simp [hz₂, hz12, hΔ]; ring, hτ⟩

end OuterFirst

/-! ### Explicit `[0, a]` and `[b, 1]` first-order quantities (`M₀, N₀, P₀` and `M₂, N₂, P₂`) -/

/-- Left-subinterval first-order flux parameter $M_0$. -/
noncomputable def M0Val (z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a : ℝ) : ℝ :=
  c₁₀l * wFunc z₁ z₂ lam l₁ l₂ - c₁₀al * wFunc z₁ z₂ lam c₁₀a c₂₀a +
    (lam * z₁ - z₂) / z₂ * (c₁₀l ^ 2 - c₁₀al ^ 2) -
    c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂))

/-- Left-subinterval first-order current parameter $N_0$. -/
noncomputable def N0Val (z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al
    l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a : ℝ) : ℝ :=
  (c₁₀l - c₁₀al) / (Real.log c₁₀l - Real.log c₁₀al) *
    ((φ₁l - φ₁al) - (1 - lam) / z₂ * (c₁₀l - c₁₀al) +
      (φ₀l - φ₀al) / (c₁₀l - c₁₀al) * M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a -
      (wFunc z₁ z₂ lam l₁ l₂ - wFunc z₁ z₂ lam c₁₀a c₂₀a) /
        (Real.log c₁₀l - Real.log c₁₀al) * (φ₀l - φ₀al) +
      (φ₀l - φ₀al) / (Real.log c₁₀l - Real.log c₁₀al) *
        ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂)))

/-- Left-subinterval first-order potential-integral profile $P_0(x)$ on $[0, a]$. -/
noncomputable def P0Fun (z₁ z₂ lam : ℝ) (h : ℝ → ℝ)
    (a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x : ℝ) : ℝ :=
  (wFunc z₁ z₂ lam l₁ l₂ + (lam * z₁ - z₂) / z₂ * c₁₀l) *
      ((c₁₀l - outerC10 h 0 a c₁₀l c₁₀al x) / outerC10 h 0 a c₁₀l c₁₀al x) +
    (lam * z₁ - z₂) / z₂ * ((c₁₀l - c₁₀al) * channelH h x / channelH h a) -
    M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a * channelH h x /
      (channelH h a * outerC10 h 0 a c₁₀l c₁₀al x) +
    M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a *
      (Real.log c₁₀l - Real.log (outerC10 h 0 a c₁₀l c₁₀al x)) / (c₁₀l - c₁₀al)

/-- Definitional equation for `M0Val`. -/
lemma M0Val_def (z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a : ℝ) :
    M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a =
      c₁₀l * wFunc z₁ z₂ lam l₁ l₂ - c₁₀al * wFunc z₁ z₂ lam c₁₀a c₂₀a +
        (lam * z₁ - z₂) / z₂ * (c₁₀l ^ 2 - c₁₀al ^ 2) -
        c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂)) := by rfl

/-- Definitional equation for `N0Val`. -/
lemma N0Val_def (z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a : ℝ) :
    N0Val z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a =
      (c₁₀l - c₁₀al) / (Real.log c₁₀l - Real.log c₁₀al) *
        ((φ₁l - φ₁al) - (1 - lam) / z₂ * (c₁₀l - c₁₀al) +
          (φ₀l - φ₀al) / (c₁₀l - c₁₀al) * M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a -
          (wFunc z₁ z₂ lam l₁ l₂ - wFunc z₁ z₂ lam c₁₀a c₂₀a) /
            (Real.log c₁₀l - Real.log c₁₀al) * (φ₀l - φ₀al) +
          (φ₀l - φ₀al) / (Real.log c₁₀l - Real.log c₁₀al) *
            ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂))) := by rfl

/-- Definitional equation for `P0Fun`. -/
lemma P0Fun_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x : ℝ) :
    P0Fun z₁ z₂ lam h a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x =
      (wFunc z₁ z₂ lam l₁ l₂ + (lam * z₁ - z₂) / z₂ * c₁₀l) *
          ((c₁₀l - outerC10 h 0 a c₁₀l c₁₀al x) / outerC10 h 0 a c₁₀l c₁₀al x) +
        (lam * z₁ - z₂) / z₂ * ((c₁₀l - c₁₀al) * channelH h x / channelH h a) -
        M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a * channelH h x /
          (channelH h a * outerC10 h 0 a c₁₀l c₁₀al x) +
        M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a *
          (Real.log c₁₀l - Real.log (outerC10 h 0 a c₁₀l c₁₀al x)) / (c₁₀l - c₁₀al) := by rfl

section LeftFirst
variable {z₁ z₂ lam : ℝ} {h : ℝ → ℝ}
  {a φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al c₁₁l c₁₁al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x : ℝ}

/-- Equivalence of the two forms of $M_0$ under the $[0, a]$ boundary-layer relations. -/
theorem outerM_eq_M0Val
    (hc11l : c₁₁l = c₁₀l * (wFunc z₁ z₂ lam l₁ l₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀l))
    (hc11al : c₁₁al = c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀a c₂₀a + 2 * (lam * z₁ - z₂) / z₂ * c₁₀al)) :
    outerM z₁ z₂ lam c₁₀l c₁₀al c₁₁l c₁₁al =
      M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a := by
  rw [outerM_def, M0Val_def, hc11l, hc11al]; ring

/-- Identification of `outerN` with `N0Val` under the $[0, a]$ boundary-layer relations. -/
theorem outerN_eq_N0Val (hcL : c₁₀l ≠ 0) (hcR : c₁₀al ≠ 0)
    (hc11l : c₁₁l = c₁₀l * (wFunc z₁ z₂ lam l₁ l₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀l))
    (hc11al : c₁₁al = c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀a c₂₀a + 2 * (lam * z₁ - z₂) / z₂ * c₁₀al)) :
    outerN z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al c₁₁l c₁₁al =
      N0Val z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a := by
  rw [outerN_def, N0Val_def, outerM_eq_M0Val hc11l hc11al, hc11l, hc11al,
    mul_div_cancel_left₀ _ hcL, mul_div_cancel_left₀ _ hcR]; ring

/-- Identification of `outerP` on $[0, a]$ with `P0Fun`. -/
theorem outerP_eq_P0Fun (hcL : c₁₀l ≠ 0)
    (hc11l : c₁₁l = c₁₀l * (wFunc z₁ z₂ lam l₁ l₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀l))
    (hc11al : c₁₁al = c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀a c₂₀a + 2 * (lam * z₁ - z₂) / z₂ * c₁₀al)) :
    outerP z₁ z₂ lam h 0 a c₁₀l c₁₀al c₁₁l c₁₁al x =
      P0Fun z₁ z₂ lam h a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x := by
  rw [outerP_def, P0Fun_def, outerM_eq_M0Val hc11l hc11al, hc11l, mul_div_cancel_left₀ _ hcL]
  simp only [channelH_zero, sub_zero]; ring

/-- First-order outer slow boundary-value problem on $[0, a]$ in terms of $M_0, N_0, P_0$. -/
theorem lemma_1slow1st_existsUnique (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂) (ha : 0 < a)
    (hcont : ContinuousOn h (Icc 0 a)) (hpos : ∀ y ∈ Icc 0 a, 0 < h y)
    (hcL : 0 < c₁₀l) (hcR : 0 < c₁₀al) (hne : c₁₀l ≠ c₁₀al)
    (hc11l : c₁₁l = c₁₀l * (wFunc z₁ z₂ lam l₁ l₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀l))
    (hc11al : c₁₁al = c₁₀al * ((z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀a c₂₀a + 2 * (lam * z₁ - z₂) / z₂ * c₁₀al)) :
    let M₀ := M0Val z₁ z₂ lam c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a
    let N₀ := N0Val z₁ z₂ lam φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a
    let φ₁Star : ℝ → ℝ := fun x ↦
      φ₁l - (1 - lam) * (c₁₀l - c₁₀al) * channelH h x / (z₂ * channelH h a) +
        (φ₀l - φ₀al) / (Real.log c₁₀l - Real.log c₁₀al) *
          P0Fun z₁ z₂ lam h a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a x -
        (Real.log c₁₀l - Real.log (outerC10 h 0 a c₁₀l c₁₀al x)) / (c₁₀l - c₁₀al) * N₀
    let c₁₁Star : ℝ → ℝ := fun x ↦ c₁₁l + (lam * z₁ - z₂) / z₂ *
      ((outerC10 h 0 a c₁₀l c₁₀al x) ^ 2 - c₁₀l ^ 2) - channelH h x / channelH h a * M₀
    let J₁₁Star : ℝ := (M₀ + z₁ * N₀) / channelH h a
    let J₂₁Star : ℝ := -(z₁ / z₂) * ((M₀ + z₂ * N₀) / channelH h a)
    (IsOuterSlowFirstSol z₁ z₂ lam h 0 a (outerC10 h 0 a c₁₀l c₁₀al)
        (outerJ10 z₁ h 0 a φ₀l φ₀al c₁₀l c₁₀al) (outerJ20 z₁ z₂ h 0 a φ₀l φ₀al c₁₀l c₁₀al)
        φ₁Star c₁₁Star J₁₁Star J₂₁Star id ∧
      φ₁Star 0 = φ₁l ∧ c₁₁Star 0 = c₁₁l ∧ φ₁Star a = φ₁al ∧ c₁₁Star a = c₁₁al) ∧
    (∀ φ₁ c₁₁ J₁₁ J₂₁ τ,
      IsOuterSlowFirstSol z₁ z₂ lam h 0 a (outerC10 h 0 a c₁₀l c₁₀al)
        (outerJ10 z₁ h 0 a φ₀l φ₀al c₁₀l c₁₀al) (outerJ20 z₁ z₂ h 0 a φ₀l φ₀al c₁₀l c₁₀al)
        φ₁ c₁₁ J₁₁ J₂₁ τ →
      φ₁ 0 = φ₁l → c₁₁ 0 = c₁₁l → τ 0 = 0 → φ₁ a = φ₁al → c₁₁ a = c₁₁al →
      EqOn φ₁ φ₁Star (Icc 0 a) ∧ EqOn c₁₁ c₁₁Star (Icc 0 a) ∧
      J₁₁ = J₁₁Star ∧ J₂₁ = J₂₁Star ∧ EqOn τ id (Icc 0 a)) := by
  have hmain := outerSlowFirst_existsUnique (lam := lam) hz₁ hz₂ hz₁₂ ha IntervalIntegrable.refl
    hcont hpos hcL hcR hne (φL := φ₀l) (φR := φ₀al) (φ₁L := φ₁l) (φ₁R := φ₁al)
    (c₁₁L := c₁₁l) (c₁₁R := c₁₁al)
  have hM := outerM_eq_M0Val hc11l hc11al
  have hN := outerN_eq_N0Val (φ₀l := φ₀l) (φ₀al := φ₀al) (φ₁l := φ₁l) (φ₁al := φ₁al)
    hcL.ne' hcR.ne' hc11l hc11al
  have hP : outerP z₁ z₂ lam h 0 a c₁₀l c₁₀al c₁₁l c₁₁al =
      P0Fun z₁ z₂ lam h a c₁₀l c₁₀al l₁ l₂ c₁₀a c₂₀a c₁₁a c₂₁a :=
    funext fun _ ↦ outerP_eq_P0Fun hcL.ne' hc11l hc11al
  intro M₀ N₀ φ₁Star c₁₁Star J₁₁Star J₂₁Star
  have hφ : outerPhi1 z₁ z₂ lam h 0 a φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al c₁₁l c₁₁al = φ₁Star := by
    ext y; simp only [outerPhi1_def, φ₁Star, hP, hN, N₀, channelH_zero, sub_zero]
  have hc : outerC11 z₁ z₂ lam h 0 a c₁₀l c₁₀al c₁₁l c₁₁al = c₁₁Star := by
    ext y; simp only [outerC11_def, c₁₁Star, hM, M₀, channelH_zero, sub_zero]
  have hJ1 : outerJ11 z₁ z₂ lam h 0 a φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al c₁₁l c₁₁al = J₁₁Star := by
    simp only [outerJ11_def, J₁₁Star, hM, hN, M₀, N₀, channelH_zero, sub_zero]
  have hJ2 : outerJ21 z₁ z₂ lam h 0 a φ₀l φ₀al c₁₀l c₁₀al φ₁l φ₁al c₁₁l c₁₁al = J₂₁Star := by
    simp only [outerJ21_def, J₂₁Star, hM, hN, M₀, N₀, channelH_zero, sub_zero]
  rwa [hφ, hc, hJ1, hJ2] at hmain

end LeftFirst

/-- Right-subinterval first-order flux parameter $M_2$. -/
noncomputable def M2Val (z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ : ℝ) : ℝ :=
  c₁₀br * wFunc z₁ z₂ lam c₁₀b c₂₀b - c₁₀r * wFunc z₁ z₂ lam r₁ r₂ +
    (lam * z₁ - z₂) / z₂ * (c₁₀br ^ 2 - c₁₀r ^ 2) +
    c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂))

/-- Right-subinterval first-order current parameter $N_2$. -/
noncomputable def N2Val (z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r
    c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ : ℝ) : ℝ :=
  (c₁₀br - c₁₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
    ((φ₁br - φ₁r) - (1 - lam) / z₂ * (c₁₀br - c₁₀r) +
      (φ₀br - φ₀r) / (c₁₀br - c₁₀r) * M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ -
      (wFunc z₁ z₂ lam c₁₀b c₂₀b - wFunc z₁ z₂ lam r₁ r₂) /
        (Real.log c₁₀br - Real.log c₁₀r) * (φ₀br - φ₀r) -
      (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
        ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂)))

/-- Right-subinterval first-order potential-integral profile $P_2(x)$ on $[b, 1]$. -/
noncomputable def P2Fun (z₁ z₂ lam : ℝ) (h : ℝ → ℝ)
    (b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x : ℝ) : ℝ :=
  ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) + wFunc z₁ z₂ lam c₁₀b c₂₀b +
      (lam * z₁ - z₂) / z₂ * c₁₀br) *
      ((c₁₀br - outerC10 h b 1 c₁₀br c₁₀r x) / outerC10 h b 1 c₁₀br c₁₀r x) +
    (lam * z₁ - z₂) / z₂ *
      ((channelH h x - channelH h b) / (channelH h 1 - channelH h b)) * (c₁₀br - c₁₀r) -
    M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ * (channelH h x - channelH h b) /
      ((channelH h 1 - channelH h b) * outerC10 h b 1 c₁₀br c₁₀r x) +
    M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ *
      (Real.log c₁₀br - Real.log (outerC10 h b 1 c₁₀br c₁₀r x)) / (c₁₀br - c₁₀r)

/-- Definitional equation for `M2Val`. -/
lemma M2Val_def (z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ : ℝ) :
    M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ =
      c₁₀br * wFunc z₁ z₂ lam c₁₀b c₂₀b - c₁₀r * wFunc z₁ z₂ lam r₁ r₂ +
        (lam * z₁ - z₂) / z₂ * (c₁₀br ^ 2 - c₁₀r ^ 2) +
        c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂)) := by rfl

/-- Definitional equation for `N2Val`. -/
lemma N2Val_def (z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ : ℝ) :
    N2Val z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ =
      (c₁₀br - c₁₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
        ((φ₁br - φ₁r) - (1 - lam) / z₂ * (c₁₀br - c₁₀r) +
          (φ₀br - φ₀r) / (c₁₀br - c₁₀r) * M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ -
          (wFunc z₁ z₂ lam c₁₀b c₂₀b - wFunc z₁ z₂ lam r₁ r₂) /
            (Real.log c₁₀br - Real.log c₁₀r) * (φ₀br - φ₀r) -
          (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
            ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂))) := by rfl

/-- Definitional equation for `P2Fun`. -/
lemma P2Fun_def (z₁ z₂ lam : ℝ) (h : ℝ → ℝ) (b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x : ℝ) :
    P2Fun z₁ z₂ lam h b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x =
      ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) + wFunc z₁ z₂ lam c₁₀b c₂₀b +
          (lam * z₁ - z₂) / z₂ * c₁₀br) *
          ((c₁₀br - outerC10 h b 1 c₁₀br c₁₀r x) / outerC10 h b 1 c₁₀br c₁₀r x) +
        (lam * z₁ - z₂) / z₂ *
          ((channelH h x - channelH h b) / (channelH h 1 - channelH h b)) * (c₁₀br - c₁₀r) -
        M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ * (channelH h x - channelH h b) /
          ((channelH h 1 - channelH h b) * outerC10 h b 1 c₁₀br c₁₀r x) +
        M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ *
          (Real.log c₁₀br - Real.log (outerC10 h b 1 c₁₀br c₁₀r x)) / (c₁₀br - c₁₀r) := by rfl

section RightFirst
variable {z₁ z₂ lam : ℝ} {h : ℝ → ℝ}
  {b φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₁br c₁₁r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x : ℝ}

/-- Equivalence of the two forms of $M_2$ under the $[b, 1]$ boundary-layer relations. -/
theorem outerM_eq_M2Val
    (hc11br : c₁₁br = c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀b c₂₀b + 2 * (lam * z₁ - z₂) / z₂ * c₁₀br))
    (hc11r : c₁₁r = c₁₀r * (wFunc z₁ z₂ lam r₁ r₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀r)) :
    outerM z₁ z₂ lam c₁₀br c₁₀r c₁₁br c₁₁r =
      M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ := by
  rw [outerM_def, M2Val_def, hc11br, hc11r]; ring

/-- Identification of `outerN` with `N2Val` under the $[b, 1]$ boundary-layer relations. -/
theorem outerN_eq_N2Val (hcL : c₁₀br ≠ 0) (hcR : c₁₀r ≠ 0)
    (hc11br : c₁₁br = c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀b c₂₀b + 2 * (lam * z₁ - z₂) / z₂ * c₁₀br))
    (hc11r : c₁₁r = c₁₀r * (wFunc z₁ z₂ lam r₁ r₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀r)) :
    outerN z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₁br c₁₁r =
      N2Val z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ := by
  rw [outerN_def, N2Val_def, outerM_eq_M2Val hc11br hc11r, hc11br, hc11r,
    mul_div_cancel_left₀ _ hcL, mul_div_cancel_left₀ _ hcR]; ring

/-- Identification of `outerP` on $[b, 1]$ with `P2Fun`. -/
theorem outerP_eq_P2Fun (hcL : c₁₀br ≠ 0)
    (hc11br : c₁₁br = c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀b c₂₀b + 2 * (lam * z₁ - z₂) / z₂ * c₁₀br))
    (hc11r : c₁₁r = c₁₀r * (wFunc z₁ z₂ lam r₁ r₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀r)) :
    outerP z₁ z₂ lam h b 1 c₁₀br c₁₀r c₁₁br c₁₁r x =
      P2Fun z₁ z₂ lam h b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x := by
  rw [outerP_def, P2Fun_def, outerM_eq_M2Val hc11br hc11r, hc11br, mul_div_cancel_left₀ _ hcL]; ring

/-- First-order outer slow boundary-value problem on $[b, 1]$ in terms of $M_2, N_2, P_2$. -/
theorem lemma_3slow1st_existsUnique (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁₂ : z₁ ≠ z₂)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hcont : ContinuousOn h (Icc 0 1)) (hpos : ∀ y ∈ Icc 0 1, 0 < h y)
    (hcL : 0 < c₁₀br) (hcR : 0 < c₁₀r) (hne : c₁₀br ≠ c₁₀r)
    (hc11br : c₁₁br = c₁₀br * ((z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) / (z₁ - z₂) +
      wFunc z₁ z₂ lam c₁₀b c₂₀b + 2 * (lam * z₁ - z₂) / z₂ * c₁₀br))
    (hc11r : c₁₁r = c₁₀r * (wFunc z₁ z₂ lam r₁ r₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀r)) :
    let M₂ := M2Val z₁ z₂ lam c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂
    let N₂ := N2Val z₁ z₂ lam φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂
    let φ₁Star : ℝ → ℝ := fun x ↦
      φ₁br - (1 - lam) * (c₁₀br - c₁₀r) / z₂ *
          ((channelH h x - channelH h b) / (channelH h 1 - channelH h b)) +
        (φ₀br - φ₀r) / (Real.log c₁₀br - Real.log c₁₀r) *
          P2Fun z₁ z₂ lam h b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ x -
        (Real.log c₁₀br - Real.log (outerC10 h b 1 c₁₀br c₁₀r x)) / (c₁₀br - c₁₀r) * N₂
    let c₁₁Star : ℝ → ℝ := fun x ↦ c₁₁br + (lam * z₁ - z₂) / z₂ *
      ((outerC10 h b 1 c₁₀br c₁₀r x) ^ 2 - c₁₀br ^ 2) -
      (channelH h x - channelH h b) / (channelH h 1 - channelH h b) * M₂
    let J₁₁Star : ℝ := (M₂ + z₁ * N₂) / (channelH h 1 - channelH h b)
    let J₂₁Star : ℝ := -(z₁ / z₂) * ((M₂ + z₂ * N₂) / (channelH h 1 - channelH h b))
    (IsOuterSlowFirstSol z₁ z₂ lam h b 1 (outerC10 h b 1 c₁₀br c₁₀r)
        (outerJ10 z₁ h b 1 φ₀br φ₀r c₁₀br c₁₀r) (outerJ20 z₁ z₂ h b 1 φ₀br φ₀r c₁₀br c₁₀r)
        φ₁Star c₁₁Star J₁₁Star J₂₁Star id ∧
      φ₁Star b = φ₁br ∧ c₁₁Star b = c₁₁br ∧ φ₁Star 1 = φ₁r ∧ c₁₁Star 1 = c₁₁r) ∧
    (∀ φ₁ c₁₁ J₁₁ J₂₁ τ,
      IsOuterSlowFirstSol z₁ z₂ lam h b 1 (outerC10 h b 1 c₁₀br c₁₀r)
        (outerJ10 z₁ h b 1 φ₀br φ₀r c₁₀br c₁₀r) (outerJ20 z₁ z₂ h b 1 φ₀br φ₀r c₁₀br c₁₀r)
        φ₁ c₁₁ J₁₁ J₂₁ τ →
      φ₁ b = φ₁br → c₁₁ b = c₁₁br → τ b = b → φ₁ 1 = φ₁r → c₁₁ 1 = c₁₁r →
      EqOn φ₁ φ₁Star (Icc b 1) ∧ EqOn c₁₁ c₁₁Star (Icc b 1) ∧
      J₁₁ = J₁₁Star ∧ J₂₁ = J₂₁Star ∧ EqOn τ id (Icc b 1)) := by
  have hsub : Icc b 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hb0
  have hInt0 : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 b :=
    ((inv_h_continuousOn hcont hpos).mono (Icc_subset_Icc_right hb1.le)).intervalIntegrable_of_Icc
      hb0
  have hΔ := (channelH_sub_pos hb1 hInt0 (hcont.mono hsub) fun y hy ↦ hpos y (hsub hy)).ne'
  have hmain := outerSlowFirst_existsUnique (lam := lam) hz₁ hz₂ hz₁₂ hb1 hInt0
    (hcont.mono hsub) (fun y hy ↦ hpos y (hsub hy)) hcL hcR hne (φL := φ₀br) (φR := φ₀r)
    (φ₁L := φ₁br) (φ₁R := φ₁r) (c₁₁L := c₁₁br) (c₁₁R := c₁₁r)
  have hM := outerM_eq_M2Val hc11br hc11r
  have hN := outerN_eq_N2Val (φ₀br := φ₀br) (φ₀r := φ₀r) (φ₁br := φ₁br) (φ₁r := φ₁r)
    hcL.ne' hcR.ne' hc11br hc11r
  have hP : outerP z₁ z₂ lam h b 1 c₁₀br c₁₀r c₁₁br c₁₁r =
      P2Fun z₁ z₂ lam h b c₁₀br c₁₀r c₁₀b c₂₀b c₁₁b c₂₁b r₁ r₂ :=
    funext fun _ ↦ outerP_eq_P2Fun hcL.ne' hc11br hc11r
  intro M₂ N₂ φ₁Star c₁₁Star J₁₁Star J₂₁Star
  have hφ : outerPhi1 z₁ z₂ lam h b 1 φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₁br c₁₁r = φ₁Star := by
    ext y; simp only [outerPhi1_def, φ₁Star, hP, hN, N₂]; field_simp [hz₂, hΔ]
  have hc : outerC11 z₁ z₂ lam h b 1 c₁₀br c₁₀r c₁₁br c₁₁r = c₁₁Star := by
    ext y; simp only [outerC11_def, c₁₁Star, hM, M₂]
  have hJ1 : outerJ11 z₁ z₂ lam h b 1 φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₁br c₁₁r = J₁₁Star := by
    simp only [outerJ11_def, J₁₁Star, hM, hN, M₂, N₂]
  have hJ2 : outerJ21 z₁ z₂ lam h b 1 φ₀br φ₀r c₁₀br c₁₀r φ₁br φ₁r c₁₁br c₁₁r = J₂₁Star := by
    simp only [outerJ21_def, J₂₁Star, hM, hN, M₂, N₂]
  rwa [hφ, hc, hJ1, hJ2] at hmain

end RightFirst

end Papers.arxiv_2203_09113
