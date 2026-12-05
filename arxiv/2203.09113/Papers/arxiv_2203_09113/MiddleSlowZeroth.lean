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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Middle-Layer Slow System: Zeroth-Order Solution and Exact Integrals

Limiting slow dynamics on the charged subinterval $[a, b]$ ($Q \neq 0$) for the 1D local
hard-sphere Poisson–Nernst–Planck model (`arXiv:2203.09113v1`, Section 3).

## Main declarations

* `f1_on_Z2`, `g1_on_Z2`, `z1_g1_add_z2_g2_on_Z2`, `hasDerivAt_f1_on_Z2`, `hasDerivAt_g1_on_Z2`,
  `hasDerivAt_z1_g1_add_z2_g2_on_Z2`, `remark_midC11_deriv_eq`: $d$-expansions on $\mathscr{Z}_2$
  and algebraic identity for $\dot{c}_{11}$.
* `IsMidSlowZeroRescaledSol`, `IsMidSlowZeroSol`, `midT0`, `midPhi0`, `midC10`, `midSigma`,
  `midSigmaInt`, `f1Exp`, `f2Exp`, `midTimeFunc`, `lemma_LemM0th_existsUnique`,
  `isMidSlowZero_of_rescaled`: zeroth-order slow systems, unique crossing time $y^* > 0$,
  existence/uniqueness on $[a, b]$, and reparameterization bridge.
* `midIntZ0`, `midSz`, `midS1`–`midS5`, `hasDerivAt_midIntZ0`–`hasDerivAt_midS5`,
  `integral_Z0_eq`–`integral_S5_eq`, `midSigma_eq_exp`: exact middle-layer integrals.

## Source correspondence

* `arXiv:2203.09113v1`, `main.tex`, lines 916–1097 & 1579:
  * Lines 962–968: `f1_on_Z2`, `g1_on_Z2`, `z1_g1_add_z2_g2_on_Z2`, `hasDerivAt_*_on_Z2`
  * `\eqref{Mzeroth}`, `\eqref{Mfirst}`, Remark (lines 991–1002): `IsMidSlowZeroSol`,
    `remark_midC11_deriv_eq`
  * `\eqref{2sB:1}`,  (lines 1010–1041): `IsMidSlowZeroRescaledSol`, `midT0`,
    `midPhi0`, `midC10`, `midSigmaInt`, `integral_midSigma_eq`, `lemma_LemM0th_existsUnique`,
    `isMidSlowZero_of_rescaled`
  * `\eqref{Int-Z}`, `\eqref{Sz}`, `\eqref{S-integ}`, Remark (lines 1078–1096), line 1579:
    `midSigma`, `midSigma_eq_exp`, `midIntZ0`, `midSz`, `midS1`–`midS5`, `hasDerivAt_*`,
    `integral_*_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09113

open MeasureTheory Filter Topology

private lemma exp_sub_one_ne_zero {w : ℝ} (hw : w ≠ 0) : Real.exp w - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hw (Real.exp_injective (by simpa using h))

private lemma eq_of_hasDerivWithinAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f y = f x := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ 0) (C := 0)
    hf (fun _ _ ↦ by simp) (convex_Icc a b) hx hy
  simpa [sub_eq_zero] using h

private lemma sigmaVal_pos_of_convex {z₁ z₂ Q c₁₀am c₁₀bm c θ : ℝ}
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am) (hσb : 0 < sigmaVal z₁ z₂ Q c₁₀bm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : c = (1 - θ) * c₁₀am + θ * c₁₀bm) :
    0 < sigmaVal z₁ z₂ Q c := by
  have hσc : sigmaVal z₁ z₂ Q c =
      (1 - θ) * sigmaVal z₁ z₂ Q c₁₀am + θ * sigmaVal z₁ z₂ Q c₁₀bm := by
    rw [hc]; simp only [sigmaVal_apply]; ring
  rw [hσc]
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) hσa.le, mul_pos hpos hσb]

private lemma int_eq_of_hasDerivAt {F f : ℝ → ℝ} {y : ℝ}
    (hF0 : F 0 = 0) (hd : ∀ s, HasDerivAt F (f s) s) (hc : Continuous f) :
    ∫ s in (0 : ℝ)..y, f s = F y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable 0 y),
    hF0, sub_zero]

private lemma int_eq_of_hasDerivAt_Icc {F f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (hF0 : F 0 = 0)
    (hd : ∀ s ∈ Set.Icc 0 y, HasDerivAt F (f s) s) (hc : ContinuousOn f (Set.Icc 0 y)) :
    ∫ s in (0 : ℝ)..y, f s = F y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd s (Set.uIcc_of_le hy ▸ hs))
    (hc.intervalIntegrable_of_Icc hy), hF0, sub_zero]

/-! ### Algebraic $d$-expansions on $\mathscr{Z}_2$ and Remark on $\dot{c}_{11}$ -/

/-- Exact polynomial expansion of $f_1(c_1, -(z_1 c_1 + Q)/z_2; d, \lambda d)$
on $\mathscr{Z}_2$. -/
theorem f1_on_Z2 {z₁ z₂ lam Q c₁ d : ℝ} (hz₂ : z₂ ≠ 0) :
    f1 z₁ z₂ lam c₁ (-(z₁ * c₁ + Q) / z₂) d =
      z₁ * c₁ + ((lam - 1) * z₁ * c₁ ^ 2 + (1 + lam) * c₁ * Q) * d -
        (c₁ - lam ^ 2 * (z₁ * c₁ + Q) / z₂) * Q * c₁ * d ^ 2 := by
  rw [f1_def]; field_simp [hz₂]; ring

/-- Exact polynomial expansion of $g_1$ on $\mathscr{Z}_2$. -/
theorem g1_on_Z2 (z₁ z₂ lam Q c₁ J₁ J₂ d : ℝ) :
    g1 lam c₁ (-(z₁ * c₁ + Q) / z₂) J₁ J₂ d =
      J₁ - c₁ * (totalFluxT J₁ J₂ + weightedFlux lam J₁ J₂) * d +
        (c₁ - lam ^ 2 * (z₁ * c₁ + Q) / z₂) * totalFluxT J₁ J₂ * c₁ * d ^ 2 := by
  rw [g1_def]; simp only [totalFluxT_apply, weightedFlux_apply]; ring

/-- Exact polynomial expansion of $z_1 g_1 + z_2 g_2$ on $\mathscr{Z}_2$. -/
theorem z1_g1_add_z2_g2_on_Z2 {z₁ z₂ lam Q c₁ J₁ J₂ d : ℝ} (hz₂ : z₂ ≠ 0) :
    z₁ * g1 lam c₁ (-(z₁ * c₁ + Q) / z₂) J₁ J₂ d +
      z₂ * g2 lam c₁ (-(z₁ * c₁ + Q) / z₂) J₁ J₂ d =
      currentI z₁ z₂ J₁ J₂ +
        (((lam - 1) * z₁ * c₁ + lam * Q) * totalFluxT J₁ J₂ + weightedFlux lam J₁ J₂ * Q) * d -
        (c₁ - lam ^ 2 * (z₁ * c₁ + Q) / z₂) * totalFluxT J₁ J₂ * Q * d ^ 2 := by
  rw [g1_def, g2_def]; simp only [currentI_apply, totalFluxT_apply, weightedFlux_apply]
  field_simp [hz₂]; ring

/-- First-order $d$-expansion derivative of $f_1$ at $d = 0$ on $\mathscr{Z}_2$. -/
theorem hasDerivAt_f1_on_Z2 {z₁ z₂ lam Q c₁₀ c₁₁ : ℝ} {c₁ : ℝ → ℝ} (hz₂ : z₂ ≠ 0)
    (hc₁0 : c₁ 0 = c₁₀) (hc₁ : HasDerivAt c₁ c₁₁ 0) :
    HasDerivAt (fun d ↦ f1 z₁ z₂ lam (c₁ d) (-(z₁ * c₁ d + Q) / z₂) d)
      (z₁ * c₁₁ + (lam - 1) * z₁ * c₁₀ ^ 2 + (1 + lam) * c₁₀ * Q) 0 := by
  simp only [f1_on_Z2 hz₂]
  have ha := ((hc₁.fun_pow 2).const_mul ((lam - 1) * z₁)).fun_add
    ((hc₁.const_mul (1 + lam)).mul_const Q)
  have hi := hc₁.fun_sub ((((hc₁.const_mul z₁).add_const Q).const_mul (lam ^ 2)).div_const z₂)
  convert ((hc₁.const_mul z₁).fun_add (ha.fun_mul (hasDerivAt_id' 0))).fun_sub
    (((hi.mul_const Q).fun_mul hc₁).fun_mul (hasDerivAt_pow 2 0)) using 1
  rw [hc₁0]; ring

/-- First-order $d$-expansion derivative of $g_1$ at $d = 0$ on $\mathscr{Z}_2$. -/
theorem hasDerivAt_g1_on_Z2 {z₁ z₂ lam Q c₁₀ c₁₁ J₁₀ J₁₁ J₂₀ J₂₁ : ℝ} {c₁ J₁ J₂ : ℝ → ℝ}
    (hc₁0 : c₁ 0 = c₁₀) (hJ₁0 : J₁ 0 = J₁₀) (hJ₂0 : J₂ 0 = J₂₀)
    (hc₁ : HasDerivAt c₁ c₁₁ 0) (hJ₁ : HasDerivAt J₁ J₁₁ 0) (hJ₂ : HasDerivAt J₂ J₂₁ 0) :
    HasDerivAt (fun d ↦ g1 lam (c₁ d) (-(z₁ * c₁ d + Q) / z₂) (J₁ d) (J₂ d) d)
      (J₁₁ - c₁₀ * (totalFluxT J₁₀ J₂₀ + weightedFlux lam J₁₀ J₂₀)) 0 := by
  simp only [g1_on_Z2 z₁ z₂, totalFluxT_apply, weightedFlux_apply]
  have hT := hJ₁.fun_add hJ₂; have hL := hJ₁.fun_add (hJ₂.const_mul lam)
  have hi := hc₁.fun_sub ((((hc₁.const_mul z₁).add_const Q).const_mul (lam ^ 2)).div_const z₂)
  convert (hJ₁.fun_sub ((hc₁.fun_mul (hT.fun_add hL)).fun_mul (hasDerivAt_id' 0))).fun_add
    (((hi.fun_mul hT).fun_mul hc₁).fun_mul (hasDerivAt_pow 2 0)) using 1
  rw [hc₁0, hJ₁0, hJ₂0]; ring

/-- First-order $d$-expansion derivative of $z_1 g_1 + z_2 g_2$ at $d = 0$ on $\mathscr{Z}_2$. -/
theorem hasDerivAt_z1_g1_add_z2_g2_on_Z2 {z₁ z₂ lam Q c₁₀ c₁₁ J₁₀ J₁₁ J₂₀ J₂₁ : ℝ}
    {c₁ J₁ J₂ : ℝ → ℝ} (hz₂ : z₂ ≠ 0)
    (hc₁0 : c₁ 0 = c₁₀) (hJ₁0 : J₁ 0 = J₁₀) (hJ₂0 : J₂ 0 = J₂₀)
    (hc₁ : HasDerivAt c₁ c₁₁ 0) (hJ₁ : HasDerivAt J₁ J₁₁ 0) (hJ₂ : HasDerivAt J₂ J₂₁ 0) :
    HasDerivAt
      (fun d ↦ z₁ * g1 lam (c₁ d) (-(z₁ * c₁ d + Q) / z₂) (J₁ d) (J₂ d) d +
        z₂ * g2 lam (c₁ d) (-(z₁ * c₁ d + Q) / z₂) (J₁ d) (J₂ d) d)
      (currentI z₁ z₂ J₁₁ J₂₁ +
        ((lam - 1) * z₁ * c₁₀ + lam * Q) * totalFluxT J₁₀ J₂₀ +
        weightedFlux lam J₁₀ J₂₀ * Q) 0 := by
  simp only [z1_g1_add_z2_g2_on_Z2 hz₂, currentI_apply, totalFluxT_apply, weightedFlux_apply]
  have hI := (hJ₁.const_mul z₁).fun_add (hJ₂.const_mul z₂)
  have hT := hJ₁.fun_add hJ₂; have hL := hJ₁.fun_add (hJ₂.const_mul lam)
  have h2 := ((((hc₁.const_mul ((lam - 1) * z₁)).add_const (lam * Q)).fun_mul hT).fun_add
    (hL.mul_const Q)).fun_mul (hasDerivAt_id' 0)
  have hi := hc₁.fun_sub ((((hc₁.const_mul z₁).add_const Q).const_mul (lam ^ 2)).div_const z₂)
  convert (hI.fun_add h2).fun_sub
    (((hi.fun_mul hT).mul_const Q).fun_mul (hasDerivAt_pow 2 0)) using 1
  rw [hc₁0, hJ₁0, hJ₂0]; ring

/-- Algebraic equivalence between the expanded four-term expression for $\dot{c}_{11}$ and the
simplified first-order middle-layer slow right-hand side whenever $h \neq 0$ and $\sigma \neq 0$. -/
theorem remark_midC11_deriv_eq {z₁ z₂ lam Q c₁₀ c₁₁ J₁₀ J₂₀ J₁₁ J₂₁ hval : ℝ}
    (hh : hval ≠ 0) (hσ : sigmaVal z₁ z₂ Q c₁₀ ≠ 0) :
    let σ := sigmaVal z₁ z₂ Q c₁₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let I₁ := currentI z₁ z₂ J₁₁ J₂₁; let T₀ := totalFluxT J₁₀ J₂₀
    let T₁ := totalFluxT J₁₁ J₂₁; let Λ₀ := weightedFlux lam J₁₀ J₂₀
    z₁ * c₁₀ / (hval * σ) * (I₁ - ((1 - lam) * z₁ * c₁₀ - lam * Q) * T₀ + Λ₀ * Q) +
      I₀ / (hval * σ) * (z₁ * c₁₁ - (1 - lam) * z₁ * c₁₀ ^ 2 + (1 + lam) * c₁₀ * Q) -
      1 / (hval * σ) * (z₁ * (z₁ - z₂) * c₁₀ - z₂ * Q) * (J₁₁ - c₁₀ * (T₀ + Λ₀)) -
      z₁ * c₁₀ * I₀ / (hval * σ ^ 2) *
        (z₁ * c₁₁ * (z₁ - z₂) + 2 * (1 - lam) * z₁ * c₁₀ * Q - 2 * lam * Q ^ 2) =
    (2 * (lam * z₁ - z₂) * z₁ * c₁₀ ^ 2 * T₀ + z₁ * z₂ * c₁₀ * T₁) / (hval * σ) +
      (2 * lam * z₁ * c₁₀ * T₀ + 2 * (z₁ - z₂) * c₁₀ * J₁₀ + z₂ * J₁₁) / (hval * σ) * Q -
      I₀ * Q / (hval * σ ^ 2) *
        (z₁ * z₂ * c₁₁ + z₁ * c₁₀ * (2 * (1 - lam) * z₁ * c₁₀ - 2 * lam * Q)) := by
  dsimp only; set σ := sigmaVal z₁ z₂ Q c₁₀ with hσ_def
  field_simp [hh, hσ, pow_ne_zero 2 hσ]
  rw [hσ_def]; simp only [sigmaVal_apply, currentI_apply, totalFluxT_apply, weightedFlux_apply]
  ring

/-! ### Rescaled and original zeroth-order slow systems and explicit formulas -/

/-- A rescaled zeroth-order middle-layer slow solution $(\phi_0, c_{10}, J_{10}, J_{20}, \tau)$
on $[0, y^*]$. -/
def IsMidSlowZeroRescaledSol (z₁ z₂ Q : ℝ) (h : ℝ → ℝ) (yStar : ℝ)
    (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ y ∈ Set.Icc 0 yStar,
    HasDerivWithinAt φ₀ (-currentI z₁ z₂ J₁₀ J₂₀) (Set.Icc 0 yStar) y ∧
    HasDerivWithinAt c₁₀ (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * c₁₀ y + z₂ * Q * J₁₀)
      (Set.Icc 0 yStar) y ∧
    HasDerivWithinAt τ (h (τ y) * sigmaVal z₁ z₂ Q (c₁₀ y)) (Set.Icc 0 yStar) y

/-- Characterization of `IsMidSlowZeroRescaledSol`. -/
lemma isMidSlowZeroRescaledSol_iff {z₁ z₂ Q : ℝ} {h : ℝ → ℝ} {yStar : ℝ}
    {φ₀ c₁₀ : ℝ → ℝ} {J₁₀ J₂₀ : ℝ} {τ : ℝ → ℝ} :
    IsMidSlowZeroRescaledSol z₁ z₂ Q h yStar φ₀ c₁₀ J₁₀ J₂₀ τ ↔
      ∀ y ∈ Set.Icc 0 yStar,
        HasDerivWithinAt φ₀ (-currentI z₁ z₂ J₁₀ J₂₀) (Set.Icc 0 yStar) y ∧
        HasDerivWithinAt c₁₀ (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * c₁₀ y + z₂ * Q * J₁₀)
          (Set.Icc 0 yStar) y ∧
        HasDerivWithinAt τ (h (τ y) * sigmaVal z₁ z₂ Q (c₁₀ y)) (Set.Icc 0 yStar) y := by rfl

/-- An unrescaled zeroth-order middle-layer slow solution on $[a, b]$. -/
def IsMidSlowZeroSol (z₁ z₂ Q : ℝ) (h : ℝ → ℝ) (a b : ℝ) (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b,
    HasDerivWithinAt φ₀
      (-currentI z₁ z₂ J₁₀ J₂₀ / (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x ∧
    HasDerivWithinAt c₁₀
      ((z₁ * z₂ * totalFluxT J₁₀ J₂₀ * c₁₀ x + z₂ * Q * J₁₀) /
        (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x

/-- Characterization of `IsMidSlowZeroSol`. -/
lemma isMidSlowZeroSol_iff {z₁ z₂ Q : ℝ} {h : ℝ → ℝ} {a b : ℝ} {φ₀ c₁₀ : ℝ → ℝ} {J₁₀ J₂₀ : ℝ} :
    IsMidSlowZeroSol z₁ z₂ Q h a b φ₀ c₁₀ J₁₀ J₂₀ ↔
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt φ₀
          (-currentI z₁ z₂ J₁₀ J₂₀ / (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x ∧
        HasDerivWithinAt c₁₀
          ((z₁ * z₂ * totalFluxT J₁₀ J₂₀ * c₁₀ x + z₂ * Q * J₁₀) /
            (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x := by rfl

/-- Explicit zeroth-order total flux $T_0$ across $[a, b]$. -/
noncomputable def midT0 (z₁ z₂ Q : ℝ) (h : ℝ → ℝ) (a b c₁₀am c₁₀bm φ₀am φ₀bm : ℝ) : ℝ :=
  -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) / (z₂ * (channelH h b - channelH h a))

/-- Definitional equation for `midT0`. -/
lemma midT0_def (z₁ z₂ Q : ℝ) (h : ℝ → ℝ) (a b c₁₀am c₁₀bm φ₀am φ₀bm : ℝ) :
    midT0 z₁ z₂ Q h a b c₁₀am c₁₀bm φ₀am φ₀bm =
      -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) /
        (z₂ * (channelH h b - channelH h a)) := by rfl

/-- Explicit zeroth-order rescaled potential profile $\phi_0(y) = \phi_0^{a,m} - I_0 y$. -/
def midPhi0 (φ₀am I₀ y : ℝ) : ℝ := φ₀am - I₀ * y
/-- Definitional equation for `midPhi0`. -/
lemma midPhi0_def (φ₀am I₀ y : ℝ) : midPhi0 φ₀am I₀ y = φ₀am - I₀ * y := by rfl
/-- Evaluation of `midPhi0` at $y = 0$. -/
@[simp] lemma midPhi0_zero (φ₀am I₀ : ℝ) : midPhi0 φ₀am I₀ 0 = φ₀am := by simp [midPhi0_def]

/-- Derivative of `midPhi0` with respect to $y$. -/
theorem hasDerivAt_midPhi0 (φ₀am I₀ y : ℝ) : HasDerivAt (midPhi0 φ₀am I₀) (-I₀) y := by
  unfold midPhi0
  simpa only [zero_sub] using (hasDerivAt_const y φ₀am).fun_sub (hasDerivAt_const_mul I₀)

section Profiles
variable (z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ)

/-- Explicit zeroth-order rescaled concentration profile $c_{10}(y)$. -/
noncomputable def midC10 (y : ℝ) : ℝ :=
  Real.exp (z₁ * z₂ * T₀ * y) * c₁₀am + J₁₀ * Q / (z₁ * T₀) * (Real.exp (z₁ * z₂ * T₀ * y) - 1)
/-- Definitional equation for `midC10`. -/
lemma midC10_def (y : ℝ) : midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y =
    Real.exp (z₁ * z₂ * T₀ * y) * c₁₀am +
      J₁₀ * Q / (z₁ * T₀) * (Real.exp (z₁ * z₂ * T₀ * y) - 1) := by rfl
/-- Evaluation of `midC10` at $y = 0$. -/
@[simp] lemma midC10_zero : midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ 0 = c₁₀am := by simp [midC10_def]

/-- Conductance denominator $\sigma(y) = \sigma(c_{10}(y))$ along `midC10`. -/
noncomputable def midSigma (y : ℝ) : ℝ := sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y)
/-- Definitional equation for `midSigma`. -/
lemma midSigma_def (y : ℝ) :
    midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y = sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y) := by rfl
/-- Evaluation of `midSigma` at $y = 0$. -/
@[simp] lemma midSigma_zero :
    midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ 0 = sigmaVal z₁ z₂ Q c₁₀am := by simp [midSigma_def]

/-- Closed-form antiderivative of $\sigma(c_{10}(s))$ vanishing at $y = 0$. -/
noncomputable def midSigmaInt (y : ℝ) : ℝ :=
  (z₁ - z₂) * c₁₀am / (z₂ * T₀) * (Real.exp (z₁ * z₂ * T₀ * y) - 1) +
    (z₁ - z₂) * J₁₀ * Q / T₀ * ((Real.exp (z₁ * z₂ * T₀ * y) - 1) / (z₁ * z₂ * T₀) - y) -
    z₂ * Q * y
/-- Definitional equation for `midSigmaInt`. -/
lemma midSigmaInt_def (y : ℝ) : midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ y =
    (z₁ - z₂) * c₁₀am / (z₂ * T₀) * (Real.exp (z₁ * z₂ * T₀ * y) - 1) +
      (z₁ - z₂) * J₁₀ * Q / T₀ * ((Real.exp (z₁ * z₂ * T₀ * y) - 1) / (z₁ * z₂ * T₀) - y) -
      z₂ * Q * y := by rfl
/-- Evaluation of `midSigmaInt` at $y = 0$. -/
@[simp] lemma midSigmaInt_zero : midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ 0 = 0 := by simp [midSigmaInt_def]

end Profiles

/-- Derivative of `midC10` with respect to $y$ whenever $z_1 \neq 0$ and $T_0 \neq 0$. -/
theorem hasDerivAt_midC10 {z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ} (hz₁ : z₁ ≠ 0) (hT₀ : T₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀)
      (z₁ * z₂ * T₀ * midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y + z₂ * Q * J₁₀) y := by
  unfold midC10
  have he := (hasDerivAt_const_mul (z₁ * z₂ * T₀) (x := y)).exp
  convert (he.mul_const c₁₀am).fun_add ((he.sub_const 1).const_mul (J₁₀ * Q / (z₁ * T₀))) using 1
  field_simp [hz₁, hT₀]; ring

/-- Exact exponential form of `midSigma` when $T_0 = J_{10} + J_{20} \neq 0$ and $z_1 \neq 0$. -/
theorem midSigma_eq_exp {z₁ z₂ Q c₁₀am J₁₀ J₂₀ : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y =
      ((z₁ - z₂) * (z₁ * c₁₀am * totalFluxT J₁₀ J₂₀ + J₁₀ * Q) *
          Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) -
        currentI z₁ z₂ J₁₀ J₂₀ * Q) / totalFluxT J₁₀ J₂₀ := by
  rw [midSigma_def, sigmaVal_apply, midC10_def]
  set T₀ := totalFluxT J₁₀ J₂₀ with hT₀_def
  field_simp [hz₁, hT₀]; rw [hT₀_def]; simp only [totalFluxT_apply, currentI_apply]; ring

/-- Derivative of `midSigma` with respect to $y$. -/
theorem hasDerivAt_midSigma {z₁ z₂ Q c₁₀am J₁₀ J₂₀ : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀))
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y +
        z₁ * z₂ * currentI z₁ z₂ J₁₀ J₂₀ * Q) y := by
  unfold midSigma; simp only [sigmaVal_apply]
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  convert (hc.const_mul ((z₁ - z₂) * z₁)).sub_const (z₂ * Q) using 1
  simp only [totalFluxT_apply, currentI_apply]; ring

/-- Strict positivity of `sigmaVal` along `midC10` on $[0, y^*]$. -/
theorem sigmaVal_midC10_pos {z₁ z₂ Q c₁₀am c₁₀bm J₁₀ T₀ yStar : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : T₀ ≠ 0) (hyStar : 0 < yStar)
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am) (hσb : 0 < sigmaVal z₁ z₂ Q c₁₀bm)
    (hbc : midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ yStar = c₁₀bm) :
    ∀ y ∈ Set.Icc 0 yStar, 0 < sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y) := by
  intro y hy
  set k := z₁ * z₂ * T₀ with hk_def
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hz₁ hz₂) hT₀
  have hexp := exp_sub_one_ne_zero (mul_ne_zero hk hyStar.ne')
  have hθ : 0 ≤ (Real.exp (k * y) - 1) / (Real.exp (k * yStar) - 1) ∧
      (Real.exp (k * y) - 1) / (Real.exp (k * yStar) - 1) ≤ 1 := by
    rcases lt_or_gt_of_ne hk with hkn | hkp
    · have hd : Real.exp (k * yStar) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hkn hyStar))
      exact ⟨div_nonneg_of_nonpos
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hkn.le hy.1)))
          hd.le,
        (div_le_iff_of_neg hd).mpr (by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.2 hkn.le)])⟩
    · have hd : 0 < Real.exp (k * yStar) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hkp hyStar))
      exact ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hkp.le hy.1))) hd.le,
        (div_le_one hd).mpr (sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hkp.le)) 1)⟩
  refine sigmaVal_pos_of_convex hσa hσb hθ.1 hθ.2 ?_
  rw [← hbc, midC10_def, midC10_def, ← hk_def]; field_simp [hexp]; ring

/-- Derivative of `midSigmaInt` equals `sigmaVal z₁ z₂ Q (midC10 ...)`. -/
theorem hasDerivAt_midSigmaInt {z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : T₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀)
      (sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y)) y := by
  unfold midSigmaInt
  have he := (hasDerivAt_const_mul (z₁ * z₂ * T₀) (x := y)).exp
  have h1 := (he.sub_const 1).const_mul ((z₁ - z₂) * c₁₀am / (z₂ * T₀))
  have h2 := (((he.sub_const 1).div_const (z₁ * z₂ * T₀)).fun_sub (hasDerivAt_id' y)).const_mul
    ((z₁ - z₂) * J₁₀ * Q / T₀)
  convert (h1.fun_add h2).fun_sub (hasDerivAt_const_mul (z₂ * Q)) using 1
  rw [sigmaVal_apply, midC10_def]; field_simp [hz₁, hz₂, hT₀]

private lemma continuous_midC10 (z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ) :
    Continuous (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀) := by
  unfold midC10
  have he : Continuous (fun s ↦ Real.exp (z₁ * z₂ * T₀ * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (he.mul continuous_const).add (continuous_const.mul (he.sub continuous_const))

private lemma continuous_midSigma (z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ) :
    Continuous (midSigma z₁ z₂ Q c₁₀am J₁₀ T₀) := by
  unfold midSigma; simp only [sigmaVal_apply]
  exact (continuous_const.mul (continuous_midC10 ..)).sub continuous_const

/-- Exact integral of $\sigma(c_{10}(s))$ over $[0, y]$. -/
theorem integral_midSigma_eq {z₁ z₂ Q c₁₀am J₁₀ T₀ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : T₀ ≠ 0) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ s) =
      midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ y :=
  int_eq_of_hasDerivAt (midSigmaInt_zero ..) (hasDerivAt_midSigmaInt hz₁ hz₂ hT₀)
    (continuous_midSigma ..)

/-! ### Auxiliary exponential functions and unique crossing time $y^* > 0$ -/

/-- Auxiliary exponential function $f_1(w) = \frac{w e^w}{e^w - 1} - 1$. -/
noncomputable def f1Exp (w : ℝ) : ℝ := w * Real.exp w / (Real.exp w - 1) - 1
/-- Auxiliary exponential function $f_2(w) = 1 - \frac{w}{e^w - 1}$. -/
noncomputable def f2Exp (w : ℝ) : ℝ := 1 - w / (Real.exp w - 1)
/-- Definitional equation for `f1Exp`. -/
lemma f1Exp_def (w : ℝ) : f1Exp w = w * Real.exp w / (Real.exp w - 1) - 1 := by rfl
/-- Definitional equation for `f2Exp`. -/
lemma f2Exp_def (w : ℝ) : f2Exp w = 1 - w / (Real.exp w - 1) := by rfl

/-- Symmetry identity $f_1(-w) = -f_2(w)$. -/
theorem f1Exp_neg (w : ℝ) : f1Exp (-w) = -f2Exp w := by
  rw [f1Exp_def, f2Exp_def]
  by_cases hw : w = 0
  · subst hw; simp
  · have h1 := exp_sub_one_ne_zero hw
    have h1' : 1 - Real.exp w ≠ 0 := fun h ↦ h1 (by linarith)
    have h2 := exp_sub_one_ne_zero (neg_ne_zero.mpr hw)
    rw [Real.exp_neg] at h2 ⊢; field_simp [h1, h1', h2, Real.exp_ne_zero w]; ring

/-- Symmetry identity $f_2(-w) = -f_1(w)$. -/
theorem f2Exp_neg (w : ℝ) : f2Exp (-w) = -f1Exp w := by
  have := f1Exp_neg (-w); rw [neg_neg] at this; linarith

/-- Derivative of `f2Exp` for $w \neq 0$. -/
theorem hasDerivAt_f2Exp {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt f2Exp ((w * Real.exp w - Real.exp w + 1) / (Real.exp w - 1) ^ 2) w := by
  unfold f2Exp; have hd := exp_sub_one_ne_zero hw
  convert (hasDerivAt_const w (1 : ℝ)).fun_sub
    ((hasDerivAt_id' w).fun_div ((Real.hasDerivAt_exp w).sub_const 1) hd) using 1
  field_simp [hd]; ring

/-- Derivative of `f1Exp` for $w \neq 0$. -/
theorem hasDerivAt_f1Exp {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt f1Exp (Real.exp w * (Real.exp w - 1 - w) / (Real.exp w - 1) ^ 2) w := by
  unfold f1Exp; have hd := exp_sub_one_ne_zero hw
  convert (((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_exp w)).fun_div
    ((Real.hasDerivAt_exp w).sub_const 1) hd).sub_const 1 using 1
  field_simp [hd]; ring

/-- Strict positivity of the derivative of `f2Exp` for $w \neq 0$. -/
theorem f2Exp_deriv_pos {w : ℝ} (hw : w ≠ 0) :
    0 < (w * Real.exp w - Real.exp w + 1) / (Real.exp w - 1) ^ 2 := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr hw)) (Real.exp_pos w)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact div_pos (by linarith) (sq_pos_of_ne_zero (exp_sub_one_ne_zero hw))

/-- Strict positivity of the derivative of `f1Exp` for $w \neq 0$. -/
theorem f1Exp_deriv_pos {w : ℝ} (hw : w ≠ 0) :
    0 < Real.exp w * (Real.exp w - 1 - w) / (Real.exp w - 1) ^ 2 :=
  div_pos (mul_pos (Real.exp_pos w) (by linarith [Real.add_one_lt_exp hw]))
    (sq_pos_of_ne_zero (exp_sub_one_ne_zero hw))

/-- Crossing-time functional $\Phi(y) = (\sigma_a f_1(k y) + \sigma_b f_2(k y)) / k$. -/
noncomputable def midTimeFunc (k σa σb y : ℝ) : ℝ :=
  (σa * f1Exp (k * y) + σb * f2Exp (k * y)) / k
/-- Definitional equation for `midTimeFunc`. -/
lemma midTimeFunc_def (k σa σb y : ℝ) :
    midTimeFunc k σa σb y = (σa * f1Exp (k * y) + σb * f2Exp (k * y)) / k := by rfl

/-- Sign-reversal symmetry of `midTimeFunc`. -/
theorem midTimeFunc_neg (k σa σb y : ℝ) :
    midTimeFunc (-k) σb σa y = midTimeFunc k σa σb y := by
  rw [midTimeFunc_def, midTimeFunc_def, neg_mul, f1Exp_neg, f2Exp_neg]; ring

/-- Derivative of `midTimeFunc` with respect to $y > 0$ for $k \neq 0$. -/
theorem hasDerivAt_midTimeFunc {k σa σb y : ℝ} (hk : k ≠ 0) (hy : 0 < y) :
    HasDerivAt (midTimeFunc k σa σb)
      (σa * (Real.exp (k * y) * (Real.exp (k * y) - 1 - k * y) / (Real.exp (k * y) - 1) ^ 2) +
        σb * ((k * y * Real.exp (k * y) - Real.exp (k * y) + 1) / (Real.exp (k * y) - 1) ^ 2))
      y := by
  unfold midTimeFunc; have hky : k * y ≠ 0 := mul_ne_zero hk hy.ne'
  have h1 : HasDerivAt (fun s ↦ σa * f1Exp (k * s))
      (σa * (Real.exp (k * y) * (Real.exp (k * y) - 1 - k * y) / (Real.exp (k * y) - 1) ^ 2 * k))
      y := ((hasDerivAt_f1Exp hky).comp y (hasDerivAt_const_mul k)).const_mul σa
  have h2 : HasDerivAt (fun s ↦ σb * f2Exp (k * s))
      (σb * ((k * y * Real.exp (k * y) - Real.exp (k * y) + 1) / (Real.exp (k * y) - 1) ^ 2 * k))
      y := ((hasDerivAt_f2Exp hky).comp y (hasDerivAt_const_mul k)).const_mul σb
  convert (h1.fun_add h2).div_const k using 1; field_simp [hk]

/-- Continuity of `midTimeFunc` on $(0, \infty)$ for $k \neq 0$. -/
theorem continuousOn_midTimeFunc {k σa σb : ℝ} (hk : k ≠ 0) :
    ContinuousOn (midTimeFunc k σa σb) (Set.Ioi 0) := fun _ hy ↦
  (hasDerivAt_midTimeFunc hk hy).continuousAt.continuousWithinAt

/-- Strict monotonicity of `midTimeFunc` on $(0, \infty)$. -/
theorem strictMonoOn_midTimeFunc {k σa σb : ℝ} (hk : k ≠ 0) (hσa : 0 < σa) (hσb : 0 < σb) :
    StrictMonoOn (midTimeFunc k σa σb) (Set.Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (continuousOn_midTimeFunc hk)
    (f' := fun y ↦ σa * (Real.exp (k * y) * (Real.exp (k * y) - 1 - k * y) /
        (Real.exp (k * y) - 1) ^ 2) +
      σb * ((k * y * Real.exp (k * y) - Real.exp (k * y) + 1) / (Real.exp (k * y) - 1) ^ 2))
    (fun _ hy ↦ by rw [interior_Ioi] at hy; exact (hasDerivAt_midTimeFunc hk hy).hasDerivWithinAt)
    (fun _ hy ↦ by
      rw [interior_Ioi] at hy; have hky := mul_ne_zero hk (Set.mem_Ioi.mp hy).ne'
      exact add_pos (mul_pos hσa (f1Exp_deriv_pos hky)) (mul_pos hσb (f2Exp_deriv_pos hky)))

/-- Limit $\lim_{y \to 0^+} \mathrm{midTimeFunc}(k, \sigma_a, \sigma_b, y) = 0$. -/
theorem tendsto_midTimeFunc_zero {k σa σb : ℝ} (hk : k ≠ 0) :
    Tendsto (midTimeFunc k σa σb) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun w : ℝ ↦ (Real.exp w - 1) / w) (𝓝[≠] 0) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hd; exact hd.congr fun _ ↦ by simp [slope_def_field]
  have hinv : Tendsto (fun w : ℝ ↦ w / (Real.exp w - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [inv_one] using (hexp.inv₀ one_ne_zero).congr fun _ ↦ by simp
  have hf2 : Tendsto f2Exp (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).congr
      fun w ↦ (f2Exp_def w).symm
  have hf1 : Tendsto f1Exp (𝓝[≠] 0) (𝓝 0) := by
    have h := ((Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hinv).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [Real.exp_zero, one_mul, sub_self] at h; exact h.congr fun w ↦ by rw [f1Exp_def]; ring
  have hky : Tendsto (fun y : ℝ ↦ k * y) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [mul_zero, id_eq] using ((tendsto_const_nhds (x := k)).mul
            (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          exact mul_ne_zero hk (Set.mem_Ioi.mp hy).ne')
  simpa only [mul_zero, add_zero, zero_div] using
    ((((hf1.comp hky).const_mul σa).add ((hf2.comp hky).const_mul σb)).div_const k).congr
      fun y ↦ (midTimeFunc_def k σa σb y).symm

/-- Limit $\lim_{y \to +\infty} \mathrm{midTimeFunc}(k, \sigma_a, \sigma_b, y) = +\infty$. -/
theorem tendsto_midTimeFunc_atTop {k σa σb : ℝ} (hk : k ≠ 0) (hσa : 0 < σa) (hσb : 0 < σb) :
    Tendsto (midTimeFunc k σa σb) atTop atTop := by
  have hpos : ∀ {m a₁ a₂ : ℝ}, 0 < m → 0 < a₁ → 0 < a₂ →
      Tendsto (midTimeFunc m a₁ a₂) atTop atTop := fun {m a₁ a₂} hm ha₁ ha₂ ↦ by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-(a₁ / m)) (Tendsto.const_mul_atTop ha₁ tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hexp : m * y + 1 < Real.exp (m * y) := Real.add_one_lt_exp (mul_pos hm hy).ne'
    have hden : 0 < Real.exp (m * y) - 1 := by linarith [mul_pos hm hy]
    have hf1 : m * y - 1 < f1Exp (m * y) := by
      rw [f1Exp_def]
      linarith [(lt_div_iff₀ hden).mpr (show m * y * (Real.exp (m * y) - 1) <
        m * y * Real.exp (m * y) by nlinarith [mul_pos hm hy])]
    have hf2 : 0 < f2Exp (m * y) := by
      rw [f2Exp_def]
      linarith [(div_lt_one hden).mpr (show m * y < Real.exp (m * y) - 1 by linarith)]
    rw [midTimeFunc_def]
    have hdiv := div_lt_div_of_pos_right (show a₁ * (m * y - 1) <
      a₁ * f1Exp (m * y) + a₂ * f2Exp (m * y) by
        linarith [mul_lt_mul_of_pos_left hf1 ha₁, mul_pos ha₂ hf2]) hm
    have heq : a₁ * (m * y - 1) / m = a₁ * y + -(a₁ / m) := by field_simp [hm.ne']; ring
    simp only [id_eq]; linarith
  rcases lt_or_gt_of_ne hk with hkn | hkp
  · exact (hpos (neg_pos.mpr hkn) hσb hσa).congr (fun y ↦ midTimeFunc_neg k σa σb y)
  · exact hpos hkp hσa hσb

/-- Existence and uniqueness of $y^* > 0$ solving
$\mathrm{midTimeFunc}(k, \sigma_a, \sigma_b, y^*) = \Delta H$ for $\Delta H > 0$. -/
theorem existsUnique_midTimeFunc_eq {k σa σb ΔH : ℝ}
    (hk : k ≠ 0) (hσa : 0 < σa) (hσb : 0 < σb) (hΔH : 0 < ΔH) :
    ∃! yStar : ℝ, 0 < yStar ∧ midTimeFunc k σa σb yStar = ΔH := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_midTimeFunc_zero (σa := σa) (σb := σb) hk).eventually (Iio_mem_nhds hΔH)))
  have hy₁_pos : 0 < δ / 2 := half_pos hδ
  have hy₁_lt : midTimeFunc k σa σb (δ / 2) < ΔH :=
    hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hy₁_pos]; linarith) hy₁_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_midTimeFunc_atTop hk hσa hσb).eventually (eventually_gt_atTop ΔH))
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ := intermediate_value_Icc (le_max_left (δ / 2) M)
    ((continuousOn_midTimeFunc hk).mono fun _ hy ↦ lt_of_lt_of_le hy₁_pos hy.1)
    ⟨hy₁_lt.le, (hM (max (δ / 2) M) (le_max_right _ _)).le⟩
  have hyStar_pos : 0 < yStar := lt_of_lt_of_le hy₁_pos hyStar_mem.1
  exact ⟨yStar, ⟨hyStar_pos, hyStar_eq⟩, fun _ ⟨hy'_pos, hy'_eq⟩ ↦
    (strictMonoOn_midTimeFunc hk hσa hσb).injOn hy'_pos hyStar_pos (hy'_eq.trans hyStar_eq.symm)⟩

/-- Algebraic equivalence between $c_{10}(y^*) = c_{10}^{b,m}$ and
$\mathrm{midTimeFunc}(z_1 z_2 T_0, \sigma_a, \sigma_b, y^*) = \Delta H$. -/
theorem midC10_eq_iff_midTimeFunc_eq {z₁ z₂ Q c₁₀am c₁₀bm φ₀am φ₀bm ΔH T₀ yStar : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : T₀ ≠ 0) (hyStar : 0 < yStar)
    (hT₀_eq : z₂ * T₀ * ΔH = -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q)) :
    let I₀ := (φ₀am - φ₀bm) / yStar; let J₁₀ := (I₀ - z₂ * T₀) / (z₁ - z₂)
    midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ yStar = c₁₀bm ↔
      midTimeFunc (z₁ * z₂ * T₀) (sigmaVal z₁ z₂ Q c₁₀am) (sigmaVal z₁ z₂ Q c₁₀bm) yStar = ΔH := by
  dsimp only; set k := z₁ * z₂ * T₀ with hk_def
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hz₁ hz₂) hT₀
  have hexp := exp_sub_one_ne_zero (mul_ne_zero hk hyStar.ne')
  have hΔH_eq : ΔH = -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) / (z₂ * T₀) := by
    field_simp [hz₂, hT₀]; linarith
  have hdiff : midTimeFunc k (sigmaVal z₁ z₂ Q c₁₀am) (sigmaVal z₁ z₂ Q c₁₀bm) yStar - ΔH =
      yStar * z₁ * (z₁ - z₂) / (Real.exp (k * yStar) - 1) *
        (midC10 z₁ z₂ Q c₁₀am (((φ₀am - φ₀bm) / yStar - z₂ * T₀) / (z₁ - z₂)) T₀ yStar -
          c₁₀bm) := by
    rw [midTimeFunc_def, f1Exp_def, f2Exp_def, midC10_def, hΔH_eq, ← hk_def]
    simp only [sigmaVal_apply]; field_simp [hz₁, hz₂, hz, hT₀, hyStar.ne', hk, hexp]
    rw [hk_def]; ring
  have hfac : yStar * z₁ * (z₁ - z₂) / (Real.exp (k * yStar) - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hyStar.ne' hz₁) hz) hexp
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [hdiff, h, sub_self, mul_zero]),
    fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hdiff, h, sub_self])).resolve_left hfac)⟩

/-! ### Channel resistance derivative, inverse helper, and Lemma on the zeroth-order layer -/

private theorem hasDerivWithinAt_channelH {a b : ℝ} {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_pos : ∀ x ∈ Set.Icc a b, 0 < h x)
    (hh_int : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 a) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt (channelH h) (h x)⁻¹ (Set.Icc a b) x := by
  have hinv := hh_cont.inv₀ (fun s hs ↦ (hh_pos s hs).ne')
  rw [show channelH h = fun u ↦ ∫ s in (0 : ℝ)..u, (h s)⁻¹ from funext (channelH_def h)]
  intro x hx
  exact @intervalIntegral.integral_hasDerivWithinAt_right _ _ _ _ _ _ _
    (hh_int.trans ((hinv.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1))
    (Set.Icc a b) (Set.Icc a b) (@intervalIntegral.FTCFilter.nhdsIcc x a b ⟨hx⟩)
    ⟨Set.Icc a b, self_mem_nhdsWithin, hinv.aestronglyMeasurable measurableSet_Icc⟩ (hinv x hx)

private theorem channelH_sub_pos {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_pos : ∀ x ∈ Set.Icc a b, 0 < h x)
    (hh_int : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 a) :
    0 < channelH h b - channelH h a := by
  have hd := hasDerivWithinAt_channelH hh_cont hh_pos hh_int
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := fun x ↦ (h x)⁻¹)
    (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ inv_pos.mpr (hh_pos x (interior_subset hx)))
  exact sub_pos.mpr (hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab)

private theorem exists_inv_hasDerivWithinAt {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ∀ x ∈ Set.Icc a b, 0 < f' x) :
    ∃ g : ℝ → ℝ, Set.MapsTo g (Set.Icc (f a) (f b)) (Set.Icc a b) ∧
      (∀ y ∈ Set.Icc (f a) (f b), f (g y) = y) ∧ (∀ x ∈ Set.Icc a b, g (f x) = x) ∧
      (∀ y ∈ Set.Icc (f a) (f b), HasDerivWithinAt g (f' (g y))⁻¹ (Set.Icc (f a) (f b)) y) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hfm : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := f') hfc
      (fun x hx ↦ (hf x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ hf' x (interior_subset hx))
  have hfab : f a ≤ f b :=
    (hfm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab).le
  have hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc (f a) (f b)) := fun x hx ↦
    ⟨hfm.monotoneOn (Set.left_mem_Icc.mpr hab.le) hx hx.1,
      hfm.monotoneOn hx (Set.right_mem_Icc.mpr hab.le) hx.2⟩
  let fSub : Set.Icc a b → Set.Icc (f a) (f b) := fun x ↦ ⟨f x.1, hmaps x.2⟩
  let e : Set.Icc a b ≃ₜ Set.Icc (f a) (f b) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fSub
      ⟨fun x₁ x₂ h ↦ Subtype.ext (hfm.injOn x₁.2 x₂.2 (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hfc hy
                         exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩)
    ((continuousOn_iff_continuous_domRestrict.mp hfc).subtype_mk _)
  let clamp : ℝ → Set.Icc (f a) (f b) := fun y ↦
    ⟨max (f a) (min (f b) y), ⟨le_max_left _ _, max_le hfab (min_le_left _ _)⟩⟩
  let g : ℝ → ℝ := fun y ↦ (e.symm (clamp y)).1
  have hgc : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  have hcl : ∀ y (hy : y ∈ Set.Icc (f a) (f b)), clamp y = ⟨y, hy⟩ := fun y hy ↦
    Subtype.ext (by simp only [clamp, min_eq_right hy.2, max_eq_right hy.1])
  have hgm : Set.MapsTo g (Set.Icc (f a) (f b)) (Set.Icc a b) := fun y _ ↦ (e.symm (clamp y)).2
  have heq : ∀ u : Set.Icc a b, e u = fSub u := fun _ ↦ rfl
  have hfg : ∀ y ∈ Set.Icc (f a) (f b), f (g y) = y := fun y hy ↦ by
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩); rw [heq] at h1
    simpa only [g, hcl y hy, fSub] using h1
  have hgf : ∀ x ∈ Set.Icc a b, g (f x) = x := fun x hx ↦ by
    have h1 := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩); rw [heq] at h1
    simpa only [g, hcl (f x) (hmaps hx), fSub] using h1
  refine ⟨g, hgm, hfg, hgf, fun y hy ↦ ?_⟩
  have hL : HasFDerivWithinAt f
      (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (f' (g y)) (hf' (g y) (hgm hy)).ne') : ℝ →L[ℝ] ℝ)
      (Set.Icc a b) (g y) := hf (g y) (hgm hy)
  exact hL.of_local_left_inverse (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hz ↦ hgm hz))
    hy (eventually_nhdsWithin_of_forall fun z hz ↦ hfg z hz)

private lemma le_of_hasDerivWithinAt_pos_at_top {b yStar : ℝ} {τ τ' : ℝ → ℝ}
    (hτ : ∀ y ∈ Set.Icc 0 yStar, HasDerivWithinAt τ (τ' y) (Set.Icc 0 yStar) y)
    (hτ1 : τ yStar = b) (hpos : ∀ y ∈ Set.Icc 0 yStar, τ y = b → 0 < τ' y) :
    ∀ y ∈ Set.Icc 0 yStar, τ y ≤ b := by
  have hc : ContinuousOn τ (Set.Icc 0 yStar) := fun y hy ↦ (hτ y hy).continuousWithinAt
  intro y hy; by_contra hgt; push Not at hgt
  let S := Set.Icc y yStar ∩ τ ⁻¹' Set.Iic b
  have hScl : IsClosed S :=
    (hc.mono (Set.Icc_subset_Icc_left hy.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSbdd : BddBelow S := ⟨y, fun _ ht ↦ ht.1.1⟩
  have hs : sInf S ∈ S := hScl.csInf_mem ⟨yStar, ⟨hy.2, le_rfl⟩, hτ1.le⟩ hSbdd
  have hys : y < sInf S := lt_of_le_of_ne hs.1.1 fun h ↦ not_le.mpr hgt (h ▸ hs.2)
  have hs0 : sInf S ∈ Set.Icc 0 yStar := ⟨hy.1.trans hs.1.1, hs.1.2⟩
  have hlt : ∀ t ∈ Set.Ico y (sInf S), b < τ t := fun t ht ↦ lt_of_not_ge fun hle ↦
    not_lt_of_ge (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hle⟩) ht.2
  have hleF : 𝓝[<] (sInf S) ≤ 𝓝[Set.Icc 0 yStar \ {sInf S}] (sInf S) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT hys)
      fun t ht ↦ ⟨⟨hy.1.trans ht.1, ht.2.le.trans hs.1.2⟩, ht.2.ne⟩))
  have hτs : τ (sInf S) = b := le_antisymm hs.2
    (ge_of_tendsto ((hc _ hs0).mono_left (hleF.trans (nhdsWithin_mono _ Set.sdiff_subset)))
      (Filter.mem_of_superset (Ico_mem_nhdsLT hys) fun t ht ↦ (hlt t ht).le))
  have hle0 : τ' (sInf S) ≤ 0 :=
    le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp (hτ _ hs0)).mono_left hleF)
      (Filter.mem_of_superset (Ico_mem_nhdsLT hys) fun t ht ↦ by
        change slope τ (sInf S) t ≤ 0; rw [slope_def_field, hτs]
        exact (div_neg_of_pos_of_neg (sub_pos.mpr (hlt t ht)) (sub_neg.mpr ht.2)).le)
  linarith [hpos _ hs0 hτs]

private theorem tau_mem_Icc_of_deriv_pos {a b yStar : ℝ} {τ τ' : ℝ → ℝ} (hab : a < b)
    (hτ : ∀ y ∈ Set.Icc 0 yStar, HasDerivWithinAt τ (τ' y) (Set.Icc 0 yStar) y)
    (hτ0 : τ 0 = a) (hτ1 : τ yStar = b)
    (hpos : ∀ y ∈ Set.Icc 0 yStar, τ y ∈ Set.Icc a b → 0 < τ' y) :
    ∀ y ∈ Set.Icc 0 yStar, τ y ∈ Set.Icc a b := by
  have hub := le_of_hasDerivWithinAt_pos_at_top hτ hτ1
    fun y hy hE ↦ hpos y hy (by rw [hE]; exact Set.right_mem_Icc.mpr hab.le)
  have hrm : Set.MapsTo (fun t ↦ yStar - t) (Set.Icc 0 yStar) (Set.Icc 0 yStar) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrd : ∀ t ∈ Set.Icc 0 yStar,
      HasDerivWithinAt (fun u ↦ -τ (yStar - u)) (τ' (yStar - t)) (Set.Icc 0 yStar) t :=
    fun t ht ↦ by
      have hs : HasDerivWithinAt (fun u ↦ yStar - u) (-1) (Set.Icc 0 yStar) t := by
        simpa only [zero_sub] using
          ((hasDerivAt_const t yStar).fun_sub (hasDerivAt_id' t)).hasDerivWithinAt
      simpa only [Function.comp_def, mul_neg_one, neg_neg] using
        ((hτ (yStar - t) (hrm ht)).comp t hs hrm).fun_neg
  have hlb := le_of_hasDerivWithinAt_pos_at_top (b := -a) hrd (by simp [hτ0])
    fun t ht hE ↦ hpos (yStar - t) (hrm ht)
      (by rw [show τ (yStar - t) = a by linarith]; exact Set.left_mem_Icc.mpr hab.le)
  exact fun y hy ↦ ⟨by have := hlb (yStar - y) (hrm hy); simp only [sub_sub_cancel] at this
                       linarith, hub y hy⟩

/-- Existence and uniqueness of the rescaled zeroth-order middle-layer connecting orbit
$(\phi_0, c_{10}, J_{10}, J_{20}, \tau)$ on $[0, y^*]$ with explicit closed-form profiles. -/
theorem lemma_LemM0th_existsUnique {z₁ z₂ Q a b c₁₀am c₁₀bm φ₀am φ₀bm : ℝ} {h : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hab : a < b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_pos : ∀ x ∈ Set.Icc a b, 0 < h x)
    (hh_int : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 a)
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am) (hσb : 0 < sigmaVal z₁ z₂ Q c₁₀bm)
    (hT₀ : midT0 z₁ z₂ Q h a b c₁₀am c₁₀bm φ₀am φ₀bm ≠ 0) :
    ∃ (yStar : ℝ) (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (τ : ℝ → ℝ),
      0 < yStar ∧ IsMidSlowZeroRescaledSol z₁ z₂ Q h yStar φ₀ c₁₀ J₁₀ J₂₀ τ ∧
      φ₀ 0 = φ₀am ∧ c₁₀ 0 = c₁₀am ∧ τ 0 = a ∧
      φ₀ yStar = φ₀bm ∧ c₁₀ yStar = c₁₀bm ∧ τ yStar = b ∧
      totalFluxT J₁₀ J₂₀ = midT0 z₁ z₂ Q h a b c₁₀am c₁₀bm φ₀am φ₀bm ∧
      (∀ y ∈ Set.Icc 0 yStar, φ₀ y = midPhi0 φ₀am (currentI z₁ z₂ J₁₀ J₂₀) y) ∧
      (∀ y ∈ Set.Icc 0 yStar,
        c₁₀ y = midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ∧
      (∀ y ∈ Set.Icc 0 yStar,
        channelH h (τ y) - channelH h a =
          midSigmaInt z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ∧
      (∀ (yStar' : ℝ) (φ₀' c₁₀' : ℝ → ℝ) (J₁₀' J₂₀' : ℝ) (τ' : ℝ → ℝ),
        0 < yStar' → IsMidSlowZeroRescaledSol z₁ z₂ Q h yStar' φ₀' c₁₀' J₁₀' J₂₀' τ' →
        φ₀' 0 = φ₀am → c₁₀' 0 = c₁₀am → τ' 0 = a →
        φ₀' yStar' = φ₀bm → c₁₀' yStar' = c₁₀bm → τ' yStar' = b →
        yStar' = yStar ∧ J₁₀' = J₁₀ ∧ J₂₀' = J₂₀ ∧
        Set.EqOn φ₀' φ₀ (Set.Icc 0 yStar) ∧ Set.EqOn c₁₀' c₁₀ (Set.Icc 0 yStar) ∧
        Set.EqOn τ' τ (Set.Icc 0 yStar)) := by
  have hz : z₁ - z₂ ≠ 0 := by linarith
  have hΔH_pos := channelH_sub_pos hab hh_cont hh_pos hh_int
  set ΔH := channelH h b - channelH h a with hΔH_def
  set T₀ := midT0 z₁ z₂ Q h a b c₁₀am c₁₀bm φ₀am φ₀bm with hT₀_def
  have hT₀_mul : z₂ * T₀ * ΔH = -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) := by
    rw [hT₀_def, midT0_def, ← hΔH_def]; field_simp [hz₂.ne, hΔH_pos.ne']
  obtain ⟨yStar, ⟨hyStar_pos, hyStar_eq⟩, hyStar_uniq⟩ :=
    existsUnique_midTimeFunc_eq (mul_ne_zero (mul_ne_zero hz₁.ne' hz₂.ne) hT₀) hσa hσb hΔH_pos
  set I₀ := (φ₀am - φ₀bm) / yStar with hI₀_def
  set J₁₀ := (I₀ - z₂ * T₀) / (z₁ - z₂) with hJ₁₀_def
  set J₂₀ := (z₁ * T₀ - I₀) / (z₁ - z₂) with hJ₂₀_def
  have hTJ : totalFluxT J₁₀ J₂₀ = T₀ := by
    simp only [totalFluxT_apply, hJ₁₀_def, hJ₂₀_def]; field_simp [hz]; ring
  have hIJ : currentI z₁ z₂ J₁₀ J₂₀ = I₀ := by
    simp only [currentI_apply, hJ₁₀_def, hJ₂₀_def]; field_simp [hz]; ring
  have hc_end :=
    (midC10_eq_iff_midTimeFunc_eq hz₁.ne' hz₂.ne hz hT₀ hyStar_pos hT₀_mul).mpr hyStar_eq
  have hσ_pos := sigmaVal_midC10_pos hz₁.ne' hz₂.ne hT₀ hyStar_pos hσa hσb hc_end
  have hInt_end : midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ yStar = ΔH := by
    have h1 : midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ yStar = (z₁ - z₂) / (z₂ * T₀) *
        (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ yStar - c₁₀am) - I₀ * Q / T₀ * yStar := by
      rw [midSigmaInt_def, midC10_def, hJ₁₀_def]; field_simp [hz₁.ne', hz₂.ne, hz, hT₀]; ring
    have h2 : ΔH = -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) / (z₂ * T₀) := by
      field_simp [hz₂.ne, hT₀]; linarith [hT₀_mul]
    rw [h1, hc_end, hI₀_def, h2]; field_simp [hz₂.ne, hT₀, hyStar_pos.ne']; ring
  have hH_d := hasDerivWithinAt_channelH hh_cont hh_pos hh_int
  obtain ⟨Hinv, _, hH_inv, hinv_H, hHinv_d⟩ :=
    exists_inv_hasDerivWithinAt hab hH_d fun x hx ↦ inv_pos.mpr (hh_pos x hx)
  let S : ℝ → ℝ := fun y ↦ channelH h a + midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ y
  have hSd : ∀ y, HasDerivAt S (sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y)) y :=
    fun y ↦ (hasDerivAt_midSigmaInt hz₁.ne' hz₂.ne hT₀ y).const_add (channelH h a)
  have hSm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 yStar)
    (f' := fun y ↦ sigmaVal z₁ z₂ Q (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y))
    (fun y _ ↦ (hSd y).continuousAt.continuousWithinAt) (fun y _ ↦ (hSd y).hasDerivWithinAt)
    (fun y hy ↦ hσ_pos y (interior_subset hy))
  have hS0 : S 0 = channelH h a := by simp [S]
  have hS1 : S yStar = channelH h b := by simp [S, hInt_end, hΔH_def]
  have hSmaps : Set.MapsTo S (Set.Icc 0 yStar) (Set.Icc (channelH h a) (channelH h b)) :=
    fun y hy ↦ ⟨hS0 ▸ hSm.monotoneOn (Set.left_mem_Icc.mpr hyStar_pos.le) hy hy.1,
      hS1 ▸ hSm.monotoneOn hy (Set.right_mem_Icc.mpr hyStar_pos.le) hy.2⟩
  let τ : ℝ → ℝ := fun y ↦ Hinv (S y)
  refine ⟨yStar, midPhi0 φ₀am I₀, midC10 z₁ z₂ Q c₁₀am J₁₀ T₀, J₁₀, J₂₀, τ, hyStar_pos, ?_,
    midPhi0_zero .., midC10_zero .., ?_, ?_, hc_end, ?_, hTJ, fun _ _ ↦ by rw [hIJ],
    fun _ _ ↦ by rw [hTJ], fun y hy ↦ by rw [hH_inv (S y) (hSmaps hy), hTJ]; simp [S], ?_⟩
  · intro y hy
    refine ⟨by rw [hIJ]; exact (hasDerivAt_midPhi0 φ₀am I₀ y).hasDerivWithinAt,
      by rw [hTJ]; exact (hasDerivAt_midC10 hz₁.ne' hT₀ y).hasDerivWithinAt, ?_⟩
    simpa only [Function.comp_def, inv_inv, τ] using
      (hHinv_d (S y) (hSmaps hy)).comp y (hSd y).hasDerivWithinAt hSmaps
  · simp [τ, hS0, hinv_H a (Set.left_mem_Icc.mpr hab.le)]
  · simp [midPhi0_def, hI₀_def, div_mul_cancel₀ _ hyStar_pos.ne']
  · simp [τ, hS1, hinv_H b (Set.right_mem_Icc.mpr hab.le)]
  · intro yStar' φ₀' c₁₀' J₁₀' J₂₀' τ' hyStar'_pos hsol' hφ0' hc0' hτ0' hφ1' hc1' hτ1'
    set T' := totalFluxT J₁₀' J₂₀' with hT'_def; set I' := currentI z₁ z₂ J₁₀' J₂₀' with hI'_def
    have hφ'_eq : ∀ y ∈ Set.Icc 0 yStar', φ₀' y = midPhi0 φ₀am I' y := fun y hy ↦ by
      have h0 := eq_of_hasDerivWithinAt_zero (f := fun s ↦ φ₀' s - midPhi0 φ₀am I' s)
        (fun s hs ↦ by
          simpa only [hI'_def, sub_self] using
            (hsol' s hs).1.fun_sub (hasDerivAt_midPhi0 φ₀am I' s).hasDerivWithinAt)
        (Set.left_mem_Icc.mpr hyStar'_pos.le) hy
      simp only [hφ0', midPhi0_zero, sub_self] at h0; linarith
    have hI'_eq : I' = (φ₀am - φ₀bm) / yStar' := by
      have h1 := hφ'_eq yStar' (Set.right_mem_Icc.mpr hyStar'_pos.le)
      rw [hφ1', midPhi0_def] at h1; field_simp [hyStar'_pos.ne']; linarith
    have hc'_of_ne : T' ≠ 0 → ∀ y ∈ Set.Icc 0 yStar',
        c₁₀' y = midC10 z₁ z₂ Q c₁₀am J₁₀' T' y := fun hT'_ne y hy ↦ by
      have h0 := eq_of_hasDerivWithinAt_zero (f := fun s ↦
          Real.exp (-z₁ * z₂ * T' * s) * (c₁₀' s - midC10 z₁ z₂ Q c₁₀am J₁₀' T' s))
        (fun s hs ↦ by
          have he := (hasDerivAt_const_mul (-z₁ * z₂ * T') (x := s)).exp.hasDerivWithinAt
            (s := Set.Icc 0 yStar')
          have hc := (hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀')
            hz₁.ne' hT'_ne s).hasDerivWithinAt (s := Set.Icc 0 yStar')
          convert he.fun_mul ((hsol' s hs).2.1.fun_sub hc) using 1; rw [← hT'_def]; ring)
        (Set.left_mem_Icc.mpr hyStar'_pos.le) hy
      simp only [hc0', midC10_zero, sub_self, mul_zero] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _))
    have hσ'_pos : ∀ y ∈ Set.Icc 0 yStar', 0 < sigmaVal z₁ z₂ Q (c₁₀' y) := by
      by_cases hT'0 : T' = 0
      · have haff : ∀ y ∈ Set.Icc 0 yStar', c₁₀' y = c₁₀am + z₂ * Q * J₁₀' * y := fun y hy ↦ by
          have h0 := eq_of_hasDerivWithinAt_zero (f := fun s ↦ c₁₀' s - (c₁₀am + z₂ * Q * J₁₀' * s))
            (fun s hs ↦ by
              have h1 := (hsol' s hs).2.1; rw [← hT'_def, hT'0] at h1
              convert h1.fun_sub (((hasDerivAt_const_mul (z₂ * Q * J₁₀') (x := s)).const_add
                c₁₀am).hasDerivWithinAt (s := Set.Icc 0 yStar')) using 1; ring)
            (Set.left_mem_Icc.mpr hyStar'_pos.le) hy
          simp only [hc0', mul_zero, add_zero, sub_self] at h0; linarith
        intro y hy
        have h1 := haff yStar' (Set.right_mem_Icc.mpr hyStar'_pos.le); rw [hc1'] at h1
        refine sigmaVal_pos_of_convex hσa hσb (div_nonneg hy.1 hyStar'_pos.le)
          ((div_le_one hyStar'_pos).mpr hy.2) ?_
        rw [haff y hy]; field_simp [hyStar'_pos.ne']; linear_combination -y * h1
      · intro y hy; have heq := hc'_of_ne hT'0; rw [heq y hy]
        have hbc' := heq yStar' (Set.right_mem_Icc.mpr hyStar'_pos.le); rw [hc1'] at hbc'
        exact sigmaVal_midC10_pos hz₁.ne' hz₂.ne hT'0 hyStar'_pos hσa hσb hbc'.symm y hy
    have hτ'_mem := tau_mem_Icc_of_deriv_pos hab (fun y hy ↦ (hsol' y hy).2.2) hτ0' hτ1'
      fun y hy hmem ↦ mul_pos (hh_pos (τ' y) hmem) (hσ'_pos y hy)
    have hHτ'_d : ∀ y ∈ Set.Icc 0 yStar', HasDerivWithinAt (fun s ↦ channelH h (τ' s))
        (sigmaVal z₁ z₂ Q (c₁₀' y)) (Set.Icc 0 yStar') y := fun y hy ↦ by
      simpa only [Function.comp_def, inv_mul_cancel_left₀ (hh_pos (τ' y) (hτ'_mem y hy)).ne'] using
        (hH_d (τ' y) (hτ'_mem y hy)).comp y (hsol' y hy).2.2 hτ'_mem
    have hT'_eq : T' = T₀ := by
      have hF := eq_of_hasDerivWithinAt_zero (f := fun s ↦
          (z₁ - z₂) * c₁₀' s + z₂ * Q * φ₀' s - z₂ * T' * channelH h (τ' s))
        (fun s hs ↦ by
          convert (((hsol' s hs).2.1.const_mul (z₁ - z₂)).fun_add
            ((hsol' s hs).1.const_mul (z₂ * Q))).fun_sub ((hHτ'_d s hs).const_mul (z₂ * T')) using 1
          simp only [hT'_def, sigmaVal_apply, totalFluxT_apply, currentI_apply]; ring)
        (Set.left_mem_Icc.mpr hyStar'_pos.le) (Set.right_mem_Icc.mpr hyStar'_pos.le)
      simp only [hc0', hc1', hφ0', hφ1', hτ0', hτ1'] at hF
      rw [hT₀_def, midT0_def, ← hΔH_def]; field_simp [hz₂.ne, hΔH_pos.ne']; rw [hΔH_def]; linarith
    have hc'_eq : ∀ y ∈ Set.Icc 0 yStar', c₁₀' y = midC10 z₁ z₂ Q c₁₀am J₁₀' T₀ y := by
      simpa only [hT'_eq] using hc'_of_ne (hT'_eq.symm ▸ hT₀)
    have hJ₁₀'_eq : J₁₀' = (I' - z₂ * T₀) / (z₁ - z₂) := by
      rw [← hT'_eq]; simp only [hT'_def, hI'_def, totalFluxT_apply, currentI_apply]
      field_simp [hz]; ring
    have hJ₂₀'_eq : J₂₀' = (z₁ * T₀ - I') / (z₁ - z₂) := by
      rw [← hT'_eq]; simp only [hT'_def, hI'_def, totalFluxT_apply, currentI_apply]
      field_simp [hz]; ring
    have hyStar'_eq : yStar' = yStar := hyStar_uniq _ ⟨hyStar'_pos,
      (midC10_eq_iff_midTimeFunc_eq hz₁.ne' hz₂.ne hz hT₀ hyStar'_pos hT₀_mul).mp (by
        have := hc'_eq yStar' (Set.right_mem_Icc.mpr hyStar'_pos.le)
        rw [hJ₁₀'_eq, hI'_eq] at this; linarith [hc1'])⟩
    have hI'_eq' : I' = I₀ := by rw [hI'_eq, hyStar'_eq]
    have hJ₁₀'_eq' : J₁₀' = J₁₀ := by rw [hJ₁₀'_eq, hI'_eq', hJ₁₀_def]
    have hJ₂₀'_eq' : J₂₀' = J₂₀ := by rw [hJ₂₀'_eq, hI'_eq', hJ₂₀_def]
    refine ⟨hyStar'_eq, hJ₁₀'_eq', hJ₂₀'_eq',
      fun y hy ↦ by rw [hφ'_eq y (hyStar'_eq ▸ hy), hI'_eq'],
      fun y hy ↦ by rw [hc'_eq y (hyStar'_eq ▸ hy), hJ₁₀'_eq'], fun y hy ↦ ?_⟩
    have hHy := eq_of_hasDerivWithinAt_zero (f := fun u ↦ channelH h (τ' u) - S u)
      (fun s hs ↦ by
        have h1 := hHτ'_d s (hyStar'_eq ▸ hs)
        rw [hyStar'_eq, hc'_eq s (hyStar'_eq ▸ hs), hJ₁₀'_eq'] at h1
        simpa only [sub_self] using h1.fun_sub (hSd s).hasDerivWithinAt)
      (Set.left_mem_Icc.mpr hyStar_pos.le) hy
    simp only [hτ0', hS0, sub_self] at hHy
    rw [← hinv_H (τ' y) (hτ'_mem y (hyStar'_eq ▸ hy)), sub_eq_zero.mp hHy]

/-- Reparameterization bridge: composing a rescaled zeroth-order solution on $[0, y^*]$ with
$\tau^{-1} : [a, b] \to [0, y^*]$ solves the original zeroth-order slow system on $[a, b]$. -/
theorem isMidSlowZero_of_rescaled {z₁ z₂ Q a b yStar J₁₀ J₂₀ : ℝ}
    {h φ₀ c₁₀ τ : ℝ → ℝ} (hyStar : 0 < yStar)
    (hsol : IsMidSlowZeroRescaledSol z₁ z₂ Q h yStar φ₀ c₁₀ J₁₀ J₂₀ τ)
    (hτ0 : τ 0 = a) (hτ1 : τ yStar = b)
    (hpos : ∀ y ∈ Set.Icc 0 yStar, 0 < h (τ y) * sigmaVal z₁ z₂ Q (c₁₀ y)) :
    ∃ φ₀Orig c₁₀Orig : ℝ → ℝ, IsMidSlowZeroSol z₁ z₂ Q h a b φ₀Orig c₁₀Orig J₁₀ J₂₀ ∧
      φ₀Orig a = φ₀ 0 ∧ φ₀Orig b = φ₀ yStar ∧ c₁₀Orig a = c₁₀ 0 ∧ c₁₀Orig b = c₁₀ yStar ∧
      (∀ y ∈ Set.Icc 0 yStar, φ₀Orig (τ y) = φ₀ y ∧ c₁₀Orig (τ y) = c₁₀ y) := by
  obtain ⟨τinv, hmaps, hτ_inv, hinv_τ, hderiv⟩ :=
    exists_inv_hasDerivWithinAt hyStar (fun y hy ↦ (hsol y hy).2.2) hpos
  rw [hτ0, hτ1] at hmaps hτ_inv hderiv
  refine ⟨φ₀ ∘ τinv, c₁₀ ∘ τinv, ?_, ?_, ?_, ?_, ?_, fun y hy ↦ by simp [hinv_τ y hy]⟩
  · intro x hx
    have hφ := (hsol (τinv x) (hmaps hx)).1.comp x (hderiv x hx) hmaps
    have hc := (hsol (τinv x) (hmaps hx)).2.1.comp x (hderiv x hx) hmaps
    rw [hτ_inv x hx] at hφ hc
    exact ⟨by simpa only [Function.comp_apply, div_eq_mul_inv] using hφ,
      by simpa only [Function.comp_apply, div_eq_mul_inv] using hc⟩
  · simp [← hτ0, hinv_τ 0 (Set.left_mem_Icc.mpr hyStar.le)]
  · simp [← hτ1, hinv_τ yStar (Set.right_mem_Icc.mpr hyStar.le)]
  · simp [← hτ0, hinv_τ 0 (Set.left_mem_Icc.mpr hyStar.le)]
  · simp [← hτ1, hinv_τ yStar (Set.right_mem_Icc.mpr hyStar.le)]

/-! ### The seven middle-layer integral identities -/

section MiddleIntegrals
variable (z₁ z₂ Q c₁₀am J₁₀ J₂₀ : ℝ)

/-- Closed-form integral $\int_0^y Z_0(s)\,ds$. -/
noncomputable def midIntZ0 (y : ℝ) : ℝ :=
  Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
    Real.log (sigmaVal z₁ z₂ Q c₁₀am) - z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y
/-- Closed-form integral $S_z(y) = \int_0^y \frac{z_1 I_0 c_{10}(s)}{\sigma(s)}\,ds$. -/
noncomputable def midSz (y : ℝ) : ℝ :=
  J₁₀ * y + (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
    Real.log (sigmaVal z₁ z₂ Q c₁₀am)) / (z₁ * (z₁ - z₂))
/-- Closed-form integral $S_1(y) = \int_0^y c_{10}(s)\,ds$. -/
noncomputable def midS1 (y : ℝ) : ℝ :=
  (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am - z₂ * J₁₀ * Q * y) /
    (z₁ * z₂ * totalFluxT J₁₀ J₂₀)
/-- Closed-form integral $S_2(y) = \int_0^y c_{10}(s)^2\,ds$. -/
noncomputable def midS2 (y : ℝ) : ℝ :=
  ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 - c₁₀am ^ 2) /
      (2 * z₁ * z₂ * totalFluxT J₁₀ J₂₀) -
    J₁₀ / (z₁ * totalFluxT J₁₀ J₂₀) * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y * Q
/-- Closed-form integral $S_3(y) = \int_0^y c_{10}(s) e^{-z_1 z_2 T_0 s}\,ds$. -/
noncomputable def midS3 (y : ℝ) : ℝ :=
  c₁₀am * y + J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀) *
    (y + (Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) - 1) / (z₁ * z₂ * totalFluxT J₁₀ J₂₀))
/-- Closed-form integral $S_4(y) = \int_0^y c_{10}(s)^2 e^{-z_1 z_2 T_0 s}\,ds$. -/
noncomputable def midS4 (y : ℝ) : ℝ :=
  ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) -
      c₁₀am ^ 2 - 2 * z₂ * J₁₀ * Q * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) /
    (z₁ * z₂ * totalFluxT J₁₀ J₂₀)
/-- Closed-form integral $S_5(y) = \int_0^y \frac{z_1 I_0 c_{10}(s)^2}{\sigma(s)}\,ds$. -/
noncomputable def midS5 (y : ℝ) : ℝ :=
  currentI z₁ z₂ J₁₀ J₂₀ * (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
      (z₁ * z₂ * (z₁ - z₂) * totalFluxT J₁₀ J₂₀) +
    z₂ * (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
        Real.log (sigmaVal z₁ z₂ Q c₁₀am)) / (z₁ ^ 2 * (z₁ - z₂) ^ 2) * Q -
    J₁₀ ^ 2 * y * Q / (z₁ * totalFluxT J₁₀ J₂₀)

/-- Definitional equation for `midIntZ0`. -/
lemma midIntZ0_def (y : ℝ) : midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
      Real.log (sigmaVal z₁ z₂ Q c₁₀am) - z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y := by rfl
/-- Definitional equation for `midSz`. -/
lemma midSz_def (y : ℝ) : midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    J₁₀ * y + (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
      Real.log (sigmaVal z₁ z₂ Q c₁₀am)) / (z₁ * (z₁ - z₂)) := by rfl
/-- Definitional equation for `midS1`. -/
lemma midS1_def (y : ℝ) : midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am - z₂ * J₁₀ * Q * y) /
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀) := by rfl
/-- Definitional equation for `midS2`. -/
lemma midS2_def (y : ℝ) : midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 - c₁₀am ^ 2) /
        (2 * z₁ * z₂ * totalFluxT J₁₀ J₂₀) -
      J₁₀ / (z₁ * totalFluxT J₁₀ J₂₀) * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y * Q := by rfl
/-- Definitional equation for `midS3`. -/
lemma midS3_def (y : ℝ) : midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    c₁₀am * y + J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀) *
      (y + (Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) - 1) /
        (z₁ * z₂ * totalFluxT J₁₀ J₂₀)) := by rfl
/-- Definitional equation for `midS4`. -/
lemma midS4_def (y : ℝ) : midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 *
          Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) -
        c₁₀am ^ 2 - 2 * z₂ * J₁₀ * Q * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) /
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀) := by rfl
/-- Definitional equation for `midS5`. -/
lemma midS5_def (y : ℝ) : midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
    currentI z₁ z₂ J₁₀ J₂₀ * (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
        (z₁ * z₂ * (z₁ - z₂) * totalFluxT J₁₀ J₂₀) +
      z₂ * (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) -
          Real.log (sigmaVal z₁ z₂ Q c₁₀am)) / (z₁ ^ 2 * (z₁ - z₂) ^ 2) * Q -
      J₁₀ ^ 2 * y * Q / (z₁ * totalFluxT J₁₀ J₂₀) := by rfl

/-- Evaluation of `midIntZ0` at $y = 0$. -/
@[simp] lemma midIntZ0_zero : midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midIntZ0_def]
/-- Evaluation of `midSz` at $y = 0$. -/
@[simp] lemma midSz_zero : midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midSz_def]
/-- Evaluation of `midS1` at $y = 0$. -/
@[simp] lemma midS1_zero : midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midS1_def]
/-- Evaluation of `midS2` at $y = 0$. -/
@[simp] lemma midS2_zero : midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midS2_def]
/-- Evaluation of `midS3` at $y = 0$. -/
@[simp] lemma midS3_zero : midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midS3_def]
/-- Evaluation of `midS4` at $y = 0$. -/
@[simp] lemma midS4_zero : midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midS4_def]
/-- Evaluation of `midS5` at $y = 0$. -/
@[simp] lemma midS5_zero : midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ 0 = 0 := by simp [midS5_def]

end MiddleIntegrals

section MiddleIntegralTheorems
variable {z₁ z₂ Q c₁₀am J₁₀ J₂₀ : ℝ}

/-- Derivative of `midIntZ0` equals $Z_0(y)$. -/
theorem hasDerivAt_midIntZ0 {y : ℝ} (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσ : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    HasDerivAt (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      (Z0Val z₁ z₂ (currentI z₁ z₂ J₁₀ J₂₀) Q
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y)) y := by
  unfold midIntZ0
  have hl := ((hasDerivAt_midSigma hz₁ hT₀ y).log hσ).sub_const (Real.log (sigmaVal z₁ z₂ Q c₁₀am))
  convert hl.fun_sub (hasDerivAt_const_mul (z₁ * z₂ * totalFluxT J₁₀ J₂₀)) using 1
  rw [Z0Val_apply, ← midSigma_def]; field_simp [hσ]; ring

/-- Derivative of `midSz` equals $\frac{z_1 I_0 c_{10}(y)}{\sigma(y)}$. -/
theorem hasDerivAt_midSz {y : ℝ} (hz₁ : z₁ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσ : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    HasDerivAt (midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      (z₁ * currentI z₁ z₂ J₁₀ J₂₀ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y /
        midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) y := by
  unfold midSz
  have h2 := (((hasDerivAt_midSigma hz₁ hT₀ y).log hσ).sub_const
    (Real.log (sigmaVal z₁ z₂ Q c₁₀am))).div_const (z₁ * (z₁ - z₂))
  convert (hasDerivAt_const_mul J₁₀).fun_add h2 using 1
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  field_simp [hz₁, hz, hσ]; rw [hσ_def, midSigma_def]
  simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply]; ring

/-- Derivative of `midS1` equals $c_{10}(y)$. -/
theorem hasDerivAt_midS1 (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) y := by
  unfold midS1
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  convert ((hc.sub_const c₁₀am).fun_sub (hasDerivAt_const_mul (z₂ * J₁₀ * Q))).div_const
    (z₁ * z₂ * totalFluxT J₁₀ J₂₀) using 1
  field_simp [hz₁, hz₂, hT₀]; ring

/-- Derivative of `midS2` equals $c_{10}(y)^2$. -/
theorem hasDerivAt_midS2 (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2) y := by
  unfold midS2
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  have h1 := ((hc.fun_pow 2).sub_const (c₁₀am ^ 2)).div_const (2 * z₁ * z₂ * totalFluxT J₁₀ J₂₀)
  have hs1 := hasDerivAt_midS1 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  convert h1.fun_sub ((hs1.const_mul (J₁₀ / (z₁ * totalFluxT J₁₀ J₂₀))).mul_const Q) using 1
  field_simp [hz₁, hz₂, hT₀]; ring

/-- Derivative of `midS3` equals $c_{10}(y) e^{-z_1 z_2 T_0 y}$. -/
theorem hasDerivAt_midS3 (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) y := by
  unfold midS3
  have he := (hasDerivAt_const_mul (-z₁ * z₂ * totalFluxT J₁₀ J₂₀) (x := y)).exp
  have h2 := ((hasDerivAt_id' y).fun_add
    ((he.sub_const 1).div_const (z₁ * z₂ * totalFluxT J₁₀ J₂₀))).const_mul
      (J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀))
  convert (hasDerivAt_const_mul c₁₀am).fun_add h2 using 1
  rw [midC10_def]
  rw [show -z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y = -(z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) by ring,
    Real.exp_neg]
  field_simp [hz₁, hz₂, hT₀, Real.exp_ne_zero (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)]; ring

/-- Derivative of `midS4` equals $c_{10}(y)^2 e^{-z_1 z_2 T_0 y}$. -/
theorem hasDerivAt_midS4 (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) y := by
  unfold midS4
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  have he := (hasDerivAt_const_mul (-z₁ * z₂ * totalFluxT J₁₀ J₂₀) (x := y)).exp
  have hs3 := hasDerivAt_midS3 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  convert ((((hc.fun_pow 2).fun_mul he).sub_const (c₁₀am ^ 2)).fun_sub
    (hs3.const_mul (2 * z₂ * J₁₀ * Q))).div_const (z₁ * z₂ * totalFluxT J₁₀ J₂₀) using 1
  field_simp [hz₁, hz₂, hT₀]; ring

/-- Derivative of `midS5` equals $\frac{z_1 I_0 c_{10}(y)^2}{\sigma(y)}$. -/
theorem hasDerivAt_midS5 {y : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0)
    (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσ : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    HasDerivAt (midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀)
      (z₁ * currentI z₁ z₂ J₁₀ J₂₀ * (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 /
        midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) y := by
  unfold midS5
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  have h1 := ((hc.sub_const c₁₀am).const_mul (currentI z₁ z₂ J₁₀ J₂₀)).div_const
    (z₁ * z₂ * (z₁ - z₂) * totalFluxT J₁₀ J₂₀)
  have h2 := (((((hasDerivAt_midSigma hz₁ hT₀ y).log hσ).sub_const
    (Real.log (sigmaVal z₁ z₂ Q c₁₀am))).const_mul z₂).div_const
      (z₁ ^ 2 * (z₁ - z₂) ^ 2)).mul_const Q
  have h3 := ((hasDerivAt_const_mul (J₁₀ ^ 2) (x := y)).mul_const Q).div_const
    (z₁ * totalFluxT J₁₀ J₂₀)
  convert (h1.fun_add h2).fun_sub h3 using 1
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  field_simp [hz₁, hz₂, hz, hT₀, hσ]; rw [hσ_def, midSigma_def]
  simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply]; ring

/-- Exact interval integral identity for $Z_0(s)$ on $[0, y]$. -/
theorem integral_Z0_eq {y : ℝ} (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hy : 0 ≤ y)
    (hσ : ∀ s ∈ Set.Icc 0 y, 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) :
    ∫ s in (0 : ℝ)..y, Z0Val z₁ z₂ (currentI z₁ z₂ J₁₀ J₂₀) Q
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) =
      midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt_Icc hy (midIntZ0_zero ..)
    (fun s hs ↦ hasDerivAt_midIntZ0 hz₁ hT₀ (hσ s hs).ne')
    (by simp only [Z0Val_apply]
        exact continuousOn_const.div (continuous_midSigma ..).continuousOn fun s hs ↦ (hσ s hs).ne')

/-- Exact interval integral identity for $S_z(y)$ on $[0, y]$. -/
theorem integral_Sz_eq {y : ℝ} (hz₁ : z₁ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hy : 0 ≤ y) (hσ : ∀ s ∈ Set.Icc 0 y, 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) :
    ∫ s in (0 : ℝ)..y, z₁ * currentI z₁ z₂ J₁₀ J₂₀ *
        midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s /
        midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s =
      midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt_Icc hy (midSz_zero ..)
    (fun s hs ↦ hasDerivAt_midSz hz₁ hz hT₀ (hσ s hs).ne')
    ((continuousOn_const.mul (continuous_midC10 ..).continuousOn).div
      (continuous_midSigma ..).continuousOn fun s hs ↦ (hσ s hs).ne')

/-- Exact interval integral identity for $S_1(y) = \int_0^y c_{10}(s)\,ds$. -/
theorem integral_S1_eq (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s =
      midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt (midS1_zero ..) (hasDerivAt_midS1 hz₁ hz₂ hT₀) (continuous_midC10 ..)

/-- Exact interval integral identity for $S_2(y) = \int_0^y c_{10}(s)^2\,ds$. -/
theorem integral_S2_eq (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) ^ 2 =
      midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt (midS2_zero ..) (hasDerivAt_midS2 hz₁ hz₂ hT₀)
    ((continuous_midC10 ..).pow 2)

/-- Exact interval integral identity for $S_3(y) = \int_0^y c_{10}(s) e^{-z_1 z_2 T_0 s}\,ds$. -/
theorem integral_S3_eq (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) =
      midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt (midS3_zero ..) (hasDerivAt_midS3 hz₁ hz₂ hT₀)
    ((continuous_midC10 ..).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Exact interval integral identity for $S_4(y) = \int_0^y c_{10}(s)^2 e^{-z_1 z_2 T_0 s}\,ds$. -/
theorem integral_S4_eq (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    ∫ s in (0 : ℝ)..y, (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) ^ 2 *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) =
      midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt (midS4_zero ..) (hasDerivAt_midS4 hz₁ hz₂ hT₀)
    (((continuous_midC10 ..).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Exact interval integral identity for $S_5(y)$ on $[0, y]$. -/
theorem integral_S5_eq {y : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0)
    (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hy : 0 ≤ y)
    (hσ : ∀ s ∈ Set.Icc 0 y, 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) :
    ∫ s in (0 : ℝ)..y, z₁ * currentI z₁ z₂ J₁₀ J₂₀ *
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) ^ 2 /
        midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s =
      midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y :=
  int_eq_of_hasDerivAt_Icc hy (midS5_zero ..)
    (fun s hs ↦ hasDerivAt_midS5 hz₁ hz₂ hz hT₀ (hσ s hs).ne')
    ((continuousOn_const.mul ((continuous_midC10 ..).pow 2).continuousOn).div
      (continuous_midSigma ..).continuousOn fun s hs ↦ (hσ s hs).ne')

end MiddleIntegralTheorems

end Papers.arxiv_2203_09113
