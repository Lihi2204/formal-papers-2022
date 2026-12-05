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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2203_09113.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fast-Layer Equilibrium, Energy Positivity, and Full-$d$ Implicit-Function Expansion

Unified general-$Q$ zeroth-order fast-layer equilibrium, energy radicand positivity, closed-form
$Q = 0$ formulas, first-order asymptotic formulas, and full-$d$ implicit-function expansion for
the limiting fast system of the one-dimensional local hard-sphere Poisson–Nernst–Planck (PNP)
model, following Weishi Liu and Hamid Mofidi (`arXiv:2203.09113v1`, Section 3).

## Main declarations

* `fastEquilFunc`, `strictAnti_fastEquilFunc`, `existsUnique_fastEquilPhi0`,
  `fastEquilPhi0_sub_sign`, `fastEquilPhi0Q0`, `fastEquilC10Q0_eq`, `fastEquilC20Q0_eq`,
  `fastEquilFunc_zero_eq_zero`, `fastEnergyRadicand`, `fastEnergyRadicand_pos`,
  `fastEnergyRadicand_nonneg`, `fastEnergyRadicand_Q0_eq`: zeroth-order fast-layer equilibrium and
  energy positivity for general permanent charge $Q$ and closed-form $Q = 0$ formulas.
* `fastPhi1`, `fastZ1C11`, `fastC11`, `fastC21`, `fastU0`, `fastU1`, `fastLayer_ift_expansion`:
  general-$Q$ first-order boundary-layer formulas and exact full-$d$ implicit-function matching
  with $o(d)$ asymptotic expansions.

## Source correspondence

* Source: `arXiv:2203.09113v1`, `main.tex`, Section 3:
  unified equilibrium and $o(d)$ expansion layer underlying  (lines 500–540),
   (lines 852–913), and  (lines 1174–1214).

## Formalization Notes

None (sign discrepancies in the printed specializations  and
are documented and witnessed in `Papers.arxiv-2203.09113.BoundaryLayers`).
-/

public section

namespace Papers.arxiv_2203_09113

open Filter Set Topology

/-! ### Part 1: Zeroth-order equilibrium, closed-form $Q = 0$, and energy radicand -/

/-- Zeroth-order fast-layer electroneutrality function
$\Phi \mapsto z_1 c_{1B0} e^{z_1(\phi_{B0} - \Phi)} + z_2 c_{2B0} e^{z_2(\phi_{B0} - \Phi)} + Q$. -/
noncomputable def fastEquilFunc (z₁ z₂ Q φB0 c₁B0 c₂B0 Φ : ℝ) : ℝ :=
  z₁ * c₁B0 * Real.exp (z₁ * (φB0 - Φ)) + z₂ * c₂B0 * Real.exp (z₂ * (φB0 - Φ)) + Q

/-- Definitional equation for `fastEquilFunc`. -/
lemma fastEquilFunc_def (z₁ z₂ Q φB0 c₁B0 c₂B0 Φ : ℝ) : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 Φ =
    z₁ * c₁B0 * Real.exp (z₁ * (φB0 - Φ)) + z₂ * c₂B0 * Real.exp (z₂ * (φB0 - Φ)) + Q := by rfl

/-- `fastEquilFunc` is strictly decreasing in $\Phi$ when $z_1 > 0 > z_2$ and
$c_{1B0}, c_{2B0} > 0$. -/
theorem strictAnti_fastEquilFunc {z₁ z₂ Q φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    StrictAnti (fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0) := fun a b hab ↦ by
  simp only [fastEquilFunc_def]
  have h1 : z₁ * c₁B0 * Real.exp (z₁ * (φB0 - b)) < z₁ * c₁B0 * Real.exp (z₁ * (φB0 - a)) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (mul_pos hz₁ hc₁)
  have h2 : z₂ * c₂B0 * Real.exp (z₂ * (φB0 - b)) < z₂ * c₂B0 * Real.exp (z₂ * (φB0 - a)) :=
    mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (by nlinarith)) (mul_neg_of_neg_of_pos hz₂ hc₂)
  linarith

/-- Existence and uniqueness of the zeroth-order fast-layer equilibrium potential $\phi_0^*$ for
arbitrary permanent charge $Q \in \mathbb{R}$. -/
theorem existsUnique_fastEquilPhi0 {z₁ z₂ Q φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    ∃! φ₀ : ℝ, fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ = 0 := by
  set f := fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0
  have hf : f = fun Φ ↦ z₁ * c₁B0 * Real.exp (z₁ * (φB0 - Φ)) +
      z₂ * c₂B0 * Real.exp (z₂ * (φB0 - Φ)) + Q := funext fun _ ↦ fastEquilFunc_def ..
  have hanti : StrictAnti f := strictAnti_fastEquilFunc hz₁ hz₂ hc₁ hc₂
  have hsubB : Tendsto (fun Φ : ℝ ↦ φB0 - Φ) atBot atTop := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := φB0)).add_atTop tendsto_neg_atBot_atTop
  have hsubT : Tendsto (fun Φ : ℝ ↦ φB0 - Φ) atTop atBot := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := φB0)).add_atBot tendsto_neg_atTop_atBot
  have htop : Tendsto f atBot atTop := by
    rw [hf]
    have h1 : Tendsto (fun Φ ↦ z₁ * c₁B0 * Real.exp (z₁ * (φB0 - Φ))) atBot atTop :=
      Tendsto.const_mul_atTop (mul_pos hz₁ hc₁)
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hz₁ hsubB))
    have h2 : Tendsto (fun Φ ↦ z₂ * c₂B0 * Real.exp (z₂ * (φB0 - Φ))) atBot (nhds (0 : ℝ)) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hz₂ hsubB)).const_mul (z₂ * c₂B0)
    exact (h1.atTop_add h2).atTop_add tendsto_const_nhds
  have hbot : Tendsto f atTop atBot := by
    rw [hf]
    have h1 : Tendsto (fun Φ ↦ z₁ * c₁B0 * Real.exp (z₁ * (φB0 - Φ))) atTop (nhds (0 : ℝ)) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hz₁ hsubT)).const_mul (z₁ * c₁B0)
    have h2 : Tendsto (fun Φ ↦ z₂ * c₂B0 * Real.exp (z₂ * (φB0 - Φ))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos hz₂ hc₂)
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atBot_of_neg hz₂ hsubT))
    exact (h1.add_atBot h2).atBot_add tendsto_const_nhds
  obtain ⟨a, ha⟩ := (htop.eventually (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨b, hb⟩ :=
    ((hbot.eventually (eventually_lt_atBot (0 : ℝ))).and (eventually_ge_atTop a)).exists
  obtain ⟨φ₀, -, hφ₀⟩ :=
    intermediate_value_Icc' hb.2 (by rw [hf]; fun_prop : Continuous f).continuousOn ⟨hb.1.le, ha.le⟩
  exact ⟨φ₀, hφ₀, fun x hx ↦ hanti.injective (hx.trans hφ₀.symm)⟩

/-- The sign of $\phi_0^* - \phi_{B0}$ equals the sign of $z_1 c_{1B0} + z_2 c_{2B0} + Q$. -/
theorem fastEquilPhi0_sub_sign {z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ = 0) :
    Real.sign (φ₀ - φB0) = Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) := by
  have hanti := strictAnti_fastEquilFunc (Q := Q) (φB0 := φB0) hz₁ hz₂ hc₁ hc₂
  have hB : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φB0 = z₁ * c₁B0 + z₂ * c₂B0 + Q := by
    simp [fastEquilFunc_def]
  rcases lt_trichotomy φ₀ φB0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (by linarith [hanti hlt])]
  · rw [sub_self, show z₁ * c₁B0 + z₂ * c₂B0 + Q = 0 by linarith]
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (by linarith [hanti hgt])]

/-- Closed-form zeroth-order equilibrium potential $\phi_0^*$ for $Q = 0$:
$\phi_{B0} - \frac{1}{z_1 - z_2} \ln\frac{-z_2 c_{2B0}}{z_1 c_{1B0}}$. -/
noncomputable def fastEquilPhi0Q0 (z₁ z₂ φB0 c₁B0 c₂B0 : ℝ) : ℝ :=
  φB0 - Real.log (-z₂ * c₂B0 / (z₁ * c₁B0)) / (z₁ - z₂)

/-- Definitional equation for `fastEquilPhi0Q0`. -/
lemma fastEquilPhi0Q0_def (z₁ z₂ φB0 c₁B0 c₂B0 : ℝ) : fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0 =
    φB0 - Real.log (-z₂ * c₂B0 / (z₁ * c₁B0)) / (z₁ - z₂) := by rfl

private lemma fastEquil_rpow_aux {A B c d : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A ^ (-d / (c - d)) * B ^ (c / (c - d)) =
      Real.exp ((-d * Real.log A + c * Real.log B) / (c - d)) := by
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, ← Real.exp_add]; congr 1; ring

/-- Closed-form identity for $z_1 c_{10}^*$ at $Q = 0$. -/
theorem fastEquilC10Q0_eq {z₁ z₂ φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    z₁ * (c₁B0 * Real.exp (z₁ * (φB0 - fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0))) =
      (z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂)) := by
  have hA : 0 < z₁ * c₁B0 := mul_pos hz₁ hc₁
  have hB : 0 < -z₂ * c₂B0 := mul_pos (neg_pos.mpr hz₂) hc₂
  rw [fastEquilPhi0Q0_def, sub_sub_cancel, ← mul_assoc, fastEquil_rpow_aux hA hB,
    Real.log_div hB.ne' hA.ne']
  nth_rw 1 [← Real.exp_log hA]
  rw [← Real.exp_add]
  congr 1; field_simp [show z₁ - z₂ ≠ 0 by linarith]; ring

/-- Closed-form identity for $-z_2 c_{20}^*$ at $Q = 0$. -/
theorem fastEquilC20Q0_eq {z₁ z₂ φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    -z₂ * (c₂B0 * Real.exp (z₂ * (φB0 - fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0))) =
      (z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂)) := by
  have hA : 0 < z₁ * c₁B0 := mul_pos hz₁ hc₁
  have hB : 0 < -z₂ * c₂B0 := mul_pos (neg_pos.mpr hz₂) hc₂
  rw [fastEquilPhi0Q0_def, sub_sub_cancel, ← mul_assoc, fastEquil_rpow_aux hA hB,
    Real.log_div hB.ne' hA.ne']
  nth_rw 1 [← Real.exp_log hB]
  rw [← Real.exp_add]
  congr 1; field_simp [show z₁ - z₂ ≠ 0 by linarith]; ring

/-- At $Q = 0$, `fastEquilPhi0Q0` solves `fastEquilFunc z₁ z₂ 0 ... = 0`. -/
theorem fastEquilFunc_zero_eq_zero {z₁ z₂ φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    fastEquilFunc z₁ z₂ 0 φB0 c₁B0 c₂B0 (fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0) = 0 := by
  rw [fastEquilFunc_def]
  linarith [fastEquilC10Q0_eq (φB0 := φB0) hz₁ hz₂ hc₁ hc₂,
    fastEquilC20Q0_eq (φB0 := φB0) hz₁ hz₂ hc₁ hc₂]

/-- Zeroth-order fast-layer energy radicand
$2 \bigl(c_{1B0} - c_{1B0} e^{z_1(\phi_{B0} - \phi_0^*)}
+ c_{2B0} - c_{2B0} e^{z_2(\phi_{B0} - \phi_0^*)} - Q(\phi_{B0} - \phi_0^*)\bigr)$. -/
noncomputable def fastEnergyRadicand (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ : ℝ) : ℝ :=
  2 * (c₁B0 - c₁B0 * Real.exp (z₁ * (φB0 - φ₀)) +
    (c₂B0 - c₂B0 * Real.exp (z₂ * (φB0 - φ₀))) - Q * (φB0 - φ₀))

/-- Definitional equation for `fastEnergyRadicand`. -/
lemma fastEnergyRadicand_def (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ : ℝ) :
    fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ =
      2 * (c₁B0 - c₁B0 * Real.exp (z₁ * (φB0 - φ₀)) +
        (c₂B0 - c₂B0 * Real.exp (z₂ * (φB0 - φ₀))) - Q * (φB0 - φ₀)) := by rfl

private lemma fastPotential_deriv {z₁ z₂ Q c₁B0 c₂B0 x : ℝ} :
    HasDerivAt (fun s ↦ c₁B0 * Real.exp (z₁ * s) + c₂B0 * Real.exp (z₂ * s) + Q * s)
      (z₁ * c₁B0 * Real.exp (z₁ * x) + z₂ * c₂B0 * Real.exp (z₂ * x) + Q) x :=
  (((((hasDerivAt_id' x).const_mul z₁).exp.const_mul c₁B0).congr_deriv (by ring)).fun_add
    ((((hasDerivAt_id' x).const_mul z₂).exp.const_mul c₂B0).congr_deriv (by ring))).fun_add
    (by simpa using (hasDerivAt_id' x).const_mul Q)

/-- Strict positivity of `fastEnergyRadicand` whenever $z_1 c_{1B0} + z_2 c_{2B0} + Q \neq 0$. -/
theorem fastEnergyRadicand_pos {z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) :
    0 < fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ := by
  set V : ℝ → ℝ := fun s ↦ c₁B0 * Real.exp (z₁ * s) + c₂B0 * Real.exp (z₂ * s) + Q * s
  set dV : ℝ → ℝ := fun s ↦ z₁ * c₁B0 * Real.exp (z₁ * s) + z₂ * c₂B0 * Real.exp (z₂ * s) + Q
  have hdV_mono : StrictMono dV := fun a b hab ↦ by
    have h1 : z₁ * c₁B0 * Real.exp (z₁ * a) < z₁ * c₁B0 * Real.exp (z₁ * b) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (mul_pos hz₁ hc₁)
    have h2 : z₂ * c₂B0 * Real.exp (z₂ * a) < z₂ * c₂B0 * Real.exp (z₂ * b) :=
      mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (by nlinarith)) (mul_neg_of_neg_of_pos hz₂ hc₂)
    dsimp only [dV]; linarith
  have hne : φB0 - φ₀ ≠ 0 := fun h ↦ hq (by
    have h0 : dV 0 = 0 := (congrArg dV h.symm).trans hφ₀; simpa [dV] using h0)
  rw [show fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ = 2 * (V 0 - V (φB0 - φ₀)) by
    simp only [fastEnergyRadicand_def, V, mul_zero, Real.exp_zero, mul_one]; ring]
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V dV hlt
      (fun _ _ ↦ fastPotential_deriv.continuousAt.continuousWithinAt)
      (fun _ _ ↦ fastPotential_deriv)
    have hpos : 0 < dV c := (hφ₀ : dV (φB0 - φ₀) = 0) ▸ hdV_mono hc.1
    have : V 0 - V (φB0 - φ₀) = dV c * (0 - (φB0 - φ₀)) := by
      rw [hslope]; field_simp [sub_ne_zero.mpr hlt.ne']
    nlinarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V dV hgt
      (fun _ _ ↦ fastPotential_deriv.continuousAt.continuousWithinAt)
      (fun _ _ ↦ fastPotential_deriv)
    have hneg : dV c < 0 := (hφ₀ : dV (φB0 - φ₀) = 0) ▸ hdV_mono hc.2
    have : V (φB0 - φ₀) - V 0 = dV c * (φB0 - φ₀ - 0) := by
      rw [hslope]; field_simp [sub_ne_zero.mpr hgt.ne']
    nlinarith

/-- Nonnegativity of `fastEnergyRadicand` at any equilibrium root $\phi_0^*$. -/
theorem fastEnergyRadicand_nonneg {z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ = 0) :
    0 ≤ fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀ := by
  by_cases hq : z₁ * c₁B0 + z₂ * c₂B0 + Q = 0
  · have hsign := fastEquilPhi0_sub_sign hz₁ hz₂ hc₁ hc₂ hφ₀
    rw [hq, Real.sign_zero, Real.sign_eq_zero_iff, sub_eq_zero] at hsign
    simp [hsign, fastEnergyRadicand_def]
  · exact (fastEnergyRadicand_pos hz₁ hz₂ hc₁ hc₂ hφ₀ hq).le

/-- Closed-form expression for `fastEnergyRadicand` at $Q = 0$. -/
theorem fastEnergyRadicand_Q0_eq {z₁ z₂ φB0 c₁B0 c₂B0 : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    fastEnergyRadicand z₁ z₂ 0 φB0 c₁B0 c₂B0 (fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0) =
      2 * (c₁B0 + c₂B0 + (z₁ - z₂) / (z₁ * z₂) *
        ((z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂)))) := by
  have h1 := fastEquilC10Q0_eq (φB0 := φB0) hz₁ hz₂ hc₁ hc₂
  have h2 := fastEquilC20Q0_eq (φB0 := φB0) hz₁ hz₂ hc₁ hc₂
  set A := (z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂))
  have hc1 : c₁B0 * Real.exp (z₁ * (φB0 - fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0)) = A / z₁ := by
    rw [eq_div_iff hz₁.ne', mul_comm]; exact h1
  have hc2 : c₂B0 * Real.exp (z₂ * (φB0 - fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0)) = -A / z₂ := by
    rw [eq_div_iff hz₂.ne]; linarith
  rw [fastEnergyRadicand_def, hc1, hc2]; field_simp [hz₁.ne', hz₂.ne]; ring

/-! ### Part 2: Unified general-$Q$ first-order formulas and full-$d$ IFT expansion -/

/-- General-$Q$ first-order equilibrium potential $\phi_1^*$. -/
noncomputable def fastPhi1 (z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star : ℝ) : ℝ :=
  φB1 + z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star *
    (c₁B1 / c₁B0 - c₂B1 / c₂B0 + (1 - lam) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star)) -
    Q / sigmaVal z₁ z₂ Q c₁₀Star *
      (c₂B1 / c₂B0 + 2 * lam * c₂B0 + (lam + 1) * c₁B0 - 2 * lam * c₂₀Star - (lam + 1) * c₁₀Star)

/-- General-$Q$ first-order charge density $z_1 c_{11}^* = -z_2 c_{21}^*$. -/
noncomputable def fastZ1C11 (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) : ℝ :=
  z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star * (z₁ * c₁₀Star + Q) *
    (z₁ * (c₂B1 / c₂B0) - z₂ * (c₁B1 / c₁B0) + (z₁ - z₂) * wFunc z₁ z₂ lam c₁B0 c₂B0 +
      ((2 * (lam * z₁ - z₂) + (1 - lam) * z₂) * Q +
        2 * (lam * z₁ - z₂) * (z₁ - z₂) * c₁₀Star) / z₂)

/-- General-$Q$ first-order cation equilibrium concentration $c_{11}^*$. -/
noncomputable def fastC11 (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) : ℝ :=
  fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star / z₁

/-- General-$Q$ first-order anion equilibrium concentration $c_{21}^*$. -/
noncomputable def fastC21 (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) : ℝ :=
  -fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star / z₂

/-- General-$Q$ zeroth-order boundary electric field $u_0^*$ on $W^s$ (`dir = 1`) or
$W^u$ (`dir = -1`). -/
noncomputable def fastU0 (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir : ℝ) : ℝ :=
  dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) *
    Real.sqrt (fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star)

/-- General-$Q$ first-order boundary electric field $u_1^*$. -/
noncomputable def fastU1
    (lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star : ℝ) : ℝ :=
  ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) - (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) +
    (c₁B1 + c₂B1 - c₁₁Star - c₂₁Star) + (φ₁Star - φB1) * Q) / u₀Star

/-- Definitional equation for `fastPhi1`. -/
lemma fastPhi1_def (z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star : ℝ) :
    fastPhi1 z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star =
      φB1 + z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star *
        (c₁B1 / c₁B0 - c₂B1 / c₂B0 + (1 - lam) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star)) -
        Q / sigmaVal z₁ z₂ Q c₁₀Star *
          (c₂B1 / c₂B0 + 2 * lam * c₂B0 + (lam + 1) * c₁B0 -
            2 * lam * c₂₀Star - (lam + 1) * c₁₀Star) := by rfl

/-- Definitional equation for `fastZ1C11`. -/
lemma fastZ1C11_def (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) :
    fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star * (z₁ * c₁₀Star + Q) *
        (z₁ * (c₂B1 / c₂B0) - z₂ * (c₁B1 / c₁B0) + (z₁ - z₂) * wFunc z₁ z₂ lam c₁B0 c₂B0 +
          ((2 * (lam * z₁ - z₂) + (1 - lam) * z₂) * Q +
            2 * (lam * z₁ - z₂) * (z₁ - z₂) * c₁₀Star) / z₂) := by rfl

/-- Definitional equation for `fastC11`. -/
lemma fastC11_def (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) :
    fastC11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star / z₁ := by rfl

/-- Definitional equation for `fastC21`. -/
lemma fastC21_def (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) :
    fastC21 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      -fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star / z₂ := by rfl

/-- Definitional equation for `fastU0`. -/
lemma fastU0_def (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir : ℝ) :
    fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir =
      dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) *
        Real.sqrt (fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star) := by rfl

/-- Definitional equation for `fastU1`. -/
lemma fastU1_def
    (lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star : ℝ) :
    fastU1 lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star =
      ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) - (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) +
        (c₁B1 + c₂B1 - c₁₁Star - c₂₁Star) + (φ₁Star - φB1) * Q) / u₀Star := by rfl

/-- Strict Fréchet derivative of the rescaled local hard-sphere excess chemical potential
$(d, (\phi, c_1, c_2)) \mapsto \mu_{\mathrm{HS}}(d, \lambda d, \alpha d, c_1, c_2)$ at $d = 0$. -/
theorem hasStrictFDerivAt_muHS_zero (lam α : ℝ) (y : Fin 3 → ℝ) :
    HasStrictFDerivAt
      (fun p : ℝ × (Fin 3 → ℝ) ↦ muHS p.1 (lam * p.1) (α * p.1) (p.2 1) (p.2 2))
      (((1 + α) * y 1 + (lam + α) * y 2) • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)) (0, y) := by
  let p₀ : ℝ × (Fin 3 → ℝ) := (0, y)
  let pD := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
  let p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  let p2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have hD : HasStrictFDerivAt (fun p : ℝ × (Fin 3 → ℝ) ↦ 1 - p.1 * p.2 1 - lam * p.1 * p.2 2)
      ((-(y 1 + lam * y 2)) • pD) p₀ :=
    (((hasStrictFDerivAt_const (1 : ℝ) p₀).fun_sub
      ((pD.hasStrictFDerivAt (x := p₀)).fun_mul (p1.hasStrictFDerivAt (x := p₀)))).fun_sub
      (((pD.hasStrictFDerivAt (x := p₀)).const_mul lam).fun_mul
        (p2.hasStrictFDerivAt (x := p₀)))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [p₀, pD, p1, p2]; ring)
  have hD0_ne : (1 - p₀.1 * p₀.2 1 - lam * p₀.1 * p₀.2 2 : ℝ) ≠ 0 := by simp [p₀]
  rw [show (fun p : ℝ × (Fin 3 → ℝ) ↦ muHS p.1 (lam * p.1) (α * p.1) (p.2 1) (p.2 2)) =
    fun p ↦ -Real.log (1 - p.1 * p.2 1 - lam * p.1 * p.2 2) +
      (α * p.1 * (p.2 1 + p.2 2)) * (1 - p.1 * p.2 1 - lam * p.1 * p.2 2)⁻¹ by
    ext p; rw [muHS_def, div_eq_mul_inv]]
  exact ((((Real.hasStrictDerivAt_log hD0_ne).comp_hasStrictFDerivAt p₀ hD).fun_neg).fun_add
    ((((pD.hasStrictFDerivAt (x := p₀)).const_mul α).fun_mul
      ((p1.hasStrictFDerivAt (x := p₀)).fun_add (p2.hasStrictFDerivAt (x := p₀)))).fun_mul
      ((hasStrictDerivAt_inv hD0_ne).comp_hasStrictFDerivAt p₀ hD))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [p₀, pD, p1, p2]; ring)

private lemma hasStrictDerivAt_isLittleO_zero {f : ℝ → ℝ} {f' : ℝ} (hf : HasStrictDerivAt f f' 0) :
    (fun d ↦ f d - (f 0 + f' * d)) =o[nhds 0] id :=
  hf.hasDerivAt.isLittleO.congr (fun d ↦ by simp [smul_eq_mul]; ring) (fun _ ↦ sub_zero _)

/-- Full-$d$ implicit-function matching and $o(d)$ asymptotic expansions for general permanent
charge $Q \in \mathbb{R}$ and smooth boundary curves $(\phi_B(d), c_{1B}(d), c_{2B}(d))$. -/
theorem fastLayer_ift_expansion {z₁ z₂ lam Q φB0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₀Star dir : ℝ}
    {φB c₁B c₂B : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB : HasStrictDerivAt φB φB1 0) (hc₁B : HasStrictDerivAt c₁B c₁B1 0)
    (hc₂B : HasStrictDerivAt c₂B c₂B1 0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) (hdir : dir = 1 ∨ dir = -1) :
    let c₁₀Star := c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))
    let c₂₀Star := c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))
    let φ₁Star := fastPhi1 z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star
    let c₁₁Star := fastC11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let c₂₁Star := fastC21 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let u₀Star := fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir
    let u₁Star :=
      fastU1 lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star
    ∃ φStar c₁Star c₂Star uB : ℝ → ℝ,
      φStar 0 = φ₀Star ∧ c₁Star 0 = c₁₀Star ∧ c₂Star 0 = c₂₀Star ∧ uB 0 = u₀Star ∧
      HasStrictDerivAt φStar φ₁Star 0 ∧ HasStrictDerivAt c₁Star c₁₁Star 0 ∧
      HasStrictDerivAt c₂Star c₂₁Star 0 ∧ HasStrictDerivAt uB u₁Star 0 ∧
      ((fun d ↦ φStar d - (φ₀Star + φ₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ c₁Star d - (c₁₀Star + c₁₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ c₂Star d - (c₂₀Star + c₂₁Star * d)) =o[nhds 0] id) ∧
      ((fun d ↦ uB d - (u₀Star + u₁Star * d)) =o[nhds 0] id) ∧
      ∀ᶠ d in nhds 0,
        0 < c₁B d ∧ 0 < c₂B d ∧ 0 < 1 - d * c₁B d - lam * d * c₂B d ∧
        0 < c₁Star d ∧ 0 < c₂Star d ∧ 0 < 1 - d * c₁Star d - lam * d * c₂Star d ∧
        psi1Full z₁ lam d (φStar d) (c₁Star d) (c₂Star d) =
          psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d) ∧
        psi2Full z₂ lam d (φStar d) (c₁Star d) (c₂Star d) =
          psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d) ∧
        z₁ * c₁Star d + z₂ * c₂Star d + Q = 0 ∧
        energyFull lam Q d (φB d) (uB d) (c₁B d) (c₂B d) =
          energyFull lam Q d (φStar d) 0 (c₁Star d) (c₂Star d) ∧
        uB d ≠ 0 ∧ Real.sign (uB d) = dir * Real.sign (z₁ * c₁B d + z₂ * c₂B d + Q) := by
  intro c₁₀Star c₂₀Star φ₁Star c₁₁Star c₂₁Star u₀Star u₁Star
  have hc₁₀ : 0 < c₁₀Star := mul_pos hc₁ (Real.exp_pos _)
  have hc₂₀ : 0 < c₂₀Star := mul_pos hc₂ (Real.exp_pos _)
  have hQ0 : z₁ * c₁₀Star + z₂ * c₂₀Star + Q = 0 := by
    simpa [c₁₀Star, c₂₀Star, fastEquilFunc_def, mul_assoc] using hφ₀
  have hc₂₀_eq : c₂₀Star = -(z₁ * c₁₀Star + Q) / z₂ := by rw [eq_div_iff hz₂.ne]; linarith
  have hσ_pos : 0 < sigmaVal z₁ z₂ Q c₁₀Star := sigmaVal_pos hz₁ hz₂ hc₁₀ (by rwa [← hc₂₀_eq])
  have hσ_eq : z₁ ^ 2 * c₁₀Star + z₂ ^ 2 * c₂₀Star = sigmaVal z₁ z₂ Q c₁₀Star := by
    rw [sigmaVal_apply, hc₂₀_eq]; field_simp [hz₂.ne]; ring
  set A₁ : ℝ := z₁ * φB1 + c₁B1 / c₁B0 + 2 * c₁B0 + (lam + 1) * c₂B0 -
    2 * c₁₀Star - (lam + 1) * c₂₀Star
  set A₂ : ℝ := z₂ * φB1 + c₂B1 / c₂B0 + 2 * lam * c₂B0 + (lam + 1) * c₁B0 -
    2 * lam * c₂₀Star - (lam + 1) * c₁₀Star
  have hzz : z₁ - z₂ ≠ 0 := by linarith
  have hq_ne : z₁ * c₁₀Star + Q ≠ 0 := fun h ↦ by rw [h, neg_zero, zero_div] at hc₂₀_eq; linarith
  have hlin1 : z₁ * φ₁Star + c₁₁Star / c₁₀Star - A₁ = 0 := by
    simp only [φ₁Star, c₁₁Star, fastPhi1_def, fastC11_def, fastZ1C11_def, A₁, wFunc_apply]
    rw [hc₂₀_eq]; field_simp [hz₁.ne', hz₂.ne, hzz, hc₁.ne', hc₂.ne', hc₁₀.ne', hσ_pos.ne']
    rw [sigmaVal_apply]; ring
  have hlin2 : z₂ * φ₁Star + c₂₁Star / c₂₀Star - A₂ = 0 := by
    simp only [φ₁Star, c₂₁Star, fastPhi1_def, fastC21_def, fastZ1C11_def, A₂, wFunc_apply]
    rw [hc₂₀_eq]; field_simp [hz₁.ne', hz₂.ne, hzz, hc₁.ne', hc₂.ne', hq_ne, hσ_pos.ne']
    rw [sigmaVal_apply]; ring
  have hlin3 : z₁ * c₁₁Star + z₂ * c₂₁Star = 0 := by
    simp only [c₁₁Star, c₂₁Star, fastC11_def, fastC21_def]; field_simp [hz₁.ne', hz₂.ne]; ring
  let y₀ : Fin 3 → ℝ := ![φ₀Star, c₁₀Star, c₂₀Star]
  let leftFun : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦
    ![psi1Full z₁ lam p.1 (p.2 0) (p.2 1) (p.2 2) -
        psi1Full z₁ lam p.1 (φB p.1) (c₁B p.1) (c₂B p.1),
      psi2Full z₂ lam p.1 (p.2 0) (p.2 1) (p.2 2) -
        psi2Full z₂ lam p.1 (φB p.1) (c₁B p.1) (c₂B p.1),
      z₁ * p.2 1 + z₂ * p.2 2 + Q]
  let pD := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
  let pS := ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)
  let p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp pS
  let p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp pS
  let p2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp pS
  let L0 := z₁ • p0 + c₁₀Star⁻¹ • p1 - A₁ • pD
  let L1 := z₂ • p0 + c₂₀Star⁻¹ • p2 - A₂ • pD
  let L2 := z₁ • p1 + z₂ • p2
  let leftDeriv : ℝ × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![L0, L1, L2]
  have hBcurve : HasStrictFDerivAt (fun d : ℝ ↦ (d, ![φB d, c₁B d, c₂B d]))
      ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.pi fun i : Fin 3 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (![φB1, c₁B1, c₂B1] i))) 0 :=
    (hasStrictFDerivAt_id (0 : ℝ)).prodMk (hasStrictFDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> simp [hφB.hasStrictFDerivAt, hc₁B.hasStrictFDerivAt, hc₂B.hasStrictFDerivAt])
  have hBval : ((0 : ℝ), ![φB 0, c₁B 0, c₂B 0]) = (0, ![φB0, c₁B0, c₂B0]) :=
    Prod.ext rfl (by ext i; fin_cases i <;> simp [hφB0, hc₁B0, hc₂B0])
  have hmuB : ∀ α : ℝ, HasStrictDerivAt (fun d ↦ muHS d (lam * d) (α * d) (c₁B d) (c₂B d))
      ((1 + α) * c₁B0 + (lam + α) * c₂B0) 0 := fun α ↦
    (((hBval ▸ hasStrictFDerivAt_muHS_zero lam α ![φB0, c₁B0, c₂B0]).comp (0 : ℝ)
      hBcurve).hasStrictDerivAt).congr_deriv (by
      change ((1 + α) * c₁B0 + (lam + α) * c₂B0) * 1 = _; ring)
  have hpsiB_deriv : ∀ {z α c0 c1 : ℝ} {cB : ℝ → ℝ},
      0 < c0 → cB 0 = c0 → HasStrictDerivAt cB c1 0 →
      HasStrictDerivAt
        (fun d ↦ z * φB d + Real.log (cB d) + muHS d (lam * d) (α * d) (c₁B d) (c₂B d))
        (z * φB1 + c1 / c0 + (1 + α) * c₁B0 + (lam + α) * c₂B0) 0 :=
    fun {z α c0 c1 cB} hc0 hcB0 hcB ↦
      (((hφB.const_mul z).fun_add
        ((Real.hasStrictDerivAt_log (hcB0 ▸ hc0.ne')).comp 0 hcB)).fun_add
        (hmuB α)).congr_deriv (by rw [hcB0, div_eq_inv_mul]; ring)
  have hpsiB1 : HasStrictDerivAt (fun d ↦ psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d))
      (z₁ * φB1 + c₁B1 / c₁B0 + (1 + 1) * c₁B0 + (lam + 1) * c₂B0) 0 :=
    (hpsiB_deriv hc₁ hc₁B0 hc₁B (z := z₁) (α := 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun d ↦ by simp [psi1Full_def])
  have hpsiB2 := (hpsiB_deriv hc₂ hc₂B0 hc₂B (z := z₂) (α := lam)).congr_of_eventuallyEq
    (Eventually.of_forall fun d ↦ (psi2Full_def ..).symm)
  have hleft : HasStrictFDerivAt leftFun leftDeriv (0, y₀) := by
    rw [hasStrictFDerivAt_pi]; intro i; fin_cases i
    · change HasStrictFDerivAt (fun p ↦ leftFun p 0) L0 (0, y₀)
      have h1 := (((p0.hasStrictFDerivAt (x := (0, y₀))).const_mul z₁).fun_add
        ((Real.hasStrictDerivAt_log (by change c₁₀Star ≠ 0; exact hc₁₀.ne')).comp_hasStrictFDerivAt
          (0, y₀) (p1.hasStrictFDerivAt (x := (0, y₀))))).fun_add
        (hasStrictFDerivAt_muHS_zero lam 1 y₀)
      rw [show (fun p : ℝ × (Fin 3 → ℝ) ↦ leftFun p 0) = fun i : ℝ × (Fin 3 → ℝ) ↦
        (z₁ * p0 i + (Real.log ∘ ⇑p1) i) + muHS i.1 (lam * i.1) (1 * i.1) (i.2 1) (i.2 2) -
          ((fun d ↦ psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d)) ∘ ⇑pD) i by
        ext p; dsimp only [leftFun, p0, p1, pD, pS]; simp [psi1Full_def]]
      exact (h1.fun_sub (hpsiB1.comp_hasStrictFDerivAt (0, y₀) pD.hasStrictFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dd, dy⟩ ↦ by
          change (z₁ * dy 0 + c₁₀Star⁻¹ * dy 1 + ((1 + 1) * c₁₀Star + (lam + 1) * c₂₀Star) * dd) -
            (z₁ * φB1 + c₁B1 / c₁B0 + (1 + 1) * c₁B0 + (lam + 1) * c₂B0) * dd =
            z₁ * dy 0 + c₁₀Star⁻¹ * dy 1 - A₁ * dd; dsimp only [A₁]; ring)
    · change HasStrictFDerivAt (fun p ↦ leftFun p 1) L1 (0, y₀)
      have h1 := (((p0.hasStrictFDerivAt (x := (0, y₀))).const_mul z₂).fun_add
        ((Real.hasStrictDerivAt_log (by change c₂₀Star ≠ 0; exact hc₂₀.ne')).comp_hasStrictFDerivAt
          (0, y₀) (p2.hasStrictFDerivAt (x := (0, y₀))))).fun_add
        (hasStrictFDerivAt_muHS_zero lam lam y₀)
      rw [show (fun p : ℝ × (Fin 3 → ℝ) ↦ leftFun p 1) = fun i : ℝ × (Fin 3 → ℝ) ↦
        (z₂ * p0 i + (Real.log ∘ ⇑p2) i) + muHS i.1 (lam * i.1) (lam * i.1) (i.2 1) (i.2 2) -
          ((fun d ↦ psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d)) ∘ ⇑pD) i by
        ext p; dsimp only [leftFun, p0, p2, pD, pS]; simp [psi2Full_def]]
      exact (h1.fun_sub (hpsiB2.comp_hasStrictFDerivAt (0, y₀) pD.hasStrictFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dd, dy⟩ ↦ by
          change (z₂ * dy 0 + c₂₀Star⁻¹ * dy 2 +
              ((1 + lam) * c₁₀Star + (lam + lam) * c₂₀Star) * dd) -
            (z₂ * φB1 + c₂B1 / c₂B0 + (1 + lam) * c₁B0 + (lam + lam) * c₂B0) * dd =
            z₂ * dy 0 + c₂₀Star⁻¹ * dy 2 - A₂ * dd; dsimp only [A₂]; ring)
    · change HasStrictFDerivAt (fun p ↦ leftFun p 2) L2 (0, y₀)
      exact ((((p1.hasStrictFDerivAt (x := (0, y₀))).const_mul z₁).fun_add
        ((p2.hasStrictFDerivAt (x := (0, y₀))).const_mul z₂)).fun_add
        (hasStrictFDerivAt_const Q (0, y₀))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [L2, p1, p2, pS])
  have hL_apply : ∀ t dy, leftDeriv (t, dy) =
      ![z₁ * dy 0 + c₁₀Star⁻¹ * dy 1 - A₁ * t,
        z₂ * dy 0 + c₂₀Star⁻¹ * dy 2 - A₂ * t, z₁ * dy 1 + z₂ * dy 2] := fun t dy ↦ by
    ext i; fin_cases i <;> simp [leftDeriv, L0, L1, L2, pD, p0, p1, p2, pS]
  have hBsolve : ∀ r : Fin 3 → ℝ, ∃ dy : Fin 3 → ℝ, leftDeriv (0, dy) = r := fun r ↦ by
    let dφ := (z₁ * c₁₀Star * r 0 + z₂ * c₂₀Star * r 1 - r 2) / sigmaVal z₁ z₂ Q c₁₀Star
    refine ⟨![dφ, c₁₀Star * (r 0 - z₁ * dφ), c₂₀Star * (r 1 - z₂ * dφ)], ?_⟩
    rw [hL_apply]; ext i; fin_cases i
    · change z₁ * dφ + c₁₀Star⁻¹ * (c₁₀Star * (r 0 - z₁ * dφ)) - A₁ * 0 = r 0
      field_simp [hc₁₀.ne']; ring
    · change z₂ * dφ + c₂₀Star⁻¹ * (c₂₀Star * (r 1 - z₂ * dφ)) - A₂ * 0 = r 1
      field_simp [hc₂₀.ne']; ring
    · change z₁ * (c₁₀Star * (r 0 - z₁ * dφ)) + z₂ * (c₂₀Star * (r 1 - z₂ * dφ)) = r 2
      dsimp only [dφ]; field_simp [hσ_pos.ne']
      linear_combination -(z₁ * c₁₀Star * r 0 + z₂ * c₂₀Star * r 1 - r 2) * hσ_eq
  have hcompl : IsCompl leftDeriv.ker pD.ker := by
    rw [isCompl_iff]; refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · ext ⟨t, dy⟩
      simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Submodule.mem_bot, Prod.mk_eq_zero]
      refine ⟨fun ⟨hL, ht⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact ⟨map_zero leftDeriv, rfl⟩⟩
      have ht0 : t = 0 := ht; rw [ht0, hL_apply] at hL
      have h0 := congrFun hL 0; have h1 := congrFun hL 1; have h2 := congrFun hL 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero, Pi.zero_apply] at h0 h1 h2
      have hdy1 : dy 1 = -z₁ * c₁₀Star * dy 0 := by
        have := congrArg (· * c₁₀Star) h0; field_simp [hc₁₀.ne'] at this; linarith
      have hdy2 : dy 2 = -z₂ * c₂₀Star * dy 0 := by
        have := congrArg (· * c₂₀Star) h1; field_simp [hc₂₀.ne'] at this; linarith
      have hdy0 : dy 0 = 0 := by
        have hsum : -(z₁ ^ 2 * c₁₀Star + z₂ ^ 2 * c₂₀Star) * dy 0 = 0 := by
          linear_combination h2 - z₁ * hdy1 - z₂ * hdy2
        rw [hσ_eq] at hsum; exact (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr hσ_pos.ne')
      refine ⟨ht0, ?_⟩; ext i; fin_cases i <;> simp [hdy0, hdy1, hdy2]
    · intro ⟨t, dy⟩ _; rw [Submodule.mem_sup]
      obtain ⟨dy', hdy'⟩ := hBsolve (leftDeriv (t, dy))
      refine ⟨(t, dy - dy'), ?_, (0, dy'), by simp [pD], by simp⟩
      change leftDeriv (t, dy - dy') = 0
      rw [show (t, dy - dy') = (t, dy) - (0, dy') by simp, map_sub, hdy', sub_self]
  let ifd : ImplicitFunctionData ℝ (ℝ × (Fin 3 → ℝ)) (Fin 3 → ℝ) ℝ :=
    { leftFun := leftFun, leftDeriv := leftDeriv, rightFun := Prod.fst, rightDeriv := pD,
      pt := (0, y₀), hasStrictFDerivAt_leftFun := hleft,
      hasStrictFDerivAt_rightFun := pD.hasStrictFDerivAt,
      range_leftDeriv := eq_top_iff.mpr fun r _ ↦ let ⟨dy, hdy⟩ := hBsolve r; ⟨(0, dy), hdy⟩,
      range_rightDeriv := eq_top_iff.mpr fun t _ ↦ ⟨(t, 0), rfl⟩, isCompl_ker := hcompl }
  have hpt0 : leftFun (0, y₀) = 0 := by
    ext i; fin_cases i
    · change psi1Full z₁ lam 0 φ₀Star c₁₀Star c₂₀Star - psi1Full z₁ lam 0 (φB 0) (c₁B 0) (c₂B 0) = 0
      rw [hφB0, hc₁B0, hc₂B0, psi1Full_def, psi1Full_def, muHS_def, muHS_def]
      simp only [zero_mul, mul_zero, sub_zero, zero_div, add_zero, Real.log_one, neg_zero]
      rw [show c₁₀Star = c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)) from rfl,
        Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    · change psi2Full z₂ lam 0 φ₀Star c₁₀Star c₂₀Star - psi2Full z₂ lam 0 (φB 0) (c₁B 0) (c₂B 0) = 0
      rw [hφB0, hc₁B0, hc₂B0, psi2Full_def, psi2Full_def, muHS_def, muHS_def]
      simp only [zero_mul, mul_zero, sub_zero, zero_div, add_zero, Real.log_one, neg_zero]
      rw [show c₂₀Star = c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)) from rfl,
        Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    · exact hQ0
  let v₁ : Fin 3 → ℝ := ![φ₁Star, c₁₁Star, c₂₁Star]
  let g'inv : ℝ →L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight v₁)
  have hgderiv : HasStrictFDerivAt (ifd.implicitFunction 0) g'inv 0 := hpt0 ▸
    ifd.hasStrictFDerivAt_implicitFunction g'inv
      (ContinuousLinearMap.ext fun t ↦ by simp [ifd, pD, g'inv])
      (ContinuousLinearMap.ext fun t ↦ by
        change leftDeriv (t, t • v₁) = 0; rw [hL_apply]; ext i; fin_cases i
        · change z₁ * (t * φ₁Star) + c₁₀Star⁻¹ * (t * c₁₁Star) - A₁ * t = 0
          linear_combination t * (by simpa only [div_eq_inv_mul] using hlin1 :
            z₁ * φ₁Star + c₁₀Star⁻¹ * c₁₁Star - A₁ = 0)
        · change z₂ * (t * φ₁Star) + c₂₀Star⁻¹ * (t * c₂₁Star) - A₂ * t = 0
          linear_combination t * (by simpa only [div_eq_inv_mul] using hlin2 :
            z₂ * φ₁Star + c₂₀Star⁻¹ * c₂₁Star - A₂ = 0)
        · change z₁ * (t * c₁₁Star) + z₂ * (t * c₂₁Star) = 0; linear_combination t * hlin3)
  let φStar : ℝ → ℝ := fun d ↦ (ifd.implicitFunction 0 d).2 0
  let c₁Star : ℝ → ℝ := fun d ↦ (ifd.implicitFunction 0 d).2 1
  let c₂Star : ℝ → ℝ := fun d ↦ (ifd.implicitFunction 0 d).2 2
  have hval0 : ifd.implicitFunction 0 0 = (0, y₀) := by
    have h := ifd.toOpenPartialHomeomorph.left_inv ifd.pt_mem_toOpenPartialHomeomorph_source
    rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply,
      ← ImplicitFunctionData.implicitFunction_apply] at h
    exact hpt0 ▸ h
  have hφ0_eq : φStar 0 = φ₀Star := by simp [φStar, hval0, y₀]
  have hc10_eq : c₁Star 0 = c₁₀Star := by simp [c₁Star, hval0, y₀]
  have hc20_eq : c₂Star 0 = c₂₀Star := by simp [c₂Star, hval0, y₀]
  have hφd : HasStrictDerivAt φStar φ₁Star 0 := by
    simpa [φStar, g'inv, v₁, p0, pS] using (p0.hasStrictFDerivAt.comp 0 hgderiv).hasStrictDerivAt
  have hc1d : HasStrictDerivAt c₁Star c₁₁Star 0 := by
    simpa [c₁Star, g'inv, v₁, p1, pS] using (p1.hasStrictFDerivAt.comp 0 hgderiv).hasStrictDerivAt
  have hc2d : HasStrictDerivAt c₂Star c₂₁Star 0 := by
    simpa [c₂Star, g'inv, v₁, p2, pS] using (p2.hasStrictFDerivAt.comp 0 hgderiv).hasStrictDerivAt
  have hev_prod : ∀ᶠ d in nhds 0,
      leftFun (ifd.implicitFunction 0 d) = 0 ∧ (ifd.implicitFunction 0 d).1 = d := by
    have h1 := ifd.prodFun_implicitFunction
    rw [show ifd.prodFun ifd.pt = ((0 : Fin 3 → ℝ), (0 : ℝ)) by
      rw [ImplicitFunctionData.prodFun_apply]; exact Prod.ext hpt0 rfl] at h1
    exact h1.curry_nhds.self_of_nhds.mono fun d hd ↦ by
      rw [ImplicitFunctionData.prodFun_apply] at hd
      exact ⟨congrArg Prod.fst hd, congrArg Prod.snd hd⟩
  let rad : ℝ → ℝ := fun d ↦
    2 * ((c₁B d + c₂B d) / (1 - d * c₁B d - lam * d * c₂B d) -
      (c₁Star d + c₂Star d) / (1 - d * c₁Star d - lam * d * c₂Star d) - Q * (φB d - φStar d))
  have hrad0 : rad 0 = fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star := by
    simp only [rad, hφB0, hc₁B0, hc₂B0, hφ0_eq, hc10_eq, hc20_eq, zero_mul, sub_zero,
      fastEnergyRadicand_def, c₁₀Star, c₂₀Star]; ring
  have hrad_pos : 0 < rad 0 := hrad0 ▸ fastEnergyRadicand_pos hz₁ hz₂ hc₁ hc₂ hφ₀ hq
  have hquot_deriv : ∀ {f₁ f₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ},
      f₁ 0 = a₁ → f₂ 0 = a₂ → HasStrictDerivAt f₁ b₁ 0 → HasStrictDerivAt f₂ b₂ 0 →
      HasStrictDerivAt (fun d ↦ (f₁ d + f₂ d) / (1 - d * f₁ d - lam * d * f₂ d))
        ((a₁ + a₂) * (a₁ + lam * a₂) + (b₁ + b₂)) 0 :=
    fun {f₁ f₂ a₁ a₂ b₁ b₂} hf10 hf20 hf1 hf2 ↦ by
    have hD : HasStrictDerivAt (fun d ↦ 1 - d * f₁ d - lam * d * f₂ d) (-(a₁ + lam * a₂)) 0 :=
      (((hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasStrictDerivAt_id (0 : ℝ)).fun_mul hf1)).fun_sub
        (((hasStrictDerivAt_id (0 : ℝ)).const_mul lam).fun_mul hf2)).congr_deriv
        (by simp [hf10, hf20]; ring)
    exact ((hf1.fun_add hf2).fun_div hD (by simp [hf10, hf20])).congr_deriv
      (by simp [hf10, hf20]; ring)
  let s₀ : ℝ := dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q)
  have hs_cases : s₀ = 1 ∨ s₀ = -1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hq with hs | hs <;>
      rcases hdir with rfl | rfl <;> simp [s₀, hs]
  have hs₀_sq : s₀ ^ 2 = 1 := by rcases hs_cases with h | h <;> simp [h]
  have hs0_ne : s₀ ≠ 0 := by rcases hs_cases with h | h <;> simp [h]
  let uB : ℝ → ℝ := fun d ↦ s₀ * Real.sqrt (rad d)
  have huB0 : uB 0 = u₀Star := by simp [uB, s₀, u₀Star, fastU0_def, hrad0]
  have hu0_ne : u₀Star ≠ 0 := huB0 ▸ mul_ne_zero hs0_ne (Real.sqrt_pos.mpr hrad_pos).ne'
  have hrad_deriv : HasStrictDerivAt rad (2 * (u₀Star * u₁Star)) 0 :=
    ((((hquot_deriv hc₁B0 hc₂B0 hc₁B hc₂B).fun_sub (hquot_deriv hc10_eq hc20_eq hc1d hc2d)).fun_sub
      ((hφB.fun_sub hφd).const_mul Q)).const_mul 2).congr_deriv
      (by simp only [u₁Star, fastU1_def]; field_simp [hu0_ne]; ring)
  have huBd : HasStrictDerivAt uB u₁Star 0 :=
    (((Real.hasStrictDerivAt_sqrt hrad_pos.ne').comp 0 hrad_deriv).const_mul s₀).congr_deriv (by
      rw [show u₀Star = s₀ * Real.sqrt (rad 0) by rw [← huB0]]
      field_simp [(Real.sqrt_pos.mpr hrad_pos).ne', hs0_ne]; linear_combination u₁Star * hs₀_sq)
  have hc1B_c := hc₁B.hasDerivAt.continuousAt; have hc2B_c := hc₂B.hasDerivAt.continuousAt
  have hc1S_c := hc1d.hasDerivAt.continuousAt; have hc2S_c := hc2d.hasDerivAt.continuousAt
  have hD_ev : ∀ {f₁ f₂ : ℝ → ℝ}, ContinuousAt f₁ 0 → ContinuousAt f₂ 0 →
      ∀ᶠ d in nhds 0, 0 < 1 - d * f₁ d - lam * d * f₂ d := fun hc1 hc2 ↦
    (((continuousAt_const.sub (continuousAt_id.mul hc1)).sub
      ((continuousAt_const.mul continuousAt_id).mul hc2))).eventually
      (isOpen_Ioi.mem_nhds (by simp))
  have hq_ev : ∀ᶠ d in nhds 0,
      Real.sign (z₁ * c₁B d + z₂ * c₂B d + Q) = Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) := by
    have hc : ContinuousAt (fun d ↦ z₁ * c₁B d + z₂ * c₂B d + Q) 0 :=
      ((continuousAt_const.mul hc1B_c).add (continuousAt_const.mul hc2B_c)).add continuousAt_const
    rcases hq.lt_or_gt with hlt | hgt
    · exact (hc.eventually (isOpen_Iio.mem_nhds (by simpa [hc₁B0, hc₂B0] using hlt))).mono
        fun d hd ↦ by rw [Real.sign_of_neg hd, Real.sign_of_neg hlt]
    · exact (hc.eventually (isOpen_Ioi.mem_nhds (by simpa [hc₁B0, hc₂B0] using hgt))).mono
        fun d hd ↦ by rw [Real.sign_of_pos hd, Real.sign_of_pos hgt]
  refine ⟨φStar, c₁Star, c₂Star, uB, hφ0_eq, hc10_eq, hc20_eq, huB0,
    hφd, hc1d, hc2d, huBd,
    hφ0_eq ▸ hasStrictDerivAt_isLittleO_zero hφd, hc10_eq ▸ hasStrictDerivAt_isLittleO_zero hc1d,
    hc20_eq ▸ hasStrictDerivAt_isLittleO_zero hc2d, huB0 ▸ hasStrictDerivAt_isLittleO_zero huBd, ?_⟩
  filter_upwards [hev_prod, hc1B_c.eventually (isOpen_Ioi.mem_nhds (hc₁B0 ▸ hc₁)),
    hc2B_c.eventually (isOpen_Ioi.mem_nhds (hc₂B0 ▸ hc₂)), hD_ev hc1B_c hc2B_c,
    hc1S_c.eventually (isOpen_Ioi.mem_nhds (hc10_eq ▸ hc₁₀)),
    hc2S_c.eventually (isOpen_Ioi.mem_nhds (hc20_eq ▸ hc₂₀)), hD_ev hc1S_c hc2S_c,
    hrad_deriv.hasDerivAt.continuousAt.eventually (isOpen_Ioi.mem_nhds hrad_pos), hq_ev] with
    d ⟨hL, hd_eq⟩ h1 h2 h3 h4 h5 h6 h7 h8
  have hL0 : leftFun (ifd.implicitFunction 0 d) 0 = 0 := congrFun hL 0
  have hL1 : leftFun (ifd.implicitFunction 0 d) 1 = 0 := congrFun hL 1
  have hL2 : leftFun (ifd.implicitFunction 0 d) 2 = 0 := congrFun hL 2
  simp only [leftFun, φStar, c₁Star, c₂Star, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hL0 hL1 hL2 ⊢
  rw [hd_eq, sub_eq_zero] at hL0 hL1
  have hE : energyFull lam Q d (φB d) (uB d) (c₁B d) (c₂B d) =
      energyFull lam Q d (φStar d) 0 (c₁Star d) (c₂Star d) := by
    simp only [energyFull_def, uB, mul_pow, Real.sq_sqrt h7.le, hs₀_sq, one_mul, rad]; ring
  have hs_pos : 0 < Real.sqrt (rad d) := Real.sqrt_pos.mpr h7
  have hu_sign : Real.sign (uB d) = dir * Real.sign (z₁ * c₁B d + z₂ * c₂B d + Q) := by
    rw [h8, show dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) = s₀ from rfl]; simp only [uB]
    rcases hs_cases with hs | hs
    · rw [hs, one_mul, Real.sign_of_pos hs_pos]
    · rw [hs, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hs_pos)]
  exact ⟨h1, h2, h3, h4, h5, h6, hL0, hL1, hL2, hE, mul_ne_zero hs0_ne hs_pos.ne', hu_sign⟩


end Papers.arxiv_2203_09113
