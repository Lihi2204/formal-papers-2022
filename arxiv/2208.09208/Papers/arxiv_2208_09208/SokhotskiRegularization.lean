/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_09208.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sokhotski--Plemelj Regularization of the Long-Coherence Magnetic Integral

This module formalizes Appendix D of *Gauge-Invariant Semi-Discrete Wigner Theory*
(`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213 (2022)) on canonical `Mathlib` and
`PaperLib.Analysis.Complex.SokhotskiLimit` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.magneticCouplingConst`,
  `Papers.arxiv_2208_09208.regularizedFirstMagneticIntegral`: complex magnetic coupling constant
  `C = B(y) e / (i ℏ m)` and exponentially damped double integral `I_α`.
* `Papers.arxiv_2208_09208.printedIbyPartsRHS`,
  `Papers.arxiv_2208_09208.repairedIbyPartsRHS`,
  `Papers.arxiv_2208_09208.regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS`,
  `Papers.arxiv_2208_09208.regularizedFirstMagneticIntegral_eq_poisson`,
  `Papers.arxiv_2208_09208.erratum3_IbyParts_printed_sign_counterexample`: integration-by-parts
  evaluation into Sokhotski--Plemelj Cauchy and Lorentzian (Poisson) kernels, together with a
  smooth compactly supported genuine-carrier counterexample to the printed leading minus sign in
  `\eqref{IbyParts}`.
* `Papers.arxiv_2208_09208.tendsto_regularizedFirstMagneticIntegral_sokhotski`,
  `Papers.arxiv_2208_09208.tendsto_regularizedFirstMagneticIntegral_magneticCouplingConst`:
  right-hand (`α → 0⁺`) Sokhotski--Plemelj limit recovering `(B(y) e / m) P_x ∂_{P_y} f_w`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Appendix D, `main.tex:1264-1337` and `\eqref{IbyParts}`:
  `magneticCouplingConst`, `regularizedFirstMagneticIntegral`, `printedIbyPartsRHS`,
  `repairedIbyPartsRHS`, `regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS`,
  `regularizedFirstMagneticIntegral_eq_poisson`, `erratum3_IbyParts_printed_sign_counterexample`,
  `tendsto_regularizedFirstMagneticIntegral_sokhotski`,
  `tendsto_regularizedFirstMagneticIntegral_magneticCouplingConst`.

## Formalization Notes

* In Appendix D (`\eqref{IbyParts}`, `main.tex` line 1307), the final displayed right-hand side
  carries a leading minus sign `-ℏ C P_x / (2π)`: integrating by parts in `ξ_y` and evaluating the
  damped half-line Laplace--Fourier integrals yields `+(ℏ C P_x / (2π))` (proved in
  `regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS`, with concrete smooth compactly
  supported bump counterexample `erratum3_IbyParts_printed_sign_counterexample`). When passing to
  the `α → 0⁺` limit in line 1333, the source omits the chain-rule minus sign in
  `∂_{ξ_y}[f_w(P_y - ξ_y)] = -(∂_{P_y} f_w)(P_y - ξ_y)`, canceling the sign discrepancy in
  `\eqref{IbyParts}` so that the final limit `I = (B(y) e / m) P_x ∂_{P_y} f_w` (`main.tex` line
  1333 and `\eqref{firstmagneticI}`) holds as stated.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Matrix

namespace Papers.arxiv_2208_09208

section SokhotskiRegularization

/-- Complex magnetic coupling constant `C = B(y) e / (i ℏ m)` for the linear magnetic profile
`B(y) = B₀ + B₁ y`. -/
def magneticCouplingConst (ℏ e m B₀ B₁ y : ℝ) : ℂ :=
  ((linearMagneticScalar B₀ B₁ y * e : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ) * (m : ℂ))

/-- Defining formula for `magneticCouplingConst`. -/
theorem magneticCouplingConst_def (ℏ e m B₀ B₁ y : ℝ) :
    magneticCouplingConst ℏ e m B₀ B₁ y =
      ((linearMagneticScalar B₀ B₁ y * e : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ) * (m : ℂ)) := by
  rw [magneticCouplingConst]

/-- Exponentially damped double integral `I_α` regularizing the oscillatory `s_y` integral for a
momentum profile `g : ℝ → ℂ` with damping parameter `α`. -/
def regularizedFirstMagneticIntegral (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) : ℂ :=
  C * (Px : ℂ) * ∫ s : ℝ, (2 * Real.pi * (ℏ : ℂ))⁻¹ * Complex.exp (-((α * |s| : ℝ) : ℂ)) *
    ∫ ξ : ℝ, (s : ℂ) * Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * g (Py - ξ)

/-- Defining integral formula for `regularizedFirstMagneticIntegral`. -/
theorem regularizedFirstMagneticIntegral_def (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) :
    regularizedFirstMagneticIntegral ℏ C Px α Py g =
      C * (Px : ℂ) * ∫ s : ℝ, (2 * Real.pi * (ℏ : ℂ))⁻¹ * Complex.exp (-((α * |s| : ℝ) : ℂ)) *
        ∫ ξ : ℝ, (s : ℂ) * Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * g (Py - ξ) := by
  rw [regularizedFirstMagneticIntegral]

/-- Printed Cauchy-kernel expression on the right-hand side of the integration-by-parts display
(carrying a leading minus sign). -/
def printedIbyPartsRHS (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) : ℂ :=
  -(((ℏ : ℂ) * C * (Px : ℂ)) / (2 * Real.pi)) * ∫ ξ : ℝ,
    (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
      deriv (fun u : ℝ ↦ g (Py - u)) ξ

/-- Defining formula for `printedIbyPartsRHS`. -/
theorem printedIbyPartsRHS_def (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) :
    printedIbyPartsRHS ℏ C Px α Py g =
      -(((ℏ : ℂ) * C * (Px : ℂ)) / (2 * Real.pi)) * ∫ ξ : ℝ,
        (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
          deriv (fun u : ℝ ↦ g (Py - u)) ξ := by
  rw [printedIbyPartsRHS]

/-- Sign-repaired Cauchy-kernel expression (`+(ℏ C P_x / (2π)) ∫ ...`) obtained from integrating
`regularizedFirstMagneticIntegral` by parts in `ξ` and integrating over `s ∈ ℝ`. -/
def repairedIbyPartsRHS (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) : ℂ :=
  (((ℏ : ℂ) * C * (Px : ℂ)) / (2 * Real.pi)) * ∫ ξ : ℝ,
    (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
      deriv (fun u : ℝ ↦ g (Py - u)) ξ

/-- Defining formula for `repairedIbyPartsRHS`. -/
theorem repairedIbyPartsRHS_def (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) :
    repairedIbyPartsRHS ℏ C Px α Py g =
      (((ℏ : ℂ) * C * (Px : ℂ)) / (2 * Real.pi)) * ∫ ξ : ℝ,
        (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
          deriv (fun u : ℝ ↦ g (Py - u)) ξ := by
  rw [repairedIbyPartsRHS]

@[simp] theorem printedIbyPartsRHS_eq_neg_repairedIbyPartsRHS
    (ℏ : ℝ) (C : ℂ) (Px α Py : ℝ) (g : ℝ → ℂ) :
    printedIbyPartsRHS ℏ C Px α Py g = -repairedIbyPartsRHS ℏ C Px α Py g := by
  rw [printedIbyPartsRHS_def, repairedIbyPartsRHS_def, neg_mul]

private lemma exists_radius_vanish_1d {F : Type*} [Zero F] {g : ℝ → F}
    (hsupp : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → g x = 0 := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hgx
  have hmem := hr (subset_tsupport g hgx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_max_left r 0]

private lemma integral_eq_intervalIntegral_of_vanish {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hvan : ∀ x : ℝ, M ≤ |x| → f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in (-M)..M, f x := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · exact hvan x (le_trans (by linarith) (neg_le_abs x))
  · exact hvan x (le_trans hx.le (le_abs_self x))

private lemma inner_ibp_identity {ℏ : ℝ} (hℏ : ℏ ≠ 0) (Py s : ℝ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0 < M)
    (hg_van : ∀ ξ : ℝ, M ≤ |ξ| → g (Py - ξ) = 0) :
    (∫ ξ : ℝ, (s : ℂ) * Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * g (Py - ξ)) =
      -(Complex.I * (ℏ : ℂ)) *
        ∫ ξ in (-M)..M,
          Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) *
            deriv (fun u : ℝ ↦ g (Py - u)) ξ := by
  rw [integral_eq_intervalIntegral_of_vanish hM.le fun ξ hξ ↦ by rw [hg_van ξ hξ, mul_zero]]
  let u : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))
  let u' : ℝ → ℂ := fun ξ ↦ (-Complex.I * (s : ℂ) / (ℏ : ℂ)) * u ξ
  let v : ℝ → ℂ := fun ξ ↦ g (Py - ξ)
  have hv_cd : ContDiff ℝ 1 v := hg.comp (contDiff_const.sub contDiff_id)
  have hu : ∀ ξ ∈ Set.uIcc (-M : ℝ) M, HasDerivAt u (u' ξ) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (s / ℏ)) (s / ℏ) ξ := by
      simpa using (hasDerivAt_id ξ).mul_const (s / ℏ)
    have hlin : HasDerivAt (fun x : ℝ ↦ -Complex.I * ((x * s / ℏ : ℝ) : ℂ))
        (-Complex.I * (s : ℂ) / (ℏ : ℂ)) ξ := by
      convert (Complex.ofRealCLM.hasDerivAt.scomp ξ h1).const_mul (-Complex.I) using 1
      · ext x; simp [Complex.ofRealCLM_apply, mul_div_assoc]
      · simp [Complex.real_smul]; ring
    convert hlin.cexp using 1; dsimp [u, u']; ring
  have hv : ∀ ξ ∈ Set.uIcc (-M : ℝ) M, HasDerivAt v (deriv v ξ) ξ := fun ξ _ ↦
    (hv_cd.differentiable one_ne_zero ξ).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) (-M) M)
    ((hv_cd.continuous_deriv le_rfl).intervalIntegrable (-M) M)
  rw [show v M = 0 from hg_van M (by rw [abs_of_pos hM]),
    show v (-M) = 0 from hg_van (-M) (by rw [abs_neg, abs_of_pos hM]),
    mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hpt : ∀ ξ : ℝ, (s : ℂ) * u ξ * v ξ = (Complex.I * (ℏ : ℂ)) * (u' ξ * v ξ) := fun ξ ↦ by
    dsimp only [u']; field_simp [hℏC]; rw [Complex.I_sq]; ring
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hpt ξ,
    intervalIntegral.integral_const_mul, hibp]
  ring

private lemma damped_fourier_integral_eq_sokhotski {ℏ α : ℝ} (hℏ : 0 < ℏ) (hα : 0 < α)
    (ξ : ℝ) :
    (∫ s : ℝ, Complex.exp (-((α * |s| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))) =
      Complex.I * (ℏ : ℂ) *
        (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) ∧
      Integrable (fun s : ℝ ↦ (Complex.exp (-((α * |s| : ℝ) : ℂ)) : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦
    Complex.exp (-((α * |s| : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))
  let aPos : ℂ := -((α : ℂ) + Complex.I * ((ξ / ℏ : ℝ) : ℂ))
  let aNeg : ℂ := (α : ℂ) - Complex.I * ((ξ / ℏ : ℝ) : ℂ)
  have haPos_re : aPos.re < 0 := by simp [aPos, hα]
  have haNeg_re : 0 < aNeg.re := by simp [aNeg, hα]
  have hF_pos : Set.EqOn F (fun s : ℝ ↦ Complex.exp (aPos * (s : ℂ))) (Ioi 0) := fun s hs ↦ by
    rw [Set.mem_Ioi] at hs
    dsimp only [F, aPos]; rw [abs_of_pos hs, ← Complex.exp_add]; congr 1; push_cast; ring
  have hF_neg : Set.EqOn F (fun s : ℝ ↦ Complex.exp (aNeg * (s : ℂ))) (Iic 0) := fun s hs ↦ by
    rw [Set.mem_Iic] at hs
    dsimp only [F, aNeg]; rw [abs_of_nonpos hs, ← Complex.exp_add]; congr 1; push_cast; ring
  have hint_pos : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi haPos_re 0).congr_fun hF_pos.symm measurableSet_Ioi
  have hint_neg : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic haNeg_re 0).congr_fun hF_neg.symm measurableSet_Iic
  have hsplit := (intervalIntegral.integral_Iic_add_Ioi hint_neg hint_pos).symm
  have heval_pos : (∫ s in Ioi (0 : ℝ), F s) = -1 / aPos := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF_pos, integral_exp_mul_complex_Ioi haPos_re 0]
    simp
  have heval_neg : (∫ s in Iic (0 : ℝ), F s) = 1 / aNeg := by
    rw [setIntegral_congr_fun measurableSet_Iic hF_neg, integral_exp_mul_complex_Iic haNeg_re 0]
    simp
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have hsub_ne : ((ξ : ℂ) - Complex.I * ((ℏ * α : ℝ) : ℂ)) ≠ 0 := fun h0 ↦ by
    have him : -(ℏ * α) = 0 := by simpa using congrArg Complex.im h0
    linarith [mul_pos hℏ hα]
  have hadd_ne : ((ξ : ℂ) + Complex.I * ((ℏ * α : ℝ) : ℂ)) ≠ 0 := fun h0 ↦ by
    have him : ℏ * α = 0 := by simpa using congrArg Complex.im h0
    linarith [mul_pos hℏ hα]
  have haPos_eq : aPos = -Complex.I * ((ξ : ℂ) - Complex.I * ((ℏ * α : ℝ) : ℂ)) / (ℏ : ℂ) := by
    dsimp only [aPos]; rw [eq_div_iff hℏC]; push_cast; field_simp [hℏC]; ring_nf
    rw [Complex.I_sq]; ring
  have haNeg_eq : aNeg = -Complex.I * ((ξ : ℂ) + Complex.I * ((ℏ * α : ℝ) : ℂ)) / (ℏ : ℂ) := by
    dsimp only [aNeg]; rw [eq_div_iff hℏC]; push_cast; field_simp [hℏC]; ring_nf
    rw [Complex.I_sq]; ring
  have hsum_eq : (1 / aNeg) + (-1 / aPos) =
      Complex.I * (ℏ : ℂ) *
        (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) := by
    rw [haNeg_eq, haPos_eq, Complex.sokhotskiKernelAdd_def, Complex.sokhotskiKernelSub_def]
    field_simp [hℏC, hsub_ne, hadd_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hint_abs : Integrable (fun s : ℝ ↦ (Complex.exp (-((α * |s| : ℝ) : ℂ)) : ℂ)) := by
    have hp : IntegrableOn (fun s : ℝ ↦ Complex.exp (-((α * |s| : ℝ) : ℂ))) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -(α : ℂ)) (by simp [hα]) 0).congr_fun
        (fun s hs ↦ by rw [Set.mem_Ioi] at hs; rw [abs_of_pos hs]; push_cast; ring_nf)
        measurableSet_Ioi
    have hn : IntegrableOn (fun s : ℝ ↦ Complex.exp (-((α * |s| : ℝ) : ℂ))) (Iic 0) :=
      (integrableOn_exp_mul_complex_Iic (a := (α : ℂ)) (by simp [hα]) 0).congr_fun
        (fun s hs ↦ by rw [Set.mem_Iic] at hs; rw [abs_of_nonpos hs]; push_cast; ring_nf)
        measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hn.union hp
  exact ⟨by rw [hsplit, heval_neg, heval_pos, hsum_eq], hint_abs⟩

/-- Exact evaluation of `regularizedFirstMagneticIntegral` by integration by parts in `ξ` and
Laplace--Fourier integration in `s`, proving `I_α = repairedIbyPartsRHS` (with leading `+` sign). -/
theorem regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS {ℏ : ℝ} (hℏ : 0 < ℏ) (C : ℂ)
    (Px : ℝ) {α : ℝ} (hα : 0 < α) (Py : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) :
    regularizedFirstMagneticIntegral ℏ C Px α Py g = repairedIbyPartsRHS ℏ C Px α Py g := by
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_1d hsupp
  let M : ℝ := R + |Py| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let v : ℝ → ℂ := fun u ↦ g (Py - u)
  have hv_cd : ContDiff ℝ 1 v := hg.comp (contDiff_const.sub contDiff_id)
  have hv_van0 : ∀ ξ : ℝ, R + |Py| ≤ |ξ| → v ξ = 0 := fun ξ hξ ↦ by
    have h1 := abs_sub_abs_le_abs_sub ξ Py; rw [abs_sub_comm ξ Py] at h1
    exact hR _ (by linarith)
  have hv_van : ∀ ξ : ℝ, M ≤ |ξ| → v ξ = 0 := fun ξ hξ ↦ hv_van0 ξ (by dsimp [M] at hξ; linarith)
  have hdv_van : ∀ ξ : ℝ, M ≤ |ξ| → deriv v ξ = 0 := fun ξ hξ ↦ by
    have heq : v =ᶠ[𝓝 ξ] 0 := Filter.eventually_of_mem
      (Metric.ball_mem_nhds ξ (by norm_num : (0 : ℝ) < 1 / 2)) fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hu
        exact hv_van0 u (by dsimp [M] at hξ; linarith [abs_sub_abs_le_abs_sub ξ u])
    simpa using heq.deriv_eq
  rw [regularizedFirstMagneticIntegral_def, repairedIbyPartsRHS_def]
  have hstep1 : (∫ s : ℝ, (2 * Real.pi * (ℏ : ℂ))⁻¹ * Complex.exp (-((α * |s| : ℝ) : ℂ)) *
        ∫ ξ : ℝ, (s : ℂ) * Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * g (Py - ξ)) =
      (-(Complex.I / (2 * Real.pi))) * ∫ s : ℝ,
        ∫ ξ in (-M)..M,
          (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))) * deriv v ξ := by
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [inner_ibp_identity hℏ.ne' Py s hg hM hv_van]
    have hc_scalar : (2 * Real.pi * (ℏ : ℂ))⁻¹ * -(Complex.I * (ℏ : ℂ)) =
        -(Complex.I / (2 * Real.pi)) := by
      field_simp [hℏC, hpiC]
    have hc : (2 * Real.pi * (ℏ : ℂ))⁻¹ * Complex.exp (-((α * |s| : ℝ) : ℂ)) *
        (-(Complex.I * (ℏ : ℂ)) * ∫ ξ in (-M)..M,
          Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * deriv v ξ) =
        (-(Complex.I / (2 * Real.pi))) * (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
          ∫ ξ in (-M)..M, Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * deriv v ξ) := by
      linear_combination (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
        ∫ ξ in (-M)..M, Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ)) * deriv v ξ) * hc_scalar
    rw [hc, ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  obtain ⟨_, hint_abs⟩ := damped_fourier_integral_eq_sokhotski hℏ hα 0
  have hint_prod : Integrable
      (Function.uncurry fun (ξ : ℝ) (s : ℝ) ↦
        (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))) * deriv v ξ)
      ((volume.restrict (Set.uIoc (-M) M)).prod volume) := by
    have hdv_int : Integrable (fun ξ : ℝ ↦ ‖deriv v ξ‖) (volume.restrict (Set.uIoc (-M) M)) :=
      intervalIntegrable_iff.1 ((hv_cd.continuous_deriv le_rfl).norm.intervalIntegrable (-M) M)
    have hcont : Continuous (Function.uncurry fun (ξ : ℝ) (s : ℝ) ↦
        (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))) * deriv v ξ) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-((α * |p.2| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((p.1 * p.2 / ℏ : ℝ) : ℂ))).mul
        ((hv_cd.continuous_deriv le_rfl).comp continuous_fst)
    refine (hdv_int.mul_prod hint_abs.norm).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨ξ, s⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    have hexp1 : ‖Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((ξ * s / ℏ : ℝ) : ℂ) =
          ((-(ξ * s / ℏ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hexp1, mul_one, mul_comm]
  rw [hstep1, (intervalIntegral_integral_swap hint_prod).symm]
  have heval_ξ : (∫ ξ in (-M)..M, ∫ s : ℝ,
        (Complex.exp (-((α * |s| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ξ * s / ℏ : ℝ) : ℂ))) * deriv v ξ) =
      (Complex.I * (ℏ : ℂ)) * ∫ ξ : ℝ,
        (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
          deriv v ξ := by
    rw [integral_eq_intervalIntegral_of_vanish hM.le (fun ξ hξ ↦ by rw [hdv_van ξ hξ, mul_zero]),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [integral_mul_const, (damped_fourier_integral_eq_sokhotski hℏ hα ξ).1, mul_assoc]
  rw [heval_ξ]
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc C * (Px : ℂ) * (-(Complex.I / (2 * Real.pi)) * ((Complex.I * (ℏ : ℂ)) *
          ∫ ξ : ℝ, (Complex.sokhotskiKernelAdd (ℏ * α) ξ -
            Complex.sokhotskiKernelSub (ℏ * α) ξ) * deriv v ξ))
      = ((-Complex.I * Complex.I) * (ℏ : ℂ) * C * (Px : ℂ) / (2 * Real.pi)) *
          ∫ ξ : ℝ, (Complex.sokhotskiKernelAdd (ℏ * α) ξ -
            Complex.sokhotskiKernelSub (ℏ * α) ξ) * deriv v ξ := by ring
    _ = _ := by rw [hI]; ring

/-- Lorentzian (Poisson) kernel representation of `regularizedFirstMagneticIntegral` for `0 < ℏ`
and `0 < α`. -/
theorem regularizedFirstMagneticIntegral_eq_poisson {ℏ : ℝ} (hℏ : 0 < ℏ) (C : ℂ) (Px : ℝ)
    {α : ℝ} (hα : 0 < α) (Py : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) :
    regularizedFirstMagneticIntegral ℏ C Px α Py g =
      (Complex.I * (ℏ : ℂ) * C * (Px : ℂ) / Real.pi) *
        ∫ ξ : ℝ, (Real.sokhotskiDeltaKernel (ℏ * α) ξ : ℂ) * deriv g (Py - ξ) := by
  rw [regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS hℏ C Px hα Py hg hsupp,
    repairedIbyPartsRHS_def]
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hpoint : ∀ ξ : ℝ,
      (Complex.sokhotskiKernelAdd (ℏ * α) ξ - Complex.sokhotskiKernelSub (ℏ * α) ξ) *
          deriv (fun u : ℝ ↦ g (Py - u)) ξ =
        (2 * Complex.I) * ((Real.sokhotskiDeltaKernel (ℏ * α) ξ : ℂ) * deriv g (Py - ξ)) :=
    fun ξ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ g (Py - u)) (-deriv g (Py - ξ)) ξ := by
        simpa [Function.comp_def, Complex.real_smul] using
          (hg_diff (Py - ξ)).hasDerivAt.scomp ξ ((hasDerivAt_const ξ Py).sub (hasDerivAt_id ξ))
      rw [hd.deriv, Complex.sokhotskiKernelAdd_eq_sub, Complex.sokhotskiKernelSub_eq_add]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-- Genuine-carrier counterexample to the printed sign in the integration-by-parts display: on a
smooth, real-valued, nonnegative, compactly supported bump momentum profile `g : ℝ → ℂ` with
unit physical constants (`ℏ = e = m = B₀ = Px = α = 1`, `B₁ = y = 0`, `Py = 2`),
`printedIbyPartsRHS` is strictly unequal to `regularizedFirstMagneticIntegral`. -/
theorem erratum3_IbyParts_printed_sign_counterexample :
    ∃ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ u : ℝ, (g u).im = 0 ∧ 0 ≤ (g u).re) ∧
      printedIbyPartsRHS 1 (magneticCouplingConst 1 1 1 1 0 0) 1 1 2 g ≠
        regularizedFirstMagneticIntegral 1 (magneticCouplingConst 1 1 1 1 0 0) 1 1 2 g := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun u ↦ (b u : ℂ)
  have hb_cd1 : ContDiff ℝ 1 b := b.contDiff
  have hb_diff : Differentiable ℝ b := hb_cd1.differentiable one_ne_zero
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg_cd1 : ContDiff ℝ 1 g := hg_cd.of_le (by exact_mod_cast le_top)
  have hg_supp : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨g, hg_cd, hg_supp, fun u ↦ ⟨by simp [g], by simp [g, b.nonneg]⟩, ?_⟩
  let C₀ := magneticCouplingConst 1 1 1 1 0 0
  have hC₀ : C₀ = -Complex.I := by
    simp only [C₀, magneticCouplingConst_def, linearMagneticScalar_def, mul_zero, add_zero,
      mul_one, Complex.ofReal_one]
    rw [div_eq_iff Complex.I_ne_zero, neg_mul, Complex.I_mul_I, neg_neg]
  rw [printedIbyPartsRHS_eq_neg_repairedIbyPartsRHS,
    ← regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS zero_lt_one C₀ 1 zero_lt_one 2
      hg_cd1 hg_supp]
  intro heq
  have hI_zero : regularizedFirstMagneticIntegral 1 C₀ 1 1 2 g = 0 :=
    (mul_eq_zero.1 (show 2 * regularizedFirstMagneticIntegral 1 C₀ 1 1 2 g = 0 by
      linear_combination -heq)).resolve_left two_ne_zero
  rw [regularizedFirstMagneticIntegral_eq_poisson zero_lt_one C₀ 1 zero_lt_one 2 hg_cd1 hg_supp,
    hC₀] at hI_zero
  simp only [Complex.ofReal_one, mul_one] at hI_zero
  have hpref : Complex.I * (-Complex.I) / (Real.pi : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, mul_neg, Complex.I_mul_I, neg_neg, one_div]
  rw [hpref] at hI_zero
  have hb_van : ∀ u : ℝ, 1 ≤ |u| → b u = 0 := fun u hu ↦
    b.zero_of_le_dist (by simpa [Real.dist_eq, b] using hu)
  have hdg_van : ∀ ξ : ℝ, ξ ∉ Set.Ioc (0 : ℝ) 4 → deriv g (2 - ξ) = 0 := fun ξ hξ ↦ by
    have heq0 : g =ᶠ[𝓝 (2 - ξ)] 0 := Filter.eventually_of_mem
      (Metric.ball_mem_nhds (2 - ξ) (by norm_num : (0 : ℝ) < 1 / 2)) fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
        have habs : 1 ≤ |u| := by
          rcases hξ with hξ | hξ
          · exact le_trans (by linarith [abs_lt.1 hu]) (le_abs_self u)
          · exact le_trans (by linarith [abs_lt.1 hu]) (neg_le_abs u)
        simp [g, hb_van u habs]
    simpa using heq0.deriv_eq
  have hint_04 : (∫ ξ : ℝ, (Real.sokhotskiDeltaKernel 1 ξ : ℂ) * deriv g (2 - ξ)) =
      ∫ ξ in (0 : ℝ)..4, (Real.sokhotskiDeltaKernel 1 ξ : ℂ) * deriv g (2 - ξ) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ξ hξ; rw [hdg_van ξ hξ, mul_zero]
  rw [hint_04] at hI_zero
  let K : ℝ → ℝ := Real.sokhotskiDeltaKernel 1
  let K' : ℝ → ℝ := fun ξ ↦ -2 * ξ / (ξ ^ 2 + 1) ^ 2
  have hK_eq : K = fun x : ℝ ↦ (x ^ 2 + 1 ^ 2)⁻¹ := by
    ext x; dsimp only [K]; rw [Real.sokhotskiDeltaKernel_def]; ring
  have hK_deriv : ∀ ξ : ℝ, HasDerivAt K (K' ξ) ξ := fun ξ ↦ by
    rw [hK_eq]
    convert ((hasDerivAt_pow 2 ξ).add_const (1 ^ 2)).inv (by positivity : ξ ^ 2 + 1 ^ 2 ≠ 0)
      using 1
    dsimp [K']; ring
  have hibp_real : (∫ ξ in (0 : ℝ)..4, K ξ * deriv b (2 - ξ)) =
      ∫ ξ in (0 : ℝ)..4, K' ξ * b (2 - ξ) := by
    have hu : ∀ ξ ∈ Set.uIcc (0 : ℝ) 4, HasDerivAt K (K' ξ) ξ := fun ξ _ ↦ hK_deriv ξ
    have hv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 4, HasDerivAt (fun x ↦ b (2 - x)) (-deriv b (2 - ξ)) ξ :=
      fun ξ _ ↦ by
        simpa [Function.comp_def] using
          (hb_diff (2 - ξ)).hasDerivAt.scomp ξ ((hasDerivAt_const ξ (2 : ℝ)).sub (hasDerivAt_id ξ))
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity).intervalIntegrable 0 4)
      (((hb_cd1.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id)).neg.intervalIntegrable 0 4)
    rw [show b (2 - 4) = 0 from hb_van (2 - 4) (by norm_num),
      show b (2 - 0) = 0 from hb_van (2 - 0) (by norm_num),
      mul_zero, mul_zero, sub_self, zero_sub] at h
    calc (∫ ξ in (0 : ℝ)..4, K ξ * deriv b (2 - ξ))
        = -∫ ξ in (0 : ℝ)..4, K ξ * (-deriv b (2 - ξ)) := by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      _ = ∫ ξ in (0 : ℝ)..4, K' ξ * b (2 - ξ) := by rw [h, neg_neg]
  have hcast_deriv : ∀ u : ℝ, deriv g u = ((deriv b u : ℝ) : ℂ) := fun u ↦ by
    simpa [g, Function.comp_def, Complex.real_smul, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasDerivAt.scomp u (hb_diff u).hasDerivAt).deriv
  have hreal_int : (∫ ξ in (0 : ℝ)..4, (K ξ : ℂ) * deriv g (2 - ξ)) =
      (((∫ ξ in (0 : ℝ)..4, K' ξ * b (2 - ξ)) : ℝ) : ℂ) := by
    rw [← hibp_real, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [hcast_deriv, Complex.ofReal_mul]
  change ((Real.pi⁻¹ : ℝ) : ℂ) * (∫ ξ in (0 : ℝ)..4, (K ξ : ℂ) * deriv g (2 - ξ)) = 0 at hI_zero
  rw [hreal_int, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at hI_zero
  have hint_zero : (∫ ξ in (0 : ℝ)..4, K' ξ * b (2 - ξ)) = 0 :=
    (mul_eq_zero.1 hI_zero).resolve_left (inv_ne_zero Real.pi_ne_zero)
  have hK'_cont : Continuous fun ξ : ℝ ↦ K' ξ * b (2 - ξ) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity).mul
      (b.continuous.comp (continuous_const.sub continuous_id))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK'_cont.intervalIntegrable (0 : ℝ) (3 / 2)) (hK'_cont.intervalIntegrable (3 / 2 : ℝ) 4)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK'_cont.intervalIntegrable (3 / 2 : ℝ) (5 / 2)) (hK'_cont.intervalIntegrable (5 / 2 : ℝ) 4)
  have hnonpos : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → ∫ ξ in a..c, K' ξ * b (2 - ξ) ≤ 0 :=
    fun {a c} ha hac ↦ by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hac fun ξ hξ ↦ ?_
      have hξ0 : 0 ≤ ξ := le_trans ha hξ.1
      have hK'le : K' ξ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      nlinarith [b.nonneg' (2 - ξ)]
  have hmid_neg : ∫ ξ in (3 / 2 : ℝ)..(5 / 2), K' ξ * b (2 - ξ) < 0 := by
    have hupper : ∫ ξ in (3 / 2 : ℝ)..(5 / 2), K' ξ * b (2 - ξ) ≤
        ∫ _ξ in (3 / 2 : ℝ)..(5 / 2), (-3 / 64 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hK'_cont.intervalIntegrable _ _) intervalIntegrable_const fun ξ hξ ↦ ?_
      have hb1 : b (2 - ξ) = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        change -(1 / 2 : ℝ) ≤ 2 - ξ ∧ 2 - ξ ≤ 1 / 2
        exact ⟨by linarith [hξ.2], by linarith [hξ.1]⟩)
      rw [hb1, mul_one]; dsimp only [K']
      have h1 : (3 : ℝ) ≤ 2 * ξ := by linarith [hξ.1]
      have hsq : ξ ^ 2 + 1 ≤ 8 := by nlinarith [hξ.1, hξ.2]
      have h2 : (ξ ^ 2 + 1) ^ 2 ≤ 64 := by nlinarith [hsq, sq_nonneg ξ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hupper; linarith
  linarith [hsplit1, hsplit2, hint_zero, hmid_neg,
    hnonpos (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 3 / 2),
    hnonpos (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) ≤ 4)]

private lemma integral_univ_sokhotskiDeltaKernel {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, Real.sokhotskiDeltaKernel ε x) = Real.pi := by
  have hint := Real.integrable_sokhotskiDeltaKernel hε.ne'
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn]
  have hneg : (∫ x in Iic (0 : ℝ), Real.sokhotskiDeltaKernel ε x) =
      ∫ x in Ioi (0 : ℝ), Real.sokhotskiDeltaKernel ε x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (Real.sokhotskiDeltaKernel ε)
    simp only [neg_zero, Real.sokhotskiDeltaKernel_neg_right] at hcomp
    exact hcomp.symm
  rw [hneg, Real.integral_Ioi_sokhotskiDeltaKernel hε]; ring

private lemma tendsto_poisson_approx_identity {ψ : ℝ → ℂ} (hcont : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ : ℝ, (Real.sokhotskiDeltaKernel ε ξ : ℂ) * ψ ξ)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * ψ 0)) := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hψ_bd : ∀ ξ : ℝ, ‖ψ ξ‖ ≤ max M 0 := fun ξ ↦ by
    by_cases hmem : ξ ∈ tsupport ψ
    · exact (hM ξ hmem).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
  let B : ℝ := max M 0 + ‖ψ 0‖ + 1
  have hbound : ∀ ξ : ℝ, ‖ψ ξ - ψ 0‖ ≤ B := fun ξ ↦
    (norm_sub_le _ _).trans (by dsimp [B]; linarith [hψ_bd ξ])
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0))
    (η / (2 * Real.pi)) (by positivity)
  let δ' : ℝ := δ / 2
  have harctan : Tendsto (fun ε : ℝ ↦ B * (Real.pi - 2 * Real.arctan (δ' / ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ δ' / ε) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hδ) tendsto_inv_nhdsGT_zero
    have hlim := ((tendsto_const_nhds (x := Real.pi)).sub
      (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv).const_mul 2)
      ).const_mul B
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hlim
  obtain ⟨ε₀, hε₀, hε₀_tail⟩ := Metric.tendsto_nhdsWithin_nhds.1 harctan (η / 2) (half_pos hη)
  refine ⟨ε₀, hε₀, fun ε hε_mem hε_lt ↦ ?_⟩
  have hε : 0 < ε := Set.mem_Ioi.1 hε_mem
  have hK_int := Real.integrable_sokhotskiDeltaKernel hε.ne'
  have hψ_int : Integrable (fun ξ : ℝ ↦ (Real.sokhotskiDeltaKernel ε ξ : ℂ) * ψ ξ) := by
    refine (hK_int.mul_const (max M 0)).mono'
      ((Complex.continuous_ofReal.comp (Real.continuous_sokhotskiDeltaKernel hε.ne')).mul
        hcont).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)]
    exact mul_le_mul_of_nonneg_left (hψ_bd ξ) (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)
  have hdiff_eq : (∫ ξ : ℝ, (Real.sokhotskiDeltaKernel ε ξ : ℂ) * ψ ξ) - (Real.pi : ℂ) * ψ 0 =
      ∫ ξ : ℝ, (Real.sokhotskiDeltaKernel ε ξ : ℂ) * (ψ ξ - ψ 0) := by
    have hpi_eq : (Real.pi : ℂ) * ψ 0 =
        ∫ ξ : ℝ, (Real.sokhotskiDeltaKernel ε ξ : ℂ) * ψ 0 := by
      rw [integral_mul_const, ← integral_univ_sokhotskiDeltaKernel hε]
      congr 1; exact integral_ofReal.symm
    have hψ0_int : Integrable (fun ξ : ℝ ↦ (Real.sokhotskiDeltaKernel ε ξ : ℂ) * ψ 0) := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.integrable_comp hK_int).mul_const (ψ 0)
    rw [hpi_eq, ← integral_sub hψ_int hψ0_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [mul_sub]
  have hnorm_int : Integrable (fun ξ : ℝ ↦ Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖) := by
    refine (hK_int.mul_const B).mono'
      ((Real.continuous_sokhotskiDeltaKernel hε.ne').mul
        (hcont.sub continuous_const).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le ξ) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hbound ξ) (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)
  let S : Set ℝ := Set.Ioc (-δ') δ'
  rw [Complex.dist_eq, hdiff_eq]
  have hle1 : ‖∫ ξ : ℝ, (Real.sokhotskiDeltaKernel ε ξ : ℂ) * (ψ ξ - ψ 0)‖ ≤
      ∫ ξ : ℝ, Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖ :=
    (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)])
  rw [← integral_add_compl measurableSet_Ioc hnorm_int] at hle1
  have hnear : ∫ ξ in S, Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖ ≤ η / 2 := by
    have h1 : ∫ ξ in S, Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖ ≤
        ∫ ξ in S, Real.sokhotskiDeltaKernel ε ξ * (η / (2 * Real.pi)) :=
      setIntegral_mono_on hnorm_int.integrableOn (hK_int.mul_const _).integrableOn
        measurableSet_Ioc fun ξ hξ ↦ mul_le_mul_of_nonneg_left (by
          have hd : dist ξ 0 < δ := by
            dsimp only [S, δ'] at hξ; rw [Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          simpa [Complex.dist_eq] using (hδ_cont hd).le)
          (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)
    have h2 : ∫ ξ in S, Real.sokhotskiDeltaKernel ε ξ * (η / (2 * Real.pi)) ≤
        ∫ ξ : ℝ, Real.sokhotskiDeltaKernel ε ξ * (η / (2 * Real.pi)) :=
      setIntegral_le_integral (hK_int.mul_const _) (Filter.Eventually.of_forall fun ξ ↦
        mul_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le ξ) (by positivity))
    have h3 : ∫ ξ : ℝ, Real.sokhotskiDeltaKernel ε ξ * (η / (2 * Real.pi)) = η / 2 := by
      rw [integral_mul_const, integral_univ_sokhotskiDeltaKernel hε]; field_simp [Real.pi_ne_zero]
    linarith
  have hfar : ∫ ξ in Sᶜ, Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖ < η / 2 := by
    have h1 : ∫ ξ in Sᶜ, Real.sokhotskiDeltaKernel ε ξ * ‖ψ ξ - ψ 0‖ ≤
        ∫ ξ in Sᶜ, Real.sokhotskiDeltaKernel ε ξ * B :=
      setIntegral_mono_on hnorm_int.integrableOn (hK_int.mul_const B).integrableOn
        measurableSet_Ioc.compl fun ξ _ ↦
        mul_le_mul_of_nonneg_left (hbound ξ) (Real.sokhotskiDeltaKernel_nonneg hε.le ξ)
    have hcompl_int : ∫ ξ in Sᶜ, Real.sokhotskiDeltaKernel ε ξ =
        Real.pi - 2 * Real.arctan (δ' / ε) := by
      have hadd := integral_add_compl (s := S) measurableSet_Ioc hK_int
      have hS_eval : ∫ ξ in S, Real.sokhotskiDeltaKernel ε ξ = 2 * Real.arctan (δ' / ε) := by
        rw [← intervalIntegral.integral_of_le (by dsimp [δ']; linarith : -δ' ≤ δ'),
          Real.integral_sokhotskiDeltaKernel hε (-δ') δ', neg_div, Real.arctan_neg]; ring
      rw [integral_univ_sokhotskiDeltaKernel hε, hS_eval] at hadd; linarith
    rw [integral_mul_const, hcompl_int, mul_comm] at h1
    have htail := hε₀_tail hε_mem hε_lt
    rw [Real.dist_eq, sub_zero] at htail
    linarith [le_abs_self (B * (Real.pi - 2 * Real.arctan (δ' / ε)))]
  linarith

/-- Right-hand (`α → 0⁺`) Sokhotski--Plemelj limit of `regularizedFirstMagneticIntegral` for any
compactly supported `C¹` momentum profile `g : ℝ → ℂ`. -/
theorem tendsto_regularizedFirstMagneticIntegral_sokhotski {ℏ : ℝ} (hℏ : 0 < ℏ) (C : ℂ)
    (Px Py : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    Tendsto (fun α : ℝ ↦ regularizedFirstMagneticIntegral ℏ C Px α Py g)
      (𝓝[>] 0) (𝓝 (Complex.I * (ℏ : ℂ) * C * (Px : ℂ) * deriv g Py)) := by
  let ψ : ℝ → ℂ := fun ξ ↦ deriv g (Py - ξ)
  have hψ_cont : Continuous ψ :=
    (hg.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
  have hψ_supp : HasCompactSupport ψ := by
    obtain ⟨R, _, hR⟩ := exists_radius_vanish_1d hsupp.deriv
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + |Py| + 1)) (b := R + |Py| + 1)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ; rw [Set.mem_Icc]; by_contra hnot
    have hbig : R + |Py| + 1 ≤ |ξ| := by
      rcases abs_cases ξ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        by_contra hlt <;> exact hnot ⟨by linarith [abs_nonneg Py], by linarith [abs_nonneg Py]⟩
    have h1 := abs_sub_abs_le_abs_sub ξ Py; rw [abs_sub_comm ξ Py] at h1
    exact hξ (hR (Py - ξ) (by linarith))
  have hscale0 : Tendsto (fun α : ℝ ↦ ℏ * α) (𝓝[>] 0) (𝓝 0) := by
    have hc := (by fun_prop : Continuous fun α : ℝ ↦ ℏ * α).tendsto 0
    rw [mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun α : ℝ ↦ ℏ * α) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hscale0,
      eventually_nhdsWithin_of_forall fun α hα ↦ mul_pos hℏ (Set.mem_Ioi.1 hα)⟩
  have hlim := ((tendsto_poisson_approx_identity hψ_cont hψ_supp).comp hscale).const_mul
    (Complex.I * (ℏ : ℂ) * C * (Px : ℂ) / Real.pi)
  have htarget : (Complex.I * (ℏ : ℂ) * C * (Px : ℂ) / Real.pi) * ((Real.pi : ℂ) * ψ 0) =
      Complex.I * (ℏ : ℂ) * C * (Px : ℂ) * deriv g Py := by
    dsimp only [ψ]; simp only [sub_zero]; field_simp [Real.pi_ne_zero]
  rw [htarget] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun α hα ↦
    (regularizedFirstMagneticIntegral_eq_poisson hℏ C Px (Set.mem_Ioi.1 hα) Py hg hsupp).symm)

/-- Specialization of `tendsto_regularizedFirstMagneticIntegral_sokhotski` to the physical
magnetic coupling constant `C = B(y) e / (i ℏ m)` (`0 < ℏ`, `m ≠ 0`), recovering
`(B(y) e / m) P_x g'(P_y)`. -/
theorem tendsto_regularizedFirstMagneticIntegral_magneticCouplingConst
    {ℏ : ℝ} (hℏ : 0 < ℏ) (e : ℝ) {m : ℝ} (hm : m ≠ 0) (B₀ B₁ y Px Py : ℝ)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    Tendsto (fun α : ℝ ↦
        regularizedFirstMagneticIntegral ℏ (magneticCouplingConst ℏ e m B₀ B₁ y) Px α Py g)
      (𝓝[>] 0)
      (𝓝 (((linearMagneticScalar B₀ B₁ y * e / m : ℝ) : ℂ) * (Px : ℂ) * deriv g Py)) := by
  have hlim := tendsto_regularizedFirstMagneticIntegral_sokhotski hℏ
    (magneticCouplingConst ℏ e m B₀ B₁ y) Px Py hg hsupp
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have halg : Complex.I * (ℏ : ℂ) * magneticCouplingConst ℏ e m B₀ B₁ y * (Px : ℂ) * deriv g Py =
      ((linearMagneticScalar B₀ B₁ y * e / m : ℝ) : ℂ) * (Px : ℂ) * deriv g Py := by
    rw [magneticCouplingConst_def]; push_cast; field_simp [hℏC, hmC, Complex.I_ne_zero]
  rwa [halg] at hlim

end SokhotskiRegularization

end Papers.arxiv_2208_09208
