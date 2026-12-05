module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.ClassicalSinhGordon
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Green.Cycle

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Classical Sinh-Gordon Stress-Energy Tensor and Conserved Charges (Section 3.2)

Formalization of Section 3.2 of Aramini–Brizio–Negro–Tateo (`arXiv:2212.13957v1`):
higher integrals of motion `(3.12)` `\eqref{eqn:JJbar}`, continuity equations `(3.13)`
`\eqref{eqn:cont}`, stress-energy tensor `(3.14)`–`(3.15)` `\eqref{eqn:stress-energy}`,
closed-cycle homology invariance `(3.16)`–`(3.17)` (`\eqref{E:P}`, `\eqref{epsilon}`),
open-contour fixed-endpoint invariance and star-convex segment straightening, and a non-real
boosted 1-soliton witness with `conj (T_2 0) ≠ \bar T_2 0`.

## Main declarations

* `stressT2`, `stressT2Bar`, `stressTheta0`, `delZBar_stressT2_eq_delZ_stressTheta0`,
  `delZ_stressT2Bar_eq_delZBar_stressTheta0`.
* `complexOneFormIntegral`, `complexOneFormIntegral_eq_zero_of_closed`,
  `complexOneFormIntegral_eq_of_homologous`, `chiralEnergy`, `antiChiralEnergy`,
  `classicalEnergy`, `classicalMomentum`, `chiralEnergy_eq_of_homologous`,
  `antiChiralEnergy_eq_of_homologous`, `classicalEnergy_eq_of_homologous`,
  `classicalMomentum_eq_of_homologous`.
* `openOneFormIntegral`, `closedDiffCurve`, `openOneFormIntegral_eq_of_fixed_endpoints`,
  `arcChiralEnergy`, `arcAntiChiralEnergy`, `arcClassicalEnergy`, `arcClassicalMomentum`,
  `arcChiralEnergy_eq_of_fixed_endpoints`, `arcChiralEnergy_eq_straightSegment`,
  `arcAntiChiralEnergy_eq_of_fixed_endpoints`, `arcAntiChiralEnergy_eq_straightSegment`,
  `arcClassicalEnergy_eq_of_fixed_endpoints`, `arcClassicalMomentum_eq_of_fixed_endpoints`.
* `classicalIM`, `classicalIMBar`, `classicalIM_eq_of_fixed_endpoints`,
  `classicalIMBar_eq_of_fixed_endpoints`, `arcChiralEnergy_eq_classicalIM_one`,
  `arcAntiChiralEnergy_eq_classicalIMBar_one`, `exists_shGSolution_stressT2_conj_ne_stressT2Bar`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Section 3.2, `(3.12)`–`(3.17)`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex TauCeti Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Wirtinger calculus helpers -/

section Helpers

private lemma fderiv_complex_apply {f : ℂ → ℂ} {z : ℂ} (v : ℂ) :
    fderiv ℂ f z v = v * deriv f z := by simp [smul_eq_mul]

private lemma delZ_conj_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZ (fun w ↦ conj (f w)) z = 0 := by
  have hc := conjCLE.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  simp [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ conj (f w)) z = _ from hc.fderiv]
  ring_nf; rw [I_sq]; ring

private lemma delZBar_conj_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZBar (fun w ↦ conj (f w)) z = conj (deriv f z) := by
  have hc := conjCLE.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  simp [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ conj (f w)) z = _ from hc.fderiv]
  ring_nf; rw [I_sq]; ring

private lemma contDiffAt_delZ {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (fun w ↦ delZ f w) z :=
  ((contDiffAt_const (c := (2 : ℂ)⁻¹)).smul (((hf.fderiv_right hmn).clm_apply
    (contDiffAt_const (c := (1 : ℂ)))).sub ((contDiffAt_const (c := I)).smul
      ((hf.fderiv_right hmn).clm_apply (contDiffAt_const (c := I)))))).congr_of_eventuallyEq
    (.of_forall fun w ↦ by simp [delZ_def, TauCeti.wirtingerDeriv_apply])

private lemma contDiffAt_delZBar {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (fun w ↦ delZBar f w) z :=
  ((contDiffAt_const (c := (2 : ℂ)⁻¹)).smul (((hf.fderiv_right hmn).clm_apply
    (contDiffAt_const (c := (1 : ℂ)))).add ((contDiffAt_const (c := I)).smul
      ((hf.fderiv_right hmn).clm_apply (contDiffAt_const (c := I)))))).congr_of_eventuallyEq
    (.of_forall fun w ↦ by simp [delZBar_def, TauCeti.conjWirtingerDeriv_apply])

private lemma contDiffOn_delZ_of_isOpen {f : ℂ → ℂ} {U : Set ℂ} {m n : WithTop ℕ∞}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun w ↦ delZ f w) U :=
  fun _ hy ↦ (contDiffAt_delZ (hf.contDiffAt (hU.mem_nhds hy)) hmn).contDiffWithinAt

private lemma wirtinger_comp_complex_outer {L u : ℂ → ℂ} {w : ℂ}
    (hL : DifferentiableAt ℂ L (u w)) (hu : DifferentiableAt ℝ u w) :
    delZ (fun v ↦ L (u v)) w = deriv L (u w) * delZ u w ∧
      delZBar (fun v ↦ L (u v)) w = deriv L (u w) * delZBar u w := by
  have hc := (hL.hasFDerivAt.restrictScalars ℝ).comp w hu.hasFDerivAt
  exact ⟨by simp only [delZ_def, TauCeti.wirtingerDeriv_apply,
      show fderiv ℝ (fun v ↦ L (u v)) w = _ from hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, fderiv_complex_apply]; ring,
    by simp only [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
      show fderiv ℝ (fun v ↦ L (u v)) w = _ from hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, fderiv_complex_apply]; ring⟩

end Helpers

/-! ### Stress-energy tensor, continuity equations, and closed-cycle charges `(3.13)`–`(3.17)` -/

section StressEnergy

/-- Holomorphic stress-energy component `T_2 = \hat P_2 = (1/2) \hat u`
(`\eqref{eqn:stress-energy}`). -/
def stressT2 (ηHat : ℂ → ℂ) (w : ℂ) : ℂ := (2 : ℂ)⁻¹ * schwarzianPot ηHat w

/-- Anti-holomorphic stress-energy component `\bar T_2 = \hat{\bar P}_2 = (1/2) \hat{\bar u}`
(`\eqref{eqn:stress-energy}`). -/
def stressT2Bar (ηHat : ℂ → ℂ) (w : ℂ) : ℂ := (2 : ℂ)⁻¹ * schwarzianPotBar ηHat w

/-- Trace component `Θ_0 = \hat R_0 = \hat{\bar R}_0 = e^{-2\hat η} - 1`
(`\eqref{eqn:stress-energy}`). -/
def stressTheta0 (ηHat : ℂ → ℂ) (w : ℂ) : ℂ := Complex.exp (-2 * ηHat w) - 1

lemma stressT2_def : stressT2 = fun ηHat w ↦ (2 : ℂ)⁻¹ * schwarzianPot ηHat w := by rfl

lemma stressT2Bar_def : stressT2Bar = fun ηHat w ↦ (2 : ℂ)⁻¹ * schwarzianPotBar ηHat w := by rfl

lemma stressTheta0_def : stressTheta0 = fun ηHat w ↦ Complex.exp (-2 * ηHat w) - 1 := by rfl

@[simp] lemma stressT2_apply (ηHat : ℂ → ℂ) (w : ℂ) :
    stressT2 ηHat w = (2 : ℂ)⁻¹ * schwarzianPot ηHat w := by rfl

@[simp] lemma stressT2Bar_apply (ηHat : ℂ → ℂ) (w : ℂ) :
    stressT2Bar ηHat w = (2 : ℂ)⁻¹ * schwarzianPotBar ηHat w := by rfl

@[simp] lemma stressTheta0_apply (ηHat : ℂ → ℂ) (w : ℂ) :
    stressTheta0 ηHat w = Complex.exp (-2 * ηHat w) - 1 := by rfl

/-- Holomorphic continuity equation `\eqref{eqn:cont}`: `∂_{\bar w} T_2 = ∂_w Θ_0`. -/
theorem delZBar_stressT2_eq_delZ_stressTheta0 {ηHat : ℂ → ℂ} {w : ℂ}
    (hη : ContDiffAt ℝ 3 ηHat w) (hsol : ∀ᶠ u in 𝓝 w, shGEoMResidual ηHat u = 0) :
    delZBar (stressT2 ηHat) w = delZ (stressTheta0 ηHat) w := by
  have hηd := hη.differentiableAt (by norm_num)
  have hdw := contDiffAt_delZ hη (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hdw_d := hdw.differentiableAt (by norm_num)
  have hexp2 := (hηd.const_mul 2).cexp; have hexpm2 := (hηd.const_mul (-2)).cexp
  have hcm : (fun u ↦ delZBar (delZ ηHat) u) =ᶠ[𝓝 w]
      fun u ↦ Complex.exp (2 * ηHat u) - Complex.exp (-2 * ηHat u) := by
    filter_upwards [(hη.of_le (by norm_num) : ContDiffAt ℝ 2 ηHat w).eventually (by norm_num),
      hsol] with u hηu hu
    rw [shGEoMResidual_apply] at hu; change delZBar (fun v ↦ delZ ηHat v) u = _
    rw [delZ_delZBar_comm hηu]; linear_combination hu
  have hdel : delZ (fun u ↦ delZBar (delZ ηHat) u) w =
      2 * (Complex.exp (2 * ηHat w) + Complex.exp (-2 * ηHat w)) * delZ ηHat w := by
    rw [delZ_congr_nhds hcm, delZ_sub hexp2 hexpm2, delZ_cexp (hηd.const_mul 2),
      delZ_cexp (hηd.const_mul (-2)), delZ_const_mul, delZ_const_mul]; ring
  rw [show stressT2 ηHat = fun u ↦ (2 : ℂ)⁻¹ * (delZ ηHat u ^ 2 - delZ (delZ ηHat) u) by
      ext u; simp [schwarzianPot_def], delZBar_const_mul,
    delZBar_sub (f := fun u ↦ delZ ηHat u ^ 2) (g := fun u ↦ delZ (delZ ηHat) u)
      (hdw_d.pow 2) (differentiableAt_delZ_of_contDiffAt hdw),
    delZBar_sq hdw_d, delZ_delZBar_comm hdw, hdel,
    show delZBar (fun v ↦ delZ ηHat v) w = _ from hcm.self_of_nhds,
    show stressTheta0 ηHat = fun u ↦ Complex.exp (-2 * ηHat u) - 1 by ext u; simp,
    delZ_sub hexpm2 (differentiableAt_const _), delZ_const, sub_zero,
    delZ_cexp (hηd.const_mul (-2)), delZ_const_mul]; ring

/-- Anti-holomorphic continuity equation `\eqref{eqn:cont}`: `∂_w \bar T_2 = ∂_{\bar w} Θ_0`. -/
theorem delZ_stressT2Bar_eq_delZBar_stressTheta0 {ηHat : ℂ → ℂ} {w : ℂ}
    (hη : ContDiffAt ℝ 3 ηHat w) (hsol : ∀ᶠ u in 𝓝 w, shGEoMResidual ηHat u = 0) :
    delZ (stressT2Bar ηHat) w = delZBar (stressTheta0 ηHat) w := by
  have hηd := hη.differentiableAt (by norm_num)
  have hdwb := contDiffAt_delZBar hη (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hdwb_d := hdwb.differentiableAt (by norm_num)
  have hexp2 := (hηd.const_mul 2).cexp; have hexpm2 := (hηd.const_mul (-2)).cexp
  have hcm : (fun u ↦ delZ (delZBar ηHat) u) =ᶠ[𝓝 w]
      fun u ↦ Complex.exp (2 * ηHat u) - Complex.exp (-2 * ηHat u) := by
    filter_upwards [hsol] with u hu; rw [shGEoMResidual_apply] at hu; linear_combination hu
  have hdel : delZBar (fun u ↦ delZ (delZBar ηHat) u) w =
      2 * (Complex.exp (2 * ηHat w) + Complex.exp (-2 * ηHat w)) * delZBar ηHat w := by
    rw [delZBar_congr_nhds hcm, delZBar_sub hexp2 hexpm2, delZBar_cexp (hηd.const_mul 2),
      delZBar_cexp (hηd.const_mul (-2)), delZBar_const_mul, delZBar_const_mul]; ring
  rw [show stressT2Bar ηHat = fun u ↦ (2 : ℂ)⁻¹ * (delZBar ηHat u ^ 2 - delZBar (delZBar ηHat) u)
      by ext u; simp [schwarzianPotBar_def], delZ_const_mul,
    delZ_sub (f := fun u ↦ delZBar ηHat u ^ 2) (g := fun u ↦ delZBar (delZBar ηHat) u)
      (hdwb_d.pow 2) (differentiableAt_delZBar_of_contDiffAt hdwb),
    delZ_sq hdwb_d, ← delZ_delZBar_comm hdwb, hdel,
    show delZ (fun v ↦ delZBar ηHat v) w = _ from hcm.self_of_nhds,
    show stressTheta0 ηHat = fun u ↦ Complex.exp (-2 * ηHat u) - 1 by ext u; simp,
    delZBar_sub hexpm2 (differentiableAt_const _), delZBar_const, sub_zero,
    delZBar_cexp (hηd.const_mul (-2)), delZBar_const_mul]; ring

/-- Contour integral `∫_C (dw A(w) + d\bar w B(w))` over a `TauCeti.Contour.Cycle`. -/
def complexOneFormIntegral (A B : ℂ → ℂ) (C : TauCeti.Contour.Cycle) : ℂ :=
  TauCeti.Contour.Cycle.integral A C + conj (TauCeti.Contour.Cycle.integral (fun w ↦ conj (B w)) C)

lemma complexOneFormIntegral_def : complexOneFormIntegral = fun A B C ↦
    TauCeti.Contour.Cycle.integral A C +
      conj (TauCeti.Contour.Cycle.integral (fun w ↦ conj (B w)) C) := by rfl

@[simp] lemma complexOneFormIntegral_apply (A B : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    complexOneFormIntegral A B C = TauCeti.Contour.Cycle.integral A C +
      conj (TauCeti.Contour.Cycle.integral (fun w ↦ conj (B w)) C) := by rfl

private lemma curl_complex_oneForm_eq_zero {A B : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U) (hB : ContDiffOn ℝ 1 B U)
    (hclosed : ∀ w ∈ U, delZBar A w = delZ B w) :
    (∀ z ∈ U, TauCeti.Green.curl (fun w ↦ (A w + B w).re)
        (fun w ↦ (I * (A w - B w)).re) z = 0) ∧
      (∀ z ∈ U, TauCeti.Green.curl (fun w ↦ (A w + B w).im)
        (fun w ↦ (I * (A w - B w)).im) z = 0) := by
  have hcurls : ∀ z ∈ U, ((TauCeti.Green.curl (fun w ↦ (A w + B w).re)
        (fun w ↦ (I * (A w - B w)).re) z : ℂ) + I * (TauCeti.Green.curl (fun w ↦ (A w + B w).im)
        (fun w ↦ (I * (A w - B w)).im) z : ℂ)) = 2 * I * (delZBar A z - delZ B z) := by
    intro z hz; have hAd := (hA.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hBd := (hB.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hadd : DifferentiableAt ℝ (fun w ↦ A w + B w) z := hAd.add hBd
    have hmul : DifferentiableAt ℝ (fun w ↦ I * (A w - B w)) z := (hAd.sub hBd).const_mul I
    have hre : ∀ {g : ℂ → ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ),
        fderiv ℝ (fun w ↦ (g w).re) z v = (fderiv ℝ g z v).re := fun hg v ↦
      congrArg (fun L ↦ L v) (Complex.reCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    have him : ∀ {g : ℂ → ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ),
        fderiv ℝ (fun w ↦ (g w).im) z v = (fderiv ℝ g z v).im := fun hg v ↦
      congrArg (fun L ↦ L v) (Complex.imCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    have h1 : ∀ f : ℂ → ℂ, fderiv ℝ f z 1 = delZ f z + delZBar f z := fun f ↦ by
      rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (g := f) (x := z) 1, delZ_def,
        delZBar_def]
    have hI : ∀ f : ℂ → ℂ, fderiv ℝ f z I = I * delZ f z - I * delZBar f z := fun f ↦ by
      have h := TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) z I
      rw [← delZ_def, ← delZBar_def, Complex.conj_I, smul_eq_mul, smul_eq_mul] at h
      linear_combination h
    rw [TauCeti.Green.curl, TauCeti.Green.curl, hre hmul 1, hre hadd I, him hmul 1, him hadd I,
      show fderiv ℝ (fun w ↦ A w + B w) z = fderiv ℝ A z + fderiv ℝ B z from
        (hAd.hasFDerivAt.add hBd.hasFDerivAt).fderiv,
      show fderiv ℝ (fun w ↦ I * (A w - B w)) z = I • (fderiv ℝ A z - fderiv ℝ B z) from
        (((hAd.sub hBd).hasFDerivAt.const_smul I).fderiv).trans (by rw [fderiv_sub hAd hBd])]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [show ∀ u v : ℂ, ((u.re - v.re : ℝ) : ℂ) + I * ((u.im - v.im : ℝ) : ℂ) = u - v from
      fun u v ↦ Complex.ext (by simp) (by simp), h1 A, h1 B, hI A, hI B]; ring
  exact ⟨fun z hz ↦ by
      have h0 := hcurls z hz; rw [hclosed z hz, sub_self, mul_zero] at h0
      simpa using congrArg Complex.re h0,
    fun z hz ↦ by
      have h0 := hcurls z hz; rw [hclosed z hz, sub_self, mul_zero] at h0
      simpa using congrArg Complex.im h0⟩

private lemma openOneForm_split_conj {B : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (iBc : IntervalIntegrable (fun t ↦ deriv γ t * conj (B (γ t))) volume a b) :
    IntervalIntegrable (fun t ↦ B (γ t) * conj (deriv γ t)) volume a b ∧
      conj (∫ t in a..b, deriv γ t * conj (B (γ t))) =
        ∫ t in a..b, B (γ t) * conj (deriv γ t) :=
  ⟨⟨(conjCLE.toContinuousLinearMap.integrable_comp iBc.1).congr (.of_forall fun _ ↦ by
        simp [mul_comm]),
      (conjCLE.toContinuousLinearMap.integrable_comp iBc.2).congr (.of_forall fun _ ↦ by
        simp [mul_comm])⟩,
    by rw [← intervalIntegral.intervalIntegral_conj]
       exact intervalIntegral.integral_congr fun _ _ ↦ by simp [map_mul, mul_comm]⟩

/-- Closed 1-form contour vanishing via `TauCeti.Contour.Cycle.green_winding`. -/
theorem complexOneFormIntegral_eq_zero_of_closed {A B : ℂ → ℂ} {U : Set ℂ}
    {C : TauCeti.Contour.Cycle} (hU : IsOpen U) (hC_in : C.IsIn U)
    (hC_null : C.IsNullHomologous U) (hA : ContDiffOn ℝ 1 A U) (hB : ContDiffOn ℝ 1 B U)
    (hclosed : ∀ w ∈ U, delZBar A w = delZ B w) : complexOneFormIntegral A B C = 0 := by
  let P1 : ℂ → ℝ := fun w ↦ (A w + B w).re; let Q1 : ℂ → ℝ := fun w ↦ (I * (A w - B w)).re
  let P2 : ℂ → ℝ := fun w ↦ (A w + B w).im; let Q2 : ℂ → ℝ := fun w ↦ (I * (A w - B w)).im
  have hP1 : ContDiffOn ℝ 1 P1 U := Complex.reCLM.contDiff.comp_contDiffOn (hA.add hB)
  have hQ1 : ContDiffOn ℝ 1 Q1 U :=
    Complex.reCLM.contDiff.comp_contDiffOn ((contDiffOn_const (c := I)).mul (hA.sub hB))
  have hP2 : ContDiffOn ℝ 1 P2 U := Complex.imCLM.contDiff.comp_contDiffOn (hA.add hB)
  have hQ2 : ContDiffOn ℝ 1 Q2 U :=
    Complex.imCLM.contDiff.comp_contDiffOn ((contDiffOn_const (c := I)).mul (hA.sub hB))
  obtain ⟨hcurl1, hcurl2⟩ := curl_complex_oneForm_eq_zero hU hA hB hclosed
  have hint : ∀ {P Q : ℂ → ℝ}, ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U →
      (∀ z ∈ U, TauCeti.Green.curl P Q z = 0) →
      (∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, TauCeti.Green.circulationFun P Q γ t) = 0 := fun hP hQ hc ↦ by
    obtain ⟨_, _, hg⟩ := TauCeti.Contour.Cycle.green_winding C hU hC_in hP hQ hC_null
    rw [hg]; exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ mul_eq_zero.mpr (.inr (hc z hz))
  have htr : TauCeti.Contour.Cycle.trace C ⊆ U := TauCeti.Contour.Cycle.isIn_iff.mp hC_in
  have hAc := hA.continuousOn.mono htr
  have hBc := conjCLE.continuous.comp_continuousOn (hB.continuousOn.mono htr)
  have hsplit : ∀ γ ∈ FreeAbelianGroup.support C,
      ((∫ t in γ.a..γ.b, deriv γ t * A (γ t)) +
          conj (∫ t in γ.a..γ.b, deriv γ t * conj (B (γ t)))) =
        (∫ t in γ.a..γ.b, TauCeti.Green.circulationFun P1 Q1 γ t : ℝ) +
          I * (∫ t in γ.a..γ.b, TauCeti.Green.circulationFun P2 Q2 γ t : ℝ) := fun γ hγ ↦ by
    have iA : IntervalIntegrable (fun t ↦ A (γ t) * deriv γ t) volume γ.a γ.b := by
      simpa [smul_eq_mul, mul_comm] using
        TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hAc hγ
    have iB : IntervalIntegrable (fun t ↦ deriv γ t * conj (B (γ t))) volume γ.a γ.b := by
      simpa [smul_eq_mul] using TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hBc hγ
    obtain ⟨iB', hconj⟩ := openOneForm_split_conj iB
    have hre := (Complex.reCLM.intervalIntegral_comp_comm (iA.add iB')).symm
    have him := (Complex.imCLM.intervalIntegral_comp_comm (iA.add iB')).symm
    rw [show (fun t ↦ Complex.reCLM (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))) =
        fun t ↦ TauCeti.Green.circulationFun P1 Q1 γ t from funext fun t ↦ by
          simp [Complex.reCLM_apply, TauCeti.Green.circulationFun, P1, Q1]; ring] at hre
    rw [show (fun t ↦ Complex.imCLM (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))) =
        fun t ↦ TauCeti.Green.circulationFun P2 Q2 γ t from funext fun t ↦ by
          simp [Complex.imCLM_apply, TauCeti.Green.circulationFun, P2, Q2]; ring] at him
    rw [hconj, show (∫ t in γ.a..γ.b, deriv γ t * A (γ t)) = ∫ t in γ.a..γ.b, A (γ t) * deriv γ t
        from intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      ← intervalIntegral.integral_add iA iB']
    exact Complex.ext (by simpa [Complex.reCLM_apply] using hre)
      (by simpa [Complex.imCLM_apply] using him)
  have hsum : complexOneFormIntegral A B C =
      ((∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℝ) *
          ∫ t in γ.a..γ.b, TauCeti.Green.circulationFun P1 Q1 γ t : ℝ) : ℂ) +
        I * ((∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℝ) *
          ∫ t in γ.a..γ.b, TauCeti.Green.circulationFun P2 Q2 γ t : ℝ) : ℂ) := by
    rw [complexOneFormIntegral_apply, TauCeti.Contour.Cycle.integral_eq_sum_support,
      TauCeti.Contour.Cycle.integral_eq_sum_support, map_sum, ← Finset.sum_add_distrib]
    push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hc : conj (FreeAbelianGroup.coeff γ C : ℂ) = (FreeAbelianGroup.coeff γ C : ℂ) := by
      rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
    simp only [zsmul_eq_mul, smul_eq_mul]; rw [map_mul, hc, ← mul_add, hsplit γ hγ]; ring
  rw [hsum, hint hP1 hQ1 hcurl1, hint hP2 hQ2 hcurl2]; simp

/-- Contour-homology invariance of closed complex 1-form integrals on `U`. -/
theorem complexOneFormIntegral_eq_of_homologous {A B : ℂ → ℂ} {U : Set ℂ}
    {C₁ C₂ : TauCeti.Contour.Cycle} (hU : IsOpen U) (hC₁ : C₁.IsIn U) (hC₂ : C₂.IsIn U)
    (hhom : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₁ =
      TauCeti.Contour.Cycle.windingNumber z C₂) (hA : ContDiffOn ℝ 1 A U) (hB : ContDiffOn ℝ 1 B U)
    (hclosed : ∀ w ∈ U, delZBar A w = delZ B w) :
    complexOneFormIntegral A B C₁ = complexOneFormIntegral A B C₂ := by
  have hdiff_in : (C₁ - C₂).IsIn U := by
    rw [sub_eq_add_neg]; exact hC₁.add (TauCeti.Contour.Cycle.isIn_neg_iff.mpr hC₂)
  have hdiff_null : (C₁ - C₂).IsNullHomologous U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]; intro z hz; rw [map_sub, hhom z hz, sub_self]
  have hzero := complexOneFormIntegral_eq_zero_of_closed hU hdiff_in hdiff_null hA hB hclosed
  simp only [complexOneFormIntegral_apply, map_sub] at hzero ⊢; linear_combination hzero

/-- Chiral classical energy `\mathcal{E} = (M/4) ∫_C (dw T_2 + d\bar w Θ_0)` (`\eqref{epsilon}`). -/
def chiralEnergy (M : ℝ) (T2 Θ0 : ℂ → ℂ) (C : TauCeti.Contour.Cycle) : ℂ :=
  ((M : ℂ) / 4) * complexOneFormIntegral T2 Θ0 C

/-- Anti-chiral energy `\bar{\mathcal{E}} = (M/4) ∫_C (dw Θ_0 + d\bar w \bar T_2)`
(`\eqref{epsilon}`). -/
def antiChiralEnergy (M : ℝ) (T2Bar Θ0 : ℂ → ℂ) (C : TauCeti.Contour.Cycle) : ℂ :=
  ((M : ℂ) / 4) * complexOneFormIntegral Θ0 T2Bar C

/-- Classical total energy `E = \mathcal{E} + \bar{\mathcal{E}}` (`\eqref{E:P}`). -/
def classicalEnergy (M : ℝ) (ηHat : ℂ → ℂ) (C1 C1Bar : TauCeti.Contour.Cycle) : ℂ :=
  chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 +
    antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar

/-- Classical total momentum `P = \mathcal{E} - \bar{\mathcal{E}}` (`\eqref{E:P}`). -/
def classicalMomentum (M : ℝ) (ηHat : ℂ → ℂ) (C1 C1Bar : TauCeti.Contour.Cycle) : ℂ :=
  chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 -
    antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar

lemma chiralEnergy_def : chiralEnergy =
    fun (M : ℝ) T2 Θ0 C ↦ ((M : ℂ) / 4) * complexOneFormIntegral T2 Θ0 C := by rfl

lemma antiChiralEnergy_def : antiChiralEnergy =
    fun (M : ℝ) T2Bar Θ0 C ↦ ((M : ℂ) / 4) * complexOneFormIntegral Θ0 T2Bar C := by rfl

lemma classicalEnergy_def : classicalEnergy = fun M ηHat C1 C1Bar ↦
    chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 +
      antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar := by rfl

lemma classicalMomentum_def : classicalMomentum = fun M ηHat C1 C1Bar ↦
    chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 -
      antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar := by rfl

@[simp] lemma chiralEnergy_apply (M : ℝ) (T2 Θ0 : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    chiralEnergy M T2 Θ0 C = ((M : ℂ) / 4) * complexOneFormIntegral T2 Θ0 C := by rfl

@[simp] lemma antiChiralEnergy_apply (M : ℝ) (T2Bar Θ0 : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    antiChiralEnergy M T2Bar Θ0 C = ((M : ℂ) / 4) * complexOneFormIntegral Θ0 T2Bar C := by rfl

@[simp] lemma classicalEnergy_apply (M : ℝ) (ηHat : ℂ → ℂ) (C1 C1Bar : TauCeti.Contour.Cycle) :
    classicalEnergy M ηHat C1 C1Bar = chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 +
      antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar := by rfl

@[simp] lemma classicalMomentum_apply (M : ℝ) (ηHat : ℂ → ℂ) (C1 C1Bar : TauCeti.Contour.Cycle) :
    classicalMomentum M ηHat C1 C1Bar = chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1 -
      antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar := by rfl

private lemma stress_closed_of_shGSolution {ηHat : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U) :
    ContDiffOn ℝ 1 (stressT2 ηHat) U ∧ ContDiffOn ℝ 1 (stressT2Bar ηHat) U ∧
      ContDiffOn ℝ 1 (stressTheta0 ηHat) U ∧
      (∀ w ∈ U, delZBar (stressT2 ηHat) w = delZ (stressTheta0 ηHat) w) ∧
      (∀ w ∈ U, delZBar (stressTheta0 ηHat) w = delZ (stressT2Bar ηHat) w) := by
  have hdw := contDiffOn_delZ_of_isOpen hU hη (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hdw2 := contDiffOn_delZ_of_isOpen hU hdw (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdwb : ContDiffOn ℝ 2 (fun w ↦ delZBar ηHat w) U := by
    simpa [delZBar_def] using
      hη.conjWirtingerDeriv_apply_of_isOpen hU (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1
  have hdwb2 : ContDiffOn ℝ 1 (fun w ↦ delZBar (fun u ↦ delZBar ηHat u) w) U := by
    simpa [delZBar_def] using
      hdwb.conjWirtingerDeriv_apply_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) 1
  have hsol' : ∀ w ∈ U, shGEoMResidual ηHat w = 0 := (isShGSolution_iff ηHat U).mp hsol
  refine ⟨((contDiffOn_const (c := (2 : ℂ)⁻¹)).mul (((hdw.of_le (by norm_num)).pow 2).sub
      hdw2)).congr fun _ _ ↦ by simp [schwarzianPot_def],
    ((contDiffOn_const (c := (2 : ℂ)⁻¹)).mul (((hdwb.of_le (by norm_num)).pow 2).sub
      hdwb2)).congr fun _ _ ↦ by simp [schwarzianPotBar_def],
    ((((contDiffOn_const (c := (-2 : ℂ))).mul (hη.of_le (by norm_num))).cexp).sub
      (contDiffOn_const (c := (1 : ℂ)))).congr fun _ _ ↦ by simp,
    fun w hw ↦ delZBar_stressT2_eq_delZ_stressTheta0 (hη.contDiffAt (hU.mem_nhds hw))
      (eventually_of_mem (hU.mem_nhds hw) hsol'),
    fun w hw ↦ (delZ_stressT2Bar_eq_delZBar_stressTheta0 (hη.contDiffAt (hU.mem_nhds hw))
      (eventually_of_mem (hU.mem_nhds hw) hsol')).symm⟩

/-- Contour-homology invariance of `chiralEnergy` for `C^3` sinh-Gordon solutions on `U`. -/
theorem chiralEnergy_eq_of_homologous {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {C₁ C₂ : TauCeti.Contour.Cycle} (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hC₁ : C₁.IsIn U) (hC₂ : C₂.IsIn U)
    (hhom : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₁ =
      TauCeti.Contour.Cycle.windingNumber z C₂) :
    chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C₁ =
      chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C₂ := by
  obtain ⟨hT2, _, hTheta0, hc, _⟩ := stress_closed_of_shGSolution hU hη hsol
  rw [chiralEnergy_apply, chiralEnergy_apply,
    complexOneFormIntegral_eq_of_homologous hU hC₁ hC₂ hhom hT2 hTheta0 hc]

/-- Contour-homology invariance of `antiChiralEnergy` for `C^3` sinh-Gordon solutions on `U`. -/
theorem antiChiralEnergy_eq_of_homologous {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {C₁ C₂ : TauCeti.Contour.Cycle} (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hC₁ : C₁.IsIn U) (hC₂ : C₂.IsIn U)
    (hhom : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₁ =
      TauCeti.Contour.Cycle.windingNumber z C₂) :
    antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C₁ =
      antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C₂ := by
  obtain ⟨_, hT2Bar, hTheta0, _, hc⟩ := stress_closed_of_shGSolution hU hη hsol
  rw [antiChiralEnergy_apply, antiChiralEnergy_apply,
    complexOneFormIntegral_eq_of_homologous hU hC₁ hC₂ hhom hTheta0 hT2Bar hc]

/-- Contour-homology invariance of the classical total energy `E` (`\eqref{E:P}`). -/
theorem classicalEnergy_eq_of_homologous {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {C₁ C₁' C₂ C₂' : TauCeti.Contour.Cycle} (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hC₁ : C₁.IsIn U) (hC₁' : C₁'.IsIn U) (hC₂ : C₂.IsIn U)
    (hC₂' : C₂'.IsIn U) (hhom₁ : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₁ =
      TauCeti.Contour.Cycle.windingNumber z C₁')
    (hhom₂ : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₂ =
      TauCeti.Contour.Cycle.windingNumber z C₂') :
    classicalEnergy M ηHat C₁ C₂ = classicalEnergy M ηHat C₁' C₂' := by
  rw [classicalEnergy_apply, classicalEnergy_apply,
    chiralEnergy_eq_of_homologous hU hη hsol hC₁ hC₁' hhom₁,
    antiChiralEnergy_eq_of_homologous hU hη hsol hC₂ hC₂' hhom₂]

/-- Contour-homology invariance of the classical total momentum `P` (`\eqref{E:P}`). -/
theorem classicalMomentum_eq_of_homologous {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {C₁ C₁' C₂ C₂' : TauCeti.Contour.Cycle} (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hC₁ : C₁.IsIn U) (hC₁' : C₁'.IsIn U) (hC₂ : C₂.IsIn U)
    (hC₂' : C₂'.IsIn U) (hhom₁ : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₁ =
      TauCeti.Contour.Cycle.windingNumber z C₁')
    (hhom₂ : ∀ z ∉ U, TauCeti.Contour.Cycle.windingNumber z C₂ =
      TauCeti.Contour.Cycle.windingNumber z C₂') :
    classicalMomentum M ηHat C₁ C₂ = classicalMomentum M ηHat C₁' C₂' := by
  rw [classicalMomentum_apply, classicalMomentum_apply,
    chiralEnergy_eq_of_homologous hU hη hsol hC₁ hC₁' hhom₁,
    antiChiralEnergy_eq_of_homologous hU hη hsol hC₂ hC₂' hhom₂]

end StressEnergy

/-! ### Open-contour 1-forms, classical charges, and higher IMs `(3.12)`–`(3.17)` -/

section OpenContours

/-- Open-contour complex 1-form integral `∫_a^b (A(γ(t)) γ'(t) + B(γ(t)) \overline{γ'(t)}) dt`. -/
def openOneFormIntegral (A B : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))

lemma openOneFormIntegral_def : openOneFormIntegral = fun A B γ a b ↦
    ∫ t in a..b, (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t)) := by rfl

@[simp] lemma openOneFormIntegral_apply (A B : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    openOneFormIntegral A B γ a b =
      ∫ t in a..b, (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t)) := by rfl

/-- Difference loop traversing `γ₁` on `[a, b]` and returning along `γ₂(2b - t)`. -/
def closedDiffCurve (γ₁ γ₂ : ℝ → ℂ) (b t : ℝ) : ℂ := if t ≤ b then γ₁ t else γ₂ (2 * b - t)

lemma closedDiffCurve_def :
    closedDiffCurve = fun γ₁ γ₂ b t ↦ if t ≤ b then γ₁ t else γ₂ (2 * b - t) := by rfl

@[simp] lemma closedDiffCurve_apply (γ₁ γ₂ : ℝ → ℂ) (b t : ℝ) :
    closedDiffCurve γ₁ γ₂ b t = if t ≤ b then γ₁ t else γ₂ (2 * b - t) := by rfl

private lemma closedDiffCurve_loop_props {U : Set ℂ} {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b)
    (hmap₁ : MapsTo γ₁ (uIcc a b) U) (hmap₂ : MapsTo γ₂ (uIcc a b) U)
    (ha : γ₁ a = γ₂ a) (hb : γ₁ b = γ₂ b) :
    TauCeti.IsPiecewiseC1On (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) ∧
      closedDiffCurve γ₁ γ₂ b a = closedDiffCurve γ₁ γ₂ b (2 * b - a) ∧
      MapsTo (closedDiffCurve γ₁ γ₂ b) (uIcc a (2 * b - a)) U := by
  refine ⟨hγ₁.if_le (by simpa [show 2 * b - b = b by ring] using (hγ₂.comp_const_sub (2 * b)).symm)
      hab (by linarith) (by simpa [show 2 * b - b = b by ring] using hb), ?_, fun t ht ↦ ?_⟩
  · by_cases hle : 2 * b - a ≤ b
    · exact congrArg (closedDiffCurve γ₁ γ₂ b) (by linarith)
    · simp [closedDiffCurve_apply, hab, hle, ha]
  · rw [uIcc_of_le (by linarith)] at ht; by_cases htb : t ≤ b
    · simpa [closedDiffCurve_apply, htb] using hmap₁ (uIcc_of_le hab ▸ ⟨ht.1, htb⟩)
    · simpa [closedDiffCurve_apply, htb] using hmap₂ (uIcc_of_le hab ▸ ⟨by linarith [ht.2],
        by linarith⟩)

/-- Fixed-endpoint homology invariance of closed complex 1-form integrals in `U`. -/
theorem openOneFormIntegral_eq_of_fixed_endpoints {A B : ℂ → ℂ} {U : Set ℂ}
    {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U)
    (hB : ContDiffOn ℝ 1 B U) (hclosed : ∀ w ∈ U, delZBar A w = delZ B w)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b)
    (hmap₁ : MapsTo γ₁ (uIcc a b) U) (hmap₂ : MapsTo γ₂ (uIcc a b) U)
    (ha : γ₁ a = γ₂ a) (hb : γ₁ b = γ₂ b)
    (hnull : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) U) :
    openOneFormIntegral A B γ₁ a b = openOneFormIntegral A B γ₂ a b := by
  rcases hab.eq_or_lt with rfl | hab_lt; · simp [openOneFormIntegral_apply]
  let γ : ℝ → ℂ := closedDiffCurve γ₁ γ₂ b
  obtain ⟨hγ_loop, hclosed_pt, hmap⟩ := closedDiffCurve_loop_props hab hγ₁ hγ₂ hmap₁ hmap₂ ha hb
  have hzero := complexOneFormIntegral_eq_zero_of_closed hU
    ((TauCeti.Contour.Cycle.isIn_of_raw_iff γ hγ_loop hclosed_pt U).mpr hmap)
    ((TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff γ hγ_loop hclosed_pt U).mpr hnull)
    hA hB hclosed
  have iA : IntervalIntegrable (fun t ↦ A (γ t) * deriv γ t) volume a (2 * b - a) := by
    simpa only [smul_eq_mul, mul_comm] using
      hγ_loop.intervalIntegrable_deriv_smul_comp_of_mapsTo hA.continuousOn hmap
  have hBc : ContinuousOn (fun w ↦ conj (B w)) U :=
    conjCLE.continuous.comp_continuousOn hB.continuousOn
  have iBc : IntervalIntegrable (fun t ↦ deriv γ t * conj (B (γ t))) volume a (2 * b - a) := by
    simpa only [smul_eq_mul] using hγ_loop.intervalIntegrable_deriv_smul_comp_of_mapsTo hBc hmap
  obtain ⟨iB', hconj⟩ := openOneForm_split_conj iBc
  have hopen_zero :
      (∫ t in a..(2 * b - a), (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))) = 0 := by
    rw [complexOneFormIntegral_apply, TauCeti.Contour.Cycle.integral_of_raw,
      TauCeti.Contour.Cycle.integral_of_raw] at hzero; simp only [smul_eq_mul] at hzero
    rw [hconj, show (∫ t in a..(2 * b - a), deriv γ t * A (γ t)) = ∫ t in a..(2 * b - a),
        A (γ t) * deriv γ t from intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      ← intervalIntegral.integral_add iA iB'] at hzero; exact hzero
  have hpart1 : (∫ t in a..b, (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))) =
      openOneFormIntegral A B γ₁ a b := by
    have heq : EqOn γ γ₁ (uIoo a b) := fun t ht ↦ by rw [uIoo_of_lt hab_lt] at ht; simp [γ, ht.2.le]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [heq ht, heq.deriv (by rw [uIoo_of_lt hab_lt]; exact isOpen_Ioo) ht]
  obtain ⟨p₂, hp₂⟩ := hγ₂.exists_finset_differentiableAt
  have hS_ae : ∀ᵐ t ∂volume, t ∉ insert (2 * b - a) ((fun u ↦ 2 * b - u) '' (p₂ : Set ℝ)) :=
    ((p₂.finite_toSet.image _).insert _).countable.ae_notMem volume
  have hpart2 : (∫ t in b..(2 * b - a), (A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t))) =
      -openOneFormIntegral A B γ₂ a b := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc b (2 * b - a) →
        A (γ t) * deriv γ t + B (γ t) * conj (deriv γ t) = -(A (γ₂ (2 * b - t)) *
          deriv γ₂ (2 * b - t) + B (γ₂ (2 * b - t)) * conj (deriv γ₂ (2 * b - t))) := by
      filter_upwards [hS_ae] with t htS htI; rw [uIoc_of_le (by linarith)] at htI
      have htIoo : t ∈ Ioo b (2 * b - a) := ⟨htI.1, lt_of_le_of_ne htI.2 fun h ↦ htS (by simp [h])⟩
      have hdγ₂ : DifferentiableAt ℝ γ₂ (2 * b - t) := hp₂ (2 * b - t)
        ⟨⟨by rw [min_eq_left hab]; linarith [htIoo.2],
            by rw [max_eq_right hab]; linarith [htIoo.1]⟩,
          fun hp ↦ htS (Set.mem_insert_of_mem _ ⟨2 * b - t, hp, by ring⟩)⟩
      have hder_rev := (hdγ₂.hasDerivAt.scomp t ((hasDerivAt_const t (2 * b)).sub
        (hasDerivAt_id t))).deriv
      simp only [zero_sub, neg_smul, one_smul] at hder_rev
      have hγ_nhds : γ =ᶠ[𝓝 t] fun s ↦ γ₂ (2 * b - s) :=
        .mono (isOpen_Ioo.mem_nhds htIoo) fun s hs ↦ by simp [γ, not_le.mpr hs.1]
      rw [hγ_nhds.eq_of_nhds, hγ_nhds.deriv_eq,
        show (fun s ↦ γ₂ (2 * b - s)) = γ₂ ∘ (2 * b - ·) from rfl, hder_rev, map_neg]; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun u ↦ A (γ₂ u) * deriv γ₂ u +
        B (γ₂ u) * conj (deriv γ₂ u)) (2 * b)]
    simp [show 2 * b - (2 * b - a) = a by ring, show 2 * b - b = b by ring]
  have iF := iA.add iB'; have hcomb := intervalIntegral.integral_add_adjacent_intervals
    (iF.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hab, by linarith⟩))))
    (iF.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨hab, by linarith⟩)) right_mem_uIcc))
  rw [hopen_zero, hpart1, hpart2] at hcomb
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hcomb)

/-- Open-contour chiral classical energy `\mathcal{E} = (M/4) ∫_γ (dw T_2 + d\bar w Θ_0)`
(`\eqref{epsilon}`). -/
def arcChiralEnergy (M : ℝ) (T2 Θ0 : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((M : ℂ) / 4) * openOneFormIntegral T2 Θ0 γ a b

/-- Open-contour anti-chiral energy `\bar{\mathcal{E}}` (`\eqref{epsilon}`). -/
def arcAntiChiralEnergy (M : ℝ) (T2Bar Θ0 : ℂ → ℂ) (γBar : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((M : ℂ) / 4) * openOneFormIntegral Θ0 T2Bar γBar a b

/-- Open-contour classical total energy `E = \mathcal{E} + \bar{\mathcal{E}}` (`\eqref{E:P}`). -/
def arcClassicalEnergy (M : ℝ) (ηHat : ℂ → ℂ) (γ1 : ℝ → ℂ) (a1 b1 : ℝ) (γ1Bar : ℝ → ℂ)
    (a2 b2 : ℝ) : ℂ := arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 +
  arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2

/-- Open-contour classical total momentum `P = \mathcal{E} - \bar{\mathcal{E}}` (`\eqref{E:P}`). -/
def arcClassicalMomentum (M : ℝ) (ηHat : ℂ → ℂ) (γ1 : ℝ → ℂ) (a1 b1 : ℝ) (γ1Bar : ℝ → ℂ)
    (a2 b2 : ℝ) : ℂ := arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 -
  arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2

lemma arcChiralEnergy_def : arcChiralEnergy =
    fun (M : ℝ) T2 Θ0 γ a b ↦ ((M : ℂ) / 4) * openOneFormIntegral T2 Θ0 γ a b := by rfl

lemma arcAntiChiralEnergy_def : arcAntiChiralEnergy =
    fun (M : ℝ) T2Bar Θ0 γBar a b ↦ ((M : ℂ) / 4) * openOneFormIntegral Θ0 T2Bar γBar a b := by rfl

lemma arcClassicalEnergy_def : arcClassicalEnergy = fun M ηHat γ1 a1 b1 γ1Bar a2 b2 ↦
    arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 +
      arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2 := by rfl

lemma arcClassicalMomentum_def : arcClassicalMomentum = fun M ηHat γ1 a1 b1 γ1Bar a2 b2 ↦
    arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 -
      arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2 := by rfl

@[simp] lemma arcChiralEnergy_apply (M : ℝ) (T2 Θ0 : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcChiralEnergy M T2 Θ0 γ a b = ((M : ℂ) / 4) * openOneFormIntegral T2 Θ0 γ a b := by rfl

@[simp] lemma arcAntiChiralEnergy_apply (M : ℝ) (T2Bar Θ0 : ℂ → ℂ) (γBar : ℝ → ℂ) (a b : ℝ) :
    arcAntiChiralEnergy M T2Bar Θ0 γBar a b =
      ((M : ℂ) / 4) * openOneFormIntegral Θ0 T2Bar γBar a b := by rfl

@[simp] lemma arcClassicalEnergy_apply (M : ℝ) (ηHat : ℂ → ℂ) (γ1 : ℝ → ℂ) (a1 b1 : ℝ)
    (γ1Bar : ℝ → ℂ) (a2 b2 : ℝ) : arcClassicalEnergy M ηHat γ1 a1 b1 γ1Bar a2 b2 =
      arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 +
        arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2 := by rfl

@[simp] lemma arcClassicalMomentum_apply (M : ℝ) (ηHat : ℂ → ℂ) (γ1 : ℝ → ℂ) (a1 b1 : ℝ)
    (γ1Bar : ℝ → ℂ) (a2 b2 : ℝ) : arcClassicalMomentum M ηHat γ1 a1 b1 γ1Bar a2 b2 =
      arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ1 a1 b1 -
        arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ1Bar a2 b2 := by rfl

/-- Fixed-endpoint homology invariance of `arcChiralEnergy` for `C³` sinh-Gordon solutions. -/
theorem arcChiralEnergy_eq_of_fixed_endpoints {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ} {γ₁ γ₂ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b) (hmap₁ : MapsTo γ₁ (uIcc a b) U)
    (hmap₂ : MapsTo γ₂ (uIcc a b) U) (ha : γ₁ a = γ₂ a) (hb : γ₁ b = γ₂ b)
    (hnull : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) U) :
    arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ₁ a b =
      arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ₂ a b := by
  obtain ⟨hT2, _, hTheta0, hc, _⟩ := stress_closed_of_shGSolution hU hη hsol
  rw [arcChiralEnergy_apply, arcChiralEnergy_apply,
    openOneFormIntegral_eq_of_fixed_endpoints hab hU hT2 hTheta0 hc hγ₁ hγ₂ hmap₁ hmap₂ ha hb hnull]

/-- Fixed-endpoint homology invariance of `arcAntiChiralEnergy` for `C³` sinh-Gordon solutions. -/
theorem arcAntiChiralEnergy_eq_of_fixed_endpoints {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U)
    (hsol : IsShGSolution ηHat U) (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b) (hmap₁ : MapsTo γ₁ (uIcc a b) U)
    (hmap₂ : MapsTo γ₂ (uIcc a b) U) (ha : γ₁ a = γ₂ a) (hb : γ₁ b = γ₂ b)
    (hnull : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) U) :
    arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ₁ a b =
      arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ₂ a b := by
  obtain ⟨_, hT2Bar, hTheta0, _, hc⟩ := stress_closed_of_shGSolution hU hη hsol
  rw [arcAntiChiralEnergy_apply, arcAntiChiralEnergy_apply,
    openOneFormIntegral_eq_of_fixed_endpoints hab hU hTheta0 hT2Bar hc hγ₁ hγ₂ hmap₁ hmap₂
      ha hb hnull]

private lemma straightSegment_nullHomologous {U : Set ℂ} {x wA wA' : ℂ} {γ₁ : ℝ → ℂ}
    {a b : ℝ} (hab_lt : a < b) (hstar : StarConvex ℝ x U)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hmap₁ : MapsTo γ₁ (uIcc a b) U)
    (ha : γ₁ a = wA) (hb : γ₁ b = wA') (hseg : segment ℝ wA wA' ⊆ U) :
    let seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
    TauCeti.IsPiecewiseC1On seg a b ∧ MapsTo seg (uIcc a b) U ∧ seg a = wA ∧ seg b = wA' ∧
      TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ seg b) a (2 * b - a) U := by
  dsimp only; set seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
  have hsa : seg a = wA := by simp [seg]
  have hsb : seg b = wA' := by dsimp [seg]; rw [div_self hba]; simp
  have hγ₂ : TauCeti.IsPiecewiseC1On seg a b := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (b - a))).mul contDiff_const)).contDiffOn
  have hmap₂ : MapsTo seg (uIcc a b) U := fun t ht ↦ by
    rw [uIcc_of_le hab_lt.le] at ht
    refine hseg ((segment_eq_image' ℝ wA wA').symm ▸ ⟨(t - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab_lt).le,
        (div_le_one (sub_pos.mpr hab_lt)).mpr (sub_le_sub_right ht.2 a)⟩, ?_⟩)
    simp [seg, Complex.real_smul]
  obtain ⟨hγ_loop, hclosed_pt, hmap_loop⟩ :=
    closedDiffCurve_loop_props hab_lt.le hγ₁ hγ₂ hmap₁ hmap₂ (ha.trans hsa.symm) (hb.trans hsb.symm)
  exact ⟨hγ₂, hmap₂, hsa, hsb,
    TauCeti.Contour.isNullHomologous_of_starConvex hstar hγ_loop hclosed_pt hmap_loop⟩

/-- Straightening `γ₁` to the straight segment joining `wA` to `wA'` in a star-convex
singularity-free domain `U` (`main.tex:464`). -/
theorem arcChiralEnergy_eq_straightSegment {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ} {x wA wA' : ℂ}
    {γ₁ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hstar : StarConvex ℝ x U)
    (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hmap₁ : MapsTo γ₁ (uIcc a b) U)
    (ha : γ₁ a = wA) (hb : γ₁ b = wA') (hseg : segment ℝ wA wA' ⊆ U) :
    let seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
    arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) γ₁ a b =
      arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) seg a b := by
  dsimp only; set seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
  rcases hab.eq_or_lt with rfl | hab_lt; · simp [arcChiralEnergy_apply, openOneFormIntegral_apply]
  obtain ⟨hγ₂, hmap₂, hsa, hsb, hnull⟩ :=
    straightSegment_nullHomologous hab_lt hstar hγ₁ hmap₁ ha hb hseg
  exact arcChiralEnergy_eq_of_fixed_endpoints hab hU hη hsol hγ₁ hγ₂ hmap₁ hmap₂
    (ha.trans hsa.symm) (hb.trans hsb.symm) hnull

/-- Straightening `γ₁` to the straight segment joining `wA` to `wA'` in a star-convex
singularity-free domain `U` for the anti-chiral classical energy (`main.tex:464`). -/
theorem arcAntiChiralEnergy_eq_straightSegment {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {x wA wA' : ℂ} {γ₁ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hstar : StarConvex ℝ x U) (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hmap₁ : MapsTo γ₁ (uIcc a b) U)
    (ha : γ₁ a = wA) (hb : γ₁ b = wA') (hseg : segment ℝ wA wA' ⊆ U) :
    let seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
    arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) γ₁ a b =
      arcAntiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) seg a b := by
  dsimp only; set seg : ℝ → ℂ := fun t ↦ wA + (((t - a) / (b - a) : ℝ) : ℂ) * (wA' - wA)
  rcases hab.eq_or_lt with rfl | hab_lt; · simp [arcAntiChiralEnergy_apply,
    openOneFormIntegral_apply]
  obtain ⟨hγ₂, hmap₂, hsa, hsb, hnull⟩ :=
    straightSegment_nullHomologous hab_lt hstar hγ₁ hmap₁ ha hb hseg
  exact arcAntiChiralEnergy_eq_of_fixed_endpoints hab hU hη hsol hγ₁ hγ₂ hmap₁ hmap₂
    (ha.trans hsa.symm) (hb.trans hsb.symm) hnull

/-- Fixed-endpoint homology invariance of `arcClassicalEnergy` (`\eqref{E:P}`). -/
theorem arcClassicalEnergy_eq_of_fixed_endpoints {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {γ₁ γ₁' : ℝ → ℂ} {a₁ b₁ : ℝ} {γ₂ γ₂' : ℝ → ℂ} {a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a₁ b₁) (hγ₁' : TauCeti.IsPiecewiseC1On γ₁' a₁ b₁)
    (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a₂ b₂) (hγ₂' : TauCeti.IsPiecewiseC1On γ₂' a₂ b₂)
    (hmap₁ : MapsTo γ₁ (uIcc a₁ b₁) U) (hmap₁' : MapsTo γ₁' (uIcc a₁ b₁) U)
    (hmap₂ : MapsTo γ₂ (uIcc a₂ b₂) U) (hmap₂' : MapsTo γ₂' (uIcc a₂ b₂) U)
    (ha₁ : γ₁ a₁ = γ₁' a₁) (hb₁ : γ₁ b₁ = γ₁' b₁) (ha₂ : γ₂ a₂ = γ₂' a₂) (hb₂ : γ₂ b₂ = γ₂' b₂)
    (hnull₁ : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₁' b₁) a₁ (2 * b₁ - a₁) U)
    (hnull₂ : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₂ γ₂' b₂) a₂ (2 * b₂ - a₂) U) :
    arcClassicalEnergy M ηHat γ₁ a₁ b₁ γ₂ a₂ b₂ =
      arcClassicalEnergy M ηHat γ₁' a₁ b₁ γ₂' a₂ b₂ := by
  rw [arcClassicalEnergy_apply, arcClassicalEnergy_apply,
    arcChiralEnergy_eq_of_fixed_endpoints hab₁ hU hη hsol hγ₁ hγ₁' hmap₁ hmap₁' ha₁ hb₁ hnull₁,
    arcAntiChiralEnergy_eq_of_fixed_endpoints hab₂ hU hη hsol hγ₂ hγ₂' hmap₂ hmap₂' ha₂ hb₂ hnull₂]

/-- Fixed-endpoint homology invariance of `arcClassicalMomentum` (`\eqref{E:P}`). -/
theorem arcClassicalMomentum_eq_of_fixed_endpoints {M : ℝ} {ηHat : ℂ → ℂ} {U : Set ℂ}
    {γ₁ γ₁' : ℝ → ℂ} {a₁ b₁ : ℝ} {γ₂ γ₂' : ℝ → ℂ} {a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a₁ b₁) (hγ₁' : TauCeti.IsPiecewiseC1On γ₁' a₁ b₁)
    (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a₂ b₂) (hγ₂' : TauCeti.IsPiecewiseC1On γ₂' a₂ b₂)
    (hmap₁ : MapsTo γ₁ (uIcc a₁ b₁) U) (hmap₁' : MapsTo γ₁' (uIcc a₁ b₁) U)
    (hmap₂ : MapsTo γ₂ (uIcc a₂ b₂) U) (hmap₂' : MapsTo γ₂' (uIcc a₂ b₂) U)
    (ha₁ : γ₁ a₁ = γ₁' a₁) (hb₁ : γ₁ b₁ = γ₁' b₁) (ha₂ : γ₂ a₂ = γ₂' a₂) (hb₂ : γ₂ b₂ = γ₂' b₂)
    (hnull₁ : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₁' b₁) a₁ (2 * b₁ - a₁) U)
    (hnull₂ : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₂ γ₂' b₂) a₂ (2 * b₂ - a₂) U) :
    arcClassicalMomentum M ηHat γ₁ a₁ b₁ γ₂ a₂ b₂ =
      arcClassicalMomentum M ηHat γ₁' a₁ b₁ γ₂' a₂ b₂ := by
  rw [arcClassicalMomentum_apply, arcClassicalMomentum_apply,
    arcChiralEnergy_eq_of_fixed_endpoints hab₁ hU hη hsol hγ₁ hγ₁' hmap₁ hmap₁' ha₁ hb₁ hnull₁,
    arcAntiChiralEnergy_eq_of_fixed_endpoints hab₂ hU hη hsol hγ₂ hγ₂' hmap₂ hmap₂' ha₂ hb₂ hnull₂]

/-- Exact evaluation of `openOneFormIntegral` for constant 1-forms along `[a, b]`. -/
theorem openOneFormIntegral_const_segment (c₁ c₂ : ℂ) (a b : ℝ) :
    openOneFormIntegral (fun _ ↦ c₁) (fun _ ↦ c₂) (fun t : ℝ ↦ (t : ℂ)) a b =
      (c₁ + c₂) * ((b : ℂ) - a) := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).deriv.trans (by simp)
  simp [openOneFormIntegral_apply, hderiv]; ring

/-- Non-vanishing open-segment evaluation for `\hat η = i π / 2` on `[0, L]`. -/
theorem arcChiralEnergy_const_pi_half_segment (M L : ℝ) :
    let ηHat : ℂ → ℂ := fun _ ↦ I * (Real.pi / 2 : ℂ)
    IsShGSolution ηHat Set.univ ∧ arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat)
      (fun t : ℝ ↦ (t : ℂ)) 0 L = -((M * L / 2 : ℝ) : ℂ) ∧ (M ≠ 0 → L ≠ 0 →
        arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) (fun t : ℝ ↦ (t : ℂ)) 0 L ≠ 0) := by
  dsimp only; set ηHat : ℂ → ℂ := fun _ ↦ I * (Real.pi / 2 : ℂ)
  have hsol : IsShGSolution ηHat Set.univ := (isShGSolution_iff ηHat Set.univ).mpr fun w _ ↦ by
    simp only [shGEoMResidual_apply, ηHat, delZBar_const, delZ_const]
    rw [show 2 * (I * ((Real.pi : ℂ) / 2)) = Real.pi * I by ring,
      show -2 * (I * ((Real.pi : ℂ) / 2)) = -(Real.pi * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have heval : arcChiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat)
      (fun t : ℝ ↦ (t : ℂ)) 0 L = -((M * L / 2 : ℝ) : ℂ) := by
    rw [arcChiralEnergy_apply, show stressT2 ηHat = fun _ ↦ 0 from funext fun _ ↦ by
        simp [stressT2, schwarzianPot_def, delZ_const, ηHat],
      show stressTheta0 ηHat = fun _ ↦ -2 from funext fun w ↦ by
        rw [stressTheta0_apply, show -2 * ηHat w = -(Real.pi * I) by simp only [ηHat]; ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, openOneFormIntegral_const_segment]
    push_cast; ring
  exact ⟨hsol, heval, fun hM hL ↦ by rw [heval, neg_ne_zero, Complex.ofReal_ne_zero]; positivity⟩

/-- Higher holomorphic integral of motion `\mathcal{J}_{2n-1}` (`\eqref{eqn:JJbar}`). -/
def classicalIM (α : ℝ) (n : ℕ) (P2n R2nSub2 : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
    openOneFormIntegral P2n R2nSub2 γ a b

/-- Higher anti-holomorphic integral of motion `\bar{\mathcal{J}}_{2n-1}` (`\eqref{eqn:JJbar}`). -/
def classicalIMBar (α : ℝ) (n : ℕ) (PBar2n RBar2nSub2 : ℂ → ℂ) (γBar : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
    openOneFormIntegral RBar2nSub2 PBar2n γBar a b

lemma classicalIM_def : classicalIM = fun (α : ℝ) (n : ℕ) P2n R2nSub2 γ a b ↦
    (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
      openOneFormIntegral P2n R2nSub2 γ a b := by rfl

lemma classicalIMBar_def : classicalIMBar = fun (α : ℝ) (n : ℕ) PBar2n RBar2nSub2 γBar a b ↦
    (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
      openOneFormIntegral RBar2nSub2 PBar2n γBar a b := by rfl

@[simp] lemma classicalIM_apply (α : ℝ) (n : ℕ) (P2n R2nSub2 : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    classicalIM α n P2n R2nSub2 γ a b =
      (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
        openOneFormIntegral P2n R2nSub2 γ a b := by rfl

@[simp] lemma classicalIMBar_apply (α : ℝ) (n : ℕ) (PBar2n RBar2nSub2 : ℂ → ℂ)
    (γBar : ℝ → ℂ) (a b : ℝ) : classicalIMBar α n PBar2n RBar2nSub2 γBar a b =
      (1 / (2 * (2 * (n : ℝ) - 1) * Real.sin (Real.pi * (2 * (n : ℝ) - 1) / (2 * α))) : ℂ) *
        openOneFormIntegral RBar2nSub2 PBar2n γBar a b := by rfl

/-- Fixed-endpoint homology invariance of `classicalIM` under `\eqref{eqn:cont}`. -/
theorem classicalIM_eq_of_fixed_endpoints {α : ℝ} {n : ℕ} {P2n R2nSub2 : ℂ → ℂ} {U : Set ℂ}
    {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P2n U)
    (hR : ContDiffOn ℝ 1 R2nSub2 U) (hcont : ∀ w ∈ U, delZBar P2n w = delZ R2nSub2 w)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b)
    (hmap₁ : MapsTo γ₁ (uIcc a b) U) (hmap₂ : MapsTo γ₂ (uIcc a b) U) (ha : γ₁ a = γ₂ a)
    (hb : γ₁ b = γ₂ b)
    (hnull : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) U) :
    classicalIM α n P2n R2nSub2 γ₁ a b = classicalIM α n P2n R2nSub2 γ₂ a b := by
  rw [classicalIM_apply, classicalIM_apply,
    openOneFormIntegral_eq_of_fixed_endpoints hab hU hP hR hcont hγ₁ hγ₂ hmap₁ hmap₂ ha hb hnull]

/-- Fixed-endpoint homology invariance of `classicalIMBar` under `\eqref{eqn:cont}`. -/
theorem classicalIMBar_eq_of_fixed_endpoints {α : ℝ} {n : ℕ} {PBar2n RBar2nSub2 : ℂ → ℂ}
    {U : Set ℂ} {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hP : ContDiffOn ℝ 1 PBar2n U) (hR : ContDiffOn ℝ 1 RBar2nSub2 U)
    (hcont : ∀ w ∈ U, delZ PBar2n w = delZBar RBar2nSub2 w)
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a b) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a b)
    (hmap₁ : MapsTo γ₁ (uIcc a b) U) (hmap₂ : MapsTo γ₂ (uIcc a b) U) (ha : γ₁ a = γ₂ a)
    (hb : γ₁ b = γ₂ b)
    (hnull : TauCeti.Contour.IsNullHomologous (closedDiffCurve γ₁ γ₂ b) a (2 * b - a) U) :
    classicalIMBar α n PBar2n RBar2nSub2 γ₁ a b =
      classicalIMBar α n PBar2n RBar2nSub2 γ₂ a b := by
  rw [classicalIMBar_apply, classicalIMBar_apply, openOneFormIntegral_eq_of_fixed_endpoints hab hU
    hR hP (fun w hw ↦ (hcont w hw).symm) hγ₁ hγ₂ hmap₁ hmap₂ ha hb hnull]

private lemma sin_pi_div_two_mul_ne_zero {α : ℝ} (hα : 1 < α) : Real.sin (Real.pi / (2 * α)) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])).ne'

private lemma arcEnergy_eq_im_one_aux {α M : ℝ} (hsin : Real.sin (Real.pi / (2 * α)) ≠ 0)
    (I : ℂ) : ((M : ℂ) / 4) * I = ((M / 2 * Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) *
      ((1 / (2 * (2 * ((1 : ℕ) : ℝ) - 1) *
        Real.sin (Real.pi * (2 * ((1 : ℕ) : ℝ) - 1) / (2 * α))) : ℂ) * I) := by
  have hsc : (Real.sin (Real.pi / (2 * α)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [show Real.sin (Real.pi * (2 * ((1 : ℕ) : ℝ) - 1) / (2 * α)) = Real.sin (Real.pi / (2 * α))
    from congrArg Real.sin (by norm_num)]
  simp only [Nat.cast_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]; field_simp [hsc]; ring

/-- Relation between `arcChiralEnergy` and `classicalIM α 1`. -/
theorem arcChiralEnergy_eq_classicalIM_one {α M : ℝ} (hsin : Real.sin (Real.pi / (2 * α)) ≠ 0)
    (T2 Θ0 : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : arcChiralEnergy M T2 Θ0 γ a b =
      ((M / 2 * Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) * classicalIM α 1 T2 Θ0 γ a b := by
  rw [arcChiralEnergy_apply, classicalIM_apply]; exact arcEnergy_eq_im_one_aux hsin _

/-- Relation between `arcAntiChiralEnergy` and `classicalIMBar α 1`. -/
theorem arcAntiChiralEnergy_eq_classicalIMBar_one {α M : ℝ}
    (hsin : Real.sin (Real.pi / (2 * α)) ≠ 0) (T2Bar Θ0 : ℂ → ℂ) (γBar : ℝ → ℂ) (a b : ℝ) :
    arcAntiChiralEnergy M T2Bar Θ0 γBar a b = ((M / 2 * Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) *
      classicalIMBar α 1 T2Bar Θ0 γBar a b := by
  rw [arcAntiChiralEnergy_apply, classicalIMBar_apply]; exact arcEnergy_eq_im_one_aux hsin _

/-- Relation between `arcChiralEnergy` and `classicalIM α 1` for `α > 1`. -/
theorem arcChiralEnergy_eq_classicalIM_one_of_one_lt {α M : ℝ} (hα : 1 < α) (T2 Θ0 : ℂ → ℂ)
    (γ : ℝ → ℂ) (a b : ℝ) : arcChiralEnergy M T2 Θ0 γ a b =
      ((M / 2 * Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) * classicalIM α 1 T2 Θ0 γ a b :=
  arcChiralEnergy_eq_classicalIM_one (sin_pi_div_two_mul_ne_zero hα) T2 Θ0 γ a b

/-- Relation between `arcAntiChiralEnergy` and `classicalIMBar α 1` for `α > 1`. -/
theorem arcAntiChiralEnergy_eq_classicalIMBar_one_of_one_lt {α M : ℝ} (hα : 1 < α)
    (T2Bar Θ0 : ℂ → ℂ) (γBar : ℝ → ℂ) (a b : ℝ) : arcAntiChiralEnergy M T2Bar Θ0 γBar a b =
      ((M / 2 * Real.sin (Real.pi / (2 * α)) : ℝ) : ℂ) *
        classicalIMBar α 1 T2Bar Θ0 γBar a b :=
  arcAntiChiralEnergy_eq_classicalIMBar_one (sin_pi_div_two_mul_ne_zero hα) T2Bar Θ0 γBar a b

/-- Boosted 1-soliton on `Metric.ball 0 (1 / 8)` with `conj (T₂ 0) ≠ \bar T₂ 0`. -/
theorem exists_shGSolution_stressT2_conj_ne_stressT2Bar :
    ∃ (ηHat : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ (0 : ℂ) ∈ U ∧
      ContDiffOn ℝ 3 ηHat U ∧ IsShGSolution ηHat U ∧
      conj (stressT2 ηHat 0) ≠ stressT2Bar ηHat 0 := by
  set U : Set ℂ := Metric.ball (0 : ℂ) (1 / 8)
  set u : ℂ → ℂ := fun w ↦ (1 / 4 : ℂ) * Complex.exp (4 * w + conj w)
  set ηHat : ℂ → ℂ := fun w ↦ Complex.log ((1 + u w) / (1 - u w))
  have hu_norm : ∀ w ∈ U, ‖u w‖ < 3 / 4 := fun w hw ↦ by
    have hw8 : ‖w‖ < 1 / 8 := by simpa [U, Metric.mem_ball, dist_zero_right] using hw
    have hre : (4 * w + conj w).re < 1 := (Complex.re_le_norm _).trans_lt (by
      have h5 := norm_add_le (4 * w) (conj w)
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_conj] at h5; linarith)
    rw [norm_mul, Complex.norm_exp]; simp only [norm_div, norm_one, Complex.norm_ofNat]
    linarith [(Real.exp_lt_exp.mpr hre).trans Real.exp_one_lt_three]
  have hu_prop : ∀ w ∈ U, 1 + u w ≠ 0 ∧ 1 - u w ≠ 0 ∧ 1 - u w ^ 2 ≠ 0 ∧
      (1 + u w) / (1 - u w) ∈ Complex.slitPlane := fun w hw ↦ by
    have h1p : 1 + u w ≠ 0 := fun h ↦ absurd (hu_norm w hw)
      (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]; norm_num)
    have h1m : 1 - u w ≠ 0 := fun h ↦ absurd (hu_norm w hw)
      (by rw [(sub_eq_zero.mp h).symm, norm_one]; norm_num)
    have hre : 0 < ((1 + u w) / (1 - u w)).re := by
      rw [Complex.div_re, ← add_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1m)
      have hns : (u w).re * (u w).re + (u w).im * (u w).im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [hu_norm w hw, norm_nonneg (u w)]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
        Complex.one_im, zero_add, zero_sub]; linarith
    refine ⟨h1p, h1m, ?_, Complex.mem_slitPlane_iff.mpr (Or.inl hre)⟩
    rw [show 1 - u w ^ 2 = (1 - u w) * (1 + u w) by ring]; exact mul_ne_zero h1m h1p
  have hu_cd : ContDiff ℝ 3 u := (contDiff_const (c := (1 / 4 : ℂ))).mul
    ((((Complex.contDiff_exp : ContDiff ℂ 3 Complex.exp)).restrict_scalars ℝ).comp
      ((((contDiff_const (c := (4 : ℂ))).mul
        (contDiff_id : ContDiff ℂ 3 id)).restrict_scalars ℝ).add conjCLE.contDiff))
  have hu_diffR : ∀ w, DifferentiableAt ℝ u w := fun w ↦ hu_cd.differentiable (by norm_num) w
  have hη_cd : ContDiffOn ℝ 3 ηHat U := fun w hw ↦ by
    obtain ⟨_, h1m, _, hslit⟩ := hu_prop w hw
    have hL : ContDiffAt ℂ 3 (fun ζ : ℂ ↦ Complex.log ((1 + ζ) / (1 - ζ))) (u w) :=
      (Complex.contDiffAt_log hslit).comp (u w) (((contDiffAt_const (c := (1 : ℂ))).add
        contDiffAt_id).div ((contDiffAt_const (c := (1 : ℂ))).sub contDiffAt_id) h1m)
    exact ((hL.restrict_scalars ℝ).comp w hu_cd.contDiffAt).contDiffWithinAt
  have hdu : ∀ w, delZ u w = 4 * u w ∧ delZBar u w = u w := fun w ↦ by
    have hid : DifferentiableAt ℂ id w := differentiableAt_id
    have h4C : DifferentiableAt ℂ (fun v : ℂ ↦ 4 * v) w := hid.const_mul 4
    have h4 := h4C.restrictScalars ℝ
    have hcj : DifferentiableAt ℝ (fun v : ℂ ↦ conj v) w := conjCLE.differentiableAt
    have harg : DifferentiableAt ℝ (fun v : ℂ ↦ 4 * v + conj v) w := h4.add hcj
    have hd4 : delZ (fun v : ℂ ↦ 4 * v) w = 4 := by
      have h : HasDerivAt (fun v : ℂ ↦ 4 * v) 4 w := by simpa using (hasDerivAt_id' w).const_mul 4
      rw [delZ_of_differentiableAt_complex h.differentiableAt, h.deriv]
    have hcz : delZ (fun v : ℂ ↦ conj v) w = 0 := by simpa using delZ_conj_holomorphic hid
    have hcb : delZBar (fun v : ℂ ↦ conj v) w = 1 := by simpa using delZBar_conj_holomorphic hid
    exact ⟨by
        change delZ (fun v ↦ (1 / 4 : ℂ) * Complex.exp (4 * v + conj v)) w = 4 * u w
        rw [delZ_const_mul, delZ_cexp harg, delZ_add h4 hcj, hd4, hcz,
          add_zero]; simp only [u]; ring,
      by
        change delZBar (fun v ↦ (1 / 4 : ℂ) * Complex.exp (4 * v + conj v)) w = u w
        rw [delZBar_const_mul, delZBar_cexp harg, delZBar_add h4 hcj,
          delZBar_of_differentiableAt_complex h4C, zero_add, hcb]; simp only [u]; ring⟩
  set R : ℂ → ℂ := fun ζ ↦ 2 * ζ / (1 - ζ ^ 2)
  have hfirst : ∀ w ∈ U, delZ ηHat w = 4 * R (u w) ∧ delZBar ηHat w = R (u w) := fun w hw ↦ by
    obtain ⟨h1p, h1m, h1sq, hslit⟩ := hu_prop w hw
    have hq : HasDerivAt (fun ζ ↦ (1 + ζ) / (1 - ζ)) (2 / (1 - u w) ^ 2) (u w) := by
      convert ((hasDerivAt_id' (u w)).const_add (1 : ℂ)).div
        (by simpa using (hasDerivAt_id' (u w)).const_sub (1 : ℂ)) h1m using 1
      field_simp [h1m]; ring
    have hL : HasDerivAt (fun ζ ↦ Complex.log ((1 + ζ) / (1 - ζ))) (2 / (1 - u w ^ 2)) (u w) := by
      convert hq.clog hslit using 1; field_simp [h1p, h1m, h1sq]; ring
    obtain ⟨hdz, hdzb⟩ := hdu w
    obtain ⟨h1, h2⟩ := wirtinger_comp_complex_outer hL.differentiableAt (hu_diffR w)
    refine ⟨?_, ?_⟩
    · change delZ (fun v ↦ (fun ζ ↦ Complex.log ((1 + ζ) / (1 - ζ))) (u v)) w = _
      rw [h1, hL.deriv, hdz]; simp only [R]; ring
    · change delZBar (fun v ↦ (fun ζ ↦ Complex.log ((1 + ζ) / (1 - ζ))) (u v)) w = _
      rw [h2, hL.deriv, hdzb]; simp only [R]; ring
  have hsec : ∀ w ∈ U,
      delZ (fun v ↦ delZBar ηHat v) w = 8 * u w * (1 + u w ^ 2) / (1 - u w ^ 2) ^ 2 ∧
      delZ (fun v ↦ delZ ηHat v) w = 16 * u w * (2 * (1 + u w ^ 2) / (1 - u w ^ 2) ^ 2) ∧
      delZBar (fun v ↦ delZBar ηHat v) w = u w * (2 * (1 + u w ^ 2) / (1 - u w ^ 2) ^ 2) :=
    fun w hw ↦ by
      obtain ⟨_, _, hsq, _⟩ := hu_prop w hw; obtain ⟨hdz, hdzb⟩ := hdu w
      have hnum : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (u w) := by
        simpa using (hasDerivAt_id' (u w)).const_mul (2 : ℂ)
      have hden : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * u w)) (u w) := by
        simpa using ((hasDerivAt_id' (u w)).pow 2).const_sub (1 : ℂ)
      have hR : HasDerivAt R (2 * (1 + u w ^ 2) / (1 - u w ^ 2) ^ 2) (u w) := by
        convert hnum.div hden hsq using 1; field_simp [hsq]; ring
      obtain ⟨hdz_R, hdzb_R⟩ := wirtinger_comp_complex_outer hR.differentiableAt (hu_diffR w)
      have hnb : ∀ᶠ v in 𝓝 w, v ∈ U := Metric.isOpen_ball.mem_nhds hw
      exact ⟨by rw [delZ_congr_nhds (hnb.mono fun v hv ↦ (hfirst v hv).2),
          hdz_R, hR.deriv, hdz]; ring,
        by rw [delZ_congr_nhds (hnb.mono fun v hv ↦ (hfirst v hv).1),
          delZ_const_mul, hdz_R, hR.deriv, hdz]; ring,
        by rw [delZBar_congr_nhds (hnb.mono fun v hv ↦ (hfirst v hv).2),
          hdzb_R, hR.deriv, hdzb]; ring⟩
  have hsol : IsShGSolution ηHat U := (isShGSolution_iff ηHat U).mpr fun w hw ↦ by
    obtain ⟨h1p, h1m, _, hslit⟩ := hu_prop w hw
    have hexp2 : Complex.exp (2 * ηHat w) = ((1 + u w) / (1 - u w)) ^ 2 := by
      rw [show 2 * ηHat w = ((2 : ℕ) : ℂ) * ηHat w by norm_num, Complex.exp_nat_mul,
        Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
    rw [shGEoMResidual_apply, (hsec w hw).1, hexp2,
      show -2 * ηHat w = -(2 * ηHat w) by ring, Complex.exp_neg, hexp2, ← inv_pow, inv_div]
    field_simp [h1p, h1m]; ring
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have hu0 : u 0 = 1 / 4 := by simp [u]
  refine ⟨ηHat, U, Metric.isOpen_ball, h0U, hη_cd, hsol, ?_⟩
  rw [show stressT2 ηHat 0 = -64 / 25 by
      rw [stressT2_apply, schwarzianPot_def, (hfirst 0 h0U).1, (hsec 0 h0U).2.1, hu0]
      simp [R]; norm_num,
    show stressT2Bar ηHat 0 = -4 / 25 by
      rw [stressT2Bar_apply, schwarzianPotBar_def, (hfirst 0 h0U).2, (hsec 0 h0U).2.2, hu0]
      simp [R]; norm_num]
  simp only [map_neg, map_div₀, map_ofNat]; norm_num

end OpenContours

end Papers.arxiv_2212_13957
