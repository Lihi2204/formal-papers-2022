module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v1), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_02017.AlgebraAndPDM
public import Papers.arxiv_2205_02017.Defs
public import Papers.arxiv_2205_02017.DiracLFV
public import Papers.arxiv_2205_02017.PotentialFamilies
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Ring

/-! # Bounded-Domain and Linear Local Fermi Velocity Models

Formalization of the position-dependent mass (PDM) and local Fermi velocity (LFV) models on
the bounded domain (`|x| < 1`, Model 4.2(a)) and the linear point canonical transformation
(`u(x) = x`, Model 4.2(b), `modelB_pct_hasDerivAt`), together with Riccati characterizations,
Dirac-to-$\mathrm{so}(2, 1)$ correspondences, ladder wavefunction verifications, source
discrepancy counterexamples and sharp repairs, qualitative Figure 1 potential-profile theorems,
and mass-singularity limits at `x = ±1` (`modelAMass_denom_eq_zero_iff`) under standard Lean
axioms (`main-bis.tex:286-333,380-392,415`, `arXiv:2205.02017v1`).
-/

public section

namespace Papers.arxiv_2205_02017

noncomputable section

open Filter Set
open scoped Topology

private theorem soInvSqrtSchrodingerOp_ofReal {M V f f1 g : ℝ → ℝ} {f2 : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf1 : ∀ y ∈ U, HasDerivAt f (f1 y) y)
    (hg : ∀ y ∈ U, (√(M y))⁻¹ * f1 y = g y) {x : ℝ} (hx : x ∈ U) (hg2 : HasDerivAt g f2 x) :
    soInvSqrtSchrodingerOp M V (fun t ↦ (f t : ℂ)) x =
      ((-(√(M x))⁻¹ * f2 + V x * f x : ℝ) : ℂ) := by
  have hev : (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv (fun s ↦ (f s : ℂ)) t) =ᶠ[𝓝 x]
      fun t ↦ (g t : ℂ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [(hf1 y hy).ofReal_comp.deriv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hg y hy]
  rw [soInvSqrtSchrodingerOp_apply, hev.deriv_eq, hg2.ofReal_comp.deriv]; push_cast; ring
private theorem soInvSqrtSchrodingerOp_const_mul (M V : ℝ → ℝ) (c : ℂ) (χ : ℝ → ℂ) (x : ℝ) :
    soInvSqrtSchrodingerOp M V (fun t ↦ c * χ t) x = c * soInvSqrtSchrodingerOp M V χ x := by
  have h1 : deriv (fun t ↦ c * χ t) = fun t ↦ c * deriv χ t :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : (fun t ↦ (√(M t) : ℂ)⁻¹ * (c * deriv χ t)) =
      fun t ↦ c * ((√(M t) : ℂ)⁻¹ * deriv χ t) := funext fun _ ↦ mul_left_comm _ _ _
  rw [soInvSqrtSchrodingerOp_apply, soInvSqrtSchrodingerOp_apply, h1, h2, deriv_const_mul_field c]
  ring
private theorem sqrt_vf_mul_mass_rpow_quarter_eq {vf M : ℝ → ℝ} {t : ℝ}
    (hvf : 0 < vf t) (hM : M t = (vf t ^ 2)⁻¹) : √(vf t) * M t ^ (1 / 4 : ℝ) = 1 := by
  rw [mass_rpow_quarter_eq_lfv hvf hM, Real.sqrt_eq_rpow, ← Real.rpow_add hvf, add_neg_cancel,
    Real.rpow_zero]
private theorem dirac_threshold_hzm {U : Set ℝ} (hU : IsOpen U) {vf M W : ℝ → ℝ} {χ : ℝ → ℂ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹)
    (hχd : ∀ y ∈ U, HasDerivAt χ ((W y / vf y : ℂ) * χ y) y) {y : ℝ} (hy : y ∈ U) :
    -Complex.I * (√(vf y) : ℂ) *
        deriv (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) y +
      Complex.I * (W y : ℂ) * (((M y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ y) = 0 := by
  have hev : (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) =ᶠ[𝓝 y] χ := by
    filter_upwards [hU.mem_nhds hy] with t ht
    rw [← mul_assoc, ← Complex.ofReal_mul, sqrt_vf_mul_mass_rpow_quarter_eq (hvf_pos t ht)
      (hM t ht), Complex.ofReal_one, one_mul]
  have hvf := hvf_pos y hy
  have hsne_c : (√(vf y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvf).ne'
  have hpow : M y ^ (1 / 4 : ℝ) = (√(vf y))⁻¹ := by
    rw [mass_rpow_quarter_eq_lfv hvf (hM y hy), Real.rpow_neg hvf.le, ← Real.sqrt_eq_rpow]
  have hsq_c : (√(vf y) : ℂ) ^ 2 = (vf y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hvf.le]
  rw [hev.deriv_eq, (hχd y hy).deriv, hpow]; push_cast; rw [← hsq_c]; field_simp [hsne_c]; ring

/-! ### Model 4.2(a): Bounded-domain (`|x| < 1`) LFV and PDM system -/

/-- Open unit interval `(-1, 1)` on which the bounded-domain LFV model is defined. -/
def domainUnitIoo : Set ℝ := Set.Ioo (-1) 1
/-- Definitional equation for `domainUnitIoo`. -/
theorem domainUnitIoo_def : domainUnitIoo = Set.Ioo (-1) 1 := by rfl
/-- Membership characterization for `domainUnitIoo`. -/
@[simp] theorem mem_domainUnitIoo (x : ℝ) : x ∈ domainUnitIoo ↔ -1 < x ∧ x < 1 := Iff.rfl
/-- `domainUnitIoo` is an open subset of `ℝ`. -/
theorem isOpen_domainUnitIoo : IsOpen domainUnitIoo := isOpen_Ioo
/-- Auxiliary mass function `M(x) = (1 - x^2)^{-2}` for the bounded-domain model. -/
def modelAMass (x : ℝ) : ℝ := ((1 - x ^ 2) ^ 2)⁻¹
/-- Unapplied definitional equation for `modelAMass`. -/
theorem modelAMass_def : modelAMass = fun (x : ℝ) ↦ ((1 - x ^ 2) ^ 2)⁻¹ := by rfl
/-- Applied definitional equation for `modelAMass`. -/
@[simp] theorem modelAMass_apply (x : ℝ) : modelAMass x = ((1 - x ^ 2) ^ 2)⁻¹ := by rfl
/-- Local Fermi velocity `v_f(x) = 1 - x^2` for the bounded-domain model. -/
def modelAVf (x : ℝ) : ℝ := 1 - x ^ 2
/-- Unapplied definitional equation for `modelAVf`. -/
theorem modelAVf_def : modelAVf = fun (x : ℝ) ↦ 1 - x ^ 2 := by rfl
/-- Applied definitional equation for `modelAVf`. -/
@[simp] theorem modelAVf_apply (x : ℝ) : modelAVf x = 1 - x ^ 2 := by rfl
/-- Pseudoscalar potential `W(x) = b √(1 - x^2)` for the bounded-domain model. -/
def modelAPotW (b x : ℝ) : ℝ := b * √(1 - x ^ 2)
/-- Unapplied definitional equation for `modelAPotW`. -/
theorem modelAPotW_def : modelAPotW = fun (b x : ℝ) ↦ b * √(1 - x ^ 2) := by rfl
/-- Applied definitional equation for `modelAPotW`. -/
@[simp] theorem modelAPotW_apply (b x : ℝ) : modelAPotW b x = b * √(1 - x ^ 2) := by rfl
/-- $\mathrm{so}(2, 1)$ partner potential `V_s` for the bounded-domain model. -/
def modelAVs (b k x : ℝ) : ℝ :=
  (1 / 4 - k ^ 2 + b ^ 2) * (1 - x ^ 2) - 2 * k * b * x * √(1 - x ^ 2)
/-- Unapplied definitional equation for `modelAVs`. -/
theorem modelAVs_def : modelAVs = fun (b k x : ℝ) ↦
    (1 / 4 - k ^ 2 + b ^ 2) * (1 - x ^ 2) - 2 * k * b * x * √(1 - x ^ 2) := by rfl
/-- Applied definitional equation for `modelAVs`. -/
@[simp] theorem modelAVs_apply (b k x : ℝ) : modelAVs b k x =
    (1 / 4 - k ^ 2 + b ^ 2) * (1 - x ^ 2) - 2 * k * b * x * √(1 - x ^ 2) := by rfl
/-- Ground-state wavefunction `χ₀(x) = exp(b arcsin x)` for the bounded-domain model. -/
def modelAChi0 (b x : ℝ) : ℂ := (Real.exp (b * Real.arcsin x) : ℂ)
/-- Unapplied definitional equation for `modelAChi0`. -/
theorem modelAChi0_def : modelAChi0 = fun b x ↦ (Real.exp (b * Real.arcsin x) : ℂ) := by rfl
/-- Applied definitional equation for `modelAChi0`. -/
@[simp] theorem modelAChi0_apply (b x : ℝ) :
    modelAChi0 b x = (Real.exp (b * Real.arcsin x) : ℂ) := by rfl
/-- Printed first excited wavefunction for the bounded-domain model, carrying a spurious
factor `(√(1 - x^2))⁻¹` and sign discrepancy from the paper's unadjusted ladder formula. -/
def modelAChi1Paper (b x : ℝ) : ℂ :=
  (((b * √(1 - x ^ 2) + x / 2) * (√(1 - x ^ 2))⁻¹ * Real.exp (b * Real.arcsin x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `modelAChi1Paper`. -/
theorem modelAChi1Paper_def : modelAChi1Paper = fun (b x : ℝ) ↦
    (((b * √(1 - x ^ 2) + x / 2) * (√(1 - x ^ 2))⁻¹ *
      Real.exp (b * Real.arcsin x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `modelAChi1Paper`. -/
@[simp] theorem modelAChi1Paper_apply (b x : ℝ) : modelAChi1Paper b x =
    (((b * √(1 - x ^ 2) + x / 2) * (√(1 - x ^ 2))⁻¹ *
      Real.exp (b * Real.arcsin x) : ℝ) : ℂ) := by rfl
/-- Repaired first excited wavefunction for the bounded-domain model. -/
def modelAChi1Repaired (b x : ℝ) : ℂ :=
  (((b * √(1 - x ^ 2) - x / 2) * Real.exp (b * Real.arcsin x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `modelAChi1Repaired`. -/
theorem modelAChi1Repaired_def : modelAChi1Repaired = fun (b x : ℝ) ↦
    (((b * √(1 - x ^ 2) - x / 2) * Real.exp (b * Real.arcsin x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `modelAChi1Repaired`. -/
@[simp] theorem modelAChi1Repaired_apply (b x : ℝ) : modelAChi1Repaired b x =
    (((b * √(1 - x ^ 2) - x / 2) * Real.exp (b * Real.arcsin x) : ℝ) : ℂ) := by rfl

/-- Positivity of `modelAVf` on `domainUnitIoo`. -/
theorem modelAVf_pos {x : ℝ} (hx : x ∈ domainUnitIoo) : 0 < modelAVf x := by
  rw [mem_domainUnitIoo] at hx; rw [modelAVf_apply]; nlinarith [hx.1, hx.2]
/-- Positivity of `modelAMass` on `domainUnitIoo`. -/
theorem modelAMass_pos {x : ℝ} (hx : x ∈ domainUnitIoo) : 0 < modelAMass x := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  rw [modelAMass_apply]; positivity
/-- `modelAMass` is an even function. -/
theorem modelAMass_even (x : ℝ) : modelAMass (-x) = modelAMass x := by
  simp only [modelAMass_apply, neg_sq]
/-- Characterization of the denominator zeros of `modelAMass` at `x = ±1`. -/
theorem modelAMass_denom_eq_zero_iff (x : ℝ) : (1 - x ^ 2) ^ 2 = 0 ↔ x = 1 ∨ x = -1 := by
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm, sq_eq_one_iff]
/-- `modelAMass` blows up to `+∞` as `x → 1` (`x ≠ 1`). -/
theorem modelAMass_tendsto_atTop_one : Filter.Tendsto modelAMass (𝓝[≠] 1) Filter.atTop := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 0 < (1 - x ^ 2) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with x hx hne
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (by linarith [hx.1]))
  rw [modelAMass_def]
  exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
/-- `modelAMass` blows up to `+∞` as `x → -1` (`x ≠ -1`). -/
theorem modelAMass_tendsto_atTop_neg_one : Filter.Tendsto modelAMass (𝓝[≠] (-1)) Filter.atTop := by
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -x) (𝓝[≠] (-1)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx h
    exact hx (Set.mem_singleton_iff.mpr (by linarith [Set.mem_singleton_iff.mp h]))
  simpa only [Function.comp_def, modelAMass_even] using modelAMass_tendsto_atTop_one.comp hneg
/-- Algebraic relation `v_f(x)^2 = M(x)⁻¹` for the bounded-domain model. -/
theorem modelAVf_sq_eq_inv_modelAMass (x : ℝ) : modelAVf x ^ 2 = (modelAMass x)⁻¹ := by
  rw [modelAVf_apply, modelAMass_apply, inv_inv]
/-- Algebraic relation `M(x) = (v_f(x)^2)⁻¹` for the bounded-domain model. -/
theorem modelAMass_eq_inv_sq_modelAVf (x : ℝ) : modelAMass x = (modelAVf x ^ 2)⁻¹ := by
  rw [modelAMass_apply, modelAVf_apply]
/-- Simplified square root `√(modelAMass x) = (1 - x^2)⁻¹` on `domainUnitIoo`. -/
theorem sqrt_modelAMass_eq {x : ℝ} (hx : x ∈ domainUnitIoo) : √(modelAMass x) = (1 - x ^ 2)⁻¹ := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  rw [modelAMass_apply, Real.sqrt_inv, Real.sqrt_sq hvf.le]
private theorem hasDerivAt_one_sub_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
  simpa using (hasDerivAt_pow 2 x).const_sub 1
private theorem hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  convert (hasDerivAt_one_sub_sq x).sqrt hvf.ne' using 1; field_simp [(Real.sqrt_pos.mpr hvf).ne']
private theorem hasDerivAt_b_arcsin (b : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (fun t : ℝ ↦ b * Real.arcsin t) (b / √(1 - x ^ 2)) x := by
  rw [mem_domainUnitIoo] at hx
  convert (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul b using 1; ring
private theorem hasDerivAt_inv_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (fun t : ℝ ↦ (√(1 - t ^ 2))⁻¹) (x / (√(1 - x ^ 2) * (1 - x ^ 2))) x := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  have hsne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hvf).ne'
  have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hvf.le
  convert (hasDerivAt_sqrt_one_sub_sq hx).fun_inv hsne using 1
  generalize √(1 - x ^ 2) = s at hsne hsq ⊢; field_simp [hsne]; rw [hsq]
/-- Derivative of the bounded-domain point canonical transformation `u(x) = artanh x + c`. -/
theorem hasDerivAt_artanh_add_const (c : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (fun t ↦ Real.artanh t + c) (√(modelAMass x)) x := by
  rw [sqrt_modelAMass_eq hx]; exact (Real.hasDerivAt_artanh hx).add_const c
/-- Family I `F` function evaluated at `u(x) = artanh x + c` simplifies to `x` on
`domainUnitIoo`. -/
theorem familyIF_artanh_add_const (c : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    familyIF (fun t ↦ Real.artanh t + c) c x = x := by
  rw [familyIF_apply, add_sub_cancel_right]; exact Real.tanh_artanh hx
/-- Family I `G` function evaluated at `u(x) = artanh x + c` simplifies to `b √(1 - x^2)` on
`domainUnitIoo`. -/
theorem familyIG_artanh_add_const (b c : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    familyIG (fun t ↦ Real.artanh t + c) b c x = b * √(1 - x ^ 2) := by
  rw [familyIG_apply, add_sub_cancel_right, Real.cosh_artanh hx, one_div, inv_inv]
/-- `(modelAMass, x, b √(1 - x^2))` solves the coupled $\mathrm{so}(2, 1)$ ODE system on
`domainUnitIoo`. -/
theorem isSo21CoupledODE_modelA (b : ℝ) :
    IsSo21CoupledODE modelAMass (fun x ↦ x) (fun x ↦ b * √(1 - x ^ 2)) domainUnitIoo := by
  have hI := isSo21CoupledODE_familyI (M := modelAMass) (u := Real.artanh)
    (fun _ hx ↦ modelAMass_pos hx)
    (fun x hx ↦ by simpa only [add_zero] using hasDerivAt_artanh_add_const 0 hx) b 0
  have hF : ∀ x ∈ domainUnitIoo, familyIF Real.artanh 0 x = x := fun x hx ↦ by
    simpa only [add_zero] using familyIF_artanh_add_const 0 hx
  have hG : ∀ x ∈ domainUnitIoo, familyIG Real.artanh b 0 x = b * √(1 - x ^ 2) := fun x hx ↦ by
    simpa only [add_zero] using familyIG_artanh_add_const b 0 hx
  refine ⟨fun _ hx ↦ modelAMass_pos hx, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [hF x hx] using (hI.hasDerivAt_F x hx).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_domainUnitIoo.mem_nhds hx) fun t ht ↦ (hF t ht).symm)
  · simpa only [hF x hx, hG x hx] using (hI.hasDerivAt_G x hx).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_domainUnitIoo.mem_nhds hx) fun t ht ↦ (hG t ht).symm)
/-- Value of the first integral `so21Invariant` for the bounded-domain model. -/
theorem so21Invariant_modelA {b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    so21Invariant (fun t ↦ t) (fun t ↦ b * √(1 - t ^ 2)) x = -(1 / b ^ 2) := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  rw [so21Invariant_apply, mul_pow, Real.sq_sqrt hvf.le]; field_simp [hb, hvf.ne']; ring
/-- Closed form of `soPotential` for the bounded-domain model on `domainUnitIoo`. -/
theorem soPotential_modelA (b k : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    soPotential modelAMass (fun t ↦ t) (fun t ↦ b * √(1 - t ^ 2)) k x = modelAVs b k x := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  rw [soPotential_eq_of_isSo21CoupledODE (isSo21CoupledODE_modelA b) k hx,
    modelAVs_apply, mul_pow, Real.sq_sqrt hvf.le]; ring
/-- Derivative of `modelAPotW b` on `domainUnitIoo`. -/
theorem hasDerivAt_modelAPotW (b : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (modelAPotW b) (-b * x / √(1 - x ^ 2)) x := by
  rw [modelAPotW_def]; convert (hasDerivAt_sqrt_one_sub_sq hx).const_mul b using 1; ring
private theorem modelAPotW_riccati_diff (b k : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    modelAPotW b x ^ 2 + modelAVf x * deriv (modelAPotW b) x - modelAVs b k x =
      (k ^ 2 - 1 / 4) * (1 - x ^ 2) + (2 * k - 1) * b * x * √(1 - x ^ 2) := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  have hsne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hvf).ne'
  have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hvf.le
  rw [modelAPotW_apply, modelAVf_apply, modelAVs_apply, (hasDerivAt_modelAPotW b hx).deriv]
  generalize √(1 - x ^ 2) = s at hsne hsq ⊢
  field_simp [hsne]; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq]; ring
/-- At `k = 1 / 2`, `modelAPotW b` solves the Riccati equation for `modelAVs b (1 / 2)` on
`domainUnitIoo`. -/
theorem modelAPotW_riccati_half (b : ℝ) :
    riccatiPotentialEq modelAVf (modelAPotW b) (modelAVs b (1 / 2)) domainUnitIoo := by
  rw [riccatiPotentialEq_iff]; intro x hx
  have hd := modelAPotW_riccati_diff b (1 / 2) hx; ring_nf at hd; exact sub_eq_zero.mp hd
/-- For `b ≠ 0`, `modelAPotW b` satisfies the Riccati equation with `modelAVs b k` on
`domainUnitIoo` if and only if `k = 1 / 2`. -/
theorem modelAPotW_riccati_iff {b : ℝ} (hb : b ≠ 0) (k : ℝ) :
    riccatiPotentialEq modelAVf (modelAPotW b) (modelAVs b k) domainUnitIoo ↔ k = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ hk ▸ modelAPotW_riccati_half b⟩
  rw [riccatiPotentialEq_iff] at h
  have h0 : (0 : ℝ) ∈ domainUnitIoo := by rw [mem_domainUnitIoo]; norm_num
  have hh : (1 / 2 : ℝ) ∈ domainUnitIoo := by rw [mem_domainUnitIoo]; norm_num
  have hd0 := modelAPotW_riccati_diff b k h0; have hdh := modelAPotW_riccati_diff b k hh
  rw [h 0 h0, sub_self] at hd0; rw [h (1 / 2) hh, sub_self] at hdh
  have hk_sq : k ^ 2 - 1 / 4 = 0 := by norm_num at hd0; linarith
  have hmul : (2 * k - 1) * (b * (1 / 2) * √(1 - (1 / 2 : ℝ) ^ 2)) = 0 := by
    rw [hk_sq] at hdh; linarith
  have hne : b * (1 / 2) * √(1 - (1 / 2 : ℝ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)).ne'
  linarith [(mul_eq_zero.mp hmul).resolve_right hne]
private theorem contDiffOn_modelAVf : ContDiffOn ℝ 2 modelAVf domainUnitIoo := by
  rw [modelAVf_def]; exact contDiffOn_const.sub (contDiffOn_id.pow 2)
private theorem contDiffOn_modelAPotW (b : ℝ) : ContDiffOn ℝ 1 (modelAPotW b) domainUnitIoo := by
  rw [modelAPotW_def]; refine contDiffOn_const.mul fun x hx ↦ ?_
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  exact (Real.contDiffAt_sqrt hvf.ne').comp_contDiffWithinAt x
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).contDiffWithinAt)
private theorem contDiffOn_modelAChi0 (b : ℝ) : ContDiffOn ℝ 2 (modelAChi0 b) domainUnitIoo := by
  rw [modelAChi0_def]
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn ?_)
  refine contDiffOn_const.mul fun x hx ↦ ?_
  rw [mem_domainUnitIoo] at hx; exact (Real.contDiffAt_arcsin hx.1.ne' hx.2.ne).contDiffWithinAt
/-- Dirac-to-$\mathrm{so}(2, 1)$ correspondence for the bounded-domain LFV model via
`dirac_to_so21_correspondence`. -/
theorem modelA_dirac_to_so21 {E A k b : ℝ} (hEA : E + A ≠ 0)
    (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) {χ : ℝ → ℂ}
    (hχ : ContDiffOn ℝ 2 χ domainUnitIoo) :
    let m : ℝ → ℝ := fun x ↦ A / (1 - x ^ 2) ^ 2
    let ψp : ℝ → ℂ := fun t ↦ ((modelAMass t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t
    (∃ ψm : ℝ → ℂ, ContDiffOn ℝ 1 ψm domainUnitIoo ∧
        ∀ y ∈ domainUnitIoo,
          diracHamPDM modelAVf m (modelAPotW b) (fun t ↦ ![ψp t, ψm t]) y =
            (E : ℂ) • ![ψp y, ψm y]) ↔
      ∀ y ∈ domainUnitIoo,
        soInvSqrtSchrodingerOp modelAMass (modelAVs b (1 / 2)) χ y = (soEnergy k : ℂ) * χ y := by
  intro m ψp
  have hRic : riccatiPotentialEq modelAVf (modelAPotW b)
      (soPotential modelAMass (fun t ↦ t) (fun t ↦ b * √(1 - t ^ 2)) (1 / 2)) domainUnitIoo :=
    (riccatiPotentialEq_iff _ _ _ _).mpr fun x hx ↦ by
      rw [soPotential_modelA b (1 / 2) hx]
      exact (riccatiPotentialEq_iff _ _ _ _).mp (modelAPotW_riccati_half b) x hx
  have hA : ∀ y ∈ domainUnitIoo, m y * modelAVf y ^ 2 = A := fun y hy ↦
    div_mul_cancel₀ A (pow_ne_zero 2 (modelAVf_pos hy).ne')
  refine (dirac_to_so21_correspondence isOpen_domainUnitIoo (fun _ hy ↦ modelAVf_pos hy)
    contDiffOn_modelAVf (contDiffOn_modelAPotW b) (fun y _ ↦ modelAMass_eq_inv_sq_modelAVf y)
    hA hEA hE hRic hχ).trans ?_
  simp only [soInvSqrtSchrodingerOp_apply]
  exact ⟨fun h y hy ↦ by rw [← soPotential_modelA b (1 / 2) hy]; exact h y hy,
    fun h y hy ↦ by rw [soPotential_modelA b (1 / 2) hy]; exact h y hy⟩
/-- `modelAChi0` agrees with `ladderGroundState` at `k = 1 / 2` and `Φ(x) = b * arcsin x`. -/
theorem modelAChi0_eq_ladderGroundState (b x : ℝ) :
    modelAChi0 b x =
      ladderGroundState (fun t ↦ b * √(1 - t ^ 2)) (fun t ↦ b * Real.arcsin t) (1 / 2) x := by
  rw [modelAChi0_apply, ladderGroundState_apply, sub_self, Real.rpow_zero, one_mul]
/-- `modelAChi1Repaired` agrees with `ladderFirstExcitedRepaired` at `k = 1 / 2`. -/
theorem modelAChi1Repaired_eq_ladderFirstExcitedRepaired (b x : ℝ) :
    modelAChi1Repaired b x =
      ladderFirstExcitedRepaired (fun t ↦ t) (fun t ↦ b * √(1 - t ^ 2))
        (fun t ↦ b * Real.arcsin t) (1 / 2) x := by
  rw [modelAChi1Repaired_apply, ladderFirstExcitedRepaired_apply, sub_self, Real.rpow_zero,
    mul_one]; congr 1; ring
private theorem hasDerivAt_modelAChi0 (b : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    HasDerivAt (modelAChi0 b) ((modelAPotW b x / modelAVf x : ℂ) * modelAChi0 b x) x := by
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  have hsne : (√(1 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvf).ne'
  have hexp : HasDerivAt (fun t ↦ Real.exp (b * Real.arcsin t))
      (b / √(1 - x ^ 2) * Real.exp (b * Real.arcsin x)) x := by
    simpa only [mul_comm] using (hasDerivAt_b_arcsin b hx).exp
  rw [modelAChi0_def]
  have h0 : HasDerivAt (fun t ↦ (Real.exp (b * Real.arcsin t) : ℂ))
      ((b / √(1 - x ^ 2) : ℂ) * (Real.exp (b * Real.arcsin x) : ℂ)) x := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div] using hexp.ofReal_comp
  convert h0 using 2; have hvf_c : (1 - (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hvf.ne'
  rw [modelAPotW_apply, modelAVf_apply]; push_cast; field_simp [hsne]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hvf.le]; push_cast; field_simp [hvf_c]
/-- Threshold zero-mode Dirac eigenspinor `![M^{1/4} χ₀, 0]` for the bounded-domain model at
energy `E = A` (`A > 0`). -/
theorem modelA_dirac_threshold_zero_mode {A : ℝ} (hA_pos : 0 < A) (b : ℝ) :
    let m : ℝ → ℝ := fun x ↦ A / (1 - x ^ 2) ^ 2
    let ψp : ℝ → ℂ := fun t ↦ ((modelAMass t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * modelAChi0 b t
    (∀ y ∈ domainUnitIoo,
      diracHamPDM modelAVf m (modelAPotW b) (fun t ↦ ![ψp t, 0]) y = (A : ℂ) • ![ψp y, 0]) ∧
      ∀ y ∈ domainUnitIoo,
        soInvSqrtSchrodingerOp modelAMass (modelAVs b (1 / 2)) (modelAChi0 b) y = 0 := by
  intro m ψp
  have hA : ∀ y ∈ domainUnitIoo, m y * modelAVf y ^ 2 = A := fun y hy ↦
    div_mul_cancel₀ A (pow_ne_zero 2 (modelAVf_pos hy).ne')
  exact dirac_threshold_zero_mode isOpen_domainUnitIoo hA_pos (fun _ hy ↦ modelAVf_pos hy)
    contDiffOn_modelAVf (contDiffOn_modelAPotW b) (fun y _ ↦ modelAMass_eq_inv_sq_modelAVf y)
    hA (modelAPotW_riccati_half b) (contDiffOn_modelAChi0 b) fun y hy ↦
      dirac_threshold_hzm isOpen_domainUnitIoo (fun _ hz ↦ modelAVf_pos hz)
        (fun z _ ↦ modelAMass_eq_inv_sq_modelAVf z) (fun z hz ↦ hasDerivAt_modelAChi0 b hz) hy
private theorem soInvSqrtSchrodingerOp_modelA_exp {V P P' Q : ℝ → ℝ} {Q' b x : ℝ}
    (hx : x ∈ domainUnitIoo) (hP : ∀ y ∈ domainUnitIoo, HasDerivAt P (P' y) y)
    (hQ_eq : ∀ y ∈ domainUnitIoo, (1 - y ^ 2) * (P' y + P y * (b / √(1 - y ^ 2))) = Q y)
    (hQ : HasDerivAt Q Q' x) :
    soInvSqrtSchrodingerOp modelAMass V
        (fun t ↦ ((P t * Real.exp (b * Real.arcsin t) : ℝ) : ℂ)) x =
      (((-(1 - x ^ 2) * (Q' + Q x * (b / √(1 - x ^ 2))) + V x * P x) *
        Real.exp (b * Real.arcsin x) : ℝ) : ℂ) := by
  have hf1 : ∀ y ∈ domainUnitIoo, HasDerivAt (fun t ↦ P t * Real.exp (b * Real.arcsin t))
      ((P' y + P y * (b / √(1 - y ^ 2))) * Real.exp (b * Real.arcsin y)) y := fun y hy ↦ by
    convert (hP y hy).fun_mul (hasDerivAt_b_arcsin b hy).exp using 1; ring
  have hg : ∀ y ∈ domainUnitIoo, (√(modelAMass y))⁻¹ *
      ((P' y + P y * (b / √(1 - y ^ 2))) * Real.exp (b * Real.arcsin y)) =
      Q y * Real.exp (b * Real.arcsin y) := fun y hy ↦ by
    rw [sqrt_modelAMass_eq hy, inv_inv, ← mul_assoc, hQ_eq y hy]
  have hg2 : HasDerivAt (fun t ↦ Q t * Real.exp (b * Real.arcsin t))
      ((Q' + Q x * (b / √(1 - x ^ 2))) * Real.exp (b * Real.arcsin x)) x := by
    convert hQ.fun_mul (hasDerivAt_b_arcsin b hx).exp using 1; ring
  rw [soInvSqrtSchrodingerOp_ofReal isOpen_domainUnitIoo hf1 hg hx hg2,
    sqrt_modelAMass_eq hx, inv_inv]; congr 1; ring
/-- `modelAChi0 b` solves the zero-energy inverse-square-root PDM Schr\"odinger equation with
potential `modelAVs b (1 / 2)` on `domainUnitIoo` for all `b : ℝ`. -/
theorem modelAChi0_eigenfunction (b : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    soInvSqrtSchrodingerOp modelAMass (modelAVs b (1 / 2)) (modelAChi0 b) x = 0 :=
  (modelA_dirac_threshold_zero_mode zero_lt_one b).2 x hx
private theorem modelAChi1Paper_deriv_P (b : ℝ) {y : ℝ} (hy : y ∈ domainUnitIoo) :
    HasDerivAt (fun t ↦ (b * √(1 - t ^ 2) + t / 2) * (√(1 - t ^ 2))⁻¹)
      ((1 / 2) * (√(1 - y ^ 2) * (1 - y ^ 2))⁻¹) y := by
  have hy_vf : 0 < 1 - y ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hy
  have hys : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy_vf).ne'
  have hev : (fun t ↦ (b * √(1 - t ^ 2) + t / 2) * (√(1 - t ^ 2))⁻¹) =ᶠ[𝓝 y]
      fun t ↦ b + (t / 2) * (√(1 - t ^ 2))⁻¹ := by
    filter_upwards [isOpen_domainUnitIoo.mem_nhds hy] with t ht
    field_simp [(Real.sqrt_pos.mpr (by simpa only [modelAVf_apply] using modelAVf_pos ht)).ne']
  have hd := (((hasDerivAt_id' y).div_const 2).fun_mul
    (hasDerivAt_inv_sqrt_one_sub_sq hy)).const_add b
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  generalize √(1 - y ^ 2) = s at hys ⊢; field_simp [hys, hy_vf.ne']; ring
private theorem modelAChi1Paper_op_zero (b : ℝ) :
    soInvSqrtSchrodingerOp modelAMass (modelAVs b (3 / 2)) (modelAChi1Paper b) 0 =
      (-3 * b : ℂ) := by
  let P : ℝ → ℝ := fun t ↦ (b * √(1 - t ^ 2) + t / 2) * (√(1 - t ^ 2))⁻¹
  let Q : ℝ → ℝ := fun t ↦ (1 / 2) * (√(1 - t ^ 2))⁻¹ + b ^ 2 * √(1 - t ^ 2) + b * t / 2
  have hQ_eq : ∀ y ∈ domainUnitIoo,
      (1 - y ^ 2) * ((1 / 2) * (√(1 - y ^ 2) * (1 - y ^ 2))⁻¹ + P y * (b / √(1 - y ^ 2))) =
        Q y := fun y hy ↦ by
    have hy_vf : 0 < 1 - y ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hy
    have hys : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy_vf).ne'
    have hys2 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy_vf.le
    dsimp only [P, Q]; generalize √(1 - y ^ 2) = s at hys hys2 ⊢
    field_simp [hys, hy_vf.ne']; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hys2]; ring
  have h0_mem : (0 : ℝ) ∈ domainUnitIoo := by rw [mem_domainUnitIoo]; norm_num
  have hQ0 : HasDerivAt Q (b / 2) 0 := by
    have h3 : HasDerivAt (fun t : ℝ ↦ b * t / 2) (b / 2) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul b).div_const 2 using 1; ring
    convert (((hasDerivAt_inv_sqrt_one_sub_sq h0_mem).const_mul (1 / 2)).fun_add
      ((hasDerivAt_sqrt_one_sub_sq h0_mem).const_mul (b ^ 2))).fun_add h3 using 1; norm_num
  have hchi : modelAChi1Paper b = fun t ↦ ((P t * Real.exp (b * Real.arcsin t) : ℝ) : ℂ) := rfl
  rw [hchi, soInvSqrtSchrodingerOp_modelA_exp h0_mem (fun _ hy ↦ modelAChi1Paper_deriv_P b hy)
    hQ_eq hQ0, modelAVs_apply]; dsimp only [P, Q]; norm_num; ring
/-- Source discrepancy disproof for the printed formula `modelAChi1Paper`: for `b ≠ 0`,
`modelAChi1Paper b` fails the `s = 3 / 2` eigenvalue equation at `x = 0` with operator value
`-3 * b`, and no nonzero complex constant multiple solves it. -/
theorem modelAChi1Paper_not_eigenfunction {b : ℝ} (hb : b ≠ 0) :
    soInvSqrtSchrodingerOp modelAMass (modelAVs b (3 / 2)) (modelAChi1Paper b) 0 =
        (-3 * b : ℂ) ∧
      soInvSqrtSchrodingerOp modelAMass (modelAVs b (3 / 2)) (modelAChi1Paper b) 0 ≠
        (soEnergy (1 / 2) : ℂ) * modelAChi1Paper b 0 ∧
      ∀ c : ℂ, c ≠ 0 →
        soInvSqrtSchrodingerOp modelAMass (modelAVs b (3 / 2))
            (fun t ↦ c * modelAChi1Paper b t) 0 ≠
          (soEnergy (1 / 2) : ℂ) * (c * modelAChi1Paper b 0) := by
  have hval := modelAChi1Paper_op_zero b
  have hE0 : soEnergy (1 / 2) = 0 := by rw [soEnergy_apply]; norm_num
  have hne : (-3 * b : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hb)
  refine ⟨hval, ?_, fun c hc ↦ ?_⟩
  · rw [hval, hE0, Complex.ofReal_zero, zero_mul]; exact hne
  · rw [soInvSqrtSchrodingerOp_const_mul, hval, hE0, Complex.ofReal_zero, zero_mul]
    exact mul_ne_zero hc hne
/-- Source discrepancy disproof for the printed formula `modelAChi1Paper` at `b = 0` and
`x = 1 / 2`: neither `modelAChi1Paper 0` nor any nonzero complex constant multiple solves the
`s = 3 / 2` eigenvalue equation. -/
theorem modelAChi1Paper_zero_not_eigenfunction :
    soInvSqrtSchrodingerOp modelAMass (modelAVs 0 (3 / 2)) (modelAChi1Paper 0) (1 / 2) ≠
        (soEnergy (1 / 2) : ℂ) * modelAChi1Paper 0 (1 / 2) ∧
      ∀ c : ℂ, c ≠ 0 →
        soInvSqrtSchrodingerOp modelAMass (modelAVs 0 (3 / 2))
            (fun t ↦ c * modelAChi1Paper 0 t) (1 / 2) ≠
          (soEnergy (1 / 2) : ℂ) * (c * modelAChi1Paper 0 (1 / 2)) := by
  let P : ℝ → ℝ := fun t ↦ (0 * √(1 - t ^ 2) + t / 2) * (√(1 - t ^ 2))⁻¹
  let Q : ℝ → ℝ := fun t ↦ (1 / 2) * (√(1 - t ^ 2))⁻¹
  have hQ_eq : ∀ y ∈ domainUnitIoo,
      (1 - y ^ 2) * ((1 / 2) * (√(1 - y ^ 2) * (1 - y ^ 2))⁻¹ + P y * (0 / √(1 - y ^ 2))) =
        Q y := fun y hy ↦ by
    have hy_vf : 0 < 1 - y ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hy
    dsimp only [P, Q]; field_simp [hy_vf.ne']; ring
  have hh_mem : (1 / 2 : ℝ) ∈ domainUnitIoo := by rw [mem_domainUnitIoo]; norm_num
  have hchi : modelAChi1Paper 0 = fun t ↦ ((P t * Real.exp (0 * Real.arcsin t) : ℝ) : ℂ) := rfl
  have hs_pos : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hval : soInvSqrtSchrodingerOp modelAMass (modelAVs 0 (3 / 2))
      (modelAChi1Paper 0) (1 / 2) = ((-5 / (8 * √(1 - (1 / 2 : ℝ) ^ 2)) : ℝ) : ℂ) := by
    rw [hchi, soInvSqrtSchrodingerOp_modelA_exp hh_mem (fun _ hy ↦ modelAChi1Paper_deriv_P 0 hy)
      hQ_eq ((hasDerivAt_inv_sqrt_one_sub_sq hh_mem).const_mul (1 / 2)), modelAVs_apply]
    dsimp only [P, Q]; simp only [zero_mul, Real.exp_zero, mul_one, zero_div]
    congr 1; field_simp [hs_pos.ne']; ring
  have hne : ((-5 / (8 * √(1 - (1 / 2 : ℝ) ^ 2)) : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs_pos.ne')
  have hE0 : soEnergy (1 / 2) = 0 := by rw [soEnergy_apply]; norm_num
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [hval, hE0, Complex.ofReal_zero, zero_mul]; exact hne
  · rw [soInvSqrtSchrodingerOp_const_mul, hval, hE0, Complex.ofReal_zero, zero_mul]
    exact mul_ne_zero hc hne
/-- Sharp repair for the bounded-domain first excited state: `modelAChi1Repaired b` solves
the `s = 3 / 2` eigenvalue equation on `domainUnitIoo` for all `b : ℝ`. -/
theorem modelAChi1Repaired_eigenfunction (b : ℝ) {x : ℝ} (hx : x ∈ domainUnitIoo) :
    soInvSqrtSchrodingerOp modelAMass (modelAVs b (3 / 2)) (modelAChi1Repaired b) x = 0 := by
  let P : ℝ → ℝ := fun t ↦ b * √(1 - t ^ 2) - t / 2
  let P' : ℝ → ℝ := fun t ↦ -b * t / √(1 - t ^ 2) - 1 / 2
  let Q : ℝ → ℝ := fun t ↦ (b ^ 2 - 1 / 2) * (1 - t ^ 2) - (3 / 2) * b * t * √(1 - t ^ 2)
  have hP : ∀ y ∈ domainUnitIoo, HasDerivAt P (P' y) y := fun y hy ↦ by
    convert ((hasDerivAt_sqrt_one_sub_sq hy).const_mul b).fun_sub
      ((hasDerivAt_id' y).div_const 2) using 1; dsimp only [P']; ring
  have hQ_eq : ∀ y ∈ domainUnitIoo,
      (1 - y ^ 2) * (P' y + P y * (b / √(1 - y ^ 2))) = Q y := fun y hy ↦ by
    have hy_vf : 0 < 1 - y ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hy
    have hys : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy_vf).ne'
    have hys2 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy_vf.le
    dsimp only [P, P', Q]; generalize √(1 - y ^ 2) = s at hys hys2 ⊢
    field_simp [hys]; ring_nf; rw [hys2]; ring
  have hQ : HasDerivAt Q ((b ^ 2 - 1 / 2) * -(2 * x) -
      ((3 / 2) * b * √(1 - x ^ 2) + (3 / 2) * b * x * (-x / √(1 - x ^ 2)))) x := by
    convert ((hasDerivAt_one_sub_sq x).const_mul (b ^ 2 - 1 / 2)).fun_sub
      (((hasDerivAt_id' x).const_mul ((3 / 2) * b)).fun_mul
        (hasDerivAt_sqrt_one_sub_sq hx)) using 2; ring
  have hchi : modelAChi1Repaired b = fun t ↦ ((P t * Real.exp (b * Real.arcsin t) : ℝ) : ℂ) := rfl
  rw [hchi, soInvSqrtSchrodingerOp_modelA_exp hx hP hQ_eq hQ, modelAVs_apply]
  have hvf : 0 < 1 - x ^ 2 := by simpa only [modelAVf_apply] using modelAVf_pos hx
  have hsne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hvf).ne'
  have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hvf.le
  have halg : -(1 - x ^ 2) * (((b ^ 2 - 1 / 2) * -(2 * x) -
        ((3 / 2) * b * √(1 - x ^ 2) + (3 / 2) * b * x * (-x / √(1 - x ^ 2)))) +
        Q x * (b / √(1 - x ^ 2))) +
      ((1 / 4 - (3 / 2) ^ 2 + b ^ 2) * (1 - x ^ 2) - 2 * (3 / 2) * b * x * √(1 - x ^ 2)) *
        P x = 0 := by
    dsimp only [P, Q]; generalize √(1 - x ^ 2) = s at hsne hsq ⊢
    field_simp [hsne]; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq]; ring
  rw [halg, zero_mul, Complex.ofReal_zero]
/-- Endpoint vanishing of `modelAVs b (1 / 2)` at `x = ±1` (Figure 1). -/
theorem modelAVs_half_endpoints (b : ℝ) :
    modelAVs b (1 / 2) (-1) = 0 ∧ modelAVs b (1 / 2) 1 = 0 := by
  simp only [modelAVs_apply]; norm_num
private theorem lt_sqrt_sq_add_one {b : ℝ} (hb : 0 ≤ b) : b < √(b ^ 2 + 1) := by
  conv_lhs => rw [← Real.sqrt_sq hb]
  exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
/-- For `b > 0`, the unique interior zero of `modelAVs b (1 / 2)` on `(-1, 1)` is
`x_* = b / √(1 + b^2) ∈ (0, 1)` (Figure 1). -/
theorem modelAVs_half_zero_point {b : ℝ} (hb : 0 < b) :
    let x0 : ℝ := b / √(1 + b ^ 2)
    x0 ∈ Set.Ioo 0 1 ∧ modelAVs b (1 / 2) x0 = 0 := by
  intro x0; have hden_pos : 0 < √(1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : b < √(1 + b ^ 2) := by rw [add_comm]; exact lt_sqrt_sq_add_one hb.le
  have h1mx0 : 1 - x0 ^ 2 = (1 + b ^ 2)⁻¹ := by
    dsimp only [x0]; rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : 1 + b ^ 2 ≠ 0)]; ring
  refine ⟨⟨div_pos hb hden_pos, (div_lt_one hden_pos).mpr hlt⟩, ?_⟩
  rw [modelAVs_apply, h1mx0, Real.sqrt_inv]
  dsimp only [x0]; field_simp [hden_pos.ne', (by positivity : 1 + b ^ 2 ≠ 0)]
  rw [Real.sq_sqrt (by positivity)]; ring
private theorem modelAVs_half_factor (b x : ℝ) (hx : 0 ≤ 1 - x ^ 2) :
    modelAVs b (1 / 2) x = b * √(1 - x ^ 2) * (b * √(1 - x ^ 2) - x) := by
  rw [modelAVs_apply]; nlinarith [Real.sq_sqrt hx]
/-- Qualitative sign profile for Figure 1: for `b > 0`, `modelAVs b (1 / 2)` is strictly
positive on `(-1, x_*)`, strictly negative on `(x_*, 1)`, and zero at `x = ±1` and `x_*`. -/
theorem modelAVs_half_sign {b : ℝ} (hb : 0 < b) :
    let x0 : ℝ := b / √(1 + b ^ 2)
    (∀ x ∈ Set.Ioo (-1) x0, 0 < modelAVs b (1 / 2) x) ∧
      (∀ x ∈ Set.Ioo x0 1, modelAVs b (1 / 2) x < 0) ∧
      modelAVs b (1 / 2) (-1) = 0 ∧ modelAVs b (1 / 2) 1 = 0 := by
  intro x0; have hx0_mem := (modelAVs_half_zero_point hb).1
  have hx0_sq : x0 ^ 2 = b ^ 2 / (1 + b ^ 2) := by
    dsimp only [x0]; rw [div_pow, Real.sq_sqrt (by positivity)]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, modelAVs_half_endpoints b⟩
  · have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_mem.2]
    have hsq_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
    have hdiff_pos : 0 < b * √(1 - x ^ 2) - x := by
      rcases le_or_gt x 0 with hxle | hxgt
      · linarith [mul_pos hb hsq_pos]
      · have hxsq : x ^ 2 < x0 ^ 2 := sq_lt_sq' (by linarith [hxgt, hx0_mem.1]) hx.2
        have hlt : x ^ 2 < b ^ 2 * (1 - x ^ 2) := by
          rw [hx0_sq, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 2)] at hxsq; linarith
        have hsq_lt := Real.sqrt_lt_sqrt (sq_nonneg x) hlt
        rw [Real.sqrt_sq hxgt.le, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le] at hsq_lt
        linarith
    rw [modelAVs_half_factor b x h1mx.le]; exact mul_pos (mul_pos hb hsq_pos) hdiff_pos
  · have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_mem.1]
    have hsq_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
    have hxsq : x0 ^ 2 < x ^ 2 := sq_lt_sq' (by linarith [hx0_mem.1, hx.1]) hx.1
    have hgt : b ^ 2 * (1 - x ^ 2) < x ^ 2 := by
      rw [hx0_sq, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + b ^ 2)] at hxsq; linarith
    have hsq_lt := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg b) h1mx.le) hgt
    rw [Real.sqrt_sq (lt_trans hx0_mem.1 hx.1).le, Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq hb.le] at hsq_lt
    rw [modelAVs_half_factor b x h1mx.le]
    exact mul_neg_of_pos_of_neg (mul_pos hb hsq_pos) (by linarith)
/-- Strict monotonicity of the interior zero `x_*(b) = b / √(1 + b^2)` for `b > 0`
(Figure 1). -/
theorem modelAVs_half_zero_point_strictMono :
    StrictMonoOn (fun b : ℝ ↦ b / √(1 + b ^ 2)) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have h1 : 0 < b₁ := Set.mem_Ioi.mp hb₁; have h2 : 0 < b₂ := Set.mem_Ioi.mp hb₂
  have hsq : ∀ b : ℝ, (b / √(1 + b ^ 2)) ^ 2 = 1 - (1 + b ^ 2)⁻¹ := fun b ↦ by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [(by positivity : 1 + b ^ 2 ≠ 0)]; ring
  have hinv : (1 + b₂ ^ 2)⁻¹ < (1 + b₁ ^ 2)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith [hlt, h1, h2]
  exact (sq_lt_sq₀ (div_nonneg h1.le (Real.sqrt_nonneg _))
    (div_nonneg h2.le (Real.sqrt_nonneg _))).mp (by rw [hsq b₁, hsq b₂]; linarith)
/-- As `b → +∞`, the interior zero `x_*(b) = b / √(1 + b^2)` tends to `1` (Figure 1). -/
theorem modelAVs_half_zero_point_tendsto_one :
    Filter.Tendsto (fun b : ℝ ↦ b / √(1 + b ^ 2)) Filter.atTop (nhds 1) := by
  have hev : (fun b : ℝ ↦ b / √(1 + b ^ 2)) =ᶠ[Filter.atTop] fun b : ℝ ↦ (√(b⁻¹ ^ 2 + 1))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hsq : √(1 + b ^ 2) = b * √(b⁻¹ ^ 2 + 1) := by
      calc √(1 + b ^ 2) = √(b ^ 2 * (b⁻¹ ^ 2 + 1)) := by congr 1; field_simp [hb.ne']
        _ = √(b ^ 2) * √(b⁻¹ ^ 2 + 1) := Real.sqrt_mul (sq_nonneg b) _
        _ = b * √(b⁻¹ ^ 2 + 1) := by rw [Real.sqrt_sq hb.le]
    rw [hsq, div_mul_eq_div_div, div_self hb.ne', one_div]
  have h1 : Filter.Tendsto (fun b : ℝ ↦ b⁻¹ ^ 2 + 1) Filter.atTop (nhds (0 ^ 2 + 1)) :=
    (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
  have hlim : Filter.Tendsto (fun b : ℝ ↦ (√(b⁻¹ ^ 2 + 1))⁻¹) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, zero_add, Real.sqrt_one, inv_one] using
      ((Real.continuous_sqrt.tendsto _).inv₀ (by norm_num)).comp h1
  exact hlim.congr' hev.symm
private theorem modelAVs_half_extremum_eval {b : ℝ} (hb : 0 < b) :
    let r : ℝ := √(b ^ 2 + 1)
    let xMax : ℝ := -√((1 - b / r) / 2); let xMin : ℝ := √((1 + b / r) / 2)
    xMax ∈ Set.Ioo (-1) 0 ∧ xMin ∈ Set.Ioo (b / √(1 + b ^ 2)) 1 ∧
      modelAVs b (1 / 2) xMax = b * (r + b) / 2 ∧
      modelAVs b (1 / 2) xMin = -b * (r - b) / 2 := by
  intro r xMax xMin; set c : ℝ := b / r; set s : ℝ := 1 / r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hc_pos : 0 < c := div_pos hb hr_pos
  have hc_lt : c < 1 := (div_lt_one hr_pos).mpr (lt_sqrt_sq_add_one hb.le)
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; rw [div_pow, div_pow, ← add_div, hr_sq, one_pow, div_self (by positivity)]
  have h1mc_pos : 0 < (1 - c) / 2 := by linarith
  have h1pc_pos : 0 < (1 + c) / 2 := by linarith
  have hprod_pos : √((1 - c) / 2) * √((1 + c) / 2) = s / 2 := by
    rw [← Real.sqrt_mul h1mc_pos.le, show (1 - c) / 2 * ((1 + c) / 2) = (1 - c ^ 2) / 4 by ring,
      show 1 - c ^ 2 = s ^ 2 by linarith, show s ^ 2 / 4 = (s / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hbc_s : b * c + s = r := by dsimp only [c, s]; field_simp [hr_pos.ne']; linarith [hr_sq]
  have hxMax_sq : xMax ^ 2 = (1 - c) / 2 := by
    dsimp only [xMax, c]; rw [neg_sq, Real.sq_sqrt h1mc_pos.le]
  have hxMin_sq : xMin ^ 2 = (1 + c) / 2 := by dsimp only [xMin, c]; rw [Real.sq_sqrt h1pc_pos.le]
  have hxMax_prod : xMax * √(1 - xMax ^ 2) = -(s / 2) := by
    rw [show √(1 - xMax ^ 2) = √((1 + c) / 2) by congr 1; rw [hxMax_sq]; ring]
    dsimp only [xMax, c]; rw [neg_mul, hprod_pos]
  have hxMin_prod : xMin * √(1 - xMin ^ 2) = s / 2 := by
    rw [show √(1 - xMin ^ 2) = √((1 - c) / 2) by congr 1; rw [hxMin_sq]; ring]
    dsimp only [xMin, c]; rw [mul_comm, hprod_pos]
  have hval : ∀ z : ℝ,
      modelAVs b (1 / 2) z = b ^ 2 * (1 - z ^ 2) - b * (z * √(1 - z ^ 2)) := fun z ↦ by
    rw [modelAVs_apply]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have : √((1 - c) / 2) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    dsimp only [xMax, c]; linarith
  · have : 0 < √((1 - c) / 2) := Real.sqrt_pos.mpr h1mc_pos; dsimp only [xMax, c]; linarith
  · rw [show b / √(1 + b ^ 2) = c by dsimp only [c, r]; rw [add_comm]]
    conv_lhs => rw [← Real.sqrt_sq hc_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by nlinarith)
  · rw [Real.sqrt_lt' one_pos]; linarith
  · rw [hval, hxMax_prod, hxMax_sq]
    calc b ^ 2 * (1 - (1 - c) / 2) - b * -(s / 2) = b * (b + (b * c + s)) / 2 := by ring
      _ = b * (r + b) / 2 := by rw [hbc_s]; ring
  · rw [hval, hxMin_prod, hxMin_sq]
    calc b ^ 2 * (1 - (1 + c) / 2) - b * (s / 2) = b * (b - (b * c + s)) / 2 := by ring
      _ = -b * (r - b) / 2 := by rw [hbc_s]; ring
private theorem modelAVs_half_bound_on_Icc {b : ℝ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    -b * (√(b ^ 2 + 1) - b) / 2 ≤ modelAVs b (1 / 2) x ∧
      modelAVs b (1 / 2) x ≤ b * (√(b ^ 2 + 1) + b) / 2 := by
  set r : ℝ := √(b ^ 2 + 1); set c : ℝ := b / r; set s : ℝ := 1 / r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; rw [div_pow, div_pow, ← add_div, hr_sq, one_pow, div_self (by positivity)]
  set u : ℝ := √(1 - x ^ 2)
  have hu2 : u ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  set a : ℝ := u ^ 2 - x ^ 2; set d : ℝ := 2 * x * u
  have had : a ^ 2 + d ^ 2 = 1 := by dsimp only [a, d]; rw [mul_pow, mul_pow, hu2]; ring
  have hrot_bd : -1 ≤ c * a - s * d ∧ c * a - s * d ≤ 1 := by
    rw [← abs_le, abs_le_one_iff_mul_self_le_one, ← sq]
    have hrot_sq : (c * a - s * d) ^ 2 + (s * a + c * d) ^ 2 = 1 := by
      calc (c * a - s * d) ^ 2 + (s * a + c * d) ^ 2 = (c ^ 2 + s ^ 2) * (a ^ 2 + d ^ 2) := by ring
        _ = 1 := by rw [hcs_sq, had, mul_one]
    linarith [sq_nonneg (s * a + c * d)]
  have hrepr : modelAVs b (1 / 2) x = b / 2 * (b + r * (c * a - s * d)) := by
    rw [modelAVs_apply]
    have hrc : r * c = b := mul_div_cancel₀ b hr_pos.ne'
    have hrs : r * s = 1 := mul_div_cancel₀ 1 hr_pos.ne'
    calc (1 / 4 - (1 / 2 : ℝ) ^ 2 + b ^ 2) * (1 - x ^ 2) - 2 * (1 / 2) * b * x * u
        = b / 2 * (b * (1 + u ^ 2 - x ^ 2) - 2 * x * u) := by rw [hu2]; ring
      _ = b / 2 * (b + (r * c * a - r * s * d)) := by dsimp only [a, d]; rw [hrc, hrs, hu2]; ring
      _ = b / 2 * (b + r * (c * a - s * d)) := by ring
  rw [hrepr]; have hb2 : 0 ≤ b / 2 := by positivity
  have hmono : Monotone (fun t : ℝ ↦ b / 2 * (b + r * t)) := fun t₁ t₂ ht ↦
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ht hr_pos.le) b) hb2
  exact ⟨by linarith [hmono hrot_bd.1], by linarith [hmono hrot_bd.2]⟩
/-- Global extrema and asymmetry of `modelAVs b (1 / 2)` on `[-1, 1]` for `b > 0` (Figure 1):
the unique global maximum is attained at `xMax ∈ (-1, 0)` with positive value
`b * (√(b^2 + 1) + b) / 2`, the unique global minimum is attained at `xMin ∈ (x_*, 1)` with
negative value `-b * (√(b^2 + 1) - b) / 2`, and the positive peak strictly exceeds the magnitude
of the negative dip (`|V_{1/2}(xMin)| < V_{1/2}(xMax)`). -/
theorem modelAVs_half_global_max_min {b : ℝ} (hb : 0 < b) :
    let xMax : ℝ := -√((1 - b / √(b ^ 2 + 1)) / 2)
    let xMin : ℝ := √((1 + b / √(b ^ 2 + 1)) / 2)
    xMax ∈ Set.Ioo (-1) 0 ∧ xMin ∈ Set.Ioo (b / √(1 + b ^ 2)) 1 ∧
      modelAVs b (1 / 2) xMax = b * (√(b ^ 2 + 1) + b) / 2 ∧
      0 < modelAVs b (1 / 2) xMax ∧
      modelAVs b (1 / 2) xMin = -b * (√(b ^ 2 + 1) - b) / 2 ∧
      modelAVs b (1 / 2) xMin < 0 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        modelAVs b (1 / 2) xMin ≤ modelAVs b (1 / 2) x ∧
          modelAVs b (1 / 2) x ≤ modelAVs b (1 / 2) xMax) ∧
      |modelAVs b (1 / 2) xMin| < modelAVs b (1 / 2) xMax := by
  intro xMax xMin
  obtain ⟨hxMax_mem, hxMin_mem, hval_Max, hval_Min⟩ := modelAVs_half_extremum_eval hb
  have hmax_pos : 0 < modelAVs b (1 / 2) xMax := by rw [hval_Max]; positivity
  have hmin_neg : modelAVs b (1 / 2) xMin < 0 := by
    rw [hval_Min]; nlinarith [lt_sqrt_sq_add_one hb.le]
  refine ⟨hxMax_mem, hxMin_mem, hval_Max, hmax_pos, hval_Min, hmin_neg, fun x hx ↦ ?_, ?_⟩
  · rw [hval_Min, hval_Max]; exact modelAVs_half_bound_on_Icc hb hx
  · rw [abs_of_neg hmin_neg, hval_Min, hval_Max]; linarith [sq_pos_of_pos hb]
/-! ### Model 4.2(b): Linear PCT (`u(x) = x`) and damping exponential potential -/
/-- The linear point canonical transformation `u(x) = x` satisfies `HasDerivAt id (√1) x`. -/
theorem modelB_pct_hasDerivAt (x : ℝ) : HasDerivAt id (√(1 : ℝ)) x := by
  rw [Real.sqrt_one]; exact hasDerivAt_id x
/-- Any nonnegative mass function `M` compatible with `u(x) = x` satisfies `M(x) = 1`. -/
theorem modelB_mass_eq_one {M : ℝ → ℝ} {x : ℝ} (hM : 0 ≤ M x)
    (h : HasDerivAt id (√(M x)) x) : M x = 1 := by
  calc M x = √(M x) ^ 2 := (Real.sq_sqrt hM).symm
  _ = 1 := by rw [h.unique (hasDerivAt_id x), one_pow]
/-- Any positive local Fermi velocity `v_f` with `M(x) = (v_f(x)^2)⁻¹` compatible with `u(x) = x`
satisfies `v_f(x) = 1`. -/
theorem modelB_vf_eq_one {vf M : ℝ → ℝ} {x : ℝ} (hvf : 0 < vf x) (hM_pos : 0 ≤ M x)
    (hM : M x = (vf x ^ 2)⁻¹) (h : HasDerivAt id (√(M x)) x) : vf x = 1 := by
  have hM1 : M x = 1 := modelB_mass_eq_one hM_pos h; rw [hM, inv_eq_one] at hM1; nlinarith [hvf]
/-- For the linear PCT `u(x) = x`, Family II yields the damping exponential pseudoscalar
potential `constPotExp b c x = b * exp(-(x - c))`. -/
theorem modelB_familyIIG_eq_constPotExp (b c x : ℝ) :
    familyIIG id 1 (b * Real.exp c) x = constPotExp b c x := by
  rw [familyIIG_apply, constPotExp_apply, id_eq, mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Under the linear PCT `u(x) = x`, Families I, II (`s = 1`), and III recover the Section 4.1
constant-mass pseudoscalar potentials `constPotSech`, `constPotExp`, and `constPotCsch`. -/
theorem modelB_constPot_families (b c x : ℝ) :
    familyIG id b c x = constPotSech b c x ∧
      familyIIG id 1 (b * Real.exp c) x = constPotExp b c x ∧
      familyIIIG id b c x = constPotCsch b c x :=
  ⟨by simp only [familyIG_apply, constPotSech_apply, id_eq], modelB_familyIIG_eq_constPotExp b c x,
    by simp only [familyIIIG_apply, constPotCsch_apply, id_eq]⟩
/-- `(fun _ ↦ 1, familyIIF 1, constPotExp b c)` solves the coupled $\mathrm{so}(2, 1)$ ODE
system on `ℝ`. -/
theorem modelB_isSo21CoupledODE (b c : ℝ) :
    IsSo21CoupledODE (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) Set.univ := by
  have hII := isSo21CoupledODE_familyII (M := fun _ ↦ 1) (u := id) (U := Set.univ)
    (fun _ _ ↦ zero_lt_one) (fun x _ ↦ modelB_pct_hasDerivAt x) (s := 1) (by norm_num)
    (b * Real.exp c)
  rwa [show familyIIG id 1 (b * Real.exp c) = constPotExp b c from
    funext (modelB_familyIIG_eq_constPotExp b c)] at hII
/-- `constPotExp b c` satisfies the constant-velocity Riccati equation with the Family II
$\mathrm{so}(2, 1)$ potential at `k = 1 / 2`. -/
theorem modelB_riccati_half (b c : ℝ) :
    riccatiPotentialEq (fun _ ↦ 1) (constPotExp b c)
      (soPotential (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) (1 / 2)) Set.univ := by
  have hG_eq : constPotExp b c = familyIIG id 1 (b * Real.exp c) :=
    funext fun t ↦ (modelB_familyIIG_eq_constPotExp b c t).symm
  rw [riccatiPotentialEq_iff, show soPotential (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) (1 / 2) =
    soPotential (fun _ ↦ 1) (familyIIF 1) (familyIIG id 1 (b * Real.exp c)) (1 / 2) by rw [hG_eq]]
  intro x _; exact constPotExp_riccati_half b c x
/-- For `b ≠ 0`, `constPotExp b c` satisfies the constant-velocity Riccati equation with
Family II $\mathrm{so}(2, 1)$ potential on `ℝ` if and only if `k = 1 / 2`. -/
theorem modelB_riccati_iff {b : ℝ} (hb : b ≠ 0) (c k : ℝ) :
    riccatiPotentialEq (fun _ ↦ 1) (constPotExp b c)
      (soPotential (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) k) Set.univ ↔ k = 1 / 2 := by
  have hG_eq : constPotExp b c = familyIIG id 1 (b * Real.exp c) :=
    funext fun t ↦ (modelB_familyIIG_eq_constPotExp b c t).symm
  rw [riccatiPotentialEq_iff, show soPotential (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) k =
    soPotential (fun _ ↦ 1) (familyIIF 1) (familyIIG id 1 (b * Real.exp c)) k by rw [hG_eq]]
  simpa only [Set.mem_univ, forall_true_left] using constPotExp_riccati_iff hb c k
/-- Asymptotic damping of the exponential pseudoscalar potential: `constPotExp b c x → 0` as
`x → +∞`. -/
theorem modelB_constPotExp_tendsto_zero (b c : ℝ) :
    Filter.Tendsto (constPotExp b c) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun x : ℝ ↦ -(x - c)) Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right Filter.atTop (-c) tendsto_id)
  simpa only [constPotExp_def, Function.comp_def, mul_zero] using
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
/-- Dirac-to-$\mathrm{so}(2, 1)$ correspondence for the linear PCT model (`M ≡ 1`, `v_f ≡ 1`,
`W = constPotExp b c`). -/
theorem modelB_dirac_to_so21 {E A k b c : ℝ} (hEA : E + A ≠ 0)
    (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) {χ : ℝ → ℂ} (hχ : ContDiffOn ℝ 2 χ Set.univ) :
    (∃ ψm : ℝ → ℂ, ContDiffOn ℝ 1 ψm Set.univ ∧
        ∀ y ∈ Set.univ,
          diracHamPDM (fun _ ↦ 1) (fun _ ↦ A) (constPotExp b c) (fun t ↦ ![χ t, ψm t]) y =
            (E : ℂ) • ![χ y, ψm y]) ↔
      ∀ y ∈ Set.univ,
        soInvSqrtSchrodingerOp (fun _ ↦ 1)
          (soPotential (fun _ ↦ 1) (familyIIF 1) (constPotExp b c) (1 / 2)) χ y =
          (soEnergy k : ℂ) * χ y := by
  have hW : ContDiffOn ℝ 1 (constPotExp b c) Set.univ := by rw [constPotExp_def]; fun_prop
  simpa only [Real.one_rpow, Complex.ofReal_one, one_mul] using
    dirac_to_so21_correspondence isOpen_univ (fun _ _ ↦ zero_lt_one) contDiffOn_const hW
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by ring) hEA hE (modelB_riccati_half b c) hχ
end
end Papers.arxiv_2205_02017
