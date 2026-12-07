module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v2), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_02017.BoundedAndLinearModels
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
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Ring

/-! # Exterior-Domain Local Fermi Velocity Model, Source Discrepancies, and Asymptotics

Formalization of the position-dependent mass (PDM) and local Fermi velocity (LFV) model on the
exterior domain `{x : ℝ | 1 < |x|}`, including the point canonical transformation (PCT) sign
source discrepancy and sharp repair, Riccati consistency characterizations,
Dirac-to-$\mathrm{so}(2, 1)$ correspondences, ladder ground and first-excited wavefunctions
(printed-formula disproof, sharp repair, and asymptotic decay), qualitative potential-branch
profiles, Hartmann pseudoscalar potential comparison, and mass-function symmetry and asymptotic
checks under standard Lean axioms.

## Source correspondence

Corresponds to `main-bis.tex:334-431` (`arXiv:2205.02017v2`) and
Figure 2 (`second-0.1.png`, `second-10.png`):
* Exterior-domain LFV/PDM definitions, PCT sign source discrepancy and sharp repair, coupled ODE,
  and $\mathrm{so}(2, 1)$ potentials `V_s`: `main-bis.tex:334-360` (source discrepancy #3).
* Pseudoscalar potential `W`, Riccati constraint `k = 1 / 2`, Dirac correspondence, and ladder
  wavefunctions $\chi_0, \chi_1$ (printed-formula disproof, repair, and decay):
  `main-bis.tex:362-375` (source discrepancy #4).
* Qualitative potential branch profiles: `main-bis.tex:377-406` and Figure 2.
* Closing remarks on mass symmetry, denominator zeros (`modelCMass_denom_eq_zero_iff`),
  singularities at `±1`, asymptotics, and Hartmann pseudoscalar potential:
  `main-bis.tex:415-431` (source discrepancy #5).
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

private theorem dirac_threshold_hzm {U : Set ℝ} (hU : IsOpen U) {vf M W : ℝ → ℝ} {χ : ℝ → ℂ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹)
    (hχd : ∀ y ∈ U, HasDerivAt χ ((W y / vf y : ℂ) * χ y) y) {y : ℝ} (hy : y ∈ U) :
    -Complex.I * (√(vf y) : ℂ) *
        deriv (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) y +
      Complex.I * (W y : ℂ) * (((M y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ y) = 0 := by
  have hev : (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) =ᶠ[𝓝 y] χ := by
    filter_upwards [hU.mem_nhds hy] with t ht
    rw [← mul_assoc, ← Complex.ofReal_mul, show √(vf t) * M t ^ (1 / 4 : ℝ) = 1 by
      rw [mass_rpow_quarter_eq_lfv (hvf_pos t ht) (hM t ht), Real.sqrt_eq_rpow,
        ← Real.rpow_add (hvf_pos t ht), add_neg_cancel, Real.rpow_zero],
      Complex.ofReal_one, one_mul]
  have hvf := hvf_pos y hy
  have hsne_c : (√(vf y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvf).ne'
  rw [hev.deriv_eq, (hχd y hy).deriv, show M y ^ (1 / 4 : ℝ) = (√(vf y))⁻¹ by
    rw [mass_rpow_quarter_eq_lfv hvf (hM y hy), Real.rpow_neg hvf.le, ← Real.sqrt_eq_rpow]]
  push_cast
  rw [← show (√(vf y) : ℂ) ^ 2 = (vf y : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt hvf.le]]
  field_simp [hsne_c]; ring

/-! ### Exterior-domain definitions and algebraic identities -/

/-- Positive exterior ray `(1, ∞)`. -/
def domainExtPos : Set ℝ := Set.Ioi 1
/-- Definitional equation for `domainExtPos`. -/
theorem domainExtPos_def : domainExtPos = Set.Ioi 1 := by rfl
/-- Membership characterization for `domainExtPos`. -/
@[simp] theorem mem_domainExtPos (x : ℝ) : x ∈ domainExtPos ↔ 1 < x := Iff.rfl
/-- `domainExtPos` is an open subset of `ℝ`. -/
theorem isOpen_domainExtPos : IsOpen domainExtPos := isOpen_Ioi
/-- Exterior domain `{x : ℝ | 1 < |x|}` on which the exterior LFV model is defined. -/
def domainExt : Set ℝ := {x : ℝ | 1 < |x|}
/-- Definitional equation for `domainExt`. -/
theorem domainExt_def : domainExt = {x : ℝ | 1 < |x|} := by rfl
/-- Membership characterization for `domainExt`. -/
@[simp] theorem mem_domainExt (x : ℝ) : x ∈ domainExt ↔ 1 < |x| := Iff.rfl
/-- `domainExt` is an open subset of `ℝ`. -/
theorem isOpen_domainExt : IsOpen domainExt := by
  rw [domainExt_def]; exact isOpen_Ioi.preimage continuous_abs
/-- `domainExtPos` is contained in `domainExt`. -/
theorem domainExtPos_subset_domainExt : domainExtPos ⊆ domainExt := fun x hx ↦ by
  rw [mem_domainExtPos] at hx; rw [mem_domainExt, abs_of_pos (zero_lt_one.trans hx)]; exact hx
/-- Auxiliary mass function `M(x) = (x^2 - 1)^{-2}` for the exterior-domain model. -/
def modelCMass (x : ℝ) : ℝ := ((x ^ 2 - 1) ^ 2)⁻¹
/-- Unapplied definitional equation for `modelCMass`. -/
theorem modelCMass_def : modelCMass = fun (x : ℝ) ↦ ((x ^ 2 - 1) ^ 2)⁻¹ := by rfl
/-- Applied definitional equation for `modelCMass`. -/
@[simp] theorem modelCMass_apply (x : ℝ) : modelCMass x = ((x ^ 2 - 1) ^ 2)⁻¹ := by rfl
/-- Local Fermi velocity `v_f(x) = x^2 - 1` for the exterior-domain model. -/
def modelCVf (x : ℝ) : ℝ := x ^ 2 - 1
/-- Unapplied definitional equation for `modelCVf`. -/
theorem modelCVf_def : modelCVf = fun (x : ℝ) ↦ x ^ 2 - 1 := by rfl
/-- Applied definitional equation for `modelCVf`. -/
@[simp] theorem modelCVf_apply (x : ℝ) : modelCVf x = x ^ 2 - 1 := by rfl
/-- Pseudoscalar potential `W(x) = b √(x^2 - 1)` for the exterior-domain model. -/
def modelCPotW (b x : ℝ) : ℝ := b * √(x ^ 2 - 1)
/-- Unapplied definitional equation for `modelCPotW`. -/
theorem modelCPotW_def : modelCPotW = fun (b x : ℝ) ↦ b * √(x ^ 2 - 1) := by rfl
/-- Applied definitional equation for `modelCPotW`. -/
@[simp] theorem modelCPotW_apply (b x : ℝ) : modelCPotW b x = b * √(x ^ 2 - 1) := by rfl
/-- Printed $\mathrm{so}(2, 1)$ potential for the exterior-domain model. -/
def modelCVsPaper (b k x : ℝ) : ℝ :=
  (1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1)
/-- Unapplied definitional equation for `modelCVsPaper`. -/
theorem modelCVsPaper_def : modelCVsPaper = fun (b k x : ℝ) ↦
    (1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1) := by rfl
/-- Applied definitional equation for `modelCVsPaper`. -/
@[simp] theorem modelCVsPaper_apply (b k x : ℝ) : modelCVsPaper b k x =
    (1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1) := by rfl
/-- Complex continuation of the printed $\mathrm{so}(2, 1)$ potential across `(-1, 1)`. -/
def modelCVsComplex (b k x : ℝ) : ℂ :=
  ((1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) : ℂ) +
    2 * (k : ℂ) * (b : ℂ) * (x : ℂ) * ((x ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
/-- Unapplied definitional equation for `modelCVsComplex`. -/
theorem modelCVsComplex_def : modelCVsComplex = fun (b k x : ℝ) ↦
    ((1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) : ℂ) +
      2 * (k : ℂ) * (b : ℂ) * (x : ℂ) * ((x ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by rfl
/-- Applied definitional equation for `modelCVsComplex`. -/
@[simp] theorem modelCVsComplex_apply (b k x : ℝ) : modelCVsComplex b k x =
    ((1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) : ℂ) +
      2 * (k : ℂ) * (b : ℂ) * (x : ℂ) * ((x ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by rfl
/-- Repaired $\mathrm{so}(2, 1)$ potential for the exterior-domain model. -/
def modelCVsRepaired (b k x : ℝ) : ℝ :=
  (-1 / 4 + k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1)
/-- Unapplied definitional equation for `modelCVsRepaired`. -/
theorem modelCVsRepaired_def : modelCVsRepaired = fun (b k x : ℝ) ↦
    (-1 / 4 + k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1) := by rfl
/-- Applied definitional equation for `modelCVsRepaired`. -/
@[simp] theorem modelCVsRepaired_apply (b k x : ℝ) : modelCVsRepaired b k x =
    (-1 / 4 + k ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * k * b * x * √(x ^ 2 - 1) := by rfl
/-- Ground-state wavefunction `χ₀(x) = exp(b arcosh x)` for the exterior-domain model. -/
def modelCChi0 (b x : ℝ) : ℂ := (Real.exp (b * Real.arcosh x) : ℂ)
/-- Unapplied definitional equation for `modelCChi0`. -/
theorem modelCChi0_def : modelCChi0 = fun (b x : ℝ) ↦ (Real.exp (b * Real.arcosh x) : ℂ) := by rfl
/-- Applied definitional equation for `modelCChi0`. -/
@[simp] theorem modelCChi0_apply (b x : ℝ) :
    modelCChi0 b x = (Real.exp (b * Real.arcosh x) : ℂ) := by rfl
/-- Printed first excited wavefunction for the exterior-domain model. -/
def modelCChi1Paper (b x : ℝ) : ℂ :=
  (((b * √(x ^ 2 - 1) + x / 2) * (√(x ^ 2 - 1))⁻¹ * Real.exp (b * Real.arcosh x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `modelCChi1Paper`. -/
theorem modelCChi1Paper_def : modelCChi1Paper = fun (b x : ℝ) ↦
    (((b * √(x ^ 2 - 1) + x / 2) * (√(x ^ 2 - 1))⁻¹ *
      Real.exp (b * Real.arcosh x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `modelCChi1Paper`. -/
@[simp] theorem modelCChi1Paper_apply (b x : ℝ) : modelCChi1Paper b x =
    (((b * √(x ^ 2 - 1) + x / 2) * (√(x ^ 2 - 1))⁻¹ *
      Real.exp (b * Real.arcosh x) : ℝ) : ℂ) := by rfl
/-- Repaired first excited wavefunction for the exterior-domain model. -/
def modelCChi1Repaired (b x : ℝ) : ℂ :=
  (((b * √(x ^ 2 - 1) + x / 2) * Real.exp (b * Real.arcosh x) : ℝ) : ℂ)
/-- Unapplied definitional equation for `modelCChi1Repaired`. -/
theorem modelCChi1Repaired_def : modelCChi1Repaired = fun (b x : ℝ) ↦
    (((b * √(x ^ 2 - 1) + x / 2) * Real.exp (b * Real.arcosh x) : ℝ) : ℂ) := by rfl
/-- Applied definitional equation for `modelCChi1Repaired`. -/
@[simp] theorem modelCChi1Repaired_apply (b x : ℝ) : modelCChi1Repaired b x =
    (((b * √(x ^ 2 - 1) + x / 2) * Real.exp (b * Real.arcosh x) : ℝ) : ℂ) := by rfl
/-- Hartmann pseudoscalar potential `-a / x + b * exp(-b * x) / x`. -/
def hartmannPseudoscalarPot (a b x : ℝ) : ℝ := -a / x + b * Real.exp (-b * x) / x
/-- Unapplied definitional equation for `hartmannPseudoscalarPot`. -/
theorem hartmannPseudoscalarPot_def :
    hartmannPseudoscalarPot = fun (a b x : ℝ) ↦ -a / x + b * Real.exp (-b * x) / x := by rfl
/-- Applied definitional equation for `hartmannPseudoscalarPot`. -/
@[simp] theorem hartmannPseudoscalarPot_apply (a b x : ℝ) :
    hartmannPseudoscalarPot a b x = -a / x + b * Real.exp (-b * x) / x := by rfl

/-- Single-fraction representation of `hartmannPseudoscalarPot` on `x ≠ 0`. -/
theorem hartmannPseudoscalarPot_eq_div (a b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    hartmannPseudoscalarPot a b x = (-a + b * Real.exp (-b * x)) / x := by
  rw [hartmannPseudoscalarPot_apply]; field_simp [hx]

/-- Pole singularity of `hartmannPseudoscalarPot a b` at `x = 0` when `a ≠ b`. -/
theorem hartmannPseudoscalarPot_tendsto_atTop_nhdsNE_zero {a b : ℝ} (hab : a ≠ b) :
    Filter.Tendsto (fun x ↦ |hartmannPseudoscalarPot a b x|) (𝓝[≠] 0) Filter.atTop := by
  have hcont : Continuous fun x : ℝ ↦ |-a + b * Real.exp (-b * x)| := by fun_prop
  have hnum : Filter.Tendsto (fun x : ℝ ↦ |-a + b * Real.exp (-b * x)|)
      (𝓝[≠] 0) (nhds |-a + b|) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : 0 < |-a + b| := abs_pos.mpr (by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr hab.symm)
  have hinv : Filter.Tendsto (fun x : ℝ ↦ |x|⁻¹) (𝓝[≠] 0) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero
  have heq : (fun x ↦ |hartmannPseudoscalarPot a b x|) =
      fun x ↦ |-a + b * Real.exp (-b * x)| * |x|⁻¹ := by
    ext x; rw [hartmannPseudoscalarPot_apply, ← add_div, abs_div, div_eq_mul_inv]
  rw [heq]
  exact hnum.pos_mul_atTop hpos hinv

/-- Positivity of `modelCVf` on `domainExt`. -/
theorem modelCVf_pos {x : ℝ} (hx : x ∈ domainExt) : 0 < modelCVf x := by
  rw [mem_domainExt] at hx; rw [modelCVf_apply]; have : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
  linarith
/-- Positivity of `modelCMass` on `domainExt`. -/
theorem modelCMass_pos {x : ℝ} (hx : x ∈ domainExt) : 0 < modelCMass x := by
  have : 0 < x ^ 2 - 1 := by simpa only [modelCVf_apply] using modelCVf_pos hx
  rw [modelCMass_apply]; positivity
/-- Algebraic relation `v_f(x)^2 = M(x)⁻¹` for the exterior-domain model. -/
theorem modelCVf_sq_eq_inv_modelCMass (x : ℝ) : modelCVf x ^ 2 = (modelCMass x)⁻¹ := by
  rw [modelCVf_apply, modelCMass_apply, inv_inv]
/-- Algebraic relation `M(x) = (v_f(x)^2)⁻¹` for the exterior-domain model. -/
theorem modelCMass_eq_inv_sq_modelCVf (x : ℝ) : modelCMass x = (modelCVf x ^ 2)⁻¹ := by
  rw [modelCMass_apply, modelCVf_apply]
/-- Simplified square root `√(modelCMass x) = (x^2 - 1)⁻¹` on `domainExt`. -/
theorem sqrt_modelCMass_eq {x : ℝ} (hx : x ∈ domainExt) : √(modelCMass x) = (x ^ 2 - 1)⁻¹ := by
  have hvf : 0 < x ^ 2 - 1 := by simpa only [modelCVf_apply] using modelCVf_pos hx
  rw [modelCMass_apply, Real.sqrt_inv, Real.sqrt_sq hvf.le]

/-- On `domainExt`, `modelCVsComplex` agrees with the real printed potential `modelCVsPaper`. -/
theorem modelCVsComplex_eq_of_mem_domainExt {b k x : ℝ} (hx : x ∈ domainExt) :
    modelCVsComplex b k x = (modelCVsPaper b k x : ℂ) := by
  have hvf : 0 ≤ x ^ 2 - 1 := by simpa only [modelCVf_apply] using (modelCVf_pos hx).le
  rw [modelCVsComplex_apply, modelCVsPaper_apply,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hvf (1 / 2), ← Real.sqrt_eq_rpow]
  push_cast; ring

/-- On `(-1, 1)`, the imaginary part of `modelCVsComplex` is `2 * k * b * x * √(1 - x ^ 2)`. -/
theorem modelCVsComplex_im_of_mem_Ioo {b k x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (modelCVsComplex b k x).im = 2 * k * b * x * √(1 - x ^ 2) := by
  have hle : x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
  have hnonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hcpow : ((x ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√(1 - x ^ 2) : ℂ) * Complex.I := by
    rw [Complex.ofReal_cpow_of_nonpos hle (1 / 2 : ℂ),
      show (-((x ^ 2 - 1 : ℝ) : ℂ)) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hnonneg (1 / 2), ← Real.sqrt_eq_rpow,
      show ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [modelCVsComplex_apply, hcpow]
  have hre : ((1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) : ℂ) +
      2 * (k : ℂ) * (b : ℂ) * (x : ℂ) * ((√(1 - x ^ 2) : ℂ) * Complex.I) =
      (((1 / 4 - k ^ 2 + b ^ 2) * (x ^ 2 - 1) : ℝ) : ℂ) +
        ((2 * k * b * x * √(1 - x ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hre, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

/-- Non-realness of `modelCVsComplex` on `(-1, 1) \ {0}` when `b ≠ 0` and `k ≠ 0`. -/
theorem modelCVsComplex_im_ne_zero_of_mem_Ioo {b k x : ℝ} (hb : b ≠ 0) (hk : k ≠ 0)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    (modelCVsComplex b k x).im ≠ 0 := by
  rw [modelCVsComplex_im_of_mem_Ioo hx]
  have hs : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk) hb) hx0) hs

/-! ### PCT sign source discrepancy, coupled ODE repair, and Riccati characterizations -/

private theorem sq_sub_one_pos {x : ℝ} (hx : x ∈ domainExt) : 0 < x ^ 2 - 1 := by
  simpa only [modelCVf_apply] using modelCVf_pos hx
private theorem sqrt_sq_sub_one_ne {x : ℝ} (hx : x ∈ domainExt) : √(x ^ 2 - 1) ≠ 0 :=
  (Real.sqrt_pos.mpr (sq_sub_one_pos hx)).ne'
private theorem sq_sqrt_sq_sub_one {x : ℝ} (hx : x ∈ domainExt) : √(x ^ 2 - 1) ^ 2 = x ^ 2 - 1 :=
  Real.sq_sqrt (sq_sub_one_pos hx).le
private theorem hasDerivAt_sq_sub_one (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).sub_const 1
private theorem hasDerivAt_sqrt_sq_sub_one {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (fun t : ℝ ↦ √(t ^ 2 - 1)) (x / √(x ^ 2 - 1)) x := by
  convert (hasDerivAt_sq_sub_one x).sqrt (sq_sub_one_pos hx).ne' using 1
  field_simp [sqrt_sq_sub_one_ne hx]
private theorem hasDerivAt_inv_sqrt_sq_sub_one {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (fun t : ℝ ↦ (√(t ^ 2 - 1))⁻¹) (-x / (√(x ^ 2 - 1) * (x ^ 2 - 1))) x := by
  have hsne := sqrt_sq_sub_one_ne hx; have hsq := sq_sqrt_sq_sub_one hx
  convert (hasDerivAt_sqrt_sq_sub_one hx).fun_inv hsne using 1
  generalize √(x ^ 2 - 1) = s at hsne hsq ⊢; field_simp [hsne]
  rw [hsq, mul_div_cancel_right₀ _ (sq_sub_one_pos hx).ne']
private theorem hasDerivAt_b_arcosh (b : ℝ) {x : ℝ} (hx : x ∈ domainExtPos) :
    HasDerivAt (fun t : ℝ ↦ b * Real.arcosh t) (b / √(x ^ 2 - 1)) x := by
  rw [mem_domainExtPos] at hx; convert (Real.hasDerivAt_arcosh hx).const_mul b using 1; ring
private theorem inv_mem_Ioo_of_mem_domainExt {x : ℝ} (hx : x ∈ domainExt) :
    x⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mem_domainExt] at hx; exact abs_lt.mp (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hx)
private theorem hasDerivAt_artanh_inv_raw {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (fun t : ℝ ↦ Real.artanh t⁻¹) (-(x ^ 2 - 1)⁻¹) x := by
  have hvf := sq_sub_one_pos hx; rw [mem_domainExt] at hx
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx)
  convert (hasDerivAt_inv hx0).artanh (inv_mem_Ioo_of_mem_domainExt hx) using 1
  field_simp [hx0, hvf.ne']

/-- Source discrepancy sign disproof for the printed exterior-domain PCT
`u(x) = artanh(x⁻¹) + c`. -/
theorem modelC_paper_pct_sign_disproof (c : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (fun t ↦ Real.artanh t⁻¹ + c) (-√(modelCMass x)) x ∧
      deriv (fun t ↦ Real.artanh t⁻¹ + c) x ≠ √(modelCMass x) := by
  have hd : HasDerivAt (fun t ↦ Real.artanh t⁻¹ + c) (-√(modelCMass x)) x := by
    rw [sqrt_modelCMass_eq hx]; exact (hasDerivAt_artanh_inv_raw hx).add_const c
  refine ⟨hd, ?_⟩
  have hpos : 0 < (x ^ 2 - 1)⁻¹ := inv_pos.mpr (sq_sub_one_pos hx)
  rw [hd.deriv, sqrt_modelCMass_eq hx]; linarith

/-- Printed-formula disproof for `(F(x) = x, G(x) = b √(x^2 - 1))` on `domainExt`. -/
theorem modelC_paper_coupledODE_disproof (b : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    ¬ IsSo21CoupledODE modelCMass (fun t ↦ t) (fun t ↦ b * √(t ^ 2 - 1)) domainExt ∧
      deriv (fun t : ℝ ↦ t) x = 1 ∧ √(modelCMass x) * (1 - x ^ 2) = -1 := by
  have hprod : √(modelCMass x) * (1 - x ^ 2) = -1 := by
    rw [sqrt_modelCMass_eq hx]; field_simp [(sq_sub_one_pos hx).ne']; ring
  have hid : deriv (fun t : ℝ ↦ t) x = 1 := congr_fun deriv_id'' x
  exact ⟨fun hODE ↦ by have hd := hODE.deriv_F hx; rw [hid] at hd; linarith, hid, hprod⟩

/-- Printed-formula disproof for `(F(x) = x, G(x) = b √(x^2 - 1))` on `domainExtPos`. -/
theorem modelC_paper_coupledODE_disproof_pos (b : ℝ) :
    ¬ IsSo21CoupledODE modelCMass (fun t ↦ t) (fun t ↦ b * √(t ^ 2 - 1)) domainExtPos := by
  have h2 : (2 : ℝ) ∈ domainExtPos := by rw [mem_domainExtPos]; norm_num
  have ⟨_, hid, _⟩ := modelC_paper_coupledODE_disproof b (domainExtPos_subset_domainExt h2)
  exact fun hODE ↦ by have hd := hODE.deriv_F h2; rw [hid] at hd; linarith

/-- Direct substitution of `(F(x) = x, G(x) = b √(x^2 - 1))` into `soPotential`. -/
theorem soPotential_modelC_paper (b k : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    soPotential modelCMass (fun t ↦ t) (fun t ↦ b * √(t ^ 2 - 1)) k x = modelCVsPaper b k x := by
  have hsne := sqrt_sq_sub_one_ne hx; have hsq := sq_sqrt_sq_sub_one hx
  have hdG : deriv (fun t ↦ b * √(t ^ 2 - 1)) x = b * x / √(x ^ 2 - 1) := by
    convert ((hasDerivAt_sqrt_sq_sub_one hx).const_mul b).deriv using 1; ring
  rw [soPotential_apply, congr_fun deriv_id'' x, hdG, sqrt_modelCMass_eq hx, inv_inv,
    modelCVsPaper_apply]
  generalize √(x ^ 2 - 1) = s at hsne hsq ⊢
  field_simp [hsne]; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq]; ring

/-- Sharp PCT repair on `domainExt`: `u_rep(x) = -artanh(x⁻¹) + c`. -/
theorem hasDerivAt_neg_artanh_inv (c : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (fun t ↦ -Real.artanh t⁻¹ + c) (√(modelCMass x)) x := by
  rw [sqrt_modelCMass_eq hx]
  simpa only [neg_neg] using (hasDerivAt_artanh_inv_raw hx).fun_neg.add_const c

/-- Family III `F` evaluated at the repaired PCT `u_rep(x) = -artanh(x⁻¹) + c` yields `-x`. -/
theorem familyIIIF_neg_artanh_inv (c : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    familyIIIF (fun t ↦ -Real.artanh t⁻¹ + c) c x = -x := by
  rw [familyIIIF_apply, add_sub_cancel_right, Real.tanh_neg,
    Real.tanh_artanh (inv_mem_Ioo_of_mem_domainExt hx), inv_neg, inv_inv]

private theorem sinh_artanh_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sinh (Real.artanh y) = y / √(1 - y ^ 2) := by
  have hs_pos : 0 < √(1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have ht := Real.tanh_artanh hy; rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_artanh hy] at ht
  field_simp [hs_pos.ne'] at ht ⊢; linarith

/-- Family III `G` evaluated at `u_rep(x) = -artanh(x⁻¹) + c` on `domainExtPos`. -/
theorem familyIIIG_neg_artanh_inv_pos (b c : ℝ) {x : ℝ} (hx : x ∈ domainExtPos) :
    familyIIIG (fun t ↦ -Real.artanh t⁻¹ + c) (-b) c x = b * √(x ^ 2 - 1) := by
  have hx_ext := domainExtPos_subset_domainExt hx; have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [familyIIIG_apply, add_sub_cancel_right, Real.sinh_neg,
    sinh_artanh_of_mem_Ioo (inv_mem_Ioo_of_mem_domainExt hx_ext),
    show √(1 - x⁻¹ ^ 2) = √(x ^ 2 - 1) / x by
      rw [show 1 - x⁻¹ ^ 2 = (x ^ 2 - 1) / x ^ 2 by field_simp [hx_pos.ne'],
        Real.sqrt_div (sq_sub_one_pos hx_ext).le, Real.sqrt_sq hx_pos.le], inv_neg]
  field_simp [hx_pos.ne', sqrt_sq_sub_one_ne hx_ext]

/-- Family III `G` evaluated at `u_rep(x) = -artanh(x⁻¹) + c` on `(-∞, -1)`. -/
theorem familyIIIG_neg_artanh_inv_neg (b c : ℝ) {x : ℝ} (hx : x < -1) :
    familyIIIG (fun t ↦ -Real.artanh t⁻¹ + c) b c x = b * √(x ^ 2 - 1) := by
  have hx_ext : x ∈ domainExt := by rw [mem_domainExt, abs_of_neg (by linarith)]; linarith
  have hx_neg : x < 0 := by linarith
  rw [familyIIIG_apply, add_sub_cancel_right, Real.sinh_neg,
    sinh_artanh_of_mem_Ioo (inv_mem_Ioo_of_mem_domainExt hx_ext),
    show √(1 - x⁻¹ ^ 2) = √(x ^ 2 - 1) / (-x) by
      rw [show 1 - x⁻¹ ^ 2 = (x ^ 2 - 1) / (-x) ^ 2 by field_simp [hx_neg.ne],
        Real.sqrt_div (sq_sub_one_pos hx_ext).le, Real.sqrt_sq (by linarith : 0 ≤ -x)], inv_neg]
  field_simp [hx_neg.ne, sqrt_sq_sub_one_ne hx_ext]

/-- Sharp repair for the exterior-domain coupled ODE on `domainExt`. -/
theorem isSo21CoupledODE_modelC_repaired (b : ℝ) :
    IsSo21CoupledODE modelCMass (fun x ↦ -x) (fun x ↦ b * √(x ^ 2 - 1)) domainExt where
  pos _ hx := modelCMass_pos hx
  hasDerivAt_F x hx := by
    rw [show √(modelCMass x) * (1 - (-x) ^ 2) = -1 by
      rw [sqrt_modelCMass_eq hx]; field_simp [(sq_sub_one_pos hx).ne']; ring]
    exact (hasDerivAt_id x).neg
  hasDerivAt_G x hx := by
    have hsne := sqrt_sq_sub_one_ne hx; have hsq := sq_sqrt_sq_sub_one hx
    convert (hasDerivAt_sqrt_sq_sub_one hx).const_mul b using 1
    rw [sqrt_modelCMass_eq hx]; generalize √(x ^ 2 - 1) = s at hsne hsq ⊢
    field_simp [hsne, (sq_sub_one_pos hx).ne']; rw [hsq]; ring

/-- Value of `so21Invariant` for the repaired exterior-domain solution. -/
theorem so21Invariant_modelC_repaired {b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ domainExt) :
    so21Invariant (fun t ↦ -t) (fun t ↦ b * √(t ^ 2 - 1)) x = 1 / b ^ 2 := by
  rw [so21Invariant_apply, neg_sq, mul_pow, sq_sqrt_sq_sub_one hx]
  field_simp [hb, (sq_sub_one_pos hx).ne']

/-- Closed form of `soPotential` for the repaired exterior-domain solution on `domainExt`. -/
theorem soPotential_modelC_repaired (b k : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    soPotential modelCMass (fun t ↦ -t) (fun t ↦ b * √(t ^ 2 - 1)) k x =
      modelCVsRepaired b k x := by
  rw [soPotential_eq_of_isSo21CoupledODE (isSo21CoupledODE_modelC_repaired b) k hx,
    modelCVsRepaired_apply, neg_sq, mul_pow, sq_sqrt_sq_sub_one hx]; ring

/-- The repaired and printed exterior potentials coincide identically at `k = 1 / 2`. -/
theorem modelCVsRepaired_half_eq_paper (b x : ℝ) :
    modelCVsRepaired b (1 / 2) x = modelCVsPaper b (1 / 2) x := by
  rw [modelCVsRepaired_apply, modelCVsPaper_apply]; ring

/-- Derivative of `modelCPotW b` on `domainExt`. -/
theorem hasDerivAt_modelCPotW (b : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    HasDerivAt (modelCPotW b) (b * x / √(x ^ 2 - 1)) x := by
  rw [modelCPotW_def]; convert (hasDerivAt_sqrt_sq_sub_one hx).const_mul b using 1; ring

private theorem modelCPotW_riccati_repaired_diff (b k : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    modelCPotW b x ^ 2 + modelCVf x * deriv (modelCPotW b) x - modelCVsRepaired b k x =
      (1 / 4 - k ^ 2) * (x ^ 2 - 1) + (1 - 2 * k) * b * x * √(x ^ 2 - 1) := by
  have hsne := sqrt_sq_sub_one_ne hx; have hsq := sq_sqrt_sq_sub_one hx
  rw [modelCPotW_apply, modelCVf_apply, modelCVsRepaired_apply, (hasDerivAt_modelCPotW b hx).deriv]
  generalize √(x ^ 2 - 1) = s at hsne hsq ⊢
  field_simp [hsne]; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq]; ring

private theorem modelCPotW_riccati_paper_diff (b k : ℝ) {x : ℝ} (hx : x ∈ domainExt) :
    modelCPotW b x ^ 2 + modelCVf x * deriv (modelCPotW b) x - modelCVsPaper b k x =
      (k ^ 2 - 1 / 4) * (x ^ 2 - 1) + (1 - 2 * k) * b * x * √(x ^ 2 - 1) := by
  have hr := modelCPotW_riccati_repaired_diff b k hx
  rw [modelCVsRepaired_apply] at hr; rw [modelCVsPaper_apply]; linarith

/-- At `k = 1 / 2`, `modelCPotW b` solves the Riccati equation for `modelCVsRepaired b (1 / 2)`. -/
theorem modelCPotW_riccati_half (b : ℝ) :
    riccatiPotentialEq modelCVf (modelCPotW b) (modelCVsRepaired b (1 / 2)) domainExt := by
  rw [riccatiPotentialEq_iff]; intro x hx
  have hd := modelCPotW_riccati_repaired_diff b (1 / 2) hx; ring_nf at hd; exact sub_eq_zero.mp hd

/-- At `k = 1 / 2`, `modelCPotW b` solves the Riccati equation for `modelCVsPaper b (1 / 2)`. -/
theorem modelCPotW_riccati_paper_half (b : ℝ) :
    riccatiPotentialEq modelCVf (modelCPotW b) (modelCVsPaper b (1 / 2)) domainExt := by
  rw [riccatiPotentialEq_iff]; intro x hx; rw [← modelCVsRepaired_half_eq_paper]
  exact (riccatiPotentialEq_iff _ _ _ _).mp (modelCPotW_riccati_half b) x hx

private theorem modelCPotW_riccati_mp {b k c : ℝ} (hb : b ≠ 0) {V : ℝ → ℝ}
    (hdiff : ∀ x ∈ domainExt, modelCPotW b x ^ 2 + modelCVf x * deriv (modelCPotW b) x - V x =
      c * (x ^ 2 - 1) + (1 - 2 * k) * b * x * √(x ^ 2 - 1))
    (h : riccatiPotentialEq modelCVf (modelCPotW b) V domainExt) : k = 1 / 2 := by
  rw [riccatiPotentialEq_iff] at h
  have hd2 := hdiff 2 (by rw [mem_domainExt]; norm_num)
  have hdm2 := hdiff (-2) (by rw [mem_domainExt]; norm_num)
  rw [h 2 (by rw [mem_domainExt]; norm_num), sub_self] at hd2
  rw [h (-2) (by rw [mem_domainExt]; norm_num), sub_self] at hdm2; norm_num at hd2 hdm2
  have h0 : (1 - 2 * k) * (b * √3) = 0 := by linarith
  linarith [(mul_eq_zero.mp h0).resolve_right
    (mul_ne_zero hb (Real.sqrt_pos.mpr (by norm_num)).ne')]

/-- Riccati iff characterization for `modelCVsRepaired b k` (`b ≠ 0`). -/
theorem modelCPotW_riccati_iff {b : ℝ} (hb : b ≠ 0) (k : ℝ) :
    riccatiPotentialEq modelCVf (modelCPotW b) (modelCVsRepaired b k) domainExt ↔ k = 1 / 2 :=
  ⟨modelCPotW_riccati_mp hb (fun _ hx ↦ modelCPotW_riccati_repaired_diff b k hx),
    fun hk ↦ hk ▸ modelCPotW_riccati_half b⟩

/-- Riccati iff characterization for `modelCVsPaper b k` (`b ≠ 0`). -/
theorem modelCPotW_riccati_paper_iff {b : ℝ} (hb : b ≠ 0) (k : ℝ) :
    riccatiPotentialEq modelCVf (modelCPotW b) (modelCVsPaper b k) domainExt ↔ k = 1 / 2 :=
  ⟨modelCPotW_riccati_mp hb (fun _ hx ↦ modelCPotW_riccati_paper_diff b k hx),
    fun hk ↦ hk ▸ modelCPotW_riccati_paper_half b⟩

/-! ### Dirac correspondence and ladder wavefunctions -/

private theorem contDiffOn_modelCVf : ContDiffOn ℝ 2 modelCVf domainExt := by
  rw [modelCVf_def]; exact (contDiffOn_id.pow 2).sub contDiffOn_const
private theorem contDiffOn_modelCPotW (b : ℝ) : ContDiffOn ℝ 1 (modelCPotW b) domainExt := by
  rw [modelCPotW_def]; refine contDiffOn_const.mul fun x hx ↦ ?_
  exact (Real.contDiffAt_sqrt (sq_sub_one_pos hx).ne').comp_contDiffWithinAt x
    (((contDiffAt_id.pow 2).sub contDiffAt_const).contDiffWithinAt)
private theorem contDiffOn_modelCChi0 (b : ℝ) : ContDiffOn ℝ 2 (modelCChi0 b) domainExtPos := by
  rw [modelCChi0_def]
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn ?_)
  exact contDiffOn_const.mul fun x hx ↦ (Real.contDiffAt_arcosh hx).contDiffWithinAt

/-- Dirac-to-$\mathrm{so}(2, 1)$ correspondence for the exterior-domain LFV model. -/
theorem modelC_dirac_to_so21 {E A k b : ℝ} (hEA : E + A ≠ 0)
    (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) {χ : ℝ → ℂ} (hχ : ContDiffOn ℝ 2 χ domainExt) :
    let m : ℝ → ℝ := fun x ↦ A / (x ^ 2 - 1) ^ 2
    let ψp : ℝ → ℂ := fun t ↦ ((modelCMass t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t
    (∃ ψm : ℝ → ℂ, ContDiffOn ℝ 1 ψm domainExt ∧
        ∀ y ∈ domainExt,
          diracHamPDM modelCVf m (modelCPotW b) (fun t ↦ ![ψp t, ψm t]) y =
            (E : ℂ) • ![ψp y, ψm y]) ↔
      ∀ y ∈ domainExt,
        soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired b (1 / 2)) χ y =
          (soEnergy k : ℂ) * χ y := by
  intro m ψp
  have hRic : riccatiPotentialEq modelCVf (modelCPotW b)
      (soPotential modelCMass (fun t ↦ -t) (fun t ↦ b * √(t ^ 2 - 1)) (1 / 2)) domainExt :=
    (riccatiPotentialEq_iff _ _ _ _).mpr fun x hx ↦ by
      rw [soPotential_modelC_repaired b (1 / 2) hx]
      exact (riccatiPotentialEq_iff _ _ _ _).mp (modelCPotW_riccati_half b) x hx
  have hA : ∀ y ∈ domainExt, m y * modelCVf y ^ 2 = A := fun y hy ↦ by
    rw [modelCVf_apply]; exact div_mul_cancel₀ A (pow_ne_zero 2 (sq_sub_one_pos hy).ne')
  refine (dirac_to_so21_correspondence isOpen_domainExt (fun _ hy ↦ modelCVf_pos hy)
    contDiffOn_modelCVf (contDiffOn_modelCPotW b) (fun y _ ↦ modelCMass_eq_inv_sq_modelCVf y)
    hA hEA hE hRic hχ).trans ?_
  simp only [soInvSqrtSchrodingerOp_apply]
  exact ⟨fun h y hy ↦ by rw [← soPotential_modelC_repaired b (1 / 2) hy]; exact h y hy,
    fun h y hy ↦ by rw [soPotential_modelC_repaired b (1 / 2) hy]; exact h y hy⟩

/-- `modelCChi0` agrees with `ladderGroundState` at `k = 1 / 2`. -/
theorem modelCChi0_eq_ladderGroundState (b x : ℝ) :
    modelCChi0 b x =
      ladderGroundState (fun t ↦ b * √(t ^ 2 - 1)) (fun t ↦ b * Real.arcosh t) (1 / 2) x := by
  rw [modelCChi0_apply, ladderGroundState_apply, sub_self, Real.rpow_zero, one_mul]

/-- `modelCChi1Repaired` agrees with `ladderFirstExcitedRepaired` at `k = 1 / 2`. -/
theorem modelCChi1Repaired_eq_ladderFirstExcitedRepaired (b x : ℝ) :
    modelCChi1Repaired b x =
      ladderFirstExcitedRepaired (fun t ↦ -t) (fun t ↦ b * √(t ^ 2 - 1))
        (fun t ↦ b * Real.arcosh t) (1 / 2) x := by
  rw [modelCChi1Repaired_apply, ladderFirstExcitedRepaired_apply, sub_self, Real.rpow_zero,
    mul_one]; congr 1; ring

private theorem hasDerivAt_modelCChi0 (b : ℝ) {x : ℝ} (hx : x ∈ domainExtPos) :
    HasDerivAt (modelCChi0 b) ((modelCPotW b x / modelCVf x : ℂ) * modelCChi0 b x) x := by
  have hx_ext := domainExtPos_subset_domainExt hx; have hvf := sq_sub_one_pos hx_ext
  have hsne_c : (√(x ^ 2 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_sq_sub_one_ne hx_ext)
  have hexp : HasDerivAt (fun t ↦ Real.exp (b * Real.arcosh t))
      (b / √(x ^ 2 - 1) * Real.exp (b * Real.arcosh x)) x := by
    simpa only [mul_comm] using (hasDerivAt_b_arcosh b hx).exp
  rw [modelCChi0_def]; convert (by simpa only [Complex.ofReal_mul, Complex.ofReal_div] using
    hexp.ofReal_comp : HasDerivAt (fun t ↦ (Real.exp (b * Real.arcosh t) : ℂ))
      ((b / √(x ^ 2 - 1) : ℂ) * (Real.exp (b * Real.arcosh x) : ℂ)) x) using 2
  have hvf_c : ((x : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hvf.ne'
  rw [modelCPotW_apply, modelCVf_apply]; push_cast; field_simp [hsne_c]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hvf.le]; push_cast; field_simp [hvf_c]

/-- Threshold zero-mode Dirac eigenspinor `![M^{1/4} χ₀, 0]` on `domainExtPos`. -/
theorem modelC_dirac_threshold_zero_mode {A : ℝ} (hA_pos : 0 < A) (b : ℝ) :
    let m : ℝ → ℝ := fun x ↦ A / (x ^ 2 - 1) ^ 2
    let ψp : ℝ → ℂ := fun t ↦ ((modelCMass t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * modelCChi0 b t
    (∀ y ∈ domainExtPos,
      diracHamPDM modelCVf m (modelCPotW b) (fun t ↦ ![ψp t, 0]) y = (A : ℂ) • ![ψp y, 0]) ∧
      ∀ y ∈ domainExtPos,
        soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired b (1 / 2)) (modelCChi0 b) y = 0 := by
  intro m ψp
  have hRic : riccatiPotentialEq modelCVf (modelCPotW b) (modelCVsRepaired b (1 / 2))
      domainExtPos := (riccatiPotentialEq_iff _ _ _ _).mpr fun x hx ↦
    (riccatiPotentialEq_iff _ _ _ _).mp (modelCPotW_riccati_half b) x
      (domainExtPos_subset_domainExt hx)
  have hA : ∀ y ∈ domainExtPos, m y * modelCVf y ^ 2 = A := fun y hy ↦ by
    rw [modelCVf_apply]; exact div_mul_cancel₀ A
      (pow_ne_zero 2 (sq_sub_one_pos (domainExtPos_subset_domainExt hy)).ne')
  exact dirac_threshold_zero_mode isOpen_domainExtPos hA_pos
    (fun _ hy ↦ modelCVf_pos (domainExtPos_subset_domainExt hy))
    (contDiffOn_modelCVf.mono domainExtPos_subset_domainExt)
    ((contDiffOn_modelCPotW b).mono domainExtPos_subset_domainExt)
    (fun y _ ↦ modelCMass_eq_inv_sq_modelCVf y) hA hRic (contDiffOn_modelCChi0 b) fun y hy ↦
      dirac_threshold_hzm isOpen_domainExtPos
        (fun _ hz ↦ modelCVf_pos (domainExtPos_subset_domainExt hz))
        (fun z _ ↦ modelCMass_eq_inv_sq_modelCVf z) (fun z hz ↦ hasDerivAt_modelCChi0 b hz) hy

/-- `modelCChi0 b` solves the zero-energy inverse-square-root PDM Schr\"odinger equation. -/
theorem modelCChi0_eigenfunction (b : ℝ) {x : ℝ} (hx : x ∈ domainExtPos) :
    soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired b (1 / 2)) (modelCChi0 b) x = 0 :=
  (modelC_dirac_threshold_zero_mode zero_lt_one b).2 x hx

/-- Convergence of the exterior ground state as `x → +∞` for `b < 0`. -/
theorem modelCChi0_tendsto_zero {b : ℝ} (hb : b < 0) :
    Filter.Tendsto (fun x ↦ Real.exp (b * Real.arcosh x)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (modelCChi0 b) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun x ↦ Real.exp (b * Real.arcosh x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_arcosh_atTop.const_mul_atTop_of_neg hb)
  refine ⟨hreal, ?_⟩
  simpa only [modelCChi0_def, Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hreal

private theorem soInvSqrtSchrodingerOp_const_mul (M V : ℝ → ℝ) (c : ℂ) (χ : ℝ → ℂ) (x : ℝ) :
    soInvSqrtSchrodingerOp M V (fun t ↦ c * χ t) x = c * soInvSqrtSchrodingerOp M V χ x := by
  have h1 : deriv (fun t ↦ c * χ t) = fun t ↦ c * deriv χ t := by
    ext t; exact deriv_const_mul_field c
  have h2 : (fun t ↦ (√(M t) : ℂ)⁻¹ * (c * deriv χ t)) =
      fun t ↦ c * ((√(M t) : ℂ)⁻¹ * deriv χ t) := by ext t; exact mul_left_comm _ _ _
  rw [soInvSqrtSchrodingerOp_apply, soInvSqrtSchrodingerOp_apply, h1, h2, deriv_const_mul_field c]
  ring

private theorem soInvSqrtSchrodingerOp_modelC_exp {V P P' Q : ℝ → ℝ} {Q' b x : ℝ}
    (hx : x ∈ domainExtPos) (hP : ∀ y ∈ domainExtPos, HasDerivAt P (P' y) y)
    (hQ_eq : ∀ y ∈ domainExtPos, (y ^ 2 - 1) * (P' y + P y * (b / √(y ^ 2 - 1))) = Q y)
    (hQ : HasDerivAt Q Q' x) :
    soInvSqrtSchrodingerOp modelCMass V
        (fun t ↦ ((P t * Real.exp (b * Real.arcosh t) : ℝ) : ℂ)) x =
      (((-(x ^ 2 - 1) * (Q' + Q x * (b / √(x ^ 2 - 1))) + V x * P x) *
        Real.exp (b * Real.arcosh x) : ℝ) : ℂ) := by
  have hf1 : ∀ y ∈ domainExtPos, HasDerivAt (fun t ↦ P t * Real.exp (b * Real.arcosh t))
      ((P' y + P y * (b / √(y ^ 2 - 1))) * Real.exp (b * Real.arcosh y)) y := fun y hy ↦ by
    convert (hP y hy).fun_mul (hasDerivAt_b_arcosh b hy).exp using 1; ring
  have hg : ∀ y ∈ domainExtPos, (√(modelCMass y))⁻¹ *
      ((P' y + P y * (b / √(y ^ 2 - 1))) * Real.exp (b * Real.arcosh y)) =
      Q y * Real.exp (b * Real.arcosh y) := fun y hy ↦ by
    rw [sqrt_modelCMass_eq (domainExtPos_subset_domainExt hy), inv_inv, ← mul_assoc, hQ_eq y hy]
  rw [soInvSqrtSchrodingerOp_ofReal isOpen_domainExtPos hf1 hg hx
    (by convert hQ.fun_mul (hasDerivAt_b_arcosh b hx).exp using 1),
    sqrt_modelCMass_eq (domainExtPos_subset_domainExt hx), inv_inv]; congr 1; ring

private theorem modelCChi1Paper_two_val (V : ℝ → ℝ) :
    soInvSqrtSchrodingerOp modelCMass V (modelCChi1Paper (-1)) 2 =
      (((-(3 : ℝ) * ((2 / √3 - 1 / 2 + 1 / (√3 * 3)) +
          (√3 - 1 - (1 / 2) * (√3)⁻¹) * (-1 / √3)) +
        V 2 * ((-1 * √3 + 1) * (√3)⁻¹)) * Real.exp (-1 * Real.arcosh 2) : ℝ) : ℂ) := by
  let P : ℝ → ℝ := fun t ↦ (-1 * √(t ^ 2 - 1) + t / 2) * (√(t ^ 2 - 1))⁻¹
  let P' : ℝ → ℝ := fun t ↦ -(1 / 2) * (√(t ^ 2 - 1) * (t ^ 2 - 1))⁻¹
  let Q : ℝ → ℝ := fun t ↦ √(t ^ 2 - 1) - t / 2 - (1 / 2) * (√(t ^ 2 - 1))⁻¹
  have hP : ∀ y ∈ domainExtPos, HasDerivAt P (P' y) y := fun y hy ↦ by
    have hy_ext := domainExtPos_subset_domainExt hy
    have hvf := sq_sub_one_pos hy_ext; have hys := sqrt_sq_sub_one_ne hy_ext
    have hev : P =ᶠ[𝓝 y] fun t ↦ -1 + (t / 2) * (√(t ^ 2 - 1))⁻¹ := by
      filter_upwards [isOpen_domainExtPos.mem_nhds hy] with t ht
      dsimp only [P]; field_simp [sqrt_sq_sub_one_ne (domainExtPos_subset_domainExt ht)]
    refine (((((hasDerivAt_id' y).div_const 2).fun_mul
      (hasDerivAt_inv_sqrt_sq_sub_one hy_ext)).const_add (-1)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [P']; generalize √(y ^ 2 - 1) = s at hys ⊢; field_simp [hys, hvf.ne']; ring
  have hQ_eq : ∀ y ∈ domainExtPos,
      (y ^ 2 - 1) * (P' y + P y * (-1 / √(y ^ 2 - 1))) = Q y := fun y hy ↦ by
    have hy_ext := domainExtPos_subset_domainExt hy
    have hvf := sq_sub_one_pos hy_ext; have hys := sqrt_sq_sub_one_ne hy_ext
    have hys2 := sq_sqrt_sq_sub_one hy_ext
    dsimp only [P, P', Q]; generalize √(y ^ 2 - 1) = s at hys hys2 ⊢
    field_simp [hys, hvf.ne']; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hys2]; ring
  have h2_mem : (2 : ℝ) ∈ domainExtPos := by rw [mem_domainExtPos]; norm_num
  have h2_ext := domainExtPos_subset_domainExt h2_mem
  have hQ2 : HasDerivAt Q (2 / √3 - 1 / 2 + 1 / (√3 * 3)) 2 := by
    have h1 : HasDerivAt (fun t ↦ √(t ^ 2 - 1)) (2 / √3) 2 := by
      convert hasDerivAt_sqrt_sq_sub_one h2_ext using 1; norm_num
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * (√(t ^ 2 - 1))⁻¹) (-(1 / (√3 * 3))) 2 := by
      convert (hasDerivAt_inv_sqrt_sq_sub_one h2_ext).const_mul (1 / 2) using 1; norm_num; ring
    convert (h1.fun_sub ((hasDerivAt_id' 2).div_const 2)).fun_sub h3 using 1; ring
  have hchi : modelCChi1Paper (-1) =
      fun t ↦ ((P t * Real.exp (-1 * Real.arcosh t) : ℝ) : ℂ) := by ext t; rfl
  rw [hchi, soInvSqrtSchrodingerOp_modelC_exp h2_mem hP hQ_eq hQ2]; dsimp only [P, Q]; norm_num

/-- Printed-formula disproof for `modelCChi1Paper` at `b = -1` and `x = 2`. -/
theorem modelCChi1Paper_not_eigenfunction :
    (soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired (-1) (3 / 2))
          (modelCChi1Paper (-1)) 2 ≠ (soEnergy (1 / 2) : ℂ) * modelCChi1Paper (-1) 2 ∧
      soInvSqrtSchrodingerOp modelCMass (modelCVsPaper (-1) (3 / 2))
          (modelCChi1Paper (-1)) 2 ≠ (soEnergy (1 / 2) : ℂ) * modelCChi1Paper (-1) 2) ∧
      ∀ c : ℂ, c ≠ 0 →
        soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired (-1) (3 / 2))
            (fun t ↦ c * modelCChi1Paper (-1) t) 2 ≠
          (soEnergy (1 / 2) : ℂ) * (c * modelCChi1Paper (-1) 2) ∧
        soInvSqrtSchrodingerOp modelCMass (modelCVsPaper (-1) (3 / 2))
            (fun t ↦ c * modelCChi1Paper (-1) t) 2 ≠
          (soEnergy (1 / 2) : ℂ) * (c * modelCChi1Paper (-1) 2) := by
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE0 : soEnergy (1 / 2) = 0 := by rw [soEnergy_apply]; norm_num
  have hrep : soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired (-1) (3 / 2))
      (modelCChi1Paper (-1)) 2 ≠ 0 := by
    rw [modelCChi1Paper_two_val, ne_eq, Complex.ofReal_eq_zero]
    refine mul_ne_zero ?_ (Real.exp_pos _).ne'
    have hval : -(3 : ℝ) * ((2 / √3 - 1 / 2 + 1 / (√3 * 3)) +
        (√3 - 1 - (1 / 2) * (√3)⁻¹) * (-1 / √3)) +
        modelCVsRepaired (-1) (3 / 2) 2 * ((-1 * √3 + 1) * (√3)⁻¹) = -11 + 17 / √3 := by
      rw [modelCVsRepaired_apply]; norm_num; generalize √3 = s at hs3 hsq3 ⊢
      field_simp [hs3.ne']; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq3]; ring
    rw [hval]; have hlt : 17 < 11 * √3 := by
      by_contra! hle; have hsq := pow_le_pow_left₀ (by positivity) hle 2
      rw [mul_pow, hsq3] at hsq; norm_num at hsq
    exact (show -11 + 17 / √3 < 0 by linarith [(div_lt_iff₀ hs3).mpr hlt]).ne
  have hpap : soInvSqrtSchrodingerOp modelCMass (modelCVsPaper (-1) (3 / 2))
      (modelCChi1Paper (-1)) 2 ≠ 0 := by
    rw [modelCChi1Paper_two_val, ne_eq, Complex.ofReal_eq_zero]
    refine mul_ne_zero ?_ (Real.exp_pos _).ne'
    have hval : -(3 : ℝ) * ((2 / √3 - 1 / 2 + 1 / (√3 * 3)) +
        (√3 - 1 - (1 / 2) * (√3)⁻¹) * (-1 / √3)) +
        modelCVsPaper (-1) (3 / 2) 2 * ((-1 * √3 + 1) * (√3)⁻¹) = 1 + 5 / √3 := by
      rw [modelCVsPaper_apply]; norm_num; generalize √3 = s at hs3 hsq3 ⊢
      field_simp [hs3.ne']; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq3]; ring
    rw [hval]; positivity
  refine ⟨⟨?_, ?_⟩, fun c hc ↦ ⟨?_, ?_⟩⟩
  · simpa only [hE0, Complex.ofReal_zero, zero_mul] using hrep
  · simpa only [hE0, Complex.ofReal_zero, zero_mul] using hpap
  · rw [soInvSqrtSchrodingerOp_const_mul, hE0, Complex.ofReal_zero, zero_mul]
    exact mul_ne_zero hc hrep
  · rw [soInvSqrtSchrodingerOp_const_mul, hE0, Complex.ofReal_zero, zero_mul]
    exact mul_ne_zero hc hpap

/-- Sharp repair for the exterior-domain first excited state on `domainExtPos`. -/
theorem modelCChi1Repaired_eigenfunction (b : ℝ) {x : ℝ} (hx : x ∈ domainExtPos) :
    soInvSqrtSchrodingerOp modelCMass (modelCVsRepaired b (3 / 2))
      (modelCChi1Repaired b) x = 0 := by
  have hx_ext := domainExtPos_subset_domainExt hx
  let P : ℝ → ℝ := fun t ↦ b * √(t ^ 2 - 1) + t / 2
  let P' : ℝ → ℝ := fun t ↦ b * t / √(t ^ 2 - 1) + 1 / 2
  let Q : ℝ → ℝ := fun t ↦ (b ^ 2 + 1 / 2) * (t ^ 2 - 1) + (3 / 2) * b * t * √(t ^ 2 - 1)
  have hP : ∀ y ∈ domainExtPos, HasDerivAt P (P' y) y := fun y hy ↦ by
    convert ((hasDerivAt_sqrt_sq_sub_one (domainExtPos_subset_domainExt hy)).const_mul b).fun_add
      ((hasDerivAt_id' y).div_const 2) using 1; dsimp only [P']; ring
  have hQ_eq : ∀ y ∈ domainExtPos,
      (y ^ 2 - 1) * (P' y + P y * (b / √(y ^ 2 - 1))) = Q y := fun y hy ↦ by
    have hy_ext := domainExtPos_subset_domainExt hy
    have hys := sqrt_sq_sub_one_ne hy_ext; have hys2 := sq_sqrt_sq_sub_one hy_ext
    dsimp only [P, P', Q]; generalize √(y ^ 2 - 1) = s at hys hys2 ⊢
    field_simp [hys]; ring_nf; rw [hys2]; ring
  have hQ : HasDerivAt Q ((b ^ 2 + 1 / 2) * (2 * x) +
      ((3 / 2) * b * √(x ^ 2 - 1) + (3 / 2) * b * x * (x / √(x ^ 2 - 1)))) x := by
    convert ((hasDerivAt_sq_sub_one x).const_mul (b ^ 2 + 1 / 2)).fun_add
      (((hasDerivAt_id' x).const_mul ((3 / 2) * b)).fun_mul
        (hasDerivAt_sqrt_sq_sub_one hx_ext)) using 1
    ring
  have hchi : modelCChi1Repaired b =
      fun t ↦ ((P t * Real.exp (b * Real.arcosh t) : ℝ) : ℂ) := by ext t; rfl
  rw [hchi, soInvSqrtSchrodingerOp_modelC_exp hx hP hQ_eq hQ, modelCVsRepaired_apply]
  have hsne := sqrt_sq_sub_one_ne hx_ext; have hsq := sq_sqrt_sq_sub_one hx_ext
  have halg : -(x ^ 2 - 1) * (((b ^ 2 + 1 / 2) * (2 * x) +
        ((3 / 2) * b * √(x ^ 2 - 1) + (3 / 2) * b * x * (x / √(x ^ 2 - 1)))) +
        Q x * (b / √(x ^ 2 - 1))) +
      ((-1 / 4 + (3 / 2) ^ 2 + b ^ 2) * (x ^ 2 - 1) + 2 * (3 / 2) * b * x * √(x ^ 2 - 1)) *
        P x = 0 := by
    dsimp only [P, Q]; generalize √(x ^ 2 - 1) = s at hsne hsq ⊢
    field_simp [hsne]; ring_nf; rw [show s ^ 3 = s ^ 2 * s by ring, hsq]; ring
  rw [halg, zero_mul, Complex.ofReal_zero]

private theorem sqrt_sq_sub_one_le {x : ℝ} (hx : 1 ≤ x) : √(x ^ 2 - 1) ≤ x := by
  have h := Real.sqrt_le_sqrt (show x ^ 2 - 1 ≤ x ^ 2 by linarith)
  rwa [Real.sqrt_sq (zero_le_one.trans hx)] at h

/-- Asymptotic decay of `modelCChi1Repaired b` as `x → +∞` for `b < -1`. -/
theorem modelCChi1Repaired_tendsto_zero {b : ℝ} (hb : b < -1) :
    Filter.Tendsto (modelCChi1Repaired b) Filter.atTop (nhds 0) := by
  let f : ℝ → ℝ := fun x ↦ (b * √(x ^ 2 - 1) + x / 2) * Real.exp (b * Real.arcosh x)
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (-b + 1) * Real.exp ((b + 1) * Real.arcosh x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hsq_le := sqrt_sq_sub_one_le hx
      have habs : |b * √(x ^ 2 - 1) + x / 2| ≤ (-b + 1) * x := by
        rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (x ^ 2 - 1)]
      have hexp_neg_le : x * Real.exp (-Real.arcosh x) ≤ 1 := by
        rw [Real.exp_neg_arcosh hx]
        nlinarith [Real.sq_sqrt (show 0 ≤ x ^ 2 - 1 by nlinarith), Real.sqrt_nonneg (x ^ 2 - 1)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show Real.exp (b * Real.arcosh x) =
          Real.exp ((b + 1) * Real.arcosh x) * Real.exp (-Real.arcosh x) by
          rw [← Real.exp_add]; congr 1; ring]
      calc |b * √(x ^ 2 - 1) + x / 2| *
              (Real.exp ((b + 1) * Real.arcosh x) * Real.exp (-Real.arcosh x))
          ≤ ((-b + 1) * x) *
              (Real.exp ((b + 1) * Real.arcosh x) * Real.exp (-Real.arcosh x)) := by gcongr
        _ = (-b + 1) * (x * Real.exp (-Real.arcosh x)) * Real.exp ((b + 1) * Real.arcosh x) := by
            ring
        _ ≤ (-b + 1) * 1 * Real.exp ((b + 1) * Real.arcosh x) := by gcongr; linarith
        _ = (-b + 1) * Real.exp ((b + 1) * Real.arcosh x) := by ring
    · simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp
          (Real.tendsto_arcosh_atTop.const_mul_atTop_of_neg (by linarith : b + 1 < 0)))
  simpa only [modelCChi1Repaired_def, f, Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hf_tend

/-- Sharpness of `b < -1` for decay: at `b = -1`, `modelCChi1Repaired (-1) x → -1 / 4` as
`x → +∞`. -/
theorem modelCChi1Repaired_tendsto_neg_quarter :
    Filter.Tendsto (modelCChi1Repaired (-1)) Filter.atTop (nhds (-(1 / 4 : ℂ))) := by
  let g : ℝ → ℝ := fun x ↦ (3 / 2) * (1 + √(1 - (x ^ 2)⁻¹))⁻¹ - 1
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds (-(1 / 4 : ℝ))) := by
    have hx2 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hinv : Filter.Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hx2
    have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - (x ^ 2)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hsqrt : Filter.Tendsto (fun x : ℝ ↦ √(1 - (x ^ 2)⁻¹))
        Filter.atTop (nhds √(1 - 0)) :=
      (Real.continuous_sqrt.tendsto _).comp hsub
    have hadd : Filter.Tendsto (fun x : ℝ ↦ 1 + √(1 - (x ^ 2)⁻¹))
        Filter.atTop (nhds (1 + √(1 - 0))) :=
      tendsto_const_nhds.add hsqrt
    have hdiv : Filter.Tendsto (fun x : ℝ ↦ (1 + √(1 - (x ^ 2)⁻¹))⁻¹)
        Filter.atTop (nhds (1 + √(1 - 0))⁻¹) :=
      hadd.inv₀ (by norm_num)
    have hmul : Filter.Tendsto g Filter.atTop
        (nhds ((3 / 2) * (1 + √(1 - (0 : ℝ)))⁻¹ - 1)) :=
      (tendsto_const_nhds.mul hdiv).sub tendsto_const_nhds
    simpa only [sub_zero, Real.sqrt_one, show (3 / 2 : ℝ) * (1 + 1)⁻¹ - 1 = -(1 / 4) by norm_num]
      using hmul
  have hf_eq : (fun x : ℝ ↦ (-1 * √(x ^ 2 - 1) + x / 2) * Real.exp (-1 * Real.arcosh x)) =ᶠ[
      Filter.atTop] g := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hvf : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hxs_pos : 0 < x + √(x ^ 2 - 1) := by positivity
    have hinv_xs : x - √(x ^ 2 - 1) = (x + √(x ^ 2 - 1))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      calc (x + √(x ^ 2 - 1)) * (x - √(x ^ 2 - 1))
          = x ^ 2 - √(x ^ 2 - 1) ^ 2 := by ring
        _ = x ^ 2 - (x ^ 2 - 1) := by rw [Real.sq_sqrt hvf]
        _ = 1 := by ring
    have hsqrt_div : √(1 - (x ^ 2)⁻¹) = √(x ^ 2 - 1) / x := by
      rw [show 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 by field_simp [hx0.ne'],
        Real.sqrt_div hvf, Real.sqrt_sq hx0.le]
    have hexp : Real.exp (-1 * Real.arcosh x) = x - √(x ^ 2 - 1) := by
      rw [neg_one_mul, Real.exp_neg_arcosh hx.le]
    dsimp only [g]
    rw [hexp, hsqrt_div, show 1 + √(x ^ 2 - 1) / x = (x + √(x ^ 2 - 1)) / x by
      field_simp [hx0.ne'], inv_div,
      show -1 * √(x ^ 2 - 1) + x / 2 = (3 / 2) * x - (x + √(x ^ 2 - 1)) by ring,
      sub_mul, hinv_xs, mul_inv_cancel₀ hxs_pos.ne']
    ring
  have hf_lim : Filter.Tendsto
      (fun x : ℝ ↦ (-1 * √(x ^ 2 - 1) + x / 2) * Real.exp (-1 * Real.arcosh x))
      Filter.atTop (nhds (-(1 / 4 : ℝ))) :=
    hg_lim.congr' hf_eq.symm
  simpa only [modelCChi1Repaired_def, Function.comp_def, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.continuous_ofReal.tendsto (-(1 / 4 : ℝ))).comp hf_lim

/-- Divergence of `‖modelCChi1Repaired b x‖` as `x → +∞` for `-1 < b < 0` with `b ≠ -1 / 2`. -/
theorem modelCChi1Repaired_norm_tendsto_atTop {b : ℝ} (hb1 : -1 < b) (hb0 : b < 0)
    (hbh : b ≠ -1 / 2) :
    Filter.Tendsto (fun x ↦ ‖modelCChi1Repaired b x‖) Filter.atTop Filter.atTop := by
  have hb_ne : b + 1 / 2 ≠ 0 := fun h ↦ hbh (by linarith)
  let c1 : ℝ := |b + 1 / 2| / 2
  have hc1 : 0 < c1 := by positivity
  let C : ℝ := c1 * (2 : ℝ) ^ b
  have hC : 0 < C := mul_pos hc1 (Real.rpow_pos_of_pos two_pos b)
  have hpow_lim : Filter.Tendsto (fun x : ℝ ↦ C * x ^ (b + 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < b + 1)).const_mul_atTop hC
  refine tendsto_atTop_mono' Filter.atTop ?_ hpow_lim
  filter_upwards [eventually_ge_atTop (max 1 (|b| / c1))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hbc : |b| ≤ c1 * x := by
    have hdiv := (div_le_iff₀ hc1).mp (le_trans (le_max_right _ _) hx)
    linarith
  have hsq_le : √(x ^ 2 - 1) ≤ x := sqrt_sq_sub_one_le hx1
  have hsq_ge : x - 1 ≤ √(x ^ 2 - 1) := by
    have h := Real.sqrt_le_sqrt (show (x - 1) ^ 2 ≤ x ^ 2 - 1 by nlinarith)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ x - 1)] at h
  have habs_diff : |x - √(x ^ 2 - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin : c1 * x ≤ |b * √(x ^ 2 - 1) + x / 2| := by
    have htri : |(b + 1 / 2) * x| ≤ |b * √(x ^ 2 - 1) + x / 2| + |b * (x - √(x ^ 2 - 1))| := by
      rw [show (b + 1 / 2) * x = (b * √(x ^ 2 - 1) + x / 2) + b * (x - √(x ^ 2 - 1)) by ring]
      exact abs_add_le _ _
    have hprod1 : |(b + 1 / 2) * x| = 2 * c1 * x := by
      rw [abs_mul, abs_of_pos hx0]; dsimp only [c1]; ring
    have hprod2 : |b * (x - √(x ^ 2 - 1))| ≤ c1 * x := by
      rw [abs_mul]
      calc |b| * |x - √(x ^ 2 - 1)| ≤ |b| * 1 := by gcongr
        _ = |b| := mul_one _
        _ ≤ c1 * x := hbc
    linarith
  have hexp_ge : (2 : ℝ) ^ b * x ^ b ≤ Real.exp (b * Real.arcosh x) := by
    have hexp_eq : Real.exp (b * Real.arcosh x) = (x + √(x ^ 2 - 1)) ^ b := by
      rw [← Real.exp_arcosh hx1, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    rw [hexp_eq, ← Real.mul_rpow (by norm_num) hx0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hb0.le
  rw [modelCChi1Repaired_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc C * x ^ (b + 1)
      = (c1 * (2 : ℝ) ^ b) * (x ^ b * x) := by
        dsimp only [C]; rw [Real.rpow_add hx0 b 1, Real.rpow_one]
    _ = (c1 * x) * ((2 : ℝ) ^ b * x ^ b) := by ring
    _ ≤ |b * √(x ^ 2 - 1) + x / 2| * Real.exp (b * Real.arcosh x) :=
        mul_le_mul hlin hexp_ge (by positivity) (by positivity)

/-- Decay of `modelCChi1Repaired (-1 / 2) x` to `0` as `x → +∞` at the isolated cancellation
point `b = -1 / 2`, where `(-1 / 2) * √(x^2 - 1) + x / 2 = (1 / 2) * exp(-arcosh x)`. -/
theorem modelCChi1Repaired_neg_half_tendsto_zero :
    Filter.Tendsto (modelCChi1Repaired (-1 / 2)) Filter.atTop (nhds 0) := by
  have hf_eq : (fun x : ℝ ↦
      (-(1 / 2 : ℝ) * √(x ^ 2 - 1) + x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.arcosh x)) =ᶠ[
      Filter.atTop] fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * Real.arcosh x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hexp : Real.exp (-Real.arcosh x) = x - √(x ^ 2 - 1) := Real.exp_neg_arcosh hx
    calc (-(1 / 2 : ℝ) * √(x ^ 2 - 1) + x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.arcosh x)
        = (1 / 2 : ℝ) * (x - √(x ^ 2 - 1)) * Real.exp (-(1 / 2 : ℝ) * Real.arcosh x) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-Real.arcosh x) *
            Real.exp (-(1 / 2 : ℝ) * Real.arcosh x)) := by rw [hexp]; ring
      _ = (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * Real.arcosh x) := by
          rw [← Real.exp_add]; congr 2; ring
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * Real.arcosh x))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp
        (Real.tendsto_arcosh_atTop.const_mul_atTop_of_neg (by norm_num : -(3 / 2 : ℝ) < 0)))
  have hf_lim : Filter.Tendsto
      (fun x : ℝ ↦
        (-(1 / 2 : ℝ) * √(x ^ 2 - 1) + x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.arcosh x))
      Filter.atTop (nhds 0) := hlim.congr' hf_eq.symm
  simpa only [modelCChi1Repaired_def, Function.comp_def, Complex.ofReal_zero, neg_div] using
    (Complex.continuous_ofReal.tendsto 0).comp hf_lim

/-! ### Qualitative branch profiles and mass-function symmetry/asymptotic checks -/

/-- Endpoint vanishing of `modelCVsPaper b (1 / 2)` at `x = ±1`. -/
theorem modelCVsPaper_half_endpoints (b : ℝ) :
    modelCVsPaper b (1 / 2) (-1) = 0 ∧ modelCVsPaper b (1 / 2) 1 = 0 := by
  simp only [modelCVsPaper_apply]; norm_num

private theorem modelCVsPaper_half_factor (b x : ℝ) (hx : 0 ≤ x ^ 2 - 1) :
    modelCVsPaper b (1 / 2) x = b * √(x ^ 2 - 1) * (b * √(x ^ 2 - 1) + x) := by
  rw [modelCVsPaper_apply]; nlinarith [Real.sq_sqrt hx]

/-- Left-branch positivity of `modelCVsPaper b (1 / 2)` for `b < 0` and `x < -1`. -/
theorem modelCVsPaper_half_neg_branch {b : ℝ} (hb : b < 0) {x : ℝ} (hx : x < -1) :
    0 < modelCVsPaper b (1 / 2) x := by
  have hvf : 0 < x ^ 2 - 1 := by nlinarith
  have hbn : b * √(x ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le (Real.sqrt_nonneg _)
  rw [modelCVsPaper_half_factor b x hvf.le]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb (Real.sqrt_pos.mpr hvf)) (by linarith)

/-- Right-branch negativity for `-1 ≤ b < 0` and `1 < x`. -/
theorem modelCVsPaper_half_pos_branch_small {b : ℝ} (hb1 : -1 ≤ b) (hb0 : b < 0) {x : ℝ}
    (hx : 1 < x) : modelCVsPaper b (1 / 2) x < 0 := by
  have hvf : 0 < x ^ 2 - 1 := by nlinarith
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith
  have hsq_lt := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg b) hvf.le)
    (show b ^ 2 * (x ^ 2 - 1) < x ^ 2 by nlinarith)
  rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq (by linarith : 0 ≤ x),
    Real.sqrt_sq_eq_abs, abs_of_neg hb0] at hsq_lt
  rw [modelCVsPaper_half_factor b x hvf.le]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb0 (Real.sqrt_pos.mpr hvf)) (by linarith)

/-- Asymptotic divergence to `-∞` along the right branch for `-1 < b < 0`. -/
theorem modelCVsPaper_half_pos_branch_small_tendsto_atBot {b : ℝ} (hb1 : -1 < b) (hb0 : b < 0) :
    Filter.Tendsto (modelCVsPaper b (1 / 2)) Filter.atTop Filter.atBot := by
  have hc_neg : (b ^ 2 + b) / 2 < 0 := by nlinarith
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ -b ^ 2) Filter.atTop (nhds (-b ^ 2)) :=
    tendsto_const_nhds
  have hquad : Filter.Tendsto (fun x : ℝ ↦ (b ^ 2 + b) / 2 * x ^ 2 - b ^ 2)
      Filter.atTop Filter.atBot := by
    simpa only [sub_eq_add_neg] using
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
        hc_neg).atBot_add hconst
  refine tendsto_atBot_mono' Filter.atTop ?_ hquad
  filter_upwards [eventually_ge_atTop (max 1 (b / ((b ^ 2 + b) / 2)))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hcx_le : ((b ^ 2 + b) / 2) * x ≤ b := by
    have hmul := mul_le_mul_of_nonpos_left (le_trans (le_max_right _ _) hx) hc_neg.le
    rwa [mul_div_cancel₀ _ hc_neg.ne] at hmul
  have hsq_ge : x - 1 ≤ √(x ^ 2 - 1) := by
    have h := Real.sqrt_le_sqrt (show (x - 1) ^ 2 ≤ x ^ 2 - 1 by nlinarith)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ x - 1)] at h
  have hmul_le : b * x * √(x ^ 2 - 1) ≤ b * x * (x - 1) :=
    mul_le_mul_of_nonpos_left hsq_ge (mul_nonpos_of_nonpos_of_nonneg hb0.le (by linarith))
  rw [modelCVsPaper_apply]; nlinarith [hmul_le]

/-- Right-branch sign-change profile for large negative `b` (`b < -1`). -/
theorem modelCVsPaper_half_pos_branch_large_profile {b : ℝ} (hb : b < -1) :
    let x0 : ℝ := |b| / √(b ^ 2 - 1)
    1 < x0 ∧ modelCVsPaper b (1 / 2) x0 = 0 ∧
      (∀ x ∈ Set.Ioo 1 x0, modelCVsPaper b (1 / 2) x < 0) ∧
      (∀ x ∈ Set.Ioi x0, 0 < modelCVsPaper b (1 / 2) x) := by
  intro x0
  have hb_neg : b < 0 := by linarith
  have hb_sq : 0 < b ^ 2 - 1 := by nlinarith
  have hx0_gt1 : 1 < x0 := by
    dsimp only [x0]
    rw [one_lt_div (Real.sqrt_pos.mpr hb_sq), abs_of_neg hb_neg,
      ← Real.sqrt_sq (by linarith : 0 ≤ -b)]
    exact Real.sqrt_lt_sqrt hb_sq.le (by linarith)
  have hx0_sq : x0 ^ 2 = b ^ 2 / (b ^ 2 - 1) := by
    dsimp only [x0]; rw [div_pow, sq_abs, Real.sq_sqrt hb_sq.le]
  refine ⟨hx0_gt1, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0_sub1 : x0 ^ 2 - 1 = (b ^ 2 - 1)⁻¹ := by rw [hx0_sq]; field_simp [hb_sq.ne']; ring
    rw [modelCVsPaper_half_factor b x0 (by nlinarith [hx0_gt1]), hx0_sub1, Real.sqrt_inv]
    dsimp only [x0]; rw [abs_of_neg hb_neg]; ring
  · have hvf : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have hxsq : x ^ 2 < x0 ^ 2 := sq_lt_sq' (by linarith [hx_pos, hx0_gt1]) hx.2
    have hsq_lt := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg b) hvf.le)
      (by rw [hx0_sq, lt_div_iff₀ hb_sq] at hxsq; linarith : b ^ 2 * (x ^ 2 - 1) < x ^ 2)
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hx_pos.le, Real.sqrt_sq_eq_abs,
      abs_of_neg hb_neg] at hsq_lt
    rw [modelCVsPaper_half_factor b x hvf.le]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb_neg (Real.sqrt_pos.mpr hvf)) (by linarith)
  · have hx1 : 1 < x := lt_trans hx0_gt1 hx
    have hvf : 0 < x ^ 2 - 1 := by nlinarith
    have hxsq : x0 ^ 2 < x ^ 2 := sq_lt_sq' (by linarith [zero_lt_one.trans hx0_gt1]) hx
    have hsq_lt := Real.sqrt_lt_sqrt (sq_nonneg x)
      (by rw [hx0_sq, div_lt_iff₀ hb_sq] at hxsq; linarith : x ^ 2 < b ^ 2 * (x ^ 2 - 1))
    rw [Real.sqrt_sq (by linarith : 0 ≤ x), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs,
      abs_of_neg hb_neg] at hsq_lt
    rw [modelCVsPaper_half_factor b x hvf.le]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb_neg (Real.sqrt_pos.mpr hvf)) (by linarith)

/-- Asymptotic growth to `+∞` along the right branch when `b < -1`. -/
theorem modelCVsPaper_half_tendsto_atTop {b : ℝ} (hb : b < -1) :
    Filter.Tendsto (modelCVsPaper b (1 / 2)) Filter.atTop Filter.atTop := by
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ -b ^ 2) Filter.atTop (nhds (-b ^ 2)) :=
    tendsto_const_nhds
  have hquad : Filter.Tendsto (fun x : ℝ ↦ (b ^ 2 + b) * x ^ 2 - b ^ 2)
      Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by nlinarith : 0 < b ^ 2 + b)).atTop_add hconst
  refine tendsto_atTop_mono' Filter.atTop ?_ hquad
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hmul : b * x * x ≤ b * x * √(x ^ 2 - 1) :=
    mul_le_mul_of_nonpos_left (sqrt_sq_sub_one_le hx)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [modelCVsPaper_apply]; nlinarith [hmul]

/-- Asymptotic growth to `+∞` along the left branch (`x → -∞`) for all `b < 0`. -/
theorem modelCVsPaper_half_tendsto_atTop_atBot {b : ℝ} (hb : b < 0) :
    Filter.Tendsto (modelCVsPaper b (1 / 2)) Filter.atBot Filter.atTop := by
  have hx2 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atBot Filter.atTop := by
    have hp : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    simpa only [Function.comp_def, neg_sq] using hp.comp tendsto_neg_atBot_atTop
  have hx2_sub : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 - 1) Filter.atBot Filter.atTop := by
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) Filter.atBot (nhds (-1)) :=
      tendsto_const_nhds
    simpa only [sub_eq_add_neg] using hx2.atTop_add hconst
  have hquad : Filter.Tendsto (fun x : ℝ ↦ b ^ 2 * (x ^ 2 - 1)) Filter.atBot Filter.atTop :=
    hx2_sub.const_mul_atTop (sq_pos_of_neg hb)
  refine tendsto_atTop_mono' Filter.atBot ?_ hquad
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have hprod : 0 ≤ b * x * √(x ^ 2 - 1) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hb.le (by linarith)) (Real.sqrt_nonneg _)
  rw [modelCVsPaper_apply]
  have hid : (1 / 4 - (1 / 2 : ℝ) ^ 2 + b ^ 2) * (x ^ 2 - 1) +
      2 * (1 / 2) * b * x * √(x ^ 2 - 1) =
      b ^ 2 * (x ^ 2 - 1) + b * x * √(x ^ 2 - 1) := by ring
  linarith

/-- Characterization of the denominator zeros of `modelCMass` at `x = ±1`. -/
theorem modelCMass_denom_eq_zero_iff (x : ℝ) : (x ^ 2 - 1) ^ 2 = 0 ↔ x = 1 ∨ x = -1 := by
  rw [sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]

private theorem modelCMass_tendsto_atTop_of_sq_eq_one {x₀ : ℝ} (hx₀ : x₀ ^ 2 = 1) :
    Filter.Tendsto modelCMass (𝓝[≠] x₀) Filter.atTop := by
  have hcont : Continuous fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 := by fun_prop
  have ht0 : Filter.Tendsto (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (𝓝[≠] x₀) (nhds 0) := by
    have h0 : (x₀ ^ 2 - 1) ^ 2 = 0 := by rw [hx₀, sub_self, zero_pow (by norm_num)]
    simpa only [h0] using (hcont.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hne_neg : {-x₀}ᶜ ∈ 𝓝[≠] x₀ := by
    refine nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds ?_)
    intro h
    rw [Set.mem_singleton_iff] at h
    have : x₀ = 0 := by linarith
    rw [this] at hx₀
    norm_num at hx₀
  have hpos : ∀ᶠ x in 𝓝[≠] x₀, (x ^ 2 - 1) ^ 2 ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hne_neg] with x hx1 hx2
    refine lt_of_le_of_ne (sq_nonneg _) (fun hzero ↦ ?_)
    rcases (modelCMass_denom_eq_zero_iff x).mp hzero.symm with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hx₀ with rfl | rfl
    · exact hx1 (Set.mem_singleton 1)
    · exact hx2 (by rw [Set.mem_singleton_iff]; norm_num)
    · exact hx2 (by rw [Set.mem_singleton_iff])
    · exact hx1 (Set.mem_singleton (-1))
  simpa only [modelCMass_def, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp ((tendsto_nhdsWithin_iff).mpr ⟨ht0, hpos⟩)

/-- Singularity of `modelCMass` at `x = 1`: `modelCMass x → +∞` as `x → 1` (`x ≠ 1`). -/
theorem modelCMass_tendsto_atTop_one : Filter.Tendsto modelCMass (𝓝[≠] 1) Filter.atTop :=
  modelCMass_tendsto_atTop_of_sq_eq_one (by norm_num)

/-- Singularity of `modelCMass` at `x = -1`: `modelCMass x → +∞` as `x → -1` (`x ≠ -1`). -/
theorem modelCMass_tendsto_atTop_neg_one : Filter.Tendsto modelCMass (𝓝[≠] (-1)) Filter.atTop :=
  modelCMass_tendsto_atTop_of_sq_eq_one (by norm_num)

/-- `modelCMass` is an even function. -/
theorem modelCMass_even (x : ℝ) : modelCMass (-x) = modelCMass x := by
  simp only [modelCMass_apply, neg_sq]
/-- `modelAMass` and `modelCMass` agree as algebraic rational expressions on `ℝ`. -/
theorem modelAMass_eq_modelCMass (x : ℝ) : modelAMass x = modelCMass x := by
  rw [modelAMass_apply, modelCMass_apply, show (1 - x ^ 2) ^ 2 = (x ^ 2 - 1) ^ 2 by ring]
/-- Disproof of the symmetry remark about `x = 1`: `M(1 + 1/2) ≠ M(1 - 1/2)`. -/
theorem modelCMass_not_symm_one : modelCMass (1 + 1 / 2) ≠ modelCMass (1 - 1 / 2) := by
  simp only [modelCMass_apply]; norm_num
/-- Disproof of the symmetry remark about `x = -1`: `M(-1 - 1/2) ≠ M(-1 + 1/2)`. -/
theorem modelCMass_not_symm_neg_one : modelCMass (-1 - 1 / 2) ≠ modelCMass (-1 + 1 / 2) := by
  simp only [modelCMass_apply]; norm_num
/-- Asymptotic decay of `modelCMass` at `+∞`: `modelCMass x → 0` as `x → +∞`. -/
theorem modelCMass_tendsto_zero : Filter.Tendsto modelCMass Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 - 1) Filter.atTop Filter.atTop := by
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) Filter.atTop (nhds (-1)) :=
      tendsto_const_nhds
    simpa only [sub_eq_add_neg] using
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add hconst
  simpa only [modelCMass_def, Function.comp_def] using
    tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1)
/-- Asymptotic decay of `modelCMass` at `-∞`: `modelCMass x → 0` as `x → -∞`. -/
theorem modelCMass_tendsto_atBot_zero : Filter.Tendsto modelCMass Filter.atBot (nhds 0) := by
  simpa only [Function.comp_def, modelCMass_even] using
    modelCMass_tendsto_zero.comp tendsto_neg_atBot_atTop
/-- Disproof of the asymptotic remark `M(x) → 1`: `modelCMass` does not tend to `1` at `+∞`. -/
theorem modelCMass_not_tendsto_one : ¬ Filter.Tendsto modelCMass Filter.atTop (nhds 1) := fun h1 ↦
  by have heq : (0 : ℝ) = 1 := tendsto_nhds_unique modelCMass_tendsto_zero h1; norm_num at heq

end
end Papers.arxiv_2205_02017
