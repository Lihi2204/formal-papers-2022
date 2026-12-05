module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.CharacteristicResummation
import Papers.arxiv_2201_04526.FormalExtraction
import Papers.arxiv_2201_04526.FormalPerturbation

/-!
# The Painlevé I Equation on Stokes Sectors

Formalizes Section 3 (Proposition 3, , `project.tex:1096-1259`) of
`arXiv:2201.04526v4`:

- Stokes sectors `stokesSectorPlus` (`U_+`) and `stokesSectorMinus` (`U_-`) inside
  `Complex.slitPlane`, constants `piKappa`, `piRho`, `piEps`, leading branches `piQ`, `piLam`,
  and Liouville biholomorphism `piZ` onto `upperHalfPlane` with explicit inverse `piX`.
- Normalised system `ℏ diag(∂_z, -∂_z) g = g + ℏ G(z, g)` on `upperHalfPlane` with common
  forward-invariant domain `shiftedUpperHalfPlane d = {z | d < z.im}` (`d > 0`) and
  `O(|z|⁻¹)`, `O(|z|^{-3/5})`, `O(|z|^{-2/5})` coefficient bounds.
- Formal solution `piQHat`, the Painlevé I formal recursion (`project.tex:1248-1259`), vanishing
  of odd coefficients, `piQHat s 2 x = -1 / (48 * x ^ 2)`, and Proposition 3
  (`painleveI_exact_existence_and_uniqueness`): uniform Borel summability on every relatively
  compact open `U₀ ⋐ U_±`, exact PDE solution `q_± = borelResummation U₀ (piQHat s)`,
  uniqueness, and agreement on overlaps via Nevanlinna uniqueness.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section StokesSectorsAndConstants

/-- Positive Stokes sector `U_+ = {x : ℂ | x ≠ 0 ∧ -π/5 < arg x < 3π/5}` (`project.tex:1121`). -/
@[expose]
def stokesSectorPlus : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ -(Real.pi / 5) < x.arg ∧ x.arg < 3 * Real.pi / 5}

/-- Negative Stokes sector `U_- = {x : ℂ | x ≠ 0 ∧ -3π/5 < arg x < π/5}` (`project.tex:1123`). -/
@[expose]
def stokesSectorMinus : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ -(3 * Real.pi / 5) < x.arg ∧ x.arg < Real.pi / 5}

/-- Signed Stokes sector `U_±` (`true` for `+`, `false` for `-`). -/
@[expose]
def stokesSector (s : Bool) : Set ℂ :=
  if s then stokesSectorPlus else stokesSectorMinus

@[simp]
theorem stokesSector_true : stokesSector true = stokesSectorPlus := rfl

@[simp]
theorem stokesSector_false : stokesSector false = stokesSectorMinus := rfl

theorem mem_stokesSectorPlus_iff {x : ℂ} :
    x ∈ stokesSectorPlus ↔ x ≠ 0 ∧ -(Real.pi / 5) < x.arg ∧ x.arg < 3 * Real.pi / 5 :=
  Iff.rfl

theorem mem_stokesSectorMinus_iff {x : ℂ} :
    x ∈ stokesSectorMinus ↔ x ≠ 0 ∧ -(3 * Real.pi / 5) < x.arg ∧ x.arg < Real.pi / 5 :=
  Iff.rfl

theorem stokesSectorPlus_subset_slitPlane : stokesSectorPlus ⊆ Complex.slitPlane := fun _ hx ↦
  Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [hx.2.2, Real.pi_pos], hx.1⟩

theorem stokesSectorMinus_subset_slitPlane : stokesSectorMinus ⊆ Complex.slitPlane := fun _ hx ↦
  Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [hx.2.2, Real.pi_pos], hx.1⟩

theorem stokesSector_subset_slitPlane (s : Bool) : stokesSector s ⊆ Complex.slitPlane := by
  cases s <;> [exact stokesSectorMinus_subset_slitPlane; exact stokesSectorPlus_subset_slitPlane]

private lemma isOpen_sector_Ioo {a b : ℝ} (hb : b < Real.pi) :
    IsOpen {x : ℂ | x ≠ 0 ∧ a < x.arg ∧ x.arg < b} := by
  have heq : {x : ℂ | x ≠ 0 ∧ a < x.arg ∧ x.arg < b} =
      Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo a b := by
    ext x
    exact ⟨fun hx ↦ ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [hx.2.2], hx.1⟩, hx.2⟩,
      fun ⟨hs, ha, hb'⟩ ↦ ⟨Complex.slitPlane_ne_zero hs, ha, hb'⟩⟩
  rw [heq]
  exact Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo

theorem isOpen_stokesSectorPlus : IsOpen stokesSectorPlus :=
  isOpen_sector_Ioo (by linarith [Real.pi_pos])

theorem isOpen_stokesSectorMinus : IsOpen stokesSectorMinus :=
  isOpen_sector_Ioo (by linarith [Real.pi_pos])

theorem isOpen_stokesSector (s : Bool) : IsOpen (stokesSector s) := by
  cases s <;> [exact isOpen_stokesSectorMinus; exact isOpen_stokesSectorPlus]

/-- Leading coefficient `κ_± = ± i / √6` (`project.tex:1109`). -/
noncomputable def piKappa (s : Bool) : ℂ :=
  if s then Complex.I / Real.sqrt 6 else -(Complex.I / Real.sqrt 6)

/-- Modulus constant `ρ = √(12 / √6)` (`project.tex:1111`). -/
noncomputable def piRho : ℝ :=
  Real.sqrt (12 / Real.sqrt 6)

/-- Phase angle `π / 4` (`s = true`) or `3π / 4` (`s = false`) of `ε_±`. -/
noncomputable def piArgEps (s : Bool) : ℝ :=
  if s then Real.pi / 4 else 3 * Real.pi / 4

/-- Characteristic constant `ε_+ = ρ exp(π i / 4)`, `ε_- = ρ exp(3π i / 4)` (`project.tex:1113`). -/
noncomputable def piEps (s : Bool) : ℂ :=
  (piRho : ℂ) * Complex.exp ((piArgEps s : ℂ) * Complex.I)

theorem piRho_pos : 0 < piRho :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))

theorem piKappa_ne_zero (s : Bool) : piKappa s ≠ 0 := by
  have hsq : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  cases s <;> simp [piKappa, hsq, Complex.I_ne_zero]

theorem piEps_ne_zero (s : Bool) : piEps s ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr piRho_pos.ne') (Complex.exp_ne_zero _)

theorem six_mul_piKappa_sq_add_one (s : Bool) : 6 * piKappa s ^ 2 + 1 = 0 := by
  have hsq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  cases s <;> simp only [piKappa, Bool.false_eq_true, ↓reduceIte, neg_sq, div_pow, Complex.I_sq,
    hsq] <;> ring

theorem piEps_sq (s : Bool) : piEps s ^ 2 = 12 * piKappa s := by
  have hrho2 : (piRho : ℂ) ^ 2 = 12 / (Real.sqrt 6 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (div_nonneg (by norm_num) (Real.sqrt_nonneg 6))
  cases s
  · have hexp : Complex.exp ((piArgEps false : ℂ) * Complex.I) ^ 2 = -Complex.I := by
      rw [← Complex.exp_nat_mul]
      simp only [piArgEps, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      rw [show (2 : ℂ) * (↑(3 * Real.pi / 4) * Complex.I) =
          (↑Real.pi + ↑Real.pi / 2) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
      simp
    simp only [piEps, mul_pow, hrho2, hexp, piKappa, Bool.false_eq_true, ↓reduceIte]; ring
  · have hexp : Complex.exp ((piArgEps true : ℂ) * Complex.I) ^ 2 = Complex.I := by
      rw [← Complex.exp_nat_mul]
      simp only [piArgEps, ↓reduceIte, Nat.cast_ofNat]
      rw [show (2 : ℂ) * (↑(Real.pi / 4) * Complex.I) =
          (↑Real.pi / 2) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    simp only [piEps, mul_pow, hrho2, hexp, piKappa, ↓reduceIte]; ring

theorem norm_piEps (s : Bool) : ‖piEps s‖ = piRho := by
  rw [piEps, norm_mul, Complex.norm_real, Real.norm_of_nonneg piRho_pos.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem arg_piEps (s : Bool) : (piEps s).arg = piArgEps s := by
  rw [piEps, Complex.arg_real_mul _ piRho_pos, Complex.arg_exp_mul_I]
  refine toIocMod_eq_self Real.two_pi_pos |>.mpr ?_
  cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end StokesSectorsAndConstants

section BranchesAndBiholomorphism

/-- Open upper half-plane `{z : ℂ | 0 < z.im}`. -/
@[expose]
def upperHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.im}

theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

theorem upperHalfPlane_subset_slitPlane : upperHalfPlane ⊆ Complex.slitPlane :=
  fun _ hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))

theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hz₁' : 0 < z₁.im := hz₁
  have hz₂' : 0 < z₂.im := hz₂
  change 0 < (a • z₁ + b • z₂).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz₂'
  · nlinarith

theorem arg_mem_Ioo_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    z.arg ∈ Ioo 0 Real.pi := by
  have him : 0 < z.im := hz
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_,
    lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi ↦ ?_⟩
  · have := Complex.arg_eq_zero_iff.mp h0.symm; linarith
  · have := Complex.arg_eq_pi_iff.mp hpi; linarith

/-- Branch `Q_±(x) = κ_± exp((1/2) log x)` (`project.tex:1128`). -/
noncomputable def piQ (s : Bool) (x : ℂ) : ℂ :=
  piKappa s * Complex.exp ((1 / 2 : ℂ) * Complex.log x)

/-- Branch `λ_±(x) = ε_± exp((1/4) log x)` (`project.tex:1130`). -/
noncomputable def piLam (s : Bool) (x : ℂ) : ℂ :=
  piEps s * Complex.exp ((1 / 4 : ℂ) * Complex.log x)

/-- Liouville coordinate `z_±(x) = (4/5) ε_± exp((5/4) log x)` (`project.tex:1132`). -/
noncomputable def piZ (s : Bool) (x : ℂ) : ℂ :=
  (4 / 5 : ℂ) * piEps s * Complex.exp ((5 / 4 : ℂ) * Complex.log x)

/-- Inverse Liouville map `x_±(z)` on `upperHalfPlane`. -/
noncomputable def piX (s : Bool) (z : ℂ) : ℂ :=
  Complex.exp ((4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s)))

theorem piQ_ne_zero (s : Bool) (x : ℂ) : piQ s x ≠ 0 :=
  mul_ne_zero (piKappa_ne_zero s) (Complex.exp_ne_zero _)

theorem piLam_ne_zero (s : Bool) (x : ℂ) : piLam s x ≠ 0 :=
  mul_ne_zero (piEps_ne_zero s) (Complex.exp_ne_zero _)

theorem piX_ne_zero (s : Bool) (z : ℂ) : piX s z ≠ 0 :=
  Complex.exp_ne_zero _

theorem six_mul_piQ_sq_add (s : Bool) {x : ℂ} (hx : x ≠ 0) : 6 * piQ s x ^ 2 + x = 0 := by
  have hexp : Complex.exp ((1 / 2 : ℂ) * Complex.log x) ^ 2 = x := by
    rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * ((1 / 2 : ℂ) * Complex.log x) = Complex.log x by ring,
      Complex.exp_log hx]
  calc 6 * piQ s x ^ 2 + x = (6 * piKappa s ^ 2 + 1) * x := by rw [piQ, mul_pow, hexp]; ring
    _ = 0 := by rw [six_mul_piKappa_sq_add_one, zero_mul]

theorem piLam_sq (s : Bool) (x : ℂ) : piLam s x ^ 2 = 12 * piQ s x := by
  have hexp : Complex.exp ((1 / 4 : ℂ) * Complex.log x) ^ 2 =
      Complex.exp ((1 / 2 : ℂ) * Complex.log x) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [piLam, mul_pow, hexp, piEps_sq, piQ]; ring

theorem piZ_eq_mul_piLam (s : Bool) {x : ℂ} (hx : x ≠ 0) :
    piZ s x = (4 / 5 : ℂ) * x * piLam s x := by
  have hexp : Complex.exp ((5 / 4 : ℂ) * Complex.log x) =
      x * Complex.exp ((1 / 4 : ℂ) * Complex.log x) := by
    rw [show (5 / 4 : ℂ) * Complex.log x = Complex.log x + (1 / 4 : ℂ) * Complex.log x by ring,
      Complex.exp_add, Complex.exp_log hx]
  rw [piZ, hexp, piLam]; ring

theorem hasDerivAt_piQ (s : Bool) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (piQ s) ((1 / 2 : ℂ) * piQ s x * x⁻¹) x := by
  refine ((Complex.hasDerivAt_log hx).const_mul (1 / 2 : ℂ)).cexp.const_mul (piKappa s)
    |>.congr_deriv ?_
  rw [piQ]; ring

theorem hasDerivAt_piLam (s : Bool) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (piLam s) ((1 / 4 : ℂ) * piLam s x * x⁻¹) x := by
  refine ((Complex.hasDerivAt_log hx).const_mul (1 / 4 : ℂ)).cexp.const_mul (piEps s)
    |>.congr_deriv ?_
  rw [piLam]; ring

theorem hasDerivAt_piZ (s : Bool) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (piZ s) (piLam s x) x := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  refine ((Complex.hasDerivAt_log hx).const_mul (5 / 4 : ℂ)).cexp.const_mul
    ((4 / 5 : ℂ) * piEps s) |>.congr_deriv ?_
  have hx_inv : x⁻¹ = Complex.exp (-Complex.log x) := by rw [Complex.exp_neg, Complex.exp_log hx0]
  have hexp_inv : Complex.exp ((5 / 4 : ℂ) * Complex.log x) * x⁻¹ =
      Complex.exp ((1 / 4 : ℂ) * Complex.log x) := by
    rw [hx_inv, ← Complex.exp_add]; congr 1; ring
  calc ((4 / 5 : ℂ) * piEps s) * (Complex.exp ((5 / 4 : ℂ) * Complex.log x) * ((5 / 4 : ℂ) * x⁻¹))
      = piEps s * (Complex.exp ((5 / 4 : ℂ) * Complex.log x) * x⁻¹) := by ring
    _ = piLam s x := by rw [hexp_inv, piLam]

theorem deriv_piZ (s : Bool) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    deriv (piZ s) x = piLam s x :=
  (hasDerivAt_piZ s hx).deriv

theorem differentiableOn_piQ (s : Bool) : DifferentiableOn ℂ (piQ s) Complex.slitPlane :=
  fun _ hx ↦ (hasDerivAt_piQ s hx).differentiableAt.differentiableWithinAt

theorem differentiableOn_piLam (s : Bool) : DifferentiableOn ℂ (piLam s) Complex.slitPlane :=
  fun _ hx ↦ (hasDerivAt_piLam s hx).differentiableAt.differentiableWithinAt

theorem differentiableOn_piZ (s : Bool) : DifferentiableOn ℂ (piZ s) Complex.slitPlane :=
  fun _ hx ↦ (hasDerivAt_piZ s hx).differentiableAt.differentiableWithinAt

private lemma arg_four_fifths_piEps (s : Bool) : ((4 / 5 : ℂ) * piEps s).arg = piArgEps s := by
  rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num,
    Complex.arg_real_mul _ (by norm_num), arg_piEps]

private lemma log_four_fifths_piEps (s : Bool) :
    Complex.log ((4 / 5 : ℂ) * piEps s) =
      (Real.log ((4 / 5 : ℝ) * piRho) : ℂ) + (piArgEps s : ℂ) * Complex.I := by
  have hnorm : ‖(4 / 5 : ℂ) * piEps s‖ = (4 / 5 : ℝ) * piRho := by
    rw [norm_mul, norm_piEps, show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [Complex.log, hnorm, arg_four_fifths_piEps]

private lemma im_four_fifths_log_sub (s : Bool) (z : ℂ) :
    ((4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s))).im =
      (4 / 5 : ℝ) * (z.arg - piArgEps s) := by
  rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, Complex.mul_im]
  simp [Complex.log_im, log_four_fifths_piEps]

private lemma piZ_angle_mem_Ioo {s : Bool} {x : ℂ} (hx : x ∈ stokesSector s) :
    piArgEps s + (5 / 4 : ℝ) * x.arg ∈ Ioo 0 Real.pi := by
  cases s <;> obtain ⟨_, h1, h2⟩ := hx <;>
    simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩

theorem piZ_mapsTo (s : Bool) : MapsTo (piZ s) (stokesSector s) upperHalfPlane := by
  intro x hx
  have hφ := piZ_angle_mem_Ioo hx
  have hr : 0 < (4 / 5 : ℝ) * piRho * Real.exp ((5 / 4 : ℝ) * Real.log ‖x‖) := by
    positivity [piRho_pos]
  have hsplit : piZ s x =
      (((4 / 5 : ℝ) * piRho * Real.exp ((5 / 4 : ℝ) * Real.log ‖x‖) : ℝ) : ℂ) *
        Complex.exp (((piArgEps s + (5 / 4 : ℝ) * x.arg : ℝ) : ℂ) * Complex.I) := by
    rw [piZ, piEps, show Complex.log x = (Real.log ‖x‖ : ℂ) + (x.arg : ℂ) * Complex.I by
      simp [Complex.log]]
    rw [show (5 / 4 : ℂ) * ((Real.log ‖x‖ : ℂ) + (x.arg : ℂ) * Complex.I) =
      (((5 / 4 : ℝ) * Real.log ‖x‖ : ℝ) : ℂ) + (((5 / 4 : ℝ) * x.arg : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
    rw [show (4 / 5 : ℂ) * ((piRho : ℂ) * Complex.exp ((piArgEps s : ℂ) * Complex.I)) *
        ((Real.exp ((5 / 4 : ℝ) * Real.log ‖x‖) : ℂ) *
          Complex.exp ((((5 / 4 : ℝ) * x.arg : ℝ) : ℂ) * Complex.I)) =
      (((4 / 5 : ℝ) * piRho * Real.exp ((5 / 4 : ℝ) * Real.log ‖x‖) : ℝ) : ℂ) *
        (Complex.exp ((piArgEps s : ℂ) * Complex.I) *
          Complex.exp ((((5 / 4 : ℝ) * x.arg : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  change 0 < (piZ s x).im
  rw [hsplit, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)

theorem piX_mapsTo (s : Bool) : MapsTo (piX s) upperHalfPlane (stokesSector s) := by
  intro z hz
  have hz_arg := arg_mem_Ioo_of_mem_upperHalfPlane hz
  have him_bounds : (piX s z).arg = (4 / 5 : ℝ) * (z.arg - piArgEps s) := by
    rw [piX, Complex.arg_exp, im_four_fifths_log_sub]
    refine toIocMod_eq_self Real.two_pi_pos |>.mpr ?_
    cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [hz_arg.1, Real.pi_pos], by linarith [hz_arg.2, Real.pi_pos]⟩
  cases s <;> refine ⟨piX_ne_zero _ z, ?_, ?_⟩ <;> rw [him_bounds] <;>
    simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;> linarith [hz_arg.1, hz_arg.2]

theorem piZ_leftInvOn (s : Bool) : LeftInvOn (piX s) (piZ s) (stokesSector s) := by
  intro x hx
  have hx0 : x ≠ 0 := (stokesSector_subset_slitPlane s hx) |> Complex.slitPlane_ne_zero
  have hc_ne : (4 / 5 : ℂ) * piEps s ≠ 0 := mul_ne_zero (by norm_num) (piEps_ne_zero s)
  have hpiZ_eq : piZ s x =
      Complex.exp (Complex.log ((4 / 5 : ℂ) * piEps s) + (5 / 4 : ℂ) * Complex.log x) := by
    rw [piZ, Complex.exp_add, Complex.exp_log hc_ne]
  have him : (Complex.log ((4 / 5 : ℂ) * piEps s) + (5 / 4 : ℂ) * Complex.log x).im =
      piArgEps s + (5 / 4 : ℝ) * x.arg := by
    rw [Complex.add_im, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num, Complex.mul_im]
    simp [Complex.log_im, log_four_fifths_piEps]
  have hφ := piZ_angle_mem_Ioo hx
  have hlog_piZ : Complex.log (piZ s x) =
      Complex.log ((4 / 5 : ℂ) * piEps s) + (5 / 4 : ℂ) * Complex.log x := by
    rw [hpiZ_eq]
    exact Complex.log_exp (by rw [him]; linarith [hφ.1, Real.pi_pos]) (by rw [him]; exact hφ.2.le)
  rw [piX, hlog_piZ, add_sub_cancel_left,
    show (4 / 5 : ℂ) * ((5 / 4 : ℂ) * Complex.log x) = Complex.log x by ring, Complex.exp_log hx0]

theorem piZ_rightInvOn (s : Bool) : RightInvOn (piX s) (piZ s) upperHalfPlane := by
  intro z hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz)
  have hc_ne : (4 / 5 : ℂ) * piEps s ≠ 0 := mul_ne_zero (by norm_num) (piEps_ne_zero s)
  have hz_arg := arg_mem_Ioo_of_mem_upperHalfPlane hz
  have him_lo : -Real.pi <
      ((4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s))).im := by
    rw [im_four_fifths_log_sub]
    cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [hz_arg.1, Real.pi_pos]
  have him_hi :
      ((4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s))).im ≤ Real.pi := by
    rw [im_four_fifths_log_sub]
    cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [hz_arg.2, Real.pi_pos]
  have hlog_x : Complex.log (piX s z) =
      (4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s)) := by
    rw [piX]; exact Complex.log_exp him_lo him_hi
  rw [piZ, hlog_x,
    show (5 / 4 : ℂ) * ((4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s))) =
      Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s) by ring]
  nth_rw 1 [← Complex.exp_log hc_ne]
  rw [← Complex.exp_add, add_sub_cancel, Complex.exp_log hz0]

theorem piZ_bijOn (s : Bool) : BijOn (piZ s) (stokesSector s) upperHalfPlane :=
  ⟨piZ_mapsTo s, (piZ_leftInvOn s).injOn, (piZ_rightInvOn s).surjOn (piX_mapsTo s)⟩

theorem piX_bijOn (s : Bool) : BijOn (piX s) upperHalfPlane (stokesSector s) :=
  ⟨piX_mapsTo s, (piZ_rightInvOn s).injOn, (piZ_leftInvOn s).surjOn (piZ_mapsTo s)⟩

theorem piX_eq_cpow (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    piX s z = ((5 / 4 : ℂ) * z / piEps s) ^ (4 / 5 : ℂ) := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz)
  have hc_ne : (4 / 5 : ℂ) * piEps s ≠ 0 := mul_ne_zero (by norm_num) (piEps_ne_zero s)
  have hw_eq : (5 / 4 : ℂ) * z / piEps s = z / ((4 / 5 : ℂ) * piEps s) := by ring
  have hw_ne : (5 / 4 : ℂ) * z / piEps s ≠ 0 := hw_eq ▸ div_ne_zero hz_ne hc_ne
  rw [Complex.cpow_def_of_ne_zero hw_ne, piX, mul_comm (Complex.log _), hw_eq]
  congr 2
  rw [show z / ((4 / 5 : ℂ) * piEps s) = z * ((4 / 5 : ℂ) * piEps s)⁻¹ from div_eq_mul_inv _ _]
  have hz_arg := arg_mem_Ioo_of_mem_upperHalfPlane hz
  have hc_arg_ne : ((4 / 5 : ℂ) * piEps s).arg ≠ Real.pi := by
    rw [arg_four_fifths_piEps]
    cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;> linarith [Real.pi_pos]
  have hinv_arg : (((4 / 5 : ℂ) * piEps s)⁻¹).arg = -piArgEps s := by
    rw [Complex.arg_inv, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_arg_ne), arg_four_fifths_piEps]
  have hsum_arg : z.arg + (((4 / 5 : ℂ) * piEps s)⁻¹).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [hinv_arg]
    cases s <;> simp only [piArgEps, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [hz_arg.1, Real.pi_pos], by linarith [hz_arg.2, Real.pi_pos]⟩
  rw [(Complex.log_mul_eq_add_log_iff hz_ne (inv_ne_zero hc_ne)).mpr hsum_arg,
    Complex.log_inv _ hc_arg_ne, sub_eq_add_neg]

theorem hasDerivAt_piX (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt (piX s) (piLam s (piX s z))⁻¹ z := by
  have hz_slit : z ∈ Complex.slitPlane := upperHalfPlane_subset_slitPlane hz
  refine (((Complex.hasDerivAt_log hz_slit).sub_const
    (Complex.log ((4 / 5 : ℂ) * piEps s))).const_mul (4 / 5 : ℂ)).cexp.congr_deriv ?_
  have hz_eq : z = (4 / 5 : ℂ) * piX s z * piLam s (piX s z) :=
    (piZ_rightInvOn s hz).symm.trans (piZ_eq_mul_piLam s (piX_ne_zero s z))
  change piX s z * ((4 / 5 : ℂ) * z⁻¹) = (piLam s (piX s z))⁻¹
  nth_rw 2 [hz_eq]
  field_simp [piLam_ne_zero s _, piX_ne_zero s z]

theorem differentiableOn_piX (s : Bool) : DifferentiableOn ℂ (piX s) upperHalfPlane :=
  fun _ hz ↦ (hasDerivAt_piX s hz).differentiableAt.differentiableWithinAt

end BranchesAndBiholomorphism

section NormalisedSystemPainleveI

/-- Coefficient `a(z) = 1 / (10 z)` (`project.tex:1179`). -/
noncomputable def piA (z : ℂ) : ℂ :=
  1 / (10 * z)

/-- Coefficient `b(z) = (κ / (4 ε)) x(z)^{-3/4}` (`project.tex:1181`). -/
noncomputable def piB (s : Bool) (z : ℂ) : ℂ :=
  (piKappa s / (4 * piEps s)) * Complex.exp ((-3 / 4 : ℂ) * Complex.log (piX s z))

/-- Coefficient `c(z) = 3 / λ(x(z))^2` (`project.tex:1183`). -/
noncomputable def piC (s : Bool) (z : ℂ) : ℂ :=
  3 / piLam s (piX s z) ^ 2

@[simp]
theorem piC_apply (s : Bool) (z : ℂ) : piC s z = 3 / piLam s (piX s z) ^ 2 := by
  unfold piC; rfl

theorem piA_eq_deriv_piLam (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    piA z = deriv (piLam s) (piX s z) / (2 * piLam s (piX s z) ^ 2) := by
  let x := piX s z
  have hx_slit : x ∈ Complex.slitPlane := stokesSector_subset_slitPlane s (piX_mapsTo s hz)
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx_slit
  have hz_eq : z = (4 / 5 : ℂ) * x * piLam s x :=
    (piZ_rightInvOn s hz).symm.trans (piZ_eq_mul_piLam s hx0)
  rw [(hasDerivAt_piLam s hx_slit).deriv, piA]
  change 1 / (10 * z) = (1 / 4 * piLam s x * x⁻¹) / (2 * piLam s x ^ 2)
  rw [hz_eq]; field_simp [hx0, piLam_ne_zero s x]; ring

theorem piB_eq_deriv_piQ (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    piB s z = deriv (piQ s) (piX s z) / (2 * piLam s (piX s z)) := by
  let x := piX s z
  have hx_slit : x ∈ Complex.slitPlane := stokesSector_subset_slitPlane s (piX_mapsTo s hz)
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx_slit
  have hx_inv : x⁻¹ = Complex.exp (-Complex.log x) := by rw [Complex.exp_neg, Complex.exp_log hx0]
  have hexp_split : Complex.exp ((1 / 2 : ℂ) * Complex.log x) * x⁻¹ *
      (Complex.exp ((1 / 4 : ℂ) * Complex.log x))⁻¹ =
      Complex.exp ((-3 / 4 : ℂ) * Complex.log x) := by
    rw [hx_inv, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  rw [(hasDerivAt_piQ s hx_slit).deriv, piB]
  change (piKappa s / (4 * piEps s)) * Complex.exp ((-3 / 4 : ℂ) * Complex.log x) =
    (1 / 2 * piQ s x * x⁻¹) / (2 * piLam s x)
  rw [piQ, piLam, ← hexp_split]; field_simp [piEps_ne_zero s]; ring

theorem piC_eq_inv_four_piQ (s : Bool) (z : ℂ) :
    piC s z = 1 / (4 * piQ s (piX s z)) := by
  rw [piC, piLam_sq]; field_simp [piQ_ne_zero s _]; ring

theorem differentiableOn_piA : DifferentiableOn ℂ piA upperHalfPlane :=
  fun _ hz ↦ ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.const_mul 10)
    (mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz)))
    ).differentiableWithinAt

theorem hasDerivAt_piB (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt (piB s) (-6 * piA z * piB s z) z := by
  let x := piX s z
  have hx_slit : x ∈ Complex.slitPlane := stokesSector_subset_slitPlane s (piX_mapsTo s hz)
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx_slit
  refine (((Complex.hasDerivAt_log hx_slit).comp z (hasDerivAt_piX s hz)).const_mul
    (-3 / 4 : ℂ)).cexp.const_mul (piKappa s / (4 * piEps s)) |>.congr_deriv ?_
  have hz_eq : z = (4 / 5 : ℂ) * x * piLam s x :=
    (piZ_rightInvOn s hz).symm.trans (piZ_eq_mul_piLam s hx0)
  rw [piA, piB]
  change (piKappa s / (4 * piEps s)) *
      (Complex.exp (-3 / 4 * Complex.log x) * (-3 / 4 * (x⁻¹ * (piLam s x)⁻¹))) =
    -6 * (1 / (10 * z)) * ((piKappa s / (4 * piEps s)) * Complex.exp ((-3 / 4 : ℂ) * Complex.log x))
  rw [hz_eq]; field_simp [hx0, piLam_ne_zero s x]; ring

theorem differentiableOn_piB (s : Bool) : DifferentiableOn ℂ (piB s) upperHalfPlane :=
  fun _ hz ↦ (hasDerivAt_piB s hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_piC (s : Bool) : DifferentiableOn ℂ (piC s) upperHalfPlane := by
  refine (differentiableOn_const (3 : ℂ)).div ?_ fun z _ ↦ pow_ne_zero 2 (piLam_ne_zero s _)
  exact (((differentiableOn_piLam s).comp (differentiableOn_piX s)
    (fun _ hz ↦ stokesSector_subset_slitPlane s (piX_mapsTo s hz)))).pow 2

theorem four_mul_piA_mul_piB (s : Bool) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    4 * piA z * piB s z = 1 / (96 * piX s z ^ 2) := by
  let x := piX s z
  have hx0 : x ≠ 0 := piX_ne_zero s z
  have hz_eq : z = (4 / 5 : ℂ) * x * piLam s x :=
    (piZ_rightInvOn s hz).symm.trans (piZ_eq_mul_piLam s hx0)
  have hexp_inv : (Complex.exp ((1 / 4 : ℂ) * Complex.log x))⁻¹ *
      Complex.exp ((-3 / 4 : ℂ) * Complex.log x) = x⁻¹ := by
    have hx_inv : x⁻¹ = Complex.exp (-Complex.log x) := by rw [Complex.exp_neg, Complex.exp_log hx0]
    rw [← Complex.exp_neg, ← Complex.exp_add, hx_inv]; congr 1; ring
  rw [piA, piB]
  change 4 * (1 / (10 * z)) * ((piKappa s / (4 * piEps s)) *
      Complex.exp ((-3 / 4 : ℂ) * Complex.log x)) = 1 / (96 * x ^ 2)
  rw [hz_eq, show piLam s x = piEps s * Complex.exp ((1 / 4 : ℂ) * Complex.log x) from rfl]
  calc 4 * (1 / (10 * ((4 / 5 : ℂ) * x *
          (piEps s * Complex.exp ((1 / 4 : ℂ) * Complex.log x))))) *
        ((piKappa s / (4 * piEps s)) * Complex.exp ((-3 / 4 : ℂ) * Complex.log x))
      = (piKappa s / (8 * x * piEps s ^ 2)) *
          ((Complex.exp ((1 / 4 : ℂ) * Complex.log x))⁻¹ *
            Complex.exp ((-3 / 4 : ℂ) * Complex.log x)) := by
        field_simp [piEps_ne_zero s, hx0, Complex.exp_ne_zero _]; ring
    _ = piKappa s / (8 * x * (12 * piKappa s)) * x⁻¹ := by rw [piEps_sq, hexp_inv]
    _ = 1 / (96 * x ^ 2) := by field_simp [piKappa_ne_zero s, hx0]; ring

/-- Diagonal vector field eigenvalues `V = diag(∂_z, -∂_z)` (`lam = ![1, -1]`). -/
@[expose]
def piLamDiag : Fin 2 → ℂ → ℂ :=
  ![fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ)]

@[simp]
theorem piLamDiag_zero (z : ℂ) : piLamDiag 0 z = 1 := rfl

@[simp]
theorem piLamDiag_one (z : ℂ) : piLamDiag 1 z = -1 := rfl

/-- Common forward-invariant domain `V_+ = {z : ℂ | d < z.im}` (`d > 0`, `project.tex:1210`). -/
@[expose]
def shiftedUpperHalfPlane (d : ℝ) : Set ℂ :=
  {z : ℂ | d < z.im}

theorem isOpen_shiftedUpperHalfPlane (d : ℝ) : IsOpen (shiftedUpperHalfPlane d) :=
  isOpen_lt continuous_const Complex.continuous_im

theorem shiftedUpperHalfPlane_subset_upperHalfPlane {d : ℝ} (hd : 0 < d) :
    shiftedUpperHalfPlane d ⊆ upperHalfPlane :=
  fun _ hz ↦ hd.trans hz

theorem shiftedUpperHalfPlane_isCommonForwardInvariantDomain {d : ℝ} (hd : 0 < d) :
    IsCommonForwardInvariantDomain upperHalfPlane piLamDiag (shiftedUpperHalfPlane d) := by
  have hopen := isOpen_shiftedUpperHalfPlane d
  have hsub := shiftedUpperHalfPlane_subset_upperHalfPlane hd
  refine ⟨hopen, hsub, fun i ↦ ?_⟩
  fin_cases i
  · change IsForwardInvariantDomain upperHalfPlane (fun _ ↦ (1 : ℂ)) (shiftedUpperHalfPlane d)
    rw [isForwardInvariantDomain_const_iff hopen hsub]
    intro z hz t _; have hz' : d < z.im := hz
    change d < (z + (t : ℂ) * (1 : ℂ)⁻¹).im; simpa using hz'
  · change IsForwardInvariantDomain upperHalfPlane (fun _ ↦ (-1 : ℂ)) (shiftedUpperHalfPlane d)
    rw [isForwardInvariantDomain_const_iff hopen hsub]
    intro z hz t _; have hz' : d < z.im := hz
    change d < (z + (t : ℂ) * (-1 : ℂ)⁻¹).im; simpa using hz'

private lemma norm_piX_eq {s : Bool} {z : ℂ} (_ : z ∈ upperHalfPlane) :
    ‖piX s z‖ = Real.exp ((4 / 5 : ℝ) * (Real.log ‖z‖ - Real.log ((4 / 5 : ℝ) * piRho))) := by
  have h45 : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by norm_num
  have hnorm_c : ‖(4 / 5 : ℂ) * piEps s‖ = (4 / 5 : ℝ) * piRho := by
    rw [norm_mul, norm_piEps, h45, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [piX, Complex.norm_exp, show (4 / 5 : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) *
      piEps s)) = ((4 / 5 : ℝ) : ℂ) * (Complex.log z - Complex.log ((4 / 5 : ℂ) * piEps s)) by
      rw [← h45], Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.log_re, Complex.log_re, hnorm_c]

theorem piA_bound {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖piA z‖ ≤ (1 / 10 : ℝ) * ‖z‖ ^ (-1 : ℝ) := by
  have hz0 : 0 < ‖z‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz))
  rw [piA, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Real.rpow_neg_one]
  exact le_of_eq (by ring)

theorem piB_bound (s : Bool) :
    ∃ C > (0 : ℝ), ∀ z ∈ upperHalfPlane, ‖piB s z‖ ≤ C * ‖z‖ ^ (-3 / 5 : ℝ) := by
  let c₀ : ℝ := (4 / 5 : ℝ) * piRho
  let C : ℝ := (1 / (4 * piRho * Real.sqrt 6)) * Real.exp ((3 / 5 : ℝ) * Real.log c₀)
  refine ⟨C, by positivity [piRho_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)],
    fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz))
  have hkap : ‖piKappa s‖ = 1 / Real.sqrt 6 := by
    cases s <;> simp [piKappa, Complex.norm_I, Real.norm_of_nonneg (Real.sqrt_nonneg 6)]
  have hexp_norm : ‖Complex.exp ((-3 / 4 : ℂ) * Complex.log (piX s z))‖ =
      Real.exp ((3 / 5 : ℝ) * Real.log c₀) * ‖z‖ ^ (-3 / 5 : ℝ) := by
    rw [Complex.norm_exp, show (-3 / 4 : ℂ) = ((-3 / 4 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re, norm_piX_eq hz,
      Real.log_exp, Real.rpow_def_of_pos hz0, ← Real.exp_add]
    congr 1; ring
  rw [piB, norm_mul, norm_div, hkap, norm_mul, Complex.norm_ofNat, norm_piEps, hexp_norm]
  exact le_of_eq (by dsimp [C]; ring)

theorem piC_bound (s : Bool) :
    ∃ C > (0 : ℝ), ∀ z ∈ upperHalfPlane, ‖piC s z‖ ≤ C * ‖z‖ ^ (-2 / 5 : ℝ) := by
  let c₀ : ℝ := (4 / 5 : ℝ) * piRho
  let C : ℝ := (Real.sqrt 6 / 4) * Real.exp ((2 / 5 : ℝ) * Real.log c₀)
  refine ⟨C, by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)], fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz))
  have hkap : ‖piKappa s‖ = 1 / Real.sqrt 6 := by
    cases s <;> simp [piKappa, Complex.norm_I, Real.norm_of_nonneg (Real.sqrt_nonneg 6)]
  have hexp_norm : ‖Complex.exp ((1 / 2 : ℂ) * Complex.log (piX s z))‖ =
      Real.exp (-(2 / 5 : ℝ) * Real.log c₀) * Real.exp ((2 / 5 : ℝ) * Real.log ‖z‖) := by
    rw [Complex.norm_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re, norm_piX_eq hz,
      Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have hq_norm : ‖piQ s (piX s z)‖ =
      (1 / Real.sqrt 6) * Real.exp (-(2 / 5 : ℝ) * Real.log c₀) *
        Real.exp ((2 / 5 : ℝ) * Real.log ‖z‖) := by
    rw [piQ, norm_mul, hkap, hexp_norm, mul_assoc]
  rw [piC_eq_inv_four_piQ, one_div, norm_inv, norm_mul, Complex.norm_ofNat, hq_norm,
    Real.rpow_def_of_pos hz0]
  have hsqrt : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine le_of_eq ?_
  calc (4 * ((1 / Real.sqrt 6) * Real.exp (-(2 / 5 : ℝ) * Real.log c₀) *
          Real.exp ((2 / 5 : ℝ) * Real.log ‖z‖)))⁻¹
      = (Real.sqrt 6 / 4) * (Real.exp (-(2 / 5 : ℝ) * Real.log c₀))⁻¹ *
          (Real.exp ((2 / 5 : ℝ) * Real.log ‖z‖))⁻¹ := by field_simp [hsqrt.ne']
    _ = C * Real.exp (Real.log ‖z‖ * (-2 / 5)) := by
        rw [← Real.exp_neg, ← Real.exp_neg]; dsimp [C]
        rw [show -(2 / 5 * Real.log ‖z‖) = Real.log ‖z‖ * (-2 / 5) by ring]
        congr 2; ring

private lemma rpow_neg_le_of_le {d x p : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hp : p ≤ 0) :
    x ^ p ≤ d ^ p := by
  rw [Real.rpow_def_of_pos (hd.trans_le hdx), Real.rpow_def_of_pos hd]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hd hdx) hp)

theorem piA_uniform_bound {d : ℝ} (hd : 0 < d) :
    ∀ z ∈ shiftedUpperHalfPlane d, ‖piA z‖ ≤ 1 / (10 * d) := fun z hz ↦ by
  have h1 := (piA_bound (shiftedUpperHalfPlane_subset_upperHalfPlane hd hz)).trans
    (mul_le_mul_of_nonneg_left
      (rpow_neg_le_of_le hd (le_trans (le_of_lt hz) (Complex.im_le_norm z)) (by norm_num))
      (by norm_num))
  rw [Real.rpow_neg_one] at h1
  exact h1.trans_eq (by ring)

theorem piB_uniform_bound (s : Bool) {d : ℝ} (hd : 0 < d) :
    ∃ B > (0 : ℝ), ∀ z ∈ shiftedUpperHalfPlane d, ‖piB s z‖ ≤ B := by
  obtain ⟨C, hC, hbd⟩ := piB_bound s
  exact ⟨C * d ^ (-3 / 5 : ℝ), mul_pos hC (Real.rpow_pos_of_pos hd _), fun z hz ↦
    (hbd z (shiftedUpperHalfPlane_subset_upperHalfPlane hd hz)).trans (mul_le_mul_of_nonneg_left
      (rpow_neg_le_of_le hd (le_trans (le_of_lt hz) (Complex.im_le_norm z)) (by norm_num)) hC.le)⟩

theorem piC_uniform_bound (s : Bool) {d : ℝ} (hd : 0 < d) :
    ∃ B > (0 : ℝ), ∀ z ∈ shiftedUpperHalfPlane d, ‖piC s z‖ ≤ B := by
  obtain ⟨C, hC, hbd⟩ := piC_bound s
  exact ⟨C * d ^ (-2 / 5 : ℝ), mul_pos hC (Real.rpow_pos_of_pos hd _), fun z hz ↦
    (hbd z (shiftedUpperHalfPlane_subset_upperHalfPlane hd hz)).trans (mul_le_mul_of_nonneg_left
      (rpow_neg_le_of_le hd (le_trans (le_of_lt hz) (Complex.im_le_norm z)) (by norm_num)) hC.le)⟩

/-- Nonlinear right-hand side `G_1 = G_2 = c(z)(y_1+y_2)^2 - a(z)(y_1-y_2) + 4 a(z) b(z)`
(`project.tex:1205-1207`). -/
noncomputable def piG (s : Bool) : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ :=
  fun p _ ↦
    piC s p.1 * (p.2.2 0 + p.2.2 1) ^ 2 - piA p.1 * (p.2.2 0 - p.2.2 1) +
      4 * piA p.1 * piB s p.1

@[simp]
theorem piG_apply (s : Bool) (p : ℂ × ℂ × (Fin 2 → ℂ)) (i : Fin 2) :
    piG s p i =
      piC s p.1 * (p.2.2 0 + p.2.2 1) ^ 2 - piA p.1 * (p.2.2 0 - p.2.2 1) +
        4 * piA p.1 * piB s p.1 := by
  unfold piG; rfl

/-- Formal `ℏ`-coefficients of `piG` (constant in `ℏ`). -/
noncomputable def piGSer (s : Bool) : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
  | 0 => fun p _ ↦
      piC s p.1 * (p.2 0 + p.2 1) ^ 2 - piA p.1 * (p.2 0 - p.2 1) + 4 * piA p.1 * piB s p.1
  | _ + 1 => fun _ _ ↦ 0

@[simp]
theorem piGSer_zero (s : Bool) (p : ℂ × (Fin 2 → ℂ)) :
    piGSer s 0 p = fun _ ↦
      piC s p.1 * (p.2 0 + p.2 1) ^ 2 - piA p.1 * (p.2 0 - p.2 1) + 4 * piA p.1 * piB s p.1 := by
  rfl

@[simp]
theorem piGSer_succ (s : Bool) (k : ℕ) (p : ℂ × (Fin 2 → ℂ)) :
    piGSer s (k + 1) p = 0 := by
  rfl

theorem differentiableOn_piG (s : Bool) {r : ℝ} :
    DifferentiableOn ℂ (piG s) (upperHalfPlane ×ˢ (borelDisc 0 r ×ˢ Set.univ)) := by
  let S : Set (ℂ × ℂ × (Fin 2 → ℂ)) := upperHalfPlane ×ˢ (borelDisc 0 r ×ˢ Set.univ)
  have hA : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ piA p.1) S :=
    differentiableOn_piA.comp differentiableOn_fst fun _ hp ↦ hp.1
  have hB : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ piB s p.1) S :=
    (differentiableOn_piB s).comp differentiableOn_fst fun _ hp ↦ hp.1
  have hC : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ piC s p.1) S :=
    (differentiableOn_piC s).comp differentiableOn_fst fun _ hp ↦ hp.1
  have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2) S :=
    differentiableOn_snd.comp differentiableOn_snd fun _ hp ↦ hp.2
  have hy0 := (differentiableOn_pi.mp hy) 0
  have hy1 := (differentiableOn_pi.mp hy) 1
  exact differentiableOn_pi.mpr fun _ ↦
    ((hC.mul ((hy0.add hy1).pow 2)).sub (hA.mul (hy0.sub hy1))).add
      (((differentiableOn_const 4).mul hA).mul hB)

theorem differentiableOn_piGSer (s : Bool) (k : ℕ) :
    DifferentiableOn ℂ (piGSer s k) (upperHalfPlane ×ˢ Set.univ) := by
  cases k with
  | zero =>
    let S : Set (ℂ × (Fin 2 → ℂ)) := upperHalfPlane ×ˢ Set.univ
    have hA : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ piA p.1) S :=
      differentiableOn_piA.comp differentiableOn_fst fun _ hp ↦ hp.1
    have hB : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ piB s p.1) S :=
      (differentiableOn_piB s).comp differentiableOn_fst fun _ hp ↦ hp.1
    have hC : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ piC s p.1) S :=
      (differentiableOn_piC s).comp differentiableOn_fst fun _ hp ↦ hp.1
    have hy0 := (differentiableOn_pi.mp (differentiableOn_snd : DifferentiableOn ℂ
      (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2) S)) 0
    have hy1 := (differentiableOn_pi.mp (differentiableOn_snd : DifferentiableOn ℂ
      (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2) S)) 1
    exact differentiableOn_pi.mpr fun _ ↦
      ((hC.mul ((hy0.add hy1).pow 2)).sub (hA.mul (hy0.sub hy1))).add
        (((differentiableOn_const 4).mul hA).mul hB)
  | succ k => exact differentiableOn_const 0

theorem piG_gevrey_bound (s : Bool) {d R r : ℝ} (hd : 0 < d) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ z ∈ shiftedUpperHalfPlane d,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) R,
        ‖piG s (z, ℏ, y) - ∑ k ∈ Finset.range m, ℏ ^ k • piGSer s k (z, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
  obtain ⟨B_b, hBb, hb_bd⟩ := piB_uniform_bound s hd
  obtain ⟨B_c, hBc, hc_bd⟩ := piC_uniform_bound s hd
  let B_a : ℝ := 1 / (10 * d)
  let C : ℝ := B_c * (2 * R) ^ 2 + B_a * (2 * R) + 4 * B_a * B_b + 1
  have hBa : 0 < B_a := by positivity
  have hC : 0 < C := by positivity
  refine ⟨C, hC, 1, one_pos, fun m z hz ℏ _ y hy ↦ ?_⟩
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, pow_zero]
    have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hy0 : ‖y 0‖ < R := (norm_le_pi_norm y 0).trans_lt hy_lt
    have hy1 : ‖y 1‖ < R := (norm_le_pi_norm y 1).trans_lt hy_lt
    have h1 : ‖piC s z * (y 0 + y 1) ^ 2‖ ≤ B_c * (2 * R) ^ 2 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc_bd z hz) (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (by linarith)) 2) (by positivity) hBc.le
    have h2 : ‖piA z * (y 0 - y 1)‖ ≤ B_a * (2 * R) := by
      rw [norm_mul]
      exact mul_le_mul (piA_uniform_bound hd z hz) ((norm_sub_le _ _).trans (by linarith))
        (norm_nonneg _) hBa.le
    have h3 : ‖4 * piA z * piB s z‖ ≤ 4 * B_a * B_b := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul (by nlinarith [piA_uniform_bound hd z hz]) (hb_bd z hz)
        (norm_nonneg _) (by positivity)
    rw [pi_norm_le_iff_of_nonneg hC.le]
    intro _
    change ‖piC s z * (y 0 + y 1) ^ 2 - piA z * (y 0 - y 1) + 4 * piA z * piB s z‖ ≤ C
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (by dsimp [C]; linarith)
  | succ m =>
    have hsum : ∑ k ∈ Finset.range (m + 1), ℏ ^ k • piGSer s k (z, y) = piG s (z, ℏ, y) := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
        rw [piGSer_succ, smul_zero]), zero_add, pow_zero, one_smul]; rfl
    rw [hsum, sub_self, norm_zero]; positivity

end NormalisedSystemPainleveI

end Papers.arxiv_2201_04526
