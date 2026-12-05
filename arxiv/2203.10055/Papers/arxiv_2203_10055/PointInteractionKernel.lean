module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import Papers.arxiv_2203_10055.Defs
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Kernel Estimates for Point-Interaction Green's Functions

This module develops the special-function and heat-type Schrödinger kernel machinery underlying
the Green's function for arbitrary self-adjoint point interactions at the origin on `ℝ \ {0}` in
Peter Schlosser, *Time evolution of superoscillations for the Schrödinger equation in
`ℝ \ {0}`*, `arXiv:2203.10055v1`, proved from scratch under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2203.10055».scaledErfcLambda`: the entire scaled complementary error function
  `Λ(z) = exp(z^2) * erfc(z)`, together with its half-line Laplace-Gaussian integral
  representation and right-half-plane decay bounds on `Λ` and `Λ'`.
* `Papers.«arxiv-2203.10055».tendsto_erf_div_sqrt_I_atTop`,
  `Papers.«arxiv-2203.10055».tendsto_erf_div_sqrt_I_atBot`,
  `Papers.«arxiv-2203.10055».exists_norm_erf_div_sqrt_I_le`: Fresnel-line limits `erf(w / √i) → ±1`
  as `w → ±∞` and global boundedness on `ℝ`.
* `Papers.«arxiv-2203.10055».pointKernelFree`, `pointKernelG0`, `pointKernelG1`: elementary
  free, reflected Gaussian, and scaled-`erfc` Schrödinger kernels, with their PDE, boundary
  limits at `0±`, distributional initial limits, and reduced-kernel sector bounds.

## Source correspondence

* `main.tex:1045-1047` (`Eq_Lambda`) — `scaledErfcLambda`, `scaledErfcLambda_eq_integral_Ioi`
* `main.tex:1090-1096` (`Eq_G01free`) — `pointKernelG0`, `pointKernelG1`, `pointKernelFree`
* `main.tex:1098-1121` (`Eq_Gfree_initial`, `Eq_G1_initial`, `Eq_G0_initial`) — Fresnel limits,
  right-half-plane bounds on `scaledErfcLambda`, and initial-value convergence
* `main.tex:1125-1141` — reduced Green's kernel modulus and derivative estimates on `S_α`

## Formalization notes

In the internal proof display `main.tex:1093` (`Eq_G1`), the exponential factor is printed as
`exp((|x| + z)^2 / (4 i t))` rather than `exp(-(|x| + z)^2 / (4 i t))` as in the defining Green's
function `main.tex:1050` (`Eq_G_point`). `pointKernelG1` uses `exp(-(|x| + z)^2 / (4 i t))` so
that the holomorphic extension agrees with `Eq_G_point` on `ℝ \ {0}` and satisfies the free
Schrödinger equation and reduced-kernel bounds used in lines `1097-1141`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real Interval

namespace Papers.arxiv_2203_10055

/-! ### Complex half-powers of `i t`, `i π t`, and sector inequalities -/

private lemma sqrt_I_eq_exp :
    (Complex.I : ℂ) ^ (1 / 2 : ℂ) = Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring

/-- Square identity `(√i)^2 = i` for the principal complex half-power. -/
theorem sq_sqrt_I : ((Complex.I : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = Complex.I := by
  rw [sqrt_I_eq_exp, ← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Complex.I * (Real.pi / 4 : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

private lemma sqrt_I_ne_zero : (Complex.I : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [sqrt_I_eq_exp]; exact Complex.exp_ne_zero _

/-- Unit-modulus identity `‖√i‖ = 1` for the principal complex half-power. -/
theorem norm_sqrt_I : ‖(Complex.I : ℂ) ^ (1 / 2 : ℂ)‖ = 1 := by
  rw [sqrt_I_eq_exp, show Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma sqrt_I_eq_one_add_I_div_sqrt_two :
    (Complex.I : ℂ) ^ (1 / 2 : ℂ) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [sqrt_I_eq_exp, show Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  push_cast; field_simp [hs2]; linear_combination (1 + Complex.I) * hsq

private lemma inv_sqrt_I_eq_one_sub_I_div_sqrt_two :
    ((Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [sqrt_I_eq_one_add_I_div_sqrt_two]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  field_simp [hs2]
  rw [show (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 by ring, Complex.I_sq, hsq]
  norm_num

/-- Factorization `(i r)^{1/2} = √r * √i` for `r > 0`. -/
theorem cpow_I_mul_ofReal_half {r : ℝ} (hr : 0 < r) :
    (Complex.I * (r : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
  have hne : Complex.I * (r : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [Complex.cpow_def_of_ne_zero hne]
  have hlog : Complex.log (Complex.I * (r : ℂ)) =
      (Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr.le]; simp
    · rw [Complex.log_im, mul_comm, Complex.arg_real_mul _ hr, Complex.arg_I]; simp
  rw [hlog, sqrt_I_eq_exp,
    show ((Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log r / 2 : ℝ) : ℂ) + Complex.I * (Real.pi / 4 : ℂ) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf

/-- Factorization `(i π t)^{1/2} = √π * √t * √i` for `t > 0`. -/
theorem cpow_I_mul_pi_mul_ofReal_half {t : ℝ} (ht : 0 < t) :
    (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (Real.sqrt t : ℂ) * (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
  rw [show Complex.I * (Real.pi : ℂ) * (t : ℂ) = Complex.I * ((Real.pi * t : ℝ) : ℂ) by
    push_cast; ring, cpow_I_mul_ofReal_half (mul_pos Real.pi_pos ht),
    Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul, mul_assoc]

/-- Every point `z ∈ S_{π/4}^+` satisfies `0 < Re(z)` and `0 ≤ Im(z)`. -/
theorem sectorPos_pi_div_four_re_pos_and_im_nonneg {z : ℂ} (hz : z ∈ sectorPos (Real.pi / 4)) :
    0 < z.re ∧ 0 ≤ z.im := by
  rw [mem_sectorPos_iff] at hz
  rcases hz with ⟨hz0, h0, hle⟩
  refine ⟨?_, Complex.arg_nonneg_iff.mp h0⟩
  have hcos : 0 < Real.cos z.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre : z.re = ‖z‖ * Real.cos z.arg := by
    have h := Complex.cos_arg hz0; field_simp [norm_ne_zero_iff.mpr hz0] at h; linarith
  rw [hre]; exact mul_pos (norm_pos_iff.mpr hz0) hcos

/-! ### Scaled complementary error function `Λ(z) = exp(z^2) erfc(z)` -/

/-- The entire scaled complementary error function `Λ(z) = exp(z^2) * erfc(z)`. -/
def scaledErfcLambda (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * Complex.erfc z

theorem scaledErfcLambda_def :
    scaledErfcLambda = fun z : ℂ ↦ Complex.exp (z ^ 2) * Complex.erfc z := by rfl

theorem scaledErfcLambda_apply (z : ℂ) :
    scaledErfcLambda z = Complex.exp (z ^ 2) * Complex.erfc z := by rfl

@[simp]
theorem scaledErfcLambda_zero : scaledErfcLambda 0 = 1 := by simp [scaledErfcLambda]

theorem hasDerivAt_scaledErfcLambda (z : ℂ) :
    HasDerivAt scaledErfcLambda
      (2 * z * scaledErfcLambda z - (2 / Real.sqrt Real.pi : ℂ)) z := by
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2))
      (Complex.exp (z ^ 2) * (2 * z)) z := by
    simpa [Function.comp_def, pow_one] using
      (Complex.hasDerivAt_exp (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  refine (hexp.mul (Complex.hasDerivAt_erfc z)).congr_deriv ?_
  have hcancel : Complex.exp (z ^ 2) * Complex.exp (-z ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [show Complex.exp (z ^ 2) * (2 * z) * Complex.erfc z +
        Complex.exp (z ^ 2) * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)) =
      2 * z * (Complex.exp (z ^ 2) * Complex.erfc z) -
        (2 / Real.sqrt Real.pi : ℂ) * (Complex.exp (z ^ 2) * Complex.exp (-z ^ 2)) by ring,
    hcancel, mul_one, scaledErfcLambda_apply]

theorem deriv_scaledErfcLambda (z : ℂ) :
    deriv scaledErfcLambda z = 2 * z * scaledErfcLambda z - (2 / Real.sqrt Real.pi : ℂ) :=
  (hasDerivAt_scaledErfcLambda z).deriv

theorem differentiable_scaledErfcLambda : Differentiable ℂ scaledErfcLambda :=
  fun z ↦ (hasDerivAt_scaledErfcLambda z).differentiableAt

@[fun_prop]
theorem continuous_scaledErfcLambda : Continuous scaledErfcLambda :=
  differentiable_scaledErfcLambda.continuous

private lemma exp_neg_sq_sub_two_mul_eq (z : ℂ) (s : ℝ) :
    Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ)) =
      Complex.exp (z ^ 2) * Complex.exp (-(z + (s : ℂ)) ^ 2) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma re_neg_sq_sub_two_mul (z : ℂ) (s : ℝ) :
    (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ)).re = -s ^ 2 - 2 * z.re * s := by simp [sq]

private lemma integrableOn_exp_neg_sq_sub_two_mul (z : ℂ) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((Complex.integrableOn_exp_neg_add_ofReal_sq z 0).const_mul (Complex.exp (z ^ 2)))
    (fun s _ ↦ (exp_neg_sq_sub_two_mul_eq z s).symm) measurableSet_Ioi

/-- Half-line Gaussian-Laplace integral representation of `scaledErfcLambda`. -/
theorem scaledErfcLambda_eq_integral_Ioi (z : ℂ) :
    scaledErfcLambda z =
      (2 / Real.sqrt Real.pi : ℂ) *
        ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ)) := by
  rw [scaledErfcLambda_apply, Complex.erfc_eq_integral_Ioi z]
  have heq : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ)) =
      Complex.exp (z ^ 2) * ∫ s in Ioi (0 : ℝ), Complex.exp (-(z + (s : ℂ)) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ exp_neg_sq_sub_two_mul_eq z s
  rw [heq]; ring

/-- Modulus monotonicity bound `‖Λ(z)‖ ≤ erfc(r) * exp(r^2)` for all `r ≤ Re(z)`. -/
theorem norm_scaledErfcLambda_le_of_re_ge {z : ℂ} {r : ℝ} (hr : r ≤ z.re) :
    ‖scaledErfcLambda z‖ ≤ TauCeti.Real.erfc r * Real.exp (r ^ 2) := by
  have hpref : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
    rw [show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  have hint_r : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 - 2 * r * s)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_exp_neg_sq_sub_two_mul (r : ℂ)).norm
      (fun s _ ↦ ?_) measurableSet_Ioi
    rw [Complex.norm_exp]; congr 1; simp [sq]
  have hle_pt : ∀ s ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ))‖ ≤ Real.exp (-s ^ 2 - 2 * r * s) :=
    fun s hs ↦ by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      rw [re_neg_sq_sub_two_mul z s]; nlinarith [mem_Ioi.mp hs]
  have hint_trans : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 - 2 * r * s) =
      Real.exp (r ^ 2) * (Real.sqrt Real.pi / 2 * TauCeti.Real.erfc r) := by
    have hcongr : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 - 2 * r * s) =
        Real.exp (r ^ 2) * ∫ s in Ioi (0 : ℝ), Real.exp (-(r + s) ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hcongr]; congr 1
    let e := MeasurableEquiv.addLeft r
    have hmp : MeasurePreserving e volume volume :=
      measurePreserving_add_left (volume : Measure ℝ) r
    have hpre : e ⁻¹' Ioi r = Ioi (0 : ℝ) := by ext s; simp [e]
    have hchg := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Ioi r)
    rw [hpre] at hchg; simpa [e, TauCeti.Real.integral_Ioi_exp_neg_sq r] using hchg
  rw [scaledErfcLambda_eq_integral_Ioi z, norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (integrableOn_exp_neg_sq_sub_two_mul z).norm hint_r
      measurableSet_Ioi hle_pt)) (by positivity)).trans_eq ?_
  rw [hint_trans]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Right-half-plane decay bound `‖Λ(z)‖ ≤ 1 / (√π * Re(z))` for `0 < Re(z)`. -/
theorem norm_scaledErfcLambda_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖scaledErfcLambda z‖ ≤ 1 / (Real.sqrt Real.pi * z.re) := by
  have h1 := norm_scaledErfcLambda_le_of_re_ge (le_refl z.re)
  have h2 := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hz
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at h2
  refine h1.trans ((mul_lt_mul_of_pos_right h2 (Real.exp_pos _)).le.trans_eq ?_)
  rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div]

private lemma integrableOn_mul_exp_neg_sq_sub_two_mul (z : ℂ) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ))) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun s : ℝ ↦ Real.exp (2 * z.re ^ 2 + 1) * Real.exp (-((s + 2 * z.re) ^ 2) / 2)) (Ioi 0) := by
    have h0 := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ))
      (by positivity)).comp_add_right (2 * z.re)
    refine ((h0.const_mul (Real.exp (2 * z.re ^ 2 + 1))).congr
      (Filter.Eventually.of_forall fun s ↦ ?_)).integrableOn
    dsimp only [Function.comp_def]; congr 2; ring
  have hcont : Continuous
      (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ))) := by fun_prop
  refine Integrable.mono' hdom hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [norm_mul, Complex.norm_of_nonneg hs0.le, Complex.norm_exp, re_neg_sq_sub_two_mul z s]
  have hs_le : s ≤ Real.exp (s ^ 2 / 2 + 1) := by
    linarith [show s ≤ s ^ 2 / 2 + 1 by nlinarith [sq_nonneg (s - 1)],
      Real.add_one_le_exp (s ^ 2 / 2 + 1)]
  refine (mul_le_mul_of_nonneg_right hs_le (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Integral representation of `deriv scaledErfcLambda` on `ℂ`. -/
theorem deriv_scaledErfcLambda_eq_integral_Ioi (z : ℂ) :
    deriv scaledErfcLambda z =
      -(4 / Real.sqrt Real.pi : ℂ) *
        ∫ s in Ioi (0 : ℝ), (s : ℂ) * Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) ^ 2 - 2 * z * (s : ℂ))
  let F' : ℝ → ℂ := fun s ↦ (-2 * (s : ℂ) - 2 * z) * F s
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (F' s) s := fun s _ ↦ by
    have hu : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (s : ℂ)) s := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (s : ℂ)).scomp s hu
    have hpoly := (h1.neg.sub (hu.const_mul (2 * z))).congr_deriv
      (by ring : _ = -2 * (s : ℂ) - 2 * z)
    exact ((Complex.hasDerivAt_exp _).scomp s hpoly).congr_deriv (by dsimp only [F, F']; simp)
  have hint1 : IntegrableOn (fun s : ℝ ↦ -2 * ((s : ℂ) * F s)) (Ioi 0) :=
    (integrableOn_mul_exp_neg_sq_sub_two_mul z).const_mul (-2)
  have hint2 : IntegrableOn (fun s : ℝ ↦ -2 * z * F s) (Ioi 0) :=
    (integrableOn_exp_neg_sq_sub_two_mul z).const_mul (-2 * z)
  have hint : IntegrableOn F' (Ioi 0) := IntegrableOn.congr_fun (hint1.add hint2)
    (fun s _ ↦ by dsimp only [F', Pi.add_apply]; ring) measurableSet_Ioi
  have htop : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun s : ℝ ↦ ‖F s‖) = fun s : ℝ ↦ Real.exp (z.re ^ 2 - (z.re + s) ^ 2) := by
      ext s; dsimp only [F]; rw [Complex.norm_exp]; congr 1
      rw [re_neg_sq_sub_two_mul z s]; ring
    rw [hnorm]
    have hsq : Tendsto (fun s : ℝ ↦ (z.re + s) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_left atTop z.re tendsto_id)
    exact Real.tendsto_exp_atBot.comp (by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [show F 0 = 1 by simp [F], zero_sub, show ∫ s in Ioi (0 : ℝ), F' s =
      -2 * (∫ s in Ioi (0 : ℝ), (s : ℂ) * F s) + -2 * z * ∫ s in Ioi (0 : ℝ), F s by
    rw [show F' = fun s : ℝ ↦ -2 * ((s : ℂ) * F s) + -2 * z * F s from funext fun s ↦ by ring,
      MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] ] at hftc
  rw [deriv_scaledErfcLambda, scaledErfcLambda_eq_integral_Ioi]
  linear_combination -(2 / Real.sqrt Real.pi : ℂ) * hftc

/-- Right-half-plane derivative bound `‖Λ'(z)‖ ≤ 1 / (√π * Re(z)^2)` for `0 < Re(z)`. -/
theorem norm_deriv_scaledErfcLambda_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖deriv scaledErfcLambda z‖ ≤ 1 / (Real.sqrt Real.pi * z.re ^ 2) := by
  let a : ℝ := z.re
  have ha : 0 < a := hz
  let G : ℝ → ℝ := fun s ↦ -(2 * a * s + 1) / (4 * a ^ 2) * Real.exp (-2 * a * s)
  have hG_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt G (s * Real.exp (-2 * a * s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(2 * a * u + 1) / (4 * a ^ 2))
        (-(2 * a) / (4 * a ^ 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * a * u + 1) (2 * a) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * a) |>.add_const 1
      exact h1.neg.div_const (4 * a ^ 2)
    have hinner : HasDerivAt (fun u : ℝ ↦ -2 * a * u) (-2 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * a)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * a * u))
        (Real.exp (-2 * a * s) * (-2 * a)) s :=
      (Real.hasDerivAt_exp (-2 * a * s)).comp s hinner
    exact (hlin.mul hexp).congr_deriv (by field_simp [ha.ne']; ring)
  have hG_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * Real.exp (-2 * a * s) :=
    fun s hs ↦ mul_nonneg (mem_Ioi.mp hs).le (Real.exp_nonneg _)
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have hmul : Tendsto (fun s : ℝ ↦ 2 * a * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * a) tendsto_id
    have ht1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    have ht2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum := ((ht1.comp hmul).const_mul (-(1 / (4 * a ^ 2)))).sub
      ((ht2.comp hmul).const_mul (1 / (4 * a ^ 2)))
    simp only [mul_zero, sub_self, Function.comp_def] at hsum
    exact hsum.congr fun s ↦ by dsimp only [G]; ring_nf
  have hint_val := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG_nonneg hG_top
  rw [show G 0 = -1 / (4 * a ^ 2) by dsimp only [G]; simp, zero_sub, neg_div, neg_neg] at hint_val
  have hint_maj : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-2 * a * s)) (Ioi 0) := by
    by_contra hnot
    rw [MeasureTheory.integral_undef hnot] at hint_val
    linarith [show 0 < 1 / (4 * a ^ 2) by positivity]
  have hpref : ‖-(4 / Real.sqrt Real.pi : ℂ)‖ = 4 / Real.sqrt Real.pi := by
    rw [norm_neg,
      show (4 / Real.sqrt Real.pi : ℂ) = ((4 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [deriv_scaledErfcLambda_eq_integral_Ioi z, norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (integrableOn_mul_exp_neg_sq_sub_two_mul z).norm hint_maj
      measurableSet_Ioi fun s hs ↦ ?_)) (by positivity)).trans_eq ?_
  · have hs0 : 0 < s := mem_Ioi.mp hs
    rw [norm_mul, Complex.norm_of_nonneg hs0.le, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [re_neg_sq_sub_two_mul z s]; dsimp only [a]; nlinarith [sq_nonneg s])) hs0.le
  · rw [hint_val]; dsimp only [a]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hz.ne']

/-! ### Fresnel-line limits and global boundedness of `erf(w / √i)` -/

private lemma norm_erf_div_sqrt_I_sub_erf_ofReal_le {R : ℝ} (hR : 0 < R) :
    ‖Complex.erf ((R : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)) - Complex.erf (R : ℂ)‖ ≤
      Real.sqrt Real.pi / (2 * R) := by
  let γ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let γ' : ℝ → ℂ := fun θ ↦ -Complex.I * (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt γ (γ' θ) θ := fun θ _ ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)))
        ((-Complex.I) * Complex.exp (-Complex.I * (θ : ℂ))) θ := by
      simpa [Function.comp_def, smul_eq_mul] using
        (Complex.hasDerivAt_exp (-Complex.I * (θ : ℂ))).scomp θ hinner
    exact (hexp.const_mul (R : ℂ)).congr_deriv (by dsimp only [γ']; ring)
  have hpath := Complex.erf_sub_erf_eq_integral_of_hasDerivAt hpi4
    (by dsimp only [γ]; fun_prop) hderiv
    ((by dsimp only [γ, γ']; fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 4))
  have hγ1 : γ (Real.pi / 4) = (R : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
    dsimp only [γ]
    rw [sqrt_I_eq_exp, eq_div_iff (Complex.exp_ne_zero _), mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (Real.pi / 4 : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, mul_one]
  rw [show γ 0 = (R : ℂ) by simp [γ], hγ1] at hpath
  have hpt_bound : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖γ' θ * Complex.exp (-γ θ ^ 2)‖ ≤
        R * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ)) := fun θ hθ ↦ by
    have hnorm_γ' : ‖γ' θ‖ = R := by
      dsimp only [γ']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hR.le,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (-γ θ ^ 2).re = -R ^ 2 * Real.cos (2 * θ) := by
      have hsq : -γ θ ^ 2 = -(R ^ 2 : ℂ) * Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [γ]; rw [mul_pow, ← Complex.exp_nat_mul, ← neg_mul]; congr 2; push_cast; ring
      rw [hsq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
        Complex.neg_re, ← Complex.ofReal_pow, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
      rw [show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg]; ring
    have hcos : 2 / Real.pi * (Real.pi / 2 - 2 * θ) ≤ Real.cos (2 * θ) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.mul_le_sin (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [norm_mul, hnorm_γ', Complex.norm_exp, hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR.le
    linarith [mul_le_mul_of_nonneg_left hcos (sq_nonneg R),
      show -(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ) =
        -(R ^ 2 * (2 / Real.pi * (Real.pi / 2 - 2 * θ))) by ring]
  let Φ : ℝ → ℝ := fun θ ↦
    (Real.pi / (4 * R)) * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ))
  let φ : ℝ → ℝ := fun θ ↦ R * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ))
  have hΦ_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt Φ (φ θ) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - u))
        ((4 / Real.pi) * R ^ 2) θ :=
      (((hasDerivAt_id θ).const_sub (Real.pi / 4)).const_mul
        (-(4 / Real.pi) * R ^ 2)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp θ hlin |>.const_mul (Real.pi / (4 * R))).congr_deriv
      (by dsimp only [φ]; field_simp [Real.pi_pos.ne', hR.ne'])
  have hΦ_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi4
    (by dsimp only [Φ]; fun_prop) hΦ_deriv
    ((by dsimp only [φ]; fun_prop : Continuous φ).intervalIntegrable 0 (Real.pi / 4))
  have hnorm_int : ‖∫ θ in (0 : ℝ)..(Real.pi / 4), γ' θ * Complex.exp (-γ θ ^ 2)‖ ≤
      Real.pi / (4 * R) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hpi4
      (Filter.Eventually.of_forall fun θ hθ ↦ hpt_bound θ ⟨hθ.1.le, hθ.2⟩)
      ((by dsimp only [φ]; fun_prop : Continuous φ).intervalIntegrable 0 (Real.pi / 4))).trans ?_
    rw [hΦ_int]
    linarith [show Φ (Real.pi / 4) = Real.pi / (4 * R) by dsimp only [Φ]; simp,
      show 0 ≤ Φ 0 by dsimp only [Φ]; positivity]
  have hpref : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
    rw [show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [hpath, norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq ?_
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hR.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Positive-ray Fresnel error-function limit `erf(w / √i) → 1` as `w → +∞`. -/
theorem tendsto_erf_div_sqrt_I_atTop :
    Tendsto (fun w : ℝ ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))) atTop (𝓝 1) := by
  have hmaj : Tendsto (fun R : ℝ ↦ Real.sqrt Real.pi / (2 * R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2) tendsto_id)
  have hdiff : Tendsto (fun w : ℝ ↦
      Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)) - Complex.erf (w : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact norm_erf_div_sqrt_I_sub_erf_ofReal_le hR
  have hreal : Tendsto (fun w : ℝ ↦ Complex.erf (w : ℂ)) atTop (𝓝 1) := by
    simpa [zero_add] using Complex.tendsto_erf_add_ofReal_atTop 0
  simpa using hdiff.add hreal

/-- Negative-ray Fresnel error-function limit `erf(w / √i) → -1` as `w → -∞`. -/
theorem tendsto_erf_div_sqrt_I_atBot :
    Tendsto (fun w : ℝ ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)))
      atBot (𝓝 (-1)) := by
  refine (tendsto_erf_div_sqrt_I_atTop.neg.comp tendsto_neg_atBot_atTop).congr fun w ↦ ?_
  simp only [Function.comp_def, Complex.ofReal_neg, neg_div, Complex.erf_neg, neg_neg]

/-- Global uniform boundedness of `w ↦ erf(w / √i)` on `ℝ`. -/
theorem exists_norm_erf_div_sqrt_I_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ,
      ‖Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))‖ ≤ M := by
  let f : ℝ → ℂ := fun w ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))
  have hf_cont : Continuous f :=
    Complex.differentiable_erf.continuous.comp (Complex.continuous_ofReal.div_const _)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp <|
    tendsto_erf_div_sqrt_I_atTop.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp <|
    tendsto_erf_div_sqrt_I_atBot.norm.eventually (gt_mem_nhds (by norm_num : ‖(-1 : ℂ)‖ < 2))
  let R : ℝ := max (|R₁| + 1) (|R₂| + 1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hf_cont.continuousOn
  refine ⟨max 2 (max C 0), by positivity, fun w ↦ ?_⟩
  by_cases hw1 : R₁ ≤ w
  · exact (hR₁ w hw1).le.trans (le_max_left _ _)
  · by_cases hw2 : w ≤ R₂
    · exact (hR₂ w hw2).le.trans (le_max_left _ _)
    · push Not at hw1 hw2
      have hw_mem : w ∈ Icc (-R) R := by
        constructor <;> linarith [le_max_left (|R₁| + 1) (|R₂| + 1),
          le_max_right (|R₁| + 1) (|R₂| + 1), neg_abs_le R₁, le_abs_self R₁,
          neg_abs_le R₂, le_abs_self R₂]
      exact (hC w hw_mem).trans ((le_max_left C 0).trans (le_max_right 2 _))

/-! ### Elementary Schrödinger kernels `G_free`, `G_0`, and `G_1` -/

/-- Free 1D Schrödinger Green's kernel `(2 √(i π t))⁻¹ exp(-(x - z)^2 / (4 i t))`. -/
def pointKernelFree (t x : ℝ) (z : ℂ) : ℂ :=
  1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp (-((x : ℂ) - z) ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointKernelFree_def (t x : ℝ) (z : ℂ) :
    pointKernelFree t x z =
      1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-((x : ℂ) - z) ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

/-- Reflected Gaussian kernel `G_0(t, x, z) = (2 √(i π t))⁻¹ exp(-(|x| + z)^2 / (4 i t))`. -/
def pointKernelG0 (t x : ℝ) (z : ℂ) : ℂ :=
  1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp (-(((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointKernelG0_def (t x : ℝ) (z : ℂ) :
    pointKernelG0 t x z =
      1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-(((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

/-- Reflected scaled-`erfc` kernel `G_1(t, x, z; ω)`. -/
def pointKernelG1 (ω t x : ℝ) (z : ℂ) : ℂ :=
  scaledErfcLambda
    ((((|x| : ℝ) : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp (-(((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointKernelG1_def (ω t x : ℝ) (z : ℂ) :
    pointKernelG1 ω t x z =
      scaledErfcLambda
        ((((|x| : ℝ) : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-(((|x| : ℝ) : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

/-- Smooth 1D Gaussian profile `(2 √(i π t))⁻¹ exp(-u^2 / (4 i t))`. -/
def pointGaussProfile (t : ℝ) (u : ℂ) : ℂ :=
  1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointGaussProfile_def (t : ℝ) (u : ℂ) :
    pointGaussProfile t u =
      1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

/-- Smooth 1D scaled-`erfc` profile `Λ(u / (2 √(i t)) + ω √(i t)) exp(-u^2 / (4 i t))`. -/
def pointErfcProfile (ω t : ℝ) (u : ℂ) : ℂ :=
  scaledErfcLambda
    (u / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
    Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ)))

theorem pointErfcProfile_def (ω t : ℝ) (u : ℂ) :
    pointErfcProfile ω t u =
      scaledErfcLambda
        (u / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))) := by rfl

private lemma cpow_I_mul_ofReal_ne_zero {t : ℝ} (ht : 0 < t) :
    (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [cpow_I_mul_ofReal_half ht]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne') sqrt_I_ne_zero

private lemma sq_cpow_I_mul_ofReal_half {t : ℝ} (ht : 0 < t) :
    ((Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = Complex.I * (t : ℂ) := by
  rw [cpow_I_mul_ofReal_half ht, mul_pow, sq_sqrt_I, ← Complex.ofReal_pow, Real.sq_sqrt ht.le,
    mul_comm]

/-- Exponential-times-`erfc` form of `pointErfcProfile` for `t > 0`. -/
theorem pointErfcProfile_eq_exp_mul_erfc {ω t : ℝ} (ht : 0 < t) (u : ℂ) :
    pointErfcProfile ω t u =
      Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
        Complex.erfc (u / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) := by
  dsimp only [pointErfcProfile]
  rw [scaledErfcLambda_apply, mul_right_comm, ← Complex.exp_add]; congr 2
  set s : ℂ := (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_I_mul_ofReal_ne_zero ht
  have hssq : s ^ 2 = Complex.I * (t : ℂ) := sq_cpow_I_mul_ofReal_half ht
  rw [show 4 * Complex.I * (t : ℂ) = 4 * s ^ 2 by rw [hssq]; ring]
  field_simp [hs0]; rw [hssq]; ring

/-- Exponential-times-`erfc` form of `pointKernelG1` for `t > 0`. -/
theorem pointKernelG1_eq_exp_mul_erfc {ω t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ) :
    pointKernelG1 ω t x z =
      Complex.exp ((ω : ℂ) * (((|x| : ℝ) : ℂ) + z) + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
        Complex.erfc ((((|x| : ℝ) : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
          (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) :=
  pointErfcProfile_eq_exp_mul_erfc ht (((|x| : ℝ) : ℂ) + z)

/-- Nonvanishing of `pointKernelG0` for `t > 0`. -/
theorem pointKernelG0_ne_zero {t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ) :
    pointKernelG0 t x z ≠ 0 := by
  rw [pointKernelG0_def, cpow_I_mul_pi_mul_ofReal_half ht]
  refine mul_ne_zero (one_div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')) sqrt_I_ne_zero)))
    (Complex.exp_ne_zero _)

/-- First derivative of `pointGaussProfile t` with respect to `u`. -/
theorem hasDerivAt_pointGaussProfile_u {t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (pointGaussProfile t)
      ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u) u := by
  dsimp only [pointGaussProfile]
  have hquad : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / (4 * Complex.I * (t : ℂ)))
      (-(2 * u) / (4 * Complex.I * (t : ℂ))) u := by
    simpa [pow_one] using (hasDerivAt_pow 2 u).neg.div_const (4 * Complex.I * (t : ℂ))
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2 / (4 * Complex.I * (t : ℂ))))
      (Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))) *
        (-(2 * u) / (4 * Complex.I * (t : ℂ)))) u := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp u hquad
  refine (hexp.const_mul _).congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht0, Complex.I_ne_zero]
  ring

/-- Second derivative of `pointGaussProfile t` with respect to `u`. -/
theorem hasDerivAt_pointGaussProfile_uu {t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (-w / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t w)
      ((-1 / (2 * Complex.I * (t : ℂ)) + u ^ 2 / (-4 * (t : ℂ) ^ 2)) *
        pointGaussProfile t u) u := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -w / (2 * Complex.I * (t : ℂ)))
      (-1 / (2 * Complex.I * (t : ℂ))) u :=
    (hasDerivAt_id u).neg.div_const (2 * Complex.I * (t : ℂ))
  refine (hlin.mul (hasDerivAt_pointGaussProfile_u ht u)).congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht0, Complex.I_ne_zero]
  linear_combination 4 * u ^ 2 * pointGaussProfile t u * Complex.I_sq

private lemma hasDerivAt_ofReal_sqrt_inv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ)⁻¹)
      (-(((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) / (Real.sqrt t : ℂ) ^ 2) t := by
  have h1 := ((Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne').ofReal_comp
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.inv_apply]; exact (Complex.ofReal_inv (Real.sqrt s)).symm
  · push_cast; rfl

theorem hasDerivAt_pointGaussProfile_t {t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (fun s : ℝ ↦ pointGaussProfile s u)
      ((-1 / (2 * (t : ℂ)) + u ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2)) * pointGaussProfile t u) t := by
  let c : ℂ := 1 / (2 * (Real.sqrt Real.pi : ℂ) * (Complex.I : ℂ) ^ (1 / 2 : ℂ))
  let g : ℝ → ℂ := fun s ↦
    c * ((Real.sqrt s : ℂ)⁻¹ * Complex.exp (-u ^ 2 / (4 * Complex.I * (s : ℂ))))
  have heq : g =ᶠ[𝓝 t] fun s : ℝ ↦ pointGaussProfile s u := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    dsimp only [g, c, pointGaussProfile]; rw [cpow_I_mul_pi_mul_ofReal_half hs]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne', sqrt_I_ne_zero]
  have hst0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -u ^ 2 / (4 * Complex.I * (s : ℂ)))
      (u ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2)) t := by
    have hinv_t : HasDerivAt (fun s : ℝ ↦ ((s : ℂ))⁻¹) (-1 / (t : ℂ) ^ 2) t :=
      (((hasDerivAt_inv ht.ne').ofReal_comp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (Complex.ofReal_inv s).symm)).congr_deriv
        (by push_cast; ring)
    exact ((hinv_t.const_mul (-u ^ 2 / (4 * Complex.I))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; field_simp [Complex.I_ne_zero])
      |>.congr_deriv (by field_simp [Complex.I_ne_zero, ht0]))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-u ^ 2 / (4 * Complex.I * (s : ℂ))))
      (u ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2) *
        Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ)))) t := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp _).scomp t hexp_arg
  refine ((((hasDerivAt_ofReal_sqrt_inv ht).mul hexp).const_mul c).congr_deriv
    ?_).congr_of_eventuallyEq heq.symm
  dsimp only [c, pointGaussProfile]; rw [cpow_I_mul_pi_mul_ofReal_half ht]
  have hsq_t : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  push_cast; rw [hsq_t]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
    hst0, sqrt_I_ne_zero, ht0, Complex.I_ne_zero]

theorem hasDerivAt_pointErfcProfile_u {ω t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (pointErfcProfile ω t)
      ((ω : ℂ) * pointErfcProfile ω t u - 2 * pointGaussProfile t u) u := by
  rw [funext (pointErfcProfile_eq_exp_mul_erfc ht)]
  set s : ℂ := (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)
  set ζ : ℂ := u / (2 * s) + (ω : ℂ) * s
  have hexp : HasDerivAt (fun w : ℂ ↦
      Complex.exp ((ω : ℂ) * w + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)))
      (Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) * (ω : ℂ)) u := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (ω : ℂ) * w + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ))
        (ω : ℂ) u := by
      simpa using
        (hasDerivAt_id u).const_mul (ω : ℂ) |>.add_const (Complex.I * (ω : ℂ) ^ 2 * (t : ℂ))
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp u hlin
  have herfc : HasDerivAt (fun w : ℂ ↦ Complex.erfc (w / (2 * s) + (ω : ℂ) * s))
      (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2)) * (1 / (2 * s))) u := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w / (2 * s) + (ω : ℂ) * s) (1 / (2 * s)) u := by
      simpa using (hasDerivAt_id u).div_const (2 * s) |>.add_const ((ω : ℂ) * s)
    simpa [Function.comp_def, ζ] using (Complex.hasDerivAt_erfc ζ).comp u hlin
  refine (hexp.mul herfc).congr_deriv ?_
  have hs0 : s ≠ 0 := cpow_I_mul_ofReal_ne_zero ht
  have hssq : s ^ 2 = Complex.I * (t : ℂ) := sq_cpow_I_mul_ofReal_half ht
  have hexp_prod :
      Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (-ζ ^ 2) =
      Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [ζ]
    rw [show 4 * Complex.I * (t : ℂ) = 4 * s ^ 2 by rw [hssq]; ring]
    field_simp [hs0]; rw [hssq]; ring
  dsimp only [pointGaussProfile]
  rw [show (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) * s by
    dsimp only [s]; rw [cpow_I_mul_pi_mul_ofReal_half ht, cpow_I_mul_ofReal_half ht, mul_assoc] ]
  have hterm : Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
        (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2)) * (1 / (2 * s))) =
      -(2 * (1 / (2 * ((Real.sqrt Real.pi : ℂ) * s)) *
        Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))))) := by
    rw [show Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
        (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2)) * (1 / (2 * s))) =
      -((2 / Real.sqrt Real.pi : ℂ) * (1 / (2 * s))) *
        (Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
          Complex.exp (-ζ ^ 2)) by ring, hexp_prod]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne', hs0]
  rw [hterm]; dsimp only [ζ, s]; ring

theorem hasDerivAt_pointErfcProfile_uu {ω t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (ω : ℂ) * pointErfcProfile ω t w - 2 * pointGaussProfile t w)
      ((ω : ℂ) * ((ω : ℂ) * pointErfcProfile ω t u - 2 * pointGaussProfile t u) -
        2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) u :=
  ((hasDerivAt_pointErfcProfile_u ht u).const_mul (ω : ℂ)).sub
    ((hasDerivAt_pointGaussProfile_u ht u).const_mul 2)

theorem hasDerivAt_pointErfcProfile_t {ω t : ℝ} (ht : 0 < t) (u : ℂ) :
    HasDerivAt (fun s : ℝ ↦ pointErfcProfile ω s u)
      (Complex.I * (ω : ℂ) ^ 2 * pointErfcProfile ω t u -
        ((-u + 2 * Complex.I * (ω : ℂ) * (t : ℂ)) / (t : ℂ)) * pointGaussProfile t u) t := by
  set si : ℂ := (Complex.I : ℂ) ^ (1 / 2 : ℂ)
  let g : ℝ → ℂ := fun s ↦
    Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (s : ℂ)) *
      Complex.erfc (u / (2 * (Real.sqrt s : ℂ) * si) + (ω : ℂ) * (Real.sqrt s : ℂ) * si)
  have heq : g =ᶠ[𝓝 t] fun s : ℝ ↦ pointErfcProfile ω s u := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    dsimp only [g, si]; rw [pointErfcProfile_eq_exp_mul_erfc hs u, cpow_I_mul_ofReal_half hs]
    congr 2; ring
  have hexp : HasDerivAt
      (fun s : ℝ ↦ Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (s : ℂ)))
      (Complex.I * (ω : ℂ) ^ 2 *
        Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (s : ℂ))
        (Complex.I * (ω : ℂ) ^ 2) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (Complex.I * (ω : ℂ) ^ 2) |>.const_add ((ω : ℂ) * u)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp _).scomp t hlin
  have hst0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  set ζ : ℂ := u / (2 * (Real.sqrt t : ℂ) * si) + (ω : ℂ) * (Real.sqrt t : ℂ) * si
  set dζ : ℂ := (u / (2 * si)) *
      (-(((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) / (Real.sqrt t : ℂ) ^ 2) +
    ((ω : ℂ) * si) * ((1 / (2 * Real.sqrt t) : ℝ) : ℂ)
  have harg : HasDerivAt
      (fun s : ℝ ↦ u / (2 * (Real.sqrt s : ℂ) * si) + (ω : ℂ) * (Real.sqrt s : ℂ) * si) dζ t :=
    (((hasDerivAt_ofReal_sqrt_inv ht).const_mul (u / (2 * si))).add
      (((Real.hasDerivAt_sqrt ht.ne').ofReal_comp).const_mul ((ω : ℂ) * si))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have herfc : HasDerivAt
      (fun s : ℝ ↦ Complex.erfc (u / (2 * (Real.sqrt s : ℂ) * si) +
        (ω : ℂ) * (Real.sqrt s : ℂ) * si))
      (dζ * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2))) t := by
    simpa [Function.comp_def, smul_eq_mul, ζ] using (Complex.hasDerivAt_erfc ζ).scomp t harg
  refine ((hexp.mul herfc).congr_deriv ?_).congr_of_eventuallyEq heq.symm
  have hζ_eq : ζ = u / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) := by
    dsimp only [ζ, si]; rw [cpow_I_mul_ofReal_half ht]; ring
  rw [pointErfcProfile_eq_exp_mul_erfc ht u, ← hζ_eq]
  have hsq_t : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  have hsi0 : si ≠ 0 := sqrt_I_ne_zero
  have hsi_sq : si ^ 2 = Complex.I := sq_sqrt_I
  have hexp_prod :
      Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (-ζ ^ 2) =
      Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [ζ]
    rw [show 4 * Complex.I * (t : ℂ) = 4 * (Real.sqrt t : ℂ) ^ 2 * si ^ 2 by
      rw [hsq_t, hsi_sq]; ring]; field_simp [hst0, hsi0]; rw [hsq_t, hsi_sq]; ring
  dsimp only [pointGaussProfile]; rw [cpow_I_mul_pi_mul_ofReal_half ht]
  have hterm :
      Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
        (dζ * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2))) =
      -(((-u + 2 * Complex.I * (ω : ℂ) * (t : ℂ)) / (t : ℂ)) *
        (1 / (2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt t : ℂ) * si)) *
          Complex.exp (-u ^ 2 / (4 * Complex.I * (t : ℂ))))) := by
    rw [show Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
          (dζ * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-ζ ^ 2))) =
        -(dζ * (2 / Real.sqrt Real.pi : ℂ)) *
          (Complex.exp ((ω : ℂ) * u + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ)) *
            Complex.exp (-ζ ^ 2)) by ring, hexp_prod, ← mul_assoc]
    dsimp only [dζ]; push_cast; rw [hsq_t]
    field_simp [hst0, hsi0, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Complex.ofReal_ne_zero.mpr ht.ne']; rw [hsi_sq]; ring
  rw [show (Complex.I : ℂ) ^ (1 / 2 : ℂ) = si from rfl, hterm]; ring

theorem pointGaussProfile_schrodinger {t : ℝ} (ht : 0 < t) (u : ℂ) :
    Complex.I * ((-1 / (2 * (t : ℂ)) + u ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2)) *
        pointGaussProfile t u) =
      -((-1 / (2 * Complex.I * (t : ℂ)) + u ^ 2 / (-4 * (t : ℂ) ^ 2)) * pointGaussProfile t u) := by
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.I_ne_zero]
  linear_combination -4 * (t : ℂ) * pointGaussProfile t u * Complex.I_sq

theorem pointErfcProfile_schrodinger {ω t : ℝ} (ht : 0 < t) (u : ℂ) :
    Complex.I * (Complex.I * (ω : ℂ) ^ 2 * pointErfcProfile ω t u -
        ((-u + 2 * Complex.I * (ω : ℂ) * (t : ℂ)) / (t : ℂ)) * pointGaussProfile t u) =
      -((ω : ℂ) * ((ω : ℂ) * pointErfcProfile ω t u - 2 * pointGaussProfile t u) -
        2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) := by
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Local absolute continuity on an open interval from `HasDerivAt` with continuous derivative. -/
theorem isLocallyACOn_of_hasDerivAt {I : Set ℝ} (hopen : IsOpen I)
    (hconn : I.OrdConnected) (hne : I.Nonempty) {f f' : ℝ → ℂ}
    (hderiv : ∀ s ∈ I, HasDerivAt f (f' s) s) (hcont : ContinuousOn f' I) :
    IsLocallyACOn I f := by
  rw [isLocallyACOn_iff_exists_locallyIntegrableOn hopen hconn hne]
  refine ⟨f', hcont.locallyIntegrableOn hopen.measurableSet, fun x hx y hy ↦ ?_⟩
  have hsub : uIcc x y ⊆ I := hconn.uIcc_subset hx hy
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (hsub hs)) (hcont.mono hsub).intervalIntegrable).symm

/-! ### Initial-value limits for `G_free`, `G_0`, and `G_1` -/

private lemma tendsto_div_two_sqrt_I_mul_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦
      Complex.erf ((c : ℂ) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ))))
      (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun t : ℝ ↦ c / (2 * Real.sqrt t)) (𝓝[>] 0) atTop := by
    have hst : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝 0) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).const_mul 2
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos two_pos (Real.sqrt_pos.mpr ht)
    exact Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hst)
  refine (tendsto_erf_div_sqrt_I_atTop.comp harg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_def]; rw [cpow_I_mul_ofReal_half ht]; congr 1; push_cast; ring

private lemma tendsto_div_two_sqrt_I_mul_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦
      Complex.erf ((c : ℂ) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)))) (𝓝[>] 0) (𝓝 (-1)) := by
  refine ((tendsto_div_two_sqrt_I_mul_of_pos (neg_pos.mpr hc)).neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [Complex.ofReal_neg, neg_div, Complex.erf_neg, neg_neg]

private lemma tendsto_div_two_sqrt_I_mul_of_ne {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦
      Complex.erf ((c : ℂ) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ))))
      (𝓝[>] 0) (𝓝 (realSign c : ℂ)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · simpa [realSign_of_neg hneg] using tendsto_div_two_sqrt_I_mul_of_neg hneg
  · simpa [realSign_of_pos hpos] using tendsto_div_two_sqrt_I_mul_of_pos hpos

private lemma tendsto_integral_pointGaussProfile_affine {a b c σ : ℝ} (hab : a < b) (hσ : σ ≠ 0)
    (ha0 : c + σ * a ≠ 0) (hb0 : c + σ * b ≠ 0) {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ⊤ ψ (Icc a b)) :
    Tendsto (fun t : ℝ ↦ ∫ u in a..b, pointGaussProfile t ((c : ℂ) + (σ : ℂ) * (u : ℂ)) * ψ u)
      (𝓝[>] 0) (𝓝 ((1 / (2 * (σ : ℂ))) * (realSign (c + σ * b) : ℂ) * ψ b -
        (1 / (2 * (σ : ℂ))) * (realSign (c + σ * a) : ℂ) * ψ a -
        ∫ u in a..b, ((1 / (2 * (σ : ℂ))) * (realSign (c + σ * u) : ℂ)) *
          derivWithin ψ (Icc a b) u)) := by
  let ψ' : ℝ → ℂ := derivWithin ψ (Icc a b)
  have hψ_cont : ContinuousOn ψ (Icc a b) := hψ.continuousOn
  have hψ'_cont : ContinuousOn ψ' (Icc a b) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hψ_deriv : ∀ u ∈ Ioo a b, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
    rw [show ψ' u = deriv ψ u from derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
    exact ((hψ.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)).hasDerivAt
  let k : ℂ := 1 / (2 * (σ : ℂ))
  let E : ℝ → ℝ → ℂ := fun t u ↦
    k * Complex.erf (((c + σ * u : ℝ) : ℂ) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)))
  have hE_cont_all : ∀ t : ℝ, Continuous (E t) := fun t ↦ by
    have : Continuous Complex.erf := Complex.differentiable_erf.continuous
    dsimp only [E]; fun_prop
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hibp : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ u in a..b, pointGaussProfile t ((c : ℂ) + (σ : ℂ) * (u : ℂ)) * ψ u) =
        E t b * ψ b - E t a * ψ a - ∫ u in a..b, E t u * ψ' u := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hE_deriv : ∀ u ∈ Ioo a b, HasDerivAt (fun v ↦ E t v * ψ v)
        (pointGaussProfile t ((c : ℂ) + (σ : ℂ) * (u : ℂ)) * ψ u + E t u * ψ' u) u := fun u hu ↦ by
      have haff_u : HasDerivAt (fun v : ℝ ↦ ((c + σ * v : ℝ) : ℂ)) (σ : ℂ) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (σ : ℂ)).const_add (c : ℂ)
      have hlin := haff_u.div_const (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ))
      have herf : HasDerivAt (E t) (pointGaussProfile t ((c : ℂ) + (σ : ℂ) * (u : ℂ))) u := by
        refine (((Complex.hasDerivAt_erf _).scomp u hlin).const_mul k).congr_deriv ?_
        dsimp only [pointGaussProfile, k]; simp only [smul_eq_mul]
        have hs0 := cpow_I_mul_ofReal_ne_zero ht
        have hssq := sq_cpow_I_mul_ofReal_half ht
        have hden : (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ) =
            (Real.sqrt Real.pi : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) := by
          rw [cpow_I_mul_pi_mul_ofReal_half ht, cpow_I_mul_ofReal_half ht, mul_assoc]
        have hexp_eq : -(((c + σ * u : ℝ) : ℂ) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ))) ^ 2 =
            -((c : ℂ) + (σ : ℂ) * (u : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ)) := by
          rw [show 4 * Complex.I * (t : ℂ) =
              4 * ((Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 by rw [hssq]; ring]
          push_cast; field_simp [hs0]; ring
        rw [hden, hexp_eq]
        field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne', hs0, hσc]
      exact herf.mul (hψ_deriv u hu)
    have hint1 : IntervalIntegrable
        (fun u ↦ pointGaussProfile t ((c : ℂ) + (σ : ℂ) * (u : ℂ)) * ψ u) volume a b :=
      ((by dsimp only [pointGaussProfile]; fun_prop : Continuous _).continuousOn.mul
        hψ_cont).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable (fun u ↦ E t u * ψ' u) volume a b :=
      ((hE_cont_all t).continuousOn.mul hψ'_cont).intervalIntegrable_of_Icc hab.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      ((hE_cont_all t).continuousOn.mul hψ_cont) hE_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    dsimp only [Pi.mul_apply] at hftc; linear_combination hftc
  obtain ⟨M, _, hM⟩ := exists_norm_erf_div_sqrt_I_le
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ'_cont
  let B : ℝ := ‖k‖ * M * max Cψ 0
  have hne_vol : ∀ᵐ u : ℝ ∂volume, c + σ * u ≠ 0 := by
    filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ -c / σ by rw [ae_iff]; simp] with u hu hzero
    exact hu (by field_simp [hσ]; linarith)
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ u in a..b, E t u * ψ' u) (𝓝[>] 0)
      (𝓝 (∫ u in a..b, (k * (realSign (c + σ * u) : ℂ)) * ψ' u)) := by
    simp_rw [intervalIntegral.integral_of_le hab.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ B)
      ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact ((hE_cont_all t).continuousOn.mul
        (hψ'_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hE_le : ‖E t u‖ ≤ ‖k‖ * M := by
        dsimp only [E]
        rw [cpow_I_mul_ofReal_half ht,
          show ((c + σ * u : ℝ) : ℂ) / (2 * ((Real.sqrt t : ℂ) * (Complex.I : ℂ) ^ (1 / 2 : ℂ))) =
            (((c + σ * u) / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) by
            push_cast; ring, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg k)
      rw [norm_mul]
      exact mul_le_mul hE_le ((hCψ u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_of_ae hne_vol] with u hu
      simpa [E] using ((tendsto_div_two_sqrt_I_mul_of_ne hu).const_mul k).mul_const (ψ' u)
  exact ((((tendsto_div_two_sqrt_I_mul_of_ne hb0).const_mul k |>.mul_const (ψ b)).sub
    ((tendsto_div_two_sqrt_I_mul_of_ne ha0).const_mul k |>.mul_const (ψ a))).sub
      hint_lim).congr' (hibp.mono fun t ht ↦ ht.symm)

/-- Free-kernel initial-value limit on `[-x₀, x₀]` for `|x| < x₀`. -/
theorem tendsto_integral_pointKernelFree {x x₀ : ℝ} (hxx₀ : |x| < x₀) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (-x₀)..x₀, pointKernelFree t x y * φ y) (𝓝[>] 0) (𝓝 (φ x)) := by
  have hx_lt : -x₀ < x ∧ x < x₀ := abs_lt.mp hxx₀
  have hlt : -x₀ < x₀ := by linarith
  let φ' : ℝ → ℂ := derivWithin φ (Icc (-x₀) x₀)
  have hφ_cont : ContinuousOn φ (Icc (-x₀) x₀) := hφ.continuousOn
  have hφ'_cont : ContinuousOn φ' (Icc (-x₀) x₀) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) (by simp)
  have hφ_deriv : ∀ y ∈ Ioo (-x₀) x₀, HasDerivAt φ (φ' y) y := fun y hy ↦ by
    rw [show φ' y = deriv φ y from derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact ((hφ.contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt (by simp)).hasDerivAt
  have haff := tendsto_integral_pointGaussProfile_affine (c := x) (σ := -1) hlt (by norm_num)
    (by linarith) (by linarith) hφ
  have hcongr : ∀ t : ℝ, (∫ y in (-x₀)..x₀,
      pointGaussProfile t ((x : ℂ) + ((-1 : ℝ) : ℂ) * (y : ℂ)) * φ y) =
      ∫ y in (-x₀)..x₀, pointKernelFree t x y * φ y := fun t ↦
    intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [pointGaussProfile, pointKernelFree]; push_cast; congr 3; ring
  simp_rw [hcongr] at haff
  have hne_vol : ∀ᵐ y : ℝ ∂volume, y ≠ x := by rw [ae_iff]; simp
  let k : ℂ := 1 / (2 * ((-1 : ℝ) : ℂ))
  have hL_ae : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-x₀) x →
      (k * φ' y) = (k * (realSign (x + -1 * y) : ℂ)) * φ' y := by
    filter_upwards [hne_vol] with y hyx hyIoc
    rw [Set.uIoc_of_le hx_lt.1.le] at hyIoc
    rw [realSign_of_pos (by linarith [lt_of_le_of_ne hyIoc.2 hyx] : 0 < x + -1 * y)]; simp
  have hR_ae : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc x x₀ →
      (-k * φ' y) = (k * (realSign (x + -1 * y) : ℂ)) * φ' y :=
    Filter.Eventually.of_forall fun y hyIoc ↦ by
      rw [Set.uIoc_of_le hx_lt.2.le] at hyIoc
      rw [realSign_of_neg (by linarith [hyIoc.1] : x + -1 * y < 0)]; simp
  have hint_φ'L : IntervalIntegrable φ' volume (-x₀) x :=
    (hφ'_cont.mono (Icc_subset_Icc_right hx_lt.2.le)).intervalIntegrable_of_Icc hx_lt.1.le
  have hint_φ'R : IntervalIntegrable φ' volume x x₀ :=
    (hφ'_cont.mono (Icc_subset_Icc_left hx_lt.1.le)).intervalIntegrable_of_Icc hx_lt.2.le
  have hintL := (hint_φ'L.const_mul k).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hL_ae)
  have hintR := (hint_φ'R.const_mul (-k)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hR_ae)
  have hsgn_int : (∫ y in (-x₀)..x₀, (k * (realSign (x + -1 * y) : ℂ)) * φ' y) =
      k * (φ x - φ (-x₀)) + -k * (φ x₀ - φ x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR,
      ← intervalIntegral.integral_congr_ae hL_ae, ← intervalIntegral.integral_congr_ae hR_ae,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_lt.1.le
        (hφ_cont.mono (Icc_subset_Icc_right hx_lt.2.le))
        (fun y hy ↦ hφ_deriv y ⟨hy.1, hy.2.trans hx_lt.2⟩) hint_φ'L,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_lt.2.le
        (hφ_cont.mono (Icc_subset_Icc_left hx_lt.1.le))
        (fun y hy ↦ hφ_deriv y ⟨hx_lt.1.trans hy.1, hy.2⟩) hint_φ'R]
  have hval : k * (realSign (x + -1 * x₀) : ℂ) * φ x₀ -
      k * (realSign (x + -1 * -x₀) : ℂ) * φ (-x₀) -
      (∫ y in (-x₀)..x₀, (k * (realSign (x + -1 * y) : ℂ)) * φ' y) = φ x := by
    rw [hsgn_int, realSign_of_neg (by linarith : x + -1 * x₀ < 0),
      realSign_of_pos (by linarith : 0 < x + -1 * -x₀),
      show k = -(1 / 2 : ℂ) by dsimp [k]; norm_num]; push_cast; ring
  have hval' : (1 / (2 * ((-1 : ℝ) : ℂ))) * (realSign (x + -1 * x₀) : ℂ) * φ x₀ -
      (1 / (2 * ((-1 : ℝ) : ℂ))) * (realSign (x + -1 * -x₀) : ℂ) * φ (-x₀) -
      (∫ y in (-x₀)..x₀, ((1 / (2 * ((-1 : ℝ) : ℂ))) * (realSign (x + -1 * y) : ℂ)) *
        derivWithin φ (Icc (-x₀) x₀) y) = φ x := hval
  rwa [hval'] at haff

/-- Half-interval initial-value vanishing of `pointKernelG0` on `[0, x₀]` for `x ≠ 0`. -/
theorem tendsto_integral_pointKernelG0_Icc {x x₀ : ℝ} (hx : x ≠ 0) (hx₀ : 0 < x₀)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ⊤ ψ (Icc 0 x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..x₀, pointKernelG0 t x u * ψ u) (𝓝[>] 0) (𝓝 0) := by
  have hxabs : 0 < |x| := abs_pos.mpr hx
  let ψ' : ℝ → ℂ := derivWithin ψ (Icc 0 x₀)
  have hψ'_cont : ContinuousOn ψ' (Icc 0 x₀) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hx₀) (by simp)
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) x₀, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
    rw [show ψ' u = deriv ψ u from derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
    exact ((hψ.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)).hasDerivAt
  have haff := tendsto_integral_pointGaussProfile_affine (c := |x|) (σ := 1) hx₀ one_ne_zero
    (by linarith) (by linarith) hψ
  have hcongr : ∀ t : ℝ, (∫ u in (0 : ℝ)..x₀,
      pointGaussProfile t (((|x| : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (u : ℂ)) * ψ u) =
      ∫ u in (0 : ℝ)..x₀, pointKernelG0 t x u * ψ u := fun t ↦
    intervalIntegral.integral_congr fun u _ ↦ by
      dsimp only [pointGaussProfile, pointKernelG0]; push_cast; simp
  simp_rw [hcongr] at haff
  have hsgn_ae : Set.EqOn (fun u ↦ ((1 / (2 * ((1 : ℝ) : ℂ))) *
      (realSign (|x| + 1 * u) : ℂ)) * ψ' u) (fun u ↦ (1 / 2 : ℂ) * ψ' u) (uIoc 0 x₀) := by
    intro u hu; rw [Set.uIoc_of_le hx₀.le] at hu; dsimp only
    rw [realSign_of_pos (by linarith [hu.1] : 0 < |x| + 1 * u)]; push_cast; ring
  have hint_eq : (∫ u in (0 : ℝ)..x₀,
      ((1 / (2 * ((1 : ℝ) : ℂ))) * (realSign (|x| + 1 * u) : ℂ)) * ψ' u) =
      (1 / 2 : ℂ) * (ψ x₀ - ψ 0) := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hsgn_ae),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀.le hψ.continuousOn hψ_deriv
        (hψ'_cont.intervalIntegrable_of_Icc hx₀.le)]
  have hval : (1 / (2 * ((1 : ℝ) : ℂ))) * (realSign (|x| + 1 * x₀) : ℂ) * ψ x₀ -
      (1 / (2 * ((1 : ℝ) : ℂ))) * (realSign (|x| + 1 * 0) : ℂ) * ψ 0 -
      (∫ u in (0 : ℝ)..x₀, ((1 / (2 * ((1 : ℝ) : ℂ))) * (realSign (|x| + 1 * u) : ℂ)) *
        derivWithin ψ (Icc 0 x₀) u) = 0 := by
    rw [show derivWithin ψ (Icc 0 x₀) = ψ' from rfl, hint_eq,
      realSign_of_pos (by linarith : 0 < |x| + 1 * x₀),
      realSign_of_pos (by linarith : 0 < |x| + 1 * 0)]; push_cast; ring
  rwa [hval] at haff

theorem re_erfcArg {t : ℝ} (ht : 0 < t) (r ω : ℝ) (z : ℂ) :
    ((((r : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ))).re =
      (r + z.re + z.im) / (2 * Real.sqrt (2 * t)) + ω * Real.sqrt t / Real.sqrt 2 := by
  have hform : ((r : ℂ) + z) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ) =
      (((r + z.re + z.im) / (2 * Real.sqrt (2 * t)) + ω * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ) +
        (((z.im - r - z.re) / (2 * Real.sqrt (2 * t)) +
          ω * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [cpow_I_mul_ofReal_half ht]
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hst : (Real.sqrt t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    rw [show ((r : ℂ) + ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) /
          (2 * ((Real.sqrt t : ℂ) * (Complex.I : ℂ) ^ (1 / 2 : ℂ))) =
        (((r : ℂ) + (z.re : ℂ) + (z.im : ℂ) * Complex.I) / (2 * (Real.sqrt t : ℂ))) *
          ((Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ by ring,
      inv_sqrt_I_eq_one_sub_I_div_sqrt_two, sqrt_I_eq_one_add_I_div_sqrt_two,
      Real.sqrt_mul zero_le_two]
    push_cast; field_simp [hs2, hst]
    linear_combination -(z.im : ℂ) * Complex.I_sq
  rw [hform, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

/-- Real-axis modulus bound `‖Λ(z)‖ ≤ ‖Λ(r)‖` for all `r ≤ Re(z)`. -/
theorem norm_scaledErfcLambda_le_norm_ofReal {z : ℂ} {r : ℝ} (hr : r ≤ z.re) :
    ‖scaledErfcLambda z‖ ≤ ‖scaledErfcLambda (r : ℂ)‖ := by
  have hv : 0 ≤ TauCeti.Real.erfc r * Real.exp (r ^ 2) :=
    (norm_nonneg _).trans (norm_scaledErfcLambda_le_of_re_ge (by simp : r ≤ (r : ℂ).re))
  have heq : scaledErfcLambda (r : ℂ) = ((TauCeti.Real.erfc r * Real.exp (r ^ 2) : ℝ) : ℂ) := by
    rw [scaledErfcLambda_apply, Complex.erfc_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, mul_comm]
  rw [heq, Complex.norm_of_nonneg hv]
  exact norm_scaledErfcLambda_le_of_re_ge hr

/-- Half-interval initial-value vanishing of `pointKernelG1` on `[0, x₀]` for `x ≠ 0`. -/
theorem tendsto_integral_pointKernelG1_Icc (ω : ℝ) {x x₀ : ℝ} (hx : x ≠ 0) (hx₀ : 0 < x₀)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ⊤ ψ (Icc 0 x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..x₀, pointKernelG1 ω t x u * ψ u) (𝓝[>] 0) (𝓝 0) := by
  have hxabs : 0 < |x| := abs_pos.mpr hx
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  let K₀ : ℝ := max C₀ 0
  let t₀ : ℝ := |x| / (4 * (|ω| + 1))
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  let ζ : ℝ → ℝ → ℂ := fun t u ↦
    (((|x| : ℝ) : ℂ) + (u : ℂ)) / (2 * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (ω : ℂ) * (Complex.I * (t : ℂ)) ^ (1 / 2 : ℂ)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖∫ u in (0 : ℝ)..x₀, pointKernelG1 ω t x u * ψ u‖ ≤
        x₀ * ((4 * Real.sqrt 2 / (Real.sqrt Real.pi * |x|)) * K₀) * Real.sqrt t := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    have ht_pos : 0 < t := ht.1
    have hpt : ∀ u ∈ Ioc (0 : ℝ) x₀, ‖pointKernelG1 ω t x u * ψ u‖ ≤
        ((4 * Real.sqrt 2 / (Real.sqrt Real.pi * |x|)) * K₀) * Real.sqrt t := fun u hu ↦ by
      have hre : |x| / (4 * Real.sqrt (2 * t)) ≤ (ζ t u).re := by
        rw [show (ζ t u).re =
            (|x| + u) / (2 * Real.sqrt (2 * t)) + ω * Real.sqrt t / Real.sqrt 2 by
          simpa [ζ] using re_erfcArg ht_pos |x| ω (u : ℂ), Real.sqrt_mul zero_le_two]
        have hωt : 4 * |ω| * t < |x| := by
          have h1 : t * (4 * (|ω| + 1)) < |x| := (lt_div_iff₀ (by positivity)).mp ht.2
          nlinarith [abs_nonneg ω]
        have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        have hdiv : |ω| * Real.sqrt t / Real.sqrt 2 ≤ |x| / (4 * (Real.sqrt 2 * Real.sqrt t)) := by
          rw [div_le_div_iff₀ hs2_pos (by positivity)]
          calc
            |ω| * Real.sqrt t * (4 * (Real.sqrt 2 * Real.sqrt t))
              = 4 * |ω| * (Real.sqrt t * Real.sqrt t) * Real.sqrt 2 := by ring
            _ = (4 * |ω| * t) * Real.sqrt 2 := by rw [Real.mul_self_sqrt ht_pos.le]
            _ ≤ |x| * Real.sqrt 2 := mul_le_mul_of_nonneg_right hωt.le hs2_pos.le
        have hneg_ω : -(|ω| * Real.sqrt t / Real.sqrt 2) ≤ ω * Real.sqrt t / Real.sqrt 2 := by
          have h := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_abs_le ω) hst_pos.le) hs2_pos.le
          linarith [show (-|ω|) * Real.sqrt t / Real.sqrt 2 =
            -(|ω| * Real.sqrt t / Real.sqrt 2) by ring]
        have hu_ge : |x| / (2 * (Real.sqrt 2 * Real.sqrt t)) ≤
            (|x| + u) / (2 * (Real.sqrt 2 * Real.sqrt t)) :=
          div_le_div_of_nonneg_right (by linarith [hu.1]) (by positivity)
        linarith [show |x| / (2 * (Real.sqrt 2 * Real.sqrt t)) -
          |x| / (4 * (Real.sqrt 2 * Real.sqrt t)) =
          |x| / (4 * (Real.sqrt 2 * Real.sqrt t)) by ring]
      have hre_pos : 0 < |x| / (4 * Real.sqrt (2 * t)) := by positivity
      have hΛ : ‖scaledErfcLambda (ζ t u)‖ ≤
          (4 * Real.sqrt 2 / (Real.sqrt Real.pi * |x|)) * Real.sqrt t :=
        ((norm_scaledErfcLambda_le_of_re_pos (hre_pos.trans_le hre)).trans
          (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hre (by positivity)))).trans_eq (by
          rw [Real.sqrt_mul zero_le_two]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hxabs.ne',
            (Real.sqrt_pos.mpr ht_pos).ne', (Real.sqrt_pos.mpr two_pos).ne'])
      have hexp_norm :
          ‖Complex.exp (-(((|x| : ℝ) : ℂ) + (u : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ)))‖ = 1 := by
        have harg : -(((|x| : ℝ) : ℂ) + (u : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ)) =
            (((|x| + u) ^ 2 / (4 * t) : ℝ) : ℂ) * Complex.I := by
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          push_cast; field_simp [ht0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      dsimp only [pointKernelG1]; rw [norm_mul, norm_mul, hexp_norm, mul_one]
      exact (mul_le_mul hΛ ((hC₀ u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x₀)
      (C := ((4 * Real.sqrt 2 / (Real.sqrt Real.pi * |x|)) * K₀) * Real.sqrt t) fun u hu ↦ by
        rw [Set.uIoc_of_le hx₀.le] at hu; exact hpt u hu
    rw [sub_zero, abs_of_pos hx₀] at hnorm_int; linarith
  have hst : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound
    (by simpa using hst.const_mul (x₀ * ((4 * Real.sqrt 2 / (Real.sqrt Real.pi * |x|)) * K₀)))

private lemma tendsto_integral_reflected_step {K : ℝ → ℝ → ℂ → ℂ} {x x₀ : ℝ} (hx₀ : 0 < x₀)
    (hK_cont : ∀ t : ℝ, Continuous (fun u : ℝ ↦ K t x (u : ℂ)))
    (hK_lim : ∀ {ψ : ℝ → ℂ}, ContDiffOn ℝ ⊤ ψ (Icc 0 x₀) →
      Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..x₀, K t x (u : ℂ) * ψ u) (𝓝[>] 0) (𝓝 0))
    {μ φ : ℝ → ℂ} {cPos cNeg : ℂ} (hpos : ∀ y > 0, μ y = cPos) (hneg : ∀ y < 0, μ y = cNeg)
    (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (-x₀)..x₀, μ y * K t x ((|y| : ℝ) : ℂ) * φ y) (𝓝[>] 0) (𝓝 0) := by
  have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hL_eq : ∀ t : ℝ, ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-x₀) 0 →
      cNeg * (K t x ((-y : ℝ) : ℂ) * φ y) = μ y * K t x ((|y| : ℝ) : ℂ) * φ y := fun t ↦ by
    filter_upwards [hne0] with y hy0 hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hyn : y < 0 := lt_of_le_of_ne hy.2 hy0
    rw [hneg y hyn, abs_of_neg hyn]; ring
  have hR_eq : ∀ t : ℝ, ∀ᵐ y : ℝ ∂volume, y ∈ uIoc 0 x₀ →
      cPos * (K t x (y : ℂ) * φ y) = μ y * K t x ((|y| : ℝ) : ℂ) * φ y := fun t ↦
    Filter.Eventually.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le hx₀.le] at hy; rw [hpos y hy.1, abs_of_pos hy.1]; ring
  have hsplit : ∀ t : ℝ, (∫ y in (-x₀)..x₀, μ y * K t x ((|y| : ℝ) : ℂ) * φ y) =
      cNeg * (∫ u in (0 : ℝ)..x₀, K t x (u : ℂ) * φ (-u)) +
        cPos * (∫ u in (0 : ℝ)..x₀, K t x (u : ℂ) * φ u) := fun t ↦ by
    have hintL := ((continuousOn_const.mul
      (((hK_cont t).comp continuous_neg).continuousOn.mul
        (hφ.continuousOn.mono (Icc_subset_Icc_right hx₀.le)))).intervalIntegrable_of_Icc
        (by linarith)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hL_eq t))
    have hintR := ((continuousOn_const.mul ((hK_cont t).continuousOn.mul
      (hφ.continuousOn.mono (Icc_subset_Icc_left (by linarith))))).intervalIntegrable_of_Icc
        hx₀.le).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hR_eq t))
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR,
      ← intervalIntegral.integral_congr_ae (hL_eq t),
      ← intervalIntegral.integral_congr_ae (hR_eq t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hneg_int := intervalIntegral.integral_comp_neg (a := -x₀) (b := 0)
      (fun u : ℝ ↦ K t x (u : ℂ) * φ (-u))
    simp only [neg_zero, neg_neg] at hneg_int; rw [hneg_int]
  simp_rw [hsplit]
  have hφ_neg : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ φ (-u)) (Icc 0 x₀) :=
    hφ.comp contDiff_neg.contDiffOn fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using ((hK_lim hφ_neg).const_mul cNeg).add
    ((hK_lim (hφ.mono (Icc_subset_Icc_left (by linarith)))).const_mul cPos)

/-- Two-sided initial-value vanishing of `μ(y) * pointKernelG0(t, x, |y|)` on `[-x₀, x₀]`. -/
theorem tendsto_integral_mul_pointKernelG0 {x x₀ : ℝ} (hx : x ≠ 0) (hx₀ : 0 < x₀)
    {μ φ : ℝ → ℂ} {cPos cNeg : ℂ} (hpos : ∀ y > 0, μ y = cPos) (hneg : ∀ y < 0, μ y = cNeg)
    (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (-x₀)..x₀, μ y * pointKernelG0 t x ((|y| : ℝ) : ℂ) * φ y)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_reflected_step hx₀ (fun t ↦ by dsimp only [pointKernelG0]; fun_prop)
    (fun hψ ↦ tendsto_integral_pointKernelG0_Icc hx hx₀ hψ) hpos hneg hφ

/-- Two-sided initial-value vanishing of `μ(y) * pointKernelG1(ω, t, x, |y|)` on `[-x₀, x₀]`. -/
theorem tendsto_integral_mul_pointKernelG1 (ω : ℝ) {x x₀ : ℝ} (hx : x ≠ 0) (hx₀ : 0 < x₀)
    {μ φ : ℝ → ℂ} {cPos cNeg : ℂ} (hpos : ∀ y > 0, μ y = cPos) (hneg : ∀ y < 0, μ y = cNeg)
    (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (-x₀)..x₀, μ y * pointKernelG1 ω t x ((|y| : ℝ) : ℂ) * φ y)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_reflected_step hx₀ (fun t ↦ by dsimp only [pointKernelG1]; fun_prop)
    (fun hψ ↦ tendsto_integral_pointKernelG1_Icc ω hx hx₀ hψ) hpos hneg hφ

/-! ### Holomorphicity, PDE, boundary limits, and reduced-kernel helpers -/

theorem differentiable_pointKernelFree (t x : ℝ) : Differentiable ℂ (pointKernelFree t x) := by
  unfold pointKernelFree; fun_prop

theorem differentiable_pointKernelG0 (t x : ℝ) : Differentiable ℂ (pointKernelG0 t x) := by
  unfold pointKernelG0; fun_prop

theorem differentiable_pointKernelG1 (ω t x : ℝ) : Differentiable ℂ (pointKernelG1 ω t x) := by
  have h : Differentiable ℂ scaledErfcLambda := differentiable_scaledErfcLambda
  unfold pointKernelG1; fun_prop

/-- Reduced free kernel identity `(e^{i(z-x)^2/(4t)})⁻¹ G_free(t, x, z) = (2 √(i π t))⁻¹`. -/
theorem reducedGreensKernel_pointKernelFree {t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ) :
    reducedGreensKernel (fun s ↦ 1 / (4 * s))
        (fun s y w ↦ pointKernelFree s y w) t x z =
      1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [reducedGreensKernel_def, pointKernelFree_def, mul_left_comm, ← Complex.exp_add]
  have hexp : -Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2 +
      -((x : ℂ) - z) ^ 2 / (4 * Complex.I * (t : ℂ)) = 0 := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp [ht0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hexp, Complex.exp_zero, mul_one]

/-- Modulus of the Gaussian prefactor `(2 √(i π t))⁻¹` for `t > 0`. -/
theorem norm_inv_two_cpow_I_mul_pi_mul {t : ℝ} (ht : 0 < t) :
    ‖(1 / (2 * (Complex.I * (Real.pi : ℂ) * (t : ℂ)) ^ (1 / 2 : ℂ)) : ℂ)‖ =
      1 / (2 * Real.sqrt (Real.pi * t)) := by
  rw [cpow_I_mul_pi_mul_ofReal_half ht, one_div, norm_inv, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_sqrt_I, mul_one,
    ← Real.sqrt_mul Real.pi_pos.le, one_div]

/-- Reflected phase identity for `reducedGreensKernel (1 / (4 ·))` on `G_0` and `G_1`. -/
theorem reducedPhase_add_neg_div_four_I {t : ℝ} (ht : 0 < t) (x : ℝ) (w z : ℂ)
    (hwz : w ^ 2 = z ^ 2) :
    -Complex.I * (((1 / (4 * t) : ℝ) : ℂ)) * (z - (x : ℂ)) ^ 2 +
        -(((|x| : ℝ) : ℂ) + w) ^ 2 / (4 * Complex.I * (t : ℂ)) =
      Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * w) / (2 * (t : ℂ)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx2 : (((|x| : ℝ) : ℂ)) ^ 2 = (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast; field_simp [ht0, Complex.I_ne_zero]; rw [Complex.I_sq]
  linear_combination -2 * hx2 - 2 * hwz

/-- Sector nonpositivity of `Re(i (x z + |x| w) / (2 t))` when `w = z` (`0 ≤ z.im`) or
`w = -z` (`0 ≤ (-z).im`). -/
theorem norm_exp_reducedPhase_le_one {t : ℝ} (ht : 0 < t) (x : ℝ) {w z : ℂ}
    (hw : (w = z ∧ 0 ≤ z.im) ∨ (w = -z ∧ 0 ≤ (-z).im)) :
    ‖Complex.exp (Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * w) / (2 * (t : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
  rcases hw with ⟨hw_eq, him⟩ | ⟨hw_eq, him⟩
  · rw [hw_eq]
    have hre : (Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * z) / (2 * (t : ℂ))).re =
        -((x + |x|) * z.im) / (2 * t) := by
      rw [show Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * z) / (2 * (t : ℂ)) =
          (((1 / (2 * t) : ℝ) : ℂ)) * (Complex.I * (((x + |x| : ℝ) : ℂ) * z)) by push_cast; ring,
        Complex.mul_re]; simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (by linarith [neg_abs_le x]) him)) (by positivity)
  · rw [hw_eq]
    have hre : (Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * -z) / (2 * (t : ℂ))).re =
        -((-x + |x|) * (-z).im) / (2 * t) := by
      rw [show Complex.I * ((x : ℂ) * z + ((|x| : ℝ) : ℂ) * -z) / (2 * (t : ℂ)) =
          (((1 / (2 * t) : ℝ) : ℂ)) * (Complex.I * (((-x + |x| : ℝ) : ℂ) * -z)) by push_cast; ring,
        Complex.mul_re]; simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (by linarith [le_abs_self x]) him)) (by positivity)

/-- Piecewise-in-`x` linear combination of `pointKernelG1`, `pointKernelG0`, and `pointKernelFree`
modeling `pointInteractionGreen` and its holomorphic extension on `{Re(z) ≠ 0}`. -/
def pointLinearCombo (ωP ωM : ℝ) (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ)
    (t x : ℝ) (w z : ℂ) : ℂ :=
  (if 0 < x then cP_pos else cP_neg) * pointKernelG1 ωP t x w +
    (if 0 < x then cM_pos else cM_neg) * pointKernelG1 ωM t x w +
    (if 0 < x then c0_pos else c0_neg) * pointKernelG0 t x w + pointKernelFree t x z

theorem pointLinearCombo_def (ωP ωM : ℝ) (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ)
    (t x : ℝ) (w z : ℂ) :
    pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t x w z =
      (if 0 < x then cP_pos else cP_neg) * pointKernelG1 ωP t x w +
        (if 0 < x then cM_pos else cM_neg) * pointKernelG1 ωM t x w +
        (if 0 < x then c0_pos else c0_neg) * pointKernelG0 t x w + pointKernelFree t x z := by rfl

/-- Holomorphicity of `z ↦ pointLinearCombo ... (s * z) z` on `ℂ`. -/
theorem differentiable_pointLinearCombo (ωP ωM : ℝ)
    (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ) (t x : ℝ) (s : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦
      pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t x (s * z) z) := by
  have h1 :=
    (differentiable_pointKernelG1 ωP t x).comp (differentiable_const s |>.mul differentiable_id)
  have h2 :=
    (differentiable_pointKernelG1 ωM t x).comp (differentiable_const s |>.mul differentiable_id)
  have h3 :=
    (differentiable_pointKernelG0 t x).comp (differentiable_const s |>.mul differentiable_id)
  exact (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
    (differentiable_pointKernelFree t x)

/-- Smooth branch formula on `{x > 0}` (`σ = 1`) and `{x < 0}` (`σ = -1`). -/
def pointSmoothBranch (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) : ℂ :=
  c₁ * pointErfcProfile ωP t ((σ : ℂ) * (s : ℂ) + w) +
    c₂ * pointErfcProfile ωM t ((σ : ℂ) * (s : ℂ) + w) +
    c₃ * pointGaussProfile t ((σ : ℂ) * (s : ℂ) + w) + pointGaussProfile t ((s : ℂ) - z)

/-- First spatial derivative of `pointSmoothBranch`. -/
def pointSmoothBranchX (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) : ℂ :=
  let u : ℂ := (σ : ℂ) * (s : ℂ) + w
  let v : ℂ := (s : ℂ) - z
  (σ : ℂ) * (c₁ * ((ωP : ℂ) * pointErfcProfile ωP t u - 2 * pointGaussProfile t u) +
      c₂ * ((ωM : ℂ) * pointErfcProfile ωM t u - 2 * pointGaussProfile t u) +
      c₃ * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
    ((-v / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t v)

/-- Second spatial derivative of `pointSmoothBranch`. -/
def pointSmoothBranchXX (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) : ℂ :=
  let u : ℂ := (σ : ℂ) * (s : ℂ) + w
  let v : ℂ := (s : ℂ) - z
  (σ : ℂ) ^ 2 *
      (c₁ * ((ωP : ℂ) * ((ωP : ℂ) * pointErfcProfile ωP t u - 2 * pointGaussProfile t u) -
          2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
        c₂ * ((ωM : ℂ) * ((ωM : ℂ) * pointErfcProfile ωM t u - 2 * pointGaussProfile t u) -
          2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
        c₃ * ((-1 / (2 * Complex.I * (t : ℂ)) + u ^ 2 / (-4 * (t : ℂ) ^ 2)) *
          pointGaussProfile t u)) +
    ((-1 / (2 * Complex.I * (t : ℂ)) + v ^ 2 / (-4 * (t : ℂ) ^ 2)) * pointGaussProfile t v)

theorem pointSmoothBranch_def (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) :
    pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t s w z =
      c₁ * pointErfcProfile ωP t ((σ : ℂ) * (s : ℂ) + w) +
        c₂ * pointErfcProfile ωM t ((σ : ℂ) * (s : ℂ) + w) +
        c₃ * pointGaussProfile t ((σ : ℂ) * (s : ℂ) + w) + pointGaussProfile t ((s : ℂ) - z) := by
  rfl

theorem pointSmoothBranchX_def (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) :
    pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t s w z =
      let u : ℂ := (σ : ℂ) * (s : ℂ) + w; let v : ℂ := (s : ℂ) - z
      (σ : ℂ) * (c₁ * ((ωP : ℂ) * pointErfcProfile ωP t u - 2 * pointGaussProfile t u) +
          c₂ * ((ωM : ℂ) * pointErfcProfile ωM t u - 2 * pointGaussProfile t u) +
          c₃ * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
        ((-v / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t v) := by rfl

theorem pointSmoothBranchXX_def (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t s : ℝ) (w z : ℂ) :
    pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t s w z =
      let u : ℂ := (σ : ℂ) * (s : ℂ) + w; let v : ℂ := (s : ℂ) - z
      (σ : ℂ) ^ 2 *
          (c₁ * ((ωP : ℂ) * ((ωP : ℂ) * pointErfcProfile ωP t u - 2 * pointGaussProfile t u) -
              2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
            c₂ * ((ωM : ℂ) * ((ωM : ℂ) * pointErfcProfile ωM t u - 2 * pointGaussProfile t u) -
              2 * ((-u / (2 * Complex.I * (t : ℂ))) * pointGaussProfile t u)) +
            c₃ * ((-1 / (2 * Complex.I * (t : ℂ)) + u ^ 2 / (-4 * (t : ℂ) ^ 2)) *
              pointGaussProfile t u)) +
        ((-1 / (2 * Complex.I * (t : ℂ)) + v ^ 2 / (-4 * (t : ℂ) ^ 2)) *
          pointGaussProfile t v) := by rfl

theorem continuous_pointSmoothBranch_s (ωP ωM : ℝ) (c₁ c₂ c₃ : ℂ) (σ t : ℝ) (w z : ℂ) :
    Continuous (fun s ↦ pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t s w z) ∧
      Continuous (fun s ↦ pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t s w z) ∧
      Continuous (fun s ↦ pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t s w z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [pointSmoothBranch, pointSmoothBranchX, pointSmoothBranchXX, pointErfcProfile,
      pointGaussProfile]; fun_prop)

theorem hasDerivAt_pointSmoothBranch_x {ωP ωM : ℝ} {c₁ c₂ c₃ : ℂ} {σ t : ℝ} (ht : 0 < t)
    (s : ℝ) (w z : ℂ) :
    HasDerivAt (fun y ↦ pointSmoothBranch ωP ωM c₁ c₂ c₃ σ t y w z)
      (pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t s w z) s := by
  have hu : HasDerivAt (fun y : ℝ ↦ (σ : ℂ) * (y : ℂ) + w) (σ : ℂ) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (σ : ℂ)).add_const w
  have hv : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - z) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const z
  refine ((((((hasDerivAt_pointErfcProfile_u (ω := ωP) ht _).scomp s hu).const_mul c₁).add
    (((hasDerivAt_pointErfcProfile_u (ω := ωM) ht _).scomp s hu).const_mul c₂)).add
    (((hasDerivAt_pointGaussProfile_u ht _).scomp s hu).const_mul c₃)).add
    ((hasDerivAt_pointGaussProfile_u ht _).scomp s hv)).congr_deriv ?_
  dsimp only [pointSmoothBranchX]; simp only [smul_eq_mul]; ring

theorem hasDerivAt_pointSmoothBranch_xx {ωP ωM : ℝ} {c₁ c₂ c₃ : ℂ} {σ t : ℝ} (ht : 0 < t)
    (s : ℝ) (w z : ℂ) :
    HasDerivAt (fun y ↦ pointSmoothBranchX ωP ωM c₁ c₂ c₃ σ t y w z)
      (pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t s w z) s := by
  have hu : HasDerivAt (fun y : ℝ ↦ (σ : ℂ) * (y : ℂ) + w) (σ : ℂ) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (σ : ℂ)).add_const w
  have hv : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - z) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const z
  refine (((((((hasDerivAt_pointErfcProfile_uu (ω := ωP) ht _).scomp s hu).const_mul c₁).add
    (((hasDerivAt_pointErfcProfile_uu (ω := ωM) ht _).scomp s hu).const_mul c₂)).add
    (((hasDerivAt_pointGaussProfile_uu ht _).scomp s hu).const_mul c₃)).const_mul (σ : ℂ)).add
    ((hasDerivAt_pointGaussProfile_uu ht _).scomp s hv) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [pointSmoothBranchXX]; simp only [smul_eq_mul]; ring

theorem pointLinearCombo_eq_pos (ωP ωM : ℝ)
    (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ) {t s : ℝ} (hs : 0 < s) (w z : ℂ) :
    pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t s w z =
      pointSmoothBranch ωP ωM cP_pos cM_pos c0_pos 1 t s w z := by
  dsimp only [pointLinearCombo, pointSmoothBranch, pointKernelG1, pointKernelG0, pointKernelFree,
    pointErfcProfile, pointGaussProfile]
  simp only [hs, ↓reduceIte, abs_of_pos hs, Complex.ofReal_one, one_mul]

theorem pointLinearCombo_eq_neg (ωP ωM : ℝ)
    (cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg : ℂ) {t s : ℝ} (hs : s < 0) (w z : ℂ) :
    pointLinearCombo ωP ωM cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg t s w z =
      pointSmoothBranch ωP ωM cP_neg cM_neg c0_neg (-1) t s w z := by
  have hnlt : ¬ 0 < s := not_lt.mpr hs.le
  dsimp only [pointLinearCombo, pointSmoothBranch, pointKernelG1, pointKernelG0, pointKernelFree,
    pointErfcProfile, pointGaussProfile]
  simp only [hnlt, ↓reduceIte, abs_of_neg hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

theorem hasDerivAt_pointSmoothBranch_t_and_cont {ωP ωM : ℝ} (c₁ c₂ c₃ : ℂ) {σ : ℝ}
    (hσ2 : σ ^ 2 = 1) (x : ℝ) (w z : ℂ) :
    (∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ pointSmoothBranch ωP ωM c₁ c₂ c₃ σ s x w z)
        (Complex.I * pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t x w z) t) ∧
    ContinuousOn (fun t ↦ Complex.I * pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t x w z) (Ioi 0) := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · set u : ℂ := (σ : ℂ) * (x : ℂ) + w; set v : ℂ := (x : ℂ) - z
    refine ((((hasDerivAt_pointErfcProfile_t (ω := ωP) ht u).const_mul c₁).add
      ((hasDerivAt_pointErfcProfile_t (ω := ωM) ht u).const_mul c₂)).add
      ((hasDerivAt_pointGaussProfile_t ht u).const_mul c₃) |>.add
      (hasDerivAt_pointGaussProfile_t ht v)).congr_deriv ?_
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    have hmulI : Complex.I * (c₁ * (Complex.I * (ωP : ℂ) ^ 2 * pointErfcProfile ωP t u -
            ((-u + 2 * Complex.I * (ωP : ℂ) * (t : ℂ)) / (t : ℂ)) * pointGaussProfile t u) +
          c₂ * (Complex.I * (ωM : ℂ) ^ 2 * pointErfcProfile ωM t u -
            ((-u + 2 * Complex.I * (ωM : ℂ) * (t : ℂ)) / (t : ℂ)) * pointGaussProfile t u) +
          c₃ * ((-1 / (2 * (t : ℂ)) + u ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2)) *
            pointGaussProfile t u) +
          ((-1 / (2 * (t : ℂ)) + v ^ 2 / (4 * Complex.I * (t : ℂ) ^ 2)) *
            pointGaussProfile t v)) = -pointSmoothBranchXX ωP ωM c₁ c₂ c₃ σ t x w z := by
      dsimp only [pointSmoothBranchXX]; rw [hσc]
      linear_combination c₁ * pointErfcProfile_schrodinger (ω := ωP) ht u +
        c₂ * pointErfcProfile_schrodinger (ω := ωM) ht u +
        c₃ * pointGaussProfile_schrodinger ht u + pointGaussProfile_schrodinger ht v
    apply mul_left_cancel₀ Complex.I_ne_zero; rw [hmulI, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  · have hcg : ∀ u' : ℂ, ContinuousOn (fun s : ℝ ↦ pointGaussProfile s u') (Ioi 0) := fun u' t ht ↦
      (hasDerivAt_pointGaussProfile_t (mem_Ioi.mp ht) u').continuousAt.continuousWithinAt
    have hce : ∀ (ω' : ℝ) (u' : ℂ), ContinuousOn (fun s : ℝ ↦ pointErfcProfile ω' s u') (Ioi 0) :=
      fun ω' u' t ht ↦
        (hasDerivAt_pointErfcProfile_t (mem_Ioi.mp ht) u').continuousAt.continuousWithinAt
    have hci1 : ContinuousOn (fun s : ℝ ↦ (2 * Complex.I * (s : ℂ))⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (continuous_const.mul Complex.continuous_ofReal).continuousOn fun s hs ↦
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne')
    have hci2 : ContinuousOn (fun s : ℝ ↦ (-4 * (s : ℂ) ^ 2)⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
        fun s hs ↦ mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'))
    have hgt1 : ∀ u' : ℂ, ContinuousOn
        (fun s : ℝ ↦ (-u' / (2 * Complex.I * (s : ℂ))) * pointGaussProfile s u') (Ioi 0) :=
      fun u' ↦ by simp_rw [div_eq_mul_inv]; exact (continuousOn_const.mul hci1).mul (hcg u')
    have hgt2 : ∀ u' : ℂ, ContinuousOn
        (fun s : ℝ ↦ (-1 / (2 * Complex.I * (s : ℂ)) + u' ^ 2 / (-4 * (s : ℂ) ^ 2)) *
          pointGaussProfile s u') (Ioi 0) := fun u' ↦ by
      simp_rw [div_eq_mul_inv]
      exact ((continuousOn_const.mul hci1).add (continuousOn_const.mul hci2)).mul (hcg u')
    refine continuousOn_const.mul ?_; dsimp only [pointSmoothBranchXX]
    exact (continuousOn_const.mul (((continuousOn_const.mul ((continuousOn_const.mul
      ((continuousOn_const.mul (hce ωP _)).sub (continuousOn_const.mul (hcg _)))).sub
      (continuousOn_const.mul (hgt1 _)))).add
      (continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_const.mul
        (hce ωM _)).sub (continuousOn_const.mul (hcg _)))).sub
      (continuousOn_const.mul (hgt1 _))))).add
      (continuousOn_const.mul (hgt2 _)))).add (hgt2 _)

end Papers.arxiv_2203_10055
