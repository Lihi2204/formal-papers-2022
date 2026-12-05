module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Papers.arxiv_2208_14534.ThetaAndDiscriminant
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2208_14534.QuasiModularContour
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Quasi-Modular Eisenstein Series $E_2$, $-1$ Eigenfunction Candidate, and $D_4$ Lattice

This module formalizes the weight-2 quasi-modular Eisenstein series construction of the radial
$-1$ Fourier eigenfunction candidate $b(r)$ on four-dimensional Euclidean space, its exact
divisor-sum expansion, its analytic and sign-radius errata analysis, and the concluding $D_4$
checkerboard lattice properties, proved under standard Lean axioms.

## Main declarations

* `E2C`, `E2_S_transform`, `E2C_neg_one_div`, `E2C_add_one`, `E2C_sub_one`,
  `E2_quasiModular_functional_eq`, `E2_quasiModular_functional_eq_uhp`: upper-half-plane extension
  of `EisensteinSeries.E2`, its inversion law, periodicity, and four-dimensional quasi-modular
  functional equation.
* `minusIntegrand`, `bFun`, `fMinus`, `fMinusVec`, `bFun_integrableOn`, `bFun_eq_tsum_sigma`,
  `fMinus_eq_tsum_sigma`, `bFun_eq_neg_I_mul_fMinus`: the Laplace-type integral $b(r)$, its
  real counterpart $f_-(r) = \mathrm{Re}(i b(r))$, integrability, and exact divisor-sum
  expansions.
* `norm_bFun_le`, `measurable_bFun_norm`, `bFun_norm_mul_schwartz_integrable`: growth,
  measurability, and Schwartz-pairing integrability of $x \mapsto b(\|x\|)$ on $\mathbb{R}^4$.
* `bFun_one_im_neg`, `tendsto_sq_mul_fMinus_zero`, `not_exists_schwartz_eq_bFun`,
  `not_exists_schwartz_eq_fMinusVec`, `not_integrable_bFun_euclideanSpace`,
  `fMinus_nonneg_of_one_div_sqrt_three_le`, `fMinus_half_neg`, `half_le_signRadius_fMinusVec`,
  `signRadius_fMinusVec_le_one_div_sqrt_three`, `signRadius_fMinusVec_lt_sqrt_two`,
  `signRadiusSet_neg_fMinusVec_empty`: non-realness of $b(1)$, $r^{-2}$ origin singularity,
  non-Schwartz and non-$L^1$ counterexamples, and sharp sign-radius bounds
  $1/2 \le r_{f_-} \le 1/\sqrt{3} < \sqrt{2}$.
* `ratToEuclidean4`, `norm_sq_ratToEuclidean4`, `d4_minimal_norm_sq`, `d4Dual_minimal_norm_sq`,
  `d4Dual_homothetic_d4`, `d4_scaled_self_dual_minimal_norm`: minimal norms, self-homothety, and
  $2^{-1/4}$-rescaling of the $D_4$ checkerboard lattice and its dual $D_4^*$.

## Source correspondence

Formalizes Section 3 (`modularv4.tex`, `arXiv:2208.14534`) for $d = 4$ and $\phi = E_2$, together
with the concluding $D_4$ checkerboard lattice remarks (Section 1 and Section 3).

## Formalization notes

* Missing imaginary unit in the $d = 4$ integral formula for $b(r)$ makes $b(r)$ purely imaginary
  with $(b(1)).\mathrm{im} < 0$: `bFun_eq_neg_I_mul_fMinus`, `bFun_one_im_neg`.
* Inverse-square singularity $r^2 f_-(r) \to -2 / \pi$ as $r \to 0^+$ prevents $b$ and $f_-$ from
  extending to Schwartz functions, and $x \mapsto b(\|x\|)$ fails to lie in $L^1(\mathbb{R}^4)$:
  `tendsto_sq_mul_fMinus_zero`, `not_exists_schwartz_eq_bFun`,
  `not_exists_schwartz_eq_fMinusVec`, `not_integrable_bFun_euclideanSpace`.
* The sign radius of $f_-$ lies in $[1/2, 1/\sqrt{3}]$, strictly below $\sqrt{2}$, and $-f_-$ has
  empty sign-radius set: `half_le_signRadius_fMinusVec`,
  `signRadius_fMinusVec_le_one_div_sqrt_three`, `signRadius_fMinusVec_lt_sqrt_two`,
  `signRadiusSet_neg_fMinusVec_empty`.
-/

public section

namespace Papers.arxiv_2208_14534

open Complex MeasureTheory Metric Set UpperHalfPlane
open scoped ArithmeticFunction.sigma Real Topology

/-! ### Part 1: Quasi-modular Eisenstein series $E_2$ and functional equation -/

/-- Extension of `EisensteinSeries.E2` to `ℂ`, equal to `E2 ⟨z, hz⟩` on the upper half-plane
and `0` elsewhere. -/
@[expose] noncomputable def E2C (z : ℂ) : ℂ :=
  if hz : 0 < z.im then EisensteinSeries.E2 ⟨z, hz⟩ else 0

/-- Definitional unfolding of `E2C`. -/
lemma E2C_def (z : ℂ) :
    E2C z = if hz : 0 < z.im then EisensteinSeries.E2 ⟨z, hz⟩ else 0 := rfl

/-- On the open upper half-plane, `E2C` agrees with `EisensteinSeries.E2`. -/
@[simp]
lemma E2C_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    E2C z = EisensteinSeries.E2 ⟨z, hz⟩ := by
  rw [E2C_def]; split_ifs; rfl

/-- Outside the open upper half-plane, `E2C` vanishes. -/
@[simp]
lemma E2C_of_im_nonpos {z : ℂ} (hz : z.im ≤ 0) : E2C z = 0 := by
  rw [E2C_def]; split_ifs with h
  · exact absurd h (not_lt.mpr hz)
  · rfl

/-- Inversion transformation law for `EisensteinSeries.E2` under `S = ![![0, -1], ![1, 0]]`. -/
theorem E2_S_transform (z : ℍ) :
    EisensteinSeries.E2 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * EisensteinSeries.E2 z + 6 * (z : ℂ) / (Real.pi * Complex.I) := by
  have hslash := congrArg (fun f : ℍ → ℂ ↦ f z) (EisensteinSeries.E2_slash_action ModularGroup.S)
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EisensteinSeries.D2_S, riemannZeta_two, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg,
    zpow_natCast] at hslash
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  calc EisensteinSeries.E2 (ModularGroup.S • z)
      = (z : ℂ) ^ 2 * (EisensteinSeries.E2 (ModularGroup.S • z) * ((z : ℂ) ^ 2)⁻¹) := by
          field_simp
    _ = (z : ℂ) ^ 2 * (EisensteinSeries.E2 z -
          1 / (2 * ((Real.pi : ℂ) ^ 2 / 6)) * (2 * Real.pi * Complex.I / z)) := by rw [hslash]
    _ = (z : ℂ) ^ 2 * EisensteinSeries.E2 z + 6 * (z : ℂ) / (Real.pi * Complex.I) := by
          field_simp
          rw [mul_sub, show Complex.I * (6 * Complex.I) = 6 * Complex.I ^ 2 by ring, Complex.I_sq]
          ring

/-- Inversion transformation law for `E2C` under `z ↦ -1 / z` on the upper half-plane. -/
theorem E2C_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    E2C (-1 / z) = z ^ 2 * E2C z + 6 * z / (Real.pi * Complex.I) := by
  let τ : ℍ := ⟨z, hz⟩
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / z := by
    rw [UpperHalfPlane.modular_S_smul]; ring
  have him : 0 < (-1 / z).im := hS ▸ (ModularGroup.S • τ).im_pos
  rw [E2C_of_im_pos him, E2C_of_im_pos hz]
  have hsub : (⟨-1 / z, him⟩ : ℍ) = ModularGroup.S • τ := UpperHalfPlane.ext hS.symm
  rw [hsub]; exact E2_S_transform τ

/-- Periodicity of `E2C` under `z ↦ z + 1`. -/
theorem E2C_add_one (z : ℂ) : E2C (z + 1) = E2C z := by
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    rw [E2C_of_im_pos hz1, E2C_of_im_pos hz]
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz1] using EisensteinSeries.E2_periodic z
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    rw [E2C_of_im_nonpos (not_lt.mp hz1), E2C_of_im_nonpos (not_lt.mp hz)]

/-- Periodicity of `E2C` under `z ↦ z - 1`. -/
theorem E2C_sub_one (z : ℂ) : E2C (z - 1) = E2C z := by
  simpa using (E2C_add_one (z - 1)).symm

/-- Four-dimensional quasi-modular functional equation for `E2C` on the upper half-plane:
`E₂(-1/(z - 1)) + E₂(-1/(z + 1)) - 2 E₂(-1/z) = 2 E₂(z)`. -/
theorem E2_quasiModular_functional_eq {z : ℂ} (hz : 0 < z.im) :
    E2C (-1 / (z - 1)) + E2C (-1 / (z + 1)) - 2 * E2C (-1 / z) = 2 * E2C z := by
  rw [E2C_neg_one_div (by simpa using hz), E2C_neg_one_div (by simpa using hz),
    E2C_neg_one_div hz, E2C_sub_one z, E2C_add_one z]
  ring

/-- Upper-half-plane formulation of the four-dimensional quasi-modular functional equation for
`EisensteinSeries.E2`. -/
theorem E2_quasiModular_functional_eq_uhp (z : ℍ) :
    EisensteinSeries.E2 (ModularGroup.S • (ModularGroup.T⁻¹ • z)) +
      EisensteinSeries.E2 (ModularGroup.S • (ModularGroup.T • z)) -
      2 * EisensteinSeries.E2 (ModularGroup.S • z) = 2 * EisensteinSeries.E2 z := by
  have hTinv : ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - 1 := by
    have hT : ((ModularGroup.T • (ModularGroup.T⁻¹ • z) : ℍ) : ℂ) = (z : ℂ) := by
      rw [smul_inv_smul]
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one] at hT
    exact eq_sub_iff_add_eq'.mpr hT
  have h1 : ((ModularGroup.S • (ModularGroup.T⁻¹ • z) : ℍ) : ℂ) = -1 / ((z : ℂ) - 1) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    calc (-((ModularGroup.T⁻¹ • z : ℍ) : ℂ))⁻¹
        = (-((z : ℂ) - 1))⁻¹ := by rw [hTinv]
      _ = -1 / ((z : ℂ) - 1) := by rw [inv_neg, neg_div, one_div]
  have h2 : ((ModularGroup.S • (ModularGroup.T • z) : ℍ) : ℂ) = -1 / ((z : ℂ) + 1) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd, Complex.ofReal_one, inv_neg, neg_div, one_div, add_comm (1 : ℂ)]
  have h3 : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have h := E2_quasiModular_functional_eq z.im_pos
  rwa [← h1, ← h2, ← h3, E2C_of_im_pos (ModularGroup.S • (ModularGroup.T⁻¹ • z)).im_pos,
    E2C_of_im_pos (ModularGroup.S • (ModularGroup.T • z)).im_pos,
    E2C_of_im_pos (ModularGroup.S • z).im_pos, E2C_of_im_pos z.im_pos] at h

/-! ### Part 2: The Laplace integral $b(r)$, real part $f_-(r)$, and divisor series -/

/-- Laplace integrand `E₂(-1 / (i t)) * exp(-π r² t)` for the four-dimensional `-1`
eigenfunction candidate. -/
@[expose] noncomputable def minusIntegrand (r t : ℝ) : ℂ :=
  E2C (-1 / (Complex.I * t)) * Complex.exp (-Real.pi * (r : ℂ) ^ 2 * t)

/-- Definitional unfolding of `minusIntegrand`. -/
lemma minusIntegrand_def (r t : ℝ) :
    minusIntegrand r t =
      E2C (-1 / (Complex.I * t)) * Complex.exp (-Real.pi * (r : ℂ) ^ 2 * t) := rfl

/-- Radial `-1` Fourier eigenfunction candidate `b(r)` on `ℝ⁴`, including the Jacobian factor
`i` from parametrizing `(0, i∞)` via `z = i t`. -/
@[expose] noncomputable def bFun (r : ℝ) : ℂ :=
  -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
    ∫ t in Set.Ioi (0 : ℝ), minusIntegrand r t

/-- Definitional unfolding of `bFun`. -/
lemma bFun_def (r : ℝ) :
    bFun r = -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
      ∫ t in Set.Ioi (0 : ℝ), minusIntegrand r t := rfl

/-- At `r = 0`, `bFun 0 = 0`. -/
@[simp]
lemma bFun_zero : bFun 0 = 0 := by
  simp [bFun_def]

/-- Real-valued radial `-1` Fourier eigenfunction `f_-(r) = \mathrm{Re}(i b(r))`. -/
@[expose] noncomputable def fMinus (r : ℝ) : ℝ :=
  (Complex.I * bFun r).re

/-- Definitional unfolding of `fMinus`. -/
lemma fMinus_def (r : ℝ) : fMinus r = (Complex.I * bFun r).re := rfl

/-- At `r = 0`, `fMinus 0 = 0`. -/
@[simp]
lemma fMinus_zero : fMinus 0 = 0 := by
  simp [fMinus_def]

/-- Radial function `x ↦ f_-(‖x‖)` on `ℝ⁴`. -/
@[expose] noncomputable def fMinusVec (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fMinus ‖x‖

/-- Definitional unfolding of `fMinusVec`. -/
lemma fMinusVec_def (x : EuclideanSpace ℝ (Fin 4)) : fMinusVec x = fMinus ‖x‖ := rfl

private lemma minusIntegrand_eq_add_tsum {r t : ℝ} (ht : 0 < t) :
    minusIntegrand r t =
      (((-t ^ 2 + 6 * t / Real.pi) * Real.exp (-Real.pi * r ^ 2 * t) : ℝ) : ℂ) +
      ∑' n : ℕ+, ((24 * (ArithmeticFunction.sigma 1 n : ℝ) * t ^ 2 *
        Real.exp (-Real.pi * (r ^ 2 + 2 * (n : ℝ)) * t) : ℝ) : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  rw [minusIntegrand_def, E2C_neg_one_div him, E2C_of_im_pos him]
  let τ : ℍ := ⟨Complex.I * (t : ℂ), him⟩
  have hq : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp only [τ]; ring_nf; simp [Complex.I_sq]
  have hE2 : EisensteinSeries.E2 τ =
      1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
        (Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℂ) := by
    rw [EisensteinSeries.E2_eq_tsum_cexp τ]; congr 2; refine tsum_congr fun n ↦ ?_
    rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; simp [mul_comm, mul_assoc]
  have hsum_q : Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℂ) *
      (Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℂ)) := by
    have h1 : Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)) :=
      (summable_pnat_iff_summable_succ (f := fun n ↦ (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ n)).mpr
        ((summable_nat_add_iff 1).mpr
          (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 2) one_le_two τ))
    refine h1.congr fun n ↦ ?_
    rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; simp [mul_comm, mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h6 : 6 * (Complex.I * (t : ℂ)) / (Real.pi * Complex.I) = (6 * t / Real.pi : ℂ) := by
    field_simp
  have hsq : (Complex.I * (t : ℂ)) ^ 2 = -(t : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
  have hexp_r : Complex.exp (-Real.pi * (r : ℂ) ^ 2 * t) =
      (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hE2, h6, hsq, hexp_r]
  have hmul_sum :
      (24 * (t : ℂ) ^ 2 * (Real.exp (-Real.pi * r ^ 2 * t) : ℂ)) *
        (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
          (Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℂ)) =
      ∑' n : ℕ+, ((24 * (ArithmeticFunction.sigma 1 n : ℝ) * t ^ 2 *
        Real.exp (-Real.pi * (r ^ 2 + 2 * (n : ℝ)) * t) : ℝ) : ℂ) := by
    rw [← Summable.tsum_mul_left _ hsum_q]; refine tsum_congr fun n ↦ ?_
    have hexp_n : Real.exp (-Real.pi * r ^ 2 * t) * Real.exp (-2 * Real.pi * (n : ℝ) * t) =
        Real.exp (-Real.pi * (r ^ 2 + 2 * (n : ℝ)) * t) := by rw [← Real.exp_add]; congr 1; ring
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    rw [show 24 * t ^ 2 * Real.exp (-Real.pi * r ^ 2 * t) *
        ((ArithmeticFunction.sigma 1 n : ℝ) * Real.exp (-2 * Real.pi * (n : ℝ) * t)) =
        24 * (ArithmeticFunction.sigma 1 n : ℝ) * t ^ 2 *
          (Real.exp (-Real.pi * r ^ 2 * t) * Real.exp (-2 * Real.pi * (n : ℝ) * t)) by ring,
      hexp_n]
  rw [← hmul_sum]; push_cast; ring

private lemma integrableOn_and_integral_minusIntegrand {r : ℝ} (hr : 0 < r) :
    IntegrableOn (minusIntegrand r) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), minusIntegrand r t = (1 / Real.pi ^ 3 : ℂ) *
      (-2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4 +
        48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) /
          ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) := by
  have ha0 : 0 < Real.pi * r ^ 2 := by positivity
  have hint_sq :
      IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(Real.pi * r ^ 2) * t)) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [integral_Ioi_sq_mul_exp_neg_mul ha0]; positivity)
  have hint_self :
      IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(Real.pi * r ^ 2) * t)) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [integral_Ioi_self_mul_exp_neg_mul ha0]; positivity)
  let g₀_real : ℝ → ℝ := fun t ↦ (-t ^ 2 + 6 * t / Real.pi) * Real.exp (-Real.pi * r ^ 2 * t)
  have hg₀_eq : g₀_real = fun t : ℝ ↦ (-1 : ℝ) * (t ^ 2 * Real.exp (-(Real.pi * r ^ 2) * t)) +
      (6 / Real.pi : ℝ) * (t * Real.exp (-(Real.pi * r ^ 2) * t)) := by
    ext t; simp [g₀_real]; ring
  have hg₀_real_int : IntegrableOn g₀_real (Set.Ioi 0) := by
    rw [hg₀_eq]; exact (hint_sq.const_mul (-1)).add (hint_self.const_mul (6 / Real.pi))
  have hg₀_val : ∫ t in Set.Ioi (0 : ℝ), ((g₀_real t : ℝ) : ℂ) =
      (1 / Real.pi ^ 3 : ℂ) * (-2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4) := by
    have hcomp := Complex.ofRealCLM.integral_comp_comm hg₀_real_int
    simp only [Complex.ofRealCLM_apply] at hcomp
    rw [hcomp, hg₀_eq,
      integral_add (hint_sq.const_mul (-1)) (hint_self.const_mul (6 / Real.pi)),
      integral_const_mul, integral_const_mul,
      integral_Ioi_sq_mul_exp_neg_mul ha0, integral_Ioi_self_mul_exp_neg_mul ha0]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast; field_simp
  let F : ℕ+ → ℝ → ℂ := fun n t ↦ ((24 * (ArithmeticFunction.sigma 1 n : ℝ) *
    (t ^ 2 * Real.exp (-(Real.pi * (r ^ 2 + 2 * (n : ℝ))) * t)) : ℝ) : ℂ)
  have han : ∀ n : ℕ+, 0 < Real.pi * (r ^ 2 + 2 * (n : ℝ)) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    positivity
  have hbase : ∀ n : ℕ+, IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * Real.exp (-(Real.pi * (r ^ 2 + 2 * (n : ℝ))) * t)) (Set.Ioi 0) :=
    fun n ↦ Integrable.of_integral_ne_zero
      (by rw [integral_Ioi_sq_mul_exp_neg_mul (han n)]; positivity)
  have hF_val : ∀ n : ℕ+, ∫ t in Set.Ioi (0 : ℝ), F n t =
      ((48 / Real.pi ^ 3 : ℝ) : ℂ) * ((ArithmeticFunction.sigma 1 n : ℂ) /
        ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) := fun n ↦ by
    have hcomp := Complex.ofRealCLM.integral_comp_comm ((hbase n).const_mul
      (24 * (ArithmeticFunction.sigma 1 n : ℝ)))
    simp only [Complex.ofRealCLM_apply] at hcomp
    change ∫ t in Set.Ioi (0 : ℝ), F n t = _
    rw [hcomp, integral_const_mul, integral_Ioi_sq_mul_exp_neg_mul (han n)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hden : ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : r ^ 2 + 2 * (n : ℝ) ≠ 0)
    push_cast; field_simp; ring
  have hF_norm_sum : Summable (fun n : ℕ+ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    have heq : (fun n : ℕ+ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) = fun n : ℕ+ ↦
        (48 / Real.pi ^ 3) * ((ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
      ext n
      have hnorm : (∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) = ∫ t in Set.Ioi (0 : ℝ),
          (24 * (ArithmeticFunction.sigma 1 n : ℝ)) *
            (t ^ 2 * Real.exp (-(Real.pi * (r ^ 2 + 2 * (n : ℝ))) * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          simp only [F, Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_nonneg (by positivity)
      rw [hnorm, integral_const_mul, integral_Ioi_sq_mul_exp_neg_mul (han n)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
      have hden : r ^ 2 + 2 * (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [heq]; exact (summable_sigma_div_add_pow_three r).mul_left (48 / Real.pi ^ 3)
  have htsum_eq : ∫ t in Set.Ioi (0 : ℝ), (∑' n : ℕ+, F n t) =
      ∑' n : ℕ+, ∫ t in Set.Ioi (0 : ℝ), F n t :=
    (integral_tsum_of_summable_integral_norm (fun n ↦ ((hbase n).const_mul _).ofReal)
      hF_norm_sum).symm
  have htsum_int : IntegrableOn (fun t ↦ ∑' n : ℕ+, F n t) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [htsum_eq]
    have hsum_c : Summable (fun n : ℕ+ ↦ ∫ t in Set.Ioi (0 : ℝ), F n t) :=
      (hasSum_integral_of_summable_integral_norm (fun n ↦ ((hbase n).const_mul _).ofReal)
        hF_norm_sum).summable
    intro h0
    have hre0 : (∑' n : ℕ+, ∫ t in Set.Ioi (0 : ℝ), F n t).re = 0 := by rw [h0]; simp
    rw [Complex.re_tsum hsum_c] at hre0
    have hre_eq : (∑' n : ℕ+, (∫ t in Set.Ioi (0 : ℝ), F n t).re) = ∑' n : ℕ+,
        (48 / Real.pi ^ 3) * ((ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) :=
      tsum_congr fun n ↦ by rw [hF_val n]; norm_cast
    rw [hre_eq] at hre0
    have hle := Summable.le_tsum ((summable_sigma_div_add_pow_three r).mul_left (48 / Real.pi ^ 3))
      (1 : ℕ+) (fun m _ ↦ by positivity)
    have hpos1 : 0 < (48 / Real.pi ^ 3) *
        ((ArithmeticFunction.sigma 1 (1 : ℕ+) : ℝ) / (r ^ 2 + 2 * ((1 : ℕ+) : ℝ)) ^ 3) := by
      simp only [PNat.val_ofNat, ArithmeticFunction.sigma_one_apply, Nat.divisors_one,
        Finset.sum_singleton, Nat.cast_one, mul_one]; positivity
    linarith
  have hcongr : EqOn (minusIntegrand r)
      (fun t ↦ ((g₀_real t : ℝ) : ℂ) + ∑' n : ℕ+, F n t) (Set.Ioi 0) := fun t ht ↦ by
    rw [minusIntegrand_eq_add_tsum ht]; simp only [g₀_real, F]; congr 1
    refine tsum_congr fun n ↦ ?_
    rw [show -(Real.pi * (r ^ 2 + 2 * (n : ℝ))) * t = -Real.pi * (r ^ 2 + 2 * (n : ℝ)) * t by
      ring, mul_assoc]
  refine ⟨(hg₀_real_int.ofReal.add htsum_int).congr_fun (fun t ht ↦ (hcongr ht).symm)
    measurableSet_Ioi, ?_⟩
  have hadd : ∫ t in Set.Ioi (0 : ℝ), (((g₀_real t : ℝ) : ℂ) + ∑' n : ℕ+, F n t) =
      (∫ t in Set.Ioi (0 : ℝ), ((g₀_real t : ℝ) : ℂ)) +
      (∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ+, F n t) :=
    integral_add hg₀_real_int.ofReal htsum_int
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hadd, hg₀_val, htsum_eq]
  have hsum_c : Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℂ) /
      ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) :=
    (Complex.summable_ofReal.mpr (summable_sigma_div_add_pow_three r)).congr fun n ↦ by
      push_cast; rfl
  have hsum_val : (∑' n : ℕ+, ∫ t in Set.Ioi (0 : ℝ), F n t) = (1 / Real.pi ^ 3 : ℂ) *
      (48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) /
        ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) := by
    rw [← Summable.tsum_mul_left _ hsum_c, ← Summable.tsum_mul_left _ (hsum_c.mul_left 48)]
    refine tsum_congr fun n ↦ ?_; rw [hF_val n]; push_cast; ring
  rw [hsum_val]; ring

/-- For `r > 0`, the Laplace integrand `minusIntegrand r` is integrable on `(0, ∞)`. -/
theorem bFun_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (minusIntegrand r) (Set.Ioi 0) :=
  (integrableOn_and_integral_minusIntegrand hr).1

/-- Closed-form divisor series for `b(r)` on `(0, ∞)`. -/
theorem bFun_eq_tsum_sigma {r : ℝ} (hr : 0 < r) :
    bFun r = -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
      (1 / Real.pi ^ 3 : ℂ) * (-2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4 +
        48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) /
          ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) := by
  rw [bFun_def, (integrableOn_and_integral_minusIntegrand hr).2]; ring

/-- Closed-form real divisor series for `f_-(r) = \mathrm{Re}(i b(r))` on `(0, ∞)`. -/
theorem fMinus_eq_tsum_sigma {r : ℝ} (hr : 0 < r) :
    fMinus r = 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 / Real.pi ^ 3 *
      (-2 / r ^ 6 + 6 / r ^ 4 +
        48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
  rw [fMinus_def, bFun_eq_tsum_sigma hr]
  have hcast : (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) /
      ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hcast]
  have hprod : Complex.I * (-4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
      (1 / Real.pi ^ 3 : ℂ) * (-2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4 +
        48 * ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) /
          (r ^ 2 + 2 * (n : ℝ)) ^ 3 : ℝ) : ℂ))) =
      ((4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 / Real.pi ^ 3 * (-2 / r ^ 6 + 6 / r ^ 4 +
        48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) /
          (r ^ 2 + 2 * (n : ℝ)) ^ 3) : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hprod, Complex.ofReal_re]

/-- For every `r > 0`, `bFun r` is purely imaginary and equals `-i * fMinus r`. -/
theorem bFun_eq_neg_I_mul_fMinus {r : ℝ} (hr : 0 < r) :
    bFun r = -Complex.I * (fMinus r : ℂ) := by
  rw [bFun_eq_tsum_sigma hr, fMinus_eq_tsum_sigma hr]
  have hcast : (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) /
      ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hcast]; push_cast; ring

/-- Uniform radial bound `‖bFun r‖ ≤ C * (r ^ (-2) + 1)` for `r ≥ 0`. -/
theorem norm_bFun_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ‖bFun r‖ ≤ C * (r ^ (-2 : ℝ) + 1) := by
  let S₀ : ℝ := 48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (2 * (n : ℝ)) ^ 3
  have hS₀_nonneg : 0 ≤ S₀ := mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ by positivity)
  let C : ℝ := (4 / Real.pi ^ 3) * (Real.pi ^ 2 / 2 + 3 * Real.pi ^ 2 / 2 + S₀ + 1)
  refine ⟨C, by positivity, fun r hr0 ↦ ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · rw [bFun_zero, norm_zero]; positivity
  have hpi2_ge : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hsin_le_one : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hsin_le_arg : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 ≤ Real.pi ^ 2 * r ^ 4 / 4 := by
    have habs : |Real.sin (Real.pi * r ^ 2 / 2)| ≤ |Real.pi * r ^ 2 / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs, show (Real.pi * r ^ 2 / 2) ^ 2 = Real.pi ^ 2 * r ^ 4 / 4 by ring] using hsq
  have hr_inv2 : (1 / r ^ 2 : ℝ) = r ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hr.le, one_div]; norm_num
  have hterm1 : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6) ≤
      (Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) := by
    rw [← hr_inv2]
    rcases le_or_gt r 1 with hr1 | hr1
    · calc Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6)
          ≤ (Real.pi ^ 2 * r ^ 4 / 4) * (2 / r ^ 6) := by gcongr
        _ = (Real.pi ^ 2 / 2) * (1 / r ^ 2) := by field_simp; ring
    · have hr26 : r ^ 2 ≤ r ^ 6 := by
        have h1 : 1 ≤ r ^ 4 := one_le_pow₀ hr1.le
        calc r ^ 2 = r ^ 2 * 1 := by ring
          _ ≤ r ^ 2 * r ^ 4 := by gcongr
          _ = r ^ 6 := by ring
      calc Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6)
          ≤ 1 * (2 / r ^ 6) := by gcongr
        _ ≤ 2 * (1 / r ^ 2) := by
            rw [one_mul, show 2 * (1 / r ^ 2) = 2 / r ^ 2 by ring]; gcongr
        _ ≤ (Real.pi ^ 2 / 2) * (1 / r ^ 2) := by gcongr; linarith
  have hterm2 : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4) ≤ 3 * Real.pi ^ 2 / 2 := by
    rcases le_or_gt r 1 with hr1 | hr1
    · calc Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4)
          ≤ (Real.pi ^ 2 * r ^ 4 / 4) * (6 / r ^ 4) := by gcongr
        _ = 3 * Real.pi ^ 2 / 2 := by field_simp; ring
    · calc Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4)
          ≤ 1 * (6 / r ^ 4) := by gcongr
        _ ≤ 6 := by rw [one_mul]; exact div_le_self (by norm_num) (one_le_pow₀ hr1.le)
        _ ≤ 3 * Real.pi ^ 2 / 2 := by linarith
  have hseries_le : 48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) /
      (r ^ 2 + 2 * (n : ℝ)) ^ 3 ≤ S₀ := by
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_sigma_div_add_pow_three r) summable_sigma_div_two_mul_pow_three) (by norm_num)
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hden : 2 * (n : ℝ) ≤ r ^ 2 + 2 * (n : ℝ) := le_add_of_nonneg_left (sq_nonneg r)
    gcongr
  have hnorm_b : ‖bFun r‖ = (4 / Real.pi ^ 3) * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
      |-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3|) := by
    rw [bFun_eq_neg_I_mul_fMinus hr, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, fMinus_eq_tsum_sigma hr]
    rw [show 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 / Real.pi ^ 3 *
        (-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
          (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) =
        (4 / Real.pi ^ 3) * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
          (-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have habs_le : |-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3| ≤
      2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 := by
    set T3 : ℝ := 48 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3
    calc |-2 / r ^ 6 + 6 / r ^ 4 + T3|
        ≤ |-2 / r ^ 6 + 6 / r ^ 4| + |T3| := abs_add_le (-2 / r ^ 6 + 6 / r ^ 4) T3
      _ ≤ (|-2 / r ^ 6| + |6 / r ^ 4|) + |T3| :=
          add_le_add_left (abs_add_le (-2 / r ^ 6) (6 / r ^ 4)) |T3|
      _ = 2 / r ^ 6 + 6 / r ^ 4 + T3 := by
          rw [show -2 / r ^ 6 = -(2 / r ^ 6) by ring, abs_neg,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
  rw [hnorm_b]
  have hr_neg2_nonneg : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
  have hterm3 : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (48 * ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) ≤ S₀ :=
    (mul_le_mul hsin_le_one hseries_le (by positivity) zero_le_one).trans_eq (one_mul S₀)
  have hmul_abs : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
      |-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3| ≤
      Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6) +
        Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4) +
        Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (48 * ∑' n : ℕ+,
          (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
    calc Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
          |-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3|
        ≤ Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
            (2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
              (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
            gcongr
      _ = Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6) +
            Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4) +
            Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (48 * ∑' n : ℕ+,
              (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by ring
  calc (4 / Real.pi ^ 3) * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
        |-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
          (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3|)
      ≤ (4 / Real.pi ^ 3) * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (2 / r ^ 6) +
          Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (6 / r ^ 4) +
          Real.sin (Real.pi * r ^ 2 / 2) ^ 2 * (48 * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3)) := by
          gcongr
    _ ≤ (4 / Real.pi ^ 3) * ((Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) +
          3 * Real.pi ^ 2 / 2 + S₀) := by gcongr
    _ ≤ C * (r ^ (-2 : ℝ) + 1) := by
        have h1 : (Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) ≤
            (Real.pi ^ 2 / 2 + 3 * Real.pi ^ 2 / 2 + S₀ + 1) * r ^ (-2 : ℝ) := by
          gcongr; linarith
        have h2 : 3 * Real.pi ^ 2 / 2 + S₀ ≤
            (Real.pi ^ 2 / 2 + 3 * Real.pi ^ 2 / 2 + S₀ + 1) * 1 := by
          linarith [sq_nonneg Real.pi]
        have hsum12 : (Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) + (3 * Real.pi ^ 2 / 2 + S₀) ≤
            (Real.pi ^ 2 / 2 + 3 * Real.pi ^ 2 / 2 + S₀ + 1) * (r ^ (-2 : ℝ) + 1) := by
          linarith
        calc (4 / Real.pi ^ 3) * ((Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) + 3 * Real.pi ^ 2 / 2 + S₀)
            = (4 / Real.pi ^ 3) *
                ((Real.pi ^ 2 / 2) * r ^ (-2 : ℝ) + (3 * Real.pi ^ 2 / 2 + S₀)) := by ring
          _ ≤ (4 / Real.pi ^ 3) *
                ((Real.pi ^ 2 / 2 + 3 * Real.pi ^ 2 / 2 + S₀ + 1) * (r ^ (-2 : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsum12 (by positivity)
          _ = C * (r ^ (-2 : ℝ) + 1) := by simp only [C]; ring

/-- Measurability of the radial kernel `x ↦ bFun ‖x‖` on `ℝ⁴`. -/
theorem measurable_bFun_norm :
    Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ bFun ‖x‖) := by
  let S : ℝ → ℂ := fun r ↦ ∑' n : ℕ+,
    (ArithmeticFunction.sigma 1 n : ℂ) / ((r : ℂ) ^ 2 + 2 * (n : ℂ)) ^ 3
  have hS_meas : Measurable S := Measurable.tsum fun n ↦ by fun_prop
  let g : ℝ → ℂ := fun r ↦ if 0 < r then
    -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) * (1 / Real.pi ^ 3 : ℂ) *
      (-2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4 + 48 * S r)
    else 0
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ bFun ‖x‖) =
      g ∘ (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖) := by
    ext x; simp only [Function.comp_apply, g]; split_ifs with hx
    · exact bFun_eq_tsum_sigma hx
    · have hx0 : ‖x‖ = 0 := le_antisymm (not_lt.mp hx) (norm_nonneg x)
      simp [hx0]
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi ((by fun_prop : Measurable fun r : ℝ ↦
      -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) * (1 / Real.pi ^ 3 : ℂ)).mul
      (((by fun_prop : Measurable fun r : ℝ ↦ -2 / (r : ℂ) ^ 6 + 6 / (r : ℂ) ^ 4).add
        (hS_meas.const_mul 48)))) measurable_const
  rw [heq]; exact hg_meas.comp continuous_norm.measurable

private lemma integrable_norm_rpow_neg_two_mul_schwartz
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ (-2 : ℝ) * ‖ψ x‖) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ (-2 : ℝ) * ‖ψ x‖) volume :=
    ((continuous_norm.measurable.pow_const _).mul ψ.continuous.measurable.norm).aestronglyMeasurable
  obtain ⟨M₀, _, hψ₀⟩ := ψ.decay 0 0
  have hψ_bound : ∀ x : EuclideanSpace ℝ (Fin 4), ‖ψ x‖ ≤ M₀ := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero] using hψ₀ x
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
    integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) < -2 := by simp; norm_num
    refine ((TauCeti.integrableOn_norm_rpow_ball hdim).const_mul M₀).mono' hmeas.restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)),
      mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (hψ_bound x) (Real.rpow_nonneg (norm_nonneg x) _)
  · refine ψ.integrable.norm.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hrpow : ‖x‖ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)).trans_eq (one_mul _)

/-- For every Schwartz function `ψ` on `ℝ⁴`, `x ↦ b(‖x‖) * ψ(x)` is Lebesgue integrable. -/
theorem bFun_norm_mul_schwartz_integrable (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ bFun ‖x‖ * ψ x) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ bFun ‖x‖ * ψ x) volume :=
    (measurable_bFun_norm.mul ψ.continuous.measurable).aestronglyMeasurable
  obtain ⟨C, _, hb⟩ := norm_bFun_le
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      C * (‖x‖ ^ (-2 : ℝ) * ‖ψ x‖ + ‖ψ x‖)) :=
    ((integrable_norm_rpow_neg_two_mul_schwartz ψ).add ψ.integrable.norm).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul]
  calc ‖bFun ‖x‖‖ * ‖ψ x‖ ≤ (C * (‖x‖ ^ (-2 : ℝ) + 1)) * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right (hb ‖x‖ (norm_nonneg x)) (norm_nonneg _)
    _ = C * (‖x‖ ^ (-2 : ℝ) * ‖ψ x‖ + ‖ψ x‖) := by ring

/-! ### Part 3: Non-realness, origin singularity, non-integrability, and sign-radius bounds -/

/-- `bFun 1` has strictly negative imaginary part, refuting real-valuedness of `b`. -/
theorem bFun_one_im_neg : (bFun 1).im < 0 := by
  rw [bFun_eq_neg_I_mul_fMinus zero_lt_one]
  simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
  rw [fMinus_eq_tsum_sigma zero_lt_one]
  have hsin : Real.sin (Real.pi * (1 : ℝ) ^ 2 / 2) = 1 := by
    rw [one_pow, mul_one, Real.sin_pi_div_two]
  have hsum : 0 ≤ ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / ((1 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 :=
    tsum_nonneg fun n ↦ by positivity
  rw [hsin]
  have hpos : 0 < 4 * (1 : ℝ) ^ 2 / Real.pi ^ 3 *
      (-2 / (1 : ℝ) ^ 6 + 6 / (1 : ℝ) ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / ((1 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3) := by
    have hpi3 : 0 < 4 * (1 : ℝ) ^ 2 / Real.pi ^ 3 := by positivity
    have hfac : 0 < -2 / (1 : ℝ) ^ 6 + 6 / (1 : ℝ) ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / ((1 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 := by linarith
    exact mul_pos hpi3 hfac
  linarith

/-- Exact inverse-square singularity at the origin: `r² f_-(r) → -2 / π` as `r → 0⁺`. -/
theorem tendsto_sq_mul_fMinus_zero :
    Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * fMinus r) (𝓝[>] 0) (𝓝 (-2 / Real.pi)) := by
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 * fMinus r =
      (Real.pi ^ 2 * (Real.sin (Real.pi * r ^ 2 / 2) / (Real.pi * r ^ 2 / 2)) ^ 2) *
        ((6 * r ^ 2 - 2) / Real.pi ^ 3 +
          (48 * r ^ 6 / Real.pi ^ 3) * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [fMinus_eq_tsum_sigma hr]
    have hr0 : r ≠ 0 := hr.ne'
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hr0, hpi0]
    ring
  rw [Filter.tendsto_congr' heq]
  have hsin_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.pi ^ 2 * (Real.sin (Real.pi * r ^ 2 / 2) / (Real.pi * r ^ 2 / 2)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2)) := by
    have hinner : Filter.Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2 / 2)
        (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : (0 : ℝ) = Real.pi * (0 : ℝ) ^ 2 / 2 := by ring
        conv_rhs => rw [h0]
        exact (by fun_prop : Continuous fun r : ℝ ↦
          Real.pi * r ^ 2 / 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact ne_of_gt (by positivity)
    have hsinc : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero
    simpa using tendsto_const_nhds.mul ((hsinc.comp hinner).pow 2)
  have hpoly_lim : Filter.Tendsto (fun r : ℝ ↦ (6 * r ^ 2 - 2) / Real.pi ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 / Real.pi ^ 3)) := by
    have h0 : -2 / Real.pi ^ 3 = (6 * (0 : ℝ) ^ 2 - 2) / Real.pi ^ 3 := by ring
    conv_rhs => rw [h0]
    exact (by fun_prop : Continuous fun r : ℝ ↦
      (6 * r ^ 2 - 2) / Real.pi ^ 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htail_lim : Filter.Tendsto (fun r : ℝ ↦
      (48 * r ^ 6 / Real.pi ^ 3) * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C₀ : ℝ := (48 / Real.pi ^ 3) *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (2 * (n : ℝ)) ^ 3
    have hup : Filter.Tendsto (fun r : ℝ ↦ r ^ 6 * C₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = (0 : ℝ) ^ 6 * C₀ := by ring
      conv_rhs => rw [h0]
      exact ((continuous_pow 6).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hr0 : 0 ≤ r := hr.le
      have hsum_nonneg : 0 ≤ ∑' n : ℕ+,
          (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 :=
        tsum_nonneg fun n ↦ by positivity
      positivity
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hsum_le : ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 ≤
          ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (2 * (n : ℝ)) ^ 3 :=
        (summable_sigma_div_add_pow_three r).tsum_le_tsum (fun n ↦ by
          have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
          have hden : 2 * (n : ℝ) ≤ r ^ 2 + 2 * (n : ℝ) := le_add_of_nonneg_left (sq_nonneg r)
          gcongr) summable_sigma_div_two_mul_pow_three
      have hr6 : 0 ≤ r ^ 6 := pow_nonneg hr.le 6
      calc (48 * r ^ 6 / Real.pi ^ 3) * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3
          = r ^ 6 * ((48 / Real.pi ^ 3) * ∑' n : ℕ+,
            (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by ring
        _ ≤ r ^ 6 * C₀ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hr6
  have hlim_prod := hsin_lim.mul (hpoly_lim.add htail_lim)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rwa [show Real.pi ^ 2 * (-2 / Real.pi ^ 3 + 0) = -2 / Real.pi by field_simp [hpi0]; ring]
    at hlim_prod

private noncomputable def unitVec0 : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  simp [unitVec0]

private lemma norm_smul_unitVec0 {r : ℝ} (hr : 0 ≤ r) : ‖r • unitVec0‖ = r := by
  rw [norm_smul, norm_unitVec0, mul_one, Real.norm_of_nonneg hr]

/-- No Schwartz function on `ℝ⁴` agrees with `x ↦ bFun ‖x‖` away from the origin. -/
theorem not_exists_schwartz_eq_bFun :
    ¬ ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ,
      ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → ψ x = bFun ‖x‖ := by
  rintro ⟨ψ, hψ⟩
  have hcont : Continuous fun r : ℝ ↦ r ^ 2 * (Complex.I * ψ (r • unitVec0)).re := by
    have hψc : Continuous fun r : ℝ ↦ ψ (r • unitVec0) :=
      ψ.continuous.comp (continuous_id.smul continuous_const)
    fun_prop
  have hlim0 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * (Complex.I * ψ (r • unitVec0)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = (0 : ℝ) ^ 2 * (Complex.I * ψ ((0 : ℝ) • unitVec0)).re := by ring
    conv_rhs => rw [h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ^ 2 * (Complex.I * ψ (r • unitVec0)).re = r ^ 2 * fMinus r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hne : r • unitVec0 ≠ 0 := by
      intro h0
      have hn : ‖r • unitVec0‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul_unitVec0 hr.le] at hn
      exact hr.ne' hn
    rw [hψ _ hne, norm_smul_unitVec0 hr.le, fMinus_def]
  have hlim1 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * fMinus r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlim0.congr' heq
  have hcontra : (0 : ℝ) = -2 / Real.pi := tendsto_nhds_unique hlim1 tendsto_sq_mul_fMinus_zero
  have hneg : -2 / Real.pi < 0 := div_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  linarith

/-- No real Schwartz function on `ℝ⁴` agrees with `fMinusVec` away from the origin. -/
theorem not_exists_schwartz_eq_fMinusVec :
    ¬ ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → ψ x = fMinusVec x := by
  rintro ⟨ψ, hψ⟩
  have hcont : Continuous fun r : ℝ ↦ r ^ 2 * ψ (r • unitVec0) :=
    (continuous_pow 2).mul (ψ.continuous.comp (continuous_id.smul continuous_const))
  have hlim0 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * ψ (r • unitVec0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = (0 : ℝ) ^ 2 * ψ ((0 : ℝ) • unitVec0) := by ring
    conv_rhs => rw [h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 * ψ (r • unitVec0) = r ^ 2 * fMinus r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hne : r • unitVec0 ≠ 0 := by
      intro h0
      have hn : ‖r • unitVec0‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul_unitVec0 hr.le] at hn
      exact hr.ne' hn
    rw [hψ _ hne, fMinusVec_def, norm_smul_unitVec0 hr.le]
  have hlim1 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * fMinus r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlim0.congr' heq
  have hcontra : (0 : ℝ) = -2 / Real.pi := tendsto_nhds_unique hlim1 tendsto_sq_mul_fMinus_zero
  have hneg : -2 / Real.pi < 0 := div_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  linarith

/-- The radial kernel `x ↦ bFun ‖x‖` is not Lebesgue integrable on `ℝ⁴`. -/
theorem not_integrable_bFun_euclideanSpace :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ bFun ‖x‖) := by
  intro hint
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖bFun ‖x‖‖) := hint.norm
  let r₁ : ℕ → ℝ := fun k ↦ Real.sqrt (2 * (k : ℝ) + 1 / 4)
  let r₂ : ℕ → ℝ := fun k ↦ Real.sqrt (2 * (k : ℝ) + 3 / 4)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 4)) := fun k ↦
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (r₂ k) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (r₁ k)
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurableSet_closedBall.diff measurableSet_ball
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxj, hxk⟩
    have h1 : ‖x‖ ≤ r₂ j := mem_closedBall_zero_iff.mp hxj.1
    have h2 : r₁ k ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hxk.2)
    have h3 : r₂ j < r₁ k := Real.sqrt_lt_sqrt (by positivity) (by
      have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith)
    linarith
  have hsumm_int : Summable (fun k : ℕ ↦ ∫ x in A k, ‖bFun ‖x‖‖) := by
    have hsum_meas : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖bFun ‖x‖‖)
        (Measure.sum fun k ↦ volume.restrict (A k)) := by
      have hle_sum : (Measure.sum fun k ↦ volume.restrict (A k)) ≤ volume := by
        rw [← Measure.restrict_iUnion hA_disj hA_meas]
        exact Measure.restrict_le_self
      exact hnorm_int.mono_measure hle_sum
    have hs := hsum_meas.summable_integral
    exact hs.congr fun k ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.norm_of_nonneg (norm_nonneg _))
  have hsin_lower : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let c₀ : ℝ := Real.sin (Real.pi / 8) ^ 2 / (2 * Real.pi)
  have hc₀_pos : 0 < c₀ := by positivity
  have hlower : ∀ k : ℕ, 1 ≤ k → c₀ / (k : ℝ) ≤ ∫ x in A k, ‖bFun ‖x‖‖ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hr₁_nonneg : 0 ≤ r₁ k := Real.sqrt_nonneg _
    have hr₁_le_r₂ : r₁ k ≤ r₂ k := Real.sqrt_le_sqrt (by linarith)
    have hvol : volume (A k) =
        ENNReal.ofReal (((2 * (k : ℝ) + 1 / 2) * (Real.pi ^ 2 / 2))) := by
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (r₁ k) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (r₂ k) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁_le_r₂)
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
      rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 2) hdim 0 (r₂ k),
        InnerProductSpace.volume_ball_of_dim_even (k := 2) hdim 0 (r₁ k)]
      simp only [hdim]
      rw [← ENNReal.ofReal_pow (le_trans hr₁_nonneg hr₁_le_r₂), ← ENNReal.ofReal_pow hr₁_nonneg,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      have hsq2 : (r₂ k) ^ 4 = (2 * (k : ℝ) + 3 / 4) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      have hsq1 : (r₁ k) ^ 4 = (2 * (k : ℝ) + 1 / 4) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hsq2, hsq1]; ring
    have hpt : ∀ x ∈ A k, 4 * Real.sin (Real.pi / 8) ^ 2 *
        (4 / (Real.pi ^ 3 * (2 * (k : ℝ) + 3 / 4) ^ 2)) ≤ ‖bFun ‖x‖‖ := by
      intro x hx
      have hx1 : r₁ k ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
      have hx2 : ‖x‖ ≤ r₂ k := mem_closedBall_zero_iff.mp hx.1
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hx1
      have hx_sq1 : 2 * (k : ℝ) + 1 / 4 ≤ ‖x‖ ^ 2 := by
        calc 2 * (k : ℝ) + 1 / 4 = (r₁ k) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr₁_nonneg hx1 2
      have hx_sq2 : ‖x‖ ^ 2 ≤ 2 * (k : ℝ) + 3 / 4 := by
        calc ‖x‖ ^ 2 ≤ (r₂ k) ^ 2 := pow_le_pow_left₀ hx_pos.le hx2 2
          _ = 2 * (k : ℝ) + 3 / 4 := Real.sq_sqrt (by positivity)
      have hre_le : fMinus ‖x‖ ≤ ‖bFun ‖x‖‖ := by
        rw [fMinus_def]
        calc (Complex.I * bFun ‖x‖).re ≤ ‖Complex.I * bFun ‖x‖‖ := Complex.re_le_norm _
          _ = ‖bFun ‖x‖‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      refine le_trans ?_ hre_le
      rw [fMinus_eq_tsum_sigma hx_pos]
      have hsin_sq : Real.sin (Real.pi / 8) ^ 2 ≤ Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 := by
        have hper : Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 =
            Real.sin (Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2) ^ 2 := by
          have hdiff_eq : Real.pi * ‖x‖ ^ 2 / 2 =
              Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2 + (k : ℕ) * Real.pi := by ring
          rw [hdiff_eq, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
            neg_one_sq, one_pow, one_mul]
        rw [hper]
        have hlo : Real.pi / 8 ≤ Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2 := by
          nlinarith [Real.pi_pos]
        have hhi : Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2 ≤ 3 * Real.pi / 8 := by
          nlinarith [Real.pi_pos]
        have h1 : Real.sin (Real.pi / 8) ≤ Real.sin (Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2) := by
          rcases le_total (Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2) (Real.pi / 2) with hle | hge
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) hle hlo
          · have hsym : Real.sin (Real.pi - Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2) =
                Real.sin (Real.pi * (‖x‖ ^ 2 - 2 * (k : ℝ)) / 2) := Real.sin_pi_sub _
            rw [← hsym]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
        exact pow_le_pow_left₀ hsin_lower.le h1 2
      have hseries_nonneg : 0 ≤ 48 * ∑' n : ℕ+,
          (ArithmeticFunction.sigma 1 n : ℝ) / (‖x‖ ^ 2 + 2 * (n : ℝ)) ^ 3 :=
        mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ by positivity)
      have hpoly_ge : 4 / (2 * (k : ℝ) + 3 / 4) ^ 2 ≤ -2 / ‖x‖ ^ 6 + 6 / ‖x‖ ^ 4 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hnum_ge : 4 * (2 * (k : ℝ) + 3 / 4) ≤ 6 * ‖x‖ ^ 2 - 2 := by linarith
        have hnum_nn : 0 ≤ 6 * ‖x‖ ^ 2 - 2 := le_trans (by positivity) hnum_ge
        have hx6_le : ‖x‖ ^ 6 ≤ (2 * (k : ℝ) + 3 / 4) ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hx_sq2 3
        have hrew : -2 / ‖x‖ ^ 6 + 6 / ‖x‖ ^ 4 = (6 * ‖x‖ ^ 2 - 2) / ‖x‖ ^ 6 := by
          have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'
          field_simp [hx0]; ring
        rw [hrew]
        have hpos : (2 * (k : ℝ) + 3 / 4) ≠ 0 := by positivity
        calc 4 / (2 * (k : ℝ) + 3 / 4) ^ 2
            = (4 * (2 * (k : ℝ) + 3 / 4)) / (2 * (k : ℝ) + 3 / 4) ^ 3 := by
                field_simp [hpos]
          _ ≤ (6 * ‖x‖ ^ 2 - 2) / ‖x‖ ^ 6 := by gcongr
      have hpoly_nonneg : 0 ≤ -2 / ‖x‖ ^ 6 + 6 / ‖x‖ ^ 4 := le_trans (by positivity) hpoly_ge
      have hrew_l : 4 * Real.sin (Real.pi / 8) ^ 2 *
          (4 / (Real.pi ^ 3 * (2 * (k : ℝ) + 3 / 4) ^ 2)) =
          (4 * Real.sin (Real.pi / 8) ^ 2 / Real.pi ^ 3) * (4 / (2 * (k : ℝ) + 3 / 4) ^ 2) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden0 : (2 * (k : ℝ) + 3 / 4) ^ 2 ≠ 0 := by positivity
        field_simp [hpi0, hden0]
      rw [hrew_l]
      calc (4 * Real.sin (Real.pi / 8) ^ 2 / Real.pi ^ 3) * (4 / (2 * (k : ℝ) + 3 / 4) ^ 2)
          ≤ (4 * Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 / Real.pi ^ 3) *
              (-2 / ‖x‖ ^ 6 + 6 / ‖x‖ ^ 4) := by
            exact mul_le_mul (by gcongr) hpoly_ge (by positivity) (by positivity)
        _ ≤ (4 * Real.sin (Real.pi * ‖x‖ ^ 2 / 2) ^ 2 / Real.pi ^ 3) *
              (-2 / ‖x‖ ^ 6 + 6 / ‖x‖ ^ 4 + 48 * ∑' n : ℕ+,
                (ArithmeticFunction.sigma 1 n : ℝ) / (‖x‖ ^ 2 + 2 * (n : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hseries_nonneg) (by positivity)
    have hconst_int := setIntegral_ge_of_const_le (hA_meas k)
      (ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top))
      (fun x hx ↦ hpt x hx) (hnorm_int.integrableOn)
    rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hconst_int
    refine le_trans ?_ hconst_int
    have hsimp : ((2 * (k : ℝ) + 1 / 2) * (Real.pi ^ 2 / 2)) *
        (4 * Real.sin (Real.pi / 8) ^ 2 * (4 / (Real.pi ^ 3 * (2 * (k : ℝ) + 3 / 4) ^ 2))) =
        Real.sin (Real.pi / 8) ^ 2 * (8 * (2 * (k : ℝ) + 1 / 2)) /
          (Real.pi * (2 * (k : ℝ) + 3 / 4) ^ 2) := by
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi0]; ring
    rw [hsimp]
    change Real.sin (Real.pi / 8) ^ 2 / (2 * Real.pi) / (k : ℝ) ≤ _
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk_poly : (2 * (k : ℝ) + 3 / 4) ^ 2 ≤ 16 * (k : ℝ) * (2 * (k : ℝ) + 1 / 2) := by
      have hge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    calc Real.sin (Real.pi / 8) ^ 2 * (Real.pi * (2 * (k : ℝ) + 3 / 4) ^ 2)
        ≤ Real.sin (Real.pi / 8) ^ 2 * (Real.pi * (16 * (k : ℝ) * (2 * (k : ℝ) + 1 / 2))) := by
            gcongr
      _ = Real.sin (Real.pi / 8) ^ 2 * (8 * (2 * (k : ℝ) + 1 / 2)) * (2 * Real.pi * (k : ℝ)) := by
            ring
  have hharm : Summable (fun k : ℕ ↦ c₀ / (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsumm_int
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [CharP.cast_eq_zero, div_zero]
      exact integral_nonneg fun _ ↦ norm_nonneg _
    · exact hlower k (Nat.one_le_iff_ne_zero.mpr hk)
  have hharm' : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    have h1 := hharm.mul_left c₀⁻¹
    refine h1.congr fun k ↦ ?_
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hc₀_pos.ne']
  exact Real.not_summable_natCast_inv hharm'

/-- For every `r ≥ 1 / √3`, `fMinus r ≥ 0`. -/
theorem fMinus_nonneg_of_one_div_sqrt_three_le {r : ℝ} (hr : 1 / Real.sqrt 3 ≤ r) :
    0 ≤ fMinus r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [fMinus_eq_tsum_sigma hr_pos]
  have hr_sq : 1 / 3 ≤ r ^ 2 := by
    have h1 : (1 / Real.sqrt 3) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
  have hpoly : 0 ≤ -2 / r ^ 6 + 6 / r ^ 4 := by
    have hrew : -2 / r ^ 6 + 6 / r ^ 4 = (6 * r ^ 2 - 2) / r ^ 6 := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp [hr0]; ring
    rw [hrew]; exact div_nonneg (by linarith) (by positivity)
  have hsum : 0 ≤ ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 :=
    tsum_nonneg fun n ↦ by positivity
  exact mul_nonneg (by positivity) (by linarith)

private lemma inv_sqrt_cube_le_two_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 3 ≤
      2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  set a : ℝ := Real.sqrt (k : ℝ)
  set b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < a := Real.sqrt_pos.mpr hk_pos
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hb2 : b ^ 2 = (k : ℝ) + 1 := by
    simpa [b, Nat.cast_add, Nat.cast_one] using Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have hdiff : (b - a) * (b + a) = 1 := by nlinarith
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : a ≤ 2 * b ^ 2 * (b - a) := by
    have hmul : a * (b + a) ≤ 2 * b ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hmul hba_nonneg
    nlinarith
  rw [show 2 * (1 / a - 1 / b) = 2 * b ^ 2 * (b - a) / (a * b ^ 3) by field_simp,
    show 1 / b ^ 3 = a / (a * b ^ 3) by field_simp]
  exact div_le_div_of_nonneg_right hstep (by positivity)

private lemma sum_Icc_two_inv_sqrt_cube_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, (1 / Real.sqrt (m : ℝ) ^ 3) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m _ =>
    rcases le_or_gt m 0 with hm0 | hm0
    · interval_cases m; simp
    · have hpart : ∀ n : ℕ, 1 ≤ n →
          ∑ j ∈ Finset.Icc 2 n, (1 / Real.sqrt (j : ℝ) ^ 3) ≤ 2 - 2 / Real.sqrt (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ihk =>
          rcases eq_or_ne k 0 with rfl | hk0
          · norm_num
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hsplit : ∑ j ∈ Finset.Icc 2 (k + 1), (1 / Real.sqrt (j : ℝ) ^ 3) =
                (∑ j ∈ Finset.Icc 2 k, (1 / Real.sqrt (j : ℝ) ^ 3)) +
                  1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 3 := by
              have hk2 : 2 ≤ k + 1 := by omega
              have hIcc : insert (k + 1) (Finset.Icc 2 k) = Finset.Icc 2 (k + 1) :=
                Finset.insert_Icc_right_eq_Icc_succ hk2
              rw [← hIcc, Finset.sum_insert (by simp), add_comm]
            have hst := inv_sqrt_cube_le_two_sub hk1
            rw [mul_sub, mul_one_div, mul_one_div] at hst
            have hk_ih := ihk hk1
            linarith
      have h1 := hpart (m + 1) (by omega)
      have hnn : 0 ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- At `r = 1 / 2`, `fMinus (1 / 2) < 0`. -/
theorem fMinus_half_neg : fMinus (1 / 2) < 0 := by
  rw [fMinus_eq_tsum_sigma (by norm_num)]
  have hsin_pos : 0 < Real.sin (Real.pi * (1 / 2 : ℝ) ^ 2 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsum_le : ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 ≤ 5 / 8 := by
    have hpnat_eq :
        (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3) =
        ∑' n : ℕ, if 0 < n then
          (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 else 0 := by
      change ∑' x : Set.Ioi (0 : ℕ),
        (ArithmeticFunction.sigma 1 x : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (x : ℝ)) ^ 3 = _
      rw [tsum_subtype (Set.Ioi (0 : ℕ))
        (fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3)]
      congr 1; ext n; simp [Set.indicator_apply]
    rw [hpnat_eq]
    refine Real.tsum_le_of_sum_range_le (fun n ↦ by split_ifs <;> positivity) fun N ↦ ?_
    have hsub : ∑ n ∈ Finset.range N, (if 0 < n then
        (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 else 0) ≤
        ∑ n ∈ Finset.Icc 1 (max 1 N),
          (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x _ _ ↦ by positivity)
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx ⊢
      omega
    have hsplit : ∑ n ∈ Finset.Icc 1 (max 1 N),
        (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 =
        (ArithmeticFunction.sigma 1 (1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (1 : ℝ)) ^ 3 +
        ∑ n ∈ Finset.Icc 2 (max 1 N),
          (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 := by
      rw [← Finset.insert_Icc_succ_left_eq_Icc (by omega),
        Finset.sum_insert (by simp)]
      norm_num
    have hterm1 : (ArithmeticFunction.sigma 1 (1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (1 : ℝ)) ^ 3 ≤
        1 / 8 := by
      simp only [ArithmeticFunction.sigma_one_apply, Nat.divisors_one, Finset.sum_singleton,
        Nat.cast_one]
      norm_num
    have htail : ∑ n ∈ Finset.Icc 2 (max 1 N),
        (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 ≤ 1 / 2 := by
      have hterm_le : ∀ n ∈ Finset.Icc 2 (max 1 N),
          (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 ≤
            (1 / 4 : ℝ) * (1 / Real.sqrt (n : ℝ) ^ 3) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have h2 := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (by omega : 0 < n)
        have hsig := sigma_one_le_two_rpow n
        have hsqrt3 : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrpow_mul : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hden : 2 * (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ) :=
          le_add_of_nonneg_left (by positivity)
        calc (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3
            ≤ (2 * (n : ℝ) ^ (3 / 2 : ℝ)) / (2 * (n : ℝ)) ^ 3 := by gcongr
          _ = (1 / 4 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
              rw [mul_pow, ← hrpow_mul]; field_simp; ring
          _ = (1 / 4 : ℝ) * (1 / Real.sqrt (n : ℝ) ^ 3) := by rw [hsqrt3]
      calc ∑ n ∈ Finset.Icc 2 (max 1 N),
            (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3
          ≤ ∑ n ∈ Finset.Icc 2 (max 1 N), (1 / 4 : ℝ) * (1 / Real.sqrt (n : ℝ) ^ 3) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / 4 : ℝ) * ∑ n ∈ Finset.Icc 2 (max 1 N), (1 / Real.sqrt (n : ℝ) ^ 3) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            (sum_Icc_two_inv_sqrt_cube_le (max 1 N)) (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith
  have hfac_neg : -2 / (1 / 2 : ℝ) ^ 6 + 6 / (1 / 2 : ℝ) ^ 4 + 48 * ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / ((1 / 2 : ℝ) ^ 2 + 2 * (n : ℝ)) ^ 3 < 0 := by
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hfac_neg

/-- Lower bound `1 / 2 ≤ signRadius fMinusVec`. -/
theorem half_le_signRadius_fMinusVec : (1 / 2 : ℝ) ≤ signRadius fMinusVec := by
  have hne :
      { M : ℝ | 0 ≤ M ∧ ∀ y : EuclideanSpace ℝ (Fin 4), M ≤ ‖y‖ → 0 ≤ fMinusVec y }.Nonempty :=
    ⟨1 / Real.sqrt 3, by positivity, fun y hy ↦ fMinus_nonneg_of_one_div_sqrt_three_le hy⟩
  have hx : fMinusVec ((1 / 2 : ℝ) • unitVec0) < 0 := by
    rw [fMinusVec_def, norm_smul_unitVec0 (by norm_num)]
    exact fMinus_half_neg
  have hle := le_signRadius_of_neg fMinusVec hne hx
  rwa [norm_smul_unitVec0 (by norm_num)] at hle

/-- Upper bound `signRadius fMinusVec ≤ 1 / √3`. -/
theorem signRadius_fMinusVec_le_one_div_sqrt_three :
    signRadius fMinusVec ≤ 1 / Real.sqrt 3 :=
  signRadius_le fMinusVec (by positivity) fun x hx ↦ fMinus_nonneg_of_one_div_sqrt_three_le hx

/-- The sign radius of `fMinusVec` is strictly smaller than `√2`. -/
theorem signRadius_fMinusVec_lt_sqrt_two : signRadius fMinusVec < Real.sqrt 2 := by
  refine lt_of_le_of_lt signRadius_fMinusVec_le_one_div_sqrt_three ?_
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  calc (1 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    _ = Real.sqrt 2 * Real.sqrt 3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- `-fMinusVec` is not eventually nonnegative on any exterior of a ball, so its sign-radius set
is empty. -/
theorem signRadiusSet_neg_fMinusVec_empty :
    { M : ℝ | 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 4), M ≤ ‖x‖ → 0 ≤ -fMinusVec x } = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro M ⟨hM0, hM⟩
  let k : ℕ := Nat.ceil (M ^ 2) + 1
  let r : ℝ := Real.sqrt (2 * (k : ℝ) + 1)
  have hk_ge : M ^ 2 ≤ (k : ℝ) := by
    calc M ^ 2 ≤ (Nat.ceil (M ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hMr : M ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hx_nonneg : 0 ≤ -fMinusVec (r • unitVec0) :=
    hM (r • unitVec0) (by rwa [norm_smul_unitVec0 hr_pos.le])
  rw [fMinusVec_def, norm_smul_unitVec0 hr_pos.le, fMinus_eq_tsum_sigma hr_pos] at hx_nonneg
  have hsin_sq : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 = 1 := by
    rw [hr_sq, show Real.pi * (2 * (k : ℝ) + 1) / 2 = Real.pi / 2 + (k : ℕ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hpoly_pos : 0 < -2 / r ^ 6 + 6 / r ^ 4 := by
    have hrew : -2 / r ^ 6 + 6 / r ^ 4 = (6 * r ^ 2 - 2) / r ^ 6 := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp [hr0]; ring
    rw [hrew, hr_sq]
    exact div_pos (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by positivity)
  have hsum_nonneg : 0 ≤ ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3 :=
    tsum_nonneg fun n ↦ by positivity
  have hf_pos : 0 < 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 / Real.pi ^ 3 *
      (-2 / r ^ 6 + 6 / r ^ 4 + 48 * ∑' n : ℕ+,
        (ArithmeticFunction.sigma 1 n : ℝ) / (r ^ 2 + 2 * (n : ℝ)) ^ 3) := by
    rw [hsin_sq]
    exact mul_pos (by positivity) (by linarith)
  linarith

/-! ### Part 4: Checkerboard lattice $D_4$, its dual $D_4^*$, homothety, and scaling -/

/-- Canonical embedding of `Fin 4 → ℚ` into four-dimensional real Euclidean space. -/
@[expose] noncomputable def ratToEuclidean4 (v : Fin 4 → ℚ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

/-- Definitional unfolding of `ratToEuclidean4`. -/
lemma ratToEuclidean4_def (v : Fin 4 → ℚ) :
    ratToEuclidean4 v = WithLp.toLp 2 (fun i ↦ (v i : ℝ)) := rfl

/-- Coordinate evaluation of `ratToEuclidean4`. -/
@[simp]
lemma ratToEuclidean4_apply (v : Fin 4 → ℚ) (i : Fin 4) :
    ratToEuclidean4 v i = (v i : ℝ) := rfl

/-- The squared Euclidean norm of `ratToEuclidean4 v` equals the bilinear form of
`TauCeti.IntegralLattice.checkerboardLattice 4` on `(v, v)`. -/
theorem norm_sq_ratToEuclidean4 (v : Fin 4 → ℚ) :
    ‖ratToEuclidean4 v‖ ^ 2 =
      ((TauCeti.IntegralLattice.checkerboardLattice 4).form v v : ℝ) := by
  rw [TauCeti.IntegralLattice.checkerboardLattice_form_apply, ratToEuclidean4_def,
    EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Minimal nonzero vector length in the `D_4` checkerboard lattice is `√2`. -/
theorem d4_minimal_norm_sq :
    (∀ v ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).carrier, v ≠ 0 →
      2 ≤ ‖ratToEuclidean4 v‖ ^ 2) ∧
    ∃ v ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).carrier,
      v ≠ 0 ∧ ‖ratToEuclidean4 v‖ = Real.sqrt 2 := by
  constructor
  · intro v hv hne
    rw [norm_sq_ratToEuclidean4, TauCeti.IntegralLattice.checkerboardLattice_form_apply]
    rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff] at hv
    obtain ⟨hz, ⟨m, hm⟩⟩ := hv
    choose z hz_eq using hz
    have hsum_z : ∑ i : Fin 4, z i = 2 * m := by
      have hq : ((∑ i : Fin 4, z i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
        push_cast; simp_rw [← hz_eq]; exact hm
      exact_mod_cast hq
    have heven_sq : Even (∑ i : Fin 4, z i ^ 2) := by
      have hev_term : ∀ i : Fin 4, Even (z i ^ 2 - z i) := fun i ↦ by
        rw [show z i ^ 2 - z i = z i * (z i - 1) by ring]
        exact Int.even_mul_pred_self (z i)
      have hev_diff : Even (∑ i : Fin 4, (z i ^ 2 - z i)) := by
        simpa only [Fin.sum_univ_four] using
          (((hev_term 0).add (hev_term 1)).add (hev_term 2)).add (hev_term 3)
      have hev_sum : Even (∑ i : Fin 4, z i) := ⟨m, by omega⟩
      have hdiff_eq : (∑ i : Fin 4, z i ^ 2) =
          (∑ i : Fin 4, (z i ^ 2 - z i)) + ∑ i : Fin 4, z i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hdiff_eq]
      exact hev_diff.add hev_sum
    have hpos_sq : 0 < ∑ i : Fin 4, z i ^ 2 := by
      have hex : ∃ i : Fin 4, z i ≠ 0 := by
        by_contra h
        push Not at h
        apply hne; ext i; rw [hz_eq i, h i]; simp
      obtain ⟨i₀, hi₀⟩ := hex
      have hi₀_pos : 0 < z i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hle := Finset.single_le_sum (f := fun i : Fin 4 ↦ z i ^ 2)
        (fun i _ ↦ sq_nonneg (z i)) (Finset.mem_univ i₀)
      omega
    have hge2 : (2 : ℤ) ≤ ∑ i : Fin 4, z i ^ 2 := by
      rcases heven_sq with ⟨k, hk⟩; omega
    have hcast : ((∑ i : Fin 4, v i * v i : ℚ) : ℝ) = ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hz_eq i]; push_cast; ring
    rw [hcast]
    exact_mod_cast hge2
  · let v₀ : Fin 4 → ℚ := ![1, 1, 0, 0]
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff]
      refine ⟨fun i ↦ ?_, ⟨1, by simp [v₀, Fin.sum_univ_four]; norm_num⟩⟩
      fin_cases i
      · exact ⟨1, by simp [v₀]⟩
      · exact ⟨1, by simp [v₀]⟩
      · exact ⟨0, by simp [v₀]⟩
      · exact ⟨0, by simp [v₀]⟩
    · intro h0
      have := congrFun h0 0
      simp [v₀] at this
    · have hsq : ‖ratToEuclidean4 v₀‖ ^ 2 = 2 := by
        rw [norm_sq_ratToEuclidean4, TauCeti.IntegralLattice.checkerboardLattice_form_apply,
          Fin.sum_univ_four]
        simp [v₀]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Minimal nonzero vector length in the dual lattice `D_4^*` is `1`, achieved by
`checkerboardVector 4`. -/
theorem d4Dual_minimal_norm_sq :
    (∀ v ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).dualCarrier, v ≠ 0 →
      1 ≤ ‖ratToEuclidean4 v‖ ^ 2) ∧
    TauCeti.IntegralLattice.checkerboardVector 4 ∈
      (TauCeti.IntegralLattice.checkerboardLattice 4).dualCarrier ∧
    TauCeti.IntegralLattice.checkerboardVector 4 ≠ 0 ∧
    ‖ratToEuclidean4 (TauCeti.IntegralLattice.checkerboardVector 4)‖ = 1 := by
  refine ⟨?_, TauCeti.IntegralLattice.checkerboardVector_mem_dualCarrier, ?_, ?_⟩
  · intro v hv hne
    rw [norm_sq_ratToEuclidean4, TauCeti.IntegralLattice.checkerboardLattice_form_apply]
    rw [TauCeti.IntegralLattice.mem_checkerboardLattice_dualCarrier_iff] at hv
    obtain ⟨hdiff, ⟨m, hm⟩⟩ := hv
    choose d hd using hdiff
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hint : ∀ i : Fin 4, ∃ w : ℤ, v i = (w : ℚ) := fun i ↦ by
        refine ⟨d i + k, ?_⟩
        have hlast : v ⊤ = (k : ℚ) := by
          have hm' : 2 * v ⊤ = 2 * (k : ℚ) := by
            rw [hm, hk]; push_cast; ring
          linarith
        have hdi := hd i
        push_cast; linarith
      choose w hw using hint
      have hex : ∃ i : Fin 4, w i ≠ 0 := by
        by_contra h; push Not at h
        apply hne; ext i; rw [hw i, h i]; simp
      obtain ⟨i₀, hi₀⟩ := hex
      have h1 : (1 : ℤ) ≤ ∑ i : Fin 4, w i ^ 2 := by
        have hi₀_ge : (1 : ℤ) ≤ w i₀ ^ 2 := by
          have hsq : 0 < w i₀ ^ 2 := sq_pos_of_ne_zero hi₀
          omega
        have hle := Finset.single_le_sum (f := fun i : Fin 4 ↦ w i ^ 2)
          (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀)
        omega
      have hcast : ((∑ i : Fin 4, v i * v i : ℚ) : ℝ) = ((∑ i : Fin 4, w i ^ 2 : ℤ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw i]; push_cast; ring
      rw [hcast]
      exact_mod_cast h1
    · have hterm : ∀ i : Fin 4, (1 : ℚ) ≤ (2 * v i) ^ 2 := fun i ↦ by
        have h2v : 2 * v i = ((2 * d i + (2 * k + 1) : ℤ) : ℚ) := by
          have hdi := hd i
          have hmk : (m : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
          push_cast; linarith [hm, hmk]
        rw [h2v]
        have hne0 : (2 * d i + (2 * k + 1) : ℤ) ≠ 0 := by omega
        have hsq1 : (1 : ℤ) ≤ (2 * d i + (2 * k + 1) : ℤ) ^ 2 := by
          have hpos : 0 < (2 * d i + (2 * k + 1) : ℤ) ^ 2 := sq_pos_of_ne_zero hne0
          omega
        exact_mod_cast hsq1
      have hsum4 : (4 : ℚ) ≤ ∑ i : Fin 4, (2 * v i) ^ 2 := by
        calc (4 : ℚ) = ∑ _i : Fin 4, (1 : ℚ) := by norm_num
          _ ≤ ∑ i : Fin 4, (2 * v i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      have hsum_eq : ∑ i : Fin 4, (2 * v i) ^ 2 = 4 * ∑ i : Fin 4, v i * v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hq1 : (1 : ℚ) ≤ ∑ i : Fin 4, v i * v i := by linarith
      exact_mod_cast hq1
  · intro h0
    have hsq : ‖ratToEuclidean4 (TauCeti.IntegralLattice.checkerboardVector 4)‖ ^ 2 = 1 := by
      rw [norm_sq_ratToEuclidean4,
        TauCeti.IntegralLattice.checkerboardLattice_form_checkerboardVector_self]
      norm_num
    rw [h0] at hsq
    have hzero : ratToEuclidean4 0 = 0 := by ext i; simp [ratToEuclidean4]
    rw [hzero, norm_zero] at hsq
    norm_num at hsq
  · have hsq : ‖ratToEuclidean4 (TauCeti.IntegralLattice.checkerboardVector 4)‖ ^ 2 = 1 := by
      rw [norm_sq_ratToEuclidean4,
        TauCeti.IntegralLattice.checkerboardLattice_form_checkerboardVector_self]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- The dual lattice `D_4^*` is homothetic to `D_4` with similarity factor `1 / √2` (quadratic
form scaling by `1 / 2`). -/
theorem d4Dual_homothetic_d4 :
    ∃ T : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ),
      (∀ x : Fin 4 → ℚ, (TauCeti.IntegralLattice.checkerboardLattice 4).form (T x) (T x) =
        (1 / 2 : ℚ) * (TauCeti.IntegralLattice.checkerboardLattice 4).form x x) ∧
      (∀ x : Fin 4 → ℚ, x ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).carrier ↔
        T x ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).dualCarrier) := by
  let f : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun x ↦
    ![(x 0 + x 1) / 2, (x 0 - x 1) / 2, (x 2 + x 3) / 2, (x 2 - x 3) / 2]
  let g : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun y ↦
    ![y 0 + y 1, y 0 - y 1, y 2 + y 3, y 2 - y 3]
  let T : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := f
      invFun := g
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [f] <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [f, g] <;> ring
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [f, g] }
  refine ⟨T, ?_, ?_⟩
  · intro x
    have hf0 : T x 0 = (x 0 + x 1) / 2 := rfl
    have hf1 : T x 1 = (x 0 - x 1) / 2 := rfl
    have hf2 : T x 2 = (x 2 + x 3) / 2 := rfl
    have hf3 : T x 3 = (x 2 - x 3) / 2 := rfl
    simp only [TauCeti.IntegralLattice.checkerboardLattice_form_apply, Fin.sum_univ_four, hf0, hf1,
      hf2, hf3]
    ring
  · intro x
    have hlast : (⊤ : Fin 4) = (3 : Fin 4) := by decide
    rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff,
      TauCeti.IntegralLattice.mem_checkerboardLattice_dualCarrier_iff, hlast]
    constructor
    · rintro ⟨hz, ⟨m, hm⟩⟩
      choose z hz_eq using hz
      have hsum : z 0 + z 1 + z 2 + z 3 = 2 * m := by
        have hq : ((z 0 + z 1 + z 2 + z 3 : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
          rw [Fin.sum_univ_four] at hm
          push_cast; simp_rw [← hz_eq]; exact hm
        exact_mod_cast hq
      refine ⟨fun i ↦ ?_, ⟨z 2 - z 3, ?_⟩⟩
      · fin_cases i
        · refine ⟨m - z 2, ?_⟩
          change (x 0 + x 1) / 2 - (x 2 - x 3) / 2 = ((m - z 2 : ℤ) : ℚ)
          rw [hz_eq 0, hz_eq 1, hz_eq 2, hz_eq 3]
          have hq : ((z 0 : ℚ) + z 1 + z 2 + z 3) = 2 * (m : ℚ) := by exact_mod_cast hsum
          push_cast; linarith
        · refine ⟨m - z 1 - z 2, ?_⟩
          change (x 0 - x 1) / 2 - (x 2 - x 3) / 2 = ((m - z 1 - z 2 : ℤ) : ℚ)
          rw [hz_eq 0, hz_eq 1, hz_eq 2, hz_eq 3]
          have hq : ((z 0 : ℚ) + z 1 + z 2 + z 3) = 2 * (m : ℚ) := by exact_mod_cast hsum
          push_cast; linarith
        · refine ⟨z 3, ?_⟩
          change (x 2 + x 3) / 2 - (x 2 - x 3) / 2 = (z 3 : ℚ)
          rw [hz_eq 3]; ring
        · refine ⟨0, ?_⟩
          change (x 2 - x 3) / 2 - (x 2 - x 3) / 2 = ((0 : ℤ) : ℚ)
          ring
      · change 2 * ((x 2 - x 3) / 2) = ((z 2 - z 3 : ℤ) : ℚ)
        rw [hz_eq 2, hz_eq 3]; push_cast; ring
    · rintro ⟨hdiff, ⟨a, ha⟩⟩
      choose d hd using hdiff
      have hT3 : 2 * ((x 2 - x 3) / 2) = (a : ℚ) := by simpa [T, f] using ha
      have hT0 : (x 0 + x 1) / 2 - (x 2 - x 3) / 2 = (d 0 : ℚ) := by simpa [T, f] using hd 0
      have hT1 : (x 0 - x 1) / 2 - (x 2 - x 3) / 2 = (d 1 : ℚ) := by simpa [T, f] using hd 1
      have hT2 : (x 2 + x 3) / 2 - (x 2 - x 3) / 2 = (d 2 : ℚ) := by simpa [T, f] using hd 2
      have hx0 : x 0 = ((d 0 + d 1 + a : ℤ) : ℚ) := by push_cast; linarith
      have hx1 : x 1 = ((d 0 - d 1 : ℤ) : ℚ) := by push_cast; linarith
      have hx2 : x 2 = ((d 2 + a : ℤ) : ℚ) := by push_cast; linarith
      have hx3 : x 3 = ((d 2 : ℤ) : ℚ) := by linarith
      refine ⟨fun i ↦ ?_, ⟨d 0 + d 2 + a, ?_⟩⟩
      · fin_cases i
        · exact ⟨d 0 + d 1 + a, hx0⟩
        · exact ⟨d 0 - d 1, hx1⟩
        · exact ⟨d 2 + a, hx2⟩
        · exact ⟨d 2, hx3⟩
      · rw [Fin.sum_univ_four, hx0, hx1, hx2, hx3]
        push_cast; ring

/-- Rescaling `D_4` by `c = 2 ^ (-1 / 4)` gives minimal nonzero Euclidean norm `2 ^ (1 / 4)` for
both `c D_4` and `c⁻¹ D_4^*`. -/
theorem d4_scaled_self_dual_minimal_norm :
    (∀ v ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).carrier, v ≠ 0 →
      (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ‖((2 : ℝ) ^ (-1 / 4 : ℝ)) • ratToEuclidean4 v‖) ∧
    (∃ v ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).carrier,
      v ≠ 0 ∧ ‖((2 : ℝ) ^ (-1 / 4 : ℝ)) • ratToEuclidean4 v‖ = (2 : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ w ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).dualCarrier, w ≠ 0 →
      (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ‖((2 : ℝ) ^ (-1 / 4 : ℝ))⁻¹ • ratToEuclidean4 w‖) ∧
    (∃ w ∈ (TauCeti.IntegralLattice.checkerboardLattice 4).dualCarrier,
      w ≠ 0 ∧ ‖((2 : ℝ) ^ (-1 / 4 : ℝ))⁻¹ • ratToEuclidean4 w‖ = (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (-1 / 4 : ℝ) := by positivity
  have hcinv : ((2 : ℝ) ^ (-1 / 4 : ℝ))⁻¹ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hc_mul_sqrt2 : (2 : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  obtain ⟨hd4_ge, ⟨v₀, hv₀_mem, hv₀_ne, hv₀_norm⟩⟩ := d4_minimal_norm_sq
  obtain ⟨hd4d_ge, hw₀_mem, hw₀_ne, hw₀_norm⟩ := d4Dual_minimal_norm_sq
  refine ⟨?_, ⟨v₀, hv₀_mem, hv₀_ne, ?_⟩, ?_,
    ⟨TauCeti.IntegralLattice.checkerboardVector 4, hw₀_mem, hw₀_ne, ?_⟩⟩
  · intro v hv hne
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hv_norm : Real.sqrt 2 ≤ ‖ratToEuclidean4 v‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hd4_ge v hv hne⟩
    calc (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt 2 := hc_mul_sqrt2.symm
      _ ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) * ‖ratToEuclidean4 v‖ :=
          mul_le_mul_of_nonneg_left hv_norm hc_pos.le
  · rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hv₀_norm, hc_mul_sqrt2]
  · intro w hw hne
    rw [hcinv, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ))]
    have hw_norm : 1 ≤ ‖ratToEuclidean4 w‖ := by
      have h1 := hd4d_ge w hw hne
      have hsq : (1 : ℝ) ^ 2 ≤ ‖ratToEuclidean4 w‖ ^ 2 := by simpa using h1
      nlinarith [norm_nonneg (ratToEuclidean4 w)]
    calc (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * ‖ratToEuclidean4 w‖ :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
  · rw [hcinv, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ)),
      hw₀_norm, mul_one]

end Papers.arxiv_2208_14534
