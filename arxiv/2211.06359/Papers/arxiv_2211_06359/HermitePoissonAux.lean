module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.HermiteBasic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Auxiliary Lemmas for Hermite Poisson Kernel Estimates

This file develops the change-of-variables and auxiliary integral estimates underlying the
two-sided optimal decay bounds for the Hermite Poisson-like kernel `p^σ_t(x, y)`:

* the inverse hyperbolic tangent substitution `u = tanh s`, `s = artanh u` converting the
  improper integral over `(0, ∞)` to `(0, 1)`, and its reflection `r = 1 - u` on `(1 / 2, 1)`,
* two-sided inequalities for `artanh` on `(0, 1 / 2]` and `[1 / 2, 1)`,
* quadratic-form comparison bounds for `‖x - y‖² / (1 - r) + (1 - r) ‖x + y‖² - 2 ‖y‖²`,
* integrability and exact/asymptotic two-sided bounds (`hermiteJ_lower`, `hermiteJ_upper`)
  for the model integral `∫_0^{1/2} r^{α - 1} (log r⁻¹)^{-(1 + σ)} exp(-c Y² r²) dr`.

## Main declarations

* `Papers.«arxiv-2211.06359».hermiteArtanh`, `Papers.«arxiv-2211.06359».hermiteArtanh_def`,
  `Papers.«arxiv-2211.06359».hermiteArtanh_pos`, `Papers.«arxiv-2211.06359».hermiteArtanh_ge_self`,
  `Papers.«arxiv-2211.06359».hermiteArtanh_le_two_mul_of_le_half`,
  `Papers.«arxiv-2211.06359».half_log_inv_le_hermiteArtanh`,
  `Papers.«arxiv-2211.06359».hermiteArtanh_le_log_inv`: inverse hyperbolic tangent helper and
  bounds.
* `Papers.«arxiv-2211.06359».integral_tanh_subst`,
  `Papers.«arxiv-2211.06359».integrableOn_tanh_subst`,
  `Papers.«arxiv-2211.06359».hermitePoisson_one_sub_subst`: change-of-variable formulas on `(0, ∞)`
  and `(1 / 2, 1)`.
* `Papers.«arxiv-2211.06359».hermitePoissonUIntegrand`,
  `Papers.«arxiv-2211.06359».hermitePoissonUIntegrand_def`,
  `Papers.«arxiv-2211.06359».hermitePoisson_s_eq_u`,
  `Papers.«arxiv-2211.06359».measurable_hermitePoissonUIntegrand`: transformed Poisson integrand in
  the
  variable `u = tanh s`.
* `Papers.«arxiv-2211.06359».exp_neg_inv_mul_rpow_integrableOn`,
  `Papers.«arxiv-2211.06359».hermitePoisson_quad_diff_bounds`,
  `Papers.«arxiv-2211.06359».integrableOn_log_inv_rpow`,
  `Papers.«arxiv-2211.06359».integral_Ioi_rpow_mul_exp_neg_mul_sq_le`,
  `Papers.«arxiv-2211.06359».integrableOn_hermiteJ`,
  `Papers.«arxiv-2211.06359».hermiteJ_lower`, `Papers.«arxiv-2211.06359».hermiteJ_upper`:
  integrability and
  model-integral estimates for the two-sided Hermite Poisson kernel proof.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * Auxiliary calculus and integral estimates supporting `\label{L1}` / `\eqref{pk1}`
    (formalized in `Papers/arxiv-2211.06359/HermitePoisson.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-! ### Part 1: Inverse hyperbolic tangent and change-of-variables lemmas -/

section TanhSubst

/-- Inverse hyperbolic tangent `artanh u = (1 / 2) log ((1 + u) / (1 - u))`. -/
def hermiteArtanh (u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))

/-- Defining formula for `hermiteArtanh`. -/
theorem hermiteArtanh_def (u : ℝ) :
    hermiteArtanh u = (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) := by
  rfl

private lemma tanh_deriv_at (s : ℝ) : HasDerivAt Real.tanh ((Real.cosh s)⁻¹ ^ 2) s := by
  have h := (Real.hasDerivAt_sinh s).fun_div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  have hfun : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  have hval : (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2 =
      (Real.cosh s)⁻¹ ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq s
    have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    field_simp; linarith
  rw [hfun, hval] at h
  exact h

private lemma one_sub_tanh_sq (s : ℝ) : 1 - Real.tanh s ^ 2 = (Real.cosh s)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h1 := Real.cosh_sq_sub_sinh_sq s
  field_simp; linarith

private lemma tanh_half_log_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.tanh ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) = u := by
  set a : ℝ := (1 + u) / (1 - u)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp ((1 / 2 : ℝ) * Real.log a) = Real.sqrt a := by
    rw [mul_comm, ← Real.rpow_def_of_pos ha, Real.sqrt_eq_rpow]
  have h2 : Real.exp (-((1 / 2 : ℝ) * Real.log a)) = (Real.sqrt a)⁻¹ := by rw [Real.exp_neg, h1]
  rw [h1, h2]
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hpos : Real.sqrt a ≠ 0 := by positivity
  have h1mu : 1 - u ≠ 0 := by linarith
  field_simp; rw [hsq]; simp only [a]; field_simp; ring

private lemma half_log_div_tanh {s : ℝ} :
    (1 / 2 : ℝ) * Real.log ((1 + Real.tanh s) / (1 - Real.tanh s)) = s := by
  have h1 : (1 + Real.tanh s) / (1 - Real.tanh s) = Real.exp (2 * s) := by
    rw [← inv_div, one_sub_tanh_div_one_add_tanh s, ← Real.exp_neg]; congr 1; ring
  rw [h1, Real.log_exp]; ring

private lemma image_tanh_Ioi : Real.tanh '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨hermiteTanh_pos hs, hermiteTanh_lt_one s⟩
  · rintro ⟨hu0, hu1⟩
    have ha : 1 < (1 + u) / (1 - u) := by rw [one_lt_div (by linarith)]; linarith
    exact ⟨(1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)),
      mul_pos (by norm_num) (Real.log_pos ha), tanh_half_log_div hu0 hu1⟩

/-- `hermiteArtanh u` is strictly positive for `u ∈ (0, 1)`. -/
theorem hermiteArtanh_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < hermiteArtanh u := by
  rw [hermiteArtanh_def]
  have ha : 1 < (1 + u) / (1 - u) := by rw [one_lt_div (by linarith)]; linarith
  exact mul_pos (by norm_num) (Real.log_pos ha)

/-- Lower bound `u ≤ hermiteArtanh u` on `(0, 1)`. -/
theorem hermiteArtanh_ge_self {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : u ≤ hermiteArtanh u := by
  have h := hermiteTanh_lt_self (hermiteArtanh_pos hu0 hu1)
  rw [hermiteArtanh_def, tanh_half_log_div hu0 hu1] at h
  exact h.le

/-- Upper bound `hermiteArtanh u ≤ 2 * u` for `u ∈ (0, 1 / 2]`. -/
theorem hermiteArtanh_le_two_mul_of_le_half {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    hermiteArtanh u ≤ 2 * u := by
  rw [hermiteArtanh_def]
  have hlog := Real.log_le_sub_one_of_pos
    (div_pos (by linarith : 0 < 1 + u) (by linarith : 0 < 1 - u))
  have hsub : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by
    have h1mu : 1 - u ≠ 0 := by linarith
    field_simp; ring
  rw [hsub] at hlog
  have hle : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlog2 : (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) ≤ u / (1 - u) := by
    have : (1 / 2 : ℝ) * (2 * u / (1 - u)) = u / (1 - u) := by ring
    linarith
  exact hlog2.trans hle

/-- Lower bound `(1 / 2) log r⁻¹ ≤ hermiteArtanh (1 - r)` for `r ∈ (0, 1 / 2]`. -/
theorem half_log_inv_le_hermiteArtanh {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log r⁻¹ ≤ hermiteArtanh (1 - r) := by
  rw [hermiteArtanh_def, show 1 + (1 - r) = 2 - r by ring, show 1 - (1 - r) = r by ring]
  have h1 : r⁻¹ ≤ (2 - r) / r := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hr0.le
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h1) (by norm_num)

/-- Upper bound `hermiteArtanh (1 - r) ≤ log r⁻¹` for `r ∈ (0, 1 / 2]`. -/
theorem hermiteArtanh_le_log_inv {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) :
    hermiteArtanh (1 - r) ≤ Real.log r⁻¹ := by
  rw [hermiteArtanh_def, show 1 + (1 - r) = 2 - r by ring, show 1 - (1 - r) = r by ring]
  have h1 : (2 - r) / r ≤ (r⁻¹) ^ 2 := by
    have h2r : 2 ≤ r⁻¹ := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hr0 hr2
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr0.le)
  have hlog := Real.log_le_log (div_pos (by linarith) hr0) h1
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

/-- Change-of-variables formula for `u = tanh s` on `(0, ∞)`. -/
theorem integral_tanh_subst {g : ℝ → ℝ} :
    ∫ s in Set.Ioi (0 : ℝ), (1 - Real.tanh s ^ 2) * g (Real.tanh s) =
      ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt Real.tanh (1 - Real.tanh s ^ 2) (Set.Ioi 0) s := fun s _ ↦ by
    rw [one_sub_tanh_sq]; exact (tanh_deriv_at s).hasDerivWithinAt
  have hinj : Set.InjOn Real.tanh (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ hermiteTanh_strictMono.injective h
  have h_eq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hinj g
  rw [image_tanh_Ioi] at h_eq; rw [h_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hpos : 0 ≤ 1 - Real.tanh s ^ 2 := by rw [one_sub_tanh_sq]; positivity
  rw [smul_eq_mul, abs_of_nonneg hpos]

/-- Integrability equivalence for the substitution `u = tanh s` on `(0, ∞)`. -/
theorem integrableOn_tanh_subst {g : ℝ → ℝ} :
    IntegrableOn (fun s ↦ (1 - Real.tanh s ^ 2) * g (Real.tanh s)) (Set.Ioi 0) volume ↔
      IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := by
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt Real.tanh (1 - Real.tanh s ^ 2) (Set.Ioi 0) s := fun s _ ↦ by
    rw [one_sub_tanh_sq]; exact (tanh_deriv_at s).hasDerivWithinAt
  have hinj : Set.InjOn Real.tanh (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ hermiteTanh_strictMono.injective h
  have h_iff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hinj g
  rw [image_tanh_Ioi] at h_iff
  have hcongr : IntegrableOn (fun s ↦ (1 - Real.tanh s ^ 2) * g (Real.tanh s))
      (Set.Ioi 0) volume ↔
      IntegrableOn (fun x ↦ |1 - Real.tanh x ^ 2| • g (Real.tanh x)) (Set.Ioi 0) volume :=
    integrableOn_congr_fun (fun s _ ↦ by
      have hpos : 0 ≤ 1 - Real.tanh s ^ 2 := by rw [one_sub_tanh_sq]; positivity
      rw [smul_eq_mul, abs_of_nonneg hpos]) measurableSet_Ioi
  exact hcongr.trans h_iff.symm

/-- Transformed Poisson integrand in the variable `u = tanh s ∈ (0, 1)`. -/
def hermitePoissonUIntegrand (d : ℕ) (m σ t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (u : ℝ) : ℝ :=
  Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) *
    ((1 - u) ^ ((m + (d : ℝ)) / 2 - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) *
    Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
    ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * (hermiteArtanh u) ^ (1 + σ))

/-- Defining formula for `hermitePoissonUIntegrand`. -/
theorem hermitePoissonUIntegrand_def (d : ℕ) (m σ t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    hermitePoissonUIntegrand d m σ t x y u =
      Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) *
        ((1 - u) ^ ((m + (d : ℝ)) / 2 - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) *
        Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
        ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * (hermiteArtanh u) ^ (1 + σ)) := by
  rfl

/-- Pointwise change-of-variables identity connecting the Poisson integrand in `s` to
`hermitePoissonUIntegrand` at `u = tanh s`. -/
theorem hermitePoisson_s_eq_u (d : ℕ) (m σ t : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d m s x y / s ^ (1 + σ) =
      (1 - Real.tanh s ^ 2) * hermitePoissonUIntegrand d m σ t x y (Real.tanh s) := by
  have hs0 : 0 < s := hs
  set u := Real.tanh s
  have hu0 : 0 < u := hermiteTanh_pos hs0
  have hu1 : u < 1 := hermiteTanh_lt_one s
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  rw [hermiteHeatKernel_eq_tanh_form hs0 x y, hermitePoissonUIntegrand_def,
    show hermiteArtanh u = s from half_log_div_tanh]
  have h1m : (1 - u) * (1 - u) ^ ((m + (d : ℝ)) / 2 - 1) = (1 - u) ^ ((m + (d : ℝ)) / 2) := by
    calc (1 - u) * (1 - u) ^ ((m + (d : ℝ)) / 2 - 1)
        = (1 - u) ^ (1 : ℝ) * (1 - u) ^ ((m + (d : ℝ)) / 2 - 1) := by simp
      _ = (1 - u) ^ ((m + (d : ℝ)) / 2) := by rw [← Real.rpow_add h1mu]; congr 1; ring
  have h1p : (1 + u) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1) =
      ((1 + u) ^ ((m - (d : ℝ)) / 2))⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h1pu.le]
    calc (1 + u) * (1 + u) ^ (-((m - (d : ℝ)) / 2 + 1))
        = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (-((m - (d : ℝ)) / 2 + 1)) := by simp
      _ = (1 + u) ^ (-((m - (d : ℝ)) / 2)) := by rw [← Real.rpow_add h1pu]; congr 1; ring
      _ = ((1 + u) ^ ((m - (d : ℝ)) / 2))⁻¹ := Real.rpow_neg h1pu.le _
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
  have h4π_ne : (4 * Real.pi * u) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have hs_ne : s ^ (1 + σ) ≠ 0 := by positivity
  have h1p_ne : (1 + u) ^ ((m - (d : ℝ)) / 2) ≠ 0 := by positivity
  have h1p1_ne : (1 + u) ^ ((m - (d : ℝ)) / 2 + 1) ≠ 0 := by positivity
  calc Real.exp (-(t ^ 2 / (4 * s))) *
          ((1 - u) ^ ((m + (d : ℝ)) / 2) / (1 + u) ^ ((m - (d : ℝ)) / 2) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
            (4 * Real.pi * u) ^ ((d : ℝ) / 2)) / s ^ (1 + σ)
      = Real.exp (-(t ^ 2 / (4 * s))) *
          (((1 - u) * (1 - u) ^ ((m + (d : ℝ)) / 2 - 1)) *
            ((1 + u) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1))) *
          Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
          ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * s ^ (1 + σ)) := by rw [h1m, h1p]; ring
    _ = (1 - u) * (1 + u) *
          (Real.exp (-(t ^ 2 / (4 * s))) *
            ((1 - u) ^ ((m + (d : ℝ)) / 2 - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
            ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * s ^ (1 + σ))) := by ring

/-- Measurability of the transformed Poisson integrand `hermitePoissonUIntegrand`. -/
theorem measurable_hermitePoissonUIntegrand (d : ℕ) (m σ t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable (hermitePoissonUIntegrand d m σ t x y) := by
  have hart : Measurable hermiteArtanh := by
    rw [show hermiteArtanh = fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) from
      funext hermiteArtanh_def]
    exact measurable_const.mul (Real.measurable_log.comp
      ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
  rw [show hermitePoissonUIntegrand d m σ t x y = fun u ↦
      Real.exp (-(t ^ 2 / (4 * hermiteArtanh u))) *
        ((1 - u) ^ ((m + (d : ℝ)) / 2 - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) *
        Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2)) /
        ((4 * Real.pi * u) ^ ((d : ℝ) / 2) * (hermiteArtanh u) ^ (1 + σ)) from
    funext (hermitePoissonUIntegrand_def d m σ t x y)]
  have h1 : Measurable (fun u : ℝ ↦ Real.exp (-(t ^ 2 / (4 * hermiteArtanh u)))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.div (measurable_const.mul hart)).neg)
  have h2 : Measurable (fun u : ℝ ↦
      (1 - u) ^ ((m + (d : ℝ)) / 2 - 1) / (1 + u) ^ ((m - (d : ℝ)) / 2 + 1)) :=
    ((measurable_const.sub measurable_id).pow_const _).div
      ((measurable_const.add measurable_id).pow_const _)
  have h3 : Measurable (fun u : ℝ ↦
      Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / u + u * ‖x + y‖ ^ 2))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_const.div measurable_id).add (measurable_id.mul measurable_const)))
  have h4 : Measurable (fun u : ℝ ↦
      (4 * Real.pi * u) ^ ((d : ℝ) / 2) * (hermiteArtanh u) ^ (1 + σ)) :=
    ((measurable_const.mul measurable_id).pow_const _).mul (hart.pow_const _)
  exact ((h1.mul h2).mul h3).div h4

/-- Reflection change of variables `u = 1 - r` between `(1 / 2, 1)` and `(0, 1 / 2)`. -/
theorem hermitePoisson_one_sub_subst {f : ℝ → ℝ} :
    (IntegrableOn f (Set.Ioo (1 / 2) 1) volume ↔
      IntegrableOn (fun r ↦ f (1 - r)) (Set.Ioo 0 (1 / 2)) volume) ∧
    ∫ u in Set.Ioo (1 / 2) 1, f u = ∫ r in Set.Ioo 0 (1 / 2), f (1 - r) := by
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1)
      (Set.Ioo 0 (1 / 2)) r := fun r _ ↦ ((hasDerivAt_id r).const_sub 1).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ 1 - x) (Set.Ioo 0 (1 / 2)) := fun a _ b _ h ↦ by linarith
  have himg : (fun x : ℝ ↦ 1 - x) '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (1 / 2) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hu ↦ ⟨1 - u, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hd hinj f
  have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hd hinj f
  rw [himg] at hiff heq
  simp only [abs_neg, abs_one, one_smul] at hiff heq
  exact ⟨hiff, heq⟩

end TanhSubst

/-! ### Part 2: Elementary integral and quadratic-form estimates -/

section ModelIntegrals

/-- Integrability of `u ↦ exp(-(b / u)) * u ^ p` on `(0, 1 / 2)` for any `b > 0` and `p ∈ ℝ`. -/
theorem exp_neg_inv_mul_rpow_integrableOn {b p : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(b / u)) * u ^ p) (Set.Ioo 0 (1 / 2)) volume := by
  by_cases hp : 0 < -p - 1
  · exact ((integrableOn_Ioi_exp_neg_div_mul_rpow hb hp).mono_set
      Set.Ioo_subset_Ioi_self).congr_fun
      (fun u _ ↦ by rw [show (-(-p - 1) - 1 : ℝ) = p by ring]) measurableSet_Ioo
  · have hq : 0 < max 1 (-p) + 1 := by positivity
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b / u)) * u ^ (-(max 1 (-p) + 1) - 1))
        (Set.Ioo 0 (1 / 2)) volume :=
      (integrableOn_Ioi_exp_neg_div_mul_rpow hb hq).mono_set Set.Ioo_subset_Ioi_self
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-(b / u)) * u ^ p)
        (volume.restrict (Set.Ioo 0 (1 / 2))) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.div measurable_id).neg).mul
        (measurable_id.pow_const p)).aestronglyMeasurable
    refine hdom.mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_))
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith [hu.2])
      (by linarith [le_max_right (1 : ℝ) (-p)] : -(max 1 (-p) + 1) - 1 ≤ p)
    exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Two-sided quadratic-form comparison for the exponent of the Mehler kernel at `u = 1 - r`
(`r ∈ (0, 1 / 2]`). -/
theorem hermitePoisson_quad_diff_bounds {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) :
    r ^ 2 / 8 * ‖y‖ ^ 2 - 8 * ‖x‖ ^ 2 ≤
      (1 / 4 : ℝ) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2) - ‖y‖ ^ 2 / 2 ∧
    (1 / 4 : ℝ) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2) - ‖y‖ ^ 2 / 2 ≤
      r ^ 2 * ‖y‖ ^ 2 + 5 * ‖x‖ ^ 2 := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have hinv_le : (1 - r)⁻¹ ≤ 2 := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith)
  have h_id : (1 / 4 : ℝ) * (‖x - y‖ ^ 2 / (1 - r) + (1 - r) * ‖x + y‖ ^ 2) - ‖y‖ ^ 2 / 2 =
      ((1 - r)⁻¹ + (1 - r)) / 4 * ‖x‖ ^ 2 + ((1 - r) - (1 - r)⁻¹) / 2 * ⟪x, y⟫ +
      r ^ 2 / (4 * (1 - r)) * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]; field_simp; ring
  rw [h_id]
  have hT1_lo : 0 ≤ ((1 - r)⁻¹ + (1 - r)) / 4 * ‖x‖ ^ 2 := by positivity
  have hT1_hi : ((1 - r)⁻¹ + (1 - r)) / 4 * ‖x‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hT2_abs : |((1 - r) - (1 - r)⁻¹) / 2 * ⟪x, y⟫| ≤ 2 * r * ‖x‖ * ‖y‖ := by
    have hcoeff : |(1 - r) - (1 - r)⁻¹| = r * (2 - r) / (1 - r) := by
      have hneg : (1 - r) - (1 - r)⁻¹ = -(r * (2 - r) / (1 - r)) := by field_simp; ring
      rw [hneg, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hr0.le (by linarith)) h1mr_pos.le)]
    have hcle : r * (2 - r) / (1 - r) ≤ 4 * r := by rw [div_le_iff₀ h1mr_pos]; nlinarith
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hcoeff]
    calc r * (2 - r) / (1 - r) / 2 * |⟪x, y⟫|
        ≤ (4 * r) / 2 * (‖x‖ * ‖y‖) := by gcongr; exact abs_real_inner_le_norm x y
      _ = 2 * r * ‖x‖ * ‖y‖ := by ring
  have hcs1 : 2 * r * ‖x‖ * ‖y‖ ≤ r ^ 2 / 8 * ‖y‖ ^ 2 + 8 * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (r * ‖y‖ - 8 * ‖x‖) ^ 2 / 8 := by positivity
    nlinarith [show (r * ‖y‖ - 8 * ‖x‖) ^ 2 / 8 =
        r ^ 2 / 8 * ‖y‖ ^ 2 - 2 * r * ‖x‖ * ‖y‖ + 8 * ‖x‖ ^ 2 by ring]
  have hcs2 : 2 * r * ‖x‖ * ‖y‖ ≤ r ^ 2 / 2 * ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (r * ‖y‖ - 2 * ‖x‖) ^ 2 / 2 := by positivity
    nlinarith [show (r * ‖y‖ - 2 * ‖x‖) ^ 2 / 2 =
        r ^ 2 / 2 * ‖y‖ ^ 2 - 2 * r * ‖x‖ * ‖y‖ + 2 * ‖x‖ ^ 2 by ring]
  have hT3_lo : r ^ 2 / 4 * ‖y‖ ^ 2 ≤ r ^ 2 / (4 * (1 - r)) * ‖y‖ ^ 2 := by
    have : r ^ 2 / 4 ≤ r ^ 2 / (4 * (1 - r)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hT3_hi : r ^ 2 / (4 * (1 - r)) * ‖y‖ ^ 2 ≤ r ^ 2 / 2 * ‖y‖ ^ 2 := by
    have : r ^ 2 / (4 * (1 - r)) ≤ r ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg r]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have h2lo := (abs_le.mp hT2_abs).1
  have h2hi := (abs_le.mp hT2_abs).2
  constructor <;> linarith

private lemma hasDerivWithinAt_log_inv (s : Set ℝ) :
    ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ Real.log x⁻¹) (-r⁻¹) s r := by
  intro r hr
  have hr0 : (0 : ℝ) < r := hr
  have h := (Real.hasDerivAt_log (inv_ne_zero hr0.ne')).comp r (hasDerivAt_inv hr0.ne')
  have hval : (r⁻¹)⁻¹ * -((r ^ 2)⁻¹) = -r⁻¹ := by field_simp
  rw [hval] at h; exact h.hasDerivWithinAt

private lemma strictAntiOn_log_inv : StrictAntiOn (fun x : ℝ ↦ Real.log x⁻¹) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ Real.log_lt_log (inv_pos.mpr hy) ((inv_lt_inv₀ hy hx).mpr hxy)

private lemma image_log_inv_Ioo {b : ℝ} (hb0 : 0 < b) :
    (fun x : ℝ ↦ Real.log x⁻¹) '' Set.Ioo 0 b = Set.Ioi (Real.log b⁻¹) := by
  ext v; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨r, ⟨hr0, hrb⟩, rfl⟩
    exact Real.log_lt_log (inv_pos.mpr hb0) ((inv_lt_inv₀ hb0 hr0).mpr hrb)
  · intro hv
    refine ⟨Real.exp (-v), ⟨Real.exp_pos _, ?_⟩, by simp⟩
    rw [Real.log_lt_iff_lt_exp (inv_pos.mpr hb0)] at hv
    rw [Real.exp_neg, ← inv_inv b]; exact inv_strictAnti₀ (inv_pos.mpr hb0) hv

/-- Exact evaluation and integrability of `∫_0^b r⁻¹ (log r⁻¹)^{-(1 + σ)} dr = (log b⁻¹)^{-σ} / σ`
for `0 < b < 1` and `σ > 0`. -/
theorem integrableOn_log_inv_rpow {b σ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ))) (Set.Ioo 0 b) volume ∧
    ∫ r in Set.Ioo 0 b, r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)) = (Real.log b⁻¹) ^ (-σ) / σ := by
  have hlb : 0 < Real.log b⁻¹ := Real.log_pos ((one_lt_inv₀ hb0).mpr hb1)
  have hint_v : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 + σ))) (Set.Ioi (Real.log b⁻¹)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hlb
  have hind := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun r hr ↦ hasDerivWithinAt_log_inv (Set.Ioo 0 b) r hr.1)
    (strictAntiOn_log_inv.injOn.mono Set.Ioo_subset_Ioi_self)
    (fun v : ℝ ↦ v ^ (-(1 + σ)))).mp (by rw [image_log_inv_Ioo hb0]; exact hint_v)
  have hint_r : IntegrableOn (fun r : ℝ ↦ r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)))
      (Set.Ioo 0 b) volume :=
    hind.congr_fun (fun r hr ↦ by
      change |-r⁻¹| • (Real.log r⁻¹) ^ (-(1 + σ)) = r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ))
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hr.1)]) measurableSet_Ioo
  refine ⟨hint_r, ?_⟩
  have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo (fun r hr ↦ hasDerivWithinAt_log_inv (Set.Ioo 0 b) r hr.1)
    (strictAntiOn_log_inv.injOn.mono Set.Ioo_subset_Ioi_self)
    (fun v : ℝ ↦ v ^ (-(1 + σ)))
  rw [image_log_inv_Ioo hb0] at heq
  have hset_eq : ∫ r in Set.Ioo 0 b, r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)) =
      ∫ v in Set.Ioi (Real.log b⁻¹), v ^ (-(1 + σ)) := by
    rw [heq]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hsm : |-r⁻¹| • (Real.log r⁻¹) ^ (-(1 + σ)) = r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)) := by
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hr.1)]
    exact hsm.symm
  rw [hset_eq, integral_Ioi_rpow_of_lt (by linarith : -(1 + σ) < -1) hlb,
    show -(1 + σ) + 1 = -σ by ring]
  ring

/-- Gamma-integral upper bound for `∫_0^{1/2} r^{α - 1} exp(-A r²) dr` when `α > 0` and `A > 0`. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_sq_le {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * Real.exp (-A * r ^ 2)) (Set.Ioo 0 (1 / 2)) volume ∧
    ∫ r in Set.Ioo 0 (1 / 2), r ^ (α - 1) * Real.exp (-A * r ^ 2) ≤
      (1 / 2 : ℝ) * A ^ (-(α / 2)) * Real.Gamma (α / 2) := by
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ A * x ^ 2) (2 * A * r)
      (Set.Ioi 0) r := fun r _ ↦ by
    have h := (hasDerivAt_pow 2 r).const_mul A
    have hval : A * ((2 : ℕ) * r ^ (2 - 1)) = 2 * A * r := by push_cast; ring
    rw [hval] at h; exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ A * x ^ 2) (Set.Ioi 0) := fun x hx y hy h ↦ by
    have hsq : x ^ 2 = y ^ 2 := by nlinarith
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    nlinarith [sq_nonneg (x - y)]
  have himg : (fun x : ℝ ↦ A * x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ by positivity,
      fun hw ↦ ⟨Real.sqrt (w / A), Real.sqrt_pos.mpr (by positivity),
        by rw [Real.sq_sqrt (by positivity)]; field_simp⟩⟩
  have hgam_int : IntegrableOn
      (fun w : ℝ ↦ ((1 / 2 : ℝ) * A ^ (-(α / 2))) * (Real.exp (-w) * w ^ (α / 2 - 1)))
      (Set.Ioi 0) volume :=
    (Real.GammaIntegral_convergent (by positivity : 0 < α / 2)).const_mul _
  have hcongr_fun : ∀ r ∈ Set.Ioi (0 : ℝ),
      |2 * A * r| • (((1 / 2 : ℝ) * A ^ (-(α / 2))) *
        (Real.exp (-(A * r ^ 2)) * (A * r ^ 2) ^ (α / 2 - 1))) =
        r ^ (α - 1) * Real.exp (-A * r ^ 2) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hr2_rpow : (r ^ 2) ^ (α / 2 - 1) = r ^ (2 * (α / 2 - 1)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; norm_num
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * A * r),
      Real.mul_rpow hA.le (sq_nonneg r), hr2_rpow]
    have ha_eq : A * A ^ (-(α / 2)) * A ^ (α / 2 - 1) = 1 := by
      calc A * A ^ (-(α / 2)) * A ^ (α / 2 - 1)
          = A ^ (1 : ℝ) * A ^ (-(α / 2)) * A ^ (α / 2 - 1) := by simp
        _ = A ^ (1 + -(α / 2) + (α / 2 - 1)) := by rw [← Real.rpow_add hA, ← Real.rpow_add hA]
        _ = 1 := by simp [show (1 : ℝ) + -(α / 2) + (α / 2 - 1) = 0 by ring]
    have hr_eq : r * r ^ ((2 : ℝ) * (α / 2 - 1)) = r ^ (α - 1) := by
      have hr1 : (r : ℝ) = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      calc r * r ^ ((2 : ℝ) * (α / 2 - 1))
          = r ^ (1 : ℝ) * r ^ ((2 : ℝ) * (α / 2 - 1)) := by rw [← hr1]
        _ = r ^ (1 + 2 * (α / 2 - 1)) := by rw [← Real.rpow_add hr0]
        _ = r ^ (α - 1) := by congr 1; ring
    have hexp_eq : Real.exp (-(A * r ^ 2)) = Real.exp (-A * r ^ 2) := by congr 1; ring
    calc 2 * A * r * ((1 / 2 : ℝ) * A ^ (-(α / 2)) *
            (Real.exp (-(A * r ^ 2)) * (A ^ (α / 2 - 1) * r ^ ((2 : ℝ) * (α / 2 - 1)))))
        = (A * A ^ (-(α / 2)) * A ^ (α / 2 - 1)) * (r * r ^ ((2 : ℝ) * (α / 2 - 1))) *
            Real.exp (-(A * r ^ 2)) := by ring
      _ = r ^ (α - 1) * Real.exp (-A * r ^ 2) := by rw [ha_eq, hr_eq, hexp_eq, one_mul]
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * Real.exp (-A * r ^ 2))
      (Set.Ioi 0) volume := by
    rw [← himg] at hgam_int
    exact ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd hinj _).mp hgam_int).congr_fun hcongr_fun measurableSet_Ioi
  refine ⟨hint_Ioi.mono_set Set.Ioo_subset_Ioi_self, ?_⟩
  have hle : ∫ r in Set.Ioo 0 (1 / 2), r ^ (α - 1) * Real.exp (-A * r ^ 2) ≤
      ∫ r in Set.Ioi 0, r ^ (α - 1) * Real.exp (-A * r ^ 2) := by
    refine setIntegral_mono_set hint_Ioi ?_ Set.Ioo_subset_Ioi_self.eventuallySubset
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) (Real.exp_pos _).le
  have himg_eq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hinj
    (fun w : ℝ ↦ ((1 / 2 : ℝ) * A ^ (-(α / 2))) * (Real.exp (-w) * w ^ (α / 2 - 1)))
  rw [himg, integral_const_mul, ← Real.Gamma_eq_integral (by positivity : 0 < α / 2)] at himg_eq
  have heq : ∫ r in Set.Ioi 0, r ^ (α - 1) * Real.exp (-A * r ^ 2) =
      (1 / 2 : ℝ) * A ^ (-(α / 2)) * Real.Gamma (α / 2) := by
    rw [himg_eq]; exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ (hcongr_fun r hr).symm
  exact hle.trans_eq heq

private lemma log_exp_add_le_two_mul_log {Y : ℝ} (hY : 4 ≤ Y) :
    Real.log (Real.exp 1 + Y) ≤ 2 * Real.log Y := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc Real.log (Real.exp 1 + Y) ≤ Real.log (Y ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log Y := by rw [Real.log_pow, Nat.cast_ofNat]

private lemma log_two_mul_le_two_mul_log_exp_add {Y : ℝ} (hY : 4 ≤ Y) :
    Real.log (2 * Y) ≤ 2 * Real.log (Real.exp 1 + Y) := by
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc Real.log (2 * Y) ≤ Real.log ((Real.exp 1 + Y) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (Real.exp 1 + Y) := by rw [Real.log_pow, Nat.cast_ofNat]

/-- Integrability of the model integrand
`r ↦ r^{α - 1} (log r⁻¹)^{-(1 + σ)} exp(-A r²)` on `(0, 1 / 2)`. -/
theorem integrableOn_hermiteJ {α σ A : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (hA : 0 ≤ A) :
    IntegrableOn
      (fun r : ℝ ↦ r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-A * r ^ 2))
      (Set.Ioo 0 (1 / 2)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-A * r ^ 2))
      (volume.restrict (Set.Ioo 0 (1 / 2))) :=
    (((measurable_id.pow_const _).mul ((Real.measurable_log.comp measurable_inv).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hdom := (integrableOn_log_inv_rpow (b := 1 / 2) (by norm_num) (by norm_num) hσ).1
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun r hr ↦ ?_))
    have hr0 : 0 < r := hr.1
    have hlog : 0 < Real.log r⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2])
    have hexp1 : Real.exp (-A * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg hlog.le _)) (Real.exp_pos _).le), zero_sub, Real.rpow_neg_one]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hr0.le)
      (Real.rpow_nonneg hlog.le _)) hexp1
  · have hdom : IntegrableOn
        (fun r : ℝ ↦ (Real.log 2) ^ (-(1 + σ)) * r ^ (α - 1)) (Set.Ioo 0 (1 / 2)) volume :=
      (integrableOn_rpow_Ioo_of_neg_one_lt (by linarith)).const_mul _
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun r hr ↦ ?_))
    have hr0 : 0 < r := hr.1
    have hlog2 : Real.log 2 ≤ Real.log r⁻¹ := by
      refine Real.log_le_log (by norm_num) ?_
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hr0 hr.2.le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_log : (Real.log r⁻¹) ^ (-(1 + σ)) ≤ (Real.log 2) ^ (-(1 + σ)) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2 (by linarith)
    have hexp1 : Real.exp (-A * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (lt_of_lt_of_le hlog2_pos hlog2).le _)) (Real.exp_pos _).le)]
    calc r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-A * r ^ 2)
        ≤ r ^ (α - 1) * (Real.log 2) ^ (-(1 + σ)) * 1 := by gcongr
      _ = (Real.log 2) ^ (-(1 + σ)) * r ^ (α - 1) := by ring

end ModelIntegrals

/-! ### Part 3: Two-sided asymptotic bounds for the model integral -/

section ModelBounds

private lemma hermiteJ_lower_zero {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      C / (Real.log (Real.exp 1 + Y)) ^ σ ≤
        ∫ r in Set.Ioo 0 (1 / 2),
          r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
  set C : ℝ := Real.exp (-c) * (2 : ℝ) ^ (-σ) / σ
  refine ⟨C, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have h1Y_lt : (1 / Y : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hY_pos (by norm_num)]; linarith
  have hint_full := integrableOn_hermiteJ (le_refl 0) hσ (by positivity : 0 ≤ c * Y ^ 2)
  have hsub : ∫ r in Set.Ioo 0 (1 / Y),
        r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
      ∫ r in Set.Ioo 0 (1 / 2),
        r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
    refine setIntegral_mono_set hint_full ?_ (Set.Ioo_subset_Ioo_right h1Y_lt.le).eventuallySubset
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hlog : 0 < Real.log r⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2])
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hlog.le _))
      (Real.exp_pos _).le
  have h1Y_lb : Real.exp (-c) * ((Real.log Y) ^ (-σ) / σ) ≤
      ∫ r in Set.Ioo 0 (1 / Y),
        r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
    have hexp_int := integrableOn_log_inv_rpow (b := 1 / Y) (by positivity)
      (by linarith [h1Y_lt]) hσ
    rw [← show (Real.log (1 / Y)⁻¹) ^ (-σ) / σ = (Real.log Y) ^ (-σ) / σ by rw [one_div, inv_inv],
      ← hexp_int.2, ← integral_const_mul]
    refine setIntegral_mono_on (hexp_int.1.const_mul _)
      (hint_full.mono_set (Set.Ioo_subset_Ioo_right h1Y_lt.le)) measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hlog : 0 < Real.log r⁻¹ :=
      Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2, h1Y_lt])
    have hexp_le : Real.exp (-c) ≤ Real.exp (-(c * Y ^ 2) * r ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hr2 : r ^ 2 ≤ (1 / Y) ^ 2 := pow_le_pow_left₀ hr0.le hr.2.le 2
      have hcY : c * Y ^ 2 * r ^ 2 ≤ c * Y ^ 2 * (1 / Y) ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h1 : c * Y ^ 2 * (1 / Y) ^ 2 = c := by field_simp
      linarith
    rw [show r ^ ((0 : ℝ) - 1) = r⁻¹ by rw [zero_sub, Real.rpow_neg_one], mul_comm (Real.exp (-c))]
    have hnn : 0 ≤ r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)) :=
      mul_nonneg (inv_nonneg.mpr hr0.le) (Real.rpow_nonneg hlog.le _)
    exact mul_le_mul_of_nonneg_left hexp_le hnn
  have hlog_cmp : (2 : ℝ) ^ (-σ) / (Real.log (Real.exp 1 + Y)) ^ σ ≤ (Real.log Y) ^ (-σ) := by
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlogE : 0 < Real.log (Real.exp 1 + Y) :=
      Real.log_pos (by linarith [Real.one_le_exp zero_le_one])
    have hle : Real.log Y ≤ Real.log (Real.exp 1 + Y) :=
      Real.log_le_log hY_pos (by linarith [Real.exp_pos 1])
    have hpow : (Real.log (Real.exp 1 + Y)) ^ (-σ) ≤ (Real.log Y) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hlogY hle (by linarith)
    have h2le : (2 : ℝ) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    rw [div_eq_mul_inv, ← Real.rpow_neg hlogE.le]
    calc (2 : ℝ) ^ (-σ) * (Real.log (Real.exp 1 + Y)) ^ (-σ)
        ≤ 1 * (Real.log (Real.exp 1 + Y)) ^ (-σ) := by gcongr
      _ = (Real.log (Real.exp 1 + Y)) ^ (-σ) := one_mul _
      _ ≤ (Real.log Y) ^ (-σ) := hpow
  calc C / (Real.log (Real.exp 1 + Y)) ^ σ
      = Real.exp (-c) * ((2 : ℝ) ^ (-σ) / (Real.log (Real.exp 1 + Y)) ^ σ) / σ := by
        simp only [C]; ring
    _ ≤ Real.exp (-c) * ((Real.log Y) ^ (-σ) / σ) := by
        rw [mul_div_assoc]; gcongr
    _ ≤ ∫ r in Set.Ioo 0 (1 / Y), r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
          Real.exp (-(c * Y ^ 2) * r ^ 2) := h1Y_lb
    _ ≤ ∫ r in Set.Ioo 0 (1 / 2), r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) *
          Real.exp (-(c * Y ^ 2) * r ^ 2) := hsub

private lemma hermiteJ_lower_pos {α σ c : ℝ} (hα_pos : 0 < α) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) ≤
        ∫ r in Set.Ioo 0 (1 / 2),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
  set C0 : ℝ := min ((2 : ℝ) ^ (1 - α)) 1 * (2 : ℝ) ^ (-(1 + σ)) * Real.exp (-c) / 2
  set C : ℝ := C0 * (2 : ℝ) ^ (-α)
  refine ⟨C, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have ha_pos : (0 : ℝ) < 1 / (2 * Y) := by positivity
  have hab : (1 / (2 * Y) : ℝ) < 1 / Y := by
    rw [div_lt_div_iff₀ (by positivity) hY_pos]; linarith
  have hb_lt : (1 / Y : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hY_pos (by norm_num)]; linarith
  have hint_full := integrableOn_hermiteJ hα_pos.le hσ (by positivity : 0 ≤ c * Y ^ 2)
  have hsub : ∫ r in Set.Ioo (1 / (2 * Y)) (1 / Y),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
      ∫ r in Set.Ioo 0 (1 / 2),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
    refine setIntegral_mono_set hint_full ?_
      (Set.Ioo_subset_Ioo (by positivity) hb_lt.le).eventuallySubset
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hlog : 0 < Real.log r⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2])
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hlog.le _))
      (Real.exp_pos _).le
  have hlogE : 0 < Real.log (Real.exp 1 + Y) :=
    Real.log_pos (by linarith [Real.one_le_exp zero_le_one])
  have hpt_lb : ∀ r ∈ Set.Ioo (1 / (2 * Y)) (1 / Y),
      min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) *
        ((2 : ℝ) ^ (-(1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ))) * Real.exp (-c) ≤
      r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
    intro r hr
    have hr0 : 0 < r := lt_trans ha_pos hr.1
    have hr_pow : min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) ≤ r ^ (α - 1) := by
      by_cases hα1 : α ≤ 1
      · have hle : (1 / Y) ^ (α - 1) ≤ r ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hr0 hr.2.le (by linarith)
        have h1Y_eq : (1 / Y) ^ (α - 1) = Y ^ (1 - α) := by
          rw [one_div, Real.inv_rpow hY_pos.le, ← Real.rpow_neg hY_pos.le]; congr 1; ring
        rw [h1Y_eq] at hle
        calc min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) ≤ 1 * Y ^ (1 - α) := by
              gcongr; exact min_le_right _ _
          _ = Y ^ (1 - α) := one_mul _
          _ ≤ r ^ (α - 1) := hle
      · push Not at hα1
        have hle : (1 / (2 * Y)) ^ (α - 1) ≤ r ^ (α - 1) :=
          Real.rpow_le_rpow (by positivity) hr.1.le (by linarith)
        have h2Y_eq : (1 / (2 * Y)) ^ (α - 1) = (2 : ℝ) ^ (1 - α) * Y ^ (1 - α) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            Real.mul_rpow (by norm_num) hY_pos.le]; congr 1 <;> ring_nf
        rw [h2Y_eq] at hle
        calc min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) * Y ^ (1 - α) := by
              gcongr; exact min_le_left _ _
          _ ≤ r ^ (α - 1) := hle
    have hlog_inv_le : Real.log r⁻¹ ≤ Real.log (2 * Y) := by
      refine Real.log_le_log (inv_pos.mpr hr0) ?_
      rw [show 2 * Y = (1 / (2 * Y))⁻¹ by field_simp]
      exact inv_anti₀ ha_pos hr.1.le
    have hlog_lb : (2 : ℝ) ^ (-(1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ)) ≤
        (Real.log r⁻¹) ^ (-(1 + σ)) := by
      have h1 : Real.log r⁻¹ ≤ 2 * Real.log (Real.exp 1 + Y) :=
        hlog_inv_le.trans (log_two_mul_le_two_mul_log_exp_add hY)
      have hrpow := Real.rpow_le_rpow_of_nonpos (Real.log_pos (by
        rw [one_lt_inv₀ hr0]; linarith [hr.2, hb_lt])) h1 (by linarith : -(1 + σ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) hlogE.le] at hrpow
      exact hrpow
    have hexp_lb : Real.exp (-c) ≤ Real.exp (-(c * Y ^ 2) * r ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hr2 : r ^ 2 ≤ (1 / Y) ^ 2 := pow_le_pow_left₀ hr0.le hr.2.le 2
      have hcY : c * Y ^ 2 * r ^ 2 ≤ c * Y ^ 2 * (1 / Y) ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h1 : c * Y ^ 2 * (1 / Y) ^ 2 = c := by field_simp
      linarith
    have hlogr_pos : 0 < Real.log r⁻¹ :=
      Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2, hb_lt])
    have hnn_r : 0 ≤ r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hlogr_pos.le _)
    gcongr
  have hconst_int : ∫ _ in Set.Ioo (1 / (2 * Y)) (1 / Y),
        (min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) *
          ((2 : ℝ) ^ (-(1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ))) * Real.exp (-c)) =
      C0 / (Y ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    have hlen : 1 / Y - 1 / (2 * Y) = 1 / (2 * Y) := by field_simp; ring
    rw [hlen, Real.rpow_neg hlogE.le]
    have hY_eq : Y ^ (1 - α) * (1 / (2 * Y)) = (1 / 2 : ℝ) * (Y ^ α)⁻¹ := by
      rw [one_div, mul_inv, show Y⁻¹ = Y ^ (-1 : ℝ) from (Real.rpow_neg_one Y).symm]
      calc Y ^ (1 - α) * ((2 : ℝ)⁻¹ * Y ^ (-1 : ℝ))
          = (1 / 2 : ℝ) * (Y ^ (1 - α) * Y ^ (-1 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * Y ^ (-α) := by rw [← Real.rpow_add hY_pos]; congr 2; ring
        _ = (1 / 2 : ℝ) * (Y ^ α)⁻¹ := by rw [Real.rpow_neg hY_pos.le]
    calc (1 / (2 * Y)) * (min ((2 : ℝ) ^ (1 - α)) 1 * Y ^ (1 - α) *
            ((2 : ℝ) ^ (-(1 + σ)) * ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹) * Real.exp (-c))
        = (min ((2 : ℝ) ^ (1 - α)) 1 * (2 : ℝ) ^ (-(1 + σ)) * Real.exp (-c)) *
            (Y ^ (1 - α) * (1 / (2 * Y))) * ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹ := by ring
      _ = C0 / (Y ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
          rw [hY_eq]; simp only [C0]; ring
  have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (hint_full.mono_set (Set.Ioo_subset_Ioo (by positivity) hb_lt.le)) measurableSet_Ioo hpt_lb
  rw [hconst_int] at hconst_le
  have hinv_Y : (2 : ℝ) ^ (-α) * ((1 + Y) ^ α)⁻¹ ≤ (Y ^ α)⁻¹ := by
    have hle_y : Y ^ α ≤ (2 : ℝ) ^ α * (1 + Y) ^ α := by
      have h1 : Y ^ α ≤ (1 + Y) ^ α := Real.rpow_le_rpow hY_pos.le (by linarith) hα_pos.le
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα_pos.le
      calc Y ^ α = 1 * Y ^ α := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ α * (1 + Y) ^ α := by gcongr
    rw [Real.rpow_neg (by norm_num), ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hY_pos α) hle_y
  have hcmp : C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) ≤
      C0 / (Y ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    calc C * (((1 + Y) ^ α)⁻¹ * ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹)
        = C0 * ((2 : ℝ) ^ (-α) * ((1 + Y) ^ α)⁻¹) *
            ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹ := by simp only [C]; ring
      _ ≤ C0 * (Y ^ α)⁻¹ * ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹ := by gcongr
      _ = C0 * ((Y ^ α)⁻¹ * ((Real.log (Real.exp 1 + Y)) ^ (1 + σ))⁻¹) := by ring
  exact hcmp.trans (hconst_le.trans hsub)

/-- Lower asymptotic bound for the model integral
`∫_0^{1/2} r^{α - 1} (log r⁻¹)^{-(1 + σ)} exp(-c Y² r²) dr` for `Y ≥ 4`. -/
theorem hermiteJ_lower {α σ c : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      (if α = 0 then C / (Real.log (Real.exp 1 + Y)) ^ σ
       else C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ))) ≤
        ∫ r in Set.Ioo 0 (1 / 2),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · obtain ⟨C, hC, h⟩ := hermiteJ_lower_zero hσ hc
    exact ⟨C, hC, fun Y hY ↦ by simpa using h Y hY⟩
  · obtain ⟨C, hC, h⟩ := hermiteJ_lower_pos hα_pos hσ hc
    exact ⟨C, hC, fun Y hY ↦ by simpa [ite_eq_right_iff, hα_pos.ne'] using h Y hY⟩

private lemma hermiteJ_tail_poly {α σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    ∀ Y : ℝ, 4 ≤ Y →
      (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) *
          ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) ≤
        (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) *
          ((2 : ℝ) ^ Nat.ceil (α + σ + 4) * ((Nat.ceil (α + σ + 4)).factorial : ℝ) /
            c ^ Nat.ceil (α + σ + 4)) := by
  set N : ℕ := Nat.ceil (α + σ + 4)
  have hN : α + σ + 3 ≤ (N : ℝ) := by linarith [Nat.le_ceil (α + σ + 4)]
  intro Y hY
  have h1Y : 1 ≤ 1 + Y := by linarith
  have hlog_le : Real.log (Real.exp 1 + Y) ≤ 1 + Y := log_exp_add_le_one_add (by linarith)
  have hpow_le : (1 + Y) * ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) ≤
      (1 + Y) ^ (N : ℝ) := by
    have h1 : (Real.log (Real.exp 1 + Y)) ^ (1 + σ) ≤ (1 + Y) ^ (1 + σ) :=
      Real.rpow_le_rpow (Real.log_pos (by linarith [Real.one_le_exp zero_le_one])).le hlog_le
        (by positivity)
    have h2 : (1 + Y) * ((1 + Y) ^ α * (1 + Y) ^ (1 + σ)) = (1 + Y) ^ (1 + α + (1 + σ)) := by
      have h1Y1 : (1 + Y : ℝ) = (1 + Y) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (1 + Y) * ((1 + Y) ^ α * (1 + Y) ^ (1 + σ))
          = (1 + Y) ^ (1 : ℝ) * ((1 + Y) ^ α * (1 + Y) ^ (1 + σ)) := by rw [← h1Y1]
        _ = (1 + Y) ^ (1 : ℝ) * (1 + Y) ^ (α + (1 + σ)) := by
            rw [← Real.rpow_add (by linarith)]
        _ = (1 + Y) ^ (1 + α + (1 + σ)) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
    calc (1 + Y) * ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ))
        ≤ (1 + Y) * ((1 + Y) ^ α * (1 + Y) ^ (1 + σ)) := by gcongr
      _ = (1 + Y) ^ (1 + α + (1 + σ)) := h2
      _ ≤ (1 + Y) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1Y (by linarith)
  have hY_pow : (1 + Y) ^ (N : ℝ) * Real.exp (-c * Y) ≤
      (2 : ℝ) ^ N * (N.factorial : ℝ) / c ^ N := by
    have h1 : (1 + Y) ^ (N : ℝ) = (1 + Y) ^ N := Real.rpow_natCast _ N
    have h2 : (1 + Y) ^ N ≤ (2 * Y) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have hsum := Real.pow_div_factorial_le_exp (c * Y) (by positivity) N
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N)), mul_pow] at hsum
    have hexp_pos : 0 < Real.exp (c * Y) := Real.exp_pos _
    have hcN : 0 < c ^ N := by positivity
    calc (1 + Y) ^ (N : ℝ) * Real.exp (-c * Y)
        ≤ (2 : ℝ) ^ N * Y ^ N * (Real.exp (c * Y))⁻¹ := by
          rw [h1, show Real.exp (-c * Y) = (Real.exp (c * Y))⁻¹ by rw [← Real.exp_neg, neg_mul]]
          gcongr; rwa [mul_pow] at h2
      _ = (2 : ℝ) ^ N * ((c ^ N * Y ^ N) / (c ^ N * Real.exp (c * Y))) := by field_simp
      _ ≤ (2 : ℝ) ^ N * ((Real.exp (c * Y) * (N.factorial : ℝ)) / (c ^ N * Real.exp (c * Y))) := by
          gcongr
      _ = (2 : ℝ) ^ N * (N.factorial : ℝ) / c ^ N := by field_simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) *
          ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ))
      = (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) *
          ((1 + Y) * ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) *
            Real.exp (-c * Y)) := by ring
    _ ≤ (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * ((1 + Y) ^ (N : ℝ) * Real.exp (-c * Y)) := by
          gcongr
    _ ≤ (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * ((2 : ℝ) ^ N * (N.factorial : ℝ) / c ^ N) := by
          gcongr

private lemma inv_sqrt_le_half_of_four_le {Y : ℝ} (hY : 4 ≤ Y) :
    (1 / Real.sqrt Y : ℝ) ≤ 1 / 2 := by
  have hsqY_ge2 : 2 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by norm_num) hsqY_ge2

private lemma hermiteJ_split {α σ c Y : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (hc : 0 < c)
    (hY : 4 ≤ Y) :
    ∫ r in Set.Ioo 0 (1 / 2),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) =
      (∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2)) +
      (∫ r in Set.Ico (1 / Real.sqrt Y) (1 / 2),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2)) := by
  have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hr0_le := inv_sqrt_le_half_of_four_le hY
  have hint := integrableOn_hermiteJ hα hσ (by positivity : 0 ≤ c * Y ^ 2)
  have hunion : Set.Ioo (0 : ℝ) (1 / 2) =
      Set.Ioo 0 (1 / Real.sqrt Y) ∪ Set.Ico (1 / Real.sqrt Y) (1 / 2) := by
    ext r; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hr; by_cases h : r < 1 / Real.sqrt Y <;> [left; right] <;> constructor <;> linarith
    · rintro (hr | hr) <;> constructor <;>
        linarith [hr.1, hr.2, show (0 : ℝ) < 1 / Real.sqrt Y by positivity]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / Real.sqrt Y)) (Set.Ico (1 / Real.sqrt Y) (1 / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hico_sub : Set.Ico (1 / Real.sqrt Y) (1 / 2) ⊆ Set.Ioo (0 : ℝ) (1 / 2) :=
    Set.Ico_subset_Ioo_left (by positivity)
  rw [hunion, setIntegral_union hdisj measurableSet_Ico
    (hint.mono_set (Set.Ioo_subset_Ioo_right hr0_le)) (hint.mono_set hico_sub)]

private lemma hermiteJ_tail_bound {α σ c Y : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (hc : 0 < c)
    (hY : 4 ≤ Y) :
    ∫ r in Set.Ico (1 / Real.sqrt Y) (1 / 2),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
      (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) := by
  have hY_pos : 0 < Y := by linarith
  have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  have hr0_le := inv_sqrt_le_half_of_four_le hY
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hico_sub : Set.Ico (1 / Real.sqrt Y) (1 / 2) ⊆ Set.Ioo (0 : ℝ) (1 / 2) :=
    Set.Ico_subset_Ioo_left (by positivity)
  have hint := (integrableOn_hermiteJ hα hσ (by positivity : 0 ≤ c * Y ^ 2)).mono_set hico_sub
  have hpt_le : ∀ r ∈ Set.Ico (1 / Real.sqrt Y) (1 / 2),
      r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have hlog2 : Real.log 2 ≤ Real.log r⁻¹ := by
      refine Real.log_le_log (by norm_num) ?_
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hr0 hr.2.le
    have hlog_le : (Real.log r⁻¹) ^ (-(1 + σ)) ≤ (Real.log 2) ^ (-(1 + σ)) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2 (by linarith)
    have hr_pow : r ^ (α - 1) ≤ 1 + Y := by
      by_cases hα1 : 1 ≤ α
      · have h1 : r ^ (α - 1) ≤ 1 := Real.rpow_le_one hr0.le (by linarith [hr.2]) (by linarith)
        linarith
      · push Not at hα1
        have h1 : r ^ (α - 1) ≤ (1 / Real.sqrt Y) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hr.1 (by linarith)
        have h2 : (1 / Real.sqrt Y) ^ (α - 1) = (Real.sqrt Y) ^ (1 - α) := by
          rw [one_div, Real.inv_rpow hsqY_pos.le, ← Real.rpow_neg hsqY_pos.le]; congr 1; ring
        have hsqY_ge1 : 1 ≤ Real.sqrt Y := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have h3 : (Real.sqrt Y) ^ (1 - α) ≤ Real.sqrt Y :=
          Real.rpow_le_self_of_one_le hsqY_ge1 (by linarith)
        have h4 : Real.sqrt Y ≤ Y := by
          calc Real.sqrt Y ≤ Real.sqrt (Y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = Y := Real.sqrt_sq hY_pos.le
        linarith [h1, h2, h3, h4]
    have hexp_le : Real.exp (-(c * Y ^ 2) * r ^ 2) ≤ Real.exp (-c * Y) := by
      refine Real.exp_le_exp.mpr ?_
      have hr2 : (1 / Real.sqrt Y) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr.1 2
      have hsq : (1 / Real.sqrt Y) ^ 2 = 1 / Y := by
        rw [div_pow, one_pow, Real.sq_sqrt hY_pos.le]
      have h1 : c * Y ^ 2 * (1 / Y) ≤ c * Y ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq ▸ hr2) (by positivity)
      have h2 : c * Y ^ 2 * (1 / Y) = c * Y := by field_simp
      linarith
    have hlogr_nn : 0 ≤ (Real.log r⁻¹) ^ (-(1 + σ)) :=
      Real.rpow_nonneg (lt_of_lt_of_le hlog2_pos hlog2).le _
    calc r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2)
        ≤ (1 + Y) * (Real.log 2) ^ (-(1 + σ)) * Real.exp (-c * Y) := by gcongr
      _ = (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) := by ring
  have hconst_int := setIntegral_mono_on hint (integrableOn_const (hs := measure_Ico_lt_top.ne))
    measurableSet_Ico hpt_le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hr0_le] at hconst_int
  have hlen : 1 / 2 - 1 / Real.sqrt Y ≤ 1 / 2 := by
    have hnn : 0 ≤ 1 / Real.sqrt Y := by positivity
    linarith
  have hpos_const : 0 ≤ (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) := by positivity
  calc ∫ r in Set.Ico (1 / Real.sqrt Y) (1 / 2),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2)
      ≤ (1 / 2 - 1 / Real.sqrt Y) *
          ((Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y)) := hconst_int
    _ ≤ (1 / 2) * ((Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y)) := by gcongr
    _ = (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) := by ring

private lemma hermiteJ_upper_zero {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      ∫ r in Set.Ioo 0 (1 / 2),
          r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        C / (Real.log (Real.exp 1 + Y)) ^ σ := by
  set N : ℕ := Nat.ceil ((0 : ℝ) + σ + 4)
  set C_t : ℝ := (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) *
      ((2 : ℝ) ^ N * (N.factorial : ℝ) / c ^ N)
  set C : ℝ := (2 : ℝ) ^ (2 * σ) / σ + C_t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hr0_le := inv_sqrt_le_half_of_four_le hY
  have hint_head := integrableOn_log_inv_rpow (b := 1 / Real.sqrt Y) (by positivity)
    (by linarith [hr0_le]) hσ
  have hint_full := integrableOn_hermiteJ (le_refl 0) hσ (by positivity : 0 ≤ c * Y ^ 2)
  have hlogE : 0 < Real.log (Real.exp 1 + Y) :=
    Real.log_pos (by linarith [Real.one_le_exp zero_le_one])
  have hhead_le : ∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
        r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
      (2 : ℝ) ^ (2 * σ) / σ / (Real.log (Real.exp 1 + Y)) ^ σ := by
    have hm : ∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
          r ^ ((0 : ℝ) - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        ∫ r in Set.Ioo 0 (1 / Real.sqrt Y), r⁻¹ * (Real.log r⁻¹) ^ (-(1 + σ)) := by
      refine setIntegral_mono_on (hint_full.mono_set (Set.Ioo_subset_Ioo_right hr0_le))
        hint_head.1 measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hr.1
      have hlog : 0 < Real.log r⁻¹ :=
        Real.log_pos (by rw [one_lt_inv₀ hr0]; linarith [hr.2, hr0_le])
      have hexp1 : Real.exp (-(c * Y ^ 2) * r ^ 2) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ c * Y ^ 2 * r ^ 2 := by positivity
        linarith
      rw [show r ^ ((0 : ℝ) - 1) = r⁻¹ by rw [zero_sub, Real.rpow_neg_one]]
      exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hr0.le)
        (Real.rpow_nonneg hlog.le _)) hexp1
    have hlog_eq : Real.log (1 / Real.sqrt Y)⁻¹ = (1 / 2 : ℝ) * Real.log Y := by
      rw [one_div, inv_inv, Real.sqrt_eq_rpow, Real.log_rpow hY_pos]
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlog_cmp : Real.log (Real.exp 1 + Y) / 4 ≤ (1 / 2 : ℝ) * Real.log Y := by
      linarith [log_exp_add_le_two_mul_log hY]
    have hpow_cmp : ((1 / 2 : ℝ) * Real.log Y) ^ (-σ) ≤
        (2 : ℝ) ^ (2 * σ) * (Real.log (Real.exp 1 + Y)) ^ (-σ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlog_cmp (by linarith : -σ ≤ 0)
      have h4_eq : (4 : ℝ) ^ (-σ) = ((2 : ℝ) ^ (2 * σ))⁻¹ := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [Real.div_rpow hlogE.le (by norm_num), h4_eq, div_inv_eq_mul] at h1
      linarith
    calc _ ≤ (Real.log (1 / Real.sqrt Y)⁻¹) ^ (-σ) / σ := hm.trans_eq hint_head.2
      _ = ((1 / 2 : ℝ) * Real.log Y) ^ (-σ) / σ := by rw [hlog_eq]
      _ ≤ ((2 : ℝ) ^ (2 * σ) * (Real.log (Real.exp 1 + Y)) ^ (-σ)) / σ := by gcongr
      _ = (2 : ℝ) ^ (2 * σ) / σ / (Real.log (Real.exp 1 + Y)) ^ σ := by
          rw [Real.rpow_neg hlogE.le]; ring
  have htail_le2 : (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) ≤
      C_t / (Real.log (Real.exp 1 + Y)) ^ σ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogE _)]
    have h1 : (Real.log (Real.exp 1 + Y)) ^ σ ≤
        (1 + Y) ^ (0 : ℝ) * (Real.log (Real.exp 1 + Y)) ^ (1 + σ) := by
      rw [Real.rpow_zero, one_mul]
      have he1 : Real.exp 1 ≤ Real.exp 1 + Y := by linarith
      have hlog1 : 1 ≤ Real.log (Real.exp 1 + Y) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    calc (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) *
            (Real.log (Real.exp 1 + Y)) ^ σ
        ≤ (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) *
            ((1 + Y) ^ (0 : ℝ) * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by gcongr
      _ ≤ C_t := hermiteJ_tail_poly hσ hc Y hY
  rw [hermiteJ_split (le_refl 0) hσ hc hY]
  calc _ ≤ (2 : ℝ) ^ (2 * σ) / σ / (Real.log (Real.exp 1 + Y)) ^ σ +
            C_t / (Real.log (Real.exp 1 + Y)) ^ σ :=
          add_le_add hhead_le ((hermiteJ_tail_bound (le_refl 0) hσ hc hY).trans htail_le2)
    _ = C / (Real.log (Real.exp 1 + Y)) ^ σ := by simp only [C]; ring

private lemma hermiteJ_upper_pos {α σ c : ℝ} (hα_pos : 0 < α) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      ∫ r in Set.Ioo 0 (1 / 2),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
  set N : ℕ := Nat.ceil (α + σ + 4)
  set C_t : ℝ := (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) *
      ((2 : ℝ) ^ N * (N.factorial : ℝ) / c ^ N)
  set C_h : ℝ := (2 : ℝ) ^ (2 * (1 + σ)) * (1 / 2 : ℝ) * c ^ (-(α / 2)) *
      Real.Gamma (α / 2) * (2 : ℝ) ^ α
  set C : ℝ := C_h + C_t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgam_pos : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨C, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hr0_le := inv_sqrt_le_half_of_four_le hY
  have hint_full := integrableOn_hermiteJ hα_pos.le hσ (by positivity : 0 ≤ c * Y ^ 2)
  have hgam := integral_Ioi_rpow_mul_exp_neg_mul_sq_le hα_pos (by positivity : 0 < c * Y ^ 2)
  have hlogE : 0 < Real.log (Real.exp 1 + Y) :=
    Real.log_pos (by linarith [Real.one_le_exp zero_le_one])
  have hhead_le : ∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
        r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
      C_h / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
    have hlog_ub : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / Real.sqrt Y),
        (Real.log r⁻¹) ^ (-(1 + σ)) ≤
          (2 : ℝ) ^ (2 * (1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ)) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hlog_r_ge : Real.log (Real.exp 1 + Y) / 4 ≤ Real.log r⁻¹ := by
        have h1 : Real.log (1 / Real.sqrt Y)⁻¹ ≤ Real.log r⁻¹ :=
          Real.log_le_log (by positivity) (inv_anti₀ hr0 hr.2.le)
        have h2 : Real.log (1 / Real.sqrt Y)⁻¹ = (1 / 2 : ℝ) * Real.log Y := by
          rw [one_div, inv_inv, Real.sqrt_eq_rpow, Real.log_rpow hY_pos]
        linarith [log_exp_add_le_two_mul_log hY]
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hlog_r_ge (by linarith : -(1 + σ) ≤ 0)
      have h4_eq : (4 : ℝ) ^ (-(1 + σ)) = ((2 : ℝ) ^ (2 * (1 + σ)))⁻¹ := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [Real.div_rpow hlogE.le (by norm_num), h4_eq, div_inv_eq_mul, mul_comm] at hp
      exact hp
    have hm : ∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        ∫ r in Set.Ioo 0 (1 / Real.sqrt Y),
          ((2 : ℝ) ^ (2 * (1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ))) *
            (r ^ (α - 1) * Real.exp (-(c * Y ^ 2) * r ^ 2)) := by
      refine setIntegral_mono_on (hint_full.mono_set (Set.Ioo_subset_Ioo_right hr0_le))
        ((hgam.1.mono_set (Set.Ioo_subset_Ioo_right hr0_le)).const_mul _)
        measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hr.1
      have h1 := hlog_ub r hr
      have h2 : 0 ≤ r ^ (α - 1) * Real.exp (-(c * Y ^ 2) * r ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.exp_pos _).le
      calc r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2)
          = (Real.log r⁻¹) ^ (-(1 + σ)) * (r ^ (α - 1) * Real.exp (-(c * Y ^ 2) * r ^ 2)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
    have hsub2 : ∫ r in Set.Ioo 0 (1 / Real.sqrt Y), r ^ (α - 1) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        ∫ r in Set.Ioo 0 (1 / 2), r ^ (α - 1) * Real.exp (-(c * Y ^ 2) * r ^ 2) := by
      refine setIntegral_mono_set hgam.1 ?_ (Set.Ioo_subset_Ioo_right hr0_le).eventuallySubset
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le
    rw [integral_const_mul] at hm
    have hAY_eq : (c * Y ^ 2) ^ (-(α / 2)) = c ^ (-(α / 2)) * Y ^ (-α) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg Y), ← Real.rpow_natCast Y 2,
        ← Real.rpow_mul hY_pos.le]
      congr 1; congr 1; push_cast; ring
    have hY_1pY : Y ^ (-α) ≤ (2 : ℝ) ^ α / (1 + Y) ^ α := by
      have h1pY : (1 + Y) ^ α ≤ (2 : ℝ) ^ α * Y ^ α := by
        calc (1 + Y) ^ α ≤ (2 * Y) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
          _ = (2 : ℝ) ^ α * Y ^ α := Real.mul_rpow (by norm_num) hY_pos.le
      rw [Real.rpow_neg hY_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      calc (Y ^ α)⁻¹ * (1 + Y) ^ α ≤ (Y ^ α)⁻¹ * ((2 : ℝ) ^ α * Y ^ α) := by gcongr
        _ = (2 : ℝ) ^ α := by field_simp
    calc _ ≤ ((2 : ℝ) ^ (2 * (1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ))) *
              ((1 / 2 : ℝ) * (c * Y ^ 2) ^ (-(α / 2)) * Real.Gamma (α / 2)) := by
            have : 0 ≤ (2 : ℝ) ^ (2 * (1 + σ)) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ)) := by
              positivity
            exact hm.trans (mul_le_mul_of_nonneg_left (hsub2.trans hgam.2) this)
      _ = ((2 : ℝ) ^ (2 * (1 + σ)) * (1 / 2 : ℝ) * c ^ (-(α / 2)) * Real.Gamma (α / 2)) *
            Y ^ (-α) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ)) := by
            rw [hAY_eq]; ring
      _ ≤ ((2 : ℝ) ^ (2 * (1 + σ)) * (1 / 2 : ℝ) * c ^ (-(α / 2)) * Real.Gamma (α / 2)) *
            ((2 : ℝ) ^ α / (1 + Y) ^ α) * (Real.log (Real.exp 1 + Y)) ^ (-(1 + σ)) := by
            gcongr
      _ = C_h / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
            rw [Real.rpow_neg hlogE.le]; simp only [C_h]; ring
  have htail_le2 : (1 / 2 : ℝ) * (Real.log 2) ^ (-(1 + σ)) * (1 + Y) * Real.exp (-c * Y) ≤
      C_t / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact hermiteJ_tail_poly hσ hc Y hY
  rw [hermiteJ_split hα_pos.le hσ hc hY]
  calc _ ≤ C_h / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) +
            C_t / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) :=
          add_le_add hhead_le ((hermiteJ_tail_bound hα_pos.le hσ hc hY).trans htail_le2)
    _ = C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ)) := by
          simp only [C]; ring

/-- Upper asymptotic bound for the model integral
`∫_0^{1/2} r^{α - 1} (log r⁻¹)^{-(1 + σ)} exp(-c Y² r²) dr` for `Y ≥ 4`. -/
theorem hermiteJ_upper {α σ c : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      ∫ r in Set.Ioo 0 (1 / 2),
          r ^ (α - 1) * (Real.log r⁻¹) ^ (-(1 + σ)) * Real.exp (-(c * Y ^ 2) * r ^ 2) ≤
        (if α = 0 then C / (Real.log (Real.exp 1 + Y)) ^ σ
         else C / ((1 + Y) ^ α * (Real.log (Real.exp 1 + Y)) ^ (1 + σ))) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · obtain ⟨C, hC, h⟩ := hermiteJ_upper_zero hσ hc
    exact ⟨C, hC, fun Y hY ↦ by simpa using h Y hY⟩
  · obtain ⟨C, hC, h⟩ := hermiteJ_upper_pos hα_pos hσ hc
    exact ⟨C, hC, fun Y hY ↦ by simpa [ite_eq_right_iff, hα_pos.ne'] using h Y hY⟩

end ModelBounds

end Papers.arxiv_2211_06359

end
