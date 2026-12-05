module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09386.BosonicMode
public import Papers.arxiv_2208_09386.SqueezedMetrology

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadrature Densities and Squeezed-Vacuum Moments (`main.tex` Appendix E, Part 1)

This module formalizes the first part of Appendix E (`main.tex:894–923, 933–936`) of Górecki,
Riccardi, and Maccone, *"Quantum metrology of noisy spreading channels"*:

* Position-quadrature probability densities `quadratureDensity`, `displacedQuadratureDensity`,
  `phaseAvgQuadratureDensity`, and symmetric opposite-displacement mixture `symMixDensity`, with
  the exact phase-pairing reduction `phaseAvgQuadratureDensity_eq_symMix` (`main.tex:919–923`).
* Exact moments of `x̂` and `A = x̂²` on the displaced and phase-averaged squeezed vacuum
  (`quadratureDensity_squeezedVacuum`, `quadratureMoment_squeezedVacuum`,
  `phaseAvgQuadratureMoment_squeezedVacuum_one`, `_two`, `_four`,
  `squeezedVacuum_xSq_condVar_avg`, `squeezedVacuum_xSq_variance`,
  `squeezedVacuum_xSq_errorPropVar`, `squeezedVacuum_xSq_errorPropVar_eq`,
  `tendsto_squeezedVacuum_xSq_errorPropVar_atTop_zero`, `squeezedVacuum_xSq_errorPropVar_ge`,
  `tendsto_squeezedVacuum_xSq_errorPropVar_atTop_atTop`).
* Compiling counterexample `appendixE_variance_discrepancy` documenting the omitted
  law-of-total-variance term `(1/2) α⁴` at `main.tex:908, 912, 914–915`.
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory SchwartzMap ContinuousLinearMap Filter Topology
open scoped SchwartzMap Real Topology

/-! ### Quadrature densities and phase-pairing reduction (`main.tex:899–923, 933–936`) -/

/-- Position-quadrature probability density `f(x) = Tr(Π_x |ψ⟩⟨ψ|) = |ψ(x)|²`
(`main.tex:899, 937`). -/
noncomputable def quadratureDensity (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℝ :=
  ‖ψ x‖ ^ 2

/-- Norm-squared formula for `quadratureDensity`. -/
theorem quadratureDensity_eq (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadratureDensity ψ x = ‖ψ x‖ ^ 2 := by rfl

/-- `quadratureDensity` is everywhere nonnegative. -/
theorem quadratureDensity_nonneg (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ quadratureDensity ψ x :=
  sq_nonneg _

/-- Quadrature probability density of the displaced state `D(α, φ) |ψ⟩` (`main.tex:905`). -/
noncomputable def displacedQuadratureDensity (ψ : 𝓢(ℝ, ℂ)) (α φ x : ℝ) : ℝ :=
  quadratureDensity (displacementOp α φ ψ) x

/-- Pointwise shift formula: displacing by `D(α, φ)` shifts the `x`-quadrature density by
`√2 α cos φ` (`main.tex:935–936`). -/
theorem displacedQuadratureDensity_eq (ψ : 𝓢(ℝ, ℂ)) (α φ x : ℝ) :
    displacedQuadratureDensity ψ α φ x =
      quadratureDensity ψ (x - Real.sqrt 2 * α * Real.cos φ) := by
  unfold displacedQuadratureDensity quadratureDensity
  rw [displacementOp_apply, norm_mul, norm_mul]
  have h1 : ‖Complex.exp (-Complex.I * ((α ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((α ^ 2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) =
      ((-(α ^ 2 * Real.cos φ * Real.sin φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 :
      ‖Complex.exp (Complex.I * ((Real.sqrt 2 * α * Real.sin φ : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show Complex.I * ((Real.sqrt 2 * α * Real.sin φ : ℝ) : ℂ) * (x : ℂ) =
      ((Real.sqrt 2 * α * Real.sin φ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2, one_mul, one_mul]

/-- Uniformly phase-averaged quadrature probability density
`p_avg(x | α) = (2π)⁻¹ ∫_0^{2π} |⟨x | D(α, φ) | ψ⟩|² dφ` (`main.tex:920`). -/
noncomputable def phaseAvgQuadratureDensity (ψ : 𝓢(ℝ, ℂ)) (α x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), displacedQuadratureDensity ψ α φ x

/-- Integral formula for `phaseAvgQuadratureDensity`. -/
theorem phaseAvgQuadratureDensity_eq (ψ : 𝓢(ℝ, ℂ)) (α x : ℝ) :
    phaseAvgQuadratureDensity ψ α x =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), displacedQuadratureDensity ψ α φ x := by
  rfl

/-- Symmetric opposite-displacement mixture density
`p(x | α) = (1/2) (f(x + √2 α cos φ) + f(x - √2 α cos φ))` (`main.tex:935–936`). -/
noncomputable def symMixDensity (f : ℝ → ℝ) (α φ x : ℝ) : ℝ :=
  (1 / 2) * (f (x + Real.sqrt 2 * α * Real.cos φ) + f (x - Real.sqrt 2 * α * Real.cos φ))

/-- Explicit formula for `symMixDensity`. -/
theorem symMixDensity_eq (f : ℝ → ℝ) (α φ x : ℝ) :
    symMixDensity f α φ x =
      (1 / 2) * (f (x + Real.sqrt 2 * α * Real.cos φ) + f (x - Real.sqrt 2 * α * Real.cos φ)) :=
  by rfl

/-- **Phase-pairing identity** (`main.tex:919–923`): pairing `φ` with `φ + π` rewrites the
phase-averaged quadrature density as a `[0, π]` average of symmetric opposite-displacement
mixtures `symMixDensity`. -/
theorem phaseAvgQuadratureDensity_eq_symMix (ψ : 𝓢(ℝ, ℂ)) (α x : ℝ) :
    phaseAvgQuadratureDensity ψ α x =
      Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, symMixDensity (quadratureDensity ψ) α φ x := by
  unfold phaseAvgQuadratureDensity symMixDensity
  simp_rw [displacedQuadratureDensity_eq]
  have hcont : Continuous fun φ : ℝ ↦
      quadratureDensity ψ (x - Real.sqrt 2 * α * Real.cos φ) := by
    unfold quadratureDensity
    have hψ : Continuous fun y : ℝ ↦ ψ y := ψ.continuous
    fun_prop
  have hcont_plus : Continuous fun φ : ℝ ↦
      quadratureDensity ψ (x + Real.sqrt 2 * α * Real.cos φ) := by
    unfold quadratureDensity
    have hψ : Continuous fun y : ℝ ↦ ψ y := ψ.continuous
    fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
    (b := Real.pi) (c := 2 * Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hshift :
      ∫ φ in Real.pi..(2 * Real.pi),
          quadratureDensity ψ (x - Real.sqrt 2 * α * Real.cos φ) =
        ∫ φ in (0 : ℝ)..Real.pi,
          quadratureDensity ψ (x + Real.sqrt 2 * α * Real.cos φ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ quadratureDensity ψ (x - Real.sqrt 2 * α * Real.cos u)) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [Real.cos_add_pi]
    congr 1
    ring
  rw [hshift, add_comm, ← intervalIntegral.integral_add
    (hcont_plus.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  field_simp [Real.pi_pos.ne']

/-! ### Quadrature moments and `A = x̂²` on squeezed vacuum (`main.tex:899–916`) -/

/-- `k`-th quadrature moment `⟨x̂^k⟩_{α, φ} = ∫ x^k |⟨x | D(α, φ) | ψ⟩|² dx`. -/
noncomputable def quadratureMoment (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) (α φ : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * displacedQuadratureDensity ψ α φ x

/-- `k`-th quadrature moment of the phase-averaged displaced state `ρ_α`. -/
noncomputable def phaseAvgQuadratureMoment (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * phaseAvgQuadratureDensity ψ α x

/-- Exact Gaussian formula for the quadrature density of the squeezed vacuum `|r, 0⟩`:
`|⟨x | r, 0⟩|² = (e^r / √π) exp(-e^{2r} x²)`. -/
theorem quadratureDensity_squeezedVacuum (r x : ℝ) :
    quadratureDensity (squeezedVacuumSchwartz r) x =
      (Real.exp r / Real.sqrt Real.pi) * Real.exp (-Real.exp (2 * r) * x ^ 2) := by
  unfold quadratureDensity
  rw [squeezedVacuumSchwartz_eq, squeezeSchwartz_apply, fockSchwartz_apply,
    TauCeti.hermiteFunction_zero, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))),
    mul_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    Real.sq_sqrt (Real.sqrt_nonneg Real.pi)]
  have h1 : (2 : ℕ) * (r / 2) = r := by push_cast; ring
  have h2 : (2 : ℕ) * (-((Real.exp r * x) ^ 2 / 2)) = -Real.exp (2 * r) * x ^ 2 := by
    have he : Real.exp r ^ 2 = Real.exp (2 * r) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    push_cast
    linear_combination -(x ^ 2) * he
  rw [h1, h2]
  ring

/-- Pointwise polynomial-times-Gaussian decay bound for `k ≤ 4` and `b > 0`. -/
private lemma pow_mul_exp_neg_mul_sq_bound {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : k ≤ 4) (x : ℝ) :
    |x ^ k * Real.exp (-b * x ^ 2)| ≤ 2 * (1 + (b / 3)⁻¹ ^ 3) * (1 + x ^ 2)⁻¹ := by
  set c : ℝ := b / 3
  have hc : 0 < c := by positivity
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  have hexp_ge : (1 + c * x ^ 2) ^ 3 ≤ Real.exp (b * x ^ 2) := by
    have h1 : 1 + c * x ^ 2 ≤ Real.exp (c * x ^ 2) := by linarith [Real.add_one_le_exp (c * x ^ 2)]
    have h2 : (1 + c * x ^ 2) ^ 3 ≤ (Real.exp (c * x ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.exp_nat_mul] at h2
    have h3 : (3 : ℕ) * (c * x ^ 2) = b * x ^ 2 := by dsimp only [c]; push_cast; ring
    rwa [h3] at h2
  have h1_le : (1 : ℝ) ≤ Real.exp (b * x ^ 2) := Real.one_le_exp (by positivity)
  have hx6_le : x ^ 6 ≤ c⁻¹ ^ 3 * Real.exp (b * x ^ 2) := by
    have hterm : c ^ 3 * x ^ 6 ≤ (1 + c * x ^ 2) ^ 3 := by
      have : (1 + c * x ^ 2) ^ 3 =
          1 + 3 * c * x ^ 2 + 3 * c ^ 2 * x ^ 4 + c ^ 3 * x ^ 6 := by ring
      rw [this]
      have ha : 0 ≤ 3 * c * x ^ 2 := by positivity
      have hb' : 0 ≤ 3 * c ^ 2 * x ^ 4 := by positivity
      linarith
    calc
      x ^ 6 = c⁻¹ ^ 3 * (c ^ 3 * x ^ 6) := by field_simp [hc.ne']
      _ ≤ c⁻¹ ^ 3 * Real.exp (b * x ^ 2) :=
          mul_le_mul_of_nonneg_left (hterm.trans hexp_ge) (by positivity)
  have hpow_le : ∀ m : ℕ, m ≤ 6 → |x| ^ m ≤ 1 + x ^ 6 := fun m hm ↦ by
    have hx6 : |x| ^ 6 = x ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rcases le_or_gt |x| 1 with hle1 | hgt1
    · have : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hle1
      linarith [pow_nonneg (sq_nonneg x) 3, show (x ^ 2) ^ 3 = x ^ 6 by ring]
    · have : |x| ^ m ≤ |x| ^ 6 := pow_le_pow_right₀ hgt1.le hm
      linarith
  have hpoly : |x| ^ k * (1 + x ^ 2) ≤ 2 * (1 + x ^ 6) := by
    have h1 := hpow_le k (by omega)
    have h2 := hpow_le (k + 2) (by omega)
    have hx2 : |x| ^ (k + 2) = |x| ^ k * x ^ 2 := by rw [pow_add, sq_abs]
    linarith
  have hmul : Real.exp (-b * x ^ 2) * Real.exp (b * x ^ 2) = 1 := by
    rw [← Real.exp_add, show -b * x ^ 2 + b * x ^ 2 = 0 by ring, Real.exp_zero]
  calc
    |x| ^ k * Real.exp (-b * x ^ 2) * (1 + x ^ 2)
      = (|x| ^ k * (1 + x ^ 2)) * Real.exp (-b * x ^ 2) := by ring
    _ ≤ (2 * (1 + x ^ 6)) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ ≤ (2 * (1 + c⁻¹ ^ 3) * Real.exp (b * x ^ 2)) * Real.exp (-b * x ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith [h1_le, hx6_le]
    _ = 2 * (1 + c⁻¹ ^ 3) := by
        rw [mul_assoc, mul_comm (Real.exp (b * x ^ 2)), hmul, mul_one]

/-- Integrability of `x ↦ x^k * exp(-b x²)` for `k ≤ 4` and `b > 0`. -/
private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) volume :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (1 + (b / 3)⁻¹ ^ 3)))
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact pow_mul_exp_neg_mul_sq_bound hb hk x)

/-- Vanishing at `±∞` of `x^k * exp(-b x²)` for `k ≤ 3` and `b > 0`. -/
private lemma tendsto_pow_mul_exp_neg_mul_sq_zero {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : k ≤ 3) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  set K : ℝ := 2 * (1 + (b / 3)⁻¹ ^ 3)
  have hsq_top : Tendsto (fun x : ℝ ↦ K * (1 + x ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    rw [show (0 : ℝ) = K * 0 by ring]
    exact (tendsto_inv_atTop_zero.comp h1).const_mul K
  have hsq_bot : Tendsto (fun x : ℝ ↦ K * (1 + x ^ 2)⁻¹) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + (-x) ^ 2) atBot atTop :=
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp
        tendsto_neg_atBot_atTop
    have h2 : (fun x : ℝ ↦ 1 + (-x) ^ 2) = fun x : ℝ ↦ 1 + x ^ 2 := by funext x; ring
    rw [h2] at h1
    rw [show (0 : ℝ) = K * 0 by ring]
    exact (tendsto_inv_atTop_zero.comp h1).const_mul K
  exact ⟨squeeze_zero_norm (pow_mul_exp_neg_mul_sq_bound hb (by omega)) hsq_top,
    squeeze_zero_norm (pow_mul_exp_neg_mul_sq_bound hb (by omega)) hsq_bot⟩

/-- Centered Gaussian moments `∫ x^k * exp(-b x²) dx` for `k = 0, 1, 2, 3, 4` and `b > 0`. -/
private lemma gaussian_moments {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b)) ∧
    (∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0) ∧
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b)) ∧
    (∫ x : ℝ, x ^ 3 * Real.exp (-b * x ^ 2) = 0) ∧
    (∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2)) := by
  have hi0 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_mul_sq hb (k := 0) (by norm_num)
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) volume :=
    integrable_pow_mul_exp_neg_mul_sq hb (k := 2) (by norm_num)
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-b * x ^ 2)) volume :=
    integrable_pow_mul_exp_neg_mul_sq hb (k := 4) (by norm_num)
  have h0 : ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := integral_gaussian b
  have h1 : ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
    have hneg := Measure.integral_comp_mul_left (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) (-1)
    have hodd : (fun x : ℝ ↦ (-1 * x) * Real.exp (-b * (-1 * x) ^ 2)) =
        fun x : ℝ ↦ -(x * Real.exp (-b * x ^ 2)) := by funext x; ring_nf
    rw [hodd, integral_neg] at hneg
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    linarith
  have h3 : ∫ x : ℝ, x ^ 3 * Real.exp (-b * x ^ 2) = 0 := by
    have hneg := Measure.integral_comp_mul_left (fun x : ℝ ↦ x ^ 3 * Real.exp (-b * x ^ 2)) (-1)
    have hodd : (fun x : ℝ ↦ (-1 * x) ^ 3 * Real.exp (-b * (-1 * x) ^ 2)) =
        fun x : ℝ ↦ -(x ^ 3 * Real.exp (-b * x ^ 2)) := by funext x; ring_nf
    rw [hodd, integral_neg] at hneg
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    linarith
  have h2 : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
    have hibp : ∫ x : ℝ, (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) = 0 := by
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2))
          (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
        have hpoly : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x := by
          have := (hasDerivAt_pow 2 x).const_mul (-b)
          convert this using 1; ring
        have h := (hasDerivAt_id' x).fun_mul hpoly.exp
        convert h using 1; ring
      have hint : Integrable
          (fun x : ℝ ↦ Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) volume :=
        hi0.sub (hi2.const_mul (2 * b))
      have ht := tendsto_pow_mul_exp_neg_mul_sq_zero hb (k := 1) (by norm_num)
      simp only [pow_one] at ht
      have hres := integral_of_hasDerivAt_of_tendsto hd hint ht.2 ht.1
      rwa [sub_self] at hres
    rw [integral_sub hi0 (hi2.const_mul (2 * b)), integral_const_mul, h0] at hibp
    have hb_ne : b ≠ 0 := hb.ne'
    have hmul : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
      linarith
    rw [eq_div_iff (mul_ne_zero two_ne_zero hb_ne), mul_comm]
    exact hmul
  have h4 : ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2) := by
    have hibp :
        ∫ x : ℝ, (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) -
          2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) = 0 := by
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3 * Real.exp (-b * t ^ 2))
          (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - 2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) x := by
        have hpoly : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x := by
          have := (hasDerivAt_pow 2 x).const_mul (-b)
          convert this using 1; ring
        have h := (hasDerivAt_pow 3 x).fun_mul hpoly.exp
        convert h using 1; ring
      have hint : Integrable
          (fun x : ℝ ↦ 3 * (x ^ 2 * Real.exp (-b * x ^ 2)) -
            2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) volume :=
        (hi2.const_mul 3).sub (hi4.const_mul (2 * b))
      have ht := tendsto_pow_mul_exp_neg_mul_sq_zero hb (k := 3) (by norm_num)
      have hres := integral_of_hasDerivAt_of_tendsto hd hint ht.2 ht.1
      rwa [sub_self] at hres
    rw [integral_sub (hi2.const_mul 3) (hi4.const_mul (2 * b)),
      integral_const_mul, integral_const_mul, h2] at hibp
    have hb_ne : b ≠ 0 := hb.ne'
    have hden_ne : (4 * b ^ 2 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden_ne]
    have hmul : 2 * b * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
        3 * (Real.sqrt (Real.pi / b) / (2 * b)) := by linarith
    have hmul2 := congrArg (fun z ↦ (2 * b) * z) hmul
    have hrhs : 2 * b * (3 * (Real.sqrt (Real.pi / b) / (2 * b))) =
        3 * Real.sqrt (Real.pi / b) := by field_simp [hb_ne]
    linarith
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Fixed-`φ` quadrature moments `k = 1, 2, 4` for the displaced squeezed vacuum
`D(α, φ) |r, 0⟩`. -/
theorem quadratureMoment_squeezedVacuum (r α φ : ℝ) :
    quadratureMoment (squeezedVacuumSchwartz r) 1 α φ = Real.sqrt 2 * α * Real.cos φ ∧
    quadratureMoment (squeezedVacuumSchwartz r) 2 α φ =
      2 * α ^ 2 * Real.cos φ ^ 2 + (1 / 2) * Real.exp (-2 * r) ∧
    quadratureMoment (squeezedVacuumSchwartz r) 4 α φ =
      4 * α ^ 4 * Real.cos φ ^ 4 + 6 * α ^ 2 * Real.exp (-2 * r) * Real.cos φ ^ 2 +
        (3 / 4) * Real.exp (-4 * r) := by
  set b : ℝ := Real.exp (2 * r)
  set μ : ℝ := Real.sqrt 2 * α * Real.cos φ
  set c0 : ℝ := Real.exp r / Real.sqrt Real.pi
  have hb : 0 < b := Real.exp_pos _
  have hc0_mul : c0 * Real.sqrt (Real.pi / b) = 1 := by
    dsimp only [c0, b]
    rw [Real.sqrt_div Real.pi_pos.le,
      show Real.exp (2 * r) = Real.exp r ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos r).le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos r).ne']
  have hbinv : b⁻¹ = Real.exp (-2 * r) := by dsimp only [b]; rw [← Real.exp_neg, neg_mul]
  have hb2inv : (b ^ 2)⁻¹ = Real.exp (-4 * r) := by
    dsimp only [b]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ := gaussian_moments hb
  have hi0 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_mul_sq hb (k := 0) (by norm_num)
  have hi1 : Integrable (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) volume := by
    simpa only [pow_one] using integrable_pow_mul_exp_neg_mul_sq hb (k := 1) (by norm_num)
  have hi2 := integrable_pow_mul_exp_neg_mul_sq hb (k := 2) (by norm_num)
  have hi3 := integrable_pow_mul_exp_neg_mul_sq hb (k := 3) (by norm_num)
  have hi4 := integrable_pow_mul_exp_neg_mul_sq hb (k := 4) (by norm_num)
  have hshift (k : ℕ) :
      quadratureMoment (squeezedVacuumSchwartz r) k α φ =
        c0 * ∫ y : ℝ, (y + μ) ^ k * Real.exp (-b * y ^ 2) := by
    unfold quadratureMoment
    simp_rw [displacedQuadratureDensity_eq, quadratureDensity_squeezedVacuum]
    have hrearr : (fun x : ℝ ↦ x ^ k * (c0 * Real.exp (-b * (x - μ) ^ 2))) =
        fun x : ℝ ↦ c0 * (x ^ k * Real.exp (-b * (x - μ) ^ 2)) := by funext x; ring
    rw [hrearr, integral_const_mul]
    congr 1
    have hs := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ (y + μ) ^ k * Real.exp (-b * y ^ 2)) μ
    simpa [sub_add_cancel] using hs
  have hμ2 : μ ^ 2 = 2 * α ^ 2 * Real.cos φ ^ 2 := by
    dsimp only [μ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hμ4 : μ ^ 4 = 4 * α ^ 4 * Real.cos φ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hμ2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hshift 1]
    have hexp : (fun y : ℝ ↦ (y + μ) ^ 1 * Real.exp (-b * y ^ 2)) =
        fun y : ℝ ↦ y * Real.exp (-b * y ^ 2) + μ * Real.exp (-b * y ^ 2) := by funext y; ring
    rw [hexp, integral_add hi1 (hi0.const_mul μ), integral_const_mul, h1, h0, zero_add]
    linear_combination μ * hc0_mul
  · rw [hshift 2]
    have hexp : (fun y : ℝ ↦ (y + μ) ^ 2 * Real.exp (-b * y ^ 2)) =
        fun y : ℝ ↦ (y ^ 2 * Real.exp (-b * y ^ 2) + (2 * μ) * (y * Real.exp (-b * y ^ 2))) +
          μ ^ 2 * Real.exp (-b * y ^ 2) := by funext y; ring
    have ha1 : Integrable
        (fun y : ℝ ↦ y ^ 2 * Real.exp (-b * y ^ 2) + (2 * μ) * (y * Real.exp (-b * y ^ 2)))
        volume := hi2.add (hi1.const_mul (2 * μ))
    rw [hexp, integral_add ha1 (hi0.const_mul (μ ^ 2)),
      integral_add hi2 (hi1.const_mul (2 * μ)), integral_const_mul, integral_const_mul,
      h2, h1, h0, mul_zero, add_zero, hμ2]
    have hsub1 : c0 * (Real.sqrt (Real.pi / b) / (2 * b)) = (1 / 2) * Real.exp (-2 * r) := by
      rw [← hbinv]
      have : c0 * (Real.sqrt (Real.pi / b) / (2 * b)) =
          (1 / 2) * (c0 * Real.sqrt (Real.pi / b)) * b⁻¹ := by field_simp [hb.ne']
      rw [this, hc0_mul, mul_one]
    have hsub2 : c0 * (2 * α ^ 2 * Real.cos φ ^ 2 * Real.sqrt (Real.pi / b)) =
        2 * α ^ 2 * Real.cos φ ^ 2 := by
      linear_combination (2 * α ^ 2 * Real.cos φ ^ 2) * hc0_mul
    rw [mul_add, hsub1, hsub2]
    ring
  · rw [hshift 4]
    have hexp : (fun y : ℝ ↦ (y + μ) ^ 4 * Real.exp (-b * y ^ 2)) =
        fun y : ℝ ↦ (((y ^ 4 * Real.exp (-b * y ^ 2) +
          (4 * μ) * (y ^ 3 * Real.exp (-b * y ^ 2))) +
          (6 * μ ^ 2) * (y ^ 2 * Real.exp (-b * y ^ 2))) +
          (4 * μ ^ 3) * (y * Real.exp (-b * y ^ 2))) +
          μ ^ 4 * Real.exp (-b * y ^ 2) := by funext y; ring
    have ha1 : Integrable
        (fun y : ℝ ↦ y ^ 4 * Real.exp (-b * y ^ 2) + (4 * μ) * (y ^ 3 * Real.exp (-b * y ^ 2)))
        volume := hi4.add (hi3.const_mul (4 * μ))
    have ha2 : Integrable
        (fun y : ℝ ↦ (y ^ 4 * Real.exp (-b * y ^ 2) + (4 * μ) * (y ^ 3 * Real.exp (-b * y ^ 2))) +
          (6 * μ ^ 2) * (y ^ 2 * Real.exp (-b * y ^ 2))) volume :=
      ha1.add (hi2.const_mul (6 * μ ^ 2))
    have ha3 : Integrable
        (fun y : ℝ ↦ ((y ^ 4 * Real.exp (-b * y ^ 2) + (4 * μ) * (y ^ 3 * Real.exp (-b * y ^ 2))) +
          (6 * μ ^ 2) * (y ^ 2 * Real.exp (-b * y ^ 2))) +
          (4 * μ ^ 3) * (y * Real.exp (-b * y ^ 2))) volume :=
      ha2.add (hi1.const_mul (4 * μ ^ 3))
    rw [hexp, integral_add ha3 (hi0.const_mul (μ ^ 4)),
      integral_add ha2 (hi1.const_mul (4 * μ ^ 3)),
      integral_add ha1 (hi2.const_mul (6 * μ ^ 2)),
      integral_add hi4 (hi3.const_mul (4 * μ)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h4, h3, h2, h1, h0, mul_zero, mul_zero, add_zero, add_zero, hμ2, hμ4]
    have hsub1 : c0 * (3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2)) =
        (3 / 4) * Real.exp (-4 * r) := by
      rw [← hb2inv]
      have : c0 * (3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2)) =
          (3 / 4) * (c0 * Real.sqrt (Real.pi / b)) * (b ^ 2)⁻¹ := by
        field_simp [hb.ne']
      rw [this, hc0_mul, mul_one]
    have hsub2 : c0 * (6 * (2 * α ^ 2 * Real.cos φ ^ 2) * (Real.sqrt (Real.pi / b) / (2 * b))) =
        6 * α ^ 2 * Real.exp (-2 * r) * Real.cos φ ^ 2 := by
      rw [← hbinv]
      have : c0 * (6 * (2 * α ^ 2 * Real.cos φ ^ 2) * (Real.sqrt (Real.pi / b) / (2 * b))) =
          6 * α ^ 2 * b⁻¹ * Real.cos φ ^ 2 * (c0 * Real.sqrt (Real.pi / b)) := by
        field_simp [hb.ne']
      rw [this, hc0_mul, mul_one]
    have hsub3 : c0 * (4 * α ^ 4 * Real.cos φ ^ 4 * Real.sqrt (Real.pi / b)) =
        4 * α ^ 4 * Real.cos φ ^ 4 := by
      linear_combination (4 * α ^ 4 * Real.cos φ ^ 4) * hc0_mul
    rw [mul_add, mul_add, hsub1, hsub2, hsub3]
    ring

/-- Fubini swap relating `phaseAvgQuadratureMoment` to the phase average of `quadratureMoment`
for the squeezed vacuum state `|r, 0⟩` and `k ≤ 4`. -/
private lemma phaseAvgQuadratureMoment_squeezedVacuum_eq_avg (r α : ℝ) {k : ℕ} (hk : k ≤ 4) :
    phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) k α =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        quadratureMoment (squeezedVacuumSchwartz r) k α φ := by
  unfold phaseAvgQuadratureMoment phaseAvgQuadratureDensity quadratureMoment
  simp_rw [mul_left_comm _ (2 * Real.pi)⁻¹]
  rw [integral_const_mul]
  congr 1
  set b : ℝ := Real.exp (2 * r)
  set c0 : ℝ := Real.exp r / Real.sqrt Real.pi
  have hb : 0 < b := Real.exp_pos _
  set R : ℝ := Real.sqrt 2 * |α|
  have hdom (x φ : ℝ) :
      |x ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α φ x| ≤
        (c0 * Real.exp (b * R ^ 2)) * (|x| ^ k * Real.exp (-(b / 2) * x ^ 2)) := by
    rw [displacedQuadratureDensity_eq, quadratureDensity_squeezedVacuum, abs_mul, abs_pow,
      abs_of_pos (mul_pos (div_pos (Real.exp_pos r) (Real.sqrt_pos.mpr Real.pi_pos))
        (Real.exp_pos _))]
    have hμ_le : |Real.sqrt 2 * α * Real.cos φ| ≤ R := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      calc
        Real.sqrt 2 * |α| * |Real.cos φ| ≤ Real.sqrt 2 * |α| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (by positivity)
        _ = R := mul_one _
    have hquad : (1 / 2) * x ^ 2 - R ^ 2 ≤ (x - Real.sqrt 2 * α * Real.cos φ) ^ 2 := by
      have hsq : (Real.sqrt 2 * α * Real.cos φ) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (Real.sqrt 2 * α * Real.cos φ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hμ_le 2
      nlinarith [sq_nonneg (x - 2 * (Real.sqrt 2 * α * Real.cos φ))]
    have hexp_le : Real.exp (-b * (x - Real.sqrt 2 * α * Real.cos φ) ^ 2) ≤
        Real.exp (b * R ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      |x| ^ k * (c0 * Real.exp (-b * (x - Real.sqrt 2 * α * Real.cos φ) ^ 2))
        ≤ |x| ^ k * (c0 * (Real.exp (b * R ^ 2) * Real.exp (-(b / 2) * x ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (pow_nonneg (abs_nonneg x) k)
      _ = (c0 * Real.exp (b * R ^ 2)) * (|x| ^ k * Real.exp (-(b / 2) * x ^ 2)) := by ring
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  have hdom_int : Integrable (fun x : ℝ ↦
      (c0 * Real.exp (b * R ^ 2)) * (|x| ^ k * Real.exp (-(b / 2) * x ^ 2))) volume := by
    have h0 := (integrable_pow_mul_exp_neg_mul_sq (b := b / 2) (by positivity) hk).norm
    have hnorm_eq : (fun x : ℝ ↦ ‖x ^ k * Real.exp (-(b / 2) * x ^ 2)‖) =
        fun x : ℝ ↦ |x| ^ k * Real.exp (-(b / 2) * x ^ 2) := by
      funext x
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    rw [hnorm_eq] at h0
    exact h0.const_mul _
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α p.2 p.1)
      (volume.prod ν) := by
    refine Integrable.mono' (hdom_int.comp_fst (μ := volume) (ν := ν)) ?_
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact hdom p.1 p.2)
    have hcont : Continuous fun p : ℝ × ℝ ↦
        p.1 ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α p.2 p.1 := by
      have heq : (fun p : ℝ × ℝ ↦
          p.1 ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α p.2 p.1) =
          fun p : ℝ × ℝ ↦
            p.1 ^ k * (c0 * Real.exp (-b * (p.1 - Real.sqrt 2 * α * Real.cos p.2) ^ 2)) := by
        funext p; rw [displacedQuadratureDensity_eq, quadratureDensity_squeezedVacuum]
      rw [heq]; fun_prop
    exact hcont.aestronglyMeasurable
  have hlhs : (∫ x : ℝ, x ^ k * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        displacedQuadratureDensity (squeezedVacuumSchwartz r) α φ x) =
      ∫ x : ℝ, ∫ φ : ℝ,
        x ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α φ x ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_const_mul]
  have hrhs : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : ℝ, x ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α φ x) =
      ∫ φ : ℝ, ∫ x : ℝ,
        x ^ k * displacedQuadratureDensity (squeezedVacuumSchwartz r) α φ x ∂volume ∂ν := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hlhs, hrhs]
  exact integral_integral_swap hprod_int

/-- Trigonometric `[0, 2π]` averages of `cos φ`, `cos² φ`, and `cos⁴ φ`. -/
private lemma trig_averages_two_pi :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0) ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi) ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 4 = (3 / 4) * Real.pi) := by
  have hcos_n (n : ℕ) (hn : n ≠ 0) :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ) = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u)
      (Nat.cast_ne_zero.mpr hn) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [h, mul_zero, integral_cos, Real.sin_zero, sub_zero]
    have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      simpa [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring] using
        Real.sin_nat_mul_pi (2 * n)
    simp [hs]
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
    have := hcos_n 1 one_ne_zero
    simpa only [Nat.cast_one, one_mul] using this
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
    have hid (φ : ℝ) : Real.cos φ ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * φ) := by
      linarith [Real.cos_two_mul φ]
    simp_rw [hid]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) = 0 by
        simpa only [Nat.cast_ofNat] using hcos_n 2 (by norm_num)]
    simp; ring
  have h4 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 4 = (3 / 4) * Real.pi := by
    have hid (φ : ℝ) :
        Real.cos φ ^ 4 =
          3 / 8 + (1 / 2) * Real.cos (2 * φ) + (1 / 8) * Real.cos (4 * φ) := by
      have hc2 := Real.cos_two_mul φ
      have hc4 := Real.cos_two_mul (2 * φ)
      rw [show 2 * (2 * φ) = 4 * φ by ring] at hc4
      nlinarith
    simp_rw [hid]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add ((by fun_prop : Continuous _).intervalIntegrable _ _))
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) = 0 by
        simpa only [Nat.cast_ofNat] using hcos_n 2 (by norm_num),
      show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * φ) = 0 by
        simpa only [Nat.cast_ofNat] using hcos_n 4 (by norm_num)]
    simp; ring
  exact ⟨h1, h2, h4⟩

/-- **Zero mean quadrature on phase-averaged displaced squeezed vacuum** (`main.tex:902`):
`⟨x̂⟩ = 0`. -/
theorem phaseAvgQuadratureMoment_squeezedVacuum_one (r α : ℝ) :
    phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 1 α = 0 := by
  rw [phaseAvgQuadratureMoment_squeezedVacuum_eq_avg r α (by norm_num)]
  simp_rw [(quadratureMoment_squeezedVacuum r α _).1,
    intervalIntegral.integral_const_mul, trig_averages_two_pi.1, mul_zero]

/-- **Exact second moment `⟨x̂²⟩` on phase-averaged displaced squeezed vacuum** (`main.tex:907`):
`⟨A⟩ = ⟨x̂²⟩ = α² + (1/2) e^{-2r}`. -/
theorem phaseAvgQuadratureMoment_squeezedVacuum_two (r α : ℝ) :
    phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 α =
      α ^ 2 + (1 / 2) * Real.exp (-2 * r) := by
  rw [phaseAvgQuadratureMoment_squeezedVacuum_eq_avg r α (by norm_num)]
  simp_rw [(quadratureMoment_squeezedVacuum r α _).2.1]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    intervalIntegrable_const,
    intervalIntegral.integral_const_mul, trig_averages_two_pi.2.1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

/-- **Exact fourth moment `⟨x̂⁴⟩` on phase-averaged displaced squeezed vacuum**:
`⟨x̂⁴⟩ = (3/2) α⁴ + 3 α² e^{-2r} + (3/4) e^{-4r}`. -/
theorem phaseAvgQuadratureMoment_squeezedVacuum_four (r α : ℝ) :
    phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 4 α =
      (3 / 2) * α ^ 4 + 3 * α ^ 2 * Real.exp (-2 * r) + (3 / 4) * Real.exp (-4 * r) := by
  rw [phaseAvgQuadratureMoment_squeezedVacuum_eq_avg r α (by norm_num)]
  simp_rw [(quadratureMoment_squeezedVacuum r α _).2.2]
  rw [intervalIntegral.integral_add
    (((by fun_prop : Continuous _).intervalIntegrable _ _).add
      ((by fun_prop : Continuous _).intervalIntegrable _ _))
    intervalIntegrable_const,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    trig_averages_two_pi.2.2, trig_averages_two_pi.2.1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Average conditional variance `E_φ[Var(x̂² | φ)]`**: equals `e^{-2r} (2 α² + (1/2) e^{-2r})`,
matching the expression printed at `main.tex:908` (which omits the between-phase variance
`Var_φ(E[x̂² | φ]) = (1/2) α⁴`). -/
theorem squeezedVacuum_xSq_condVar_avg (r α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (quadratureMoment (squeezedVacuumSchwartz r) 4 α φ -
          (quadratureMoment (squeezedVacuumSchwartz r) 2 α φ) ^ 2) =
      Real.exp (-2 * r) * (2 * α ^ 2 + (1 / 2) * Real.exp (-2 * r)) := by
  have hexp4 : Real.exp (-4 * r) = Real.exp (-2 * r) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpt (φ : ℝ) :
      quadratureMoment (squeezedVacuumSchwartz r) 4 α φ -
          (quadratureMoment (squeezedVacuumSchwartz r) 2 α φ) ^ 2 =
        4 * α ^ 2 * Real.exp (-2 * r) * Real.cos φ ^ 2 + (1 / 2) * Real.exp (-4 * r) := by
    rw [(quadratureMoment_squeezedVacuum r α φ).2.2,
      (quadratureMoment_squeezedVacuum r α φ).2.1, hexp4]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, trig_averages_two_pi.2.1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hexp4]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Repaired total variance of `A = x̂²` on the phase-averaged displaced squeezed vacuum**
(repaired `main.tex:908`):
`⟨Δ² A⟩ = (1/2) α⁴ + e^{-2r} (2 α² + (1/2) e^{-2r})`. -/
theorem squeezedVacuum_xSq_variance (r α : ℝ) :
    phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 4 α -
        (phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 α) ^ 2 =
      (1 / 2) * α ^ 4 + Real.exp (-2 * r) * (2 * α ^ 2 + (1 / 2) * Real.exp (-2 * r)) := by
  rw [phaseAvgQuadratureMoment_squeezedVacuum_four, phaseAvgQuadratureMoment_squeezedVacuum_two]
  have hexp4 : Real.exp (-4 * r) = Real.exp (-2 * r) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp4]
  ring

/-- Error-propagation variance `Δ² α̃ = ⟨Δ² A⟩ / (∂_α ⟨A⟩)²` for `A = x̂²` on the phase-averaged
displaced squeezed vacuum (`main.tex:912`). -/
noncomputable def squeezedVacuum_xSq_errorPropVar (r α : ℝ) : ℝ :=
  (phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 4 α -
      (phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 α) ^ 2) /
    (deriv (fun t ↦ phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 t) α) ^ 2

/-- **Repaired error-propagation variance for `A = x̂²`** (repaired `main.tex:912`):
`Δ² α̃ = α² / 8 + e^{-2r} (4 α² + e^{-2r}) / (8 α²)` for all `α ≠ 0`. -/
theorem squeezedVacuum_xSq_errorPropVar_eq (r α : ℝ) (hα : α ≠ 0) :
    squeezedVacuum_xSq_errorPropVar r α =
      α ^ 2 / 8 + Real.exp (-2 * r) * (4 * α ^ 2 + Real.exp (-2 * r)) / (8 * α ^ 2) := by
  unfold squeezedVacuum_xSq_errorPropVar
  have hderiv :
      deriv (fun t ↦ phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 t) α = 2 * α := by
    have hfun : (fun t ↦ phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 t) =
        fun t ↦ t ^ 2 + (1 / 2) * Real.exp (-2 * r) := by
      funext t; exact phaseAvgQuadratureMoment_squeezedVacuum_two r t
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (1 / 2) * Real.exp (-2 * r)) (2 * α) α := by
      have := (hasDerivAt_pow 2 α).add_const ((1 / 2) * Real.exp (-2 * r))
      convert this using 1; ring
    exact hd.deriv
  rw [squeezedVacuum_xSq_variance, hderiv]
  field_simp [hα]
  ring

/-- **Rayleigh's curse divergence of `A = x̂²` error propagation as `α → 0⁺`**
(`main.tex:915–916`): `Δ² α̃ → +∞` as `α → 0⁺`. -/
theorem tendsto_squeezedVacuum_xSq_errorPropVar_atTop_zero (r : ℝ) :
    Tendsto (squeezedVacuum_xSq_errorPropVar r) (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ))
    (f₁ := fun α : ℝ ↦ Real.exp (-2 * r) ^ 2 / (8 * α ^ 2)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [squeezedVacuum_xSq_errorPropVar_eq r α hα.ne']
    have h1 : 0 ≤ α ^ 2 / 8 := by positivity
    have h2 : 0 ≤ 4 * Real.exp (-2 * r) * α ^ 2 / (8 * α ^ 2) := by positivity
    have hsplit :
        Real.exp (-2 * r) * (4 * α ^ 2 + Real.exp (-2 * r)) / (8 * α ^ 2) =
          4 * Real.exp (-2 * r) * α ^ 2 / (8 * α ^ 2) +
            Real.exp (-2 * r) ^ 2 / (8 * α ^ 2) := by ring
    linarith
  · have hsq : Tendsto (fun α : ℝ ↦ (8 * α ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun α : ℝ ↦ 8 * α ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous fun α : ℝ ↦ 8 * α ^ 2 := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        exact Set.mem_Ioi.mpr (by positivity)
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.exp (-2 * r) ^ 2) hsq

/-- Global AM–GM lower bound on `A = x̂²` error-propagation variance:
`Δ² α̃ ≥ (3/4) e^{-2r}` for all `α ≠ 0`. -/
theorem squeezedVacuum_xSq_errorPropVar_ge (r α : ℝ) (hα : α ≠ 0) :
    (3 / 4) * Real.exp (-2 * r) ≤ squeezedVacuum_xSq_errorPropVar r α := by
  rw [squeezedVacuum_xSq_errorPropVar_eq r α hα]
  have hden : 0 < 8 * α ^ 2 := by positivity
  have hsq : 0 ≤ (α ^ 2 - Real.exp (-2 * r)) ^ 2 := sq_nonneg _
  rw [show α ^ 2 / 8 + Real.exp (-2 * r) * (4 * α ^ 2 + Real.exp (-2 * r)) / (8 * α ^ 2) =
      (α ^ 4 + 4 * Real.exp (-2 * r) * α ^ 2 + Real.exp (-2 * r) ^ 2) / (8 * α ^ 2) by
    field_simp [hα]; ring]
  rw [le_div_iff₀ hden]
  nlinarith

/-- Large-`α` divergence of `A = x̂²` error-propagation variance: `Δ² α̃ → +∞` as `α → +∞`. -/
theorem tendsto_squeezedVacuum_xSq_errorPropVar_atTop_atTop (r : ℝ) :
    Tendsto (squeezedVacuum_xSq_errorPropVar r) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun α : ℝ ↦ α ^ 2 / 8) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [squeezedVacuum_xSq_errorPropVar_eq r α hα.ne']
    have hnonneg : 0 ≤ Real.exp (-2 * r) * (4 * α ^ 2 + Real.exp (-2 * r)) / (8 * α ^ 2) := by
      positivity
    linarith
  · exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 8)

/-- **Compiling counterexample to `main.tex:908, 912, 914–915`** (`arXiv:2208.09386`, Appendix E):
1. For every squeezing parameter `r` and every nonzero displacement `α ≠ 0`, the true variance
   `⟨Δ²(x̂²)⟩` of `A = x̂²` on the phase-averaged displaced squeezed vacuum strictly exceeds the
   formula `e^{-2r}(2α² + (1/2) e^{-2r})` printed at `main.tex:908` by the exact
   law-of-total-variance gap `(1/2) α⁴ > 0`.
2. At `r = 0` and `α = 10` (deep in the regime `α² = 100 ≫ 1 = e^{-2r}`), the true
   error-propagation variance exceeds `12`, refuting the approximation
   `Δ² α̃ ≈ (1/2) e^{-2r} = 1/2` stated at `main.tex:914–915`. -/
theorem appendixE_variance_discrepancy :
    (∀ r α : ℝ, α ≠ 0 →
      Real.exp (-2 * r) * (2 * α ^ 2 + (1 / 2) * Real.exp (-2 * r)) <
        phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 4 α -
          (phaseAvgQuadratureMoment (squeezedVacuumSchwartz r) 2 α) ^ 2) ∧
    (12 < squeezedVacuum_xSq_errorPropVar 0 10) := by
  constructor
  · intro r α hα
    rw [squeezedVacuum_xSq_variance]
    have : 0 < (1 / 2 : ℝ) * α ^ 4 := by positivity
    linarith
  · rw [squeezedVacuum_xSq_errorPropVar_eq 0 10 (by norm_num)]
    norm_num

end Papers.arxiv_2208_09386
