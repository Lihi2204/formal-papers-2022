module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2205_08242.ProductMoments
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Exact Product Probability Densities for Cascaded Rician and Rayleigh IRS Channels

This module formalizes the exact probability density functions of products $x_i = \alpha_i \beta_i$
of independent Rician and Rayleigh channel envelopes in terms of the canonical modified Bessel
function of the second kind `Real.besselK`, together with measure-theoretic Mellin-convolution
proofs identifying the pushforward laws of $\alpha \beta$, from Aaqib Bulla and Shahid M. Shah,
*Outage Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System*,
arXiv:2205.08242v1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_08242.ricianProductPDFTerm`,
  `Papers.arxiv_2205_08242.ricianProductPDFSeries`,
  `Papers.arxiv_2205_08242.integral_rician_mellin_eq_ricianProductPDFSeries`, and
  `Papers.arxiv_2205_08242.map_mul_rician_eq_withDensity`: Exact double-series Rician product
  density via `Real.besselK`, its Mellin-convolution derivation, and pushforward law identification.
* `Papers.arxiv_2205_08242.rayleighProductPDF`,
  `Papers.arxiv_2205_08242.rayleighProductPDF_nonneg`,
  `Papers.arxiv_2205_08242.rayleighProductPDF_pos`,
  `Papers.arxiv_2205_08242.ricianProductPDFSeries_zero_eq_rayleighProductPDF`,
  `Papers.arxiv_2205_08242.integral_rayleigh_mellin_eq_rayleighProductPDF`,
  `Papers.arxiv_2205_08242.map_mul_chiMeasure_two_eq_withDensity`, and
  `Papers.arxiv_2205_08242.integral_rayleighProductPDF_Ioi_eq_one`: Exact Rayleigh product
  density, reduction from the Rician series at $K_1 = K_2 = 0$, Mellin-convolution derivation,
  pushforward law identification, and unit normalization on $(0, \infty)$.

## Source correspondence

* Section III-A (lines 243–247 of `Outage_IRS_EE.tex`):
  * Equation (10) (lines 243–245): `ricianProductPDFTerm`, `ricianProductPDFSeries`,
    `integral_rician_mellin_eq_ricianProductPDFSeries`, `map_mul_rician_eq_withDensity`.
* Section III-B (lines 299–304 of `Outage_IRS_EE.tex`):
  * Equation (18) (lines 301–303): `rayleighProductPDF`, `rayleighProductPDF_nonneg`,
    `rayleighProductPDF_pos`, `ricianProductPDFSeries_zero_eq_rayleighProductPDF`,
    `integral_rayleigh_mellin_eq_rayleighProductPDF`, `map_mul_chiMeasure_two_eq_withDensity`,
    `integral_rayleighProductPDF_Ioi_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal Real

/-! ### Part 1: Rician and Rayleigh Product Density Definitions -/

/-- Individual $(i, j)$ term of the double-series probability density function of the product of
two independent Rician random variables with Rician factors $K_1, K_2$ and inverse-power scale
parameters $\Omega_1, \Omega_2$, expressed via `Real.besselK`. -/
def ricianProductPDFTerm (K₁ K₂ Ω₁ Ω₂ y : ℝ) (i j : ℕ) : ℝ :=
  (4 * K₂ ^ i * K₁ ^ j * (Ω₁ * Ω₂) ^ (((i + j + 2 : ℕ) : ℝ) / 2) *
      Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂))) /
    (y ^ (-((i + j + 1 : ℕ) : ℝ)) * ((i.factorial : ℝ) ^ 2) *
      ((j.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂))

/-- Definitional expansion of `ricianProductPDFTerm`. -/
theorem ricianProductPDFTerm_def (K₁ K₂ Ω₁ Ω₂ y : ℝ) (i j : ℕ) :
    ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j =
      (4 * K₂ ^ i * K₁ ^ j * (Ω₁ * Ω₂) ^ (((i + j + 2 : ℕ) : ℝ) / 2) *
          Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂))) /
        (y ^ (-((i + j + 1 : ℕ) : ℝ)) * ((i.factorial : ℝ) ^ 2) *
          ((j.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂)) := by rfl

/-- Exact double-series probability density function of the product $x_i = \alpha_i \beta_i$ of two
independent Rician channel envelopes on $(0, \infty)$ (and $0$ for $y \le 0$). -/
def ricianProductPDFSeries (K₁ K₂ Ω₁ Ω₂ y : ℝ) : ℝ :=
  if 0 < y then ∑' j : ℕ, ∑' i : ℕ, ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j else 0

/-- Definitional expansion of `ricianProductPDFSeries`. -/
theorem ricianProductPDFSeries_def (K₁ K₂ Ω₁ Ω₂ y : ℝ) :
    ricianProductPDFSeries K₁ K₂ Ω₁ Ω₂ y =
      if 0 < y then ∑' j : ℕ, ∑' i : ℕ, ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j else 0 := by rfl

/-- Evaluation of `ricianProductPDFSeries` on the positive half-line $y > 0$. -/
theorem ricianProductPDFSeries_of_pos {K₁ K₂ Ω₁ Ω₂ y : ℝ} (hy : 0 < y) :
    ricianProductPDFSeries K₁ K₂ Ω₁ Ω₂ y =
      ∑' j : ℕ, ∑' i : ℕ, ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j := by
  rw [ricianProductPDFSeries]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- `ricianProductPDFSeries` vanishes on the nonpositive half-line $y \le 0$. -/
@[simp, grind =]
theorem ricianProductPDFSeries_of_nonpos {K₁ K₂ Ω₁ Ω₂ y : ℝ} (hy : y ≤ 0) :
    ricianProductPDFSeries K₁ K₂ Ω₁ Ω₂ y = 0 := by
  rw [ricianProductPDFSeries]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)

/-- Exact probability density function $f_{x_i}(y) = \frac{y}{\hat{\rho}^2} K_0(y / \hat{\rho})$
of the product of two independent Rayleigh channel envelopes with product scale $\hat{\rho} > 0$ on
$(0, \infty)$ (and $0$ for $y \le 0$). -/
def rayleighProductPDF (ρ_hat y : ℝ) : ℝ :=
  if 0 < y then (y / ρ_hat ^ 2) * Real.besselK 0 (y / ρ_hat) else 0

/-- Definitional expansion of `rayleighProductPDF`. -/
theorem rayleighProductPDF_def (ρ_hat y : ℝ) :
    rayleighProductPDF ρ_hat y =
      if 0 < y then (y / ρ_hat ^ 2) * Real.besselK 0 (y / ρ_hat) else 0 := by rfl

/-- Evaluation of `rayleighProductPDF` on the positive half-line $y > 0$. -/
theorem rayleighProductPDF_of_pos {ρ_hat y : ℝ} (hy : 0 < y) :
    rayleighProductPDF ρ_hat y = (y / ρ_hat ^ 2) * Real.besselK 0 (y / ρ_hat) := by
  rw [rayleighProductPDF]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- `rayleighProductPDF` vanishes on the nonpositive half-line $y \le 0$. -/
@[simp, grind =]
theorem rayleighProductPDF_of_nonpos {ρ_hat y : ℝ} (hy : y ≤ 0) :
    rayleighProductPDF ρ_hat y = 0 := by
  rw [rayleighProductPDF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)

/-- For $\hat{\rho} > 0$ and $y > 0$, `rayleighProductPDF ρ_hat y` is strictly positive. -/
theorem rayleighProductPDF_pos {ρ_hat y : ℝ} (hρ : 0 < ρ_hat) (hy : 0 < y) :
    0 < rayleighProductPDF ρ_hat y := by
  rw [rayleighProductPDF_of_pos hy]
  exact mul_pos (div_pos hy (sq_pos_of_pos hρ)) (Real.besselK_pos 0 (div_pos hy hρ))

/-- For $\hat{\rho} > 0$, `rayleighProductPDF ρ_hat` is everywhere nonnegative. -/
theorem rayleighProductPDF_nonneg {ρ_hat : ℝ} (hρ : 0 < ρ_hat) (y : ℝ) :
    0 ≤ rayleighProductPDF ρ_hat y := by
  rcases lt_or_ge 0 y with hy | hy
  · exact (rayleighProductPDF_pos hρ hy).le
  · rw [rayleighProductPDF_of_nonpos hy]

/-- Rayleigh reduction of the Rician product density series: when $K_1 = K_2 = 0$ and
$\Omega_1 = \Omega_2 = (2\hat{\rho})^{-1}$ with $\hat{\rho} > 0$, every term with $(i, j) \ne (0,
0)$ vanishes and `ricianProductPDFSeries` coincides with `rayleighProductPDF ρ_hat`. -/
theorem ricianProductPDFSeries_zero_eq_rayleighProductPDF {ρ_hat : ℝ} (hρ : 0 < ρ_hat) (y : ℝ) :
    ricianProductPDFSeries 0 0 (2 * ρ_hat)⁻¹ (2 * ρ_hat)⁻¹ y = rayleighProductPDF ρ_hat y := by
  rcases lt_or_ge 0 y with hy | hy
  · rw [ricianProductPDFSeries_of_pos hy, rayleighProductPDF_of_pos hy]
    have hzero_j : ∀ j : ℕ, j ≠ 0 →
        (∑' i : ℕ, ricianProductPDFTerm 0 0 (2 * ρ_hat)⁻¹ (2 * ρ_hat)⁻¹ y i j) = 0 := by
      intro j hj
      have hterm : ∀ i : ℕ, ricianProductPDFTerm 0 0 (2 * ρ_hat)⁻¹ (2 * ρ_hat)⁻¹ y i j = 0 := by
        intro i; simp [ricianProductPDFTerm, zero_pow hj]
      simp_rw [hterm, tsum_zero]
    rw [tsum_eq_single 0 hzero_j]
    have hzero_i : ∀ i : ℕ, i ≠ 0 →
        ricianProductPDFTerm 0 0 (2 * ρ_hat)⁻¹ (2 * ρ_hat)⁻¹ y i 0 = 0 := by
      intro i hi; simp [ricianProductPDFTerm, zero_pow hi]
    rw [tsum_eq_single 0 hzero_i, ricianProductPDFTerm]
    have hinv_pos : 0 < (2 * ρ_hat)⁻¹ := inv_pos.mpr (by positivity)
    have hsqrt : √((2 * ρ_hat)⁻¹ * (2 * ρ_hat)⁻¹) = (2 * ρ_hat)⁻¹ := by
      rw [← sq, Real.sqrt_sq hinv_pos.le]
    have harg : 2 * y * √((2 * ρ_hat)⁻¹ * (2 * ρ_hat)⁻¹) = y / ρ_hat := by
      rw [hsqrt]; field_simp [hρ.ne']
    have hpow_y : y ^ (-((0 + 0 + 1 : ℕ) : ℝ)) = y⁻¹ := by
      simp [Real.rpow_neg_one]
    have hpow_om : ((2 * ρ_hat)⁻¹ * (2 * ρ_hat)⁻¹) ^ (((0 + 0 + 2 : ℕ) : ℝ) / 2) =
        (2 * ρ_hat)⁻¹ * (2 * ρ_hat)⁻¹ := by
      norm_num
    rw [harg, hpow_y, hpow_om]
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.cast_one,
      one_pow, add_zero, Real.exp_zero]
    field_simp [hρ.ne', hy.ne']
    ring
  · rw [ricianProductPDFSeries_of_nonpos hy, rayleighProductPDF_of_nonpos hy]

/-! ### Part 2: General Basset–Macdonald Substitution and Mellin Convolution -/

private theorem basset_change_of_var_data {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    let c : ℝ := √(a / b)
    ((fun u : ℝ ↦ c * u ^ 2) '' Ioi 0 = Ioi 0) ∧
    InjOn (fun u : ℝ ↦ c * u ^ 2) (Ioi 0) ∧
    (∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * u) (Ioi 0) u) ∧
    EqOn
      (fun u : ℝ ↦ |2 * c * u| • ((c * u ^ 2) ^ (m - 1) *
        Real.exp (-(2 * √(a * b) / 2) * (c * u ^ 2 + (c * u ^ 2)⁻¹))))
      (fun u : ℝ ↦ (2 * c ^ m) * (u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2))))
      (Ioi 0) := by
  intro c
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hc (sq_pos_of_pos hu)
    · intro ht
      refine ⟨√(t / c), Real.sqrt_pos.mpr (div_pos ht hc), ?_⟩
      dsimp only
      rw [Real.sq_sqrt (div_pos ht hc).le, mul_div_cancel₀ _ hc.ne']
  · intro u₁ hu₁ u₂ hu₂ h
    have hsq : u₁ ^ 2 = u₂ ^ 2 := mul_left_cancel₀ hc.ne' h
    nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂]
  · intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * (2 * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul c
    convert h1.hasDerivWithinAt using 1; ring
  · intro u hu
    have hu_pos : 0 < u := hu
    have hcu_pos : 0 < 2 * c * u := by positivity
    have hca : √(a * b) * c = a := by
      dsimp only [c]
      rw [← Real.sqrt_mul (by positivity), show a * b * (a / b) = a ^ 2 by field_simp [hb.ne'],
        Real.sqrt_sq ha.le]
    have hcb : √(a * b) / c = b := by
      dsimp only [c]
      rw [← Real.sqrt_div (by positivity),
        show a * b / (a / b) = b ^ 2 by field_simp [ha.ne', hb.ne'], Real.sqrt_sq hb.le]
    have hexp : -(2 * √(a * b) / 2) * (c * u ^ 2 + (c * u ^ 2)⁻¹) = -(a * u ^ 2 + b / u ^ 2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      calc -√(a * b) * (c * u ^ 2 + (c * u ^ 2)⁻¹)
          = -((√(a * b) * c) * u ^ 2 + (√(a * b) / c) / u ^ 2) := by
            field_simp [hc.ne', hu_pos.ne']
        _ = -(a * u ^ 2 + b / u ^ 2) := by rw [hca, hcb]
    have hpow : (2 * c * u) * (c * u ^ 2) ^ (m - 1) = 2 * c ^ m * u ^ (2 * m - 1) := by
      rw [Real.mul_rpow hc.le (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
      have hc1 : c * c ^ (m - 1) = c ^ m := by
        rw [show c * c ^ (m - 1) = c ^ (1 : ℝ) * c ^ (m - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hc]; congr 1; ring
      have hu1 : u * u ^ ((2 : ℕ) * (m - 1)) = u ^ (2 * m - 1) := by
        rw [show u * u ^ ((2 : ℕ) * (m - 1)) = u ^ (1 : ℝ) * u ^ ((2 : ℕ) * (m - 1)) by
            rw [Real.rpow_one],
          ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
      calc (2 * c * u) * (c ^ (m - 1) * u ^ ((2 : ℕ) * (m - 1)))
          = 2 * (c * c ^ (m - 1)) * (u * u ^ ((2 : ℕ) * (m - 1))) := by ring
        _ = 2 * c ^ m * u ^ (2 * m - 1) := by rw [hc1, hu1]
    simp only [smul_eq_mul, abs_of_pos hcu_pos, hexp]
    rw [← mul_assoc, hpow, mul_assoc]

private theorem integrableOn_rpow_mul_exp_neg_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2))) (Ioi 0) := by
  let c : ℝ := √(a / b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hab : 0 < 2 * √(a * b) := by positivity
  obtain ⟨himg, hinj, hderiv, heq⟩ := basset_change_of_var_data ha hb m
  have hbass : IntegrableOn
      (fun t : ℝ ↦ t ^ (m - 1) * Real.exp (-(2 * √(a * b) / 2) * (t + t⁻¹))) (Ioi 0) :=
    Real.integrableOn_bassetMacdonald m hab
  rw [← himg] at hbass
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ t ^ (m - 1) * Real.exp (-(2 * √(a * b) / 2) * (t + t⁻¹)))).mp hbass
  have hscaled : IntegrableOn
      (fun u : ℝ ↦ (2 * c ^ m) * (u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2))))
      (Ioi 0) :=
    hpull.congr_fun heq measurableSet_Ioi
  have h2c : (2 * c ^ m) ≠ 0 := by positivity
  have hinv : IntegrableOn
      (fun u : ℝ ↦ (2 * c ^ m)⁻¹ * ((2 * c ^ m) *
        (u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2))))) (Ioi 0) :=
    hscaled.const_mul (2 * c ^ m)⁻¹
  refine hinv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  exact inv_mul_cancel_left₀ h2c _

private theorem integral_rpow_mul_exp_neg_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    ∫ u in Ioi (0 : ℝ), u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2)) =
      (b / a) ^ (m / 2) * Real.besselK m (2 * √(a * b)) := by
  let c : ℝ := √(a / b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hab : 0 < 2 * √(a * b) := by positivity
  obtain ⟨himg, hinj, hderiv, heq⟩ := basset_change_of_var_data ha hb m
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ t ^ (m - 1) * Real.exp (-(2 * √(a * b) / 2) * (t + t⁻¹)))
  rw [himg] at hjac
  have hK : Real.besselK m (2 * √(a * b)) =
      c ^ m * ∫ u in Ioi (0 : ℝ), u ^ (2 * m - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2)) := by
    rw [Real.besselK_eq_basset_integral m hab, hjac,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
    ring
  have hcm : (b / a) ^ (m / 2) = (c ^ m)⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos ha hb).le, ← Real.rpow_neg (div_pos ha hb).le,
      show b / a = (a / b)⁻¹ from (inv_div a b).symm, Real.inv_rpow (div_pos ha hb).le,
      ← Real.rpow_neg (div_pos ha hb).le]
    congr 1; ring
  have hcm_ne : c ^ m ≠ 0 := (Real.rpow_pos_of_pos hc m).ne'
  rw [hK, hcm, inv_mul_cancel_left₀ hcm_ne]

private theorem map_mul_eq_withDensity_mellin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : Ω → ℝ} {fα fβ : ℝ → ℝ≥0∞}
    (hfα : Measurable fα) (hfβ : Measurable fβ)
    (hfα0 : ∀ u ≤ 0, fα u = 0) (hfβ0 : ∀ v ≤ 0, fβ v = 0)
    (hα_meas : AEMeasurable α P) (hβ_meas : AEMeasurable β P)
    (hind : IndepFun α β P)
    (hα_law : P.map α = volume.withDensity fα)
    (hβ_law : P.map β = volume.withDensity fβ) :
    P.map (fun ω ↦ α ω * β ω) =
      volume.withDensity (fun y ↦
        if 0 < y then ∫⁻ u in Ioi (0 : ℝ), fα u * fβ (y / u) * ENNReal.ofReal u⁻¹ else 0) := by
  have hprod : P.map (fun ω ↦ (α ω, β ω)) = (P.map α).prod (P.map β) :=
    (indepFun_iff_map_prod_eq_prod_map_map hα_meas hβ_meas).mp hind
  have hα_prob : IsProbabilityMeasure (P.map α) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hα_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hβ_prob : IsProbabilityMeasure (P.map β) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hβ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hα_sfin : SigmaFinite (volume.withDensity fα) := hα_law ▸ inferInstance
  have hβ_sfin : SigmaFinite (volume.withDensity fβ) := hβ_law ▸ inferInstance
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iic 0) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1
  ext s hs
  have hmul_aem : AEMeasurable (fun ω ↦ α ω * β ω) P := hα_meas.mul hβ_meas
  rw [withDensity_apply _ hs, Measure.map_apply_of_aemeasurable hmul_aem hs]
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  have hpre_eq : (fun ω ↦ α ω * β ω) ⁻¹' s =
      (fun ω ↦ (α ω, β ω)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := rfl
  rw [hpre_eq, ← Measure.map_apply_of_aemeasurable (hα_meas.prodMk hβ_meas) (hmul_meas hs),
    hprod, hα_law, hβ_law]
  let g : ℝ × ℝ → ℝ≥0∞ := ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s).indicator 1
  have hg_meas : Measurable g := measurable_const.indicator (hmul_meas hs)
  have h1 : ((volume.withDensity fα).prod (volume.withDensity fβ))
        ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) =
      ∫⁻ u, ∫⁻ v, g (u, v) ∂(volume.withDensity fβ) ∂(volume.withDensity fα) := by
    rw [← lintegral_indicator_one (hmul_meas hs), lintegral_prod g hg_meas.aemeasurable]
  rw [h1]
  have hinner : ∀ u : ℝ,
      ∫⁻ v, g (u, v) ∂(volume.withDensity fβ) = ∫⁻ v in Ioi (0 : ℝ), fβ v * g (u, v) := by
    intro u
    have hgu : Measurable (fun v : ℝ ↦ g (u, v)) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hfβ hgu,
      ← setLIntegral_univ, ← Ioi_union_Iic (a := (0 : ℝ)),
      lintegral_union measurableSet_Iic hdisj]
    have hzero : ∫⁻ v in Iic (0 : ℝ), fβ v * g (u, v) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iic fun v hv ↦ ?_
      simp [hfβ0 v hv]
    simp only [Pi.mul_apply]
    rw [hzero, add_zero]
  simp_rw [hinner]
  have houter_meas : Measurable (fun u : ℝ ↦ ∫⁻ v in Ioi (0 : ℝ), fβ v * g (u, v)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      ((hfβ.comp measurable_snd).mul hg_meas)
  rw [lintegral_withDensity_eq_lintegral_mul _ hfα houter_meas,
    ← setLIntegral_univ, ← Ioi_union_Iic (a := (0 : ℝ)),
    lintegral_union measurableSet_Iic hdisj]
  have houter_zero :
      ∫⁻ u in Iic (0 : ℝ), fα u * (∫⁻ v in Ioi (0 : ℝ), fβ v * g (u, v)) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic fun u hu ↦ ?_
    simp [hfα0 u hu]
  simp only [Pi.mul_apply]
  rw [houter_zero, add_zero]
  have hsub : ∀ u ∈ Ioi (0 : ℝ),
      fα u * (∫⁻ v in Ioi (0 : ℝ), fβ v * g (u, v)) =
        ∫⁻ y in Ioi (0 : ℝ), s.indicator 1 y * (fα u * fβ (y / u) * ENNReal.ofReal u⁻¹) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have himg : (fun v : ℝ ↦ u * v) '' Ioi 0 = Ioi 0 := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; exact mul_pos hu_pos hv
      · intro hy; exact ⟨y / u, div_pos hy hu_pos, mul_div_cancel₀ y hu_pos.ne'⟩
    have hinj : InjOn (fun v : ℝ ↦ u * v) (Ioi 0) :=
      fun v₁ _ v₂ _ h ↦ mul_left_cancel₀ hu_pos.ne' h
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ u * x) u (Ioi 0) v := by
      intro v _
      simpa using ((hasDerivAt_id v).const_mul u).hasDerivWithinAt
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun y : ℝ ↦ s.indicator 1 y * (fβ (y / u) * ENNReal.ofReal u⁻¹))
    rw [himg] at hjac
    have hstep :
        ∫⁻ v in Ioi (0 : ℝ), fβ v * g (u, v) =
          ∫⁻ y in Ioi (0 : ℝ), s.indicator 1 y * (fβ (y / u) * ENNReal.ofReal u⁻¹) := by
      rw [hjac]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [abs_of_pos hu_pos, mul_div_cancel_left₀ v hu_pos.ne']
      have hind_eq : g (u, v) = s.indicator 1 (u * v) := by
        simp only [g, Set.indicator, Set.mem_preimage]
        rfl
      rw [hind_eq]
      have hmul_inv : ENNReal.ofReal u * ENNReal.ofReal u⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hu_pos.le, mul_inv_cancel₀ hu_pos.ne', ENNReal.ofReal_one]
      calc fβ v * s.indicator 1 (u * v)
          = 1 * (s.indicator 1 (u * v) * fβ v) := by ring
        _ = (ENNReal.ofReal u * ENNReal.ofReal u⁻¹) * (s.indicator 1 (u * v) * fβ v) := by
          rw [hmul_inv]
        _ = ENNReal.ofReal u * (s.indicator 1 (u * v) * (fβ v * ENNReal.ofReal u⁻¹)) := by ring
    have hstep_meas : Measurable (fun y : ℝ ↦
        s.indicator (1 : ℝ → ℝ≥0∞) y * (fβ (y / u) * ENNReal.ofReal u⁻¹)) :=
      (measurable_const.indicator hs).mul
        ((hfβ.comp (measurable_id.div_const u)).mul measurable_const)
    rw [hstep, ← lintegral_const_mul (fα u) hstep_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hsub]
  have hton_meas : Measurable (fun p : ℝ × ℝ ↦
      s.indicator 1 p.2 * (fα p.1 * fβ (p.2 / p.1) * ENNReal.ofReal p.1⁻¹)) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hs).comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ ↦ fα p.1) := hfα.comp measurable_fst
    have h3 : Measurable (fun p : ℝ × ℝ ↦ fβ (p.2 / p.1)) :=
      hfβ.comp (measurable_snd.div measurable_fst)
    have h4 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1⁻¹) :=
      ENNReal.measurable_ofReal.comp measurable_fst.inv
    exact h1.mul ((h2.mul h3).mul h4)
  rw [lintegral_lintegral_swap hton_meas.aemeasurable]
  have hrhs :
      ∫⁻ y in s, (if 0 < y then
        ∫⁻ u in Ioi (0 : ℝ), fα u * fβ (y / u) * ENNReal.ofReal u⁻¹ else 0) =
      ∫⁻ y in Ioi (0 : ℝ),
        ∫⁻ u in Ioi (0 : ℝ), s.indicator 1 y * (fα u * fβ (y / u) * ENNReal.ofReal u⁻¹) := by
    rw [← lintegral_indicator hs, ← setLIntegral_univ, ← Ioi_union_Iic (a := (0 : ℝ)),
      lintegral_union measurableSet_Iic hdisj]
    have hzero : ∫⁻ y in Iic (0 : ℝ),
        s.indicator (fun y ↦ if 0 < y then
          ∫⁻ u in Ioi (0 : ℝ), fα u * fβ (y / u) * ENNReal.ofReal u⁻¹ else 0) y = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iic fun y hy ↦ ?_
      have hnot : ¬ 0 < y := not_lt.mpr hy
      by_cases hys : y ∈ s <;> simp [Set.indicator, hys, hnot]
    rw [hzero, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    by_cases hys : y ∈ s
    · simp [Set.indicator, hys, hy_pos]
    · simp [Set.indicator, hys]
  exact hrhs.symm

/-! ### Part 3: Equation (18) — Rayleigh Product PDF and Pushforward Law -/

/-- Mellin-convolution derivation of the Rayleigh product density: for $\rho_1, \rho_2, y > 0$,
$$\int_0^\infty f_{\mathrm{Ray}}(\rho_1^2; u)\, f_{\mathrm{Ray}}(\rho_2^2; y/u)\,
  \frac{\mathrm{d}u}{u} = \frac{y}{(\rho_1\rho_2)^2} K_0\!\left(\frac{y}{\rho_1\rho_2}\right).$$ -/
theorem integral_rayleigh_mellin_eq_rayleighProductPDF {ρ₁ ρ₂ y : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hy : 0 < y) :
    ∫ u in Ioi (0 : ℝ),
      rayleighPDF (ρ₁ ^ 2) u * rayleighPDF (ρ₂ ^ 2) (y / u) / u =
      rayleighProductPDF (ρ₁ * ρ₂) y := by
  let a : ℝ := (2 * ρ₁ ^ 2)⁻¹
  let b : ℝ := y ^ 2 / (2 * ρ₂ ^ 2)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hcongr :
      ∫ u in Ioi (0 : ℝ), rayleighPDF (ρ₁ ^ 2) u * rayleighPDF (ρ₂ ^ 2) (y / u) / u =
      ∫ u in Ioi (0 : ℝ), (y / (ρ₁ * ρ₂) ^ 2) *
        (u ^ (2 * (0 : ℝ) - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    rw [rayleighPDF_of_pos hu_pos, rayleighPDF_of_pos (div_pos hy hu_pos)]
    have hexp : Real.exp (-(u ^ 2 / (2 * ρ₁ ^ 2))) *
        Real.exp (-((y / u) ^ 2 / (2 * ρ₂ ^ 2))) =
        Real.exp (-(a * u ^ 2 + b / u ^ 2)) := by
      rw [← Real.exp_add]; congr 1
      dsimp only [a, b]; field_simp [hρ₁.ne', hρ₂.ne', hu_pos.ne']; ring
    have hu_inv : u ^ (2 * (0 : ℝ) - 1) = u⁻¹ := by simp [Real.rpow_neg_one]
    rw [hu_inv, ← hexp]
    field_simp [hρ₁.ne', hρ₂.ne', hu_pos.ne']
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_add_div ha hb 0,
    rayleighProductPDF_of_pos hy]
  have hsqrt : 2 * √(a * b) = y / (ρ₁ * ρ₂) := by
    dsimp only [a, b]
    rw [show (2 * ρ₁ ^ 2)⁻¹ * (y ^ 2 / (2 * ρ₂ ^ 2)) = (y / (2 * ρ₁ * ρ₂)) ^ 2 by
      field_simp [hρ₁.ne', hρ₂.ne'], Real.sqrt_sq (by positivity)]
    field_simp [hρ₁.ne', hρ₂.ne']
  rw [hsqrt, zero_div, Real.rpow_zero, one_mul]

/-- Exact pushforward law of the product of two independent Rayleigh random variables: if
$\alpha \sim \chi(2, \rho_1)$ and $\beta \sim \chi(2, \rho_2)$ are independent with
$\rho_1, \rho_2 > 0$, then $\alpha \beta$ has density `rayleighProductPDF (ρ₁ * ρ₂)` with respect
to Lebesgue measure. -/
theorem map_mul_chiMeasure_two_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hind : IndepFun α β P)
    (hα : HasLaw α (TauCeti.Probability.chiMeasure 2 ρ₁) P)
    (hβ : HasLaw β (TauCeti.Probability.chiMeasure 2 ρ₂) P) :
    P.map (fun ω ↦ α ω * β ω) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (rayleighProductPDF (ρ₁ * ρ₂) y)) := by
  have hprob_chi₁ : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 2 ρ₁) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) hρ₁
  have hprobP : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := α),
      ← Measure.map_apply_of_aemeasurable hα.aemeasurable MeasurableSet.univ,
      hα.map_eq, measure_univ]⟩
  have hα_law : P.map α = volume.withDensity (TauCeti.Probability.chiPDF 2 ρ₁) := by
    rw [hα.map_eq, TauCeti.Probability.chiMeasure_eq_withDensity (by norm_num)]
  have hβ_law : P.map β = volume.withDensity (TauCeti.Probability.chiPDF 2 ρ₂) := by
    rw [hβ.map_eq, TauCeti.Probability.chiMeasure_eq_withDensity (by norm_num)]
  have hchi_meas (ρ : ℝ) : Measurable (TauCeti.Probability.chiPDF 2 ρ) := by
    have heq : TauCeti.Probability.chiPDF 2 ρ =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal 2 ρ x) :=
      funext fun x ↦ by
        rw [← TauCeti.Probability.noncentralChiPDF_zero_noncentrality,
          TauCeti.Probability.noncentralChiPDF_eq_ofReal,
          TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (TauCeti.Probability.measurable_chiPDFReal 2 ρ)
  have hchi0 (ρ : ℝ) : ∀ u ≤ 0, TauCeti.Probability.chiPDF 2 ρ u = 0 := fun u hu ↦ by
    rw [← TauCeti.Probability.noncentralChiPDF_zero_noncentrality,
      TauCeti.Probability.noncentralChiPDF_of_nonpos hu]
  rw [map_mul_eq_withDensity_mellin (hchi_meas ρ₁) (hchi_meas ρ₂) (hchi0 ρ₁) (hchi0 ρ₂)
    hα.aemeasurable hβ.aemeasurable hind hα_law hβ_law]
  congr 1; funext y
  rcases lt_or_ge 0 y with hy | hy
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    let a : ℝ := (2 * ρ₁ ^ 2)⁻¹
    let b : ℝ := y ^ 2 / (2 * ρ₂ ^ 2)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hint_core : IntegrableOn
        (fun u : ℝ ↦ rayleighPDF (ρ₁ ^ 2) u * rayleighPDF (ρ₂ ^ 2) (y / u) / u) (Ioi 0) := by
      have hbass : IntegrableOn
          (fun u : ℝ ↦ (y / (ρ₁ * ρ₂) ^ 2) *
            (u ^ (2 * (0 : ℝ) - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_add_div ha hb 0).const_mul (y / (ρ₁ * ρ₂) ^ 2)
      refine hbass.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hu
      rw [rayleighPDF_of_pos hu_pos, rayleighPDF_of_pos (div_pos hy hu_pos)]
      have hexp : Real.exp (-(u ^ 2 / (2 * ρ₁ ^ 2))) *
          Real.exp (-((y / u) ^ 2 / (2 * ρ₂ ^ 2))) =
          Real.exp (-(a * u ^ 2 + b / u ^ 2)) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [a, b]; field_simp [hρ₁.ne', hρ₂.ne', hu_pos.ne']; ring
      have hu_inv : u ^ (2 * (0 : ℝ) - 1) = u⁻¹ := by simp [Real.rpow_neg_one]
      dsimp only
      rw [hu_inv, ← hexp]; field_simp [hρ₁.ne', hρ₂.ne', hu_pos.ne']
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun u : ℝ ↦ rayleighPDF (ρ₁ ^ 2) u * rayleighPDF (ρ₂ ^ 2) (y / u) / u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [rayleighPDF_of_pos hu_pos, rayleighPDF_of_pos (div_pos hy hu_pos)]
      positivity
    have hlint :
        ∫⁻ u in Ioi (0 : ℝ),
          TauCeti.Probability.chiPDF 2 ρ₁ u *
            TauCeti.Probability.chiPDF 2 ρ₂ (y / u) * ENNReal.ofReal u⁻¹ =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (rayleighPDF (ρ₁ ^ 2) u * rayleighPDF (ρ₂ ^ 2) (y / u) / u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have h1 : TauCeti.Probability.chiPDF 2 ρ₁ u = ENNReal.ofReal (rayleighPDF (ρ₁ ^ 2) u) := by
        rw [← TauCeti.Probability.noncentralChiPDF_zero_noncentrality,
          TauCeti.Probability.noncentralChiPDF_eq_ofReal,
          TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality,
          rayleighPDF_eq_chiPDFReal hρ₁ hu_pos]
      have h2 : TauCeti.Probability.chiPDF 2 ρ₂ (y / u) =
          ENNReal.ofReal (rayleighPDF (ρ₂ ^ 2) (y / u)) := by
        rw [← TauCeti.Probability.noncentralChiPDF_zero_noncentrality,
          TauCeti.Probability.noncentralChiPDF_eq_ofReal,
          TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality,
          rayleighPDF_eq_chiPDFReal hρ₂ (div_pos hy hu_pos)]
      have hr1 : 0 ≤ rayleighPDF (ρ₁ ^ 2) u := by rw [rayleighPDF_of_pos hu_pos]; positivity
      have hr2 : 0 ≤ rayleighPDF (ρ₂ ^ 2) (y / u) := by
        rw [rayleighPDF_of_pos (div_pos hy hu_pos)]; positivity
      rw [h1, h2, ← ENNReal.ofReal_mul hr1, ← ENNReal.ofReal_mul (mul_nonneg hr1 hr2),
        ← div_eq_mul_inv]
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_core hnn,
      integral_rayleigh_mellin_eq_rayleighProductPDF hρ₁ hρ₂ hy]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy), rayleighProductPDF_of_nonpos hy,
      ENNReal.ofReal_zero]

/-- Unit normalization of the Rayleigh product density on $(0, \infty)$: for every $\hat{\rho} > 0$,
$$\int_0^\infty \frac{y}{\hat{\rho}^2} K_0\!\left(\frac{y}{\hat{\rho}}\right) \mathrm{d}y = 1.$$ -/
theorem integral_rayleighProductPDF_Ioi_eq_one {ρ_hat : ℝ} (hρ : 0 < ρ_hat) :
    ∫ y in Ioi (0 : ℝ), rayleighProductPDF ρ_hat y = 1 := by
  let μ₁ := TauCeti.Probability.chiMeasure 2 ρ_hat
  let μ₂ := TauCeti.Probability.chiMeasure 2 1
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) hρ
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) zero_lt_one
  let P := μ₁.prod μ₂
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ₁ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod, measure_univ]⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ₂ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod, measure_univ]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ]
  have hlaw := map_mul_chiMeasure_two_eq_withDensity hρ zero_lt_one hind hfst hsnd
  rw [mul_one] at hlaw
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iic 0) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1
  have hlint_one : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (rayleighProductPDF ρ_hat y) = 1 := by
    have huniv : ∫⁻ y, ENNReal.ofReal (rayleighProductPDF ρ_hat y) = 1 := by
      have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hlaw
      have hmap_u : (P.map (fun ω : ℝ × ℝ ↦ ω.1 * ω.2)) Set.univ = 1 := by
        rw [Measure.map_apply
          (show Measurable (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) from measurable_fst.mul measurable_snd)
          MeasurableSet.univ, Set.preimage_univ, measure_univ]
      rw [hmap_u, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      exact h1.symm
    have hsplit : ∫⁻ y, ENNReal.ofReal (rayleighProductPDF ρ_hat y) =
        (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (rayleighProductPDF ρ_hat y)) +
        (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (rayleighProductPDF ρ_hat y)) := by
      rw [← setLIntegral_univ, ← Ioi_union_Iic (a := (0 : ℝ)),
        lintegral_union measurableSet_Iic hdisj]
    have hzero : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (rayleighProductPDF ρ_hat y) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iic fun y hy ↦ ?_
      simp [rayleighProductPDF_of_nonpos hy]
    rw [hsplit, hzero, add_zero] at huniv
    exact huniv
  have hcont : ContinuousOn (fun y : ℝ ↦ (y / ρ_hat ^ 2) * Real.besselK 0 (y / ρ_hat)) (Ioi 0) := by
    have h1 : ContinuousOn (fun y : ℝ ↦ y / ρ_hat ^ 2) (Ioi 0) :=
      (continuous_id.div_const _).continuousOn
    have h2 : ContinuousOn (fun y : ℝ ↦ Real.besselK 0 (y / ρ_hat)) (Ioi 0) :=
      (Real.contDiffOn_besselK_Ioi 0).continuousOn.comp
        (continuous_id.div_const _).continuousOn fun y hy ↦ div_pos hy hρ
    exact h1.mul h2
  have haesm : AEStronglyMeasurable (rayleighProductPDF ρ_hat) (volume.restrict (Ioi 0)) := by
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (rayleighProductPDF_of_pos hy).symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (rayleighProductPDF_nonneg hρ)) haesm,
    hlint_one, ENNReal.toReal_one]

/-! ### Part 4: Equation (10) — Rician Product PDF Series and Pushforward Law -/

private theorem besselI_zero_le_exp_abs (x : ℝ) : Real.besselI 0 x ≤ Real.exp |x| := by
  have hI0 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) =
      2 * Real.pi * Real.besselI 0 x := by
    simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using
      Real.integral_exp_mul_cos_mul_cos x 0
  have hle : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, Real.exp |x| := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ ?_
    apply Real.exp_le_exp.mpr
    calc x * Real.cos θ ≤ |x * Real.cos θ| := le_abs_self _
      _ = |x| * |Real.cos θ| := abs_mul x (Real.cos θ)
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg x)
      _ = |x| := mul_one _
  have hconst : ∫ θ in (-Real.pi)..Real.pi, Real.exp |x| = 2 * Real.pi * Real.exp |x| := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hI0, hconst] at hle
  exact le_of_mul_le_mul_left hle (by positivity : 0 < 2 * Real.pi)

private theorem ricianPDF_le_exp_half {K s u : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hu : 0 < u) :
    ricianPDF s (s * √(2 * K)) u ≤
      (u / s ^ 2) * Real.exp K * Real.exp (-(u ^ 2 / (4 * s ^ 2))) := by
  rw [ricianPDF_of_pos hu]
  have harg_nn : 0 ≤ u * (s * √(2 * K)) / s ^ 2 := by positivity
  have hI := besselI_zero_le_exp_abs (u * (s * √(2 * K)) / s ^ 2)
  rw [abs_of_nonneg harg_nn] at hI
  have hmul : (u / s ^ 2) * Real.exp (-(u ^ 2 + (s * √(2 * K)) ^ 2) / (2 * s ^ 2)) *
      Real.besselI 0 (u * (s * √(2 * K)) / s ^ 2) ≤
      (u / s ^ 2) * Real.exp (-(u ^ 2 + (s * √(2 * K)) ^ 2) / (2 * s ^ 2)) *
      Real.exp (u * (s * √(2 * K)) / s ^ 2) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  refine hmul.trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq_A : (s * √(2 * K)) ^ 2 = 2 * K * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq_A]
  have hcs' : u * √(2 * K) / s ≤ u ^ 2 / (4 * s ^ 2) + 2 * K := by
    have h0 : 0 ≤ (u / (2 * s) - √(2 * K)) ^ 2 := sq_nonneg _
    have h1 : (u / (2 * s) - √(2 * K)) ^ 2 = u ^ 2 / (4 * s ^ 2) - u * √(2 * K) / s + 2 * K := by
      rw [sub_sq, Real.sq_sqrt (by positivity)]; field_simp [hs.ne']; ring
    linarith
  have heq1 : -(u ^ 2 + 2 * K * s ^ 2) / (2 * s ^ 2) + u * (s * √(2 * K)) / s ^ 2 =
      -2 * (u ^ 2 / (4 * s ^ 2)) - K + u * √(2 * K) / s := by
    field_simp [hs.ne']; ring
  rw [heq1]; linarith

private theorem integrableOn_rician_mellin {K₁ K₂ s₁ s₂ y : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy : 0 < y) :
    IntegrableOn
      (fun u : ℝ ↦ ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u)
      (Ioi 0) := by
  let a : ℝ := (4 * s₁ ^ 2)⁻¹
  let b : ℝ := y ^ 2 / (4 * s₂ ^ 2)
  let C : ℝ := (y / (s₁ ^ 2 * s₂ ^ 2)) * Real.exp (K₁ + K₂)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hdom : IntegrableOn
      (fun u : ℝ ↦ C * (u ^ (2 * (0 : ℝ) - 1) * Real.exp (-(a * u ^ 2 + b / u ^ 2)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_add_div ha hb 0).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u)
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn
        (fun u : ℝ ↦ ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u)
        (Ioi 0) := by
      have h1 : ContinuousOn (ricianPDF s₁ (s₁ * √(2 * K₁))) (Ioi 0) := by
        refine (TauCeti.Probability.continuousOn_noncentralChiPDFReal 2
          ((s₁ * √(2 * K₁)).toNNReal / s₁.toNNReal) s₁).congr fun u hu ↦ ?_
        exact ricianPDF_eq_noncentralChiPDFReal hs₁ (by positivity) hu
      have h2 : ContinuousOn (fun u : ℝ ↦ ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u)) (Ioi 0) := by
        have h2' : ContinuousOn (ricianPDF s₂ (s₂ * √(2 * K₂))) (Ioi 0) := by
          refine (TauCeti.Probability.continuousOn_noncentralChiPDFReal 2
            ((s₂ * √(2 * K₂)).toNNReal / s₂.toNNReal) s₂).congr fun u hu ↦ ?_
          exact ricianPDF_eq_noncentralChiPDFReal hs₂ (by positivity) hu
        exact h2'.comp (continuousOn_const.div continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne')
          fun u hu ↦ div_pos hy hu
      exact (h1.mul h2).div continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hu
  have hnn1 : 0 ≤ ricianPDF s₁ (s₁ * √(2 * K₁)) u := ricianPDF_nonneg hs₁ (by positivity) u
  have hnn2 : 0 ≤ ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) :=
    ricianPDF_nonneg hs₂ (by positivity) (y / u)
  rw [Real.norm_of_nonneg (by positivity)]
  have hb1 := ricianPDF_le_exp_half hK₁ hs₁ hu_pos
  have hb2 := ricianPDF_le_exp_half hK₂ hs₂ (div_pos hy hu_pos)
  have hprod_le : ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u ≤
      ((u / s₁ ^ 2) * Real.exp K₁ * Real.exp (-(u ^ 2 / (4 * s₁ ^ 2)))) *
      (((y / u) / s₂ ^ 2) * Real.exp K₂ * Real.exp (-((y / u) ^ 2 / (4 * s₂ ^ 2)))) / u :=
    div_le_div_of_nonneg_right (mul_le_mul hb1 hb2 hnn2 (by positivity)) hu_pos.le
  refine hprod_le.trans_eq ?_
  have hu_inv : u ^ (2 * (0 : ℝ) - 1) = u⁻¹ := by simp [Real.rpow_neg_one]
  have hexp1 : Real.exp K₁ * Real.exp K₂ = Real.exp (K₁ + K₂) := (Real.exp_add K₁ K₂).symm
  have hexp2 : Real.exp (-(u ^ 2 / (4 * s₁ ^ 2))) * Real.exp (-((y / u) ^ 2 / (4 * s₂ ^ 2))) =
      Real.exp (-(a * u ^ 2 + b / u ^ 2)) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [a, b]; field_simp [hs₁.ne', hs₂.ne', hu_pos.ne']; ring
  rw [hu_inv]
  dsimp only [C]
  rw [← hexp1, ← hexp2]
  field_simp [hs₁.ne', hs₂.ne', hu_pos.ne']

private theorem ricianProductPDFTerm_nonneg {K₁ K₂ Ω₁ Ω₂ y : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) (hy : 0 < y) (i j : ℕ) :
    0 ≤ ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j := by
  rw [ricianProductPDFTerm]
  have h1 : 0 < (Ω₁ * Ω₂) ^ (((i + j + 2 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos hΩ₁ hΩ₂) _
  have h2 : 0 < Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂)) :=
    Real.besselK_pos _ (by positivity)
  have h3 : 0 < y ^ (-((i + j + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hy _
  have h4 : (0 : ℝ) < (i.factorial : ℝ) ^ 2 := by positivity
  have h5 : (0 : ℝ) < (j.factorial : ℝ) ^ 2 := by positivity
  have h6 : 0 < Real.exp (K₁ + K₂) := Real.exp_pos _
  positivity

private theorem integral_rician_term_eq {K₁ K₂ s₁ s₂ y : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy : 0 < y) (i j : ℕ) :
    let Ω₁ : ℝ := (2 * s₁ ^ 2)⁻¹
    let Ω₂ : ℝ := (2 * s₂ ^ 2)⁻¹
    ∫ u in Ioi (0 : ℝ),
      ((4 * Ω₁ * Ω₂ * y * K₁ ^ j * K₂ ^ i * Ω₁ ^ j * Ω₂ ^ i * y ^ (2 * i)) /
        (((j.factorial : ℝ) ^ 2) * ((i.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂))) *
      (u ^ (2 * ((j : ℝ) - (i : ℝ)) - 1) * Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2))) =
      ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j := by
  intro Ω₁ Ω₂
  have hΩ₁ : 0 < Ω₁ := by positivity
  have hΩ₂ : 0 < Ω₂ := by positivity
  have hb : 0 < Ω₂ * y ^ 2 := by positivity
  rw [integral_const_mul, integral_rpow_mul_exp_neg_add_div hΩ₁ hb ((j : ℝ) - (i : ℝ)),
    ricianProductPDFTerm]
  have harg : 2 * √(Ω₁ * (Ω₂ * y ^ 2)) = 2 * y * √(Ω₁ * Ω₂) := by
    rw [show Ω₁ * (Ω₂ * y ^ 2) = (Ω₁ * Ω₂) * y ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le]
    ring
  rw [harg]
  have hba : (Ω₂ * y ^ 2 / Ω₁) ^ (((j : ℝ) - (i : ℝ)) / 2) =
      Ω₂ ^ (((j : ℝ) - (i : ℝ)) / 2) * Ω₁ ^ (((i : ℝ) - (j : ℝ)) / 2) *
        y ^ ((j : ℝ) - (i : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hΩ₁.le),
      Real.mul_rpow hΩ₂.le (sq_nonneg y), Real.inv_rpow hΩ₁.le,
      ← Real.rpow_neg hΩ₁.le, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]
    have hex1 : -(((j : ℝ) - (i : ℝ)) / 2) = ((i : ℝ) - (j : ℝ)) / 2 := by ring
    have hex2 : (2 : ℕ) * (((j : ℝ) - (i : ℝ)) / 2) = (j : ℝ) - (i : ℝ) := by push_cast; ring
    rw [hex1, hex2]; ring
  rw [hba]
  have hΩ₁_pow : Ω₁ * Ω₁ ^ j * Ω₁ ^ (((i : ℝ) - (j : ℝ)) / 2) =
      Ω₁ ^ (((i + j + 2 : ℕ) : ℝ) / 2) := by
    rw [← pow_succ', ← Real.rpow_natCast Ω₁ (j + 1), ← Real.rpow_add hΩ₁]
    congr 1; push_cast; ring
  have hΩ₂_pow : Ω₂ * Ω₂ ^ i * Ω₂ ^ (((j : ℝ) - (i : ℝ)) / 2) =
      Ω₂ ^ (((i + j + 2 : ℕ) : ℝ) / 2) := by
    rw [← pow_succ', ← Real.rpow_natCast Ω₂ (i + 1), ← Real.rpow_add hΩ₂]
    congr 1; push_cast; ring
  have hΩ_prod : (Ω₁ * Ω₂) ^ (((i + j + 2 : ℕ) : ℝ) / 2) =
      Ω₁ ^ (((i + j + 2 : ℕ) : ℝ) / 2) * Ω₂ ^ (((i + j + 2 : ℕ) : ℝ) / 2) :=
    Real.mul_rpow hΩ₁.le hΩ₂.le
  have hy_pow : y * y ^ (2 * i) * y ^ ((j : ℝ) - (i : ℝ)) =
      (y ^ (-((i + j + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← pow_succ', ← Real.rpow_natCast y (2 * i + 1), ← Real.rpow_add hy,
      ← Real.rpow_neg hy.le]
    congr 1; push_cast; ring
  have hy_ne : y ^ (-((i + j + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hfac_i : ((i.factorial : ℝ) ^ 2) ≠ 0 := by positivity
  have hfac_j : ((j.factorial : ℝ) ^ 2) ≠ 0 := by positivity
  have hexp_ne : Real.exp (K₁ + K₂) ≠ 0 := (Real.exp_pos _).ne'
  have hy_mul : y * y ^ (2 * i) * y ^ ((j : ℝ) - (i : ℝ)) * y ^ (-((i + j + 1 : ℕ) : ℝ)) = 1 := by
    rw [hy_pow, inv_mul_cancel₀ hy_ne]
  rw [hΩ_prod, ← hΩ₁_pow, ← hΩ₂_pow]
  have hden1 : ((j.factorial : ℝ) ^ 2) * ((i.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂) ≠ 0 := by
    positivity
  have hden2 : y ^ (-((i + j + 1 : ℕ) : ℝ)) * ((i.factorial : ℝ) ^ 2) *
      ((j.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
  calc
    4 * Ω₁ * Ω₂ * y * K₁ ^ j * K₂ ^ i * Ω₁ ^ j * Ω₂ ^ i * y ^ (2 * i) *
        (Ω₂ ^ (((j : ℝ) - (i : ℝ)) / 2) * Ω₁ ^ (((i : ℝ) - (j : ℝ)) / 2) *
          y ^ ((j : ℝ) - (i : ℝ)) * Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂))) *
        (y ^ (-((i + j + 1 : ℕ) : ℝ)) * ((i.factorial : ℝ) ^ 2) *
          ((j.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂))
      = 4 * K₂ ^ i * K₁ ^ j *
          (Ω₁ * Ω₁ ^ j * Ω₁ ^ (((i : ℝ) - (j : ℝ)) / 2)) *
          (Ω₂ * Ω₂ ^ i * Ω₂ ^ (((j : ℝ) - (i : ℝ)) / 2)) *
          Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂)) *
          (((j.factorial : ℝ) ^ 2) * ((i.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂)) *
          (y * y ^ (2 * i) * y ^ ((j : ℝ) - (i : ℝ)) * y ^ (-((i + j + 1 : ℕ) : ℝ))) := by ring
    _ = 4 * K₂ ^ i * K₁ ^ j *
          (Ω₁ * Ω₁ ^ j * Ω₁ ^ (((i : ℝ) - (j : ℝ)) / 2) *
            (Ω₂ * Ω₂ ^ i * Ω₂ ^ (((j : ℝ) - (i : ℝ)) / 2))) *
          Real.besselK ((j : ℝ) - (i : ℝ)) (2 * y * √(Ω₁ * Ω₂)) *
          (((j.factorial : ℝ) ^ 2) * ((i.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂)) := by
        rw [hy_mul, mul_one]; ring

private theorem lintegral_rician_mellin_eq_ofReal_series {K₁ K₂ s₁ s₂ y : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy : 0 < y) :
    ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal
        (ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u) =
      ENNReal.ofReal (ricianProductPDFSeries K₁ K₂ (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ y) := by
  let Ω₁ : ℝ := (2 * s₁ ^ 2)⁻¹
  let Ω₂ : ℝ := (2 * s₂ ^ 2)⁻¹
  have hΩ₁ : 0 < Ω₁ := by positivity
  have hΩ₂ : 0 < Ω₂ := by positivity
  let termIntegrand (j i : ℕ) (u : ℝ) : ℝ :=
    ((4 * Ω₁ * Ω₂ * y * K₁ ^ j * K₂ ^ i * Ω₁ ^ j * Ω₂ ^ i * y ^ (2 * i)) /
      (((j.factorial : ℝ) ^ 2) * ((i.factorial : ℝ) ^ 2) * Real.exp (K₁ + K₂))) *
    (u ^ (2 * ((j : ℝ) - (i : ℝ)) - 1) * Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)))
  have hterm_nn : ∀ j i : ℕ, ∀ u ∈ Ioi (0 : ℝ), 0 ≤ termIntegrand j i u := by
    intro j i u hu
    have hu_pos : 0 < u := hu
    dsimp only [termIntegrand]
    have hpow : 0 < u ^ (2 * ((j : ℝ) - (i : ℝ)) - 1) := Real.rpow_pos_of_pos hu_pos _
    have hexp : 0 < Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)) := Real.exp_pos _
    have hexp2 : 0 < Real.exp (K₁ + K₂) := Real.exp_pos _
    positivity
  have hterm_meas : ∀ j i : ℕ, Measurable (fun u : ℝ ↦ ENNReal.ofReal (termIntegrand j i u)) := by
    intro j i
    dsimp only [termIntegrand]
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hpointwise : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal
        (ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u) =
      ∑' j : ℕ, ∑' i : ℕ, ENNReal.ofReal (termIntegrand j i u) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hI0_series (x : ℝ) :
        HasSum (fun n : ℕ ↦ ((x / 2) ^ 2) ^ n / ((n.factorial : ℝ) ^ 2)) (Real.besselI 0 x) := by
      have h0 := Real.hasSum_besselI_natCast 0 x
      rw [Nat.cast_zero] at h0
      refine h0.congr_fun fun n ↦ ?_
      rw [add_zero, add_zero, pow_mul, sq, sq]
    have hsq1 : ((u * (s₁ * √(2 * K₁)) / s₁ ^ 2) / 2) ^ 2 = K₁ * Ω₁ * u ^ 2 := by
      dsimp only [Ω₁]
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hs₁.ne']
    have hsq2 : (((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2) / 2) ^ 2 = K₂ * Ω₂ * y ^ 2 * (u ^ 2)⁻¹ := by
      dsimp only [Ω₂]
      rw [div_pow, div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hs₂.ne', hu_pos.ne']
    have hhas1 : HasSum (fun j : ℕ ↦ K₁ ^ j * Ω₁ ^ j * u ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
        (Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2)) := by
      refine (hI0_series (u * (s₁ * √(2 * K₁)) / s₁ ^ 2)).congr_fun fun j ↦ ?_
      rw [hsq1, mul_pow, mul_pow, ← pow_mul]
    have hhas2 : HasSum
        (fun i : ℕ ↦ K₂ ^ i * Ω₂ ^ i * y ^ (2 * i) * (u ^ (2 * i))⁻¹ / ((i.factorial : ℝ) ^ 2))
        (Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2)) := by
      refine (hI0_series ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2)).congr_fun fun i ↦ ?_
      rw [hsq2, mul_pow, mul_pow, mul_pow, ← pow_mul]
      congr 2
      rw [inv_pow, ← pow_mul]
    let pre : ℝ := (4 * Ω₁ * Ω₂ * y / Real.exp (K₁ + K₂)) *
      Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)) * u⁻¹
    have hpre_nn : 0 ≤ pre := by dsimp only [pre]; positivity
    have hlhs : ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u =
        pre * Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2) *
          Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2) := by
      rw [ricianPDF_of_pos hu_pos, ricianPDF_of_pos (div_pos hy hu_pos)]
      have hexp : Real.exp (-(u ^ 2 + (s₁ * √(2 * K₁)) ^ 2) / (2 * s₁ ^ 2)) *
          Real.exp (-((y / u) ^ 2 + (s₂ * √(2 * K₂)) ^ 2) / (2 * s₂ ^ 2)) =
          Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)) / Real.exp (K₁ + K₂) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [Ω₁, Ω₂]; field_simp [hs₁.ne', hs₂.ne', hu_pos.ne']; ring
      have hcoeff : (u / s₁ ^ 2) * ((y / u) / s₂ ^ 2) / u = 4 * Ω₁ * Ω₂ * y * u⁻¹ := by
        dsimp only [Ω₁, Ω₂]; field_simp [hs₁.ne', hs₂.ne', hu_pos.ne']; ring
      dsimp only [pre]
      calc (u / s₁ ^ 2) * Real.exp (-(u ^ 2 + (s₁ * √(2 * K₁)) ^ 2) / (2 * s₁ ^ 2)) *
            Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2) *
            ((y / u) / s₂ ^ 2 * Real.exp (-((y / u) ^ 2 + (s₂ * √(2 * K₂)) ^ 2) / (2 * s₂ ^ 2)) *
              Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2)) / u
          = ((u / s₁ ^ 2) * ((y / u) / s₂ ^ 2) / u) *
            (Real.exp (-(u ^ 2 + (s₁ * √(2 * K₁)) ^ 2) / (2 * s₁ ^ 2)) *
              Real.exp (-((y / u) ^ 2 + (s₂ * √(2 * K₂)) ^ 2) / (2 * s₂ ^ 2))) *
            Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2) *
            Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2) := by ring
        _ = (4 * Ω₁ * Ω₂ * y * u⁻¹) *
            (Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)) / Real.exp (K₁ + K₂)) *
            Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2) *
            Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2) := by rw [hcoeff, hexp]
        _ = (4 * Ω₁ * Ω₂ * y / Real.exp (K₁ + K₂)) *
            Real.exp (-(Ω₁ * u ^ 2 + Ω₂ * y ^ 2 / u ^ 2)) * u⁻¹ *
            Real.besselI 0 (u * (s₁ * √(2 * K₁)) / s₁ ^ 2) *
            Real.besselI 0 ((y / u) * (s₂ * √(2 * K₂)) / s₂ ^ 2) := by ring
    have hinner_eq : ∀ j i : ℕ,
        pre * (K₁ ^ j * Ω₁ ^ j * u ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) *
          (K₂ ^ i * Ω₂ ^ i * y ^ (2 * i) * (u ^ (2 * i))⁻¹ / ((i.factorial : ℝ) ^ 2)) =
        termIntegrand j i u := by
      intro j i
      dsimp only [pre, termIntegrand]
      have hu_pow : u⁻¹ * u ^ (2 * j) * (u ^ (2 * i))⁻¹ = u ^ (2 * ((j : ℝ) - (i : ℝ)) - 1) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_natCast u (2 * j), ← Real.rpow_natCast u (2 * i),
          ← Real.rpow_neg hu_pos.le, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
        congr 1; push_cast; ring
      have hfac_j : ((j.factorial : ℝ) ^ 2) ≠ 0 := by positivity
      have hfac_i : ((i.factorial : ℝ) ^ 2) ≠ 0 := by positivity
      have hexp_ne : Real.exp (K₁ + K₂) ≠ 0 := (Real.exp_pos _).ne'
      rw [← hu_pow]
      field_simp [hfac_j, hfac_i, hexp_ne]
    rw [hlhs, ← hhas1.tsum_eq, ← hhas2.tsum_eq]
    have ha_nn : ∀ j : ℕ, 0 ≤ K₁ ^ j * Ω₁ ^ j * u ^ (2 * j) / ((j.factorial : ℝ) ^ 2) :=
      fun j ↦ by positivity
    have hb_nn : ∀ i : ℕ,
        0 ≤ K₂ ^ i * Ω₂ ^ i * y ^ (2 * i) * (u ^ (2 * i))⁻¹ / ((i.factorial : ℝ) ^ 2) :=
      fun i ↦ by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg hpre_nn (tsum_nonneg ha_nn)),
      ENNReal.ofReal_mul hpre_nn,
      ENNReal.ofReal_tsum_of_nonneg ha_nn hhas1.summable,
      ENNReal.ofReal_tsum_of_nonneg hb_nn hhas2.summable]
    have hpull1 : ENNReal.ofReal pre *
        (∑' j : ℕ, ENNReal.ofReal (K₁ ^ j * Ω₁ ^ j * u ^ (2 * j) / ((j.factorial : ℝ) ^ 2))) =
        ∑' j : ℕ, ENNReal.ofReal pre *
          ENNReal.ofReal (K₁ ^ j * Ω₁ ^ j * u ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) :=
      ENNReal.tsum_mul_left.symm
    rw [hpull1, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [← ENNReal.ofReal_mul hpre_nn, ← ENNReal.ofReal_mul (mul_nonneg hpre_nn (ha_nn j)),
      hinner_eq j i]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpointwise]
  rw [lintegral_tsum fun j ↦ (Measurable.tsum fun i ↦ hterm_meas j i).aemeasurable]
  have hswap : ∀ j : ℕ,
      ∫⁻ u in Ioi (0 : ℝ), ∑' i : ℕ, ENNReal.ofReal (termIntegrand j i u) =
      ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) := by
    intro j
    rw [lintegral_tsum fun i ↦ (hterm_meas j i).aemeasurable]
    refine tsum_congr fun i ↦ ?_
    have hint_ji : IntegrableOn (termIntegrand j i) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_add_div hΩ₁ (by positivity : 0 < Ω₂ * y ^ 2)
        ((j : ℝ) - (i : ℝ))).const_mul _
    have hnn_ji : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] termIntegrand j i := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hterm_nn j i u hu
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ji hnn_ji,
      integral_rician_term_eq hs₁ hs₂ hy i j]
  simp_rw [hswap]
  have hfin : ∑' j : ℕ, ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) ≠ ⊤ := by
    have hback : ∑' j : ℕ, ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal
            (ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hpointwise,
        lintegral_tsum fun j ↦ (Measurable.tsum fun i ↦ hterm_meas j i).aemeasurable]
      simp_rw [hswap]
    rw [hback]
    have hint := integrableOn_rician_mellin hK₁ hK₂ hs₁ hs₂ hy
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun u ↦ ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h1 : 0 ≤ ricianPDF s₁ (s₁ * √(2 * K₁)) u := ricianPDF_nonneg hs₁ (by positivity) u
      have h2 : 0 ≤ ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) :=
        ricianPDF_nonneg hs₂ (by positivity) (y / u)
      have hu_pos : 0 < u := hu
      exact div_nonneg (mul_nonneg h1 h2) hu_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_ne_top
  have hfin_j : ∀ j : ℕ,
      ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) ≠ ⊤ :=
    fun j ↦ ne_top_of_le_ne_top hfin
      (le_tsum (fun k : ℕ ↦ ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i k)) j)
  have hsum_i : ∀ j : ℕ, Summable (fun i : ℕ ↦ ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) := by
    intro j
    have h1 := ENNReal.summable_toReal (hfin_j j)
    refine h1.congr fun i ↦ ?_
    exact ENNReal.toReal_ofReal (ricianProductPDFTerm_nonneg hK₁ hK₂ hΩ₁ hΩ₂ hy i j)
  have hinner_ofReal : ∀ j : ℕ,
      ∑' i : ℕ, ENNReal.ofReal (ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) =
      ENNReal.ofReal (∑' i : ℕ, ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) :=
    fun j ↦ (ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ ricianProductPDFTerm_nonneg hK₁ hK₂ hΩ₁ hΩ₂ hy i j) (hsum_i j)).symm
  simp_rw [hinner_ofReal] at hfin ⊢
  have hsum_j : Summable (fun j : ℕ ↦ ∑' i : ℕ, ricianProductPDFTerm K₁ K₂ Ω₁ Ω₂ y i j) := by
    have h1 := ENNReal.summable_toReal hfin
    refine h1.congr fun j ↦ ?_
    exact ENNReal.toReal_ofReal
      (tsum_nonneg fun i ↦ ricianProductPDFTerm_nonneg hK₁ hK₂ hΩ₁ hΩ₂ hy i j)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ tsum_nonneg fun i ↦ ricianProductPDFTerm_nonneg hK₁ hK₂ hΩ₁ hΩ₂ hy i j) hsum_j,
    ricianProductPDFSeries_of_pos hy]

/-- Mellin-convolution derivation of the Rician product density series: for $K_1, K_2 \ge 0$,
$s_1, s_2 > 0$, and $y > 0$,
$$\int_0^\infty f_{\mathrm{Ric}}(s_1, s_1\sqrt{2K_1}; u)\,
  f_{\mathrm{Ric}}(s_2, s_2\sqrt{2K_2}; y/u)\, \frac{\mathrm{d}u}{u}
  = f_{x_i}(y; K_1, K_2, (2s_1^2)^{-1}, (2s_2^2)^{-1}).$$ -/
theorem integral_rician_mellin_eq_ricianProductPDFSeries {K₁ K₂ s₁ s₂ y : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy : 0 < y) :
    ∫ u in Ioi (0 : ℝ),
      ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u =
      ricianProductPDFSeries K₁ K₂ (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ y := by
  have hint := integrableOn_rician_mellin hK₁ hK₂ hs₁ hs₂ hy
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u ↦ ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 : 0 ≤ ricianPDF s₁ (s₁ * √(2 * K₁)) u := ricianPDF_nonneg hs₁ (by positivity) u
    have h2 : 0 ≤ ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) :=
      ricianPDF_nonneg hs₂ (by positivity) (y / u)
    have hu_pos : 0 < u := hu
    exact div_nonneg (mul_nonneg h1 h2) hu_pos.le
  have hof := lintegral_rician_mellin_eq_ofReal_series hK₁ hK₂ hs₁ hs₂ hy
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hof
  have hseries_nn : 0 ≤ ricianProductPDFSeries K₁ K₂ (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ y := by
    rw [ricianProductPDFSeries_of_pos hy]
    exact tsum_nonneg fun j ↦ tsum_nonneg fun i ↦
      ricianProductPDFTerm_nonneg hK₁ hK₂ (by positivity) (by positivity) hy i j
  have hint_nn : 0 ≤ ∫ u in Ioi (0 : ℝ),
      ricianPDF s₁ (s₁ * √(2 * K₁)) u * ricianPDF s₂ (s₂ * √(2 * K₂)) (y / u) / u :=
    integral_nonneg_of_ae hnn
  have htoReal := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal hseries_nn] at htoReal

/-- Exact pushforward law of the product of two independent Rician random variables: if
$\alpha \sim \mathrm{NoncentralChi}(2, \sqrt{2K_1}, s_1)$ and
$\beta \sim \mathrm{NoncentralChi}(2, \sqrt{2K_2}, s_2)$ are independent with $s_1, s_2 > 0$ and
$K_1, K_2 \ge 0$, then $\alpha \beta$ has density
`ricianProductPDFSeries K₁ K₂ (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹` with respect to Lebesgue measure. -/
theorem map_mul_rician_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    P.map (fun ω ↦ α ω * β ω) =
      volume.withDensity (fun y ↦
        ENNReal.ofReal
          (ricianProductPDFSeries (K₁ : ℝ) (K₂ : ℝ) (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ y)) := by
  let δ₁ : ℝ≥0 := (√(2 * (K₁ : ℝ))).toNNReal
  let δ₂ : ℝ≥0 := (√(2 * (K₂ : ℝ))).toNNReal
  have hprob₁ : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure 2 δ₁ s₁) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs₁
  have hprobP : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := α),
      ← Measure.map_apply_of_aemeasurable hα.aemeasurable MeasurableSet.univ,
      hα.map_eq, measure_univ]⟩
  have hα_law : P.map α = volume.withDensity (TauCeti.Probability.noncentralChiPDF 2 δ₁ s₁) := by
    rw [hα.map_eq, TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs₁]
  have hβ_law : P.map β = volume.withDensity (TauCeti.Probability.noncentralChiPDF 2 δ₂ s₂) := by
    rw [hβ.map_eq, TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs₂]
  rw [map_mul_eq_withDensity_mellin
    (TauCeti.Probability.measurable_noncentralChiPDF 2 δ₁ s₁)
    (TauCeti.Probability.measurable_noncentralChiPDF 2 δ₂ s₂)
    (fun u hu ↦ TauCeti.Probability.noncentralChiPDF_of_nonpos hu)
    (fun v hv ↦ TauCeti.Probability.noncentralChiPDF_of_nonpos hv)
    hα.aemeasurable hβ.aemeasurable hind hα_law hβ_law]
  have hδ_eq (K : ℝ≥0) (s : ℝ) (hs : 0 < s) :
      (s * √(2 * (K : ℝ))).toNNReal / s.toNNReal = (√(2 * (K : ℝ))).toNNReal := by
    ext
    simp only [NNReal.coe_div, Real.coe_toNNReal _ (by positivity : 0 ≤ s * √(2 * (K : ℝ))),
      Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact mul_div_cancel_left₀ _ hs.ne'
  congr 1; funext y
  rcases lt_or_ge 0 y with hy | hy
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hlint :
        ∫⁻ u in Ioi (0 : ℝ),
          TauCeti.Probability.noncentralChiPDF 2 δ₁ s₁ u *
            TauCeti.Probability.noncentralChiPDF 2 δ₂ s₂ (y / u) * ENNReal.ofReal u⁻¹ =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal
            (ricianPDF s₁ (s₁ * √(2 * (K₁ : ℝ))) u *
              ricianPDF s₂ (s₂ * √(2 * (K₂ : ℝ))) (y / u) / u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have h1 : TauCeti.Probability.noncentralChiPDF 2 δ₁ s₁ u =
          ENNReal.ofReal (ricianPDF s₁ (s₁ * √(2 * (K₁ : ℝ))) u) := by
        rw [TauCeti.Probability.noncentralChiPDF_eq_ofReal,
          ricianPDF_eq_noncentralChiPDFReal hs₁ (by positivity) hu_pos, hδ_eq K₁ s₁ hs₁]
      have h2 : TauCeti.Probability.noncentralChiPDF 2 δ₂ s₂ (y / u) =
          ENNReal.ofReal (ricianPDF s₂ (s₂ * √(2 * (K₂ : ℝ))) (y / u)) := by
        rw [TauCeti.Probability.noncentralChiPDF_eq_ofReal,
          ricianPDF_eq_noncentralChiPDFReal hs₂ (by positivity) (div_pos hy hu_pos),
          hδ_eq K₂ s₂ hs₂]
      have hr1 : 0 ≤ ricianPDF s₁ (s₁ * √(2 * (K₁ : ℝ))) u :=
        ricianPDF_nonneg hs₁ (by positivity) u
      have hr2 : 0 ≤ ricianPDF s₂ (s₂ * √(2 * (K₂ : ℝ))) (y / u) :=
        ricianPDF_nonneg hs₂ (by positivity) (y / u)
      rw [h1, h2, ← ENNReal.ofReal_mul hr1, ← ENNReal.ofReal_mul (mul_nonneg hr1 hr2),
        ← div_eq_mul_inv]
    rw [hlint]
    exact lintegral_rician_mellin_eq_ofReal_series K₁.coe_nonneg K₂.coe_nonneg hs₁ hs₂ hy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy),
      ricianProductPDFSeries_of_nonpos hy, ENNReal.ofReal_zero]

end Papers.arxiv_2205_08242
