module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06913.FractionalAiry
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Asymmetric Fresnel Kernel Calculus, Weibull Representations, and Gaussian Identities

Formalizes the asymmetric fractional Airy pseudo-density kernel $u_{2\alpha, p}(x, t)$, the
classical fourth-order Fresnel specialization at $\alpha = 2$ (and its sign-indefiniteness),
the Weibull expectation representations for both asymmetric and symmetric kernels, the
unit-exponential specialization with its independent complex-Gaussian proof, and the cylinder-set
signed premeasure functional from Marchione and Orsingher (`arXiv:2212.06913v1`).

## Main declarations

- `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel`,
  `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel_def`,
  `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel_half`,
  `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel_one_sub`,
  `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel_eq_tsum`: asymmetric fractional Airy
  pseudo-density kernel $u_{2\alpha, p}(x, t)$, its symmetry relations, and power series expansion.
- `Papers.arxiv_2212_06913.gamma_nat_add_half_div_double_factorial`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_two_eq`,
  `Papers.arxiv_2212_06913.exists_symmetricFractionalAiryKernel_two_pos`,
  `Papers.arxiv_2212_06913.exists_symmetricFractionalAiryKernel_two_neg`: fourth-order Fresnel
  kernel $u_4(x, t) = (2\sqrt{\pi t})^{-1}\cos(x^2/(4t) - \pi/4)$ and sign-indefiniteness.
- `Papers.arxiv_2212_06913.weibullRateMeasure`,
  `Papers.arxiv_2212_06913.asymmetric_fractionalAiry_eq_weibull_expectation`,
  `Papers.arxiv_2212_06913.asymmetricFractionalAiryKernel_eq_weibull_expectation`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_eq_weibull_expectation`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_nat_eq_weibull_expectation`: Weibull
  expectation representations (Eqs. (46)–(47), Eq. (33), and Theorem 2).
- `Papers.arxiv_2212_06913.expMeasure_one_sin_cosh_eq`,
  `Papers.arxiv_2212_06913.integral_Ioi_sin_cosh_exp_neg_eq`,
  `Papers.arxiv_2212_06913.complex_gaussian_linear_moment`,
  `Papers.arxiv_2212_06913.expformula_int_direct_gaussian_proof`: unit-exponential Fresnel
  identity (Eqs. (27)–(28)) and independent complex-Gaussian derivation (Remark 1).
- `Papers.arxiv_2212_06913.fresnelCylinderBoxIntegralFrom`,
  `Papers.arxiv_2212_06913.fresnelCylinderBoxIntegral`,
  `Papers.arxiv_2212_06913.fresnelCylinderBoxIntegral_singleton`: cylinder-set signed
  premeasure functional (Section 1 Eq. (4)).

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 1, Eq. (4): `fresnelCylinderBoxIntegralFrom`,
    `fresnelCylinderBoxIntegral`, `fresnelCylinderBoxIntegral_singleton`.
  - Section 1, Eq. (11) and Section 5, Eq. (45): `asymmetricFractionalAiryKernel`,
    `asymmetricFractionalAiryKernel_def`, `asymmetricFractionalAiryKernel_half`,
    `asymmetricFractionalAiryKernel_one_sub`, `asymmetricFractionalAiryKernel_eq_tsum`.
  - Section 2, Eq. (23): `gamma_nat_add_half_div_double_factorial`,
    `symmetricFractionalAiryKernel_two_eq`, `exists_symmetricFractionalAiryKernel_two_pos`,
    `exists_symmetricFractionalAiryKernel_two_neg`.
  - Section 2, Theorem 2, Section 3, Eq. (33),
    and Section 5, Eqs. (46)–(47):
    `weibullRateMeasure`, `asymmetric_fractionalAiry_eq_weibull_expectation`,
    `asymmetricFractionalAiryKernel_eq_weibull_expectation`,
    `symmetricFractionalAiryKernel_eq_weibull_expectation`,
    `symmetricFractionalAiryKernel_nat_eq_weibull_expectation`.
  - Section 2, Eqs. (27)–(28) and Remark 1:
    `expMeasure_one_sin_cosh_eq`, `integral_Ioi_sin_cosh_exp_neg_eq`,
    `complex_gaussian_linear_moment`, `expformula_int_direct_gaussian_proof`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Nat Real Topology

namespace Papers.arxiv_2212_06913

/-! ### 1. Asymmetric Fractional Airy Pseudo-Density Kernel -/

/-- Asymmetric fractional Airy pseudo-density kernel:
$$u_{2\alpha, p}(x, t) = \frac{1}{(\alpha t)^{1/\alpha}}
  \left[p \cdot \mathrm{Ai}_\alpha\!\left(-\frac{x}{(\alpha t)^{1/\alpha}}\right) +
    (1 - p) \cdot \mathrm{Ai}_\alpha\!\left(\frac{x}{(\alpha t)^{1/\alpha}}\right)\right].$$ -/
def asymmetricFractionalAiryKernel (α p x t : ℝ) : ℝ :=
  ((α * t) ^ (1 / α))⁻¹ *
    (p * fractionalAiry α (-x / (α * t) ^ (1 / α)) +
      (1 - p) * fractionalAiry α (x / (α * t) ^ (1 / α)))

/-- Definitional unfolding of `asymmetricFractionalAiryKernel`. -/
theorem asymmetricFractionalAiryKernel_def (α p x t : ℝ) :
    asymmetricFractionalAiryKernel α p x t =
      ((α * t) ^ (1 / α))⁻¹ *
        (p * fractionalAiry α (-x / (α * t) ^ (1 / α)) +
          (1 - p) * fractionalAiry α (x / (α * t) ^ (1 / α))) :=
  rfl

/-- At `p = 1 / 2`, `asymmetricFractionalAiryKernel` coincides with
`symmetricFractionalAiryKernel`. -/
theorem asymmetricFractionalAiryKernel_half (α x t : ℝ) :
    asymmetricFractionalAiryKernel α (1 / 2) x t = symmetricFractionalAiryKernel α x t := by
  simp only [asymmetricFractionalAiryKernel_def, symmetricFractionalAiryKernel_def]
  ring

/-- Spatial reflection swaps weights `p` and `1 - p`:
$u_{2\alpha, 1 - p}(x, t) = u_{2\alpha, p}(-x, t)$. -/
theorem asymmetricFractionalAiryKernel_one_sub (α p x t : ℝ) :
    asymmetricFractionalAiryKernel α (1 - p) x t =
      asymmetricFractionalAiryKernel α p (-x) t := by
  simp only [asymmetricFractionalAiryKernel_def, neg_neg, sub_sub_cancel]
  ring

private lemma scaled_rpow_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) (k : ℕ) :
    (x / (α * t) ^ (1 / α)) ^ k * α ^ ((k : ℝ) / α) = (x / t ^ (1 / α)) ^ k := by
  have hα_ne : α ^ ((k : ℝ) / α) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [Real.mul_rpow hα.le ht.le, div_pow, div_pow, mul_pow,
    ← Real.rpow_mul_natCast hα.le, one_div_mul_eq_div]
  simp only [div_eq_mul_inv, mul_inv]
  calc x ^ k * ((α ^ ((k : ℝ) / α))⁻¹ * ((t ^ (1 / α)) ^ k)⁻¹) * α ^ ((k : ℝ) / α)
      = x ^ k * ((t ^ (1 / α)) ^ k)⁻¹ * ((α ^ ((k : ℝ) / α))⁻¹ * α ^ ((k : ℝ) / α)) := by ring
    _ = x ^ k * ((t ^ (1 / α)) ^ k)⁻¹ := by rw [inv_mul_cancel₀ hα_ne, mul_one]

private lemma inv_rpow_prefactor_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ((α * t) ^ (1 / α))⁻¹ * (Real.pi * α ^ ((α - 1) / α))⁻¹ =
      (α * Real.pi * t ^ (1 / α))⁻¹ := by
  have hα_split : α ^ ((α - 1) / α) * α ^ (1 / α) = α := by
    rw [← Real.rpow_add hα, show (α - 1) / α + 1 / α = 1 by field_simp [hα.ne']; ring,
      Real.rpow_one]
  have hα_inv : (α ^ (1 / α))⁻¹ * (α ^ ((α - 1) / α))⁻¹ = α⁻¹ := by
    rw [← mul_inv, mul_comm, hα_split]
  rw [Real.mul_rpow hα.le ht.le]
  calc ((α ^ (1 / α) * t ^ (1 / α))⁻¹ * (Real.pi * α ^ ((α - 1) / α))⁻¹)
      = ((α ^ (1 / α))⁻¹ * (α ^ ((α - 1) / α))⁻¹) * (Real.pi)⁻¹ * (t ^ (1 / α))⁻¹ := by
        simp only [mul_inv]; ring
    _ = α⁻¹ * (Real.pi)⁻¹ * (t ^ (1 / α))⁻¹ := by rw [hα_inv]
    _ = (α * Real.pi * t ^ (1 / α))⁻¹ := by simp only [mul_inv]

private lemma asymmetric_term_combine {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (p x : ℝ) (k : ℕ) :
    let y : ℝ := x / (α * t) ^ (1 / α)
    p * (((-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / α) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) +
      (1 - p) * ((y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / α) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) =
    (p * (-1 : ℝ) ^ k + (1 - p)) * (x / t ^ (1 / α)) ^ k *
      (Real.Gamma (((k : ℝ) + 1) / α) / (k.factorial : ℝ)) *
      Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  intro y
  have hy_pow := scaled_rpow_eq hα ht x k
  dsimp only [y] at hy_pow ⊢
  rw [neg_pow, mul_assoc ((-1 : ℝ) ^ k), hy_pow]
  ring

/-- Summability of the power series expansion of `asymmetricFractionalAiryKernel` when `1 < α`
and `0 < t`. -/
theorem summable_asymmetricFractionalAiryKernel_term {α t : ℝ} (hα : 1 < α) (ht : 0 < t)
    (p x : ℝ) :
    Summable fun k : ℕ ↦
      (p * (-1 : ℝ) ^ k + (1 - p)) * (x / t ^ (1 / α)) ^ k *
        (Real.Gamma (((k : ℝ) + 1) / α) / (k.factorial : ℝ)) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  let y : ℝ := x / (α * t) ^ (1 / α)
  have hs1 := (summable_fractionalAiry_term hα (-y)).mul_left p
  have hs2 := (summable_fractionalAiry_term hα y).mul_left (1 - p)
  exact (hs1.add hs2).congr fun k ↦ asymmetric_term_combine hα_pos ht p x k

/-- Power series expansion of `asymmetricFractionalAiryKernel` for `1 < α` and `0 < t`. -/
theorem asymmetricFractionalAiryKernel_eq_tsum {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p x : ℝ) :
    asymmetricFractionalAiryKernel α p x t =
      (α * Real.pi * t ^ (1 / α))⁻¹ *
        ∑' k : ℕ,
          (p * (-1 : ℝ) ^ k + (1 - p)) * (x / t ^ (1 / α)) ^ k *
            (Real.Gamma (((k : ℝ) + 1) / α) / (k.factorial : ℝ)) *
            Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  let y : ℝ := x / (α * t) ^ (1 / α)
  have hs1 := (summable_fractionalAiry_term hα (-y)).mul_left p
  have hs2 := (summable_fractionalAiry_term hα y).mul_left (1 - p)
  rw [asymmetricFractionalAiryKernel_def,
    show -x / (α * t) ^ (1 / α) = -y by dsimp only [y]; ring,
    fractionalAiry_eq_tsum hα (-y), fractionalAiry_eq_tsum hα y]
  calc
    ((α * t) ^ (1 / α))⁻¹ *
        (p * ((Real.pi * α ^ ((α - 1) / α))⁻¹ *
            ∑' k : ℕ, ((-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
              Real.Gamma (((k : ℝ) + 1) / α) *
              Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) +
          (1 - p) * ((Real.pi * α ^ ((α - 1) / α))⁻¹ *
            ∑' k : ℕ, (y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
              Real.Gamma (((k : ℝ) + 1) / α) *
              Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))))
      = (((α * t) ^ (1 / α))⁻¹ * (Real.pi * α ^ ((α - 1) / α))⁻¹) *
          ((p * ∑' k : ℕ, ((-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
              Real.Gamma (((k : ℝ) + 1) / α) *
              Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) +
            ((1 - p) * ∑' k : ℕ, (y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
              Real.Gamma (((k : ℝ) + 1) / α) *
              Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)))) := by ring
    _ = (α * Real.pi * t ^ (1 / α))⁻¹ *
          ∑' k : ℕ,
            (p * (((-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
                Real.Gamma (((k : ℝ) + 1) / α) *
                Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) +
              (1 - p) * ((y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
                Real.Gamma (((k : ℝ) + 1) / α) *
                Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)))) := by
        rw [inv_rpow_prefactor_eq hα_pos ht, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    _ = (α * Real.pi * t ^ (1 / α))⁻¹ *
          ∑' k : ℕ,
            (p * (-1 : ℝ) ^ k + (1 - p)) * (x / t ^ (1 / α)) ^ k *
              (Real.Gamma (((k : ℝ) + 1) / α) / (k.factorial : ℝ)) *
              Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
        congr 1
        exact tsum_congr fun k ↦ asymmetric_term_combine hα_pos ht p x k

/-! ### 2. Fourth-Order Classical Fresnel Specialization ($n = 2$) -/

/-- Legendre duplication identity specialized to half-integers:
$$\frac{\Gamma(k + 1/2)}{(2k)!} = \frac{\sqrt{\pi}}{4^k k!}.$$ -/
theorem gamma_nat_add_half_div_double_factorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) / ((2 * k).factorial : ℝ) =
      Real.sqrt Real.pi / ((4 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1 / 2)
  have hs1 : (k : ℝ) + 1 / 2 + 1 / 2 = ((k : ℕ) : ℝ) + 1 := by ring
  have hs2 : 2 * ((k : ℝ) + 1 / 2) = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hs1, hs2, show 1 - (((2 * k : ℕ) : ℝ) + 1) = -(((2 * k : ℕ) : ℝ)) by ring,
    Real.Gamma_nat_eq_factorial k, Real.Gamma_nat_eq_factorial (2 * k),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, pow_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at hdup
  have hfac1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac2 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [div_eq_div_iff hfac2 (mul_ne_zero h4 hfac1)]
  calc Real.Gamma ((k : ℝ) + 1 / 2) * ((4 : ℝ) ^ k * (k.factorial : ℝ))
      = (Real.Gamma ((k : ℝ) + 1 / 2) * (k.factorial : ℝ)) * (4 : ℝ) ^ k := by ring
    _ = (((2 * k).factorial : ℝ) * ((4 : ℝ) ^ k)⁻¹ * Real.sqrt Real.pi) * (4 : ℝ) ^ k := by
        rw [hdup]
    _ = Real.sqrt Real.pi * ((2 * k).factorial : ℝ) * (((4 : ℝ) ^ k)⁻¹ * (4 : ℝ) ^ k) := by ring
    _ = Real.sqrt Real.pi * ((2 * k).factorial : ℝ) := by rw [inv_mul_cancel₀ h4, mul_one]

private def natProdFinTwoEquiv : ℕ × Fin 2 ≃ ℕ where
  toFun p := 2 * p.1 + p.2.1
  invFun k := ⟨k / 2, ⟨k % 2, Nat.mod_lt k (by norm_num)⟩⟩
  left_inv := by rintro ⟨n, ⟨i, hi⟩⟩; ext <;> dsimp only <;> omega
  right_inv k := by dsimp only; omega

private lemma sin_three_pi_even_quarter (m : ℕ) :
    Real.sin (Real.pi * ((2 * ((2 * m : ℕ) : ℝ) + 1) * (2 + 1)) / (2 * 2)) =
      (-1 : ℝ) ^ m * (Real.sqrt 2 / 2) := by
  have hang : Real.pi * ((2 * ((2 * m : ℕ) : ℝ) + 1) * (2 + 1)) / (2 * 2) =
      3 * Real.pi / 4 + ((3 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [hang, Real.sin_add_nat_mul_pi, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_four, mul_comm 3 m, pow_mul,
    show ((-1 : ℝ) ^ m) ^ 3 = (-1 : ℝ) ^ m by rw [← pow_mul, mul_comm, pow_mul]; norm_num]

private lemma sin_three_pi_odd_quarter (m : ℕ) :
    Real.sin (Real.pi * ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * (2 + 1)) / (2 * 2)) =
      (-1 : ℝ) ^ m * (Real.sqrt 2 / 2) := by
  have hang : Real.pi * ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * (2 + 1)) / (2 * 2) =
      Real.pi / 4 + ((3 * m + 2 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [hang, Real.sin_add_nat_mul_pi, Real.sin_pi_div_four, pow_add, mul_comm 3 m, pow_mul,
    show ((-1 : ℝ) ^ m) ^ 3 = (-1 : ℝ) ^ m by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]

/-- Fourth-order classical Fresnel kernel specialization (`α = 2`) for `0 < t` and `x : ℝ`:
$$u_4(x, t) = \frac{1}{2\sqrt{\pi t}} \cos\!\left(\frac{x^2}{4t} - \frac{\pi}{4}\right).$$ -/
theorem symmetricFractionalAiryKernel_two_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    symmetricFractionalAiryKernel 2 x t =
      (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) := by
  let u : ℝ := x ^ 2 / (4 * t)
  let a : ℕ → ℝ := fun k ↦
    (u ^ k / (k.factorial : ℝ)) * Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (2 + 1)) / (2 * 2))
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ |u| ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial |u|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k.factorial))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have haprod_sum := natProdFinTwoEquiv.summable_iff.mpr ha_sum
  have hsum_split : ∑' k : ℕ, a k = (Real.sqrt 2 / 2) * (Real.cos u + Real.sin u) := by
    rw [← natProdFinTwoEquiv.tsum_eq a]
    change ∑' p : ℕ × Fin 2, (a ∘ natProdFinTwoEquiv) p = _
    rw [haprod_sum.tsum_prod]
    have heven : ∑' m : ℕ, a (2 * m) = (Real.sqrt 2 / 2) * Real.cos u := by
      rw [← (Real.hasSum_cos u).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by dsimp only [a]; rw [sin_three_pi_even_quarter m]; ring
    have hodd : ∑' m : ℕ, a (2 * m + 1) = (Real.sqrt 2 / 2) * Real.sin u := by
      rw [← (Real.hasSum_sin u).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by dsimp only [a]; rw [sin_three_pi_odd_quarter m]; ring
    have hsum_even : Summable fun m : ℕ ↦ a (2 * m) :=
      ha_sum.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
    have hsum_odd : Summable fun m : ℕ ↦ a (2 * m + 1) :=
      ha_sum.comp_injective (i := fun m : ℕ ↦ 2 * m + 1) fun m₁ m₂ h ↦ by
        dsimp only at h; omega
    have hpair : (fun m : ℕ ↦ ∑' i : Fin 2, (a ∘ natProdFinTwoEquiv) (m, i)) =
        fun m : ℕ ↦ a (2 * m) + a (2 * m + 1) := by
      ext m; rw [tsum_fintype, Fin.sum_univ_two]; rfl
    rw [hpair, hsum_even.tsum_add hsum_odd, heven, hodd, mul_add]
  have hcos_shift : (Real.sqrt 2 / 2) * (Real.cos u + Real.sin u) = Real.cos (u - Real.pi / 4) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [symmetricFractionalAiryKernel_eq_tsum (by norm_num : (1 : ℝ) < 2) ht x]
  have hterm_congr :
      (∑' k : ℕ,
        (x / t ^ (1 / (2 : ℝ))) ^ (2 * k) *
          (Real.Gamma ((2 * (k : ℝ) + 1) / 2) / ((2 * k).factorial : ℝ)) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (2 + 1)) / (2 * 2))) =
      Real.sqrt Real.pi * ∑' k : ℕ, a k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring,
      gamma_nat_add_half_div_double_factorial k]
    have hupow : (x / t ^ (1 / (2 : ℝ))) ^ (2 * k) / (4 : ℝ) ^ k = u ^ k := by
      rw [← Real.sqrt_eq_rpow, pow_mul, div_pow, Real.sq_sqrt ht.le, ← div_pow, div_div,
        mul_comm t 4]
    dsimp only [a]
    calc (x / t ^ (1 / (2 : ℝ))) ^ (2 * k) *
          (Real.sqrt Real.pi / ((4 : ℝ) ^ k * (k.factorial : ℝ))) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (2 + 1)) / (2 * 2))
        = Real.sqrt Real.pi *
            (((x / t ^ (1 / (2 : ℝ))) ^ (2 * k) / (4 : ℝ) ^ k / (k.factorial : ℝ)) *
              Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (2 + 1)) / (2 * 2))) := by ring
      _ = Real.sqrt Real.pi *
            ((u ^ k / (k.factorial : ℝ)) *
              Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (2 + 1)) / (2 * 2))) := by rw [hupow]
  rw [hterm_congr, hsum_split, hcos_shift, ← mul_assoc]
  congr 1
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpi_inv : (Real.pi)⁻¹ * Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ := by
    calc (Real.pi)⁻¹ * Real.sqrt Real.pi
        = (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi := by rw [hsq_pi]
      _ = (Real.sqrt Real.pi)⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos), mul_one]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le t]
  calc (2 * Real.pi * Real.sqrt t)⁻¹ * Real.sqrt Real.pi
      = 2⁻¹ * (Real.sqrt t)⁻¹ * ((Real.pi)⁻¹ * Real.sqrt Real.pi) := by
        simp only [mul_inv]; ring
    _ = 2⁻¹ * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt t)⁻¹) := by rw [hpi_inv]; ring
    _ = (2 * (Real.sqrt Real.pi * Real.sqrt t))⁻¹ := by simp only [mul_inv]

/-- Sign-indefiniteness (positivity witness): for every `t > 0`,
`symmetricFractionalAiryKernel 2 · t` takes strictly positive values (e.g., at `x = 0`). -/
theorem exists_symmetricFractionalAiryKernel_two_pos {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < symmetricFractionalAiryKernel 2 x t := by
  refine ⟨0, ?_⟩
  rw [symmetricFractionalAiryKernel_two_eq ht 0,
    show (0 : ℝ) ^ 2 / (4 * t) - Real.pi / 4 = -(Real.pi / 4) by ring,
    Real.cos_neg, Real.cos_pi_div_four]
  positivity

/-- Sign-indefiniteness (negativity witness): for every `t > 0`,
`symmetricFractionalAiryKernel 2 · t` takes strictly negative values (e.g., at
`x = 2 * √(π * t)`), showing why it is a signed pseudo-density rather than a nonnegative
probability density. -/
theorem exists_symmetricFractionalAiryKernel_two_neg {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, symmetricFractionalAiryKernel 2 x t < 0 := by
  refine ⟨2 * Real.sqrt (Real.pi * t), ?_⟩
  rw [symmetricFractionalAiryKernel_two_eq ht]
  have hxsq : (2 * Real.sqrt (Real.pi * t)) ^ 2 / (4 * t) = Real.pi := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le ht.le)]
    field_simp [ht.ne']
    ring
  rw [hxsq, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hpref : 0 < (2 * Real.sqrt (Real.pi * t))⁻¹ := by positivity
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-! ### 3. Weibull Expectation Representations -/

/-- Rate-parameterized Weibull probability measure corresponding to $G_\alpha(1/t)$ with
scale $\lambda = t^{-1/\alpha}$ and shape $\alpha > 0$ for $t > 0$. -/
def weibullRateMeasure (α t : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure α (t ^ (-(1 / α)))

/-- Definitional unfolding of `weibullRateMeasure`. -/
theorem weibullRateMeasure_def (α t : ℝ) :
    weibullRateMeasure α t = TauCeti.Probability.weibullMeasure α (t ^ (-(1 / α))) :=
  rfl

/-- `weibullRateMeasure α t` is a probability measure whenever `0 < α` and `0 < t`. -/
theorem isProbabilityMeasure_weibullRateMeasure {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IsProbabilityMeasure (weibullRateMeasure α t) :=
  TauCeti.Probability.isProbabilityMeasure_weibullMeasure hα (Real.rpow_pos_of_pos ht _)

private lemma weibullRate_pdf_of_pos {α t y : ℝ} (hα : 0 < α) (ht : 0 < t) (hy : 0 < y) :
    TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y =
      α * t * y ^ (α - 1) * Real.exp (-t * y ^ α) := by
  let lam : ℝ := t ^ (-(1 / α))
  have hlam : 0 < lam := Real.rpow_pos_of_pos ht _
  rw [TauCeti.Probability.weibullPDFReal_of_pos hα hlam hy]
  have hlam_rpow : lam ^ α = t⁻¹ := by
    dsimp only [lam]
    rw [← Real.rpow_mul ht.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
  have hlam_sub : lam * lam ^ (α - 1) = lam ^ α := by
    nth_rw 1 [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam, add_sub_cancel]
  rw [Real.div_rpow hy.le hlam.le, Real.div_rpow hy.le hlam.le, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  have hpref : α * lam⁻¹ * (y ^ (α - 1) * (lam ^ (α - 1))⁻¹) = α * t * y ^ (α - 1) := by
    calc α * lam⁻¹ * (y ^ (α - 1) * (lam ^ (α - 1))⁻¹)
        = α * (lam * lam ^ (α - 1))⁻¹ * y ^ (α - 1) := by rw [mul_inv]; ring
      _ = α * (lam ^ α)⁻¹ * y ^ (α - 1) := by rw [hlam_sub]
      _ = α * t * y ^ (α - 1) := by rw [hlam_rpow, inv_inv]
  have hexp : -(y ^ α * (lam ^ α)⁻¹) = -t * y ^ α := by rw [hlam_rpow, inv_inv]; ring
  rw [hpref, hexp]

/-- Explicit density formula for expectations with respect to `weibullRateMeasure α t`:
$$\int g(y)\,\mathrm{d}(\mathrm{weibullRateMeasure}\ \alpha\ t)(y) =
  \int_0^{+\infty} \alpha t y^{\alpha - 1} e^{-t y^\alpha} g(y)\,\mathrm{d}y.$$ -/
theorem integral_weibullRateMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (g : ℝ → E) :
    ∫ y, g y ∂weibullRateMeasure α t =
      ∫ y in Ioi (0 : ℝ), (α * t * y ^ (α - 1) * Real.exp (-t * y ^ α)) • g y := by
  rw [weibullRateMeasure_def, TauCeti.Probability.integral_weibullMeasure_eq]
  have hcompl_eq :
      EqOn (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y • g y)
        (fun _ ↦ (0 : E)) (Ioi (0 : ℝ))ᶜ := by
    intro y hy
    rw [compl_Ioi] at hy
    dsimp only
    rw [TauCeti.Probability.weibullPDFReal_of_nonpos hy, zero_smul]
  have hioi_eq :
      EqOn (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y • g y)
        (fun y : ℝ ↦ (α * t * y ^ (α - 1) * Real.exp (-t * y ^ α)) • g y) (Ioi (0 : ℝ)) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [weibullRate_pdf_of_pos hα ht hy]
  by_cases hg : Integrable
      (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y • g y) volume
  · rw [← integral_add_compl measurableSet_Ioi hg,
      setIntegral_congr_fun measurableSet_Ioi.compl hcompl_eq, integral_zero, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioi hioi_eq
  · have hnot_ioi : ¬ IntegrableOn
        (fun y : ℝ ↦ (α * t * y ^ (α - 1) * Real.exp (-t * y ^ α)) • g y) (Ioi (0 : ℝ)) volume := by
      intro h_on
      have h_on' : IntegrableOn
          (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y • g y)
          (Ioi (0 : ℝ)) volume :=
        h_on.congr_fun hioi_eq.symm measurableSet_Ioi
      have h_on_c : IntegrableOn
          (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y • g y)
          (Ioi (0 : ℝ))ᶜ volume :=
        integrableOn_zero.congr_fun hcompl_eq.symm measurableSet_Ioi.compl
      apply hg
      rw [← integrableOn_univ, ← Ioi_union_Iic, ← compl_Ioi]
      exact h_on'.union h_on_c
    rw [integral_undef hg, integral_undef hnot_ioi]

/-- Raw polynomial moments of `weibullRateMeasure α t` for `0 < α` and `0 < t`. -/
theorem integral_pow_weibullRateMeasure {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (k : ℕ) :
    ∫ y, y ^ k ∂weibullRateMeasure α t =
      (t ^ (-(1 / α))) ^ k * Real.Gamma (1 + (k : ℝ) / α) :=
  TauCeti.Probability.integral_pow_weibullMeasure hα (Real.rpow_pos_of_pos ht _) k

private lemma gamma_add_le_rpow_mul_gamma' {y δ : ℝ} (hy : 0 < y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.Gamma (y + δ) ≤ y ^ δ * Real.Gamma y := by
  have hconv := Real.convexOn_log_Gamma.2 hy (by linarith : 0 < y + 1)
    (sub_nonneg.mpr hδ1) hδ0 (sub_add_cancel 1 δ)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 - δ) * y + δ * (y + 1) = y + δ by ring, Real.Gamma_add_one hy.ne',
    Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne'] at hconv
  have hlog : Real.log (Real.Gamma (y + δ)) ≤ Real.log (y ^ δ * Real.Gamma y) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hy δ).ne' (Real.Gamma_pos_of_pos hy).ne',
      Real.log_rpow hy]
    linarith
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos hy δ) (Real.Gamma_pos_of_pos hy))).mp hlog

private lemma summable_rpow_div_factorial_mul_gamma_one_add {α C : ℝ} (hα : 1 < α) (hC : 0 ≤ C) :
    Summable fun k : ℕ ↦ (C ^ k / (k.factorial : ℝ)) * Real.Gamma (1 + (k : ℝ) / α) := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk; simp [zero_pow hk]
  · have hα_pos : 0 < α := by linarith
    have hpos (k : ℕ) : 0 < (C ^ k / (k.factorial : ℝ)) * Real.Gamma (1 + (k : ℝ) / α) :=
      mul_pos (div_pos (pow_pos hC_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
        (Real.Gamma_pos_of_pos (by positivity))
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun k ↦ (hpos k).ne') ?_
    refine squeeze_zero
      (f := fun k : ℕ ↦
        ‖(C ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / α)‖ /
          ‖(C ^ k / (k.factorial : ℝ)) * Real.Gamma (1 + (k : ℝ) / α)‖)
      (g := fun k : ℕ ↦ (C * α / α ^ (1 / α)) * (α + (k : ℝ)) ^ (1 / α - 1))
      (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k ↦ ?_) ?_
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hy : (0 : ℝ) < 1 + (k : ℝ) / α := by positivity
      have hwend := gamma_add_le_rpow_mul_gamma' hy (by positivity)
        ((div_le_one hα_pos).mpr hα.le)
      rw [show (1 + (k : ℝ) / α) + 1 / α = 1 + ((k + 1 : ℕ) : ℝ) / α by push_cast; ring]
        at hwend
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos (k + 1)), abs_of_pos (hpos k)]
      have hrat :
          ((C ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / α)) /
            ((C ^ k / (k.factorial : ℝ)) * Real.Gamma (1 + (k : ℝ) / α)) =
          (C / ((k : ℝ) + 1)) *
            (Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / α) / Real.Gamma (1 + (k : ℝ) / α)) := by
        rw [pow_succ, Nat.factorial_succ]; push_cast
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hfac, hk1.ne', (Real.Gamma_pos_of_pos hy).ne']
      rw [hrat]
      have hαk : (0 : ℝ) < α + (k : ℝ) := by positivity
      have hck_le : C / ((k : ℝ) + 1) ≤ (C * α) / (α + (k : ℝ)) := by
        rw [div_le_div_iff₀ hk1 hαk]
        have hk_le : (k : ℝ) ≤ α * (k : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg k) hα.le
        have hck_mul : C * (k : ℝ) ≤ C * (α * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_le hC_pos.le
        linarith
      calc (C / ((k : ℝ) + 1)) *
            (Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / α) / Real.Gamma (1 + (k : ℝ) / α))
          ≤ (C / ((k : ℝ) + 1)) * (1 + (k : ℝ) / α) ^ (1 / α) := by
            gcongr; exact (div_le_iff₀ (Real.Gamma_pos_of_pos hy)).mpr hwend
        _ = (C / ((k : ℝ) + 1)) * ((α + (k : ℝ)) ^ (1 / α) / α ^ (1 / α)) := by
            rw [show 1 + (k : ℝ) / α = (α + (k : ℝ)) / α by field_simp [hα_pos.ne'],
              Real.div_rpow hαk.le hα_pos.le]
        _ ≤ ((C * α) / (α + (k : ℝ))) * ((α + (k : ℝ)) ^ (1 / α) / α ^ (1 / α)) :=
            mul_le_mul_of_nonneg_right hck_le (by positivity)
        _ = (C * α / α ^ (1 / α)) * (α + (k : ℝ)) ^ (1 / α - 1) := by
            rw [Real.rpow_sub hαk, Real.rpow_one]; ring
    · have hexp : 1 / α - 1 < 0 := sub_neg.mpr ((div_lt_one hα_pos).mpr hα)
      have hadd : Tendsto (fun k : ℕ ↦ α + (k : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop α tendsto_natCast_atTop_atTop
      simpa [sub_eq_add_neg, add_comm] using
        ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hadd).const_mul
          (C * α / α ^ (1 / α))

private lemma exp_rot_cis_eq {α : ℝ} (hα : α ≠ 0) :
    ((-(Real.sin (Real.pi / (2 * α))) : ℝ) : ℂ) +
        ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) * Complex.I =
      Complex.exp (((Real.pi * (α + 1) / (2 * α) : ℝ) : ℂ) * Complex.I) := by
  have hang : Real.pi * (α + 1) / (2 * α) = Real.pi / (2 * α) + Real.pi / 2 := by
    field_simp [hα]; ring
  rw [Complex.exp_ofReal_mul_I, hang, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Complex.ofReal_neg]

private lemma linear_le_mul_rpow_add {α b : ℝ} (hα : 1 < α) (hb : 0 < b) (c : ℝ) {y : ℝ}
    (hy : 0 < y) :
    c * y ≤ b * y ^ α + |c| * (|c| / b + 1) ^ (1 / (α - 1)) := by
  have hα1 : 0 < α - 1 := by linarith
  let R : ℝ := (|c| / b + 1) ^ (1 / (α - 1))
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  rcases le_total y R with hsmall | hlarge
  · have hcy : c * y ≤ |c| * R :=
      le_trans (le_abs_self _)
        (by rw [abs_mul, abs_of_pos hy]; exact mul_le_mul_of_nonneg_left hsmall (abs_nonneg c))
    linarith [mul_nonneg hb.le (Real.rpow_nonneg hy.le α)]
  · have hR_pow : R ^ (α - 1) = |c| / b + 1 := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα1.ne', Real.rpow_one]
    have hy_pow : |c| / b ≤ y ^ (α - 1) := by
      have hle : R ^ (α - 1) ≤ y ^ (α - 1) := Real.rpow_le_rpow hR_nonneg hlarge hα1.le
      linarith
    have hc_le : |c| ≤ b * y ^ (α - 1) := by linarith [(div_le_iff₀ hb).mp hy_pow]
    have hcy : c * y ≤ b * y ^ α := by
      calc c * y ≤ |c| * y := le_trans (le_abs_self _) (by rw [abs_mul, abs_of_pos hy])
        _ ≤ (b * y ^ (α - 1)) * y := mul_le_mul_of_nonneg_right hc_le hy.le
        _ = b * (y ^ (α - 1) * y) := by ring
        _ = b * y ^ α := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    linarith [mul_nonneg (abs_nonneg c) hR_nonneg]

private lemma integrability_sin_exp_weibullRate {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (a c : ℝ) :
    Integrable (fun y : ℝ ↦ Real.sin (a * y) * Real.exp (c * y))
      (weibullRateMeasure α t) := by
  have hα_pos : 0 < α := by linarith
  let C : ℝ := |c| * (|c| / (t / 2) + 1) ^ (1 / (α - 1))
  rw [weibullRateMeasure_def, TauCeti.Probability.integrable_weibullMeasure_iff]
  have hdom_Ioi : IntegrableOn
      (fun y : ℝ ↦ (α * t * Real.exp C) * (y ^ (α - 1) * Real.exp (-(t / 2) * y ^ α)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hα_pos (half_pos ht)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y •
        (Real.sin (a * y) * Real.exp (c * y))) volume :=
    ((TauCeti.Probability.measurable_weibullPDFReal α (t ^ (-(1 / α)))).mul
      ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).aestronglyMeasurable
  have hzero : EqOn
      (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y •
        (Real.sin (a * y) * Real.exp (c * y)))
      (fun _ ↦ (0 : ℝ)) (Iic (0 : ℝ)) := fun y (hy : y ≤ 0) ↦ by
    simp [TauCeti.Probability.weibullPDFReal_of_nonpos hy]
  have hIic : IntegrableOn
      (fun y : ℝ ↦ TauCeti.Probability.weibullPDFReal α (t ^ (-(1 / α))) y •
        (Real.sin (a * y) * Real.exp (c * y)))
      (Iic (0 : ℝ)) volume :=
    integrableOn_zero.congr_fun hzero.symm measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  refine ⟨hIic, ?_⟩
  · refine hdom_Ioi.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [smul_eq_mul, weibullRate_pdf_of_pos hα_pos ht hy, Real.norm_eq_abs,
      abs_mul (_ * _ * _ * _), abs_mul (_ * _ * _), abs_mul (α * t),
      abs_mul (Real.sin (a * y)), abs_of_pos (mul_pos hα_pos ht),
      abs_of_pos (Real.rpow_pos_of_pos hy _),
      abs_of_pos (Real.exp_pos (-t * y ^ α)), abs_of_pos (Real.exp_pos (c * y))]
    have hlin := linear_le_mul_rpow_add hα (half_pos ht) c hy
    have hexp_le : -t * y ^ α + c * y ≤ -(t / 2) * y ^ α + C := by
      dsimp only [C]; linarith
    calc α * t * y ^ (α - 1) * Real.exp (-t * y ^ α) * (|Real.sin (a * y)| * Real.exp (c * y))
        ≤ α * t * y ^ (α - 1) * Real.exp (-t * y ^ α) * (1 * Real.exp (c * y)) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = α * t * y ^ (α - 1) * Real.exp (-t * y ^ α + c * y) := by
          rw [one_mul, mul_assoc, ← Real.exp_add]
      _ ≤ α * t * y ^ (α - 1) * Real.exp (-(t / 2) * y ^ α + C) := by
          gcongr
      _ = (α * t * Real.exp C) * (y ^ (α - 1) * Real.exp (-(t / 2) * y ^ α)) := by
          rw [Real.exp_add]; ring

/-- Weibull expectation representation of the scaled generalized Airy function for `1 < α`,
`0 < t`, and `x ≠ 0`:
$$\frac{1}{(\alpha t)^{1/\alpha}} \mathrm{Ai}_\alpha\!\left(\frac{x}{(\alpha t)^{1/\alpha}}\right) =
  \frac{1}{\pi x} \mathbb{E}\!\left[\sin(a_\alpha x G_\alpha(1/t))
    e^{-b_\alpha x G_\alpha(1/t)}\right],$$
where $a_\alpha = \cos(\pi / (2\alpha))$ and $b_\alpha = \sin(\pi / (2\alpha))$. -/
theorem asymmetric_fractionalAiry_eq_weibull_expectation {α t : ℝ} (hα : 1 < α) (ht : 0 < t)
    {x : ℝ} (hx : x ≠ 0) :
    ((α * t) ^ (1 / α))⁻¹ * fractionalAiry α (x / (α * t) ^ (1 / α)) =
      (Real.pi * x)⁻¹ *
        ∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
          Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) ∂weibullRateMeasure α t := by
  have hα_pos : 0 < α := by linarith
  let μ : Measure ℝ := weibullRateMeasure α t
  let w : ℂ := ((-(Real.sin (Real.pi / (2 * α))) : ℝ) : ℂ) +
    ((Real.cos (Real.pi / (2 * α)) : ℝ) : ℂ) * Complex.I
  let wx : ℂ := w * (x : ℂ)
  have hw_exp : w = Complex.exp (((Real.pi * (α + 1) / (2 * α) : ℝ) : ℂ) * Complex.I) :=
    exp_rot_cis_eq hα_pos.ne'
  have hwx_norm : ‖wx‖ = |x| := by
    dsimp only [wx]; rw [norm_mul, hw_exp, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  let F : ℕ → ℝ → ℝ := fun k y ↦ (wx ^ k / (k.factorial : ℂ)).im * y ^ k
  have hptwise (y : ℝ) :
      Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
        Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) = ∑' k : ℕ, F k y := by
    have hsum_im :=
      (Complex.imCLM.hasSum (NormedSpace.expSeries_div_hasSum_exp (wx * (y : ℂ)))).tsum_eq
    dsimp only [Complex.imCLM_apply] at hsum_im
    have hexp_im : (Complex.exp (wx * (y : ℂ))).im =
        Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
          Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) := by
      have harg : wx * (y : ℂ) =
          ((-(Real.sin (Real.pi / (2 * α)) * x * y) : ℝ) : ℂ) +
            ((Real.cos (Real.pi / (2 * α)) * x * y : ℝ) : ℂ) * Complex.I := by
        dsimp only [wx, w]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, zero_add,
        mul_one]
      ring
    rw [← hexp_im, Complex.exp_eq_exp_ℂ, ← hsum_im]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    have hyk : ((wx * (y : ℂ)) ^ k / (k.factorial : ℂ)) =
        ((y ^ k : ℝ) : ℂ) * (wx ^ k / (k.factorial : ℂ)) := by
      rw [mul_pow, ← Complex.ofReal_pow]; ring
    rw [hyk, Complex.im_ofReal_mul, mul_comm]
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (TauCeti.Probability.integrable_pow_weibullMeasure α (t ^ (-(1 / α))) k).const_mul _
  have hF_norm_le (k : ℕ) :
      ∫ y, ‖F k y‖ ∂μ ≤ ((|x| * t ^ (-(1 / α))) ^ k / (k.factorial : ℝ)) *
        Real.Gamma (1 + (k : ℝ) / α) := by
    have hae : ∀ᵐ y ∂μ, ‖F k y‖ = |(wx ^ k / (k.factorial : ℂ)).im| * y ^ k := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure α (t ^ (-(1 / α)))] with y hy
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hy]
    rw [integral_congr_ae hae, integral_const_mul, integral_pow_weibullRateMeasure hα_pos ht k]
    have him_le : |(wx ^ k / (k.factorial : ℂ)).im| ≤ |x| ^ k / (k.factorial : ℝ) := by
      calc |(wx ^ k / (k.factorial : ℂ)).im| ≤ ‖wx ^ k / (k.factorial : ℂ)‖ :=
            Complex.abs_im_le_norm _
        _ = |x| ^ k / (k.factorial : ℝ) := by
            rw [norm_div, norm_pow, hwx_norm, Complex.norm_natCast]
    calc |(wx ^ k / (k.factorial : ℂ)).im| *
          ((t ^ (-(1 / α))) ^ k * Real.Gamma (1 + (k : ℝ) / α))
        ≤ (|x| ^ k / (k.factorial : ℝ)) *
            ((t ^ (-(1 / α))) ^ k * Real.Gamma (1 + (k : ℝ) / α)) := by gcongr
      _ = ((|x| * t ^ (-(1 / α))) ^ k / (k.factorial : ℝ)) *
            Real.Gamma (1 + (k : ℝ) / α) := by rw [mul_pow]; ring
  have hF_sum_norm : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
      (summable_rpow_div_factorial_mul_gamma_one_add hα (by positivity))
  have hcoeff_sum : Summable fun k : ℕ ↦
      (wx ^ k / (k.factorial : ℂ)).im * ((t ^ (-(1 / α))) ^ k * Real.Gamma (1 + (k : ℝ) / α)) := by
    refine (Summable.of_norm_bounded hF_sum_norm fun _ ↦ norm_integral_le_integral_norm _).congr
      fun k ↦ ?_
    dsimp only [F]; rw [integral_const_mul, integral_pow_weibullRateMeasure hα_pos ht k]
  have hint_tsum :
      (∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
        Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) ∂μ) =
        ∑' k : ℕ, (wx ^ k / (k.factorial : ℂ)).im *
          ((t ^ (-(1 / α))) ^ k * Real.Gamma (1 + (k : ℝ) / α)) := by
    rw [integral_congr_ae (Eventually.of_forall hptwise),
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]; rw [integral_const_mul, integral_pow_weibullRateMeasure hα_pos ht k]
  change ((α * t) ^ (1 / α))⁻¹ * fractionalAiry α (x / (α * t) ^ (1 / α)) =
    (Real.pi * x)⁻¹ *
      ∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
        Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)) ∂μ
  rw [hint_tsum, hcoeff_sum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_im, zero_mul, zero_add]
  rw [fractionalAiry_eq_tsum hα (x / (α * t) ^ (1 / α)), ← mul_assoc,
    inv_rpow_prefactor_eq hα_pos ht, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hwx_pow :
      (wx ^ (k + 1) / ((k + 1).factorial : ℂ)).im =
        (x ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
    have hpow : wx ^ (k + 1) = ((x ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [wx]; rw [mul_pow, hw_exp, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, mul_comm]
      congr 2; push_cast; ring
    have heq_div : wx ^ (k + 1) / ((k + 1).factorial : ℂ) =
        (((x ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α) : ℝ) : ℂ) * Complex.I) := by
      rw [hpow]; push_cast; ring
    rw [heq_div, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  have hgamma_step : Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / α) =
      (((k : ℝ) + 1) / α) * Real.Gamma (((k : ℝ) + 1) / α) := by
    rw [show 1 + ((k + 1 : ℕ) : ℝ) / α = (((k : ℝ) + 1) / α) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hwx_pow, hgamma_step, Nat.factorial_succ, div_pow, Real.rpow_neg ht.le,
    Real.mul_rpow hα_pos.le ht.le, mul_pow]
  have hα_cancel : ((α ^ (1 / α)) ^ k)⁻¹ * α ^ ((k : ℝ) / α) = 1 := by
    rw [← Real.rpow_mul_natCast hα_pos.le, one_div_mul_eq_div,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hα_pos _).ne']
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have ht1 : t ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_succ x k, inv_pow, pow_succ (t ^ (1 / α)) k]
  symm
  calc (Real.pi * x)⁻¹ *
        ((x ^ k * x / (((k : ℝ) + 1) * (k.factorial : ℝ))) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) *
          (((t ^ (1 / α)) ^ k * t ^ (1 / α))⁻¹ *
            ((((k : ℝ) + 1) / α) * Real.Gamma (((k : ℝ) + 1) / α))))
      = ((α * Real.pi * t ^ (1 / α))⁻¹ * (x ^ k / (k.factorial : ℝ))) *
          (((t ^ (1 / α)) ^ k)⁻¹ * 1) * Real.Gamma (((k : ℝ) + 1) / α) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
        simp only [div_eq_mul_inv, mul_inv]
        field_simp [Real.pi_ne_zero, hx, hk1, hα_pos.ne', ht1, hfac]
    _ = ((α * Real.pi * t ^ (1 / α))⁻¹ * (x ^ k / (k.factorial : ℝ))) *
          (((t ^ (1 / α)) ^ k)⁻¹ * (((α ^ (1 / α)) ^ k)⁻¹ * α ^ ((k : ℝ) / α))) *
          Real.Gamma (((k : ℝ) + 1) / α) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by rw [hα_cancel]
    _ = (α * Real.pi * t ^ (1 / α))⁻¹ *
          ((x ^ k / ((α ^ (1 / α)) ^ k * (t ^ (1 / α)) ^ k) * α ^ ((k : ℝ) / α) /
            (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) *
            Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring

/-- Weibull expectation representation of the asymmetric fractional Airy pseudo-density kernel
for `1 < α`, `0 < t`, `p : ℝ`, and `x ≠ 0`:
$$u_{2\alpha, p}(x, t) = \frac{1}{\pi x} \mathbb{E}\!\left[\sin(a_\alpha x G_\alpha(1/t))
  \left(p e^{b_\alpha x G_\alpha(1/t)} + (1 - p) e^{-b_\alpha x G_\alpha(1/t)}\right)\right].$$ -/
theorem asymmetricFractionalAiryKernel_eq_weibull_expectation {α t : ℝ} (hα : 1 < α)
    (ht : 0 < t) (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    asymmetricFractionalAiryKernel α p x t =
      (Real.pi * x)⁻¹ *
        ∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
          (p * Real.exp (Real.sin (Real.pi / (2 * α)) * x * y) +
            (1 - p) * Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y)))
          ∂weibullRateMeasure α t := by
  have hneg := asymmetric_fractionalAiry_eq_weibull_expectation hα ht (neg_ne_zero.mpr hx)
  have hpos := asymmetric_fractionalAiry_eq_weibull_expectation hα ht hx
  have hint1 := (integrability_sin_exp_weibullRate hα ht (Real.cos (Real.pi / (2 * α)) * x)
    (Real.sin (Real.pi / (2 * α)) * x)).const_mul p
  have hint2 := (integrability_sin_exp_weibullRate hα ht (Real.cos (Real.pi / (2 * α)) * x)
    (-(Real.sin (Real.pi / (2 * α)) * x))).const_mul (1 - p)
  have hneg' :
      ((α * t) ^ (1 / α))⁻¹ * fractionalAiry α (-x / (α * t) ^ (1 / α)) =
        (Real.pi * x)⁻¹ *
          ∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
            Real.exp (Real.sin (Real.pi / (2 * α)) * x * y) ∂weibullRateMeasure α t := by
    rw [hneg]
    have hcongr :
        (∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * (-x) * y) *
          Real.exp (-(Real.sin (Real.pi / (2 * α)) * (-x) * y)) ∂weibullRateMeasure α t) =
        -(∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
          Real.exp (Real.sin (Real.pi / (2 * α)) * x * y) ∂weibullRateMeasure α t) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [show Real.cos (Real.pi / (2 * α)) * (-x) * y =
          -(Real.cos (Real.pi / (2 * α)) * x * y) by ring, Real.sin_neg,
        show -(Real.sin (Real.pi / (2 * α)) * (-x) * y) =
          Real.sin (Real.pi / (2 * α)) * x * y by ring]
      ring
    rw [hcongr]
    ring
  rw [asymmetricFractionalAiryKernel_def, mul_add, ← mul_assoc, mul_comm _ p, mul_assoc, hneg',
    ← mul_assoc ((α * t) ^ (1 / α))⁻¹, mul_comm _ (1 - p), mul_assoc (1 - p), hpos,
    ← mul_assoc p, ← mul_assoc (1 - p), mul_comm p, mul_comm (1 - p), mul_assoc (Real.pi * x)⁻¹ p,
    mul_assoc (Real.pi * x)⁻¹ (1 - p), ← mul_add, ← integral_const_mul, ← integral_const_mul]
  have hint2' : Integrable
      (fun y : ℝ ↦ (1 - p) * (Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
        Real.exp (-(Real.sin (Real.pi / (2 * α)) * x * y))))
      (weibullRateMeasure α t) := by
    refine hint2.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show -(Real.sin (Real.pi / (2 * α)) * x) * y =
      -(Real.sin (Real.pi / (2 * α)) * x * y) by ring]
  rw [← integral_add hint1 hint2']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only
  ring

/-- Weibull expectation representation of the symmetric fractional Airy pseudo-density kernel
for `1 < α`, `0 < t`, and `x ≠ 0`:
$$u_{2\alpha}(x, t) = \frac{1}{\pi x} \mathbb{E}\!\left[\sin(a_\alpha x G_\alpha(1/t))
  \cosh(b_\alpha x G_\alpha(1/t))\right].$$ -/
theorem symmetricFractionalAiryKernel_eq_weibull_expectation {α t : ℝ} (hα : 1 < α)
    (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    symmetricFractionalAiryKernel α x t =
      (Real.pi * x)⁻¹ *
        ∫ y, Real.sin (Real.cos (Real.pi / (2 * α)) * x * y) *
          Real.cosh (Real.sin (Real.pi / (2 * α)) * x * y) ∂weibullRateMeasure α t := by
  rw [← asymmetricFractionalAiryKernel_half,
    asymmetricFractionalAiryKernel_eq_weibull_expectation hα ht (1 / 2) hx]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.cosh_eq]
  ring

/-- Weibull expectation representation for integer orders `n ≥ 2`, `0 < t`, and `x ≠ 0`. -/
theorem symmetricFractionalAiryKernel_nat_eq_weibull_expectation {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    symmetricFractionalAiryKernel n x t =
      (Real.pi * x)⁻¹ *
        ∫ y, Real.sin (Real.cos (Real.pi / (2 * (n : ℝ))) * x * y) *
          Real.cosh (Real.sin (Real.pi / (2 * (n : ℝ))) * x * y)
          ∂weibullRateMeasure n t :=
  symmetricFractionalAiryKernel_eq_weibull_expectation (by exact_mod_cast hn) ht hx

/-! ### 4. Exponential Specialization & Complex Gaussian Direct Proof -/

/-- Improper integral form of the unit-exponential fourth-order Fresnel identity for `0 < t`
and `x ≠ 0`:
$$\frac{1}{\pi x} \int_0^{+\infty} \sin\!\left(x\sqrt{\frac{y}{2t}}\right)
  \cosh\!\left(x\sqrt{\frac{y}{2t}}\right) e^{-y}\,\mathrm{d}y =
  \frac{1}{2\sqrt{\pi t}} \cos\!\left(\frac{x^2}{4t} - \frac{\pi}{4}\right).$$ -/
theorem integral_Ioi_sin_cosh_exp_neg_eq {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    (Real.pi * x)⁻¹ *
      ∫ y in Ioi (0 : ℝ), Real.sin (x * Real.sqrt (y / (2 * t))) *
        Real.cosh (x * Real.sqrt (y / (2 * t))) * Real.exp (-y) =
      (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) := by
  have hweib :=
    symmetricFractionalAiryKernel_eq_weibull_expectation (by norm_num : (1 : ℝ) < 2) ht hx
  rw [symmetricFractionalAiryKernel_two_eq ht x,
    integral_weibullRateMeasure_eq (by norm_num : (0 : ℝ) < 2) ht] at hweib
  rw [hweib]
  congr 1
  let f : ℝ → ℝ := fun y ↦ t * y ^ 2
  have hbij : BijOn f (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
    refine ⟨fun y (hy : 0 < y) ↦ mul_pos ht (sq_pos_of_pos hy), ?_, ?_⟩
    · intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) heq
      have hsq : y₁ ^ 2 = y₂ ^ 2 := mul_left_cancel₀ ht.ne' heq
      nlinarith
    · intro z (hz : 0 < z)
      refine ⟨Real.sqrt (z / t), Real.sqrt_pos.mpr (div_pos hz ht), ?_⟩
      dsimp only [f]; rw [Real.sq_sqrt (div_nonneg hz.le ht.le), mul_div_cancel₀ _ ht.ne']
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt f (2 * t * y) (Ioi (0 : ℝ)) y := fun y _ ↦
    HasDerivAt.hasDerivWithinAt
      (((hasDerivAt_pow 2 y).const_mul t).congr_deriv (by ring))
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hbij.injOn
    (fun z : ℝ ↦ Real.sin (x * Real.sqrt (z / (2 * t))) *
      Real.cosh (x * Real.sqrt (z / (2 * t))) * Real.exp (-z))
  rw [hbij.image_eq] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hsqrt : Real.sqrt (f y / (2 * t)) = y * (Real.sqrt 2 / 2) := by
    dsimp only [f]
    have h1 : t * y ^ 2 / (2 * t) = y ^ 2 / 2 := by field_simp [ht.ne']
    have h2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [inv_eq_iff_eq_inv]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [h1, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy.le, div_eq_mul_inv, h2]
  have harg : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
  simp only [abs_of_pos (by positivity : 0 < 2 * t * y), smul_eq_mul, hsqrt, harg,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    show y ^ ((2 : ℝ) - 1) = y by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]]
  dsimp only [f]
  have hs_arg : x * (y * (Real.sqrt 2 / 2)) = Real.sqrt 2 / 2 * x * y := by ring
  have hexp_arg : -(t * y ^ 2) = -t * y ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  rw [hs_arg, hexp_arg]
  ring

/-- Unit-exponential expectation identity for the fourth-order Fresnel kernel for `0 < t`
and `x ≠ 0`:
$$\frac{1}{\pi x} \mathbb{E}\!\left[\sin\!\left(x\sqrt{\frac{Z}{2t}}\right)
  \cosh\!\left(x\sqrt{\frac{Z}{2t}}\right)\right] =
  \frac{1}{2\sqrt{\pi t}} \cos\!\left(\frac{x^2}{4t} - \frac{\pi}{4}\right)$$
for $Z \sim \mathrm{Exp}(1)$. -/
theorem expMeasure_one_sin_cosh_eq {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    (Real.pi * x)⁻¹ *
      ∫ z, Real.sin (x * Real.sqrt (z / (2 * t))) *
        Real.cosh (x * Real.sqrt (z / (2 * t))) ∂ProbabilityTheory.expMeasure 1 =
      (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) := by
  have hexp_eq : ProbabilityTheory.expMeasure 1 = weibullRateMeasure 1 1 := by
    rw [weibullRateMeasure_def, Real.one_rpow,
      TauCeti.Probability.weibullMeasure_one_eq_expMeasure 1, inv_one]
  rw [hexp_eq, integral_weibullRateMeasure_eq one_pos one_pos,
    ← integral_Ioi_sin_cosh_exp_neg_eq ht hx]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [smul_eq_mul]
  simp only [one_mul, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, neg_mul]
  ring

private lemma norm_cexp_neg_sq_add_mul_le (A : ℂ) (w : ℝ) :
    ‖Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))‖ ≤
      Real.exp ((A.re) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  rw [Complex.norm_exp, show (-(w : ℂ) ^ 2 + A * (w : ℂ)).re = -w ^ 2 + A.re * w by simp [sq],
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (w - A.re)])

private lemma integrable_cexp_neg_sq_add_mul (A : ℂ) :
    Integrable fun w : ℝ ↦ Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall (norm_cexp_neg_sq_add_mul_le A))

private lemma integrable_mul_cexp_neg_sq_add_mul (A : ℂ) :
    Integrable fun w : ℝ ↦ (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) := by
  refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.const_mul
    (Real.exp ((A.re) ^ 2 / 2))).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  refine Eventually.of_forall fun w ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc |w| * ‖Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))‖
      ≤ |w| * (Real.exp ((A.re) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_cexp_neg_sq_add_mul_le A w) (abs_nonneg w)
    _ = Real.exp ((A.re) ^ 2 / 2) * (|w| * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by ring

private lemma integral_mul_cexp_eq_half_mul (A : ℂ) :
    (∫ w : ℝ, (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))) =
      (A / 2) * ∫ w : ℝ, Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) := by
  let g : ℝ → ℂ := fun w ↦ -(1 / 2 : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))
  let g' : ℝ → ℂ := fun w ↦ ((w : ℂ) - A / 2) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))
  have hderiv (w : ℝ) : HasDerivAt g (g' w) w := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) ^ 2 + A * (t : ℂ)) (-2 * (w : ℂ) + A) w :=
      ((h1.pow 2).neg.add (h1.const_mul A)).congr_deriv (by ring)
    exact (((Complex.hasDerivAt_exp (-(w : ℂ) ^ 2 + A * (w : ℂ))).comp w hpoly).const_mul
      (-(1 / 2 : ℂ))).congr_deriv (by dsimp only [g']; ring)
  have hlim_zero : Tendsto (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0))
  have hbound (w : ℝ) :
      ‖g w‖ ≤ (1 / 2 * Real.exp ((A.re) ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
    dsimp only [g]; rw [norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * ‖Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ))‖
        ≤ (1 / 2 : ℝ) * (Real.exp ((A.re) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_cexp_neg_sq_add_mul_le A w) (by norm_num)
      _ = (1 / 2 * Real.exp ((A.re) ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by ring
  have hg_top : Tendsto g atTop (𝓝 0) :=
    squeeze_zero_norm hbound
      (by simpa using hlim_zero.const_mul (1 / 2 * Real.exp ((A.re) ^ 2 / 2)))
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hlim_bot : Tendsto (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)) atBot (𝓝 0) := by
      have hev : (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)) =
          fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (-w) ^ 2) := by ext w; ring_nf
      rw [hev]; exact hlim_zero.comp tendsto_neg_atBot_atTop
    exact squeeze_zero_norm hbound
      (by simpa using hlim_bot.const_mul (1 / 2 * Real.exp ((A.re) ^ 2 / 2)))
  have hg'_eq : g' = fun w : ℝ ↦
      (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) -
        (A / 2) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) := by
    ext w; dsimp only [g']; ring
  have hg'_int : Integrable g' := by
    rw [hg'_eq]
    exact (integrable_mul_cexp_neg_sq_add_mul A).sub
      ((integrable_cexp_neg_sq_add_mul A).const_mul _)
  have hIoi :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun w _ ↦ hderiv w) hg'_int.integrableOn hg_top
  have hIic :=
    integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (fun w _ ↦ hderiv w) hg'_int.integrableOn hg_bot
  have htot : ∫ w : ℝ, g' w = 0 := by
    rw [← integral_add_compl measurableSet_Iic hg'_int, compl_Iic, hIic, hIoi]
    ring
  rw [hg'_eq, integral_sub (integrable_mul_cexp_neg_sq_add_mul A)
    ((integrable_cexp_neg_sq_add_mul A).const_mul _), integral_const_mul] at htot
  exact sub_eq_zero.mp htot

/-- Complex-shifted first Gaussian moment identity for `A : ℂ`:
$$\int_{-\infty}^{+\infty} w e^{-w^2 + A w}\,\mathrm{d}w =
  \frac{A \sqrt{\pi}}{2} e^{A^2 / 4}, \qquad A \in \mathbb{C}.$$ -/
theorem complex_gaussian_linear_moment (A : ℂ) :
    ∫ w : ℝ, (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A * (w : ℂ)) =
      A * Real.sqrt Real.pi / 2 * Complex.exp (A ^ 2 / 4) := by
  let F : ℂ → ℂ := fun z ↦ ∫ w : ℝ, Complex.exp (-(w : ℂ) ^ 2 + z * (w : ℂ))
  have hF_deriv (z₀ : ℂ) :
      HasDerivAt F (∫ w : ℝ, (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + z₀ * (w : ℂ))) z₀ := by
    let R : ℝ := ‖z₀‖ + 1
    let F' : ℂ → ℝ → ℂ := fun z w ↦ (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + z * (w : ℂ))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z ↦ (integrable_cexp_neg_sq_add_mul z).aestronglyMeasurable)
      (integrable_cexp_neg_sq_add_mul z₀)
      (integrable_mul_cexp_neg_sq_add_mul z₀).aestronglyMeasurable
      (Eventually.of_forall fun w z (hz : z ∈ Metric.ball z₀ 1) ↦ ?_)
      ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.const_mul
        (Real.exp (R ^ 2 / 2)))
      (Eventually.of_forall fun w z _ ↦ ?_)).2
    · dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hzR : |z.re| ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have htri := norm_le_insert' z z₀
        calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          _ ≤ R := by dsimp only [R]; linarith
      have hsq_le : (z.re) ^ 2 / 2 ≤ R ^ 2 / 2 := by
        have h1 : z.re ^ 2 ≤ R ^ 2 := by
          nlinarith [abs_nonneg z.re, le_abs_self z.re, neg_le_abs z.re]
        linarith
      calc |w| * ‖Complex.exp (-(w : ℂ) ^ 2 + z * (w : ℂ))‖
          ≤ |w| * (Real.exp ((z.re) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) :=
            mul_le_mul_of_nonneg_left (norm_cexp_neg_sq_add_mul_le z w) (abs_nonneg w)
        _ ≤ |w| * (Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by gcongr
        _ = Real.exp (R ^ 2 / 2) * (|w| * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by ring
    · dsimp only [F']
      have hlin : HasDerivAt (fun u : ℂ ↦ -(w : ℂ) ^ 2 + u * (w : ℂ)) (w : ℂ) z := by
        simpa using ((hasDerivAt_id z).mul_const (w : ℂ)).const_add (-(w : ℂ) ^ 2)
      exact ((Complex.hasDerivAt_exp (-(w : ℂ) ^ 2 + z * (w : ℂ))).comp z hlin).congr_deriv
        (by ring)
  let H : ℂ → ℂ := fun z ↦ F z * Complex.exp (-z ^ 2 / 4)
  have hH_deriv (z : ℂ) : HasDerivAt H 0 z := by
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u ^ 2 / 4))
        (-(z / 2) * Complex.exp (-z ^ 2 / 4)) z := by
      have hp : HasDerivAt (fun u : ℂ ↦ -u ^ 2 / 4) (-(z / 2)) z :=
        ((hasDerivAt_pow 2 z).neg.div_const 4).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_exp (-z ^ 2 / 4)).comp z hp).congr_deriv (by ring)
    exact ((hF_deriv z).mul hexp).congr_deriv
      (by dsimp only [F]; rw [integral_mul_cexp_eq_half_mul z]; ring)
  have hH_const : H A = H 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hH_deriv z).differentiableAt)
      (fun z ↦ (hH_deriv z).deriv) A 0
  have hF0 : F 0 = (Real.sqrt Real.pi : ℂ) := by
    dsimp only [F]
    have hcongr : (fun w : ℝ ↦ Complex.exp (-(w : ℂ) ^ 2 + (0 : ℂ) * (w : ℂ))) =
        fun w : ℝ ↦ ((Real.exp (-1 * w ^ 2) : ℝ) : ℂ) := by
      ext w; rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_exp]
      ring_nf
    rw [hcongr, integral_complex_ofReal, integral_gaussian 1, div_one]
  have hFA : F A = (Real.sqrt Real.pi : ℂ) * Complex.exp (A ^ 2 / 4) := by
    have hA : F A * Complex.exp (-A ^ 2 / 4) = (Real.sqrt Real.pi : ℂ) := by
      simpa [H, hF0] using hH_const
    calc F A = (F A * Complex.exp (-A ^ 2 / 4)) * Complex.exp (A ^ 2 / 4) := by
          rw [mul_assoc, ← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (Real.sqrt Real.pi : ℂ) * Complex.exp (A ^ 2 / 4) := by rw [hA]
  rw [integral_mul_cexp_eq_half_mul A]
  change (A / 2) * F A = _
  rw [hFA]; ring

/-- Independent direct complex-Gaussian proof of the unit-exponential fourth-order Fresnel
integral identity via $y = w^2$ and `complex_gaussian_linear_moment` for `0 < t` and `x ≠ 0`. -/
theorem expformula_int_direct_gaussian_proof {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    (Real.pi * x)⁻¹ *
      ∫ y in Ioi (0 : ℝ), Real.sin (x * Real.sqrt (y / (2 * t))) *
        Real.cosh (x * Real.sqrt (y / (2 * t))) * Real.exp (-y) =
      (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) := by
  let c : ℝ := x / Real.sqrt (2 * t)
  let g : ℝ → ℝ := fun w ↦ w * Real.sin (c * w) * Real.cosh (c * w) * Real.exp (-w ^ 2)
  have hbij : BijOn (fun w : ℝ ↦ w ^ 2) (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
    refine ⟨fun w (hw : 0 < w) ↦ sq_pos_of_pos hw,
      fun w₁ (hw₁ : 0 < w₁) w₂ (hw₂ : 0 < w₂) heq ↦ by dsimp only at heq; nlinarith,
      fun y (hy : 0 < y) ↦ ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (hasDerivAt_pow 2 w).hasDerivWithinAt) hbij.injOn
    (fun y : ℝ ↦ Real.sin (x * Real.sqrt (y / (2 * t))) *
      Real.cosh (x * Real.sqrt (y / (2 * t))) * Real.exp (-y))
  rw [hbij.image_eq] at hchg
  have hIoi_eq :
      (∫ y in Ioi (0 : ℝ), Real.sin (x * Real.sqrt (y / (2 * t))) *
        Real.cosh (x * Real.sqrt (y / (2 * t))) * Real.exp (-y)) =
      2 * ∫ w in Ioi (0 : ℝ), g w := by
    rw [hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    simp only [smul_eq_mul, Real.sqrt_div (sq_nonneg w), Real.sqrt_sq hw.le]
    rw [abs_of_pos (by positivity)]
    dsimp only [g, c]; ring
  have hg_even (w : ℝ) : g (-w) = g w := by
    dsimp only [g]; rw [mul_neg, Real.sin_neg, Real.cosh_neg, neg_sq]; ring
  have hg_int : Integrable g := by
    refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.const_mul
      (Real.exp (|c| ^ 2 / 2))).mono' (by fun_prop : Measurable g).aestronglyMeasurable ?_
    refine Eventually.of_forall fun w ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.cosh_pos _), Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcosh : Real.cosh (c * w) ≤ Real.exp (|c| * |w|) := by
      rw [Real.cosh_eq]
      have h1 : c * w ≤ |c| * |w| := le_trans (le_abs_self _) (by rw [abs_mul])
      have h2 : -(c * w) ≤ |c| * |w| := le_trans (neg_le_abs _) (by rw [abs_mul])
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hsq : |c| * |w| ≤ |c| ^ 2 / 2 + w ^ 2 / 2 := by
      have h1 : 0 ≤ (|w| - |c|) ^ 2 := sq_nonneg _
      have h2 : (|w| - |c|) ^ 2 = |w| ^ 2 - 2 * (|c| * |w|) + |c| ^ 2 := by ring
      have h3 : |w| ^ 2 = w ^ 2 := sq_abs w
      linarith
    have hexp_le : |c| * |w| + (-w ^ 2) ≤ |c| ^ 2 / 2 + (-(1 / 2 : ℝ) * w ^ 2) := by linarith
    calc |w| * |Real.sin (c * w)| * Real.cosh (c * w) * Real.exp (-w ^ 2)
        ≤ |w| * 1 * Real.exp (|c| * |w|) * Real.exp (-w ^ 2) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = |w| * Real.exp (|c| * |w| + (-w ^ 2)) := by rw [mul_one, mul_assoc, ← Real.exp_add]
      _ ≤ |w| * Real.exp (|c| ^ 2 / 2 + (-(1 / 2 : ℝ) * w ^ 2)) := by
          gcongr
      _ = Real.exp (|c| ^ 2 / 2) * (|w| * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by
          rw [Real.exp_add]; ring
  have hIic_eq : ∫ w in Iic (0 : ℝ), g w = ∫ w in Ioi (0 : ℝ), g w := by
    have hcomp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hset : ∫ w in Iic (0 : ℝ), g w = ∫ w in Ioi (0 : ℝ), g (-w) := by
      rw [← hcomp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iic 0),
        show (Neg.neg) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) by ext w; simp, integral_Ici_eq_integral_Ioi]
    rw [hset]; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ hg_even w
  have hfull : 2 * ∫ w in Ioi (0 : ℝ), g w = ∫ w : ℝ, g w := by
    rw [← integral_add_compl measurableSet_Iic hg_int, compl_Iic, hIic_eq, two_mul]
  let A1 : ℂ := ((c : ℝ) : ℂ) * (1 + Complex.I)
  let A2 : ℂ := ((c : ℝ) : ℂ) * (Complex.I - 1)
  have hdecomp (w : ℝ) :
      ((g w : ℝ) : ℂ) =
        (1 / (4 * Complex.I)) *
          ((w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A1 * (w : ℂ)) +
           (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + A2 * (w : ℂ)) -
           (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + (-A2) * (w : ℂ)) -
           (w : ℂ) * Complex.exp (-(w : ℂ) ^ 2 + (-A1) * (w : ℂ))) := by
    dsimp only [g]; push_cast
    rw [Complex.sin, Complex.cosh]
    have hsplit_exp (z : ℂ) : Complex.exp (-(w : ℂ) ^ 2 + z * (w : ℂ)) =
        Complex.exp (-(w : ℂ) ^ 2) * Complex.exp (z * (w : ℂ)) := Complex.exp_add _ _
    rw [hsplit_exp A1, hsplit_exp A2, hsplit_exp (-A2), hsplit_exp (-A1)]
    have he1 : Complex.exp (A1 * (w : ℂ)) =
        Complex.exp ((c : ℂ) * (w : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * (w : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [A1]; ring
    have he2 : Complex.exp (A2 * (w : ℂ)) =
        Complex.exp ((c : ℂ) * (w : ℂ) * Complex.I) * Complex.exp (-((c : ℂ) * (w : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [A2]; ring
    have he3 : Complex.exp ((-A2) * (w : ℂ)) =
        Complex.exp (-((c : ℂ) * (w : ℂ) * Complex.I)) * Complex.exp ((c : ℂ) * (w : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [A2]; ring
    have he4 : Complex.exp ((-A1) * (w : ℂ)) =
        Complex.exp (-((c : ℂ) * (w : ℂ) * Complex.I)) * Complex.exp (-((c : ℂ) * (w : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [A1]; ring
    rw [he1, he2, he3, he4]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc_int :
      (∫ w : ℝ, ((g w : ℝ) : ℂ)) =
        (1 / (4 * Complex.I)) *
          ((A1 * Real.sqrt Real.pi * Complex.exp (A1 ^ 2 / 4)) +
           (A2 * Real.sqrt Real.pi * Complex.exp (A2 ^ 2 / 4))) := by
    rw [integral_congr_ae (Eventually.of_forall hdecomp), integral_const_mul,
      integral_sub, integral_sub, integral_add,
      complex_gaussian_linear_moment A1, complex_gaussian_linear_moment A2,
      complex_gaussian_linear_moment (-A2), complex_gaussian_linear_moment (-A1)]
    · congr 1; ring
    · exact integrable_mul_cexp_neg_sq_add_mul A1
    · exact integrable_mul_cexp_neg_sq_add_mul A2
    · exact (integrable_mul_cexp_neg_sq_add_mul A1).add (integrable_mul_cexp_neg_sq_add_mul A2)
    · exact integrable_mul_cexp_neg_sq_add_mul (-A2)
    · exact ((integrable_mul_cexp_neg_sq_add_mul A1).add
          (integrable_mul_cexp_neg_sq_add_mul A2)).sub
        (integrable_mul_cexp_neg_sq_add_mul (-A2))
    · exact integrable_mul_cexp_neg_sq_add_mul (-A1)
  have hcsq : ((c : ℝ) : ℂ) ^ 2 = ((x ^ 2 / (2 * t) : ℝ) : ℂ) := by
    dsimp only [c]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
  have hA1_sq : A1 ^ 2 / 4 = (((x ^ 2 / (4 * t) : ℝ) : ℂ)) * Complex.I := by
    calc A1 ^ 2 / 4 = ((c : ℝ) : ℂ) ^ 2 * (1 + 2 * Complex.I + Complex.I ^ 2) / 4 := by
          dsimp only [A1]; ring
      _ = ((x ^ 2 / (2 * t) : ℝ) : ℂ) * (2 * Complex.I) / 4 := by rw [hcsq, Complex.I_sq]; ring
      _ = (((x ^ 2 / (4 * t) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  have hA2_sq : A2 ^ 2 / 4 = (((-(x ^ 2 / (4 * t)) : ℝ) : ℂ)) * Complex.I := by
    calc A2 ^ 2 / 4 = ((c : ℝ) : ℂ) ^ 2 * (Complex.I ^ 2 - 2 * Complex.I + 1) / 4 := by
          dsimp only [A2]; ring
      _ = ((x ^ 2 / (2 * t) : ℝ) : ℂ) * (-2 * Complex.I) / 4 := by rw [hcsq, Complex.I_sq]; ring
      _ = (((-(x ^ 2 / (4 * t)) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [hIoi_eq, hfull, ← Complex.ofReal_re (∫ w : ℝ, g w), ← integral_complex_ofReal,
    hc_int, hA1_sq, hA2_sq]
  let θ : ℝ := x ^ 2 / (4 * t)
  have htrig_c :
      (1 / (4 * Complex.I)) *
        (A1 * Real.sqrt Real.pi * Complex.exp ((θ : ℂ) * Complex.I) +
         A2 * Real.sqrt Real.pi * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) =
      (((x * Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)) *
        (Real.cos θ + Real.sin θ) : ℝ) : ℂ)) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp only [A1, A2, c]; push_cast
    have hsq2t : ((Real.sqrt (2 * t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    field_simp [Complex.I_ne_zero, hsq2t]; ring
  rw [htrig_c, Complex.ofReal_re]
  have hcos_shift : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.cos (θ - Real.pi / 4) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); linarith
    calc Real.cos θ + Real.sin θ
        = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.cos θ + Real.sin θ) := by rw [h2, one_mul]
      _ = Real.sqrt 2 * (Real.cos θ * (Real.sqrt 2 / 2) + Real.sin θ * (Real.sqrt 2 / 2)) := by
          ring
  rw [hcos_shift]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t, Real.sqrt_mul Real.pi_pos.le t]
  dsimp only [θ]
  field_simp [Real.pi_ne_zero, hx, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_ne_zero'.mpr ht, Real.sqrt_ne_zero'.mpr Real.pi_pos, ht.ne']
  rw [hsq_pi]

/-! ### 5. Cylinder-Set Signed Premeasure Functional -/

/-- Auxiliary iterated box integral for a transition kernel `K` starting from `(x₀, t₀)` over
remaining observation times `times` and intervals `bounds`. -/
def fresnelCylinderBoxIntegralFrom (K : ℝ → ℝ → ℝ) (x₀ t₀ : ℝ) :
    List ℝ → List (ℝ × ℝ) → ℝ
  | [], _ => 1
  | _, [] => 1
  | t₁ :: ts, (a₁, b₁) :: bs =>
      ∫ x₁ in a₁..b₁, K (x₁ - x₀) (t₁ - t₀) * fresnelCylinderBoxIntegralFrom K x₁ t₁ ts bs

/-- Definitional unfolding of `fresnelCylinderBoxIntegralFrom` on non-empty time/bound lists. -/
theorem fresnelCylinderBoxIntegralFrom_cons (K : ℝ → ℝ → ℝ) (x₀ t₀ t₁ : ℝ) (ts : List ℝ)
    (a₁ b₁ : ℝ) (bs : List (ℝ × ℝ)) :
    fresnelCylinderBoxIntegralFrom K x₀ t₀ (t₁ :: ts) ((a₁, b₁) :: bs) =
      ∫ x₁ in a₁..b₁, K (x₁ - x₀) (t₁ - t₀) * fresnelCylinderBoxIntegralFrom K x₁ t₁ ts bs :=
  rfl

/-- Cylinder-set signed premeasure functional from initial state `(x₀ = 0, t₀ = 0)`:
$$\mathbb{P}\!\left(\bigcap_{j=1}^m \{a_j \le x(t_j) \le b_j\}\right) =
  \int_{a_1}^{b_1}\!\cdots\!\int_{a_m}^{b_m}
    \prod_{j=1}^m u(x_j - x_{j-1}, t_j - t_{j-1})\,\mathrm{d}x_j.$$ -/
def fresnelCylinderBoxIntegral (K : ℝ → ℝ → ℝ) (times : List ℝ) (bounds : List (ℝ × ℝ)) : ℝ :=
  fresnelCylinderBoxIntegralFrom K 0 0 times bounds

/-- Definitional unfolding of `fresnelCylinderBoxIntegral`. -/
theorem fresnelCylinderBoxIntegral_def (K : ℝ → ℝ → ℝ) (times : List ℝ)
    (bounds : List (ℝ × ℝ)) :
    fresnelCylinderBoxIntegral K times bounds =
      fresnelCylinderBoxIntegralFrom K 0 0 times bounds :=
  rfl

/-- Empty-times normalization of `fresnelCylinderBoxIntegral`. -/
@[simp]
theorem fresnelCylinderBoxIntegral_nil_left (K : ℝ → ℝ → ℝ) (bounds : List (ℝ × ℝ)) :
    fresnelCylinderBoxIntegral K [] bounds = 1 :=
  rfl

/-- Empty-bounds normalization of `fresnelCylinderBoxIntegral`. -/
@[simp]
theorem fresnelCylinderBoxIntegral_nil_right (K : ℝ → ℝ → ℝ) (times : List ℝ) :
    fresnelCylinderBoxIntegral K times [] = 1 := by
  cases times <;> rfl

/-- Single-step reduction of `fresnelCylinderBoxIntegral`:
$\mathbb{P}(a_1 \le x(t_1) \le b_1) = \int_{a_1}^{b_1} K(x_1, t_1)\,\mathrm{d}x_1$. -/
@[simp]
theorem fresnelCylinderBoxIntegral_singleton (K : ℝ → ℝ → ℝ) (t₁ a₁ b₁ : ℝ) :
    fresnelCylinderBoxIntegral K [t₁] [(a₁, b₁)] = ∫ x₁ in a₁..b₁, K x₁ t₁ := by
  simp [fresnelCylinderBoxIntegral_def, fresnelCylinderBoxIntegralFrom]

/-- Two-step reduction of `fresnelCylinderBoxIntegral`:
$\mathbb{P}(a_1 \le x(t_1) \le b_1,\; a_2 \le x(t_2) \le b_2) =
  \int_{a_1}^{b_1} K(x_1, t_1)
    \int_{a_2}^{b_2} K(x_2 - x_1, t_2 - t_1)\,\mathrm{d}x_2\,\mathrm{d}x_1$. -/
theorem fresnelCylinderBoxIntegral_pair (K : ℝ → ℝ → ℝ) (t₁ t₂ a₁ b₁ a₂ b₂ : ℝ) :
    fresnelCylinderBoxIntegral K [t₁, t₂] [(a₁, b₁), (a₂, b₂)] =
      ∫ x₁ in a₁..b₁, K x₁ t₁ * ∫ x₂ in a₂..b₂, K (x₂ - x₁) (t₂ - t₁) := by
  simp [fresnelCylinderBoxIntegral_def, fresnelCylinderBoxIntegralFrom]

end Papers.arxiv_2212_06913
