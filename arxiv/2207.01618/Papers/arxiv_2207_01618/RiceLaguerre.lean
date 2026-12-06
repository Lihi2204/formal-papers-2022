module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludo Dekker, Kerim Đelić, Maarten van Dijk,
   Sven Holtrop, Noah Keuper, Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke
   Schroten, Lisanne van Wijk, "Interpolating Location Data with Brownian Motion",
   arXiv:2207.01618 (v1), https://arxiv.org/abs/2207.01618v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Papers.arxiv_2207_01618.Background
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Half-Order Laguerre Function, Asymptotics, and Rayleigh and Rice Distributions

This module formalizes the half-order Laguerre function `L_{1/2}`, its analytical modified-Bessel
representation and large-argument asymptotic limit (Equation (5)), and the
Rayleigh and Rice
distributions and their expectations from `arXiv:2207.01618v1`:

1. **Half-order Laguerre function (`laguerreHalf`)**: defined canonically via Kummer's confluent
   hypergeometric function `L_{1/2}(x) = M(-1/2, 1, x)`, with Kummer transformation
   `L_{1/2}(-u) = exp (-u) M(3/2, 1, u)`, explicit modified-Bessel representation
   `L_{1/2}(x) = exp (x / 2) ((1 - x) I₀(-x / 2) - x I₁(-x / 2))`, positivity and lower bound
   `1 ≤ L_{1/2}(-u)` for `u ≥ 0`, and the large-argument limit (Equation (5)):
   `lim_{x → ∞} √(π / (2x)) L_{1/2}(-x / 2) = 1`.
2. **Rayleigh distribution**: for independent
   `X, Y ∼ N(0, σ²)` (`0 < σ`), `R = √(X² + Y²)` has law `ProbabilityTheory.rayleighMeasure σ` with
   mean `E[R] = √(π / 2) σ`.
3. **Rice (Rician) distribution**: Lebesgue density
   `ricePDFReal A σ x = (x / σ²) exp (-(x² + A²) / (2σ²)) I₀(A x / σ²)` on `(0, ∞)` and measure
   `riceMeasure A σ`, specialization at `A = 0` to `rayleighMeasure σ`, pushforward law
   `HasLaw (fun ω ↦ ‖Z ω‖) (riceMeasure ‖μ‖ σ) P` for `Z ∼ N₂(μ, σ² I₂)` (`0 < σ`), and exact mean
   formula:
   `E[‖Z‖] = √B √(π / 2) L_{1/2}(-A² / (2B))` with `A = ‖μ‖` and `B = σ²`.

## Main declarations

* `Papers.arxiv_2207_01618.laguerreHalf`, `Papers.arxiv_2207_01618.laguerreHalf_def`,
  `Papers.arxiv_2207_01618.laguerreHalf_zero`, `Papers.arxiv_2207_01618.laguerreHalf_neg`,
  `Papers.arxiv_2207_01618.laguerreHalf_neg_eq_besselI`,
  `Papers.arxiv_2207_01618.laguerreHalf_eq_besselI`,
  `Papers.arxiv_2207_01618.one_le_laguerreHalf_neg`,
  `Papers.arxiv_2207_01618.tendsto_sqrt_pi_div_two_mul_laguerreHalf`.
* `Papers.arxiv_2207_01618.ricePDFReal`, `Papers.arxiv_2207_01618.ricePDF`,
  `Papers.arxiv_2207_01618.riceMeasure`, `Papers.arxiv_2207_01618.riceMeasure_zero_left`.
* `Papers.arxiv_2207_01618.map_sqrt_prod_gaussianReal_eq_riceMeasure`,
  `Papers.arxiv_2207_01618.map_norm_multivariateGaussian_eq_riceMeasure`,
  `Papers.arxiv_2207_01618.hasLaw_norm_multivariateGaussian_rice`,
  `Papers.arxiv_2207_01618.hasLaw_sqrt_sq_add_sq_rayleigh`,
  `Papers.arxiv_2207_01618.expectation_sqrt_sq_add_sq_rayleigh`.
* `Papers.arxiv_2207_01618.integral_id_riceMeasure`,
  `Papers.arxiv_2207_01618.expectation_norm_multivariateGaussian_rice`,
  `Papers.arxiv_2207_01618.expectation_norm_multivariateGaussian_rice_params`,
  `Papers.arxiv_2207_01618.le_mul_sqrt_pi_div_two_mul_laguerreHalf`.

## Source correspondence

* `cbs_project.tex` (`arXiv:2207.01618v1`):
  * Equation (5) (`cbs_project.tex:373–376`): `laguerreHalf`, `laguerreHalf_eq_besselI`,
    `tendsto_sqrt_pi_div_two_mul_laguerreHalf`.
  * Definition A.6 (`cbs_project.tex:768–774`):
    `hasLaw_sqrt_sq_add_sq_rayleigh`, `expectation_sqrt_sq_add_sq_rayleigh`.
  * Definition A.7 (`cbs_project.tex:775–781`):
    `ricePDFReal`, `ricePDF`, `riceMeasure`, `riceMeasure_zero_left`,
    `hasLaw_norm_multivariateGaussian_rice`, `integral_id_riceMeasure`,
    `expectation_norm_multivariateGaussian_rice`,
    `expectation_norm_multivariateGaussian_rice_params`.

## Formalization Notes

* Definition A.6 (`cbs_project.tex:768–774`) takes explicit `IndepFun X Y P` and `0 < σ`
  (independence is required for `√(X² + Y²)` to follow the Rayleigh law with mean `√(π / 2) σ`,
  and `0 < σ` ensures a non-degenerate Rayleigh density).
* Definition A.7 (`cbs_project.tex:775–781`) takes explicit `0 < σ` (resp. `0 < B`) for a
  non-degenerate Rice density and non-zero denominator `-A² / (2B)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01618

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### 1. Half-Order Laguerre Function `L_{1/2}` and Modified-Bessel Identity -/

section LaguerreHalf

/-- **Half-order Laguerre function** `L_{1/2}(x) = M(-1/2, 1, x)` (used in
Equation (4), `cbs_project.tex:356`, and Definition A.7, `cbs_project.tex:779`). -/
def laguerreHalf (x : ℝ) : ℝ :=
  Real.kummerM (-1 / 2) 1 x

/-- Definitional unfolding of `laguerreHalf`. -/
theorem laguerreHalf_def (x : ℝ) :
    laguerreHalf x = Real.kummerM (-1 / 2) 1 x := by
  rfl

/-- At `x = 0`, `L_{1/2}(0) = 1`. -/
@[simp, grind =]
theorem laguerreHalf_zero : laguerreHalf 0 = 1 := by
  simp [laguerreHalf_def]

private lemma one_add_natCast_ne_zero (n : ℕ) : (1 : ℝ) + (n : ℝ) ≠ 0 := by
  positivity

private lemma two_add_natCast_ne_zero (n : ℕ) : (2 : ℝ) + (n : ℝ) ≠ 0 := by
  positivity

private lemma one_add_natCast_ne_zero_complex (n : ℕ) : (1 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast one_add_natCast_ne_zero n

private lemma two_add_natCast_ne_zero_complex (n : ℕ) : (2 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast two_add_natCast_ne_zero n

/-- **Kummer's first transformation for `L_{1/2}`**:
`L_{1/2}(-u) = exp (-u) * M(3/2, 1, u)` for all `u : ℝ`. -/
theorem laguerreHalf_neg (u : ℝ) :
    laguerreHalf (-u) = Real.exp (-u) * Real.kummerM (3 / 2) 1 u := by
  rw [laguerreHalf_def, Real.kummerM_kummer_transform (-1 / 2) one_add_natCast_ne_zero (-u),
    neg_neg, show (1 : ℝ) - (-1 / 2) = 3 / 2 by ring]

/-- Continuity of `laguerreHalf` on `ℝ`. -/
@[fun_prop]
theorem continuous_laguerreHalf : Continuous laguerreHalf := by
  exact Real.continuous_kummerM (-1 / 2) one_add_natCast_ne_zero

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma ascPochhammer_eval_three_halves (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma ascPochhammer_eval_one_half_succ (n : ℕ) :
    2 * ((n : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
      ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_three_halves]
  ring

private lemma hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n) (Real.kummerM a b x) := by
  rw [Real.kummerM_def]
  have hC : ∀ n : ℕ, (b : ℂ) + (n : ℂ) ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have h := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hC (x : ℂ))
  refine h.congr_fun fun n ↦ ?_
  have h1 : ∀ c : ℝ,
      (ascPochhammer ℂ n).eval (c : ℂ) = (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) := by
    intro c
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  dsimp only [Complex.reCLM_apply]
  rw [h1 a, h1 b]
  norm_cast

/-- **Kummer–Bessel identity at `a = 1/2, b = 1`**:
`M(1/2, 1, u) = exp (u / 2) * I₀(u / 2)` for all `u : ℝ`. -/
theorem kummerM_one_half_one_eq_exp_mul_besselI_zero (u : ℝ) :
    Real.kummerM (1 / 2) 1 u = Real.exp (u / 2) * Real.besselI 0 (u / 2) := by
  have hC := Complex.kummerM_half_eq_exp_mul_regularizedHGFun
    one_add_natCast_ne_zero_complex (-Complex.I * (u : ℂ) / 2)
  have harg1 : (2 : ℂ) * Complex.I * (-Complex.I * (u : ℂ) / 2) = (u : ℂ) := by
    linear_combination -(u : ℂ) * Complex.I_sq
  have harg2 : Complex.I * (-Complex.I * (u : ℂ) / 2) = ((u / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(u : ℂ) / 2 * Complex.I_sq
  have harg3 : -((-Complex.I * (u : ℂ) / 2) / 2) ^ 2 = ((((u / 2) / 2 : ℝ) : ℂ)) ^ 2 := by
    push_cast
    linear_combination -(u : ℂ) ^ 2 / 16 * Complex.I_sq
  rw [harg1, harg2, harg3, show ((1 : ℂ) + 1) / 2 = 1 by ring, Complex.Gamma_one, mul_one,
    show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by push_cast; rfl] at hC
  have hre := congrArg Complex.re hC
  rw [Real.kummerM_def, hre, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Real.besselI_def]
  simp

/-- **Kummer–Bessel identity at `a = 3/2, b = 2`**:
`M(3/2, 2, u) = exp (u / 2) * (I₀(u / 2) + I₁(u / 2))` for all `u : ℝ`. -/
theorem kummerM_three_halves_two_eq_exp_mul_besselI (u : ℝ) :
    Real.kummerM (3 / 2) 2 u =
      Real.exp (u / 2) * (Real.besselI 0 (u / 2) + Real.besselI 1 (u / 2)) := by
  have hd_lhs : HasDerivAt (Real.kummerM (1 / 2) 1)
      ((1 / 2 : ℝ) / 1 * Real.kummerM (1 / 2 + 1) (1 + 1) u) u :=
    Real.hasDerivAt_kummerM (1 / 2) one_add_natCast_ne_zero u
  have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) (Real.exp (u / 2) * (1 / 2)) u :=
    hd_half.exp
  have hd_b0 : HasDerivAt (fun t : ℝ ↦ Real.besselI ((0 : ℤ) : ℝ) (t / 2))
      (((Real.besselI ((0 : ℤ) - 1) (u / 2) + Real.besselI ((0 : ℤ) + 1) (u / 2)) / 2) *
        (1 / 2)) u :=
    (Real.hasDerivAt_besselI_int 0 (u / 2)).comp u hd_half
  simp only [Int.cast_zero] at hd_b0
  have hb_neg : Real.besselI ((0 : ℝ) - 1) (u / 2) = Real.besselI 1 (u / 2) := by
    simpa using Real.besselI_neg_int 1 (u / 2)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2) * Real.besselI 0 (t / 2))
      ((1 / 2) * (Real.exp (u / 2) * (Real.besselI 0 (u / 2) + Real.besselI 1 (u / 2)))) u := by
    refine (hd_exp.mul hd_b0).congr_deriv ?_
    rw [hb_neg, zero_add]
    ring
  have hfun : Real.kummerM (1 / 2) 1 = fun t : ℝ ↦ Real.exp (t / 2) * Real.besselI 0 (t / 2) :=
    funext kummerM_one_half_one_eq_exp_mul_besselI_zero
  rw [hfun] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, show (1 : ℝ) + 1 = 2 by ring] at heq
  linarith

/-- **Contiguous relation `M(3/2, 1, u) = M(1/2, 1, u) + u * M(3/2, 2, u)`**. -/
theorem kummerM_three_halves_one_eq_add (u : ℝ) :
    Real.kummerM (3 / 2) 1 u = Real.kummerM (1 / 2) 1 u + u * Real.kummerM (3 / 2) 2 u := by
  have h32 := hasSum_real_kummerM (3 / 2) one_add_natCast_ne_zero u
  have h12 := hasSum_real_kummerM (1 / 2) one_add_natCast_ne_zero u
  have h32_2 := (hasSum_real_kummerM (3 / 2) two_add_natCast_ne_zero u).mul_left u
  rw [← hasSum_nat_add_iff' 1] at h32 h12
  simp only [Finset.sum_range_one, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_self one_ne_zero, pow_zero] at h32 h12
  have hsum := h12.add h32_2
  have hcongr : Real.kummerM (3 / 2) 1 u - 1 =
      Real.kummerM (1 / 2) 1 u - 1 + u * Real.kummerM (3 / 2) 2 u := by
    refine h32.unique (hsum.congr_fun fun n ↦ .symm ?_)
    rw [ascPochhammer_eval_three_halves (n + 1), ascPochhammer_eval_one (n + 1),
      ascPochhammer_eval_two n]
    have hfac : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : u * (u ^ n) = u ^ (n + 1) := by rw [pow_succ']
    have hstep : (2 * ((n : ℝ) + 1) + 1) * (ascPochhammer ℝ (n + 1)).eval (1 / 2) =
        (ascPochhammer ℝ (n + 1)).eval (1 / 2) +
          ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (3 / 2) := by
      linear_combination ascPochhammer_eval_one_half_succ n
    have hfac_succ : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    push_cast
    calc
      (ascPochhammer ℝ (n + 1)).eval (1 / 2) / (((n + 1)! : ℝ) * ((n + 1)! : ℝ)) * u ^ (n + 1) +
          u * ((ascPochhammer ℝ n).eval (3 / 2) / (((n + 1)! : ℝ) * (n ! : ℝ)) * u ^ n)
        = ((ascPochhammer ℝ (n + 1)).eval (1 / 2) +
            ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (3 / 2)) /
            (((n + 1)! : ℝ) * ((n + 1)! : ℝ)) * u ^ (n + 1) := by
          rw [← mul_assoc u, mul_right_comm u, hpow, hfac_succ]
          field_simp [hfac, hn]
      _ = (2 * ((n : ℝ) + 1) + 1) * (ascPochhammer ℝ (n + 1)).eval (1 / 2) /
            (((n + 1)! : ℝ) * ((n + 1)! : ℝ)) * u ^ (n + 1) := by
          rw [← hstep]
  linarith [hcongr]

/-- **Modified-Bessel representation of `L_{1/2}(-u)`**:
`L_{1/2}(-u) = exp (-u / 2) * ((1 + u) * I₀(u / 2) + u * I₁(u / 2))` for all `u : ℝ`. -/
theorem laguerreHalf_neg_eq_besselI (u : ℝ) :
    laguerreHalf (-u) =
      Real.exp (-u / 2) * ((1 + u) * Real.besselI 0 (u / 2) + u * Real.besselI 1 (u / 2)) := by
  rw [laguerreHalf_neg, kummerM_three_halves_one_eq_add,
    kummerM_one_half_one_eq_exp_mul_besselI_zero, kummerM_three_halves_two_eq_exp_mul_besselI]
  have hexp : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-u) * (Real.exp (u / 2) * Real.besselI 0 (u / 2) +
        u * (Real.exp (u / 2) * (Real.besselI 0 (u / 2) + Real.besselI 1 (u / 2))))
      = (Real.exp (-u) * Real.exp (u / 2)) *
          ((1 + u) * Real.besselI 0 (u / 2) + u * Real.besselI 1 (u / 2)) := by ring
    _ = Real.exp (-u / 2) * ((1 + u) * Real.besselI 0 (u / 2) + u * Real.besselI 1 (u / 2)) := by
        rw [hexp]

/-- **Modified-Bessel representation of `L_{1/2}(x)`**:
`L_{1/2}(x) = exp (x / 2) * ((1 - x) * I₀(-x / 2) - x * I₁(-x / 2))` for all `x : ℝ`. -/
theorem laguerreHalf_eq_besselI (x : ℝ) :
    laguerreHalf x =
      Real.exp (x / 2) * ((1 - x) * Real.besselI 0 (-x / 2) - x * Real.besselI 1 (-x / 2)) := by
  simpa [sub_eq_add_neg, neg_div] using laguerreHalf_neg_eq_besselI (-x)

private lemma factorial_le_ascPochhammer_three_halves (n : ℕ) :
    (n ! : ℝ) ≤ (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have hk : (k : ℝ) + 1 ≤ 3 / 2 + (k : ℝ) := by linarith
    have hpos : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- For `u ≥ 0`, `1 ≤ L_{1/2}(-u)`. -/
theorem one_le_laguerreHalf_neg {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ laguerreHalf (-u) := by
  rw [laguerreHalf_neg]
  have hexp : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (1 : ℝ) /
      ((ascPochhammer ℝ n).eval (1 : ℝ) * (n ! : ℝ)) * u ^ n) (Real.exp u) := by
    rw [← Real.kummerM_self one_add_natCast_ne_zero u]
    exact hasSum_real_kummerM 1 one_add_natCast_ne_zero u
  have hk : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (3 / 2 : ℝ) /
      ((ascPochhammer ℝ n).eval (1 : ℝ) * (n ! : ℝ)) * u ^ n) (Real.kummerM (3 / 2) 1 u) :=
    hasSum_real_kummerM (3 / 2) one_add_natCast_ne_zero u
  have hle : Real.exp u ≤ Real.kummerM (3 / 2) 1 u := by
    refine hasSum_le (fun n ↦ ?_) hexp hk
    have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≤ (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
      rw [ascPochhammer_eval_one]
      exact factorial_le_ascPochhammer_three_halves n
    have hden : 0 ≤ (ascPochhammer ℝ n).eval (1 : ℝ) * (n ! : ℝ) := by
      rw [ascPochhammer_eval_one]
      positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hden) (pow_nonneg hu n)
  calc
    (1 : ℝ) = Real.exp (-u) * Real.exp u := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-u) * Real.kummerM (3 / 2) 1 u :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- For `u ≥ 0`, `0 < L_{1/2}(-u)`. -/
theorem laguerreHalf_neg_pos {u : ℝ} (hu : 0 ≤ u) :
    0 < laguerreHalf (-u) :=
  lt_of_lt_of_le zero_lt_one (one_le_laguerreHalf_neg hu)

/-- **Asymptotic limit of the half-order Laguerre function (Equation (5),
line 374)**:
`lim_{x → ∞} √(π / (2x)) L_{1/2}(-x / 2) = 1`, proved analytically from the modified-Bessel
representation of `L_{1/2}` and the large-argument asymptotics of `I₀` and `I₁`. -/
theorem tendsto_sqrt_pi_div_two_mul_laguerreHalf :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.pi / (2 * x)) * laguerreHalf (-(1 / 2) * x))
      atTop (𝓝 1) := by
  have hquarter : Tendsto (fun x : ℝ ↦ x / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hI0 := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp hquarter
  have hI1 := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI 1).comp hquarter
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hcoef : Tendsto (fun x : ℝ ↦ (1 : ℝ) / 2 + x⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add hinv
  have hcomb : Tendsto
      (fun x : ℝ ↦ ((1 : ℝ) / 2 + x⁻¹) *
        (Real.sqrt (2 * Real.pi * (x / 4)) * Real.exp (-(x / 4)) * Real.besselI 0 (x / 4)) +
        (1 / 2) *
        (Real.sqrt (2 * Real.pi * (x / 4)) * Real.exp (-(x / 4)) * Real.besselI 1 (x / 4)))
      atTop (𝓝 ((1 / 2) * 1 + (1 / 2) * 1)) :=
    (hcoef.mul hI0).add (tendsto_const_nhds.mul hI1)
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2) * 1 = 1 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hlag : laguerreHalf (-(1 / 2) * x) =
      Real.exp (-(x / 4)) *
        ((1 + x / 2) * Real.besselI 0 (x / 4) + (x / 2) * Real.besselI 1 (x / 4)) := by
    have h := laguerreHalf_neg_eq_besselI (x / 2)
    ring_nf at h ⊢
    exact h
  have hsqrt : Real.sqrt (2 * Real.pi * (x / 4)) = x * Real.sqrt (Real.pi / (2 * x)) := by
    have h1 : 2 * Real.pi * (x / 4) = x ^ 2 * (Real.pi / (2 * x)) := by
      field_simp [hx_ne]
      ring
    rw [h1, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hx_inv : ((1 : ℝ) / 2 + x⁻¹) * x = 1 + x / 2 := by
    field_simp [hx_ne]
    ring
  rw [hlag, hsqrt]
  linear_combination
    Real.sqrt (Real.pi / (2 * x)) * Real.exp (-(x / 4)) * Real.besselI 0 (x / 4) * hx_inv

end LaguerreHalf

/-! ### 2. Rice and Rayleigh Distributions -/

section RiceAndRayleigh

/-- **Real-valued Rice (Rician) probability density function**
with noncentrality parameter `A = ‖μ‖ ≥ 0` and scale parameter `σ > 0` (`B = σ²`):
`ricePDFReal A σ x = (x / σ²) exp (-(x² + A²) / (2σ²)) I₀(A x / σ²)` on `x > 0` and `0`
otherwise. -/
def ricePDFReal (A σ x : ℝ) : ℝ :=
  if 0 ≤ A ∧ 0 < σ ∧ 0 < x then
    (x / σ ^ 2) * Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) * Real.besselI 0 (A * x / σ ^ 2)
  else 0

/-- Definitional unfolding of `ricePDFReal`. -/
theorem ricePDFReal_def (A σ x : ℝ) :
    ricePDFReal A σ x =
      if 0 ≤ A ∧ 0 < σ ∧ 0 < x then
        (x / σ ^ 2) * Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) * Real.besselI 0 (A * x / σ ^ 2)
      else 0 := by
  rfl

/-- `ℝ≥0∞`-valued Rice probability density function. -/
def ricePDF (A σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ricePDFReal A σ x)

/-- Definitional unfolding of `ricePDF`. -/
theorem ricePDF_def (A σ x : ℝ) :
    ricePDF A σ x = ENNReal.ofReal (ricePDFReal A σ x) := by
  rfl

/-- **Rice (Rician) Borel measure on `ℝ`** with parameters
`A = ‖μ‖` and `σ` (`B = σ²`). -/
def riceMeasure (A σ : ℝ) : Measure ℝ :=
  volume.withDensity (ricePDF A σ)

/-- Definitional unfolding of `riceMeasure`. -/
theorem riceMeasure_def (A σ : ℝ) :
    riceMeasure A σ = volume.withDensity (ricePDF A σ) := by
  rfl

/-- On `(0, ∞)` with `0 ≤ A` and `0 < σ`, `ricePDFReal` takes its explicit modified-Bessel form. -/
theorem ricePDFReal_of_pos {A σ x : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (hx : 0 < x) :
    ricePDFReal A σ x =
      (x / σ ^ 2) * Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) *
        Real.besselI 0 (A * x / σ ^ 2) := by
  simp [ricePDFReal_def, hA, hσ, hx]

/-- For `x ≤ 0`, `ricePDFReal A σ x = 0`. -/
@[simp, grind =]
theorem ricePDFReal_of_nonpos (A σ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ricePDFReal A σ x = 0 := by
  simp [ricePDFReal_def, not_lt.mpr hx]

/-- For `x ≤ 0`, `ricePDF A σ x = 0`. -/
@[simp, grind =]
theorem ricePDF_of_nonpos (A σ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ricePDF A σ x = 0 := by
  simp [ricePDF_def, ricePDFReal_of_nonpos A σ hx]

/-- **Factorization of the Rice density through the Rayleigh density**:
for `0 ≤ A` and `0 < σ`,
`ricePDFReal A σ x = exp (-A² / (2σ²)) * rayleighPDFReal σ x * I₀(A x / σ²)` for all `x : ℝ`. -/
theorem ricePDFReal_eq_exp_mul_rayleighPDFReal_mul_besselI {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (x : ℝ) :
    ricePDFReal A σ x =
      Real.exp (-A ^ 2 / (2 * σ ^ 2)) * rayleighPDFReal σ x * Real.besselI 0 (A * x / σ ^ 2) := by
  by_cases hx : 0 < x
  · rw [ricePDFReal_of_pos hA hσ hx, rayleighPDFReal_of_pos hσ hx]
    have hexp : Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) =
        Real.exp (-A ^ 2 / (2 * σ ^ 2)) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · have hxle : x ≤ 0 := not_lt.mp hx
    rw [ricePDFReal_of_nonpos A σ hxle, rayleighPDFReal_of_nonpos hxle]
    ring

/-- `ricePDFReal A σ x` is everywhere nonnegative. -/
theorem ricePDFReal_nonneg (A σ x : ℝ) : 0 ≤ ricePDFReal A σ x := by
  rw [ricePDFReal_def]
  split_ifs with h
  · rcases h with ⟨hA, hσ, hx⟩
    have hI0 : 0 ≤ Real.besselI 0 (A * x / σ ^ 2) := by
      rcases eq_or_lt_of_le hA with rfl | hA_pos
      · simp
      · exact (Real.besselI_pos (by norm_num) (by positivity)).le
    positivity
  · exact le_rfl

/-- Measurability of `ricePDFReal A σ`. -/
@[fun_prop]
theorem measurable_ricePDFReal (A σ : ℝ) : Measurable (ricePDFReal A σ) := by
  by_cases h : 0 ≤ A ∧ 0 < σ
  · rcases h with ⟨hA, hσ⟩
    have heq : ricePDFReal A σ = fun x ↦
        Real.exp (-A ^ 2 / (2 * σ ^ 2)) * rayleighPDFReal σ x *
          Real.besselI (0 : ℤ) (A * x / σ ^ 2) := by
      ext x
      simpa using ricePDFReal_eq_exp_mul_rayleighPDFReal_mul_besselI hA hσ x
    rw [heq]
    have hcont : Continuous (fun x : ℝ ↦ Real.besselI (0 : ℤ) (A * x / σ ^ 2)) :=
      (Real.contDiff_besselI_int 0).continuous.comp (by fun_prop)
    exact ((measurable_const.mul (measurable_rayleighPDFReal σ)).mul hcont.measurable)
  · have heq : ricePDFReal A σ = 0 := by
      ext x
      rw [ricePDFReal_def, Pi.zero_apply]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1, h'.2.1⟩)
      · rfl
    rw [heq]
    exact measurable_const

/-- Measurability of `ricePDF A σ`. -/
@[fun_prop]
theorem measurable_ricePDF (A σ : ℝ) : Measurable (ricePDF A σ) := by
  exact ENNReal.measurable_ofReal.comp (measurable_ricePDFReal A σ)

/-- **Rayleigh specialization of the Rice distribution** (Section 4.1.3 line 392):
when `A = 0` (`d = 0`), `riceMeasure 0 σ = rayleighMeasure σ`. -/
@[simp]
theorem riceMeasure_zero_left (σ : ℝ) :
    riceMeasure 0 σ = rayleighMeasure σ := by
  by_cases hσ : 0 < σ
  · rw [riceMeasure_def, rayleighMeasure_def]
    congr 1
    ext x
    simp [ricePDF_def, rayleighPDF_eq_ofReal,
      ricePDFReal_eq_exp_mul_rayleighPDFReal_mul_besselI le_rfl hσ x]
  · have h1 : ricePDF 0 σ = 0 := by
      ext x
      simp [ricePDF_def, ricePDFReal_def, hσ]
    have h2 : rayleighPDF σ = 0 := by
      ext x
      simp [rayleighPDF_eq_ofReal, rayleighPDFReal_def, hσ]
    simp [riceMeasure_def, rayleighMeasure_def, h1, h2]

private lemma circleIntegral_exp_cos (κ : ℝ) :
    ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) = 2 * Real.pi * Real.besselI 0 κ := by
  simpa using Real.integral_exp_mul_cos_mul_cos κ 0

private lemma measurable_norm2D_pair :
    Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
  fun_prop

/-- **Polar-coordinate derivation of the Rice law**: for `0 ≤ A` and `0 < σ`, the Euclidean norm
`√(X² + Y²)` under `(gaussianReal A ⟨σ², _⟩).prod (gaussianReal 0 ⟨σ², _⟩)` has law
`riceMeasure A σ`. -/
theorem map_sqrt_prod_gaussianReal_eq_riceMeasure {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    ((gaussianReal A ⟨σ ^ 2, sq_nonneg σ⟩).prod
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = riceMeasure A σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gaussianPDF A v p.1 * gaussianPDF 0 v p.2
  let rFun : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hprod : (gaussianReal A v).prod (gaussianReal 0 v) =
      (volume : Measure (ℝ × ℝ)).withDensity F := by
    rw [gaussianReal_of_var_ne_zero A hv_ne, gaussianReal_of_var_ne_zero 0 hv_ne,
      MeasureTheory.prod_withDensity (measurable_gaussianPDF A v) (measurable_gaussianPDF 0 v),
      ← Measure.volume_eq_prod]
  ext S hS
  rw [riceMeasure_def, hprod]
  change ((volume : Measure (ℝ × ℝ)).withDensity F).map rFun S =
    (volume.withDensity (ricePDF A σ)) S
  rw [Measure.map_apply measurable_norm2D_pair hS,
    withDensity_apply _ (measurable_norm2D_pair hS),
    ← lintegral_indicator (measurable_norm2D_pair hS), ← lintegral_comp_polarCoord_symm,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  have hpolar : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (rFun ⁻¹' S).indicator F (polarCoord.symm p) =
        S.indicator 1 p.1 * (ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : rFun (polarCoord.symm p) = p.1 := by
      simp only [rFun, polarCoord_symm_apply]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
      rw [hsq, Real.sqrt_sq hr.le]
    rw [smul_eq_mul]
    by_cases hmem : p.1 ∈ S
    · have hmem' : polarCoord.symm p ∈ rFun ⁻¹' S := by
        rw [Set.mem_preimage, hnorm]
        exact hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmem', Pi.one_apply, one_mul,
        polarCoord_symm_apply, mul_comm (ENNReal.ofReal p.1)]
    · have hmem' : polarCoord.symm p ∉ rFun ⁻¹' S := by
        rw [Set.mem_preimage, hnorm]
        exact hmem
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem', mul_zero, zero_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_int : Measurable fun p : ℝ × ℝ ↦
      S.indicator 1 p.1 * (ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    have hF : Measurable F := ((measurable_gaussianPDF A v).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 v).comp measurable_snd)
    refine ((measurable_one.indicator hS).comp measurable_fst).mul ?_
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp ?_)
    exact (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
  rw [lintegral_prod _ hmeas_int.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          S.indicator 1 r * (ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ))) =
        S.indicator (ricePDF A σ) r := by
    intro r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    let c : ℝ := (r / (2 * Real.pi * σ ^ 2)) * Real.exp (-(r ^ 2 + A ^ 2) / (2 * σ ^ 2))
    let κ : ℝ := A * r / σ ^ 2
    have hc_nonneg : 0 ≤ c := by positivity
    have hrew : ∀ θ : ℝ,
        S.indicator 1 r * (ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ)) =
          (S.indicator 1 r * ENNReal.ofReal c) *
            ENNReal.ofReal (Real.exp (κ * Real.cos θ)) := by
      intro θ
      have h1 : F (r * Real.cos θ, r * Real.sin θ) =
          ENNReal.ofReal (gaussianPDFReal A v (r * Real.cos θ) *
            gaussianPDFReal 0 v (r * Real.sin θ)) := by
        simp only [F, gaussianPDF_def]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      have hpos2 : 0 < 2 * Real.pi * σ ^ 2 := by positivity
      have hsqrt : (√(2 * Real.pi * σ ^ 2))⁻¹ * (√(2 * Real.pi * σ ^ 2))⁻¹ =
          (2 * Real.pi * σ ^ 2)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hpos2.le]
      have htrig : (r * Real.cos θ - A) ^ 2 + (r * Real.sin θ) ^ 2 =
          (r ^ 2 + A ^ 2) - 2 * A * r * Real.cos θ := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      have hreal : r * (gaussianPDFReal A v (r * Real.cos θ) *
          gaussianPDFReal 0 v (r * Real.sin θ)) = c * Real.exp (κ * Real.cos θ) := by
        simp only [gaussianPDFReal, v, sub_zero, c, κ]
        change r *
          ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(r * Real.cos θ - A) ^ 2 / (2 * σ ^ 2)) *
          ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * σ ^ 2)))) = _
        have hexp : Real.exp (-(r * Real.cos θ - A) ^ 2 / (2 * σ ^ 2)) *
            Real.exp (-(r * Real.sin θ) ^ 2 / (2 * σ ^ 2)) =
            Real.exp (-(r ^ 2 + A ^ 2) / (2 * σ ^ 2)) * Real.exp (A * r / σ ^ 2 * Real.cos θ) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
          field_simp [hσ2_ne]
          linear_combination -(htrig)
        calc
          r * ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(r * Real.cos θ - A) ^ 2 / (2 * σ ^ 2)) *
              ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * σ ^ 2))))
            = r * ((√(2 * Real.pi * σ ^ 2))⁻¹ * (√(2 * Real.pi * σ ^ 2))⁻¹) *
                (Real.exp (-(r * Real.cos θ - A) ^ 2 / (2 * σ ^ 2)) *
                  Real.exp (-(r * Real.sin θ) ^ 2 / (2 * σ ^ 2))) := by ring
          _ = r / (2 * Real.pi * σ ^ 2) * Real.exp (-(r ^ 2 + A ^ 2) / (2 * σ ^ 2)) *
                Real.exp (A * r / σ ^ 2 * Real.cos θ) := by
              rw [hsqrt, hexp]
              ring
      rw [h1, ← ENNReal.ofReal_mul hr_pos.le, hreal, ENNReal.ofReal_mul hc_nonneg, ← mul_assoc]
    simp_rw [hrew]
    rw [lintegral_const_mul (S.indicator 1 r * ENNReal.ofReal c)
      (f := fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (κ * Real.cos θ)))
      (ENNReal.measurable_ofReal.comp (by fun_prop))]
    have hcirc : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (Real.exp (κ * Real.cos θ)) =
        ENNReal.ofReal (2 * Real.pi * Real.besselI 0 κ) := by
      have hint_exp : IntegrableOn (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ))
          (Ioc (-Real.pi) Real.pi) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          Real.exp (κ * Real.cos θ)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_exp
        (ae_of_all _ fun θ ↦ (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        circleIntegral_exp_cos κ]
    rw [hcirc, mul_assoc, ← ENNReal.ofReal_mul hc_nonneg]
    have hprod_val : c * (2 * Real.pi * Real.besselI 0 κ) = ricePDFReal A σ r := by
      rw [ricePDFReal_of_pos hA hσ hr_pos]
      simp only [c, κ]
      field_simp [Real.pi_ne_zero]
    rw [hprod_val, ← ricePDF_def]
    by_cases hmem : r ∈ S
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  refine setLIntegral_eq_of_support_subset ?_
  intro r hr
  by_contra hnot
  have hrle : r ≤ 0 := not_lt.mp hnot
  apply hr
  by_cases hmem : r ∈ S
  · simp [indicator_of_mem hmem, ricePDF_of_nonpos A σ hrle]
  · simp [indicator_of_notMem hmem]

/-- For `0 ≤ A` and `0 < σ`, `riceMeasure A σ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_riceMeasure {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    IsProbabilityMeasure (riceMeasure A σ) := by
  have : IsProbabilityMeasure (gaussianReal A ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal A ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  rw [← map_sqrt_prod_gaussianReal_eq_riceMeasure hA hσ]
  exact (Measure.isProbabilityMeasure_map_iff measurable_norm2D_pair.aemeasurable).mpr
    inferInstance

/-- **Definition A.6 (`cbs_project.tex:768–774`)**: if `X` and `Y` are
independent under `P` with `X, Y ∼ N(0, σ²)` (`0 < σ`), then `R = √(X² + Y²)` has the Rayleigh
distribution `rayleighMeasure σ`. -/
theorem hasLaw_sqrt_sq_add_sq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw Y (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ Real.sqrt (X ω ^ 2 + Y ω ^ 2)) (rayleighMeasure σ) P := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmap := map_sqrt_prod_gaussianReal_eq_riceMeasure (le_rfl : (0 : ℝ) ≤ 0) hσ
  rw [riceMeasure_zero_left] at hmap
  rw [← hmap]
  exact ⟨measurable_norm2D_pair.comp_aemeasurable hprod.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable measurable_norm2D_pair.aemeasurable
      hprod.aemeasurable).symm.trans (congrArg (Measure.map _) hprod.map_eq)⟩

/-- **Mean of the Rayleigh distribution (Definition A.6,
line 771)**: for independent `X, Y ∼ N(0, σ²)` (`0 < σ`), `E[√(X² + Y²)] = √(π / 2) σ`. -/
theorem expectation_sqrt_sq_add_sq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw Y (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, Real.sqrt (X ω ^ 2 + Y ω ^ 2) ∂P = Real.sqrt (Real.pi / 2) * σ := by
  have hlaw := hasLaw_sqrt_sq_add_sq_rayleigh hσ hXY hX hY
  rw [hlaw.integral_eq, integral_id_rayleighMeasure hσ, mul_comm]

/-- **Pushforward of an isotropic bivariate Gaussian under the Euclidean norm**
(Definition A.7, `cbs_project.tex:777–778`): for any `μ : EuclideanSpace ℝ (Fin 2)` and
`0 < σ`, `(multivariateGaussian μ (σ² • 1)).map (‖·‖) = riceMeasure ‖μ‖ σ`. -/
theorem map_norm_multivariateGaussian_eq_riceMeasure
    (μ : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) = riceMeasure ‖μ‖ σ := by
  let u : ℝ := if ‖μ‖ = 0 then 1 else μ 0 / ‖μ‖
  let v : ℝ := if ‖μ‖ = 0 then 0 else μ 1 / ‖μ‖
  have huv : u ^ 2 + v ^ 2 = 1 := by
    by_cases h0 : ‖μ‖ = 0
    · simp [u, v, h0]
    · simp only [u, v, h0, ↓reduceIte]
      have hsq : ‖μ‖ ^ 2 = μ 0 ^ 2 + μ 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      field_simp [h0]
      exact hsq.symm
  have huμ : u * ‖μ‖ = μ 0 := by
    by_cases h0 : ‖μ‖ = 0
    · have hμ0 : μ = 0 := norm_eq_zero.mp h0
      simp [u, hμ0]
    · simp [u, h0, div_mul_cancel₀ _ h0]
  have hvμ : v * ‖μ‖ = μ 1 := by
    by_cases h0 : ‖μ‖ = 0
    · have hμ0 : μ = 0 := norm_eq_zero.mp h0
      simp [v, hμ0]
    · simp [v, h0, div_mul_cancel₀ _ h0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![u, -v; v, u]
  let μ0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![‖μ‖, 0]
  have hQcov : Q * (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Q.transpose =
      σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination σ ^ 2 * huv
    · ring
    · ring
    · linear_combination σ ^ 2 * huv
  have hQmean : Q.toEuclideanLin μ0 + 0 = μ := by
    ext i
    fin_cases i
    · simp [Q, μ0, Matrix.toLpLin_apply]
      linarith [huμ]
    · simp [Q, μ0, Matrix.toLpLin_apply]
      linarith [hvμ]
  have hQnorm (z : EuclideanSpace ℝ (Fin 2)) : ‖Q.toEuclideanLin z + 0‖ = ‖z‖ := by
    rw [add_zero, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Q, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
    linear_combination (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) * huv
  have haff := map_affine_multivariateGaussian μ0
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)) Q 0
  rw [hQcov, hQmean] at haff
  have hrot : (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
      (multivariateGaussian μ0 (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) := by
    rw [← haff, Measure.map_map continuous_norm.measurable (by fun_prop)]
    refine congrArg (Measure.map · _) ?_
    ext z
    exact hQnorm z
  rw [hrot, ← map_sqrt_prod_gaussianReal_eq_riceMeasure (norm_nonneg μ) hσ]
  have : IsProbabilityMeasure (gaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let Pprod := (gaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩).prod
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
  have : IsProbabilityMeasure Pprod := inferInstance
  have hX : HasLaw Prod.fst (gaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩) Pprod :=
    (MeasureTheory.measurePreserving_fst (μ := gaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩)
      (ν := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).hasLaw
  have hY : HasLaw Prod.snd (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) Pprod :=
    (MeasureTheory.measurePreserving_snd (μ := gaussianReal ‖μ‖ ⟨σ ^ 2, sq_nonneg σ⟩)
      (ν := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).hasLaw
  have hXY : IndepFun Prod.fst Prod.snd Pprod :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mpr HasLaw.id
  have hpair := hasLaw_pair_indep_gaussianReal_isotropic hXY hX hY
  change (multivariateGaussian μ0 (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
    Pprod.map (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  have htoLp : Measurable (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    have h1 : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    refine h1.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  rw [← hpair.map_eq, Measure.map_map continuous_norm.measurable htoLp]
  refine congrArg (Measure.map · Pprod) ?_
  ext p
  dsimp only [Function.comp_apply]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- **Definition A.7 (`cbs_project.tex:777–778`)**: if
`Z ∼ N₂(μ, σ² I₂)` (`0 < σ`), then `‖Z‖` has the Rice distribution with parameters `A = ‖μ‖`
and `σ` (`B = σ²`). -/
theorem hasLaw_norm_multivariateGaussian_rice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2)} {σ : ℝ} (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    HasLaw (fun ω ↦ ‖Z ω‖) (riceMeasure ‖μ‖ σ) P := by
  rw [← map_norm_multivariateGaussian_eq_riceMeasure μ hσ]
  exact ⟨continuous_norm.measurable.comp_aemeasurable hZ.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable continuous_norm.measurable.aemeasurable
      hZ.aemeasurable).symm.trans (congrArg (Measure.map _) hZ.map_eq)⟩

private lemma gamma_three_halves_add_nat (j : ℕ) :
    Real.Gamma (1 + ((2 * j + 1 : ℕ) : ℝ) / 2) =
      Real.sqrt Real.pi / 2 * (ascPochhammer ℝ j).eval (3 / 2 : ℝ) := by
  induction j with
  | zero =>
    have h1 : (1 : ℝ) + ((2 * 0 + 1 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp
    ring
  | succ k ih =>
    have hstep : (1 : ℝ) + ((2 * (k + 1) + 1 : ℕ) : ℝ) / 2 =
        (1 + ((2 * k + 1 : ℕ) : ℝ) / 2) + 1 := by
      push_cast
      ring
    have hpos : (1 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
    have hval : (1 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) / 2 = 3 / 2 + (k : ℝ) := by
      push_cast
      ring
    rw [hstep, Real.Gamma_add_one hpos, ih, hval, ascPochhammer_succ_eval]
    ring

private lemma lintegral_rayleighPDFReal_mul_pow {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (rayleighPDFReal σ x * x ^ m) =
      ENNReal.ofReal ((Real.sqrt 2 * σ) ^ m * Real.Gamma (1 + (m : ℝ) / 2)) := by
  have hint : Integrable (fun x : ℝ ↦ rayleighPDFReal σ x * x ^ m) volume :=
    (integrable_rayleighMeasure_iff σ).mp (integrable_pow_rayleighMeasure σ m)
  have hnn : ∀ x : ℝ, 0 ≤ rayleighPDFReal σ x * x ^ m := fun x ↦ by
    by_cases hx : 0 < x
    · exact mul_nonneg (rayleighPDFReal_nonneg σ x) (pow_nonneg hx.le m)
    · rw [rayleighPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  congr 1
  exact (integral_rayleighMeasure_eq σ (fun x : ℝ ↦ x ^ m)).symm.trans
    (integral_pow_rayleighMeasure hσ m)

/-- **Mean of the Rice distribution** (Definition A.7, `cbs_project.tex:779`):
for `0 ≤ A` and `0 < σ`,
`∫ r, r ∂(riceMeasure A σ) = σ * √(π / 2) * L_{1/2}(-A² / (2σ²))`. -/
theorem integral_id_riceMeasure {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    ∫ r, r ∂riceMeasure A σ =
      σ * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * σ ^ 2)) := by
  let u : ℝ := A ^ 2 / (2 * σ ^ 2)
  have hu : 0 ≤ u := by positivity
  let c : ℕ → ℝ := fun j ↦
    Real.exp (-u) * ((A / (2 * σ ^ 2)) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ)))
  have hc_nn (j : ℕ) : 0 ≤ c j := by
    dsimp [c]
    positivity
  have hpoint (r : ℝ) :
      HasSum (fun j : ℕ ↦ c j * (rayleighPDFReal σ r * r ^ (2 * j + 1)))
        (ricePDFReal A σ r * r) := by
    by_cases hr : 0 < r
    · have hb := Real.hasSum_besselI_natCast 0 (A * r / σ ^ 2)
      have hb' := hb.mul_left (Real.exp (-u) * rayleighPDFReal σ r * r)
      have hsum_eq : Real.exp (-u) * rayleighPDFReal σ r * r *
          Real.besselI (0 : ℕ) (A * r / σ ^ 2) = ricePDFReal A σ r * r := by
        rw [Nat.cast_zero, ricePDFReal_eq_exp_mul_rayleighPDFReal_mul_besselI hA hσ r]
        dsimp [u]
        rw [neg_div]
        ring
      rw [hsum_eq] at hb'
      refine hb'.congr_fun fun j ↦ ?_
      dsimp only [c, u]
      simp only [add_zero]
      rw [show A * r / σ ^ 2 / 2 = (A / (2 * σ ^ 2)) * r by ring,
        mul_pow, pow_succ r (2 * j)]
      ring
    · have hrle : r ≤ 0 := not_lt.mp hr
      rw [ricePDFReal_of_nonpos A σ hrle, rayleighPDFReal_of_nonpos hrle]
      simp
  have hterm_nn (j : ℕ) (r : ℝ) : 0 ≤ c j * (rayleighPDFReal σ r * r ^ (2 * j + 1)) := by
    by_cases hr : 0 < r
    · exact mul_nonneg (hc_nn j) (mul_nonneg (rayleighPDFReal_nonneg σ r) (pow_nonneg hr.le _))
    · rw [rayleighPDFReal_of_nonpos (not_lt.mp hr), zero_mul, mul_zero]
  have hterm_meas (j : ℕ) :
      Measurable (fun r : ℝ ↦ ENNReal.ofReal (c j * (rayleighPDFReal σ r * r ^ (2 * j + 1)))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_rayleighPDFReal σ).mul (measurable_id.pow_const _)))
  have hterm_lint (j : ℕ) :
      ∫⁻ r : ℝ, ENNReal.ofReal (c j * (rayleighPDFReal σ r * r ^ (2 * j + 1))) =
        ENNReal.ofReal (σ * Real.sqrt (Real.pi / 2) * Real.exp (-u) *
          ((ascPochhammer ℝ j).eval (3 / 2 : ℝ) /
            ((ascPochhammer ℝ j).eval (1 : ℝ) * (j ! : ℝ)) * u ^ j)) := by
    have hmeas_ray :
        Measurable (fun r : ℝ ↦ ENNReal.ofReal (rayleighPDFReal σ r * r ^ (2 * j + 1))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_rayleighPDFReal σ).mul (measurable_id.pow_const (2 * j + 1)))
    simp_rw [ENNReal.ofReal_mul (hc_nn j)]
    rw [lintegral_const_mul (ENNReal.ofReal (c j)) hmeas_ray,
      lintegral_rayleighPDFReal_mul_pow hσ (2 * j + 1),
      ← ENNReal.ofReal_mul (hc_nn j), gamma_three_halves_add_nat j, ascPochhammer_eval_one j]
    congr 1
    dsimp only [c, u]
    have hpow1 : (A / (2 * σ ^ 2)) ^ (2 * j) = (A ^ 2) ^ j / ((2 * σ ^ 2) ^ j) ^ 2 := by
      rw [pow_mul, div_pow, div_pow, pow_right_comm (2 * σ ^ 2) 2 j]
    have hpow2 : (Real.sqrt 2 * σ) ^ (2 * j + 1) =
        Real.sqrt 2 * σ * (2 * σ ^ 2) ^ j := by
      rw [pow_succ', pow_mul, mul_pow, Real.sq_sqrt two_pos.le]
    have hsqrt : Real.sqrt 2 * (Real.sqrt Real.pi / 2) = Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_div Real.pi_nonneg]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      nlinarith [hsq2, Real.sqrt_nonneg Real.pi]
    have h2σ : (2 * σ ^ 2) ^ j ≠ 0 := pow_ne_zero j (by positivity)
    rw [hpow1, hpow2, div_pow (A ^ 2) (2 * σ ^ 2) j]
    calc
      Real.exp (-(A ^ 2 / (2 * σ ^ 2))) * ((A ^ 2) ^ j / ((2 * σ ^ 2) ^ j) ^ 2 /
          ((j ! : ℝ) * (j ! : ℝ))) *
          (Real.sqrt 2 * σ * (2 * σ ^ 2) ^ j *
            (Real.sqrt Real.pi / 2 * (ascPochhammer ℝ j).eval (3 / 2)))
        = σ * (Real.sqrt 2 * (Real.sqrt Real.pi / 2)) * Real.exp (-(A ^ 2 / (2 * σ ^ 2))) *
            ((ascPochhammer ℝ j).eval (3 / 2) / ((j ! : ℝ) * (j ! : ℝ)) *
              ((A ^ 2) ^ j * (2 * σ ^ 2) ^ j / ((2 * σ ^ 2) ^ j) ^ 2)) := by ring
      _ = σ * Real.sqrt (Real.pi / 2) * Real.exp (-(A ^ 2 / (2 * σ ^ 2))) *
            ((ascPochhammer ℝ j).eval (3 / 2) / ((j ! : ℝ) * (j ! : ℝ)) *
              ((A ^ 2) ^ j / (2 * σ ^ 2) ^ j)) := by
          rw [hsqrt]
          congr 2
          field_simp [h2σ]
  have hk_sum : HasSum
      (fun j : ℕ ↦ σ * Real.sqrt (Real.pi / 2) * Real.exp (-u) *
        ((ascPochhammer ℝ j).eval (3 / 2 : ℝ) /
          ((ascPochhammer ℝ j).eval (1 : ℝ) * (j ! : ℝ)) * u ^ j))
      (σ * Real.sqrt (Real.pi / 2) * laguerreHalf (-u)) := by
    have hk := (hasSum_real_kummerM (3 / 2) one_add_natCast_ne_zero u).mul_left
      (σ * Real.sqrt (Real.pi / 2) * Real.exp (-u))
    rwa [mul_assoc (σ * Real.sqrt (Real.pi / 2)) (Real.exp (-u)), ← laguerreHalf_neg u] at hk
  have hk_term_nn (j : ℕ) :
      0 ≤ σ * Real.sqrt (Real.pi / 2) * Real.exp (-u) *
        ((ascPochhammer ℝ j).eval (3 / 2 : ℝ) /
          ((ascPochhammer ℝ j).eval (1 : ℝ) * (j ! : ℝ)) * u ^ j) := by
    have h1 := factorial_le_ascPochhammer_three_halves j
    have h2 : (0 : ℝ) ≤ (ascPochhammer ℝ j).eval (3 / 2 : ℝ) :=
      le_trans (Nat.cast_nonneg _) h1
    rw [ascPochhammer_eval_one]
    positivity
  have hlint : ∫⁻ r : ℝ, ENNReal.ofReal (ricePDFReal A σ r * r) =
      ENNReal.ofReal (σ * Real.sqrt (Real.pi / 2) * laguerreHalf (-u)) := by
    have hpt_enn (r : ℝ) :
        ENNReal.ofReal (ricePDFReal A σ r * r) =
          ∑' j : ℕ, ENNReal.ofReal (c j * (rayleighPDFReal σ r * r ^ (2 * j + 1))) := by
      rw [← (hpoint r).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hterm_nn j r)
        (hpoint r).summable]
    simp_rw [hpt_enn]
    rw [lintegral_tsum fun j ↦ (hterm_meas j).aemeasurable]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg hk_term_nn hk_sum.summable, hk_sum.tsum_eq]
  have hprod_nn (r : ℝ) : 0 ≤ ricePDFReal A σ r * r := by
    by_cases hr : 0 < r
    · exact mul_nonneg (ricePDFReal_nonneg A σ r) hr.le
    · rw [ricePDFReal_of_nonpos A σ (not_lt.mp hr), zero_mul]
  have hint_vol : Integrable (fun r : ℝ ↦ ricePDFReal A σ r * r) volume := by
    refine ⟨((measurable_ricePDFReal A σ).mul measurable_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hprod_nn), hlint]
    exact ENNReal.ofReal_lt_top
  have hpdf_eq : ricePDF A σ = fun r ↦ ENNReal.ofReal (ricePDFReal A σ r) := rfl
  rw [riceMeasure_def, hpdf_eq,
    TauCeti.Probability.integral_withDensity_ofReal (measurable_ricePDFReal A σ).aemeasurable
      (ae_of_all _ (ricePDFReal_nonneg A σ)) (fun r : ℝ ↦ r)]
  change ∫ r : ℝ, ricePDFReal A σ r * r = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hprod_nn)
    hint_vol.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (laguerreHalf_neg_pos hu).le)]
  dsimp [u]
  ring_nf

/-- **Expected value of a Rice-distributed Gaussian norm (Definition A.7, line 779)**: if `Z ∼
N₂(μ, σ² I₂)` (`0 < σ`), then
`E[‖Z‖] = σ * √(π / 2) * L_{1/2}(-‖μ‖² / (2σ²))`. -/
theorem expectation_norm_multivariateGaussian_rice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2)} {σ : ℝ} (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    ∫ ω, ‖Z ω‖ ∂P =
      σ * Real.sqrt (Real.pi / 2) * laguerreHalf (-‖μ‖ ^ 2 / (2 * σ ^ 2)) := by
  have hlaw := hasLaw_norm_multivariateGaussian_rice hσ hZ
  rw [hlaw.integral_eq, integral_id_riceMeasure (norm_nonneg μ) hσ]

/-- **Expected value of a Rice-distributed Gaussian norm in `(A, B)` parameters
(Definition A.7, line 779)**: for `Z ∼ N₂(μ, B I₂)` (`0 < B`)
with `A = ‖μ‖`, `E[‖Z‖] = √B * √(π / 2) * L_{1/2}(-A² / (2B))`. -/
theorem expectation_norm_multivariateGaussian_rice_params {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2)}
    {A B : ℝ} (hA : A = ‖μ‖) (hB : 0 < B)
    (hZ : HasLaw Z (multivariateGaussian μ (B • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    ∫ ω, ‖Z ω‖ ∂P =
      Real.sqrt B * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * B)) := by
  have hB_sq : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB.le
  rw [← hB_sq] at hZ
  rw [expectation_norm_multivariateGaussian_rice (Real.sqrt_pos.mpr hB) hZ, hB_sq, hA]

/-- **Jensen lower bound for the Rice mean formula** (Section 4.1.2, lines 359–363):
for `0 ≤ A` and `0 < σ`, `A ≤ σ * √(π / 2) * L_{1/2}(-A² / (2σ²))`. -/
theorem le_mul_sqrt_pi_div_two_mul_laguerreHalf {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    A ≤ σ * Real.sqrt (Real.pi / 2) * laguerreHalf (-A ^ 2 / (2 * σ ^ 2)) := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![A, 0]
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hnorm_μ : ‖μ‖ = A := by
    rw [← Real.sqrt_sq hA, ← Real.sqrt_sq (norm_nonneg μ)]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [μ]
  have hZ : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) ν ν := HasLaw.id
  have hexp := expectation_norm_multivariateGaussian_rice hσ hZ
  rw [hnorm_μ] at hexp
  have hjensen : ‖∫ z, z ∂ν‖ ≤ ∫ z, ‖z‖ ∂ν := norm_integral_le_integral_norm id
  rw [integral_id_multivariateGaussian, hnorm_μ, hexp] at hjensen
  exact hjensen

end RiceAndRayleigh

end Papers.arxiv_2207_01618

end
